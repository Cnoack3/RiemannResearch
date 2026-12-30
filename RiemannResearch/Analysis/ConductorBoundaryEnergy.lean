import RiemannResearch.Analysis.PoissonWindowEnergy
import RiemannResearch.Analysis.ConductorResidues
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrated logarithmic-derivative residues

Source: user-provided boundary-energy argument extending ConductorResidues.
The finite-window statement only counts zeros on the line. Under GRH these
are all the nontrivial zeros there. No spacing or simplicity input is used.
-/

noncomputable section
open Filter Finset
open scoped Topology
namespace RiemannResearch.Analysis.AllConductorPrimorial.BoundaryEnergy
variable {l u : ℝ}
open Zeta23.ThmE
variable {q : ℕ} [NeZero q]

def line (e t : ℝ) : ℂ := (((1 : ℝ) / 2 + e : ℝ) : ℂ) + (t : ℂ) * Complex.I

def realLog (χ : DirichletCharacter ℂ q) (e t : ℝ) : ℝ :=
  (logDeriv χ.LFunction (line e t)).re

def weight (χ : DirichletCharacter ℂ q) (a : ℝ) : ℝ :=
  (zeroMultL χ (line 0 a) : ℝ)

private theorem line_ne_one (a : ℝ) : line 0 a ≠ 1 := by
  intro h
  have h' := congrArg Complex.re h
  norm_num [line] at h'

/-- Separate the entire polar part on a punctured neighborhood, including order zero. -/
private theorem local_pole (χ : DirichletCharacter ℂ q) {ρ : ℂ} (h1 : ρ ≠ 1) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F ρ ∧
      ∀ᶠ z in 𝓝 ρ, z ≠ ρ →
        logDeriv χ.LFunction z = (zeroMultL χ ρ : ℂ) / (z - ρ) + F z := by
  obtain ⟨ha, ho⟩ := L_order χ h1
  obtain ⟨g, hg, hu, he⟩ := ha.analyticOrderAt_eq_natCast.mp ho
  let m := zeroMultL χ ρ
  let p : ℂ → ℂ := fun z => (z - ρ) ^ m
  have he' : χ.LFunction =ᶠ[𝓝 ρ] p * g := by
    filter_upwards [he] with z hz
    exact hz
  refine ⟨logDeriv g, hg.deriv.div hg hu, ?_⟩
  filter_upwards [eventually_eventually_nhds.mpr he',
    hg.continuousAt.eventually_ne hu, hg.eventually_analyticAt] with z hez hgz hag
  intro hz
  have hn : z - ρ ≠ 0 := sub_ne_zero.mpr hz
  have hp : DifferentiableAt ℂ p z := (differentiableAt_id.sub_const ρ).pow m
  have hd : logDeriv p z = (m : ℂ) / (z - ρ) := by
    have h := logDeriv_comp (f := fun w : ℂ => w ^ m) (g := fun w => w - ρ)
      (x := z) (by fun_prop) (by fun_prop)
    change logDeriv p z = _ at h
    rw [h, logDeriv_pow, ((hasDerivAt_id' z).sub_const ρ).deriv, mul_one]
  have hm : logDeriv (p * g) z = logDeriv p z + logDeriv g z :=
    logDeriv_mul z (show p z ≠ 0 from pow_ne_zero m hn) hgz hp hag.differentiableAt
  rw [show logDeriv χ.LFunction z = logDeriv (p * g) z from by
        change deriv χ.LFunction z / χ.LFunction z = deriv (p * g) z / (p * g) z
        rw [Filter.EventuallyEq.deriv_eq hez, Filter.EventuallyEq.eq_of_nhds hez],
      hm, hd]

/-- Locally the remainder agrees on the right with the real part of a holomorphic function. -/
private theorem local_chart (χ : DirichletCharacter ℂ q) {Z : Finset ℝ} {a : ℝ}
    (hz : χ.LFunction (line 0 a) = 0 → a ∈ Z) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (line 0 a) ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (0, a), 0 < p.1 →
        realLog χ p.1 p.2 - wave Z (weight χ) p.1 p.2 = (F (line p.1 p.2)).re := by
  classical
  obtain ⟨G, hG, hlog⟩ := local_pole χ (line_ne_one a)
  let H : ℂ → ℂ := fun z => ∑ b ∈ Z.erase a, (zeroMultL χ (line 0 b) : ℂ) / (z - line 0 b)
  have hH : AnalyticAt ℂ H (line 0 a) := by
    unfold H
    apply Finset.analyticAt_fun_sum
    intro b hb
    have hn : line 0 a - line 0 b ≠ 0 := by
      apply sub_ne_zero.mpr
      intro h
      exact (Finset.mem_erase.mp hb).1 (by simpa [line] using congrArg Complex.im h.symm)
    exact analyticAt_const.fun_div (analyticAt_id.fun_sub analyticAt_const) hn
  refine ⟨G - H, hG.sub hH, ?_⟩
  have hc : Continuous (fun p : ℝ × ℝ => line p.1 p.2) := by unfold line; fun_prop
  have hk (e t b : ℝ) :
      ((zeroMultL χ (line 0 b) : ℂ) / (line e t - line 0 b)).re =
        weight χ b * kernel e b t := by
    simp [Complex.div_re, Complex.normSq_apply, line, weight, kernel]
    ring
  have ht : Tendsto (fun p : ℝ × ℝ => line p.1 p.2) (𝓝 (0, a)) (𝓝 (line 0 a)) :=
    hc.continuousAt
  filter_upwards [ht.eventually hlog] with p hp
  intro he
  have hn : line p.1 p.2 ≠ line 0 a := by
    intro h
    have h' := congrArg Complex.re h
    simp [line] at h'
    linarith
  have hsum : wave Z (weight χ) p.1 p.2 =
      weight χ a * kernel p.1 a p.2 + wave (Z.erase a) (weight χ) p.1 p.2 := by
    by_cases ha : a ∈ Z
    · exact (Finset.add_sum_erase Z (fun b => weight χ b * kernel p.1 b p.2) ha).symm
    · obtain ⟨hA, ho⟩ := L_order χ (line_ne_one a)
      have hm : zeroMultL χ (line 0 a) = 0 := by
        have h := ho.symm.trans (hA.analyticOrderAt_eq_zero.mpr (mt hz ha))
        simpa using h
      simp [Finset.erase_eq_of_notMem ha, weight, hm]
  have hh : (H (line p.1 p.2)).re = wave (Z.erase a) (weight χ) p.1 p.2 := by
    unfold H wave
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun b _ => hk _ _ b
  rw [realLog, hp hn, Complex.add_re, hk, hsum, Pi.sub_apply, Complex.sub_re, hh]
  ring

/-- The finite set may include extra ordinates, for instance zeros of other characters.
Compactness gives one width and one bound for the entire window. -/
theorem regular_actual (χ : DirichletCharacter ℂ q) {Z : Finset ℝ} {l u : ℝ}
    (hz : ∀ t ∈ Set.Icc l u, χ.LFunction (line 0 t) = 0 → t ∈ Z) :
    Regular l u (fun e t => realLog χ e t - wave Z (weight χ) e t) := by
  let r : ℝ × ℝ → ℝ := fun p => realLog χ p.1 p.2 - wave Z (weight χ) p.1 p.2
  let U : ℝ → Set (ℝ × ℝ) := fun B =>
    interior {p | 0 < p.1 → ContinuousAt r p ∧ |r p| ≤ B}
  have hmono : Monotone U := by
    intro B C h
    apply interior_mono
    intro p hp he
    exact ⟨(hp he).1, (hp he).2.trans h⟩
  have hcover : Set.prod ({0} : Set ℝ) (Set.Icc l u) ⊆ ⋃ B, U B := by
    rintro ⟨e, a⟩ ⟨he, ha⟩
    change e = 0 at he
    subst e
    obtain ⟨F, hF, heq⟩ := local_chart χ (hz a ha)
    let z : ℝ × ℝ → ℂ := fun p => line p.1 p.2
    let J : ℝ × ℝ → ℝ := fun p => (F (z p)).re
    have hc : Continuous z := by unfold z line; fun_prop
    have hcJ (p : ℝ × ℝ) (h : AnalyticAt ℂ F (z p)) : ContinuousAt J p :=
      Complex.continuous_re.continuousAt.comp (h.continuousAt.comp hc.continuousAt)
    have hlim : Tendsto z (𝓝 (0, a)) (𝓝 (line 0 a)) := hc.continuousAt
    have hbd := (hcJ (0, a) hF).abs.tendsto.eventually
      (Iio_mem_nhds (show |J (0, a)| < |J (0, a)| + 1 by linarith))
    refine Set.mem_iUnion.mpr ⟨|J (0, a)| + 1, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [hbd, hlim.eventually hF.eventually_analyticAt,
      eventually_eventually_nhds.mpr heq] with p hp hFp hep
    intro hpos
    have heq' : r =ᶠ[𝓝 p] J := by
      have hfst : ContinuousAt (fun y : ℝ × ℝ => y.1) p := continuous_fst.continuousAt
      filter_upwards [hep, hfst.tendsto.eventually (Ioi_mem_nhds hpos)] with y hy hy'
      exact hy hy'
    exact ⟨(hcJ p hFp).congr_of_eventuallyEq heq', by
      rw [heq'.eq_of_nhds]
      exact le_of_lt hp⟩
  obtain ⟨B, hB⟩ := (isCompact_singleton.prod isCompact_Icc).elim_directed_cover
    U (fun _ => isOpen_interior) hcover
    (fun i j => ⟨max i j, hmono (le_max_left _ _), hmono (le_max_right _ _)⟩)
  obtain ⟨V, W, hV, _, h0, hW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior hB
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  have hv₀ : (0 : ℝ) ∈ V := h0 (Set.mem_singleton 0)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hv₀),
    self_mem_nhdsWithin] with e he he'
  have h (t : ℝ) (ht : t ∈ Set.Icc l u) : ContinuousAt r (e, t) ∧ |r (e, t)| ≤ B :=
    (show 0 < e → ContinuousAt r (e, t) ∧ |r (e, t)| ≤ B from
      interior_subset (hVW (show (e, t) ∈ Set.prod V W from ⟨he, hW ht⟩))) he'
  refine ⟨fun t ht => ?_, fun t ht => (h t ht).2.trans (le_max_left _ _)⟩
  have hc : Continuous (fun x : ℝ => (e, x)) := by fun_prop
  exact ((h t ht).1.comp (hc.continuousAt (x := t))).continuousWithinAt

/-- Existence of a finite common support, with no prior zero enumeration. -/
theorem window_exists (S : Finset (DirichletCharacter ℂ q))
    (hl : ∀ χ ∈ S, χ.LFunction (line 0 l) ≠ 0)
    (hu : ∀ χ ∈ S, χ.LFunction (line 0 u) ≠ 0) :
    ∃ Z : Finset ℝ, (∀ a ∈ Z, a ∈ Set.Ioo l u) ∧
      ∀ χ ∈ S, ∀ a ∈ Set.Icc l u, χ.LFunction (line 0 a) = 0 → a ∈ Z := by
  classical
  have one (χ : DirichletCharacter ℂ q) :
      ∃ T : Finset ℝ, ∀ a ∈ Set.Icc l u, χ.LFunction (line 0 a) = 0 → a ∈ T := by
    let V : ℝ → Set ℝ := fun a => interior {b | χ.LFunction (line 0 b) = 0 → b = a}
    have cover : Set.Icc l u ⊆ ⋃ a, V a := by
      intro a _
      refine Set.mem_iUnion.mpr ⟨a, mem_interior_iff_mem_nhds.mpr ?_⟩
      obtain ⟨ha, ho⟩ := L_order χ (line_ne_one a)
      obtain ⟨g, hg, hn, he⟩ := ha.analyticOrderAt_eq_natCast.mp ho
      have hc : Continuous (line 0) := by unfold line; fun_prop
      have ht := hc.tendsto a
      filter_upwards [ht.eventually he, ht.eventually
        (hg.continuousAt.eventually_ne hn)] with b hb hgb
      intro hz
      by_contra hba
      have hne : line 0 b - line 0 a ≠ 0 := by
        intro h
        exact hba (by simpa [line] using congrArg Complex.im (sub_eq_zero.mp h))
      rw [hb] at hz
      exact mul_ne_zero (pow_ne_zero _ hne) hgb hz
    obtain ⟨T,hT⟩ := isCompact_Icc.elim_finite_subcover V (fun _ => isOpen_interior) cover
    refine ⟨T, fun a ha hz => ?_⟩
    obtain ⟨b,hb⟩ := Set.mem_iUnion.mp (hT ha)
    obtain ⟨hbt,hab⟩ := Set.mem_iUnion.mp hb
    have heq : a = b := (show χ.LFunction (line 0 a) = 0 → a = b from
      interior_subset hab) hz
    exact heq.symm ▸ hbt
  choose T hT using one
  refine ⟨(S.biUnion T).filter (fun a => a ∈ Set.Ioo l u),
    fun a ha => (Finset.mem_filter.mp ha).2, ?_⟩
  intro χ hχ a ha hz
  refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨χ,hχ,hT χ a ha hz⟩,
    lt_of_le_of_ne ha.1 ?_, lt_of_le_of_ne ha.2 ?_⟩
  · intro he
    exact hl χ hχ (he.symm ▸ hz)
  · intro he
    exact hu χ hχ (he ▸ hz)

/-- Entrywise convergence on any common window. Zero orders vanish at extra points. -/
theorem cross_energy {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ d) {Z : Finset ℝ} (h : l ≤ u)
    (hZ : ∀ a ∈ Z, a ∈ Set.Ioo l u)
    (hχ : ∀ a ∈ Set.Icc l u, χ.LFunction (line 0 a) = 0 → a ∈ Z)
    (hψ : ∀ a ∈ Set.Icc l u, ψ.LFunction (line 0 a) = 0 → a ∈ Z) :
    Tendsto (fun e => energy l u e (realLog χ e) (realLog ψ e)) (𝓝[>] 0)
      (𝓝 (∑ a ∈ Z, weight χ a * weight ψ a)) := by
  simpa only [show ∀ x y : ℝ, x + (y - x) = y by intros; ring] using
    boundary_limit h hZ (weight χ) (weight ψ) (regular_actual χ hχ) (regular_actual ψ hψ)

theorem square_energy (χ : DirichletCharacter ℂ q) {Z : Finset ℝ} (h : l ≤ u)
    (hZ : ∀ a ∈ Z, a ∈ Set.Ioo l u)
    (hχ : ∀ a ∈ Set.Icc l u, χ.LFunction (line 0 a) = 0 → a ∈ Z) :
    Tendsto (fun e => 2 * e / Real.pi * ∫ t in l..u, realLog χ e t ^ 2) (𝓝[>] 0)
      (𝓝 (∑ a ∈ Z, weight χ a ^ 2)) := by
  simpa only [sq, energy] using cross_energy χ χ h hZ hχ hχ

theorem trace_limit (S : Finset (DirichletCharacter ℂ q)) {Z : Finset ℝ} (h : l ≤ u)
    (hZ : ∀ a ∈ Z, a ∈ Set.Ioo l u)
    (hz : ∀ χ ∈ S, ∀ a ∈ Set.Icc l u, χ.LFunction (line 0 a) = 0 → a ∈ Z) :
    Tendsto (fun e => ∑ χ ∈ S, energy l u e (realLog χ e) (realLog χ e)) (𝓝[>] 0)
      (𝓝 (∑ a ∈ Z, ‖residueWave S (line 0 a)‖ ^ 2)) := by
  have ht := tendsto_finsetSum S fun χ hχ => cross_energy χ χ h hZ (hz χ hχ) (hz χ hχ)
  rw [Finset.sum_comm] at ht
  simp only [residue_parseval]
  simpa only [Nat.cast_sum, Nat.cast_mul, sq, weight] using ht

open Classical in
/-- Summing all matrix entries recovers the ordered coincidences as a separate term. -/
theorem coincidence_limit (S : Finset (DirichletCharacter ℂ q)) {Z : Finset ℝ}
    (h : l ≤ u) (hZ : ∀ a ∈ Z, a ∈ Set.Ioo l u)
    (hz : ∀ χ ∈ S, ∀ a ∈ Set.Icc l u, χ.LFunction (line 0 a) = 0 → a ∈ Z) :
    Tendsto (fun e => ∑ χ ∈ S, ∑ ψ ∈ S, energy l u e (realLog χ e) (realLog ψ e))
      (𝓝[>] 0) (𝓝 (∑ a ∈ Z, (‖residueWave S (line 0 a)‖ ^ 2 +
        ((∑ χ ∈ S, ∑ ψ ∈ S.erase χ,
          zeroMultL χ (line 0 a) * zeroMultL ψ (line 0 a) : ℕ) : ℝ)))) := by
  classical
  have ht := tendsto_finsetSum S fun χ hχ => tendsto_finsetSum S fun ψ hψ =>
    cross_energy χ ψ h hZ (hz χ hχ) (hz ψ hψ)
  have he : (∑ χ ∈ S, ∑ ψ ∈ S, ∑ a ∈ Z, weight χ a * weight ψ a) =
      ∑ a ∈ Z, ((∑ χ ∈ S, zeroMultL χ (line 0 a) : ℕ) : ℝ) ^ 2 := by
    calc
      _ = ∑ χ ∈ S, ∑ a ∈ Z, ∑ ψ ∈ S, weight χ a * weight ψ a :=
        sum_congr rfl fun χ _ => sum_comm
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        simp only [weight, Nat.cast_sum, sq]
        rw [sum_mul]
        exact sum_congr rfl fun χ _ => by rw [mul_sum]
  rw [he] at ht
  simpa only [coincidence_split] using ht

private theorem point_gap {ι : Type*} (T : Finset ι) (f g : ι → ℕ)
    (h : ∀ i ∈ T, f i ≤ g i) (hb : (∑ i ∈ T, g i) < (∑ i ∈ T, f i) + 2)
    (i : ι) (hi : i ∈ T) : g i < f i + 2 := by
  classical
  rw [← add_sum_erase _ g hi, ← add_sum_erase _ f hi] at hb
  have hh : ∑ j ∈ T.erase i, f j ≤ ∑ j ∈ T.erase i, g j :=
    sum_le_sum fun j hj => h j (mem_erase.mp hj).2
  omega

theorem strict_test (S : Finset (DirichletCharacter ℂ q)) (Z : Finset ℝ) :
    (∑ a ∈ Z, ‖residueWave S (line 0 a)‖ ^ 2) <
      ((∑ a ∈ Z, ∑ χ ∈ S, zeroMultL χ (line 0 a) : ℕ) : ℝ) + 2 ↔
        ∀ a ∈ Z, ∀ χ ∈ S, zeroMultL χ (line 0 a) ≤ 1 := by
  classical
  simp only [residue_parseval, ← Nat.cast_sum]
  norm_cast
  have le (n : ℕ) : n ≤ n ^ 2 := by cases n <;> nlinarith
  constructor
  · intro ht a ha χ hχ
    have hi := point_gap Z (fun b => ∑ ψ ∈ S, zeroMultL ψ (line 0 b))
      (fun b => ∑ ψ ∈ S, zeroMultL ψ (line 0 b) ^ 2)
      (fun b _ => sum_le_sum fun ψ _ => le _) ht a ha
    have hj := point_gap S (fun ψ => zeroMultL ψ (line 0 a))
      (fun ψ => zeroMultL ψ (line 0 a) ^ 2) (fun ψ _ => le _) hi χ hχ
    by_contra! h
    nlinarith
  · intro hz
    have he : (∑ a ∈ Z, ∑ χ ∈ S, zeroMultL χ (line 0 a) ^ 2) =
        ∑ a ∈ Z, ∑ χ ∈ S, zeroMultL χ (line 0 a) := by
      refine sum_congr rfl fun a ha => sum_congr rfl fun χ hχ => ?_
      have := hz a ha χ hχ
      have hc : zeroMultL χ (line 0 a) = 0 ∨ zeroMultL χ (line 0 a) = 1 := by omega
      rcases hc with hc | hc <;> simp [hc]
    rw [he]
    omega

/-- A cofinal trace estimate with a fixed strict margin below two suffices. -/
theorem simple_of_trace_bound (S : Finset (DirichletCharacter ℂ q)) {Z : Finset ℝ}
    (h : l ≤ u) (hZ : ∀ a ∈ Z, a ∈ Set.Ioo l u)
    (hz : ∀ χ ∈ S, ∀ a ∈ Set.Icc l u, χ.LFunction (line 0 a) = 0 → a ∈ Z)
    {B : ℝ} (hB : B < ((∑ a ∈ Z, ∑ χ ∈ S, zeroMultL χ (line 0 a) : ℕ) : ℝ) + 2)
    (hb : ∃ᶠ e in 𝓝[>] (0 : ℝ),
      (∑ χ ∈ S, energy l u e (realLog χ e) (realLog χ e)) ≤ B) :
    ∀ a ∈ Z, ∀ χ ∈ S, zeroMultL χ (line 0 a) ≤ 1 := by
  apply (strict_test S Z).mp
  refine lt_of_le_of_lt ?_ hB
  by_contra! hgt
  exact hb (((trace_limit S h hZ hz).eventually (Ioi_mem_nhds hgt)).mono fun _ he =>
    not_le.mpr he)

end RiemannResearch.Analysis.AllConductorPrimorial.BoundaryEnergy
