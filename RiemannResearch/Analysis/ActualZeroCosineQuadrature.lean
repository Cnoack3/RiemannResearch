import RiemannResearch.Analysis.FZMovingHaar
import RiemannResearch.Analysis.ActualRationalFMZLimits
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

/-!
# Positive quadrature on actual high zeta ordinates

For a finite set of nonnegative Mellin frequencies we integrate the cosine
characters exactly, with arbitrarily small relative changes to the uniform
label weights, on every sufficiently long tail above any fixed cutoff.
The input on the actual zeros is FZInterval.sublog_mode, which establishes
the needed fixed-frequency cancellation without RH.
-/

noncomputable section
open Filter Finset Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.ActualZeroCosineQuadrature
open ActualZeroOrdinate


section Calibration
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def act (G : ι → ι → ℝ) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun c i := ∑ j, G i j * c j
  map_add' a b := by ext i; simp [mul_add, sum_add_distrib]
  map_smul' r c := by
    ext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun j _ => mul_left_comm _ _ _

/-- A quantitative inverse estimate in the coefficient one-norm. -/
private theorem control {G : ι → ι → ℝ} {d : ι → ℝ} {δ : ℝ}
    (hd : ∀ i, 1 / 2 ≤ d i) (hδ : (Fintype.card ι : ℝ) * δ ≤ 1 / 4)
    (hG : ∀ i j, |G i j - if i = j then d i else 0| ≤ δ)
    (c : ι → ℝ) :
    (∑ j, |c j|) ≤ 4 * ∑ i, |act G c i| := by
  have row (i : ι) : 1 / 2 * |c i| ≤ |act G c i| + δ * ∑ j, |c j| := by
    have err : |act G c i - d i * c i| ≤ δ * ∑ j, |c j| := by
      have e : act G c i - d i * c i =
          ∑ j, (G i j - if i = j then d i else 0) * c j := by
        simp [act,sub_mul,sum_sub_distrib,ite_mul]
      rw [e,mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hG i j) (abs_nonneg _)
    calc
      _ ≤ d i * |c i| := mul_le_mul_of_nonneg_right (hd i) (abs_nonneg _)
      _ = |d i * c i| := by rw [abs_mul, abs_of_nonneg (by linarith [hd i] : 0 ≤ d i)]
      _ ≤ _ := by linarith only [err, abs_sub_abs_le_abs_sub (d i*c i) (act G c i),
        abs_sub_comm (d i*c i) (act G c i)]
  have h := sum_le_sum (s := (univ : Finset ι)) fun i _ => row i
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_assoc] at h
  have hn : 0 ≤ ∑ i, |c i| := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [h,mul_le_mul_of_nonneg_right hδ hn]

private theorem calibrate {G : ι → ι → ℝ} {d : ι → ℝ} {δ ε : ℝ}
    (hd : ∀ i, 1 / 2 ≤ d i) (hδ : (Fintype.card ι : ℝ) * δ ≤ 1 / 4)
    (he : 4 * ((Fintype.card ι : ℝ) * δ) < ε)
    (hG : ∀ i j, |G i j - if i = j then d i else 0| ≤ δ)
    (r : ι → ℝ) (hr : ∀ i, |r i| ≤ δ) :
    ∃ c : ι → ℝ, (∑ i, |c i|) < ε ∧ ∀ i, (∑ j, G i j * c j) = r i := by
  have hI : Function.Injective (act G) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro c hc
    have h := control hd hδ hG c
    rw [hc] at h
    simp only [Pi.zero_apply,abs_zero,sum_const_zero,mul_zero] at h
    ext i
    exact abs_nonpos_iff.mp ((single_le_sum (f := fun j => |c j|)
      (fun j _ => abs_nonneg _) (mem_univ i)).trans h)
  obtain ⟨c,hc⟩ := (LinearMap.injective_iff_surjective.mp hI) r
  refine ⟨c,?_,fun i => congrFun hc i⟩
  have h := control hd hδ hG c
  rw [hc] at h
  have hu := sum_le_sum (s := (univ : Finset ι)) fun i _ => hr i
  rw [sum_const,card_univ,nsmul_eq_mul] at hu
  linarith

end Calibration


/-- All actual zeros with H < Im ρ ≤ U. Multiplicities enter in base. -/
def band (H U : ℝ) := cutoff U \ cutoff H

/-- This uses the full count at U. The fixed prefix has vanishing mass. -/
def base (U : ℝ) (ρ : ℂ) : ℝ := (zeroMult ρ : ℝ) / (Ncount 0 U : ℝ)

def raw (H U u : ℝ) : ℝ :=
  ∑ ρ ∈ band H U, base U ρ * Real.cos (u * ρ.im)

private theorem cos_sum (U u : ℝ) :
    (ordinateSum U u).re = ∑ ρ ∈ cutoff U, (zeroMult ρ : ℝ) * Real.cos (u * ρ.im) := by
  unfold ordinateSum ActualZeroOrdinate.sum
  rw [Complex.re_sum]
  refine sum_congr rfl fun ρ _ => ?_
  simp [ZeroOrdinate.phase, Complex.mul_re, Complex.exp_re]

private theorem raw_eq {H U : ℝ} (h : H ≤ U) (u : ℝ) :
    raw H U u = (ordinateSum U u).re / (Ncount 0 U : ℝ) -
      (ordinateSum H u).re / (Ncount 0 U : ℝ) := by
  have hs : cutoff H ⊆ cutoff U := by
    intro ρ hρ
    obtain ⟨hz,hp,hh⟩ := mem_cutoff.mp hρ
    exact mem_cutoff.mpr ⟨hz,hp,hh.trans h⟩
  unfold raw band base
  simp_rw [div_mul_eq_mul_div]
  rw [← sum_div, sum_sdiff_eq_sub hs, sub_div, cos_sum, cos_sum]

/-- Fixed-frequency cancellation above an arbitrary cutoff. -/
theorem raw_limit (H u : ℝ) :
    Tendsto (fun U : ℝ => raw H U u) atTop (𝓝 (if u = 0 then 1 else 0)) := by
  have hfull : Tendsto (fun U : ℝ => (ordinateSum U u).re / (Ncount 0 U : ℝ))
      atTop (𝓝 (if u = 0 then 1 else 0)) := by
    by_cases hu : u = 0
    · subst u
      rw [if_pos rfl]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_count_pos] with U hU
      have hn : (Ncount 0 U : ℝ) ≠ 0 := by positivity
      simp only [ordinateSum_zero, Complex.natCast_re]
      exact (div_self hn).symm
    rw [if_neg hu]
    have h := FZInterval.sublog_mode (u := fun _ => u) (abs_pos.mpr hu)
      (Eventually.of_forall fun _ => le_rfl)
      (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
    have hr := (Complex.continuous_re.tendsto _).comp h
    simp only [Function.comp_def, Complex.zero_re] at hr
    refine hr.congr (fun U => ?_)
    rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]
  have hinv : Tendsto (fun U : ℝ => 1 / (Ncount 0 U : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ tendsto_height_div_count
    · exact Eventually.of_forall fun U => div_nonneg zero_le_one (Nat.cast_nonneg _)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with U hU
      exact div_le_div_of_nonneg_right hU (Nat.cast_nonneg _)
  have hp := hinv.const_mul (ordinateSum H u).re
  simp only [mul_zero, mul_one_div] at hp
  have hm := hfull.sub hp
  rw [sub_zero] at hm
  apply hm.congr'
  filter_upwards [eventually_ge_atTop H] with U hU
  exact (raw_eq hU u).symm

def gram (H U x y : ℝ) : ℝ :=
  ∑ ρ ∈ band H U, base U ρ * Real.cos (x * ρ.im) * Real.cos (y * ρ.im)

theorem gram_eq (H U x y : ℝ) :
    gram H U x y = (raw H U (x-y) + raw H U (x+y)) / 2 := by
  unfold gram raw
  rw [← sum_add_distrib, sum_div]
  refine sum_congr rfl fun ρ _ => ?_
  rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]
  ring

private def diag (x : ℝ) : ℝ := if x = 0 then 1 else 1 / 2

private theorem gram_limit (H : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Tendsto (fun U : ℝ => gram H U x y) atTop (𝓝 (if x = y then diag x else 0)) := by
  simp only [gram_eq]
  have h := ((raw_limit H (x-y)).add (raw_limit H (x+y))).div_const 2
  by_cases heq : x = y
  · subst y
    by_cases h0 : x = 0
    · subst x
      norm_num [diag] at h ⊢
      exact h
    · have ha : x+x ≠ 0 := by intro he; apply h0; linarith
      simpa [ha, diag, h0] using h
  · have ha : x+y ≠ 0 := by intro hxy; apply heq; linarith
    simpa only [if_neg heq, if_neg ha, if_neg (sub_ne_zero.mpr heq),
      add_zero, zero_div] using h


/-- Cosine transform after a relative reweighting of the labelled samples. -/
def cosine (H U : ℝ) (a : ℂ → ℝ) (u : ℝ) : ℝ :=
  ∑ ρ ∈ band H U, base U ρ * a ρ * Real.cos (u * ρ.im)

/-- Every multiplier is positive and differs from one by less than ε.
Normalization is relative to the original full count, including multiplicity. -/
def Flat (H U ε : ℝ) (a : ℂ → ℝ) : Prop :=
  (∀ ρ : ℂ, 0 < a ρ ∧ |a ρ - 1| < ε) ∧ cosine H U a 0 = 1

private theorem corrected {ι : Type*} [Fintype ι] (x c : ι → ℝ) (H U u : ℝ) :
    cosine H U (fun ρ => 1 + ∑ j, c j * Real.cos (x j * ρ.im)) u =
      raw H U u + ∑ j, gram H U u (x j) * c j := by
  unfold cosine raw gram
  simp only [sum_mul]
  rw [sum_comm (s := (univ : Finset ι)) (t := band H U), ← sum_add_distrib]
  refine sum_congr rfl fun ρ _ => ?_
  rw [mul_add, add_mul, mul_one, mul_sum, sum_mul]
  congr 1
  exact sum_congr rfl fun j _ => by ring

/-- Exact simultaneous integration of any finite family of nonnegative
frequencies. Both the cutoff and tolerance are set before the new height.
Every sufficiently large U works, even for arbitrarily clustered nodes. -/
theorem flat_quadrature (H : ℝ) (S : Finset ℝ) (hS : ∀ u ∈ S, 0 ≤ u)
    (hz : 0 ∈ S) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ U : ℝ in atTop, ∃ a : ℂ → ℝ, Flat H U ε a ∧
      ∀ u ∈ S, cosine H U a u = if u = 0 then 1 else 0 := by
  classical
  let η := min ε 1
  have hη : 0 < η := lt_min he zero_lt_one
  let n := (Fintype.card ↥S : ℝ)
  have hn : 0 < n := by
    have : Nonempty ↥S := ⟨⟨0,hz⟩⟩
    unfold n
    positivity
  let δ := η / (8 * n)
  have hδ : 0 < δ := by unfold δ; positivity
  have heq : n * δ = η / 8 := by unfold δ; field_simp
  have hs : n * δ ≤ 1 / 4 := by linarith only [heq,show η ≤ 1 from min_le_right _ _]
  have he' : 4 * (n * δ) < η := by linarith only [heq,hη]
  let x : ↥S → ℝ := Subtype.val
  let d : ↥S → ℝ := fun i => diag (x i)
  have hd : ∀ i, 1 / 2 ≤ d i := by
    intro i
    unfold d diag
    split_ifs <;> norm_num
  have hrows : ∀ᶠ U : ℝ in atTop, ∀ i j : ↥S,
      |gram H U (x i) (x j) - if i = j then d i else 0| ≤ δ := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    have ht := gram_limit H (hS (x i) i.property) (hS (x j) j.property)
    have hij : (x i = x j) ↔ i = j := Subtype.val_injective.eq_iff
    simp only [hij] at ht
    filter_upwards [Metric.tendsto_nhds.mp ht δ hδ] with U hU
    rw [Real.dist_eq] at hU
    exact hU.le
  have hr : ∀ᶠ U : ℝ in atTop, ∀ i : ↥S,
      |(if x i = 0 then 1 else 0) - raw H U (x i)| ≤ δ := by
    apply eventually_all.mpr
    intro i
    filter_upwards [Metric.tendsto_nhds.mp (raw_limit H (x i)) δ hδ] with U hU
    rw [Real.dist_eq,abs_sub_comm] at hU
    exact hU.le
  filter_upwards [hrows,hr] with U hG hR
  let r : ↥S → ℝ := fun i => (if x i = 0 then 1 else 0) - raw H U (x i)
  obtain ⟨c,hc,hcr⟩ := calibrate (G := fun i j => gram H U (x i) (x j))
    hd hs he' hG r hR
  let a : ℂ → ℝ := fun ρ => 1 + ∑ j, c j * Real.cos (x j * ρ.im)
  have moments : ∀ u ∈ S, cosine H U a u = if u = 0 then 1 else 0 := by
    intro u hu
    have h := hcr ⟨u,hu⟩
    change (∑ j, gram H U u (x j) * c j) = (if u = 0 then 1 else 0) - raw H U u at h
    unfold a
    rw [corrected, h]
    ring
  refine ⟨a,⟨?_, by simpa using moments 0 hz⟩,moments⟩
  intro ρ
  have ha : |a ρ - 1| < η := by
    unfold a
    rw [add_sub_cancel_left]
    apply lt_of_le_of_lt _ hc
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  exact ⟨by linarith only [(abs_lt.mp ha).1,show η ≤ 1 from min_le_right _ _],
    ha.trans_le (min_le_left _ _)⟩

run_cmd do
  for decl in [``RiemannResearch.Analysis.ActualZeroCosineQuadrature.flat_quadrature] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"

end RiemannResearch.Analysis.ActualZeroCosineQuadrature
