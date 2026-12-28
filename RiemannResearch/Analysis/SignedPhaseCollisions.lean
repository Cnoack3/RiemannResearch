import RiemannResearch.Analysis.ActualInfinitePrimeTorus
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ParetoPrimeHaar
import RiemannResearch.Analysis.InfiniteDiagonalFMZ
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import RiemannResearch.Analysis.CompactGaugeOrbitLaw
import RiemannResearch.Analysis.InfiniteTorusCharacters
import RiemannResearch.Analysis.TwinDeltaVariation
import RiemannResearch.Analysis.WeightedCollision
import RiemannResearch.Analysis.ZetaWeightedCollision
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Analysis.Complex.Circle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# High phase alignments and orthogonality in equation (J)

Source: user's question on collisions and regularity, pp. 17–18, 31 of
Prime powers, zeta ordinates and the twin-prime surplus. These are near
coincidences of unit phases at distinct actual ordinates. An exact
coincidence of ordinates is instead a multiplicity question.
-/
noncomputable section
open MeasureTheory Filter Set Zeta23
open scoped Topology BigOperators ComplexConjugate ENNReal
namespace RiemannResearch.Analysis.SignedPhaseCollisions
open ActualZeroOrdinate ActualInfinitePrimeTorus CompactCharacter CompactGaugeOrbitLaw
open ParetoPrimeHaar

local instance : MeasurableSpace PrimeTorus := borel PrimeTorus
local instance : BorelSpace PrimeTorus := ⟨rfl⟩

/-- The two integer characters really are orthogonal in the limiting law. -/
theorem orthogonal {n m : ℕ} (hne : n ≠ m) :
    (∫ z, chi m z * conj (chi n z) ∂primeHaar) = 0 := by
  let μ : Measure PrimeTorus := primeHaar
  have : μ.IsMulLeftInvariant := ⟨fun y => congrArg
    (fun p : ProbabilityMeasure PrimeTorus => (p : Measure PrimeTorus))
    (primeHaar_translation y)⟩
  obtain ⟨x,hx⟩ := chi_pair n m hne
  let F (z : PrimeTorus) := chi m z * conj (chi n z)
  have he : (fun z => F (x * z)) = fun z => -F z := by
    funext z
    unfold F
    rw [chi_mul, chi_mul, map_mul, mul_mul_mul_comm, hx, neg_one_mul]
  have hh := integral_mul_left_eq_self F x (μ := μ)
  rw [he, integral_neg] at hh
  exact neg_eq_self.mp hh

/-- Every open neighborhood contains actual zeros above any prescribed
height. Remove the finite set of low images before using weak convergence. -/
theorem tail_hit {U : Set PrimeTorus} (hu : IsOpen U) (hn : U.Nonempty) (A : ℝ) :
    ∃ ρ : ℂ, IsNontrivialZero ρ ∧ A < ρ.im ∧ 0 < ρ.im ∧ phasePoint ρ.im ∈ U := by
  let μ : Measure PrimeTorus := primeHaar
  have : μ.IsMulLeftInvariant := ⟨fun y => congrArg
    (fun p : ProbabilityMeasure PrimeTorus => (p : Measure PrimeTorus))
    (primeHaar_translation y)⟩
  have : μ.IsOpenPosMeasure :=
    isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ := μ) univ isCompact_univ (by simp [μ])
  let L := (fun ρ : ℂ => phasePoint ρ.im) '' (↑(cutoff A) : Set ℂ)
  have hL : L.Finite := (cutoff A).finite_toSet.image _
  have ho : IsOpen (U \ L) := hu.sdiff hL.isClosed
  have hne : (U \ L).Nonempty := by
    by_contra h
    have hf : U.Finite := hL.subset (fun z hz => by
      by_contra he
      exact h ⟨z,hz,he⟩)
    have hd : IsClopen U := ⟨hf.isClosed,hu⟩
    rcases isClopen_iff.mp hd with he|he
    · exact hn.ne_empty he
    · rw [he] at hf
      let Y : Set PrimeTorus := {phasePoint 0}
      have hy : IsClopen Y := by
        refine ⟨isClosed_singleton,?_⟩
        simpa only [compl_compl] using (hf.subset (subset_univ Yᶜ)).isClosed.isOpen_compl
      have hall : Y = univ := (isClopen_iff.mp hy).resolve_left (singleton_nonempty _).ne_empty
      obtain ⟨z,hz⟩ := chi_pair 0 1 (by decide)
      have hz0 : z = phasePoint 0 := show z ∈ Y from hall.symm ▸ mem_univ z
      rw [hz0,chi_orbit,chi_orbit] at hz
      norm_num [ZeroOrdinate.phase] at hz
  by_contra he
  have hz : (fun T => (empiricalProbability T : Measure PrimeTorus) (U \ L)) =ᶠ[atTop]
      fun _ => 0 := by
    filter_upwards [eventually_count_pos] with T hT
    rw [empiricalProbability_eq_raw _ hT, rawEmpiricalMeasure, Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro i _
    have hnone : phasePoint i.1.val.im ∉ U \ L := by
      intro hi
      obtain ⟨hp,ht,_⟩ := mem_cutoff.mp i.1.property
      by_cases ha : A < i.1.val.im
      · exact he ⟨_,hp,ha,ht,hi.1⟩
      · exact hi.2 ⟨i.1.val,mem_cutoff.mpr ⟨hp,ht,le_of_not_gt ha⟩,rfl⟩
    rw [Measure.smul_apply, Measure.dirac_apply' _ ho.measurableSet,
      Set.indicator_of_notMem hnone, smul_zero]
  have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto tendsto_primeHaar ho
  rw [Filter.liminf_congr hz, Filter.liminf_const] at hlim
  exact (ho.measure_pos μ hne).not_ge hlim

/-- Any open condition on two torus points is realized by distinct
ordered positive heights above A. -/
theorem two_hits {U : Set (PrimeTorus × PrimeTorus)} (hu : IsOpen U) (hn : U.Nonempty)
    (A : ℝ) :
    ∃ ρ σ : ℂ, IsNontrivialZero ρ ∧ IsNontrivialZero σ ∧ 0 < ρ.im ∧
      A < ρ.im ∧ ρ.im < σ.im ∧ (phasePoint ρ.im, phasePoint σ.im) ∈ U := by
  obtain ⟨⟨x,y⟩,hxy⟩ := hn
  obtain ⟨ρ,hp,ha,ht,hρ⟩ := tail_hit
    (hu.preimage (continuous_id.prodMk (continuous_const (y := y)))) ⟨x,hxy⟩ A
  obtain ⟨σ,hs,hb,_,hσ⟩ := tail_hit
    (hu.preimage ((continuous_const (y := phasePoint ρ.im)).prodMk continuous_id)) ⟨y,hρ⟩ ρ.im
  exact ⟨ρ,σ,hp,hs,ht,ha,hb,hσ⟩

def joint (n : ℕ) (z : PrimeTorus × PrimeTorus) : ℂ :=
  chi (n-1) z.1 * conj (chi (n+1) z.2)

theorem joint_continuous (n : ℕ) : Continuous (joint n) :=
  ((chi (n-1)).continuous.comp continuous_fst).mul
    (Complex.continuous_conj.comp ((chi (n+1)).continuous.comp continuous_snd))

theorem joint_phase {n : ℕ} (hn : 0 < n) (t u : ℝ) :
    (joint n (phasePoint t,phasePoint u)).re =
      Real.cos (t * Real.log n - u * Real.log (n+2 : ℕ)) := by
  have h1 : ((n-1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast Nat.sub_add_cancel hn
  have h2 : ((n+1 : ℕ) : ℝ) + 1 = (n+2 : ℕ) := by push_cast; ring
  simp only [joint, chi_orbit, h1, h2, ZeroOrdinate.phase, ← Complex.exp_conj,
    ← Complex.exp_add]
  rw [show (↑(Real.log n * t) : ℂ) * Complex.I +
      conj ((↑(Real.log (n+2 : ℕ) * u) : ℂ) * Complex.I) =
      (↑(t * Real.log n - u * Real.log (n+2 : ℕ)) : ℂ) * Complex.I by
        simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_sub,
          Complex.ofReal_mul]
        ring]
  rw [Complex.exp_re]
  simp only [Complex.mul_I_re,Complex.ofReal_im,neg_zero,Real.exp_zero,
    Complex.mul_I_im,Complex.ofReal_re,one_mul]

/-- Equation (J) retains the midpoint as well as the gap. -/
theorem midpoint {n : ℕ} (hn : 0 < n) (t u : ℝ) :
    (joint n (phasePoint t,phasePoint u)).re =
      Real.cos ((t-u) * Real.log (Real.sqrt ((n:ℝ) * ((n:ℝ)+2))) -
        (t+u)/2 * Real.log (1 + 2/(n:ℝ))) := by
  rw [joint_phase hn]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hh : 1 + 2/(n:ℝ) = ((n:ℝ)+2)/n := by rw [add_div,div_self hn'.ne']
  rw [hh,Real.log_div (by positivity) hn'.ne',Real.log_sqrt (by positivity),
    Real.log_mul hn'.ne' (by positivity)]
  push_cast
  congr 1
  ring

/-- A simultaneous positive alignment for every site in a finite set,
with arbitrary tolerance and lower height. -/
theorem align (S : Finset ℕ) (hS : ∀ n ∈ S, 0 < n) (A : ℝ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ ρ σ : ℂ, IsNontrivialZero ρ ∧ IsNontrivialZero σ ∧ 0 < ρ.im ∧
      A < ρ.im ∧ ρ.im < σ.im ∧ ∀ n ∈ S,
        1 - ε < Real.cos (ρ.im * Real.log n - σ.im * Real.log (n+2 : ℕ)) := by
  let U : Set (PrimeTorus × PrimeTorus) :=
    ⋂ n ∈ S, {z | 1 - ε < (joint n z).re}
  have hu : IsOpen U := isOpen_biInter_finset fun n _ =>
    isOpen_lt continuous_const (Complex.continuous_re.comp (joint_continuous n))
  have hn : U.Nonempty := by
    refine ⟨(phasePoint 0,phasePoint 0),?_⟩
    simp only [U,mem_iInter,mem_ofPred_eq]
    intro n hn
    rw [joint_phase (hS n hn)]
    simpa using he
  obtain ⟨ρ,σ,hp,hs,ht,ha,hb,h⟩ := two_hits hu hn A
  refine ⟨ρ,σ,hp,hs,ht,ha,hb,?_⟩
  intro n hn
  rw [← joint_phase (hS n hn)]
  exact mem_iInter.mp (mem_iInter.mp h n) hn

/-- Even prime starts with both distance-two neighbors composite have
arbitrarily accurate high alignments in (J), with a zero arithmetic bit. -/
theorem isolated_align (B : ℕ) (A : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ p > B, p.Prime ∧ ¬ (p-2).Prime ∧ ¬ (p+2).Prime ∧ TwinDelta.down p = 0 ∧
      ∃ ρ σ : ℂ, IsNontrivialZero ρ ∧ IsNontrivialZero σ ∧ 0 < ρ.im ∧
        A < ρ.im ∧ ρ.im < σ.im ∧
        1 - ε < Real.cos (ρ.im * Real.log p - σ.im * Real.log (p+2 : ℕ)) := by
  obtain ⟨p,hp,hprime,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq
    (B + 12) (q := 15) (a := 7) (by decide) (by decide)
  change p % 15 = 7 % 15 at hmod
  have hl : ¬ (p-2).Prime := by
    intro h
    have hd : 5 ∣ p-2 := by omega
    have := (Nat.dvd_prime h).mp hd
    omega
  have hr : ¬ (p+2).Prime := by
    intro h
    have hd : 3 ∣ p+2 := by omega
    have := (Nat.dvd_prime h).mp hd
    omega
  refine ⟨p,by omega,hprime,hl,hr,?_,?_⟩
  · rw [TwinDelta.down_eq (by omega)]
    simp [TwinDelta.bit,hr]
  · obtain ⟨ρ,σ,h1,h2,h3,h4,h5,h6⟩ :=
      align {p} (by simpa using hprime.pos) A he
    exact ⟨ρ,σ,h1,h2,h3,h4,h5,h6 p (by simp)⟩

open WeightedCollision ZetaWeightedCollision in
/-- At arbitrary diverging dyadic resolutions the repeated-ordinate
detector has the same limit. A single exact collision prevents decay. -/
theorem regular_collision_limit (rh : RiemannHypothesis) {r : ℕ → ℕ}
    (hr : Tendsto r atTop atTop) :
    Tendsto (fun k => ZetaWeightedCollision.test (r k)) atTop (𝓝 0) ↔
      Function.Injective ZetaWeightedCollision.height := by
    have hw := fun i : Occ => weight_pos (height i)
    have hs := weight_summable (ZetaWeightedCollision.summable rh)
    constructor
    · intro ht i j he
      by_contra hn
      have h0 : 0 < 2 * (weight (height i) * weight (height j)) :=
        mul_pos (by norm_num) (mul_pos (hw i) (hw j))
      have hu := ge_of_tendsto ht (Eventually.of_forall fun k =>
        repeated_lower hw hs hn he (r k))
      exact h0.not_ge hu
    · intro h
      exact ((simple_iff height hw hs).mp h).comp hr

/-- An arbitrary schedule of increasing lower cutoffs, growing finite
test sets and shrinking tolerances. The chosen pairs strictly interlace. -/
theorem scheduled (S : ℕ → Finset ℕ) (hS : ∀ k, ∀ n ∈ S k, 0 < n)
    (A ε : ℕ → ℝ) (he : ∀ k, 0 < ε k) :
    ∃ ρ σ : ℕ → ℂ, ∀ k, IsNontrivialZero (ρ k) ∧ IsNontrivialZero (σ k) ∧
      0 < (ρ k).im ∧ A k < (ρ k).im ∧ (ρ k).im < (σ k).im ∧
      (σ k).im < (ρ (k+1)).im ∧ ∀ n ∈ S k,
      1 - ε k < Real.cos ((ρ k).im * Real.log n - (σ k).im * Real.log (n+2 : ℕ)) := by
  choose f g h using fun (k : ℕ) (a : ℝ) => align (S k) (hS k) a (he k)
  let gate : ℕ → ℝ := Nat.rec (motive := fun _ => ℝ) (A 0)
    (fun i a => max (A (i+1)) (g i a).im)
  have hgate (k : ℕ) : A k ≤ gate k := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_left _ _
  refine ⟨fun k => f k (gate k),fun k => g k (gate k),?_⟩
  intro k
  obtain ⟨hp,hs,ht,ha,hb,hw⟩ := h k (gate k)
  have hle : (g k (gate k)).im ≤ gate (k+1) := le_max_right _ _
  exact ⟨hp,hs,ht,(hgate k).trans_lt ha,hb,
    hle.trans_lt (h (k+1) (gate (k+1))).2.2.2.1,hw⟩

open ZetaWeightedCollision in
/-- Any summable envelope over occurrences controls a moving high tail.
In particular it permits arbitrarily many aligned individual pairs. -/
theorem regular_tail {A : ℕ → ℝ} (ha : Tendsto A atTop atTop)
    (w : Occ × Occ → ℝ) (hw : Summable w)
    (F : ℕ → Occ × Occ → ℝ) (hb : ∀ k p, ‖F k p‖ ≤ w p)
    (hs : ∀ k p, height p.1 ≤ A k → height p.2 ≤ A k → F k p = 0) :
    Tendsto (fun k => ∑' p, F k p) atTop (𝓝 0) := by
  suffices Tendsto (fun k => ∑' p, F k p) atTop (𝓝 (∑' _ : Occ × Occ, (0:ℝ))) by
    simpa using this
  refine tendsto_tsum_of_dominated_convergence hw ?_ (Eventually.of_forall hb)
  intro p
  refine (tendsto_const_nhds (x := (0:ℝ))).congr' ?_
  filter_upwards [ha.eventually (eventually_ge_atTop (height p.1)),
    ha.eventually (eventually_ge_atTop (height p.2))] with k h₁ h₂
  exact (hs k p h₁ h₂).symm

run_cmd do
  for decl in [``orthogonal,
      ``tail_hit,
      ``two_hits,
      ``joint_continuous,
      ``joint_phase, ``midpoint,
      ``align,
      ``isolated_align,
      ``regular_collision_limit,
      ``scheduled, ``regular_tail] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.SignedPhaseCollisions
end
