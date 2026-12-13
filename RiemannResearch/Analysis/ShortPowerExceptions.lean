import RiemannResearch.Analysis.DiskPowerExceptions
import RiemannResearch.Analysis.ShortPowerOverflow
import RiemannResearch.Analysis.ShortPowerRectangle
import RiemannResearch.Analysis.NegativeRectangleHorizon
import RiemannResearch.Analysis.ReflectedPassageGrowth
import RiemannResearch.Analysis.ActualZeroCoshMass
import RiemannResearch.Analysis.FiniteMarkedPrimePrefix
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# How many positive readings must be large?

The frequency set is exactly the original short list. Allow a moving
exponential threshold and charge only the number of exceptions. A single
fixed left zero forces polynomially many exceptions at every large height.
The exponent comes from the actual Ingham estimate in NegativeRectangleHorizon.
No upper bound on the size of an exceptional reading is required.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate DiskPowerDetection PrimePhasePassage.SharedArray

def shortExceedances (T b : ℝ) : Finset ℕ :=
  (shortFrequencies T).filter fun m =>
    T^2 * Real.exp (m * (Real.log T)^2 * b) < powerReading T m

/-- The normalized *signed* rectangle, including the discarded upward edge.
A nonexception has cost at most (T² + R) exp(-a u) at a radial gap a. -/
private theorem normalized_reading_le {T D b a : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hD : b + a ≤ D) {m : ℕ} (hm : 0 < m)
    (hh : powerReading T m ≤ T^2 * Real.exp (m * (Real.log T)^2 * b)) :
    Real.exp (-(m * (Real.log T)^2 * D)) *
      (landauSum T (-(m * (Real.log T)^2))).re ≤
      Real.exp (-(a * (Real.log T)^2)) * (T^2 + markedPrefixRadius 2) := by
  let u := (Real.log T)^2
  have hu : 0 ≤ u := sq_nonneg _
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmu : u ≤ m*u := le_mul_of_one_le_left hu hm'
  have hr := markedPrefixRadius_nonneg (q := 2) le_rfl
  have he := (abs_le.mp ((Complex.abs_re_le_norm _).trans
    (short_trace_error T (show 0 ≤ (m:ℝ) * u by positivity)))).2
  rw [Complex.sub_re] at he
  change (landauSum T (-(m*u))).re - powerReading T m ≤ markedPrefixRadius 2 at he
  have h₁ : Real.exp (-(m*u*D)) * Real.exp (m*u*b) ≤ Real.exp (-(a*u)) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ (m:ℝ)*u),
      mul_le_mul_of_nonneg_right hmu ha]
  have h₂ : Real.exp (-(m*u*D)) ≤ Real.exp (-(a*u)) := by
    exact (le_mul_of_one_le_right (Real.exp_pos _).le
      (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ (m:ℝ)*u*b))).trans h₁
  change powerReading T m ≤ T^2 * Real.exp (m*u*b) at hh
  calc
    _ ≤ Real.exp (-(m*u*D)) * (T^2 * Real.exp (m*u*b) + markedPrefixRadius 2) :=
      mul_le_mul_of_nonneg_left (by change (landauSum T (-(m*u))).re ≤ _; linarith only [he,hh])
        (Real.exp_pos _).le
    _ ≤ _ := by
      change _ ≤ Real.exp (-(a*u)) * _
      linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg T),
        mul_le_mul_of_nonneg_right h₂ hr]

/-- Any exceptional set is large enough for the disk inequality if, outside
it, the normalized full signed trace satisfies the indicated upper bound.
This allows comparisons with earlier powers as well as absolute readings. -/
theorem short_exception_budget_of_normalized {T b δ a C : ℝ} (E : Finset ℕ)
    (ha : 0 < a) {ρ : ℂ} (hρ : ρ ∈ cutoff T) (hd : max b δ + a ≤ 1 / 2 - ρ.re)
    (hc : (Ncount 0 T : ℝ) + C < Real.exp (a * (Real.log T)^2) / 16)
    (hupp : ∀ D : ℝ, b + a ≤ D → (∀ c : Copies T, 1/2 - c.1.1.re ≤ D) →
      ∀ m ∈ shortFrequencies T, m ∉ E →
        Real.exp (-(m * (Real.log T)^2 * D)) *
          (landauSum T (-(m * (Real.log T)^2))).re ≤
          Real.exp (-(a * (Real.log T)^2)) * C) :
    T * Real.exp (-Real.sqrt (Real.log T)) <
      8 * strictTail T δ * (1 + 2 * (E.card : ℝ)) := by
  classical
  let u := (Real.log T)^2
  have hu : 0 ≤ u := sq_nonneg _
  let d : Copies T → ℝ := fun c => 1 / 2 - c.1.1.re
  let w : Copies T := ⟨⟨ρ,hρ⟩,⟨0,multiplicity_pos hρ⟩⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ d
    (show (Finset.univ : Finset (Copies T)).Nonempty from ⟨w,Finset.mem_univ _⟩)
  have hdi : max b δ + a ≤ d i := hd.trans (hi w (Finset.mem_univ w))
  have h₁ : b + a ≤ d i := (add_le_add (le_max_left _ _) le_rfl).trans hdi
  have h₂ : δ + a ≤ d i := (add_le_add (le_max_right _ _) le_rfl).trans hdi
  let s := Finset.univ.filter (fun c => δ < d c)
  let z : Copies T → ℂ := fun c => scaledResidue u (d i) c.1.1
  have hz (j : Copies T) : ‖z j‖ ≤ 1 := by
    dsimp only [z]
    rw [scaledResidue_norm, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos hu (sub_nonpos.mpr (hi j (Finset.mem_univ _)))
  have he : ‖z i‖ = 1 := by
    simp only [z, scaledResidue_norm, d, sub_self, mul_zero, Real.exp_zero]
  have hs : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by linarith only [h₂, ha]⟩
  let L := ⌊T * Real.exp (-Real.sqrt (Real.log T))⌋₊
  have htest (m : ℕ) (hm : 0 < m) (hl : m < L+1) (hn : m ∉ E) :
      (∑ j : ↥s, (z j ^ m).re) ≤ 1/16 := by
    have hmL : m ∈ shortFrequencies T :=
      Finset.mem_Icc.mpr ⟨hm,Nat.le_of_lt_succ hl⟩
    have hsmall (j : Copies T) (hj : j ∉ s) : ‖z j ^ m‖ ≤ Real.exp (-(a*u)) := by
      have hj' : d j ≤ δ :=
        le_of_not_gt (fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
      rw [norm_pow]
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      rw [pow_succ]
      apply (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hz j))).trans
      dsimp only [z]
      rw [scaledResidue_norm,Real.exp_le_exp]
      change u * (d j - d i) ≤ _
      linarith only [mul_le_mul_of_nonneg_left (show d j - d i ≤ -a by linarith only [h₂,hj']) hu]
    apply (subset_sum_le s z m (Real.exp_pos _).le hsmall).trans
    dsimp only [z]
    rw [scaledResidue_power_sum,card_copies]
    have hmain := hupp (d i) h₁ (fun j => hi j (Finset.mem_univ _)) m hmL hn
    have hprod : Real.exp (-(a*u)) * (Real.exp (a*u) / 16) = 1/16 := by
      rw [← mul_div_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero]
    dsimp only [u] at hprod ⊢
    linarith only [hmain,hprod,mul_lt_mul_of_pos_left hc (Real.exp_pos (-(a * (Real.log T)^2)))]
  have hg := exceptional_power_budget (L+1) (fun j : ↥s => z j) (fun j => hz j)
    ⟨i,hs⟩ he E htest
  rw [Fintype.card_coe,Nat.cast_succ] at hg
  have hs' : (s.card:ℝ) ≤ strictTail T δ := left_copies_le_strictTail T δ
  exact (Nat.lt_floor_add_one _).trans_le (hg.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs' (by norm_num)) (by positivity)))

/-- A fixed witness, arbitrary thresholds below it, and an arbitrary
exception set determined by the readings themselves. -/
theorem short_exception_budget {T b δ a : ℝ} (hb : 0 ≤ b) (ha : 0 < a)
    {ρ : ℂ} (hρ : ρ ∈ cutoff T) (hd : max b δ + a ≤ 1 / 2 - ρ.re)
    (hc : (Ncount 0 T : ℝ) + T^2 + markedPrefixRadius 2 <
      Real.exp (a * (Real.log T)^2) / 16) :
    T * Real.exp (-Real.sqrt (Real.log T)) <
      8 * strictTail T δ * (1 + 2 * ((shortExceedances T b).card : ℝ)) := by
  rw [add_assoc] at hc
  refine short_exception_budget_of_normalized _ ha hρ hd hc ?_
  intro D hD _ m hm hn
  exact normalized_reading_le hb ha.le hD (Finset.mem_Icc.mp hm).1
    (le_of_not_gt fun h => hn (Finset.mem_filter.mpr ⟨hm,h⟩))

/-- At every large height there are more than T^κ violations whenever
b < d and κ < 4d/(3-2d) for one fixed left displacement d. The upper bound on
each permitted reading may depend exponentially on its own power. -/
theorem eventually_many_short_exceedances {B : ℝ} {ρ : ℂ} (hρ : ρ ∈ cutoff B)
    {b κ : ℝ} (hb : 0 ≤ b) (hk : 0 ≤ κ) (hd : b < 1/2 - ρ.re)
    (hκ : 3 * κ / (4 + 2 * κ) < 1/2 - ρ.re) :
    ∀ᶠ T : ℝ in atTop, Real.exp (κ * Real.log T) < ((shortExceedances T b).card : ℝ) := by
  obtain ⟨δ,hδ,hd'⟩ := exists_between hκ
  have hp : 0 < δ := lt_of_le_of_lt (by positivity) hδ
  let a := 1/2 - ρ.re - max b δ
  have ha : 0 < a := sub_pos.mpr (max_lt hd hd')
  filter_upwards [eventually_ge_atTop B, eventually_count_sq_radius_lt_exp ha,
    eventually_strictTail_power_saving hp hk hδ] with T hT hc hsave
  have hw := ActualZeroCoshMass.cutoff_subset_of_le hT hρ
  have he := short_exception_budget hb ha hw
    (show max b δ + a ≤ 1/2 - ρ.re by unfold a; linarith) hc
  have ht : 0 ≤ strictTail T δ :=
    (Nat.cast_nonneg _).trans (left_copies_le_strictTail T δ)
  by_contra! h
  exact he.not_ge ((mul_le_mul_of_nonneg_left
    (show 1 + 2 * ((shortExceedances T b).card : ℝ) ≤ 1 + 2 * Real.exp (κ * Real.log T)
      by linarith only [h]) (by positivity : 0 ≤ 8 * strictTail T δ)).trans hsave)

/-- A polynomial count certificate confines every zero to a closed strip. -/
theorem displacement_le_of_few_exceedances {b κ : ℝ} (hb : 0 ≤ b) (hk : 0 ≤ κ)
    (h : ∃ᶠ T : ℝ in atTop, ((shortExceedances T b).card : ℝ) ≤ Real.exp (κ * Real.log T)) :
    maximalDisplacement ≤ max b (3 * κ / (4 + 2 * κ)) := by
  have hf {T : ℝ} {ρ : ℂ} (hρ : ρ ∈ cutoff T) : 1/2 - ρ.re ≤ max b (3 * κ / (4 + 2 * κ)) := by
    by_contra! hno
    obtain ⟨hd,hκ⟩ := max_lt_iff.mp hno
    obtain ⟨U,hu,hl⟩ := (h.and_eventually
      (eventually_many_short_exceedances hρ hb hk hd hκ)).exists
    exact hl.not_ge hu
  apply csSup_le (show positiveDisplacements.Nonempty from ⟨0,Or.inl rfl⟩)
  rintro _ (rfl | ⟨T,ρ,hρ,rfl⟩)
  · exact hb.trans (le_max_left _ _)
  · have h₁ := hf hρ
    have h₂ := hf (reflect_mem hρ)
    rw [Zeta23.reflect_re] at h₂
    exact abs_le.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩

/-- Both allowances can vary with the height. No sign condition is
needed. The same cofinal sequence works for every fixed strip. -/
theorem positivePowerMass_of_few_exceedances {b κ : ℝ → ℝ}
    (hb : Tendsto b atTop (𝓝 0)) (hk : Tendsto κ atTop (𝓝 0))
    (hf : ∃ᶠ T : ℝ in atTop,
      ((shortExceedances T (b T)).card : ℝ) ≤ Real.exp (κ T * Real.log T)) :
    ∀ᶠ T : ℝ in atTop, positivePowerMass T ≤ T^2 := by
  apply eventually_positivePowerMass_le
  apply maximalDisplacement_eq_zero_iff_RH.mp
  refine le_antisymm ?_ maximalDisplacement_nonneg
  by_contra! hd
  obtain ⟨ε,hε,hε'⟩ := exists_between hd
  have hc : ∃ᶠ T : ℝ in atTop,
      ((shortExceedances T ε).card : ℝ) ≤ Real.exp (ε * Real.log T) := by
    apply (hf.and_eventually ((hb.eventually_lt_const hε).and
      ((hk.eventually_lt_const hε).and (eventually_ge_atTop (1:ℝ))))).mono
    rintro T ⟨hT,h₁,h₂,ht⟩
    have hs : shortExceedances T ε ⊆ shortExceedances T (b T) := by
      intro m hm
      obtain ⟨hl,hu⟩ := Finset.mem_filter.mp hm
      refine Finset.mem_filter.mpr ⟨hl,lt_of_le_of_lt ?_ hu⟩
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h₁.le (by positivity))) (sq_nonneg T)
    exact (Nat.cast_le.mpr (Finset.card_le_card hs)).trans
      (hT.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h₂.le (Real.log_nonneg ht))))
  exact hε'.not_ge ((displacement_le_of_few_exceedances hε.le hε.le hc).trans
    (max_le le_rfl ((div_le_iff₀ (by positivity : 0 < 4 + 2 * ε)).mpr
      (by nlinarith only [hε,sq_nonneg ε]))))

/-- A single relaxed test. Up to exp(√log T) readings may have arbitrary
size, and every other reading may use exponential slack in its own m. -/
theorem cofinal_relaxed_short_iff_RH :
    (∃ᶠ T : ℝ in atTop,
      ((shortExceedances T (1 / Real.sqrt (Real.log T))).card : ℝ) ≤
        Real.exp (Real.sqrt (Real.log T))) ↔ RiemannHypothesis := by
  have hs : Tendsto (fun T : ℝ => Real.sqrt (Real.log T)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (b^2)] with T hT
    exact Real.le_sqrt_of_sq_le hT
  have ht := (tendsto_const_nhds (x := (1:ℝ))).div_atTop hs
  constructor
  · intro h
    apply cofinal_positivePowerMass_iff_RH.mp
    apply Filter.Eventually.frequently
    apply positivePowerMass_of_few_exceedances ht ht
    apply (h.and_eventually (eventually_gt_atTop (1:ℝ))).mono
    rintro T ⟨hT,hl⟩
    have hp := Real.sqrt_pos.mpr (Real.log_pos hl)
    have hid : 1 / Real.sqrt (Real.log T) * Real.log T = Real.sqrt (Real.log T) := by
      rw [one_div, inv_mul_eq_div, div_eq_iff hp.ne', ← sq, Real.sq_sqrt (Real.log_pos hl).le]
    simpa only [hid] using hT
  · intro h
    apply Filter.Eventually.frequently
    filter_upwards [eventually_positivePowerMass_le h] with T hT
    have he : shortExceedances T (1 / Real.sqrt (Real.log T)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro m hm
      obtain ⟨hl,hu⟩ := Finset.mem_filter.mp hm
      have hle : powerReading T m ≤ T^2 := (le_max_left _ _).trans
        ((Finset.single_le_sum (f := fun k => max (powerReading T k) 0)
          (fun _ _ => le_max_right _ _) hl).trans hT)
      exact hu.not_ge (hle.trans (le_mul_of_one_le_right (sq_nonneg T)
        (Real.one_le_exp_iff.mpr (by positivity))))
    rw [he,Finset.card_empty,Nat.cast_zero]
    exact (Real.exp_pos _).le

/-- A lower bound from the cap on the *readings*, after taking their
positive parts. This is different from the cap on individual atoms. -/
theorem shortExceedances_le_mass {T : ℝ} (hT : 0 < T) :
    ((shortExceedances T 0).card : ℝ) ≤ positivePowerMass T / T^2 := by
  apply (le_div_iff₀ (sq_pos_of_pos hT)).mpr
  calc
    _ = ∑ _m ∈ shortExceedances T 0, T^2 := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ m ∈ shortExceedances T 0, max (powerReading T m) 0 := by
      apply Finset.sum_le_sum
      intro m hm
      have hu := (Finset.mem_filter.mp hm).2
      rw [mul_zero, Real.exp_zero, mul_one] at hu
      exact hu.le.trans (le_max_left _ _)
    _ ≤ positivePowerMass T := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun _ _ _ => le_max_right _ _)

/-- In the other case the normalized mass actually escapes to infinity.
This rules out a positive, finite intermediate liminf. -/
theorem positivePowerMass_div_sq_of_not_RH (h : ¬ RiemannHypothesis) :
    Tendsto (fun T : ℝ => positivePowerMass T / T^2) atTop atTop := by
  have hd : 0 < maximalDisplacement := lt_of_le_of_ne maximalDisplacement_nonneg
    (Ne.symm (mt maximalDisplacement_eq_zero_iff_RH.mp h))
  have he : ∀ᶠ T : ℝ in atTop, Real.exp (maximalDisplacement * Real.log T) <
      ((shortExceedances T 0).card : ℝ) := by
    by_contra hn
    have hf : ∃ᶠ T : ℝ in atTop, ((shortExceedances T 0).card : ℝ) ≤
        Real.exp (maximalDisplacement * Real.log T) := by
      simpa only [Filter.Frequently,not_le] using hn
    have hh := displacement_le_of_few_exceedances le_rfl hd.le hf
    exact (max_lt hd (show 3 * maximalDisplacement / (4 + 2 * maximalDisplacement) < maximalDisplacement by
      apply (div_lt_iff₀ (by positivity : 0 < 4 + 2 * maximalDisplacement)).mpr
      nlinarith only [hd,sq_nonneg maximalDisplacement])).not_ge hh
  have ht := Real.tendsto_exp_atTop.comp (Real.tendsto_log_atTop.const_mul_atTop hd)
  apply tendsto_atTop.mpr
  intro C
  filter_upwards [he,eventually_gt_atTop (0:ℝ),ht.eventually_ge_atTop C] with T h₁ h₂ h₃
  exact h₃.trans (h₁.le.trans (shortExceedances_le_mass h₂))

/-- The remaining signed mass by itself has the same dichotomy. -/
theorem positiveOverflowMass_div_sq_of_not_RH (h : ¬ RiemannHypothesis) :
    Tendsto (fun T : ℝ => positiveOverflowMass T / T^2) atTop atTop := by
  have he := positivePowerMass_sub_overflow_tendsto.eventually_lt_const zero_lt_one
  apply tendsto_atTop.mpr
  intro C
  filter_upwards [he,(positivePowerMass_div_sq_of_not_RH h).eventually_ge_atTop (C+1)]
    with T h₁ h₂
  rw [sub_div] at h₁
  linarith only [h₁,h₂]

#print axioms positivePowerMass_div_sq_of_not_RH
#print axioms positiveOverflowMass_div_sq_of_not_RH

#print axioms positivePowerMass_of_few_exceedances
#print axioms cofinal_relaxed_short_iff_RH

#print axioms short_exception_budget
#print axioms eventually_many_short_exceedances
#print axioms displacement_le_of_few_exceedances

end RiemannResearch.Analysis.PrimeCountingWindow
