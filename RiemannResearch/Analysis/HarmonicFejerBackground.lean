/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.HarmonicSubcriticalBands
import RiemannResearch.Analysis.HarmonicCutoffTransfer
import RiemannResearch.Analysis.CircleHarmonicLimits
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualSinePalmThreePrimeFirstGap
import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Analysis.DyadicParetoGap
import RiemannResearch.Analysis.InfiniteDyadicPrimePath
import RiemannResearch.Analysis.DyadicGapRoundingThreshold
import RiemannResearch.Analysis.FejerFrequencyGrid
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform Fejér background for an independent occurrence

Source: the requested Haar–FMZ to Pareto comparison and the harmonic
band theorem in HarmonicSubcriticalBands. The dyadic empirical measure uses
analytic labels. The diagonal term is kept before any estimates.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.HarmonicGap
open ActualZeroOrdinate HorizontalCircle ZeroOrdinate FejerFrequencyGrid
open ParetoGap MontgomeryPositiveGap
open InfiniteDyadicPrimePath (count count_atTop)

/-- The number of bins is chosen so that every difference frequency in the
Fejér kernel is in the same subcritical band. -/
def bins (α b T : ℝ) : ℕ := ⌊b * unfoldingScale T / α⌋₊

theorem bins_grow {α b : ℝ} (ha : 0 < α) (hb : 0 < b) :
    Tendsto (bins α b) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((scale_limit.const_mul_atTop hb).atTop_div_const ha)

theorem bins_le {α b T : ℝ} (ha : 0 < α) (hb : 0 < b) (ht : 1 < T) :
    2 * Real.pi * α * (bins α b T : ℝ) ≤ b * Real.log T := by
  have h := Nat.floor_le (div_nonneg (mul_nonneg hb.le (positive_scale ht).le) ha.le)
  have hh := (le_div_iff₀ ha).mp h
  change ↑(bins α b T) * α ≤ b * unfoldingScale T at hh
  rw [unfoldingScale,← mul_div_assoc] at hh
  exact (show 2 * Real.pi * α * (bins α b T : ℝ) =
    ((bins α b T : ℝ) * α) * (2 * Real.pi) by ring).trans_le
      ((le_div_iff₀ (by positivity)).mp hh)

def height (T : ℝ) (j : ℕ) := ThreePrimeFirstGap.ordinate (Ncount 0 T + j)

/-- The exact raw harmonic over the dyadic occurrence sample. -/
theorem dyadic_phase_sum {T : ℝ} (ht : 0 ≤ T) (u : ℝ) :
    ∑ j ∈ Finset.range (count T), phase u (height T j) =
      ordinateSum (2*T) u - ordinateSum T u := by
  have hs (S : ℝ) : ordinateSum S u = ∑ j ∈ Finset.range (Ncount 0 S),
      phase u (ThreePrimeFirstGap.ordinate j) := by
    rw [← cutoffOrdinate_phase_sum]
    exact Finset.sum_congr rfl fun j hj => by
      rw [ThreePrimeFirstGap.ordinate_eq_cutoff (Finset.mem_range.mp hj)]
  rw [hs,hs,Ncount_add (a := 0) (b := T) (c := 2*T) ht (by linarith),
    Finset.sum_range_add,add_sub_cancel_left]
  rfl

/-- Fourier contribution with the constant coefficient removed. -/
def angularBias (F : ℝ → ℝ → ℂ) (α T : ℝ) (M : ℕ) (z : ℝ) :=
  (∑ i : Fin M, ∑ j : Fin M, if i = j then 0 else
    (phase (2 * ((i.val : ℝ) - j.val)) z *
      (2 * F (2*T) (freq α ((i.val : ℤ) - j.val)) -
        F T (freq α ((i.val : ℤ) - j.val)))).re) / (M : ℝ)^2

/-- Average against an independent dyadic occurrence. The shift may depend
on the anchor. Repeated ordinates retain their full analytic multiplicity. -/
def independent (α T : ℝ) (M : ℕ) (z : ℝ) :=
  ParetoGap.mean T fun j => gridKernel M (Real.pi * α * height T j + z)

private theorem cos_sum {T : ℝ} (ht : 1 < T) (α z : ℝ) {M : ℕ} (i j : Fin M) :
    (∑ n ∈ Finset.range (count T),
      Real.cos (((i.val : ℝ) - j.val) * (2 * (Real.pi * α * height T n + z)))) =
    (if i = j then (count T : ℝ) else 0) + T *
    (if i = j then 0 else
      (phase (2 * ((i.val : ℝ) - j.val)) z *
        (2 * HorizontalCircle.ordinate (2*T) (freq α ((i.val : ℤ) - j.val)) -
          HorizontalCircle.ordinate T (freq α ((i.val : ℤ) - j.val)))).re) := by
  by_cases hij : i = j
  · simp [hij]
  rw [if_neg hij,if_neg hij,zero_add]
  let u := freq α ((i.val : ℤ) - j.val)
  let v := 2 * ((i.val : ℝ) - j.val)
  have hp : 0 < T := zero_lt_one.trans ht
  have hid : (T : ℂ) * (2 * HorizontalCircle.ordinate (2*T) u -
      HorizontalCircle.ordinate T u) = ordinateSum (2*T) u - ordinateSum T u := by
    have hx : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    unfold HorizontalCircle.ordinate
    push_cast
    field_simp
  calc
    _ = (∑ n ∈ Finset.range (count T), phase v z * phase u (height T n)).re := by
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro n _
      have he : phase v z * phase u (height T n) =
          phase 1 (((i.val : ℝ)-j.val) * (2*(Real.pi*α*height T n+z))) := by
        unfold phase v u freq
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [he,phase,one_mul,Complex.exp_ofReal_mul_I_re]
    _ = _ := by
      rw [← Finset.mul_sum,dyadic_phase_sum hp.le,← hid,mul_left_comm,
        Complex.re_ofReal_mul]

/-- Exact removal of the independent background. -/
theorem independent_eq {T : ℝ} (ht : 1 < T) (hc : 0 < count T) (α : ℝ)
    {M : ℕ} (hm : 0 < M) (z : ℝ) :
    independent α T M z = 1 / (M : ℝ) +
      T / count T * angularBias HorizontalCircle.ordinate α T M z := by
  unfold independent ParetoGap.mean
  simp_rw [gridKernel_eq_cosAverage]
  rw [← Finset.sum_div,Finset.sum_comm]
  simp_rw [show ∀ i : Fin M,
      (∑ n ∈ Finset.range (count T), ∑ j : Fin M,
        Real.cos (((i.val : ℝ)-j.val)*(2*(Real.pi*α*height T n+z)))) =
      ∑ j : Fin M, ∑ n ∈ Finset.range (count T),
        Real.cos (((i.val : ℝ)-j.val)*(2*(Real.pi*α*height T n+z))) from
          fun i => Finset.sum_comm,cos_sum ht α z,Finset.sum_add_distrib,← Finset.mul_sum]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  unfold angularBias
  have hm' : (M : ℝ) ≠ 0 := by positivity
  have hc' : (count T : ℝ) ≠ 0 := by positivity
  field_simp

theorem angular_split (α T : ℝ) (M : ℕ) (z : ℝ) :
    angularBias landau α T M z =
      angularBias HorizontalCircle.ordinate α T M z + angularBias correction α T M z := by
  unfold angularBias
  rw [← add_div,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split
  · simp
  rw [landau_split,landau_split,← Complex.add_re]
  congr 1
  ring

theorem angularBound (F : ℝ → ℝ → ℂ) {α T ε : ℝ} {M : ℕ} (he : 0 < ε)
    (hf : ∀ i j : Fin M, i ≠ j →
      ‖2 * F (2*T) (freq α ((i.val:ℤ)-j.val)) - F T (freq α ((i.val:ℤ)-j.val))‖ ≤ ε)
    (z : ℝ) : |angularBias F α T M z| ≤ ε := by
  unfold angularBias
  by_cases hM : M = 0
  · simp [hM,he.le]
  rw [abs_div,abs_of_nonneg (sq_nonneg (M:ℝ)),div_le_iff₀ (by positivity)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin M, ∑ _j : Fin M, ε := by
      apply Finset.sum_le_sum
      intro i _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro j _
      split
      · simpa using he.le
      rename_i hij
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul,phase_norm,one_mul]
      exact hf i j hij
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

/-- Uniform signed control, including arbitrary shifts chosen after observing
the first label. No exceptional set depends on the shift or the bin count. -/
theorem angular_tails {α b : ℝ} (ha : 0 < α) (hb : 0 < b) (hs : ThreeSums b α)
    (F : ℝ → ℝ → ℂ)
    (hF : F = landau ∨ F = HorizontalCircle.ordinate ∨ F = correction) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ M : ℕ, M ≤ bins α b T → ∀ z : ℝ,
      |angularBias F α T M z| ≤ ε := by
  have ht : Tendsto (fun T : ℝ => 2*T) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2)
  have h := hs (ε/3) (by positivity)
  filter_upwards [h, ht.eventually h, eventually_gt_atTop (1:ℝ)] with T h1 h2 hT M hm z
  have hp : 0 < T := zero_lt_one.trans hT
  have hf (i j : Fin M) (hij : i ≠ j) :
      ‖2 * F (2*T) (freq α ((i.val:ℤ)-j.val)) - F T (freq α ((i.val:ℤ)-j.val))‖ ≤ ε := by
    let k := (i.val : ℤ) - j.val
    have hk : k ≠ 0 := sub_ne_zero.mpr fun he =>
      hij (Fin.ext (by exact_mod_cast he))
    have hu : |freq α k| ≤ b * Real.log T := by
      have hi : (i.val : ℝ) ≤ bins α b T := by exact_mod_cast i.isLt.le.trans hm
      have hj : (j.val : ℝ) ≤ bins α b T := by exact_mod_cast j.isLt.le.trans hm
      have hle : |(k : ℝ)| ≤ bins α b T := by
        unfold k
        push_cast
        exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) i.val],
          by linarith [Nat.cast_nonneg (α:=ℝ) j.val]⟩
      rw [freq, mul_right_comm, abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi*α)]
      exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans (bins_le ha hb hT)
    have h1' := h1 k hk hu
    have h2' := h2 k hk (hu.trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log hp (by linarith)) hb.le))
    have hx : ‖F T (freq α k)‖ < ε/3 ∧ ‖F (2*T) (freq α k)‖ < ε/3 := by
      rcases hF with rfl|rfl|rfl
      · exact ⟨h1'.1,h2'.1⟩
      · exact ⟨h1'.2.1,h2'.2.1⟩
      · exact ⟨h1'.2.2,h2'.2.2⟩
    apply (norm_sub_le _ _).trans
    rw [norm_mul,Complex.norm_ofNat]
    change 2 * ‖F (2*T) (freq α k)‖ + ‖F T (freq α k)‖ ≤ ε
    linarith only [hx.1,hx.2]
  exact angularBound F he hf z

/-- Relative convergence to 1/M, uniform even in the location of the grid. -/
theorem independent_relative {α b : ℝ} (ha : 0 < α) (hb : 0 < b) (hs : ThreeSums b α)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ M : ℕ, 0 < M → M ≤ bins α b T → ∀ z : ℝ,
      |(M : ℝ) * independent α T M z - 1| ≤ ε := by
  let K := b * (2 * Real.pi + 1) / (2 * Real.pi * α)
  have hk : 0 < K := by unfold K; positivity
  have hu := ActualOrdinatePath.dyadic_gap_cost.eventually_lt_const
    (show 2 * Real.pi < 2 * Real.pi + 1 by linarith)
  filter_upwards [angular_tails ha hb hs HorizontalCircle.ordinate (Or.inr (Or.inl rfl))
    (ε/K) (by positivity),hu,count_atTop.eventually_gt_atTop 0,eventually_gt_atTop (1:ℝ)]
    with T hx ht hc hT M hm hM z
  have hp : 0 < T := zero_lt_one.trans hT
  have hm' : (M : ℝ) ≠ 0 := by positivity
  have hbound : (M:ℝ) * (T / count T) ≤ K := by
    have hl : 2 * Real.pi * α * (M:ℝ) ≤ b * Real.log T :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hM) (by positivity)).trans (bins_le ha hb hT)
    unfold K
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = 2*Real.pi*α*M * (T / count T) := by ring
      _ ≤ b * Real.log T * (T / count T) := mul_le_mul_of_nonneg_right hl (by positivity)
      _ = b * (T * Real.log T / count T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht.le hb.le
  rw [independent_eq hT hc α hm,mul_add,mul_one_div,div_self hm',add_sub_cancel_left,
    ← mul_assoc,abs_mul,abs_of_nonneg (show 0 ≤ (M:ℝ)*(T / count T) by positivity)]
  exact (mul_le_mul hbound (hx M hM z) (abs_nonneg _) hk.le).trans_eq
    (mul_div_cancel₀ _ hk.ne')

/-- A single full-measure set covers all bands and all moving shifts. -/
theorem ae_independent :
    ∀ᵐ α : ℝ ∂volume, 0 < α → ∀ b : ℝ, 0 < b → b < 2 → ∀ z : ℝ → ℝ,
      Tendsto (fun T => (bins α b T : ℝ) * independent α T (bins α b T) (z T))
        atTop (𝓝 1) := by
  filter_upwards [ae_all_subcritical] with α h ha b hb hb' z
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [independent_relative ha hb (h ha b hb.le hb') _ (half_pos he),
    (bins_grow ha hb).eventually_gt_atTop 0] with T hT hm
  rw [Real.dist_eq]
  exact (hT _ hm le_rfl _).trans_lt (half_lt_self he)

theorem mean_const {T : ℝ} (hc : 0 < count T) (c : ℝ) :
    mean T (fun _ => c) = c := by
  rw [ParetoGap.mean,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    mul_div_cancel_left₀ _ (by positivity)]


/--
info: 'RiemannResearch.Analysis.HarmonicGap.angular_tails'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms angular_tails

/--
info: 'RiemannResearch.Analysis.HarmonicGap.independent_relative'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms independent_relative

/--
info: 'RiemannResearch.Analysis.HarmonicGap.ae_independent'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ae_independent

/--
info: 'RiemannResearch.Analysis.HarmonicGap.independent_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms independent_eq

/--
info: 'RiemannResearch.Analysis.HarmonicGap.angular_split'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms angular_split

end RiemannResearch.Analysis.HarmonicGap
