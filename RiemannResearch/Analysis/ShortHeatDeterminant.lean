import RiemannResearch.Analysis.LinearPowerDefect
import RiemannResearch.Analysis.HeatDefectSlope
import RiemannResearch.Analysis.GaussianPrimePowerTest
import RiemannResearch.Analysis.HeatPrimeGrowth
import RiemannResearch.Analysis.TwoScalePrimeSign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Gaussian determinants inside the original heat block

A quarter-unit slack at any candidate strip slope still detects every
zero beyond it. Only readings selected by LinearPowerDefect.ReadIndex are
needed to force a violation. On this set an error as large as the
candidate exponential scale is allowed. The sign converse uses the prime-square
centering, which remains an explicit analytic input for actual primes.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.GaussianPrimePowerTest
open ActualZeroOrdinate MontgomeryFormFactor PrimePhasePassage.SharedArray
open LinearPowerDefect

/-- Weak comparison only on 1,…,k². -/
def UnitComparison (P : ℕ → ℕ → ℝ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ r : ℕ, 0 < r → r ≤ k^2 → |P k r - 2 * trace k r| ≤ 1

def ShortSign (P : ℕ → ℕ → ℝ) (k : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → 2*m ≤ k^2 → P k m ^ 2 ≤ P k (2*m)

def ShortBound (P : ℕ → ℕ → ℝ) (b : ℝ) (k : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → 2*m ≤ k^2 → P k m ^ 2 ≤ P k (2*m) + heatScale b k (2*m) / 4

private theorem le_fourth {k : ℕ} (hk : 0 < k) : k^2 ≤ k^4 :=
  Nat.pow_le_pow_right hk (by decide : (2:ℕ) ≤ 4)

theorem SquareComparison.unit {P : ℕ → ℕ → ℝ} (hs : SquareComparison P) :
    UnitComparison P := by
  filter_upwards [hs,eventually_gt_atTop (0:ℕ)] with k h hk r hr hR
  obtain ⟨a,b⟩ := abs_le.mp (h r hr (by have := le_fourth hk; omega))
  exact abs_le.mpr (by constructor <;> linarith only [a,b])

theorem UniformComparison.unit (hs : UniformComparison) : UnitComparison primeReading := by
  filter_upwards [hs] with k h r hr hm
  exact (h r hr hm).trans (by norm_num)

theorem linear_count :
    ∀ᶠ k : ℕ in atTop, 256 * Ncount 0 (2*(k:ℝ)) ≤ k^2 := by
  obtain ⟨C,_,hbound⟩ := exists_count_le_height_log
  have hT : Tendsto (fun k : ℕ => 2*(k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  have hlim := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (Real.tendsto_log_atTop.comp hT)).const_mul (1024*C)
  simp only [Function.comp_def, mul_zero, pow_one] at hlim
  filter_upwards [hT.eventually_ge_atTop 9, hlim.eventually_lt_const zero_lt_one] with k hk he
  have hpos : 0 < 2*(k:ℝ) := by linarith
  rw [Real.exp_neg, Real.exp_log hpos, ← mul_assoc, ← div_eq_mul_inv, div_lt_one hpos] at he
  have hn : (256:ℝ) * Ncount 0 (2*(k:ℝ)) ≤ (k:ℝ)^2 := by
    linarith only [hbound _ hk, mul_lt_mul_of_pos_right he hpos]
  exact_mod_cast hn

/-- The number of positive-ordinate occurrences, including multiplicities. -/
def heatCount (k : ℕ) : ℕ := Ncount 0 (2*(k:ℝ))

/-- Comparisons used by the obstruction at slope b. At zero the budget is one. -/
def ScaleComparisonAt (P : ℕ → ℕ → ℝ) (b : ℝ) (k : ℕ) : Prop :=
  ∀ r : ℕ, 0 < r → ReadIndex (heatCount k) r →
    |P k r - 2 * trace k r| ≤ heatScale b k r

def CountBound (P : ℕ → ℕ → ℝ) (b : ℝ) (k : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → m < 10 * heatCount k →
    P k m ^ 2 ≤ P k (2*m) + heatScale b k (2*m) / 4

theorem UnitComparison.at_scale {P : ℕ → ℕ → ℝ} (hs : UnitComparison P)
    {b : ℝ} (hb : 0 ≤ b) : ∀ᶠ k in atTop, ScaleComparisonAt P b k := by
  filter_upwards [hs,linear_count] with k h hn r hr hR
  have := hR.lt
  unfold heatCount at this
  exact (h r hr (by omega)).trans (heatScale_one_le hb k r)

/-- A finite obstruction. A ratio of three already beats the quarter
allowance, since 9/8 > 1/4. The same witness retains the atom's margin. -/
theorem count_defect_at {k : ℕ} {b d : ℝ} {ρ : ℂ}
    (hm : ρ ∈ cutoff (2 * (k : ℝ)))
    (hd : 3 ≤ d) (hl : d * Real.exp (b * (k : ℝ) ^ 4) ≤ ‖heatAtom k ρ‖)
    {P : ℕ → ℕ → ℝ} (hs' : ScaleComparisonAt P b k) :
    ∃ m : ℕ, 0 < m ∧ m < 10 * heatCount k ∧
      ‖heatAtom k ρ‖^(2*m) / 8 < P k m ^ 2 - P k (2*m) ∧
      d^2 / 8 * heatScale b k (2*m) < P k m ^ 2 - P k (2*m) := by
  let a : Copies (2*(k:ℝ)) := ⟨⟨ρ,hm⟩,⟨0,multiplicity_pos hm⟩⟩
  let z := fun c : Copies (2*(k:ℝ)) => heatAtom k c.1.1
  let s := Real.exp (b * (k:ℝ)^4)
  have hs : 0 < s := Real.exp_pos _
  change d * s ≤ ‖z a‖ at hl
  have hd' : 1 ≤ d := by linarith only [hd]
  have hP (r : ℕ) (hr : 0 < r) (hr' : ReadIndex (Fintype.card (Copies (2*(k:ℝ)))) r) :
      |P k r - 2 * (∑ j, (z j ^ r).re)| ≤ s^r := by
    rw [card_copies] at hr'
    have he := hs' r hr hr'
    rw [heatScale_pow] at he
    exact he
  obtain ⟨m,hm',hM,hbad⟩ := paired_power_defect z a hs
    ((mul_le_mul_of_nonneg_right hd hs.le).trans hl) (P k) hP
  rw [card_copies] at hM
  refine ⟨m,hm',hM,hbad,?_⟩
  have hmul : d^2 * heatScale b k (2*m) ≤ ‖z a‖^(2*m) := by
    rw [heatScale_pow]
    change d^2 * s^(2*m) ≤ _
    calc
      _ ≤ d^(2*m) * s^(2*m) := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hd' (by omega)) (pow_nonneg hs.le _)
      _ ≤ _ := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hd') hs.le) hl _
  linarith only [hmul,hbad]

/-- A fixed zero forces a violation on every sufficiently late block where the
comparison holds. The conclusion is uniform over all such readings. -/
theorem count_defect_of_zero {T b : ℝ} {ρ : ℂ} (hz : ρ ∈ cutoff T)
    (hρ : b < ρ.re - 1 / 2) :
    ∀ᶠ k : ℕ in atTop, ∀ P : ℕ → ℕ → ℝ, ScaleComparisonAt P b k →
      ∃ m : ℕ, 0 < m ∧ m < 10 * heatCount k ∧
        8 * heatScale b k (2*m) < P k m ^ 2 - P k (2*m) := by
  have hK : Tendsto (fun k : ℕ => (k:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  let c := (ρ.re^2 - ρ.im^2 - 1 / 4) / 4
  have hh := tendsto_atTop_add_const_left atTop c (hK.atTop_mul_const (sub_pos.mpr hρ))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop T,
    hK.eventually_ge_atTop 1, hh.eventually_ge_atTop 8] with k hk hk' hu P hs'
  have hm := ActualZeroCoshMass.cutoff_subset_of_le
    (show T ≤ 2*(k:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) k]) hz
  have hl : 8 * Real.exp (b * (k:ℝ)^4) < ‖heatAtom k ρ‖ := by
    rw [heatAtom_norm, ← lt_div_iff₀ (Real.exp_pos _), ← Real.exp_sub]
    dsimp only [c] at hu
    apply lt_of_lt_of_le _ (Real.add_one_le_exp _)
    linarith only [hk', mul_le_mul_of_nonneg_left hu (sq_nonneg (k:ℝ))]
  obtain ⟨m,h₁,h₂,_,h₃⟩ := count_defect_at hm (by norm_num : (3:ℝ) ≤ 8) hl.le hs'
  exact ⟨m,h₁,h₂,by linarith only [h₃]⟩

/-- The comparison and the determinant bound need only hold on the same
cofinal subsequence. No control of failed blocks is needed. -/
theorem strip_of_count_bound {P : ℕ → ℕ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∃ᶠ k : ℕ in atTop, ScaleComparisonAt P b k ∧ CountBound P b k) :
    maximalDisplacement ≤ b := by
  have hright {T : ℝ} {ρ : ℂ} (hz : ρ ∈ cutoff T) : ρ.re - 1/2 ≤ b := by
    by_contra! hd
    obtain ⟨k,⟨hs,hg⟩,hbad⟩ := (h.and_eventually (count_defect_of_zero hz hd)).exists
    obtain ⟨m,hm,hM,he⟩ := hbad P hs
    have hp : 0 < heatScale b k (2*m) := Real.exp_pos _
    linarith only [hg m hm hM, he, hp]
  apply csSup_le (show positiveDisplacements.Nonempty from ⟨0,Or.inl rfl⟩)
  rintro _ (rfl|⟨T,ρ,hρ,rfl⟩)
  · exact hb
  · have hr := hright (reflect_mem hρ)
    rw [Zeta23.reflect_re] at hr
    exact abs_le.mpr ⟨by linarith only [hr],hright hρ⟩

/-- Only the readings used by a determinant need the half-centered estimate
for the converse. Fill unused entries with the corrected trace. -/
theorem cofinal_countBound_iff {P : ℕ → ℕ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hc : ∀ᶠ k : ℕ in atTop, ∀ r : ℕ, 0 < r → r < 20 * heatCount k →
      |P k r - 2 * trace k r - 1 / 2| ≤ 1 / 16) :
    (∃ᶠ k : ℕ in atTop, CountBound P b k) ↔ maximalDisplacement ≤ b := by
  constructor
  · intro h
    apply strip_of_count_bound (P := P) hb
    refine (h.and_eventually hc).mono ?_
    rintro k ⟨hg,hs⟩
    refine ⟨?_,hg⟩
    intro r hr hR
    obtain ⟨ha,hb'⟩ := abs_le.mp (hs r hr hR.lt)
    refine le_trans ?_ (heatScale_one_le hb k r)
    exact abs_le.mpr (by constructor <;> linarith only [ha,hb'])
  · intro hd
    let Q := fun k r => if r < 20 * heatCount k then P k r else 2 * trace k r + 1 / 2
    have hs : SquareComparison Q := by
      filter_upwards [hc] with k h r hr _
      dsimp only [Q]
      split
      · exact h r hr (by assumption)
      · rw [add_sub_cancel_left,sub_self,abs_zero]
        norm_num
    apply Filter.Eventually.frequently
    filter_upwards [eventually_twoScaleBound hs hd,linear_count,eventually_gt_atTop (0:ℕ)]
      with k h hn hk m hm hM
    change 256 * heatCount k ≤ k^2 at hn
    have he := h m hm ((show m ≤ k^2 by omega).trans (le_fourth hk))
    simpa only [Q,if_pos (show m < 20 * heatCount k by omega),
      if_pos (show 2*m < 20 * heatCount k by omega)] using he

theorem shortBound_fails {P : ℕ → ℕ → ℝ} (hs : UnitComparison P)
    {T b : ℝ} (hb : 0 ≤ b) {ρ : ℂ} (hz : ρ ∈ cutoff T) (hρ : b < ρ.re - 1 / 2) :
    ∀ᶠ k : ℕ in atTop, ¬ShortBound P b k := by
  filter_upwards [hs.at_scale hb,linear_count,count_defect_of_zero hz hρ] with k hc hn hd hg
  obtain ⟨m,hm,hM,he⟩ := hd P hc
  change 256 * heatCount k ≤ k^2 at hn
  have hp : 0 < heatScale b k (2*m) := Real.exp_pos _
  linarith only [hg m hm (by omega),he,hp]

theorem cofinal_shortBound_iff {P : ℕ → ℕ → ℝ} (hs : SquareComparison P)
    {b : ℝ} (hb : 0 ≤ b) :
    (∃ᶠ k : ℕ in atTop, ShortBound P b k) ↔ maximalDisplacement ≤ b := by
  constructor
  · intro h
    apply strip_of_count_bound (P := P) hb
    refine (h.and_eventually ((hs.unit.at_scale hb).and linear_count)).mono ?_
    rintro k ⟨hg,hc,hn⟩
    change 256 * heatCount k ≤ k^2 at hn
    exact ⟨hc,fun m hm hM => hg m hm (by omega)⟩
  · intro hd
    apply Filter.Eventually.frequently
    filter_upwards [eventually_twoScaleBound hs hd,eventually_gt_atTop (0:ℕ)] with k h hk m hm hM
    exact h m hm ((show m ≤ k^2 by omega).trans (le_fourth hk))

theorem rh_of_shortSign {P : ℕ → ℕ → ℝ} (hs : UnitComparison P)
    (h : ∃ᶠ k : ℕ in atTop, ShortSign P k) : RiemannHypothesis := by
  apply (cofinal_fejer_critical_line_iff.symm.trans cofinal_fejer_critical_line_iff_RH).mp
  intro T z hz
  have hb (w : ℂ) (hw : w ∈ cutoff T) : w.re ≤ 1 / 2 := by
    by_contra! hd
    obtain ⟨k,hg,hb⟩ := (h.and_eventually
      (shortBound_fails hs (le_refl 0) hw (sub_pos.mpr hd))).exists
    apply hb
    intro m hm hM
    exact (hg m hm hM).trans (le_add_of_nonneg_right
      (div_nonneg (Real.exp_pos _).le (by norm_num)))
  have hr := hb _ (reflect_mem hz)
  rw [Zeta23.reflect_re] at hr
  linarith only [hr,hb z hz]

theorem cofinal_shortSign_iff_RH {P : ℕ → ℕ → ℝ} (hs : SquareComparison P) :
    (∃ᶠ k : ℕ in atTop, ShortSign P k) ↔ RiemannHypothesis := by
  refine ⟨rh_of_shortSign hs.unit,fun h => ?_⟩
  apply Filter.Eventually.frequently
  filter_upwards [eventually_twoScaleSign_of_RH hs h,eventually_gt_atTop (0:ℕ)] with k hg hk m hm hM
  exact hg m hm ((show m ≤ k^2 by omega).trans (le_fourth hk))

theorem rh_of_short_prime_sign (hs : UniformComparison)
    (h : ∃ᶠ k : ℕ in atTop, ∀ m : ℕ, 0 < m → 2*m ≤ k^2 →
      gaussianPrimeSum k m ^ 2 + gaussianPrimeSum k (2*m) ≤
        2 * gaussianMain k m * gaussianPrimeSum k m) : RiemannHypothesis := by
  apply rh_of_shortSign hs.unit
  simpa only [ShortSign, prime_sign_iff] using h

theorem cofinal_short_trace_sign_iff_RH :
    (∃ᶠ k : ℕ in atTop, ShortSign (fun k m => 2 * trace k m + 1 / 2) k) ↔
      RiemannHypothesis := by
  apply cofinal_shortSign_iff_RH
  exact Filter.Eventually.of_forall (fun _ _ _ _ => by
    simp only [add_sub_cancel_left, sub_self, abs_zero]
    norm_num)

#print axioms cofinal_short_trace_sign_iff_RH
#print axioms rh_of_short_prime_sign
#print axioms cofinal_shortBound_iff
#print axioms strip_of_count_bound
#print axioms cofinal_countBound_iff

end RiemannResearch.Analysis.GaussianPrimePowerTest
