import RiemannResearch.Analysis.GaussianPrimePowerTest
import RiemannResearch.Analysis.ReflectedPassageGrowth
import RiemannResearch.Analysis.TaperedRectangleGrowth
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exact exponential rate of the Gaussian power readings

The ordinate term gives enough damping to absorb the number of copies
even at the endpoint D. For each b below D, rescale the disk test by
exp(b k⁴) before selecting a power. A single fixed zero suffices and
neither a maximizing zero nor any spacing hypothesis is needed.

The trace theorem is unconditional. The finite prime consequences require
the same UniformComparison as the one-sided Gaussian test.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.GaussianPrimePowerTest
open ActualZeroOrdinate MontgomeryFormFactor PrimePhasePassage PrimePhasePassage.SharedArray

def heatScale (b : ℝ) (k m : ℕ) : ℝ :=
  Real.exp (b * ((m : ℝ) * (k : ℝ)^4))

theorem heatScale_pow (b : ℝ) (k m : ℕ) :
    heatScale b k m = Real.exp (b * (k : ℝ)^4) ^ m := by
  rw [heatScale, ← Real.exp_nat_mul]
  congr 1
  ring

theorem heatScale_one_le {b : ℝ} (hb : 0 ≤ b) (k m : ℕ) : 1 ≤ heatScale b k m :=
  Real.one_le_exp (mul_nonneg hb (by positivity))

theorem heatScale_mono {b c : ℝ} (h : b ≤ c) (k m : ℕ) :
    heatScale b k m ≤ heatScale c k m :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (by positivity))

private theorem heatAtom_damping (k : ℕ) {T : ℝ} {ρ : ℂ} (hz : ρ ∈ cutoff T) :
    ‖heatAtom k ρ‖ ≤ Real.exp (-((k:ℝ)^2 / 16)) *
      Real.exp (maximalDisplacement * (k:ℝ)^4) := by
  have hi := one_lt_im_of_positive_zero (mem_cutoff.mp hz).1 (mem_cutoff.mp hz).2.1
  obtain ⟨_,h₀,h₁⟩ := (mem_cutoff.mp hz).1
  have hd := (le_abs_self (ρ.re - 1 / 2)).trans (displacement_le_maximal hz)
  have hh : ρ.re^2 ≤ ρ.im^2 := by nlinarith
  rw [heatAtom_norm, ← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ (k:ℝ)^4 by positivity),
    mul_le_mul_of_nonneg_left hh (sq_nonneg (k:ℝ))]

private theorem heat_count_damping :
    ∀ᶠ k : ℕ in atTop,
      (Ncount 0 (2*(k:ℝ)) : ℝ) * Real.exp (-((k:ℝ)^2 / 16)) ≤ 1 / 8 := by
  have hs := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (show Tendsto (fun k : ℕ => (k:ℝ)^2 / 16) atTop atTop from
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).atTop_div_const
        (by norm_num : (0:ℝ) < 16))).const_mul 16
  simp only [Function.comp_def, mul_zero, pow_one] at hs
  filter_upwards [short_count, hs.eventually_lt_const zero_lt_one] with k hn hk
  have hnr : (8:ℝ) * Ncount 0 (2*(k:ℝ)) ≤ (k:ℝ)^2 := by exact_mod_cast hn
  linarith only [mul_le_mul_of_nonneg_right hnr (Real.exp_pos (-((k:ℝ)^2 / 16))).le, hk]

/-- The endpoint upper bound works for every positive power. -/
theorem trace_scale_upper :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, 0 < m →
      |trace k m| ≤ 1 / 8 * heatScale maximalDisplacement k m := by
  filter_upwards [heat_count_damping] with k hk m hm
  let d := Real.exp (-((k:ℝ)^2 / 16))
  have hd : d ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hd0 : 0 ≤ d := (Real.exp_pos _).le
  have hp : d^m ≤ d := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [pow_succ]
    exact mul_le_of_le_one_left hd0 (pow_le_one₀ hd0 hd)
  have ha (c : Copies (2*(k:ℝ))) :
      |(heatAtom k c.1.1 ^ m).re| ≤ d * heatScale maximalDisplacement k m := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) (heatAtom_damping k c.1.2) m).trans ?_
    rw [mul_pow, ← heatScale_pow]
    exact mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
  unfold trace
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun c _ => ha c)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_copies, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le

/-- Rescale before choosing a power, so a single power amplifies the same
rate in the target and the signal. -/
theorem large_real_power_scaled {ι : Type*} [Fintype ι] (z : ι → ℂ) (i : ι)
    {s : ℝ} (hs : 0 < s) (hi : 8 * s < ‖z i‖) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 8 * Fintype.card ι ∧ 2 * s^m < ∑ j, (z j ^ m).re := by
  let w := fun j => z j / (s : ℂ)
  have hw : 8 < ‖w i‖ := by
    dsimp only [w]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    exact (lt_div_iff₀ hs).mpr hi
  obtain ⟨m,hm,hL,hb⟩ := large_real_power w i hw
  have he : (∑ j, (z j ^ m).re) = s^m * ∑ j, (w j ^ m).re := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hid : z j = (s:ℂ) * w j := by
      dsimp only [w]
      field_simp [show (s:ℂ) ≠ 0 by exact_mod_cast hs.ne']
    conv_lhs => rw [hid, mul_pow, ← Complex.ofReal_pow, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  refine ⟨m,hm,hL,?_⟩
  rw [he, mul_comm (2 : ℝ)]
  exact mul_lt_mul_of_pos_left hb (pow_pos hs m)

theorem trace_scale_of_right_zero {T b : ℝ} {ρ : ℂ}
    (hz : ρ ∈ cutoff T) (hρ : b < ρ.re - 1 / 2) :
    ∀ᶠ k : ℕ in atTop, ∃ m : ℕ, 0 < m ∧ m ≤ k^2 ∧
      2 * heatScale b k m < trace k m := by
  have hK : Tendsto (fun k : ℕ => (k:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  let c := (ρ.re^2 - ρ.im^2 - 1 / 4) / 4
  have hh := tendsto_atTop_add_const_left atTop c (hK.atTop_mul_const (sub_pos.mpr hρ))
  filter_upwards [short_count, tendsto_natCast_atTop_atTop.eventually_ge_atTop T,
    hK.eventually_ge_atTop 8, hh.eventually_ge_atTop 1] with k hn hk hk' hu
  have hm := ActualZeroCoshMass.cutoff_subset_of_le
    (show T ≤ 2*(k:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) k]) hz
  let a : Copies (2*(k:ℝ)) := ⟨⟨ρ,hm⟩,⟨0,multiplicity_pos hm⟩⟩
  have hl : 8 * Real.exp (b * (k:ℝ)^4) < ‖heatAtom k ρ‖ := by
    rw [heatAtom_norm, ← lt_div_iff₀ (Real.exp_pos _), ← Real.exp_sub]
    dsimp only [c] at hu
    apply lt_of_lt_of_le _ (Real.add_one_le_exp _)
    linarith only [hk', mul_le_mul_of_nonneg_left hu (sq_nonneg (k:ℝ))]
  obtain ⟨m,hp,hL,hb⟩ := large_real_power_scaled
    (fun c : Copies (2*(k:ℝ)) => heatAtom k c.1.1) a (Real.exp_pos _) hl
  rw [card_copies] at hL
  refine ⟨m,hp,hL.trans hn,?_⟩
  rw [heatScale_pow]
  exact hb

/-- For every lower slope there is a positive peak at every sufficiently
large k, despite possible cancellation of the unscaled traces. -/
theorem trace_scale_lower {b : ℝ} (hb : 0 ≤ b) (hd : b < maximalDisplacement) :
    ∀ᶠ k : ℕ in atTop, ∃ m : ℕ, 0 < m ∧ m ≤ k^2 ∧
      2 * heatScale b k m < trace k m := by
  obtain ⟨T,ρ,hρ,h⟩ : ∃ T : ℝ, ∃ ρ ∈ cutoff T, b < |ρ.re-1/2| := by
    by_contra! hall
    apply hd.not_ge
    apply csSup_le (show positiveDisplacements.Nonempty from ⟨0,Or.inl rfl⟩)
    rintro _ (rfl | ⟨T,ρ,hρ,rfl⟩)
    · exact hb
    · exact hall T ρ hρ
  rcases le_total (1/2) ρ.re with hr | hl
  · rw [abs_of_nonneg (sub_nonneg.mpr hr)] at h
    exact trace_scale_of_right_zero hρ h
  · rw [abs_of_nonpos (sub_nonpos.mpr hl)] at h
    apply trace_scale_of_right_zero (reflect_mem hρ)
    rw [Zeta23.reflect_re]
    linarith only [h]

/-- The zero floor handles empty lists. The unit floor inside the log
makes negative or vanishing readings irrelevant to the one-sided test. -/
def heatGrowth (P : ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  (insert 0 ((Finset.Icc 1 (k^2)).image (fun m =>
    Real.log (max 1 (P k m)) / ((m:ℝ)*(k:ℝ)^4)))).max' ⟨0,Finset.mem_insert_self _ _⟩

theorem heatGrowth_nonneg (P : ℕ → ℕ → ℝ) (k : ℕ) : 0 ≤ heatGrowth P k :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

theorem heatGrowth_le_iff (P : ℕ → ℕ → ℝ) {k : ℕ} (hk : 0 < k)
    {b : ℝ} (hb : 0 ≤ b) :
    heatGrowth P k ≤ b ↔ ∀ m : ℕ, 0 < m → m ≤ k^2 → P k m ≤ heatScale b k m := by
  constructor
  · intro h m hm hM
    have hp : 0 < (m:ℝ)*(k:ℝ)^4 := by positivity
    have hlog : Real.log (max 1 (P k m)) / ((m:ℝ)*(k:ℝ)^4) ≤ heatGrowth P k := by
      apply Finset.le_max'
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨m,Finset.mem_Icc.mpr ⟨hm,hM⟩,rfl⟩)
    have he := Real.exp_le_exp.mpr ((div_le_iff₀ hp).mp (hlog.trans h))
    rw [Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))] at he
    exact (le_max_right _ _).trans he
  · intro h
    apply Finset.max'_le
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact hb
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hm,hM⟩ := Finset.mem_Icc.mp hm
    have hm' : 0 < m := hm
    have hp : 0 < (m:ℝ)*(k:ℝ)^4 := by positivity
    apply (div_le_iff₀ hp).mpr
    have hl := Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _))
      (max_le (heatScale_one_le hb k m) (h m hm' hM))
    rwa [heatScale, Real.log_exp] at hl

private theorem heatGrowth_of_bounds (P : ℕ → ℕ → ℝ)
    (hu : ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ k^2 →
      P k m ≤ heatScale maximalDisplacement k m)
    (hl : ∀ b : ℝ, 0 ≤ b → b < maximalDisplacement →
      ∀ᶠ k : ℕ in atTop, ∃ m : ℕ, 0 < m ∧ m ≤ k^2 ∧ heatScale b k m < P k m) :
    Tendsto (heatGrowth P) atTop (𝓝 maximalDisplacement) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    by_cases h : 0 ≤ b
    · filter_upwards [hl b h hb, eventually_gt_atTop (0 : ℕ)] with k hk hk'
      obtain ⟨m,hm,hM,he⟩ := hk
      exact lt_of_not_ge (fun hh => he.not_ge ((heatGrowth_le_iff P hk' h).mp hh m hm hM))
    · exact Filter.Eventually.of_forall (fun k => (lt_of_not_ge h).trans_le (heatGrowth_nonneg P k))
  · intro b hb
    filter_upwards [hu, eventually_gt_atTop (0 : ℕ)] with k h hk
    exact ((heatGrowth_le_iff P hk maximalDisplacement_nonneg).mpr h).trans_lt hb

theorem trace_heatGrowth_tendsto :
    Tendsto (heatGrowth trace) atTop (𝓝 maximalDisplacement) := by
  apply heatGrowth_of_bounds
  · filter_upwards [trace_scale_upper] with k h m hm _
    linarith only [h m hm, le_abs_self (trace k m), heatScale_one_le maximalDisplacement_nonneg k m]
  · intro b hb hd
    filter_upwards [trace_scale_lower hb hd] with k h
    obtain ⟨m,hm,hM,he⟩ := h
    exact ⟨m,hm,hM,by linarith only [he,heatScale_one_le hb k m]⟩

section Comparison

variable {P : ℕ → ℕ → ℝ}
variable (hs : ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ k ^ 2 →
  |P k m - 2 * trace k m| ≤ 3 / 4)
include hs

theorem reading_scale_upper :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ k^2 →
      |P k m| ≤ heatScale maximalDisplacement k m := by
  filter_upwards [hs, trace_scale_upper] with k h hu m hm hM
  obtain ⟨hl,hr⟩ := abs_le.mp (h m hm hM)
  obtain ⟨ha,hb⟩ := abs_le.mp (hu m hm)
  rw [abs_le]
  constructor <;> linarith only [hl,hr,ha,hb,heatScale_one_le maximalDisplacement_nonneg k m]

theorem reading_scale_lower {b : ℝ} (hb : 0 ≤ b) (hd : b < maximalDisplacement) :
    ∀ᶠ k : ℕ in atTop, ∃ m : ℕ, 0 < m ∧ m ≤ k^2 ∧ heatScale b k m < P k m := by
  filter_upwards [hs,trace_scale_lower hb hd] with k h hl
  obtain ⟨m,hm,hM,he⟩ := hl
  exact ⟨m,hm,hM,by linarith only [he,(abs_le.mp (h m hm hM)).1,heatScale_one_le hb k m]⟩

theorem reading_heatGrowth_tendsto :
    Tendsto (heatGrowth P) atTop (𝓝 maximalDisplacement) := by
  apply heatGrowth_of_bounds
  · filter_upwards [reading_scale_upper hs] with k h m hm hM
    exact (le_abs_self _).trans (h m hm hM)
  · exact fun _ => reading_scale_lower hs

/-- The endpoint is included. The test uses only an upper bound and
allows a cofinal sequence of successful blocks. -/
theorem cofinal_reading_scale_iff {b : ℝ} (hb : 0 ≤ b) :
    (∃ᶠ k : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ k^2 → P k m ≤ heatScale b k m) ↔
      maximalDisplacement ≤ b := by
  constructor
  · intro h
    by_contra! hd
    obtain ⟨k,hk,m,hm,hM,he⟩ := (h.and_eventually (reading_scale_lower hs hb hd)).exists
    exact he.not_ge (hk m hm hM)
  · intro hd
    apply Filter.Eventually.frequently
    filter_upwards [reading_scale_upper hs] with k h m hm hM
    exact ((le_abs_self _).trans (h m hm hM)).trans (heatScale_mono hd k m)

end Comparison

theorem primeReading_heatGrowth_tendsto (h : UniformComparison) :
    Tendsto (heatGrowth primeReading) atTop (𝓝 maximalDisplacement) :=
  reading_heatGrowth_tendsto (P := primeReading) h

theorem cofinal_primeReading_scale_iff (h : UniformComparison) {b : ℝ} (hb : 0 ≤ b) :
    (∃ᶠ k : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ k^2 → primeReading k m ≤ heatScale b k m) ↔
      maximalDisplacement ≤ b :=
  cofinal_reading_scale_iff (P := primeReading) h hb

theorem primeReading_heatGrowth_zero_iff_RH (h : UniformComparison) :
    Tendsto (heatGrowth primeReading) atTop (𝓝 0) ↔ RiemannHypothesis := by
  rw [← maximalDisplacement_eq_zero_iff_RH]
  exact ⟨fun ht => tendsto_nhds_unique (primeReading_heatGrowth_tendsto h) ht,
    fun he => by simpa only [he] using primeReading_heatGrowth_tendsto h⟩

/-- The normalization with log(1 + [P]₊) used in HeatPrimeTest.md. -/
def heatPositiveGrowth (P : ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  (insert 0 ((Finset.Icc 1 (k^2)).image (fun m =>
    Real.log (1 + max 0 (P k m)) / ((m:ℝ)*(k:ℝ)^4)))).max' ⟨0,Finset.mem_insert_self _ _⟩

theorem heatPositiveGrowth_eq (P : ℕ → ℕ → ℝ) (k : ℕ) :
    heatPositiveGrowth P k = heatGrowth (fun j m => 1 + max 0 (P j m)) k := by
  have h (x : ℝ) : max 1 (1 + max 0 x) = 1 + max 0 x :=
    max_eq_right (le_add_of_nonneg_right (le_max_left _ _))
  simp only [heatPositiveGrowth, heatGrowth, h]

theorem heatPositiveGrowth_bounds (P : ℕ → ℕ → ℝ) {k : ℕ} (hk : 0 < k) :
    heatGrowth P k ≤ heatPositiveGrowth P k ∧
    heatPositiveGrowth P k ≤ heatGrowth P k + Real.log 2 / (k:ℝ)^4 := by
  rw [heatPositiveGrowth_eq]
  let Q := fun j m => 1 + max 0 (P j m)
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  constructor
  · apply (heatGrowth_le_iff P hk (heatGrowth_nonneg Q k)).mpr
    intro m hm hM
    have hu := (heatGrowth_le_iff Q hk (heatGrowth_nonneg Q k)).mp le_rfl m hm hM
    exact ((le_max_right 0 (P k m)).trans (le_add_of_nonneg_left zero_le_one)).trans hu
  · have hb := heatGrowth_nonneg P k
    apply (heatGrowth_le_iff Q hk (add_nonneg hb
      (div_nonneg hlog (show 0 ≤ (k:ℝ)^4 by positivity)))).mpr
    intro m hm hM
    have hu := (heatGrowth_le_iff P hk hb).mp le_rfl m hm hM
    have hs := heatScale_one_le hb k m
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    calc
      Q k m ≤ 2 * heatScale (heatGrowth P k) k m := by
        have hv := max_le (zero_le_one.trans hs) hu
        unfold Q
        linarith only [hs,hv]
      _ = Real.exp (Real.log 2) * heatScale (heatGrowth P k) k m := by
        rw [Real.exp_log (by norm_num : (0:ℝ) < 2)]
      _ ≤ _ := by
        have he : Real.log 2 / (k:ℝ)^4 * ((m:ℝ)*(k:ℝ)^4) = Real.log 2 * m := by
          field_simp
        rw [heatScale, heatScale, ← Real.exp_add, Real.exp_le_exp, add_mul, he]
        linarith only [le_mul_of_one_le_right hlog hm']

theorem heatPositiveGrowth_of_tendsto {P : ℕ → ℕ → ℝ} {d : ℝ}
    (h : Tendsto (heatGrowth P) atTop (𝓝 d)) :
    Tendsto (heatPositiveGrowth P) atTop (𝓝 d) := by
  have hK : Tendsto (fun k : ℕ => (k:ℝ)^4) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hu := h.add (hK.const_div_atTop (Real.log 2))
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h hu
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    exact (heatPositiveGrowth_bounds P hk).1
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    exact (heatPositiveGrowth_bounds P hk).2

theorem primeReading_heatPositiveGrowth_tendsto (h : UniformComparison) :
    Tendsto (heatPositiveGrowth primeReading) atTop (𝓝 maximalDisplacement) :=
  heatPositiveGrowth_of_tendsto (primeReading_heatGrowth_tendsto h)

theorem trace_heatGrowth_sub_tapered {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    Tendsto (fun k => heatGrowth trace k - PrimeCountingWindow.taperedRectangleRate (T k))
      atTop (𝓝 0) := by
  simpa only [Function.comp_def, sub_self] using
    trace_heatGrowth_tendsto.sub (PrimeCountingWindow.taperedRectangleRate_tendsto.comp hT)

theorem primeReading_heatGrowth_sub_tapered (h : UniformComparison) {T : ℕ → ℝ}
    (hT : Tendsto T atTop atTop) :
    Tendsto (fun k => heatPositiveGrowth primeReading k -
      PrimeCountingWindow.taperedRectangleRate (T k)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, sub_self] using
    (primeReading_heatPositiveGrowth_tendsto h).sub
      (PrimeCountingWindow.taperedRectangleRate_tendsto.comp hT)

#print axioms trace_heatGrowth_tendsto
#print axioms primeReading_heatGrowth_tendsto
#print axioms cofinal_primeReading_scale_iff
#print axioms primeReading_heatPositiveGrowth_tendsto
#print axioms trace_heatGrowth_sub_tapered
#print axioms primeReading_heatGrowth_sub_tapered

end RiemannResearch.Analysis.GaussianPrimePowerTest
