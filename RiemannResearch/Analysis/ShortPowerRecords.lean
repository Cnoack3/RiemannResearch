import RiemannResearch.Analysis.ShortPowerOverflow
import RiemannResearch.Analysis.ShortPowerExceptions
import RiemannResearch.Analysis.ShortPowerRectangle
import RiemannResearch.Analysis.NegativeRectangleHorizon
import RiemannResearch.Analysis.ActualZeroCoshMass
import RiemannResearch.Analysis.FiniteMarkedPrimePrefix
import RiemannResearch.Analysis.MontgomeryFejerCertificate
import RiemannResearch.Analysis.PrimeContourGaussianOccurrence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# First differences and strict records on the short list

Even when the reference index is chosen after seeing the readings, a fixed
off-line zero forces polynomially many readings above *every* earlier reading
by the prescribed margin. The criterion uses only differences. It tolerates
a common additive offset, plus arbitrarily large exceptional differences.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate MontgomeryFormFactor

def shortRecordRises (T b : ℝ) : Finset ℕ := by
  classical
  exact (shortFrequencies T).filter fun m => ∀ j : ℕ, j < m →
    T ^ 2 * Real.exp (m * (Real.log T) ^ 2 * b) < powerReading T m - powerReading T j

def shortIncrementRises (T b : ℝ) : Finset ℕ :=
  (shortFrequencies T).filter fun m =>
    T ^ 2 * Real.exp (m * (Real.log T) ^ 2 * b) < powerReading T m - powerReading T (m-1)

def shortPositiveVariation (T : ℝ) : ℝ :=
  ∑ m ∈ shortFrequencies T, max (powerReading T m - powerReading T (m-1)) 0

theorem shortRecordRises_subset (T b : ℝ) :
    shortRecordRises T b ⊆ shortIncrementRises T b := by
  classical
  intro m hm
  obtain ⟨h,hj⟩ := Finset.mem_filter.mp hm
  have hl : 1 ≤ m := (Finset.mem_Icc.mp h).1
  exact Finset.mem_filter.mpr ⟨h,hj (m-1) (by omega)⟩

/-- The two endpoint corrections are kept with opposite signs. -/
theorem short_difference_identity {T : ℝ} (hT : 1 ≤ T) (m j : ℕ) :
    powerReading T m - powerReading T j =
      (shortBand T m - shortBand T j) + (shortOverflow T m - shortOverflow T j) -
        ((markedPrimeTail 4 1 T (-(m * (Real.log T) ^ 2))).re -
          (markedPrimeTail 4 1 T (-(j * (Real.log T) ^ 2))).re) := by
  linarith only [powerReading_split hT m, powerReading_split hT j]

private theorem trace_reading_error (T : ℝ) (m : ℕ) :
    |(landauSum T (-(m * (Real.log T) ^ 2))).re - powerReading T m| ≤
      markedPrefixRadius 2 := by
  have h := (Complex.abs_re_le_norm _).trans
    (short_trace_error T (show 0 ≤ (m:ℝ) * (Real.log T) ^ 2 by positivity))
  rw [Complex.sub_re] at h
  exact h

/-- Every power including zero is bounded after its own normalization. -/
theorem abs_normalized_powerReading_le {T D : ℝ} (hD : 0 ≤ D)
    (hmax : ∀ c : Copies T, 1/2 - c.1.1.re ≤ D) (j : ℕ) :
    |Real.exp (-(j * (Real.log T) ^ 2 * D)) * powerReading T j| ≤
      (Ncount 0 T : ℝ) + markedPrefixRadius 2 := by
  let u := (Real.log T) ^ 2
  have hu : 0 ≤ u := sq_nonneg _
  let α := Real.exp (-(j*u*D))
  let A := (landauSum T (-(j*u))).re
  have hα : 0 < α := Real.exp_pos _
  have hα' : α ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hA : |α*A| ≤ (Ncount 0 T : ℝ) := by
    change |Real.exp (-(j*u*D)) * (landauSum T (-(j*u))).re| ≤ _
    rw [← scaledResidue_power_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _c : Copies T, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro c _
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_pow]
        apply pow_le_one₀ (norm_nonneg _)
        rw [scaledResidue_norm, Real.exp_le_one_iff]
        exact mul_nonpos_of_nonneg_of_nonpos hu (sub_nonpos.mpr (hmax c))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_copies, mul_one]
  have he : |α * (A - powerReading T j)| ≤ markedPrefixRadius 2 := by
    rw [abs_mul, abs_of_pos hα]
    exact (mul_le_of_le_one_left (abs_nonneg _) hα').trans (trace_reading_error T j)
  change |α * powerReading T j| ≤ _
  rw [show α * powerReading T j = α*A - α*(A - powerReading T j) by ring]
  exact (abs_sub _ _).trans (add_le_add hA he)

def shortOverflowVariation (T : ℝ) : ℝ :=
  ∑ m ∈ shortFrequencies T, max (shortOverflow T m - shortOverflow T (m-1)) 0

/-- Unconditional one-sided estimate for the increments. The signed
overflow contributes only its upward changes. The entire second term
divided by T² tends to zero by short_cap_cost. -/
theorem shortPositiveVariation_upper (T : ℝ) :
    shortPositiveVariation T ≤ shortOverflowVariation T +
      2 * ((⌊T * Real.exp (-Real.sqrt (Real.log T))⌋₊ : ℝ) *
        (Ncount 0 T * shortCap T + markedPrefixRadius 2)) := by
  let C := Ncount 0 T * shortCap T + markedPrefixRadius 2
  have h (j : ℕ) : |powerReading T j - shortOverflow T j| ≤ C := by
    have he := trace_reading_error T j
    rw [← shortBand_add_overflow] at he
    rw [show powerReading T j - shortOverflow T j =
      shortBand T j - (shortBand T j + shortOverflow T j - powerReading T j) by ring]
    exact (abs_sub _ _).trans (add_le_add (abs_shortBand_le T j) he)
  have hc : 0 ≤ C := (abs_nonneg _).trans (h 0)
  calc
    _ ≤ ∑ m ∈ shortFrequencies T,
        (max (shortOverflow T m - shortOverflow T (m-1)) 0 + 2 * C) := by
      apply Finset.sum_le_sum
      intro m _
      apply max_le
      · linarith only [(abs_le.mp (h m)).2,(abs_le.mp (h (m-1))).1,
          le_max_left (shortOverflow T m - shortOverflow T (m-1)) 0]
      · exact add_nonneg (le_max_right _ _) (by positivity)
    _ = _ := by
      rw [Finset.sum_add_distrib, shortOverflowVariation, Finset.sum_const, nsmul_eq_mul,
        shortFrequencies, Nat.card_Icc, Nat.add_sub_cancel]
      change _ + _ * (2 * C) = _ + 2 * (_ * C)
      rw [mul_left_comm _ 2]

private theorem trace_le_of_prior {T D b a : ℝ} (hb : 0 ≤ b) (ha : 0 < a)
    (hD : b + a ≤ D) (hmax : ∀ c : Copies T, 1/2 - c.1.1.re ≤ D)
    (hc : (Ncount 0 T : ℝ) + markedPrefixRadius 2 ≤ T ^ 2)
    {m j : ℕ} (hj : j < m)
    (hh : powerReading T m - powerReading T j ≤ T ^ 2 * Real.exp (m * (Real.log T) ^ 2 * b)) :
    Real.exp (-(m * (Real.log T) ^ 2 * D)) *
        (landauSum T (-(m * (Real.log T) ^ 2))).re ≤
      Real.exp (-(a * (Real.log T) ^ 2)) * (3 * T ^ 2) := by
  let u := (Real.log T) ^ 2
  have hu : 0 ≤ u := sq_nonneg _
  have hDa : a ≤ D := by linarith only [hD,hb]
  have hDm := ha.le.trans hDa
  have hju : (j:ℝ)*u + u ≤ m*u := by
    have h : (j:ℝ)+1 ≤ m := by exact_mod_cast hj
    simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right h hu
  have hmu : u ≤ m*u := (le_add_of_nonneg_left (by positivity : 0 ≤ (j:ℝ)*u)).trans hju
  have gap : Real.exp (-(m*u*D) + j*u*D) ≤ Real.exp (-(a*u)) := by
    rw [Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hju hDm, mul_le_mul_of_nonneg_right hDa hu]
  have prior : Real.exp (-(m*u*D)) * powerReading T j ≤ Real.exp (-(a*u)) * T ^ 2 := by
    have h := (abs_le.mp ((abs_normalized_powerReading_le hDm hmax j).trans hc)).2
    -- The signed earlier reading can be negative.
    have hstep := mul_le_mul_of_nonneg_left h (Real.exp_pos (-(m*u*D) + j*u*D)).le
    dsimp only [u] at hstep
    rw [← mul_assoc, ← Real.exp_add,add_neg_cancel_right] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_right gap (sq_nonneg T))
  have h₁ : Real.exp (-(m*u*D)) * Real.exp (m*u*b) ≤ Real.exp (-(a*u)) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ (m:ℝ)*u),
      mul_le_mul_of_nonneg_right hmu ha.le]
  have h₂ : Real.exp (-(m*u*D)) ≤ Real.exp (-(a*u)) :=
    (le_mul_of_one_le_right (Real.exp_pos _).le
      (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ (m:ℝ)*u*b))).trans h₁
  have he := (abs_le.mp (trace_reading_error T m)).2
  have hr : markedPrefixRadius 2 ≤ T ^ 2 := (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hc
  have hsum : (landauSum T (-(m*u))).re ≤
      powerReading T j + T ^ 2 * Real.exp (m*u*b) + T ^ 2 := by
    dsimp only [u]
    linarith only [hh,he,hr]
  apply (mul_le_mul_of_nonneg_left hsum (Real.exp_pos (-(m*u*D))).le).trans
  change _ ≤ Real.exp (-(a*u)) * (3 * T ^ 2)
  linarith only [prior,mul_le_mul_of_nonneg_right h₁ (sq_nonneg T),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg T)]

private theorem eventually_record_cost {a : ℝ} (ha : 0 < a) :
    ∀ᶠ T : ℝ in atTop, (Ncount 0 T : ℝ) + 3 * T ^ 2 <
      Real.exp (a * (Real.log T) ^ 2) / 16 := by
  filter_upwards [eventually_count_radius_le_sq, eventually_gt_atTop (64:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (3 / a)] with T hN hT hL
  have hp : 0 < T := by linarith
  have hx : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hpow : T ^ 3 ≤ Real.exp (a * (Real.log T) ^ 2) := by
    have h : 3 * Real.log T ≤ a * (Real.log T) ^ 2 := by
      linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp hL) hx]
    calc
      _ = Real.exp ((3:ℕ) * Real.log T) := by rw [Real.exp_nat_mul, Real.exp_log hp]
      _ ≤ _ := Real.exp_le_exp.mpr (by simpa only [Nat.cast_ofNat] using h)
  have hr := markedPrefixRadius_nonneg (q := 2) le_rfl
  linarith only [hN, hr, hpow, mul_lt_mul_of_pos_right hT (sq_pos_of_pos hp)]

/-- A single fixed zero forces many strict records, each beating every
earlier value (including power zero) by the full margin. -/
theorem eventually_many_short_records {B : ℝ} {ρ : ℂ} (hρ : ρ ∈ cutoff B)
    {b κ : ℝ} (hb : 0 ≤ b) (hk : 0 ≤ κ) (hd : b < 1/2 - ρ.re)
    (hκ : 3 * κ / (4 + 2 * κ) < 1/2 - ρ.re) :
    ∀ᶠ T : ℝ in atTop, Real.exp (κ * Real.log T) < ((shortRecordRises T b).card : ℝ) := by
  obtain ⟨δ,hδ,hd'⟩ := exists_between hκ
  have hp : 0 < δ := lt_of_le_of_lt (by positivity) hδ
  let a := 1/2 - ρ.re - max b δ
  have ha : 0 < a := sub_pos.mpr (max_lt hd hd')
  filter_upwards [eventually_ge_atTop B, eventually_record_cost ha, eventually_count_radius_le_sq,
    eventually_strictTail_power_saving hp hk hδ] with T hT hc hs hsave
  have hw := ActualZeroCoshMass.cutoff_subset_of_le hT hρ
  have he := short_exception_budget_of_normalized (shortRecordRises T b) ha hw
    (show max b δ + a ≤ 1/2 - ρ.re by unfold a; linarith) hc (by
      classical
      intro D hD hmax m hm hn
      have hn' : ¬ ∀ j : ℕ, j < m →
          T ^ 2 * Real.exp (m * (Real.log T) ^ 2 * b) < powerReading T m - powerReading T j :=
        fun h => hn (Finset.mem_filter.mpr ⟨hm,h⟩)
      obtain ⟨j,hj⟩ := not_forall.mp hn'
      obtain ⟨hj,hj'⟩ := _root_.not_imp.mp hj
      exact trace_le_of_prior hb ha hD hmax hs hj (le_of_not_gt hj'))
  have ht : 0 ≤ strictTail T δ :=
    (Nat.cast_nonneg _).trans (left_copies_le_strictTail T δ)
  by_contra! h
  exact he.not_ge ((mul_le_mul_of_nonneg_left
    (show 1 + 2 * ((shortRecordRises T b).card : ℝ) ≤ 1 + 2 * Real.exp (κ * Real.log T)
      by linarith only [h]) (by positivity : 0 ≤ 8 * strictTail T δ)).trans hsave)

/-- The whole sum of positive first differences costs o(T²) under RH. -/
theorem shortPositiveVariation_div_sq_of_RH (h : RiemannHypothesis) :
    Tendsto (fun T : ℝ => shortPositiveVariation T / T ^ 2) atTop (𝓝 0) := by
  have hline :=
    (cofinal_fejer_critical_line_iff.symm.trans cofinal_fejer_critical_line_iff_RH).mpr h
  have hlim := short_horizon_count_radius_div_sq_tendsto_zero.const_mul (2:ℝ)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim ?_ ?_
  · intro T
    exact div_nonneg (Finset.sum_nonneg (fun _ _ => le_max_right _ _)) (sq_nonneg _)
  intro T
  let A := (Ncount 0 T : ℝ) + markedPrefixRadius 2
  have hA : 0 ≤ A := add_nonneg (Nat.cast_nonneg _) (markedPrefixRadius_nonneg le_rfl)
  have hp (m : ℕ) : |powerReading T m| ≤ A := by
    have hh := abs_normalized_powerReading_le (T := T) (D := 0) le_rfl
      (fun c => sub_nonpos.mpr (hline T _ c.1.2).ge) m
    simpa only [mul_zero, neg_zero, Real.exp_zero, one_mul] using hh
  have hdiff (m : ℕ) (_hm : m ∈ shortFrequencies T) :
      max (powerReading T m - powerReading T (m-1)) 0 ≤ 2 * A := by
    apply max_le _ (by positivity)
    linarith only [(abs_le.mp (hp m)).2, (abs_le.mp (hp (m-1))).1]
  have H := Finset.sum_le_sum hdiff
  rw [Finset.sum_const, nsmul_eq_mul, shortFrequencies, Nat.card_Icc, Nat.add_sub_cancel] at H
  change shortPositiveVariation T / T ^ 2 ≤
    2 * ((⌊T * Real.exp (-Real.sqrt (Real.log T))⌋₊ : ℝ) * A / T ^ 2)
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [mul_left_comm]
  exact H

theorem shortIncrementRises_empty_of_variation {T b : ℝ} (hb : 0 ≤ b)
    (hv : shortPositiveVariation T ≤ T ^ 2) : shortIncrementRises T b = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro m hm
  obtain ⟨hm,hgt⟩ := Finset.mem_filter.mp hm
  have hle : powerReading T m - powerReading T (m-1) ≤ T ^ 2 := (le_max_left _ _).trans
    ((Finset.single_le_sum (f := fun k => max (powerReading T k - powerReading T (k-1)) 0)
      (fun _ _ => le_max_right _ _) hm).trans hv)
  exact hgt.not_ge (hle.trans (le_mul_of_one_le_right (sq_nonneg T)
    (Real.one_le_exp_iff.mpr (by positivity))))

/-- Only the number of huge record jumps at a cofinal set of heights is needed.
The starting level never enters. -/
theorem cofinal_short_records_iff_RH :
    (∃ᶠ T : ℝ in atTop, ((shortRecordRises T (1 / Real.sqrt (Real.log T))).card : ℝ)
      ≤ Real.exp (Real.sqrt (Real.log T))) ↔ RiemannHypothesis := by
  constructor
  · intro h
    apply (cofinal_fejer_critical_line_iff.symm.trans cofinal_fejer_critical_line_iff_RH).mp
    intro B ρ hρ
    have hleft (z : ℂ) (hz : z ∈ cutoff B) : 1/2 ≤ z.re := by
      by_contra! hbad
      let b := (1/2 - z.re) / 2
      have hb : 0 < b := half_pos (sub_pos.mpr hbad)
      have hd : b < 1/2 - z.re := half_lt_self (sub_pos.mpr hbad)
      have hk : 3 * b / (4 + 2 * b) < 1/2 - z.re := by
        apply lt_trans _ hd
        rw [div_lt_iff₀ (by positivity : 0 < 4 + 2 * b)]
        nlinarith only [hb, sq_nonneg b]
      obtain ⟨T,hT,hlarge,hlog⟩ := (h.and_eventually
        ((eventually_many_short_records hz hb.le hb.le hd hk).and
          (Real.tendsto_log_atTop.eventually_ge_atTop ((1/b) ^ 2)))).exists
      have hx := (sq_nonneg _).trans hlog
      have hs : 1/b ≤ Real.sqrt (Real.log T) := Real.le_sqrt_of_sq_le hlog
      have h₁ : 1 ≤ b * Real.sqrt (Real.log T) := by
        rw [mul_comm]
        exact (div_le_iff₀ hb).mp hs
      have h₂ : 1 / Real.sqrt (Real.log T) ≤ b :=
        (div_le_iff₀ (lt_of_lt_of_le (by positivity) hs)).mpr h₁
      have h₃ : Real.sqrt (Real.log T) ≤ b * Real.log T := by
        have hr := mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg (Real.log T))
        rwa [one_mul, mul_assoc, ← sq, Real.sq_sqrt hx] at hr
      have hs' : shortRecordRises T b ⊆ shortRecordRises T (1 / Real.sqrt (Real.log T)) := by
        classical
        intro m hm
        obtain ⟨hm,hj⟩ := Finset.mem_filter.mp hm
        refine Finset.mem_filter.mpr ⟨hm,fun j h => lt_of_le_of_lt ?_ (hj j h)⟩
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h₂ (by positivity))) (sq_nonneg T)
      exact hlarge.not_ge ((Nat.cast_le.mpr (Finset.card_le_card hs')).trans
        (hT.trans (Real.exp_le_exp.mpr h₃)))
    have h₁ := hleft ρ hρ
    have h₂ := hleft _ (reflect_mem hρ)
    rw [Zeta23.reflect_re] at h₂
    linarith
  · intro h
    apply Filter.Eventually.frequently
    filter_upwards [(shortPositiveVariation_div_sq_of_RH h).eventually_lt_const zero_lt_one,
      eventually_gt_atTop (0:ℝ)] with T hv hT
    have hle := (div_lt_one (sq_pos_of_pos hT)).mp hv
    have hs := shortRecordRises_subset T (1 / Real.sqrt (Real.log T))
    rw [shortIncrementRises_empty_of_variation (by positivity) hle.le] at hs
    rw [Finset.subset_empty.mp hs,Finset.card_empty,Nat.cast_zero]
    exact (Real.exp_pos _).le

/-- A direct route from a cofinal first-difference test to the original
level bound at *all* sufficiently large heights. -/
theorem positivePowerMass_of_few_short_increments
    (h : ∃ᶠ T : ℝ in atTop, ((shortIncrementRises T (1 / Real.sqrt (Real.log T))).card : ℝ)
        ≤ Real.exp (Real.sqrt (Real.log T))) :
    ∀ᶠ T : ℝ in atTop, positivePowerMass T ≤ T ^ 2 := by
  apply eventually_positivePowerMass_le
  apply cofinal_short_records_iff_RH.mp
  exact h.mono fun T hT =>
    (Nat.cast_le.mpr (Finset.card_le_card (shortRecordRises_subset _ _))).trans hT

theorem cofinal_shortPositiveVariation_iff_RH :
    (∃ᶠ T : ℝ in atTop, shortPositiveVariation T ≤ T ^ 2) ↔ RiemannHypothesis := by
  constructor
  · intro h
    apply cofinal_positivePowerMass_iff_RH.mp
    apply Filter.Eventually.frequently
    apply positivePowerMass_of_few_short_increments
    apply h.mono
    intro T ht
    rw [shortIncrementRises_empty_of_variation (by positivity) ht, Finset.card_empty,Nat.cast_zero]
    exact (Real.exp_pos _).le
  · intro h
    apply Filter.Eventually.frequently
    filter_upwards [(shortPositiveVariation_div_sq_of_RH h).eventually_lt_const zero_lt_one,
      eventually_gt_atTop (0:ℝ)] with T hv hT
    exact ((div_lt_one (sq_pos_of_pos hT)).mp hv).le

#print axioms eventually_many_short_records
#print axioms shortPositiveVariation_div_sq_of_RH
#print axioms cofinal_short_records_iff_RH
#print axioms positivePowerMass_of_few_short_increments
#print axioms cofinal_shortPositiveVariation_iff_RH

#print axioms shortPositiveVariation_upper

end RiemannResearch.Analysis.PrimeCountingWindow
