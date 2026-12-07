import RiemannResearch.Analysis.SparseFactorialSimplicity
import RiemannResearch.Analysis.DyadicFactorialOverlap
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A binary signed-contour criterion for horizontal multiplicity

Uniform physical starting heights are sampled in the dyadic interval. The
indicator only asks whether the forward window contains two occurrence labels.
The actual arithmetic estimate is a hypothesis. The only external size input
is the fixed-width cubic bound specified in DyadicFactorialOverlap.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23 Asymptotics
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ContourWindowExclusion
open ActualZeroOrdinate ActualZeroCollisionCertificate
open DyadicGapVarianceDuality DyadicPrimeGapZeroMode PrimeCountingWindow

/-- The natural binomial recurrence as an exact real identity, also at n=0,1. -/
theorem choose_two_three_identity (n : ℕ) :
    (n.choose 2 : ℝ) * ((n : ℝ) - 2) = 3 * (n.choose 3 : ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show (n + 1).choose 2 = n.choose 1 + n.choose 2 from Nat.choose_succ_succ n 1,
      show (n + 1).choose 3 = n.choose 2 + n.choose 3 from Nat.choose_succ_succ n 2,
      Nat.choose_one_right]
    push_cast
    nlinarith only [ih, TranslatedSlitPairs.choose_two_cast n]

/-- Splitting at M. In the upper tail n-2 is at least M-1. -/
theorem choose_two_le_binary_tail (n M : ℕ) (hM : 2 ≤ M) :
    (n.choose 2 : ℝ) ≤ (M.choose 2 : ℝ) * (if 1 < n then 1 else 0) +
      (3 / ((M : ℝ) - 1)) * (n.choose 3 : ℝ) := by
  have hm : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hd : 0 < (M : ℝ) - 1 := by linarith
  have ht : 0 ≤ (3 / ((M : ℝ) - 1)) * (n.choose 3 : ℝ) := by positivity
  by_cases hb : n ≤ M
  · by_cases hn : 1 < n
    · rw [if_pos hn, mul_one]
      exact (Nat.cast_le.mpr (Nat.choose_le_choose 2 hb)).trans (le_add_of_nonneg_right ht)
    · rw [if_neg hn, mul_zero, zero_add, Nat.choose_eq_zero_of_lt (by omega : n < 2)]
      simpa only [Nat.cast_zero] using ht
  · have hn : 1 < n := by omega
    have hmn : (M : ℝ) + 1 ≤ n := by exact_mod_cast (show M + 1 ≤ n by omega)
    have htail : (n.choose 2 : ℝ) ≤ 3 / ((M : ℝ) - 1) * (n.choose 3 : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hd]
      exact (mul_le_mul_of_nonneg_left (by linarith : (M : ℝ) - 1 ≤ (n : ℝ) - 2)
        (Nat.cast_nonneg _)).trans_eq (choose_two_three_identity n)
    rw [if_pos hn, mul_one]
    exact htail.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))

def pairStarts (T h : ℝ) : Set ℝ := Ioc 0 T ∩ {v | 2 ≤ count T h v}

/-- The actual Lebesgue probability of a pair, counting all labels, including ties. -/
def pairProbability (T h : ℝ) : ℝ := volume.real (pairStarts T h) / T

private theorem pairStarts_measurable {T h : ℝ} (ht : 0 ≤ T) (hh : 0 ≤ h) :
    MeasurableSet (pairStarts T h) :=
  measurableSet_Ioc.inter (measurableSet_le measurable_const (measurable_dyadicCount ht hh))

private def pairIndicator (T h : ℝ) : ℝ → ℝ :=
  (pairStarts T h).indicator (fun _ => 1)

private theorem pairIndicator_eq {T h v : ℝ} (hv : v ∈ Ioc 0 T) :
    pairIndicator T h v = if 1 < Ncount (2 * T - v) (2 * T - v + h) then 1 else 0 := by
  have he : v ∈ pairStarts T h ↔ 1 < Ncount (2 * T - v) (2 * T - v + h) := by
    simp only [pairStarts, mem_inter_iff, hv, true_and, mem_ofPred_eq, count, indicator_of_mem hv]
    exact_mod_cast (show 2 ≤ Ncount (2 * T - v) (2 * T - v + h) ↔
      1 < Ncount (2 * T - v) (2 * T - v + h) by omega)
  simp [pairIndicator, Set.indicator, he]

private theorem integral_pairIndicator {T h : ℝ} (ht : 0 ≤ T) (hh : 0 ≤ h) :
    (∫ v in Ioc 0 T, pairIndicator T h v) = volume.real (pairStarts T h) := by
  have hs := pairStarts_measurable ht hh
  change (∫ v, (pairStarts T h).indicator (fun _ => (1 : ℝ)) v ∂volume.restrict (Ioc 0 T)) =
    volume.real (pairStarts T h)
  rw [integral_indicator_const (1 : ℝ) hs, smul_eq_mul, mul_one]
  change (volume.restrict (Ioc 0 T) (pairStarts T h)).toReal = (volume (pairStarts T h)).toReal
  rw [Measure.restrict_apply hs, inter_eq_self_of_subset_left (show pairStarts T h ⊆ Ioc 0 T
    from fun _ H => H.1)]

/-- The average remains exactly the event probability with an independently
certified 1/6 enclosure at every allowed starting height. -/
theorem pairProbability_eq_enclosed_test {T h : ℝ} (ht : 1 ≤ T) (hh : 0 ≤ h)
    (x : ℝ → ℝ) (hx : ∀ v ∈ Ioc 0 T, |x v - reading (2 * T - v) (2 * T - v + h)| ≤ 1 / 6) :
    pairProbability T h = (∫ v in Ioc 0 T, AnchoredPrimeStopLoss.spread (x v - 1)) / T := by
  rw [pairProbability, ← integral_pairIndicator (by linarith : 0 ≤ T) hh]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro v hv
  rw [pairIndicator_eq hv]
  have ha : 1 ≤ 2 * T - v := by linarith only [ht, hv.2]
  have hab : 2 * T - v ≤ 2 * T - v + h := by linarith only [hh]
  simpa only [Nat.cast_one] using (test_of_enclosure ha hab (hx v hv) 1).symm

theorem pairProbability_eq_test {T h : ℝ} (ht : 1 ≤ T) (hh : 0 ≤ h) :
    pairProbability T h = (∫ v in Ioc 0 T, test 1 (2 * T - v) (2 * T - v + h)) / T :=
  by
    simpa only [test, Nat.cast_one] using pairProbability_eq_enclosed_test ht hh
      (fun v => reading (2 * T - v) (2 * T - v + h)) (fun _ _ => by simp)

/-- Exact partition into the excluded and pair-containing events. -/
theorem pairProbability_add_excluded {T h : ℝ} (ht : 0 < T) (hh : 0 ≤ h) :
    pairProbability T h + excludedFraction 1 T h = 1 := by
  have hd : Disjoint (pairStarts T h) (excludedStarts 1 T h) := by
    apply Set.disjoint_left.mpr
    intro v hp he
    have hlt := he.2
    have hge : (2 : ℝ) ≤ count T h v := hp.2
    norm_num at hlt
    linarith
  have hU : pairStarts T h ∪ excludedStarts 1 T h = Ioc 0 T := by
    ext v
    constructor
    · rintro (H | H) <;> exact H.1
    · intro hv
      by_cases hge : 2 ≤ count T h v
      · exact Or.inl ⟨hv, hge⟩
      · refine Or.inr ⟨hv, ?_⟩
        simp only [Set.mem_ofPred_eq, Nat.cast_one]
        linarith only [lt_of_not_ge hge]
  have he : MeasurableSet (excludedStarts 1 T h) :=
    measurableSet_Ioc.inter (measurableSet_lt (measurable_dyadicCount ht.le hh) measurable_const)
  have hf (S : Set ℝ) (hS : S ⊆ Ioc 0 T) : volume S ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Ioc 0 T) ≠ ⊤) (measure_mono hS)
  have hu := congrArg ENNReal.toReal (measure_union hd he (μ := volume))
  rw [hU, ENNReal.toReal_add (hf _ (fun _ H => H.1)) (hf _ (fun _ H => H.1))] at hu
  change volume.real (Ioc 0 T) = volume.real (pairStarts T h) + volume.real (excludedStarts 1 T h) at hu
  rw [Real.volume_real_Ioc, sub_zero, max_eq_left ht.le] at hu
  rw [pairProbability, excludedFraction, ← add_div, ← hu, div_self ht.ne']

theorem pairProbability_le_second {T h : ℝ} (ht : 0 < T) (hh : 0 ≤ h) :
    pairProbability T h ≤ dyadicCoefficient T h 2 := by
  have hcoeff := excludedFraction_ge_factorial ht hh 1
  have hpart := pairProbability_add_excluded ht hh
  change 1 - dyadicCoefficient T h 2 ≤ _ at hcoeff
  linarith only [hcoeff, hpart]

/-- The unconditional first-moment estimate from the contour still has a
linear term in the width. -/
theorem pairProbability_le_half_mean {T h : ℝ} (ht : 0 < T) (hh : 0 ≤ h) :
    pairProbability T h ≤ mean T h / 2 := by
  have hfrac := excludedFraction_ge ht hh 1
  norm_num at hfrac
  linarith only [hfrac, pairProbability_add_excluded ht hh]

/-- The requested inequality for the actual dyadic measure. -/
theorem dyadic_second_le_binary_tail {T h : ℝ} (ht : 0 < T) (hh : 0 ≤ h)
    (M : ℕ) (hM : 2 ≤ M) :
    dyadicCoefficient T h 2 ≤ (M.choose 2 : ℝ) * pairProbability T h +
      (3 / ((M : ℝ) - 1)) * dyadicCoefficient T h 3 := by
  let μ := volume.restrict (Ioc 0 T)
  have hI : Integrable (pairIndicator T h) μ :=
    (integrableOn_const (C := (1 : ℝ)) (by simp : volume (Ioc 0 T) ≠ ⊤)).indicator
      (pairStarts_measurable ht.le hh)
  have h₂ : Integrable (choices T h 2) μ := choices_integrable ht.le hh 2
  have h₃ : Integrable (choices T h 3) μ := choices_integrable ht.le hh 3
  let A := (M.choose 2 : ℝ)
  let D := 3 / ((M : ℝ) - 1)
  have H : ∀ᵐ v ∂μ, choices T h 2 v ≤ A * pairIndicator T h v + D * choices T h 3 v := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := T))] with v hv
    rw [choices_at_start hv, choices_at_start hv, pairIndicator_eq hv]
    exact choose_two_le_binary_tail _ M hM
  have hi := integral_mono_ae h₂ ((hI.const_mul A).add (h₃.const_mul D)) H
  change (∫ v, choices T h 2 v ∂μ) ≤ ∫ v, A * pairIndicator T h v + D * choices T h 3 v ∂μ at hi
  rw [integral_add (hI.const_mul A) (h₃.const_mul D), integral_const_mul, integral_const_mul,
    integral_pairIndicator ht.le hh] at hi
  exact (div_le_div_of_nonneg_right hi ht.le).trans_eq (by
    unfold dyadicCoefficient pairProbability
    dsimp [A, D, μ]
    ring)

/-- One bounded positive strike per tolerance. The height threshold may
depend on the strike. The strike is fixed before taking the height tail. -/
def SparseBinaryUpper : Prop :=
  ∀ c : ℝ, 0 < c → ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
    ∀ᶠ T : ℝ in atTop, pairProbability T (r / scale T) ≤ c * r

private theorem probability_bounds {T : ℝ} (ht : 0 < T) (h : ℝ) :
    0 ≤ pairProbability T h ∧ pairProbability T h ≤ 1 := by
  have hsub : pairStarts T h ⊆ Ioc 0 T := fun _ H => H.1
  have hb := measureReal_mono (μ := volume) hsub (by simp : volume (Ioc 0 T) ≠ ⊤)
  rw [Real.volume_real_Ioc, sub_zero, max_eq_left ht.le] at hb
  exact ⟨div_nonneg ENNReal.toReal_nonneg ht.le, (div_le_one ht).mpr hb⟩

/-- Upper rate in height at one fixed unfolded width. -/
def binaryUpperRate (r : ℝ) : ℝ :=
  limsup (fun T => pairProbability T (r / scale T)) atTop / r

private theorem binaryRate_bounds (r : ℝ) :
    (∀ᶠ T : ℝ in atTop, 0 ≤ pairProbability T (r / scale T)) ∧
    IsBoundedUnder (· ≤ ·) atTop (fun T => pairProbability T (r / scale T)) := by
  refine ⟨(eventually_gt_atTop (0 : ℝ)).mono (fun T ht => (probability_bounds ht _).1), ?_⟩
  exact isBoundedUnder_of_eventually_le ((eventually_gt_atTop (0 : ℝ)).mono
    (fun T ht => (probability_bounds ht (r / scale T)).2))

private theorem binaryUpperRate_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ binaryUpperRate r := by
  apply div_nonneg _ hr.le
  by_contra! hn
  obtain ⟨T, hlt, hle⟩ := ((eventually_lt_of_limsup_lt hn (binaryRate_bounds r).2).and
    (binaryRate_bounds r).1).exists
  exact hlt.not_ge hle

/-- What the first-moment calculation establishes unconditionally for the
actual binary contour rate at each positive fixed width. -/
theorem binaryUpperRate_le_half {r : ℝ} (hr : 0 < r) : binaryUpperRate r ≤ 1 / 2 := by
  apply (div_le_iff₀ hr).2
  apply (limsup_le_iff (isCoboundedUnder_le_of_eventually_le atTop (binaryRate_bounds r).1)
    (binaryRate_bounds r).2).2
  intro z hz
  have hz' : r / 2 < z := by linarith only [hz]
  have hm := ((fixedWidth_mean hr.le).div_const 2).eventually_lt_const hz'
  filter_upwards [hm, eventually_gt_atTop (2 * Real.pi)] with T h ht
  exact (pairProbability_le_half_mean (by linarith [Real.pi_pos] : 0 < T)
    (div_nonneg hr.le (scale_pos ht).le)).trans_lt h

theorem sparseBinary_iff_fixed_limsup : SparseBinaryUpper ↔
    ∀ ε : ℝ, 0 < ε → ∃ r ∈ Ioc (0 : ℝ) 1, binaryUpperRate r ≤ ε := by
  constructor
  · intro H ε hε
    obtain ⟨r, hr, hr1, he⟩ := H ε hε
    refine ⟨r, ⟨hr, hr1⟩, (div_le_iff₀ hr).2 ?_⟩
    apply (limsup_le_iff (isCoboundedUnder_le_of_eventually_le atTop (binaryRate_bounds r).1)
      (binaryRate_bounds r).2).2
    exact fun z hz => he.mono (fun _ h => h.trans_lt hz)
  · intro H ε hε
    obtain ⟨r, hr, he⟩ := H (ε / 2) (half_pos hε)
    refine ⟨r, hr.1, hr.2, ?_⟩
    have h := (div_le_iff₀ hr.1).mp he
    apply (eventually_lt_of_limsup_lt _ (binaryRate_bounds r).2).mono (fun _ hx => hx.le)
    exact h.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) hr.1)

/-- No limit of the binary rate as a function of width is required. -/
theorem sparseBinary_iff_inf_limsup :
    SparseBinaryUpper ↔ sInf (binaryUpperRate '' Ioc (0 : ℝ) 1) = 0 := by
  let S := binaryUpperRate '' Ioc (0 : ℝ) 1
  have hn : S.Nonempty := ⟨binaryUpperRate 1, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩
  have hl : ∀ y ∈ S, 0 ≤ y := by
    rintro y ⟨r, hr, rfl⟩
    exact binaryUpperRate_nonneg hr.1
  have hb : BddBelow S := ⟨0, hl⟩
  change SparseBinaryUpper ↔ sInf S = 0
  rw [sparseBinary_iff_fixed_limsup]
  constructor
  · intro H
    refine le_antisymm ?_ (le_csInf hn hl)
    by_contra! hp
    obtain ⟨r, hr, he⟩ := H (sInf S / 2) (half_pos hp)
    have h := csInf_le hb (show binaryUpperRate r ∈ S from ⟨r, hr, rfl⟩)
    linarith
  · intro he ε hε
    have hex : ∃ y ∈ S, y < ε := by
      by_contra! H
      have h := le_csInf hn H
      linarith
    obtain ⟨y, ⟨r, hr, rfl⟩, hy⟩ := hex
    exact ⟨r, hr, hy.le⟩

theorem sparseSecond_of_sparseBinary (F : FixedWidthThirdUpper) (H : SparseBinaryUpper) :
    SparseSecondUpper := by
  obtain ⟨K, hK, h₃⟩ := thirdCoefficient_linear F
  intro c hc
  obtain ⟨M, hM⟩ := exists_nat_gt (6 * K / c + 2)
  have hm : (2 : ℝ) ≤ M := (le_add_of_nonneg_left (by positivity : 0 ≤ 6 * K / c)).trans hM.le
  have hm' : 2 ≤ M := by exact_mod_cast hm
  have hA : 0 < (M.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hm'
  have hd : 0 < (M : ℝ) - 1 := by linarith
  have hD : 0 ≤ 3 / ((M : ℝ) - 1) := by positivity
  have htail : (3 / ((M : ℝ) - 1)) * K ≤ c / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hd]
    have h := (div_lt_iff₀ hc).mp (show 6 * K / c < (M : ℝ) - 1 by linarith)
    nlinarith only [h]
  obtain ⟨r, hr, hr1, hp⟩ := H (c / (2 * (M.choose 2 : ℝ))) (by positivity)
  refine ⟨r, hr, ?_⟩
  filter_upwards [hp, h₃, eventually_gt_atTop (2 * Real.pi)] with T hP h3 ht
  have h := dyadic_second_le_binary_tail (by linarith [Real.pi_pos] : 0 < T)
    (div_nonneg hr.le (scale_pos ht).le) M hm'
  have hb := mul_le_mul_of_nonneg_left hP hA.le
  have he : (M.choose 2 : ℝ) * (c / (2 * (M.choose 2 : ℝ)) * r) = (c / 2) * r := by
    field_simp [hA.ne']
  have hf := mul_le_mul_of_nonneg_left (h3 r hr.le hr1) hD
  have hd' := mul_le_mul_of_nonneg_right htail hr.le
  nlinarith only [h, hb, he, hf, hd']

theorem pairProbability_mono {T h w : ℝ} (ht : 0 < T) (hhw : h ≤ w) :
    pairProbability T h ≤ pairProbability T w := by
  have hsub : pairStarts T h ⊆ pairStarts T w := by
    rintro v ⟨hv, hp⟩
    refine ⟨hv, ?_⟩
    change 2 ≤ count T h v at hp
    change 2 ≤ count T w v
    rw [count, indicator_of_mem hv] at hp ⊢
    exact hp.trans (Nat.cast_le.mpr (Ncount_mono le_rfl (by linarith only [hhw])))
  have hfin : volume (pairStarts T w) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Ioc 0 T) ≠ ⊤)
      (measure_mono (show pairStarts T w ⊆ Ioc 0 T from fun _ H => H.1))
  exact div_le_div_of_nonneg_right (measureReal_mono hsub hfin) ht.le

private theorem witness_width_le {c r : ℝ} (hr : 0 < r)
    (he : ∀ᶠ T : ℝ in atTop, dyadicCoefficient T (r / scale T) 2 ≤ c * r) :
    r ≤ 1 + 2 * c := by
  have hm := fixedWidth_mean hr.le
  have hlim := (hm.pow 2).sub hm
  have hu : r^2 - r ≤ 2 * c * r := by
    apply le_of_tendsto hlim
    filter_upwards [he, eventually_gt_atTop (2 * Real.pi)] with T h ht
    have ht0 : 0 < T := by linarith [Real.pi_pos]
    have hid := secondCoefficient_eq_variance ht0 (div_nonneg hr.le (scale_pos ht).le)
    have hv : 0 ≤ variance T (r / scale T) :=
      div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) ht0.le
    change mean T (r / scale T)^2 - mean T (r / scale T) ≤ 2 * c * r
    linarith only [hid, h, hv]
  apply le_of_mul_le_mul_right _ hr
  nlinarith only [hu]

/-- The radius cap removes a vacuous binary criterion at unbounded widths.
Under the fixed cubic bound this binary condition has exactly the strength
of the repository's sparse second factorial upper bound. -/
theorem sparseBinary_iff_sparseSecond (F : FixedWidthThirdUpper) :
    SparseBinaryUpper ↔ SparseSecondUpper := by
  refine ⟨sparseSecond_of_sparseBinary F, ?_⟩
  intro H c hc
  let d := min (c / 2) (1 / 2)
  have hd : 0 < d := lt_min (half_pos hc) (by norm_num)
  have hdc : d ≤ c / 2 := min_le_left _ _
  have hd1 : d ≤ 1 / 2 := min_le_right _ _
  obtain ⟨r, hr, he⟩ := H d hd
  have hrr := witness_width_le hr he
  have hr2 : r ≤ 2 := by linarith only [hrr, hd1]
  let u := min r 1
  have hu : 0 < u := lt_min hr zero_lt_one
  refine ⟨u, hu, min_le_right _ _, ?_⟩
  filter_upwards [he, eventually_gt_atTop (2 * Real.pi)] with T h ht
  have ht0 : 0 < T := by linarith [Real.pi_pos]
  have hscale := (scale_pos ht).le
  have hb := (pairProbability_mono ht0
    (div_le_div_of_nonneg_right (min_le_left r 1) hscale)).trans
      ((pairProbability_le_second ht0 (div_nonneg hr.le hscale)).trans h)
  apply hb.trans
  by_cases hrs : r ≤ 1
  · dsimp [u]
    rw [min_eq_left hrs]
    exact mul_le_mul_of_nonneg_right (by linarith : d ≤ c) hr.le
  · dsimp [u]
    rw [min_eq_right (le_of_not_ge hrs), mul_one]
    calc
      d * r ≤ d * 2 := mul_le_mul_of_nonneg_left hr2 hd.le
      _ ≤ c := by linarith only [hdc]

/-- The signed contour isolates the same open arithmetic estimate on its
horizontal edges. The bound must hold on a height tail at a fixed radius. -/
theorem sparseBinary_iff_horizontal (F : FixedWidthThirdUpper) :
    SparseBinaryUpper ↔ ∀ c : ℝ, 0 < c → ∀ J : ℕ, ∃ j ≥ J, ∀ᶠ T : ℝ in atTop,
      horizontalMean T (-((1 / 2 : ℝ)^j)) ((1 / 2 : ℝ)^j) ≤ 1 + c :=
  (sparseBinary_iff_sparseSecond F).trans
    (sparseSecond_iff_variance.trans sparseVarianceUpper_iff_horizontal)

theorem hmh_and_density_of_sparse_binary (F : FixedWidthThirdUpper) (H : SparseBinaryUpper) :
    ((fun T : ℝ => ∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ)^2)
        ~[atTop] (fun T => (Ncount 0 T : ℝ))) ∧
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun T : ℝ => ((simpleCriticalCount (2 * T) : ℝ) - simpleCriticalCount T)/
      (Ncount T (2 * T) : ℝ)) atTop (𝓝 1) :=
  hmh_and_density_of_sparse_second (sparseSecond_of_sparseBinary F H)

/-- The arithmetic conclusion in the physical formulation of Fujii's external
input and the infimum formulation of the remaining binary estimate. -/
theorem hmh_and_density_of_binary_rate (F : FujiiDyadicThird)
    (H : sInf (binaryUpperRate '' Ioc (0 : ℝ) 1) = 0) :
    ((fun T : ℝ => ∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ)^2)
        ~[atTop] (fun T => (Ncount 0 T : ℝ))) ∧
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun T : ℝ => ((simpleCriticalCount (2 * T) : ℝ) - simpleCriticalCount T)/
      (Ncount T (2 * T) : ℝ)) atTop (𝓝 1) :=
  hmh_and_density_of_sparse_binary (fixedWidthThird_of_fujii F)
    (sparseBinary_iff_inf_limsup.mpr H)

#print axioms choose_two_le_binary_tail
#print axioms pairProbability_eq_enclosed_test
#print axioms dyadic_second_le_binary_tail
#print axioms binaryUpperRate_le_half
#print axioms sparseBinary_iff_inf_limsup
#print axioms sparseBinary_iff_sparseSecond
#print axioms sparseBinary_iff_horizontal
#print axioms hmh_and_density_of_sparse_binary
#print axioms hmh_and_density_of_binary_rate
end RiemannResearch.Analysis.ContourWindowExclusion
