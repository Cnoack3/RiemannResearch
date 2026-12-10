import RiemannResearch.Analysis.FMZSmallFrequencySufficiency
import RiemannResearch.Analysis.ActualZeroCountNormalization
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Bornology

/-!
# The converse critical Sobolev criterion for the actual signed FMZ statistic

This formalizes the necessity argument of §5 of *Critical Sobolev tests for the
signed FMZ ordinate law*. The squared norm of the ordinate functional is
computed in ordinary complex ℓ² after dividing the coefficients by √W.
Riemann–von Mangoldt and positivity of cos on [-1,1] then detect the modes
of frequency at most exp(-X). Banach–Steinhaus produces one fixed test.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.GeneralFrequencyFMZ
open ActualZeroOrdinate ZeroOrdinate

private abbrev Lattice (d : ℕ) := Fin d → ℤ
private abbrev H (d : ℕ) := lp (fun _ : Lattice d => ℂ) 2
private def W {d : ℕ} (k : Lattice d) : ℝ := (1 + ‖k‖) ^ (d+2)
private lemma W_pos {d : ℕ} (k : Lattice d) : 0 < W k := by unfold W; positivity

private lemma invW_summable (d : ℕ) : Summable (fun k : Lattice d => (W k)⁻¹) := by
  have h := ActualPrimeTorusFMZ.summable_pi_int_one_add_norm_rpow
    (ι := Fin d) (-((d+2 : ℕ) : ℝ)) (by simp)
  refine h.congr fun k => ?_
  change _ = ((1 + ‖k‖)^(d+2))⁻¹
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]

private def coefficients {d : ℕ} (x : H d) (k : Lattice d) : ℂ :=
  x k / (Real.sqrt (W k) : ℂ)

private lemma coefficients_energy {d : ℕ} (x : H d) :
    Summable (FMZCriticalSobolev.energy (coefficients x)) := by
  have h : Summable fun k => ‖x k‖ ^ (2 : ℕ) := by
    simpa using (lp.memℓp x).summable (by norm_num)
  refine h.congr fun k => ?_
  have hW := W_pos k
  change ‖x k‖^2 = ‖x k / (Real.sqrt (W k) : ℂ)‖^2 * W k
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    div_pow, Real.sq_sqrt hW.le, div_mul_cancel₀ _ hW.ne']

private lemma mode_upper (u T : ℝ) (hT : 0 < T) :
    ‖ordinateMode T u‖ ≤ (Ncount 0 T : ℝ) / T := by
  by_cases hu : u = 0
  · simp [hu, ordinateMode, orient, div_nonneg (Nat.cast_nonneg _) hT.le]
  rw [ordinateMode_eq, if_neg hu, sub_zero, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hT]
  exact div_le_div_of_nonneg_right (norm_ordinateSum_le_count T u) hT.le

private def rowValue {d : ℕ} (u : Lattice d → ℝ) (T : ℝ) (k : Lattice d) : ℂ :=
  star (ordinateMode T (u k)) / (Real.sqrt (W k) : ℂ)

private lemma rowValue_sq {d : ℕ} (u : Lattice d → ℝ) (T : ℝ) (k : Lattice d) :
    ‖rowValue u T k‖ ^ 2 = ‖ordinateMode T (u k)‖ ^ 2 * (W k)⁻¹ := by
  rw [rowValue, norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (W_pos k).le, div_eq_mul_inv]

private def row {d : ℕ} (u : Lattice d → ℝ) (T : ℝ) (hT : 0 < T) : H d := by
  refine ⟨rowValue u T, ?_⟩
  apply (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).2
  suffices hs : Summable (fun k => ‖rowValue u T k‖ ^ (2 : ℕ)) by simpa using hs
  apply ((invW_summable d).mul_left (((Ncount 0 T : ℝ) / T)^2)).of_norm_bounded
  intro k
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), rowValue_sq]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (mode_upper _ T hT) 2) (inv_nonneg.mpr (W_pos k).le)

private def evaluation {d : ℕ} (u : Lattice d → ℝ) (T : ℝ) (hT : 0 < T) : H d →L[ℂ] ℂ :=
  innerSL ℂ (row u T hT)

private lemma evaluation_eq {d : ℕ} (u : Lattice d → ℝ) (T : ℝ) (hT : 0 < T) (x : H d) :
    evaluation u T hT x = ∑' k, coefficients x k * ordinateMode T (u k) := by
  rw [evaluation, innerSL_apply_apply, lp.inner_eq_tsum]
  apply tsum_congr
  intro k
  change inner ℂ (rowValue u T k) (x k) = _
  rw [RCLike.inner_apply]
  change x k * star (star (ordinateMode T (u k)) / (Real.sqrt (W k) : ℂ)) =
    (x k / (Real.sqrt (W k) : ℂ)) * ordinateMode T (u k)
  rw [star_div₀, star_star, Complex.star_def, Complex.conj_ofReal]
  ring

private lemma evaluation_norm_sq {d : ℕ} (u : Lattice d → ℝ) (T : ℝ) (hT : 0 < T) :
    ‖evaluation u T hT‖ ^ 2 = ∑' k, ‖ordinateMode T (u k)‖ ^ 2 * (W k)⁻¹ := by
  rw [evaluation, innerSL_apply_norm]
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) (row u T hT)
  have h' : ‖row u T hT‖ ^ 2 = ∑' k, ‖rowValue u T k‖ ^ (2 : ℕ) := by simpa [row] using h
  simpa only [rowValue_sq] using h'

/-- Near the zero frequency, every sampled zero occurrence lies on the same
positive cosine arc. The endpoint is included and the exact zero mode is excluded. -/
theorem small_frequency_cosine_lower {T u : ℝ} (hT : 0 < T) (hu : u ≠ 0)
    (hband : |u| * T ≤ 1) :
    Real.cos 1 * ((Ncount 0 T : ℝ) / T) ≤ (ordinateMode T u).re := by
  rw [ordinateMode_eq, if_neg hu, sub_zero, Complex.div_ofReal_re, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hT.le
  rw [ordinateSum, sum_eq_copies, Complex.re_sum, ← card_copies]
  calc
    _ = ∑ _c : Copies T, Real.cos 1 := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun c _ => by
      obtain ⟨_, hpos, hle⟩ := mem_cutoff.mp c.1.2
      have hsmall : |u * c.1.1.im| ≤ 1 := by
        rw [abs_mul, abs_of_pos hpos]
        exact (mul_le_mul_of_nonneg_left hle (abs_nonneg _)).trans hband
      have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_gt_three]) hsmall
      rw [Real.cos_abs] at hcos
      simpa [phase, Complex.exp_re] using hcos

private def slope : ℝ := Real.cos 1 / (4 * Real.pi)
private lemma slope_pos : 0 < slope := by
  unfold slope
  apply div_pos _ (by positivity)
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith [Real.pi_gt_three]

private lemma eventually_mode_lower :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, 0 < |u| → |u| ≤ Real.exp (-X) →
      slope * X ≤ ‖ordinateMode (Real.exp X) u‖ := by
  have hn := (tendsto_count_div_mainTerm.comp Real.tendsto_exp_atTop).eventually_const_lt
    (by norm_num : (1/2 : ℝ) < 1)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hn] with X hX hcount u hu hsmall
  change 1/2 < (Ncount 0 (Real.exp X) : ℝ) / (Real.exp X * Real.log (Real.exp X) / (2*Real.pi)) at hcount
  rw [Real.log_exp] at hcount
  have hh := (lt_div_iff₀ (show 0 < Real.exp X * X / (2 * Real.pi) by positivity)).1 hcount
  have hcnt : X / (4*Real.pi) ≤ (Ncount 0 (Real.exp X) : ℝ) / Real.exp X := by
    apply (le_div_iff₀ (Real.exp_pos _)).2
    calc
      _ = (1/2 : ℝ) * (Real.exp X * X / (2*Real.pi)) := by
        field_simp [Real.pi_ne_zero] <;> ring
      _ ≤ _ := hh.le
  have hband : |u| * Real.exp X ≤ 1 := by
    apply (mul_le_mul_of_nonneg_right hsmall (Real.exp_pos X).le).trans_eq
    rw [← Real.exp_add]; simp
  have hcos : 0 < Real.cos 1 := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  calc
    slope * X = Real.cos 1 * (X / (4 * Real.pi)) := by unfold slope; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcnt hcos.le
    _ ≤ _ := small_frequency_cosine_lower (Real.exp_pos _) (abs_pos.mp hu) hband
    _ ≤ _ := (le_abs_self _).trans (Complex.abs_re_le_norm _)

/-- A universal positive lower slope on every nonzero frequency whose phase
moves by at most one radian up to the height exp X. -/
theorem exists_ordinate_small_frequency_lower : ∃ c : ℝ, 0 < c ∧
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, 0 < |u| → |u| ≤ Real.exp (-X) →
      c * X ≤ ‖ordinateMode (Real.exp X) u‖ :=
  ⟨slope, slope_pos, eventually_mode_lower⟩

private lemma D_le {d : ℕ} (u : Lattice d → ℝ) (X : ℝ) :
    smallFrequencyInverseMass u X ≤ ∑' k : Lattice d, (W k)⁻¹ := by
  unfold smallFrequencyInverseMass nearZeroMass
  apply Real.tsum_le_of_sum_le
  · intro k
    change 0 ≤ (if 0 < |u k| ∧ |u k| ≤ Real.exp (-X) then (W k)⁻¹ else 0)
    split_ifs <;> first | exact (inv_pos.mpr (W_pos k)).le | exact le_rfl
  · intro s
    refine (Finset.sum_le_sum fun k _ => ?_).trans ((invW_summable d).sum_le_tsum s
      (fun k _ => inv_nonneg.mpr (W_pos k).le))
    change (if _ then (W k)⁻¹ else 0) ≤ (W k)⁻¹
    split_ifs <;> simp [le_of_lt (W_pos k)]

private lemma D_norm {d : ℕ} (u : Lattice d → ℝ) :
    ∀ᶠ X : ℝ in atTop, slope^2 * (X^2 * smallFrequencyInverseMass u X) ≤
      ‖evaluation u (Real.exp X) (Real.exp_pos X)‖^2 := by
  filter_upwards [eventually_mode_lower, eventually_ge_atTop (0 : ℝ)] with X hm hX
  rw [evaluation_norm_sq, ← mul_assoc]
  unfold smallFrequencyInverseMass nearZeroMass
  rw [← tsum_mul_left]
  have hs : Summable fun k => ‖ordinateMode (Real.exp X) (u k)‖^2 * (W k)⁻¹ := by
    have h := (lp.memℓp (row u (Real.exp X) (Real.exp_pos X))).summable (by norm_num)
    have h' : Summable (fun k => ‖rowValue u (Real.exp X) k‖ ^ (2 : ℕ)) := by
      simpa [row] using h
    simpa only [rowValue_sq] using h'
  apply Real.tsum_le_of_sum_le
  · intro k
    change 0 ≤ slope^2 * X^2 *
      (if 0 < |u k| ∧ |u k| ≤ Real.exp (-X) then (W k)⁻¹ else 0)
    apply mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    split_ifs <;> first | exact (inv_pos.mpr (W_pos k)).le | exact le_rfl
  · intro s
    refine (Finset.sum_le_sum fun k _ => ?_).trans (hs.sum_le_tsum s
      (fun k _ => mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (W_pos k).le)))
    change slope^2 * X^2 * (if _ then (W k)⁻¹ else 0) ≤ _
    split_ifs with hk
    · rw [← mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg slope_pos.le hX)
        (hm _ hk.1 hk.2) 2) (inv_nonneg.mpr (W_pos k).le)
    · simp [mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (W_pos k).le)]

/-- Failure of the inverse-mass bound gives a *single* finite-energy test with
unbounded signed statistics along a sequence of heights tending to infinity. -/
theorem unbounded_critical_test_of_unbounded_inverse_mass {d : ℕ} (u : Lattice d → ℝ)
    (hbad : ¬ ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → X^2 * smallFrequencyInverseMass u X ≤ C) :
    ∃ (a : Lattice d → ℂ) (T : ℕ → ℝ), Summable (FMZCriticalSobolev.energy a) ∧
      Tendsto T atTop atTop ∧ ¬ BddAbove (Set.range fun n =>
        ‖(ActualZeroOrdinate.sum (T n) (fun ρ => centeredOrbitTest a u ρ.im)) / (T n : ℂ)‖) := by
  classical
  let D := smallFrequencyInverseMass u
  let S := ∑' k : Lattice d, (W k)⁻¹
  have hS : 0 ≤ S := tsum_nonneg fun k => inv_nonneg.mpr (W_pos k).le
  push_neg at hbad
  choose X hXone hXbig using (fun n : ℕ => hbad ((n : ℝ)^2 * S + n))
  have hXlo (n : ℕ) : (n : ℝ) ≤ X n := by
    by_contra! h
    have hsq := pow_le_pow_left₀ (zero_le_one.trans (hXone n)) h.le 2
    have hle := mul_le_mul hsq (D_le u (X n))
      (show 0 ≤ smallFrequencyInverseMass u (X n) by
        unfold smallFrequencyInverseMass nearZeroMass; apply tsum_nonneg; intro k; split_ifs <;> positivity)
      (sq_nonneg _)
    linarith [hXbig n, show 0 ≤ (n : ℝ) by positivity]
  have hXt : Tendsto X atTop atTop :=
    tendsto_atTop_mono hXlo tendsto_natCast_atTop_atTop
  let T := fun n => Real.exp (X n)
  let A := fun n => evaluation u (T n) (Real.exp_pos (X n))
  have hTt : Tendsto T atTop atTop := Real.tendsto_exp_atTop.comp hXt
  have hbadA : ¬ ∃ C : ℝ, ∀ n, ‖A n‖ ≤ C := by
    rintro ⟨C, hC⟩
    have hn : ∀ᶠ n : ℕ in atTop, C^2 / slope^2 < (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_gt_atTop _
    obtain ⟨n, h1, h2⟩ := ((hXt.eventually (D_norm u)).and hn).exists
    have hpos := sq_pos_of_pos slope_pos
    have hc := (div_lt_iff₀ hpos).1 h2
    have hbig : (n : ℝ) < (X n)^2 * D (X n) := by
      have hnon := mul_nonneg (sq_nonneg (n : ℝ)) hS
      linarith [hXbig n]
    have hl := mul_lt_mul_of_pos_left hbig hpos
    have hh := pow_le_pow_left₀ (norm_nonneg (A n)) (hC n) 2
    change slope^2 * ((X n)^2 * D (X n)) ≤ ‖A n‖^2 at h1
    linarith
  have hx : ∃ x : H d, ¬ BddAbove (Set.range fun n => ‖A n x‖) := by
    by_contra! hf
    apply hbadA
    apply banach_steinhaus
    intro x
    obtain ⟨C, hC⟩ := hf x
    exact ⟨C, fun n => hC (Set.mem_range_self n)⟩
  obtain ⟨x, hx⟩ := hx
  refine ⟨coefficients x, T, coefficients_energy x, hTt, ?_⟩
  have ha := FMZCriticalSobolev.summable_norm_of_energy (coefficients_energy x)
  simpa only [centeredOrbitTest_exchange _ _ ha, A, evaluation_eq] using hx

/-- Under the two published analytic inputs, the single arithmetic inverse-mass
bound is equivalent to the actual signed limit for every critical Sobolev test. -/
theorem all_critical_tests_iff_small_inverse_mass {d : ℕ} (α : Fin d → ℝ)
    (hFMZ : FMZRealLandauFormula) (hSim : SimonicDyadicSource) :
    (∀ a : (Fin d → ℤ) → ℂ, Summable (FMZCriticalSobolev.energy a) →
      Tendsto (fun T : ℝ =>
        (ActualZeroOrdinate.sum T (fun ρ => centeredOrbitTest a (angularFrequency α) ρ.im)) / (T : ℂ))
        atTop (𝓝 (∑' k, a k * mainMode (angularFrequency α k)))) ↔
    ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → X^2 * smallFrequencyInverseMass (angularFrequency α) X ≤ C := by
  constructor
  · intro hall
    by_contra hbad
    obtain ⟨a, T, ha, hT, hun⟩ := unbounded_critical_test_of_unbounded_inverse_mass _ hbad
    exact hun (Metric.isBounded_range_of_tendsto _ (((hall a ha).comp hT).norm)).bddAbove
  · rintro ⟨C, hC⟩ a ha
    exact criticalSobolev_FMZ_of_small_inverse_mass α hC hFMZ hSim a ha

end RiemannResearch.Analysis.GeneralFrequencyFMZ
