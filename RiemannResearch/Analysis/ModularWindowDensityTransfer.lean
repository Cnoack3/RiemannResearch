import RiemannResearch.Analysis.AriasRodgersTruncatedRanks
import RiemannResearch.Analysis.ActualSelbergMicroscopicBands
import RiemannResearch.Analysis.SignedPrimeWideBandPairs
import RiemannResearch.Analysis.ExactThetaGapEquicontinuity

/-!
# Whole-line error when postponing exterior occurrences inside modular windows

The modification of an inclusive prefix on postponing a label from `u` to
`v ≥ u` is exactly the indicator of `[u,v)`. Its integral over the entire
unfolded line is the displacement. In a physical prime-period window the
displacement in theta units is at most a constant times the period times
`log(T+3)`. Summing the charges of exterior copies uses a single density
bound through height `T`. The original cumulative mass is restored at the
right endpoint of each window.

For the one-logarithm density input see Baluyot, *On the Zeros of Riemann’s
Zeta-function* (2017), Theorem 1.2.1, as in `ActualSelbergMicroscopicBands`.
The Selberg branch takes this estimate as an explicit hypothesis at a fixed slope.
The wider Ingham branch uses the repository's proved exterior bound.
The modification uses the actual exterior labels. Determining their marks
from approximate data is a separate question.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators Interval
namespace RiemannResearch.Analysis.ModularWindowDensity
open ActualZeroOrdinate ActualZeroDiscrepancy ActualZeroCollisionCertificate
open PrimeCountingWindow MontgomeryPositiveGap AriasRodgersPrimeRanks
open AriasRodgersSpacing ThreePrimeFirstGap AriasRodgersHeight
open RiemannResearch.RH.PrimePhaseCRT

/-- Clip the last modular cell at the observation height. -/
def delayedHeight (p : ℕ) (H T t : ℝ) : ℝ :=
  min T (endpoint p H ⌈(t - H) / primePeriod p⌉)

theorem delayedHeight_bounds {p : ℕ} (hp : p.Prime) {H T t : ℝ} (ht : t ≤ T) :
    t ≤ delayedHeight p H T t ∧ delayedHeight p H T t ≤ T ∧
      delayedHeight p H T t - t ≤ primePeriod p := by
  let k := ⌈(t - H) / primePeriod p⌉
  have h := (mem_periodWindow_iff hp H t k).mpr rfl
  have hstep : endpoint p H (k - 1) = endpoint p H k - primePeriod p := by
    simp only [endpoint, Int.cast_sub, Int.cast_one]
    ring
  change endpoint p H (k - 1) < t ∧ t ≤ endpoint p H k at h
  rw [hstep] at h
  have hmin : delayedHeight p H T t ≤ endpoint p H k := min_le_right _ _
  exact ⟨le_min ht h.2, min_le_left _ _, by linarith [h.1]⟩

theorem delayedHeight_le_endpoint {p : ℕ} (hp : p.Prime) {H T t : ℝ} {k : ℤ}
    (ht : t ≤ endpoint p H k) : delayedHeight p H T t ≤ endpoint p H k := by
  have hl := primePeriod_pos hp
  have h : ⌈(t - H) / primePeriod p⌉ ≤ k := by
    apply Int.ceil_le.mpr
    apply (div_le_iff₀ hl).mpr
    unfold endpoint at ht
    linarith
  unfold delayedHeight
  refine (min_le_right _ _).trans ?_
  unfold endpoint
  exact add_le_add_right (mul_le_mul_of_nonneg_right (Int.cast_le.mpr h) hl.le) H

/-- A postponed jump has its original mass as soon as the new position is reached. -/
def delayPulse (u v : ℝ) : ℝ → ℝ := (Ico u v).indicator (fun _ => (1 : ℝ))

theorem delayPulse_eq {u v : ℝ} (h : u ≤ v) (s : ℝ) :
    delayPulse u v s = (if u ≤ s then 1 else 0) - (if v ≤ s then 1 else 0) := by
  by_cases hu : u ≤ s
  · by_cases hv : v ≤ s
    · simp [delayPulse, hu, hv, not_lt_of_ge hv]
    · simp [delayPulse, hu, hv, lt_of_not_ge hv]
  · simp [delayPulse, hu, show ¬v ≤ s from fun hv => hu (h.trans hv)]

theorem delayPulse_integrable (u v : ℝ) : Integrable (delayPulse u v) :=
  (integrableOn_const (C := (1 : ℝ)) (by simp [Real.volume_Ico])).integrable_indicator
    measurableSet_Ico

theorem integral_delayPulse {u v : ℝ} (h : u ≤ v) : ∫ s, delayPulse u v s = v - u := by
  rw [delayPulse, integral_indicator measurableSet_Ico, setIntegral_const,
    Real.volume_real_Ico_of_le h, smul_eq_mul, mul_one]

/-- The initial segment is unaffected. Clipping to `H` has zero delay there. -/
def startHeight (H T : ℝ) (i : Copies T) : ℝ := max H (min T (copyOrdinate T i))

theorem startHeight_mem {H T : ℝ} (ht : H ≤ T) (i : Copies T) :
    startHeight H T i ∈ Icc H T := ⟨le_max_left _ _, max_le ht (min_le_left _ _)⟩

theorem delayedHeight_base {H T : ℝ} (ht : H ≤ T) (p : ℕ) : delayedHeight p H T H = H := by
  simp [delayedHeight, endpoint, min_eq_right ht]

/-- Cumulative count lost by postponing the indicated occurrences to their
modular right endpoints. Copies retain the analytic weights of every zero. -/
def delay (p : ℕ) (H T : ℝ) (E : Finset (Copies T)) (s : ℝ) : ℝ :=
  ∑ i ∈ E, delayPulse (smoothCount (startHeight H T i))
    (smoothCount (delayedHeight p H T (startHeight H T i))) s

theorem delay_integrable (p : ℕ) (H T : ℝ) (E : Finset (Copies T)) : Integrable (delay p H T E) :=
  integrable_finsetSum _ (fun _ _ => delayPulse_integrable _ _)

theorem delay_nonneg (p : ℕ) (H T : ℝ) (E : Finset (Copies T)) (s : ℝ) :
    0 ≤ delay p H T E s := by
  apply Finset.sum_nonneg
  intro i _
  simp only [delayPulse, Set.indicator_apply]
  split_ifs <;> norm_num

/-- At each physical window boundary the original inclusive prefix is restored. -/
theorem delay_at_endpoint {p : ℕ} (hp : p.Prime) {H T : ℝ} (ht : H ≤ T)
    (hm : StrictMonoOn smoothCount (Ici H)) (E : Finset (Copies T)) (k : ℤ)
    (hk : H ≤ endpoint p H k) : delay p H T E (smoothCount (endpoint p H k)) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  let t := startHeight H T i
  have hmem := startHeight_mem ht i
  have hdel := (delayedHeight_bounds (H := H) hp hmem.2).1
  unfold delayPulse
  apply Set.indicator_of_notMem
  rintro ⟨hlo, hhi⟩
  have ht' : t ≤ endpoint p H k := by
    by_contra! h
    exact (not_lt_of_ge hlo) (hm hk hmem.1 h)
  exact (not_lt_of_ge (hm.monotoneOn (hmem.1.trans hdel) hk
    (delayedHeight_le_endpoint hp ht'))) hhi

/-- Exact cost over the entire unfolded real line. -/
theorem wholeLine_delay_eq {p : ℕ} (hp : p.Prime) {H T : ℝ} (ht : H ≤ T)
    (hm : StrictMonoOn smoothCount (Ici H)) (E : Finset (Copies T)) :
    (∫ s, |delay p H T E s|) = ∑ i ∈ E,
      (smoothCount (delayedHeight p H T (startHeight H T i)) -
        smoothCount (startHeight H T i)) := by
  simp_rw [abs_of_nonneg (delay_nonneg p H T E _)]
  unfold delay
  rw [integral_finsetSum _ (fun _ _ => delayPulse_integrable _ _)]
  apply Finset.sum_congr rfl
  intro i _
  have hmem := startHeight_mem ht i
  have hdel := (delayedHeight_bounds (H := H) hp hmem.2).1
  exact integral_delayPulse (hm.monotoneOn hmem.1 (hmem.1.trans hdel) hdel)

theorem wholeLine_delay_le :
    ∃ K : ℝ, 0 < K ∧ ∀ {p : ℕ}, p.Prime → ∀ {H T : ℝ}, 1 ≤ H → H ≤ T →
      StrictMonoOn smoothCount (Ici H) → ∀ E : Finset (Copies T),
      (∫ s, |delay p H T E s|) ≤ K * primePeriod p * Real.log (T + 3) * E.card := by
  obtain ⟨K, hK, hb⟩ := RvM.mu_le_log gammaFacts
  refine ⟨K, hK, ?_⟩
  intro p hp H T hH ht hm E
  rw [wholeLine_delay_eq hp ht hm]
  calc
    _ ≤ ∑ _i ∈ E, K * Real.log (T + 3) * primePeriod p := by
      apply Finset.sum_le_sum
      intro i _
      let u := startHeight H T i
      let v := delayedHeight p H T u
      have hu := startHeight_mem ht i
      obtain ⟨huv, hvT, hvu⟩ := delayedHeight_bounds (H := H) hp hu.2
      have hle : ‖∫ y in u..v, mu y‖ ≤ K * Real.log (T + 3) * |v - u| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro y hy
        rw [uIoc_of_le (show u ≤ v from huv)] at hy
        have h1 := (hH.trans hu.1).trans hy.1.le
        rw [Real.norm_eq_abs]
        exact (hb y h1).trans (mul_le_mul_of_nonneg_left
          (Real.log_le_log (by linarith) (by linarith [hy.2.trans hvT])) hK.le)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (show u ≤ v from huv))] at hle
      rw [smoothCount_sub]
      refine ((le_abs_self _).trans hle).trans (mul_le_mul_of_nonneg_left hvu ?_)
      exact mul_nonneg hK.le (Real.log_nonneg (by linarith))
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

/-- A single all-height estimate for the number of affected occurrences. -/
def SmallExterior (E : (T : ℝ) → Finset (Copies T)) : Prop :=
  Tendsto (fun T => ((E T).card : ℝ) / T) atTop (𝓝 0)

private theorem smallExterior_of_exp {E : (T : ℝ) → Finset (Copies T)} {g : ℝ → ℝ}
    (hg : Tendsto g atTop atTop) {C : ℝ}
    (hb : ∀ᶠ T : ℝ in atTop, ((E T).card : ℝ) ≤ C * T * Real.exp (-(g T))) : SmallExterior E := by
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hg).const_mul C
  simp only [Function.comp_def, mul_zero] at h
  apply squeeze_zero' _ _ h
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
    exact div_nonneg (Nat.cast_nonneg _) ht.le
  · filter_upwards [hb, eventually_gt_atTop (0 : ℝ)] with T hB ht
    exact (div_le_iff₀ ht).mpr (hB.trans_eq (by ring))

open scoped Classical in
/-- Exterior of the symmetric Ingham band with half-width
`((9/4) log log T + (3/4) g(T)) / log T`. -/
def inghamExterior (g : ℝ → ℝ) (T : ℝ) : Finset (Copies T) :=
  Finset.univ \ wideInghamPairBand T (g T)

theorem ingham_smallExterior (g : ℝ → ℝ) (hg : Tendsto g atTop atTop) :
    SmallExterior (inghamExterior g) := by
  obtain ⟨C, _, hb⟩ := wideInghamBand_exterior_bound
  refine smallExterior_of_exp hg (C := C) ?_
  filter_upwards [hb, hg.eventually_ge_atTop 0] with T ht h
  exact ht (g T) h

/-- Selberg's one-logarithm count loses a factor `log T` before exponentiation.
One `log log T` in the scaled width absorbs it. -/
def selbergWidth (a : ℝ) (g : ℝ → ℝ) (T : ℝ) : ℝ :=
  (Real.log (Real.log T) + g T) / (a * Real.log T)

open scoped Classical in
def selbergExterior (a : ℝ) (g : ℝ → ℝ) (T : ℝ) : Finset (Copies T) :=
  Finset.univ \ centralStrip T (Real.log T * selbergWidth a g T)

theorem selberg_smallExterior {a : ℝ} (ha : 0 < a) (hs : UniformSelbergDensity a)
    (g : ℝ → ℝ) (hg : Tendsto g atTop atTop) : SmallExterior (selbergExterior a g) := by
  classical
  obtain ⟨C, U, hC, hU, hS⟩ := hs
  refine smallExterior_of_exp hg (C := 2 * C) ?_
  filter_upwards [eventually_ge_atTop U, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    hg.eventually_ge_atTop 0] with T hT hl hgT
  have ht := hU.trans_le hT
  have ht' : 0 < T := zero_lt_one.trans ht
  have hl' : 0 < Real.log T := Real.log_pos ht
  let r := selbergWidth a g T
  have hr : 0 ≤ r := div_nonneg (add_nonneg (Real.log_nonneg hl) hgT) (mul_pos ha hl').le
  have hcnt : rightInclusiveCount T (1 / 2 + r) ≤ C * T * Real.exp (-(g T)) := by
    by_cases hr' : 1 / 2 + r ≤ 1
    · have h := (selbergDensityBound_iff_exp T C a ht').mp (hS T hT)
        (1 / 2 + r) ⟨by linarith, hr'⟩
      have he : -(a * Real.log T) * (1 / 2 + r - 1 / 2) =
          -(g T) - Real.log (Real.log T) := by
        dsimp [r, selbergWidth]
        field_simp
        ring
      rw [he, Real.exp_sub, Real.exp_log hl'] at h
      exact h.trans_eq (by field_simp)
    · have hz : rightInclusiveCount T (1 / 2 + r) = 0 := by
        unfold rightInclusiveCount realSum
        apply Finset.sum_eq_zero
        intro ρ hρ
        have hlt := (mem_cutoff.mp hρ).1.2.2.trans (lt_of_not_ge hr')
        simp only [if_neg (not_le.mpr hlt), mul_zero]
      rw [hz]
      positivity
  unfold selbergExterior
  rw [horizontal_strip_outside_card ht r]
  calc
    _ ≤ 2 * rightInclusiveCount T (1 / 2 + r) := strictTail_le_twice_inclusive T r hr
    _ ≤ 2 * (C * T * Real.exp (-(g T))) := mul_le_mul_of_nonneg_left hcnt (by norm_num)
    _ = _ := by ring

/-- The same estimate over the whole unfolded line at every sufficiently large height.
No window-by-window density hypothesis is needed. -/
theorem wholeLine_delay_normalized {p : ℕ} (hp : p.Prime) {H : ℝ} (hH : 1 ≤ H)
    (hm : StrictMonoOn smoothCount (Ici H)) {E : (T : ℝ) → Finset (Copies T)}
    (hE : SmallExterior E) :
    Tendsto (fun T => (∫ s, |delay p H T (E T) s|) / (T * (1 + Real.log (T + 3))))
      atTop (𝓝 0) := by
  obtain ⟨K, hK, hb⟩ := wholeLine_delay_le
  unfold SmallExterior at hE
  have he := hE.const_mul (K * primePeriod p)
  simp only [mul_zero] at he
  have hL := primePeriod_pos hp
  apply squeeze_zero' _ _ he
  · filter_upwards [eventually_ge_atTop H] with T ht
    have ht' : 0 < T := zero_lt_one.trans_le (hH.trans ht)
    have hl := Real.log_nonneg (show 1 ≤ T + 3 by linarith)
    exact div_nonneg (integral_nonneg (fun _ => abs_nonneg _)) (by positivity)
  · filter_upwards [eventually_ge_atTop H] with T ht
    have ht' : 0 < T := zero_lt_one.trans_le (hH.trans ht)
    have hl := Real.log_nonneg (show 1 ≤ T + 3 by linarith)
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ K * primePeriod p * Real.log (T + 3) * (E T).card := hb hp hH ht hm _
      _ ≤ K * primePeriod p * (1 + Real.log (T + 3)) * (E T).card := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hK.le hL.le)
      _ = _ := by field_simp

theorem successorTop_tendsto {B : ℝ} (hB : 0 < B) (hb : cutoff B = ∅) (H : ℝ) (d : ℕ) :
    Tendsto (successorTop B H d) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (Ncount 0 b)] with N hN
  rw [successorTop, thresholdHeight_eq hB hb]
  refine le_trans ?_ (le_max_right _ _)
  exact (lt_of_not_ge (fun h => by have := (ordinate_le_iff_count _ _).mp h; omega)).le

theorem successorTop_scale {B : ℝ} (hB : 0 < B) (hb : cutoff B = ∅) (H : ℝ) (d : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, let T := successorTop B H d N
      T * (1 + Real.log (T + 3)) ≤ K * (↑(N + 1) : ℝ) := by
  obtain ⟨K, hK, hi⟩ := ExactThetaGapEquicontinuity.eventually_index_height_log
  refine ⟨2 * K, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (Ncount 0 H), eventually_ge_atTop d,
    (tendsto_add_atTop_nat (d + 1)).eventually hi] with N hN hd hbnd
  have ht : H ≤ ordinate (N + d + 1) :=
    (lt_of_not_ge (fun h => by have := (ordinate_le_iff_count _ _).mp h; omega)).le
  simp only [successorTop, thresholdHeight_eq hB hb, max_eq_right ht]
  rw [← Nat.add_assoc] at hbnd
  refine hbnd.trans ?_
  have hnat : (↑(N + d + 1) : ℝ) ≤ 2 * ↑(N + 1) := by
    exact_mod_cast (show N + d + 1 ≤ 2 * (N + 1) by omega)
  exact (mul_le_mul_of_nonneg_left hnat hK.le).trans_eq (by ring)

theorem indexed_delay_normalized {p : ℕ} (hp : p.Prime) {B H : ℝ} (hB : 0 < B) (hb : cutoff B = ∅)
    (hH : 1 ≤ H) (hm : StrictMonoOn smoothCount (Ici H)) {E : (T : ℝ) → Finset (Copies T)}
    (hE : SmallExterior E) (d : ℕ) :
    Tendsto (fun N => let T := successorTop B H d N
      (∫ s, |delay p H T (E T) s|) / (↑(N + 1) : ℝ)) atTop (𝓝 0) := by
  let t := successorTop B H d
  let cost := fun T => ∫ s, |delay p H T (E T) s|
  have hcost (T : ℝ) : 0 ≤ cost T := integral_nonneg (fun _ => abs_nonneg _)
  obtain ⟨K, _, hK⟩ := successorTop_scale hB hb H d
  have hlim := ((wholeLine_delay_normalized hp hH hm hE).comp
    (successorTop_tendsto hB hb H d)).mul_const K
  simp only [zero_mul] at hlim
  apply squeeze_zero' (.of_forall (fun N => div_nonneg (hcost (t N)) (Nat.cast_nonneg _))) _ hlim
  filter_upwards [hK] with N hs
  let q := t N * (1 + Real.log (t N + 3))
  have ht : 1 ≤ t N := hH.trans (le_max_left _ _)
  have hl := Real.log_nonneg (show 1 ≤ t N + 3 by linarith)
  have hq : 0 < q := by unfold q; positivity
  change cost (t N) / (↑(N + 1) : ℝ) ≤ cost (t N) / q * K
  rw [div_mul_eq_mul_div]
  apply (div_le_div_iff₀ (by positivity) hq).mpr
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (hcost (t N))

/-- At the moving width needed here, Ingham already supplies the Selberg
exterior estimate for every positive slope through 4/9, including 1/4.
This asserts the bound at that width only. -/
theorem selberg_smallExterior_of_le {a : ℝ} (ha : 0 < a) (ha' : a ≤ 4 / 9)
    (g : ℝ → ℝ) (hg : Tendsto g atTop atTop) : SmallExterior (selbergExterior a g) := by
  classical
  obtain ⟨C, _, hb⟩ := ingham_movingBand_count_bound
  refine smallExterior_of_exp hg (C := 2 * C) ?_
  filter_upwards [hb, eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    hg.eventually_ge_atTop 0] with T hB ht hl hgT
  let r := selbergWidth a g T
  have hl' := Real.log_pos ht
  have hll := Real.log_nonneg hl
  have hr : 0 ≤ r := div_nonneg (add_nonneg hll hgT) (mul_pos ha hl').le
  have hw : 3 * Real.log (Real.log T) + g T ≤ (4 / 3) * Real.log T * (1 / 2 + r - 1 / 2) := by
    rw [show (4 / 3) * Real.log T * (1 / 2 + r - 1 / 2) =
      (4 / 3) * (Real.log (Real.log T) + g T) / a by
        dsimp [r, selbergWidth]; field_simp; ring]
    apply (le_div_iff₀ ha).mpr
    nlinarith only [mul_le_mul_of_nonneg_left ha' hll, mul_le_mul_of_nonneg_left ha' hgT, hgT]
  have hc := hB (1 / 2 + r) (g T) (le_add_of_nonneg_right hr) hw
  unfold selbergExterior
  rw [horizontal_strip_outside_card ht r]
  calc
    _ ≤ 2 * rightInclusiveCount T (1 / 2 + r) := strictTail_le_twice_inclusive T r hr
    _ ≤ 2 * (C * T * Real.exp (-(g T))) := mul_le_mul_of_nonneg_left hc (by norm_num)
    _ = _ := by ring

/-- Postpone the indicated copies, using their actual marks. The baseline
reading uses the same signed contour at each shared modular endpoint. -/
def delayedReading (p : ℕ) (B H : ℝ) (E : (T : ℝ) → Finset (Copies T)) (T s : ℝ) : ℝ :=
  contourReading p B H T s - delay p H T (E T) s

theorem delayedReading_integrable (p : ℕ) {B H T : ℝ} (hB : 0 < B) (hb : cutoff B = ∅)
    (hBH : B ≤ H) (ht : H ≤ T) (hm : StrictMonoOn smoothCount (Ici H))
    (E : (T : ℝ) → Finset (Copies T)) :
    IntegrableOn (delayedReading p B H E T) (Icc (smoothCount H) (smoothCount T)) :=
  (contourReading_integrable p hB hb hBH ht hm).sub (delay_integrable p H T (E T)).integrableOn

theorem delayedReading_error (p : ℕ) {B H T : ℝ} (hB : 0 < B) (hb : cutoff B = ∅)
    (hBH : B ≤ H) (ht : H ≤ T) (hm : StrictMonoOn smoothCount (Ici H))
    (E : (T : ℝ) → Finset (Copies T)) :
    chartError H T (delayedReading p B H E T) ≤
      chartError H T (contourReading p B H T) + ∫ s, |delay p H T (E T) s| := by
  let S := Icc (smoothCount H) (smoothCount T)
  let F := contourReading p B H T
  let D := delay p H T (E T)
  let C := tailCount (Ncount 0 H) (Ncount 0 T - Ncount 0 H)
  have hi : IntegrableOn (fun s => |F s - C s|) S :=
    ((contourReading_integrable p hB hb hBH ht hm).sub (ClippedCount.count_integrable _ _)).abs
  have hd : Integrable (fun s => |D s|) := (delay_integrable p H T (E T)).abs
  calc
    _ ≤ ∫ s in S, (|F s - C s| + |D s|) := by
      refine integral_mono_of_nonneg (.of_forall (fun _ => abs_nonneg _)) (hi.add hd.integrableOn)
        (.of_forall (fun s => ?_))
      change |F s - D s - C s| ≤ |F s - C s| + |D s|
      rw [sub_right_comm]
      exact abs_sub _ _
    _ = (∫ s in S, |F s - C s|) + ∫ s in S, |D s| := integral_add hi hd.integrableOn
    _ ≤ _ := add_le_add le_rfl (setIntegral_le_integral hd (.of_forall (fun _ => abs_nonneg _)))

theorem delayedReading_normalized_error {p : ℕ} (hp : p.Prime) {B H : ℝ}
    (hB : 0 < B) (hb : cutoff B = ∅) (hBH : B ≤ H) (hH : 1 ≤ H)
    (hm : StrictMonoOn smoothCount (Ici H)) {E : (T : ℝ) → Finset (Copies T)}
    (hE : SmallExterior E) (d : ℕ) :
    Tendsto (fun N => let T := successorTop B H d N
      chartError H T (delayedReading p B H E T) / (↑(N + 1) : ℝ)) atTop (𝓝 0) := by
  have hz := (contourReading_normalized_error p hB hb hBH hm d).add
    (indexed_delay_normalized hp hB hb hH hm hE d)
  simp only [add_zero, ← add_div] at hz
  refine squeeze_zero' ?_ ?_ hz
  · filter_upwards with N
    exact div_nonneg (integral_nonneg (fun _ => abs_nonneg _)) (Nat.cast_nonneg _)
  · filter_upwards with N
    exact div_le_div_of_nonneg_right (delayedReading_error p hB hb hBH (le_max_left _ _) hm E)
      (Nat.cast_nonneg _)

theorem conditionIV_iff_delayed_blocks {p : ℕ} (hp : p.Prime) {B H : ℝ}
    (hB : 0 < B) (hb : cutoff B = ∅) (hBH : B ≤ H) (hH : 1 ≤ H)
    (hm : StrictMonoOn smoothCount (Ici H)) {E : (T : ℝ) → Finset (Copies T)}
    (hE : SmallExterior E) (P : ProbabilityMeasure (ℕ → ℝ)) :
    ConditionIV P ↔ BlockComparison P (chartRanks B H (delayedReading p B H E)) :=
  conditionIV_iff_chartRanks hB hb hm P _
    (fun _ ht => delayedReading_integrable p hB hb hBH ht hm E)
    (delayedReading_normalized_error hp hB hb hBH hH hm hE)

/-- Use Selberg at all heights to localize the signed block comparison.
The sharper widths depend explicitly on the one-log density input. -/
theorem conditionIV_iff_selberg_windows {p : ℕ} (hp : p.Prime) {B H : ℝ}
    (hB : 0 < B) (hb : cutoff B = ∅) (hBH : B ≤ H) (hH : 1 ≤ H)
    (hm : StrictMonoOn smoothCount (Ici H)) {a : ℝ} (ha : 0 < a) (hs : UniformSelbergDensity a)
    (g : ℝ → ℝ) (hg : Tendsto g atTop atTop) (P : ProbabilityMeasure (ℕ → ℝ)) :
    ConditionIV P ↔
      BlockComparison P (chartRanks B H (delayedReading p B H (selbergExterior a g))) :=
  conditionIV_iff_delayed_blocks hp hB hb hBH hH hm (selberg_smallExterior ha hs g hg) P

/-- The classical Selberg moving width is available unconditionally through Ingham. -/
theorem conditionIV_iff_classical_selberg_windows {p : ℕ} (hp : p.Prime) {B H : ℝ}
    (hB : 0 < B) (hb : cutoff B = ∅) (hBH : B ≤ H) (hH : 1 ≤ H)
    (hm : StrictMonoOn smoothCount (Ici H)) (g : ℝ → ℝ) (hg : Tendsto g atTop atTop)
    (P : ProbabilityMeasure (ℕ → ℝ)) :
    ConditionIV P ↔
      BlockComparison P (chartRanks B H (delayedReading p B H (selbergExterior (1 / 4) g))) :=
  conditionIV_iff_delayed_blocks hp hB hb hBH hH hm
    (selberg_smallExterior_of_le (by norm_num) (by norm_num) g hg) P

theorem conditionIV_iff_ingham_windows {p : ℕ} (hp : p.Prime) {B H : ℝ}
    (hB : 0 < B) (hb : cutoff B = ∅) (hBH : B ≤ H) (hH : 1 ≤ H)
    (hm : StrictMonoOn smoothCount (Ici H)) (g : ℝ → ℝ) (hg : Tendsto g atTop atTop)
    (P : ProbabilityMeasure (ℕ → ℝ)) :
    ConditionIV P ↔ BlockComparison P (chartRanks B H (delayedReading p B H (inghamExterior g))) :=
  conditionIV_iff_delayed_blocks hp hB hb hBH hH hm (ingham_smallExterior g hg) P

end RiemannResearch.Analysis.ModularWindowDensity
