import RiemannResearch.Analysis.HorizontalMultiplicityStopLoss
import RiemannResearch.Analysis.ZeroDPPWindowLattice

/-!
# Quadratic multiplicity tails from centered count fluctuations

The same physical window contains every occurrence at an active ordinate.
The one-sided second moment used in GLSS Part I, Proposition 2, yields
a uniform bound for the quadratic stop-loss of large fibres.
See https://arxiv.org/abs/2503.15449 for the analytic input.
-/
noncomputable section
open Filter Zeta23
open scoped BigOperators Topology Classical
namespace RiemannResearch.Analysis.GLSSHorizontalThirdMoment

open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate
open GLSSPrimeTwoBand


open MeasureTheory Set ActualZeroWindowVariance OrdinateWindowVariance
  MontgomeryPositiveGap ZeroDPPCorrelation

/-- Each active occurrence sees every label at its own ordinate in the
translated count, so a fibre above twice the centering parameter is paid
for by the square fluctuation of that window. -/
theorem strike_tail_le_window_variance {T h q : ℝ} (ht : 0 < T) (hh : 0 ≤ h)
    (hfloor : ∀ i : Copies T, h ≤ i.1.1.im) :
    h * multiplicityStopLoss T (2*q) ≤
      T * actualPhysicalTriangleEnergy T h - (2*q)*((Ncount 0 T : ℝ)*h) + q^2*T := by
  classical
  let y := copyOrdinate T
  let m := fun a : ℝ => (actualOrdinateMultiplicity T a : ℝ)
  let w := fun a : ℝ => max (m a - 2*q) 0
  let P := fun i : Copies T => windowPulse T h (y i)
  let W := actualWindowCount T h
  have maps : ∀ i ∈ (Finset.univ : Finset (Copies T)), y i ∈ actualOrdinateSupport T :=
    fun i hi => Finset.mem_image.mpr ⟨i,hi,rfl⟩
  have hf := Finset.sum_fiberwise_of_maps_to' (s := (Finset.univ : Finset (Copies T)))
    (t := actualOrdinateSupport T) (g := y) maps w
  have hl : multiplicityStopLoss T (2*q) ≤ ∑ i : Copies T, w (y i) := by
    rw [← hf]
    apply Finset.sum_le_sum
    intro a _
    simp only [Finset.sum_const, nsmul_eq_mul]
    change (m a-1)*w a ≤ m a*w a
    exact mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (le_max_right _ _)
  have hP (i : Copies T) : (∫ t : ℝ, P i t) = h := by
    have hy : y i ≤ T := (mem_cutoff.mp i.1.2).2.2
    have hlo : h ≤ y i := hfloor i
    simp only [P, windowPulse, integral_pulse, min_eq_right hy, max_eq_right (sub_nonneg.mpr hlo),
      sub_sub_cancel, max_eq_left hh]
  have hi (i : Copies T) : Integrable (fun t => P i t * w (y i)) :=
    (windowPulse_integrable T h (y i)).mul_const _
  have hmass : (∫ t : ℝ, ∑ i : Copies T, P i t * w (y i)) = h * ∑ i, w (y i) := by
    rw [integral_finsetSum Finset.univ (fun i _ => hi i), Finset.mul_sum]
    simp only [integral_mul_const, hP]
  have hvar : Integrable (fun t => actualCenteredCount T h q t ^ 2) := by
    simp only [actualCenteredCount, centeredCount_sq_expansion]
    exact ((windowCount_sq_integrable _ _ _ _).sub ((windowCount_integrable _ _ _ _).const_mul _)).add
      ((pulse_integrable 0 T).const_mul _)
  have point (t : ℝ) : (∑ i : Copies T, P i t * w (y i)) ≤ actualCenteredCount T h q t ^ 2 := by
    let active := fun i : Copies T => t ∈ Ioc (max 0 (y i - h)) (min T (y i))
    have hm (i : Copies T) (ha : active i) : m (y i) ≤ W t := by
      have hsub : (Finset.univ.filter (fun j : Copies T => y j = y i)) ⊆
          Finset.univ.filter active := by
        intro j hj
        have he := (Finset.mem_filter.mp hj).2
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ j, ?_⟩
        dsimp only [active] at ha ⊢
        rwa [he]
      have hc := Finset.card_le_card hsub
      change (actualOrdinateMultiplicity T (y i) : ℝ) ≤ actualWindowCount T h t
      rw [actualWindowCount_eq_card]
      exact_mod_cast hc
    have hpoint (i : Copies T) : P i t * w (y i) ≤ P i t * max (W t - 2*q) 0 := by
      by_cases ha : active i
      · have hp : P i t = 1 := by
          change t ∈ Ioc (max 0 (y i-h)) (min T (y i)) at ha
          simpa only [P,windowPulse,pulse] using
            (Set.indicator_of_mem ha (fun _ : ℝ => (1:ℝ)))
        rw [hp, one_mul, one_mul]
        exact max_le_max (sub_le_sub_right (hm i ha) _) le_rfl
      · have hp : P i t = 0 := by
          change t ∉ Ioc (max 0 (y i-h)) (min T (y i)) at ha
          simpa only [P,windowPulse,pulse] using
            (Set.indicator_of_notMem ha (fun _ : ℝ => (1:ℝ)))
        simp only [hp, zero_mul, le_rfl]
    calc
      _ ≤ ∑ i : Copies T, P i t * max (W t - 2*q) 0 := Finset.sum_le_sum fun i _ => hpoint i
      _ = W t * max (W t - 2*q) 0 := by rw [← Finset.sum_mul] <;> rfl
      _ ≤ actualCenteredCount T h q t ^ 2 := by
        change _ ≤ (W t - q * pulse 0 T t)^2
        by_cases ht' : t ∈ Ioc (0 : ℝ) T
        · have hp : pulse 0 T t = 1 := by
            simpa only [pulse] using (Set.indicator_of_mem ht' (fun _ : ℝ => (1:ℝ)))
          rw [hp, mul_one]
          by_cases hn : 0 ≤ W t-2*q
          · rw [max_eq_left hn]
            nlinarith only [sq_nonneg q]
          · rw [max_eq_right (le_of_not_ge hn), mul_zero]
            exact sq_nonneg _
        · have hp : pulse 0 T t = 0 := by
            simpa only [pulse] using (Set.indicator_of_notMem ht' (fun _ : ℝ => (1:ℝ)))
          have hz : W t * pulse 0 T t = W t := windowCount_mul_support _ _ _ _ _
          rw [hp, mul_zero] at hz
          rw [← hz, zero_mul]
          exact sq_nonneg _
  have hind := integral_mono (integrable_finsetSum Finset.univ (fun i _ => hi i)) hvar point
  rw [hmass] at hind
  have heq : (∫ t : ℝ, actualCenteredCount T h q t ^2) =
      T * actualPhysicalTriangleEnergy T h - (2*q)*((Ncount 0 T : ℝ)*h) + q^2*T := by
    change (∫ t : ℝ, centeredCount (Finset.univ : Finset (Copies T))
      (fun i => i.1.1.im) T h q t ^ 2) = _
    rw [integral_centeredCount_sq, max_eq_left ht.le]
    change (∫ t : ℝ, actualWindowCount T h t ^ 2) -
      (2*q)*(∫ t : ℝ, actualWindowCount T h t) + q^2*T = _
    rw [integral_actualWindowCount T h hh hfloor, integral_actualWindowCount_sq T h hfloor,
      actualPhysicalTriangleEnergy]
    field_simp [ht.ne'] <;> ring
  exact ((mul_le_mul_of_nonneg_left hl hh).trans hind).trans_eq heq

/-- Only the one-sided second moment is required to make the quadratic
multiplicity tail uniformly small. The strike is twice the selected width. -/
theorem uniformMultiplicityTail_of_shortWindowSecondMoment (hw : ShortWindowSecondMomentUpper) :
    UniformMultiplicityTail := by
  intro ε hε
  obtain ⟨q,hq,hs⟩ := hw (ε/2) (half_pos hε)
  have hqp := zero_lt_one.trans_le hq
  refine ⟨2*q, by linarith, ?_⟩
  let b := (2*q+ε/2)/(2*q+ε)
  have hden : 0 < 2*q+ε := by positivity
  have hb : b < 1 := (div_lt_one hden).mpr (by linarith)
  filter_upwards [hs, eventually_gt_atTop (1 : ℝ), eventually_count_pos,
    tendsto_count_div_mainTerm.eventually_const_lt hb, eventually_supported_width q]
      with T hW ht hn hr hsup
  let L := Real.log T / (2*Real.pi)
  let D := T*L
  let N : ℝ := Ncount 0 T
  let u := q/L
  have hTp := zero_lt_one.trans ht
  have hL : 0 < L := div_pos (Real.log_pos ht) (by positivity)
  have hDp : 0 < D := mul_pos hTp hL
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hu : 0 < u := div_pos hqp hL
  have hd : T*Real.log T/(2*Real.pi) = D := by dsimp [D,L]; ring
  change b < N / (T*Real.log T/(2*Real.pi)) at hr
  rw [hd] at hr
  have hfrac : (2*q+ε/2)*D < (2*q+ε)*N := by
    dsimp [b] at hr
    exact (div_lt_div_iff₀ hden hDp).mp hr |>.trans_eq (mul_comm N _)
  have hscaled := mul_lt_mul_of_pos_left hfrac hu
  have hud : u * D = q*T := by dsimp [u,D]; field_simp [hL.ne']
  have hpre : (2*q+ε/2)*(q*T) < (2*q+ε)*(N*u) := by
    calc _ = u*((2*q+ε/2)*D) := by rw [← hud]; ring
         _ < u*((2*q+ε)*N) := hscaled
         _ = _ := by ring
  obtain ⟨_, hf⟩ := hsup q hqp.le le_rfl
  have he := strike_tail_le_window_variance (T := T) (h := u) (q := q) hTp hu.le hf
  change actualPhysicalTriangleEnergy T u ≤ q^2+(ε/2)*q at hW
  have hwu := mul_le_mul_of_nonneg_left hW hTp.le
  change multiplicityStopLoss T (2*q)/N < ε
  apply (div_lt_iff₀ hN).mpr
  by_contra! hbad
  have hmul := mul_le_mul_of_nonneg_left hbad hu.le
  change u*multiplicityStopLoss T (2*q) ≤
    T*actualPhysicalTriangleEnergy T u-2*q*(N*u)+q^2*T at he
  nlinarith only [he, hwu, hpre, hmul]

theorem glss_counts_iff_bandScore_of_shortWindowSecondMoment
    (hw : ShortWindowSecondMomentUpper) (g : ℝ → ℝ) (hg : ∀ᶠ T in atTop, 0 ≤ g T) :
    GLSSCountAsymptotics ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∃ H : ℕ, 0 < H ∧
        bandScore T (g T) H / (Ncount 0 T : ℝ) < ε := by
  rw [glss_counts_iff_bandScore_and_multiplicity_tail g hg]
  exact and_iff_left (uniformMultiplicityTail_of_shortWindowSecondMoment hw)

end RiemannResearch.Analysis.GLSSHorizontalThirdMoment
