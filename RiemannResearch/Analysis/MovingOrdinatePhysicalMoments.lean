import RiemannResearch.Analysis.MovingOrdinateIncrementMoments
import RiemannResearch.Analysis.DyadicZeroWassersteinLaws
import RiemannResearch.RH.WeilExplicitFormula.RvM.NcountWindow

/-! # Uniform physical count moments from dyadic argument increments

All counts retain analytic multiplicity. The centered empirical count is
compared, for either orientation, to a clipped window in physical height.
The gamma drift, the padded observation endpoints and the empirical intensity
are estimated independently of the dyadic argument-moment input.

Source for the analytic input: K.-M. Tsang, Acta Arith. 46 (1986), Theorem 4,
https://doi.org/10.4064/aa-46-4-369-395. Source for the reduction: the
moving-arc handoff and the project's half-period matching argument. -/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Interval BigOperators Topology
namespace RiemannResearch.Analysis.MovingOrdinateArc
open ActualZeroOrdinate ActualZeroDiscrepancy DyadicZeroWasserstein
open RiemannResearch.HighMomentTransfer

private def sampleCount {ι : Type*} [Fintype ι] (X : ι → ℝ) (s t : ℝ) : ℝ :=
  ∑ i, if t < X i ∧ X i ≤ t + s then 1 else 0

private theorem sample_moment_integrable {ι : Type*} [Fintype ι] (X : ι → ℝ)
    (s c a b : ℝ) (n : ℕ) :
    IntervalIntegrable (fun t => |sampleCount X s t - c| ^ n) volume a b := by
  classical
  have hm : Measurable (sampleCount X s) := by
    unfold sampleCount
    apply Finset.measurable_sum
    intro i _
    exact Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
      (measurableSet_le measurable_const (measurable_id.add_const s)))
      measurable_const measurable_const
  have hb (t : ℝ) : |sampleCount X s t| ≤ (Fintype.card ι : ℝ) := by
    have h0 : 0 ≤ sampleCount X s t :=
      Finset.sum_nonneg (fun i _ => by split_ifs <;> norm_num)
    rw [abs_of_nonneg h0]
    exact (Finset.sum_le_sum (s := Finset.univ) (g := fun _ : ι => (1 : ℝ))
      (fun i _ => show (if t < X i ∧ X i ≤ t + s then (1 : ℝ) else 0) ≤ 1
        by split_ifs <;> norm_num)).trans_eq
      (by simp)
  apply (intervalIntegrable_const (c := ((Fintype.card ι : ℝ) + |c|) ^ n)).mono_fun
    (((hm.sub measurable_const).abs.pow_const n).aestronglyMeasurable)
  filter_upwards [] with t
  change ‖|sampleCount X s t - c| ^ n‖ ≤ ‖((Fintype.card ι : ℝ) + |c|) ^ n‖
  rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _),
    Real.norm_of_nonneg (pow_nonneg (add_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) _)]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ c).trans (add_le_add (hb t) le_rfl)) _

/-- The clipped count equality holds pointwise even at a multiple ordinate. -/
theorem clipped_height_count_eq (T s t : ℝ) :
    (∑ i : Copies T, if t < copyOrdinate T i ∧ copyOrdinate T i ≤ t + s then (1 : ℝ) else 0) =
      (Ncount (max 0 t) (min T (t + s)) : ℝ) := by
  classical
  let b := min T (t + s)
  let a := max 0 t
  have hfilt : (cutoff T).filter (fun ρ => t < ρ.im ∧ ρ.im ≤ t + s) =
      (zerosIn_finite a b).toFinset := by
    ext ρ
    simp only [Finset.mem_filter, mem_cutoff, Set.Finite.mem_toFinset, zerosIn,
      Set.mem_ofPred_eq, a, b, max_lt_iff, le_min_iff]
    tauto
  unfold copyOrdinate
  rw [← realSum_eq_copies T (fun ρ : ℂ => if t < ρ.im ∧ ρ.im ≤ t + s then (1 : ℝ) else 0)]
  change realSum T _ = (Ncount a b : ℝ)
  unfold realSum Ncount
  rw [finsum_mem_eq_finite_toFinset_sum _ (zerosIn_finite a b), Nat.cast_sum, ← hfilt,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro ρ _
  by_cases h : t < ρ.im ∧ ρ.im ≤ t + s <;> simp [h]

theorem physical_count_moment_integrable (T u w a b : ℝ) (n : ℕ) :
    IntervalIntegrable (fun x => |physicalCountError T u w x| ^ n) volume a b :=
  sample_moment_integrable (fun i : Copies T => u * copyOrdinate T i / (2 * Real.pi))
    w ((Ncount 0 T : ℝ) / physicalPeriod T u * w) a b n

private theorem period_geometry {T u : ℝ} (hT : 0 ≤ T) (hu : Real.pi ≤ |u|) :
    let H := 2 * Real.pi / |u|
    0 < H ∧ H ≤ 2 ∧ T ≤ (physicalPeriod T u : ℝ) * H ∧
      (physicalPeriod T u : ℝ) * H ≤ T + 6 * H := by
  let H := 2 * Real.pi / |u|
  have hu0 := Real.pi_pos.trans_le hu
  have hp : 0 < H := div_pos (by positivity) hu0
  have he : |u| * T / (2 * Real.pi) = T / H := by
    dsimp [H]
    field_simp [hu0.ne', Real.pi_ne_zero] <;> ring
  have hm : (physicalPeriod T u : ℝ) = (⌈T / H⌉₊:ℝ) + 5 := by simp [physicalPeriod, he]
  refine ⟨hp, (div_le_iff₀ hu0).mpr (by linarith), ?_, ?_⟩ <;> rw [hm]
  · have h := (div_le_iff₀ hp).mp (Nat.le_ceil (T / H))
    nlinarith
  · have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg hT hp.le)).le hp.le
    have hh : T / H * H = T := div_mul_cancel₀ _ hp.ne'
    linarith only [h, hh]

/-- Changing from turns to height, both orientations are bounded by the
same padded interval. Reversing orientation only changes the endpoint
convention on a finite null set. -/
theorem physical_moment_le_padded_height {T u w : ℝ} (hT : 0 ≤ T)
    (hu : Real.pi ≤ |u|) (hw : w ∈ Icc (0 : ℝ) (3 / 2)) (n : ℕ) :
    let H := 2 * Real.pi / |u|
    let c := (Ncount 0 T : ℝ) / physicalPeriod T u * w
    let a := physicalStart T u
    H * (∫ x in a..a + physicalPeriod T u, |physicalCountError T u w x| ^ n) ≤
      ∫ t in (-12 : ℝ)..T + 12, |(Ncount (max 0 t) (min T (t + w * H)) : ℝ) - c| ^ n := by
  let H := 2 * Real.pi / |u|
  let m := (physicalPeriod T u : ℝ)
  let a := physicalStart T u
  let c := (Ncount 0 T : ℝ) / m * w
  let s := w * H
  let g := fun t : ℝ => |sampleCount (copyOrdinate T) s t - c| ^ n
  obtain ⟨hH, hH2, hmL, hmU⟩ := period_geometry hT hu
  change 0 < H at hH
  change H ≤ 2 at hH2
  change T ≤ m * H at hmL
  change m * H ≤ T + 6 * H at hmU
  have hI := sample_moment_integrable (copyOrdinate T) s c (-12) (T + 12) n
  have nn {μ : Measure ℝ} : ∀ᵐ t ∂μ, 0 ≤ g t :=
    Eventually.of_forall (fun _ => pow_nonneg (abs_nonneg _) _)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hs : 0 ≤ s := mul_nonneg hw.1 hH.le
  have hs3 : s ≤ 3 := (mul_le_mul hw.2 hH2 hH.le (by norm_num)).trans_eq (by norm_num)
  change H * (∫ x in a..a + m, |physicalCountError T u w x| ^ n) ≤ _
  have ge (t : ℝ) : |(Ncount (max 0 t) (min T (t + w * H)) : ℝ) - c| ^ n = g t := by
    dsimp only [g, sampleCount, s]
    rw [clipped_height_count_eq]
  change _ ≤ ∫ t in (-12 : ℝ)..T + 12, |(Ncount (max 0 t) (min T (t + w * H)) : ℝ) - c| ^ n
  simp_rw [ge]
  have hπ : 0 < 2 * Real.pi := by positivity
  rcases le_total 0 u with hu' | hu'
  · have hv : 0 < u := by simpa [abs_of_nonneg hu'] using Real.pi_pos.trans_le hu
    have hx (y : ℝ) : u * y / (2 * Real.pi) = y / H := by
      dsimp [H]; rw [abs_of_nonneg hu']; field_simp [hv.ne', Real.pi_ne_zero]
    have ha : a = -3 := by
      simp [a, physicalStart, min_eq_left (div_nonneg (mul_nonneg hu' hT) hπ.le)]
    have he (x : ℝ) : |physicalCountError T u w x| ^ n = g (H * x) := by
      dsimp only [physicalCountError, g, sampleCount, c, m, s]
      congr 3
      apply Finset.sum_congr rfl
      intro i _
      rw [hx]
      congr 1
      apply propext
      constructor <;> rintro ⟨h₁, h₂⟩
      · exact ⟨by linarith only [(lt_div_iff₀ hH).mp h₁], by linarith only [(div_le_iff₀ hH).mp h₂]⟩
      · exact ⟨(lt_div_iff₀ hH).mpr (by linarith), (div_le_iff₀ hH).mpr (by linarith)⟩
    simp_rw [he]
    rw [← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_left]
    exact intervalIntegral.integral_mono_interval (by rw [ha]; linarith)
      (mul_le_mul_of_nonneg_left (by linarith only [hm] : a ≤ a + m) hH.le)
      (by rw [ha]; nlinarith only [hmU, hH2]) nn hI
  · have hv : 0 < -u := by simpa [abs_of_nonpos hu'] using Real.pi_pos.trans_le hu
    have hx (y : ℝ) : u * y / (2 * Real.pi)= -y / H := by
      dsimp [H]; rw [abs_of_nonpos hu']; field_simp [hv.ne', Real.pi_ne_zero]
    have ha : a = -T / H - 3 := by
      simp [a, physicalStart, hx,
        min_eq_right (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hT) hH.le)]
    have he : ∀ᵐ x : ℝ, |physicalCountError T u w x| ^ n = g (-s - H * x) := by
      have hex : ∀ᵐ x : ℝ, ∀ i : Copies T, x ≠ -copyOrdinate T i / H ∧
          x ≠ -copyOrdinate T i / H - w := ae_all_iff.mpr (fun i =>
        (volume.ae_ne _).and (volume.ae_ne _))
      filter_upwards [hex] with x hex
      dsimp only [physicalCountError, g, sampleCount, c, m, s]
      congr 3
      apply Finset.sum_congr rfl
      intro i _
      rw [hx]
      congr 1
      obtain ⟨hne₁, hne₂⟩ := hex i
      apply propext
      constructor <;> rintro ⟨h₁, h₂⟩
      · have hupp := (div_lt_iff₀ hH).mp (lt_of_le_of_ne h₂ (by intro e; apply hne₂; linarith))
        exact ⟨by linarith, by linarith only [(lt_div_iff₀ hH).mp h₁]⟩
      · have hlow : x ≤ -copyOrdinate T i / H := (le_div_iff₀ hH).mpr (by linarith only [h₂])
        exact ⟨lt_of_le_of_ne hlow hne₁, (div_le_iff₀ hH).mpr (by linarith only [h₁])⟩
    rw [intervalIntegral.integral_congr_ae (he.mono (fun _ hx _ => hx))]
    -- The reflected affine map has Jacobian -H.
    have haH : H * a = -T - 3 * H := by rw [ha]; field_simp [hH.ne']
    rw [intervalIntegral.integral_comp_sub_mul g hH.ne', smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hH.ne', one_mul]
    exact intervalIntegral.integral_mono_interval (by nlinarith only [haH, hmU, hH2, hs3])
      (by nlinarith only [mul_nonneg hH.le hm]) (by linarith only [haH, hH2, hs]) nn hI

/-- The empirical window center and the constant log-height center differ
by a bounded amount, uniformly in the width and frequency. -/
theorem eventually_empirical_center_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, Real.pi ≤ |u| →
      ∀ w ∈ Icc (0 : ℝ) (3 / 2),
        |(Ncount 0 T : ℝ) / physicalPeriod T u * w
            - (w * (2 * Real.pi / |u|)) * (Real.log T / (2 * Real.pi))| ≤ C := by
  obtain ⟨A, hA, hcount⟩ := actual_cumulativeRvM
  let b := (2 * Real.pi)⁻¹
  let K := A + b * |Real.log (2 * Real.pi) + 1|
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hK : 0 ≤ K := add_nonneg hA (mul_nonneg hb (abs_nonneg _))
  refine ⟨3 * (K + 12 * b), by positivity, ?_⟩
  filter_upwards [hcount, eventually_ge_atTop (2 : ℝ)] with T hN hT
  intro u hu w hw
  let H := 2 * Real.pi / |u|
  let m := (physicalPeriod T u : ℝ)
  let I := m * H
  let s := w * H
  obtain ⟨hH, hH2, hTI, hIT⟩ := period_geometry (by linarith : 0 ≤ T) hu
  change 0 < H at hH
  change H ≤ 2 at hH2
  change T ≤ I at hTI
  change I ≤ T + 6 * H at hIT
  have hTp : 0 < T := by linarith
  have hI : 0 < I := hTp.trans_le hTI
  have hm : m ≠ 0 := by intro e; dsimp [I] at hI; rw [e, zero_mul] at hI; exact lt_irrefl _ hI
  have hL := Real.log_nonneg (show 1 ≤ T by linarith)
  have hLT : Real.log T ≤ T := by linarith [Real.log_le_sub_one_of_pos hTp]
  have he : (Ncount 0 T : ℝ) - T * (Real.log T * b) =
      countError T - T * b * (Real.log (2 * Real.pi) + 1) := by
    unfold countError countMain b
    rw [Real.log_div hTp.ne' (by positivity)]
    ring
  have hN' : |(Ncount 0 T : ℝ) - T * (Real.log T * b)| ≤ K * T := by
    rw [he]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg hTp.le, abs_of_nonneg hb]
    dsimp [K]
    linarith only [hN, mul_le_mul_of_nonneg_left hLT hA]
  have hdiff : |(Ncount 0 T : ℝ) - I * (Real.log T * b)| ≤ (K + 12 * b) * I := by
    rw [show (Ncount 0 T : ℝ) - I * (Real.log T * b) =
      ((Ncount 0 T : ℝ) - T * (Real.log T * b)) - (I - T) * (Real.log T * b) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hTI), abs_of_nonneg hL, abs_of_nonneg hb]
    have hpad : I - T ≤ 12 := by linarith
    have hp := mul_le_mul hpad hLT hL (by norm_num : (0 : ℝ) ≤ 12)
    nlinarith only [hN', mul_le_mul_of_nonneg_right hp hb,
      mul_le_mul_of_nonneg_left hTI (add_nonneg hK (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) hb))]
  have hs : 0 ≤ s := mul_nonneg hw.1 hH.le
  have hs3 : s ≤ 3 := (mul_le_mul hw.2 hH2 hH.le (by norm_num)).trans_eq (by norm_num)
  change |(Ncount 0 T : ℝ) / m * w - s * (Real.log T / (2 * Real.pi))| ≤ _
  have heq : (Ncount 0 T : ℝ) / m * w - s * (Real.log T / (2 * Real.pi)) =
      s * (((Ncount 0 T : ℝ) - I * (Real.log T * b)) / I) := by
    dsimp [s, I, b]; field_simp [hm, hH.ne', Real.pi_ne_zero]
  rw [heq, abs_mul, abs_of_nonneg hs, abs_div, abs_of_pos hI]
  exact mul_le_mul hs3 ((div_le_iff₀ hI).mpr hdiff) (by positivity) (by norm_num)

/-- The smooth increment has logarithmic drift across the full interior
range. The gamma Stirling error is uniform down to height one. -/
theorem smooth_window_drift :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ T s t : ℝ, 0 ≤ s → s ≤ 3 → 1 ≤ t → t + s ≤ T →
      |(∫ v in t..t + s, mu v) - s * (Real.log T / (2 * Real.pi))| ≤
        G * (1 + (Real.log T - Real.log t)) := by
  obtain ⟨A, hA⟩ := gammaFacts.stirling
  let b := (2 * Real.pi)⁻¹
  let C := |A| + b * (1 + |Real.log (2 * Real.pi)|)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨3 * C, by positivity, ?_⟩
  intro T s t hs hs3 ht hts
  have htp : 0 < t := zero_lt_one.trans_le ht
  have htT : t ≤ T := by linarith
  let l := Real.log T - Real.log t
  have hl : 0 ≤ l := sub_nonneg.mpr (Real.log_le_log htp htT)
  have hmu (v : ℝ) (hv : v ∈ uIoc t (t + s)) :
      ‖mu v - Real.log T / (2 * Real.pi)‖ ≤ C * (1 + l) := by
    rw [uIoc_of_le (by linarith : t ≤ t + s)] at hv
    have hv1 := ht.trans hv.1.le
    have hv0 := zero_lt_one.trans_le hv1
    have hst := hA v (by simpa [abs_of_pos hv0] using hv1)
    rw [abs_of_pos hv0, Real.log_div hv0.ne' (by positivity)] at hst
    have hh : |mu v - b * (Real.log v - Real.log (2 * Real.pi))| ≤ |A| := by
      simpa only [b, one_div] using hst.trans
        ((div_le_div_of_nonneg_right (le_abs_self A) (sq_nonneg v)).trans
          (div_le_self (abs_nonneg _) (by nlinarith only [hv1, sq_nonneg (v - 1)])))
    have hvL := Real.log_le_log hv0 (hv.2.trans hts)
    have htv := Real.log_le_log htp hv.1.le
    rw [Real.norm_eq_abs]
    rw [show mu v - Real.log T / (2 * Real.pi) =
        (mu v - b * (Real.log v - Real.log (2 * Real.pi))) -
        b * ((Real.log T - Real.log v) + Real.log (2 * Real.pi)) by dsimp [b]; ring]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_nonneg hb]
    have hadd := abs_add_le (Real.log T - Real.log v) (Real.log (2 * Real.pi))
    rw [abs_of_nonneg (sub_nonneg.mpr hvL)] at hadd
    have hsum : |(Real.log T - Real.log v) + Real.log (2 * Real.pi)| ≤
        l + |Real.log (2 * Real.pi)| := by
      dsimp [l]; linarith only [hadd, htv]
    dsimp [C]
    nlinarith only [hh, mul_le_mul_of_nonneg_left hsum hb,
      mul_nonneg (abs_nonneg A) hl,
      mul_nonneg (mul_nonneg hb (abs_nonneg (Real.log (2 * Real.pi)))) hl, hb]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hmu
  rw [intervalIntegral.integral_sub ((RvM.mu_continuous gammaFacts).intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const, add_sub_cancel_left,
    smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hs] at h
  exact h.trans (by
    nlinarith only [mul_le_mul_of_nonneg_right hs3 (mul_nonneg hC (by linarith : 0 ≤ 1 + l))])

/-- A bounded physical window has logarithmically many labels even at the
padded ends. Three unit counts suffice for all tested widths. -/
private theorem clipped_local_bound :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ T : ℝ in atTop, ∀ s t : ℝ, s ≤ 3 → t ≤ T + 12 →
      (Ncount (max 0 t) (min T (t + s)) : ℝ) ≤ A * Real.log T := by
  obtain ⟨C, hC, hcount⟩ := local_zero_count
  refine ⟨6 * C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (20 : ℝ)] with T hT
  intro s t hs ht
  let z := max 0 t
  have hz : 0 ≤ z := le_max_left _ _
  have hzT : z ≤ T + 12 := max_le (by linarith) ht
  have hhi : min T (t + s) ≤ z + 3 :=
    (min_le_right _ _).trans (add_le_add (le_max_right _ _) hs)
  have hmono : (Ncount z (min T (t + s)) : ℝ) ≤ Ncount z (z + 3) := by
    exact_mod_cast Ncount_mono (a := z) (c := z) le_rfl hhi
  have hunit (j : ℝ) (hj : 0 ≤ j) (hj2 : j ≤ 2) :
      (Ncount (z + j) (z + j + 1) : ℝ) ≤ C * (2 * Real.log T) := by
    apply (hcount (z + j)).trans
    rw [abs_of_nonneg (add_nonneg hz hj)]
    apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ C)
    calc
      _ ≤ Real.log (T * T) := Real.log_le_log (by linarith)
        (by nlinarith only [hzT, hj2, hT, mul_nonneg (show 0 ≤ T by linarith) (sub_nonneg.mpr hT)])
      _ = 2 * Real.log T := by rw [Real.log_mul (by linarith) (by linarith)]; ring
  have hd : (Ncount z (z + 3) : ℝ) =
      (Ncount z (z + 1) : ℝ) + (Ncount (z + 1) (z + 2) : ℝ) + (Ncount (z + 2) (z + 3) : ℝ) := by
    exact_mod_cast (Ncount_add (a := z) (b := z + 2) (c := z + 3) (by linarith) (by linarith)).trans
      (by rw [Ncount_add (a := z) (b := z + 1) (c := z + 2) (by linarith) (by linarith)])
  have h0 := hunit 0 le_rfl (by norm_num)
  have h1 := hunit 1 zero_le_one (by norm_num)
  have h2 := hunit 2 (by norm_num) le_rfl
  simp only [add_zero, show z + 1 + 1 = z + 2 by ring, show z + 2 + 1 = z + 3 by ring] at h0 h1 h2
  linarith only [hmono, hd, h0, h1, h2]

/-- Uniform absorption of a logarithmic endpoint bound raised to the selected
moving moment order. -/
theorem eventually_endpoint_power (K : ℝ) (hK : 1 ≤ K) :
    ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 2 ≤ q → q ≤ Real.log T →
      (K * Real.log T) ^ momentOrder q ≤ Real.sqrt T := by
  have ht : Tendsto (fun L : ℝ => (Real.log L) ^ 2 / L) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  filter_upwards [(ht.comp Real.tendsto_log_atTop).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 32)),
    Real.tendsto_log_atTop.eventually_ge_atTop (max 4 K),
    eventually_gt_atTop (1 : ℝ)] with T hsmall hbig hT
  let L := Real.log T
  have hL : 4 ≤ L := (le_max_left _ _).trans hbig
  have hKL : K ≤ L := (le_max_right _ _).trans hbig
  have hp : 0 < L := by linarith
  have hlog : 1 ≤ Real.log L := by
    have h := Real.log_le_log (by norm_num : 0 < (2 : ℝ) ^ 2)
      (by norm_num; linarith : (2 : ℝ) ^ 2 ≤ L)
    rw [Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith [Real.log_two_gt_d9]
  intro q hq hqL
  have hq' := Real.log_nonneg (show 1 ≤ 2 + q by linarith)
  have hlogq : Real.log (2 + q) ≤ 2 * Real.log L := by
    calc
      _ ≤ Real.log (L * L) := Real.log_le_log (by linarith)
        (by nlinarith only [hqL, hL, mul_nonneg hp.le (sub_nonneg.mpr hL)])
      _ = _ := by rw [Real.log_mul hp.ne' hp.ne']; ring
  have hn : (momentOrder q : ℝ) ≤ 8 * Real.log L := by
    unfold momentOrder; push_cast
    linarith only [Nat.ceil_lt_add_one hq', hlogq, hlog]
  have hkp : 0 < K := zero_lt_one.trans_le hK
  have hlk : Real.log (K * L) ≤ 2 * Real.log L := by
    rw [Real.log_mul hkp.ne' hp.ne']
    linarith only [Real.log_le_log hkp hKL]
  have hlk0 : 0 ≤ Real.log (K * L) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hK (by linarith))
  change Real.log L ^ 2 / L < 1 / 32 at hsmall
  have hprod := mul_le_mul hn hlk hlk0 (by linarith : (0 : ℝ) ≤ 8 * Real.log L)
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (zero_lt_one.trans hT)]
  change (K * L) ^ momentOrder q ≤ Real.exp (L * (1 / 2))
  rw [← Real.exp_log (mul_pos hkp hp), ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  nlinarith only [hprod, (div_lt_iff₀ hp).mp hsmall]

/-- Interior drift and argument moment combine at arbitrary integral order.
All three contributions are integrated on their actual intervals. -/
private theorem interior_count_moment {T s c C G b J : ℝ} {r : ℕ}
    (hs : 0 ≤ s) (ht : 1 ≤ T - s) (hr : 1 ≤ r)
    (hC : 0 ≤ C) (hG : 0 ≤ G) (hb : 1 ≤ b) (hrb : (r : ℝ) ≤ 6 * b)
    (hJ : 0 ≤ J) (hj : 6 * (G + C + 1) ≤ J)
    (hc : |c - s * (Real.log T / (2 * Real.pi))| ≤ C)
    (hgamma : ∀ t ∈ Icc 1 (T - s), |(∫ v in t..t + s, mu v) - s * (Real.log T / (2 * Real.pi))| ≤
      G * (1 + (Real.log T - Real.log t)))
    (harg : (∫ t in (0 : ℝ)..T, |discrepancy (t + s) - discrepancy t| ^ r) ≤ T * (J * b) ^ r) :
    (∫ t in (1 : ℝ)..(T - s), |sampleCount (copyOrdinate T) s t - c| ^ r) ≤
      T * (3 * J * b) ^ r := by
  let D := G + C + 1
  let f := fun t : ℝ => |discrepancy (t + s) - discrepancy t| ^ r
  let l := fun t : ℝ => Real.log T - Real.log t
  have hD : 0 ≤ D := by dsimp [D]; linarith
  have hT : 1 ≤ T := by linarith
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hf (a z : ℝ) : IntervalIntegrable f volume a z :=
    discrepancy_increment_pow_intervalIntegrable s a z r
  have hl (z : ℝ) (hz : 1 ≤ z) : IntervalIntegrable (fun t => (l t) ^ r) volume 1 z := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.pow
    apply continuousOn_const.sub
    apply Real.continuousOn_log.mono
    rw [uIcc_of_le hz]
    exact fun t ht => (zero_lt_one.trans_le ht.1).ne'
  have hpoint (t : ℝ) (hm : t ∈ Icc 1 (T - s)) :
      |sampleCount (copyOrdinate T) s t - c| ^ r ≤
        (3 : ℝ) ^ (r - 1) * (f t + D ^ r + D ^ r * (l t) ^ r) := by
    have ht0 := zero_le_one.trans hm.1
    have hlow : t + s ≤ T := by linarith only [hm.2]
    have hlt : 0 ≤ l t := sub_nonneg.mpr (Real.log_le_log (zero_lt_one.trans_le hm.1) (by linarith))
    have he := discrepancy_increment ht0 hs
    have heq : sampleCount (copyOrdinate T) s t - c =
        (discrepancy (t + s) - discrepancy t)
          + ((∫ v in t..t + s, mu v) - s * (Real.log T / (2 * Real.pi))) -
        (c - s * (Real.log T / (2 * Real.pi))) := by
      unfold sampleCount
      rw [clipped_height_count_eq, max_eq_right ht0, min_eq_right hlow]
      linarith only [he]
    have hab : |sampleCount (copyOrdinate T) s t - c| ≤
        |discrepancy (t + s) - discrepancy t| + D + D * l t := by
      rw [heq]
      apply (abs_sub _ _).trans
      have h' := add_le_add (abs_add_le (discrepancy (t + s) - discrepancy t)
        ((∫ v in t..t + s, mu v) - s * (Real.log T / (2 * Real.pi)))) hc
      have h'' := hgamma t hm
      change _ ≤ G * (1 + l t) at h''
      dsimp [D]
      nlinarith only [h', h'', hlt, mul_nonneg hC hlt]
    apply (pow_le_pow_left₀ (abs_nonneg _) hab r).trans
    simpa only [f, mul_pow] using three_add_pow_le (abs_nonneg _) hD (mul_nonneg hD hlt) r hr
  have gi := sample_moment_integrable (copyOrdinate T) s c 1 (T - s) r
  have hmajor := (((hf 1 (T - s)).add (intervalIntegrable_const (c := D ^ r))).add
    ((hl (T - s) ht).const_mul (D ^ r))).const_mul (3 ^ (r - 1) : ℝ)
  have hI := intervalIntegral.integral_mono_on ht gi hmajor hpoint
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    ((hf _ _).add intervalIntegrable_const) ((hl _ ht).const_mul _),
    intervalIntegral.integral_add (hf _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hI
  have ha := (intervalIntegral.integral_mono_interval (f := f) zero_le_one ht
    (sub_le_self _ hs) (Eventually.of_forall fun _ => pow_nonneg (abs_nonneg _) _)
    (hf 0 T)).trans harg
  have hh := intervalIntegral.integral_mono_interval (f := fun t => (l t) ^ r) le_rfl ht
    (sub_le_self _ hs) (ae_restrict_of_forall_mem measurableSet_Ioc (fun t hm =>
      pow_nonneg (sub_nonneg.mpr (Real.log_le_log (zero_lt_one.trans hm.1) hm.2)) r)) (hl T hT)
  have hlog := hh.trans (log_drift_moment_le_factorial hT r)
  have hDb : D ≤ J * b := by
    have hJb := le_mul_of_one_le_right hJ hb
    change 6 * D ≤ J at hj
    linarith only [hJb, hj, hD]
  have hDr : D * (r : ℝ) ≤ J * b := by
    change 6 * D ≤ J at hj
    nlinarith only [mul_le_mul_of_nonneg_left hrb hD,
      mul_le_mul_of_nonneg_right hj (zero_le_one.trans hb)]
  have hconst := mul_le_mul (show T - s - 1 ≤ T by linarith) (pow_le_pow_left₀ hD hDb r)
    (pow_nonneg hD r) hT0
  have hfac : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast r.factorial_le_pow
  have hlog' : D ^ r * (∫ t in (1 : ℝ)..T - s, (l t) ^ r) ≤ T * (J * b) ^ r := by
    have hlg := hlog.trans (mul_le_mul_of_nonneg_left hfac hT0)
    calc
      _ ≤ D ^ r * (T * (r : ℝ) ^ r) := mul_le_mul_of_nonneg_left hlg (pow_nonneg hD r)
      _ = T * (D * (r : ℝ)) ^ r := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hDr r) hT0
  have he : (3 : ℝ) ^ (r - 1) * 3 = 3 ^ r := by rw [← pow_succ]; congr 1; omega
  apply hI.trans
  calc
    _ ≤ 3 ^ (r - 1) * (3 * (T * (J * b) ^ r)) :=
        mul_le_mul_of_nonneg_left (by linarith only [ha, hconst, hlog']) (by positivity)
    _ = T * (3 * J * b) ^ r := by
      rw [← mul_assoc, he, show 3 * J * b = 3 * (J * b) by ring, mul_pow (3 : ℝ) (J * b) r]
      ring

/-- Tsang's dyadic upper estimate for the actual gamma-centered discrepancy
implies the handoff's precise uniform physical count moment. -/
theorem uniform_physicalCountMoment_of_dyadic (hdya : DyadicArgumentMomentUpper) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, Real.pi ≤ |u| →
      2 ≤ halfTurnLoad T u → PhysicalCountMoment T u C := by
  obtain ⟨C, hC, hcenter⟩ := eventually_empirical_center_error
  obtain ⟨G, hG, hgamma⟩ := smooth_window_drift
  obtain ⟨A, hA, hclip⟩ := clipped_local_bound
  obtain ⟨P, hP, harg⟩ := prefix_increment_at_arc_order hdya
  let J := max P (6 * (G + C + 1))
  let K := A + 3 + C
  have hK : 1 ≤ K := by dsimp [K]; linarith
  have hJ1 : 1 ≤ J := hP.trans (le_max_left _ _)
  have hJ := zero_le_one.trans hJ1
  refine ⟨6 * J, by positivity, ?_⟩
  filter_upwards [hcenter, hclip, harg, eventually_endpoint_power K hK,
    eventually_ge_atTop (784 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with T hc ha hp he hT hL
  intro u hu hq w hw
  let q := halfTurnLoad T u
  let b := Real.log (2 + q)
  let r := momentOrder q
  let H := 2 * Real.pi / |u|
  let m := (physicalPeriod T u : ℝ)
  let s := w * H
  let c := (Ncount 0 T : ℝ) / m * w
  let f := fun t : ℝ => |sampleCount (copyOrdinate T) s t - c| ^ r
  have hT0 : 0 ≤ T := by linarith
  obtain ⟨hH, hH2, hTm, _⟩ := period_geometry hT0 hu
  change 0 < H at hH
  change H ≤ 2 at hH2
  change T ≤ m * H at hTm
  have hs : 0 ≤ s := mul_nonneg hw.1 hH.le
  have hs3 : s ≤ 3 := (mul_le_mul hw.2 hH2 hH.le (by norm_num)).trans_eq (by norm_num)
  have hbulk : 1 ≤ T - s := by linarith
  have ho := arc_order_control hq
  have hb : 1 ≤ b := ho.1
  have hr : 1 ≤ r := by dsimp [r, momentOrder]; omega
  have hqL : q ≤ Real.log T := mul_le_of_le_one_left (zero_le_one.trans hL)
    ((div_le_one (Real.pi_pos.trans_le hu)).mpr hu)
  have hcent := hc u hu w hw
  change |c - s * (Real.log T / (2 * Real.pi))| ≤ C at hcent
  have hi (a z : ℝ) : IntervalIntegrable f volume a z :=
    sample_moment_integrable (copyOrdinate T) s c a z r
  have hcabs : |c| ≤ (3 + C) * Real.log T := by
    have heq : c = (c - s * (Real.log T / (2 * Real.pi)))
        + s * (Real.log T / (2 * Real.pi)) := by ring
    have hh := abs_add_le (c - s * (Real.log T / (2 * Real.pi))) (s * (Real.log T / (2 * Real.pi)))
    rw [← heq, abs_of_nonneg (mul_nonneg hs (div_nonneg (zero_le_one.trans hL) (by positivity)))]
      at hh
    have hbnd := div_le_self (zero_le_one.trans hL)
      (show 1 ≤ 2 * Real.pi by linarith [Real.pi_gt_three])
    have hmul := mul_le_mul hs3 hbnd (div_nonneg (zero_le_one.trans hL) (by positivity))
      (by norm_num)
    nlinarith only [hh, hcent, hmul, mul_le_mul_of_nonneg_left hL hC]
  have pt (t : ℝ) (ht : t ≤ T + 12) : f t ≤ Real.sqrt T := by
    apply le_trans _ (he q hq hqL)
    apply pow_le_pow_left₀ (abs_nonneg _)
    unfold sampleCount
    rw [clipped_height_count_eq]
    have hh := abs_sub (Ncount (max 0 t) (min T (t + s)) : ℝ) c
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Ncount (max 0 t) (min T (t + s))))] at hh
    dsimp [K]
    linarith only [hh, ha s t hs3 ht, hcabs]
  have ends (x y : ℝ) (hxy : x ≤ y) (hy : y ≤ T + 12) :
      (∫ t in x..y, f t) ≤ (y - x) * Real.sqrt T := by
    have hh := intervalIntegral.integral_mono_on hxy (hi x y)
      (intervalIntegrable_const (c := Real.sqrt T)) (fun t hm => pt t (hm.2.trans hy))
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using hh
  have harg' := hp u hu hq w hw
  have hbudget : (∫ t in (0 : ℝ)..T, |discrepancy (t + s) - discrepancy t| ^ r) ≤ T * (J * b) ^ r :=
    harg'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (mul_nonneg (zero_le_one.trans hP) (zero_le_one.trans hb))
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hb)) r) hT0)
  have hiB := interior_count_moment hs hbulk hr hC hG hb ho.2.2 hJ
    (le_max_right _ _) hcent (fun t hm => hgamma T s t hs hs3 hm.1 (by linarith only [hm.2]))
    hbudget
  change (∫ t in (1 : ℝ)..T - s, f t) ≤ T * (3 * J * b) ^ r at hiB
  have hleft := ends (-12) 1 (by norm_num) (by linarith)
  have hright := ends (T - s) (T + 12) (by linarith) le_rfl
  have hlarge : 28 ≤ Real.sqrt T := by
    simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 28)] using
      Real.sqrt_le_sqrt (show (28 : ℝ) ^ 2 ≤ T by norm_num; linarith)
  have hrem : (1 - (-12) : ℝ) * Real.sqrt T + ((T + 12) - (T - s)) * Real.sqrt T ≤ T := by
    nlinarith only [mul_le_mul_of_nonneg_right hs3 (Real.sqrt_nonneg T),
      mul_le_mul_of_nonneg_right hlarge (Real.sqrt_nonneg T), Real.sq_sqrt hT0]
  have hP' : 1 ≤ (3 * J * b) ^ r := one_le_pow₀ (one_le_mul_of_one_le_of_one_le
    (show 1 ≤ 3 * J by linarith) hb)
  have h2 : (2 : ℝ) ≤ 2 ^ r := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr
  have hpad : (∫ t in (-12 : ℝ)..T + 12, f t) ≤ T * (6 * J * b) ^ r := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-12) (T - s)) (hi (T - s) (T + 12)),
      ← intervalIntegral.integral_add_adjacent_intervals (hi (-12) 1) (hi 1 (T - s))]
    have hnext : T + T * (3 * J * b) ^ r ≤ T * (6 * J * b) ^ r := by
      rw [show 6 * J * b = 2 * (3 * J * b) by ring, mul_pow (2 : ℝ) (3 * J * b) r]
      nlinarith only [mul_le_mul_of_nonneg_left hP' hT0,
        mul_le_mul_of_nonneg_right h2
          (mul_nonneg hT0 (pow_nonneg (by positivity : 0 ≤ 3 * J * b) r))]
    exact (by linarith only [hleft, hright, hrem, hiB] : _ ≤ T + T * (3 * J * b) ^ r).trans hnext
  refine ⟨physical_count_moment_integrable _ _ _ _ _ _, ?_⟩
  have hturn := physical_moment_le_padded_height hT0 hu hw r
  have hE (t : ℝ) : |(Ncount (max 0 t) (min T (t + s)) : ℝ) - c| ^ r = f t := by
    dsimp [f, sampleCount]; rw [clipped_height_count_eq]
  change H * (∫ x in physicalStart T u..physicalStart T u + m, |physicalCountError T u w x| ^ r) ≤
    ∫ t in (-12 : ℝ)..T + 12, |(Ncount (max 0 t) (min T (t + s)) : ℝ) - c| ^ r at hturn
  simp_rw [hE] at hturn
  apply le_of_mul_le_mul_left _ hH
  exact ((hturn.trans hpad).trans (mul_le_mul_of_nonneg_right hTm
    (pow_nonneg (by positivity : 0 ≤ 6 * J * b) r))).trans_eq (by ring)

/-- The uniform arc result for all starts and both signs follows directly
from the dyadic upper bound on the actual discrepancy increments. -/
theorem uniform_arc_discrepancy_of_dyadic (h : DyadicArgumentMomentUpper) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, Real.pi ≤ |u| →
      2 ≤ halfTurnLoad T u → ∀ a : ℝ, ∀ w ∈ Icc (0 : ℝ) 1,
        |arcFraction T u a w - w| ≤
          (1 + 2 * D * Real.log (2 + halfTurnLoad T u)) / halfTurnLoad T u := by
  obtain ⟨C, hC, hphysical⟩ := uniform_physicalCountMoment_of_dyadic h
  obtain ⟨D, hD, harc⟩ := actual_arc_bound_of_physicalCountMoment hC
  refine ⟨D, hD, ?_⟩
  filter_upwards [hphysical, harc] with T hP hA u hu hq
  exact hA u hu hq (hP u hu hq)

/-- A uniform Fujii bound for the bare argument increments implies the
centered second moment of the clipped multiplicity count, including both ends
of the interval of starting heights. -/
theorem clipped_count_variance_of_argument
    (hF : ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ T : ℝ in atTop, ∀ s ∈ Icc (0 : ℝ) 1,
      (∫ t in (0 : ℝ)..T, |discrepancy (t+s) - discrepancy t|^2) ≤
        T*A^2*Real.log (2+s*Real.log T)) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ T : ℝ in atTop, ∀ s ∈ Icc (0 : ℝ) 1,
      (∫ t in (0 : ℝ)..T, ((Ncount (max 0 t) (min T (t+s)) : ℝ) -
        s*Real.log T/(2*Real.pi))^2) ≤ T*A^2*Real.log (2+s*Real.log T) := by
  obtain ⟨A,hA,harg⟩ := hF
  obtain ⟨G,hG,hgamma⟩ := smooth_window_drift
  obtain ⟨E,hE,hclip⟩ := clipped_local_bound
  let J := max A (6*(G+0+1))
  let K := E+1
  have hK : 1 ≤ K := by dsimp [K]; linarith
  have hJ : 1 ≤ J := hA.trans (le_max_left _ _)
  have hJp : 0 < J := zero_lt_one.trans_le hJ
  refine ⟨6*J, by positivity, ?_⟩
  filter_upwards [harg, hclip, eventually_endpoint_power K hK,
    eventually_ge_atTop (9 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 2]
    with T harg hclip hend hT hL
  intro s hs
  let l := Real.log (2+s*Real.log T)
  let b := Real.sqrt (2*l)
  let c := s*(Real.log T/(2*Real.pi))
  let f := fun t : ℝ => |sampleCount (copyOrdinate T) s t-c|^2
  have hT0 : 0 ≤ T := by linarith
  have hL0 : 0 ≤ Real.log T := by linarith
  have hl : 1/2 ≤ l := (by linarith [Real.log_two_gt_d9] : (1 : ℝ)/2 ≤ Real.log 2).trans
    (Real.log_le_log (by norm_num) (by linarith [mul_nonneg hs.1 hL0]))
  have hbs : b^2 = 2*l := Real.sq_sqrt (by linarith)
  have hb : 1 ≤ b := by nlinarith [Real.sqrt_nonneg (2*l)]
  have hbud : (∫ t in (0 : ℝ)..T, |discrepancy (t+s)-discrepancy t|^2) ≤ T*(J*b)^2 := by
    apply (harg s hs).trans
    rw [mul_pow, hbs]
    have hAj := pow_le_pow_left₀ (by linarith : 0 ≤ A) (le_max_left A (6*(G+0+1))) 2
    change T*A^2*l ≤ _
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAj hT0)
      (by linarith : 0 ≤ l), mul_nonneg (mul_nonneg hT0 (sq_nonneg J)) (by linarith : 0 ≤ l)]
  have hint := interior_count_moment (c := c) hs.1 (by linarith [hs.2] : 1 ≤ T-s)
    (by norm_num : 1 ≤ (2 : ℕ)) (le_refl (0 : ℝ)) hG hb (by norm_num; linarith : ((2 : ℕ) : ℝ) ≤ 6*b)
    hJp.le (le_max_right _ _) (by simp [c])
    (fun t hm => hgamma T s t hs.1 (by linarith [hs.2]) hm.1 (by linarith [hm.2])) hbud
  change (∫ t in (1 : ℝ)..T-s, f t) ≤ T*(3*J*b)^2 at hint
  have hi (x y : ℝ) : IntervalIntegrable f volume x y :=
    sample_moment_integrable (copyOrdinate T) s c x y 2
  have hcp : 0 ≤ c := mul_nonneg hs.1 (div_nonneg hL0 (by positivity))
  have hc : c ≤ Real.log T := (mul_le_of_le_one_left (div_nonneg hL0 (by positivity)) hs.2).trans
    (div_le_self hL0 (by linarith [Real.pi_gt_three]))
  have hkL : 1 ≤ K*Real.log T := one_le_mul_of_one_le_of_one_le hK (by linarith)
  have hpow : (K*Real.log T)^2 ≤ Real.sqrt T :=
    (pow_le_pow_right₀ hkL (show 2 ≤ momentOrder 2 by unfold momentOrder; omega)).trans
      (hend 2 le_rfl hL)
  have hpt (t : ℝ) (ht : t ≤ T) : f t ≤ Real.sqrt T := by
    change |sampleCount (copyOrdinate T) s t-c|^2 ≤ _
    apply le_trans _ hpow
    apply pow_le_pow_left₀ (abs_nonneg _)
    unfold sampleCount
    rw [clipped_height_count_eq]
    have hh := abs_sub (Ncount (max 0 t) (min T (t+s)) : ℝ) c
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Ncount (max 0 t) (min T (t+s)))),
      abs_of_nonneg hcp] at hh
    dsimp [K]
    nlinarith only [hh,hc,hclip s t (by linarith [hs.2]) (by linarith)]
  have ends (x y : ℝ) (hxy : x ≤ y) (hy : y ≤ T) :
      (∫ t in x..y, f t) ≤ (y-x)*Real.sqrt T := by
    have H := intervalIntegral.integral_mono_on hxy (hi x y)
      (intervalIntegrable_const (c := Real.sqrt T)) (fun t hm => hpt t (hm.2.trans hy))
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using H
  have hleft := ends 0 1 zero_le_one (by linarith)
  have hright := ends (T-s) T (by linarith [hs.1]) le_rfl
  have hsqrt : 2*Real.sqrt T ≤ T := by
    have h2 : 2 ≤ Real.sqrt T := by nlinarith [Real.sq_sqrt hT0, Real.sqrt_nonneg T]
    nlinarith only [mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg T), Real.sq_sqrt hT0]
  have he (t : ℝ) : ((Ncount (max 0 t) (min T (t+s)) : ℝ)-s*Real.log T/(2*Real.pi))^2 = f t := by
    dsimp [f,sampleCount,c]
    rw [clipped_height_count_eq,sq_abs]
    ring
  simp_rw [he]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (T-s)) (hi (T-s) T),
      ← intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 (T-s))]
  change _ ≤ T*(6*J)^2*l
  have hmain : T*(3*J*b)^2 = 18*(T*J^2*l) := by rw [mul_pow, hbs]; ring
  have hJ2 : 1 ≤ J^2 := one_le_pow₀ hJ
  have hscale : T ≤ 2*(T*J^2*l) := by
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ2 hT0)
      (by linarith : 0 ≤ l), mul_le_mul_of_nonneg_left hl hT0]
  nlinarith only [hleft,hright,hint,hsqrt,hmain,hscale,
    mul_le_mul_of_nonneg_right hs.2 (Real.sqrt_nonneg T),hT0]

end RiemannResearch.Analysis.MovingOrdinateArc
