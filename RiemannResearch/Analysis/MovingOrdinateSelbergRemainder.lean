import RiemannResearch.Analysis.MovingOrdinatePhysicalMoments
import RiemannResearch.Analysis.SelbergPrimeCubeIncrement

/-! # The unshifted Selberg remainder sufficient for moving arcs

Simonič, Trudgian and Turnage-Butterbaugh, Corollaries 1 and 2,
https://arxiv.org/abs/2010.10675, give the published prime approximation and
its translates on admissible dyadic ranges. The premise uses an enclosing
interval and allows any short cutoff. Beyond the admissible order the
checked Backlund estimate controls the discrepancy directly.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Interval Topology
namespace RiemannResearch.Analysis.MovingOrdinateArc
open ActualZeroDiscrepancy MicroscopicSelbergPrimeTrace RiemannResearch.HighMomentTransfer

/-- The zeta argument divided by pi along the path from 2 to 2+it and then
to 1/2+it. The right vertical line lies in the right half-plane under zeta.
Only the horizontal segment needs continuation away from its initial branch. -/
def contourArgument (t : ℝ) : ℝ :=
  (1 / Real.pi) * ((Complex.log (riemannZeta (2 + t * Complex.I))).im -
    (∫ σ in (1 / 2 : ℝ)..2, logDeriv riemannZeta (σ + t * Complex.I)).im)

/-- Exact equality of the increment of the path argument and the increment
of the actual discrepancy, including both horizontal contour segments. -/
theorem contourArgument_sub {a b : ℝ} (ha : 1 ≤ a) (hab : a < b)
    (hga : Zeta23.RvM.GoodHeight a) (hgb : Zeta23.RvM.GoodHeight b) :
    contourArgument b - contourArgument a = discrepancy b - discrepancy a := by
  rw [discrepancy_sub_eq_zeta_halfContour ha hab hga hgb]
  unfold contourArgument Zeta23.RvM.halfContour
  rw [← intervalIntegral.integral_mul_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => Zeta23.RvM.hasDerivAt_log_riemannZeta_two t)
      (Zeta23.RvM.continuous_logDeriv_riemannZeta_two.intervalIntegrable _ _)]
  simp only [Complex.sub_im, Complex.add_im]
  ring

/-- Above a fixed good height, the two normalizations differ by one constant. -/
theorem eventually_contourArgument_normalization :
    ∃ a c : ℝ, 1 ≤ a ∧ ∀ t : ℝ, a ≤ t → Zeta23.RvM.GoodHeight t →
      discrepancy t = contourArgument t + c := by
  obtain ⟨a, ha, hga⟩ := Zeta23.RvM.exists_goodHeight 1
  refine ⟨a, discrepancy a - contourArgument a, ha.1, ?_⟩
  intro t ht hgt
  rcases ht.eq_or_lt with rfl | ht
  · ring
  · linarith only [contourArgument_sub ha.1 ht hga hgt]

/-- Tsang's moment statement may be supplied for the usual path argument.
All moments of its positive increments on these dyadic intervals agree
exactly with the actual discrepancy moments. -/
theorem dyadicArgumentMomentUpper_of_contour_tsang (h : TsangHighMomentAsymptotic contourArgument) :
    DyadicArgumentMomentUpper := by
  apply dyadicArgumentMomentUpper_of_tsang
  obtain ⟨C, hC, T₀, h₀, h⟩ := h
  refine ⟨C, hC, T₀, h₀, ?_⟩
  intro T hT k hk d hd hd1
  have he : evenMoment (fun t => contourArgument (t + d) - contourArgument t) k T (2 * T) =
      evenMoment (fun t => discrepancy (t + d) - discrepancy t) k T (2 * T) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_goodHeight, ae_goodHeight_shift d] with t hgood hshift
    intro hm
    rw [uIoc_of_le (by linarith : T ≤ 2 * T)] at hm
    rw [contourArgument_sub (by linarith [hm.1]) (by linarith) hgood hshift]
  rw [← he]
  exact h T hT k hk d hd hd1

/-- One unshifted remainder moment on an enclosing interval. The cutoff can
depend on height and order. The constants and threshold are uniform. -/
def UniformSelbergPrimeRemainder : Prop :=
  ∃ η V : ℝ, 0 < η ∧ 0 ≤ V ∧ ∀ᶠ Y : ℝ in atTop, ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ η * Real.log Y →
    ∃ X : ℕ, 1 ≤ X ∧ (X : ℝ) ≤ Y ∧ 52 * (X : ℝ) ^ k ≤ Y ∧
      evenMoment (fun t => discrepancy t - polynomial (primeCutoff (X : ℝ)) t) k Y (2 * Y + 1) ≤
        Y * (V * (k : ℝ)) ^ (2 * k)

/-- The two translates at 0 and 1 in STTB Corollary 1 suffice. At its
published cutoff the Montgomery--Vaughan length condition holds uniformly
in k for Y ≥ 52². -/
theorem uniformSelbergPrimeRemainder_of_two_translates {η V : ℝ} (hη : 0 < η) (hV : 0 ≤ V)
    (hbound : ∀ᶠ Y : ℝ in atTop, ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ η * Real.log Y →
      ∀ z : ℝ, z = 0 ∨ z = 1 →
        let P := polynomial (primeCutoff (Y ^ (3 / (88 * (k : ℝ)))))
        evenMoment (fun t => discrepancy (t + z) - P (t + z)) k Y (2 * Y) ≤
          Y * (V * (k : ℝ)) ^ (2 * k)) :
    UniformSelbergPrimeRemainder := by
  refine ⟨η, 2 * V, hη, by positivity, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop (2704 : ℝ)] with Y hb hY
  intro k hk horder
  let e := 3 / (88 * (k : ℝ))
  let y := Y ^ e
  let X := ⌊y⌋₊
  let P := polynomial (primeCutoff y)
  let f := fun t : ℝ => ‖discrepancy t - P t‖ ^ (2 * k)
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hkp : 0 < (k : ℝ) := zero_lt_one.trans_le hk'
  have hY1 : 1 ≤ Y := by linarith
  have hYp := zero_lt_one.trans_le hY1
  have he0 : 0 ≤ e := by dsimp [e]; positivity
  have he1 : e ≤ 1 := (div_le_iff₀ (show 0 < 88 * (k : ℝ) by positivity)).mpr (by linarith)
  have hy : 1 ≤ y := Real.one_le_rpow hY1 he0
  have hxy : (X : ℝ) ≤ y := Nat.floor_le (zero_le_one.trans hy)
  have hX : 1 ≤ X := Nat.floor_pos.mpr hy
  have hxy' : y ≤ Y := (Real.rpow_le_rpow_of_exponent_le hY1 he1).trans_eq (Real.rpow_one _)
  have he : e * (k : ℝ) = 3 / 88 := by dsimp [e]; field_simp [hkp.ne']
  have hyk : y ^ k ≤ Real.sqrt Y := by
    dsimp [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hYp.le, he, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
  have h52 : 52 ≤ Real.sqrt Y := by
    simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 52)] using
      Real.sqrt_le_sqrt (show (52 : ℝ) ^ 2 ≤ Y by norm_num <;> linarith)
  refine ⟨X, hX, hxy.trans hxy', ?_, ?_⟩
  · have h := (pow_le_pow_left₀ (Nat.cast_nonneg _) hxy k).trans hyk
    nlinarith only [mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 52),
      mul_le_mul_of_nonneg_right h52 (Real.sqrt_nonneg Y), Real.sq_sqrt hYp.le]
  have heq : primeCutoff (X : ℝ) = primeCutoff y := by simp [primeCutoff, X]
  rw [heq]
  have hP : Continuous P := by unfold P polynomial; fun_prop
  have hi (a b : ℝ) : IntervalIntegrable f volume a b := by
    simpa only [f, add_zero] using
      discrepancy_sub_continuous_shift_pow_intervalIntegrable P hP 0 a b (2 * k)
  have h₀ := hb k hk horder 0 (Or.inl rfl)
  have h₁ := hb k hk horder 1 (Or.inr rfl)
  simp only [add_zero] at h₀
  change (∫ t in Y..2 * Y, f t) ≤ _ at h₀
  change (∫ t in Y..2 * Y, f (t + 1)) ≤ _ at h₁
  rw [intervalIntegral.integral_comp_add_right] at h₁
  have htail := intervalIntegral.integral_mono_interval (f := f) (by linarith : Y + 1 ≤ 2 * Y)
    (by linarith : 2 * Y ≤ 2 * Y + 1) le_rfl
    (Eventually.of_forall (fun _ => pow_nonneg (norm_nonneg _) _))
    (hi _ _)
  have h₂ : (2 : ℝ) ≤ 2 ^ (2 * k) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ 2 * k)
  change (∫ t in Y..2 * Y + 1, f t) ≤ Y * (2 * V * (k : ℝ)) ^ (2 * k)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi Y (2 * Y)) (hi (2 * Y) (2 * Y + 1)),
    show 2 * V * (k : ℝ) = 2 * (V * (k : ℝ)) by ring, mul_pow (2 : ℝ) (V * (k : ℝ)) (2 * k)]
  nlinarith only [h₀, h₁, htail, mul_le_mul_of_nonneg_right h₂
    (mul_nonneg hYp.le (pow_nonneg (mul_nonneg hV (Nat.cast_nonneg k)) (2 * k)))]

/-- Applying the two translated prime approximation bounds to the path
argument suffices. A fixed change of normalization has bounded L^(2k)
cost, uniformly in the selected order, and bad heights have measure zero. -/
theorem uniformSelbergPrimeRemainder_of_contour_translates {η V : ℝ} (hη : 0 < η) (hV : 0 ≤ V)
    (hbound : ∀ᶠ Y : ℝ in atTop, ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ η * Real.log Y →
      ∀ z : ℝ, z = 0 ∨ z = 1 →
        let P := polynomial (primeCutoff (Y ^ (3 / (88 * (k : ℝ)))))
        evenMoment (fun t => contourArgument (t + z) - P (t + z)) k Y (2 * Y) ≤
          Y * (V * (k : ℝ)) ^ (2 * k)) : UniformSelbergPrimeRemainder := by
  obtain ⟨a, c, ha, hnorm⟩ := eventually_contourArgument_normalization
  let W := V + |c|
  have hW : 0 ≤ W := add_nonneg hV (abs_nonneg _)
  apply uniformSelbergPrimeRemainder_of_two_translates (V := 2 * W) hη (by positivity)
  filter_upwards [hbound, eventually_ge_atTop a] with Y hbound hY
  intro k hk horder z hz
  let P := polynomial (primeCutoff (Y ^ (3 / (88 * (k : ℝ)))))
  let n := 2 * k
  let g := fun t : ℝ => ‖discrepancy (t + z) - (P (t + z) + c)‖ ^ n
  have hY0 : 0 ≤ Y := by linarith
  have hz0 : 0 ≤ z := by rcases hz with rfl | rfl <;> norm_num
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hP : Continuous P := by unfold P polynomial; fun_prop
  have hi := discrepancy_sub_continuous_shift_pow_intervalIntegrable P hP z Y (2 * Y) n
  have hg : IntervalIntegrable g volume Y (2 * Y) :=
    discrepancy_sub_continuous_shift_pow_intervalIntegrable (fun t => P t + c)
      (hP.add continuous_const) z Y (2 * Y) n
  have he : evenMoment (fun t => contourArgument (t + z) - P (t + z)) k Y (2 * Y) =
      ∫ t in Y..2 * Y, g t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_goodHeight_shift z] with t hgood
    intro hm
    rw [uIoc_of_le (by linarith : Y ≤ 2 * Y)] at hm
    dsimp only [g, n]
    rw [hnorm _ (by linarith [hm.1]) hgood]
    congr 2
    ring
  have hB := hbound k hk horder z hz
  change evenMoment (fun t => contourArgument (t + z) - P (t + z)) k Y (2 * Y) ≤ _ at hB
  rw [he] at hB
  have hpoint (t : ℝ) : ‖discrepancy (t + z) - P (t + z)‖ ^ n ≤
      2 ^ (n - 1) * (g t + |c| ^ n) := by
    have heq : discrepancy (t + z) - P (t + z) =
        (discrepancy (t + z) - (P (t + z) + c)) + c := by ring
    rw [heq]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) n).trans
      (RiemannResearch.ZeroSampling.add_pow_le_two_pow_pred (norm_nonneg _) (norm_nonneg c) n hn)
  have h := intervalIntegral.integral_mono_on (by linarith : Y ≤ 2 * Y) hi
    ((hg.add (intervalIntegrable_const (c := |c| ^ n))).const_mul (2 ^ (n - 1) : ℝ))
    (fun t _ => hpoint t)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hg intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, show 2 * Y - Y = Y by ring] at h
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hvk : V * (k : ℝ) ≤ W * (k : ℝ) :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg c)) (Nat.cast_nonneg _)
  have hck : |c| ≤ W * (k : ℝ) := (le_add_of_nonneg_left hV).trans (le_mul_of_one_le_right hW hk')
  have hpred : (2 : ℝ) ^ (n - 1) * 2 = 2 ^ n := by rw [← pow_succ]; congr 1; omega
  apply h.trans
  calc
    _ ≤ 2 ^ (n - 1) * (2 * (Y * (W * (k : ℝ)) ^ n)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h₁ := hB.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg hV (Nat.cast_nonneg _)) hvk n) hY0)
      have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hck n) hY0
      linarith only [h₁, h₂]
    _ = Y * (2 * W * (k : ℝ)) ^ (2 * k) := by
      rw [← mul_assoc, hpred, show 2 * W * (k : ℝ) = 2 * (W * (k : ℝ)) by ring,
        mul_pow (2 : ℝ) (W * (k : ℝ)) (2 * k)]
      dsimp only [n]
      ring

private theorem variance_log_le {X : ℕ} {Y h : ℝ} (hX : 1 ≤ X) (hXY : (X : ℝ) ≤ Y) (hh : 0 ≤ h) :
    Real.log (1 + (h * (Nat.log 2 X : ℝ)) ^ 2) ≤ 4 * Real.log (2 + h * Real.log Y) := by
  let j : ℝ := Nat.log 2 X
  have hx : 0 < X := by omega
  have hpow : (2 : ℝ) ^ (Nat.log 2 X) ≤ Y :=
    (show (2 : ℝ) ^ (Nat.log 2 X) ≤ (X : ℝ)
      by exact_mod_cast Nat.pow_log_le_self 2 hx.ne').trans hXY
  have hj := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hj
  have hj0 : 0 ≤ j := Nat.cast_nonneg _
  have hj' : j ≤ 2 * Real.log Y := by
    change j * Real.log 2 ≤ Real.log Y at hj
    nlinarith only [hj, mul_nonneg hj0
      (show 0 ≤ Real.log 2 - 1 / 2 by linarith [Real.log_two_gt_d9])]
  have hY : 1 ≤ Y := (show 1 ≤ (X : ℝ) by exact_mod_cast hX).trans hXY
  let z := h * Real.log Y
  have hz : 0 ≤ z := mul_nonneg hh (Real.log_nonneg hY)
  have hs : h * j ≤ 2 * z := by dsimp [z]; linarith only [mul_le_mul_of_nonneg_left hj' hh]
  have h1 := pow_le_pow_left₀ (mul_nonneg hh hj0) hs 2
  have h2 : 1 + (h * j) ^ 2 ≤ (2 + z) ^ 4 := by
    nlinarith only [h1, hz, sq_nonneg z, pow_nonneg hz 3, pow_nonneg hz 4]
  have hl := Real.log_le_log (show 0 < 1 + (h * j) ^ 2 by positivity) h2
  simpa only [Real.log_pow, Nat.cast_ofNat, j, z] using hl

/-- The normalized L^(2k) norm has the sharper bound k+sqrt(k*log(2+d*log Y)).
The unshifted approximation is used only in its admissible range of orders. -/
theorem dyadic_sqrt_moment_of_selberg_remainder (hrem : UniformSelbergPrimeRemainder) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ Y : ℝ in atTop, ∀ k : ℕ, 1 ≤ k → ∀ d : ℝ, 0 < d → d < 1 →
      evenMoment (fun t => discrepancy (t + d) - discrepancy t) k Y (2 * Y) ≤
        Y * (A * ((k : ℝ) + Real.sqrt ((k : ℝ) * Real.log (2 + d * Real.log Y)))) ^ (2 * k) := by
  obtain ⟨η, V, hη, hV, hR⟩ := hrem
  obtain ⟨D, hD, hpoint⟩ := exists_abs_discrepancy_le_log
  let A := max (3 * (16 + V)) (6 * D / η)
  have hA : 0 ≤ A := (show 0 ≤ 3 * (16 + V) by positivity).trans (le_max_left _ _)
  refine ⟨A, hA, ?_⟩
  filter_upwards [hR, eventually_ge_atTop (5 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with Y hR hY hL
  intro k hk d hd hd1
  let l := Real.log (2 + d * Real.log Y)
  have hl : 0 ≤ l := Real.log_nonneg (by linarith only [mul_nonneg hd.le (zero_le_one.trans hL)])
  have hY0 : 0 < Y := by linarith
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  let v := Real.sqrt ((k : ℝ) * l)
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hv2 : v ^ 2 = (k : ℝ) * l := Real.sq_sqrt (mul_nonneg hk0 hl)
  have hkl := add_nonneg hk0 hv
  by_cases hsmall : (k : ℝ) ≤ η * Real.log Y
  · obtain ⟨X, hX, hXY, hshort, hrem⟩ := hR k hk hsmall
    let s := primeCutoff (X : ℝ)
    have hs (p : ℕ) (hp : p ∈ s) : p.Prime ∧ p ≤ X := by
      obtain ⟨hm, hp⟩ := Finset.mem_filter.mp hp
      exact ⟨hp, by simpa using (Finset.mem_Ioc.mp hm).2⟩
    rw [pow_mul] at hrem
    have hy := dyadic_discrepancy_evenMoment_of_remainder s X k hs hk hY0.le hd.le hd1.le
      (sq_nonneg (V * (k : ℝ))) hshort hrem
    have hh := variance_log_le hX hXY hd.le
    have hvar : 64 * (k : ℝ) * Real.log (1 + (d * (Nat.log 2 X : ℝ)) ^ 2) ≤ 256 * (k : ℝ) * l := by
      nlinarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 64 * (k : ℝ) by positivity)]
    have h₁ : 256 * (k : ℝ) * l + (V * (k : ℝ)) ^ 2 ≤ (V * (k : ℝ) + 16 * v) ^ 2 := by
      nlinarith only [hv2, mul_nonneg (mul_nonneg hV hk0) hv]
    have hbase : 3 * (V * (k : ℝ) + 16 * v) ≤ A * ((k : ℝ) + v) := by
      have hmax : 3 * (16 + V) ≤ A := le_max_left _ _
      nlinarith only [mul_le_mul_of_nonneg_right hmax hkl, mul_nonneg hV hv, hk0]
    have hsquare := pow_le_pow_left₀ (by positivity : 0 ≤ 3 * (V * (k : ℝ) + 16 * v)) hbase 2
    have hcompare : 9 * (64 * (k : ℝ) * Real.log (1 + (d * (Nat.log 2 X : ℝ)) ^ 2)
        + (V * (k : ℝ)) ^ 2) ≤
        (A * ((k : ℝ) + v)) ^ 2 := by nlinarith only [hsquare, h₁, hvar]
    have hnn := Real.log_nonneg (by linarith only [sq_nonneg (d * (Nat.log 2 X : ℝ))]
      : 1 ≤ 1 + (d * (Nat.log 2 X : ℝ)) ^ 2)
    rw [pow_mul]
    exact hy.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcompare k) hY0.le)
  · have hbig : η * Real.log Y ≤ (k : ℝ) := (lt_of_not_ge hsmall).le
    have hb (z : ℝ) (hz : 0 ≤ z) (hzY : z ≤ 2 * Y + 1) :
        |discrepancy z| ≤ 3 * D * Real.log Y := by
      have hlog : Real.log (z + 4) ≤ 2 * Real.log Y := by
        have h := Real.log_le_log (show 0 < z + 4 by linarith) (show z + 4 ≤ Y * Y by
          nlinarith only [hzY, hY, mul_nonneg hY0.le (sub_nonneg.mpr hY)])
        simpa only [Real.log_mul hY0.ne' hY0.ne', two_mul] using h
      apply (hpoint z hz).trans
      nlinarith only [mul_le_mul_of_nonneg_left hlog hD.le, mul_le_mul_of_nonneg_left hL hD.le]
    have hB : 6 * D * Real.log Y ≤ A * ((k : ℝ) + v) := by
      have h₁ := mul_le_mul_of_nonneg_left hbig (show 0 ≤ 6 * D / η by positivity)
      have h₂ := mul_le_mul_of_nonneg_right (show 6 * D / η ≤ A from le_max_right _ _) hk0
      have he : (6 * D / η) * (η * Real.log Y) = 6 * D * Real.log Y := by field_simp
      nlinarith only [h₁, h₂, he, mul_nonneg hA hv]
    have hm := intervalIntegral.integral_mono_on (show Y ≤ 2 * Y by linarith)
      (discrepancy_increment_pow_intervalIntegrable d Y (2 * Y) (2 * k))
      (intervalIntegrable_const (c := (A * ((k : ℝ) + v)) ^ (2 * k))) (fun z hz => by
        apply pow_le_pow_left₀ (norm_nonneg _)
        rw [Real.norm_eq_abs]
        apply (abs_sub _ _).trans
        apply le_trans _ hB
        linarith only [hb z (by linarith [hz.1]) (by linarith [hz.2]),
          hb (z + d) (by linarith [hz.1]) (by linarith [hz.2])])
    simpa only [evenMoment, intervalIntegral.integral_const, smul_eq_mul,
      show 2 * Y - Y = Y by ring] using hm

/-- At the moving arc order the square-root bound implies the dyadic upper
bound used by the physical count theorem. -/
theorem dyadicArgumentMomentUpper_of_selberg_remainder (hrem : UniformSelbergPrimeRemainder) :
    DyadicArgumentMomentUpper := by
  obtain ⟨A, hA, hm⟩ := dyadic_sqrt_moment_of_selberg_remainder hrem
  refine ⟨2 * A, by positivity, ?_⟩
  filter_upwards [hm, eventually_ge_atTop (1 : ℝ)] with Y hm hY
  intro k hk d hd hd1
  let l := Real.log (2 + d * Real.log Y)
  have hl : 0 ≤ l := Real.log_nonneg (by linarith only [mul_nonneg hd.le (Real.log_nonneg hY)])
  have hroot : Real.sqrt ((k : ℝ) * l) ≤ (k : ℝ) + l := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨add_nonneg (Nat.cast_nonneg _) hl, by
      nlinarith only [sq_nonneg (k : ℝ), sq_nonneg l, mul_nonneg (Nat.cast_nonneg k) hl]⟩
  apply (hm k hk d hd hd1).trans
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hY)
  apply pow_le_pow_left₀ (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left hroot hA, mul_nonneg hA hl]

/-- The requested empirical physical count moment, specialized directly to
Tsang's dyadic increment theorem for the standard path argument. -/
theorem uniform_physicalCountMoment_of_contour_tsang
    (h : TsangHighMomentAsymptotic contourArgument) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, Real.pi ≤ |u| →
      2 ≤ halfTurnLoad T u → PhysicalCountMoment T u C :=
  uniform_physicalCountMoment_of_dyadic (dyadicArgumentMomentUpper_of_contour_tsang h)

/-- The prime remainder implies the moving-arc rate for the full actual
occurrence measure, uniformly over both orientations and every arc. -/
theorem uniform_arc_discrepancy_of_selberg_remainder (h : UniformSelbergPrimeRemainder) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, Real.pi ≤ |u| →
      2 ≤ halfTurnLoad T u → ∀ a : ℝ, ∀ w ∈ Icc (0 : ℝ) 1,
        |arcFraction T u a w - w| ≤
          (1 + 2 * D * Real.log (2 + halfTurnLoad T u)) / halfTurnLoad T u :=
  uniform_arc_discrepancy_of_dyadic (dyadicArgumentMomentUpper_of_selberg_remainder h)

end RiemannResearch.Analysis.MovingOrdinateArc
