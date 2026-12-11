import RiemannResearch.Analysis.FMZRealLandauBand
import RiemannResearch.Analysis.PrimePowerLandauContour
import RiemannResearch.Analysis.MontgomeryHorizontalBessel

/-!
# A nearest-prime-power Landau contour on compact logarithmic intervals

The selector minimizes ordinary distance from `exp u`. At a tie either
nearest prime power works, since every *other* prime power is at distance
at least one half. This yields a uniform logarithmic gap on compact bands.
-/
noncomputable section
open scoped Topology BigOperators ArithmeticFunction
namespace RiemannResearch.Analysis.GeneralFrequencyFMZ
open ActualZeroOrdinate ZeroOrdinate

private theorem two_index : PrimePowerIndex 2 := ⟨2,1,by decide,by decide,by norm_num⟩

/-- An arithmetic nearest prime power exists for every positive real base. -/
theorem exists_nearest_primePower {x : ℝ} (hx : 0 < x) :
    ∃ n : ℕ, PrimePowerIndex n ∧ ∀ m : ℕ, PrimePowerIndex m → |x - n| ≤ |x - m| := by
  classical
  let B := ⌈2*x+4⌉₊
  have hB : 2*x+4 ≤ (B : ℝ) := Nat.le_ceil _
  let s := (Finset.range (B+1)).filter PrimePowerIndex
  have htwo : 2 ∈ s := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ?_, two_index⟩
    have h : 2 ≤ B := by exact_mod_cast (show (2:ℝ) ≤ B by linarith)
    omega
  obtain ⟨n,hn,hmin⟩ := s.exists_min_image (fun m : ℕ => |x - (m : ℝ)|) ⟨2,htwo⟩
  refine ⟨n,(Finset.mem_filter.mp hn).2,?_⟩
  intro m hm
  by_cases h : m ≤ B
  · exact hmin m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hm⟩)
  have hBm : (B : ℝ) < m := by exact_mod_cast (lt_of_not_ge h)
  have h2 := hmin 2 htwo
  norm_num only [Nat.cast_ofNat] at h2
  apply h2.trans
  rw [abs_of_nonpos (by linarith : x - (m : ℝ) ≤ 0)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A single choice of selector at all frequencies, including tie points. -/
def nearestPrimePower (u : ℝ) : ℕ :=
  Classical.choose (exists_nearest_primePower (Real.exp_pos u))

theorem nearestPrimePower_spec (u : ℝ) : PrimePowerIndex (nearestPrimePower u) ∧
    ∀ m : ℕ, PrimePowerIndex m →
      |Real.exp u - nearestPrimePower u| ≤ |Real.exp u - m| :=
  Classical.choose_spec (exists_nearest_primePower (Real.exp_pos u))

theorem nearestPrimePower_pos (u : ℝ) : 0 < (nearestPrimePower u : ℝ) := by
  obtain ⟨p,k,hp,_,he⟩ := (nearestPrimePower_spec u).1
  rw [he]
  exact_mod_cast pow_pos hp.pos k

theorem nearestPrimePower_le {u : ℝ} (hu : 0 ≤ u) :
    (nearestPrimePower u : ℝ) ≤ 4 * Real.exp u := by
  have h := (nearestPrimePower_spec u).2 2 two_index
  norm_num only [Nat.cast_ofNat] at h
  have h' := neg_abs_le (Real.exp u - (nearestPrimePower u:ℝ))
  have hx := Real.one_le_exp_iff.mpr hu
  have hb : |Real.exp u - 2| ≤ Real.exp u + 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

private theorem half_le_other_distance {x : ℝ} {q m : ℕ} (hm : m ≠ q)
    (hmin : |x - (q : ℝ)| ≤ |x - m|) : 1/2 ≤ |x - (m : ℝ)| := by
  have hone : 1 ≤ |(q : ℝ) - m| := by
    rcases lt_or_gt_of_ne hm with h | h
    · have h' : (m : ℝ) + 1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt h
      rw [abs_of_nonneg (by linarith : 0 ≤ (q : ℝ) - m)]
      linarith
    · have h' : (q : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt h
      rw [abs_of_nonpos (by linarith : (q : ℝ) - m ≤ 0)]
      linarith
  have ht := abs_sub_le (q : ℝ) x (m : ℝ)
  rw [abs_sub_comm (q : ℝ) x] at ht
  linarith

theorem sub_le_mul_log_sub {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    t-s ≤ (Real.log t - Real.log s)*t := by
  have ht := hs.trans_le hst
  have h := Real.log_le_sub_one_of_pos (div_pos hs ht)
  rw [Real.log_div hs.ne' ht.ne'] at h
  have h' := (le_div_iff₀ ht).mp (show Real.log s - Real.log t + 1 ≤ s/t by linarith)
  linarith

private theorem log_gap_of_half_distance {x y E : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hE : x ≤ E) (hhalf : 1 / 2 ≤ |x - y|) :
    1 / (2*(E+1)) ≤ |Real.log x - Real.log y| := by
  have hden : 0 < 2*(E+1) := by linarith
  apply (div_le_iff₀ hden).mpr
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (by linarith : 0 ≤ x-y)] at hhalf
    have hlog := Real.log_le_log hy h
    rw [abs_of_nonneg (sub_nonneg.mpr hlog)]
    have h' := sub_le_mul_log_sub hy h
    have hb := mul_le_mul_of_nonneg_left (by linarith : x ≤ E+1) (sub_nonneg.mpr hlog)
    linarith
  · rw [abs_of_nonpos (by linarith : x-y ≤ 0)] at hhalf
    have ht : x+1/2 ≤ y := by linarith
    have htpos : 0 < x+1/2 := by linarith
    have hmid := Real.log_le_log htpos ht
    have hlog := Real.log_le_log hx h
    rw [abs_of_nonpos (sub_nonpos.mpr hlog)]
    have h' := sub_le_mul_log_sub hx (by linarith : x ≤ x+1/2)
    have hb := mul_le_mul (show Real.log (x+1/2)-Real.log x ≤ Real.log y-Real.log x by linarith)
      (by linarith : x+1/2 ≤ E+1) htpos.le (sub_nonneg.mpr hlog)
    linarith

/-- All other nonzero Mangoldt coefficients are uniformly separated in log coordinates
when the upper cutoff on log frequency is fixed. -/
theorem nearestPrimePower_log_gap {u b : ℝ} (hub : u ≤ b) {m : ℕ}
    (hm : m ≠ nearestPrimePower u) (hΛ : mangoldtSquareCoeff m ≠ 0) :
    1 / (2*(Real.exp b+1)) ≤ |u - Real.log m| := by
  have hne : (Λ m : ℝ) ≠ 0 := by
    intro h
    exact hΛ (by simp [mangoldtSquareCoeff, h])
  obtain ⟨p,k,hp,hk,he⟩ := (isPrimePow_nat_iff _).mp
    (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne)
  have hprime : PrimePowerIndex m := ⟨p,k,hp,hk,he.symm⟩
  have hpos : (0 : ℝ) < m := by rw [← he]; exact_mod_cast pow_pos hp.pos k
  have h := half_le_other_distance hm ((nearestPrimePower_spec u).2 m hprime)
  simpa only [Real.log_exp] using log_gap_of_half_distance (Real.exp_pos u) hpos
    (Real.exp_le_exp.mpr hub) h

/-- The actual, centered contour has a uniform log-squared remainder, with one
arithmetic nearest-prime-power rule on the entire compact interval. -/
theorem compact_nearest_primePower_contour {a b : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ T u : ℝ, 9 ≤ T → a ≤ u → u ≤ b →
      ‖landauSum T u + primePowerLandauKernel (nearestPrimePower u) 0 T u‖ ≤
        C * (Real.log (T+3))^2 := by
  obtain ⟨C,hC,h⟩ := exists_uniform_isolated_landau_bound (b:=b) ha
    (by positivity : 0 < 1 / (2*(Real.exp b+1)))
  exact ⟨C,hC,fun T u hT hlo hhi => h T u _ hT hlo hhi
    (fun _ hm hΛ => nearestPrimePower_log_gap hhi hm hΛ)⟩

private theorem phase_coefficient_error (T z : ℝ) :
    ‖((Real.exp (2*z) - 1 : ℝ) : ℂ) * finitePhaseKernel 0 T z‖ ≤
      4 * Real.exp (2*|z|) := by
  by_cases hz : z = 0
  · simp [hz]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h := MontgomeryHorizontalBessel.abs_exp_sub_one_le (2*z)
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  calc
    _ ≤ (2*|z| * Real.exp (2*|z|)) * (2/|z|) :=
      mul_le_mul h (norm_finitePhaseKernel_le hz 0 T) (norm_nonneg _) (by positivity)
    _ = _ := by field_simp [(abs_pos.mpr hz).ne']; ring

/-- Replacing the moving centered contour coefficient by the classical
unshifted Mangoldt coefficient costs a bounded error even exactly at resonance. -/
theorem unshifted_fmz_remainder_le (T u : ℝ) (q : ℕ) (hq : 0 < (q : ℝ)) :
    ‖(Real.exp (u/2) : ℂ) * landauSum T u +
      (((Λ q : ℝ)/(2*Real.pi) : ℝ) : ℂ) * finitePhaseKernel 0 T (u-Real.log q)‖ ≤
    Real.exp (u/2) * ‖landauSum T u + primePowerLandauKernel q 0 T u‖ +
      ((Λ q : ℝ)/(2*Real.pi)) * (4*Real.exp (2*|u-Real.log q|)) := by
  let z := u-Real.log (q:ℝ)
  let c := (Λ q : ℝ)/(2*Real.pi)
  let K := finitePhaseKernel 0 T z
  have hc : 0 ≤ c := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  have hx : Real.exp (2*z) = Real.exp (u/2)*Real.exp (3*u/2)/(q:ℝ)^2 := by
    rw [show 2*z = (u/2 + 3*u/2) - (Real.log q + Real.log q) by dsimp [z]; ring,
      Real.exp_sub,Real.exp_add,Real.exp_add,Real.exp_log hq,pow_two]
  have hmain : (Real.exp (u/2) : ℂ) * primePowerLandauKernel q 0 T u =
      (c:ℂ) * ((Real.exp (2*z) : ℂ) * K) := by
    rw [hx]
    unfold c K primePowerLandauKernel mangoldtSquareCoeff
    push_cast
    ring
  have hid : (Real.exp (u/2) : ℂ) * landauSum T u + (c:ℂ)*K =
      (Real.exp (u/2) : ℂ)*(landauSum T u + primePowerLandauKernel q 0 T u) -
      (c:ℂ)*(((Real.exp (2*z) - 1 : ℝ):ℂ)*K) := by
    rw [mul_add,hmain]
    push_cast
    ring
  change ‖(Real.exp (u/2) : ℂ)*landauSum T u + (c:ℂ)*K‖ ≤ _
  rw [hid]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),abs_of_nonneg hc]
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (phase_coefficient_error T z) hc)

/-- The classical nearest-prime-power formula on every fixed compact subinterval
of positive logarithmic frequencies, uniformly in the frequency and height. -/
theorem compact_FMZ_real_landau {a b : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ T u : ℝ, 9 ≤ T → a ≤ u → u ≤ b →
      ‖(Real.exp (u/2) : ℂ)*landauSum T u +
        (((Λ (nearestPrimePower u) : ℝ)/(2*Real.pi) : ℝ):ℂ) *
          finitePhaseKernel 0 T (u - Real.log (nearestPrimePower u))‖ ≤
        C * (Real.log (T+3))^2 := by
  obtain ⟨D,hD,hd⟩ := compact_nearest_primePower_contour (b:=b) ha
  let Q := 2 * Real.exp b + 2
  let F := 4 * Real.exp (2*(|b|+Q))
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  refine ⟨Real.exp (b/2)*D + Q*F,by positivity,?_⟩
  intro T u hT hlo hhi
  let q := nearestPrimePower u
  have hq : 0 < (q:ℝ) := by
    obtain ⟨p,k,hp,_,he⟩ := (nearestPrimePower_spec u).1
    change 0 < (nearestPrimePower u : ℝ)
    rw [he]
    exact_mod_cast pow_pos hp.pos k
  have hq1 : (1:ℝ) ≤ q := by
    have hqnat : 0 < q := by exact_mod_cast hq
    exact_mod_cast hqnat
  have hqQ : (q:ℝ) ≤ Q := by
    have hmin := (nearestPrimePower_spec u).2 2 two_index
    change |Real.exp u - (q:ℝ)| ≤ |Real.exp u - (2:ℕ)| at hmin
    norm_num only [Nat.cast_ofNat] at hmin
    have hb := Real.exp_le_exp.mpr hhi
    have hab : |Real.exp u-2| ≤ Real.exp u+2 := abs_le.mpr
      ⟨by linarith [Real.exp_pos u],by linarith⟩
    have hx := neg_abs_le (Real.exp u-q)
    dsimp only [Q]
    linarith
  have hlog0 := Real.log_nonneg hq1
  have hlog : Real.log (q:ℝ) ≤ Q := by linarith [Real.log_le_sub_one_of_pos hq]
  have hdist : |u-Real.log (q:ℝ)| ≤ |b|+Q := by
    have hbg := le_abs_self b
    have hba := abs_nonneg b
    apply abs_le.mpr
    constructor <;> linarith
  have hc : (Λ q : ℝ)/(2*Real.pi) ≤ Q := by
    calc
      _ ≤ Λ q := div_le_self ArithmeticFunction.vonMangoldt_nonneg (by linarith [Real.pi_gt_three])
      _ ≤ Real.log q := ArithmeticFunction.vonMangoldt_le_log
      _ ≤ Q := hlog
  have heF : 4*Real.exp (2*|u-Real.log (q:ℝ)|) ≤ F :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  have hL : 1 ≤ Real.log (T+3) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
  have hL2 : 1 ≤ (Real.log (T+3))^2 := by nlinarith only [hL]
  have he := Real.exp_le_exp.mpr (show u/2 ≤ b/2 by linarith)
  apply (unshifted_fmz_remainder_le T u q hq).trans
  have h₁ := mul_le_mul he (hd T u hT hlo hhi) (norm_nonneg _) (Real.exp_pos _).le
  have h₂ := mul_le_mul hc heF (by positivity) hQ
  have h₃ := le_mul_of_one_le_right (mul_nonneg hQ hF) hL2
  linarith

/-- All positive frequencies up to one share a common constant. The explicit
inverse-frequency term permits frequency schedules that approach zero. -/
theorem small_FMZ_landau :
    ∃ C : ℝ, 0 < C ∧ ∀ T u : ℝ, 9 ≤ T → 0 < u → u ≤ 1 →
      ‖(Real.exp (u/2) : ℂ)*landauSum T u +
        (((Λ (nearestPrimePower u) : ℝ)/(2*Real.pi) : ℝ):ℂ) *
          finitePhaseKernel 0 T (u - Real.log (nearestPrimePower u))‖ ≤
        C * ((Real.log (T+3))^2 + Real.log (T+3)/u) := by
  let S := ∑' k, mangoldtSquareCoeff k
  let J := 9+2*S
  let F := 12*(4*Real.exp 26)
  have hJ : 0 ≤ J := by
    have hs : 0 ≤ ∑' k, mangoldtSquareCoeff k := tsum_nonneg mangoldtSquareCoeff_nonneg
    dsimp [J,S]
    positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  obtain ⟨D,hD,h⟩ := exists_isolated_landau_bound_left_cost (b:=1)
    (by positivity : 0 < 1/(2*(Real.exp 1+1)))
  refine ⟨3*D+3*J+F,by positivity,?_⟩
  intro T u hT hu hu1
  let q := nearestPrimePower u
  let L := Real.log (T+3)
  have hi := h T u q hT hu hu1 (fun _ hne hn => nearestPrimePower_log_gap hu1 hne hn)
  change ‖landauSum T u + primePowerLandauKernel q 0 T u‖ ≤ D*L^2+J*(1+1/u)*L at hi
  have hq := nearestPrimePower_pos u
  have hq1 : (1:ℝ) ≤ q := by
    have hn : 0 < q := by exact_mod_cast hq
    exact_mod_cast hn
  have he1 := Real.exp_le_exp.mpr hu1
  have hq12 : (q:ℝ) ≤ 12 := by
    have hh := nearestPrimePower_le hu.le
    change (q:ℝ) ≤ _ at hh
    linarith [Real.exp_one_lt_d9]
  have hlog := Real.log_nonneg hq1
  have hlog' := Real.log_le_sub_one_of_pos hq
  change Real.log (q:ℝ) ≤ (q:ℝ) - 1 at hlog'
  have hab : |u-Real.log (q:ℝ)| ≤ 13 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hc : (Λ q : ℝ)/(2*Real.pi) ≤ 12 := by
    calc
      _ ≤ Λ q := div_le_self ArithmeticFunction.vonMangoldt_nonneg (by linarith [Real.pi_gt_three])
      _ ≤ Real.log q := ArithmeticFunction.vonMangoldt_le_log
      _ ≤ 12 := by linarith
  have htail : ((Λ q:ℝ)/(2*Real.pi))*(4*Real.exp (2*|u-Real.log (q:ℝ)|)) ≤ F := by
    apply mul_le_mul hc _ (by positivity) (by norm_num)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  have h3 : Real.exp (u/2) ≤ 3 :=
    (Real.exp_le_exp.mpr (by linarith : u/2 ≤ 1)).trans (by linarith [Real.exp_one_lt_d9])
  have hL : 1 ≤ L := by
    change 1 ≤ Real.log (T+3)
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
  have hL2 : L ≤ L^2 := by nlinarith only [hL]
  have hz : 0 ≤ L/u := div_nonneg (by linarith) hu.le
  have hF' := le_mul_of_one_le_right hF (show 1 ≤ L^2+L/u by linarith)
  have hJ' := mul_le_mul_of_nonneg_left hL2 hJ
  have hD' := mul_nonneg hD.le hz
  apply (unshifted_fmz_remainder_le T u q hq).trans
  have hh := mul_le_mul h3 hi (norm_nonneg _) (by norm_num)
  change _ ≤ (3*D+3*J+F)*(L^2+L/u)
  simp only [div_eq_mul_inv] at *
  linarith

end RiemannResearch.Analysis.GeneralFrequencyFMZ
