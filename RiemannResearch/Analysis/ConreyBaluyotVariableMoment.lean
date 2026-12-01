import RiemannResearch.Analysis.ConreyBaluyotTransitionMoment

/-!
# A Littlewood detector uniform in the actual mollifier length

A single cutoff parameter is fixed. In each physical block the mollifier
length is free, including a length which varies with the block height. The
Jensen horizontal bound is proportional to log(max S y). Endpoint continuity, the
right integral and the zero-free anchor use absolute lower length thresholds.

Analytic input for a density slope is a second moment only in the shrinking
transition strip. The proposed endpoint 8/7 requires such a moment for the
same chosen cutoff and actual retuned lengths. The finite-height argument
implements Baluyot, *On the Zeros of Riemann’s Zeta-function* (2017),
Lemma 3.2.1 and equations (3.2.8)–(3.2.9).
https://urresearch.rochester.edu/fileDownloadForInstitutionalItem.action?itemFileId=183460&itemId=33320
-/

noncomputable section
open Complex Set Filter
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.ConreyBaluyot
open ActualZeroOrdinate

/-- Outward edges and compatible horizontal phases for any sufficiently large length. -/
private theorem exists_variable_outward_rectangle
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ η Y b D H : ℝ, 0 < η ∧ η < 1 / 4 ∧ 1 < Y ∧ 2 ≤ b ∧ 0 < D ∧ b + 2 ≤ H ∧
      ∀ T y : ℝ, H ≤ T → Y ≤ y → ∀ σ : ℝ,
        1 / 2 + 1 / Real.log y ≤ σ → σ ≤ 1 / 2 + η →
          ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 → ∀ a α : ℝ,
            1 / 2 ≤ a → a < α → α < b →
              ∃ t₁ t₂ l : ℝ, T - δ < t₁ ∧ t₁ < T ∧
                2 * T < t₂ ∧ t₂ < 2 * T + δ ∧
                1 / 2 < l ∧ a < l ∧ l < α ∧ 0 < t₁ ∧ t₁ < t₂ ∧
                (∀ s ∈ RectangleBorder ((l : ℂ) + (t₁ : ℂ) * I)
                    ((b : ℂ) + (t₂ : ℂ) * I),
                  mollifiedZeta σ y ε s ≠ 0) ∧
                (∀ s : ℂ, b ≤ s.re →
                  1 / 2 ≤ (mollifiedZeta σ y ε s).re) ∧
                GoodHorizontalPhase (mollifiedZeta σ y ε) b D (max T y) t₁ ∧
                GoodHorizontalPhase (mollifiedZeta σ y ε) b D (max T y) t₂ := by
  obtain ⟨η, Y, b, C, H, hη, hη', hY, hb, hC, hH, hanchor, hgood⟩ :=
    exists_uniform_mollifiedZeta_good_horizontal_argument hε
  let d := Real.log ((b - 1 / 4) / (b - 1 / 2))
  let K := 2 * (1 + C * (b + 2))
  let Q := (Real.log K + 1 + 1) / d + 3
  let D := Q * Real.pi * (b - 1 / 2)
  have hr : 0 < b - 1 / 2 := by linarith
  have hratio : 1 < (b - 1 / 4) / (b - 1 / 2) :=
    (one_lt_div hr).mpr (by linarith)
  have hd : 0 < d := Real.log_pos hratio
  have hK1 : 1 ≤ K := by
    dsimp [K]
    nlinarith [mul_nonneg hC.le (show 0 ≤ b + 2 by linarith)]
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨η, Y, b, D, H + 1, hη, hη', hY, hb, hD, by linarith, ?_⟩
  intro T y hT hy σ hσ hση δ hδ hδ' a α ha hα hαb
  have hT3 : 3 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hy0 : 0 < y := by linarith
  let F := mollifiedZeta σ y ε
  have hanchorR := hanchor y hy σ hσ hση
  have hdyadic (U : ℝ) (hU : U ∈ Icc (T - 1 / 4) (2 * T + 1 / 4))
      (v : ℝ) (hv : 0 < v) (hv' : v ≤ 1 / 4) :
      ∃ t : ℝ, |t - U| < v ∧
        (∀ x ∈ Icc (1 / 2 : ℝ) b, F ((x : ℂ) + (t : ℂ) * I) ≠ 0) ∧
        GoodHorizontalPhase F b D (max T y) t := by
    have hUH : H ≤ U := by linarith [hU.1]
    obtain ⟨t, ht, hfree, φ, hφ, hφb, hrep, hint⟩ :=
      hgood y hy σ hσ hση U hUH v hv hv'
    have ht0 : 0 < t := by have hh := (abs_lt.mp ht).1; linarith [hU.1]
    have hc : 0 ≤ C * (t + (b - 1 / 4)) := mul_nonneg hC.le (by linarith)
    have hlogmono : Real.log (2 * (1 + C * (t + (b - 1 / 4)) * y)) ≤
        Real.log (2 * (1 + C * (t + (b - 1 / 4)) * (max T y))) := by
      apply Real.log_le_log
      · have := mul_nonneg hc hy0.le
        linarith
      · linarith only [mul_le_mul_of_nonneg_left (le_max_right T y) hc]
    have hJtop : Real.log (2 * (1 + C * (t + (b - 1 / 4)) * (max T y))) / d + 3 ≤
          Q * Real.log (max T y) := by
      simpa only [d, Q, K, Real.rpow_one] using
        jensen_count_power_log_bound b C 1 (max T y) t hb hC (by norm_num) (hT3.trans (le_max_left _ _)) ht0
          (by have hh := (abs_lt.mp ht).2; linarith [hU.2, le_max_left T y])
    have hJ := (add_le_add_left (div_le_div_of_nonneg_right hlogmono hd.le) 3).trans hJtop
    have hlog0 : 0 ≤ Real.log (max T y) := Real.log_nonneg (by linarith [le_max_left T y])
    have hcoef : 0 ≤ Q * Real.log (max T y) * Real.pi := by positivity
    refine ⟨t, ht, hfree, φ, hφ, hφb, hrep, ?_⟩
    intro α hα
    have hlen : |b - α| ≤ b - 1 / 2 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hα.2)]
      linarith [hα.1]
    calc
      ‖∫ x in α..b, φ x‖ ≤
          ((Real.log (2 * (1 + C * (t + (b - 1 / 4)) * y)) / d + 3) *
            Real.pi) * |b - α| := hint α hα
      _ ≤ (Q * Real.log (max T y) * Real.pi) * |b - α| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hJ Real.pi_pos.le) (abs_nonneg _)
      _ ≤ (Q * Real.log (max T y) * Real.pi) * (b - 1 / 2) :=
        mul_le_mul_of_nonneg_left hlen hcoef
      _ = D * Real.log (max T y) := by dsimp [D]; ring
  obtain ⟨t₁, ht₁, hfree₁, φ₁, hφ₁, hφb₁, hrep₁, hint₁⟩ :=
    hdyadic (T - δ / 2)
      ⟨by linarith, by linarith⟩ (δ / 2) (by positivity) (by linarith)
  obtain ⟨t₂, ht₂, hfree₂, φ₂, hφ₂, hφb₂, hrep₂, hint₂⟩ :=
    hdyadic (2 * T + δ / 2)
      ⟨by linarith, by linarith⟩ (δ / 2) (by positivity) (by linarith)
  have ht₁lo : T - δ < t₁ := by have hh := (abs_lt.mp ht₁).1; linarith
  have ht₁hi : t₁ < T := by have hh := (abs_lt.mp ht₁).2; linarith
  have ht₂lo : 2 * T < t₂ := by have hh := (abs_lt.mp ht₂).1; linarith
  have ht₂hi : t₂ < 2 * T + δ := by have hh := (abs_lt.mp ht₂).2; linarith
  have ht₁pos : 0 < t₁ := by linarith
  have htt : t₁ < t₂ := by linarith
  let z : ℂ := (1 / 2 : ℂ) + (t₁ : ℂ) * I
  let w : ℂ := (b : ℂ) + (t₂ : ℂ) * I
  have hre : z.re ≤ w.re := by simp [z, w]; linarith
  have him : z.im ≤ w.im := by simpa [z, w] using htt.le
  have hf : AnalyticOnNhd ℂ F (Rectangle z w) := by
    intro s hs
    have hsi : t₁ ≤ s.im := by
      have hi := hs.2
      rw [Set.uIcc_of_le him] at hi
      simpa [z] using hi.1
    have hspos : 0 < s.im := lt_of_lt_of_le ht₁pos hsi
    have hsne : s ≠ 1 := by
      intro he
      have hh := congrArg Complex.im he
      simp at hh
      linarith
    exact analyticAt_mollifiedZeta σ y ε hsne
  have hz : F z ≠ 0 := by
    simpa [F, z] using hfree₁ (1 / 2) ⟨le_rfl, by linarith⟩
  obtain ⟨l, hal, hlα, hleft⟩ :=
    exists_zero_free_vertical_of_nontrivial_rectangle F hre him hf
      (left_mem_rect z w) hz a α (by simpa [z] using ha) hα
      (by simpa [w] using hαb.le)
  have hl : 1 / 2 < l := ha.trans_lt hal
  have hlb : l ≤ b := by linarith
  have hr : ∀ t ∈ Icc t₁ t₂, F ((b : ℂ) + (t : ℂ) * I) ≠ 0 := by
    intro t _ he
    have hh := hanchorR ((b : ℂ) + (t : ℂ) * I) (by simp)
    change (1 / 2 : ℝ) ≤ (F ((b : ℂ) + (t : ℂ) * I)).re at hh
    rw [he] at hh
    norm_num at hh
  refine ⟨t₁, t₂, l, ht₁lo, ht₁hi, ht₂lo, ht₂hi, hl, hal, hlα,
    ht₁pos, htt, ?_, hanchorR,
    ⟨φ₁, hφ₁, hφb₁, hrep₁, hint₁⟩,
    ⟨φ₂, hφ₂, hφb₂, hrep₂, hint₂⟩⟩
  intro s hs
  have hs' : (((s.re ∈ Icc l b ∧ s.im = t₁) ∨
      (s.re = l ∧ s.im ∈ Icc t₁ t₂)) ∨
      (s.re ∈ Icc l b ∧ s.im = t₂)) ∨
      (s.re = b ∧ s.im ∈ Icc t₁ t₂) := by
    simpa [RectangleBorder, Complex.mem_reProdIm, Set.uIcc_of_le hlb,
      Set.uIcc_of_le htt.le] using hs
  rcases hs' with (((⟨hx, hy⟩ | ⟨hx, hy⟩) | ⟨hx, hy⟩) | ⟨hx, hy⟩)
  · have hh := hfree₁ s.re ⟨by linarith [hx.1], hx.2⟩
    simpa [← hy, Complex.re_add_im] using hh
  · have hh := hleft s.im (by simpa [z, w] using hy)
    simpa [F, ← hx, Complex.re_add_im] using hh
  · have hh := hfree₂ s.re ⟨by linarith [hx.1], hx.2⟩
    simpa [← hy, Complex.re_add_im] using hh
  · have hh := hr s.im hy
    simpa [F, ← hx, Complex.re_add_im] using hh

private theorem rightLogExcess_le_variable_rectangle {T σ l b t₁ t₂ : ℝ}
    {Z : Finset ℂ} {F : ℂ → ℂ} (hlσ : l ≤ σ) (hlb : l ≤ b)
    (hZ : ∀ s, s ∈ Z ↔ s ∈ Rectangle ((l : ℂ) + (t₁ : ℂ) * I)
      ((b : ℂ) + (t₂ : ℂ) * I) ∧ F s = 0)
    (hcover : ∀ s : ℂ, σ ≤ s.re → T ≤ s.im → s.im ≤ 2 * T → riemannZeta s = 0 → s ∈ Z) :
    rightLogExcessWindow T (2 * T) σ ≤
      ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℝ) * (ρ.re - l) := by
  classical
  have hsub : activeLogExcessWindow T (2 * T) σ ⊆ Z := by
    intro ρ hρ
    obtain ⟨hcut, hH, hβ⟩ := Finset.mem_filter.mp hρ
    obtain ⟨hz, _, hT⟩ := mem_cutoff.mp hcut
    exact hcover ρ hβ.le hH.le hT hz.1
  have hsum : rightLogExcessWindow T (2 * T) σ =
      ∑ ρ ∈ activeLogExcessWindow T (2 * T) σ,
        (analyticOrderNatAt riemannZeta ρ : ℝ) * (ρ.re - σ) := by
    unfold rightLogExcessWindow realSum activeLogExcessWindow
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ρ _
    change (analyticOrderNatAt riemannZeta ρ : ℝ) *
      (if T < ρ.im then max 0 (ρ.re - σ) else 0) = _
    by_cases ht : T < ρ.im
    · by_cases hs : σ < ρ.re
      · simp [ht, hs, max_eq_right (sub_nonneg.mpr hs.le)]
      · simp [ht, hs, max_eq_left (sub_nonpos.mpr (le_of_not_gt hs))]
    · simp [ht]
  rw [hsum]
  calc
    _ ≤ ∑ ρ ∈ activeLogExcessWindow T (2 * T) σ,
        (analyticOrderNatAt riemannZeta ρ : ℝ) * (ρ.re - l) := by
      apply Finset.sum_le_sum
      intro ρ _
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro ρ hρ _
      have hr := ((hZ ρ).mp hρ).1.1
      have hre : (((l : ℂ) + (t₁ : ℂ) * I)).re ≤
          (((b : ℂ) + (t₂ : ℂ) * I)).re := by simpa using hlb
      rw [uIcc_of_le hre] at hr
      have hρl : l ≤ ρ.re := by simpa using hr.1
      exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hρl)

/-- Jensen's logarithmic upper cost for a positive-length block. For a
negative excess the linear bound remains valid and needs no lower bound on E. -/
def dyadicJensenExcess (T E : ℝ) : ℝ :=
  if 0 ≤ E then T * Real.log (1 + E / T) else E

theorem dyadicJensenExcess_le {T E : ℝ} (hT : 0 < T) : dyadicJensenExcess T E ≤ E := by
  unfold dyadicJensenExcess
  split_ifs with hE
  · have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + E / T by positivity)
    calc
      _ ≤ T * ((1 + E / T) - 1) := mul_le_mul_of_nonneg_left hlog hT.le
      _ = E := by field_simp <;> ring
  · exact le_rfl

/-- The constant in the Littlewood estimate is independent of the chosen
length at every sufficiently large dyadic block, for fixed cutoff ε. -/
theorem exists_uniform_dyadic_logExcess_of_variable_line_moment
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ η Y B H : ℝ, 0 < η ∧ η < 1 / 4 ∧ 1 < Y ∧ 0 ≤ B ∧ 2 ≤ H ∧
      ∀ T y σ : ℝ, H ≤ T → Y ≤ y → 1 / 2 + 1 / Real.log y ≤ σ →
        σ ≤ 1 / 2 + η → ∀ E : ℝ, mollifiedSecondMoment σ y ε σ T (2 * T) ≤ T + E →
          rightLogExcessWindow T (2 * T) σ ≤ dyadicJensenExcess T E / (4 * Real.pi) + B * Real.log (max T y) := by
  classical
  obtain ⟨η₀, Y₀, b, D, H, hη₀, hη₀', hY₀, hb, hD, hH, hrect⟩ :=
    exists_variable_outward_rectangle hε
  obtain ⟨η₁, Y₁, K, hη₁, _, hY₁, hK, hdecay⟩ := exists_uniform_mollifiedZeta_right_decay hε
  obtain ⟨η₂, Y₂, hη₂, _, hY₂, hend⟩ := exists_uniform_mollifiedSecondMoment_endpoint_transfer hε
  let C := (4 * K / Real.log 2) * (2 : ℝ) ^ (2 - b)
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos (div_pos (by positivity) (Real.log_pos (by norm_num)))
      (Real.rpow_pos_of_pos (by norm_num) _)
  let B := (C / Real.log 2 + 2 * D) / (2 * Real.pi)
  refine ⟨min (min η₀ η₁) η₂, max (max Y₀ Y₁) Y₂, B, H, lt_min (lt_min hη₀ hη₁) hη₂,
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt hη₀',
    hY₀.trans_le ((le_max_left _ _).trans (le_max_left _ _)), by dsimp [B]; positivity,
    by linarith, ?_⟩
  intro T y σ hT hy hσ hση E hm
  have hy₀ := ((le_max_left Y₀ Y₁).trans (le_max_left _ Y₂)).trans hy
  have hy₁ := ((le_max_right Y₀ Y₁).trans (le_max_left _ Y₂)).trans hy
  have hy₂ := (le_max_right _ Y₂).trans hy
  have hση₀ : σ ≤ 1 / 2 + η₀ :=
    hση.trans (add_le_add_right ((min_le_left _ _).trans (min_le_left _ _)) _)
  have hση₁ : σ ≤ 1 / 2 + η₁ :=
    hση.trans (add_le_add_right ((min_le_left _ _).trans (min_le_right _ _)) _)
  have hση₂ : σ ≤ 1 / 2 + η₂ := hση.trans (add_le_add_right (min_le_right _ _) _)
  have hT2 : 2 ≤ T := by linarith
  have hTpos : 0 < T := by linarith
  have hσhalf : 1 / 2 < σ := by
    linarith only [hσ, one_div_pos.mpr (Real.log_pos (hY₀.trans_le hy₀))]
  have hσb : σ < b := by linarith
  apply le_of_forall_pos_le_add
  intro e he
  let J (x : ℝ × ℝ) := x.1 * Real.log (1 + x.2 / x.1)
  let v := max 0 E
  have hv0 : 0 ≤ v := le_max_left _ _
  have hcont : ContinuousAt J (T, v) := by
    dsimp [J]
    fun_prop (disch := positivity)
  obtain ⟨rJ, hrJ, hJ⟩ := Metric.continuousAt_iff.mp hcont (4 * Real.pi * e) (by positivity)
  let κ := min (4 * Real.pi * e) (rJ / 4)
  have hk : 0 < κ := lt_min (by positivity) (by positivity)
  obtain ⟨δ₀, hδ₀, hδ₀', htransfer⟩ := hend T y (κ / 2) hT2 hy₂ (by positivity)
  let δ := min δ₀ (rJ / 4)
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  have hδδ : δ ≤ δ₀ := min_le_left _ _
  have hδ' : δ ≤ 1 / 4 := hδδ.trans hδ₀'
  obtain ⟨r, hr, hnear⟩ :=
    exists_mollifiedSecondMoment_line_neighborhood σ y ε σ hTpos
      (by linarith : T ≤ 2 * T) (show 0 < κ / 2 by positivity)
  let d := min (r / 2) ((σ - 1 / 2) / 2)
  have hd : 0 < d := lt_min (by positivity) (by linarith)
  have hdr : d < r := (min_le_left _ _).trans_lt (by linarith)
  have hdσ : 1 / 2 ≤ σ - d := by linarith [min_le_right (r / 2) ((σ - 1 / 2) / 2)]
  obtain ⟨t₁, t₂, l, h1lo, h1hi, h2lo, h2hi, hl, hla, hlσ, h1pos, h12,
      hborder, hanchor, hphaseB, hphaseU⟩ :=
    hrect T y hT hy₀ σ hσ hση₀ δ hδ hδ' (σ - d) σ hdσ (by linarith) hσb
  have hlb : l ≤ b := by linarith
  have hright := mollifiedZeta_right_integral_bounds hb hK.le hanchor
    (fun s hs => hdecay y hy₁ σ hσ hση₁ s (hb.trans hs)) t₁ t₂
  obtain ⟨Z, Bot, Top, hZ, hBc, hUc, hBe, hUe, hid, hM, hBb, hUb'⟩ :=
    exists_mollifiedZeta_littlewood_identity_with_remainder
      σ y ε hlb h12.le h1pos hborder
  have hslit : ∀ t ∈ Icc t₁ t₂,
      mollifiedZeta σ y ε ((b : ℂ) + (t : ℂ) * I) ∈ slitPlane := by
    intro t _
    apply Complex.mem_slitPlane_iff.mpr
    left
    have hh := hanchor ((b : ℂ) + (t : ℂ) * I) (by simp)
    linarith
  have hUb := hUb' hslit
  have hiB := hphaseB.integral_logLift_bound hl.le hlb hBc hBe
    (by rw [hBb]; exact Complex.log_im _)
  have hiU := hphaseU.integral_logLift_bound hl.le hlb hUc hUe
    (by rw [hUb]; exact Complex.log_im _)
  have hsigned :
      ‖(∫ x in l..b, (Top x).im) - (∫ x in l..b, (Bot x).im)‖ ≤
        2 * D * Real.log (max T y) := by
    calc
      _ ≤ ‖∫ x in l..b, (Top x).im‖ + ‖∫ x in l..b, (Bot x).im‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have hcover (s : ℂ) (hsα : σ ≤ s.re) (hsT : T ≤ s.im) (hs2T : s.im ≤ 2 * T)
      (hzero : riemannZeta s = 0) : s ∈ Z := by
    have hsb : s.re ≤ b := by
      by_contra hn
      exact Zeta23.RvM.riemannZeta_ne_zero_of_two_le_re
        (hb.trans (not_le.mp hn).le) hzero
    apply (hZ s).mpr
    constructor
    · apply (mem_Rect (by simpa using hlb) (by simpa using h12.le) s).mpr
      simpa using (show l ≤ s.re ∧ s.re ≤ b ∧ t₁ ≤ s.im ∧ s.im ≤ t₂ from
        ⟨by linarith, hsb, by linarith, by linarith⟩)
    · simp [mollifiedZeta, hzero]
  have hmnear : mollifiedSecondMoment σ y ε l T (2 * T) ≤ T + (E + κ / 2) := by
    have hn := hnear l (abs_lt.mpr ⟨by linarith, by linarith⟩)
    linarith
  have hmout : mollifiedSecondMoment σ y ε l t₁ t₂ ≤ t₂ - t₁ + (E + κ) := by
    have hh := htransfer σ l t₁ t₂ (E + κ / 2) hσ hση₂ (by linarith)
      (by linarith) h1hi.le h2lo.le (by linarith) hmnear
    linarith
  have hleft : ∀ t ∈ Icc t₁ t₂,
      mollifiedZeta σ y ε ((l : ℂ) + (t : ℂ) * I) ≠ 0 := by
    intro t ht
    apply hborder
    apply Or.inl
    apply Or.inl
    apply Or.inr
    constructor
    · simp
    · simpa [Set.uIcc_of_le h12.le] using ht
  have hleftLog : (∫ t in t₁..t₂, Real.log ‖mollifiedZeta σ y ε
      ((l : ℂ) + (t : ℂ) * I)‖) ≤ (dyadicJensenExcess T E + 4 * Real.pi * e) / 2 := by
    by_cases hE : 0 ≤ E
    · have hdist : dist (t₂ - t₁, E + κ) (T, v) < rJ := by
        change max (dist (t₂ - t₁) T) (dist (E + κ) v) < rJ
        rw [max_lt_iff, Real.dist_eq, Real.dist_eq, show v = E from max_eq_right hE]
        constructor
        · apply abs_lt.mpr
          constructor <;> linarith only [h1hi, h2lo, h1lo, h2hi, min_le_right δ₀ (rJ/4), hrJ]
        · rw [add_sub_cancel_left, abs_of_pos hk]
          exact (min_le_right _ _).trans_lt (by linarith)
      have hj := hJ hdist
      rw [Real.dist_eq, abs_lt] at hj
      simp only [dyadicJensenExcess, if_pos hE, J, v, max_eq_right hE] at hj ⊢
      have hleftJ := (integral_log_mollifiedZeta_le_log_of_moment σ y ε l h1pos h12
        (add_nonneg hE hk.le) hleft hmout).1
      linarith only [hleftJ, hj.2]
    · have hleftE := integral_log_mollifiedZeta_le_of_moment σ y ε l h1pos h12.le hleft hmout
      rw [dyadicJensenExcess, if_neg hE]
      linarith only [hleftE, min_le_left (4 * Real.pi * e) (rJ / 4)]

  have hw := rightLogExcess_le_variable_rectangle hlσ.le
    (show l ≤ b by linarith) hZ hcover
  have hv : -(∫ t in t₁..t₂, Real.log ‖mollifiedZeta σ y ε
      ((b : ℂ) + (t : ℂ) * I)‖) ≤ C := (neg_le_abs _).trans hright.2
  have hh := (le_abs_self ((∫ x in l..b, (Top x).im) -
      (∫ x in l..b, (Bot x).im))).trans (by simpa only [Real.norm_eq_abs] using hsigned)
  unfold logRectangleBoundary at hid
  have hbound : (2 * Real.pi) * rightLogExcessWindow T (2 * T) σ ≤
      (dyadicJensenExcess T E + 4 * Real.pi * e) / 2 + C + 2 * D * Real.log (max T y) := by
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left (hw.trans (le_add_of_nonneg_right hM)) (by positivity)
      _ = _ := hid.symm
      _ ≤ _ := by linarith
  have hlog : Real.log 2 ≤ Real.log (max T y) := Real.log_le_log (by norm_num) (hT2.trans (le_max_left _ _))
  have hCbound : C ≤ (C / Real.log 2) * Real.log (max T y) := by
    calc
      C = (C / Real.log 2) * Real.log 2 :=
        (div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
  have hBeq : (2 * Real.pi) * B = C / Real.log 2 + 2 * D := by
    dsimp [B]
    rw [mul_comm, div_mul_cancel₀ _ (by positivity)]
  apply (le_of_mul_le_mul_left ?_ (show 0 < 2 * Real.pi by positivity))
  rw [mul_add, mul_add, ← mul_assoc, hBeq, add_mul]
  have hEeq : 2 * Real.pi * (dyadicJensenExcess T E / (4 * Real.pi)) = dyadicJensenExcess T E / 2 := by
    field_simp [Real.pi_ne_zero]
    ring
  rw [hEeq]
  linarith

/-- The finite-height bound evaluated at the integral itself, with no
arithmetic estimate for the moment required. -/
theorem exists_uniform_dyadic_logExcess_le_actual_variable_moment
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ η Y B H : ℝ, 0 < η ∧ η < 1 / 4 ∧ 1 < Y ∧ 0 ≤ B ∧ 2 ≤ H ∧
      ∀ T y σ : ℝ, H ≤ T → Y ≤ y → 1 / 2 + 1 / Real.log y ≤ σ →
        σ ≤ 1 / 2 + η →
        rightLogExcessWindow T (2 * T) σ ≤
          dyadicJensenExcess T (mollifiedSecondMoment σ y ε σ T (2 * T) - T) /
            (4 * Real.pi) + B * Real.log (max T y) := by
  obtain ⟨η, Y, B, H, hη, hη', hY, hB, hH, hw⟩ :=
    exists_uniform_dyadic_logExcess_of_variable_line_moment hε
  refine ⟨η, Y, B, H, hη, hη', hY, hB, hH, ?_⟩
  intro T y σ hT hy hσ hση
  exact hw T y σ hT hy hσ hση _ (by linarith)

/-- The height in the transition inequalities is the upper height of the
physical block.  Both ends of the transition window are strict. -/
def VariableTransitionMollifiedMoment (a ε A : ℝ) (Y : ℝ → ℝ) : Prop :=
  ∃ C H : ℝ, 0 ≤ C ∧ 1 < H ∧ ∀ T : ℝ, 2 * H ≤ T → ∀ σ ∈ Icc (1 / 2 : ℝ) 1,
    A < (σ - 1 / 2) * Real.log T →
    (4 / 3 - a) * ((σ - 1 / 2) * Real.log T) < 2 * Real.log (Real.log T) →
    mollifiedSecondMoment σ (Y (T / 2)) ε σ (T / 2) T ≤
      T / 2 + C * (T / 2) ^ (1 - a * (σ - 1 / 2))

/-- All fixed lower cutoffs are admissible.  The upper transition coefficient
is exactly the one in the dyadic log-excess criterion. -/
theorem uniformSelbergDensity_of_variableTransitionMollifiedMoment
    {a ε A c : ℝ} {Y : ℝ → ℝ} (ha : 0 < a) (ha' : a < 4 / 3) (hε : 0 ≤ ε)
    (hc : 0 < c) (hY : ∀ᶠ S : ℝ in atTop, S ^ c ≤ Y S ∧ Y S ≤ S)
    (hm : VariableTransitionMollifiedMoment a ε A Y) :
    UniformSelbergDensity a := by
  obtain ⟨η, Y₀, B, H₀, hη, _, hY₀, hB, hH₀, hW⟩ :=
    exists_uniform_dyadic_logExcess_of_variable_line_moment hε
  obtain ⟨C, H₁, hC, hH₁, hm⟩ := hm
  have hgap : 0 < 4 / 3 - a := by linarith only [ha']
  have hlim : Tendsto (fun T : ℝ => Real.log (Real.log T) / Real.log T) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  obtain ⟨H₂, htail⟩ := eventually_atTop.1
    (hlim.eventually_lt_const (show 0 < (4 / 3 - a) * η / 2 by positivity))
  obtain ⟨H₃, hYL⟩ := eventually_atTop.1 hY
  let H := max (max H₀ H₁) (max H₂ (max H₃ (Y₀ ^ c⁻¹)))
  have hH0 : H₀ ≤ H := (le_max_left _ _).trans (le_max_left _ _)
  have hH1 : H₁ ≤ H := (le_max_right _ _).trans (le_max_left _ _)
  have hH2 : H₂ ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have hH3 : H₃ ≤ H := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hH4 : Y₀ ^ c⁻¹ ≤ H := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let A' := max A (2 / c)
  apply (uniformSelbergDensity_iff_dyadic_transition_logExcess A'
    ((show 0 ≤ 2 / c by positivity).trans (le_max_right _ _)) (by positivity)
    (by linarith only [ha'])).2
  refine ⟨C / (4 * Real.pi) + 3 * B, H, by positivity, hH₁.trans_le hH1, ?_⟩
  intro T hT σ hσ hlo hhi
  let S := T / 2
  have hS0 : H₀ ≤ S := by dsimp [S]; linarith only [hT, hH0]
  have hS2 : 2 ≤ S := hH₀.trans hS0
  have hs : 0 < S := by linarith only [hS2]
  have hSH : H ≤ S := by dsimp [S]; linarith only [hT]
  obtain ⟨hylo, hyhi⟩ := hYL S (hH3.trans hSH)
  have hybase : Y₀ ≤ Y S := by
    calc
      Y₀ = (Y₀ ^ c⁻¹) ^ c := (Real.rpow_inv_rpow (by linarith) hc.ne').symm
      _ ≤ S ^ c := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) (hH4.trans hSH) hc.le
      _ ≤ Y S := hylo
  have hST : S ≤ T := by dsimp [S] at hS2 ⊢; linarith only [hS2]
  have h2S : 2 * S = T := by dsimp [S]; ring
  have ht := hs.trans_le hST
  have hL : 0 < Real.log T := Real.log_pos (by linarith only [hST, hS2])
  have hLS : 0 < Real.log S := Real.log_pos (by linarith only [hS2])
  have hsmall := htail T (show H₂ ≤ T by linarith only [hH2, hH₁, hH1, hT])
  change Real.log (Real.log T) / Real.log T < (4 / 3 - a) * η / 2 at hsmall
  have hsmall' := (div_lt_iff₀ hL).mp hsmall
  have hbound : (σ - 1 / 2) * Real.log T < η * Real.log T := by
    apply (mul_lt_mul_iff_right₀ hgap).mp
    linarith only [hhi, hsmall']
  have hση : σ ≤ 1 / 2 + η := by
    linarith only [(mul_lt_mul_iff_left₀ hL).mp hbound]
  have hlogs : Real.log T ≤ 2 * Real.log S := by
    rw [← h2S, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hs.ne']
    linarith only [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hS2]
  have hleft : 1 / Real.log (S ^ c) ≤ (2 / c) / Real.log T := by
    rw [Real.log_rpow hs]
    apply (div_le_div_iff₀ (mul_pos hc hLS) hL).2
    calc
      _ = Real.log T := one_mul _
      _ ≤ 2 * Real.log S := hlogs
      _ = _ := by field_simp
  have hlow := (div_lt_iff₀ hL).2 ((le_max_right A (2 / c)).trans_lt hlo)
  have hylog : 1 / Real.log (Y S) ≤ 1 / Real.log (S ^ c) :=
    one_div_le_one_div_of_le (Real.log_pos (Real.one_lt_rpow (by linarith) hc))
      (Real.log_le_log (Real.rpow_pos_of_pos hs _) hylo)
  have hσlo : 1 / 2 + 1 / Real.log (Y S) ≤ σ := by linarith only [hleft, hlow, hylog]
  let p := 1 - a * (σ - 1 / 2)
  have hp : 1 / 3 ≤ p := by
    dsimp [p]
    have h := mul_le_mul_of_nonneg_left
      (show σ - 1 / 2 ≤ 1 / 2 by linarith only [hσ.2]) (show 0 ≤ a by positivity)
    linarith only [h, ha']
  have hcost : Real.log T ≤ 3 * T ^ p := by
    rw [Real.rpow_def_of_pos ht]
    have h := Real.add_one_le_exp (Real.log T * p)
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr hp) hL.le]
  have hmoment := hm T (by linarith only [hH1, hT]) σ hσ
    ((le_max_left _ _).trans_lt hlo) hhi
  have hweighted := hW S (Y S) σ hS0 hybase hσlo hση (C * S ^ p) (by simpa only [h2S] using hmoment)
  rw [h2S, max_eq_left hyhi] at hweighted
  have hpow : T ^ p = T * Real.exp (-(a * Real.log T) * (σ - 1 / 2)) := by
    dsimp [p]
    rw [show 1 - a * (σ - 1 / 2) = 1 + (-a * (σ - 1 / 2)) by ring,
      Real.rpow_add ht, Real.rpow_one, Real.rpow_def_of_pos ht]
    congr 2
    ring
  calc
    _ ≤ dyadicJensenExcess S (C * S ^ p) / (4 * Real.pi) + B * Real.log S := hweighted
    _ ≤ (C * S ^ p) / (4 * Real.pi) + B * Real.log S :=
      add_le_add_left (div_le_div_of_nonneg_right (dyadicJensenExcess_le hs) (by positivity)) _
    _ ≤ (C * T ^ p) / (4 * Real.pi) + B * (3 * T ^ p) :=
      add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hs.le hST ((by norm_num : (0 : ℝ) ≤ 1 / 3).trans hp)) hC)
        (by positivity))
        (mul_le_mul_of_nonneg_left ((Real.log_le_log hs hST).trans hcost) hB)
    _ = _ := by rw [hpow]; ring

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.uniformSelbergDensity_of_variableTransitionMollifiedMoment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniformSelbergDensity_of_variableTransitionMollifiedMoment

end RiemannResearch.Analysis.ConreyBaluyot
