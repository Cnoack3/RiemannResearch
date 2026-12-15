import RiemannResearch.Analysis.FZDiskFamily
import RiemannResearch.Analysis.FZActualSmoothing
import RiemannResearch.Analysis.FZProductControl
import Mathlib.Tactic

/-!
# A common translate is enough for the logarithmic discrepancy estimate

The two sets of disks separately handle the Jensen circumference and the
thin horizontal tube. The latter is covered using unit spacing in scaled
coordinates. See RH/FZCommonShift.md for the relation to the discrete
mollified moment of Li and Radziwiłł (arXiv:1208.2684, Theorem 3).
-/

noncomputable section
open Set Filter MeasureTheory Metric Real Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.FZInterval

def growth (C b : ℝ) (w : ℂ) :=
  -4*b*w.re + C * (max (-w.re) 0 + |w.im|)

def CommonShift (J : Finset ℤ) (f : ℤ → ℂ → ℂ) (L C b M : ℝ) : Prop :=
  (∀ j ∈ J, AnalyticOnNhd ℂ (f j) (closedBall 0 (L/4))) ∧
  ∀ w : ℂ, ‖w‖ ≤ L/4 → (∑ j ∈ J, ‖f j w‖ ^ 2) ≤ M * Real.exp (growth C b w)

theorem growth_shift {C b R : ℝ} (hc : 0 ≤ C) (hb : 0 < b) (hb' : b ≤ 1)
    (n : ℕ) {w : ℂ} (hw : ‖w - n‖ ≤ R) :
    growth C b w ≤ -4*b*n + (4+2*C)*R := by
  have h := (Complex.abs_re_le_norm (w - n)).trans hw
  have hi := (Complex.abs_im_le_norm (w - n)).trans hw
  simp only [Complex.sub_re, Complex.sub_im, Complex.natCast_re, Complex.natCast_im,
    sub_zero] at h hi
  have hr := (abs_nonneg _).trans h
  have hx := (abs_le.mp h).1
  have hy : max (-w.re) 0 ≤ R := max_le (by linarith [(Nat.cast_nonneg (α:=ℝ) n)]) hr
  unfold growth
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add hy hi) hc,
    mul_le_mul_of_nonneg_left hx hb.le, mul_le_mul_of_nonneg_right hb' hr]

def circleCost (C : ℝ) := 14*(4+2*C)+1

/-- The same level deals with both signs of horizontal displacement. -/
theorem common_levels {J : Finset ℤ} {f : ℤ → ℂ → ℂ} {L C b H M : ℝ}
    (hc : 0 ≤ C) (hb : 0 < b) (hb' : b ≤ 1) (hm : 0 ≤ M) (hh : 0 ≤ H)
    (hl : 256 * (H + 1) ≤ L) (hs : CommonShift J f L C b M) :
    ∃ A : ℤ → ℝ, (∀ j ∈ J, 1 ≤ A j ∧
      (∀ r : ℝ, 1 ≤ r → 256*r ≤ L → ∀ w : ℂ, ‖w‖ ≤ 7*r →
        ‖f j w‖ + 1 ≤ A j * Real.exp (circleCost C * r)) ∧
      ∀ w : ℂ, |w.im| ≤ H → 0 ≤ w.re → 256*w.re ≤ L →
        ‖f j w‖ ≤ A j * Real.exp (-b*w.re)) ∧
      ∑ j ∈ J, A j ≤ 2*(J.card:ℝ) +
        (diskFactor 1 * Real.exp (14*(4+2*C)) +
          diskFactor b * Real.exp ((4+2*C)*(2*(H+1))+2*b)) * M := by
  let N := ⌊L/256⌋₊ + 1
  have hL : 256 ≤ L := by linarith
  have hn (n : ℕ) (hn : n < N) : (n:ℝ) ≤ L/256 :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ hn)).trans (Nat.floor_le (by linarith))
  have hmem {x : ℝ} (hx : 256*x ≤ L) : ⌊x⌋₊ < N :=
    Nat.lt_succ_of_le (Nat.floor_mono (by linarith))
  let D := circleCost C
  have hd : 1 ≤ D := by unfold D circleCost; linarith
  have hleft (n : ℕ) (h : n < N) : 2*(7*((n:ℝ)+1)) ≤ L/4 := by linarith [hn n h]
  have right (n : ℕ) (h : n < N) (z : ℂ) (hz : ‖z - n‖ ≤ 2*(H+1)) : ‖z‖ ≤ L/4 := by
    have he := norm_sub_norm_le z (n:ℂ)
    rw [Complex.norm_natCast] at he
    linarith [hn n h]
  obtain ⟨U,hu,hu'⟩ := disk_family J f (fun _ => 0) (fun n => 7*((n:ℝ)+1))
    (fun n => -D*n) N (g:=1) (B:=M*Real.exp (14*(4+2*C))) zero_lt_one (by positivity)
    (fun _ => by positivity)
    (fun n h j hj => (hs.1 j hj).mono (closedBall_subset_closedBall (hleft n h)))
    (by
      intro n h z hz
      have he : ‖z‖ = 2*(7*((n:ℝ)+1)) := by simpa using mem_sphere_iff_norm.mp hz
      refine (hs.2 z (he.le.trans (hleft n h))).trans ?_
      rw [mul_assoc M, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ hm
      apply Real.exp_le_exp.mpr
      have hx := growth_shift hc hb hb' 0 (w:=z) (R:=2*(7*((n:ℝ)+1))) (by simpa using he.le)
      simp only [Nat.cast_zero,mul_zero,zero_add] at hx
      dsimp [D,circleCost]
      nlinarith [mul_nonneg hc (Nat.cast_nonneg (α:=ℝ) n)])
  obtain ⟨V,hv,hv'⟩ := disk_family J f (fun n => (n:ℂ)) (fun _ => H+1)
    (fun n => b*((n:ℝ)+1)) N (g:=b) (B:=M*Real.exp ((4+2*C)*(2*(H+1))+2*b))
    hb (by positivity) (fun _ => by linarith)
    (by
      intro n h j hj
      apply (hs.1 j hj).mono
      intro z hz
      simpa using right n h z (mem_closedBall_iff_norm.mp hz))
    (by
      intro n h z hz
      have he := (mem_sphere_iff_norm.mp hz).le
      refine (hs.2 z (right n h z he)).trans ?_
      rw [mul_assoc M, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ hm
      apply Real.exp_le_exp.mpr
      nlinarith [growth_shift hc hb hb' n he, mul_nonneg hb.le (Nat.cast_nonneg (α:=ℝ) n)])
  refine ⟨fun j => U j + V j, ?_, ?_⟩
  · intro j hj
    have hU := (hu j hj).1
    have hV := (hv j hj).1
    refine ⟨by linarith, ?_, ?_⟩
    · intro r hr hR w hw
      have ht := Nat.lt_floor_add_one r
      have hu0 := (hu j hj).2 ⌊r⌋₊ (hmem hR) w (by
        rw [mem_closedBall_iff_norm, sub_zero]; linarith)
      have he : ‖f j w‖ ≤ U j * Real.exp (D*r) := by
        change ‖f j w‖ * Real.exp (-D*↑⌊r⌋₊) ≤ U j at hu0
        rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)] at hu0
        exact hu0.trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (Nat.floor_le (by linarith : 0 ≤ r)) (by linarith : 0 ≤ D))) (by linarith))
      have hu1 : 1 ≤ V j * Real.exp (D*r) :=
        one_le_mul_of_one_le_of_one_le hV (Real.one_le_exp_iff.mpr (by nlinarith))
      rw [add_mul]
      exact add_le_add he hu1
    · intro w him hx hy
      have hfl := Nat.floor_le hx
      have ht := Nat.lt_floor_add_one w.re
      have hw : w ∈ closedBall ((⌊w.re⌋₊:ℕ):ℂ) (H+1) := by
        rw [mem_closedBall_iff_norm]
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        simp only [Complex.sub_re, Complex.sub_im, Complex.natCast_re, Complex.natCast_im,
          sub_zero, abs_of_nonneg (sub_nonneg.mpr hfl)]
        linarith
      have hh' := (hv j hj).2 _ (hmem hy) w hw
      rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ht.le hb.le)) (norm_nonneg _)).trans
        (hh'.trans (by linarith))
  · rw [Finset.sum_add_distrib]
    exact (add_le_add hu' hv').trans_eq (by ring)

def scaled (L t : ℝ) (w : ℂ) : ℂ :=
  (L:ℂ) * (w - ((1/2:ℂ) + Complex.I * t))

theorem scaled_re (L t : ℝ) (w : ℂ) : (scaled L t w).re = L * (w.re-1/2) := by
  simp [scaled]

theorem scaled_im (L t : ℝ) (w : ℂ) : (scaled L t w).im = L * (w.im-t) := by
  simp [scaled]

def Represents (L t : ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ m : ℂ → ℂ, (∀ z, AnalyticAt ℂ m z) ∧
    ∀ w : ℂ, f (scaled L t w) = (riemannZeta * m) w - 1

theorem product_of_levels {α T C κ t A δ : ℝ} {f : ℂ → ℂ}
    (hα : 0 < α) (ht : 1 < T) (hk : 1 ≤ κ) (hd : 256 * δ ≤ 1)
    (hm : Represents (Real.log T) t f) (ha : 1 ≤ A)
    (hl : ∀ r : ℝ, 1 ≤ r → 256*r ≤ Real.log T → ∀ w : ℂ, ‖w‖ ≤ 7*r →
        ‖f w‖ + 1 ≤ A * Real.exp (circleCost C * r))
    (hr : ∀ w : ℂ, |w.im| ≤ 1/(2*α) → 0 ≤ w.re → 256*w.re ≤ Real.log T →
        ‖f w‖ ≤ A * Real.exp (-(1/κ)*w.re)) :
    ProductControl T δ t (halfWidth α T) κ (circleCost C) A := by
  let L := Real.log T
  let r := κ * (1 + Real.log A)
  have hL : 0 < L := Real.log_pos ht
  have hr1 : 1 ≤ r := one_le_mul_of_one_le_of_one_le hk
    (le_add_of_nonneg_right (Real.log_nonneg ha))
  obtain ⟨m,hma,hf⟩ := hm
  intro hs
  change 256*r < L at hs
  refine ⟨m,fun z _ => hma z,?_,?_⟩
  · intro w hw
    have he : ‖w - center T t r‖ = 6*(r/L) := mem_sphere_iff_norm.mp hw
    have hh : scaled L t w = (L:ℂ) * (w - center T t r) + r := by
      simp only [scaled,center,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_one,
        Complex.ofReal_ofNat]
      have hn : (L:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
      dsimp [L] at hn ⊢
      field_simp [hn]
      ring
    have hv : ‖scaled L t w‖ ≤ 7*r := by
      rw [hh]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,he,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_pos hL,abs_of_pos (by linarith : 0 < r)]
      field_simp
      linarith
    have hu := hl r hr1 hs.le _ hv
    rw [hf] at hu
    have h := norm_sub_norm_le ((riemannZeta * m) w) 1
    rw [norm_one] at h
    change ‖(riemannZeta * m) w‖ ≤ A * Real.exp (circleCost C * r)
    linarith
  · intro w hw hx hy
    have hi : |(scaled L t w).im| ≤ 1/(2*α) := by
      rw [scaled_im,abs_mul,abs_of_pos hL]
      refine (mul_le_mul_of_nonneg_left hw hL.le).trans_eq ?_
      change L * (1/(2*α*L)) = _
      field_simp
    have hv : 256 * (scaled L t w).re ≤ L := by
      rw [scaled_re]
      have hmax : max δ (r / L) ≤ 1 / 256 :=
        max_le (by linarith) ((div_le_iff₀ hL).mpr (by linarith))
      have hxy : w.re - 1/2 ≤ 1 / 256 := hy.trans hmax
      nlinarith
    have hu := hr _ hi (by rw [scaled_re]; exact mul_nonneg hL.le hx) hv
    rw [hf,scaled_re] at hu
    convert hu using 3
    ring

def SampledMean (α C κ : ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ T : ℝ in atTop, ∀ z ∈ Icc (0:ℝ) 1,
    ∃ f : ℤ → ℂ → ℂ,
      (∀ j ∈ nodes α T z, Represents (Real.log T) (node α z j) (f j)) ∧
      CommonShift (nodes α T z) f (Real.log T) C (1/κ) (B*T)

theorem product_of_sampledMean {α C κ : ℝ} (ha : 0 < α) (hc : 0 ≤ C)
    (hk : 1 ≤ κ) (hs : SampledMean α C κ)
    {δ : ℝ → ℝ} (hd : ∀ᶠ T : ℝ in atTop, δ T ≤ 1 / 256) :
    ProductBudget α κ (circleCost C) δ := by
  obtain ⟨B,hB,hb⟩ := hs
  let H := 1/(2*α)
  let b := 1/κ
  have hk0 : 0 < κ := by linarith
  have hH : 0 ≤ H := by unfold H; positivity
  have hbp : 0 < b := by unfold b; positivity
  have hbl : b ≤ 1 := (div_le_one hk0).mpr hk
  let D := diskFactor 1 * Real.exp (14*(4+2*C)) +
          diskFactor b * Real.exp ((4+2*C)*(2*(H+1))+2*b)
  have hp := diskFactor_pos zero_lt_one
  have hp' := diskFactor_pos hbp
  have hD : 0 < D := by unfold D; positivity
  refine ⟨2*(α+3)+D*B, by positivity, ?_⟩
  filter_upwards [hb, hd, eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (256 * (H + 1)))]
    with T ht hδ hT hL
  intro z hz
  have hT0 : 0 < T := by linarith
  obtain ⟨f,hm,hf⟩ := ht z hz
  obtain ⟨A,hA,hA'⟩ := common_levels hc hbp hbl (mul_nonneg hB hT0.le) hH hL hf
  refine ⟨A,fun j hj => ⟨(hA j hj).1,product_of_levels ha hT hk (by linarith)
    (hm j hj) (hA j hj).1 (hA j hj).2.1 (hA j hj).2.2⟩,hA'.trans ?_⟩
  have hn : ((nodes α T z).card:ℝ) ≤ (α+3)*T := by
    have hfloor := Int.floor_le (α*T)
    have hfloor' : 0 ≤ ⌊α*T⌋ := Int.floor_nonneg.mpr (by positivity)
    refine le_trans (Nat.cast_le.mpr (Finset.card_filter_le _ _)) ?_
    rw [Int.card_Icc, ← Int.cast_natCast (R:=ℝ), Int.toNat_of_nonneg (by omega)]
    push_cast
    linarith
  change 2 * _ + D * (B*T) ≤ _
  linarith

theorem mass_of_sampledMean {α C κ c : ℝ} (ha : 0 < α) (hc : 0 ≤ C)
    (hk : 1 ≤ κ) (hw : 1 ≤ 2 * α * κ) (hs : SampledMean α C κ)
    (hpos : 0 ≤ c) (hcost : c * κ < 1) :
    ∃ B : ℝ, LocalMass α c B := by
  have hd : 0 ≤ circleCost C := by unfold circleCost; linarith
  exact localMass_of_product ha hk hd hw hpos hcost
    (product_of_sampledMean ha hc hk hs ((coreRadius_tendsto c).eventually_le_const (by norm_num)))

theorem log_of_sampledMean {α C κ : ℝ} (ha : 0 < α) (hc : 0 ≤ C)
    (hk : 1 ≤ κ) (hw : 1 ≤ 2 * α * κ) (hs : SampledMean α C κ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ T : ℝ in atTop, starD α T ≤ B / Real.log T := by
  have hk' : 0 < κ := by linarith
  have hp : 0 < 1/κ/2 := by positivity
  obtain ⟨B,hB⟩ := mass_of_sampledMean ha hc hk hw hs hp.le
    (by field_simp; linarith)
  exact log_of_localMass ha hp hB

#print axioms log_of_sampledMean

end RiemannResearch.Analysis.FZInterval
