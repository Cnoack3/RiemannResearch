import RiemannResearch.Analysis.FMZFractionalDyadic
import RiemannResearch.Analysis.FMZFejerReflection
import RiemannResearch.Analysis.FMZFractionalAmplification
import RiemannResearch.Analysis.FMZFractionalSobolev
import RiemannResearch.Analysis.FMZPrimeLandauBand
import RiemannResearch.Analysis.FMZPrimeCriticalEndpoint
import RiemannResearch.Analysis.FMZPrimeAxisBlock
import RiemannResearch.Analysis.FMZPrimeQuantitativeEndpoint
import RiemannResearch.Analysis.FMZAdaptiveMark
import RiemannResearch.Analysis.FMZRealBandContour
import RiemannResearch.Analysis.FMZRealFrequencyEnvelope
import RiemannResearch.Analysis.FMZOrdinateBlock
import RiemannResearch.Analysis.FMZSignedRowNorm
import RiemannResearch.Analysis.FMZCriticalWiener
import RiemannResearch.Analysis.FMZCriticalSobolev
import RiemannResearch.Analysis.CriticalSobolevOrdinateLaw
import RiemannResearch.Analysis.PrimeTorusFourierDecay
import RiemannResearch.Analysis.FourierWeightedDuality
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# The reflected FMZ estimate down to half a derivative

Source: user-provided three-quarter endpoint question, 17 December 2026.
Use the same Fejér line for absorption, then average the signed horizontal
correction over translated lines on each dyadic head scale. Here e = 2s,
and fejerRate is a squared rate. For integer bases the centered rational
contour supplies a uniform small head term. For real directions only the
punctured window must be removed.
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.GeneralFrequencyFMZ
open ActualZeroOrdinate FMZCriticalSobolev FMZQuantitativeEndpoint
variable {d : ℕ}

private theorem LineControl.signed {T H B : ℝ} {v : Mode d →+ ℝ} {i : Fin d}
    (h : LineControl T v i H B) {m : ℕ} (hm : 1 ≤ m) (hh : (m : ℝ) ≤ H) (x : Mode d) :
    (∑ j ∈ lineSegment (axisLine i) m, ‖signedMode T (v (x + j))‖^2) ≤
      2 * (B + 3*H*(1/(Real.pi*Real.exp 1))^2) := by
  let c := 1/(Real.pi*Real.exp 1)
  have hf (k : Mode d) : ‖signedMode T (v k)‖^2 ≤ 2 * (‖rawMode T (v k)‖^2 + c^2) := by
    have h' := pow_le_pow_left₀ (norm_nonneg _) (norm_signedMode_le_raw T (v k)) 2
    change _ ≤ (‖rawMode T (v k)‖+c)^2 at h'
    nlinarith only [h',sq_nonneg (‖rawMode T (v k)‖-c)]
  refine (Finset.sum_le_sum (fun j _ => hf (x + j))).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    card_lineSegment _ (axisLine_injective i)]
  push_cast
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  exact mul_le_mul_of_nonneg_left (add_le_add (h m hm hh x).1
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg c))) (by norm_num)

/-- If E is the coefficient of the pointwise quadratic error and L the
raw count scale, both squared costs agree at this real radius. Only
the length of the translating line is rounded down. -/
theorem balanced_radius {L l : ℝ} (hL : 0 < L) (hl : 0 < l) :
    let R := (L/l)^(4/5:ℝ)
    (l^2/L)^2 * R^(5/2:ℝ) = l^2 ∧ L^2/R^(5/2:ℝ) = l^2 := by
  intro R
  have he : R^(5/2:ℝ) = (L/l)^2 := by
    unfold R
    rw [← Real.rpow_mul (by positivity), show (4/5:ℝ)*(5/2) = 2 by ring, Real.rpow_two]
  rw [he]
  constructor <;> field_simp

def ordinaryHeadConstant (d : ℕ) (b : ℝ) :=
  (1 + (2:ℝ) ^ (2 * b)) * (2 * 2^((d : ℝ)+3/2) * (3^d * 16))

def ordinaryTailConstant (d : ℕ) : ℝ := 2 * (2:ℝ)^d * 6^d

/-- Direct two-term estimate at e = 3/2 using just a pointwise head.
The stronger reflected estimate also averages the head. -/
theorem LineControl.quadratic_split {T H B E b R : ℝ} {v : Mode d →+ ℝ} {i : Fin d}
    (h : LineControl T v i H B) (hB : 0 ≤ B) (hb : 0 ≤ b)
    (hR : 1 < R) (hr : R ≤ H) (hlog : (Real.log R) ^ (2 * b) ≤ Real.sqrt R)
    (hm : ∀ k, ‖signedMode T (v k)‖ ≤ E * (1 + ‖k‖)^2)
    (s : Finset (Mode d)) :
    (∑ k ∈ s, ‖signedMode T (v k)‖^2 / fmzWeight (3/2) b k) ≤
      (ordinaryHeadConstant d b * (E^2 * R^(5/2:ℝ)) +
        ordinaryTailConstant d * (2 * (B + 3*H*(1/(Real.pi*Real.exp 1))^2) / R^(5/2:ℝ))) /
        (Real.log R) ^ (2 * b) := by
  let p := fun k : Mode d => 1 + ‖k‖ ≤ R
  let W := 2 * (B + 3*H*(1/(Real.pi*Real.exp 1))^2)
  have h0 := zero_lt_one.trans hR
  have hh := h0.trans_le hr
  have hW : 0 ≤ W := by unfold W; positivity
  have head := quadratic_fmz_head (by norm_num : (1:ℝ) ≤ 3/2) (by norm_num) hb hR hlog
    (s.filter p) (fun k hk => (Finset.mem_filter.mp hk).2)
  have low : (∑ k ∈ s.filter p, ‖signedMode T (v k)‖^2 / fmzWeight (3/2) b k) ≤
      ordinaryHeadConstant d b * (E^2 * R^(5/2:ℝ)) / (Real.log R) ^ (2 * b) := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left head (sq_nonneg E)).trans_eq ?_)
    · rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (fmzWeight_pos _ _ _).le
      exact (pow_le_pow_left₀ (norm_nonneg _) (hm k) 2).trans_eq (by ring)
    · unfold ordinaryHeadConstant
      rw [show (4:ℝ) - 3/2 = 5/2 by ring]
      ring
  have tail := dyadic_log_tail (by norm_num : (1:ℝ) ≤ 3/2) hb
    (by positivity : 0 ≤ 6^d * W / R) hR
    (fun k => ‖signedMode T (v k)‖^2) (fun _ => sq_nonneg _) (by
      intro U hu t ht
      refine (translated_cube_sum _ (fun k => sq_nonneg _) i hR.le hu hW
        (fun x _ => h.signed (Nat.le_floor (by simpa using hR.le))
          ((Nat.floor_le h0.le).trans hr) x) t ht).trans_eq (by ring))
      (s.filter (fun k => ¬p k)) (fun k hk => lt_of_not_ge (Finset.mem_filter.mp hk).2)
  rw [← Finset.sum_filter_add_sum_filter_not s p]
  refine (add_le_add low tail).trans_eq ?_
  rw [← add_div,show (5/2:ℝ) = 3/2+1 by ring,Real.rpow_add_one h0.ne']
  unfold W ordinaryTailConstant
  ring

def rowConstant (d : ℕ) (e b : ℝ) :=
  (1 + (2:ℝ) ^ (2 * b)) * (2 * 2^((d : ℝ)+e) * 6^d) + 2 * (2:ℝ)^d * 6^d

def reflectedCost (T H : ℝ) (v : Mode d → ℝ) (k : Mode d) : ℝ :=
  if 1 + ‖k‖ ≤ H then ‖reflectedMode T (v k)‖ else ‖signedMode T (v k)‖

/-- The line bound is used at each head scale and at a single tail scale. -/
theorem LineControl.weighted {T H B e b : ℝ} {v : Mode d →+ ℝ} {i : Fin d}
    (h : LineControl T v i H B) (hB : 0 ≤ B) (he : 1 ≤ e) (he' : e ≤ 2)
    (hb : 0 ≤ b) (hH : 1 < H) (hlog : (Real.log H) ^ (2 * b) ≤ Real.sqrt H)
    (s : Finset (Mode d)) :
    ∑ k ∈ s, reflectedCost T H v k ^ 2 / fmzWeight e b k ≤
      rowConstant d e b * ((2 * (B + 3*H*(1/(Real.pi*Real.exp 1))^2)) /
        (H ^ (e + 1) * (Real.log H) ^ (2 * b))) := by
  let p := fun k : Mode d => 1 + ‖k‖ ≤ H
  have hh := zero_lt_one.trans hH
  have hl := Real.log_pos hH
  let W := 2 * (B + 3*H*(1/(Real.pi*Real.exp 1))^2)
  have hW : 0 ≤ W := by unfold W; positivity
  have hBW : B ≤ W := by
    unfold W; linarith [show 0 ≤ 3*H*(1/(Real.pi*Real.exp 1))^2 by positivity]
  have hc := dyadic_log_head he hb (by linarith : 1 ≤ 3-e)
    (by positivity : 0 ≤ 6^d * W / H^4) hH hlog
    (fun k => ‖reflectedMode T (v k)‖^2) (fun _ => sq_nonneg _) (by
      intro R hr hrH t ht
      have hr0 := zero_lt_one.trans_le hr
      have hu := Nat.floor_le hr0.le
      have hh1 : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by simpa using hr)
      have hu1 : (1:ℝ) ≤ ⌊R⌋₊ := by exact_mod_cast hh1
      refine (translated_cube_sum _ (fun k => sq_nonneg _) i hr le_rfl
        (by positivity : 0 ≤ W * (R/H)^4) ?_ t ht).trans_eq ?_
      · intro x hx
        refine ((h _ hh1 (hu.trans hrH) x).2 (by
          linarith [Nat.lt_floor_add_one R])).trans ?_
        gcongr
      · rw [Real.rpow_add hr0, Real.rpow_natCast, Real.rpow_sub hr0, Real.rpow_ofNat]
        field_simp) (s.filter p) (fun k hk => (Finset.mem_filter.mp hk).2)
  have ht := dyadic_log_tail he hb (by positivity : 0 ≤ 6^d * W / H) hH
    (fun k => ‖signedMode T (v k)‖^2) (fun _ => sq_nonneg _) (by
      intro R hr t ht
      refine (translated_cube_sum _ (fun k => sq_nonneg _) i hH.le hr hW
        (fun x _ => h.signed (Nat.le_floor (by simpa using hH.le))
          (Nat.floor_le hh.le) x) t ht).trans_eq (by ring))
      (s.filter (fun k => ¬p k)) (fun k hk => lt_of_not_ge (Finset.mem_filter.mp hk).2)
  rw [← Finset.sum_filter_add_sum_filter_not s p]
  refine (add_le_add (le_trans (le_of_eq ?_) hc) (le_trans (le_of_eq ?_) ht)).trans_eq ?_
  · exact Finset.sum_congr rfl fun k hk => by
      rw [reflectedCost, if_pos (show 1 + ‖k‖ ≤ H from (Finset.mem_filter.mp hk).2)]
  · exact Finset.sum_congr rfl fun k hk => by
      rw [reflectedCost, if_neg (show ¬1 + ‖k‖ ≤ H from (Finset.mem_filter.mp hk).2)]
  · unfold rowConstant W
    rw [Real.rpow_sub hh, Real.rpow_ofNat, Real.rpow_add_one hh.ne']
    field_simp

def fejerRate (M e b T : ℝ) :=
  (Real.log T)^2 / ((lineRadius M T) ^ (e + 1) * (Real.log (lineRadius M T)) ^ (2 * b))

theorem log_small_sqrt (b : ℝ) :
    ∀ᶠ H : ℝ in atTop, (Real.log H) ^ (2 * b) ≤ Real.sqrt H := by
  have h := (isLittleO_log_rpow_rpow_atTop (2*b)
    (by norm_num : (0:ℝ) < 1 / 2)).tendsto_div_nhds_zero
  filter_upwards [h.eventually_lt_const zero_lt_one,eventually_gt_atTop (0:ℝ)] with H hH h0
  rw [Real.sqrt_eq_rpow]
  exact ((div_lt_one (by positivity : 0 < H^(1 / 2:ℝ))).mp hH).le

/-- A uniform quadratic dual estimate after the signed contour term
is separated. All real directions are allowed. -/
theorem eventually_reflected_cost (α : Fin d → ℝ) (i : Fin d) (hi : α i ≠ 0)
    {M e b : ℝ} (hM : 1 ≤ M) (hv : ∀ k, |angularHom α k| ≤ M * ‖k‖)
    (he : 1 ≤ e) (he' : e ≤ 2) (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, M * lineRadius M T ≤ Real.log T / 8 ∧
      1 < lineRadius M T ∧ ∀ s : Finset (Mode d),
        ∑ k ∈ s, reflectedCost T (lineRadius M T) (angularHom α) k ^ 2 / fmzWeight e b k ≤
          C * fejerRate M e b T := by
  obtain ⟨B,hB,hc⟩ := eventually_line_control α i hi hM hv
  let c := 1/(Real.pi*Real.exp 1)
  have hf : 0 < rowConstant d e b := by unfold rowConstant; positivity
  refine ⟨rowConstant d e b * (2*(B+3*c^2)),by positivity,?_⟩
  filter_upwards [hc,(lineRadius_tendsto hM).eventually (log_small_sqrt b),
    (lineRadius_tendsto hM).eventually_gt_atTop 1,Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with T h hlog hH hL
  refine ⟨h.2,hH,?_⟩
  intro s
  have hh : lineRadius M T ≤ (Real.log T)^2 := by
    nlinarith only [h.2,hL,sq_nonneg (Real.log T - 1),
      le_mul_of_one_le_left (zero_lt_one.trans hH).le hM]
  have h0 := zero_lt_one.trans hH
  have hl := Real.log_pos hH
  refine (h.1.weighted (by positivity) he he' hb hH hlog s).trans ?_
  have hm : 2*(B*(Real.log T)^2 + 3*lineRadius M T*c^2) ≤ 2*(B+3*c^2)*(Real.log T)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg c)]
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm
    (show 0 ≤ (lineRadius M T) ^ (e + 1) * (Real.log (lineRadius M T)) ^ (2 * b) by positivity))
    hf.le).trans_eq (by unfold fejerRate; ring)

theorem fejerRate_eq {M T e b : ℝ} (hM : 1 ≤ M) (hL : 1 ≤ Real.log T) :
    fejerRate M e b T =
      (2048*M)^2 * ((horizontalLoss T)^2 /
        ((lineRadius M T) ^ (e - 1) * (Real.log (lineRadius M T)) ^ (2 * b))) := by
  have hm := zero_lt_one.trans_le hM
  have hl := zero_lt_one.trans_le hL
  have hg : 0 < horizontalLoss T := by dsimp only [horizontalLoss]; linarith [Real.log_nonneg hL]
  have hh : 0 < lineRadius M T := by
    dsimp only [lineRadius,fejerTilt,effectiveHeight]; positivity
  have hprod : Real.log T = 2048 * M * horizontalLoss T * lineRadius M T := by
    unfold lineRadius fejerTilt effectiveHeight
    field_simp
    ring
  have hpow : (lineRadius M T) ^ (e + 1) = (lineRadius M T) ^ (e - 1) * (lineRadius M T)^2 := by
    rw [show e+1 = e-1+2 by ring, Real.rpow_add hh, Real.rpow_two]
  unfold fejerRate
  rw [hpow,hprod]
  rw [mul_pow,div_eq_mul_inv, mul_inv, mul_inv, div_eq_mul_inv,mul_inv]
  field_simp

theorem eventually_loss_le {M : ℝ} (hM : 1 ≤ M) :
    ∀ᶠ T : ℝ in atTop, horizontalLoss T ≤ 3 * Real.log (lineRadius M T) := by
  have h := (isLittleO_log_rpow_rpow_atTop (1:ℝ) (by norm_num : (0:ℝ)<1 / 2)).tendsto_div_nhds_zero
  have h' := (h.comp Real.tendsto_log_atTop).const_mul (4096*M)
  rw [mul_zero] at h'
  filter_upwards [h'.eventually_lt_const zero_lt_one,Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 2] with T hh hL he
  change 2 ≤ Real.log (Real.log T) at he
  change 4096 * M * (Real.log (Real.log T)^(1:ℝ) / (Real.log T)^(1 / 2:ℝ)) < 1 at hh
  have ht := zero_lt_one.trans_le hL
  rw [Real.rpow_one, ← Real.sqrt_eq_rpow, ← mul_div_assoc, div_lt_one (by positivity)] at hh
  have hm := zero_lt_one.trans_le hM
  have hg : 0 < horizontalLoss T := by dsimp only [horizontalLoss]; linarith
  have hx : Real.sqrt (Real.log T) ≤ lineRadius M T := by
    have hu : 2048 * M * horizontalLoss T ≤ Real.sqrt (Real.log T) := by
      dsimp only [horizontalLoss]
      nlinarith only [hh,mul_le_mul_of_nonneg_left
        (show 1 ≤ Real.log (Real.log T) by linarith) hm.le]
    dsimp only [lineRadius,fejerTilt,effectiveHeight]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg (Real.log T)),
      Real.sq_sqrt ht.le]
  have hlog := Real.log_le_log (by positivity) hx
  rw [Real.log_sqrt ht.le] at hlog
  unfold horizontalLoss
  linarith

theorem fejerRate_zero {M e b : ℝ} (hM : 1 ≤ M) (he : 1 ≤ e) (hb : 0 ≤ b)
    (hs : 1 < e ∨ 1 < b) : Tendsto (fejerRate M e b) atTop (𝓝 0) := by
  let H := lineRadius M
  have hH := lineRadius_tendsto hM
  let A := (2048*M)^2 * 9
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hu : ∀ᶠ T : ℝ in atTop, 0 ≤ fejerRate M e b T ∧
      fejerRate M e b T ≤ A * ((Real.log (H T))^2 /
        ((H T) ^ (e - 1) * (Real.log (H T)) ^ (2 * b))) := by
    filter_upwards [eventually_loss_le hM,Real.tendsto_log_atTop.eventually_ge_atTop 1,
      hH.eventually_gt_atTop 1] with T h hL hh
    have hh0 := zero_lt_one.trans hh
    have hl := Real.log_pos hh
    rw [fejerRate_eq hM hL]
    refine ⟨by positivity,?_⟩
    have hg : 0 ≤ horizontalLoss T := by unfold horizontalLoss; linarith [Real.log_nonneg hL]
    have hmul := pow_le_pow_left₀ hg h 2
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmul
      (by positivity : 0 ≤ (lineRadius M T) ^ (e - 1) * (Real.log (lineRadius M T)) ^ (2 * b)))
      (sq_nonneg (2048*M))).trans_eq (by unfold A H; ring)
  apply squeeze_zero' (hu.mono fun _ h => h.1) (hu.mono fun _ h => h.2)
  rcases hs with h|h
  · have ht := ((isLittleO_log_rpow_rpow_atTop 2 (sub_pos.mpr h)).tendsto_div_nhds_zero.comp
      hH).const_mul A
    rw [mul_zero] at ht
    apply squeeze_zero' _ _ ht
    · filter_upwards [hH.eventually_gt_atTop 1] with T hh
      have hh0 := zero_lt_one.trans hh
      have hl := Real.log_pos hh
      dsimp only [H]; positivity
    filter_upwards [hH.eventually_gt_atTop 1,
      (Real.tendsto_log_atTop.comp hH).eventually_ge_atTop 1] with T hh hl
    change 1 ≤ Real.log (H T) at hl
    have hh0 : 0 < H T := zero_lt_one.trans hh
    simp only [Function.comp_apply,Real.rpow_two]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hl (by linarith)))) hA
  · have ht := ((tendsto_rpow_atTop (by linarith : 0 < 2*b-2)).comp
      (Real.tendsto_log_atTop.comp hH)).inv_tendsto_atTop.const_mul A
    rw [mul_zero] at ht
    apply squeeze_zero' _ _ ht
    · filter_upwards [hH.eventually_gt_atTop 1] with T hh
      have hh0 := zero_lt_one.trans hh
      have hl := Real.log_pos hh
      dsimp only [H]; positivity
    filter_upwards [hH.eventually_gt_atTop 1] with T hh
    have hl : 0 < Real.log (H T) := Real.log_pos hh
    change _ ≤ A * ((Real.log (H T))^(2*b-2))⁻¹
    rw [Real.rpow_sub hl,Real.rpow_two,inv_div]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hh.le (by linarith)))) hA

theorem fejerRate_bounded {M e b : ℝ} (hM : 1 ≤ M) (he : 1 ≤ e) (hb : 0 ≤ b)
    (hs : 1 < e ∨ 1 ≤ b) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, fejerRate M e b T ≤ K := by
  by_cases h : 1 < e ∨ 1 < b
  · exact ⟨1,zero_lt_one, (fejerRate_zero hM he hb h).eventually_le_const zero_lt_one⟩
  push Not at h
  have heq : e = 1 := le_antisymm h.1 he
  have hbq : b = 1 := by rcases hs with h' | h' <;> linarith [h.1,h.2]
  subst e b
  have hm := zero_lt_one.trans_le hM
  refine ⟨(2048*M)^2*9,by positivity,?_⟩
  filter_upwards [eventually_loss_le hM,Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (lineRadius_tendsto hM).eventually_gt_atTop 1] with T h' hL hH
  rw [fejerRate_eq hM hL,sub_self,Real.rpow_zero,one_mul,mul_one,Real.rpow_two]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [div_le_iff₀ (sq_pos_of_pos (Real.log_pos hH))]
  have hg : 0 ≤ horizontalLoss T := by unfold horizontalLoss; linarith [Real.log_nonneg hL]
  nlinarith only [pow_le_pow_left₀ hg h' 2]

theorem fmzWeight_inverse {e b : ℝ} (he : 1 ≤ e) (hb : 0 ≤ b) :
    Summable fun k : Mode d => (fmzWeight e b k)⁻¹ := by
  have h := ActualPrimeTorusFMZ.summable_pi_int_one_add_norm_rpow (ι:=Fin d)
    (-((d : ℝ)+e)) (by simp only [Fintype.card_fin]; linarith)
  apply Summable.of_nonneg_of_le (fun k => (inv_pos.mpr (fmzWeight_pos e b k)).le) _ h
  intro k
  rw [Real.rpow_neg (by positivity)]
  exact inv_anti₀ (by positivity) (fmzWeight_base e hb k)

def fmzDensity (e b : ℝ) (a : Mode d → ℂ) (k : Mode d) :=
  ‖a k‖^2 * fmzWeight e b k

theorem fmz_summable {e b : ℝ} (he : 1 ≤ e) (hb : 0 ≤ b) {a : Mode d → ℂ}
    (ha : Summable (fmzDensity e b a)) : Summable fun k => ‖a k‖ := by
  simpa using summable_norm_mul_of_weighted_energy a (fun _ => 1) (fmzWeight e b)
    (fmzWeight_pos e b) ha (by simpa [one_div] using fmzWeight_inverse (d:=d) he hb)

theorem fmz_dom {e b : ℝ} {a c : Mode d → ℂ} (ha : Summable (fmzDensity e b a))
    (h : ∀ k, ‖c k‖ ≤ ‖a k‖) : Summable (fmzDensity e b c) ∧
    (∑' k, fmzDensity e b c k) ≤ ∑' k, fmzDensity e b a k := by
  have hh (k) : fmzDensity e b c k ≤ fmzDensity e b a k :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h k) 2)
      (fmzWeight_pos e b k).le
  have hs := Summable.of_nonneg_of_le
    (fun k => show 0 ≤ fmzDensity e b c k from
      mul_nonneg (sq_nonneg _) (fmzWeight_pos e b k).le) hh ha
  exact ⟨hs,hs.tsum_le_tsum hh ha⟩

/-- Separate a pointwise majorant from a line-averaged one. This estimate
is simultaneous in the phase and support of the coefficients. -/
theorem finite_dual_error {T e b Q : ℝ} (hT : 0 < T) (he : 1 ≤ e) (hb : 0 ≤ b)
    (v : Mode d → ℝ) (a : Mode d → ℂ) (ha : Summable (fmzDensity e b a))
    (Z : Mode d → ℝ) (hZ : ∀ k, 0 ≤ Z k) (hs : Summable fun k => ‖a k‖ * Z k)
    (f : Mode d → ℝ)
    (hf : ∀ k, 0 ≤ f k)
    (hmode : ∀ k, ‖a k‖ * ‖signedMode T (v k)‖ ≤ ‖a k‖ * Z k + ‖a k‖ * f k)
    (hQ : ∀ s : Finset (Mode d), ∑ k ∈ s, (f k)^2 / fmzWeight e b k ≤ Q) :
    ‖signedError T v a‖ ≤ (∑' k, ‖a k‖ * Z k) +
      Real.sqrt (∑' k, fmzDensity e b a k) * Real.sqrt Q := by
  have ha' := fmz_summable he hb ha
  rw [signedError_eq_tsum hT v a ha']
  refine (tsum_of_norm_bounded (summable_signed_residual v a ha' hT).hasSum
    (fun k => (norm_mul _ _).le)).trans ?_
  apply Real.tsum_le_of_sum_le (fun k => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro s
  refine (Finset.sum_le_sum (fun k _ => hmode k)).trans ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add (hs.sum_le_tsum s (fun k _ => mul_nonneg (norm_nonneg _) (hZ k)))
    ((weighted_finset_bound s (fun k => ‖a k‖) f (fmzWeight e b) (fmzWeight_pos e b)
      (fun k _ => mul_nonneg (norm_nonneg _) (hf k))).trans (mul_le_mul
      (Real.sqrt_le_sqrt (ha.sum_le_tsum s (fun k _ =>
        mul_nonneg (sq_nonneg _) (fmzWeight_pos e b k).le)))
      (Real.sqrt_le_sqrt (hQ s)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

def baseSize (p : Fin d → ℕ) := 1 + ∑ j, Real.log (p j : ℝ)

theorem baseSize_one (p : Fin d → ℕ) (hp : ∀ j, 0 < p j) : 1 ≤ baseSize p :=
  le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => Real.log_nonneg (by exact_mod_cast hp j)))

private theorem prime_reflected_cost (p : Fin d → ℕ) (hp : ∀ j, 0 < p j)
    {i : Fin d} (hi : 1 < p i) {e b : ℝ} (he : 1 ≤ e) (he' : e ≤ 2) (hb : 0 ≤ b) :
    ∃ C G : ℝ, 0 < C ∧ 0 < G ∧ ∀ᶠ T : ℝ in atTop,
      (∀ k, ‖signedMode T (primeHom p k)‖ ≤ G / Real.log T +
        reflectedCost T (lineRadius (baseSize p) T) (primeHom p) k) ∧
      ∀ s : Finset (Mode d),
        ∑ k ∈ s, reflectedCost T (lineRadius (baseSize p) T) (primeHom p) k ^ 2 /
          fmzWeight e b k ≤ C * fejerRate (baseSize p) e b T := by
  let M := baseSize p
  let α := fun i => Real.log (p i : ℝ) / (2 * Real.pi)
  have hi' : α i ≠ 0 := (div_pos (Real.log_pos (by exact_mod_cast hi)) (by positivity)).ne'
  have hm : (∑ j, Real.log (p j : ℝ)) ≤ M := by dsimp only [M,baseSize]; linarith
  obtain ⟨C,hC,hc⟩ := eventually_reflected_cost α i hi' (baseSize_one p hp)
    (prime_frequency_bound p hp hm) he he' hb
  obtain ⟨G,hG,hg⟩ := eventually_prime_landau_band p hp
  refine ⟨C,G,hC,hG,?_⟩
  filter_upwards [hc,hg,Real.tendsto_log_atTop.eventually_gt_atTop 0] with T h hland hL
  refine ⟨?_,h.2.2⟩
  intro k
  unfold reflectedCost
  split_ifs with hk
  · have hr : (∑ j, Real.log (p j : ℝ)) * ‖k‖ ≤ Real.log T / 8 :=
      (mul_le_mul hm (show ‖k‖ ≤ lineRadius M T by change 1 + ‖k‖ ≤ lineRadius M T at hk; linarith)
        (norm_nonneg k) (zero_le_one.trans (baseSize_one p hp))).trans h.1
    rw [signedMode_eq_landau_sub]
    exact (norm_sub_le _ _).trans (add_le_add (hland k hr) le_rfl)
  exact le_add_of_nonneg_left (by positivity)

/-- Uniform signed estimate, with no density hypothesis, no distinctness
condition on the bases and no restriction on integer relations. -/
theorem prime_fejer_estimate (p : Fin d → ℕ) (hp : ∀ j, 0 < p j)
    {e b : ℝ} (he : 1 ≤ e) (he' : e ≤ 2) (hb : 0 ≤ b) :
    ∃ C G : ℝ, 0 < C ∧ 0 < G ∧ ∀ᶠ T : ℝ in atTop, ∀ a : Mode d → ℂ,
      Summable (fmzDensity e b a) →
      ‖signedError T (primeHom p) a‖ ≤ Real.sqrt (∑' k, fmzDensity e b a k) *
        (G / Real.log T + Real.sqrt (C * fejerRate (baseSize p) e b T)) := by
  classical
  by_cases ha : ∃ i, 1 < p i
  · obtain ⟨i,hi⟩ := ha
    obtain ⟨C,G,hC,hG,h⟩ := prime_reflected_cost p hp hi he he' hb
    let D := Real.sqrt (∑' k : Mode d, (fmzWeight e b k)⁻¹)
    have hd : 0 ≤ D := Real.sqrt_nonneg _
    refine ⟨C,(1+D)*G,hC,by positivity,?_⟩
    filter_upwards [h,eventually_gt_atTop (0:ℝ),Real.tendsto_log_atTop.eventually_gt_atTop 0]
      with T hT ht hl a hsum
    have hs := fmz_summable he hb hsum
    let f := reflectedCost T (lineRadius (baseSize p) T) (primeHom p)
    have hf k : 0 ≤ f k := by unfold f reflectedCost; split <;> positivity
    have h' := finite_dual_error ht he hb (primeHom p) a hsum (fun _ => G / Real.log T)
      (fun _ => by positivity) (hs.mul_right _) f hf (fun k => by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (hT.1 k) (norm_nonneg _)) hT.2
    rw [tsum_mul_right] at h'
    have hnorm : (∑' k, ‖a k‖) ≤ Real.sqrt (∑' k, fmzDensity e b a k) * D := by
      simpa only [mul_one,one_pow,one_div,D,fmzDensity] using
        weighted_tsum_bound (fun k => ‖a k‖) (fun _ => 1) (fmzWeight e b)
          (fmzWeight_pos e b) (fun _ => by positivity) hsum
          (by simpa [one_div] using fmzWeight_inverse (d:=d) he hb)
    refine h'.trans ?_
    rw [mul_add]
    apply add_le_add _ le_rfl
    refine (mul_le_mul_of_nonneg_right hnorm (by positivity : 0 ≤ G / Real.log T)).trans ?_
    rw [mul_assoc, ← mul_div_assoc]
    gcongr
    linarith
  · have hone (i) : p i = 1 := by have := hp i; have := not_lt.mp (not_exists.mp ha i); omega
    refine ⟨1,1,zero_lt_one,zero_lt_one,?_⟩
    filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0] with T ht a _
    rw [signedError_all_one p hone,norm_zero]
    positivity

/-- Operator norm convergence for e = 2s > 1, also for e = 1 and b > 1. -/
theorem prime_fejer_unit_ball (p : Fin d → ℕ) (hp : ∀ i, 0 < p i)
    {e b : ℝ} (he : 1 ≤ e) (he' : e ≤ 2) (hb : 0 ≤ b) (hs : 1 < e ∨ 1 < b) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ a : Mode d → ℂ,
      Summable (fmzDensity e b a) → (∑' k, fmzDensity e b a k) ≤ 1 →
      ‖signedError T (primeHom p) a‖ < ε := by
  obtain ⟨C,G,_,hG,h⟩ := prime_fejer_estimate p hp he he' hb
  have h1 : Tendsto (fun T : ℝ => G / Real.log T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h2 := ((fejerRate_zero (baseSize_one p hp) he hb hs).const_mul C).sqrt
  rw [mul_zero,Real.sqrt_zero] at h2
  have ht := h1.add h2
  rw [add_zero] at ht
  intro ε hε
  filter_upwards [h,ht.eventually_lt_const hε,Real.tendsto_log_atTop.eventually_gt_atTop 0]
    with T hT hεT hL a ha ha'
  exact lt_of_le_of_lt ((hT a ha).trans
    (mul_le_of_le_one_left (by positivity) (by simpa using Real.sqrt_le_sqrt ha'))) hεT

/-- In particular a *single* bound works simultaneously for all b ≥ 0
at the requested order 3/4. -/
theorem prime_three_quarters_ball (p : Fin d → ℕ) (hp : ∀ i, 0 < p i) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ b : ℝ, 0 ≤ b → ∀ a : Mode d → ℂ,
      Summable (fmzDensity (3/2) b a) → (∑' k, fmzDensity (3/2) b a k) ≤ 1 →
      ‖signedError T (primeHom p) a‖ < ε := by
  intro ε hε
  filter_upwards [prime_fejer_unit_ball p hp (by norm_num : (1:ℝ) ≤ 3/2)
    (by norm_num) (le_refl 0) (Or.inl (by norm_num)) ε hε] with T ht b hb a ha hu
  have h (k) : fmzDensity (3/2) 0 a k ≤ fmzDensity (3/2) b a k := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    simpa [fmzWeight] using fmzWeight_base (3/2) hb k
  have hs := Summable.of_nonneg_of_le (fun k => show 0 ≤ fmzDensity (3/2) 0 a k from
    mul_nonneg (sq_nonneg _) (fmzWeight_pos _ _ _).le) h ha
  exact ht a hs ((hs.tsum_le_tsum h ha).trans hu)

/-- Even a negative fixed logarithmic exponent is harmless after an arbitrarily
small change in the polynomial exponent. The constant is uniform for b ≥ b₀. -/
theorem fmz_log_embedding {e q : ℝ} (hq : q < e) (b₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ, b₀ ≤ b → ∀ k : Mode d,
      fmzWeight q 0 k ≤ C * fmzWeight e b k := by
  let m := max 0 (-(2*b₀))
  let g := e-q
  have hg : 0 < g := by unfold g; linarith
  have hm : 0 ≤ m := le_max_left ..
  have hlog := (isLittleO_log_rpow_rpow_atTop m hg).tendsto_div_nhds_zero
  obtain ⟨A,hA⟩ := eventually_atTop.1 (hlog.eventually_lt_const zero_lt_one)
  let B := max 3 A
  have hB : 1 < B := lt_of_lt_of_le (by norm_num) (le_max_left ..)
  let C := (Real.log B)^m + (3:ℝ)^g
  have hC : 0 < C := by have := Real.log_pos hB; unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro b hb k
  let r := 1 + ‖k‖
  have hr : 1 ≤ r := by unfold r; simp
  have hr0 := zero_lt_one.trans_le hr
  have hl : 1 ≤ Real.log (2+r) :=
    (show 1 ≤ Real.log 3 by linarith [Real.log_three_gt_d9]).trans
      (Real.log_le_log (by norm_num) (by linarith))
  have hl0 := zero_lt_one.trans_le hl
  have hpow : (Real.log (2+r))^(-(2*b)) ≤ C * r^g := by
    refine le_trans (Real.rpow_le_rpow_of_exponent_le hl
      (show -(2*b) ≤ m from le_trans (by linarith : -(2*b) ≤ -(2*b₀)) (le_max_right ..))) ?_
    by_cases ha : A ≤ 2+r
    · have h := (div_lt_one (by positivity : 0 < (2+r)^g)).mp (hA _ ha)
      refine (h.le.trans (Real.rpow_le_rpow (by positivity) (by linarith : 2+r ≤ 3*r) hg.le)).trans ?_
      rw [Real.mul_rpow (by norm_num) hr0.le]
      have := Real.log_pos hB
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
    · have h := Real.log_le_log (by positivity : 0 < 2+r)
        ((le_of_not_ge ha).trans (le_max_right 3 A))
      refine (Real.rpow_le_rpow hl0.le h hm).trans ?_
      exact (le_add_of_nonneg_right (by positivity : 0 ≤ (3:ℝ)^g)).trans
        (le_mul_of_one_le_right hC.le (Real.one_le_rpow hr hg.le))
  rw [Real.rpow_neg hl0.le, ← one_div, div_le_iff₀ (by positivity)] at hpow
  have hq' : r^((d : ℝ)+e) = r^((d : ℝ)+q) * r^g := by
    rw [← Real.rpow_add hr0, show (d : ℝ)+q+g = (d : ℝ)+e by dsimp [g]; ring]
  change r^((d : ℝ)+q) * (Real.log (2+r))^(2*0:ℝ) ≤ C * (r^((d : ℝ)+e) * (Real.log (2+r)) ^ (2 * b))
  rw [mul_zero, Real.rpow_zero,hq']
  exact (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ r^((d : ℝ)+q))).trans_eq (by ring)

/-- A single operator norm estimate for every logarithmic exponent
above a given real floor at fixed e > 1. -/
theorem prime_fejer_log_floor_ball (p : Fin d → ℕ) (hp : ∀ i, 0 < p i)
    {e : ℝ} (he : 1 < e) (b₀ : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ b : ℝ, b₀ ≤ b → ∀ a : Mode d → ℂ,
      Summable (fmzDensity e b a) → (∑' k, fmzDensity e b a k) ≤ 1 →
      ‖signedError T (primeHom p) a‖ < ε := by
  let q := min 2 ((1+e)/2)
  have hq : 1 < q := lt_min (by norm_num) (by linarith)
  have hq' : q < e := lt_of_le_of_lt (min_le_right ..) (by linarith)
  obtain ⟨A,hA,hbound⟩ := fmz_log_embedding (d:=d) hq' b₀
  obtain ⟨C,G,_,hG,h⟩ := prime_fejer_estimate p hp hq.le (min_le_left ..) (le_refl 0)
  have h1 : Tendsto (fun T : ℝ => G / Real.log T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h2 := ((fejerRate_zero (baseSize_one p hp) hq.le (le_refl 0) (Or.inl hq)).const_mul C).sqrt
  have ht := (h1.add h2).const_mul (Real.sqrt A)
  rw [mul_zero,Real.sqrt_zero,add_zero,mul_zero] at ht
  intro ε hε
  filter_upwards [h,ht.eventually_lt_const hε,Real.tendsto_log_atTop.eventually_gt_atTop 0]
    with T hT hεT hL b hb a ha ha'
  have hle (k) : fmzDensity q 0 a k ≤ A * fmzDensity e b a k :=
    (mul_le_mul_of_nonneg_left (hbound b hb k) (sq_nonneg ‖a k‖)).trans_eq
      (by unfold fmzDensity; ring)
  have hu := ha.mul_left A
  have hs := Summable.of_nonneg_of_le (fun k => show 0 ≤ fmzDensity q 0 a k from
    mul_nonneg (sq_nonneg _) (fmzWeight_pos _ _ _).le) hle hu
  have he' := hs.tsum_le_tsum hle hu
  rw [tsum_mul_left] at he'
  exact lt_of_le_of_lt ((hT a hs).trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (he'.trans (mul_le_of_le_one_right hA.le ha'))) (by positivity))) hεT

/-- Density argument allowing independent moving phases and supports.
Only the large entries of the residual can consume any of the bounded
dual budget. Their dominating energy tends to zero. -/
theorem fmz_moving_of_bounded_cost {e b : ℝ} (he : 1 ≤ e) (hb : 0 ≤ b)
    (v : Mode d → ℝ) {a : Mode d → ℂ} (ha : Summable (fmzDensity e b a))
    (c : ℝ → Mode d → ℂ) (hc : ∀ T k, ‖c T k‖ ≤ ‖a k‖)
    (f : ℝ → Mode d → ℝ) (hf : ∀ T k, 0 ≤ f T k)
    {U Q : ℝ} (hu : 0 < U)
    (hbound : ∀ᶠ T : ℝ in atTop,
      (∀ k, c T k ≠ 0 → ‖signedMode T (v k)‖ ≤ U + f T k) ∧
      (∀ s : Finset (Mode d), ∑ k ∈ s, f T k ^ 2 / fmzWeight e b k ≤ Q)) :
    Tendsto (fun T => signedError T v (c T)) atTop (𝓝 0) := by
  classical
  let z := fun T k => ‖signedMode T (v k)‖
  let r := fun T k => if U < z T k then ‖a k‖ else 0
  let E := fun T k => r T k ^ 2 * fmzWeight e b k
  have hE T k : 0 ≤ E T k := mul_nonneg (sq_nonneg _) (fmzWeight_pos _ _ _).le
  have hdom T k : ‖E T k‖ ≤ fmzDensity e b a k := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hE T k)]
    dsimp only [E,r,fmzDensity]
    split_ifs
    · exact le_rfl
    · simpa using mul_nonneg (sq_nonneg ‖a k‖) (fmzWeight_pos e b k).le
  have hx (k) : Tendsto (fun T => E T k) atTop (𝓝 0) := by
    have hz : Tendsto (fun T => z T k) atTop (𝓝 0) := by
      simpa [z,signedMode] using ((ordinateMode_limit (v k)).sub_const (mainMode (v k))).norm
    apply tendsto_const_nhds.congr'
    filter_upwards [hz.eventually_lt_const hu] with T h
    simp [E,r,not_lt.mpr h.le]
  have hlim : Tendsto (fun T => ∑' k, E T k) atTop (𝓝 0) := by
    simpa using tendsto_tsum_of_dominated_convergence ha hx (Eventually.of_forall hdom)
  have hsum := fmz_summable he hb ha
  have ht := (clippedMass_tendsto_zero a v hsum hu.le).add (hlim.sqrt.mul_const (Real.sqrt Q))
  rw [Real.sqrt_zero,zero_mul,add_zero] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [hbound,eventually_gt_atTop (0:ℝ)] with T h hT
  have hs := fmz_summable he hb (fmz_dom ha (hc T)).1
  rw [signedError_eq_tsum hT v (c T) hs]
  refine (tsum_of_norm_bounded (summable_signed_residual v (c T) hs hT).hasSum
    (fun k => (norm_mul _ _).le)).trans ?_
  apply Real.tsum_le_of_sum_le (fun k => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro s
  have hz (k) : 0 ≤ min (z T k) U := le_min (norm_nonneg _) hu.le
  have hr (k) : 0 ≤ r T k := by unfold r; split <;> positivity
  have hp (k) : ‖c T k‖ * z T k ≤ ‖a k‖ * min (z T k) U + r T k * f T k := by
    by_cases hk : c T k = 0
    · rw [hk,norm_zero,zero_mul]
      exact add_nonneg (mul_nonneg (norm_nonneg _) (hz k)) (mul_nonneg (hr k) (hf T k))
    refine (mul_le_mul_of_nonneg_right (hc T k) (norm_nonneg _)).trans ?_
    dsimp only [r]
    split_ifs with h'
    · rw [min_eq_right h'.le, ← mul_add]
      exact mul_le_mul_of_nonneg_left (h.1 k hk) (norm_nonneg _)
    rw [min_eq_left (le_of_not_gt h'), zero_mul, add_zero]
  have hclip : Summable fun k => ‖a k‖ * min (z T k) U := by
    apply (hsum.mul_right U).of_norm_bounded
    intro k
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (hz k))]
    exact mul_le_mul_of_nonneg_left (min_le_right ..) (norm_nonneg _)
  refine (Finset.sum_le_sum (fun k _ => hp k)).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add (hclip.sum_le_tsum s (fun k _ => mul_nonneg (norm_nonneg _) (hz k))) ?_
  have hEs : Summable (E T) := ha.of_norm_bounded (hdom T)
  exact (weighted_finset_bound s (r T) (f T) (fmzWeight e b) (fmzWeight_pos e b)
    (fun k _ => mul_nonneg (hr k) (hf T k))).trans (mul_le_mul
    (Real.sqrt_le_sqrt (hEs.sum_le_tsum s (fun k _ => hE T k)))
    (Real.sqrt_le_sqrt (h.2 s)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Includes the new lower boundary e = b = 1. No convergence of the
moving coefficients is required for convergence of the signed error. -/
theorem prime_fejer_moving (p : Fin d → ℕ) (hp : ∀ i, 0 < p i)
    {e b : ℝ} (he : 1 ≤ e) (he' : e ≤ 2) (hb : 0 ≤ b) (hs : 1 < e ∨ 1 ≤ b)
    {a : Mode d → ℂ} (ha : Summable (fmzDensity e b a))
    (c : ℝ → Mode d → ℂ) (hc : ∀ T k, ‖c T k‖ ≤ ‖a k‖) :
    Tendsto (fun T => signedError T (primeHom p) (c T)) atTop (𝓝 0) := by
  classical
  by_cases hactive : ∃ i, 1 < p i
  · obtain ⟨i,hi⟩ := hactive
    obtain ⟨C,G,hC,hG,h⟩ := prime_reflected_cost p hp hi he he' hb
    obtain ⟨K,_,hK⟩ := fejerRate_bounded (baseSize_one p hp) he hb hs
    refine fmz_moving_of_bounded_cost he hb (primeHom p) ha c hc
      (fun T => reflectedCost T (lineRadius (baseSize p) T) (primeHom p))
      (fun T k => by unfold reflectedCost; split <;> positivity) (Q:=C*K) hG ?_
    filter_upwards [h,hK,Real.tendsto_log_atTop.eventually_ge_atTop 1] with T ht hk hl
    exact ⟨fun k _ => (ht.1 k).trans (add_le_add (div_le_self hG.le hl) le_rfl),
      fun s => (ht.2 s).trans (mul_le_mul_of_nonneg_left hk hC.le)⟩
  · have hone (i) : p i = 1 := by have := hp i; have := not_lt.mp (not_exists.mp hactive i); omega
    simp only [signedError_all_one p hone]
    exact tendsto_const_nhds

theorem prime_fejer_limit (p : Fin d → ℕ) (hp : ∀ i, 0 < p i)
    {e b : ℝ} (he : 1 ≤ e) (he' : e ≤ 2) (hb : 0 ≤ b) (hs : 1 < e ∨ 1 ≤ b)
    (a : Mode d → ℂ) (ha : Summable (fmzDensity e b a)) :
    Tendsto (fun T : ℝ => ActualZeroOrdinate.sum T (fun ρ =>
      centeredOrbitTest a (primeHom p) ρ.im) / (T : ℂ))
      atTop (𝓝 (∑' k, a k * mainMode (primeHom p k))) :=
  tendsto_sub_nhds_zero_iff.mp (prime_fejer_moving p hp he he' hb hs ha
    (fun _ => a) (fun _ _ => le_rfl))

theorem eventually_fejer_outside {M : ℝ} (hM : 1 ≤ M) (v : Mode d → ℝ)
    (hv : ∀ k, |v k| ≤ M * ‖k‖) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ T : ℝ in atTop, M * lineRadius M T ≤ Real.log T / 8 →
      ∀ k, ¬ (0 < |v k| ∧ |v k| ≤ Real.exp (-(Real.log T / 4))) →
      ‖signedMode T (v k)‖ ≤ U + reflectedCost T (lineRadius M T) v k := by
  obtain ⟨C,hC,hland⟩ := realLandauBand_unconditional
  let U := C + 1 / (Real.pi * Real.exp 1)
  have hu : 0 < U := by unfold U; positivity
  refine ⟨U,hu,?_⟩
  filter_upwards [hland] with T hl ht k hne
  unfold reflectedCost
  split_ifs with hr
  · by_cases h0 : v k = 0
    · rw [h0]
      have hzero : signedMode T 0 = 0 := by simp [signedMode,ordinateMode,mainMode,orient]
      rw [hzero,norm_zero]
      positivity
    have hlo : Real.exp (-(Real.log T) / 4) ≤ |v k| := by
      rw [neg_div]
      exact le_of_not_ge fun hh => hne ⟨abs_pos.mpr h0,hh⟩
    have hhi : |v k| ≤ Real.log T / 8 := (hv k).trans
      ((mul_le_mul_of_nonneg_left (by linarith : ‖k‖ ≤ lineRadius M T)
        (zero_le_one.trans hM)).trans ht)
    have hpos := hl |v k| hlo hhi
    have hupper : ‖landauSum T (v k) / (T:ℂ)‖ ≤ C := by
      by_cases hx : 0 ≤ v k
      · simpa only [abs_of_nonneg hx] using hpos
      rw [abs_of_neg (lt_of_not_ge hx),landauSum_neg,norm_div,norm_star] at hpos
      simpa only [norm_div] using hpos
    rw [signedMode_eq_landau_sub,centeredLandauMode,if_neg h0]
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add hupper (norm_mainMode_le _))) le_rfl)
  exact le_add_of_nonneg_left hu.le

theorem fejer_off_window (α : Fin d → ℝ)
    {e b : ℝ} (he : 1 ≤ e) (he' : e ≤ 2) (hb : 0 ≤ b) (hs : 1 < e ∨ 1 ≤ b)
    {a : Mode d → ℂ} (ha : Summable (fmzDensity e b a))
    (c : ℝ → Mode d → ℂ) (hc : ∀ T k, ‖c T k‖ ≤ ‖a k‖)
    (hz : ∀ T k, 0 < |angularFrequency α k| →
      |angularFrequency α k| ≤ Real.exp (-(Real.log T / 4)) → c T k = 0) :
    Tendsto (fun T => signedError T (angularFrequency α) (c T)) atTop (𝓝 0) := by
  classical
  by_cases hα : ∃ i, α i ≠ 0
  · obtain ⟨i,hi⟩ := hα
    let v := angularHom α
    let M := 1 + (2 * Real.pi) * ∑ j, |α j|
    have hM : 1 ≤ M := le_add_of_nonneg_right (by positivity)
    have hv (k : Mode d) : |v k| ≤ M * ‖k‖ :=
      (angularFrequency_bound α k).trans (mul_le_mul_of_nonneg_right
        (by unfold M; linarith) (norm_nonneg k))
    obtain ⟨B,hB,h⟩ := eventually_reflected_cost α i hi hM hv he he' hb
    obtain ⟨K,_,hK⟩ := fejerRate_bounded hM he hb hs
    obtain ⟨U,hu,hland⟩ := eventually_fejer_outside hM v hv
    refine fmz_moving_of_bounded_cost he hb v ha c hc
      (fun T => reflectedCost T (lineRadius M T) v)
      (fun T k => by unfold reflectedCost; split <;> positivity) (Q:=B*K) hu ?_
    filter_upwards [h,hK,hland] with T ht hk hl
    refine ⟨?_,fun s => (ht.2.2 s).trans (mul_le_mul_of_nonneg_left hk hB.le)⟩
    intro k hne
    exact hl ht.1 k fun h => hne (hz T k h.1 h.2)
  · have hzero : ∀ i, α i = 0 := by simpa only [not_exists, not_not] using hα
    have hv (k : Mode d) : angularFrequency α k = 0 := by simp [angularFrequency,hzero]
    simp [signedError, hv, centeredOrbitTest, mainMode, orient, ActualZeroOrdinate.sum]

/-- info: 'RiemannResearch.Analysis.GeneralFrequencyFMZ.prime_fejer_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prime_fejer_estimate

/-- info: 'RiemannResearch.Analysis.GeneralFrequencyFMZ.prime_three_quarters_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prime_three_quarters_ball

/-- info: 'RiemannResearch.Analysis.GeneralFrequencyFMZ.prime_fejer_log_floor_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prime_fejer_log_floor_ball

/-- info: 'RiemannResearch.Analysis.GeneralFrequencyFMZ.prime_fejer_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prime_fejer_limit

/-- info: 'RiemannResearch.Analysis.GeneralFrequencyFMZ.fejer_off_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fejer_off_window

end RiemannResearch.Analysis.GeneralFrequencyFMZ
