import RiemannResearch.Analysis.FZCappedResonance
import RiemannResearch.Analysis.BandGamma
import RiemannResearch.Analysis.TentFourierInversion
import RiemannResearch.Analysis.TentFourierIntegral
import RiemannResearch.Analysis.MarkedFourierTail
import RiemannResearch.RH.WeilExplicitFormula.Chebyshev
import Mathlib.Tactic

/-!
# Disjoint cells for the lower Landau estimate

Put a cell around each log n / log T, even at zero Mangoldt coefficient.
A quarter-unit margin in the original integer variable guarantees that
the FMZ selector is forced on every contributing cell. The clipped
squared sinc has asymptotically its full mass when r < 1.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology ArithmeticFunction
namespace RiemannResearch.Analysis.AnnularPairs
open MontgomeryPrimeTrace MarkedFourierTail TentFourierIntegral TentFourierInversion

def cellWidth (T r : ℝ) := 1 / (4 * T^r * Real.log T)
def cellCenter (T : ℝ) (n : ℕ) := Real.log n / Real.log T
def captured (v : ℝ) := ∫ x in (-v)..v, tentTransform 1 x

theorem captured_limit : Tendsto captured atTop (𝓝 1) := by
  have hi : Integrable (tentTransform 1) := (tentTransform_integrable_complex 1).re
  have hm : (∫ x : ℝ, tentTransform 1 x) = 1 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal (μ := volume) (f := tentTransform 1)]
    simpa [tent] using integral_tentTransform_phase 1 zero_le_one 0
  have h := intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  rw [hm] at h
  exact h

theorem captured_rescale {D : ℝ} (hd : 0 < D) (w : ℝ) :
    (∫ x in (-w)..w, tentTransform D x) = D * captured (D*w) := by
  have he (x : ℝ) : tentTransform D x = D^2 * tentTransform 1 (D*x) := by
    rw [flatTent_eq_sinc,flatTent_eq_sinc]
    simp only [one_pow,mul_one,one_mul,mul_assoc]
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (tentTransform 1) hd.ne',mul_neg,
    smul_eq_mul,captured]
  field_simp

theorem captured_cell_limit {r : ℝ} (hr : r < 1) :
    Tendsto (fun T => captured (flatBandMass T * cellWidth T r)) atTop (𝓝 1) := by
  suffices h : Tendsto (fun T => flatBandMass T * cellWidth T r) atTop atTop from
    captured_limit.comp h
  have h := (tendsto_rpow_atTop (sub_pos.mpr hr)).atTop_div_const
    (by positivity : 0 < 8*Real.pi)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
  have hl := Real.log_pos ht
  have hp := zero_lt_one.trans ht
  rw [flatBandMass,cellWidth,Real.rpow_sub hp,Real.rpow_one]
  field_simp
  norm_num

theorem captured_center_limit :
    Tendsto (fun T => captured (flatBandMass T * centerRadius T)) atTop (𝓝 1) := by
  suffices h : Tendsto (fun T => flatBandMass T * centerRadius T) atTop atTop from
    captured_limit.comp h
  refine tendsto_atTop_mono' atTop ?_
    (Real.tendsto_log_atTop.atTop_div_const (by positivity : 0 < 8*Real.pi))
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
  have hl := Real.log_pos ht
  have hp := zero_lt_one.trans ht
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ Real.log T / 2)
    (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp (Real.log T/2))) 2
  rw [sq (Real.exp _),← Real.exp_add,add_halves,Real.exp_log hp] at hs
  rw [flatBandMass,centerRadius]
  field_simp
  nlinarith

theorem cellWidth_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun T => cellWidth T r) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (((tendsto_rpow_atTop hr).const_mul_atTop
    (by norm_num : (0:ℝ) < 4)).atTop_mul_atTop₀ Real.tendsto_log_atTop)

private theorem exp_difference {x y b : ℝ} (hx : x ≤ b) (hy : y ≤ b) :
    |Real.exp x - Real.exp y| ≤ Real.exp b * |x-y| := by
  have h (a c : ℝ) (ha : a ≤ b) : Real.exp a - Real.exp c ≤ Real.exp b * |a-c| := by
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (c-a)) (Real.exp_pos a).le
    rw [← Real.exp_add,show a+(c-a)=c by ring] at hh
    have hp := mul_le_mul_of_nonneg_left (le_abs_self (a-c)) (Real.exp_pos a).le
    linarith only [hh,hp,mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) (abs_nonneg (a-c))]
  rw [abs_le]
  have hv := h y x hy
  rw [abs_sub_comm] at hv
  exact ⟨by linarith only [hv],h x y hx⟩

theorem cell_near {T r x : ℝ} {n : ℕ} (ht : 1 < T) (hn : 0 < n)
    (hnr : cellCenter T n ≤ r) (hxr : x ≤ r)
    (hx : |x - cellCenter T n| ≤ cellWidth T r) :
    |Real.exp (x * Real.log T) - (n:ℝ)| < 1/2 := by
  have hl := Real.log_pos ht
  have hp := zero_lt_one.trans ht
  have h := exp_difference (mul_le_mul_of_nonneg_right hxr hl.le)
    (mul_le_mul_of_nonneg_right hnr hl.le)
  rw [← sub_mul,abs_mul,abs_of_pos hl] at h
  have he : Real.exp (cellCenter T n * Real.log T) = (n:ℝ) := by
    rw [cellCenter,div_mul_cancel₀ _ hl.ne',Real.exp_log (by positivity)]
  rw [he,mul_comm r,← Real.rpow_def_of_pos hp] at h
  refine h.trans_lt ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx hl.le)
    (by positivity : 0 ≤ T^r)).trans_lt ?_)
  rw [cellWidth]
  field_simp
  norm_num

theorem cell_range {T r b : ℝ} {n : ℕ} (ht : 1 < T) (hL : 4 ≤ Real.log T)
    (hr : 0 < r) (hw : cellWidth T r ≤ r - b) (hn : 1 < n) (hn' : n ≤ ⌊T ^ b⌋₊) :
    centerRadius T ≤ cellCenter T n - cellWidth T r ∧ cellCenter T n ≤ b ∧
    cellCenter T n + cellWidth T r ≤ r := by
  have hl := Real.log_pos ht
  have hp := zero_lt_one.trans ht
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
  have hu := Real.log_le_log hn0 ((Nat.le_floor_iff (by positivity)).mp hn')
  rw [Real.log_rpow hp] at hu
  have hu' : cellCenter T n ≤ b := (div_le_iff₀ hl).mpr hu
  have hc : centerRadius T * Real.log T ≤ 1/4 := by
    rw [centerRadius]
    field_simp
    linarith
  have hδ : cellWidth T r * Real.log T ≤ 1/4 := by
    rw [cellWidth]
    field_simp
    linarith [Real.one_le_rpow ht.le hr.le]
  have hlog : (1:ℝ)/2 ≤ Real.log n := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at hh
    exact hh.trans (Real.log_le_log (by norm_num)
      (by exact_mod_cast (show 2 ≤ n from hn) : (2:ℝ) ≤ n))
  refine ⟨?_,hu',by linarith⟩
  rw [le_sub_iff_add_le,cellCenter,le_div_iff₀ hl,add_mul]
  linarith only [hc,hδ,hlog]

theorem cell_order {T r : ℝ} {m n : ℕ} (ht : 1 < T) (hm : 0 < m) (hmn : m < n)
    (hn : cellCenter T n ≤ r) :
    cellCenter T m + cellWidth T r ≤ cellCenter T n - cellWidth T r := by
  have hl := Real.log_pos ht
  have hp := zero_lt_one.trans ht
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hmn' : (m:ℝ) < n := by exact_mod_cast hmn
  have hgap : (1:ℝ) ≤ (n:ℝ) - m := by
    have h' : (m:ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hmn
    linarith
  have hc : cellCenter T m ≤ cellCenter T n :=
    div_le_div_of_nonneg_right (Real.log_le_log hm' hmn'.le) hl.le
  have hd : 0 < cellWidth T r := by unfold cellWidth; positivity
  by_contra! h
  let x := (cellCenter T m + cellCenter T n)/2
  have hx : x ≤ r := by unfold x; linarith
  have h₁ := cell_near ht hm (hc.trans hn) hx (by rw [abs_le]; unfold x; constructor <;> linarith)
  have h₂ := cell_near ht (hm.trans hmn) hn hx (by rw [abs_le]; unfold x; constructor <;> linarith)
  linarith only [hgap,(abs_lt.mp h₁).2,(abs_lt.mp h₂).1]

def logTentCoeff (T b : ℝ) (n : ℕ) :=
  (b-cellCenter T n) * ((Λ n:ℝ)^2 / ((n:ℝ) * Real.log T^2))

def coeffTotal (T b : ℝ) := ∑ n ∈ Finset.Ioc 1 ⌊T ^ b⌋₊, logTentCoeff T b n

theorem coeffTotal_limit {b : ℝ} (hb : 0 < b) :
    Tendsto (fun T => coeffTotal T b) atTop (𝓝 (b^3/6)) := by
  obtain ⟨C,_,hc⟩ := Zeta23.Cheb.sum_vonMangoldt_sq_div_mul_log_sub_eq
  suffices h : Tendsto (fun T => coeffTotal T b - b^3/6) atTop (𝓝 0) by
    have hv := h.add_const (b^3/6)
    rw [zero_add] at hv
    exact hv.congr' (Eventually.of_forall fun T => sub_add_cancel (coeffTotal T b) (b^3/6))
  apply squeeze_zero_norm' _ (Real.tendsto_log_atTop.const_div_atTop (C*b^2))
  filter_upwards [eventually_gt_atTop (1:ℝ),(tendsto_rpow_atTop hb).eventually_ge_atTop 2]
    with T ht hx
  have hp := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  have h := hc (T^b) hx
  have h₁ : 1 ≤ ⌊T ^ b⌋₊ := Nat.le_floor (by push_cast; linarith)
  have he : Finset.Ioc 0 ⌊T ^ b⌋₊ = insert 1 (Finset.Ioc 1 ⌊T ^ b⌋₊) := by
    ext k
    simp only [Finset.mem_Ioc,Finset.mem_insert]
    omega
  rw [he,Finset.sum_insert (by simp),Real.log_rpow hp] at h
  have hΛ : (Λ 1:ℝ) = 0 := by simp
  simp only [hΛ,zero_pow (by decide : 2 ≠ 0),
    zero_div,zero_mul,zero_add] at h
  have hsum : coeffTotal T b * Real.log T^3 =
      ∑ n ∈ Finset.Ioc 1 ⌊T ^ b⌋₊, (Λ n:ℝ)^2 / n * (b * Real.log T - Real.log n) := by
    rw [coeffTotal, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn => ?_
    unfold logTentCoeff cellCenter
    have hn' : 0 < n := Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hn).1
    field_simp
    <;> ring
  have he' : coeffTotal T b - b^3/6 =
      (coeffTotal T b * Real.log T^3 - (b*Real.log T)^3/6)/Real.log T^3 := by
    field_simp
    <;> ring
  rw [Real.norm_eq_abs,he',abs_div, abs_of_pos (pow_pos hl 3), hsum]
  refine (div_le_div_of_nonneg_right h (pow_pos hl 3).le).trans_eq ?_
  field_simp
  <;> ring

theorem cell_integral {T r : ℝ} (ht : 1 < T) (b : ℝ) {n : ℕ} (hn : 0 < n) :
    (∫ x in (cellCenter T n - cellWidth T r)..(cellCenter T n + cellWidth T r),
      (b-cellCenter T n) * resonance T x n ^ 2) =
    logTentCoeff T b n * (flatBandMass T * captured (flatBandMass T * cellWidth T r)) := by
  simp_rw [resonance_square ht _ hn]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right]
  simp only [show Real.log n / Real.log T = cellCenter T n from rfl,
    sub_right_comm (cellCenter T n) (cellWidth T r), sub_self,
    zero_sub,add_sub_cancel_left]
  rw [captured_rescale (flatBandMass_pos ht),logTentCoeff,mul_assoc]

end RiemannResearch.Analysis.AnnularPairs
