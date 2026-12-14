import RiemannResearch.Analysis.FZTiltedKernel
import RiemannResearch.Analysis.FZLandauDecay
import RiemannResearch.Analysis.FZSmoothedEndpoints
import Mathlib.Tactic

/-!
# Signed sum of the actual complex smoothing kernel

The constant mode cancels exactly. The remaining four sums are grouped
by their integer frequency. The longest index is injective for each triple.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

def heightTilt (α T : ℝ) (i : Copies T) :=
  2 * π * α * (i.1.1.re - 1/2)

def row (α T t : ℝ) (i : Copies T) :=
  mode (point α T i) (heightTilt α T i) t

theorem row_sum (α T t : ℝ) (k : ℤ) :
    ∑ i : Copies T, row α T t i k =
      landauSum T (2 * π * α * k) * wave (-k) t := by
  rw [landauSum,sum_eq_copies,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold row
  rw [mode_shift,exp_centered_eq]
  congr 1
  rw [mode,sub_zero,point,wave_fract,wave,fourier_coe_apply,ZeroOrdinate.phase,
    Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_add]
  congr 1
  unfold heightTilt copyOrdinate
  push_cast
  ring

def centeredRow (α T t : ℝ) (k : ℤ) :=
  (∑ i : Copies T, row α T t i k) - (if k = 0 then (Ncount 0 T : ℂ) else 0)

theorem block_finset {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → ℤ → ℂ) :
    block n (fun k => ∑ i ∈ s, f i k) = ∑ i ∈ s, block n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [block]
  | @insert i s h ih =>
    simp only [Finset.sum_insert h,← ih]
    simp only [block,Finset.sum_add_distrib]

theorem kernel_center (α T t : ℝ) {n : ℕ} (hn : 0 < n) :
    (∑ i : Copies T, kernel n (point α T i) (heightTilt α T i) t) - (Ncount 0 T : ℂ) =
      block n (centeredRow α T t) / (n:ℂ)^3 := by
  have hz : block n (fun k => if k = 0 then (Ncount 0 T:ℂ) else 0) =
      (n:ℂ)^3 * (Ncount 0 T:ℂ) := by
    rw [← block_zero]
    simp only [block,Finset.sum_mul,ite_mul,one_mul,zero_mul]
  have he : block n (centeredRow α T t) =
      block n (fun k => ∑ i : Copies T, row α T t i k) -
        block n (fun k => if k = 0 then (Ncount 0 T:ℂ) else 0) := by
    simp only [block,centeredRow,Finset.sum_sub_distrib]
  rw [he,hz,block_finset,sub_div,mul_comm ((n:ℂ)^3),mul_div_cancel_right₀ _
    (pow_ne_zero 3 (Nat.cast_ne_zero.mpr hn.ne'))]
  simp only [kernel_block,Finset.sum_div,row]

theorem centered_decay {α : ℝ} (ha : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ T t : ℝ, 1 < T → ∀ k : ℤ,
      2*π*α*|(k:ℝ)| ≤ Real.log T / 4 →
      ‖centeredRow α T t k‖ ≤ C*T*Real.exp (-(2*π*α/4)*|(k:ℝ)|) := by
  have hp : 0 < 2*π*α := by positivity
  obtain ⟨C,hC,h⟩ := landau_exp_band hp
  refine ⟨C,hC,?_⟩
  intro T t ht k hk
  by_cases h0 : k = 0
  · subst k
    have hT : 0 < T := by linarith
    have he : centeredRow α T t 0 = 0 := by
      simp only [centeredRow,row,mode_zero,Finset.sum_const,Finset.card_univ,card_copies,
        if_true,nsmul_eq_mul,mul_one,sub_self]
    rw [he,norm_zero]
    positivity
  have hv : 2*π*α ≤ |2*π*α*(k:ℝ)| := by
    rw [abs_mul,abs_of_pos hp]
    apply le_mul_of_one_le_right hp.le
    have hl : (1:ℤ) ≤ |k| := by
      rcases le_total 0 k with hk | hk
      · rw [abs_of_nonneg hk];omega
      · rw [abs_of_nonpos hk];omega
    exact_mod_cast hl
  have hw : ‖wave (-k) t‖ = 1 := by
    rw [wave,fourier_coe_apply,Complex.norm_exp]
    simp
  rw [centeredRow,if_neg h0,sub_zero,row_sum,norm_mul,hw,mul_one]
  have hh := h T _ ht hv (by rw [abs_mul,abs_of_pos hp];exact hk)
  rw [abs_mul,abs_of_pos hp] at hh
  exact hh.trans_eq (by ring_nf)


theorem mode_tail_summable {a : ℝ} (ha : 0 < a) :
    Summable (fun k : ℤ => Real.exp (-a*|(k:ℝ)|)) := by
  have h := summable_geometric_of_lt_one (Real.exp_pos (-a)).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa only [Int.cast_natCast,Int.cast_neg,abs_neg,Nat.abs_cast,
    mul_comm (-a),Real.exp_nat_mul] using h

theorem kernel_sum_bound {α : ℝ} (ha : 0 < α) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ T : ℝ, 1 < T → ∀ n : ℕ, 0 < n →
      2 * π * α * (3*n) ≤ Real.log T / 4 → ∀ t : ℝ,
      ‖(∑ i : Copies T, kernel n (point α T i) (heightTilt α T i) t) -
        (Ncount 0 T : ℂ)‖ ≤ D*T := by
  obtain ⟨C,hC,h⟩ := centered_decay ha
  let g (k : ℤ) := Real.exp (-(2*π*α/4)*|(k:ℝ)|)
  have hg : Summable g := mode_tail_summable (by positivity)
  have hg0 (k : ℤ) : 0 ≤ g k := Real.exp_nonneg _
  let D := C * ∑' k, g k
  refine ⟨D,mul_nonneg hC.le (tsum_nonneg hg0),?_⟩
  intro T hT n hn hband t
  have ht : 0 < T := by linarith
  have hrow (s : ℤ) (hs : 0 ≤ s) (hs' : s ≤ 3*(n:ℤ)) :
      ‖∑ l ∈ Finset.range (3*n), centeredRow α T t (s-l)‖ ≤ D*T := by
    let u (l : ℕ) := s - l
    have hu : Function.Injective u := by intro x y he;unfold u at he;omega
    refine (_root_.norm_sum_le _ _).trans ?_
    refine le_trans (b:=∑ l ∈ Finset.range (3*n), C*T*g (u l)) ?_ ?_
    · refine Finset.sum_le_sum fun l hl => h T t hT (s-l) ?_
      have hle : |((s-l:ℤ):ℝ)| ≤ 3*(n:ℝ) := by
        have hl' := Finset.mem_range.mp hl
        exact_mod_cast (show |s-(l:ℤ)| ≤ 3*(n:ℤ) by rw [abs_le];constructor <;> omega)
      exact (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2*π*α)).trans hband
    · rw [← Finset.mul_sum,← Finset.sum_image hu.injOn]
      exact (mul_le_mul_of_nonneg_left (hg.sum_le_tsum _ (fun _ _ => hg0 _))
        (by positivity : 0 ≤ C*T)).trans_eq (by unfold D;ring)
  rw [kernel_center α T t hn,norm_div,norm_pow,Complex.norm_natCast,
    div_le_iff₀ (by positivity)]
  unfold block
  refine (_root_.norm_sum_le _ _).trans ?_
  refine le_trans (b:=∑ _ ∈ Finset.range n, ∑ _ ∈ Finset.range n,
    ∑ _ ∈ Finset.range n, D*T) ?_ (by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact le_of_eq (by ring))
  refine Finset.sum_le_sum fun i hi => (_root_.norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun j hj => (_root_.norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun k hk => hrow _ (by omega) ?_
  simp only [Finset.mem_range] at hi hj hk
  omega

def actualStep (α T : ℝ) (n : ℕ) (y : ℝ) (i : Copies T) :=
  ∫ t in (0:ℝ)..y, (kernel n (point α T i) (heightTilt α T i) t).re

theorem actual_smooth_identity (α T : ℝ) (n : ℕ) (y : ℝ) :
    smoothSum T (actualStep α T n y) y = ∫ t in (0:ℝ)..y,
      ((∑ i : Copies T, kernel n (point α T i) (heightTilt α T i) t) -
        (Ncount 0 T : ℂ)).re := by
  let f (i : Copies T) (t : ℝ) := (kernel n (point α T i) (heightTilt α T i) t).re
  have hi (i : Copies T) : IntervalIntegrable (f i) volume 0 y :=
    (Complex.continuous_re.comp (kernel_cont _ _ _)).intervalIntegrable _ _
  simp only [Complex.sub_re,Complex.re_sum,Complex.natCast_re]
  have hsum : IntervalIntegrable (fun t => ∑ i, f i t) volume 0 y := by
    have he : (∑ i, f i) = (fun t => ∑ i, f i t) := by
      funext t
      rw [Finset.sum_apply]
    rw [← he]
    exact IntervalIntegrable.sum Finset.univ (f:=f) (fun i _ => hi i)
  change _ = ∫ t in (0:ℝ)..y, (∑ i, f i t) - (Ncount 0 T:ℝ)
  rw [intervalIntegral.integral_sub hsum intervalIntegrable_const,intervalIntegral.integral_const,
    intervalIntegral.integral_finsetSum (f:=f) (fun i _ => hi i)]
  unfold smoothSum actualStep f
  rw [sub_zero,smul_eq_mul,mul_comm y]

#print axioms kernel_sum_bound

end RiemannResearch.Analysis.FZInterval
