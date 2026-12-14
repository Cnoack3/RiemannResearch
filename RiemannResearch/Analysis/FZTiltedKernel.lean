import RiemannResearch.Analysis.FZActualPrimitive
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic

/-!
# A finite kernel on a complex translate of the circle

For the smoothing task in RH/FZEndpointEstimates.md §3 we use three copies
of a one-sided geometric sum and one longer sum in the opposite direction.
Every triple has exactly one constant mode, including at complex translates.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

def mode (x v t : ℝ) (k : ℤ) : ℂ :=
  Complex.exp ((v : ℂ) * k) * wave k (x-t)

def packet (n : ℕ) (x v t : ℝ) := ∑ j ∈ Finset.range n, mode x v t j

def kernel (n : ℕ) (x v t : ℝ) : ℂ :=
  (packet n x v t)^3 * packet (3*n) (-x) (-v) (-t) / (n:ℂ)^3

theorem mode_zero (x v t : ℝ) : mode x v t 0 = 1 := by simp [mode,wave_zero]

theorem mode_add (x v t : ℝ) (j k : ℤ) :
    mode x v t j * mode x v t k = mode x v t (j+k) := by
  simp only [mode,wave,fourier_coe_apply,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem mode_rev (x v t : ℝ) (k : ℤ) :
    mode (-x) (-v) (-t) k = mode x v t (-k) := by
  simp only [mode,wave,fourier_coe_apply,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem mode_shift (x v t : ℝ) (k : ℤ) :
    mode x v t k = mode x v 0 k * wave (-k) t := by
  simp only [mode,wave,fourier_coe_apply,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem mode_cont (x v : ℝ) (k : ℤ) : Continuous (fun t => mode x v t k) := by
  have h : (fun t => mode x v t k) = fun t => mode x v 0 k * wave (-k) t :=
    funext fun t => mode_shift x v t k
  rw [h]
  exact continuous_const.mul (wave_cont _)

theorem mode_int (x v : ℝ) (k : ℤ) :
    (∫ t, mode x v t k ∂unitMeasure) = if k = 0 then 1 else 0 := by
  have h : (fun t => mode x v t k) = fun t => mode x v 0 k * wave (-k) t :=
    funext fun t => mode_shift x v t k
  rw [h]
  rw [integral_const_mul,int_wave]
  by_cases h : k = 0 <;> simp [h,mode_zero]

theorem packet_cont (n : ℕ) (x v : ℝ) : Continuous (packet n x v) :=
  continuous_finsetSum _ (fun j _ => mode_cont x v j)

theorem kernel_cont (n : ℕ) (x v : ℝ) : Continuous (kernel n x v) :=
  (((packet_cont n x v).pow 3).mul ((packet_cont (3*n) (-x) (-v)).comp
    continuous_neg)).div_const _

def block (n : ℕ) (f : ℤ → ℂ) :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
    ∑ l ∈ Finset.range (3*n), f ((i:ℤ)+j+k-l)

theorem kernel_block (n : ℕ) (x v t : ℝ) :
    kernel n x v t = block n (mode x v t) / (n:ℂ)^3 := by
  unfold kernel packet block
  rw [pow_succ,sq]
  simp only [mul_assoc]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum,mode_rev x v t,mode_add,sub_eq_add_neg,add_assoc]

theorem block_zero (n : ℕ) :
    block n (fun k => if k = 0 then 1 else 0) = (n:ℂ)^3 := by
  unfold block
  have h (i j k : ℕ) (hi : i < n) (hj : j < n) (hk : k < n) :
      (∑ l ∈ Finset.range (3*n), if (i:ℤ)+j+k-l = 0 then (1:ℂ) else 0) = 1 := by
    rw [Finset.sum_eq_single_of_mem (i+j+k) (Finset.mem_range.mpr (by omega))]
    · simp
    · intro l hl he
      rw [if_neg (by omega)]
  have he : block n (fun k => if k = 0 then 1 else 0) =
      ∑ _ ∈ Finset.range n, ∑ _ ∈ Finset.range n, ∑ _ ∈ Finset.range n, (1:ℂ) := by
    unfold block
    exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
      Finset.sum_congr rfl fun k hk => h i j k (Finset.mem_range.mp hi)
        (Finset.mem_range.mp hj) (Finset.mem_range.mp hk)
  exact he.trans (by simp; ring)

theorem kernel_mass {n : ℕ} (hn : 0 < n) (x v : ℝ) :
    (∫ t, kernel n x v t ∂unitMeasure) = 1 := by
  simp_rw [kernel_block]
  rw [integral_div]
  have hi (k : ℤ) : Integrable (fun t => mode x v t k) unitMeasure :=
    (mode_cont x v k).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hs : (∫ t, block n (mode x v t) ∂unitMeasure) =
      block n (fun k => if k = 0 then 1 else 0) := by
    unfold block
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finsetSum]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [integral_finsetSum]
          · exact Finset.sum_congr rfl fun l _ => mode_int _ _ _
          · exact fun l _ => hi _
        · exact fun k _ => integrable_finsetSum _ fun l _ => hi _
      · exact fun j _ => integrable_finsetSum _ fun k _ =>
          integrable_finsetSum _ fun l _ => hi _
    · exact fun i _ => integrable_finsetSum _ fun j _ =>
        integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hi _
  rw [hs,block_zero,div_self (pow_ne_zero 3 (Nat.cast_ne_zero.mpr hn.ne'))]


theorem mode_norm (x v t : ℝ) (k : ℤ) :
    ‖mode x v t k‖ = Real.exp (v * k) := by
  rw [mode,norm_mul,Complex.norm_exp]
  rw [wave,fourier_coe_apply,Complex.norm_exp]
  simp

theorem mode_conj (x v t : ℝ) (k : ℤ) :
    conj (mode x v t k) = mode x (-v) t (-k) := by
  simp only [mode,wave,fourier_coe_apply,map_mul,← Complex.exp_conj]
  have h2 : conj (2:ℂ) = 2 := by rw [← one_add_one_eq_two, map_add, map_one]
  congr 2 <;> simp [h2]

theorem packet_parseval (n : ℕ) (x v : ℝ) :
    (∫ t, ‖packet n x v t‖^2 ∂unitMeasure) =
      ∑ j ∈ Finset.range n, Real.exp (2 * v * (j:ℝ)) := by
  let f (i j : ℕ) (t : ℝ) := mode x v t i * conj (mode x v t j)
  have hi (i j : ℕ) : Integrable (f i j) unitMeasure := by
    exact ((mode_cont x v i).mul (mode_cont x v j).star).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have h (i j : ℕ) : (∫ t, f i j t ∂unitMeasure) =
      if i = j then (Real.exp (2*v*i) : ℂ) else 0 := by
    have he (t : ℝ) : f i j t =
        (Complex.exp ((v:ℂ) * i) * Complex.exp ((v:ℂ) * j)) * wave ((i:ℤ)-j) (x-t) := by
      unfold f
      rw [mode_conj]
      simp only [mode,wave,fourier_coe_apply,← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hi' (t : ℝ) : wave ((i:ℤ)-j) (x-t) = mode x 0 t ((i:ℤ)-j) := by simp [mode]
    simp_rw [he,hi']
    rw [integral_const_mul,mode_int]
    by_cases hij : i = j
    · subst j
      simp only [sub_self,if_true,mul_one,← Complex.exp_add,Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    · simp [sub_eq_zero,hij]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_sum]
  have he (t : ℝ) : (↑(‖packet n x v t‖^2 : ℝ) : ℂ) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, f i j t := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    simp only [packet,map_sum,Finset.sum_mul]
    simp only [Finset.mul_sum,f]
  simp_rw [he]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i hi0 => ?_
    rw [integral_finsetSum _ fun j _ => hi i j]
    simp [h,hi0]
  · exact fun i _ => integrable_finsetSum _ fun j _ => hi i j

end RiemannResearch.Analysis.FZInterval
