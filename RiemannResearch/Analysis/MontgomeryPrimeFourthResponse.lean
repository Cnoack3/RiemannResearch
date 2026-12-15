import RiemannResearch.Analysis.MontgomeryPrimePairDeterminant
import RiemannResearch.Analysis.MontgomeryPrimeLogFourier
import Mathlib.Tactic

/-!
# Fourth-order cancellation for the actual prime powers

The three widths give a signed combination of pair determinants. For
each finite cutoff the response factors through the square of the cosine
defect. It has one sign when all frequency differences have phase at
most one. The bound in absolute value holds at every frequency.
-/
noncomputable section
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open Filter MeasureTheory Set
open scoped Topology

def fourthResponse (x : ℝ) :=
  16 * (1 - Real.cos x)^2 * (2 * (1 + Real.cos x)^2 - 1)

theorem fourthResponse_eq (x : ℝ) :
    -32 * (1 - Real.cos x) + 24 * (1 - Real.cos (2*x)) -
      4 * (1 - Real.cos (4*x)) = fourthResponse x := by
  unfold fourthResponse
  rw [show 4*x = 2*(2*x) by ring,Real.cos_two_mul (2*x),Real.cos_two_mul x]
  ring

theorem fourthResponse_abs (x : ℝ) : |fourthResponse x| ≤ 28*x^4 := by
  have hl := Real.neg_one_le_cos x
  have hu := Real.cos_le_one x
  have hb : |2*(1+Real.cos x)^2 - 1| ≤ 7 := by
    have h := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + Real.cos x)
      (by linarith : 1 + Real.cos x ≤ 2) 2
    rw [abs_le]
    constructor <;> linarith [sq_nonneg (1+Real.cos x)]
  have hd : 1-Real.cos x ≤ x^2/2 := by linarith only [Real.one_sub_sq_div_two_le_cos (x := x)]
  rw [fourthResponse,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 16*(1-Real.cos x)^2)]
  have hs := pow_le_pow_left₀ (sub_nonneg.mpr hu) hd 2
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 16)) hb
    (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem fourthResponse_nonneg {x : ℝ} (h : |x| ≤ 1) : 0 ≤ fourthResponse x := by
  have hc : 0 ≤ Real.cos x := by
    have hs := pow_le_pow_left₀ (abs_nonneg x) h 2
    rw [sq_abs] at hs
    linarith only [hs,Real.one_sub_sq_div_two_le_cos (x := x)]
  unfold fourthResponse
  exact mul_nonneg (by positivity) (by nlinarith only [hc,sq_nonneg (Real.cos x)])

def fourthDensity (T u : ℝ) :=
  -32 * primePairDeterminant T u + 24 * primePairDeterminant T (2*u) -
    4 * primePairDeterminant T (4*u)

def logAtom (T : ℝ) (n : ℕ) := ArithmeticFunction.vonMangoldt n / (n:ℝ) / Real.log T

def logAngle (T : ℝ) (n : ℕ) := 2 * Real.pi * Real.log n / Real.log T

theorem fourthDensity_eq (T u : ℝ) :
    fourthDensity T u =
      ∑ n ∈ Finset.Ioc 0 ⌊T⌋₊, ∑ m ∈ Finset.Ioc 0 ⌊T⌋₊,
        logAtom T n * logAtom T m * fourthResponse (u*(logAngle T n-logAngle T m)) := by
  simp only [fourthDensity,primePairDeterminant_eq_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  rw [← fourthResponse_eq]
  unfold logAtom logAngle
  simp only [mul_assoc]
  ring

theorem logAtom_nonneg {T : ℝ} (ht : 1 < T) (n : ℕ) : 0 ≤ logAtom T n :=
  div_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
    (Real.log_pos ht).le

theorem logAtom_sum (T : ℝ) :
    ∑ n ∈ Finset.Ioc 0 ⌊T⌋₊, logAtom T n = probeDiagonalMass T := by
  simp [logAtom,probeDiagonalMass,primeFourierProbe,Complex.re_sum]

theorem logAngle_mem {T : ℝ} (ht : 1 < T) {n : ℕ} (hn : n ∈ Finset.Ioc 0 ⌊T⌋₊) :
    logAngle T n ∈ Icc (0:ℝ) (2*Real.pi) := by
  obtain ⟨hn1,hn2⟩ := Finset.mem_Ioc.mp hn
  have hpos : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hle := (Nat.le_floor_iff (zero_lt_one.trans ht).le).mp hn2
  have hl := Real.log_nonneg hpos
  have hl' := Real.log_pos ht
  unfold logAngle
  exact ⟨by positivity, (div_le_iff₀ hl').mpr (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by linarith) hle) (by positivity))⟩

theorem logAngle_phase {T u : ℝ} (ht : 1 < T) (hu : 0 ≤ u)
    {n m : ℕ} (hn : n ∈ Finset.Ioc 0 ⌊T⌋₊) (hm : m ∈ Finset.Ioc 0 ⌊T⌋₊) :
    |u * (logAngle T n - logAngle T m)| ≤ 2*Real.pi*u := by
  obtain ⟨a,b⟩ := logAngle_mem ht hn
  obtain ⟨c,d⟩ := logAngle_mem ht hm
  rw [abs_mul,abs_of_nonneg hu,mul_comm (2*Real.pi)]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,by linarith⟩) hu

theorem fourthDensity_nonneg {T u : ℝ} (ht : 1 < T) (hu : 0 ≤ u) (hb : 2 * Real.pi * u ≤ 1) :
    0 ≤ fourthDensity T u := by
  rw [fourthDensity_eq]
  exact Finset.sum_nonneg fun _ hn => Finset.sum_nonneg fun _ hm =>
    mul_nonneg (mul_nonneg (logAtom_nonneg ht _) (logAtom_nonneg ht _))
      (fourthResponse_nonneg ((logAngle_phase ht hu hn hm).trans hb))

theorem fourthDensity_abs {T u : ℝ} (ht : 1 < T) (hu : 0 ≤ u) :
    |fourthDensity T u| ≤ (probeDiagonalMass T)^2 * (28*(2*Real.pi*u)^4) := by
  rw [fourthDensity_eq,← logAtom_sum,pow_two,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun n hn => ?_
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [abs_mul,abs_of_nonneg (mul_nonneg (logAtom_nonneg ht n) (logAtom_nonneg ht m))]
  have hs := pow_le_pow_left₀ (abs_nonneg _) (logAngle_phase ht hu hn hm) 4
  have habs (x : ℝ) : |x|^4 = x^4 := by
    rw [show (4:ℕ) = 2+2 by rfl,pow_add,sq_abs,pow_add]
  rw [habs] at hs
  exact mul_le_mul_of_nonneg_left ((fourthResponse_abs _).trans
    (mul_le_mul_of_nonneg_left hs (by norm_num)))
      (mul_nonneg (logAtom_nonneg ht _) (logAtom_nonneg ht _))

end RiemannResearch.Analysis.MontgomeryPrimeTrace
