import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Integer cosine polynomials from finite autocorrelations

For coefficients a, the cosine coefficients at positive lags count
both orders. The evaluation is a sum of two real squares. No sign
restriction on the individual coefficients or their lags is needed.
-/
noncomputable section
open scoped BigOperators
namespace RiemannResearch.Analysis.CosinePacket

def lin : List ℤ → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | a :: as, f => a * f 0 + lin as (fun k => f (k+1))

theorem lin_add (b : List ℤ) (f g : ℕ → ℝ) :
    lin b (fun k => f k + g k) = lin b f + lin b g := by
  induction b generalizing f g with
  | nil => simp [lin]
  | cons a b ih =>
    simp only [lin]
    rw [ih (fun k => f (k+1)) (fun k => g (k+1))]
    ring

theorem lin_scale (b : List ℤ) (x : ℝ) (f : ℕ → ℝ) :
    lin b (fun k => x * f k) = x * lin b f := by
  induction b generalizing f with
  | nil => simp [lin]
  | cons a b ih =>
    simp only [lin]
    rw [ih (fun k => f (k+1))]
    ring

theorem lin_sum {ι : Type*} (s : Finset ι) (b : List ℤ) (f : ℕ → ι → ℝ) :
    lin b (fun k => ∑ i ∈ s, f k i) = ∑ i ∈ s, lin b (fun k => f k i) := by
  induction b generalizing f with
  | nil => simp [lin]
  | cons a b ih =>
    simp only [lin,Finset.mul_sum,Finset.sum_add_distrib]
    rw [ih (fun k i => f (k+1) i)]

def merge : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a+b) :: merge as bs

theorem lin_merge (a b : List ℤ) (f : ℕ → ℝ) :
    lin (merge a b) f = lin a f + lin b f := by
  induction a generalizing b f with
  | nil => simp [merge,lin]
  | cons x a ih =>
    cases b with
    | nil => simp [merge,lin]
    | cons y b =>
      simp only [merge,lin,Int.cast_add,ih]
      ring

theorem lin_map (x : ℤ) (a : List ℤ) (f : ℕ → ℝ) :
    lin (a.map (fun y => x*y)) f = x * lin a f := by
  induction a generalizing f with
  | nil => simp [lin]
  | cons y a ih =>
    simp only [List.map_cons,lin,Int.cast_mul,ih]
    ring

def lags : List ℤ → List ℤ
  | [] => []
  | a :: as => merge ((a*a) :: as.map (fun x => 2*a*x)) (lags as)

def cosPart (a : List ℤ) (t : ℝ) := lin a (fun k => Real.cos (k*t))
def sinPart (a : List ℤ) (t : ℝ) := lin a (fun k => Real.sin (k*t))

private theorem cos_shift (a : List ℤ) (t : ℝ) :
    lin a (fun k => Real.cos (((k+1 : ℕ) : ℝ)*t)) =
      Real.cos t * cosPart a t + (-Real.sin t) * sinPart a t := by
  rw [cosPart,sinPart,← lin_scale,← lin_scale,← lin_add]
  congr 1
  funext k
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,Real.cos_add]
  ring

private theorem sin_shift (a : List ℤ) (t : ℝ) :
    lin a (fun k => Real.sin (((k+1 : ℕ) : ℝ)*t)) =
      Real.sin t * cosPart a t + Real.cos t * sinPart a t := by
  rw [cosPart,sinPart,← lin_scale,← lin_scale,← lin_add]
  congr 1
  funext k
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,Real.sin_add]
  ring

theorem lags_exact (a : List ℤ) (t : ℝ) :
    cosPart (lags a) t = cosPart a t ^ 2 + sinPart a t ^ 2 := by
  induction a with
  | nil => simp [lags,cosPart,sinPart,lin]
  | cons x a ih =>
    have hc : cosPart (x::a) t = x + (Real.cos t * cosPart a t +
        (-Real.sin t) * sinPart a t) := by
      rw [cosPart,lin,cos_shift,Nat.cast_zero,zero_mul,Real.cos_zero,mul_one]
    have hs : sinPart (x::a) t = Real.sin t * cosPart a t + Real.cos t * sinPart a t := by
      rw [sinPart,lin,sin_shift,Nat.cast_zero,zero_mul,Real.sin_zero,mul_zero,zero_add]
    rw [hc,hs,cosPart,lags,lin_merge,lin,lin_map,cos_shift]
    change _ + cosPart (lags a) t = _
    rw [ih,Int.cast_mul,Int.cast_mul,Int.cast_ofNat,Nat.cast_zero,zero_mul,Real.cos_zero]
    linear_combination (cosPart a t ^ 2 + sinPart a t ^ 2) * (Real.sin_sq_add_cos_sq t).symm

theorem lags_nonneg (a : List ℤ) (t : ℝ) : 0 ≤ cosPart (lags a) t := by
  rw [lags_exact]
  positivity

/-- info: 'RiemannResearch.Analysis.CosinePacket.lags_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lags_exact

end RiemannResearch.Analysis.CosinePacket
