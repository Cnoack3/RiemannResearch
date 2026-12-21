import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Exact polynomial moment arithmetic for the two residuals

Yuanda Xu, arXiv:2611.34546v1, §§3–4. The calculation starts at the
limiting moment formulas. No asymptotic over zeros is inferred here.
A coefficient of index i is the coefficient of u^i. The tables below
are in the u variable, prior to the substitution u = (1 - x) / 2.
-/

namespace RiemannResearch.Analysis.Xu.Endpoint

structure Coeffs where
  num : List ℤ
  den : ℤ

def Coeffs.apply (b : Coeffs) (f : ℕ → ℚ) : ℚ :=
  ((b.num.zipIdx.map fun p => (p.1 : ℚ) * f p.2).sum) / b.den

/-- The polynomial g₈(s - 1/2) on the unit interval. -/
def shift : Coeffs := ⟨[7368, 1888, 7632, -19040, 9520], 8000⟩

def kernel : Coeffs := ⟨[45084389, -38170845, -11648160, -25941300,
  53550000, -23620554, 0, 847620, 0, -101150], 45000000⟩

def first : Coeffs := ⟨[8, -8, -16], 9⟩

def second : Coeffs := ⟨[189500325092774, -461601737117411, -10007006053513,
  479692163478528, -229795541015040, -93285587146752, 74870653777920,
  -2900083709952, -7782311167488, 651623132160, 130324626432, -50898032640,
  -8483005440], 415134720000000⟩

/-- Beta integral of s^i (1-s)^j times the coefficient of u^r in
(1-u)^(i+j+1). -/
def convolved (r : ℕ) := shift.apply fun i => shift.apply fun j =>
  ((i.factorial : ℚ) * j.factorial / (i+j+1).factorial) *
    (-1 : ℚ) ^ r * (i+j+1).choose r

def full (i : ℕ) : ℚ := 1 / ((i : ℚ) + 1)
def half (i : ℕ) : ℚ := full i / 2 ^ (i+1)
def atZero (i : ℕ) : ℚ := if i = 0 then 1 else 0
def meanTerm (i : ℕ) : ℚ := atZero i / 2 + half i
def mean (b : Coeffs) := b.apply meanTerm

/-- Derivative covariance, including the value at zero. -/
def cov (b c : Coeffs) := b.apply fun i => c.apply fun j =>
  (atZero i * atZero j + (i : ℚ) * j * half (i+j-2)) / 12

/-- The second taper is continued by zero above one half.
The correction on [0,1/2] includes the constant of integration. -/
def crossCov (b : Coeffs) := kernel.apply fun i => b.apply fun j =>
  meanTerm j * full i - atZero j * (full (i+1) + full (i+2)) / 2 -
    half (i+j) / 2 + half (i+j+1) * full j - half j * half i

def primeMean := -(kernel.apply fun i => full (i+1))
def offsetMean := 1 - kernel.apply atZero / 2 + primeMean
def primeVar := (kernel.apply fun i => kernel.apply fun j => full (i+j+1)) - primeMean ^ 2

set_option maxHeartbeats 4000000 in
theorem kernel_table :
    shift.apply full = 1 ∧
    (List.range 10).map convolved = kernel.num.map (fun a => (a : ℚ) / kernel.den) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem prime_table :
    offsetMean = 581500393 / 1732500000 ∧
    primeVar = 3535240493473142893 / 62432370000000000000 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem first_table :
    mean first = 19 / 27 ∧ cov first first = 152 / 729 ∧
    crossCov first = 235367337099127 / 2490808320000000 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem second_table :
    mean second = 74879842063813 / 226437120000000 ∧
    cov first second = 74879842063813 / 764225280000000 ∧
    cov second second =
      1442894483163512309248524948942331 / 27112031000107941888000000000000000 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem mixed_table :
    crossCov second =
      51795106685489409692743138623703 / 1004149296300294144000000000000000 := by
  decide +kernel

def valueYY := (1 - mean first) ^ 2 + cov first first
def valueYR := (1 - mean first) * (offsetMean - mean second) -
  crossCov first + cov first second
def valueRR := (offsetMean - mean second) ^ 2 + primeVar + cov second second -
  2 * crossCov second

theorem residual_table :
    valueYY = 8 / 27 ∧ valueYR = 352643608931 / 71165952000000 ∧
    valueRR = 6735054433292025624721100070697 / 1004149296300294144000000000000000 := by
  obtain ⟨ha, hv, hc⟩ := first_table
  obtain ⟨hb, hw, hx⟩ := second_table
  obtain ⟨hq, hqq⟩ := prime_table
  unfold valueYY valueYR valueRR
  rw [ha, hv, hc, hb, hw, hx, hq, hqq, mixed_table]
  norm_num

end RiemannResearch.Analysis.Xu.Endpoint
