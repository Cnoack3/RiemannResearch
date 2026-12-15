import RiemannResearch.Analysis.FZTaperFourthMoment
import RiemannResearch.Analysis.FZRationalForm
import RiemannResearch.Analysis.FZResonanceSum
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Prime-power blocks in the logarithmic main form

The real form in equation (5) of RH/FZPrimeResonances.md already
contains the Möbius cancellation. This module sums its absolute values
over the two phase indices, including the zero shift. The continuous
mean-square asymptotic of Bettin, Chandee and Radziwiłł, Theorem 1
(https://arxiv.org/abs/1411.7764), is motivation only.
-/

noncomputable section
open scoped Real BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval

/-- The actual contributing indices of the normalized short polynomial.
Terms with zero Möbius coefficient are omitted. -/
def primeBlockIndices (p X H n : ℕ) :=
  (Finset.range (H+1)).filter (fun j =>
    p^j ∣ n ∧ n / p^j ∈ Finset.Icc 1 X ∧ ArithmeticFunction.moebius (n / p^j) ≠ 0)

def primeBlockCoeff (p X H n : ℕ) (v : ℝ) : ℂ :=
  ∑ j ∈ primeBlockIndices p X H n,
    fourier (j:ℤ) (v:UnitAddCircle) *
      (↑(Real.sqrt p ^ j / Real.sqrt p ^ H) * taperEntry X (n / p^j))

theorem primeBlockIndices_le_two {p : ℕ} (hp : p.Prime) (X H n : ℕ) :
    (primeBlockIndices p X H n).card ≤ 2 := by
  have hs : primeBlockIndices p X H n ⊆ {n.factorization p, n.factorization p - 1} := by
    intro j hj
    obtain ⟨_,hd,hm,hs⟩ := Finset.mem_filter.mp hj
    let m := n / p^j
    have hm' : 0 < m := (Finset.mem_Icc.mp hm).1
    have hf : Squarefree m := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hs
    have hsmall : m.factorization p < 2 := by
      by_contra! h
      apply hp.prime.not_unit
      exact hf p (by rw [← sq]; exact (pow_dvd_pow p h).trans (Nat.ordProj_dvd m p))
    have he : n.factorization p = j + m.factorization p := by
      have hn : p^j * m = n := Nat.mul_div_cancel' hd
      have h := congrArg (fun t : ℕ => t.factorization p) hn.symm
      have hp' := hp.pos
      simpa only [Nat.factorization_mul (by positivity : p^j ≠ 0) hm'.ne',
        Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, hp.factorization_self,
        smul_eq_mul, mul_one] using h
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  exact (Finset.card_le_card hs).trans ((Finset.card_insert_le _ _).trans (by simp))

theorem primeBlockCoeff_bound {p X : ℕ} (hp : p.Prime) (hx : 1 < X) (H n : ℕ) (v : ℝ) :
    ‖primeBlockCoeff p X H n v‖ ≤ 2 := by
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_le
  have hs : 1 ≤ Real.sqrt p := Real.one_le_sqrt.mpr hp'
  have hs' := zero_lt_one.trans_le hs
  unfold primeBlockCoeff
  refine (_root_.norm_sum_le _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ => (1:ℝ)) ?_) ?_
  · intro j hj
    obtain ⟨hj,_,hm,_⟩ := Finset.mem_filter.mp hj
    have hj' : j ≤ H := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    exact mul_le_one₀ ((div_le_one (by positivity)).mpr (pow_le_pow_right₀ hs hj'))
      (norm_nonneg _) (norm_taperEntry hx hm)
  · simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast primeBlockIndices_le_two hp X H n

#print axioms primeBlockCoeff_bound

def primeShift (u w j k : ℕ) := (j+u-(k+w)) + (k+w-(j+u))

theorem primeBlock_gcd {p m n : ℕ} (hm : p.Coprime m) (hn : p.Coprime n) (x y : ℕ) :
    (p^x * m).gcd (p^y * n) = p^(min x y) * m.gcd n := by
  rcases le_total x y with h|h
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [min_eq_left h, pow_add, mul_assoc, Nat.gcd_mul_left,
      Nat.gcd_mul_right_right_of_gcd_eq_one (Nat.gcd_pow_right_of_gcd_eq_one hm.symm)]
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [min_eq_right h, pow_add, mul_assoc, Nat.gcd_mul_left,
      Nat.gcd_mul_right_left_of_gcd_eq_one (Nat.gcd_pow_left_of_gcd_eq_one hn)]

/-- The two logarithms in the continuous main term, before summing
the tapered coefficients. Here c is half the untwisted constant. -/
theorem primeBlock_log {p m n : ℕ} (hp : 0 < p) (hm : p.Coprime m) (hn : p.Coprime n)
    (hm' : 0 < m) (hn' : 0 < n) (j k u w : ℕ) (c : ℝ) :
    let d := p^(j+u) * m
    let e := p^(k+w) * n
    2*c + 2 * Real.log (d.gcd e) - Real.log d - Real.log e =
      2 * (c - primeShift u w j k * Real.log p / 2 +
        Real.log (m.gcd n) - Real.log m / 2 - Real.log n / 2) := by
  dsimp only
  have hg := Nat.gcd_pos_of_pos_left n hm'
  have he : (primeShift u w j k:ℝ) + 2 * ↑(min (j+u) (k+w)) =
      (↑(j+u:ℕ) : ℝ) + ↑(k+w:ℕ) := by
    exact_mod_cast (show primeShift u w j k + 2 * min (j+u) (k+w) = j+u+(k+w) by
      unfold primeShift; omega)
  rw [primeBlock_gcd hm hn]
  simp only [Nat.cast_mul, Nat.cast_pow]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  linear_combination Real.log p * he

/-- The amplitude after restoring the normalization of the short block.
The gcd divided by de is the reciprocal lcm for positive d,e. -/
theorem primeBlock_amplitude {p m n : ℕ} (hp : 0 < p) (hm : p.Coprime m) (hn : p.Coprime n)
    (j k u w : ℕ) :
    let d := p^(j+u) * m
    let e := p^(k+w) * n
    Real.sqrt p ^ (j+k) * (d.gcd e : ℝ) / ((d:ℝ) * e) =
      (Real.sqrt p)⁻¹ ^ (primeShift u w j k + u + w) * (m.gcd n : ℝ) / ((m:ℝ)*n) := by
  dsimp only
  rw [primeBlock_gcd hm hn]
  simp only [Nat.cast_mul,Nat.cast_pow]
  have hpow (x : ℕ) : (p:ℝ)^x = Real.sqrt p ^ (2*x) := by
    rw [pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [hpow, hpow, hpow, inv_pow]
  let R := Real.sqrt p
  let E := primeShift u w j k + u + w
  let v := min (j+u) (k+w)
  have hb : R^(j+k) * R^(2*v) / (R^(2*(j+u)) * R^(2*(k+w))) = (R^E)⁻¹ := by
    have hR : 0 < R := by unfold R; positivity
    rw [← pow_add, ← pow_add, div_eq_iff (by positivity), ← div_eq_inv_mul,
      eq_div_iff (by positivity), ← pow_add]
    congr 1
    unfold v E primeShift
    omega
  change R^(j+k) * (R^(2*v) * _) / (R^(2*(j+u)) * _ * (R^(2*(k+w)) * _)) =
    (R^E)⁻¹ * _ / _
  rw [← hb]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

#print axioms primeBlock_log
#print axioms primeBlock_amplitude

theorem primeShift_sum {r : ℝ} (hr : 0 < r) (hr' : r < 1) (M u w j : ℕ) :
    (∑ k ∈ Finset.range M, ((primeShift u w j k : ℝ) + 1) * r ^ primeShift u w j k) ≤
      2 * (1-r)⁻¹ ^ 2 := by
  let h := primeShift u w j
  let D := Finset.range M
  let K := M + u + w + j + 1
  have hm : ∀ k ∈ D, h k ∈ Finset.range K := by
    intro k hk
    have := Finset.mem_range.mp hk
    rw [Finset.mem_range]
    unfold h primeShift K
    omega
  have hc (d : ℕ) : (D.filter (fun k => h k = d)).card ≤ 2 := by
    have hs : D.filter (fun k => h k = d) ⊆ {j+u+d-w,j+u-(w+d)} := by
      intro k hk
      have he := (Finset.mem_filter.mp hk).2
      unfold h primeShift at he
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    refine (Finset.card_le_card hs).trans ?_
    exact (Finset.card_insert_le _ _).trans (by simp)
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mode_series hr hr' K) (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  refine le_trans (Finset.sum_congr rfl (g := fun _ => ((d:ℝ)+1)*r^d) ?_).le ?_
  · intro k hk
    have he := (Finset.mem_filter.mp hk).2
    change ((h k:ℝ)+1) * r ^ h k = _
    rw [he]
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc d) (by positivity)

/-- After p has been separated from both squarefree variables, U and V
are X or X/p, c is the untwisted logarithmic constant, and r = 1/√p.
We allow arbitrary valid cutoffs, real constants and geometric ratios. -/
theorem primeForm_block_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℕ}, p.Prime → ∀ {r U V X : ℝ}, 0 < r → r < 1 →
      1 ≤ U → U ≤ X → 1 ≤ V → V ≤ X → ∀ (c : ℝ) (M u w : ℕ),
      (∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
        r ^ (primeShift u w j k + u + w) *
          |rationalForm {p} U V (c - primeShift u w j k * Real.log p / 2)|) ≤
        M * (2 * (1-r)⁻¹ ^ 2) * (C * exclusionCost {p} ^ 2 * (1 + Real.log X) *
          (|c| + Real.log p + 2 * (1 + Real.log X))) := by
  obtain ⟨C,hc,hC⟩ := rationalForm_bound
  refine ⟨C,hc,?_⟩
  intro p hp r U V X hr hr' hu hu' hv hv' c M u w
  let A := C * exclusionCost {p} ^ 2 * (1 + Real.log X)
  let B := |c| + Real.log p + 2 * (1 + Real.log X)
  have hl := Real.log_nonneg (hu.trans hu')
  have hlog := Real.log_nonneg (show 1 ≤ (p:ℝ) by exact_mod_cast hp.one_le)
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hrow (d : ℕ) : |rationalForm {p} U V (c - d * Real.log p / 2)| ≤
      A * (((d:ℝ)+1)*B) := by
    refine (hC {p} (by simpa using hp) _ _ _ _ hu hu' hv hv').trans ?_
    apply mul_le_mul_of_nonneg_left _ hA
    have ht := abs_sub c (d * Real.log p / 2)
    rw [abs_of_nonneg (by positivity : 0 ≤ (d:ℝ) * Real.log p / 2)] at ht
    unfold B
    nlinarith [Nat.cast_nonneg (α := ℝ) d, abs_nonneg c]
  have hbase (j k : ℕ) :
      r ^ (primeShift u w j k + u + w) *
          |rationalForm {p} U V (c - primeShift u w j k * Real.log p / 2)| ≤
      (((primeShift u w j k:ℝ)+1)*r ^ primeShift u w j k) * (A*B) := by
    have hw : r ^ (primeShift u w j k + u + w) ≤ r ^ primeShift u w j k := by
      rw [add_assoc,pow_add]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr.le hr'.le)
    exact (mul_le_mul hw (hrow _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  calc
    _ ≤ ∑ _j ∈ Finset.range M, (2 * (1-r)⁻¹ ^ 2) * (A*B) := by
      refine Finset.sum_le_sum fun j _ => ?_
      refine (Finset.sum_le_sum fun k _ => hbase j k).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (primeShift_sum hr hr' M u w j) (mul_nonneg hA hB)
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,A,B,mul_assoc]

#print axioms primeForm_block_bound

end RiemannResearch.Analysis.FZInterval
