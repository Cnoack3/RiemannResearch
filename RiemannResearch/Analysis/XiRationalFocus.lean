import RiemannResearch.Analysis.PrimeXiResolventReadings
import RiemannResearch.Analysis.XiPrimeDividedDifferences
import RiemannResearch.Analysis.RealXiPrimeCountBudget
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroHorizontalEnergy
import RiemannResearch.Analysis.InterlacedXiKernels
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational kernels focusing on one squared ordinate

The question asks to extend the 56 real readings in `ParetoGramHeight`.
We keep the prime resolvents of
`PrimeXiResolventReadings`, replacing the single affine residual by a product
of normalized two-pole factors. Partial fractions in the squared nodes
give an evaluation independent of any list of zeros.
-/

noncomputable section

open Filter Set Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.XiRationalFocus

open ActualZeroOrdinate ActualZeroHorizontalEnergy RealXiPrimeCountBudget
open XiPrimeDividedDifferences InterlacedXiKernels

/-- Increasing nodes in [Q,Q + 1), rational when Q is rational. -/
def node (Q : ℝ) (k : ℕ) : ℝ := Q + 1 - 1 / ((k : ℝ) + 1)

def sqNode (Q : ℝ) (k : ℕ) : ℝ := node Q k ^ 2

lemma node_lower (Q : ℝ) (k : ℕ) : Q ≤ node Q k := by
  unfold node
  have h : 1 / ((k : ℝ) + 1) ≤ 1 :=
    (div_le_iff₀ (by positivity : 0 < (k : ℝ) + 1)).mpr (by simp)
  linarith

lemma sq_lower {Q : ℝ} (hQ : 1 ≤ Q) (k : ℕ) : Q ^ 2 ≤ sqNode Q k :=
  pow_le_pow_left₀ (by linarith) (node_lower Q k) 2

lemma sq_upper {Q : ℝ} (hQ : 1 ≤ Q) (k : ℕ) : sqNode Q k ≤ (Q + 1) ^ 2 := by
  have h := node_lower Q k
  exact pow_le_pow_left₀ (by linarith : 0 ≤ node Q k)
    (by unfold node; exact sub_le_self _ (by positivity)) 2

lemma sq_strict {Q : ℝ} (hQ : 1 ≤ Q) : StrictMono (sqNode Q) := by
  intro i j hij
  have h : node Q i < node Q j := by
    unfold node
    exact sub_lt_sub_left
      (one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast add_lt_add_left hij 1)) _
  unfold sqNode
  nlinarith [node_lower Q i]

lemma den_pos {Q x : ℝ} (hQ : 1 ≤ Q) (hx : 0 ≤ x) (k : ℕ) :
    0 < x + sqNode Q k := by nlinarith [sq_lower hQ k]

/-- A two-pole rational function with value one at the target a. -/
def pair (u v a x : ℝ) : ℝ := 1 - (x - a) ^ 2 / ((x + u) * (x + v))

/-- The first n pairs use exactly the nodes numbered 0 through 2n - 1. -/
def pulse (Q a : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, x => pulse Q a n x * pair (sqNode Q (2 * n)) (sqNode Q (2 * n + 1)) a x

/-- Partial fractions for one pair, acting on two readings. -/
def combine (u v a A B : ℝ) : ℝ := ((v + a) ^ 2 * B - (u + a) ^ 2 * A) / (v - u)

private lemma partial_pair (w x a u v : ℝ) (hu : 0 < x + u) (hv : 0 < x + v)
    (huv : u < v) :
    w * pair u v a x = combine u v a (w / (x + u)) (w / (x + v)) := by
  have hd : 0 < v - u := sub_pos.mpr huv
  unfold combine pair
  field_simp
  ring

private lemma overlay (w x s u : ℝ) (hs : 0 < x + s) (hu : 0 < x + u) (hus : u < s) :
    (w / (x + s) - w / (x + u)) / (u - s) = w / (x + s) / (x + u) := by
  have hd : u - s ≠ 0 := sub_ne_zero.mpr hus.ne
  field_simp
  ring

/-- One extra pole at k, after n pairs. Only 2 * n ≤ k will be used. -/
def read (Q a : ℝ) : ℕ → ℕ → ℝ
  | 0, k => primeReading (node Q k)
  | n + 1, k =>
    combine (sqNode Q (2 * n)) (sqNode Q (2 * n + 1)) a
      ((read Q a n k - read Q a n (2 * n)) / (sqNode Q (2 * n) - sqNode Q k))
      ((read Q a n k - read Q a n (2 * n + 1)) / (sqNode Q (2 * n + 1) - sqNode Q k))

/-- The budget uses 2(n + 1) prime readings, counting the last pair separately
so the summable first pair is present even when n = 0. -/
def budget (Q : ℝ) (n : ℕ) (a : ℝ) : ℝ :=
  combine (sqNode Q (2 * n)) (sqNode Q (2 * n + 1)) a (read Q a n (2 * n)) (read Q a n (2 * n + 1))

private lemma merge {ι : Type*} {f g : ι → ℝ} {A B : ℝ} (hf : HasSum f A)
    (hg : HasSum g B) (u v a : ℝ) :
    HasSum (fun i => combine u v a (f i) (g i)) (combine u v a A B) :=
  ((hg.mul_left ((v + a) ^ 2)).sub (hf.mul_left ((u + a) ^ 2))).div_const (v - u)

private lemma on_line (q y : ℝ) :
    (((q : ℂ) ^ 2 - spectralPoint 0 y)⁻¹).re = 1 / (y ^ 2 + q ^ 2) := by
  have he : (q : ℂ) ^ 2 - spectralPoint 0 y = ((y ^ 2 + q ^ 2 : ℝ) : ℂ) := by
    simp [spectralPoint, mul_pow, Complex.I_sq]
    ring
  rw [he, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]

theorem read_hasSum (rh : RiemannHypothesis) {Q : ℝ} (hQ : 1 ≤ Q) (a : ℝ)
    (n k : ℕ) (hk : 2 * n ≤ k) :
    HasSum (fun z : ActualZero => (zeroMult z.val : ℝ) * pulse Q a n (z.val.im ^ 2) /
      (z.val.im ^ 2 + sqNode Q k)) (read Q a n k) := by
  induction n generalizing k with
  | zero =>
    have h : 1 / 2 ≤ node Q k := by linarith [node_lower Q k]
    rw [read, ← xiReading_eq_primeReading h]
    convert actual_reading_hasSum h using 1
    funext z
    rw [RH_implies_on_line rh z.property, sub_self, on_line, pulse, mul_one, mul_one_div]
    rfl
  | succ n ih =>
    rw [read]
    have ht := ih k (by omega)
    have hl := ih (2 * n) le_rfl
    have hr := ih (2 * n + 1) (by omega)
    convert merge ((ht.sub hl).div_const (sqNode Q (2 * n) - sqNode Q k))
      ((ht.sub hr).div_const (sqNode Q (2 * n + 1) - sqNode Q k))
      (sqNode Q (2 * n)) (sqNode Q (2 * n + 1)) a using 1
    funext z
    have hp := den_pos hQ (sq_nonneg z.val.im)
    rw [overlay _ _ _ _ (hp k) (hp (2 * n)) (sq_strict hQ (by omega)),
        overlay _ _ _ _ (hp k) (hp (2 * n + 1)) (sq_strict hQ (by omega)),
        ← partial_pair _ _ _ _ _ (hp (2 * n)) (hp (2 * n + 1)) (sq_strict hQ (by omega)),
        pulse]
    ring

/-- Exact identity. Both signs of the ordinate are present, with the actual
analytic multiplicity and no remainder from truncating the zero sum. -/
theorem budget_hasSum (rh : RiemannHypothesis) {Q : ℝ} (hQ : 1 ≤ Q) (n : ℕ) (a : ℝ) :
    HasSum (fun z : ActualZero => (zeroMult z.val : ℝ) * pulse Q a (n + 1) (z.val.im ^ 2))
      (budget Q n a) := by
  unfold budget
  convert merge (read_hasSum rh hQ a n (2 * n) le_rfl)
    (read_hasSum rh hQ a n (2 * n + 1) (by omega)) _ _ a using 1
  funext z
  have hp := den_pos hQ (sq_nonneg z.val.im)
  rw [pulse, ← mul_assoc]
  exact partial_pair _ _ _ _ _ (hp _) (hp _) (sq_strict hQ (by omega))

private lemma continuous_read (Q : ℝ) (n k : ℕ) : Continuous (fun a => read Q a n k) := by
  induction n generalizing k with
  | zero => simp only [read]; exact continuous_const
  | succ n ih =>
    simp only [read, combine]
    have hk := ih k
    have hi := ih (2 * n)
    have hj := ih (2 * n + 1)
    fun_prop

theorem continuous_budget (Q : ℝ) (n : ℕ) : Continuous (budget Q n) := by
  unfold budget combine
  have hi := continuous_read Q n (2 * n)
  have hj := continuous_read Q n (2 * n + 1)
  fun_prop

/-- Response of the intermediate recursion to a unit input at node i. -/
def coeffRead (Q a : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, k, i => if i = k then 1 else 0
  | n + 1, k, i => combine (sqNode Q (2 * n)) (sqNode Q (2 * n + 1)) a
      ((coeffRead Q a n k i - coeffRead Q a n (2 * n) i) / (sqNode Q (2 * n) - sqNode Q k))
      ((coeffRead Q a n k i - coeffRead Q a n (2 * n + 1) i) / (sqNode Q (2 * n + 1) - sqNode Q k))

/-- The multiplier of the i-th reading in the signed budget. -/
def coeff (Q : ℝ) (n : ℕ) (a : ℝ) (i : ℕ) : ℝ :=
  combine (sqNode Q (2 * n)) (sqNode Q (2 * n + 1)) a
    (coeffRead Q a n (2 * n) i) (coeffRead Q a n (2 * n + 1) i)

private lemma merge_sum (s : Finset ℕ) (u v a : ℝ) (f g w : ℕ → ℝ) :
    (∑ i ∈ s, combine u v a (f i) (g i) * w i) =
      combine u v a (∑ i ∈ s, f i * w i) (∑ i ∈ s, g i * w i) := by
  simp only [combine, div_mul_eq_mul_div, sub_mul, mul_assoc, ← Finset.sum_div,
    Finset.sum_sub_distrib, ← Finset.mul_sum]

private lemma overlay_sum (s : Finset ℕ) (d : ℝ) (f g w : ℕ → ℝ) :
    (∑ i ∈ s, (f i - g i) / d * w i) =
      ((∑ i ∈ s, f i * w i) - (∑ i ∈ s, g i * w i)) / d := by
  simp only [div_mul_eq_mul_div, sub_mul, ← Finset.sum_div, Finset.sum_sub_distrib]

private theorem read_eq_sum (Q a : ℝ) (N n k : ℕ) (hk : 2 * n ≤ k) (hN : k < N) :
    read Q a n k =
      ∑ i ∈ Finset.range N, coeffRead Q a n k i * primeReading (node Q i) := by
  induction n generalizing k with
  | zero =>
    simp [read, coeffRead, ite_mul, hN]
  | succ n ih =>
    simp only [read, coeffRead]
    rw [merge_sum, overlay_sum, overlay_sum,
      ← ih k (by omega) hN, ← ih (2 * n) le_rfl (by omega),
      ← ih (2 * n + 1) (by omega) (by omega)]

/-- Exact signed linear combination. -/
theorem budget_eq_sum (Q : ℝ) (n : ℕ) (a : ℝ) :
    budget Q n a =
      ∑ i ∈ Finset.range (2 * (n + 1)), coeff Q n a i * primeReading (node Q i) := by
  unfold budget coeff
  rw [merge_sum, ← read_eq_sum Q a _ _ _ le_rfl (by omega),
    ← read_eq_sum Q a _ _ _ (by omega) (by omega)]

/-- A rigorous upper bound from two-sided errors, including sign changes. -/
theorem budget_le_enclosure (Q : ℝ) (n : ℕ) (a : ℝ) (v e : ℕ → ℝ)
    (h : ∀ i < 2 * (n + 1), |primeReading (node Q i) - v i| ≤ e i) :
    budget Q n a ≤
      ∑ i ∈ Finset.range (2 * (n + 1)), (coeff Q n a i * v i + |coeff Q n a i| * e i) := by
  rw [budget_eq_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have he := mul_le_mul_of_nonneg_left (h i (Finset.mem_range.mp hi)) (abs_nonneg (coeff Q n a i))
  rw [← abs_mul] at he
  linarith [(le_abs_self _).trans he]

section Field

variable (K : Subfield ℝ) {Q a : ℝ}

lemma natural_mem (i : ℕ) : (i : ℝ) ∈ K := by
  induction i with
  | zero => simpa only [Nat.cast_zero] using K.zero_mem
  | succ i ih =>
    rw [Nat.cast_succ]
    exact K.add_mem ih K.one_mem

lemma node_mem (hQ : Q ∈ K) (i : ℕ) : node Q i ∈ K :=
  K.sub_mem (K.add_mem hQ K.one_mem)
    (K.div_mem K.one_mem (K.add_mem (natural_mem K i) K.one_mem))

lemma sqNode_mem (hQ : Q ∈ K) (i : ℕ) : sqNode Q i ∈ K :=
  K.pow_mem (node_mem K hQ i) 2

private lemma combine_mem {u v A B : ℝ} (hu : u ∈ K) (hv : v ∈ K)
    (ha : a ∈ K) (hA : A ∈ K) (hB : B ∈ K) : combine u v a A B ∈ K :=
  K.div_mem (K.sub_mem (K.mul_mem (K.pow_mem (K.add_mem hv ha) 2) hB)
    (K.mul_mem (K.pow_mem (K.add_mem hu ha) 2) hA)) (K.sub_mem hv hu)

lemma coeffRead_mem (hQ : Q ∈ K) (ha : a ∈ K) (n k i : ℕ) : coeffRead Q a n k i ∈ K := by
  have hu := sqNode_mem K hQ
  induction n generalizing k with
  | zero =>
    rw [coeffRead]
    split
    · exact K.one_mem
    · exact K.zero_mem
  | succ n ih =>
    rw [coeffRead]
    exact combine_mem K (hu _) (hu _) ha
      (K.div_mem (K.sub_mem (ih _) (ih _)) (K.sub_mem (hu _) (hu _)))
      (K.div_mem (K.sub_mem (ih _) (ih _)) (K.sub_mem (hu _) (hu _)))

/-- In particular the coefficients lie in the prime subfield when Q and
a do. The real readings require separate enclosures. -/
theorem coeff_mem (hQ : Q ∈ K) (ha : a ∈ K) (n i : ℕ) : coeff Q n a i ∈ K :=
  combine_mem K (sqNode_mem K hQ _) (sqNode_mem K hQ _) ha
    (coeffRead_mem K hQ ha n _ i) (coeffRead_mem K hQ ha n _ i)

end Field

section Concentration

variable {Q a x : ℝ}

private lemma square_gap (ha : a ∈ Icc 0 (Q ^ 2)) (hx : 0 ≤ x) :
    (x - a) ^ 2 ≤ (x + Q ^ 2) ^ 2 := by
  rw [sq_le_sq]
  exact (abs_le.mpr ⟨by linarith [ha.2], by linarith [ha.1, sq_nonneg Q]⟩ :
    |x - a| ≤ x + Q ^ 2).trans (le_abs_self _)

lemma pair_nonneg (hQ : 1 ≤ Q) (ha : a ∈ Icc 0 (Q ^ 2)) (hx : 0 ≤ x) (i j : ℕ) :
    0 ≤ pair (sqNode Q i) (sqNode Q j) a x := by
  apply sub_nonneg.mpr
  rw [div_le_iff₀ (mul_pos (den_pos hQ hx i) (den_pos hQ hx j)), one_mul]
  refine (square_gap ha hx).trans ?_
  rw [sq]
  exact mul_le_mul (by linarith [sq_lower hQ i]) (by linarith [sq_lower hQ j])
    (by positivity) (den_pos hQ hx i).le

theorem pulse_nonneg (hQ : 1 ≤ Q) (ha : a ∈ Icc 0 (Q ^ 2)) (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ pulse Q a n x := by
  induction n with
  | zero => rw [pulse]; norm_num
  | succ n ih => rw [pulse]; exact mul_nonneg ih (pair_nonneg hQ ha hx _ _)

theorem pulse_anti (hQ : 1 ≤ Q) (ha : a ∈ Icc 0 (Q ^ 2)) (hx : 0 ≤ x) :
    Antitone (fun n => pulse Q a n x) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [pulse]
  apply mul_le_of_le_one_right (pulse_nonneg hQ ha hx n)
  exact sub_le_self _ (div_nonneg (sq_nonneg _) (mul_pos (den_pos hQ hx _) (den_pos hQ hx _)).le)

theorem budget_anti (rh : RiemannHypothesis) (hQ : 1 ≤ Q) (ha : a ∈ Icc 0 (Q ^ 2)) :
    Antitone (fun n => budget Q n a) := by
  intro i j hij
  refine hasSum_le ?_ (budget_hasSum rh hQ j a) (budget_hasSum rh hQ i a)
  intro z
  exact mul_le_mul_of_nonneg_left
    (pulse_anti hQ ha (sq_nonneg z.val.im) (Nat.succ_le_succ hij)) (by positivity)

theorem pulse_center (Q a : ℝ) (n : ℕ) : pulse Q a n a = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pulse, pair, ih]

/-- Quantitative decay at every off-center point. -/
theorem pulse_le_geometric (hQ : 1 ≤ Q) (ha : a ∈ Icc 0 (Q ^ 2)) (hx : 0 ≤ x) (n : ℕ) :
    pulse Q a n x ≤ (1 - (x - a) ^ 2 / (x + (Q + 1) ^ 2) ^ 2) ^ n := by
  induction n with
  | zero => simp [pulse]
  | succ n ih =>
    rw [pulse, pow_succ]
    refine mul_le_mul ih ?_ (pair_nonneg hQ ha hx _ _) ((pulse_nonneg hQ ha hx n).trans ih)
    apply sub_le_sub_left
    apply div_le_div_of_nonneg_left (sq_nonneg _)
      (mul_pos (den_pos hQ hx _) (den_pos hQ hx _))
    rw [sq (x + (Q + 1) ^ 2)]
    exact mul_le_mul (add_le_add le_rfl (sq_upper hQ _)) (add_le_add le_rfl (sq_upper hQ _))
      (den_pos hQ hx _).le (by positivity)

theorem pulse_tendsto (hQ : 1 ≤ Q) (ha : a ∈ Icc 0 (Q ^ 2)) (hx : 0 ≤ x) (hne : x ≠ a) :
    Tendsto (fun n => pulse Q a n x) atTop (𝓝 0) := by
  have h0 := (pulse_nonneg hQ ha hx 1).trans (pulse_le_geometric hQ ha hx 1)
  rw [pow_one] at h0
  have h1 : 1 - (x - a) ^ 2 / (x + (Q + 1) ^ 2) ^ 2 < 1 :=
    sub_lt_self _ (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by positivity))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1)
    (pulse_nonneg hQ ha hx) (pulse_le_geometric hQ ha hx)

/-- The mass of a single squared ordinate, counting both signs. -/
def atom (a : ℝ) : ℝ :=
  ∑' z : ActualZero, if z.val.im ^ 2 = a then (zeroMult z.val : ℝ) else 0

theorem budget_tendsto (rh : RiemannHypothesis) (hQ : 1 ≤ Q) (ha : a ∈ Icc 0 (Q ^ 2)) :
    Tendsto (fun n => budget Q n a) atTop (𝓝 (atom a)) := by
  simp_rw [← (budget_hasSum rh hQ _ a).tsum_eq]
  unfold atom
  apply tendsto_tsum_of_dominated_convergence (budget_hasSum rh hQ 0 a).summable
  · intro z
    by_cases he : z.val.im ^ 2 = a
    · simp only [he, pulse_center, mul_one, if_true]
      exact tendsto_const_nhds
    · rw [if_neg he]
      simpa only [Function.comp_apply, mul_zero] using!
        ((pulse_tendsto hQ ha (sq_nonneg z.val.im) he).comp
          (tendsto_add_atTop_nat 1)).const_mul (zeroMult z.val : ℝ)
  · exact Eventually.of_forall fun n z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
        (pulse_nonneg hQ ha (sq_nonneg z.val.im) _))]
      exact mul_le_mul_of_nonneg_left
        (pulse_anti hQ ha (sq_nonneg z.val.im) (Nat.succ_le_succ (Nat.zero_le n))) (by positivity)

end Concentration

/-- info: 'RiemannResearch.Analysis.XiRationalFocus.budget_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms budget_tendsto

end RiemannResearch.Analysis.XiRationalFocus
