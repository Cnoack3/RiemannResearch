import RiemannResearch.Analysis.TwinWireInteraction
import RiemannResearch.Analysis.JacobiMaskedCopy
import RiemannResearch.NumberTheory.PrimeNumberTheorem.Consequences
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Count
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
# Shared sign labels and doubling chains

Source: Mixed papers 4738 and 4785, Five First Moments, p. 5. We use
JacobiMaskedCopy's label flattening. Both tests at a prime see the same
bit. Different primes have separate bits.

The analytic input is the prime density for g = 4 and t = 2 in
P. Moree, Near-primitive roots, Theorem 3, (4)-(5),
https://arxiv.org/abs/1112.5090. Its derivation from the Dedekind GRH
is external. No existence of new twin starts is asserted.
-/

noncomputable section
open Filter Finset Asymptotics
open scoped Topology
namespace RiemannResearch.Analysis.TwinSignTensor
open TwinWireInteraction JacobiGap
open RiemannResearch.NumberTheory.PrimeNumberTheorem

def plus (p : ℕ) : Prop := 2 < p ∧ orderOf (2 : ZMod p) = p - 1
def minus (p : ℕ) : Prop := 2 < p ∧ orderOf (-2 : ZMod p) = p - 1
def indexTwo (p : ℕ) : Prop := 2 < p ∧ orderOf (4 : ZMod p) = (p - 1) / 2

open Classical in
def readSign (P : Prop) (b : Bool) : Bool := if P then b else false

def pair (p : ℕ) (b : Bool) : Bool × Bool :=
  (readSign (plus p) b, readSign (minus p) b)

def labels (p : ℕ) := bits.image (pair p)

open Classical in
theorem label_size (p : ℕ) :
    (labels p).card = (if plus p ∨ minus p then 2 else 1) := by
  classical
  by_cases hp : plus p <;> by_cases hn : minus p <;>
    simp [labels, bits, pair, readSign, hp, hn]

def label (p : ℕ) (b : Bool) : ↥(labels p) :=
  ⟨pair p b, mem_image.mpr ⟨b, by cases b <;> simp [bits], rfl⟩⟩

theorem onto_label (p : ℕ) : Function.Surjective (label p) := by
  intro t
  obtain ⟨b,_,hb⟩ := mem_image.mp t.property
  exact ⟨b, Subtype.ext hb⟩

/-- One input per prime and two outputs reading the same input. -/
def jointLabel (D : Finset ℕ) (b : ↥D → Bool) : ∀ p : ↥D, ↥(labels p.val) :=
  fun p => label p.val (b p)

theorem tensor_rank (F : Type) [Field F] (D : Finset ℕ) :
    (labelMatrix F (jointLabel D)).rank = ∏ p ∈ D, (labels p).card := by
  classical
  have hs : Function.Surjective (jointLabel D) := by
    intro y
    choose b hb using fun p : ↥D => onto_label p.val (y p)
    exact ⟨b, funext hb⟩
  rw [rank_labels F (jointLabel D) hs, Fintype.card_pi]
  simp only [Fintype.card_coe]
  exact Finset.prod_attach D (fun p => (labels p).card)

/-- The two signs are a single index-two condition after squaring. -/
theorem signs {p : ℕ} (hp : p.Prime) :
    plus p ∨ minus p ↔ indexTwo p := by
  by_cases h : 2 < p
  · let : Fact p.Prime := ⟨hp⟩
    let m := (p - 1) / 2
    have h2 : 2 * m = p - 1 := by
      obtain ⟨r,hr⟩ := hp.odd_of_ne_two (by omega)
      unfold m
      omega
    have hm : 0 < m := by omega
    have half (g : ZMod p) (hg : g^2 = 4) (ho : orderOf g = p - 1) :
        orderOf (4 : ZMod p) = m := by
      apply Nat.dvd_antisymm
      · apply orderOf_dvd_of_pow_eq_one
        rw [← hg, ← pow_mul, h2, ← ho, pow_orderOf_eq_one]
      · have hd : orderOf g ∣ 2 * orderOf (4 : ZMod p) := by
          apply orderOf_dvd_of_pow_eq_one
          rw [pow_mul, hg, pow_orderOf_eq_one]
        rw [ho, ← h2] at hd
        exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd
    have he : (2 : ZMod p)^2 = 4 := by norm_num
    have he' : (-2 : ZMod p)^2 = 4 := by rw [neg_sq,he]
    constructor
    · rintro (⟨_,h₁⟩|⟨_,h₂⟩)
      · exact ⟨h,half 2 he h₁⟩
      · exact ⟨h,half (-2) he' h₂⟩
    · rintro ⟨_,h₄⟩
      change orderOf (4 : ZMod p) = m at h₄
      have whole (g : ZMod p) (hg : g^2 = 4) (hn : g^m = -1) :
          orderOf g = p - 1 := by
        have ha : m ∣ orderOf g := by
          rw [← h₄]
          apply orderOf_dvd_of_pow_eq_one
          rw [← hg, pow_right_comm, pow_orderOf_eq_one, one_pow]
        have hb : orderOf g ∣ 2 * m := by
          apply orderOf_dvd_of_pow_eq_one
          rw [pow_mul, hg, ← h₄, pow_orderOf_eq_one]
        have hne : orderOf g ≠ m := by
          intro e
          rw [← e, pow_orderOf_eq_one] at hn
          have hzero : (2 : ZMod p) = 0 := by
            calc
              (2 : ZMod p) = 1 + 1 := by norm_num
              _ = 0 := by calc
                (1 : ZMod p) + 1 = -1 + 1 := congrArg (fun x : ZMod p => x + 1) hn
                _ = 0 := neg_add_cancel _
          have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hzero)
          exact (not_lt_of_ge (Nat.le_of_dvd (by decide) hd)) h
        have hpos : 0 < orderOf g := Nat.pos_of_dvd_of_pos hb (by omega)
        have hle := Nat.le_of_dvd (by omega : 0 < 2 * m) hb
        have hge := Nat.le_of_dvd hpos ha
        have hh := Nat.le_of_dvd (by omega : 0 < orderOf g - m) (Nat.dvd_sub ha (dvd_refl m))
        omega
      have hs : ((2 : ZMod p)^m)^2 = 1 := by
        rw [pow_right_comm, he, ← h₄, pow_orderOf_eq_one]
      rcases sq_eq_one_iff.mp hs with e|e
      · have hm' : Odd m := by
          rcases Nat.even_or_odd m with ⟨r,hr⟩|ho
          · have hd : orderOf (4 : ZMod p) ∣ r := by
              apply orderOf_dvd_of_pow_eq_one
              rw [← he, ← pow_mul, two_mul, ← hr, e]
            rw [h₄] at hd
            have := Nat.le_of_dvd (by omega : 0 < r) hd
            omega
          · exact ho
        exact Or.inr ⟨h,whole (-2) he' (by rw [hm'.neg_pow, e])⟩
      · exact Or.inl ⟨h,whole 2 he e⟩
  · simp [plus, minus, indexTwo, h]

private theorem no_square {p n : ℕ} [Fact p.Prime] (hl : p < n - 1)
    (hm : (n - 1).Prime) (hp : (n + 1).Prime) :
    (n : ZMod p)^2 ≠ 1 := by
  have pp : p.Prime := Fact.out
  have nn (z : ℕ) (hz : z.Prime) (hlt : p < z) : (z : ZMod p) ≠ 0 :=
    fun e => pp.coprime_iff_not_dvd.mp ((Nat.coprime_primes pp hz).mpr hlt.ne)
      ((ZMod.natCast_eq_zero_iff z p).mp e)
  intro e
  rcases sq_eq_one_iff.mp e with h|h
  · apply nn _ hm hl
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, h, sub_self]
  · apply nn _ hp (by omega)
    rw [Nat.cast_add, Nat.cast_one, h, neg_add_cancel]

def Chain (k L : ℕ) : Prop :=
  0 < k ∧ ∀ j < L, (6 * k * 2^j - 1).Prime ∧ (6 * k * 2^j + 1).Prime

/-- Euler's half exponent already breaks a chain. -/
theorem euler_bound {k L : ℕ} (hc : Chain k L) : 2 * L ≤ 6 * k - 2 := by
  have hk := hc.1
  by_contra! he
  let p := 6 * k - 1
  have hp : p.Prime := by simpa only [pow_zero, mul_one] using (hc.2 0 (by omega)).1
  let : Fact p.Prime := ⟨hp⟩
  let m := 3 * k - 1
  have hm : m < L := by unfold m; omega
  have hm' : 0 < m := by unfold m; omega
  have h2 : m * 2 = p - 1 := by unfold m p; omega
  have hlarge : 2 < p := by unfold p; omega
  have hne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact (Nat.not_le_of_lt hlarge) (Nat.le_of_dvd (by decide) hd)
  have hh : p < 6 * k * 2^m - 1 := by
    have := Nat.mul_lt_mul_of_pos_left (one_lt_pow₀ (by decide : (1 : ℕ) < 2) hm'.ne')
      (show 0 < 6 * k by omega)
    unfold p
    omega
  have h0 : ((6 * k : ℕ) : ZMod p) = 1 := by
    rw [show 6 * k = p + 1 by unfold p; omega, Nat.cast_add, ZMod.natCast_self,
      Nat.cast_one, zero_add]
  apply no_square hh (hc.2 m hm).1 (hc.2 m hm).2
  rw [Nat.cast_mul, h0, one_mul, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, h2,
    ZMod.pow_card_sub_one_eq_one hne]

/-- The square of the inverse lies in the single orbit generated by 4. -/
theorem orbit_hit {p : ℕ} [Fact p.Prime] (hi : indexTwo p) (x : ZMod p) (hx : x ≠ 0) :
    ∃ j < (p - 1) / 2, (x * 2^j)^2 = 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨hlt,hord⟩ := hi
  let m := (p - 1) / 2
  have h2 : 2 * m = p - 1 := by
    obtain ⟨r,hr⟩ := hp.odd_of_ne_two (by omega)
    unfold m
    omega
  have hm : 0 < m := by omega
  let : NeZero m := ⟨hm.ne'⟩
  have hr : IsPrimitiveRoot (4 : ZMod p) m := IsPrimitiveRoot.iff_orderOf.mpr hord
  have he : (x⁻¹ ^ 2) ^ m = 1 := by
    rw [← pow_mul, h2, ZMod.pow_card_sub_one_eq_one (inv_ne_zero hx)]
  obtain ⟨j,hj,hpow⟩ := hr.eq_pow_of_pow_eq_one he
  refine ⟨j,hj,?_⟩
  rw [mul_pow, pow_right_comm (2 : ZMod p) j 2, show (2 : ZMod p)^2 = 4 by norm_num,
    hpow, ← mul_pow, mul_inv_cancel₀ hx, one_pow]

/-- Each selected odd prime at most twice the chain length divides its center. -/
theorem forced {p k L : ℕ} (hc : Chain k L) (hp : p.Prime)
    (hi : indexTwo p) (hl : p ≤ 2 * L) : p ∣ 6 * k := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_zero_iff]
  by_contra hn
  obtain ⟨j,hj,hx⟩ := orbit_hit hi _ hn
  have hlt : j < L := by omega
  have he := euler_bound hc
  have hs := Nat.le_mul_of_pos_right (6 * k) (show 0 < (2 : ℕ)^j by positivity)
  apply no_square (p := p) (n := 6 * k * 2^j) (by omega) (hc.2 j hlt).1 (hc.2 j hlt).2
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact hx

/-- The primes in the tensor, including the inactive coordinate at 2. -/
def primesUp (n : ℕ) := (range (n + 1)).filter Nat.Prime

open Classical in
def selected (n : ℕ) := (primesUp n).filter indexTwo

theorem mem_primes {n p : ℕ} : p ∈ primesUp n ↔ p ≤ n ∧ p.Prime := by
  simp [primesUp]

theorem mem_selected {n p : ℕ} :
    p ∈ selected n ↔ p ≤ n ∧ p.Prime ∧ indexTwo p := by
  classical
  simp [selected, mem_primes, and_assoc]

/-- The two sign wires contribute rank two even when both transmit. -/
theorem rank_exact (F : Type) [Field F] (n : ℕ) :
    (labelMatrix F (jointLabel (primesUp n))).rank = 2 ^ (selected n).card := by
  classical
  rw [tensor_rank]
  calc
    _ = ∏ p ∈ primesUp n, (if indexTwo p then (2 : ℕ) else 1) := by
      refine prod_congr rfl fun p hp => ?_
      simp only [label_size, signs (mem_primes.mp hp).2]
    _ = 2 ^ (selected n).card := by
      unfold selected
      rw [← prod_filter, prod_const]

def weight (n : ℕ) : ℝ := ∑ p ∈ selected n, Real.log p

theorem weighted_log_rank (F : Type) [Field F] (n : ℕ) :
    (∑ p ∈ primesUp n, Real.log (labelMatrix F (label p)).rank * Real.log p) =
      Real.log 2 * weight n := by
  classical
  unfold weight selected
  rw [sum_filter, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [rank_labels F _ (onto_label p), Fintype.card_coe]
  simp only [label_size, signs (mem_primes.mp hp).2]
  by_cases hi : indexTwo p <;> simp [hi]

private theorem prime_product (D : Finset ℕ) (n : ℕ)
    (hp : ∀ p ∈ D, Nat.Prime p) (hd : ∀ p ∈ D, p ∣ n) :
    (∏ p ∈ D, p) ∣ n := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a D ha ih =>
    have hp' : ∀ b ∈ D, Nat.Prime b := fun b hb => hp b (mem_insert_of_mem hb)
    have hc : Nat.Coprime a (∏ b ∈ D, b) := by
      rw [Nat.coprime_prod_right_iff]
      intro b hb
      exact (Nat.coprime_primes (hp a (mem_insert_self _ _)) (hp' b hb)).mpr
        (fun h => ha (h.symm ▸ hb))
    rw [prod_insert ha]
    exact hc.mul_dvd_of_dvd_of_dvd (hd a (mem_insert_self _ _))
      (ih hp' (fun b hb => hd b (mem_insert_of_mem hb)))

theorem product_dvd {k L : ℕ} (hc : Chain k L) :
    (∏ p ∈ selected (2 * L), p) ∣ 6 * k := by
  apply prime_product
  · exact fun p hp => (mem_selected.mp hp).2.1
  · intro p hp
    obtain ⟨hl,hpr,hi⟩ := mem_selected.mp hp
    exact forced hc hpr hi hl

theorem chain_weight {k L : ℕ} (hc : Chain k L) :
    weight (2 * L) ≤ Real.log (6 * (k : ℝ)) := by
  have h := Nat.le_of_dvd (show 0 < 6 * k by have := hc.1; omega) (product_dvd hc)
  have hp (p : ℕ) (hs : p ∈ selected (2 * L)) : 0 < p := (mem_selected.mp hs).2.1.pos
  have hh : (∏ p ∈ selected (2 * L), (p : ℝ)) ≤ 6 * (k : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast h
  have ht (p : ℕ) (hs : p ∈ selected (2 * L)) : 0 < (p : ℝ) := by
    exact_mod_cast hp p hs
  unfold weight
  rw [← Real.log_prod (fun p hs => (ht p hs).ne')]
  exact Real.log_le_log (prod_pos ht) hh

/-! ### From relative prime density to the logarithmic weight -/

private theorem little_one {c : ℝ → ℝ}
    (hc : c =o[atTop] (fun _ => (1 : ℝ))) :
    Tendsto (fun n : ℕ => c n) atTop (𝓝 0) := by
  rw [Asymptotics.isLittleO_iff_tendsto (by simp)] at hc
  simp only [div_one] at hc
  exact hc.comp tendsto_natCast_atTop_atTop

private theorem pi_card (n : ℕ) : n.primeCounting = (primesUp n).card := by
  unfold primesUp
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

private theorem pi_limit :
    Tendsto (fun n : ℕ => (n.primeCounting : ℝ) * Real.log n / n) atTop (𝓝 1) := by
  obtain ⟨c,hc,he⟩ := pi_alt
  have hh := (tendsto_const_nhds (x := (1 : ℝ))).add (little_one hc)
  rw [add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have ht := he n
  rw [Nat.floor_natCast] at ht
  have hu : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hl := (Real.log_pos hu).ne'
  have hn' : (n : ℝ) ≠ 0 := by linarith
  rw [ht]
  field_simp

private theorem theta_limit :
    Tendsto (fun n : ℕ => (∑ p ∈ primesUp n, Real.log p) / (n : ℝ)) atTop (𝓝 1) := by
  obtain ⟨c,hc,_,he⟩ := chebyshev_asymptotic''
  have hh := (tendsto_const_nhds (x := (1 : ℝ))).add (little_one (hc 1 one_pos))
  rw [add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hu : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ht := he n hu
  rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast] at ht
  have hs : Icc 0 n = range (n + 1) := by ext p; simp
  rw [hs] at ht
  unfold primesUp
  rw [ht]
  field_simp

/-- The analytic hypothesis refers to unweighted counts of actual primes. -/
def Density (d : ℝ) : Prop :=
  Tendsto (fun n : ℕ => ((selected n).card : ℝ) / (n.primeCounting : ℝ)) atTop (𝓝 d)

/-- Exact defect decomposition. The complementary primes pay the remaining loss. -/
def defect (S : Finset ℕ) (n : ℕ) :=
  ∑ p ∈ S, (Real.log n - Real.log p)

theorem defect_split (n : ℕ) :
    (n.primeCounting : ℝ) * Real.log n - (∑ p ∈ primesUp n, Real.log p) =
      ((selected n).card : ℝ) * Real.log n - weight n +
        defect (primesUp n \ selected n) n := by
  classical
  have hs : selected n ⊆ primesUp n := filter_subset _ _
  have he : (∑ p ∈ primesUp n \ selected n, (Real.log n - Real.log p)) +
      (∑ p ∈ selected n, (Real.log n - Real.log p)) =
      ∑ p ∈ primesUp n, (Real.log n - Real.log p) := sum_sdiff hs
  rw [add_comm] at he
  unfold defect weight
  rw [pi_card]
  have hu (D : Finset ℕ) : (∑ p ∈ D, (Real.log n - Real.log p)) =
      (D.card : ℝ) * Real.log n - ∑ p ∈ D, Real.log p := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  rw [hu (primesUp n), hu (selected n)] at he
  exact he.symm

private theorem defect_nonneg {S : Finset ℕ} {n : ℕ} (hs : S ⊆ primesUp n) :
    0 ≤ defect S n := by
  apply sum_nonneg
  intro p hp
  obtain ⟨hl,hpr⟩ := mem_primes.mp (hs hp)
  exact sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast hl))

theorem density_weight {d : ℝ} (hd : Density d) :
    Tendsto (fun n : ℕ => weight n / n) atTop (𝓝 d) := by
  classical
  unfold Density at hd
  have hu : Tendsto (fun n : ℕ => ((selected n).card : ℝ) * Real.log n / n)
      atTop (𝓝 d) := by
    have hh := hd.mul pi_limit
    rw [mul_one] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hp : 0 < n.primeCounting := by
      rw [pi_card, card_pos]
      exact ⟨2,mem_primes.mpr ⟨hn,Nat.prime_two⟩⟩
    have hp' : (n.primeCounting : ℝ) ≠ 0 := by positivity
    field_simp
  have hlow := hu.sub (pi_limit.sub theta_limit)
  rw [sub_self, sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hu ?_ ?_
  · filter_upwards with n
    rw [← sub_div, ← sub_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have he := defect_split n
    have h0 := defect_nonneg (sdiff_subset : primesUp n \ selected n ⊆ primesUp n)
    linarith
  · filter_upwards with n
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have h0 := defect_nonneg (show selected n ⊆ primesUp n from filter_subset _ _)
    simpa only [defect, sum_sub_distrib, sum_const, nsmul_eq_mul, sub_nonneg, weight] using h0

/-! ### The constant and the precise external input -/

def factor (p : ℕ) : ℝ := 1 - 1 / ((p : ℝ) * (p - 1 : ℝ))

def eulerProduct (n : ℕ) := ∏ p ∈ primesUp n, factor p

private theorem euler_step (n : ℕ) :
    eulerProduct (n + 1) = eulerProduct n *
      (if (n + 1).Prime then factor (n + 1) else 1) := by
  unfold eulerProduct primesUp
  rw [prod_filter, prod_filter, prod_range_succ]

private theorem factor_ge {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ factor (n + 1) ∧ factor (n + 1) ≤ 1 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  simp only [factor, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  have hu : 1 ≤ ((n : ℝ) + 1) * n := by nlinarith
  constructor
  · exact sub_nonneg.mpr (div_le_self zero_le_one hu)
  · exact sub_le_self _ (by positivity)

private theorem product_lower (n : ℕ) :
    (1 : ℝ) / 4 + 1 / (2 * ((n + 2 : ℕ) : ℝ)) ≤ eulerProduct (n + 2) := by
  induction n with
  | zero =>
    have h : primesUp 2 = {2} := by
      unfold primesUp
      decide
    norm_num [eulerProduct, h, factor]
  | succ n ih =>
    rw [show n + 1 + 2 = n + 2 + 1 by omega, euler_step]
    let m := n + 2
    have hm : 2 ≤ m := by unfold m; omega
    have hu : (2 : ℝ) ≤ m := by exact_mod_cast hm
    change (1 : ℝ) / 4 + 1 / (2 * (↑(m + 1) : ℝ)) ≤ eulerProduct m * _
    have hc : (1 : ℝ) / 4 + 1 / (2 * m) ≤ eulerProduct m := ih
    have hpos : 0 ≤ eulerProduct m := (by positivity : (0 : ℝ) ≤ 1 / 4 + 1 / (2 * m)).trans hc
    calc
      _ ≤ ((1 : ℝ) / 4 + 1 / (2 * m)) * factor (m + 1) := by
        simp only [factor, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        have h0 : (0 : ℝ) < m := by linarith
        field_simp
        nlinarith
      _ ≤ eulerProduct m * factor (m + 1) :=
        mul_le_mul_of_nonneg_right hc (factor_ge hm).1
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hpos
        split
        · exact le_rfl
        · exact (factor_ge hm).2

def artin : ℝ := ⨅ n : ℕ, eulerProduct (n + 2)

theorem artin_pos : 0 < artin := by
  have hh : (1 : ℝ) / 4 ≤ artin :=
    le_ciInf fun n => le_trans
      (le_add_of_nonneg_right (by positivity : (0 : ℝ) ≤ 1 / (2 * ((n + 2 : ℕ) : ℝ))))
      (product_lower n)
  linarith

theorem artin_limit :
    Tendsto (fun n : ℕ => eulerProduct (n + 2)) atTop (𝓝 artin) := by
  have hm : Antitone (fun n : ℕ => eulerProduct (n + 2)) := by
    apply antitone_nat_of_succ_le
    intro n
    change eulerProduct (n + 1 + 2) ≤ eulerProduct (n + 2)
    rw [show n + 1 + 2 = n + 2 + 1 by omega, euler_step]
    have h0 : 0 ≤ eulerProduct (n + 2) :=
      le_trans (b := 1 / 4 + 1 / (2 * ((n + 2 : ℕ) : ℝ))) (by positivity) (product_lower n)
    split
    · exact mul_le_of_le_one_right h0 (factor_ge (by omega : 2 ≤ n + 2)).2
    · rw [mul_one]
  apply tendsto_atTop_ciInf hm
  refine ⟨0, ?_⟩
  rintro _ ⟨n,rfl⟩
  exact le_trans (b := 1 / 4 + 1 / (2 * ((n + 2 : ℕ) : ℝ))) (by positivity) (product_lower n)

/-- Convergence on the right half-plane alone cannot define the GRH predicate.
We require a holomorphic continuation off the pole before testing its zeros. -/
def DedekindGRH : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ Z : ℂ → ℂ,
    DifferentiableOn ℂ Z {s | s ≠ 1} ∧
    (∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s) ∧
    ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2

/-- Local factor in Moree (4) and (5) at g = 4, h = t = 2 and
v₀ = lcm(4,8). The 2-adic correction vanishes since 8 does not divide 4. -/
def moreeFactor : ℝ :=
  (2 / 2^2) * (2^2 - 1) / (2^2 - 2 - 1) *
    (1 + if Nat.lcm 4 8 ∣ 4 then (-1 : ℝ) / 3 else 0)

theorem moree_factor : moreeFactor = 3 / 2 := by
  unfold moreeFactor
  rw [if_neg (by decide : ¬ Nat.lcm 4 8 ∣ 4)]
  norm_num

/-- The remaining external implication for g = 4 and t = 2. -/
def MoreeAtFour : Prop := DedekindGRH → Density (artin * moreeFactor)

/-- The estimate is uniform in all lengths at each sufficiently large start. -/
theorem chain_bound (hd : Density (3 * artin / 2)) {c : ℝ}
    (hc : 1 / (3 * artin) < c) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Chain k L → (L : ℝ) ≤ c * Real.log (6 * (k : ℝ)) := by
  have ha := artin_pos
  have hc' : 0 < c := lt_trans (by positivity) hc
  have hlt := (div_lt_iff₀ (by positivity : 0 < 3 * artin)).mp hc
  have hh : 1 < 2 * c * (3 * artin / 2) := by nlinarith
  have hu := (density_weight hd).const_mul (2 * c)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hu.eventually (Ioi_mem_nhds hh))
  have hlog : Tendsto (fun k : ℕ => Real.log (6 * (k : ℝ))) atTop atTop := by
    have ht : Tendsto (fun k : ℕ => 6 * (k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 6)
    exact Real.tendsto_log_atTop.comp ht
  filter_upwards [hlog.eventually (eventually_ge_atTop ((N : ℝ) / c))] with k hk
  intro L h
  by_cases hsmall : L ≤ N
  · exact (Nat.cast_le.mpr hsmall).trans (by
      rw [mul_comm]; exact (div_le_iff₀ hc').mp hk)
  have hl : 0 < L := by omega
  have hg : 1 < 2 * c * (weight (2 * L) / (↑(2 * L) : ℝ)) := hN (2 * L) (by omega)
  rw [← mul_div_assoc, lt_div_iff₀ (by positivity : (0 : ℝ) < ↑(2 * L : ℕ))] at hg
  push_cast at hg
  linarith [mul_le_mul_of_nonneg_left (chain_weight h) hc'.le]

/-- Separates the actual zero hypothesis from the external analytic implication. -/
theorem conditional_chain_bound (hMoree : MoreeAtFour) (hGRH : DedekindGRH)
    {c : ℝ} (hc : 1 / (3 * artin) < c) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Chain k L → (L : ℝ) ≤ c * Real.log (6 * (k : ℝ)) :=
  chain_bound (by
    rw [show 3 * artin / 2 = artin * moreeFactor by rw [moree_factor]; ring]
    exact hMoree hGRH) hc

/-! ### The observed jump and the first failure of doubling -/

def residue (k : ℕ) := B (3 * k) 3 % 3

def balanced (r : ℕ) : ℤ := if r = 1 then 1 else if r = 2 then -1 else 0

def jump (k : ℕ) : ℤ := balanced ((residue k + 2 * residue (k - 1)) % 3)

def atCenter (k : ℕ) : Prop := (6 * k - 1).Prime ∧ (6 * k + 1).Prime

instance (k : ℕ) : Decidable (atCenter k) := by unfold atCenter; infer_instance

def twinBit (k : ℕ) : ℤ := if atCenter k then 1 else 0

private theorem off_phase {n : ℕ} (hn : 5 ≤ n) (h : n % 3 ≠ 2) :
    ¬(n.Prime ∧ (n + 2).Prime) := fun he => h ((raw_drop_iff hn).mpr he).1

set_option maxHeartbeats 800000 in
-- Separate all endpoint phases before eliminating the modular constraints.
private theorem sampled_step {k : ℕ} (hk : 3 ≤ k) :
    jump k = twinBit k - (if k % 2 = 0 then twinBit (k / 2) else 0) := by
  have a : step3 (3 * k) = if atCenter k then 1 else 0 := by
    rw [step3_eq (by omega), if_neg (off_phase (n := 3 * k) (by omega) (by omega))]
    unfold atCenter
    rw [show 2 * (3 * k) - 1 + 2 = 6 * k + 1 by omega,
      show 2 * (3 * k) - 1 = 6 * k - 1 by omega]
  have b : step3 (3 * k - 1) =
      if k % 2 = 0 ∧ atCenter (k / 2) then 2 else 0 := by
    have hn := off_phase (n := 2 * (3 * k - 1) - 1) (by omega) (by omega)
    rw [step3_eq (by omega), if_neg hn]
    have hdep : (3 * k - 1).Prime ∧ (3 * k - 1 + 2).Prime ↔
        k % 2 = 0 ∧ atCenter (k / 2) := by
      by_cases h : k % 2 = 0
      · rw [and_iff_right h]
        unfold atCenter
        rw [show 3 * k - 1 + 2 = 6 * (k / 2) + 1 by omega,
          show 3 * k - 1 = 6 * (k / 2) - 1 by omega]
      · have hp : ¬(3 * k - 1).Prime := by
          intro hp'
          have he := Nat.prime_two.coprime_iff_not_dvd.mp
            ((Nat.coprime_primes Nat.prime_two hp').mpr (by omega))
          omega
        simp [hp,h]
    simp only [hdep]
  have c : step3 (3 * k - 2) = 0 := by
    rw [step3_eq (by omega), if_neg (off_phase (n := 3 * k - 2) (by omega) (by omega)),
      if_neg (off_phase (n := 2 * (3 * k - 2) - 1) (by omega) (by omega))]
  unfold step3 at a b c
  rw [show 3 * k - 1 - 1 = 3 * k - 2 by omega] at b
  rw [show 3 * k - 2 - 1 = 3 * (k - 1) by omega] at c
  unfold jump residue balanced twinBit
  by_cases hp : atCenter k <;> by_cases he : k % 2 = 0 <;>
    by_cases ht : atCenter (k / 2) <;>
    simp only [hp,he,ht, if_true, if_false, true_and, false_and] at a b ⊢ <;>
    split_ifs <;> omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
-- Kernel reduction on the two initial blocks unfolds the actual primorial tests.
theorem signed_jump {k : ℕ} (hk : 0 < k) :
    jump k = twinBit k - (if k % 2 = 0 then twinBit (k / 2) else 0) := by
  by_cases h : 3 ≤ k
  · exact sampled_step h
  rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl <;> decide +kernel

theorem jump_double {k : ℕ} (hk : 0 < k) :
    jump (k * 2) = twinBit (k * 2) - twinBit k := by
  rw [signed_jump (by omega), if_pos (by omega), Nat.mul_div_cancel _ (by decide : 0 < 2)]

private theorem center_iff (k j : ℕ) :
    atCenter (k * 2^j) ↔
      (6 * k * 2^j - 1).Prime ∧ (6 * k * 2^j + 1).Prime := by
  unfold atCenter
  rw [mul_assoc]

/-- A negative sampled jump follows every actual twin center. -/
theorem exit_jump {k : ℕ} (hk : 0 < k) (ht : atCenter k) :
    ∃ L : ℕ, 0 < L ∧ Chain k L ∧ jump (k * 2^L) = -1 := by
  have hex : ∃ j : ℕ, ¬ atCenter (k * 2^j) := by
    by_contra! hn
    have h : Chain k (6 * k) := ⟨hk, fun j _ => (center_iff k j).mp (hn j)⟩
    have := euler_bound h
    omega
  let L := Nat.find hex
  have hf : ¬atCenter (k * 2^L) := Nat.find_spec hex
  have hl : 0 < L := by
    by_contra! hn
    rw [show L = 0 by omega, pow_zero, mul_one] at hf
    exact hf ht
  have ho (j : ℕ) (hj : j < L) : atCenter (k * 2^j) := by
    by_contra hn
    exact (Nat.find_min hex hj) hn
  refine ⟨L,hl,⟨hk, fun j hj => (center_iff k j).mp (ho j hj)⟩,?_⟩
  have he : k * 2^L = k * 2^(L - 1) * 2 := by
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hl]
  rw [he, jump_double (by positivity), ← he]
  simp [twinBit, hf, ho (L - 1) (by omega)]

/-- Conditional latency for a jump in the actual one-deletion moments. -/
theorem bounded_exit (hd : Density (3 * artin / 2)) {c : ℝ}
    (hc : 1 / (3 * artin) < c) :
    ∀ᶠ k : ℕ in atTop, atCenter k →
      ∃ L : ℕ, 0 < L ∧ (L : ℝ) ≤ c * Real.log (6 * (k : ℝ)) ∧
        Chain k L ∧ jump (k * 2^L) = -1 := by
  filter_upwards [eventually_ge_atTop 1, chain_bound hd hc] with k hk hb
  intro ht
  obtain ⟨L,hL,hs,he⟩ := exit_jump hk ht
  exact ⟨L,hL,hb L hs,hs,he⟩

/-- The exact inversion on the ray with odd part u, in increasing order. -/
theorem invert_jump {u : ℕ} (hu : u % 2 = 1) (e : ℕ) :
    (∑ j ∈ range (e + 1), jump (u * 2^j)) = twinBit (u * 2^e) := by
  have hu' : 0 < u := by omega
  induction e with
  | zero =>
    simp [signed_jump hu', hu]
  | succ e ih =>
    rw [Finset.sum_range_succ, ih, pow_succ, ← mul_assoc u (2^e) 2,
      jump_double (by positivity)]
    omega

private def bitPrefix (k : ℕ) : ℤ := ∑ j ∈ range (k + 1), twinBit j

private theorem bitPrefix_step {k : ℕ} (hk : 0 < k) :
    bitPrefix k = bitPrefix (k - 1) + twinBit k := by
  unfold bitPrefix
  rw [Finset.sum_range_succ, Nat.sub_add_cancel hk]

private theorem jump_mod (k : ℕ) :
    (residue k : ℤ) % 3 = (residue (k - 1) + jump k : ℤ) % 3 := by
  unfold jump balanced
  split_ifs <;> omega

/-- Residue of the actual row on sampled blocks, with endpoints retained. -/
theorem residue_sum (k : ℕ) :
    (residue k : ℤ) % 3 = (∑ j ∈ Ioc (k / 2) k, twinBit j) % 3 := by
  have hp (k : ℕ) :
      (residue k : ℤ) % 3 = (bitPrefix k - bitPrefix (k / 2)) % 3 := by
    induction k with
    | zero =>
      have he : residue 0 = 0 := by decide +kernel
      simp [he]
    | succ k ih =>
      have he := jump_mod (k + 1)
      rw [Nat.add_sub_cancel, signed_jump (by omega)] at he
      have hs (w : ℤ) :
          ((residue k : ℤ) + w) % 3 = (bitPrefix k - bitPrefix (k / 2) + w) % 3 := by
        calc
          _ = ((residue k : ℤ) % 3 + w % 3) % 3 := Int.add_emod ..
          _ = ((bitPrefix k - bitPrefix (k / 2)) % 3 + w % 3) % 3 := by rw [ih]
          _ = _ := (Int.add_emod ..).symm
      rw [he, hs, bitPrefix_step (show 0 < k + 1 by omega), Nat.add_sub_cancel]
      by_cases ha : (k + 1) % 2 = 0
      · rw [if_pos ha, bitPrefix_step (show 0 < (k + 1) / 2 by omega),
          show (k + 1) / 2 - 1 = k / 2 by omega]
        congr 1
        ring
      · rw [if_neg ha, show (k + 1) / 2 = k / 2 by omega]
        congr 1
        ring
  rw [hp]
  have hsplit : (range (k / 2 + 1)) ∪ Ioc (k / 2) k = range (k + 1) := by
    ext j
    simp only [mem_union,mem_range,mem_Ioc]
    omega
  have hd : Disjoint (range (k / 2 + 1)) (Ioc (k / 2) k) := by
    rw [disjoint_left]
    intro j ha hb
    have := mem_range.mp ha
    have := (mem_Ioc.mp hb).1
    omega
  unfold bitPrefix
  rw [← hsplit, sum_union hd, add_sub_cancel_left]

/-- info: 'RiemannResearch.Analysis.TwinSignTensor.label_size' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms label_size

/-- info: 'RiemannResearch.Analysis.TwinSignTensor.onto_label' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms onto_label

/-- info: 'RiemannResearch.Analysis.TwinSignTensor.tensor_rank' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tensor_rank

/-- info: 'RiemannResearch.Analysis.TwinSignTensor.signs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signs

/-- info: 'RiemannResearch.Analysis.TwinSignTensor.euler_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms euler_bound

/-- info: 'RiemannResearch.Analysis.TwinSignTensor.orbit_hit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms orbit_hit

/-- info: 'RiemannResearch.Analysis.TwinSignTensor.forced' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms forced

/-- info: 'RiemannResearch.Analysis.TwinSignTensor.mem_primes' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mem_primes

/-- info: 'RiemannResearch.Analysis.TwinSignTensor.mem_selected' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mem_selected

/-- info: 'RiemannResearch.Analysis.TwinSignTensor.rank_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rank_exact

/-- info: 'RiemannResearch.Analysis.TwinSignTensor.weighted_log_rank' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weighted_log_rank

/-- info: 'RiemannResearch.Analysis.TwinSignTensor.product_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms product_dvd

/-- info: 'RiemannResearch.Analysis.TwinSignTensor.chain_weight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chain_weight

/-- info: 'RiemannResearch.Analysis.TwinSignTensor.defect_split' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms defect_split

/-- info: 'RiemannResearch.Analysis.TwinSignTensor.density_weight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms density_weight

/-- info: 'RiemannResearch.Analysis.TwinSignTensor.artin_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms artin_pos

/-- info: 'RiemannResearch.Analysis.TwinSignTensor.artin_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms artin_limit

/-- info: 'RiemannResearch.Analysis.TwinSignTensor.moree_factor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms moree_factor

/-- info: 'RiemannResearch.Analysis.TwinSignTensor.chain_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chain_bound

/-- info: 'RiemannResearch.Analysis.TwinSignTensor.conditional_chain_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms conditional_chain_bound

/-- info: 'RiemannResearch.Analysis.TwinSignTensor.signed_jump' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signed_jump

/-- info: 'RiemannResearch.Analysis.TwinSignTensor.jump_double' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jump_double

/-- info: 'RiemannResearch.Analysis.TwinSignTensor.exit_jump' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exit_jump

/-- info: 'RiemannResearch.Analysis.TwinSignTensor.bounded_exit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bounded_exit

/-- info: 'RiemannResearch.Analysis.TwinSignTensor.invert_jump' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms invert_jump

/-- info: 'RiemannResearch.Analysis.TwinSignTensor.residue_sum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms residue_sum

end RiemannResearch.Analysis.TwinSignTensor
