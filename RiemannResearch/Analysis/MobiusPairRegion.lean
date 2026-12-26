import RiemannResearch.Analysis.CompositePairs
import RiemannResearch.Analysis.TwinVaughanFibers
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic

/-!
# Divisor product cuts for the alternating pair sum

See GUE_PARETO_MELLIN.md. The exponents used below come from the proof of
Theorem 4.7, (4.11)–(4.12), in Alexandru Pascadi, Sums of Kloosterman
fractions and applications, https://arxiv.org/abs/2611.34917.
The analytic estimate itself is external.
-/

noncomputable section
open Finset ArithmeticFunction
namespace RiemannResearch.Analysis.MobiusPairRegion
open CompositePairs OneOrdinate.RoughVaughan

/-- The two product inequalities can be imposed without ordering d and e. -/
def region (B C d e : ℕ) : Prop :=
  d * e ≤ B ∧ d * (d * e) ≤ C ∧ e * (d * e) ≤ C

open scoped Classical in
def block (U : ℕ) (p : ℕ → ℕ → Prop) (m n : ℕ) : ℝ :=
  ∑ da ∈ m.divisorsAntidiagonal, ∑ eb ∈ n.divisorsAntidiagonal,
    if U < da.1 ∧ U < eb.1 ∧ p da.1 eb.1 then
      (moebius : AF) da.1 * ArithmeticFunction.log da.2 *
      ((moebius : AF) eb.1 * ArithmeticFunction.log eb.2) else 0

theorem split_pair (U B C m n : ℕ) :
    tail U 1 m * tail U 1 n = block U (region B C) m n +
      block U (fun d e => ¬region B C d e) m n := by
  classical
  rw [tail_one, tail_one, sum_mul]
  unfold block
  simp only [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  by_cases hi : U < i.1 <;> by_cases hl : U < l.1 <;>
    by_cases hr : region B C i.1 l.1 <;> simp [hi, hl, hr]

def test (s : Finset ℕ) (K : ℕ → ℕ → ℝ) (U : ℕ) (p : ℕ → ℕ → Prop) : ℝ :=
  ∑ m ∈ s, ∑ n ∈ s.erase m, K m n * block U p m n

theorem exact_split (s : Finset ℕ) (K : ℕ → ℕ → ℝ) (U B C : ℕ) :
    corr s K (tail U 1) (tail U 1) =
      test s K U (region B C) + test s K U (fun d e => ¬region B C d e) := by
  unfold corr test
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  rw [mul_assoc, split_pair U B C, mul_add]

theorem outside_lcm {m n U d e B C W H : ℕ} (hmn : Nat.Coprime m n)
    (hd : d ∣ m) (he : e ∣ n) (hu : U < d) (hv : U < e)
    (hW : W ≤ B) (hC : W * W ≤ (U + 1) * C)
    (hB : H * H ≤ B) (hH : H * (H * H) ≤ C) (hout : ¬region B C d e) :
    W < Nat.lcm d e ∧ H < max d e := by
  rw [((hmn.of_dvd_left hd).of_dvd_right he).lcm_eq_mul]
  constructor
  · by_contra! hx
    have h := (Nat.mul_le_mul hx hx).trans hC
    apply hout
    refine ⟨hx.trans hW, ?_, ?_⟩
    · apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos U)
      calc
        (U + 1) * (d * (d * e)) ≤ e * (d * (d * e)) := Nat.mul_le_mul_right _ hv
        _ = (d * e) * (d * e) := by ring
        _ ≤ _ := h
    · apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos U)
      calc
        (U + 1) * (e * (d * e)) ≤ d * (e * (d * e)) := Nat.mul_le_mul_right _ hu
        _ = (d * e) * (d * e) := by ring
        _ ≤ _ := h
  · by_contra! hx
    have hl := (le_max_left d e).trans hx
    have hr := (le_max_right d e).trans hx
    have h := Nat.mul_le_mul hl hr
    exact hout ⟨h.trans hB, (Nat.mul_le_mul hl h).trans hH, (Nat.mul_le_mul hr h).trans hH⟩

/-- Powers of T after the squared norm factors in Pascadi (4.11)–(4.12).
Here p,q are the larger and smaller logarithms of the lengths in base T before gcd
inversion. The two additive losses are 8t for separation and 3t for
the product of the shift and the dual frequency. -/
def Saves (p q δ : ℝ) : Prop :=
  let t : ℝ := 1 / 10000
  let z := p + q - 1 + 3 * t
  let l := 2 * p - 1 + 1 / 400
  let c := 1 - 11 * t - δ
  0 ≤ l ∧ 2 * z ≤ c ∧ 2 * p - l ≤ c ∧ 3 * p / 2 + z - l / 2 ≤ c ∧
    p + q + z / 2 - 3 * l / 2 ≤ c ∧ z + 3 * q / 2 + 2 * l ≤ c ∧
    9 * z / 8 + 3 * p / 8 + 9 * q / 8 + l ≤ c ∧ z + 3 * p / 4 + q + l / 4 ≤ c

theorem saves_region {p q : ℝ} (hlo : (1249 : ℝ) / 2500 ≤ q) (hle : q ≤ p)
    (hs : p + q ≤ 211 / 200) (hp : 2 * p + q ≤ 1597 / 1000) : Saves p q (1 / 1000) := by
  unfold Saves
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Folding in square divisibility up to T^(1/40000) per square root. -/
theorem saves_enlarged {p q : ℝ} (hlo : (1249 : ℝ) / 2500 ≤ q) (hle : q ≤ p)
    (hs : p + q ≤ 211 / 200 + 4 / 40000) (hp : 2 * p + q ≤ 1597 / 1000 + 6 / 40000) :
    Saves p q (7 / 10000) := by
  unfold Saves
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Surviving blocks must have both a large product and a long leg. -/
theorem remaining_size {p q : ℝ} (hlo : (1249 : ℝ) / 2500 ≤ q) (hle : q ≤ p)
    (hout : ¬(p + q ≤ 211 / 200 ∧ 2 * p + q ≤ 1597 / 1000)) :
    131 / 125 < p + q ∧ 211 / 400 < p := by
  by_cases h : p + q ≤ 211 / 200
  · have h' := lt_of_not_ge (fun h' => hout ⟨h,h'⟩)
    constructor <;> linarith
  · constructor <;> linarith

open scoped Classical in
/-- Complementary Möbius coefficient for a condition on the original divisors. -/
def complement (U : ℕ) (p : ℕ → ℕ → Prop) (m n : ℕ) : ℝ :=
  ∑ da ∈ m.divisorsAntidiagonal, ∑ eb ∈ n.divisorsAntidiagonal,
    if U < da.1 ∧ U < eb.1 ∧ p da.1 eb.1 then
      (moebius : AF) da.2 * ArithmeticFunction.log da.2 *
      ((moebius : AF) eb.2 * ArithmeticFunction.log eb.2) else 0

theorem flip {d a m : ℕ} (h : d * a = m) (hs : Squarefree m) :
    (moebius : AF) m * (moebius : AF) a = (moebius : AF) d := by
  subst m
  have hc := Nat.coprime_of_squarefree_mul hs
  have ha := ((Nat.squarefree_mul hc).mp hs).2
  have hm : moebius (d * a) * moebius a = moebius d := by
    rw [isMultiplicative_moebius.map_mul_of_coprime hc, mul_assoc, ← pow_two,
      moebius_sq, if_pos ha, mul_one]
  change (moebius (d * a) : ℝ) * (moebius a : ℝ) = (moebius d : ℝ)
  exact_mod_cast hm

/-- Multiplicativity reverses both divisor sums at once. The product
coefficient vanishes automatically off the squarefree coprime locus. -/
theorem single_mobius (U : ℕ) (p : ℕ → ℕ → Prop) (m n : ℕ) :
    (moebius : AF) (m * n) * complement U p m n =
      if Squarefree (m * n) then block U p m n else 0 := by
  classical
  by_cases hs : Squarefree (m * n)
  · rw [if_pos hs]
    have hc := Nat.coprime_of_squarefree_mul hs
    obtain ⟨hm, hn⟩ := (Nat.squarefree_mul hc).mp hs
    have hmul : (moebius : AF) (m * n) = (moebius : AF) m * (moebius : AF) n := by
      change (moebius (m * n) : ℝ) = (moebius m : ℝ) * (moebius n : ℝ)
      exact_mod_cast isMultiplicative_moebius.map_mul_of_coprime hc
    rw [hmul]
    unfold complement block
    simp only [mul_sum]
    refine sum_congr rfl fun da hd => sum_congr rfl fun eb he => ?_
    split_ifs
    · rw [← flip (Nat.mem_divisorsAntidiagonal.mp hd).1 hm,
          ← flip (Nat.mem_divisorsAntidiagonal.mp he).1 hn]
      ring
    · ring
  · have hz : moebius (m * n) = 0 := not_ne_iff.mp (mt moebius_ne_zero_iff_squarefree.mp hs)
    have hzero : (moebius : AF) (m * n) = 0 := by
      change (moebius (m * n) : ℝ) = 0
      exact_mod_cast hz
    rw [if_neg hs, hzero, zero_mul]

/-- Compare to a single Möbius coefficient, with distinct signed errors for
passing to squarefree products and discarding the inner divisor region. -/
def signed (s : Finset ℕ) (K : ℕ → ℕ → ℝ) (U : ℕ) (p : ℕ → ℕ → Prop) : ℝ :=
  ∑ m ∈ s, ∑ n ∈ s.erase m, K m n * ((moebius : AF) (m * n) * complement U p m n)

def squareKernel (K : ℕ → ℕ → ℝ) (m n : ℕ) : ℝ :=
  if Squarefree (m * n) then K m n else 0

theorem square_test (s : Finset ℕ) (K : ℕ → ℕ → ℝ) (U : ℕ) (p : ℕ → ℕ → Prop) :
    test s (squareKernel K) U p = signed s K U p := by
  unfold test signed
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  rw [single_mobius]
  unfold squareKernel
  split_ifs <;> ring

theorem comparison (s : Finset ℕ) (K : ℕ → ℕ → ℝ) (U B C : ℕ) (A E₁ E₂ : ℝ)
    (h₁ : |A - corr s (squareKernel K) (tail U 1) (tail U 1)| ≤ E₁)
    (h₂ : |test s (squareKernel K) U (region B C)| ≤ E₂) :
    |A - signed s K U (fun d e => ¬region B C d e)| ≤ E₁ + E₂ := by
  rw [exact_split s _ U B C, square_test s K U (fun d e => ¬region B C d e)] at h₁
  have h := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  ring_nf at h ⊢
  exact h

/-- Even after removing all smoothing losses, the second and fifth
terms cannot both save at the balanced 9/8 block for any choice of L.
This is a limitation of the estimate, not a lower bound for the sum. -/
theorem balanced_obstruction (l : ℝ) :
    let p : ℝ := 9 / 16
    let z := 2 * p - 1
    103 / 96 ≤ max (2 * p - l) (z + 3 * p / 2 + 2 * l) := by
  dsimp
  rw [le_max_iff]
  by_cases h : (103 : ℝ) / 96 ≤ 2 * (9 / 16) - l
  · exact Or.inl h
  · right
    linarith

/-- If two products of close factors are equal then their sums agree.
Both sums are forced by the first square above four times the product. -/
theorem narrow_unique {a b c d : ℕ} (hab : a < b) (hcd : c < d)
    (hprod : a * b = c * d)
    (hgap : (b - a) ^ 2 + 1 < 2 * (a + b)) (hgap' : (d - c) ^ 2 + 1 < 2 * (c + d)) :
    a = c ∧ b = d := by
  have disc {i j : ℕ} (hi : i < j) :
      (j - i) ^ 2 + 4 * (i * j) = (i + j) ^ 2 := by
    have e : j - i + i = j := Nat.sub_add_cancel hi.le
    generalize j - i = x at *
    rw [← e]
    ring
  have aux {i j k l : ℕ} (hi : i < j) (hk : k < l) (hp : i * j = k * l)
      (hg : (j - i) ^ 2 + 1 < 2 * (i + j)) : i + j ≤ k + l := by
    by_contra! hn
    have h2 := Nat.pow_le_pow_left (show k + l + 1 ≤ i + j from hn) 2
    nlinarith [disc hi, disc hk, Nat.zero_le ((l - k) ^ 2)]
  have he := le_antisymm (aux hab hcd hprod hgap) (aux hcd hab hprod.symm hgap')
  have h := disc hab
  rw [he, hprod, ← disc hcd] at h
  have h' : b - a = d - c := by
    rcases lt_trichotomy (b - a) (d - c) with hlt | heq | hgt
    · have := Nat.pow_lt_pow_left hlt (show 2 ≠ 0 by decide)
      omega
    · exact heq
    · have := Nat.pow_lt_pow_left hgt (show 2 ≠ 0 by decide)
      omega
  omega

end RiemannResearch.Analysis.MobiusPairRegion
