import RiemannResearch.Analysis.DirichletTernaryTest
import RiemannResearch.Analysis.DirichletContourReadout
import RiemannResearch.Analysis.TwinJointGram
import RiemannResearch.Analysis.ParetoCharacterTrace
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# Two endpoint readings for the shifted prime Gram matrix

Source: the joint rigidity question, Mixed TP-06 papers 4325 and 4394.
We use the project's Dirichlet contour readings, including the left edge
and principal correction. Each character is read only at the two block
endpoints. No power sieve is needed. Strictness on unbounded blocks is open.
-/
noncomputable section
open Finset Filter
open scoped Topology ArithmeticFunction

namespace RiemannResearch.Analysis.DirichletBlockGram
open RiemannResearch.NumberTheory.GRHProgressions.Goldbach
open DirichletContourReadout DirichletTernaryTest TwinJointGram ParetoCharacterTrace

def level (X : ℕ) := 2 * ((X + 3) / 2)

instance level_ne (X : ℕ) : NeZero (level X) := ⟨by unfold level; omega⟩

def support (X : ℕ) := Ioc X (2 * X + 2)

theorem level_bounds (X : ℕ) : X + 2 ≤ level X ∧ level X ≤ X + 3 := by
  unfold level
  omega

theorem prime_unit {X n : ℕ} (hx : 3 ≤ X) (hn : X < n) (hp : n.Prime) :
    IsUnit (n : ZMod (level X)) := by
  rw [ZMod.isUnit_iff_coprime]
  apply hp.coprime_iff_not_dvd.mpr
  rintro ⟨k,hk⟩
  have hq := level_bounds X
  have hk' : k ≤ 1 := by
    by_contra! h
    have he := Nat.mul_le_mul_left n (show 2 ≤ k by omega)
    omega
  have he : level X = n := by
    rcases (show k = 0 ∨ k = 1 by omega) with h | h <;> rw [h] at hk <;> simp at hk <;> omega
  have hd : 2 ∣ n := he ▸ (show 2 ∣ level X from ⟨_,rfl⟩)
  have := (Nat.dvd_prime hp).mp hd
  omega

theorem distinct {X n m : ℕ} (hn : n ∈ support X) (hm : m ∈ support X)
    (he : (n : ZMod (level X)) = m) : n = m := by
  obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp hn
  obtain ⟨hm₁,hm₂⟩ := mem_Ioc.mp hm
  have hq := level_bounds X
  have h : ((n - (X+1) : ℕ) : ZMod (level X)) = ↑(m - (X+1) : ℕ) := by
    rw [Nat.cast_sub (by omega : X+1 ≤ n), Nat.cast_sub (by omega : X+1 ≤ m), he]
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by omega : n-(X+1) < level X),
    ZMod.val_natCast_of_lt (by omega : m-(X+1) < level X)] at hv
  omega

/-- One difference of contour readings per character. -/
def blockRead (grh : GRH) (X j : ℕ) (χ : Char (level X)) : ℂ :=
  read χ (boxes grh χ) (2 * X + 2) j - read χ (boxes grh χ) X j

theorem telescope (f : ℕ → ℂ) {X Y : ℕ} (h : X ≤ Y) :
    ∑ n ∈ Ioc X Y, (f n - f (n-1)) = f Y - f X := by
  induction Y, h using Nat.le_induction with
  | base => simp
  | succ y hy ih =>
    have he : Ioc X (y+1) = insert (y+1) (Ioc X y) := by
      ext i
      simp only [mem_insert, mem_Ioc]
      omega
    rw [he, sum_insert (by simp), ih, Nat.add_sub_cancel]
    ring

theorem block_limit (grh : GRH) {X : ℕ} (hx : 3 ≤ X) (χ : Char (level X)) :
    Tendsto (fun j => blockRead grh X j χ) atTop
      (𝓝 (∑ n ∈ support X, χ n * (Λ n : ℂ))) := by
  have he (j : ℕ) : blockRead grh X j χ =
      ∑ n ∈ support X, site χ (boxes grh χ) n j := by
    exact (telescope (fun t => read χ (boxes grh χ) t j) (by omega : X ≤ 2*X+2)).symm
  simp_rw [he]
  apply tendsto_finsetSum
  intro n hn
  have := (mem_Ioc.mp hn).1
  exact (all_sites grh χ).choose_spec n (by omega)

/-- Inverse character expansion at one position in the extended window. -/
def recoverAt (X n : ℕ) (z : Char (level X) → ℂ) : ℂ :=
  (∑ χ : Char (level X), χ⁻¹ n * z χ) / ((level X).totient : ℂ)

theorem inversion {X n : ℕ} (hn : n ∈ support X) (hu : IsUnit (n : ZMod (level X)))
    (f : ℕ → ℂ) :
    recoverAt X n (fun χ => ∑ m ∈ support X, χ m * f m) = f n := by
  have ht : ((level X).totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos (level X))).ne'
  unfold recoverAt
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  have hv (m : ℕ) (hm : m ∈ support X) :
      ∑ χ : Char (level X), χ⁻¹ n * χ m * f m =
        if n = m then ((level X).totient : ℂ) * f m else 0 := by
    rw [← sum_mul, orth hu]
    by_cases e : n = m
    · subst m
      simp
    · have he : (n : ZMod (level X)) ≠ m := fun h => e (distinct hn hm h)
      simp [e,he]
  rw [sum_congr rfl hv]
  simp [hn, ht, mul_div_cancel_left₀]

theorem recovery_limit (grh : GRH) {X n : ℕ} (hx : 3 ≤ X) (hn : n ∈ support X)
    (hu : IsUnit (n : ZMod (level X))) :
    Tendsto (fun j => recoverAt X n (blockRead grh X j)) atTop (𝓝 (Λ n : ℂ)) := by
  rw [← inversion hn hu (fun m => (Λ m : ℂ))]
  unfold recoverAt
  apply Tendsto.div_const
  apply tendsto_finsetSum
  intro χ _
  exact (block_limit grh hx χ).const_mul _

theorem composite_bound {n : ℕ} (hn : 3 ≤ n) (hp : ¬ n.Prime) :
    Λ n ≤ Real.log n / 2 := by
  have hl := Real.log_pos (by exact_mod_cast (show 1 < n by omega) : (1:ℝ) < n)
  by_cases h : IsPrimePow n
  · obtain ⟨p,k,hp',hk,hk'⟩ := (isPrimePow_nat_iff n).mp h
    have ht : 2 ≤ k := by
      by_contra! hlt
      rw [show k = 1 by omega, pow_one] at hk'
      exact hp (hk' ▸ hp')
    rw [← hk', ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
      ArithmeticFunction.vonMangoldt_apply_prime hp', Nat.cast_pow, Real.log_pow]
    have hlog := Real.log_pos (show (1:ℝ) < p by exact_mod_cast hp'.one_lt)
    linarith only [mul_le_mul_of_nonneg_right (by exact_mod_cast ht : (2:ℝ) ≤ k) hlog.le]
  · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h]
    linarith

open scoped Classical in
def bit (X : ℕ) (z : Char (level X) → ℂ) (n : ℕ) : ℝ :=
  if IsUnit (n : ZMod (level X)) ∧ 3 * Real.log n / 4 < (recoverAt X n z).re then 1 else 0

/-- A strict quarter of a log unit accommodates squares as well as all
other prime powers. The input does not require a prime or power mask. -/
theorem stable_bit {X n : ℕ} (hx : 3 ≤ X) (hn : n ∈ support X)
    (z : Char (level X) → ℂ)
    (herr : IsUnit (n : ZMod (level X)) →
      |(recoverAt X n z).re - Λ n| < Real.log n / 4) :
    bit X z n = mask 0 n := by
  have hlt := (mem_Ioc.mp hn).1
  unfold bit mask
  rw [Nat.add_zero]
  by_cases hp : n.Prime
  · have hu := prime_unit hx hlt hp
    have he := (abs_lt.mp (herr hu)).1
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp] at he
    rw [if_pos ⟨hu,by linarith⟩, if_pos hp]
  · rw [if_neg hp, if_neg]
    rintro ⟨hu,h⟩
    linarith only [h,(abs_lt.mp (herr hu)).2,composite_bound (by omega) hp]

theorem bit_limit (grh : GRH) {X n : ℕ} (hx : 3 ≤ X) (hn : n ∈ support X) :
    ∀ᶠ j in atTop, bit X (blockRead grh X j) n = mask 0 n := by
  have hl := (mem_Ioc.mp hn).1
  by_cases hu : IsUnit (n : ZMod (level X))
  · have ht : Tendsto (fun j => (recoverAt X n (blockRead grh X j)).re) atTop
        (𝓝 (Λ n)) := by
      simpa only [Function.comp_def, Complex.ofReal_re] using
        (Complex.continuous_re.tendsto _).comp (recovery_limit grh hx hn hu)
    have hp : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    filter_upwards [Metric.tendsto_nhds.mp ht _ (by positivity : 0 < Real.log n / 4)] with j hj
    exact stable_bit hx hn _ fun _ => by simpa only [Real.dist_eq] using hj
  · exact Eventually.of_forall fun j => stable_bit hx hn _ fun h => (hu h).elim

theorem simultaneous (grh : GRH) {X : ℕ} (hx : 3 ≤ X) :
    ∀ᶠ j in atTop, ∀ n ∈ support X, bit X (blockRead grh X j) n = mask 0 n := by
  apply (Filter.eventually_all_finset (support X)).mpr
  exact fun _ hn => bit_limit grh hx hn

def col (X : ℕ) (z : Char (level X) → ℂ) (r n : ℕ) : ℝ := bit X z (n+r)

def gram (X : ℕ) (z : Char (level X) → ℂ) (r s : ℕ) : ℝ :=
  entry X (col X z r) (col X z s)

theorem gram_rigidity (grh : GRH) {X : ℕ} (hx : 3 ≤ X) :
    ∀ᶠ j in atTop, ∀ r ≤ 2, ∀ s ≤ 2,
      gram X (blockRead grh X j) r s = entry X (mask r) (mask s) := by
  filter_upwards [simultaneous grh hx] with j hj
  intro r hr s hs
  unfold gram entry col
  apply sum_congr rfl
  intro n hn
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
  rw [hj (n+r) (mem_Ioc.mpr ⟨by omega,by omega⟩),
    hj (n+s) (mem_Ioc.mpr ⟨by omega,by omega⟩)]
  simp [mask]

def joint (X : ℕ) (z : Char (level X) → ℂ) : ℕ → ℝ :=
  fun n => col X z 0 n + col X z 2 n

theorem attained (grh : GRH) {X : ℕ} (hx : 3 ≤ X) :
    ∀ᶠ j in atTop, surplus X (mask 0) (mask 2) (joint X (blockRead grh X j)) =
      2 * entry X (mask 0) (mask 2) := by
  filter_upwards [simultaneous grh hx] with j hj
  have he := joint_identity X (mask 0) (mask 2) (joint X (blockRead grh X j))
  have hz : (∑ n ∈ Ioc X (2*X),
      (joint X (blockRead grh X j) n - mask 0 n - mask 2 n)^2) = 0 := by
    apply sum_eq_zero
    intro n hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    unfold joint col
    rw [hj (n+0) (mem_Ioc.mpr ⟨by omega,by omega⟩),
      hj (n+2) (mem_Ioc.mpr ⟨by omega,by omega⟩)]
    simp [mask]
  rwa [hz,add_zero] at he

theorem strict_iff_twins (grh : GRH) :
    (∀ N : ℕ, ∃ X ≥ N, ∀ᶠ j in atTop, 0 < gram X (blockRead grh X j) 0 2) ↔
    (∀ B : ℕ, ∃ p > B, p.Prime ∧ (p+2).Prime) := by
  constructor
  · intro h B
    obtain ⟨X,hx,hs⟩ := h (B+3)
    obtain ⟨j,hj,he⟩ := (hs.and (gram_rigidity grh (by omega : 3 ≤ X))).exists
    rw [he 0 (by decide) 2 le_rfl] at hj
    obtain ⟨p,hp,hq⟩ := (prime_entry_iff X).mp hj
    exact ⟨p,by have := (mem_Ioc.mp hp).1; omega,hq⟩
  · intro h N
    obtain ⟨p,hp,h₁,h₂⟩ := h (N+4)
    refine ⟨p-1,by omega,?_⟩
    filter_upwards [gram_rigidity grh (by omega : 3 ≤ p-1)] with j hj
    rw [hj 0 (by decide) 2 le_rfl, prime_entry_iff]
    exact ⟨p,mem_Ioc.mpr ⟨by omega,by omega⟩,h₁,h₂⟩

/-! ## Odd projection of a pure zero reading

The finite algebra below is independent of the contour argument. See the
companion catalog for the analytic formula and the fixed-height estimate.
The formula for odd characters and the truncation bound are premises here.
-/

variable {q : ℕ} [NeZero q]

def oddRead (x : ZMod q) (Z : Char q → ℂ) : ℂ :=
  (∑ χ : Char q, (χ⁻¹ (-x) - χ⁻¹ x) * Z χ) / (q.totient : ℂ)

theorem odd_support (x : ZMod q) (Z W : Char q → ℂ)
    (he : ∀ χ : Char q, χ (-1) = -1 → Z χ = W χ) :
    oddRead x Z = oddRead x W := by
  unfold oddRead
  congr 1
  refine sum_congr rfl fun χ _ => ?_
  rcases sign_square χ with hp | hn
  · have hh : χ⁻¹ (-x) = χ⁻¹ x := by
      rw [inv_conj,inv_conj,← neg_one_mul x,map_mul,hp,one_mul]
    rw [hh,sub_self,zero_mul,zero_mul]
  · rw [he χ hn]

theorem char_extract (S : Finset (ZMod q)) (f : ZMod q → ℂ)
    {x : ZMod q} (hu : IsUnit x) :
    (∑ χ : Char q, χ⁻¹ x * ∑ y ∈ S, χ y * f y) =
      if x ∈ S then (q.totient : ℂ) * f x else 0 := by
  classical
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, orth hu]
  simp [ite_mul]

/-- Same conductor and parity make the common term c invisible. -/
theorem odd_inversion (S : Finset (ZMod q)) (f : ZMod q → ℂ)
    {x : ZMod q} (hu : IsUnit x) (hx : x ∈ S) (hn : -x ∉ S)
    (h₁ : x ≠ 1) (h₂ : -x ≠ 1) (Z : Char q → ℂ) (c : ℂ)
    (he : ∀ χ : Char q, χ (-1) = -1 → Z χ = c - ∑ y ∈ S, χ y * f y) :
    oddRead x Z = f x := by
  have ht : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hc {a : ZMod q} (ha : IsUnit a) (h : a ≠ 1) :
      ∑ χ : Char q, χ⁻¹ a * c = 0 := by
    have hh : ∑ χ : Char q, χ⁻¹ a = 0 := by simpa [h] using orth ha 1
    rw [← sum_mul, hh, zero_mul]
  rw [odd_support x Z (fun χ => c - ∑ y ∈ S, χ y * f y) he, oddRead]
  simp only [sub_mul, mul_sub, sum_sub_distrib]
  rw [hc hu.neg h₂,hc hu h₁,char_extract S f hu.neg,char_extract S f hu,
      if_neg hn,if_pos hx]
  simp only [sub_zero,zero_sub,sub_neg_eq_add,zero_add]
  field_simp

def gramBit (Z : Char q → ℂ) (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  if b n * (3 * Real.log n / 4) < (oddRead (n : ZMod q) Z).re then 1 else 0

omit [NeZero q] in
theorem gramBit_correct (Z : Char q → ℂ) (b : ℕ → ℝ) {n : ℕ} (hn : 3 ≤ n)
    (hb : 0 < b n)
    (he : |(oddRead (n : ZMod q) Z).re - b n * Λ n| < b n * Real.log n / 4) :
    gramBit Z b n = mask 0 n := by
  unfold gramBit mask
  rw [Nat.add_zero]
  by_cases hp : n.Prime
  · rw [ArithmeticFunction.vonMangoldt_apply_prime hp] at he
    rw [if_pos hp,if_pos (by linarith only [(abs_lt.mp he).1])]
  · have hh := mul_le_mul_of_nonneg_left (composite_bound hn hp) hb.le
    rw [if_neg hp,if_neg (by linarith only [hh,(abs_lt.mp he).2])]

def oddGram (X : ℕ) (Z : Char q → ℂ) (b : ℕ → ℝ) (r s : ℕ) : ℝ :=
  entry X (fun n => gramBit Z b (n+r)) (fun n => gramBit Z b (n+s))

/-- Finite transfer from an odd-character explicit formula. No independence,
spacing law or mean-square approximation of prime pairs is used. -/
theorem odd_gram_transfer {X : ℕ} (hx : 3 ≤ X)
    (Z W : Char q → ℂ) (b : ℕ → ℝ) (S : Finset (ZMod q))
    (f : ZMod q → ℂ) (c : ℂ)
    (he : ∀ χ : Char q, χ (-1) = -1 → W χ = c - ∑ y ∈ S, χ y * f y)
    (hs : ∀ n ∈ support X, IsUnit (n : ZMod q) ∧ (n : ZMod q) ∈ S ∧
      -(n : ZMod q) ∉ S ∧ (n : ZMod q) ≠ 1 ∧ -(n : ZMod q) ≠ 1 ∧
      0 < b n ∧ (f n).re = b n * Λ n)
    (ht : ∀ n ∈ support X,
      |(oddRead (n : ZMod q) Z).re - (oddRead (n : ZMod q) W).re| <
        b n * Real.log n / 4) :
    ∀ r ≤ 2, ∀ s ≤ 2, oddGram X Z b r s = entry X (mask r) (mask s) := by
  have hb (n : ℕ) (hn : n ∈ support X) : gramBit Z b n = mask 0 n := by
    obtain ⟨hu,hm,hneg,h₁,h₂,hb,hf⟩ := hs n hn
    have ha := ht n hn
    rw [odd_inversion S f hu hm hneg h₁ h₂ W c he,hf] at ha
    have := (mem_Ioc.mp hn).1
    exact gramBit_correct Z b (by omega) hb ha
  intro r hr s hss
  unfold oddGram entry
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
  change gramBit Z b (n+r) * gramBit Z b (n+s) = mask r n * mask s n
  rw [hb (n+r) (mem_Ioc.mpr ⟨by omega,by omega⟩),
    hb (n+s) (mem_Ioc.mpr ⟨by omega,by omega⟩)]
  simp [mask]

#print axioms gram_rigidity
#print axioms attained
#print axioms strict_iff_twins
#print axioms odd_gram_transfer

run_cmd do
  for decl in [``level_bounds,
      ``prime_unit,
      ``distinct,
      ``telescope,
      ``block_limit,
      ``inversion,
      ``recovery_limit,
      ``composite_bound,
      ``stable_bit,
      ``bit_limit,
      ``simultaneous,
      ``gram_rigidity,
      ``attained,
      ``strict_iff_twins,
      ``odd_support,
      ``char_extract,
      ``odd_inversion,
      ``gramBit_correct,
      ``odd_gram_transfer] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.DirichletBlockGram
end
