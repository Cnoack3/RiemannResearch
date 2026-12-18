/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.RH.PrimeAiryRectangles
import RiemannResearch.Analysis.ReflectedPassageGrowth

/-!
# Strict passage for three prime moments on a common band

Source: https://critical-line-kpz.dreamymeter1.chatgpt.site/primes.html#width
and #transition. The forward implication of Theorem R in the December 16
draft is an explicit analytic input. The finite set, the three signed
moments, the fraction of passing cells and the last pass use actual primes.
-/
noncomputable section
open Filter
open scoped Topology
open RiemannResearch.Analysis.PrimePhasePassage.SharedArray

namespace RiemannResearch.RH.Burnol.PrimeAiryGrid.Rectangle

def primePosition (c : ℕ × ℕ) (p : ℕ) : ℝ :=
  ((c.1:ℝ) - 1) * Real.log p

def bandLo (τ : ℝ) (c : ℕ × ℕ) : ℝ :=
  c.2 * (1 - τ / Real.sqrt c.1)

def bandHi (τ : ℝ) (c : ℕ × ℕ) : ℝ :=
  c.2 * (1 + τ / Real.sqrt c.1)

/-- The cutoff uses the upper endpoint inclusively. -/
def band (τ : ℝ) (c : ℕ × ℕ) : Finset ℕ :=
  (Finset.range (⌊Real.exp (bandHi τ c / ((c.1:ℝ) - 1))⌋₊ + 1)).filter fun p =>
    p.Prime ∧ bandLo τ c < primePosition c p

theorem mem_band {τ : ℝ} {c : ℕ × ℕ} (hs : 3 ≤ c.1) {p : ℕ} :
    p ∈ band τ c ↔ p.Prime ∧ bandLo τ c < primePosition c p ∧
      primePosition c p ≤ bandHi τ c := by
  have hr : (3:ℝ) ≤ c.1 := by exact_mod_cast hs
  have hd : 0 < (c.1:ℝ) - 1 := by linarith
  rw [band, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
    Nat.le_floor_iff (Real.exp_pos _).le]
  constructor
  · rintro ⟨hu, hp, hl⟩
    have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
    have he := (le_div_iff₀ hd).mp ((Real.log_le_iff_le_exp hp').mpr hu)
    exact ⟨hp, hl, by simpa only [primePosition, mul_comm] using he⟩
  · rintro ⟨hp, hl, hu⟩
    have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
    exact ⟨(Real.log_le_iff_le_exp hp').mp ((le_div_iff₀ hd).mpr
      (by simpa only [primePosition, mul_comm] using hu)), hp, hl⟩

/-- The order k changes only the summand. In particular all three orders
use endpoints centered at j = c.2. -/
def signedMoment (τ : ℝ) (c : ℕ × ℕ) (k : ℕ) : ℝ :=
  ∑ p ∈ band τ c, ((k:ℝ) - primePosition c p) * (primePosition c p)^k / (p:ℝ)^c.1

def passMargin (τ : ℝ) (c : ℕ × ℕ) : ℝ :=
  ((c.2:ℝ)+1) * signedMoment τ c (c.2-1) * signedMoment τ c (c.2+1) -
    c.2 * (signedMoment τ c c.2)^2

theorem passes_iff (τ : ℝ) (c : ℕ × ℕ) :
    0 ≤ passMargin τ c ↔ (c.2:ℝ) * (signedMoment τ c c.2)^2 ≤
      ((c.2:ℝ)+1) * signedMoment τ c (c.2-1) * signedMoment τ c (c.2+1) :=
  sub_nonneg

def W (τ : ℝ) (S : ℕ) : ℝ :=
  (((cells S).filter fun c => 0 ≤ passMargin τ c).card : ℝ) / (cells S).card

def passingWidths (c : ℕ × ℕ) : Set ℝ :=
  {τ | τ ∈ Set.Ioc (0:ℝ) 1 ∧ (band τ c).Nonempty ∧ 0 ≤ passMargin τ c}

def lastPass (c : ℕ × ℕ) : ℝ := sSup (passingWidths c)

def lastPassAverage (S : ℕ) : ℝ :=
  (∑ c ∈ cells S, (1 - (lastPass c)^2)) / (2 * (S:ℝ)^5)

theorem lastPass_empty {c : ℕ × ℕ} (h : passingWidths c = ∅) : lastPass c = 0 := by
  rw [lastPass, h, Real.sSup_empty]

theorem nonempty_of_strict {τ : ℝ} {c : ℕ × ℕ} (h : 0 < passMargin τ c) :
    (band τ c).Nonempty := by
  by_contra hn
  have he := Finset.not_nonempty_iff_eq_empty.mp hn
  simp [passMargin, signedMoment, he] at h

theorem lastPass_of_full_strict {c : ℕ × ℕ} (h : 0 < passMargin 1 c) :
    lastPass c = 1 := by
  have hm : (1:ℝ) ∈ passingWidths c :=
    ⟨⟨zero_lt_one, le_rfl⟩, nonempty_of_strict h, h.le⟩
  have hu : ∀ τ ∈ passingWidths c, τ ≤ 1 := fun _ ht => ht.1.2
  exact le_antisymm (csSup_le ⟨1,hm⟩ hu) (le_csSup ⟨1,hu⟩ hm)

theorem W_one_of_all_pass {τ : ℝ} {S : ℕ} (hS : 0 < S)
    (h : ∀ c ∈ cells S, 0 ≤ passMargin τ c) : W τ S = 1 := by
  have hf : ((cells S).filter fun c => 0 ≤ passMargin τ c) = cells S := by
    apply Finset.ext
    intro c
    rw [Finset.mem_filter]
    exact ⟨And.left, fun hc => ⟨hc, h c hc⟩⟩
  rw [W, hf, card_cells, div_self (by positivity)]

/-- Only the forward analytic clause of Theorem R. The starting scale is
allowed to depend on the fixed normalized width. -/
def ForwardR : Prop :=
  ∀ τ ∈ Set.Ioc (0:ℝ) 1, maximalDisplacement ≤ (1 - τ^2)/2 →
    ∀ᶠ S : ℕ in atTop, ∀ c ∈ cells S, 0 < passMargin τ c

theorem width_RH (hRH : RiemannHypothesis) (hR : ForwardR) {τ : ℝ}
    (hτ : τ ∈ Set.Ioc (0:ℝ) 1) :
    ∀ᶠ S : ℕ in atTop, W τ S = 1 ∧
      ∀ c ∈ cells S, 0 < passMargin τ c ∧ (band τ c).Nonempty := by
  have hd : maximalDisplacement ≤ (1 - τ^2)/2 := by
    rw [maximalDisplacement_eq_zero_iff_RH.mpr hRH]
    have hsq := pow_le_pow_left₀ hτ.1.le hτ.2 2
    linarith only [hsq]
  filter_upwards [eventually_gt_atTop (0:ℕ), hR τ hτ hd] with S hS h
  exact ⟨W_one_of_all_pass hS (fun c hc => (h c hc).le),
    fun c hc => ⟨h c hc, nonempty_of_strict (h c hc)⟩⟩

/-- A single starting scale suffices for an arbitrary finite set of
admissible widths. This permits data-dependent choice among them. -/
theorem finite_widths_RH (hRH : RiemannHypothesis) (hR : ForwardR) (T : Finset ℝ)
    (hT : ∀ τ ∈ T, τ ∈ Set.Ioc (0:ℝ) 1) :
    ∀ᶠ S : ℕ in atTop, ∀ τ ∈ T, W τ S = 1 ∧
      ∀ c ∈ cells S, 0 < passMargin τ c ∧ (band τ c).Nonempty :=
  (Filter.eventually_all_finset T).mpr fun τ ht => width_RH hRH hR (hT τ ht)

/-- At full width the supremum is attained in every cell. No monotonicity
of passage as a function of width is needed. -/
theorem full_width_RH (hRH : RiemannHypothesis) (hR : ForwardR) :
    ∀ᶠ S : ℕ in atTop, W 1 S = 1 ∧ lastPassAverage S = 0 ∧
      ∀ c ∈ cells S, 0 < passMargin 1 c ∧ (band 1 c).Nonempty ∧ lastPass c = 1 := by
  filter_upwards [width_RH hRH hR (τ := 1) ⟨zero_lt_one, le_rfl⟩] with S h
  have hz (c : ℕ × ℕ) (hc : c ∈ cells S) : lastPass c = 1 :=
    lastPass_of_full_strict (h.2 c hc).1
  refine ⟨h.1, ?_, fun c hc => ⟨(h.2 c hc).1, (h.2 c hc).2, hz c hc⟩⟩
  have he : (∑ c ∈ cells S, (1 - (lastPass c)^2)) = 0 := by
    apply Finset.sum_eq_zero
    intro c hc
    rw [hz c hc, one_pow, sub_self]
  rw [lastPassAverage, he, zero_div]

theorem lastPassAverage_limit_RH (hRH : RiemannHypothesis) (hR : ForwardR) :
    Tendsto lastPassAverage atTop (𝓝 maximalDisplacement) := by
  rw [maximalDisplacement_eq_zero_iff_RH.mpr hRH]
  exact tendsto_nhds_of_eventually_eq ((full_width_RH hRH hR).mono fun _ h => h.2.1)
def normalizedMoment (τ : ℝ) (c : ℕ × ℕ) (A : ℝ) (k : ℕ) : ℝ :=
  A^k * signedMoment τ c k / (k.factorial:ℝ)

def normalizedMargin (τ : ℝ) (c : ℕ × ℕ) (A : ℝ) : ℝ :=
  (1 + 1/(c.2:ℝ))^2 *
    (normalizedMoment τ c A (c.2-1) * normalizedMoment τ c A (c.2+1)) -
    (normalizedMoment τ c A c.2)^2

private theorem normalized_algebra (n : ℕ) (A L X U : ℝ) :
    (1 + 1/((n+1:ℕ):ℝ))^2 *
      ((A^n * L / (n.factorial:ℝ)) *
        (A^(n+1+1) * U / ((n+1+1).factorial:ℝ))) -
      (A^(n+1) * X / ((n+1).factorial:ℝ))^2 =
    ((A^(n+1) / ((n+1).factorial:ℝ))^2 / ((n+1:ℕ):ℝ)) *
      ((((n+1:ℕ):ℝ) + 1) * L * U - ((n+1:ℕ):ℝ) * X^2) := by
  have hf : 0 < (n.factorial:ℝ) := by positivity
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ A]
  field_simp
  <;> ring

theorem normalize_margin (τ : ℝ) {c : ℕ × ℕ} (hj : 0 < c.2) (A : ℝ) :
    normalizedMargin τ c A =
      ((A^c.2 / (c.2.factorial:ℝ))^2 / (c.2:ℝ)) * passMargin τ c := by
  rcases c with ⟨s,j⟩
  cases j with
  | zero => exact (Nat.lt_irrefl 0 hj).elim
  | succ n =>
    exact normalized_algebra n A (signedMoment τ (s,n+1) n)
      (signedMoment τ (s,n+1) (n+1)) (signedMoment τ (s,n+1) (n+1+1))

theorem strict_normalized_iff (τ : ℝ) {c : ℕ × ℕ} (hj : 0 < c.2) {A : ℝ} (hA : 0 < A) :
    0 < normalizedMargin τ c A ↔ 0 < passMargin τ c := by
  rw [normalize_margin τ hj]
  exact mul_pos_iff_of_pos_left (by positivity)

/-- The critical relative tolerance in the symmetric comparison is exact. -/
theorem relative_tolerance_iff {j : ℝ} (hj : 0 < j) (ε : ℝ) :
    1 + ε < (1 + 1/j) * (1 - ε) ↔ (2*j + 1)*ε < 1 := by
  constructor <;> intro h
  · field_simp at h
    linarith only [h]
  · field_simp
    linarith only [h]

/-- A bound on the product of the neighbors suffices. Individual signs,
a common geometric ratio, and a lower bound for the middle are unnecessary. -/
theorem strict_of_relative {τ : ℝ} {c : ℕ × ℕ} (hj : 0 < c.2)
    {A M ε : ℝ} (hA : 0 < A) (hM : 0 < M)
    (he : (2*(c.2:ℝ) + 1)*ε < 1)
    (hm : |normalizedMoment τ c A c.2| ≤ M*(1+ε))
    (hn : (M*(1-ε))^2 ≤
      normalizedMoment τ c A (c.2-1) * normalizedMoment τ c A (c.2+1)) :
    0 < passMargin τ c := by
  have hj' : 0 < (c.2:ℝ) := Nat.cast_pos.mpr hj
  have hs : |normalizedMoment τ c A c.2| < (1 + 1/(c.2:ℝ)) * (M*(1-ε)) := by
    refine hm.trans_lt ((mul_lt_mul_of_pos_left
      ((relative_tolerance_iff hj' ε).mpr he) hM).trans_eq ?_)
    ring
  have hsq := (sq_lt_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hs.le)).mpr hs
  rw [sq_abs, mul_pow] at hsq
  apply (strict_normalized_iff τ hj hA).mp
  exact sub_pos.mpr (hsq.trans_le (mul_le_mul_of_nonneg_left hn (sq_nonneg _)))

/-- This gives a sufficient analytic input for the forward direction with
a choice of scale and comparison error separately in each cell. -/
theorem forward_of_moment_bounds
    (h : ∀ τ ∈ Set.Ioc (0:ℝ) 1, maximalDisplacement ≤ (1 - τ^2)/2 →
      ∀ᶠ S : ℕ in atTop, ∀ c ∈ cells S, ∃ A M ε : ℝ, 0 < A ∧ 0 < M ∧
        (2*(c.2:ℝ) + 1)*ε < 1 ∧ |normalizedMoment τ c A c.2| ≤ M*(1+ε) ∧
        (M*(1-ε))^2 ≤
          normalizedMoment τ c A (c.2-1) * normalizedMoment τ c A (c.2+1)) :
    ForwardR := by
  intro τ ht hd
  filter_upwards [eventually_gt_atTop (0:ℕ), h τ ht hd] with S hS hb
  intro c hc
  have hj := (pow_pos hS 4).trans_le (mem_cells.mp hc).2.1
  obtain ⟨A,M,ε,hA,hM,he,hm,hn⟩ := hb c hc
  exact strict_of_relative hj hA hM he hm hn



end RiemannResearch.RH.Burnol.PrimeAiryGrid.Rectangle
