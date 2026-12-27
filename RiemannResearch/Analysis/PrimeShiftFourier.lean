import RiemannResearch.Analysis.PrimeShiftRigidity
import RiemannResearch.Analysis.PrimeSpectrumHeight
import RiemannResearch.Analysis.FMZCenteredBands
import RiemannResearch.Analysis.FMZBalancedBands
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic.FunProp

/-!
# Inverse Fourier extraction of the Mellin response from the actual zero sum

Source: user-provided lag-two question. The calculation below adapts
FMZCenteredBands.fourierCoeff_wave_norm_sq to *different* coefficients
on the two sides. PrimeSpectrumHeight supplies the RH estimate for the
unmasked score. The exact saturation uses the continuous plateau of that file.
-/
noncomputable section
open Finset MeasureTheory AddCircle Filter Zeta23
open scoped ComplexConjugate Topology
namespace RiemannResearch.Analysis.PrimeShift
open FMZBands PrimeWordSampling
local notation "μ" => (@AddCircle.haarAddCircle 1 inferInstance)

theorem cross_expansion (s : Finset ℕ) (a b : ℕ → ℝ)
    (x : AddCircle (1 : ℝ)) :
    conj (wave s a x) * wave s b x =
      ∑ n ∈ s, ∑ m ∈ s,
        ((a n * b m : ℝ) : ℂ) * fourier ((m : ℤ) - (n : ℤ)) x := by
  simp only [wave, map_sum, map_mul, Complex.conj_ofReal,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro m hm
  rw [sub_eq_add_neg, fourier_add, fourier_neg, Complex.ofReal_mul]
  ring

/-- Inverse Fourier extraction for two different real amplitude lists. -/
theorem cross_lag (s : Finset ℕ) (a b : ℕ → ℝ) (h : ℕ) :
    fourierCoeff (fun x : AddCircle (1 : ℝ) => conj (wave s a x) * wave s b x)
        (h : ℤ) =
      ((∑ n ∈ s.filter (fun n => n + h ∈ s), a n * b (n + h) : ℝ) : ℂ) := by
  classical
  let f (n m : ℕ) (x : AddCircle (1 : ℝ)) : ℂ :=
    ((a n * b m : ℝ) : ℂ) * fourier ((m : ℤ) - (n : ℤ)) x
  have hf (n m : ℕ) (_ : m ∈ s) : Integrable (f n m) μ :=
    (show Continuous (f n m) by unfold f; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hg (n : ℕ) (_ : n ∈ s) : Integrable (∑ m ∈ s, f n m) μ := by
    have heq : (∑ m ∈ s, f n m) = (fun x => ∑ m ∈ s, f n m x) := by
      funext x
      simp only [Finset.sum_apply]
    rw [heq]
    exact integrable_finsetSum s (hf n)
  have he :
      (fun x : AddCircle (1 : ℝ) => conj (wave s a x) * wave s b x) =
        ∑ n ∈ s, ∑ m ∈ s, f n m := by
    funext x
    simpa only [Finset.sum_apply, f] using cross_expansion s a b x
  rw [he, fourierCoeff.sum s (fun n => ∑ m ∈ s, f n m) hg, Finset.sum_apply,
    Complex.ofReal_sum, Finset.sum_filter]
  apply sum_congr rfl
  intro n hn
  rw [fourierCoeff.sum s (f n) (hf n), Finset.sum_apply]
  by_cases hmem : n + h ∈ s
  · rw [if_pos hmem, Finset.sum_eq_single_of_mem (n + h) hmem]
    · unfold f
      rw [fourierCoeff.const_mul, fourierCoeff_fourier]
      simp
    · intro m hm hne
      unfold f
      rw [fourierCoeff.const_mul, fourierCoeff_fourier,
        Pi.single_eq_of_ne (by omega : (h : ℤ) ≠ (m : ℤ) - (n : ℤ))]
      simp
  · rw [if_neg hmem]
    apply sum_eq_zero
    intro m hm
    have hne : (h : ℤ) ≠ (m : ℤ) - (n : ℤ) := by
      intro heq
      have hmn : m = n + h := by omega
      exact hmem (hmn ▸ hm)
    unfold f
    rw [fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_eq_of_ne hne]
    simp


def marks (A : ℝ) (X n : ℕ) :=
  plateau (spectralScore (A * X * Real.log X) n)

/-- Both waves are built from the same unsieved set of integers and zero list. -/
def zeroLag (A : ℝ) (X : ℕ) (w : ℕ → ℝ) : ℂ :=
  fourierCoeff (fun x : AddCircle (1 : ℝ) =>
    conj (wave (Icc 2 X) (fun n => w n * marks A X n) x) *
      wave (Icc 2 X) (marks A X) x) ((2:ℕ):ℤ)

def Exact (A : ℝ) (X : ℕ) : Prop :=
  ∀ w : ℕ → ℝ, zeroLag A X w = ((∑ n ∈ starts X, w n : ℝ) : ℂ)

theorem exact_of_scores {A : ℝ} {X : ℕ}
    (he : ∀ n : ℕ, 1 < n → n ≤ X →
      |spectralScore (A * X * Real.log X) n - score n| ≤ 1 / 8) :
    Exact A X := by
  intro w
  have hs : starts X = (Icc 2 (X-2)).filter Twin := by
    ext n
    rw [mem_starts, mem_filter, mem_Icc]
    constructor
    · rintro ⟨h,hx⟩
      exact ⟨⟨h.1.two_le, by omega⟩,h⟩
    · rintro ⟨⟨h0,h1⟩,h⟩
      exact ⟨h, by omega⟩
  unfold zeroLag
  rw [cross_lag (Icc 2 X) _ _ 2, lag_support_Icc, hs, sum_filter]
  apply congrArg Complex.ofReal
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨h0,h1⟩ := mem_Icc.mp hn
  unfold marks
  rw [plateau_exact h0 (he n h0 (by omega)),
    plateau_exact (by omega : 1 < n+2) (he (n+2) (by omega) (by omega))]
  by_cases h : n.Prime
  · by_cases hh : (n+2).Prime <;> simp [Twin, h, hh]
  · simp [Twin, h]

theorem actual_fourier (rh : RiemannHypothesis) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop, Exact A X := by
  obtain ⟨A,hA,h⟩ := uniform_score rh
  refine ⟨A,hA,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with X hX
  exact exact_of_scores fun n h0 h1 => hX n h0 (Nat.cast_le.mpr h1)

theorem Exact.ranks {A : ℝ} {X : ℕ} (he : Exact A X) :
    zeroLag A X (fun _ => 1) = ((C X).rank : ℂ) := by
  rw [he _, rank_commutator, rank_shift]
  simp

theorem Exact.moment_read {A : ℝ} {X : ℕ} (he : Exact A X) (k : ℕ) :
    zeroLag A X (fun n => weight n * ratio n ^ k) = response X (-(k:ℂ)) := by
  rw [he _, mellin]
  rfl

theorem Exact.probe_read {A : ℝ} {X : ℕ} (he : Exact A X) :
    (zeroLag A X (atom X)).re = probe X := by
  rw [he _, probe_eq, Complex.ofReal_re]

/-- The unproved input is the cofinal lower bound on the right. -/
theorem actual_rigidity (rh : RiemannHypothesis) :
    ∃ A : ℝ, 0 < A ∧ (∀ᶠ X : ℕ in atTop, Exact A X) ∧
      ((∀ k : ℕ, ∃ X : ℕ, k < (T X).rank) ↔
        ∀ M : ℕ, ∃ j ≥ M, Real.exp (-8) ≤ (zeroLag A (2^j) (atom (2^j))).re) := by
  obtain ⟨A,hA,he⟩ := actual_fourier rh
  obtain ⟨B,hB⟩ := eventually_atTop.1 he
  refine ⟨A,hA,he,?_⟩
  rw [dyadic_iff]
  constructor
  · intro h M
    obtain ⟨j,hj,hp⟩ := h (max B M)
    have e := hB (2^j) (((le_max_left B M).trans hj).trans (Nat.lt_two_pow_self).le)
    exact ⟨j,(le_max_right B M).trans hj, by rwa [e.probe_read]⟩
  · intro h M
    obtain ⟨j,hj,hp⟩ := h (max B M)
    have e := hB (2^j) (((le_max_left B M).trans hj).trans (Nat.lt_two_pow_self).le)
    exact ⟨j,(le_max_right B M).trans hj, by rwa [← e.probe_read]⟩

end RiemannResearch.Analysis.PrimeShift
