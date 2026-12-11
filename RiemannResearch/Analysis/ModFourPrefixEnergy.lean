import RiemannResearch.Analysis.FiniteWindowCovariance
import RiemannResearch.Analysis.ModFourPrimeVariance
import RiemannResearch.Analysis.ModFourSignedVariance
import RiemannResearch.NumberTheory.ChiFourCorrelation
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Recovering mean square prefix sums from a single length

Every initial segment is covered by at most J adjacent windows when N ≤ JH.
Endpoints are zero extended. The estimate is deterministic and uses no
assumption on the prime sums or on the zeros of beta.
-/

noncomputable section
open Finset
open scoped ArithmeticFunction
open RiemannResearch.NumberTheory.ChiFourCorrelation
open RiemannResearch.Analysis.FiniteWindowEnergy

namespace RiemannResearch.Analysis.ModFourPrimeVariance

def prefixEnergy (K : ℕ) := ∑ k ∈ range K, psi (k+1)^2

private theorem psi_succ (n : ℕ) :
    psi (n+1) = psi n + Λ (n+1) * value (n+1) := by
  have he (m : ℕ) : psi m = ∑ k ∈ range m, Λ (k+1) * value (k+1) :=
    Fin.sum_univ_eq_sum_range (fun k => Λ (k+1) * value (k+1)) m
  rw [he, he, sum_range_succ]

theorem window_prefix {k N : ℕ} (hk : k < N) (H : ℕ) :
    (∑ j ∈ range H, zeroExtend (coefficients N) ((k : ℤ) - j)) =
      psi (k+1) - psi (k+1-H) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [sum_range_succ, ih]
    by_cases h : H ≤ k
    · have hn : k-H < N := by omega
      have he : (k : ℤ) - H = ((⟨k-H, hn⟩ : Fin N).val : ℤ) := by
        simp only [Nat.cast_sub h]
      rw [he, zeroExtend_at_fin, show k+1-H = k-H+1 by omega, psi_succ (k-H),
        show k+1-(H+1) = k-H by omega]
      simp only [coefficients]
      ring
    · rw [zeroExtend_outside _ _ (Or.inl (by omega)),
        show k+1-H = 0 by omega, show k+1-(H+1) = 0 by omega, add_zero]

private theorem shifted_energy (K H : ℕ) :
    (∑ k ∈ range K, psi (k+1-H)^2) = prefixEnergy (K-H) := by
  induction K with
  | zero => simp [prefixEnergy]
  | succ K ih =>
    rw [sum_range_succ, ih]
    by_cases h : H ≤ K
    · rw [show K+1-H = K-H+1 by omega, prefixEnergy, prefixEnergy, sum_range_succ]
    · rw [show K+1-H = 0 by omega, show K-H = 0 by omega]
      simp [psi]

private theorem initial_windows {N H K : ℕ} (hh : 0 < H) (hk : K ≤ N) :
    ∑ k ∈ range K, (psi (k+1) - psi (k+1-H))^2 ≤ variance N H := by
  rw [variance, windowEnergy_eq_range]
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg
    (range_mono (show K ≤ N+H-1 by omega)) (fun _ _ _ => sq_nonneg _))
  apply sum_congr rfl
  intro k h
  rw [window_prefix ((mem_range.mp h).trans_le hk)]

/-- The full prefix mean square costs only the square of the number of blocks. -/
theorem prefixEnergy_le_variance {N H J : ℕ} (hh : 0 < H) (hN : N ≤ J * H) :
    prefixEnergy N ≤ (J : ℝ)^2 * variance N H := by
  suffices ∀ K ≤ N, K ≤ J * H → prefixEnergy K ≤ (J : ℝ)^2 * variance N H from
    this N le_rfl hN
  clear hN
  induction J with
  | zero =>
    intro K _ h
    have hK : K = 0 := by simpa using h
    simp [hK, prefixEnergy]
  | succ J ih =>
    intro K hk h
    rw [Nat.succ_mul] at h
    have hw := initial_windows hh hk
    by_cases hj : J = 0
    · subst J
      have he (k : ℕ) (hmem : k ∈ range K) : psi (k+1-H) = 0 := by
        have := mem_range.mp hmem
        simp only [Nat.zero_mul, zero_add] at h
        rw [show k+1-H = 0 by omega]
        simp [psi]
      have hu : prefixEnergy K = ∑ k ∈ range K, (psi (k+1) - psi (k+1-H))^2 := by
        apply sum_congr rfl
        intro k hmem
        rw [he k hmem, sub_zero]
      rw [hu]
      simpa using hw
    have hjp : 0 < (J : ℝ) := by positivity
    have hs := ih (K-H) (by omega) (by omega)
    have ht : (J : ℝ) * prefixEnergy K ≤
        ((J : ℝ)+1) * (J * ∑ k ∈ range K, (psi (k+1)-psi (k+1-H))^2) +
        ((J : ℝ)+1) * prefixEnergy (K-H) := by
      rw [← shifted_energy, prefixEnergy, mul_sum, mul_sum, mul_sum, mul_sum,
        ← sum_add_distrib]
      apply sum_le_sum
      intro k _
      nlinarith only [sq_nonneg ((J : ℝ) * (psi (k+1)-psi (k+1-H)) - psi (k+1-H))]
    apply le_of_mul_le_mul_left _ hjp
    apply ht.trans
    push_cast
    calc
      _ ≤ ((J : ℝ)+1) * (J * variance N H) +
          ((J : ℝ)+1) * ((J : ℝ)^2 * variance N H) := by
        gcongr
      _ = _ := by ring

/-- A single signed pair estimate controls every earlier partial sum in mean square. -/
theorem prefixEnergy_le_remainder {N H J : ℕ} (hh : 0 < H) (h : H ≤ N) (hN : N ≤ J * H) :
    prefixEnergy N ≤ (J : ℝ)^2 *
      ((N : ℝ) * H * ((Real.log N)^2 + 2 * (Real.log 2)^2) + 2 * remainder N H) :=
  (prefixEnergy_le_variance hh hN).trans
    (mul_le_mul_of_nonneg_left (variance_upper h) (sq_nonneg _))

#print axioms beta_grh_of_signed
#print axioms prefixEnergy_le_remainder

end RiemannResearch.Analysis.ModFourPrimeVariance
