import RiemannResearch.Analysis.FiniteWindowCovariance
import RiemannResearch.Analysis.ModFourPrimeVariance
import RiemannResearch.Analysis.ModFourVarianceGRH
import Mathlib.Analysis.SpecialFunctions.Pow.Real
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
open Finset Filter
open scoped Topology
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

/-- Exact convolution at every output position, including both endpoints. -/
theorem window_prefix_clipped (N k H : ℕ) :
    (∑ j ∈ range H, zeroExtend (coefficients N) ((k : ℤ) - j)) =
      psi (min N (k+1)) - psi (min N (k+1-H)) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [sum_range_succ, ih]
    by_cases h : H ≤ k
    · by_cases hn : k-H < N
      · have hi : (k : ℤ) - H = ((⟨k-H, hn⟩ : Fin N).val : ℤ) := by
          simp only [Nat.cast_sub h]
        have h₁ : min N (k+1-H) = k-H+1 := by omega
        have h₂ : min N (k+1-(H+1)) = k-H := by omega
        rw [hi, zeroExtend_at_fin, h₁, h₂, psi_succ (k-H)]
        simp only [coefficients]
        ring
      · rw [zeroExtend_outside _ _ (Or.inr (by omega))]
        have h₁ : min N (k+1-H) = N := by omega
        have h₂ : min N (k+1-(H+1)) = N := by omega
        rw [h₁, h₂, add_zero]
    · rw [zeroExtend_outside _ _ (Or.inl (by omega)),
        show k+1-H = 0 by omega, show k+1-(H+1) = 0 by omega, add_zero]

/-- Absorb the finite initial segment into a positive growth constant. -/
theorem uniform_psi_bound (h : PsiGrowth) (a : ℝ) (ha : 1/2 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, |psi N| ≤ C * (N : ℝ)^a := by
  obtain ⟨C, hC, hE⟩ := h a ha
  obtain ⟨M, hM⟩ := eventually_atTop.mp hE
  let K := C + ∑ n ∈ range M, |psi n|
  have hS : 0 ≤ ∑ n ∈ range M, |psi n| := sum_nonneg fun _ _ => abs_nonneg _
  have hK : 0 < K := by dsimp [K]; linarith
  have hCK : C ≤ K := by dsimp [K]; linarith
  refine ⟨K, hK, ?_⟩
  intro N
  by_cases hN : M ≤ N
  · exact (hM N hN).trans
      (mul_le_mul_of_nonneg_right hCK (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  by_cases hz : N = 0
  · subst N
    have hzero : psi 0 = 0 := by simp [psi]
    rw [hzero, abs_zero]
    exact mul_nonneg hK.le (Real.rpow_nonneg (Nat.cast_nonneg 0) a)
  have h1 : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : 1 ≤ (N : ℝ)^a := Real.one_le_rpow h1 (by linarith)
  have hs : |psi N| ≤ ∑ n ∈ range M, |psi n| :=
    single_le_sum (f := fun n => |psi n|) (fun _ _ => abs_nonneg _) (mem_range.mpr (Nat.lt_of_not_ge hN))
  have hSK : (∑ n ∈ range M, |psi n|) ≤ K := by dsimp [K]; linarith
  have hmul : 0 ≤ K * ((N : ℝ)^a - 1) := mul_nonneg hK.le (sub_nonneg.mpr hp)
  exact (hs.trans hSK).trans (by nlinarith only [hmul])

/-- A uniform prefix bound controls the energy of every zero-extended window. -/
theorem variance_le_uniform_prefix {a C : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hp : ∀ n : ℕ, |psi n| ≤ C * (n : ℝ)^a) (N H : ℕ) :
    variance N H ≤ ((N+H-1 : ℕ) : ℝ) * (2 * C * (N : ℝ)^a)^2 := by
  have hm (m : ℕ) : |psi (min N m)| ≤ C * (N : ℝ)^a := by
    apply (hp _).trans
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _)
        (by exact_mod_cast Nat.min_le_left N m) ha) hC
  unfold variance
  rw [windowEnergy_eq_range]
  calc
    _ ≤ ∑ _k ∈ range (N+H-1), (2 * C * (N : ℝ)^a)^2 := by
      apply sum_le_sum
      intro k hk
      rw [window_prefix_clipped]
      have hw : |psi (min N (k+1)) - psi (min N (k+1-H))| ≤
          2 * C * (N : ℝ)^a := by
        calc
          _ = |psi (min N (k+1)) + -psi (min N (k+1-H))| := by
            rw [sub_eq_add_neg]
          _ ≤ |psi (min N (k+1))| + |-psi (min N (k+1-H))| := by
            simpa only [Real.norm_eq_abs] using
              norm_add_le (psi (min N (k+1))) (-psi (min N (k+1-H)))
          _ = |psi (min N (k+1))| + |psi (min N (k+1-H))| := by rw [abs_neg]
          _ ≤ _ := by linarith [hm (k+1), hm (k+1-H)]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hw 2
    _ = _ := by simp

/-- The comparable-length variance criterion follows from signed prefix growth. -/
theorem longWindows_of_psiGrowth (h : PsiGrowth) : LongWindows := by
  intro ε hε
  let a : ℝ := (1+ε)/2
  have ha : 1/2 < a := by dsimp [a]; linarith
  obtain ⟨C, hC, hp⟩ := uniform_psi_bound h a ha
  refine ⟨1, 8*C^2, by norm_num, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  refine ⟨N, by omega, le_rfl, by simp, ?_⟩
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hcard : ((N+N-1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    exact_mod_cast (show N+N-1 ≤ 2*N by omega)
  have hpow : ((N : ℝ)^a)^2 = (N : ℝ) * (N : ℝ)^ε := by
    rw [sq, ← Real.rpow_add hNr,
      show a+a = 1+ε by dsimp [a]; ring,
      Real.rpow_add hNr, Real.rpow_one]
  calc
    variance N N ≤ ((N+N-1 : ℕ) : ℝ) * (2*C*(N : ℝ)^a)^2 :=
      variance_le_uniform_prefix (by linarith) hC.le hp N N
    _ ≤ (2*(N : ℝ)) * (2*C*(N : ℝ)^a)^2 :=
      mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ = 8*C^2*(N : ℝ)*((N : ℝ)^a)^2 := by ring
    _ = (N : ℝ) * N * ((8*C^2) * (N : ℝ)^ε) := by rw [hpow]; ring

theorem psiGrowth_iff_longWindows : PsiGrowth ↔ LongWindows :=
  ⟨longWindows_of_psiGrowth, psiGrowth_of_longWindows⟩


#print axioms psiGrowth_iff_longWindows
#print axioms beta_grh_of_signed
#print axioms prefixEnergy_le_remainder

end RiemannResearch.Analysis.ModFourPrimeVariance
