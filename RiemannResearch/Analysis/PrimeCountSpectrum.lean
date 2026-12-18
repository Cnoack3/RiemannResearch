import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.LandauPrimeCountingWindow
import RiemannResearch.Analysis.OrbitHorizontalReadout
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-!
# Recovering the inclusive zero count from the nonzero harmonics

Source: the prime-power Parseval question. The off-diagonal matrix uses no
zero-frequency reading. Its shift by the total mass is a Gram matrix on
occurrence labels, so the rank bound allows repeated ordinates and aliases.
The signed contour version uses RH to remove horizontal marks.
-/

noncomputable section
open Filter Matrix Zeta23
open scoped Topology ComplexOrder
namespace RiemannResearch.Analysis.PrimeCountSpectrum
open ActualZeroOrdinate ZeroOrdinate PrimeCountingWindow

/-- Real eigenvalues specified by nonzero complex eigenvectors. -/
def values {K : ℕ} (B : Matrix (Fin K) (Fin K) ℂ) : Set ℝ :=
  {x | ∃ v : Fin K → ℂ, v ≠ 0 ∧ B *ᵥ v = (x : ℂ) • v}

theorem least_of_gram {K n : ℕ} {ι : Type} [Fintype ι]
    {B : Matrix (Fin K) (Fin K) ℂ} (V : Matrix (Fin K) ι ℂ)
    (hB : B + (n : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) = V * Vᴴ)
    (hk : Fintype.card ι < K) : IsLeast (values B) (-(n : ℝ)) := by
  classical
  constructor
  · have hker : LinearMap.ker (Vᴴ).mulVecLin ≠ ⊥ := by
      apply LinearMap.ker_ne_bot_of_finrank_lt
      simpa using hk
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hker
    change Vᴴ *ᵥ v = 0 at hv
    refine ⟨v, hv0, ?_⟩
    have h := congrArg (fun M => M *ᵥ v) hB
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero] at h
    simpa only [Complex.ofReal_neg, Complex.ofReal_natCast, neg_smul] using
      eq_neg_of_add_eq_zero_left h
  · rintro x ⟨v,hv,hx⟩
    have hp := (Matrix.posSemidef_self_mul_conjTranspose V).dotProduct_mulVec_nonneg v
    rw [← hB, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hx,
      ← add_smul, dotProduct_smul, smul_eq_mul] at hp
    have hs : 0 < (star v ⬝ᵥ v).re :=
      (Complex.pos_iff.mp (Matrix.dotProduct_star_self_pos_iff.mpr hv)).1
    have hn := (Complex.nonneg_iff.mp hp).1
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, zero_add, zero_mul,
      sub_zero] at hn
    have hh := nonneg_of_mul_nonneg_left hn hs
    linarith

/-- A row frequency indexed by the power of the base. -/
def freq (p : ℕ) {K : ℕ} (j : Fin K) : ℝ := (j.val : ℝ) * Real.log p

def off (T : ℝ) (p K : ℕ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.of fun j k => if j = k then 0 else ordinateSum T (freq p j - freq p k)

def samples (T : ℝ) (p K : ℕ) : Matrix (Fin K) (Copies T) ℂ :=
  Matrix.of fun j c => phase (freq p j) (copyOrdinate T c)

theorem gram (T : ℝ) (p K : ℕ) :
    off T p K + (Ncount 0 T : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) =
      samples T p K * (samples T p K)ᴴ := by
  classical
  ext j k
  simp only [off, samples, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, smul_eq_mul,
    ← phase_sub]
  by_cases h : j = k
  · subst k
    simp only [if_true, mul_one, zero_add, sub_self, phase_zero, Finset.sum_const,
      Finset.card_univ, card_copies, nsmul_eq_mul]
  · simp [h, ordinateSum, sum_eq_copies, copyOrdinate]

theorem reconstruction (T : ℝ) (p K : ℕ) (h : Ncount 0 T < K) :
    IsLeast (values (off T p K)) (-(Ncount 0 T : ℝ)) := by
  apply least_of_gram (samples T p K) (gram T p K)
  simpa only [card_copies] using h

theorem reconstruct_limit (T : ℝ) (p : ℕ) :
    Tendsto (fun K => -sInf (values (off T p K))) atTop (𝓝 (Ncount 0 T : ℝ)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (Ncount 0 T)] with K hK
  simp only [(reconstruction T p K hK).csInf_eq, neg_neg]

def contourOff (A T : ℝ) (p K : ℕ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.of fun j k => if j = k then 0 else markedPrimePrefix A T (freq p j - freq p k)

theorem contour_reconstruction (hrh : RiemannHypothesis) {A : ℝ} (ha : 0 < A)
    (hb : cutoff A = ∅) (T : ℝ) (p K : ℕ) (h : Ncount 0 T < K) :
    IsLeast (values (contourOff A T p K)) (-(Ncount 0 T : ℝ)) := by
  simpa only [off, contourOff, markedPrimePrefix_eq_landauSum ha hb,
    HorizontalCircle.raw_transfer_of_rh hrh] using reconstruction T p K h

/-- The number of rows can be prescribed from T, independently of N(T). -/
def rows (ε T : ℝ) : ℕ := ⌊(1+ε) * (T * Real.log T / (2 * Real.pi))⌋₊ + 1

theorem eventually_enough_rows {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, Ncount 0 T < rows ε T := by
  have he := tendsto_count_div_mainTerm.eventually
    (gt_mem_nhds (show (1:ℝ) < 1+ε by linarith))
  filter_upwards [he,eventually_gt_atTop (1:ℝ)] with T hh ht
  have hp : 0 < T * Real.log T / (2 * Real.pi) :=
    div_pos (mul_pos (zero_lt_one.trans ht) (Real.log_pos ht)) (by positivity)
  exact Nat.lt_succ_of_le (Nat.le_floor ((div_lt_iff₀ hp).mp hh).le)

theorem eventually_reconstruction {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ p : ℕ,
      IsLeast (values (off T p (rows ε T))) (-(Ncount 0 T : ℝ)) := by
  filter_upwards [eventually_enough_rows hε] with T hT p
  exact reconstruction T p _ hT

theorem eventually_contour (hrh : RiemannHypothesis) {A ε : ℝ} (ha : 0 < A)
    (hb : cutoff A = ∅) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ p : ℕ,
      IsLeast (values (contourOff A T p (rows ε T))) (-(Ncount 0 T : ℝ)) := by
  filter_upwards [eventually_enough_rows hε] with T hT p
  exact contour_reconstruction hrh ha hb T p _ hT

#print axioms eventually_contour
#print axioms reconstruction
#print axioms reconstruct_limit
#print axioms contour_reconstruction

end RiemannResearch.Analysis.PrimeCountSpectrum
