# Lean handoff for prime-phase Gram curvature

These proof candidates accompany the [paper](PRIME_ORDINATE_GRAM_CURVATURE.md). All code fences below are consecutive pieces of one proposed file. Its base is `f5dd3094de048f1c063a50a28802d44692d25b5a`, with Mathlib revision `51e6992efd06126df61a496bebf8f49482a4e129`. This is the original draft. The revised declarations are in [PrimeGramCurvature.lean](Analysis/PrimeGramCurvature.lean), including the finite-cutoff strengthening `rawDet_relative_to_variance`. The triangle integration and general simplex argument are transcribed below as mathematical proofs with their implementation steps. The signed count comparison is an open arithmetic hypothesis.

The implementation also proves the finite CDF integration identity, uniform-in-degree moment bounds, and the unrestricted shrinking-gap limit in [PrimeGramMoments.lean](Analysis/PrimeGramMoments.lean). The all-rank Hilbert recursion and rank-three normalization are checked in [PrimeGramHilbert.lean](Analysis/PrimeGramHilbert.lean).

Two elementary routes to the signed prime discrepancy are given in Section 1 of the paper. The upper proof retains the six powers $4,8,9,16,25,27$ in the factorial identity and uses six rational dyadic certificates below 256. For the lower proof, Mathlib supplies `Nat.factorization_factorial_le_div_pred`; the remaining prime cost telescopes after 32. Both arithmetic estimates are formalized in [PrimeReciprocalLogUpper.lean](RH/PrimeReciprocalLogUpper.lean) and [PrimeReciprocalLogLower.lean](RH/PrimeReciprocalLogLower.lean). [PrimeGramOneSided.lean](Analysis/PrimeGramOneSided.lean) establishes the signed variance bounds and [PrimeGramSharp.lean](Analysis/PrimeGramSharp.lean) proves (1) and its integrated version. The [entire sine profile](Analysis/PrimeGramSineProfile.lean), [signed sixth-order Taylor remainder](Analysis/PrimeGramSixthOrder.lean), and [two-term curvature estimate](Analysis/PrimeGramFourthMoment.lean) implement the rest of Section 2. The [Volterra recursion](Analysis/PrimeGramVolterra.lean) and [physical factorization](Analysis/PrimeGramClusters.lean) implement Section 3. The [triple integral](Analysis/PrimeGramTripleIntegral.lean) gives the ordered coefficient π⁶/32400.

[PrimeGramContour.lean](Analysis/PrimeGramContour.lean) identifies the normalized contour residual and finite-scale count quantization. [PrimeGramStopLoss.lean](Analysis/PrimeGramStopLoss.lean) proves the inclusive secant for the zero-mode factorial scan. [PrimeGramFactorialScan.lean](Analysis/PrimeGramFactorialScan.lean) gives the finite label-subset comparison for every rank.

[PrimeGramClusters.lean](Analysis/PrimeGramClusters.lean) proves the physical Gram factorization and the all-rank limit without a lower bound on node spacing.

The [interlacing recursion](Analysis/InterlacingFourier.lean) and [box mass](Analysis/InterlacingAlternant.lean) give the signed bound for a [Fourier minor](Analysis/InterlacingMinor.lean). Integration against the product frequency measure proves the [general measure bound](Analysis/InterlacingGram.lean). Its [prime specialization](Analysis/PrimeGramInterlacing.lean) retains the exact finite-cutoff coalescent mass and the factor π²⌊k/2⌋².

[PrimeGramShape.lean](Analysis/PrimeGramShape.lean) formalizes the quadratic diameter bound (8), including the exact factorial normalization.

[PrimeGramClusterIntegral.lean](Analysis/PrimeGramClusterIntegral.lean) proves the all-rank ordered integral and its explicit error (13). [PrimeGramClusterTransfer.lean](Analysis/PrimeGramClusterTransfer.lean) proves that matching the sharp asymptotic is equivalent to signed comparison at the same scales. [PrimeGramConsecutive.lean](Analysis/PrimeGramConsecutive.lean) bounds the nonconsecutive overcount by inclusive triples.

The actual signed factorial scan follows from the [all-rank integral window identity](Analysis/PrimeGramWindowFactorial.lean). The [occupied-span criterion](Analysis/PrimeGramOccupiedSpans.lean) reduces uniform upper comparisons to the jump widths. [PrimeGramNonresonance.lean](Analysis/PrimeGramNonresonance.lean) gives the three-prime nonresonance argument at every nonzero gap. The [pair](Analysis/PrimeGramExplicitStrike.lean) and [all-rank](Analysis/PrimeGramClusterStrike.lean) single-strike theorems retain the signed scan premise and include tied occurrence labels. The numerical bound is also stated directly for the zero-mode factorial scan at physical width $4q/(3L_T)$. The [unclipped comparison](Analysis/PrimeGramUnclippedComparison.lean) characterizes finite-scale signed limits and proves the half-pair separation for the detector itself. The [ordered signed bound](Analysis/PrimeGramInterlacingIntegral.lean) gives an upper coefficient at the actual cutoff for every width. The [mesh reduction](Analysis/PrimeGramSignedMesh.lean) interpolates signed cancellation from bracketing widths with ratio tending to one. Signed contour cancellation for the actual zeros on growing count scales remains open.

## Finite weighted differences and the actual kernel

```lean
import RiemannResearch.Analysis.PrimeOrdinatePhaseGram
import RiemannResearch.Analysis.DyadicPositivePairContour
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

open Finset MeasureTheory
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimeGramCurvature
open RiemannResearch.RH MontgomeryPrimeTrace MontgomeryPositiveGap
open DyadicAnchoredSinePairs

variable {ι : Type*}

def diffSum (s : Finset ι) (w x : ι → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, w i * w j * f (x i - x j)

private theorem separated (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, a i * b j) =
      (∑ i ∈ s, a i) * (∑ j ∈ s, b j) := by
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]

private theorem diffSum_sub (s : Finset ι) (w x : ι → ℝ) (f h : ℝ → ℝ) :
    diffSum s w x (fun z ↦ f z - h z) = diffSum s w x f - diffSum s w x h := by
  simp only [diffSum, mul_sub, Finset.sum_sub_distrib]

private theorem diffSum_scale (s : Finset ι) (w x : ι → ℝ) (a : ℝ) (f : ℝ → ℝ) :
    diffSum s w x (fun z ↦ a * f z) = a * diffSum s w x f := by
  unfold diffSum
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem diffSum_mono {s : Finset ι} {w x : ι → ℝ} {f h : ℝ → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hf : ∀ i ∈ s, ∀ j ∈ s, f (x i - x j) ≤ h (x i - x j)) :
    diffSum s w x f ≤ diffSum s w x h := by
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_left (hf i hi j hj) (mul_nonneg (hw i hi) (hw j hj))

def varianceMass (s : Finset ι) (w x : ι → ℝ) : ℝ :=
  diffSum s w x (fun z ↦ z ^ 2) / 2

theorem varianceMass_eq (s : Finset ι) (w x : ι → ℝ) :
    varianceMass s w x =
      (∑ i ∈ s, w i) * (∑ i ∈ s, w i * x i ^ 2) - (∑ i ∈ s, w i * x i) ^ 2 := by
  have hp (i j : ι) :
      w i * w j * (x i - x j)^2 =
        (w i * x i^2) * w j + w i * (w j * x j^2) -
          (2 * (w i * x i)) * (w j * x j) := by ring
  have ht : (∑ i ∈ s, 2 * (w i * x i)) = 2 * ∑ i ∈ s, w i * x i := by
    rw [Finset.mul_sum]
  unfold varianceMass diffSum
  simp only [hp, Finset.sum_add_distrib, Finset.sum_sub_distrib, separated, ht]
  ring

theorem cosPair_identity (s : Finset ι) (w x : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, w i)^2 - ((∑ i ∈ s, w i * Real.cos (c*x i))^2 +
      (∑ i ∈ s, w i * Real.sin (c*x i))^2) =
      diffSum s w x (fun z ↦ 1 - Real.cos (c*z)) := by
  have hp (i j : ι) :
      w i*w j*(1-Real.cos (c*(x i-x j))) =
        w i*w j - (w i*Real.cos (c*x i))*(w j*Real.cos (c*x j)) -
          (w i*Real.sin (c*x i))*(w j*Real.sin (c*x j)) := by
    rw [show c*(x i-x j) = c*x i-c*x j by ring, Real.cos_sub]
    ring
  unfold diffSum
  simp only [hp, Finset.sum_sub_distrib, separated]
  ring

def diagSq (T : ℝ) := ‖primeOnlyKernel T 0‖^2
def rawDet (T g : ℝ) := diagSq T - ‖primeOnlyKernel T g‖^2

theorem pairDet_eq_raw {T : ℝ} (hT : 1 < T) (a b : ℝ) :
    PrimeOrdinatePhaseGram.pairDet T a b =
      (rawDet T (unfoldingScale T * (b-a)) : ℂ) := by
  have hd : (primeOnlyKernel T 0)^2 = (diagSq T : ℂ) := by
    unfold diagSq
    rw [primeOnlyKernel_zero]
    simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [PrimeOrdinatePhaseGram.pairDet_eq_mass_sq_sub_norm hT, hd, rawDet,
    Complex.ofReal_sub]

def rows (T : ℝ) := Finset.range (⌊T⌋₊ + 1)
def weight (T : ℝ) (n : ℕ) := primeSquareWeight n / Real.log T
def freq (T : ℝ) (n : ℕ) := Real.log n / Real.log T

theorem rawDet_eq_cosPair (T g : ℝ) :
    rawDet T g = diffSum (rows T) (weight T) (freq T)
      (fun z ↦ 1 - Real.cos (2*Real.pi*g*z)) := by
  let y := fun n : ℕ ↦ freq T n - 1/2
  let c := 2*Real.pi*g
  have hz : primeOnlyKernel T 0 = ((∑ n ∈ rows T, weight T n : ℝ) : ℂ) := by
    simp [primeOnlyKernel, centeredLogPhase, rows, weight]
  have hr : (primeOnlyKernel T g).re = ∑ n ∈ rows T, weight T n * Real.cos (c*y n) := by
    simp [primeOnlyKernel, centeredLogPhase, rows, weight, y, freq, c, Complex.mul_re]
  have hi : (primeOnlyKernel T g).im = ∑ n ∈ rows T, weight T n * Real.sin (c*y n) := by
    simp [primeOnlyKernel, centeredLogPhase, rows, weight, y, freq, c, Complex.mul_im]
  have hs : ‖primeOnlyKernel T g‖ ^ 2 =
      (∑ n ∈ rows T, weight T n * Real.cos (c*y n))^2 +
      (∑ n ∈ rows T, weight T n * Real.sin (c*y n))^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hr, hi]
    ring
  have hd : diagSq T = (∑ n ∈ rows T, weight T n)^2 := by
    simp [diagSq, hz, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [rawDet, hd, hs, cosPair_identity]
  unfold diffSum
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have he : y i - y j = freq T i - freq T j := by dsimp [y]; ring
  simp only [he, c]
```

At $T>1$ each nonzero row weight is nonnegative, and each prime frequency lies in $[0,1]$. All rows are admissible in `diffSum_mono` because $\log 0=\log 1=0$ in Lean, $n\le\lfloor T\rfloor$ on `rows T`, and all integers $n\ge1$ have nonnegative log. Alternatively filter by `Nat.Prime` and simplify the zero weights. These two finite sums give the same values.

## Taylor loss and pair assembly

```lean
def cosLoss (t : ℝ) := t^2/2 - (1 - Real.cos t)

theorem cosLoss_bounds (t : ℝ) : 0 ≤ cosLoss t ∧ cosLoss t ≤ t^4/24 := by
  constructor
  · unfold cosLoss
    linarith only [Real.one_sub_sq_div_two_le_cos (x := t)]
  · have half (a : ℝ) : cosLoss (2*a) ≤ (2*a)^4/24 := by
      have htrig := Real.sin_sq_eq_half_sub a
      have he : cosLoss (2*a) = 2*((a-Real.sin a)*(a+Real.sin a)) := by
        unfold cosLoss
        nlinarith only [htrig]
      have hadd : |a+Real.sin a| ≤ 2*|a| := by
        calc
          _ ≤ |a| + |Real.sin a| := abs_add_le _ _
          _ ≤ |a| + |a| := add_le_add_left (Real.abs_sin_le_abs (x := a)) _
          _ = _ := by ring
      calc
        cosLoss (2*a) = _ := he
        _ ≤ 2*|(a-Real.sin a)*(a+Real.sin a)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
        _ = 2*(|a-Real.sin a|*|a+Real.sin a|) := by rw [abs_mul]
        _ ≤ 2*((|a|^3/6)*(2*|a|)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul (Real.abs_sub_sin_le a) hadd (abs_nonneg _) (by positivity)
        _ = (2/3 : ℝ) * (|a|^2)^2 := by ring
        _ = (2*a)^4/24 := by rw [sq_abs]; ring
    have h := half (t/2)
    rwa [show 2*(t/2) = t by ring] at h

def lossSum (s : Finset ι) (w x : ι → ℝ) (g : ℝ) :=
  diffSum s w x (fun z ↦ cosLoss (2*Real.pi*g*z))

theorem finite_pair_split (s : Finset ι) (w x : ι → ℝ) (g : ℝ) :
    diffSum s w x (fun z ↦ 1 - Real.cos (2*Real.pi*g*z)) =
      4*Real.pi^2*g^2*varianceMass s w x - lossSum s w x g := by
  have he : (fun z : ℝ ↦ 1 - Real.cos (2*Real.pi*g*z)) =
      (fun z ↦ (2*Real.pi^2*g^2)*z^2 - cosLoss (2*Real.pi*g*z)) := by
    funext z
    unfold cosLoss
    ring
  rw [he, diffSum_sub, diffSum_scale, varianceMass, lossSum]
  ring

theorem finite_loss_bounds {s : Finset ι} {w x : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hx : ∀ i ∈ s, ∀ j ∈ s, |x i-x j| ≤ 1) (g : ℝ) :
    0 ≤ lossSum s w x g ∧
      lossSum s w x g ≤ (4/3 : ℝ)*Real.pi^4*g^4*varianceMass s w x := by
  constructor
  · unfold lossSum diffSum
    exact Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦
      mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (cosLoss_bounds _).1
  · calc
      lossSum s w x g ≤ diffSum s w x (fun z ↦ ((2*Real.pi*g)^4/24)*z^2) := by
        apply diffSum_mono hw
        intro i hi j hj
        let z := x i-x j
        have hb := abs_le.mp (hx i hi j hj)
        have hz : z^2 ≤ 1 := by
          have h₀ : 0 ≤ 1-z := by dsimp [z]; linarith [hb.2]
          have h₁ : 0 ≤ 1+z := by dsimp [z]; linarith [hb.1]
          nlinarith only [mul_nonneg h₀ h₁]
        have hz4 : z^4 ≤ z^2 := by
          nlinarith only [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hz)]
        calc
          cosLoss (2*Real.pi*g*z) ≤ (2*Real.pi*g*z)^4/24 := (cosLoss_bounds _).2
          _ = ((2*Real.pi*g)^4/24)*z^4 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hz4 (by positivity)
      _ = _ := by rw [diffSum_scale, varianceMass]; ring

theorem assemble_pair {D V R g ε : ℝ}
    (he : D = 4*Real.pi^2*g^2*V - R)
    (hV : |V - 1/12| ≤ 2*ε/3) (hcap : V ≤ 1/4)
    (hR₀ : 0 ≤ R) (hR : R ≤ (4/3 : ℝ)*Real.pi^4*g^4*V) :
    |D - (Real.pi^2/3)*g^2| ≤ (8/3 : ℝ)*Real.pi^2*ε*g^2 + (Real.pi^4/3)*g^4 := by
  let a := 4*Real.pi^2*g^2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hsub : D - (Real.pi^2/3)*g^2 = a*(V-1/12) - R := by rw [he]; dsimp [a]; ring
  rw [hsub]
  calc
    _ ≤ |a*(V-1/12)| + |R| := abs_sub _ _
    _ = a*|V-1/12| + R := by rw [abs_mul, abs_of_nonneg ha, abs_of_nonneg hR₀]
    _ ≤ a*(2*ε/3) + ((4/3 : ℝ)*Real.pi^4*g^4)*(1/4) :=
      add_le_add (mul_le_mul_of_nonneg_left hV ha)
        (hR.trans (mul_le_mul_of_nonneg_left hcap (by positivity)))
    _ = _ := by dsimp [a]; ring

theorem row_weight_nonneg {T : ℝ} (hT : 1 < T) (n : ℕ) : 0 ≤ weight T n := by
  unfold weight
  apply div_nonneg _ (Real.log_pos hT).le
  by_cases hp : n.Prime
  · rw [primeSquareWeight, if_pos hp]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) (Nat.cast_nonneg n)
  · simp [primeSquareWeight, hp]

theorem row_frequency_bounds {T : ℝ} (hT : 1 < T) {n : ℕ} (hn : n ∈ rows T) :
    0 ≤ freq T n ∧ freq T n ≤ 1 := by
  by_cases hz : n = 0
  · simp [freq, hz]
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  have hfloor : n ≤ ⌊T⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have hcast : (n : ℝ) ≤ ⌊T⌋₊ := by exact_mod_cast hfloor
  have hnT : (n : ℝ) ≤ T := hcast.trans (Nat.floor_le (zero_le_one.trans hT.le))
  exact ⟨div_nonneg (Real.log_nonneg hn₁) (Real.log_pos hT).le,
    (div_le_one (Real.log_pos hT)).mpr (Real.log_le_log (zero_lt_one.trans_le hn₁) hnT)⟩

theorem variance_cap {s : Finset ι} {w x : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1)
    (hM : (∑ i ∈ s, w i) ≤ 1) : varianceMass s w x ≤ 1/4 := by
  let M := ∑ i ∈ s, w i
  let m := ∑ i ∈ s, w i * x i
  have hM₀ : 0 ≤ M := Finset.sum_nonneg hw
  have hM₁ : M ≤ 1 := hM
  have hM₂ : M^2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hM₁) (show 0 ≤ 1+M by linarith)]
  have h₂ : (∑ i ∈ s, w i*x i^2) ≤ m := by
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (hw i hi)
    nlinarith only [mul_nonneg (hx i hi).1 (sub_nonneg.mpr (hx i hi).2)]
  rw [varianceMass_eq]
  change M * (∑ i ∈ s, w i*x i^2) - m^2 ≤ 1/4
  nlinarith only [mul_le_mul_of_nonneg_left h₂ hM₀, sq_nonneg (2*m-M), hM₂]

theorem rawDet_bound_of_variance {T : ℝ} (hT : 1 < T)
    (hM : (∑ n ∈ rows T, weight T n) ≤ 1)
    (hV : |varianceMass (rows T) (weight T) (freq T) - 1/12| ≤
      2*(2/Real.log T)/3) (g : ℝ) :
    |rawDet T g - Real.pi^2/3*g^2| ≤
      16*Real.pi^2/(3*Real.log T)*g^2 + (Real.pi^4/3)*g^4 := by
  have hw : ∀ n ∈ rows T, 0 ≤ weight T n := fun n _ ↦ row_weight_nonneg hT n
  have hx := fun n (hn : n ∈ rows T) ↦ row_frequency_bounds hT hn
  have span : ∀ i ∈ rows T, ∀ j ∈ rows T, |freq T i - freq T j| ≤ 1 := by
    intro i hi j hj
    exact abs_le.mpr ⟨by linarith [(hx i hi).1, (hx j hj).2],
      by linarith [(hx i hi).2, (hx j hj).1]⟩
  have hR := finite_loss_bounds hw span g
  rw [rawDet_eq_cosPair]
  have h := assemble_pair (finite_pair_split (rows T) (weight T) (freq T) g)
    hV (variance_cap hw hx hM) hR.1 hR.2
  convert h using 1 <;> field_simp [(Real.log_pos hT).ne'] <;> ring
```

## CDF to variance

The next scalar lemma is used pointwise under the triangle in (4). The parameters `fu`, `fv`, and `M` are the raw CDF at the two endpoints and the upper endpoint of the support.

```lean
theorem cdf_cell {u v fu fv M ε : ℝ} (he : 0 ≤ ε)
    (hfu : 0 ≤ fu) (hu : u-ε ≤ fu) (hu' : fu ≤ u) (hv : v ≤ 1)
    (hdv : v-ε ≤ fv) (hdv' : fv ≤ v) (hm : 1-ε ≤ M) (hm' : M ≤ 1) :
    -(ε*(u+1-v)) ≤ fu*(M-fv)-u*(1-v) ∧
      fu*(M-fv)-u*(1-v) ≤ ε*u := by
  have ht₀ : -ε ≤ M-fv-(1-v) := by linarith
  have ht₁ : M-fv-(1-v) ≤ ε := by linarith
  have h₀ := mul_le_mul_of_nonneg_left ht₀ hfu
  have h₁ := mul_le_mul_of_nonneg_left ht₁ hfu
  have h₂ := mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hv)
  have h₃ := mul_le_mul_of_nonneg_right hu' (sub_nonneg.mpr hv)
  have h₄ := mul_le_mul_of_nonneg_right hu' he
  constructor <;> nlinarith only [h₀, h₁, h₂, h₃, h₄]
```

1. Use the finite CDF `F v = ∑ n ∈ (rows T).filter (fun n ↦ freq T n ≤ v), weight T n`. Pull out the constant denominator with `Finset.sum_div` and apply `primeOnly_cdf_event`. For the existing existential two-sided input, apply `PrimeOrdinatePhaseGram.prime_frequency_cdf_rate` directly. The numerical one-sided input to the paper is $0\le\log x-\texttt{primeReciprocalLogSum}\,x\le2$ for $x\ge1$, applied at $T^v$. Its upper estimate for the prime sum is (3.24) of Rosser–Schoenfeld. Section 2 of the paper also gives a self-contained two-sided route with $B=3$ using central binomial coefficients.
2. For $x_i<x_j$, integrate the product $\mathbf1_{x_i\le u}\mathbf1_{v<x_j}$ on $0\le u\le v\le1$. The inner length in $u$ is $(v-x_i)_+$, and its integral from $x_i$ to $x_j$ is $(x_j-x_i)^2/2$. If $x_i\ge x_j$ the integral is zero. Use `Finset.sum_comm` to pair both orders in `varianceMass`, distribute the weights, and interchange the finite sums with the integrals. The result is (4), with $F(u)$ for the lower event and $M-F(v)$ for the upper event. These bounded step functions are interval integrable by expansion into indicators. Atoms on the boundaries give exactly the same interval lengths.
3. Integrate `cdf_cell` as $2\int_0^1\int_0^v(\cdot)\,du\,dv$. The values on $u(1-v), u,1-v$ are $1/12,1/3,1/3$. For the two-sided version use $|F(u)|\le u+\eta$ and $|M-F(v)-(1-v)|\le2\eta$ in the exact split. For the variance cap, $x_i^2\le x_i$ gives $m_2\le m_1$ by `Finset.sum_le_sum`. Apply `varianceMass_eq` and $(m_1-M/2)^2\ge0$.
4. Combine `rawDet_eq_cosPair`, `finite_pair_split`, `finite_loss_bounds`, the cap, and the integrated bound in `assemble_pair`. Insert $\epsilon=2/\log T$. For $g\ne0$ divide by $g^2>0$. For the moving-gap limit use the sum of the reciprocal-log limit and the squared-gap limit. The raw finite sums also handle $M=0$.

## The higher Gram and the arithmetic identity

```lean
def primeGram {k : ℕ} (T : ℝ) (u : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of (fun i j ↦ primeOnlyKernel T (u j-u i))

def vandermondeFactor {k : ℕ} (u : Fin k → ℝ) : ℝ :=
  ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (u j-u i)

theorem gram_newton {n k : ℕ} (Q : Matrix (Fin n) (Fin k) ℂ)
    (B : Matrix (Fin k) (Fin k) ℂ) :
    ((Q*B).conjTranspose * (Q*B)).det =
      star B.det * (Q.conjTranspose*Q).det * B.det := by
  rw [Matrix.conjTranspose_mul]
  calc
    _ = (B.conjTranspose * (Q.conjTranspose*Q) * B).det := by
      simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.det_mul, Matrix.det_conjTranspose]

def clusterCoefficient (k : ℕ) : ℝ :=
  (2*Real.pi)^(k*(k-1)) *
    ∏ r ∈ Finset.range k, (r.factorial : ℝ)^2 /
      (((2*r).factorial : ℝ) * ((2*r+1).factorial : ℝ))

theorem clusterCoefficient_two : clusterCoefficient 2 = Real.pi^2/3 := by
  norm_num [clusterCoefficient, Finset.prod_range_succ, Nat.factorial] <;> ring

theorem clusterCoefficient_three : clusterCoefficient 3 = Real.pi^6/135 := by
  norm_num [clusterCoefficient, Finset.prod_range_succ, Nat.factorial] <;> ring

theorem product_change (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) :
    |(∏ i ∈ s, f i) - (∏ i ∈ s, g i)| ≤ ∑ i ∈ s, |f i - g i| := by
  classical
  have cap (t : Finset ι) : |∏ i ∈ t, g i| ≤ 1 := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha, abs_mul]
      simpa using mul_le_mul (hg a) ih (abs_nonneg _) zero_le_one
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    let F := ∏ i ∈ s, f i
    let G := ∏ i ∈ s, g i
    change |f a*F - g a*G| ≤ _
    rw [show f a*F - g a*G = (f a-g a)*G + f a*(F-G) by ring]
    calc
      _ ≤ |(f a-g a)*G| + |f a*(F-G)| := abs_add_le _ _
      _ = |f a-g a|*|G| + |f a|*|F-G| := by rw [abs_mul, abs_mul]
      _ ≤ |f a-g a|*1 + 1*|F-G| := add_le_add
        (mul_le_mul_of_nonneg_left (cap s) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (hf a) (abs_nonneg _))
      _ ≤ _ := by simpa only [mul_one, one_mul] using add_le_add_left ih |f a-g a|

def rawIntegral (T q : ℝ) := ∫ u in (0 : ℝ)..q, rawDet T u

theorem rawIntegral_eq {T : ℝ} (hm : diagSq T ≠ 0) (q : ℝ) :
    rawIntegral T q = diagSq T * (q-primeOnlyHole T q) := by
  have hc : Continuous (fun u : ℝ ↦ ‖primeOnlyKernel T u‖^2) := by
    unfold primeOnlyKernel centeredLogPhase
    fun_prop
  calc
    rawIntegral T q = q * diagSq T - ∫ u in (0 : ℝ)..q, ‖primeOnlyKernel T u‖^2 := by
      unfold rawIntegral rawDet
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
        intervalIntegral.integral_const]
      simp [smul_eq_mul]
    _ = _ := by
      unfold primeOnlyHole
      change _ = diagSq T * (q - (∫ u in (0 : ℝ)..q, ‖primeOnlyKernel T u‖^2) / diagSq T)
      field_simp [hm] <;> ring

theorem signed_raw_surplus {T q : ℝ} (ht : 1 < T) (hq : 0 ≤ q)
    (hn : 0 < mass (block T)) (hm : diagSq T ≠ 0) :
    forwardMean T q - rawIntegral T q =
      centeredForwardIncrement T q + primeOnlyHole T q - clippedWidthLoss T q +
        (1-diagSq T)*(q-primeOnlyHole T q) := by
  rw [rawIntegral_eq hm, forwardMean_centered_identity ht hq hn]
  ring

theorem strike_upper {q α S P J err : ℝ} (hq : 0 < q) (hα : 1 < α)
    (hsec : (α*q-q)*P ≤ S) (hcmp : S ≤ J + err) :
    P ≤ (J+err)/((α-1)*q) := by
  apply (le_div_iff₀ (mul_pos (sub_pos.mpr hα) hq)).mpr
  calc
    P*((α-1)*q) = (α*q-q)*P := by ring
    _ ≤ _ := hsec.trans hcmp

end RiemannResearch.Analysis.PrimeGramCurvature
```

**Construction behind `gram_newton`.** A column of the centered matrix uses $e^{2\pi i u_j(x-1/2)}$. Multiplication of column $j$ by $e^{\pi i u_j}$ gives the uncentered exponential, and multiplication of each prime row by the physical anchor phase has modulus one. The two Gram determinants are equal. Use the uncentered columns with row multiplier $\sqrt{w_p}$ for the Newton change. Their moment matrix has entries $m_{r+s}$. An implementation can use `Fin (⌊T⌋₊+1)` for rows and assign zero to nonprime rows.

For a prefix of length $r+1$, take the simplex integral of $f^{(r)}$ at the barycentric node, using unnormalized volume. To prove it is the divided difference, fix the weights $w_1,\ldots,w_{r-1}$ of the interior nodes and set $t=1-\sum w_j$. Integrate in the last weight $v\in[0,t]$. The fundamental theorem of calculus gives
$$
 (u_r-u_0)\int_0^t f^{(r)}\!\left(\sum w_j u_j+(t-v)u_0+v u_r\right)dv
 = f^{(r-1)}\!\left(\sum w_j u_j+t u_r\right)
     - f^{(r-1)}\!\left(\sum w_j u_j+t u_0\right).
$$
Integration in the interior weights is the Newton recurrence on the two faces. Induct from $r=0$. For exponentials the derivative contributes $(2\pi i x)^r$, and the simplex volume is $1/r!$. Nested interval integrals suffice. In probability normalization an equivalent recursion for a test $f$ integrates first over $t\in[0,1]$ with density $r t^{r-1}$, then evaluates the rank $r-1$ average of $y\mapsto f((1-t)u_0+t y)$ on $u_1,\dots,u_r$. This recursion sends the constant one to one.

Build $B_{rj}=\prod_{m<r}(u_j-u_m)$ for $r\le j$ and zero otherwise. Newton interpolation gives $P=QB$, with $Q$ the prefix divided differences including their derivative constants. Its triangular determinant is exactly `vandermondeFactor`. The same product convention occurs in `Matrix.det_vandermonde`. Apply `gram_newton` and factor the diagonal $(2\pi i)^r/r!$ from $Q$. For repeated ordinates the undivided identity follows by equal columns, and the normalized extension is defined by the simplex Gram, including when only some nodes coincide.

Expand the reduced determinant by `Matrix.det_apply`. In a permutation term, keep independent simplex variables for each of the two factors in every entry. After taking the real part, the scalar bound is $|1-\cos\Phi|\le\Phi^2/2$, with $|\Phi|\le2\pi k h$ uniformly on the whole product domain. Bound the integral by its mass $M^k$ and sum the $k!$ terms to obtain the shape error in (8). For the frequency error, integrate the identity $1-x^j=\int_x^1 jt^{j-1}dt$ for $j\ge1$ against the positive weights, switch the finite sum and the integral, and use (3). The difference between two products of $k$ entries in $[0,1]$ is at most the sum of the absolute entry differences. Apply `product_change` in the same permutation formula. The two rational Cauchy determinants evaluated in the paper finish the constants, including the integral over the ordered simplex.

**Signed test at rank $k$.** Use one finite set of dyadic occurrence labels, project each label to its height, and take its `Finset.powersetCard k`. The elementary cardinal identity counts the $k$-subsets of labels in each translated window. Each fixed subset has allowable starts in the interval from its maximum height minus $s/L$ to its minimum height, with length $(s/L-\operatorname{span})_+$. Interchanging this finite sum with the integral gives $S_{k,T}$. For any span at most $q/L$, its payoff at $\alpha q$ is at least $(\alpha-1)q$. Summing gives `hsec` in `strike_upper`. Proving `hcmp` is the open signed arithmetic task. For $k=2$ the same identity comes from `SignedOccurrenceSlidingDetector.factorialScan_eq_energy_sub`. Using only strictly increasing *heights* drops the collision terms $\prod_j\binom{m_j}{a_j}$.

[Physical Gram](Analysis/PrimeOrdinatePhaseGram.lean) · [Dyadic strict detector](Analysis/DyadicPositivePairContour.lean) · [Actual signed window count](Analysis/SignedOccurrenceSlidingDetector.lean) · [Mathlib trigonometric estimates at the pinned revision](https://github.com/leanprover-community/mathlib4/blob/51e6992efd06126df61a496bebf8f49482a4e129/Mathlib/Analysis/SpecialFunctions/Trigonometric/Bounds.lean)
