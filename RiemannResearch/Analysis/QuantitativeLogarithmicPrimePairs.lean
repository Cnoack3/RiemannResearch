import RiemannResearch.Analysis.LogarithmicPrimePairTriangle
import RiemannResearch.Analysis.RadialCosineMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Quantitative logarithmic prime-pair transfer

Source: user-provided quantitative logarithmic prime-pair package, §§2, 5–7.
The pinned source is 1a5a96f186f07b78bc77028684293029daf8b9bd.

The file contains elementary quantitative transfer lemmas. All arithmetic
discrepancy estimates remain explicit hypotheses. In particular, this file does
not establish the rational spectral interval-mass premise for the actual
von Mangoldt coefficients.

Sources for definitions and qualitative transfer:
* RiemannResearch/Analysis/RadialCosineMass.lean at the pinned commit;
* RiemannResearch/Analysis/LogarithmicPrimePairTriangle.lean at the pinned commit.

The analytic estimates on fractional Fejér kernels are separate inputs.
-/

noncomputable section
open Set MeasureTheory
open scoped Topology

namespace RiemannResearch.Analysis.QuantitativeLogarithmicPrimePairs

/-- Endpoint errors on an interval control an affine discrepancy at every
intermediate point, with loss equal to slope times mesh width. -/
theorem abs_affine_error_le_of_bracket
    {F : ℝ → ℝ} {c l t r e δ : ℝ}
    (hc : 0 ≤ c) (hlt : l ≤ t) (htr : t ≤ r) (hwidth : r - l ≤ δ)
    (hFl : F l ≤ F t) (hFr : F t ≤ F r)
    (hl : |F l - c * l| ≤ e) (hr : |F r - c * r| ≤ e) :
    |F t - c * t| ≤ e + c * δ := by
  have hcl := mul_le_mul_of_nonneg_left
    (show t - l ≤ δ by linarith) hc
  have hcr := mul_le_mul_of_nonneg_left
    (show r - t ≤ δ by linarith) hc
  obtain ⟨hll, hlu⟩ := abs_le.mp hl
  obtain ⟨hrl, hru⟩ := abs_le.mp hr
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- A finite rational mesh gives a numerical compact-interval bound.
The range includes the mesh point just beyond the right endpoint. -/
theorem uniform_primitive_bound_of_grid
    {F : ℝ → ℝ} {c e : ℝ} (hc : 0 ≤ c)
    (hm : MonotoneOn F (Ici 0)) (R N : ℕ) (hN : 0 < N)
    (hgrid : ∀ j ∈ Finset.range (R * N + 2),
      |F ((j : ℝ) / N) - c * ((j : ℝ) / N)| ≤ e) :
    ∀ t ∈ Icc (0 : ℝ) R, |F t - c * t| ≤ e + c / N := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  intro t ht
  let j := ⌊t * (N : ℝ)⌋₊
  have hlow : (j : ℝ) / N ≤ t :=
    (div_le_iff₀ hn).2 (Nat.floor_le (mul_nonneg ht.1 hn.le))
  have hhigh : t < ((j + 1 : ℕ) : ℝ) / N := by
    apply (lt_div_iff₀ hn).2
    simpa [j] using Nat.lt_floor_add_one (t * (N : ℝ))
  have hj : j ≤ R * N := by
    apply Nat.le_of_lt_succ
    apply (Nat.floor_lt (mul_nonneg ht.1 hn.le)).2
    push_cast
    linarith [mul_le_mul_of_nonneg_right ht.2 hn.le]
  have hwidth : ((j + 1 : ℕ) : ℝ) / N - (j : ℝ) / N ≤ 1 / (N : ℝ) := by
    apply le_of_eq
    push_cast
    ring
  have hFl := hm (show (0 : ℝ) ≤ (j : ℝ) / N by positivity) ht.1 hlow
  have hFr := hm ht.1 (show (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / N by positivity)
    hhigh.le
  have h := abs_affine_error_le_of_bracket hc hlow hhigh.le hwidth hFl hFr
    (hgrid j (Finset.mem_range.mpr (by omega)))
    (hgrid (j + 1) (Finset.mem_range.mpr (by omega)))
  convert h using 1; ring

/-- Changing the reference density from c to D has a separately priced
primitive error. This is the loss used by the commit's cosine-mode route. -/
theorem primitive_error_change_baseline
    {F : ℝ → ℝ} {c D R t e d₀ : ℝ} (ht : t ∈ Icc (0 : ℝ) R)
    (hF : |F t - 2 * c * t| ≤ e) (hD : |D - c| ≤ d₀) :
    |F t - 2 * D * t| ≤ e + 2 * R * d₀ := by
  have hd₀ : 0 ≤ d₀ := (abs_nonneg _).trans hD
  have hprod : |2 * (c - D) * t| ≤ 2 * R * d₀ := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_sub_comm c D, abs_of_nonneg ht.1]
    have hdt := mul_le_mul_of_nonneg_right hD ht.1
    have hdr := mul_le_mul_of_nonneg_left ht.2 hd₀
    nlinarith
  calc
    |F t - 2 * D * t| = |(F t - 2 * c * t) + 2 * (c - D) * t| := by congr 1; ring
    _ ≤ |F t - 2 * c * t| + |2 * (c - D) * t| := abs_add_le _ _
    _ ≤ e + 2 * R * d₀ := add_le_add hF hprod

/-- The existing integration-by-parts lemma gives a uniform frequency
bound with no further arithmetic assumptions. -/
theorem abs_cosine_integral_le_uniform_frequency
    (f : ℝ → ℝ) (hf : Continuous f) {R e K k : ℝ}
    (hR : 0 ≤ R) (hk : |k| ≤ K)
    (hP : ∀ t ∈ Icc (0 : ℝ) R, |∫ y in (0 : ℝ)..t, f y| ≤ e) :
    |∫ t in (0 : ℝ)..R, Real.cos (k * t) * f t| ≤ (1 + K * R) * e := by
  have he : 0 ≤ e := by simpa using hP 0 ⟨le_rfl, hR⟩
  exact (RadialCosineMass.abs_cosine_integral_le f hf hR k hP).trans
    (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hk hR)) he)

/-- Asymmetric numerical de-smoothing. The symbols L, M, and U denote the
triangular statistic at d-η, d, and d+η, respectively. -/
theorem secant_error_bounds
    {c d η L M U S eL eM eU : ℝ} (hη : 0 < η)
    (hleft : M - L ≤ η * S) (hright : η * S ≤ U - M)
    (hL : |L - c * (d - η) ^ 2 / 2| ≤ eL)
    (hM : |M - c * d ^ 2 / 2| ≤ eM)
    (hU : |U - c * (d + η) ^ 2 / 2| ≤ eU) :
    -(c * η / 2 + (eL + eM) / η) ≤ S - c * d ∧
      S - c * d ≤ c * η / 2 + (eM + eU) / η := by
  obtain ⟨hLl, hLu⟩ := abs_le.mp hL
  obtain ⟨hMl, hMu⟩ := abs_le.mp hM
  obtain ⟨hUl, hUu⟩ := abs_le.mp hU
  have hlo : c * d - c * η / 2 - (eL + eM) / η ≤ S := by
    calc
      c * d - c * η / 2 - (eL + eM) / η =
          (η * (c * d - c * η / 2) - (eL + eM)) / η := by
            field_simp [hη.ne']
      _ ≤ S := (div_le_iff₀ hη).mpr (by nlinarith only [hleft, hMl, hLu])
  have hhi : S ≤ c * d + c * η / 2 + (eM + eU) / η := by
    calc
      S ≤ (η * (c * d + c * η / 2) + (eM + eU)) / η :=
        (le_div_iff₀ hη).mpr (by nlinarith only [hright, hMl, hUu])
      _ = c * d + c * η / 2 + (eM + eU) / η := by
        field_simp [hη.ne']
  exact ⟨by linarith, by linarith⟩

/-- The usual square-root de-smoothing starts with this explicit error bound. -/
theorem abs_error_le_of_three_triangle_errors
    {c d η L M U S e : ℝ} (hη : 0 < η)
    (hleft : M - L ≤ η * S) (hright : η * S ≤ U - M)
    (hL : |L - c * (d - η) ^ 2 / 2| ≤ e)
    (hM : |M - c * d ^ 2 / 2| ≤ e)
    (hU : |U - c * (d + η) ^ 2 / 2| ≤ e) :
    |S - c * d| ≤ c * η / 2 + 2 * e / η := by
  have h := secant_error_bounds hη hleft hright hL hM hU
  rw [two_mul e]
  exact abs_le.mpr h

/-- If the two secant errors are estimated directly, there is no division of
their error by η. This is useful for the Fejer-secant refinement. -/
theorem abs_error_le_of_direct_secant_errors
    {c d η L M U S e : ℝ} (hη : 0 < η)
    (hleft : M - L ≤ η * S) (hright : η * S ≤ U - M)
    (hL : |M - L - η * (c * d - c * η / 2)| ≤ η * e)
    (hU : |U - M - η * (c * d + c * η / 2)| ≤ η * e) :
    |S - c * d| ≤ c * η / 2 + e := by
  have hLl := (abs_le.mp hL).1
  have hUu := (abs_le.mp hU).2
  have hlo : c * d - c * η / 2 - e ≤ S := by
    calc
      c * d - c * η / 2 - e = (η * (c * d - c * η / 2 - e)) / η := by
        field_simp [hη.ne']
      _ ≤ S := (div_le_iff₀ hη).mpr (by nlinarith only [hleft, hLl])
  have hhi : S ≤ c * d + c * η / 2 + e := by
    calc
      S ≤ (η * (c * d + c * η / 2 + e)) / η :=
        (le_div_iff₀ hη).mpr (by nlinarith only [hright, hUu])
      _ = c * d + c * η / 2 + e := by field_simp [hη.ne']
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- At the balancing relation c η² = 4e, the generic error is cη.
For c,e>0, the paper chooses η = 2 sqrt(e/c), provided η<d. -/
theorem abs_error_le_at_balanced_width
    {c d η L M U S e : ℝ} (hη : 0 < η)
    (hleft : M - L ≤ η * S) (hright : η * S ≤ U - M)
    (hL : |L - c * (d - η) ^ 2 / 2| ≤ e)
    (hM : |M - c * d ^ 2 / 2| ≤ e)
    (hU : |U - c * (d + η) ^ 2 / 2| ≤ e)
    (hbalance : c * η ^ 2 = 4 * e) :
    |S - c * d| ≤ c * η := by
  have h := abs_error_le_of_three_triangle_errors hη hleft hright hL hM hU
  have heq : 2 * e / η = c * η / 2 := by
    apply (div_eq_iff hη.ne').mpr
    nlinarith only [hbalance]
  rw [heq] at h
  convert h using 1; ring

/-- A single centered-energy secant retains the algebraic structure of the
diagonal, arithmetic mean, fractional peak, and endpoint terms.
Here E, K and J are secants; D and M are independent of the width. -/
theorem abs_error_le_of_structured_secant
    {Q E D K M J c d s r j : ℝ} (hd : 0 ≤ d)
    (hidentity : 2 * Q = E - D + K * M + 2 * J)
    (hE : |E - c| ≤ s) (hK : |K - 2 * d| ≤ r) (hJ : |J| ≤ j) :
    |Q - c * d| ≤ s / 2 + |D - c| / 2 + d * |M - c| + |M| * r / 2 + j := by
  have hid : Q - c * d =
      (E - c) / 2 + (-(D - c)) / 2 + d * (M - c) + (K - 2 * d) * M / 2 + J := by
    nlinarith only [hidentity]
  have he : |(E - c) / 2| ≤ s / 2 := by
    calc
      |(E - c) / 2| = |E - c| / 2 := by rw [abs_div]; norm_num
      _ ≤ s / 2 := div_le_div_of_nonneg_right hE (by norm_num)
  have hd' : |(-(D - c)) / 2| = |D - c| / 2 := by rw [abs_div, abs_neg]; norm_num
  have hm : |d * (M - c)| = d * |M - c| := by rw [abs_mul, abs_of_nonneg hd]
  have hk : |(K - 2 * d) * M / 2| ≤ |M| * r / 2 := by
    calc
      |(K - 2 * d) * M / 2| = |K - 2 * d| * |M| / 2 := by rw [abs_div, abs_mul]; norm_num
      _ ≤ r * |M| / 2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hK (abs_nonneg M)) (by norm_num)
      _ = |M| * r / 2 := by ring
  have h₁ := abs_add_le ((E - c) / 2) ((-(D - c)) / 2)
  have h₂ := abs_add_le ((E - c) / 2 + (-(D - c)) / 2) (d * (M - c))
  have h₃ := abs_add_le ((E - c) / 2 + (-(D - c)) / 2 + d * (M - c)) ((K - 2 * d) * M / 2)
  have h₄ := abs_add_le ((E - c) / 2 + (-(D - c)) / 2 + d * (M - c) + (K - 2 * d) * M / 2) J
  rw [hid]
  linarith

/-- Structured secant de-smoothing avoids dividing the PNT, fractional peak,
and endpoint errors by η. The lower and upper secants of the triangular
statistic are QL and QU; the sharp count S lies between them. -/
theorem abs_error_le_of_structured_secants
    {QL QU EL EU D KL KU M JL JU S c d η s ρ j : ℝ}
    (hd : 0 ≤ d) (hη : 0 ≤ η) (hleft : QL ≤ S) (hright : S ≤ QU)
    (hidentityL : 2 * QL = EL - D + KL * M + 2 * JL)
    (hidentityU : 2 * QU = EU - D + KU * M + 2 * JU)
    (hEL : |EL - c| ≤ s) (hEU : |EU - c| ≤ s)
    (hKL : |KL - (2 * d - η)| ≤ ρ) (hKU : |KU - (2 * d + η)| ≤ ρ)
    (hJL : |JL| ≤ j) (hJU : |JU| ≤ j) :
    |S - c * d| ≤ s / 2 + |D - c| / 2 + d * |M - c| + |M| * (η + ρ) / 2 + j := by
  have hKL' : |KL - 2 * d| ≤ η + ρ := by
    calc
      |KL - 2 * d| = |(KL - (2 * d - η)) - η| := by congr 1; ring
      _ ≤ |KL - (2 * d - η)| + |η| := abs_sub _ _
      _ ≤ ρ + η := add_le_add hKL (by rw [abs_of_nonneg hη])
      _ = η + ρ := by ring
  have hKU' : |KU - 2 * d| ≤ η + ρ := by
    calc
      |KU - 2 * d| = |(KU - (2 * d + η)) + η| := by congr 1; ring
      _ ≤ |KU - (2 * d + η)| + |η| := abs_add_le _ _
      _ ≤ ρ + η := add_le_add hKU (by rw [abs_of_nonneg hη])
      _ = η + ρ := by ring
  have hQL := abs_error_le_of_structured_secant hd hidentityL hEL hKL' hJL
  have hQU := abs_error_le_of_structured_secant hd hidentityU hEU hKU' hJU
  obtain ⟨hQLl, hQLu⟩ := abs_le.mp hQL
  obtain ⟨hQUl, hQUu⟩ := abs_le.mp hQU
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end RiemannResearch.Analysis.QuantitativeLogarithmicPrimePairs

namespace RiemannResearch.Analysis.LogarithmicPrimePairs
open QuantitativeLogarithmicPrimePairs

/-- Quantitative transfer for the actual von Mangoldt sharp count.
Only three nearby triangular estimates are required; their width may depend
on X, since this is a finite-X inequality. -/
theorem sharpPairAverage_error_le_of_triangle_errors
    {A B d η X e : ℝ} (hη : 0 < η) (hηd : η < d) (hX : 1 < X)
    (hL : |trianglePairAverage A B (d - η) X - (B - A) * (d - η) ^ 2 / 2| ≤ e)
    (hM : |trianglePairAverage A B d X - (B - A) * d ^ 2 / 2| ≤ e)
    (hU : |trianglePairAverage A B (d + η) X - (B - A) * (d + η) ^ 2 / 2| ≤ e) :
    |sharpPairAverage A B d X - (B - A) * d| ≤ (B - A) * η / 2 + 2 * e / η := by
  have hlo := (triangle_increment_bounds A B
    (show 0 < d - η by linarith) (show d - η < d by linarith) hX).2
  have hhi := (triangle_increment_bounds A B
    (show 0 < d by linarith) (show d < d + η by linarith) hX).1
  have hlo' : trianglePairAverage A B d X - trianglePairAverage A B (d - η) X ≤
      η * sharpPairAverage A B d X := by
    convert hlo using 1; ring
  have hhi' : η * sharpPairAverage A B d X ≤
      trianglePairAverage A B (d + η) X - trianglePairAverage A B d X := by
    convert hhi using 1; ring
  exact abs_error_le_of_three_triangle_errors hη hlo' hhi' hL hM hU

end RiemannResearch.Analysis.LogarithmicPrimePairs
