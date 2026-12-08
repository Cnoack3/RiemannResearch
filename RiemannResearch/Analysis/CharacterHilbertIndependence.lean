import RiemannResearch.Analysis.CharacterResidueMobius
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-!
# Independence of actual character residue rows in physical and Mellin L²

Normalized centered physical pairs are constant on each integer cell. A nonzero
integer sample remains nonzero on a logarithmic cell of positive Lebesgue
measure. Thus a zero vector in WeightedMellin.H has all integer samples zero,
and the arithmetic jump identities recover every finite coefficient.

For every positive character modulus and finite set of integer dilations at
least two, the actual physical rows and their unitary Mellin images are linearly
independent. Their finite Gram matrices are positive definite and invertible.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators FourierTransform ComplexOrder
namespace RiemannResearch.ImprimitiveEuler.CharacterMobius
open WeightedMellin

/-- Exact equality on the whole physical line, not merely at integer sites.
The linear centering terms cancel because the coefficients are `1/d` and `1`.
-/
theorem physicalPair_eq_floorRow {M : ℕ} (χ : DirichletCharacter ℂ M)
    {d : ℕ} (hd : 0 < d) (x : ℝ) :
    physicalPair χ 1 (d : ℝ) ((d : ℂ)⁻¹) 1 x =
      integerRow χ d ⌊x⌋₊ := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [integerRow, physicalPair, div_one, one_mul, centered,
    characterSum, Nat.floor_div_natCast]
  push_cast
  field_simp [hd']
  <;> ring

/- These two representation lemmas reproduce the actual representation
argument inside EulerWindowCompression.pairedFourier. Its `scaled_rep` helper
and the local `hg` assertion are private and therefore cannot be imported.
-/
private theorem scaled_profile_ae {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) (r : ℝ) (hr : 0 < r) (c : ℂ) :
    ((c • dilation r (centeredVector χ) : H) : ℝ → ℂ) =ᵐ[volume]
      profile (fun x => c * centered χ (x / r)) := by
  have hh := (centered_memLp χ).coeFn_toLp
  have hs := (measurePreserving_add_right volume (Real.log r)).quasiMeasurePreserving.ae_eq_comp hh
  filter_upwards [Lp.coeFn_smul c (dilation r (centeredVector χ)),
    dilation_apply_ae r (centeredVector χ), hs] with u hu hd he
  change centeredVector χ (u + Real.log r) = profile (centered χ) (u + Real.log r) at he
  rw [hu]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hd, he]
  have h := profile_dilation (centered χ) hr u
  change profile (fun x => centered χ (x / r)) u =
    (weight r : ℂ) * profile (centered χ) (u + Real.log r) at h
  rw [← h]
  simp only [profile, Complex.real_smul]
  ring

theorem pairedRow_profile_ae {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M)
    (r t : {x : ℝ // 0 < x}) (c d : ℂ) :
    (pairedRow χ r t c d : ℝ → ℂ) =ᵐ[volume]
      profile (physicalPair χ r t c d) := by
  filter_upwards [Lp.coeFn_sub (c • dilation r (centeredVector χ))
    (d • dilation t (centeredVector χ)),
    scaled_profile_ae χ r r.2 c, scaled_profile_ae χ t t.2 d]
    with u hs hr ht
  change (c • dilation r (centeredVector χ) -
    d • dilation t (centeredVector χ) : H) u = _
  rw [hs, Pi.sub_apply, hr, ht]
  simp only [physicalPair, profile, Complex.real_smul]
  ring

/-- Actual normalized integer-dilation Hilbert row. The zero index is only
a harmless totalization; all independence theorems select indices at least 2.
-/
def integerHilbertRow {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) (d : ℕ) : H :=
  if hd : 0 < d then
    pairedRow χ ⟨1, zero_lt_one⟩ ⟨(d : ℝ), Nat.cast_pos.mpr hd⟩ ((d : ℂ)⁻¹) 1
  else 0

theorem integerHilbertRow_profile_ae {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) (d : ℕ) :
    (integerHilbertRow χ d : ℝ → ℂ) =ᵐ[volume]
      profile (fun x => integerRow χ d ⌊x⌋₊) := by
  by_cases hd : 0 < d
  · rw [integerHilbertRow, dif_pos hd]
    have h := pairedRow_profile_ae χ ⟨1, zero_lt_one⟩
      ⟨(d : ℝ), Nat.cast_pos.mpr hd⟩ ((d : ℂ)⁻¹) 1
    have he : physicalPair χ 1 (d : ℝ) ((d : ℂ)⁻¹) 1 =
        (fun x => integerRow χ d ⌊x⌋₊) := funext (physicalPair_eq_floorRow χ hd)
    change (pairedRow χ ⟨1, zero_lt_one⟩
      ⟨(d : ℝ), Nat.cast_pos.mpr hd⟩ ((d : ℂ)⁻¹) 1 : ℝ → ℂ) =ᵐ[volume]
        profile (physicalPair χ 1 (d : ℝ) ((d : ℂ)⁻¹) 1) at h
    rw [he] at h
    exact h
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst d
    rw [integerHilbertRow, dif_neg (Nat.lt_irrefl 0)]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with u hu
    rw [hu]
    simp [integerRow, sumThrough, profile]

def finiteHilbert {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    (D : Finset ℕ) (a : ℕ → ℂ) : H :=
  ∑ d ∈ D, a d • integerHilbertRow χ d

theorem finiteHilbert_profile_ae {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) (D : Finset ℕ) (a : ℕ → ℂ) :
    (finiteHilbert χ D a : ℝ → ℂ) =ᵐ[volume]
      profile (fun x => finiteValue χ D a ⌊x⌋₊) := by
  have he (d : ℕ) :
      ((a d • integerHilbertRow χ d : H) : ℝ → ℂ) =ᵐ[volume]
        (fun u => a d * profile (fun x => integerRow χ d ⌊x⌋₊) u) :=
    (Lp.coeFn_smul _ _).trans
      ((integerHilbertRow_profile_ae χ d).mono fun u hu =>
        congrArg (fun z : ℂ => a d * z) hu)
  filter_upwards [Lp.coeFn_fun_finsetSum D (fun d => a d • integerHilbertRow χ d),
    ae_all_iff.mpr he] with u hu hrows
  change (∑ d ∈ D, a d • integerHilbertRow χ d : H) u = _
  rw [hu]
  calc
    _ = ∑ d ∈ D, a d * profile (fun x => integerRow χ d ⌊x⌋₊) u :=
      Finset.sum_congr rfl fun d _ => hrows d
    _ = profile (fun x => finiteValue χ D a ⌊x⌋₊) u := by
      simp only [profile, finiteValue, Complex.real_smul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      ring

/-- Sampling is valid for these step representatives because every positive
integer cell has a log-image of positive measure. This is not point evaluation
on an arbitrary L² equivalence class.
-/
theorem samples_zero_of_profile_floor_ae_zero (f : ℕ → ℂ)
    (hf0 : f 0 = 0)
    (hz : profile (fun x => f ⌊x⌋₊) =ᵐ[volume] (0 : ℝ → ℂ)) :
    ∀ n, f n = 0 := by
  intro n
  by_cases hn : n = 0
  · simpa [hn] using hf0
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hnpos
  have hn1R : 0 < (n : ℝ) + 1 := by positivity
  let a := -Real.log ((n : ℝ) + 1)
  let b := -Real.log (n : ℝ)
  have hab : a < b := by
    dsimp [a, b]
    exact neg_lt_neg (Real.log_lt_log hnR (by linarith))
  by_contra hfn
  have hsub : Ioo a b ⊆ {u | ¬ profile (fun x => f ⌊x⌋₊) u = 0} := by
    intro u hu
    have hlo : (n : ℝ) < Real.exp (-u) := by
      have h := Real.exp_lt_exp.mpr (show Real.log (n : ℝ) < -u by
        dsimp [b] at hu
        linarith [hu.2])
      simpa only [Real.exp_log hnR] using h
    have hhi : Real.exp (-u) < (n : ℝ) + 1 := by
      have h := Real.exp_lt_exp.mpr (show -u < Real.log ((n : ℝ) + 1) by
        dsimp [a] at hu
        linarith [hu.1])
      simpa only [Real.exp_log hn1R] using h
    have hfloor : ⌊Real.exp (-u)⌋₊ = n :=
      (Nat.floor_eq_iff (Real.exp_pos (-u)).le).mpr ⟨hlo.le, hhi⟩
    have hscalar : (Real.exp (u / 2) : ℂ) ≠ 0 := by
      exact_mod_cast Real.exp_ne_zero (u / 2)
    change profile (fun x => f ⌊x⌋₊) u ≠ 0
    simpa only [profile, Complex.real_smul, hfloor] using mul_ne_zero hscalar hfn
  have hae : ∀ᵐ u ∂volume, profile (fun x => f ⌊x⌋₊) u = 0 := by
    filter_upwards [hz] with u hu
    exact hu
  have hnull : volume (Ioo a b) = 0 := measure_mono_null hsub (ae_iff.mp hae)
  have hpositive : 0 < volume (Ioo a b) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  exact (ne_of_gt hpositive) hnull

theorem finiteHilbert_zero_samples {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) (D : Finset ℕ) (a : ℕ → ℂ)
    (hz : finiteHilbert χ D a = 0) :
    ∀ n, finiteValue χ D a n = 0 := by
  have hp := finiteHilbert_profile_ae χ D a
  rw [hz] at hp
  apply samples_zero_of_profile_floor_ae_zero
  · simp [finiteValue]
  · exact hp.symm.trans (Lp.coeFn_zero ℂ 2 volume)

/-- Actual L² coefficient uniqueness; the only arithmetic restrictions are
positive modulus and distinct integer dilation indices at least 2.
-/
theorem finiteHilbert_coefficients_zero {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) (D : Finset ℕ)
    (hD : ∀ d ∈ D, 1 < d) (a : ℕ → ℂ)
    (hz : finiteHilbert χ D a = 0) :
    ∀ d ∈ D, a d = 0 :=
  finiteValue_coefficients_zero χ D hD a (finiteHilbert_zero_samples χ D a hz)

theorem integerHilbertRows_linearIndependent {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) (D : Finset ℕ)
    (hD : ∀ d ∈ D, 1 < d) :
    LinearIndependent ℂ (fun d : D => integerHilbertRow χ d) := by
  change LinearIndepOn ℂ (integerHilbertRow χ) (D : Set ℕ)
  apply linearIndepOn_finset_iff.mpr
  intro a ha
  exact finiteHilbert_coefficients_zero χ D hD a ha

theorem integerHilbertGram_posDef {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) (D : Finset ℕ)
    (hD : ∀ d ∈ D, 1 < d) :
    (Matrix.gram ℂ (fun d : D => integerHilbertRow χ d)).PosDef :=
  Matrix.posDef_gram_of_linearIndependent (integerHilbertRows_linearIndependent χ D hD)

theorem integerHilbertGram_isUnit {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) (D : Finset ℕ)
    (hD : ∀ d ∈ D, 1 < d) :
    IsUnit (Matrix.gram ℂ (fun d : D => integerHilbertRow χ d)) := by
  classical
  exact (integerHilbertGram_posDef χ D hD).isUnit

/-- The actual critical-line L² classes, via the unitary Fourier transform
used by pairedFourier. Here ξ = -t/(2π), so dξ corresponds to dt/(2π).
-/
def integerMellinRow {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (d : ℕ) : H :=
  𝓕 (integerHilbertRow χ d)

theorem integerMellinRow_eq_toLp {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) {d : ℕ} (hd : 0 < d) :
    integerMellinRow χ d =
      (pairedAngular_memLp χ (r := 1) (t := (d : ℝ))
        zero_lt_one (Nat.cast_pos.mpr hd) ((d : ℂ)⁻¹) 1).toLp _ := by
  rw [integerMellinRow, integerHilbertRow, dif_pos hd]
  exact pairedFourier χ ⟨1, zero_lt_one⟩
    ⟨(d : ℝ), Nat.cast_pos.mpr hd⟩ ((d : ℂ)⁻¹) 1

/-- The matrix entries are the actual critical-line Mellin integrals.
No point-evaluation representation of a general L² vector is used. -/
theorem integerMellinGram_apply {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) (D : Finset ℕ)
    (hD : ∀ d ∈ D, 1 < d) (i j : D) :
    Matrix.gram ℂ (fun d : D => integerMellinRow χ d) i j =
      ∫ ξ : ℝ, star (pairedAngular χ 1 (i : ℝ) ((i : ℂ)⁻¹) 1 ξ) *
        pairedAngular χ 1 (j : ℝ) ((j : ℂ)⁻¹) 1 ξ := by
  have hi : 0 < (i : ℕ) := lt_trans Nat.zero_lt_one (hD i i.2)
  have hj : 0 < (j : ℕ) := lt_trans Nat.zero_lt_one (hD j j.2)
  rw [Matrix.gram_apply, integerMellinRow_eq_toLp χ hi,
    integerMellinRow_eq_toLp χ hj, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [
    (pairedAngular_memLp χ (r := 1) (t := (i : ℝ)) zero_lt_one
      (Nat.cast_pos.mpr hi) ((i : ℂ)⁻¹) 1).coeFn_toLp,
    (pairedAngular_memLp χ (r := 1) (t := (j : ℝ)) zero_lt_one
      (Nat.cast_pos.mpr hj) ((j : ℂ)⁻¹) 1).coeFn_toLp] with ξ hiξ hjξ
  rw [hiξ, hjξ]
  simp [RCLike.inner_apply, mul_comm, RCLike.star_def]

theorem integerMellinRows_linearIndependent {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) (D : Finset ℕ)
    (hD : ∀ d ∈ D, 1 < d) :
    LinearIndependent ℂ (fun d : D => integerMellinRow χ d) := by
  let F := (Lp.fourierTransformₗᵢ ℝ ℂ).toLinearEquiv
  exact (F.toLinearMap.linearIndependent_iff
    (LinearMap.ker_eq_bot.mpr F.injective)).mpr
    (integerHilbertRows_linearIndependent χ D hD)

theorem integerMellinGram_isUnit {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) (D : Finset ℕ)
    (hD : ∀ d ∈ D, 1 < d) :
    IsUnit (Matrix.gram ℂ (fun d : D => integerMellinRow χ d)) := by
  classical
  exact (Matrix.posDef_gram_of_linearIndependent
    (integerMellinRows_linearIndependent χ D hD)).isUnit

end RiemannResearch.ImprimitiveEuler.CharacterMobius
