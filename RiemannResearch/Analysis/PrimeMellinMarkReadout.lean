import RiemannResearch.Analysis.PrimeMellinMomentRecovery
import RiemannResearch.Analysis.ActualOrdinateAngularLaw
import RiemannResearch.Analysis.ActualZeroCauchyDensity
import RiemannResearch.Analysis.ActualZeroFixedStripConcentration
import RiemannResearch.Analysis.MarkedPalmHorizontalSupport
import RiemannResearch.RH.WeilExplicitFormula.ZetaReflect
import Mathlib.LinearAlgebra.Lagrange

/-!
# Exact atom weights from signed prime-power readings

The minimum of the squared polynomial norm with P(y)=1 extracts the atom
weight of a finite measure at y. The degree bound here is read from the
zeroth Mellin jump. The other entries come from the complete signed contour
at k log p, including its boundary terms. The proof uses finite Lagrange
interpolation. This exact readout requires no simplicity or spacing law.

We also sum the first jump excess by distinct heights and distinguish its
vanishing occurrence average from support coverage of every horizontal mark.
The sampling convention is that of Arias de Reyna and Rodgers, section 5.2
of https://arxiv.org/abs/2311.13441.
-/

noncomputable section
open MeasureTheory Filter Polynomial Zeta23
open scoped BigOperators Topology Polynomial ComplexConjugate
namespace RiemannResearch.Analysis.PrimeMellinMarkReadout
open PrimeMellinJumps PrimeMellinMomentRecovery ActualZeroOrdinate ActualZeroCoshMass
open StationaryMarkedPalmSequence

/-- Pair the square of P with the measured moments through order 2D. -/
def momentEnergy (J : ℕ → ℝ) (D : ℕ) (P : ℝ[X]) : ℝ :=
  ∑ k ∈ Finset.range (2 * D + 1), (P * P).coeff k * J k

/-- The feasible energies depend only on the moments and on the queried mark. -/
def energiesAt (J : ℕ → ℝ) (y : ℝ) : Set ℝ :=
  {a | ∃ P : ℝ[X], P.natDegree ≤ ⌊J 0⌋₊ ∧ P.eval y = 1 ∧ momentEnergy J ⌊J 0⌋₊ P = a}

private theorem order_from_count {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (t u : ℝ) :
    ⌊jumpMoment A t u 0⌋₊ = fiberOrder t := by
  rw [← fiberOrder_eq_jumpZero hA hb t u]
  simp

theorem momentEnergy_eq {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (t u : ℝ)
    {D : ℕ} (P : ℝ[X]) (hP : P.natDegree ≤ D) :
    momentEnergy (jumpMoment A t u) D P =
      ∑ ρ ∈ ordinateFiber t, (zeroMult ρ : ℝ) * (P.eval (mark u ρ)) ^ 2 := by
  have hd : (P * P).natDegree < 2 * D + 1 := by
    have h := Polynomial.natDegree_mul_le (p := P) (q := P)
    omega
  unfold momentEnergy
  simp_rw [jumpMoment_eq hA hb t u]
  rw [← polynomial_pairing (ordinateFiber t) (mark u) (fun ρ => (zeroMult ρ : ℝ)) (P * P) hd]
  simp [pow_two]

/-- The constrained minimum exists and equals the total multiplicity at the
queried mark. This also works when the mark does not occur. -/
theorem atomWeight_isLeast {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (t u y : ℝ) :
    IsLeast (energiesAt (jumpMoment A t u) y)
      (∑ ρ ∈ ordinateFiber t, if mark u ρ = y then (zeroMult ρ : ℝ) else 0) := by
  classical
  let nodes := insert y ((ordinateFiber t).image (mark u))
  let P := Lagrange.basis nodes id y
  have hy : y ∈ nodes := Finset.mem_insert_self _ _
  have hi : Set.InjOn (id : ℝ → ℝ) (nodes : Set ℝ) := Function.injective_id.injOn
  have hcard : nodes.card ≤ (ordinateFiber t).card + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
  have hdeg : P.natDegree ≤ fiberOrder t := by
    change (Lagrange.basis nodes id y).natDegree ≤ _
    rw [Lagrange.natDegree_basis hi hy]
    have := fiber_card_le_order t
    omega
  have hself : P.eval y = 1 := by
    simpa [P] using Lagrange.eval_basis_self (v := (id : ℝ → ℝ)) hi hy
  constructor
  · refine ⟨P, ?_, hself, ?_⟩
    · simpa [order_from_count hA hb] using hdeg
    rw [order_from_count hA hb, momentEnergy_eq hA hb _ _ P hdeg]
    apply Finset.sum_congr rfl
    intro ρ hρ
    by_cases he : mark u ρ = y
    · simp [he, hself]
    · have hm : mark u ρ ∈ nodes := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hρ)
      have hz : P.eval (mark u ρ) = 0 := by
        simpa [P] using Lagrange.eval_basis_of_ne (v := (id : ℝ → ℝ)) (Ne.symm he) hm
      simp [he, hz]
  · rintro a ⟨Q, hd, hQ, rfl⟩
    rw [order_from_count hA hb] at hd ⊢
    rw [momentEnergy_eq hA hb _ _ Q hd]
    apply Finset.sum_le_sum
    intro ρ hρ
    by_cases he : mark u ρ = y
    · simp [he, hQ]
    · rw [if_neg he]
      positivity

/-- At any actual positive-height zero, querying its marked coordinate reads
its individual analytic multiplicity, including a multiple zero. -/
theorem readout_at_zero {A u : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (hu : u ≠ 0)
    {t : ℝ} {ρ : ℂ} (hρ : ρ ∈ ordinateFiber t) :
    sInf (energiesAt (jumpMoment A t u) (mark u ρ)) = (zeroMult ρ : ℝ) := by
  classical
  rw [(atomWeight_isLeast hA hb t u (mark u ρ)).csInf_eq]
  rw [Finset.sum_eq_single_of_mem ρ hρ]
  · simp
  · intro σ hσ hne
    exact if_neg (fun he => hne (mark_injective_on_fiber hu t hσ hρ he))

/-- Query any proposed horizontal coordinate b at t. The minimum vanishes
exactly when no zero at t has that real part. -/
theorem readout_pos_iff_occurs {A u : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (hu : u ≠ 0)
    (t b : ℝ) :
    0 < sInf (energiesAt (jumpMoment A t u) (Real.exp (u * (b - 1 / 2)))) ↔
      ∃ ρ ∈ ordinateFiber t, ρ.re = b := by
  classical
  let y := Real.exp (u * (b - 1 / 2))
  have he (ρ : ℂ) : mark u ρ = y ↔ ρ.re = b := by
    change Real.exp (u * (ρ.re - 1 / 2)) = Real.exp (u * (b - 1 / 2)) ↔ _
    constructor
    · intro he
      have hh := mul_left_cancel₀ hu (Real.exp_injective he)
      linarith
    · rintro h
      rw [h]
  constructor
  · intro h
    by_contra! hn
    have hz : (∑ ρ ∈ ordinateFiber t, if mark u ρ = y then (zeroMult ρ : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun ρ hρ => if_neg (fun hm => hn ρ hρ ((he ρ).mp hm))
    rw [(atomWeight_isLeast hA hb t u y).csInf_eq, hz] at h
    exact (lt_irrefl 0) h
  · rintro ⟨ρ, hρ, hβ⟩
    change 0 < sInf (energiesAt (jumpMoment A t u) y)
    rw [← (he ρ).mpr hβ, readout_at_zero hA hb hu hρ]
    exact_mod_cast multiplicity_pos (Finset.mem_filter.mp hρ).1

/-- One valid lower endpoint and powers of 2 read the analytic multiplicity
of every nontrivial zero, using the positive conjugate height when needed.
This is a pointwise decoder in the original contour, with no limit in height. -/
theorem exists_dyadic_readout_all_zeros :
    ∃ A : ℝ, 0 < A ∧ A < 1 ∧ cutoff A = ∅ ∧ ∀ ρ : ℂ, IsNontrivialZero ρ →
      sInf (energiesAt (jumpMoment A |ρ.im| (Real.log 2)) (mark (Real.log 2) ρ)) =
        (zeroMult ρ : ℝ) := by
  classical
  obtain ⟨A, hA, hlt, hb⟩ := exists_empty_lower_landau_cutoff
  refine ⟨A, hA, hlt, hb, ?_⟩
  have hu : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hpos (ρ : ℂ) (hz : IsNontrivialZero ρ) (hp : 0 < ρ.im) :
      sInf (energiesAt (jumpMoment A ρ.im (Real.log 2)) (mark (Real.log 2) ρ)) =
        (zeroMult ρ : ℝ) :=
    readout_at_zero hA hb hu (Finset.mem_filter.mpr ⟨mem_cutoff.mpr ⟨hz,hp,le_rfl⟩,rfl⟩)
  intro ρ hz
  rcases lt_trichotomy 0 ρ.im with hp | he | hn
  · simpa only [abs_of_pos hp] using hpos ρ hz hp
  · have heq : ρ = (ρ.re : ℂ) := by apply Complex.ext <;> simp [he.symm]
    exact False.elim (RiemannResearch.RH.riemannZeta_ofReal_ne_zero ρ.re hz.2.1 hz.2.2.ne
      ((congrArg riemannZeta heq).symm.trans hz.1))
  · have hc : IsNontrivialZero (conj ρ) := by
      refine ⟨?_, hz.2.1, hz.2.2⟩
      rw [_root_.riemannZeta_conj, hz.1, map_zero]
    have hp : 0 < (conj ρ).im := by simpa only [Complex.conj_im] using neg_pos.mpr hn
    have hne : ρ ≠ 1 := by
      intro h
      simpa [h] using hz.2.2
    simpa only [abs_of_neg hn, Complex.conj_im, mark, Complex.conj_re, zeroMult,
      Zeta23.analyticOrderAt_zeta_conj hne] using hpos (conj ρ) hc hp

/-- Total first jump excess is summed once per occupied height. Each jump
already contains the analytic multiplicities of the zeros at that height. -/
def totalJumpExcess (A T u : ℝ) : ℝ :=
  ∑ t ∈ (cutoff T).image Complex.im, (jumpMoment A t u 1 - jumpMoment A t u 0)

theorem totalJumpExcess_eq {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (T u : ℝ) :
    totalJumpExcess A T u = coshMass T u := by
  classical
  have hf (t : ℝ) (ht : t ∈ (cutoff T).image Complex.im) :
      ordinateFiber t = (cutoff T).filter (fun ρ => ρ.im = t) := by
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp ht
    have hT := (mem_cutoff.mp hσ).2.2
    ext ρ
    simp only [ordinateFiber, Finset.mem_filter, mem_cutoff]
    constructor <;> rintro ⟨⟨hz,hp,hh⟩,he⟩
    · exact ⟨⟨hz,hp,hh.trans hT⟩,he⟩
    · exact ⟨⟨hz,hp,he.le⟩,he⟩
  unfold totalJumpExcess
  simp_rw [prime_jump_excess_eq hA hb]
  calc
    _ = ∑ t ∈ (cutoff T).image Complex.im,
        ∑ ρ ∈ (cutoff T).filter (fun z => z.im = t), singleCharge u ρ :=
      Finset.sum_congr rfl (fun t ht => by rw [hf t ht])
    _ = coshMass T u :=
      Finset.sum_fiberwise_of_maps_to (fun ρ hρ => Finset.mem_image_of_mem Complex.im hρ)
        (singleCharge u)

/-- A vanishing normalized defect is unconditional for the actual contour.
This limit allows a strictly positive jump at a fixed height. -/
theorem normalized_jumpExcess_tendsto_zero {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (u : ℝ) :
    Tendsto (fun T : ℝ => totalJumpExcess A T u / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
  simp_rw [totalJumpExcess_eq hA hb]
  have hE := relativeEnergy_tendsto_zero_of_fixedStrip
    (fixedStripConcentration_of_sublinearHorizontalEnergy sublinearHorizontalEnergy)
  have hlim := hE.const_mul (4 * (Real.cosh (|u| / 2) - 1))
  simp only [mul_zero] at hlim
  apply squeeze_zero' _ _ hlim
  · filter_upwards with T
    exact div_nonneg (coshMass_nonneg T u) (Nat.cast_nonneg _)
  · filter_upwards with T
    simpa only [relativeEnergy, mul_div_assoc] using
      div_le_div_of_nonneg_right (coshMass_le_horizontalEnergy_sharp T u)
        (Nat.cast_nonneg (α := ℝ) (Ncount 0 T))

/-- In a root law whose absolute horizontal mark vanishes almost surely,
coverage of every actual displacement is equivalent to exact equality of
the two Mellin jumps at every height. -/
theorem covers_marks_iff_jump_equal {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : ∀ᵐ ω ∂μ, f ω = 0)
    {A u : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (hu : u ≠ 0) :
    CoversActualHorizontalMarks μ f ↔ ∀ t : ℝ, jumpMoment A t u 1 = jumpMoment A t u 0 :=
  (coversActualHorizontalMarks_iff_RH_of_ae_zero μ f hf).trans
    (all_one_prime_jumps_iff_RH hA hb hu).symm

#print axioms exists_dyadic_readout_all_zeros
#print axioms readout_pos_iff_occurs
#print axioms normalized_jumpExcess_tendsto_zero
#print axioms covers_marks_iff_jump_equal
end RiemannResearch.Analysis.PrimeMellinMarkReadout
