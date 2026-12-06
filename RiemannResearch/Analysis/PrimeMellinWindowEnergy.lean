import RiemannResearch.Analysis.ActualZeroCoshMass
import RiemannResearch.Analysis.MontgomeryFejerCertificate
import RiemannResearch.Analysis.MontgomeryFejerPower
import RiemannResearch.Analysis.OrdinateCollisionCertificate
import RiemannResearch.Analysis.PrimeMellinJumps
import RiemannResearch.Analysis.StationaryPalmSupportRH
import Mathlib.Tactic.Linarith

/-!
# A fixed-height detector from the signed Mellin jumps

The complete signed prefix at one fixed nonzero frequency gives a nonnegative
excess at each height. Keep that frequency fixed when forming the cosine series
in the gap of two heights. The Fourier triangle has radius R in the difference
variable. Its diagonal detects each individual height without a separation
hypothesis. The mark comparison on Palm support is an explicit arithmetic
hypothesis. The normalization is that of MontgomeryFejerPower. For Fourier
pair tests see Montgomery (1973), equation (3),
<https://public.websites.umich.edu/~hlm/paircor1.pdf>.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimeMellinWindowEnergy
open ActualZeroOrdinate ActualZeroCoshMass PrimeMellinJumps OrdinateCollisionCertificate
open MontgomeryFormFactor StationaryMarkedPalmSequence

/-- Difference of the first and zeroth demodulated jumps at one height. -/
def jumpExcess (A u t : ℝ) : ℝ := jumpMoment A t u 1 - jumpMoment A t u 0

theorem jumpExcess_nonneg {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (u t : ℝ) :
    0 ≤ jumpExcess A u t := by
  rw [jumpExcess, prime_jump_excess_eq hA hb]
  exact Finset.sum_nonneg fun z _ => singleCharge_nonneg u z

/-- One actual zero gives a quantitative lower bound independently of its
horizontal companions and independently of the number of other heights. -/
theorem quadratic_charge_le_jump {A u t : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    {ρ : ℂ} (hρ : ρ ∈ ordinateFiber t) :
    (zeroMult ρ : ℝ) * ((u * (ρ.re - 1/2))^2 / 2) ≤ jumpExcess A u t := by
  rw [jumpExcess, prime_jump_excess_eq hA hb]
  calc
    _ ≤ singleCharge u ρ := mul_le_mul_of_nonneg_left
      (Real.sq_div_two_le_cosh_sub_one _) (Nat.cast_nonneg _)
    _ ≤ _ := Finset.single_le_sum (f := singleCharge u)
      (fun z _ => singleCharge_nonneg u z) hρ

open scoped Classical in
/-- Positive occupied heights in the closed physical interval from a to b. -/
def windowHeights (a b : ℝ) : Finset ℝ :=
  ((cutoff b).filter fun z => a ≤ z.im).image Complex.im

/-- The normalized triangular integral of the finite cosine power series. -/
def windowEnergy (s : Finset ℝ) (d : ℝ → ℝ) (R : ℝ) : ℝ :=
  fejerTriangleStep R (fun v => ∑ p : ↥s × ↥s,
    (d p.1 * d p.2) * Real.cos (((p.1 : ℝ) - (p.2 : ℝ)) * v)) 0

theorem windowEnergy_eq (s : Finset ℝ) (d : ℝ → ℝ) {R : ℝ} (hR : 0 < R) :
    windowEnergy s d R = ∑ p : ↥s × ↥s,
      (d p.1 * d p.2) * sincSquared R ((p.1 : ℝ) - (p.2 : ℝ)) := by
  have h := congrFun (iteratedFejerTriangle_cosSeries hR
    (fun p : ↥s × ↥s => d p.1 * d p.2) (fun p => (p.1 : ℝ) - (p.2 : ℝ)) 1) 0
  simpa only [windowEnergy, iteratedFejerTriangle, pow_one, mul_zero, Real.cos_zero,
    mul_one] using h

theorem diagonal_le_windowEnergy (s : Finset ℝ) (d : ℝ → ℝ)
    (hd : ∀ t ∈ s, 0 ≤ d t) {R : ℝ} (hR : 0 < R) :
    (∑ t : ↥s, (d t)^2) ≤ windowEnergy s d R := by
  classical
  rw [windowEnergy_eq s d hR, Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro i _
  calc
    (d i)^2 = (d i * d i) * sincSquared R ((i : ℝ) - (i : ℝ)) := by
      simp [sincSquared, pow_two]
    _ ≤ ∑ j : ↥s, (d i * d j) * sincSquared R ((i : ℝ) - (j : ℝ)) :=
      Finset.single_le_sum (f := fun j : ↥s =>
        (d i * d j) * sincSquared R ((i : ℝ) - (j : ℝ)))
        (fun j _ => mul_nonneg (mul_nonneg (hd _ i.property) (hd _ j.property))
          (sincSquared_nonneg _ _)) (Finset.mem_univ i)

theorem height_sq_le_windowEnergy {s : Finset ℝ} {t : ℝ} (ht : t ∈ s)
    (d : ℝ → ℝ) (hd : ∀ v ∈ s, 0 ≤ d v) {R : ℝ} (hR : 0 < R) :
    (d t)^2 ≤ windowEnergy s d R := by
  calc
    _ ≤ ∑ v : ↥s, (d v)^2 :=
      Finset.single_le_sum (f := fun v : ↥s => (d v)^2)
        (fun v _ => sq_nonneg (d v)) (Finset.mem_univ (⟨t, ht⟩ : ↥s))
    _ ≤ _ := diagonal_le_windowEnergy s d hd hR

theorem windowEnergy_zero_iff {A u R : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hu : u ≠ 0) (hR : 0 < R) (s : Finset ℝ) :
    windowEnergy s (jumpExcess A u) R = 0 ↔
      ∀ t ∈ s, ∀ ρ ∈ ordinateFiber t, ρ.re = 1/2 := by
  constructor
  · intro he t ht
    have hle := height_sq_le_windowEnergy ht (jumpExcess A u)
      (fun v _ => jumpExcess_nonneg hA hb u v) hR
    rw [he] at hle
    have hz : jumpExcess A u t = 0 := by nlinarith
    exact (single_prime_jump_zero_iff hA hb t hu).mp (sub_eq_zero.mp hz)
  · intro hall
    have hz (t : ↥s) : jumpExcess A u t = 0 :=
      sub_eq_zero.mpr ((single_prime_jump_zero_iff hA hb t hu).mpr (hall t t.property))
    rw [windowEnergy_eq s _ hR]
    apply Finset.sum_eq_zero
    intro p _
    rw [hz p.1, zero_mul, zero_mul]

theorem interval_energy_zero_iff {A u R : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hu : u ≠ 0) (hR : 0 < R) (a b : ℝ) :
    windowEnergy (windowHeights a b) (jumpExcess A u) R = 0 ↔
      ∀ ρ ∈ cutoff b, a ≤ ρ.im → ρ.re = 1/2 := by
  classical
  rw [windowEnergy_zero_iff hA hb hu hR]
  constructor
  · intro hall ρ hρ ha
    have hz := mem_cutoff.mp hρ
    exact hall ρ.im (Finset.mem_image.mpr ⟨ρ, Finset.mem_filter.mpr ⟨hρ, ha⟩, rfl⟩)
      ρ (Finset.mem_filter.mpr ⟨mem_cutoff.mpr ⟨hz.1, hz.2.1, le_rfl⟩, rfl⟩)
  · intro hall t ht ρ hρ
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hzb, haz⟩ := Finset.mem_filter.mp hz
    obtain ⟨hm, him⟩ := Finset.mem_filter.mp hρ
    exact hall ρ (cutoff_subset_of_le (mem_cutoff.mp hzb).2.2 hm) (him.symm ▸ haz)

/-- The test bandwidth can change along the exhaustion. A cofinal sequence of
small absolute energies captures every fixed height in a common family. -/
theorem cofinal_window_energy_iff_RH {A u : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hu : u ≠ 0) (R : ℕ → ℝ) (hR : ∀ n, 0 < R n) :
    (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N,
      windowEnergy (windowHeights 0 (n : ℝ)) (jumpExcess A u) (R n) < ε) ↔
      RiemannHypothesis := by
  classical
  have hrh := cofinal_fejer_critical_line_iff.symm.trans cofinal_fejer_critical_line_iff_RH
  constructor
  · intro h
    apply hrh.mp
    intro T ρ hρ
    obtain ⟨hz, hp, _⟩ := mem_cutoff.mp hρ
    have hfib : ρ ∈ ordinateFiber ρ.im :=
      Finset.mem_filter.mpr ⟨mem_cutoff.mpr ⟨hz, hp, le_rfl⟩, rfl⟩
    by_contra hfalse
    have hpos : 0 < jumpExcess A u ρ.im := by
      apply lt_of_le_of_ne (jumpExcess_nonneg hA hb u ρ.im)
      intro he
      exact hfalse (((single_prime_jump_zero_iff hA hb ρ.im hu).mp
        (sub_eq_zero.mp he.symm)) ρ hfib)
    obtain ⟨N, hnT⟩ := exists_nat_ge T
    obtain ⟨n, hN, hsmall⟩ := h _ (sq_pos_of_pos hpos) N
    have hρn : ρ ∈ cutoff (n : ℝ) :=
      cutoff_subset_of_le (hnT.trans (by exact_mod_cast hN)) hρ
    have hw : ρ.im ∈ windowHeights 0 (n : ℝ) :=
      Finset.mem_image.mpr ⟨ρ, Finset.mem_filter.mpr ⟨hρn, hp.le⟩, rfl⟩
    exact (not_lt_of_ge (height_sq_le_windowEnergy hw (jumpExcess A u)
      (fun v _ => jumpExcess_nonneg hA hb u v) (hR n))) hsmall
  · intro h ε hε N
    refine ⟨N, le_rfl, ?_⟩
    rw [(interval_energy_zero_iff hA hb hu (hR N) 0 (N : ℝ)).mpr
      (fun ρ hρ _ => hrh.mpr h (N : ℝ) ρ hρ)]
    exact hε

/-- The readout can be approximated from above at different support points and
integer indices for different tolerances. The zero-mean and readout hypotheses
refer to the same marked law. -/
theorem energy_zero_of_supported_jump_bounds {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (f : ℤ → Ω → ℝ)
    (hf : ∀ j, Integrable (f j) μ) (hn : ∀ j, 0 ≤ᵐ[μ] f j)
    (hs : IndexStationaryMarkMeans μ f) (hm : (∫ ω, f 0 ω ∂μ) = 0)
    (hc : ∀ j, IsClosed {ω | f j ω = 0}) {A u R : ℝ}
    (hA : 0 < A) (hb : cutoff A = ∅) (hR : 0 < R) (s : Finset ℝ)
    (hread : ∀ t ∈ s, ∀ ε : ℝ, 0 < ε →
      ∃ x ∈ μ.support, ∃ j : ℤ, jumpExcess A u t ≤ f j x + ε) :
    windowEnergy s (jumpExcess A u) R = 0 := by
  have hz (t : ↥s) : jumpExcess A u t = 0 := by
    have hnon := jumpExcess_nonneg hA hb u t
    by_contra hne
    have hpos : 0 < jumpExcess A u t := lt_of_le_of_ne hnon (Ne.symm hne)
    obtain ⟨x, hx, j, hj⟩ := hread t t.property _ (half_pos hpos)
    rw [marks_zero_on_support μ f hf hn hs hm hc hx j] at hj
    linarith
  rw [windowEnergy_eq s _ hR]
  apply Finset.sum_eq_zero
  intro p _
  rw [hz p.1, zero_mul, zero_mul]

/-- Integer upper endpoints suffice for the support criterion for all heights. -/
theorem rh_of_supported_window_jump_bounds {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (f : ℤ → Ω → ℝ)
    (hf : ∀ j, Integrable (f j) μ) (hn : ∀ j, 0 ≤ᵐ[μ] f j)
    (hs : IndexStationaryMarkMeans μ f) (hm : (∫ ω, f 0 ω ∂μ) = 0)
    (hc : ∀ j, IsClosed {ω | f j ω = 0}) {A u : ℝ}
    (hA : 0 < A) (hb : cutoff A = ∅) (hu : u ≠ 0)
    (hread : ∀ n : ℕ, ∀ t ∈ windowHeights 0 (n : ℝ), ∀ ε : ℝ, 0 < ε →
      ∃ x ∈ μ.support, ∃ j : ℤ, jumpExcess A u t ≤ f j x + ε) :
    RiemannHypothesis := by
  apply (cofinal_fejer_critical_line_iff.symm.trans cofinal_fejer_critical_line_iff_RH).mp
  intro T ρ hρ
  obtain ⟨n, hnT⟩ := exists_nat_ge T
  have he := energy_zero_of_supported_jump_bounds μ f hf hn hs hm hc hA hb
    (R := 1) zero_lt_one (windowHeights 0 (n : ℝ)) (hread n)
  exact (interval_energy_zero_iff hA hb hu zero_lt_one 0 (n : ℝ)).mp he ρ
    (cutoff_subset_of_le hnT hρ) (mem_cutoff.mp hρ).2.1.le

#print axioms interval_energy_zero_iff
#print axioms cofinal_window_energy_iff_RH
#print axioms rh_of_supported_window_jump_bounds
end RiemannResearch.Analysis.PrimeMellinWindowEnergy
