import RiemannResearch.Analysis.FZShortTwists
import Mathlib.Tactic

/-!
# The converse Fejér bound and independence of the short bandwidth

Positive real part on the circle implies positivity of the associated
Toeplitz form. Applying this to B minus the signed trace gives the exact
constant B for the Fejér bound.
-/

noncomputable section
open Set Filter MeasureTheory Metric Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

open AddCircle
open scoped ComplexConjugate FourierTransform

theorem wave_haar_integrable {f : UnitAddCircle → ℂ} (hf : Continuous f) :
    Integrable f haarAddCircle :=
  integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)

theorem fourier_quadratic_nonneg {g : UnitAddCircle → ℂ}
    (hg : Continuous g) (hp : ∀ t, 0 ≤ (g t).re) (M : ℕ) :
    0 ≤ ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, (fourierCoeff g ((j:ℤ)-i)).re := by
  let D := Finset.range M
  let f := fun (i j : ℕ) (t : UnitAddCircle) => fourier (-((j:ℤ)-i)) t * g t
  have h1 (i j : ℕ) : Integrable (f i j) haarAddCircle :=
    wave_haar_integrable ((fourier (-((j:ℤ)-i))).continuous.mul hg)
  have h2 (i : ℕ) : Integrable (fun t => ∑ j ∈ D, f i j t) haarAddCircle :=
    integrable_finsetSum _ fun j _ => h1 i j
  have h3 : Integrable (fun t => ∑ i ∈ D, ∑ j ∈ D, f i j t) haarAddCircle :=
    integrable_finsetSum _ fun i _ => h2 i
  have he (t : UnitAddCircle) :
      (∑ i ∈ D, ∑ j ∈ D, f i j t) =
        (↑(‖∑ i ∈ D, fourier (i:ℤ) t‖^2) : ℂ) * g t := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
    simp only [Finset.sum_mul, f, neg_sub]
    simp only [sub_eq_add_neg, fourier_add, fourier_neg]
  have hpos : 0 ≤ (∫ t, ∑ i ∈ D, ∑ j ∈ D, f i j t ∂haarAddCircle).re := by
    refine le_trans ?_ (show _ = (∫ t, ∑ i ∈ D, ∑ j ∈ D, f i j t ∂haarAddCircle).re from
      integral_re h3).le
    refine integral_nonneg fun t => ?_
    rw [he]
    change 0 ≤ ((↑(‖∑ i ∈ D, fourier (i:ℤ) t‖^2) : ℂ) * g t).re
    rw [Complex.re_ofReal_mul]
    exact mul_nonneg (sq_nonneg _) (hp t)
  rw [integral_finsetSum D (fun i _ => h2 i), Complex.re_sum] at hpos
  refine hpos.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [integral_finsetSum D (fun j _ => h1 i j), Complex.re_sum]
  rfl

def phaseTrace (α S : ℝ) (X : ℕ) (v : ℝ) : UnitAddCircle → ℂ :=
  ∑ n ∈ lowModes (twistRate α) S, fun t => twistTerm α S X v n * fourier n t

theorem phaseTrace_continuous (α S : ℝ) (X : ℕ) (v : ℝ) :
    Continuous (phaseTrace α S X v) := by
  unfold phaseTrace
  simp only [show ∀ (ι : Type) (F : ι → UnitAddCircle → ℂ) (s : Finset ι),
      (∑ i ∈ s, F i) = fun t => ∑ i ∈ s, F i t from
        fun _ _ _ => funext fun _ => Finset.sum_apply ..]
  apply continuous_finsetSum
  intro n _
  exact continuous_const.mul (fourier n).continuous

theorem phaseTrace_shift (α S : ℝ) (X : ℕ) (v t : ℝ) :
    phaseTrace α S X v t = twistTrace α S X (v+t) := by
  rw [phaseTrace, Finset.sum_apply, twistTrace]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [twistTerm, fourier_coe_apply, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem phaseTrace_coeff (α S : ℝ) (X : ℕ) (v : ℝ) (n : ℤ)
    (hn : n ∈ lowModes (twistRate α) S) :
    fourierCoeff (phaseTrace α S X v) n = twistTerm α S X v n := by
  rw [phaseTrace, fourierCoeff.sum _ (fun i t => twistTerm α S X v i * fourier i t)
    (fun i _ =>
    wave_haar_integrable (continuous_const.mul (fourier i).continuous)), Finset.sum_apply,
    Finset.sum_eq_single_of_mem n hn]
  · rw [fourierCoeff.const_mul, fourierCoeff_fourier]
    simp
  · intro m hm hmn
    rw [fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_eq_of_ne (Ne.symm hmn), mul_zero]

theorem twistBlock_le_of_trace {α S B : ℝ} {X M : ℕ}
    (hm : (M : ℤ) ≤ ⌈10 * Real.log S / twistRate α⌉)
    (h : ∀ w : ℝ, (twistTrace α S X w).re ≤ B) (v : ℝ) :
    twistBlock α S X v M 0 ≤ (M:ℝ)*B := by
  let p := phaseTrace α S X v
  let g : UnitAddCircle → ℂ := fun t => (B:ℂ) + (-1 : ℂ)*p t
  have hp : Continuous p := phaseTrace_continuous _ _ _ _
  have hg : Continuous g := continuous_const.add (continuous_const.mul hp)
  have hpos (t : UnitAddCircle) : 0 ≤ (g t).re := by
    obtain ⟨t, rfl⟩ := Quotient.exists_rep t
    change 0 ≤ ((B:ℂ) + (-1:ℂ)*phaseTrace α S X v (t:UnitAddCircle)).re
    rw [phaseTrace_shift]
    simpa [sub_eq_add_neg] using sub_nonneg.mpr (h (v+t))
  have he (i j : ℕ) (hi : i ∈ Finset.range M) (hj : j ∈ Finset.range M) :
      (fourierCoeff g ((j:ℤ)-i)).re =
      (if i = j then B else 0) - (twistTerm α S X v (0 + j - i)).re := by
    have hm' : (j:ℤ)-i ∈ lowModes (twistRate α) S := by
      rw [lowModes, Finset.mem_Icc]
      have := Finset.mem_range.mp hi
      have := Finset.mem_range.mp hj
      omega
    have hh : g = (fun t : UnitAddCircle => (B:ℂ)*fourier 0 t) + fun t => (-1 : ℂ)*p t := by
      funext t
      simp [g]
    rw [hh, fourierCoeff.add (wave_haar_integrable (f := fun t => (B:ℂ) * fourier 0 t)
      (continuous_const.mul (fourier 0).continuous))
      (wave_haar_integrable (f := fun t => (-1:ℂ) * p t) (continuous_const.mul hp)), Pi.add_apply,
      fourierCoeff.const_mul, fourierCoeff.const_mul, fourierCoeff_fourier, zero_add]
    unfold p
    rw [phaseTrace_coeff _ _ _ _ _ hm']
    by_cases heq : i = j
    · subst j
      simp [sub_eq_add_neg]
    · rw [Pi.single_eq_of_ne (by omega : (j:ℤ)-i ≠ 0)]
      simp [heq, sub_eq_add_neg]
  have hz := fourier_quadratic_nonneg hg hpos M
  rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => he i j hi hj))] at hz
  simp only [Finset.sum_sub_distrib] at hz
  have hh : (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, if i = j then B else 0) = (M:ℝ)*B := by
    refine (Finset.sum_congr rfl (g := fun _ => B) fun i hi => by simp [hi]).trans ?_
    simp
  rw [hh] at hz
  exact sub_nonneg.mp hz


theorem short_of_signed {α δ l u : ℝ} (ha : 0 < α)
    (hd : δ ≤ 10 / twistRate α) (h : SignedTwists α l u) : ShortTwists α δ l u := by
  obtain ⟨B,hb,hB⟩ := h
  refine ⟨B,hb,?_⟩
  filter_upwards [hB, eventually_ge_atTop (1 : ℝ)] with S hS hs
  obtain ⟨X,hx,hl,hu,hX⟩ := hS
  refine ⟨X,hx,hl,hu,twistBlock_le_of_trace ?_ hX⟩
  have hk : 0 < twistRate α := by unfold twistRate; positivity
  have hlog := Real.log_nonneg hs
  let u' := 10 * Real.log S / twistRate α
  have hu' : 0 ≤ u' := by unfold u'; positivity
  have hn : 0 ≤ ⌈u'⌉ := by exact_mod_cast hu'.trans (Int.le_ceil u')
  change (⌈δ * Real.log S⌉₊ : ℤ) ≤ ⌈u'⌉
  have hh : δ * Real.log S ≤ u' :=
    (mul_le_mul_of_nonneg_right hd hlog).trans_eq (by unfold u'; ring)
  have hm : ⌈δ * Real.log S⌉₊ ≤ ⌈u'⌉.toNat := by
    apply Nat.ceil_le.mpr
    rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hn]
    exact hh.trans (Int.le_ceil _)
  omega

theorem signed_iff_short {α δ l u : ℝ} (ha : 0 < α) (hd : 0 < δ)
    (hd' : δ ≤ 10 / twistRate α) (hu : u ≤ 1 / 2) :
    SignedTwists α l u ↔ ShortTwists α δ l u :=
  ⟨short_of_signed ha hd', signed_of_short ha hd hu⟩

#print axioms signed_iff_short


end RiemannResearch.Analysis.FZInterval
