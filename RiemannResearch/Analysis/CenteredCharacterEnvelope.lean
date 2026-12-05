import RiemannResearch.Analysis.ImprimitiveEulerDilation
import RiemannResearch.RH.WeilExplicitFormula.ThmE.LGrowth
import RiemannResearch.RH.WeilExplicitFormula.FromPNTPlus.ZetaBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Absolute Mellin envelope of the centered summatory character

Source: user-provided argument, 5 December 2026. For a nonprincipal character
we identify the previously checked Abel kernel of Zeta23, up to a single point.
For the principal character at conductor one we split at one and use the
checked Euler summation formula for zeta. Change of level gives every principal modulus.
-/

noncomputable section
open MeasureTheory Set Filter Zeta23.ThmE
open scoped Topology BigOperators
namespace RiemannResearch.ImprimitiveEuler

private theorem sumThrough_Icc (a : ℕ → ℂ) (n : ℕ) :
    sumThrough a n = ∑ k ∈ Finset.Icc 1 n, a k := by
  induction n with
  | zero => simp [sumThrough]
  | succ n ih =>
    rw [sumThrough, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1)]

private theorem mellin_nonprincipal {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    s * mellin (centered χ) (-s) = χ.LFunction s := by
  rw [Zeta23.ThmE.LFunction_eq_mul_integral hχ hs, ← mellin_abelKernel (χ := χ)]
  congr 1
  unfold mellin
  apply integral_congr_ae
  have hne : ∀ᵐ x : ℝ ∂volume.restrict (Ioi 0), x ≠ 1 := (volume.restrict (Ioi (0:ℝ))).ae_ne 1
  filter_upwards [hne] with x hx
  apply congrArg (fun z : ℂ => (x:ℂ)^(-s-1) • z)
  by_cases hx' : 1 < x
  · simp [centered, nonprincipal_mean_zero hχ, characterSum, sumThrough_Icc,
      abelKernel, Set.indicator_of_mem, hx', coeff]
  · have hxl : x < 1 := lt_of_le_of_ne (le_of_not_gt hx') hx
    simp [centered_below_one χ hxl, nonprincipal_mean_zero hχ, abelKernel, hx']

private theorem centered_one {x : ℝ} (hx : 0 ≤ x) :
    centered (1 : DirichletCharacter ℂ 1) x = (⌊x⌋ : ℂ) - x := by
  have h (n : ℕ) : coeff (1 : DirichletCharacter ℂ 1) n = 1 := by
    have e : (n : ZMod 1) = 1 := Subsingleton.elim _ _
    rw [coeff, e, map_one]
  have e : (⌊x⌋₊ : ℤ) = ⌊x⌋ := by
    rw [← Int.floor_toNat, Int.toNat_of_nonneg (Int.floor_nonneg.mpr hx)]
  simp only [centered, characterSum, principal_conductor_one_mean, one_mul, sumThrough_eq_range,
    h, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact congrArg (fun z : ℂ => z - x) (by exact_mod_cast e)

private theorem principal_one_transform {s : ℂ} (hs : 0 < s.re) (h1 : s.re < 1) :
    s * mellin (centered (1 : DirichletCharacter ℂ 1)) (-s) = riemannZeta s := by
  let χ : DirichletCharacter ℂ 1 := 1
  let K := fun x : ℝ => (x:ℂ)^(-s-1) • centered χ x
  have hs0 := Complex.ne_zero_of_re_pos hs
  have hs1 : s ≠ 1 := fun he => by simp [he] at h1
  have hK : IntegrableOn K (Ioi 0) := centered_mellin_convergent χ hs h1
  have hl : IntegrableOn K (Ioc 0 1) := hK.mono_set Ioc_subset_Ioi_self
  have hr : IntegrableOn K (Ioi 1) := hK.mono_set (Ioi_subset_Ioi zero_le_one)
  have hpow : ∀ x : ℝ, 0 < x → (x:ℂ)^(-s-1) * x = (x:ℂ)^(-s) := by
    intro x hx
    calc
      _ = (x:ℂ)^(-s-1) * (x:ℂ)^(1:ℂ) := by rw [Complex.cpow_one]
      _ = _ := by rw [← Complex.cpow_add _ _ (by exact_mod_cast hx.ne'), sub_add_cancel]
  have hlo : (∫ x in Ioc 0 1, K x) = -1 / (1-s) := by
    rw [integral_Ioc_eq_integral_Ioo]
    calc
      _ = ∫ x in Ioo (0:ℝ) 1, -((x:ℂ)^(-s)) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro x hx
        dsimp only [K]
        rw [centered_below_one χ hx.2, principal_conductor_one_mean, one_mul,
          smul_eq_mul, mul_neg, hpow x hx.1]
      _ = -(∫ x : ℝ in 0..1, (x:ℂ)^(-s)) := by
        rw [integral_neg, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      _ = _ := by
        rw [integral_cpow (Or.inl (by simpa using neg_lt_neg h1) : -1 < (-s).re ∨ _)]
        simp only [Complex.ofReal_one, Complex.ofReal_zero, Complex.one_cpow,
          show -s+1 = 1-s by ring, Complex.zero_cpow (sub_ne_zero.mpr hs1.symm), sub_zero, neg_div]
  have ha : (-s-1).re < -1 := by simp; linarith
  let P := fun x : ℝ => (x:ℂ)^(-s-1)
  have hP : IntegrableOn P (Ioi 1) := integrableOn_Ioi_cpow_of_lt ha zero_lt_one
  have hPi : (∫ x in Ioi 1, P x) = 1/s := by
    change (∫ x in Ioi (1:ℝ), (x:ℂ)^(-s-1)) = _
    rw [integral_Ioi_cpow_of_lt ha zero_lt_one]
    simp
  have htail :
      (∫ x in Ioi (1:ℝ), ((⌊x⌋ : ℂ) + 1/2 - x)/(x:ℂ)^(s+1)) =
        (∫ x in Ioi 1, K x) + (1/2:ℂ)*(1/s) := by
    calc
      _ = ∫ x in Ioi 1, K x + (1/2:ℂ)*P x := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        have hp : 0 < x := zero_lt_one.trans hx
        dsimp only [K, P]
        rw [centered_one hp.le, smul_eq_mul, show -s-1 = -(s+1) by ring, Complex.cpow_neg]
        ring
      _ = _ := by rw [integral_add hr (hP.const_mul _), integral_const_mul, hPi]
  have hdecomp : mellin (centered χ) (-s) = (∫ x in Ioc 0 1, K x) + ∫ x in Ioi 1, K x := by
    change (∫ x in Ioi 0, K x) = _
    have he : Ioc (0:ℝ) 1 ∪ Ioi 1 = Ioi 0 := by ext x; simp only [mem_union, mem_Ioc, mem_Ioi]; grind
    rw [← he]
    have hh : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) := Set.disjoint_left.mpr fun _ hx hy =>
      (not_lt_of_ge hx.2) hy
    exact setIntegral_union hh measurableSet_Ioi hl hr
  rw [hdecomp, hlo, ← Zeta0EqZeta (N := 1) one_pos hs hs1]
  simp only [riemannZeta0, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero,
    Complex.zero_cpow hs0, Nat.cast_one, Complex.one_cpow, div_one, div_zero, zero_add, htail]
  field_simp [hs0, sub_ne_zero.mpr hs1.symm]
  <;> ring

/-- An absolutely convergent integral, including the principal case on its proper strip. -/
theorem centered_hasMellin_LFunction {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    {s : ℂ} (hs : 0 < s.re) (hd : χ ≠ 1 ∨ s.re < 1) :
    HasMellin (centered χ) (-s) (χ.LFunction s / s) := by
  have hs0 := Complex.ne_zero_of_re_pos hs
  by_cases hn : χ ≠ 1
  · refine ⟨centered_mellin_nonprincipal hn hs, (eq_div_iff hs0).2 ?_⟩
    simpa only [mul_comm] using mellin_nonprincipal hn hs
  · have hc := not_ne_iff.mp hn
    subst χ
    have h1 := hd.resolve_left (by simp)
    let ψ : DirichletCharacter ℂ 1 := 1
    have hp : s ≠ 1 := fun he => by simp [he] at h1
    have ht := centered_mellin_changeLevel (one_dvd M) ψ hs (Or.inr h1)
    have he := euler_factor_formula (one_dvd M) ψ (s := s) (Or.inr hp)
    rw [show ψ = 1 by rfl, map_one] at ht he
    refine ⟨ht.1, (eq_div_iff hs0).2 ?_⟩
    rw [ht.2, he, DirichletCharacter.LFunction_modOne_eq,
      ← principal_one_transform hs h1]
    ring

end RiemannResearch.ImprimitiveEuler
