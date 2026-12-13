import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.HurwitzEulerMaclaurin
import RiemannResearch.RH.WeilExplicitFormula.Analytic.RectangleLogDeriv
import RiemannResearch.RH.WeilExplicitFormula.ZetaReflect
import RiemannResearch.RH.WeilExplicitFormula.RvM.CompletedZeta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric zeta rectangles with an adjustable left edge

Apply the weighted argument principle with the simple zeta pole retained.
The full zero set is the disjoint union of the selected positive ordinates
and their conjugates. Their analytic orders agree. The weight is arbitrary,
subject only to being entire and respecting conjugation.

The left abscissa may vary from −1/2 to 0. The geometry follows
ActualZeroLandauContour.lean, with a pole at 1 and both signs of the
imaginary part included here.
-/

noncomputable section
open Complex Set Filter Zeta23
open scoped BigOperators Topology ComplexConjugate

namespace RiemannResearch.Analysis.PrimeRuns
open ActualZeroOrdinate

/-- Euler--Maclaurin gives a bound uniform as the height decreases to
zero. Only zeta itself needs continuity at the limiting point. -/
private theorem shift_bound {s : ℂ} (hr : 0 < s.re) (hi : s.im ≠ 0) :
    ‖s + 1 - 2 * (s-1) * riemannZeta s‖ ≤ ‖s * (s+1) * (s-1)‖ * (1/4) := by
  have hs : s - 1 ≠ 0 := sub_ne_zero.mpr (fun he => by simp [he] at hi)
  let R := HurwitzEulerMaclaurin.remainderIntegral 1 s
  have hEM := HurwitzEulerMaclaurin.hurwitzZeta_eq_eulerMaclaurinValue
    (q := 1) (by norm_num) le_rfl (show -1 < s.re by linarith) hi
  rw [show ((1:ℝ) : UnitAddCircle) = 0 from AddCircle.coe_period 1,
    HurwitzZeta.hurwitzZeta_zero] at hEM
  have he : riemannZeta s = (1/2 + 1/(s-1)) - (s*(s+1)/2)*R := by
    simpa [HurwitzEulerMaclaurin.eulerMaclaurinValue, R] using hEM
  have hid : s + 1 - 2 * (s-1) * riemannZeta s = s * (s+1) * (s-1) * R := by
    rw [he]
    field_simp [hs]
    ring
  rw [hid, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h := HurwitzEulerMaclaurin.norm_remainderIntegral_le (q := 1) (s := s)
    (by norm_num) (by linarith)
  simp only [Real.one_rpow] at h
  apply h.trans
  apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
  linarith

/-- No zero on the real segment crossed by the symmetric rectangle. -/
theorem nonreal_of_zero {s : ℂ} (hr : 0 ≤ s.re) (hz : riemannZeta s = 0) :
    s.im ≠ 0 := by
  intro hi
  have hu : s.re < 1 := lt_of_not_ge (fun h => riemannZeta_ne_zero_of_one_le_re h hz)
  have hp : 0 < s.re := by
    refine lt_of_le_of_ne hr ?_
    intro he
    have hzero : s = 0 := Complex.ext he.symm hi
    norm_num [hzero, riemannZeta_zero] at hz
  have h1 : s ≠ 1 := by rintro rfl; simp at hu
  let F := fun z : ℂ => ‖z + 1 - 2 * (z-1) * riemannZeta z‖ - ‖z * (z+1) * (z-1)‖ * (1/4)
  have hc : ContinuousAt F s := by
    have hc₁ : ContinuousAt riemannZeta s := (differentiableAt_riemannZeta h1).continuousAt
    unfold F
    fun_prop
  let f := fun t : ℝ => s + (t:ℂ)*I
  have ht : Tendsto f (𝓝[>] 0) (𝓝 s) := by
    have hf : Continuous f := by unfold f; fun_prop
    simpa [f] using (hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hb : F s ≤ 0 := by
    apply le_of_tendsto (hc.tendsto.comp ht)
    filter_upwards [self_mem_nhdsWithin] with t ht'
    change 0 < t at ht'
    exact sub_nonpos.mpr (shift_bound (s := f t) (by simpa [f] using hp)
      (by simpa [f,hi] using ht'.ne'))
  have he : (s.re:ℂ) = s := by simpa [hi] using Complex.re_add_im s
  have hs : ‖s‖ ≤ 1 := by
    rw [← he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
    exact hu.le
  have hd : ‖s-1‖ ≤ 1 := by
    rw [← he, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hu)]
    linarith
  have hpos : 0 < ‖s+1‖ := by
    apply norm_pos_iff.mpr
    intro heq
    have hh := congrArg Complex.re heq
    simp at hh
    linarith
  have hsmall : ‖s * (s+1) * (s-1)‖ ≤ ‖s+1‖ := by
    rw [norm_mul, norm_mul]
    exact (mul_le_of_le_one_right (by positivity) hd).trans
      (mul_le_of_le_one_left (norm_nonneg _) hs)
  unfold F at hb
  rw [hz, mul_zero, sub_zero] at hb
  linarith only [hb,hpos,hsmall]

/-- Regularity on the left edge and both horizontal edges of the rectangle. -/
theorem runRegular {T : ℝ} (hT : 0 < T) (hreg : ∀ z, IsNontrivialZero z → z.im ≠ T)
    {s : ℂ} (hx : 0 ≤ s.re) (h : s.re = 0 ∨ |s.im| = T) :
    s ≠ 1 ∧ riemannZeta s ≠ 0 := by
  have h1 : s ≠ 1 := by
    intro he
    rw [he,Complex.one_re,Complex.one_im,abs_zero] at h
    exact h.elim one_ne_zero hT.ne
  refine ⟨h1, ?_⟩
  intro hz
  have elim (z : ℂ) (hzero : riemannZeta z = 0) (hi : 0 < z.im)
      (he : z.re = 0 ∨ |z.im| = T) : False := by
    have hstrip := positive_zero_in_strip hzero hi
    rcases he with he | he
    · exact hstrip.2.1.ne' he
    · rw [abs_of_pos hi] at he
      exact hreg z hstrip he
  rcases lt_or_gt_of_ne (nonreal_of_zero hx hz) with hi | hi
  · apply elim (conj s)
    · rw [Zeta23.riemannZeta_conj h1,hz,map_zero]
    · rw [Complex.conj_im]
      exact neg_pos.mpr hi
    · rwa [Complex.conj_re,Complex.conj_im,abs_neg]
  · exact elim s hz hi h

/-- No trivial zero is crossed by the shifted Gaussian rectangle. -/
theorem strip_zero_of_ge_neg_half {s : ℂ} (hr : -(1 / 2 : ℝ) ≤ s.re)
    (hz : riemannZeta s = 0) : IsNontrivialZero s := by
  have hs : s ≠ 0 := by
    intro he
    norm_num [he, riemannZeta_zero] at hz
  have hg : Gammaℝ s ≠ 0 := by
    intro he
    obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp he
    cases n with
    | zero => exact hs (by simpa using hn)
    | succ n =>
      rw [hn] at hr
      push_cast at hr
      simp at hr
      linarith [Nat.cast_nonneg (α := ℝ) n]
  apply Zeta23.RvM.completedRiemannZeta_eq_zero_iff.mp
  rw [Zeta23.RvM.completedRiemannZeta_eq_Gammaℝ_mul hs hg, hz, mul_zero]

private def signedCutoff (T : ℝ) : Finset ℂ :=
  cutoff T ∪ (cutoff T).image (starRingEnd ℂ)

private theorem signedCutoff_mem {T : ℝ}
    (hreg : ∀ z, IsNontrivialZero z → z.im ≠ T) {s : ℂ} (hs : s ∈ signedCutoff T) :
    riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1 ∧ -T < s.im ∧ s.im < T := by
  have hp (z : ℂ) (hz : z ∈ cutoff T) : IsNontrivialZero z ∧ 0 < z.im ∧ z.im < T := by
    obtain ⟨hz₀,hz₁,hz₂⟩ := mem_cutoff.mp hz
    exact ⟨hz₀,hz₁,lt_of_le_of_ne hz₂ (hreg z hz₀)⟩
  rcases Finset.mem_union.mp hs with hs | hs
  · obtain ⟨⟨hz,h₀,h₁⟩,ht,hu⟩ := hp s hs
    exact ⟨hz,h₀,h₁,by linarith only [ht,hu],hu⟩
  · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨⟨hzero,h₀,h₁⟩,ht,hu⟩ := hp z hz
    have hne : z ≠ 1 := by rintro rfl; simp at ht
    rw [Zeta23.riemannZeta_conj hne,hzero,map_zero,Complex.conj_re,Complex.conj_im]
    exact ⟨rfl,h₀,h₁,by linarith only [hu],by linarith only [ht,hu]⟩

private theorem mem_signedCutoff {T : ℝ}
    {s : ℂ} (hs : riemannZeta s = 0) (hi : s.im ≠ 0)
    (hl : -T ≤ s.im) (hu : s.im ≤ T) : s ∈ signedCutoff T := by
  rw [signedCutoff, Finset.mem_union]
  rcases lt_or_gt_of_ne hi with h | h
  · right
    refine Finset.mem_image.mpr ⟨conj s, mem_cutoff_iff_zeta.mpr ?_, Complex.conj_conj s⟩
    have hne : s ≠ 1 := by rintro rfl; simp at hi
    rw [Zeta23.riemannZeta_conj hne,hs,map_zero,Complex.conj_im]
    exact ⟨rfl,by linarith only [h],by linarith only [hl]⟩
  · exact Or.inl (mem_cutoff_iff_zeta.mpr ⟨hs,h,hu⟩)

private theorem paired_real_sum (T : ℝ) (g : ℂ → ℂ) (hg : ∀ s, g (conj s) = conj (g s)) :
    (∑ s ∈ signedCutoff T, (zeroMult s : ℝ) * (g s).re) =
      2 * ∑ s ∈ cutoff T, (zeroMult s : ℝ) * (g s).re := by
  have hd : Disjoint (cutoff T) ((cutoff T).image (starRingEnd ℂ)) := by
    refine Finset.disjoint_left.mpr ?_
    intro s hs hw
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
    have hp := (mem_cutoff.mp hs).2.1
    rw [Complex.conj_im] at hp
    linarith only [hp,(mem_cutoff.mp hz).2.1]
  have hi : Set.InjOn (starRingEnd ℂ) (cutoff T : Set ℂ) := by
    intro x _ y _ he
    simpa only [Complex.conj_conj] using congrArg (starRingEnd ℂ) he
  rw [signedCutoff, Finset.sum_union hd, Finset.sum_image hi, two_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro z hz
  have hne : z ≠ 1 := by
    have hp := (mem_cutoff.mp hz).2.1
    rintro rfl
    simp at hp
  rw [hg,Complex.conj_re]
  unfold zeroMult
  rw [analyticOrderAt_zeta_conj hne]

/-- The real part of the entire weighted rectangle counts the pole once
and all positive zeros twice, with the genuine analytic multiplicities. -/
theorem runRectangle_identity {a T : ℝ} (ha : -(1 / 2 : ℝ) ≤ a) (ha₀ : a ≤ 0) (hT : 0 < T)
    (hreg : ∀ z, IsNontrivialZero z → z.im ≠ T)
    (g : ℂ → ℂ) (hg : Differentiable ℂ g) (hgbar : ∀ z, g (conj z) = conj (g z)) :
    (RectangleIntegral' (fun s => g s * (-logDeriv riemannZeta s))
      ((a : ℂ) + (-T : ℝ) * Complex.I) ((2:ℂ)+(T:ℂ)*Complex.I)).re =
      (g 1).re - 2 * ∑ z ∈ cutoff T, (zeroMult z : ℝ) * (g z).re := by
  classical
  let z : ℂ := (a : ℂ) + (-T : ℝ) * I
  let w : ℂ := (2:ℂ) + (T:ℂ)*I
  have hzre : z.re = a := by simp [z]
  have hzim : z.im = -T := by simp [z]
  have hwre : w.re = 2 := by simp [w]
  have hwim : w.im = T := by simp [w]
  have hre : z.re ≤ w.re := by rw [hzre,hwre]; linarith
  have him : z.im ≤ w.im := by rw [hzim,hwim]; linarith only [hT]
  have hmem (s : ℂ) : s ∈ Rectangle z w ↔
      (a ≤ s.re ∧ s.re ≤ 2) ∧ (-T ≤ s.im ∧ s.im ≤ T) := by
    rw [Rectangle, mem_reProdIm, uIcc_of_le hre, uIcc_of_le him,
      mem_Icc, mem_Icc, hzre, hzim, hwre, hwim]
  have hint (s : ℂ) (hr : a < s.re) (hu : s.re < 2)
      (ht : -T < s.im) (hv : s.im < T) : Rectangle z w ∈ 𝓝 s := by
    rw [rectangle_mem_nhds_iff, mem_reProdIm, uIoo_of_le hre, uIoo_of_le him]
    rw [hzre,hwre,hzim,hwim]
    exact ⟨⟨hr,hu⟩,ht,hv⟩
  have hone : Rectangle z w ∈ 𝓝 (1:ℂ) :=
    hint 1 (by simp; linarith) (by norm_num) (by simpa using neg_lt_zero.mpr hT)
      (by simpa using hT)
  have hd : Disjoint (signedCutoff T) ({1} : Finset ℂ) := by
    refine Finset.disjoint_left.mpr ?_
    intro s hs he
    have hr := (signedCutoff_mem hreg hs).2.2.1
    rw [Finset.mem_singleton] at he
    simp [he] at hr
  have h_inside (s : ℂ) (hs : s ∈ signedCutoff T) : Rectangle z w ∈ 𝓝 s := by
    obtain ⟨_,h₀,h₁,ht,hu⟩ := signedCutoff_mem hreg hs
    exact hint s (ha₀.trans_lt h₀) (by linarith only [h₁]) ht hu
  have hZ (s : ℂ) (hs : s ∈ Rectangle z w) : riemannZeta s = 0 ↔ s ∈ signedCutoff T := by
    obtain ⟨⟨hr,_⟩,ht,hu⟩ := (hmem s).mp hs
    refine ⟨fun he => mem_signedCutoff he ?_ ht hu, fun he => (signedCutoff_mem hreg he).1⟩
    exact nonreal_of_zero (strip_zero_of_ge_neg_half (ha.trans hr) he).2.1.le he
  have hborder (s : ℂ) (hs : s ∈ RectangleBorder z w) : riemannZeta s ≠ 0 := by
    intro he
    have hm := (hZ s (rectangleBorder_subset_rectangle z w hs)).mp he
    exact not_mem_rectangleBorder_of_rectangle_mem_nhds (h_inside s hm) hs
  have key := Zeta23.Analytic.rectangleIntegral'_mul_logDeriv_of_poles
    (f := riemannZeta) (g := fun s => -g s) hre him (signedCutoff T) {1} hd
    (by
      intro p hp
      rw [Finset.mem_singleton] at hp
      exact hp.symm ▸ hone)
    (by
      intro s hs
      exact riemannZeta_analyticOnNhd_compl_one s (by simpa using hs.2))
    (fun s _ => (hg.analyticAt s).neg)
    hborder (fun s hs => hZ s hs.1)
    (fun s hs => mem_of_mem_nhds (h_inside s hs)) (fun _ => 1)
    (by
      intro p hp
      rw [Finset.mem_singleton] at hp
      subst p
      exact ⟨1,one_ne_zero,by simpa only [pow_one] using riemannZeta_residue_one⟩)
  have hf : (fun s => g s * (-logDeriv riemannZeta s)) =
      (fun s => -g s * logDeriv riemannZeta s) := by
    funext s
    rw [neg_mul,mul_neg]
  rw [hf, key, Finset.sum_singleton, Nat.cast_one, one_mul, Complex.sub_re,
    Complex.neg_re, Complex.re_sum]
  have he (s : ℂ) : ((analyticOrderNatAt riemannZeta s : ℂ) * (-g s)).re =
      -((zeroMult s : ℝ) * (g s).re) := by
    simp [Complex.mul_re, analyticOrderNatAt, zeroMult]
  simp only [he, Finset.sum_neg_distrib, paired_real_sum T g hgbar]
  ring

#print axioms runRegular
#print axioms runRectangle_identity

end RiemannResearch.Analysis.PrimeRuns
