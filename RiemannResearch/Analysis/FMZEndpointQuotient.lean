import RiemannResearch.Analysis.FMZEndpointArithmetic
import RiemannResearch.Analysis.FMZEndpointFibers
import RiemannResearch.Analysis.FMZSmallFrequencyNecessity
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Localization.Module

/-! # Integer coordinates adapted to a real frequency

The image is a finite torsion-free integer module. A section of the
map onto that image furnishes quotient and kernel coordinates.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.Analysis.FMZEndpointQuotient

open GeneralFrequencyFMZ FMZEndpointArithmetic FMZEndpointFibers

private theorem exists_split {d : ℕ} (f : Lattice d →ₗ[ℤ] ℝ) :
    ∃ e : (f.range × f.ker) ≃ₗ[ℤ] Lattice d, ∀ z, f (e z) = (z.1 : ℝ) := by
  classical
  haveI : Module.Finite ℤ f.range := Module.Finite.range f
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    f.range_rangeRestrict
  have hsec (x : f.range) : f (s x) = (x : ℝ) := by
    exact congrArg Subtype.val (DFunLike.congr_fun hs x)
  let g : (f.range × f.ker) →ₗ[ℤ] Lattice d :=
    s.comp (LinearMap.fst ..) + f.ker.subtype.comp (LinearMap.snd ..)
  have hg (z : f.range × f.ker) : g z = s z.1 + (z.2 : Lattice d) := rfl
  have hfg (z : f.range × f.ker) : f (g z) = (z.1 : ℝ) := by
    rw [hg, map_add, hsec, show f (z.2 : Lattice d) = 0 from z.2.property, add_zero]
  have hginj : Function.Injective g := by
    intro z z' hz
    have hx : z.1 = z'.1 := Subtype.ext ((hfg z).symm.trans ((congrArg f hz).trans (hfg z')))
    apply Prod.ext hx
    rw [hg, hg, hx] at hz
    exact Subtype.ext (add_left_cancel hz)
  have hgsurj : Function.Surjective g := by
    intro k
    let x := f.rangeRestrict k
    have hh : k-s x ∈ f.ker := by
      rw [LinearMap.mem_ker, map_sub, hsec]
      exact sub_self _
    exact ⟨(x, ⟨k-s x, hh⟩), by rw [hg]; dsimp; abel⟩
  exact ⟨LinearEquiv.ofBijective g ⟨hginj,hgsurj⟩,hfg⟩

/-- The first block is the free image and the second block is the entire
integer kernel. The equivalence and its inverse are integer-linear. -/
theorem exists_adapted_coordinates {d : ℕ} (f : Lattice d →ₗ[ℤ] ℝ) :
    ∃ m q : ℕ, d = m+q ∧ m = Module.finrank ℤ f.range ∧
    ∃ e : (Lattice m × Lattice q) ≃ₗ[ℤ] Lattice d,
    ∃ w : Lattice m →ₗ[ℤ] ℝ, Function.Injective w ∧ ∀ z, f (e z) = w z.1 := by
  classical
  haveI : Module.Finite ℤ f.range := Module.Finite.range f
  let m := Module.finrank ℤ f.range
  let q := Module.finrank ℤ f.ker
  let B := (Module.finBasis ℤ f.range).equivFun.symm
  let H := (Module.finBasis ℤ f.ker).equivFun.symm
  obtain ⟨split, hsplit⟩ := exists_split f
  let e : (Lattice m × Lattice q) ≃ₗ[ℤ] Lattice d := (B.prodCongr H).trans split
  let w : Lattice m →ₗ[ℤ] ℝ := f.range.subtype.comp B.toLinearMap
  have hd := e.finrank_eq
  simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin] at hd
  exact ⟨m,q,hd.symm,rfl,e,w,Subtype.val_injective.comp B.injective,
    fun z => hsplit (B.prodCongr H z)⟩

/-- A linear map out of a finite integer lattice has a global linear growth bound. -/
theorem linear_norm_bound {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    (f : Lattice d →ₗ[ℤ] G) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ k, ‖f k‖ ≤ A * ‖k‖ := by
  classical
  let a := fun i : Fin d => f (Pi.single i (1 : ℤ))
  refine ⟨∑ i, ‖a i‖, Finset.sum_nonneg (fun i _ => norm_nonneg _), ?_⟩
  intro k
  have hsingle (i : Fin d) : (Pi.single i (k i) : Lattice d) =
      (k i) • (Pi.single i (1 : ℤ) : Lattice d) := by
    ext j
    by_cases h : j = i
    · subst j
      simp [Pi.smul_apply, zsmul_eq_mul]
    · simp [Pi.smul_apply, Pi.single_apply, h, Ne.symm h]
  calc
    ‖f k‖ = ‖∑ i, (k i) • a i‖ := by
      conv_lhs => rw [← Finset.univ_sum_single k, map_sum]
      simp only [hsingle, map_smul, a]
    _ ≤ ∑ i, ‖(k i) • a i‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖k‖ * ‖a i‖ := Finset.sum_le_sum fun i _ =>
      (norm_zsmul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_le_pi_norm k i) (norm_nonneg _))
    _ = _ := by rw [← Finset.mul_sum, mul_comm]

private theorem product_linear_norm_bound {m q : ℕ} {G : Type*} [NormedAddCommGroup G]
    (f : (Lattice m × Lattice q) →ₗ[ℤ] G) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z, ‖f z‖ ≤ A * ‖z‖ := by
  obtain ⟨A,hA,ha⟩ := linear_norm_bound (f.comp (LinearMap.inl ..))
  obtain ⟨B,hB,hb⟩ := linear_norm_bound (f.comp (LinearMap.inr ..))
  refine ⟨A+B, add_nonneg hA hB, ?_⟩
  rintro ⟨l,h⟩
  have h₁ : ‖f (l,0)‖ ≤ A * ‖l‖ := ha l
  have h₂ : ‖f (0,h)‖ ≤ B * ‖h‖ := hb h
  have hnorm : ‖(l,h)‖ = max ‖l‖ ‖h‖ := rfl
  calc
    ‖f (l,h)‖ = ‖f (l,0) + f (0,h)‖ := by rw [← map_add]; simp
    _ ≤ ‖f (l,0)‖ + ‖f (0,h)‖ := norm_add_le ..
    _ ≤ (A+B) * ‖(l,h)‖ := by
      rw [hnorm, add_mul]
      exact add_le_add (h₁.trans (mul_le_mul_of_nonneg_left (le_max_left ..) hA))
        (h₂.trans (mul_le_mul_of_nonneg_left (le_max_right ..) hB))

private theorem inverse_bound {a b C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 1 ≤ C)
    (h : a ≤ C*b) (n : ℕ) : ((1+b)^n)⁻¹ ≤ C^n * ((1+a)^n)⁻¹ := by
  have hpow := pow_le_pow_left₀ (by linarith : 0 ≤ 1+a) (by nlinarith : 1+a ≤ C*(1+b)) n
  rw [mul_pow] at hpow
  rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact hpow

/-- Uniform two-sided comparison of the original inverse-mass function
with the reduced one. The two constants depend only on the integer change
of basis and the dimensions. -/
theorem compare_inverse_masses {d m q : ℕ} (hd : d = m+q)
    (f : Lattice d → ℝ) (w : Lattice m → ℝ)
    (e : (Lattice m × Lattice q) ≃ₗ[ℤ] Lattice d) (he : ∀ z, f (e z) = w z.1) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ X : ℝ,
      A * smallFrequencyInverseMass w X ≤ smallFrequencyInverseMass f X ∧
      smallFrequencyInverseMass f X ≤ B * smallFrequencyInverseMass w X := by
  classical
  obtain ⟨P,hP,hp⟩ := product_linear_norm_bound e.toLinearMap
  obtain ⟨Q,hQ,hq⟩ := linear_norm_bound e.symm.toLinearMap
  let c := max 1 P
  let b := max 1 Q
  have hc : 1 ≤ c := le_max_left ..
  have hb : 1 ≤ b := le_max_left ..
  have hc' : 0 < c := zero_lt_one.trans_le hc
  have hb' : 0 < b := zero_lt_one.trans_le hb
  let A := (c^(d+2))⁻¹ * ((2:ℝ)^(q+2+m))⁻¹
  let B := b^(d+2) * ((3:ℝ)^q + 8*(5:ℝ)^q)
  refine ⟨A,B,by dsimp [A]; positivity,by dsimp [B]; positivity, ?_⟩
  intro X
  let test := fun v : ℝ => 0 < |v| ∧ |v| ≤ Real.exp (-X)
  let F := fun k : Lattice d => if test (f k) then (weight k)⁻¹ else 0
  let W := fun l : Lattice m => if test (w l) then (weight l)⁻¹ else 0
  have hF : Summable F := cutoff_summable f X
  have hW : Summable W := cutoff_summable w X
  let H := fun z : Lattice m × Lattice q => F (e z)
  have hH : Summable H := hF.comp_injective e.injective
  have heq : smallFrequencyInverseMass f X = ∑' (l : Lattice m) (h : Lattice q), H (l,h) :=
    (e.toEquiv.tsum_eq F).symm.trans hH.tsum_prod
  have hn : d+2 = q+2+m := by omega
  have hp' (z : Lattice m × Lattice q) : ‖e z‖ ≤ c*‖z‖ :=
    (hp z).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
  have hq' (z : Lattice m × Lattice q) : ‖z‖ ≤ b*‖e z‖ := by
    have hh := (hq (e z)).trans
      (mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) Q) (norm_nonneg _))
    simpa only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using hh
  have hlower (l : Lattice m) : A * W l ≤ ∑' h : Lattice q, H (l,h) := by
    by_cases ht : test (w l)
    swap
    · simp [W,H,F,he,ht]
    have hact (h : Lattice q) : H (l,h) = (weight (e (l,h)))⁻¹ := by simp [H,F,he,ht]
    have hh (h : Lattice q) : (c^(d+2))⁻¹ * fiberTerm m q ‖l‖ h ≤ H (l,h) := by
      rw [hact, ← div_eq_inv_mul, div_le_iff₀ (pow_pos hc' _), mul_comm]
      have h := inverse_bound (norm_nonneg (e (l,h))) (norm_nonneg (l,h)) hc (hp' (l,h)) (d+2)
      simpa only [weight, fiberTerm, hn, Prod.norm_def] using h
    have hcst := fiber_lower m q (norm_nonneg l)
    have hsum := ((summable_fiber m q (norm_nonneg l)).mul_left ((c^(d+2))⁻¹)).tsum_le_tsum
      hh (hH.prod_factor l)
    rw [tsum_mul_left] at hsum
    simpa only [A, W, if_pos ht, weight, mul_assoc] using
      (mul_le_mul_of_nonneg_left hcst (by positivity : 0 ≤ (c^(d+2))⁻¹)).trans hsum
  have hupper (l : Lattice m) : (∑' h : Lattice q, H (l,h)) ≤ B * W l := by
    by_cases ht : test (w l)
    swap
    · simp [W,H,F,he,ht]
    have hh (h : Lattice q) : H (l,h) ≤ b^(d+2) * fiberTerm m q ‖l‖ h := by
      have h := inverse_bound (norm_nonneg (l,h)) (norm_nonneg (e (l,h))) hb (hq' (l,h)) (d+2)
      simpa only [H,F,he,ht,if_pos,weight,fiberTerm,hn,Prod.norm_def] using h
    have hsum := (hH.prod_factor l).tsum_le_tsum hh
      ((summable_fiber m q (norm_nonneg l)).mul_left (b^(d+2)))
    rw [tsum_mul_left] at hsum
    simpa only [B,W,ht,if_pos,weight,mul_assoc] using hsum.trans
      (mul_le_mul_of_nonneg_left (fiber_upper m q (norm_nonneg l)) (by positivity : 0 ≤ b^(d+2)))
  rw [heq]
  change A * (∑' l, W l) ≤ _ ∧ _ ≤ B * (∑' l, W l)
  rw [← tsum_mul_left, ← tsum_mul_left]
  exact ⟨(hW.mul_left A).tsum_le_tsum hlower hH.prod, hH.prod.tsum_le_tsum hupper (hW.mul_left B)⟩

private theorem scaled_bound {D F : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ X, c*D X ≤ F X)
    (hF : ∃ K : ℝ, ∀ X : ℝ, 1 ≤ X → X^2 * F X ≤ K) :
    ∃ K : ℝ, ∀ X : ℝ, 1 ≤ X → X^2 * D X ≤ K := by
  obtain ⟨K,hK⟩ := hF
  refine ⟨K/c, fun X hX => (le_div_iff₀ hc).mpr ?_⟩
  have hh := (mul_le_mul_of_nonneg_left (h X) (sq_nonneg X)).trans (hK X hX)
  simpa only [mul_assoc, mul_comm (D X) c] using hh

private def coefficientMap {d : ℕ} (α : Fin d → ℝ) : Lattice d →ₗ[ℤ] ℝ :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun k => ∑ i, (k i : ℝ) * α i
      map_zero' := by simp
      map_add' := by
        intro k l
        simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib] }

private theorem rational_span_image {d : ℕ} (α : Fin d → ℝ) :
    Submodule.span ℚ (Set.range (coefficientMap α)) = Submodule.span ℚ (Set.range α) := by
  classical
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro x ⟨k,rfl⟩
    change (∑ i, (k i : ℝ) * α i) ∈ Submodule.span ℚ (Set.range α)
    apply (Submodule.span ℚ (Set.range α)).sum_mem
    intro i hi
    have h := (Submodule.span ℚ (Set.range α)).smul_mem ((k i : ℤ) : ℚ)
      (Submodule.subset_span (Set.mem_range_self i))
    simpa [Algebra.smul_def] using h
  · rintro x ⟨i,rfl⟩
    apply Submodule.subset_span
    refine ⟨Pi.single i 1, ?_⟩
    change (∑ j, (((Pi.single i (1 : ℤ) : Lattice d) j : ℤ) : ℝ) * α j) = _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      simp [Pi.single_apply, hji, Ne.symm hji]
    · simp

private theorem image_rank {d : ℕ} (f : Lattice d →ₗ[ℤ] ℝ) :
    Module.finrank ℤ f.range = Module.finrank ℚ (Submodule.span ℚ (Set.range f)) := by
  haveI : Module.Finite ℤ f.range := Module.Finite.range f
  let b := Module.finBasis ℤ f.range
  let c := f.range.subtype ∘ b
  have hli : LinearIndependent ℤ c :=
    b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hq : LinearIndependent ℚ c := (LinearIndependent.iff_fractionRing ℤ ℚ).mp hli
  have hz : Submodule.span ℤ (Set.range c) = f.range := by
    rw [show Set.range c = f.range.subtype '' Set.range b from Set.range_comp ..,
      ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hspan : Submodule.span ℚ (Set.range f) = Submodule.span ℚ (Set.range c) := by
    apply le_antisymm <;> apply Submodule.span_le.mpr
    · rintro x ⟨k,rfl⟩
      apply Submodule.span_subset_span ℤ ℚ (Set.range c)
      rw [hz]
      exact ⟨k,rfl⟩
    · rintro x ⟨i,rfl⟩
      apply Submodule.subset_span
      exact (b i).property
  rw [hspan, finrank_span_eq_card hq, Fintype.card_fin]

/-- The original inverse mass is bounded at the critical scale exactly when
the injective quotient frequency has the pointwise floor with rational rank m.
The coordinate isomorphism includes every integer relation. -/
theorem quotient_diophantine_criterion {d : ℕ} (α : Fin d → ℝ) :
    ∃ m q : ℕ, d = m+q ∧ m = Module.finrank ℚ (Submodule.span ℚ (Set.range α)) ∧
    ∃ e : (Lattice m × Lattice q) ≃ₗ[ℤ] Lattice d,
    ∃ w : Lattice m →+ ℝ, Function.Injective w ∧
      (∀ z, angularFrequency α (e z) = w z.1) ∧
      ((∃ K : ℝ, ∀ X : ℝ, 1 ≤ X → X^2 * smallFrequencyInverseMass (angularFrequency α) X ≤ K) ↔
       ∃ C : ℝ, 0 < C ∧ ∀ l, l ≠ 0 →
        Real.exp (-(C * (1+‖l‖)^(((m:ℝ)+2)/2))) ≤ |w l|) := by
  obtain ⟨m,q,hd,hm,e,u,hu,he⟩ := exists_adapted_coordinates (coefficientMap α)
  let w : Lattice m →+ ℝ := (2*Real.pi) • u.toAddMonoidHom
  have hpi : 2*Real.pi ≠ 0 := ne_of_gt (by positivity)
  have hw : Function.Injective w := by
    intro x y h
    change (2*Real.pi) * u x = (2*Real.pi) * u y at h
    exact hu (mul_left_cancel₀ hpi h)
  have hwe (z) : angularFrequency α (e z) = w z.1 := by
    change 2*Real.pi * coefficientMap α (e z) = 2*Real.pi * u z.1
    rw [he z]
  refine ⟨m,q,hd,hm.trans ((image_rank _).trans ?_),e,w,hw,hwe,?_⟩
  · rw [rational_span_image]
  obtain ⟨A,B,hA,hB,h⟩ := compare_inverse_masses hd (angularFrequency α) w e hwe
  have hlow := scaled_bound hA (fun X => (h X).1)
  have hhigh := scaled_bound (D := smallFrequencyInverseMass (angularFrequency α))
    (F := smallFrequencyInverseMass w) (inv_pos.mpr hB) (fun X => by
    have hh := (h X).2
    rw [← div_eq_inv_mul, div_le_iff₀ hB, mul_comm]
    exact hh)
  have hcrit := bounded_inverseMass_iff_floor w hw
  have hs (l : Lattice m) : Real.sqrt (weight l) = (1+‖l‖)^(((m:ℝ)+2)/2) := by
    rw [weight, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast <;> ring
  have hn (l : Lattice m) : w l ≠ 0 ↔ l ≠ 0 := by
    constructor
    · intro h he'
      exact h (he' ▸ w.map_zero)
    · intro h he'
      exact h (hw (he'.trans w.map_zero.symm))
  simp_rw [hs, hn] at hcrit
  exact (Iff.intro hlow hhigh).trans hcrit

/-- With rational rank zero all centered orbit statistics vanish at every
height, with arbitrary coefficients. -/
theorem centeredOrbitTest_rank_zero {d : ℕ} (α : Fin d → ℝ)
    (hrank : Module.finrank ℚ (Submodule.span ℚ (Set.range α)) = 0)
    (a : Lattice d → ℂ) (t : ℝ) :
    centeredOrbitTest a (angularFrequency α) t = 0 := by
  obtain ⟨m,q,_,hm,e,w,_,he,_⟩ := quotient_diophantine_criterion α
  rw [hrank] at hm
  subst m
  have hf (k : Lattice d) : angularFrequency α k = 0 := by
    obtain ⟨z,rfl⟩ := e.surjective k
    rw [he, Subsingleton.elim z.1 0, map_zero]
  simp [centeredOrbitTest, hf]

open Filter
open scoped Topology

/-- The signed law for all critical tests, in coordinates adapted to the
rational rank of the direction. The analytic sources are explicit. -/
theorem all_critical_tests_iff_quotient_floor {d : ℕ} (α : Fin d → ℝ)
    (hFMZ : FMZRealLandauFormula) (hSim : ActualZeroOrdinate.SimonicDyadicSource) :
    ∃ m q : ℕ, d = m + q ∧ m = Module.finrank ℚ (Submodule.span ℚ (Set.range α)) ∧
    ∃ e : (Lattice m × Lattice q) ≃ₗ[ℤ] Lattice d,
    ∃ w : Lattice m →+ ℝ, Function.Injective w ∧
      (∀ z, angularFrequency α (e z) = w z.1) ∧
      ((∀ a : Lattice d → ℂ, Summable (FMZCriticalSobolev.energy a) →
        Tendsto (fun T : ℝ => (ActualZeroOrdinate.sum T (fun ρ =>
          centeredOrbitTest a (angularFrequency α) ρ.im)) / (T : ℂ))
          atTop (𝓝 (∑' k, a k * mainMode (angularFrequency α k)))) ↔
       ∃ C : ℝ, 0 < C ∧ ∀ l, l ≠ 0 →
         Real.exp (-(C * (1 + ‖l‖)^(((m : ℝ) + 2)/2))) ≤ |w l|) := by
  obtain ⟨m, q, hdim, hrank, e, w, hinj, hfreq, hfloor⟩ := quotient_diophantine_criterion α
  exact ⟨m, q, hdim, hrank, e, w, hinj, hfreq,
    (all_critical_tests_iff_small_inverse_mass α hFMZ hSim).trans hfloor⟩

end RiemannResearch.Analysis.FMZEndpointQuotient
