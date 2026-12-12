import RiemannResearch.Analysis.PrimeOrbitSparseSpectrum

/-!
# Simple splitting of a two-coordinate Haar level

The two opposite response slopes in `PrimeOrbitSparseSpectrum` are already
known to occur.  Here their multiplicities are proved to be one.  Applying
the actual compact-operator splitting theorem therefore produces exactly
one simple empirical eigenvalue in each of the two shrinking windows.

Source: the user's second-order prime-orbit covariance question.  The
coordinate injection and the rank-one window argument are direct proofs.
-/

noncomputable section
open Filter MeasureTheory Zeta23 Module.End
open scoped Topology BigOperators InnerProductSpace ComplexConjugate

namespace RiemannResearch.Analysis.CompactWindow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A rank-one algebraic spectral window contains exactly one eigenvalue,
and its eigenspace is one-dimensional.  Compactness is not needed for
this implication: it is used by the preceding window-rank estimates. -/
theorem rank_one_window {A : H →L[ℂ] H} {c : ℂ} {r : ℝ}
    [FiniteDimensional ℂ (window A c r)]
    (h1 : Module.finrank ℂ (window A c r) = 1) :
    ∃ z : ℂ, HasEigenvalue A.toLinearMap z ∧ ‖z - c‖ ≤ r ∧
      Module.finrank ℂ (eigenspace A.toLinearMap z) = 1 ∧
      ∀ w, HasEigenvalue A.toLinearMap w → ‖w - c‖ ≤ r → w = z := by
  have hn : window A c r ≠ ⊥ :=
    Submodule.nontrivial_iff_ne_bot.mp
      (Module.finrank_pos_iff.mp (by rw [h1]; norm_num))
  have hex : ∃ z, HasEigenvalue A.toLinearMap z ∧ ‖z - c‖ ≤ r := by
    by_contra! hno
    apply hn
    apply le_antisymm _ bot_le
    refine iSup_le fun z => iSup_le fun hz => ?_
    by_contra hh
    exact (hno z (show eigenspace A.toLinearMap z ≠ ⊥ from
      fun he => hh he.le)).not_ge hz
  obtain ⟨z,hz,hzr⟩ := hex
  have hzle : eigenspace A.toLinearMap z ≤ window A c r := eig_le hzr
  have := Submodule.finiteDimensional_of_le hzle
  have hpos : 0 < Module.finrank ℂ (eigenspace A.toLinearMap z) :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hz)
  have hle := Submodule.finrank_mono hzle
  have hrank : Module.finrank ℂ (eigenspace A.toLinearMap z) = 1 := by omega
  have heq := Submodule.eq_of_le_of_finrank_eq hzle (hrank.trans h1.symm)
  refine ⟨z,hz,hzr,hrank,?_⟩
  intro w hw hwr
  obtain ⟨v,hv,hv0⟩ := hw.exists_hasEigenvector
  have hv' : v ∈ eigenspace A.toLinearMap z := heq.ge (eig_le hwr hv)
  exact smul_left_injective ℂ hv0 ((mem_eigenspace_iff.mp hv).symm.trans
    (mem_eigenspace_iff.mp hv'))

end RiemannResearch.Analysis.CompactWindow

namespace RiemannResearch.Analysis.PrimeOrbitCovariance
open ActualInfinitePrimeTorus ActualZeroOrdinate CompactCharacter CompactGaugeOrbitLaw
open CompactWindow

theorem pair_level_expansion {h : HilbertSpace} {i j : Index}
    (hne : i ≠ j)
    (hu : ∀ k, mass h i = mass h k → k = i ∨ k = j)
    {x : HilbertSpace} (hx : x ∈ level h (mass h i)) :
    x = x i • unitVec i + x j • unitVec j := by
  ext k
  change x k = x i * unitVec i k + x j * unitVec j k
  by_cases hki : k = i
  · subst k
    simp [unitVec, hne]
  by_cases hkj : k = j
  · subst k
    simp [unitVec, hne.symm]
  have hk : mass h i ≠ mass h k := by
    intro he
    rcases hu k he with hki' | hkj'
    · exact hki hki'
    · exact hkj hkj'
  have hz := level_zero hx hk
  simp [unitVec, hki, hkj, hz]

/-- A nonzero slope on a Haar level supported on two coordinates has
geometric multiplicity one.  Zero diagonal is the decisive input. -/
theorem pair_slope_finrank {h : HilbertSpace} {B : Operator} {i j : Index}
    (hb : ∀ a b, B (unitVec b) a =
      ((h a * star (h b)) * blockResponse a.1 b.1 a.2 b.2))
    (hne : i ≠ j) (he : mass h i = mass h j)
    (hu : ∀ k, mass h i = mass h k → k = i ∨ k = j)
    {μ : ℂ} (hμ : μ ≠ 0)
    (heig : HasEigenvalue (compression h (mass h i) B).toLinearMap μ) :
    Module.finrank ℂ (slopeSpace h (mass h i) B μ) = 1 := by
  let V := slopeSpace h (mass h i) B μ
  let f : V →ₗ[ℂ] ℂ :=
    { toFun := fun x => (x.1 : HilbertSpace) i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hxi : (x.1 : HilbertSpace) i = 0 := hx
    have hex := pair_level_expansion hne hu x.1.property
    have hBj : B (x.1 : HilbertSpace) j = 0 := by
      rw [hex, map_add, map_smul, map_smul]
      change (x.1 : HilbertSpace) i * B (unitVec i) j +
        (x.1 : HilbertSpace) j * B (unitVec j) j = 0
      rw [hxi, hb j j, response_diagonal]
      simp
    have hxev := mem_eigenspace_iff.mp x.property
    have hej := congrArg (fun v : level h (mass h i) => (v : HilbertSpace) j) hxev
    change (level h (mass h i)).starProjection (B (x.1 : HilbertSpace)) j =
      μ * (x.1 : HilbertSpace) j at hej
    rw [level_project, if_pos he, hBj] at hej
    have hxj : (x.1 : HilbertSpace) j = 0 := (mul_eq_zero.mp hej.symm).resolve_left hμ
    apply Subtype.ext
    apply Subtype.ext
    change (x.1 : HilbertSpace) = 0
    rw [hex, hxi, hxj, zero_smul, zero_smul, add_zero]
  have : FiniteDimensional ℂ V := FiniteDimensional.of_injective f hf
  have hupp := LinearMap.finrank_le_finrank_of_injective hf
  have hupper : Module.finrank ℂ V ≤ 1 := by simpa using hupp
  have hlower : 0 < Module.finrank ℂ V :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr heig)
  change Module.finrank ℂ V = 1
  omega

/-- Both nonzero opposite slopes already constructed in `two_slopes`
are simple, with no choice of phases or coordinate normalization. -/
theorem pair_slopes_simple {h : HilbertSpace} {B : Operator} {i j : Index}
    (hb : Tendsto (logOp h) atTop (𝓝 B))
    (hne : i ≠ j) (he : mass h i = mass h j)
    (hu : ∀ k, mass h i = mass h k → k = i ∨ k = j)
    (ha : ((h j * star (h i)) * blockResponse j.1 i.1 j.2 i.2) ≠ 0) :
    Module.finrank ℂ
      (slopeSpace h (mass h i) B (‖B (unitVec i) j‖ : ℂ)) = 1 ∧
    Module.finrank ℂ
      (slopeSpace h (mass h i) B (-(‖B (unitVec i) j‖ : ℂ))) = 1 := by
  have heigs := two_slopes hb hne he hu ha
  have hnorm : (‖B (unitVec i) j‖ : ℂ) ≠ 0 := by
    rw [response_entry hb]
    exact_mod_cast norm_ne_zero_iff.mpr ha
  exact ⟨pair_slope_finrank (response_entry hb) hne he hu hnorm heigs.1,
    pair_slope_finrank (response_entry hb) hne he hu (neg_ne_zero.mpr hnorm) heigs.2⟩

/-- Exactly one eigenvalue, counted with its eigenspace multiplicity,
occurs in each of the two first-order windows. Their widths divided by
`1/log T` tend to zero. -/
theorem actual_two_simple_windows (h : HilbertSpace)
    (hs : Summable (weightedEntryMass h)) {i j : Index}
    (hd : 0 < mass h i) (hne : i ≠ j) (he : mass h i = mass h j)
    (hu : ∀ k, mass h i = mass h k → k = i ∨ k = j)
    (ha : ((h j * star (h i)) * blockResponse j.1 i.1 j.2 i.2) ≠ 0) :
    ∃ (B : Operator) (M : ℝ), Isolated h (mass h i) M ∧
      Tendsto (logOp h) atTop (𝓝 B) ∧
      let a : ℝ := ‖B (unitVec i) j‖
      Tendsto (fun T => width M (step T) (logOp h T) B (a : ℂ)) atTop (𝓝 0) ∧
      Tendsto (fun T => width M (step T) (logOp h T) B (-(a : ℂ))) atTop (𝓝 0) ∧
      ∀ᶠ T in atTop,
        let Wp := window (actual h T) ((mass h i : ℂ) + (step T : ℂ) * (a : ℂ))
          (step T * width M (step T) (logOp h T) B (a : ℂ))
        let Wm := window (actual h T) ((mass h i : ℂ) + (step T : ℂ) * (-(a : ℂ)))
          (step T * width M (step T) (logOp h T) B (-(a : ℂ)))
        FiniteDimensional ℂ Wp ∧ Module.finrank ℂ Wp = 1 ∧
        FiniteDimensional ℂ Wm ∧ Module.finrank ℂ Wm = 1 := by
  obtain ⟨B,hb,_⟩ := exists_response h hs
  obtain ⟨M,hm⟩ := isolated_of_pos h hd
  have := level_finite h hd
  have hrank := pair_slopes_simple hb hne he hu ha
  refine ⟨B,M,hm,hb,width_zero hb M _,width_zero hb M _,?_⟩
  have hp := splitting hm hb (actual_perturb h)
    (eventually_count_pos.mono fun _ hn => compact_actual h hn)
    (fun _ => covariance_symm _ _) (‖B (unitVec i) j‖ : ℂ)
  have hn := splitting hm hb (actual_perturb h)
    (eventually_count_pos.mono fun _ hn => compact_actual h hn)
    (fun _ => covariance_symm _ _) (-(‖B (unitVec i) j‖ : ℂ))
  filter_upwards [hp,hn] with T hpT hnT
  exact ⟨hpT.1,hpT.2.trans hrank.1,hnT.1,hnT.2.trans hrank.2⟩

/-- The two rank-one windows contain actual, unique, simple empirical
eigenvalues.  The normalized radii tend to zero, so these are the two
first-order eigenvalue asymptotics with slopes `±‖B e_i(j)‖`.

This statement extracts eigenvalues from the window theorem; it does not
assume an eigenvalue branch or a choice of empirical eigenvectors. -/
theorem actual_two_simple_eigenvalues (h : HilbertSpace)
    (hs : Summable (weightedEntryMass h)) {i j : Index}
    (hd : 0 < mass h i) (hne : i ≠ j) (he : mass h i = mass h j)
    (hu : ∀ k, mass h i = mass h k → k = i ∨ k = j)
    (ha : ((h j * star (h i)) * blockResponse j.1 i.1 j.2 i.2) ≠ 0) :
    ∃ (B : Operator) (M : ℝ), Isolated h (mass h i) M ∧
      Tendsto (logOp h) atTop (𝓝 B) ∧
      let a : ℝ := ‖B (unitVec i) j‖
      Tendsto (fun T => width M (step T) (logOp h T) B (a : ℂ)) atTop (𝓝 0) ∧
      Tendsto (fun T => width M (step T) (logOp h T) B (-(a : ℂ))) atTop (𝓝 0) ∧
      ∀ᶠ T in atTop,
        let cp := (mass h i : ℂ) + (step T : ℂ) * (a : ℂ)
        let cm := (mass h i : ℂ) + (step T : ℂ) * (-(a : ℂ))
        let rp := step T * width M (step T) (logOp h T) B (a : ℂ)
        let rm := step T * width M (step T) (logOp h T) B (-(a : ℂ))
        ∃ zp zm : ℂ,
          (HasEigenvalue (actual h T).toLinearMap zp ∧ ‖zp - cp‖ ≤ rp ∧
            Module.finrank ℂ (eigenspace (actual h T).toLinearMap zp) = 1 ∧
            ∀ w, HasEigenvalue (actual h T).toLinearMap w → ‖w - cp‖ ≤ rp → w = zp) ∧
          (HasEigenvalue (actual h T).toLinearMap zm ∧ ‖zm - cm‖ ≤ rm ∧
            Module.finrank ℂ (eigenspace (actual h T).toLinearMap zm) = 1 ∧
            ∀ w, HasEigenvalue (actual h T).toLinearMap w → ‖w - cm‖ ≤ rm → w = zm) := by
  obtain ⟨B,M,hiso,hB,hwP,hwM,hW⟩ :=
    actual_two_simple_windows h hs hd hne he hu ha
  refine ⟨B,M,hiso,hB,hwP,hwM,?_⟩
  filter_upwards [hW] with T hT
  rcases hT with ⟨hWp,hp,hWm,hm⟩
  let := hWp
  let := hWm
  obtain ⟨zp,hzp⟩ := rank_one_window hp
  obtain ⟨zm,hzm⟩ := rank_one_window hm
  exact ⟨zp,zm,hzp,hzm⟩

end RiemannResearch.Analysis.PrimeOrbitCovariance
