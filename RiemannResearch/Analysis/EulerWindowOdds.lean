import RiemannResearch.Analysis.EulerWindowCompression
import RiemannResearch.Analysis.EulerMultiplierFlatness
import RiemannResearch.LinearAlgebra.WindowCompressionOdds
import RiemannResearch.Probability.GramNormalizedWindowLaw

/-!
# Euler correction of finite Mellin window probabilities

All rows in a dictionary have the same inducing character and the same
change of level. The multiplier is therefore common to the physical
coefficient directions. At every measurable frequency window the two
Gram-normalized continuous projection DPPs satisfy the determinant and
variance comparisons. No hypothesis on the zeros of an L-function is used.

For a limiting sine hole determinant one still needs a primitive limit
and sufficient comparison of the two dictionaries along the sequence.
-/

noncomputable section
open MeasureTheory Matrix RHLinalg Set ProbabilityTheory Filter
open scoped ComplexOrder BigOperators ComplexConjugate Topology
namespace RiemannResearch.ImprimitiveEuler
open WindowComparison ContinuousProjectionDPP
variable {n : ℕ}

/-- The complementary Gram matrix before normalization. -/
theorem gramOn_compl (v : Fin n → ℝ → ℂ) (hv : ∀ i, MemLp (v i) 2 volume)
    {W : Set ℝ} (hW : MeasurableSet W) :
    gramOn v Wᶜ = fullGram v - gramOn v W := by
  ext i j
  change (∫ x in Wᶜ, conj (v i x) * v j x) =
    (∫ x in (univ : Set ℝ), conj (v i x) * v j x) - (∫ x in W, conj (v i x) * v j x)
  rw [setIntegral_univ, setIntegral_compl hW (integrable_cross_of_memLp v hv i j)]

/-- Comparison at a fixed window, retaining the common coefficient Rayleigh
quotients and the actual ordered eigenvalues after both Gram normalizations. -/
structure WindowOddsComparison (v v' : Fin n → ℝ → ℂ) (W : Set ℝ) (K : ℝ) : Prop where
  one_le : 1 ≤ K
  gram : (fullGram v).PosDef
  gram' : (fullGram v').PosDef
  window : (compression gram (gramOn v W)).PosSemidef
  window' : (compression gram' (gramOn v' W)).PosSemidef
  rayleigh : ∀ z ≠ 0, OddsBounds K (hermForm (gramOn v W) z / hermForm (fullGram v) z)
    (hermForm (gramOn v' W) z / hermForm (fullGram v') z)
  eigen : ∀ j, OddsBounds K (window.isHermitian.eigenvalues₀ j) (window'.isHermitian.eigenvalues₀ j)

theorem window_multiplier_odds (v v' : Fin n → ℝ → ℂ)
    (hv : ∀ i, MemLp (v i) 2 volume) (hv' : ∀ i, MemLp (v' i) 2 volume)
    (F : ℝ → ℂ) (he : ∀ i x, v' i x = F x * v i x) {a b : ℝ}
    (ha : 0 < a) (hF : ∀ x, a ≤ ‖F x‖ ∧ ‖F x‖ ≤ b)
    (hi : LinearIndependent ℂ (fun i => (hv i).toLp (v i))) {W : Set ℝ} (hW : MeasurableSet W) :
    WindowOddsComparison v v' W ((b / a) ^ 2) := by
  have hab := (hF 0).1.trans (hF 0).2
  have hb := ha.trans_le hab
  obtain ⟨g, g', u, u', _⟩ := window_spectral_bounds v v' hv hv' F he ha hb hF hi W
  have ps := windowCompression_posSemidef volume v hv W
  have ps' := windowCompression_posSemidef volume v' hv' W
  have pc : (fullGram v - gramOn v W).PosSemidef :=
    (gramOn_compl v hv hW) ▸ windowCompression_posSemidef volume v hv Wᶜ
  have pc' : (fullGram v' - gramOn v' W).PosSemidef :=
    (gramOn_compl v' hv' hW) ▸ windowCompression_posSemidef volume v' hv' Wᶜ
  have Hab := pow_le_pow_left₀ ha.le hab 2
  have hK : 1 ≤ (b / a) ^ 2 := by rw [div_pow]; exact (one_le_div (sq_pos_of_pos ha)).mpr Hab
  have bounds := gram_multiplier_bounds v v' hv hv' F he ha.le hF
  have ray (z : Fin n → ℂ) (hz : z ≠ 0) :
      OddsBounds ((b / a) ^ 2) (hermForm (gramOn v W) z / hermForm (fullGram v) z)
        (hermForm (gramOn v' W) z / hermForm (fullGram v') z) := by
    have co := bounds Wᶜ z
    rw [gramOn_compl v hv hW, gramOn_compl v' hv' hW, hermForm_sub, hermForm_sub] at co
    rw [div_pow]
    exact complementary_rayleigh_odds (g := hermForm (fullGram v) z)
      (g' := hermForm (fullGram v') z) (h := hermForm (gramOn v W) z)
      (h' := hermForm (gramOn v' W) z) (sq_pos_of_pos ha) Hab
      (g.re_dotProduct_pos hz) (g'.re_dotProduct_pos hz) (hermForm_nonneg_of_posSemidef ps z)
      (by simpa only [hermForm_sub] using hermForm_nonneg_of_posSemidef pc z) (bounds W z) co
  exact ⟨hK, g, g', u, u', ray, compression_eigen_odds g g' ps ps' pc pc' hK ray⟩

/-- Both statistics are those of actual finite probability measures on labeled configurations. -/
theorem WindowOddsComparison.count_bounds {v v' : Fin n → ℝ → ℂ} {W : Set ℝ} {K : ℝ}
    (h : WindowOddsComparison v v' W K) (hv : ∀ i, MemLp (v i) 2 volume)
    (hv' : ∀ i, MemLp (v' i) 2 volume) (hW : MeasurableSet W) :
    let P := normalizedLaw volume v h.gram
    let P' := normalizedLaw volume v' h.gram'
    let E := {x : Fin n → ℝ | windowCount W x = 0}
    let C := fun x : Fin n → ℝ => (windowCount W x : ℝ)
    ((P.real E) ^ K ≤ P'.real E ∧ P'.real E ≤ (P.real E) ^ (K⁻¹)) ∧
      (K⁻¹ * variance C P ≤ variance C P' ∧ variance C P' ≤ K * variance C P) := by
  dsimp only
  have e := normalizedLaw_window_statistics v hv h.gram hW
  have e' := normalizedLaw_window_statistics v' hv' h.gram' hW
  rw [e.1, e.2, e'.1, e'.2]
  exact ⟨void_det_odds_bounds h.window.isHermitian h.window'.isHermitian h.one_le h.eigen,
    number_variance_odds_bounds h.window.isHermitian h.window'.isHermitian h.one_le h.eigen⟩

/-- The unconditional comparison for actual centered character Mellin rows.
The one algebraic assumption is independence of the chosen physical rows. -/
theorem paired_window_odds {M N : ℕ} [NeZero M] [NeZero N] (h : M ∣ N)
    (χ : DirichletCharacter ℂ M) (r t : Fin n → {x : ℝ // 0 < x}) (c d : Fin n → ℂ)
    {W : Set ℝ} (hW : MeasurableSet W)
    (hi : LinearIndependent ℂ (fun i => pairedRow χ (r i) (t i) (c i) (d i))) :
    let v := fun i => pairedAngular χ (r i) (t i) (c i) (d i)
    let v' := fun i => pairedAngular (χ.changeLevel h) (r i) (t i) (c i) (d i)
    let S := (exceptionalPrimes M N).toList
    WindowOddsComparison v v' W ((upper S / lower S) ^ 2) := by
  intro v v' S
  exact window_multiplier_odds v v'
    (fun i => pairedAngular_memLp χ (r i).2 (t i).2 (c i) (d i))
    (fun i => pairedAngular_memLp _ (r i).2 (t i).2 (c i) (d i))
    (fun x => multiplier χ (exceptionalPrimes M N) (critical x))
    (fun i x => pairedAngular_changeLevel h χ _ _ _ _ x)
    (lower_pos S (fun _ hp => Nat.prime_of_mem_primeFactors
      (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1))
    (fun x => critical_multiplier_bounds χ x)
    ((pairedAngular_independent_iff χ r t c d).mpr hi) hW

/-- Hole probabilities and count variances for the two concrete Mellin DPPs. -/
theorem paired_window_count_bounds {M N : ℕ} [NeZero M] [NeZero N] (h : M ∣ N)
    (χ : DirichletCharacter ℂ M) (r t : Fin n → {x : ℝ // 0 < x}) (c d : Fin n → ℂ)
    {W : Set ℝ} (hW : MeasurableSet W)
    (hi : LinearIndependent ℂ (fun i => pairedRow χ (r i) (t i) (c i) (d i))) :
    let S := (exceptionalPrimes M N).toList
    let K := (upper S / lower S) ^ 2
    let o := paired_window_odds h χ r t c d hW hi
    let P := normalizedLaw volume (fun i => pairedAngular χ (r i) (t i) (c i) (d i)) o.gram
    let P' := normalizedLaw volume
      (fun i => pairedAngular (χ.changeLevel h) (r i) (t i) (c i) (d i)) o.gram'
    let E := {x : Fin n → ℝ | windowCount W x = 0}
    let C := fun x : Fin n → ℝ => (windowCount W x : ℝ)
    ((P.real E) ^ K ≤ P'.real E ∧ P'.real E ≤ (P.real E) ^ (K⁻¹)) ∧
      (K⁻¹ * variance C P ≤ variance C P' ∧ variance C P' ≤ K * variance C P) :=
  (paired_window_odds h χ r t c d hW hi).count_bounds
    (fun i => pairedAngular_memLp χ (r i).2 (t i).2 (c i) (d i))
    (fun i => pairedAngular_memLp (χ.changeLevel h) (r i).2 (t i).2 (c i) (d i)) hW

/-- Transfer of any given finite-window void limit under a small total prime
weight. For paired centered character rows the comparison is supplied by
`paired_window_odds`. The primitive limiting determinant remains a premise. -/
theorem void_limit_of_small_prime_weight {n : ℕ → ℕ}
    {v v' : (m : ℕ) → Fin (n m) → ℝ → ℂ} {W : ℕ → Set ℝ} (S : ℕ → List ℕ)
    (hs : ∀ m p, p ∈ S m → p.Prime) (hflat : Tendsto (fun m => primeWeightSum (S m)) atTop (𝓝 0))
    (o : ∀ m, WindowOddsComparison (v m) (v' m) (W m) ((upper (S m) / lower (S m)) ^ 2))
    {D : ℝ} (h : Tendsto (fun m => voidDet (compression (o m).gram (gramOn (v m) (W m))))
      atTop (𝓝 D)) :
    Tendsto (fun m => voidDet (compression (o m).gram' (gramOn (v' m) (W m)))) atTop (𝓝 D) :=
  void_tendsto_of_flat_odds (fun m => void_det_odds_bounds (o m).window.isHermitian
    (o m).window'.isHermitian (o m).one_le (o m).eigen) h
    (euler_odds_tendsto_one_of_weight_sum S hs hflat)

end RiemannResearch.ImprimitiveEuler
