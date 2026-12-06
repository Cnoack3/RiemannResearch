import RiemannResearch.LinearAlgebra.WindowCompressionComparison

/-!
# Complementary Rayleigh quotients for finite window compressions

The window and its complement use the same coefficient vector. Keeping both
energies gives the fractional linear bounds even at a zero or unit eigenvalue.
The generalized min–max step compares strict pencil superlevel subspaces.
The proposed odds comparison is from the research discussion of 5 December 2026.
-/

noncomputable section
open Matrix RHLinalg
open scoped ComplexOrder
namespace RiemannResearch.WindowComparison

/-- Symmetric comparison of Bernoulli odds, with both endpoints in the domain. -/
structure OddsBounds (K p q : ℝ) : Prop where
  left_mem : p ∈ Set.Icc 0 1
  right_mem : q ∈ Set.Icc 0 1
  upper_cross : q * (1 - p) ≤ K * p * (1 - q)
  lower_cross : p * (1 - q) ≤ K * q * (1 - p)

theorem OddsBounds.symm {K p q : ℝ} (h : OddsBounds K p q) : OddsBounds K q p :=
  ⟨h.right_mem, h.left_mem, h.lower_cross, h.upper_cross⟩

private theorem odds_denom_pos {K p : ℝ} (hK : 1 ≤ K) (hp : 0 ≤ p) :
    0 < 1 - p + K * p := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hK) hp]

/-- The two rational bounds use strictly positive denominators on the closed interval. -/
theorem OddsBounds.interval {K p q : ℝ} (h : OddsBounds K p q) (hK : 1 ≤ K) :
    p / (p + K * (1 - p)) ≤ q ∧ q ≤ K * p / (1 - p + K * p) := by
  have hd : 0 < p + K * (1 - p) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hK) (sub_nonneg.mpr h.left_mem.2)]
  exact ⟨(div_le_iff₀ hd).mpr (by linarith only [h.lower_cross]),
    (le_div_iff₀ (odds_denom_pos hK h.left_mem.1)).mpr (by linarith only [h.upper_cross])⟩

theorem OddsBounds.endpoints {K p q : ℝ} (h : OddsBounds K p q) :
    (p = 0 ↔ q = 0) ∧ (p = 1 ↔ q = 1) := by
  constructor
  · constructor
    · rintro rfl
      exact le_antisymm (by simpa using h.upper_cross) h.right_mem.1
    · rintro rfl
      exact le_antisymm (by simpa using h.lower_cross) h.left_mem.1
  · constructor
    · rintro rfl
      have e : 1 - q ≤ 0 := by simpa using h.lower_cross
      exact le_antisymm h.right_mem.2 (by linarith)
    · rintro rfl
      have e : 1 - p ≤ 0 := by simpa using h.upper_cross
      exact le_antisymm h.left_mem.2 (by linarith)

theorem OddsBounds.interior_odds {K p q : ℝ} (h : OddsBounds K p q) (hK : 0 < K)
    (hp : p < 1) :
    K⁻¹ * (p / (1 - p)) ≤ q / (1 - q) ∧ q / (1 - q) ≤ K * (p / (1 - p)) := by
  have hq := lt_of_le_of_ne h.right_mem.2
    (fun he => hp.ne (h.endpoints.2.mpr he))
  have hp' := sub_pos.mpr hp
  have hq' := sub_pos.mpr hq
  rw [inv_mul_eq_div, div_le_iff₀ hK, show q / (1 - q) * K = (K * q) / (1 - q) by ring, ← mul_div_assoc]
  exact ⟨(div_le_div_iff₀ hp' hq').mpr (by linarith only [h.lower_cross]),
    (div_le_div_iff₀ hq' hp').mpr (by linarith only [h.upper_cross])⟩

/-- The comparison of normalized window energies for one vector.
Here `g` is total energy, `h` is window energy and `g-h` is complementary energy. -/
theorem complementary_rayleigh_odds {a b g g' h h' : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hg : 0 < g) (hg' : 0 < g')
    (hh : 0 ≤ h) (hc : 0 ≤ g - h)
    (hw : a * h ≤ h' ∧ h' ≤ b * h) (ho : a * (g - h) ≤ g' - h' ∧ g' - h' ≤ b * (g - h)) :
    OddsBounds (b / a) (h / g) (h' / g') := by
  have hK := div_nonneg (ha.le.trans hab) ha.le
  have hh' := (mul_nonneg ha.le hh).trans hw.1
  have hc' := (mul_nonneg ha.le hc).trans ho.1
  have e : 1 - h / g = (g - h) / g := by field_simp
  have e' : 1 - h' / g' = (g' - h') / g' := by field_simp
  refine ⟨⟨div_nonneg hh hg.le, (div_le_one hg).mpr (by linarith)⟩,
    ⟨div_nonneg hh' hg'.le, (div_le_one hg').mpr (by linarith)⟩, ?_, ?_⟩
  · have cross : h' * (g - h) ≤ (b / a) * h * (g' - h') := calc
      _ ≤ b * h * (g - h) := mul_le_mul_of_nonneg_right hw.2 hc
      _ = (b / a) * h * (a * (g - h)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left ho.1 (mul_nonneg hK hh)
    rw [e, e']
    calc
      _ = (h' * (g - h)) / (g' * g) := by simp only [div_eq_mul_inv, _root_.mul_inv_rev]; ring
      _ ≤ ((b / a) * h * (g' - h')) / (g' * g) := div_le_div_of_nonneg_right cross (mul_pos hg' hg).le
      _ = _ := by simp only [div_eq_mul_inv, _root_.mul_inv_rev]; ring
  · have cross : h * (g' - h') ≤ (b / a) * h' * (g - h) := calc
      _ ≤ h * (b * (g - h)) := mul_le_mul_of_nonneg_left ho.2 hh
      _ = (b / a) * (a * h) * (g - h) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw.1 hK) hc
    rw [e, e']
    calc
      _ = (h * (g' - h')) / (g * g') := by simp only [div_eq_mul_inv, _root_.mul_inv_rev]; ring
      _ ≤ ((b / a) * h' * (g - h)) / (g * g') := div_le_div_of_nonneg_right cross (mul_pos hg hg').le
      _ = _ := by simp only [div_eq_mul_inv, _root_.mul_inv_rev]; ring

section Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Separate Gram normalization respects the exact decomposition of total energy. -/
theorem compression_complement {G : Mat ι} (hg : G.PosDef) (H : Mat ι) :
    compression hg (G - H) = 1 - compression hg H := by
  unfold compression
  rw [mul_sub, sub_mul, show (frame hg : Mat ι)ᴴ * G * (frame hg : Mat ι) = 1 from
    (exists_frame hg).choose_spec]

private theorem odds_upper_mono {K p t : ℝ} (hK : 1 ≤ K)
    (hp : 0 ≤ p) (ht : 0 ≤ t) (hpt : p ≤ t) :
    K * p / (1 - p + K * p) ≤ K * t / (1 - t + K * t) := by
  apply (div_le_div_iff₀ (odds_denom_pos hK hp) (odds_denom_pos hK ht)).mpr
  nlinarith only [mul_nonneg (zero_le_one.trans hK) (sub_nonneg.mpr hpt)]

private theorem eigen_odds_upper {G G' H H' : Mat ι} (hg : G.PosDef) (hg' : G'.PosDef)
    (hh : H.PosSemidef) (hh' : H'.PosSemidef) {K : ℝ} (hK : 1 ≤ K)
    (hr : ∀ z ≠ 0, OddsBounds K (hermForm H z / hermForm G z)
      (hermForm H' z / hermForm G' z)) (j : Fin (Fintype.card ι)) :
    let p := (compression_pos hg hh).isHermitian.eigenvalues₀ j
    (compression_pos hg' hh').isHermitian.eigenvalues₀ j ≤ K * p / (1 - p + K * p) := by
  intro p
  have hp : 0 ≤ p := by
    simpa only [p, eigenvalues_eigEquiv] using
      (compression_pos hg hh).eigenvalues_nonneg (eigEquiv (n := ι) j)
  apply compression_eigen_le_of_threshold hg hg' hh hh' j
  intro z hz hsup
  apply (lt_div_iff₀ (hg.re_dotProduct_pos hz)).mp
  by_contra! hle
  have h := hr z hz
  exact (not_lt_of_ge ((h.interval hK).2.trans (odds_upper_mono hK h.left_mem.1 hp hle)))
    ((lt_div_iff₀ (hg'.re_dotProduct_pos hz)).mpr hsup)

/-- Ordered spectra inherit the odds bounds for every common coefficient
direction, including repeated eigenvalues and the empty dictionary. -/
theorem compression_eigen_odds {G G' H H' : Mat ι} (hg : G.PosDef) (hg' : G'.PosDef)
    (hh : H.PosSemidef) (hh' : H'.PosSemidef) (hc : (G - H).PosSemidef)
    (hc' : (G' - H').PosSemidef) {K : ℝ} (hK : 1 ≤ K)
    (hr : ∀ z ≠ 0, OddsBounds K (hermForm H z / hermForm G z)
      (hermForm H' z / hermForm G' z)) (j : Fin (Fintype.card ι)) :
    OddsBounds K ((compression_pos hg hh).isHermitian.eigenvalues₀ j)
      ((compression_pos hg' hh').isHermitian.eigenvalues₀ j) := by
  let p := (compression_pos hg hh).isHermitian.eigenvalues₀ j
  let q := (compression_pos hg' hh').isHermitian.eigenvalues₀ j
  have hm : p ∈ Set.Icc (0 : ℝ) 1 := by
    simpa only [p, eigenvalues_eigEquiv] using (compression_pos hg hh).complex_eigenvalues_mem_Icc
      ((compression_complement hg H) ▸ compression_pos hg hc) (eigEquiv (n := ι) j)
  have hm' : q ∈ Set.Icc (0 : ℝ) 1 := by
    simpa only [q, eigenvalues_eigEquiv] using (compression_pos hg' hh').complex_eigenvalues_mem_Icc
      ((compression_complement hg' H') ▸ compression_pos hg' hc') (eigEquiv (n := ι) j)
  have u : q * (1 - p + K * p) ≤ K * p := (le_div_iff₀ (odds_denom_pos hK hm.1)).mp
    (eigen_odds_upper hg hg' hh hh' hK hr j)
  have l : p * (1 - q + K * q) ≤ K * q := (le_div_iff₀ (odds_denom_pos hK hm'.1)).mp
    (eigen_odds_upper hg' hg hh' hh hK (fun z hz => (hr z hz).symm) j)
  exact ⟨hm, hm', by linarith only [u], by linarith only [l]⟩

/-- A subspace-level substitute for a pointwise flat multiplier. The same
positive scale approximates both forms, uniformly over coefficient vectors.
The error is relative to each uncorrected window or complementary energy. -/
theorem compression_eigen_odds_of_relative_energy {G G' H H' : Mat ι}
    (hg : G.PosDef) (hg' : G'.PosDef) (hh : H.PosSemidef) (hh' : H'.PosSemidef)
    (hc : (G - H).PosSemidef) (hc' : (G' - H').PosSemidef)
    {c ε : ℝ} (hscale : 0 < c) (hε : 0 ≤ ε) (hε' : ε < 1)
    (hw : ∀ z, |hermForm H' z - c * hermForm H z| ≤ ε * c * hermForm H z)
    (ho : ∀ z, |hermForm (G' - H') z - c * hermForm (G - H) z| ≤ ε * c * hermForm (G - H) z) :
    ∀ j, OddsBounds ((1 + ε) / (1 - ε)) ((compression_pos hg hh).isHermitian.eigenvalues₀ j)
      ((compression_pos hg' hh').isHermitian.eigenvalues₀ j) := by
  have hden := sub_pos.mpr hε'
  have hK : 1 ≤ (1 + ε) / (1 - ε) := (one_le_div hden).mpr (by linarith)
  apply compression_eigen_odds hg hg' hh hh' hc hc' hK
  intro z hz
  have hi := abs_le.mp (hw z)
  have hraw := ho z
  simp only [hermForm_sub] at hraw
  have hj := abs_le.mp hraw
  have e : (1 + ε) / (1 - ε) = (c * (1 + ε)) / (c * (1 - ε)) := by field_simp
  rw [e]
  apply complementary_rayleigh_odds (g := hermForm G z) (g' := hermForm G' z)
    (h := hermForm H z) (h' := hermForm H' z) (mul_pos hscale hden)
    (mul_le_mul_of_nonneg_left (by linarith : 1 - ε ≤ 1 + ε) hscale.le)
    (hg.re_dotProduct_pos hz) (hg'.re_dotProduct_pos hz)
    (hermForm_nonneg_of_posSemidef hh z)
    (by simpa only [hermForm_sub] using hermForm_nonneg_of_posSemidef hc z)
  · exact ⟨by linarith only [hi.1], by linarith only [hi.2]⟩
  · exact ⟨by linarith only [hj.1], by linarith only [hj.2]⟩

end Matrix
end RiemannResearch.WindowComparison
