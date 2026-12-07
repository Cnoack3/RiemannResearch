import RiemannResearch.Analysis.GeometricCharacterMellin

/-!
# Aliased mass of the actual centered Mellin rows

Geometric spacing h identifies frequencies separated by 1/h on the circle.
At fixed spacing the pointwise diagonal on two such copies satisfies an exact
identity at every rank. As spacing tends to zero, the total energy of all
other copies of a fixed physical interval tends to zero. The latter assertion
uses the actual full-line L² bound and requires no circle universality input.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology
namespace RiemannResearch.ImprimitiveEuler.GeometricMellin
open RiemannResearch.WindowComparison

private theorem circle_phase_period (h x : ℝ) (hh : h ≠ 0) :
    phase h (x + 1 / h) = phase h x := by
  unfold phase
  have he : (((2 * Real.pi * h * (x + 1 / h) : ℝ) : ℂ) * Complex.I) =
      ((2 * Real.pi * h * x : ℝ) : ℂ) * Complex.I + (2 * (Real.pi : ℂ)) * Complex.I := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hh]
  rw [he, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Gauge-stripped diagonals on aliased frequencies share the very same
circle kernel, even for a finite frame or a singular synthesis matrix. -/
theorem alias_diagonal_exact {n M : ℕ} (χ : DirichletCharacter ℂ M) (J : Mat (Fin n))
    (b h l x : ℝ) (hh : h ≠ 0) :
    ((‖envelope χ l x‖ ^ 2 : ℝ) : ℂ) *
      normalizedPhysical χ J b h l (x + 1 / h) (x + 1 / h) =
    ((‖envelope χ l (x + 1 / h)‖ ^ 2 : ℝ) : ℂ) * normalizedPhysical χ J b h l x x := by
  simp only [normalizedPhysical_eq, normalizedCircle, circle_phase_period h x hh]
  have energy (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
    simpa only [Complex.star_def, Complex.normSq_eq_norm_sq] using (Complex.mul_conj z).symm
  rw [energy, energy]
  ring

/-- Simultaneous unit sine diagonals at a pair of fixed-spacing aliases
require equal magnitudes of the arithmetic envelope at both centers. -/
theorem equal_envelope_of_alias_unit_limits {M : ℕ} (χ : DirichletCharacter ℂ M)
    {n : ℕ → ℕ} (J : (k : ℕ) → Mat (Fin (n k))) (b : ℕ → ℝ) (h l x : ℝ) (hh : h ≠ 0)
    (h₀ : Tendsto (fun k => normalizedPhysical χ (J k) (b k) h l x x) atTop (𝓝 1))
    (h₁ : Tendsto (fun k => normalizedPhysical χ (J k) (b k) h l (x + 1 / h) (x + 1 / h))
      atTop (𝓝 1)) :
    ‖envelope χ l x‖ ^ 2 = ‖envelope χ l (x + 1 / h)‖ ^ 2 := by
  have ha := h₁.const_mul (((‖envelope χ l x‖ ^ 2 : ℝ) : ℂ))
  have hb := h₀.const_mul (((‖envelope χ l (x + 1 / h)‖ ^ 2 : ℝ) : ℂ))
  have hc := ha.congr (fun k => alias_diagonal_exact χ (J k) (b k) h l x hh)
  have he := tendsto_nhds_unique hc hb
  exact_mod_cast (by simpa only [mul_one] using he :
    ((‖envelope χ l x‖ ^ 2 : ℝ) : ℂ) = ((‖envelope χ l (x + 1 / h)‖ ^ 2 : ℝ) : ℂ))

private def translatedInterval (x₀ R P : ℝ) (j : {k : ℤ // k ≠ 0}) : Set ℝ :=
  Ioc (x₀ - R + (j.val : ℝ) * P) (x₀ + R + (j.val : ℝ) * P)

/-- Sum of the mean-square integrals on all other physical copies of the same window. -/
def aliasWindowEnergy (F : ℝ → ℂ) (x₀ R P : ℝ) : ℝ :=
  ∑' j : {k : ℤ // k ≠ 0}, ∫ x in Ioc (x₀ - R) (x₀ + R), ‖F (x + (j.val : ℝ) * P)‖ ^ 2

private theorem aliases_disjoint {x₀ R P : ℝ} (hp : 0 < P) (hw : 2 * R ≤ P) :
    Pairwise (fun i j => Disjoint (translatedInterval x₀ R P i) (translatedInterval x₀ R P j)) := by
  have ordered (i j : {k : ℤ // k ≠ 0}) (hij : i.val < j.val) :
      Disjoint (translatedInterval x₀ R P i) (translatedInterval x₀ R P j) := by
    apply Ioc_disjoint_Ioc_of_le
    have hij' : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast (show i.val + 1 ≤ j.val by omega)
    linarith only [mul_le_mul_of_nonneg_right hij' hp.le, hw]
  intro i j hij
  rcases lt_or_gt_of_ne (fun h : i.val = j.val => hij (Subtype.ext h)) with h | h
  · exact ordered i j h
  · exact (ordered j i h).symm

private theorem window_shift (F : ℝ → ℂ) (x₀ R P : ℝ) (hR : 0 ≤ R)
    (j : {k : ℤ // k ≠ 0}) :
    (∫ x in Ioc (x₀ - R) (x₀ + R), ‖F (x + (j.val : ℝ) * P)‖ ^ 2) =
      ∫ x in translatedInterval x₀ R P j, ‖F x‖ ^ 2 := by
  let g := fun x : ℝ => ‖F x‖ ^ 2
  change (∫ x in Ioc (x₀ - R) (x₀ + R), g (x + (j.val : ℝ) * P)) =
    ∫ x in Ioc (x₀ - R + (j.val : ℝ) * P) (x₀ + R + (j.val : ℝ) * P), g x
  rw [← intervalIntegral.integral_of_le (by linarith : x₀ - R ≤ x₀ + R),
    ← intervalIntegral.integral_of_le (by
      linarith : x₀ - R + (j.val : ℝ) * P ≤ x₀ + R + (j.val : ℝ) * P),
    intervalIntegral.integral_comp_add_right]

private theorem alias_energy_eq_union {F : ℝ → ℂ} (hF : MemLp F 2 volume) (x₀ R P : ℝ)
    (hR : 0 ≤ R) (hp : 0 < P) (hw : 2 * R ≤ P) :
    aliasWindowEnergy F x₀ R P =
      ∫ x in ⋃ j : {k : ℤ // k ≠ 0}, translatedInterval x₀ R P j, ‖F x‖ ^ 2 := by
  have hi : Integrable (fun x => ‖F x‖ ^ 2) volume := (memLp_two_iff_integrable_sq_norm hF.1).mp hF
  have hu : (∫ x in ⋃ j : {k : ℤ // k ≠ 0}, translatedInterval x₀ R P j, ‖F x‖ ^ 2) =
      ∑' j : {k : ℤ // k ≠ 0}, ∫ x in translatedInterval x₀ R P j, ‖F x‖ ^ 2 :=
    integral_iUnion (fun j => (show MeasurableSet (translatedInterval x₀ R P j) from
      measurableSet_Ioc)) (aliases_disjoint (x₀ := x₀) hp hw) hi.integrableOn
  exact (tsum_congr (window_shift F x₀ R P hR)).trans hu.symm

private theorem point_escapes {x₀ R P x : ℝ} (hR : 0 ≤ R) (hp : |x - x₀| + R < P) :
    x ∉ ⋃ j : {k : ℤ // k ≠ 0}, translatedInterval x₀ R P j := by
  intro hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  change x₀ - R + (j.val : ℝ) * P < x ∧ x ≤ x₀ + R + (j.val : ℝ) * P at hj
  have hpos : 0 ≤ P := by linarith only [abs_nonneg (x - x₀), hR, hp]
  rcases lt_or_gt_of_ne j.property with h | h
  · have hh : (j.val : ℝ) ≤ -1 := by exact_mod_cast (show j.val ≤ -1 by omega)
    linarith only [mul_le_mul_of_nonneg_right hh hpos, hj.2, hp, neg_le_abs (x - x₀)]
  · have hh : (1 : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ j.val by omega)
    linarith only [mul_le_mul_of_nonneg_right hh hpos, hj.1, hp, le_abs_self (x - x₀)]

/-- All outlying copies together lose their energy on every fixed physical
interval when the frequency period goes to infinity. -/
theorem aliasWindowEnergy_tendsto {F : ℝ → ℂ} (hF : MemLp F 2 volume) (x₀ R : ℝ)
    (hR : 0 ≤ R) {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) :
    Tendsto (fun k => aliasWindowEnergy F x₀ R (P k)) atTop (𝓝 0) := by
  let g := fun x : ℝ => ‖F x‖ ^ 2
  let U := fun k : ℕ => ⋃ j : {p : ℤ // p ≠ 0}, translatedInterval x₀ R (P k) j
  have hU (k : ℕ) : MeasurableSet (U k) := MeasurableSet.iUnion fun _ => measurableSet_Ioc
  have hg : Integrable g volume := (memLp_two_iff_integrable_sq_norm hF.1).mp hF
  have hd := tendsto_integral_of_dominated_convergence (μ := volume)
    (F := fun k => (U k).indicator g) (f := fun _ => (0 : ℝ)) g
    (fun k => (hg.indicator (hU k)).aestronglyMeasurable) hg
    (fun k => Eventually.of_forall fun x => by
      by_cases hx : x ∈ U k
      · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ g x from sq_nonneg _)]
      · rw [indicator_of_notMem hx, norm_zero]
        exact sq_nonneg _)
    (Eventually.of_forall fun x => tendsto_const_nhds.congr'
      ((hP.eventually_gt_atTop (|x - x₀| + R)).mono fun k hk =>
        (indicator_of_notMem (point_escapes hR hk) g).symm))
  simp only [integral_zero] at hd
  apply hd.congr'
  filter_upwards [hP.eventually_gt_atTop 0, hP.eventually_ge_atTop (2 * R)] with k hp hw
  rw [integral_indicator (hU k)]
  exact (alias_energy_eq_union hF x₀ R (P k) hR hp hw).symm

theorem actual_envelope_alias_energy {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    (l x₀ R : ℝ) (hR : 0 ≤ R) {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) :
    Tendsto (fun k => aliasWindowEnergy (envelope χ l) x₀ R (P k)) atTop (𝓝 0) :=
  aliasWindowEnergy_tendsto (pairedAngular_memLp χ zero_lt_one (Real.exp_pos l) _ _) x₀ R hR hP

/-- The physical copy accounts for asymptotically all the integrated circle
mass on any fixed interval carrying positive energy of the actual character. -/
theorem actual_envelope_mass_fraction {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    (l x₀ R : ℝ) (hR : 0 ≤ R) {P : ℕ → ℝ} (hP : Tendsto P atTop atTop)
    (hpos : 0 < ∫ x in Ioc (x₀ - R) (x₀ + R), ‖envelope χ l x‖ ^ 2) :
    let base := ∫ x in Ioc (x₀ - R) (x₀ + R), ‖envelope χ l x‖ ^ 2
    Tendsto (fun k => base / (base + aliasWindowEnergy (envelope χ l) x₀ R (P k)))
      atTop (𝓝 1) := by
  dsimp only
  have h := (actual_envelope_alias_energy χ l x₀ R hR hP).const_add
    (∫ x in Ioc (x₀ - R) (x₀ + R), ‖envelope χ l x‖ ^ 2)
  rw [add_zero] at h
  let base := ∫ x in Ioc (x₀ - R) (x₀ + R), ‖envelope χ l x‖ ^ 2
  have hc : Tendsto (fun _ : ℕ => base) atTop (𝓝 base) := tendsto_const_nhds
  have hfrac := hc.div h hpos.ne'
  change Tendsto (fun k => base / (base + aliasWindowEnergy (envelope χ l) x₀ R (P k)))
    atTop (𝓝 1)
  rw [← (show base / base = 1 from div_self hpos.ne')]
  exact hfrac.congr fun k => by simp only [Pi.div_apply, base]

/-- The genuine integer geometric grids have frequency periods at least a,
so their off-copy mass satisfies the preceding limit. -/
theorem integer_grid_alias_energy {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    (l x₀ R : ℝ) (hR : 0 ≤ R) {a : ℕ → ℕ} (ha : Tendsto a atTop atTop) :
    Tendsto (fun k => aliasWindowEnergy (envelope χ l) x₀ R
      (1 / Real.log (1 + 1 / (a k : ℝ)))) atTop (𝓝 0) := by
  apply actual_envelope_alias_energy χ l x₀ R hR
  apply tendsto_atTop.mpr
  intro b
  have hc : Tendsto (fun k => (a k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ha
  filter_upwards [hc.eventually_ge_atTop b, hc.eventually_gt_atTop 0] with k hb hk
  have hu : 0 < 1 / (a k : ℝ) := one_div_pos.mpr hk
  have hl := Real.log_pos (show 1 < 1 + 1 / (a k : ℝ) by linarith)
  apply hb.trans ((le_div_iff₀ hl).mpr ?_)
  have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (a k : ℝ) by linarith)
  have h := mul_le_mul_of_nonneg_left
    (show Real.log (1 + 1 / (a k : ℝ)) ≤ 1 / (a k : ℝ) by linarith only [hlog]) hk.le
  simpa only [one_div, mul_inv_cancel₀ hk.ne'] using h

private theorem first_copy_le_total {F : ℝ → ℂ} (hF : MemLp F 2 volume)
    (x₀ R P : ℝ) (hR : 0 ≤ R) (hp : 0 < P) (hw : 2 * R ≤ P) :
    (∫ x in Ioc (x₀ - R) (x₀ + R), ‖F (x + P)‖ ^ 2) ≤ aliasWindowEnergy F x₀ R P := by
  let j : {k : ℤ // k ≠ 0} := ⟨1, by decide⟩
  have he := window_shift F x₀ R P hR j
  simp only [j, Int.cast_one, one_mul] at he
  rw [he, alias_energy_eq_union hF x₀ R P hR hp hw]
  apply setIntegral_mono_set ((memLp_two_iff_integrable_sq_norm hF.1).mp hF).integrableOn
    (Eventually.of_forall fun _ => sq_nonneg _)
  exact Eventually.of_forall fun _ hx => mem_iUnion.mpr ⟨j, hx⟩

/-- Even with arbitrary finite synthesis matrices, at one fixed positive
spacing a single rank sequence cannot have unit diagonal at every real center.
The hypotheses of a moving-center sine limit have different quantifiers. -/
theorem no_everywhere_unit_diagonal_at_fixed_spacing {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) {n : ℕ → ℕ} (J : (k : ℕ) → Mat (Fin (n k)))
    (b : ℕ → ℝ) (h l : ℝ) (hh : 0 < h) :
    ¬ ∀ x : ℝ, Tendsto (fun k => normalizedPhysical χ (J k) (b k) h l x x) atTop (𝓝 1) := by
  intro hall
  let g := fun x : ℝ => ‖envelope χ l x‖ ^ 2
  let A := ∫ x in Ioc (-1 : ℝ) 1, g x
  have hzero : envelope χ l 0 ≠ 0 := by
    intro hz
    have he : Tendsto (fun k => normalizedPhysical χ (J k) (b k) h l 0 0) atTop (𝓝 0) := by
      apply tendsto_const_nhds.congr
      intro k
      simp [normalizedPhysical_eq, hz]
    exact one_ne_zero (tendsto_nhds_unique (hall 0) he)
  have hA : 0 < A := by
    dsimp only [A]
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hc : Continuous (envelope χ l) :=
      continuous_iff_continuousAt.mpr (envelope_continuousAt χ l)
    exact intervalIntegral.integral_pos (by norm_num) (hc.norm.pow 2).continuousOn
      (fun _ _ => sq_nonneg _) ⟨0, by constructor <;> norm_num, pow_pos (norm_pos_iff.mpr hzero) 2⟩
  have per : Function.Periodic g (1 / h) := fun x =>
    (equal_envelope_of_alias_unit_limits χ J b h l x hh.ne' (hall x) (hall (x + 1 / h))).symm
  let P := fun k : ℕ => (k : ℝ) * (1 / h)
  have hp : Tendsto P atTop atTop := by
    apply tendsto_atTop.mpr
    intro B
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (B / (1 / h))]
      with k hk
    exact (div_le_iff₀ (one_div_pos.mpr hh)).mp hk
  have hz := (actual_envelope_alias_energy χ l 0 1 zero_le_one hp).eventually_lt_const hA
  obtain ⟨k, hk, hw⟩ := (hz.and (hp.eventually_ge_atTop 2)).exists
  have hu := first_copy_le_total (F := envelope χ l)
    (pairedAngular_memLp χ zero_lt_one (Real.exp_pos l) _ _) 0 1 (P k) zero_le_one
    (by linarith) (by linarith)
  have same : (∫ x in Ioc (-1 : ℝ) 1, g (x + P k)) = A := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x _
    simpa only [P, nsmul_eq_mul] using (per.nsmul k) x
  norm_num only [zero_sub, zero_add] at hu
  change (∫ x in Ioc (-1 : ℝ) 1, g (x + P k)) ≤ _ at hu
  rw [same] at hu
  exact (not_lt_of_ge hu) hk

#print axioms alias_diagonal_exact
#print axioms actual_envelope_mass_fraction
#print axioms no_everywhere_unit_diagonal_at_fixed_spacing
end RiemannResearch.ImprimitiveEuler.GeometricMellin
