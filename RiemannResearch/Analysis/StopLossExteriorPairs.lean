import RiemannResearch.Analysis.StopLossAnalyticDiagonal

/-! # Tied pairs removed by a moving horizontal strip

Every distinct-zero collision is assigned to the retained or the omitted
part. A fixed off-line zero and its reflection eventually appear in the
omitted part of every shrinking strip. This gives an absolute RH test.
-/

noncomputable section
open Filter Set Zeta23
open scoped BigOperators Topology Classical
namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate ActualZeroCollisionCertificate MontgomeryFormFactor

/-- Ordered pairs of distinct roots at equal ordinates touching a marked set. -/
def omittedCollisions (T : ℝ) (E : Set ℂ) : ℕ :=
  ∑ ρ ∈ cutoff T, ∑ σ ∈ cutoff T,
    if ρ ∈ E ∨ σ ∈ E then distinctZeroPairWeight ρ σ else 0

/-- Both underlying roots must be retained. -/
def retainedCollisions (T : ℝ) (E : Set ℂ) : ℕ :=
  ∑ ρ ∈ cutoff T, ∑ σ ∈ cutoff T,
    if ρ ∈ E ∨ σ ∈ E then 0 else distinctZeroPairWeight ρ σ

theorem distinctZeroCollision_eq_retained_add_omitted (T : ℝ) (E : Set ℂ) :
    distinctZeroCollision T = retainedCollisions T E + omittedCollisions T E := by
  rw [distinctZeroCollision_eq_sum_pairWeights, retainedCollisions, omittedCollisions,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ρ _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  split_ifs <;> simp

theorem correctedTieStopLoss_eq_retained_add_omitted {T q : ℝ} (hT : 1 < T)
    (hN : 0 < Ncount 0 T) (hq : 0 < q) (E : Set ℂ) :
    correctedTieStopLoss T q = (retainedCollisions T E : ℝ) + omittedCollisions T E := by
  rw [correctedTieStopLoss_eq hT hN hq, distinctZeroCollision_eq_retained_add_omitted T E,
    Nat.cast_add]

/-- Marking even one member of a reflected pair removes both ordered
orientations, with their full product of analytic multiplicities. -/
theorem reflected_floor_omittedCollisions {T : ℝ} {E : Set ℂ} {ρ : ℂ}
    (hρ : ρ ∈ cutoff T) (hoff : ρ.re ≠ 1 / 2) (he : ρ ∈ E) :
    2 * (zeroMult ρ)^2 ≤ omittedCollisions T E := by
  have hne : ρ ≠ reflect ρ := by
    intro h
    have hh := congrArg Complex.re h
    rw [reflect_re] at hh
    exact hoff (by linarith)
  have hm := zetaSeam.mult_reflect ρ (mem_cutoff.mp hρ).1
  let w := fun z t : ℂ => if z ∈ E ∨ t ∈ E then distinctZeroPairWeight z t else 0
  let row := fun z : ℂ => ∑ t ∈ cutoff T, w z t
  have h1 : (zeroMult ρ)^2 ≤ row ρ := by
    have ha : w ρ (reflect ρ) = (zeroMult ρ)^2 := by
      simp [w, he, distinctZeroPairWeight, reflect_im, hne, hm, pow_two]
    rw [← ha]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (reflect_mem hρ)
  have h2 : (zeroMult ρ)^2 ≤ row (reflect ρ) := by
    have ha : w (reflect ρ) ρ = (zeroMult ρ)^2 := by
      simp [w, he, distinctZeroPairWeight, reflect_im, hne.symm, hm, pow_two]
    rw [← ha]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hρ
  have hsub : ({ρ, reflect ρ} : Finset ℂ) ⊆ cutoff T := by
    intro t ht
    rcases Finset.mem_insert.mp ht with h | h
    · simpa [h] using hρ
    · simpa [Finset.mem_singleton.mp h] using reflect_mem hρ
  calc
    2 * (zeroMult ρ)^2 ≤ row ρ + row (reflect ρ) := by omega
    _ = ∑ z ∈ ({ρ, reflect ρ} : Finset ℂ), row z := (Finset.sum_pair hne).symm
    _ ≤ ∑ z ∈ cutoff T, row z := Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; omega)
    _ = _ := rfl

/-- Roots excluded by a symmetric strip of physical half-width d. -/
def outsideStrip (d : ℝ) : Set ℂ := {z | d < |z.re - 1 / 2|}

/-- Fixed-root floor along any cofinal prefix schedule. No density or moment
hypothesis occurs here. -/
theorem eventually_reflected_floor_outsideStrip {T d : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (hd : Tendsto d atTop (𝓝 0)) {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hpos : 0 < ρ.im) (hoff : ρ.re ≠ 1 / 2) :
    ∀ᶠ j in atTop, 2 * (zeroMult ρ)^2 ≤ omittedCollisions (T j) (outsideStrip (d j)) := by
  have hdist := abs_pos.mpr (sub_ne_zero.mpr hoff)
  filter_upwards [hT.eventually_ge_atTop ρ.im, hd.eventually_lt_const hdist] with j hj he
  exact reflected_floor_omittedCollisions (mem_cutoff.mpr ⟨hz, hpos, hj⟩) hoff he

/-- The sharp integer threshold tests only discarded pairs. It imposes no
simplicity assumption and applies to dyadic cumulative cutoffs as well. -/
theorem frequently_omittedCollisions_lt_two_iff_RH (T d : ℕ → ℝ)
    (hT : Tendsto T atTop atTop) (hd : Tendsto d atTop (𝓝 0)) :
    (∃ᶠ j in atTop, omittedCollisions (T j) (outsideStrip (d j)) < 2) ↔
      RiemannHypothesis := by
  have hcrit := cofinal_fejer_critical_line_iff.symm.trans cofinal_fejer_critical_line_iff_RH
  rw [← hcrit]
  constructor
  · intro hf H ρ hρ
    by_contra hoff
    obtain ⟨hz, hi, _⟩ := mem_cutoff.mp hρ
    obtain ⟨j, hj, hfloor⟩ := (hf.and_eventually
      (eventually_reflected_floor_outsideStrip hT hd hz hi hoff)).exists
    have hm := multiplicity_pos hρ
    have hsq : 1 ≤ (zeroMult ρ)^2 := Nat.succ_le_of_lt (pow_pos hm 2)
    omega
  · intro hall
    apply Filter.Eventually.frequently
    apply Eventually.of_forall
    intro j
    have h1 := (collision_eq_analyticPairCount_iff (T j)).mpr (hall (T j))
    have h2 := collision_eq_analytic_add_distinctZeroCollision (T j)
    have h3 := distinctZeroCollision_eq_retained_add_omitted (T j) (outsideStrip (d j))
    omega

end RiemannResearch.Analysis.PrimeCountingWindow
