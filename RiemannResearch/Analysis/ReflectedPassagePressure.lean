import RiemannResearch.Analysis.ReflectedPassageTilt
import RiemannResearch.Analysis.ReflectedPassageMellinDetector
import RiemannResearch.Analysis.ReflectedPassageGrowth
import RiemannResearch.Analysis.ActualInghamCriticalTilt
import RiemannResearch.Analysis.ActualZeroTailLayerCake
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two temperature regimes for the reflected passage

The mean inferred displacement under exponential tilting vanishes through
the square-root window at the Ingham tangent. For a tilt growing faster
than log N it converges to the maximal horizontal displacement. The two
limits agree precisely under RH. Nothing about the intervening temperatures
is assumed. The open estimate is the stability of this one bounded mean.

The input to the first regime is the repository's actual-zero estimate in
ActualInghamCriticalTilt, based on Chourasiya and Simonič, Theorem 1,
https://arxiv.org/abs/2507.15184. The second regime uses a finite entropy
identity and pointwise visibility of the reflected passage.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate

/-- Derivative of the log partition function, given here by its finite sum. -/
def edgeTiltMean (order : RowOrder) (n : ℕ) (T τ : ℝ) : ℝ :=
  (∑ c : Copies T, Real.exp (τ * passageDisplacement order n c.1.1) *
    passageDisplacement order n c.1.1) / edgePartition order n T τ

theorem edgeTiltMean_nonneg (order : RowOrder) (n : ℕ) (T τ : ℝ) :
    0 ≤ edgeTiltMean order n T τ :=
  div_nonneg (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (Real.exp_pos _).le (passageDisplacement_nonneg _ _ _))
    (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

theorem count_le_edgePartition (order : RowOrder) (n : ℕ) (T : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    (Ncount 0 T : ℝ) ≤ edgePartition order n T τ := by
  calc
    _ = ∑ _c : Copies T, (1 : ℝ) := (edge_copy_sum_one T).symm
    _ ≤ _ := Finset.sum_le_sum fun _ _ =>
      Real.one_le_exp (mul_nonneg hτ (passageDisplacement_nonneg _ _ _))

private theorem edge_eventually_height_le :
    ∀ᶠ T : ℝ in atTop, T ≤ (Ncount 0 T : ℝ) := by
  filter_upwards [eventually_count_ge_log, Real.tendsto_log_atTop.eventually_ge_atTop
    (16 * Real.pi), eventually_gt_atTop (0 : ℝ)] with T hN hl ht
  apply le_trans _ hN
  calc
    T = 1 / (16 * Real.pi) * T * (16 * Real.pi) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

section Ingham

/-- Splitting at b converts an eighth-moment input into first-moment
control. The argument is uniform in the number of rows. -/
theorem edgeTiltMean_le_eighth (order : RowOrder) {n : ℕ} (hn : 0 < n)
    {T τ b : ℝ} (ht : 0 < T) (hN : T ≤ (Ncount 0 T : ℝ)) (hτ : 0 ≤ τ) (hb : 0 < b) :
    edgeTiltMean order n T τ ≤ b +
      ((∑ c : Copies T, copyDisplacement T c ^ 8 *
        Real.exp (τ * copyDisplacement T c)) / T) / b ^ 7 := by
  let x (c : Copies T) := copyDisplacement T c
  let d (c : Copies T) := passageDisplacement order n c.1.1
  let w (c : Copies T) := Real.exp (τ * d c)
  let A := ∑ c : Copies T, x c ^ 8 * Real.exp (τ * x c)
  let Z := edgePartition order n T τ
  have hZ : T ≤ Z := hN.trans (count_le_edgePartition order n T hτ)
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => by positivity
  have hpt (c : Copies T) : w c * d c ≤ w c * b + x c ^ 8 * Real.exp (τ * x c) / b ^ 7 := by
    have hw : 0 < w c := Real.exp_pos _
    by_cases h : d c ≤ b
    · exact (mul_le_mul_of_nonneg_left h hw.le).trans (le_add_of_nonneg_right (by positivity))
    have hd : d c ≤ x c := passageDisplacement_le order hn c.1.1
    have hx : 0 ≤ x c := (passageDisplacement_nonneg order n c.1.1).trans hd
    have hp : d c * b^7 ≤ x c^8 := by
      calc
        _ ≤ x c * x c^7 := mul_le_mul hd
          (pow_le_pow_left₀ hb.le ((le_of_not_ge h).trans hd) _) (by positivity) hx
        _ = _ := by ring
    apply le_add_of_nonneg_of_le (by positivity)
    apply (le_div_iff₀ (by positivity : 0 < b^7)).mpr
    rw [mul_assoc, mul_comm (w c)]
    exact mul_le_mul hp (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd hτ)) hw.le
      (by positivity)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun c _ => hpt c)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div] at hs
  change (∑ c, w c * d c) / Z ≤ b + (A / T) / b^7
  apply (div_le_iff₀ (ht.trans_le hZ)).mpr
  apply hs.trans
  change Z * b + A / b^7 ≤ (b + A / T / b^7) * Z
  rw [add_mul, mul_comm b, div_mul_eq_mul_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    ((div_le_iff₀ (ht.trans_le hZ)).mp (div_le_div_of_nonneg_left hA ht hZ)) (by positivity))

/-- Vanishing of the first moment on the full square-root-width window
including fixed positive shifts above the Ingham slope. -/
theorem edgeTiltMean_ingham (order : RowOrder) {n : ℝ → ℕ}
    (hn : ∀ᶠ T in atTop, 0 < n T) (v : ℝ → ℝ) (r : ℝ)
    (hv : ∀ᶠ T : ℝ in atTop, 0 ≤ v T ∧ v T ≤ (4 / 3) * Real.log T + r * Real.sqrt (Real.log T)) :
    Tendsto (fun T => edgeTiltMean order (n T) T (v T)) atTop (𝓝 0) := by
  have h8 := tendsto_tilted_moment_at_ingham_tangent 7 le_rfl v r hv
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun T => ha.trans_le (edgeTiltMean_nonneg order (n T) T (v T))
  · intro a ha
    have hb : 0 < a/2 := half_pos ha
    have hlim := h8.div_const ((a/2)^7)
    rw [zero_div] at hlim
    filter_upwards [edge_eventually_height_le, hn, hv, eventually_gt_atTop (0 : ℝ),
      hlim.eventually (gt_mem_nhds hb)] with T hN hi hvT ht hs
    exact (edgeTiltMean_le_eighth order hi ht hN hvT.1 hb).trans_lt
      ((add_lt_add_right hs (a/2)).trans_eq (add_halves a))

/-- All real orders at least one, including 2 + ε, with the same tilt. -/
theorem edgeTiltMoment_ingham (order : RowOrder) {n : ℝ → ℕ}
    (hn : ∀ᶠ T in atTop, 0 < n T) (v : ℝ → ℝ) (r : ℝ)
    (hv : ∀ᶠ T : ℝ in atTop, 0 ≤ v T ∧ v T ≤ (4 / 3) * Real.log T + r * Real.sqrt (Real.log T))
    {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun T => (∑ c : Copies T, Real.exp (v T * passageDisplacement order (n T) c.1.1) *
      passageDisplacement order (n T) c.1.1 ^ p) / edgePartition order (n T) T (v T))
      atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (edgeTiltMean_ingham order hn v r hv)
  · exact Eventually.of_forall fun T => div_nonneg
      (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le
        (Real.rpow_nonneg (passageDisplacement_nonneg _ _ _) _))
      (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  filter_upwards [hn] with T hi
  apply div_le_div_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  apply Finset.sum_le_sum
  intro c _
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  let d := passageDisplacement order (n T) c.1.1
  have h0 : 0 ≤ d := passageDisplacement_nonneg _ _ _
  have h1 : d ≤ 1 := ((passageDisplacement_le order hi _).trans
    (displacement_lt_half c.1.2).le).trans (by norm_num)
  change d ^ p ≤ d
  rcases h0.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (zero_lt_one.trans_le hp).ne']
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge h h1 hp

end Ingham

section Entropy

/-- The sum of the nonnegative remainders in the supporting-line
inequality for exp. Division by the partition gives relative entropy
with respect to uniform counting on the same occurrence labels. -/
def edgeEntropySlack (order : RowOrder) (n : ℕ) (T τ : ℝ) : ℝ :=
  let Z := edgePartition order n T τ
  let N : ℝ := Ncount 0 T
  ∑ c : Copies T, (Z / N - Real.exp (τ * passageDisplacement order n c.1.1) *
    ((Real.log Z - Real.log N) - τ * passageDisplacement order n c.1.1 + 1))

theorem edgeEntropySlack_nonneg (order : RowOrder) (n : ℕ) {T τ : ℝ}
    (hN : 0 < Ncount 0 T) (hτ : 0 ≤ τ) : 0 ≤ edgeEntropySlack order n T τ := by
  let Z := edgePartition order n T τ
  let N : ℝ := Ncount 0 T
  have hN' : 0 < N := Nat.cast_pos.mpr hN
  have hZ : 0 < Z := hN'.trans_le (count_le_edgePartition order n T hτ)
  apply Finset.sum_nonneg
  intro c _
  let x := τ * passageDisplacement order n c.1.1
  apply sub_nonneg.mpr
  change Real.exp x * (Real.log Z - Real.log N - x + 1) ≤ Z / N
  apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos x).le).trans_eq
  rw [← Real.exp_add, show x + (Real.log Z - Real.log N - x) = Real.log Z - Real.log N by ring,
    Real.exp_sub, Real.exp_log hZ, Real.exp_log hN']

private theorem entropy_sum {ι : Type*} [Fintype ι] (d : ι → ℝ) (q L τ : ℝ) :
    (∑ i, (q - Real.exp (τ * d i) * (L - τ * d i + 1))) =
      (Fintype.card ι : ℝ) * q - ((L + 1) * (∑ i, Real.exp (τ * d i)) -
        τ * (∑ i, Real.exp (τ * d i) * d i)) := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply congrArg (fun y : ℝ => (Fintype.card ι : ℝ) * q - y)
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Exact pressure identity before dropping the entropy remainder. -/
theorem edgeTiltMean_entropy (order : RowOrder) (n : ℕ) {T τ : ℝ}
    (hN : 0 < Ncount 0 T) (hτ : 0 ≤ τ) :
    τ * edgeTiltMean order n T τ =
      Real.log (edgePartition order n T τ) - Real.log (Ncount 0 T) +
      edgeEntropySlack order n T τ / edgePartition order n T τ := by
  let Z := edgePartition order n T τ
  let N : ℝ := Ncount 0 T
  let L := Real.log Z - Real.log N
  let d (c : Copies T) := passageDisplacement order n c.1.1
  let A := ∑ c, Real.exp (τ * d c) * d c
  have hN' : 0 < N := Nat.cast_pos.mpr hN
  have hZ : 0 < Z := hN'.trans_le (count_le_edgePartition order n T hτ)
  have hs : edgeEntropySlack order n T τ = N * (Z / N) - ((L+1)*Z - τ*A) := by
    have h := entropy_sum d (Z/N) L τ
    rw [card_copies] at h
    exact h
  rw [hs]
  change τ * (A/Z) = L + (N * (Z/N) - ((L+1)*Z - τ*A)) / Z
  field_simp
  ring

/-- A fixed occurrence gives a lower bound for the mean after paying
the log-cardinality cost. -/
theorem edgeTiltMean_anchor (order : RowOrder) (n : ℕ) {T τ : ℝ}
    (hN : 0 < Ncount 0 T) (hτ : 0 ≤ τ) {ρ : ℂ} (hρ : ρ ∈ ActualZeroOrdinate.cutoff T) :
    τ * passageDisplacement order n ρ - Real.log (Ncount 0 T) ≤
      τ * edgeTiltMean order n T τ := by
  have hm := edgePartition_ge_weight order n τ hρ
  have hl := Real.log_le_log (Real.exp_pos _) hm
  rw [Real.log_exp] at hl
  rw [edgeTiltMean_entropy order n hN hτ]
  exact (sub_le_sub hl le_rfl).trans (le_add_of_nonneg_right (div_nonneg
    (edgeEntropySlack_nonneg order n hN hτ) ((Real.exp_pos _).le.trans hm)))

theorem edgeTiltMean_le_maximal (order : RowOrder) {n : ℕ} (hn : 0 < n)
    {T τ : ℝ} (hN : 0 < Ncount 0 T) (hτ : 0 ≤ τ) :
    edgeTiltMean order n T τ ≤ maximalDisplacement := by
  have hZ := (Nat.cast_pos.mpr hN : (0:ℝ) < Ncount 0 T).trans_le
    (count_le_edgePartition order n T hτ)
  apply (div_le_iff₀ hZ).mpr
  rw [mul_comm, edgePartition, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro c _
  exact mul_le_mul_of_nonneg_left ((passageDisplacement_le order hn _).trans
    (displacement_le_maximal c.1.2)) (Real.exp_pos _).le

/-- Diverging temperature multiplier recovers the exact supremum,
whether or not a zero attains it. -/
theorem edgeTiltMean_maximal (order : RowOrder) {n : ℝ → ℕ} (hn : Tendsto n atTop atTop)
    {u : ℝ → ℝ} (hu : Tendsto u atTop atTop) :
    Tendsto (fun T => edgeTiltMean order (n T) T (u T * Real.log (Ncount 0 T)))
      atTop (𝓝 maximalDisplacement) := by
  have hc : ∀ᶠ T : ℝ in atTop, 1 < (Ncount 0 T : ℝ) := by
    filter_upwards [eventually_gt_atTop (1:ℝ), edge_eventually_height_le] with T h hN
    exact h.trans_le hN
  apply tendsto_order.mpr
  constructor
  · intro b hb
    by_cases hb0 : 0 ≤ b
    · obtain ⟨H,ρ,hρ,hd⟩ : ∃ H : ℝ, ∃ ρ ∈ ActualZeroOrdinate.cutoff H, b < |ρ.re-1/2| := by
        by_contra! hall
        apply hb.not_ge
        apply csSup_le (show positiveDisplacements.Nonempty from ⟨0,Or.inl rfl⟩)
        rintro _ (rfl | ⟨H,ρ,hρ,rfl⟩)
        · exact hb0
        · exact hall H ρ hρ
      obtain ⟨hz,hγ,hH⟩ := mem_cutoff.mp hρ
      have hl := ((passageDisplacement_tendsto order ρ hγ).comp hn).sub
        (hu.const_div_atTop (1:ℝ))
      rw [sub_zero] at hl
      filter_upwards [hl.eventually (Ioi_mem_nhds hd), hu.eventually_gt_atTop 0,
        eventually_count_pos, hc, eventually_ge_atTop H] with T hread huT hN hcT ht
      have hp := Real.log_pos hcT
      have hτ := mul_pos huT hp
      have hρT : ρ ∈ ActualZeroOrdinate.cutoff T := mem_cutoff.mpr ⟨hz,hγ,hH.trans ht⟩
      apply lt_of_lt_of_le (show b < passageDisplacement order (n T) ρ - 1/u T from hread)
      apply (mul_le_mul_iff_right₀ hτ).mp
      rw [mul_sub, show u T * Real.log (Ncount 0 T) * (1/u T) = Real.log (Ncount 0 T) by
        field_simp]
      exact edgeTiltMean_anchor order (n T) hN hτ.le hρT
    · exact Eventually.of_forall fun T => (lt_of_not_ge hb0).trans_le
        (edgeTiltMean_nonneg order (n T) T (u T * Real.log (Ncount 0 T)))
  · intro b hb
    filter_upwards [hn.eventually_gt_atTop 0, hu.eventually_gt_atTop 0,
      eventually_count_pos, hc] with T hi huT hN hcT
    exact (edgeTiltMean_le_maximal order hi hN (mul_pos huT (Real.log_pos hcT)).le).trans_lt hb

end Entropy

/-- A comparison of two bounded means on the same actual passage array.
The high-tilt stability condition on the left remains open. -/
theorem edgeTiltMean_gap_iff_RH (order : RowOrder) {n : ℝ → ℕ} (hn : Tendsto n atTop atTop)
    {u : ℝ → ℝ} (hu : Tendsto u atTop atTop) (v : ℝ → ℝ) (r : ℝ)
    (hv : ∀ᶠ T : ℝ in atTop, 0 ≤ v T ∧ v T ≤ (4 / 3) * Real.log T + r * Real.sqrt (Real.log T)) :
    Tendsto (fun T => edgeTiltMean order (n T) T (u T * Real.log (Ncount 0 T)) -
      edgeTiltMean order (n T) T (v T)) atTop (𝓝 0) ↔ RiemannHypothesis := by
  have h := (edgeTiltMean_maximal order hn hu).sub
    (edgeTiltMean_ingham order (hn.eventually_gt_atTop 0) v r hv)
  rw [sub_zero] at h
  rw [← maximalDisplacement_eq_zero_iff_RH]
  exact ⟨fun hz => tendsto_nhds_unique h hz, fun hz => by rwa [hz] at h⟩

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
