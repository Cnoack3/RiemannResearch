import RiemannResearch.Analysis.PrimeSampleGrid
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A finite grid of prime-power rows, on RH alone

This is the compact converse of PRIME_MULTIPLICITY.md, §4, for the
untruncated prime-power rows. We use both signs and include the
nearest grid points to the endpoints. This test has no ordinary-prime transfer hypothesis.
Each node still uses absolutely convergent infinite series.
-/

noncomputable section
open Filter Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree
open LiCriterion (NontrivialZero)
open scoped Topology
namespace RiemannResearch.Analysis.PrimeSamplePoisson
open SelbergSharp XiOverlap
open PrimeMultiplicity (row kernel width width_bounds term window)

/-- The order-zero arithmetic sample is exactly the scaled Poisson signal. -/
theorem initial_eq (rh : RiemannHypothesis) {a : ℝ} (ha : 1/2 < a) (t : ℝ) :
    PrimeMultiplicity.prime a t = a * A a t := by
  have h := (stripEquiv rh).hasSum_iff.mpr (PrimeMultiplicity.prime_sum rh ha t)
  refine h.unique ?_
  refine ((line_xi_sum rh (show 0 < a by linarith) t).mul_left a).congr_fun ?_
  intro z
  change (mult z : ℝ) * kernel a (t-z.val.im) =
    a * (mult z * a / ((t-z.val.im)^2+a^2))
  rw [kernel,add_comm (a^2)]
  ring

theorem row_continuous (rh : RiemannHypothesis) (n : ℕ) {a : ℝ} (ha : 1/2 < a) :
    Continuous (row n a) := by
  induction n generalizing a with
  | zero =>
    have he : row 0 a = fun t => a * A a t :=
      funext fun t => initial_eq rh ha t
    rw [he]
    apply continuous_const.mul
    apply continuous_iff_continuousAt.mpr
    intro t
    have hx : xi (point a t) ≠ 0 := fun e =>
      (right (show 0 < a by linarith) t).ne' (RH_implies_on_line rh ((xi_eq_zero_iff _).mp e))
    have hlog : ContinuousAt (logDeriv xi) (point a t) :=
      (xiDeriv_analyticAt _).continuousAt.div (xi_analyticAt _).continuousAt hx
    have hp : ContinuousAt (point a) t := by unfold point; fun_prop
    exact Complex.continuous_re.continuousAt.comp (hlog.comp hp)
  | succ n ih =>
    have hb := ih (a := width (n+1)) (by linarith [(width_bounds (n+1)).1])
    have he : row (n+1) a = fun t =>
        (width (n+1)^2 * row n a t - a^2 * row n (width (n+1)) t) /
          (width (n+1)^2 - a^2) := by funext t; rw [row]
    rw [he]
    exact ((continuous_const.mul (ih ha)).sub (continuous_const.mul hb)).div_const _

theorem row_antitone (rh : RiemannHypothesis) (t : ℝ) :
    Antitone (fun n => row n 1 t) := by
  apply antitone_nat_of_succ_le
  intro n
  have hs (k : ℕ) := PrimeMultiplicity.row_sum rh k (by norm_num : (1:ℝ)/2 < 1)
    (width_bounds k).1 t
  change row (n+1) 1 t ≤ row n 1 t
  rw [← (hs (n+1)).tsum_eq, ← (hs n).tsum_eq]
  refine (hs (n+1)).summable.tsum_le_tsum ?_ (hs n).summable
  intro z
  have hk : kernel (width (n+1)) (t-z.val.im) ≤ 1 := by
    have hp : 0 < width (n+1) := by linarith [(width_bounds (n+1)).1]
    rw [kernel,div_le_iff₀ (by positivity)]
    linarith [sq_nonneg (t-z.val.im)]
  have he : term (n+1) 1 t z = term n 1 t z * kernel (width (n+1)) (t-z.val.im) := by
    rw [term,term,window]
    ring
  exact he.trans_le (mul_le_of_le_one_right (PrimeMultiplicity.term_nonneg _ _ _ _) hk)

/-- Every strict bound for the limiting atoms on a compact interval
holds throughout the interval for all sufficiently high orders.
No uniform convergence to the discontinuous atom function is asserted. -/
theorem compact_rows (rh : RiemannHypothesis) {H b : ℝ}
    (h : ∀ t : ℝ, |t| ≤ H → PrimeMultiplicity.atom t < b) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |t| ≤ H → row n 1 t < b := by
  let U : ℕ → Set ℝ := fun n => {t | row n 1 t < b}
  have ho (n : ℕ) : IsOpen (U n) :=
    isOpen_lt (row_continuous rh n (by norm_num : (1:ℝ)/2 < 1)) continuous_const
  have hc : Set.Icc (-H) H ⊆ ⋃ n, U n := by
    intro t ht
    apply Set.mem_iUnion.mpr
    exact (((common_limit rh t).2).eventually (gt_mem_nhds (h t (abs_le.mpr ht)))).exists
  obtain ⟨s,hs⟩ := isCompact_Icc.elim_finite_subcover U ho hc
  filter_upwards [eventually_ge_atTop (s.sup id)] with n hn
  intro t ht
  obtain ⟨k,hk,htk⟩ := Set.mem_iUnion₂.mp (hs (abs_le.mp ht))
  have hkn : k ≤ n := le_trans (Finset.le_sup (f := id) hk) hn
  exact (row_antitone rh t hkn).trans_lt htk

/-- Half a mesh of padding handles both endpoints. -/
def meshScale (n : ℕ) := Real.sqrt ((n : ℝ)+1)
def meshRadius (H : ℝ) (n : ℕ) := H * meshScale n + 1/2
def signedMesh (H : ℝ) (n : ℕ) :=
  Finset.Icc ⌈-meshRadius H n⌉ ⌊meshRadius H n⌋

theorem meshScale_pos (n : ℕ) : 0 < meshScale n := by unfold meshScale; positivity

theorem mesh_hits {t H : ℝ} (ht : |t| ≤ H) (n : ℕ) :
    ∃ j ∈ signedMesh H n, ((n:ℝ)+1)*((j:ℝ)/meshScale n-t)^2 ≤ 1/4 := by
  let q := meshScale n
  have hp : 0 < q := meshScale_pos n
  let j := ⌊t*q+1/2⌋
  have hu : (j : ℝ) ≤ t*q+1/2 := Int.floor_le _
  have hl : t*q+1/2 < (j:ℝ)+1 := Int.lt_floor_add_one _
  refine ⟨j, Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ?_,Int.le_floor.mpr ?_⟩,?_⟩
  · change -(H*q+1/2) ≤ (j:ℝ)
    linarith [mul_le_mul_of_nonneg_right (abs_le.mp ht).1 hp.le]
  · change (j:ℝ) ≤ H*q+1/2
    linarith [mul_le_mul_of_nonneg_right (abs_le.mp ht).2 hp.le]
  · have he : (n:ℝ)+1 = q^2 := (Real.sq_sqrt (by positivity)).symm
    change ((n:ℝ)+1)*((j:ℝ)/q-t)^2 ≤ 1/4
    rw [he,← mul_pow,mul_sub,mul_div_cancel₀ _ hp.ne']
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl.le)]

theorem mesh_inside {H : ℝ} {n : ℕ} {j : ℤ} (hj : j ∈ signedMesh H n) :
    |(j:ℝ)/meshScale n| ≤ H+1 := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
  have h₁ := Int.ceil_le.mp hl
  have h₂ := Int.le_floor.mp hu
  unfold meshRadius at h₁ h₂
  have hp := meshScale_pos n
  have hq : 1 ≤ meshScale n := by
    have he : meshScale n ^ 2 = (n:ℝ)+1 := Real.sq_sqrt (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,abs_le]
  constructor <;> linarith

def PowerGridCap : Prop :=
  ∀ H : ℝ, 0 < H → ∃ n : ℕ, ∀ j ∈ signedMesh H n, row n 1 ((j:ℝ)/meshScale n) < 3/2

theorem mesh_bound (rh : RiemannHypothesis) (hs : Simple) (H : ℝ) {b : ℝ} (hb : 1 < b) :
    ∀ᶠ n : ℕ in atTop, ∀ j ∈ signedMesh H n, row n 1 ((j:ℝ)/meshScale n) < b := by
  have ha (t : ℝ) (_ : |t| ≤ H+1) : PrimeMultiplicity.atom t < b := by
    have hy := (common_limit rh t).1
    by_cases hz : ∃ z : ZeroPoint, t = z.val.im
    · obtain ⟨z,rfl⟩ := hz
      rw [tendsto_nhds_unique hy (poisson_peak rh z), (mult_one_iff rh z).mpr
        (hs _ z.property), Nat.cast_one]
      exact hb
    · push Not at hz
      rw [tendsto_nhds_unique hy (poisson_regular rh t hz)]
      linarith
  filter_upwards [compact_rows rh ha] with n hn
  exact fun j hj => hn _ (mesh_inside hj)

/-- At each height, just one finite grid of absolutely convergent
prime-power series suffices. Its order can depend on the height. -/
theorem power_grid_iff (rh : RiemannHypothesis) : PowerGridCap ↔ Simple := by
  constructor
  · intro h s hs
    let z : ZeroPoint := ⟨s,hs⟩
    apply (mult_one_iff rh z).mp
    have hp := mult_pos rh z
    by_contra hm
    have h2 : 2 ≤ mult z := by omega
    obtain ⟨n,hn⟩ := h (|z.val.im|+1) (by positivity)
    obtain ⟨j,hj,hd⟩ := mesh_hits (show |z.val.im| ≤ |z.val.im|+1 by linarith) n
    exact (not_lt.mpr (PrimeMultiplicity.nearby_floor rh n _ (stripEquiv rh z) hd h2)) (hn j hj)
  · intro hs H _
    exact (mesh_bound rh hs H (by norm_num : (1:ℝ) < 3/2)).exists

theorem power_grid_iff_poisson (rh : RiemannHypothesis) :
    PowerGridCap ↔ PoissonCap :=
  (power_grid_iff rh).trans (poisson_cap_iff rh).symm

end RiemannResearch.Analysis.PrimeSamplePoisson
end
