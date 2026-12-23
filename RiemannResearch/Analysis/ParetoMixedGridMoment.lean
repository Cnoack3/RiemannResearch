import RiemannResearch.Analysis.ParetoMixed
import RiemannResearch.Analysis.ParetoMixedDegree
import RiemannResearch.Analysis.ParetoMixedIndicator
import RiemannResearch.Analysis.PrimeMultiplicity
import RiemannResearch.Analysis.PrimeGridMass
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.LiCriterionImport.Lc.LiCriterion.Basic
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.OrdinateCollisionCertificate

/-!
# Arithmetic grid moments for the signed Pareto test

Source: user-provided problem on growing degrees, building on the signed
Fourier identity of ParetoMixed and the nearest grid point of PrimeGridMass.
The degree n of the sampled row is independent of the passing degree k.
SmallGrid is an open arithmetic estimate. No hypothesis on spacing is used.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
open LiCriterion (NontrivialZero)
namespace RiemannResearch.Analysis.ParetoMixed
open ActualZeroOrdinate PrimeMultiplicity
open ActualZeroCollisionCertificate OrdinateCollisionCertificate

/-- Squaring the grid scale gives spacing 1/(n+1) for degree n. -/
def meshIndex (n : ℕ) := n * (n+2)

theorem mesh_scale (n : ℕ) : scale (meshIndex n) = (n : ℝ) + 1 := by
  have h := scale_sq (meshIndex n)
  unfold meshIndex at *
  push_cast at h
  nlinarith [scale_pos (n * (n + 2)), Nat.cast_nonneg (α := ℝ) n]

def gridMoment (H : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ nodes (meshIndex n) H, (row n 1 (node (meshIndex n) j) / 2) ^ (n+1)

/-- A repeated positive zero forces an absolute contribution even off grid. -/
theorem moment_floor (rh : RiemannHypothesis) {H : ℝ} {z : ℂ}
    (hz : z ∈ cutoff H) (hm : 2 ≤ zeroMult z) (n : ℕ) :
    Real.exp (-(1/4)) ≤ gridMoment H n := by
  obtain ⟨hz', hp, hh⟩ := mem_cutoff.mp hz
  obtain ⟨j,hj,hd⟩ := mesh_cover (meshIndex n) hp.le hh
  let y := node (meshIndex n) j
  let d := y - z.im
  rw [← scale_sq, mesh_scale] at hd
  change ((n:ℝ)+1)^2 * d^2 ≤ 1/4 at hd
  have hs := row_sum rh n (by norm_num : (1:ℝ)/2 < 1) (width_bounds n).1 y
  have hu := hs.summable.le_tsum (⟨z,hz'⟩ : NontrivialZero) (fun ρ _ => term_nonneg _ _ _ _)
  rw [hs.tsum_eq] at hu
  change (zeroMult z : ℝ) * window n d * kernel 1 d ≤ row n 1 y at hu
  rw [mul_assoc] at hu
  have hm' : (2:ℝ) ≤ zeroMult z := by exact_mod_cast hm
  have hb : Real.exp (-(S n)*d^2) ≤ row n 1 y / 2 := by
    have h := (mul_le_mul hm' (gaussian_le_product n d) (Real.exp_pos _).le
      (Nat.cast_nonneg _)).trans hu
    linarith only [h]
  refine le_trans ?_ (Finset.single_le_sum (f := fun i =>
      (row n 1 (node (meshIndex n) i) / 2) ^ (n+1))
    (fun i _ => pow_nonneg (div_nonneg (row_nonneg rh _ _) (by norm_num)) _) hj)
  refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le hb (n+1))
  rw [← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_add, Nat.cast_one]
  linarith only [hd, mul_le_mul_of_nonneg_right (S_le n)
    (show 0 ≤ ((n:ℝ)+1)*d^2 by positivity)]

private theorem K_decreasing (d : ℝ) : Antitone (fun n => K n d) := by
  apply antitone_nat_of_succ_le
  intro n
  have hp := zero_lt_one.trans (width_bounds (n+1)).1
  have hb : kernel (width (n+1)) d ≤ 1 :=
    (div_le_one (by positivity : 0 < width (n+1)^2 + d^2)).mpr
      (by linarith [sq_nonneg d])
  change K (n+1) d ≤ K n d
  have e : K (n+1) d = K n d * kernel (width (n+1)) d := by
    unfold K
    rw [window]
    ring
  rw [e]
  exact mul_le_of_le_one_right (K_bounds n d).1 hb

theorem row_decreasing (rh : RiemannHypothesis) (y : ℝ) :
    Antitone (fun n => row n 1 y) := by
  intro i j hij
  have hs (n : ℕ) := row_sum rh n (by norm_num : (1:ℝ)/2 < 1) (width_bounds n).1 y
  change row j 1 y ≤ row i 1 y
  rw [← (hs i).tsum_eq, ← (hs j).tsum_eq]
  refine (hs j).summable.tsum_le_tsum (fun ρ => ?_) (hs i).summable
  change (zeroMult ρ.val : ℝ) * window j (y - ρ.val.im) * kernel 1 (y - ρ.val.im) ≤
    (zeroMult ρ.val : ℝ) * window i (y - ρ.val.im) * kernel 1 (y - ρ.val.im)
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (K_decreasing _ hij) (Nat.cast_nonneg _)

private theorem continuous_term (n : ℕ) (ρ : NontrivialZero) :
    Continuous (fun y => PrimeMultiplicity.term n 1 y ρ) := by
  have hw (i : ℕ) : Continuous (fun d => window i d) := by
    induction i with
    | zero => exact continuous_const
    | succ i ih =>
      have hp := zero_lt_one.trans (width_bounds (i+1)).1
      exact ih.mul (continuous_const.div (continuous_const.add (continuous_id.pow 2))
        (fun d => by change width (i+1)^2 + d^2 ≠ 0; positivity))
  unfold PrimeMultiplicity.term kernel
  exact (continuous_const.mul ((hw n).comp (continuous_id.sub continuous_const))).mul
    (continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
      (fun y => by change (1:ℝ)^2 + (y - ρ.val.im)^2 ≠ 0; positivity))

theorem row_continuous (rh : RiemannHypothesis) (n : ℕ) :
    Continuous (row n 1) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hs (y : ℝ) := row_sum rh n (by norm_num : (1:ℝ)/2 < 1) (width_bounds n).1 y
  have hb := (prime_sum rh (by norm_num : (1:ℝ)/2 < 1) x).summable.mul_left 3
  have ht : Tendsto (fun y => ∑' ρ, PrimeMultiplicity.term n 1 y ρ) (𝓝 x)
      (𝓝 (∑' ρ, PrimeMultiplicity.term n 1 x ρ)) := by
    refine tendsto_tsum_of_dominated_convergence hb
      (fun ρ => (continuous_term n ρ).continuousAt) ?_
    filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
    intro ρ
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    rw [Real.norm_eq_abs, abs_of_nonneg (term_nonneg _ _ _ _), PrimeMultiplicity.term, mul_assoc,
      mul_left_comm (3:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine (K_decreasing (y - ρ.val.im) (Nat.zero_le n)).trans ?_
    simp only [K, window, one_mul, kernel]
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ((y - ρ.val.im) + (y-x)), sq_nonneg (y - ρ.val.im),
      mul_nonneg (by linarith : 0 ≤ 1-(y-x)) (by linarith : 0 ≤ 1+(y-x))]
  have he (y : ℝ) := (hs y).tsum_eq
  simp only [he] at ht
  exact ht

/-- No ordinates enter the data of the finite arithmetic test. -/
def partialRow (n P : ℕ) (y : ℝ) :=
  dd (fun b => background b y) n 1 - ∑ i ∈ Finset.range P, liftMode n 1 y i

def partialMoment (H : ℝ) (n P : ℕ) :=
  ∑ j ∈ nodes (meshIndex n) H, (partialRow n P (node (meshIndex n) j) / 2) ^ (n+1)

theorem partialMoment_limit (H : ℝ) (n : ℕ) :
    Tendsto (partialMoment H n) atTop (𝓝 (gridMoment H n)) := by
  have h (y : ℝ) : Tendsto (fun P => partialRow n P y) atTop (𝓝 (row n 1 y)) := by
    have hs := (lift_sum n (by norm_num : (1:ℝ)/2 < 1) (width_bounds n).1 y).tendsto_sum_nat
    simpa only [partialRow, sub_sub_cancel] using
      hs.const_sub (dd (fun b => background b y) n 1)
  unfold partialMoment gridMoment
  exact tendsto_finsetSum _ fun j _ => ((h _).div_const 2).pow (n+1)

/-- Only a bound persisting through the prime cutoff limit is used. -/
def SmallGrid (H : ℝ) : Prop :=
  ∃ n : ℕ, ∃ᶠ P : ℕ in atTop, partialMoment H n P ≤ 1/2

theorem smallGrid_simple (rh : RiemannHypothesis) {H : ℝ} (h : SmallGrid H)
    {z : ℂ} (hz : z ∈ cutoff H) : zeroMult z = 1 := by
  obtain ⟨n,hn⟩ := h
  have hpos := zetaSeam.one_le_mult z (mem_cutoff.mp hz).1
  by_contra hne
  have hgt : 1/2 < gridMoment H n := by
    linarith [Real.add_one_le_exp (-(1/4)), moment_floor rh hz (by omega) n]
  obtain ⟨P,hP,hq⟩ := (hn.and_eventually ((partialMoment_limit H n).eventually
    (lt_mem_nhds hgt))).exists
  exact (not_lt.mpr hP) hq

theorem eventual_pass_of_grid (rh : RiemannHypothesis) {H : ℝ} (h : SmallGrid H) :
    ∀ᶠ k : ℕ in atTop, Pass k H := by
  have he : (actualCollision H : ℝ) = (Ncount 0 H : ℝ) := by
    rw [diagonal_real rh, realSum, count_eq_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    simp [smallGrid_simple rh h hz]
  have ht := energy_limit rh H
  rw [he] at ht
  filter_upwards [ht.eventually_lt_const (show (Ncount 0 H : ℝ) <
    (Ncount 0 H : ℝ) + 2 by linarith)] with k hk
  unfold Pass
  linarith [energy_eq k H]

/-- The chosen degree tends to infinity on the full height axis. -/
theorem schedule_of_grid (rh : RiemannHypothesis)
    (h : ∃ᶠ H : ℝ in atTop, SmallGrid H) :
    ∃ k : ℝ → ℕ, Tendsto k atTop atTop ∧
      ∃ᶠ H : ℝ in atTop, A (k H) H - (Ncount 0 H : ℝ) - 2 < M (k H) H := by
  classical
  have hex (H : ℝ) : ∃ n : ℕ, ⌊H⌋₊ ≤ n ∧ (SmallGrid H → Pass n H) := by
    by_cases hs : SmallGrid H
    · obtain ⟨n,hn,hp⟩ := ((eventually_ge_atTop ⌊H⌋₊).and (eventual_pass_of_grid rh hs)).exists
      exact ⟨n,hn,fun _ => hp⟩
    exact ⟨_,le_rfl,fun h' => (hs h').elim⟩
  choose k hk using hex
  exact ⟨k,tendsto_atTop_mono (fun H => (hk H).1) tendsto_nat_floor_atTop,
    h.mono (fun H hh => (hk H).2 hh)⟩

private theorem atom_le_one (rh : RiemannHypothesis)
    (hs : ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1) (x : ℝ) :
    atom x ≤ 1 := by
  by_cases h : ∃ ρ : NontrivialZero, x = ρ.val.im
  · obtain ⟨ρ,rfl⟩ := h
    unfold atom
    rw [tsum_eq_single ρ, if_pos rfl, hs ρ.val ρ.property, Nat.cast_one]
    intro σ hne
    apply if_neg
    intro he
    exact hne (Subtype.ext (Complex.ext ((RH_implies_on_line rh σ.property).trans
      (RH_implies_on_line rh ρ.property).symm) he.symm))
  push Not at h
  simp [atom,h]

/-- Uniform upper control follows from monotonicity and compactness under simplicity. -/
theorem compact_upper_of_simple (rh : RiemannHypothesis)
    (hs : ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1) (H : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ y ∈ Set.Icc (0:ℝ) (H+1), row n 1 y < 3/2 := by
  refine isCompact_Icc.induction_on
    (p := fun s : Set ℝ => ∀ᶠ n : ℕ in atTop, ∀ y ∈ s, row n 1 y < 3/2) ?_ ?_ ?_ ?_
  · simp
  · intro s t hst ht
    exact ht.mono fun n hn y hy => hn y (hst hy)
  · intro s t hs' ht
    filter_upwards [hs',ht] with n hn hm
    rintro y (hy|hy)
    · exact hn y hy
    · exact hm y hy
  · intro x _
    obtain ⟨m,hm⟩ := ((row_limit rh x).eventually_lt_const
      (show atom x < 3/2 by linarith [atom_le_one rh hs x])).exists
    refine ⟨{y | row m 1 y < 3/2}, mem_nhdsWithin_of_mem_nhds ((row_continuous rh m).continuousAt
      (gt_mem_nhds hm)), ?_⟩
    filter_upwards [eventually_ge_atTop m] with n hn
    exact fun y hy => (row_decreasing rh y hn).trans_lt hy

theorem moment_zero_of_simple (rh : RiemannHypothesis)
    (hs : ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1) {H : ℝ} (hh : 0 ≤ H) :
    Tendsto (gridMoment H) atTop (𝓝 0) := by
  have hq := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  have hlin : Tendsto (fun n : ℕ => (n:ℝ)*(3/4:ℝ)^n) atTop (𝓝 0) := by
    simpa using tendsto_self_mul_const_pow_of_abs_lt_one
      (by norm_num : |(3/4:ℝ)| < 1)
  have hb : Tendsto (fun n : ℕ => H*((n:ℝ)*(3/4:ℝ)^n) +
      (H+2)*(3/4:ℝ)^n) atTop (𝓝 0) := by
    simpa using (hlin.const_mul H).add (hq.const_mul (H+2))
  refine squeeze_zero' (Eventually.of_forall fun n =>
    Finset.sum_nonneg fun i _ => pow_nonneg
      (div_nonneg (row_nonneg rh _ _) (by norm_num)) _) ?_ hb
  filter_upwards [compact_upper_of_simple rh hs H] with n hn
  calc
    gridMoment H n ≤ ∑ _j ∈ nodes (meshIndex n) H, (3/4:ℝ)^n := by
      refine Finset.sum_le_sum fun j hj => ?_
      have h := hn _ (node_bounds hh hj)
      refine (pow_le_pow_left₀ (div_nonneg (row_nonneg rh _ _) (by norm_num : (0:ℝ) ≤ 2))
        (show row n 1 (node (meshIndex n) j) / 2 ≤ 3/4 by linarith) (n+1)).trans ?_
      rw [pow_succ]
      exact mul_le_of_le_one_right (by positivity) (by norm_num)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, nodes, Finset.card_range, mesh_scale]
      push_cast
      have ht := Nat.ceil_lt_add_one (show 0 ≤ H*((n:ℝ)+1) by positivity)
      linarith only [mul_le_mul_of_nonneg_right ht.le
        (show 0 ≤ (3/4:ℝ)^n by positivity)]

theorem smallGrid_iff (rh : RiemannHypothesis) :
    (∃ᶠ H : ℝ in atTop, SmallGrid H) ↔
      ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1 := by
  constructor
  · intro h
    obtain ⟨k,_,hk⟩ := schedule_of_grid rh h
    exact (cofinal_iff rh).mp (hk.mono fun H hh => ⟨k H,hh⟩)
  · intro hs
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop (0:ℝ)] with H hH
    obtain ⟨n,hn⟩ := ((moment_zero_of_simple rh hs hH).eventually_lt_const
      (by norm_num : (0:ℝ) < 1/2)).exists
    exact ⟨n,((partialMoment_limit H n).eventually_lt_const hn).frequently.mono
      fun _ h => h.le⟩

/-- info: 'RiemannResearch.Analysis.ParetoMixed.schedule_of_grid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms schedule_of_grid

/-- info: 'RiemannResearch.Analysis.ParetoMixed.smallGrid_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms smallGrid_iff

end RiemannResearch.Analysis.ParetoMixed
