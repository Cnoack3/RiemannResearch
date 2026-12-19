import RiemannResearch.RH.ParetoModuloEnergy
import RiemannResearch.RH.ParetoPrimePeriodPalmObstruction
import RiemannResearch.RH.CriticalLineZeros
import Mathlib.Tactic
import RiemannResearch.Analysis.MellinStepSeries
import Mathlib.Analysis.Complex.Schwarz

/-! # Finite simplicity certificates using adjacent modulo Mellin sums

Source: the user's simplicity program. The grid uses no zero locations.
The single-resolution result rests on a Schwarz bound at a multiple zero.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.RH.Pareto.ModuloSimplicity
open MellinFrequency (criticalPoint criticalPoint_ne_zero criticalPoint_ne_one)


open RiemannResearch.Analysis.Cesaro

def coeff (n : ℕ) : ℂ := (hilbertSequence (actualPrimeGenerator 2) n : ℂ)

theorem coeff_eq (n : ℕ) : coeff n = ((n % 2 : ℕ) : ℂ) / 2 := by
  rw [coeff, actualPrimeGenerator_sequence, ArithmeticCumulative.residueFraction]
  push_cast
  rfl

theorem coeff_bound (n : ℕ) : ‖coeff n‖ ≤ 1 := by
  rw [coeff_eq]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> norm_num

/-- The actual sum used in the finite test. -/
def partialAtom (H : ℕ) (t : ℝ) : ℂ :=
  (∑ k ∈ Finset.range H, mellinFirst (criticalPoint t) (k + 1) * coeff (k + 1)) /
    criticalPoint t

theorem partial_remainder (H : ℕ) (t : ℝ) :
    paretoMellin (actualPrimeGenerator 2) (criticalPoint t) - partialAtom H t =
      ∫ x in Ioi ((H : ℝ) + 1), coeff ⌊x⌋₊ * (x : ℂ)^(-criticalPoint t - 1) := by
  have hi := complexStepMellin_integrable_of_bounded coeff 1 coeff_bound
    (criticalPoint t) (by simp)
  rw [paretoMellin_eq_step_integral, partialAtom, ← complexStepMellin_prefix coeff _
    (criticalPoint_ne_zero t) H hi,
    intervalIntegral.integral_of_le (show (1 : ℝ) ≤ H + 1 by simp)]
  apply sub_eq_iff_eq_add'.mpr
  have hle : (1 : ℝ) ≤ ↑H + 1 := by simp
  have hd : Disjoint (Ioc (1:ℝ) (H + 1)) (Ioi ((H:ℝ)+1)) :=
    Set.disjoint_left.mpr fun _ hx hy => not_lt.mpr hx.2 hy
  have hu : Ioc (1:ℝ) (H + 1) ∪ Ioi ((H:ℝ)+1) = Ioi 1 := by
    ext x
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (⟨h,_⟩ | h)
      · exact h
      · exact hle.trans_lt h
    · intro hx
      exact (le_or_gt x (H+1)).imp (fun h => ⟨hx,h⟩) id
  have hh := setIntegral_union hd measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hle))
  rw [hu] at hh
  exact hh

theorem partial_error (H : ℕ) (t : ℝ) :
    |amp t - ‖partialAtom H t‖| ≤ 2 / Real.sqrt ((H : ℝ) + 1) := by
  apply (abs_norm_sub_norm_le _ _).trans
  rw [partial_remainder]
  let b := (H:ℝ) + 1
  have hb : 0 < b := by dsimp [b]; positivity
  have hq : (-1/2 - 1 : ℝ) < -1 := by norm_num
  apply le_trans (norm_integral_le_of_norm_le (integrableOn_Ioi_rpow_of_lt hq hb) ?_)
  · rw [integral_Ioi_rpow_of_lt hq hb]
    rw [show (-1 / 2 - 1 + 1 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hb.le,
      ← Real.sqrt_eq_rpow]
    dsimp [b]
    exact le_of_eq (by ring)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := lt_trans hb hx
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.sub_re,
      Complex.neg_re, MellinFrequency.criticalPoint_re, Complex.one_re, neg_div]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hx0.le _) (coeff_bound _)


def step (n : ℕ) : ℝ := (n : ℝ)⁻¹

theorem step_zero : Tendsto step atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
  tendsto_natCast_atTop_atTop

theorem step_pos {n : ℕ} (hn : 0 < n) : 0 < step n := by unfold step; positivity

def approx (n : ℕ) (t : ℝ) := ‖partialAtom (n^8) t‖

theorem approx_error {n : ℕ} (hn : 0 < n) (t : ℝ) :
    |amp t - approx n t| ≤ 2 * step n^4 := by
  refine (partial_error (n^8) t).trans ?_
  rw [step, inv_pow, ← div_eq_mul_inv]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  have h : ((n : ℝ) ^ 4) ^ 2 ≤ (↑(n^8 : ℕ) : ℝ) + 1 := by
    push_cast
    rw [← pow_mul]
    norm_num
  exact (Real.le_sqrt (by positivity) (by positivity)).mpr h

/-- At each resolution only finitely many integer indices are admitted. -/
def grid (n : ℕ) (k : ℤ) := (k : ℝ) * step n^2

def Pass (R : ℝ) (n : ℕ) : Prop :=
  ∀ k : ℤ, |grid n k| ≤ R →
    step n^3 < approx n (grid n k) + approx n (grid n k + step n^2)

theorem grid_near {n : ℕ} (hn : 0 < n) (c : ℝ) :
    ∃ k : ℤ, |grid n k - c| ≤ step n^2 ∧ |grid n k + step n^2 - c| ≤ step n^2 := by
  let d := step n ^ 2
  have hd : 0 < d := pow_pos (step_pos hn) _
  let k := ⌊c/d⌋
  have h₁ : grid n k ≤ c := (le_div_iff₀ hd).mp (Int.floor_le _)
  have h₂ : c < ((k : ℝ) + 1) * d := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one _)
  change c < ((k : ℝ) + 1) * step n ^ 2 at h₂
  rw [add_mul, one_mul] at h₂
  change c < grid n k + step n ^ 2 at h₂
  refine ⟨k, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
    linarith [sq_nonneg (step n)]


theorem fail_of_multiple {c R : ℝ} (hc : 2 ≤ order c) (hr : |c| < R) :
    ∀ᶠ n in atTop, ¬ Pass R n := by
  obtain ⟨_,_,b,hb,h⟩ := amp_bounds c
  obtain ⟨δ,hδ,he⟩ := Metric.mem_nhds_iff.mp h
  have ht : Tendsto (fun n => step n ^ 2) atTop (𝓝 0) := by simpa using step_zero.pow 2
  have ht' : Tendsto (fun n => (2*b+4) * step n) atTop (𝓝 0) := by
    simpa using step_zero.const_mul (2*b+4)
  filter_upwards [eventually_gt_atTop 0, ht.eventually (gt_mem_nhds hδ),
    ht.eventually (gt_mem_nhds (sub_pos.mpr hr)), ht.eventually (gt_mem_nhds zero_lt_one),
    ht'.eventually (gt_mem_nhds zero_lt_one)] with n hn hδn hrn h1 hsmall
  have hu (t : ℝ) (htc : |t-c| ≤ step n ^ 2) :
      approx n t ≤ b * step n ^ 4 + 2 * step n ^ 4 := by
    have hu₁ := (he (show t ∈ Metric.ball c δ by
      rw [Metric.mem_ball, Real.dist_eq]; exact htc.trans_lt hδn)).2
    have hu₂ := pow_le_pow_of_le_one (abs_nonneg (t-c)) (htc.trans h1.le) hc
    have hu₃ := pow_le_pow_left₀ (abs_nonneg (t-c)) htc 2
    rw [← pow_mul] at hu₃
    have hu₄ := hu₁.trans (mul_le_mul_of_nonneg_left (hu₂.trans hu₃) hb.le)
    change amp t ≤ b * step n ^ 4 at hu₄
    linarith only [hu₄, (abs_le.mp (approx_error hn t)).1]
  obtain ⟨k,hk,hk'⟩ := grid_near hn c
  have hkr : |grid n k| ≤ R := by linarith [abs_sub_abs_le_abs_sub (grid n k) c]
  intro hp
  have htiny := mul_lt_mul_of_pos_right hsmall (pow_pos (step_pos hn) 3)
  linarith [hu _ hk, hu _ hk', hp k hkr]


theorem pass_of_simple {R : ℝ} (hR : ∀ c ∈ Icc (-R) R, order c ≤ 1) :
    ∀ᶠ n in atTop, Pass R n := by
  let U := {p : ℝ × ℝ | 2 * |p.2| ^ 3 ≤ amp p.1 + amp (p.1 + p.2^2)}
  have hs : Icc (-R) R ×ˢ ({0} : Set ℝ) ⊆ interior U := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change y = 0 at hy
    subst y
    exact mem_interior_iff_mem_nhds.mpr (local_pair (hR x hx) 2)
  obtain ⟨u,v,_,hv,hu,h0,huv⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton isOpen_interior hs
  have hv0 : v ∈ 𝓝 (0 : ℝ) := hv.mem_nhds (h0 (mem_singleton 0))
  filter_upwards [step_zero hv0, step_zero.eventually (gt_mem_nhds
    (show (0:ℝ) < 1/4 by norm_num)), eventually_gt_atTop 0] with n hn h4 hn0
  intro k hk
  have hr := interior_subset (huv (show (grid n k, step n) ∈ u ×ˢ v from
    ⟨hu (abs_le.mp hk),hn⟩))
  change 2 * |step n|^3 ≤ amp (grid n k) + amp (grid n k + step n ^ 2) at hr
  rw [abs_of_pos (step_pos hn0)] at hr
  have hsmall := mul_lt_mul_of_pos_right h4 (pow_pos (step_pos hn0) 3)
  linarith [(abs_le.mp (approx_error hn0 (grid n k))).2,
    (abs_le.mp (approx_error hn0 (grid n k + step n ^ 2))).2]

/-- A finite family of elementary sums at each resolution. No zero locations
are supplied to the tests. Arbitrarily late successes suffice at each height. -/
theorem critical_iff_grid :
    (∀ c, order c ≤ 1) ↔ ∀ R : ℕ, ∃ᶠ n in atTop, Pass R n := by
  constructor
  · intro h R
    exact (pass_of_simple (fun c _ => h c)).frequently
  · intro h c
    obtain ⟨R,hR⟩ := exists_nat_gt |c|
    by_contra! hm
    exact (h R) (fail_of_multiple hm hR)


theorem simple_iff_order : (∀ c : ℝ, riemannZeta (criticalPoint c) = 0 →
    analyticOrderAt riemannZeta (criticalPoint c) = 1) ↔ ∀ c, order c ≤ 1 := by
  constructor
  · intro h c
    have ha := Zeta23.riemannZeta_analyticOnNhd_compl_one (criticalPoint c)
      (criticalPoint_ne_one c)
    by_cases hz : riemannZeta (criticalPoint c) = 0
    · simp [order, h c hz]
    · simp [order, ha.analyticOrderAt_eq_zero.mpr hz]
  · intro h c hz
    have ha := Zeta23.riemannZeta_analyticOnNhd_compl_one (criticalPoint c)
      (criticalPoint_ne_one c)
    have hn : order c ≠ 0 := by
      intro he
      have he' := (order_cast c).symm
      rw [he, Nat.cast_zero] at he'
      exact ha.analyticOrderAt_eq_zero.mp he' hz
    have ht := h c
    rw [← order_cast, show order c = 1 by omega, Nat.cast_one]

def AllSimple : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * ((n:ℂ) + 1)) →
    s ≠ 1 → analyticOrderAt riemannZeta s = 1

theorem allSimple_iff_grid (rh : RiemannHypothesis) :
    AllSimple ↔ ∀ R : ℕ, ∃ᶠ n in atTop, Pass R n := by
  rw [← critical_iff_grid, ← simple_iff_order]
  constructor
  · intro h c hz
    apply h (criticalPoint c) hz _ (criticalPoint_ne_one c)
    rintro ⟨n,he⟩
    have hn := congrArg Complex.re he
    simp [Complex.mul_re] at hn
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · intro h s hz ht ho
    have he : s = criticalPoint s.im := by
      apply Complex.ext
      · rw [rh s hz ht ho, MellinFrequency.criticalPoint_re]
      · simp [criticalPoint]
    rw [he] at hz ⊢
    exact h _ hz



open Metric Asymptotics

private def atom (z : ℂ) : ℂ := riemannZeta z * ((1 / 2 - (2:ℂ)^(-z)) / z)

private theorem atom_eq (z : ℂ) (hz : 0 < z.re) (ho : z ≠ 1) :
    atom z = paretoMellin (actualPrimeGenerator 2) z := by
  have hn : z ≠ 0 := by intro he; simp [he] at hz
  apply mul_left_cancel₀ hn
  rw [actualPrimeGenerator_mellin_zeta 2 (by decide) z hz ho, atom]
  push_cast
  field_simp

private theorem atom_bound (z : ℂ) (hz : 1 / 6 ≤ z.re) (ho : z ≠ 1) :
    ‖atom z‖ ≤ 3 := by
  rw [atom_eq z (by linarith) ho, paretoMellin_eq_step_integral]
  have he : -z.re - 1 < -1 := by linarith
  have hi := (integrableOn_Ioi_rpow_of_lt he (by norm_num : (0:ℝ) < 1)).const_mul (1/2)
  refine (norm_integral_le_of_norm_le hi ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    have hb (n : ℕ) : ‖coeff n‖ ≤ 1 / 2 := by
      rw [coeff_eq]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> norm_num
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    exact mul_le_mul_of_nonneg_right (hb _) (Real.rpow_nonneg hx0.le _)
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt he (by norm_num : (0:ℝ) < 1),
      Real.one_rpow, show -z.re - 1 + 1 = -z.re by ring, neg_div_neg_eq, ← mul_div_assoc]
    exact (div_le_iff₀ (by linarith : 0 < z.re)).mpr (by linarith)

theorem multiple_bound {c t : ℝ} (hc : 2 ≤ order c) (ht : |t - c| < 1 / 3) :
    amp t ≤ 27 * |t - c|^2 := by
  let s := criticalPoint c
  let g := fun z : ℂ => (1 / 2 - (2:ℂ)^(-z)) / z
  have hs : s.re = 1 / 2 := MellinFrequency.criticalPoint_re c
  have strip (z : ℂ) (hz : z ∈ ball s (1 / 3)) : 1 / 6 ≤ z.re ∧ z ≠ 1 ∧ z ≠ 0 := by
    have hh := (Complex.abs_re_le_norm (z-s)).trans_lt (show ‖z-s‖ < 1 / 3 by
      rwa [Metric.mem_ball, dist_eq_norm] at hz)
    rw [Complex.sub_re, hs, abs_lt] at hh
    refine ⟨by linarith, ?_, ?_⟩
    · intro h
      rw [h, Complex.one_re] at hh
      linarith
    · intro h
      rw [h, Complex.zero_re] at hh
      linarith
  have hg (z : ℂ) (hz : z ≠ 0) : AnalyticAt ℂ g z := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [eventually_ne_nhds hz] with w hw
    unfold g
    simp_rw [Complex.cpow_def_of_ne_zero (by norm_num : (2:ℂ) ≠ 0)]
    fun_prop (disch := assumption)
  have hd : DifferentiableOn ℂ atom (ball s (1 / 3)) := by
    intro z hz
    exact ((Zeta23.riemannZeta_analyticOnNhd_compl_one z (strip z hz).2.1).mul
      (hg z (strip z hz).2.2)).differentiableAt.differentiableWithinAt
  have ha := Zeta23.riemannZeta_analyticOnNhd_compl_one s (criticalPoint_ne_one c)
  have hge : ((2:ℕ) : ℕ∞) ≤ analyticOrderAt riemannZeta s := by
    rw [show s = criticalPoint c by rfl, ← order_cast]
    exact ENat.natCast_le_natCast.mpr hc
  obtain ⟨u,hu,hf⟩ := (natCast_le_analyticOrderAt ha).mp hge
  have he : ∀ᶠ z in 𝓝 s, atom z = (z-s)^2 * (u z * g z) := by
    filter_upwards [hf] with z hz
    change riemannZeta z * g z = _
    rw [hz, smul_eq_mul, mul_assoc]
  have hzero : atom s = 0 := by simpa using he.self_of_nhds
  have hmap : MapsTo atom (ball s (1 / 3)) (closedBall (atom s) 3) := by
    rw [hzero]
    exact fun z hz => mem_closedBall_zero_iff.mpr
      (atom_bound z (strip z hz).1 (strip z hz).2.1)
  have hl : (fun z => atom z - atom s) =o[𝓝 s] (fun z => ‖z-s‖^1) := by
    apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    have hv : Tendsto (fun z => ‖(z-s) * (u z * g z)‖) (𝓝 s) (𝓝 0) := by
      have hh : ContinuousAt (fun z => (z-s) * (u z * g z)) s :=
        (continuousAt_id.sub continuousAt_const).mul
          (hu.continuousAt.mul (hg s (criticalPoint_ne_zero c)).continuousAt)
      simpa using hh.norm.tendsto
    filter_upwards [he, hv.eventually (gt_mem_nhds hε)] with z hz hsmall
    rw [hzero, sub_zero, hz, sq, mul_assoc, norm_mul, pow_one, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), mul_comm ε]
    exact mul_le_mul_of_nonneg_left hsmall.le (norm_nonneg _)
  have heq : dist (criticalPoint t) s = |t - c| := by
    have hh : criticalPoint t - s = (↑(t-c) : ℂ) * Complex.I := by
      unfold s criticalPoint
      push_cast
      ring
    rw [dist_eq_norm, hh, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have H := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hd hmap hl
    (show criticalPoint t ∈ ball s (1 / 3) by rwa [mem_ball, heq])
  rw [hzero, dist_zero_right, heq, atom_eq _ (by simp) (criticalPoint_ne_one t)] at H
  exact H.trans_eq (by ring)


/-- A single finite passing grid certifies an entire closed interval. -/
theorem certify {R : ℝ} {n : ℕ} (hn : 32 ≤ n) (hp : Pass (R+1) n)
    (c : ℝ) (hc : |c| ≤ R) : order c ≤ 1 := by
  by_contra! hm
  have h0 : 0 < n := by omega
  have hs := step_pos h0
  have hb : step n ≤ 1/32 := by
    rw [step, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
  have hd : step n ^ 2 < 1/3 := by nlinarith
  let k := ⌊c / step n^2⌋
  have hl : grid n k ≤ c := (le_div_iff₀ (by positivity : 0 < step n^2)).mp
    (Int.floor_le _)
  have hu : c < grid n k + step n^2 := by
    have hh := (div_lt_iff₀ (by positivity : 0 < step n^2)).mp
      (Int.lt_floor_add_one (c / step n^2))
    rw [add_mul, one_mul] at hh
    exact hh
  have h₁ : |grid n k - c| = c - grid n k := by
    rw [abs_of_nonpos (by linarith : grid n k - c ≤ 0)]
    ring
  have h₂ : |grid n k + step n^2 - c| = grid n k + step n^2 - c :=
    abs_of_nonneg (by linarith)
  have ha := multiple_bound hm
    (by rw [h₁]; linarith : |grid n k - c| < 1/3)
  have hq := multiple_bound hm
    (by rw [h₂]; linarith : |grid n k + step n^2 - c| < 1/3)
  rw [h₁] at ha
  rw [h₂] at hq
  have hpass := hp k (by
    rw [abs_le] at hc ⊢
    constructor <;> linarith)
  have hx := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu.le)
  have he := (abs_le.mp (approx_error h0 (grid n k))).1
  have hf := (abs_le.mp (approx_error h0 (grid n k + step n^2))).1
  have hsmall := mul_lt_mul_of_pos_right (show 31 * step n < 1 by linarith)
    (pow_pos hs 3)
  linarith only [hx, he, hf, hpass, ha, hq, hsmall]

/-- No sequence of refining tests is required at any fixed height. -/
theorem finite_criterion (rh : RiemannHypothesis) :
    AllSimple ↔ ∀ R : ℕ, ∃ n : ℕ, 32 ≤ n ∧ Pass ((R:ℝ)+1) n := by
  constructor
  · intro h R
    obtain ⟨n,hp,hn⟩ := (((allSimple_iff_grid rh).mp h (R+1)).and_eventually
      (eventually_ge_atTop 32)).exists
    exact ⟨n,hn,by simpa using hp⟩
  · intro h
    apply (allSimple_iff_grid rh).mpr
    apply critical_iff_grid.mp
    intro c
    obtain ⟨R,hR⟩ := exists_nat_gt |c|
    obtain ⟨n,hn,hp⟩ := h R
    exact certify hn hp c hR.le


end RiemannResearch.RH.Pareto.ModuloSimplicity
