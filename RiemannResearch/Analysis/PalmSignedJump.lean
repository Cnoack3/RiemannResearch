import RiemannResearch.Analysis.PalmPrimorialLimit
import RiemannResearch.Analysis.GuinandContourComparison
import RiemannResearch.Analysis.GuinandSignedWheel
import RiemannResearch.Analysis.TwinDivisorContourJumps
import RiemannResearch.Analysis.TwinDivisorSurvivors
import RiemannResearch.Analysis.TwinMobiusScreen
import RiemannResearch.Analysis.TwinDivisorCutoff
import RiemannResearch.Analysis.TwinDivisorSurplus
import RiemannResearch.Analysis.TwinDivisorProgressions
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.PrimorialProjection
import RiemannResearch.Analysis.PrimorialParity
import RiemannResearch.Analysis.TwinCRTConstant
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.SignedJumpRigidity
import RiemannResearch.Analysis.ParetoCharacterTrace
import RiemannResearch.Analysis.AllConductorPrimorial
import RiemannResearch.NumberTheory.GRHProgressions.Progression
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# A reduced sine Palm filter on the signed contour

Source: user's signed jump and Fredholm questions. Center the signed
jump at its exact prime value, with no linearization. The strict
separation at composite companions gives a limit on expanding windows
without a uniform continuity assumption on growing intervals.
-/
noncomputable section
open Filter Finset
open scoped Topology
namespace RiemannResearch.Analysis.PalmPrimorial
open RiemannResearch.NumberTheory.GRHProgressions.Goldbach
open PrimorialProjection TwinCRT TwinDivisorProgressions SignedJumpRigidity
open TwinPowerTransfer ParetoCharacterTrace CalibratedTwins
variable {q : ℕ} [NeZero q]

def centered (g : GRH) (χ : Char q) (n j : ℕ) : ℝ :=
  signed g χ n j - n * (Real.log (n+2 : ℕ) - Real.log n)

theorem centered_limit (g : GRH) (χ : Char q) {n : ℕ}
    (hn : 3 ≤ n) (hp : n.Prime) :
    Tendsto (centered g χ n) atTop
      (𝓝 ((n:ℝ) * (siteTarget q (n+2) - Real.log (n+2 : ℕ)))) := by
  have h := siteReading_limit g (1 : Char 1) hn
  rw [siteTarget_prime (by omega : 1 < n) hp] at h
  have hh := (((siteReading_limit g χ (by omega : 3 ≤ n+2)).sub h).const_mul
    (n:ℝ)).sub_const ((n:ℝ) * (Real.log (n+2 : ℕ) - Real.log n))
  rw [show (n:ℝ) * (siteTarget q (n+2) - Real.log n) -
    (n:ℝ) * (Real.log (n+2 : ℕ) - Real.log n) =
    (n:ℝ) * (siteTarget q (n+2) - Real.log (n+2 : ℕ)) by ring] at hh
  exact hh

/-- The window may expand all the way to the block scale. -/
theorem cut_site (g : GRH) (χ : Char q) {n : ℕ} {B : ℝ} (hB : 0 < B)
    (hBn : B < n) (hn : 3 ≤ n) (hp : n.Prime) (hq : q < n + 2)
    (hl : 2 ≤ Real.log (n+2 : ℕ)) :
    Tendsto (fun j => cut B (centered g χ n j)) atTop
      (𝓝 (if (n+2).Prime then (1:ℝ) else 0)) := by
  have h := centered_limit g χ hn hp
  by_cases ht : (n+2).Prime
  · rw [if_pos ht]
    rw [siteTarget_prime hq ht,sub_self,mul_zero] at h
    have hw := (palm_continuous.tendsto 0).comp h
    rw [palm_zero] at hw
    refine hw.congr' ?_
    filter_upwards [(Metric.tendsto_nhds.mp h) B hB] with j hj
    rw [Real.dist_eq,sub_zero] at hj
    simp only [Function.comp_apply,cut,if_pos hj.le]
  · rw [if_neg ht]
    have he : (n:ℝ) * (siteTarget q (n+2) - Real.log (n+2 : ℕ)) < -B := by
      have hm : siteTarget q (n+2) - Real.log (n+2 : ℕ) ≤ -1 := by
        linarith only [siteTarget_nonprime (q := q) (by omega : 3 ≤ n+2) ht, hl]
      refine (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n : (0:ℝ) ≤ n)).trans_lt ?_
      linarith only [hBn]
    refine (tendsto_const_nhds (x := (0:ℝ))).congr' ?_
    filter_upwards [h.eventually (gt_mem_nhds he)] with j hj
    have hj' : centered g χ n j < -B := hj
    rw [cut,if_neg (show ¬ |centered g χ n j| ≤ B from
      fun hle => hj'.not_ge (abs_le.mp hle).1)]

def palmSum (g : GRH) (χ : Char q) (B : ℝ) (w : ℕ → ℝ) (X j : ℕ) :=
  ∑ n ∈ jumpCandidates g X j, w n * cut B (centered g χ n j)

theorem palm_sum_limit (g : GRH) :
    ∀ᶠ X : ℕ in atTop, ∀ (q : ℕ) [NeZero q], q ≤ X → ∀ (χ : Char q)
      (B : ℝ), 0 < B → B ≤ X → ∀ w : ℕ → ℝ,
      Tendsto (palmSum g χ B w X) atTop
        (𝓝 (∑ n ∈ (block X).filter (fun p => p.Prime ∧ (p+2).Prime), w n)) := by
  have hl : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually (eventually_ge_atTop 2),cutoff_le,
    eventually_ge_atTop (2:ℕ)] with X hlX hd hx
  intro q inst hq χ B hB hBX w
  have e : ((block X).filter fun p => p.Prime ∧ (p+2).Prime) =
      (survivors X).filter fun p => (p+2).Prime := by
    ext n
    rw [mem_filter,mem_filter,mem_survivors]
    constructor
    · rintro ⟨hn,hp,hp'⟩
      have hnX := (mem_Ioc.mp hn).1
      exact ⟨⟨hn,hp,OneOrdinate.MobiusScreen.hits_zero
        (lt_of_le_of_lt hd.1 (by omega : X < n+2)) hp'⟩,hp'⟩
    · exact fun h => ⟨h.1.1,h.1.2.1,h.2⟩
  rw [e,sum_filter]
  have ht : Tendsto (fun j => ∑ n ∈ survivors X, w n * cut B (centered g χ n j))
      atTop (𝓝 (∑ n ∈ survivors X, if (n+2).Prime then w n else 0)) := by
    apply tendsto_finsetSum
    intro n hn
    obtain ⟨hb,hp,_⟩ := mem_survivors.mp hn
    have hnX := (mem_Ioc.mp hb).1
    have he := hBX.trans_lt (by exact_mod_cast hnX : (X:ℝ) < n)
    have hu : 2 ≤ Real.log (n+2 : ℕ) :=
      hlX.trans (Real.log_le_log (by positivity : (0:ℝ) < X)
        (by exact_mod_cast (show X ≤ n+2 by omega)))
    simpa only [mul_ite,mul_one,mul_zero] using
      (cut_site g χ hB he (by omega) hp (by omega) hu).const_mul (w n)
  refine ht.congr' ?_
  filter_upwards [contour_partition g χ hx hq hd.1] with j hj
  rw [palmSum,hj.1]

/-- A growing Palm filter of signed GRH readings has the same exact
limit as the finite RH wheel for every admissible wheel and conductor. -/
theorem palm_wheel (rh : RiemannHypothesis) (h : AllConductorPrimorial.allConductorGRH)
    {B : ℕ → ℝ} (hB : Tendsto B atTop atTop)
    (hu : ∀ᶠ X : ℕ in atTop, B X ≤ X) :
    let g := AllConductorPrimorial.grh_iff.mp h
    ∀ᶠ X : ℕ in atTop, ∀ s : Finset OddPrime, 4 * wheel s ≤ X →
      ∀ (q : ℕ) [NeZero q], q ≤ X → ∀ χ : Char q,
      Tendsto (palmSum g χ (B X) (fun n => Real.log n * Real.log (n+2 : ℕ)) X)
        atTop (𝓝 ((X:ℝ) * signedWheel X s (guinandRow X))) := by
  intro g
  filter_upwards [hB.eventually (eventually_gt_atTop 0),hu,palm_sum_limit g,
    wheel_contour rh g 0, cutoff_le,eventually_ge_atTop (2:ℕ)] with X hb he ht hw hd hx
  intro s hs q inst hq χ
  obtain ⟨j,hj,hj'⟩ := ((hw s hs q hq χ).2.2.and (contour_partition g χ hx hq hd.1)).exists
  rw [hj,hj'.2.2.1]
  exact ht q hq χ _ hb he _

/-- Last unresolved inequality in the Fredholm version, at integer resolution. -/
theorem twins_iff_palm (g : GRH) (χ : Char q) {B : ℕ → ℝ} (hB : Tendsto B atTop atTop)
    (hu : ∀ᶠ X : ℕ in atTop, B X ≤ X) :
    Twins ↔ ∃ᶠ X : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
      1 / 2 < palmSum g χ (B X) (fun _ => 1) X j := by
  rw [← count_iff block_covers]
  have he : ∀ᶠ X : ℕ in atTop, 0 < count (block X) ↔
      ∀ᶠ j : ℕ in atTop, 1 / 2 < palmSum g χ (B X) (fun _ => 1) X j := by
    filter_upwards [hB.eventually (eventually_gt_atTop 0),hu,palm_sum_limit g,
      eventually_ge_atTop q] with X hb hx ht hq
    have hh := ht q hq χ _ hb hx (fun _ => 1)
    simp only [sum_const,nsmul_eq_mul,mul_one] at hh
    change Tendsto _ _ (𝓝 ((count (block X) : ℕ) : ℝ)) at hh
    constructor
    · intro hc
      have hl : (1:ℝ) ≤ count (block X) := by exact_mod_cast (show 1 ≤ count (block X) from hc)
      exact hh.eventually (lt_mem_nhds (by linarith : (1:ℝ)/2 < count (block X)))
    · intro hj
      by_contra! h
      have hl : (count (block X):ℝ) ≤ 0 := by exact_mod_cast h
      obtain ⟨j,h1,h2⟩ := (hj.and (hh.eventually
        (gt_mem_nhds (by linarith : (count (block X):ℝ) < 1/2)))).exists
      exact (not_lt_of_ge (le_of_lt h1)) h2
  exact ⟨fun hf => (hf.and_eventually he).mono fun _ h => h.2.mp h.1,
    fun hf => (hf.and_eventually he).mono fun _ h => h.2.mpr h.1⟩

/-- No clipping at all in the companion coordinate. -/
def fullPalm (g : GRH) (χ : Char q) (X j : ℕ) :=
  ∑ n ∈ jumpCandidates g X j, palm (centered g χ n j)

/-- The error from removing the window is uniform in the signed
readings themselves. This estimate holds even before contour convergence. -/
theorem fullPalm_error (g : GRH) (χ : Char q) (X j : ℕ) :
    0 ≤ fullPalm g χ X j - palmSum g χ X (fun _ => 1) X j ∧
    fullPalm g χ X j - palmSum g χ X (fun _ => 1) X j ≤ (X:ℝ) * Real.exp (1-X) := by
  have h (t : ℝ) : 0 ≤ palm t - cut X t ∧ palm t - cut X t ≤ Real.exp (1-X) := by
    unfold cut
    split
    · rw [sub_self]
      exact ⟨le_rfl,(Real.exp_pos _).le⟩
    · next he =>
      rw [sub_zero]
      exact ⟨(palm_bounds t).1,(palm_bounds t).2.2.trans
        (Real.exp_le_exp.mpr (sub_le_sub_left (le_of_not_ge he) _))⟩
  unfold fullPalm palmSum
  simp only [one_mul]
  rw [← sum_sub_distrib]
  refine ⟨sum_nonneg fun n _ => (h _).1, ?_⟩
  have hs : (jumpCandidates g X j).card ≤ X :=
    (card_filter_le _ _).trans_eq (PrimorialProjection.card_block X)
  refine (sum_le_sum (s := jumpCandidates g X j)
    (fun n _ => (h (centered g χ n j)).2)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (Real.exp_pos _).le

theorem fullPalm_small :
    Tendsto (fun X : ℕ => (X:ℝ) * Real.exp (1-X)) atTop (𝓝 0) := by
  have he : Tendsto (fun X : ℕ => 4 * Real.exp 1 / X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0:ℝ))) he
    (Eventually.of_forall fun X => by positivity) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with X hx
  have hp : (0:ℝ) < X := by exact_mod_cast hx
  have hs : (X:ℝ) ^ 2 ≤ 4 * Real.exp X := by
    have h : (X:ℝ)/2 ≤ Real.exp ((X:ℝ)/2) := by
      linarith only [Real.add_one_le_exp ((X:ℝ)/2)]
    have hh := pow_le_pow_left₀ (by positivity) h 2
    rw [sq (Real.exp _),← Real.exp_add,add_halves] at hh
    linarith only [hh]
  rw [Real.exp_sub,← mul_div_assoc,div_le_div_iff₀ (Real.exp_pos _) hp]
  linarith only [mul_le_mul_of_nonneg_right hs (Real.exp_pos 1).le]

/-- The full (untruncated) determinant resolves one pair, including
at sufficiently late finite contour heights on the fixed block. -/
theorem fullPalm_test (g : GRH) (χ : Char q) :
    ∀ᶠ X : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
      1 / 2 < fullPalm g χ X j ↔ 0 < count (block X) := by
  filter_upwards [palm_sum_limit g,eventually_ge_atTop q,eventually_gt_atTop (0:ℕ),
    fullPalm_small.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))]
    with X ht hq hx hsmall
  have hh := ht q hq χ X (by positivity) le_rfl (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hh
  change Tendsto _ _ (𝓝 ((count (block X) : ℕ) : ℝ)) at hh
  change (X:ℝ) * Real.exp (1-X) < 1/4 at hsmall
  filter_upwards [(Metric.tendsto_nhds.mp hh) (1/4) (by norm_num)] with j hj
  rw [Real.dist_eq] at hj
  obtain ⟨ha,hb⟩ := abs_lt.mp hj
  obtain ⟨hc,hd⟩ := fullPalm_error g χ X j
  constructor
  · intro h
    by_contra! hu
    have hl : (count (block X):ℝ) ≤ 0 := by exact_mod_cast hu
    linarith only [h,hb,hd,hl,hsmall]
  · intro h
    have hl : (1:ℝ) ≤ count (block X) := by exact_mod_cast (show 1 ≤ count (block X) from h)
    linarith only [hl,ha,hc]

run_cmd do
  for decl in [``centered_limit,
      ``cut_site,
      ``palm_sum_limit,
      ``palm_wheel,
      ``twins_iff_palm,
      ``fullPalm_error,
      ``fullPalm_small,
      ``fullPalm_test] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.PalmPrimorial
end
