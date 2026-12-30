import RiemannResearch.Analysis.UnitProbeMellinEnergy
import RiemannResearch.Analysis.UnitPoissonReadings
import RiemannResearch.Probability.SinePalmWindowLaw
import RiemannResearch.Analysis.UnitProbeDeficit
import RiemannResearch.Analysis.UnitProbeTraceJensen
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certified sine trace expansion for the unit Mellin energy target

Source: user-provided second deficit argument. The application to the
ordinary sine law is conditional on the spectral representation specified
by BandData. The finite averaging step is in UnitProbeVoidAverage. Nothing
here asserts convergence of a statistic of zeta ordinates.
-/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe
open RiemannResearch.Probability.OrderedPalm

def moment (s : Finset Center) (k : ℕ) := ∫ x, symbol s x ^ k

def logTerm (t : ℕ → ℝ) (n : ℕ) : ℝ := t (n+1) / ((n : ℝ)+1)

def logPartial (t : ℕ → ℝ) (N : ℕ) := ∑ n ∈ Finset.range N, logTerm t n

/-- The full scalar logarithm sums to the number of centers. -/
theorem moment_sum (s : Finset Center) :
    HasSum (logTerm (moment s)) (s.card : ℝ) := by
  let F (n : ℕ) (x : ℝ) := symbol s x ^ (n+1) / ((n : ℝ)+1)
  have hs (x : ℝ) : HasSum (fun n => F n x) (profile s x) := by
    have hb : |symbol s x| < 1 := by
      rw [abs_of_nonneg (symbol_nonneg s x)]
      exact (symbol_le s x).trans_lt (cap_lt_one s)
    have h := Real.hasSum_pow_div_log_of_abs_lt_one hb
    rw [show 1 - symbol s x = Real.exp (-profile s x) by unfold symbol; ring,
      Real.log_exp, neg_neg] at h
    exact h
  have hi (n : ℕ) : Integrable (F n) := (symbol_power_int s n).div_const _
  have hp (n : ℕ) (x : ℝ) : 0 ≤ F n x :=
    div_nonneg (pow_nonneg (symbol_nonneg s x) _) (by positivity)
  have hm : Integrable (fun x => ∑' n, F n x) := by
    refine (profile_int s).congr (ae_of_all _ fun x => (hs x).tsum_eq.symm)
  have h := hasSum_integral_of_dominated_convergence (F := F) (f := profile s) F
    (fun n => (hi n).aestronglyMeasurable)
    (fun n => ae_of_all _ fun x => (Real.norm_of_nonneg (hp n x)).le)
    (ae_of_all _ fun x => (hs x).summable) hm (ae_of_all _ hs)
  simp only [F,profile_mass,integral_div] at h
  exact h

def powerTrace (s : Finset Center) (w : ℕ → ℝ → ℝ) (k : ℕ) : ℝ :=
  ∑' i, (∫ x, symbol s x * w i x)^k

/-- Squared moduli of a complete compression eigenbasis. The last two
fields are the required second trace formula and Fredholm product
identification. They are explicit analytic inputs to the reduction. -/
structure BandData (sine : SineProcessExists) (s : Finset Center) where
  w : ℕ → ℝ → ℝ
  int : ∀ i, Integrable (w i)
  nonneg : ∀ i x, 0 ≤ w i x
  normalized : ∀ i, (∫ x, w i x) = 1
  resolution : ∀ᵐ x, HasSum (fun i => w i x) 1
  second : powerTrace s w 2 = sineTraceTwo s
  product_eq : HasProd (fun i => 1 - ∫ x, symbol s x * w i x) (sineTest sine s)

namespace BandData
variable {sine : SineProcessExists} {s : Finset Center} (B : BandData sine s)

theorem trace_one : powerTrace s B.w 1 = moment s 1 := by
  simpa only [powerTrace, moment, pow_one] using
    (diagonal_hasSum (symbol_int s) (symbol_nonneg s) B.int B.nonneg B.resolution).tsum_eq

theorem trace_bounds {k : ℕ} (hk : 0 < k) :
    0 ≤ powerTrace s B.w k ∧ powerTrace s B.w k ≤ moment s k := by
  refine ⟨tsum_nonneg (fun i => pow_nonneg (integral_nonneg
    (fun x => mul_nonneg (symbol_nonneg s x) (B.nonneg i x))) k),?_⟩
  exact (compression_power_trace (symbol_int s) (symbol_nonneg s)
    (fun x => (symbol_le s x).trans (cap_lt_one s).le)
    B.int B.nonneg B.normalized B.resolution hk).2

theorem terms (n : ℕ) :
    0 ≤ logTerm (powerTrace s B.w) n ∧
    logTerm (powerTrace s B.w) n ≤ logTerm (moment s) n :=
  ⟨div_nonneg (B.trace_bounds (Nat.succ_pos n)).1 (by positivity),
    div_le_div_of_nonneg_right (B.trace_bounds (Nat.succ_pos n)).2 (by positivity)⟩

theorem trace_summable : Summable (logTerm (powerTrace s B.w)) := by
  refine (moment_sum s).summable.of_norm_bounded fun n => ?_
  rw [Real.norm_of_nonneg (B.terms n).1]
  exact (B.terms n).2

theorem eigen_bounds (i : ℕ) :
    0 ≤ (∫ x, symbol s x * B.w i x) ∧ (∫ x, symbol s x * B.w i x) < 1 := by
  have h0 (x : ℝ) := mul_nonneg (symbol_nonneg s x) (B.nonneg i x)
  have h1 (x : ℝ) := mul_le_mul_of_nonneg_right (symbol_le s x) (B.nonneg i x)
  have ht := (B.int i).const_mul (cap s)
  have hi : Integrable (fun x => symbol s x * B.w i x) := by
    refine ht.mono' ((symbol_cont s).aestronglyMeasurable.mul
      (B.int i).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (h0 x)]
    exact h1 x
  refine ⟨integral_nonneg h0,(integral_mono hi ht h1).trans_lt ?_⟩
  rw [integral_const_mul, B.normalized, mul_one]
  exact cap_lt_one s

set_option maxHeartbeats 1000000 in
/-- Pass from the eigenvalue product to the absolutely convergent trace logarithm. -/
theorem fredholm : sineTest sine s = Real.exp (-(∑' n, logTerm (powerTrace s B.w) n)) := by
  let u (i : ℕ) := ∫ x, symbol s x * B.w i x
  let a (p : ℕ × ℕ) := u p.2 ^ (p.1 + 1) / ((p.1 : ℝ) + 1)
  have ha : Summable a := by
    apply (summable_prod_of_nonneg (f := a) (fun p =>
      div_nonneg (pow_nonneg (B.eigen_bounds p.2).1 _) (by positivity))).mpr
    constructor
    · intro n
      change Summable (fun i => u i ^ (n+1) / ((n:ℝ)+1))
      have hc : Summable (fun i => u i ^ (n+1)) :=
        (compression_power_trace (symbol_int s) (symbol_nonneg s)
        (fun x => (symbol_le s x).trans (cap_lt_one s).le)
        B.int B.nonneg B.normalized B.resolution (Nat.succ_pos n)).1
      exact hc.div_const _
    · simp only [a,tsum_div_const]
      exact B.trace_summable
  have hlog (i : ℕ) : HasSum (fun n => a (n,i)) (-Real.log (1-u i)) := by
    apply Real.hasSum_pow_div_log_of_abs_lt_one (x := u i)
    rw [abs_of_nonneg (B.eigen_bounds i).1]
    exact (B.eigen_bounds i).2
  have hsum : HasSum (fun i => Real.log (1-u i))
      (-(∑' n, logTerm (powerTrace s B.w) n)) := by
    have hb : Summable (fun i => ∑' n, a (n,i)) :=
      ((summable_prod_of_nonneg (f := fun p : ℕ × ℕ => a p.swap) (fun p =>
        div_nonneg (pow_nonneg (B.eigen_bounds p.1).1 _) (by positivity))).mp ha.prod_symm).2
    have he : HasSum (fun i => ∑' n, a (n,i)) (∑' n, logTerm (powerTrace s B.w) n) := by
      have hr := hb.hasSum
      rw [Summable.tsum_comm (f := fun n i => a (n,i)) ha] at hr
      simp only [a,tsum_div_const] at hr
      exact hr
    simpa only [fun i => (hlog i).tsum_eq,neg_neg] using he.neg
  exact B.product_eq.unique (Real.hasProd_of_hasSum_log
    (fun i => sub_pos.mpr (B.eigen_bounds i).2) hsum)

def correction : ℝ := (s.card : ℝ) - ∑' n, logTerm (powerTrace s B.w) n

theorem correction_sum :
    HasSum (fun n => logTerm (moment s) n - logTerm (powerTrace s B.w) n)
      B.correction :=
  (moment_sum s).sub B.trace_summable.hasSum

theorem correction_bounds :
    deficitTwo s / 2 ≤ B.correction ∧
    B.correction ≤ (s.card : ℝ) - moment s 1 := by
  constructor
  · have h := B.correction_sum
    rw [← h.tsum_eq]
    have hle := h.summable.le_tsum 1 (fun n _ => sub_nonneg.mpr (B.terms n).2)
    refine le_trans (le_of_eq ?_) hle
    simp only [logTerm, Nat.cast_one, show 1+1 = (2:ℕ) by rfl,
      show (1:ℝ)+1 = 2 by norm_num, B.second, moment, deficitTwo]
    ring
  · apply sub_le_sub_left
    have h := B.trace_summable.le_tsum 0 (fun n _ => (B.terms n).1)
    simpa only [logTerm,Nat.cast_zero,zero_add,div_one,B.trace_one] using h

theorem energy_exact :
    sineTest sine s - baseline s ^ 2 =
      Real.exp (-(s.card : ℝ)) * (Real.exp B.correction - 1) := by
  have hb : baseline s ^ 2 = Real.exp (-(s.card : ℝ)) := by
    rw [baseline,sq,← Real.exp_add]
    congr 1
    ring
  rw [B.fredholm,hb,mul_sub,mul_one,← Real.exp_add,correction]
  congr 2
  ring

include B in
theorem energy_enclosure :
    Real.exp (-(s.card : ℝ)) * (Real.exp (deficitTwo s / 2) - 1) ≤
      sineTest sine s - baseline s ^ 2 ∧
    sineTest sine s - baseline s ^ 2 ≤
      Real.exp (-(s.card : ℝ)) * (Real.exp ((s.card : ℝ) - moment s 1) - 1) := by
  rw [B.energy_exact]
  have h (x y : ℝ) (hxy : x ≤ y) :=
    mul_le_mul_of_nonneg_left (sub_le_sub (Real.exp_le_exp.mpr hxy) (le_refl (1:ℝ)))
      (Real.exp_pos (-(s.card : ℝ))).le
  exact ⟨h _ _ B.correction_bounds.1,h _ _ B.correction_bounds.2⟩

include B in
theorem positive_target (hs : s.Nonempty) : 0 < sineTest sine s - baseline s ^ 2 := by
  refine lt_of_lt_of_le ?_ B.energy_enclosure.1
  exact mul_pos (Real.exp_pos _) (sub_pos.mpr
    (Real.one_lt_exp_iff.mpr (half_pos (deficit_strict hs))))

end BandData

def logError (s : Finset Center) (N : ℕ) : ℝ :=
  moment s 1 * cap s ^ N / ((N : ℝ)+1) * (1 - cap s)⁻¹

theorem moment_majorant (s : Finset Center) (n : ℕ) :
    moment s (n+1) ≤ moment s 1 * cap s ^ n := by
  simp only [moment,pow_one,← integral_mul_const]
  refine integral_mono (symbol_power_int s n) ((symbol_int s).mul_const _) ?_
  intro x
  change symbol s x ^ (n+1) ≤ symbol s x * cap s ^ n
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (symbol_nonneg s x) (symbol_le s x) n) (symbol_nonneg s x)

theorem log_remainder {s : Finset Center} {a : ℕ → ℝ}
    (ha : ∀ n, 0 ≤ logTerm a n ∧ logTerm a n ≤ logTerm (moment s) n) (N : ℕ) :
    0 ≤ (∑' n, logTerm a n) - logPartial a N ∧
    (∑' n, logTerm a n) - logPartial a N ≤ logError s N := by
  have hsum : Summable (logTerm a) := by
    refine (moment_sum s).summable.of_norm_bounded fun n => ?_
    rw [Real.norm_of_nonneg (ha n).1]
    exact (ha n).2
  have he : (∑' n, logTerm a n) - logPartial a N = ∑' n, logTerm a (n + N) := by
    rw [← hsum.sum_add_tsum_nat_add N]
    unfold logPartial
    ring
  rw [he]
  refine ⟨tsum_nonneg fun n => (ha (n+N)).1, ?_⟩
  have hg := (hasSum_geometric_of_lt_one (cap_nonneg s) (cap_lt_one s)).mul_left
    (moment s 1 * cap s ^ N / ((N : ℝ)+1))
  refine le_trans ?_ (le_of_eq hg.tsum_eq)
  refine Summable.tsum_le_tsum ?_ ((summable_nat_add_iff N).mpr hsum) hg.summable
  intro n
  refine (ha (n+N)).2.trans ?_
  have h0 : 0 ≤ moment s (n+N+1) :=
    integral_nonneg fun x => pow_nonneg (symbol_nonneg s x) _
  unfold logTerm
  calc
    _ ≤ moment s (n+N+1) / ((N:ℝ)+1) := by
      exact div_le_div_of_nonneg_left h0 (by positivity)
        (by push_cast; linarith [show 0 ≤ (n:ℝ) from Nat.cast_nonneg _])
    _ ≤ _ := by
      have h := div_le_div_of_nonneg_right (moment_majorant s (n+N))
        (show 0 ≤ (N:ℝ)+1 by positivity)
      refine h.trans (le_of_eq ?_)
      rw [pow_add]
      ring

namespace BandData
variable {sine : SineProcessExists} {s : Finset Center} (B : BandData sine s)

theorem certified_log (N : ℕ) :
    0 ≤ (∑' n, logTerm (powerTrace s B.w) n) - logPartial (powerTrace s B.w) N ∧
    (∑' n, logTerm (powerTrace s B.w) n) - logPartial (powerTrace s B.w) N ≤ logError s N :=
  log_remainder B.terms N

theorem certified_test (N : ℕ) :
    Real.exp (-logPartial (powerTrace s B.w) N - logError s N) ≤ sineTest sine s ∧
    sineTest sine s ≤ Real.exp (-logPartial (powerTrace s B.w) N) := by
  rw [B.fredholm,Real.exp_le_exp,Real.exp_le_exp]
  constructor <;> linarith [(B.certified_log N).1,(B.certified_log N).2]

theorem single_center {q : Center} (D : BandData sine {q}) (N : ℕ) :
    (∑' n, logTerm (powerTrace {q} D.w) n) - logPartial (powerTrace {q} D.w) N ≤
    moment {q} 1 * (1 - Real.exp (-1 / Real.pi)) ^ N / ((N : ℝ)+1) *
      Real.exp (1 / Real.pi) := by
  have h := (D.certified_log N).2
  simpa only [logError,cap,Finset.card_singleton,Nat.cast_one,sub_sub_cancel,
    neg_div,Real.exp_neg,inv_inv] using h

include B in
theorem energy_cannot_vanish (hs : s.Nonempty) (h : EnergyLimit sine) :
    ¬ Tendsto (mellinEnergy s) atTop (𝓝 0) := by
  intro h0
  exact (B.positive_target hs).ne (tendsto_nhds_unique h0 (h s))

end BandData
end RiemannResearch.Analysis.UnitProbe
