import RiemannResearch.Analysis.FMZArcBalance
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
The continuous local energy has mass 2π in angular frequency. Prove this
by integrating Parseval on translates of one frequency period.
-/
noncomputable section
set_option autoImplicit false
open Filter Finset MeasureTheory AddCircle
open scoped Topology
namespace RiemannResearch.Analysis.FMZPrimeBlocks

def tau := 2 * Real.pi
def envelope (s : ℝ) := ‖∫ t in (1:ℝ)..2, kernel s t‖^2
def radius (m : ℕ) := tau * m

theorem tau_pos : 0 < tau := by unfold tau; positivity

theorem env_cont : Continuous envelope := by
  unfold envelope
  apply Continuous.pow
  apply Continuous.norm
  simp_rw [intervalIntegral.integral_of_le (show (1:ℝ) ≤ 2 by norm_num)]
  apply continuous_iff_continuousAt.mpr
  intro s
  apply MeasureTheory.tendsto_integral_filter_of_norm_le_const
  · apply Eventually.of_forall
    intro r
    apply Continuous.aestronglyMeasurable
    unfold kernel
    fun_prop
  · exact ⟨1, Eventually.of_forall fun r => ae_of_all _ fun t => by
      simp [kernel,Complex.norm_exp]⟩
  apply ae_of_all
  intro t
  exact (show Continuous (fun r => kernel r t) by unfold kernel; fun_prop).tendsto _

theorem translates (s : ℝ) : HasSum (fun n : ℤ => envelope (s - tau * n)) 1 := by
  have ha : (1 : ℝ) < 2 := by norm_num
  have hc : Continuous (kernel s) := by unfold kernel; fun_prop
  have hm : MemLp (kernel s) 2 (volume.restrict (Set.Ioc (1:ℝ) 2)) :=
    MemLp.of_bound hc.aestronglyMeasurable 1
      (ae_of_all _ fun x => by simp [kernel,Complex.norm_exp])
  have h := hasSum_sq_fourierCoeffOn ha hm
  have hn (x) : ‖kernel s x‖ = 1 := by simp [kernel,Complex.norm_exp]
  simp_rw [hn] at h
  norm_num at h
  convert h using 1
  funext n
  unfold envelope
  rw [fourierCoeffOn_eq_integral]
  have he (x : ℝ) :
      fourier (-n) (x : AddCircle ((2:ℝ)-1)) • kernel s x = kernel (s - tau*n) x := by
    unfold kernel tau
    rw [fourier_coe_apply,smul_eq_mul,← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [he]
  norm_num

def cells (m : ℕ) := (range (2 * m)).image fun i : ℕ => (m:ℤ) - i

theorem cells_top : Tendsto cells atTop atTop := by
  apply tendsto_atTop.2
  intro T
  induction T using Finset.induction_on with
  | empty => exact Eventually.of_forall (fun _ => empty_subset _)
  | @insert a T ha ih =>
    filter_upwards [ih,eventually_ge_atTop (a.natAbs + 1)] with m hm hm'
    apply insert_subset _ hm
    exact mem_image.mpr ⟨((m:ℤ)-a).toNat,mem_range.mpr (by omega),by omega⟩

theorem cells_integral (m : ℕ) :
    (∫ s in Set.Ioc 0 tau, ∑ n ∈ cells m, envelope (s - tau*n)) =
      ∫ s in Set.Ioc (-(radius m)) (radius m), envelope s := by
  let a (i : ℕ) := (i:ℝ)*tau - radius m
  have pos := tau_pos
  have hr : 0 ≤ radius m := mul_nonneg pos.le (Nat.cast_nonneg _)
  have ht (i : ℕ) : Continuous (fun s => envelope (s - tau * (((m:ℤ)-i : ℤ):ℝ))) :=
    env_cont.comp (by fun_prop)
  unfold cells
  have hinj : Set.InjOn (fun i : ℕ => (m:ℤ)-i) ↑(range (2*m)) :=
    fun i _ j _ h => by dsimp at h; omega
  simp_rw [sum_image hinj]
  rw [integral_finsetSum _ (fun i _ => (ht i).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)]
  have he (i : ℕ) (hi : i ∈ range (2*m)) :
      (∫ s in Set.Ioc 0 tau, envelope (s - tau * (((m:ℤ)-i : ℤ):ℝ))) =
        ∫ s in a i..a (i+1), envelope s := by
    rw [← intervalIntegral.integral_of_le pos.le,intervalIntegral.integral_comp_sub_right]
    congr 1 <;> unfold a radius <;> push_cast <;> ring
  rw [sum_congr rfl he,intervalIntegral.sum_integral_adjacent_intervals
    (fun i _ => env_cont.intervalIntegrable _ _),← intervalIntegral.integral_of_le (by linarith :
      -radius m ≤ radius m)]
  congr 1 <;> unfold a radius <;> push_cast <;> ring

theorem envelope_mass :
    Tendsto (fun m => ∫ s in Set.Ioc (-(radius m)) (radius m), envelope s) atTop (𝓝 tau) := by
  have ht : Tendsto (fun m => ∫ s in Set.Ioc 0 tau,
      ∑ n ∈ cells m, envelope (s - tau*n)) atTop (𝓝 (∫ _s in Set.Ioc 0 tau, (1:ℝ))) := by
    apply MeasureTheory.tendsto_integral_filter_of_norm_le_const
    · apply Eventually.of_forall
      intro m
      apply Continuous.aestronglyMeasurable
      exact continuous_finsetSum _ fun _ _ => env_cont.comp (by fun_prop)
    · refine ⟨1,Eventually.of_forall fun m => ae_of_all _ fun s => ?_⟩
      have hn (n : ℤ) : 0 ≤ envelope (s-tau*n) := sq_nonneg _
      rw [Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun n _ => hn n)]
      exact ((translates s).summable.sum_le_tsum (cells m) (fun i _ => hn i)).trans_eq
        (translates s).tsum_eq
    exact ae_of_all _ fun s => (translates s).comp cells_top
  simp_rw [cells_integral] at ht
  have he : (∫ _s in Set.Ioc 0 tau, (1:ℝ)) = tau := by
    rw [← intervalIntegral.integral_of_le tau_pos.le]
    simp
  rwa [he] at ht

open RiemannResearch.Analysis.FMZArcMargin

def localPiece (X m q a : ℕ) :=
  ∫ s in Set.Ioc (-(radius m)) (radius m),
    test (near ((a:ℝ)/q) (s/X)) * (scale X ^ 2 * power X (near ((a:ℝ)/q) (s/X)))

def localWeight (q a : ℕ) : ℝ :=
  test (near ((a:ℝ)/q) 0) * ‖(∑ b ∈ unitsBelow q, center a q ^ b) * (density q:ℂ)‖^2

def profileMass (m : ℕ) := ∫ s in Set.Ioc (-(radius m)) (radius m), envelope s
def modulusSum (m : ℕ) := ∑ q ∈ Icc 1 m, ∑ a ∈ unitsBelow q, localWeight q a
def pieces (m X : ℕ) := ∑ q ∈ Icc 1 m, ∑ a ∈ unitsBelow q, localPiece X m q a

theorem piece_limit (a m : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    Tendsto (fun X => localPiece X m q a) atTop (𝓝 (localWeight q a * profileMass m)) := by
  have ht := rational_arc a hq (radius m)
  simp only [profile, norm_mul,mul_pow, integral_const_mul] at ht
  simpa only [localWeight,profileMass,envelope,localPiece,norm_mul,mul_pow,mul_assoc] using ht

theorem pieces_limit (m : ℕ) :
    Tendsto (pieces m) atTop (𝓝 (modulusSum m * profileMass m)) := by
  unfold pieces modulusSum
  rw [sum_mul]
  apply tendsto_finsetSum
  intro q hq
  rw [sum_mul]
  apply tendsto_finsetSum
  intro a _
  exact piece_limit a m (mem_Icc.mp hq).1

theorem slow_pieces :
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧
      Tendsto (fun X => pieces (r X) X - modulusSum (r X) * profileMass (r X))
        atTop (𝓝 0) :=
  slow_exhaustion pieces (fun m => modulusSum m * profileMass m) pieces_limit

/-- Conditional major-arc limit. The arithmetic comparison and uniform
error of the prime approximation are independent of the profile integral. -/
theorem major_limit {S : ℝ} (hs : 0 < S) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    (harith : Tendsto (fun m => modulusSum m / S - constantTerm 19 100 (level m))
      atTop (𝓝 0))
    (hu : Tendsto (fun X => pieces (r X) X - modulusSum (r X) * profileMass (r X))
      atTop (𝓝 0)) :
    Tendsto (fun X => pieces (r X) X / (tau*S)) atTop
      (𝓝 (constantTerm 19 100 arithmetic)) := by
  have ha : Tendsto (fun m => modulusSum m / S) atTop (𝓝 (constantTerm 19 100 arithmetic)) := by
    simpa using harith.add (euler_limit 19 100)
  have hv : Tendsto profileMass atTop (𝓝 tau) := envelope_mass
  have ht := (hu.div_const (tau*S)).add ((ha.comp hr).mul ((hv.comp hr).div_const tau))
  have hp := tau_pos
  rw [zero_div, div_self hp.ne',mul_one,zero_add] at ht
  refine ht.congr fun X => ?_
  simp only [Function.comp_apply]
  field_simp
  ring

theorem slow_major {S : ℝ} (hs : 0 < S)
    (harith : Tendsto (fun m => modulusSum m / S - constantTerm 19 100 (level m))
      atTop (𝓝 0)) :
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧
      Tendsto (fun X => pieces (r X) X / (tau*S)) atTop
        (𝓝 (constantTerm 19 100 arithmetic)) := by
  obtain ⟨r,hr,hu⟩ := slow_pieces
  exact ⟨r,hr,major_limit hs hr harith hu⟩

/-- The analytic, arithmetic and geometric comparisons are separate hypotheses.
In particular no limit of the signed integral is assumed. -/
theorem floor_from_pieces {S : ℝ} (hs : 0 < S)
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    (E : ℕ → Set Torus) (hE : ∀ X, MeasurableSet (E X))
    (hgeom : ∀ᶠ X in atTop, signedIntegral S X (E X) = pieces (r X) X / (tau*S))
    (harith : Tendsto (fun m => modulusSum m / S - constantTerm 19 100 (level m))
      atTop (𝓝 0))
    (hu : Tendsto (fun X => pieces (r X) X - modulusSum (r X) * profileMass (r X))
      atTop (𝓝 0))
    (hi : ∀ n, LinearInput S n) (hsmall : SmallShiftInput S) :
    ∀ᶠ X in atTop, -89304/100000 < signedIntegral S X (E X)ᶜ := by
  have hm : Tendsto (fun X => signedIntegral S X (E X)) atTop
      (𝓝 (constantTerm 19 100 arithmetic)) :=
    (major_limit hs hr harith hu).congr' (hgeom.mono fun _ h => h.symm)
  apply actual_minor_floor hs hi hsmall E hE hr
  simpa [Function.comp_def] using hm.sub ((euler_limit 19 100).comp hr)

end RiemannResearch.Analysis.FMZPrimeBlocks
