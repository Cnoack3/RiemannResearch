import RiemannResearch.Analysis.RunSignIntegral
import RiemannResearch.Analysis.RunTriangleWindows
import RiemannResearch.Analysis.RunSquareLeaders
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# The harmonic criterion for cumulative prime bias

Source: user-provided argument, Prime Windows and Fixed Zeros, §4.
The endpoint correction is an equality. The time index starts at one.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns

def bias (j n : ℕ) : ℝ :=
  ∫ t in (n:ℝ)..(n:ℝ)+2, tent n t * observedSign j t

def endpointBias (j : ℕ) (x : ℝ) : ℝ :=
  ∫ t in x..x+1, (x+1-t)*observedSign j t

def totalBias (j N : ℕ) : ℝ := ∑ n ∈ Finset.range N, bias j (n+1)

theorem endpointBias_bound (j : ℕ) (x : ℝ) : |endpointBias j x| ≤ 1 := by
  have h : ∀ t ∈ uIoc x (x+1), ‖(x+1-t)*observedSign j t‖ ≤ (1:ℝ) := by
    rw [uIoc_of_le (by linarith : x ≤ x+1)]
    intro t ht
    rw [Real.norm_eq_abs,abs_mul,observedSign_abs,mul_one,abs_of_nonneg (by linarith [ht.2])]
    linarith [ht.1]
  simpa [endpointBias] using intervalIntegral.norm_integral_le_of_norm_le_const h

theorem sign_interval (j : ℕ) (x y : ℝ) : IntervalIntegrable (observedSign j) volume x y :=
  interval_of_unit (observedSign_measurable j) (fun t => (observedSign_abs j t).le) x y

theorem bias_split (j n : ℕ) :
    bias j n = signIntegral j (n+1) - signIntegral j n +
      endpointBias j (n+1) - endpointBias j n := by
  let x := (n:ℝ)
  have hi := sign_interval j
  have hc : Continuous (tent x) := by unfold tent; fun_prop
  have h₁ : (∫ t in x..x+1, tent x t * observedSign j t) =
      (∫ t in x..x+1, observedSign j t) - endpointBias j x := by
    unfold endpointBias
    rw [← intervalIntegral.integral_sub (hi _ _) ((hi _ _).continuousOn_mul
      (show Continuous (fun t => x+1-t) by fun_prop).continuousOn)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith : x ≤ x+1)]
    intro t ht
    dsimp only [tent]
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2),max_eq_right (by linarith [ht.1])]
    ring
  have h₂ : (∫ t in x+1..x+2, tent x t * observedSign j t) = endpointBias j (x+1) := by
    unfold endpointBias
    rw [show x+1+1=x+2 by ring]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith : x+1 ≤ x+2)]
    intro t ht
    dsimp only [tent]
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1),max_eq_right (by linarith [ht.2])]
    ring
  change (∫ t in x..x+2, tent x t * observedSign j t) =
    signIntegral j (x+1) - signIntegral j x + endpointBias j (x+1) - endpointBias j x
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((hi x (x+1)).continuousOn_mul hc.continuousOn)
    ((hi (x+1) (x+2)).continuousOn_mul hc.continuousOn),h₁,h₂]
  unfold signIntegral
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 1 x) (hi x (x+1))]
  ring

theorem totalBias_eq (j N : ℕ) :
    totalBias j N = signIntegral j (N+1) + endpointBias j (N+1) - endpointBias j 1 := by
  induction N with
  | zero => simp [totalBias,signIntegral]
  | succ N ih =>
    unfold totalBias at ih ⊢
    rw [Finset.sum_range_succ,ih,bias_split,Nat.cast_succ]
    ring

theorem bias_probability (j n : ℕ) :
    bias j n = 2*(∫ t in {t ∈ Icc (n:ℝ) (n+2) | runPrimeSum j t ≤ runMain j t}, tent n t)-1 := by
  let S := {t | 0 ≤ runReading j t}
  have hs : MeasurableSet S := measurableSet_le measurable_const (reading_measurable j)
  let I := Icc (n:ℝ) (n+2)
  have hi : IntegrableOn (tent n) I := tent_integrable _ (by
    rw [show I = Icc (n:ℝ) (n+2) from rfl,Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have he : {t ∈ Icc (n:ℝ) (n+2) | runPrimeSum j t ≤ runMain j t} = I ∩ S := by
    ext t
    simp [I,S,runReading_nonneg_iff]
  have hf : (fun t => tent n t * observedSign j t) =
      fun t => 2*S.indicator (tent n) t - tent n t := by
    funext t
    by_cases h : 0 ≤ runReading j t <;> simp [observedSign,S,Set.indicator,h]
    ring
  rw [bias,intervalIntegral.integral_of_le (by linarith : (n:ℝ) ≤ n+2),
    ← integral_Icc_eq_integral_Ioc,hf,he]
  rw [integral_sub ((hi.indicator hs).const_mul (2:ℝ)) hi,integral_const_mul,
    setIntegral_indicator hs,tent_unit]

def PositiveBias (j : ℕ) := ∀ C : ℝ, ∃ N : ℕ, C < totalBias j N
def PositivePrimitive (j : ℕ) := ∀ C : ℝ, ∃ X : ℝ, 1 ≤ X ∧ C < signIntegral j X

theorem bias_iff_primitive (j : ℕ) : PositiveBias j ↔ PositivePrimitive j := by
  constructor
  · intro h C
    obtain ⟨N,hn⟩ := h (C+2)
    refine ⟨N+1,by linarith [Nat.cast_nonneg (α:=ℝ) N],?_⟩
    rw [totalBias_eq] at hn
    linarith [(abs_le.mp (endpointBias_bound j (N+1))).2,
      (abs_le.mp (endpointBias_bound j 1)).1]
  · intro h C
    obtain ⟨X,hX,hc⟩ := h (C+3)
    let N := ⌊X⌋₊
    have h₁ : (N:ℝ) ≤ X := Nat.floor_le (by linarith)
    have h₂ : X < N+1 := Nat.lt_floor_add_one X
    have hle := integral_unit (f:=observedSign j)
      (fun t => (observedSign_abs j t).le) X (N+1)
    rw [abs_of_pos (sub_pos.mpr h₂),abs_le] at hle
    refine ⟨N,?_⟩
    rw [totalBias_eq]
    unfold signIntegral at hc ⊢
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (sign_interval j 1 X) (sign_interval j X (N+1)),
      (abs_le.mp (endpointBias_bound j (N+1))).1,(abs_le.mp (endpointBias_bound j 1)).2]

theorem no_bias_of_peak {j : ℕ} (hj : 4 ≤ j) (hp : UniquePeak j) :
    ¬PositiveBias j := by
  rw [bias_iff_primitive]
  obtain ⟨C,hC⟩ := bounded_signIntegral hj hp
  intro h
  obtain ⟨X,hX,he⟩ := h C
  exact he.not_ge ((le_abs_self _).trans (hC X hX))

theorem positiveBias_of_RH (h : RiemannHypothesis) {j : ℕ} (hj : 4 ≤ j) :
    PositiveBias j := by
  rw [bias_iff_primitive]
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((prime_limit_of_RH h hj).eventually
    (Ioi_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  intro C
  let X := max (max 1 T) (C-signIntegral j T+T+1)
  have hx : 1 ≤ X := (le_max_left _ T).trans (le_max_left _ _)
  have ht : T ≤ X := (le_max_right 1 _).trans (le_max_left _ _)
  have hc : C-signIntegral j T+T+1 ≤ X := le_max_right _ _
  have he : (∫ t in T..X, observedSign j t) = X-T := by
    have hh : (∫ t in T..X, observedSign j t) = ∫ _t in T..X, (1:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht]
      intro t h'
      exact if_pos (le_of_lt (hT t h'.1))
    rw [hh,intervalIntegral.integral_const,smul_eq_mul,mul_one]
  refine ⟨X,hx,?_⟩
  unfold signIntegral at hc ⊢
  linarith [intervalIntegral.integral_add_adjacent_intervals
    (sign_interval j 1 T) (sign_interval j T X)]

theorem square_bias_iff_RH :
    (∀ C : ℝ, ∃ M : ℕ, C < harmonicMass (fun m => PositiveBias (m^2)) M) ↔
      RiemannHypothesis := by
  classical
  constructor
  · intro h
    by_contra hn
    obtain ⟨C,hC⟩ := exceptional_harmonic hn
    obtain ⟨M,hM⟩ := h C
    have sub : squareHead (fun m => PositiveBias (m^2)) M ⊆ squareHead exceptional M := by
      intro m hm
      obtain ⟨⟨hl,hu⟩,he⟩ := mem_squareHead.mp hm
      exact mem_squareHead.mpr ⟨⟨hl,hu⟩,fun hp => no_bias_of_peak (by nlinarith : 4 ≤ m^2) hp he⟩
    exact hM.not_ge ((Finset.sum_le_sum_of_subset_of_nonneg (f:=fun m : ℕ => 1/(m:ℝ))
      sub (fun m _ _ => div_nonneg zero_le_one (Nat.cast_nonneg m))).trans (hC M))
  · intro h C
    by_contra! hC
    apply Real.not_summable_one_div_natCast
    apply summable_of_sum_le (c:=C+1) (fun i => by dsimp; positivity)
    intro F
    let M := F.sup id
    have sub : F ⊆ squareHead (fun m => PositiveBias (m^2)) M ∪ Finset.range 2 := by
      intro m hm
      rcases lt_or_ge m 2 with hl|hl
      · exact Finset.mem_union_right _ (Finset.mem_range.mpr hl)
      exact Finset.mem_union_left _ (mem_squareHead.mpr ⟨⟨hl,Finset.le_sup (f:=id) hm⟩,
        positiveBias_of_RH h (by nlinarith : 4 ≤ m^2)⟩)
    have hd : Disjoint (squareHead (fun m => PositiveBias (m^2)) M) (Finset.range 2) :=
      Finset.disjoint_left.mpr fun _ hm hn =>
        (Finset.mem_range.mp hn).not_ge (mem_squareHead.mp hm).1.1
    apply (Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)).trans
    rw [Finset.sum_union hd]
    exact add_le_add (hC M) (by norm_num [Finset.sum_range_succ])

theorem square_primitive_iff_RH :
    (∀ C : ℝ, ∃ M : ℕ, C < harmonicMass (fun m => PositivePrimitive (m^2)) M) ↔
      RiemannHypothesis := by
  simp_rw [← bias_iff_primitive]
  exact square_bias_iff_RH

#print axioms square_bias_iff_RH

end RiemannResearch.Analysis.PrimeRuns
