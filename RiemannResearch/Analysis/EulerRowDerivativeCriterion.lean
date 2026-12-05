import RiemannResearch.Analysis.TwoEdgeRowCancellation
import RiemannResearch.Analysis.EulerCorrectedQuotient

/-!
# Integration by parts for the finite Euler rows

The finite logarithmic derivative need not satisfy the functional equation.
Its endpoint correction is retained and estimated at both endpoints. The
estimate is uniform over the rows at each fixed regular height. The only
remaining sign condition after integration by parts is on the two integrals
with the differentiated finite Euler logarithmic derivative.
-/

noncomputable section
open Complex Filter Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualInfinitePrimeTorus EulerCorrectedZeta
open Zeta23.XiPrime (xi)
open Zeta23.XiPrime.ZeroFree (differentiableAt_digamma)

private theorem norm_row_sinh {z : ℂ} (h : 0 ≤ z.re) : ‖Complex.sinh z‖ ≤ Real.exp z.re := by
  rw [Complex.sinh,norm_div,Complex.norm_ofNat]
  have ha := norm_sub_le (Complex.exp z) (Complex.exp (-z))
  rw [Complex.norm_exp,Complex.norm_exp,Complex.neg_re] at ha
  have hb : Real.exp (-z.re) ≤ Real.exp z.re := Real.exp_le_exp.mpr (by linarith)
  linarith

theorem norm_xiRowPrimitive_le {n : ℕ} (j : Fin n) {s : ℂ} (hs : (1 / 2 : ℝ) ≤ s.re) :
    ‖xiRowPrimitive (n^3) j s‖ ≤ Real.exp ((s.re-1/2) * lastLog n) / Real.log 2 := by
  let l (r : ℕ) := logCell (n^3) j (n^3+r)
  let E := Real.exp ((s.re-1/2) * lastLog n)
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hh (r : ℕ) (hr : r < n^3) :
      ‖Complex.sinh ((s-1/2) * (l r : ℂ)) / (l r : ℂ)‖ ≤ E / Real.log 2 := by
    have hlo : Real.log 2 ≤ l r := by
      unfold l logCell
      apply Real.log_le_log (by norm_num)
      exact_mod_cast (orderedPrime _).property.two_le
    have hl : 0 < l r := lt_of_lt_of_le h₂ hlo
    have he : ((s-1/2)*(l r:ℂ)).re = (s.re-1/2)*l r := by simp [Complex.mul_re]
    have ha := norm_row_sinh (z := (s-1/2)*(l r:ℂ))
      (by rw [he]; exact mul_nonneg (sub_nonneg.mpr hs) hl.le)
    rw [he] at ha
    have hb : Real.exp ((s.re-1/2)*l r) ≤ E :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (row_le_lastLog j (by omega))
        (sub_nonneg.mpr hs))
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl]
    exact (div_le_div_of_nonneg_right (ha.trans hb) hl.le).trans
      (div_le_div_of_nonneg_left (Real.exp_pos _).le h₂ hlo)
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  rw [xiRowPrimitive,norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ (show (0:ℝ) < (n^3:ℕ) by positivity)).mpr
  calc
    _ ≤ ∑ r ∈ Finset.range (n^3), ‖Complex.sinh ((s-1/2)*(l r:ℂ)) / (l r:ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ Finset.range (n^3), E / Real.log 2 :=
      Finset.sum_le_sum fun r hr => hh r (Finset.mem_range.mp hr)
    _ = _ := by simp [E,mul_comm]

private theorem euler_edge_analytic {Q : ℕ} (hQ : 1 ≤ Q) {s : ℂ} (hs : 0 < s.re)
    (hs1 : s ≠ 1) (ha : zetaApprox Q s ≠ 0) : AnalyticAt ℂ (eulerXiLogDerivative Q) s := by
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  have hpsi : AnalyticAt ℂ Complex.digamma (s/2) := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hh : 0 < (s/2).re := by simpa using (half_pos hs)
    filter_upwards [hopen.mem_nhds hh] with w hw
    exact differentiableAt_digamma hw
  have hψ : AnalyticAt ℂ (fun w : ℂ => Complex.digamma (w/2)) s :=
    AnalyticAt.comp (f := fun w : ℂ => w / 2) (x := s) hpsi analyticAt_id.div_const
  have h0 : AnalyticAt ℂ (fun w : ℂ => 1 / w) s := analyticAt_const.div analyticAt_id hs0
  have h1 : AnalyticAt ℂ (fun w : ℂ => 1 / (w-1)) s :=
    analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hs1)
  have hz := analyticAt_zetaApprox hQ hs hs1
  exact (((h0.add h1).sub analyticAt_const).add (analyticAt_const.mul hψ)).add (hz.deriv.div hz ha)

def eulerRowDerivativeReading (H : ℝ) (n : ℕ) (j : Fin n) : ℝ :=
  twoEdgeReading (fun s => xiRowPrimitive (n^3) j s *
    deriv (eulerXiLogDerivative (lastRowPrime n)) s) H

def eulerRowEndpoint (H : ℝ) (n : ℕ) (j : Fin n) : ℝ :=
  ((xiRowPrimitive (n^3) j (xiUpperEdge H (1/2)) *
    eulerXiLogDerivative (lastRowPrime n) (xiUpperEdge H (1/2))).im -
    (xiRowPrimitive (n^3) j 2 * eulerXiLogDerivative (lastRowPrime n) 2).im) / Real.pi

/-- Exact equality for all sufficiently large finite heads. Only the shared
upper-right corner has been removed. Both other endpoints are present. -/
theorem eventually_eulerRow_eq_endpoint_sub_derivative {H : ℝ} (hH : RegularRowHeight H) :
    ∀ᶠ n : ℕ in atTop, ∀ j : Fin n,
      eulerTwoEdgeRowContour H n j = eulerRowEndpoint H n j - eulerRowDerivativeReading H n j := by
  have hr := regular_xiTwoEdgeSet hH
  obtain ⟨δ,hδ,he⟩ := compact_denominator_lower (isCompact_xiTwoEdgeSet H) hr
  filter_upwards [lastRowPrime_tendsto_atTop.eventually he] with n hn j
  apply xiRowKernel_twoEdge_parts (zero_le_one.trans hH.1)
  intro s hs
  apply euler_edge_analytic (le_trans (by decide : 1 ≤ 2) (lastRowPrime_ge_two n))
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (hr s hs).1) (hr s hs).2.1
  exact norm_pos_iff.mp (hδ.trans_le (hn s hs))

/-- The finite endpoint correction tends uniformly to zero in the rows of
one fixed regular height, at the same Euler rate as the original trace error. -/
theorem eulerRowEndpoint_error {H : ℝ} (hH : RegularRowHeight H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ j : Fin n,
      |eulerRowEndpoint H n j| ≤ C * eulerRowRate n := by
  have hr := regular_xiTwoEdgeSet hH
  obtain ⟨C,hC,he⟩ := compact_quotient_error (isCompact_xiTwoEdgeSet H) hr
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2*(C / Real.log 2) / Real.pi, by positivity, ?_⟩
  filter_upwards [lastRowPrime_tendsto_atTop.eventually he] with n hn j
  let Q := lastRowPrime n
  let S := xiRowPrimitive (n^3) j
  let g := logDeriv xi
  let f := eulerXiLogDerivative Q
  have hb (s : ℂ) (hs : s ∈ xiTwoEdgeSet H) (hi : (S s * g s).im = 0) :
      |(S s * f s).im| ≤ (C / Real.log 2) * eulerRowRate n := by
    have hp : 0 < s.re := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (hr s hs).1
    have hid : g s - f s =
        deriv riemannZeta s / riemannZeta s - deriv (zetaApprox Q) s / zetaApprox Q s := by
      change logDeriv xi s - eulerXiLogDerivative Q s = _
      rw [eulerXiLogDerivative_eq Q hp (hr s hs).2.1 (hr s hs).2.2]
      ring
    have he' : ‖g s-f s‖ ≤ C * Real.exp (-s.re * lastLog n) * Real.log (2 * (Q:ℝ)) := by
      rw [hid]
      simpa only [Q,log_lastRowPrime] using hn.2 s hs
    have ha := Complex.abs_im_le_norm (S s * (g s - f s))
    have hi' : (S s * (g s - f s)).im = -(S s * f s).im := by
      rw [mul_sub,Complex.sub_im,hi,zero_sub]
    rw [hi',abs_neg,norm_mul] at ha
    apply ha.trans
    calc
      _ ≤ (Real.exp ((s.re-1/2)*lastLog n)/Real.log 2) *
            (C * Real.exp (-s.re*lastLog n) * Real.log (2*(Q:ℝ))) :=
        mul_le_mul (norm_xiRowPrimitive_le j (hr s hs).1) he' (norm_nonneg _) (by positivity)
      _ = (C/Real.log 2) * ((Real.exp ((s.re-1/2)*lastLog n) * Real.exp (-s.re*lastLog n)) *
        Real.log (2*(Q:ℝ))) := by ring
      _ = _ := by
        rw [← Real.exp_add,show (s.re-1/2)*lastLog n + -s.re*lastLog n = -(lastLog n/2) by ring]
        rfl
  obtain ⟨ht,hb0⟩ := row_primitive_endpoint_im (n^3) j H
  let T := xiUpperEdge H (1/2)
  have hT := hb T (Or.inr ⟨(1/2:ℝ),⟨le_rfl,by norm_num⟩,rfl⟩) ht
  have hB := hb 2 (Or.inl ⟨0,⟨le_rfl,zero_le_one.trans hH.1⟩,by simp [xiRightEdge]⟩) hb0
  have hl : |(S T * f T).im - (S 2 * f 2).im| ≤ 2*(C/Real.log 2)*eulerRowRate n := by
    rw [abs_le] at hT hB ⊢
    constructor <;> linarith
  change |((S T * f T).im - (S 2 * f 2).im) / Real.pi| ≤ _
  rw [abs_div,abs_of_pos Real.pi_pos]
  calc
    _ ≤ (2*(C/Real.log 2)*eulerRowRate n)/Real.pi := div_le_div_of_nonneg_right hl Real.pi_pos.le
    _ = _ := by ring

/-- The only remaining unconditional estimate would be a common lower bound
for the differentiated finite Euler integrals, with the same height and row
quantifiers as in the original problem. -/
theorem unboundedRegularEulerRowDerivativeLower_iff_RH :
    (∀ H : ℝ, ∃ q : ℚ, H ≤ (q:ℝ) ∧ RegularRowHeight (q:ℝ) ∧
      ∃ b : ℝ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ j : Fin n, b ≤ eulerRowDerivativeReading (q:ℝ) n j) ↔
    RiemannHypothesis := by
  have heq {H : ℝ} (hr : RegularRowHeight H) :
      FixedCofinalRowBound (eulerTwoEdgeRowContour H) ↔
      FixedCofinalRowBound (fun n j => -eulerRowDerivativeReading H n j) := by
    apply fixedCofinalRowBound_congr
    obtain ⟨C,_,hc⟩ := eulerRowEndpoint_error hr
    have ht : Tendsto (fun n => C * eulerRowRate n) atTop (𝓝 0) := by
      simpa using eulerRowRate_tendsto_zero.const_mul C
    have hl := ht.eventually (eventually_lt_nhds (by norm_num : (0:ℝ) < 1))
    refine ⟨1,?_⟩
    filter_upwards [hc,hl,eventually_eulerRow_eq_endpoint_sub_derivative hr] with n hn h1 he j
    rw [he j,sub_neg_eq_add,sub_add_cancel]
    exact (hn j).trans h1.le
  rw [← unboundedRegularEulerTwoEdgeRows_iff_RH]
  constructor
  · intro h H
    obtain ⟨q,hq,hr,b,hb⟩ := h H
    refine ⟨q,hq,hr,(heq hr).mpr ⟨-b,?_⟩⟩
    intro N
    obtain ⟨n,hn,hj⟩ := hb N
    exact ⟨n,hn,fun j => neg_le_neg (hj j)⟩
  · intro h H
    obtain ⟨q,hq,hr,hb⟩ := h H
    obtain ⟨B,hB⟩ := (heq hr).mp hb
    refine ⟨q,hq,hr,-B,?_⟩
    intro N
    obtain ⟨n,hn,hj⟩ := hB N
    exact ⟨n,hn,fun j => by have := hj j; dsimp at this; linarith⟩

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.eventually_eulerRow_eq_endpoint_sub_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_eulerRow_eq_endpoint_sub_derivative

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.eulerRowEndpoint_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eulerRowEndpoint_error

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.unboundedRegularEulerRowDerivativeLower_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unboundedRegularEulerRowDerivativeLower_iff_RH

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
