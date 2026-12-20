import RiemannResearch.Analysis.FZCappedResonance
import RiemannResearch.Analysis.BandFlatLimit
import RiemannResearch.Analysis.MontgomeryPrimeLogFourier
import RiemannResearch.Analysis.TentFourierIntegral
import RiemannResearch.Analysis.TentFourierInversion
import Mathlib.Tactic

/-!
# Integrating the prime-power majorant below frequency one

Each translated tent has total mass D. On a short interval use the
upper endpoint to majorize one factor of Λ. The other factor has the
logarithmic distribution controlled by primeLogCDF_error. The central
interval is left out here and treated separately.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped BigOperators Topology ArithmeticFunction
namespace RiemannResearch.Analysis.AnnularPairs
open MontgomeryPrimeTrace MarkedFourierTail TentFourierInversion TentFourierIntegral

private theorem shifted_tent {D a b : ℝ} (hd : 0 ≤ D) (hab : a ≤ b) (c : ℝ) :
    (∫ x in a..b, tentTransform D (x-c)) ≤ D := by
  have hm : (∫ x : ℝ, tentTransform D x) = D := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal (μ := volume) (f := tentTransform D)]
    simpa only [mul_zero, Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,
      tent,abs_zero,sub_zero,max_eq_left hd] using integral_tentTransform_phase D hd 0
  rw [intervalIntegral.integral_comp_sub_right,intervalIntegral.integral_of_le
    (sub_le_sub_right hab c)]
  exact (setIntegral_le_integral (tentTransform_integrable_complex D).re
    (Eventually.of_forall fun x => tentTransform_nonneg D x)).trans_eq hm

theorem edge_packet_coeff {T l r : ℝ} (ht : 1 < T) (hlr : l ≤ r) :
    (∑ n ∈ resonantSet T l r, (Λ n:ℝ)^2 / ((n:ℝ) * Real.log T^2)) ≤
      r * (primeLogCDF T r - primeLogCDF T l) := by
  have hL := Real.log_pos ht
  have hmon := Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le ht.le hlr)
  have hsum : primeLogCDF T r - primeLogCDF T l =
      (∑ n ∈ resonantSet T l r, (Λ n:ℝ) / (n:ℝ)) / Real.log T := by
    have h1 : Finset.Ioc 0 ⌊T^r⌋₊ = Finset.Ioc 0 ⌊T^l⌋₊ ∪ resonantSet T l r := by
      ext n
      simp only [resonantSet,Finset.mem_union,Finset.mem_Ioc]
      omega
    have h2 : Disjoint (Finset.Ioc 0 ⌊T^l⌋₊) (resonantSet T l r) := by
      refine Finset.disjoint_left.mpr fun n hn hm => ?_
      exact (Finset.mem_Ioc.mp hm).1.not_ge (Finset.mem_Ioc.mp hn).2
    rw [primeLogCDF,primeLogCDF,h1,Finset.sum_union h2,add_div,add_sub_cancel_left]
  rw [hsum,Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  obtain ⟨hnl,hnr⟩ := Finset.mem_Ioc.mp hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hnl
  have hlog := Real.log_le_log hn' ((Nat.le_floor_iff
    (Real.rpow_pos_of_pos (zero_lt_one.trans ht) r).le).mp hnr)
  rw [Real.log_rpow (zero_lt_one.trans ht)] at hlog
  have hΛ := (ArithmeticFunction.vonMangoldt_le_log (n:=n)).trans hlog
  have h := mul_le_mul_of_nonneg_left hΛ (ArithmeticFunction.vonMangoldt_nonneg (n:=n))
  field_simp
  linarith only [h]

theorem packet_integral {T l r a b : ℝ} (ht : 1 < T) (hlr : l ≤ r) (hab : a ≤ b) :
    (∫ x in a..b, packetPower T l r x) / flatBandMass T ≤
      r * (primeLogCDF T r - primeLogCDF T l) := by
  have hD := flatBandMass_pos ht
  let w (n : ℕ) := (Λ n:ℝ)^2 / ((n:ℝ) * Real.log T^2)
  have hpos (n : ℕ) (hn : n ∈ resonantSet T l r) : 0 < n :=
    Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hn).1
  have hi (n : ℕ) (hn : n ∈ resonantSet T l r) :
      IntervalIntegrable (fun x => resonance T x n ^ 2) volume a b := by
    simp_rw [resonance_square ht _ (hpos n hn),flatTent_eq_sinc]
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  unfold packetPower
  rw [intervalIntegral.integral_finsetSum hi, div_le_iff₀ hD]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (edge_packet_coeff ht hlr) hD.le)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun n hn => ?_
  simp_rw [resonance_square ht _ (hpos n hn)]
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (shifted_tent hD.le hab _) (by positivity)

theorem primeLogCDF_limit {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun T => primeLogCDF T x) atTop (𝓝 x) := by
  have h : Tendsto (fun T => primeLogCDF T x - x) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (Real.tendsto_log_atTop.const_div_atTop (Real.log 4+4))
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
    exact (Real.norm_eq_abs _).trans_le (primeLogCDF_error ht hx)
  simpa using h.add_const x

theorem centerRadius_zero : Tendsto centerRadius atTop (𝓝 0) :=
  by
    unfold centerRadius
    simp only [sq]
    exact tendsto_const_nhds.div_atTop
      (Real.tendsto_log_atTop.atTop_mul_atTop₀ Real.tendsto_log_atTop)

/-- A bound outside the moving central interval, before sending the
padding and the multiplicative slack to zero. -/
theorem trimmed_padded (hRH : RiemannHypothesis) {a b η : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) (he : 0 < η)
    {y : ℝ} (hy : 2 * (1 + η) * (b + η) * (b + η - max 0 (a - η)) < y) :
    ∀ᶠ T : ℝ in atTop,
      (∫ x in max a (centerRadius T)..b, foldedZeroPower T x) ≤ y := by
  let l := max 0 (a-η)
  let r := b+η
  have hl : 0 ≤ l := le_max_left _ _
  have hr : 0 ≤ r := by unfold r; linarith
  have hlr : l ≤ r := max_le hr (by unfold r; linarith)
  obtain ⟨C,_,hc⟩ := power_packet_bound hRH
  have htend := (((primeLogCDF_limit hr).sub (primeLogCDF_limit hl)).const_mul
    (2*(1+η)*r)).add ((landauCost_vanish C hb).const_mul (2*(1+1/η)))
  rw [mul_zero,add_zero] at htend
  filter_upwards [htend.eventually_le_const hy, eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,Real.tendsto_log_atTop.eventually_ge_atTop (4/η),
    centerRadius_zero.eventually_le_const (ha.trans_lt hab)] with T hm ht hL hη ht₀
  let z := max a (centerRadius T)
  let D := flatBandMass T
  have hD : 0 < D := flatBandMass_pos ht
  have hzb : z ≤ b := max_le hab.le ht₀
  have heL : 4 ≤ η * Real.log T := by rw [mul_comm]; exact (div_le_iff₀ he).mp hη
  have hp : IntervalIntegrable (packetPower T l r) volume z b := by
    unfold packetPower
    apply Continuous.intervalIntegrable
    apply continuous_finsetSum
    intro n hn
    have hn0 : 0 < n := Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hn).1
    simp_rw [resonance_square ht _ hn0,flatTent_eq_sinc]
    fun_prop
  let F := (1+1/η) * landauCost C T b^2
  have hconst : IntervalIntegrable (fun _ : ℝ => F) volume z b := intervalIntegrable_const
  have hu : (∫ x in z..b, foldedZeroPower T x) ≤
      ∫ x in z..b, 2*((1+η)*packetPower T l r x + F)/D :=
    intervalIntegral.integral_mono_on hzb ((folded_continuous T).intervalIntegrable z b)
      ((((hp.const_mul _).add hconst).const_mul _).div_const D) fun x hx =>
        hc ht hL he heL ha hb.le ⟨(le_max_left _ _).trans hx.1,hx.2⟩
          ((le_max_right _ _).trans hx.1)
  rw [intervalIntegral.integral_div,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hp.const_mul _) hconst,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hu
  have hwidth : b-z ≤ 1 := by linarith [show a ≤ z from le_max_left _ _]
  have hF : 0 ≤ F := by unfold F; positivity
  have hp' := mul_le_mul_of_nonneg_left (packet_integral ht hlr hzb)
    (show 0 ≤ 2*(1+η) by positivity)
  have hf := div_le_div_of_nonneg_right (mul_le_of_le_one_left hF hwidth) hD.le
  refine hu.trans (le_trans ?_ hm)
  change 2*((1+η)*(∫ x in z..b, packetPower T l r x)+(b-z)*F)/D ≤
    2*(1+η)*r*(primeLogCDF T r-primeLogCDF T l)+2*(1+1/η)*(landauCost C T b^2/D)
  dsimp only [F,D] at hf ⊢
  simp only [div_eq_mul_inv] at hp' hf ⊢
  linarith only [hp',hf]

theorem trimmed_upper (hRH : RiemannHypothesis) {a b ε : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop,
      (∫ x in max a (centerRadius T)..b, foldedZeroPower T x) ≤ 2*b*(b-a) + ε := by
  let f := fun η : ℝ => 2*(1+η)*(b+η)*(b+η-max 0 (a-η))
  have hc : Continuous f := by unfold f; fun_prop
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (2*b*(b-a))) := by
    have h := hc.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)
    simpa [ContinuousWithinAt,f,max_eq_right ha] using h
  obtain ⟨η,hη,hf⟩ := ((show ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η from self_mem_nhdsWithin).and
    (ht.eventually_lt_const (lt_add_of_pos_right _ he))).exists
  exact trimmed_padded hRH ha hab hb hη hf

/-- info: 'RiemannResearch.Analysis.AnnularPairs.packet_integral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms packet_integral

/-- info: 'RiemannResearch.Analysis.AnnularPairs.trimmed_upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms trimmed_upper

end RiemannResearch.Analysis.AnnularPairs
