import RiemannResearch.Analysis.JacobiMinorEnergy
import RiemannResearch.Analysis.JacobiMellinArcs
import RiemannResearch.Analysis.JacobiMaskedCopy
import RiemannResearch.Analysis.GuinandTensorJump
import RiemannResearch.Analysis.GuinandStability
import RiemannResearch.Analysis.OrdinateJacobi
import RiemannResearch.Analysis.OrdinateBandResolvent
import RiemannResearch.Analysis.TwinDeltaVariation
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.CalibratedTwins
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# The signed sinc surplus of the Jacobi twin starts

Source: the user's Jacobi_Minor_Arc_Energy.pdf, p. 7, for the definitions
of W and P and the signed estimate. We evaluate the finite integral,
bound the surplus, and transfer a strict limsup directly to twin mass
on actual stable packets. The strict limsup itself remains open.
-/
noncomputable section
open Finset MeasureTheory Filter Zeta23
open scoped ComplexConjugate Topology
namespace RiemannResearch.Analysis.JacobiGap
open OrdinateJacobi TwinDelta TwinPowerTransfer CalibratedTwins

def starts (X : ℕ) := (block X).filter fun n => n.Prime ∧ (n+2).Prime

def signedKernel (T u : ℝ) := if u = 0 then T else Real.sin (T*u) / u

def firstWeight (X : ℕ) := massScale X * ∑ p ∈ starts X, (p : ℝ) / X

def sincCost (X : ℕ) (T : ℝ) := (massScale X)^2 / Real.pi *
  ∑ p ∈ starts X, ∑ q ∈ starts X, signedKernel T (Real.log ((p : ℝ) / q))

def surplus (S : ℝ) (X : ℕ) (T : ℝ) := 2*S*firstWeight X - sincCost X T

theorem starts_card (X : ℕ) : (starts X).card = delta X := rfl

theorem wave_starts (X : ℕ) (t : ℝ) :
    twinWave X t = ∑ p ∈ starts X, mellinTest X t p := by
  unfold starts twinWave
  rw [sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : p.Prime ∧ (p+2).Prime <;> simp [bit,h]

variable {X p q : ℕ} {S T : ℝ}

private theorem site_pos (hp : p ∈ starts X) : 0 < (p : ℝ) := by
  have h := (mem_filter.mp hp).2.1.pos
  exact_mod_cast h

theorem firstWeight_bounds (hx : 0 < X) :
    twinMass X ≤ firstWeight X ∧ firstWeight X ≤ 2*twinMass X := by
  have hx' : 0 < (X : ℝ) := by exact_mod_cast hx
  have h₁ : ∑ p ∈ starts X, (1 : ℝ) ≤ ∑ p ∈ starts X, (p : ℝ) / X := by
    refine sum_le_sum fun p hp => (le_div_iff₀ hx').mpr ?_
    rw [one_mul]
    exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1.le
  have h₂ : ∑ p ∈ starts X, (p : ℝ) / X ≤ ∑ p ∈ starts X, (2 : ℝ) := by
    refine sum_le_sum fun p hp => (div_le_iff₀ hx').mpr ?_
    exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).2
  simp only [sum_const,starts_card,nsmul_eq_mul,mul_one] at h₁ h₂
  refine ⟨mul_le_mul_of_nonneg_left h₁ (massScale_nonneg X),?_⟩
  exact (mul_le_mul_of_nonneg_left h₂ (massScale_nonneg X)).trans_eq (by
    unfold twinMass
    ring)

private theorem phase_product (hx : 0 < X) (hp : p ∈ starts X) (hq : q ∈ starts X)
    (t : ℝ) : (mellinTest X t p * conj (mellinTest X t q)).re =
      Real.cos (t * Real.log ((p : ℝ) / q)) := by
  have hx' : (X : ℝ) ≠ 0 := by positivity
  have hl : Real.log ((p : ℝ)/q) =
      Real.log ((p : ℝ)/X) - Real.log ((q : ℝ)/X) := by
    rw [Real.log_div (site_pos hp).ne' (site_pos hq).ne',
      Real.log_div (site_pos hp).ne' hx',Real.log_div (site_pos hq).ne' hx']
    ring
  have he : mellinTest X t p * conj (mellinTest X t q) =
      Complex.exp (↑(t * Real.log ((p : ℝ)/q)) * Complex.I) := by
    unfold mellinTest
    rw [← Complex.exp_conj,← Complex.exp_add,hl]
    congr 1
    simp only [map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_mul,Complex.ofReal_sub]
    ring
  rw [he,Complex.exp_ofReal_mul_I_re]

theorem wave_norm_sq (hx : 0 < X) (t : ℝ) :
    ‖twinWave X t‖^2 =
      ∑ p ∈ starts X, ∑ q ∈ starts X, Real.cos (t * Real.log ((p : ℝ)/q)) := by
  have he : ‖twinWave X t‖^2 = (twinWave X t * conj (twinWave X t)).re := by
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
  rw [he,wave_starts,map_sum,sum_mul,Complex.re_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [mul_sum,Complex.re_sum]
  exact sum_congr rfl fun q hq => phase_product hx hp hq t

theorem kernel_integral (ht : 0 ≤ T) (u : ℝ) :
    (∫ t in Set.Icc (-T) T, Real.cos (t*u)) = 2 * signedKernel T u := by
  by_cases hu : u = 0
  · subst u
    simp only [signedKernel,if_true,mul_zero,Real.cos_zero,setIntegral_const,
      Real.volume_real_Icc,max_eq_left (by linarith : 0 ≤ T - -T),smul_eq_mul]
    ring
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => Real.sin (t*u) / u) (Real.cos (x*u)) x := by
    have h := (((hasDerivAt_id' x).mul_const u).sin).div_const u
    simpa only [one_mul,mul_div_cancel_right₀ _ hu] using h
  have hi : IntervalIntegrable (fun t : ℝ => Real.cos (t*u)) volume (-T) T :=
    (show Continuous (fun t : ℝ => Real.cos (t*u)) by fun_prop).intervalIntegrable _ _
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : -T ≤ T),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi]
  rw [signedKernel,if_neg hu,neg_mul,Real.sin_neg]
  ring

theorem sincCost_eq (hx : 0 < X) (ht : 0 ≤ T) :
    sincCost X T = (massScale X)^2 / (2*Real.pi) * fourSiteEnergy X T := by
  let g := fun (p q : ℕ) (t : ℝ) => Real.cos (t * Real.log ((p : ℝ)/q))
  have h (p q : ℕ) : IntegrableOn (g p q) (Set.Icc (-T) T) :=
    (show Continuous (g p q) by unfold g; fun_prop).integrableOn_Icc
  have hg (p : ℕ) : IntegrableOn (fun t => ∑ q ∈ starts X, g p q t) (Set.Icc (-T) T) :=
    integrable_finsetSum _ fun q _ => h p q
  have he : fourSiteEnergy X T =
      2 * ∑ p ∈ starts X, ∑ q ∈ starts X, signedKernel T (Real.log ((p : ℝ) / q)) := by
    unfold fourSiteEnergy
    simp_rw [wave_norm_sq hx]
    rw [integral_finsetSum _ (fun p _ => hg p),mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [integral_finsetSum _ (fun q _ => h p q),mul_sum]
    exact sum_congr rfl fun q _ => kernel_integral ht _
  rw [sincCost,he]
  field_simp

theorem sincCost_bounds (hx : 0 < X) (ht : 0 ≤ T) :
    0 ≤ sincCost X T ∧ sincCost X T ≤ T / Real.pi * (twinMass X)^2 := by
  have hi : IntegrableOn (fun t => ‖twinWave X t‖^2) (Set.Icc (-T) T) :=
    ((twinWave_continuous X).norm.pow 2).integrableOn_Icc
  have hu : fourSiteEnergy X T ≤ 2*T*(delta X : ℝ)^2 := by
    have hc : IntegrableOn (fun _ : ℝ => (delta X : ℝ)^2) (Set.Icc (-T) T) :=
      continuous_const.integrableOn_Icc
    have he := integral_mono hi hc fun t =>
      pow_le_pow_left₀ (norm_nonneg _) (twinWave_bound X t) 2
    rw [setIntegral_const,Real.volume_real_Icc,max_eq_left (by linarith : 0 ≤ T - -T),
      smul_eq_mul,show T - -T = 2*T by ring] at he
    exact he
  rw [sincCost_eq hx ht]
  have hp : 0 ≤ (massScale X)^2 / (2*Real.pi) := by positivity
  refine ⟨mul_nonneg hp (integral_nonneg fun _ => sq_nonneg _),?_⟩
  exact (mul_le_mul_of_nonneg_left hu hp).trans_eq (by unfold twinMass; field_simp)

theorem surplus_bounds (hx : 0 < X) (hs : 0 < S) (ht : 0 ≤ T) :
    (2*S - T/Real.pi*twinMass X)*twinMass X ≤ surplus S X T ∧
    surplus S X T ≤ 4*S*twinMass X := by
  have hw := firstWeight_bounds hx
  have he := sincCost_bounds hx ht
  unfold surplus
  constructor
  · linarith only [he.2,mul_le_mul_of_nonneg_left hw.1 hs.le]
  · linarith only [he.1,mul_le_mul_of_nonneg_left hw.2 hs.le]

theorem sparse_surplus (hx : 1 < X) (hs : 0 < S) (ht : 0 ≤ T) (hd : 0 < delta X)
    (h : T * twinMass X < 2 * Real.pi * S) : 0 < surplus S X T := by
  have hm : 0 < twinMass X := by
    unfold twinMass massScale
    have hl := Real.log_pos (by exact_mod_cast hx : (1 : ℝ) < X)
    positivity
  apply lt_of_lt_of_le _ (surplus_bounds (by omega : 0 < X) hs ht).1
  refine mul_pos (sub_pos.mpr ?_) hm
  rw [div_mul_eq_mul_div,(div_lt_iff₀ Real.pi_pos)]
  linarith only [h]

/-- Direct input from the clipped packet, with a common two-site mask. -/
def packetStarts (X : ℕ) (r : ℕ → ℝ) :=
  (block X).filter fun n => n ∈ supportBits X r ∧ n+2 ∈ supportBits X r

def packetSurplus (S : ℝ) (X : ℕ) (T : ℝ) (r : ℕ → ℝ) :=
  let A := packetStarts X r
  2*S*(massScale X * ∑ p ∈ A, (p : ℝ)/X) -
    (massScale X)^2 / Real.pi *
      ∑ p ∈ A, ∑ q ∈ A, signedKernel T (Real.log ((p : ℝ)/q))

theorem packet_surplus_eq {r : ℕ → ℝ} (hr : Recovered X r) (S T : ℝ) :
    packetSurplus S X T r = surplus S X T := by
  have he : packetStarts X r = starts X := by
    ext n
    simp only [packetStarts,starts,mem_filter,support_mem hr,block,mem_Ioc]
    constructor
    · exact fun h => ⟨h.1,h.2.1.2.2,h.2.2.2.2⟩
    · rintro ⟨⟨hn,hm⟩,ha,hb⟩
      exact ⟨⟨hn,hm⟩,⟨hn,by omega,ha⟩,by omega,by omega,hb⟩
  unfold packetSurplus
  rw [he]
  rfl

/-- A positive real limsup supplies a strict positive frequent cut.
The unbounded-below convention for real infima cannot create a positive value. -/
private theorem positive_cut {f : ℕ → ℝ} (h : 0 < limsup f atTop) :
    ∃ b : ℝ, 0 < b ∧ ∃ᶠ X in atTop, b < f X := by
  let U := {a : ℝ | ∀ᶠ X in atTop, f X ≤ a}
  change 0 < sInf U at h
  have hb : BddBelow U := by
    by_contra hu
    rw [Real.sInf_of_not_bddBelow hu] at h
    exact lt_irrefl _ h
  obtain ⟨b,hb₁,hb₂⟩ := exists_between h
  refine ⟨b,hb₁,?_⟩
  intro he
  have hu : b ∈ U := he.mono fun _ hx => le_of_not_gt hx
  exact (not_le.mpr hb₂) (csInf_le hb hu)

/-- No arc asymptotic or capture hypothesis is needed for this implication.
The strict limsup is the missing arithmetic hypothesis. -/
theorem actual_surplus_forces (rh : RiemannHypothesis) {η : ℕ → ℝ} {P : ℕ → Packet}
    (hp : ∀ᶠ X in atTop, 0 < η X ∧ Near X (η X) (P X))
    (hs : 0 < S) {height : ℕ → ℝ} (ht : ∀ᶠ X in atTop, 0 ≤ height X)
    (h : 0 < limsup (fun X => packetSurplus S X (height X)
      (read X (η X) (P X))) atTop) :
    (∃ c : ℝ, 0 < c ∧ ∃ᶠ X in atTop, c ≤ twinMass X) ∧
      Twins ∧ ∃ᶠ X : ℕ in atTop, delta (X+1) < delta X := by
  obtain ⟨b,hb,hf⟩ := positive_cut h
  have hr : ∀ᶠ X in atTop, Recovered X (read X (η X) (P X)) := by
    filter_upwards [hp,uniform_ball rh] with X hX hu
    exact hu _ hX.1 _ hX.2
  have hm : ∃ᶠ X in atTop, b/(4*S) ≤ twinMass X := by
    apply (((hf.and_eventually hr).and_eventually ht).and_eventually
      (eventually_gt_atTop (0 : ℕ))).mono
    rintro X ⟨⟨⟨hpos,hR⟩,hT⟩,hX⟩
    rw [packet_surplus_eq hR] at hpos
    rw [div_le_iff₀ (by positivity : 0 < 4*S),mul_comm]
    exact hpos.le.trans (surplus_bounds hX hs hT).2
  have hc : 0 < b/(4*S) := by positivity
  have htw : Twins := by
    rw [← actual_copy ℂ rh hp]
    apply (hm.and_eventually hr).mono
    rintro X ⟨hm',hR⟩
    rw [gain_iff ℂ hR]
    by_contra! hz
    rw [twinMass,Nat.eq_zero_of_le_zero hz,Nat.cast_zero,mul_zero] at hm'
    exact (not_le.mpr hc) hm'
  exact ⟨⟨_,hc,hm⟩,htw,twins_iff_falls.mp htw⟩

run_cmd do
  for decl in [``firstWeight_bounds,``wave_norm_sq,``kernel_integral,``sincCost_eq,
      ``sincCost_bounds,``surplus_bounds,``sparse_surplus,``packet_surplus_eq,
      ``actual_surplus_forces] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.JacobiGap
end
