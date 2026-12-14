import RiemannResearch.Analysis.RunTriangleWindows
import RiemannResearch.Analysis.RunSquareLeaders
import RiemannResearch.Analysis.RunIncrementBudget
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Matching lower bound on the triangular probability

Source: user-provided argument, Prime Windows and Fixed Zeros, §5.
The zero is located on the full smooth trace, before comparison with primes.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open ActualZeroOrdinate

theorem UniquePeak.spec {j : ℕ} (hp : UniquePeak j) :
    ∃ z ∈ modes j, 0 < slopeRate j ∧ rate j z = slopeRate j ∧
      leaders j (slopeRate j) = {z} := by
  obtain ⟨z,hz,hp,hm,hu⟩ := hp
  have he := le_antisymm (rate_le_slopeRate hz) (slopeRate_le hp.le hm)
  refine ⟨z,hz,hp.trans_eq he,he,?_⟩
  rw [← he]
  exact Finset.eq_singleton_iff_unique_mem.mpr
    ⟨Finset.mem_filter.mpr ⟨hz,rfl⟩,fun w hw => hu w (Finset.mem_filter.mp hw).1
      (Finset.mem_filter.mp hw).2⟩

theorem UniquePeak.order {j : ℕ} (hp : UniquePeak j) : jetOrder j = 1 := by
  obtain ⟨z,_,_,_,he⟩ := hp.spec
  simp [jetOrder,he]

theorem peak_frequency {j : ℕ} (hj : 4 ≤ j) {z : ℂ} (hz : z ∈ modes j)
    (hp : 0 < rate j z) : 20 < freq j z := by
  obtain ⟨hh,hi,_⟩ := mem_cutoff.mp hz
  have h : 1007/50 ≤ z.im := by
    by_contra! he
    have hr := checkedBelow_evenGrid z hh hi he
    linarith [rate_lt hj hz]
  have hre := hh.2.1
  unfold freq
  nlinarith [show 0 ≤ z.re / (2*(j:ℝ)) by positivity]

private theorem phases {w : ℝ} (hw : 20 < w) (x : ℝ) :
    ∃ u v : ℝ, x+3/5 ≤ u ∧ u ≤ v ∧ v ≤ x+7/5 ∧
      Real.cos (u*w) = 1 ∧ Real.cos (v*w) = -1 := by
  have hw' : 0 < w := by linarith
  let n := ⌈((x+3/5)*w)/(2*Real.pi)⌉
  have h1 : (x+3/5)*w ≤ (n:ℝ)*(2*Real.pi) :=
    (div_le_iff₀ (by positivity)).mp (Int.le_ceil _)
  have h2 : (n:ℝ)*(2*Real.pi) < (x+3/5)*w+2*Real.pi := by
    have h' := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (((x+3/5)*w)/(2*Real.pi)))
      (show 0 < 2*Real.pi by positivity)
    rw [add_mul _ 1 (2*Real.pi),div_mul_cancel₀ _ (by positivity),one_mul] at h'
    exact h'
  refine ⟨n*(2*Real.pi)/w,(n*(2*Real.pi)+Real.pi)/w,
    (le_div_iff₀ hw').mpr h1,div_le_div_of_nonneg_right
      (le_add_of_nonneg_right Real.pi_pos.le) hw'.le,
    (div_le_iff₀ hw').mpr (by nlinarith [Real.pi_lt_four]),?_,?_⟩
  · rw [div_mul_cancel₀ _ hw'.ne',Real.cos_int_mul_two_pi]
  · rw [div_mul_cancel₀ _ hw'.ne',Real.cos_add_pi,Real.cos_int_mul_two_pi]

theorem trace_zero_in_window {j : ℕ} (hj : 4 ≤ j) (hp : UniquePeak j) :
    ∀ᶠ x : ℝ in atTop, ∃ t ∈ Icc (x+3/5) (x+7/5), traceJet j (slopeRate j) 0 t = 0 := by
  obtain ⟨z,hz,hd,he,hs⟩ := hp.spec
  have hw := peak_frequency hj hz (hd.trans_eq he.symm)
  have hm : (0:ℝ) < zeroMult z := by exact_mod_cast multiplicity_pos hz
  have hlim := leaders_approx (j:=j) (d:=slopeRate j) (fun _ h => rate_le_slopeRate h)
  simp only [leadingWave,hs,Finset.sum_singleton,wave,← traceJet_zero] at hlim
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds 0 hm))
  filter_upwards [eventually_ge_atTop T] with x hx
  obtain ⟨u,v,hu,huv,hv,hu',hv'⟩ := phases hw x
  have h₁ := hT u (by linarith)
  have h₂ := hT v (by linarith)
  rw [Real.dist_eq,sub_zero,hu',abs_lt] at h₁
  rw [Real.dist_eq,sub_zero,hv',abs_lt] at h₂
  have hc : Continuous (traceJet j (slopeRate j) 0) :=
    continuous_iff_continuousAt.mpr fun t => (traceJet_deriv _ _ 0 t).continuousAt
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc' huv hc.continuousOn
    (show (0:ℝ) ∈ Icc (traceJet j (slopeRate j) 0 v) (traceJet j (slopeRate j) 0 u)
      from ⟨by linarith [h₂.2],by linarith [h₁.1]⟩)
  exact ⟨t,⟨hu.trans ht.1,ht.2.trans hv⟩,ht'⟩

theorem trace_near_zero {j : ℕ} {d B t u : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t)
    (hz : traceJet j d 0 u = 0) (hB : ∀ v : ℝ, 0 ≤ v → |traceJet j d 1 v| ≤ B) :
    |traceJet j d 0 t| ≤ B * |t-u| := by
  have step (x y : ℝ) (hx : 0 ≤ x) (hh : x < y) :
      |traceJet j d 0 y - traceJet j d 0 x| ≤ B * (y-x) := by
    obtain ⟨z,hz',he⟩ := (traceJet_deriv j d).increment 0 hh
    rw [he]
    exact mul_le_mul_of_nonneg_right (hB z (hx.trans hz'.1.le)) (sub_nonneg.mpr hh.le)
  rcases lt_trichotomy u t with h|rfl|h
  · simpa only [hz,sub_zero,abs_of_pos (sub_pos.mpr h)] using
      (show |traceJet j d 0 t - traceJet j d 0 u| ≤ B * |t-u| by
        rw [abs_of_pos (sub_pos.mpr h)]; exact step u t hu h)
  · simp [hz]
  · rw [abs_sub_comm,abs_of_pos (sub_pos.mpr h)]
    simpa [hz] using step t u ht h

theorem smallProbability_lower {j : ℕ} (hj : 4 ≤ j) (hp : UniquePeak j)
    (hd : 1 / (j : ℝ) < slopeRate j) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * Real.exp (-(n*(slopeRate j-1/j))) ≤ smallProbability j n := by
  let d := slopeRate j
  let b := 1/(j:ℝ)
  let a := d-b
  have ha : 0 < a := sub_pos.mpr hd
  have hj' : 0 < j := by omega
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨B,hB,h⟩ := traceJet_bounded (j:=j) (d:=d) (fun _ hz => rate_le_slopeRate hz) 1
  let c := Real.exp (-(2*a))/(2*B)
  have hc : 0 < c := by unfold c; positivity
  have hl := ((exp_decay ha).comp tendsto_natCast_atTop_atTop).const_mul c
  rw [mul_zero] at hl
  have hg : Tendsto (fun n : ℕ => Real.exp (n*b)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hb)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (reading_error hj)
  refine ⟨c,hc,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (trace_zero_in_window hj hp),
    hl.eventually_le_const (by norm_num : (0:ℝ) < 1/10),hg.eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop T] with n hn hc' hg' hn'
  obtain ⟨u,⟨hu,hu'⟩,hz⟩ := hn
  let r := c * Real.exp (-(n*a))
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1/10 := hc'
  let I := Icc (u-r) (u+r)
  have hu₀ : 0 ≤ u := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hrB : B * r = Real.exp (-((n+2)*a))/2 := by
    unfold r c
    rw [show -(((n:ℝ)+2)*a) = -(2*a) + -(n*a) by ring,Real.exp_add]
    field_simp
  have hsub : I ⊆ smallSet j b n := by
    rintro t ⟨ht,ht'⟩
    have ht₁ : (n:ℝ) ≤ t := by linarith
    have ht₂ : t ≤ (n:ℝ)+2 := by linarith
    refine ⟨⟨ht₁,ht₂⟩,?_⟩
    have hf := (trace_near_zero hu₀ ((Nat.cast_nonneg _).trans ht₁) hz
      (h 1 le_rfl)).trans (mul_le_mul_of_nonneg_left
        (show |t-u| ≤ r from abs_le.mpr ⟨by linarith,by linarith⟩) hB.le)
    rw [traceJet_zero,abs_mul,abs_of_pos (Real.exp_pos _),hrB] at hf
    have htr : |runTrace j t| ≤ Real.exp (t*b)/2 := by
      apply le_of_mul_le_mul_left _ (Real.exp_pos (-(t*d)))
      calc
        _ ≤ _ := hf
        _ ≤ Real.exp (-(t*a))/2 := by
          gcongr
        _ = _ := by
          rw [← mul_div_assoc,← Real.exp_add]
          unfold a
          congr 2
          ring
    have hg'' : 2 ≤ Real.exp (t*b) :=
      hg'.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht₁ hb.le))
    linarith [hT t (hn'.trans ht₁),abs_sub_abs_le_abs_sub (runReading j t) (runTrace j t)]
  have hsmall : volume (smallSet j b n) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top :
      volume (Icc (n:ℝ) (n+2)) ≠ ⊤) (measure_mono fun _ ht => ht.1)
  have hi := tent_integrable n hsmall
  calc
    _ = ∫ _t in I, (1/2:ℝ) := by
      change r = _
      rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le (by linarith : u-r ≤ u+r)]
      ring
    _ ≤ ∫ t in I, tent n t := by
      apply setIntegral_mono_on (integrableOn_const
        (ne_top_of_le_ne_top hsmall (measure_mono hsub))) (hi.mono_set hsub) measurableSet_Icc
      rintro t ⟨ht,ht'⟩
      apply le_max_of_le_right
      have ht'' : |t - ((n:ℝ)+1)| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
      linarith
    _ ≤ _ := setIntegral_mono_set hi (Eventually.of_forall fun t => (tent_bounds n t).1)
      (Eventually.of_forall fun _ => @hsub _)

theorem log_rate_limit {j : ℕ} (hj : 4 ≤ j) (hp : UniquePeak j)
    (hd : 1 / (j : ℝ) < slopeRate j) :
    (∀ᶠ n in atTop, 0 < smallProbability j n) ∧
    Tendsto (fun n : ℕ => -Real.log (smallProbability j n) / n) atTop
      (𝓝 (slopeRate j-1/j)) := by
  let a := slopeRate j-1/j
  obtain ⟨c,hc,hl⟩ := smallProbability_lower hj hp hd
  obtain ⟨C,hC,hu⟩ := smallProbability_decay hj hd
  rw [hp.order] at hu
  simp only [Nat.cast_one,div_one] at hu
  have ht (x : ℝ) : Tendsto (fun n : ℕ => a - Real.log x / n) atTop (𝓝 a) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=a)).sub
      ((tendsto_const_nhds (x:=Real.log x)).div_atTop tendsto_natCast_atTop_atTop)
  have hpos : ∀ᶠ n in atTop, 0 < smallProbability j n :=
    hl.mono fun _ hn => lt_of_lt_of_le (by positivity) hn
  refine ⟨hpos,tendsto_of_tendsto_of_tendsto_of_le_of_le' (ht C) (ht c) ?_ ?_⟩
  · filter_upwards [hu,hpos,eventually_gt_atTop 0] with n hn hpn hn'
    have hh := Real.log_le_log hpn hn
    rw [Real.log_mul hC.ne' (Real.exp_pos _).ne',Real.log_exp] at hh
    have hnp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn'
    rw [le_div_iff₀ hnp,sub_mul,div_mul_cancel₀ _ hnp.ne']
    unfold a
    linarith
  · filter_upwards [hl,eventually_gt_atTop 0] with n hn hn'
    have hh := Real.log_le_log (by positivity) hn
    rw [Real.log_mul hc.ne' (Real.exp_pos _).ne',Real.log_exp] at hh
    have hnp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn'
    rw [div_le_iff₀ hnp,sub_mul,div_mul_cancel₀ _ hnp.ne']
    unfold a
    linarith

end RiemannResearch.Analysis.PrimeRuns
