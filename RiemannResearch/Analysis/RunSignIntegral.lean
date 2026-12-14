import RiemannResearch.Analysis.RunWindowLower
import RiemannResearch.Analysis.RunPositiveIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The integral of the observed prime sign

Source: user-provided argument, Prime Windows and Fixed Zeros, §4.
Sign errors lie in the small set at a strictly intermediate rate. Its
finite total measure follows from the same estimate used for the positive
integral. Choosing the phase sign zero at a node gives exact antiperiodicity.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology ENNReal
namespace RiemannResearch.Analysis.PrimeRuns
open ActualZeroOrdinate

def observedSign (j : ℕ) (t : ℝ) : ℝ := if 0 ≤ runReading j t then 1 else -1

theorem observedSign_eq (j : ℕ) (t : ℝ) :
    observedSign j t = if runPrimeSum j t ≤ runMain j t then 1 else -1 := by
  simp only [observedSign,runReading_nonneg_iff]

theorem observedSign_abs (j : ℕ) (t : ℝ) : |observedSign j t| = 1 := by
  unfold observedSign
  split <;> norm_num

theorem observedSign_measurable (j : ℕ) : Measurable (observedSign j) :=
  Measurable.ite (measurableSet_le measurable_const (reading_measurable j))
    measurable_const measurable_const

def phaseSign (w t : ℝ) : ℝ :=
  if 0 < Real.cos (t*w) then 1 else if Real.cos (t*w) < 0 then -1 else 0

theorem phaseSign_abs (w t : ℝ) : |phaseSign w t| ≤ 1 := by
  unfold phaseSign
  split_ifs <;> norm_num

theorem phaseSign_measurable (w : ℝ) : Measurable (phaseSign w) := by
  have h : Measurable (fun t : ℝ => Real.cos (t*w)) := by fun_prop
  exact Measurable.ite (measurableSet_lt measurable_const h) measurable_const
    (Measurable.ite (measurableSet_lt h measurable_const) measurable_const measurable_const)

theorem interval_of_unit {f : ℝ → ℝ} (hf : Measurable f) (hu : ∀ x, |f x| ≤ 1)
    (a b : ℝ) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  apply (integrableOn_const (C:=(1:ℝ)) (by
    rw [uIoc,Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
    hf.aestronglyMeasurable
  exact Eventually.of_forall fun x => by simpa using hu x

theorem integral_unit {f : ℝ → ℝ} (hu : ∀ x, |f x| ≤ 1) (a b : ℝ) :
    |∫ t in a..b, f t| ≤ |b-a| := by
  simpa only [Real.norm_eq_abs,one_mul] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (f:=f) (a:=a) (b:=b)
      (C:=1) (fun x _ => by simpa using hu x))

theorem phaseSign_flip {w : ℝ} (hw : 0 < w) (t : ℝ) :
    phaseSign w (t + Real.pi/w) = -phaseSign w t := by
  unfold phaseSign
  rw [add_mul,div_mul_cancel₀ _ hw.ne',Real.cos_add_pi]
  split_ifs <;> linarith

theorem phase_primitive {w : ℝ} (hw : 0 < w) (a b : ℝ) :
    |∫ t in a..b, phaseSign w t| ≤ Real.pi/w := by
  let p := Real.pi/w
  have hp : 0 < p := div_pos Real.pi_pos hw
  have hi := interval_of_unit (phaseSign_measurable w) (phaseSign_abs w)
  have e : (∫ t in a+p..b+p, phaseSign w t) = -(∫ t in a..b, phaseSign w t) := by
    rw [← intervalIntegral.integral_comp_add_right]
    simp_rw [show ∀ t, phaseSign w (t+p) = -phaseSign w t from phaseSign_flip hw]
    rw [intervalIntegral.integral_neg]
  have h₁ := intervalIntegral.integral_add_adjacent_intervals (hi a (a+p)) (hi (a+p) (b+p))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals (hi a b) (hi b (b+p))
  have h₃ := integral_unit (phaseSign_abs w) a (a+p)
  have h₄ := integral_unit (phaseSign_abs w) b (b+p)
  rw [add_sub_cancel_left,abs_of_pos hp,abs_le] at h₃ h₄
  rw [e] at h₁
  change _ ≤ p
  rw [abs_le]
  constructor <;> linarith

/-- The coefficient of the unique largest rate is isolated before passing
to the sign. The normalization c is chosen strictly below that rate. -/
theorem peak_error {j : ℕ} (hj : 4 ≤ j) (hp : UniquePeak j) :
    ∃ z ∈ modes j, 0 < rate j z ∧ ∃ c : ℝ, 0 < c ∧ c < slopeRate j ∧
      ∀ᶠ t in atTop, |runReading j t - Real.exp (t * slopeRate j) * wave j t z| ≤
        Real.exp (t * c) := by
  classical
  obtain ⟨z,hz,hd,he,hs⟩ := hp.spec
  let s := (modes j).erase z
  let r := insert 0 (s.image (rate j))
  have hn : r.Nonempty := Finset.insert_nonempty _ _
  have hlt : r.max' hn < slopeRate j := by
    have hm := r.max'_mem hn
    rcases Finset.mem_insert.mp hm with h|h
    · exact h.trans_lt hd
    obtain ⟨w,hw,h⟩ := Finset.mem_image.mp h
    obtain ⟨hne,hw'⟩ := Finset.mem_erase.mp hw
    rw [← h]
    refine lt_of_le_of_ne (rate_le_slopeRate hw') fun he' => hne ?_
    have hw'' : w ∈ leaders j (slopeRate j) := Finset.mem_filter.mpr ⟨hw',he'⟩
    simpa only [hs,Finset.mem_singleton] using hw''
  obtain ⟨c,hc,hc'⟩ := exists_between hlt
  have hc0 := lt_of_le_of_lt (Finset.le_max' r 0 (Finset.mem_insert_self _ _)) hc
  have rem := tendsto_finsetSum s (fun w hw => mode_decay j w (b:=c)
    (lt_of_le_of_lt (Finset.le_max' r _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (rate j) hw))) hc))
  rw [Finset.sum_const_zero] at rem
  have ht := ((exp_decay hc0).mul (prime_comparison j hj)).add rem
  rw [zero_mul,zero_add] at ht
  have hlim : Tendsto (fun t => Real.exp (-(t*c)) *
      (runReading j t - Real.exp (t*slopeRate j)*wave j t z)) atTop (𝓝 0) := by
    apply ht.congr'
    filter_upwards with t
    have hh := runTrace_scaled j c t
    rw [← Finset.sum_erase_add _ _ hz,he,
      show t*(slopeRate j-c) = -(t*c)+t*slopeRate j by ring,Real.exp_add] at hh
    dsimp only [s]
    linarith only [hh]
  refine ⟨z,hz,hd.trans_eq he.symm,c,hc0,hc',?_⟩
  filter_upwards [hlim.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with t ht'
  rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos (Real.exp_pos _),
    Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _),mul_one] at ht'
  exact ht'.le

theorem sign_mismatch {j : ℕ} (hj : 4 ≤ j) (hp : UniquePeak j) :
    ∃ z ∈ modes j, 0 < rate j z ∧ ∃ c : ℝ, 0 < c ∧ c < slopeRate j ∧
      ∀ᶠ t in atTop, Real.exp (t * c) < |runReading j t| →
        observedSign j t = phaseSign (freq j z) t := by
  obtain ⟨z,hz,hz',c,hc,hc',hlim⟩ := peak_error hj hp
  refine ⟨z,hz,hz',c,hc,hc',?_⟩
  have hm : (0:ℝ) < zeroMult z := by exact_mod_cast multiplicity_pos hz
  filter_upwards [hlim] with t ht
  intro he
  rw [abs_le,wave,← mul_assoc] at ht
  have hpos : 0 < Real.exp (t*slopeRate j)*(2*(zeroMult z:ℝ)) := by positivity
  unfold observedSign phaseSign
  rcases le_or_gt 0 (runReading j t) with hy|hy
  · rw [abs_of_nonneg hy] at he
    have hcos := pos_of_mul_pos_right (by linarith :
      0 < Real.exp (t*slopeRate j)*(2*(zeroMult z:ℝ))*Real.cos (t*freq j z)) hpos.le
    rw [if_pos hy,if_pos hcos]
  · rw [abs_of_neg hy] at he
    have hcos : Real.cos (t*freq j z) < 0 := by
      by_contra! h
      linarith [mul_nonneg hpos.le h]
    rw [if_neg hy.not_ge,if_neg hcos.not_gt,if_pos hcos]

theorem finite_sign_error {j : ℕ} (hj : 4 ≤ j) (hp : UniquePeak j) :
    ∃ w : ℝ, 0 < w ∧ IntegrableOn (fun t => observedSign j t - phaseSign w t) (Ici 1) := by
  obtain ⟨z,hz,_,c,hc,hc',he⟩ := sign_mismatch hj hp
  let f := fun t => observedSign j t - phaseSign (freq j z) t
  have hf : Measurable f := (observedSign_measurable j).sub (phaseSign_measurable _)
  have hh : IntegrableOn (fun t => |f t|/2) (Ici 1) := by
    refine ⟨(hf.abs.div_const _).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun t => by
        change 0 ≤ |f t|/2; positivity)).mpr ?_⟩
    refine integral_lt_top_of_smallSet hj hc.le hc' ?_ (g:=fun _ => 0)
      (fun _ => le_rfl) summable_zero ?_
    · intro t
      apply ENNReal.ofReal_le_one.mpr
      unfold f
      linarith [abs_sub (observedSign j t) (phaseSign (freq j z) t),
        observedSign_abs j t,phaseSign_abs (freq j z) t]
    · obtain ⟨T,hT⟩ := eventually_atTop.mp he
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop T] with n hn
      intro t ht h
      simp [f,hT t (hn.trans ht.1) h]
  refine ⟨freq j z,freq_pos hj hz,?_⟩
  apply (hh.const_mul (2:ℝ)).mono' hf.aestronglyMeasurable
  exact Eventually.of_forall fun t => by
    change ‖f t‖ ≤ 2*(|f t|/2)
    rw [Real.norm_eq_abs]
    linarith

def signIntegral (j : ℕ) (X : ℝ) := ∫ t in (1:ℝ)..X, observedSign j t

theorem bounded_signIntegral {j : ℕ} (hj : 4 ≤ j) (hp : UniquePeak j) :
    ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → |signIntegral j X| ≤ C := by
  obtain ⟨w,hw,hf⟩ := finite_sign_error hj hp
  let f := fun t => observedSign j t - phaseSign w t
  refine ⟨(∫ t in Ici (1:ℝ), ‖f t‖) + Real.pi/w, fun X hX => ?_⟩
  have hsub : Ioc 1 X ⊆ Ici 1 := fun _ hx => hx.1.le
  have he : |∫ t in (1:ℝ)..X, f t| ≤ ∫ t in Ici (1:ℝ), ‖f t‖ := by
    rw [intervalIntegral.integral_of_le hX,← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm f).trans (setIntegral_mono_set hf.norm
      (Eventually.of_forall fun t => norm_nonneg _) (Eventually.of_forall fun _ => @hsub _))
  unfold f at he
  rw [intervalIntegral.integral_sub
    (interval_of_unit (observedSign_measurable j) (fun t => (observedSign_abs j t).le) _ _)
    (interval_of_unit (phaseSign_measurable w) (phaseSign_abs w) _ _)] at he
  unfold signIntegral
  linarith [phase_primitive hw 1 X, abs_sub_abs_le_abs_sub
    (∫ t in (1:ℝ)..X, observedSign j t) (∫ t in (1:ℝ)..X, phaseSign w t)]

end RiemannResearch.Analysis.PrimeRuns
