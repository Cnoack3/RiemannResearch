import RiemannResearch.Probability.ParityRecovery
import RiemannResearch.RH.CenteredMeanSquarefreeConverse
import RiemannResearch.RH.ResidueClosureDensity
import RiemannResearch.RH.MobiusResidualFirstCoordinate
import RiemannResearch.RH.ThresholdHilbertL1
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Scale parity in the Pareto Hilbert space

Source: Christian Noack's Pareto formulation and the parity recovery question.
The positive and negative parts of a vector define finite atomic measures.
Their odd-bin data separate every Pareto vector. Exact reciprocal dilations
are legal unconditionally. Almost-everywhere legality is equivalent to RH.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace RiemannResearch.RH.Pareto.ScaleParity
open CoefficientStabilization RiemannResearch.ParityRecovery

/-- The positive mass of a signed Pareto vector, anchored at zero. -/
def mass (f : ThresholdHilbert) (n : ℕ) :=
  positiveWeight n * max (hilbertSequence f n) 0

private theorem mass_nonneg (f : ThresholdHilbert) (n : ℕ) : 0 ≤ mass f n :=
  mul_nonneg (positiveWeight_nonneg n) (le_max_right _ _)

private theorem mass_sum (f : ThresholdHilbert) : Summable (mass f) := by
  refine Summable.of_nonneg_of_le (mass_nonneg f) (fun n => ?_) (hilbertL1Norm_summable f)
  exact mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _))
    (positiveWeight_nonneg n)

/-- No weighted first moment is required of the sites. -/
def atoms (f : ThresholdHilbert) : Measure ℝ :=
  Measure.sum (fun n : ℕ => ENNReal.ofReal (mass f n) • Measure.dirac (n : ℝ))

instance (f : ThresholdHilbert) : IsFiniteMeasure (atoms f) := by
  constructor
  simp only [atoms, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
    Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (mass_nonneg f) (mass_sum f)]
  exact ENNReal.ofReal_lt_top

theorem atoms_pos (f : ThresholdHilbert) : ∀ᵐ x ∂atoms f, 0 < x := by
  rw [ae_iff]
  change atoms f (Ioi (0:ℝ))ᶜ = 0
  rw [atoms, Measure.sum_apply _ (measurableSet_Ioi.compl)]
  apply ENNReal.tsum_eq_zero.mpr
  intro n
  by_cases hn : n = 0
  · subst n
    simp [mass, positiveWeight]
  · have he : (n : ℝ) ∈ Ioi (0:ℝ) := by
      change 0 < (n:ℝ)
      exact_mod_cast Nat.pos_of_ne_zero hn
    rw [Measure.smul_apply, Measure.dirac_apply, indicator_of_notMem (not_not.mpr he)]
    simp

theorem atoms_site (f : ThresholdHilbert) (n : ℕ) :
    (atoms f).real {(n : ℝ)} = mass f n := by
  rw [measureReal_def, atoms, Measure.sum_apply _ (measurableSet_singleton _),
    tsum_eq_single n]
  · simp [Measure.smul_apply, ENNReal.toReal_ofReal (mass_nonneg f n)]
  intro m hm
  have hmn : (m : ℝ) ≠ n := by exact_mod_cast hm
  simp [Measure.smul_apply, hmn]

private theorem atom_response (f : ThresholdHilbert) (t : ℝ) :
    response (atoms f) t = ∑' n : ℕ, mass f n * bit ((n:ℝ)*t) := by
  have hi : Integrable (fun x : ℝ => bit (x*t)) (atoms f) := by
    refine (integrable_const (1:ℝ)).mono'
      (measurable_bit.comp (measurable_id.mul_const t)).aestronglyMeasurable ?_
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (bit_bounds _).1]
    exact (bit_bounds _).2
  rw [response, atoms, integral_sum_measure hi]
  apply tsum_congr
  intro n
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (mass_nonneg f n),
    smul_eq_mul]

private theorem square_sum (t : ℝ) :
    Summable (fun n : ℕ => positiveWeight n * (bit (n*t))^2) := by
  apply Summable.of_nonneg_of_le _ _ positiveWeight_summable
  · exact fun n => mul_nonneg (positiveWeight_nonneg n) (sq_nonneg _)
  · intro n
    have h := bit_bounds (n*t)
    exact mul_le_of_le_one_right (positiveWeight_nonneg n) (by nlinarith [h.1,h.2])

/-- Physical Pareto vector with coordinate equal to the low bit of floor(nt). -/
def packet (t : ℝ) : ThresholdHilbert :=
  sequenceHilbert (fun n : ℕ => bit (n*t)) (square_sum t)

@[simp] theorem packet_seq (t : ℝ) :
    hilbertSequence (packet t) = fun n : ℕ => bit (n*t) := by
  apply hilbertSequence_sequenceHilbert
  simp [bit]

/-- Signed observation, without normalization by total signed mass. -/
def score (f : ThresholdHilbert) (t : ℝ) : ℝ := inner ℝ (packet t) f

private theorem mass_bit_sum (f : ThresholdHilbert) (t : ℝ) :
    Summable (fun n : ℕ => mass f n * bit (n*t)) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (mass_nonneg _ _) (bit_bounds _).1)
    (fun n => ?_) (mass_sum f)
  exact mul_le_of_le_one_right (mass_nonneg f n) (bit_bounds _).2

theorem score_eq (f : ThresholdHilbert) (t : ℝ) :
    score f t = ∑' n : ℕ, positiveWeight n * (bit (n*t) * hilbertSequence f n) := by
  rw [score, hilbert_inner_weighted, packet_seq]
  rfl

theorem score_split (f : ThresholdHilbert) (t : ℝ) :
    score f t = response (atoms f) t - response (atoms (-f)) t := by
  rw [score_eq, atom_response, atom_response, ← (mass_bit_sum f t).tsum_sub
    (mass_bit_sum (-f) t)]
  apply tsum_congr
  intro n
  have hn : hilbertSequence (-f) n = -hilbertSequence f n := by
    change hilbertSequenceLinear (-f) n = _
    rw [map_neg]; rfl
  simp only [mass, hn]
  rw [← sub_mul, ← mul_sub, max_zero_sub_max_neg_zero_eq_self]
  ring

/-- The full family separates *all* Pareto Hilbert vectors. -/
theorem score_ae_zero_iff (f : ThresholdHilbert) :
    (∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), score f t = 0) ↔ f = 0 := by
  constructor
  · intro h
    have he : atoms f = atoms (-f) := by
      apply eq_of_response_ae_pos (atoms_pos f) (atoms_pos (-f))
      filter_upwards [h] with t ht
      exact sub_eq_zero.mp ((score_split f t).symm.trans ht)
    apply hilbertSequence_injective
    funext n
    have hz : hilbertSequence (0 : ThresholdHilbert) n = 0 := by
      change hilbertSequenceLinear 0 n = 0
      rw [map_zero]; rfl
    rw [hz]
    cases n with
    | zero => exact hilbertSequence_zero _
    | succ n =>
      have hm : mass f (n+1) = mass (-f) (n+1) := by
        rw [← atoms_site, ← atoms_site, he]
      have hn : hilbertSequence (-f) (n+1) = -hilbertSequence f (n+1) := by
        change hilbertSequenceLinear (-f) (n+1) = _
        rw [map_neg]; rfl
      simp only [mass, hn, positiveWeight_succ] at hm
      have hd := mul_left_cancel₀ (paretoWeight_pos n).ne' hm
      exact (max_zero_sub_max_neg_zero_eq_self (hilbertSequence f (n+1))).symm.trans
        (sub_eq_zero.mpr hd)
  · rintro rfl
    exact ae_of_all _ fun t => by simp [score]

/-- Even deleting a null set of scales leaves a total family. -/
theorem parity_total (S : Set ℝ) (hS : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), t ∈ S) :
    (Submodule.span ℝ (packet '' S)).topologicalClosure = ⊤ := by
  let K := Submodule.span ℝ (packet '' S)
  have hK : Kᗮ = ⊥ := by
    apply le_bot_iff.mp
    intro f hf
    apply (score_ae_zero_iff f).mp
    filter_upwards [hS] with t ht
    exact (K.mem_orthogonal f).mp hf _ (Submodule.subset_span ⟨t, ht, rfl⟩)
  change K.topologicalClosure = ⊤
  rw [← Submodule.orthogonal_orthogonal_eq_closure, hK]
  apply top_unique
  intro v _
  rw [Submodule.mem_orthogonal]
  intro u hu
  have hu0 : u = 0 := by simpa using hu
  rw [hu0, inner_zero_left]

theorem reciprocal_packet_mem (m : ℕ) (hm : 0 < m) :
    packet (m : ℝ)⁻¹ ∈ closedSpace := by
  have he : packet (m : ℝ)⁻¹ =
      (2/(m:ℝ)) • hilbertDilation m hm (normalizedResidueHilbert 2 (by decide)) := by
    apply hilbertSequence_injective
    rw [packet_seq, hilbertSequence_smul, hilbertDilation_sequence,
      normalizedResidueHilbert_sequence]
    funext n
    simp only [bit, ← div_eq_mul_inv, Int.floor_div_natCast, Int.floor_natCast,
      dilation, ArithmeticCumulative.residueFraction, Pi.smul_apply, smul_eq_mul]
    rw [← Int.natCast_ediv, show (2 : ℤ) = ((2:ℕ):ℤ) by norm_num, ← Int.natCast_emod]
    rw [Int.cast_natCast]
    norm_num only [Nat.cast_ofNat]
    have hm0 : (m:ℝ) ≠ 0 := by positivity
    field_simp
  rw [he]
  apply closedSpace.smul_mem
  apply closedSpace_dilation _ m hm
  exact (Submodule.span ℝ (Set.range residueAtom)).le_topologicalClosure
    (normalizedResidue_mem_atomSpan 2 (by decide))

/-- This discrete family vanishes without any analytic hypothesis. -/
theorem residual_reciprocal (m : ℕ) (hm : 0 < m) :
    score limitResidual (m : ℝ)⁻¹ = 0 :=
  limitResidual_mem_orthogonal _ (reciprocal_packet_mem m hm)

private theorem rh_mem : RiemannHypothesis ↔ hilbertOne ∈ closedSpace :=
  PrimePowerSchur.CenteredMeanSnake.riemannHypothesis_iff_naturalApproximation.trans
    BaezDuarte.naturalApproximation_iff_one_mem

theorem rh_iff_residual_score :
    RiemannHypothesis ↔
      ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), score limitResidual t = 0 := by
  rw [score_ae_zero_iff, limitResidual_zero_iff_energy_zero,
    limitEnergy_zero_iff_mem, rh_mem]

/-- It suffices that the legal closure contain the packet at almost every
scale, with its own exceptional set allowed. -/
theorem rh_iff_packet_mem :
    RiemannHypothesis ↔
      ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), packet t ∈ closedSpace := by
  constructor
  · intro hr
    rw [closedSpace_eq_top_iff_one_mem.mpr (rh_mem.mp hr)]
    exact ae_of_all _ fun _ => trivial
  · intro h
    apply rh_iff_residual_score.mpr
    filter_upwards [h] with t ht
    exact limitResidual_mem_orthogonal _ ht

private theorem bit_left (n : ℕ) (hn : 0 < n) :
    ∀ᶠ t in 𝓝[<] (1 : ℝ), bit (n*t) = 1 - bit (n*1) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have ht : Tendsto (fun t : ℝ => (n:ℝ)*t) (𝓝[<] (1 : ℝ)) (𝓝 ((n:ℝ)*1)) :=
    (continuous_const.mul continuous_id).continuousWithinAt
  filter_upwards [self_mem_nhdsWithin, ht.eventually
    (lt_mem_nhds (show (n:ℝ)-1 < n*1 by linarith))] with t ht1 ht2
  have hb : (n:ℝ)*t < n := by simpa using mul_lt_mul_of_pos_left (show t < 1 from ht1) hp
  have ha : (n:ℝ)-1 < n*t := ht2
  have hi : ⌊(n:ℝ)*t⌋ = (n:ℤ)-1 := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  unfold bit
  rw [hi, mul_one, Int.floor_natCast]
  exact_mod_cast (show ((n:ℤ)-1) % 2 = 1 - (n:ℤ) % 2 by omega)

/-- The discontinuity at one is the exact signed mean minus twice the odd mass. -/
theorem score_left (f : ThresholdHilbert) :
    Tendsto (score f) (𝓝[<] (1:ℝ)) (𝓝 (inner ℝ f hilbertOne - score f 1)) := by
  have hs := weighted_summable_of_square (hilbertSequence_square_summable f)
  have hp := weighted_product_summable_of_square
    (hilbertSequence_square_summable (packet 1)) (hilbertSequence_square_summable f)
  rw [packet_seq] at hp
  have hsfun : score f = fun t : ℝ =>
      ∑' n : ℕ, positiveWeight n * (bit (n*t) * hilbertSequence f n) :=
    funext (score_eq f)
  rw [hilbert_inner_one, paretoMean, score_eq, ← hs.tsum_sub hp, hsfun]
  refine tendsto_tsum_of_dominated_convergence (hilbertL1Norm_summable f) ?_ ?_
  · intro n
    apply tendsto_const_nhds.congr'
    by_cases hn : n = 0
    · subst n
      simp [positiveWeight]
    filter_upwards [bit_left n (Nat.pos_of_ne_zero hn)] with t ht
    simp only [ht]
    ring
  · exact Eventually.of_forall fun t n => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (positiveWeight_nonneg n),
        abs_mul, abs_of_nonneg (bit_bounds _).1]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (abs_nonneg _) (bit_bounds _).2) (positiveWeight_nonneg n)

/-- At multiplier one the score is exactly zero, while its left limit
is the entire squared residual norm. -/
theorem residual_jump :
    score limitResidual 1 = 0 ∧
      Tendsto (score limitResidual) (𝓝[<] (1 : ℝ)) (𝓝 limitEnergy) := by
  have hz : score limitResidual 1 = 0 := by simpa using residual_reciprocal 1 one_pos
  exact ⟨hz, by simpa only [limitResidual_inner_one, hz, sub_zero] using score_left limitResidual⟩

/-- Only arbitrarily small upper bounds cofinally from the left are needed. -/
theorem rh_iff_frequently_small :
    RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε →
      ∃ᶠ t in 𝓝[<] (1 : ℝ), score limitResidual t < ε := by
  rw [rh_mem, ← limitEnergy_zero_iff_mem]
  constructor
  · intro h ε hε
    exact (residual_jump.2.eventually_lt_const (by rwa [h] : limitEnergy < ε)).frequently
  · intro h
    have he : 0 ≤ limitEnergy := by
      change 0 ≤ ‖limitResidual‖^2
      positivity
    by_contra hne
    have hpos := lt_of_le_of_ne he (Ne.symm hne)
    exact h (limitEnergy/2) (by linarith)
      ((residual_jump.2.eventually_const_lt (show limitEnergy/2 < limitEnergy by linarith)).mono
        (fun _ ht => not_lt.mpr ht.le))

/-- A single continuity point is equivalent to RH. -/
theorem rh_iff_continuousAt_one :
    RiemannHypothesis ↔ ContinuousAt (score limitResidual) 1 := by
  constructor
  · intro hr
    have hz := limitResidual_zero_iff_energy_zero.mpr
      (limitEnergy_zero_iff_mem.mpr (rh_mem.mp hr))
    have hfun : score limitResidual = (fun _ : ℝ => (0:ℝ)) := by
      funext t
      rw [hz, score, inner_zero_right]
    rw [hfun]
    exact continuousAt_const
  · intro hc
    have he := tendsto_nhds_unique residual_jump.2 (hc.mono_left nhdsWithin_le_nhds)
    exact rh_mem.mpr (limitEnergy_zero_iff_mem.mp (he.trans residual_jump.1))

/-- A nonzero defect forces a positive lower bound throughout a whole
one-sided interval, despite the exact zero at its endpoint. -/
theorem eventual_gap_of_not_rh (hr : ¬ RiemannHypothesis) :
    0 < limitEnergy ∧ ∀ᶠ t in 𝓝[<] (1 : ℝ), limitEnergy/2 < score limitResidual t := by
  have hn : limitEnergy ≠ 0 := fun hz => hr (rh_mem.mpr (limitEnergy_zero_iff_mem.mp hz))
  have he : 0 ≤ limitEnergy := by
    change 0 ≤ ‖limitResidual‖^2
    positivity
  have hpos := lt_of_le_of_ne he (Ne.symm hn)
  exact ⟨hpos, residual_jump.2.eventually_const_lt (by linarith)⟩

/-- The signed error of replacing the constant by two adjacent parity packets. -/
def remainder (t : ℝ) := packet t + packet 1 - hilbertOne

private theorem rem_site (t : ℝ) (n : ℕ) :
    hilbertSequence (remainder t) (n+1) =
      bit (((n:ℝ)+1)*t) + bit ((n:ℝ)+1) - 1 := by
  rw [remainder, hilbertSequence_sub, hilbertSequence_add, packet_seq, packet_seq,
    hilbertOne_sequence]
  simp [zeroAnchor]

private theorem rem_zero (m : ℕ) (t : ℝ) (ht : t < 1)
    (hm : (m : ℝ) * (1 - t) ≤ 1) (n : ℕ) (hn : n < m) :
    hilbertSequence (remainder t) (n+1) = 0 := by
  rw [rem_site]
  have ha : (n:ℝ)+1 ≤ m := by exact_mod_cast hn
  have hlo : (n:ℝ) ≤ ((n:ℝ)+1)*t := by
    nlinarith [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr ht.le)]
  have hhi : ((n:ℝ)+1)*t < (n:ℝ)+1 := by
    nlinarith [mul_lt_mul_of_pos_left ht (show 0 < (n:ℝ)+1 by positivity)]
  have he : ⌊((n:ℝ)+1)*t⌋ = (n:ℤ) :=
    Int.floor_eq_iff.mpr (by push_cast; exact ⟨hlo,hhi⟩)
  unfold bit
  rw [he, Int.floor_add_one, Int.floor_natCast]
  exact_mod_cast (show (n:ℤ) % 2 + ((n:ℤ)+1) % 2 - 1 = 0 by omega)

/-- Explicit Pareto bound in the window 1-1/m ≤ t < 1. -/
theorem remainder_norm_sq (m : ℕ) (t : ℝ) (ht : t < 1)
    (hm : (m : ℝ) * (1 - t) ≤ 1) : ‖remainder t‖^2 ≤ 1 / ((m:ℝ)+1) := by
  let d := remainder t
  have h0 : ∑ n ∈ Finset.range m, (d n)^2 = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    rw [← hilbertSequence_weighted_square, show hilbertSequence d (n+1) = 0 from
      rem_zero m t ht hm n (Finset.mem_range.mp hn)]
    simp
  have hs := hilbert_coordinate_square_summable d
  have hb (n : ℕ) : (d n)^2 ≤ paretoWeight n := by
    rw [← hilbertSequence_weighted_square, positiveWeight_succ]
    apply mul_le_of_le_one_right (paretoWeight_pos n).le
    rw [show d = remainder t from rfl, rem_site, sq_le_one_iff_abs_le_one, abs_le]
    have ha := bit_bounds (((n:ℝ)+1)*t)
    have hc := bit_bounds ((n:ℝ)+1)
    constructor <;> linarith
  have htail := (summable_nat_add_iff m).mpr paretoWeight_hasSum.summable
  have hle := ((summable_nat_add_iff m).mpr hs).tsum_le_tsum (fun n => hb (n+m)) htail
  have hw := paretoWeight_hasSum.summable.sum_add_tsum_nat_add m
  rw [paretoWeight_partial_sum, paretoWeight_tsum] at hw
  change ‖d‖ ^ 2 ≤ _
  rw [hilbert_norm_sq, ← hs.sum_add_tsum_nat_add m, h0, zero_add]
  linarith

theorem residual_exact (t : ℝ) :
    score limitResidual t = limitEnergy + inner ℝ (remainder t) limitResidual := by
  have h1 : score limitResidual 1 = 0 := by simpa using residual_reciprocal 1 one_pos
  unfold score at *
  have h2 : inner ℝ hilbertOne limitResidual = limitEnergy := by
    rw [real_inner_comm, limitResidual_inner_one]
  rw [remainder, inner_sub_left, inner_add_left, h1, h2]
  ring

theorem residual_bound (m : ℕ) (t : ℝ) (ht : t < 1)
    (hm : (m : ℝ) * (1 - t) ≤ 1) :
    (score limitResidual t - limitEnergy)^2 ≤ limitEnergy / ((m:ℝ)+1) := by
  rw [residual_exact, add_sub_cancel_left, ← sq_abs]
  apply le_trans (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2)
  rw [mul_pow]
  have hb := mul_le_mul_of_nonneg_right (remainder_norm_sq m t ht hm) (sq_nonneg ‖limitResidual‖)
  change _ ≤ ‖limitResidual‖^2 / ((m:ℝ)+1)
  exact hb.trans_eq (by rw [one_div, inv_mul_eq_div])

theorem energy_le_score (m : ℕ) (t : ℝ) (ht : t < 1)
    (hm : (m : ℝ) * (1 - t) ≤ 1) :
    limitEnergy ≤ 2 * score limitResidual t + 1 / ((m:ℝ)+1) := by
  have hb := residual_bound m t ht hm
  have he : 0 ≤ limitEnergy := by
    change 0 ≤ ‖limitResidual‖^2
    positivity
  have hn : 0 ≤ 1 / ((m:ℝ)+1) := by positivity
  rcases he.eq_or_lt with hz | hp
  · rw [← hz, zero_div, sub_zero] at hb
    have hs : score limitResidual t = 0 := by nlinarith
    linarith
  · have hmul : limitEnergy / ((m:ℝ)+1) = limitEnergy * (1 / ((m:ℝ)+1)) := by ring
    rw [hmul] at hb
    apply le_of_mul_le_mul_left _ hp
    nlinarith [sq_nonneg (score limitResidual t)]

end RiemannResearch.RH.Pareto.ScaleParity
