import RiemannResearch.Analysis.ActualSinePalmThreePrimeFirstGap
import RiemannResearch.Analysis.OrdinateSineObservables
import RiemannResearch.Analysis.DyadicZeroWassersteinLaws
import RiemannResearch.Analysis.UniformLabelLimits

/-! # Restricting rooted occurrence laws to genuine dyadic blocks

A k-step block must end before the upper endpoint. Its average is a difference
of two full prefix sums. The dyadic Riemann–von Mangoldt asymptotic gives the
limiting ratio of the discarded prefix to the number of admissible starts.
-/

noncomputable section
open Filter Finset MeasureTheory Zeta23
open scoped Topology BigOperators BoundedContinuousFunction
namespace RiemannResearch.Analysis.DyadicOrdinateBlockTransfer
open ActualZeroOrdinate ActualInfinitePrimeTorus ThreePrimeFirstGap DyadicZeroWasserstein

def prefixMean (f : ℕ → ℝ) (n : ℕ) := (∑ j ∈ range n, f j) / n

def blockMean (f : ℕ → ℝ) (a m : ℕ) := (∑ j ∈ range m, f (a+j)) / m

/-- The finite correction from discarding a prefix, without any limit assumptions. -/
theorem blockMean_eq_prefix {a m : ℕ} (hm : 0<m) (f : ℕ → ℝ) :
    blockMean f a m = prefixMean f (a+m) +
      (a:ℝ)/m * (prefixMean f (a+m)-prefixMean f a) := by
  by_cases ha : a = 0
  · simp [ha,blockMean,prefixMean]
  have ha' : (a:ℝ) ≠ 0 := by exact_mod_cast ha
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hab : (a:ℝ)+(m:ℝ) ≠ 0 := by positivity
  rw [blockMean,prefixMean,prefixMean,sum_range_add,Nat.cast_add]
  field_simp
  ring

private theorem prefix_density :
    Tendsto (fun T : ℝ => (Ncount 0 T:ℝ)/(T*Real.log T)) atTop (𝓝 (1/(2*Real.pi))) := by
  apply (tendsto_count_div_mainTerm.div_const (2*Real.pi)).congr
  intro T
  rw [div_div,div_mul_cancel₀ _ (by positivity : 2*Real.pi ≠ 0)]

private theorem count_atTop {n : ℝ → ℕ}
    (h : Tendsto (fun T => (n T:ℝ)/(T*Real.log T)) atTop (𝓝 (1/(2*Real.pi)))) :
    Tendsto n atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  have hz := h.pos_mul_atTop (by positivity : 0 < 1/(2*Real.pi))
    (tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop)
  apply hz.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  exact div_mul_cancel₀ _ (mul_pos (by linarith) (Real.log_pos hT)).ne'

def validStarts (T : ℝ) (k : ℕ) := Ncount T (2*T)-k

theorem validStarts_atTop (k : ℕ) : Tendsto (fun T => validStarts T k) atTop atTop :=
  (tendsto_sub_atTop_nat k).comp (count_atTop (n := fun T => Ncount T (2*T)) dyadic_mass_limit)

theorem prefix_to_valid_ratio (k : ℕ) :
    Tendsto (fun T : ℝ => (Ncount 0 T:ℝ)/(validStarts T k:ℝ)) atTop (𝓝 1) := by
  have hden := dyadic_mass_limit.sub (tendsto_const_nhds.div_atTop
    (tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop) :
      Tendsto (fun T : ℝ => (k:ℝ)/(T*Real.log T)) atTop (𝓝 0))
  rw [sub_zero] at hden
  have ht := prefix_density.div hden (by positivity : (1/(2*Real.pi):ℝ) ≠ 0)
  rw [div_self (by positivity : (1/(2*Real.pi):ℝ) ≠ 0)] at ht
  apply ht.congr'
  have hm := (count_atTop (n := fun T => Ncount T (2*T)) dyadic_mass_limit).eventually_ge_atTop k
  filter_upwards [hm,eventually_gt_atTop (1:ℝ)] with T hk hT
  dsimp only [Pi.div_apply,Pi.sub_apply,mass,validStarts]
  rw [Nat.cast_sub hk,← sub_div,div_div_div_cancel_right₀ (mul_pos (by linarith) (Real.log_pos hT)).ne']

theorem dyadic_mean_of_prefix {f : ℕ → ℝ} {L : ℝ} (k : ℕ)
    (hf : Tendsto (prefixMean f) atTop (𝓝 L)) :
    Tendsto (fun T => blockMean f (Ncount 0 T) (validStarts T k)) atTop (𝓝 L) := by
  have hA := count_atTop prefix_density
  have hB : Tendsto (fun T => Ncount 0 T + validStarts T k) atTop atTop :=
    tendsto_atTop_mono (fun T => Nat.le_add_right _ _) hA
  have hs := (hf.comp hB).add ((prefix_to_valid_ratio k).mul ((hf.comp hB).sub (hf.comp hA)))
  simp only [sub_self,mul_zero,add_zero] at hs
  apply hs.congr'
  filter_upwards [(validStarts_atTop k).eventually_ge_atTop 1] with T hm
  exact (blockMean_eq_prefix (a := Ncount 0 T) (by omega : 0<validStarts T k) f).symm


private theorem restore_prefix {f : ℕ → ℝ} {L B : ℝ} (hf : ∀ j, |f j| ≤ B) (k : ℕ)
    (ht : Tendsto (fun T : ℝ => prefixMean f (Ncount 0 T-k)) atTop (𝓝 L)) :
    Tendsto (fun T : ℝ => prefixMean f (Ncount 0 T)) atTop (𝓝 L) := by
  let N (T : ℝ) := Ncount 0 T
  let tail (T : ℝ) := (∑ j ∈ range k, f (N T-k+j))/(N T:ℝ)
  have hn : Tendsto N atTop atTop := count_atTop prefix_density
  have htail : Tendsto tail atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn) :
      Tendsto (fun T => ((k:ℝ)*B) / (N T:ℝ)) atTop (𝓝 0))
    apply Eventually.of_forall
    intro T
    dsimp only [tail]
    rw [Real.norm_eq_abs,abs_div,Nat.abs_cast]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun j _ => hf (N T-k+j))).trans_eq (by simp))
  have hfrac := validFraction_tendsto (fun _ => k)
    (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
  have h := (hfrac.mul ht).add htail
  rw [one_mul,add_zero] at h
  apply h.congr'
  filter_upwards [hn.eventually_ge_atTop (k+1)] with T hT
  have hm : 0 < N T-k := by omega
  have hn' : 0 < N T := by omega
  have he := sum_range_add f (N T-k) k
  rw [Nat.sub_add_cancel (by omega : k ≤ N T)] at he
  change ((N T-k : ℕ):ℝ)/(N T:ℝ)*prefixMean f (N T-k) + tail T = prefixMean f (N T)
  simp only [prefixMean,tail]
  rw [he]
  field_simp [show ((N T-k : ℕ):ℝ) ≠ 0 by exact_mod_cast hm.ne',
    show (N T:ℝ) ≠ 0 by exact_mod_cast hn'.ne']

theorem dyadic_mean_of_cutoff_blocks {f : ℕ → ℝ} {L B : ℝ} (hf : ∀ j, |f j| ≤ B) (k : ℕ)
    (ht : Tendsto (fun T : ℝ => prefixMean f (Ncount 0 T-k)) atTop (𝓝 L)) :
    Tendsto (fun T => blockMean f (Ncount 0 T) (validStarts T k)) atTop (𝓝 L) := by
  have ha := restore_prefix hf k ht
  have hb : Tendsto (fun T => prefixMean f (Ncount 0 T + validStarts T k)) atTop (𝓝 L) := by
    apply (ht.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))).congr'
    have hw := (count_atTop (n := fun T => Ncount T (2*T)) dyadic_mass_limit).eventually_ge_atTop k
    filter_upwards [hw,eventually_ge_atTop (0:ℝ)] with T hT hpos
    have he := Ncount_add (a := 0) (b := T) (c := 2*T) hpos (by linarith)
    change prefixMean f (Ncount 0 (2*T)-k) = prefixMean f (Ncount 0 T + (Ncount T (2*T)-k))
    congr 1
    omega
  have h := hb.add ((prefix_to_valid_ratio k).mul (hb.sub ha))
  simp only [sub_self,mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards [(validStarts_atTop k).eventually_ge_atTop 1] with T hm
  exact (blockMean_eq_prefix (a := Ncount 0 T) (by omega : 0<validStarts T k) f).symm

open CompactGaugeOrbitLaw
local instance : MeasurableSpace PrimeTorus := borel PrimeTorus
local instance : BorelSpace PrimeTorus := ⟨rfl⟩

/-- Every fixed chronological prime-phase block in the dyadic window has diagonal Haar limit. -/
theorem dyadic_chronological_block_haar (k : ℕ) (F : C((Fin (k+1) → PrimeTorus),ℝ)) :
    Tendsto (fun T => blockMean (fun j => F (fun i => phasePoint (ThreePrimeFirstGap.ordinate (j+i.val))))
        (Ncount 0 T) (validStarts T k)) atTop (𝓝 (∫ z, F (fun _ => z) ∂primeHaar)) := by
  let f (j : ℕ) := F (fun i => phasePoint (ThreePrimeFirstGap.ordinate (j+i.val)))
  let G : C((Fin (k+1) → PrimeTorus),ℂ) := ⟨fun x => (F x:ℂ),Complex.continuous_ofReal.comp F.continuous⟩
  have he (T : ℝ) : OrdinateSineObservables.chronologicalBlockAverage T k G =
      (prefixMean f (Ncount 0 T-k):ℂ) := by
    unfold OrdinateSineObservables.chronologicalBlockAverage prefixMean
    push_cast
    congr 1
    apply sum_congr rfl
    intro j hj
    have h := mem_range.mp hj
    have eq (i : Fin (k+1)) : ThreePrimeFirstGap.ordinate (j+i.val) = cutoffOrdinate T (j+i.val) :=
      ThreePrimeFirstGap.ordinate_eq_cutoff (by have := i.isLt; omega)
    simp only [G,f,ContinuousMap.coe_mk,eq]
  apply dyadic_mean_of_cutoff_blocks (B := ‖F‖) (fun j => F.norm_coe_le_norm _) k
  have h := OrdinateSineObservables.chronological_block_haar k G
  have hl : (∫ z, G (fun _ => z) ∂primeHaar) =
      ((∫ z, F (fun _ => z) ∂primeHaar : ℝ):ℂ) := integral_ofReal
  simp_rw [he] at h
  rw [hl] at h
  exact Complex.continuous_re.continuousAt.tendsto.comp h

private theorem integral_labelLaw {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (a : ℕ → E) (g : E →ᵇ ℝ) (n : ℕ) :
    (∫ x, g x ∂labelLaw n a) = prefixMean (fun j => g (a j)) (n+1) := by
  simpa only [UniformLabels.law, Nat.add_sub_cancel, prefixMean] using
    UniformLabels.integral_law (n + 1) (Nat.zero_lt_succ n) a g g.continuous.measurable

/-- Every weak label law can be restricted to starts whose entire k-step block lies in (T,2T]. -/
theorem dyadic_block_of_labelLaw {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSingletonClass E] {a : ℕ → E} {P : ProbabilityMeasure E}
    (k : ℕ) (ha : Tendsto (fun n => labelLaw n a) atTop (𝓝 P)) :
    Tendsto (fun T => rankLaw (validStarts T k) (fun j => a (Ncount 0 T+j))) atTop (𝓝 P) := by
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mpr
  intro g
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mp ha g
  simp_rw [integral_labelLaw] at h
  have hp : Tendsto (prefixMean (fun j => g (a j))) atTop (𝓝 (∫ x, g x ∂P)) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mp h
  apply (dyadic_mean_of_prefix k hp).congr'
  filter_upwards [(validStarts_atTop k).eventually_ge_atTop 1] with T ht
  rw [integral_rankLaw (by omega : 0<validStarts T k)]
  simp only [blockMean,smul_eq_mul,div_eq_mul_inv,mul_comm]

/-- The dyadic cumulative-position spacing law with all d+1 forward positions inside the window. -/
theorem dyadic_palm_blocks {P : ProbabilityMeasure (ℕ → ℝ)} (hP : GUESpacings P) (d : ℕ) :
    Tendsto (fun T => rankLaw (validStarts T (d+1))
      (fun j (i : Fin (d+1)) => positions (Ncount 0 T+j) i.val)) atTop
      (𝓝 (P.map (continuous_projectBlock d).measurable.aemeasurable)) :=
  dyadic_block_of_labelLaw
    (a := fun j (i : Fin (d + 1)) => positions j i.val)
    (P := P.map (continuous_projectBlock d).measurable.aemeasurable)
    (d + 1) (hP.blocks d)

/--
info: 'RiemannResearch.Analysis.DyadicOrdinateBlockTransfer.dyadic_palm_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dyadic_palm_blocks

end RiemannResearch.Analysis.DyadicOrdinateBlockTransfer
