import RiemannResearch.Analysis.SignedVoidSmallGapDeficit

/-! # Relative signed-void excess and density of simple critical zeros
The observable compares the actual contour void probability to its linear
term. Arbitrarily small upper relative excesses suffice. The widths can be
arbitrary positive reals and there is no third-moment premise.
-/

noncomputable section
open Filter Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate ActualZeroCollisionCertificate MontgomeryPositiveGap
open RiemannResearch.ZeroOrdinateStopLoss

def relativeVoidExcess (A T q : ℝ) : ℝ := (unfoldedVoid A T q-(1-q))/q

/-- A relative upper excess c at width q bounds the fraction of genuine
forward gaps at most r by every b strictly above q c/(q-r). -/
theorem firstGapFraction_of_relativeVoidExcess {A r q c b : ℝ}
    (hA : 0 < A) (hb : cutoff A = ∅) (hq : 0 < q) (hr : r < q)
    (hu : ∀ ε > 0, ∀ᶠ T : ℝ in atTop, relativeVoidExcess A T q < c+ε)
    (hbudget : q*c < (q-r)*b) :
    ∀ᶠ T : ℝ in atTop,
      (firstGapCount (fun x => unfoldingScale T*x) T (Iic r):ℝ)/(Ncount 0 T:ℝ) < b := by
  apply eventually_firstGapFraction_lt_of_signedVoid_upper hA hb hq hr _ hbudget
  intro ε hε
  filter_upwards [hu (ε/q) (div_pos hε hq)] with T hT
  have h := (div_lt_iff₀ hq).mp hT
  rw [add_mul,div_mul_cancel₀ _ hq.ne'] at h
  linarith only [h,mul_comm c q]

/-- One fixed width for each desired accuracy suffices. The widths need
neither a common grid nor a prescribed rate of decay. -/
theorem simpleCriticalDensity_of_linearVoidWitness {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (h : ∀ b : ℝ, 0 < b → ∃ q : ℝ, 0 < q ∧ ∀ᶠ T : ℝ in atTop, relativeVoidExcess A T q < b) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T:ℝ)/(Ncount 0 T:ℝ)) atTop (𝓝 1) := by
  apply zeroInteriorGapDensity_zero_iff_simpleCriticalDensity_one.mp
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨q,hq,hup⟩ := h (ε/2) (half_pos hε)
  have hu : ∀ η > 0, ∀ᶠ T : ℝ in atTop, relativeVoidExcess A T q < ε/2+η :=
    fun η hη => hup.mono fun _ hv => hv.trans (lt_add_of_pos_right _ hη)
  have hbudget : q*(ε/2) < (q-0)*ε := by
    rw [sub_zero]
    exact mul_lt_mul_of_pos_left (half_lt_self hε) hq
  have hsmall := firstGapFraction_of_relativeVoidExcess (r := 0) hA hb hq hq hu hbudget
  filter_upwards [hsmall] with T hT
  have hle : (zeroInteriorGapCount T:ℝ)/(Ncount 0 T:ℝ) ≤
      (firstGapCount (fun x => unfoldingScale T*x) T (Iic 0):ℝ)/(Ncount 0 T:ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast
      zeroInteriorGapCount_le_firstGapCount (fun x => unfoldingScale T*x) T (by simp)) (by positivity)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  exact hle.trans_lt hT

/-- Iterated one-sided upper limits of relative excess imply density one.
The index filter may in particular enumerate a sequence of rational widths
decreasing to zero. No interchange of the height and width limits is used. -/
theorem simpleCriticalDensity_of_iteratedVoidExcess {ι : Type*} {l : Filter ι} [NeBot l]
    {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (q : ι → ℝ) (hq : ∀ᶠ i in l, 0 < q i)
    (hu : ∀ ε > 0, ∀ᶠ i in l, ∀ δ > 0, ∀ᶠ T : ℝ in atTop, relativeVoidExcess A T (q i) < ε+δ) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T:ℝ)/(Ncount 0 T:ℝ)) atTop (𝓝 1) := by
  apply simpleCriticalDensity_of_linearVoidWitness hA hb
  intro b hbpos
  obtain ⟨i,hi,hcap⟩ := (hq.and (hu (b/3) (by positivity))).exists
  refine ⟨q i,hi,?_⟩
  filter_upwards [hcap (b/3) (by positivity)] with T hT
  linarith

end RiemannResearch.Analysis.PrimeCountingWindow
