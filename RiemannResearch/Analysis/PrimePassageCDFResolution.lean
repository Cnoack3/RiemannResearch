import RiemannResearch.Analysis.PrimePassageTracyWidom
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCoshMass
import RiemannResearch.Analysis.MontgomeryFejerCertificate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Resolution of the occurrence CDF at the soft edge

A continuous comparison law cannot hide a jump bigger than the sum of
the two uniform one-sided errors. A repeated ordinate gives at least
two equal readings for every score depending only on that ordinate.
The strict error bounds below are hypotheses, not consequences of weak
convergence. The jump obstruction uses no Brownian or asymptotic input.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate GUEHermite.SoftEdge

/-- A single finite sample may have different left and right errors. -/
theorem copyCDF_atom_le {T : ℝ} (f : Copies T → ℝ) {F : ℝ → ℝ}
    (hc : Continuous F) {u v : ℝ}
    (hu : ∀ x, copyCDF T f x ≤ F x + u) (hv : ∀ x, F x ≤ copyCDF T f x + v)
    (y : ℝ) :
    (∑ c : Copies T, if f c = y then (1:ℝ) else 0) / (Ncount 0 T : ℝ) ≤ u + v := by
  classical
  have hstep (x : ℝ) (hx : x < y) :
      (∑ c : Copies T, if f c = y then (1:ℝ) else 0) / (Ncount 0 T : ℝ) ≤
        copyCDF T f y - copyCDF T f x := by
    rw [copyCDF, copyCDF, ← sub_div, ← Finset.sum_sub_distrib]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro c _
    split_ifs <;> first | norm_num; done | linarith
  have ht : Tendsto (fun x => copyCDF T f y - F x + v) (𝓝[<] y)
      (𝓝 (copyCDF T f y - F y + v)) :=
    (tendsto_const_nhds.sub (hc.continuousWithinAt.tendsto)).add_const v
  apply le_trans (b := copyCDF T f y - F y + v)
  · apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hstep x hx).trans (by linarith [hv x])
  · linarith [hu y]

theorem copyCDF_injective_of_error {T : ℝ} (f : Copies T → ℝ) {F : ℝ → ℝ}
    (hc : Continuous F) {u v : ℝ}
    (hu : ∀ x, copyCDF T f x ≤ F x + u) (hv : ∀ x, F x ≤ copyCDF T f x + v)
    (herr : u + v < 2 / (Ncount 0 T : ℝ)) :
    Function.Injective f := by
  classical
  intro c d he
  by_contra hne
  have htwo : (2:ℝ) ≤ ∑ a : Copies T, if f a = f c then (1:ℝ) else 0 := by
    calc
      _ = ∑ a ∈ ({c, d} : Finset (Copies T)), if f a = f c then (1:ℝ) else 0 := by
        rw [Finset.sum_pair hne]
        norm_num [he]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (by intros; split <;> norm_num)
  exact (not_le_of_gt herr) ((div_le_div_of_nonneg_right htwo
    (Nat.cast_nonneg _)).trans (copyCDF_atom_le f hc hu hv (f c)))

/-- Resolution below one doubled jump forces simple critical zeros at every
height, even if the estimate is available only on an unbounded sequence. -/
theorem critical_simple_of_occurrenceCDF_rate {F : ℝ → ℝ} (hc : Continuous F)
    (h : ∃ᶠ T : ℝ in atTop, ∃ u v : ℝ, u + v < 2 / (Ncount 0 T : ℝ) ∧
      (∀ s, occurrenceCDF T s ≤ F s + u) ∧ (∀ s, F s ≤ occurrenceCDF T s + v)) :
    ∀ H : ℝ, ∀ ρ ∈ ActualZeroOrdinate.cutoff H, ρ.re = 1 / 2 ∧ zeroMult ρ = 1 := by
  intro H ρ hρ
  obtain ⟨T, ⟨u,v,huv,hu,hv⟩, hT⟩ := (h.and_eventually (eventually_ge_atTop H)).exists
  have hi := copyCDF_injective_of_error (T := T)
    (fun c => originScore T c.1.1.im) hc hu hv huv
  have hor : Function.Injective (copyOrdinate T) := by
    intro a b he
    exact hi (congrArg (originScore T) he)
  exact (copyOrdinate_injective_iff T).mp hor ρ
    (ActualZeroCoshMass.cutoff_subset_of_le hT hρ)

/-- Only continuity and the series identification are used from the soft
edge. A pointwise Tracy–Widom limit alone supplies no such error rate. -/
theorem RH_of_airyFredholm_resolution {F : ℝ → ℝ} (edge : ClassicalSoftEdge F)
    (h : ∃ᶠ T : ℝ in atTop, ∃ e : ℝ, e < 1 / (Ncount 0 T : ℝ) ∧
      ∀ s, |occurrenceCDF T s - airyFredholm s| ≤ e) :
    RiemannHypothesis ∧
      ∀ H : ℝ, ∀ ρ ∈ ActualZeroOrdinate.cutoff H, ρ.re = 1 / 2 ∧ zeroMult ρ = 1 := by
  have heq : airyFredholm = F := funext fun s => (edge.series s).tsum_eq
  rw [heq] at h
  have hcrit : ∀ H : ℝ, ∀ ρ ∈ ActualZeroOrdinate.cutoff H,
      ρ.re = 1 / 2 ∧ zeroMult ρ = 1 := by
    apply critical_simple_of_occurrenceCDF_rate edge.continuous
    apply h.mono
    rintro T ⟨e,he,herr⟩
    refine ⟨e,e,?_,?_,?_⟩
    · rw [show (2:ℝ) = 1+1 by norm_num, add_div]
      exact add_lt_add he he
    · intro s
      linarith [(abs_le.mp (herr s)).2]
    · intro s
      linarith [(abs_le.mp (herr s)).1]
  have hline : (∀ H : ℝ, ∀ ρ ∈ ActualZeroOrdinate.cutoff H, ρ.re = 1/2) ↔ RiemannHypothesis :=
    MontgomeryFormFactor.cofinal_fejer_critical_line_iff.symm.trans
      MontgomeryFormFactor.cofinal_fejer_critical_line_iff_RH
  exact ⟨hline.mp (fun H ρ hρ => (hcrit H ρ hρ).1), hcrit⟩
end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
