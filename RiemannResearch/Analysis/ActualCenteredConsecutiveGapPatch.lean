import RiemannResearch.Analysis.ActualInfiniteConsecutiveGapPatch
import RiemannResearch.Analysis.UniformLabelLimits
import Mathlib.Logic.Equiv.Nat

/-!
# Two-sided gap patches around a uniformly sampled actual zero

Arias de Reyna and Rodgers, Theorem 26, equations (30) and the display
after (30), derive centered finite blocks from the forward GUE spacings
by moving the anchor of the empirical average and using Palm point-shift
stationarity. We derive that finite centered position statement from the
forward spacing law, project to arbitrary ordered finite index lists, and pass
to the entire signed-index gap sequence. https://arxiv.org/html/2311.13441v2#S4.SS2
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.ThreePrimeFirstGap

/-- Use zero unfolded height for occurrences falling before the start of the positive list. -/
private def paddedHeight (y : ℕ → ℝ) (i : ℤ) : ℝ := if i < 0 then 0 else y i.toNat

/-- Actual signed-index positions relative to the occurrence at the center. -/
def centeredPositions (j : ℕ) (k : ℤ) : ℝ :=
  paddedHeight (fun i => ActualZeroDiscrepancy.smoothCount (ordinate i)) ((j : ℤ) + k) -
    ActualZeroDiscrepancy.smoothCount (ordinate j)

/-- A finite list of positions selected from the centered sequence. -/
def selectCentered {d : ℕ} (u : Fin (d + 1) → ℤ) (z : ℤ → ℝ) (i : Fin (d + 1)) : ℝ := z (u i)

theorem continuous_selectCentered {d : ℕ} (u : Fin (d + 1) → ℤ) : Continuous (selectCentered u) :=
  continuous_pi fun i => continuous_apply (u i)

/-- Finite centered position convergence, in the form of arbitrary projections
of (30). Q is instantiated with the centered, two-sided sine Palm position law. -/
def CenteredGUEBlocks (Q : ProbabilityMeasure (ℤ → ℝ)) : Prop :=
  ∀ (d : ℕ) (u : Fin (d + 1) → ℤ), Tendsto
    (fun N => labelLaw N (fun j => selectCentered u (centeredPositions j))) atTop
    (𝓝 (Q.map (continuous_selectCentered u).measurable.aemeasurable))

/-- Restrict a two-sided sequence to the integer interval [-K,K]. -/
def centerWindow (K : ℕ) (z : ℤ → ℝ) (i : {k : ℤ // k.natAbs ≤ K}) : ℝ := z i.val

theorem continuous_centerWindow (K : ℕ) : Continuous (centerWindow K) :=
  continuous_pi fun i => continuous_apply i.val

/-- Centered convergence on exactly the windows of (30) gives every finite index list. -/
theorem centeredGUEBlocks_of_windows {Q : ProbabilityMeasure (ℤ → ℝ)}
    (h : ∀ K, Tendsto (fun N => labelLaw N (fun j => centerWindow K (centeredPositions j)))
      atTop (𝓝 (Q.map (continuous_centerWindow K).measurable.aemeasurable))) :
    CenteredGUEBlocks Q := by
  intro d u
  let K := Finset.univ.sup (fun i => (u i).natAbs)
  let v (i : Fin (d + 1)) : {k : ℤ // k.natAbs ≤ K} :=
    ⟨u i, Finset.le_sup (f := fun a => (u a).natAbs) (Finset.mem_univ i)⟩
  let restrict (z : {k : ℤ // k.natAbs ≤ K} → ℝ) (i : Fin (d + 1)) : ℝ := z (v i)
  have hr : Continuous restrict := continuous_pi fun i => continuous_apply (v i)
  have hw := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (h K) hr
  have he : (Q.map (continuous_centerWindow K).measurable.aemeasurable).map
      hr.measurable.aemeasurable = Q.map (continuous_selectCentered u).measurable.aemeasurable := by
    apply Subtype.ext
    change Measure.map restrict (Measure.map (centerWindow K) (Q : Measure _)) = _
    rw [Measure.map_map hr.measurable (continuous_centerWindow K).measurable]
    rfl
  rw [he] at hw
  exact hw.congr fun N => labelLaw_map N (fun j => centerWindow K (centeredPositions j))
    restrict hr.measurable

/-- Read the successive positions strictly to the right of the root. -/
def forwardPositions (z : ℤ → ℝ) (i : ℕ) : ℝ := z ((i : ℤ) + 1)

theorem continuous_forwardPositions : Continuous forwardPositions :=
  continuous_pi fun i => continuous_apply ((i : ℤ) + 1)

/-- Move the root to the point with label `r` and subtract its position. -/
def rerootPositions (r : ℕ) (z : ℤ → ℝ) (k : ℤ) : ℝ := z ((r : ℤ) + k) - z r

/-- On enumerated positions a fixed change of root is continuous in the product topology. -/
theorem continuous_rerootPositions (r : ℕ) : Continuous (rerootPositions r) :=
  continuous_pi fun k => (continuous_apply ((r : ℤ) + k)).sub (continuous_apply (r : ℤ))

private theorem paddedHeight_natCast (y : ℕ → ℝ) (j : ℕ) : paddedHeight y (j : ℤ) = y j := by
  simp [paddedHeight]

/-- At a positive occurrence index the left coordinate is its signed distance
to the genuine preceding occurrence. -/
theorem centeredPositions_neg_one_succ (j : ℕ) :
    centeredPositions (j+1) (-1) = -positions j 0 := by
  unfold centeredPositions positions
  rw [show ((j+1 : ℕ) : ℤ) + (-1) = (j : ℤ) by omega, paddedHeight_natCast]
  simp only [Nat.add_zero, neg_sub]

theorem forwardPositions_centeredPositions (j : ℕ) :
    forwardPositions (centeredPositions j) = positions j := by
  funext k
  let y := fun i => ActualZeroDiscrepancy.smoothCount (ordinate i)
  change paddedHeight y ((j : ℤ) + ((k : ℤ) + 1)) - y j = y (j+k+1) - y j
  have h : (j : ℤ) + ((k : ℤ) + 1) = ((j+k+1 : ℕ) : ℤ) := by push_cast; ring
  rw [h, paddedHeight_natCast]

theorem rerootPositions_centeredPositions (j r : ℕ) :
    rerootPositions r (centeredPositions j) = centeredPositions (j+r) := by
  funext k
  let y := fun i => ActualZeroDiscrepancy.smoothCount (ordinate i)
  change (paddedHeight y ((j : ℤ) + ((r : ℤ) + k)) - y j) -
      (paddedHeight y ((j : ℤ) + r) - y j) = paddedHeight y (((j+r : ℕ) : ℤ) + k) - y (j+r)
  rw [sub_sub_sub_cancel_right, ← add_assoc, ← Nat.cast_add, paddedHeight_natCast]

private theorem rerootPositions_preserving_succ {Q : ProbabilityMeasure (ℤ → ℝ)}
    (h : MeasurePreserving (rerootPositions 1) (Q : Measure _) Q) (r : ℕ) :
    MeasurePreserving (rerootPositions (r+1)) (Q : Measure _) Q := by
  induction r with
  | zero => exact h
  | succ r ih =>
    have he : rerootPositions (r+1+1) = rerootPositions 1 ∘ rerootPositions (r+1) := by
      funext z k
      simp [rerootPositions, ← add_assoc]
    rw [he]
    exact h.comp ih

/-- The forward cumulative-spacing hypothesis of Arias de Reyna and Rodgers,
Theorem 2(iv), supplies all centered blocks under point-shift stationarity of
the two-sided Palm positions. The fixed re-rooting and finite sampling boundary
are the argument in their proof of Theorem 26, equation (30). -/
theorem centeredGUEBlocks_of_forward_limit {Q : ProbabilityMeasure (ℤ → ℝ)}
    (hforward : Tendsto (fun N => labelLaw N positions) atTop
      (𝓝 (Q.map continuous_forwardPositions.measurable.aemeasurable)))
    (hstationary : MeasurePreserving (rerootPositions 1) (Q : Measure _) Q) :
    CenteredGUEBlocks Q := by
  intro d u
  let K := Finset.univ.sup fun i => (-(u i)).toNat
  let index (i : Fin (d+1)) := ((K : ℤ) + u i).toNat
  have hindex (i : Fin (d+1)) : (index i : ℤ) = (K : ℤ) + u i := by
    have hb : (-(u i)).toNat ≤ K :=
      Finset.le_sup (f := fun a => (-(u a)).toNat) (Finset.mem_univ i)
    dsimp [index]
    omega
  let block (y : ℕ → ℝ) (i : Fin (d+1)) : ℝ := y (index i) - y K
  have hc : Continuous block :=
    continuous_pi fun i => (continuous_apply (index i)).sub (continuous_apply K)
  have hcomp : block ∘ forwardPositions = selectCentered u ∘ rerootPositions (K+1) := by
    funext z i
    simp only [block, Function.comp_apply, forwardPositions, selectCentered, rerootPositions,
      Nat.cast_add, Nat.cast_one, hindex]
    rw [add_right_comm (K : ℤ) (u i) 1]
  have hs := rerootPositions_preserving_succ hstationary K
  have htarget : (Q.map continuous_forwardPositions.measurable.aemeasurable).map
      hc.measurable.aemeasurable =
      Q.map (continuous_selectCentered u).measurable.aemeasurable := by
    apply Subtype.ext
    change Measure.map block (Measure.map forwardPositions (Q : Measure _)) =
      Measure.map (selectCentered u) (Q : Measure _)
    rw [Measure.map_map hc.measurable continuous_forwardPositions.measurable, hcomp,
      ← Measure.map_map (continuous_selectCentered u).measurable hs.measurable, hs.map_eq]
  have hf := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    hforward hc
  rw [htarget] at hf
  have hshift : Tendsto
      (fun N => labelLaw N (fun j => selectCentered u (centeredPositions (j+(K+1)))))
      atTop (𝓝 (Q.map (continuous_selectCentered u).measurable.aemeasurable)) := by
    apply hf.congr
    intro N
    rw [labelLaw_map N positions block hc.measurable]
    apply congrArg (labelLaw N)
    funext j
    rw [← forwardPositions_centeredPositions j, ← rerootPositions_centeredPositions j (K+1)]
    exact congrFun hcomp (centeredPositions j)
  have hm : Tendsto (fun N : ℕ => N+1) atTop atTop := tendsto_atTop.2 fun b =>
    (eventually_ge_atTop b).mono fun N hN => hN.trans (Nat.le_succ N)
  simpa [UniformLabels.law] using
    (UniformLabels.shift_iff (M := fun N : ℕ => N+1)
      (a := Q.map (continuous_selectCentered u).measurable.aemeasurable)
      (fun _ j => selectCentered u (centeredPositions j)) (K+1) hm).1
      (by simpa [UniformLabels.law] using hshift)

/-- Specialization to the forward sine-Palm spacing law. -/
theorem centeredGUEBlocks_of_forward {Q : ProbabilityMeasure (ℤ → ℝ)}
    (hforward : GUESpacings (Q.map continuous_forwardPositions.measurable.aemeasurable))
    (hstationary : MeasurePreserving (rerootPositions 1) (Q : Measure _) Q) :
    CenteredGUEBlocks Q :=
  centeredGUEBlocks_of_forward_limit (actual_infinitePositions_tendsto hforward) hstationary

/-- info: 'RiemannResearch.Analysis.ThreePrimeFirstGap.centeredGUEBlocks_of_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms centeredGUEBlocks_of_forward

private def enumerateCentered (z : ℤ → ℝ) (n : ℕ) : ℝ := z (Equiv.intEquivNat.symm n)
private def restoreCentered (v : ℕ → ℝ) (k : ℤ) : ℝ := v (Equiv.intEquivNat k)

private theorem continuous_enumerateCentered : Continuous enumerateCentered :=
  continuous_pi fun i => continuous_apply (Equiv.intEquivNat.symm i)
private theorem continuous_restoreCentered : Continuous restoreCentered :=
  continuous_pi fun i => continuous_apply (Equiv.intEquivNat i)

/-- The full product law of all centered actual positions. -/
theorem actual_centeredPositions_tendsto {Q : ProbabilityMeasure (ℤ → ℝ)} (h : CenteredGUEBlocks Q) :
    Tendsto (fun N => labelLaw N centeredPositions) atTop (𝓝 Q) := by
  let R := Q.map continuous_enumerateCentered.measurable.aemeasurable
  have hn : Tendsto (fun N => labelLaw N (fun j => enumerateCentered (centeredPositions j))) atTop
      (𝓝 R) := by
    apply tendsto_of_prefix_laws
    intro d
    let u : Fin (d + 1) → ℤ := fun i => Equiv.intEquivNat.symm i.val
    have he : R.map (continuous_projectBlock d).measurable.aemeasurable =
        Q.map (continuous_selectCentered u).measurable.aemeasurable := by
      apply Subtype.ext
      change Measure.map (projectBlock d) (Measure.map enumerateCentered (Q : Measure _)) = _
      rw [Measure.map_map (continuous_projectBlock d).measurable continuous_enumerateCentered.measurable]
      rfl
    rw [he]
    exact (h d u).congr fun N =>
      (labelLaw_map N (fun j => enumerateCentered (centeredPositions j)) (projectBlock d)
        (continuous_projectBlock d).measurable).symm
  have hl := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hn continuous_restoreCentered
  have hid : restoreCentered ∘ enumerateCentered = id := by
    funext z k
    simp [restoreCentered, enumerateCentered]
  have he : R.map continuous_restoreCentered.measurable.aemeasurable = Q := by
    apply Subtype.ext
    change Measure.map restoreCentered (Measure.map enumerateCentered (Q : Measure _)) = _
    rw [Measure.map_map continuous_restoreCentered.measurable continuous_enumerateCentered.measurable,
      hid, Measure.map_id]
    rfl
  rw [he] at hl
  apply hl.congr
  intro N
  exact (labelLaw_map N (fun j => enumerateCentered (centeredPositions j)) restoreCentered
    continuous_restoreCentered.measurable).trans
      (congrArg (labelLaw N) (funext fun j => congrFun hid (centeredPositions j)))

/-- Each coordinate is the distance to the next Palm point, at any integer label. -/
def centeredGapPatch (z : ℤ → ℝ) (k : ℤ) : ℝ := z (k + 1) - z k

theorem continuous_centeredGapPatch : Continuous centeredGapPatch :=
  continuous_pi fun k => (continuous_apply (k + 1)).sub (continuous_apply k)

/-- Two-sided consecutive gaps, with their joint weak law in the product topology. -/
theorem actual_centeredGapPatch_tendsto {Q : ProbabilityMeasure (ℤ → ℝ)} (h : CenteredGUEBlocks Q) :
    Tendsto (fun N => labelLaw N (fun j => centeredGapPatch (centeredPositions j))) atTop
      (𝓝 (Q.map continuous_centeredGapPatch.measurable.aemeasurable)) := by
  have hl := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (actual_centeredPositions_tendsto h) continuous_centeredGapPatch
  exact hl.congr fun N => labelLaw_map N centeredPositions centeredGapPatch
    continuous_centeredGapPatch.measurable

def centeredEncode235 (g : ℤ → ℝ) (k : ℤ) : Circle × Circle := encode235 (g k)

theorem continuous_centeredEncode235 : Continuous centeredEncode235 :=
  continuous_pi fun k => continuous_encode235.comp (continuous_apply k)

private def centeredContourHeight (A : ℝ) : ℤ → ℝ :=
  paddedHeight (fun i => ActualZeroDiscrepancy.smoothCount (contourOrdinate A i))

/-- The same endpoint quotient as the forward patch, at every signed offset. -/
def centeredContourPatch (A : ℝ) (j : ℕ) (k : ℤ) : Circle × Circle :=
  encode235 (centeredContourHeight A ((j : ℤ) + (k + 1))) /
    encode235 (centeredContourHeight A ((j : ℤ) + k))

theorem centeredContourPatch_eq {A : ℝ} (hA : 0 < A) (hb : ActualZeroOrdinate.cutoff A = ∅)
    (j : ℕ) :
    centeredContourPatch A j = centeredEncode235 (centeredGapPatch (centeredPositions j)) := by
  funext k
  simp only [centeredContourPatch, centeredContourHeight, contourOrdinate_eq hA hb,
    centeredEncode235, centeredGapPatch, centeredPositions, sub_sub_sub_cancel_right, encode235_sub]

/-- Full Z-indexed convergence for the same 2,3,5 signed-contour observations. -/
theorem contour_centeredGapPatch235_tendsto {Q : ProbabilityMeasure (ℤ → ℝ)}
    (h : CenteredGUEBlocks Q)
    {A : ℝ} (hA : 0 < A) (hb : ActualZeroOrdinate.cutoff A = ∅) :
    Tendsto (fun N => labelLaw N (centeredContourPatch A)) atTop
      (𝓝 ((Q.map continuous_centeredGapPatch.measurable.aemeasurable).map
        continuous_centeredEncode235.measurable.aemeasurable)) := by
  have hl := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (actual_centeredGapPatch_tendsto h) continuous_centeredEncode235
  apply hl.congr
  intro N
  exact (labelLaw_map N (fun j => centeredGapPatch (centeredPositions j)) centeredEncode235
    continuous_centeredEncode235.measurable).trans
      (congrArg (labelLaw N) (funext fun j => (centeredContourPatch_eq hA hb j).symm))

/-- Joint observations over every signed gap label and every prime relative to a fixed base prime. -/
theorem actual_centeredPrimeGapRatios_tendsto {Q : ProbabilityMeasure (ℤ → ℝ)}
    (h : CenteredGUEBlocks Q) (q : Nat.Primes) :
    Tendsto (fun N => labelLaw N
      (fun j => primeGapRatios q (centeredGapPatch (centeredPositions j)))) atTop
      (𝓝 ((Q.map continuous_centeredGapPatch.measurable.aemeasurable).map
        (continuous_primeGapRatios q).measurable.aemeasurable)) := by
  have hl := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (actual_centeredGapPatch_tendsto h) (continuous_primeGapRatios q)
  exact hl.congr fun N => labelLaw_map N (fun j => centeredGapPatch (centeredPositions j))
    (primeGapRatios q) (continuous_primeGapRatios q).measurable

/-- info: 'RiemannResearch.Analysis.ThreePrimeFirstGap.contour_centeredGapPatch235_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contour_centeredGapPatch235_tendsto

end RiemannResearch.Analysis.ThreePrimeFirstGap
