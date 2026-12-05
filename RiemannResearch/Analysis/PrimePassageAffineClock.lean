import RiemannResearch.Analysis.PrimePhaseDirectedPassage

/-!
# Changing the clock of a finite Brownian last-passage field

Every row reads the same elapsed clock. An affine change of this clock acts
on the two endpoints and on each switching time. Diffusive normalization
then divides all row increments by the same square root. These pathwise
identities apply to any continuous rows. Equality in law for a Brownian
rescaling uses Brownian scaling separately. They concern the horizontal
row clock, not the directed landscape time carried by row count.
See Dauvergne–Ortmann–Virág, *The directed landscape*, §1,
https://arxiv.org/abs/1812.00309, for the Brownian passage convention.
-/

noncomputable section
open Set
namespace RiemannResearch.Analysis.PrimePhasePassage

/-- A fractional cut on an affine clock is the same fraction between the new endpoints. -/
theorem affine_cutTime (offset rate a b : ℝ) (u : unitInterval) :
    offset + rate * cutTime a b u =
      cutTime (offset + rate * a) (offset + rate * b) u := by
  unfold cutTime
  ring

/-- Changing clocks leaves the partition parameters fixed and moves both physical endpoints. -/
theorem score_on_affine_clock {n : ℕ} (w : Fin n → ℝ → ℝ)
    (offset rate a b : ℝ) (s : Fin (n+1) → unitInterval) :
    score (fun i t => w i (offset+rate*t)) a b s =
      score w (offset+rate*a) (offset+rate*b) s := by
  simp only [score, affine_cutTime]

/-- The whole finite passage field commutes with the affine clock change. -/
theorem passage_on_affine_clock {n : ℕ} (w : Fin n → ℝ → ℝ) (offset rate a b : ℝ) :
    passage (fun i t => w i (offset+rate*t)) a b =
      passage w (offset+rate*a) (offset+rate*b) := by
  unfold passage
  have h : score (fun i t => w i (offset+rate*t)) a b =
      score w (offset+rate*a) (offset+rate*b) := by
    funext s
    exact score_on_affine_clock w offset rate a b s
  rw [h]

private theorem score_divide {n : ℕ} (w : Fin n → ℝ → ℝ) (v a b : ℝ)
    (s : Fin (n+1) → unitInterval) :
    score (fun i t => w i t / v) a b s = score w a b s / v := by
  simp only [score, ← sub_div, Finset.sum_div]

/-- Running a shared clock for duration Δ and normalizing all row heights by √Δ
divides the passage by √Δ with the same physical endpoints. -/
theorem passage_on_diffusive_clock {n : ℕ} (hn : 0 < n)
    (w : Fin n → ℝ → ℝ) (hw : ∀ i, Continuous (w i))
    (offset : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (a b : ℝ) :
    passage (fun i t => w i (offset+Δ*t) / Real.sqrt Δ) a b =
      passage w (offset+Δ*a) (offset+Δ*b) / Real.sqrt Δ := by
  rw [passage_on_affine_clock (fun i t => w i t / Real.sqrt Δ)]
  let A := offset + Δ*a
  let B := offset + Δ*b
  obtain ⟨s, hs, he, hm⟩ := exists_max_score hn w hw A B
  obtain ⟨t, ht, he', hm'⟩ := exists_max_score hn (fun i x => w i x / Real.sqrt Δ)
    (fun i => (hw i).div_const _) A B
  change passage (fun i x => w i x / Real.sqrt Δ) A B = passage w A B / Real.sqrt Δ
  rw [he, he', score_divide]
  apply le_antisymm
  · exact div_le_div_of_nonneg_right (hm t ht) (Real.sqrt_pos.2 hΔ).le
  · simpa only [score_divide] using hm' s hs

#print axioms passage_on_diffusive_clock

end RiemannResearch.Analysis.PrimePhasePassage
