import RiemannResearch.Analysis.PrimeMomentBlocks
import RiemannResearch.RH.LegalTailPrimeMoments

/-!
# Geometric error in the finite prime expansion

Source: C. Noack, A Conditional Proof of the Riemann Hypothesis via the
Airy Sheet, Lemma 4. Enlarge the closed radius without changing the set
of poles. Both parts of the signed error scale by the very same power.
The constants are local to a fixed center and radius.
-/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
open RiemannResearch.Analysis.PrimeMomentBlocks
open RiemannResearch.RH.Burnol.PrimeMomentCapacity
open RiemannResearch.RH.Burnol RiemannResearch.RH.Pareto.PrimePowerSchur
namespace RiemannResearch.RH.Burnol.PrimeAiryGrid

open RiemannResearch.Analysis

theorem enlarge_radius (s : ℕ) {R t : ℝ} (h : R < t) :
    ∃ U : ℝ, R < U ∧ U < t ∧ poles s U = poles s R := by
  classical
  let S := insert t (((poles s t).image (fun z => dist z (s:ℂ))).filter (fun x => R < x))
  have ht : t ∈ S := Finset.mem_insert_self _ _
  have hS : S.Nonempty := ⟨t, ht⟩
  have hl : R < S.min' hS := by
    rcases Finset.mem_insert.mp (S.min'_mem hS) with he | he
    · rwa [he]
    exact (Finset.mem_filter.mp he).2
  obtain ⟨U,hR,hu⟩ := exists_between hl
  have hr := hu.trans_le (Finset.min'_le S t ht)
  refine ⟨U,hR,hr,?_⟩
  ext z
  rw [mem_poles,mem_poles]
  constructor
  · rintro ⟨hz,hd⟩
    refine ⟨hz,?_⟩
    by_contra! hbad
    have hm := (mem_poles s t z).mpr ⟨hz,hd.trans hr.le⟩
    have hin : dist z (s:ℂ) ∈ S := Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem (fun w => dist w (s:ℂ)) hm,hbad⟩)
    exact (not_lt_of_ge (Finset.min'_le S _ hin)) (hd.trans_lt hu)
  · exact fun h' => ⟨h'.1,h'.2.trans hR.le⟩

theorem signed_scaling (s k : ℕ) {R U : ℝ} (hu : U ≠ 0)
    (he : poles s U = poles s R) :
    PrimeMomentBlocks.error s R k =
      PrimeMomentBlocks.error s U k * (R/U)^(k+1) := by
  unfold PrimeMomentBlocks.error PrimeMomentBlocks.remainder
  rw [he]
  simp only [← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]
  rw [div_pow]
  field_simp
  <;> ring

theorem geometric_remainder {s : ℕ} (hs : 3 ≤ s) {R : ℝ} (hR : 0 < R)
    (hRs : R < (s:ℝ)-1/2) :
    ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧ ∀ k : ℕ,
      |PrimeMomentBlocks.error s R k| ≤ C * q^(k+1) := by
  obtain ⟨U,hu,ht,he⟩ := enlarge_radius s hRs
  have hp := hR.trans hu
  obtain ⟨C,hC⟩ := error_bound hs hp ht
  refine ⟨max 1 C,R/U,zero_lt_one.trans_le (le_max_left _ _),div_pos hR hp,
    (div_lt_one hp).mpr hu,fun k => ?_⟩
  rw [signed_scaling s k hp.ne' he,abs_mul,abs_of_pos (pow_pos (div_pos hR hp) _)]
  exact mul_le_mul_of_nonneg_right ((hC k).trans (le_max_right _ _)) (by positivity)

theorem prime_expansion_geometric {s : ℕ} (hs : 3 ≤ s) :
    ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧ ∀ k : ℕ,
      |deficit s (testRadius s) k -
        ∑ z ∈ poles s (testRadius s),
          (order z : ℝ) * (wave s (testRadius s) z ^ (k+1)).re| ≤ C * q^(k+1) := by
  have h : 3 ≤ (s:ℝ) := by exact_mod_cast hs
  have ha : 0 < (s:ℝ)^2 - s := by nlinarith
  have hb : testRadius s < (s:ℝ)-1/2 :=
    (Real.sqrt_lt ha.le (by linarith : (0:ℝ) ≤ (s:ℝ)-1/2)).mpr (by nlinarith)
  obtain ⟨C,q,hC,hq,hq',he⟩ := geometric_remainder hs (Real.sqrt_pos.mpr ha) hb
  refine ⟨C,q,hC,hq,hq',fun k => ?_⟩
  rw [deficit_identity hs,add_sub_cancel_right]
  exact he k

/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.enlarge_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms enlarge_radius
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.signed_scaling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signed_scaling
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.geometric_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms geometric_remainder
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.prime_expansion_geometric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prime_expansion_geometric

end RiemannResearch.RH.Burnol.PrimeAiryGrid
