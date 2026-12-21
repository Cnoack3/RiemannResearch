import RiemannResearch.Analysis.VerticalWindowCofinality
import RiemannResearch.Analysis.XiFirstOrdinateCertificate
import RiemannResearch.Analysis.XiEvenGridZeroWindow
import RiemannResearch.Analysis.MontgomeryFixedAnchorFejer
import RiemannResearch.Analysis.RunEdgeHeight
import RiemannResearch.Analysis.ActualZeroCollisionDensity
import RiemannResearch.RH.WeilExplicitFormula.ThmD.Mult
import RiemannResearch.RH.ParetoGramHeight

/-!
# What the critical simple proportion implies for bad vertical windows

The estimate uses the cumulative form of Theorem D in the vendored
Alpöge–Furman development (arXiv:2608.13637). The low-height certificate
uses the Lean rational kernels in ParetoGramHeight. The strict global
bound with coefficient one is an open goal here.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.VerticalWindows
open ActualZeroOrdinate ActualZeroCollisionCertificate

/-- The heights represented by simple critical zeros, allowing horizontal companions. -/
private def line (T : ℝ) : Finset ℝ := by
  classical
  exact ((cutoff T).filter (fun z => z.re = 1 / 2 ∧ zeroMult z = 1)).image Complex.im

private theorem line_card (T : ℝ) : (line T).card = N0simple 0 T := by
  classical
  unfold line
  rw [Finset.card_image_iff.mpr (by
    intro z hz w hw he
    exact Complex.ext ((Finset.mem_filter.mp hz).2.1.trans
      (Finset.mem_filter.mp hw).2.1.symm) he)]
  rw [← Set.ncard_coe_finset, N0simple]
  congr 1
  ext z
  simp only [Finset.mem_coe, Finset.mem_filter, mem_cutoff, mem_inter_iff, zerosIn,
    mem_ofPred_eq, and_assoc]

private theorem line_witness {T y : ℝ} (hy : y ∈ line T) :
    ∃ c ∈ simpleCriticalCopies T, copyOrdinate T c = y := by
  classical
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨hu,hc⟩ := Finset.mem_filter.mp hz
  exact ⟨⟨⟨z,hu⟩,⟨0,multiplicity_pos hu⟩⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩,rfl⟩

private theorem line_sub (T : ℝ) : line T ⊆ actualOrdinateSupport T := by
  intro y hy
  obtain ⟨c,_,rfl⟩ := line_witness hy
  exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩

private theorem shared (T y : ℝ) (hy : y ∈ line T)
    (hm : 2 ≤ actualOrdinateMultiplicity T y) : 3 ≤ actualOrdinateMultiplicity T y := by
  classical
  obtain ⟨c,hc,rfl⟩ := line_witness hy
  obtain ⟨i,hi,j,hj,hne⟩ := Finset.one_lt_card.mp hm
  by_cases h : c = i
  · exact three_le_multiplicity_of_shared_simpleCritical hc (fun he => hne (h.symm.trans he))
      (Finset.mem_filter.mp hj).2.symm
  · exact three_le_multiplicity_of_shared_simpleCritical hc h (Finset.mem_filter.mp hi).2.symm

/-- At a shared height, subtracting one simple critical occurrence
still leaves at least two copies, by horizontal reflection. -/
def charge (T y : ℝ) : ℕ := by
  classical
  exact (if y ∈ sites T (2 ≤ ·) then 2 else 0) + (if y ∈ line T then 1 else 0)

private theorem charge_le {T y : ℝ} (hy : y ∈ actualOrdinateSupport T) :
    charge T y ≤ actualOrdinateMultiplicity T y := by
  classical
  have hp := multiplicity_pos_at hy
  unfold charge
  split_ifs with hb hl hl
  · exact shared T y hl (mem_sites.mp hb).2
  · exact (mem_sites.mp hb).2
  · exact hp
  · exact Nat.zero_le _

/-- Exact residual after retaining one charge per simple critical height
and two per bad height. No hypothesis on zero locations is required. -/
theorem count_decomposition (T : ℝ) :
    Ncount 0 T = 2 * bad T + N0simple 0 T +
      ∑ y ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T y - charge T y) := by
  classical
  have hind (s : Finset ℝ) (hs : s ⊆ actualOrdinateSupport T) (k : ℕ) :
      (∑ y ∈ actualOrdinateSupport T, if y ∈ s then k else 0) = s.card * k := by
    have he : (actualOrdinateSupport T).filter (· ∈ s) = s := by
      ext y
      exact Finset.mem_filter.trans ⟨And.right,fun hy => ⟨hs hy,hy⟩⟩
    rw [← Finset.sum_filter, he]
    simp
  have hsum : ∑ y ∈ actualOrdinateSupport T, charge T y = 2 * bad T + N0simple 0 T := by
    unfold charge
    rw [Finset.sum_add_distrib, hind (sites T (2 ≤ ·)) (fun _ hy => (mem_sites.mp hy).1) 2,
      hind (line T) (line_sub T) 1, line_card, mul_one, mul_comm, bad]
  rw [actualCount_eq_sum_ordinateMultiplicity, ← hsum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y hy => (Nat.add_sub_of_le (charge_le hy)).symm

theorem two_bad_le (T : ℝ) : 2 * bad T + N0simple 0 T ≤ Ncount 0 T := by
  rw [count_decomposition]
  exact Nat.le_add_right _ _

/-- An unconditional estimate for the bad starts at each sufficiently large
cutoff. The small-width range may depend on that cutoff. -/
theorem volume_upper {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      volume.real (V T h) < ((1 - ThmD.GD 1 + ε) * Ncount 0 T) * h := by
  obtain ⟨A,hA⟩ := ThmD.thmD₀_simple_mult_cumulative ε he
  filter_upwards [eventually_ge_atTop A, eventually_count_pos] with T ht hp
  have hN : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hp
  have hb : 2 * (bad T : ℝ) + N0simple 0 T ≤ (Ncount 0 T : ℝ) := by
    exact_mod_cast two_bad_le T
  filter_upwards [volume_exact T,self_mem_nhdsWithin] with h hv hh
  rw [hv, ThmD.GD_eq]
  exact mul_lt_mul_of_pos_right (by nlinarith only [hb,hA T ht,mul_pos he hN]) hh

/-- One common width range for every cutoff up to 22.4961. -/
theorem empty_through_224961 (rh : RiemannHypothesis) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ T : ℝ, T ≤ 224961 / 10000 → V T h = ∅ := by
  have hz : bad (224961 / 10000) = 0 := (bad_eq_zero_iff _).mpr fun z h =>
    ⟨RH_implies_on_line rh (mem_cutoff.mp h).1,
      RiemannResearch.RH.Pareto.GramTransport.simple_through_224961 rh z h⟩
  filter_upwards [eventually_fine (224961 / 10000)] with h f T hT
  have hs := V_mono hT h
  rw [f.empty_of_zero hz] at hs
  exact Set.eq_empty_of_subset_empty hs

/-- No Riemann hypothesis is used. If a start catches two copies through
20.86, it starts before the first zero and ends beyond 16.6. -/
theorem finite_enclosure {T h : ℝ} (hu : T + h ≤ 2086 / 100) :
    V T h ⊆ Ioo (83 / 5 - h) (359 / 25) := by
  classical
  obtain ⟨z,hz,_⟩ := XiFirstOrdinateCertificate.unique_first_ordinate
  have hm : z ∈ cutoff 15 := by simp [hz]
  have hl := XiEvenGridZeroWindow.first_lt_359_div_25 hm
  intro t ht
  obtain ⟨⟨_,ht⟩,hd⟩ := ht
  unfold delta at hd
  constructor
  · by_contra! hn
    have h1 := (count_mono (show t + h ≤ 83 / 5 by linarith)).trans
      MontgomeryFixedAnchorFejer.count_le_one_through_83_div_5
    omega
  · by_contra! hn
    have h2 := (count_mono (show t + h ≤ 2086 / 100 by linarith)).trans
      XiEvenGridZeroWindow.count_le_two_through_2086_div_100
    have hz' : z ∈ cutoff t := mem_cutoff.mpr
      ⟨(mem_cutoff.mp hm).1,(mem_cutoff.mp hm).2.1,hl.le.trans hn⟩
    have h1 : 0 < Ncount 0 t := by
      rw [count_eq_sum]
      exact lt_of_lt_of_le (multiplicity_pos hz')
        (Finset.single_le_sum (f := zeroMult) (fun _ _ => Nat.zero_le _) hz')
    omega

/-- Every positive width with T+h ≤ 20.86 succeeds, with an explicit
saving of min(h, 2.24). -/
theorem finite_bound {T h : ℝ} (hu : T + h ≤ 2086 / 100) (hp : 0 < h) :
    volume.real (V T h) ≤ max (h - 56 / 25) 0 ∧ volume.real (V T h) < h := by
  have hv := measureReal_mono (μ := volume) (finite_enclosure hu) (by simp [Real.volume_Ioo])
  rw [Real.volume_real_Ioo, show (359:ℝ)/25 - (83 / 5 - h) = h - 56 / 25 by ring] at hv
  exact ⟨hv,hv.trans_lt (max_lt (by linarith) hp)⟩

theorem finite_empty {T h : ℝ} (hu : T + h ≤ 2086 / 100) (hh : h ≤ 56 / 25) :
    V T h = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro t ht
  obtain ⟨hl,hr⟩ := finite_enclosure hu ht
  linarith

/-- Uniform small widths through the unconditional edge-grid cutoff. -/
theorem empty_through_22467 :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ T : ℝ, T ≤ 22467 / 1000 → V T h = ∅ := by
  have hz : bad (22467 / 1000) = 0 := by
    apply (bad_eq_zero_iff _).mpr
    intro z h
    obtain ⟨hz,hp,hu⟩ := mem_cutoff.mp h
    have hs := PrimeRuns.simple_critical_through_22467_div_1000 ⟨z,hz⟩
      (show |z.im| ≤ _ by rwa [abs_of_pos hp])
    exact ⟨hs.2,hs.1⟩
  filter_upwards [eventually_fine (22467 / 1000)] with h f T hT
  have hs := V_mono hT h
  rw [f.empty_of_zero hz] at hs
  exact Set.eq_empty_of_subset_empty hs

/-- info: 'RiemannResearch.Analysis.VerticalWindows.count_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms count_decomposition

/-- info: 'RiemannResearch.Analysis.VerticalWindows.volume_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms volume_upper

/-- info: 'RiemannResearch.Analysis.VerticalWindows.finite_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_bound

/-- info: 'RiemannResearch.Analysis.VerticalWindows.finite_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_empty

/-- info: 'RiemannResearch.Analysis.VerticalWindows.empty_through_22467' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms empty_through_22467

/-- info: 'RiemannResearch.Analysis.VerticalWindows.empty_through_224961' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms empty_through_224961

end RiemannResearch.Analysis.VerticalWindows
