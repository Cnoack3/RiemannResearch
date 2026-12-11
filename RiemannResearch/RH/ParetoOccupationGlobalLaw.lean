import RiemannResearch.RH.ParetoOccupationSimpleSupport
import RiemannResearch.Probability.EventWindowTrajectory
import RiemannResearch.RH.ParetoOccupationWindowLift
import RiemannResearch.RH.ParetoOccupationGlobalWindows

/-! # A single realization of the compatible occupation laws

A trajectory of labelled samples realizes the prescribed adjacent restrictions.
Summing disjoint shells gives one measure on the full frequency line.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace RiemannResearch.RH.Pareto.OccupationLaw
open MellinFrequency MellinOccupations MellinSpectralMass PositiveOccupations
open RiemannResearch.Probability.EventLimit RiemannResearch.Probability.FiniteSelection
open SparseMellin (box)

theorem boxes_monotone : Monotone box := by
  intro i j hij
  have h : (i : ℝ) ≤ j := by exact_mod_cast hij
  exact Icc_subset_Icc (neg_le_neg h) h

theorem boxes_cover : (⋃ n, box n) = univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨n, hn⟩ := exists_nat_ge |x|
  exact mem_iUnion.mpr ⟨n, abs_le.mp hn⟩

theorem WindowLaws.realize {p : ℕ → ℝ} {hp : ∀ j, p j ∈ Icc (0 : ℝ) 1}
    {P : ℕ → Measure (Measure ℝ)} (h : WindowLaws p hp box P) :
    ∃ L : Measure (Measure ℝ), IsProbabilityMeasure L ∧
      (∀ n, L.map (fun m => m.restrict (box n)) = P n) ∧
      ∀ᵐ m ∂L, ∀ n, m (box n) < ⊤ := by
  have hb (n : ℕ) : MeasurableSet (box n) := measurableSet_Icc
  obtain ⟨Q, hQ, hpush⟩ := h.lift hb
  let F := fun n => sampleWindow (box n)
  let r := fun n (m : Measure ℝ) => m.restrict (box n)
  have hF (n : ℕ) : Measurable (F n) := measurable_sampleWindow (hb n)
  have hr (n : ℕ) : Measurable (r n) := measurable_restriction (hb n)
  have hpj (n : ℕ) : (P (n + 1)).map (r n) = P n :=
    h.consistent n (n + 1) (boxes_monotone (Nat.le_succ n))
  obtain ⟨W, hW, hcoord, hpairs⟩ := exists_trajectory P Q F r hF hr hpush hpj
  let X := fun n (ω : ℕ → WindowSample) => F n (ω n)
  have hX (n : ℕ) : Measurable (X n) := (hF n).comp (measurable_pi_apply n)
  have hlaw (n : ℕ) : W.map (X n) = P n := by
    change W.map (F n ∘ fun ω => ω n) = _
    rw [← Measure.map_map (hF n) (measurable_pi_apply n), hcoord, hpush]
  obtain ⟨G, hG, hae, hl⟩ := exists_global_of_window_pairs W hb boxes_monotone
    boxes_cover h.support X hX hlaw hpairs
  refine ⟨W.map G, Measure.isProbabilityMeasure_map hG.aemeasurable, ?_, ?_⟩
  · intro n
    rw [Measure.map_map (hr n) hG]
    exact hl n
  · have hmeas : MeasurableSet {m : Measure ℝ | ∀ n, m (box n) < ⊤} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun n => (Measure.measurable_coe (hb n)) measurableSet_Iio
    apply (ae_map_iff hG.aemeasurable hmeas).mpr
    exact hae.mono fun _ hm n => (hm n).2

def GlobalLaw (p : ℕ → ℝ) (hp : ∀ j, p j ∈ Icc (0 : ℝ) 1)
    (L : Measure (Measure ℝ)) : Prop :=
  IsProbabilityMeasure L ∧ (∀ᵐ m ∂L, ∀ n, m (box n) < ⊤) ∧
    WindowLaws p hp box (fun n => L.map (fun m => m.restrict (box n)))

/-- A single event of probability one works simultaneously for all
bounded windows, including windows chosen after observing the sample. -/
theorem GlobalLaw.ae_simple {p : ℕ → ℝ} {hp : ∀ j, p j ∈ Icc (0 : ℝ) 1}
    {L : Measure (Measure ℝ)} (h : GlobalLaw p hp L) :
    ∀ᵐ m ∂L, ∀ B : Set ℝ, (∃ n, B ⊆ box n) →
      ∃ k : ℕ, ∃ x : Fin k → ℝ, Function.Injective x ∧ m.restrict B = atoms x := by
  have he (n : ℕ) : ∀ᵐ m ∂L,
      ∃ k : ℕ, ∃ x : Fin k → ℝ, Function.Injective x ∧ m.restrict (box n) = atoms x := by
    have hr := measurable_restriction (show MeasurableSet (box n) from measurableSet_Icc)
    exact (ae_map_iff hr.aemeasurable measurableSet_finite_simple).mp (h.2.2.ae_finite_simple n)
  filter_upwards [ae_all_iff.mpr he] with m hm
  rintro B ⟨n,hn⟩
  obtain ⟨k,x,hx,hxm⟩ := hm n
  obtain ⟨j,y,hy,hyx⟩ := restrict_atoms_sorted B x hx
  refine ⟨j,y,hy.injective,?_⟩
  rwa [← hxm, Measure.restrict_restrict_of_subset hn] at hyx

theorem exists_global_law (p : ℕ → ℝ) (hp : ∀ j, p j ∈ Icc (0 : ℝ) 1)
    (hs : ∀ n, Summable (fun j => p j * localMellinModeMass (box n) j)) :
    ∃ L, GlobalLaw p hp L := by
  obtain ⟨P,hP⟩ := exists_window_laws p hp box (fun _ => measurableSet_Icc) hs
  obtain ⟨L,hL,hh,ha⟩ := hP.realize
  refine ⟨L,hL,ha,?_⟩
  exact (funext hh).symm ▸ hP

/-- The laws on an arbitrary family of bounded Borel windows are the
restrictions of the same global sample. The finite-cutoff TV budget is retained. -/
theorem GlobalLaw.bounded_windows {p : ℕ → ℝ} {hp : ∀ j, p j ∈ Icc (0 : ℝ) 1}
    {L : Measure (Measure ℝ)} (h : GlobalLaw p hp L)
    {ι : Type*} (W : ι → Set ℝ) (hW : ∀ i, MeasurableSet (W i))
    (hb : ∀ i, ∃ n, W i ⊆ box n)
    (hs : ∀ i, Summable (fun j => p j * localMellinModeMass (W i) j)) :
    WindowLaws p hp W (fun i => L.map (fun m => m.restrict (W i))) := by
  obtain ⟨P, hP⟩ := exists_window_laws p hp W hW hs
  have he (i : ι) : L.map (fun m => m.restrict (W i)) = P i := by
    obtain ⟨n,hn⟩ := hb i
    let r := fun m : Measure ℝ => m.restrict (W i)
    let t := fun m : Measure ℝ => m.restrict (box n)
    have hr : Measurable r := measurable_restriction (hW i)
    have ht : Measurable t := measurable_restriction measurableSet_Icc
    have hrt : r ∘ t = r := by
      funext m
      exact Measure.restrict_restrict_of_subset hn
    have : IsProbabilityMeasure (L.map t) := h.2.2.probability n
    have : IsProbabilityMeasure (P i) := hP.probability i
    have hmap (N : ℕ) :
        (windowCut p hp (box n) N).map r = windowCut p hp (W i) N := by
      change ((truncation p hp N).map t).map r = _
      rw [Measure.map_map hr ht, hrt]
      rfl
    have hlim := map_eq hr hmap (h.2.2.events n) (hP.events i)
    change (L.map t).map r = P i at hlim
    rw [Measure.map_map hr ht, hrt] at hlim
    exact hlim
  exact (funext he).symm ▸ hP

theorem sparse_global_law : ∃ L, GlobalLaw sparseOccupation sparseOccupation_bounds L :=
  exists_global_law _ _ (fun _ => sparse_local_mass Subset.rfl)

theorem harmonic_global_law :
    ∃ L, GlobalLaw harmonicOccupation
      (fun j => ⟨(harmonicOccupation_pos j).le, harmonicOccupation_le_one j⟩) L := by
  apply exists_global_law
  intro n
  have : IsFiniteMeasure (frequencyMeasure.restrict (box n)) := by
    apply isFiniteMeasure_restrict.2
    simp only [frequencyMeasure, box, Measure.smul_apply, smul_eq_mul, Real.volume_Icc]
    finiteness
  exact harmonic_local_mass_summable _

end RiemannResearch.RH.Pareto.OccupationLaw
