import RiemannResearch.Probability.SineJanossyPrefix
import RiemannResearch.Probability.EventWindowTrajectory

/-! # Extension of consistent simple point processes on bounded windows

An adjacent-window coupling glues the finite interiors. Vanishing void
probabilities in the two tails ensure that the resulting set has the
two-sided ordering used by the sine process.
-/

noncomputable section
open Set MeasureTheory Function Filter
open scoped Classical ENNReal Topology

namespace RiemannResearch.Probability.OrderedPalm.Janossy

def exhaust (n : ℕ) : Window :=
  ⟨Ioc (-(n : ℝ)) n, measurableSet_Ioc, -(n : ℝ), n, Ioc_subset_Icc_self⟩

theorem exhaust_mono {m n : ℕ} (h : m ≤ n) :
    (exhaust m).carrier ⊆ (exhaust n).carrier := by
  have he : (m : ℝ) ≤ n := by exact_mod_cast h
  exact Ioc_subset_Ioc (neg_le_neg he) he

private theorem exhaust_interval (a b : ℝ) : ∃ n, Icc a b ⊆ (exhaust n).carrier := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (-a) b)
  obtain ⟨ha, hb⟩ := max_lt_iff.mp hn
  exact ⟨n, fun _ hx => ⟨(show -(n : ℝ) < a by linarith).trans_le hx.1, hx.2.trans hb.le⟩⟩

theorem exhaust_contains (A : Window) : ∃ n, A.carrier ⊆ (exhaust n).carrier := by
  obtain ⟨a,b,h⟩ := A.bounded
  obtain ⟨n,hn⟩ := exhaust_interval a b
  exact ⟨n,h.trans hn⟩

private theorem points_ext {S T : PointSet} (h : S.points = T.points) : S = T := by
  rcases S with ⟨s,hs,ha,hb⟩
  rcases T with ⟨t,ht,hc,hd⟩
  change s = t at h
  subst t
  rfl

private theorem in_clip {A : Window} {t : ℝ} (ht : t ∈ A.carrier) (S₀ S : PointSet) :
    t ∈ (clipped A S₀ S).points ↔ t ∈ S.points := by
  change (t ∈ S.points ∩ A.carrier ∪ (S₀.points \ A.carrier)) ↔ _
  simp [ht]

private theorem clip_void {A U : Window} (h : U.carrier ⊆ A.carrier) (S₀ : PointSet) :
    clipped A S₀ ⁻¹' PointSet.avoids U.carrier = PointSet.avoids U.carrier := by
  ext S
  change Disjoint (clipped A S₀ S).points U.carrier ↔ Disjoint S.points U.carrier
  rw [Set.disjoint_left,Set.disjoint_left]
  exact ⟨fun e _ ht hu => e ((in_clip (h hu) S₀ S).2 ht) hu,
    fun e _ ht hu => e ((in_clip (h hu) S₀ S).1 ht) hu⟩

theorem extend_avoids {μ ν : ProbabilityMeasure PointSet} {A U : Window} {S₀ : PointSet}
    (h : (μ : Measure PointSet).map (clipped A S₀) = (ν : Measure PointSet))
    (hU : U.carrier ⊆ A.carrier) :
    (μ : Measure PointSet).real (PointSet.avoids U.carrier) =
      (ν : Measure PointSet).real (PointSet.avoids U.carrier) := by
  rw [← h, map_measureReal_apply (measurable_clipped A S₀) (measurableSet_avoids U),
    clip_void hU]

private def interiors (X : ℕ → PointSet) : Set ℝ :=
  ⋃ n, (X n).points ∩ (exhaust n).carrier

private def compatible (S₀ : PointSet) (X : ℕ → PointSet) : Prop :=
  ∀ n, X n = clipped (exhaust n) S₀ (X (n+1))

private theorem interior_eq {X : ℕ → PointSet} {S₀ : PointSet} (hc : compatible S₀ X)
    {n : ℕ} {t : ℝ} (ht : t ∈ (exhaust n).carrier) :
    t ∈ interiors X ↔ t ∈ (X n).points := by
  have transition (i : ℕ) (hi : t ∈ (exhaust i).carrier) :
      t ∈ (X i).points ↔ t ∈ (X (i+1)).points := by
    rw [hc i]
    exact in_clip hi _ _
  have later (i j : ℕ) (hi : t ∈ (exhaust i).carrier) (hij : i ≤ j) :
      t ∈ (X i).points ↔ t ∈ (X j).points := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hij ih => exact ih.trans (transition j (exhaust_mono hij hi))
  refine ⟨fun h => ?_, fun h => mem_iUnion.mpr ⟨n,h,ht⟩⟩
  obtain ⟨m,hm,ht'⟩ := mem_iUnion.mp h
  rcases le_total m n with hmn | hnm
  · exact (later m n ht' hmn).mp hm
  · exact (later n m ht hnm).mpr hm

private def fullPath (S₀ : PointSet) (X : ℕ → PointSet) : Prop :=
  compatible S₀ X ∧
    (∀ a : ℕ, ∃ n : ℕ, ¬Disjoint (X n).points (Ioc (a : ℝ) n)) ∧
    (∀ a : ℕ, ∃ n : ℕ, ¬Disjoint (X n).points (Ioc (-(n : ℝ)) (-(a : ℝ))))

private def assemble (S₀ : PointSet) (X : ℕ → PointSet) (hg : fullPath S₀ X) : PointSet where
  points := interiors X
  locallyFinite a b := by
    obtain ⟨n,hn⟩ := exhaust_interval a b
    exact ((X n).locallyFinite a b).subset fun _ hx => ⟨(interior_eq hg.1 (hn hx.2)).mp hx.1,hx.2⟩
  above a := by
    obtain ⟨m,hm⟩ := exists_nat_gt a
    obtain ⟨n,hn⟩ := hg.2.1 m
    obtain ⟨t,ht,hmn⟩ := Set.not_disjoint_iff.mp hn
    have ht' : t ∈ (exhaust n).carrier :=
      ⟨lt_of_le_of_lt ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans (Nat.cast_nonneg m))
        hmn.1, hmn.2⟩
    exact ⟨t, mem_iUnion.mpr ⟨n,ht,ht'⟩, hm.trans hmn.1⟩
  below a := by
    obtain ⟨m,hm⟩ := exists_nat_gt (-a)
    obtain ⟨n,hn⟩ := hg.2.2 m
    obtain ⟨t,ht,hmn⟩ := Set.not_disjoint_iff.mp hn
    have ht' : t ∈ (exhaust n).carrier :=
      ⟨hmn.1,hmn.2.trans ((neg_nonpos.mpr (Nat.cast_nonneg m)).trans (Nat.cast_nonneg n))⟩
    exact ⟨t,mem_iUnion.mpr ⟨n,ht,ht'⟩,hmn.2.trans_lt (by linarith)⟩

private theorem clip_assemble (S₀ : PointSet) (X : ℕ → PointSet) (hg : fullPath S₀ X)
    (n : ℕ) : clipped (exhaust n) S₀ (assemble S₀ X hg) = X n := by
  apply points_ext
  ext t
  by_cases ht : t ∈ (exhaust n).carrier
  · rw [in_clip ht]
    exact interior_eq hg.1 ht
  · rw [hg.1 n]
    change t ∈ interiors X ∩ (exhaust n).carrier ∪ (S₀.points \ (exhaust n).carrier) ↔
      t ∈ (X (n+1)).points ∩ (exhaust n).carrier ∪ (S₀.points \ (exhaust n).carrier)
    simp [ht]

private theorem finite_coupling (P : ℕ → ProbabilityMeasure PointSet) (S₀ : PointSet)
    (hc : ∀ n, (P (n+1) : Measure PointSet).map (clipped (exhaust n) S₀) =
      (P n : Measure PointSet)) :
    ∃ W : Measure (ℕ → ℕ → Bool), IsProbabilityMeasure W ∧
      ∃ X : ℕ → (ℕ → ℕ → Bool) → PointSet, (∀ n, Measurable (X n)) ∧
      (∀ n, W.map (X n) = (P n : Measure PointSet)) ∧
      ∀ᵐ ω ∂W, compatible S₀ (fun n => X n ω) := by
  let e := code ∘ PointSet.enumerate
  let d := Config.pointSet ∘ decode
  have he : Measurable e := measurable_code.comp measurable_enumerate
  have hd : Measurable d := measurable_pointSet.comp measurable_decode
  have hde : LeftInverse d e := by
    intro S
    simp only [e,d,Function.comp_apply,decode_code]
    exact points_ext S.range_enumerate
  let Q (n : ℕ) := (P n : Measure PointSet).map e
  have hQ (n : ℕ) : IsProbabilityMeasure (Q n) :=
    Measure.isProbabilityMeasure_map he.aemeasurable
  have hp (n : ℕ) : (Q n).map d = (P n : Measure PointSet) := by
    rw [show Q n = (P n : Measure PointSet).map e from rfl,
      Measure.map_map hd he, show d ∘ e = id by funext S; exact hde S, Measure.map_id]
  let r := fun n => clipped (exhaust n) S₀
  have hr (n : ℕ) : Measurable (r n) := measurable_clipped _ _
  obtain ⟨W,hW,hm,hpair⟩ := RiemannResearch.Probability.EventLimit.exists_trajectory
    (fun n => (P n : Measure PointSet)) Q (fun _ => d) r (fun _ => hd) hr hp hc
  let X := fun n (ω : ℕ → ℕ → Bool) => d (ω n)
  have hX (n : ℕ) : Measurable (X n) := hd.comp (measurable_pi_apply n)
  refine ⟨W,hW,X,hX,?_,?_⟩
  · intro n
    change W.map (d ∘ fun ω => ω n) = _
    rw [← Measure.map_map hd (measurable_pi_apply n), hm, hp]
  · unfold compatible
    apply ae_all_iff.mpr
    intro n
    let A := {z : PointSet × PointSet | e z.1 = e (r n z.2)}
    have hA : MeasurableSet A := measurableSet_eq_fun (he.comp measurable_fst)
      (he.comp ((hr n).comp measurable_snd))
    have hY : Measurable (fun ω => (X n ω,X (n+1) ω)) := (hX n).prodMk (hX (n+1))
    have hgraph : Measurable (fun y => (r n y,y)) := (hr n).prodMk measurable_id
    have heq : ∀ᵐ ω ∂W, (X n ω,X (n+1) ω) ∈ A := by
      apply (mem_ae_iff_prob_eq_one (hY hA)).mpr
      rw [← Measure.map_apply hY hA]
      have ht : W.map (fun ω => (X n ω,X (n+1) ω)) =
          (P (n+1) : Measure PointSet).map (fun y => (r n y,y)) := hpair n
      rw [ht,Measure.map_apply hgraph hA]
      simp [A]
    filter_upwards [heq] with ω h
    exact hde.injective h

private theorem hit_of_vanishing {Ω : Type*} [MeasurableSpace Ω] {W : Measure Ω}
    {P : ℕ → ProbabilityMeasure PointSet} {X : ℕ → Ω → PointSet} (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, W.map (X n) = (P n : Measure PointSet)) (A : ℕ → Window)
    (ht : Tendsto (fun n => (P n : Measure PointSet) (PointSet.avoids (A n).carrier))
      atTop (𝓝 0)) :
    ∀ᵐ ω ∂W, ∃ n, ¬Disjoint (X n ω).points (A n).carrier := by
  rw [ae_iff]
  refine nonpos_iff_eq_zero.mp (ge_of_tendsto' ht ?_)
  intro n
  rw [← hlaw,Measure.map_apply (hX n) (measurableSet_avoids (A n))]
  apply measure_mono
  intro ω h
  by_contra hn
  exact h ⟨n,hn⟩

/-- Vanishing probabilities of an empty left or right tail suffice for the
two-sided support requirement in the ordered configuration space. -/
theorem extend_windows (P : ℕ → ProbabilityMeasure PointSet) (S₀ : PointSet)
    (hc : ∀ n, (P (n+1) : Measure PointSet).map (clipped (exhaust n) S₀) =
      (P n : Measure PointSet))
    (hp : ∀ a : ℕ, Tendsto (fun n : ℕ =>
      (P n : Measure PointSet) (PointSet.avoids (Ioc (a : ℝ) n))) atTop (𝓝 0))
    (hm : ∀ a : ℕ, Tendsto (fun n : ℕ =>
      (P n : Measure PointSet) (PointSet.avoids (Ioc (-(n : ℝ)) (-(a : ℝ))))) atTop (𝓝 0)) :
    ∃ μ : ProbabilityMeasure PointSet, ∀ n,
      (μ : Measure PointSet).map (clipped (exhaust n) S₀) = (P n : Measure PointSet) := by
  obtain ⟨W,hW,X,hX,hlaw,hcomp⟩ := finite_coupling P S₀ hc
  have hg : ∀ᵐ ω ∂W, fullPath S₀ (fun n => X n ω) := by
    have right (a : ℕ) := hit_of_vanishing hX hlaw
      (fun n => ⟨Ioc (a : ℝ) n,measurableSet_Ioc,a,n,Ioc_subset_Icc_self⟩) (hp a)
    have left (a : ℕ) := hit_of_vanishing hX hlaw
      (fun n => ⟨Ioc (-(n : ℝ)) (-(a : ℝ)),measurableSet_Ioc,
        -(n : ℝ),-(a : ℝ),Ioc_subset_Icc_self⟩) (hm a)
    filter_upwards [hcomp, ae_all_iff.2 right, ae_all_iff.2 left] with ω hx hr hl
    exact ⟨hx,hr,hl⟩
  let bad := {ω | ¬fullPath S₀ (fun n => X n ω)}
  let A := (toMeasurable W bad)ᶜ
  have hA : MeasurableSet A := (measurableSet_toMeasurable _ _).compl
  have ha : ∀ᵐ ω ∂W, ω ∈ A := by
    rw [ae_iff]
    change W ((toMeasurable W bad)ᶜ)ᶜ = 0
    rw [compl_compl,measure_toMeasurable]
    exact ae_iff.mp hg
  have good (ω) (h : ω ∈ A) : fullPath S₀ (fun n => X n ω) := by
    by_contra hn
    exact h (subset_toMeasurable W bad hn)
  let G := fun ω => if h : ω ∈ A then assemble S₀ (fun n => X n ω) (good ω h) else S₀
  have step (ω) (h : ω ∈ A) (n : ℕ) : clipped (exhaust n) S₀ (G ω) = X n ω := by
    rw [show G ω = assemble S₀ (fun n => X n ω) (good ω h) from dif_pos h]
    exact clip_assemble _ _ _ n
  have hG : Measurable G := by
    apply measurable_generateFrom
    rintro _ ⟨U,rfl⟩
    obtain ⟨n,hn⟩ := exhaust_contains U
    let f := A.piecewise (X n) (fun _ => S₀)
    have hf : Measurable f := (hX n).piecewise hA measurable_const
    suffices he : G ⁻¹' PointSet.avoids U.carrier = f ⁻¹' PointSet.avoids U.carrier by
      rw [he]
      exact hf (measurableSet_avoids U)
    ext ω
    simp only [mem_preimage]
    by_cases h : ω ∈ A
    · rw [show f ω = X n ω by simp [f,h], ← step ω h n]
      exact Iff.symm (Set.ext_iff.mp (clip_void hn S₀) (G ω))
    · simp [f,G,h]
  refine ⟨⟨W.map G,Measure.isProbabilityMeasure_map hG.aemeasurable⟩,fun n => ?_⟩
  change (W.map G).map _ = _
  rw [Measure.map_map (measurable_clipped _ _) hG]
  have eq : clipped (exhaust n) S₀ ∘ G =ᵐ[W] X n := ha.mono fun ω h => step ω h n
  exact (Measure.map_congr eq).trans (hlaw n)

end RiemannResearch.Probability.OrderedPalm.Janossy
