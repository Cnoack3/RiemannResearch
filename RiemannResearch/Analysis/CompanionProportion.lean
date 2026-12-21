import RiemannResearch.Analysis.CompanionMainTerm
import RiemannResearch.Analysis.VerticalWindowRuns
import RiemannResearch.Analysis.VerticalWindowCofinality
import RiemannResearch.RH.WeilExplicitFormula.ThmD.Mult

/-!
# A proved lower bound for the smoothed companion mass

We transfer the cumulative distinct count in Alpöge–Furman, Theorem D
(arXiv:2608.13637), from its project formalization to decreasing rational
weights. Early ordinates are retained in an additive constant. No conclusion
about constants of order one follows from this proportion alone.
-/

noncomputable section
open Filter Zeta23 LiCriterion
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.CompanionPoisson
open ActualZeroOrdinate CompanionEndpoint VerticalWindows

/-- Integrating an upper bound for every superlevel of a finite weight.
The coefficients themselves can have either sign. -/
private theorem layer_bound {α : Type} (S : Finset α) (a : α → ℝ)
    {B : ℝ} (hb : 0 ≤ B) (w : α → ℝ) (L : ℝ) (hl : 0 ≤ L)
    (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ L)
    (hc : ∀ t : ℝ, 0 < t → ∑ i ∈ S.filter (fun i => t ≤ w i), a i ≤ B) :
    ∑ i ∈ S, a i * w i ≤ B * L := by
  classical
  induction S using Finset.strongInductionOn generalizing w L with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · rw [h, Finset.sum_empty]
      exact mul_nonneg hb hl
    obtain ⟨x,hx,hmin⟩ := S.exists_min_image w h
    obtain ⟨hx₁,hx₂⟩ := hw x hx
    have base : (∑ i ∈ S, a i) * w x ≤ B * w x := by
      rcases hx₁.eq_or_lt with he|he
      · simp [← he]
      have h₀ := hc (w x) he
      rw [Finset.filter_true_of_mem (fun i hi => hmin i hi)] at h₀
      exact mul_le_mul_of_nonneg_right h₀ he.le
    have hw' : ∀ i ∈ S.erase x, 0 ≤ w i - w x ∧ w i - w x ≤ L - w x :=
      fun i hi => ⟨sub_nonneg.mpr (hmin i (Finset.mem_of_mem_erase hi)),
        by linarith [(hw i (Finset.mem_of_mem_erase hi)).2]⟩
    have hr : ∀ t : ℝ, 0 < t →
        ∑ i ∈ (S.erase x).filter (fun i => t ≤ w i - w x), a i ≤ B := by
      intro t ht
      have he : (S.erase x).filter (fun i => t ≤ w i - w x) =
          S.filter (fun i => t + w x ≤ w i) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_erase, le_sub_iff_add_le]
        exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨by
          rintro rfl
          linarith [h.2],h.1⟩,h.2⟩⟩
      rw [he]
      exact hc _ (add_pos_of_pos_of_nonneg ht hx₁)
    have hh := ih _ (Finset.erase_ssubset hx) (fun i => w i - w x)
      (L-w x) (sub_nonneg.mpr hx₂) hw' hr
    have he : (∑ i ∈ S.erase x, a i * (w i - w x)) =
        ∑ i ∈ S, a i * (w i - w x) := by
      simpa only [sub_self,mul_zero,zero_add] using
        Finset.add_sum_erase S (fun i => a i * (w i - w x)) hx
    rw [he] at hh
    simp only [mul_sub,Finset.sum_sub_distrib, ← Finset.sum_mul] at hh
    linarith

private def embed (T : ℝ) : ↥(cutoff T) ↪ NontrivialZero where
  toFun z := ⟨z.1,(mem_cutoff.mp z.2).1⟩
  inj' _ _ h := Subtype.ext (congrArg (fun z : NontrivialZero => z.val) h)

private def up (T : ℝ) := Finset.univ.map (embed T)

private theorem mem_up {T : ℝ} {z : NontrivialZero} :
    z ∈ up T ↔ 0 < z.val.im ∧ z.val.im ≤ T := by
  constructor
  · intro hz
    obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp hz
    exact (mem_cutoff.mp w.2).2
  · intro h
    exact Finset.mem_map.mpr ⟨⟨z.val,mem_cutoff.mpr ⟨z.property,h⟩⟩,Finset.mem_univ _,rfl⟩

private theorem up_sum (T c : ℝ) :
    ∑ z ∈ up T, (c * (zeroMult z.val : ℝ) - 1) =
      c * (Ncount 0 T : ℝ) - (Ndist 0 T : ℝ) := by
  have hd : (cutoff T).card = Ndist 0 T :=
    (Set.ncard_eq_toFinset_card _ (zerosIn_finite 0 T)).symm
  rw [up,Finset.sum_map,Finset.sum_sub_distrib, ← Finset.mul_sum]
  have he : (∑ z : ↥(cutoff T), (zeroMult ((embed T z).val) : ℝ)) = Ncount 0 T :=
    RealXiPrimeCountBudget.cutoff_multiplicity_sum_real T
  rw [he]
  simp [hd]

private theorem pulse_bound {c B : ℝ} (hB : 0 ≤ B)
    (hh : ∀ T : ℝ, c * (Ncount 0 T : ℝ) - Ndist 0 T ≤ B)
    (T : ℝ) {q : ℝ} (hq : 1/2 ≤ q) :
    ∑ z ∈ up T, (c * (zeroMult z.val : ℝ) - 1) * pulse q z ≤ B := by
  classical
  have hp : 0 < q := by linarith
  have hlevel (t : ℝ) (_ : 0 < t) :
      ∑ z ∈ (up T).filter (fun z => t ≤ pulse q z), (c * (zeroMult z.val : ℝ) - 1) ≤ B := by
    let S := (up T).filter (fun z => t ≤ pulse q z)
    change ∑ z ∈ S, (c * (zeroMult z.val : ℝ) - 1) ≤ B
    rcases S.eq_empty_or_nonempty with h|h
    · rw [h,Finset.sum_empty]; exact hB
    obtain ⟨u,hu,hmax⟩ := S.exists_max_image (fun z => z.val.im) h
    obtain ⟨huT,hut⟩ := Finset.mem_filter.mp hu
    have he : S = up u.val.im := by
      ext z
      constructor
      · intro hz
        exact mem_up.mpr ⟨(mem_up.mp (Finset.mem_filter.mp hz).1).1,hmax z hz⟩
      · intro hz
        obtain ⟨hl,hh'⟩ := mem_up.mp hz
        refine Finset.mem_filter.mpr
          ⟨mem_up.mpr ⟨hl,hh'.trans (mem_up.mp huT).2⟩,hut.trans ?_⟩
        unfold pulse
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (add_le_add le_rfl (pow_le_pow_left₀ hl.le hh' 2))
    rw [he,up_sum]
    exact hh _
  have hb := layer_bound (up T) (fun z => c * (zeroMult z.val : ℝ) - 1)
    hB (pulse q) 1 zero_le_one (fun z _ => ⟨pulse_nonneg q z,pulse_le_one hq z⟩) hlevel
  simpa only [mul_one] using hb

/-- An absolute prefix error B gives an absolute error 2B after smoothing.
The factor two accounts for the two signs. -/
theorem mass_of_count (rh : RiemannHypothesis) {c B : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ B)
    (hh : ∀ T : ℝ, c * (Ncount 0 T : ℝ) - Ndist 0 T ≤ B)
    {q : ℝ} (hq : 1/2 ≤ q) : c * full q ≤ mass q + 2 * B := by
  classical
  let f (z : NontrivialZero) := (zeroMult z.val : ℝ) * pulse q z
  have hf : HasSum (CompanionEndpoint.posPart f) (full q / 2) := by
    apply posPart_sum (f:=f) (full_sum rh hq)
    intro z
    unfold f
    rw [bar_mult,pulse,pulse,bar_im,neg_sq]
  have hm : HasSum (CompanionEndpoint.posPart (pulse q)) (mass q / 2) := by
    apply posPart_sum (mass_sum rh hq)
    intro z
    rw [pulse,pulse,bar_im,neg_sq]
  have hhalf : c * (full q / 2) ≤ mass q / 2 + B := by
    rw [← (hf.mul_left c).tsum_eq]
    apply (hf.mul_left c).summable.tsum_le_of_sum_le
    intro S
    obtain ⟨T,hT⟩ := (S.image (fun z => z.val.im)).exists_le
    have hs : S.filter (fun z => 0 < z.val.im) ⊆ up T := by
      intro z hz
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hz
      exact mem_up.mpr ⟨h2,hT _ (Finset.mem_image_of_mem _ h1)⟩
    have hupper : ∑ z ∈ up T, pulse q z ≤ mass q / 2 := by
      have h := hm.summable.sum_le_tsum (up T) (fun z _ => by
        unfold CompanionEndpoint.posPart
        split_ifs <;> first | exact pulse_nonneg q z | exact le_rfl)
      rw [hm.tsum_eq] at h
      refine le_trans (le_of_eq ?_) h
      exact Finset.sum_congr rfl fun z hz =>
        (if_pos (mem_up.mp hz).1).symm
    calc
      _ = ∑ z ∈ S.filter (fun z => 0 < z.val.im), c * f z := by
        simp only [CompanionEndpoint.posPart,Finset.sum_filter,mul_ite,mul_zero]
      _ ≤ ∑ z ∈ up T, c * f z :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun z _ _ =>
          mul_nonneg hc (mul_nonneg (Nat.cast_nonneg _) (pulse_nonneg q z)))
      _ ≤ _ := by
        have hh' := pulse_bound hb hh T hq
        simp only [sub_mul,one_mul,mul_assoc,Finset.sum_sub_distrib] at hh'
        unfold f
        linarith only [hh',hupper]
  linarith only [hhalf]

private theorem full_grows : Tendsto (fun n : ℕ => full (node n)) atTop atTop := by
  have hq : Tendsto node atTop atTop := by
    refine tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)) (fun n => ?_) tendsto_natCast_atTop_atTop
    rw [node_eq]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hl := Real.tendsto_log_atTop.comp
    (hq.atTop_div_const (by positivity : 0 < 2 * Real.pi))
  apply tendsto_atTop.2
  intro M
  filter_upwards [eventually_ge_atTop (4:ℕ),hq.eventually_ge_atTop (max 1 M),
    hl.eventually_ge_atTop 2] with n hn hm ht
  change 2 ≤ Real.log (node n / (2*Real.pi)) at ht
  have hp : 1 ≤ node n := (le_max_left _ _).trans hm
  have hh := (abs_le.mp (full_estimate n hn)).1
  unfold main at hh
  have hu : 1 / (2 * node n) ≤ 1 := by
    have : 0 < node n := by linarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  nlinarith [(le_max_right _ _).trans hm]

theorem mass_of_proportion (rh : RiemannHypothesis) {d : ℝ} (hd : DistinctInput d)
    {c : ℝ} (hc : 0 ≤ c) (hlt : c < d) :
    ∀ᶠ n : ℕ in atTop, c * full (node n) ≤ mass (node n) := by
  let e := (d-c)/2
  have he : 0 < e := half_pos (sub_pos.mpr hlt)
  obtain ⟨U,hU⟩ := hd e he
  let B := (c+e) * (Ncount 0 U : ℝ)
  have hb : 0 ≤ B := by unfold B; positivity
  have hh (T : ℝ) : (c+e) * (Ncount 0 T : ℝ) - Ndist 0 T ≤ B := by
    rcases le_total U T with h|h
    · have hi := hU T h
      rw [show c + e = d - e by unfold e; ring]
      linarith
    · have hi : (Ncount 0 T : ℝ) ≤ (Ncount 0 U : ℝ) := by exact_mod_cast count_mono h
      exact (sub_le_self _ (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hi (by positivity))
  filter_upwards [full_grows.eventually_ge_atTop (2*B / e)] with n hn
  have ht := (div_le_iff₀ he).mp hn
  have hq : 1/2 ≤ node n := by
    rw [node_eq]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hv := mass_of_count rh (by positivity : 0 ≤ c + e) hb hh hq
  linarith only [ht,hv]

theorem proved_proportion (rh : RiemannHypothesis) {c : ℝ}
    (hc : 0 ≤ c) (hlt : c < ThmD.GD 1) :
    ∀ᶠ n : ℕ in atTop, c * full (node n) ≤ mass (node n) :=
  mass_of_proportion rh (d:=ThmD.GD 1) ThmD.thmD₀_dist_mult_cumulative hc hlt

theorem five_sixths (rh : RiemannHypothesis) :
    ∀ᶠ n : ℕ in atTop, 5/6 * main (node n) ≤ mass (node n) := by
  have hg : (5:ℝ)/6 < ThmD.GD 1 := by
    rw [ThmD.GD_eq]
    norm_num
    linarith [HD_gt_two_thirds]
  filter_upwards [proved_proportion rh (by norm_num) hg,eventually_ge_atTop (4:ℕ)]
    with n hn h4
  have hp : 1 ≤ node n := by
    rw [node_eq]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hu : 1 / (2 * node n) ≤ 1 := by
    have : 0 < node n := by linarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith only [hu,hn,(abs_le.mp (full_estimate n h4)).1]

/-- info: 'RiemannResearch.Analysis.CompanionPoisson.mass_of_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mass_of_count

/-- info: 'RiemannResearch.Analysis.CompanionPoisson.mass_of_proportion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mass_of_proportion

/-- info: 'RiemannResearch.Analysis.CompanionPoisson.proved_proportion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms proved_proportion

/-- info: 'RiemannResearch.Analysis.CompanionPoisson.five_sixths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms five_sixths

end RiemannResearch.Analysis.CompanionPoisson
