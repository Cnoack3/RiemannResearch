import RiemannResearch.Analysis.PassageMomentWindows
import RiemannResearch.Analysis.ReflectedPassageSubpower

/-!
# What a fixed saving would prove

Source: Chapter 04 moment estimate, Section 5. This equivalence uses only
the internal Ingham bound and the visibility of each single fixed ordinate.
The fixed strip and the existence of a saving are both open.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate ActualInfinitePrimeTorus PrimeOrbitCosine
namespace PassageMoment

/-- A uniform strip for all the actual positive-height cutoffs. -/
def FixedStrip : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ T : ℝ, ∀ ρ ∈ ActualZeroOrdinate.cutoff T, b ≤ gap ρ

def Saving (o : RowOrder) (n : ℝ → ℕ) (p : ℝ → ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ᶠ T : ℝ in atTop, rate o (n T) T (p T) ≤
    1/2 - Real.log T / (p T * top (n T)) - η

theorem strip_of_saving (o : RowOrder) (n : ℝ → ℕ) (p : ℝ → ℝ)
    (hn : Tendsto n atTop atTop)
    (hs : ∀ᶠ T : ℝ in atTop, Real.log T ≤ p T * top (n T))
    (h : Saving o n p) : FixedStrip := by
  obtain ⟨η,hη,hf⟩ := h
  let b := min (1/8) (η/4)
  have hb : 0 < b := lt_min (by norm_num) (by positivity)
  have hb₁ : b ≤ 1/8 := min_le_left _ _
  have hb₂ : b ≤ η/4 := min_le_right _ _
  refine ⟨b,hb,?_⟩
  intro H ρ hρ
  by_contra! hc
  obtain ⟨hz,hpos,hh⟩ := mem_cutoff.mp hρ
  let a := 1/2 - 2*b
  have ha : 0 < a := by unfold a; linarith
  have had : a < |ρ.re - 1 / 2| := by unfold gap at hc; unfold a; linarith
  have hg := (reflectedOrigin_over_power_diverges o had hpos).comp hn
  obtain ⟨T,hr,ht,hT,hn',hl,hs',hlog,hN,hcount,hupper,_⟩ := (hf.and_eventually
    ((hg.eventually_ge_atTop (2 * Real.sqrt 2)).and ((eventually_ge_atTop H).and
    ((hn.eventually_gt_atTop 0).and ((eventually_gt_atTop (1:ℝ)).and
    (hs.and ((loglog_small (1/b)).and eventually_cost))))))).exists
  have hmem : ρ ∈ ActualZeroOrdinate.cutoff T := mem_cutoff.mpr ⟨hz,hpos,hh.trans hT⟩
  let c : Copies T := ⟨⟨ρ,hmem⟩, ⟨0,multiplicity_pos hmem⟩⟩
  have htop := top_pos (n T)
  have hsp := (Real.log_pos hl).trans_le hs'
  have hp := pos_of_mul_pos_left hsp htop.le
  have hx : Real.exp (a * top (n T)) ≤ excess o (n T) c.1.1 := by
    apply le_trans _ (le_max_right _ _)
    change Real.exp (a * top (n T)) ≤
      reflectedOrigin o (n T) ((n T)^3) (ρ.re-1/2) ρ.im / Real.sqrt 2 -
        reflectedOrigin o (n T) ((n T)^3) 0 ρ.im / Real.sqrt 2
    rw [← sub_div]
    apply (le_div_iff₀ (by positivity : 0 < Real.sqrt 2)).mpr
    have hcrit := (abs_le.mp (reflectedOrigin_critical o hn' (by positivity : 0 < (n T)^3)
      ρ.im)).2
    have he := Real.one_le_exp (mul_pos ha htop).le
    have ht' : 2 * Real.sqrt 2 * Real.exp (a * top (n T)) ≤
        reflectedOrigin o (n T) ((n T)^3) (ρ.re-1/2) ρ.im :=
      (le_div_iff₀ (Real.exp_pos _)).mp ht
    nlinarith [mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg 2)]
  have he := (div_le_iff₀ htop).mp ((rate_lower o (n T) hp hN c hx).trans hr)
  have he' := mul_le_mul_of_nonneg_left he hp.le
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hb] at hlog
  have hcharge := mul_le_mul_of_nonneg_right hs' hb.le
  have hg' := mul_le_mul_of_nonneg_right (show 4*b ≤ η by linarith) hsp.le
  have hsub : p T * (Real.log (Ncount 0 T : ℝ) / p T) = Real.log (Ncount 0 T : ℝ) :=
    mul_div_cancel₀ _ hp.ne'
  have hsub' := mul_div_cancel₀ (Real.log T) hsp.ne'
  unfold a at he'
  linarith [mul_pos hb hsp]

/-- The reverse direction gives an eventual bound, even if p varies. -/
theorem eventual_of_strip (o : RowOrder) (n : ℝ → ℕ) (p : ℝ → ℝ)
    {a k : ℝ} (ha : 0 < a) (hak : a < k) (hk : 3 ≤ k) (hS : Slope a)
    (hn : Tendsto n atTop atTop)
    (hs : ∀ᶠ T : ℝ in atTop, k * Real.log T ≤ p T * top (n T))
    (h : FixedStrip) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ T : ℝ in atTop, rate o (n T) T (p T) ≤
      1/2 - Real.log T / (p T * top (n T)) - η := by
  obtain ⟨b,hb,hh⟩ := h
  obtain ⟨C,hC,hcount⟩ := hS
  have hk0 := ha.trans hak
  let η := min (1/12) ((k-a)*b/(2*k))
  have hη : 0 < η := lt_min (by norm_num) (div_pos (mul_pos (sub_pos.mpr hak) hb)
    (by positivity))
  have hη₁ : η ≤ 1/12 := min_le_left _ _
  have hη₂ : η * (2*k) ≤ (k-a)*b :=
    (le_div_iff₀ (by positivity : 0 < 2*k)).mp (min_le_right _ _)
  refine ⟨η,hη,?_⟩
  filter_upwards [hs, hcount, hn.eventually_gt_atTop 0, eventually_cost,
    (top_tendsto.comp hn).eventually_ge_atTop (12 * Real.log 2),
    loglog_small ((C+2)/(k*η)), eventually_gt_atTop (1:ℝ)]
    with T hsp hc hn' ⟨hN,hNL,_,hcost⟩ ht hlog hT
  have hL := Real.log_pos hT
  have htop := top_pos (n T)
  have hpos := (mul_pos hk0 hL).trans_le hsp
  have hp := pos_of_mul_pos_left hpos htop.le
  have hdiv : Real.log T / (p T * top (n T)) ≤ 1/3 := by
    rw [div_le_div_iff₀ hpos (by norm_num : (0:ℝ)<3)]
    nlinarith
  change 12 * Real.log 2 ≤ top (n T) at ht
  rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hk0 hη)] at hlog
  apply rate_of_counts (b := 2*η) (E := C * Real.log (Real.log T)) o hn' hp hN
  · nlinarith [mul_le_mul_of_nonneg_right hdiv htop.le,
      mul_le_mul_of_nonneg_right hη₁ htop.le]
  · intro ρ hρ
    refine (hc ρ hρ).trans (Real.exp_le_exp.mpr (add_le_add_right ?_ _))
    have hg := hh T ρ hρ
    have hm : a * gap ρ ≤ k * (gap ρ - 2*η) := by
      nlinarith [mul_le_mul_of_nonneg_left hg (sub_pos.mpr hak).le]
    have hnneg : 0 ≤ gap ρ - 2*η := nonneg_of_mul_nonneg_right
      ((mul_pos ha (gap_pos hρ)).le.trans hm) hk0
    nlinarith [mul_le_mul_of_nonneg_left hm hL.le, mul_le_mul_of_nonneg_right hsp hnneg]
  · linarith [mul_div_cancel₀ (Real.log T) hpos.ne', mul_le_mul_of_nonneg_right hsp hη.le]

/-- On a fixed strip the exact denominator in Ingham's exponent
gives a strictly better slope. This includes the endpoint k = 3. -/
theorem smaller_slope (hstrip : FixedStrip) : ∃ a : ℝ, 0 < a ∧ a < 3 ∧ Slope a := by
  obtain ⟨C, hC, h⟩ := exists_ingham_littlewood_density_all_heights
  obtain ⟨b,hb,hedge⟩ := hstrip
  let a := 3/(1+b)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < 3 := (div_lt_iff₀ (by positivity : 0 < 1+b)).mpr (by linarith)
  refine ⟨a,ha,ha',4,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop C,
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hT hL hL1
  intro ρ hρ
  have hu := gap_pos hρ
  have hv : gap ρ ≤ 1/2 := sub_le_self _ (abs_nonneg _)
  have hs : 1 - gap ρ ∈ Set.Icc (1/2:ℝ) 1 := ⟨by linarith, by linarith⟩
  let q := 3 * (1 - (1 - gap ρ)) / (2 - (1 - gap ρ))
  have hq : q ≤ a * gap ρ := by
    unfold q
    apply (div_le_iff₀ (by linarith : 0 < 2 - (1 - gap ρ))).mpr
    have he : a * (1+b) = 3 := div_mul_cancel₀ _ (by positivity : 1+b ≠ 0)
    have hbound := mul_le_mul_of_nonneg_left (hedge T ρ hρ) (mul_pos ha hu).le
    have he' : a * (1+b) * gap ρ = 3 * gap ρ := by rw [he]
    linarith
  have hq' : q ≤ 1 := by
    unfold q
    apply (div_le_iff₀ (by linarith : 0 < 2 - (1 - gap ρ))).mpr
    linarith
  have hTp : 0 < T := by linarith
  have hLp : 0 < Real.log T := by linarith
  refine (h T hT _ hs).trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans ?_)
  change C * (T ^ q * Real.log T ^ ((2:ℝ) + q)) ≤ _
  calc
    _ ≤ Real.log T * (T ^ (a * gap ρ) * Real.log T ^ (3:ℝ)) := by
      have hT1 : 1 ≤ T := by linarith
      gcongr
      linarith
    _ = _ := by
      rw [Real.rpow_def_of_pos hTp, Real.rpow_def_of_pos hLp,
        show 4 * Real.log (Real.log T) + a * Real.log T * gap ρ =
          Real.log (Real.log T) + (Real.log T * (a * gap ρ) + Real.log (Real.log T) * 3) by ring,
        Real.exp_add, Real.exp_add, Real.exp_log hLp]

theorem fixed_iff (o : RowOrder) (n : ℝ → ℕ) (p : ℝ → ℝ)
    {k : ℝ} (hk : 3 ≤ k) (hn : Tendsto n atTop atTop)
    (hs : ∀ᶠ T : ℝ in atTop, k * Real.log T ≤ p T * top (n T)) :
    Saving o n p ↔ FixedStrip := by
  constructor
  · apply strip_of_saving o n p hn
    filter_upwards [hs, eventually_gt_atTop (1:ℝ)] with T h hT
    nlinarith [Real.log_pos hT]
  · intro h
    obtain ⟨a,ha,ha',hS⟩ := smaller_slope h
    obtain ⟨η,hη,hf⟩ := eventual_of_strip o n p ha (ha'.trans_le hk) hk hS hn hs h
    exact ⟨η,hη,hf.frequently⟩

end PassageMoment
end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
