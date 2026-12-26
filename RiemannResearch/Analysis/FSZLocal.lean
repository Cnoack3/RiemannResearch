import RiemannResearch.Analysis.FZWeakLimits
import RiemannResearch.Analysis.FZTiltedKernel
import RiemannResearch.Analysis.FZKernelLocalization
import RiemannResearch.Analysis.FZSmoothedStep
import RiemannResearch.Analysis.FZMetricPacket
import RiemannResearch.Analysis.FZEndpointBudget

/-!
# Endpoint recovery from fourth-power packets

Ford, Soundararajan and Zaharescu, arXiv:0805.2745v3, Conjectures 1 and 6,
provide the target interval asymptotics. This finite transfer uses the one-sided
CDF slope, two powers for localization and two for the Parseval mass.
-/

noncomputable section
open Set MeasureTheory Zeta23
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

private theorem packet_far {a d t : ℝ} (hd : 0 < d) (ha : 0 ≤ a)
    (ha' : a + 2 * d ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1) (hi : ¬ (a ≤ t ∧ t ≤ a + 2 * d))
    (n : ℕ) : ‖packet n (a + d) 0 t‖^2 ≤ 1 / d ^ 2 := by
  have hgap : d ≤ |offset (a + d) t| := by
    rw [offset_abs (by constructor <;> linarith) ht]
    refine le_min ?_ ?_
    · rw [le_abs]
      by_cases h : a ≤ t
      · exact Or.inr (by linarith [lt_of_not_ge (fun h' => hi ⟨h,h'⟩)])
      exact Or.inl (by linarith)
    · have ht0 := ht.1
      have ht1 := ht.2
      rcases le_total (a + d) t with h|h
      · rw [abs_of_nonpos (by linarith : a + d - t ≤ 0)]
        linarith
      rw [abs_of_nonneg (by linarith : 0 ≤ a + d - t)]
      linarith
  have hp := packet_edge n (a + d) 0 t
  simp only [abs_zero,mul_zero,Real.exp_zero] at hp
  have hv := (mul_le_mul_of_nonneg_left hgap (norm_nonneg _)).trans hp
  rw [le_div_iff₀ (by positivity : 0 < d ^ 2), ← mul_pow]
  exact pow_le_one₀ (by positivity) hv

private theorem quartic_local {F : ℝ → ℝ} {L K d ε : ℝ} {n : ℕ}
    (hF : Integrable F unitMeasure) (hs : Slope F L)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, |F t| ≤ K) (hL : 0 ≤ L) (hk : 0 ≤ K)
    (hd : 0 < d) (hn : 0 < n) (hε : 0 ≤ ε)
    (hm : ∀ z : ℝ, (n : ℝ) ^ 3 / 2 ≤ ∫ t, ‖packet n z 0 t‖^4 ∂unitMeasure)
    (hw : ∀ z : ℝ, |∫ t, F t * ‖packet n z 0 t‖^4 ∂unitMeasure| ≤ ε * (n : ℝ) ^ 3)
    (a : ℝ) (ha : 0 ≤ a) (ha' : a + 2 * d ≤ 1) :
    F a ≤ 2 * L * d + 2 * ε + 4 * K / ((n : ℝ) * d) ^ 2 ∧
    -F (a + 2 * d) ≤ 2 * L * d + 2 * ε + 4 * K / ((n : ℝ) * d) ^ 2 := by
  let p := fun t => ‖packet n (a + d) 0 t‖^2
  let w := fun t => ‖packet n (a + d) 0 t‖^4
  let u := F a - 2 * L * d
  let v := F (a + 2 * d) + 2 * L * d
  have hp : Integrable p unitMeasure :=
    ((packet_cont _ _ _).norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hw' : Integrable w unitMeasure :=
    ((packet_cont _ _ _).norm.pow 4).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he : ∫ t, p t ∂unitMeasure = n := by simp [p,packet_parseval]
  have hmem : ∀ᵐ t ∂unitMeasure, t ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0 : ℝ)) (b:=1))]
      with t ht
    exact Ioc_subset_Icc_self ht
  have hFw : Integrable (fun t => F t * w t) unitMeasure := by
    refine (hw'.const_mul K).mono' (hF.aestronglyMeasurable.mul hw'.aestronglyMeasurable) ?_
    filter_upwards [hmem] with t ht
    have ht' : 0 ≤ w t := by unfold w; positivity
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ht']
    exact mul_le_mul_of_nonneg_right (hK t ht) ht'
  have hboth : ∀ᵐ t ∂unitMeasure, u * w t - (2 * K / d ^ 2) * p t ≤ F t * w t ∧
      F t * w t ≤ v * w t + (2 * K / d ^ 2) * p t := by
    filter_upwards [hmem] with t ht
    have hw0 : 0 ≤ w t := by unfold w; positivity
    have hp0 : 0 ≤ p t := sq_nonneg _
    by_cases hi : a ≤ t ∧ t ≤ a + 2 * d
    · have h1 := hs a t ha hi.1 ht.2
      have h2 := hs t (a + 2 * d) ht.1 hi.2 ha'
      have hu : u ≤ F t := by unfold u; nlinarith [hi.2]
      have hv : F t ≤ v := by unfold v; nlinarith [hi.1]
      constructor <;> linarith [mul_le_mul_of_nonneg_right hu hw0,
        mul_le_mul_of_nonneg_right hv hw0,show 0 ≤ (2 * K / d ^ 2) * p t by positivity]
    have hu : u - F t ≤ 2 * K := by
      unfold u
      nlinarith [abs_le.mp (hK a ⟨ha,by linarith⟩),abs_le.mp (hK t ht)]
    have hv : F t - v ≤ 2 * K := by
      unfold v
      nlinarith [abs_le.mp (hK (a + 2 * d) ⟨by linarith,ha'⟩),abs_le.mp (hK t ht)]
    have hw2 : w t = p t * p t := by unfold w p; ring
    have htail : 2 * K * w t ≤ (2 * K / d ^ 2) * p t := by
      rw [hw2, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hp0
      have hh := mul_le_mul_of_nonneg_left (packet_far hd ha ha' ht hi n)
        (show 0 ≤ 2 * K by positivity)
      rw [← mul_div_assoc, mul_one] at hh
      exact hh
    constructor <;> linarith [mul_le_mul_of_nonneg_right hu hw0,
      mul_le_mul_of_nonneg_right hv hw0]
  have h1 := integral_mono_ae ((hw'.const_mul u).sub (hp.const_mul (2 * K / d ^ 2)))
    hFw (hboth.mono fun _ h => h.1)
  have h2 := integral_mono_ae hFw ((hw'.const_mul v).add (hp.const_mul (2 * K / d ^ 2)))
    (hboth.mono fun _ h => h.2)
  simp only [Pi.sub_apply,Pi.add_apply] at h1 h2
  rw [integral_sub (hw'.const_mul u) (hp.const_mul _),integral_const_mul,
    integral_const_mul,he] at h1
  rw [integral_add (hw'.const_mul v) (hp.const_mul _),integral_const_mul,
    integral_const_mul,he] at h2
  have h0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hmass : (n : ℝ) ^ 3 / 2 ≤ ∫ t, w t ∂unitMeasure := hm (a + d)
  have hsmall : |∫ t, F t * w t ∂unitMeasure| ≤ ε * (n : ℝ) ^ 3 := hw (a + d)
  have hdiv (b : ℝ) (hb : b * (∫ t, w t ∂unitMeasure) ≤
      ε * (n : ℝ) ^ 3 + 2 * K / d ^ 2 * n) : b ≤ 2 * ε + 4 * K / ((n : ℝ) * d) ^ 2 := by
    apply (mul_le_mul_iff_left₀ (show 0 < ∫ t, w t ∂unitMeasure from
      lt_of_lt_of_le (by positivity) hmass)).mp
    refine hb.trans ?_
    calc
      _ = (2 * ε + 4 * K / ((n : ℝ) * d) ^ 2) * ((n : ℝ) ^ 3 / 2) := by field_simp <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by positivity)
  have hu := hdiv u (by linarith [(abs_le.mp hsmall).2])
  have hv := hdiv (-v) (by linarith [(abs_le.mp hsmall).1])
  unfold u at hu
  unfold v at hv
  constructor <;> linarith

/-- Uniform sharp-interval control. The common endpoint value need not vanish. -/
theorem quartic_abs {F : ℝ → ℝ} {L K d ε : ℝ} {n : ℕ}
    (hF : Integrable F unitMeasure) (hs : Slope F L) (he : F 0 = F 1)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, |F t| ≤ K) (hL : 0 ≤ L) (hk : 0 ≤ K)
    (hd : 0 < d) (hd' : 2 * d ≤ 1) (hn : 0 < n) (hε : 0 ≤ ε)
    (hm : ∀ z : ℝ, (n : ℝ) ^ 3 / 2 ≤ ∫ t, ‖packet n z 0 t‖^4 ∂unitMeasure)
    (hw : ∀ z : ℝ, |∫ t, F t * ‖packet n z 0 t‖^4 ∂unitMeasure| ≤ ε * (n : ℝ) ^ 3)
    (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
    |F z| ≤ 4 * L * d + 2 * ε + 4 * K / ((n : ℝ) * d) ^ 2 := by
  have h := quartic_local hF hs hK hL hk hd hn hε hm hw
  have hub := (h 0 le_rfl (by linarith)).1
  have hlb := (h (1 - 2 * d) (by linarith) (by linarith)).2
  rw [sub_add_cancel] at hlb
  have hld := mul_nonneg hL hd.le
  have hh (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      |F t| ≤ 4 * L * d + 2 * ε + 4 * K / ((n : ℝ) * d) ^ 2 := by
    rw [abs_le]
    constructor
    · by_cases hc : 2 * d ≤ t
      · have ht' := (h (t - 2 * d) (by linarith) (by linarith [ht.2])).2
        rw [sub_add_cancel] at ht'
        linarith
      have hg := hs 0 t le_rfl ht.1 ht.2
      linarith [mul_le_mul_of_nonneg_left (le_of_not_ge hc) hL]
    · by_cases hc : t + 2 * d ≤ 1
      · linarith [(h t ht.1 hc).1]
      have hg := hs t 1 ht.1 ht.2 le_rfl
      have htd : 1 - t ≤ 2 * d := by linarith
      linarith [mul_le_mul_of_nonneg_left htd hL]
  exact hh z hz

/-- Uniform sharp-interval control. The common endpoint value need not vanish. -/
theorem quartic_interval {F : ℝ → ℝ} {L K d ε : ℝ} {n : ℕ}
    (hF : Integrable F unitMeasure) (hs : Slope F L) (he : F 0 = F 1)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, |F t| ≤ K) (hL : 0 ≤ L) (hk : 0 ≤ K)
    (hd : 0 < d) (hd' : 2 * d ≤ 1) (hn : 0 < n) (hε : 0 ≤ ε)
    (hm : ∀ z : ℝ, (n : ℝ) ^ 3 / 2 ≤ ∫ t, ‖packet n z 0 t‖^4 ∂unitMeasure)
    (hw : ∀ z : ℝ, |∫ t, F t * ‖packet n z 0 t‖^4 ∂unitMeasure| ≤ ε * (n : ℝ) ^ 3)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
    |F x - F y| ≤ 8 * L * d + 4 * ε + 8 * K / ((n : ℝ) * d) ^ 2 := by
  have hh := quartic_abs hF hs he hK hL hk hd hd' hn hε hm hw
  have hdv : 8 * K / ((n : ℝ) * d) ^ 2 = 2 * (4 * K / ((n : ℝ) * d) ^ 2) := by ring
  exact (abs_sub _ _).trans (by linarith [hh x hx,hh y hy])

/-- At fixed width n*d ≥ 3, absorb the tail into the supremum of the
centered primitive. The slope alone supplies its initial boundedness. -/
theorem quartic_absorb {F : ℝ → ℝ} {L d ε : ℝ} {n : ℕ}
    (hF : Integrable F unitMeasure) (hs : Slope F L) (he : F 0 = F 1)
    (hL : 0 ≤ L) (hd : 0 < d) (hd' : 2 * d ≤ 1) (hn : 0 < n)
    (hnd : 3 ≤ (n : ℝ) * d) (hε : 0 ≤ ε)
    (hm : ∀ z : ℝ, (n : ℝ) ^ 3 / 2 ≤ ∫ t, ‖packet n z 0 t‖^4 ∂unitMeasure)
    (hw : ∀ z : ℝ, |∫ t, F t * ‖packet n z 0 t‖^4 ∂unitMeasure| ≤ ε * (n : ℝ) ^ 3)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
    |F x - F y| ≤ 16 * L * d + 8 * ε := by
  let S := (fun t => |F t|) '' Icc (0 : ℝ) 1
  let K := sSup S
  have hb : BddAbove S := by
    refine ⟨|F 0| + L, ?_⟩
    rintro _ ⟨t,ht,rfl⟩
    have h₀ := hs 0 t le_rfl ht.1 ht.2
    have h₁ := hs t 1 ht.1 ht.2 le_rfl
    change |F t| ≤ _
    rw [abs_le]
    constructor <;> linarith [le_abs_self (F 0), neg_le_abs (F 0),
      mul_nonneg hL ht.1, mul_le_mul_of_nonneg_left ht.2 hL]
  have hK (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |F t| ≤ K :=
    le_csSup hb ⟨t,ht,rfl⟩
  have hk := (abs_nonneg _).trans (hK x hx)
  have hstep : K ≤ 4 * L * d + 2 * ε + 4 * K / ((n : ℝ) * d) ^ 2 := by
    apply csSup_le (show S.Nonempty from ⟨|F x|,x,hx,rfl⟩)
    rintro _ ⟨t,ht,rfl⟩
    exact quartic_abs hF hs he hK hL hk hd hd' hn hε hm hw t ht
  have hpow : 8 ≤ ((n : ℝ) * d) ^ 2 := by nlinarith [sq_nonneg ((n : ℝ) * d - 3)]
  have hcost : 4 * K / ((n : ℝ) * d) ^ 2 ≤ K / 2 := by
    rw [div_le_iff₀ (by linarith : 0 < ((n : ℝ) * d) ^ 2)]
    linarith [mul_le_mul_of_nonneg_left hpow hk]
  exact (abs_sub _ _).trans (by linarith [hK x hx,hK y hy])

end RiemannResearch.Analysis.FZInterval

end

section
open Set MeasureTheory Zeta23

open Filter
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

/-- For each accuracy one fixed multiple of log T suffices. The smallness
hypothesis involves the packet only, not any individual sharp count. -/
theorem uniform_of_quartic {α : ℝ} {G : ℝ → ℝ} (hg : ContDiff ℝ 1 G)
    (h0 : G 0 = 0) (h1 : G 1 = 0)
    (hm : ∀ (n : ℕ) (z : ℝ), (n : ℝ) ^ 3 / 2 ≤ ∫ t, ‖packet n z 0 t‖^4 ∂unitMeasure)
    (hw : ∀ B ε : ℝ, 0 < B → 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ n : ℕ, 0 < n →
      (n : ℝ) ≤ B * Real.log T → ∀ z : ℝ,
      |∫ t, centered α G T t * ‖packet n z 0 t‖^4 ∂unitMeasure| ≤ ε * (n : ℝ) ^ 3) :
    UniformLimit α G := by
  obtain ⟨K,hK⟩ := hg.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (0 : ℝ) 1) isCompact_Icc
  intro η hη
  let c := η / 64
  have hc : 0 < c := by unfold c; positivity
  have hc' : c / (2 * Real.pi) < c := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  filter_upwards [hw (3 / c + 1) (η / 32) (by positivity) (by positivity),
    eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * c),
    (width_cost K c).eventually_lt_const hc'] with T hp ht hl hl' hcT
  have hT := zero_lt_one.trans ht
  have hlog := Real.log_pos ht
  let d := c / Real.log T
  let n := ⌈3 / d⌉₊
  have hd : 0 < d := div_pos hc hlog
  have hd' : 2 * d ≤ 1 := by
    unfold d
    rw [← mul_div_assoc, div_le_iff₀ hlog]
    linarith
  have hn : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have hnd : 3 ≤ (n : ℝ) * d := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  have hn' : (n : ℝ) ≤ (3 / c + 1) * Real.log T := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 3 / d by positivity)
    have he : 3 / d = 3 / c * Real.log T := by unfold d; field_simp
    change (n : ℝ) < _ at h
    linarith
  let L := (Ncount 0 T : ℝ) / T + (K : ℝ)
  have hs : Slope (centered α G T) L := by
    intro x y hx hxy hy
    have h := slope_residual hK hT α x y hx hxy hy
    unfold centered
    unfold residual at h
    unfold L
    linarith only [h]
  have he : centered α G T 0 = centered α G T 1 := by
    simp [centered,(M_ends α T).1,(M_ends α T).2,h0,h1]
  intro y hy
  have h := quartic_absorb (int_centered α T hg.continuous) hs he
    (by unfold L; positivity) hd hd' hn hnd (by positivity : 0 ≤ η / 32)
    (hm n) (hp n hn hn') y hy 0 (left_mem_Icc.mpr zero_le_one)
  rw [show centered α G T y - centered α G T 0 = residual α G T y by
    unfold centered residual
    rw [(M_ends α T).1,h0]
    ring] at h
  change L * d < c at hcT
  unfold c at hcT
  linarith

end RiemannResearch.Analysis.FZInterval

end
