import RiemannResearch.Analysis.RunSquareWindows
import RiemannResearch.Analysis.RunRiseDensity
import RiemannResearch.Analysis.RunSelfAlias
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.RunRiseGenerating
import RiemannResearch.Analysis.RiseVisibility
import RiemannResearch.Analysis.ActualZeroTailReflection
import RiemannResearch.Analysis.ActualZeroDensityWindow
import RiemannResearch.Analysis.ActualInghamSharpDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Two consecutive positions suffice at square slopes

At each slope choose a fastest mode with least real part among ties.
If it leads again later, it was unique at the earlier slope. Two small
samples repeated arbitrarily late then force cancellation between the
two conjugate frequencies. Three such cancellations for one zero are
impossible for a fixed progression index. Thus a zero can be charged at
most three times, including one final tie.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

private def FirstLeader (j : ℕ) (z : ℂ) : Prop :=
  z ∈ modes j ∧ (∀ w ∈ modes j, rate j w ≤ rate j z) ∧
    ∀ w ∈ modes j, rate j w = rate j z → z.re ≤ w.re

private theorem eventually_first {b : ℝ} (hb : 0 ≤ b) (hd : b < maximalDisplacement) :
    ∀ᶠ j : ℕ in atTop, ∃ z, FirstLeader j z ∧ b < rate j z := by
  obtain ⟨j₀,h4,d,hd',⟨u,hu⟩,_⟩ := leading_above hb hd
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp hu
  filter_upwards [fixed_mode_above hm ((hd'.trans_eq he.symm).trans (rate_lt h4 hm))]
    with j hj
  obtain ⟨w,hw,hw'⟩ := Finset.exists_max_image (modes j) (rate j) ⟨u,hj.1⟩
  have hn : (leaders j (rate j w)).Nonempty := ⟨w, Finset.mem_filter.mpr ⟨hw,rfl⟩⟩
  obtain ⟨z,hz,hz'⟩ := Finset.exists_min_image _ Complex.re hn
  obtain ⟨hzm,hze⟩ := Finset.mem_filter.mp hz
  exact ⟨z, ⟨hzm,fun y hy => (hw' y hy).trans_eq hze.symm,
    fun y hy heq => hz' y (Finset.mem_filter.mpr ⟨hy,heq.trans hze⟩)⟩,
    (hj.2.trans_le (hw' u hj.1)).trans_eq hze.symm⟩

/-- Multiply rates by the slope before comparing. The difference of
the resulting affine functions has slope w.re - z.re. -/
theorem rate_crossing (z w : ℂ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (b:ℝ) * (rate b w - rate b z) - a * (rate a w - rate a z) =
      ((b:ℝ) - a) * (w.re - z.re) := by
  unfold rate
  field_simp
  <;> ring

private theorem first_unique {a b : ℕ} (ha : 0 < a) (hab : a < b) {z : ℂ}
    (hz : FirstLeader a z) (hz' : FirstLeader b z)
    {w : ℂ} (hw : w ∈ modes a) (he : rate a w = rate a z) : w = z := by
  have hm : w ∈ modes b := by
    obtain ⟨h₁,h₂,h₃⟩ := mem_cutoff.mp hw
    exact mem_cutoff.mpr ⟨h₁,h₂,h₃.trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hab.le) (by norm_num))⟩
  have hle := hz'.2.1 w hm
  have hx := rate_crossing z w ha (ha.trans hab)
  rw [he,sub_self,mul_zero,sub_zero] at hx
  have hp : (0:ℝ) < (b:ℝ) - a := sub_pos.mpr (Nat.cast_lt.mpr hab)
  have hr : w.re = z.re := by
    refine le_antisymm ?_ (hz.2.2 w hw he)
    by_contra! h
    exact (mul_pos hp (sub_pos.mpr h)).not_ge
      (by rw [← hx]; exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg b) (sub_nonpos.mpr hle))
  refine Complex.ext hr ?_
  have h₁ := (mem_cutoff.mp hw).2.1
  have h₂ := (mem_cutoff.mp hz.1).2.1
  unfold rate at he
  rw [hr] at he
  field_simp at he
  nlinarith only [he,h₁,h₂]

private def Hides (k j : ℕ) (z : ℂ) : Prop :=
  ∃ m : ℤ, Odd m ∧ stride (testValuation j k) *
    (-z.im / Real.pi + (-z.im * z.re / (2 * Real.pi)) / (j:ℝ)) = (m:ℝ)

private theorem hides_of_repeat {k a b : ℕ} (ha : 4 ≤ a) (hab : a < b) {z : ℂ}
    (hz : FirstLeader a z) (hz' : FirstLeader b z) (hp : 0 < rate a z)
    (ht : riseWindows (testValuation a k) 2) : Hides k a z := by
  classical
  have hu := fun {w} (hw : w ∈ modes a) (he : rate a w = rate a z) =>
    first_unique (by omega) hab hz hz' hw he
  have hcard : ((signedModes a).filter (fun i => rate a z ≤ rate a i.1)).card ≤ 2 := by
    have hs : (signedModes a).filter (fun i => rate a z ≤ rate a i.1) ⊆
        ({z} : Finset ℂ) ×ˢ (Finset.univ : Finset Bool) := by
      intro i hi
      obtain ⟨hm,hr⟩ := Finset.mem_filter.mp hi
      obtain ⟨hw,he⟩ := Finset.mem_product.mp hm
      exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr
        (hu hw (le_antisymm (hz.2.1 _ hw) hr)),he⟩
    simpa using Finset.card_le_card hs
  obtain ⟨hv,hv'⟩ := testValuation_spec ha k
  have h := riseWindows.term_test_at hv hv' hp hcard ht
  have hi : (z,true) ∈ signedModes a := Finset.mem_product.mpr ⟨hz.1, Finset.mem_univ _⟩
  obtain ⟨⟨w,e⟩,hw,hr,m,hmo,hme⟩ := odd_partner hv hv' hp h hi le_rfl
  have hwz : w = z := hu (Finset.mem_product.mp hw).1 hr
  subst w
  cases e with
  | false =>
    refine ⟨m,hmo,?_⟩
    rw [← hme]
    congr 1
    simp only [cycleFrequency, signedFrequency, Bool.false_eq_true, ↓reduceIte, freq]
    field_simp
    ring
  | true =>
    rw [sub_self,mul_zero] at hme
    have hem : m = 0 := by exact_mod_cast hme.symm
    exact absurd (show Even m by rw [hem]; exact ⟨0,by norm_num⟩) (Int.not_even_iff_odd.mpr hmo)

private theorem four_of_card {F : Finset ℕ} (h : 3 < F.card) :
    ∃ a ∈ F, ∃ b ∈ F, ∃ c ∈ F, ∃ d ∈ F, a < b ∧ b < c ∧ c < d := by
  have chooseFirst (S : Finset ℕ) (hs : 0 < S.card) :
      ∃ n ∈ S, ∀ m ∈ S.erase n, n < m := by
    have hn := Finset.card_pos.mp hs
    refine ⟨S.min' hn, S.min'_mem hn, ?_⟩
    intro m hm
    obtain ⟨hne,hh⟩ := Finset.mem_erase.mp hm
    exact lt_of_le_of_ne (Finset.min'_le S m hh) (Ne.symm hne)
  obtain ⟨a,ha,ha'⟩ := chooseFirst F (by omega)
  have h₁ := Finset.card_erase_of_mem ha
  obtain ⟨b,hb,hb'⟩ := chooseFirst (F.erase a) (by omega)
  have h₂ := Finset.card_erase_of_mem hb
  obtain ⟨c,hc,hc'⟩ := chooseFirst ((F.erase a).erase b) (by omega)
  have h₃ := Finset.card_erase_of_mem hc
  obtain ⟨d,hd,_⟩ := chooseFirst (((F.erase a).erase b).erase c) (by omega)
  exact ⟨a,ha,b,Finset.mem_of_mem_erase hb,c,Finset.mem_of_mem_erase
    (Finset.mem_of_mem_erase hc),d,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
    (Finset.mem_of_mem_erase hd)),ha' _ hb,hb' _ hc,hc' _ hd⟩

private theorem three_charges {k : ℕ} {F : Finset ℕ} {z : ℂ}
    (h : ∀ m ∈ F, 16 ≤ m^2 ∧ FirstLeader (m^2) z ∧ 0 < rate (m^2) z ∧
      riseWindows (testValuation (m^2) k) 2) : F.card ≤ 3 := by
  by_contra! hf
  obtain ⟨a,ha,b,hb,c,hc,d,hd,hab,hbc,hcd⟩ := four_of_card hf
  have hsq {i j : ℕ} (hij : i < j) : i^2 < j^2 := by nlinarith
  have hu (i : ℕ) (hi : i ∈ F) (hlt : i < d) : Hides k (i^2) z := by
    obtain ⟨hl,hz,hp,ht⟩ := h i hi
    exact hides_of_repeat (by omega) (hsq hlt) hz (h d hd).2.1 hp ht
  exact no_three_self (-z.im / Real.pi) (-z.im * z.re / (2 * Real.pi)) k
    (h a ha).1 (hsq hab) (hsq hbc) (hu a ha (by omega)) (hu b hb (by omega)) (hu c hc hcd)

open scoped Classical in
/-- The index k is fixed across all square slopes. A pass means both
adjacent increments at each of two consecutive progression positions
are at most one, at arbitrarily late starts. -/
def twoPositionTests (k M : ℕ) :=
  (Finset.Icc 2 M).filter fun m => riseWindows (testValuation (m^2) k) 2

/-- Each off-strip leader accounts for at most three successful square roots. -/
theorem twoPosition_count {b : ℝ} (hb : 0 ≤ b) (hd : b < maximalDisplacement) :
    ∃ N : ℕ, ∀ k M : ℕ, ((twoPositionTests k M).card:ℝ) ≤
      N + 3 * rightInclusiveCount (2 * (M:ℝ)) (1 / 2 + b) := by
  classical
  obtain ⟨A,hA⟩ := eventually_atTop.mp (eventually_first hb hd)
  let N := A+16
  refine ⟨N, fun k M => ?_⟩
  let S := twoPositionTests k M
  let F := S.filter (fun m => N ≤ m)
  let Z := (cutoff (2 * (M:ℝ))).filter (fun w : ℂ => 1 / 2 + b ≤ w.re)
  have spec (m : ℕ) (hm : m ∈ F) : m ≤ M ∧ 16 ≤ m^2 ∧ A ≤ m^2 ∧
      riseWindows (testValuation (m^2) k) 2 := by
    obtain ⟨hi,hn⟩ := Finset.mem_filter.mp hm
    obtain ⟨hi',hw⟩ := Finset.mem_filter.mp hi
    have hl : m ≤ m^2 := by nlinarith
    unfold N at hn
    exact ⟨(Finset.mem_Icc.mp hi').2, by omega, by omega, hw⟩
  choose! z hz hp using fun (m : ℕ) (hm : m ∈ F) => hA (m^2) (spec m hm).2.2.1
  have hmem (m : ℕ) (hm : m ∈ F) : z m ∈ Z := by
    have h4 : 4 ≤ m^2 := le_trans (by decide : 4 ≤ 16) (spec m hm).2.1
    have h₁ := (hz m hm).1
    have h₂ := mode_height_of_pos_rate h4 (Nat.pow_le_pow_left (spec m hm).1 2)
      h₁ (hb.trans_lt (hp m hm))
    rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg M)] at h₂
    exact Finset.mem_filter.mpr ⟨h₂,by linarith only [hp m hm,rate_lt h4 h₁]⟩
  have hF : F.card ≤ 3 * Z.card := by
    calc
      _ = ∑ w ∈ Z, (F.filter (fun m => z m = w)).card := by
        simpa using (Finset.sum_fiberwise_of_maps_to (s := F) (t := Z) (g := z)
          hmem (fun _ => (1:ℕ))).symm
      _ ≤ ∑ _w ∈ Z, 3 := by
        apply Finset.sum_le_sum
        intro w _
        apply three_charges (k := k) (z := w)
        intro m hm
        obtain ⟨hi,he⟩ := Finset.mem_filter.mp hm
        rw [← he]
        exact ⟨(spec m hi).2.1,hz m hi,hb.trans_lt (hp m hi),(spec m hi).2.2.2⟩
      _ = _ := by simp [mul_comm]
  have hm : (Z.card : ℝ) ≤ rightInclusiveCount (2 * (M:ℝ)) (1 / 2 + b) := by
    have hm' : Z.card ≤ ∑ w ∈ Z, zeroMult w :=
      (Finset.card_eq_sum_ones _).le.trans (Finset.sum_le_sum fun _ hw =>
        multiplicity_pos (Finset.mem_filter.mp hw).1)
    refine (Nat.cast_le.mpr hm').trans_eq ?_
    rw [Nat.cast_sum, rightInclusiveCount, realSum]
    unfold Z
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w _
    split <;> simp
  have hsub : S ⊆ Finset.range N ∪ F := by
    intro m hm'
    rcases lt_or_ge m N with hl | hu
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hl)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm',hu⟩)
  have hS : S.card ≤ N + 3 * Z.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_range _).le hF))
  have hr : (S.card:ℝ) ≤ (N:ℝ) + 3 * (Z.card:ℝ) := by exact_mod_cast hS
  exact hr.trans (by gcongr)

/-- Even choosing the common progression index afresh at each cutoff
cannot prevent zero density in the presence of a displaced zero. -/
theorem twoPosition_zero (k : ℕ → ℕ) (h : ¬RiemannHypothesis) :
    Tendsto (fun M : ℕ => ((twoPositionTests (k M) M).card:ℝ) / M) atTop (𝓝 0) := by
  have hd := lt_of_le_of_ne maximalDisplacement_nonneg
    (Ne.symm (mt maximalDisplacement_eq_zero_iff_RH.mp h))
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hd (by norm_num : (0:ℝ) < 1/2))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hb'
  let σ := 1 / 2 + b
  let q := 3 * (1 - σ) / (2 - σ)
  have hq : q < 1 := by
    unfold q σ
    rw [div_lt_iff₀ (by linarith only [h₂] : 0 < 2 - (1 / 2 + b))]
    linarith only [hb]
  obtain ⟨N,hN⟩ := twoPosition_count hb.le h₁
  obtain ⟨C,hC,hI⟩ := exists_ingham_density_sharp_all_heights
  have hT : Tendsto (fun M : ℕ => 2 * (M:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  have h₀ : Tendsto (fun M : ℕ => (N:ℝ)/M) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := h₀.add (((isLittleO_log_rpow_rpow_atTop (3+q)
    (sub_pos.mpr hq)).tendsto_div_nhds_zero.comp hT).const_mul (6*C))
  rw [mul_zero, add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall (fun _ => by positivity)) ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with M hM
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hT' : 2 ≤ 2*(M:ℝ) := by linarith
  have hpos : 0 < 2*(M:ℝ) := by linarith
  have hσ : σ ∈ Set.Icc (1/2:ℝ) 1 := by unfold σ; constructor <;> linarith
  have hbound : rightInclusiveCount (2*(M:ℝ)) σ ≤
      C * ((2*(M:ℝ))^q * (Real.log (2*M))^(3+q)) :=
    (hI _ hT' σ hσ).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le)
  have hh := (hN (k M) M).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left hbound (by norm_num : (0:ℝ) ≤ 3)) _)
  apply (div_le_div_of_nonneg_right hh (Nat.cast_nonneg M)).trans_eq
  change ((N:ℝ) + 3 * (C * ((2*(M:ℝ))^q * (Real.log (2*M))^(3+q)))) / M =
    (N:ℝ) / M + 6*C * ((Real.log (2*M))^(3+q) / (2*(M:ℝ))^(1-q))
  rw [Real.rpow_sub hpos 1 q, Real.rpow_one, div_div_eq_mul_div]
  ring

/-- Four one-sided inequalities per window. The common index may depend
on the cutoff M, while starting positions may also depend on the slope. -/
theorem two_positions_iff_RH (k : ℕ → ℕ) :
    (∃ ε : ℝ, 0 < ε ∧ ∃ᶠ M : ℕ in atTop, ε ≤ ((twoPositionTests (k M) M).card:ℝ) / M)
      ↔ RiemannHypothesis := by
  classical
  constructor
  · rintro ⟨ε,hε,hf⟩
    by_contra h
    obtain ⟨M,hM,hlt⟩ :=
      (hf.and_eventually ((twoPosition_zero k h).eventually_lt_const hε)).exists
    exact hlt.not_ge hM
  · intro h
    refine ⟨1/2,by norm_num,Eventually.frequently ?_⟩
    filter_upwards [eventually_ge_atTop (2:ℕ)] with M hM
    have he : twoPositionTests (k M) M = Finset.Icc 2 M := by
      ext m
      refine Finset.mem_filter.trans ⟨And.left, fun hm => ⟨hm,?_⟩⟩
      have h4 : 4 ≤ m^2 := Nat.pow_le_pow_left (Finset.mem_Icc.mp hm).1 2
      obtain ⟨hv,hs⟩ := testValuation_spec h4 (k M)
      exact windows_of_RH h h4 hv hs _
    rw [he,Nat.card_Icc,le_div_iff₀ (by exact_mod_cast (by omega : 0 < M) : 0 < (M:ℝ))]
    have hc : M ≤ 2*(M+1-2) := by omega
    have hc' : (M:ℝ) ≤ 2*((M+1-2:ℕ):ℝ) := by exact_mod_cast hc
    linarith only [hc']

#print axioms rate_crossing
#print axioms twoPosition_count
#print axioms twoPosition_zero
#print axioms two_positions_iff_RH

end RiemannResearch.Analysis.PrimeRuns
