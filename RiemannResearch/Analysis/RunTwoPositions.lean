import RiemannResearch.Analysis.RunSquareWindows
import RiemannResearch.Analysis.RunVerifiedHeight
import RiemannResearch.Analysis.RunIncrementBudget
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
# Two consecutive positions suffice on square slopes and quadratic bands

At each slope choose a fastest mode with least real part among ties.
If it leads again later, it was unique at the earlier slope. Two small
samples repeated arbitrarily late then force cancellation between the
two conjugate frequencies. Three such cancellations for one zero are
impossible for a fixed progression index, or even for independent indices
in a sufficiently late quadratic band. Thus a zero can be charged at
most three times, including one final tie.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

def FirstLeader (j : ℕ) (z : ℂ) : Prop :=
  z ∈ modes j ∧ (∀ w ∈ modes j, rate j w ≤ rate j z) ∧
    ∀ w ∈ modes j, rate j w = rate j z → z.re ≤ w.re

theorem eventually_first {b : ℝ} (hb : 0 ≤ b) (hd : b < maximalDisplacement) :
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

theorem first_unique {a b : ℕ} (ha : 0 < a) (hab : a < b) {z : ℂ}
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

/-- Two positions below a unique leading rate force its two conjugate
frequencies to coincide with opposite phase. -/
theorem expRiseWindows.self_alias_of_unique {k a : ℕ} (ha : 4 ≤ a) {z : ℂ}
    (hz : z ∈ modes a) (hm : ∀ w ∈ modes a, rate a w ≤ rate a z)
    (hu : ∀ {w}, w ∈ modes a → rate a w = rate a z → w = z)
    {u : ℝ} (hu₀ : 0 ≤ u) (hp : u < rate a z)
    (ht : expRiseWindows (testValuation a k) 2 u) :
    ∃ m : ℤ, Odd m ∧ stride (testValuation a k) *
      (-z.im / Real.pi + (-z.im * z.re / (2 * Real.pi)) / (a:ℝ)) = (m:ℝ) := by
  classical
  have hcard : ((signedModes a).filter (fun i => rate a z ≤ rate a i.1)).card ≤ 2 := by
    have hs : (signedModes a).filter (fun i => rate a z ≤ rate a i.1) ⊆
        ({z} : Finset ℂ) ×ˢ (Finset.univ : Finset Bool) := by
      intro i hi
      obtain ⟨hmem,hr⟩ := Finset.mem_filter.mp hi
      obtain ⟨hw,he⟩ := Finset.mem_product.mp hmem
      exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr
        (hu hw (le_antisymm (hm _ hw) hr)),he⟩
    simpa using Finset.card_le_card hs
  obtain ⟨hv,hv'⟩ := testValuation_spec ha k
  have h := expRiseWindows.term_test_at hv hv' hu₀ hp hcard ht
  have hi : (z,true) ∈ signedModes a := Finset.mem_product.mpr ⟨hz, Finset.mem_univ _⟩
  obtain ⟨⟨w,e⟩,hw,hr,m,hmo,hme⟩ := odd_partner hv hv' (hu₀.trans_lt hp) h hi le_rfl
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

private theorem hides_of_repeat {k a b : ℕ} (ha : 4 ≤ a) (hab : a < b) {z : ℂ}
    (hz : FirstLeader a z) (hz' : FirstLeader b z) {u : ℝ} (hu₀ : 0 ≤ u) (hp : u < rate a z)
    (ht : expRiseWindows (testValuation a k) 2 u) : Hides k a z := by
  classical
  have hu := fun {w} (hw : w ∈ modes a) (he : rate a w = rate a z) =>
    first_unique (by omega) hab hz hz' hw he
  exact expRiseWindows.self_alias_of_unique ha hz.1 hz.2.1 hu hu₀ hp ht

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

/-- Charge at most three slopes per zero when a repeated leader
forces an obstruction that cannot occur at three distinct slopes. -/
theorem leader_charge_bound {T b : ℝ}
    (F : Finset ℕ) (φ : ℕ → ℕ) (H : ℕ → ℂ → Prop)
    (spec : ∀ m ∈ F, ∃ z, FirstLeader (φ m) z ∧
      z ∈ cutoff T ∧ 1/2 + b ≤ z.re ∧
      ∀ n ∈ F, m < n → FirstLeader (φ n) z → H m z)
    (avoid : ∀ a ∈ F, ∀ c ∈ F, ∀ d ∈ F, a < c → c < d → ∀ z,
      H a z → H c z → H d z → False) :
    (F.card:ℝ) ≤ 3 * rightInclusiveCount T (1 / 2 + b) := by
  classical
  let Z := (cutoff T).filter (fun w : ℂ => 1 / 2 + b ≤ w.re)
  choose! z hz hp using spec
  have hmem (m : ℕ) (hm : m ∈ F) : z m ∈ Z :=
    Finset.mem_filter.mpr ⟨(hp m hm).1, (hp m hm).2.1⟩
  have hF : F.card ≤ 3 * Z.card := by
    calc
      _ = ∑ w ∈ Z, (F.filter (fun m => z m = w)).card := by
        simpa using (Finset.sum_fiberwise_of_maps_to (s := F) (t := Z) (g := z)
          hmem (fun _ => (1:ℕ))).symm
      _ ≤ ∑ _w ∈ Z, 3 := by
        apply Finset.sum_le_sum
        intro w _
        by_contra! hf
        obtain ⟨i,hi,j,hj,l,hl,d,hd,hij,hjl,hld⟩ := four_of_card hf
        obtain ⟨hd',he⟩ := Finset.mem_filter.mp hd
        have hu (n : ℕ) (hn : n ∈ F.filter (fun m => z m = w)) (hlt : n < d) :
            H n w := by
          obtain ⟨hn',he'⟩ := Finset.mem_filter.mp hn
          have h := (hp n hn').2.2 d hd' hlt
          have h' := hz d hd'
          rw [he'] at h
          rw [he] at h'
          exact h h'
        exact avoid i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
          l (Finset.mem_filter.mp hl).1 hij hjl w
          (hu i hi (by omega)) (hu j hj (by omega)) (hu l hl hld)
      _ = _ := by simp [mul_comm]
  have hm : (Z.card : ℝ) ≤ rightInclusiveCount T (1 / 2 + b) := by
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
  have hr : (F.card:ℝ) ≤ 3 * (Z.card:ℝ) := by exact_mod_cast hF
  exact hr.trans (by gcongr)

private theorem charged_count_at_height {T b : ℝ}
    (F : Finset ℕ) (φ k : ℕ → ℕ) (hφ : StrictMono φ)
    (spec : ∀ m ∈ F, 4 ≤ φ m ∧ ∃ z, FirstLeader (φ m) z ∧
      z ∈ cutoff T ∧ 1/2 + b ≤ z.re ∧ ∃ u : ℝ, 0 ≤ u ∧ u < rate (φ m) z ∧
        expRiseWindows (testValuation (φ m) (k m)) 2 u)
    (avoid : ∀ a ∈ F, ∀ c ∈ F, ∀ d ∈ F, a < c → c < d → ∀ z,
      Hides (k a) (φ a) z → Hides (k c) (φ c) z → Hides (k d) (φ d) z → False) :
    (F.card:ℝ) ≤ 3 * rightInclusiveCount T (1 / 2 + b) := by
  refine leader_charge_bound F φ (fun m => Hides (k m) (φ m)) ?_ avoid
  intro m hm
  obtain ⟨ha,z,hz,ht,hb,u,hu,hp,hw⟩ := spec m hm
  refine ⟨z,hz,ht,hb,?_⟩
  intro n _ hmn hz'
  exact hides_of_repeat ha (hφ hmn) hz hz' hu hp hw

private theorem charged_count {M : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (F : Finset ℕ) (φ k : ℕ → ℕ) (hφ : StrictMono φ)
    (spec : ∀ m ∈ F, 4 ≤ φ m ∧ φ m ≤ M^2 ∧
      ∃ z, FirstLeader (φ m) z ∧ b < rate (φ m) z ∧
        ∃ u : ℝ, 0 ≤ u ∧ u < rate (φ m) z ∧ expRiseWindows (testValuation (φ m) (k m)) 2 u)
    (avoid : ∀ a ∈ F, ∀ c ∈ F, ∀ d ∈ F, a < c → c < d → ∀ z,
      Hides (k a) (φ a) z → Hides (k c) (φ c) z → Hides (k d) (φ d) z → False) :
    (F.card:ℝ) ≤ 3 * rightInclusiveCount (2 * (M:ℝ)) (1 / 2 + b) := by
  refine charged_count_at_height F φ k hφ ?_ avoid
  intro m hm
  obtain ⟨h4,hu,z,hz,hp,hw⟩ := spec m hm
  have h₂ := mode_height_of_pos_rate h4 hu hz.1 (hb.trans_lt hp)
  rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg M)] at h₂
  exact ⟨h4,z,hz,h₂,by linarith only [hp,rate_lt h4 hz.1],hw⟩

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
  have spec (m : ℕ) (hm : m ∈ F) : m ≤ M ∧ 16 ≤ m^2 ∧ A ≤ m^2 ∧
      riseWindows (testValuation (m^2) k) 2 := by
    obtain ⟨hi,hn⟩ := Finset.mem_filter.mp hm
    obtain ⟨hi',hw⟩ := Finset.mem_filter.mp hi
    have hl : m ≤ m^2 := by nlinarith
    unfold N at hn
    exact ⟨(Finset.mem_Icc.mp hi').2, by omega, by omega, hw⟩
  have hF : (F.card:ℝ) ≤ 3 * rightInclusiveCount (2 * (M:ℝ)) (1/2+b) := by
    refine charged_count hb F (fun i => i^2) (fun _ => k) ?_ ?_ ?_
    · intro i j hij
      change i ^ 2 < j ^ 2
      nlinarith
    · intro m hm
      obtain ⟨hl,h4,hA',hw⟩ := spec m hm
      obtain ⟨z,hz,hr⟩ := hA _ hA'
      exact ⟨by change 4 ≤ m ^ 2; omega, Nat.pow_le_pow_left hl 2,
        z,hz,hr,0,le_rfl,hb.trans_lt hr,hw.to_exp⟩
    · intro i hi j hj l hl hij hjl w h₁ h₂ h₃
      exact no_three_self (-w.im / Real.pi) (-w.im * w.re / (2 * Real.pi)) k
        (spec i hi).2.1 (by nlinarith : i^2 < j^2) (by nlinarith : j^2 < l^2) h₁ h₂ h₃
  have hsub : S ⊆ Finset.range N ∪ F := by
    intro m hm'
    rcases lt_or_ge m N with hl | hu
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hl)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm',hu⟩)
  have hS : S.card ≤ N + F.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_range _).le le_rfl))
  have hr : (S.card:ℝ) ≤ (N:ℝ) + F.card := by exact_mod_cast hS
  exact hr.trans (add_le_add_right hF _)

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

open scoped Classical in
/-- Each slope chooses its own progression, fixed across its arbitrarily late starts. -/
def bandPairs (M : ℕ) : Finset ℕ :=
  (Finset.Icc M (M^2)).filter fun j => ∃ k : ℕ, riseWindows (testValuation j k) 2

open scoped Classical in
/-- The constant in the exponential bound can be chosen anew at each slope. -/
def expBandPairs (u : ℝ) (M : ℕ) : Finset ℕ :=
  (Finset.Icc M (M ^ 2)).filter fun j =>
    ∃ k : ℕ, expRiseWindows (testValuation j k) 2 u

/-- Every slope passes if all its rates are strictly below the allowance. -/
theorem expBandPairs_full {u : ℝ} (hu : 0 ≤ u) {M : ℕ} (hM : 4 ≤ M)
    (h : ∀ j ∈ Finset.Icc M (M ^ 2), ∀ z ∈ modes j, rate j z < u) :
    expBandPairs u M = Finset.Icc M (M ^ 2) := by
  classical
  ext j
  refine Finset.mem_filter.trans ⟨And.left, fun hj => ⟨hj, 0, ?_⟩⟩
  obtain ⟨hv,hs⟩ := testValuation_spec (hM.trans (Finset.mem_Icc.mp hj).1) 0
  exact expRiseWindows_of_small hv hu (rise_small_of_rates hv hs hu (h j hj)) 2

theorem expBandPairs_of_strip {u : ℝ} (hu : 0 ≤ u) {M : ℕ} (hM : 4 ≤ M)
    (h : maximalDisplacement ≤ u) :
    expBandPairs u M = Finset.Icc M (M ^ 2) := by
  apply expBandPairs_full hu hM
  intro j hj z hz
  exact (rate_lt (hM.trans (Finset.mem_Icc.mp hj).1) hz).trans_le
    ((le_abs_self _).trans ((displacement_le_maximal hz).trans h))

/-- Unconditional moving exponent using only the formal finite zero check.
The saving 101/M² is in the exponent of the even center. -/
theorem expBandPairs_verified {M : ℕ} (hM : 15 ≤ M) :
    expBandPairs (1/2 - 101 / (M : ℝ)^2) M = Finset.Icc M (M ^ 2) := by
  have hM' : (15 : ℝ) ≤ M := by exact_mod_cast hM
  have hpos : (0 : ℝ) < (M : ℝ)^2 := by nlinarith
  have hu : 0 ≤ 1/2 - 101 / (M : ℝ)^2 := by
    rw [sub_nonneg, div_le_iff₀ hpos]
    nlinarith
  apply expBandPairs_full hu (by omega)
  intro j hj z hz
  obtain ⟨hl,hh⟩ := Finset.mem_Icc.mp hj
  refine rate_lt_of_checked (by norm_num) checkedBelow_evenGrid (by omega) hu ?_ hz
  have hj' : (j : ℝ) ≤ (M : ℝ)^2 := by exact_mod_cast hh
  have he := mul_le_mul_of_nonneg_right hj' (show 0 ≤ 101 / (M : ℝ)^2 by positivity)
  have hm : (M : ℝ)^2 * (101 / (M : ℝ)^2) = 101 := by field_simp
  rw [hm] at he
  linarith only [he]

/-- A different allowance can be used at each slope provided it is below
every eligible first leader there. -/
private theorem varying_pair_count {b : ℝ} (hb : 0 ≤ b) (hd : b < maximalDisplacement)
    (F : ℕ → Finset ℕ)
    (spec : ∀ M, ∀ j ∈ F M, j ∈ Finset.Icc M (M^2) ∧ ∃ k : ℕ, ∃ u : ℝ, 0 ≤ u ∧
      expRiseWindows (testValuation j k) 2 u ∧
      ∀ z, FirstLeader j z → b < rate j z → u < rate j z) :
    ∀ᶠ M : ℕ in atTop, ((F M).card:ℝ) ≤
      3 * rightInclusiveCount (2 * (M:ℝ)) (1 / 2 + b) := by
  classical
  obtain ⟨A,hA⟩ := eventually_atTop.mp (eventually_first hb hd)
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop (16:ℕ)] with M hA' hM
  have bounds (j) (hj : j ∈ F M) : M ≤ j ∧ j ≤ M^2 :=
    Finset.mem_Icc.mp (spec M j hj).1
  choose! k u hpos hw hh using fun (j : ℕ) (hj : j ∈ F M) => (spec M j hj).2
  refine charged_count hb (F M) id k strictMono_id ?_ ?_
  · intro j hj
    obtain ⟨hl,hu⟩ := bounds j hj
    obtain ⟨z,hz,hr⟩ := hA j (hA'.trans hl)
    exact ⟨by change 4 ≤ j; omega, hu, z,hz,hr,u j,hpos j hj,
      hh j hj z hz hr,hw j hj⟩
  · intro i hi j hj l hl hij hjl w h₁ h₂ h₃
    exact no_three_band (-w.im / Real.pi) (-w.im * w.re / (2 * Real.pi))
      (p := k i) (q := k j) (r := k l)
      hM (bounds i hi).1 hij hjl (bounds l hl).2 h₁ h₂ h₃

/-- No boundedness, monotonicity or common choice of progression is needed. -/
theorem expBandPairs_count {u b : ℝ} (h₀ : 0 ≤ u) (hub : u ≤ b) (hd : b < maximalDisplacement) :
    ∀ᶠ M : ℕ in atTop, ((expBandPairs u M).card:ℝ) ≤
      3 * rightInclusiveCount (2 * (M:ℝ)) (1 / 2 + b) := by
  classical
  apply varying_pair_count (h₀.trans hub) hd
  intro M j hj
  obtain ⟨hi,k,hw⟩ := Finset.mem_filter.mp hj
  exact ⟨hi,k,u,h₀,hw,fun _ _ hr => hub.trans_lt hr⟩

/-- A single exceptional set for all nonnegative exponents and all
progressions. A pass below any modal rate is exceptional. -/
def pairMiss (j : ℕ) : Prop :=
  ∃ k : ℕ, ∃ u : ℝ, 0 ≤ u ∧ expRiseWindows (testValuation j k) 2 u ∧
    ∃ z ∈ modes j, u < rate j z

open scoped Classical in
def pairMissBand (M : ℕ) : Finset ℕ :=
  (Finset.Icc M (M^2)).filter pairMiss

/-- One simultaneous count for arbitrary choices of exponent and progression.
The height and counting line need only enclose the selected leaders. -/
theorem pairMissBand_count_at_height {M : ℕ} (hM : 16 ≤ M) {T b : ℝ}
    (h : ∀ j ∈ pairMissBand M, ∃ z, FirstLeader j z ∧ z ∈ cutoff T ∧ 1/2 + b ≤ z.re) :
    ((pairMissBand M).card:ℝ) ≤ 3 * rightInclusiveCount T (1/2+b) := by
  classical
  have bounds (j) (hj : j ∈ pairMissBand M) : M ≤ j ∧ j ≤ M^2 :=
    Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
  have hwit (j : ℕ) (hj : j ∈ pairMissBand M) : ∃ k : ℕ, ∃ u : ℝ, 0 ≤ u ∧
      expRiseWindows (testValuation j k) 2 u ∧ ∃ w ∈ modes j, u < rate j w :=
    (Finset.mem_filter.mp hj).2
  choose! k hk using hwit
  refine charged_count_at_height (pairMissBand M) id k strictMono_id ?_ ?_
  · intro j hj
    obtain ⟨z,hz,ht,hb⟩ := h j hj
    obtain ⟨u,hu,hw,w,hm,hp⟩ := hk j hj
    exact ⟨le_trans (by decide : 4 ≤ 16) (hM.trans (bounds j hj).1),z,hz,ht,hb,
      u,hu,hp.trans_le (hz.2.1 w hm),hw⟩
  · intro i hi j hj l hl hij hjl w h₁ h₂ h₃
    exact no_three_band (-w.im / Real.pi) (-w.im * w.re / (2 * Real.pi))
      (p := k i) (q := k j) (r := k l)
      hM (bounds i hi).1 hij hjl (bounds l hl).2 h₁ h₂ h₃

theorem pairMissBand_count {b : ℝ} (hb : 0 ≤ b) (hd : b < maximalDisplacement) :
    ∀ᶠ M : ℕ in atTop, ((pairMissBand M).card:ℝ) ≤
      3 * rightInclusiveCount (2 * (M:ℝ)) (1 / 2 + b) := by
  classical
  apply varying_pair_count hb hd
  intro M j hj
  obtain ⟨hi,k,u,h₀,hw,w,hw',hr⟩ := Finset.mem_filter.mp hj
  exact ⟨hi,k,u,h₀,hw,fun _ hz _ => hr.trans_le (hz.2.1 w hw')⟩

theorem charged_power_zero {b s : ℝ} (hb : 0 ≤ b)
    (F : ℕ → Finset ℕ) (hc : ∀ᶠ M : ℕ in atTop, ((F M).card:ℝ) ≤
      3 * rightInclusiveCount (2 * (M:ℝ)) (1 / 2 + b))
    (hu : b < 1/2) (hq : 3 * (1 - (1/2 + b)) / (2 - (1/2 + b)) < s) :
    Tendsto (fun M : ℕ => ((F M).card:ℝ) / (2*(M:ℝ))^s) atTop (𝓝 0) := by
  let σ := 1 / 2 + b
  let q := 3 * (1 - σ) / (2 - σ)
  obtain ⟨C,hC,hI⟩ := exists_ingham_density_sharp_all_heights
  have hT : Tendsto (fun M : ℕ => 2 * (M:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  have ht := ((isLittleO_log_rpow_rpow_atTop (3+q)
    (show 0 < s-q from sub_pos.mpr hq)).tendsto_div_nhds_zero.comp hT).const_mul (3*C)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall (fun _ => by positivity)) ?_
  filter_upwards [hc, eventually_ge_atTop (1:ℕ)] with M hc hM
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hT' : 2 ≤ 2*(M:ℝ) := by linarith
  have hpos : 0 < 2*(M:ℝ) := by linarith
  have hσ : σ ∈ Set.Icc (1/2:ℝ) 1 := by unfold σ; constructor <;> linarith
  have hbound : rightInclusiveCount (2*(M:ℝ)) σ ≤
      C * ((2*(M:ℝ))^q * (Real.log (2*M))^(3+q)) :=
    (hI _ hT' σ hσ).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le)
  have hh := hc.trans (mul_le_mul_of_nonneg_left hbound (by norm_num : (0:ℝ) ≤ 3))
  apply (div_le_div_of_nonneg_right hh (Real.rpow_nonneg hpos.le s)).trans_eq
  change 3 * (C * ((2*(M:ℝ))^q * (Real.log (2*M))^(3+q))) / (2*(M:ℝ))^s =
    3*C * ((Real.log (2*M))^(3+q) / (2*(M:ℝ))^(s-q))
  rw [Real.rpow_sub hpos s q, div_div_eq_mul_div]
  ring

/-- Sharp Ingham profile for independent choices of progression. -/
theorem expBandPairs_power_zero {u b s : ℝ} (h₀ : 0 ≤ u) (hub : u ≤ b) (hd : b < maximalDisplacement)
    (hu : b < 1/2) (hq : 3 * (1 - (1/2 + b)) / (2 - (1/2 + b)) < s) :
    Tendsto (fun M : ℕ => ((expBandPairs u M).card:ℝ) / (2*(M:ℝ))^s) atTop (𝓝 0) :=
  charged_power_zero (h₀.trans hub) _ (expBandPairs_count h₀ hub hd) hu hq

theorem pairMissBand_power_zero {b s : ℝ} (hb : 0 ≤ b) (hd : b < maximalDisplacement)
    (hu : b < 1/2) (hq : 3 * (1 - (1/2 + b)) / (2 - (1/2 + b)) < s) :
    Tendsto (fun M : ℕ => ((pairMissBand M).card:ℝ) / (2*(M:ℝ))^s) atTop (𝓝 0) :=
  charged_power_zero hb _ (pairMissBand_count hb hd) hu hq

/-- At the boundary Ingham exponent a positive lower constant on any
unbounded subsequence detects the closed strip. If the strip fails,
move the counting line strictly towards the displaced zero. -/
theorem expBandPairs_iff_strip {u : ℝ} (h₀ : 0 ≤ u) (hu : u < 1/2) :
    (∃ c : ℝ, 0 < c ∧ ∃ᶠ M : ℕ in atTop,
      c * (2*(M:ℝ))^(3*(1/2-u)/(3/2-u)) ≤ ((expBandPairs u M).card:ℝ)) ↔
      maximalDisplacement ≤ u := by
  have hden : 0 < 3/2-u := by linarith
  constructor
  · rintro ⟨c,hc,hp⟩
    by_contra! h
    obtain ⟨b,hb,hb'⟩ := exists_between (lt_min h hu)
    obtain ⟨hd,hb₁⟩ := lt_min_iff.mp hb'
    have hq : 3 * (1 - (1/2 + b)) / (2 - (1/2 + b)) < 3*(1/2-u)/(3/2-u) := by
      rw [div_lt_div_iff₀ (by linarith : 0 < 2 - (1/2 + b)) hden]
      linarith only [hb]
    have hz := expBandPairs_power_zero h₀ hb.le hd hb₁ hq
    obtain ⟨M,hle,hlt,hM⟩ := (hp.and_eventually
      ((hz.eventually_lt_const hc).and (eventually_gt_atTop (0:ℕ)))).exists
    exact ((div_lt_iff₀ (by positivity :
      0 < (2*(M:ℝ))^(3*(1/2-u)/(3/2-u)))).mp hlt).not_ge hle
  · intro h
    refine ⟨1,one_pos,Eventually.frequently ?_⟩
    filter_upwards [eventually_ge_atTop (4:ℕ)] with M hM
    have hs : 3*(1/2-u)/(3/2-u) ≤ 1 := by
      rw [div_le_iff₀ hden]
      linarith
    rw [one_mul, expBandPairs_of_strip h₀ hM h, Nat.card_Icc]
    have h₁ : (4:ℝ) ≤ M := by exact_mod_cast hM
    have h₂ : 2*M ≤ M^2 + 1 - M := by
      have : 2*M + M ≤ M^2 + 1 := by nlinarith
      omega
    calc
      _ ≤ (2*(M:ℝ))^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hs
      _ = 2*(M:ℝ) := Real.rpow_one _
      _ ≤ _ := by exact_mod_cast h₂

/-- Positive exponents suffice. No bounded raw increments are required. -/
theorem expBandPairs_iff_RH :
    (∀ u : ℝ, 0 < u → u < 1/2 → ∃ c : ℝ, 0 < c ∧ ∃ᶠ M : ℕ in atTop,
      c * (2*(M:ℝ))^(3*(1/2-u)/(3/2-u)) ≤ ((expBandPairs u M).card:ℝ)) ↔
      RiemannHypothesis := by
  constructor
  · intro h
    by_contra hn
    have hd := lt_of_le_of_ne maximalDisplacement_nonneg
      (Ne.symm (mt maximalDisplacement_eq_zero_iff_RH.mp hn))
    obtain ⟨u,h₀,hu⟩ := exists_between (lt_min hd (by norm_num : (0:ℝ) < 1/2))
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hu
    exact h₁.not_ge ((expBandPairs_iff_strip h₀.le h₂).mp (h u h₀ h₂))
  · intro h u h₀ hu
    exact (expBandPairs_iff_strip h₀.le hu).mpr
      ((maximalDisplacement_eq_zero_iff_RH.mpr h).le.trans h₀.le)

#print axioms pairMissBand_count_at_height
#print axioms expBandPairs_verified
#print axioms expBandPairs_count
#print axioms expBandPairs_power_zero
#print axioms expBandPairs_iff_strip
#print axioms expBandPairs_iff_RH

private theorem bandPairs_le_exp (M : ℕ) :
    ((bandPairs M).card : ℝ) ≤ ((expBandPairs 0 M).card : ℝ) := by
  classical
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro j hj
  obtain ⟨h,k,hk⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨h,k,hk.to_exp⟩

/-- No boundedness, monotonicity or common choice of progression is needed. -/
theorem bandPairs_count {b : ℝ} (hb : 0 ≤ b) (hd : b < maximalDisplacement) :
    ∀ᶠ M : ℕ in atTop, ((bandPairs M).card:ℝ) ≤
      3 * rightInclusiveCount (2 * (M:ℝ)) (1 / 2 + b) := by
  filter_upwards [expBandPairs_count le_rfl hb hd] with M hM
  exact (bandPairs_le_exp M).trans hM

/-- Sharp Ingham profile for independent choices of progression. -/
theorem bandPairs_power_zero {b s : ℝ} (hb : 0 ≤ b) (hd : b < maximalDisplacement)
    (hu : b < 1/2) (hq : 3 * (1 - (1/2 + b)) / (2 - (1/2 + b)) < s) :
    Tendsto (fun M : ℕ => ((bandPairs M).card:ℝ) / (2*(M:ℝ))^s) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (expBandPairs_power_zero le_rfl hb hd hu hq)
    (Eventually.of_forall (fun _ => by positivity)) ?_
  exact Eventually.of_forall fun M =>
    div_le_div_of_nonneg_right (bandPairs_le_exp M) (by positivity)

/-- One lower growth exponent already bounds the entire horizontal displacement.
The constant and the subsequence are arbitrary. -/
theorem displacement_of_bandPairs {s c : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (hc : 0 < c) (hp : ∃ᶠ M : ℕ in atTop,
      c * (2*(M:ℝ))^s ≤ ((bandPairs M).card:ℝ)) :
    maximalDisplacement ≤ 3*(1-s)/(2*(3-s)) := by
  have hden : 0 < 2*(3-s) := by linarith
  have hzero : 0 ≤ 3*(1-s)/(2*(3-s)) :=
    div_nonneg (by linarith) hden.le
  have hhalf : 3*(1-s)/(2*(3-s)) < 1/2 := by
    rw [div_lt_iff₀ hden]
    linarith
  by_contra! h
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min h hhalf)
  obtain ⟨hd,hu⟩ := lt_min_iff.mp hb'
  have hq : 3 * (1 - (1/2 + b)) / (2 - (1/2 + b)) < s := by
    rw [div_lt_iff₀ (by linarith : 0 < 2 - (1/2 + b))]
    linarith only [(div_lt_iff₀ hden).mp hb]
  have hz := bandPairs_power_zero (hzero.trans hb.le) hd hu hq
  obtain ⟨M,hle,hlt,hM⟩ := (hp.and_eventually
    ((hz.eventually_lt_const hc).and (eventually_gt_atTop (0:ℕ)))).exists
  exact ((div_lt_iff₀ (by positivity : 0 < (2*(M:ℝ))^s)).mp hlt).not_ge hle

/-- A sublinear power target at each exponent below one, even on different
subsequences of cutoffs. There is no positive-density requirement. -/
theorem bandPairs_iff_RH :
    (∀ s : ℝ, 0 < s → s < 1 → ∃ᶠ M : ℕ in atTop,
      (2*(M:ℝ))^s ≤ ((bandPairs M).card:ℝ)) ↔ RiemannHypothesis := by
  classical
  constructor
  · intro hp
    by_contra h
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
    obtain ⟨s,hs,hs'⟩ := exists_between (max_lt (by norm_num : (0:ℝ) < 1) hq)
    obtain ⟨hpos,hqs⟩ := max_lt_iff.mp hs
    have hz := bandPairs_power_zero hb.le h₁ h₂ hqs
    obtain ⟨M,hle,hlt,hM⟩ := ((hp s hpos hs').and_eventually
      ((hz.eventually_lt_const zero_lt_one).and (eventually_gt_atTop (0:ℕ)))).exists
    have hlt' := (div_lt_iff₀ (by positivity : 0 < (2*(M:ℝ))^s)).mp hlt
    rw [one_mul] at hlt'
    exact hlt'.not_ge hle
  · intro h s _ hs
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop (4:ℕ)] with M hM
    have he : bandPairs M = Finset.Icc M (M^2) := by
      ext j
      refine Finset.mem_filter.trans ⟨And.left, fun hj => ⟨hj,0,?_⟩⟩
      have h4 := hM.trans (Finset.mem_Icc.mp hj).1
      obtain ⟨hv,hj'⟩ := testValuation_spec h4 0
      exact windows_of_RH h h4 hv hj' _
    rw [he,Nat.card_Icc]
    have h₁ : (4:ℝ) ≤ M := by exact_mod_cast hM
    have h₂ : 2*M ≤ M^2 + 1 - M := by
      have : 2*M + M ≤ M^2 + 1 := by nlinarith
      omega
    calc
      _ ≤ (2*(M:ℝ))^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hs.le
      _ = 2*(M:ℝ) := Real.rpow_one _
      _ ≤ _ := by exact_mod_cast h₂

#print axioms bandPairs_count
#print axioms bandPairs_power_zero
#print axioms displacement_of_bandPairs
#print axioms bandPairs_iff_RH

#print axioms rate_crossing
#print axioms twoPosition_count
#print axioms twoPosition_zero
#print axioms two_positions_iff_RH

end RiemannResearch.Analysis.PrimeRuns
