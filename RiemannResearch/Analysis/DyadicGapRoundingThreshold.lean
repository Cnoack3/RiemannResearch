import RiemannResearch.Analysis.DyadicGapCoordinates
import RiemannResearch.Analysis.DyadicZeroWassersteinLaws
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import RiemannResearch.Analysis.ActualOrdinatePathRectangles
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Analysis.ActualOrdinatePathLaw
import RiemannResearch.Analysis.InfiniteDyadicPrimePath
import RiemannResearch.Analysis.ActualThreePrimeAdjacentGaps
import RiemannResearch.Analysis.OrdinateLagPhase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The sharp logarithmic threshold for one fixed prime

The lower witness uses a short interval of edges on which the rounded
orders vanish. A uniform Riemann–von Mangoldt estimate keeps its phases
in one quadrant. The result concerns nearest rounding on the actual
dyadic sample, including ties and all original roots.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualOrdinatePath
open ActualInfinitePrimeTorus AriasRodgersHeight MontgomeryPositiveGap
open InfiniteDyadicPrimePath (count count_atTop)

/-- A single Riemann–von Mangoldt remainder controls all starts in a
slightly enlarged dyadic window. No simplicity or short - gap input. -/
theorem eventually_many_in_fixed_window :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ x : ℝ, T / 2 ≤ x → x ≤ 3 * T →
      (Ncount 0 x : ℝ) + Real.log T < Ncount 0 (x + K) := by
  obtain ⟨C, hC, he⟩ := DyadicZeroWasserstein.eventually_uniform_countError
  let K := 4 * Real.pi * (4 * C + 2)
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K, hk, ?_⟩
  have h4 : Tendsto (fun T : ℝ => 4 * T) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop (b / 4)).mono fun T h => by linarith
  filter_upwards [h4.eventually he, eventually_ge_atTop K, eventually_ge_atTop (4 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * (Real.log (4 * Real.pi) + 1))]
    with T herr hK ht hl x hx hx'
  have ht0 : 0 < T := by linarith
  have hx0 : 0 < x := by linarith
  have htlog := Real.log_pos (show 1 < T by linarith)
  have hlog : Real.log (4 * T) ≤ 2 * Real.log T := by
    rw [Real.log_mul (by norm_num) ht0.ne']
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 4) ht]
  have h₁ := (abs_le.mp (herr x ⟨hx0.le, by linarith⟩)).2
  have h₂ := (abs_le.mp (herr (x + K) ⟨by positivity, by linarith⟩)).1
  unfold DyadicZeroWasserstein.countError DyadicZeroWasserstein.countMain at h₁ h₂
  have hbase : Real.log T / 2 ≤ Real.log (x / (2 * Real.pi)) - 1 := by
    have h := Real.log_le_log (by positivity : 0 < T / (4 * Real.pi))
      (show T / (4 * Real.pi) ≤ x / (2 * Real.pi) by field_simp; linarith)
    rw [Real.log_div ht0.ne' (by positivity)] at h
    linarith
  have hinc := Real.log_le_log (by positivity : 0 < x / (2 * Real.pi))
    (div_le_div_of_nonneg_right (show x ≤ x + K by linarith) (by positivity))
  have hmain := mul_le_mul_of_nonneg_left hinc
    (show 0 ≤ (x + K) / (2 * Real.pi) by positivity)
  have hstep := mul_le_mul_of_nonneg_left hbase (show 0 ≤ K / (2 * Real.pi) by positivity)
  have heq : K / (2 * Real.pi) * (Real.log T / 2) = (4 * C + 2) * Real.log T := by
    dsimp [K]
    field_simp
    norm_num
  rw [heq] at hstep
  rw [add_div] at h₂ hmain
  linarith only [h₁, h₂, hmain, hstep, mul_le_mul_of_nonneg_left hlog hC, htlog]

/-- Simultaneously localize both boundary strips and bound every
span of at most log T consecutive gaps straddling the root. -/
theorem dyadic_edge_localization :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop,
      (∀ r : ℤ, r.natAbs ≤ ⌊Real.log T⌋₊ →
        T - 2 * K ≤ edgeMass T r ∧ edgeMass T r ≤ T + 2 * K) ∧
      (∀ j ∈ Finset.range (count T), ∀ l t : ℤ, l ≤ 0 → 0 ≤ t →
        t - l ≤ (⌊Real.log T⌋₊ : ℤ) →
        ordinates (Ncount 0 T + j) t - ordinates (Ncount 0 T + j) l ≤ K) := by
  obtain ⟨K, hk, he⟩ := eventually_many_in_fixed_window
  refine ⟨K, hk, ?_⟩
  filter_upwards [he, eventually_ge_atTop (2 * K), eventually_gt_atTop (1 : ℝ)] with T h ht ht'
  have ht0 : 0 ≤ T := by linarith
  have ha : Ncount 0 T + count T = Ncount 0 (2 * T) := by
    unfold count
    have hh := Ncount_add (a := 0) (b := T) (c := 2 * T) ht0 (by linarith)
    omega
  let n := ⌊Real.log T⌋₊
  have hcnt (x : ℝ) (hx : T / 2 ≤ x) (hu : x ≤ 3 * T) :
      Ncount 0 x + n < Ncount 0 (x + K) := by
    have hn : (n : ℝ) ≤ Real.log T := Nat.floor_le (Real.log_nonneg ht'.le)
    exact_mod_cast (add_le_add (le_refl (Ncount 0 x : ℝ)) hn).trans_lt (h x hx hu)
  have hpos (x : ℝ) (hlo : T ≤ x) (hhi : x ≤ 2 * T) (r : ℤ) (hr : r.natAbs ≤ n) :
      x - K < ordinates (Ncount 0 x) r ∧ ordinates (Ncount 0 x) r ≤ x + K := by
    have h₁ := hcnt (x - K) (by linarith) (by linarith)
    rw [sub_add_cancel] at h₁
    have h₂ := hcnt x (by linarith) (by linarith)
    constructor
    · rw [← not_le, ordinates, signedOrdinate_le_iff_cutoff, signedCutoff, if_pos (by linarith)]
      omega
    · rw [ordinates, signedOrdinate_le_iff_cutoff, signedCutoff, if_pos (by linarith)]
      omega
  constructor
  · intro r hr
    have hp := hpos T le_rfl (by linarith) r hr
    have hq := hpos (2 * T) (by linarith) le_rfl r hr
    rw [edgeMass, ha]
    constructor <;> linarith
  intro j hj l t hl ht' hlt
  have hj' := Finset.mem_range.mp hj
  change t - l ≤ (n : ℤ) at hlt
  let y := ordinates (Ncount 0 T + j) l
  have hl' := (hpos T le_rfl (by linarith) l (by omega)).1
  have hlow : T / 2 ≤ y := by
    apply (show T / 2 ≤ T - K by linarith).trans
    apply hl'.le.trans
    exact signedOrdinate_monotone (by omega)
  have hhigh : y ≤ 3 * T := by
    apply le_trans _ (show 2 * T ≤ 3 * T by linarith)
    rw [show y = signedOrdinate ((↑(Ncount 0 T + j) : ℤ) + l) by rfl,
      signedOrdinate_le_iff_cutoff, signedCutoff, if_pos (by linarith)]
    omega
  have hleft : (↑(Ncount 0 T + j) : ℤ) + l < (Ncount 0 y : ℤ) := by
    have hh := (signedOrdinate_le_iff_cutoff (↑(Ncount 0 T + j) + l) y).mp le_rfl
    rwa [signedCutoff, if_pos (by linarith)] at hh
  have hc := hcnt y hlow hhigh
  rw [sub_le_iff_le_add', ordinates, signedOrdinate_le_iff_cutoff, signedCutoff,
    if_pos (show 0 ≤ y + K by linarith)]
  change (↑(Ncount 0 T + j) : ℤ) + t < (Ncount 0 (y+K) : ℤ)
  omega

/-- Selector for any contained interval. Zero padding costs nothing. -/
def subBlock (s l t : ℤ) {d : ℕ} (i : Fin d) : ℝ :=
  if l ≤ blockEdge s i ∧ blockEdge s i < t then 1 else 0

theorem subBlock_pairing {d : ℕ} (s l t : ℤ) (hs : s ≤ l) (hl : l ≤ t) (ht : t ≤ s + d)
    (x : Path) :
    ∑ i : Fin d, subBlock s l t i * (x (blockEdge s i + 1) - x (blockEdge s i)) =
      x t - x l := by
  rw [show x t - x l = (x t - x s) - (x l - x s) by ring,
    ← edge_prefix x s t (hs.trans hl) ht, ← edge_prefix x s l hs (hl.trans ht),
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold subBlock
  split_ifs <;> first | omega | ring

theorem sum_subBlock {d : ℕ} (s l t : ℤ) (hs : s ≤ l) (hl : l ≤ t) (ht : t ≤ s + d) :
    ∑ i : Fin d, subBlock s l t i = (t : ℝ) - l := by
  have h := subBlock_pairing s l t hs hl ht (fun r => (r : ℝ))
  simpa using h

theorem roundedOrder_zero_small {u w : ℝ} (hw : 0 < w) (hu : 0 ≤ u) (hu' : u < w / 2) :
    roundedOrder w u = 0 := by
  rw [roundedOrder, Int.floor_eq_zero_iff]
  have h : u / w < 1 / 2 := (div_lt_iff₀ hw).mpr (by linarith)
  exact ⟨by positivity, by linarith⟩

/-- The imaginary part cannot cancel if the entire phase is in the
first quadrant. This gives a lower bound for the norm of the mean. -/
theorem edgeFourier_lower (T : ℝ) {d : ℕ} (r : Fin d → ℤ) (u : Fin d → ℝ)
    (hu : ∀ i, 0 ≤ u i)
    (hsmall : ∀ j ∈ Finset.range (count T), (∑ i, u i * edgeGap T j (r i)) ≤ Real.pi / 2) :
    (2 / Real.pi * ∑ i, u i * edgeMass T (r i)) / (count T : ℝ) ≤
      ‖edgeFourier T r u - edgeFourier T r 0‖ := by
  rw [edgeFourier, edgeFourier, ← sub_div, ← Finset.sum_sub_distrib, norm_div,
    Complex.norm_natCast, ← edge_cost_identity, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply le_trans _ ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  rw [Complex.im_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hn : 0 ≤ ∑ i, u i * edgeGap T j (r i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hu i) (edgeGap_nonneg _ _ _)
  simp only [OrdinateLagPhase.phase, one_mul, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.sub_im, Complex.one_im, sub_zero]
  rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
  exact Real.mul_le_sin hn (hsmall j hj)

/-- Fixed positive lower constant on the actual dyadic ordinates.
A single contiguous subblock suffices for the witness, even when the
prescribed full length is arbitrarily large. -/
theorem edgePrimeTest_lower (p : Nat.Primes) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℝ in atTop, ∀ (d : ℕ) (s : ℤ), s ≤ 0 → 0 ≤ s + d →
      ∃ ξ : Fin d → ℝ,
        c * (min d ⌊Real.log T⌋₊ : ℕ) * T / (count T : ℝ) ≤
          ‖edgePrimeTest p T (blockEdge s) ξ - unfoldedEdgeTest T (blockEdge s) ξ‖ := by
  obtain ⟨K, hk, he⟩ := dyadic_edge_localization
  have hp : 0 < Real.log (p : ℕ) := Real.log_pos (by exact_mod_cast p.property.one_lt)
  let a := min (Real.log (p : ℕ) / 4) (Real.pi / 2 / K)
  have ha : 0 < a := by dsimp [a]; positivity
  have ha' : a < Real.log (p : ℕ) / 2 :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hak : a * K ≤ Real.pi / 2 := (le_div_iff₀ hk).mp (min_le_right _ _)
  refine ⟨a / Real.pi, by positivity, ?_⟩
  filter_upwards [he, eventually_ge_atTop (4 * K), eventually_gt_atTop (1 : ℝ),
    count_atTop.eventually_gt_atTop 0] with T h ht ht' hm d s hs hs'
  have hL : 0 < unfoldingScale T := div_pos (Real.log_pos ht') (by positivity)
  let n := min d ⌊Real.log T⌋₊
  let l := max s (-(n : ℤ))
  let t := l + (n : ℤ)
  have hn : n ≤ ⌊Real.log T⌋₊ := min_le_right _ _
  have hd : n ≤ d := min_le_left _ _
  have hsl : s ≤ l := le_max_left _ _
  have hl : l ≤ 0 := by dsimp [l]; omega
  have ht0 : 0 ≤ t := by dsimp [t, l]; omega
  have ht1 : t ≤ s + d := by dsimp [t, l]; omega
  have hlt : l ≤ t := by omega
  let r : Fin d → ℤ := blockEdge s
  let u : Fin d → ℝ := fun i => a * subBlock s l t i
  have hu (i : Fin d) : 0 ≤ u i ∧ u i < Real.log (p : ℕ) / 2 := by
    unfold u subBlock
    split_ifs
    · simpa using And.intro ha.le ha'
    · simp [show 0 < Real.log (p : ℕ) / 2 by positivity]
  refine ⟨fun i => u i / unfoldingScale T, ?_⟩
  have hzero : (fun i => (roundedOrder (Real.log (p : ℕ)) (u i) : ℝ) *
      Real.log (p : ℕ)) = (0 : Fin d → ℝ) := by
    funext i
    simp [roundedOrder_zero_small hp (hu i).1 (hu i).2]
  rw [edgePrimeTest, edgePrimeAverage_eq p hm, unfoldedEdgeTest, norm_sub_rev]
  have hcancel (i : Fin d) : unfoldingScale T * (u i / unfoldingScale T) = u i := by
    field_simp
  simp only [hcancel, hzero]
  have hsmall (j : ℕ) (hj : j ∈ Finset.range (count T)) :
      (∑ i, u i * edgeGap T j (r i)) ≤ Real.pi / 2 := by
    simp only [u, r, edgeGap, mul_assoc, ← Finset.mul_sum]
    rw [subBlock_pairing s l t hsl hlt ht1]
    exact (mul_le_mul_of_nonneg_left (h.2 j hj l t hl ht0 (by omega)) ha.le).trans hak
  apply le_trans _ (edgeFourier_lower T r u (fun i => (hu i).1) hsmall)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsum : a * n * (T / 2) ≤ ∑ i, u i * edgeMass T (r i) := by
    have hs0 : (∑ i, u i) = a * n := by
      unfold u
      rw [← Finset.mul_sum, sum_subBlock s l t hsl hlt ht1]
      simp [t]
    rw [← hs0, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : l ≤ r i ∧ r i < t
    · have hb := (h.1 (r i) (by omega)).1
      exact mul_le_mul_of_nonneg_left (by linarith) (hu i).1
    · change ¬ (l ≤ blockEdge s i ∧ blockEdge s i < t) at hi
      simp [u, subBlock, hi]
  apply le_trans _ (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 / Real.pi))
  change a / Real.pi * (n : ℝ) * T ≤ _
  exact le_of_eq (by ring)

/-- An asymptotic factor four saving over using the entire height 4T.
The leading endpoint T and a single additive constant work for every
edge in the logarithmic window, even when repeated. -/
theorem edgePrimeTest_local_upper (p : Nat.Primes) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ T : ℝ in atTop, ∀ (d : ℕ) (r : Fin d → ℤ),
      (∀ i, (r i).natAbs ≤ ⌊Real.log T⌋₊) → ∀ ξ : Fin d → ℝ,
      ‖edgePrimeTest p T r ξ - unfoldedEdgeTest T r ξ‖ ≤
        Real.log (p : ℕ) / 2 * d * (T + B) / (count T : ℝ) := by
  obtain ⟨K, hk, he⟩ := dyadic_edge_localization
  have hp : 0 < Real.log (p : ℕ) := Real.log_pos (by exact_mod_cast p.property.one_lt)
  refine ⟨2 * K, by positivity, ?_⟩
  filter_upwards [he, count_atTop.eventually_gt_atTop 0] with T h hm d r hr ξ
  apply (edgePrimeTest_cost p hm r ξ).trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa [mul_add] using (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => (h.1 (r i) (hr i)).2))

theorem dyadic_gap_cost :
    Tendsto (fun T : ℝ => T * Real.log T / (count T : ℝ)) atTop (𝓝 (2 * Real.pi)) := by
  simpa only [DyadicZeroWasserstein.mass, count, inv_div, div_one] using
    DyadicZeroWasserstein.dyadic_mass_limit.inv₀ (by positivity)

/-- The constant multiplying d/log T converges to π log p. -/
theorem edgePrimeTest_asymptotic (p : Nat.Primes) {C : ℝ} (hc : Real.pi * Real.log (p : ℕ) < C) :
    ∀ᶠ T : ℝ in atTop, ∀ (d : ℕ) (r : Fin d → ℤ),
      (∀ i, (r i).natAbs ≤ ⌊Real.log T⌋₊) → ∀ ξ : Fin d → ℝ,
      ‖edgePrimeTest p T r ξ - unfoldedEdgeTest T r ξ‖ ≤ C * (d / Real.log T) := by
  obtain ⟨B, _, he⟩ := edgePrimeTest_local_upper p
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).add
    (tendsto_id.const_div_atTop B)).mul dyadic_gap_cost
  have h' := h.const_mul (Real.log (p : ℕ) / 2)
  rw [show Real.log (p : ℕ) / 2 * ((1 + 0) * (2 * Real.pi)) =
    Real.pi * Real.log (p : ℕ) by ring] at h'
  filter_upwards [he, h'.eventually_lt_const hc, eventually_gt_atTop (1 : ℝ),
    count_atTop.eventually_gt_atTop 0] with T ht hC hT hm d r hr ξ
  have hT' : 0 < T := by linarith
  have hl := Real.log_pos hT
  have hm' : 0 < (count T : ℝ) := by exact_mod_cast hm
  apply (ht d r hr ξ).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hC.le
    (show 0 ≤ (d : ℝ) / Real.log T by positivity))
  dsimp only [id, Pi.mul_apply, Pi.add_apply, Pi.div_apply]
  apply le_of_eq
  field_simp

/-- Uniform accuracy on one prescribed signed block, without maximizing
over shorter lengths or assuming convergence of the length ratio. -/
def UniformEdgeRounding (p : Nat.Primes) (s : ℝ → ℤ) (d : ℝ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ ξ : Fin (d T) → ℝ,
    ‖edgePrimeTest p T (blockEdge (s T)) ξ - unfoldedEdgeTest T (blockEdge (s T)) ξ‖ < ε

theorem uniformEdgeRounding_iff (p : Nat.Primes) (s : ℝ → ℤ) (d : ℝ → ℕ)
    (hs : ∀ᶠ T : ℝ in atTop, s T ≤ 0 ∧ 0 ≤ s T + d T) :
    UniformEdgeRounding p s d ↔ Tendsto (fun T => (d T : ℝ) / Real.log T) atTop (𝓝 0) := by
  constructor
  · intro h
    obtain ⟨c, hc, he⟩ := edgePrimeTest_lower p
    let n := fun T : ℝ => min (d T) ⌊Real.log T⌋₊
    have hsmall : Tendsto (fun T => c * n T * T / (count T : ℝ)) atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [he, hs, h ε hε, eventually_ge_atTop (0 : ℝ)] with T hl hst hε' ht
      obtain ⟨ξ, hξ⟩ := hl (d T) (s T) hst.1 hst.2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      exact hξ.trans_lt (hε' ξ)
    have hn : Tendsto (fun T => (n T : ℝ) / Real.log T) atTop (𝓝 0) := by
      have hh := hsmall.div (dyadic_gap_cost.const_mul c) (by positivity)
      rw [zero_div] at hh
      apply hh.congr'
      filter_upwards [eventually_gt_atTop (1 : ℝ), count_atTop.eventually_gt_atTop 0]
        with T hT hm
      have hT' : 0 < T := by linarith
      have hl := Real.log_pos hT
      have hm' : 0 < (count T : ℝ) := by exact_mod_cast hm
      dsimp only [Pi.div_apply]
      field_simp
    apply hn.congr'
    filter_upwards [hn.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num),
      Real.tendsto_log_atTop.eventually_gt_atTop 2] with T ht hl
    have h₁ := (div_lt_iff₀ (show 0 < Real.log T by linarith)).mp ht
    have h₂ : (n T : ℝ) < ⌊Real.log T⌋₊ := by linarith [Nat.lt_floor_add_one (Real.log T)]
    have h₃ : n T < ⌊Real.log T⌋₊ := by exact_mod_cast h₂
    have h₄ : n T = d T := by dsimp [n] at h₃ ⊢; omega
    rw [h₄]
  · intro hd ε hε
    let C := Real.pi * Real.log (p : ℕ) + 1
    have ht := hd.const_mul C
    rw [mul_zero] at ht
    filter_upwards [hs, edgePrimeTest_asymptotic p (show Real.pi * Real.log (p : ℕ) < C by
      dsimp [C]; linarith), hd.eventually_lt_const zero_lt_one, ht.eventually_lt_const hε,
      eventually_gt_atTop (1 : ℝ)] with T hst he h1 h2 hT ξ
    have h₁ : d T ≤ ⌊Real.log T⌋₊ := Nat.le_floor ((div_lt_one (Real.log_pos hT)).mp h1).le
    refine lt_of_le_of_lt (he (d T) (blockEdge (s T)) ?_ ξ) h2
    intro i
    unfold blockEdge
    omega

/-- Arbitrary moving frequencies on a two-sided block. -/
theorem edgePrimeTest_moving (p : Nat.Primes) (a b : ℝ → ℕ)
    (hd : Tendsto (fun T => ((a T + b T : ℕ) : ℝ) / Real.log T) atTop (𝓝 0))
    (ξ : ∀ T, Fin (a T + b T) → ℝ) :
    Tendsto (fun T => edgePrimeTest p T (blockEdge (-(a T : ℤ))) (ξ T) -
      unfoldedEdgeTest T (blockEdge (-(a T : ℤ))) (ξ T)) atTop (𝓝 0) := by
  have h := (uniformEdgeRounding_iff p (fun T => -(a T : ℤ)) (fun T => a T + b T)
    (Eventually.of_forall fun T => by dsimp; omega)).mpr hd
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h ε hε] with T ht
  rw [dist_zero_right]
  exact ht (ξ T)

/--
info: 'RiemannResearch.Analysis.ActualOrdinatePath.edgePrimeTest_asymptotic'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms edgePrimeTest_asymptotic

/--
info: 'RiemannResearch.Analysis.ActualOrdinatePath.edgePrimeTest_lower'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms edgePrimeTest_lower

/--
info: 'RiemannResearch.Analysis.ActualOrdinatePath.uniformEdgeRounding_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniformEdgeRounding_iff

/--
info: 'RiemannResearch.Analysis.ActualOrdinatePath.edgePrimeTest_moving'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms edgePrimeTest_moving

end RiemannResearch.Analysis.ActualOrdinatePath
