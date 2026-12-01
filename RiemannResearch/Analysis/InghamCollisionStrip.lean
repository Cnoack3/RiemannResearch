import RiemannResearch.Analysis.PrimeWindowCollisionStrip
import RiemannResearch.Analysis.ActualSelbergDensityInterpolation
import RiemannResearch.Analysis.MontgomeryLocalMass

/-!
# Unconditional localization of actual ordinate ties

The checked Gabriel–Littlewood form of Ingham's estimate gives an absolute
density profile with three logarithms. Riemann–von Mangoldt bounds each
ordinate fiber by O(log T). After division by N(T), the resulting exterior
tie bound is O((log T)^3 exp(-4x/3)) at mark x. In particular widths
b log log T / log T with b > 9/4 capture the entire normalized tie mass
asymptotically. No Selberg approximation, Conrey–Baluyot or Fujii moment
premise is needed.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate ActualMontgomeryExceptionalPairs
open MontgomeryExceptionalPairs MontgomeryLocalMass MontgomeryPoisson MontgomeryFormFactor
open OrdinateCollisionCertificate

private theorem tieWeight_nonneg (T : ℝ) (e : Copies T × Copies T) : 0 ≤ tieWeight T e := by
  classical
  unfold tieWeight
  split_ifs <;> positivity

private theorem tieWeight_symm (T : ℝ) (i j : Copies T) :
    tieWeight T (i,j) = tieWeight T (j,i) := by
  classical
  simp only [tieWeight, ne_comm, eq_comm]

private theorem tieWeight_row (T : ℝ) (i : Copies T) :
    (∑ j : Copies T, tieWeight T (i,j)) = (tiedNeighbors T i : ℝ) / (Ncount 0 T : ℝ) := by
  classical
  rw [tiedNeighbors]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  by_cases he : i ≠ j ∧ copyOrdinate T i = copyOrdinate T j <;> simp [tieWeight,he,one_div]

/-- Every tie contributes one to the unscaled Cauchy row. Its native unit-bin
occupancy estimate gives a logarithmic uniform upper bound on each fiber. -/
theorem exists_tiedNeighbors_le_log :
    ∃ B : ℝ, 0 < B ∧ ∀ T : ℝ, 0 ≤ T → ∀ i : Copies T,
      (tiedNeighbors T i : ℝ) ≤ B * Real.log (T+3) := by
  classical
  obtain ⟨B,hB,hrow⟩ := exists_actual_cauchy_row_bound
  refine ⟨B,hB,?_⟩
  intro T ht i
  apply le_trans _ (hrow T ht (copyOrdinate T i))
  simp only [tiedNeighbors, Nat.cast_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases he : i ≠ j ∧ copyOrdinate T i = copyOrdinate T j
  · simp [he,cauchyWeight]
  · simpa [he] using cauchyWeight_nonneg (copyOrdinate T i - copyOrdinate T j)

theorem collision_excess_le_count_log :
    ∃ B : ℝ, 0 < B ∧ ∀ T : ℝ, 0 ≤ T →
      (occurrenceExcess (copyOrdinate T) : ℝ) ≤ (Ncount 0 T : ℝ) * (B * Real.log (T+3)) := by
  obtain ⟨B,hB,H⟩ := exists_tiedNeighbors_le_log
  refine ⟨B,hB,?_⟩
  intro T ht
  rw [excess_eq_sum_tiedNeighbors]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Copies T))) (fun i _ => H T ht i)
  simpa only [Finset.sum_const, Finset.card_univ, card_copies, nsmul_eq_mul] using h

/-- Keeping a subset of occurrence labels only decreases the ordered tie mass. -/
theorem normalizedTiesOn_le_total (T : ℝ) (s : Finset (Copies T)) :
    normalizedTiesOn T s ≤ (occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ) := by
  classical
  rw [← normalizedTiesOn_univ]
  unfold normalizedTiesOn
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro e _
    simp
  · intro e _ _
    exact tieWeight_nonneg T e

/-- For arbitrary deleted labels, a tie incident to both endpoints is
counted only once by the signed deletion identity and at most twice by the rows. -/
theorem normalized_tie_deletion_le (T : ℝ) (s : Finset (Copies T)) {B : ℝ}
    (hB : ∀ i : Copies T, (tiedNeighbors T i : ℝ) ≤ B) :
    |(occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ) - normalizedTiesOn T s| ≤
      2 * B * (((Finset.univ \ s).card : ℝ) / (Ncount 0 T : ℝ)) := by
  classical
  let bad := Finset.univ \ s
  let n : ℝ := Ncount 0 T
  have hn : 0 ≤ n := by positivity
  have hcomp : Finset.univ \ bad = s := by ext i; simp [bad]
  have hid := signed_deletion_identity Finset.univ bad (Finset.subset_univ _) (tieWeight T)
  rw [hcomp] at hid
  rw [← normalizedTiesOn_univ, normalizedTiesOn, normalizedTiesOn, hid,
    abs_of_nonneg (Finset.sum_nonneg (fun e _ => tieWeight_nonneg T e))]
  have hleft : (∑ e ∈ bad ×ˢ Finset.univ, tieWeight T e) =
      ∑ i ∈ bad, (tiedNeighbors T i : ℝ) / n := by
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun i _ => tieWeight_row T i
  have hright : (∑ e ∈ Finset.univ ×ˢ bad, tieWeight T e) =
      ∑ i ∈ bad, (tiedNeighbors T i : ℝ) / n := by
    rw [Finset.sum_product, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [tieWeight_symm T _ i]
    exact tieWeight_row T i
  have hu := Finset.sum_union_inter (s₁ := bad ×ˢ Finset.univ) (s₂ := Finset.univ ×ˢ bad)
    (f := tieWeight T)
  have hpos : 0 ≤ ∑ e ∈ (bad ×ˢ Finset.univ) ∩ (Finset.univ ×ˢ bad), tieWeight T e :=
    Finset.sum_nonneg (fun e _ => tieWeight_nonneg T e)
  rw [hleft,hright] at hu
  have hb : (∑ i ∈ bad, (tiedNeighbors T i : ℝ) / n) ≤ (bad.card : ℝ) * (B/n) := by
    have hh := Finset.sum_le_sum (s := bad) (fun i _ => div_le_div_of_nonneg_right (hB i) hn)
    simpa using hh
  unfold incident
  change _ ≤ 2 * B * ((bad.card : ℝ)/n)
  calc
    _ ≤ 2 * ((bad.card : ℝ) * (B/n)) := by linarith only [hu,hpos,hb]
    _ = _ := by ring

/-- Uniform absolute strip localization for the actual ordered tie count,
using only the checked Ingham logarithmic-loss density and local zero count. -/
theorem eventually_ties_outside_ingham_strip :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop, ∀ x : ℝ, 0 ≤ x →
      |(occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ) -
        normalizedTiesOn T (centralStrip T x)| ≤
        K * (Real.log T)^3 * Real.exp (-(4/3)*x) := by
  obtain ⟨C,H,hC,_,hd⟩ := ingham_tangent_density_log_loss
  obtain ⟨B,hB,hrow⟩ := exists_tiedNeighbors_le_log
  let c : ℝ := 1/(16*Real.pi)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨8*B*C/c, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop H, eventually_ge_atTop (3:ℝ), eventually_count_ge_log]
    with T ht ht3 hN
  let L := Real.log T
  have ht1 : 1 < T := by linarith only [ht3]
  have ht0 := zero_lt_one.trans ht1
  have hL : 0 < L := Real.log_pos ht1
  have hn : 0 < (Ncount 0 T : ℝ) := (mul_pos (mul_pos hc ht0) hL).trans_le hN
  have hlog : Real.log (T+3) ≤ 2*L := by
    calc
      Real.log (T+3) ≤ Real.log (T*T) := Real.log_le_log (by positivity) (by nlinarith [ht3])
      _ = 2*L := by rw [Real.log_mul ht0.ne' ht0.ne']; dsimp [L]; ring
  intro x hx
  let d := x/L
  have hd0 : 0 ≤ d := div_nonneg hx hL.le
  have hxid : L*d = x := by dsimp [d]; field_simp
  have htail : strictTail T d ≤ 2*C*T*L^3 * Real.exp (-(4/3)*x) := by
    by_cases hhalf : d ≤ 1/2
    · have h := hd T ht (1/2+d) ⟨by linarith,by linarith⟩
      have hr : rightInclusiveCount T (1/2+d) ≤ C*T*L^3 * Real.exp (-(4/3)*x) := by
        have harg : -((4/3)*Real.log T) * (1/2+d-1/2) = -(4/3)*x := by
          rw [← hxid]
          dsimp [L]
          ring
        rw [harg] at h
        simpa [L] using h
      calc
        _ ≤ 2 * rightInclusiveCount T (1/2+d) := strictTail_le_twice_inclusive T d hd0
        _ ≤ 2 * (C*T*L^3 * Real.exp (-(4/3)*x)) := mul_le_mul_of_nonneg_left hr (by norm_num)
        _ = _ := by ring
    · have hz : strictTail T d = 0 := by
        unfold strictTail FiniteStrictTail.tail
        apply Finset.sum_eq_zero
        intro i _
        have hdisp : copyDisplacement T i < 1/2 := displacement_lt_half i.1.2
        simp [not_lt_of_ge (hdisp.le.trans (le_of_not_ge hhalf))]
      rw [hz]
      positivity
  have hrow' (i : Copies T) : (tiedNeighbors T i : ℝ) ≤ 2*B*L := by
    calc
      _ ≤ B*Real.log (T+3) := hrow T ht0.le i
      _ ≤ B*(2*L) := mul_le_mul_of_nonneg_left hlog hB.le
      _ = _ := by ring
  have hdel := normalized_tie_deletion_le T (centralStrip T x) hrow'
  have hcard := horizontal_strip_outside_card ht1 d
  change ((Finset.univ \ centralStrip T (L*d)).card : ℝ) = strictTail T d at hcard
  rw [hxid] at hcard
  rw [hcard] at hdel
  apply hdel.trans
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hn).mpr
  calc
    2*(2*B*L)*strictTail T d ≤ 2*(2*B*L)*(2*C*T*L^3*Real.exp (-(4/3)*x)) :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    _ = (8*B*C/c*L^3*Real.exp (-(4/3)*x))*(c*T*L) := by field_simp [hc.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hN (by positivity)

/-- With physical half-width b log log T / log T, the normalized mass touching
an exterior label is O((log T)^(3-4b/3)). The constant works for every b ≥ 0. -/
theorem eventually_ties_outside_ingham_loglog :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop, ∀ b : ℝ, 0 ≤ b →
      |(occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ) -
        normalizedTiesOn T (centralStrip T (b*Real.log (Real.log T)))| ≤
        K * (Real.log T)^(3-4*b/3) := by
  obtain ⟨K,hK,hb⟩ := eventually_ties_outside_ingham_strip
  refine ⟨K,hK,?_⟩
  filter_upwards [hb, Real.tendsto_log_atTop.eventually_ge_atTop 1] with T H hL
  intro b hb0
  have hLp := zero_lt_one.trans_le hL
  apply (H _ (mul_nonneg hb0 (Real.log_nonneg hL))).trans_eq
  rw [show 3-4*b/3 = (3:ℝ)+(-(4/3)*b) by ring,Real.rpow_add hLp,
    Real.rpow_def_of_pos hLp (-(4/3)*b)]
  norm_cast
  rw [show -(4/3)*(b*Real.log (Real.log T)) = Real.log (Real.log T)*(-(4/3)*b) by ring]
  ring

/-- At half-width 3 log log T / log T, the normalized exterior tie mass is
at most a constant divided by log T, with no analytic source premise. -/
theorem eventually_ties_outside_three_loglog :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop,
      |(occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ) -
        normalizedTiesOn T (centralStrip T (3 * Real.log (Real.log T)))| ≤ K / Real.log T := by
  obtain ⟨K,hK,h⟩ := eventually_ties_outside_ingham_loglog
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with T hb
  have ha := hb 3 (by norm_num)
  norm_num [Real.rpow_neg_one, div_eq_mul_inv] at ha ⊢
  exact ha

/-- A completely formalized shrinking-strip reduction for ES1. -/
theorem collision_density_iff_ingham_loglog_strip {b : ℝ} (hb : 9 / 4 < b) :
    Tendsto (fun T : ℝ => (occurrenceExcess (copyOrdinate T) : ℝ)/(Ncount 0 T : ℝ))
      atTop (𝓝 0) ↔
    Tendsto (fun T => normalizedTiesOn T (centralStrip T (b*Real.log (Real.log T))))
      atTop (𝓝 0) := by
  obtain ⟨K,_,hK⟩ := eventually_ties_outside_ingham_loglog
  have hp : 0 < -(3-4*b/3) := by linarith
  have hzero : Tendsto (fun T : ℝ => K*(Real.log T)^(3-4*b/3)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((tendsto_rpow_neg_atTop hp).comp Real.tendsto_log_atTop).const_mul K
  have hd : Tendsto (fun T : ℝ => (occurrenceExcess (copyOrdinate T) : ℝ)/(Ncount 0 T : ℝ) -
      normalizedTiesOn T (centralStrip T (b*Real.log (Real.log T)))) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hzero
    filter_upwards [hK] with T ht
    simpa only [Real.norm_eq_abs] using ht b (by linarith)
  constructor
  · intro h
    simpa using h.sub hd
  · intro h
    simpa using hd.add h

/--
info: 'RiemannResearch.Analysis.PrimeCountingWindow.eventually_ties_outside_ingham_strip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eventually_ties_outside_ingham_strip

/--
info: 'RiemannResearch.Analysis.PrimeCountingWindow.collision_density_iff_ingham_loglog_strip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms collision_density_iff_ingham_loglog_strip

end RiemannResearch.Analysis.PrimeCountingWindow
