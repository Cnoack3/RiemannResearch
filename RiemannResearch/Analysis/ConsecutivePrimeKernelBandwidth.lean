import RiemannResearch.Analysis.ConsecutiveTwoPrimeCollision
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Width and cancellation of the consecutive two-prime score

The first positive zero of the geometric kernel gives a necessary width
along every certifying sequence of heights. The signed word sums also
give a finite-height upper estimate for the contribution of nonzero gaps.
The ordered list retains analytic multiplicities. Source: the user's
bandwidth question and the finite character identities in this project.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.ConsecutiveTwoPrimeCollision

open ActualZeroOrdinate TwoPrimeCompactCollision PrimePhaseTorus

private theorem unitPhase_exp (p : ℕ) (d : ℝ) :
    unitPhase p d = Complex.exp (Complex.I * ((Real.log p * d : ℝ) : ℂ)) := by
  simp only [unitPhase, fourier_primePhase, Int.cast_one, one_mul]

private theorem sinc_floor {b : ℝ} (hb : 0 ≤ b) (hπ : b < Real.pi) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ Set.Icc 0 b, c ≤ Real.sinc y := by
  obtain ⟨y, hy, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hb)
    Real.continuous_sinc.continuousOn
  refine ⟨Real.sinc y, ?_, fun t ht => hmin ht⟩
  rcases eq_or_lt_of_le hy.1 with h | h
  · simp [← h]
  · rw [Real.sinc_of_ne_zero h.ne']
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi h (hy.2.trans_lt hπ)) h

private theorem chord_power (p M : ℕ) (d : ℝ) :
    ‖unitPhase p d ^ M - 1‖ = 2 * |Real.sin ((M : ℝ) * (Real.log p * d) / 2)| := by
  rw [unitPhase_exp, ← Complex.exp_nat_mul]
  have he : (M : ℂ) * (Complex.I * ((Real.log p * d : ℝ) : ℂ)) =
      Complex.I * (((M : ℝ) * (Real.log p * d) : ℝ) : ℂ) := by push_cast; ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Before the first positive sine zero, the normalized geometric sum has
modulus at least the sinc of its full half-angle. -/
private theorem primeKernel_lower_of_sinc (p M : ℕ) {d c : ℝ} (hM : 0 < M)
    (hx : 0 ≤ Real.log p * d) (hc : 0 ≤ c)
    (hc1 : c ≤ Real.sinc ((M : ℝ) * (Real.log p * d) / 2)) :
    c ^ 2 ≤ primeKernel p M d := by
  let x := Real.log p * d
  let z := unitPhase p d
  let A := ∑ a ∈ Finset.range M, z ^ a
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have hez : z = Complex.exp (Complex.I * (x : ℂ)) := unitPhase_exp p d
  have hn : c ≤ ‖A / (M : ℂ)‖ := by
    rw [norm_div, Complex.norm_natCast, le_div_iff₀ hMr]
    change 0 ≤ x at hx
    change c ≤ Real.sinc ((M : ℝ) * x / 2) at hc1
    rcases eq_or_lt_of_le hx with hz | hpos
    · have hz1 : z = 1 := by rw [hez, ← hz]; simp
      have hc' : c ≤ 1 := by simpa [← hz] using hc1
      simpa [A, hz1] using (mul_le_of_le_one_left hMr.le hc')
    · have hy : 0 < (M : ℝ) * x / 2 := by positivity
      rw [Real.sinc_of_ne_zero hy.ne', le_div_iff₀ hy] at hc1
      have hgeom := congrArg norm (geom_sum_mul z M)
      change ‖A * (z - 1)‖ = ‖z ^ M - 1‖ at hgeom
      rw [norm_mul, chord_power p M d] at hgeom
      have hch : ‖z - 1‖ ≤ x := by
        rw [hez]
        simpa only [Real.norm_eq_abs, abs_of_pos hpos] using
          (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x))
      have ha := mul_le_mul_of_nonneg_left hch (norm_nonneg A)
      have habs := le_abs_self (Real.sin ((M : ℝ) * x / 2))
      change ‖A‖ * ‖z - 1‖ = 2 * |Real.sin ((M : ℝ) * x / 2)| at hgeom
      apply (le_of_mul_le_mul_right _ hpos)
      linarith
  change c ^ 2 ≤ Complex.normSq (A / (M : ℂ))
  rw [← Complex.sq_norm]
  gcongr

/-- Uniform single-prime lower bound before the first zero of the Fejér numerator. -/
theorem primeKernel_first_lobe_floor {D : ℝ} (hD : 0 < D) (hπ : D < 2 * Real.pi) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p M : ℕ, 0 < M → ∀ d : ℝ, 0 ≤ Real.log p * d →
      (M : ℝ) * (Real.log p * d) ≤ D → δ ≤ primeKernel p M d := by
  obtain ⟨c,hc,hmin⟩ := sinc_floor (show 0 ≤ D / 2 by positivity) (by linarith)
  refine ⟨c^2, sq_pos_of_pos hc, ?_⟩
  intro p M hM d hd hwidth
  apply primeKernel_lower_of_sinc p M hM hd hc.le
  apply hmin
  exact ⟨by positivity, by linarith⟩

/-- Uniform finite-height deficit bound on the interior occurrence edges. -/
theorem first_lobe_score_bound {D : ℝ} (hD : 0 < D) (hDπ : D < 2 * Real.pi) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ T : ℝ, 0 ≤ T → ∀ M : ℕ, 0 < M →
      ((Ncount 0 T - 1 : ℕ) : ℝ) ≤
        score T M / δ + ((M : ℝ) * Real.log 3 / D) * T := by
  obtain ⟨c, hc, hmin⟩ := sinc_floor (show 0 ≤ D / 2 by positivity) (by linarith)
  refine ⟨c ^ 4, by positivity, ?_⟩
  intro T hT M hM
  let v := (M : ℝ) * Real.log 3 / D
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hedge (d : ℝ) (hd : 0 ≤ d) : 1 ≤ gapKernel M d / c ^ 4 + v * d := by
    have hk : 0 ≤ gapKernel M d :=
      mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    by_cases hsmall : (M : ℝ) * (Real.log 3 * d) ≤ D
    · have hlog : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
      have hlow (p : ℕ) (hp : 0 ≤ Real.log p) (hle : Real.log p ≤ Real.log 3) :
          c ^ 2 ≤ primeKernel p M d := by
        apply primeKernel_lower_of_sinc p M hM (mul_nonneg hp hd) hc.le
        apply hmin
        constructor
        · positivity
        · have hpd := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle hd)
              (Nat.cast_nonneg M : 0 ≤ (M : ℝ))
          linarith
      have h2 := hlow 2 (Real.log_nonneg (by norm_num)) hlog
      have h3 := hlow 3 (Real.log_nonneg (by norm_num)) le_rfl
      have hprod : c ^ 4 ≤ gapKernel M d := by
        calc
          c ^ 4 = c ^ 2 * c ^ 2 := by ring
          _ ≤ _ := mul_le_mul h2 h3 (sq_nonneg _) (Complex.normSq_nonneg _)
      have hdiv := (le_div_iff₀ (show 0 < c ^ 4 by positivity)).mpr (by simpa using hprod :
        1 * c ^ 4 ≤ gapKernel M d)
      linarith [mul_nonneg hv hd]
    · have hlarge : 1 ≤ v * d := by
        dsimp [v]
        rw [div_mul_eq_mul_div, le_div_iff₀ hD]
        linarith [lt_of_not_ge hsmall]
      linarith [div_nonneg hk (show 0 ≤ c ^ 4 by positivity)]
  have hgap : ∑ k ∈ Finset.range (Ncount 0 T - 1), cutoffGap T k ≤ T := by
    simp only [cutoffGap, Finset.sum_range_sub]
    have h0 : 0 ≤ cutoffOrdinate T 0 := by
      by_cases hn : 0 < Ncount 0 T
      · exact (cutoffOrdinate_bounds hn).1.le
      · rw [cutoffOrdinate_of_count_le (le_of_not_gt hn)]
        exact hT
    linarith [cutoffOrdinate_le T (Ncount 0 T - 1)]
  have hsum := Finset.sum_le_sum (s := Finset.range (Ncount 0 T - 1))
    (fun k _ => hedge (cutoffGap T k) (cutoffGap_nonneg T k))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum] at hsum
  exact hsum.trans (add_le_add_right (mul_le_mul_of_nonneg_left hgap hv) _)

/-- Every fixed fraction below the first-zero bandwidth fails uniformly.
The lower bound is of order `T log T`. -/
theorem eventually_score_lower_of_subcritical_width {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ T : ℝ in atTop, ∀ M : ℕ, 0 < M →
      (M : ℝ) * Real.log 3 ≤ θ * Real.log T → κ * T * Real.log T ≤ score T M := by
  obtain ⟨D, hDθ, hDπ⟩ := exists_between
    (mul_lt_of_lt_one_right (show 0 < 2 * Real.pi by positivity) hθ1)
  have hD : 0 < D := (mul_pos (by positivity) hθ).trans hDθ
  have hcoef : θ / D < 1 / (2 * Real.pi) := by
    apply (div_lt_div_iff₀ hD (by positivity)).mpr
    linarith
  obtain ⟨a, ha, ha'⟩ := exists_between hcoef
  obtain ⟨δ, hδ, hbound⟩ := first_lobe_score_bound hD hDπ
  let e := (a - θ / D) / 2
  have he : 0 < e := by dsimp [e]; linarith
  refine ⟨δ * e, mul_pos hδ he, ?_⟩
  filter_upwards [eventually_count_ge_log_of_lt ha', eventually_ge_atTop (0 : ℝ),
    eventually_ge_atTop (1 / e), Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hN hT ht hl
  intro M hM hband
  have hlarge : 1 ≤ e * T * Real.log T :=
    ((show 1 ≤ e * T by simpa only [mul_comm] using (div_le_iff₀ he).mp ht)).trans
      (le_mul_of_one_le_right (mul_nonneg he.le hT) hl)
  have htr : (Ncount 0 T : ℝ) ≤ ((Ncount 0 T - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show Ncount 0 T ≤ (Ncount 0 T - 1) + 1 by omega)
  have hu := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hband hD.le) hT
  have hid : θ * Real.log T / D * T = θ / D * T * Real.log T := by ring
  rw [hid] at hu
  have hrel : a * T * Real.log T = 2 * (e * T * Real.log T) + θ / D * T * Real.log T := by
    dsimp [e]; ring
  rw [hrel] at hN
  have hs := hbound T hT M hM
  have hx : e * T * Real.log T ≤ score T M / δ := by linarith only [hN, hs, htr, hlarge, hu]
  have := (le_div_iff₀ hδ).mp hx
  linarith

/-- Along any certifying sequence, including one with unbounded width ratio,
the extended-real lower limit is at least one. -/
theorem one_le_liminf_certifying_width {ι : Type*} {l : Filter ι} {T : ι → ℝ} {M : ι → ℕ}
    (hT : Tendsto T l atTop)
    (hcert : ∀ᶠ j in l, 0 < M j ∧ score (T j) (M j) < 1) :
    (1 : EReal) ≤ liminf (fun j => (((M j : ℝ) * Real.log 3 / Real.log (T j) : ℝ) : EReal)) l := by
  have hθ {θ : ℝ} (hpos : 0 < θ) (hlt : θ < 1) :
      ∀ᶠ j in l, θ ≤ (M j : ℝ) * Real.log 3 / Real.log (T j) := by
    obtain ⟨κ, hκ, hg⟩ := eventually_score_lower_of_subcritical_width hpos hlt
    filter_upwards [hT.eventually hg, hcert, hT.eventually_gt_atTop 1,
      hT.eventually_ge_atTop (1 / κ),
      (Real.tendsto_log_atTop.comp hT).eventually_ge_atTop 1] with j hj hc ht hk hl
    apply (le_div_iff₀ (Real.log_pos ht)).mpr
    by_contra! h
    have hbig : 1 ≤ κ * T j * Real.log (T j) :=
      ((show 1 ≤ κ * T j by simpa only [mul_comm] using (div_le_iff₀ hκ).mp hk)).trans
        (le_mul_of_one_le_right (mul_nonneg hκ.le (by linarith)) hl)
    exact (not_lt_of_ge (hbig.trans (hj (M j) hc.1 h.le))) hc.2
  let u (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)
  have hv : Tendsto (fun n : ℕ => (u n : EReal)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h := h0.comp (tendsto_add_atTop_nat 1)
    apply EReal.tendsto_coe.mpr
    simpa [u, Function.comp_def, Nat.cast_add, add_assoc, show (1 : ℝ) + 1 = 2 by norm_num] using
      h.const_sub (1 : ℝ)
  apply le_of_tendsto' hv
  intro n
  apply Filter.le_liminf_of_le (by isBoundedDefault)
  have hu : 0 < u n := by
    dsimp [u]
    have : (1 : ℝ) / ((n : ℝ) + 2) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  filter_upwards [hθ hu (sub_lt_self _ (by positivity))] with j hj
  exact EReal.coe_le_coe_iff.mpr hj

/-- Chord of the more discriminating coordinate at physical gap `d`. -/
def largestChord (d : ℝ) : ℝ := max ‖unitPhase 2 d - 1‖ ‖unitPhase 3 d - 1‖

private theorem largestChord_pos {d : ℝ} (hd : d ≠ 0) : 0 < largestChord d := by
  by_contra! h
  have h₂ := (le_max_left ‖unitPhase 2 d - 1‖ ‖unitPhase 3 d - 1‖).trans h
  have h₃ := (le_max_right ‖unitPhase 2 d - 1‖ ‖unitPhase 3 d - 1‖).trans h
  apply hd
  apply (unitPhase_eq_iff Nat.prime_two Nat.prime_three (by decide : (2 : ℕ) ≠ 3) d 0).mp
  have hz (p : ℕ) : unitPhase p 0 = 1 := by simp [unitPhase_exp]
  rw [hz 2, hz 3]
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h₂ (norm_nonneg _))),
    sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h₃ (norm_nonneg _)))⟩

theorem primeKernel_le_one (p M : ℕ) (hM : 0 < M) (d : ℝ) :
    primeKernel p M d ≤ 1 := by
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have hn : ‖(∑ a ∈ Finset.range M, unitPhase p d ^ a) / (M : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_natCast, div_le_one hMr]
    calc
      _ ≤ ∑ a ∈ Finset.range M, ‖unitPhase p d ^ a‖ := norm_sum_le _ _
      _ = _ := by simp [norm_pow, norm_unitPhase]
  rw [primeKernel, Complex.normSq_eq_norm_sq]
  calc
    _ ≤ (1 : ℝ) ^ 2 := by gcongr
    _ = 1 := by norm_num

/-- The geometric series cancels all interior terms in a nonresonant
coordinate. The other coordinate has normalized modulus at most one. -/
theorem primeKernel_chord_bound (p M : ℕ) (hM : 0 < M) (d : ℝ) :
    primeKernel p M d * (M : ℝ) ^ 2 * ‖unitPhase p d - 1‖^2 ≤ 4 := by
  let z := unitPhase p d
  let A := ∑ a ∈ Finset.range M, z ^ a
  have hgeom := congrArg norm (geom_sum_mul z M)
  change ‖A * (z - 1)‖ = ‖z ^ M - 1‖ at hgeom
  rw [norm_mul] at hgeom
  have hl : ‖A‖ * ‖z - 1‖ ≤ 2 := by
    rw [hgeom]
    simpa [z, norm_pow, norm_unitPhase, show (1 : ℝ) + 1 = 2 by norm_num] using
      norm_sub_le (z ^ M) (1 : ℂ)
  have hsq : (‖A‖ * ‖z - 1‖) ^ 2 ≤ (2 : ℝ) ^ 2 := by gcongr
  change Complex.normSq (A / (M : ℂ)) * (M : ℝ) ^ 2 * ‖z - 1‖^2 ≤ 4
  rw [Complex.normSq_eq_norm_sq, norm_div, Complex.norm_natCast, div_pow, div_mul_cancel₀]
  · simpa [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using hsq
  · positivity

private theorem gapKernel_le_chord_budget {d : ℝ} (hd : d ≠ 0) {M : ℕ} (hM : 0 < M) :
    gapKernel M d ≤ (4 / largestChord d ^ 2) / (M : ℝ) ^ 2 := by
  rw [le_div_iff₀ (by positivity), le_div_iff₀ (pow_pos (largestChord_pos hd) _)]
  rcases le_total ‖unitPhase 2 d - 1‖ ‖unitPhase 3 d - 1‖ with h | h
  · rw [largestChord, max_eq_right h]
    refine le_trans ?_ (primeKernel_chord_bound 3 M hM d)
    have h' : gapKernel M d ≤ primeKernel 3 M d :=
      mul_le_of_le_one_left (Complex.normSq_nonneg _) (primeKernel_le_one 2 M hM d)
    gcongr
  · rw [largestChord, max_eq_left h]
    refine le_trans ?_ (primeKernel_chord_bound 2 M hM d)
    have h' : gapKernel M d ≤ primeKernel 2 M d :=
      mul_le_of_le_one_right (Complex.normSq_nonneg _) (primeKernel_le_one 3 M hM d)
    gcongr

/-- Sum of the finite nonresonant error allowances over positive interior gaps. -/
def chordBudget (T : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (Ncount 0 T - 1),
    if cutoffGap T k = 0 then 0 else 4 / largestChord (cutoffGap T k) ^ 2

/-- Cancellation leaves the exact tie atom plus a nonnegative remainder
bounded at every width. -/
theorem score_le_ties_add_chord_budget (T : ℝ) {M : ℕ} (hM : 0 < M) :
    score T M ≤ (zeroInteriorGapCount T : ℝ) + chordBudget T / (M : ℝ) ^ 2 := by
  classical
  have hties : (zeroInteriorGapCount T : ℝ) = ∑ k ∈ Finset.range (Ncount 0 T - 1),
      if cutoffGap T k = 0 then (1 : ℝ) else 0 := by
    rw [zeroInteriorGapCount, ← Finset.sum_filter]
    simp
  rw [hties, chordBudget, Finset.sum_div, ← Finset.sum_add_distrib, score]
  apply Finset.sum_le_sum
  intro k _
  split_ifs with hk
  · simp only [zero_div, add_zero]
    exact mul_le_one₀ (primeKernel_le_one 2 M hM _) (Complex.normSq_nonneg _)
      (primeKernel_le_one 3 M hM _)
  · simpa only [zero_add] using gapKernel_le_chord_budget hk hM

/-- A data-dependent integer width that resolves the number of tied edges
to less than one over the occurrence count plus one, including when ties are present. -/
def recoveryWidth (T : ℝ) : ℕ := ⌈Real.sqrt (((Ncount 0 T : ℝ) + 1) * chordBudget T)⌉₊ + 1

theorem score_recoveryWidth (T : ℝ) :
    (zeroInteriorGapCount T : ℝ) ≤ score T (recoveryWidth T) ∧
      score T (recoveryWidth T) < (zeroInteriorGapCount T : ℝ) + 1 / ((Ncount 0 T : ℝ) + 1) := by
  have hw : 0 < recoveryWidth T := Nat.succ_pos _
  have hB : 0 ≤ chordBudget T := by
    unfold chordBudget
    apply Finset.sum_nonneg
    intro k _
    split_ifs <;> positivity
  let D : ℝ := (Ncount 0 T : ℝ) + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hgt : Real.sqrt (D * chordBudget T) < (recoveryWidth T : ℝ) := by
    change Real.sqrt (D * chordBudget T) < ((⌈Real.sqrt (D * chordBudget T)⌉₊ + 1 : ℕ) : ℝ)
    push_cast
    linarith [Nat.le_ceil (Real.sqrt (D * chordBudget T))]
  have hs : D * chordBudget T < (recoveryWidth T : ℝ) ^ 2 := by
    rw [← Real.sq_sqrt (mul_nonneg hD.le hB)]
    gcongr
  have hr : chordBudget T / (recoveryWidth T : ℝ) ^ 2 < 1 / D := by
    apply (div_lt_div_iff₀ (by positivity) hD).mpr
    linarith
  change _ ∧ score T (recoveryWidth T) < (zeroInteriorGapCount T : ℝ) + 1 / D
  exact ⟨zeroGapCount_le_score T hw, (score_le_ties_add_chord_budget T hw).trans_lt
    (by linarith)⟩

/-- At this explicit width the desired strict inequality holds exactly at
the cutoffs with no tied consecutive occurrences. -/
theorem score_recoveryWidth_lt_one_iff (T : ℝ) :
    score T (recoveryWidth T) < 1 ↔ zeroInteriorGapCount T = 0 := by
  obtain ⟨hl, hu⟩ := score_recoveryWidth T
  constructor
  · intro h
    have hn : (zeroInteriorGapCount T : ℝ) < 1 := hl.trans_lt h
    exact Nat.lt_one_iff.mp (by exact_mod_cast hn)
  · intro h
    simp only [h, Nat.cast_zero, zero_add] at hu
    apply hu.trans_le
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) (Ncount 0 T)])

/-- Fourier sum over unequal two-prime words, with all signs retained. -/
def unequalWordTrace (T : ℝ) (m : ℕ) : ℝ :=
  ∑ a : Fin (m + 1) × Fin (m + 1), ∑ b ∈ Finset.univ.erase a,
    ∑ k ∈ Finset.range (Ncount 0 T - 1),
      Real.cos ((wordFrequency a - wordFrequency b) * cutoffGap T k)

/-- The unequal words must cancel the exact zero-frequency term to reach
an absolute score below one. -/
theorem score_mul_width_four (T : ℝ) (m : ℕ) :
    score T (m + 1) * ((m + 1 : ℕ) : ℝ) ^ 4 =
      unequalWordTrace T m + ((Ncount 0 T - 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 := by
  classical
  rw [score_eq_adjacent_cosine_trace, div_mul_cancel₀ _ (by positivity)]
  let g (a b : Fin (m + 1) × Fin (m + 1)) :=
    ∑ k ∈ Finset.range (Ncount 0 T - 1),
      Real.cos ((wordFrequency a - wordFrequency b) * cutoffGap T k)
  have hrow (a : Fin (m + 1) × Fin (m + 1)) :
      ∑ b, g a b = (∑ b ∈ Finset.univ.erase a, g a b) + ((Ncount 0 T - 1 : ℕ) : ℝ) := by
    calc
      _ = (∑ b ∈ Finset.univ.erase a, g a b) + g a a :=
        (Finset.sum_erase_add Finset.univ (g a) (Finset.mem_univ a)).symm
      _ = _ := by simp [g]
  change (∑ a, ∑ b, g a b) = _
  simp_rw [hrow]
  rw [Finset.sum_add_distrib]
  change unequalWordTrace T m + _ = _
  congr 1
  simp [nsmul_eq_mul, Fintype.card_prod]
  ring

/-- After subtracting the tie atom and restoring the diagonal word term,
the remaining signed trace lies between zero and the explicit chord budget. -/
theorem unequalWordTrace_remainder (T : ℝ) (m : ℕ) :
    let w : ℝ := ((m + 1 : ℕ) : ℝ)
    let remainder := unequalWordTrace T m +
      ((Ncount 0 T - 1 : ℕ) : ℝ) * w ^ 2 - (zeroInteriorGapCount T : ℝ) * w ^ 4
    0 ≤ remainder ∧ remainder ≤ chordBudget T * w ^ 2 := by
  dsimp only
  rw [← score_mul_width_four]
  have hn : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
  have hl := zeroGapCount_le_score T (Nat.succ_pos m)
  have hu := score_le_ties_add_chord_budget T (Nat.succ_pos m)
  constructor
  · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hl (by positivity))
  · have h := mul_le_mul_of_nonneg_right hu (le_of_lt (pow_pos hn 4))
    rw [add_mul] at h
    have hcancel : chordBudget T / ((m + 1 : ℕ) : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 4 =
        chordBudget T * ((m + 1 : ℕ) : ℝ) ^ 2 := by field_simp
    rw [hcancel] at h
    linarith

/-- The same data-dependent schedule suffices at every tie-free cutoff. Its
strict cofinal score remains equivalent to RH and global analytic simplicity. -/
theorem cofinal_recoveryWidth_iff_global :
    (∃ᶠ T : ℝ in atTop, score T (recoveryWidth T) < 1) ↔
      RiemannHypothesis ∧ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  rw [← cofinal_score_iff_global]
  apply Filter.frequently_congr
  filter_upwards with T
  constructor
  · intro h
    exact ⟨recoveryWidth T, Nat.succ_pos _, h⟩
  · rintro ⟨M, hM, h⟩
    apply (score_recoveryWidth_lt_one_iff T).mpr
    have hn : (zeroInteriorGapCount T : ℝ) < 1 := (zeroGapCount_le_score T hM).trans_lt h
    exact Nat.lt_one_iff.mp (by exact_mod_cast hn)

/--
info: 'RiemannResearch.Analysis.ConsecutiveTwoPrimeCollision.one_le_liminf_certifying_width' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms one_le_liminf_certifying_width

/--
info: 'RiemannResearch.Analysis.ConsecutiveTwoPrimeCollision.score_recoveryWidth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms score_recoveryWidth

/--
info: 'RiemannResearch.Analysis.ConsecutiveTwoPrimeCollision.unequalWordTrace_remainder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms unequalWordTrace_remainder

/--
info: 'RiemannResearch.Analysis.ConsecutiveTwoPrimeCollision.cofinal_recoveryWidth_iff_global' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cofinal_recoveryWidth_iff_global

end RiemannResearch.Analysis.ConsecutiveTwoPrimeCollision
