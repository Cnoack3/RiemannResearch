import RiemannResearch.Analysis.ReflectedPassagePrimeRows

/-!
# A linear trace over a fixed zero prefix and one prime row

Use the middle m cells of a row of 3m primes, covering physical time [0,1].
The cosine is multiplied by the reflected amplitude cosh((β−1/2) log p).
Take the row average in cosine units, then take the signed sum over the
positive-height zeros through H with analytic multiplicity. No absolute
value, path optimization or division by the number of occurrences enters
the trace. For every fixed H>0, an upper bound on all rows at arbitrarily
large row counts suffices for RH. Both the bound and the sequence of row
counts may depend on the fixed prefix.

If an off-line zero exists, choose the least positive exceptional height in
a finite prefix containing one. Each earlier occurrence contributes at least
−1. All occurrences at the exceptional height have the same phase. A row
from the four-angle prime number theorem argument in
ReflectedPassagePrimeRows makes them nonnegative, with the contribution of
one defective occurrence arbitrarily large. This argument permits ties and
multiple zeros. Obtaining the uniform upper bound from prime arithmetic
remains open.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate ActualZeroCollisionCertificate

/-- A real cell in cosine units, with the first cell of the central segment
at offset m. -/
def reflectedCentralCell (m j r : ℕ) (ρ : ℂ) : ℝ :=
  Real.cosh ((ρ.re - 1/2) * logCell m j (m+r)) * Real.cos (ρ.im * logCell m j (m+r))

/-- Mean over the m cells of the row occupying the unit clock [0,1]. -/
def reflectedCentralMean (m j : ℕ) (ρ : ℂ) : ℝ :=
  (∑ r ∈ Finset.range m, reflectedCentralCell m j r ρ) / m

/-- Keep all analytic occurrences, including coincident ordinates. -/
def reflectedPrimeRowTrace (H : ℝ) (n : ℕ) (j : Fin n) : ℝ :=
  realSum H (reflectedCentralMean (n^3) j.val)

/-- The zero height H is fixed before growing the row count. -/
def CofinalReflectedRowTraceBound : Prop :=
  ∀ H : ℝ, 0 < H → ∃ B : ℝ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∀ j : Fin n, reflectedPrimeRowTrace H n j ≤ B

theorem le_reflectedCentralMean {m j : ℕ} (hm : 0 < m) (ρ : ℂ) (B : ℝ)
    (h : ∀ r < m, B ≤ reflectedCentralCell m j r ρ) :
    B ≤ reflectedCentralMean m j ρ := by
  unfold reflectedCentralMean
  apply (le_div_iff₀ (show (0:ℝ) < m by exact_mod_cast hm)).mpr
  calc
    B * (m:ℝ) = ∑ _r ∈ Finset.range m, B := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun r hr => h r (Finset.mem_range.mp hr)

theorem reflectedCentralMean_critical {m j : ℕ} (hm : 0 < m) {ρ : ℂ}
    (hc : ρ.re = 1/2) : |reflectedCentralMean m j ρ| ≤ 1 := by
  unfold reflectedCentralMean
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  apply (div_le_iff₀ (show (0:ℝ) < m by exact_mod_cast hm)).mpr
  rw [one_mul]
  calc
    _ ≤ ∑ r ∈ Finset.range m, |reflectedCentralCell m j r ρ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ Finset.range m, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro r _
      simp only [reflectedCentralCell, hc, sub_self, zero_mul, Real.cosh_zero, one_mul]
      exact Real.abs_cos_le_one _
    _ = _ := by simp

private theorem quarter_le_cosh_cos (d l t : ℝ) (hc : (1/2:ℝ) ≤ Real.cos t) :
    |d| * l / 4 ≤ Real.cosh (d * l) * Real.cos t := by
  have h : |d| * l / 2 ≤ Real.cosh (d*l) := by
    rw [Real.cosh_eq]
    rcases le_total 0 d with hd | hd
    · rw [abs_of_nonneg hd]
      linarith [Real.add_one_le_exp (d*l), Real.exp_pos (-(d*l))]
    · rw [abs_of_nonpos hd, neg_mul]
      linarith [Real.add_one_le_exp (-(d*l)), Real.exp_pos (d*l)]
  calc
    _ ≤ Real.cosh (d*l) * (1/2:ℝ) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (Real.cosh_pos _).le

private theorem first_defect {H : ℝ} {ρ : ℂ} (hρ : ρ ∈ ActualZeroOrdinate.cutoff H)
    (hoff : ρ.re ≠ 1/2) :
    ∃ z : ℂ, z ∈ ActualZeroOrdinate.cutoff z.im ∧ z.re ≠ 1/2 ∧
      ∀ w ∈ ActualZeroOrdinate.cutoff z.im, w.re = 1/2 ∨ w.im = z.im := by
  classical
  let s := (ActualZeroOrdinate.cutoff H).filter (fun w => w.re ≠ 1/2)
  have hs : s.Nonempty := ⟨ρ, Finset.mem_filter.mpr ⟨hρ,hoff⟩⟩
  obtain ⟨z,hz,hmin⟩ := Finset.exists_min_image s (fun w => w.im) hs
  obtain ⟨hzc,hzo⟩ := Finset.mem_filter.mp hz
  obtain ⟨hzero,hpos,hheight⟩ := mem_cutoff.mp hzc
  refine ⟨z,mem_cutoff.mpr ⟨hzero,hpos,le_rfl⟩,hzo,?_⟩
  intro w hw
  by_cases h : w.re = 1/2
  · exact Or.inl h
  right
  obtain ⟨hwz,hwp,hwle⟩ := mem_cutoff.mp hw
  refine le_antisymm hwle (hmin w (Finset.mem_filter.mpr ?_))
  exact ⟨mem_cutoff.mpr ⟨hwz,hwp,hwle.trans hheight⟩,h⟩

/-- Multiplicity is at least one for an actual zero. Shift every summand by
one before keeping only the distinguished labeled contribution. -/
private theorem one_le_shifted_trace {H : ℝ} (f : ℂ → ℝ) {z : ℂ}
    (hz : z ∈ ActualZeroOrdinate.cutoff H) (hf : ∀ w ∈ ActualZeroOrdinate.cutoff H, -1 ≤ f w) :
    f z + 1 ≤ realSum H f + (Ncount 0 H : ℝ) := by
  have hm : (1:ℝ) ≤ (zeroMult z:ℝ) := by
    exact_mod_cast (show 1 ≤ zeroMult z from multiplicity_pos hz)
  have hn (w : ℂ) (hw : w ∈ ActualZeroOrdinate.cutoff H) : 0 ≤ f w + 1 := by
    linarith [hf w hw]
  calc
    _ ≤ (zeroMult z:ℝ) * (f z + 1) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hm (hn z hz)
    _ ≤ ∑ w ∈ ActualZeroOrdinate.cutoff H, (zeroMult w:ℝ) * (f w + 1) := by
      exact Finset.single_le_sum (f := fun w => (zeroMult w:ℝ) * (f w + 1))
        (fun w hw => mul_nonneg (Nat.cast_nonneg _) (hn w hw)) hz
    _ = _ := by rw [← realSum_one H]; simp only [realSum,mul_add,Finset.sum_add_distrib]

/-- At the first defective height the positive contribution dominates the
bounded signed trace of all critical occurrences. No phase separation
between zeros sharing the same ordinate is required. -/
theorem eventually_rowTrace_exceeds_of_first_defect {z : ℂ}
    (hz : z ∈ ActualZeroOrdinate.cutoff z.im) (hoff : z.re ≠ 1/2)
    (hmin : ∀ w ∈ ActualZeroOrdinate.cutoff z.im, w.re = 1/2 ∨ w.im = z.im)
    (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ j : Fin n, B < reflectedPrimeRowTrace z.im n j := by
  have hγ := (mem_cutoff.mp hz).2.1
  let b := B + (Ncount 0 z.im : ℝ)
  let d := z.re-1/2
  have hd : 0 < |d| := abs_pos.mpr (sub_ne_zero.mpr hoff)
  filter_upwards [reflectedRowVisibility z.im hγ (4*b / |d|), eventually_gt_atTop (0:ℕ)] with n h hn
  obtain ⟨j,hj⟩ := h
  let m := n^3
  have hm : 0 < m := by unfold m; positivity
  have hrow (r : ℕ) (hr : r < m) :
      4*b / |d| ≤ logCell m j (m+r) ∧ (1/2:ℝ) ≤ Real.cos (z.im * logCell m j (m+r)) :=
    hj (m+r) (show m+r < 3*m by omega)
  let f := reflectedCentralMean m j.val
  have hwit : b ≤ f z := by
    apply le_reflectedCentralMean hm z b
    intro r hr
    obtain ⟨hl,hc⟩ := hrow r hr
    have hle := (div_le_iff₀ hd).mp hl
    change b ≤ Real.cosh (d * logCell m j (m+r)) * Real.cos (z.im * logCell m j (m+r))
    exact (show b ≤ |d| * logCell m j (m+r) / 4 by nlinarith only [hle]).trans
      (quarter_le_cosh_cos _ _ _ hc)
  have hf : ∀ w ∈ ActualZeroOrdinate.cutoff z.im, -1 ≤ f w := by
    intro w hw
    rcases hmin w hw with hcrit | hheight
    · exact (abs_le.mp (reflectedCentralMean_critical (j := j.val) hm hcrit)).1
    have hnonneg : 0 ≤ f w := by
      apply le_reflectedCentralMean hm w 0
      intro r hr
      obtain ⟨_,hc⟩ := hrow r hr
      unfold reflectedCentralCell
      rw [hheight]
      exact mul_nonneg (Real.cosh_pos _).le (by linarith)
    linarith
  have hsum := one_le_shifted_trace f hz hf
  refine ⟨j,?_⟩
  change B < realSum z.im f
  dsimp only [b] at hwit
  linarith only [hsum,hwit]

private theorem critical_iff_RH :
    (∀ T : ℝ, ∀ ρ ∈ ActualZeroOrdinate.cutoff T, ρ.re = 1/2) ↔ RiemannHypothesis :=
  MontgomeryFormFactor.cofinal_fejer_critical_line_iff.symm.trans
    MontgomeryFormFactor.cofinal_fejer_critical_line_iff_RH

/-- Under RH a row trace is bounded above by the number of occurrences. -/
theorem reflectedPrimeRowTrace_le_count (h : RiemannHypothesis) (H : ℝ)
    {n : ℕ} (j : Fin n) : reflectedPrimeRowTrace H n j ≤ (Ncount 0 H:ℝ) := by
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  unfold reflectedPrimeRowTrace
  rw [← realSum_one H]
  apply realSum_mono
  intro w hw
  exact (abs_le.mp (reflectedCentralMean_critical (by positivity) (critical_iff_RH.mpr h H w hw))).2

/-- A first-order, signed, central-row estimate on each fixed prefix is
equivalent to RH. The condition requires simultaneous upper bounds over the
rows only at cofinal row counts, with no uniformity in the prefix height. -/
theorem cofinalReflectedRowTraceBound_iff_RH : CofinalReflectedRowTraceBound ↔ RiemannHypothesis := by
  constructor
  · intro h
    apply critical_iff_RH.mp
    intro H ρ hρ
    by_contra hoff
    obtain ⟨z,hz,hbad,hmin⟩ := first_defect hρ hoff
    obtain ⟨B,hB⟩ := h z.im (mem_cutoff.mp hz).2.1
    obtain ⟨N,hN⟩ := eventually_atTop.1 (eventually_rowTrace_exceeds_of_first_defect hz hbad hmin B)
    obtain ⟨n,hn,hu⟩ := hB N
    obtain ⟨j,hj⟩ := hN n hn
    exact (not_lt.mpr (hu j)) hj
  · intro h H _
    refine ⟨(Ncount 0 H : ℝ), fun N => ⟨N,le_rfl,?_⟩⟩
    exact fun j => reflectedPrimeRowTrace_le_count h H j

#print axioms eventually_rowTrace_exceeds_of_first_defect
#print axioms cofinalReflectedRowTraceBound_iff_RH

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
