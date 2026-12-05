import RiemannResearch.Analysis.ReflectedPrimeRowTrace
import RiemannResearch.Analysis.ReflectedPassageGrowth

/-!
# Signed prime-row bounds on a fixed finite zero prefix

Let D(H) be the largest absolute horizontal displacement in the fixed prefix
through H, including zero in the maximum. The signed trace in each row is
bounded in absolute value by N(H) times the last array prime raised to D(H).
A row whose prime phases have cosine at least 1/2 for every occurrence in
the prefix has no negative summands. Any designated zero then supplies an
exponential lower bound in the minimum log prime of the row. The source
for the trace and its analytic multiplicity convention is
ReflectedPrimeRowTrace. The separate simultaneous recurrence argument uses
compactness on a finite torus and the nth-prime asymptotic.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualInfinitePrimeTorus ActualZeroOrdinate ActualZeroCollisionCertificate

private def prefixDisplacements (H : ℝ) : Finset ℝ :=
  insert 0 ((ActualZeroOrdinate.cutoff H).image (fun ρ => |ρ.re - 1/2|))

/-- The largest absolute horizontal displacement in this fixed prefix.
An empty prefix has displacement zero. -/
def fixedPrefixDisplacement (H : ℝ) : ℝ :=
  (prefixDisplacements H).max' ⟨0, Finset.mem_insert_self _ _⟩

theorem fixedPrefixDisplacement_nonneg (H : ℝ) : 0 ≤ fixedPrefixDisplacement H :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

theorem displacement_le_fixedPrefixDisplacement {H : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ ActualZeroOrdinate.cutoff H) : |ρ.re - 1/2| ≤ fixedPrefixDisplacement H := by
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨ρ,hρ,rfl⟩)

theorem exists_max_fixedPrefixDisplacement {H : ℝ} (h : 0 < fixedPrefixDisplacement H) :
    ∃ ρ ∈ ActualZeroOrdinate.cutoff H, |ρ.re - 1/2| = fixedPrefixDisplacement H := by
  have hx : fixedPrefixDisplacement H ∈ prefixDisplacements H := Finset.max'_mem _ _
  rcases Finset.mem_insert.mp hx with hz | hρ
  · exact False.elim (h.ne' hz)
  · exact Finset.mem_image.mp hρ

theorem fixedPrefixDisplacement_eq_zero_iff_critical (H : ℝ) :
    fixedPrefixDisplacement H = 0 ↔ ∀ ρ ∈ ActualZeroOrdinate.cutoff H, ρ.re = 1/2 := by
  constructor
  · intro he ρ hρ
    have hle := displacement_le_fixedPrefixDisplacement hρ
    rw [he] at hle
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
  · intro hc
    by_contra! hne
    have hp := lt_of_le_of_ne (fixedPrefixDisplacement_nonneg H) (Ne.symm hne)
    obtain ⟨ρ,hρ,he⟩ := exists_max_fixedPrefixDisplacement hp
    rw [hc ρ hρ, sub_self, abs_zero] at he
    exact hne he.symm

/-- Every term of a row with simultaneously aligned phases has a positive
contribution. We may keep one designated zero for the lower bound. -/
private theorem aligned_mean_lower {m j : ℕ} (hm : 0 < m) {L : ℝ} (ρ : ℂ)
    (hrow : ∀ r < 3*m, L ≤ logCell m j r ∧ (1/2:ℝ) ≤ Real.cos (ρ.im * logCell m j r)) :
    Real.exp (|ρ.re-1/2| * L) / 4 ≤ reflectedCentralMean m j ρ := by
  apply le_reflectedCentralMean hm ρ _
  intro r hr
  let d := ρ.re-1/2
  let l := logCell m j (m+r)
  obtain ⟨hl,hc⟩ := hrow (m+r) (by omega)
  have h₁ : Real.exp (|d| * L) ≤ Real.exp (|d| * l) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl (abs_nonneg _))
  have h₂ : Real.exp (|d| * l) / 2 ≤ Real.cosh (d*l) := by
    rw [Real.cosh_eq]
    rcases le_total 0 d with hd|hd
    · rw [abs_of_nonneg hd]
      linarith [Real.exp_pos (-(d*l))]
    · rw [abs_of_nonpos hd, neg_mul]
      linarith [Real.exp_pos (d*l)]
  change Real.exp (|d| * L) / 4 ≤ Real.cosh (d*l) * Real.cos (ρ.im*l)
  calc
    _ ≤ Real.cosh (d*l) * (1/2:ℝ) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (Real.cosh_pos _).le

/-- When the phases align across the prefix, the lower bound retains every
zero with its analytic multiplicity. -/
theorem reflectedPrimeRowTrace_lower_sum_of_aligned {H : ℝ} {n : ℕ} (j : Fin n) {L : ℝ}
    (hrow : ∀ r < 3*n^3, L ≤ logCell (n^3) j r ∧
      ∀ ρ ∈ ActualZeroOrdinate.cutoff H, (1/2:ℝ) ≤ Real.cos (ρ.im * logCell (n^3) j r)) :
    realSum H (fun ρ => Real.exp (|ρ.re - 1/2| * L) / 4) ≤ reflectedPrimeRowTrace H n j := by
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  unfold reflectedPrimeRowTrace
  apply realSum_mono
  intro ρ hρ
  exact aligned_mean_lower (m := n^3) (j := j.val) (by positivity) ρ
    (fun r hr => ⟨(hrow r hr).1,(hrow r hr).2 ρ hρ⟩)

theorem reflectedPrimeRowTrace_lower_of_aligned {H : ℝ} {n : ℕ} (j : Fin n) {L : ℝ}
    (hrow : ∀ r < 3*n^3, L ≤ logCell (n^3) j r ∧
      ∀ ρ ∈ ActualZeroOrdinate.cutoff H, (1/2:ℝ) ≤ Real.cos (ρ.im * logCell (n^3) j r))
    {ρ : ℂ} (hρ : ρ ∈ ActualZeroOrdinate.cutoff H) :
    Real.exp (|ρ.re - 1/2| * L) / 4 ≤ reflectedPrimeRowTrace H n j := by
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  let f := reflectedCentralMean (n^3) j.val
  have hl (w : ℂ) (hw : w ∈ ActualZeroOrdinate.cutoff H) :
      Real.exp (|w.re - 1/2| * L) / 4 ≤ f w :=
    aligned_mean_lower (m := n^3) (j := j.val) (by positivity) w
      (fun r hr => ⟨(hrow r hr).1, (hrow r hr).2 w hw⟩)
  have hf (w : ℂ) (hw : w ∈ ActualZeroOrdinate.cutoff H) : 0 ≤ f w :=
    (show 0 ≤ Real.exp (|w.re - 1/2| * L) / 4 by positivity).trans (hl w hw)
  have hmult : (1:ℝ) ≤ (zeroMult ρ:ℝ) := by
    exact_mod_cast (show 1 ≤ zeroMult ρ from multiplicity_pos hρ)
  calc
    _ ≤ f ρ := hl ρ hρ
    _ ≤ (zeroMult ρ:ℝ) * f ρ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hmult (hf ρ hρ)
    _ ≤ _ := Finset.single_le_sum (f := fun w => (zeroMult w:ℝ) * f w)
      (fun w hw => mul_nonneg (Nat.cast_nonneg _) (hf w hw)) hρ

private theorem centralCell_absolute_upper (H : ℝ) {n : ℕ} (j : Fin n) {r : ℕ} (hr : r < n^3)
    {ρ : ℂ} (hρ : ρ ∈ ActualZeroOrdinate.cutoff H) :
    |reflectedCentralCell (n^3) j r ρ| ≤ Real.exp (fixedPrefixDisplacement H * lastLog n) := by
  let d := ρ.re - 1/2
  let l := logCell (n^3) j (n^3+r)
  let t := fixedPrefixDisplacement H * lastLog n
  have hl : 0 ≤ l := by
    unfold l logCell
    apply Real.log_nonneg
    exact_mod_cast (orderedPrime _).property.one_lt.le
  have hv : |d * l| ≤ t := by
    rw [abs_mul, abs_of_nonneg hl]
    exact mul_le_mul (displacement_le_fixedPrefixDisplacement hρ)
      (row_le_lastLog j (r := n^3+r) (by omega)) hl (fixedPrefixDisplacement_nonneg H)
  have he : Real.cosh (d*l) ≤ Real.exp t := by
    have h₁ := Real.exp_le_exp.mpr (le_abs_self (d*l) |>.trans hv)
    have h₂ := Real.exp_le_exp.mpr ((neg_le_abs (d*l)).trans hv)
    rw [Real.cosh_eq]
    linarith
  change |Real.cosh (d*l) * Real.cos (ρ.im*l)| ≤ Real.exp t
  rw [abs_mul,abs_of_pos (Real.cosh_pos _)]
  calc
    _ ≤ Real.cosh (d*l) * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.cosh_pos _).le
    _ ≤ _ := by simpa using he

private theorem centralMean_absolute_upper (H : ℝ) {n : ℕ} (j : Fin n) {ρ : ℂ}
    (hρ : ρ ∈ ActualZeroOrdinate.cutoff H) :
    |reflectedCentralMean (n^3) j ρ| ≤ Real.exp (fixedPrefixDisplacement H * lastLog n) := by
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  let b := Real.exp (fixedPrefixDisplacement H * lastLog n)
  unfold reflectedCentralMean
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (n^3) : (0:ℝ) ≤ (n^3:ℕ))]
  apply (div_le_iff₀ (show (0:ℝ) < (n^3:ℕ) by positivity)).mpr
  calc
    _ ≤ ∑ r ∈ Finset.range (n^3), |reflectedCentralCell (n^3) j r ρ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ Finset.range (n^3), b := Finset.sum_le_sum fun r hr =>
      centralCell_absolute_upper H j (Finset.mem_range.mp hr) hρ
    _ = _ := by simp [b,mul_comm]

/-- The upper bound is uniform across every row, including phases of either sign. -/
theorem reflectedPrimeRowTrace_upper (H : ℝ) {n : ℕ} (j : Fin n) :
    |reflectedPrimeRowTrace H n j| ≤ (Ncount 0 H:ℝ) * Real.exp (fixedPrefixDisplacement H * lastLog n) := by
  let f := reflectedCentralMean (n^3) j.val
  let b := Real.exp (fixedPrefixDisplacement H * lastLog n)
  calc
    _ ≤ ∑ ρ ∈ ActualZeroOrdinate.cutoff H, |(zeroMult ρ:ℝ) * f ρ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ρ ∈ ActualZeroOrdinate.cutoff H, (zeroMult ρ:ℝ) * b := by
      apply Finset.sum_le_sum
      intro ρ hρ
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ zeroMult ρ)]
      exact mul_le_mul_of_nonneg_left (centralMean_absolute_upper H j hρ) (Nat.cast_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, ← realSum_one H]; simp only [realSum,mul_one,b]

/-- The common deterministic comparison for both a maximum and a row average.
The lower and upper constants may depend on the prefix, independently of n. -/
theorem log_growth_of_positive_exponential_bounds {f : ℕ → ℝ} {a b d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ᶠ n : ℕ in atTop, a * Real.exp (d * lastLog n) ≤ f n ∧ f n ≤ b * Real.exp (d * lastLog n)) :
    Tendsto (fun n => Real.log (f n) / lastLog n) atTop (𝓝 d) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    have hd : 0 < d-x := sub_pos.mpr hx
    filter_upwards [h, lastLog_tendsto_atTop.eventually_gt_atTop (-Real.log a / (d-x))] with n hn ht
    have hl := Real.log_le_log (mul_pos ha (Real.exp_pos _)) hn.1
    rw [Real.log_mul ha.ne' (Real.exp_ne_zero _), Real.log_exp] at hl
    apply (lt_div_iff₀ (lastLog_pos _)).mpr
    nlinarith only [hl,(div_lt_iff₀ hd).mp ht]
  · intro x hx
    have hd : 0 < x-d := sub_pos.mpr hx
    filter_upwards [h, lastLog_tendsto_atTop.eventually_gt_atTop (Real.log b / (x-d))] with n hn ht
    have hl := Real.log_le_log ((mul_pos ha (Real.exp_pos _)).trans_le hn.1) hn.2
    rw [Real.log_mul hb.ne' (Real.exp_ne_zero _), Real.log_exp] at hl
    apply (div_lt_iff₀ (lastLog_pos _)).mpr
    nlinarith only [hl,(div_lt_iff₀ hd).mp ht]

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
