import RiemannResearch.Analysis.CertifiedAnchorStopLoss
import RiemannResearch.Analysis.TruncatedPrimeCountingWindow
import RiemannResearch.Analysis.XiEvenGridZeroWindow
import RiemannResearch.Analysis.XiFirstOrdinateCertificate
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

/-!
# Exact exclusion of occurrences, pairs and triples in a signed contour window

Only the right vertical prime series is truncated at two. Both horizontal
edges and the left vertical edge remain in the reading. The open left and
closed right endpoints of the physical window are retained. The two-strike
payoff removes the continuous truncation error by using the integrality of
the full count. The finite-height examples use the existing signed xi
certificate in `XiEvenGridZeroWindow`.
-/

noncomputable section
open Zeta23
namespace RiemannResearch.Analysis.ContourWindowExclusion
open ActualZeroOrdinate PrimeCountingWindow AnchoredPrimeStopLoss

/-- Cutoff-two signed reading of the physical window (a,b]. -/
def reading (a b : ℝ) : ℝ := truncatedPrefix 2 1 b - truncatedPrefix 2 1 a

/-- A two-strike payoff testing for more than k occurrence labels. -/
def test (k : ℕ) (a b : ℝ) : ℝ := spread (reading a b - k)

theorem reading_eq {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    reading a b = (Ncount a b : ℝ) + (prefixCorrection 2 a b).re :=
  truncatedPrefix_sub_eq_window (by decide) zero_lt_one
    ActualZeroReciprocalConstant.cutoff_one_empty ha hab

theorem reading_error {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    |reading a b - (Ncount a b : ℝ)| ≤ 1 / (2 * Real.pi) := by
  simpa [reading, mul_comm] using (truncatedPrefix_window_error (X := 2) (by decide)
    zero_lt_one ActualZeroReciprocalConstant.cutoff_one_empty ha hab)

theorem spread_count {x : ℝ} {n : ℕ} (he : |x - (n : ℝ)| ≤ 1 / 3) (k : ℕ) :
    spread (x - k) = if k < n then 1 else 0 := by
  rcases abs_le.mp he with ⟨hl,hu⟩
  by_cases hn : k < n
  · rw [if_pos hn]
    have h : (k : ℝ) + 1 ≤ n := by exact_mod_cast (show k + 1 ≤ n by omega)
    exact spread_plateaus.2 (by linarith)
  · rw [if_neg hn]
    have h : (n : ℝ) ≤ k := by exact_mod_cast (le_of_not_gt hn)
    exact spread_plateaus.1 (by linarith)

/-- An independently certified evaluation error of 1/6 is still allowed. -/
theorem test_of_enclosure {a b x : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hx : |x - reading a b| ≤ 1 / 6) (k : ℕ) :
    spread (x - k) = if k < Ncount a b then 1 else 0 := by
  apply spread_count
  have hp : 1 / (2 * Real.pi) ≤ (1:ℝ)/6 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_three])
  have he := (reading_error ha hab).trans hp
  calc
    |x - (Ncount a b : ℝ)| ≤ |x - reading a b| + |reading a b - (Ncount a b : ℝ)| :=
      abs_sub_le _ _ _
    _ ≤ 1/3 := by linarith

theorem test_eq {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (k : ℕ) :
    test k a b = if k < Ncount a b then 1 else 0 :=
  test_of_enclosure ha hab (by simp) k

/-- Zero output rules out every unordered tuple of k+1 distinct occurrence labels. -/
theorem test_zero_iff_choose_zero {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (k : ℕ) :
    test k a b = 0 ↔ (Ncount a b).choose (k+1) = 0 := by
  rw [test_eq ha hab]
  by_cases hn : k < Ncount a b
  · rw [if_pos hn]
    have h := Nat.choose_pos (show k+1 ≤ Ncount a b by omega)
    simp [Nat.ne_of_gt h]
  · rw [if_neg hn, Nat.choose_eq_zero_of_lt (show Ncount a b < k+1 by omega)]
    simp

/-- If the pair test vanishes, each actual zero in the window is simple and
critical, since an off-line zero would have a distinct reflected companion. -/
theorem simple_critical_of_pair_test_zero {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hp : test 1 a b = 0) {ρ : ℂ} (hz : IsNontrivialZero ρ)
    (hl : a < ρ.im) (hu : ρ.im ≤ b) : zeroMult ρ = 1 ∧ ρ.re = 1/2 := by
  classical
  let s := (zerosIn_finite a b).toFinset
  have hm (z : ℂ) : z ∈ s ↔ IsNontrivialZero z ∧ a < z.im ∧ z.im ≤ b := by
    simp [s, zerosIn]
  have hs : Ncount a b = ∑ z ∈ s, zeroMult z := by
    rw [Ncount, finsum_mem_eq_finite_toFinset_sum _ (zerosIn_finite a b)]
  have hN : Ncount a b ≤ 1 := by
    by_contra! h
    rw [test_eq ha hab, if_pos h] at hp
    norm_num at hp
  have hρ := (hm ρ).mpr ⟨hz,hl,hu⟩
  have hsum := Finset.single_le_sum (f := zeroMult) (fun _ _ => Nat.zero_le _) hρ
  have hpos := zetaSeam.one_le_mult ρ hz
  constructor
  · omega
  · by_contra hne
    have hne' : Zeta23.reflect ρ ≠ ρ := by
      intro he
      have hr := congrArg Complex.re he
      rw [Zeta23.reflect_re] at hr
      exact hne (by linarith)
    have hrz := zetaSeam.reflect_zero ρ hz
    have hmem : Zeta23.reflect ρ ∈ s := (hm _).mpr ⟨hrz,
      by simpa only [Zeta23.reflect_im] using hl,
      by simpa only [Zeta23.reflect_im] using hu⟩
    have hrpos := zetaSeam.one_le_mult _ hrz
    have hsmall := Finset.single_le_sum (f := zeroMult) (fun _ _ => Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨hne',hmem⟩ : Zeta23.reflect ρ ∈ s.erase ρ)
    have hadd := Finset.sum_erase_add s zeroMult hρ
    omega

private theorem prefix_brackets :
    Ncount 0 (351/25) = 0 ∧ Ncount 0 (73/5) = 1 := by
  classical
  have hsmall : cutoff (351/25) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hz', hp, hb⟩ := mem_cutoff.mp hz
    have h15 : z ∈ cutoff 15 := mem_cutoff.mpr ⟨hz', hp, hb.trans (by norm_num)⟩
    exact (not_lt_of_ge hb) (XiEvenGridZeroWindow.first_ordinate_bracket h15).1
  have hsame : cutoff (73/5) = cutoff 15 := by
    ext z
    constructor
    · intro hz
      obtain ⟨hz', hp, hb⟩ := mem_cutoff.mp hz
      exact mem_cutoff.mpr ⟨hz', hp, hb.trans (by norm_num)⟩
    · intro hz
      exact mem_cutoff.mpr ⟨(mem_cutoff.mp hz).1, (mem_cutoff.mp hz).2.1,
        (XiEvenGridZeroWindow.first_ordinate_bracket hz).2.le⟩
  constructor
  · simp [count_eq_sum, hsmall]
  · rw [count_eq_sum, hsame, ← count_eq_sum,
      XiFirstOrdinateCertificate.count_through_fifteen_eq_one]

/-- A nonempty singleton window, two explicit empty windows, a pair exclusion
above 15 and a triple exclusion on the entire low range. -/
theorem finite_window_exclusions :
    test 0 1 (351/25) = 0 ∧
    test 0 (351/25) (73/5) = 1 ∧ test 1 (351/25) (73/5) = 0 ∧
    test 0 (73/5) 15 = 0 ∧ test 1 15 (1007/50) = 0 ∧ test 2 1 (1007/50) = 0 := by
  have h1 : Ncount 0 1 = 0 := by simp [count_eq_sum, ActualZeroReciprocalConstant.cutoff_one_empty]
  obtain ⟨hl, hu⟩ := prefix_brackets
  have h15 := XiFirstOrdinateCertificate.count_through_fifteen_eq_one
  have h20 := XiEvenGridZeroWindow.count_le_two_through_1007_div_50
  have hA := Ncount_add (a:=0) (b:=1) (c:=351/25) (by norm_num) (by norm_num)
  have hB := Ncount_add (a:=0) (b:=351/25) (c:=73/5) (by norm_num) (by norm_num)
  have hC := Ncount_add (a:=0) (b:=73/5) (c:=15) (by norm_num) (by norm_num)
  have hD := Ncount_add (a:=0) (b:=15) (c:=1007/50) (by norm_num) (by norm_num)
  have hE := Ncount_add (a:=0) (b:=1) (c:=1007/50) (by norm_num) (by norm_num)
  simp only [test_eq (by norm_num : (1:ℝ) ≤ 1) (by norm_num : (1:ℝ) ≤ 351/25),
    test_eq (by norm_num : (1:ℝ) ≤ 351/25) (by norm_num : (351:ℝ)/25 ≤ 73/5),
    test_eq (by norm_num : (1:ℝ) ≤ 73/5) (by norm_num : (73:ℝ)/5 ≤ 15),
    test_eq (by norm_num : (1:ℝ) ≤ 15) (by norm_num : (15:ℝ) ≤ 1007/50),
    test_eq (by norm_num : (1:ℝ) ≤ 1) (by norm_num : (1:ℝ) ≤ 1007/50)]
  repeat' first | constructor | (rw [if_pos (by omega)]) | (rw [if_neg (by omega)])

#print axioms test_zero_iff_choose_zero
#print axioms simple_critical_of_pair_test_zero
#print axioms finite_window_exclusions

end RiemannResearch.Analysis.ContourWindowExclusion
