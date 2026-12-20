import RiemannResearch.Analysis.FZEdgeHigh
import RiemannResearch.Analysis.FZCappedResonance
import RiemannResearch.Analysis.BandSpectral
import RiemannResearch.Analysis.BandGamma
import Mathlib.Tactic

/-!
# Covering a high interval with translates

The two halves of consecutive triangles add to one on every tile.
There is exactly one extra triangle in the upper bound. A sharp bound
on the modulated pair mean at small fixed radii would therefore suffice.
-/
noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ZeroOrdinate MontgomeryPrimeTrace MontgomeryPositiveGap

def falling (T R c : ℝ) :=
  ∫ x in c..c+R, (1-(x-c)/R) * foldedZeroPower T x

def rising (T R c : ℝ) :=
  ∫ x in c-R..c, (1+(x-c)/R) * foldedZeroPower T x

private theorem folded_pos {T : ℝ} (ht : 1 < T) (x : ℝ) : 0 ≤ foldedZeroPower T x := by
  rw [fold_power]
  exact div_nonneg (by positivity) (flatBandMass_pos ht).le

theorem triangle_split (T c : ℝ) {R : ℝ} (hr : 0 < R) :
    R * highTriangle T R c = rising T R c + falling T R c := by
  let f := fun u : ℝ => (1-|u|/R)*foldedZeroPower T (u+c)
  let g := fun x : ℝ => (1-|x-c|/R)*foldedZeroPower T x
  have hg : Continuous g := Continuous.mul (by fun_prop) (folded_continuous T)
  have hi : (∫ u in (-R)..R, f u) = ∫ x in c-R..c+R, g x := by
    simpa only [f,g,add_sub_cancel_right,neg_add_eq_sub,add_comm R c] using
      (intervalIntegral.integral_comp_add_right (a:=-R) (b:=R) g c)
  rw [highTriangle,← mul_assoc,mul_one_div,div_self hr.ne',one_mul]
  change (∫ u in (-R)..R, f u) = _
  rw [hi,← intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (c-R) c) (hg.intervalIntegrable c (c+R))]
  unfold rising falling
  congr 1
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith : c-R ≤ c)] at hx
    simp only [g,abs_of_nonpos (sub_nonpos.mpr hx.2),neg_div,sub_neg_eq_add]
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith : c ≤ c+R)] at hx
    simp only [g,abs_of_nonneg (sub_nonneg.mpr hx.1)]

theorem tile_exact (T c : ℝ) {R : ℝ} (hr : 0 < R) :
    (∫ x in c..c + R, foldedZeroPower T x) = falling T R c + rising T R (c + R) := by
  have hi : Continuous (fun x => (1-(x-c)/R)*foldedZeroPower T x) :=
    Continuous.mul (by fun_prop) (folded_continuous T)
  have hj : Continuous (fun x => (1+(x-(c+R))/R)*foldedZeroPower T x) :=
    Continuous.mul (by fun_prop) (folded_continuous T)
  rw [falling,rising,add_sub_cancel_right,← intervalIntegral.integral_add
    (hi.intervalIntegrable c (c+R)) (hj.intervalIntegrable c (c+R))]
  apply intervalIntegral.integral_congr
  intro x _
  field_simp
  ring

theorem tile_bound {R T a M : ℝ} (hr : 0 < R) (ht : 1 < T) (n : ℕ)
    (h : ∀ k : ℕ, k ≤ n → highTriangle T R (a + k * R) ≤ M) :
    (∫ x in a..a + n * R, foldedZeroPower T x) ≤ (n + 1:ℝ) * (R * M) := by
  have aux (m : ℕ) (hm : m ≤ n) :
      (∫ x in a..a+m*R, foldedZeroPower T x) + falling T R (a+m*R) ≤
        (m+1:ℝ)*(R*M) := by
    induction m with
    | zero =>
      have hz : 0 ≤ rising T R a := by
        apply intervalIntegral.integral_nonneg (by linarith)
        intro x hx
        have hrx : -1 ≤ (x-a)/R := (le_div_iff₀ hr).mpr (by linarith [hx.1])
        exact mul_nonneg (by linarith only [hrx] : 0 ≤ 1+(x-a)/R) (folded_pos ht _)
      have hp := mul_le_mul_of_nonneg_left (h 0 hm) hr.le
      simp only [Nat.cast_zero,zero_mul,add_zero,triangle_split _ _ hr] at hp
      simpa using (show falling T R a ≤ R*M by linarith only [hp,hz])
    | succ m ih =>
      have hi := ih (Nat.le_of_succ_le hm)
      have hp := mul_le_mul_of_nonneg_left (h (m+1) hm) hr.le
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc,triangle_split _ _ hr] at hp
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,
        ← intervalIntegral.integral_add_adjacent_intervals
          ((folded_continuous T).intervalIntegrable a (a+m*R))
          ((folded_continuous T).intervalIntegrable (a+m*R) (a+m*R+R)),tile_exact _ _ hr]
      linarith only [hi,hp]
  have hz : 0 ≤ falling T R (a+n*R) := by
    apply intervalIntegral.integral_nonneg (by linarith)
    intro x hx
    exact mul_nonneg (sub_nonneg.mpr ((div_le_one hr).mpr (by linarith [hx.2])))
      (folded_pos ht _)
  exact (le_add_of_nonneg_right hz).trans (aux n le_rfl)

/-- This estimate is uniform even when the starting frequency or number
of tiles varies with height. The radius is fixed before taking the limit. -/
theorem high_tiles_of_RH (hRH : RiemannHypothesis) {R ε : ℝ}
    (hr : 0 < R) (hr' : R ≤ 1) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ (a : ℝ) (n : ℕ),
      (∫ x in a..a + n * R, foldedZeroPower T x) ≤ (n + 1:ℝ) * (2 * (1 + R ^ 2 / 3) + ε) := by
  filter_upwards [translated_upper hRH hr hr' (div_pos he hr),
    eventually_gt_atTop (1:ℝ)] with T h ht
  intro a n
  refine (tile_bound (a:=a) hr ht n (fun _ _ => h _)).trans_eq ?_
  congr 1
  field_simp

/-- This condition keeps the sign of each pair contribution. -/
def ShiftedPairUpper : Prop :=
  ∀ R : ℝ, 0 < R → R < 1 → ∀ c : ℝ, 1 ≤ c → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ T : ℝ in atTop, shiftedPairs T R c ≤ 1+δ

theorem high_of_shifted (h : ShiftedPairUpper) : HighZeroPowerUpper := by
  intro B _ a b ha hab _ ε he
  have hd := sub_pos.mpr hab
  have ht : Tendsto (fun n : ℕ => (b-a)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  obtain ⟨n,hn,hr',hr''⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((ht.eventually_lt_const zero_lt_one).and
    (ht.eventually_lt_const (by positivity : (0:ℝ) < ε/4)))).exists
  let R := (b-a)/(n:ℝ)
  have hr : 0 < R := by unfold R; positivity
  have hnr : (n:ℝ)*R = b-a := mul_div_cancel₀ _ (by positivity)
  have heq : a+n*R = b := by rw [hnr]; ring
  let δ := ε/(4*(b-a+1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hs (k : ℕ) : ∀ᶠ T : ℝ in atTop, highTriangle T R (a+k*R) ≤ 2*(1+δ) := by
    filter_upwards [h R hr hr' (a+k*R) (by linarith [show 0 ≤ (k:ℝ)*R by positivity])
      δ hδ] with T hT
    rw [highTriangle_exact _ _ hr]
    exact mul_le_mul_of_nonneg_left hT (by norm_num)
  have hall (m : ℕ) : ∀ᶠ T : ℝ in atTop,
      ∀ k : ℕ, k ≤ m → highTriangle T R (a+k*R) ≤ 2*(1+δ) := by
    induction m with
    | zero =>
      filter_upwards [hs 0] with T hT k hk
      exact (Nat.eq_zero_of_le_zero hk).symm ▸ hT
    | succ m ih =>
      filter_upwards [ih,hs (m+1)] with T hi hj k hk
      rcases Nat.eq_or_lt_of_le hk with h'|h'
      · exact h'.symm ▸ hj
      exact hi k (Nat.le_of_lt_succ h')
  filter_upwards [hall n,eventually_gt_atTop (1:ℝ)] with T hall' hT
  have hh := tile_bound (a:=a) hr hT n hall'
  rw [heq,← mul_assoc,add_mul,one_mul,hnr] at hh
  rw [initialSpectralAtom,if_neg (by linarith : a ≠ 0),intervalIntegral.integral_const,
    smul_eq_mul,zero_add]
  have hδ' : δ*(4*(b-a+1)) = ε := div_mul_cancel₀ _ (by positivity)
  have hx : R < ε/4 := hr''
  have hy : R < 1 := hr'
  linarith only [hh,hx,hδ',mul_le_mul_of_nonneg_right hy.le hδ.le]

/-- info: 'RiemannResearch.Analysis.AnnularPairs.tile_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tile_bound

/-- info: 'RiemannResearch.Analysis.AnnularPairs.high_tiles_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms high_tiles_of_RH

/-- info: 'RiemannResearch.Analysis.AnnularPairs.high_of_shifted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms high_of_shifted

end RiemannResearch.Analysis.AnnularPairs
