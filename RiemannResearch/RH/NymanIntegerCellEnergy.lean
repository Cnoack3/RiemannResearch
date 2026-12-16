import RiemannResearch.RH.NymanRationalJumpCost
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# All integer cells of a rational Nyman trial

Source: user-provided argument and the all-integer calculation in
`LEGAL_TAIL_CAPACITY_CLOSURE_UPDATE_20261127.md`. The first cell is
one-sided. All later cells are paired before summing over the half-line.
-/

noncomputable section
open Set MeasureTheory
namespace RiemannResearch.RH.Burnol.ContinuousNyman

variable {ι : Type*} (S : Finset ι) (b d : ι → ℕ) (c : ι → ℂ)

/-- The actual parameter-weighted slope, with no constraint on the coefficients. -/
def rationalSlope : ℂ := ∑ i ∈ S, c i * (((b i : ℝ) / d i : ℝ) : ℂ)

/-- Negative of the integer jump. Grouping by denominator is implicit. -/
def jumpDefect (A : ℂ) (k : ℕ) : ℂ := A - ∑ i ∈ S, if d i ∣ k then c i else 0

private theorem exact_cell (R : ℝ → ℂ) {l h : ℝ} (hl : 0 < l) (hh : 0 < h)
    {z : ℂ} (he : ∀ u ∈ Ioo l (l + h), R u = z) :
    (∫ u in Ioo l (l + h), ‖R u‖ ^ 2 / u ^ 2) = ‖z‖ ^ 2 / (l * (l + h) / h) := by
  calc
    _ = ∫ u in Ioo l (l + h), ‖z‖ ^ 2 * (1 / u ^ 2) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro u hu
      change ‖R u‖ ^ 2 / u ^ 2 = _
      rw [he u hu]
      ring
    _ = _ := by
      rw [integral_const_mul, ← integral_Icc_eq_integral_Ioo]
      have hv := Zeta23.MV.Adm.integral_inv_sq_Icc (a := l) (b := l + h) (c := 0)
        (by linarith) (Or.inl hl)
      simp only [sub_zero] at hv
      simp only [one_div] at hv ⊢
      rw [hv]
      field_simp
      <;> ring

private theorem two_weights (z w : ℂ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ‖z - w‖ ^ 2 / (u + v) ≤ ‖z‖ ^ 2 / u + ‖w‖ ^ 2 / v := by
  apply (div_le_iff₀ (by positivity)).2
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le z w) 2).trans ?_
  field_simp
  nlinarith only [sq_nonneg (v * ‖z‖ - u * ‖w‖)]

/-- The countable physical energy bound, including convergence. Index n represents k=n + 2.
The integral on the complementary set and the two-cell Cauchy remainders are nonnegative. -/
theorem integer_cell_energy {h : ℝ} (hh : 0 < h) (hh2 : h ≤ 1 / 2)
    (hb : ∀ i ∈ S, 0 < b i) (hp : ∀ i ∈ S, b i < d i)
    (hc : ∀ i ∈ S, (d i).Coprime (b i)) (hs : ∀ i ∈ S, (b i : ℝ) * h ≤ 1) :
    let A := rationalSlope S b d c
    let t := fun n : ℕ => ‖jumpDefect S d c A (n + 2)‖ ^ 2 / ((↑(n + 2 : ℕ) : ℝ) ^ 2)
    Summable t ∧ h * (‖1 - A‖ ^ 2 / (1 + h) + (∑' n, t n) / 2) ≤
      ‖unitVector - ∑ i ∈ S, c i • generator ((b i : ℝ) / d i)‖ ^ 2 := by
  intro A t
  let a := fun i => (b i : ℝ) / d i
  let R := reciprocalResidual S a c
  let f := fun u : ℝ => ‖R u‖ ^ 2 / u ^ 2
  let E := ‖unitVector - ∑ i ∈ S, c i • generator (a i)‖ ^ 2
  let I := Ioo (1:ℝ) (1 + h)
  let K (n : ℕ) : ℝ := ↑(n + 2 : ℕ)
  let L (n : ℕ) := Ioo (K n - h) (K n)
  let U (n : ℕ) := Ioo (K n) (K n + h)
  let J (n : ℕ) := L n ∪ U n
  have k2 (n) : 2 ≤ K n := by dsimp [K]; exact_mod_cast (by omega : 2 ≤ n + 2)
  have kd (i) (hi : i ∈ S) := (hb i hi).trans (hp i hi)
  have small {v : ℝ} (hv : v < h) (i) (hi : i ∈ S) : (b i : ℝ) * v < 1 :=
    (mul_lt_mul_of_pos_left hv (by exact_mod_cast hb i hi)).trans_le (hs i hi)
  have half : 0 < h / 2 := by linarith
  have half' : h / 2 < 1 := by linarith
  have edges (k : ℕ) {u : ℝ} (hu : 0 < u) (hu' : u < h) :
      R (k + u) = R (k + h / 2) ∧ R (k - u) = R (k - h / 2) :=
    rational_residual_edge_const S b d c k hu half (by linarith) half' hb kd
      (small hu') (small (by linarith))
  have base : R (1 + h / 2) = 1 - A := by
    have hf : ⌊1 + h / 2⌋ = 1 := Int.floor_eq_iff.mpr (by norm_num; constructor <;> linarith)
    unfold R reciprocalResidual
    rw [hf]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hdi : 0 < (d i : ℝ) := by exact_mod_cast kd i hi
    have hz : ⌊a i * (1 + h / 2)⌋ = 0 := by
      apply Int.floor_eq_zero_iff.mpr
      have hbi : 0 < (b i : ℝ) := by exact_mod_cast hb i hi
      dsimp [a]
      constructor
      · positivity
      rw [div_mul_eq_mul_div]
      apply (div_lt_one hdi).2
      have hbi' : (b i : ℝ) + 1 ≤ d i := by exact_mod_cast hp i hi
      linarith [small (v := h / 2) (by linarith) i hi]
    change c i * ((a i * ((1 : ℤ) : ℝ) - ⌊a i * (1 + h / 2)⌋ : ℝ) : ℂ) = _
    rw [hz]
    simp [a]
  have reg : IntegrableOn f (Ici 1) := (reciprocalTrial_full_integral S a c).2
  have full : E = ∫ u in Ici 1, f u := by
    unfold E
    rw [finiteTrialResidual_norm_sq_eq_integral]
    change (∫ t in Ioc (0:ℝ) 1, _) = _
    unfold trialResidualFunction
    exact (reciprocalTrial_full_integral S a c).1
  have baseMass : (∫ u in I, f u) = h * (‖1 - A‖ ^ 2 / (1 + h)) := by
    have he (u : ℝ) (hu : u ∈ I) : R u = 1 - A := by
      have g := (edges 1 (u := u - 1) (by linarith [hu.1]) (by linarith [hu.2])).1
      rw [Nat.cast_one, show 1 + (u - 1) = u by ring] at g
      exact g.trans base
    rw [show (∫ u in I, f u) = _ from exact_cell R zero_lt_one hh he]
    field_simp
    <;> ring
  have bounds {n : ℕ} {u : ℝ} (hu : u ∈ J n) : K n - h < u ∧ u < K n + h := by
    rcases hu with hu | hu <;> constructor <;> linarith [hu.1, hu.2]
  have sub (n) : J n ⊆ Ici 1 := fun u hu => show 1 ≤ u by linarith [(bounds hu).1, k2 n]
  have jm (n) : MeasurableSet (J n) := measurableSet_Ioo.union measurableSet_Ioo
  have dis : Pairwise (fun i j => Disjoint (J i) (J j)) := by
    have aux {i j : ℕ} (hij : i < j) : Disjoint (J i) (J j) := by
      have gap : K i + 1 ≤ K j := by dsimp [K]; exact_mod_cast (by omega : i + 2 + 1 ≤ j + 2)
      apply Set.disjoint_left.mpr
      intro u hi hj
      linarith [(bounds hi).2, (bounds hj).1]
    intro i j hij
    exact (lt_or_gt_of_ne hij).elim aux (fun hji => (aux hji).symm)
  have pair (n : ℕ) : h / 2 * t n ≤ ∫ u in J n, f u := by
    have hK : 0 < K n := by linarith [k2 n]
    have hl : 0 < K n - h := by linarith [k2 n]
    have regJ := reg.mono_set (sub n)
    have hdis : Disjoint (L n) (U n) := Set.disjoint_left.mpr fun _ hl hu => not_lt_of_ge hl.2.le hu.1
    have lm : (∫ u in L n, f u) = ‖R (K n - h / 2)‖ ^ 2 / ((K n - h) * K n / h) := by
      have hL : L n = Ioo (K n - h) (K n - h + h) := by simp [L]
      rw [hL]
      have he (u : ℝ) (hu : u ∈ Ioo (K n - h) (K n - h + h)) : R u = R (K n - h / 2) := by
        have g := (edges (n + 2) (u := K n - u) (by linarith [hu.2]) (by linarith [hu.1])).2
        change R (K n - (K n - u)) = _ at g
        rwa [sub_sub_cancel] at g
      rw [show (∫ u in Ioo (K n - h) (K n - h + h), f u) = _ from exact_cell R hl hh he, sub_add_cancel]
    have um : (∫ u in U n, f u) = ‖R (K n + h / 2)‖ ^ 2 / (K n * (K n + h) / h) := by
      apply exact_cell R hK hh
      intro u hu
      have g := (edges (n + 2) (u := u - K n) (by linarith [hu.1]) (by linarith [hu.2])).1
      change R (K n + (u - K n)) = _ at g
      rwa [show K n + (u - K n)=u by ring] at g
    have hj : R (K n + h / 2) - R (K n - h / 2) =
        (∑ i ∈ S, if d i ∣ n + 2 then c i else 0) - A :=
      rational_residual_jump S b d c (n + 2) half half' hb kd hc (small (by linarith))
    have eq : R (K n - h / 2) - R (K n + h / 2) = jumpDefect S d c A (n + 2) := by
      rw [← neg_sub, hj, neg_sub]
      rfl
    unfold J
    rw [setIntegral_union hdis measurableSet_Ioo (regJ.mono_set Set.subset_union_left)
      (regJ.mono_set Set.subset_union_right), lm, um]
    refine le_trans (le_of_eq ?_) (two_weights _ _ (by positivity) (by positivity))
    rw [eq, show (K n - h) * K n / h + K n * (K n + h) / h = 2 * (K n) ^ 2 / h by ring]
    change h / 2 * (‖_‖ ^ 2 / (K n) ^ 2) = _
    field_simp
    <;> ring
  let V := ⋃ n, J n
  have vsub : V ⊆ Ici 1 := iUnion_subset sub
  have isub : I ⊆ Ici (1:ℝ) := fun _ hu => hu.1.le
  have hdis : Disjoint I V := by
    apply Set.disjoint_left.mpr
    intro u hu hv
    obtain ⟨n, hn⟩ := mem_iUnion.mp hv
    linarith [hu.2, (bounds hn).1, k2 n]
  have whole : (∫ u in I ∪ V, f u) ≤ E := by
    rw [full]
    exact setIntegral_mono_set reg (ae_of_all _ (fun u => div_nonneg (sq_nonneg _) (sq_nonneg _)))
      (ae_of_all _ (union_subset isub vsub))
  rw [setIntegral_union hdis (MeasurableSet.iUnion jm) (reg.mono_set isub)
    (reg.mono_set vsub), baseMass] at whole
  have total := hasSum_integral_iUnion jm dis (reg.mono_set vsub)
  have st : Summable t := by
    have hst : Summable (fun n => h / 2 * t n) :=
      Summable.of_nonneg_of_le (fun n => by dsimp [t]; positivity) pair total.summable
    simpa only [← mul_assoc, inv_mul_cancel₀ half.ne', one_mul] using hst.mul_left (h / 2)⁻¹
  refine ⟨st, ?_⟩
  have ht : h / 2 * (∑' n, t n) ≤ ∫ u in V, f u := hasSum_le pair (st.hasSum.mul_left _) total
  change _ ≤ E
  linarith only [ht, whole]

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.integer_cell_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integer_cell_energy

end RiemannResearch.RH.Burnol.ContinuousNyman
