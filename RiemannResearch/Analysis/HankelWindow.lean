import RiemannResearch.Analysis.CompanionPoisson
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.CompanionLower
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# From real xi readings to the localized Hankel moments

Source: user-provided SquarefreeXiMoments, pp. 1–2. Repeated divided differences of the real logarithmic derivative recover
the same moments. A continuous ramp includes a zero at the upper endpoint.
The definitions of reading, moment and localMoment use no zero locations.
-/

noncomputable section
open Filter Zeta23 LiCriterion
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.HankelWindow
open CompanionPoisson ActualZeroOrdinate CompanionEndpoint

def point (y : ℝ) := 1 / (9/4 + y^2)

theorem point_pos (y : ℝ) : 0 < point y := by unfold point; positivity

theorem point_le (y : ℝ) : point y ≤ 1 := by
  rw [point, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg y]

def reading : ℕ → ℝ → ℝ
  | 0, u => full (Real.sqrt (9/4 + u)) / (2 * (9/4 + u))
  | k+1, u => (limUnder (𝓝[>] (0 : ℝ)) (reading k) - reading k u) / u

def moment (k : ℕ) := limUnder (𝓝[>] (0 : ℝ)) (reading k)

def atom (z : NontrivialZero) : ℝ :=
  if 0 < z.val.im then (zeroMult z.val : ℝ) * point z.val.im else 0

theorem atom_nonneg (z : NontrivialZero) : 0 ≤ atom z := by
  unfold atom
  split
  · exact mul_nonneg (by positivity) (point_pos _).le
  · exact le_rfl

private theorem resolvent (rh : RiemannHypothesis) {u : ℝ} (hu : 0 ≤ u) :
    HasSum (fun z : NontrivialZero => atom z / (1 + u * point z.val.im))
      (reading 0 u) := by
  let q := Real.sqrt (9/4 + u)
  have hq2 : q^2 = 9/4 + u := Real.sq_sqrt (by positivity)
  have hq : 1/2 ≤ q := by nlinarith [show 0 ≤ q from Real.sqrt_nonneg _]
  have h := posPart_sum (full_sum rh hq) (fun z => by
    simp only [bar_mult, pulse, bar_im, neg_sq])
  rw [reading, ← div_div]
  refine (h.div_const (9/4 + u)).congr_fun ?_
  intro z
  by_cases hy : 0 < z.val.im
  · simp only [atom, CompanionEndpoint.posPart, if_pos hy, pulse, hq2, point]
    have h₁ : 0 < (9 : ℝ)/4 + u := by positivity
    have h₂ : 0 < (9 : ℝ)/4 + z.val.im^2 := by positivity
    have h₃ : 0 < (9 : ℝ)/4 + u + z.val.im^2 := by positivity
    have hc : 1 + u * (1 / ((9 : ℝ)/4 + z.val.im^2)) =
        (9/4 + u + z.val.im^2) / (9/4 + z.val.im^2) := by
      field_simp
      ring
    rw [hc]
    field_simp
  · simp [atom, CompanionEndpoint.posPart, hy]

theorem summable_atom (rh : RiemannHypothesis) : Summable atom := by
  simpa using (resolvent rh (u:=0) le_rfl).summable

def term (k : ℕ) (z : NontrivialZero) := atom z * point z.val.im ^ k

theorem term_sum (rh : RiemannHypothesis) (k : ℕ) : Summable (term k) :=
  Summable.of_nonneg_of_le
    (fun z => mul_nonneg (atom_nonneg z) (pow_nonneg (point_pos _).le _))
    (fun z => mul_le_of_le_one_right (atom_nonneg z)
      (pow_le_one₀ (point_pos _).le (point_le _))) (summable_atom rh)

private theorem read_limit (rh : RiemannHypothesis) (k : ℕ)
    (h : ∀ u : ℝ, 0 < u → HasSum
      (fun z : NontrivialZero => term k z / (1 + u * point z.val.im)) (reading k u)) :
    HasSum (term k) (moment k) := by
  have ht : Tendsto (fun u : ℝ => ∑' z : NontrivialZero,
      term k z / (1 + u * point z.val.im)) (𝓝[>] 0) (𝓝 (∑' z, term k z)) := by
    apply tendsto_tsum_of_dominated_convergence (term_sum rh k)
    · intro z
      have hh : Tendsto (fun u : ℝ => term k z / (1 + u * point z.val.im))
          (𝓝[>] 0) (𝓝 (term k z / (1 + 0 * point z.val.im))) :=
        (continuousAt_const.div (continuousAt_const.add
          (continuousAt_id.mul continuousAt_const)) (by simp)).continuousWithinAt
      simpa using hh
    · filter_upwards [self_mem_nhdsWithin] with u hu z
      change 0 < u at hu
      have hz : 0 ≤ term k z := mul_nonneg (atom_nonneg _) (pow_nonneg (point_pos _).le _)
      have hd : 1 ≤ 1 + u * point z.val.im := le_add_of_nonneg_right
        (mul_nonneg hu.le (point_pos _).le)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hz (by linarith))]
      exact div_le_self hz hd
  have he : Tendsto (reading k) (𝓝[>] 0) (𝓝 (∑' z, term k z)) := by
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (h u hu).tsum_eq
  rw [moment, he.limUnder_eq]
  exact (term_sum rh k).hasSum

theorem reading_sum (rh : RiemannHypothesis) (k : ℕ) :
    ∀ u : ℝ, 0 < u → HasSum (fun z : NontrivialZero =>
      term k z / (1 + u * point z.val.im)) (reading k u) := by
  induction k with
  | zero =>
    intro u hu
    simpa only [term, pow_zero, mul_one] using resolvent rh hu.le
  | succ k ih =>
    intro u hu
    rw [reading]
    refine (((read_limit rh k ih).sub (ih u hu)).div_const u).congr_fun ?_
    intro z
    have hd : 0 < 1 + u * point z.val.im :=
      add_pos_of_pos_of_nonneg one_pos (mul_nonneg hu.le (point_pos _).le)
    have eq : (term k z - term k z / (1 + u * point z.val.im)) / u =
        term (k+1) z / (1 + u * point z.val.im) := by
      rw [div_eq_div_iff hu.ne' hd.ne', sub_mul, div_mul_cancel₀ _ hd.ne']
      simp only [term, pow_succ]
      ring
    exact eq.symm

theorem moment_sum (rh : RiemannHypothesis) (k : ℕ) :
    HasSum (term k) (moment k) :=
  read_limit rh k (reading_sum rh k)

/-- Apply the positive moment functional to a polynomial. -/
def applyMom (b : ℕ → ℝ) (p : Polynomial ℝ) :=
  ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * b i

theorem applyMom_sum (rh : RiemannHypothesis) (p : Polynomial ℝ) :
    HasSum (fun z : NontrivialZero => atom z * p.eval (point z.val.im))
      (applyMom moment p) := by
  unfold applyMom
  have h := hasSum_sum (f := fun i z => p.coeff i * term i z) (s := Finset.range (p.natDegree + 1))
    (fun i _ => (moment_sum rh i).mul_left (p.coeff i))
  refine h.congr_fun ?_
  intro z
  rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
  exact Finset.sum_congr rfl (by intros; unfold term; ring)

/-- The ramp is 1 at the boundary. Dividing by max b x removes the
extra x in the base measure on the selected side. -/
def gate (T : ℝ) (k n : ℕ) (x : ℝ) :=
  max 0 (min 1 (1 + (n : ℝ) * (x - point T))) * x^k / max (point T) x

private theorem near (T : ℝ) (k n : ℕ) :
    ∃ p : Polynomial ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |p.eval x - gate T k n x| < 1 / ((n:ℝ) + 1) := by
  apply exists_polynomial_near_of_continuousOn
  · unfold gate
    exact (Continuous.div (by fun_prop) (by fun_prop)
      (fun x => (lt_of_lt_of_le (point_pos T) (le_max_left _ x)).ne')).continuousOn
  · positivity

def approx (T : ℝ) (k n : ℕ) := (near T k n).choose

def localMoment (b : ℕ → ℝ) (T : ℝ) (k : ℕ) :=
  limUnder atTop (fun n => applyMom b (approx T k n))

private theorem approx_limit (T : ℝ) (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n => (approx T k n).eval x) atTop
      (𝓝 (if point T ≤ x then x^k / x else 0)) := by
  have h : Tendsto (fun n => gate T k n x) atTop
      (𝓝 (if point T ≤ x then x^k / x else 0)) := by
    apply tendsto_const_nhds.congr'
    by_cases ht : point T ≤ x
    · filter_upwards with n
      have h1 := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sub_nonneg.mpr ht)
      simp [gate, ht, min_eq_left (le_add_of_nonneg_right h1)]
    · have hd : 0 < point T - x := sub_pos.mpr (lt_of_not_ge ht)
      obtain ⟨m,hm⟩ := exists_nat_gt (1/(point T - x))
      filter_upwards [eventually_ge_atTop m] with n hn
      have h1 := (div_lt_iff₀ hd).mp (hm.trans_le (Nat.cast_le.mpr hn))
      have hh : min 1 (1 + (n:ℝ) * (x - point T)) ≤ 0 :=
        min_le_of_right_le (by linarith)
      simp [gate, ht, max_eq_left hh]
  have h0 : Tendsto (fun n => (approx T k n).eval x - gate T k n x) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [Real.norm_eq_abs, approx] using ((near T k n).choose_spec x hx).le
  simpa only [sub_add_cancel, zero_add] using h0.add h

private theorem approx_bound (T : ℝ) (k n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(approx T k n).eval x| ≤ 1 + 1 / point T := by
  have hp := point_pos T
  have h0 : 0 ≤ gate T k n x :=
    div_nonneg (mul_nonneg (le_max_left _ _) (pow_nonneg hx.1 _))
      (hp.le.trans (le_max_left _ _))
  have h1 : gate T k n x ≤ 1 / point T := by
    unfold gate
    have ha : max 0 (min 1 (1 + (n : ℝ) * (x - point T))) ≤ (1 : ℝ) :=
      max_le zero_le_one (min_le_left _ _)
    have hpow : x^k ≤ 1 := pow_le_one₀ hx.1 hx.2
    have hb := (mul_le_of_le_one_right (le_max_left _ _ :
      0 ≤ max 0 (min 1 (1 + (n : ℝ) * (x - point T))))
      hpow).trans ha
    exact (div_le_div_of_nonneg_right hb (hp.le.trans (le_max_left _ _))).trans
      (one_div_le_one_div_of_le hp (le_max_left _ _))
  have ha : |(approx T k n).eval x - gate T k n x| ≤ 1 :=
    ((near T k n).choose_spec x hx).le.trans (div_le_self (by norm_num) (by simp))
  rw [abs_le] at ha ⊢
  constructor <;> linarith

private def liftZero (T : ℝ) : ↥(cutoff T) ↪ NontrivialZero where
  toFun z := ⟨z.1,(mem_cutoff.mp z.2).1⟩
  inj' _ _ h := Subtype.ext (congrArg (fun z : NontrivialZero => z.val) h)

theorem point_iff {T y : ℝ} (hT : 0 ≤ T) (hy : 0 < y) :
    point T ≤ point y ↔ y ≤ T := by
  unfold point
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> nlinarith

set_option maxHeartbeats 1200000 in
-- Exchange the two limits and identify the finite sum over the cutoff subtype.
theorem localMoment_eq (rh : RiemannHypothesis) {T : ℝ} (hT : 0 ≤ T) (k : ℕ) :
    localMoment moment T k =
      ∑ z : ↥(cutoff T), (zeroMult z.val : ℝ) * point z.val.im ^ k := by
  let val (z : NontrivialZero) := atom z *
    (if point T ≤ point z.val.im then point z.val.im ^ k / point z.val.im else 0)
  have hx (z : NontrivialZero) : point z.val.im ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(point_pos _).le, point_le _⟩
  have ht : Tendsto (fun n => ∑' z : NontrivialZero,
      atom z * (approx T k n).eval (point z.val.im)) atTop (𝓝 (∑' z, val z)) := by
    apply tendsto_tsum_of_dominated_convergence
      ((summable_atom rh).mul_right (1 + 1 / point T))
    · intro z
      exact (approx_limit T k (hx z)).const_mul (atom z)
    · filter_upwards with n z
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (atom_nonneg z)]
      exact mul_le_mul_of_nonneg_left (approx_bound T k n (hx z)) (atom_nonneg z)
  have he : Tendsto (fun n => applyMom moment (approx T k n)) atTop (𝓝 (∑' z, val z)) :=
    ht.congr' (Eventually.of_forall fun n => (applyMom_sum rh _).tsum_eq)
  rw [localMoment, he.limUnder_eq,
    tsum_eq_sum (s:=Finset.univ.map (liftZero T)) (f:=val) (by
      intro z hz
      by_cases hp : 0 < z.val.im
      · have hn : ¬ point T ≤ point z.val.im := by
          intro he
          exact hz (Finset.mem_map.mpr
            ⟨⟨z.val,mem_cutoff.mpr ⟨z.property,hp,(point_iff hT hp).mp he⟩⟩,
              Finset.mem_univ _,rfl⟩)
        simp [val,hn]
      · simp [val,atom,hp]), Finset.sum_map]
  apply Finset.sum_congr rfl
  intro z _
  obtain ⟨_,hp,hy⟩ := mem_cutoff.mp z.property
  change (if 0 < z.val.im then (zeroMult z.val : ℝ) * point z.val.im else 0) *
    (if point T ≤ point z.val.im then point z.val.im ^ k / point z.val.im else 0) = _
  rw [if_pos hp, if_pos ((point_iff hT hp).mpr hy)]
  have hh := point_pos z.val.im
  field_simp

/-- info: 'RiemannResearch.Analysis.HankelWindow.moment_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms moment_sum

/-- info: 'RiemannResearch.Analysis.HankelWindow.localMoment_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms localMoment_eq

end RiemannResearch.Analysis.HankelWindow
