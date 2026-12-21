import RiemannResearch.Analysis.XiRationalFocus
import RiemannResearch.Analysis.PrimeXiResolventReadings
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroHorizontalEnergy
import RiemannResearch.Analysis.RealXiPrimeCountBudget
import RiemannResearch.RH.RealZetaNonvanishing
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite scans for zeta simplicity and their resolution cost

Motivation from the 56-reading Pareto height certificate. The argument here
uses both signs of each ordinate, midpoint sampling, and the exact
prime-side identity of `XiRationalFocus`. The full scan has an intrinsic
fourth-power lower bound in height. A separate extension can skip cells in
a previously settled initial segment.
-/

noncomputable section

open Filter Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.XiRationalFocus

open ActualZeroOrdinate ActualZeroHorizontalEnergy RealXiPrimeCountBudget XiPrimeDividedDifferences

private lemma opp_im (z : ActualZero) : (oneSubEquiv z).val.im = -z.val.im := by
  change (1 - z.val).im = _
  simp

lemma im_ne (z : ActualZero) : z.val.im ≠ 0 := by
  intro he
  have h : z.val = (z.val.re : ℂ) := by apply Complex.ext <;> simp [he]
  exact RH.riemannZeta_ofReal_ne_zero z.val.re z.property.2.1 z.property.2.2.ne
    ((congrArg riemannZeta h).symm.trans z.property.1)

lemma opp_ne (z : ActualZero) : z ≠ oneSubEquiv z := by
  intro h
  have he := congrArg (fun w : ActualZero => w.val.im) h
  change z.val.im = (oneSubEquiv z).val.im at he
  rw [opp_im] at he
  exact im_ne z (by linarith)

/-- Under RH the only points with the same square are z and 1 - z. -/
theorem atom_eq (rh : RiemannHypothesis) (z : ActualZero) :
    atom (z.val.im ^ 2) = 2 * (zeroMult z.val : ℝ) := by
  classical
  unfold atom
  rw [tsum_eq_sum (s := ({z, oneSubEquiv z} : Finset ActualZero))]
  · rw [Finset.sum_pair (opp_ne z), if_pos rfl, if_pos (by rw [opp_im, neg_sq]),
      oneSub_mult, two_mul]
  · intro w hw
    apply if_neg
    intro he
    have ext_im (u v : ActualZero) (h : u.val.im = v.val.im) : u = v := by
      exact Subtype.ext (Complex.ext ((RH_implies_on_line rh u.property).trans
        (RH_implies_on_line rh v.property).symm) h)
    apply hw
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ he with hp | hm
    · exact Or.inl (ext_im _ _ hp)
    · exact Or.inr (ext_im _ _ (hm.trans (opp_im z).symm))

/-- Positive - height cutoff, in the same convention as the Pareto certificate. -/
def SimpleThrough (Q : ℝ) : Prop := ∀ ρ ∈ cutoff Q, zeroMult ρ = 1

lemma simple_abs {Q : ℝ} (hs : SimpleThrough Q) (z : ActualZero) (hz : |z.val.im| ≤ Q) :
    zeroMult z.val = 1 := by
  rcases (im_ne z).lt_or_gt with hn | hp
  · rw [← oneSub_mult z]
    exact hs _ (mem_cutoff.mpr ⟨(oneSubEquiv z).property,
      by rw [opp_im]; linarith, by rw [opp_im]; exact (neg_le_abs _).trans hz⟩)
  · exact hs _ (mem_cutoff.mpr ⟨z.property, hp, (le_abs_self _).trans hz⟩)

lemma atom_le_two (rh : RiemannHypothesis) {Q a : ℝ} (hQ : 1 ≤ Q)
    (hs : SimpleThrough Q) (ha : a ∈ Icc 0 (Q ^ 2)) : atom a ≤ 2 := by
  by_cases he : ∃ z : ActualZero, z.val.im ^ 2 = a
  · obtain ⟨z, rfl⟩ := he
    have hh : |z.val.im| ≤ Q := by
      have h := sq_le_sq.mp ha.2
      rwa [abs_of_pos (show 0 < Q by linarith)] at h
    rw [atom_eq rh z, simple_abs hs z hh]
    norm_num
  · have hf : (fun z : ActualZero => if z.val.im ^ 2 = a then (zeroMult z.val : ℝ) else 0) =
        (fun _ => 0) := by
      funext z
      exact if_neg (fun h => he ⟨z, h⟩)
    rw [atom, hf, tsum_zero]
    norm_num

/-- A single order works over the whole interval, even for targets moving
with the order. Only the sublevel sets need to be open. -/
theorem eventually_uniform (rh : RiemannHypothesis) {Q c : ℝ} (hQ : 1 ≤ Q)
    (hs : SimpleThrough Q) (hc : 2 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ a ∈ Icc 0 (Q ^ 2), budget Q n a < c := by
  let U : ℕ → Set ℝ := fun n => {a | budget Q n a < c}
  have ho : ∀ n, IsOpen (U n) := fun n => isOpen_lt (continuous_budget Q n) continuous_const
  have hcov : Icc 0 (Q ^ 2) ⊆ ⋃ n, U n := by
    intro a ha
    have ht := budget_tendsto rh hQ ha
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds ((atom_le_two rh hQ hs ha).trans_lt hc))).exists
    exact mem_iUnion.mpr ⟨n, hn⟩
  obtain ⟨s, hsub⟩ := isCompact_Icc.elim_finite_subcover U ho hcov
  filter_upwards [eventually_ge_atTop (s.sup id)] with m hm a ha
  obtain ⟨n, hn, ht⟩ := mem_iUnion₂.mp (hsub ha)
  exact lt_of_le_of_lt (budget_anti rh hQ ha ((Finset.le_sup (f := id) hn).trans hm)) ht

/-- The center of the j-th cell in squared height. -/
def center (Q : ℝ) (k j : ℕ) : ℝ := ((j : ℝ) + 1 / 2) * Q ^ 2 / k

/-- The cells are closed, so either neighbor can pay for a boundary point. -/
def Close (Q k a x : ℝ) : Prop := |x - a| ≤ Q ^ 2 / (2 * k)

lemma center_mem (Q : ℝ) {k j : ℕ} (hj : j < k) :
    center Q k j ∈ Icc 0 (Q ^ 2) := by
  have hk : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have ht : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
  unfold center
  refine ⟨by positivity, (div_le_iff₀ hk).mpr ?_⟩
  rw [mul_comm (Q ^ 2)]
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg Q)

lemma covered {Q x : ℝ} (hQ : 1 ≤ Q) {k : ℕ} (hk : 0 < k) (hx : x ∈ Icc 0 (Q ^ 2)) :
    ∃ j : ℕ, j < k ∧ Close Q k (center Q k j) x := by
  have hq : 0 < Q ^ 2 := by nlinarith
  have hkr : 0 < (k : ℝ) := by exact_mod_cast hk
  let r : ℝ := k * x / Q ^ 2
  have hr : 0 ≤ r := div_nonneg (mul_nonneg hkr.le hx.1) hq.le
  have hrk : r ≤ k := (div_le_iff₀ hq).mpr (mul_le_mul_of_nonneg_left hx.2 hkr.le)
  have hd : ∃ j : ℕ, j < k ∧ (j : ℝ) ≤ r ∧ r ≤ j + 1 := by
    rcases hrk.eq_or_lt with he | hl
    · refine ⟨k - 1, by omega, ?_, ?_⟩ <;> rw [he, Nat.cast_sub hk, Nat.cast_one] <;> linarith
    · exact ⟨⌊r⌋₊, (Nat.floor_lt hr).mpr hl, Nat.floor_le hr, (Nat.lt_floor_add_one r).le⟩
  obtain ⟨j, hj, hlo, hhi⟩ := hd
  have h₁ := (le_div_iff₀ hq).mp hlo
  have h₂ := (div_le_iff₀ hq).mp hhi
  refine ⟨j, hj, ?_⟩
  unfold Close center
  rw [abs_le]
  constructor <;> field_simp <;> linarith

private lemma pair_floor {Q a x k : ℝ} (hQ : 1 ≤ Q) (hk : 0 < k)
    (hx : 0 ≤ x) (hd : Close Q k a x) (i j : ℕ) :
    1 - 1 / (4 * (k : ℝ) ^ 2) ≤ pair (sqNode Q i) (sqNode Q j) a x := by
  have hl : Q ^ 2 * Q ^ 2 ≤ (x + sqNode Q i) * (x + sqNode Q j) :=
    mul_le_mul (by linarith [sq_lower hQ i]) (by linarith [sq_lower hQ j])
      (sq_nonneg Q) (den_pos hQ hx i).le
  have hu : (x - a) ^ 2 ≤ (Q ^ 2 / (2 * k)) ^ 2 := by
    rw [← sq_abs (x - a)]
    exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  unfold pair
  apply sub_le_sub_left
  rw [div_le_div_iff₀ (mul_pos (den_pos hQ hx i) (den_pos hQ hx j)) (by positivity), one_mul]
  refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 4 * (k : ℝ) ^ 2)).trans ?_
  rw [div_pow, show (2 * k) ^ 2 = 4 * k ^ 2 by ring, div_mul_cancel₀ _ (by positivity),
    pow_two (Q ^ 2)]
  exact hl

/-- Bernoulli's inequality keeps at least three quarters of the mass at the
nearest sample when the number of pairs does not exceed k squared. -/
theorem pulse_floor {Q a x k : ℝ} {b : ℕ} (hQ : 1 ≤ Q) (hk : 0 < k)
    (ha : a ∈ Icc 0 (Q ^ 2)) (hx : 0 ≤ x) (hd : Close Q k a x) (hb : (b : ℝ) ≤ k ^ 2) :
    3 / 4 ≤ pulse Q a b x := by
  let d := 1 / (4 * (k : ℝ) ^ 2)
  have hd0 : 0 ≤ d := by unfold d; positivity
  have h : ∀ n : ℕ, 1 - n * d ≤ pulse Q a n x := by
    intro n
    induction n with
    | zero => simp [pulse]
    | succ n ih =>
      have hu : pulse Q a n x ≤ 1 :=
        (pulse_anti hQ ha hx (Nat.zero_le n)).trans_eq (show pulse Q a 0 x = 1 from rfl)
      rw [pulse, Nat.cast_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (pair_floor hQ hk hx hd _ _)
        (pulse_nonneg hQ ha hx n))
      change 1 - ((n : ℝ) + 1) * d ≤ pulse Q a n x * (1 - d)
      linarith [mul_le_mul_of_nonneg_right hu hd0]
  have hc : (k : ℝ) ^ 2 * d = 1 / 4 := by unfold d; field_simp
  exact le_trans (by linarith [mul_le_mul_of_nonneg_right hb hd0]) (h b)

/-- A finite family of strict inequalities at one height. There are k targets
and 2(n + 1) underlying real readings shared by all targets. -/
def Pass (Q : ℝ) (k n : ℕ) : Prop :=
  0 < k ∧ n + 1 ≤ k ^ 2 ∧ ∀ j : ℕ, j < k → budget Q n (center Q k j) < 3

/-- Prime-subfield membership for the complete sample weights. -/
theorem scan_coeff_mem (K : Subfield ℝ) {Q : ℝ} (hQ : Q ∈ K) (n k j i : ℕ) :
    coeff Q n (center Q k j) i ∈ K :=
  coeff_mem K hQ (K.div_mem (K.mul_mem (K.add_mem (natural_mem K j)
    (K.div_mem K.one_mem (by simpa using natural_mem K 2))) (K.pow_mem hQ 2))
    (natural_mem K k)) n i

/-- Any center with budget below three admits at most one occurrence within
the guaranteed radius. The positive and reflected contributions are disjoint. -/
theorem near_charge (rh : RiemannHypothesis) {Q a d : ℝ} (hQ : 1 ≤ Q)
    {n : ℕ} (ha : a ∈ Icc 0 (Q ^ 2)) (hd : 0 < d) (hn : ((n + 1 : ℕ) : ℝ) ≤ d ^ 2)
    (hcap : budget Q n a < 3) (s : Finset ActualZero)
    (hs : ∀ z ∈ s, 0 < z.val.im ∧ Close Q d a (z.val.im ^ 2)) :
    (∑ z ∈ s, (zeroMult z.val : ℝ)) < 2 := by
  classical
  let f := fun z : ActualZero => (zeroMult z.val : ℝ) * pulse Q a (n + 1) (z.val.im ^ 2)
  have ht : HasSum f (budget Q n a) := budget_hasSum rh hQ n a
  have hsym (z : ActualZero) : f (oneSubEquiv z) = f z := by
    unfold f
    rw [opp_im, neg_sq, oneSub_mult]
  have hdis : Disjoint s (s.map oneSubEquiv.toEmbedding) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz'
    have hneg : 0 < (oneSubEquiv w).val.im := (hs _ hz).1
    rw [opp_im] at hneg
    linarith [(hs w hw).1]
  have hbound : (∑ z ∈ s ∪ s.map oneSubEquiv.toEmbedding, f z) ≤ budget Q n a := by
    rw [← ht.tsum_eq]
    exact ht.summable.sum_le_tsum _ (fun z _ =>
      mul_nonneg (by positivity : 0 ≤ (zeroMult z.val : ℝ))
        (pulse_nonneg hQ ha (sq_nonneg z.val.im) _))
  rw [Finset.sum_union hdis, Finset.sum_map] at hbound
  have he : (∑ z ∈ s, f (oneSubEquiv.toEmbedding z)) = ∑ z ∈ s, f z :=
    Finset.sum_congr rfl fun z _ => hsym z
  rw [he] at hbound
  have hlo : (∑ z ∈ s, (zeroMult z.val : ℝ)) * (3 / 4) ≤ ∑ z ∈ s, f z := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left
      (pulse_floor hQ hd ha (sq_nonneg z.val.im) (hs z hz).2 hn) (by positivity)
  linarith

private lemma cell_charge (rh : RiemannHypothesis) {Q : ℝ} (hQ : 1 ≤ Q)
    {k n j : ℕ} (hp : Pass Q k n) (hj : j < k) (s : Finset ActualZero)
    (hs : ∀ z ∈ s, 0 < z.val.im ∧ Close Q k (center Q k j) (z.val.im ^ 2)) :
    (∑ z ∈ s, (zeroMult z.val : ℝ)) < 2 :=
  near_charge rh hQ (center_mem Q hj) (by exact_mod_cast hp.1 : 0 < (k : ℝ))
    (by exact_mod_cast hp.2.1) (hp.2.2 j hj) s hs

/-- Even a single passing order excludes every multiple zero in the interval. -/
theorem pass_simple (rh : RiemannHypothesis) {Q : ℝ} (hQ : 1 ≤ Q)
    {k n : ℕ} (hp : Pass Q k n) : SimpleThrough Q := by
  intro ρ hρ
  let z : ActualZero := ⟨ρ, (mem_cutoff.mp hρ).1⟩
  obtain ⟨_, h0, hle⟩ := mem_cutoff.mp hρ
  obtain ⟨j, hj, hd⟩ := covered hQ hp.1 ⟨sq_nonneg ρ.im, pow_le_pow_left₀ h0.le hle 2⟩
  have h := cell_charge rh hQ hp hj {z} (by
    intro w hw
    have hwz := Finset.mem_singleton.mp hw
    subst w
    exact ⟨h0, hd⟩)
  rw [Finset.sum_singleton] at h
  have hu : zeroMult ρ < 2 := by exact_mod_cast (show (zeroMult ρ : ℝ) < 2 from h)
  exact Nat.le_antisymm (by omega) (multiplicity_pos hρ)

/-- Passing also forces enough cells for all the actual positive zeros.
This lower bound on the size of the scan is independent of any conjecture
about typical gaps. -/
theorem count_le_cells (rh : RiemannHypothesis) {Q : ℝ} (hQ : 1 ≤ Q)
    {k n : ℕ} (hp : Pass Q k n) : Ncount 0 Q ≤ k := by
  classical
  have hs := pass_simple rh hQ hp
  let z : ↥(cutoff Q) → ActualZero := fun p => ⟨p.val, (mem_cutoff.mp p.property).1⟩
  have hz (p : ↥(cutoff Q)) : 0 < (z p).val.im := (mem_cutoff.mp p.property).2.1
  have hh (p : ↥(cutoff Q)) :
      ∃ j : Fin k, Close Q k (center Q k j.val) ((z p).val.im ^ 2) := by
    have hu : (z p).val.im ≤ Q := (mem_cutoff.mp p.property).2.2
    obtain ⟨j, hj, hd⟩ := covered hQ hp.1 ⟨sq_nonneg _, pow_le_pow_left₀ (hz p).le hu 2⟩
    exact ⟨⟨j, hj⟩, hd⟩
  choose f hf using hh
  have hinj : Function.Injective f := by
    intro p q he
    by_contra hne
    have hn : z p ≠ z q := fun h => hne (Subtype.ext (congrArg (fun w : ActualZero => w.val) h))
    have hl := cell_charge rh hQ hp (f p).isLt {z p, z q} (by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact ⟨hz p, hf p⟩
      · rw [he]; exact ⟨hz q, hf q⟩)
    rw [Finset.sum_pair hn, show zeroMult (z p).val = 1 from hs _ p.property,
      show zeroMult (z q).val = 1 from hs _ q.property] at hl
    norm_num at hl
  have hcard := Fintype.card_le_of_injective f hinj
  rw [count_eq_sum, Finset.sum_congr rfl (show ∀ ρ ∈ cutoff Q, zeroMult ρ = 1 from hs)]
  simpa using hcard

/-- For simple cutoffs the square schedule succeeds eventually. This uses
the uniform (over centers) budget bound and no assumed separation estimate. -/
theorem eventually_pass (rh : RiemannHypothesis) {Q : ℝ} (hQ : 1 ≤ Q)
    (hs : SimpleThrough Q) : ∀ᶠ k : ℕ in atTop, Pass Q k (k ^ 2 - 1) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_uniform rh hQ hs (by norm_num : (2 : ℝ) < 3))
  filter_upwards [eventually_ge_atTop (N + 1)] with k hk
  have hu : k ≤ k ^ 2 := by nlinarith
  exact ⟨by omega, by omega, fun j hj => hN _ (by omega) _ (center_mem Q hj)⟩

theorem simple_iff_pass (rh : RiemannHypothesis) {Q : ℝ} (hQ : 1 ≤ Q) :
    SimpleThrough Q ↔ ∃ k n, Pass Q k n := by
  refine ⟨fun hs => ?_, ?_⟩
  · obtain ⟨k, hk⟩ := (eventually_pass rh hQ hs).exists
    exact ⟨k, _, hk⟩
  · rintro ⟨k, n, hp⟩
    exact pass_simple rh hQ hp

/-- Every node and every target is rational at the integer cutoffs in
this statement. The real prime readings themselves require enclosures. -/
theorem simple_iff_cofinal (rh : RiemannHypothesis) :
    (∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1) ↔
      ∃ᶠ L : ℕ in atTop, ∃ k n, Pass (L + 1 : ℝ) k n := by
  constructor
  · intro hs
    exact Eventually.frequently (Eventually.of_forall fun L =>
      (simple_iff_pass rh (by simp : (1 : ℝ) ≤ L + 1)).mp
        (fun ρ hρ => hs ρ (mem_cutoff.mp hρ).1))
  · intro hc ρ hz
    obtain ⟨M, hM⟩ := exists_nat_gt |ρ.im|
    obtain ⟨L, hL, k, n, hp⟩ := frequently_atTop.mp hc M
    have hle : (M : ℝ) ≤ L := by exact_mod_cast hL
    exact simple_abs (pass_simple rh (by simp : (1 : ℝ) ≤ L + 1) hp)
      (⟨ρ, hz⟩ : ActualZero) (show |ρ.im| ≤ (L : ℝ) + 1 by linarith)

/-- A fixed low pair forces fourth-power growth in the number of pole
pairs of any passing full scan. Extra sample cells alone cannot repair this. -/
theorem pairs_lower (rh : RiemannHypothesis) {Q A : ℝ} (hQ : 1 ≤ Q)
    {k n : ℕ} (hp : Pass Q k n) (hA : 2 ≤ Ncount 0 A) :
    Q ^ 4 < 4 * ((n : ℝ) + 1) * A ^ 4 := by
  classical
  let d := Real.sqrt ((n : ℝ) + 1)
  have hd : 0 < d := by unfold d; positivity
  have he : d ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hkr : 0 < (k : ℝ) := by exact_mod_cast hp.1
  have hdk : d ≤ k := by
    have hl : (n : ℝ) + 1 ≤ (k : ℝ) ^ 2 := by exact_mod_cast hp.2.1
    nlinarith
  by_contra! h
  have hrad : A ^ 2 ≤ Q ^ 2 / (2 * d) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * d)).mpr
    have hsq : (A ^ 2 * (2 * d)) ^ 2 ≤ (Q ^ 2) ^ 2 := by
      rw [mul_pow, mul_pow, he]
      linarith
    exact le_of_sq_le_sq hsq (sq_nonneg _)
  have hc : center Q k 0 ≤ Q ^ 2 / (2 * d) := by
    calc
      _ = Q ^ 2 / (2 * k) := by unfold center; push_cast; ring
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  let e : ↥(cutoff A) ↪ ActualZero :=
    ⟨fun p => ⟨p.val, (mem_cutoff.mp p.property).1⟩,
      fun _ _ h' => Subtype.ext (congrArg (fun w : ActualZero => w.val) h')⟩
  have ht := near_charge rh hQ (center_mem Q hp.1) hd
    (by rw [he]; norm_cast : ((n + 1 : ℕ) : ℝ) ≤ d ^ 2)
    (hp.2.2 0 hp.1) (Finset.univ.map e) (by
      intro z hz
      obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨_, hp0, hpA⟩ := mem_cutoff.mp p.property
      refine ⟨hp0, ?_⟩
      change |p.val.im ^ 2 - center Q k 0| ≤ _
      have hb := (pow_le_pow_left₀ hp0.le hpA 2).trans hrad
      exact abs_le.mpr ⟨by linarith [sq_nonneg p.val.im],
        by linarith [(center_mem Q hp.1).1]⟩)
  rw [Finset.sum_map] at ht
  have hn : (Ncount 0 A : ℝ) < 2 := by
    rw [count_eq_sum, Nat.cast_sum, ← Finset.sum_attach]
    exact ht
  exact hn.not_ge (by exact_mod_cast hA)

/-- A universal, height-independent positive constant in the lower bound.
Only the zero-count input is needed to find A with at least two occurrences. -/
theorem quartic_cost (rh : RiemannHypothesis) :
    ∃ c : ℝ, 0 < c ∧ ∀ Q : ℝ, 1 ≤ Q → ∀ k n, Pass Q k n →
      c * Q ^ 4 < (n : ℝ) + 1 := by
  obtain ⟨b, hb, hN⟩ := exists_count_normalization
  obtain ⟨A, hA, h0, h1, h2⟩ := (hN.and ((eventually_ge_atTop (1 : ℝ)).and
    ((eventually_ge_atTop (2 / b)).and (Real.tendsto_log_atTop.eventually_ge_atTop 1)))).exists
  have ha : 0 < A := by linarith
  have hcount : 2 ≤ Ncount 0 A := by
    have hl : 2 ≤ b * A := by linarith [(div_le_iff₀ hb).mp h1]
    have hh : 2 ≤ (Ncount 0 A : ℝ) :=
      (hl.trans (le_mul_of_one_le_right (by positivity) h2)).trans hA
    exact_mod_cast hh
  refine ⟨1 / (4 * A ^ 4), by positivity, ?_⟩
  intro Q hQ k n hp
  rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity : 0 < 4 * A ^ 4)]
  linarith [pairs_lower rh hQ hp hcount]

/-- Consequently a bounded number of nodes cannot work cofinally for this
full-interval family, even with arbitrarily many target cells. -/
theorem fixed_order_fails (rh : RiemannHypothesis) (N : ℕ) :
    ∀ᶠ Q : ℝ in atTop, ∀ k n, n ≤ N → ¬ Pass Q k n := by
  obtain ⟨c, hc, h⟩ := quartic_cost rh
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (((N : ℝ) + 1) / c)] with Q hQ hN k n hn hp
  have hl := (div_le_iff₀ hc).mp hN
  have hs : Q ≤ Q ^ 4 := le_self_pow₀ hQ (by decide)
  have hu : (n : ℝ) ≤ N := by exact_mod_cast hn
  linarith [h Q hQ k n hp, mul_le_mul_of_nonneg_left hs hc.le]

/-- To extend a certified initial segment only test cells which can meet
the new shell. No evaluations at the old, low targets are needed. -/
def Extend (L Q : ℝ) (k n : ℕ) : Prop :=
  0 < k ∧ n + 1 ≤ k ^ 2 ∧ ∀ j : ℕ, j < k →
    L ^ 2 ≤ center Q k j + Q ^ 2 / (2 * k) → budget Q n (center Q k j) < 3

theorem extend_simple (rh : RiemannHypothesis) {L Q : ℝ} (hQ : 1 ≤ Q) (hL : 0 ≤ L)
    (hs : SimpleThrough L) {k n : ℕ} (hp : Extend L Q k n) : SimpleThrough Q := by
  intro ρ hρ
  obtain ⟨hz, h0, hle⟩ := mem_cutoff.mp hρ
  by_cases hlo : ρ.im ≤ L
  · exact hs _ (mem_cutoff.mpr ⟨hz, h0, hlo⟩)
  let z : ActualZero := ⟨ρ, hz⟩
  obtain ⟨j, hj, hd⟩ := covered hQ hp.1 ⟨sq_nonneg ρ.im, pow_le_pow_left₀ h0.le hle 2⟩
  have hhit : L ^ 2 ≤ center Q k j + Q ^ 2 / (2 * k) := by
    have hh := (abs_le.mp hd).2
    linarith [pow_le_pow_left₀ hL (le_of_not_ge hlo) 2]
  have h := near_charge rh hQ (center_mem Q hj) (by exact_mod_cast hp.1 : 0 < (k : ℝ))
    (by exact_mod_cast hp.2.1 : ((n + 1 : ℕ): ℝ) ≤ (k : ℝ) ^ 2) (hp.2.2 j hj hhit) {z} (by
      intro w hw
      rw [Finset.mem_singleton] at hw
      subst w
      exact ⟨h0, hd⟩)
  rw [Finset.sum_singleton] at h
  have hu : zeroMult ρ < 2 := by exact_mod_cast (show (zeroMult ρ : ℝ) < 2 from h)
  exact Nat.le_antisymm (by omega) (multiplicity_pos hρ)

/-- One table of rational enclosures works for all the new cells.
The error charge uses the absolute value of each signed coefficient. -/
theorem extend_of_boxes {L Q : ℝ} {k n : ℕ} (hk : 0 < k) (hn : n + 1 ≤ k ^ 2)
    (v e : ℕ → ℚ)
    (hread : ∀ i < 2 * (n + 1), |primeReading (node Q i) - (v i : ℝ)| ≤ (e i : ℝ))
    (hgrid : ∀ j : ℕ, j < k → L ^ 2 ≤ center Q k j + Q ^ 2 / (2 * k) →
      (∑ i ∈ Finset.range (2 * (n + 1)),
        (coeff Q n (center Q k j) i * (v i : ℝ) +
          |coeff Q n (center Q k j) i| * (e i : ℝ))) < 3) :
    Extend L Q k n := by
  refine ⟨hk, hn, ?_⟩
  intro j hj hh
  exact lt_of_le_of_lt
    (budget_le_enclosure Q n (center Q k j) (fun i => v i) (fun i => e i) hread)
    (hgrid j hj hh)

/-- info: 'RiemannResearch.Analysis.XiRationalFocus.simple_iff_cofinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms simple_iff_cofinal

/-- info: 'RiemannResearch.Analysis.XiRationalFocus.quartic_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quartic_cost

end RiemannResearch.Analysis.XiRationalFocus
