import RiemannResearch.Analysis.SignedPrimeBand

/-!
# Integrated transfer at the 3L cutoff and a near-neighbor estimate

Source: THEOREM_CATALOG_ORDINARY_PRIME_THREE_20261222.md and the
question on the cofinal 17/4 bound. The estimates on the analytic
inputs and the prime upper bound are separate from the formal implications.
The finite residual calculation uses the moment formulas of Y. Xu,
https://arxiv.org/abs/2611.34546, Sections 2 to 5.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace.CriticalTriangle.Energy.SignedBand

private theorem sweep_pos {G : ℝ → ℝ} (hg : ∀ t, 0 ≤ G t) (u : ℝ) : 0 ≤ sweep G u := by
  unfold sweep
  apply intervalIntegral.integral_nonneg zero_le_one
  intro t ht
  have hk : 0 ≤ kernel t := by
    unfold kernel
    obtain ⟨h₁,h₂⟩ := ht
    nlinarith
  exact mul_nonneg hk (div_nonneg (add_nonneg (hg _) (hg _)) (by norm_num))

theorem mean_mono {G H : ℝ → ℝ} (hg : Continuous G) (hh : Continuous H)
    (hle : ∀ t, G t ≤ H t) : packetMean G ≤ packetMean H := by
  let D := fun t => H t - G t
  have hd : Continuous D := by unfold D; fun_prop
  have hp : 0 ≤ packetMean D := sweep_pos (sweep_pos (fun t => sub_nonneg.mpr (hle t))) 0
  have he := packetMean_add hd hg
  rw [show (fun u => D u + G u) = H by funext u; exact sub_add_cancel _ _] at he
  linarith

/-- The coefficient is large far from zero. This places the larger
weight on the square of the linear approximation error. -/
def loss (b x y : ℝ) := x^2 / b + (b+1) * (y-x)^2

theorem loss_exact (b x y : ℝ) (hb : 0 < b) :
    loss b x y - (y^2 - x^2) = (x - b*(y-x))^2 / b ∧
    loss b x y + (y^2 - x^2) = (x + b*(y-x))^2 / b + 2*(y-x)^2 := by
  unfold loss
  constructor <;> field_simp <;> ring

theorem integrated_change {G H b : ℝ → ℝ} (hg : Continuous G) (hh : Continuous H)
    (hc : Continuous b) (hb : ∀ u, 0 < b u) (D : ℝ) :
    |centered H D - centered G D| ≤ packetMean (fun u => loss (b u) (G u) (H u)) := by
  let R := fun u => loss (b u) (G u) (H u)
  have hr : Continuous R := by
    unfold R loss
    exact ((show Continuous (fun t => G t ^ 2) by fun_prop).div hc (fun t => (hb t).ne')).add
      (by fun_prop)
  have hg' : Continuous (fun t => G t ^ 2) := by fun_prop
  have hh' : Continuous (fun t => H t ^ 2) := by fun_prop
  have h₁ : packetMean (fun u => H u ^ 2) ≤ packetMean R + packetMean (fun u => G u ^ 2) := by
    rw [← packetMean_add hr hg']
    apply mean_mono hh' (by fun_prop)
    intro u
    have h : 0 ≤ R u - (H u ^ 2 - G u ^ 2) := by
      unfold R
      rw [(loss_exact _ _ _ (hb u)).1]
      exact div_nonneg (sq_nonneg _) (hb u).le
    linarith
  have h₂ : packetMean (fun u => G u ^ 2) ≤ packetMean R + packetMean (fun u => H u ^ 2) := by
    rw [← packetMean_add hr hh']
    apply mean_mono hg' (by fun_prop)
    intro u
    have h : 0 ≤ R u + (H u ^ 2 - G u ^ 2) := by
      unfold R
      rw [(loss_exact _ _ _ (hb u)).2]
      exact add_nonneg (div_nonneg (sq_nonneg _) (hb u).le) (by positivity)
    linarith
  change |packetMean (fun u => H u ^ 2) - D - (packetMean (fun u => G u ^ 2) - D)| ≤ packetMean R
  rw [abs_le]
  constructor <;> linarith

def factor (T r v : ℝ) :=
  1 + T ^ ((3:ℝ)/4) * (1 + freq T r v ^ 2)

def budget (T r : ℝ) :=
  packetMean (fun v => loss (factor T r v) (primeRow T r v + 1/2) (blended 3 T r v))

theorem three_bound {T r : ℝ} (ht : 0 < T) (hc : Continuous (primeRow T r))
    (hq : Continuous (blended 3 T r)) :
    |ordinaryEnergy 3 T r - (excess T r + packetMean (primeRow T r) + 1/4)| ≤ budget T r := by
  unfold ordinaryEnergy excess budget
  rw [← shifted_square hc]
  apply integrated_change (hc.add continuous_const) hq
  · unfold factor freq; fun_prop
  · intro v; unfold factor; positivity

def ThreeInput (s : ℝ → ℝ) : Prop :=
  (∀ᶠ T in atTop, 0 < s T ∧ Nonempty (LinearData T (s T)) ∧
    Continuous (primeRow T (s T)) ∧ Continuous (blended 3 T (s T))) ∧
  Tendsto (fun T => budget T (s T)) atTop (𝓝 0)

/-- Only a vanishing integrated budget is required. The low-band
asymptotic and an upper bound on the first moment are unnecessary. -/
theorem three_simplicity {s : ℝ → ℝ} (h : ThreeInput s)
    (hb : Below (fun T => ordinaryEnergy 3 T (s T)) (17 / 4)) :
    RiemannHypothesis ∧ ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1 := by
  obtain ⟨ε,hε,hb⟩ := hb
  apply global_strict_four (s := s) (h.1.mono fun _ hT => ⟨hT.1,hT.2.1⟩)
  have he := h.2.eventually (gt_mem_nhds hε)
  refine (hb.and_eventually (h.1.and (he.and (eventually_gt_atTop (0:ℝ))))).mono ?_
  rintro T ⟨hu,⟨_,hd,hc,hq⟩,hl,ht⟩
  have hp := firstMoment_nonneg hd.some
  have hv := (abs_le.mp (three_bound ht hc hq)).1
  linarith only [hu,hl,hp,hv]

/-! ## Counting neighbors of each occurrence -/

def neighbors (x : ℕ → ℝ) (τ : ℝ) (n i : ℕ) :=
  (Finset.range n).filter fun j => i ≠ j ∧ |x j - x i| ≤ τ

def pair (w x : ℕ → ℝ) (i j : ℕ) := direct w x i j + direct w x j i

def closeSum (w x : ℕ → ℝ) (τ : ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, ∑ j ∈ neighbors x τ n i, pair w x i j

def farSum (w x : ℕ → ℝ) (τ : ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
    if i ≠ j ∧ |x j - x i| ≤ τ then 0 else pair w x i j

theorem close_far (w x : ℕ → ℝ) (τ : ℝ) (n : ℕ) :
    closeSum w x τ n + farSum w x τ n = 2 * block (direct w x) n := by
  have h : closeSum w x τ n + farSum w x τ n = block (pair w x) n := by
    unfold closeSum farSum block neighbors
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split <;> simp
  have hr : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, direct w x j i) =
      block (direct w x) n := Finset.sum_comm
  rw [h]
  unfold block pair
  simp only [Finset.sum_add_distrib]
  rw [hr]
  unfold block
  ring

def remainder {T r : ℝ} (d : LinearData T r) (τ : ℝ) (n : ℕ) :=
  (excess T r - partialEnergy d.w d.x n) +
    2 * (block (reflected d.w d.x) n + farSum d.w d.x τ n)

theorem excess_split {T r : ℝ} (d : LinearData T r) (τ : ℝ) (n : ℕ) :
    excess T r = 2 * closeSum d.w d.x τ n + remainder d τ n := by
  unfold remainder partialEnergy
  rw [centered_exact]
  linarith only [close_far d.w d.x τ n]

/-- The integer step from one to two neighbors matters for this slope. -/
def line (j : ℕ) := 1 + (829/2000 : ℝ) * ((j : ℝ) - 1)

theorem integer_line (j : ℕ) : (j : ℝ) ≤ line j ^ 2 := by
  unfold line
  rcases j with _ | (_ | m)
  · norm_num
  · norm_num
  · push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) m]

theorem score_bound (j : ℕ) (z : ℂ) (hz : j ≠ 0 → line j ≤ z.re) :
    (j : ℝ) ≤ Complex.normSq z := by
  rw [Complex.normSq_apply]
  by_cases hj : j = 0
  · subst j
    simp only [Nat.cast_zero]
    nlinarith [sq_nonneg z.re,sq_nonneg z.im]
  have hn : 0 ≤ line j := by
    unfold line
    linarith [Nat.cast_nonneg (α := ℝ) j]
  nlinarith only [integer_line j,pow_le_pow_left₀ hn (hz hj) 2,sq_nonneg z.im]

/-- The least monotone upper envelope of the squared packet. -/
def envelope (a : ℝ) := sSup (Set.range fun y : {y : ℝ // a ≤ |y|} => packet y.val ^ 2)

theorem envelope_le_one (a : ℝ) : envelope a ≤ 1 := by
  have h : Nonempty {y : ℝ // a ≤ |y|} := ⟨⟨a,le_abs_self _⟩⟩
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨y,rfl⟩
  simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (packet_abs y.val) 2

theorem packet_le_envelope {a y : ℝ} (h : a ≤ |y|) : packet y ^ 2 ≤ envelope a := by
  apply le_csSup _ (show packet y ^ 2 ∈ Set.range
    (fun t : {x : ℝ // a ≤ |x|} => packet t.val ^ 2) from ⟨⟨y,h⟩,rfl⟩)
  refine ⟨1,?_⟩
  rintro _ ⟨t,rfl⟩
  simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (packet_abs t.val) 2

theorem envelope_nonneg (a : ℝ) : 0 ≤ envelope a :=
  (sq_nonneg _).trans (packet_le_envelope (le_abs_self a))

theorem envelope_zero : envelope 0 = 1 := by
  apply le_antisymm (envelope_le_one _)
  simpa only [packet_at_zero,one_pow] using packet_le_envelope (abs_nonneg (0:ℝ))

theorem pair_bound {w : ℕ → ℝ} {C a : ℝ} (x : ℕ → ℝ) (i j : ℕ)
    (hi : 0 ≤ w i) (hj : 0 ≤ w j) (hi' : w i ≤ C) (hj' : w j ≤ C)
    (ha : a ≤ |x j - x i|) : pair w x i j ≤ C^2 * envelope a := by
  have he : w i * w j * packet (x j - x i)^2 ≤ C^2 * envelope a :=
    mul_le_mul (by rw [sq]; exact mul_le_mul hi' hj' hj (hi.trans hi'))
      (packet_le_envelope ha) (sq_nonneg _) (sq_nonneg _)
  unfold pair direct
  rcases lt_trichotomy i j with h | h | h
  · rw [if_pos h,if_neg (not_lt.mpr h.le),add_zero]
    exact he
  · subst j
    simp only [lt_self_iff_false,if_false,add_zero]
    exact mul_nonneg (sq_nonneg _) (envelope_nonneg _)
  · rw [if_neg (not_lt.mpr h.le),if_pos h,zero_add,← neg_sub (x j) (x i),packet_neg,
      mul_comm (w j) (w i)]
    exact he

def score (a : ℕ → ℝ) (z : ℕ → ℂ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, envelope (a i) * Complex.normSq (z i)

theorem close_bound {w x : ℕ → ℝ} {C τ : ℝ} {n : ℕ} (a : ℕ → ℝ) (z : ℕ → ℂ)
    (hw : ∀ i, 0 ≤ w i) (hc : ∀ i < n, w i ≤ C)
    (ha : ∀ i < n, ∀ j ∈ neighbors x τ n i, a i ≤ |x j - x i|)
    (hz : ∀ i < n, (neighbors x τ n i).card ≠ 0 →
      line (neighbors x τ n i).card ≤ (z i).re) :
    closeSum w x τ n ≤ C^2 * score a z n := by
  unfold closeSum score
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  refine le_trans (Finset.sum_le_sum (fun j hj =>
    pair_bound x i j (hw i) (hw j) (hc i hi')
      (hc j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)) (ha i hi' j hj))) ?_
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm,
    ← mul_assoc (C^2) (envelope (a i)) (Complex.normSq (z i))]
  exact mul_le_mul_of_nonneg_left (score_bound _ _ (hz i hi'))
    (mul_nonneg (sq_nonneg _) (envelope_nonneg _))

/-- A finite upper bound. The error contains the omitted labels,
reflected pairs, distant pairs, first moment and integrated replacement. -/
def error {T r : ℝ} (d : LinearData T r) (τ : ℝ) (n : ℕ) :=
  remainder d τ n + packetMean (primeRow T r) + budget T r

theorem three_upper {T r C τ : ℝ} (d : LinearData T r) {n : ℕ}
    (a : ℕ → ℝ) (z : ℕ → ℂ)
    (ht : 0 < T) (hc : Continuous (primeRow T r)) (hq : Continuous (blended 3 T r))
    (hw : ∀ i < n, d.w i ≤ C)
    (ha : ∀ i < n, ∀ j ∈ neighbors d.x τ n i, a i ≤ |d.x j - d.x i|)
    (hz : ∀ i < n, (neighbors d.x τ n i).card ≠ 0 →
      line (neighbors d.x τ n i).card ≤ (z i).re) :
    ordinaryEnergy 3 T r ≤ 1/4 + 2*C^2*score a z n +
      error d τ n := by
  have hp := (abs_le.mp (three_bound ht hc hq)).2
  have hb := close_bound a z d.nonneg hw ha hz
  unfold error
  linarith only [hp,hb,excess_split d τ n]

/-- Endpoint moments are inputs from the paper calculation. -/
def residualMean (a b aa ab bb : ℝ) : ℝ :=
  1 - 2*a - 2*(829/1000)*b + aa + 2*(829/1000)*ab + (829/1000)^2*bb

theorem endpoint_arithmetic :
    2 * residualMean (824809/1920000) (581500393/1732500000)
      (3830297764827/14336000000000) (169448625414900581/864864000000000000)
      (686273298721010093/4054050000000000000) =
        2373159841540315982206201/4054050000000000000000000 ∧
    (2373159841540315982206201/4054050000000000000000000 : ℝ) < 585381/1000000 := by
  norm_num [residualMean]

/-- A certificate supplies one lower bound for separations and one
residual per site. The radius is measured in units of h. -/
structure Sites (T r : ℝ) where
  d : LinearData T r
  n : ℕ
  τ : ℝ
  C : ℝ
  a : ℕ → ℝ
  z : ℕ → ℂ
  weights : ∀ i < n, d.w i ≤ C
  separations : ∀ i < n, ∀ j ∈ neighbors d.x τ n i, a i ≤ |d.x j - d.x i|
  residuals : ∀ i < n, (neighbors d.x τ n i).card ≠ 0 →
    line (neighbors d.x τ n i).card ≤ (z i).re

def Sites.cost {T r : ℝ} (p : Sites T r) := p.C^2 * score p.a p.z p.n

/-- A margin below two in the weighted score suffices. -/
theorem score_criterion {s c e : ℝ → ℝ} (h : ThreeInput s)
    (hs : ∀ᶠ T in atTop, ∃ p : Sites T (s T), p.cost ≤ c T ∧ error p.d p.τ p.n ≤ e T)
    (he : Tendsto e atTop (𝓝 0)) (hb : Below c 2) :
    Below (fun T => ordinaryEnergy 3 T (s T)) (17 / 4) ∧
      (RiemannHypothesis ∧ ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1) := by
  suffices hu : Below (fun T => ordinaryEnergy 3 T (s T)) (17 / 4) from
    ⟨hu,three_simplicity h hu⟩
  obtain ⟨ε,hε,hb⟩ := hb
  have he' := he.eventually (gt_mem_nhds hε)
  refine ⟨ε,hε,?_⟩
  refine (hb.and_eventually (h.1.and (hs.and (he'.and (eventually_gt_atTop (0:ℝ)))))).mono ?_
  rintro T ⟨hu,⟨_,_,hc,hq⟩,⟨p,hp,hr⟩,hl,ht⟩
  have ha := three_upper p.d p.a p.z ht hc hq p.weights p.separations p.residuals
  unfold Sites.cost at hp
  linarith only [hu,hp,hr,hl,ha]

end RiemannResearch.Analysis.MontgomeryPrimeTrace.CriticalTriangle.Energy.SignedBand
