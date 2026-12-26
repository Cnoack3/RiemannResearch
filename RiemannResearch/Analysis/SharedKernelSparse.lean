import RiemannResearch.Analysis.SharedKernelSimplicity
import RiemannResearch.Analysis.ActualZeroOrdinateSummability
import RiemannResearch.Analysis.MontgomeryPhysicalGapTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The fixed excess in sparse signed kernel tests

Source: the user-provided sparse ZS-02 question and ZS-02 paper 2006.
The full sum here is over actual positive zeta zeros with their excess
multiplicities. The analytic identification with a CY moment is separate.
-/

noncomputable section
open Filter Finset Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.SharedKernelSamples

open ActualZeroOrdinate

def extra (ρ : PositiveZero) : ℝ :=
  ((zeroMult ρ.val - 1 : ℕ) : ℝ) / ρ.val.im ^ 2

/-- All positive sites up to H, as a finite subset of the summation type. -/
def sites (H : ℝ) : Finset PositiveZero :=
  (cutoff H).attach.map
    (⟨fun z : ↥(cutoff H) =>
       ⟨z.1, (mem_cutoff_iff_zeta.mp z.2).1, (mem_cutoff.mp z.2).2.1⟩, by
        intro u v he
        apply Subtype.ext
        exact congrArg (fun ρ : PositiveZero => ρ.val) he⟩ : ↥(cutoff H) ↪ PositiveZero)

theorem mem_sites {ρ : PositiveZero} {H : ℝ} :
    ρ ∈ sites H ↔ ρ.val.im ≤ H := by
  rw [sites, Finset.mem_map]
  constructor
  · rintro ⟨z, _, rfl⟩
    exact (mem_cutoff.mp z.2).2.2
  · intro hh
    exact ⟨⟨ρ.val, mem_cutoff_iff_zeta.mpr ⟨ρ.2.1, ρ.2.2, hh⟩⟩, mem_attach _ _, rfl⟩

theorem sites_sum (H : ℝ) :
    ∑ ρ ∈ sites H, extra ρ = cutoffExcess H := by
  rw [sites, sum_map]
  exact sum_attach (cutoff H) (fun z => ((zeroMult z - 1 : ℕ) : ℝ) / z.im ^ 2)

theorem extra_nonneg (ρ : PositiveZero) : 0 ≤ extra ρ :=
  div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- No assertion about the location of the lowest positive ordinate. -/
theorem extra_summable : Summable extra := by
  classical
  let small : PositiveZero → ℝ := fun ρ => if ρ ∈ sites 1 then extra ρ else 0
  have hs : Summable small := by
    apply summable_of_ne_finset_zero (s := sites 1)
    intro ρ hρ
    simp [small, hρ]
  refine Summable.of_nonneg_of_le extra_nonneg ?_
    (hs.add (reciprocal_ordinate_summable.mul_left 2))
  intro ρ
  by_cases hρ : ρ ∈ sites 1
  · simp only [small, if_pos hρ]
    exact le_add_of_nonneg_right (by positivity)
  · have hi : 1 < ρ.val.im := lt_of_not_ge (mt mem_sites.mpr hρ)
    simp only [small, if_neg hρ, zero_add]
    have hp : 0 < ρ.val.im ^ 2 := pow_pos ρ.2.2 _
    have h2 : 1 ≤ ρ.val.im ^ 2 := by nlinarith
    have hm : ((zeroMult ρ.val - 1 : ℕ) : ℝ) ≤ (zeroMult ρ.val : ℝ) := by
      exact_mod_cast Nat.sub_le (zeroMult ρ.val) 1
    unfold extra
    refine (div_le_div_of_nonneg_right hm hp.le).trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ hp (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (zeroMult ρ.val) :
      (0 : ℝ) ≤ zeroMult ρ.val)]

def fullExcess : ℝ := ∑' ρ, extra ρ

theorem cutoff_le_full (H : ℝ) : cutoffExcess H ≤ fullExcess := by
  rw [← sites_sum]
  exact extra_summable.sum_le_tsum _ (fun ρ _ => extra_nonneg ρ)

theorem full_nonneg : 0 ≤ fullExcess := tsum_nonneg extra_nonneg

theorem cutoff_tendsto_full : Tendsto cutoffExcess atTop (𝓝 fullExcess) := by
  have hs : Tendsto sites atTop atTop := by
    refine tendsto_atTop.2 fun s => ?_
    filter_upwards [eventually_ge_atTop (∑ ρ ∈ s, ρ.val.im)] with H hH
    intro ρ hρ
    exact mem_sites.mpr ((single_le_sum (f := fun z : PositiveZero => z.val.im)
      (fun z _ => z.2.2.le) hρ).trans hH)
  have ht : Tendsto (fun s : Finset PositiveZero => ∑ ρ ∈ s, extra ρ)
      atTop (𝓝 fullExcess) := extra_summable.hasSum
  simpa only [Function.comp_def, sites_sum] using ht.comp hs

/-- In particular a single repeat cannot disappear along a subsequence. -/
theorem full_zero_iff (rh : RiemannHypothesis) :
    fullExcess = 0 ↔ ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1 := by
  constructor
  · intro he
    apply (MontgomeryFormFactor.all_cutoffs_critical_simple_iff_global.mp ?_).2
    intro T z hz
    refine ⟨RH_implies_on_line rh (mem_cutoff.mp hz).1, ?_⟩
    by_contra h
    obtain ⟨_,hp,ht⟩ := mem_cutoff.mp hz
    have hp' : 0 < 1 / T ^ 2 := by have := hp.trans_le ht; positivity
    exact hp'.not_ge ((repeat_cost hz h).trans ((cutoff_le_full T).trans he.le))
  · intro h
    unfold fullExcess
    have he : extra = fun _ => 0 := by
      funext ρ
      simp [extra, h ρ.val (positive_zero_in_strip ρ.2.1 ρ.2.2)]
    rw [he, tsum_zero]

/-- Finite inputs to the relative CY score. The true first moment R includes
the ray. At node i the auxiliary P is bᵢ/Cᵢ. The cell comparison below
retains the *left* moment bᵢmᵢ instead of bounding it by the first moment.
These are local conditions. No hypothesis in this structure refers to
simplicity, an observation passing a test, or a height threshold. -/
structure SignedMesh where
  n : ℕ
  a : ℕ → ℝ
  c : ℕ → ℝ
  v : ℕ → ℝ
  b : ℕ → ℝ
  m : ℕ → ℝ
  q : ℕ → ℝ
  D : ℕ → ℝ
  F : ℕ → ℝ
  P : ℕ → ℝ
  L : ℝ
  R : ℝ
  upper : ℝ
  ε : ℝ
  kernel : Opposed n a c
  negPart : ∀ i < n, v i ≤ v (i + 1)
  init : 0 ≤ a 0 * c 0 - v 0
  tail : ∀ i ≤ n, 0 ≤ D i
  err : 0 ≤ ε
  small : ε < 1
  precision : ∀ i ≤ n, |F i - D i| ≤ ε * D i
  cover : L ≤ upper
  mass : ∑ i ∈ range (n + 1), m i = 2 * L
  moment : ∑ i ∈ range (n + 1), q i = R
  lower : ∀ i ≤ n, b i * m i ≤ q i
  strictTail : b n * m n < q n
  weight : ∀ i ≤ n, (1 / 2 - b i) * m i ≤ (a i * c i - v i) * slab n D i
  origin : P 0 = 0
  step : ∀ i < n, c i * (a i - a (i + 1)) + (v (i + 1) - v i) ≤ P (i + 1) - P i
  projected : ∀ i ≤ n, P i * slab n D i ≤ b i * m i

namespace SignedMesh

variable (x : SignedMesh)

def w (i : ℕ) : ℝ := x.a i * x.c i - x.v i
def S : ℝ := ∑ i ∈ range (x.n + 1), x.b i * x.m i
def U : ℝ := signedScore x.n x.w x.D
def observed : ℝ := signedScore x.n x.w x.F
def price : ℝ := (x.observed + 2 * x.ε * x.upper) / (1 + x.ε)
def J : ℝ := x.R - x.S
def K : ℝ := x.U - (x.L - x.S)
def budget : ℝ := x.J + x.K + 2 * x.ε * (x.R + x.upper) / (1 + x.ε)

theorem denom : 0 < 1 + x.ε := add_pos_of_pos_of_nonneg zero_lt_one x.err

theorem passes (H : ℝ) :
    x.price ≤ 1 / H ^ 2 ↔ x.observed + 2 * x.ε * x.upper ≤ (1 + x.ε) / H ^ 2 := by
  rw [price, div_le_iff₀ x.denom,
    show (1 : ℝ) / H ^ 2 * (1 + x.ε) = (1 + x.ε) / H ^ 2 by ring]

theorem J_eq : x.J = ∑ i ∈ range (x.n + 1), (x.q i - x.b i * x.m i) := by
  rw [J, S, sum_sub_distrib, x.moment]

theorem tail_le_J : x.q x.n - x.b x.n * x.m x.n ≤ x.J := by
  rw [x.J_eq]
  exact single_le_sum (f := fun i => x.q i - x.b i * x.m i)
    (fun i hi => sub_nonneg.mpr (x.lower i (Nat.le_of_lt_succ (mem_range.mp hi))))
    (mem_range.mpr (Nat.lt_succ_self _))

theorem J_pos : 0 < x.J := (sub_pos.mpr x.strictTail).trans_le x.tail_le_J

theorem K_eq : x.K = ∑ i ∈ range (x.n + 1),
    (x.w i * slab x.n x.D i - (1 / 2 - x.b i) * x.m i) := by
  have h := signedScore_gap x.n x.w x.b (fun i => x.m i)
    (fun i => x.b i * x.m i) x.D x.L x.S x.mass rfl
  simpa only [K, U, sub_self, zero_add] using h

theorem K_nonneg : 0 ≤ x.K := by
  rw [x.K_eq]
  exact sum_nonneg fun i hi => sub_nonneg.mpr (x.weight i (Nat.le_of_lt_succ (mem_range.mp hi)))

/-- Only the left-endpoint moment S is needed to charge the downward
steps. This is the strengthening responsible for coefficient one on J. -/
theorem variation_charge : downMass x.n x.a x.c x.v x.D ≤ x.S :=
  downMass_le x.n x.a x.c x.v x.D x.P (fun i => x.b i * x.m i) x.S
    x.tail x.origin x.step x.projected rfl

theorem noise : |x.observed - x.U| ≤ x.ε * (x.U + 2 * x.S) := by
  have h := signedScore_relative x.n x.a x.c x.v x.D x.F x.ε x.kernel x.negPart
    x.init x.tail x.err x.precision
  exact le_trans h (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left x.variation_charge zero_le_two)) x.err)

/-- Exact lower slack. The first parenthesis is nonnegative by noise,
and all remaining corrections are visible. -/
theorem price_balance :
    (1 + x.ε) * (x.price - (x.L - x.R) - x.J) =
      (x.observed - x.U + x.ε * (x.U + 2 * x.S)) +
      (1 - x.ε) * x.K + 2 * x.ε * (x.upper - x.L) := by
  have h : (1 + x.ε) * x.price = x.observed + 2 * x.ε * x.upper := by
    rw [price, mul_div_cancel₀ _ x.denom.ne']
  unfold J K
  linear_combination h

theorem price_floor :
    x.L - x.R + x.J + ((1 - x.ε) * x.K + 2 * x.ε * (x.upper - x.L)) / (1 + x.ε)
      ≤ x.price := by
  rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ x.denom]
  linarith only [x.price_balance, (abs_le.mp x.noise).1]

theorem horizontal_floor : x.L - x.R + x.J ≤ x.price := by
  refine le_trans (le_add_of_nonneg_right ?_) x.price_floor
  exact div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr x.small.le) x.K_nonneg)
    (mul_nonneg (mul_nonneg zero_le_two x.err) (sub_nonneg.mpr x.cover))) x.denom.le

/-- Upper estimate for refining meshes. It places no smallness hypothesis
on the arithmetic deficit. -/
theorem price_upper : x.price ≤ x.L - x.R + x.budget := by
  have h : (1 + x.ε) * x.price = x.observed + 2 * x.ε * x.upper := by
    rw [price, mul_div_cancel₀ _ x.denom.ne']
  apply le_of_mul_le_mul_left _ x.denom
  unfold budget J K
  rw [mul_add (1 + x.ε) (x.L - x.R), mul_add (1 + x.ε) (_ + _),
    mul_div_cancel₀ _ x.denom.ne']
  linarith only [h, (abs_le.mp x.noise).2, mul_nonneg x.err
    (show 0 ≤ x.R - x.S from x.J_pos.le)]

end SignedMesh

/-- Failure is permanent after the first repeated site, even if both the
mesh and the precision are chosen afresh at each tested height. -/
theorem repeat_blocks {T H : ℝ} {z : ℂ} (hz : z ∈ cutoff T)
    (hm : zeroMult z ≠ 1) (hH : T ≤ H)
    (x : SignedMesh) (hcy : cutoffExcess H ≤ x.L - x.R) :
    (1 + x.ε) / H ^ 2 < x.observed + 2 * x.ε * x.upper := by
  obtain ⟨hv, hp, ht⟩ := mem_cutoff.mp hz
  have hb := repeat_cost (mem_cutoff.mpr ⟨hv, hp, ht.trans hH⟩) hm
  apply lt_of_not_ge
  intro ha
  exact (not_le_of_gt x.J_pos) (by
    linarith only [hb, hcy, x.horizontal_floor, (x.passes H).mpr ha])

/-- Here an arbitrarily sparse family is allowed. Even a one-sided
transfer at the tested cutoffs suffices to deduce global simplicity. -/
theorem simple_of_sparse (rh : RiemannHypothesis)
    (h : ∀ X : ℝ, ∃ (H : ℝ) (x : SignedMesh), X ≤ H ∧ 0 < H ∧
      cutoffExcess H ≤ x.L - x.R ∧
      x.observed + 2 * x.ε * x.upper ≤ (1 + x.ε) / H ^ 2) :
    ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1 := by
  apply (MontgomeryFormFactor.all_cutoffs_critical_simple_iff_global.mp ?_).2
  intro T z hz
  obtain ⟨H, x, hH, _, hcy, hpass⟩ := h T
  refine ⟨RH_implies_on_line rh (mem_cutoff.mp hz).1, ?_⟩
  by_contra hm
  exact (repeat_blocks hz hm hH x hcy).not_ge hpass

/-- The available meshes must realize the moment identity. The refinement
assumption concerns only mesh, kernel and measurement errors. It does not
prescribe the size of the observed score or the value of the deficit. -/
structure CYFamily where
  available : SignedMesh → Prop
  transfer : ∀ x, available x → x.L - x.R = fullExcess
  refineError : ∀ η : ℝ, 0 < η → ∃ x, available x ∧ x.budget ≤ η

namespace CYFamily

variable (f : CYFamily)

theorem price_gt {x : SignedMesh} (hx : f.available x) : fullExcess < x.price := by
  rw [← f.transfer x hx]
  exact (lt_add_of_pos_right _ x.J_pos).trans_le x.horizontal_floor

/-- Every requested height has a certificate with the true arithmetic
excess plus the requested inverse-square tolerance. -/
theorem within (H : ℝ) (hp : 0 < H) :
    ∃ x, f.available x ∧ x.price ≤ fullExcess + 1 / H ^ 2 := by
  obtain ⟨x, hx, he⟩ := f.refineError (1 / H ^ 2) (by positivity)
  exact ⟨x, hx, x.price_upper.trans (add_le_add (f.transfer x hx).le he)⟩

theorem price_glb :
    IsGLB (SignedMesh.price '' {x | f.available x}) fullExcess := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    exact (f.price_gt hx).le
  · intro y hy
    by_contra! h
    obtain ⟨x, hx, he⟩ := f.refineError ((y - fullExcess) / 2) (by linarith)
    have hl : y ≤ x.price := hy ⟨x, hx, rfl⟩
    linarith only [hl, he, x.price_upper, f.transfer x hx, h]

theorem sparse_iff_every :
    (∀ X : ℝ, ∃ (H : ℝ) (x : SignedMesh), X ≤ H ∧ 0 < H ∧ f.available x ∧
      x.observed + 2 * x.ε * x.upper ≤ (1 + x.ε) / H ^ 2) ↔
    (∀ H : ℝ, 0 < H → ∃ x, f.available x ∧
      x.observed + 2 * x.ε * x.upper ≤ (1 + x.ε) / H ^ 2) := by
  constructor
  · intro h H hp
    obtain ⟨T, x, hT, _, hx, hc⟩ := h H
    refine ⟨x, hx, (x.passes H).mp (((x.passes T).mpr hc).trans ?_)⟩
    exact div_le_div_of_nonneg_left zero_le_one (pow_pos hp _) (pow_le_pow_left₀ hp.le hT 2)
  · intro h X
    have hp : 0 < max X 1 := zero_lt_one.trans_le (le_max_right _ _)
    obtain ⟨x, hx, hc⟩ := h _ hp
    exact ⟨_, x, le_max_left _ _, hp, hx, hc⟩

theorem sparse_iff_simple (rh : RiemannHypothesis) :
    (∀ X : ℝ, ∃ (H : ℝ) (x : SignedMesh), X ≤ H ∧ 0 < H ∧ f.available x ∧
      x.observed + 2 * x.ε * x.upper ≤ (1 + x.ε) / H ^ 2) ↔
    ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1 := by
  constructor
  · intro h
    apply simple_of_sparse rh
    intro X
    obtain ⟨H, x, hX, hp, hx, hc⟩ := h X
    exact ⟨H, x, hX, hp, (cutoff_le_full H).trans (f.transfer x hx).ge, hc⟩
  · intro hs
    apply f.sparse_iff_every.mpr
    intro H hp
    obtain ⟨x, hx, h⟩ := f.within H hp
    rw [(full_zero_iff rh).mpr hs, zero_add] at h
    exact ⟨x, hx, (x.passes H).mp h⟩

end CYFamily

namespace SignedMesh

variable (x : SignedMesh)

/-- A positive lower estimate for the first moment using only the observed
tails and the nondecreasing P, with no signed CY weights or cutoff height. -/
def lowerMoment : ℝ := signedScore x.n x.P x.F / (1 + x.ε)

theorem lowerMoment_le : x.lowerMoment ≤ x.S := by
  have hp : ∀ i < x.n, 0 ≤ x.P (i + 1) - x.P i := by
    intro i hi
    exact le_trans (add_nonneg (mul_nonneg (x.kernel.left i hi)
      (sub_nonneg.mpr (x.kernel.down i hi))) (sub_nonneg.mpr (x.negPart i hi))) (x.step i hi)
  have hb : signedScore x.n x.P x.D ≤ x.S := by
    rw [signedScore_slabs]
    exact sum_le_sum fun i hi => x.projected i (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [lowerMoment, div_le_iff₀ x.denom]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb x.denom.le)
  rw [signedScore_eq, signedScore_eq, x.origin, zero_mul, zero_mul, zero_add, zero_add, sum_mul]
  refine sum_le_sum fun i hi => ?_
  have hj := mem_range.mp hi
  have hF : x.F (i + 1) ≤ x.D (i + 1) * (1 + x.ε) := by
    linarith only [(abs_le.mp (x.precision (i + 1) hj)).2]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hF (hp i hj)

theorem positive_gap (hcy : x.L - x.R = fullExcess) :
    fullExcess + x.J ≤ x.upper - x.lowerMoment := by
  unfold J
  linarith only [x.cover, x.lowerMoment_le, hcy]

end SignedMesh

/-- A sufficient independent objective with no target rate. The input
bounds a sum with nonnegative coefficients. It is left open for zeta. -/
theorem CYFamily.all_heights_of_lowerMoment (f : CYFamily)
    (h : ∀ η : ℝ, 0 < η → ∃ x, f.available x ∧ x.upper - x.lowerMoment ≤ η)
    (H : ℝ) (hp : 0 < H) :
    ∃ x, f.available x ∧ x.observed + 2 * x.ε * x.upper ≤ (1 + x.ε) / H ^ 2 := by
  let η := 1 / H ^ 2 / 2
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨y, hy, hd⟩ := h η hη
  obtain ⟨x, hx, hm⟩ := f.refineError η hη
  refine ⟨x, hx, (x.passes H).mp ?_⟩
  have hg := y.positive_gap (f.transfer y hy)
  have he : η + η = 1 / H ^ 2 := by unfold η; ring
  linarith only [hd, hm, hg, he, y.J_pos, x.price_upper, f.transfer x hx]

/-- An overlay of the mesh with k fixed cuts has at most n+1+k pieces.
The entries d can be padded with zeroes. On a piece of length ℓ inside
a set where p ≥ c one takes d = cℓ. See the accompanying argument for
measurable profiles, including sets which are not intervals. -/
theorem SignedMesh.cell_count (x : SignedMesh) {H A : ℝ} (k : ℕ) (d : ℕ → ℝ)
    (he : 0 ≤ x.L - x.R) (hp : 0 < H)
    (hpass : x.observed + 2 * x.ε * x.upper ≤ (1 + x.ε) / H ^ 2)
    (hm : A ≤ ∑ i ∈ range (x.n + 1 + k), d i)
    (hc : ∑ i ∈ range (x.n + 1 + k), d i ^ 2 ≤ 2 * x.J) :
    (2 * A - 2) * H ^ 2 ≤ (x.n : ℝ) + 1 + k := by
  have hj : x.J ≤ 1 / H ^ 2 := by
    linarith only [he, x.horizontal_floor, (x.passes H).mpr hpass]
  have hj' := (le_div_iff₀ (pow_pos hp 2)).mp hj
  have ht : 2 * H ^ 2 * (∑ i ∈ range (x.n + 1 + k), d i) ≤
      (H ^ 2) ^ 2 * (∑ i ∈ range (x.n + 1 + k), d i ^ 2) +
        ∑ _i ∈ range (x.n + 1 + k), (1 : ℝ) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    linarith only [sq_nonneg (H ^ 2 * d i - 1)]
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one] at ht
  linarith only [ht, mul_le_mul_of_nonneg_left hm (show 0 ≤ 2 * H ^ 2 by positivity),
    mul_le_mul_of_nonneg_left hc (sq_nonneg (H ^ 2)),
    mul_le_mul_of_nonneg_left hj' (sq_nonneg H)]

/-- A fixed profile with unbounded inverse has overlays of arbitrarily
large lower mass. Consequently the cell count divided by H² must tend to
infinity, even for sparse successful heights. -/
theorem CYFamily.superquadratic (f : CYFamily)
    (hov : ∀ A : ℝ, 0 < A → ∃ k : ℕ, ∀ x, f.available x → ∃ d : ℕ → ℝ,
      A ≤ (∑ i ∈ range (x.n + 1 + k), d i) ∧
        (∑ i ∈ range (x.n + 1 + k), d i ^ 2) ≤ 2 * x.J) (M : ℝ) (hM : 0 ≤ M) :
    ∀ᶠ H : ℝ in atTop, ∀ x, f.available x →
      x.observed + 2 * x.ε * x.upper ≤ (1 + x.ε) / H ^ 2 →
        M * H ^ 2 < (x.n : ℝ) + 1 := by
  obtain ⟨k, hk⟩ := hov (M + 2) (by linarith)
  filter_upwards [eventually_gt_atTop ((k : ℝ) + 1)] with H hH
  intro x hx hpass
  obtain ⟨d, hm, hc⟩ := hk x hx
  have he : 0 ≤ x.L - x.R := full_nonneg.trans (f.transfer x hx).ge
  have hp : 0 < H := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hb := x.cell_count k d he hp hpass hm hc
  have h₁ : (k : ℝ) < H ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  linarith only [hb, h₁, mul_nonneg hM (sq_nonneg H), sq_nonneg H]


end RiemannResearch.Analysis.SharedKernelSamples

/-- info: 'RiemannResearch.Analysis.SharedKernelSamples.extra_summable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.SharedKernelSamples.extra_summable

/-- info: 'RiemannResearch.Analysis.SharedKernelSamples.cutoff_tendsto_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.SharedKernelSamples.cutoff_tendsto_full

/-- info: 'RiemannResearch.Analysis.SharedKernelSamples.full_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.SharedKernelSamples.full_zero_iff

/-- info: 'RiemannResearch.Analysis.SharedKernelSamples.SignedMesh.price_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.SharedKernelSamples.SignedMesh.price_balance

/-- info: 'RiemannResearch.Analysis.SharedKernelSamples.SignedMesh.price_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.SharedKernelSamples.SignedMesh.price_floor

/-- info: 'RiemannResearch.Analysis.SharedKernelSamples.SignedMesh.price_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.SharedKernelSamples.SignedMesh.price_upper

/-- info: 'RiemannResearch.Analysis.SharedKernelSamples.repeat_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.SharedKernelSamples.repeat_blocks

/-- info: 'RiemannResearch.Analysis.SharedKernelSamples.simple_of_sparse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.SharedKernelSamples.simple_of_sparse

/-- info: 'RiemannResearch.Analysis.SharedKernelSamples.CYFamily.price_glb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.SharedKernelSamples.CYFamily.price_glb

/-- info: 'RiemannResearch.Analysis.SharedKernelSamples.CYFamily.sparse_iff_every' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.SharedKernelSamples.CYFamily.sparse_iff_every

/-- info: 'RiemannResearch.Analysis.SharedKernelSamples.CYFamily.sparse_iff_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.SharedKernelSamples.CYFamily.sparse_iff_simple

/-- info: 'RiemannResearch.Analysis.SharedKernelSamples.CYFamily.all_heights_of_lowerMoment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.SharedKernelSamples.CYFamily.all_heights_of_lowerMoment

/-- info: 'RiemannResearch.Analysis.SharedKernelSamples.SignedMesh.cell_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.SharedKernelSamples.SignedMesh.cell_count

/-- info: 'RiemannResearch.Analysis.SharedKernelSamples.CYFamily.superquadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.SharedKernelSamples.CYFamily.superquadratic
