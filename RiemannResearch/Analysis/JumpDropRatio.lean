import RiemannResearch.Analysis.JumpHarmonics
import RiemannResearch.Analysis.JumpNonTwin
import RiemannResearch.Analysis.SignedJumpRigidity
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.TwinPrimorialResidual
import RiemannResearch.Analysis.PrimorialProjection
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.NumberTheory.GRHProgressions.Progression
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Separating the mixed cosine drops at two averaging depths

Mixed TP-06, paper 4630. The positive background of paper 4613
gives a strict denominator. At the two depths the non-twins lose a
factor X² while the twins retain almost all their mass. Only the
mixed cosine grid of paper 4589 is needed for the comparison.
No cofinal crossing is assumed or proved.
-/

noncomputable section
open Finset Filter
open scoped Topology
namespace RiemannResearch.Analysis.JumpDropRatio
open RiemannResearch.NumberTheory.GRHProgressions.Goldbach
open SignedJumpRigidity JumpHarmonics TwinPowerTransfer PrimorialProjection
open TwinPrimorialResidual CalibratedTwins

/-- Difference of the two averaged moments at depth d. -/
def dropAt (K d : ℕ) (F : ℤ → ℝ) :=
  walk (width K) F d 0 - walk (width K) F d 2

/-- Both depths use the original finite grid. -/
theorem same_grid {K d : ℕ} (hd : d ≤ 8 * K) (F G : ℤ → ℝ)
    (he : ∀ t : ℤ, |t| ≤ 1024 * (K : ℤ) ^ 3 + 2 → F t = G t) :
    dropAt K d F = dropAt K d G := by
  have hb : 2 * (width K : ℤ) * d ≤ 1024 * (K : ℤ) ^ 3 := by
    calc
      _ ≤ 2 * (width K : ℤ) * ↑(8*K:ℕ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (by positivity)
      _ = _ := by unfold width; push_cast; ring
  have hh (z : ℤ) (hz : |z| ≤ 2) :
      walk (width K) F d z = walk (width K) G d z := by
    apply walk_local
    intro t ht
    apply he
    rw [abs_le] at ht hz ⊢
    omega
  rw [dropAt,dropAt,hh 0 (by norm_num),hh 2 (by norm_num)]

/-- Shorter companion to the response of JumpHarmonics. -/
def early (X K : ℕ) (u : ℝ) : ℝ :=
  let t := u / (2 * K)
  (16 * K * X * Real.sin t * packet (width K) t ^ (3 * K)) ^ 2

theorem factor (X K : ℕ) (u : ℝ) :
    response X K u = early X K u * packet (width K) (u / (2 * K)) ^ (2 * K) := by
  unfold response early
  simp only [show 4*K = 3*K+K by omega, pow_add, show 2*K = K*2 by omega, pow_mul]
  ring

theorem early_eq (X K : ℕ) (u : ℕ → ℝ) :
    (16 * (K:ℝ) * X)^2 / 2 * dropAt K (6*K) (moments X K u) =
      ∑ n ∈ block X, early X K (u n) := by
  rw [dropAt,walk_moments,walk_moments,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  have hh : 6 * K = 3 * K * 2 := by omega
  have hcos (y : ℝ) : Real.cos (2 * y) = 1 - 2 * Real.sin y ^ 2 := by
    rw [Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq y]
  simp only [Int.cast_zero, zero_mul, Real.cos_zero, one_mul, Int.cast_ofNat,
    hcos, hh, pow_mul, early]
  ring

private theorem early_nn (X K : ℕ) (u : ℝ) : 0 ≤ early X K u := by
  unfold early
  exact sq_nonneg _

private theorem response_nn (X K : ℕ) (u : ℝ) : 0 ≤ response X K u := by
  unfold response
  exact sq_nonneg _

theorem response_le_early (X K : ℕ) (u : ℝ) : response X K u ≤ early X K u := by
  let t := u / (2 * K)
  have hp : |packet (width K) t| ≤ 1 := by
    unfold packet
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (width K) : (0:ℝ) ≤ width K)]
    have hl := abs_sum_le_sum_abs (fun i : ℕ => Real.cos ((2 * (i:ℝ) + 1) * t)) (range (width K))
    have hu := hl.trans (sum_le_sum fun i _ => Real.abs_cos_le_one _)
    rw [sum_const,card_range,nsmul_eq_mul,mul_one] at hu
    exact div_le_one_of_le₀ hu (Nat.cast_nonneg _)
  rw [factor]
  apply mul_le_of_le_one_right (early_nn _ _ _)
  exact (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hp)

theorem far_pair {X K : ℕ} (h : Scale X K) {u : ℝ} (hu : |u| ≤ K)
    (hg : u = 0 ∨ 1 ≤ 16 * K * |u|) :
    early X K u ≤ 1 / (X:ℝ)^2 ∧ (X:ℝ)^2 * response X K u ≤ early X K u := by
  rcases hg with rfl | hg
  · simp [early,response]
  have hk := h.hk
  have hK : (0 : ℝ) < K := by linarith
  have hx : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by have := h.hx; omega)
  let t := u / (2 * K)
  have ht : |t| = |u| / (2 * K) := by
    unfold t
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * K)]
  have hs := sin_bound (t := t) (by rw [ht, div_le_iff₀ (by positivity)]; linarith)
  have hn : 2 ≤ 2 * (width K : ℝ) * |Real.sin t| := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity))
    rw [ht]
    unfold width
    push_cast
    field_simp
    linarith
  have hb : |packet (width K) t| ≤ 1 / 2 := by
    have hh := Real.abs_sin_le_one (2 * (width K : ℝ) * t)
    rw [← packet_identity, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * width K)] at hh
    linarith [mul_le_mul_of_nonneg_right hn (abs_nonneg (packet (width K) t))]
  have hpow (r : ℕ) : |packet (width K) t| ^ (r * K) ≤ 1 / (X : ℝ) ^ r := by
    refine (pow_le_pow_left₀ (abs_nonneg _) hb _).trans ?_
    rw [div_pow, one_pow, mul_comm r K, pow_mul]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hx.le h.lower _)
  constructor
  · have hw : 16 * (K : ℝ) ≤ X := by nlinarith [h.room]
    have hprod : 16 * K * (X : ℝ) * |Real.sin t| ≤ (X : ℝ) ^ 2 := by
      refine le_trans (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one t)) ?_
      nlinarith
    change (16 * K * (X:ℝ) * Real.sin t * packet (width K) t ^ (3*K))^2 ≤ _
    rw [← sq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (by positivity : (0:ℝ) < 16*K*X)]
    refine le_trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul hprod (hpow 3) (by positivity) (by positivity)) 2) ?_
    field_simp
    exact le_rfl
  · rw [factor,mul_left_comm]
    apply mul_le_of_le_one_right (early_nn _ _ _)
    have hp : packet (width K) t ^ (2*K) ≤ 1 / (X:ℝ)^2 :=
      (le_abs_self _).trans (by rw [abs_pow]; exact hpow 2)
    exact (le_div_iff₀' (by positivity : (0:ℝ) < (X:ℝ)^2)).mp hp

theorem near_pair {X K n : ℕ} (h : Scale X K) (hn : n ∈ block X) {u : ℝ}
    (hl : 7 / 4 ≤ (n : ℝ) * u) (hu : (n : ℝ) * u ≤ 2) :
    1 ≤ response X K u ∧
      (1 - 1 / (64 * (K:ℝ))) * early X K u ≤ response X K u := by
  refine ⟨near_response h hn hl hu,?_⟩
  obtain ⟨hn1,_⟩ := mem_Ioc.mp hn
  have hk := h.hk
  have hroom := h.room
  have hx : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by have := h.hx; omega)
  have hK : (0 : ℝ) < K := by linarith
  have hn' : (X : ℝ) ≤ n := by exact_mod_cast hn1.le
  have hp : 0 < u := pos_of_mul_pos_right (by linarith : 0 < (n : ℝ) * u) (by positivity)
  have hxu : (X : ℝ) * u ≤ 2 := (mul_le_mul_of_nonneg_right hn' hp.le).trans hu
  let t := u / (2 * K)
  have ht : 2 * (width K : ℝ) * |t| ≤ 1 / (8 * K) := by
    rw [abs_of_pos (show 0 < t by unfold t; positivity)]
    unfold width t
    push_cast
    field_simp
    nlinarith only [hxu, mul_le_mul_of_nonneg_right hroom hp.le]
  have hnw : (0:ℝ) < width K := by unfold width; push_cast; positivity
  have ha : 1 - 1 / (128 * (K:ℝ)^2) ≤ packet (width K) t := by
    rw [packet, le_div_iff₀ hnw]
    have low := sum_le_sum (s := range (width K)) (fun i hi =>
      show 1 - 1 / (128 * (K:ℝ)^2) ≤ Real.cos ((2 * (i:ℝ) + 1) * t) from by
        have hi' : (i:ℝ) + 1 ≤ width K := by
          exact_mod_cast (show i + 1 ≤ width K from mem_range.mp hi)
        have he : |(2 * (i:ℝ) + 1) * t| ≤ 1 / (8 * K) := by
          rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * (i:ℝ) + 1)]
          exact (mul_le_mul_of_nonneg_right (by linarith : 2 * (i:ℝ) + 1 ≤ 2 * width K)
            (abs_nonneg t)).trans ht
        have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
        rw [sq_abs,div_pow,one_pow,mul_pow] at hh
        refine le_trans ?_ Real.one_sub_sq_div_two_le_cos
        field_simp at hh ⊢
        linarith)
    simpa only [sum_const, card_range, nsmul_eq_mul, mul_comm] using low
  have he : 1 / (128 * (K:ℝ)^2) ≤ 1 :=
    (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hb := one_add_mul_le_pow (show -2 ≤ -(1 / (128 * (K:ℝ)^2)) by linarith) (2*K)
  rw [← sub_eq_add_neg] at hb
  rw [factor,mul_comm (early X K u)]
  apply mul_le_mul_of_nonneg_right _ (early_nn _ _ _)
  refine le_trans ?_ (hb.trans (pow_le_pow_left₀ (by linarith) ha _))
  push_cast
  field_simp
  linarith

/-- The filters occur only in the proof of the separation. -/
def pairs (X : ℕ) := (block X).filter fun n => n.Prime ∧ (n + 2).Prime
def other (X : ℕ) := (block X).filter fun n => ¬(n.Prime ∧ (n + 2).Prime)

def shortSum (X K : ℕ) (u : ℕ → ℝ) (S : Finset ℕ) := ∑ n ∈ S, early X K (u n)
def longSum (X K : ℕ) (u : ℕ → ℝ) (S : Finset ℕ) := ∑ n ∈ S, response X K (u n)

/-- Exact identities for any finite data, with both summands retained. -/
theorem split (X K : ℕ) (u : ℕ → ℝ) :
    (16 * (K:ℝ) * X)^2 / 2 * dropAt K (6*K) (moments X K u) =
        shortSum X K u (pairs X) + shortSum X K u (other X) ∧
    (16 * (K:ℝ) * X)^2 / 2 * dropAt K (8*K) (moments X K u) =
        longSum X K u (pairs X) + longSum X K u (other X) := by
  rw [early_eq]
  change _ ∧ test X K (moments X K u) = _
  rw [test_eq]
  unfold shortSum longSum pairs other
  exact ⟨(sum_filter_add_sum_filter_not (block X) (fun n => n.Prime ∧ (n+2).Prime)
    (fun n => early X K (u n))).symm,
    (sum_filter_add_sum_filter_not (block X) (fun n => n.Prime ∧ (n+2).Prime)
    (fun n => response X K (u n))).symm⟩

variable {q : ℕ} [NeZero q]

private theorem at_site (grh : GRH) (χ : DirichletCharacter ℂ q) {X K n : ℕ}
    (h : Scale X K) (hq : q ≤ X + 2) (hn : n ∈ block X) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop,
      let u := delta grh χ j n
      (n.Prime ∧ (n + 2).Prime →
        3/4 ≤ response X K u ∧ (32 * (K:ℝ) - 1) * early X K u ≤ 32 * K * response X K u) ∧
      (¬(n.Prime ∧ (n + 2).Prime) →
        early X K u ≤ (3/2) / (X:ℝ)^2 ∧ (X:ℝ)^2 * response X K u ≤ early X K u + ε) := by
  obtain ⟨hnl,hnu⟩ := mem_Ioc.mp hn
  have hx := h.hx
  have h32 : 32 ≤ n := by omega
  obtain ⟨a,ha,h1⟩ := jump_limit grh (1 : DirichletCharacter ℂ 1) (m := n)
    (by omega) (by omega)
  obtain ⟨b,hb,h2⟩ := jump_limit grh χ (m := n + 2) (by omega) (by omega)
  let v := Real.log b - Real.log a
  have hc : Continuous (response X K) := by unfold response packet; fun_prop
  have hc' : Continuous (early X K) := by unfold early packet; fun_prop
  have ht : Tendsto (fun j => response X K (delta grh χ j n)) atTop (𝓝 (response X K v)) :=
    (hc.tendsto _).comp (h2.sub h1)
  have hs : Tendsto (fun j => early X K (delta grh χ j n)) atTop (𝓝 (early X K v)) :=
    (hc'.tendsto _).comp (h2.sub h1)
  obtain ⟨hit,miss⟩ := separation h32 ha hb
  by_cases hp : n.Prime ∧ (n + 2).Prime
  · obtain ⟨hl,hu⟩ := near_pair h hn (u := v) (hit hp).1 (hit hp).2
    have hk : (0:ℝ) < K := by linarith [h.hk]
    have hb' := response_le_early X K v
    field_simp at hu
    have hd : 0 < 32 * K * response X K v - (32 * (K:ℝ) - 1) * early X K v := by
      linarith only [hb',hl,hu]
    have hg := (ht.const_mul (32 * (K:ℝ))).sub (hs.const_mul (32 * (K:ℝ)-1))
    filter_upwards [ht.eventually (lt_mem_nhds
      (show 3/4 < response X K v by linarith)),hg.eventually (lt_mem_nhds hd)] with j hj hj'
    exact ⟨fun _ => ⟨hj.le,(sub_pos.mp hj').le⟩,fun hn' => (hn' hp).elim⟩
  have hal := lattice_limit grh _ (by omega : 3 ≤ n) h1
  have hbl := lattice_limit grh _ (by omega : 3 ≤ n + 2) h2
  have hlog : Real.log (n + 2 : ℕ) ≤ K :=
    (Real.log_le_log (by positivity) (by exact_mod_cast (show n + 2 ≤ 2 * X + 2 by omega) :
      (↑(n+2:ℕ):ℝ) ≤ ↑(2*X+2:ℕ))).trans h.logs
  have hgap := exponent_gap h32 h.hk hlog hal hbl (miss hp)
  obtain ⟨ha0,ha1⟩ := site_bounds hal h.hk
    ((Real.log_le_log (by positivity) (by exact_mod_cast (show n ≤ n + 2 by omega) :
        (n:ℝ) ≤ ↑(n+2:ℕ))).trans hlog)
  obtain ⟨hb0,hb1⟩ := site_bounds hbl h.hk hlog
  obtain ⟨hs1,hs2⟩ := far_pair h (u := v)
    (abs_le.mpr ⟨by unfold v; linarith,by unfold v; linarith⟩) (hgap.imp_left sub_eq_zero.mpr)
  have hx' : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hu := hs1.trans_lt (div_lt_div_of_pos_right (by norm_num : (1:ℝ) < 3/2) (by positivity))
  have hd : (X:ℝ)^2 * response X K v - early X K v < ε := by linarith
  have hg := (ht.const_mul ((X:ℝ)^2)).sub hs
  filter_upwards [hs.eventually (gt_mem_nhds hu), hg.eventually (gt_mem_nhds hd)] with j hj hj'
  exact ⟨fun hp' => (hp hp').elim,fun _ => ⟨hj.le,by
    change (X:ℝ)^2 * response X K (delta grh χ j n) - early X K (delta grh χ j n) < ε at hj'
    linarith only [hj']⟩⟩

/-- Quantitative separation at a common, finite contour index. -/
structure Separated (X K : ℕ) (u : ℕ → ℝ) : Prop where
  positive : 0 < longSum X K u (other X)
  cap : shortSum X K u (other X) < 2 / (X:ℝ)
  loss : (X:ℝ)^2 * longSum X K u (other X) < 2 * shortSum X K u (other X)
  retain : (32 * (K:ℝ) - 1) * shortSum X K u (pairs X) ≤
    32 * K * longSum X K u (pairs X)
  signal : ((pairs X).card:ℝ) * (3/4) ≤ longSum X K u (pairs X)

private theorem shorter (X K : ℕ) (u : ℕ → ℝ) (S : Finset ℕ) :
    longSum X K u S ≤ shortSum X K u S :=
  sum_le_sum fun _ _ => response_le_early _ _ _

private theorem sites_sub {X : ℕ} (hx : 32 ≤ X) : JumpNonTwin.sites X ⊆ other X := by
  intro n hn
  obtain ⟨hn,hd⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hn, fun hp => ?_⟩
  have hd' := (Nat.dvd_prime hp.2).mp hd
  have := (mem_Ioc.mp hn).1
  omega

/-- The whole background includes a strictly positive part from paper 4613.
The slack from this part absorbs the finite errors at zero-limit sites. -/
theorem background (grh : GRH) :
    ∀ᶠ X : ℕ in atTop, ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      q ≤ X + 2 → ∀ᶠ j in atTop, Separated X (order X) (delta grh χ j) := by
  filter_upwards [enough_room, JumpNonTwin.actual_bounds grh] with X h hbg
  intro q inst χ hq
  let K := order X
  let m := JumpNonTwin.margin X K
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X by have := h.hx; omega)
  have hm : 0 < m := by
    obtain ⟨j,hj⟩ := (hbg χ).exists
    exact hj.1
  let ε := m / X
  have he : 0 < ε := div_pos hm hx
  have hh := (Filter.eventually_all_finset (block X)).mpr
    (fun n hn => at_site grh χ h hq hn he)
  filter_upwards [hbg χ,hh] with j hj hsite
  let u := delta grh χ j
  have hcard : ((other X).card:ℝ) ≤ X := by
    exact_mod_cast (show (other X).card ≤ X from
      (card_le_card (show other X ⊆ block X from filter_subset _ _)).trans_eq (card_block X))
  have hb : m < longSum X K u (other X) := by
    refine hj.2.1.trans_le ?_
    exact sum_le_sum_of_subset_of_nonneg (sites_sub h.hx) (fun _ _ _ => response_nn _ _ _)
  refine ⟨hm.trans hb,?_,?_,?_,?_⟩
  · have hu : shortSum X K u (other X) ≤ ∑ _n ∈ other X, (3/2)/(X:ℝ)^2 := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hn,hd⟩ := mem_filter.mp hn
      exact ((hsite n hn).2 hd).1
    rw [sum_const,nsmul_eq_mul] at hu
    refine (hu.trans (mul_le_mul_of_nonneg_right hcard (by positivity))).trans_lt ?_
    field_simp
    <;> norm_num
  · have hu : (X:ℝ)^2 * longSum X K u (other X) ≤
        ∑ n ∈ other X, (early X K (u n) + ε) := by
      rw [longSum,mul_sum]
      apply sum_le_sum
      intro n hn
      obtain ⟨hn,hd⟩ := mem_filter.mp hn
      exact ((hsite n hn).2 hd).2
    rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hu
    have hc : ((other X).card:ℝ) * ε ≤ m := by
      refine (mul_le_mul_of_nonneg_right hcard he.le).trans ?_
      unfold ε
      field_simp
      <;> exact le_rfl
    change (X:ℝ)^2 * longSum X K u (other X) ≤
      shortSum X K u (other X) + ((other X).card:ℝ) * ε at hu
    change (X:ℝ)^2 * longSum X K u (other X) < 2 * shortSum X K u (other X)
    linarith only [hu,hc,hb,shorter X K u (other X)]
  · rw [shortSum,longSum,mul_sum,mul_sum]
    apply sum_le_sum
    intro n hn
    obtain ⟨hn,hd⟩ := mem_filter.mp hn
    exact ((hsite n hn).1 hd).2
  · rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro n hn
    obtain ⟨hn,hd⟩ := mem_filter.mp hn
    exact ((hsite n hn).1 hd).1

/-- Observable lower and upper bounds on the twin part of the long sum.
Subtracting twice the short sum divided by X² removes at least the
whole non-twin contribution. No lower bound on the twin count is used. -/
theorem bracket {X K : ℕ} {u : ℕ → ℝ} (h : Scale X K) (hs : Separated X K u) :
    let F := moments X K u
    let c := (16 * (K:ℝ) * X)^2 / 2
    0 < longSum X K u (other X) ∧
    longSum X K u (other X) < 4 / (X:ℝ)^3 ∧
    c * dropAt K (8*K) F - 2 * (c * dropAt K (6*K) F) / (X:ℝ)^2 <
        longSum X K u (pairs X) ∧
    longSum X K u (pairs X) < c * dropAt K (8*K) F := by
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X by have := h.hx; omega)
  have hp : 0 ≤ shortSum X K u (pairs X) := sum_nonneg fun _ _ => early_nn _ _ _
  obtain ⟨h1,h2⟩ := split X K u
  dsimp only
  rw [h1,h2]
  refine ⟨hs.positive,?_,?_,by linarith only [hs.positive]⟩
  · have hu := hs.cap
    rw [lt_div_iff₀ hx] at hu
    have hv := mul_lt_mul_of_pos_left hs.loss hx
    rw [lt_div_iff₀ (by positivity)]
    linarith only [hu,hv]
  · have hu : longSum X K u (other X) <
        2 * (shortSum X K u (pairs X) + shortSum X K u (other X)) / (X:ℝ)^2 := by
      rw [lt_div_iff₀ (by positivity)]
      linarith only [hs.loss,hp]
    linarith only [hu]

/-- Purely spectral observable. There are no primality filters in this definition. -/
def ratio (K : ℕ) (F : ℤ → ℝ) := dropAt K (8*K) F / dropAt K (6*K) F

/-- Ratios are controlled even when both positive quantities are very small.
The assertion concerns exact moments and makes no relative precision claim. -/
theorem ratio_bounds {X K : ℕ} {u : ℕ → ℝ} (h : Scale X K) (hs : Separated X K u) :
    let F := moments X K u
    0 < dropAt K (6*K) F ∧ 0 < ratio K F ∧ ratio K F ≤ 1 ∧
    (count (block X) = 0 → ratio K F < 2 / (X:ℝ)^2) ∧
    (0 < count (block X) → 1 - 1 / (K:ℝ) < ratio K F) := by
  let F := moments X K u
  let c := (16 * (K:ℝ) * X)^2 / 2
  let s := shortSum X K u (pairs X)
  let t := longSum X K u (pairs X)
  let a := shortSum X K u (other X)
  let b := longSum X K u (other X)
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X by have := h.hx; omega)
  have hk := h.hk
  have hk' : (0:ℝ) < K := by linarith
  have hc : 0 < c := by unfold c; positivity
  have h1 : c * dropAt K (6*K) F = s + a := (split X K u).1
  have h2 : c * dropAt K (8*K) F = t + b := (split X K u).2
  have hts : t ≤ s := shorter _ _ _ _
  have hba : b ≤ a := shorter _ _ _ _
  have hb : 0 < b := hs.positive
  have ht : 0 ≤ t := sum_nonneg fun _ _ => response_nn _ _ _
  have hd : 0 < s+a := by linarith
  have he : ratio K F = (t+b)/(s+a) := by
    rw [ratio,← h1,← h2,mul_div_mul_left _ _ hc.ne']
  change 0 < dropAt K (6*K) F ∧ 0 < ratio K F ∧ ratio K F ≤ 1 ∧
    (count (block X) = 0 → ratio K F < 2 / (X:ℝ)^2) ∧
    (0 < count (block X) → 1 - 1 / (K:ℝ) < ratio K F)
  rw [he]
  refine ⟨pos_of_mul_pos_right (h1.symm ▸ hd : 0 < c * dropAt K (6*K) F) hc.le,
    div_pos (by linarith) hd,div_le_one_of_le₀ (add_le_add hts hba) hd.le,?_,?_⟩
  · intro hz
    have he' : pairs X = ∅ := card_eq_zero.mp hz
    have hs0 : s = 0 := by simp [s,shortSum,he']
    have ht0 : t = 0 := by simp [t,longSum,he']
    rw [div_lt_div_iff₀ hd (by positivity),ht0,hs0,zero_add,zero_add,mul_comm b]
    exact hs.loss
  · intro hp
    have hc' : (1:ℝ) ≤ (↑(pairs X).card:ℝ) := by
      exact_mod_cast (show 1 ≤ (pairs X).card from hp)
    have ht' : 3/4 ≤ t := by
      have hu : ((pairs X).card:ℝ) * (3/4) ≤ t := hs.signal
      linarith
    have hr : (32 * (K:ℝ)-1) * s ≤ 32 * K * t := hs.retain
    have ha : (K:ℝ) * a ≤ 1/4 := by
      have hxk : 8 * (K:ℝ) ≤ X := by nlinarith [h.room]
      refine (mul_le_mul_of_nonneg_left hs.cap.le hk'.le).trans ?_
      field_simp
      <;> linarith
    rw [lt_div_iff₀ hd]
    field_simp
    linarith only [ht',hts,hr,ha,hb,hba,mul_pos hk' hb]

/-- For all sufficiently large blocks and allowed characters, the actual
ratio is close to zero on empty blocks and close to one on occupied blocks. -/
theorem actual_separation (grh : GRH) :
    ∀ᶠ X : ℕ in atTop, ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      q ≤ X + 2 → ∀ᶠ j in atTop,
        let K := order X
        let F := moments X K (delta grh χ j)
        0 < dropAt K (6*K) F ∧ 0 < ratio K F ∧ ratio K F ≤ 1 ∧
        (count (block X) = 0 → ratio K F < 2 / (X:ℝ)^2) ∧
        (0 < count (block X) → 1 - 1 / (K:ℝ) < ratio K F) := by
  filter_upwards [enough_room,background grh] with X h hb
  intro q inst χ hq
  filter_upwards [hb χ hq] with j hj
  exact ratio_bounds h hj

/-- The signed statistic compares two depths on the original moment grid. -/
def signedDrop (X K : ℕ) (F : ℤ → ℝ) :=
  (X:ℝ)^2 * dropAt K (8*K) F - 2 * dropAt K (6*K) F

theorem signed_grid (X K : ℕ) (F G : ℤ → ℝ)
    (he : ∀ z : ℤ, |z| ≤ 1024 * (K:ℤ)^3 + 2 → F z = G z) :
    signedDrop X K F = signedDrop X K G := by
  rw [signedDrop,signedDrop,same_grid (le_refl (8*K)) F G he,
    same_grid (show 6*K ≤ 8*K by omega) F G he]

/-- Negative on empty blocks, positive precisely above the original threshold. -/
theorem decision (grh : GRH) (χ : DirichletCharacter ℂ q) :
    ∀ᶠ X : ℕ in atTop, ∀ᶠ j in atTop,
      let K := order X
      let F := moments X K (delta grh χ j)
      (count (block X) = 0 → signedDrop X K F < 0) ∧
      (0 < signedDrop X K F ↔ 1 / (16 * (K:ℝ) * X)^2 < dropAt K (8*K) F) ∧
      (0 < signedDrop X K F ↔ 1 / 2 < measured grh χ X K j) := by
  filter_upwards [enough_room,actual_separation grh,eventually_ge_atTop q] with X h ha hq
  filter_upwards [ha χ (by omega),hit_iff grh χ h (by omega)] with j hj hc
  let K := order X
  let F := moments X K (delta grh χ j)
  have hx : (32:ℝ) ≤ X := by exact_mod_cast h.hx
  have hx' : (0:ℝ) < X := by linarith
  have hk : (2:ℝ) ≤ K := by
    have ht : (X:ℝ) ≤ (2:ℝ)^K := h.lower
    have hk : 2 ≤ K := by
      by_contra! hk
      have hu := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show K ≤ 1 by omega)
      linarith [show (2:ℝ)^1 = 2 by norm_num]
    exact_mod_cast hk
  have hk' : (0:ℝ) < K := by linarith
  have hd : 0 < dropAt K (6*K) F := hj.1
  have hneg (hz : count (block X) = 0) : signedDrop X K F < 0 := by
    have hh : ratio K F < 2 / (X:ℝ)^2 := hj.2.2.2.1 hz
    rw [ratio, div_lt_div_iff₀ hd (by positivity)] at hh
    exact sub_neg.mpr (by linarith only [hh])
  have hs : 0 < signedDrop X K F ↔ 1 / 2 < measured grh χ X K j := by
    rw [hc]
    constructor
    · exact fun hpos => Nat.pos_of_ne_zero fun hz => (hneg hz).not_gt hpos
    intro hp
    have hu : 1 - 1/(K:ℝ) < ratio K F := hj.2.2.2.2 hp
    have ha' : 1 / (K:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hk
    have hb : 2 / (X:ℝ)^2 < 1/2 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have hh : 2 / (X:ℝ)^2 < ratio K F := by linarith only [hu,ha',hb]
    rw [ratio, div_lt_div_iff₀ (by positivity) hd] at hh
    exact sub_pos.mpr (by linarith only [hh])
  refine ⟨hneg, hs.trans ?_,hs⟩
  change 1/2 < (16 * (K:ℝ) * X)^2/2 * dropAt K (8*K) F ↔
    1 / (16 * (K:ℝ) * X)^2 < dropAt K (8*K) F
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < (16 * (K:ℝ) * X)^2)]
  constructor <;> intro hv <;> linarith only [hv]

/-- Open arithmetic step. The corrected sign still has to be forced. -/
theorem signed_iff (grh : GRH) (χ : DirichletCharacter ℂ q) :
    Twins ↔ ∃ᶠ X : ℕ in atTop, ∀ᶠ j in atTop,
      0 < signedDrop X (order X) (moments X (order X) (delta grh χ j)) := by
  rw [JumpHarmonics.twins_iff grh χ]
  constructor
  · exact fun h => (h.and_eventually (decision grh χ)).mono fun _ hx =>
      (hx.1.and hx.2).mono fun _ hj => hj.2.2.2.mpr hj.1
  · exact fun h => (h.and_eventually (decision grh χ)).mono fun _ hx =>
      (hx.1.and hx.2).mono fun _ hj => hj.2.2.2.mp hj.1

/-- info: 'RiemannResearch.Analysis.JumpDropRatio.same_grid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms same_grid

/-- info: 'RiemannResearch.Analysis.JumpDropRatio.factor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms factor

/-- info: 'RiemannResearch.Analysis.JumpDropRatio.early_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms early_eq

/-- info: 'RiemannResearch.Analysis.JumpDropRatio.response_le_early' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms response_le_early

/-- info: 'RiemannResearch.Analysis.JumpDropRatio.far_pair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms far_pair

/-- info: 'RiemannResearch.Analysis.JumpDropRatio.near_pair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms near_pair

/-- info: 'RiemannResearch.Analysis.JumpDropRatio.split' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms split

/-- info: 'RiemannResearch.Analysis.JumpDropRatio.background' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms background

/-- info: 'RiemannResearch.Analysis.JumpDropRatio.bracket' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bracket

/-- info: 'RiemannResearch.Analysis.JumpDropRatio.ratio_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ratio_bounds

/-- info: 'RiemannResearch.Analysis.JumpDropRatio.actual_separation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms actual_separation

/-- info: 'RiemannResearch.Analysis.JumpDropRatio.signed_grid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signed_grid

/-- info: 'RiemannResearch.Analysis.JumpDropRatio.decision' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decision

/-- info: 'RiemannResearch.Analysis.JumpDropRatio.signed_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signed_iff

end RiemannResearch.Analysis.JumpDropRatio
