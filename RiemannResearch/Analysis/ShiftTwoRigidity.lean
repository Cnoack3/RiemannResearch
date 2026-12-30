import RiemannResearch.Analysis.GuinandSignedWheel
import RiemannResearch.Analysis.PrimorialProjection
import RiemannResearch.Analysis.OrdinateTailInterpolation
import RiemannResearch.Analysis.ShiftTwoBias
import RiemannResearch.Analysis.CalibratedTwins
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# Distance of the Guinand readings to columns avoiding shift two

Source: user-provided *Prime powers, zeta ordinates and the twin-prime surplus*,
pp. 16–20, 28, 30–31. We use the repository's Guinand band for the distance.
For a different off-diagonal statistic the comparison with (K)–(L) is explicit.
The sign on arbitrarily large blocks remains an arithmetic question.
-/

noncomputable section
open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction Topology
namespace RiemannResearch.Analysis.ShiftTwoBias
open OrdinateRigidity PrimorialProjection

/-- Exclude perfect powers by integer root tests, without a primality test. -/
def eligible (n : ℕ) : Prop := ∀ u j : ℕ, 2 ≤ u → 2 ≤ j → n ≠ u^j

open Classical in
def reading (X n : ℕ) : ℝ := if eligible n then 1 - guinandRow X n else 0

def primeLog (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

def window (X : ℕ) := Ioc X (2 * X + 2)

/-- One real column represents both endpoints, including starts at the right edge. -/
def avoids (X : ℕ) (z : ℕ → ℝ) : Prop :=
  ∀ n ∈ Ioc X (2 * X), z n * z (n+2) = 0

def loss (X : ℕ) (z : ℕ → ℝ) : ℝ :=
  ∑ n ∈ window X, (reading X n - z n)^2

def synthesis {H : ℝ} (s : Finset (TailIndex H)) (c : TailIndex H → ℝ) (n : ℕ) : ℝ :=
  ∑ y ∈ s, c y * component y (Real.log n)

def feasible (X : ℕ) (H : ℝ) : Set ℝ :=
  {r | ∃ (s : Finset (TailIndex H)) (c : TailIndex H → ℝ),
    avoids X (synthesis s c) ∧ loss X (synthesis s c) = r}

/-- Squared distance, with no restriction on the size of a finite synthesis. -/
def distanceSq (X : ℕ) (H : ℝ) := sInf (feasible X H)

theorem fit_window (X : ℕ) (H : ℝ) (z : ℕ → ℝ) (hz : avoids X z) :
    ∃ (s : Finset (TailIndex H)) (c : TailIndex H → ℝ),
      avoids X (synthesis s c) ∧ ∀ n ∈ window X, synthesis s c n = z n := by
  have hpos (i : ↥(window X)) : 0 < (i.val : ℝ) := by
    exact_mod_cast lt_of_le_of_lt (Nat.zero_le X) (mem_Ioc.mp i.property).1
  have hi : Function.Injective (fun i : ↥(window X) => Real.log i.val) := by
    intro i j hij
    apply Subtype.ext
    have he := Real.log_injOn_pos (hpos i) (hpos j) hij
    exact_mod_cast he
  obtain ⟨s,c,he⟩ := interpolate H _ hi (fun i => z i.val)
  have hs (n : ℕ) (hn : n ∈ window X) : synthesis s c n = z n := he ⟨n,hn⟩
  refine ⟨s,c,?_,hs⟩
  · intro n hn
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hn
    rw [hs n (mem_Ioc.mpr (by omega)), hs (n+2) (mem_Ioc.mpr (by omega))]
    exact hz n hn

/-- Arbitrary unrestricted data are the midpoint of two avoiding columns
from the same actual tail. Thus a convex lower certificate that is
nonpositive on all avoiding syntheses cannot be positive on those data. -/
theorem avoiding_midpoint (X : ℕ) (H : ℝ) (u : ℕ → ℝ) :
    ∃ (s t : Finset (TailIndex H)) (c d : TailIndex H → ℝ),
      avoids X (synthesis s c) ∧ avoids X (synthesis t d) ∧
      ∀ n ∈ window X, synthesis s c n + synthesis t d n = 2 * u n := by
  let v := fun n : ℕ => if n % 4 < 2 then 2 * u n else 0
  let w := fun n : ℕ => if n % 4 < 2 then 0 else 2 * u n
  have hv : avoids X v := by
    intro n _
    by_cases h : n % 4 < 2
    · have h' : ¬ (n + 2) % 4 < 2 := by omega
      simp only [v, if_neg h', mul_zero]
    · simp only [v, if_neg h, zero_mul]
  have hw : avoids X w := by
    intro n _
    by_cases h : n % 4 < 2
    · simp only [w, if_pos h, zero_mul]
    · have h' : (n + 2) % 4 < 2 := by omega
      simp only [w, if_pos h', mul_zero]
  obtain ⟨s,c,hs,he⟩ := fit_window X H v hv
  obtain ⟨t,d,ht,hf⟩ := fit_window X H w hw
  refine ⟨s,t,c,d,hs,ht,fun n hn => ?_⟩
  rw [he n hn,hf n hn]
  by_cases h : n % 4 < 2
  · simp only [v, w, if_pos h, add_zero]
  · simp only [v, w, if_neg h, zero_add]

theorem feasible_eq (X : ℕ) (H : ℝ) :
    feasible X H = {r | ∃ z : ℕ → ℝ, avoids X z ∧ loss X z = r} := by
  ext r
  constructor
  · rintro ⟨s,c,hs,he⟩
    exact ⟨synthesis s c,hs,he⟩
  rintro ⟨z,hz,rfl⟩
  obtain ⟨s,c,ha,hs⟩ := fit_window X H z hz
  refine ⟨s,c,ha,?_⟩
  · exact sum_congr rfl fun n hn => by rw [hs n hn]

theorem loss_le_of_avoids (X : ℕ) (H : ℝ) {z : ℕ → ℝ} (hz : avoids X z) :
    0 ≤ distanceSq X H ∧ distanceSq X H ≤ loss X z := by
  rw [distanceSq, feasible_eq]
  have hb : ∀ r ∈ {r | ∃ f, avoids X f ∧ loss X f = r}, (0 : ℝ) ≤ r := by
    rintro _ ⟨f,_,rfl⟩
    exact sum_nonneg fun _ _ => sq_nonneg _
  have hm : loss X z ∈ {r | ∃ f, avoids X f ∧ loss X f = r} := ⟨z,hz,rfl⟩
  exact ⟨le_csInf ⟨_,hm⟩ hb, csInf_le ⟨0,hb⟩ hm⟩

private theorem prime_eligible {n : ℕ} (hp : n.Prime) : eligible n :=
  (CalibratedTwins.prime_site hp.pos hp).2

theorem reading_error (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 16 ≤ X → ∀ n ∈ window X,
      |reading X n - primeLog n| ≤ C / X := by
  classical
  obtain ⟨C,hC,hb⟩ := band_error
  refine ⟨C,hC,fun X hx n hn => ?_⟩
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
  have h := hb X hx n hl hu
  rw [reading, guinand_eq_band rh, primeLog]
  by_cases hp : n.Prime
  · rw [if_pos (prime_eligible hp), if_pos hp, show 1 - band X n - Real.log n =
        -(band X n - (1 - Λ n)) by rw [vonMangoldt_apply_prime hp]; ring, abs_neg]
    exact h
  rw [if_neg hp]
  by_cases he : eligible n
  · have hpow : ¬ IsPrimePow n := by
      intro ht
      obtain ⟨p,k,hp',hk,rfl⟩ := (isPrimePow_nat_iff n).mp ht
      have hk' : k ≠ 1 := by rintro rfl; exact hp (by simpa using hp')
      exact he p k hp'.two_le (by omega) rfl
    rw [if_pos he, sub_zero, abs_sub_comm]
    simpa only [vonMangoldt_eq_zero_iff.mpr hpow, sub_zero] using h
  · rw [if_neg he, sub_self, abs_zero]
    positivity

/-- Delete precisely the starting endpoints. The companion at 2X+2 stays in view. -/
def eraseStarts (X n : ℕ) : ℝ :=
  if n ∈ Ioc X (2 * X) ∧ n.Prime ∧ (n+2).Prime then 0 else primeLog n

theorem erase_avoids (X : ℕ) : avoids X (eraseStarts X) := by
  intro n hn
  by_cases hp : n.Prime
  · by_cases hq : (n+2).Prime
    · rw [eraseStarts, if_pos ⟨hn,hp,hq⟩, zero_mul]
    · have he : eraseStarts X (n+2) = 0 := by simp [eraseStarts, primeLog, hq]
      rw [he, mul_zero]
  · have he : eraseStarts X n = 0 := by simp [eraseStarts, primeLog, hp]
    rw [he, zero_mul]

theorem removed_le_mass (X : ℕ) :
    (∑ n ∈ window X, (primeLog n - eraseStarts X n)^2) ≤ mass X := by
  let f (n : ℕ) := (primeLog n - eraseStarts X n)^2
  have he : ∑ n ∈ window X, f n = ∑ n ∈ Ioc X (2 * X), f n := by
    symm
    refine sum_subset (fun n hn => ?_) (fun n _ hn => ?_)
    · obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hn
      exact mem_Ioc.mpr (by omega)
    · unfold f eraseStarts
      rw [if_neg (fun h => hn h.1), sub_self]
      norm_num
  refine he.trans_le (sum_le_sum fun n hn => ?_)
  by_cases ht : n.Prime ∧ (n+2).Prime
  · have hn1 : (1:ℝ) ≤ n := by exact_mod_cast ht.1.pos
    have hn0 : (0:ℝ) < n := by linarith
    have hn2 : (n:ℝ) ≤ ((n+2:ℕ):ℝ) := by exact_mod_cast (Nat.le_add_right n 2)
    unfold f
    rw [eraseStarts,if_pos ⟨hn,ht⟩,if_pos ht,primeLog,if_pos ht.1,sub_zero,sq]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hn0 hn2) (Real.log_nonneg hn1)
  · simp [f,eraseStarts,ht]

/-- A family of lower bounds for the actual logarithmic pair mass.
The square on the right is the cost of a one-column fit to the spectral data. -/
theorem distance_upper (X : ℕ) (H : ℝ) {t : ℝ} (ht : 0 < t) :
    t * distanceSq X H ≤ (t + 1) * loss X primeLog + t * (t + 1) * mass X := by
  have h := (loss_le_of_avoids X H (erase_avoids X)).2
  refine (mul_le_mul_of_nonneg_left h ht.le).trans ?_
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (removed_le_mass X) (by positivity : 0 ≤ t * (t + 1))))
  unfold loss
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  nlinarith only [sq_nonneg ((reading X i - primeLog i) - t * (primeLog i - eraseStarts X i))]

private theorem small_error {X : ℕ} (hx : 16 ≤ X) {C : ℝ}
    (he : ∀ n ∈ window X, |reading X n - primeLog n| ≤ C / X) :
    loss X primeLog ≤ 2 * C^2 / X := by
  have hX : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hc : ((window X).card : ℝ) ≤ 2 * X := by
    unfold window
    rw [Nat.card_Ioc]
    exact_mod_cast (show 2 * X + 2 - X ≤ 2 * X by omega)
  calc
    _ ≤ ∑ _n ∈ window X, (C / (X:ℝ))^2 := by
      apply sum_le_sum
      intro n hn
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (he n hn) _
    _ = ((window X).card : ℝ) * (C / (X:ℝ))^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 * X * (C / (X:ℝ))^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = _ := by field_simp

theorem distance_lower {X : ℕ} (H : ℝ) {C : ℝ} (hx : 16 ≤ X)
    (he : ∀ n ∈ window X, |reading X n - primeLog n| ≤ C / X)
    (hl : C / X ≤ Real.log X) (hh : hit X) :
    (Real.log X - C / X)^2 ≤ distanceSq X H := by
  rw [distanceSq,feasible_eq]
  refine le_csInf ⟨_,eraseStarts X,erase_avoids X,rfl⟩ ?_
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨p,hp,h₁,h₂⟩ := hh
  have hzero := hz p hp
  obtain ⟨hpl,hpu⟩ := mem_Ioc.mp hp
  have step (n : ℕ) (hn : n ∈ window X) (ht : n.Prime) (h : z n = 0) :
      (Real.log X - C / X)^2 ≤ loss X z := by
    refine le_trans ?_ (single_le_sum (f := fun m => (reading X m - z m)^2)
      (fun _ _ => sq_nonneg _) hn)
    have hlog := Real.log_le_log (by exact_mod_cast (show 0 < X by omega) : (0:ℝ) < X)
      (show (X:ℝ) ≤ n by exact_mod_cast (mem_Ioc.mp hn).1.le)
    have hb := (abs_le.mp (he n hn)).1
    rw [primeLog,if_pos ht] at hb
    rw [h,sub_zero]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hl) (by linarith) _
  rcases mul_eq_zero.mp hzero with h|h
  · exact step p (mem_Ioc.mpr (by omega)) h₁ h
  · exact step (p+2) (mem_Ioc.mpr (by omega)) h₂ h

theorem frequent_hit_iff : (∃ᶠ X : ℕ in atTop, hit X) ↔ CalibratedTwins.Twins := by
  rw [frequently_atTop]
  constructor
  · intro h N
    obtain ⟨X,hX,p,hp,ht⟩ := h N
    exact ⟨p,hX.trans_lt (mem_Ioc.mp hp).1,ht⟩
  · intro h N
    obtain ⟨p,hp,ht⟩ := h (N+2)
    exact ⟨p-1,by omega,p,mem_Ioc.mpr (by omega),ht⟩

/-- Extended reals are essential because an unbounded real sequence can
have a spurious real-valued order limsup in a conditionally complete lattice. -/
def upper (D : ℕ → ℝ) : EReal := limsup (fun X => (D X : EReal)) atTop

private theorem upper_top {D : ℕ → ℝ} (ht : CalibratedTwins.Twins)
    (hl : ∀ᶠ X : ℕ in atTop, hit X → Real.log X - 2 ≤ D X) :
    upper D = ⊤ := by
  have hf := frequent_hit_iff.mpr ht
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply top_unique
  refine le_of_tendsto EReal.tendsto_coe_atTop (Eventually.of_forall fun x => ?_)
  rw [upper, limsup_eq_iInf_iSup_of_nat]
  refine le_iInf fun N => ?_
  obtain ⟨X,hx,hN,hs,hb⟩ := (hf.and_eventually ((eventually_ge_atTop N).and
    (hl.and (hlog.eventually (eventually_ge_atTop (x+2)))))).exists
  refine le_iSup_of_le X (le_iSup_of_le hN ?_)
  apply EReal.coe_le_coe_iff.mpr
  change x+2 ≤ Real.log X at hb
  linarith [hs hx]

/-- Quantitative separation uniform in every height floor. -/
theorem distance_gap (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop, ∀ H : ℝ,
      (¬ hit X → 0 ≤ distanceSq X H ∧ distanceSq X H ≤ 2 * C^2 / X) ∧
      (hit X → (Real.log X - C / X)^2 ≤ distanceSq X H) ∧
      ∀ t : ℝ, 0 < t →
        t * distanceSq X H ≤ (t+1) * (2*C^2 / X) + t*(t+1) * mass X := by
  obtain ⟨C,hC,hb⟩ := reading_error rh
  refine ⟨C,hC,?_⟩
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (16:ℕ),hlog.eventually (eventually_ge_atTop C)]
    with X hx hl
  have he := hb X hx
  have hs := small_error hx he
  have hc : C / X ≤ Real.log X :=
    (div_le_self hC (by exact_mod_cast (show 1 ≤ X by omega))).trans hl
  intro H
  refine ⟨?_,distance_lower H hx he hc,fun t ht => ?_⟩
  · intro hn
    have ha : avoids X primeLog := by
      intro n hm
      by_cases hp : n.Prime
      · have hq : ¬ (n+2).Prime := fun hq => hn ⟨n,hm,hp,hq⟩
        simp [primeLog,hq]
      · simp [primeLog,hp]
    exact ⟨(loss_le_of_avoids X H ha).1,(loss_le_of_avoids X H ha).2.trans hs⟩
  · exact (distance_upper X H ht).trans (add_le_add
      (mul_le_mul_of_nonneg_left hs (by positivity)) le_rfl)

theorem distance_limsup (rh : RiemannHypothesis) (H : ℕ → ℝ) :
    (CalibratedTwins.Twins → upper (fun X => distanceSq X (H X)) = ⊤) ∧
    (¬ CalibratedTwins.Twins → upper (fun X => distanceSq X (H X)) = 0) := by
  obtain ⟨C,hC,hg⟩ := distance_gap rh
  have htop := tendsto_natCast_atTop_atTop (R := ℝ)
  constructor
  · intro ht
    apply upper_top ht
    filter_upwards [hg,htop.eventually (eventually_ge_atTop C),
      eventually_ge_atTop (1:ℕ)] with X he hx hx1
    intro hp
    have hpos : (0:ℝ) < X := by exact_mod_cast hx1
    have hc : C / X ≤ 1 := (div_le_iff₀ hpos).mpr (by rw [one_mul]; exact hx)
    refine le_trans ?_ ((he (H X)).2.1 hp)
    nlinarith only [hc, sq_nonneg (Real.log X - C / X - 1/2)]
  · intro hn
    have h0 := not_frequently.mp (mt frequent_hit_iff.mp hn)
    have hub : Tendsto (fun X : ℕ => 2 * C^2 / X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop htop
    have hz : Tendsto (fun X : ℕ => distanceSq X (H X)) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ hub
      · filter_upwards [hg,h0] with X he hx using ((he (H X)).1 hx).1
      · filter_upwards [hg,h0] with X he hx using ((he (H X)).1 hx).2
    simpa only [upper,EReal.coe_zero] using (EReal.tendsto_coe.mpr hz).limsup_eq

/-- For the paper take D = O − B. The comparison here is exactly the
vanishing absolute remainder from (K)–(L), not a positivity assumption. -/
theorem excess_limsup {D : ℕ → ℝ}
    (he : Tendsto (fun X => D X - mass X) atTop (𝓝 0)) :
    (CalibratedTwins.Twins → upper D = ⊤) ∧
    (¬ CalibratedTwins.Twins → upper D = 0) := by
  constructor
  · intro ht
    apply upper_top ht
    filter_upwards [eventually_ge_atTop (4:ℕ),
      he.eventually (Ioi_mem_nhds (by norm_num : (-1:ℝ) < 0))] with X hx hb
    intro hh
    have hp : 0 < count X := by
      obtain ⟨p,hp,htp⟩ := hh
      exact card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,htp⟩⟩
    have hc : (1:ℝ) ≤ count X := by exact_mod_cast hp
    have hm := (le_mul_of_one_le_right (sq_nonneg (Real.log X)) hc).trans
      (mass_bounds hx).1
    change -1 < D X - mass X at hb
    nlinarith only [hb,hm,sq_nonneg (Real.log X - 1/2)]
  · intro hn
    have h0 := not_frequently.mp (mt frequent_hit_iff.mp hn)
    have hz : Tendsto D atTop (𝓝 0) := by
      refine he.congr' ?_
      filter_upwards [h0] with X hx
      rw [((weighted_gap X).resolve_right (fun h => hx h.2)).1,sub_zero]
    simpa only [upper,EReal.coe_zero] using (EReal.tendsto_coe.mpr hz).limsup_eq

theorem excess_iff_distance (rh : RiemannHypothesis) (H : ℕ → ℝ) {D : ℕ → ℝ}
    (he : Tendsto (fun X => D X - mass X) atTop (𝓝 0)) :
    upper D = upper (fun X => distanceSq X (H X)) ∧
    (0 < upper D ↔ ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p+2).Prime) := by
  change _ ∧ (0 < upper D ↔ CalibratedTwins.Twins)
  by_cases ht : CalibratedTwins.Twins
  · rw [(excess_limsup he).1 ht, (distance_limsup rh H).1 ht]
    exact ⟨rfl,iff_of_true (by simp) ht⟩
  · rw [(excess_limsup he).2 ht, (distance_limsup rh H).2 ht]
    exact ⟨rfl,iff_of_false (lt_irrefl _) ht⟩

/-- A fixed loss budget decides individual large windows, even for
height floors chosen after the window is known. -/
theorem unit_test (rh : RiemannHypothesis) :
    ∀ᶠ X : ℕ in atTop, ∀ H : ℝ, 1 < distanceSq X H ↔ hit X := by
  obtain ⟨C,hC,hg⟩ := distance_gap rh
  have htop := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp htop
  have hub : Tendsto (fun X : ℕ => 2 * C^2 / X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop htop
  filter_upwards [hg,hub.eventually (Iio_mem_nhds zero_lt_one),
    hlog.eventually (eventually_ge_atTop (C + 2)),eventually_ge_atTop (1:ℕ)]
      with X he hb hl hx
  change 2 * C^2 / X < 1 at hb
  change C + 2 ≤ Real.log X at hl
  have hc : C / X ≤ C := div_le_self hC (by exact_mod_cast hx)
  intro H
  constructor
  · intro h
    by_contra hn
    exact (not_lt_of_ge (((he H).1 hn).2.trans hb.le)) h
  · intro hh
    refine lt_of_lt_of_le ?_ ((he H).2.1 hh)
    nlinarith only [hl,hc,sq_nonneg (Real.log X - C / X - 2)]

theorem unit_test_cofinal (rh : RiemannHypothesis) (H : ℕ → ℝ) :
    (∃ᶠ X : ℕ in atTop, 1 < distanceSq X (H X)) ↔
    ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p+2).Prime := by
  change _ ↔ CalibratedTwins.Twins
  rw [← frequent_hit_iff]
  constructor
  · exact fun h => (h.and_eventually (unit_test rh)).mono fun X hx =>
      (hx.2 (H X)).mp hx.1
  · exact fun h => (h.and_eventually (unit_test rh)).mono fun X hx =>
      (hx.2 (H X)).mpr hx.1

/-- The raw distinct-index row at one width under the decomposition
of (I) and (L). Here u,v are the two gamma errors and B the background. -/
def rawRow (a b u v B : ℝ) := (a+u)*(b+v)+B

theorem dilation_deficit (a b u v B u' v' B' : ℝ) :
    7*a*b - (8*rawRow a b u' v' B' - rawRow a b u v B) =
      a*(v-8 * v') + b*(u-8 * u') + (u*v-8 * u'*v') + (B-8 * B') := by
  unfold rawRow
  ring

theorem dilation_bounds {a b u v B u' v' B' : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u') (hv : 0 ≤ v') (hB : 0 ≤ B')
    (du : 8 * u' ≤ u) (dv : 8 * v' ≤ v) (dB : 64 * B' ≤ B) :
    let F := 8*rawRow a b u' v' B' - rawRow a b u v B
    7/8 * (u*v + B) ≤ 7*a*b - F ∧ 7*a*b - F ≤ a*v + b*u + u*v + B := by
  dsimp only
  rw [dilation_deficit]
  have hp := mul_le_mul du dv (by positivity) (le_trans (by positivity) du)
  constructor
  · nlinarith only [hp, dB, mul_nonneg ha (sub_nonneg.mpr dv),
      mul_nonneg hb (sub_nonneg.mpr du)]
  · nlinarith only [mul_nonneg ha hv, mul_nonneg hb hu, mul_nonneg hu hv, hB]

/-- Positive parts only lose a bounded amount per occupied row.
Here the two-sided row estimate is the analytic input. -/
theorem dilation_block {ι : Type*} (s : Finset ι) (w F : ι → ℝ)
    {C : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (hd : ∀ i ∈ s, 0 ≤ 7 * w i - F i ∧ 7 * w i - F i ≤ C) :
    0 ≤ 7 * (∑ i ∈ s, w i) - ∑ i ∈ s, max (F i) 0 ∧
    7 * (∑ i ∈ s, w i) - ∑ i ∈ s, max (F i) 0 ≤
      ((s.filter fun i => 0 < w i).card : ℝ) * C := by
  rw [mul_sum, ← sum_sub_distrib]
  constructor
  · refine sum_nonneg fun i hi => sub_nonneg.mpr (max_le ?_ ?_)
    · exact sub_nonneg.mp (hd i hi).1
    · exact mul_nonneg (by norm_num) (hw i hi)
  · rw [← nsmul_eq_mul, ← sum_const, sum_filter]
    refine sum_le_sum fun i hi => ?_
    split
    · linarith only [(hd i hi).2, le_max_left (F i) 0]
    · rename_i hz
      linarith only [not_lt.mp hz, le_max_right (F i) 0]

run_cmd do
  for decl in [``avoiding_midpoint,``feasible_eq,``reading_error,``distance_upper,``distance_gap,
      ``unit_test,``unit_test_cofinal,``distance_limsup,``excess_limsup,``excess_iff_distance,``dilation_deficit,
      ``dilation_bounds,``dilation_block] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

end RiemannResearch.Analysis.ShiftTwoBias
end
