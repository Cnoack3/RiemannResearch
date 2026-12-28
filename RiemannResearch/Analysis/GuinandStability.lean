import RiemannResearch.Analysis.JacobiResolventStability
import RiemannResearch.Analysis.OrdinateBandResolvent
import RiemannResearch.Analysis.GuinandPoissonProfile
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import RiemannResearch.Analysis.OrdinateConsecutive
import RiemannResearch.Analysis.GuinandSignedWheel
import RiemannResearch.Analysis.PrimorialProjection
import RiemannResearch.Analysis.PrimorialParity
import RiemannResearch.Analysis.TwinDeltaVariation
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.CalibratedTwins
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# Stability of the Guinand row and the dyadic downward variation

Source: user's tridiagonal stability question. The perturbation budget
depends on a positive integral from the rounded packet. No cofinal
positivity of the count is asserted.
-/
noncomputable section
open Filter Finset MeasureTheory ArithmeticFunction Zeta23
open scoped ArithmeticFunction
namespace RiemannResearch.Analysis.OrdinateJacobi
open PrimorialProjection TwinPowerTransfer CalibratedTwins TwinDelta

def density (P : Packet) (η x : ℝ) := P.N * (cf P.data x η P.N 0).im

def readProfile (P : Packet) (η : ℝ) (F : ℝ → ℝ) :=
  1 + ∫ x, F x * density P η x

def envelope (P : Packet) (η : ℝ) (F : ℝ → ℝ) :=
  ∫ x, |F x| * density P η x

variable {J K : Packet} {η a b s : ℝ}

theorem continuous_cf {D : Data} (hd : Edges D) (hp : 0 < η) (k j : ℕ) :
    Continuous (fun x => cf D x η k j) := by
  induction k generalizing j with
  | zero => exact continuous_const
  | succ k ih =>
    simp only [cf]
    apply Continuous.inv₀
    · have hc : Continuous (fun x => pole x η) := by
        have he : (fun x => pole x η) = fun x : ℝ => (x : ℂ) - η * Complex.I := by
          funext x
          apply Complex.ext <;> simp [pole]
        rw [he]
        fun_prop
      exact (hc.sub continuous_const).sub (continuous_const.mul (ih (j + 1)))
    · intro x
      exact norm_pos_iff.mp (hp.trans_le (denom_lower _ _ hp (hd j)
        (cf_bounds hd x hp k (j + 1)).1))

theorem density_continuous (P : Packet) (hd : Edges P.data) (hp : 0 < η) :
    Continuous (density P η) :=
  continuous_const.mul (Complex.continuous_im.comp (continuous_cf hd hp P.N 0))

theorem rounded_integrable (hn : J.N = K.N) (hc : CloseRows J.data K.data a b)
    (hp : 0 < η) (hs : 0 ≤ s) (hu : s ≤ 1) (hcost : a + b * η⁻¹ ≤ s * η)
    {F : ℝ → ℝ} (hJ : Integrable (fun x => F x * density J η x)) :
    Integrable (fun x => F x * density K η x) := by
  have hs' : CloseRows K.data J.data a b :=
    ⟨hc.right,hc.left,fun j => by rw [abs_sub_comm]; exact hc.diag j,
      fun j => by rw [abs_sub_comm]; exact hc.edge j⟩
  have hd (x : ℝ) : density K η x ≤ (1 + 2 * s) * density J η x := by
    have h := cf_relative hs' hp hs hu hcost x J.N 0
    unfold density
    rw [← hn, mul_left_comm (1 + 2 * s)]
    exact mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp h).2]) (Nat.cast_nonneg _)
  have hj (x : ℝ) : 0 ≤ density J η x :=
    mul_nonneg (Nat.cast_nonneg _) (cf_bounds hc.left x hp _ _).1
  have hk (x : ℝ) : 0 ≤ density K η x :=
    mul_nonneg (Nat.cast_nonneg _) (cf_bounds hc.right x hp _ _).1
  have he : (fun x => F x * density K η x) =
      fun x => (F x * density J η x) * (density K η x / density J η x) := by
    funext x
    by_cases h : density J η x = 0
    · have hz := hd x
      rw [h,mul_zero] at hz
      simp [le_antisymm hz (hk x)]
    · field_simp
  refine (hJ.norm.const_mul (1 + 2 * s)).mono' ?_ (Eventually.of_forall fun x => ?_)
  · rw [he]
    exact hJ.aestronglyMeasurable.mul
      ((density_continuous K hc.right hp).measurable.div
        (density_continuous J hc.left hp).measurable).aestronglyMeasurable
  · simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hj x), abs_of_nonneg (hk x)]
    rw [mul_left_comm (1 + 2 * s)]
    exact mul_le_mul_of_nonneg_left (hd x) (abs_nonneg _)

theorem profile_stability (hn : J.N = K.N) (hc : CloseRows J.data K.data a b)
    (hp : 0 < η) (hs : 0 ≤ s) (hu : s ≤ 1) (hcost : a + b * η⁻¹ ≤ s * η)
    {F : ℝ → ℝ} (hJ : Integrable (fun x => F x * density J η x))
    (hK : Integrable (fun x => F x * density K η x)) :
    |readProfile K η F - readProfile J η F| ≤ 2*s*envelope K η F := by
  have hnK (x : ℝ) : 0 ≤ density K η x :=
    mul_nonneg (Nat.cast_nonneg _) (cf_bounds hc.right x hp _ _).1
  have hi : Integrable (fun x => |F x| * density K η x) := by
    refine hK.abs.congr (Eventually.of_forall fun x => ?_)
    simp only [abs_mul,abs_of_nonneg (hnK x)]
  unfold readProfile envelope
  rw [add_sub_add_left_eq_sub, abs_sub_comm, ← integral_sub hJ hK, ← integral_const_mul,
    ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hi.const_mul (2*s))
  filter_upwards with x
  have hh := cf_relative hc hp hs hu hcost x K.N 0
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
  unfold density
  rw [hn, ← mul_sub (K.N : ℝ),abs_mul,abs_of_nonneg (Nat.cast_nonneg K.N : (0:ℝ) ≤ K.N)]
  have h := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg K.N)) (abs_nonneg (F x))
  exact h.trans_eq (by ring)

def Detect (r : ℕ → ℝ) (n : ℕ) := 0 < clippedLog r n

def detectedGap (r : ℕ → ℝ) (p q : ℕ) :=
  p < q ∧ Detect r p ∧ Detect r q ∧ ∀ m, p < m → m < q → ¬ Detect r m

open scoped Classical in
def detectedDrop (r : ℕ → ℝ) (n : ℕ) : ℕ :=
  if detectedGap r n (n+2) then 1 else 0

structure Recovered (X : ℕ) (r : ℕ → ℝ) : Prop where
  clips : ∀ n, X < n → n ≤ 2*X+2 → clippedLog r n = if n.Prime then Λ n else 0
  primes : ∀ n, X < n → n ≤ 2*X+2 → (Detect r n ↔ n.Prime)
  gaps : ∀ p q, X < p → q ≤ 2*X+2 → (detectedGap r p q ↔ consecutive p q)
  drops : ∀ n ∈ block X, detectedDrop r n = down n
  count_eq : (∑ n ∈ block X, detectedDrop r n) = delta X

theorem recover_of_error {X : ℕ} (hx : 3 ≤ X) {r : ℕ → ℝ} {e : ℝ}
    (he : RowError X r e) (hm : 8 * e ≤ Real.log X) : Recovered X r := by
  have hclip := fun n (hn : X < n) (hu : n ≤ 2*X+2) =>
    clippedLog_eq (by omega : 1 < X) he hm hn hu
  have hp (n : ℕ) (hn : X < n) (hu : n ≤ 2*X+2) : Detect r n ↔ n.Prime := by
    rw [Detect,hclip n hn hu]
    by_cases h : n.Prime
    · have hl := Real.log_pos (by exact_mod_cast h.one_lt : (1:ℝ) < n)
      simp [h,vonMangoldt_apply_prime h,hl]
    · simp [h]
  have hg (p q : ℕ) (hl : X < p) (hu : q ≤ 2*X+2) :
      detectedGap r p q ↔ consecutive p q := by
    by_cases h : p < q
    · rw [detectedGap,consecutive,hp p hl (by omega),hp q (by omega) hu]
      exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        forall_congr' fun m => forall_congr' fun hpm => forall_congr' fun hmq =>
          not_congr (hp m (by omega) (by omega))
    · simp [detectedGap,consecutive,h]
  have hd (n : ℕ) (hn : n ∈ block X) : detectedDrop r n = down n := by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    rw [down_eq (by omega)]
    simp only [detectedDrop,bit,hg n (n+2) hl (by omega),consecutive_two (by omega : 2 < n)]
  exact ⟨hclip,hp,hg,hd,(sum_congr rfl hd).trans (down_sum hx)⟩

theorem density_encode {ι : Type} [Fintype ι] (y : ι → ℝ) (hp : 0 < η) (x : ℝ) :
    density (encode y) η x = ∑ i, ((pole x η - y i)⁻¹).im := by
  have h := congrArg Complex.im (packet_cf y x hp)
  simpa [density,Complex.im_sum] using h

def payoff (X : ℕ) (η : ℝ) (n : ℕ) := profile (window X n) η

theorem exact_profile {X n : ℕ} (hx : 16 ≤ X) (hl : X < n) (hu : n ≤ 2 * X + 2)
    (hp : 0 < η) :
    Integrable (fun x => payoff X η n x * density (bandPacket X) η x) ∧
    readProfile (bandPacket X) η (payoff X η n) = guinandRow X n := by
  obtain ⟨hf,hc⟩ := window_props hx hl hu
  let W := fun (i : BandCopy X) (x : ℝ) =>
    payoff X η n x * ((pole x η - bandOrd X i)⁻¹).im
  have hi (i : BandCopy X) (_ : i ∈ univ) : Integrable (W i) :=
    (profile_atom _ hf hc (bandOrd X i) hp).1
  have he (i : BandCopy X) : (∫ x, W i x) = freeWave X n (bandOrd X i) :=
    (profile_atom _ hf hc (bandOrd X i) hp).2.trans (window_ft hx hl _)
  have ha : (fun x => payoff X η n x * density (bandPacket X) η x) =
      fun x => ∑ i, W i x := by
    funext x
    rw [bandPacket,density_encode _ hp,mul_sum]
  unfold readProfile
  rw [ha,integral_finsetSum _ hi,band_only]
  exact ⟨integrable_finsetSum _ hi, congrArg (1 + ·) (sum_congr rfl fun i _ => he i)⟩

theorem split_cost (hp : 0 < η) (ha : a ≤ s * η / 2) (hb : b ≤ s * η^2 / 2) :
    a + b * η⁻¹ ≤ s * η := by
  have hi := mul_le_mul_of_nonneg_right hb (inv_nonneg.mpr hp.le)
  refine (add_le_add ha hi).trans_eq ?_
  field_simp <;> ring

theorem perturb_recovery {X : ℕ} (hx : 16 ≤ X) {e D : ℝ}
    (he : RowError X (guinandRow X) e)
    (hn : (bandPacket X).N = K.N)
    (hc : CloseRows (bandPacket X).data K.data a b)
    (hp : 0 < η) (hs : 0 ≤ s) (hu : s ≤ 1) (hcost : a + b * η⁻¹ ≤ s * η)
    (hD : ∀ n, X < n → n ≤ 2 * X + 2 → envelope K η (payoff X η n) ≤ D)
    {r : ℕ → ℝ} {q : ℝ}
    (hq : ∀ n, X < n → n ≤ 2 * X + 2 → |r n - readProfile K η (payoff X η n)| ≤ q)
    (hmargin : 8 * (e + 2 * s * D + q) ≤ Real.log X) :
    Recovered X r := by
  refine recover_of_error (by omega) ?_ hmargin
  intro n hl hr
  obtain ⟨hi,ha⟩ := exact_profile hx hl hr hp
  have h := profile_stability hn hc hp hs hu hcost hi (rounded_integrable hn hc hp hs hu hcost hi)
  rw [ha] at h
  rw [add_comm _ q]
  refine (abs_sub_le _ (readProfile K η (payoff X η n)) _).trans
    (add_le_add (hq n hl hr) ?_)
  refine (abs_sub_le _ (guinandRow X n) _).trans ?_
  rw [add_comm e]
  exact add_le_add (h.trans (mul_le_mul_of_nonneg_left (hD n hl hr) (by positivity)))
    (he n hl hr)

theorem stable_under_rh (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 16 ≤ X → ∀ (P : Packet) (η a b s D : ℝ),
      (bandPacket X).N = P.N → CloseRows (bandPacket X).data P.data a b →
      0 < η → 0 ≤ s → s ≤ 1 → a + b * η⁻¹ ≤ s * η →
      (∀ n, X < n → n ≤ 2 * X + 2 → envelope P η (payoff X η n) ≤ D) →
      8 * (C / X + 2 * s * D) ≤ Real.log X →
      Recovered X (fun n => readProfile P η (payoff X η n)) := by
  obtain ⟨C,hC,hb⟩ := band_error
  refine ⟨C,hC,?_⟩
  intro X hx P η a b s D hn hc hp hs hu ho hd hm
  have he : RowError X (guinandRow X) (C / X) := by
    rw [guinand_eq_band rh]
    exact hb X hx
  refine perturb_recovery hx he hn hc hp hs hu ho hd (q := 0) ?_ ?_
  · intro n _ _
    simp
  · simpa using hm

run_cmd do
  for decl in [``rounded_integrable,
      ``profile_stability,
      ``recover_of_error,
      ``exact_profile,
      ``split_cost,
      ``perturb_recovery,
      ``stable_under_rh] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.OrdinateJacobi
end
