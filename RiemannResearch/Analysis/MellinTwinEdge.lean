import RiemannResearch.Analysis.MellinHighTwinBands
import RiemannResearch.Analysis.MellinTwinBands
import RiemannResearch.Analysis.TwinDeltaVariation
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.CalibratedTwins
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# A one-pair shift at the unitary soft edge

Source: user's question on the largest eigenvalue of the two Mellin bands.
Coherent addition of the two masked rows keeps exactly their signed
product. We prove the variance formula and the edge CDF test. The
random matrix limit and strict separation of the limiting CDF values
are explicit inputs to the latter, not consequences of RH.
-/
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate
namespace RiemannResearch.Analysis.MellinTwinEdge
open MellinTwinBands MellinHighTwinBands TwinPowerTransfer
open TwinDelta (delta)
open CalibratedTwins (Twins count_iff)

def base (X : ℕ) (l r : ℕ → ℂ) : ℝ :=
  ∑ n ∈ block X, (‖mask n * l n‖^2 + ‖mask (n + 2) * r (n + 2)‖^2)

def coherent (X : ℕ) (l r : ℕ → ℂ) : ℝ :=
  ∑ n ∈ block X, ‖mask n * l n + mask (n + 2) * r (n + 2)‖^2

theorem variance_identity (X : ℕ) (l r : ℕ → ℂ) :
    coherent X l r = base X l r + 2 * score X l r := by
  rw [coherent,base,score,Complex.re_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  have h (a b : ℂ) : ‖a + b‖^2 = ‖a‖^2 + ‖b‖^2 + 2 * (a * conj b).re := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  exact h _ _

theorem variance_above (X : ℕ) (l r : ℕ → ℂ) :
    base X l r + 1 < coherent X l r ↔ 1/2 < score X l r := by
  rw [variance_identity]
  constructor <;> intro h <;> linarith

theorem tall_variance {X : ℕ} (hx : 1 ≤ X) :
    Tendsto (fun T : ℝ => coherent X (strip 1 2 T) (strip 3 4 T) -
      base X (strip 1 2 T) (strip 3 4 T)) atTop (𝓝 (2 * (delta X : ℝ))) := by
  refine ((tall_limit hx).const_mul (2:ℝ)).congr fun T => ?_
  rw [variance_identity,tall]
  ring

theorem sublinear_variance {C K : ℝ} {f g : Weights} (h : Approx C K f g) :
    ∀ᶠ X : ℕ in atTop, base X (left C f X) (right C g X) + 1 <
      coherent X (left C f X) (right C g X) ↔ 0 < delta X := by
  filter_upwards [crossing h] with X hx
  exact (variance_above X _ _).trans hx

/-- d is the diagonal energy and k is the edge factor N^(2/3). -/
def scale (d q : ℝ) := Real.sqrt (1 + 2 * q / d)

def offset (d k q : ℝ) := 2 * k * (1 - 1 / scale d q)

theorem offset_eq {d : ℝ} (hd : 0 < d) (k : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    offset d k q = (4 * (k/d) * q) / (scale d q * (scale d q + 1)) := by
  have hs : 0 < scale d q := by unfold scale; positivity
  have he : scale d q ^ 2 = 1 + 2 * q / d := Real.sq_sqrt (by positivity)
  have hh : d * (scale d q ^ 2 - 1) = 2 * q := by
    rw [he]
    field_simp
    <;> ring
  unfold offset
  field_simp
  <;> nlinarith only [congrArg (fun x => 2 * k * x) hh]

theorem offset_mono {d k q r : ℝ} (hd : 0 < d) (hk : 0 ≤ k)
    (hq : 0 ≤ q) (hqr : q ≤ r) : offset d k q ≤ offset d k r := by
  have hs : 0 < scale d q := by unfold scale; positivity
  have hl : scale d q ≤ scale d r := by
    apply Real.sqrt_le_sqrt
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) hd.le)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (one_div_le_one_div_of_le hs hl) _)
    (by positivity)

theorem offset_limit {D K : ℕ → ℝ} (hd : Tendsto D atTop atTop)
    (hk : Tendsto (fun X => K X / D X) atTop (𝓝 (1/2 : ℝ))) {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun X => offset (D X) (K X) q) atTop (𝓝 q) := by
  have hv : Tendsto (fun X => (2 * q) / D X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hd
  have hs : Tendsto (fun X => scale (D X) q) atTop (𝓝 1) := by
    have h := (hv.const_add 1).sqrt
    rw [add_zero, Real.sqrt_one] at h
    exact h
  have h := (((hk.const_mul 4).mul_const q).div (hs.mul (hs.add_const 1)) (by norm_num))
  rw [show 4 * (1/2 : ℝ) * q / (1 * (1 + 1)) = q by ring] at h
  apply h.congr'
  filter_upwards [hd.eventually (eventually_gt_atTop 0)] with X hx
  exact (offset_eq hx (K X) hq).symm

/-- Only two values of the standardized upper eigenvalue CDF are needed.
At the original edge the CDF of the scaled matrix is F X (-offset ...). -/
theorem edge_iff {D K : ℕ → ℝ} (hd : Tendsto D atTop atTop)
    (hk : Tendsto (fun X => K X / D X) atTop (𝓝 (1/2 : ℝ)))
    (hk' : ∀ᶠ X in atTop, 0 ≤ K X)
    {F : ℕ → ℝ → ℝ} (hm : ∀ X, Monotone (F X))
    {a b c : ℝ} (ha : Tendsto (fun X => F X (-(1/2))) atTop (𝓝 a))
    (hb : Tendsto (fun X => F X 0) atTop (𝓝 b)) (hac : a < c) (hcb : c < b) :
    Twins ↔ ∃ᶠ X in atTop, F X (-offset (D X) (K X) (delta X)) < c := by
  have hu := (offset_limit hd hk (q:=1) zero_le_one).eventually
    (lt_mem_nhds (by norm_num : (1/2:ℝ) < 1))
  rw [← count_iff block_covers]
  constructor
  · intro h
    apply (h.and_eventually (hu.and (hk'.and
      ((hd.eventually (eventually_gt_atTop 0)).and (ha.eventually (gt_mem_nhds hac)))))).mono
    rintro X ⟨hp,h1,h2,h3,h4⟩
    have he : (1:ℝ) ≤ delta X := by exact_mod_cast (show 1 ≤ delta X from hp)
    have hl : (1/2:ℝ) < offset (D X) (K X) (delta X) :=
      lt_of_lt_of_le h1 (offset_mono h3 h2 zero_le_one he)
    exact lt_of_le_of_lt (hm X (neg_le_neg hl.le)) h4
  · intro h
    apply (h.and_eventually (hb.eventually (lt_mem_nhds hcb))).mono
    rintro X ⟨hp,hb'⟩
    change 0 < delta X
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz,offset,scale] at hp
    exact (not_lt_of_ge (le_of_lt hb')) hp

run_cmd do
  for decl in [``variance_identity,
      ``variance_above,
      ``tall_variance,
      ``sublinear_variance,
      ``offset_eq,
      ``offset_mono,
      ``offset_limit,
      ``edge_iff] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.MellinTwinEdge
end
