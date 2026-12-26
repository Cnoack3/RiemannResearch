import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.MellinWheelCrossing
import RiemannResearch.Analysis.MellinTwinResidual
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.TiltedPrimeOrdinate
import RiemannResearch.Analysis.GallagherCRTMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
# Adjacent dyadic blocks isolate one signed product

A common mask for the two blocks gives exact identities. A perturbation
less than 1 / 16 still separates twins at threshold 1 / 2.
-/

namespace RiemannResearch.Analysis.MellinTwinResidual
noncomputable section
open Filter Finset CalibratedTwins TiltedPrimeOrdinate Gallagher

open Classical in
def mask (y : ℕ) (h : ℝ) (n : ℕ) : ℝ :=
  indicator n - if valid y n then h else 0

def pairSum (y : ℕ) (h : ℝ) (t : ℕ) : ℝ :=
  ∑ n ∈ Ioc t (2 * t), mask y h n * mask y h (n + 2)

theorem sum_readout {m t : ℕ} (ht : 0 < t) (hm : m ≤ t) (y : ℕ) (h : ℝ) :
    t * gramCorr t m (mask y h) (mask y h) = pairSum y h t := by
  rw [gram_exact hm, corr, mul_div_cancel₀ _ (by positivity : (t : ℝ) ≠ 0)]
  rfl

theorem mask_zero {y n p : ℕ} (hp : p.Prime) (hpy : p ≤ y) (hpn : p ∣ n)
    (hn : y < n) (h : ℝ) : mask y h n = 0 := by
  have hv : ¬ valid y n := fun v =>
    v ⟨⟨p,hp⟩,(mem_primesThrough _ y).mpr hpy⟩ hpn
  have hx : ¬n.Prime := fun h' => hv (valid_prime h' hn)
  simp [mask, indicator, hx, hv]

theorem pair_robust {n y : ℕ} (hn : y < n) {h z : ℝ} (hl : 0 ≤ h) (hu : h ≤ 1 / 4)
    (hz : |z - mask y h n * mask y h (n + 2)| < 1 / 16) :
    1 / 2 < z ↔ n.Prime ∧ (n + 2).Prime := by
  rw [abs_lt] at hz
  by_cases hp : n.Prime
  · by_cases hq : (n + 2).Prime
    · simp only [mask, indicator, if_pos hp, if_pos hq, if_pos (valid_prime hp hn),
        if_pos (valid_prime hq (by omega : y < n + 2))] at hz
      exact iff_of_true (by nlinarith) ⟨hp,hq⟩
    · simp only [mask, indicator, if_pos hp, if_neg hq, if_pos (valid_prime hp hn)] at hz
      refine iff_of_false ?_ (fun h' => hq h'.2)
      split at hz <;> nlinarith
  · refine iff_of_false ?_ (fun h' => hp h'.1)
    by_cases hq : (n + 2).Prime
    · simp only [mask, indicator, if_neg hp, if_pos hq,
        if_pos (valid_prime hq (by omega : y < n + 2))] at hz
      split at hz <;> nlinarith
    · simp only [mask, indicator, if_neg hp, if_neg hq] at hz
      split_ifs at hz <;> nlinarith

theorem block_delta (t : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ Ioc (t + 1) (2 * (t + 1)), f n) - (∑ n ∈ Ioc t (2 * t), f n) =
      f (2 * t + 1) + f (2 * t + 2) - f (t + 1) := by
  have e : insert (t + 1) (Ioc (t + 1) (2 * (t + 1))) =
      insert (2 * t + 2) (insert (2 * t + 1) (Ioc t (2 * t))) := by
    ext n
    simp only [mem_insert, mem_Ioc]
    omega
  have he := congrArg (fun s : Finset ℕ => ∑ n ∈ s, f n) e
  simp only [sum_insert (by simp : t + 1 ∉ Ioc (t + 1) (2 * (t + 1))),
    sum_insert (by simp [mem_Ioc] : 2 * t + 2 ∉ insert (2 * t + 1) (Ioc t (2 * t))),
    sum_insert (by simp [mem_Ioc] : 2 * t + 1 ∉ Ioc t (2 * t))] at he
  linarith only [he]

theorem adjacent {y X : ℕ} (hy : 3 ≤ y) (hx : y ≤ X) (hr : X % 3 = 2) (h : ℝ) :
    pairSum y h (X + 1) - pairSum y h X =
      mask y h (2 * X + 1) * mask y h (2 * X + 1 + 2) ∧
    pairSum y h (2 * X) - pairSum y h (2 * X + 1) =
      mask y h (2 * X + 1) * mask y h (2 * X + 1 + 2) := by
  have h₁ := mask_zero Nat.prime_three hy (by omega : 3 ∣ X + 1) (by omega) h
  have h₂ := mask_zero Nat.prime_two (by omega : 2 ≤ y)
    (by omega : 2 ∣ 2 * X + 2) (by omega) h
  have h₃ := mask_zero Nat.prime_three hy
    (by omega : 3 ∣ 2 * (2 * X) + 1) (by omega) h
  have h₄ := mask_zero Nat.prime_two (by omega : 2 ≤ y)
    (by omega : 2 ∣ 2 * (2 * X) + 2) (by omega) h
  let f (n : ℕ) := mask y h n * mask y h (n + 2)
  constructor
  · simpa only [f, pairSum, h₁, h₂, zero_mul, add_zero, sub_zero] using block_delta X f
  · have he := block_delta (2 * X) f
    simp only [f, h₃, h₄, zero_mul, zero_add, zero_sub] at he
    unfold pairSum
    linarith only [he]

def scaled (m : ℕ → ℕ) (t : ℕ) : ℝ :=
  (t : ℝ) * residual m t / (Real.log t) ^ 2

def base (t n : ℕ) : ℝ := wheel (logCut t) n / Real.log t

theorem scaled_eq (m : ℕ → ℕ) {t : ℕ} (ht : 1 < t) (hm : m t ≤ t) :
    scaled m t = ∑ n ∈ Ioc t (2 * t),
      (indicator n - base t n) * (indicator (n + 2) - base t (n + 2)) := by
  have hl := Real.log_pos (by exact_mod_cast ht : (1 : ℝ) < t)
  have hp : 0 < (t : ℝ) := by positivity
  rw [scaled, residual, signedGram, gram_exact hm, corr, mul_div_cancel₀ _ hp.ne',
    Finset.sum_div]
  apply sum_congr rfl
  intro n _
  simp only [Pi.sub_apply, primeWeight, base]
  field_simp

open Classical in
/-- Transport from the actual moving wheel to a common local mask.
The correction uses only single prime indicators and known baselines. -/
def correction (y t : ℕ) (h : ℝ) : ℝ :=
  let u := fun n => if valid y n then h else 0
  ∑ n ∈ Ioc t (2 * t),
    ((base t n - u n) * indicator (n + 2) +
     (base t (n + 2) - u (n + 2)) * indicator n +
     u n * u (n + 2) - base t n * base t (n + 2))

theorem corrected_eq (m : ℕ → ℕ) {t : ℕ} (ht : 1 < t) (hm : m t ≤ t) (y : ℕ) (h : ℝ) :
    scaled m t + correction y t h = pairSum y h t := by
  rw [scaled_eq m ht hm]
  unfold correction pairSum
  try dsimp only
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro n _
  unfold mask
  ring

def difference (m : ℕ → ℕ) (X y : ℕ) (h : ℝ) : ℝ :=
  (scaled m (X + 1) + correction y (X + 1) h) - (scaled m X + correction y X h)

/-- A single-pair test with the signed statistic at both actual cutoffs.
Any reference wheel in the displayed range is allowed, even at a jump. -/
theorem moving_test (m : ℕ → ℕ) {X y : ℕ} (hy : 3 ≤ y) (hx : y ≤ X)
    (hr : X % 3 = 2) (hm : m X ≤ X) (hm' : m (X + 1) ≤ X + 1)
    {h z : ℝ} (hl : 0 ≤ h) (hu : h ≤ 1 / 4) (hz : |z - difference m X y h| < 1 / 16) :
    1 / 2 < z ↔ (2 * X + 1).Prime ∧ (2 * X + 3).Prime := by
  rw [difference, corrected_eq m (by omega) hm', corrected_eq m (by omega) hm,
    (adjacent hy hx hr h).1] at hz
  exact pair_robust (by omega : y < 2 * X + 1) hl hu hz

theorem adjacent_iff (m : ℕ → ℕ) (hm : ∀ᶠ X in atTop, m X ≤ X) :
    Twins ↔ ∃ᶠ X : ℕ in atTop, X % 3 = 2 ∧ 1 / 2 < difference m X 3 (1 / 4) := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 hm
  rw [frequently_atTop]
  have htest (X : ℕ) (hx : K ≤ X) (hx' : 3 ≤ X) (hr : X % 3 = 2) :
      1 / 2 < difference m X 3 (1 / 4) ↔ (2 * X + 1).Prime ∧ (2 * X + 3).Prime :=
    moving_test m le_rfl hx' hr (hK X hx) (hK _ (by omega))
      (by norm_num : (0 : ℝ) ≤ 1 / 4) le_rfl (by norm_num)
  constructor
  · intro ht N
    obtain ⟨p,hp,ha,hb⟩ := ht (2 * (N + K + 4))
    have hp₂ : ¬ 2 ∣ p := by
      intro hd
      rcases (Nat.dvd_prime ha).mp hd with h | h <;> omega
    have h₁ : ¬ 3 ∣ p := by
      intro hd
      rcases (Nat.dvd_prime ha).mp hd with h | h <;> omega
    have h₂ : ¬ 3 ∣ p + 2 := by
      intro hd
      rcases (Nat.dvd_prime hb).mp hd with h | h <;> omega
    have ho : p % 2 = 1 := by omega
    let X := p / 2
    have he : p = 2 * X + 1 := by dsimp [X]; omega
    have hx : X % 3 = 2 := by
      by_contra hne
      rcases (show X % 3 = 0 ∨ X % 3 = 1 by omega) with h | h
      · exact h₂ ⟨2 * (X / 3) + 1, by omega⟩
      · exact h₁ ⟨2 * (X / 3) + 1, by omega⟩
    refine ⟨X, by dsimp [X]; omega, hx, (htest X (by dsimp [X]; omega)
      (by dsimp [X]; omega) hx).mpr ?_⟩
    rw [show 2 * X + 1 = p by dsimp [X]; omega, show 2 * X + 3 = p + 2 by dsimp [X]; omega]
    exact ⟨ha,hb⟩
  · intro h N
    obtain ⟨X,hx,hr,hd⟩ := h (N + K + 3)
    exact ⟨2 * X + 1, by omega, (htest X (by omega) (by omega) hr).mp hd⟩

end
end RiemannResearch.Analysis.MellinTwinResidual

run_cmd do
  for decl in [``RiemannResearch.Analysis.MellinTwinResidual.sum_readout,
      ``RiemannResearch.Analysis.MellinTwinResidual.mask_zero,
      ``RiemannResearch.Analysis.MellinTwinResidual.pair_robust,
      ``RiemannResearch.Analysis.MellinTwinResidual.block_delta,
      ``RiemannResearch.Analysis.MellinTwinResidual.adjacent,
      ``RiemannResearch.Analysis.MellinTwinResidual.scaled_eq,
      ``RiemannResearch.Analysis.MellinTwinResidual.corrected_eq,
      ``RiemannResearch.Analysis.MellinTwinResidual.moving_test,
      ``RiemannResearch.Analysis.MellinTwinResidual.adjacent_iff] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
