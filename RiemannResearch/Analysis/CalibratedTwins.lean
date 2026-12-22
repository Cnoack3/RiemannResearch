import RiemannResearch.Analysis.CommonSparseMargin
import RiemannResearch.RH.ChebyshevMidpoint
import RiemannResearch.Analysis.PrimeParetoInversion
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import RiemannResearch.Analysis.CalibratedMultiplicity
import RiemannResearch.Analysis.PrimeMultiplicity
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Calibrated prime minors in the signed twin band

Source: user-provided Prime Bands and Zeta Multiplicity, pp. 2–3.
The transform H, band height and interpolation sites are parameters. The
tested explicit formula and a tail estimate are separate analytic inputs.
-/
noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.CalibratedTwins
open ActualZeroOrdinate PrimePareto RiemannResearch.RH.ChebyshevMidpoint

def indicator (n : ℕ) : ℝ := if n.Prime then 1 else 0

def score (I : Finset ℕ) (r : ℕ → ℝ) : ℝ :=
  ∑ n ∈ I, r n * r (n + 2)

def count (I : Finset ℕ) := (I.filter (fun n => n.Prime ∧ (n + 2).Prime)).card

theorem score_exact (I : Finset ℕ) : score I indicator = (count I : ℝ) := by
  unfold score count
  have h (n : ℕ) : indicator n * indicator (n + 2) =
      if n.Prime ∧ (n + 2).Prime then (1 : ℝ) else 0 := by
    by_cases hp : n.Prime <;> simp [indicator, hp]
  simp_rw [h]
  simp

theorem signed_error (I : Finset ℕ) (r : ℕ → ℝ) :
    score I r - (count I : ℝ) =
      ∑ n ∈ I, ((r n - indicator n) * indicator (n + 2) +
        indicator n * (r (n + 2) - indicator (n + 2)) +
        (r n - indicator n) * (r (n + 2) - indicator (n + 2))) := by
  rw [← score_exact, score, score, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun n _ => by ring

/-- Only genuine prime powers need to be excluded on composite sites. -/
def Valid (n : ℕ) : Prop := 1 < n ∧ (IsPrimePow n → n.Prime)

theorem jump_indicator {n : ℕ} (hv : Valid n) :
    (psiNat n - psiNat (n-1)) / Real.log n = indicator n := by
  rw [CalibratedMultiplicity.psi_jump, indicator]
  split
  · next hp =>
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
      exact div_self (Real.log_pos (by exact_mod_cast hv.1)).ne'
  · next hp =>
      rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (mt hv.2 hp), zero_div]

def poly (S : Finset ℕ) (n : ℕ) (y : ℝ) :=
  ∏ m ∈ S.erase n, (1 - y / (Real.log m - Real.log n))

/-- The envelope can include modulation and the compact cutoff. -/
def tested (S : Finset ℕ) (w : ℕ → ℕ → ℝ) (n : ℕ) :=
  ∑ m ∈ S, poly S n (Real.log m - Real.log n) * w n m * (psiNat m - psiNat (m-1))

theorem tested_eq {S : Finset ℕ} (hs : ∀ m ∈ S, 0 < m)
    {w : ℕ → ℕ → ℝ} {n : ℕ} (hn : n ∈ S) (hw : w n n = 1) :
    tested S w n = psiNat n - psiNat (n-1) := by
  unfold tested
  rw [Finset.sum_eq_single_of_mem n hn]
  · simp [poly, hw]
  · intro m hm hmn
    have hd : Real.log m - Real.log n ≠ 0 := by
      apply sub_ne_zero.mpr
      intro he
      have ee := Real.log_injOn_pos (show (0 : ℝ) < m by exact_mod_cast hs m hm)
        (show (0 : ℝ) < n by exact_mod_cast hs n hn) he
      exact hmn (by exact_mod_cast ee)
    have hz : poly S n (Real.log m - Real.log n) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hmn, hm⟩)
      simp [hd]
    rw [hz, zero_mul, zero_mul]

/-- The signed remainder is retained through normalization. -/
theorem normalized_error {S : Finset ℕ} (hs : ∀ m ∈ S, 0 < m)
    {w : ℕ → ℕ → ℝ} {n : ℕ} (hn : n ∈ S) (hw : w n n = 1) (hv : Valid n)
    {R E : ℝ} (hf : tested S w n = R + E) :
    R / Real.log n - indicator n = -(E / Real.log n) := by
  rw [← jump_indicator hv, ← tested_eq hs hn hw, hf, add_div]
  ring

theorem score_bound (I : Finset ℕ) (r : ℕ → ℝ) {δ : ℝ}
    (he : ∀ n ∈ I, |r n - indicator n| ≤ δ ∧
      |r (n + 2) - indicator (n + 2)| ≤ δ) :
    |score I r - (count I : ℝ)| ≤ I.card * (δ * (2 + δ)) := by
  have hi (n : ℕ) : |indicator n| ≤ 1 := by
    unfold indicator
    split <;> norm_num
  rw [signed_error]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro n hn
  obtain ⟨h, k⟩ := he n hn
  have hd := (abs_nonneg _).trans h
  refine (abs_add_le _ _).trans ?_
  have ha := (abs_add_le ((r n - indicator n) * indicator (n + 2))
    (indicator n * (r (n + 2) - indicator (n + 2))))
  rw [abs_mul, abs_mul] at ha
  rw [abs_mul (r n - indicator n)]
  linarith [mul_le_mul h (hi (n + 2)) (abs_nonneg _) hd,
    mul_le_mul (hi n) k (abs_nonneg _) zero_le_one, mul_le_mul h k (abs_nonneg _) hd]

/-- An arbitrary sieve may discard starts, but must retain every actual pair. -/
def Covers (I : ℕ → Finset ℕ) : Prop :=
  ∀ᶠ X in atTop, (∀ n ∈ I X, X < n) ∧
    (∀ p : ℕ, X < p → p ≤ 2 * X → p.Prime → (p+2).Prime → p ∈ I X)


/-- Sieve at the sixteenth root, excluding proper powers at the test sites.
For X ≥ 1, the guard q ≤ X follows from q^16 ≤ X. -/
def Site (X n : ℕ) : Prop :=
  (∀ q : ℕ, q.Prime → q ≤ X → q^16 ≤ X → ¬ q ∣ n) ∧
  (∀ u j : ℕ, 2 ≤ u → 2 ≤ j → n ≠ u^j)

theorem prime_site {X n : ℕ} (hx : X < n) (hp : n.Prime) : Site X n := by
  constructor
  · intro q hq hle _ hd
    rcases (Nat.dvd_prime hp).mp hd with h | h
    · exact hq.ne_one h
    · omega
  · intro u j hu hj he
    have hd : u ∣ n := by
      rw [he]
      exact dvd_pow_self _ (by omega)
    rcases (Nat.dvd_prime hp).mp hd with h | h
    · omega
    · subst u
      have hl : n^1 < n^j := pow_lt_pow_right₀ (by omega) (by omega)
      rw [pow_one, ← he] at hl
      exact lt_irrefl _ hl

def sites (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc X (2*X)).filter fun n => Site X n ∧ Site X (n + 2)

theorem sites_covers : Covers sites := by
  classical
  apply Eventually.of_forall
  intro X
  constructor
  · intro n hn
    exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
  · intro p h1 h2 hp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h1,h2⟩, prime_site h1 hp,
      prime_site (by omega) hq⟩

theorem sites_card (X : ℕ) : (sites X).card ≤ X := by
  classical
  have h : (sites X).card ≤ (Finset.Ioc X (2*X)).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  rw [Nat.card_Ioc] at h
  omega

def Twins : Prop := ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p+2).Prime

theorem count_iff {I : ℕ → Finset ℕ} (hc : Covers I) :
    (∃ᶠ X in atTop, 0 < count (I X)) ↔ Twins := by
  constructor
  · intro h N
    obtain ⟨X, hX, ⟨hs, _⟩, hx⟩ := (h.and_eventually (hc.and (eventually_ge_atTop N))).exists
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hX
    obtain ⟨hmem, ht⟩ := Finset.mem_filter.mp hp
    exact ⟨p, hx.trans_lt (hs p hmem), ht⟩
  · intro h
    obtain ⟨M, hm⟩ := eventually_atTop.1 hc
    apply frequently_atTop.2
    intro N
    obtain ⟨p, hp, h1, h2⟩ := h (N + M + 2)
    refine ⟨p-1, by omega, Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨?_, h1, h2⟩⟩⟩
    exact (hm (p-1) (by omega)).2 p (by omega) (by omega) h1 h2

theorem threshold_iff {I : ℕ → Finset ℕ} (hc : Covers I) (r : ℕ → ℕ → ℝ)
    (he : ∀ᶠ X in atTop, |score (I X) (r X) - (count (I X) : ℝ)| < 1 / 2) :
    (∃ᶠ X in atTop, 1 / 2 < score (I X) (r X)) ↔ Twins := by
  rw [← count_iff hc]
  constructor
  · intro h
    apply (h.and_eventually he).mono
    rintro X ⟨hx, hm⟩
    by_contra! hn
    have hu := (abs_lt.mp hm).2
    rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero] at hu
    linarith
  · intro h
    apply (h.and_eventually he).mono
    rintro X ⟨hx, hm⟩
    have h1 : (1 : ℝ) ≤ count (I X) := by exact_mod_cast (show 1 ≤ count (I X) from hx)
    linarith [(abs_lt.mp hm).1]

theorem ordinary_primes (N : ℕ) : ∃ p > N, p.Prime := by
  obtain ⟨p, hp, h⟩ := Nat.exists_infinite_primes (N+1)
  exact ⟨p, hp, h⟩


/-- The real summand of R_X, before logarithmic normalization.
Each copy has its own term, including at a repeated ordinate. -/
def wave (T : ℝ) (H : ℕ → ℂ → ℂ) (n : ℕ) (i : Copies (2 * T)) : ℝ :=
  if T < copyOrdinate (2 * T) i then
    -((n : ℂ) ^ i.1.val * H n (i.1.val - ((3 : ℂ) * T / 2) * Complex.I)).re
  else 0

def reading (T : ℝ) (H : ℕ → ℂ → ℂ) (n : ℕ) : ℝ :=
  (∑ i : Copies (2 * T), wave T H n i) / Real.log n

def mixed (I : Finset ℕ) (T : ℝ) (H : ℕ → ℂ → ℂ) (K : ℝ → ℝ) : ℝ :=
  ∑ n ∈ I, ∑ i : Copies (2 * T), ∑ j : Copies (2 * T),
    (wave T H n i / Real.log n) * (wave T H (n + 2) j / Real.log (n + 2)) *
      K (copyOrdinate (2 * T) i - copyOrdinate (2 * T) j)

theorem mixed_one (I : Finset ℕ) (T : ℝ) (H : ℕ → ℂ → ℂ) :
    mixed I T H (fun _ => 1) = score I (reading T H) := by
  simp only [mixed, score, reading, Finset.sum_div, mul_one, Nat.cast_add, Nat.cast_ofNat]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem mixed_split (I : Finset ℕ) (T : ℝ) (H : ℕ → ℂ → ℂ) (b a : ℝ) (r : ℕ) :
    score I (reading T H) =
      mixed I T H (fun d => 1 - phaseLoss b a d ^ r) +
      mixed I T H (fun d => phaseLoss b a d ^ r) := by
  rw [← mixed_one]
  simp only [mixed, ← Finset.sum_add_distrib, ← mul_add, sub_add_cancel]

/-- Keep the signed mixed weights and allow the degree to tend to infinity
at each fixed X. This is not an interchange of limits. -/
theorem mixed_limit (I : Finset ℕ) (T : ℝ) (H : ℕ → ℂ → ℂ)
    {b a : ℝ} (hb : b ≠ 0) (ha : 0 < a) :
    Tendsto (fun r : ℕ => mixed I T H (fun d => 1 - phaseLoss b a d ^ r))
      atTop (𝓝 (score I (reading T H))) := by
  have hk (d : ℝ) : Tendsto (fun r : ℕ => 1 - phaseLoss b a d ^ r) atTop (𝓝 1) := by
    have hl : phaseLoss b a d < 1 := by
      rw [phaseLoss_eq hb ha, transform, div_lt_one (by positivity)]
      linarith [sq_pos_of_pos ha]
    have hn : 0 ≤ phaseLoss b a d := by rw [phaseLoss_eq hb ha, transform]; positivity
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hn hl).const_sub 1
  rw [← mixed_one]
  unfold mixed
  apply tendsto_finsetSum
  intro n _
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  exact (hk _).const_mul _


theorem half_loss {b T : ℝ} (hb : b ≠ 0) (ht : 0 < T) {x y : ℝ}
    (hx : T < x) (hy : T < y) (ux : x ≤ 2 * T) (uy : y ≤ 2 * T) :
    |phaseLoss b T (x-y)| ≤ 1/2 := by
  have hd : (x-y)^2 ≤ T^2 := sq_le_sq' (by linarith) (by linarith)
  rw [phaseLoss_eq hb ht, transform, abs_of_nonneg (by positivity),
    div_le_iff₀ (by positivity)]
  linarith

def variation (I : Finset ℕ) (T : ℝ) (H : ℕ → ℂ → ℂ) : ℝ :=
  ∑ n ∈ I, ∑ i : Copies (2 * T), ∑ j : Copies (2 * T),
    |(wave T H n i / Real.log n) * (wave T H (n + 2) j / Real.log (n + 2))|

/-- Exponential degree saving, with no uniformity assumed for the weights. -/
theorem power_bound (I : Finset ℕ) (H : ℕ → ℂ → ℂ) {b T : ℝ}
    (hb : b ≠ 0) (ht : 0 < T) (r : ℕ) :
    |mixed I T H (fun d => phaseLoss b T d ^ r)| ≤ variation I T H * (1/2)^r := by
  unfold mixed variation
  simp only [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  by_cases hi : T < copyOrdinate (2 * T) i
  · by_cases hj : T < copyOrdinate (2 * T) j
    · rw [abs_mul, abs_pow]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact pow_le_pow_left₀ (abs_nonneg _)
        (half_loss hb ht hi hj (mem_cutoff.mp i.1.property).2.2
          (mem_cutoff.mp j.1.property).2.2) _
    · simp [wave, hj]
  · simp [wave, hi]

/-- A finite-degree lower certificate in a single window. -/
theorem finite_test (I : Finset ℕ) (H : ℕ → ℂ → ℂ) {b T : ℝ}
    (hb : b ≠ 0) (ht : 0 < T) :
    1/2 < score I (reading T H) ↔ ∃ r : ℕ,
      1/2 + variation I T H * (1/2)^r < mixed I T H (fun d => 1 - phaseLoss b T d ^ r) := by
  constructor
  · intro hs
    have hv : Tendsto (fun r : ℕ => 1/2 + variation I T H * (1/2)^r)
        atTop (𝓝 (1/2 : ℝ)) := by
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one
        (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
      simpa only [mul_zero, add_zero] using
        (h.const_mul (variation I T H)).const_add (1/2 : ℝ)
    exact (hv.eventually_lt (mixed_limit I T H hb ht) hs).exists
  · rintro ⟨r, hr⟩
    have he := (abs_le.mp (power_bound I H hb ht r)).1
    linarith [mixed_split I T H b T r]

theorem site_valid {X n : ℕ} (h : Site X n) (hn : 1 < n) : Valid n := by
  refine ⟨hn, ?_⟩
  intro hp
  obtain ⟨q, k, hq, hk, he⟩ := (isPrimePow_nat_iff n).mp hp
  by_cases h1 : k = 1
  · rw [h1, pow_one] at he
    exact he ▸ hq
  · exact (h.2 q k hq.two_le (by omega) he.symm).elim

/-- A sufficient absolute budget for the actual sieved score. -/
theorem budget {X : ℕ} (hx : 1 ≤ X) :
    (sites X).card * ((1 / (8 * (X : ℝ))) * (2 + 1 / (8 * (X : ℝ)))) < 1/2 := by
  have h : (1 : ℝ) ≤ X := by exact_mod_cast hx
  have h0 : 0 < (X : ℝ) := by linarith
  have hc : ((sites X).card : ℝ) ≤ X := by exact_mod_cast sites_card X
  have hd : 1 / (8 * (X : ℝ)) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have he : (X : ℝ) * (1 / (8 * (X : ℝ))) = 1/8 := by field_simp
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_lt ?_
  rw [← mul_assoc, he]
  linarith

def JumpEstimate (T : ℕ → ℝ) (H : ℕ → ℕ → ℂ → ℂ) : Prop :=
  ∀ᶠ X in atTop, ∀ n : ℕ, X < n → n ≤ 2*X+2 → Site X n →
    |reading (T X) (H X) n - (psiNat n - psiNat (n-1)) / Real.log n| ≤ 1 / (8 * (X : ℝ))

theorem sites_iff {T : ℕ → ℝ} {H : ℕ → ℕ → ℂ → ℂ} (hj : JumpEstimate T H) :
    (∃ᶠ X in atTop, 1/2 < score (sites X) (reading (T X) (H X))) ↔ Twins := by
  classical
  apply threshold_iff sites_covers (fun X => reading (T X) (H X))
  filter_upwards [hj, eventually_ge_atTop 1] with X hX hx
  refine (score_bound _ _ ?_).trans_lt (budget hx)
  intro n hn
  obtain ⟨hi, h1, h2⟩ := Finset.mem_filter.mp hn
  obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hi
  rw [← jump_indicator (site_valid h1 (by omega)), ← jump_indicator (site_valid h2 (by omega))]
  exact ⟨hX n hl (by omega) h1, hX (n + 2) (by omega) (by omega) h2⟩

/-- Inputs needed at a single site when applying the tested explicit formula. -/
def Local (S : Finset ℕ) (w : ℕ → ℕ → ℝ) (T : ℝ) (H : ℕ → ℂ → ℂ)
    (E : ℕ → ℝ) (δ : ℝ) (n : ℕ) : Prop :=
  n ∈ S ∧ w n n = 1 ∧ Valid n ∧
  tested S w n = (∑ i : Copies (2 * T), wave T H n i) + E n ∧
  |E n / Real.log n| ≤ δ

theorem local_bound {S : Finset ℕ} (hs : ∀ m ∈ S, 0 < m) {w : ℕ → ℕ → ℝ}
    {T : ℝ} {H : ℕ → ℂ → ℂ} {E : ℕ → ℝ} {δ : ℝ} {n : ℕ}
    (h : Local S w T H E δ n) : |reading T H n - indicator n| ≤ δ := by
  obtain ⟨hn, hw, hv, hf, he⟩ := h
  rw [reading, normalized_error hs hn hw hv hf, abs_neg]
  exact he

def BandControl (I : ℕ → Finset ℕ) (T : ℕ → ℝ) (H : ℕ → ℕ → ℂ → ℂ) : Prop :=
  ∀ᶠ X in atTop, ∃ (S : Finset ℕ) (w : ℕ → ℕ → ℝ) (E : ℕ → ℝ) (δ : ℝ),
    (∀ m ∈ S, 0 < m) ∧ (I X).card * (δ * (2 + δ)) < 1/2 ∧
    ∀ n ∈ I X, Local S w (T X) (H X) E δ n ∧ Local S w (T X) (H X) E δ (n + 2)

variable {I : ℕ → Finset ℕ} {T : ℕ → ℝ} {H : ℕ → ℕ → ℂ → ℂ}

theorem half_error (h : BandControl I T H) :
    ∀ᶠ X in atTop, |score (I X) (reading (T X) (H X)) - (count (I X) : ℝ)| < 1/2 := by
  filter_upwards [h] with X hx
  obtain ⟨S, w, E, δ, hs, hd, he⟩ := hx
  refine (score_bound _ _ (δ := δ) ?_).trans_lt hd
  intro n hn
  exact ⟨local_bound hs (he n hn).1, local_bound hs (he n hn).2⟩

theorem band_iff (hc : Covers I) (h : BandControl I T H) :
    (∃ᶠ X in atTop, 1 / 2 < score (I X) (reading (T X) (H X))) ↔ Twins :=
  threshold_iff hc _ (half_error h)

open OneOrdinate.Common in
theorem common_iff (rh : RiemannHypothesis) (hc : Covers I) (h : BandControl I T H) :
    (∃ᶠ X in atTop, 1 / 2 < score (I X) (reading (T X) (H X))) ↔
      ∃ᶠ x : ℝ in atTop, 1/2 < cross (primeHeight x) (lower x) (upper x) :=
  (band_iff hc h).trans (prime_wave_iff rh)

theorem mixed_iff (hc : Covers I) (h : BandControl I T H)
    {b a : ℝ} (hb : b ≠ 0) (ha : 0 < a) :
    (∃ᶠ X in atTop, ∀ᶠ r : ℕ in atTop,
      1/2 < mixed (I X) (T X) (H X) (fun d => 1 - phaseLoss b a d ^ r)) ↔ Twins := by
  constructor
  · intro hm
    apply (count_iff hc).mp
    apply (hm.and_eventually (half_error h)).mono
    rintro X ⟨hx, he⟩
    have hl := ge_of_tendsto (mixed_limit (I X) (T X) (H X) hb ha) (hx.mono fun _ hh => hh.le)
    by_contra! hn
    have hu := (abs_lt.mp he).2
    rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero] at hu
    linarith
  · intro ht
    apply ((band_iff hc h).mpr ht).mono
    intro X hx
    exact (mixed_limit (I X) (T X) (H X) hb ha).eventually (lt_mem_nhds hx)

/-- Combined arithmetic and signed-minor certificate. No simplicity input
is used in the twin estimate, or twin input in the multiplicity estimate. -/
theorem joint_iff (rh : RiemannHypothesis) (hj : JumpEstimate T H)
    (ht : ∀ᶠ X in atTop, 0 < T X) {b : ℝ} (hb : b ≠ 0) :
    ((∀ y : ℝ, ∃ n : ℕ, PrimeMultiplicity.row n 1 y < 2) ∧
      ∃ᶠ X in atTop, ∃ r : ℕ, 1/2 + variation (sites X) (T X) (H X) * (1/2)^r <
        mixed (sites X) (T X) (H X) (fun d => 1 - phaseLoss b (T X) d ^ r)) ↔
      (∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1) ∧ Twins := by
  rw [PrimeMultiplicity.below_two_iff rh, ← sites_iff hj]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · intro h
    apply (h.and_eventually ht).mono
    rintro X ⟨hx, hp⟩
    exact (finite_test (sites X) (H X) hb hp).mpr hx
  · intro h
    apply (h.and_eventually ht).mono
    rintro X ⟨hx, hp⟩
    exact (finite_test (sites X) (H X) hb hp).mp hx

end RiemannResearch.Analysis.CalibratedTwins
