import RiemannResearch.Analysis.FMZArcBalance
import RiemannResearch.Analysis.FMZDivisorPeel
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# A prime-divisor band in the signed FMZ remainder

For a forced prime q, the upper cutoff has two terms with opposite signs.
At the lower cutoff only one term survives when q lies between the cutoffs.
No distribution estimate for moving moduli is implicit in the identities.
-/
noncomputable section
set_option autoImplicit false
open Finset Filter MeasureTheory
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
open RiemannResearch.Analysis.FMZPrimeBlocks
namespace RiemannResearch.Analysis.FMZArcMargin.Divisor

def freeSum (q m : ℕ) (s : ℝ) :=
  ∑ d ∈ m.divisors.filter (fun d => ¬ q ∣ d), (μ d : ℝ) * ramp s (Real.log d)

/-- Exact even for repeated factors q² ∣ m. -/
theorem forced {m q : ℕ} (hp : q.Prime) (hd : q ∣ m) (s : ℝ) :
    shortSum s m = freeSum q m s - freeSum q m (s - Real.log q) := by
  let D := m.divisors.filter (fun d : ℕ => ¬ q ∣ d)
  let C := m.divisors.filter (fun d : ℕ => q ∣ d)
  let f (d : ℕ) := (μ d : ℝ) * ramp s (Real.log d)
  have hsub : D.image (fun d => q*d) ⊆ C := by
    intro x hx
    obtain ⟨d,hd',rfl⟩ := mem_image.mp hx
    obtain ⟨hm,hn⟩ := mem_filter.mp hd'
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨(hp.coprime_iff_not_dvd.mpr hn).mul_dvd_of_dvd_of_dvd hd
        (Nat.dvd_of_mem_divisors hm),(Nat.mem_divisors.mp hm).2⟩,dvd_mul_right _ _⟩
  have he : ∑ d ∈ D.image (fun d => q*d), f d = ∑ d ∈ C, f d := by
    refine sum_subset hsub ?_
    intro x hx hn
    obtain ⟨hx,d,rfl⟩ := mem_filter.mp hx
    have hqd : q ∣ d := by
      by_contra ht
      exact hn (mem_image.mpr ⟨d,mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨(dvd_mul_left d q).trans (Nat.dvd_of_mem_divisors hx),
          (Nat.mem_divisors.mp hx).2⟩,ht⟩,rfl⟩)
    have hsq : ¬Squarefree (q*d) := fun h =>
      hp.ne_one (Nat.isUnit_iff.mp (h q (mul_dvd_mul_left _ hqd)))
    simp [f,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
  have hinj : Set.InjOn (fun d : ℕ => q*d) ↑D :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h
  rw [sum_image hinj] at he
  have hv : (∑ d ∈ C, f d) = -freeSum q m (s - Real.log q) := by
    rw [← he,freeSum,← sum_neg_distrib]
    refine sum_congr rfl fun d h => ?_
    obtain ⟨hm,hn⟩ := mem_filter.mp h
    have hd0 := Nat.pos_of_mem_divisors hm
    have hq0 := hp.pos
    unfold f
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (hp.coprime_iff_not_dvd.mpr hn), ArithmeticFunction.moebius_apply_prime hp,
      Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    unfold ramp
    rw [← sub_sub]
    push_cast
    ring
  calc
    shortSum s m = (∑ d ∈ C, f d) + ∑ d ∈ D, f d :=
      (sum_filter_add_sum_filter_not m.divisors (fun d => q ∣ d) f).symm
    _ = _ := by
      rw [hv,add_comm,sub_eq_add_neg (freeSum q m s)]
      rfl

theorem forced_band {m q : ℕ} {a b : ℝ} (hm : 1 < m) (hp : q.Prime)
    (hd : q ∣ m) (ha : a ≤ Real.log q) :
    residual a b m = Λ m + slope a b (Real.log m) * freeSum q m a -
      (1 + slope a b (Real.log m)) *
        (freeSum q m b - freeSum q m (b - Real.log q)) := by
  have hz : freeSum q m (a - Real.log q) = 0 := by
    refine sum_eq_zero fun d h => ?_
    have hd' := Nat.pos_of_mem_divisors (mem_filter.mp h).1
    have hl := Real.log_nonneg (show 1 ≤ (d:ℝ) by exact_mod_cast hd')
    unfold ramp
    rw [max_eq_right (by linarith : a - Real.log q - Real.log d ≤ 0),mul_zero]
  have he := decompose a b hm
  unfold model at he
  rw [forced hp hd,forced hp hd,hz] at he
  linarith

/-- The band uses distinct prime divisors. Its weight lies in the unit interval. -/
def bandWeight (Q : Finset ℕ) (m : ℕ) :=
  (∑ q ∈ Q.filter (fun q => q ∣ m), Real.log q) / Real.log m

theorem band_range (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) {m : ℕ} (hm : 1 < m) :
    0 ≤ bandWeight Q m ∧ bandWeight Q m ≤ 1 := by
  have hp := Real.log_pos (show 1 < (m:ℝ) by exact_mod_cast hm)
  have he : (∑ q ∈ Q.filter (fun q => q ∣ m), Real.log q) =
      ∑ q ∈ Q.filter (fun q => q ∣ m), Λ q :=
    sum_congr rfl fun q h =>
      (ArithmeticFunction.vonMangoldt_apply_prime (hQ q (mem_filter.mp h).1)).symm
  unfold bandWeight
  rw [he]
  refine ⟨div_nonneg (sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg) hp.le,
    (div_le_iff₀ hp).mpr ?_⟩
  rw [one_mul,← ArithmeticFunction.vonMangoldt_sum]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  intro q h
  exact Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,by omega⟩

theorem band_prime_zero (Q : Finset ℕ) {m : ℕ} (hQ : ∀ q ∈ Q, 1 < q ∧ q < m)
    (hm : m.Prime) : bandWeight Q m = 0 := by
  have he : Q.filter (fun q => q ∣ m) = ∅ := by
    refine eq_empty_of_forall_notMem fun q h => ?_
    obtain ⟨hq,hd⟩ := mem_filter.mp h
    have := (Nat.dvd_prime hm).mp hd
    have := hQ q hq
    omega
  simp [bandWeight,he]

def signedRows (S : ℝ) (X H : ℕ) (f : ℕ → ℝ) :=
  (mainGain 19 100 * block X 2 f -
   ∑ n ∈ range H, ell n * block X (gap n) f) / S

theorem block_add (X h : ℕ) (f g : ℕ → ℝ) :
    block X h (f + g) = block X h f + block X h g := by
  unfold block
  rw [← add_div,← sum_add_distrib]
  refine congrArg (· / (X:ℝ)) (sum_congr rfl fun p _ => ?_)
  simp only [Pi.add_apply]
  split <;> simp [mul_add]

theorem rows_add (S : ℝ) (X H : ℕ) (f g : ℕ → ℝ) :
    signedRows S X H (f + g) = signedRows S X H f + signedRows S X H g := by
  simp only [signedRows,block_add,mul_add,sum_add_distrib]
  ring

theorem rows_sub (S : ℝ) (X H : ℕ) (f g : ℕ → ℝ) :
    signedRows S X H (f - g) = signedRows S X H f - signedRows S X H g := by
  have he := rows_add S X H (f-g) g
  rw [sub_add_cancel] at he
  linarith

def bandSum (Q : Finset ℕ) (f : ℕ → ℕ → ℝ) (m : ℕ) :=
  (∑ q ∈ Q.filter (fun q => q ∣ m), Real.log q * f m q) / Real.log m

def low (a b : ℝ) (m q : ℕ) := slope a b (Real.log m) * freeSum q m a
def upper (a b : ℝ) (m q : ℕ) := (1 + slope a b (Real.log m)) * freeSum q m b
def shifted (a b : ℝ) (m q : ℕ) :=
  (1 + slope a b (Real.log m)) * freeSum q m (b - Real.log q)

def credit (Q : Finset ℕ) (a b : ℝ) (m : ℕ) := bandWeight Q m * residual a b m

theorem credit_split {Q : Finset ℕ} {a b : ℝ} (hQ : ∀ q ∈ Q, q.Prime ∧ a ≤ Real.log q) :
    credit Q a b = bandSum Q (fun m _ => Λ m) + bandSum Q (low a b) -
      (bandSum Q (upper a b) - bandSum Q (shifted a b)) := by
  funext m
  by_cases hm : 1 < m
  · simp only [credit,bandWeight,bandSum,Pi.sub_apply,Pi.add_apply,div_mul_eq_mul_div,
      ← add_div,← sub_div,sum_mul,← sum_add_distrib,← sum_sub_distrib]
    refine congrArg (· / Real.log m) (sum_congr rfl fun q h => ?_)
    obtain ⟨hq,hd⟩ := mem_filter.mp h
    rw [forced_band hm (hQ q hq).1 hd (hQ q hq).2]
    unfold low upper shifted
    ring
  interval_cases m
  · simp [credit,bandWeight,bandSum]
  · simp [credit,bandWeight,bandSum]

/-- Four separate analytic inputs suffice. In particular, neither upper sum
is required to be small. They need the same limit. -/
theorem band_limit {Q : ℕ → Finset ℕ} {A B : ℕ → ℝ} (H : ℕ → ℕ) (S C : ℝ)
    (hq : ∀ᶠ X in atTop, ∀ q ∈ Q X, q.Prime ∧ A X ≤ Real.log q)
    (hp : Tendsto (fun X => signedRows S X (H X) (bandSum (Q X) (fun m _ => Λ m)))
      atTop (𝓝 0))
    (hl : Tendsto (fun X => signedRows S X (H X) (bandSum (Q X) (low (A X) (B X))))
      atTop (𝓝 (88 / 100 * constantTerm 19 100 arithmetic)))
    (hu : Tendsto (fun X => signedRows S X (H X) (bandSum (Q X) (upper (A X) (B X))))
      atTop (𝓝 C))
    (hv : Tendsto (fun X => signedRows S X (H X) (bandSum (Q X) (shifted (A X) (B X))))
      atTop (𝓝 C)) :
    Tendsto (fun X => signedRows S X (H X) (credit (Q X) (A X) (B X))) atTop
      (𝓝 (88 / 100 * constantTerm 19 100 arithmetic)) := by
  have ht := (hp.add hl).sub (hu.sub hv)
  rw [sub_self,sub_zero,zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [hq] with X hx
  rw [credit_split (b := B X) hx, rows_sub, rows_add, rows_sub]

theorem positive_credit :
    (6501528:ℝ)/10000000 < 88 / 100 * constantTerm 19 100 arithmetic := by
  linarith [paired_caps.2]

/-- The complementary signed estimate must still be proved. The strict
numerical slack comes from paired_caps, not from discarding the complement. -/
theorem band_target {minor band rest : ℕ → ℝ}
    (hc : Tendsto band atTop (𝓝 (88 / 100 * constantTerm 19 100 arithmetic)))
    (he : Tendsto (fun k => minor k - band k - rest k) atTop (𝓝 0))
    (hr : ∀ ε : ℝ, 0 < ε → ∃ᶠ k in atTop, -13889628/10000000 - ε ≤ rest k) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ k in atTop, -73881/100000 + δ < minor k := by
  let δ := (88 / 100 * constantTerm 19 100 arithmetic - 6501528/10000000) / 4
  have hd : 0 < δ := by unfold δ; linarith [positive_credit]
  refine ⟨δ,hd,?_⟩
  have hb : ∀ᶠ k in atTop, 88 / 100 * constantTerm 19 100 arithmetic - δ < band k :=
    hc.eventually (lt_mem_nhds (by linarith))
  have hz : ∀ᶠ k in atTop, -δ < minor k - band k - rest k :=
    he.eventually (lt_mem_nhds (by linarith))
  apply ((hr δ hd).and_eventually (hb.and hz)).mono
  intro k hk
  obtain ⟨h1,h2,h3⟩ := hk
  unfold δ at *
  linarith

/-- Truncated inclusion-exclusion for the factors common to P and m. -/
def mask (P Y m : ℕ) : ℝ :=
  ∑ d ∈ (Nat.gcd P m).divisors.filter (fun d => d ≤ Y), (μ d : ℝ)

theorem mask_exact {P Y m : ℕ} (h : Nat.gcd P m ≤ Y) :
    mask P Y m = if Nat.gcd P m = 1 then 1 else 0 := by
  have he : (Nat.gcd P m).divisors.filter (fun d => d ≤ Y) = (Nat.gcd P m).divisors := by
    refine filter_true_of_mem fun d hd => ?_
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
      (Nat.dvd_of_mem_divisors hd)).trans h
  rw [mask,he,← Int.cast_sum,← ArithmeticFunction.coe_mul_zeta_apply,
    ArithmeticFunction.moebius_mul_coe_zeta]
  split_ifs with hx <;> simp [hx]

theorem mask_le {P Y m : ℕ} (hm : 0 < m) :
    |mask P Y m| ≤ (m.divisors.card:ℝ) := by
  unfold mask
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hs : (Nat.gcd P m).divisors.filter (fun d => d ≤ Y) ⊆ m.divisors :=
    (filter_subset _ _).trans (Nat.divisors_subset_of_dvd hm.ne' (Nat.gcd_dvd_right P m))
  refine le_trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)) ?_
  simpa using (show (∑ d ∈ m.divisors, |(μ d : ℝ)|) ≤ ∑ _d ∈ m.divisors, (1:ℝ) from
    sum_le_sum (fun d _ => by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)))

theorem mask_error {P Y m : ℕ} (hm : 0 < m) :
    |mask P Y m - (if Nat.gcd P m = 1 then 1 else 0)| ≤
      if Y < Nat.gcd P m then (m.divisors.card : ℝ) + 1 else 0 := by
  split_ifs with h1 h2 h3
  · exact (abs_sub _ _).trans (add_le_add (mask_le hm) (by norm_num))
  · rw [mask_exact (le_of_not_gt h2),if_pos h1,sub_self,abs_zero]
  · rw [sub_zero]
    exact (mask_le hm).trans (by linarith)
  · rw [mask_exact (le_of_not_gt h3),if_neg h1,sub_self,abs_zero]

/-- At any forced divisor d>1 the constant part of the arithmetic model
cancels, independently of the shift and short level. -/
theorem centered_divisors {d : ℕ} (hd : 1 < d) (Q : ℕ → ℝ) (C : ℝ) :
    ∑ v ∈ d.divisors, (μ v : ℝ) * Q v =
      ∑ v ∈ d.divisors, (μ v : ℝ) * (Q v - C) := by
  simp_rw [mul_sub]
  rw [sum_sub_distrib,← sum_mul,mu_total hd,zero_mul,sub_zero]

theorem centered_error {d : ℕ} (hd : 1 < d) (Q : ℕ → ℝ) (C ε : ℝ)
    (he : ∀ v ∈ d.divisors, |Q v - C| ≤ ε) :
    |∑ v ∈ d.divisors, (μ v : ℝ) * Q v| ≤ (d.divisors.card:ℝ) * ε := by
  rw [centered_divisors hd Q C,← nsmul_eq_mul,← sum_const]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v hv => ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := v) : |(μ v:ℝ)| ≤ 1)).trans
      (he v hv)

/-- An error bound on each shift up to the moving cutoff. The main term
at gap two has multiplier one. No signed lower bound occurs here. -/
def ShiftEstimate (H : ℕ → ℕ) (S c : ℝ) (F : ℕ → ℕ → ℝ) :=
  ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ᶠ X in atTop,
    |block X 2 (F X) - c*S| ≤ E X ∧
    ∀ n < H X, |block X (gap n) (F X) - c*S*g n| ≤ E X * g n

theorem sum_estimates {H : ℕ → ℕ} {S c : ℝ} {F : ℕ → ℕ → ℝ}
    (hH : Tendsto H atTop atTop) (hS : 0 < S) (h : ShiftEstimate H S c F) :
    Tendsto (fun X => signedRows S X (H X) (F X)) atTop
      (𝓝 (c * constantTerm 19 100 arithmetic)) := by
  obtain ⟨E,hE,he⟩ := h
  have ht : Tendsto (fun X => block X 2 (F X)) atTop (𝓝 (c*S)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [he,hE.eventually (gt_mem_nhds hε)] with X hx hε'
    rw [Real.dist_eq]
    exact hx.1.trans_lt hε'
  have hd := d_sum.tendsto_sum_nat.comp hH
  have hh : Tendsto (fun X => ∑ n ∈ range (H X), ell n * block X (gap n) (F X))
      atTop (𝓝 (c*S*penalty 19 100)) := by
    have hz := hE.mul hd
    rw [zero_mul] at hz
    have he' : Tendsto (fun X => (∑ n ∈ range (H X), ell n * block X (gap n) (F X)) -
        c*S*(∑ n ∈ range (H X), d n)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hz
      filter_upwards [he] with X hx
      simp only [Real.norm_eq_abs,Function.comp_apply,mul_sum,← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
      rw [show ell n * block X (gap n) (F X) - c*S*d n =
        ell n * (block X (gap n) (F X) - c*S*g n) by unfold d; ring,
        abs_mul,abs_of_nonneg (ell_nonneg n)]
      exact (mul_le_mul_of_nonneg_left (hx.2 n (mem_range.mp hn)) (ell_nonneg n)).trans
        (le_of_eq (by unfold d; ring))
    simpa [Function.comp_def] using he'.add (hd.const_mul (c*S))
  have hr := ((ht.const_mul (mainGain 19 100)).sub hh).div_const S
  have hc : (mainGain 19 100 * (c*S) - c*S*penalty 19 100) / S =
      c * constantTerm 19 100 arithmetic := by
    change _ = c * (mainGain 19 100 - penalty 19 100)
    field_simp
    <;> ring
  rwa [hc] at hr

theorem from_shifts {Q : ℕ → Finset ℕ} {A B : ℕ → ℝ} {H : ℕ → ℕ} {S : ℝ}
    (hH : Tendsto H atTop atTop) (hS : 0 < S)
    (hq : ∀ᶠ X in atTop, ∀ q ∈ Q X, q.Prime ∧ A X ≤ Real.log q)
    (hp : ShiftEstimate H S 0 (fun X => bandSum (Q X) (fun m _ => Λ m)))
    (hl : ShiftEstimate H S (88 / 100) (fun X => bandSum (Q X) (low (A X) (B X))))
    (hu : ShiftEstimate H S (968 / 1000) (fun X => bandSum (Q X) (upper (A X) (B X))))
    (hv : ShiftEstimate H S (968 / 1000) (fun X => bandSum (Q X) (shifted (A X) (B X)))) :
    Tendsto (fun X => signedRows S X (H X) (credit (Q X) (A X) (B X))) atTop
      (𝓝 (88 / 100 * constantTerm 19 100 arithmetic)) :=
  band_limit H S _ hq (by simpa using sum_estimates hH hS hp)
    (sum_estimates hH hS hl) (sum_estimates hH hS hu) (sum_estimates hH hS hv)

def complement (Q : Finset ℕ) (a b : ℝ) (m : ℕ) :=
  (1 - bandWeight Q m) * residual a b m

theorem complementary_split (S : ℝ) (X H : ℕ) (Q : Finset ℕ) (a b : ℝ) :
    signedRows S X H (residual a b) =
      signedRows S X H (credit Q a b) + signedRows S X H (complement Q a b) := by
  rw [← rows_add]
  congr 1
  funext m
  simp only [Pi.add_apply,credit,complement]
  ring

/-- The comparison error is separate from the signed lower bound. The latter
is still open. The parameter X can be the dyadic sequence k ↦ 2^k. -/
theorem complement_to_minor {X H : ℕ → ℕ} {S : ℝ} {Q : ℕ → Finset ℕ}
    {A B M : ℕ → ℝ}
    (hc : Tendsto (fun k => signedRows S (X k) (H k) (credit (Q k) (A k) (B k))) atTop
      (𝓝 (88 / 100 * constantTerm 19 100 arithmetic)))
    (he : Tendsto (fun k => M k - signedRows S (X k) (H k) (residual (A k) (B k)))
      atTop (𝓝 0))
    (hr : ∀ ε : ℝ, 0 < ε → ∃ᶠ k in atTop, -13889628/10000000 - ε ≤
      signedRows S (X k) (H k) (complement (Q k) (A k) (B k))) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ k in atTop, -73881/100000 + δ < M k := by
  refine band_target hc ?_ hr
  refine he.congr fun k => ?_
  rw [complementary_split S (X k) (H k) (Q k)]
  ring

/-- The strict threshold alone, together with the major limit, gives actual
unbounded twins. There is no upper-sieve hypothesis here. -/
theorem twins_of_threshold {X : ℕ → ℕ} (hX : Tendsto X atTop atTop)
    {S : ℝ} (E : ℕ → Set Torus) (hE : ∀ k, MeasurableSet (E k))
    (hmajor : Tendsto (fun k => signedIntegral S (X k) (E k))
      atTop (𝓝 (constantTerm 19 100 arithmetic)))
    (hS : 0 < S)
    (hminor : ∃ᶠ k in atTop, -73881/100000 < signedIntegral S (X k) (E k)ᶜ) :
    ∀ N : ℕ, ∃ p, N < p ∧ Nat.Prime p ∧ Nat.Prime (p+2) := by
  intro N
  obtain ⟨k,hk,hm,hx⟩ := (hminor.and_eventually
    ((hmajor.eventually (lt_mem_nhds paired_caps.2)).and
      (hX.eventually (eventually_ge_atTop N)))).exists
  have hs := FMZPrimeBlocks.signed_balance S (X k) (hE k)
  have hu : 0 ≤ ∑' n, cost S (X k) n := tsum_nonneg fun n =>
    mul_nonneg (ell_nonneg n) (mul_nonneg (norm_nonneg hS _) (Nat.cast_nonneg _))
  have hp : (shiftSet (X k) 2).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty] at hn
    simp only [bPair,hn,card_empty,Nat.cast_zero,mul_zero,zero_sub] at hs
    linarith
  obtain ⟨p,hp⟩ := hp
  obtain ⟨hp,hpr,_⟩ := mem_filter.mp hp
  obtain ⟨ho,pp⟩ := mem_filter.mp hp
  exact ⟨p,hx.trans_lt (mem_Ioc.mp ho).1,pp,hpr⟩

end RiemannResearch.Analysis.FMZArcMargin.Divisor
