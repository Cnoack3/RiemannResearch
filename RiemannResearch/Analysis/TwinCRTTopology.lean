import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.PNat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff

/-!
# Actual twin primes in the inverse limit

Following *Twin primes and the infinite CRT* (26 December 2026, p. 1), realize
the inverse limit inside the product of the residue rings at all positive
moduli. Compatibility is a closed condition, so the ambient product suffices
for taking closures. The two unit conditions are imposed at every modulus.
-/

namespace RiemannResearch.TwinCRT

abbrev Residues := (m : ℕ+) → ZMod (m : ℕ)

def diagonal (a : ℕ) : Residues := fun _ => a

def Coherent (x : Residues) : Prop :=
  ∀ (m n : ℕ+) (h : (m : ℕ) ∣ (n : ℕ)),
    ZMod.castHom h (ZMod (m : ℕ)) (x n) = x m

def admissible : Set Residues :=
  {x | Coherent x ∧ ∀ m : ℕ+, IsUnit (x m) ∧ IsUnit (x m + 2)}

def twins : Set ℕ := {p | p.Prime ∧ (p + 2).Prime}

theorem coherent_of_mem_closure {D : Set ℕ} {x : Residues}
    (hx : x ∈ closure (diagonal '' D)) : Coherent x := by
  intro m n h
  have hc : Continuous (ZMod.castHom h (ZMod (m : ℕ))) :=
    continuous_of_discreteTopology
  have hcl : IsClosed {y : Residues | ZMod.castHom h (ZMod (m : ℕ)) (y n) = y m} :=
    isClosed_eq (hc.comp (continuous_apply n)) (continuous_apply m)
  refine closure_minimal ?_ hcl hx
  rintro _ ⟨a, _, rfl⟩
  exact map_natCast (ZMod.castHom h (ZMod (m : ℕ))) a

/-- The compatible family with every coordinate equal to minus one. -/
theorem admissible_nonempty : admissible.Nonempty := by
  refine ⟨fun _ => -1, ?_, ?_⟩
  · intro m n h
    rw [map_neg, map_one]
  · intro m
    change IsUnit (-1 : ZMod (m : ℕ)) ∧ IsUnit ((-1 : ZMod (m : ℕ)) + 2)
    rw [← one_add_one_eq_two, neg_add_cancel_left]
    exact ⟨isUnit_one.neg, isUnit_one⟩

theorem diagonal_prime_excluded {p : ℕ} (hp : p.Prime) : diagonal p ∉ admissible := by
  intro h
  have hu : IsUnit (p : ZMod p) := (h.2 ⟨p, hp.pos⟩).1
  exact hp.coprime_iff_not_dvd.mp ((ZMod.isUnit_iff_coprime p p).mp hu) dvd_rfl

private theorem large_prime_unit {p : ℕ} (hp : p.Prime) {m : ℕ+} (hlt : (m : ℕ) < p) :
    IsUnit (p : ZMod (m : ℕ)) :=
  (ZMod.isUnit_iff_coprime _ _).mpr (hp.coprime_iff_not_dvd.mpr
    (fun hd => (not_le_of_gt hlt) (Nat.le_of_dvd m.property hd)))

/-- Infinitely many actual twins are equivalent to the closure of their
diagonals meeting the compatible unit-pair locus. -/
theorem infinite_iff_closure_meets :
    twins.Infinite ↔ (closure (diagonal '' twins) ∩ admissible).Nonempty := by
  constructor
  · intro hinf
    let T : ℕ → Set Residues := fun b => closure (diagonal '' {p ∈ twins | b < p})
    have hd : ∀ i, T (i + 1) ⊆ T i := by
      intro i
      apply closure_mono
      rintro _ ⟨p, ⟨hp, hlt⟩, rfl⟩
      exact ⟨p, ⟨hp, lt_trans (Nat.lt_succ_self _) hlt⟩, rfl⟩
    have hn : ∀ i, (T i).Nonempty := by
      intro i
      obtain ⟨p, hp, hlt⟩ := hinf.exists_notMem_finite (Set.finite_le_nat i)
      exact ⟨diagonal p, subset_closure ⟨p, ⟨hp, lt_of_not_ge hlt⟩, rfl⟩⟩
    have hc : ∀ i, IsClosed (T i) := fun _ => isClosed_closure
    obtain ⟨x, hx⟩ :=
      IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T hd hn
        (hc 0).isCompact hc
    have ht := Set.mem_iInter.mp hx
    have hx' : x ∈ closure (diagonal '' twins) := by
      refine closure_mono ?_ (ht 0)
      rintro _ ⟨p, ⟨hp, _⟩, rfl⟩
      exact ⟨p, hp, rfl⟩
    refine ⟨x, hx', coherent_of_mem_closure hx', ?_⟩
    intro m
    let U : Set (ZMod (m : ℕ)) := {z | IsUnit z ∧ IsUnit (z + 2)}
    have hU : IsClosed ((fun y : Residues => y m) ⁻¹' U) :=
      (Set.toFinite U).isClosed.preimage (continuous_apply m)
    refine closure_minimal ?_ hU (ht (m : ℕ))
    rintro _ ⟨p, ⟨hp, hlt⟩, rfl⟩
    change IsUnit (p : ZMod (m : ℕ)) ∧ IsUnit ((p : ZMod (m : ℕ)) + 2)
    refine ⟨large_prime_unit hp.1 hlt, ?_⟩
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      large_prime_unit hp.2 (m := m) (lt_trans hlt (Nat.lt_add_of_pos_right (by decide)))
  · rintro ⟨x, hx, ha⟩ hfin
    rw [(hfin.image diagonal).isClosed.closure_eq] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact diagonal_prime_excluded hp.1 ha

/-- The finite sieve at the square-root cutoff, in prime coordinates. -/
theorem finite_test {X n : ℕ} (hX : 4 ≤ X) (hl : X < n) (hr : n ≤ 2 * X) :
    n ∈ twins ↔ ∀ p : ℕ, p.Prime → p ^ 2 ≤ 2 * X + 2 → ¬ p ∣ n ∧ ¬ p ∣ n + 2 := by
  constructor
  · intro hn p hp hsq
    have hlt : p < n := by
      by_contra h
      have := Nat.mul_le_mul (show 4 ≤ p by omega) (show X ≤ p by omega)
      rw [pow_two] at hsq
      omega
    rw [Nat.prime_dvd_prime_iff_eq hp hn.1, Nat.prime_dvd_prime_iff_eq hp hn.2]
    omega
  · intro h
    constructor
    · by_contra hnp
      exact (h n.minFac (Nat.minFac_prime (by omega))
        ((Nat.minFac_sq_le_self (by omega) hnp).trans (by omega))).1 (Nat.minFac_dvd n)
    · by_contra hnp
      exact (h (n + 2).minFac (Nat.minFac_prime (by omega))
        ((Nat.minFac_sq_le_self (by omega) hnp).trans (by omega))).2 (Nat.minFac_dvd (n + 2))

/-- Every admissible family can be approximated at each modulus by pairs
whose ordinary integer gaps exceed any prescribed cutoff. -/
theorem escaping_lifts {x : Residues} (hx : x ∈ admissible) (m : ℕ+) (B : ℕ) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ B < p ∧ p + B < r ∧
      (p : ZMod (m : ℕ)) = x m ∧ (r : ZMod (m : ℕ)) = x m + 2 := by
  obtain ⟨p, hp, hpp, hpe⟩ := Nat.forall_exists_prime_gt_and_eq_mod (hx.2 m).1 B
  obtain ⟨r, hr, hrp, hre⟩ := Nat.forall_exists_prime_gt_and_eq_mod (hx.2 m).2 (p + B)
  exact ⟨p, r, hpp, hrp, hp, hr, hpe, hre⟩

end RiemannResearch.TwinCRT

namespace RiemannResearch.TwinCRT

open Filter Topology

/-- A compatible family is in the closure exactly when each coordinate is
attained. Factorial moduli realize arbitrarily many coordinates at once. -/
theorem mem_closure_iff_lifts {D : Set ℕ} {x : Residues} :
    x ∈ closure (diagonal '' D) ↔ Coherent x ∧
      ∀ m : ℕ+, ∃ a ∈ D, (a : ZMod (m : ℕ)) = x m := by
  constructor
  · intro h
    refine ⟨coherent_of_mem_closure h, fun m => ?_⟩
    let A : Set (ZMod (m : ℕ)) := (fun n : ℕ => (n : ZMod (m : ℕ))) '' D
    have hc : IsClosed ((fun y : Residues => y m) ⁻¹' A) :=
      (Set.toFinite A).isClosed.preimage (continuous_apply m)
    refine closure_minimal ?_ hc h
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨hc, h⟩
    let M : ℕ → ℕ+ := fun n => ⟨n.factorial, Nat.factorial_pos n⟩
    obtain ⟨a, ha⟩ := Classical.axiomOfChoice (fun n : ℕ => h (M n))
    have ht : Tendsto (fun n => diagonal (a n)) atTop (𝓝 x) := by
      apply tendsto_pi_nhds.mpr
      intro m
      apply tendsto_nhds_of_eventually_eq
      refine (eventually_ge_atTop (m : ℕ)).mono fun n hn => ?_
      have hd : (m : ℕ) ∣ (M n : ℕ) := Nat.dvd_factorial m.property hn
      have he := hc m (M n) hd
      rw [← (ha n).2, map_natCast] at he
      exact he
    exact mem_closure_of_tendsto ht (Eventually.of_forall fun n => ⟨a n, (ha n).1, rfl⟩)

theorem infinite_iff_compatible_lifts :
    twins.Infinite ↔ ∃ x ∈ admissible, ∀ m : ℕ+, ∃ a ∈ twins, (a : ZMod (m : ℕ)) = x m := by
  rw [infinite_iff_closure_meets]
  constructor
  · rintro ⟨x, hx, ha⟩
    exact ⟨x, ha, (mem_closure_iff_lifts.mp hx).2⟩
  · rintro ⟨x, ha, hl⟩
    exact ⟨x, mem_closure_iff_lifts.mpr ⟨ha.1, hl⟩, ha⟩

def primes : Set Residues := diagonal '' {p : ℕ | p.Prime}
def unitLocus : Set Residues := {x | Coherent x ∧ ∀ m : ℕ+, IsUnit (x m)}

/-- Dirichlet's theorem determines the closure of the individual primes. -/
theorem closure_primes : closure primes = primes ∪ unitLocus := by
  ext x
  constructor
  · intro hx
    by_cases h : x ∈ primes
    · exact Or.inl h
    refine Or.inr ⟨coherent_of_mem_closure hx, fun m => ?_⟩
    let A : Set ℕ := {p : ℕ | p.Prime ∧ p ≤ (m : ℕ)}
    let B : Set ℕ := {p : ℕ | p.Prime ∧ (m : ℕ) < p}
    have hA : A.Finite := (Set.finite_le_nat (m : ℕ)).subset (fun _ hp => hp.2)
    have hsub : primes ⊆ diagonal '' A ∪ diagonal '' B := by
      rintro _ ⟨p, hp, rfl⟩
      rcases le_or_gt p (m : ℕ) with hl | hl
      · exact Or.inl ⟨p, ⟨hp, hl⟩, rfl⟩
      · exact Or.inr ⟨p, ⟨hp, hl⟩, rfl⟩
    have hmem := closure_mono hsub hx
    rw [closure_union, (hA.image diagonal).isClosed.closure_eq] at hmem
    rcases hmem with hm | hm
    · obtain ⟨p, hp, rfl⟩ := hm
      exact (h ⟨p, hp.1, rfl⟩).elim
    · obtain ⟨p, hp, he⟩ := (mem_closure_iff_lifts.mp hm).2 m
      rw [← he]
      exact large_prime_unit hp.1 hp.2
  · rintro (h | h)
    · exact subset_closure h
    · refine mem_closure_iff_lifts.mpr ⟨h.1, fun m => ?_⟩
      obtain ⟨p, _, hp, he⟩ := Nat.forall_exists_prime_gt_and_eq_mod (h.2 m) 0
      exact ⟨p, hp, he⟩

def shift (x : Residues) : Residues := fun m => x m + 2

theorem shift_diagonal (p : ℕ) : shift (diagonal p) = diagonal (p + 2) := by
  funext m
  simp [shift, diagonal]

theorem diagonal_injective : Function.Injective diagonal := by
  intro a b h
  have he : (a : ZMod (a + b + 1)) = (b : ZMod (a + b + 1)) :=
    congrFun h (⟨a + b + 1, by omega⟩ : ℕ+)
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (show a < a + b + 1 by omega),
    Nat.mod_eq_of_lt (show b < a + b + 1 by omega)] at he
  exact he

theorem diagonal_unit_iff (n : ℕ) : diagonal n ∈ unitLocus ↔ n = 1 := by
  constructor
  · intro h
    by_cases hn : n = 0
    · subst n
      have hu : IsUnit ((0 : ℕ) : ZMod 2) := h.2 ⟨2, by decide⟩
      exact (show ¬Nat.Coprime 0 2 by decide) ((ZMod.isUnit_iff_coprime 0 2).mp hu) |>.elim
    · have hu : IsUnit (n : ZMod n) := h.2 ⟨n, Nat.pos_of_ne_zero hn⟩
      simpa [Nat.Coprime] using (ZMod.isUnit_iff_coprime n n).mp hu
  · rintro rfl
    refine ⟨?_, ?_⟩
    · intro m n h
      unfold diagonal
      rw [map_natCast]
    · intro m
      simp [diagonal]

/-- Taking the two closures first admits the full local locus and the
exceptional pair (1,3), alongside the actual twin pairs. -/
theorem both_prime_closures (x : Residues) :
    x ∈ closure primes ∧ shift x ∈ closure primes ↔
      x ∈ diagonal '' twins ∨ x ∈ admissible ∨ x = diagonal 1 := by
  rw [closure_primes]
  constructor
  · rintro ⟨(hp | hu), (hq | hv)⟩
    · obtain ⟨p, hp, rfl⟩ := hp
      obtain ⟨q, hq, he⟩ := hq
      rw [shift_diagonal] at he
      have he' := diagonal_injective he
      subst q
      exact Or.inl ⟨p, ⟨hp, hq⟩, rfl⟩
    · obtain ⟨p, _, rfl⟩ := hp
      rw [shift_diagonal, diagonal_unit_iff] at hv
      omega
    · obtain ⟨q, hq, he⟩ := hq
      have hq2 := Nat.Prime.two_le hq
      have hx : x = diagonal (q - 2) := by
        have hs : shift x = shift (diagonal (q - 2)) := by
          rw [shift_diagonal, Nat.sub_add_cancel hq2, he]
        funext m
        exact add_right_cancel (congrFun hs m)
      rw [hx, diagonal_unit_iff] at hu
      exact Or.inr (Or.inr (by rw [hx, hu]))
    · exact Or.inr (Or.inl ⟨hu.1, fun m => ⟨hu.2 m, hv.2 m⟩⟩)
  · rintro (ht | ha | rfl)
    · obtain ⟨p, hp, rfl⟩ := ht
      rw [shift_diagonal]
      exact ⟨Or.inl ⟨p, hp.1, rfl⟩, Or.inl ⟨p + 2, hp.2, rfl⟩⟩
    · refine ⟨Or.inr ⟨ha.1, fun m => (ha.2 m).1⟩,
        Or.inr ⟨?_, fun m => (ha.2 m).2⟩⟩
      intro m n h
      unfold shift
      rw [map_add, map_ofNat, ha.1 m n h]
    · rw [shift_diagonal]
      exact ⟨Or.inr ((diagonal_unit_iff 1).mpr rfl), Or.inl ⟨3, by decide, rfl⟩⟩

end RiemannResearch.TwinCRT
