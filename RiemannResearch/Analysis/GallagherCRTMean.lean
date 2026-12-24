import RiemannResearch.Analysis.GallagherEulerTail
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Finset.Fin

/-! # The finite CRT mean of the Hardy–Littlewood local factors

Average the forbidden residue at each prime. For each choice of residues
there are exactly ∏(p−1) eligible shifts per complete period ∏p. Counting
unordered subsets gives the binomial coefficient, including order zero.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical Function
namespace RiemannResearch.Analysis.Gallagher

abbrev Cells (S : Finset Nat.Primes) := (p : S) → Fin p.val.val

def period (S : Finset Nat.Primes) := ∏ p ∈ S, p.val
def slots (S : Finset Nat.Primes) := ∏ p ∈ S, (p.val-1)

theorem period_pos (S : Finset Nat.Primes) : 0 < period S :=
  prod_pos fun p _ => p.property.pos

theorem period_eq_primorial (y : ℕ) : period (primesThrough y) = primorial y := by
  rw [period, primesThrough, primorial_eq_prod_primesLE]
  exact prod_subtype_of_mem (s := Nat.primesLE y) (p := Nat.Prime) id fun p hp => Nat.prime_of_mem_primesLE hp

theorem slots_pos (S : Finset Nat.Primes) : 0 < slots S :=
  prod_pos fun p _ => Nat.sub_pos_of_lt p.property.one_lt

theorem card_cells (S : Finset Nat.Primes) : Fintype.card (Cells S) = period S := by
  simp only [Cells, Fintype.card_pi, Fintype.card_fin, period]
  exact prod_attach S Subtype.val

def coord (S : Finset Nat.Primes) (n : ℕ) : Cells S :=
  fun p => ⟨n % p.val.val, Nat.mod_lt _ p.val.property.pos⟩

/-- A complete period starting at 1 realizes each CRT vector exactly once. -/
def periodEquiv (S : Finset Nat.Primes) : Fin (period S) ≃ Cells S := by
  apply Equiv.ofBijective (fun i : Fin (period S) => coord S (i.val+1))
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by rw [Fintype.card_fin,card_cells]⟩
  intro a b h
  have hcop : S.toList.Pairwise (Nat.Coprime on (Subtype.val : Nat.Primes → ℕ)) := by
    apply List.Nodup.pairwise_of_forall_ne S.nodup_toList
    intro p _ q _ hpq
    exact (Nat.coprime_primes p.property q.property).mpr (fun he => hpq (Subtype.ext he))
  have hres : ∀ p ∈ S.toList, a.val ≡ b.val [MOD p.val] := by
    intro p hp
    exact Nat.ModEq.add_right_cancel' 1 (show a.val+1 ≡ b.val+1 [MOD p.val] from
      congrArg Fin.val (congrFun h ⟨p,mem_toList.mp hp⟩))
  have he : (S.toList.map (Subtype.val : Nat.Primes → ℕ)).prod = period S :=
    S.prod_map_toList Subtype.val
  have hm := (Nat.modEq_list_map_prod_iff hcop).mpr hres
  have hm' : a.val ≡ b.val [MOD period S] :=
    Eq.mp (congrArg (fun n => Nat.ModEq n a.val b.val) he) hm
  exact Fin.ext (hm'.eq_of_lt_of_lt a.isLt b.isLt)

def allowed {S : Finset Nat.Primes} (b : Cells S) (H : ℕ) : Finset ℕ :=
  (Ioc 0 H).filter fun n => ∀ p, coord S n p ≠ b p

private theorem allowed_mono {S : Finset Nat.Primes} (b : Cells S) {h k : ℕ} (hk : h ≤ k) :
    allowed b h ⊆ allowed b k := fun n hn => by
  obtain ⟨hi,hd⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2.trans hk⟩,hd⟩

private theorem rect_count (S : Finset Nat.Primes) (A : (p : S) → Finset (Fin p.val.val)) :
    (∑ b : Cells S, if ∀ p, b p ∈ A p then 1 else 0 : ℕ) = ∏ p : S, (A p).card := by
  have he : (univ.filter fun b : Cells S => ∀ p, b p ∈ A p) = Fintype.piFinset A := by
    ext b
    simp [Fintype.mem_piFinset]
  simpa only [sum_boole,Nat.cast_id,he,Fintype.card_piFinset]

private theorem allowed_range {S : Finset Nat.Primes} (b : Cells S) (H : ℕ) :
    (allowed b H).card = ∑ i ∈ range H, if ∀ p, coord S (i+1) p ≠ b p then 1 else 0 := by
  let f (i : ℕ) : ℕ := if ∀ p, coord S i p ≠ b p then 1 else 0
  have he : (allowed b H).card = ∑ i ∈ Ioc 0 H, f i := by
    simpa only [allowed,f,Nat.cast_id] using
      (sum_boole (R := ℕ) (fun i => ∀ p, coord S i p ≠ b p) (Ioc 0 H)).symm
  rw [he]
  change (∑ i ∈ Ioc 0 H, f i) = ∑ i ∈ range H, f (i+1)
  clear he
  induction H with
  | zero => simp
  | succ H ih => rw [sum_Ioc_succ_top (Nat.zero_le H),sum_range_succ,ih]

private theorem full_period {S : Finset Nat.Primes} (b : Cells S) :
    (allowed b (period S)).card = slots S := by
  rw [allowed_range, ← Fin.sum_univ_eq_sum_range]
  let f (c : Cells S) : ℕ := if ∀ p, c p ≠ b p then 1 else 0
  change (∑ i : Fin (period S), f (periodEquiv S i)) = _
  rw [(periodEquiv S).sum_comp]
  have h := rect_count S fun p => ({b p} : Finset (Fin p.val.val))ᶜ
  simp only [mem_compl, mem_singleton, card_compl, Fintype.card_fin, card_singleton] at h
  exact h.trans (prod_attach S fun p => p.val-1)

theorem allowed_complete_periods {S : Finset Nat.Primes} (b : Cells S) (k : ℕ) :
    (allowed b (k*period S)).card = k*slots S := by
  induction k with
  | zero => simp [allowed]
  | succ k ih =>
    rw [Nat.succ_mul, allowed_range, sum_range_add, ← allowed_range, ih, Nat.succ_mul]
    congr 1
    rw [← full_period b, allowed_range]
    apply sum_congr rfl
    intro i _
    have he : coord S (k*period S+i+1) = coord S (i+1) := by
      funext p
      apply Fin.ext
      have hd : p.val.val ∣ period S := dvd_prod_of_mem _ p.property
      change (k*period S+i+1) % p.val.val = (i+1) % p.val.val
      rw [Nat.add_assoc, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hd k)]
      simp
    rw [he]

private theorem allowed_block_bounds {S : Finset Nat.Primes} (b : Cells S) (H : ℕ) :
    (H / period S) * slots S ≤ (allowed b H).card ∧
      (allowed b H).card ≤ (H / period S + 1) * slots S := by
  rw [← allowed_complete_periods b, ← allowed_complete_periods b]
  refine ⟨card_le_card (allowed_mono b (Nat.div_mul_le_self _ _)), card_le_card (allowed_mono b ?_)⟩
  have hp := period_pos S
  have h := Nat.mod_lt H hp
  have h' := Nat.mod_add_div H (period S)
  rw [Nat.add_mul, one_mul, Nat.mul_comm (H / period S)]
  omega

private def residueFin (D : Finset ℕ) (p : Nat.Primes) : Finset (Fin p.val) :=
  (residues D p).attachFin fun a ha => by
    obtain ⟨d,_,rfl⟩ := mem_image.mp ha
    exact Nat.mod_lt _ p.property.pos

private theorem subset_count {D : Finset ℕ} {H : ℕ} (hD : D ⊆ Ioc 0 H) (S : Finset Nat.Primes) :
    (∑ b : Cells S, if D ⊆ allowed b H then 1 else 0 : ℕ) =
      ∏ p ∈ S, (p.val - (residues D p).card) := by
  have he (b : Cells S) : D ⊆ allowed b H ↔ ∀ p : S, b p ∈ (residueFin D p.val)ᶜ := by
    simp only [mem_compl, residueFin, mem_attachFin]
    constructor
    · intro hd p hm
      obtain ⟨d,hd',he⟩ := mem_image.mp hm
      exact (mem_filter.mp (hd hd')).2 p (Fin.ext he)
    · intro hd d hm
      refine mem_filter.mpr ⟨hD hm, fun p hp => hd p ?_⟩
      exact mem_image.mpr ⟨d,hm,congrArg Fin.val hp⟩
  simp_rw [he]
  rw [rect_count]
  simp only [card_compl, Fintype.card_fin, residueFin, card_attachFin]
  exact prod_attach S (fun p : Nat.Primes => p.val - (residues D p).card)

theorem headProduct_count {D : Finset ℕ} {H : ℕ} (hD : D ⊆ Ioc 0 H) (y : ℕ) :
    headProduct D y = (∑ b : Cells (primesThrough y), if D ⊆ allowed b H then (1:ℝ) else 0) /
      period (primesThrough y) / ((slots (primesThrough y):ℝ) / period (primesThrough y))^D.card := by
  let S := primesThrough y
  have hc : (∑ b : Cells S, if D ⊆ allowed b H then (1:ℝ) else 0) =
      ∏ p ∈ S, ((p.val:ℝ) - (residues D p).card) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) (subset_count hD S)
    push_cast [Nat.cast_sub (card_residues_le D _), Nat.cast_ite] at h
    exact h
  rw [hc]
  change (∏ p ∈ S, localFactor D p) = _ / (period S:ℝ) / ((slots S:ℝ) / period S)^D.card
  have hs : (slots S:ℝ) = ∏ p ∈ S, ((p.val:ℝ)-1) := by
    rw [slots, Nat.cast_prod]
    exact prod_congr rfl fun p _ => by rw [Nat.cast_sub p.property.one_lt.le, Nat.cast_one]
  rw [hs, period, Nat.cast_prod, ← prod_div_distrib, ← prod_div_distrib, ← prod_pow, ← prod_div_distrib]
  apply prod_congr rfl
  intro p _
  have hp : (p.val:ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  simp only [localFactor, sub_div, div_self hp]

/-- Exact finite average, with all incomplete CRT periods retained inside the binomial count. -/
theorem head_sum_eq_choose (H r y : ℕ) :
    (∑ D ∈ (Ioc 0 H).powersetCard r, headProduct D y) =
    (∑ b : Cells (primesThrough y), (((allowed b H).card.choose r : ℕ):ℝ)) /
      period (primesThrough y) / ((slots (primesThrough y):ℝ) / period (primesThrough y))^r := by
  let S := primesThrough y
  let Ds := (Ioc 0 H).powersetCard r
  have hsum (b : Cells S) : (∑ D ∈ Ds, if D ⊆ allowed b H then (1:ℝ) else 0) =
      (((allowed b H).card.choose r : ℕ):ℝ) := by
    rw [sum_boole]
    have he : Ds.filter (fun D => D ⊆ allowed b H) = (allowed b H).powersetCard r := by
      ext D
      simp only [Ds, mem_filter, mem_powersetCard]
      constructor
      · exact fun h => ⟨h.2,h.1.2⟩
      · exact fun h => ⟨⟨h.1.trans (filter_subset _ _),h.2⟩,h.1⟩
    rw [he,card_powersetCard]
  calc _ = ∑ D ∈ Ds, (∑ b : Cells S, if D ⊆ allowed b H then (1:ℝ) else 0) /
             period S / ((slots S:ℝ) / period S)^r := by
              apply sum_congr rfl
              intro D hD
              rw [headProduct_count (mem_powersetCard.mp hD).1 y, (mem_powersetCard.mp hD).2]
       _ = _ := by rw [← sum_div, ← sum_div, sum_comm]; simp_rw [hsum]; rfl

def headMean (r H y : ℕ) := (∑ D ∈ (Ioc 0 H).powersetCard r, headProduct D y) / (H:ℝ)^r

/-- Uniform finite error estimate for every fixed order and every cutoff. -/
theorem headMean_bounds (r H y : ℕ) (hH : 0 < H) (hsmall :
    (r+1:ℝ) * ((period (primesThrough y):ℝ)/H) ≤ 1) :
    (1 - (r+1:ℝ)*(period (primesThrough y):ℝ)/H)^r / r.factorial ≤ headMean r H y ∧
    headMean r H y ≤ (1 + (period (primesThrough y):ℝ)/H)^r / r.factorial := by
  let S := primesThrough y
  let Q : ℝ := period S
  let V : ℝ := slots S
  let C : ℝ := (H:ℝ)*V/Q
  let lo : ℝ := 1 - (r+1:ℝ)*Q/H
  let hi : ℝ := 1+Q/H
  have hQ : 0 < Q := by dsimp only [Q]; exact_mod_cast period_pos S
  have hV : 1 ≤ V := by dsimp only [V]; exact_mod_cast (show 1 ≤ slots S from slots_pos S)
  have hH' : (0:ℝ) < H := by exact_mod_cast hH
  have hC : 0 < C := div_pos (mul_pos hH' (by linarith)) hQ
  have hlo : 0 ≤ lo := by dsimp [lo]; rw [mul_div_assoc]; exact sub_nonneg.mpr hsmall
  have hL : lo*C = C-((r:ℝ)+1)*V := by dsimp [lo,C]; field_simp
  have hU : hi*C = C+V := by dsimp [hi,C]; field_simp
  have hbounds (b : Cells S) :
      (lo*C)^r/r.factorial ≤ (((allowed b H).card.choose r : ℕ):ℝ) ∧
      (((allowed b H).card.choose r : ℕ):ℝ) ≤ (hi*C)^r/r.factorial := by
    let m := (allowed b H).card
    let k := H / period S
    obtain ⟨hl,hu⟩ := allowed_block_bounds b H
    have hl' : (k:ℝ)*V ≤ m := by dsimp only [k,V,m]; exact_mod_cast hl
    have hu' : (m:ℝ) ≤ ((k:ℝ)+1)*V := by dsimp only [k,V,m]; exact_mod_cast hu
    have hk₁ : (k:ℝ)*Q ≤ H := by dsimp only [k,Q]; exact_mod_cast Nat.div_mul_le_self H (period S)
    have hk₂ : (H:ℝ) ≤ ((k:ℝ)+1)*Q := by
      have := Nat.mod_lt H (period_pos S)
      have hh := Nat.mod_add_div H (period S)
      have : H ≤ (k+1)*period S := by dsimp [k]; rw [Nat.add_mul,one_mul,Nat.mul_comm (H/period S)]; omega
      dsimp only [Q]
      exact_mod_cast this
    have hml : C-V ≤ m := by
      have hc : C ≤ ((k:ℝ)+1)*V := (div_le_iff₀ hQ).mpr (by
        convert mul_le_mul_of_nonneg_right hk₂ (by linarith : 0 ≤ V) using 1 <;> ring)
      linarith
    have hmu : (m:ℝ) ≤ C+V := by
      have hc : (k:ℝ)*V ≤ C := (le_div_iff₀ hQ).mpr (by
        convert mul_le_mul_of_nonneg_right hk₁ (by linarith : 0 ≤ V) using 1 <;> ring)
      linarith
    have hmcut : (m:ℝ)-(r:ℝ) ≤ ((m+1-r : ℕ):ℝ) := by
      have h : m ≤ (m+1-r)+r := by omega
      exact (sub_le_iff_le_add).mpr (by exact_mod_cast h)
    constructor
    · apply le_trans _ (Nat.pow_le_choose r m)
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply pow_le_pow_left₀ (mul_nonneg hlo hC.le)
      rw [hL]
      nlinarith [mul_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r) (sub_nonneg.mpr hV)]
    · apply (Nat.choose_le_pow_div r m).trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply pow_le_pow_left₀ (Nat.cast_nonneg m)
      simpa [hU] using hmu
  have he : headMean r H y = (∑ b : Cells S, (((allowed b H).card.choose r : ℕ):ℝ))/(Q*C^r) := by
    rw [headMean, head_sum_eq_choose]
    change _ / Q / (V/Q)^r / (H:ℝ)^r = _ / (Q*C^r)
    dsimp only [C]
    rw [mul_div_assoc, mul_pow]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he]
  change lo^r/r.factorial ≤ _ ∧ _ ≤ hi^r/r.factorial
  have hp := mul_pos hQ (pow_pos hC r)
  constructor
  · apply (le_div_iff₀ hp).mpr
    calc _ = ∑ _b : Cells S, (lo*C)^r/r.factorial := by simp only [sum_const,card_univ,nsmul_eq_mul,card_cells,Q,mul_pow]; ring
         _ ≤ _ := sum_le_sum fun b _ => (hbounds b).1
  · apply (div_le_iff₀ hp).mpr
    calc _ ≤ ∑ _b : Cells S, (hi*C)^r/r.factorial := sum_le_sum fun b _ => (hbounds b).2
         _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul,card_cells,Q,mul_pow]; ring

end RiemannResearch.Analysis.Gallagher
