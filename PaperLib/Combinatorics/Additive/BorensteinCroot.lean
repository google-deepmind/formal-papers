module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.Additive.TupleSumsetHalving
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-!
# The Borenstein–Croot Higher-Uniformity Balog–Szemerédi–Gowers Theorem

This module develops restricted `k`-tuple sumsets `Finset.tupleAddSumset` in commutative additive
monoids and groups, proves base cases and hypothesis-sharpness counterexamples, and proves the
Borenstein–Croot (2011) higher-uniformity Balog–Szemerédi–Gowers theorem together with its
quantitative corollaries:

1. **Restricted tuple sumsets**:
   - `Finset.tupleAddSumset S` for `S : Finset (Fin k → G)`, with its basic API
     (`Finset.tupleAddSumset_def`, `Finset.mem_tupleAddSumset_iff`, `Finset.tupleAddSumset_empty`,
     `Finset.tupleAddSumset_singleton`, `Finset.tupleAddSumset_nonempty_iff`,
     `Finset.tupleAddSumset_mono`, `Finset.card_tupleAddSumset_le`).
   - Exact agreement with iterated Minkowski sumsets on Cartesian powers
     (`Finset.tupleAddSumset_piFinset_const : tupleAddSumset (A^k) = k • A`), inclusion
     `Finset.tupleAddSumset_subset_nsmul`, and the single-coordinate pigeonhole bound
     `Finset.card_le_card_pow_mul_card_tupleAddSumset` in abelian groups.
2. **Base cases and hypothesis-sharpness counterexamples**:
   - Monotonicity `Finset.card_nsmul_le_card_nsmul_of_le` (`#(j • A) ≤ #(k • A)` for `A.Nonempty`
     and `j ≤ k`), the full-Cartesian-power (`δ = 0`) Plünnecke–Ruzsa base case
     `Finset.card_nsmul_le_of_card_nsmul_le_rpow` and `Finset.borenstein_croot_full_piFinset`, and
     the finite-subgroup containment base case `Finset.card_nsmul_le_of_subset_addSubgroup`.
   - The integer powers-of-two Sidon/dissociated set `Finset.geomTwoInt n = {2^i : 0 ≤ i < n} ⊆ ℤ`
     (`Finset.card_geomTwoInt`, `Finset.injOn_sum_powersetCard_geomTwoInt`,
     `Finset.choose_le_card_nsmul_of_subset_geomTwoInt`) and refutation of the Borenstein–Croot
     conclusion at arity `k = 2` (`Finset.not_borenstein_croot_at_k_eq_two`).
   - Collapse of the small-growth conclusion when `0 < c < 1` and `0 < ε < (1 - c) / c`
     (`Finset.lt_card_one_nsmul_of_lt_one`, `Finset.not_exists_subset_range_one_nsmul_le`,
     `Finset.exists_eps_not_exists_subset_range_one_nsmul_le`).
3. **Borenstein–Croot Higher-Uniformity BSG Theorem and corollaries**:
   - `Finset.borenstein_croot_higher_bsg`, proved by suffix pigeonhole reduction to a dyadic arity
     `2 ^ T`, iterative dyadic tuple-sumset halving
     (`PaperLib.Combinatorics.Additive.TupleSumsetHalving`), and Plünnecke–Ruzsa transfer from a
     small-doubling BSG core.
   - Quantitative consequences: `Finset.borenstein_croot_higher_bsg_lt_quarter`,
     `Finset.borenstein_croot_higher_bsg_single_k`,
     `Finset.borenstein_croot_higher_bsg_exists_k_ge`, and
     `Finset.borenstein_croot_higher_bsg_piFinset`.

## Main declarations

* `Finset.tupleAddSumset`, `Finset.tupleAddSumset_def`, `Finset.mem_tupleAddSumset_iff`,
  `Finset.tupleAddSumset_empty`, `Finset.tupleAddSumset_mono`,
  `Finset.tupleAddSumset_piFinset_const`, `Finset.card_le_card_pow_mul_card_tupleAddSumset`
* `Finset.card_nsmul_le_card_nsmul_of_le`, `Finset.card_nsmul_le_of_card_nsmul_le_rpow`,
  `Finset.borenstein_croot_full_piFinset`, `Finset.card_nsmul_le_of_subset_addSubgroup`
* `Finset.geomTwoInt`, `Finset.card_geomTwoInt`, `Finset.injOn_sum_powersetCard_geomTwoInt`,
  `Finset.choose_le_card_nsmul_of_subset_geomTwoInt`, `Finset.not_borenstein_croot_at_k_eq_two`,
  `Finset.lt_card_one_nsmul_of_lt_one`, `Finset.not_exists_subset_range_one_nsmul_le`,
  `Finset.exists_eps_not_exists_subset_range_one_nsmul_le`
* `Finset.borenstein_croot_higher_bsg`
* `Finset.borenstein_croot_higher_bsg_lt_quarter`,
  `Finset.borenstein_croot_higher_bsg_single_k`,
  `Finset.borenstein_croot_higher_bsg_exists_k_ge`,
  `Finset.borenstein_croot_higher_bsg_piFinset`

## References

* Lisa Sauermann, Dmitrii Zakharov, *On the Erd\H{o}s--Ginzburg--Ziv Problem in large
  dimension*, arXiv:2302.14737 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

namespace Finset

/-! ### Restricted Tuple Sumsets and Iterated Minkowski Sums -/

section TupleAddSumset

/-- Restricted `k`-tuple sumset `Σ(S) = {∑ i, y i | y ∈ S}` of a finite set of `k`-tuples
`S ⊆ G^k` in a commutative additive monoid `G`. -/
def tupleAddSumset {G : Type*} [AddCommMonoid G] [DecidableEq G] {k : ℕ}
    (S : Finset (Fin k → G)) : Finset G :=
  S.image fun y ↦ ∑ i : Fin k, y i

/-- Definitional unfolding of `Finset.tupleAddSumset`. -/
theorem tupleAddSumset_def {G : Type*} [AddCommMonoid G] [DecidableEq G] {k : ℕ}
    (S : Finset (Fin k → G)) : tupleAddSumset S = S.image fun y ↦ ∑ i : Fin k, y i := rfl

/-- Membership characterization for `Finset.tupleAddSumset`. -/
@[simp, grind =]
theorem mem_tupleAddSumset_iff {G : Type*} [AddCommMonoid G] [DecidableEq G] {k : ℕ}
    {S : Finset (Fin k → G)} {x : G} :
    x ∈ tupleAddSumset S ↔ ∃ y ∈ S, (∑ i : Fin k, y i) = x := mem_image

/-- The restricted tuple sumset of the empty tuple family is empty. -/
@[simp]
theorem tupleAddSumset_empty {G : Type*} [AddCommMonoid G] [DecidableEq G] {k : ℕ} :
    tupleAddSumset (∅ : Finset (Fin k → G)) = ∅ := image_empty _

/-- The restricted tuple sumset of a singleton `{y}` is `{∑ i, y i}`. -/
@[simp]
theorem tupleAddSumset_singleton {G : Type*} [AddCommMonoid G] [DecidableEq G] {k : ℕ}
    (y : Fin k → G) :
    tupleAddSumset ({y} : Finset (Fin k → G)) = {∑ i : Fin k, y i} := image_singleton _ y

/-- `Finset.tupleAddSumset S` is nonempty if and only if `S` is nonempty. -/
@[simp]
theorem tupleAddSumset_nonempty_iff {G : Type*} [AddCommMonoid G] [DecidableEq G] {k : ℕ}
    {S : Finset (Fin k → G)} : (tupleAddSumset S).Nonempty ↔ S.Nonempty := image_nonempty

/-- Monotonicity of `Finset.tupleAddSumset` with respect to tuple-family inclusion. -/
@[mono, gcongr]
theorem tupleAddSumset_mono {G : Type*} [AddCommMonoid G] [DecidableEq G] {k : ℕ}
    {S T : Finset (Fin k → G)} (hST : S ⊆ T) :
    tupleAddSumset S ⊆ tupleAddSumset T := image_subset_image hST

/-- Cardinality of `Finset.tupleAddSumset S` is at most `#S`. -/
theorem card_tupleAddSumset_le {G : Type*} [AddCommMonoid G] [DecidableEq G] {k : ℕ}
    (S : Finset (Fin k → G)) : #(tupleAddSumset S) ≤ #S := card_image_le

/-- On the full Cartesian power `A^k`, `Finset.tupleAddSumset` coincides with the iterated
Minkowski sumset `k • A`. -/
theorem tupleAddSumset_piFinset_const {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (k : ℕ) (A : Finset G) :
    tupleAddSumset (Fintype.piFinset fun _ : Fin k ↦ A) = k • A := by
  induction k with
  | zero =>
    ext x
    simp only [mem_tupleAddSumset_iff, Fintype.mem_piFinset, IsEmpty.forall_iff, true_and,
      univ_eq_empty, sum_empty, zero_nsmul, mem_zero]
    exact ⟨fun ⟨_, hx⟩ ↦ hx.symm, fun hx ↦ ⟨Fin.elim0, hx.symm⟩⟩
  | succ k ih =>
    ext x
    rw [succ_nsmul', mem_add, ← ih]
    simp only [mem_tupleAddSumset_iff, Fintype.mem_piFinset]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, rfl⟩
      rw [Fin.sum_univ_succ]
      exact ⟨y 0, hy 0, ∑ i : Fin k, y i.succ, ⟨fun i ↦ y i.succ, fun i ↦ hy i.succ, rfl⟩, rfl⟩
    · rintro ⟨a, ha, u, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨Fin.cases a z, fun j ↦ Fin.cases ha hz j, ?_⟩
      simp [Fin.sum_univ_succ]

/-- Whenever every tuple in `S` has entries in `A`, `tupleAddSumset S` is contained in `k • A`. -/
theorem tupleAddSumset_subset_nsmul {G : Type*} [AddCommMonoid G] [DecidableEq G] {k : ℕ}
    {S : Finset (Fin k → G)} {A : Finset G} (hSA : ∀ y ∈ S, ∀ i : Fin k, y i ∈ A) :
    tupleAddSumset S ⊆ k • A := by
  rw [← tupleAddSumset_piFinset_const k A]
  exact tupleAddSumset_mono fun y hy ↦ Fintype.mem_piFinset.mpr (hSA y hy)

/-- Single-coordinate pigeonhole bound in an abelian group: for `k ≥ 1` and `S ⊆ A^k`,
`#S ≤ #A ^ (k - 1) * #(tupleAddSumset S)`. -/
theorem card_le_card_pow_mul_card_tupleAddSumset {G : Type*} [AddCommGroup G] [DecidableEq G]
    {k : ℕ} (hk : 1 ≤ k) {A : Finset G} {S : Finset (Fin k → G)}
    (hSA : ∀ y ∈ S, ∀ i : Fin k, y i ∈ A) :
    #S ≤ #A ^ (k - 1) * #(tupleAddSumset S) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let P : Finset ((Fin m → G) × G) := (Fintype.piFinset fun _ : Fin m ↦ A) ×ˢ tupleAddSumset S
  let f : (Fin (m + 1) → G) → (Fin m → G) × G := fun y ↦ (fun i ↦ y i.succ, ∑ j : Fin (m + 1), y j)
  have hmaps : Set.MapsTo f (S : Set _) (P : Set _) := fun y hy ↦ by
    rw [mem_coe] at hy ⊢
    exact mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ hSA y hy i.succ,
      mem_tupleAddSumset_iff.mpr ⟨y, hy, rfl⟩⟩
  have hinj : Set.InjOn f (S : Set _) := fun y₁ _ y₂ _ hfeq ↦ by
    rcases Prod.mk.injEq _ _ _ _ |>.mp hfeq with ⟨htail, hsum⟩
    have htsum := congrArg (fun z : Fin m → G ↦ ∑ i : Fin m, z i) htail
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, htsum] at hsum
    ext j
    exact Fin.cases (add_right_cancel hsum) (congrFun htail) j
  exact (card_le_card_of_injOn f hmaps hinj).trans_eq (by simp [P, card_product])

end TupleAddSumset

/-! ### Base Cases under standard Lean axioms -/

section BaseCases

/-- Monotonicity of iterated sumset cardinalities `#(j • A) ≤ #(k • A)` for `j ≤ k` when `A` is
nonempty, proved by injecting `j • A` into `k • A` via translation by `(k - j) • a₀`. -/
theorem card_nsmul_le_card_nsmul_of_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) {j k : ℕ} (hjk : j ≤ k) :
    #(j • A) ≤ #(k • A) := by
  obtain ⟨a₀, ha₀⟩ := hA
  have hsub : j • A + {(k - j) • a₀} ⊆ k • A := by
    have hsub' : j • A + (k - j) • ({a₀} : Finset G) ⊆ j • A + (k - j) • A :=
      add_subset_add_left (nsmul_subset_nsmul_left (singleton_subset_iff.mpr ha₀))
    rwa [nsmul_singleton, ← add_nsmul, Nat.add_sub_of_le hjk] at hsub'
  simpa only [card_add_singleton] using card_le_card hsub

private lemma prod_Ico_nsmul_div {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) :
    ∀ {m : ℕ}, 1 ≤ m →
      (∏ j ∈ Finset.Ico 1 m, ((#((j + 1) • A) : ℝ) / (#(j • A) : ℝ))) =
        (#(m • A) : ℝ) / (#A : ℝ)
  | 0, hm => absurd hm (by omega)
  | 1, _ => by
    have hpos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
    simp [div_self hpos.ne']
  | m + 2, _ => by
    have hne : ((m + 1) • A).Nonempty := hA.nsmul
    have hpos : (0 : ℝ) < (#((m + 1) • A) : ℝ) := Nat.cast_pos.mpr hne.card_pos
    rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ m + 1), prod_Ico_nsmul_div hA (by omega),
      div_mul_div_cancel₀' hpos.ne']

/-- Unconditional base case of Borenstein–Croot at `δ = 0` (`S = A^k`) in Lean with standard
axioms via telescoping pigeonhole and the Plünnecke–Ruzsa inequality: if `2 ≤ k`,
`c - 1 ≤ c * ε * (k - 1)`, and `#(k • A) ≤ (#A) ^ c`, then `#(ℓ' • A) ≤ (#A) ^ (c * (1 + ε * ℓ'))`
for every `ℓ' : ℕ`. -/
theorem card_nsmul_le_of_card_nsmul_le_rpow {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) {c ε : ℝ}
    {k : ℕ} (hk : 2 ≤ k) (hkc : c - 1 ≤ c * ε * ((k : ℝ) - 1))
    (hsum : (#(k • A) : ℝ) ≤ (#A : ℝ) ^ c) (ℓ' : ℕ) :
    (#(ℓ' • A) : ℝ) ≤ (#A : ℝ) ^ (c * (1 + ε * (ℓ' : ℝ))) := by
  let M : ℝ := (#A : ℝ)
  have hM1 : 1 ≤ M := Nat.one_le_cast.mpr hA.card_pos
  have hM0 : 0 < M := by linarith
  let r : ℕ → ℝ := fun j ↦ (#((j + 1) • A) : ℝ) / (#(j • A) : ℝ)
  have hIco : (Finset.Ico 1 k).Nonempty := nonempty_Ico.mpr (by omega)
  obtain ⟨j₀, hj₀mem, hj₀min⟩ := exists_min_image (Finset.Ico 1 k) r hIco
  have hj₀_bounds : 1 ≤ j₀ ∧ j₀ < k := mem_Ico.mp hj₀mem
  have hr₀_nonneg : 0 ≤ r j₀ := by positivity
  have hpow_le : r j₀ ^ (k - 1) ≤ (M ^ (c * ε)) ^ (k - 1) := by
    calc
      r j₀ ^ (k - 1)
        = ∏ _j ∈ Finset.Ico 1 k, r j₀ := by simp [Nat.card_Ico]
      _ ≤ ∏ j ∈ Finset.Ico 1 k, r j := by
        gcongr with j hj
        exact hj₀min j hj
      _ = (#(k • A) : ℝ) / M := prod_Ico_nsmul_div hA (by omega)
      _ ≤ M ^ c / M := div_le_div_of_nonneg_right hsum hM0.le
      _ = M ^ (c - 1) := by
        rw [div_eq_iff hM0.ne', ← Real.rpow_add_one hM0.ne', sub_add_cancel]
      _ ≤ M ^ (c * ε * ((k : ℝ) - 1)) := Real.rpow_le_rpow_of_exponent_le hM1 hkc
      _ = (M ^ (c * ε)) ^ (k - 1) := by
        have hk1 : (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        rw [hk1, Real.rpow_mul hM0.le, Real.rpow_natCast]
  have hr₀ : r j₀ ≤ M ^ (c * ε) :=
    le_of_pow_le_pow_left₀ (by omega : k - 1 ≠ 0) (by positivity) hpow_le
  have hpr_rat := pluennecke_ruzsa_inequality_nsmul_add (A := j₀ • A) hA.nsmul A ℓ'
  rw [← succ_nsmul] at hpr_rat
  have hpr : (#(ℓ' • A) : ℝ) ≤ r j₀ ^ ℓ' * (#(j₀ • A) : ℝ) := by
    have hcast : ((#(ℓ' • A) : ℚ≥0) : ℝ) ≤
        ((((#((j₀ + 1) • A) / #(j₀ • A) : ℚ≥0) ^ ℓ' * #(j₀ • A) : ℚ≥0)) : ℝ) :=
      NNRat.cast_le.mpr hpr_rat
    simpa only [r, NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_div, NNRat.cast_natCast] using hcast
  have hj₀_card : (#(j₀ • A) : ℝ) ≤ M ^ c :=
    (Nat.cast_le.mpr (card_nsmul_le_card_nsmul_of_le hA hj₀_bounds.2.le)).trans hsum
  calc
    (#(ℓ' • A) : ℝ) ≤ r j₀ ^ ℓ' * (#(j₀ • A) : ℝ) := hpr
    _ ≤ (M ^ (c * ε)) ^ ℓ' * M ^ c := by gcongr
    _ = M ^ (c * ε * (ℓ' : ℝ)) * M ^ c := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]
    _ = M ^ (c * (1 + ε * (ℓ' : ℝ))) := by
      rw [← Real.rpow_add hM0]
      congr 1
      ring

/-- Full-Cartesian-power (`δ = 0`, `S = A^k`) formulation of the Plünnecke–Ruzsa base case in Lean
with standard axioms: for every `0 < ε` and `1 < c`, there exists `k₀ ≥ 2` such that for all
`k ≥ k₀` and nonempty `A`, `#(tupleAddSumset (A^k)) ≤ (#A) ^ c` yields the Borenstein–Croot
conclusion on `A' = A`. -/
theorem borenstein_croot_full_piFinset {ε c : ℝ} (hε : 0 < ε) (hc : 1 < c) :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      ∀ {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G),
        A.Nonempty →
        (#(tupleAddSumset (Fintype.piFinset fun _ : Fin k ↦ A)) : ℝ) ≤ (#A : ℝ) ^ c →
        ∃ A' ⊆ A,
          (#A : ℝ) ^ (1 - ε) ≤ (#A' : ℝ) ∧
          ∀ ℓ' : ℕ, 1 ≤ ℓ' →
            (#(ℓ' • A') : ℝ) ≤ (#A' : ℝ) ^ (c * (1 + ε * (ℓ' : ℝ))) := by
  have hc0 : 0 < c := by linarith
  have hcε : 0 < c * ε := mul_pos hc0 hε
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (max 2 (1 + (c - 1) / (c * ε)))
  have hk₀2 : 2 ≤ k₀ := by
    have : (2 : ℝ) < (k₀ : ℝ) := (le_max_left 2 _).trans_lt hk₀
    exact_mod_cast this.le
  refine ⟨k₀, hk₀2, fun k hk {G} _ _ A hA hsum ↦ ?_⟩
  rw [tupleAddSumset_piFinset_const] at hsum
  have hk2 : 2 ≤ k := hk₀2.trans hk
  have hk_gt : 1 + (c - 1) / (c * ε) < (k : ℝ) :=
    ((le_max_right 2 _).trans_lt hk₀).trans_le (Nat.cast_le.mpr hk)
  have hkc : c - 1 ≤ c * ε * ((k : ℝ) - 1) := by
    have hdiv : (c - 1) / (c * ε) ≤ (k : ℝ) - 1 := by linarith
    have hmul := (div_le_iff₀' hcε).mp hdiv
    linarith
  have hM1 : (1 : ℝ) ≤ (#A : ℝ) := Nat.one_le_cast.mpr hA.card_pos
  refine ⟨A, Subset.rfl, ?_, fun ℓ' _ ↦
    card_nsmul_le_of_card_nsmul_le_rpow hA hk2 hkc hsum ℓ'⟩
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hM1 (by linarith : 1 - ε ≤ 1)

/-- Finite-subgroup containment base case under standard Lean axioms: if `A` is nonempty and
contained in a finite subgroup `H ≤ G` with `Fintype.card H ≤ (#A) ^ c` (`0 ≤ c`, `0 ≤ ε`), then
`#(ℓ' • A) ≤ (#A) ^ (c * (1 + ε * ℓ'))` for every `ℓ' : ℕ`. -/
theorem card_nsmul_le_of_subset_addSubgroup {G : Type*} [AddCommGroup G] [DecidableEq G]
    (H : AddSubgroup G) [Fintype H] {A : Finset G} (hA : A.Nonempty)
    (hAH : ∀ a ∈ A, a ∈ H) {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (hH : (Fintype.card H : ℝ) ≤ (#A : ℝ) ^ c) (ℓ' : ℕ) :
    (#(ℓ' • A) : ℝ) ≤ (#A : ℝ) ^ (c * (1 + ε * (ℓ' : ℝ))) := by
  have hmem : ∀ n : ℕ, ∀ x ∈ n • A, x ∈ H := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rw [zero_nsmul, mem_zero] at hx
      exact hx ▸ H.zero_mem
    | succ n ih =>
      intro x hx
      rw [succ_nsmul, mem_add] at hx
      rcases hx with ⟨u, hu, a, ha, rfl⟩
      exact H.add_mem (ih u hu) (hAH a ha)
  have hsub : ℓ' • A ⊆ (Finset.univ : Finset H).map ⟨Subtype.val, Subtype.val_injective⟩ := by
    intro x hx
    exact mem_map.mpr ⟨⟨x, hmem ℓ' x hx⟩, mem_univ _, rfl⟩
  have hcard_nat : #(ℓ' • A) ≤ Fintype.card H := by
    simpa only [card_map, card_univ] using card_le_card hsub
  have hM1 : (1 : ℝ) ≤ (#A : ℝ) := Nat.one_le_cast.mpr hA.card_pos
  have hexp : c ≤ c * (1 + ε * (ℓ' : ℝ)) := by
    have : 0 ≤ c * (ε * (ℓ' : ℝ)) := by positivity
    linarith
  calc
    (#(ℓ' • A) : ℝ) ≤ (Fintype.card H : ℝ) := Nat.cast_le.mpr hcard_nat
    _ ≤ (#A : ℝ) ^ c := hH
    _ ≤ (#A : ℝ) ^ (c * (1 + ε * (ℓ' : ℝ))) := Real.rpow_le_rpow_of_exponent_le hM1 hexp

end BaseCases

/-! ### Hypothesis-Sharpness Counterexamples under standard Lean axioms -/

section Sharpness

/-- The integer powers-of-two dissociated set `{2^0, 2^1, ..., 2^{n-1}} ⊆ ℤ` of cardinality `n`,
used to refute the Borenstein–Croot conclusion at arity `k = 2`. -/
def geomTwoInt (n : ℕ) : Finset ℤ :=
  (Finset.range n).image fun i : ℕ ↦ (2 : ℤ) ^ i

/-- Definitional unfolding of `Finset.geomTwoInt`. -/
theorem geomTwoInt_def (n : ℕ) : geomTwoInt n = (Finset.range n).image fun i : ℕ ↦ (2 : ℤ) ^ i :=
  rfl

/-- `Finset.geomTwoInt 0` is empty. -/
@[simp]
theorem geomTwoInt_zero : geomTwoInt 0 = ∅ := by simp [geomTwoInt]

/-- Membership characterization for `Finset.geomTwoInt`. -/
@[simp, grind =]
theorem mem_geomTwoInt_iff {n : ℕ} {x : ℤ} : x ∈ geomTwoInt n ↔ ∃ i < n, (2 : ℤ) ^ i = x := by
  simp [geomTwoInt]

/-- Cardinality of `Finset.geomTwoInt n` is `n`. -/
@[simp]
theorem card_geomTwoInt (n : ℕ) : #(geomTwoInt n) = n := by
  have hinj : Function.Injective (fun i : ℕ ↦ (2 : ℤ) ^ i) :=
    StrictMono.injective fun _ _ hij ↦ pow_lt_pow_right₀ (by norm_num : (1 : ℤ) < 2) hij
  rw [geomTwoInt, card_image_of_injective _ hinj, card_range]

private lemma geomTwoInt_succ (n : ℕ) :
    geomTwoInt (n + 1) = insert ((2 : ℤ) ^ n) (geomTwoInt n) := by
  rw [geomTwoInt, range_add_one, image_insert, ← geomTwoInt]

private lemma two_pow_notMem_geomTwoInt (n : ℕ) : (2 : ℤ) ^ n ∉ geomTwoInt n := by
  rw [mem_geomTwoInt_iff]
  exact fun ⟨_, hi, heq⟩ ↦ (pow_lt_pow_right₀ (by norm_num : (1 : ℤ) < 2) hi).ne heq

private lemma pos_of_mem_geomTwoInt {n : ℕ} {x : ℤ} (hx : x ∈ geomTwoInt n) : 0 < x := by
  obtain ⟨i, -, rfl⟩ := mem_geomTwoInt_iff.mp hx
  positivity

private lemma sum_geomTwoInt (n : ℕ) : ∑ x ∈ geomTwoInt n, x = (2 : ℤ) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [geomTwoInt_succ, sum_insert (two_pow_notMem_geomTwoInt n), ih]; ring

private lemma sum_subset_geomTwoInt_lt {n : ℕ} {B : Finset ℤ} (hB : B ⊆ geomTwoInt n) :
    ∑ x ∈ B, x < (2 : ℤ) ^ n := by
  have hle := sum_le_sum_of_subset_of_nonneg hB fun x hx _ ↦ (pos_of_mem_geomTwoInt hx).le
  rw [sum_geomTwoInt] at hle
  linarith

private lemma eq_of_subset_geomTwoInt_of_sum_eq :
    ∀ {n : ℕ} {B₁ B₂ : Finset ℤ},
      B₁ ⊆ geomTwoInt n → B₂ ⊆ geomTwoInt n → ∑ x ∈ B₁, x = ∑ x ∈ B₂, x → B₁ = B₂
  | 0, B₁, B₂, hB₁, hB₂, _ => by
    rw [geomTwoInt_zero, subset_empty] at hB₁ hB₂
    exact hB₁.trans hB₂.symm
  | n + 1, B₁, B₂, hB₁, hB₂, hsum => by
    let p : ℤ := (2 : ℤ) ^ n
    rw [geomTwoInt_succ, subset_insert_iff] at hB₁ hB₂
    have hnonneg₁ : 0 ≤ ∑ x ∈ B₁.erase p, x :=
      sum_nonneg fun x hx ↦ (pos_of_mem_geomTwoInt (hB₁ hx)).le
    have hnonneg₂ : 0 ≤ ∑ x ∈ B₂.erase p, x :=
      sum_nonneg fun x hx ↦ (pos_of_mem_geomTwoInt (hB₂ hx)).le
    by_cases hp₁ : p ∈ B₁ <;> by_cases hp₂ : p ∈ B₂
    · have hsum_erase : ∑ x ∈ B₁.erase p, x = ∑ x ∈ B₂.erase p, x := by
        have h₁ := add_sum_erase B₁ id hp₁
        have h₂ := add_sum_erase B₂ id hp₂
        dsimp only [id] at h₁ h₂
        linarith
      rw [← insert_erase hp₁, ← insert_erase hp₂,
        eq_of_subset_geomTwoInt_of_sum_eq hB₁ hB₂ hsum_erase]
    · exfalso
      have hlt := sum_subset_geomTwoInt_lt (erase_eq_of_notMem hp₂ ▸ hB₂)
      have h₁ := add_sum_erase B₁ id hp₁
      dsimp only [id] at h₁
      linarith
    · exfalso
      have hlt := sum_subset_geomTwoInt_lt (erase_eq_of_notMem hp₁ ▸ hB₁)
      have h₂ := add_sum_erase B₂ id hp₂
      dsimp only [id] at h₂
      linarith
    · rw [erase_eq_of_notMem hp₁] at hB₁
      rw [erase_eq_of_notMem hp₂] at hB₂
      exact eq_of_subset_geomTwoInt_of_sum_eq hB₁ hB₂ hsum

/-- Subset-sum injectivity on `A'.powersetCard ℓ'` for any subset `A' ⊆ geomTwoInt n` and any
`ℓ' : ℕ`. -/
theorem injOn_sum_powersetCard_geomTwoInt {n : ℕ} {A' : Finset ℤ}
    (hA' : A' ⊆ geomTwoInt n) (ℓ' : ℕ) :
    Set.InjOn (fun B : Finset ℤ ↦ ∑ x ∈ B, x) (A'.powersetCard ℓ' : Set (Finset ℤ)) :=
  fun _ hB₁ _ hB₂ hsum ↦ eq_of_subset_geomTwoInt_of_sum_eq
    ((mem_powersetCard.mp hB₁).1.trans hA') ((mem_powersetCard.mp hB₂).1.trans hA') hsum

private lemma sum_mem_card_nsmul {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {A' B : Finset G} (hBA : B ⊆ A') : (∑ x ∈ B, x) ∈ #B • A' := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert a B₀ ha ih =>
    rw [card_insert_of_notMem ha, succ_nsmul', sum_insert ha]
    exact add_mem_add (hBA (mem_insert_self a B₀)) (ih ((subset_insert a B₀).trans hBA))

/-- Every subset `A' ⊆ geomTwoInt n` satisfies `(#A').choose ℓ' ≤ #(ℓ' • A')` for all `ℓ' : ℕ`. -/
theorem choose_le_card_nsmul_of_subset_geomTwoInt {n : ℕ} {A' : Finset ℤ}
    (hA' : A' ⊆ geomTwoInt n) (ℓ' : ℕ) : (#A').choose ℓ' ≤ #(ℓ' • A') := by
  rw [← card_powersetCard]
  refine card_le_card_of_injOn (fun B : Finset ℤ ↦ ∑ x ∈ B, x) (fun B hB ↦ ?_)
    (injOn_sum_powersetCard_geomTwoInt hA' ℓ')
  rw [mem_coe] at hB ⊢
  obtain ⟨hBA, hcard⟩ := mem_powersetCard.mp hB
  exact hcard ▸ sum_mem_card_nsmul hBA

/-- Sharpness of the large-arity requirement `k ≥ k₀(ε, c)` in the Borenstein–Croot theorem:
at arity `k = 2`, `c = 2`, and `ε = 1 / 4`, the Borenstein–Croot conclusion fails on `ℤ`. -/
theorem not_borenstein_croot_at_k_eq_two :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ (A : Finset ℤ) (S : Finset (Fin 2 → ℤ)),
        N₀ ≤ #A →
        (∀ y ∈ S, ∀ i : Fin 2, y i ∈ A) →
        (#A : ℝ) ^ ((2 : ℝ) - δ) ≤ (#S : ℝ) →
        (#(tupleAddSumset S) : ℝ) ≤ (#A : ℝ) ^ (2 : ℝ) →
        ∃ A' ⊆ A,
          (#A : ℝ) ^ (1 - (1 / 4 : ℝ)) ≤ (#A' : ℝ) ∧
          ∀ ℓ' : ℕ, 1 ≤ ℓ' →
            (#(ℓ' • A') : ℝ) ≤ (#A' : ℝ) ^ ((2 : ℝ) * (1 + (1 / 4 : ℝ) * (ℓ' : ℝ))) := by
  rintro ⟨δ, hδ, N₀, -, hBC⟩
  let n : ℕ := max N₀ (256 ^ 4)
  let A : Finset ℤ := geomTwoInt n
  let S : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ : Fin 2 ↦ A
  have hn_big : 256 ^ 4 ≤ n := le_max_right N₀ (256 ^ 4)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast ((by norm_num : 1 ≤ 256 ^ 4).trans hn_big)
  have hS_card : (#S : ℝ) = (n : ℝ) ^ (2 : ℝ) := by
    have hcard : #S = n ^ 2 := by simp [S, A, Fintype.card_piFinset]
    rw [hcard, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Nat.cast_pow]
  have hS_dense : (#A : ℝ) ^ ((2 : ℝ) - δ) ≤ (#S : ℝ) := by
    rw [card_geomTwoInt, hS_card]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hS_sum : (#(tupleAddSumset S) : ℝ) ≤ (#A : ℝ) ^ (2 : ℝ) := by
    rw [card_geomTwoInt, ← hS_card]
    exact_mod_cast card_tupleAddSumset_le S
  obtain ⟨A', hA'sub, hA'card, hA'growth⟩ :=
    hBC A S (by simp [A, n]) (fun y hy i ↦ Fintype.mem_piFinset.mp hy i) hS_dense hS_sum
  rw [card_geomTwoInt] at hA'card
  let M : ℕ := #A'
  have hM_big_real : (4096 : ℝ) ^ (2 : ℝ) ≤ (M : ℝ) := by
    have hn_le : (256 : ℝ) ^ (4 : ℝ) ≤ (n : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact_mod_cast hn_big
    have hn_rpow : ((256 : ℝ) ^ (4 : ℝ)) ^ (3 / 4 : ℝ) ≤ (n : ℝ) ^ (1 - (1 / 4 : ℝ)) := by
      rw [show (1 : ℝ) - (1 / 4 : ℝ) = 3 / 4 by norm_num]
      exact Real.rpow_le_rpow (by positivity) hn_le (by norm_num)
    have h256 : ((256 : ℝ) ^ (4 : ℝ)) ^ (3 / 4 : ℝ) = (4096 : ℝ) ^ (2 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 256)]; norm_num
    exact (h256 ▸ hn_rpow).trans hA'card
  have hM8 : (8 : ℝ) ≤ (M : ℝ) := (by norm_num : (8 : ℝ) ≤ (4096 : ℝ) ^ (2 : ℝ)).trans hM_big_real
  have hM4 : 4 ≤ M := by exact_mod_cast (by linarith : (4 : ℝ) ≤ (M : ℝ))
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hdesc_nat : (M - 4) ^ 5 ≤ 120 * M.choose 5 := by
    have hfact : 120 * M.choose 5 = M.descFactorial 5 := by
      simpa [Nat.factorial] using (Nat.descFactorial_eq_factorial_mul_choose M 5).symm
    rw [hfact, show (M - 4) ^ 5 = (M - 4) * ((M - 4) * ((M - 4) * ((M - 4) * (M - 4)))) by ring]
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero]
    gcongr <;> omega
  have hdesc_real : ((M : ℝ) - 4) ^ 5 ≤ 120 * (M.choose 5 : ℝ) := by
    have hcast : (((M - 4) ^ 5 : ℕ) : ℝ) ≤ ((120 * M.choose 5 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hdesc_nat
    rwa [Nat.cast_pow, Nat.cast_sub hM4, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat] at hcast
  have hchoose_low : (M : ℝ) ^ (5 : ℝ) / 3840 ≤ (#(5 • A') : ℝ) := by
    have hhalf : (M : ℝ) / 2 ≤ (M : ℝ) - 4 := by linarith
    have hpow5 : ((M : ℝ) / 2) ^ 5 ≤ ((M : ℝ) - 4) ^ 5 := by gcongr
    have h5_rpow : (M : ℝ) ^ (5 : ℝ) = (M : ℝ) ^ 5 := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hch : (M.choose 5 : ℝ) ≤ (#(5 • A') : ℝ) :=
      Nat.cast_le.mpr (choose_le_card_nsmul_of_subset_geomTwoInt hA'sub 5)
    rw [h5_rpow]
    have hdiv : ((M : ℝ) / 2) ^ 5 = (M : ℝ) ^ 5 / 32 := by ring
    linarith
  have hup : (#(5 • A') : ℝ) ≤ (M : ℝ) ^ (9 / 2 : ℝ) := by
    have h5 := hA'growth 5 (by omega)
    rwa [show (2 : ℝ) * (1 + (1 / 4 : ℝ) * ((5 : ℕ) : ℝ)) = 9 / 2 by norm_num] at h5
  have hsqrt : (4096 : ℝ) ≤ (M : ℝ) ^ (1 / 2 : ℝ) := by
    have hpow := Real.rpow_le_rpow (by positivity) hM_big_real (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4096),
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at hpow
  have h92_pos : 0 < (M : ℝ) ^ (9 / 2 : ℝ) := Real.rpow_pos_of_pos hM_pos _
  have hM5_split : 4096 * (M : ℝ) ^ (9 / 2 : ℝ) ≤ (M : ℝ) ^ (5 : ℝ) := by
    calc
      4096 * (M : ℝ) ^ (9 / 2 : ℝ)
        ≤ (M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (9 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hsqrt h92_pos.le
      _ = (M : ℝ) ^ (5 : ℝ) := by rw [← Real.rpow_add hM_pos]; norm_num
  linarith

/-- Sharpness of `1 < c`: when `0 < c`, `ε < 1`, and `ε < (1 - c) / c`, for every finite set `A` of
cardinality `#A ≥ 2` in a commutative additive monoid, every finite set `A' : Finset G` with
`(#A) ^ (1 - ε) ≤ #A'` satisfies `(#A') ^ (c * (1 + ε * 1)) < #(1 • A')`. -/
theorem lt_card_one_nsmul_of_lt_one {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {c ε : ℝ} (hc : 0 < c) (hε₁ : ε < 1) (hεc : ε < (1 - c) / c)
    {A A' : Finset G} (hA : 2 ≤ #A) (hA' : (#A : ℝ) ^ (1 - ε) ≤ (#A' : ℝ)) :
    (#A' : ℝ) ^ (c * (1 + ε * ((1 : ℕ) : ℝ))) < (#(1 • A') : ℝ) := by
  have hA_gt1 : (1 : ℝ) < (#A : ℝ) := by
    have : (2 : ℝ) ≤ (#A : ℝ) := Nat.cast_le.mpr hA
    linarith
  have hA'_gt1 : (1 : ℝ) < (#A' : ℝ) :=
    (Real.one_lt_rpow hA_gt1 (by linarith : 0 < 1 - ε)).trans_le hA'
  have hexp_lt1 : c * (1 + ε * ((1 : ℕ) : ℝ)) < 1 := by
    have hcε : c * ε < 1 - c := (lt_div_iff₀' hc).mp hεc
    push_cast
    linarith
  rw [one_nsmul]
  simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hA'_gt1 hexp_lt1

/-- Concrete sharpness witness on `Finset.range N` (`N ≥ 2`): for `0 < c`, `ε < 1`, and
`ε < (1 - c) / c`, no subset `A' ⊆ Finset.range N` with `N ^ (1 - ε) ≤ #A'` can satisfy
`#(1 • A') ≤ (#A') ^ (c * (1 + ε))`. -/
theorem not_exists_subset_range_one_nsmul_le {c ε : ℝ} (hc : 0 < c)
    (hε₁ : ε < 1) (hεc : ε < (1 - c) / c) {N : ℕ} (hN : 2 ≤ N) :
    ¬ ∃ A' ⊆ Finset.range N,
      (N : ℝ) ^ (1 - ε) ≤ (#A' : ℝ) ∧
      (#(1 • A') : ℝ) ≤ (#A' : ℝ) ^ (c * (1 + ε * ((1 : ℕ) : ℝ))) := by
  rintro ⟨A', -, hA'card, hA'le⟩
  have hlt := lt_card_one_nsmul_of_lt_one hc hε₁ hεc
    (A := Finset.range N) (by simpa using hN) (by simpa using hA'card)
  exact hlt.not_ge hA'le

/-- Necessity of `1 < c` across the full sub-unit regime `0 < c < 1`: for every `0 < c < 1`, there
exists `0 < ε < 1 / 2` such that for every `N ≥ 2`, no subset `A' ⊆ Finset.range N` with
`N ^ (1 - ε) ≤ #A'` satisfies `#(1 • A') ≤ (#A') ^ (c * (1 + ε))`. -/
theorem exists_eps_not_exists_subset_range_one_nsmul_le {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
      ∀ N : ℕ, 2 ≤ N →
        ¬ ∃ A' ⊆ Finset.range N,
          (N : ℝ) ^ (1 - ε) ≤ (#A' : ℝ) ∧
          (#(1 • A') : ℝ) ≤ (#A' : ℝ) ^ (c * (1 + ε * ((1 : ℕ) : ℝ))) := by
  have hgap : 0 < (1 - c) / (2 * c) := div_pos (by linarith) (by positivity)
  let ε : ℝ := min (1 / 4) ((1 - c) / (2 * c))
  have hε₀ : 0 < ε := lt_min (by norm_num) hgap
  have hε_half : ε < 1 / 2 := (min_le_left (1 / 4) _).trans_lt (by norm_num)
  have hεc : ε < (1 - c) / c := by
    have hle : ε ≤ (1 - c) / (2 * c) := min_le_right (1 / 4) _
    have hlt : (1 - c) / (2 * c) < (1 - c) / c := by
      rw [div_lt_div_iff_of_pos_left (by linarith) (by positivity) hc₀]
      linarith
    exact hle.trans_lt hlt
  exact ⟨ε, hε₀, hε_half, fun N hN ↦
    not_exists_subset_range_one_nsmul_le hc₀ (by linarith) hεc hN⟩

end Sharpness

/-! ### The Borenstein–Croot Theorem and Corollaries -/

section BorensteinCrootPillar

private def dyadicArity : ℕ → ℕ
  | 0 => 1
  | m + 1 => dyadicArity m + dyadicArity m

private lemma dyadicArity_pos : ∀ m : ℕ, 1 ≤ dyadicArity m
  | 0 => le_rfl
  | m + 1 => by
    have hm := dyadicArity_pos m
    dsimp [dyadicArity]
    omega

private lemma dyadicArity_mono {m n : ℕ} (hmn : m ≤ n) : dyadicArity m ≤ dyadicArity n := by
  induction hmn with
  | refl => exact le_rfl
  | @step p _ ih =>
    dsimp [dyadicArity]
    omega

private lemma two_mul_log_pow_add_one_le_rpow {r k₀ : ℕ} (hrk₀ : r ≤ k₀)
    {G : Type*} {A : Finset G} (hA₂ : 2 ≤ #A) {δ₀ δ_curr : ℝ} (hδ₀ : 0 < δ₀)
    (hδ_le : δ₀ ≤ δ_curr)
    (hN_big : 4 * (k₀ : ℝ) / (δ₀ * Real.log 2) + 2 ≤ (#A : ℝ) ^ (δ₀ / 2)) :
    2 * ((Nat.log 2 (#A ^ r) + 1 : ℕ) : ℝ) ≤ (#A : ℝ) ^ δ_curr := by
  let N : ℝ := (#A : ℝ)
  have hN₂ : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hA₂
  have hN₁ : (1 : ℝ) ≤ N := by linarith
  have hN_pos : 0 < N := by linarith
  let t : ℕ := Nat.log 2 (#A ^ r)
  have hpow_ne : #A ^ r ≠ 0 := pow_ne_zero r (by omega)
  have ht_pow : (2 : ℝ) ^ t ≤ N ^ r := by
    simpa only [N, t, Nat.cast_pow, Nat.cast_ofNat] using
      (Nat.cast_le (α := ℝ)).mpr (Nat.pow_log_le_self 2 hpow_ne)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht_log : (t : ℝ) * Real.log 2 ≤ (k₀ : ℝ) * Real.log N := by
    have h1 := Real.log_le_log (by positivity) ht_pow
    rw [Real.log_pow, Real.log_pow] at h1
    have hlogN_nn : 0 ≤ Real.log N := Real.log_nonneg hN₁
    have hrk : (r : ℝ) ≤ (k₀ : ℝ) := Nat.cast_le.mpr hrk₀
    exact h1.trans (mul_le_mul_of_nonneg_right hrk hlogN_nn)
  have hlog_rpow : Real.log N ≤ (2 / δ₀) * N ^ (δ₀ / 2) := by
    have h := Real.log_le_rpow_div hN_pos.le (half_pos hδ₀)
    linarith [show N ^ (δ₀ / 2) / (δ₀ / 2) = (2 / δ₀) * N ^ (δ₀ / 2) by ring]
  have ht_bound : 2 * (t : ℝ) ≤ (4 * (k₀ : ℝ) / (δ₀ * Real.log 2)) * N ^ (δ₀ / 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hδ₀ hlog2_pos)]
    have hmul := mul_le_mul_of_nonneg_left hlog_rpow (Nat.cast_nonneg k₀)
    have hsimp : (k₀ : ℝ) * (2 / δ₀ * N ^ (δ₀ / 2)) * δ₀ =
        2 * (k₀ : ℝ) * N ^ (δ₀ / 2) := by
      field_simp [hδ₀.ne']
    nlinarith
  have h1_le : (1 : ℝ) ≤ N ^ (δ₀ / 2) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hN₁ (half_pos hδ₀).le
  calc 2 * ((t + 1 : ℕ) : ℝ)
      = 2 * (t : ℝ) + 2 * 1 := by push_cast; ring
    _ ≤ (4 * (k₀ : ℝ) / (δ₀ * Real.log 2)) * N ^ (δ₀ / 2) + 2 * N ^ (δ₀ / 2) := by gcongr
    _ = (4 * (k₀ : ℝ) / (δ₀ * Real.log 2) + 2) * N ^ (δ₀ / 2) := by ring
    _ ≤ N ^ (δ₀ / 2) * N ^ (δ₀ / 2) := mul_le_mul_of_nonneg_right hN_big (by positivity)
    _ = N ^ δ₀ := by rw [← Real.rpow_add hN_pos, add_halves]
    _ ≤ N ^ δ_curr := Real.rpow_le_rpow_of_exponent_le hN₁ hδ_le

private lemma borenstein_croot_core_to_conclusion {ε c δ_curr : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) (hc : 1 < c) (hδ_le : δ_curr ≤ ε / 32)
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A A' H' Z : Finset G} (hA₂ : 2 ≤ #A) (hA'A : A' ⊆ A) (hH'_ne : H'.Nonempty)
    (hH'Z : (#H' : ℝ) ≤ (#Z : ℝ)) (hZ_le : (#Z : ℝ) ≤ (#A : ℝ) ^ c)
    {g₀ : G} (hg₀_sub : ({g₀} : Finset G) + A' ⊆ H')
    (hA'_low : (#A : ℝ) ^ (1 - 2 * δ_curr) *
      (#Z : ℝ) ^ (-(5 / 2 : ℝ) * (ε / (400 * c))) / 16 ≤ (#A' : ℝ))
    (hH'_doub : (#(H' + H') : ℝ) ≤
      2 ^ 44 * (#Z : ℝ) ^ (50 * (ε / (400 * c))) * (#H' : ℝ))
    (hN_16 : 16 ≤ (#A : ℝ) ^ (ε / 16))
    (hN_44 : (2 : ℝ) ^ 44 ≤ (#A : ℝ) ^ (c * (ε / (400 * c)))) :
    ∃ A₁ ⊆ A,
      (#A : ℝ) ^ (1 - ε) ≤ (#A₁ : ℝ) ∧
      ∀ ℓ' : ℕ, 1 ≤ ℓ' →
        (#(ℓ' • A₁) : ℝ) ≤ (#A₁ : ℝ) ^ (c * (1 + ε * (ℓ' : ℝ))) := by
  let N : ℝ := (#A : ℝ)
  let τ : ℝ := ε / (400 * c)
  have hN₂ : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hA₂
  have hN₁ : (1 : ℝ) ≤ N := by linarith
  have hN_pos : 0 < N := by linarith
  have hc_pos : 0 < c := by linarith
  have hτ_pos : 0 < τ := by dsimp [τ]; positivity
  have hcτ : c * τ = ε / 400 := by dsimp [τ]; field_simp [hc_pos.ne']
  have hH'_pos : (0 : ℝ) < (#H' : ℝ) := Nat.cast_pos.mpr hH'_ne.card_pos
  have hZ_pos : (0 : ℝ) < (#Z : ℝ) := hH'_pos.trans_le hH'Z
  have hZ_neg : N ^ (-(5 / 2 : ℝ) * (c * τ)) ≤ (#Z : ℝ) ^ (-(5 / 2 : ℝ) * τ) := by
    have h1 := Real.rpow_le_rpow_of_nonpos hZ_pos hZ_le (by nlinarith : -(5 / 2 : ℝ) * τ ≤ 0)
    rwa [← Real.rpow_mul hN_pos.le,
      show c * (-(5 / 2 : ℝ) * τ) = -(5 / 2 : ℝ) * (c * τ) by ring] at h1
  have h16_inv : N ^ (-(ε / 16)) ≤ 1 / 16 := by
    rw [Real.rpow_neg hN_pos.le, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hN_16
  have hA'_eta : N ^ (1 - ε / 4) ≤ (#A' : ℝ) := by
    have hexp_le : 1 - ε / 4 ≤ 1 - 2 * δ_curr - (5 / 2 : ℝ) * (c * τ) - ε / 16 := by
      rw [hcτ]
      linarith
    calc N ^ (1 - ε / 4)
        ≤ N ^ (1 - 2 * δ_curr - (5 / 2 : ℝ) * (c * τ) - ε / 16) :=
          Real.rpow_le_rpow_of_exponent_le hN₁ hexp_le
      _ = N ^ (1 - 2 * δ_curr) * N ^ (-(5 / 2 : ℝ) * (c * τ)) * N ^ (-(ε / 16)) := by
          rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
          congr 1
          ring
      _ ≤ N ^ (1 - 2 * δ_curr) * (#Z : ℝ) ^ (-(5 / 2 : ℝ) * τ) * (1 / 16) := by
          refine mul_le_mul ?_ h16_inv (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hZ_neg (by positivity)
      _ = N ^ (1 - 2 * δ_curr) * (#Z : ℝ) ^ (-(5 / 2 : ℝ) * τ) / 16 := by ring
      _ ≤ (#A' : ℝ) := hA'_low
  have hA'_card : N ^ (1 - ε) ≤ (#A' : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)).trans hA'_eta
  have hA'_one : (1 : ℝ) ≤ (#A' : ℝ) := by
    have h1 : (1 : ℝ) ≤ N ^ (1 - ε / 4) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith : (0 : ℝ) ≤ 1 - ε / 4)
    exact h1.trans hA'_eta
  have hN_le_A' : N ≤ (#A' : ℝ) ^ (1 / (1 - ε / 4)) := by
    have hden : 0 < 1 - ε / 4 := by linarith
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hN_pos.le _) hA'_eta
      (div_nonneg zero_le_one hden.le)
    rwa [← Real.rpow_mul hN_pos.le, mul_one_div_cancel hden.ne', Real.rpow_one] at hpow
  have hdoub_N : (#(H' + H') : ℝ) ≤ N ^ (51 * (c * τ)) * (#H' : ℝ) := by
    have hZ50 : (#Z : ℝ) ^ (50 * τ) ≤ N ^ (50 * (c * τ)) := by
      calc (#Z : ℝ) ^ (50 * τ)
          ≤ (N ^ c) ^ (50 * τ) := Real.rpow_le_rpow hZ_pos.le hZ_le (by positivity)
        _ = N ^ (50 * (c * τ)) := by
            rw [← Real.rpow_mul hN_pos.le]
            congr 1
            ring
    have hprod : 2 ^ 44 * (#Z : ℝ) ^ (50 * τ) ≤ N ^ (51 * (c * τ)) := by
      calc (2 : ℝ) ^ 44 * (#Z : ℝ) ^ (50 * τ)
          ≤ N ^ (c * τ) * N ^ (50 * (c * τ)) :=
            mul_le_mul hN_44 hZ50 (by positivity) (by positivity)
        _ = N ^ (51 * (c * τ)) := by
            rw [← Real.rpow_add hN_pos]
            congr 1
            ring
    exact hH'_doub.trans (mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg _))
  refine ⟨A', hA'A, hA'_card, fun ℓ' hℓ' ↦ ?_⟩
  have hnsmul := card_nsmul_le_of_singleton_add_subset_of_doubling hH'_ne hg₀_sub hdoub_N ℓ'
  have hH'_Nc : (#H' : ℝ) ≤ N ^ c := hH'Z.trans hZ_le
  have hN_bound : (#(ℓ' • A') : ℝ) ≤ N ^ (c * (1 + 51 * τ * (ℓ' : ℝ))) := by
    calc (#(ℓ' • A') : ℝ)
        ≤ (N ^ (51 * (c * τ))) ^ ℓ' * (#H' : ℝ) := hnsmul
      _ ≤ (N ^ (51 * (c * τ))) ^ ℓ' * N ^ c :=
          mul_le_mul_of_nonneg_left hH'_Nc (by positivity)
      _ = N ^ (c * (1 + 51 * τ * (ℓ' : ℝ))) := by
          rw [← Real.rpow_natCast _ ℓ', ← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos]
          congr 1
          ring
  have hexp_pos : 0 ≤ c * (1 + 51 * τ * (ℓ' : ℝ)) := by positivity
  have hexp_final : c * ((1 + 51 * τ * (ℓ' : ℝ)) / (1 - ε / 4)) ≤
      c * (1 + ε * (ℓ' : ℝ)) := by
    refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
    rw [div_le_iff₀ (by linarith : 0 < 1 - ε / 4)]
    have hℓ_one : (1 : ℝ) ≤ (ℓ' : ℝ) := Nat.one_le_cast.mpr hℓ'
    have hτ_le : τ ≤ ε / 400 := by
      dsimp [τ]
      exact div_le_div_of_nonneg_left hε₀.le (by norm_num) (by linarith)
    have h1 : 51 * τ * (ℓ' : ℝ) ≤ (51 / 400) * (ε * (ℓ' : ℝ)) := by nlinarith
    have h2 : ε / 4 ≤ (1 / 4) * (ε * (ℓ' : ℝ)) := by nlinarith
    have h3 : (ε / 4) * (ε * (ℓ' : ℝ)) ≤ (1 / 8) * (ε * (ℓ' : ℝ)) := by
      nlinarith [mul_nonneg hε₀.le (Nat.cast_nonneg ℓ')]
    linarith
  calc (#(ℓ' • A') : ℝ)
      ≤ N ^ (c * (1 + 51 * τ * (ℓ' : ℝ))) := hN_bound
    _ ≤ ((#A' : ℝ) ^ (1 / (1 - ε / 4))) ^ (c * (1 + 51 * τ * (ℓ' : ℝ))) :=
        Real.rpow_le_rpow hN_pos.le hN_le_A' hexp_pos
    _ = (#A' : ℝ) ^ (c * ((1 + 51 * τ * (ℓ' : ℝ)) / (1 - ε / 4))) := by
        rw [← Real.rpow_mul (by positivity)]
        congr 1
        ring
    _ ≤ (#A' : ℝ) ^ (c * (1 + ε * (ℓ' : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le hA'_one hexp_final

private lemma borenstein_croot_dyadic_induction {ε c δ₀ : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) (hc : 1 < c) (hδ₀ : 0 < δ₀) {T : ℕ}
    {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G} (hA₂ : 2 ≤ #A)
    (hN_four : 4 ≤ (#A : ℝ) ^ δ₀)
    (hN_log_base : 4 * (dyadicArity T : ℝ) / (δ₀ * Real.log 2) + 2 ≤ (#A : ℝ) ^ (δ₀ / 2))
    (hN_16 : 16 ≤ (#A : ℝ) ^ (ε / 16))
    (hN_44 : (2 : ℝ) ^ 44 ≤ (#A : ℝ) ^ (c * (ε / (400 * c)))) :
    ∀ (m : ℕ), m ≤ T →
      ∀ {δ_curr γ : ℝ}, δ₀ ≤ δ_curr →
        (6 : ℝ) ^ m * δ_curr ≤ min (1 / 4) (ε / 32) →
        0 ≤ γ → γ ≤ c →
        γ * (1 - ε / (400 * c)) ^ m ≤ 1 / 2 →
        ∀ (S : Finset (Fin (dyadicArity m) → G)),
          (∀ y ∈ S, ∀ i : Fin (dyadicArity m), y i ∈ A) →
          (#A : ℝ) ^ ((dyadicArity m : ℝ) - δ_curr) ≤ (#S : ℝ) →
          (#(tupleAddSumset S) : ℝ) ≤ (#A : ℝ) ^ γ →
          ∃ A' ⊆ A,
            (#A : ℝ) ^ (1 - ε) ≤ (#A' : ℝ) ∧
            ∀ ℓ' : ℕ, 1 ≤ ℓ' →
              (#(ℓ' • A') : ℝ) ≤ (#A' : ℝ) ^ (c * (1 + ε * (ℓ' : ℝ)))
  | 0, _, δ_curr, γ, _, hδ_high, _, _, hγ_term, S, hSA, hS_card, hsum => by
    exfalso
    let N : ℝ := (#A : ℝ)
    have hN_gt1 : (1 : ℝ) < N := by
      have hN₂ : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hA₂
      linarith
    have hδ_quarter : δ_curr ≤ 1 / 4 := by
      have h1 : δ_curr ≤ min (1 / 4) (ε / 32) := by simpa using hδ_high
      exact h1.trans (min_le_left _ _)
    have hγ_half : γ ≤ 1 / 2 := by simpa using hγ_term
    have hpig := card_le_card_pow_mul_card_tupleAddSumset (by decide : 1 ≤ dyadicArity 0) hSA
    have hS_le_sum : (#S : ℝ) ≤ (#(tupleAddSumset S) : ℝ) := by
      simpa [dyadicArity] using (Nat.cast_le.mpr hpig : (#S : ℝ) ≤ _)
    have hle : N ^ ((1 : ℝ) - δ_curr) ≤ N ^ γ := by
      have hcard' : N ^ ((1 : ℝ) - δ_curr) ≤ (#S : ℝ) := by
        simpa [dyadicArity] using hS_card
      exact (hcard'.trans hS_le_sum).trans hsum
    have hlt : N ^ γ < N ^ ((1 : ℝ) - δ_curr) :=
      Real.rpow_lt_rpow_of_exponent_lt hN_gt1 (by linarith)
    exact hlt.not_ge hle
  | m + 1, hmT, δ_curr, γ, hδ_low, hδ_high, hγ_nn, hγ_le, hγ_term, S, hSA, hS_card, hsum => by
    let N : ℝ := (#A : ℝ)
    let τ : ℝ := ε / (400 * c)
    let r : ℕ := dyadicArity m
    have hN₁ : (1 : ℝ) ≤ N := by
      have : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hA₂
      linarith
    have hN_pos : 0 < N := by linarith
    have hr_pos : 1 ≤ r := dyadicArity_pos m
    have hr_le_k₀ : r ≤ dyadicArity T := dyadicArity_mono (Nat.le_of_succ_le hmT)
    have hN_four_curr : 4 ≤ N ^ δ_curr :=
      hN_four.trans (Real.rpow_le_rpow_of_exponent_le hN₁ hδ_low)
    have hN_log_curr : 2 * ((Nat.log 2 (#A ^ r) + 1 : ℕ) : ℝ) ≤ N ^ δ_curr :=
      two_mul_log_pow_add_one_le_rpow hr_le_k₀ hA₂ hδ₀ hδ_low hN_log_base
    have hdich := exists_halving_drop_or_core hr_pos hA₂ S hSA (τ := τ) hS_card
      hN_four_curr hN_log_curr
    rcases hdich with ⟨S', hS'A, hS'card, hS'sum⟩ |
        ⟨A', H', g₀, hA'A, hH'_ne, hH'Z, hg₀_sub, hA'_low, hH'_doub⟩
    · have hτ_lt1 : τ < 1 := by
        have hc_pos : 0 < c := by linarith
        dsimp [τ]
        rw [div_lt_one (by positivity)]
        nlinarith
      have h1_sub_τ_nn : 0 ≤ 1 - τ := by linarith
      have hS'_sum_γ : (#(tupleAddSumset S') : ℝ) ≤ N ^ (γ * (1 - τ)) := by
        calc (#(tupleAddSumset S') : ℝ)
            ≤ (#(tupleAddSumset S) : ℝ) ^ (1 - τ) := hS'sum
          _ ≤ (N ^ γ) ^ (1 - τ) := Real.rpow_le_rpow (Nat.cast_nonneg _) hsum h1_sub_τ_nn
          _ = N ^ (γ * (1 - τ)) := (Real.rpow_mul hN_pos.le _ _).symm
      have hδ'_low : δ₀ ≤ 6 * δ_curr := by linarith
      have hδ'_high : (6 : ℝ) ^ m * (6 * δ_curr) ≤ min (1 / 4) (ε / 32) := by
        simpa [pow_succ, mul_assoc] using hδ_high
      have hγ'_nn : 0 ≤ γ * (1 - τ) := mul_nonneg hγ_nn h1_sub_τ_nn
      have hγ'_le : γ * (1 - τ) ≤ c := by
        have hτ_pos : 0 < τ := by
          have : 0 < c := by linarith
          dsimp [τ]; positivity
        nlinarith
      have hγ'_term : (γ * (1 - τ)) * (1 - τ) ^ m ≤ 1 / 2 := by
        simpa [pow_succ', ← mul_assoc, mul_right_comm] using hγ_term
      exact borenstein_croot_dyadic_induction hε₀ hε₁ hc hδ₀ hA₂ hN_four hN_log_base hN_16 hN_44
        m (Nat.le_of_succ_le hmT) hδ'_low hδ'_high hγ'_nn hγ'_le hγ'_term S' hS'A hS'card
        hS'_sum_γ
    · have h6m : (1 : ℝ) ≤ (6 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
      have hδ_pos : 0 < δ_curr := hδ₀.trans_le hδ_low
      have hδ_le_eps : δ_curr ≤ ε / 32 := by
        have h1 : δ_curr ≤ (6 : ℝ) ^ (m + 1) * δ_curr :=
          le_mul_of_one_le_left hδ_pos.le h6m
        exact (h1.trans hδ_high).trans (min_le_right _ _)
      have hZ_le_Nc : (#(tupleAddSumset S) : ℝ) ≤ N ^ c :=
        hsum.trans (Real.rpow_le_rpow_of_exponent_le hN₁ hγ_le)
      exact borenstein_croot_core_to_conclusion hε₀ hε₁ hc hδ_le_eps hA₂ hA'A hH'_ne hH'Z
        hZ_le_Nc hg₀_sub hA'_low hH'_doub hN_16 hN_44

/-- **Borenstein–Croot Higher-Uniformity Balog–Szemerédi–Gowers Theorem** (E. Borenstein and
E. Croot 2011, *On a certain generalization of the Balog–Szemerédi–Gowers theorem*, SIAM J.
Discrete Math. 25 (2011), 685–694): for every `0 < ε < 1 / 2` and `1 < c`, there exist `δ > 0`
and `k₀ ≥ 1` such that for every `k ≥ k₀`, there exists `N₀ ≥ 1` such that whenever `A` is a
finite subset of an abelian group `G` with `#A ≥ N₀` and `S ⊆ A^k` satisfies
`(#A) ^ (k - δ) ≤ #S` and `#(tupleAddSumset S) ≤ (#A) ^ c`, there exists `A' ⊆ A` with
`(#A) ^ (1 - ε) ≤ #A'` and `#(ℓ' • A') ≤ (#A') ^ (c * (1 + ε * ℓ'))` for every `ℓ' ≥ 1`. -/
theorem borenstein_croot_higher_bsg :
    ∀ {ε c : ℝ}, 0 < ε → ε < 1 / 2 → 1 < c →
      ∃ δ : ℝ, 0 < δ ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
        ∃ N₀ : ℕ, 1 ≤ N₀ ∧
          ∀ {G : Type*} [AddCommGroup G] [DecidableEq G]
            (A : Finset G) (S : Finset (Fin k → G)),
            N₀ ≤ #A →
            (∀ y ∈ S, ∀ i : Fin k, y i ∈ A) →
            (#A : ℝ) ^ ((k : ℝ) - δ) ≤ (#S : ℝ) →
            (#(tupleAddSumset S) : ℝ) ≤ (#A : ℝ) ^ c →
            ∃ A' ⊆ A,
              (#A : ℝ) ^ (1 - ε) ≤ (#A' : ℝ) ∧
              ∀ ℓ' : ℕ, 1 ≤ ℓ' →
                (#(ℓ' • A') : ℝ) ≤ (#A' : ℝ) ^ (c * (1 + ε * (ℓ' : ℝ))) := by
  intro ε c hε₀ hε₁ hc
  have hc_pos : 0 < c := by linarith
  let τ : ℝ := ε / (400 * c)
  have hτ_pos : 0 < τ := by dsimp [τ]; positivity
  have hτ_lt1 : τ < 1 := by
    dsimp [τ]
    rw [div_lt_one (by positivity)]
    nlinarith
  obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (2 * c))
    (by linarith : 1 - τ < 1)
  have hT_term : c * (1 - τ) ^ T ≤ 1 / 2 := by
    have hmul := mul_lt_mul_of_pos_left hT hc_pos
    have hsimp : c * (1 / (2 * c)) = 1 / 2 := by field_simp [hc_pos.ne']
    linarith
  let k₀ : ℕ := dyadicArity T
  have hk₀_pos : 1 ≤ k₀ := dyadicArity_pos T
  let δ : ℝ := min (1 / 4) (ε / 32) / (6 : ℝ) ^ T
  have hδ_pos : 0 < δ := div_pos (lt_min (by norm_num) (by positivity)) (by positivity)
  have hδ_cap : (6 : ℝ) ^ T * δ ≤ min (1 / 4) (ε / 32) := by
    dsimp [δ]
    rw [mul_div_cancel₀ _ (by positivity)]
  refine ⟨δ, hδ_pos, k₀, hk₀_pos, fun k hk ↦ ?_⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B_base : ℝ := max (4 * (k₀ : ℝ) / (δ * Real.log 2) + 2) ((2 : ℝ) ^ 44)
  let p_min : ℝ := min (δ / 2) (min (ε / 16) (c * τ))
  have hp_pos : 0 < p_min :=
    lt_min (half_pos hδ_pos) (lt_min (by positivity) (by positivity))
  have hB_pos : 0 < B_base := lt_max_of_lt_right (by positivity)
  obtain ⟨N₀, hN₀_gt⟩ := exists_nat_gt (max 2 (B_base ^ (1 / p_min)))
  have hN₀_two : 2 ≤ N₀ := by
    have h2 : (2 : ℝ) < (N₀ : ℝ) := (le_max_left 2 _).trans_lt hN₀_gt
    exact_mod_cast h2.le
  refine ⟨N₀, by omega, fun {G} _ _ A S hAN₀ hSA hS_card hS_sum ↦ ?_⟩
  have hA₂ : 2 ≤ #A := hN₀_two.trans hAN₀
  have hA_ne : A.Nonempty := card_pos.mp (by omega)
  let N : ℝ := (#A : ℝ)
  have hN₁ : (1 : ℝ) ≤ N := by
    have : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hA₂
    linarith
  have hN_pos : 0 < N := by linarith
  have hB_le_Np : B_base ≤ N ^ p_min := by
    have hlt : B_base ^ (1 / p_min) ≤ N :=
      ((le_max_right 2 _).trans_lt hN₀_gt).le.trans (Nat.cast_le.mpr hAN₀)
    have hpow := Real.rpow_le_rpow (by positivity) hlt hp_pos.le
    rwa [← Real.rpow_mul hB_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hpow
  have hp_le_δ2 : p_min ≤ δ / 2 := min_le_left _ _
  have hp_le_δ : p_min ≤ δ := hp_le_δ2.trans (by linarith)
  have hp_le_ε16 : p_min ≤ ε / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hp_le_cτ : p_min ≤ c * τ := (min_le_right _ _).trans (min_le_right _ _)
  have hB_44 : (2 : ℝ) ^ 44 ≤ B_base := le_max_right _ _
  have hN_four : 4 ≤ N ^ δ :=
    ((by norm_num : (4 : ℝ) ≤ (2 : ℝ) ^ 44).trans hB_44).trans
      (hB_le_Np.trans (Real.rpow_le_rpow_of_exponent_le hN₁ hp_le_δ))
  have hN_log_base : 4 * (k₀ : ℝ) / (δ * Real.log 2) + 2 ≤ N ^ (δ / 2) :=
    (le_max_left _ _).trans (hB_le_Np.trans (Real.rpow_le_rpow_of_exponent_le hN₁ hp_le_δ2))
  have hN_16 : 16 ≤ N ^ (ε / 16) :=
    ((by norm_num : (16 : ℝ) ≤ (2 : ℝ) ^ 44).trans hB_44).trans
      (hB_le_Np.trans (Real.rpow_le_rpow_of_exponent_le hN₁ hp_le_ε16))
  have hN_44 : (2 : ℝ) ^ 44 ≤ N ^ (c * τ) :=
    hB_44.trans (hB_le_Np.trans (Real.rpow_le_rpow_of_exponent_le hN₁ hp_le_cτ))
  obtain ⟨S₀, hS₀A, hS₀_card, hS₀_sum⟩ := exists_prefix_fiber_of_le hk hA_ne S hSA
  have hS₀_dense : N ^ ((k₀ : ℝ) - δ) ≤ (#S₀ : ℝ) := by
    have hpow_pos : 0 < N ^ (k - k₀) := pow_pos hN_pos (k - k₀)
    have hsplit : N ^ ((k : ℝ) - δ) = N ^ (k - k₀) * N ^ ((k₀ : ℝ) - δ) := by
      rw [← Real.rpow_natCast N (k - k₀), ← Real.rpow_add hN_pos]
      congr 1
      rw [Nat.cast_sub hk]
      ring
    have hmul : N ^ (k - k₀) * N ^ ((k₀ : ℝ) - δ) ≤ N ^ (k - k₀) * (#S₀ : ℝ) :=
      (hsplit ▸ hS_card).trans hS₀_card
    exact le_of_mul_le_mul_left hmul hpow_pos
  have hS₀_sum_c : (#(tupleAddSumset S₀) : ℝ) ≤ N ^ c :=
    (Nat.cast_le.mpr hS₀_sum).trans hS_sum
  exact borenstein_croot_dyadic_induction hε₀ hε₁ hc hδ_pos hA₂ hN_four hN_log_base hN_16 hN_44
    T le_rfl le_rfl hδ_cap hc_pos.le le_rfl hT_term S₀ hS₀A hS₀_dense hS₀_sum_c

/-- Quantitative strengthening of `Finset.borenstein_croot_higher_bsg` normalizing the density
saving `δ` into the interval `0 < δ < 1 / 4`. -/
theorem borenstein_croot_higher_bsg_lt_quarter {ε c : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) (hc : 1 < c) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧
        ∀ {G : Type*} [AddCommGroup G] [DecidableEq G]
          (A : Finset G) (S : Finset (Fin k → G)),
          N₀ ≤ #A →
          (∀ y ∈ S, ∀ i : Fin k, y i ∈ A) →
          (#A : ℝ) ^ ((k : ℝ) - δ) ≤ (#S : ℝ) →
          (#(tupleAddSumset S) : ℝ) ≤ (#A : ℝ) ^ c →
          ∃ A' ⊆ A,
            (#A : ℝ) ^ (1 - ε) ≤ (#A' : ℝ) ∧
            ∀ ℓ' : ℕ, 1 ≤ ℓ' →
              (#(ℓ' • A') : ℝ) ≤ (#A' : ℝ) ^ (c * (1 + ε * (ℓ' : ℝ))) := by
  obtain ⟨δ, hδ, k₀, hk₀, hBC⟩ := borenstein_croot_higher_bsg hε₀ hε₁ hc
  let δ' : ℝ := min δ (1 / 8)
  refine ⟨δ', lt_min hδ (by norm_num), (min_le_right δ (1 / 8)).trans_lt (by norm_num),
    k₀, hk₀, fun k hk ↦ ?_⟩
  obtain ⟨N₀, hN₀, hN⟩ := hBC k hk
  refine ⟨N₀, hN₀, fun {G} _ _ A S hA hSA hS hsum ↦ ?_⟩
  have hA1 : (1 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hN₀.trans hA
  have hδ'_le : δ' ≤ δ := min_le_left δ (1 / 8)
  have hS' : (#A : ℝ) ^ ((k : ℝ) - δ) ≤ (#S : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hA1 (by linarith)).trans hS
  exact hN A S hA hSA hS' hsum

/-- Single-arity form of `Finset.borenstein_croot_higher_bsg` returning `0 < δ < 1 / 4`, a single
arity `k ≥ 1`, and a single cardinality threshold `N₀ ≥ 1`. -/
theorem borenstein_croot_higher_bsg_single_k {ε c : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) (hc : 1 < c) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ ∃ k : ℕ, 1 ≤ k ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ {G : Type*} [AddCommGroup G] [DecidableEq G]
        (A : Finset G) (S : Finset (Fin k → G)),
        N₀ ≤ #A →
        (∀ y ∈ S, ∀ i : Fin k, y i ∈ A) →
        (#A : ℝ) ^ ((k : ℝ) - δ) ≤ (#S : ℝ) →
        (#(tupleAddSumset S) : ℝ) ≤ (#A : ℝ) ^ c →
        ∃ A' ⊆ A,
          (#A : ℝ) ^ (1 - ε) ≤ (#A' : ℝ) ∧
          ∀ ℓ' : ℕ, 1 ≤ ℓ' →
            (#(ℓ' • A') : ℝ) ≤ (#A' : ℝ) ^ (c * (1 + ε * (ℓ' : ℝ))) := by
  obtain ⟨δ, hδ₀, hδ₁, k₀, hk₀, hBC⟩ := borenstein_croot_higher_bsg_lt_quarter hε₀ hε₁ hc
  exact ⟨δ, hδ₀, hδ₁, k₀, hk₀, hBC k₀ le_rfl⟩

/-- Single-arity form of `Finset.borenstein_croot_higher_bsg` returning `0 < δ < 1 / 4`, an arity
`k ≥ max 1 k₁` above any prescribed threshold `k₁ : ℕ`, and `N₀ ≥ 1`. -/
theorem borenstein_croot_higher_bsg_exists_k_ge {ε c : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) (hc : 1 < c) (k₁ : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ ∃ k : ℕ, max 1 k₁ ≤ k ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ {G : Type*} [AddCommGroup G] [DecidableEq G]
        (A : Finset G) (S : Finset (Fin k → G)),
        N₀ ≤ #A →
        (∀ y ∈ S, ∀ i : Fin k, y i ∈ A) →
        (#A : ℝ) ^ ((k : ℝ) - δ) ≤ (#S : ℝ) →
        (#(tupleAddSumset S) : ℝ) ≤ (#A : ℝ) ^ c →
        ∃ A' ⊆ A,
          (#A : ℝ) ^ (1 - ε) ≤ (#A' : ℝ) ∧
          ∀ ℓ' : ℕ, 1 ≤ ℓ' →
            (#(ℓ' • A') : ℝ) ≤ (#A' : ℝ) ^ (c * (1 + ε * (ℓ' : ℝ))) := by
  obtain ⟨δ, hδ₀, hδ₁, k₀, hk₀, hBC⟩ := borenstein_croot_higher_bsg_lt_quarter hε₀ hε₁ hc
  refine ⟨δ, hδ₀, hδ₁, max k₀ k₁, max_le_max hk₀ le_rfl, hBC (max k₀ k₁) (le_max_left k₀ k₁)⟩

/-- Cartesian-power inclusion formulation of `Finset.borenstein_croot_higher_bsg_lt_quarter`,
expressing the tuple-support hypothesis directly as `S ⊆ Fintype.piFinset (fun _ : Fin k ↦ A)`. -/
theorem borenstein_croot_higher_bsg_piFinset {ε c : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) (hc : 1 < c) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧
        ∀ {G : Type*} [AddCommGroup G] [DecidableEq G]
          (A : Finset G) (S : Finset (Fin k → G)),
          N₀ ≤ #A →
          S ⊆ (Fintype.piFinset fun _ : Fin k ↦ A) →
          (#A : ℝ) ^ ((k : ℝ) - δ) ≤ (#S : ℝ) →
          (#(tupleAddSumset S) : ℝ) ≤ (#A : ℝ) ^ c →
          ∃ A' ⊆ A,
            (#A : ℝ) ^ (1 - ε) ≤ (#A' : ℝ) ∧
            ∀ ℓ' : ℕ, 1 ≤ ℓ' →
              (#(ℓ' • A') : ℝ) ≤ (#A' : ℝ) ^ (c * (1 + ε * (ℓ' : ℝ))) := by
  obtain ⟨δ, hδ₀, hδ₁, k₀, hk₀, hBC⟩ := borenstein_croot_higher_bsg_lt_quarter hε₀ hε₁ hc
  refine ⟨δ, hδ₀, hδ₁, k₀, hk₀, fun k hk ↦ ?_⟩
  obtain ⟨N₀, hN₀, hN⟩ := hBC k hk
  refine ⟨N₀, hN₀, fun {G} _ _ A S hA hSA hS hsum ↦
    hN A S hA (fun y hy i ↦ Fintype.mem_piFinset.mp (hSA hy) i) hS hsum⟩

end BorensteinCrootPillar

end Finset
