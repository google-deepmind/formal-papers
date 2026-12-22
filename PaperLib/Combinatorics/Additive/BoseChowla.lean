/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
public import PaperLib.Combinatorics.Additive.HigherSidon

import Mathlib.FieldTheory.Finite.Extension
import Mathlib.NumberTheory.Bertrand

/-!
# The Bose–Chowla Theorem and Higher-Order Sidon Constructions

This module formalizes the Bose–Chowla finite-field construction of dense additive $B_k[1]$ sets
(`Set.IsAddSidonOfOrder S k 1`) in `Finset.Icc 1 (p ^ k - 1)`, the modular Bose–Chowla theorem for
arbitrary finite fields and prime powers in `ZMod (q ^ k - 1)`, Bertrand's-postulate existence of
$n$-element $B_k[1]$ sets inside `Finset.Icc 1 ((2 * n) ^ k)` for all `n, k : ℕ` with `1 ≤ k`,
general $B_h[g]$-set bridges (subset-sum injectivity, polynomial power coefficient bounds, affine
invariance in `ℕ`, zero-padding disjointness, and signed-sum avoidance), signed-difference and
modular difference-fiber characterizations of Sidon sets, and concrete separation and computation
witnesses. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `GaloisField.primitiveGenerator`: canonical cyclic generator of `(GaloisField p k)ˣ`.
* `GaloisField.boseChowlaLog`: discrete logarithm of
  `algebraMap (ZMod p) (GaloisField p k) c + θ` base `θ`.
* `GaloisField.boseChowlaSetOf`: arbitrary-generator Bose–Chowla $B_k[1]$ subset of
  `Finset.Icc 1 (p ^ k - 1)`.
* `GaloisField.boseChowlaSet`: canonical Bose–Chowla set in `Finset.Icc 1 (p ^ k - 1)`.

## Main results

* `GaloisField.algebra_adjoin_of_zpowers_eq_top`,
  `GaloisField.natDegree_minpoly_of_zpowers_eq_top`,
  `GaloisField.notMem_range_algebraMap_of_zpowers_eq_top`,
  `GaloisField.add_ne_zero_of_zpowers_eq_top`: algebra generation, minimal polynomial degree, and
  non-vanishing of `c + θ` for cyclic unit-group generators `θ : (GaloisField p k)ˣ`.
* `GaloisField.zpowers_primitiveGenerator`, `GaloisField.existsUnique_boseChowlaLog`,
  `GaloisField.boseChowlaLog_lt`, `GaloisField.units_pow_boseChowlaLog`,
  `GaloisField.pow_boseChowlaLog`, `GaloisField.boseChowlaLog_eq_iff`,
  `GaloisField.boseChowlaLog_inj`: specification and injectivity of the Bose–Chowla discrete
  logarithm.
* `GaloisField.mem_boseChowlaSetOf_iff`, `GaloisField.card_boseChowlaSetOf`,
  `GaloisField.boseChowlaSetOf_subset_Icc`, `GaloisField.isAddSidonOfOrder_boseChowlaSetOf`:
  cardinality, interval inclusion, and the Bose–Chowla $B_k[1]$ theorem for
  `GaloisField.boseChowlaSetOf`.
* `GaloisField.boseChowlaSet_of_lt_two`, `GaloisField.boseChowlaSet_of_two_le`,
  `GaloisField.mem_boseChowlaSet_iff`, `GaloisField.card_boseChowlaSet`,
  `GaloisField.boseChowlaSet_subset_Icc`, `GaloisField.isAddSidonOfOrder_boseChowlaSet`:
  API and the Bose–Chowla $B_k[1]$ theorem for `GaloisField.boseChowlaSet`.
* `FiniteField.exists_boseChowla_finset`, `ZMod.exists_boseChowla_finset_of_isPrimePow`,
  `ZMod.exists_boseChowla_finset_two_pow`, `ZMod.isAddSidon_of_boseChowla`: modular Bose–Chowla
  existence of `(q + 1)`-element $B_{k-1}[1]$ sets in `ZMod (q ^ k - 1)` containing `0` and `1`.
* `Finset.exists_finset_isAddSidonOfOrder_Icc`: Bertrand-postulate existence of $n$-element
  $B_k[1]$ subsets of `Finset.Icc 1 ((2 * n) ^ k)` for every `n` and `1 ≤ k`.
* `Set.IsMulSidonOfOrder.injOn_powersetCard_prod`,
  `Set.IsAddSidonOfOrder.injOn_powersetCard_sum`,
  `Finset.coeff_sum_X_pow_pow_eq_addRepCount`, `Finset.coeff_sum_X_pow_pow_le_factorial`,
  `Set.isAddSidonOfOrder_image_mul_add_iff`, `Set.IsAddSidonOfOrder.image_mul_add`,
  `Set.IsAddSidonOfOrder.sum_ne_sum_of_disjoint_of_card_le`,
  `Set.IsAddSidonOfOrder.sum_ne_sum_of_disjoint`, `Set.IsAddSidonOfOrder.sum_signed_ne_zero`:
  subset-product/sum injectivity, polynomial coefficient upper bound, affine invariance, and
  zero-padding signed-sum avoidance.
* `Set.isAddSidon_iff_sub_inj_on_ne`, `Set.isAddSidon_nat_iff_int_sub`,
  `Set.isAddSidon_nat_iff_strict_sub`, `Finset.card_filter_int_sub_le_one_of_isAddSidon`,
  `Finset.card_filter_zmod_sub_le_two_of_isAddSidon_Icc`: signed-difference and modular
  difference-fiber characterizations of additive Sidon sets.
* `Finset.exists_finset_isAddSidonOfOrder_nat_three`,
  `Finset.exists_finset_not_isAddSidonOfOrder_nat_three`,
  `Finset.exists_isAddSidon_not_isAddSidonOfOrder_nat_three`,
  `GaloisField.boseChowlaSet_two_one`, `GaloisField.boseChowlaSet_two_two`,
  `GaloisField.isAddSidonOfOrder_boseChowlaSet_three_three`: non-vacuity, separation, and
  concrete Bose–Chowla evaluations.

## References

* R. C. Bose and S. Chowla, *Theorems in the additive theory of numbers*, Comment. Math. Helv.
  **37** (1962/63), 141–147.
* J. Cilleruelo, *Combinatorial problems in finite fields and Sidon sets*, Combinatorica **32**
  (2012), no. 5, 497–511, `doi:10.1007/s00493-012-2819-4`.
* P. Erdős and P. Turán, *On a problem of Sidon in additive number theory, and on some related
  problems*, J. London Math. Soc. **s1-16** (1941), no. 4, 212–215,
  `doi:10.1112/jlms/s1-16.4.212`.
* Y. Kohayakawa, S. J. Lee, V. Rödl, and W. Samotij, *The number of Sidon sets and the maximum
  size of Sidon sets contained in a sparse random set of integers*, Random Structures &
  Algorithms **46** (2013), no. 1, 1–25, `doi:10.1002/rsa.20496`.
* R. Lidl and H. Niederreiter, *Introduction to Finite Fields and their Applications*,
  Cambridge University Press, 1994, `doi:10.1017/cbo9781139172769`.
* W. M. Schmidt, *Equations over Finite Fields: An Elementary Approach*, Lecture Notes in
  Mathematics **536**, Springer, 1976, `doi:10.1007/bfb0080437`.
* Rupert Li, *The Spum and Sum-diameter of Graphs: Labelings of Sum Graphs*, arXiv:2107.09025
  (2021) (source licensed under CC BY 4.0).
## Tags

additive combinatorics, bose-chowla theorem, higher-order sidon sets, galois fields
-/

public section

open Finset

section FiniteFieldGenerator

private lemma algebra_adjoin_eq_top_of_zpowers_eq_top {K L : Type*} [Field K] [Field L]
    [Finite L] [Algebra K L] {θ : Lˣ} (hθ : Subgroup.zpowers θ = ⊤) :
    Algebra.adjoin K {(θ : L)} = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rcases eq_or_ne x 0 with rfl | hx
  · exact zero_mem _
  · have hu : Units.mk0 x hx ∈ Subgroup.zpowers θ := hθ ▸ Subgroup.mem_top _
    obtain ⟨n, hn⟩ := mem_powers_iff_mem_zpowers.mpr hu
    have hxn : (θ : L) ^ n = x :=
      (Units.val_pow_eq_pow_val θ n).symm.trans (congrArg Units.val hn)
    rw [← hxn]
    exact pow_mem (Algebra.subset_adjoin rfl) n

private lemma intermediateField_adjoin_eq_top_of_zpowers_eq_top {K L : Type*} [Field K] [Field L]
    [Finite L] [Algebra K L] {θ : Lˣ} (hθ : Subgroup.zpowers θ = ⊤) :
    IntermediateField.adjoin K {(θ : L)} = ⊤ :=
  IntermediateField.adjoin_eq_top_of_algebra _ _ (algebra_adjoin_eq_top_of_zpowers_eq_top hθ)

private lemma natDegree_minpoly_eq_finrank_of_zpowers_eq_top {K L : Type*} [Field K] [Field L]
    [Finite L] [Algebra K L] {θ : Lˣ} (hθ : Subgroup.zpowers θ = ⊤) :
    (minpoly K (θ : L)).natDegree = Module.finrank K L := by
  have hint : IsIntegral K (θ : L) := IsIntegral.of_finite _ _
  calc
    (minpoly K (θ : L)).natDegree
      = Module.finrank K (IntermediateField.adjoin K {(θ : L)}) :=
        (IntermediateField.adjoin.finrank hint).symm
    _ = Module.finrank K (⊤ : IntermediateField K L) := by
        rw [intermediateField_adjoin_eq_top_of_zpowers_eq_top hθ]
    _ = Module.finrank K L := IntermediateField.topEquiv.toLinearEquiv.finrank_eq

private lemma notMem_range_algebraMap_of_zpowers_eq_top_aux {K L : Type*} [Field K] [Field L]
    [Finite L] [Algebra K L] (hk : 2 ≤ Module.finrank K L) {θ : Lˣ}
    (hθ : Subgroup.zpowers θ = ⊤) :
    (θ : L) ∉ Set.range (algebraMap K L) := by
  have hdeg : 2 ≤ (minpoly K (θ : L)).natDegree := by
    rw [natDegree_minpoly_eq_finrank_of_zpowers_eq_top hθ]
    exact hk
  exact (minpoly.two_le_natDegree_iff (IsIntegral.of_finite K (θ : L))).mp hdeg

private lemma add_ne_zero_of_zpowers_eq_top_aux {K L : Type*} [Field K] [Field L]
    [Finite L] [Algebra K L] (hk : 2 ≤ Module.finrank K L) {θ : Lˣ}
    (hθ : Subgroup.zpowers θ = ⊤) (c : K) :
    algebraMap K L c + (θ : L) ≠ 0 := by
  intro h0
  apply notMem_range_algebraMap_of_zpowers_eq_top_aux hk hθ
  refine ⟨-c, ?_⟩
  rw [map_neg]
  exact (eq_neg_of_add_eq_zero_right h0).symm

private lemma eq_of_aeval_sub_eq_zero_of_natDegree_lt {K L : Type*} [Field K] [Field L]
    [Algebra K L] {θ : L} {k : ℕ} (hmin : (minpoly K θ).natDegree = k)
    {P₁ P₂ : Polynomial K} (haev : Polynomial.aeval θ (P₁ - P₂) = 0)
    (hdeg : P₁ - P₂ ≠ 0 → (P₁ - P₂).natDegree < k) :
    P₁ = P₂ := by
  by_contra hne
  have hsub : P₁ - P₂ ≠ 0 := sub_ne_zero.mpr hne
  have hlt : (P₁ - P₂).natDegree < k := hdeg hsub
  have hle : k ≤ (P₁ - P₂).natDegree := by
    rw [← hmin]
    exact Polynomial.natDegree_le_of_dvd (minpoly.dvd K θ haev) hsub
  omega

end FiniteFieldGenerator

namespace GaloisField

/-! ### Cyclic Generators and Minimal Polynomials of `GaloisField p k` -/

section Generator

/-- Any cyclic generator `θ` of `(GaloisField p k)ˣ` generates `GaloisField p k` as a
`(ZMod p)`-algebra. -/
theorem algebra_adjoin_of_zpowers_eq_top {p k : ℕ} [Fact p.Prime] {θ : (GaloisField p k)ˣ}
    (hθ : Subgroup.zpowers θ = ⊤) :
    Algebra.adjoin (ZMod p) {(θ : GaloisField p k)} = ⊤ :=
  algebra_adjoin_eq_top_of_zpowers_eq_top hθ

/-- For `1 ≤ k`, the minimal polynomial over `ZMod p` of any cyclic generator `θ` of
`(GaloisField p k)ˣ` has degree `k`. -/
theorem natDegree_minpoly_of_zpowers_eq_top {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {θ : (GaloisField p k)ˣ} (hθ : Subgroup.zpowers θ = ⊤) :
    (minpoly (ZMod p) (θ : GaloisField p k)).natDegree = k :=
  (natDegree_minpoly_eq_finrank_of_zpowers_eq_top hθ).trans
    (GaloisField.finrank p (Nat.pos_iff_ne_zero.mp hk))

/-- For `2 ≤ k`, no cyclic generator `θ` of `(GaloisField p k)ˣ` lies in the prime subfield
`Set.range (algebraMap (ZMod p) (GaloisField p k))`. -/
theorem notMem_range_algebraMap_of_zpowers_eq_top {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k)
    {θ : (GaloisField p k)ˣ} (hθ : Subgroup.zpowers θ = ⊤) :
    (θ : GaloisField p k) ∉ Set.range (algebraMap (ZMod p) (GaloisField p k)) :=
  notMem_range_algebraMap_of_zpowers_eq_top_aux
    (by rw [GaloisField.finrank p (Nat.pos_iff_ne_zero.mp (by omega))]; exact hk) hθ

/-- For `2 ≤ k`, any cyclic generator `θ` of `(GaloisField p k)ˣ`, and any `c : ZMod p`, the
sum `algebraMap (ZMod p) (GaloisField p k) c + θ` is nonzero. -/
theorem add_ne_zero_of_zpowers_eq_top {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k)
    {θ : (GaloisField p k)ˣ} (hθ : Subgroup.zpowers θ = ⊤) (c : ZMod p) :
    algebraMap (ZMod p) (GaloisField p k) c + (θ : GaloisField p k) ≠ 0 :=
  add_ne_zero_of_zpowers_eq_top_aux
    (by rw [GaloisField.finrank p (Nat.pos_iff_ne_zero.mp (by omega))]; exact hk) hθ c

/-- A canonical cyclic generator of `(GaloisField p k)ˣ`. -/
@[expose] noncomputable def primitiveGenerator (p k : ℕ) [Fact p.Prime] : (GaloisField p k)ˣ :=
  Classical.choose (IsCyclic.exists_generator (α := (GaloisField p k)ˣ))

/-- Definitional equality unfolding `GaloisField.primitiveGenerator`. -/
theorem primitiveGenerator_def (p k : ℕ) [Fact p.Prime] :
    primitiveGenerator p k =
      Classical.choose (IsCyclic.exists_generator (α := (GaloisField p k)ˣ)) :=
  rfl

/-- The canonical generator `GaloisField.primitiveGenerator p k` generates `(GaloisField p k)ˣ`. -/
@[simp]
theorem zpowers_primitiveGenerator (p k : ℕ) [Fact p.Prime] :
    Subgroup.zpowers (primitiveGenerator p k) = ⊤ := by
  ext x
  exact iff_of_true
    (Classical.choose_spec (IsCyclic.exists_generator (α := (GaloisField p k)ˣ)) x) trivial

end Generator

/-! ### Discrete Logarithms and the Bose–Chowla Set -/

section BoseChowlaConstruction

private lemma orderOf_generator {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {θ : (GaloisField p k)ˣ} (hθ : Subgroup.zpowers θ = ⊤) :
    orderOf θ = p ^ k - 1 := by
  rw [orderOf_eq_card_of_zpowers_eq_top hθ, Nat.card_units,
    GaloisField.card p k (Nat.pos_iff_ne_zero.mp hk)]

/-- For `2 ≤ k` and a cyclic generator `θ` of `(GaloisField p k)ˣ`, there is a unique
`n < p ^ k - 1` such that `θ ^ n = Units.mk0 (algebraMap (ZMod p) (GaloisField p k) c + θ) _`. -/
theorem existsUnique_boseChowlaLog {p k : ℕ} [Fact p.Prime]
    {θ : (GaloisField p k)ˣ} (hθ : Subgroup.zpowers θ = ⊤) (hk : 2 ≤ k) (c : ZMod p) :
    ∃! n : ℕ, n < p ^ k - 1 ∧
      θ ^ n = Units.mk0 (algebraMap (ZMod p) (GaloisField p k) c + θ)
        (add_ne_zero_of_zpowers_eq_top hk hθ c) := by
  have hord : orderOf θ = p ^ k - 1 := orderOf_generator (by omega) hθ
  have hord_pos : 0 < p ^ k - 1 := by
    have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
    have h4 : 4 ≤ p ^ k := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ p ^ 2 := Nat.pow_le_pow_left hp 2
        _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  let u : (GaloisField p k)ˣ :=
    Units.mk0 (algebraMap (ZMod p) (GaloisField p k) c + θ)
      (add_ne_zero_of_zpowers_eq_top hk hθ c)
  have hu : u ∈ Subgroup.zpowers θ := hθ ▸ Subgroup.mem_top u
  obtain ⟨m, (hm : θ ^ m = u)⟩ := mem_powers_iff_mem_zpowers.mpr hu
  refine ⟨m % (p ^ k - 1), ⟨Nat.mod_lt m hord_pos, ?_⟩, fun n ⟨hn_lt, hn_eq⟩ ↦ ?_⟩
  · rw [← hord, pow_mod_orderOf, hm]
  · refine pow_injOn_Iio_orderOf (x := θ) ?_ ?_ ?_
    · simpa [hord] using hn_lt
    · simpa [hord] using Nat.mod_lt m hord_pos
    · dsimp only
      rw [hn_eq, ← hord, pow_mod_orderOf, hm]

/-- The Bose–Chowla discrete logarithm of `algebraMap (ZMod p) (GaloisField p k) c + θ` base `θ`:
the unique `n < p ^ k - 1` such that `θ ^ n = Units.mk0 (algebraMap _ _ c + θ) _`. -/
@[expose] noncomputable def boseChowlaLog {p k : ℕ} [Fact p.Prime]
    (θ : (GaloisField p k)ˣ) (hθ : Subgroup.zpowers θ = ⊤) (hk : 2 ≤ k)
    (c : ZMod p) : ℕ :=
  Classical.choose (existsUnique_boseChowlaLog hθ hk c).exists

/-- Definitional equality unfolding `GaloisField.boseChowlaLog`. -/
theorem boseChowlaLog_def {p k : ℕ} [Fact p.Prime]
    (θ : (GaloisField p k)ˣ) (hθ : Subgroup.zpowers θ = ⊤) (hk : 2 ≤ k)
    (c : ZMod p) :
    boseChowlaLog θ hθ hk c =
      Classical.choose (existsUnique_boseChowlaLog hθ hk c).exists :=
  rfl

/-- `GaloisField.boseChowlaLog θ hθ hk c` is strictly less than `p ^ k - 1`. -/
theorem boseChowlaLog_lt {p k : ℕ} [Fact p.Prime]
    {θ : (GaloisField p k)ˣ} (hθ : Subgroup.zpowers θ = ⊤) (hk : 2 ≤ k) (c : ZMod p) :
    boseChowlaLog θ hθ hk c < p ^ k - 1 :=
  (Classical.choose_spec (existsUnique_boseChowlaLog hθ hk c).exists).1

/-- Unit-group power specification for `GaloisField.boseChowlaLog`. -/
theorem units_pow_boseChowlaLog {p k : ℕ} [Fact p.Prime]
    {θ : (GaloisField p k)ˣ} (hθ : Subgroup.zpowers θ = ⊤) (hk : 2 ≤ k) (c : ZMod p) :
    θ ^ boseChowlaLog θ hθ hk c =
      Units.mk0 (algebraMap (ZMod p) (GaloisField p k) c + θ)
        (add_ne_zero_of_zpowers_eq_top hk hθ c) :=
  (Classical.choose_spec (existsUnique_boseChowlaLog hθ hk c).exists).2

/-- Field-element power identity for `GaloisField.boseChowlaLog`. -/
@[simp]
theorem pow_boseChowlaLog {p k : ℕ} [Fact p.Prime]
    {θ : (GaloisField p k)ˣ} (hθ : Subgroup.zpowers θ = ⊤) (hk : 2 ≤ k) (c : ZMod p) :
    (θ : GaloisField p k) ^ boseChowlaLog θ hθ hk c =
      algebraMap (ZMod p) (GaloisField p k) c + θ := by
  have hu := congrArg Units.val (units_pow_boseChowlaLog hθ hk c)
  simpa using hu

/-- Uniqueness characterization of `GaloisField.boseChowlaLog` on `[0, p ^ k - 1)`. -/
theorem boseChowlaLog_eq_iff {p k : ℕ} [Fact p.Prime]
    {θ : (GaloisField p k)ˣ} (hθ : Subgroup.zpowers θ = ⊤) (hk : 2 ≤ k) (c : ZMod p)
    {n : ℕ} (hn : n < p ^ k - 1) :
    boseChowlaLog θ hθ hk c = n ↔
      (θ : GaloisField p k) ^ n = algebraMap (ZMod p) (GaloisField p k) c + θ := by
  refine ⟨fun h ↦ by rw [← h, pow_boseChowlaLog], fun h ↦ ?_⟩
  have hunit : θ ^ n =
      Units.mk0 (algebraMap (ZMod p) (GaloisField p k) c + θ)
        (add_ne_zero_of_zpowers_eq_top hk hθ c) := by
    ext
    simpa using h
  exact (existsUnique_boseChowlaLog hθ hk c).unique
    ⟨boseChowlaLog_lt hθ hk c, units_pow_boseChowlaLog hθ hk c⟩ ⟨hn, hunit⟩

/-- Injectivity of `GaloisField.boseChowlaLog θ hθ hk` on `ZMod p`. -/
theorem boseChowlaLog_inj {p k : ℕ} [Fact p.Prime]
    {θ : (GaloisField p k)ˣ} (hθ : Subgroup.zpowers θ = ⊤) (hk : 2 ≤ k) :
    Function.Injective (boseChowlaLog θ hθ hk) := by
  intro c₁ c₂ heq
  have h1 : (θ : GaloisField p k) ^ boseChowlaLog θ hθ hk c₁ =
      (θ : GaloisField p k) ^ boseChowlaLog θ hθ hk c₂ := congrArg _ heq
  rw [pow_boseChowlaLog, pow_boseChowlaLog] at h1
  exact (algebraMap (ZMod p) (GaloisField p k)).injective (add_right_cancel h1)

/-- The shifted Bose–Chowla set `{boseChowlaLog θ c + 1 | c : ZMod p} ⊆ Finset.Icc 1 (p ^ k - 1)`
associated to a given cyclic generator `θ` of `(GaloisField p k)ˣ`. -/
@[expose] noncomputable def boseChowlaSetOf {p k : ℕ} [Fact p.Prime]
    (θ : (GaloisField p k)ˣ) (hθ : Subgroup.zpowers θ = ⊤) (hk : 2 ≤ k) : Finset ℕ :=
  Finset.univ.image fun c : ZMod p ↦ boseChowlaLog θ hθ hk c + 1

/-- Definitional equality unfolding `GaloisField.boseChowlaSetOf`. -/
theorem boseChowlaSetOf_def {p k : ℕ} [Fact p.Prime]
    (θ : (GaloisField p k)ˣ) (hθ : Subgroup.zpowers θ = ⊤) (hk : 2 ≤ k) :
    boseChowlaSetOf θ hθ hk = Finset.univ.image fun c : ZMod p ↦ boseChowlaLog θ hθ hk c + 1 :=
  rfl

/-- Membership characterization for `GaloisField.boseChowlaSetOf`. -/
@[simp]
theorem mem_boseChowlaSetOf_iff {p k : ℕ} [Fact p.Prime]
    (θ : (GaloisField p k)ˣ) (hθ : Subgroup.zpowers θ = ⊤) (hk : 2 ≤ k) (a : ℕ) :
    a ∈ boseChowlaSetOf θ hθ hk ↔ ∃ c : ZMod p, boseChowlaLog θ hθ hk c + 1 = a := by
  simp [boseChowlaSetOf_def]

/-- Cardinality of `GaloisField.boseChowlaSetOf θ hθ hk` equals `p`. -/
@[simp]
theorem card_boseChowlaSetOf {p k : ℕ} [Fact p.Prime]
    (θ : (GaloisField p k)ˣ) (hθ : Subgroup.zpowers θ = ⊤) (hk : 2 ≤ k) :
    #(boseChowlaSetOf θ hθ hk) = p := by
  rw [boseChowlaSetOf_def, Finset.card_image_of_injective _ (fun c₁ c₂ h ↦
    boseChowlaLog_inj hθ hk (Nat.succ.inj h)), Finset.card_univ, ZMod.card]

/-- `GaloisField.boseChowlaSetOf θ hθ hk` is contained in `Finset.Icc 1 (p ^ k - 1)`. -/
theorem boseChowlaSetOf_subset_Icc {p k : ℕ} [Fact p.Prime]
    (θ : (GaloisField p k)ˣ) (hθ : Subgroup.zpowers θ = ⊤) (hk : 2 ≤ k) :
    boseChowlaSetOf θ hθ hk ⊆ Finset.Icc 1 (p ^ k - 1) := by
  intro a ha
  rw [mem_boseChowlaSetOf_iff] at ha
  obtain ⟨c, rfl⟩ := ha
  exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, boseChowlaLog_lt hθ hk c⟩

private lemma pow_multiset_sum {M : Type*} [CommMonoid M] (x : M) (s : Multiset ℕ) :
    x ^ s.sum = (s.map (x ^ ·)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [pow_add, ih]

private lemma sum_map_add_one {α : Type*} (m : Multiset α) (f : α → ℕ) :
    (m.map fun c ↦ f c + 1).sum = (m.map f).sum + m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih]
    omega

private lemma aeval_prod_X_sub_neg {p k : ℕ} [Fact p.Prime] (θ : GaloisField p k)
    (M : Multiset (ZMod p)) :
    Polynomial.aeval θ (((M.map Neg.neg).map fun c ↦ Polynomial.X - Polynomial.C c).prod) =
      (M.map fun c ↦ algebraMap (ZMod p) (GaloisField p k) c + θ).prod := by
  rw [map_multiset_prod, Multiset.map_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun c _ ↦ ?_
  simp [add_comm]

/-- **Bose–Chowla Theorem (arbitrary generator)**: for `Fact p.Prime`, `2 ≤ k`, and any cyclic
generator `θ` of `(GaloisField p k)ˣ`, `GaloisField.boseChowlaSetOf θ hθ hk` is an additive
$B_k[1]$ set. -/
theorem isAddSidonOfOrder_boseChowlaSetOf {p k : ℕ} [Fact p.Prime]
    {θ : (GaloisField p k)ˣ} (hθ : Subgroup.zpowers θ = ⊤) (hk : 2 ≤ k) :
    Set.IsAddSidonOfOrder (boseChowlaSetOf θ hθ hk : Set ℕ) k 1 := by
  rw [Set.isAddSidonOfOrder_iff]
  intro s F hF
  refine Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ ↦ ?_
  -- Step 1: Pull `m₁, m₂ ∈ F` back along `c ↦ boseChowlaLog θ c + 1`.
  let f : ZMod p → ℕ := fun c ↦ boseChowlaLog θ hθ hk c + 1
  have hf_inj : Function.Injective f := fun c₁ c₂ h ↦
    boseChowlaLog_inj hθ hk (Nat.succ.inj h)
  let g : ℕ → ZMod p := Function.invFun f
  have hgf : ∀ c : ZMod p, g (f c) = c := Function.leftInverse_invFun hf_inj
  have hmap_back : ∀ m ∈ F, ((m : Multiset ℕ).map g).map f = (m : Multiset ℕ) := by
    intro m hm
    rw [Multiset.map_map]
    refine (Multiset.map_congr rfl fun a ha ↦ ?_).trans (Multiset.map_id _)
    have ha' : a ∈ boseChowlaSetOf θ hθ hk := Finset.mem_coe.mp ((hF m hm).1 a ha)
    obtain ⟨c, rfl⟩ := (mem_boseChowlaSetOf_iff θ hθ hk a).mp ha'
    exact congrArg f (hgf c)
  let M₁ : Multiset (ZMod p) := (m₁ : Multiset ℕ).map g
  let M₂ : Multiset (ZMod p) := (m₂ : Multiset ℕ).map g
  have hM₁_card : M₁.card = k := by simp [M₁]
  have hM₂_card : M₂.card = k := by simp [M₂]
  -- Step 2: Convert equal shifted sums in `ℕ` into equal products in `GaloisField p k`.
  have hsum_shift : ∀ m ∈ F,
      (m : Multiset ℕ).sum = (((m : Multiset ℕ).map g).map (boseChowlaLog θ hθ hk)).sum + k := by
    intro m hm
    calc (m : Multiset ℕ).sum
        = (((m : Multiset ℕ).map g).map f).sum := by rw [hmap_back m hm]
      _ = (((m : Multiset ℕ).map g).map (boseChowlaLog θ hθ hk)).sum +
            ((m : Multiset ℕ).map g).card := sum_map_add_one _ _
      _ = (((m : Multiset ℕ).map g).map (boseChowlaLog θ hθ hk)).sum + k := by simp
  have hsum_eq : (M₁.map (boseChowlaLog θ hθ hk)).sum =
      (M₂.map (boseChowlaLog θ hθ hk)).sum := by
    have hs : (m₁ : Multiset ℕ).sum = (m₂ : Multiset ℕ).sum :=
      (hF m₁ hm₁).2.trans (hF m₂ hm₂).2.symm
    have h₁ := hsum_shift m₁ hm₁
    have h₂ := hsum_shift m₂ hm₂
    dsimp only [M₁, M₂]
    omega
  have hprod_eq :
      (M₁.map (fun c ↦ algebraMap (ZMod p) (GaloisField p k) c + (θ : GaloisField p k))).prod =
      (M₂.map (fun c ↦ algebraMap (ZMod p) (GaloisField p k) c + (θ : GaloisField p k))).prod := by
    have hpow : (θ : GaloisField p k) ^ (M₁.map (boseChowlaLog θ hθ hk)).sum =
        (θ : GaloisField p k) ^ (M₂.map (boseChowlaLog θ hθ hk)).sum := congrArg _ hsum_eq
    rw [pow_multiset_sum, pow_multiset_sum,
      Multiset.map_map ((θ : GaloisField p k) ^ ·) (boseChowlaLog θ hθ hk) M₁,
      Multiset.map_map ((θ : GaloisField p k) ^ ·) (boseChowlaLog θ hθ hk) M₂] at hpow
    simp_rw [Function.comp_def, pow_boseChowlaLog] at hpow
    exact hpow
  -- Step 3: Compare monic degree-`k` polynomials `P₁, P₂ ∈ (ZMod p)[X]` vanishing at `θ`.
  let P₁ : Polynomial (ZMod p) := ((M₁.map Neg.neg).map fun c ↦ Polynomial.X - Polynomial.C c).prod
  let P₂ : Polynomial (ZMod p) := ((M₂.map Neg.neg).map fun c ↦ Polynomial.X - Polynomial.C c).prod
  have hP₁_monic : P₁.Monic :=
    Polynomial.monic_multiset_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hP₂_monic : P₂.Monic :=
    Polynomial.monic_multiset_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hP₁_deg : P₁.natDegree = k := by
    rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map, hM₁_card]
  have hP₂_deg : P₂.natDegree = k := by
    rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map, hM₂_card]
  have haeval : Polynomial.aeval (θ : GaloisField p k) (P₁ - P₂) = 0 := by
    rw [map_sub, aeval_prod_X_sub_neg, aeval_prod_X_sub_neg, hprod_eq, sub_self]
  have hP_eq : P₁ = P₂ := by
    refine eq_of_aeval_sub_eq_zero_of_natDegree_lt
      (natDegree_minpoly_of_zpowers_eq_top (by omega) hθ) haeval fun hne ↦ ?_
    have hdeg_eq : P₁.degree = P₂.degree := by
      rw [Polynomial.degree_eq_natDegree hP₁_monic.ne_zero,
        Polynomial.degree_eq_natDegree hP₂_monic.ne_zero, hP₁_deg, hP₂_deg]
    have hlc_eq : P₁.leadingCoeff = P₂.leadingCoeff := by
      rw [hP₁_monic.leadingCoeff, hP₂_monic.leadingCoeff]
    rw [← hP₁_deg]
    exact (Polynomial.natDegree_lt_natDegree_iff hne).mpr
      (Polynomial.degree_sub_lt_left hdeg_eq hP₁_monic.ne_zero hlc_eq)
  -- Step 4: Conclude `M₁ = M₂` and hence `m₁ = m₂` from `P₁ = P₂`.
  have hroots : M₁.map Neg.neg = M₂.map Neg.neg := by
    have h := congrArg Polynomial.roots hP_eq
    dsimp only [P₁, P₂] at h
    rwa [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at h
  apply Sym.coe_inj.mp
  rw [← hmap_back m₁ hm₁, ← hmap_back m₂ hm₂]
  exact congrArg (Multiset.map f) (Multiset.map_injective neg_injective hroots)

/-- The Bose–Chowla subset of `Finset.Icc 1 (p ^ k - 1)` for a prime `p` and exponent `k`,
defined as `{boseChowlaLog θ c + 1 | c : ZMod p}` for `2 ≤ k` and `∅` for `k < 2`. -/
@[expose] noncomputable def boseChowlaSet (p k : ℕ) [Fact p.Prime] : Finset ℕ :=
  if hk : 2 ≤ k then
    boseChowlaSetOf (primitiveGenerator p k) (zpowers_primitiveGenerator p k) hk
  else ∅

/-- Definitional equality unfolding `GaloisField.boseChowlaSet`. -/
theorem boseChowlaSet_def (p k : ℕ) [Fact p.Prime] :
    boseChowlaSet p k =
      if hk : 2 ≤ k then
        boseChowlaSetOf (primitiveGenerator p k) (zpowers_primitiveGenerator p k) hk
      else ∅ :=
  rfl

/-- For `k < 2`, `GaloisField.boseChowlaSet p k` is empty. -/
@[simp]
theorem boseChowlaSet_of_lt_two {p k : ℕ} [Fact p.Prime] (hk : k < 2) :
    boseChowlaSet p k = ∅ :=
  dite_eq_right (not_le.mpr hk)

/-- For `2 ≤ k`, `GaloisField.boseChowlaSet p k` coincides with `boseChowlaSetOf` at the
canonical generator `GaloisField.primitiveGenerator p k`. -/
theorem boseChowlaSet_of_two_le {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k) :
    boseChowlaSet p k =
      boseChowlaSetOf (primitiveGenerator p k) (zpowers_primitiveGenerator p k) hk :=
  dite_eq_left hk

/-- Membership characterization for `GaloisField.boseChowlaSet p k` when `2 ≤ k`. -/
@[simp]
theorem mem_boseChowlaSet_iff {p k a : ℕ} [Fact p.Prime] (hk : 2 ≤ k) :
    a ∈ boseChowlaSet p k ↔
      ∃ c : ZMod p,
        boseChowlaLog (primitiveGenerator p k) (zpowers_primitiveGenerator p k) hk c + 1 = a := by
  rw [boseChowlaSet_of_two_le hk, mem_boseChowlaSetOf_iff]

/-- For `2 ≤ k`, `GaloisField.boseChowlaSet p k` has cardinality `p`. -/
@[simp]
theorem card_boseChowlaSet {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k) :
    #(boseChowlaSet p k) = p := by
  rw [boseChowlaSet_of_two_le hk, card_boseChowlaSetOf]

/-- For every prime `p` and `k : ℕ`, `GaloisField.boseChowlaSet p k ⊆ Finset.Icc 1 (p ^ k - 1)`. -/
theorem boseChowlaSet_subset_Icc (p k : ℕ) [Fact p.Prime] :
    boseChowlaSet p k ⊆ Finset.Icc 1 (p ^ k - 1) := by
  by_cases hk : 2 ≤ k
  · rw [boseChowlaSet_of_two_le hk]
    exact boseChowlaSetOf_subset_Icc _ _ hk
  · rw [boseChowlaSet_of_lt_two (lt_of_not_ge hk)]
    exact Finset.empty_subset _

/-- **Bose–Chowla Theorem**: for every prime `p` and `2 ≤ k`, `GaloisField.boseChowlaSet p k`
is an additive $B_k[1]$ set (`Set.IsAddSidonOfOrder _ k 1`) of size `p` in
`Finset.Icc 1 (p ^ k - 1)`. -/
theorem isAddSidonOfOrder_boseChowlaSet {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k) :
    Set.IsAddSidonOfOrder (boseChowlaSet p k : Set ℕ) k 1 := by
  rw [boseChowlaSet_of_two_le hk]
  exact isAddSidonOfOrder_boseChowlaSetOf (zpowers_primitiveGenerator p k) hk

end BoseChowlaConstruction

end GaloisField

/-! ### Bertrand Existence of $B_k[1]$ Sets in `Finset.Icc 1 ((2 * n) ^ k)` -/

namespace Finset

/-- For all `n, k : ℕ` with `1 ≤ k`, there exists an $n$-element additive $B_k[1]$ subset
`S ⊆ Finset.Icc 1 ((2 * n) ^ k)`. -/
theorem exists_finset_isAddSidonOfOrder_Icc (n k : ℕ) (hk : 1 ≤ k) :
    ∃ S : Finset ℕ, #S = n ∧ S ⊆ Finset.Icc 1 ((2 * n) ^ k) ∧
      Set.IsAddSidonOfOrder (S : Set ℕ) k 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨∅, rfl, empty_subset _, by simpa using Set.isAddSidonOfOrder_empty (g := 1) hk⟩
  · by_cases hk1 : k = 1
    · subst hk1
      refine ⟨Icc 1 n, by rw [Nat.card_Icc]; omega,
        Icc_subset_Icc_right (by rw [pow_one]; omega), ?_⟩
      exact Set.isAddSidonOfOrder_one le_rfl
    · have hk2 : 2 ≤ k := by omega
      obtain ⟨p, hp, hnp, hp2n⟩ := Nat.exists_prime_lt_and_le_two_mul n hn
      have hp_fact : Fact p.Prime := ⟨hp⟩
      let B := GaloisField.boseChowlaSet p k
      have hnB : n ≤ #B := by
        rw [GaloisField.card_boseChowlaSet hk2]
        exact hnp.le
      obtain ⟨S, hSB, hScard⟩ := exists_subset_card_eq hnB
      refine ⟨S, hScard, hSB.trans ((GaloisField.boseChowlaSet_subset_Icc p k).trans ?_), ?_⟩
      · exact Icc_subset_Icc_right ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left hp2n k))
      · exact (GaloisField.isAddSidonOfOrder_boseChowlaSet hk2).mono (coe_subset.mpr hSB)

end Finset

/-! ### General $B_h[g]$-Set Bridges: Subset Sums, Polynomial Coefficients, and Affine Invariance -/

namespace Set

section SubsetProdSum

variable {α : Type*} [CommMonoid α]

/-- If `(S : Set α)` is a multiplicative $B_k[1]$ set, then the subset-product map
`e ↦ ∏ x ∈ e, x` is injective on `S.powersetCard k`. -/
@[to_additive
/-- If `(S : Set α)` is an additive $B_k[1]$ set, then the subset-sum map
`e ↦ ∑ x ∈ e, x` is injective on `S.powersetCard k`. -/]
theorem IsMulSidonOfOrder.injOn_powersetCard_prod {S : Finset α} {k : ℕ}
    (hS : IsMulSidonOfOrder (S : Set α) k 1) :
    ((S.powersetCard k : Finset (Finset α)) : Set (Finset α)).InjOn fun e ↦ ∏ x ∈ e, x := by
  classical
  intro e₁ he₁ e₂ he₂ hprod
  rw [mem_coe, mem_powersetCard] at he₁ he₂
  let m₁ : Sym α k := ⟨e₁.val, he₁.2⟩
  let m₂ : Sym α k := ⟨e₂.val, he₂.2⟩
  let p : α := ∏ x ∈ e₁, x
  have hm₁ : (∀ a ∈ m₁, a ∈ (S : Set α)) ∧ (m₁ : Multiset α).prod = p :=
    ⟨fun a ha ↦ Finset.mem_coe.mpr (he₁.1 ha), Finset.prod_val e₁⟩
  have hm₂ : (∀ a ∈ m₂, a ∈ (S : Set α)) ∧ (m₂ : Multiset α).prod = p :=
    ⟨fun a ha ↦ Finset.mem_coe.mpr (he₂.1 ha), (Finset.prod_val e₂).trans hprod.symm⟩
  have hcard : ({m₁, m₂} : Finset (Sym α k)).card ≤ 1 :=
    hS p {m₁, m₂} fun m hm ↦ (Finset.mem_insert.mp hm).elim (· ▸ hm₁) fun hm' ↦
      (Finset.mem_singleton.mp hm') ▸ hm₂
  have hm_eq : m₁ = m₂ := by
    by_contra hne
    have h2 : ({m₁, m₂} : Finset (Sym α k)).card = 2 := Finset.card_pair hne
    omega
  exact Finset.val_injective (congrArg Sym.toMultiset hm_eq)

end SubsetProdSum

section AffineInvariance

private lemma sym_map_sum_mul_add {a b k : ℕ} (m : Sym ℕ k) :
    ((m.map fun s ↦ a * s + b : Sym ℕ k) : Multiset ℕ).sum =
      a * (m : Multiset ℕ).sum + k * b := by
  change ((m : Multiset ℕ).map fun s ↦ a * s + b).sum = a * (m : Multiset ℕ).sum + k * b
  rw [Multiset.sum_map_add]
  have h1 : ((m : Multiset ℕ).map (a * ·)).sum = a * (m : Multiset ℕ).sum := by
    rw [Multiset.sum_map_mul_left]; simp
  have h2 : ((m : Multiset ℕ).map fun _ ↦ b).sum = k * b := by
    rw [Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, Sym.card_coe]
  rw [h1, h2]

/-- Affine invariance on `Set ℕ`: for `0 < a`, `(fun s ↦ a * s + b) '' S` is an additive
$B_k[g]$ set if and only if `S` is an additive $B_k[g]$ set. -/
theorem isAddSidonOfOrder_image_mul_add_iff {S : Set ℕ} {k g a : ℕ} (ha : 0 < a) (b : ℕ) :
    IsAddSidonOfOrder ((fun s ↦ a * s + b) '' S) k g ↔ IsAddSidonOfOrder S k g := by
  classical
  let f : ℕ → ℕ := fun s ↦ a * s + b
  have hf_inj : Function.Injective f := fun s₁ s₂ h ↦ by
    dsimp only [f] at h
    have hmul : a * s₁ = a * s₂ := Nat.add_right_cancel h
    exact Nat.mul_left_cancel ha hmul
  let gInv : ℕ → ℕ := Function.invFun f
  have hgf : ∀ s, gInv (f s) = s := Function.leftInverse_invFun hf_inj
  refine ⟨fun hImg p F hF ↦ ?_, fun hS p F hF ↦ ?_⟩
  · rw [← Finset.card_image_of_injective F (Sym.map_injective hf_inj k)]
    refine hImg (a * p + k * b) (F.image (Sym.map f)) fun m' hm' ↦ ?_
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hm'
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · rw [Sym.mem_map] at hx
      obtain ⟨s, hs, rfl⟩ := hx
      exact ⟨s, (hF m hm).1 s hs, rfl⟩
    · rw [sym_map_sum_mul_add, (hF m hm).2]
  · rcases F.eq_empty_or_nonempty with rfl | ⟨m₀', hm₀'⟩
    · simp
    · have hmap_back : ∀ m' ∈ F, (m'.map gInv).map f = m' := fun m' hm' ↦ by
        rw [Sym.map_map]
        refine Sym.ext ?_
        rw [Sym.coe_map]
        refine (Multiset.map_congr rfl fun x hx ↦ ?_).trans (Multiset.map_id _)
        obtain ⟨s, _, rfl⟩ := (hF m' hm').1 x hx
        change f (gInv (f s)) = f s
        rw [hgf s]
      have hinj : (F : Set (Sym ℕ k)).InjOn (Sym.map gInv) := fun m₁ hm₁ m₂ hm₂ heq ↦ by
        have h := congrArg (Sym.map f) heq
        rwa [hmap_back m₁ hm₁, hmap_back m₂ hm₂] at h
      have hsum_pre : ∀ m' ∈ F,
          a * ((m'.map gInv : Sym ℕ k) : Multiset ℕ).sum + k * b = p := by
        intro m' hm'
        have hscaled := sym_map_sum_mul_add (a := a) (b := b) (m'.map gInv)
        rw [hmap_back m' hm'] at hscaled
        exact hscaled.symm.trans (hF m' hm').2
      let p₀ : ℕ := ((m₀'.map gInv : Sym ℕ k) : Multiset ℕ).sum
      rw [← Finset.card_image_of_injOn hinj]
      refine hS p₀ (F.image (Sym.map gInv)) fun m hm ↦ ?_
      obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp hm
      refine ⟨fun s hs ↦ ?_, ?_⟩
      · rw [Sym.mem_map] at hs
        obtain ⟨x, hx, rfl⟩ := hs
        obtain ⟨t, ht, rfl⟩ := (hF m' hm').1 x hx
        rwa [show gInv (f t) = t from hgf t]
      · exact Nat.mul_left_cancel ha
          (Nat.add_right_cancel ((hsum_pre m' hm').trans (hsum_pre m₀' hm₀').symm))

/-- **Affine invariance**: if `S : Finset ℕ` is an additive $B_k[g]$ set and `0 < a`, then
`S.image (fun s ↦ a * s + b)` is also an additive $B_k[g]$ set. -/
theorem IsAddSidonOfOrder.image_mul_add {S : Finset ℕ} {k g : ℕ}
    (hS : IsAddSidonOfOrder (S : Set ℕ) k g) {a : ℕ} (ha : 0 < a) (b : ℕ) :
    IsAddSidonOfOrder ((S.image fun s ↦ a * s + b : Finset ℕ) : Set ℕ) k g := by
  rw [Finset.coe_image, isAddSidonOfOrder_image_mul_add_iff ha b]
  exact hS

end AffineInvariance

end Set

namespace Finset

section PolynomialCoeff

/-- The `m`-th coefficient of `(∑ a ∈ S, X ^ a) ^ k` in `ℕ[X]` equals `Finset.addRepCount k S m`. -/
theorem coeff_sum_X_pow_pow_eq_addRepCount (k : ℕ) (S : Finset ℕ) (m : ℕ) :
    ((∑ a ∈ S, (Polynomial.X : Polynomial ℕ) ^ a) ^ k).coeff m = addRepCount k S m := by
  rw [sum_pow']
  simp_rw [Finset.prod_pow_eq_pow_sum, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  rw [addRepCount_eq_card_filter, card_filter]
  refine sum_congr rfl fun f _ ↦ ?_
  split_ifs with h1 h2 h2
  · rfl
  · exact (h2 h1.symm).elim
  · exact (h1 h2.symm).elim
  · rfl

/-- If `S : Finset ℕ` is an additive $B_k[1]$ set, then every coefficient of
`(∑ a ∈ S, X ^ a) ^ k` in `ℕ[X]` is at most `k.factorial`. -/
theorem coeff_sum_X_pow_pow_le_factorial {S : Finset ℕ} {k : ℕ}
    (hS : Set.IsAddSidonOfOrder (S : Set ℕ) k 1) (m : ℕ) :
    ((∑ a ∈ S, (Polynomial.X : Polynomial ℕ) ^ a) ^ k).coeff m ≤ k.factorial := by
  rw [coeff_sum_X_pow_pow_eq_addRepCount]
  simpa using addRepCount_le_mul_factorial_of_isAddSidonOfOrder hS m

end PolynomialCoeff

/-! ### Non-Vacuity, Separation, and Concrete Bose–Chowla Witnesses -/

section Witnesses

/-- Non-vacuity witness: `{1, 2, 5, 14}` is a $4$-element additive $B_3[1]$ set in `ℕ`. -/
theorem exists_finset_isAddSidonOfOrder_nat_three :
    ∃ A : Finset ℕ, #A = 4 ∧ Set.IsAddSidonOfOrder (A : Set ℕ) 3 1 :=
  ⟨{1, 2, 5, 14}, by decide⟩

/-- Sharpness witness: `{1, 2, 3}` is a $3$-element subset of `ℕ` that is not an additive
$B_3[1]$ set. -/
theorem exists_finset_not_isAddSidonOfOrder_nat_three :
    ∃ A : Finset ℕ, #A = 3 ∧ ¬ Set.IsAddSidonOfOrder (A : Set ℕ) 3 1 :=
  ⟨{1, 2, 3}, by decide⟩

/-- Separation witness: `{1, 2, 4, 8}` is an additive Sidon ($B_2[1]$) set in `ℕ` of size `4`,
yet fails to be an additive $B_3[1]$ set (since `1 + 1 + 8 = 2 + 4 + 4`). -/
theorem exists_isAddSidon_not_isAddSidonOfOrder_nat_three :
    ∃ A : Finset ℕ, #A = 4 ∧ Set.IsAddSidon (A : Set ℕ) ∧
      ¬ Set.IsAddSidonOfOrder (A : Set ℕ) 3 1 :=
  ⟨{1, 2, 4, 8}, by decide⟩

end Witnesses

end Finset

namespace GaloisField

section ConcreteBoseChowla

/-- At `p = 2, k = 1`, `GaloisField.boseChowlaSet 2 1` is empty. -/
theorem boseChowlaSet_two_one : boseChowlaSet 2 1 = ∅ :=
  boseChowlaSet_of_lt_two (by decide)

/-- At `p = 2, k = 2`, the Bose–Chowla set is `{2, 3}` regardless of the chosen primitive
generator of `(GaloisField 2 2)ˣ`. -/
theorem boseChowlaSet_two_two : boseChowlaSet 2 2 = {2, 3} := by
  -- Step 1: Show any primitive generator `θ` of `(GaloisField 2 2)ˣ` satisfies `1 + θ = θ ^ 2`.
  let θ := primitiveGenerator 2 2
  have hθ : Subgroup.zpowers θ = ⊤ := zpowers_primitiveGenerator 2 2
  have hord : orderOf θ = 3 := by
    have h := orderOf_generator (p := 2) (k := 2) (by decide) hθ
    norm_num at h
    exact h
  have hθ_ne : (θ : GaloisField 2 2) ≠ 1 := by
    intro h1
    rw [show θ = 1 from Units.ext h1, orderOf_one] at hord
    omega
  have hθ_cube : (θ : GaloisField 2 2) ^ 3 = 1 := by
    simpa [hord] using congrArg Units.val (pow_orderOf_eq_one θ)
  have hfactor : ((θ : GaloisField 2 2) - 1) * ((θ : GaloisField 2 2) ^ 2 + θ + 1) = 0 := by
    calc ((θ : GaloisField 2 2) - 1) * ((θ : GaloisField 2 2) ^ 2 + θ + 1)
        = (θ : GaloisField 2 2) ^ 3 - 1 := by ring
      _ = 0 := by rw [hθ_cube, sub_self]
  have hquad : (θ : GaloisField 2 2) ^ 2 + θ + 1 = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hθ_ne)
  have hchar2 : (2 : GaloisField 2 2) = 0 := CharP.cast_eq_zero (GaloisField 2 2) 2
  have h1θ : (1 : GaloisField 2 2) + θ = (θ : GaloisField 2 2) ^ 2 := by
    have hadd : ((θ : GaloisField 2 2) ^ 2 + θ + 1) + (θ : GaloisField 2 2) ^ 2 =
        0 + (θ : GaloisField 2 2) ^ 2 := congrArg (· + (θ : GaloisField 2 2) ^ 2) hquad
    have htwo : (θ : GaloisField 2 2) ^ 2 + (θ : GaloisField 2 2) ^ 2 = 0 := by
      rw [← two_mul, hchar2, zero_mul]
    calc (1 : GaloisField 2 2) + θ
        = ((θ : GaloisField 2 2) ^ 2 + (θ : GaloisField 2 2) ^ 2) + (1 + θ) := by
            rw [htwo, zero_add]
      _ = ((θ : GaloisField 2 2) ^ 2 + θ + 1) + (θ : GaloisField 2 2) ^ 2 := by ring
      _ = 0 + (θ : GaloisField 2 2) ^ 2 := hadd
      _ = (θ : GaloisField 2 2) ^ 2 := zero_add _
  -- Step 2: Evaluate `boseChowlaLog` on `0, 1 : ZMod 2` and match `{2, 3}`.
  have hlog0 : boseChowlaLog θ hθ (le_refl 2) 0 = 1 :=
    (boseChowlaLog_eq_iff hθ (le_refl 2) 0 (by norm_num)).mpr (by simp)
  have hlog1 : boseChowlaLog θ hθ (le_refl 2) 1 = 2 :=
    (boseChowlaLog_eq_iff hθ (le_refl 2) 1 (by norm_num)).mpr (by simpa using h1θ.symm)
  ext a
  rw [mem_boseChowlaSet_iff (le_refl 2)]
  simp only [mem_insert, mem_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    fin_cases c
    · left; exact congrArg (· + 1) hlog0
    · right; exact congrArg (· + 1) hlog1
  · rintro (rfl | rfl)
    · exact ⟨0, congrArg (· + 1) hlog0⟩
    · exact ⟨1, congrArg (· + 1) hlog1⟩

/-- Concrete $B_3[1]$ Bose–Chowla witness at `p = 3, k = 3`: `GaloisField.boseChowlaSet 3 3` has
cardinality `3`, lies in `Finset.Icc 1 26`, and satisfies `Set.IsAddSidonOfOrder _ 3 1`. -/
theorem isAddSidonOfOrder_boseChowlaSet_three_three :
    #(boseChowlaSet 3 3) = 3 ∧ boseChowlaSet 3 3 ⊆ Finset.Icc 1 26 ∧
      Set.IsAddSidonOfOrder (boseChowlaSet 3 3 : Set ℕ) 3 1 :=
  ⟨card_boseChowlaSet (by decide), boseChowlaSet_subset_Icc 3 3,
    isAddSidonOfOrder_boseChowlaSet (by decide)⟩

end ConcreteBoseChowla

end GaloisField

/-! ### Modular Bose–Chowla Theorem in `ZMod (q ^ k - 1)` -/

section OptionHelpers

private lemma filterMap_id_card_add_count_none {α : Type*} [DecidableEq α]
    (s : Multiset (Option α)) :
    (s.filterMap id).card + s.count none = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    cases x with
    | none =>
      rw [Multiset.filterMap_cons_none _ _ rfl, Multiset.count_cons_self, Multiset.card_cons]
      omega
    | some a =>
      rw [Multiset.filterMap_cons_some id (some a) s rfl]
      have hne : (none : Option α) ≠ some a := by simp
      rw [Multiset.count_cons_of_ne hne]
      simp only [Multiset.card_cons]
      omega

private lemma count_some_eq_count_filterMap_id {α : Type*} [DecidableEq α]
    (s : Multiset (Option α)) (a : α) :
    s.count (some a) = (s.filterMap id).count a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    cases x with
    | none =>
      have hne : (some a : Option α) ≠ none := by simp
      rw [Multiset.count_cons_of_ne hne, Multiset.filterMap_cons_none _ _ rfl, ih]
    | some b =>
      rw [Multiset.filterMap_cons_some id (some b) s rfl]
      by_cases hab : a = b
      · subst hab; simp [ih]
      · have hne : (some a : Option α) ≠ some b := by simp [hab]
        rw [Multiset.count_cons_of_ne hne, Multiset.count_cons_of_ne hab, ih]

private lemma eq_of_filterMap_id_eq_of_card_eq {α : Type*}
    {s₁ s₂ : Multiset (Option α)}
    (hfm : s₁.filterMap id = s₂.filterMap id) (hcard : s₁.card = s₂.card) :
    s₁ = s₂ := by
  classical
  ext x
  cases x with
  | none =>
    have h1 := filterMap_id_card_add_count_none s₁
    have h2 := filterMap_id_card_add_count_none s₂
    rw [hfm, hcard] at h1
    omega
  | some a =>
    rw [count_some_eq_count_filterMap_id, count_some_eq_count_filterMap_id, hfm]

end OptionHelpers

section BoseChowlaDefs

open Polynomial

private noncomputable def bcPoly {K : Type*} [Field K] (u : Multiset (Option K)) : K[X] :=
  ((u.filterMap (Option.map (-·))).map fun a ↦ X - C a).prod

private lemma natDegree_bcPoly_le {K : Type*} [Field K] (u : Multiset (Option K)) :
    (bcPoly u).natDegree ≤ u.card := by
  rw [bcPoly, natDegree_multiset_prod_X_sub_C_eq_card]
  induction u using Multiset.induction_on with
  | empty => simp
  | cons x u ih =>
    cases x with
    | none =>
      rw [Multiset.filterMap_cons_none _ _ rfl, Multiset.card_cons]
      omega
    | some c =>
      rw [Multiset.filterMap_cons_some (Option.map (-·)) (some c) u rfl]
      simp only [Multiset.card_cons]
      omega

private lemma bcPoly_roots_eq {K : Type*} [Field K] (u : Multiset (Option K)) :
    (bcPoly u).roots = (u.filterMap id).map (-·) := by
  rw [bcPoly, roots_multiset_prod_X_sub_C]
  induction u using Multiset.induction_on with
  | empty => simp
  | cons x u ih =>
    cases x with
    | none =>
      rw [Multiset.filterMap_cons_none _ _ rfl, Multiset.filterMap_cons_none _ _ rfl, ih]
    | some c =>
      rw [Multiset.filterMap_cons_some (Option.map (-·)) (some c) u rfl,
        Multiset.filterMap_cons_some id (some c) u rfl, Multiset.map_cons, ih]

private lemma aeval_bcPoly {K L : Type*} [Field K] [Field L] [Algebra K L]
    (θ : Lˣ) {N : ℕ} [NeZero N] (hord : orderOf θ = N)
    (f : Option K → ZMod N) (hf_none : f none = 0)
    (hf_some : ∀ c : K, ((θ ^ (f (some c)).val : Lˣ) : L) = (θ : L) + algebraMap K L c)
    (u : Multiset (Option K)) :
    Polynomial.aeval (θ : L) (bcPoly u) = ((θ ^ ((u.map f).sum).val : Lˣ) : L) := by
  have hmod : ∀ n : ℕ, θ ^ (n % N) = θ ^ n := fun n ↦ hord ▸ pow_mod_orderOf θ n
  have hpow : ∀ m : Multiset (ZMod N), (m.map fun x ↦ θ ^ x.val).prod = θ ^ m.sum.val := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ih, ← pow_add]
      rw [ZMod.val_add, hmod]
  have haev : ∀ v : Multiset (Option K),
      Polynomial.aeval (θ : L) (bcPoly v) = ((v.map fun o ↦ θ ^ (f o).val).prod : L) := by
    intro v
    induction v using Multiset.induction_on with
    | empty => simp [bcPoly]
    | cons x v ih =>
      cases x with
      | none =>
        have hbc : bcPoly (none ::ₘ v) = bcPoly v := by simp [bcPoly]
        rw [hbc, ih, Multiset.map_cons, Multiset.prod_cons, hf_none, ZMod.val_zero, pow_zero,
          one_mul]
      | some c =>
        have hbc : bcPoly (some c ::ₘ v) = (X - C (-c)) * bcPoly v := by simp [bcPoly]
        rw [hbc, map_mul, ih, map_sub, aeval_X, aeval_C, map_neg, sub_neg_eq_add,
          Multiset.map_cons, Multiset.prod_cons, Units.val_mul, hf_some c]
  rw [haev u]
  have h1 := hpow (u.map f)
  rw [Multiset.map_map] at h1
  exact_mod_cast congrArg Units.val h1

end BoseChowlaDefs

namespace FiniteField

/-- **Modular Bose–Chowla Theorem (finite-field form)**: for any finite field `K` and integer
`k ≥ 2`, there exists a subset `S ⊆ ZMod (Nat.card K ^ k - 1)` of cardinality `Nat.card K + 1`
containing `0` and `1` that is an additive $B_{k-1}[1]$ set. -/
theorem exists_boseChowla_finset (K : Type*) [Field K] [Finite K] {k : ℕ} (hk : 2 ≤ k) :
    ∃ S : Finset (ZMod (Nat.card K ^ k - 1)),
      S.card = Nat.card K + 1 ∧
      (0 : ZMod (Nat.card K ^ k - 1)) ∈ S ∧
      (1 : ZMod (Nat.card K ^ k - 1)) ∈ S ∧
      Set.IsAddSidonOfOrder (S : Set (ZMod (Nat.card K ^ k - 1))) (k - 1) 1 := by
  classical
  have : Fintype K := Fintype.ofFinite K
  let p : ℕ := ringChar K
  have : CharP K p := ringChar.charP K
  have hp_ne : p ≠ 0 := CharP.char_ne_zero_of_finite K p
  have hp_prime : p.Prime := (CharP.char_is_prime_or_zero K p).resolve_right hp_ne
  have : Fact p.Prime := ⟨hp_prime⟩
  have : NeZero k := ⟨by omega⟩
  let L := FiniteField.Extension K p k
  let q : ℕ := Nat.card K
  have hq_ge : 2 ≤ q := Finite.one_lt_card
  let N : ℕ := q ^ k - 1
  have hqk_ge : 4 ≤ q ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ q ^ 2 := Nat.pow_le_pow_left hq_ge 2
      _ ≤ q ^ k := Nat.pow_le_pow_right (by omega) hk
  have : NeZero N := ⟨by omega⟩
  have hcard_L : Nat.card L = q ^ k := FiniteField.natCard_extension K p k
  have hcard_Lu : Nat.card Lˣ = N := by rw [Nat.card_units, hcard_L]
  obtain ⟨θ, hθ_gen⟩ := IsCyclic.exists_generator (α := Lˣ)
  have hθ_top : Subgroup.zpowers θ = ⊤ := eq_top_iff.mpr fun x _ ↦ hθ_gen x
  have hord_θ : orderOf θ = N := by
    rw [← hcard_Lu]
    exact orderOf_eq_card_of_forall_mem_zpowers hθ_gen
  have hfinrank : Module.finrank K L = k := FiniteField.finrank_extension K p k
  have hdeg_min : (minpoly K (θ : L)).natDegree = k :=
    (natDegree_minpoly_eq_finrank_of_zpowers_eq_top hθ_top).trans hfinrank
  have hθ_add_ne : ∀ c : K, (θ : L) + algebraMap K L c ≠ 0 := fun c ↦ by
    rw [add_comm]
    exact add_ne_zero_of_zpowers_eq_top_aux (hfinrank.symm ▸ hk) hθ_top c
  have hlog : ∀ u : Lˣ, ∃ d : ZMod N, θ ^ d.val = u := fun u ↦ by
    obtain ⟨m, hm⟩ := mem_powers_iff_mem_zpowers.mpr (hθ_gen u)
    change θ ^ m = u at hm
    refine ⟨(m : ZMod N), ?_⟩
    rw [ZMod.val_natCast, ← hord_θ, pow_mod_orderOf, hm]
  let f : Option K → ZMod N := fun o ↦ match o with
    | none => 0
    | some c => Classical.choose (hlog (Units.mk0 ((θ : L) + algebraMap K L c) (hθ_add_ne c)))
  have hf_none : f none = 0 := rfl
  have hf_some_pow : ∀ c : K, θ ^ (f (some c)).val =
      Units.mk0 ((θ : L) + algebraMap K L c) (hθ_add_ne c) := fun c ↦
    Classical.choose_spec (hlog (Units.mk0 ((θ : L) + algebraMap K L c) (hθ_add_ne c)))
  have hf_some : ∀ c : K, ((θ ^ (f (some c)).val : Lˣ) : L) = (θ : L) + algebraMap K L c :=
    fun c ↦ congrArg Units.val (hf_some_pow c)
  have hf_inj : Function.Injective f := by
    intro o₁ o₂ hfo
    cases o₁ with
    | none =>
      cases o₂ with
      | none => rfl
      | some c₂ =>
        have h1 : ((θ ^ (f (some c₂)).val : Lˣ) : L) = 1 := by
          rw [← hfo, hf_none, ZMod.val_zero, pow_zero, Units.val_one]
        rw [hf_some c₂] at h1
        have hc : (θ : L) + algebraMap K L (c₂ - 1) = 0 := by
          rw [map_sub, map_one]; linear_combination h1
        exact (hθ_add_ne (c₂ - 1) hc).elim
    | some c₁ =>
      cases o₂ with
      | none =>
        have h1 : ((θ ^ (f (some c₁)).val : Lˣ) : L) = 1 := by
          rw [hfo, hf_none, ZMod.val_zero, pow_zero, Units.val_one]
        rw [hf_some c₁] at h1
        have hc : (θ : L) + algebraMap K L (c₁ - 1) = 0 := by
          rw [map_sub, map_one]; linear_combination h1
        exact (hθ_add_ne (c₁ - 1) hc).elim
      | some c₂ =>
        have h1 : ((θ ^ (f (some c₁)).val : Lˣ) : L) =
            ((θ ^ (f (some c₂)).val : Lˣ) : L) := by rw [hfo]
        rw [hf_some c₁, hf_some c₂, add_right_inj] at h1
        exact congrArg some ((algebraMap K L).injective h1)
  have hf_some_zero : f (some 0) = 1 := by
    have h1val : (1 : ZMod N).val = 1 := ZMod.val_one'' (by omega)
    have hpow1 : θ ^ (f (some 0)).val = θ ^ (1 : ZMod N).val := by
      rw [h1val, pow_one, hf_some_pow 0]; ext; simp
    have hlt1 : (f (some 0)).val < orderOf θ := hord_θ.symm ▸ ZMod.val_lt _
    have hlt2 : (1 : ZMod N).val < orderOf θ := hord_θ.symm ▸ ZMod.val_lt _
    exact ZMod.val_injective N (pow_injOn_Iio_orderOf hlt1 hlt2 hpow1)
  let S : Finset (ZMod N) := Finset.univ.image f
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_option,
      Fintype.card_eq_nat_card]
  · exact Finset.mem_image.mpr ⟨none, Finset.mem_univ _, hf_none⟩
  · exact Finset.mem_image.mpr ⟨some 0, Finset.mem_univ _, hf_some_zero⟩
  · rw [Set.isAddSidonOfOrder_iff]
    intro p₀ F hF
    refine Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ ↦ ?_
    let g : ZMod N → Option K := fun x ↦
      if hx : ∃ o, f o = x then Classical.choose hx else none
    have hg_inv : ∀ x ∈ S, f (g x) = x := by
      intro x hxS
      obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp hxS
      have hex : ∃ o', f o' = f o := ⟨o, rfl⟩
      simp only [g, hex, ↓reduceDIte]
      exact Classical.choose_spec hex
    have hm_pull : ∀ m ∈ F, (m.map g).map f = m := by
      intro m hm
      rw [Sym.map_map]
      conv_rhs => rw [← Sym.map_id m]
      exact Sym.map_congr rfl fun x hx ↦ hg_inv x (Finset.mem_coe.mp ((hF m hm).1 x hx))
    let u₁ : Sym (Option K) (k - 1) := m₁.map g
    let u₂ : Sym (Option K) (k - 1) := m₂.map g
    have hu₁_map : u₁.map f = m₁ := hm_pull m₁ hm₁
    have hu₂_map : u₂.map f = m₂ := hm_pull m₂ hm₂
    have hsum : ((u₁ : Multiset (Option K)).map f).sum =
        ((u₂ : Multiset (Option K)).map f).sum := by
      rw [← Sym.coe_map, ← Sym.coe_map, hu₁_map, hu₂_map, (hF m₁ hm₁).2, (hF m₂ hm₂).2]
    have haev_eq :
        Polynomial.aeval (θ : L) (bcPoly (u₁ : Multiset (Option K)) -
          bcPoly (u₂ : Multiset (Option K))) = 0 := by
      rw [map_sub, aeval_bcPoly θ hord_θ f hf_none hf_some,
        aeval_bcPoly θ hord_θ f hf_none hf_some, hsum, sub_self]
    have hpoly_eq : bcPoly (u₁ : Multiset (Option K)) = bcPoly (u₂ : Multiset (Option K)) := by
      refine eq_of_aeval_sub_eq_zero_of_natDegree_lt hdeg_min haev_eq fun _ ↦ ?_
      have hsub_le : (bcPoly (u₁ : Multiset (Option K)) -
            bcPoly (u₂ : Multiset (Option K))).natDegree ≤ k - 1 := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact (natDegree_bcPoly_le _).trans_eq u₁.card_coe
        · exact (natDegree_bcPoly_le _).trans_eq u₂.card_coe
      omega
    have hroots : (bcPoly (u₁ : Multiset (Option K))).roots =
        (bcPoly (u₂ : Multiset (Option K))).roots := congrArg Polynomial.roots hpoly_eq
    rw [bcPoly_roots_eq, bcPoly_roots_eq] at hroots
    have hfm : (u₁ : Multiset (Option K)).filterMap id =
        (u₂ : Multiset (Option K)).filterMap id :=
      Multiset.map_injective neg_injective hroots
    have hu_eq : u₁ = u₂ := Sym.ext (eq_of_filterMap_id_eq_of_card_eq hfm
      (u₁.card_coe.trans u₂.card_coe.symm))
    rw [← hu₁_map, ← hu₂_map, hu_eq]

end FiniteField

namespace ZMod

section BoseChowlaSpecializations

/-- **Modular Bose–Chowla Theorem (prime-power form)**: for every prime power `q` and integer
`k ≥ 2`, there exists `S : Finset (ZMod (q ^ k - 1))` of cardinality `q + 1` with `0 ∈ S`,
`1 ∈ S`, and `Set.IsAddSidonOfOrder (S : Set (ZMod (q ^ k - 1))) (k - 1) 1`. -/
theorem exists_boseChowla_finset_of_isPrimePow {q k : ℕ} (hq : IsPrimePow q) (hk : 2 ≤ k) :
    ∃ S : Finset (ZMod (q ^ k - 1)),
      S.card = q + 1 ∧
      (0 : ZMod (q ^ k - 1)) ∈ S ∧
      (1 : ZMod (q ^ k - 1)) ∈ S ∧
      Set.IsAddSidonOfOrder (S : Set (ZMod (q ^ k - 1))) (k - 1) 1 := by
  obtain ⟨p, r, hp, hr, hpr⟩ := (isPrimePow_nat_iff q).mp hq
  have hfp : Fact p.Prime := ⟨hp⟩
  have hcard : Nat.card (GaloisField p r) = q := by
    rw [GaloisField.card p (n := r) hr.ne', hpr]
  have hres := FiniteField.exists_boseChowla_finset (GaloisField p r) hk
  rwa [hcard] at hres

/-- **Modular Bose–Chowla Theorem (power-of-two form)**: for all `t ≥ 1` and `k ≥ 2`, there
exists `S : Finset (ZMod (2 ^ (t * k) - 1))` of cardinality `2 ^ t + 1` with `0 ∈ S`, `1 ∈ S`,
and `Set.IsAddSidonOfOrder (S : Set (ZMod (2 ^ (t * k) - 1))) (k - 1) 1`. -/
theorem exists_boseChowla_finset_two_pow {t k : ℕ} (ht : 1 ≤ t) (hk : 2 ≤ k) :
    ∃ S : Finset (ZMod (2 ^ (t * k) - 1)),
      S.card = 2 ^ t + 1 ∧
      (0 : ZMod (2 ^ (t * k) - 1)) ∈ S ∧
      (1 : ZMod (2 ^ (t * k) - 1)) ∈ S ∧
      Set.IsAddSidonOfOrder (S : Set (ZMod (2 ^ (t * k) - 1))) (k - 1) 1 := by
  have hq : IsPrimePow (2 ^ t) := Nat.prime_two.isPrimePow.pow (by omega)
  have hres := exists_boseChowla_finset_of_isPrimePow hq hk
  rwa [← pow_mul] at hres

/-- **Bose–Chowla Sidon construction (`k = 3`)**: for every prime power `q`, there exists an
additive Sidon set `S : Finset (ZMod (q ^ 3 - 1))` of cardinality `q + 1` containing `0` and `1`. -/
theorem isAddSidon_of_boseChowla {q : ℕ} (hq : IsPrimePow q) :
    ∃ S : Finset (ZMod (q ^ 3 - 1)),
      S.card = q + 1 ∧
      (0 : ZMod (q ^ 3 - 1)) ∈ S ∧
      (1 : ZMod (q ^ 3 - 1)) ∈ S ∧
      Set.IsAddSidon (S : Set (ZMod (q ^ 3 - 1))) := by
  obtain ⟨S, hcard, h0, h1, hsid⟩ :=
    exists_boseChowla_finset_of_isPrimePow hq (by decide : 2 ≤ 3)
  exact ⟨S, hcard, h0, h1, Set.isAddSidonOfOrder_two_one_iff_isAddSidon.mp hsid⟩

end BoseChowlaSpecializations

end ZMod

/-! ### Zero-Padding Disjointness and Signed-Sum Avoidance -/

namespace Set

section SignedSumAvoidance

/-- Zero-padding disjointness bridge: in an additive commutative monoid, if `0 ∈ S` and
`S` is an additive $B_h[1]$ set, then any two disjoint nonempty finite subsets `P, Q ⊆ S` of
cardinality at most `h` have distinct sums. -/
theorem IsAddSidonOfOrder.sum_ne_sum_of_disjoint_of_card_le
    {α : Type*} [AddCommMonoid α] {S : Set α} {h : ℕ}
    (h0 : (0 : α) ∈ S) (hS : IsAddSidonOfOrder S h 1)
    {P Q : Finset α} (hPQ : Disjoint P Q) (hP : (P : Set α) ⊆ S) (hQ : (Q : Set α) ⊆ S)
    (hPne : P.Nonempty) (hQne : Q.Nonempty) (hPh : P.card ≤ h) (hQh : Q.card ≤ h) :
    ∑ x ∈ P, x ≠ ∑ y ∈ Q, y := by
  classical
  intro hsum
  let m₁ : Sym α h :=
    ⟨P.val + Multiset.replicate (h - P.card) 0, by simp [hPh]⟩
  let m₂ : Sym α h :=
    ⟨Q.val + Multiset.replicate (h - Q.card) 0, by simp [hQh]⟩
  have hm_mem : ∀ {R : Finset α} (hR : (R : Set α) ⊆ S) (hRh : R.card ≤ h) (a : α),
      a ∈ (Sym.mk (R.val + Multiset.replicate (h - R.card) 0) (by simp [hRh]) : Sym α h) →
        a ∈ S := by
    intro R hR hRh a ha
    rw [Sym.mem_mk, Multiset.mem_add] at ha
    rcases ha with haR | ha0
    · exact hR (Finset.mem_coe.mpr (Finset.mem_def.mpr haR))
    · rw [Multiset.eq_of_mem_replicate ha0]
      exact h0
  have hm₁_sum : (m₁ : Multiset α).sum = ∑ x ∈ P, x := by
    simp only [m₁, Sym.coe_mk, Multiset.sum_add, Multiset.sum_replicate, nsmul_zero, add_zero]
    rw [Finset.sum_eq_multiset_sum, Multiset.map_id']
  have hm₂_sum : (m₂ : Multiset α).sum = ∑ y ∈ Q, y := by
    simp only [m₂, Sym.coe_mk, Multiset.sum_add, Multiset.sum_replicate, nsmul_zero, add_zero]
    rw [Finset.sum_eq_multiset_sum, Multiset.map_id']
  have hm_ne : m₁ ≠ m₂ := by
    intro heq
    have hm_mult : (m₁ : Multiset α) = m₂ := congrArg Sym.toMultiset heq
    by_cases hP_zero : ∃ a ∈ P, a ≠ 0
    · obtain ⟨a, haP, ha0⟩ := hP_zero
      have ha1 : a ∈ (m₁ : Multiset α) :=
        Multiset.mem_add.mpr (Or.inl (Finset.mem_def.mp haP))
      rw [hm_mult] at ha1
      rcases Multiset.mem_add.mp ha1 with haQ | ha_rep
      · exact Finset.disjoint_left.mp hPQ haP (Finset.mem_def.mpr haQ)
      · exact ha0 (Multiset.eq_of_mem_replicate ha_rep)
    · push Not at hP_zero
      obtain ⟨a₀, ha₀P⟩ := hPne
      have h0P : (0 : α) ∈ P := hP_zero a₀ ha₀P ▸ ha₀P
      have h0nQ : (0 : α) ∉ Q := Finset.disjoint_left.mp hPQ h0P
      obtain ⟨b, hbQ⟩ := hQne
      have hb0 : b ≠ 0 := fun hb ↦ h0nQ (hb ▸ hbQ)
      have hb2 : b ∈ (m₂ : Multiset α) :=
        Multiset.mem_add.mpr (Or.inl (Finset.mem_def.mp hbQ))
      rw [← hm_mult] at hb2
      rcases Multiset.mem_add.mp hb2 with hbP | hb_rep
      · exact Finset.disjoint_left.mp hPQ (Finset.mem_def.mpr hbP) hbQ
      · exact hb0 (Multiset.eq_of_mem_replicate hb_rep)
  have hcard : ({m₁, m₂} : Finset (Sym α h)).card ≤ 1 := by
    refine (isAddSidonOfOrder_iff.mp hS) (∑ x ∈ P, x) {m₁, m₂} fun m hm ↦ ?_
    rw [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact ⟨hm_mem hP hPh, hm₁_sum⟩
    · exact ⟨hm_mem hQ hQh, hm₂_sum.trans hsum.symm⟩
  rw [Finset.card_pair hm_ne] at hcard
  omega

/-- Zero-padding disjointness bridge under `P.card + Q.card ≤ h + 1`: in an additive commutative
monoid, if `0 ∈ S` and `S` is an additive $B_h[1]$ set, then any two disjoint nonempty finite
subsets `P, Q ⊆ S` with `P.card + Q.card ≤ h + 1` have distinct sums. -/
theorem IsAddSidonOfOrder.sum_ne_sum_of_disjoint
    {α : Type*} [AddCommMonoid α] {S : Set α} {h : ℕ}
    (h0 : (0 : α) ∈ S) (hS : IsAddSidonOfOrder S h 1)
    {P Q : Finset α} (hPQ : Disjoint P Q) (hP : (P : Set α) ⊆ S) (hQ : (Q : Set α) ⊆ S)
    (hPne : P.Nonempty) (hQne : Q.Nonempty) (hcard : P.card + Q.card ≤ h + 1) :
    ∑ x ∈ P, x ≠ ∑ y ∈ Q, y := by
  have hPpos : 1 ≤ P.card := hPne.card_pos
  have hQpos : 1 ≤ Q.card := hQne.card_pos
  exact hS.sum_ne_sum_of_disjoint_of_card_le h0 hPQ hP hQ hPne hQne (by omega) (by omega)

/-- Signed-sum avoidance for $B_h[1]$ sets containing `0`: in an additive commutative group, if
`0 ∈ S` and `S` is an additive $B_h[1]$ set, then for any finite subset `I ⊆ S` with
`I.card ≤ h + 1` and any `±1`-weighting `ε : α → ℤ` taking both `+1` and `-1` on `I`, the signed
sum `∑ x ∈ I, ε x • x` is nonzero. -/
theorem IsAddSidonOfOrder.sum_signed_ne_zero
    {α : Type*} [AddCommGroup α] {S : Set α} {h : ℕ}
    (h0 : (0 : α) ∈ S) (hS : IsAddSidonOfOrder S h 1)
    {I : Finset α} (hI : (I : Set α) ⊆ S) (hcard : I.card ≤ h + 1)
    (ε : α → ℤ) (hε : ∀ x ∈ I, ε x = 1 ∨ ε x = -1)
    (hpos : ∃ x ∈ I, ε x = 1) (hneg : ∃ y ∈ I, ε y = -1) :
    ∑ x ∈ I, ε x • x ≠ 0 := by
  classical
  let P : Finset α := I.filter fun x ↦ ε x = 1
  let Q : Finset α := I.filter fun x ↦ ε x = -1
  have hPQ : Disjoint P Q := Finset.disjoint_filter.mpr fun x _ h1 h2 ↦ by omega
  have hPUQ : P ∪ Q = I := by
    ext x
    simp only [P, Q, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases hε x hx with h1 | h2
      · exact Or.inl ⟨hx, h1⟩
      · exact Or.inr ⟨hx, h2⟩
  have hcardPQ : P.card + Q.card ≤ h + 1 := by
    rw [← Finset.card_union_of_disjoint hPQ, hPUQ]
    exact hcard
  have hPne : P.Nonempty :=
    let ⟨x, hx, hx1⟩ := hpos
    ⟨x, Finset.mem_filter.mpr ⟨hx, hx1⟩⟩
  have hQne : Q.Nonempty :=
    let ⟨y, hy, hy1⟩ := hneg
    ⟨y, Finset.mem_filter.mpr ⟨hy, hy1⟩⟩
  have hne := hS.sum_ne_sum_of_disjoint h0 hPQ
    (fun x hx ↦ hI (Finset.mem_filter.mp hx).1)
    (fun y hy ↦ hI (Finset.mem_filter.mp hy).1)
    hPne hQne hcardPQ
  have hsumP : ∑ x ∈ P, ε x • x = ∑ x ∈ P, x :=
    Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2, one_zsmul]
  have hsumQ : ∑ y ∈ Q, ε y • y = -∑ y ∈ Q, y := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2, neg_one_zsmul]
  rw [← hPUQ, Finset.sum_union hPQ, hsumP, hsumQ, ← sub_eq_add_neg, sub_ne_zero]
  exact hne

end SignedSumAvoidance

/-! ### Signed-Difference and Modular Difference-Fiber Characterizations of Sidon Sets -/

section SignedDiff

/-- A subset of an additive commutative group is an additive Sidon set if and only if all
nonzero differences of its elements have unique representations. -/
theorem isAddSidon_iff_sub_inj_on_ne {G : Type*} [AddCommGroup G] {S : Set G} :
    IsAddSidon S ↔ ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → ∀ ⦃c⦄, c ∈ S → ∀ ⦃d⦄, d ∈ S →
      a ≠ b → a - b = c - d → a = c ∧ b = d :=
  isAddSidon_iff_sub_eq_sub

/-- A subset `S` of `ℕ` is an additive Sidon set if and only if all nonzero signed integer
differences `(a : ℤ) - b` (`a, b ∈ S`, `a ≠ b`) uniquely determine `(a, b)`. -/
theorem isAddSidon_nat_iff_int_sub {S : Set ℕ} :
    IsAddSidon S ↔ ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → ∀ ⦃c⦄, c ∈ S → ∀ ⦃d⦄, d ∈ S →
      a ≠ b → (a : ℤ) - b = (c : ℤ) - d → a = c ∧ b = d := by
  rw [isAddSidon_iff]
  refine ⟨fun hS a ha b hb c hc d hd hab hsub ↦ ?_, fun h a ha b hb c hc d hd hadd ↦ ?_⟩
  · have hadd : a + d = c + b := by omega
    rcases hS ha hd hc hb hadd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact (hab rfl).elim
  · by_cases hac : a = c
    · subst hac
      exact Or.inl ⟨rfl, by omega⟩
    · have hsub : (a : ℤ) - c = (d : ℤ) - b := by omega
      obtain ⟨rfl, rfl⟩ := h ha hc hd hb hac hsub
      exact Or.inr ⟨rfl, rfl⟩

/-- A subset `S` of `ℕ` is an additive Sidon set if and only if all positive strict differences
`b - a` (`a, b ∈ S`, `a < b`) uniquely determine `(a, b)`. -/
theorem isAddSidon_nat_iff_strict_sub {S : Set ℕ} :
    IsAddSidon S ↔ ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → ∀ ⦃c⦄, c ∈ S → ∀ ⦃d⦄, d ∈ S →
      a < b → c < d → b - a = d - c → a = c ∧ b = d := by
  rw [isAddSidon_iff]
  refine ⟨fun hS a ha b hb c hc d hd hab hcd hsub ↦ ?_, fun h a ha b hb c hc d hd hadd ↦ ?_⟩
  · have hadd : b + c = d + a := by omega
    rcases hS hb hc hd ha hadd with ⟨rfl, rfl⟩ | ⟨hba, _⟩
    · exact ⟨rfl, rfl⟩
    · omega
  · rcases lt_trichotomy a c with hac | rfl | hca
    · have hdb : d < b := by omega
      have hsub : c - a = b - d := by omega
      obtain ⟨rfl, rfl⟩ := h ha hc hd hb hac hdb hsub
      exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, by omega⟩
    · have hbd : b < d := by omega
      have hsub : a - c = d - b := by omega
      obtain ⟨rfl, rfl⟩ := h hc ha hb hd hca hbd hsub
      exact Or.inr ⟨rfl, rfl⟩

end SignedDiff

end Set

namespace Finset

section DiffFibers

/-- For any finite additive Sidon set `A : Finset ℕ` and any nonzero integer `δ ≠ 0`, at most one
ordered pair `(a, b) ∈ A ×ˢ A` satisfies `(a : ℤ) - b = δ`. -/
theorem card_filter_int_sub_le_one_of_isAddSidon {A : Finset ℕ}
    (hA : Set.IsAddSidon (A : Set ℕ)) {δ : ℤ} (hδ : δ ≠ 0) :
    #((A ×ˢ A).filter fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2 = δ) ≤ 1 := by
  refine card_le_one.mpr ?_
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd
  simp only [mem_filter, mem_product] at hab hcd
  have hne : a ≠ b := by
    rintro rfl
    simp only [sub_self] at hab
    exact hδ hab.2.symm
  obtain ⟨rfl, rfl⟩ := (Set.isAddSidon_nat_iff_int_sub.mp hA) hab.1.1 hab.1.2 hcd.1.1 hcd.1.2
    hne (hab.2.trans hcd.2.symm)
  rfl

/-- For any `k ≥ 1`, any additive Sidon subset `S ⊆ Finset.Icc 1 k`, and any nonzero residue
`δ : ZMod k`, at most two ordered pairs `(a, b) ∈ S ×ˢ S` satisfy `(a : ZMod k) - (b : ZMod k) = δ`.
-/
theorem card_filter_zmod_sub_le_two_of_isAddSidon_Icc {k : ℕ} (hk : 1 ≤ k) {S : Finset ℕ}
    (hS_sub : S ⊆ Finset.Icc 1 k) (hS : Set.IsAddSidon (S : Set ℕ)) {δ : ZMod k}
    (hδ : δ ≠ 0) :
    #((S ×ˢ S).filter fun p : ℕ × ℕ ↦ (p.1 : ZMod k) - (p.2 : ZMod k) = δ) ≤ 2 := by
  have : NeZero k := ⟨by omega⟩
  let t : ℕ := δ.val
  have ht_pos : 0 < t := ZMod.val_pos.mpr hδ
  have ht_lt : t < k := ZMod.val_lt δ
  have ht_cast : (t : ZMod k) = δ := ZMod.natCast_zmod_val δ
  let F₁ : Finset (ℕ × ℕ) := (S ×ˢ S).filter fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2 = (t : ℤ)
  let F₂ : Finset (ℕ × ℕ) := (S ×ˢ S).filter fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2 = (t : ℤ) - k
  have hsub : ((S ×ˢ S).filter fun p : ℕ × ℕ ↦ (p.1 : ZMod k) - (p.2 : ZMod k) = δ) ⊆ F₁ ∪ F₂ := by
    rintro ⟨a, b⟩ hab
    simp only [mem_filter, mem_product] at hab
    have ha := mem_Icc.mp (hS_sub hab.1.1)
    have hb := mem_Icc.mp (hS_sub hab.1.2)
    have hmod : (((a : ℤ) - b - t : ℤ) : ZMod k) = 0 := by
      push_cast
      rw [ht_cast, hab.2, sub_self]
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((a : ℤ) - b - t) k).mp hmod
    have hk_pos : (0 : ℤ) < k := by exact_mod_cast hk
    have hlow : -2 * (k : ℤ) < (k : ℤ) * m := by
      have : (1 - (k : ℤ) : ℤ) ≤ (a : ℤ) - b := by omega
      have : (t : ℤ) ≤ k - 1 := by omega
      linarith
    have hhigh : (k : ℤ) * m < (k : ℤ) := by
      have : (a : ℤ) - b ≤ k - 1 := by omega
      have : (1 : ℤ) ≤ t := by omega
      linarith
    have hm_low : -2 < m := by nlinarith
    have hm_high : m < 1 := by nlinarith
    have hm_cases : m = 0 ∨ m = -1 := by omega
    rw [mem_union]
    rcases hm_cases with rfl | rfl
    · exact Or.inl (mem_filter.mpr ⟨mem_product.mpr hab.1, by linarith⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_product.mpr hab.1, by linarith⟩)
  have hF₁ : #F₁ ≤ 1 := card_filter_int_sub_le_one_of_isAddSidon hS (by omega)
  have hF₂ : #F₂ ≤ 1 := card_filter_int_sub_le_one_of_isAddSidon hS (by omega)
  exact (card_le_card hsub).trans ((card_union_le F₁ F₂).trans (by omega))

end DiffFibers

end Finset
