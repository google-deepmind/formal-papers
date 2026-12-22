module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.Algebra.Group.Pointwise.Set.SelfInv
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Eberhard's Symmetric Product-Set Generation Lemma

This module formalizes Eberhard's symmetric product-set generation lemma (Eberhard 2015,
*Bull. Lond. Math. Soc.* 47(5), Lemma 2.1) and its pointwise-power calculus on arbitrary groups
(`open scoped Pointwise`):

1. **Pointwise power calculus for identity-containing symmetric subsets**: monotonicity of `X ^ n`
   when `1 ∈ X` (`Subgroup.pow_mono_of_one_mem`), symmetry of `(X ^ n)⁻¹` when `X⁻¹ = X`
   (`Subgroup.inv_pow_eq_of_inv_eq_self`), exhaustion `(⋃ n : ℕ, X ^ n) = Subgroup.closure X`
   (`Subgroup.iUnion_pow_eq_closure`), and stabilization `(Subgroup.closure X : Set G) = X ^ k`
   from `X ^ (k + 1) ⊆ X ^ k` (`Subgroup.pow_stabilize_eq_closure`).
2. **Eberhard's symmetric product-set generation lemma**: in any finite group `G`, if `1 ∈ X`,
   `X⁻¹ = X`, and `Nat.card G < (r + 1) * Nat.card X`, then
   `(Subgroup.closure X : Set G) = X ^ (3 * r)`
   (`Subgroup.closure_eq_pow_three_mul_of_card_lt`), together with elementwise-inversion,
   `Set.ncard`, `Finset`, bounded-tuple (`List.ofFn` and `Finset.univ.sum`), and `ℝ`/`ℚ`
   floor-ratio specializations (`⌊2 / ε⌋₊`). Every multiplicative theorem is tagged with
   `@[to_additive]` so callers obtain both `(Subgroup.closure X : Set G) = X ^ (3 * r)` and
   `(AddSubgroup.closure X : Set A) = (3 * r) • X` automatically.
3. **Domain-authentic positive and sharpness witnesses**: concrete witnesses on `ZMod 8` with
   `X = {-1, 0, 1}` (demonstrating `(3 * 2 : ℕ) • X = Set.univ` at `r = 2` and sharpness at `r = 1`
   via `(4 : ZMod 8) ∉ (3 : ℕ) • X`) and a non-abelian witness on `DihedralGroup 4` (`D_8`) with
   `|X| = 5`, `r = 1`, `X ^ 3 = Set.univ`, and `¬ IsMulCommutative (DihedralGroup 4)`.

## Main declarations

- **Pointwise power calculus**: `Subgroup.pow_mono_of_one_mem`,
  `AddSubgroup.nsmul_mono_of_zero_mem`, `Subgroup.inv_pow_eq_of_inv_eq_self`,
  `AddSubgroup.neg_nsmul_eq_of_neg_eq_self`, `Subgroup.iUnion_pow_eq_closure`,
  `AddSubgroup.iUnion_nsmul_eq_closure`, `Subgroup.pow_stabilize_eq_closure`,
  `AddSubgroup.nsmul_stabilize_eq_closure`.
- **Eberhard's lemma and specializations**:
  `Subgroup.closure_eq_pow_three_mul_of_card_lt`,
  `AddSubgroup.closure_eq_nsmul_three_mul_of_card_lt`,
  `Subgroup.closure_eq_pow_three_mul_of_forall_inv_mem`,
  `AddSubgroup.closure_eq_nsmul_three_mul_of_forall_neg_mem`,
  `Subgroup.closure_eq_pow_three_mul_of_ncard_lt`,
  `AddSubgroup.closure_eq_nsmul_three_mul_of_ncard_lt`,
  `Subgroup.exists_fin_prod_eq_of_mem_closure`,
  `AddSubgroup.exists_fin_sum_eq_of_mem_closure`,
  `AddSubgroup.exists_fin_univ_sum_eq_of_mem_closure`,
  `Subgroup.index_closure_le_and_closure_eq_pow_of_mul_card_lt`,
  `AddSubgroup.index_closure_le_and_closure_eq_nsmul_of_mul_card_lt`,
  `Subgroup.index_closure_le_and_closure_eq_pow_of_mul_card_lt_rat`,
  `AddSubgroup.index_closure_le_and_closure_eq_nsmul_of_mul_card_lt_rat`,
  `Finset.coe_closure_eq_pow_three_mul`, `Finset.coe_closure_eq_nsmul_three_mul`.
- **Domain-authentic witnesses**:
  `ZMod.zmod_eight_eberhard_witness`,
  `DihedralGroup.dihedralGroup_four_eberhard_witness`.

## References

* Pavel Shumyatsky, Matteo Vannacci, *Commuting and product-zero probability in finite rings*,
  arXiv:2307.12633 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

namespace Subgroup

/-! ### 1. Pointwise Power Calculus for Identity-Containing Symmetric Subsets -/

section PointwisePowerCalculus

variable {G : Type*} [Group G] {X : Set G}

/-- Monotonicity of pointwise set powers when `1 ∈ X`: if `m ≤ n`, then `X ^ m ⊆ X ^ n`. -/
@[to_additive
  /-- Monotonicity of pointwise iterated sumsets when `0 ∈ X`: if `m ≤ n`, then
  `m • X ⊆ n • X`. -/]
theorem pow_mono_of_one_mem (h1 : (1 : G) ∈ X) {m n : ℕ} (hmn : m ≤ n) : X ^ m ⊆ X ^ n :=
  Set.pow_subset_pow_right h1 hmn

/-- Pointwise powers of a symmetric subset (`X⁻¹ = X`) remain symmetric: `(X ^ n)⁻¹ = X ^ n`. -/
@[to_additive
  /-- Pointwise iterated sumsets of a symmetric subset (`-X = X`) remain symmetric:
  `-(n • X) = n • X`. -/]
theorem inv_pow_eq_of_inv_eq_self (hsym : X⁻¹ = X) (n : ℕ) : (X ^ n)⁻¹ = X ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_inv_rev, hsym, ih, pow_mul_comm']

/-- For an identity-containing symmetric subset (`1 ∈ X`, `X⁻¹ = X`), the ascending union of
pointwise powers `⋃ n : ℕ, X ^ n` equals the generated subgroup `(Subgroup.closure X : Set G)`. -/
@[to_additive
  /-- For a zero-containing symmetric subset (`0 ∈ X`, `-X = X`), the ascending union of
  pointwise iterated sumsets `⋃ n : ℕ, n • X` equals the generated additive subgroup
  `(AddSubgroup.closure X : Set G)`. -/]
theorem iUnion_pow_eq_closure (h1 : (1 : G) ∈ X) (hsym : X⁻¹ = X) :
    (⋃ n : ℕ, X ^ n) = (closure X : Set G) := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun _ ↦ pow_subset subset_closure) ?_
  intro x hx
  induction hx using closure_induction with
  | mem y hy => exact Set.mem_iUnion.mpr ⟨1, by simpa using hy⟩
  | one => exact Set.mem_iUnion.mpr ⟨1, by simpa using h1⟩
  | mul a b _ _ iha ihb =>
    rcases Set.mem_iUnion.mp iha with ⟨m, hm⟩
    rcases Set.mem_iUnion.mp ihb with ⟨n, hn⟩
    exact Set.mem_iUnion.mpr ⟨m + n, by rw [pow_add]; exact Set.mul_mem_mul hm hn⟩
  | inv a _ iha =>
    rcases Set.mem_iUnion.mp iha with ⟨m, hm⟩
    refine Set.mem_iUnion.mpr ⟨m, ?_⟩
    rw [← inv_pow_eq_of_inv_eq_self hsym m]
    exact Set.inv_mem_inv.mpr hm

@[to_additive]
private theorem pow_add_subset_pow_of_pow_succ_subset {k : ℕ} (hstab : X ^ (k + 1) ⊆ X ^ k) :
    ∀ d : ℕ, X ^ (k + d) ⊆ X ^ k
  | 0 => by simp
  | d + 1 => by
    calc
      X ^ (k + (d + 1)) = X ^ (k + d) * X := by rw [← add_assoc, pow_succ]
      _ ⊆ X ^ k * X := Set.mul_subset_mul_right (pow_add_subset_pow_of_pow_succ_subset hstab d)
      _ = X ^ (k + 1) := (pow_succ X k).symm
      _ ⊆ X ^ k := hstab

/-- Stabilization criterion for symmetric subsets containing `1`: if `X ^ (k + 1) ⊆ X ^ k`, then
the generated subgroup `(Subgroup.closure X : Set G)` already equals `X ^ k`. -/
@[to_additive
  /-- Stabilization criterion for symmetric subsets containing `0`: if `(k + 1) • X ⊆ k • X`, then
  the generated additive subgroup `(AddSubgroup.closure X : Set G)` already equals `k • X`. -/]
theorem pow_stabilize_eq_closure (h1 : (1 : G) ∈ X) (hsym : X⁻¹ = X) {k : ℕ}
    (hstab : X ^ (k + 1) ⊆ X ^ k) : (closure X : Set G) = X ^ k := by
  rw [← iUnion_pow_eq_closure h1 hsym]
  refine Set.Subset.antisymm ?_ (Set.subset_iUnion (fun n : ℕ ↦ X ^ n) k)
  refine Set.iUnion_subset fun n ↦ ?_
  rcases le_or_gt n k with hnk | hkn
  · exact pow_mono_of_one_mem h1 hnk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn.le
    exact pow_add_subset_pow_of_pow_succ_subset hstab d

end PointwisePowerCalculus

/-! ### 2. Eberhard's Symmetric Product-Set Generation Lemma and Specializations -/

section Eberhard

variable {G : Type*} [Group G]

@[to_additive]
private theorem list_prod_mem_pow {l : List G} {X : Set G} (hl : ∀ x ∈ l, x ∈ X) :
    l.prod ∈ X ^ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact Set.mul_mem_mul (hl a List.mem_cons_self)
      (ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx))

/-- **Eberhard's symmetric product-set generation lemma** (Eberhard 2015): in any finite group `G`,
if `X ⊆ G` contains `1`, satisfies `X⁻¹ = X`, and obeys `Nat.card G < (r + 1) * Nat.card X`, then
`(Subgroup.closure X : Set G) = X ^ (3 * r)`. -/
@[to_additive closure_eq_nsmul_three_mul_of_card_lt
  /-- **Eberhard's symmetric sumset generation lemma** (additive form of Eberhard 2015): in any
  finite additive group `G`, if `X ⊆ G` contains `0`, satisfies `-X = X`, and obeys
  `Nat.card G < (r + 1) * Nat.card X`, then `(AddSubgroup.closure X : Set G) = (3 * r) • X`. -/]
theorem closure_eq_pow_three_mul_of_card_lt [Finite G] {X : Set G} (h1 : (1 : G) ∈ X)
    (hsym : X⁻¹ = X) {r : ℕ} (hr : Nat.card G < (r + 1) * Nat.card X) :
    (closure X : Set G) = X ^ (3 * r) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · exfalso
    have hle : Nat.card X ≤ Nat.card G := by
      rw [Nat.card_coe_set_eq]
      exact X.ncard_le_card
    omega
  · by_contra hne
    have hnot_stab : ¬ X ^ (3 * r + 1) ⊆ X ^ (3 * r) := fun hstab ↦
      hne (pow_stabilize_eq_closure h1 hsym hstab)
    obtain ⟨y, hy_succ, hy_not⟩ := Set.not_subset.mp hnot_stab
    obtain ⟨f, rfl⟩ := Set.mem_pow.mp hy_succ
    let L : List G := List.ofFn fun t : Fin (3 * r + 1) ↦ (f t : G)
    have hL_len : L.length = 3 * r + 1 := by simp [L]
    have hL_mem : ∀ x ∈ L, x ∈ X := by
      intro x hx
      rcases List.mem_ofFn.mp hx with ⟨t, rfl⟩
      exact (f t).property
    let p : Fin (r + 1) → G := fun i ↦ (L.take (3 * i.val)).prod
    have hdisj : Pairwise (Function.onFun Disjoint fun i : Fin (r + 1) ↦ p i • X) := by
      have hlt_disj : ∀ {i j : Fin (r + 1)}, i < j → Disjoint (p i • X) (p j • X) := by
        intro i j hij
        rw [Set.disjoint_left]
        intro z hzi hzj
        rcases Set.mem_smul_set.mp hzi with ⟨u, huX, rfl⟩
        rcases Set.mem_smul_set.mp hzj with ⟨v, hvX, hv_eq⟩
        have hv_mul : p j * v = p i * u := by simpa [smul_eq_mul] using hv_eq
        have hpj : p j = p i * u * v⁻¹ := by
          calc
            p j = p j * v * v⁻¹ := (mul_inv_cancel_right (p j) v).symm
            _ = p i * u * v⁻¹ := by rw [hv_mul]
        have hv_inv : v⁻¹ ∈ X := by
          rw [← hsym]
          exact Set.inv_mem_inv.mpr hvX
        let W : List G := L.take (3 * i.val) ++ [u, v⁻¹] ++ L.drop (3 * j.val)
        have hW_prod : W.prod = L.prod := by
          calc
            W.prod = (L.take (3 * i.val)).prod * (u * (v⁻¹ * 1)) * (L.drop (3 * j.val)).prod := by
              simp [W, List.prod_append, mul_assoc]
            _ = p j * (L.drop (3 * j.val)).prod := by
              simp only [p, hpj, mul_one, mul_assoc]
            _ = (L.take (3 * j.val) ++ L.drop (3 * j.val)).prod := by
              rw [List.prod_append]
            _ = L.prod := by rw [List.take_append_drop]
        have hW_mem : ∀ x ∈ W, x ∈ X := by
          intro x hx
          simp only [W, List.append_assoc, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false] at hx
          rcases hx with htake | (rfl | rfl) | hdrop
          · exact hL_mem x (List.mem_of_mem_take htake)
          · exact huX
          · exact hv_inv
          · exact hL_mem x (List.mem_of_mem_drop hdrop)
        have hij_val : i.val < j.val := hij
        have hj_le : j.val ≤ r := Nat.lt_succ_iff.mp j.isLt
        have hW_len_le : W.length ≤ 3 * r := by
          have htake_len : (L.take (3 * i.val)).length = 3 * i.val := by
            rw [List.length_take, hL_len]
            omega
          have hdrop_len : (L.drop (3 * j.val)).length = 3 * r + 1 - 3 * j.val := by
            rw [List.length_drop, hL_len]
          simp only [W, List.length_append, List.length_cons, List.length_nil, htake_len,
            hdrop_len]
          omega
        have hy_mem_W : L.prod ∈ X ^ W.length := hW_prod ▸ list_prod_mem_pow hW_mem
        exact hy_not (pow_mono_of_one_mem h1 hW_len_le hy_mem_W)
      intro i j hij
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact hlt_disj hlt
      · exact absurd rfl hij
      · exact (hlt_disj hgt).symm
    have hcard_union : (⋃ i : Fin (r + 1), p i • X).ncard = (r + 1) * Nat.card X := by
      rw [Set.ncard_iUnion_of_finite (fun i ↦ Set.toFinite _) hdisj]
      simp [finsum_eq_sum_of_fintype, Set.ncard_smul_set, Nat.card_coe_set_eq]
    have hle_G : (⋃ i : Fin (r + 1), p i • X).ncard ≤ Nat.card G :=
      Set.ncard_le_card _
    omega

/-- Elementwise-inversion form of Eberhard's lemma: if `1 ∈ X`, `∀ x ∈ X, x⁻¹ ∈ X`, and
`Nat.card G < (r + 1) * Nat.card X`, then `(Subgroup.closure X : Set G) = X ^ (3 * r)`. -/
@[to_additive closure_eq_nsmul_three_mul_of_forall_neg_mem
  /-- Elementwise-negation form of Eberhard's lemma: if `0 ∈ X`, `∀ x ∈ X, -x ∈ X`, and
  `Nat.card G < (r + 1) * Nat.card X`, then
  `(AddSubgroup.closure X : Set G) = (3 * r) • X`. -/]
theorem closure_eq_pow_three_mul_of_forall_inv_mem [Finite G] {X : Set G} (h1 : (1 : G) ∈ X)
    (hsym : ∀ x ∈ X, x⁻¹ ∈ X) {r : ℕ} (hr : Nat.card G < (r + 1) * Nat.card X) :
    (closure X : Set G) = X ^ (3 * r) :=
  closure_eq_pow_three_mul_of_card_lt h1
    (isSelfInv_iff.mp (Set.isSelfInv_iff_forall_inv_mem.mpr hsym)) hr

/-- `Set.ncard` form of Eberhard's lemma: if `1 ∈ X`, `X⁻¹ = X`, and
`Nat.card G < (r + 1) * X.ncard`, then `(Subgroup.closure X : Set G) = X ^ (3 * r)`. -/
@[to_additive closure_eq_nsmul_three_mul_of_ncard_lt
  /-- `Set.ncard` form of Eberhard's lemma: if `0 ∈ X`, `-X = X`, and
  `Nat.card G < (r + 1) * X.ncard`, then `(AddSubgroup.closure X : Set G) = (3 * r) • X`. -/]
theorem closure_eq_pow_three_mul_of_ncard_lt [Finite G] {X : Set G} (h1 : (1 : G) ∈ X)
    (hsym : X⁻¹ = X) {r : ℕ} (hr : Nat.card G < (r + 1) * X.ncard) :
    (closure X : Set G) = X ^ (3 * r) :=
  closure_eq_pow_three_mul_of_card_lt h1 hsym (by rwa [Nat.card_coe_set_eq])

/-- Bounded-tuple representation from Eberhard's lemma: under `1 ∈ X`, `X⁻¹ = X`, and
`Nat.card G < (r + 1) * Nat.card X`, every `g ∈ Subgroup.closure X` is the ordered product
`(List.ofFn f).prod` of a tuple `f : Fin (3 * r) → G` with entries in `X`. -/
@[to_additive
  /-- Bounded-tuple representation from Eberhard's lemma: under `0 ∈ X`, `-X = X`, and
  `Nat.card G < (r + 1) * Nat.card X`, every `g ∈ AddSubgroup.closure X` is the ordered sum
  `(List.ofFn f).sum` of a tuple `f : Fin (3 * r) → G` with entries in `X`. -/]
theorem exists_fin_prod_eq_of_mem_closure [Finite G] {X : Set G} (h1 : (1 : G) ∈ X)
    (hsym : X⁻¹ = X) {r : ℕ} (hr : Nat.card G < (r + 1) * Nat.card X)
    {g : G} (hg : g ∈ closure X) :
    ∃ f : Fin (3 * r) → G, (∀ i, f i ∈ X) ∧ (List.ofFn f).prod = g := by
  have hmem : g ∈ X ^ (3 * r) := by
    rw [← closure_eq_pow_three_mul_of_card_lt h1 hsym hr]
    exact hg
  rcases Set.mem_pow.mp hmem with ⟨f, rfl⟩
  exact ⟨fun i ↦ (f i : G), fun i ↦ (f i).property, rfl⟩

/-- Real floor-ratio specialization of Eberhard's lemma: if `1 ∈ X`, `X⁻¹ = X`, `0 < ε`, and
`(ε / 2) * Nat.card G < Nat.card X` in `ℝ`, then for `r = ⌊2 / ε⌋₊` the generated subgroup
`Subgroup.closure X` has index at most `r` in `G` and satisfies
`(Subgroup.closure X : Set G) = X ^ (3 * r)`. -/
@[to_additive index_closure_le_and_closure_eq_nsmul_of_mul_card_lt
  /-- Real floor-ratio specialization of Eberhard's lemma: if `0 ∈ X`, `-X = X`, `0 < ε`, and
  `(ε / 2) * Nat.card G < Nat.card X` in `ℝ`, then for `r = ⌊2 / ε⌋₊` the generated additive
  subgroup `AddSubgroup.closure X` has index at most `r` in `G` and satisfies
  `(AddSubgroup.closure X : Set G) = (3 * r) • X`. -/]
theorem index_closure_le_and_closure_eq_pow_of_mul_card_lt [Finite G] {X : Set G}
    (h1 : (1 : G) ∈ X) (hsym : X⁻¹ = X) {ε : ℝ} (hε : 0 < ε)
    (hX : (ε / 2) * (Nat.card G : ℝ) < (Nat.card X : ℝ)) :
    (closure X).index ≤ ⌊2 / ε⌋₊ ∧ (closure X : Set G) = X ^ (3 * ⌊2 / ε⌋₊) := by
  have hne : X.Nonempty := ⟨1, h1⟩
  have hX_pos_nat : 0 < Nat.card X := by
    rw [Nat.card_coe_set_eq]
    exact hne.ncard_pos
  have hX_pos : 0 < (Nat.card X : ℝ) := by exact_mod_cast hX_pos_nat
  have htwo_div_lt : (2 / ε) < (⌊2 / ε⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (2 / ε)
  have hdiv_lt : (Nat.card G : ℝ) < (2 / ε) * (Nat.card X : ℝ) := by
    have hmul_ε : ε * (Nat.card G : ℝ) < ε * ((2 / ε) * (Nat.card X : ℝ)) := by
      have hcancel : ε * ((2 / ε) * (Nat.card X : ℝ)) = 2 * (Nat.card X : ℝ) := by
        field_simp [hε.ne']
      linarith
    exact lt_of_mul_lt_mul_left hmul_ε hε.le
  have hmul_lt_real : (Nat.card G : ℝ) < ((⌊2 / ε⌋₊ + 1 : ℕ) : ℝ) * (Nat.card X : ℝ) := by
    calc
      (Nat.card G : ℝ) < (2 / ε) * (Nat.card X : ℝ) := hdiv_lt
      _ < ((⌊2 / ε⌋₊ : ℝ) + 1) * (Nat.card X : ℝ) := by gcongr
      _ = ((⌊2 / ε⌋₊ + 1 : ℕ) : ℝ) * (Nat.card X : ℝ) := by push_cast; rfl
  have hr : Nat.card G < (⌊2 / ε⌋₊ + 1) * Nat.card X := by exact_mod_cast hmul_lt_real
  refine ⟨?_, closure_eq_pow_three_mul_of_card_lt h1 hsym hr⟩
  have hX_le_cl : Nat.card X ≤ Nat.card (closure X) := by
    have hsub : X ⊆ (closure X : Set G) := subset_closure
    have hncard : X.ncard ≤ (closure X : Set G).ncard := Set.ncard_le_ncard hsub
    have hcl_card : (closure X : Set G).ncard = Nat.card (closure X) := by
      rw [← Nat.card_coe_set_eq]
      rfl
    rwa [← Nat.card_coe_set_eq, hcl_card] at hncard
  have hlag : Nat.card (closure X) * (closure X).index = Nat.card G :=
    card_mul_index (closure X)
  by_contra hnot
  have hle_idx : ⌊2 / ε⌋₊ + 1 ≤ (closure X).index := by omega
  have hprod_le : (⌊2 / ε⌋₊ + 1) * Nat.card X ≤ Nat.card G := by
    calc
      (⌊2 / ε⌋₊ + 1) * Nat.card X ≤ (⌊2 / ε⌋₊ + 1) * Nat.card (closure X) :=
        Nat.mul_le_mul_left _ hX_le_cl
      _ ≤ (closure X).index * Nat.card (closure X) :=
        Nat.mul_le_mul_right _ hle_idx
      _ = Nat.card (closure X) * (closure X).index := mul_comm _ _
      _ = Nat.card G := hlag
  omega

/-- Rational floor-ratio specialization of Eberhard's lemma: if `1 ∈ X`, `X⁻¹ = X`, `0 < ε`, and
`(ε / 2) * Nat.card G < Nat.card X` in `ℚ`, then for `r = ⌊2 / ε⌋₊` the generated subgroup
`Subgroup.closure X` has index at most `r` in `G` and satisfies
`(Subgroup.closure X : Set G) = X ^ (3 * r)`. -/
@[to_additive index_closure_le_and_closure_eq_nsmul_of_mul_card_lt_rat
  /-- Rational floor-ratio specialization of Eberhard's lemma: if `0 ∈ X`, `-X = X`, `0 < ε`, and
  `(ε / 2) * Nat.card G < Nat.card X` in `ℚ`, then for `r = ⌊2 / ε⌋₊` the generated additive
  subgroup `AddSubgroup.closure X` has index at most `r` in `G` and satisfies
  `(AddSubgroup.closure X : Set G) = (3 * r) • X`. -/]
theorem index_closure_le_and_closure_eq_pow_of_mul_card_lt_rat [Finite G] {X : Set G}
    (h1 : (1 : G) ∈ X) (hsym : X⁻¹ = X) {ε : ℚ} (hε : 0 < ε)
    (hX : (ε / 2) * (Nat.card G : ℚ) < (Nat.card X : ℚ)) :
    (closure X).index ≤ ⌊2 / ε⌋₊ ∧ (closure X : Set G) = X ^ (3 * ⌊2 / ε⌋₊) := by
  have hε_real : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hX_real : ((ε : ℝ) / 2) * (Nat.card G : ℝ) < (Nat.card X : ℝ) := by
    exact_mod_cast hX
  have hfloor : ⌊(2 : ℝ) / (ε : ℝ)⌋₊ = ⌊2 / ε⌋₊ := by
    have hcast : ((2 / ε : ℚ) : ℝ) = (2 : ℝ) / (ε : ℝ) := by push_cast; rfl
    rw [← hcast]
    exact Nat.floor_congr fun n ↦ by exact_mod_cast Iff.rfl
  simpa only [hfloor] using
    index_closure_le_and_closure_eq_pow_of_mul_card_lt h1 hsym hε_real hX_real

end Eberhard

end Subgroup

namespace AddSubgroup

/-- Commutative-group `Finset.univ.sum` bounded-tuple representation from Eberhard's lemma: in any
finite additive commutative group `A`, if `0 ∈ X`, `-X = X`, and
`Nat.card A < (r + 1) * Nat.card X`, then every `a ∈ AddSubgroup.closure X` can be written as
`∑ i : Fin (3 * r), f i` with `∀ i, f i ∈ X`. -/
theorem exists_fin_univ_sum_eq_of_mem_closure {A : Type*} [AddCommGroup A] [Finite A]
    {X : Set A} (h0 : (0 : A) ∈ X) (hsym : -X = X) {r : ℕ}
    (hr : Nat.card A < (r + 1) * Nat.card X) {a : A} (ha : a ∈ closure X) :
    ∃ f : Fin (3 * r) → A, (∀ i, f i ∈ X) ∧ (∑ i : Fin (3 * r), f i) = a := by
  rcases exists_fin_sum_eq_of_mem_closure h0 hsym hr ha with ⟨f, hfX, hsum⟩
  exact ⟨f, hfX, by rwa [Fin.sum_ofFn] at hsum⟩

end AddSubgroup

namespace Finset

/-- `Finset` form of Eberhard's symmetric product-set generation lemma: in a `Fintype` group `G`
with `[DecidableEq G]`, if `1 ∈ A`, `A⁻¹ = A`, and `Fintype.card G < (r + 1) * A.card`, then
`(Subgroup.closure (A : Set G) : Set G) = ↑(A ^ (3 * r))`. -/
@[to_additive coe_closure_eq_nsmul_three_mul
  /-- `Finset` form of Eberhard's symmetric sumset generation lemma: in a `Fintype` additive group
  `G` with `[DecidableEq G]`, if `0 ∈ A`, `-A = A`, and `Fintype.card G < (r + 1) * A.card`, then
  `(AddSubgroup.closure (A : Set G) : Set G) = ↑((3 * r) • A)`. -/]
theorem coe_closure_eq_pow_three_mul {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {A : Finset G} (h1 : (1 : G) ∈ A) (hsym : A⁻¹ = A) {r : ℕ}
    (hr : Fintype.card G < (r + 1) * A.card) :
    (Subgroup.closure (A : Set G) : Set G) = ((A ^ (3 * r) : Finset G) : Set G) := by
  rw [coe_pow]
  have h1_coe : (1 : G) ∈ (A : Set G) := mem_coe.mpr h1
  have hsym_coe : (A : Set G)⁻¹ = (A : Set G) := by
    rw [← coe_inv, hsym]
  have hr_nat : Nat.card G < (r + 1) * Nat.card (A : Set G) := by
    simpa [Nat.card_eq_fintype_card] using hr
  exact Subgroup.closure_eq_pow_three_mul_of_card_lt h1_coe hsym_coe hr_nat

end Finset

/-! ### 3. Domain-Authentic Positive and Sharpness Witnesses -/

namespace ZMod

/-- Positive and sharpness witness on `ZMod 8` for Eberhard's symmetric sumset generation lemma:
for `X = ({-1, 0, 1} : Set (ZMod 8))`, we have `0 ∈ X`, `-X = X`, `AddSubgroup.closure X = ⊤`,
`Nat.card (ZMod 8) < (2 + 1) * Nat.card X` (at `r = 2`), and `(3 * 2 : ℕ) • X = Set.univ`, whereas
at `r = 1` the threshold fails (`(1 + 1) * Nat.card X ≤ Nat.card (ZMod 8)`) and
`(4 : ZMod 8) ∉ (3 : ℕ) • X`, so `(3 * 1 : ℕ) • X ≠ (AddSubgroup.closure X : Set (ZMod 8))`. -/
theorem zmod_eight_eberhard_witness :
    let X : Set (ZMod 8) := {-1, 0, 1}
    (0 : ZMod 8) ∈ X ∧
      -X = X ∧
      AddSubgroup.closure X = ⊤ ∧
      Nat.card (ZMod 8) < (2 + 1) * Nat.card X ∧
      (3 * 2 : ℕ) • X = Set.univ ∧
      (1 + 1) * Nat.card X ≤ Nat.card (ZMod 8) ∧
      (4 : ZMod 8) ∉ (3 : ℕ) • X ∧
      (3 * 1 : ℕ) • X ≠ (AddSubgroup.closure X : Set (ZMod 8)) := by
  let A : Finset (ZMod 8) := {-1, 0, 1}
  let X : Set (ZMod 8) := {-1, 0, 1}
  have hAX : (A : Set (ZMod 8)) = X := by simp [A, X]
  have h0 : (0 : ZMod 8) ∈ X := by simp [X]
  have hsymA : -A = A := by decide
  have hsym : -X = X := by
    rw [← hAX, ← Finset.coe_neg, hsymA]
  have hcl : AddSubgroup.closure X = ⊤ := by
    rw [AddSubgroup.eq_top_iff']
    intro z
    have h1_mem : (1 : ZMod 8) ∈ AddSubgroup.closure X :=
      AddSubgroup.subset_closure (by simp [X])
    have hz : z = z.val • (1 : ZMod 8) := by simp
    rw [hz]
    exact nsmul_mem h1_mem z.val
  have hcardG : Nat.card (ZMod 8) = 8 := Nat.card_zmod 8
  have hcardA : A.card = 3 := by decide
  have hcardX : Nat.card X = 3 := by
    rw [← hAX, Nat.card_coe_set_eq, Set.ncard_coe_finset, hcardA]
  have hr2 : Nat.card (ZMod 8) < (2 + 1) * Nat.card X := by omega
  have hsum6 : (3 * 2 : ℕ) • X = Set.univ := by
    have heq := AddSubgroup.closure_eq_nsmul_three_mul_of_card_lt h0 hsym hr2
    rw [hcl, AddSubgroup.coe_top] at heq
    exact heq.symm
  have hr1_le : (1 + 1) * Nat.card X ≤ Nat.card (ZMod 8) := by omega
  have h4_notA : (4 : ZMod 8) ∉ (3 : ℕ) • A := by decide
  have h4_not : (4 : ZMod 8) ∉ (3 : ℕ) • X := by
    rw [← hAX, ← Finset.coe_nsmul, Finset.mem_coe]
    exact h4_notA
  have hne1 : (3 * 1 : ℕ) • X ≠ (AddSubgroup.closure X : Set (ZMod 8)) := by
    rw [hcl, AddSubgroup.coe_top]
    intro heq
    have hmem : (4 : ZMod 8) ∈ (3 : ℕ) • X := by
      change (4 : ZMod 8) ∈ (3 * 1 : ℕ) • X
      rw [heq]
      trivial
    exact h4_not hmem
  exact ⟨h0, hsym, hcl, hr2, hsum6, hr1_le, h4_not, hne1⟩

end ZMod

namespace DihedralGroup

/-- Non-abelian witness on `DihedralGroup 4` ($D_8$) for Eberhard's symmetric product-set
generation lemma: with `X = {1, r 1, r 3, sr 0, sr 1}` of cardinality `5` (which is not itself a
subgroup of $D_8$ since $5 \nmid 8$), we have `¬ IsMulCommutative (DihedralGroup 4)`, `1 ∈ X`,
`X⁻¹ = X`, `Subgroup.closure X = ⊤`, `Nat.card (DihedralGroup 4) < (1 + 1) * Nat.card X`
(at `r = 1`), and `X ^ 3 = Set.univ`. -/
theorem dihedralGroup_four_eberhard_witness :
    let X : Set (DihedralGroup 4) := {1, r 1, r 3, sr 0, sr 1}
    ¬ IsMulCommutative (DihedralGroup 4) ∧
      (1 : DihedralGroup 4) ∈ X ∧
      X⁻¹ = X ∧
      Nat.card X = 5 ∧
      Subgroup.closure X = ⊤ ∧
      Nat.card (DihedralGroup 4) < (1 + 1) * Nat.card X ∧
      X ^ 3 = Set.univ := by
  let A : Finset (DihedralGroup 4) := {1, r 1, r 3, sr 0, sr 1}
  let X : Set (DihedralGroup 4) := {1, r 1, r 3, sr 0, sr 1}
  have hAX : (A : Set (DihedralGroup 4)) = X := by simp [A, X]
  have hnoncomm : ¬ IsMulCommutative (DihedralGroup 4) :=
    not_commutative (by decide) (by decide)
  have h1 : (1 : DihedralGroup 4) ∈ X := by simp [X]
  have hsymA : A⁻¹ = A := by decide
  have hsym : X⁻¹ = X := by
    rw [← hAX, ← Finset.coe_inv, hsymA]
  have hcardA : A.card = 5 := by decide
  have hcardX : Nat.card X = 5 := by
    rw [← hAX, Nat.card_coe_set_eq, Set.ncard_coe_finset, hcardA]
  have hcardG : Nat.card (DihedralGroup 4) = 8 := nat_card
  have hr1 : Nat.card (DihedralGroup 4) < (1 + 1) * Nat.card X := by omega
  have hcl : Subgroup.closure X = ⊤ := by
    rw [Subgroup.eq_top_iff']
    have hr1_mem : (r 1 : DihedralGroup 4) ∈ Subgroup.closure X :=
      Subgroup.subset_closure (by simp [X])
    have hsr0_mem : (sr 0 : DihedralGroup 4) ∈ Subgroup.closure X :=
      Subgroup.subset_closure (by simp [X])
    rintro (i | i)
    · have hi : (r i : DihedralGroup 4) = (r 1 : DihedralGroup 4) ^ i.val := by
        rw [r_one_pow, ZMod.natCast_zmod_val]
      rw [hi]
      exact pow_mem hr1_mem i.val
    · have hi :
        (sr i : DihedralGroup 4) = (sr 0 : DihedralGroup 4) * (r 1 : DihedralGroup 4) ^ i.val := by
        rw [r_one_pow, sr_mul_r, zero_add, ZMod.natCast_zmod_val]
      rw [hi]
      exact mul_mem hsr0_mem (pow_mem hr1_mem i.val)
  have hpow3 : X ^ 3 = Set.univ := by
    have heq := Subgroup.closure_eq_pow_three_mul_of_card_lt h1 hsym hr1
    rw [hcl, Subgroup.coe_top] at heq
    simpa using heq.symm
  exact ⟨hnoncomm, h1, hsym, hcardX, hcl, hr1, hpow3⟩

end DihedralGroup
