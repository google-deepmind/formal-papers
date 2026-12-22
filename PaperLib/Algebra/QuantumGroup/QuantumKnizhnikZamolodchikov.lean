/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.EllipticDynamicalRMatrix.DYBEScalar

import Mathlib.Tactic

/-!
# Multi-Site Tensor Embeddings and Quantum Knizhnik--Zamolodchikov Zero Curvature

This module develops multi-site tensor leg embeddings `embedLeg` on the $N$-fold tensor space
$K^M \otimes \cdots \otimes K^M$ (indexed by $\mathrm{Fin}\,N \to \mathrm{Fin}\,M$), derives
their basic algebraic laws (`embedLeg_one`, `embedLeg_mul`, `embedLeg_smul`, `embedLeg_swap`,
`embedLeg_comm_disjoint`), and lifts three-fold Yang--Baxter equations from `embed12`, `embed13`,
`embed23` to arbitrary pairwise distinct legs `i, j, k : Fin N` (`embedLeg_ybe_of_embed123`).

On top of this algebra, we define difference-type unitarity (`IsUnitaryR`), the difference-form
Yang--Baxter equation (`SatisfiesDiffYBE`), ordered list and leg products (`orderedProd`,
`legProd`), the homogeneous quantum Knizhnik--Zamolodchikov (qKZ) transport operator
`transportOp`, and the two-chirality (left/right mover) transport operator `chiralTransportOp`.
We prove the general discrete zero-curvature / consistency commutation theorems `transportOp_comm`
and `chiralTransportOp_comm` for arbitrary $N, N_L \in \mathbb{N}$ and site indices
$j, k : \mathrm{Fin}\,N$, along with the two-step invariance corollary for qKZ difference systems
and positive/negative witnesses for `IsUnitaryR` and `SatisfiesDiffYBE`.

## Main declarations

* `QuantumKnizhnikZamolodchikov.embedLeg`, `embedLeg_def`, `embedLeg_apply`, `embedLeg_one`,
  `embedLeg_smul`, `embedLeg_mul`, `embedLeg_swap`, `embedLeg_comm_disjoint`,
  `embedLeg_ybe_of_embed123`: multi-site tensor leg embedding API and Yang--Baxter lifting.
* `QuantumKnizhnikZamolodchikov.IsUnitaryR`, `SatisfiesDiffYBE`, `isUnitaryR_iff`,
  `satisfiesDiffYBE_iff`, `IsUnitaryR.mul_swap`, `IsUnitaryR.swap_mul`,
  `IsUnitaryR.embedLeg_mul_symm`, `IsUnitaryR.embedLeg_symm_mul`,
  `SatisfiesDiffYBE.embedLeg_ybe`: difference-type R-matrix axioms and leg-level consequences.
* `QuantumKnizhnikZamolodchikov.orderedProd`, `orderedProd_def`, `orderedProd_nil`,
  `orderedProd_cons`, `orderedProd_append`, `legStep`, `legStep_def`, `legStep_of_ne`,
  `legStep_self`, `legProd`, `legProd_def`, `legProd_nil`, `legProd_cons`, `legProd_cons_of_ne`,
  `legProd_append`, `legProd_comm_disjoint`, `legProd_ybe_slide`: ordered matrix products along
  site lists.
* `QuantumKnizhnikZamolodchikov.transportOp`, `transportOp_def`, `chiralParams`,
  `chiralParams_def`, `chiralParams_lt`, `chiralParams_ge`, `chiralTransportOp`,
  `chiralTransportOp_def`, `chiralTransportOp_eq_transportOp`, `transportOp_comm`,
  `chiralTransportOp_comm`, `chiralTransportOp_comm_right`, `chiralTransportOp_comm_left`,
  `transportOp_qkz_twoStep`, `transportOp_qkz_consistency`: qKZ transport operators and discrete
  zero-curvature theorems.
* `QuantumKnizhnikZamolodchikov.isUnitaryR_const_flipMatrix`,
  `satisfiesDiffYBE_const_flipMatrix`, `not_isUnitaryR_zero`: positive and negative witnesses.

## References

* Parameshwar R. Pasnoori, *RG Limit Cycles in BKT Flows $\equiv$ Periodic Real-Time Dynamics in
  the Current-Current Perturbed $SU(2)_1$ WZW Model*, arXiv:2609.34248 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open scoped BigOperators Matrix
open EllipticDynamicalRMatrix

namespace QuantumKnizhnikZamolodchikov

/-! ### 1. Multi-site tensor leg embeddings -/

section EmbedLeg

section ZeroEmbed

variable {K : Type*} [Zero K]

/-- Embed a two-site operator `A` on $K^M \otimes K^M$ into sites `(i, j)` of the $N$-site
tensor space $(K^M)^{\otimes N}$ indexed by `Fin N → Fin M`. -/
def embedLeg (M N : ℕ) (i j : Fin N) (_hij : i ≠ j)
    (A : Matrix (Fin M × Fin M) (Fin M × Fin M) K) :
    Matrix (Fin N → Fin M) (Fin N → Fin M) K :=
  Matrix.of fun p q ↦
    if ∀ k : Fin N, k ≠ i → k ≠ j → p k = q k then A (p i, p j) (q i, q j) else 0

theorem embedLeg_def (M N : ℕ) (i j : Fin N) (hij : i ≠ j)
    (A : Matrix (Fin M × Fin M) (Fin M × Fin M) K) :
    embedLeg M N i j hij A =
      Matrix.of fun p q ↦
        if ∀ k : Fin N, k ≠ i → k ≠ j → p k = q k then A (p i, p j) (q i, q j) else 0 := by rfl

@[simp, grind =]
theorem embedLeg_apply (M N : ℕ) (i j : Fin N) (hij : i ≠ j)
    (A : Matrix (Fin M × Fin M) (Fin M × Fin M) K) (p q : Fin N → Fin M) :
    embedLeg M N i j hij A p q =
      if ∀ k : Fin N, k ≠ i → k ≠ j → p k = q k then A (p i, p j) (q i, q j) else 0 := by rfl

/-- Leg reversal `embedLeg M N j i hij.symm A` equals leg-swapping inside sites `(i, j)`. -/
theorem embedLeg_swap (M N : ℕ) {i j : Fin N} (hij : i ≠ j)
    (A : Matrix (Fin M × Fin M) (Fin M × Fin M) K) :
    embedLeg M N j i hij.symm A = embedLeg M N i j hij (swapLeg A) := by
  ext p q
  simp only [embedLeg_apply, swapLeg_apply, Prod.swap_prod_mk]
  have hiff : (∀ k : Fin N, k ≠ j → k ≠ i → p k = q k) ↔
      (∀ k : Fin N, k ≠ i → k ≠ j → p k = q k) :=
    ⟨fun h k hki hkj ↦ h k hkj hki, fun h k hkj hki ↦ h k hki hkj⟩
  simp [hiff]

end ZeroEmbed

section SemiringEmbed

variable {K : Type*} [Semiring K]

private def setPair {M N : ℕ} (p : Fin N → Fin M) (i j : Fin N) (ab : Fin M × Fin M) :
    Fin N → Fin M :=
  fun k ↦ if k = i then ab.1 else if k = j then ab.2 else p k

private lemma setPair_left {M N : ℕ} (p : Fin N → Fin M) {i j : Fin N} (_hij : i ≠ j)
    (ab : Fin M × Fin M) : setPair p i j ab i = ab.1 := by
  simp [setPair]

private lemma setPair_right {M N : ℕ} (p : Fin N → Fin M) {i j : Fin N} (hij : i ≠ j)
    (ab : Fin M × Fin M) : setPair p i j ab j = ab.2 := by
  simp [setPair, hij.symm]

private lemma setPair_other {M N : ℕ} (p : Fin N → Fin M) {i j k : Fin N}
    (hki : k ≠ i) (hkj : k ≠ j) (ab : Fin M × Fin M) : setPair p i j ab k = p k := by
  simp [setPair, hki, hkj]

private def setTriple {M N : ℕ} (p : Fin N → Fin M) (i j k : Fin N)
    (abc : Fin M × Fin M × Fin M) : Fin N → Fin M :=
  fun m ↦ if m = i then abc.1 else if m = j then abc.2.1 else if m = k then abc.2.2 else p m

private lemma setTriple_i {M N : ℕ} (p : Fin N → Fin M) {i j k : Fin N}
    (abc : Fin M × Fin M × Fin M) : setTriple p i j k abc i = abc.1 := by
  simp [setTriple]

private lemma setTriple_j {M N : ℕ} (p : Fin N → Fin M) {i j k : Fin N} (hij : i ≠ j)
    (abc : Fin M × Fin M × Fin M) : setTriple p i j k abc j = abc.2.1 := by
  simp [setTriple, hij.symm]

private lemma setTriple_k {M N : ℕ} (p : Fin N → Fin M) {i j k : Fin N} (hik : i ≠ k)
    (hjk : j ≠ k) (abc : Fin M × Fin M × Fin M) : setTriple p i j k abc k = abc.2.2 := by
  simp [setTriple, hik.symm, hjk.symm]

private lemma setTriple_other {M N : ℕ} (p : Fin N → Fin M) {i j k m : Fin N}
    (hmi : m ≠ i) (hmj : m ≠ j) (hmk : m ≠ k) (abc : Fin M × Fin M × Fin M) :
    setTriple p i j k abc m = p m := by
  simp [setTriple, hmi, hmj, hmk]

@[simp, grind =]
theorem embedLeg_one (M N : ℕ) (i j : Fin N) (hij : i ≠ j) :
    embedLeg M N i j hij (1 : Matrix (Fin M × Fin M) (Fin M × Fin M) K) = 1 := by
  ext p q
  simp only [embedLeg_apply, Matrix.one_apply]
  by_cases hpq : p = q
  · subst hpq; simp
  · simp only [hpq, ↓reduceIte]
    split_ifs with h1 h2
    · exfalso; exact hpq (funext fun k ↦ by
        by_cases hki : k = i
        · subst hki; exact congrArg Prod.fst h2
        · by_cases hkj : k = j
          · subst hkj; exact congrArg Prod.snd h2
          · exact h1 k hki hkj)
    · rfl
    · rfl

@[simp, grind =]
theorem embedLeg_smul (M N : ℕ) (i j : Fin N) (hij : i ≠ j) (c : K)
    (A : Matrix (Fin M × Fin M) (Fin M × Fin M) K) :
    embedLeg M N i j hij (c • A) = c • embedLeg M N i j hij A := by
  ext p q
  simp only [embedLeg_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem embedLeg_mul (M N : ℕ) (i j : Fin N) (hij : i ≠ j)
    (A B : Matrix (Fin M × Fin M) (Fin M × Fin M) K) :
    embedLeg M N i j hij A * embedLeg M N i j hij B = embedLeg M N i j hij (A * B) := by
  ext p q
  simp only [Matrix.mul_apply, embedLeg_apply]
  split_ifs with hpq
  · let S : Finset (Fin N → Fin M) :=
      Finset.univ.filter (fun r ↦ ∀ k : Fin N, k ≠ i → k ≠ j → p k = r k)
    have hsub : (∑ r : Fin N → Fin M,
        (if ∀ k, k ≠ i → k ≠ j → p k = r k then A (p i, p j) (r i, r j) else 0) *
          (if ∀ k, k ≠ i → k ≠ j → r k = q k then B (r i, r j) (q i, q j) else 0)) =
        ∑ r ∈ S,
          (if ∀ k, k ≠ i → k ≠ j → p k = r k then A (p i, p j) (r i, r j) else 0) *
            (if ∀ k, k ≠ i → k ≠ j → r k = q k then B (r i, r j) (q i, q j) else 0) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr ↦ ?_).symm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      split_ifs <;> simp
    rw [hsub]
    refine (Finset.sum_bij'
      (fun ab _ ↦ setPair p i j ab)
      (fun r _ ↦ (r i, r j))
      (fun ab _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hki hkj ↦
        (setPair_other p hki hkj ab).symm⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun ab _ ↦ Prod.ext (setPair_left p hij ab) (setPair_right p hij ab))
      (fun r hr ↦ funext fun k ↦ by
        have hpr := (Finset.mem_filter.mp hr).2
        by_cases hki : k = i
        · subst hki; exact setPair_left p hij _
        · by_cases hkj : k = j
          · subst hkj; exact setPair_right p hij _
          · rw [setPair_other p hki hkj]; exact hpr k hki hkj)
      (fun ab _ ↦ by
        have hp : ∀ k : Fin N, k ≠ i → k ≠ j → p k = setPair p i j ab k := fun k hki hkj ↦
          (setPair_other p hki hkj ab).symm
        have hq : ∀ k : Fin N, k ≠ i → k ≠ j → setPair p i j ab k = q k := fun k hki hkj ↦ by
          rw [setPair_other p hki hkj ab]; exact hpq k hki hkj
        split_ifs
        rw [setPair_left p hij ab, setPair_right p hij ab])).symm
  · refine Finset.sum_eq_zero fun r _ ↦ ?_
    split_ifs with h1 h2
    · exfalso; exact hpq fun k hki hkj ↦ (h1 k hki hkj).trans (h2 k hki hkj)
    · simp
    · simp
    · simp

private def embedTriple {M N : ℕ} (i j k : Fin N)
    (X : Matrix (Fin M × Fin M × Fin M) (Fin M × Fin M × Fin M) K) :
    Matrix (Fin N → Fin M) (Fin N → Fin M) K :=
  Matrix.of fun p q ↦
    if ∀ m : Fin N, m ≠ i → m ≠ j → m ≠ k → p m = q m then
      X (p i, p j, p k) (q i, q j, q k)
    else 0

private lemma embedTriple_mul {M N : ℕ} {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (X Y : Matrix (Fin M × Fin M × Fin M) (Fin M × Fin M × Fin M) K) :
    embedTriple i j k X * embedTriple i j k Y = embedTriple i j k (X * Y) := by
  ext p q
  simp only [embedTriple, Matrix.mul_apply, Matrix.of_apply]
  split_ifs with hpq
  · let S : Finset (Fin N → Fin M) :=
      Finset.univ.filter (fun r ↦ ∀ m : Fin N, m ≠ i → m ≠ j → m ≠ k → p m = r m)
    have hsub : (∑ r : Fin N → Fin M,
        (if ∀ m, m ≠ i → m ≠ j → m ≠ k → p m = r m then
          X (p i, p j, p k) (r i, r j, r k) else 0) *
          (if ∀ m, m ≠ i → m ≠ j → m ≠ k → r m = q m then
            Y (r i, r j, r k) (q i, q j, q k) else 0)) =
        ∑ r ∈ S,
          (if ∀ m, m ≠ i → m ≠ j → m ≠ k → p m = r m then
            X (p i, p j, p k) (r i, r j, r k) else 0) *
            (if ∀ m, m ≠ i → m ≠ j → m ≠ k → r m = q m then
              Y (r i, r j, r k) (q i, q j, q k) else 0) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr ↦ ?_).symm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      split_ifs <;> simp
    rw [hsub]
    refine (Finset.sum_bij'
      (fun abc _ ↦ setTriple p i j k abc)
      (fun r _ ↦ (r i, r j, r k))
      (fun abc _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun m hm1 hm2 hm3 ↦
        (setTriple_other p hm1 hm2 hm3 abc).symm⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun abc _ ↦ Prod.ext (setTriple_i p abc)
        (Prod.ext (setTriple_j p hij abc) (setTriple_k p hik hjk abc)))
      (fun r hr ↦ funext fun m ↦ by
        have hpm := (Finset.mem_filter.mp hr).2
        by_cases hmi : m = i
        · subst hmi; exact setTriple_i p _
        · by_cases hmj : m = j
          · subst hmj; exact setTriple_j p hij _
          · by_cases hmk : m = k
            · subst hmk; exact setTriple_k p hik hjk _
            · rw [setTriple_other p hmi hmj hmk]; exact hpm m hmi hmj hmk)
      (fun abc _ ↦ by
        have hp : ∀ m, m ≠ i → m ≠ j → m ≠ k → p m = setTriple p i j k abc m :=
          fun m hm1 hm2 hm3 ↦ (setTriple_other p hm1 hm2 hm3 abc).symm
        have hq : ∀ m, m ≠ i → m ≠ j → m ≠ k → setTriple p i j k abc m = q m :=
          fun m hm1 hm2 hm3 ↦ by
            rw [setTriple_other p hm1 hm2 hm3 abc]; exact hpq m hm1 hm2 hm3
        split_ifs
        rw [setTriple_i p abc, setTriple_j p hij abc, setTriple_k p hik hjk abc])).symm
  · refine Finset.sum_eq_zero fun r _ ↦ ?_
    split_ifs with h1 h2
    · exfalso; exact hpq fun m hm1 hm2 hm3 ↦ (h1 m hm1 hm2 hm3).trans (h2 m hm1 hm2 hm3)
    · simp
    · simp
    · simp

private lemma embedLeg_eq_embedTriple12 {M N : ℕ} {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (A : Matrix (Fin M × Fin M) (Fin M × Fin M) K) :
    embedLeg M N i j hij A = embedTriple i j k (embed12 A) := by
  ext p q
  simp only [embedLeg_apply, embedTriple, Matrix.of_apply, embed12_apply]
  by_cases h1 : ∀ m : Fin N, m ≠ i → m ≠ j → p m = q m
  · have h2 : ∀ m : Fin N, m ≠ i → m ≠ j → m ≠ k → p m = q m :=
      fun m hm1 hm2 _ ↦ h1 m hm1 hm2
    have h3 : p k = q k := h1 k hik.symm hjk.symm
    simp only [eq_true h1, eq_true h2, eq_true h3, ↓reduceIte]
  · by_cases h2 : ∀ m : Fin N, m ≠ i → m ≠ j → m ≠ k → p m = q m
    · have h3 : p k ≠ q k := fun hk ↦
        h1 fun m hm1 hm2 ↦ if hmk : m = k then hmk ▸ hk else h2 m hm1 hm2 hmk
      simp only [eq_false h1, eq_true h2, eq_false h3, ↓reduceIte]
    · simp only [eq_false h1, eq_false h2, ↓reduceIte]

private lemma embedLeg_eq_embedTriple13 {M N : ℕ} {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (B : Matrix (Fin M × Fin M) (Fin M × Fin M) K) :
    embedLeg M N i k hik B = embedTriple i j k (embed13 B) := by
  ext p q
  simp only [embedLeg_apply, embedTriple, Matrix.of_apply, embed13_apply]
  by_cases h1 : ∀ m : Fin N, m ≠ i → m ≠ k → p m = q m
  · have h2 : ∀ m : Fin N, m ≠ i → m ≠ j → m ≠ k → p m = q m :=
      fun m hm1 _ hm3 ↦ h1 m hm1 hm3
    have h3 : p j = q j := h1 j hij.symm hjk
    simp only [eq_true h1, eq_true h2, eq_true h3, ↓reduceIte]
  · by_cases h2 : ∀ m : Fin N, m ≠ i → m ≠ j → m ≠ k → p m = q m
    · have h3 : p j ≠ q j := fun hj ↦
        h1 fun m hm1 hm3 ↦ if hmj : m = j then hmj ▸ hj else h2 m hm1 hmj hm3
      simp only [eq_false h1, eq_true h2, eq_false h3, ↓reduceIte]
    · simp only [eq_false h1, eq_false h2, ↓reduceIte]

private lemma embedLeg_eq_embedTriple23 {M N : ℕ} {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (C : Matrix (Fin M × Fin M) (Fin M × Fin M) K) :
    embedLeg M N j k hjk C = embedTriple i j k (embed23 C) := by
  ext p q
  simp only [embedLeg_apply, embedTriple, Matrix.of_apply, embed23_apply]
  by_cases h1 : ∀ m : Fin N, m ≠ j → m ≠ k → p m = q m
  · have h2 : ∀ m : Fin N, m ≠ i → m ≠ j → m ≠ k → p m = q m :=
      fun m _ hm2 hm3 ↦ h1 m hm2 hm3
    have h3 : p i = q i := h1 i hij hik
    simp only [eq_true h1, eq_true h2, eq_true h3, ↓reduceIte]
  · by_cases h2 : ∀ m : Fin N, m ≠ i → m ≠ j → m ≠ k → p m = q m
    · have h3 : p i ≠ q i := fun hi ↦
        h1 fun m hm2 hm3 ↦ if hmi : m = i then hmi ▸ hi else h2 m hmi hm2 hm3
      simp only [eq_false h1, eq_true h2, eq_false h3, ↓reduceIte]
    · simp only [eq_false h1, eq_false h2, ↓reduceIte]

/-- Lift a three-fold Yang--Baxter identity from `embed12, embed13, embed23` to arbitrary
pairwise distinct tensor legs `i, j, k : Fin N`. -/
theorem embedLeg_ybe_of_embed123 (M N : ℕ) {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {A B C : Matrix (Fin M × Fin M) (Fin M × Fin M) K}
    (hybe : embed12 A * embed13 B * embed23 C = embed23 C * embed13 B * embed12 A) :
    embedLeg M N i j hij A * embedLeg M N i k hik B * embedLeg M N j k hjk C =
      embedLeg M N j k hjk C * embedLeg M N i k hik B * embedLeg M N i j hij A := by
  rw [embedLeg_eq_embedTriple12 hij hik hjk A,
    embedLeg_eq_embedTriple13 hij hik hjk B,
    embedLeg_eq_embedTriple23 hij hik hjk C,
    embedTriple_mul hij hik hjk, embedTriple_mul hij hik hjk, hybe,
    ← embedTriple_mul hij hik hjk, ← embedTriple_mul hij hik hjk]

end SemiringEmbed

section CommSemiringEmbed

variable {K : Type*} [CommSemiring K]

/-- Disjoint leg embeddings commute when the scalar ring is commutative. -/
theorem embedLeg_comm_disjoint (M N : ℕ) {i₁ j₁ i₂ j₂ : Fin N}
    (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂)
    (hi₁₂ : i₁ ≠ i₂) (hi₁j₂ : i₁ ≠ j₂) (hj₁i₂ : j₁ ≠ i₂) (hj₁₂ : j₁ ≠ j₂)
    (A B : Matrix (Fin M × Fin M) (Fin M × Fin M) K) :
    embedLeg M N i₁ j₁ h₁ A * embedLeg M N i₂ j₂ h₂ B =
      embedLeg M N i₂ j₂ h₂ B * embedLeg M N i₁ j₁ h₁ A := by
  ext p q
  simp only [Matrix.mul_apply, embedLeg_apply]
  let r₀ : Fin N → Fin M := fun k ↦ if k = i₁ ∨ k = j₁ then q k else p k
  let s₀ : Fin N → Fin M := fun k ↦ if k = i₂ ∨ k = j₂ then q k else p k
  by_cases hpq : ∀ k : Fin N, k ≠ i₁ → k ≠ j₁ → k ≠ i₂ → k ≠ j₂ → p k = q k
  · have hlhs : (∑ r : Fin N → Fin M,
        (if ∀ k, k ≠ i₁ → k ≠ j₁ → p k = r k then A (p i₁, p j₁) (r i₁, r j₁) else 0) *
          (if ∀ k, k ≠ i₂ → k ≠ j₂ → r k = q k then B (r i₂, r j₂) (q i₂, q j₂) else 0)) =
        A (p i₁, p j₁) (q i₁, q j₁) * B (p i₂, p j₂) (q i₂, q j₂) := by
      rw [Finset.sum_eq_single r₀]
      · have h1 : ∀ k, k ≠ i₁ → k ≠ j₁ → p k = r₀ k := fun k hki hkj ↦ by
          simp [r₀, hki, hkj]
        have h2 : ∀ k, k ≠ i₂ → k ≠ j₂ → r₀ k = q k := fun k hki hkj ↦ by
          simp only [r₀]
          split_ifs with h
          · rfl
          · push Not at h; exact hpq k h.1 h.2 hki hkj
        split_ifs
        have hr₀i₁ : r₀ i₁ = q i₁ := by simp [r₀]
        have hr₀j₁ : r₀ j₁ = q j₁ := by simp [r₀]
        have hr₀i₂ : r₀ i₂ = p i₂ := by simp [r₀, hi₁₂.symm, hj₁i₂.symm]
        have hr₀j₂ : r₀ j₂ = p j₂ := by simp [r₀, hi₁j₂.symm, hj₁₂.symm]
        rw [hr₀i₁, hr₀j₁, hr₀i₂, hr₀j₂]
      · intro r _ hr
        split_ifs with h1 h2
        · exfalso; exact hr (funext fun k ↦ by
            simp only [r₀]
            split_ifs with h
            · rcases h with hk | hk
              · rw [hk]; exact h2 i₁ hi₁₂ hi₁j₂
              · rw [hk]; exact h2 j₁ hj₁i₂ hj₁₂
            · push Not at h; exact (h1 k h.1 h.2).symm)
        · simp
        · simp
        · simp
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hrhs : (∑ r : Fin N → Fin M,
        (if ∀ k, k ≠ i₂ → k ≠ j₂ → p k = r k then B (p i₂, p j₂) (r i₂, r j₂) else 0) *
          (if ∀ k, k ≠ i₁ → k ≠ j₁ → r k = q k then A (r i₁, r j₁) (q i₁, q j₁) else 0)) =
        B (p i₂, p j₂) (q i₂, q j₂) * A (p i₁, p j₁) (q i₁, q j₁) := by
      rw [Finset.sum_eq_single s₀]
      · have h1 : ∀ k, k ≠ i₂ → k ≠ j₂ → p k = s₀ k := fun k hki hkj ↦ by
          simp [s₀, hki, hkj]
        have h2 : ∀ k, k ≠ i₁ → k ≠ j₁ → s₀ k = q k := fun k hki hkj ↦ by
          simp only [s₀]
          split_ifs with h
          · rfl
          · push Not at h; exact hpq k hki hkj h.1 h.2
        split_ifs
        have hs₀i₂ : s₀ i₂ = q i₂ := by simp [s₀]
        have hs₀j₂ : s₀ j₂ = q j₂ := by simp [s₀]
        have hs₀i₁ : s₀ i₁ = p i₁ := by simp [s₀, hi₁₂, hi₁j₂]
        have hs₀j₁ : s₀ j₁ = p j₁ := by simp [s₀, hj₁i₂, hj₁₂]
        rw [hs₀i₂, hs₀j₂, hs₀i₁, hs₀j₁]
      · intro r _ hr
        split_ifs with h1 h2
        · exfalso; exact hr (funext fun k ↦ by
            simp only [s₀]
            split_ifs with h
            · rcases h with hk | hk
              · rw [hk]; exact h2 i₂ hi₁₂.symm hj₁i₂.symm
              · rw [hk]; exact h2 j₂ hi₁j₂.symm hj₁₂.symm
            · push Not at h; exact (h1 k h.1 h.2).symm)
        · simp
        · simp
        · simp
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hlhs, hrhs, mul_comm]
  · have hlhs : (∑ r : Fin N → Fin M,
        (if ∀ k, k ≠ i₁ → k ≠ j₁ → p k = r k then A (p i₁, p j₁) (r i₁, r j₁) else 0) *
          (if ∀ k, k ≠ i₂ → k ≠ j₂ → r k = q k then B (r i₂, r j₂) (q i₂, q j₂) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      split_ifs with h1 h2
      · exfalso; exact hpq fun k h₁a h₁b h₂a h₂b ↦ (h1 k h₁a h₁b).trans (h2 k h₂a h₂b)
      · simp
      · simp
      · simp
    have hrhs : (∑ r : Fin N → Fin M,
        (if ∀ k, k ≠ i₂ → k ≠ j₂ → p k = r k then B (p i₂, p j₂) (r i₂, r j₂) else 0) *
          (if ∀ k, k ≠ i₁ → k ≠ j₁ → r k = q k then A (r i₁, r j₁) (q i₁, q j₁) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      split_ifs with h1 h2
      · exfalso; exact hpq fun k h₁a h₁b h₂a h₂b ↦ (h1 k h₂a h₂b).trans (h2 k h₁a h₁b)
      · simp
      · simp
      · simp
    rw [hlhs, hrhs]

end CommSemiringEmbed

end EmbedLeg

/-! ### 2. Difference-type $R$-matrix axioms -/

section DiffRMatrix

section UnitaryR

variable {M : ℕ} {T K : Type*} [Neg T] [Semiring K]

/-- Difference-type unitarity of an $R$-matrix $R : T \to \mathrm{End}(K^M \otimes K^M)$:
$R(d)\,R^{(21)}(-d) = I$ for all $d \in T$. -/
def IsUnitaryR (R : T → Matrix (Fin M × Fin M) (Fin M × Fin M) K) : Prop :=
  ∀ d : T, R d * swapLeg (R (-d)) = 1

@[simp, grind =]
theorem isUnitaryR_iff (R : T → Matrix (Fin M × Fin M) (Fin M × Fin M) K) :
    IsUnitaryR R ↔ ∀ d : T, R d * swapLeg (R (-d)) = 1 :=
  Iff.rfl

/-- Right-swapped unitarity relation $R(d)\,R^{(21)}(-d) = I$. -/
theorem IsUnitaryR.mul_swap {R : T → Matrix (Fin M × Fin M) (Fin M × Fin M) K}
    (hR : IsUnitaryR R) (d : T) : R d * swapLeg (R (-d)) = 1 :=
  hR d

/-- Left-swapped unitarity relation $R^{(21)}(d)\,R(-d) = I$, obtained by applying the algebra
automorphism `swapLeg` to $R(d)\,R^{(21)}(-d) = I$. -/
theorem IsUnitaryR.swap_mul {R : T → Matrix (Fin M × Fin M) (Fin M × Fin M) K}
    (hR : IsUnitaryR R) (d : T) : swapLeg (R d) * R (-d) = 1 := by
  have h := congrArg swapLeg (hR.mul_swap d)
  rwa [swapLeg_mul, swapLeg_swapLeg, swapLeg_one] at h

/-- Multi-site unitarity $R_{ij}(d)\,R_{ji}(-d) = I$ on any pair of distinct legs $i \neq j$. -/
theorem IsUnitaryR.embedLeg_mul_symm {R : T → Matrix (Fin M × Fin M) (Fin M × Fin M) K}
    (hR : IsUnitaryR R) (N : ℕ) {i j : Fin N} (hij : i ≠ j) (d : T) :
    embedLeg M N i j hij (R d) * embedLeg M N j i hij.symm (R (-d)) = 1 := by
  rw [embedLeg_swap M N hij (R (-d)), embedLeg_mul, hR.mul_swap d, embedLeg_one]

/-- Reversed multi-site unitarity $R_{ji}(d)\,R_{ij}(-d) = I$ on distinct legs $i \neq j$. -/
theorem IsUnitaryR.embedLeg_symm_mul {R : T → Matrix (Fin M × Fin M) (Fin M × Fin M) K}
    (hR : IsUnitaryR R) (N : ℕ) {i j : Fin N} (hij : i ≠ j) (d : T) :
    embedLeg M N j i hij.symm (R d) * embedLeg M N i j hij (R (-d)) = 1 := by
  rw [embedLeg_swap M N hij (R d), embedLeg_mul, hR.swap_mul d, embedLeg_one]

end UnitaryR

section DiffYBE

variable {M : ℕ} {T K : Type*} [Sub T] [Semiring K]

/-- Difference-form Yang--Baxter equation for $R : T \to \mathrm{End}(K^M \otimes K^M)$:
$R^{(12)}(d_1 - d_2)\,R^{(13)}(d_1)\,R^{(23)}(d_2) =
R^{(23)}(d_2)\,R^{(13)}(d_1)\,R^{(12)}(d_1 - d_2)$. -/
def SatisfiesDiffYBE (R : T → Matrix (Fin M × Fin M) (Fin M × Fin M) K) : Prop :=
  ∀ d₁ d₂ : T,
    embed12 (R (d₁ - d₂)) * embed13 (R d₁) * embed23 (R d₂) =
      embed23 (R d₂) * embed13 (R d₁) * embed12 (R (d₁ - d₂))

@[simp, grind =]
theorem satisfiesDiffYBE_iff (R : T → Matrix (Fin M × Fin M) (Fin M × Fin M) K) :
    SatisfiesDiffYBE R ↔
      ∀ d₁ d₂ : T,
        embed12 (R (d₁ - d₂)) * embed13 (R d₁) * embed23 (R d₂) =
          embed23 (R d₂) * embed13 (R d₁) * embed12 (R (d₁ - d₂)) :=
  Iff.rfl

/-- Lift the difference-form Yang--Baxter equation to arbitrary pairwise distinct legs
`i, j, k : Fin N`. -/
theorem SatisfiesDiffYBE.embedLeg_ybe {R : T → Matrix (Fin M × Fin M) (Fin M × Fin M) K}
    (hR : SatisfiesDiffYBE R) (N : ℕ) {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (d₁ d₂ : T) :
    embedLeg M N i j hij (R (d₁ - d₂)) * embedLeg M N i k hik (R d₁) *
        embedLeg M N j k hjk (R d₂) =
      embedLeg M N j k hjk (R d₂) * embedLeg M N i k hik (R d₁) *
        embedLeg M N i j hij (R (d₁ - d₂)) :=
  embedLeg_ybe_of_embed123 M N hij hik hjk (hR d₁ d₂)

end DiffYBE

end DiffRMatrix

/-! ### 3. Ordered products, qKZ transport operators, and discrete zero-curvature -/

section TransportOps

section OrderedAndLegProd

/-- Ordered left-to-right product of matrices on the $N$-site tensor space
$(K^M)^{\otimes N}$. -/
def orderedProd (M N : ℕ) {K : Type*} [Semiring K]
    (xs : List (Matrix (Fin N → Fin M) (Fin N → Fin M) K)) :
    Matrix (Fin N → Fin M) (Fin N → Fin M) K :=
  xs.prod

theorem orderedProd_def (M N : ℕ) {K : Type*} [Semiring K]
    (xs : List (Matrix (Fin N → Fin M) (Fin N → Fin M) K)) :
    orderedProd M N xs = xs.prod := by
  rfl

@[simp, grind =]
theorem orderedProd_nil (M N : ℕ) {K : Type*} [Semiring K] :
    orderedProd M N ([] : List (Matrix (Fin N → Fin M) (Fin N → Fin M) K)) = 1 := by
  rfl

@[simp, grind =]
theorem orderedProd_cons (M N : ℕ) {K : Type*} [Semiring K]
    (x : Matrix (Fin N → Fin M) (Fin N → Fin M) K)
    (xs : List (Matrix (Fin N → Fin M) (Fin N → Fin M) K)) :
    orderedProd M N (x :: xs) = x * orderedProd M N xs :=
  List.prod_cons

@[simp, grind =]
theorem orderedProd_append (M N : ℕ) {K : Type*} [Semiring K]
    (xs ys : List (Matrix (Fin N → Fin M) (Fin N → Fin M) K)) :
    orderedProd M N (xs ++ ys) = orderedProd M N xs * orderedProd M N ys :=
  List.prod_append

/-- Single two-site factor acting on legs `(i, m)` via `embedLeg` when `i ≠ m` and as `1` when
`i = m`. -/
def legStep (M N : ℕ) {T K : Type*} [Semiring K]
    (R : T → Matrix (Fin M × Fin M) (Fin M × Fin M) K) (i m : Fin N) (d : T) :
    Matrix (Fin N → Fin M) (Fin N → Fin M) K :=
  if h : i ≠ m then embedLeg M N i m h (R d) else 1

theorem legStep_def (M N : ℕ) {T K : Type*} [Semiring K]
    (R : T → Matrix (Fin M × Fin M) (Fin M × Fin M) K) (i m : Fin N) (d : T) :
    legStep M N R i m d = if h : i ≠ m then embedLeg M N i m h (R d) else 1 := by
  rfl

@[simp, grind =]
theorem legStep_of_ne (M N : ℕ) {T K : Type*} [Semiring K]
    (R : T → Matrix (Fin M × Fin M) (Fin M × Fin M) K)
    {i m : Fin N} (him : i ≠ m) (d : T) :
    legStep M N R i m d = embedLeg M N i m him (R d) := by
  simp [legStep_def, him]

@[simp, grind =]
theorem legStep_self (M N : ℕ) {T K : Type*} [Semiring K]
    (R : T → Matrix (Fin M × Fin M) (Fin M × Fin M) K) (i : Fin N) (d : T) :
    legStep M N R i i d = 1 := by
  simp [legStep_def]

/-- Ordered left-to-right product of two-site operators `R(d)` acting with first leg fixed at
site `i` and second leg and spectral argument running over `steps : List (Fin N × T)`. -/
def legProd (M N : ℕ) {T K : Type*} [Semiring K]
    (R : T → Matrix (Fin M × Fin M) (Fin M × Fin M) K)
    (i : Fin N) (steps : List (Fin N × T)) :
    Matrix (Fin N → Fin M) (Fin N → Fin M) K :=
  orderedProd M N (steps.map fun p ↦ legStep M N R i p.1 p.2)

theorem legProd_def (M N : ℕ) {T K : Type*} [Semiring K]
    (R : T → Matrix (Fin M × Fin M) (Fin M × Fin M) K)
    (i : Fin N) (steps : List (Fin N × T)) :
    legProd M N R i steps =
      orderedProd M N (steps.map fun p ↦ legStep M N R i p.1 p.2) := by
  rfl

@[simp, grind =]
theorem legProd_nil (M N : ℕ) {T K : Type*} [Semiring K]
    (R : T → Matrix (Fin M × Fin M) (Fin M × Fin M) K) (i : Fin N) :
    legProd M N R i [] = 1 := by
  rfl

@[simp, grind =]
theorem legProd_cons (M N : ℕ) {T K : Type*} [Semiring K]
    (R : T → Matrix (Fin M × Fin M) (Fin M × Fin M) K)
    (i : Fin N) (p : Fin N × T) (steps : List (Fin N × T)) :
    legProd M N R i (p :: steps) =
      legStep M N R i p.1 p.2 * legProd M N R i steps := by
  simp [legProd_def]

theorem legProd_cons_of_ne (M N : ℕ) {T K : Type*} [Semiring K]
    (R : T → Matrix (Fin M × Fin M) (Fin M × Fin M) K)
    {i m : Fin N} (him : i ≠ m) (d : T) (steps : List (Fin N × T)) :
    legProd M N R i ((m, d) :: steps) =
      embedLeg M N i m him (R d) * legProd M N R i steps := by
  simp [him]

@[simp, grind =]
theorem legProd_append (M N : ℕ) {T K : Type*} [Semiring K]
    (R : T → Matrix (Fin M × Fin M) (Fin M × Fin M) K)
    (i : Fin N) (s₁ s₂ : List (Fin N × T)) :
    legProd M N R i (s₁ ++ s₂) = legProd M N R i s₁ * legProd M N R i s₂ := by
  simp [legProd_def, List.map_append]

private lemma legProd_map_congr {M N : ℕ} {T K : Type*} [Semiring K]
    (R : T → Matrix (Fin M × Fin M) (Fin M × Fin M) K)
    (i : Fin N) (ms : List (Fin N)) {f g : Fin N → T} (hfg : ∀ m ∈ ms, f m = g m) :
    legProd M N R i (ms.map fun m ↦ (m, f m)) =
      legProd M N R i (ms.map fun m ↦ (m, g m)) := by
  congr 1
  exact List.map_congr_left fun m hm ↦ by rw [hfg m hm]

private lemma legStep_comm {M N : ℕ} {T K : Type*} [CommSemiring K]
    (R : T → Matrix (Fin M × Fin M) (Fin M × Fin M) K)
    {i₁ i₂ m₁ m₂ : Fin N} (hi : i₁ ≠ i₂)
    (hm₁i₂ : m₁ ≠ i₂) (hm₂i₁ : m₂ ≠ i₁) (hm₁₂ : m₁ ≠ m₂) (d₁ d₂ : T) :
    legStep M N R i₁ m₁ d₁ * legStep M N R i₂ m₂ d₂ =
      legStep M N R i₂ m₂ d₂ * legStep M N R i₁ m₁ d₁ := by
  by_cases h₁ : i₁ = m₁
  · subst h₁; simp
  · by_cases h₂ : i₂ = m₂
    · subst h₂; simp
    · rw [legStep_of_ne M N R h₁, legStep_of_ne M N R h₂]
      exact embedLeg_comm_disjoint M N h₁ h₂ hi hm₂i₁.symm hm₁i₂ hm₁₂ _ _

private lemma legStep_mul_legProd_comm {M N : ℕ} {T K : Type*} [CommSemiring K]
    (R : T → Matrix (Fin M × Fin M) (Fin M × Fin M) K)
    {i₁ i₂ m₁ : Fin N} (hi : i₁ ≠ i₂) (hm₁i₂ : m₁ ≠ i₂) (d₁ : T)
    {s₂ : List (Fin N × T)} (hs₂ : ∀ p₂ ∈ s₂, p₂.1 ≠ i₁ ∧ m₁ ≠ p₂.1) :
    legStep M N R i₁ m₁ d₁ * legProd M N R i₂ s₂ =
      legProd M N R i₂ s₂ * legStep M N R i₁ m₁ d₁ := by
  induction s₂ with
  | nil => simp
  | cons p₂ s₂' ih =>
    have hp₂ := hs₂ p₂ List.mem_cons_self
    have hs₂' : ∀ q ∈ s₂', q.1 ≠ i₁ ∧ m₁ ≠ q.1 :=
      fun q hq ↦ hs₂ q (List.mem_cons_of_mem p₂ hq)
    calc
      legStep M N R i₁ m₁ d₁ * legProd M N R i₂ (p₂ :: s₂')
        = (legStep M N R i₁ m₁ d₁ * legStep M N R i₂ p₂.1 p₂.2) *
            legProd M N R i₂ s₂' := by
          rw [legProd_cons, Matrix.mul_assoc]
      _ = (legStep M N R i₂ p₂.1 p₂.2 * legStep M N R i₁ m₁ d₁) *
            legProd M N R i₂ s₂' := by
          rw [legStep_comm R hi hm₁i₂ hp₂.1 hp₂.2]
      _ = legStep M N R i₂ p₂.1 p₂.2 *
            (legStep M N R i₁ m₁ d₁ * legProd M N R i₂ s₂') := by
          rw [Matrix.mul_assoc]
      _ = legStep M N R i₂ p₂.1 p₂.2 *
            (legProd M N R i₂ s₂' * legStep M N R i₁ m₁ d₁) := by
          rw [ih hs₂']
      _ = legProd M N R i₂ (p₂ :: s₂') * legStep M N R i₁ m₁ d₁ := by
          rw [legProd_cons, Matrix.mul_assoc]

/-- Ordered leg products on distinct base sites `i₁ ≠ i₂` commute whenever neither product acts
on the other's base site and their second-leg site supports are disjoint. -/
theorem legProd_comm_disjoint {M N : ℕ} {T K : Type*} [CommSemiring K]
    (R : T → Matrix (Fin M × Fin M) (Fin M × Fin M) K)
    {i₁ i₂ : Fin N} (hi : i₁ ≠ i₂) {s₁ s₂ : List (Fin N × T)}
    (hs₁ : ∀ p ∈ s₁, p.1 ≠ i₂) (hs₂ : ∀ p ∈ s₂, p.1 ≠ i₁)
    (hdisj : ∀ p₁ ∈ s₁, ∀ p₂ ∈ s₂, p₁.1 ≠ p₂.1) :
    legProd M N R i₁ s₁ * legProd M N R i₂ s₂ =
      legProd M N R i₂ s₂ * legProd M N R i₁ s₁ := by
  induction s₁ with
  | nil => simp
  | cons p₁ s₁' ih =>
    have hp₁ := hs₁ p₁ List.mem_cons_self
    have hs₁' : ∀ q ∈ s₁', q.1 ≠ i₂ := fun q hq ↦ hs₁ q (List.mem_cons_of_mem p₁ hq)
    have hdisj' : ∀ q₁ ∈ s₁', ∀ q₂ ∈ s₂, q₁.1 ≠ q₂.1 :=
      fun q₁ hq₁ q₂ hq₂ ↦ hdisj q₁ (List.mem_cons_of_mem p₁ hq₁) q₂ hq₂
    have hp₁s₂ : ∀ q₂ ∈ s₂, q₂.1 ≠ i₁ ∧ p₁.1 ≠ q₂.1 :=
      fun q₂ hq₂ ↦ ⟨hs₂ q₂ hq₂, hdisj p₁ List.mem_cons_self q₂ hq₂⟩
    calc
      legProd M N R i₁ (p₁ :: s₁') * legProd M N R i₂ s₂
        = legStep M N R i₁ p₁.1 p₁.2 * (legProd M N R i₁ s₁' * legProd M N R i₂ s₂) := by
          rw [legProd_cons, Matrix.mul_assoc]
      _ = legStep M N R i₁ p₁.1 p₁.2 * (legProd M N R i₂ s₂ * legProd M N R i₁ s₁') := by
          rw [ih hs₁' hdisj']
      _ = (legStep M N R i₁ p₁.1 p₁.2 * legProd M N R i₂ s₂) * legProd M N R i₁ s₁' := by
          rw [Matrix.mul_assoc]
      _ = (legProd M N R i₂ s₂ * legStep M N R i₁ p₁.1 p₁.2) * legProd M N R i₁ s₁' := by
          rw [legStep_mul_legProd_comm R hi hp₁ p₁.2 hp₁s₂]
      _ = legProd M N R i₂ s₂ * legProd M N R i₁ (p₁ :: s₁') := by
          rw [legProd_cons, Matrix.mul_assoc]

/-- Yang--Baxter sliding identity: an operator $R_{jk}(d)$ slides past a pair of ordered leg
products along a duplicate-free site list `ms` disjoint from `{j, k}` whenever
$a_m - b_m = d$ for all $m \in \mathrm{ms}$. -/
theorem legProd_ybe_slide {M N : ℕ} {T K : Type*} [Sub T] [CommSemiring K]
    {R : T → Matrix (Fin M × Fin M) (Fin M × Fin M) K}
    (hR : SatisfiesDiffYBE R) {j k : Fin N} (hjk : j ≠ k)
    {ms : List (Fin N)} (hnodup : ms.Nodup)
    (hms : ∀ m ∈ ms, m ≠ j ∧ m ≠ k)
    (a b : Fin N → T) (d : T) (hab : ∀ m ∈ ms, a m - b m = d) :
    embedLeg M N j k hjk (R d) * legProd M N R j (ms.map fun m ↦ (m, a m)) *
        legProd M N R k (ms.map fun m ↦ (m, b m)) =
      legProd M N R k (ms.map fun m ↦ (m, b m)) *
        legProd M N R j (ms.map fun m ↦ (m, a m)) * embedLeg M N j k hjk (R d) := by
  induction ms with
  | nil => simp
  | cons m ms' ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hm_not_mem, hnodup'⟩
    have hm := hms m List.mem_cons_self
    have hjm : j ≠ m := hm.1.symm
    have hkm : k ≠ m := hm.2.symm
    have hms' : ∀ x ∈ ms', x ≠ j ∧ x ≠ k := fun x hx ↦ hms x (List.mem_cons_of_mem m hx)
    have hab_m : a m - b m = d := hab m List.mem_cons_self
    have hab' : ∀ x ∈ ms', a x - b x = d := fun x hx ↦ hab x (List.mem_cons_of_mem m hx)
    have hcomm1 :
        legProd M N R j (ms'.map fun x ↦ (x, a x)) * embedLeg M N k m hkm (R (b m)) =
          embedLeg M N k m hkm (R (b m)) * legProd M N R j (ms'.map fun x ↦ (x, a x)) := by
      rw [← legStep_of_ne M N R hkm (b m)]
      refine (legStep_mul_legProd_comm R hjk.symm hjm.symm (b m) fun p hp ↦ ?_).symm
      rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
      refine ⟨(hms' x hx).2, fun hmx ↦ hm_not_mem (hmx ▸ hx)⟩
    have hcomm2 :
        embedLeg M N j m hjm (R (a m)) * legProd M N R k (ms'.map fun x ↦ (x, b x)) =
          legProd M N R k (ms'.map fun x ↦ (x, b x)) * embedLeg M N j m hjm (R (a m)) := by
      rw [← legStep_of_ne M N R hjm (a m)]
      refine legStep_mul_legProd_comm R hjk hkm.symm (a m) fun p hp ↦ ?_
      rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
      refine ⟨(hms' x hx).1, fun hmx ↦ hm_not_mem (hmx ▸ hx)⟩
    have hybe := hR.embedLeg_ybe N hjk hjm hkm (a m) (b m)
    rw [hab_m] at hybe
    rw [List.map_cons, List.map_cons, legProd_cons_of_ne M N R hjm,
      legProd_cons_of_ne M N R hkm]
    calc
      embedLeg M N j k hjk (R d) *
            (embedLeg M N j m hjm (R (a m)) * legProd M N R j (ms'.map fun x ↦ (x, a x))) *
          (embedLeg M N k m hkm (R (b m)) * legProd M N R k (ms'.map fun x ↦ (x, b x)))
        = (embedLeg M N j k hjk (R d) * embedLeg M N j m hjm (R (a m))) *
            (legProd M N R j (ms'.map fun x ↦ (x, a x)) * embedLeg M N k m hkm (R (b m))) *
            legProd M N R k (ms'.map fun x ↦ (x, b x)) := by
          simp only [Matrix.mul_assoc]
      _ = (embedLeg M N j k hjk (R d) * embedLeg M N j m hjm (R (a m)) *
              embedLeg M N k m hkm (R (b m))) *
            (legProd M N R j (ms'.map fun x ↦ (x, a x)) *
              legProd M N R k (ms'.map fun x ↦ (x, b x))) := by
          rw [hcomm1]; simp only [Matrix.mul_assoc]
      _ = embedLeg M N k m hkm (R (b m)) * embedLeg M N j m hjm (R (a m)) *
            (embedLeg M N j k hjk (R d) * legProd M N R j (ms'.map fun x ↦ (x, a x)) *
              legProd M N R k (ms'.map fun x ↦ (x, b x))) := by
          rw [hybe]; simp only [Matrix.mul_assoc]
      _ = embedLeg M N k m hkm (R (b m)) * embedLeg M N j m hjm (R (a m)) *
            (legProd M N R k (ms'.map fun x ↦ (x, b x)) *
              legProd M N R j (ms'.map fun x ↦ (x, a x)) * embedLeg M N j k hjk (R d)) := by
          rw [ih hnodup' hms' hab']
      _ = embedLeg M N k m hkm (R (b m)) *
            (embedLeg M N j m hjm (R (a m)) * legProd M N R k (ms'.map fun x ↦ (x, b x))) *
            legProd M N R j (ms'.map fun x ↦ (x, a x)) * embedLeg M N j k hjk (R d) := by
          simp only [Matrix.mul_assoc]
      _ = (embedLeg M N k m hkm (R (b m)) * legProd M N R k (ms'.map fun x ↦ (x, b x))) *
            (embedLeg M N j m hjm (R (a m)) * legProd M N R j (ms'.map fun x ↦ (x, a x))) *
            embedLeg M N j k hjk (R d) := by
          rw [hcomm2]; simp only [Matrix.mul_assoc]

end OrderedAndLegProd

section TransportDefs

/-- Homogeneous quantum Knizhnik--Zamolodchikov (qKZ) transport operator $Z_j(w; \kappa)$ on
$(K^M)^{\otimes N}$:
$Z_j(w; \kappa) = \prod_{m > j}^{\longrightarrow} R_{j, m}(w_m - w_j + \kappa) \cdot
\prod_{m < j}^{\longrightarrow} R_{j, m}(w_m - w_j)$. -/
def transportOp (M N : ℕ) {T K : Type*} [AddCommGroup T] [Semiring K]
    (R : T → Matrix (Fin M × Fin M) (Fin M × Fin M) K)
    (κ : T) (w : Fin N → T) (j : Fin N) :
    Matrix (Fin N → Fin M) (Fin N → Fin M) K :=
  legProd M N R j
      (((List.finRange N).filter (fun m ↦ decide (j < m))).map fun m ↦ (m, w m - w j + κ)) *
    legProd M N R j
      (((List.finRange N).filter (fun m ↦ decide (m < j))).map fun m ↦ (m, w m - w j))

theorem transportOp_def (M N : ℕ) {T K : Type*} [AddCommGroup T] [Semiring K]
    (R : T → Matrix (Fin M × Fin M) (Fin M × Fin M) K)
    (κ : T) (w : Fin N → T) (j : Fin N) :
    transportOp M N R κ w j =
      legProd M N R j
          (((List.finRange N).filter (fun m ↦ decide (j < m))).map
            fun m ↦ (m, w m - w j + κ)) *
        legProd M N R j
          (((List.finRange N).filter (fun m ↦ decide (m < j))).map
            fun m ↦ (m, w m - w j)) := by
  rfl

/-- Combined spectral parameter vector
$(\bar{w}_1, \dots, \bar{w}_{N_L}, w_{N_L+1}, \dots, w_N) \in T^N$ assembling left-mover
parameters `wBar` and right-mover parameters `w`. -/
def chiralParams (N N_L : ℕ) {T : Type*}
    (wBar : Fin N_L → T) (w : Fin (N - N_L) → T) : Fin N → T :=
  fun m ↦ if h : m.val < N_L then wBar ⟨m.val, h⟩ else w ⟨m.val - N_L, by omega⟩

theorem chiralParams_def (N N_L : ℕ) {T : Type*}
    (wBar : Fin N_L → T) (w : Fin (N - N_L) → T) :
    chiralParams N N_L wBar w =
      fun m ↦ if h : m.val < N_L then wBar ⟨m.val, h⟩ else w ⟨m.val - N_L, by omega⟩ := by
  rfl

@[simp, grind =]
theorem chiralParams_lt (N N_L : ℕ) {T : Type*}
    (wBar : Fin N_L → T) (w : Fin (N - N_L) → T) {m : Fin N} (hm : m.val < N_L) :
    chiralParams N N_L wBar w m = wBar ⟨m.val, hm⟩ := by
  simp [chiralParams_def, hm]

@[simp, grind =]
theorem chiralParams_ge (N N_L : ℕ) {T : Type*}
    (wBar : Fin N_L → T) (w : Fin (N - N_L) → T) {m : Fin N} (hm : N_L ≤ m.val) :
    chiralParams N N_L wBar w m = w ⟨m.val - N_L, by omega⟩ := by
  have hnot : ¬ m.val < N_L := Nat.not_lt.mpr hm
  simp [chiralParams_def, hnot]

/-- Two-chirality qKZ transport operator with `N_L` left-mover parameters `wBar` and `N - N_L`
right-mover parameters `w`. -/
def chiralTransportOp (M N N_L : ℕ) {T K : Type*} [AddCommGroup T] [Semiring K]
    (R : T → Matrix (Fin M × Fin M) (Fin M × Fin M) K)
    (κ : T) (wBar : Fin N_L → T) (w : Fin (N - N_L) → T) (j : Fin N) :
    Matrix (Fin N → Fin M) (Fin N → Fin M) K :=
  transportOp M N R κ (chiralParams N N_L wBar w) j

theorem chiralTransportOp_def (M N N_L : ℕ) {T K : Type*} [AddCommGroup T] [Semiring K]
    (R : T → Matrix (Fin M × Fin M) (Fin M × Fin M) K)
    (κ : T) (wBar : Fin N_L → T) (w : Fin (N - N_L) → T) (j : Fin N) :
    chiralTransportOp M N N_L R κ wBar w j =
      transportOp M N R κ (chiralParams N N_L wBar w) j := by
  rfl

/-- Identification of `chiralTransportOp` with `transportOp` on `chiralParams`. -/
theorem chiralTransportOp_eq_transportOp {M N N_L : ℕ} {T K : Type*}
    [AddCommGroup T] [Semiring K]
    (R : T → Matrix (Fin M × Fin M) (Fin M × Fin M) K)
    (κ : T) (wBar : Fin N_L → T) (w : Fin (N - N_L) → T) (j : Fin N) :
    chiralTransportOp M N N_L R κ wBar w j =
      transportOp M N R κ (chiralParams N N_L wBar w) j := by
  rfl

end TransportDefs

section ZeroCurvature

private lemma finRange_pairwise_lt (N : ℕ) : (List.finRange N).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j _ hj hij
  simpa using hij

private lemma pairwise_lt_split {α : Type*} [LinearOrder α] :
    ∀ {l : List α} (_hl : l.Pairwise (· < ·)) {a : α} (_ha : a ∈ l),
      l = l.filter (fun x ↦ decide (x < a)) ++ [a] ++ l.filter (fun x ↦ decide (a < x))
  | [], _, _, ha => (List.not_mem_nil ha).elim
  | x :: xs, hl, a, ha => by
    have hhead : ∀ y ∈ xs, x < y := (List.pairwise_cons.mp hl).1
    have htail : xs.Pairwise (· < ·) := (List.pairwise_cons.mp hl).2
    rcases List.mem_cons.mp ha with rfl | hmem
    · have h1 : xs.filter (fun y ↦ decide (y < a)) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy ↦ by simp [not_lt.mpr (le_of_lt (hhead y hy))]
      have h2 : xs.filter (fun y ↦ decide (a < y)) = xs :=
        List.filter_eq_self.mpr fun y hy ↦ by simp [hhead y hy]
      rw [List.filter_cons_of_neg (by simp), List.filter_cons_of_neg (by simp), h1, h2,
        List.nil_append, List.singleton_append]
    · have hxa : x < a := hhead a hmem
      have ih := pairwise_lt_split htail hmem
      have h1 : (x :: xs).filter (fun y ↦ decide (y < a)) =
          x :: xs.filter (fun y ↦ decide (y < a)) := by simp [hxa]
      have h2 : (x :: xs).filter (fun y ↦ decide (a < y)) =
          xs.filter (fun y ↦ decide (a < y)) := by simp [not_lt.mpr (le_of_lt hxa)]
      rw [h1, h2]
      simpa [List.cons_append] using congrArg (x :: ·) ih

private lemma finRange_filter_gt_split {N : ℕ} {j k : Fin N} (hlt : j < k) :
    (List.finRange N).filter (fun m ↦ decide (j < m)) =
      (List.finRange N).filter (fun m ↦ decide (j < m ∧ m < k)) ++ [k] ++
        (List.finRange N).filter (fun m ↦ decide (k < m)) := by
  have hsplit := congrArg (List.filter fun m : Fin N ↦ decide (j < m))
    (pairwise_lt_split (finRange_pairwise_lt N) (List.mem_finRange k))
  simp only [List.filter_append] at hsplit
  have h1 : ((List.finRange N).filter fun m ↦ decide (m < k)).filter (fun m ↦ decide (j < m)) =
      (List.finRange N).filter (fun m ↦ decide (j < m ∧ m < k)) := by
    rw [List.filter_filter]
    exact List.filter_congr fun m _ ↦ by simp
  have h2 : ([k].filter fun m ↦ decide (j < m)) = [k] := by simp [hlt]
  have h3 : ((List.finRange N).filter fun m ↦ decide (k < m)).filter (fun m ↦ decide (j < m)) =
      (List.finRange N).filter (fun m ↦ decide (k < m)) := by
    refine List.filter_eq_self.mpr fun m hm ↦ ?_
    simp only [List.mem_filter, decide_eq_true_eq] at hm ⊢
    exact lt_trans hlt hm.2
  rwa [h1, h2, h3] at hsplit

private lemma finRange_filter_lt_split {N : ℕ} {j k : Fin N} (hlt : j < k) :
    (List.finRange N).filter (fun m ↦ decide (m < k)) =
      (List.finRange N).filter (fun m ↦ decide (m < j)) ++ [j] ++
        (List.finRange N).filter (fun m ↦ decide (j < m ∧ m < k)) := by
  have hsplit := congrArg (List.filter fun m : Fin N ↦ decide (m < k))
    (pairwise_lt_split (finRange_pairwise_lt N) (List.mem_finRange j))
  simp only [List.filter_append] at hsplit
  have h1 : ((List.finRange N).filter fun m ↦ decide (m < j)).filter (fun m ↦ decide (m < k)) =
      (List.finRange N).filter (fun m ↦ decide (m < j)) := by
    refine List.filter_eq_self.mpr fun m hm ↦ ?_
    simp only [List.mem_filter, decide_eq_true_eq] at hm ⊢
    exact lt_trans hm.2 hlt
  have h2 : ([j].filter fun m ↦ decide (m < k)) = [j] := by simp [hlt]
  have h3 : ((List.finRange N).filter fun m ↦ decide (j < m)).filter (fun m ↦ decide (m < k)) =
      (List.finRange N).filter (fun m ↦ decide (j < m ∧ m < k)) := by
    rw [List.filter_filter]
    exact List.filter_congr fun m _ ↦ by simp [Bool.and_comm]
  rwa [h1, h2, h3] at hsplit

private lemma transportOp_split_gt {M N : ℕ} {T K : Type*} [AddCommGroup T] [CommSemiring K]
    (R : T → Matrix (Fin M × Fin M) (Fin M × Fin M) K)
    (κ : T) (w' : Fin N → T) {j k : Fin N} (hlt : j < k) (hjk : j ≠ k) :
    transportOp M N R κ w' j =
      legProd M N R j (((List.finRange N).filter (fun m ↦ decide (j < m ∧ m < k))).map
          fun m ↦ (m, w' m - w' j + κ)) *
        embedLeg M N j k hjk (R (w' k - w' j + κ)) *
        legProd M N R j
          ((((List.finRange N).filter (fun m ↦ decide (k < m))) ++
            ((List.finRange N).filter (fun m ↦ decide (m < j)))).map fun m ↦
              (m, if j < m then w' m - w' j + κ else w' m - w' j)) := by
  rw [transportOp_def, finRange_filter_gt_split hlt, List.map_append, List.map_append,
    legProd_append, legProd_append, List.map_singleton, legProd_cons_of_ne M N R hjk,
    legProd_nil, mul_one, Matrix.mul_assoc, List.map_append, legProd_append]
  have hU : legProd M N R j (((List.finRange N).filter fun m ↦ decide (k < m)).map
        fun m ↦ (m, w' m - w' j + κ)) =
      legProd M N R j (((List.finRange N).filter fun m ↦ decide (k < m)).map
        fun m ↦ (m, if j < m then w' m - w' j + κ else w' m - w' j)) := by
    refine legProd_map_congr R j _ fun m hm ↦ ?_
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hm
    simp [lt_trans hlt hm]
  have hL : legProd M N R j (((List.finRange N).filter fun m ↦ decide (m < j)).map
        fun m ↦ (m, w' m - w' j)) =
      legProd M N R j (((List.finRange N).filter fun m ↦ decide (m < j)).map
        fun m ↦ (m, if j < m then w' m - w' j + κ else w' m - w' j)) := by
    refine legProd_map_congr R j _ fun m hm ↦ ?_
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hm
    simp [not_lt.mpr (le_of_lt hm)]
  rw [hU, hL]

private lemma transportOp_split_lt {M N : ℕ} {T K : Type*} [AddCommGroup T] [CommSemiring K]
    (R : T → Matrix (Fin M × Fin M) (Fin M × Fin M) K)
    (κ : T) (w' : Fin N → T) {j k : Fin N} (hlt : j < k) (hjk : j ≠ k) :
    transportOp M N R κ w' k =
      legProd M N R k
          ((((List.finRange N).filter (fun m ↦ decide (k < m))) ++
            ((List.finRange N).filter (fun m ↦ decide (m < j)))).map fun m ↦
              (m, if k < m then w' m - w' k + κ else w' m - w' k)) *
        embedLeg M N k j hjk.symm (R (w' j - w' k)) *
        legProd M N R k (((List.finRange N).filter (fun m ↦ decide (j < m ∧ m < k))).map
          fun m ↦ (m, w' m - w' k)) := by
  rw [transportOp_def, finRange_filter_lt_split hlt, List.map_append, List.map_append,
    legProd_append, legProd_append, List.map_singleton, legProd_cons_of_ne M N R hjk.symm,
    legProd_nil, mul_one, List.map_append, legProd_append, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have hU : legProd M N R k (((List.finRange N).filter fun m ↦ decide (k < m)).map
        fun m ↦ (m, w' m - w' k + κ)) =
      legProd M N R k (((List.finRange N).filter fun m ↦ decide (k < m)).map
        fun m ↦ (m, if k < m then w' m - w' k + κ else w' m - w' k)) := by
    refine legProd_map_congr R k _ fun m hm ↦ ?_
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hm
    simp [hm]
  have hL : legProd M N R k (((List.finRange N).filter fun m ↦ decide (m < j)).map
        fun m ↦ (m, w' m - w' k)) =
      legProd M N R k (((List.finRange N).filter fun m ↦ decide (m < j)).map
        fun m ↦ (m, if k < m then w' m - w' k + κ else w' m - w' k)) := by
    refine legProd_map_congr R k _ fun m hm ↦ ?_
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hm
    simp [not_lt.mpr (le_of_lt (lt_trans hm hlt))]
  rw [hU, hL]

private lemma transportOp_comm_lt {M N : ℕ} {T K : Type*} [AddCommGroup T] [CommSemiring K]
    {R : T → Matrix (Fin M × Fin M) (Fin M × Fin M) K}
    (hUnit : IsUnitaryR R) (hYbe : SatisfiesDiffYBE R)
    (κ : T) (w : Fin N → T) {j k : Fin N} (hlt : j < k) :
    transportOp M N R κ (Function.update w k (w k - κ)) j * transportOp M N R κ w k =
      transportOp M N R κ (Function.update w j (w j - κ)) k * transportOp M N R κ w j := by
  classical
  have hjk : j ≠ k := ne_of_lt hlt
  let L : List (Fin N) := (List.finRange N).filter (fun m ↦ decide (m < j))
  let A : List (Fin N) := (List.finRange N).filter (fun m ↦ decide (j < m ∧ m < k))
  let U : List (Fin N) := (List.finRange N).filter (fun m ↦ decide (k < m))
  let a : Fin N → T := fun m ↦ if j < m then w m - w j + κ else w m - w j
  let b : Fin N → T := fun m ↦ if k < m then w m - w k + κ else w m - w k
  have hNodupFR : (List.finRange N).Nodup := (finRange_pairwise_lt N).nodup
  have hANodup : A.Nodup := hNodupFR.filter _
  have hULNodup : (U ++ L).Nodup := by
    refine List.nodup_append.mpr ⟨hNodupFR.filter _, hNodupFR.filter _, fun m hmU n hmL heq ↦ ?_⟩
    subst heq
    simp only [U, L, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hmU hmL
    exact absurd (lt_trans hmU (lt_trans hmL hlt)) (lt_irrefl k)
  have hA_ne : ∀ m ∈ A, m ≠ j ∧ m ≠ k := fun m hm ↦ by
    simp only [A, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hm
    exact ⟨ne_of_gt hm.1, ne_of_lt hm.2⟩
  have hUL_ne : ∀ m ∈ U ++ L, m ≠ j ∧ m ≠ k := fun m hm ↦ by
    rcases List.mem_append.mp hm with hmU | hmL
    · simp only [U, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hmU
      exact ⟨ne_of_gt (lt_trans hlt hmU), ne_of_gt hmU⟩
    · simp only [L, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hmL
      exact ⟨ne_of_lt hmL, ne_of_lt (lt_trans hmL hlt)⟩
  have hA_disj_UL : ∀ m ∈ A, m ∉ U ++ L := fun m hmA hmUL ↦ by
    simp only [A, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hmA
    rcases List.mem_append.mp hmUL with hmU | hmL
    · simp only [U, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hmU
      exact lt_asymm hmA.2 hmU
    · simp only [L, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hmL
      exact lt_asymm hmA.1 hmL
  have h_a_sub_b : ∀ m ∈ U ++ L, a m - b m = w k - w j := fun m hm ↦ by
    rcases List.mem_append.mp hm with hmU | hmL
    · simp only [U, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hmU
      simp only [a, b, hmU, lt_trans hlt hmU, ↓reduceIte]; abel
    · simp only [L, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hmL
      have hmL' : ¬ j < m := not_lt.mpr (le_of_lt hmL)
      have hmL'' : ¬ k < m := not_lt.mpr (le_of_lt (lt_trans hmL hlt))
      simp only [a, b, hmL', hmL'', ↓reduceIte]; abel
  have h_b_sub_a : ∀ m ∈ A, b m - a m = w j - κ - w k := fun m hm ↦ by
    simp only [A, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hm
    simp only [a, b, hm.1, not_lt.mpr (le_of_lt hm.2), ↓reduceIte]; abel
  have hwk_j : Function.update w k (w k - κ) j = w j := Function.update_of_ne hjk _ w
  have hwj_k : Function.update w j (w j - κ) k = w k := Function.update_of_ne hjk.symm _ w
  have hZj_wk : transportOp M N R κ (Function.update w k (w k - κ)) j =
      legProd M N R j (A.map fun m ↦ (m, a m)) * embedLeg M N j k hjk (R (w k - w j)) *
        legProd M N R j ((U ++ L).map fun m ↦ (m, a m)) := by
    rw [transportOp_split_gt R κ (Function.update w k (w k - κ)) hlt hjk,
      Function.update_self, hwk_j]
    have h1 : embedLeg M N j k hjk (R (w k - κ - w j + κ)) =
        embedLeg M N j k hjk (R (w k - w j)) := by congr 2; abel
    have hA : legProd M N R j (A.map fun m ↦ (m, Function.update w k (w k - κ) m - w j + κ)) =
        legProd M N R j (A.map fun m ↦ (m, a m)) :=
      legProd_map_congr R j A fun m hm ↦ by
        have hjm : j < m := by
          simp only [A, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hm
          exact hm.1
        rw [Function.update_of_ne (hA_ne m hm).2]; simp [a, hjm]
    have hUL : legProd M N R j ((U ++ L).map fun m ↦ (m, if j < m then
          Function.update w k (w k - κ) m - w j + κ else
          Function.update w k (w k - κ) m - w j)) =
        legProd M N R j ((U ++ L).map fun m ↦ (m, a m)) :=
      legProd_map_congr R j (U ++ L) fun m hm ↦ by
        rw [Function.update_of_ne (hUL_ne m hm).2]
    rw [h1, hA, hUL]
  have hZk_w : transportOp M N R κ w k =
      legProd M N R k ((U ++ L).map fun m ↦ (m, b m)) *
        embedLeg M N k j hjk.symm (R (-(w k - w j))) *
        legProd M N R k (A.map fun m ↦ (m, b m)) := by
    rw [transportOp_split_lt R κ w hlt hjk]
    have h1 : embedLeg M N k j hjk.symm (R (w j - w k)) =
        embedLeg M N k j hjk.symm (R (-(w k - w j))) := by congr 2; abel
    have hA : legProd M N R k (A.map fun m ↦ (m, w m - w k)) =
        legProd M N R k (A.map fun m ↦ (m, b m)) :=
      legProd_map_congr R k A fun m hm ↦ by
        simp only [A, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hm
        simp [b, not_lt.mpr (le_of_lt hm.2)]
    rw [h1, hA]
  have hZk_wj : transportOp M N R κ (Function.update w j (w j - κ)) k =
      legProd M N R k ((U ++ L).map fun m ↦ (m, b m)) *
        embedLeg M N k j hjk.symm (R (w j - κ - w k)) *
        legProd M N R k (A.map fun m ↦ (m, b m)) := by
    rw [transportOp_split_lt R κ (Function.update w j (w j - κ)) hlt hjk,
      Function.update_self, hwj_k]
    have hUL : legProd M N R k ((U ++ L).map fun m ↦ (m, if k < m then
          Function.update w j (w j - κ) m - w k + κ else
          Function.update w j (w j - κ) m - w k)) =
        legProd M N R k ((U ++ L).map fun m ↦ (m, b m)) :=
      legProd_map_congr R k (U ++ L) fun m hm ↦ by
        rw [Function.update_of_ne (hUL_ne m hm).1]
    have hA : legProd M N R k (A.map fun m ↦ (m, Function.update w j (w j - κ) m - w k)) =
        legProd M N R k (A.map fun m ↦ (m, b m)) :=
      legProd_map_congr R k A fun m hm ↦ by
        simp only [A, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hm
        rw [Function.update_of_ne (ne_of_gt hm.1)]
        simp [b, not_lt.mpr (le_of_lt hm.2)]
    rw [hUL, hA]
  have hZj_w : transportOp M N R κ w j =
      legProd M N R j (A.map fun m ↦ (m, a m)) *
        embedLeg M N j k hjk (R (-(w j - κ - w k))) *
        legProd M N R j ((U ++ L).map fun m ↦ (m, a m)) := by
    rw [transportOp_split_gt R κ w hlt hjk]
    have h1 : embedLeg M N j k hjk (R (w k - w j + κ)) =
        embedLeg M N j k hjk (R (-(w j - κ - w k))) := by congr 2; abel
    have hA : legProd M N R j (A.map fun m ↦ (m, w m - w j + κ)) =
        legProd M N R j (A.map fun m ↦ (m, a m)) :=
      legProd_map_congr R j A fun m hm ↦ by
        simp only [A, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hm
        simp [a, hm.1]
    rw [h1, hA]
  have hslide_UL :
      embedLeg M N j k hjk (R (w k - w j)) *
          legProd M N R j ((U ++ L).map fun m ↦ (m, a m)) *
          legProd M N R k ((U ++ L).map fun m ↦ (m, b m)) =
        legProd M N R k ((U ++ L).map fun m ↦ (m, b m)) *
          legProd M N R j ((U ++ L).map fun m ↦ (m, a m)) *
          embedLeg M N j k hjk (R (w k - w j)) :=
    legProd_ybe_slide hYbe hjk hULNodup hUL_ne a b (w k - w j) h_a_sub_b
  have hslide_A :
      embedLeg M N k j hjk.symm (R (w j - κ - w k)) *
          legProd M N R k (A.map fun m ↦ (m, b m)) *
          legProd M N R j (A.map fun m ↦ (m, a m)) =
        legProd M N R j (A.map fun m ↦ (m, a m)) *
          legProd M N R k (A.map fun m ↦ (m, b m)) *
          embedLeg M N k j hjk.symm (R (w j - κ - w k)) :=
    legProd_ybe_slide hYbe hjk.symm hANodup (fun m hm ↦ (hA_ne m hm).symm)
      b a (w j - κ - w k) h_b_sub_a
  have hcomm_A_UL :
      legProd M N R j (A.map fun m ↦ (m, a m)) *
          legProd M N R k ((U ++ L).map fun m ↦ (m, b m)) =
        legProd M N R k ((U ++ L).map fun m ↦ (m, b m)) *
          legProd M N R j (A.map fun m ↦ (m, a m)) := by
    refine legProd_comm_disjoint R hjk ?_ ?_ fun p₁ hp₁ p₂ hp₂ heq ↦ ?_
    · intro p hp; rcases List.mem_map.mp hp with ⟨m, hm, rfl⟩; exact (hA_ne m hm).2
    · intro p hp; rcases List.mem_map.mp hp with ⟨m, hm, rfl⟩; exact (hUL_ne m hm).1
    · rcases List.mem_map.mp hp₁ with ⟨m₁, hm₁, rfl⟩
      rcases List.mem_map.mp hp₂ with ⟨m₂, hm₂, rfl⟩
      dsimp only at heq; subst heq; exact hA_disj_UL m₁ hm₁ hm₂
  have hcomm_UL_A :
      legProd M N R j ((U ++ L).map fun m ↦ (m, a m)) *
          legProd M N R k (A.map fun m ↦ (m, b m)) =
        legProd M N R k (A.map fun m ↦ (m, b m)) *
          legProd M N R j ((U ++ L).map fun m ↦ (m, a m)) := by
    refine legProd_comm_disjoint R hjk ?_ ?_ fun p₁ hp₁ p₂ hp₂ heq ↦ ?_
    · intro p hp; rcases List.mem_map.mp hp with ⟨m, hm, rfl⟩; exact (hUL_ne m hm).2
    · intro p hp; rcases List.mem_map.mp hp with ⟨m, hm, rfl⟩; exact (hA_ne m hm).1
    · rcases List.mem_map.mp hp₁ with ⟨m₁, hm₁, rfl⟩
      rcases List.mem_map.mp hp₂ with ⟨m₂, hm₂, rfl⟩
      dsimp only at heq; subst heq; exact hA_disj_UL m₁ hm₂ hm₁
  have hmid :
      legProd M N R j (A.map fun m ↦ (m, a m)) * legProd M N R k (A.map fun m ↦ (m, b m)) =
        (embedLeg M N k j hjk.symm (R (w j - κ - w k)) *
            legProd M N R k (A.map fun m ↦ (m, b m)) *
            legProd M N R j (A.map fun m ↦ (m, a m))) *
          embedLeg M N j k hjk (R (-(w j - κ - w k))) := by
    calc
      legProd M N R j (A.map fun m ↦ (m, a m)) * legProd M N R k (A.map fun m ↦ (m, b m))
        = (legProd M N R j (A.map fun m ↦ (m, a m)) * legProd M N R k (A.map fun m ↦ (m, b m))) *
            (embedLeg M N k j hjk.symm (R (w j - κ - w k)) *
              embedLeg M N j k hjk (R (-(w j - κ - w k)))) := by
          rw [hUnit.embedLeg_symm_mul N hjk (w j - κ - w k), Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, ← hslide_A]
  calc
    transportOp M N R κ (Function.update w k (w k - κ)) j * transportOp M N R κ w k
      = legProd M N R j (A.map fun m ↦ (m, a m)) *
          (embedLeg M N j k hjk (R (w k - w j)) *
            legProd M N R j ((U ++ L).map fun m ↦ (m, a m)) *
            legProd M N R k ((U ++ L).map fun m ↦ (m, b m))) *
          embedLeg M N k j hjk.symm (R (-(w k - w j))) *
          legProd M N R k (A.map fun m ↦ (m, b m)) := by
        rw [hZj_wk, hZk_w]; simp only [Matrix.mul_assoc]
    _ = legProd M N R j (A.map fun m ↦ (m, a m)) *
          legProd M N R k ((U ++ L).map fun m ↦ (m, b m)) *
          legProd M N R j ((U ++ L).map fun m ↦ (m, a m)) *
          (embedLeg M N j k hjk (R (w k - w j)) *
            embedLeg M N k j hjk.symm (R (-(w k - w j)))) *
          legProd M N R k (A.map fun m ↦ (m, b m)) := by
        rw [hslide_UL]; simp only [Matrix.mul_assoc]
    _ = (legProd M N R j (A.map fun m ↦ (m, a m)) *
            legProd M N R k ((U ++ L).map fun m ↦ (m, b m))) *
          (legProd M N R j ((U ++ L).map fun m ↦ (m, a m)) *
            legProd M N R k (A.map fun m ↦ (m, b m))) := by
        rw [hUnit.embedLeg_mul_symm N hjk (w k - w j), Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = legProd M N R k ((U ++ L).map fun m ↦ (m, b m)) *
          (legProd M N R j (A.map fun m ↦ (m, a m)) *
            legProd M N R k (A.map fun m ↦ (m, b m))) *
          legProd M N R j ((U ++ L).map fun m ↦ (m, a m)) := by
        rw [hcomm_A_UL, hcomm_UL_A]; simp only [Matrix.mul_assoc]
    _ = transportOp M N R κ (Function.update w j (w j - κ)) k * transportOp M N R κ w j := by
        rw [hmid, hZk_wj, hZj_w]; simp only [Matrix.mul_assoc]

/-- Discrete zero-curvature (qKZ consistency) relation for homogeneous transport operators:
for any distinct sites `j ≠ k`, shifting `k` then applying $Z_j$ agrees with shifting `j` then
applying $Z_k$. -/
theorem transportOp_comm {M N : ℕ} {T K : Type*} [AddCommGroup T] [CommSemiring K]
    {R : T → Matrix (Fin M × Fin M) (Fin M × Fin M) K}
    (hUnit : IsUnitaryR R) (hYbe : SatisfiesDiffYBE R)
    (κ : T) (w : Fin N → T) {j k : Fin N} (hjk : j ≠ k) :
    transportOp M N R κ (Function.update w k (w k - κ)) j * transportOp M N R κ w k =
      transportOp M N R κ (Function.update w j (w j - κ)) k * transportOp M N R κ w j := by
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · exact transportOp_comm_lt hUnit hYbe κ w hlt
  · exact (transportOp_comm_lt hUnit hYbe κ w hgt).symm

private lemma chiralParams_update {N N_L : ℕ} {T : Type*} [Add T]
    (wBar : Fin N_L → T) (w : Fin (N - N_L) → T) (i : Fin N) (δ : T) :
    chiralParams N N_L
        (if hi : i.val < N_L then Function.update wBar ⟨i.val, hi⟩ (wBar ⟨i.val, hi⟩ + δ) else wBar)
        (if hi : N_L ≤ i.val then
          Function.update w ⟨i.val - N_L, by omega⟩ (w ⟨i.val - N_L, by omega⟩ + δ) else w) =
      Function.update (chiralParams N N_L wBar w) i (chiralParams N N_L wBar w i + δ) := by
  ext m
  by_cases hi : i.val < N_L
  · have hni : ¬ N_L ≤ i.val := Nat.not_le.mpr hi
    simp only [hi, ↓reduceDIte, hni]
    by_cases hm : m.val < N_L
    · rw [chiralParams_lt _ _ _ _ hm]
      by_cases hmi : m = i
      · subst hmi; simp [hm]
      · have hne : (⟨m.val, hm⟩ : Fin N_L) ≠ ⟨i.val, hi⟩ := fun h ↦ hmi (Fin.ext (Fin.mk.inj h))
        rw [Function.update_of_ne hne, Function.update_of_ne hmi, chiralParams_lt _ _ _ _ hm]
    · have hm' : N_L ≤ m.val := Nat.not_lt.mp hm
      have hmi : m ≠ i := fun h ↦ hm (h ▸ hi)
      rw [chiralParams_ge _ _ _ _ hm', Function.update_of_ne hmi, chiralParams_ge _ _ _ _ hm']
  · have hi' : N_L ≤ i.val := Nat.not_lt.mp hi
    simp only [hi, ↓reduceDIte, hi']
    by_cases hm : m.val < N_L
    · have hmi : m ≠ i := fun h ↦ hi (h ▸ hm)
      rw [chiralParams_lt _ _ _ _ hm, Function.update_of_ne hmi, chiralParams_lt _ _ _ _ hm]
    · have hm' : N_L ≤ m.val := Nat.not_lt.mp hm
      rw [chiralParams_ge _ _ _ _ hm']
      by_cases hmi : m = i
      · subst hmi; simp [hm']
      · have hne : (⟨m.val - N_L, by omega⟩ : Fin (N - N_L)) ≠ ⟨i.val - N_L, by omega⟩ := fun h ↦
          hmi (Fin.ext (by have hv := Fin.mk.inj h; omega))
        rw [Function.update_of_ne hne, Function.update_of_ne hmi, chiralParams_ge _ _ _ _ hm']

/-- Discrete zero-curvature relation for two-chirality qKZ transport operators across arbitrary
pairs of distinct sites `j ≠ k`. -/
theorem chiralTransportOp_comm {M N N_L : ℕ} {T K : Type*}
    [AddCommGroup T] [CommSemiring K]
    {R : T → Matrix (Fin M × Fin M) (Fin M × Fin M) K}
    (hUnit : IsUnitaryR R) (hYbe : SatisfiesDiffYBE R)
    (κ : T) (wBar : Fin N_L → T) (w : Fin (N - N_L) → T) {j k : Fin N} (hjk : j ≠ k) :
    chiralTransportOp M N N_L R κ
          (if hk : k.val < N_L then Function.update wBar ⟨k.val, hk⟩ (wBar ⟨k.val, hk⟩ -
            κ) else wBar)
          (if hk : N_L ≤ k.val then
            Function.update w ⟨k.val - N_L, by omega⟩ (w ⟨k.val - N_L, by omega⟩ - κ) else w) j *
        chiralTransportOp M N N_L R κ wBar w k =
      chiralTransportOp M N N_L R κ
          (if hj : j.val < N_L then Function.update wBar ⟨j.val, hj⟩ (wBar ⟨j.val, hj⟩ -
            κ) else wBar)
          (if hj : N_L ≤ j.val then
            Function.update w ⟨j.val - N_L, by omega⟩ (w ⟨j.val - N_L, by omega⟩ - κ) else w) k *
        chiralTransportOp M N N_L R κ wBar w j := by
  simp_rw [chiralTransportOp_eq_transportOp, sub_eq_add_neg,
    chiralParams_update wBar w k (-κ), chiralParams_update wBar w j (-κ)]
  simpa only [← sub_eq_add_neg] using
    transportOp_comm hUnit hYbe κ (chiralParams N N_L wBar w) hjk

/-- Discrete zero-curvature relation for right-mover pairs `j, k ≥ N_L` acting only on the
right-mover rapidity vector `w`. -/
theorem chiralTransportOp_comm_right {M N N_L : ℕ} {T K : Type*}
    [AddCommGroup T] [CommSemiring K]
    {R : T → Matrix (Fin M × Fin M) (Fin M × Fin M) K}
    (hUnit : IsUnitaryR R) (hYbe : SatisfiesDiffYBE R)
    (κ : T) (wBar : Fin N_L → T) (w : Fin (N - N_L) → T)
    {j k : Fin N} (hj : N_L ≤ j.val) (hk : N_L ≤ k.val) (hjk : j ≠ k) :
    chiralTransportOp M N N_L R κ wBar
          (Function.update w ⟨k.val - N_L, by omega⟩ (w ⟨k.val - N_L, by omega⟩ - κ)) j *
        chiralTransportOp M N N_L R κ wBar w k =
      chiralTransportOp M N N_L R κ wBar
          (Function.update w ⟨j.val - N_L, by omega⟩ (w ⟨j.val - N_L, by omega⟩ - κ)) k *
        chiralTransportOp M N N_L R κ wBar w j := by
  have h := chiralTransportOp_comm hUnit hYbe κ wBar w hjk
  have hnj : ¬ j.val < N_L := Nat.not_lt.mpr hj
  have hnk : ¬ k.val < N_L := Nat.not_lt.mpr hk
  simpa only [hj, hk, hnj, hnk, ↓reduceDIte] using h

/-- Discrete zero-curvature relation for left-mover pairs `j, k < N_L` with opposite shift sign
`-κ` acting only on the left-mover rapidity vector `wBar`. -/
theorem chiralTransportOp_comm_left {M N N_L : ℕ} {T K : Type*}
    [AddCommGroup T] [CommSemiring K]
    {R : T → Matrix (Fin M × Fin M) (Fin M × Fin M) K}
    (hUnit : IsUnitaryR R) (hYbe : SatisfiesDiffYBE R)
    (κ : T) (wBar : Fin N_L → T) (w : Fin (N - N_L) → T)
    {j k : Fin N} (hj : j.val < N_L) (hk : k.val < N_L) (hjk : j ≠ k) :
    chiralTransportOp M N N_L R (-κ)
          (Function.update wBar ⟨k.val, hk⟩ (wBar ⟨k.val, hk⟩ + κ)) w j *
        chiralTransportOp M N N_L R (-κ) wBar w k =
      chiralTransportOp M N N_L R (-κ)
          (Function.update wBar ⟨j.val, hj⟩ (wBar ⟨j.val, hj⟩ + κ)) w k *
        chiralTransportOp M N N_L R (-κ) wBar w j := by
  have h := chiralTransportOp_comm hUnit hYbe (-κ) wBar w hjk
  have hnj : ¬ N_L ≤ j.val := Nat.not_le.mpr hj
  have hnk : ¬ N_L ≤ k.val := Nat.not_le.mpr hk
  simpa only [hj, hk, hnj, hnk, ↓reduceDIte, sub_neg_eq_add] using h

/-- Two-step evaluation of a solution `f` to the qKZ difference equations along consecutive
shifts at `k` and `j ≠ k`. -/
theorem transportOp_qkz_twoStep {M N : ℕ} {T K : Type*} [AddCommGroup T] [CommSemiring K]
    {R : T → Matrix (Fin M × Fin M) (Fin M × Fin M) K}
    (κ : T) (w : Fin N → T) {j k : Fin N} (hjk : j ≠ k)
    (f : (Fin N → T) → (Fin N → Fin M) → K)
    (hk : f (Function.update w k (w k - κ)) = (transportOp M N R κ w k).mulVec (f w))
    (hj : f (Function.update (Function.update w k (w k - κ)) j
          (Function.update w k (w k - κ) j - κ)) =
        (transportOp M N R κ (Function.update w k (w k - κ)) j).mulVec
          (f (Function.update w k (w k - κ)))) :
    f (Function.update (Function.update w k (w k - κ)) j (w j - κ)) =
      (transportOp M N R κ (Function.update w k (w k - κ)) j *
        transportOp M N R κ w k).mulVec (f w) := by
  rw [Function.update_of_ne hjk] at hj
  rw [hj, hk, Matrix.mulVec_mulVec]

/-- Consistency of the qKZ difference system: if `f` satisfies the single-step qKZ equations at
distinct sites `j ≠ k`, both shift orders produce the same vector at the doubly-shifted
parameter. -/
theorem transportOp_qkz_consistency {M N : ℕ} {T K : Type*} [AddCommGroup T] [CommSemiring K]
    {R : T → Matrix (Fin M × Fin M) (Fin M × Fin M) K}
    (hUnit : IsUnitaryR R) (hYbe : SatisfiesDiffYBE R)
    (κ : T) (w : Fin N → T) {j k : Fin N} (hjk : j ≠ k)
    (f : (Fin N → T) → (Fin N → Fin M) → K)
    (hj : f (Function.update w j (w j - κ)) = (transportOp M N R κ w j).mulVec (f w))
    (hk : f (Function.update w k (w k - κ)) = (transportOp M N R κ w k).mulVec (f w)) :
    (transportOp M N R κ (Function.update w k (w k - κ)) j).mulVec
        (f (Function.update w k (w k - κ))) =
      (transportOp M N R κ (Function.update w j (w j - κ)) k).mulVec
        (f (Function.update w j (w j - κ))) := by
  rw [hk, hj, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    transportOp_comm hUnit hYbe κ w hjk]

end ZeroCurvature

end TransportOps

/-! ### 4. Witnesses -/

section Witnesses

/-- Positive witness: the constant permutation matrix `flipMatrix M` satisfies `IsUnitaryR`
over any commutative semiring `K` and negation type `T`. -/
theorem isUnitaryR_const_flipMatrix (M : ℕ) (T K : Type*) [Neg T] [Semiring K] :
    IsUnitaryR (fun _ : T ↦ (flipMatrix M : Matrix (Fin M × Fin M) (Fin M × Fin M) K)) := by
  intro _
  dsimp only
  rw [swapLeg_eq_flipMatrix_mul_mul_flipMatrix, ← Matrix.mul_assoc, flipMatrix_mul_self,
    Matrix.mul_one, flipMatrix_mul_self]

private lemma embed12_flipMatrix_mul {M : ℕ} {K : Type*} [Semiring K]
    (X : Matrix (Fin M × Fin M × Fin M) (Fin M × Fin M × Fin M) K)
    (a b c : Fin M) (q : Fin M × Fin M × Fin M) :
    (embed12 (flipMatrix M : Matrix (Fin M × Fin M) (Fin M × Fin M) K) * X) (a, b, c) q =
      X (b, a, c) q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (b, a, c)]
  · simp [embed12_apply, flipMatrix_apply]
  · intro r _ hr
    have hzero :
        embed12 (flipMatrix M : Matrix (Fin M × Fin M) (Fin M × Fin M) K) (a, b, c) r = 0 := by
      simp only [embed12_apply, flipMatrix_apply]
      split_ifs with hc hp
      · exfalso
        exact hr (Prod.ext (congrArg Prod.snd hp).symm
          (Prod.ext (congrArg Prod.fst hp).symm hc.symm))
      · rfl
      · rfl
    rw [hzero, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma embed13_flipMatrix_mul {M : ℕ} {K : Type*} [Semiring K]
    (X : Matrix (Fin M × Fin M × Fin M) (Fin M × Fin M × Fin M) K)
    (a b c : Fin M) (q : Fin M × Fin M × Fin M) :
    (embed13 (flipMatrix M : Matrix (Fin M × Fin M) (Fin M × Fin M) K) * X) (a, b, c) q =
      X (c, b, a) q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (c, b, a)]
  · simp [embed13_apply, flipMatrix_apply]
  · intro r _ hr
    have hzero :
        embed13 (flipMatrix M : Matrix (Fin M × Fin M) (Fin M × Fin M) K) (a, b, c) r = 0 := by
      simp only [embed13_apply, flipMatrix_apply]
      split_ifs with hb hp
      · exfalso
        exact hr (Prod.ext (congrArg Prod.snd hp).symm
          (Prod.ext hb.symm (congrArg Prod.fst hp).symm))
      · rfl
      · rfl
    rw [hzero, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma embed23_flipMatrix_mul {M : ℕ} {K : Type*} [Semiring K]
    (X : Matrix (Fin M × Fin M × Fin M) (Fin M × Fin M × Fin M) K)
    (a b c : Fin M) (q : Fin M × Fin M × Fin M) :
    (embed23 (flipMatrix M : Matrix (Fin M × Fin M) (Fin M × Fin M) K) * X) (a, b, c) q =
      X (a, c, b) q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (a, c, b)]
  · simp [embed23_apply, flipMatrix_apply]
  · intro r _ hr
    have hzero :
        embed23 (flipMatrix M : Matrix (Fin M × Fin M) (Fin M × Fin M) K) (a, b, c) r = 0 := by
      simp only [embed23_apply, flipMatrix_apply]
      split_ifs with ha hp
      · exfalso
        exact hr (Prod.ext ha.symm
          (Prod.ext (congrArg Prod.snd hp).symm (congrArg Prod.fst hp).symm))
      · rfl
      · rfl
    rw [hzero, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Positive witness: the constant permutation matrix `flipMatrix M` satisfies
`SatisfiesDiffYBE` over any semiring `K` and subtraction type `T`. -/
theorem satisfiesDiffYBE_const_flipMatrix (M : ℕ) (T K : Type*) [Sub T] [Semiring K] :
    SatisfiesDiffYBE
      (fun _ : T ↦ (flipMatrix M : Matrix (Fin M × Fin M) (Fin M × Fin M) K)) := by
  intro _ _
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  rw [Matrix.mul_assoc, embed12_flipMatrix_mul, embed13_flipMatrix_mul,
    Matrix.mul_assoc, embed23_flipMatrix_mul, embed13_flipMatrix_mul]
  simp only [embed23_apply, embed12_apply, flipMatrix_apply]
  by_cases hcd : c = d
  · by_cases hae : a = f
    · by_cases hbe : b = e
      · simp [hcd, hae, hbe]
      · simp [hcd, hae, hbe]
    · simp [hcd, hae]
  · simp [hcd]

/-- Negative witness: the identically zero matrix violates `IsUnitaryR` whenever `0 < M` and
`K` is nontrivial. -/
theorem not_isUnitaryR_zero (M : ℕ) (T K : Type*) [Neg T] [Nonempty T]
    [Semiring K] [Nontrivial K] (hM : 0 < M) :
    ¬ IsUnitaryR (fun _ : T ↦ (0 : Matrix (Fin M × Fin M) (Fin M × Fin M) K)) := by
  intro h
  obtain ⟨d⟩ := ‹Nonempty T›
  have h1 := congrFun (congrFun (h d) (⟨0, hM⟩, ⟨0, hM⟩)) (⟨0, hM⟩, ⟨0, hM⟩)
  simp at h1

end Witnesses

end QuantumKnizhnikZamolodchikov
