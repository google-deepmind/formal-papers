/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.LinearAlgebra.Matrix.Permanent.Basic

/-!
# Permanent Inequalities for Nonnegative and Totally Nonnegative Matrices

This module develops permanent inequalities on entrywise nonnegative and totally nonnegative square
matrices (`Matrix.IsTotallyNonneg`), proves the failure of the naive permanental Koteljanskii
inequality on `IsTotallyNonneg ∩ PosSemidef`, and formulates the parity-block permanent conjecture
`Matrix.ParityBlockPermanentConjecture` with unconditional proofs for $n \in \{0, 1, 2\}$.

## Main declarations

* **Diagonal and partition permanent bounds** (Lieb, *J. Math. Mech.* **16** (1966), 127–134):
  `Matrix.prod_diag_le_permanent_of_nonneg`, `Matrix.IsTotallyNonneg.prod_diag_le_permanent`,
  `Matrix.permanent_principal_mul_compl_le_of_nonneg`,
  `Matrix.IsTotallyNonneg.permanent_principal_mul_compl_le`,
  `Matrix.prod_permanent_principal_le_permanent_of_nonneg`,
  `Matrix.IsTotallyNonneg.prod_permanent_principal_le_permanent`,
  `Matrix.prod_diag_le_prod_permanent_principal_of_nonneg`,
  `Matrix.IsTotallyNonneg.prod_diag_le_prod_permanent_principal`.
* **Counterexample to naive permanental Koteljanskii on `IsTotallyNonneg ∩ PosSemidef`**
  (Skandera and Soskin, *Electron. J. Combin.* **32**(1) (2025), Paper P1.28,
  DOI `10.37236/13098`):
  `Matrix.exists_isTotallyNonneg_posSemidef_not_koteljanskii_permanent_finThree`.
* **Contiguous-half and parity-slot index sets in `Fin (2 * n)`**:
  `Matrix.firstHalfIndices`, `Matrix.secondHalfIndices`, `Matrix.evenSlotIndices`,
  `Matrix.oddSlotIndices`, with `_def`, `mem_*`, `card_*`, and `compl_*` lemmas.
* **Parity-block permanent conjecture and small-dimension theorems**
  (Skandera and Soskin, *Electron. J. Combin.* **32**(1) (2025), Paper P1.28,
  DOI `10.37236/13098`):
  `Matrix.ParityBlockPermanentConjectureAt`, `Matrix.ParityBlockPermanentConjecture`,
  `Matrix.parityBlockPermanent_zero`, `Matrix.parityBlockPermanent_one`,
  `Matrix.parityBlockPermanent_two_ring`, `Matrix.parityBlockPermanent_two`, and
  `Matrix.exists_nonneg_not_parityBlockPermanent_two`.
-/

public section

namespace Matrix

/-! ### 1. Diagonal and Partition Permanent Inequalities on Nonnegative and TNN Matrices -/

private lemma permanent_nonneg_of_nonneg {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι R} (hA : ∀ i j, 0 ≤ A i j) : 0 ≤ A.permanent :=
  Finset.sum_nonneg fun σ _ ↦ Finset.prod_nonneg fun i _ ↦ hA (σ i) i

private lemma permanent_submatrix_orderEmbOfFin_congr {R : Type*} [CommSemiring R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) {S T : Finset (Fin m)} (h : S = T) :
    (A.submatrix (S.orderEmbOfFin rfl) (S.orderEmbOfFin rfl)).permanent =
      (A.submatrix (T.orderEmbOfFin rfl) (T.orderEmbOfFin rfl)).permanent := by
  subst h; rfl

/-- For any entrywise nonnegative square matrix $A$ over a linearly ordered commutative ring, the
product of the diagonal entries of $A$ is bounded above by the permanent $\mathrm{perm}(A)$. -/
theorem prod_diag_le_permanent_of_nonneg {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι R} (hA : ∀ i j, 0 ≤ A i j) :
    (∏ i : ι, A i i) ≤ A.permanent := by
  rw [Matrix.permanent]
  have hid : (∏ i : ι, A i i) = ∏ i : ι, A ((1 : Equiv.Perm ι) i) i := by simp
  rw [hid]
  exact Finset.single_le_sum (fun σ _ ↦ Finset.prod_nonneg fun i _ ↦ hA (σ i) i)
    (Finset.mem_univ (1 : Equiv.Perm ι))

/-- For any totally nonnegative square matrix $A$ indexed by a finite linearly ordered type, the
product of the diagonal entries of $A$ is bounded above by $\mathrm{perm}(A)$. -/
theorem IsTotallyNonneg.prod_diag_le_permanent {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {ι : Type*} [Fintype ι] [LinearOrder ι]
    {A : Matrix ι ι R} (hA : A.IsTotallyNonneg) :
    (∏ i : ι, A i i) ≤ A.permanent :=
  prod_diag_le_permanent_of_nonneg hA.nonneg

/-- **Complementary submatrix permanent inequality for nonnegative matrices**: for any entrywise
nonnegative $n \times n$ matrix $A$ over a linearly ordered commutative ring and any subset
$I \subseteq \{0, \dots, n - 1\}$, $\mathrm{perm}(A[I, I]) \cdot
\mathrm{perm}(A[I^{\mathrm{c}}, I^{\mathrm{c}}]) \le \mathrm{perm}(A)$. -/
theorem permanent_principal_mul_compl_le_of_nonneg {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : ∀ i j, 0 ≤ A i j) (I : Finset (Fin n)) :
    (A.submatrix (I.orderEmbOfFin rfl) (I.orderEmbOfFin rfl)).permanent *
      (A.submatrix (Iᶜ.orderEmbOfFin rfl) (Iᶜ.orderEmbOfFin rfl)).permanent ≤
      A.permanent := by
  let eI : Fin I.card ≃ {x : Fin n // x ∈ (I : Set (Fin n))} := (I.orderIsoOfFin rfl).toEquiv
  let eIc : Fin Iᶜ.card ≃ {x : Fin n // x ∉ (I : Set (Fin n))} :=
    (Iᶜ.orderIsoOfFin rfl).toEquiv.trans (Equiv.subtypeEquivRight fun x ↦ by simp)
  let e : Fin I.card ⊕ Fin Iᶜ.card ≃ Fin n :=
    (eI.sumCongr eIc).trans (Equiv.Set.sumCompl (I : Set (Fin n)))
  have he_inl : ∀ k : Fin I.card, e (Sum.inl k) = I.orderEmbOfFin rfl k := fun _ ↦ rfl
  have he_inr : ∀ k : Fin Iᶜ.card, e (Sum.inr k) = Iᶜ.orderEmbOfFin rfl k := fun _ ↦ rfl
  let emb : Equiv.Perm (Fin I.card) × Equiv.Perm (Fin Iᶜ.card) → Equiv.Perm (Fin n) :=
    fun p ↦ Equiv.permCongr e (Equiv.Perm.sumCongr p.1 p.2)
  have hemb_inj : Function.Injective emb := by
    intro p q hpq
    have hsum := (Equiv.permCongr e).injective hpq
    apply Prod.ext
    · ext k; exact congr_arg Fin.val (Sum.inl.inj (Equiv.congr_fun hsum (Sum.inl k)))
    · ext k; exact congr_arg Fin.val (Sum.inr.inj (Equiv.congr_fun hsum (Sum.inr k)))
  have hterm : ∀ p : Equiv.Perm (Fin I.card) × Equiv.Perm (Fin Iᶜ.card),
      (∏ k : Fin I.card, A (I.orderEmbOfFin rfl (p.1 k)) (I.orderEmbOfFin rfl k)) *
        (∏ k : Fin Iᶜ.card, A (Iᶜ.orderEmbOfFin rfl (p.2 k)) (Iᶜ.orderEmbOfFin rfl k)) =
      ∏ i : Fin n, A (emb p i) i := by
    intro p
    rw [← e.prod_comp (fun i : Fin n ↦ A (emb p i) i), Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun k _ ↦ ?_
      have h1 : emb p (e (Sum.inl k)) = e (Sum.inl (p.1 k)) := by simp [emb, Equiv.permCongr_apply]
      rw [h1, he_inl, he_inl]
    · refine Finset.prod_congr rfl fun k _ ↦ ?_
      have h2 : emb p (e (Sum.inr k)) = e (Sum.inr (p.2 k)) := by simp [emb, Equiv.permCongr_apply]
      rw [h2, he_inr, he_inr]
  let g : Equiv.Perm (Fin n) → R := fun σ ↦ ∏ i : Fin n, A (σ i) i
  calc
    (A.submatrix (I.orderEmbOfFin rfl) (I.orderEmbOfFin rfl)).permanent *
        (A.submatrix (Iᶜ.orderEmbOfFin rfl) (Iᶜ.orderEmbOfFin rfl)).permanent
      = ∑ p ∈ (Finset.univ : Finset (Equiv.Perm (Fin I.card) × Equiv.Perm (Fin Iᶜ.card))),
          g (emb p) := by
        simp only [Matrix.permanent, Matrix.submatrix_apply, Finset.sum_mul_sum,
          ← Fintype.sum_prod_type']
        exact Finset.sum_congr rfl fun p _ ↦ hterm p
    _ = ∑ σ ∈ Finset.univ.image emb, g σ := (Finset.sum_image fun _ _ _ _ h ↦ hemb_inj h).symm
    _ ≤ ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), g σ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun σ _ _ ↦ Finset.prod_nonneg fun i _ ↦ hA (σ i) i
    _ = A.permanent := rfl

/-- **Lieb's complementary permanent lower bound for totally nonnegative matrices** (Lieb,
*J. Math. Mech.* **16** (1966), 127–134): for any totally nonnegative $n \times n$ matrix $A$ and
subset $I \subseteq \{0, \dots, n - 1\}$, $\mathrm{perm}(A[I, I]) \cdot
\mathrm{perm}(A[I^{\mathrm{c}}, I^{\mathrm{c}}]) \le \mathrm{perm}(A)$. -/
theorem IsTotallyNonneg.permanent_principal_mul_compl_le {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsTotallyNonneg) (I : Finset (Fin n)) :
    (A.submatrix (I.orderEmbOfFin rfl) (I.orderEmbOfFin rfl)).permanent *
      (A.submatrix (Iᶜ.orderEmbOfFin rfl) (Iᶜ.orderEmbOfFin rfl)).permanent ≤
      A.permanent :=
  permanent_principal_mul_compl_le_of_nonneg hA.nonneg I

private lemma permanent_submatrix_filter_orderEmbOfFin {R : Type*} [CommSemiring R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) {S U : Finset (Fin n)} (hUS : U ⊆ S) :
    let J : Finset (Fin S.card) := Finset.univ.filter fun u ↦ S.orderEmbOfFin rfl u ∈ U
    ((A.submatrix (S.orderEmbOfFin rfl) (S.orderEmbOfFin rfl)).submatrix
      (J.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)).permanent =
    (A.submatrix (U.orderEmbOfFin rfl) (U.orderEmbOfFin rfl)).permanent := by
  intro J
  have hcard : J.card = U.card := Finset.card_bij (fun u _ ↦ S.orderEmbOfFin rfl u)
    (fun _ hu ↦ (Finset.mem_filter.mp hu).2)
    (fun _ _ _ _ h ↦ (S.orderEmbOfFin rfl).injective h)
    fun x hx ↦ by
      have hxS : x ∈ Set.range (S.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hUS hx
      rcases hxS with ⟨u, rfl⟩
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hx⟩, rfl⟩
  let e : Fin J.card ≃ Fin U.card := finCongr hcard
  have hf : (fun k : Fin U.card ↦ S.orderEmbOfFin rfl (J.orderEmbOfFin rfl (e.symm k))) =
      U.orderEmbOfFin rfl :=
    Finset.orderEmbOfFin_unique rfl
      (fun k ↦ (Finset.mem_filter.mp (J.orderEmbOfFin_mem rfl (e.symm k))).2)
      ((S.orderEmbOfFin rfl).strictMono.comp
        ((J.orderEmbOfFin rfl).strictMono.comp (Fin.cast_strictMono hcard.symm)))
  have hsub : (A.submatrix (S.orderEmbOfFin rfl) (S.orderEmbOfFin rfl)).submatrix
      (J.orderEmbOfFin rfl) (J.orderEmbOfFin rfl) =
      (A.submatrix (U.orderEmbOfFin rfl) (U.orderEmbOfFin rfl)).submatrix e e := by
    ext u v
    have hu := congr_fun hf (e u); have hv := congr_fun hf (e v)
    simp only [Equiv.symm_apply_apply] at hu hv
    simp [Matrix.submatrix_apply, hu, hv]
  rw [hsub, Matrix.permanent_submatrix_equiv]

private lemma permanent_submatrix_univ_orderEmbOfFin {R : Type*} [CommSemiring R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    (A.submatrix ((Finset.univ : Finset (Fin n)).orderEmbOfFin rfl)
      ((Finset.univ : Finset (Fin n)).orderEmbOfFin rfl)).permanent = A.permanent := by
  let e : Fin (Finset.univ : Finset (Fin n)).card ≃ Fin n := finCongr (Finset.card_fin n)
  have hf : (e : Fin (Finset.univ : Finset (Fin n)).card → Fin n) =
      (Finset.univ : Finset (Fin n)).orderEmbOfFin rfl :=
    Finset.orderEmbOfFin_unique rfl (fun _ ↦ Finset.mem_univ _)
      (Fin.cast_strictMono (Finset.card_fin n))
  rw [← hf, Matrix.permanent_submatrix_equiv]

private lemma prod_permanent_principal_le_submatrix_of_nonneg {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] {n r : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : ∀ i j, 0 ≤ A i j) :
    ∀ (S : Finset (Fin n)) {I : Fin r → Finset (Fin n)},
      (Pairwise fun a b ↦ Disjoint (I a) (I b)) → Finset.univ.biUnion I = S →
      (∏ k : Fin r, (A.submatrix ((I k).orderEmbOfFin rfl) ((I k).orderEmbOfFin rfl)).permanent) ≤
        (A.submatrix (S.orderEmbOfFin rfl) (S.orderEmbOfFin rfl)).permanent := by
  induction r with
  | zero =>
    intro S I _ hS
    have hS_empty : S = ∅ := by rw [← hS]; simp
    subst hS_empty
    have : IsEmpty (Fin (∅ : Finset (Fin n)).card) := by rw [Finset.card_empty]; infer_instance
    simp [Matrix.permanent_isEmpty]
  | succ r ih =>
    intro S I hdisj hS
    let T : Finset (Fin n) := Finset.univ.biUnion fun j : Fin r ↦ I j.succ
    have hIH := ih T (fun a b hab ↦ hdisj ((Fin.succ_injective r).ne hab)) rfl
    have hI0_T_union : I 0 ∪ T = S := by
      ext x; rw [← hS]
      simp only [T, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
      refine ⟨fun h ↦ h.elim (⟨0, ·⟩) fun ⟨j, hj⟩ ↦ ⟨j.succ, hj⟩, fun ⟨k, hk⟩ ↦ ?_⟩
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
      · exact Or.inl hk
      · exact Or.inr ⟨j, hk⟩
    have hI0_T_disj : Disjoint (I 0) T := by
      rw [Finset.disjoint_biUnion_right]
      exact fun j _ ↦ hdisj (Fin.succ_ne_zero j).symm
    let B := A.submatrix (S.orderEmbOfFin rfl) (S.orderEmbOfFin rfl)
    let J : Finset (Fin S.card) := Finset.univ.filter fun u ↦ S.orderEmbOfFin rfl u ∈ I 0
    have hJc : Jᶜ = Finset.univ.filter fun u ↦ S.orderEmbOfFin rfl u ∈ T := by
      ext u
      have huS : S.orderEmbOfFin rfl u ∈ I 0 ∪ T := hI0_T_union.symm ▸ S.orderEmbOfFin_mem rfl u
      simp only [J, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hn ↦ (Finset.mem_union.mp huS).resolve_left hn,
        fun huT hu0 ↦ Finset.disjoint_left.mp hI0_T_disj hu0 huT⟩
    have hBJ : (B.submatrix (J.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)).permanent =
        (A.submatrix ((I 0).orderEmbOfFin rfl) ((I 0).orderEmbOfFin rfl)).permanent :=
      permanent_submatrix_filter_orderEmbOfFin A (hI0_T_union ▸ Finset.subset_union_left)
    have hBJc : (B.submatrix (Jᶜ.orderEmbOfFin rfl) (Jᶜ.orderEmbOfFin rfl)).permanent =
        (A.submatrix (T.orderEmbOfFin rfl) (T.orderEmbOfFin rfl)).permanent := by
      rw [permanent_submatrix_orderEmbOfFin_congr B hJc]
      exact permanent_submatrix_filter_orderEmbOfFin A (hI0_T_union ▸ Finset.subset_union_right)
    rw [Fin.prod_univ_succ]
    calc
      (A.submatrix ((I 0).orderEmbOfFin rfl) ((I 0).orderEmbOfFin rfl)).permanent *
          ∏ j : Fin r,
            (A.submatrix ((I j.succ).orderEmbOfFin rfl) ((I j.succ).orderEmbOfFin rfl)).permanent
        ≤ (A.submatrix ((I 0).orderEmbOfFin rfl) ((I 0).orderEmbOfFin rfl)).permanent *
            (A.submatrix (T.orderEmbOfFin rfl) (T.orderEmbOfFin rfl)).permanent :=
          mul_le_mul_of_nonneg_left hIH (permanent_nonneg_of_nonneg fun _ _ ↦ hA _ _)
      _ = (B.submatrix (J.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)).permanent *
            (B.submatrix (Jᶜ.orderEmbOfFin rfl) (Jᶜ.orderEmbOfFin rfl)).permanent := by
          rw [hBJ, hBJc]
      _ ≤ B.permanent := permanent_principal_mul_compl_le_of_nonneg (fun _ _ ↦ hA _ _) J

/-- **Partition permanent inequality for nonnegative matrices**: for any entrywise nonnegative
$n \times n$ matrix $A$ over a linearly ordered commutative ring and any pairwise disjoint
partition $\{0, \dots, n - 1\} = \bigsqcup_{k=0}^{r-1} I_k$,
$\prod_{k=0}^{r-1} \mathrm{perm}(A[I_k, I_k]) \le \mathrm{perm}(A)$. -/
theorem prod_permanent_principal_le_permanent_of_nonneg {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {n r : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : ∀ i j, 0 ≤ A i j) {I : Fin r → Finset (Fin n)}
    (hdisj : Pairwise fun a b ↦ Disjoint (I a) (I b))
    (huniv : Finset.univ.biUnion I = Finset.univ) :
    (∏ k : Fin r,
      (A.submatrix ((I k).orderEmbOfFin rfl) ((I k).orderEmbOfFin rfl)).permanent) ≤
      A.permanent :=
  (prod_permanent_principal_le_submatrix_of_nonneg hA Finset.univ hdisj huniv).trans_eq
    (permanent_submatrix_univ_orderEmbOfFin A)

/-- **Partition permanent inequality for totally nonnegative matrices**: for any totally
nonnegative $n \times n$ matrix $A$ and pairwise disjoint partition
$\{0, \dots, n - 1\} = \bigsqcup_{k=0}^{r-1} I_k$,
$\prod_{k=0}^{r-1} \mathrm{perm}(A[I_k, I_k]) \le \mathrm{perm}(A)$. -/
theorem IsTotallyNonneg.prod_permanent_principal_le_permanent {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] {n r : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTotallyNonneg) {I : Fin r → Finset (Fin n)}
    (hdisj : Pairwise fun a b ↦ Disjoint (I a) (I b))
    (huniv : Finset.univ.biUnion I = Finset.univ) :
    (∏ k : Fin r,
      (A.submatrix ((I k).orderEmbOfFin rfl) ((I k).orderEmbOfFin rfl)).permanent) ≤
      A.permanent :=
  prod_permanent_principal_le_permanent_of_nonneg hA.nonneg hdisj huniv

private lemma finset_prod_le_prod_nonneg {R ι : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] (s : Finset ι) {f g : ι → R}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_mem := Finset.mem_insert_self a s
    exact mul_le_mul (hfg a ha_mem)
      (ih (fun b hb ↦ hf0 b (Finset.mem_insert_of_mem hb))
        (fun b hb ↦ hfg b (Finset.mem_insert_of_mem hb)))
      (Finset.prod_nonneg fun b hb ↦ hf0 b (Finset.mem_insert_of_mem hb))
      ((hf0 a ha_mem).trans (hfg a ha_mem))

/-- **Diagonal refinement of the partition permanent lower bound**: for any entrywise nonnegative
$n \times n$ matrix $A$ and pairwise disjoint partition
$\{0, \dots, n - 1\} = \bigsqcup_{k=0}^{r-1} I_k$,
$\prod_{i=0}^{n-1} A_{i,i} \le \prod_{k=0}^{r-1} \mathrm{perm}(A[I_k, I_k])$. -/
theorem prod_diag_le_prod_permanent_principal_of_nonneg {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {n r : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : ∀ i j, 0 ≤ A i j) {I : Fin r → Finset (Fin n)}
    (hdisj : Pairwise fun a b ↦ Disjoint (I a) (I b))
    (huniv : Finset.univ.biUnion I = Finset.univ) :
    (∏ i : Fin n, A i i) ≤
      ∏ k : Fin r,
        (A.submatrix ((I k).orderEmbOfFin rfl) ((I k).orderEmbOfFin rfl)).permanent := by
  have hpw : (((Finset.univ : Finset (Fin r)) : Set (Fin r))).PairwiseDisjoint I :=
    fun a _ b _ hab ↦ hdisj hab
  calc
    (∏ i : Fin n, A i i) = ∏ i ∈ Finset.univ.biUnion I, A i i := by rw [huniv]
    _ = ∏ k : Fin r, ∏ i ∈ I k, A i i := Finset.prod_biUnion hpw
    _ ≤ ∏ k : Fin r,
          (A.submatrix ((I k).orderEmbOfFin rfl) ((I k).orderEmbOfFin rfl)).permanent := by
      refine finset_prod_le_prod_nonneg Finset.univ
        (fun k _ ↦ Finset.prod_nonneg fun i _ ↦ hA i i) fun k _ ↦ ?_
      have hmap : (∏ i ∈ I k, A i i) =
          ∏ u : Fin (I k).card, A ((I k).orderEmbOfFin rfl u) ((I k).orderEmbOfFin rfl u) := by
        conv_lhs => rw [← (I k).map_orderEmbOfFin_univ rfl]
        rw [Finset.prod_map]; rfl
      rw [hmap]
      exact prod_diag_le_permanent_of_nonneg
        (A := A.submatrix ((I k).orderEmbOfFin rfl) ((I k).orderEmbOfFin rfl))
        fun _ _ ↦ hA _ _

/-- For any totally nonnegative $n \times n$ matrix $A$ and pairwise disjoint partition
$\{0, \dots, n - 1\} = \bigsqcup_{k=0}^{r-1} I_k$,
$\prod_{i=0}^{n-1} A_{i,i} \le \prod_{k=0}^{r-1} \mathrm{perm}(A[I_k, I_k])$. -/
theorem IsTotallyNonneg.prod_diag_le_prod_permanent_principal {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] {n r : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTotallyNonneg) {I : Fin r → Finset (Fin n)}
    (hdisj : Pairwise fun a b ↦ Disjoint (I a) (I b))
    (huniv : Finset.univ.biUnion I = Finset.univ) :
    (∏ i : Fin n, A i i) ≤
      ∏ k : Fin r,
        (A.submatrix ((I k).orderEmbOfFin rfl) ((I k).orderEmbOfFin rfl)).permanent :=
  prod_diag_le_prod_permanent_principal_of_nonneg hA.nonneg hdisj huniv

/-! ### 2. Counterexample to Naive Permanental Koteljanskii on `IsTotallyNonneg ∩ PosSemidef` -/

private lemma permanent_fin_two {R : Type*} [CommSemiring R] (M : Matrix (Fin 2) (Fin 2) R) :
    M.permanent = M 0 0 * M 1 1 + M 0 1 * M 1 0 := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  rw [Matrix.permanent, huniv, Finset.sum_pair hne]
  simp [Fin.prod_univ_two]; ring

private lemma permanent_submatrix_pair {R : Type*} [CommSemiring R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (S : Finset (Fin m)) (hS : S.card = 2)
    (a b : Fin m) (hab : a < b) (ha : a ∈ S) (hb : b ∈ S) :
    (A.submatrix (S.orderEmbOfFin rfl) (S.orderEmbOfFin rfl)).permanent =
      A a a * A b b + A a b * A b a := by
  let e : Fin S.card ≃ Fin 2 := finCongr hS
  have hf : ![a, b] = S.orderEmbOfFin hS := by
    refine Finset.orderEmbOfFin_unique hS (fun x ↦ ?_) ?_
    · fin_cases x
      · exact ha
      · exact hb
    · intro x y hxy
      fin_cases x <;> fin_cases y <;> first
        | exact (lt_irrefl _ hxy).elim
        | exact absurd hxy (by decide)
        | simpa using hab
  have hsub : A.submatrix (S.orderEmbOfFin rfl) (S.orderEmbOfFin rfl) =
      (A.submatrix ![a, b] ![a, b]).submatrix e e := by
    ext u v
    have hu : S.orderEmbOfFin hS (e u) = S.orderEmbOfFin rfl u :=
      Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
    have hv : S.orderEmbOfFin hS (e v) = S.orderEmbOfFin rfl v :=
      Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
    simp [Matrix.submatrix_apply, hf, hu, hv]
  rw [hsub, Matrix.permanent_submatrix_equiv, permanent_fin_two]
  simp [Matrix.submatrix_apply]

private lemma strictMono_fin_two_fin_three {f : Fin 2 → Fin 3} (hf : StrictMono f) :
    f = ![0, 1] ∨ f = ![0, 2] ∨ f = ![1, 2] := by
  have h01 : f 0 < f 1 := hf (by decide : (0 : Fin 2) < 1)
  generalize h0 : f 0 = a at h01; generalize h1 : f 1 = b at h01
  fin_cases a <;> fin_cases b
  · exact (lt_irrefl _ h01).elim
  · left; ext i; fin_cases i <;> simp [h0, h1]
  · right; left; ext i; fin_cases i <;> simp [h0, h1]
  · exact absurd h01 (by decide)
  · exact (lt_irrefl _ h01).elim
  · right; right; ext i; fin_cases i <;> simp [h0, h1]
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact (lt_irrefl _ h01).elim

private lemma strictMono_fin_three_eq_id {f : Fin 3 → Fin 3} (hf : StrictMono f) : f = id := by
  have h := Finset.orderEmbOfFin_unique (s := (Finset.univ : Finset (Fin 3)))
    (Finset.card_fin 3) (fun x ↦ Finset.mem_univ (f x)) hf
  exact h.trans (Finset.orderEmbOfFin_unique (Finset.card_fin 3)
    (fun x ↦ Finset.mem_univ x) strictMono_id).symm

/-- **Failure of the naive permanental Koteljanskii inequality on `IsTotallyNonneg ∩ PosSemidef`**
(Skandera and Soskin, *Electron. J. Combin.* **32**(1) (2025), Paper P1.28): there exists a
$3 \times 3$ real matrix $A$ that is simultaneously totally nonnegative and positive semidefinite,
together with index subsets $I, J \subseteq \{0, 1, 2\}$, such that
$\mathrm{perm}(A[I \cup J, I \cup J]) \cdot \mathrm{perm}(A[I \cap J, I \cap J])
< \mathrm{perm}(A[I, I]) \cdot \mathrm{perm}(A[J, J])$. -/
theorem exists_isTotallyNonneg_posSemidef_not_koteljanskii_permanent_finThree :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (I J : Finset (Fin 3)),
      A.IsTotallyNonneg ∧ A.PosSemidef ∧
        (A.submatrix ((I ∪ J).orderEmbOfFin rfl) ((I ∪ J).orderEmbOfFin rfl)).permanent *
          (A.submatrix ((I ∩ J).orderEmbOfFin rfl) ((I ∩ J).orderEmbOfFin rfl)).permanent <
        (A.submatrix (I.orderEmbOfFin rfl) (I.orderEmbOfFin rfl)).permanent *
          (A.submatrix (J.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)).permanent := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![1, 2, 1], ![0, 1, 1]]
  let I : Finset (Fin 3) := {0, 1}
  let J : Finset (Fin 3) := {1, 2}
  refine ⟨A, I, J, ?_, ?_, ?_⟩
  · intro k rows cols hrows hcols
    have hk : k ≤ 3 := by simpa using Fintype.card_le_of_injective rows hrows.injective
    interval_cases k
    · simp
    · rw [Matrix.det_unique]; change 0 ≤ A (rows 0) (cols 0)
      generalize rows 0 = r; generalize cols 0 = c
      fin_cases r <;> fin_cases c <;> norm_num [A]
    · rw [Matrix.det_fin_two]
      rcases strictMono_fin_two_fin_three hrows with rfl | rfl | rfl <;>
        rcases strictMono_fin_two_fin_three hcols with rfl | rfl | rfl <;>
        norm_num [A, Matrix.submatrix_apply]
    · rw [strictMono_fin_three_eq_id hrows, strictMono_fin_three_eq_id hcols,
        Matrix.submatrix_id_id, Matrix.det_fin_three]
      norm_num [A]
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [A]
    · have hq : star x ⬝ᵥ (A *ᵥ x) = (x 0 + x 1) ^ 2 + (x 1 + x 2) ^ 2 := by
        simp [A, dotProduct, mulVec, Fin.sum_univ_three]; ring
      rw [hq]; exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  · have hA_perm : A.permanent = 4 := by
      let Aℤ : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![1, 1, 0], ![1, 2, 1], ![0, 1, 1]]
      have hZ : Aℤ.permanent = 4 := by decide
      have hmap : A = Aℤ.map (Int.castRingHom ℝ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A, Aℤ]
      have hperm_map : (Aℤ.map (Int.castRingHom ℝ)).permanent = (Aℤ.permanent : ℝ) := by
        simp [Matrix.permanent]
      rw [hmap, hperm_map, hZ]; norm_num
    have hIUJ : (A.submatrix ((I ∪ J).orderEmbOfFin rfl)
        ((I ∪ J).orderEmbOfFin rfl)).permanent = 4 := by
      rw [permanent_submatrix_orderEmbOfFin_congr A (by decide : I ∪ J = Finset.univ),
        permanent_submatrix_univ_orderEmbOfFin, hA_perm]
    have hInJ : (A.submatrix ((I ∩ J).orderEmbOfFin rfl)
        ((I ∩ J).orderEmbOfFin rfl)).permanent = 2 := by
      rw [permanent_submatrix_orderEmbOfFin_congr A (by decide : I ∩ J = {1})]
      have hcard1 : Fintype.card (Fin ({1} : Finset (Fin 3)).card) = 1 := by decide
      let k0 : Fin ({1} : Finset (Fin 3)).card := ⟨0, by decide⟩
      rw [Matrix.permanent_eq_elem_of_card_eq_one hcard1 k0]
      have hk0 : ({1} : Finset (Fin 3)).orderEmbOfFin rfl k0 = 1 :=
        Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem ({1} : Finset (Fin 3)) rfl k0)
      change A (({1} : Finset (Fin 3)).orderEmbOfFin rfl k0)
        (({1} : Finset (Fin 3)).orderEmbOfFin rfl k0) = 2
      rw [hk0]; norm_num [A]
    have hI := permanent_submatrix_pair A I (by decide) 0 1 (by decide) (by decide) (by decide)
    have hJ := permanent_submatrix_pair A J (by decide) 1 2 (by decide) (by decide) (by decide)
    rw [hIUJ, hInJ, hI, hJ]; norm_num [A]

/-! ### 3. Contiguous-Half and Parity-Slot Index Sets and the Parity-Block Conjecture -/

/-- The first contiguous half $\{0, 1, \dots, n - 1\}$ of `Fin (2 * n)` (corresponding to
$\{1, \dots, n\}$ in $1$-based indexing of $\{1, \dots, 2n\}$). -/
def firstHalfIndices (n : ℕ) : Finset (Fin (2 * n)) :=
  Finset.univ.filter fun i ↦ i.val < n

/-- Definitional expansion of `Matrix.firstHalfIndices`. -/
theorem firstHalfIndices_def (n : ℕ) :
    firstHalfIndices n = Finset.univ.filter fun i ↦ i.val < n := by rfl

@[simp, grind =]
theorem mem_firstHalfIndices {n : ℕ} {i : Fin (2 * n)} :
    i ∈ firstHalfIndices n ↔ i.val < n := by simp [firstHalfIndices]

/-- `Matrix.firstHalfIndices n` has cardinality $n$. -/
@[simp]
theorem card_firstHalfIndices (n : ℕ) : (firstHalfIndices n).card = n := by
  conv_rhs => rw [← Fintype.card_fin n, ← Finset.card_univ]
  refine Finset.card_bij (fun (i : Fin (2 * n)) (hi : i ∈ firstHalfIndices n) ↦
      (⟨i.val, mem_firstHalfIndices.mp hi⟩ : Fin n))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (congr_arg (Fin.val : Fin n → ℕ) h))
    fun k _ ↦ ⟨⟨k.val, by omega⟩, mem_firstHalfIndices.mpr k.isLt, rfl⟩

/-- The second contiguous half $\{n, n + 1, \dots, 2n - 1\}$ of `Fin (2 * n)` (corresponding to
$\{n + 1, \dots, 2n\}$ in $1$-based indexing of $\{1, \dots, 2n\}$). -/
def secondHalfIndices (n : ℕ) : Finset (Fin (2 * n)) :=
  Finset.univ.filter fun i ↦ n ≤ i.val

/-- Definitional expansion of `Matrix.secondHalfIndices`. -/
theorem secondHalfIndices_def (n : ℕ) :
    secondHalfIndices n = Finset.univ.filter fun i ↦ n ≤ i.val := by rfl

@[simp, grind =]
theorem mem_secondHalfIndices {n : ℕ} {i : Fin (2 * n)} :
    i ∈ secondHalfIndices n ↔ n ≤ i.val := by simp [secondHalfIndices]

/-- `Matrix.secondHalfIndices n` has cardinality $n$. -/
@[simp]
theorem card_secondHalfIndices (n : ℕ) : (secondHalfIndices n).card = n := by
  conv_rhs => rw [← Fintype.card_fin n, ← Finset.card_univ]
  refine Finset.card_bij (fun (i : Fin (2 * n)) (hi : i ∈ secondHalfIndices n) ↦
      (⟨i.val - n, by have := mem_secondHalfIndices.mp hi; omega⟩ : Fin n))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i₁ hi₁ i₂ hi₂ h ↦ by
      have := mem_secondHalfIndices.mp hi₁; have := mem_secondHalfIndices.mp hi₂
      have hv := congr_arg (Fin.val : Fin n → ℕ) h; dsimp at hv
      exact Fin.ext (by omega))
    fun k _ ↦ ⟨⟨n + k.val, by omega⟩, mem_secondHalfIndices.mpr (by dsimp; omega),
      Fin.ext (by dsimp; omega)⟩

/-- The complement of `Matrix.firstHalfIndices n` in `Fin (2 * n)` is
`Matrix.secondHalfIndices n`. -/
@[simp]
theorem compl_firstHalfIndices (n : ℕ) : (firstHalfIndices n)ᶜ = secondHalfIndices n := by
  ext i; simp

/-- The complement of `Matrix.secondHalfIndices n` in `Fin (2 * n)` is
`Matrix.firstHalfIndices n`. -/
@[simp]
theorem compl_secondHalfIndices (n : ℕ) : (secondHalfIndices n)ᶜ = firstHalfIndices n := by
  ext i; simp

/-- The $0$-based even-slot indices $\{0, 2, \dots, 2n - 2\}$ of `Fin (2 * n)` (corresponding to
the odd positions $[2n] \setminus 2\mathbb{Z} = \{1, 3, \dots, 2n - 1\}$ in $1$-based indexing). -/
def evenSlotIndices (n : ℕ) : Finset (Fin (2 * n)) :=
  Finset.univ.filter fun i ↦ Even i.val

/-- Definitional expansion of `Matrix.evenSlotIndices`. -/
theorem evenSlotIndices_def (n : ℕ) :
    evenSlotIndices n = Finset.univ.filter fun i ↦ Even i.val := by rfl

@[simp, grind =]
theorem mem_evenSlotIndices {n : ℕ} {i : Fin (2 * n)} :
    i ∈ evenSlotIndices n ↔ Even i.val := by simp [evenSlotIndices]

/-- `Matrix.evenSlotIndices n` has cardinality $n$. -/
@[simp]
theorem card_evenSlotIndices (n : ℕ) : (evenSlotIndices n).card = n := by
  conv_rhs => rw [← Fintype.card_fin n, ← Finset.card_univ]
  refine Finset.card_bij (fun (i : Fin (2 * n)) (hi : i ∈ evenSlotIndices n) ↦
      (⟨i.val / 2, by omega⟩ : Fin n))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i₁ hi₁ i₂ hi₂ h ↦ by
      rcases mem_evenSlotIndices.mp hi₁ with ⟨r₁, hr₁⟩
      rcases mem_evenSlotIndices.mp hi₂ with ⟨r₂, hr₂⟩
      have hv := congr_arg (Fin.val : Fin n → ℕ) h; dsimp at hv
      exact Fin.ext (by omega))
    fun k _ ↦ ⟨⟨2 * k.val, by omega⟩,
      mem_evenSlotIndices.mpr ⟨k.val, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩

/-- The $0$-based odd-slot indices $\{1, 3, \dots, 2n - 1\}$ of `Fin (2 * n)` (corresponding to
the even positions $[2n] \cap 2\mathbb{Z} = \{2, 4, \dots, 2n\}$ in $1$-based indexing). -/
def oddSlotIndices (n : ℕ) : Finset (Fin (2 * n)) :=
  Finset.univ.filter fun i ↦ Odd i.val

/-- Definitional expansion of `Matrix.oddSlotIndices`. -/
theorem oddSlotIndices_def (n : ℕ) :
    oddSlotIndices n = Finset.univ.filter fun i ↦ Odd i.val := by rfl

@[simp, grind =]
theorem mem_oddSlotIndices {n : ℕ} {i : Fin (2 * n)} :
    i ∈ oddSlotIndices n ↔ Odd i.val := by simp [oddSlotIndices]

/-- `Matrix.oddSlotIndices n` has cardinality $n$. -/
@[simp]
theorem card_oddSlotIndices (n : ℕ) : (oddSlotIndices n).card = n := by
  conv_rhs => rw [← Fintype.card_fin n, ← Finset.card_univ]
  refine Finset.card_bij (fun (i : Fin (2 * n)) (hi : i ∈ oddSlotIndices n) ↦
      (⟨i.val / 2, by omega⟩ : Fin n))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i₁ hi₁ i₂ hi₂ h ↦ by
      rcases mem_oddSlotIndices.mp hi₁ with ⟨r₁, hr₁⟩
      rcases mem_oddSlotIndices.mp hi₂ with ⟨r₂, hr₂⟩
      have hv := congr_arg (Fin.val : Fin n → ℕ) h; dsimp at hv
      exact Fin.ext (by omega))
    fun k _ ↦ ⟨⟨2 * k.val + 1, by omega⟩,
      mem_oddSlotIndices.mpr ⟨k.val, rfl⟩, Fin.ext (by dsimp; omega)⟩

/-- The complement of `Matrix.evenSlotIndices n` in `Fin (2 * n)` is
`Matrix.oddSlotIndices n`. -/
@[simp]
theorem compl_evenSlotIndices (n : ℕ) : (evenSlotIndices n)ᶜ = oddSlotIndices n := by
  ext i; simp [Nat.not_even_iff_odd]

/-- The complement of `Matrix.oddSlotIndices n` in `Fin (2 * n)` is
`Matrix.evenSlotIndices n`. -/
@[simp]
theorem compl_oddSlotIndices (n : ℕ) : (oddSlotIndices n)ᶜ = evenSlotIndices n := by
  ext i; simp [Nat.not_odd_iff_even]

/-- **Skandera–Soskin parity-block permanent conjecture at half-dimension `n`**
(Mark Skandera and Daniel Soskin, *Permanental inequalities for totally positive matrices*,
Electron. J. Combin. **32**(1) (2025), Paper P1.28, DOI `10.37236/13098`): for every $2n \times 2n$
real totally nonnegative matrix $A$, the product of the permanents of the principal submatrices on
the alternating parity-slot index sets $\{0, 2, \dots, 2n - 2\}$ and $\{1, 3, \dots, 2n - 1\}$ is
at most the product of the permanents of the principal submatrices on the contiguous halves
$\{0, \dots, n - 1\}$ and $\{n, \dots, 2n - 1\}$. -/
@[expose]
def ParityBlockPermanentConjectureAt (n : ℕ) : Prop :=
  ∀ A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ, A.IsTotallyNonneg →
    (A.submatrix ((evenSlotIndices n).orderEmbOfFin rfl)
        ((evenSlotIndices n).orderEmbOfFin rfl)).permanent *
      (A.submatrix ((oddSlotIndices n).orderEmbOfFin rfl)
        ((oddSlotIndices n).orderEmbOfFin rfl)).permanent ≤
    (A.submatrix ((firstHalfIndices n).orderEmbOfFin rfl)
        ((firstHalfIndices n).orderEmbOfFin rfl)).permanent *
      (A.submatrix ((secondHalfIndices n).orderEmbOfFin rfl)
        ((secondHalfIndices n).orderEmbOfFin rfl)).permanent

/-- Definitional equality for `Matrix.ParityBlockPermanentConjectureAt`. -/
theorem parityBlockPermanentConjectureAt_def (n : ℕ) :
    ParityBlockPermanentConjectureAt n =
      (∀ A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ, A.IsTotallyNonneg →
        (A.submatrix ((evenSlotIndices n).orderEmbOfFin rfl)
            ((evenSlotIndices n).orderEmbOfFin rfl)).permanent *
          (A.submatrix ((oddSlotIndices n).orderEmbOfFin rfl)
            ((oddSlotIndices n).orderEmbOfFin rfl)).permanent ≤
        (A.submatrix ((firstHalfIndices n).orderEmbOfFin rfl)
            ((firstHalfIndices n).orderEmbOfFin rfl)).permanent *
          (A.submatrix ((secondHalfIndices n).orderEmbOfFin rfl)
            ((secondHalfIndices n).orderEmbOfFin rfl)).permanent) := rfl

@[simp]
theorem parityBlockPermanentConjectureAt_iff (n : ℕ) :
    ParityBlockPermanentConjectureAt n ↔
      ∀ A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ, A.IsTotallyNonneg →
        (A.submatrix ((evenSlotIndices n).orderEmbOfFin rfl)
            ((evenSlotIndices n).orderEmbOfFin rfl)).permanent *
          (A.submatrix ((oddSlotIndices n).orderEmbOfFin rfl)
            ((oddSlotIndices n).orderEmbOfFin rfl)).permanent ≤
        (A.submatrix ((firstHalfIndices n).orderEmbOfFin rfl)
            ((firstHalfIndices n).orderEmbOfFin rfl)).permanent *
          (A.submatrix ((secondHalfIndices n).orderEmbOfFin rfl)
            ((secondHalfIndices n).orderEmbOfFin rfl)).permanent := Iff.rfl

/-- **Skandera–Soskin parity-block permanent conjecture** (Mark Skandera and Daniel Soskin,
*Permanental inequalities for totally positive matrices*, Electron. J. Combin. **32**(1) (2025),
Paper P1.28, DOI `10.37236/13098`): `Matrix.ParityBlockPermanentConjectureAt n` holds for all
$n \in \mathbb{N}$. -/
@[expose]
def ParityBlockPermanentConjecture : Prop :=
  ∀ n : ℕ, ParityBlockPermanentConjectureAt n

/-- Definitional equality for `Matrix.ParityBlockPermanentConjecture`. -/
theorem parityBlockPermanentConjecture_def :
    ParityBlockPermanentConjecture = ∀ n : ℕ, ParityBlockPermanentConjectureAt n := rfl

@[simp]
theorem parityBlockPermanentConjecture_iff :
    ParityBlockPermanentConjecture ↔
      ∀ (n : ℕ) (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ), A.IsTotallyNonneg →
        (A.submatrix ((evenSlotIndices n).orderEmbOfFin rfl)
            ((evenSlotIndices n).orderEmbOfFin rfl)).permanent *
          (A.submatrix ((oddSlotIndices n).orderEmbOfFin rfl)
            ((oddSlotIndices n).orderEmbOfFin rfl)).permanent ≤
        (A.submatrix ((firstHalfIndices n).orderEmbOfFin rfl)
            ((firstHalfIndices n).orderEmbOfFin rfl)).permanent *
          (A.submatrix ((secondHalfIndices n).orderEmbOfFin rfl)
            ((secondHalfIndices n).orderEmbOfFin rfl)).permanent := Iff.rfl

/-! ### 4. Unconditional Small-Dimension Theorems ($n = 0, 1, 2$) and TNN Sharpness -/

/-- The parity-block permanent inequality holds unconditionally at $n = 0$. -/
theorem parityBlockPermanent_zero : ParityBlockPermanentConjectureAt 0 := by
  intro A _
  have he : evenSlotIndices 0 = firstHalfIndices 0 := by decide
  have ho : oddSlotIndices 0 = secondHalfIndices 0 := by decide
  rw [permanent_submatrix_orderEmbOfFin_congr A he,
    permanent_submatrix_orderEmbOfFin_congr A ho]

/-- The parity-block permanent inequality holds unconditionally at $n = 1$ (with equality, since
`evenSlotIndices 1 = {0} = firstHalfIndices 1` and
`oddSlotIndices 1 = {1} = secondHalfIndices 1`). -/
theorem parityBlockPermanent_one : ParityBlockPermanentConjectureAt 1 := by
  intro A _
  have he : evenSlotIndices 1 = firstHalfIndices 1 := by decide
  have ho : oddSlotIndices 1 = secondHalfIndices 1 := by decide
  rw [permanent_submatrix_orderEmbOfFin_congr A he,
    permanent_submatrix_orderEmbOfFin_congr A ho]

private lemma det_two_minor_nonneg {R : Type*} [CommRing R] [LinearOrder R]
    {A : Matrix (Fin 4) (Fin 4) R} (hA : A.IsTotallyNonneg) {r₁ r₂ c₁ c₂ : Fin 4}
    (hr : r₁ < r₂) (hc : c₁ < c₂) :
    0 ≤ A r₁ c₁ * A r₂ c₂ - A r₁ c₂ * A r₂ c₁ := by
  have hrows : StrictMono ![r₁, r₂] := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first
      | exact (lt_irrefl _ hab).elim
      | exact absurd hab (by decide)
      | simpa using hr
  have hcols : StrictMono ![c₁, c₂] := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first
      | exact (lt_irrefl _ hab).elim
      | exact absurd hab (by decide)
      | simpa using hc
  have hdet := hA hrows hcols
  rw [Matrix.det_fin_two] at hdet
  simpa [Matrix.submatrix_apply] using hdet

/-- **Unconditional $4 \times 4$ parity-block permanent inequality over ordered commutative rings**:
for every $4 \times 4$ totally nonnegative matrix $A$ over a linearly ordered commutative ring,
\[
  (A_{0,0} A_{2,2} + A_{0,2} A_{2,0}) (A_{1,1} A_{3,3} + A_{1,3} A_{3,1})
  \le (A_{0,0} A_{1,1} + A_{0,1} A_{1,0}) (A_{2,2} A_{3,3} + A_{2,3} A_{3,2}).
\] -/
theorem parityBlockPermanent_two_ring {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {A : Matrix (Fin 4) (Fin 4) R} (hA : A.IsTotallyNonneg) :
    (A 0 0 * A 2 2 + A 0 2 * A 2 0) * (A 1 1 * A 3 3 + A 1 3 * A 3 1) ≤
      (A 0 0 * A 1 1 + A 0 1 * A 1 0) * (A 2 2 * A 3 3 + A 2 3 * A 3 2) := by
  have hnn : ∀ i j, 0 ≤ A i j := hA.nonneg
  have h_rhs_nonneg :
      0 ≤ (A 0 0 * A 1 1 + A 0 1 * A 1 0) * (A 2 2 * A 3 3 + A 2 3 * A 3 2) :=
    mul_nonneg
      (add_nonneg (mul_nonneg (hnn 0 0) (hnn 1 1)) (mul_nonneg (hnn 0 1) (hnn 1 0)))
      (add_nonneg (mul_nonneg (hnn 2 2) (hnn 3 3)) (mul_nonneg (hnn 2 3) (hnn 3 2)))
  rcases eq_or_lt_of_le (hnn 1 1) with h11_zero | h11_pos
  · have hm13 : 0 ≤ A 1 1 * A 3 3 - A 1 3 * A 3 1 :=
      det_two_minor_nonneg hA (by decide) (by decide)
    rw [← h11_zero, zero_mul, zero_sub, neg_nonneg] at hm13
    have h13_zero : A 1 3 * A 3 1 = 0 := le_antisymm hm13 (mul_nonneg (hnn 1 3) (hnn 3 1))
    have hlhs : (A 0 0 * A 2 2 + A 0 2 * A 2 0) * (A 1 1 * A 3 3 + A 1 3 * A 3 1) = 0 := by
      rw [← h11_zero, h13_zero]; ring
    rw [hlhs]; exact h_rhs_nonneg
  rcases eq_or_lt_of_le (hnn 2 2) with h22_zero | h22_pos
  · have hm02 : 0 ≤ A 0 0 * A 2 2 - A 0 2 * A 2 0 :=
      det_two_minor_nonneg hA (by decide) (by decide)
    rw [← h22_zero, mul_zero, zero_sub, neg_nonneg] at hm02
    have h02_zero : A 0 2 * A 2 0 = 0 := le_antisymm hm02 (mul_nonneg (hnn 0 2) (hnn 2 0))
    have hlhs : (A 0 0 * A 2 2 + A 0 2 * A 2 0) * (A 1 1 * A 3 3 + A 1 3 * A 3 1) = 0 := by
      rw [← h22_zero, h02_zero]; ring
    rw [hlhs]; exact h_rhs_nonneg
  have hm12_12 : 0 ≤ A 1 1 * A 2 2 - A 1 2 * A 2 1 :=
    det_two_minor_nonneg hA (by decide) (by decide)
  have hm01_12 : 0 ≤ A 0 1 * A 1 2 - A 0 2 * A 1 1 :=
    det_two_minor_nonneg hA (by decide) (by decide)
  have hm12_01 : 0 ≤ A 1 0 * A 2 1 - A 1 1 * A 2 0 :=
    det_two_minor_nonneg hA (by decide) (by decide)
  have hm12_23 : 0 ≤ A 1 2 * A 2 3 - A 1 3 * A 2 2 :=
    det_two_minor_nonneg hA (by decide) (by decide)
  have hm23_12 : 0 ≤ A 2 1 * A 3 2 - A 2 2 * A 3 1 :=
    det_two_minor_nonneg hA (by decide) (by decide)
  have h1_mul : 0 ≤ A 1 1 * (A 0 1 * A 1 0 * A 2 2 - A 0 2 * A 2 0 * A 1 1) := by
    have hid : A 1 1 * (A 0 1 * A 1 0 * A 2 2 - A 0 2 * A 2 0 * A 1 1) =
        A 0 1 * A 1 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) +
        A 1 0 * A 2 1 * (A 0 1 * A 1 2 - A 0 2 * A 1 1) +
        A 0 2 * A 1 1 * (A 1 0 * A 2 1 - A 1 1 * A 2 0) := by ring
    rw [hid]
    exact add_nonneg
      (add_nonneg (mul_nonneg (mul_nonneg (hnn 0 1) (hnn 1 0)) hm12_12)
        (mul_nonneg (mul_nonneg (hnn 1 0) (hnn 2 1)) hm01_12))
      (mul_nonneg (mul_nonneg (hnn 0 2) (hnn 1 1)) hm12_01)
  have h1 : 0 ≤ A 0 1 * A 1 0 * A 2 2 - A 0 2 * A 2 0 * A 1 1 :=
    nonneg_of_mul_nonneg_right h1_mul h11_pos
  have h2_mul : 0 ≤ A 2 2 * (A 2 3 * A 3 2 * A 1 1 - A 1 3 * A 3 1 * A 2 2) := by
    have hid : A 2 2 * (A 2 3 * A 3 2 * A 1 1 - A 1 3 * A 3 1 * A 2 2) =
        A 2 3 * A 3 2 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) +
        A 2 1 * A 3 2 * (A 1 2 * A 2 3 - A 1 3 * A 2 2) +
        A 1 3 * A 2 2 * (A 2 1 * A 3 2 - A 2 2 * A 3 1) := by ring
    rw [hid]
    exact add_nonneg
      (add_nonneg (mul_nonneg (mul_nonneg (hnn 2 3) (hnn 3 2)) hm12_12)
        (mul_nonneg (mul_nonneg (hnn 2 1) (hnn 3 2)) hm12_23))
      (mul_nonneg (mul_nonneg (hnn 1 3) (hnn 2 2)) hm23_12)
  have h2 : 0 ≤ A 2 3 * A 3 2 * A 1 1 - A 1 3 * A 3 1 * A 2 2 :=
    nonneg_of_mul_nonneg_right h2_mul h22_pos
  have h3_mul :
      (A 0 2 * A 2 0 * A 1 1) * (A 1 3 * A 3 1 * A 2 2) ≤
        (A 0 1 * A 1 0 * A 2 2) * (A 2 3 * A 3 2 * A 1 1) :=
    mul_le_mul (sub_nonneg.mp h1) (sub_nonneg.mp h2)
      (mul_nonneg (mul_nonneg (hnn 1 3) (hnn 3 1)) (hnn 2 2))
      (mul_nonneg (mul_nonneg (hnn 0 1) (hnn 1 0)) (hnn 2 2))
  have h3_scaled :
      0 ≤ (A 1 1 * A 2 2) * (A 0 1 * A 1 0 * A 2 3 * A 3 2 - A 0 2 * A 2 0 * A 1 3 * A 3 1) :=
    (sub_nonneg.mpr h3_mul).trans_eq (by ring)
  have h3 : 0 ≤ A 0 1 * A 1 0 * A 2 3 * A 3 2 - A 0 2 * A 2 0 * A 1 3 * A 3 1 :=
    nonneg_of_mul_nonneg_right h3_scaled (mul_pos h11_pos h22_pos)
  refine sub_nonneg.mp ?_
  have hdiff :
      (A 0 0 * A 1 1 + A 0 1 * A 1 0) * (A 2 2 * A 3 3 + A 2 3 * A 3 2) -
        (A 0 0 * A 2 2 + A 0 2 * A 2 0) * (A 1 1 * A 3 3 + A 1 3 * A 3 1) =
      A 0 0 * (A 2 3 * A 3 2 * A 1 1 - A 1 3 * A 3 1 * A 2 2) +
        A 3 3 * (A 0 1 * A 1 0 * A 2 2 - A 0 2 * A 2 0 * A 1 1) +
        (A 0 1 * A 1 0 * A 2 3 * A 3 2 - A 0 2 * A 2 0 * A 1 3 * A 3 1) := by ring
  rw [hdiff]
  exact add_nonneg (add_nonneg (mul_nonneg (hnn 0 0) h2) (mul_nonneg (hnn 3 3) h1)) h3

/-- The Skandera–Soskin parity-block permanent inequality holds unconditionally at $n = 2$ for
every $4 \times 4$ real totally nonnegative matrix. -/
theorem parityBlockPermanent_two : ParityBlockPermanentConjectureAt 2 := by
  intro A hA
  have h1 := permanent_submatrix_pair A (evenSlotIndices 2)
    (card_evenSlotIndices 2) 0 2 (by decide) (by decide) (by decide)
  have h2 := permanent_submatrix_pair A (oddSlotIndices 2)
    (card_oddSlotIndices 2) 1 3 (by decide) (by decide) (by decide)
  have h3 := permanent_submatrix_pair A (firstHalfIndices 2)
    (card_firstHalfIndices 2) 0 1 (by decide) (by decide) (by decide)
  have h4 := permanent_submatrix_pair A (secondHalfIndices 2)
    (card_secondHalfIndices 2) 2 3 (by decide) (by decide) (by decide)
  rw [h1, h2, h3, h4]
  exact parityBlockPermanent_two_ring hA

/-- **Sharpness of total nonnegativity in the parity-block permanent inequality**: entrywise
nonnegativity alone does not suffice for the $4 \times 4$ parity-block permanent inequality, as
witnessed by the symmetric permutation matrix of $(0\;2)(1\;3)$. -/
theorem exists_nonneg_not_parityBlockPermanent_two :
    ∃ A : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ, (∀ i j, 0 ≤ A i j) ∧
      (A.submatrix ((firstHalfIndices 2).orderEmbOfFin rfl)
          ((firstHalfIndices 2).orderEmbOfFin rfl)).permanent *
        (A.submatrix ((secondHalfIndices 2).orderEmbOfFin rfl)
          ((secondHalfIndices 2).orderEmbOfFin rfl)).permanent <
      (A.submatrix ((evenSlotIndices 2).orderEmbOfFin rfl)
          ((evenSlotIndices 2).orderEmbOfFin rfl)).permanent *
        (A.submatrix ((oddSlotIndices 2).orderEmbOfFin rfl)
          ((oddSlotIndices 2).orderEmbOfFin rfl)).permanent := by
  let A : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]]
  refine ⟨A, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  · have h1 := permanent_submatrix_pair A (evenSlotIndices 2)
      (card_evenSlotIndices 2) 0 2 (by decide) (by decide) (by decide)
    have h2 := permanent_submatrix_pair A (oddSlotIndices 2)
      (card_oddSlotIndices 2) 1 3 (by decide) (by decide) (by decide)
    have h3 := permanent_submatrix_pair A (firstHalfIndices 2)
      (card_firstHalfIndices 2) 0 1 (by decide) (by decide) (by decide)
    have h4 := permanent_submatrix_pair A (secondHalfIndices 2)
      (card_secondHalfIndices 2) 2 3 (by decide) (by decide) (by decide)
    rw [h1, h2, h3, h4]; norm_num [A]

end Matrix
