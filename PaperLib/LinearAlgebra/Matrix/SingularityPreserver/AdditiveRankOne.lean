/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Additive Rank-One Nonincreasing Surjections and Bounded-Subset Determinant Vanishing

This module proves the algebraic pillars underlying the classification of additive singularity
preservers on matrix algebras over arbitrary fields:

1. **Fošner–Šemrl bounded-subset determinant vanishing**
   (`Matrix.det_sum_subset_eq_zero_of_card_le`, `Matrix.det_sum_finset_eq_zero_of_card_le`,
   `Matrix.det_sum_eq_zero_of_card_le`): over any commutative ring `R`, if `n` is a nonempty finite
   index type and a finite family of matrices in `Matrix n n R` has singular subsum on every
   nonempty index subset of cardinality at most `Fintype.card n`, then every subsum (and in
   particular the full sum) has determinant `0`.
2. **Omladič–Šemrl–Lim additive rank-one nonincreasing surjection theorem**
   (`Matrix.exists_ringEquiv_and_mul_map_mul_or_transpose_of_rank_le_one`,
   `Matrix.exists_ringHom_and_mul_map_mul_or_transpose_of_rank_le_one`): over any field `F` and
   finite index type `n` with `2 ≤ Fintype.card n`, every surjective additive map
   `Ψ : Matrix n n F →+ Matrix n n F` sending matrices of rank at most `1` to matrices of rank at
   most `1` has the standard form `A ↦ P * A.map σ * Q` or `A ↦ P * Aᵀ.map σ * Q` for a field
   automorphism `σ : F ≃+* F` and invertible matrices `P, Q : Matrix n n F`.
3. **Sharpness at `1 × 1`** (`Matrix.exists_addEquiv_rank_le_one_not_standard_fin_one`): on
   `Matrix (Fin 1) (Fin 1) ℂ`, the additive equivalence `(z) ↦ (2 * z + star z)` preserves rank at
   most `1` yet fails to have the standard form for any ring endomorphism `σ : ℂ →+* ℂ`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `Matrix.det_sum_subset_eq_zero_of_card_le`: bounded-subset determinant vanishing on an arbitrary
  `Finset`.
- `Matrix.det_sum_finset_eq_zero_of_card_le`: `Fin m`-indexed `Finset` determinant vanishing when
  all nonempty subsets of cardinality at most `Fintype.card n` have singular sum.
- `Matrix.det_sum_eq_zero_of_card_le`: Fošner–Šemrl full-sum determinant vanishing for `Fin m` with
  `Fintype.card n < m`.
- `Matrix.exists_ringEquiv_and_mul_map_mul_or_transpose_of_rank_le_one`: Omladič–Šemrl–Lim
  classification of surjective additive rank-one nonincreasing maps with `σ : F ≃+* F`.
- `Matrix.exists_ringHom_and_mul_map_mul_or_transpose_of_rank_le_one`: ring-endomorphism corollary
  with `σ : F →+* F`.
- `Matrix.exists_addEquiv_rank_le_one_not_standard_fin_one`: `1 × 1` sharpness counterexample over
  `ℂ`.

## References

- A. Fošner and P. Šemrl, *Additive maps on matrix algebras preserving invertibility or
  singularity*, Acta Math. Sin. (Engl. Ser.) **21** (2005), 681–684
  (`doi:10.1007/s10114-005-0519-3`).
- M. Omladič and P. Šemrl, *Additive mappings preserving operators of rank one*, Linear Algebra
  Appl. **182** (1993), 239–256 (`doi:10.1016/0024-3795(93)90502-f`).
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012
  (`doi:10.1017/cbo9781139020411`).
- T. Y. Lam, *Lectures on Modules and Rings*, Springer, 1999 (`doi:10.1007/978-1-4612-0525-8`).
* Bojan Kuzma, Srdjan Stefanović, *Additive preservers of mutual strong Birkhoff-James
  orthogonality on finite-dimensional $C^\ast$-algebras*, arXiv:2605.08096 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### Fošner–Šemrl bounded-subset determinant vanishing -/

section SubsetDet

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

private lemma sum_powerset_neg_one_pow_det_eq_zero {ι : Type*}
    (A : ι → Matrix n n R) {t : Finset ι} (ht : Fintype.card n < t.card) :
    ∑ s ∈ t.powerset, (-1 : R) ^ s.card * (∑ r ∈ s, A r).det = 0 := by
  classical
  have hdet : ∀ s ∈ t.powerset, (-1 : R) ^ s.card * (∑ r ∈ s, A r).det =
      ∑ π : Equiv.Perm n, ∑ f ∈ Fintype.piFinset (fun _ : n ↦ t),
        ((Equiv.Perm.sign π : ℤ) : R) * (∏ i : n, A (f i) (π i) i) *
          ((-1 : R) ^ s.card * ∏ i : n, if f i ∈ s then (1 : R) else 0) := by
    intro s hs
    have hst : s ⊆ t := Finset.mem_powerset.mp hs
    rw [det_apply', Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    have hprod : (∏ i : n, (∑ r ∈ s, A r) (π i) i) =
        ∏ i : n, ∑ r ∈ t, (if r ∈ s then (1 : R) else 0) * A r (π i) i := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Matrix.sum_apply]
      calc (∑ r ∈ s, A r (π i) i)
          = ∑ r ∈ s, (if r ∈ s then (1 : R) else 0) * A r (π i) i :=
            Finset.sum_congr rfl fun r hr ↦ by simp [hr]
        _ = ∑ r ∈ t, (if r ∈ s then (1 : R) else 0) * A r (π i) i :=
            Finset.sum_subset hst fun r _ hrs ↦ by simp [hrs]
    rw [hprod, Finset.prod_univ_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.prod_mul_distrib]
    ring
  rw [Finset.sum_congr rfl fun s hs ↦ hdet s hs, Finset.sum_comm]
  refine Finset.sum_eq_zero fun π _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun f _ ↦ ?_
  rw [← Finset.mul_sum]
  suffices hinner :
      (∑ s ∈ t.powerset, (-1 : R) ^ s.card * ∏ i : n, if f i ∈ s then (1 : R) else 0) = 0 by
    rw [hinner, mul_zero]
  have hcard_img : (Finset.univ.image f).card < t.card :=
    lt_of_le_of_lt (Finset.card_image_le.trans (by simp)) ht
  obtain ⟨r₀, hr₀t, hr₀img⟩ : ∃ r₀ ∈ t, r₀ ∉ Finset.univ.image f := by
    by_contra! hsub
    exact (not_le_of_gt hcard_img) (Finset.card_le_card hsub)
  let t' : Finset ι := t.erase r₀
  have hr₀t' : r₀ ∉ t' := Finset.notMem_erase r₀ t
  have ht_eq : insert r₀ t' = t := Finset.insert_erase hr₀t
  rw [← ht_eq, Finset.powerset_insert, Finset.sum_union, Finset.sum_image, ← Finset.sum_add_distrib]
  · refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hr₀u : r₀ ∉ u := Finset.notMem_of_mem_powerset_of_notMem hu hr₀t'
    have hprod_eq :
        (∏ i : n, if f i ∈ insert r₀ u then (1 : R) else 0) =
          ∏ i : n, if f i ∈ u then (1 : R) else 0 := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hfir₀ : f i ≠ r₀ := fun h ↦
        hr₀img (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))
      simp [Finset.mem_insert, hfir₀]
    rw [hprod_eq, Finset.card_insert_of_notMem hr₀u, pow_succ]
    ring
  · intro u₁ hu₁ u₂ hu₂ hins
    have h₁ : r₀ ∉ u₁ := Finset.notMem_of_mem_powerset_of_notMem hu₁ hr₀t'
    have h₂ : r₀ ∉ u₂ := Finset.notMem_of_mem_powerset_of_notMem hu₂ hr₀t'
    have her := congrArg (fun x ↦ x.erase r₀) hins
    simpa [Finset.erase_insert h₁, Finset.erase_insert h₂] using her
  · rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hs₂
    exact Finset.notMem_of_mem_powerset_of_notMem hs₁ hr₀t' (Finset.mem_insert_self r₀ u)

private lemma det_sum_eq_zero_of_card_lt_aux [Nonempty n] {ι : Type*} (A : ι → Matrix n n R) :
    ∀ (k : ℕ) (t : Finset ι), t.card = k → Fintype.card n < t.card →
      (∀ s ⊆ t, s.Nonempty → s.card ≤ Fintype.card n → (∑ r ∈ s, A r).det = 0) →
      (∑ r ∈ t, A r).det = 0 := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro t htk ht hsub
    have halt := sum_powerset_neg_one_pow_det_eq_zero A ht
    rw [Finset.sum_eq_single t] at halt
    · have hunit : (-1 : R) ^ t.card * (-1 : R) ^ t.card = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      calc (∑ r ∈ t, A r).det
          = ((-1 : R) ^ t.card * (-1 : R) ^ t.card) * (∑ r ∈ t, A r).det := by rw [hunit, one_mul]
        _ = (-1 : R) ^ t.card * ((-1 : R) ^ t.card * (∑ r ∈ t, A r).det) := by ring
        _ = 0 := by rw [halt, mul_zero]
    · intro s hs hst
      have hsub_t : s ⊆ t := Finset.mem_powerset.mp hs
      have hlt : s.card < k := htk ▸ Finset.card_lt_card (lt_of_le_of_ne hsub_t hst)
      have hdet0 : (∑ r ∈ s, A r).det = 0 := by
        rcases s.eq_empty_or_nonempty with rfl | hsne
        · simp
        · rcases le_or_gt s.card (Fintype.card n) with hsle | hsgt
          · exact hsub s hsub_t hsne hsle
          · exact ih s.card hlt s rfl hsgt fun u hu ↦ hsub u (hu.trans hsub_t)
      rw [hdet0, mul_zero]
    · exact fun htmem ↦ absurd (Finset.mem_powerset_self t) htmem

/-- **Fošner–Šemrl bounded-subset determinant vanishing (general `Finset` form)**: over any
commutative ring `R`, if `n` is nonempty and every nonempty subset `s ⊆ t` of cardinality at most
`Fintype.card n` satisfies `(∑ r ∈ s, A r).det = 0`, then `(∑ r ∈ t, A r).det = 0`. -/
theorem det_sum_subset_eq_zero_of_card_le [Nonempty n] {ι : Type*} (A : ι → Matrix n n R)
    (t : Finset ι)
    (h : ∀ s ⊆ t, s.Nonempty → s.card ≤ Fintype.card n → (∑ r ∈ s, A r).det = 0) :
    (∑ r ∈ t, A r).det = 0 := by
  rcases t.eq_empty_or_nonempty with rfl | htne
  · simp
  · rcases le_or_gt t.card (Fintype.card n) with htle | htgt
    · exact h t (Finset.Subset.refl t) htne htle
    · exact det_sum_eq_zero_of_card_lt_aux A t.card t rfl htgt h

/-- **Fošner–Šemrl bounded-subset determinant vanishing (`Fin m` subset form)**: over any
commutative ring `R` and nonempty finite index type `n`, if `A : Fin m → Matrix n n R` satisfies
`(∑ r ∈ s, A r).det = 0` for every nonempty `s : Finset (Fin m)` with `s.card ≤ Fintype.card n`,
then `(∑ r ∈ s, A r).det = 0` for every `s : Finset (Fin m)`. -/
theorem det_sum_finset_eq_zero_of_card_le [Nonempty n] {m : ℕ} (A : Fin m → Matrix n n R)
    (h : ∀ s : Finset (Fin m), s.Nonempty → s.card ≤ Fintype.card n → (∑ r ∈ s, A r).det = 0)
    (s : Finset (Fin m)) :
    (∑ r ∈ s, A r).det = 0 :=
  det_sum_subset_eq_zero_of_card_le A s fun u _ ↦ h u

/-- **Fošner–Šemrl bounded-subset determinant vanishing lemma**: over any commutative ring `R` and
nonempty finite index type `n`, for `Fintype.card n < m` and `A : Fin m → Matrix n n R`, if
`(∑ r ∈ s, A r).det = 0` for every nonempty subset `s : Finset (Fin m)` with
`s.card ≤ Fintype.card n`, then `(∑ r : Fin m, A r).det = 0`. -/
theorem det_sum_eq_zero_of_card_le [Nonempty n] {m : ℕ} (hm : Fintype.card n < m)
    (A : Fin m → Matrix n n R)
    (h : ∀ s : Finset (Fin m), s.Nonempty → s.card ≤ Fintype.card n → (∑ r ∈ s, A r).det = 0) :
    (∑ r : Fin m, A r).det = 0 :=
  det_sum_eq_zero_of_card_lt_aux A m Finset.univ (by simp) (by simpa using hm) fun s _ ↦ h s

end SubsetDet

/-! ### Steps 1–2: Rank-one outer products, subspaces, and triangle lemma -/

section RankOneGeometry

variable {F n : Type*} [Field F] [Fintype n]

omit [Fintype n] in
private lemma rank_le_one_iff_eq_vecMulVec [Finite n] {m : Type*} (M : Matrix m n F) :
    M.rank ≤ 1 ↔ ∃ u : m → F, ∃ v : n → F, M = vecMulVec u v := by
  rw [rank_le_iff_exists_eq_mul M 1]
  refine ⟨fun ⟨L, R, hLR⟩ ↦ ⟨fun i ↦ L i 0, fun j ↦ R 0 j, ?_⟩,
    fun ⟨u, v, huv⟩ ↦ ⟨of fun i _ ↦ u i, of fun _ j ↦ v j, ?_⟩⟩
  · subst hLR; ext i j; simp [Matrix.mul_apply, vecMulVec_apply]
  · subst huv; ext i j; simp [Matrix.mul_apply, vecMulVec_apply]

omit [Fintype n] in
private lemma linearIndependent_pair_of_not_smul {m : Type*}
    {u₁ u₂ : m → F} (hu₁ : u₁ ≠ 0) (hu₂ : ∀ c : F, u₂ ≠ c • u₁) :
    LinearIndependent F ![u₁, u₂] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_two] at hg
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hg
  have hg1 : g 1 = 0 := by
    by_contra hg1
    refine hu₂ (-(g 1)⁻¹ * g 0) ?_
    calc u₂ = (g 1)⁻¹ • (g 1 • u₂) := by rw [inv_smul_smul₀ hg1]
      _ = (g 1)⁻¹ • (-(g 0 • u₁)) := by rw [eq_neg_of_add_eq_zero_right hg]
      _ = (-(g 1)⁻¹ * g 0) • u₁ := by rw [smul_neg, smul_smul, neg_mul, ← neg_smul]
  have hg0 : g 0 = 0 := by
    rw [hg1, zero_smul, add_zero] at hg
    exact (smul_eq_zero.mp hg).resolve_right hu₁
  fin_cases i
  · exact hg0
  · exact hg1

omit [Fintype n] in
private lemma rank_vecMulVec_add_eq_two [Finite n] {m : Type*} {u₁ u₂ : m → F} {v₁ v₂ : n → F}
    (hu : LinearIndependent F ![u₁, u₂]) (hv : LinearIndependent F ![v₁, v₂]) :
    (vecMulVec u₁ v₁ + vecMulVec u₂ v₂).rank = 2 := by
  let _ : Fintype n := Fintype.ofFinite n
  let V : Matrix (Fin 2) n F := of ![v₁, v₂]
  have hVrow : LinearIndependent F V.row := hv
  have hVrank : V.rank = 2 := by simpa using hVrow.rank_matrix
  have hVtop : LinearMap.range V.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [Matrix.finrank_range_mulVecLin, hVrank, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin])
  obtain ⟨w₁, hw₁⟩ : ∃ w₁ : n → F, V *ᵥ w₁ = ![1, 0] :=
    LinearMap.mem_range.mp (hVtop.symm ▸ Submodule.mem_top)
  obtain ⟨w₂, hw₂⟩ : ∃ w₂ : n → F, V *ᵥ w₂ = ![0, 1] :=
    LinearMap.mem_range.mp (hVtop.symm ▸ Submodule.mem_top)
  have hv₁w₁ : v₁ ⬝ᵥ w₁ = 1 := by simpa [V, mulVec] using congrFun hw₁ 0
  have hv₂w₁ : v₂ ⬝ᵥ w₁ = 0 := by simpa [V, mulVec] using congrFun hw₁ 1
  have hv₁w₂ : v₁ ⬝ᵥ w₂ = 0 := by simpa [V, mulVec] using congrFun hw₂ 0
  have hv₂w₂ : v₂ ⬝ᵥ w₂ = 1 := by simpa [V, mulVec] using congrFun hw₂ 1
  let M : Matrix m n F := vecMulVec u₁ v₁ + vecMulVec u₂ v₂
  have hM_apply : ∀ x : n → F, M *ᵥ x = (v₁ ⬝ᵥ x) • u₁ + (v₂ ⬝ᵥ x) • u₂ := fun x ↦ by
    simp [M, add_mulVec, vecMulVec_mulVec]
  have hrng : LinearMap.range M.mulVecLin = Submodule.span F (Set.range ![u₁, u₂]) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      rw [mulVecLin_apply, hM_apply]
      exact add_mem
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact ⟨w₁, by simp [hM_apply, hv₁w₁, hv₂w₁]⟩
      · exact ⟨w₂, by simp [hM_apply, hv₁w₂, hv₂w₂]⟩
  rw [← Matrix.finrank_range_mulVecLin, hrng, finrank_span_eq_card hu, Fintype.card_fin]

private def leftVecMulVecLin (u : n → F) : (n → F) →ₗ[F] Matrix n n F where
  toFun y := vecMulVec u y
  map_add' y₁ y₂ := vecMulVec_add u y₁ y₂
  map_smul' c y := by ext i j; simp [vecMulVec_apply, mul_left_comm]

private def rightVecMulVecLin (v : n → F) : (n → F) →ₗ[F] Matrix n n F where
  toFun x := vecMulVec x v
  map_add' x₁ x₂ := add_vecMulVec x₁ x₂ v
  map_smul' c x := smul_vecMulVec c x v

private def lSub (u : n → F) : Submodule F (Matrix n n F) := LinearMap.range (leftVecMulVecLin u)

private def rSub (v : n → F) : Submodule F (Matrix n n F) := LinearMap.range (rightVecMulVecLin v)

omit [Fintype n] in
private lemma mem_lSub_iff {u : n → F} {M : Matrix n n F} :
    M ∈ lSub u ↔ ∃ y : n → F, M = vecMulVec u y := by
  simp [lSub, leftVecMulVecLin, eq_comm]

omit [Fintype n] in
private lemma mem_rSub_iff {v : n → F} {M : Matrix n n F} :
    M ∈ rSub v ↔ ∃ x : n → F, M = vecMulVec x v := by
  simp [rSub, rightVecMulVecLin, eq_comm]

private lemma finrank_lSub_of_ne_zero {u : n → F} (hu : u ≠ 0) :
    Module.finrank F (lSub u) = Fintype.card n := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu
  have hinj : Function.Injective (leftVecMulVecLin u) := fun y₁ y₂ hy ↦ by
    ext j
    exact mul_left_cancel₀ hi₀
      (by simpa [leftVecMulVecLin, vecMulVec_apply] using congrFun (congrFun hy i₀) j)
  rw [lSub, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]

private lemma finrank_rSub_of_ne_zero {v : n → F} (hv : v ≠ 0) :
    Module.finrank F (rSub v) = Fintype.card n := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
  have hinj : Function.Injective (rightVecMulVecLin v) := fun x₁ x₂ hx ↦ by
    ext i
    exact mul_right_cancel₀ hj₀
      (by simpa [rightVecMulVecLin, vecMulVec_apply] using congrFun (congrFun hx i) j₀)
  rw [rSub, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]

omit [Fintype n] in
private lemma lSub_inf_rSub_ne_bot {u v : n → F} (hu : u ≠ 0) (hv : v ≠ 0) :
    lSub u ⊓ rSub v ≠ ⊥ := by
  intro hbot
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
  have hmem : vecMulVec u v ∈ lSub u ⊓ rSub v :=
    ⟨mem_lSub_iff.mpr ⟨v, rfl⟩, mem_rSub_iff.mpr ⟨u, rfl⟩⟩
  rw [hbot, Submodule.mem_bot] at hmem
  exact mul_ne_zero hi₀ hj₀ (by simpa [vecMulVec_apply] using congrFun (congrFun hmem i₀) j₀)

omit [Fintype n] in
private lemma exists_smul_eq_of_lSub_inf_lSub_ne_bot {u w : n → F} (h : lSub u ⊓ lSub w ≠ ⊥) :
    ∃ c : F, u = c • w := by
  obtain ⟨M, ⟨hMu, hMw⟩, hM0⟩ := (Submodule.ne_bot_iff _).mp h
  obtain ⟨y, rfl⟩ := mem_lSub_iff.mp hMu
  obtain ⟨z, hz⟩ := mem_lSub_iff.mp hMw
  have hy0 : y ≠ 0 := by rintro rfl; exact hM0 (by ext i j; simp [vecMulVec_apply])
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hy0
  refine ⟨(y j₀)⁻¹ * z j₀, ?_⟩
  ext i
  have hij := congrFun (congrFun hz i) j₀
  simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul] at hij ⊢
  calc u i = u i * y j₀ * (y j₀)⁻¹ := by rw [mul_inv_cancel_right₀ hj₀]
    _ = w i * z j₀ * (y j₀)⁻¹ := by rw [hij]
    _ = (y j₀)⁻¹ * z j₀ * w i := by ring

omit [Fintype n] in
private lemma vecMulVec_smul_left_mem_lSub (c : F) (u v : n → F) :
    vecMulVec (c • u) v ∈ lSub u :=
  mem_lSub_iff.mpr ⟨c • v, by ext i j; simp [vecMulVec_apply]; ring⟩

omit [Fintype n] in
private lemma vecMulVec_smul_right_mem_rSub (d : F) (u v : n → F) :
    vecMulVec u (d • v) ∈ rSub v :=
  mem_rSub_iff.mpr ⟨d • u, by ext i j; simp [vecMulVec_apply]; ring⟩

omit [Fintype n] in
private lemma addSubgroup_subset_lSub_or_rSub [Finite n] [Nonempty n]
    (S : AddSubgroup (Matrix n n F)) (hrank : ∀ M ∈ S, M.rank ≤ 1) :
    (∃ u : n → F, u ≠ 0 ∧ (S : Set (Matrix n n F)) ⊆ lSub u) ∨
      (∃ v : n → F, v ≠ 0 ∧ (S : Set (Matrix n n F)) ⊆ rSub v) := by
  classical
  by_cases hS0 : ∀ M ∈ S, M = 0
  · obtain ⟨i₀⟩ := ‹Nonempty n›
    refine Or.inl ⟨Pi.single i₀ (1 : F), ?_, fun M hM ↦ ?_⟩
    · exact fun h0 ↦ (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrFun h0 i₀)
    · rw [hS0 M hM]; exact (lSub _).zero_mem
  · push Not at hS0
    obtain ⟨M₀, hM₀S, hM₀0⟩ := hS0
    obtain ⟨u₀, v₀, rfl⟩ := rank_le_one_iff_eq_vecMulVec M₀ |>.mp (hrank M₀ hM₀S)
    have hu₀ : u₀ ≠ 0 := by rintro rfl; exact hM₀0 (by ext i j; simp [vecMulVec_apply])
    have hv₀ : v₀ ≠ 0 := by rintro rfl; exact hM₀0 (by ext i j; simp [vecMulVec_apply])
    have hmem_union : ∀ M ∈ S, M ∈ lSub u₀ ∨ M ∈ rSub v₀ := by
      intro M hMS
      obtain ⟨u, v, rfl⟩ := rank_le_one_iff_eq_vecMulVec M |>.mp (hrank M hMS)
      by_cases hu_dep : ∃ c : F, u = c • u₀
      · obtain ⟨c, rfl⟩ := hu_dep
        exact Or.inl (vecMulVec_smul_left_mem_lSub c u₀ v)
      · push Not at hu_dep
        refine Or.inr ?_
        by_contra hv_not
        have hv_dep : ∀ d : F, v ≠ d • v₀ := by
          intro d hd; apply hv_not; rw [hd]; exact vecMulVec_smul_right_mem_rSub d u v₀
        have hli_u : LinearIndependent F ![u₀, u] := linearIndependent_pair_of_not_smul hu₀ hu_dep
        have hli_v : LinearIndependent F ![v₀, v] := linearIndependent_pair_of_not_smul hv₀ hv_dep
        have hr2 := rank_vecMulVec_add_eq_two hli_u hli_v
        have hr1 := hrank (vecMulVec u₀ v₀ + vecMulVec u v) (S.add_mem hM₀S hMS)
        omega
    by_cases hsubL : (S : Set (Matrix n n F)) ⊆ lSub u₀
    · exact Or.inl ⟨u₀, hu₀, hsubL⟩
    · refine Or.inr ⟨v₀, hv₀, fun M₂ hM₂S ↦ ?_⟩
      by_contra hM₂R
      obtain ⟨M₁, hM₁S, hM₁L⟩ := Set.not_subset.mp hsubL
      obtain ⟨x₁, rfl⟩ := mem_rSub_iff.mp ((hmem_union M₁ hM₁S).resolve_left hM₁L)
      obtain ⟨y₂, rfl⟩ := mem_lSub_iff.mp ((hmem_union M₂ hM₂S).resolve_right hM₂R)
      have hx₁_ind : ∀ c : F, x₁ ≠ c • u₀ := by
        intro c hc; apply hM₁L; rw [hc]; exact vecMulVec_smul_left_mem_lSub c u₀ v₀
      have hy₂_ind : ∀ d : F, y₂ ≠ d • v₀ := by
        intro d hd; apply hM₂R; rw [hd]; exact vecMulVec_smul_right_mem_rSub d u₀ v₀
      have hli_u : LinearIndependent F ![x₁, u₀] := by
        have h : LinearIndependent F ![u₀, x₁] := linearIndependent_pair_of_not_smul hu₀ hx₁_ind
        have hswap : ![x₁, u₀] = ![u₀, x₁] ∘ Equiv.swap (0 : Fin 2) 1 := by
          ext i; fin_cases i <;> rfl
        rw [hswap]
        exact h.comp _ (Equiv.injective _)
      have hli_v : LinearIndependent F ![v₀, y₂] := linearIndependent_pair_of_not_smul hv₀ hy₂_ind
      have hr2 := rank_vecMulVec_add_eq_two hli_u hli_v
      have hr1 := hrank (vecMulVec x₁ v₀ + vecMulVec u₀ y₂) (S.add_mem hM₁S hM₂S)
      omega

private lemma finrank_biSup_le_sum {E : Type*} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] {ι : Type*} (U : ι → Submodule F E) (s : Finset ι) :
    Module.finrank F (⨆ i ∈ s, U i : Submodule F E) ≤ ∑ i ∈ s, Module.finrank F (U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.iSup_insert, Finset.sum_insert has]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (U a) (⨆ i ∈ s, U i)
    omega

private lemma eq_and_disjoint_of_iSup_eq_top {E : Type*} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] {V W : n → Submodule F E}
    (htop : (⨆ i : n, V i) = ⊤) (hVW : ∀ i : n, V i ≤ W i)
    (hsum : (∑ i : n, Module.finrank F (W i)) ≤ Module.finrank F E) :
    (∀ i : n, V i = W i) ∧
      (∀ i j : n, i ≠ j → W i ⊓ W j = ⊥) ∧
      (∀ c : n → E, (∀ i : n, c i ∈ W i) → ∑ i : n, c i = 0 → ∀ i : n, c i = 0) := by
  classical
  have htop_univ : (⨆ i ∈ (Finset.univ : Finset n), V i : Submodule F E) = ⊤ := by
    simpa using htop
  have hle_V : Module.finrank F E ≤ ∑ i : n, Module.finrank F (V i) := by
    calc Module.finrank F E = Module.finrank F (⊤ : Submodule F E) := (finrank_top F E).symm
      _ = Module.finrank F (⨆ i ∈ (Finset.univ : Finset n), V i : Submodule F E) := by
        rw [htop_univ]
      _ ≤ ∑ i : n, Module.finrank F (V i) := finrank_biSup_le_sum V Finset.univ
  have hmono : ∀ i : n, Module.finrank F (V i) ≤ Module.finrank F (W i) :=
    fun i ↦ Submodule.finrank_mono (hVW i)
  have hsum_V_le_W : ∑ i : n, Module.finrank F (V i) ≤ ∑ i : n, Module.finrank F (W i) :=
    Finset.sum_le_sum fun i _ ↦ hmono i
  have hsum_eq : ∑ i : n, Module.finrank F (V i) = ∑ i : n, Module.finrank F (W i) :=
    le_antisymm hsum_V_le_W (hsum.trans hle_V)
  have hsum_W_eq : ∑ i : n, Module.finrank F (W i) = Module.finrank F E :=
    le_antisymm hsum (hle_V.trans hsum_V_le_W)
  have hVW_eq : ∀ i : n, V i = W i := fun i ↦
    Submodule.eq_of_le_of_finrank_eq (hVW i)
      ((Finset.sum_eq_sum_iff_of_le fun k _ ↦ hmono k).mp hsum_eq i (Finset.mem_univ i))
  have hW_top : (⨆ i : n, W i) = ⊤ := by simpa only [← hVW_eq] using htop
  have herase_bot : ∀ i : n, W i ⊓ (⨆ k ∈ Finset.univ.erase i, W k) = ⊥ := by
    intro i
    let B : Submodule F E := ⨆ k ∈ Finset.univ.erase i, W k
    have hsup_top : W i ⊔ B = ⊤ := by
      dsimp only [B]
      rw [← Finset.iSup_insert, Finset.insert_erase (Finset.mem_univ i)]
      simpa using hW_top
    have hB_le : Module.finrank F B ≤ ∑ k ∈ Finset.univ.erase i, Module.finrank F (W k) :=
      finrank_biSup_le_sum W (Finset.univ.erase i)
    have hsplit : Module.finrank F (W i) + ∑ k ∈ Finset.univ.erase i, Module.finrank F (W k) =
        Module.finrank F E := by
      rw [Finset.add_sum_erase Finset.univ (fun k ↦ Module.finrank F (W k)) (Finset.mem_univ i),
        hsum_W_eq]
    have hinf := Submodule.finrank_sup_add_finrank_inf_eq (W i) B
    rw [hsup_top, finrank_top] at hinf
    have h0 : Module.finrank F (W i ⊓ B : Submodule F E) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp h0
  refine ⟨hVW_eq, fun i j hij ↦ ?_, fun c hc hcsum i ↦ ?_⟩
  · rw [eq_bot_iff, ← herase_bot i]
    exact inf_le_inf_left (W i)
      (le_biSup W (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩))
  · have hci_mem_erase : c i ∈ (⨆ k ∈ Finset.univ.erase i, W k) := by
      have hneg : c i = -∑ k ∈ Finset.univ.erase i, c k := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hcsum
        exact eq_neg_of_add_eq_zero_left hcsum
      rw [hneg]
      exact neg_mem (Submodule.sum_mem _ fun k hk ↦ le_biSup W hk (hc k))
    exact (Submodule.mem_bot F).mp (herase_bot i ▸ ⟨hc i, hci_mem_erase⟩)

private lemma linearIndependent_of_lSub_indep [Nonempty n] {u : n → n → F}
    (hu : ∀ i : n, u i ≠ 0)
    (hind : ∀ M : n → Matrix n n F,
      (∀ i : n, M i ∈ lSub (u i)) → ∑ i : n, M i = 0 → ∀ i : n, M i = 0) :
    LinearIndependent F u := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  obtain ⟨j₀⟩ := ‹Nonempty n›
  let z : n → F := Pi.single j₀ 1
  have hM : ∀ k : n, vecMulVec (u k) (c k • z) ∈ lSub (u k) :=
    fun k ↦ mem_lSub_iff.mpr ⟨c k • z, rfl⟩
  have hsum0 : ∑ k : n, vecMulVec (u k) (c k • z) = 0 := by
    ext a b
    have hca := congrFun hc a
    simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hca
    calc (∑ k : n, vecMulVec (u k) (c k • z)) a b
        = (∑ k : n, c k * u k a) * z b := by
          rw [Matrix.sum_apply, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by simp [vecMulVec_apply]; ring
      _ = 0 := by rw [hca, zero_mul]
  have hi0 := hind _ hM hsum0 i
  by_contra hci
  apply hu i
  ext a
  have ha := congrFun (congrFun hi0 a) j₀
  simp only [vecMulVec_apply, Pi.smul_apply, z, Pi.single_eq_same, smul_eq_mul, mul_one,
    Matrix.zero_apply] at ha
  exact (mul_eq_zero.mp ha).resolve_right hci

private lemma linearIndependent_of_rSub_indep [Nonempty n] {v : n → n → F}
    (hv : ∀ j : n, v j ≠ 0)
    (hind : ∀ M : n → Matrix n n F,
      (∀ j : n, M j ∈ rSub (v j)) → ∑ j : n, M j = 0 → ∀ j : n, M j = 0) :
    LinearIndependent F v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  obtain ⟨i₀⟩ := ‹Nonempty n›
  let z : n → F := Pi.single i₀ 1
  have hM : ∀ k : n, vecMulVec (c k • z) (v k) ∈ rSub (v k) :=
    fun k ↦ mem_rSub_iff.mpr ⟨c k • z, rfl⟩
  have hsum0 : ∑ k : n, vecMulVec (c k • z) (v k) = 0 := by
    ext a b
    have hcb := congrFun hc b
    simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcb
    calc (∑ k : n, vecMulVec (c k • z) (v k)) a b
        = z a * ∑ k : n, c k * v k b := by
          rw [Matrix.sum_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by simp [vecMulVec_apply]; ring
      _ = 0 := by rw [hcb, mul_zero]
  have hj0 := hind _ hM hsum0 j
  by_contra hcj
  apply hv j
  ext b
  have hb := congrFun (congrFun hj0 i₀) b
  simp only [vecMulVec_apply, Pi.smul_apply, z, Pi.single_eq_same, smul_eq_mul, mul_one,
    Matrix.zero_apply] at hb
  exact (mul_eq_zero.mp hb).resolve_left hcj

private lemma family_span_eq_lSub_or_rSub (hn : 2 ≤ Fintype.card n)
    (S : n → AddSubgroup (Matrix n n F))
    (hrankS : ∀ i : n, ∀ M ∈ S i, M.rank ≤ 1)
    (htop : (⨆ i : n, Submodule.span F (S i : Set (Matrix n n F))) = ⊤) :
    (∃ u : n → n → F, LinearIndependent F u ∧
        ∀ i : n, Submodule.span F (S i : Set (Matrix n n F)) = lSub (u i)) ∨
      (∃ v : n → n → F, LinearIndependent F v ∧
        ∀ i : n, Submodule.span F (S i : Set (Matrix n n F)) = rSub (v i)) := by
  have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  have : Nontrivial n := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hexW : ∀ i : n, ∃ W : Submodule F (Matrix n n F),
      Submodule.span F (S i : Set (Matrix n n F)) ≤ W ∧
      Module.finrank F W = Fintype.card n ∧
      ((∃ u : n → F, u ≠ 0 ∧ W = lSub u) ∨ (∃ v : n → F, v ≠ 0 ∧ W = rSub v)) := by
    intro i
    rcases addSubgroup_subset_lSub_or_rSub (S i) (hrankS i) with ⟨u, hu, hsub⟩ | ⟨v, hv, hsub⟩
    · exact ⟨lSub u, Submodule.span_le.mpr hsub, finrank_lSub_of_ne_zero hu,
        Or.inl ⟨u, hu, rfl⟩⟩
    · exact ⟨rSub v, Submodule.span_le.mpr hsub, finrank_rSub_of_ne_zero hv,
        Or.inr ⟨v, hv, rfl⟩⟩
  choose W hVW hfinW htypeW using hexW
  have hsumW : (∑ i : n, Module.finrank F (W i)) ≤ Module.finrank F (Matrix n n F) := by
    simp [hfinW, Module.finrank_matrix]
  obtain ⟨hVW_eq, hW_disj, hW_indep⟩ := eq_and_disjoint_of_iSup_eq_top htop hVW hsumW
  have hno_mix : ∀ i j : n,
      (∃ u : n → F, u ≠ 0 ∧ W i = lSub u) → (∃ v : n → F, v ≠ 0 ∧ W j = rSub v) → False := by
    rintro i j ⟨u, hu, hWi⟩ ⟨v, hv, hWj⟩
    by_cases hij : i = j
    · subst hij
      obtain ⟨k, hki⟩ := exists_ne i
      rcases htypeW k with ⟨u', hu', hWk⟩ | ⟨v', hv', hWk⟩
      · exact lSub_inf_rSub_ne_bot hu' hv (by rw [← hWk, ← hWj]; exact hW_disj k i hki)
      · exact lSub_inf_rSub_ne_bot hu hv' (by rw [← hWi, ← hWk]; exact hW_disj i k hki.symm)
    · exact lSub_inf_rSub_ne_bot hu hv (by rw [← hWi, ← hWj]; exact hW_disj i j hij)
  obtain ⟨i₀⟩ := ‹Nonempty n›
  rcases htypeW i₀ with hi₀L | hi₀R
  · have hallL : ∀ i : n, ∃ u : n → F, u ≠ 0 ∧ W i = lSub u := fun i ↦
      (htypeW i).resolve_right (hno_mix i₀ i hi₀L)
    choose u hu hWu using hallL
    refine Or.inl ⟨u, linearIndependent_of_lSub_indep hu fun M hM hsum ↦ ?_,
      fun i ↦ (hVW_eq i).trans (hWu i)⟩
    exact hW_indep M (fun i ↦ (hWu i).symm ▸ hM i) hsum
  · have hallR : ∀ i : n, ∃ v : n → F, v ≠ 0 ∧ W i = rSub v := fun i ↦
      (htypeW i).resolve_left fun hL ↦ hno_mix i i₀ hL hi₀R
    choose v hv hWv using hallR
    refine Or.inr ⟨v, linearIndependent_of_rSub_indep hv fun M hM hsum ↦ ?_,
      fun i ↦ (hVW_eq i).trans (hWv i)⟩
    exact hW_indep M (fun i ↦ (hWv i).symm ▸ hM i) hsum

end RankOneGeometry

/-! ### Steps 3–6: Row/column decompositions, matrix-unit diagonalization, and minors -/

section RowColSubgroups

variable {F n : Type*} [Field F] [DecidableEq n]

private def rowRankOneSubgroup (Ψ : Matrix n n F →+ Matrix n n F) (i : n) :
    AddSubgroup (Matrix n n F) :=
  (AddMonoidHom.mk' (fun y : n → F ↦ vecMulVec (Pi.single i (1 : F)) y)
    (fun y₁ y₂ ↦ vecMulVec_add _ y₁ y₂)).range.map Ψ

private def colRankOneSubgroup (Ψ : Matrix n n F →+ Matrix n n F) (j : n) :
    AddSubgroup (Matrix n n F) :=
  (AddMonoidHom.mk' (fun x : n → F ↦ vecMulVec x (Pi.single j (1 : F)))
    (fun x₁ x₂ ↦ add_vecMulVec x₁ x₂ _)).range.map Ψ

private lemma mem_rowRankOneSubgroup_iff {Ψ : Matrix n n F →+ Matrix n n F} {i : n}
    {M : Matrix n n F} :
    M ∈ rowRankOneSubgroup Ψ i ↔ ∃ y : n → F, Ψ (vecMulVec (Pi.single i 1) y) = M := by
  simp [rowRankOneSubgroup]

private lemma mem_colRankOneSubgroup_iff {Ψ : Matrix n n F →+ Matrix n n F} {j : n}
    {M : Matrix n n F} :
    M ∈ colRankOneSubgroup Ψ j ↔ ∃ x : n → F, Ψ (vecMulVec x (Pi.single j 1)) = M := by
  simp [colRankOneSubgroup]

private lemma smul_single_eq_row_vecMulVec (i j : n) (c : F) :
    c • single i j (1 : F) = vecMulVec (Pi.single i (1 : F)) (Pi.single j c) := by
  ext a b
  by_cases ha : i = a <;> by_cases hb : j = b <;> simp [vecMulVec_apply, ha, hb, eq_comm]

private lemma smul_single_eq_col_vecMulVec (i j : n) (c : F) :
    c • single i j (1 : F) = vecMulVec (Pi.single i c) (Pi.single j (1 : F)) := by
  ext a b
  by_cases ha : i = a <;> by_cases hb : j = b <;> simp [vecMulVec_apply, ha, hb, eq_comm]

end RowColSubgroups

section Classification

variable {F n : Type*} [Field F] [Fintype n] [DecidableEq n]

private lemma matrix_eq_sum_row_vecMulVec (B : Matrix n n F) :
    B = ∑ i : n, vecMulVec (Pi.single i (1 : F)) (B i) := by
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single a]
  · simp [vecMulVec_apply]
  · exact fun i _ hia ↦ by simp [vecMulVec_apply, Pi.single_eq_of_ne hia.symm]
  · simp

private lemma matrix_eq_sum_col_vecMulVec (B : Matrix n n F) :
    B = ∑ j : n, vecMulVec (fun i ↦ B i j) (Pi.single j (1 : F)) := by
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single b]
  · simp [vecMulVec_apply]
  · exact fun j _ hjb ↦ by simp [vecMulVec_apply, Pi.single_eq_of_ne hjb.symm]
  · simp

private lemma row_vecMulVec_eq_sum_single (i : n) (y : n → F) :
    vecMulVec (Pi.single i (1 : F)) y = ∑ j : n, y j • single i j 1 := by
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single b]
  · by_cases ha : i = a <;> simp [vecMulVec_apply, ha, eq_comm]
  · exact fun j _ hjb ↦ by simp [hjb]
  · simp

omit [Fintype n] in
private lemma iSup_span_rowRankOneSubgroup_eq_top [Finite n] {Ψ : Matrix n n F →+ Matrix n n F}
    (hsurj : Function.Surjective Ψ) :
    (⨆ i : n, Submodule.span F (rowRankOneSubgroup Ψ i : Set (Matrix n n F))) = ⊤ := by
  cases nonempty_fintype n
  rw [eq_top_iff]
  intro M _
  obtain ⟨B, rfl⟩ := hsurj M
  rw [matrix_eq_sum_row_vecMulVec B, map_sum]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.mem_iSup_of_mem i (Submodule.subset_span (mem_rowRankOneSubgroup_iff.mpr ⟨B i, rfl⟩))

omit [Fintype n] in
private lemma iSup_span_colRankOneSubgroup_eq_top [Finite n] {Ψ : Matrix n n F →+ Matrix n n F}
    (hsurj : Function.Surjective Ψ) :
    (⨆ j : n, Submodule.span F (colRankOneSubgroup Ψ j : Set (Matrix n n F))) = ⊤ := by
  cases nonempty_fintype n
  rw [eq_top_iff]
  intro M _
  obtain ⟨B, rfl⟩ := hsurj M
  rw [matrix_eq_sum_col_vecMulVec B, map_sum]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.mem_iSup_of_mem j
      (Submodule.subset_span (mem_colRankOneSubgroup_iff.mpr ⟨fun i ↦ B i j, rfl⟩))

omit [Fintype n] [DecidableEq n] in
private lemma eq_zero_of_smul_add_smul_eq_zero [Finite n] {g : n → n → F}
    (hg : LinearIndependent F g) {p q : n} {α β : F} (hpq : p ≠ q)
    (hrel : α • g p + β • g q = 0) : α = 0 := by
  classical
  cases nonempty_fintype n
  simpa using Fintype.linearIndependent_iff.mp hg
    (fun k ↦ if k = p then α else if k = q then β else 0)
    (by
      rw [Finset.sum_eq_add p q hpq]
      · simpa [hpq, hpq.symm] using hrel
      · rintro k _ ⟨hk₁, hk₂⟩; simp [hk₁, hk₂]
      · simp
      · simp)
    p

private lemma exists_col_rSub_of_row_lSub (hn : 2 ≤ Fintype.card n)
    {Ψ : Matrix n n F →+ Matrix n n F} (hsurj : Function.Surjective Ψ)
    (hrank : ∀ R : Matrix n n F, R.rank ≤ 1 → (Ψ R).rank ≤ 1)
    {u : n → n → F} (hu : LinearIndependent F u)
    (hrow : ∀ i : n, Submodule.span F (rowRankOneSubgroup Ψ i : Set (Matrix n n F)) = lSub (u i)) :
    ∃ v : n → n → F, LinearIndependent F v ∧
      ∀ j : n, Submodule.span F (colRankOneSubgroup Ψ j : Set (Matrix n n F)) = rSub (v j) := by
  have hcol_rank : ∀ j : n, ∀ M ∈ colRankOneSubgroup Ψ j, M.rank ≤ 1 := by
    intro j M hM
    obtain ⟨x, rfl⟩ := mem_colRankOneSubgroup_iff.mp hM
    exact hrank _ (rank_vecMulVec_le _ _)
  rcases family_span_eq_lSub_or_rSub hn (colRankOneSubgroup Ψ) hcol_rank
      (iSup_span_colRankOneSubgroup_eq_top hsurj) with ⟨w, hw, hcolL⟩ | hcolR
  · exfalso
    have hmem_inf : ∀ (i j : n) (c : F), Ψ (c • single i j 1) ∈ lSub (u i) ⊓ lSub (w j) :=
      fun i j c ↦
        ⟨by rw [← hrow i, smul_single_eq_row_vecMulVec]
            exact Submodule.subset_span (mem_rowRankOneSubgroup_iff.mpr ⟨Pi.single j c, rfl⟩),
         by rw [← hcolL j, smul_single_eq_col_vecMulVec]
            exact Submodule.subset_span (mem_colRankOneSubgroup_iff.mpr ⟨Pi.single i c, rfl⟩)⟩
    have hex_match : ∀ i : n, ∃ j : n, lSub (u i) ⊓ lSub (w j) ≠ ⊥ := by
      intro i
      by_contra! hall_bot
      have hzero_ij : ∀ (j : n) (c : F), Ψ (c • single i j 1) = 0 := fun j c ↦
        (Submodule.mem_bot F).mp (hall_bot j ▸ hmem_inf i j c)
      have hsub_bot : lSub (u i) ≤ ⊥ := by
        rw [← hrow i, Submodule.span_le]
        intro M hM
        obtain ⟨y, rfl⟩ := mem_rowRankOneSubgroup_iff.mp hM
        rw [row_vecMulVec_eq_sum_single, map_sum, Finset.sum_eq_zero fun j _ ↦ hzero_ij j (y j)]
        exact Submodule.zero_mem _
      have hfin0 := Submodule.finrank_eq_zero.mpr (le_bot_iff.mp hsub_bot)
      rw [finrank_lSub_of_ne_zero (hu.ne_zero i)] at hfin0
      omega
    choose π hπ using hex_match
    have hbot_of_ne : ∀ (i j : n), j ≠ π i → lSub (u i) ⊓ lSub (w j) = ⊥ := by
      intro i j hj
      by_contra hne
      obtain ⟨a, ha⟩ := exists_smul_eq_of_lSub_inf_lSub_ne_bot (hπ i)
      obtain ⟨b, hb⟩ := exists_smul_eq_of_lSub_inf_lSub_ne_bot hne
      have ha0 : a ≠ 0 := by rintro rfl; exact hu.ne_zero i (by simp [ha])
      exact ha0 (eq_zero_of_smul_add_smul_eq_zero hw hj.symm
        (by rw [← ha, neg_smul, ← hb, add_neg_cancel]))
    have hzero_off : ∀ (i j : n), j ≠ π i → ∀ c : F, Ψ (c • single i j 1) = 0 := fun i j hj c ↦
      (Submodule.mem_bot F).mp (hbot_of_ne i j hj ▸ hmem_inf i j c)
    have hπ_inj : Function.Injective π := by
      intro i₀ i₁ hπeq
      by_contra hii
      obtain ⟨a₀, ha₀⟩ := exists_smul_eq_of_lSub_inf_lSub_ne_bot (hπ i₀)
      obtain ⟨a₁, ha₁⟩ := exists_smul_eq_of_lSub_inf_lSub_ne_bot (hπ i₁)
      rw [hπeq] at ha₀
      have ha₁_ne : a₁ ≠ 0 := by rintro rfl; exact hu.ne_zero i₁ (by simp [ha₁])
      have hrel : a₁ • u i₀ + (-a₀) • u i₁ = 0 := by
        rw [ha₀, ha₁, smul_smul, neg_smul, smul_smul, mul_comm a₁ a₀, add_neg_cancel]
      exact ha₁_ne (eq_zero_of_smul_add_smul_eq_zero hu hii hrel)
    have hspan_diag : ∀ i : n,
        Submodule.span F (Set.range fun c : F ↦ Ψ (c • single i (π i) 1)) = lSub (u i) := by
      intro i
      rw [← hrow i]
      refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_mono ?_)
      · rintro _ ⟨c, rfl⟩
        exact mem_rowRankOneSubgroup_iff.mpr
          ⟨Pi.single (π i) c, by rw [← smul_single_eq_row_vecMulVec]⟩
      · intro M hM
        obtain ⟨y, rfl⟩ := mem_rowRankOneSubgroup_iff.mp hM
        refine ⟨y (π i), ?_⟩
        rw [row_vecMulVec_eq_sum_single, map_sum, Finset.sum_eq_single (π i)]
        · exact fun j _ hj ↦ hzero_off i j hj (y j)
        · simp
    have : Nontrivial n := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨i₀, i₁, hii⟩ := exists_pair_ne n
    have hjj : π i₀ ≠ π i₁ := fun h ↦ hii (hπ_inj h)
    have hex_c : ∃ c : F, Ψ (c • single i₀ (π i₀) 1) ≠ 0 := by
      by_contra! hall0
      have hsub : lSub (u i₀) ≤ ⊥ := by
        rw [← hspan_diag i₀, Submodule.span_le]
        rintro _ ⟨c, rfl⟩
        dsimp only
        rw [hall0 c]
        exact Submodule.zero_mem _
      have hfin0 := Submodule.finrank_eq_zero.mpr (le_bot_iff.mp hsub)
      rw [finrank_lSub_of_ne_zero (hu.ne_zero i₀)] at hfin0
      omega
    obtain ⟨c, hc_ne⟩ := hex_c
    obtain ⟨z₀, hz₀⟩ := mem_lSub_iff.mp (hmem_inf i₀ (π i₀) c).1
    have hz₀_ne : z₀ ≠ 0 := by
      rintro rfl; exact hc_ne (by rw [hz₀]; ext a b; simp [vecMulVec_apply])
    have hvz₀_ne : vecMulVec (u i₁) z₀ ≠ 0 := by
      obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp (hu.ne_zero i₁)
      obtain ⟨b₀, hb₀⟩ := Function.ne_iff.mp hz₀_ne
      exact fun h0 ↦ mul_ne_zero ha₀ hb₀
        (by simpa [vecMulVec_apply] using congrFun (congrFun h0 a₀) b₀)
    have hex_d : ∃ d : F, Ψ (d • single i₁ (π i₁) 1) ∉
        (F ∙ vecMulVec (u i₁) z₀) := by
      by_contra! hall_mem
      have hle : lSub (u i₁) ≤ (F ∙ vecMulVec (u i₁) z₀) := by
        rw [← hspan_diag i₁, Submodule.span_le]
        rintro _ ⟨d, rfl⟩
        exact hall_mem d
      have hfin_le := Submodule.finrank_mono hle
      rw [finrank_lSub_of_ne_zero (hu.ne_zero i₁), finrank_span_singleton hvz₀_ne] at hfin_le
      omega
    obtain ⟨d, hd_not⟩ := hex_d
    obtain ⟨z₁, hz₁⟩ := mem_lSub_iff.mp (hmem_inf i₁ (π i₁) d).1
    have hz₁_ind : ∀ μ : F, z₁ ≠ μ • z₀ := by
      intro μ hμ
      apply hd_not
      rw [hz₁, hμ]
      have hsm : vecMulVec (u i₁) (μ • z₀) = μ • vecMulVec (u i₁) z₀ := by
        ext a b; simp [vecMulVec_apply]; ring
      rw [hsm]
      exact Submodule.mem_span_singleton.mpr ⟨μ, rfl⟩
    let R₀ : Matrix n n F :=
      vecMulVec (Pi.single i₀ (1 : F) + Pi.single i₁ 1)
        (Pi.single (π i₀) c + Pi.single (π i₁) d)
    have hR₀_eq : R₀ =
        c • single i₀ (π i₀) 1 + d • single i₀ (π i₁) 1 +
          c • single i₁ (π i₀) 1 + d • single i₁ (π i₁) 1 := by
      dsimp only [R₀]
      rw [add_vecMulVec, vecMulVec_add, vecMulVec_add, ← smul_single_eq_row_vecMulVec,
        ← smul_single_eq_row_vecMulVec, ← smul_single_eq_row_vecMulVec,
        ← smul_single_eq_row_vecMulVec]
      abel
    have hΨR₀ : Ψ R₀ = vecMulVec (u i₀) z₀ + vecMulVec (u i₁) z₁ := by
      rw [hR₀_eq, map_add, map_add, map_add, hz₀, hz₁,
        hzero_off i₀ (π i₁) hjj.symm d, hzero_off i₁ (π i₀) hjj c, add_zero, add_zero]
    have hli_u : LinearIndependent F ![u i₀, u i₁] := by
      have hinj : Function.Injective ![i₀, i₁] := fun a b hab ↦ by
        fin_cases a <;> fin_cases b
        · rfl
        · exact absurd hab hii
        · exact absurd hab hii.symm
        · rfl
      have hcomp : u ∘ ![i₀, i₁] = ![u i₀, u i₁] := by ext k; fin_cases k <;> rfl
      exact hcomp ▸ hu.comp ![i₀, i₁] hinj
    have hr2 : (Ψ R₀).rank = 2 := by
      rw [hΨR₀]
      exact rank_vecMulVec_add_eq_two hli_u (linearIndependent_pair_of_not_smul hz₀_ne hz₁_ind)
    have hr1 : (Ψ R₀).rank ≤ 1 := hrank R₀ (rank_vecMulVec_le _ _)
    omega
  · exact hcolR

private lemma exists_entrywise_surjective_of_row_lSub_col_rSub
    {Ψ : Matrix n n F →+ Matrix n n F} (hsurj : Function.Surjective Ψ)
    (hrank : ∀ R : Matrix n n F, R.rank ≤ 1 → (Ψ R).rank ≤ 1)
    {u v : n → n → F} (hu : LinearIndependent F u) (hv : LinearIndependent F v)
    (hrow : ∀ i : n, (rowRankOneSubgroup Ψ i : Set (Matrix n n F)) ⊆ lSub (u i))
    (hcol : ∀ j : n, (colRankOneSubgroup Ψ j : Set (Matrix n n F)) ⊆ rSub (v j)) :
    ∃ (P Q : Matrix n n F) (σ : n → n → F →+ F),
      IsUnit P ∧ IsUnit Q ∧ (∀ i j : n, Function.Surjective (σ i j)) ∧
      (∀ R : Matrix n n F, R.rank ≤ 1 → (of fun i j ↦ σ i j (R i j)).rank ≤ 1) ∧
      ∀ A : Matrix n n F, Ψ A = P * (of fun i j ↦ σ i j (A i j)) * Q := by
  let P : Matrix n n F := of fun a i ↦ u i a
  let Q : Matrix n n F := of fun j b ↦ v j b
  have hP_col : P.col = u := by ext i a; rfl
  have hP_unit : IsUnit P := linearIndependent_col_iff_isUnit.mp (hP_col ▸ hu)
  have hQt_col : Qᵀ.col = v := by ext j b; rfl
  have hQt_unit : IsUnit Qᵀ := linearIndependent_col_iff_isUnit.mp (hQt_col ▸ hv)
  have hQ_unit : IsUnit Q := (isUnit_transpose Q).mp hQt_unit
  have hP_det : IsUnit P.det := (isUnit_iff_isUnit_det _).mp hP_unit
  have hQ_det : IsUnit Q.det := (isUnit_iff_isUnit_det _).mp hQ_unit
  let Ψ' : Matrix n n F →+ Matrix n n F :=
    { toFun := fun A ↦ P⁻¹ * Ψ A * Q⁻¹
      map_zero' := by simp
      map_add' := fun A B ↦ by simp [Matrix.mul_add, Matrix.add_mul] }
  have hΨ'_apply : ∀ A : Matrix n n F, Ψ' A = P⁻¹ * Ψ A * Q⁻¹ := fun _ ↦ rfl
  have hΨ_recover : ∀ A : Matrix n n F, Ψ A = P * Ψ' A * Q := fun A ↦ by
    rw [hΨ'_apply, ← Matrix.mul_assoc P (P⁻¹ * Ψ A) Q⁻¹, ← Matrix.mul_assoc P P⁻¹ (Ψ A),
      mul_nonsing_inv _ hP_det, Matrix.one_mul, Matrix.mul_assoc (Ψ A) Q⁻¹ Q,
      nonsing_inv_mul _ hQ_det, Matrix.mul_one]
  have hΨ'_surj : Function.Surjective Ψ' := fun B ↦ by
    obtain ⟨A, hA⟩ := hsurj (P * B * Q)
    refine ⟨A, ?_⟩
    rw [hΨ'_apply, hA, ← Matrix.mul_assoc P⁻¹ (P * B) Q, ← Matrix.mul_assoc P⁻¹ P B,
      nonsing_inv_mul _ hP_det, Matrix.one_mul, Matrix.mul_assoc B Q Q⁻¹,
      mul_nonsing_inv _ hQ_det, Matrix.mul_one]
  have hΨ'_rank : ∀ R : Matrix n n F, R.rank ≤ 1 → (Ψ' R).rank ≤ 1 := fun R hR ↦
    (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (hrank R hR))
  have hPEQ : ∀ i j : n, P * single i j 1 * Q = vecMulVec (u i) (v j) := by
    intro i j
    ext a b
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp [P, Q, vecMulVec_apply]
      · exact fun k _ hki ↦ by simp [hki.symm]
      · simp
    · intro l _ hlj
      have h0 : (P * single i j (1 : F)) a l = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun k _ ↦ by simp [hlj.symm]
      rw [h0, zero_mul]
    · simp
  have hΨ'_single_smul : ∀ (i j : n) (c : F),
      ∃ μ : F, Ψ' (c • single i j 1) = μ • single i j 1 := by
    intro i j c
    have hL : Ψ (c • single i j 1) ∈ lSub (u i) :=
      hrow i (smul_single_eq_row_vecMulVec i j c ▸
        mem_rowRankOneSubgroup_iff.mpr ⟨Pi.single j c, rfl⟩)
    have hR : Ψ (c • single i j 1) ∈ rSub (v j) :=
      hcol j (smul_single_eq_col_vecMulVec i j c ▸
        mem_colRankOneSubgroup_iff.mpr ⟨Pi.single i c, rfl⟩)
    obtain ⟨y, hy⟩ := mem_lSub_iff.mp hL
    obtain ⟨x, hx⟩ := mem_rSub_iff.mp hR
    obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp (hu.ne_zero i)
    let μ : F := (u i a₀)⁻¹ * x a₀
    have hΨ_eq : Ψ (c • single i j 1) = μ • (P * single i j 1 * Q) := by
      rw [hPEQ, hy]
      ext a b
      have ha₀b := congrFun (congrFun (hy.symm.trans hx) a₀) b
      simp only [vecMulVec_apply] at ha₀b ⊢
      have hyb : y b = μ * v j b := by
        dsimp only [μ]
        calc y b = y b * u i a₀ * (u i a₀)⁻¹ := (mul_inv_cancel_right₀ ha₀ (y b)).symm
          _ = (u i a₀ * y b) * (u i a₀)⁻¹ := by ring
          _ = (x a₀ * v j b) * (u i a₀)⁻¹ := by rw [ha₀b]
          _ = (u i a₀)⁻¹ * x a₀ * v j b := by ring
      rw [hyb]
      simp [Matrix.smul_apply, vecMulVec_apply]
      ring
    refine ⟨μ, ?_⟩
    rw [hΨ'_apply, hΨ_eq, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.mul_assoc P⁻¹ (P * single i j 1) Q, ← Matrix.mul_assoc P⁻¹ P _,
      nonsing_inv_mul _ hP_det, Matrix.one_mul, Matrix.mul_assoc _ Q Q⁻¹,
      mul_nonsing_inv _ hQ_det, Matrix.mul_one]
  let σ : n → n → F →+ F := fun i j ↦
    { toFun := fun c ↦ Ψ' (c • single i j 1) i j
      map_zero' := by simp
      map_add' := fun c d ↦ by simp [add_smul] }
  have hΨ'_single : ∀ (i j : n) (c : F), Ψ' (c • single i j 1) = σ i j c • single i j 1 := by
    intro i j c
    obtain ⟨μ, hμ⟩ := hΨ'_single_smul i j c
    have hμ_eq : σ i j c = μ := by change Ψ' (c • single i j 1) i j = μ; rw [hμ]; simp
    rw [hμ_eq, hμ]
  have hΨ'_entry : ∀ A : Matrix n n F, Ψ' A = of fun i j ↦ σ i j (A i j) := by
    intro A
    have hA_sum : A = ∑ i : n, ∑ j : n, A i j • single i j 1 := by
      ext a b
      rw [Matrix.sum_apply, Finset.sum_eq_single a]
      · rw [Matrix.sum_apply, Finset.sum_eq_single b]
        · simp
        · exact fun j _ hjb ↦ by simp [hjb]
        · simp
      · intro i _ hia
        rw [Matrix.sum_apply]
        exact Finset.sum_eq_zero fun j _ ↦ by simp [hia]
      · simp
    conv_lhs => rw [hA_sum]
    rw [map_sum]
    ext a b
    rw [Matrix.sum_apply, Finset.sum_eq_single a]
    · rw [map_sum, Matrix.sum_apply, Finset.sum_eq_single b]
      · rw [hΨ'_single]; simp
      · intro j _ hjb; rw [hΨ'_single]; simp [hjb]
      · simp
    · intro i _ hia
      rw [map_sum, Matrix.sum_apply]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [hΨ'_single]; simp [hia]
    · simp
  refine ⟨P, Q, σ, hP_unit, hQ_unit, fun i j w ↦ ?_,
    fun R hR ↦ hΨ'_entry R ▸ hΨ'_rank R hR, fun A ↦ by rw [hΨ_recover, hΨ'_entry]⟩
  obtain ⟨A, hA⟩ := hΨ'_surj (w • single i j 1)
  exact ⟨A i j, by simpa using congrFun (congrFun (hΨ'_entry A |>.symm.trans hA) i) j⟩

private lemma exists_ringEquiv_of_entrywise (hn : 2 ≤ Fintype.card n)
    (σ : n → n → F →+ F) (hsurj : ∀ i j : n, Function.Surjective (σ i j))
    (hrank : ∀ R : Matrix n n F, R.rank ≤ 1 → (of fun i j ↦ σ i j (R i j)).rank ≤ 1) :
    ∃ (φ : F ≃+* F) (D₁ D₂ : Matrix n n F),
      IsUnit D₁ ∧ IsUnit D₂ ∧
      ∀ A : Matrix n n F, (of fun i j ↦ σ i j (A i j)) = D₁ * A.map φ * D₂ := by
  have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  have : Nontrivial n := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hminor : ∀ {a₀ a₁ b₀ b₁ : n}, a₀ ≠ a₁ → b₀ ≠ b₁ → ∀ x₀ x₁ y₀ y₁ : F,
      σ a₀ b₀ (x₀ * y₀) * σ a₁ b₁ (x₁ * y₁) =
        σ a₀ b₁ (x₀ * y₁) * σ a₁ b₀ (x₁ * y₀) := by
    intro a₀ a₁ b₀ b₁ ha hb x₀ x₁ y₀ y₁
    let R : Matrix n n F :=
      vecMulVec (Pi.single a₀ x₀ + Pi.single a₁ x₁) (Pi.single b₀ y₀ + Pi.single b₁ y₁)
    obtain ⟨u, v, huv⟩ :=
      rank_le_one_iff_eq_vecMulVec _ |>.mp (hrank R (rank_vecMulVec_le _ _))
    have h00 := congrFun (congrFun huv a₀) b₀
    have h11 := congrFun (congrFun huv a₁) b₁
    have h01 := congrFun (congrFun huv a₀) b₁
    have h10 := congrFun (congrFun huv a₁) b₀
    simp only [R, of_apply, vecMulVec_apply, Pi.add_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne ha, Pi.single_eq_of_ne ha.symm, Pi.single_eq_of_ne hb,
      Pi.single_eq_of_ne hb.symm, add_zero, zero_add] at h00 h11 h01 h10
    rw [h00, h11, h01, h10]; ring
  have hinj : ∀ i j : n, Function.Injective (σ i j) := by
    intro i j
    rw [injective_iff_map_eq_zero]
    intro z hz
    by_contra hz0
    obtain ⟨i₁, hi₁⟩ := exists_ne i
    obtain ⟨j₁, hj₁⟩ := exists_ne j
    obtain ⟨a, ha⟩ := hsurj i j₁ 1
    obtain ⟨b, hb⟩ := hsurj i₁ j 1
    have hm := hminor hi₁.symm hj₁.symm z b 1 (z⁻¹ * a)
    rw [mul_one, hz, zero_mul, mul_inv_cancel_left₀ hz0, ha, mul_one, hb, one_mul] at hm
    exact zero_ne_one hm
  have hone_ne : ∀ i j : n, σ i j 1 ≠ 0 := fun i j h0 ↦
    one_ne_zero (hinj i j (h0.trans (map_zero _).symm))
  obtain ⟨i₀⟩ := ‹Nonempty n›
  let j₀ : n := i₀
  let d₁ : n → F := fun i ↦ σ i₀ j₀ 1 * (σ i j₀ 1)⁻¹
  let d₂ : n → F := fun j ↦ (σ i₀ j 1)⁻¹
  have hd₁_ne : ∀ i : n, d₁ i ≠ 0 := fun i ↦
    mul_ne_zero (hone_ne i₀ j₀) (inv_ne_zero (hone_ne i j₀))
  have hd₂_ne : ∀ j : n, d₂ j ≠ 0 := fun j ↦ inv_ne_zero (hone_ne i₀ j)
  let τ : n → n → F →+ F := fun i j ↦
    { toFun := fun c ↦ d₁ i * σ i j c * d₂ j
      map_zero' := by simp
      map_add' := fun x y ↦ by rw [map_add]; ring }
  have hτ_apply : ∀ (i j : n) (c : F), τ i j c = d₁ i * σ i j c * d₂ j := fun _ _ _ ↦ rfl
  have hτ_minor : ∀ {a₀ a₁ b₀ b₁ : n}, a₀ ≠ a₁ → b₀ ≠ b₁ → ∀ x₀ x₁ y₀ y₁ : F,
      τ a₀ b₀ (x₀ * y₀) * τ a₁ b₁ (x₁ * y₁) =
        τ a₀ b₁ (x₀ * y₁) * τ a₁ b₀ (x₁ * y₀) := by
    intro a₀ a₁ b₀ b₁ ha hb x₀ x₁ y₀ y₁
    simp only [hτ_apply]
    have hm := hminor ha hb x₀ x₁ y₀ y₁
    calc (d₁ a₀ * σ a₀ b₀ (x₀ * y₀) * d₂ b₀) * (d₁ a₁ * σ a₁ b₁ (x₁ * y₁) * d₂ b₁)
        = d₁ a₀ * d₁ a₁ * d₂ b₀ * d₂ b₁ * (σ a₀ b₀ (x₀ * y₀) * σ a₁ b₁ (x₁ * y₁)) := by ring
      _ = d₁ a₀ * d₁ a₁ * d₂ b₀ * d₂ b₁ * (σ a₀ b₁ (x₀ * y₁) * σ a₁ b₀ (x₁ * y₀)) := by rw [hm]
      _ = (d₁ a₀ * σ a₀ b₁ (x₀ * y₁) * d₂ b₁) * (d₁ a₁ * σ a₁ b₀ (x₁ * y₀) * d₂ b₀) := by ring
  have hτ_row1 : ∀ j : n, τ i₀ j 1 = 1 := fun j ↦ by
    simp only [hτ_apply, d₁, d₂]
    rw [mul_inv_cancel₀ (hone_ne i₀ j₀), one_mul, mul_inv_cancel₀ (hone_ne i₀ j)]
  have hτ_col1 : ∀ i : n, τ i j₀ 1 = 1 := fun i ↦ by
    simp only [hτ_apply, d₁, d₂]
    calc σ i₀ j₀ 1 * (σ i j₀ 1)⁻¹ * σ i j₀ 1 * (σ i₀ j₀ 1)⁻¹
        = (σ i₀ j₀ 1 * (σ i₀ j₀ 1)⁻¹) * ((σ i j₀ 1)⁻¹ * σ i j₀ 1) := by ring
      _ = 1 := by rw [mul_inv_cancel₀ (hone_ne i₀ j₀), inv_mul_cancel₀ (hone_ne i j₀), one_mul]
  have hτ_one_off : ∀ {i j : n}, i ≠ i₀ → j ≠ j₀ → τ i j 1 = 1 := fun hi hj ↦ by
    simpa [hτ_row1 j₀, hτ_row1 _, hτ_col1 _] using hτ_minor hi.symm hj.symm 1 1 1 1
  have hτ_row_eq : ∀ {i j : n}, i ≠ i₀ → j ≠ j₀ → ∀ z : F, τ i₀ j z = τ i₀ j₀ z := fun hi hj z ↦ by
    simpa [hτ_one_off hi hj, hτ_col1 _] using (hτ_minor hi.symm hj.symm z 1 1 1).symm
  have hτ_col_eq : ∀ {i j : n}, i ≠ i₀ → j ≠ j₀ → ∀ z : F, τ i j₀ z = τ i₀ j₀ z := fun hi hj z ↦ by
    simpa [hτ_one_off hi hj, hτ_row1 _] using (hτ_minor hi.symm hj.symm 1 1 z 1).symm
  have hτ_mul_off : ∀ {i j : n}, i ≠ i₀ → j ≠ j₀ → ∀ x y : F,
      τ i j (x * y) = τ i₀ j₀ x * τ i₀ j₀ y := by
    intro i j hi hj x y
    have hm := hτ_minor hi.symm hj.symm 1 x 1 y
    simp only [one_mul, mul_one, hτ_row1 j₀, hτ_row_eq hi hj y, hτ_col_eq hi hj x] at hm
    linear_combination hm
  obtain ⟨i₁, hi₁⟩ := exists_ne i₀
  obtain ⟨j₁, hj₁⟩ := exists_ne j₀
  have hτ_eq_all : ∀ (i j : n) (x : F), τ i j x = τ i₀ j₀ x := by
    intro i j x
    by_cases hi : i = i₀
    · subst hi
      by_cases hj : j = j₀
      · subst hj; rfl
      · exact hτ_row_eq hi₁ hj x
    · by_cases hj : j = j₀
      · subst hj; exact hτ_col_eq hi hj₁ x
      · simpa [hτ_row1 j₀] using hτ_mul_off hi hj x 1
  have hφ_mul : ∀ x y : F, τ i₀ j₀ (x * y) = τ i₀ j₀ x * τ i₀ j₀ y := fun x y ↦ by
    rw [← hτ_eq_all i₁ j₁ (x * y), hτ_mul_off hi₁ hj₁ x y]
  have hφ_bij : Function.Bijective (τ i₀ j₀) := by
    refine ⟨fun x y hxy ↦ ?_, fun w ↦ ?_⟩
    · simp only [hτ_apply] at hxy
      exact hinj i₀ j₀
        (mul_left_cancel₀ (hd₁_ne i₀) (mul_right_cancel₀ (hd₂_ne j₀) hxy))
    · obtain ⟨x, hx⟩ := hsurj i₀ j₀ ((d₁ i₀)⁻¹ * w * (d₂ j₀)⁻¹)
      refine ⟨x, ?_⟩
      simp only [hτ_apply, hx]
      calc d₁ i₀ * ((d₁ i₀)⁻¹ * w * (d₂ j₀)⁻¹) * d₂ j₀
          = (d₁ i₀ * (d₁ i₀)⁻¹) * w * ((d₂ j₀)⁻¹ * d₂ j₀) := by ring
        _ = w := by rw [mul_inv_cancel₀ (hd₁_ne i₀), inv_mul_cancel₀ (hd₂_ne j₀)]; ring
  let φHom : F →+* F :=
    { toFun := τ i₀ j₀
      map_one' := hτ_row1 j₀
      map_mul' := hφ_mul
      map_zero' := (τ i₀ j₀).map_zero
      map_add' := (τ i₀ j₀).map_add }
  let φ : F ≃+* F := RingEquiv.ofBijective φHom hφ_bij
  let D₁ : Matrix n n F := diagonal fun i ↦ (d₁ i)⁻¹
  let D₂ : Matrix n n F := diagonal fun j ↦ (d₂ j)⁻¹
  have hD₁_unit : IsUnit D₁ :=
    (isUnit_iff_isUnit_det _).mpr (by
      rw [det_diagonal]
      exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ inv_ne_zero (hd₁_ne i)))
  have hD₂_unit : IsUnit D₂ :=
    (isUnit_iff_isUnit_det _).mpr (by
      rw [det_diagonal]
      exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ inv_ne_zero (hd₂_ne j)))
  refine ⟨φ, D₁, D₂, hD₁_unit, hD₂_unit, fun A ↦ ?_⟩
  ext i j
  have hφ_entry : φ (A i j) = d₁ i * σ i j (A i j) * d₂ j := by
    change τ i₀ j₀ (A i j) = _
    rw [← hτ_eq_all i j (A i j), hτ_apply]
  simp only [D₁, D₂, diagonal_mul, mul_diagonal, of_apply, Matrix.map_apply, hφ_entry]
  calc σ i j (A i j)
      = ((d₁ i)⁻¹ * d₁ i) * σ i j (A i j) * (d₂ j * (d₂ j)⁻¹) := by
        rw [inv_mul_cancel₀ (hd₁_ne i), mul_inv_cancel₀ (hd₂_ne j), one_mul, mul_one]
    _ = (d₁ i)⁻¹ * (d₁ i * σ i j (A i j) * d₂ j) * (d₂ j)⁻¹ := by ring

/-- **Omladič–Šemrl–Lim additive rank-one nonincreasing surjection theorem**: over any field `F`
and finite index type `n` with `2 ≤ Fintype.card n`, every surjective additive homomorphism
`Ψ : Matrix n n F →+ Matrix n n F` satisfying `R.rank ≤ 1 → (Ψ R).rank ≤ 1` has the standard form
`Ψ A = P * A.map σ * Q` for all `A` or `Ψ A = P * Aᵀ.map σ * Q` for all `A`, where `σ : F ≃+* F` is
a field automorphism and `P, Q : Matrix n n F` are invertible matrices. -/
theorem exists_ringEquiv_and_mul_map_mul_or_transpose_of_rank_le_one
    (hn : 2 ≤ Fintype.card n) {Ψ : Matrix n n F →+ Matrix n n F}
    (hsurj : Function.Surjective Ψ)
    (hrank : ∀ R : Matrix n n F, R.rank ≤ 1 → (Ψ R).rank ≤ 1) :
    ∃ (σ : F ≃+* F) (P Q : Matrix n n F), IsUnit P ∧ IsUnit Q ∧
      ((∀ A : Matrix n n F, Ψ A = P * A.map σ * Q) ∨
       (∀ A : Matrix n n F, Ψ A = P * Aᵀ.map σ * Q)) := by
  have hrow_rank : ∀ i : n, ∀ M ∈ rowRankOneSubgroup Ψ i, M.rank ≤ 1 := by
    intro i M hM
    obtain ⟨y, rfl⟩ := mem_rowRankOneSubgroup_iff.mp hM
    exact hrank _ (rank_vecMulVec_le _ _)
  have hdirect : ∀ {Φ : Matrix n n F →+ Matrix n n F},
      Function.Surjective Φ →
      (∀ R : Matrix n n F, R.rank ≤ 1 → (Φ R).rank ≤ 1) →
      (∃ u : n → n → F, LinearIndependent F u ∧
        ∀ i : n, Submodule.span F (rowRankOneSubgroup Φ i : Set (Matrix n n F)) = lSub (u i)) →
      ∃ (σ : F ≃+* F) (P Q : Matrix n n F), IsUnit P ∧ IsUnit Q ∧
        ∀ A : Matrix n n F, Φ A = P * A.map σ * Q := by
    rintro Φ hΦ_surj hΦ_rank ⟨u, hu, hΦ_row⟩
    obtain ⟨v, hv, hΦ_col⟩ := exists_col_rSub_of_row_lSub hn hΦ_surj hΦ_rank hu hΦ_row
    obtain ⟨P₀, Q₀, σ₀, hP₀, hQ₀, hσ₀_surj, hσ₀_rank, hΦ_eq⟩ :=
      exists_entrywise_surjective_of_row_lSub_col_rSub hΦ_surj hΦ_rank hu hv
        (fun i ↦ hΦ_row i ▸ Submodule.subset_span)
        (fun j ↦ hΦ_col j ▸ Submodule.subset_span)
    obtain ⟨φ, D₁, D₂, hD₁, hD₂, hσ₀_eq⟩ :=
      exists_ringEquiv_of_entrywise hn σ₀ hσ₀_surj hσ₀_rank
    refine ⟨φ, P₀ * D₁, D₂ * Q₀, hP₀.mul hD₁, hD₂.mul hQ₀, fun A ↦ ?_⟩
    rw [hΦ_eq A, hσ₀_eq A]
    simp [Matrix.mul_assoc]
  rcases family_span_eq_lSub_or_rSub hn (rowRankOneSubgroup Ψ) hrow_rank
      (iSup_span_rowRankOneSubgroup_eq_top hsurj) with hL | ⟨v, hv, hR⟩
  · obtain ⟨σ, P, Q, hP, hQ, hΨ⟩ := hdirect hsurj hrank hL
    exact ⟨σ, P, Q, hP, hQ, Or.inl hΨ⟩
  · let Ψt : Matrix n n F →+ Matrix n n F :=
      { toFun := fun A ↦ (Ψ A)ᵀ
        map_zero' := by simp
        map_add' := fun A B ↦ by simp }
    have hΨt_surj : Function.Surjective Ψt := fun B ↦ by
      obtain ⟨A, hA⟩ := hsurj Bᵀ
      exact ⟨A, by change (Ψ A)ᵀ = B; rw [hA, transpose_transpose]⟩
    have hΨt_rank : ∀ R : Matrix n n F, R.rank ≤ 1 → (Ψt R).rank ≤ 1 := fun R hR ↦ by
      change (Ψ R)ᵀ.rank ≤ 1; rw [rank_transpose]; exact hrank R hR
    have hΨt_row : ∀ i : n,
        Submodule.span F (rowRankOneSubgroup Ψt i : Set (Matrix n n F)) = lSub (v i) := by
      intro i
      let trLin : Matrix n n F →ₗ[F] Matrix n n F := (transposeLinearEquiv n n F F).toLinearMap
      have himg : (rowRankOneSubgroup Ψt i : Set (Matrix n n F)) =
          trLin '' (rowRankOneSubgroup Ψ i : Set (Matrix n n F)) := by
        ext M
        simp only [SetLike.mem_coe, mem_rowRankOneSubgroup_iff, Set.mem_image, trLin]
        exact ⟨fun ⟨y, hy⟩ ↦ ⟨Ψ (vecMulVec (Pi.single i 1) y), ⟨y, rfl⟩, hy⟩,
          fun ⟨_, ⟨y, rfl⟩, hy⟩ ↦ ⟨y, hy⟩⟩
      have htr_rSub : Submodule.map trLin (rSub (v i)) = lSub (v i) := by
        ext M
        simp only [Submodule.mem_map, trLin, mem_rSub_iff, mem_lSub_iff]
        exact ⟨fun ⟨_, ⟨x, rfl⟩, hM⟩ ↦ ⟨x, hM.symm.trans (transpose_vecMulVec x (v i))⟩,
          fun ⟨x, hM⟩ ↦ ⟨vecMulVec x (v i), ⟨x, rfl⟩, (transpose_vecMulVec x (v i)).trans hM.symm⟩⟩
      rw [himg, ← Submodule.map_span, hR i, htr_rSub]
    obtain ⟨σ, P, Q, hP, hQ, hΨt⟩ := hdirect hΨt_surj hΨt_rank ⟨v, hv, hΨt_row⟩
    refine ⟨σ, Qᵀ, Pᵀ, (isUnit_transpose Q).mpr hQ, (isUnit_transpose P).mpr hP,
      Or.inr fun A ↦ ?_⟩
    have hA := congrArg transpose (hΨt A)
    change (Ψ A)ᵀᵀ = (P * A.map σ * Q)ᵀ at hA
    have htm : (A.map σ)ᵀ = Aᵀ.map σ := by ext i j; rfl
    rw [transpose_transpose, transpose_mul, transpose_mul, htm, ← Matrix.mul_assoc] at hA
    exact hA

/-- **Omladič–Šemrl–Lim additive rank-one nonincreasing surjection theorem (ring-homomorphism
form)**: over any field `F` and finite index type `n` with `2 ≤ Fintype.card n`, every surjective
additive homomorphism `Ψ : Matrix n n F →+ Matrix n n F` satisfying `R.rank ≤ 1 → (Ψ R).rank ≤ 1`
has the form `Ψ A = P * A.map σ * Q` or `Ψ A = P * Aᵀ.map σ * Q` for a ring homomorphism
`σ : F →+* F` and invertible matrices `P, Q : Matrix n n F`. -/
theorem exists_ringHom_and_mul_map_mul_or_transpose_of_rank_le_one
    (hn : 2 ≤ Fintype.card n) {Ψ : Matrix n n F →+ Matrix n n F}
    (hsurj : Function.Surjective Ψ)
    (hrank : ∀ R : Matrix n n F, R.rank ≤ 1 → (Ψ R).rank ≤ 1) :
    ∃ (σ : F →+* F) (P Q : Matrix n n F), IsUnit P ∧ IsUnit Q ∧
      ((∀ A : Matrix n n F, Ψ A = P * A.map σ * Q) ∨
       (∀ A : Matrix n n F, Ψ A = P * Aᵀ.map σ * Q)) := by
  obtain ⟨σ, P, Q, hP, hQ, hform⟩ :=
    exists_ringEquiv_and_mul_map_mul_or_transpose_of_rank_le_one hn hsurj hrank
  exact ⟨σ.toRingHom, P, Q, hP, hQ, hform⟩

end Classification

/-! ### Sharpness at `1 × 1` -/

section Sharpness

/-- **Sharpness of `2 ≤ Fintype.card n` at `card n = 1` for additive rank-one surjections**: on
`Matrix (Fin 1) (Fin 1) ℂ`, the entrywise additive equivalence `z ↦ 2 * z + star z` preserves
`rank ≤ 1`, yet it has neither form `A ↦ P * A.map σ * Q` nor `A ↦ P * Aᵀ.map σ * Q` for any ring
endomorphism `σ : ℂ →+* ℂ` and matrices `P, Q : Matrix (Fin 1) (Fin 1) ℂ`. -/
theorem exists_addEquiv_rank_le_one_not_standard_fin_one :
    ∃ Ψ : Matrix (Fin 1) (Fin 1) ℂ ≃+ Matrix (Fin 1) (Fin 1) ℂ,
      (∀ R : Matrix (Fin 1) (Fin 1) ℂ, R.rank ≤ 1 → (Ψ R).rank ≤ 1) ∧
      ¬ ∃ (σ : ℂ →+* ℂ) (P Q : Matrix (Fin 1) (Fin 1) ℂ),
        ((∀ A : Matrix (Fin 1) (Fin 1) ℂ, Ψ A = P * A.map σ * Q) ∨
         (∀ A : Matrix (Fin 1) (Fin 1) ℂ, Ψ A = P * Aᵀ.map σ * Q)) := by
  let f : ℂ ≃+ ℂ :=
    { toFun := fun z ↦ 2 * z + star z
      invFun := fun w ↦ (2 / 3 : ℂ) * w - (1 / 3 : ℂ) * star w
      left_inv := fun z ↦ by
        dsimp only
        have hst : star (2 * z + star z) = 2 * star z + z := by simp
        rw [hst]; ring
      right_inv := fun w ↦ by
        dsimp only
        have hst : star ((2 / 3 : ℂ) * w - (1 / 3 : ℂ) * star w) =
            (2 / 3 : ℂ) * star w - (1 / 3 : ℂ) * w := by
          simp [star_sub, star_mul', star_div₀]
        rw [hst]; ring
      map_add' := fun z w ↦ by simp; ring }
  let Ψ : Matrix (Fin 1) (Fin 1) ℂ ≃+ Matrix (Fin 1) (Fin 1) ℂ :=
    { toFun := fun A ↦ of fun i j ↦ f (A i j)
      invFun := fun B ↦ of fun i j ↦ f.symm (B i j)
      left_inv := fun A ↦ by ext i j; simp
      right_inv := fun B ↦ by ext i j; simp
      map_add' := fun A B ↦ by ext i j; simp [map_add] }
  refine ⟨Ψ, fun R _ ↦ (Ψ R).rank_le_card_width.trans (by simp), ?_⟩
  rintro ⟨σ, P, Q, hform⟩
  have hentry : ∀ A : Matrix (Fin 1) (Fin 1) ℂ,
      2 * A 0 0 + star (A 0 0) = P 0 0 * σ (A 0 0) * Q 0 0 := fun A ↦ by
    rcases hform with hstd | htr
    · simpa [Ψ, f, Matrix.mul_apply] using congrFun (congrFun (hstd A) 0) 0
    · simpa [Ψ, f, Matrix.mul_apply] using congrFun (congrFun (htr A) 0) 0
  have h1 := hentry 1
  simp only [Matrix.one_apply_eq, mul_one, star_one, map_one] at h1
  have hPQ : P 0 0 * Q 0 0 = 3 := by linear_combination -h1
  have hI := hentry (Complex.I • 1)
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hI
  have hLHS : 2 * Complex.I + star Complex.I = Complex.I := by
    apply Complex.ext
    · simp
    · simp; norm_num
  rw [hLHS, show P 0 0 * σ Complex.I * Q 0 0 = (P 0 0 * Q 0 0) * σ Complex.I by ring, hPQ] at hI
  have hsq := congrArg (fun z : ℂ ↦ z ^ 2) hI
  have hσI_sq : σ Complex.I ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hbad : (-1 : ℂ) = -9 := by
    calc (-1 : ℂ) = Complex.I ^ 2 := Complex.I_sq.symm
      _ = (3 * σ Complex.I) ^ 2 := hsq
      _ = 9 * σ Complex.I ^ 2 := by ring
      _ = -9 := by rw [hσI_sq]; ring
  norm_num at hbad

end Sharpness

end Matrix
