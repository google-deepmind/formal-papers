module

public import PaperLib.Combinatorics.Matroid.Representable
public import PaperLib.Combinatorics.StructuralDecomposition.CamionSigning

import Mathlib.LinearAlgebra.Matrix.Nonsingular

/-!
# Standard Reduced Matrix Representations, Base Determinants, and Tucker Pivoting

This module develops Oxley's standard reduced-representation theory $M[I_r \mid A]$ on `r ⊕ c`
for a matrix `A : Matrix r c K` over a division ring or field `K`, including the nonsingular
submatrix base criterion, single-element exchange sets, loop and coloop criteria, existence of
reduced representations, Tucker matrix pivoting, and elementary minor isomorphisms.

## Main declarations

- `Matrix.reducedCols`, `Matroid.reducedVectorMatroid`, `Matroid.reducedVectorMatroidReindexIso`:
  the standard `[I | A]` column matrix, its vector matroid on `r ⊕ c`, rank/base/representability
  APIs, and reindexing isomorphisms.
- `Matroid.reducedVectorMatroid_isBase_iff_exists_equiv_det_ne_zero`,
  `Matroid.reducedVectorMatroid_isBase_iff_exists_embedding_det_ne_zero`,
  `Matroid.reducedVectorMatroid_eq_iff_forall_submatrix_det_ne_zero`,
  `Matroid.reducedVectorMatroid_isBase_iff_of_ne_singleExchangeSet_iff`: nonsingular submatrix
  base characterization and determinantal comparison theorems over arbitrary fields.
- `Matroid.singleExchangeSet`, `Matroid.reducedVectorMatroid_isBase_singleExchangeSet_iff`,
  `Matroid.reducedVectorMatroid_loopless_iff`, `Matroid.reducedVectorMatroid_isColoop_inl_iff`,
  `Matroid.IsRepresentableOver.exists_eq_reducedVectorMatroid`,
  `Matroid.IsRepresentableOver.exists_reducedVectorMatroid_iso`: single-element exchange sets,
  loop/coloop characterizations, and existence of standard reduced representations.
- `Matrix.tuckerPivot`, `Matrix.tuckerPivot_involutive`, `Matrix.tuckerPivot_zmod2_eq_binPivot`,
  `Matroid.pivotSwap`, `Matroid.reducedVectorMatroidPivotIso`,
  `Matroid.reducedVectorMatroidContractInlIso`, `Matroid.reducedVectorMatroidDeleteInrIso`:
  Tucker matrix pivoting and elementary contraction/deletion isomorphisms.

## References

* Suyoung Choi, Mathieu Vallée, *Complement minimally non-totally unimodular matrices*,
  arXiv:2608.08334 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Function Submodule Matrix

/-! ### 1. Standard Reduced Matrix `[I | A]` and Reduced Vector Matroid -/

namespace Matrix

section ReducedCols

variable {r c R : Type*} [Zero R] [One R] [DecidableEq r]

/-- The standard reduced matrix `[I | A]` on row index `r` and column index `r ⊕ c`, whose left
block is the identity matrix and whose right block is `A`. -/
def reducedCols (A : Matrix r c R) : Matrix r (r ⊕ c) R := Matrix.fromCols (1 : Matrix r r R) A

/-- Unfolded definition of `Matrix.reducedCols`. -/
lemma reducedCols_def (A : Matrix r c R) :
    A.reducedCols = Matrix.fromCols (1 : Matrix r r R) A := rfl

@[simp, grind =] lemma reducedCols_inl (A : Matrix r c R) (i k : r) :
    A.reducedCols i (Sum.inl k) = if i = k then 1 else 0 := by
  simp [reducedCols_def, Matrix.one_apply]

@[simp, grind =] lemma reducedCols_inr (A : Matrix r c R) (i : r) (j : c) :
    A.reducedCols i (Sum.inr j) = A i j := by simp [reducedCols_def]

@[simp, grind =] lemma reducedCols_col_inl (A : Matrix r c R) (k : r) :
    A.reducedCols.col (Sum.inl k) = Pi.single k 1 := by ext i; simp [col_apply, Pi.single_apply]

@[simp, grind =] lemma reducedCols_col_inr (A : Matrix r c R) (j : c) :
    A.reducedCols.col (Sum.inr j) = A.col j := by ext i; simp [col_apply]

/-- Reindexing rows by an equivalence `er` and columns by `ec` commutes with `reducedCols`. -/
lemma reducedCols_submatrix {r' c' : Type*} [DecidableEq r'] (A : Matrix r c R)
    (er : r' ≃ r) (ec : c' → c) :
    (A.submatrix er ec).reducedCols = A.reducedCols.submatrix er (Sum.map er ec) := by
  ext i (k | j) <;> simp [er.injective.eq_iff]

end ReducedCols

end Matrix

namespace Matroid

private def subtypeEquivOfEq {α : Type*} {s t : Set α} (h : s = t) : s ≃ t :=
  ⟨fun x ↦ ⟨x.val, h ▸ x.property⟩, fun y ↦ ⟨y.val, h.symm ▸ y.property⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma vectorMatroid_univ_mapEquiv_of_linearEquiv {K V W α β : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] {v : α → V} {w : β → W}
    (e : α ≃ β) (L : V ≃ₗ[K] W) (hL : ∀ a, L (v a) = w (e a)) :
    (vectorMatroid K v Set.univ).mapEquiv e = vectorMatroid K w Set.univ := by
  refine ext_indep (by simp) fun J _ ↦ ?_
  rw [mapEquiv_indep_iff, vectorMatroid_indep_iff, vectorMatroid_indep_iff,
    and_iff_right (subset_univ _), and_iff_right (subset_univ _)]
  let g : (e.symm '' J : Set α) ≃ J :=
    { toFun := fun x ↦
        ⟨e x.val, by rcases x.property with ⟨_, hbJ, h⟩; rwa [← h, e.apply_symm_apply]⟩
      invFun := fun y ↦ ⟨e.symm y.val, ⟨y.val, y.property, rfl⟩⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val) }
  have hcomp :
      (fun y : J ↦ w y.val) ∘ g = L.toLinearMap ∘ (fun x : (e.symm '' J : Set α) ↦ v x.val) :=
    funext fun x ↦ (hL x.val).symm
  rw [← linearIndependent_equiv g, hcomp, LinearMap.linearIndependent_iff L.toLinearMap L.ker]

private lemma iso_ofEquiv_univ_image {α β : Type*} {M : Matroid α} {N : Matroid β}
    {f : α ≃ β} (h : M.mapEquiv f = N) (hM : M.E = Set.univ) (X : Set α) :
    (Iso.ofEquiv h).image X = f '' X := by
  have hto : ∀ x : M.E, ((Iso.ofEquiv h).toEquiv x : β) = f x.val := fun _ ↦ rfl
  ext y; rw [Iso.image_def]
  exact ⟨fun ⟨_, ⟨⟨a, ha⟩, haX, hfa⟩, hy⟩ ↦
      ⟨a, haX, (hto ⟨a, ha⟩).symm.trans ((congr_arg Subtype.val hfa).trans hy)⟩,
    fun ⟨a, haX, hy⟩ ↦ ⟨⟨f a, by rw [← h]; simp [hM]⟩,
      ⟨⟨a, hM ▸ mem_univ _⟩, haX, Subtype.ext (hto _)⟩, hy⟩⟩

section ReducedVectorMatroid

variable (K : Type*) [DivisionRing K] {r c : Type*} [DecidableEq r]

/-- The reduced vector matroid $M[I_r \mid A]$ on `r ⊕ c` represented over a division ring `K` by
the columns of `A.reducedCols`. -/
def reducedVectorMatroid (A : Matrix r c K) : Matroid (r ⊕ c) :=
  vectorMatroid K (fun e i ↦ A.reducedCols i e) Set.univ

/-- Unfolded definition of `Matroid.reducedVectorMatroid`. -/
lemma reducedVectorMatroid_def (A : Matrix r c K) :
    reducedVectorMatroid K A = vectorMatroid K (fun e i ↦ A.reducedCols i e) Set.univ := rfl

@[simp, grind =] lemma reducedVectorMatroid_ground (A : Matrix r c K) :
    (reducedVectorMatroid K A).E = Set.univ := rfl

@[simp, grind =] lemma reducedVectorMatroid_indep_iff (A : Matrix r c K) {I : Set (r ⊕ c)} :
    (reducedVectorMatroid K A).Indep I ↔
      LinearIndependent K (fun x : I ↦ A.reducedCols.col x.val) := by
  rw [reducedVectorMatroid_def, vectorMatroid_indep_iff, and_iff_right (subset_univ I)]; rfl

/-- Every reduced vector matroid on finite index types `r` and `c` is a finite matroid. -/
instance instFiniteReducedVectorMatroid [Finite r] [Finite c] (A : Matrix r c K) :
    (reducedVectorMatroid K A).Finite := ⟨Set.toFinite _⟩

/-- Every reduced vector matroid with finitely many rows has finite rank. -/
instance instRankFiniteReducedVectorMatroid [Finite r] (A : Matrix r c K) :
    RankFinite (reducedVectorMatroid K A) := by rw [reducedVectorMatroid_def]; infer_instance

/-- Every reduced vector matroid over `K` is linearly representable over `K`. -/
theorem reducedVectorMatroid_isRepresentableOver (A : Matrix r c K) :
    (reducedVectorMatroid K A).IsRepresentableOver K := vectorMatroid_isRepresentableOver K _ _

/-- When `r` is finite, `Set.range Sum.inl` is a base of `reducedVectorMatroid K A`. -/
theorem reducedVectorMatroid_isBase_range_inl [Finite r] (A : Matrix r c K) :
    (reducedVectorMatroid K A).IsBase (Set.range Sum.inl) := by
  have := Fintype.ofFinite r
  have hind : (reducedVectorMatroid K A).Indep (Set.range Sum.inl) := by
    rw [reducedVectorMatroid_indep_iff,
      ← linearIndependent_equiv (Equiv.ofInjective Sum.inl Sum.inl_injective),
      show (fun x : Set.range (Sum.inl : r → r ⊕ c) ↦ A.reducedCols.col x.val) ∘
        Equiv.ofInjective Sum.inl Sum.inl_injective = ⇑(Pi.basisFun K r) by
          ext i k; simp [Pi.basisFun_apply, Pi.single_apply]]
    exact (Pi.basisFun K r).linearIndependent
  refine hind.isBase_of_ground_subset_closure fun x _ ↦ ?_
  rw [reducedVectorMatroid_def, mem_vectorMatroid_closure_iff, inter_univ]
  refine ⟨mem_univ x, ?_⟩
  rw [← Set.range_comp, show ((fun e i ↦ A.reducedCols i e) ∘ Sum.inl) = ⇑(Pi.basisFun K r) by
    funext k; ext i; simp [Pi.basisFun_apply, Pi.single_apply], (Pi.basisFun K r).span_eq]
  exact Submodule.mem_top

/-- The natural-number rank of `reducedVectorMatroid K A` equals `Fintype.card r`. -/
@[simp, grind =] theorem reducedVectorMatroid_rank [Fintype r] (A : Matrix r c K) :
    (reducedVectorMatroid K A).rank = Fintype.card r := by
  rw [← (reducedVectorMatroid_isBase_range_inl K A).ncard_eq_rank,
    ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card]

/-- The ground-set cardinality of `reducedVectorMatroid K A` is `|r| + |c|`. -/
theorem reducedVectorMatroid_ncard_ground [Fintype r] [Fintype c] (A : Matrix r c K) :
    (reducedVectorMatroid K A).E.ncard = Fintype.card r + Fintype.card c := by
  rw [reducedVectorMatroid_ground, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_sum]

/-- Transporting `reducedVectorMatroid K (A.submatrix er ec)` along `Equiv.sumCongr er ec`
recovers `reducedVectorMatroid K A`. -/
theorem reducedVectorMatroid_submatrix_mapEquiv {r' c' : Type*} [DecidableEq r']
    (A : Matrix r c K) (er : r' ≃ r) (ec : c' ≃ c) :
    (reducedVectorMatroid K (A.submatrix er ec)).mapEquiv (Equiv.sumCongr er ec) =
      reducedVectorMatroid K A :=
  vectorMatroid_univ_mapEquiv_of_linearEquiv (Equiv.sumCongr er ec)
    (LinearEquiv.funCongrLeft K K er.symm) fun e ↦ by
      ext i; cases e with | inl k' => simp [er.symm_apply_eq] | inr j' => simp

/-- Reindexing rows by `er : r' ≃ r` and columns by `ec : c' ≃ c` induces a canonical matroid
isomorphism from `reducedVectorMatroid K (A.submatrix er ec)` to `reducedVectorMatroid K A`. -/
def reducedVectorMatroidReindexIso {r' c' : Type*} [DecidableEq r']
    (A : Matrix r c K) (er : r' ≃ r) (ec : c' ≃ c) :
    (reducedVectorMatroid K (A.submatrix er ec)).Iso (reducedVectorMatroid K A) :=
  Iso.ofEquiv (reducedVectorMatroid_submatrix_mapEquiv K A er ec)

/-- Unfolded definition of `Matroid.reducedVectorMatroidReindexIso`. -/
lemma reducedVectorMatroidReindexIso_def {r' c' : Type*} [DecidableEq r']
    (A : Matrix r c K) (er : r' ≃ r) (ec : c' ≃ c) :
    reducedVectorMatroidReindexIso K A er ec =
      Iso.ofEquiv (reducedVectorMatroid_submatrix_mapEquiv K A er ec) := rfl

@[grind =] lemma reducedVectorMatroidReindexIso_apply {r' c' : Type*} [DecidableEq r']
    (A : Matrix r c K) (er : r' ≃ r) (ec : c' ≃ c)
    (x : (reducedVectorMatroid K (A.submatrix er ec)).E) :
    ((reducedVectorMatroidReindexIso K A er ec).toEquiv x : r ⊕ c) =
      Equiv.sumCongr er ec x.val := rfl

@[grind =] lemma reducedVectorMatroidReindexIso_symm_apply {r' c' : Type*} [DecidableEq r']
    (A : Matrix r c K) (er : r' ≃ r) (ec : c' ≃ c) (y : (reducedVectorMatroid K A).E) :
    ((reducedVectorMatroidReindexIso K A er ec).toEquiv.symm y : r' ⊕ c') =
      (Equiv.sumCongr er ec).symm y.val := rfl

@[simp, grind =] lemma reducedVectorMatroidReindexIso_image {r' c' : Type*} [DecidableEq r']
    (A : Matrix r c K) (er : r' ≃ r) (ec : c' ≃ c) (X : Set (r' ⊕ c')) :
    (reducedVectorMatroidReindexIso K A er ec).image X = Equiv.sumCongr er ec '' X :=
  iso_ofEquiv_univ_image (reducedVectorMatroid_submatrix_mapEquiv K A er ec) rfl X

end ReducedVectorMatroid

/-- Every reduced vector matroid over `ZMod 2` is binary. -/
theorem reducedVectorMatroid_isBinary {r c : Type*} [DecidableEq r] (A : Matrix r c (ZMod 2)) :
    (reducedVectorMatroid (ZMod 2) A).IsBinary := reducedVectorMatroid_isRepresentableOver _ A

/-! ### 2. Nonsingular Submatrix Base Criterion, Exchange Sets, Loops/Coloops, and Existence -/

section SingleExchangeSet

variable {r c : Type*}

/-- The single-element exchange set `(Sum.inl '' {i₀}ᶜ) ∪ {Sum.inr j₀}` obtained from
`Set.range Sum.inl` by removing `Sum.inl i₀` and inserting `Sum.inr j₀`. -/
def singleExchangeSet (i₀ : r) (j₀ : c) : Set (r ⊕ c) :=
  {e | (∃ i ≠ i₀, e = Sum.inl i) ∨ e = Sum.inr j₀}

/-- Unfolded definition of `Matroid.singleExchangeSet`. -/
lemma singleExchangeSet_def (i₀ : r) (j₀ : c) :
    singleExchangeSet i₀ j₀ = {e | (∃ i ≠ i₀, e = Sum.inl i) ∨ e = Sum.inr j₀} := rfl

lemma mem_singleExchangeSet_iff {i₀ : r} {j₀ : c} {e : r ⊕ c} :
    e ∈ singleExchangeSet i₀ j₀ ↔ (∃ i ≠ i₀, e = Sum.inl i) ∨ e = Sum.inr j₀ := Iff.rfl

@[simp, grind =] lemma inl_mem_singleExchangeSet_iff (i₀ i : r) (j₀ : c) :
    Sum.inl i ∈ singleExchangeSet i₀ j₀ ↔ i ≠ i₀ := by simp [singleExchangeSet_def]

@[simp, grind =] lemma inr_mem_singleExchangeSet_iff (i₀ : r) (j₀ j : c) :
    Sum.inr j ∈ singleExchangeSet i₀ j₀ ↔ j = j₀ := by simp [singleExchangeSet_def]

/-- `B = singleExchangeSet i₀ j₀` iff its missing rows are `{i₀}` and chosen columns `{j₀}`. -/
lemma eq_singleExchangeSet_iff {i₀ : r} {j₀ : c} {B : Set (r ⊕ c)} :
    B = singleExchangeSet i₀ j₀ ↔
      {i : r | Sum.inl i ∉ B} = {i₀} ∧ {j : c | Sum.inr j ∈ B} = {j₀} := by
  refine ⟨by rintro rfl; exact ⟨by ext x; simp, by ext x; simp⟩, fun ⟨hR, hC⟩ ↦ ?_⟩
  ext (i | j)
  · have hi : Sum.inl i ∉ B ↔ i = i₀ := by simpa using Set.ext_iff.mp hR i
    rw [inl_mem_singleExchangeSet_iff]; tauto
  · simpa using Set.ext_iff.mp hC j

/-- Explicit complement of `singleExchangeSet i₀ j₀`. -/
lemma compl_singleExchangeSet (i₀ : r) (j₀ : c) :
    (singleExchangeSet i₀ j₀)ᶜ = {e | e = Sum.inl i₀ ∨ ∃ j ≠ j₀, e = Sum.inr j} := by
  ext (i | j) <;> simp [singleExchangeSet_def]

/-- The cardinality of `singleExchangeSet i₀ j₀` equals `Fintype.card r`. -/
lemma ncard_singleExchangeSet [Fintype r] (i₀ : r) (j₀ : c) :
    (singleExchangeSet i₀ j₀).ncard = Fintype.card r := by
  classical
  rw [show singleExchangeSet i₀ j₀ = insert (Sum.inr j₀) (Set.range Sum.inl \ {Sum.inl i₀}) by
      ext (i | j) <;> simp [singleExchangeSet_def, eq_comm],
    ncard_insert_of_notMem (by simp) (Set.finite_range Sum.inl).sdiff,
    ncard_sdiff_singleton_add_one (⟨i₀, rfl⟩ : Sum.inl i₀ ∈ Set.range Sum.inl)
      (Set.finite_range Sum.inl),
    ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card]

end SingleExchangeSet

section BaseCriterion

private lemma submatrix_det_ne_zero_of_range_eq {K : Type*} [Field K] {r c : Type*}
    {k k' : ℕ} {A : Matrix r c K} {f : Fin k ↪ r} {g : Fin k ↪ c}
    {f' : Fin k' ↪ r} {g' : Fin k' ↪ c}
    (hf : Set.range f = Set.range f') (hg : Set.range g = Set.range g')
    (hdet : (A.submatrix f g).det ≠ 0) : (A.submatrix f' g').det ≠ 0 := by
  have hk : k = k' := by
    simpa using Fintype.card_congr <| (Equiv.ofInjective f f.injective).trans
      ((subtypeEquivOfEq hf).trans (Equiv.ofInjective f' f'.injective).symm)
  subst hk
  let heR : Fin k ≃ Fin k := (Equiv.ofInjective f f.injective).trans
    ((subtypeEquivOfEq hf).trans (Equiv.ofInjective f' f'.injective).symm)
  let heC : Fin k ≃ Fin k := (Equiv.ofInjective g g.injective).trans
    ((subtypeEquivOfEq hg).trans (Equiv.ofInjective g' g'.injective).symm)
  have hsub : A.submatrix f g =
      ((A.submatrix f' g').submatrix id (heR.symm.trans heC)).submatrix heR heR := by
    ext i j
    have hfeq : f' (heR i) = f i :=
      congr_arg Subtype.val ((Equiv.ofInjective f' f'.injective).apply_symm_apply _)
    have hgeq : g' (heC j) = g j :=
      congr_arg Subtype.val ((Equiv.ofInjective g' g'.injective).apply_symm_apply _)
    simp [hfeq, hgeq]
  rw [hsub, Matrix.det_submatrix_equiv_self heR, Matrix.det_permute'] at hdet
  exact right_ne_zero_of_mul hdet

/-- **Oxley's Nonsingular Submatrix Base Criterion (Equivalence Form)**: over a field `K` with
finite row index type `r`, a subset `B : Set (r ⊕ c)` is a base of `reducedVectorMatroid K A` if
and only if there is a bijection `e` between `{i | Sum.inl i ∉ B}` and `{j | Sum.inr j ∈ B}`
whose corresponding submatrix of `A` has nonzero determinant. -/
theorem reducedVectorMatroid_isBase_iff_exists_equiv_det_ne_zero
    {K : Type*} [Field K] {r c : Type*} [Finite r] [DecidableEq r]
    (A : Matrix r c K) (B : Set (r ⊕ c)) [Fintype {i : r // Sum.inl i ∉ B}] :
    (reducedVectorMatroid K A).IsBase B ↔
      ∃ e : {i : r // Sum.inl i ∉ B} ≃ {j : c // Sum.inr j ∈ B},
        (A.submatrix Subtype.val (Subtype.val ∘ e)).det ≠ 0 := by
  classical
  have := Fintype.ofFinite r
  let R_in := {i : r // Sum.inl i ∈ B}
  let R_out := {i : r // Sum.inl i ∉ B}
  let C_in := {j : c // Sum.inr j ∈ B}
  let σ : (R_in ⊕ R_out) ≃ r :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun i ↦ if hi : Sum.inl i ∈ B then Sum.inl ⟨i, hi⟩ else Sum.inr ⟨i, hi⟩
      left_inv := fun x ↦ by rcases x with ⟨i, hi⟩ | ⟨i, hi⟩ <;> simp [hi]
      right_inv := fun i ↦ by by_cases hi : Sum.inl i ∈ B <;> simp [hi] }
  let eB_part : (R_in ⊕ C_in) ≃ B :=
    { toFun := Sum.elim (fun i ↦ ⟨Sum.inl i.val, i.property⟩) (fun j ↦ ⟨Sum.inr j.val, j.property⟩)
      invFun := fun
        | ⟨Sum.inl i, hi⟩ => Sum.inl ⟨i, hi⟩ | ⟨Sum.inr j, hj⟩ => Sum.inr ⟨j, hj⟩
      left_inv := fun x ↦ by rcases x with ⟨i, hi⟩ | ⟨j, hj⟩ <;> rfl
      right_inv := fun b ↦ by rcases b with ⟨i | j, hb⟩ <;> rfl }
  have hdet_of_equiv (e : R_out ≃ C_in) : (reducedVectorMatroid K A).Indep B ↔
      (A.submatrix Subtype.val (Subtype.val ∘ e)).det ≠ 0 := by
    let τ : (R_in ⊕ R_out) ≃ B := (Equiv.sumCongr (Equiv.refl R_in) e).trans eB_part
    let M : Matrix r r K := Matrix.of fun i k ↦ A.reducedCols i (τ (σ.symm k)).val
    have hMblock : M.submatrix σ σ = Matrix.fromBlocks (1 : Matrix R_in R_in K)
        (Matrix.of fun (i : R_in) (k : R_out) ↦ A i.val (e k).val)
        (0 : Matrix R_out R_in K) (A.submatrix Subtype.val (Subtype.val ∘ e)) := by
      ext (⟨i, hi⟩ | ⟨i, hi⟩) (⟨k, hk⟩ | ⟨k, hk⟩)
      · simp [M, τ, eB_part, σ, Matrix.one_apply, Subtype.ext_iff, hk]
      · simp [M, τ, eB_part, σ, hk]
      · simp [M, τ, eB_part, σ, hk, show i ≠ k from fun h ↦ hi (h ▸ hk)]
      · simp [M, τ, eB_part, σ, hk]
    rw [reducedVectorMatroid_indep_iff, ← linearIndependent_equiv (σ.symm.trans τ),
      show (fun b : B ↦ A.reducedCols.col b.val) ∘ (σ.symm.trans τ) = M.col by
        ext k i; simp [M, Matrix.col_apply],
      Matrix.linearIndependent_col_iff, Matrix.nonsingular_iff_det_ne_zero,
      ← Matrix.det_submatrix_equiv_self σ M, hMblock, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, one_mul]
  refine ⟨fun hB ↦ ?_, fun ⟨e, hdet⟩ ↦ ?_⟩
  · have hBfin : B.Finite := hB.finite; let _ : Fintype B := hBfin.fintype
    have _ : Finite C_in := Finite.of_injective (fun j : C_in ↦ (⟨Sum.inr j.val, j.property⟩ : B))
      fun _ _ h ↦ Subtype.ext (Sum.inr.inj (congr_arg Subtype.val h))
    let _ : Fintype C_in := Fintype.ofFinite C_in
    have h1 : Fintype.card R_in + Fintype.card R_out = Fintype.card r :=
      Fintype.card_sum.symm.trans (Fintype.card_congr σ)
    have h2 : Fintype.card R_in + Fintype.card C_in = Fintype.card B :=
      Fintype.card_sum.symm.trans (Fintype.card_congr eB_part)
    have h3 : Fintype.card B = Fintype.card r := by
      rw [← reducedVectorMatroid_rank K A, ← hB.ncard_eq_rank,
        ncard_eq_toFinset_card B hBfin, Set.Finite.card_toFinset]
    obtain ⟨e⟩ := Fintype.card_eq.mp (show Fintype.card R_out = Fintype.card C_in by omega)
    exact ⟨e, (hdet_of_equiv e).mp hB.indep⟩
  · have hind := (hdet_of_equiv e).mpr hdet
    let eBr : r ≃ B := σ.symm.trans ((Equiv.sumCongr (Equiv.refl R_in) e).trans eB_part)
    have hBfin : B.Finite := Finite.of_equiv r eBr; let _ : Fintype B := hBfin.fintype
    exact Indep.isBase_of_eRk_ge hind hBfin <| by
      rw [hind.eRk_eq_encard, ← hBfin.cast_ncard_eq, ncard_eq_toFinset_card B hBfin,
        Set.Finite.card_toFinset, ← Fintype.card_congr eBr, ← reducedVectorMatroid_rank K A,
        cast_rank_eq]

/-- **Oxley's Nonsingular Submatrix Base Criterion (`Fin`-Embedding Form)**: over a field `K` with
finite row index type `r`, `B : Set (r ⊕ c)` is a base of `reducedVectorMatroid K A` if and only
if there exist `k : ℕ` and embeddings `f : Fin k ↪ r`, `g : Fin k ↪ c` with
`Set.range f = {i | Sum.inl i ∉ B}`, `Set.range g = {j | Sum.inr j ∈ B}`, and
`(A.submatrix f g).det ≠ 0`. -/
theorem reducedVectorMatroid_isBase_iff_exists_embedding_det_ne_zero
    {K : Type*} [Field K] {r c : Type*} [Finite r] [DecidableEq r]
    (A : Matrix r c K) (B : Set (r ⊕ c)) :
    (reducedVectorMatroid K A).IsBase B ↔
      ∃ (k : ℕ) (f : Fin k ↪ r) (g : Fin k ↪ c),
        Set.range f = {i : r | Sum.inl i ∉ B} ∧ Set.range g = {j : c | Sum.inr j ∈ B} ∧
        (A.submatrix f g).det ≠ 0 := by
  classical
  have := Fintype.ofFinite r
  rw [reducedVectorMatroid_isBase_iff_exists_equiv_det_ne_zero]
  refine ⟨fun ⟨e, hdet⟩ ↦ ?_, fun ⟨k, f, g, hf, hg, hdet⟩ ↦ ?_⟩
  · let k := Fintype.card {i : r // Sum.inl i ∉ B}
    let eFin : Fin k ≃ {i : r // Sum.inl i ∉ B} := (Fintype.equivFin _).symm
    refine ⟨k, ⟨fun t ↦ (eFin t).val, Subtype.val_injective.comp eFin.injective⟩,
      ⟨fun t ↦ (e (eFin t)).val, (Subtype.val_injective.comp e.injective).comp eFin.injective⟩,
      ?_, ?_, (Matrix.det_submatrix_equiv_self eFin
        (A.submatrix Subtype.val (Subtype.val ∘ e))).symm ▸ hdet⟩
    · ext i; simp only [Set.mem_range, mem_ofPred_eq, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ (eFin t).property, fun hi ↦ ⟨eFin.symm ⟨i, hi⟩, by simp⟩⟩
    · ext j; simp only [Set.mem_range, mem_ofPred_eq, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ (e (eFin t)).property,
        fun hj ↦ ⟨eFin.symm (e.symm ⟨j, hj⟩), by simp⟩⟩
  · let eR : Fin k ≃ {i : r // Sum.inl i ∉ B} :=
      (Equiv.ofInjective f f.injective).trans (subtypeEquivOfEq hf)
    let eC : Fin k ≃ {j : c // Sum.inr j ∈ B} :=
      (Equiv.ofInjective g g.injective).trans (subtypeEquivOfEq hg)
    refine ⟨eR.symm.trans eC, ?_⟩
    rw [← Matrix.det_submatrix_equiv_self eR,
      show (A.submatrix Subtype.val (Subtype.val ∘ (eR.symm.trans eC))).submatrix eR eR =
        A.submatrix f g by ext t s; simp [eR, eC, subtypeEquivOfEq]]
    exact hdet

private lemma submatrix_det_ne_zero_of_isBase_imp
    {K₁ K₂ : Type*} [Field K₁] [Field K₂] {r c : Type*} [Finite r] [DecidableEq r]
    {A₁ : Matrix r c K₁} {A₂ : Matrix r c K₂} {k : ℕ} (f : Fin k ↪ r) (g : Fin k ↪ c)
    (himp : (reducedVectorMatroid K₁ A₁).IsBase
        ((Sum.inl '' (Set.range f)ᶜ) ∪ (Sum.inr '' Set.range g)) →
      (reducedVectorMatroid K₂ A₂).IsBase
        ((Sum.inl '' (Set.range f)ᶜ) ∪ (Sum.inr '' Set.range g)))
    (h1 : (A₁.submatrix f g).det ≠ 0) : (A₂.submatrix f g).det ≠ 0 := by
  let B : Set (r ⊕ c) := (Sum.inl '' (Set.range f)ᶜ) ∪ (Sum.inr '' Set.range g)
  have hR : {i : r | Sum.inl i ∉ B} = Set.range f := by ext i; simp [B]
  have hC : {j : c | Sum.inr j ∈ B} = Set.range g := by ext j; simp [B]
  obtain ⟨_, f', g', hf', hg', hdet'⟩ :=
    (reducedVectorMatroid_isBase_iff_exists_embedding_det_ne_zero A₂ B).mp <|
      himp ((reducedVectorMatroid_isBase_iff_exists_embedding_det_ne_zero A₁ B).mpr
        ⟨k, f, g, hR.symm, hC.symm, h1⟩)
  exact submatrix_det_ne_zero_of_range_eq (hf'.trans hR) (hg'.trans hC) hdet'

/-- Two reduced vector matroids over possibly distinct fields `K₁` and `K₂` coincide if and only
if corresponding square submatrices of `A₁` and `A₂` have the same nonvanishing determinants. -/
theorem reducedVectorMatroid_eq_iff_forall_submatrix_det_ne_zero
    {K₁ K₂ : Type*} [Field K₁] [Field K₂] {r c : Type*} [Finite r] [DecidableEq r]
    (A₁ : Matrix r c K₁) (A₂ : Matrix r c K₂) :
    reducedVectorMatroid K₁ A₁ = reducedVectorMatroid K₂ A₂ ↔
      ∀ (k : ℕ) (f : Fin k ↪ r) (g : Fin k ↪ c),
        (A₁.submatrix f g).det ≠ 0 ↔ (A₂.submatrix f g).det ≠ 0 :=
  ⟨fun heq _ f g ↦ ⟨submatrix_det_ne_zero_of_isBase_imp f g (by rw [heq]; exact id),
      submatrix_det_ne_zero_of_isBase_imp f g (by rw [heq]; exact id)⟩,
   fun hall ↦ ext_isBase rfl fun B _ ↦ by
      simp_rw [reducedVectorMatroid_isBase_iff_exists_embedding_det_ne_zero, hall]⟩

/-- Two reduced vector matroids over possibly distinct fields `K₁` and `K₂` have the same bases
away from `singleExchangeSet i₀ j₀` iff corresponding square submatrices of `A₁` and `A₂` have
the same nonvanishing determinants except possibly at `(i₀, j₀)`. -/
theorem reducedVectorMatroid_isBase_iff_of_ne_singleExchangeSet_iff
    {K₁ K₂ : Type*} [Field K₁] [Field K₂] {r c : Type*} [Finite r] [DecidableEq r]
    (A₁ : Matrix r c K₁) (A₂ : Matrix r c K₂) (i₀ : r) (j₀ : c) :
    (∀ B : Set (r ⊕ c), B ≠ singleExchangeSet i₀ j₀ →
      ((reducedVectorMatroid K₁ A₁).IsBase B ↔ (reducedVectorMatroid K₂ A₂).IsBase B)) ↔
    (∀ (k : ℕ) (f : Fin k ↪ r) (g : Fin k ↪ c),
      ¬ (Set.range f = {i₀} ∧ Set.range g = {j₀}) →
      ((A₁.submatrix f g).det ≠ 0 ↔ (A₂.submatrix f g).det ≠ 0)) := by
  refine ⟨fun hB k f g hne ↦ ?_, fun hall B hBne ↦ ?_⟩
  · let B : Set (r ⊕ c) := (Sum.inl '' (Set.range f)ᶜ) ∪ (Sum.inr '' Set.range g)
    have hBne : B ≠ singleExchangeSet i₀ j₀ := by
      rw [ne_eq, eq_singleExchangeSet_iff, show {i : r | Sum.inl i ∉ B} = Set.range f by
        ext i; simp [B], show {j : c | Sum.inr j ∈ B} = Set.range g by ext j; simp [B]]
      exact hne
    exact ⟨submatrix_det_ne_zero_of_isBase_imp f g (hB B hBne).mp,
      submatrix_det_ne_zero_of_isBase_imp f g (hB B hBne).mpr⟩
  · rw [ne_eq, eq_singleExchangeSet_iff] at hBne
    simp_rw [reducedVectorMatroid_isBase_iff_exists_embedding_det_ne_zero]
    constructor <;> rintro ⟨k, f, g, hf, hg, hdet⟩
    · exact ⟨k, f, g, hf, hg, (hall k f g (by rwa [hf, hg])).mp hdet⟩
    · exact ⟨k, f, g, hf, hg, (hall k f g (by rwa [hf, hg])).mpr hdet⟩

/-- Over any division ring `K` with finite `r`, `singleExchangeSet i₀ j₀` is a base of
`reducedVectorMatroid K A` if and only if the matrix entry `A i₀ j₀` is nonzero. -/
@[simp, grind =] theorem reducedVectorMatroid_isBase_singleExchangeSet_iff
    {K : Type*} [DivisionRing K] {r c : Type*} [Finite r] [DecidableEq r]
    (A : Matrix r c K) (i₀ : r) (j₀ : c) :
    (reducedVectorMatroid K A).IsBase (singleExchangeSet i₀ j₀) ↔ A i₀ j₀ ≠ 0 := by
  have := Fintype.ofFinite r
  have hsplit : singleExchangeSet i₀ j₀ =
      insert (Sum.inr j₀) (Set.range Sum.inl \ {Sum.inl i₀}) := by
    ext (i | j) <;> simp [singleExchangeSet_def, eq_comm]
  have hind0 := (reducedVectorMatroid_isBase_range_inl K A).indep.subset
    (sdiff_subset : Set.range Sum.inl \ {Sum.inl i₀} ⊆ Set.range Sum.inl)
  have hnotmem : Sum.inr j₀ ∉ Set.range (Sum.inl : r → r ⊕ c) \ {Sum.inl i₀} := by simp
  have hspan_eq : span K (A.reducedCols.col '' (Set.range Sum.inl \ {Sum.inl i₀})) =
      LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ : r ↦ K) i₀) := by
    refine le_antisymm (span_le.mpr ?_) fun v hv ↦ ?_
    · rintro _ ⟨e, ⟨⟨i, rfl⟩, hne⟩, rfl⟩
      simp [LinearMap.mem_ker, show i₀ ≠ i from fun h ↦ hne (congr_arg Sum.inl h.symm)]
    · rw [show v = ∑ i ∈ Finset.univ.erase i₀, v i • (Pi.single i (1 : K) : r → K) by
        ext k; by_cases hk : k = i₀
        · subst hk; rw [show v k = 0 from hv, Finset.sum_apply]
          exact (Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.ne_of_mem_erase hi).symm]).symm
        · rw [Finset.sum_apply, Finset.sum_eq_single k (fun i _ hik ↦ by simp [hik.symm])
            (fun hk' ↦ (hk' (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)).elim)]; simp]
      exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ <| subset_span
        ⟨Sum.inl i, ⟨⟨i, rfl⟩, fun h ↦ Finset.ne_of_mem_erase hi (Sum.inl.inj h)⟩, by simp⟩
  have hfin : (singleExchangeSet i₀ j₀).Finite :=
    hsplit ▸ (Set.finite_range Sum.inl).sdiff.insert _
  refine ⟨fun hB hzero ↦ ((linearIndepOn_insert hnotmem).mp
      ((reducedVectorMatroid_indep_iff K A).mp (hsplit ▸ hB.indep))).2
      (by rw [hspan_eq, LinearMap.mem_ker]; simpa [Matrix.col_apply] using hzero), fun hne ↦ ?_⟩
  have hind : (reducedVectorMatroid K A).Indep (singleExchangeSet i₀ j₀) := by
    rw [hsplit, reducedVectorMatroid_indep_iff]
    change LinearIndepOn K A.reducedCols.col _
    rw [linearIndepOn_insert hnotmem, hspan_eq, LinearMap.mem_ker]
    exact ⟨(reducedVectorMatroid_indep_iff K A).mp hind0, by simpa [Matrix.col_apply] using hne⟩
  exact Indep.isBase_of_eRk_ge hind hfin <| by
    rw [hind.eRk_eq_encard, ← hfin.cast_ncard_eq, ncard_singleExchangeSet,
      ← reducedVectorMatroid_rank K A, cast_rank_eq]

end BaseCriterion

section LoopsAndColoops

variable (K : Type*) [DivisionRing K] {r c : Type*} [DecidableEq r]

/-- Every identity-block element `Sum.inl i` is a nonloop of `reducedVectorMatroid K A`. -/
theorem reducedVectorMatroid_isNonloop_inl (A : Matrix r c K) (i : r) :
    (reducedVectorMatroid K A).IsNonloop (Sum.inl i) := by
  rw [← indep_singleton, reducedVectorMatroid_indep_iff, linearIndependent_unique_iff]
  intro h0; simpa using congr_fun h0 i

/-- A non-base element `Sum.inr j` is a loop of `reducedVectorMatroid K A` if and only if column
`j` of `A` is identically zero. -/
theorem reducedVectorMatroid_isLoop_inr_iff (A : Matrix r c K) (j : c) :
    (reducedVectorMatroid K A).IsLoop (Sum.inr j) ↔ ∀ i : r, A i j = 0 := by
  rw [← not_isNonloop_iff (mem_univ _), ← indep_singleton, reducedVectorMatroid_indep_iff,
    linearIndependent_unique_iff, not_ne_iff]
  exact ⟨fun h0 i ↦ by simpa using congr_fun h0 i, fun h0 ↦ funext fun i ↦ by simp [h0 i]⟩

/-- `reducedVectorMatroid K A` is loopless iff every column of `A` has a nonzero entry. -/
theorem reducedVectorMatroid_loopless_iff (A : Matrix r c K) :
    (reducedVectorMatroid K A).Loopless ↔ ∀ j : c, ∃ i : r, A i j ≠ 0 := by
  rw [loopless_iff_forall_isNonloop]
  refine ⟨fun h j ↦ ?_, fun hall e _ ↦ match e with
    | Sum.inl i => reducedVectorMatroid_isNonloop_inl K A i
    | Sum.inr j => by
        rw [← not_isLoop_iff (mem_univ _), reducedVectorMatroid_isLoop_inr_iff]; push Not
        exact hall j⟩
  have hnl := (not_isLoop_iff (mem_univ _)).mpr (h (Sum.inr j) (mem_univ _))
  rw [reducedVectorMatroid_isLoop_inr_iff] at hnl; push Not at hnl; exact hnl

/-- When `r` is finite, no element `Sum.inr j` is a coloop of `reducedVectorMatroid K A`. -/
theorem reducedVectorMatroid_not_isColoop_inr [Finite r] (A : Matrix r c K) (j : c) :
    ¬ (reducedVectorMatroid K A).IsColoop (Sum.inr j) := fun hcol ↦ by
  simpa using hcol.mem_of_isBase (reducedVectorMatroid_isBase_range_inl K A)

/-- When `r` is finite, an identity-block element `Sum.inl i` is a coloop of
`reducedVectorMatroid K A` if and only if row `i` of `A` is identically zero. -/
theorem reducedVectorMatroid_isColoop_inl_iff [Finite r] (A : Matrix r c K) (i : r) :
    (reducedVectorMatroid K A).IsColoop (Sum.inl i) ↔ ∀ j : c, A i j = 0 := by
  refine ⟨fun hcol j ↦ by_contra fun hne ↦ by
      simpa using hcol.mem_of_isBase
        ((reducedVectorMatroid_isBase_singleExchangeSet_iff A i j).mpr hne), fun hzero ↦ ?_⟩
  rw [isColoop_iff_notMem_closure_compl (mem_univ _), reducedVectorMatroid_def,
    mem_vectorMatroid_closure_iff, vectorMatroid_ground, inter_univ]
  rintro ⟨_, hmem⟩
  let P : Submodule K (r → K) :=
    LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ : r ↦ K) i)
  have hker : (fun k ↦ A.reducedCols k (Sum.inl i)) ∈ P := (span_le.mpr <| by
    rintro _ ⟨i' | j, ⟨_, hne⟩, rfl⟩
    · simp [P, LinearMap.mem_ker, show i ≠ i' from fun h ↦ hne (congr_arg Sum.inl h.symm)]
    · simp [P, LinearMap.mem_ker, hzero j]) hmem
  simp [P, LinearMap.mem_ker] at hker

/-- When `r` is finite, `reducedVectorMatroid K A` has no coloops iff every row of `A` has a
nonzero entry. -/
theorem reducedVectorMatroid_forall_not_isColoop_iff [Finite r] (A : Matrix r c K) :
    (∀ e, ¬ (reducedVectorMatroid K A).IsColoop e) ↔ ∀ i : r, ∃ j : c, A i j ≠ 0 :=
  ⟨fun h i ↦ by
      have hnc := h (Sum.inl i)
      rw [reducedVectorMatroid_isColoop_inl_iff] at hnc; push Not at hnc; exact hnc,
   fun hall e ↦ match e with
    | Sum.inl i => by rw [reducedVectorMatroid_isColoop_inl_iff]; push Not; exact hall i
    | Sum.inr j => reducedVectorMatroid_not_isColoop_inr K A j⟩

end LoopsAndColoops

/-- **Existence of Standard Reduced Representation**: every `K`-representable matroid on `r ⊕ c`
with ground set `Set.univ`, finite `r`, and standard identity base `Set.range Sum.inl` equals
`reducedVectorMatroid K A` for some matrix `A : Matrix r c K`. -/
theorem IsRepresentableOver.exists_eq_reducedVectorMatroid
    {K : Type*} [DivisionRing K] {r c : Type*} [Finite r] [DecidableEq r]
    {M : Matroid (r ⊕ c)} (hM : M.IsRepresentableOver K)
    (hE : M.E = Set.univ) (hB : M.IsBase (Set.range Sum.inl)) :
    ∃ A : Matrix r c K, M = reducedVectorMatroid K A := by
  have := Fintype.ofFinite r
  obtain ⟨v₀, hv₀⟩ := (isRepresentableOver_def K M).mp hM
  let V : Type _ := M.E →₀ K; let v : (r ⊕ c) → V := v₀
  have hv : M = vectorMatroid K v Set.univ := by simpa [hE] using hv₀
  let S : Submodule K V := span K (Set.range v)
  let vS : (r ⊕ c) → S := fun e ↦ ⟨v e, subset_span (mem_range_self e)⟩
  let bvec : r → S := vS ∘ Sum.inl
  have hli_b : LinearIndependent K bvec := by
    have hind : (vectorMatroid K v Set.univ).Indep (Set.range Sum.inl) := hv ▸ hB.indep
    rw [vectorMatroid_indep_iff] at hind
    exact LinearIndependent.of_comp S.subtype
      ((linearIndependent_equiv (Equiv.ofInjective Sum.inl Sum.inl_injective)).mpr hind.2)
  have hspan_b : span K (Set.range bvec) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨u, hu⟩ _
    have hmap : Submodule.map S.subtype (span K (Set.range bvec)) = S := by
      rw [LinearMap.map_span, ← Set.range_comp]
      refine le_antisymm (span_mono (fun _ ⟨i, h⟩ ↦ h ▸ mem_range_self _)) (span_le.mpr ?_)
      rintro _ ⟨e, rfl⟩
      have hcl : (vectorMatroid K v Set.univ).closure (Set.range Sum.inl) = Set.univ := by
        have h1 : (vectorMatroid K v Set.univ).closure (Set.range Sum.inl) =
            (vectorMatroid K v Set.univ).E := hv ▸ hB.closure_eq
        rwa [vectorMatroid_ground] at h1
      have he_cl : e ∈ (vectorMatroid K v Set.univ).closure (Set.range Sum.inl) := by
        rw [hcl]; exact mem_univ e
      rw [mem_vectorMatroid_closure_iff, inter_univ, ← Set.range_comp] at he_cl; exact he_cl.2
    obtain ⟨w, hw, hw_eq⟩ :=
      (hmap.symm ▸ hu : u ∈ Submodule.map S.subtype (span K (Set.range bvec)))
    exact (Subtype.ext hw_eq : w = ⟨u, hu⟩) ▸ hw
  let b : Module.Basis r K S := Module.Basis.mk hli_b (by rw [hspan_b])
  let φ : S ≃ₗ[K] (r → K) := b.equivFun
  let A : Matrix r c K := Matrix.of fun i j ↦ φ (vS (Sum.inr j)) i
  refine ⟨A, hv.trans ?_⟩
  rw [reducedVectorMatroid_def]
  have hφ_comp : (fun e i ↦ A.reducedCols i e) = φ.toLinearMap ∘ vS := by
    funext e i; cases e with
    | inl k =>
      have hbk : vS (Sum.inl k) = b k := by simp [b, bvec]
      change A.reducedCols i (Sum.inl k) = (φ (vS (Sum.inl k))) i
      rw [hbk]; simp [φ, eq_comm]
    | inr j => simp [A]
  rw [show v = S.subtype ∘ vS from rfl,
    vectorMatroid_comp_of_injective S.subtype Subtype.val_injective,
    hφ_comp, vectorMatroid_comp_of_injective φ.toLinearMap φ.injective]

/-- **General-Carrier Existence of Standard Reduced Representation**: for any `K`-representable
finite-rank matroid `M` on `α` and any base `B₀` of `M`, there exists a matrix
`A : Matrix B₀ (M.E \ B₀ : Set α) K` and an isomorphism `e : (reducedVectorMatroid K A).Iso M`
whose underlying bijection sends `Sum.inl b ↦ b` and `Sum.inr c ↦ c`. -/
theorem IsRepresentableOver.exists_reducedVectorMatroid_iso
    {α K : Type*} [DivisionRing K] [DecidableEq α] {M : Matroid α} [RankFinite M] {B₀ : Set α}
    (hM : M.IsRepresentableOver K) (hB₀ : M.IsBase B₀) :
    ∃ (A : Matrix B₀ (M.E \ B₀ : Set α) K) (e : (reducedVectorMatroid K A).Iso M),
      (∀ b : B₀, (e.toEquiv ⟨Sum.inl b, by simp⟩ : α) = b.val) ∧
      (∀ c : (M.E \ B₀ : Set α), (e.toEquiv ⟨Sum.inr c, by simp⟩ : α) = c.val) := by
  classical
  have : Finite B₀ := hB₀.finite.to_subtype
  let eG : (B₀ ⊕ (M.E \ B₀ : Set α)) ≃ M.E :=
    { toFun := Sum.elim (fun b ↦ ⟨b.val, hB₀.subset_ground b.property⟩)
        (fun c ↦ ⟨c.val, c.property.1⟩)
      invFun := fun x ↦ if hx : x.val ∈ B₀ then Sum.inl ⟨x.val, hx⟩ else Sum.inr ⟨x.val,
          x.property, hx⟩
      left_inv := by
        rintro (⟨x, hx⟩ | ⟨x, hxE, hxB⟩)
        · simp [hx]
        · simp [hxB]
      right_inv := by
        rintro ⟨x, hxE⟩; by_cases hxB : x ∈ B₀ <;> simp [hxB] }
  let f : (B₀ ⊕ (M.E \ B₀ : Set α)) → α := fun x ↦ (eG x).val
  have hf_inj : Function.Injective f := Subtype.val_injective.comp eG.injective
  let M' : Matroid (B₀ ⊕ (M.E \ B₀ : Set α)) := M.comap f
  have hM'E : M'.E = Set.univ := by
    ext x; simp [M', f, (eG x).property]
  let eM'Equiv : M'.E ≃ M.E :=
    { toFun := fun x ↦ eG x.val
      invFun := fun y ↦ ⟨eG.symm y, by simp [hM'E]⟩
      left_inv := fun ⟨x, _⟩ ↦ by simp
      right_inv := fun y ↦ by simp }
  let eM' : M'.Iso M :=
    Matroid.Iso.ofForallIndep eM'Equiv fun I ↦ by
      have himg : Subtype.val '' (eM'Equiv '' I) = f '' (Subtype.val '' I) := by
        rw [← Set.image_comp, ← Set.image_comp]; rfl
      simp only [M', comap_indep_iff, hf_inj.injOn, and_true, himg]
  have hM'rep : M'.IsRepresentableOver K := eM'.isRepresentableOver_iff.mpr hM
  have hM'B : M'.IsBase (Set.range Sum.inl) := by
    have himg : eM'.image (Set.range Sum.inl) = B₀ := by
      ext y; constructor
      · rintro ⟨⟨x, hx⟩, ⟨⟨a, ha⟩, ⟨b, rfl⟩, hax⟩, rfl⟩
        exact (congrArg Subtype.val hax) ▸ b.property
      · intro hy
        refine ⟨eM'Equiv ⟨Sum.inl ⟨y, hy⟩, by simp [hM'E]⟩,
          ⟨⟨Sum.inl ⟨y, hy⟩, by simp [hM'E]⟩, ⟨⟨y, hy⟩, rfl⟩, rfl⟩, rfl⟩
    exact (eM'.isBase_image_iff (by simp [hM'E])).mp (himg.symm ▸ hB₀)
  obtain ⟨A, hA⟩ := hM'rep.exists_eq_reducedVectorMatroid hM'E hM'B
  let eEquiv : (reducedVectorMatroid K A).E ≃ M.E :=
    { toFun := fun x ↦ eG x.val
      invFun := fun y ↦ ⟨eG.symm y, by simp⟩
      left_inv := fun ⟨x, _⟩ ↦ by simp
      right_inv := fun y ↦ by simp }
  let e : (reducedVectorMatroid K A).Iso M :=
    Matroid.Iso.ofForallIndep eEquiv fun I ↦ by
      have himg : Subtype.val '' (eEquiv '' I) = f '' (Subtype.val '' I) := by
        rw [← Set.image_comp, ← Set.image_comp]; rfl
      have hInd : (reducedVectorMatroid K A).Indep (Subtype.val '' I) ↔
          M'.Indep (Subtype.val '' I) := by rw [hA]
      rw [hInd, himg]
      simp only [M', comap_indep_iff, hf_inj.injOn, and_true]
  exact ⟨A, e, fun _ ↦ rfl, fun _ ↦ rfl⟩

end Matroid

/-! ### 3. Tucker Matrix Pivoting and Elementary Minor Isomorphisms -/

namespace Matrix

section TuckerPivot

variable {r c K : Type*} [DivisionRing K] [DecidableEq r] [DecidableEq c]

/-- Tucker matrix pivot of `A : Matrix r c K` on entry `(p, q)` (intended when `A p q ≠ 0`). -/
def tuckerPivot (A : Matrix r c K) (p : r) (q : c) : Matrix r c K :=
  Matrix.of fun i j ↦
    if i = p then if j = q then (A p q)⁻¹ else (A p q)⁻¹ * A p j
    else if j = q then -(A i q * (A p q)⁻¹) else A i j - A i q * (A p q)⁻¹ * A p j

/-- Unfolded definition of `Matrix.tuckerPivot`. -/
lemma tuckerPivot_def (A : Matrix r c K) (p : r) (q : c) :
    A.tuckerPivot p q = Matrix.of fun i j ↦
      if i = p then if j = q then (A p q)⁻¹ else (A p q)⁻¹ * A p j
      else if j = q then -(A i q * (A p q)⁻¹) else A i j - A i q * (A p q)⁻¹ * A p j := rfl

@[simp, grind =] lemma tuckerPivot_apply_self (A : Matrix r c K) (p : r) (q : c) :
    A.tuckerPivot p q p q = (A p q)⁻¹ := by simp [tuckerPivot_def]

lemma tuckerPivot_apply_row (A : Matrix r c K) (p : r) {q j : c} (hj : j ≠ q) :
    A.tuckerPivot p q p j = (A p q)⁻¹ * A p j := by simp [tuckerPivot_def, hj]

lemma tuckerPivot_apply_col (A : Matrix r c K) {p i : r} (q : c) (hi : i ≠ p) :
    A.tuckerPivot p q i q = -(A i q * (A p q)⁻¹) := by simp [tuckerPivot_def, hi]

lemma tuckerPivot_apply_ne (A : Matrix r c K) {p i : r} {q j : c} (hi : i ≠ p) (hj : j ≠ q) :
    A.tuckerPivot p q i j = A i j - A i q * (A p q)⁻¹ * A p j := by
  simp [tuckerPivot_def, hi, hj]

/-- Tucker pivoting on a nonzero entry `(p, q)` is involutive over any division ring. -/
theorem tuckerPivot_involutive (A : Matrix r c K) {p : r} {q : c} (hpq : A p q ≠ 0) :
    (A.tuckerPivot p q).tuckerPivot p q = A := by
  ext i j; by_cases hi : i = p <;> by_cases hj : j = q
  · subst hi hj; simp [tuckerPivot_def]
  · subst hi; rw [tuckerPivot_apply_row _ _ hj, tuckerPivot_apply_self,
      tuckerPivot_apply_row _ _ hj, inv_inv, ← mul_assoc, mul_inv_cancel₀ hpq, one_mul]
  · subst hj; rw [tuckerPivot_apply_col _ _ hi, tuckerPivot_apply_self,
      tuckerPivot_apply_col _ _ hi, inv_inv, neg_mul, neg_neg, mul_assoc, inv_mul_cancel₀ hpq,
      mul_one]
  · rw [tuckerPivot_apply_ne _ hi hj, tuckerPivot_apply_ne _ hi hj, tuckerPivot_apply_col _ _ hi,
      tuckerPivot_apply_self, tuckerPivot_apply_row _ _ hj, inv_inv, neg_mul, neg_mul,
      sub_neg_eq_add, show A i q * (A p q)⁻¹ * A p q * ((A p q)⁻¹ * A p j) =
        A i q * (A p q)⁻¹ * A p j by rw [mul_assoc (A i q), inv_mul_cancel₀ hpq, mul_one,
          mul_assoc], sub_add_cancel]

end TuckerPivot

/-- Over `ZMod 2`, `tuckerPivot` at an entry `A p q = 1` coincides with `Matrix.binPivot`. -/
@[simp] theorem tuckerPivot_zmod2_eq_binPivot {r c : Type*} [DecidableEq r] [DecidableEq c]
    (A : Matrix r c (ZMod 2)) {p : r} {q : c} (hpq : A p q = 1) :
    A.tuckerPivot p q = A.binPivot p q := by
  have hneg : ∀ x : ZMod 2, -x = x := by decide
  have hsub : ∀ x y : ZMod 2, x - y = x + y := by decide
  ext i j; by_cases hi : i = p <;> by_cases hj : j = q
  · subst hi hj; rw [tuckerPivot_apply_self, binPivot_apply_self, hpq, inv_one]
  · subst hi; rw [tuckerPivot_apply_row _ _ hj, binPivot_apply_row, hpq, inv_one, one_mul]
  · subst hj; rw [tuckerPivot_apply_col _ _ hi, binPivot_apply_col, hpq, inv_one, mul_one, hneg]
  · rw [tuckerPivot_apply_ne _ hi hj, binPivot_apply_ne _ hi hj, hpq, inv_one, mul_one, hsub]

end Matrix

namespace Matroid

section PivotSwap

variable {r c : Type*} [DecidableEq r] [DecidableEq c]

/-- The transposition on `r ⊕ c` swapping row element `Sum.inl p` with `Sum.inr q`. -/
def pivotSwap (p : r) (q : c) : (r ⊕ c) ≃ (r ⊕ c) := Equiv.swap (Sum.inl p) (Sum.inr q)

/-- Unfolded definition of `Matroid.pivotSwap`. -/
lemma pivotSwap_def (p : r) (q : c) : pivotSwap p q = Equiv.swap (Sum.inl p) (Sum.inr q) := rfl

@[simp, grind =] lemma pivotSwap_symm (p : r) (q : c) : (pivotSwap p q).symm = pivotSwap p q := by
  rw [pivotSwap_def, Equiv.symm_swap]

@[simp, grind =] lemma pivotSwap_inl_self (p : r) (q : c) :
    pivotSwap p q (Sum.inl p) = Sum.inr q := by simp [pivotSwap_def]

@[simp, grind =] lemma pivotSwap_inr_self (p : r) (q : c) :
    pivotSwap p q (Sum.inr q) = Sum.inl p := by simp [pivotSwap_def]

lemma pivotSwap_inl_of_ne {p i : r} (q : c) (hi : i ≠ p) :
    pivotSwap p q (Sum.inl i) = Sum.inl i := by
  simp [pivotSwap_def, Equiv.swap_apply_of_ne_of_ne, hi]

lemma pivotSwap_inr_of_ne (p : r) {q j : c} (hj : j ≠ q) :
    pivotSwap p q (Sum.inr j) = Sum.inr j := by
  simp [pivotSwap_def, Equiv.swap_apply_of_ne_of_ne, hj]

end PivotSwap

section PivotIso

variable (K : Type*) [Field K] {r c : Type*} [DecidableEq r] [DecidableEq c]

/-- Over any field `K`, transporting `reducedVectorMatroid K A` along `pivotSwap p q` for a
nonzero entry `A p q ≠ 0` equals `reducedVectorMatroid K (A.tuckerPivot p q)`. -/
theorem reducedVectorMatroid_mapEquiv_pivotSwap (A : Matrix r c K) {p : r} {q : c}
    (hpq : A p q ≠ 0) :
    (reducedVectorMatroid K A).mapEquiv (pivotSwap p q) =
      reducedVectorMatroid K (A.tuckerPivot p q) :=
  vectorMatroid_univ_mapEquiv_of_linearEquiv (pivotSwap p q)
    { toFun := fun v i ↦ if i = p then (A p q)⁻¹ * v p else v i - A i q * (A p q)⁻¹ * v p
      invFun := fun w i ↦ if i = p then A p q * w p else w i + A i q * w p
      map_add' := fun u v ↦ by ext i; by_cases hi : i = p <;> simp [hi] <;> ring
      map_smul' := fun s v ↦ by ext i; by_cases hi : i = p <;> simp [hi] <;> ring
      left_inv := fun v ↦ by
        ext i; by_cases hi : i = p
        · subst hi; simp [mul_inv_cancel_left₀ hpq]
        · simp only [hi, ↓reduceIte]; ring
      right_inv := fun w ↦ by
        ext i; by_cases hi : i = p
        · subst hi; simp [inv_mul_cancel_left₀ hpq]
        · simp only [hi, ↓reduceIte]
          rw [show A i q * (A p q)⁻¹ * (A p q * w p) = A i q * w p by
            rw [mul_assoc (A i q), inv_mul_cancel_left₀ hpq], add_sub_cancel_right] }
    fun e ↦ by
      ext i; cases e with
      | inl k =>
        by_cases hk : k = p
        · subst hk; rw [pivotSwap_inl_self]
          by_cases hi : i = k <;> simp [hi, Matrix.tuckerPivot_def]
        · rw [pivotSwap_inl_of_ne q hk]; by_cases hi : i = p <;> simp [hi, Ne.symm hk]
      | inr j =>
        by_cases hj : j = q
        · subst hj; rw [pivotSwap_inr_self]
          by_cases hi : i = p <;> simp [hi, mul_assoc, inv_mul_cancel₀ hpq]
        · rw [pivotSwap_inr_of_ne p hj]
          by_cases hi : i = p <;> simp [hi, hj, Matrix.tuckerPivot_def]

/-- **Tucker Pivot Isomorphism**: over any field `K`, pivoting `A : Matrix r c K` on a nonzero
entry `(p, q)` induces a canonical matroid isomorphism
`(reducedVectorMatroid K A).Iso (reducedVectorMatroid K (A.tuckerPivot p q))` whose ground-set
bijection is `pivotSwap p q`. -/
noncomputable def reducedVectorMatroidPivotIso (A : Matrix r c K) {p : r} {q : c}
    (hpq : A p q ≠ 0) :
    (reducedVectorMatroid K A).Iso (reducedVectorMatroid K (A.tuckerPivot p q)) :=
  Iso.ofEquiv (reducedVectorMatroid_mapEquiv_pivotSwap K A hpq)

@[grind =] lemma reducedVectorMatroidPivotIso_apply (A : Matrix r c K) {p : r} {q : c}
    (hpq : A p q ≠ 0) (x : (reducedVectorMatroid K A).E) :
    ((reducedVectorMatroidPivotIso K A hpq).toEquiv x : r ⊕ c) = pivotSwap p q x.val := rfl

@[grind =] lemma reducedVectorMatroidPivotIso_symm_apply (A : Matrix r c K) {p : r} {q : c}
    (hpq : A p q ≠ 0) (y : (reducedVectorMatroid K (A.tuckerPivot p q)).E) :
    ((reducedVectorMatroidPivotIso K A hpq).toEquiv.symm y : r ⊕ c) = pivotSwap p q y.val := rfl

@[simp, grind =] lemma reducedVectorMatroidPivotIso_image (A : Matrix r c K) {p : r} {q : c}
    (hpq : A p q ≠ 0) (X : Set (r ⊕ c)) :
    (reducedVectorMatroidPivotIso K A hpq).image X = pivotSwap p q '' X :=
  iso_ofEquiv_univ_image (reducedVectorMatroid_mapEquiv_pivotSwap K A hpq) rfl X

end PivotIso

section MinorIsos

variable (K : Type*) [DivisionRing K] {r c : Type*} [DecidableEq r]

private lemma iso_image_eq_preimage_of_symm {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) (hN : N.E = Set.univ) (f : β → α)
    (happly : ∀ x : M.E, f (e.toEquiv x).val = x.val)
    (hsymm : ∀ y : N.E, (e.toEquiv.symm y).val = f y.val) (X : Set α) :
    e.image X = f ⁻¹' X := by
  ext y; rw [Iso.image_def, mem_preimage]
  refine ⟨fun ⟨_, ⟨w, hwX, hzw⟩, h⟩ ↦ ?_, fun hyX ↦ ?_⟩
  · subst h; have hval := happly w; rw [hzw] at hval; rwa [hval]
  · let y' : N.E := ⟨y, hN ▸ mem_univ _⟩
    exact ⟨y', ⟨e.toEquiv.symm y', by simpa [hsymm y'] using hyX, e.toEquiv.apply_symm_apply y'⟩,
      rfl⟩

/-- **Elementary Row-Contraction Isomorphism**: contracting `Sum.inl i₀` from
`reducedVectorMatroid K A` is canonically isomorphic to `reducedVectorMatroid K` of `A` with row
`i₀` deleted. -/
noncomputable def reducedVectorMatroidContractInlIso (A : Matrix r c K) (i₀ : r) :
    ((reducedVectorMatroid K A) ／ {Sum.inl i₀}).Iso
      (reducedVectorMatroid K (A.submatrix (Subtype.val : ({i₀}ᶜ : Set r) → r) id)) :=
  let e : ((reducedVectorMatroid K A) ／ {Sum.inl i₀}).E ≃
      (reducedVectorMatroid K (A.submatrix (Subtype.val : ({i₀}ᶜ : Set r) → r) id)).E :=
    { toFun := fun
        | ⟨Sum.inl i, hi⟩ => ⟨Sum.inl ⟨i, fun h ↦ hi.2 (congr_arg Sum.inl h)⟩, mem_univ _⟩
        | ⟨Sum.inr j, _⟩ => ⟨Sum.inr j, mem_univ _⟩
      invFun := fun
        | ⟨Sum.inl ⟨i, hi⟩, _⟩ => ⟨Sum.inl i, mem_univ _, fun h ↦ hi (Sum.inl.inj h)⟩
        | ⟨Sum.inr j, _⟩ => ⟨Sum.inr j, mem_univ _, Sum.inr_ne_inl⟩
      left_inv := fun x ↦ by rcases x with ⟨i | j, _⟩ <;> rfl
      right_inv := fun y ↦ by rcases y with ⟨⟨_, _⟩ | _, _⟩ <;> rfl }
  Iso.ofForallIndep e fun I ↦ by
    have hsub : ((↑) '' I : Set (r ⊕ c)) ⊆ Set.univ \ {Sum.inl i₀} :=
      fun _ ⟨⟨_, ha⟩, _, h⟩ ↦ h ▸ ha
    change ((vectorMatroid K (fun e i ↦ A.reducedCols i e) Set.univ) ／ {Sum.inl i₀}).Indep
        ((↑) '' I) ↔ _
    rw [vectorMatroid_contract, vectorMatroid_indep_iff, and_iff_right hsub,
      reducedVectorMatroid_indep_iff]
    let W := span K ((fun e i ↦ A.reducedCols i e) '' ({Sum.inl i₀} ∩ Set.univ))
    let π : (r → K) →ₗ[K] (({i₀}ᶜ : Set r) → K) :=
      { toFun := fun v k ↦ v k.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hker : LinearMap.ker π = W := by
      refine le_antisymm (fun v hv ↦ ?_) (span_le.mpr ?_)
      · rw [show v = v i₀ • (fun i ↦ A.reducedCols i (Sum.inl i₀)) by
          ext i; by_cases hi : i = i₀
          · subst hi; simp
          · simp [show v i = 0 from congr_fun hv ⟨i, hi⟩, hi]]
        exact Submodule.smul_mem _ _ (subset_span ⟨Sum.inl i₀, ⟨rfl, mem_univ _⟩, rfl⟩)
      · rintro _ ⟨a, ⟨ha, _⟩, rfl⟩
        rw [mem_singleton_iff] at ha; subst ha; ext ⟨k, hk⟩; simp [π, show k ≠ i₀ from hk]
    have hsurj : Function.Surjective π := fun w ↦
      ⟨fun i ↦ if hi : i = i₀ then 0 else w ⟨i, hi⟩,
        by ext ⟨k, hk⟩; simp [π, show k ≠ i₀ from hk]⟩
    let qEquiv := (Submodule.quotEquivOfEq W (LinearMap.ker π) hker.symm).trans
      (π.quotKerEquivOfSurjective hsurj)
    let g₁ := Equiv.Set.image (Subtype.val : _ → r ⊕ c) I Subtype.val_injective
    let g₂ := (Equiv.Set.image e I e.injective).trans
      (Equiv.Set.image (Subtype.val : _ → ({i₀}ᶜ : Set r) ⊕ c) (e '' I) Subtype.val_injective)
    have hcomp :
        (fun y : ((↑) '' (e '' I) : Set (({i₀}ᶜ : Set r) ⊕ c)) ↦
          (A.submatrix (Subtype.val : ({i₀}ᶜ : Set r) → r) id).reducedCols.col y.val) ∘ g₂ =
        qEquiv.toLinearMap ∘ (fun x : ((↑) '' I : Set (r ⊕ c)) ↦
          Submodule.mkQ W (fun i ↦ A.reducedCols i x.val)) ∘ g₁ := by
      funext ⟨⟨x, hx⟩, hi⟩; ext ⟨k, hk⟩
      simp only [Function.comp_apply, qEquiv, π, LinearEquiv.coe_toLinearMap,
          LinearEquiv.trans_apply,
        Submodule.mkQ_apply, Submodule.quotEquivOfEq_mk,
        LinearMap.quotKerEquivOfSurjective_apply_mk, LinearMap.coe_mk, AddHom.coe_mk]
      rcases x with i | j
      · change (A.submatrix (Subtype.val : ({i₀}ᶜ : Set r) → r) id).reducedCols ⟨k, hk⟩
          (Sum.inl ⟨i, fun h ↦ hx.2 (congr_arg Sum.inl h)⟩) = A.reducedCols k (Sum.inl i); simp
      · change (A.submatrix (Subtype.val : ({i₀}ᶜ : Set r) → r) id).reducedCols ⟨k, hk⟩
          (Sum.inr j) = A.reducedCols k (Sum.inr j); simp
    rw [← linearIndependent_equiv g₁, ← linearIndependent_equiv g₂, hcomp,
      LinearMap.linearIndependent_iff qEquiv.toLinearMap qEquiv.ker]; rfl

@[grind =] lemma reducedVectorMatroidContractInlIso_apply (A : Matrix r c K) (i₀ : r)
    (x : ((reducedVectorMatroid K A) ／ {Sum.inl i₀}).E) :
    Sum.map (Subtype.val : ({i₀}ᶜ : Set r) → r) id
      ((reducedVectorMatroidContractInlIso K A i₀).toEquiv x).val = x.val := by
  rcases x with ⟨i | j, hx⟩ <;> rfl

@[grind =] lemma reducedVectorMatroidContractInlIso_symm_apply (A : Matrix r c K) (i₀ : r)
    (y : (reducedVectorMatroid K (A.submatrix (Subtype.val : ({i₀}ᶜ : Set r) → r) id)).E) :
    ((reducedVectorMatroidContractInlIso K A i₀).toEquiv.symm y : r ⊕ c) =
      Sum.map (Subtype.val : ({i₀}ᶜ : Set r) → r) id y.val := by
  rcases y with ⟨⟨i, hi⟩ | j, hy⟩ <;> rfl

@[simp, grind =] lemma reducedVectorMatroidContractInlIso_image (A : Matrix r c K) (i₀ : r)
    (X : Set (r ⊕ c)) :
    (reducedVectorMatroidContractInlIso K A i₀).image X =
      Sum.map (Subtype.val : ({i₀}ᶜ : Set r) → r) id ⁻¹' X :=
  iso_image_eq_preimage_of_symm _ rfl _ (reducedVectorMatroidContractInlIso_apply K A i₀)
    (reducedVectorMatroidContractInlIso_symm_apply K A i₀) X

/-- **Elementary Column-Deletion Isomorphism**: deleting `Sum.inr j₀` from
`reducedVectorMatroid K A` is canonically isomorphic to `reducedVectorMatroid K` of `A` with
column `j₀` deleted. -/
noncomputable def reducedVectorMatroidDeleteInrIso (A : Matrix r c K) (j₀ : c) :
    ((reducedVectorMatroid K A) ＼ {Sum.inr j₀}).Iso
      (reducedVectorMatroid K (A.submatrix id (Subtype.val : ({j₀}ᶜ : Set c) → c))) :=
  let e : ((reducedVectorMatroid K A) ＼ {Sum.inr j₀}).E ≃
      (reducedVectorMatroid K (A.submatrix id (Subtype.val : ({j₀}ᶜ : Set c) → c))).E :=
    { toFun := fun
        | ⟨Sum.inl i, _⟩ => ⟨Sum.inl i, mem_univ _⟩
        | ⟨Sum.inr j, hj⟩ => ⟨Sum.inr ⟨j, fun h ↦ hj.2 (congr_arg Sum.inr h)⟩, mem_univ _⟩
      invFun := fun
        | ⟨Sum.inl i, _⟩ => ⟨Sum.inl i, mem_univ _, Sum.inl_ne_inr⟩
        | ⟨Sum.inr ⟨j, hj⟩, _⟩ => ⟨Sum.inr j, mem_univ _, fun h ↦ hj (Sum.inr.inj h)⟩
      left_inv := fun x ↦ by rcases x with ⟨i | j, _⟩ <;> rfl
      right_inv := fun y ↦ by rcases y with ⟨_ | ⟨_, _⟩, _⟩ <;> rfl }
  Iso.ofForallIndep e fun I ↦ by
    have hsub : ((↑) '' I : Set (r ⊕ c)) ⊆ Set.univ \ {Sum.inr j₀} :=
      fun _ ⟨⟨_, ha⟩, _, h⟩ ↦ h ▸ ha
    change ((vectorMatroid K (fun e i ↦ A.reducedCols i e) Set.univ) ＼ {Sum.inr j₀}).Indep
        ((↑) '' I) ↔ _
    rw [vectorMatroid_delete, vectorMatroid_indep_iff, and_iff_right hsub,
      reducedVectorMatroid_indep_iff]
    let g₁ := Equiv.Set.image (Subtype.val : _ → r ⊕ c) I Subtype.val_injective
    let g₂ := (Equiv.Set.image e I e.injective).trans
      (Equiv.Set.image (Subtype.val : _ → r ⊕ ({j₀}ᶜ : Set c)) (e '' I) Subtype.val_injective)
    have hcomp :
        (fun y : ((↑) '' (e '' I) : Set (r ⊕ ({j₀}ᶜ : Set c))) ↦
          (A.submatrix id (Subtype.val : ({j₀}ᶜ : Set c) → c)).reducedCols.col y.val) ∘ g₂ =
        (fun x : ((↑) '' I : Set (r ⊕ c)) ↦ fun i ↦ A.reducedCols i x.val) ∘ g₁ := by
      funext ⟨⟨x, hx⟩, hi⟩; rcases x with k | j <;> ext i
      · change (A.submatrix id (Subtype.val : ({j₀}ᶜ : Set c) → c)).reducedCols i (Sum.inl k)
            = A.reducedCols i (Sum.inl k); simp
      · change (A.submatrix id (Subtype.val : ({j₀}ᶜ : Set c) → c)).reducedCols i
            (Sum.inr ⟨j, fun h ↦ hx.2 (congr_arg Sum.inr h)⟩) = A.reducedCols i (Sum.inr j); simp
    rw [← linearIndependent_equiv g₁, ← linearIndependent_equiv g₂, hcomp]

@[grind =] lemma reducedVectorMatroidDeleteInrIso_apply (A : Matrix r c K) (j₀ : c)
    (x : ((reducedVectorMatroid K A) ＼ {Sum.inr j₀}).E) :
    Sum.map id (Subtype.val : ({j₀}ᶜ : Set c) → c)
      ((reducedVectorMatroidDeleteInrIso K A j₀).toEquiv x).val = x.val := by
  rcases x with ⟨i | j, hx⟩ <;> rfl

@[grind =] lemma reducedVectorMatroidDeleteInrIso_symm_apply (A : Matrix r c K) (j₀ : c)
    (y : (reducedVectorMatroid K (A.submatrix id (Subtype.val : ({j₀}ᶜ : Set c) → c))).E) :
    ((reducedVectorMatroidDeleteInrIso K A j₀).toEquiv.symm y : r ⊕ c) =
      Sum.map id (Subtype.val : ({j₀}ᶜ : Set c) → c) y.val := by
  rcases y with ⟨i | ⟨j, hj⟩, hy⟩ <;> rfl

@[simp, grind =] lemma reducedVectorMatroidDeleteInrIso_image (A : Matrix r c K) (j₀ : c)
    (X : Set (r ⊕ c)) :
    (reducedVectorMatroidDeleteInrIso K A j₀).image X =
      Sum.map id (Subtype.val : ({j₀}ᶜ : Set c) → c) ⁻¹' X :=
  iso_image_eq_preimage_of_symm _ rfl _ (reducedVectorMatroidDeleteInrIso_apply K A j₀)
    (reducedVectorMatroidDeleteInrIso_symm_apply K A j₀) X

end MinorIsos

/-! ### 4. Nontriviality Witnesses -/

/-- Over any division ring `K`, there exist `2 × 2` matrices whose reduced vector matroids on
`Fin 2 ⊕ Fin 2` differ on `singleExchangeSet 0 0`. -/
theorem exists_reducedVectorMatroid_singleExchangeSet_witness (K : Type*) [DivisionRing K] :
    ∃ A₁ A₂ : Matrix (Fin 2) (Fin 2) K,
      (reducedVectorMatroid K A₁).IsBase (singleExchangeSet 0 0) ∧
      ¬ (reducedVectorMatroid K A₂).IsBase (singleExchangeSet 0 0) ∧
      reducedVectorMatroid K A₁ ≠ reducedVectorMatroid K A₂ := by
  refine ⟨1, 0, by simp, by simp, fun heq ↦ ?_⟩
  have h1 : (reducedVectorMatroid K (1 : Matrix (Fin 2) (Fin 2) K)).IsBase
      (singleExchangeSet 0 0) := by simp
  rw [heq, reducedVectorMatroid_isBase_singleExchangeSet_iff] at h1; exact h1 (by simp)

/-- Over any field `K`, there exists a `2 × 2` matrix `A` with `A 0 0 ≠ 0` whose Tucker pivot
`A.tuckerPivot 0 0` is distinct from `A` while inducing an isomorphic reduced vector matroid. -/
theorem exists_reducedVectorMatroid_tuckerPivot_witness (K : Type*) [Field K] :
    ∃ A : Matrix (Fin 2) (Fin 2) K,
      A 0 0 ≠ 0 ∧ A.tuckerPivot 0 0 ≠ A ∧
      (reducedVectorMatroid K A).IsIso (reducedVectorMatroid K (A.tuckerPivot 0 0)) := by
  let A : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦ if i = 0 ∨ j = 0 then 1 else 0
  have h00 : A 0 0 ≠ 0 := by simp [A]
  refine ⟨A, h00, fun heq ↦ ?_, ⟨reducedVectorMatroidPivotIso K A h00⟩⟩
  have h11 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 1 1) heq
  rw [Matrix.tuckerPivot_apply_ne A (by decide : (1 : Fin 2) ≠ 0) (by decide : (1 : Fin 2) ≠ 0)]
    at h11; simp [A] at h11

/-- Over any division ring `K`, there exist `2 × 2` matrices whose reduced vector matroids on
`Fin 2 ⊕ Fin 2` witness both the presence and absence of loops and coloops. -/
theorem exists_reducedVectorMatroid_loopless_and_coloop_witness (K : Type*) [DivisionRing K] :
    ∃ A₁ A₂ : Matrix (Fin 2) (Fin 2) K,
      ((reducedVectorMatroid K A₁).Loopless ∧
        ∀ e, ¬ (reducedVectorMatroid K A₁).IsColoop e) ∧
      (¬ (reducedVectorMatroid K A₂).Loopless ∧
        ∃ e, (reducedVectorMatroid K A₂).IsColoop e) :=
  ⟨1, 0,
    ⟨(reducedVectorMatroid_loopless_iff K _).mpr fun j ↦ ⟨j, by simp⟩,
     (reducedVectorMatroid_forall_not_isColoop_iff K _).mpr fun i ↦ ⟨i, by simp⟩⟩,
    ⟨by rw [reducedVectorMatroid_loopless_iff]; push Not; exact ⟨0, fun i ↦ by simp⟩,
     ⟨Sum.inl 0, (reducedVectorMatroid_isColoop_inl_iff K _ 0).mpr fun j ↦ by simp⟩⟩⟩

end Matroid
