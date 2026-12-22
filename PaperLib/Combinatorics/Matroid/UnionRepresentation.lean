module

public import PaperLib.Combinatorics.Matroid.GenericMatrix
public import PaperLib.Combinatorics.Matroid.Intersection
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Brylawski's Matroid Union Representation and Edmonds' Augmenting-Path Characterization

Two foundational results on `Matroid.vectorMatroid`, `Matrix.colMatroid`, and
`Matroid.matroidUnion`:
1. **Brylawski's Linear Representation of Matroid Union**: for `v₁: α → (ι₁ → K)` and
   `v₂: α → (ι₂ → K)` with entries on finite `E: Set α` in `Set.range (algebraMap R K)` and
   `x: α → K` algebraically independent over `R` on `E`,
   `vectorMatroid K (unionRepVec v₁ v₂ x) E` equals the matroid union of the vector matroids
   (with subring, `R[M₁, M₂]` / `R[M₁]`, column-matrix, `FractionRing (MvPolynomial M₁.E K)`
   representability corollaries, and a sharpness counterexample for `R[M₁]` alone).
2. **Chordless Multi-Exchange and Edmonds' Augmenting-Path Characterization**: chordless
   fundamental-circuit multi-exchange preserves independence and closure in any matroid `M`,
   yielding soundness, reachability barriers, and the equivalence
   `(M₁.matroidUnion M₂).Indep (insert e (I₁ ∪ I₂)) ↔ ∃ q L, IsUnionAugPath M₁ M₂ I₁ I₂ e q L`.

## Main declarations & Source correspondence:
- `Matrix.entrySet`, `Matrix.unionRepMatrix`,
  `Matroid.unionRepVec`, `Matroid.vectorMatroid_unionRepVec_rk_le_matroidUnion_rk`.
- `Matroid.vectorMatroid_unionRepVec_eq_matroidUnion`,
  `Matroid.vectorMatroid_unionRepVec_eq_matroidUnion_of_subring`,
  `Matroid.vectorMatroid_unionRepMatrix_eq_matroidUnion_of_adjoin`,
  `Matroid.vectorMatroid_unionRepMatrix_eq_matroidUnion_of_adjoin_left`,
  `Matrix.colMatroid_fromRows_unionRep_eq_matroidUnion`,
  `Matroid.IsRepresentableOver.matroidUnion_fractionRing`.
- `Matrix.brylawskiCounterexampleLeft`,
  `Matrix.brylawskiCounterexampleRight`,
  `Matroid.algebraicIndependent_adjoin_brylawskiCounterexampleLeft`,
  `Matroid.vectorMatroid_unionRepMatrix_brylawskiCounterexample_ne`,
  `Matroid.exists_algebraicIndependent_adjoin_left_unionRepMatrix_ne`.
-
  `Matroid.Indep.indep_sdiff_range_union_range_of_chordless`,
  `Matroid.Indep.closure_sdiff_range_union_range_of_chordless`,
  `Matroid.Indep.indep_insert_sdiff_range_union_range_of_chordless`.
- &:
  `Matroid.UnionExchangeStep`, `Matroid.unionReachable`, `Matroid.IsUnionAugPath`,
  `Matroid.unionAugUpdateLeft`, `Matroid.unionAugUpdateRight`,
  `Matroid.IsUnionAugPath.matroidUnion_indep_insert`,
  `Matroid.unionReachable_subset_closure_left`, `Matroid.unionReachable_subset_closure_right`,
  `Matroid.matroidUnion_rk_insert_le_of_not_exists_isUnionAugPath`,
  `Matroid.matroidUnion_indep_insert_iff_exists_isUnionAugPath`.
-/

@[expose] public section

open Set Function Submodule
open scoped Matrix

/-! ### 1. Matrix Entries, Scaled Union Representations, and Unconditional Rank Bound -/

namespace Matrix

variable {α ι₁ ι₂ R : Type*}

/-- The set of all entries of a matrix `M : Matrix α ι₁ R`. -/
def entrySet (M : Matrix α ι₁ R) : Set R := Set.range (Function.uncurry M)

theorem entrySet_def (M : Matrix α ι₁ R) : M.entrySet = Set.range (Function.uncurry M) := rfl

@[simp, grind =] theorem mem_entrySet_iff (M : Matrix α ι₁ R) {r : R} :
    r ∈ M.entrySet ↔ ∃ i j, M i j = r := by simp [entrySet, Function.uncurry, Prod.exists]

@[simp] theorem entrySet_transpose (M : Matrix α ι₁ R) : Mᵀ.entrySet = M.entrySet := by
  ext r; simp only [mem_entrySet_iff, transpose_apply]; exact exists_comm

/-- Horizontally concatenated scaled matrix `(M₁ | diag(x) M₂)`. -/
def unionRepMatrix [Mul R] (M₁ : Matrix α ι₁ R) (M₂ : Matrix α ι₂ R) (x : α → R) :
    Matrix α (ι₁ ⊕ ι₂) R := Matrix.fromCols M₁ (Matrix.of fun e j ↦ x e * M₂ e j)

theorem unionRepMatrix_def [Mul R] (M₁ : Matrix α ι₁ R) (M₂ : Matrix α ι₂ R) (x : α → R) :
    unionRepMatrix M₁ M₂ x = Matrix.fromCols M₁ (Matrix.of fun e j ↦ x e * M₂ e j) := rfl

@[simp, grind =] theorem unionRepMatrix_apply_inl [Mul R] (M₁ : Matrix α ι₁ R) (M₂ : Matrix α ι₂ R)
    (x : α → R) (e : α) (j : ι₁) : unionRepMatrix M₁ M₂ x e (Sum.inl j) = M₁ e j := rfl

@[simp, grind =] theorem unionRepMatrix_apply_inr [Mul R] (M₁ : Matrix α ι₁ R) (M₂ : Matrix α ι₂ R)
    (x : α → R) (e : α) (j : ι₂) : unionRepMatrix M₁ M₂ x e (Sum.inr j) = x e * M₂ e j := rfl

theorem unionRepMatrix_eq_fromCols_diagonal_mul [Fintype α] [DecidableEq α] [Semiring R]
    (M₁ : Matrix α ι₁ R) (M₂ : Matrix α ι₂ R) (x : α → R) :
    unionRepMatrix M₁ M₂ x = Matrix.fromCols M₁ (Matrix.diagonal x * M₂) := by
  ext e j; cases j <;> simp [unionRepMatrix, Matrix.diagonal_mul]

theorem unionRepMatrix_row [Mul R] (M₁ : Matrix α ι₁ R) (M₂ : Matrix α ι₂ R) (x : α → R) (e : α) :
    (unionRepMatrix M₁ M₂ x).row e = Sum.elim (M₁.row e) (x e • M₂.row e) := by
  ext j; cases j <;> rfl

end Matrix

namespace Matroid

section UnionRepVecAndUpperBound

variable {α K V₁ V₂ : Type*}

/-- Every vector matroid on a finite ground set `E` (`[Finite E]`) is finite. -/
instance instFiniteVectorMatroid [DivisionRing K] [AddCommGroup V₁] [Module K V₁]
    (v : α → V₁) (E : Set α) [Finite E] : (vectorMatroid K v E).Finite := ⟨Set.toFinite E⟩

/-- The scaled direct-product vector family `fun e ↦ (v₁ e, x e • v₂ e)`. -/
def unionRepVec [SMul K V₂] (v₁ : α → V₁) (v₂ : α → V₂) (x : α → K) : α → V₁ × V₂ :=
  fun e ↦ (v₁ e, x e • v₂ e)

theorem unionRepVec_def [SMul K V₂] (v₁ : α → V₁) (v₂ : α → V₂) (x : α → K) :
    unionRepVec v₁ v₂ x = fun e ↦ (v₁ e, x e • v₂ e) := rfl

@[simp, grind =] theorem unionRepVec_apply [SMul K V₂] (v₁ : α → V₁) (v₂ : α → V₂) (x : α → K)
    (e : α) : unionRepVec v₁ v₂ x e = (v₁ e, x e • v₂ e) := rfl

/-- The row vector matroid of `Matrix.unionRepMatrix M₁ M₂ x` equals that of `unionRepVec`. -/
theorem vectorMatroid_unionRepMatrix_row_eq_unionRepVec [DivisionRing K] {ι₁ ι₂ : Type*}
    (M₁ : Matrix α ι₁ K) (M₂ : Matrix α ι₂ K) (x : α → K) (E : Set α) :
    vectorMatroid K (Matrix.unionRepMatrix M₁ M₂ x).row E =
      vectorMatroid K (unionRepVec M₁.row M₂.row x) E := by
  let φ := LinearEquiv.sumArrowLequivProdArrow ι₁ ι₂ K K
  rw [show unionRepVec M₁.row M₂.row x = φ.toLinearMap ∘ (Matrix.unionRepMatrix M₁ M₂ x).row by
    ext e j <;> rfl]
  exact (vectorMatroid_comp_of_injective φ.toLinearMap φ.injective _ E).symm

/-- **Unconditional Rank Upper Bound**: for any field `K`, finite `E`, and any `x : α → K`,
`(vectorMatroid K (unionRepVec v₁ v₂ x) E).rk X` is bounded by the matroid union rank. -/
theorem vectorMatroid_unionRepVec_rk_le_matroidUnion_rk [Field K]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    (v₁ : α → V₁) (v₂ : α → V₂) (x : α → K) (E : Set α) [Finite E] (X : Set α) :
    (vectorMatroid K (unionRepVec v₁ v₂ x) E).rk X ≤
      ((vectorMatroid K v₁ E).matroidUnion (vectorMatroid K v₂ E)).rk X := by
  have hE : E.Finite := Set.toFinite E
  obtain ⟨A, hAsub, hArkeq⟩ :=
    exists_matroidUnion_rk_eq (vectorMatroid K v₁ E) (vectorMatroid K v₂ E) X
  rw [vectorMatroid_ground, vectorMatroid_ground, union_self] at hAsub hArkeq; rw [hArkeq]
  have hAfin : (A ∩ E).Finite := hE.inter_of_right A
  have hN_le : (vectorMatroid K (unionRepVec v₁ v₂ x) E).rk X ≤
      (vectorMatroid K (unionRepVec v₁ v₂ x) E).rk A + ((X ∩ E) \ A).ncard := by
    rw [← (vectorMatroid K (unionRepVec v₁ v₂ x) E).rk_inter_ground X, vectorMatroid_ground]
    exact (isMatroidRankOn_rk _).le_add_ncard_sdiff hAsub inter_subset_right
      (hE.subset inter_subset_right).sdiff
  have _ := Module.Finite.span_of_finite K (hAfin.image v₁)
  have _ := Module.Finite.span_of_finite K (hAfin.image v₂)
  have _ := Module.Finite.span_of_finite K (hAfin.image (unionRepVec v₁ v₂ x))
  have _ : Module.Finite K ↥((span K (v₁ '' (A ∩ E))).prod (span K (v₂ '' (A ∩ E)))) :=
    Module.Finite.equiv (Submodule.prodEquiv _ _).symm
  have hNrkA : (vectorMatroid K (unionRepVec v₁ v₂ x) E).rk A ≤
      (vectorMatroid K v₁ E).rk A + (vectorMatroid K v₂ E).rk A := by
    rw [vectorMatroid_rk_eq_finrank K _ E A, vectorMatroid_rk_eq_finrank K v₁ E A,
      vectorMatroid_rk_eq_finrank K v₂ E A]
    have hsub : span K (unionRepVec v₁ v₂ x '' (A ∩ E)) ≤
        (span K (v₁ '' (A ∩ E))).prod (span K (v₂ '' (A ∩ E))) :=
      span_le.mpr fun _ ⟨e, he, h⟩ ↦ h ▸ ⟨subset_span (mem_image_of_mem v₁ he),
        Submodule.smul_mem _ (x e) (subset_span (mem_image_of_mem v₂ he))⟩
    exact (Submodule.finrank_mono hsub).trans_eq
      ((LinearEquiv.finrank_eq (Submodule.prodEquiv _ _)).trans Module.finrank_prod)
  omega

/-- Every independent set of `vectorMatroid K (unionRepVec v₁ v₂ x) E` is independent in the
matroid union `(vectorMatroid K v₁ E).matroidUnion (vectorMatroid K v₂ E)` for any `x : α → K`. -/
theorem matroidUnion_indep_of_vectorMatroid_unionRepVec_indep [Field K]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {v₁ : α → V₁} {v₂ : α → V₂} {x : α → K} {E F : Set α} [Finite E]
    (hF : (vectorMatroid K (unionRepVec v₁ v₂ x) E).Indep F) :
    ((vectorMatroid K v₁ E).matroidUnion (vectorMatroid K v₂ E)).Indep F := by
  have hFE : F ⊆ E := hF.subset_ground; have hFfin := (Set.toFinite E).subset hFE
  have hrk_le := vectorMatroid_unionRepVec_rk_le_matroidUnion_rk v₁ v₂ x E F
  rw [hF.rk_eq_ncard] at hrk_le
  have hU_le := ((vectorMatroid K v₁ E).matroidUnion (vectorMatroid K v₂ E)).rk_le_ncard hFfin
  rw [← ((vectorMatroid K v₁ E).matroidUnion (vectorMatroid K v₂ E)).nullity_eq_zero_iff_indep
      (by simp [hFE]) hFfin, nullity_def, matroidUnion_ground, vectorMatroid_ground,
    vectorMatroid_ground, union_self, inter_eq_self_of_subset_left hFE]
  omega

end UnionRepVecAndUpperBound

/-! ### 2. Brylawski's Linear Representation of Matroid Union and Sharpness Counterexample -/

section Brylawski

variable {α K R ι₁ ι₂ : Type*}

private lemma exists_det_ne_zero_of_linearIndependent [Field K] {I ι : Type*}
    [Fintype I] [DecidableEq I] {u : I → (ι → K)} (hu : LinearIndependent K u) :
    ∃ g : I → ι, (Matrix.of fun i k ↦ u i (g k)).det ≠ 0 := by
  classical
  let col : ι → (I → K) := fun j i ↦ u i j
  have hspan_top : span K (col '' Set.univ) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ_ne, hφ_le⟩ :=
      Submodule.exists_le_ker_of_lt_top (span K (col '' Set.univ)) (lt_top_iff_ne_top.mpr hne)
    let c : I → K := fun i ↦ φ (Pi.single i 1)
    have hφ_eval (w : I → K) : φ w = ∑ i : I, c i * w i := by
      conv_lhs => rw [show w = ∑ i : I, w i • Pi.single i (1 : K) by
        ext i; simp [Finset.sum_apply, Pi.single_apply]]
      exact (map_sum φ _ _).trans (Finset.sum_congr rfl fun i _ ↦ by simp [c, mul_comm])
    have hc0 (i : I) : c i = 0 := linearIndependent_iff'.mp hu Finset.univ c (by
      ext j; rw [Finset.sum_apply]
      simpa [col, hφ_eval] using hφ_le (subset_span ⟨j, trivial, rfl⟩)) i (Finset.mem_univ i)
    exact hφ_ne (LinearMap.ext fun w ↦ by
      rw [LinearMap.zero_apply, hφ_eval]; exact Finset.sum_eq_zero fun i _ ↦ by simp [hc0 i])
  obtain ⟨B, hB⟩ := (vectorMatroid K col Set.univ).exists_isBase
  let _ : Fintype B := hB.finite.fintype
  have hBcard : Fintype.card I = Fintype.card B := by
    have hnc := hB.ncard_eq_rank
    rw [vectorMatroid_rank_eq_finrank K col Set.univ, hspan_top, finrank_top, Module.finrank_pi,
      ncard_eq_toFinset_card' B, toFinset_card] at hnc; exact hnc.symm
  obtain ⟨e⟩ := Fintype.card_eq.mp hBcard
  exact ⟨fun k ↦ (e k).val, Matrix.nonsingular_iff_det_ne_zero.mp
    (Matrix.linearIndependent_col_iff.mp (hB.indep.2.comp e e.injective))⟩

/-- **Brylawski's Linear Representation of Matroid Union (general `R`-algebra form)**:
if `v₁ : α → (ι₁ → K)` and `v₂ : α → (ι₂ → K)` take values on a finite `E : Set α` in
`Set.range (algebraMap R K)`, and `x : α → K` is algebraically independent over `R` on `E`, then
`vectorMatroid K (unionRepVec v₁ v₂ x) E` equals the matroid union of the vector matroids. -/
theorem vectorMatroid_unionRepVec_eq_matroidUnion [CommRing R] [Field K] [Algebra R K]
    (v₁ : α → (ι₁ → K)) (v₂ : α → (ι₂ → K)) (x : α → K) (E : Set α) [Finite E]
    (hv₁ : ∀ e ∈ E, ∀ j, v₁ e j ∈ Set.range (algebraMap R K))
    (hv₂ : ∀ e ∈ E, ∀ j, v₂ e j ∈ Set.range (algebraMap R K))
    (hx : AlgebraicIndependent R (fun e : E ↦ x e)) :
    vectorMatroid K (unionRepVec v₁ v₂ x) E =
      (vectorMatroid K v₁ E).matroidUnion (vectorMatroid K v₂ E) := by
  classical
  have hE : E.Finite := Set.toFinite E
  refine ext_indep (by simp) fun F hFE ↦ ?_; rw [vectorMatroid_ground] at hFE
  refine ⟨matroidUnion_indep_of_vectorMatroid_unionRepVec_indep, fun hFu ↦ ?_⟩
  obtain ⟨I₁, I₂, hI₁, hI₂, hdisj, rfl⟩ :=
    (matroidUnion_indep_iff_disjoint (vectorMatroid K v₁ E) (vectorMatroid K v₂ E)).mp hFu
  rw [vectorMatroid_indep_iff] at hI₁ hI₂ ⊢; refine ⟨hFE, ?_⟩
  let _ : Fintype I₁ := (hE.subset hI₁.1).fintype; let _ : Fintype I₂ := (hE.subset hI₂.1).fintype
  obtain ⟨g₁, hdet₁⟩ := exists_det_ne_zero_of_linearIndependent hI₁.2
  obtain ⟨g₂, hdet₂⟩ := exists_det_ne_zero_of_linearIndependent hI₂.2
  let f : I₁ ⊕ I₂ → α := Sum.elim Subtype.val Subtype.val
  have hfE (r : I₁ ⊕ I₂) : f r ∈ E :=
      Sum.casesOn r (fun i ↦ hI₁.1 i.property) (fun i ↦ hI₂.1 i.property)
  let a₁ : (I₁ ⊕ I₂) → I₁ → R := fun r k ↦ (hv₁ (f r) (hfE r) (g₁ k)).choose
  let a₂ : (I₁ ⊕ I₂) → I₂ → R := fun r k ↦ (hv₂ (f r) (hfE r) (g₂ k)).choose
  have ha₁ (r k) : algebraMap R K (a₁ r k) = v₁ (f r) (g₁ k) :=
    (hv₁ (f r) (hfE r) (g₁ k)).choose_spec
  have ha₂ (r k) : algebraMap R K (a₂ r k) = v₂ (f r) (g₂ k) :=
    (hv₂ (f r) (hfE r) (g₂ k)).choose_spec
  let P : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) (MvPolynomial E R) := Matrix.of fun r c ↦ match c with
    | Sum.inl k => MvPolynomial.C (a₁ r k)
    | Sum.inr k => MvPolynomial.X ⟨f r, hfE r⟩ * MvPolynomial.C (a₂ r k)
  let ev₀ : MvPolynomial E R →ₐ[R] K :=
    MvPolynomial.aeval (fun e : E ↦ if (e : α) ∈ I₁ then (0 : K) else 1)
  have hPmap₀ : P.map ev₀ =
      Matrix.fromBlocks (Matrix.of fun (i k : I₁) ↦ v₁ i.val (g₁ k)) (0 : Matrix I₁ I₂ K)
        (Matrix.of fun (i : I₂) (k : I₁) ↦ v₁ i.val (g₁ k))
        (Matrix.of fun (i k : I₂) ↦ v₂ i.val (g₂ k)) := by
    ext r c; cases r with
    | inl i => cases c <;> simp [P, ev₀, f, ha₁, i.property]
    | inr i => cases c <;> simp [P, ev₀, f, ha₁, ha₂, Set.disjoint_right.mp hdisj i.property]
  have hPdet_ne : P.det ≠ 0 := fun h0 ↦ by
    have hev₀ : ev₀.toRingHom P.det = 0 := by rw [h0, map_zero]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, show P.map ev₀.toRingHom = P.map ev₀ from rfl,
      hPmap₀, Matrix.det_fromBlocks_zero₁₂] at hev₀
    exact mul_ne_zero hdet₁ hdet₂ hev₀
  let B : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) K := Matrix.of fun r c ↦ match c with
    | Sum.inl k => v₁ (f r) (g₁ k) | Sum.inr k => x (f r) * v₂ (f r) (g₂ k)
  let ev : MvPolynomial E R →ₐ[R] K := MvPolynomial.aeval (fun e : E ↦ x e)
  have hPmap : P.map ev = B := by ext r c; cases c <;> simp [P, B, ev, ha₁, ha₂]
  have hBdet_ne : B.det ≠ 0 := fun h0 ↦ hPdet_ne ((algebraicIndependent_iff_injective_aeval.mp hx)
    (by rw [map_zero, show ev P.det = ev.toRingHom P.det from rfl, RingHom.map_det,
      RingHom.mapMatrix_apply, show P.map ev.toRingHom = P.map ev from rfl, hPmap, h0]))
  let proj : ((ι₁ → K) × (ι₂ → K)) →ₗ[K] (I₁ ⊕ I₂ → K) :=
    { toFun := fun p c ↦ match c with | Sum.inl k => p.1 (g₁ k) | Sum.inr k => p.2 (g₂ k)
      map_add' := fun _ _ ↦ by ext c; cases c <;> rfl
      map_smul' := fun _ _ ↦ by ext c; cases c <;> rfl }
  have hsum_li : LinearIndependent K (fun r : I₁ ⊕ I₂ ↦ unionRepVec v₁ v₂ x (f r)) :=
    LinearIndependent.of_comp proj
      ((show proj ∘ (fun r : I₁ ⊕ I₂ ↦ unionRepVec v₁ v₂ x (f r)) = B.row by
          ext r c; cases c <;> rfl) ▸
        (Matrix.nonsingular_iff_det_ne_zero.mpr hBdet_ne).linearIndependent_row)
  let eF : I₁ ⊕ I₂ ≃ ↑(I₁ ∪ I₂) :=
    { toFun := Sum.elim (fun i ↦ ⟨i.val, Or.inl i.property⟩) (fun i ↦ ⟨i.val, Or.inr i.property⟩)
      invFun := fun y ↦ if h : y.val ∈ I₁ then Sum.inl ⟨y.val, h⟩
        else Sum.inr ⟨y.val, y.property.resolve_left h⟩
      left_inv := fun r ↦ by
        cases r with | inl i => simp [i.property] | inr i => simp [Set.disjoint_right.mp hdisj
            i.property]
      right_inv := fun y ↦ by by_cases h : y.val ∈ I₁ <;> simp [h] }
  exact (linearIndependent_equiv eF).mp
    ((funext fun r ↦ by cases r <;> rfl : (fun y : ↑(I₁ ∪ I₂) ↦ unionRepVec v₁ v₂ x y.val) ∘ eF =
      fun r : I₁ ⊕ I₂ ↦ unionRepVec v₁ v₂ x (f r)) ▸ hsum_li)

/-- Subring specialization of Brylawski's linear representation theorem. -/
theorem vectorMatroid_unionRepVec_eq_matroidUnion_of_subring [Field K] (S : Subring K)
    (v₁ : α → (ι₁ → K)) (v₂ : α → (ι₂ → K)) (x : α → K) (E : Set α) [Finite E]
    (hv₁ : ∀ e ∈ E, ∀ j, v₁ e j ∈ S) (hv₂ : ∀ e ∈ E, ∀ j, v₂ e j ∈ S)
    (hx : AlgebraicIndependent S (fun e : E ↦ x e)) :
    vectorMatroid K (unionRepVec v₁ v₂ x) E =
      (vectorMatroid K v₁ E).matroidUnion (vectorMatroid K v₂ E) :=
  vectorMatroid_unionRepVec_eq_matroidUnion (R := S) v₁ v₂ x E
    (fun e he j ↦ ⟨⟨v₁ e j, hv₁ e he j⟩, rfl⟩) (fun e he j ↦ ⟨⟨v₂ e j, hv₂ e he j⟩, rfl⟩) hx

/-- **Brylawski's Row-Matrix Union Theorem over `R[M₁, M₂]`**. -/
theorem vectorMatroid_unionRepMatrix_eq_matroidUnion_of_adjoin [CommRing R] [Field K] [Algebra R K]
    [Finite α] (M₁ : Matrix α ι₁ K) (M₂ : Matrix α ι₂ K) (x : α → K)
    (hx : AlgebraicIndependent (Algebra.adjoin R (M₁.entrySet ∪ M₂.entrySet)) x) :
    vectorMatroid K (Matrix.unionRepMatrix M₁ M₂ x).row Set.univ =
      (vectorMatroid K M₁.row Set.univ).matroidUnion (vectorMatroid K M₂.row Set.univ) := by
  rw [vectorMatroid_unionRepMatrix_row_eq_unionRepVec]
  exact vectorMatroid_unionRepVec_eq_matroidUnion
    (R := Algebra.adjoin R (M₁.entrySet ∪ M₂.entrySet)) M₁.row M₂.row x Set.univ
    (fun e _ j ↦ ⟨⟨M₁ e j, Algebra.subset_adjoin (Or.inl ⟨(e, j), rfl⟩)⟩, rfl⟩)
    (fun e _ j ↦ ⟨⟨M₂ e j, Algebra.subset_adjoin (Or.inr ⟨(e, j), rfl⟩)⟩, rfl⟩)
    (hx.comp Subtype.val Subtype.val_injective)

/-- Specialization when all entries of `M₂` lie in `R[M₁]` (`Algebra.adjoin R M₁.entrySet`). -/
theorem vectorMatroid_unionRepMatrix_eq_matroidUnion_of_adjoin_left [CommRing R] [Field K]
    [Algebra R K] [Finite α] (M₁ : Matrix α ι₁ K) (M₂ : Matrix α ι₂ K) (x : α → K)
    (hx : AlgebraicIndependent (Algebra.adjoin R M₁.entrySet) x)
    (hM₂ : M₂.entrySet ⊆ (Algebra.adjoin R M₁.entrySet : Set K)) :
    vectorMatroid K (Matrix.unionRepMatrix M₁ M₂ x).row Set.univ =
      (vectorMatroid K M₁.row Set.univ).matroidUnion (vectorMatroid K M₂.row Set.univ) :=
  vectorMatroid_unionRepMatrix_eq_matroidUnion_of_adjoin M₁ M₂ x
    ((le_antisymm (Algebra.adjoin_le (union_subset Algebra.subset_adjoin hM₂))
      (Algebra.adjoin_mono subset_union_left)).symm ▸ hx)

private lemma linearIndependent_map_fieldHom {L : Type*} [Field K] [Field L] (φ : K →+* L)
    {I ι : Type*} {v : I → (ι → K)} :
    LinearIndependent L (fun i j ↦ φ (v i j)) ↔ LinearIndependent K v := by
  classical
  refine ⟨fun hL ↦ linearIndependent_iff'.mpr fun s c hc i hi ↦ φ.injective (by
    rw [map_zero]; exact linearIndependent_iff'.mp hL s (φ ∘ c) (by
      ext j; have h0 : φ ((∑ k ∈ s, c k • v k) j) = 0 := by rw [hc]; exact map_zero φ
      simpa [Finset.sum_apply, map_sum, map_mul] using h0) i hi), fun hK ↦
    linearIndependent_iff'.mpr fun s c hc i hi ↦ ?_⟩
  obtain ⟨g, hdet⟩ :=
    exists_det_ne_zero_of_linearIndependent (hK.comp (Subtype.val : s → I) Subtype.val_injective)
  let A : Matrix s s K := Matrix.of fun r k ↦ v r.val (g k)
  have hdetL : (A.map φ).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact (map_ne_zero φ).mpr hdet
  exact linearIndependent_iff'.mp
    (Matrix.nonsingular_iff_det_ne_zero.mpr hdetL).linearIndependent_row Finset.univ
    (fun r : s ↦ c r.val) (by
      ext k; simpa [A, Finset.sum_apply, Finset.sum_attach s (fun r ↦ c r * φ (v r (g k)))]
        using congr_fun hc (g k)) ⟨i, hi⟩ (Finset.mem_univ _)

private lemma vectorMatroid_finsupp_eq_map_fieldHom {L ι : Type*} [Field K] [Field L]
    (φ : K →+* L) (v : α → (ι →₀ K)) (E : Set α) :
    vectorMatroid K v E = vectorMatroid L (fun a j ↦ φ (v a j)) E := by
  refine ext_indep rfl fun I hIE ↦ ?_; rw [vectorMatroid_ground] at hIE
  rw [vectorMatroid_indep_iff, vectorMatroid_indep_iff, and_iff_right hIE, and_iff_right hIE]
  exact (LinearMap.linearIndependent_iff (Finsupp.lcoeFun : (ι →₀ K) →ₗ[K] (ι → K))
    (LinearMap.ker_eq_bot.mpr DFunLike.coe_injective)).symm.trans
    (linearIndependent_map_fieldHom φ (v := fun x : I ↦ fun j : ι ↦ v x.val j)).symm

/-- **Representability of Binary Matroid Union over `FractionRing (MvPolynomial M₁.E K)`**:
if finite `M₁, M₂` with `M₁.E = M₂.E` are both `K`-representable, then `M₁.matroidUnion M₂` is
representable over `FractionRing (MvPolynomial M₁.E K)`. -/
theorem IsRepresentableOver.matroidUnion_fractionRing [Field K] {M₁ M₂ : Matroid α}
    [M₁.Finite] [M₂.Finite] (hE : M₁.E = M₂.E)
    (hM₁ : M₁.IsRepresentableOver K) (hM₂ : M₂.IsRepresentableOver K) :
    (M₁.matroidUnion M₂).IsRepresentableOver (FractionRing (MvPolynomial M₁.E K)) := by
  classical
  let P := MvPolynomial M₁.E K; let L := FractionRing P; let φ : K →+* L := algebraMap K L
  obtain ⟨v₁, hv₁⟩ := hM₁; obtain ⟨v₂, hv₂⟩ := hM₂
  let w₁ : α → (M₁.E → L) := fun a j ↦ φ (v₁ a j); let w₂ : α → (M₂.E → L) := fun a j ↦ φ (v₂ a j)
  have hM₁L : M₁ = vectorMatroid L w₁ M₁.E :=
    hv₁.trans (vectorMatroid_finsupp_eq_map_fieldHom φ v₁ _)
  have hM₂L : M₂ = vectorMatroid L w₂ M₁.E :=
    hv₂.trans ((vectorMatroid_finsupp_eq_map_fieldHom φ v₂ M₂.E).trans (congrArg _ hE.symm))
  let _ : Finite M₁.E := M₁.ground_finite.to_subtype
  let x : α → L := fun a ↦ if ha : a ∈ M₁.E then algebraMap P L (MvPolynomial.X ⟨a, ha⟩) else 0
  have hx : AlgebraicIndependent K (fun e : M₁.E ↦ x e) :=
    (show (fun e : M₁.E ↦ x e) = (IsScalarTower.toAlgHom K P L) ∘ MvPolynomial.X by
      ext e; simp [x, e.property]) ▸
      (MvPolynomial.algebraicIndependent_X M₁.E K).map' (IsFractionRing.injective P L)
  have hrep := vectorMatroid_unionRepVec_eq_matroidUnion (R := K) w₁ w₂ x M₁.E
    (fun e _ j ↦ ⟨v₁ e j, rfl⟩) (fun e _ j ↦ ⟨v₂ e j, rfl⟩) hx
  refine IsRepresentableOver.of_vectorMatroid (v := unionRepVec w₁ w₂ x)
    (ext_indep (by simp) fun I _ ↦ ?_)
  rw [show (M₁.matroidUnion M₂).E = M₁.E by rw [matroidUnion_ground, ← hE, union_self],
    hrep, matroidUnion_indep_iff, matroidUnion_indep_iff, ← hM₁L, ← hM₂L]

end Brylawski

end Matroid

namespace Matrix

/-- **Brylawski Column-Matrix Union Theorem**: for `M₁ : Matrix ι₁ E K`, `M₂ : Matrix ι₂ E K`
with `[Finite E]`, entries in `Set.range (algebraMap R K)`, and `AlgebraicIndependent R x`, the
column matroid of `Matrix.fromRows M₁ (Matrix.of fun i e ↦ x e * M₂ i e)` equals
`M₁.colMatroid.matroidUnion M₂.colMatroid`. -/
theorem colMatroid_fromRows_unionRep_eq_matroidUnion {R K ι₁ ι₂ E : Type*}
    [CommRing R] [Field K] [Algebra R K] [Finite E]
    (M₁ : Matrix ι₁ E K) (M₂ : Matrix ι₂ E K) (x : E → K)
    (hM₁ : ∀ i e, M₁ i e ∈ Set.range (algebraMap R K))
    (hM₂ : ∀ i e, M₂ i e ∈ Set.range (algebraMap R K))
    (hx : AlgebraicIndependent R x) :
    (Matrix.fromRows M₁ (Matrix.of fun i e ↦ x e * M₂ i e)).colMatroid =
      M₁.colMatroid.matroidUnion M₂.colMatroid := by
  have hrow : (Matrix.fromRows M₁ (Matrix.of fun i e ↦ x e * M₂ i e)).colMatroid =
      Matroid.vectorMatroid K (unionRepMatrix M₁ᵀ M₂ᵀ x).row Set.univ :=
    (colMatroid_def _).trans (Matroid.vectorMatroid_congr fun _ _ ↦ by ext r; cases r <;> rfl)
  rw [hrow, Matroid.vectorMatroid_unionRepMatrix_row_eq_unionRepVec]
  exact Matroid.vectorMatroid_unionRepVec_eq_matroidUnion (R := R) M₁ᵀ.row M₂ᵀ.row x Set.univ
    (fun e _ i ↦ hM₁ i e) (fun e _ i ↦ hM₂ i e) (hx.comp Subtype.val Subtype.val_injective)

/-- Left `2 × 1` all-ones matrix `M₁ = [1; 1]` for the Brylawski sharpness counterexample. -/
def brylawskiCounterexampleLeft (K : Type*) [One K] : Matrix (Fin 2) (Fin 1) K :=
  Matrix.of fun _ _ ↦ 1

/-- Right `2 × 1` matrix `M₂ = [x₀⁻¹; x₁⁻¹]` for the Brylawski sharpness counterexample. -/
def brylawskiCounterexampleRight {K : Type*} [Inv K] (x : Fin 2 → K) : Matrix (Fin 2) (Fin 1) K :=
  Matrix.of fun i _ ↦ (x i)⁻¹

end Matrix

namespace Matroid

section BrylawskiSharpness

/-- Any `x : Fin 2 → K` algebraically independent over `R` is algebraically independent over
`R[M₁]` for `M₁ = Matrix.brylawskiCounterexampleLeft K`, since `R[M₁] = R`. -/
theorem algebraicIndependent_adjoin_brylawskiCounterexampleLeft {R K : Type*}
    [CommRing R] [Field K] [Algebra R K] {x : Fin 2 → K} (hx : AlgebraicIndependent R x) :
    AlgebraicIndependent (Algebra.adjoin R (Matrix.brylawskiCounterexampleLeft K).entrySet) x := by
  let A := Algebra.adjoin R (Matrix.brylawskiCounterexampleLeft K).entrySet
  have hA_eq : A = ⊥ := le_antisymm (Algebra.adjoin_le fun r hr ↦ by
    obtain ⟨_, _, rfl⟩ := (Matrix.mem_entrySet_iff _).mp hr; exact ⟨1, map_one _⟩) bot_le
  let eB := Algebra.botEquivOfInjective (R := R) (A := K) hx.algebraMap_injective
  let eA : A ≃+* R :=
    (RingEquiv.subsemiringCongr (congr_arg Subalgebra.toSubsemiring hA_eq)).trans eB.toRingEquiv
  have hcomp : (MvPolynomial.aeval (R := R) x).toRingHom.comp (MvPolynomial.map eA.toRingHom) =
      (MvPolynomial.aeval (R := A) x).toRingHom := by
    ext a
    · have ha_bot : a.val ∈ (⊥ : Subalgebra R K) := by rw [← hA_eq]; exact a.property
      obtain ⟨c, hc⟩ := Algebra.mem_bot.mp ha_bot
      have heA : eA a = c := by
        change eB ⟨a.val, ha_bot⟩ = c
        rw [show (⟨a.val, ha_bot⟩ : (⊥ : Subalgebra R K)) = eB.symm c from Subtype.ext hc.symm,
          eB.apply_symm_apply]
      simpa [heA] using hc
    · simp
  exact algebraicIndependent_iff_injective_aeval.mpr fun p q hpq ↦
    MvPolynomial.map_injective eA.toRingHom eA.injective
      ((algebraicIndependent_iff_injective_aeval.mp hx)
        ((congr_arg (fun f : MvPolynomial (Fin 2) A →+* K ↦ f p = f q) hcomp).mpr hpq))

/-- **Sharpness Counterexample (Brylawski's Lemma with `R[M₁]` alone)**: for `M₁ = [1; 1]` and
`M₂ = [x₀⁻¹; x₁⁻¹]` with `AlgebraicIndependent R x`, the row matroid of
`Matrix.unionRepMatrix M₁ M₂ x` strictly differs from the union of the row matroids of `M₁, M₂`. -/
theorem vectorMatroid_unionRepMatrix_brylawskiCounterexample_ne {R K : Type*}
    [CommRing R] [Nontrivial R] [Field K] [Algebra R K] {x : Fin 2 → K}
    (hx : AlgebraicIndependent R x) :
    let M₁ := Matrix.brylawskiCounterexampleLeft K
    let M₂ := Matrix.brylawskiCounterexampleRight x
    vectorMatroid K (Matrix.unionRepMatrix M₁ M₂ x).row Set.univ ≠
      (vectorMatroid K M₁.row Set.univ).matroidUnion (vectorMatroid K M₂.row Set.univ) := by
  intro M₁ M₂ heq
  have huniv : ((vectorMatroid K M₁.row Set.univ).matroidUnion
      (vectorMatroid K M₂.row Set.univ)).Indep Set.univ :=
    (matroidUnion_indep_iff _ _).mpr ⟨{0}, {1},
      ⟨subset_univ _, linearIndependent_unique_iff.mpr fun h ↦ one_ne_zero (congr_fun h 0)⟩,
      ⟨subset_univ _, linearIndependent_unique_iff.mpr fun h ↦
        inv_ne_zero (hx.ne_zero 1) (congr_fun h 0)⟩,
      by ext i; fin_cases i <;> simp⟩
  rw [← heq, vectorMatroid_indep_iff] at huniv
  have hrow_eq : (Matrix.unionRepMatrix M₁ M₂ x).row 0 = (Matrix.unionRepMatrix M₁ M₂ x).row 1 := by
    ext j; cases j with
    | inl _ => rfl
    | inr _ =>
      simp only [Matrix.row_apply, Matrix.unionRepMatrix_apply_inr, M₂,
        Matrix.brylawskiCounterexampleRight, Matrix.of_apply]
      rw [mul_inv_cancel₀ (hx.ne_zero 0), mul_inv_cancel₀ (hx.ne_zero 1)]
  exact Fin.zero_ne_one (congr_arg Subtype.val
    (huniv.2.injective (a₁ := ⟨0, trivial⟩) (a₂ := ⟨1, trivial⟩) hrow_eq))

universe u in
/-- Unconditional existential sharpness witness over `FractionRing (MvPolynomial (Fin 2) k)` for
any integral domain `k`. -/
theorem exists_algebraicIndependent_adjoin_left_unionRepMatrix_ne (k : Type u) [CommRing k]
    [IsDomain k] :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (M₁ M₂ : Matrix (Fin 2) (Fin 1) K)
      (x : Fin 2 → K),
      AlgebraicIndependent (Algebra.adjoin k M₁.entrySet) x ∧
      vectorMatroid K (Matrix.unionRepMatrix M₁ M₂ x).row Set.univ ≠
        (vectorMatroid K M₁.row Set.univ).matroidUnion (vectorMatroid K M₂.row Set.univ) := by
  let P := MvPolynomial (Fin 2) k; let K := FractionRing P
  let x : Fin 2 → K := (IsScalarTower.toAlgHom k P K) ∘ MvPolynomial.X
  have hx : AlgebraicIndependent k x :=
    (MvPolynomial.algebraicIndependent_X (Fin 2) k).map' (IsFractionRing.injective P K)
  exact ⟨K, inferInstance, inferInstance, Matrix.brylawskiCounterexampleLeft K,
    Matrix.brylawskiCounterexampleRight x, x,
    algebraicIndependent_adjoin_brylawskiCounterexampleLeft hx,
    vectorMatroid_unionRepMatrix_brylawskiCounterexample_ne hx⟩

end BrylawskiSharpness

/-! ### 3. Chordless Multi-Exchange Lemma for Arbitrary Matroids -/

section ChordlessExchange

variable {α : Type*}

private lemma range_fin_succ_insert {k : ℕ} (f : Fin (k + 1) → α) :
    insert (f 0) (Set.range (f ∘ Fin.succ)) = Set.range f := by
  ext x; simp only [mem_insert_iff, mem_range, comp_apply, Fin.exists_fin_succ, eq_comm]

private lemma indep_and_closure_sdiff_range_union_range_of_chordless
    {M : Matroid α} {I : Set α} (hI : M.Indep I) :
    ∀ {k : ℕ} {a b : Fin k → α},
      Injective a → Injective b → (∀ r, a r ∉ I) → (∀ r, a r ∈ M.closure I) →
      (∀ r, b r ∈ M.fundCircuit (a r) I \ {a r}) →
      (∀ r r' : Fin k, r < r' → b r' ∉ M.fundCircuit (a r) I) →
      M.Indep ((I \ Set.range b) ∪ Set.range a) ∧
        M.closure ((I \ Set.range b) ∪ Set.range a) = M.closure I
  | 0, _, _, _, _, _, _, _, _ => by simp [Set.range_eq_empty, hI]
  | k + 1, a, b, ha_inj, hb_inj, ha_notMem, ha_cl, hb_mem, hno_chord => by
    have ⟨hJ, hJcl⟩ := indep_and_closure_sdiff_range_union_range_of_chordless hI
      (a := a ∘ Fin.succ) (b := b ∘ Fin.succ)
      (ha_inj.comp (Fin.succ_injective k)) (hb_inj.comp (Fin.succ_injective k))
      (fun r ↦ ha_notMem r.succ) (fun r ↦ ha_cl r.succ) (fun r ↦ hb_mem r.succ)
      (fun r r' hlt ↦ hno_chord r.succ r'.succ (Fin.succ_lt_succ_iff.mpr hlt))
    let J := (I \ Set.range (b ∘ Fin.succ)) ∪ Set.range (a ∘ Fin.succ)
    have hb0I : b 0 ∈ I :=
      (M.fundCircuit_subset_insert (a 0) I (hb_mem 0).1).resolve_left (hb_mem 0).2
    have ha0J : a 0 ∉ J := by
      rintro (⟨h1, _⟩ | ⟨r, hr⟩)
      · exact ha_notMem 0 h1
      · exact Fin.succ_ne_zero r (ha_inj hr)
    have hC0 := hI.fundCircuit_isCircuit (ha_cl 0) (ha_notMem 0)
    have hC0_sub : M.fundCircuit (a 0) I ⊆ insert (a 0) J := fun x hx ↦
      (M.fundCircuit_subset_insert (a 0) I hx).elim (fun h ↦ h ▸ mem_insert _ _) fun hxI ↦
        mem_insert_of_mem _ (Or.inl ⟨hxI, fun ⟨r, hr⟩ ↦ by
          rw [← hr] at hx; exact hno_chord 0 r.succ (Fin.succ_pos r) hx⟩)
    have ha0_clJ : a 0 ∈ M.closure J := hJcl.symm ▸ ha_cl 0
    have hind_ins : M.Indep (insert (a 0) J \ {b 0}) :=
      (hJ.mem_fundCircuit_iff ha0_clJ ha0J).mp
        ((hC0.eq_fundCircuit_of_subset hJ hC0_sub) ▸ (hb_mem 0).1)
    have hset_eq : insert (a 0) J \ {b 0} = (I \ Set.range b) ∪ Set.range a := by
      ext x; simp only [J, mem_sdiff, mem_insert_iff, mem_union, mem_singleton_iff,
        ← range_fin_succ_insert a, ← range_fin_succ_insert b]
      have : x = a 0 → x ≠ b 0 := fun h ↦ h ▸ Ne.symm (hb_mem 0).2
      have : x ∈ Set.range (a ∘ Fin.succ) → x ≠ b 0 :=
        fun ⟨_, hr⟩ h ↦ ha_notMem _ ((hr.trans h).symm ▸ hb0I)
      tauto
    rw [hset_eq] at hind_ins
    refine ⟨hind_ins, subset_antisymm ?_ ?_⟩
    · rw [← hset_eq, ← hJcl]
      exact (M.closure_subset_closure sdiff_subset).trans
        (M.closure_insert_eq_of_mem_closure ha0_clJ).subset
    · have hb0_cl : b 0 ∈ M.closure ((I \ Set.range b) ∪ Set.range a) := by
        rw [← hset_eq]; exact M.closure_subset_closure (sdiff_subset_sdiff_left hC0_sub)
          (hC0.mem_closure_sdiff_singleton_of_mem (hb_mem 0).1)
      refine hJcl ▸ M.closure_subset_closure_of_subset_closure fun x hx ↦ ?_
      by_cases hxb : x = b 0
      · exact hxb ▸ hb0_cl
      · exact M.subset_closure _ hind_ins.subset_ground (hset_eq ▸ ⟨mem_insert_of_mem _ hx, hxb⟩)

/-- **Chordless Multi-Exchange Independence**: `(I \ Set.range b) ∪ Set.range a` is independent. -/
theorem Indep.indep_sdiff_range_union_range_of_chordless {M : Matroid α} {I : Set α}
    (hI : M.Indep I) {k : ℕ} {a b : Fin k → α} (ha_inj : Injective a) (hb_inj : Injective b)
    (ha_notMem : ∀ r, a r ∉ I) (ha_cl : ∀ r, a r ∈ M.closure I)
    (hb_mem : ∀ r, b r ∈ M.fundCircuit (a r) I \ {a r})
    (hno_chord : ∀ r r' : Fin k, r < r' → b r' ∉ M.fundCircuit (a r) I) :
    M.Indep ((I \ Set.range b) ∪ Set.range a) :=
  (indep_and_closure_sdiff_range_union_range_of_chordless hI ha_inj hb_inj ha_notMem ha_cl hb_mem
    hno_chord).1

/-- **Chordless Multi-Exchange Closure Preservation**:
`M.closure ((I \ Set.range b) ∪ Set.range a) = M.closure I`. -/
theorem Indep.closure_sdiff_range_union_range_of_chordless {M : Matroid α} {I : Set α}
    (hI : M.Indep I) {k : ℕ} {a b : Fin k → α} (ha_inj : Injective a) (hb_inj : Injective b)
    (ha_notMem : ∀ r, a r ∉ I) (ha_cl : ∀ r, a r ∈ M.closure I)
    (hb_mem : ∀ r, b r ∈ M.fundCircuit (a r) I \ {a r})
    (hno_chord : ∀ r r' : Fin k, r < r' → b r' ∉ M.fundCircuit (a r) I) :
    M.closure ((I \ Set.range b) ∪ Set.range a) = M.closure I :=
  (indep_and_closure_sdiff_range_union_range_of_chordless hI ha_inj hb_inj ha_notMem ha_cl hb_mem
    hno_chord).2

/-- **Chordless Multi-Exchange with Terminal Free Insertion**. -/
theorem Indep.indep_insert_sdiff_range_union_range_of_chordless {M : Matroid α} {I : Set α}
    (hI : M.Indep I) {k : ℕ} {a b : Fin k → α} (ha_inj : Injective a) (hb_inj : Injective b)
    (ha_notMem : ∀ r, a r ∉ I) (ha_cl : ∀ r, a r ∈ M.closure I)
    (hb_mem : ∀ r, b r ∈ M.fundCircuit (a r) I \ {a r})
    (hno_chord : ∀ r r' : Fin k, r < r' → b r' ∉ M.fundCircuit (a r) I)
    {t : α} (htI : t ∉ I) (ht_ind : M.Indep (insert t I)) :
    M.Indep (insert t ((I \ Set.range b) ∪ Set.range a)) := by
  have ⟨hJ, hJcl⟩ := indep_and_closure_sdiff_range_union_range_of_chordless hI ha_inj hb_inj
    ha_notMem ha_cl hb_mem hno_chord
  rw [hJ.insert_indep_iff]
  exact Or.inl ⟨ht_ind.subset_ground (mem_insert t I),
    hJcl ▸ ((hI.insert_indep_iff_of_notMem htI).mp ht_ind).2⟩

end ChordlessExchange

/-! ### 4. Edmonds' Augmenting-Path Characterization for Binary Matroid Union -/

section AugmentingPath

variable {α : Type*}

/-- Branch selector for a pair of matroids (`false ↦ M₁`, `true ↦ M₂`). -/
def unionBranchMatroid (M₁ M₂ : Matroid α) (b : Bool) : Matroid α := if b then M₂ else M₁

/-- Branch selector for a pair of independent sets (`false ↦ I₁`, `true ↦ I₂`). -/
def unionBranchIndep (I₁ I₂ : Set α) (b : Bool) : Set α := if b then I₂ else I₁

/-- Alternating parity at step `i : ℕ` starting from `q : Bool`. -/
def unionParity (q : Bool) (i : ℕ) : Bool := if i % 2 = 0 then q else !q

@[simp] theorem unionBranchMatroid_false (M₁ M₂ : Matroid α) :
    unionBranchMatroid M₁ M₂ false = M₁ := rfl

@[simp] theorem unionBranchMatroid_true (M₁ M₂ : Matroid α) :
    unionBranchMatroid M₁ M₂ true = M₂ := rfl

@[simp] theorem unionBranchIndep_false (I₁ I₂ : Set α) : unionBranchIndep I₁ I₂ false = I₁ := rfl

@[simp] theorem unionBranchIndep_true (I₁ I₂ : Set α) : unionBranchIndep I₁ I₂ true = I₂ := rfl

@[simp] theorem unionParity_zero (q : Bool) : unionParity q 0 = q := rfl

theorem unionParity_succ (q : Bool) (i : ℕ) : unionParity q (i + 1) = !(unionParity q i) := by
  unfold unionParity; by_cases h : i % 2 = 0 <;> simp [h, show (i + 1) % 2 = 0 ↔ i % 2 ≠ 0 by omega]

theorem unionParity_not (q : Bool) (i : ℕ) : unionParity (!q) i = !(unionParity q i) := by
  unfold unionParity; split_ifs <;> simp

theorem unionBranchMatroid_swap (M₁ M₂ : Matroid α) (b : Bool) :
    unionBranchMatroid M₂ M₁ (!b) = unionBranchMatroid M₁ M₂ b := by cases b <;> rfl

theorem unionBranchIndep_swap (I₁ I₂ : Set α) (b : Bool) :
    unionBranchIndep I₂ I₁ (!b) = unionBranchIndep I₁ I₂ b := by cases b <;> rfl

/-- Directed exchange step in Edmonds' auxiliary digraph for binary matroid union. -/
def UnionExchangeStep (M₁ M₂ : Matroid α) (I₁ I₂ : Set α) (x y : α) : Prop :=
  (x ∉ I₁ ∧ x ∈ M₁.closure I₁ ∧ y ∈ M₁.fundCircuit x I₁ \ {x}) ∨
    (x ∉ I₂ ∧ x ∈ M₂.closure I₂ ∧ y ∈ M₂.fundCircuit x I₂ \ {x})

theorem unionExchangeStep_def (M₁ M₂ : Matroid α) (I₁ I₂ : Set α) (x y : α) :
    UnionExchangeStep M₁ M₂ I₁ I₂ x y =
      ((x ∉ I₁ ∧ x ∈ M₁.closure I₁ ∧ y ∈ M₁.fundCircuit x I₁ \ {x}) ∨
        (x ∉ I₂ ∧ x ∈ M₂.closure I₂ ∧ y ∈ M₂.fundCircuit x I₂ \ {x})) := rfl

/-- Elements reachable from `e` via zero or more alternating exchange steps. -/
def unionReachable (M₁ M₂ : Matroid α) (I₁ I₂ : Set α) (e : α) : Set α :=
  {x | Relation.ReflTransGen (UnionExchangeStep M₁ M₂ I₁ I₂) e x}

theorem unionReachable_def (M₁ M₂ : Matroid α) (I₁ I₂ : Set α) (e : α) :
    unionReachable M₁ M₂ I₁ I₂ e =
      {x | Relation.ReflTransGen (UnionExchangeStep M₁ M₂ I₁ I₂) e x} := rfl

@[simp] theorem mem_unionReachable_self (M₁ M₂ : Matroid α) (I₁ I₂ : Set α) (e : α) :
    e ∈ unionReachable M₁ M₂ I₁ I₂ e := Relation.ReflTransGen.refl

/-- Every element reachable from `e` lies in `insert e (I₁ ∪ I₂)`. -/
theorem unionReachable_subset_insert (M₁ M₂ : Matroid α) (I₁ I₂ : Set α) (e : α) :
    unionReachable M₁ M₂ I₁ I₂ e ⊆ insert e (I₁ ∪ I₂) := by
  intro x hx; induction hx with
  | refl => exact mem_insert _ _
  | @tail y z _ hstep _ =>
    rcases hstep with ⟨_, _, hz⟩ | ⟨_, _, hz⟩
    · exact mem_insert_of_mem _
        (Or.inl ((M₁.fundCircuit_subset_insert y I₁ hz.1).resolve_left hz.2))
    · exact mem_insert_of_mem _
        (Or.inr ((M₂.fundCircuit_subset_insert y I₂ hz.1).resolve_left hz.2))

/-- A **shortcut-free (chordless) Edmonds augmenting path** `L = [e₀, ..., e_s]` starting from `e`
in branch `q : Bool`. -/
def IsUnionAugPath (M₁ M₂ : Matroid α) (I₁ I₂ : Set α) (e : α) (q : Bool) (L : List α) : Prop :=
  L.head? = some e ∧
  (∀ i (hi : i + 1 < L.length),
    let b := unionParity q i
    L[i + 1] ∈ unionBranchIndep I₁ I₂ b ∧
    L[i] ∈ (unionBranchMatroid M₁ M₂ b).closure (unionBranchIndep I₁ I₂ b) ∧
    L[i + 1] ∈ (unionBranchMatroid M₁ M₂ b).fundCircuit L[i] (unionBranchIndep I₁ I₂ b) \ {L[i]}) ∧
  (∀ i j (hij : i + 1 < j) (hj : j < L.length),
    let b := unionParity q i
    L[j] ∉ (unionBranchMatroid M₁ M₂ b).fundCircuit L[i] (unionBranchIndep I₁ I₂ b)) ∧
  ∀ hne : L ≠ [],
    let b := unionParity q (L.length - 1)
    (unionBranchMatroid M₁ M₂ b).Indep (insert (L.getLast hne) (unionBranchIndep I₁ I₂ b))

/-- Symmetric-difference update of `I₁` along `(q, L)`: `I₁ ∆ L` if `q = false`, else `I₁ ∆ L.tail`.
-/
def unionAugUpdateLeft (I₁ : Set α) (q : Bool) (L : List α) : Set α :=
  symmDiff I₁ {x | x ∈ if q then L.tail else L}

theorem unionAugUpdateLeft_def (I₁ : Set α) (q : Bool) (L : List α) :
    unionAugUpdateLeft I₁ q L = symmDiff I₁ {x | x ∈ if q then L.tail else L} := rfl

/-- Symmetric-difference update of `I₂` along `(q, L)`: `I₂ ∆ L.tail` if `q = false`, else `I₂ ∆ L`.
-/
def unionAugUpdateRight (I₂ : Set α) (q : Bool) (L : List α) : Set α :=
  symmDiff I₂ {x | x ∈ if q then L else L.tail}

theorem unionAugUpdateRight_def (I₂ : Set α) (q : Bool) (L : List α) :
    unionAugUpdateRight I₂ q L = symmDiff I₂ {x | x ∈ if q then L else L.tail} := rfl

/-- Swapping `(M₁, I₁)` with `(M₂, I₂)` negates the starting branch `q`. -/
theorem IsUnionAugPath.swap {M₁ M₂ : Matroid α} {I₁ I₂ : Set α} {e : α} {q : Bool} {L : List α}
    (h : IsUnionAugPath M₁ M₂ I₁ I₂ e q L) : IsUnionAugPath M₂ M₁ I₂ I₁ e (!q) L := by
  refine ⟨h.1, fun i hi ↦ ?_, fun i j hij hj ↦ ?_, fun hne ↦ ?_⟩ <;>
    simpa only [unionParity_not, unionBranchMatroid_swap, unionBranchIndep_swap] using
      (by first | exact h.2.1 i hi | exact h.2.2.1 i j hij hj | exact h.2.2.2 hne)

private lemma nodup_of_lt_ne {L : List α}
    (hlt : ∀ a b (ha : a < L.length) (hb : b < L.length), a < b → L[a] ≠ L[b]) : L.Nodup := by
  rw [List.nodup_iff_injective_getElem]; intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  rcases lt_trichotomy i j with h1 | rfl | h2
  · exact (hlt i j hi hj h1 heq).elim
  · rfl
  · exact (hlt j i hj hi h2 heq.symm).elim

/-- Any shortcut-free augmenting path from `e ∉ I₁ ∪ I₂` for disjoint `I₁, I₂` is `Nodup`. -/
theorem IsUnionAugPath.nodup {M₁ M₂ : Matroid α} {I₁ I₂ : Set α} {e : α} {q : Bool} {L : List α}
    (hdisj : Disjoint I₁ I₂) (heI : e ∉ I₁ ∪ I₂) (h : IsUnionAugPath M₁ M₂ I₁ I₂ e q L) :
    L.Nodup := by
  refine nodup_of_lt_ne fun a b ha hb hab hLab ↦ ?_
  by_cases ha0 : a = 0
  · subst ha0
    have hL0 : L[0] = e := by cases L with | nil => simp at ha | cons _ _ => simpa using h.1
    obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hab)
    have hb_mem := (h.2.1 b' hb).1; rw [← hLab, hL0] at hb_mem
    cases hpar : unionParity q b' <;> rw [hpar] at hb_mem <;> exact heI (by tauto)
  · by_cases hba1 : b = a + 1
    · subst hba1; exact (h.2.1 a hb).2.2.2 hLab.symm
    · obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha0
      obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
      by_cases hpar : unionParity q a' = unionParity q b'
      · exact h.2.2.1 a' (b' + 1) (by omega) hb (hLab ▸ (h.2.1 a' (by omega)).2.2.1)
      · have hma := (h.2.1 a' ha).1; have hmb := (h.2.1 b' hb).1; rw [hLab] at hma
        cases h1 : unionParity q a' <;> cases h2 : unionParity q b' <;> simp_all [Set.disjoint_left]

private lemma isUnionAugPath_update_disjoint_and_union {M₁ M₂ : Matroid α} {I₁ I₂ : Set α} {e : α}
    {q : Bool} {L : List α} (hdisj : Disjoint I₁ I₂) (heI : e ∉ I₁ ∪ I₂)
    (h : IsUnionAugPath M₁ M₂ I₁ I₂ e q L) :
    Disjoint (unionAugUpdateLeft I₁ q L) (unionAugUpdateRight I₂ q L) ∧
      unionAugUpdateLeft I₁ q L ∪ unionAugUpdateRight I₂ q L = insert e (I₁ ∪ I₂) := by
  have hnodup := h.nodup hdisj heI
  cases L with
  | nil => simp [IsUnionAugPath] at h
  | cons hd tl =>
    obtain rfl : hd = e := Option.some.inj h.1
    have he_tl : hd ∉ tl := (List.nodup_cons.mp hnodup).1
    have hsub (x : α) (hx : x ∈ tl) : x ∈ I₁ ∨ x ∈ I₂ := by
      obtain ⟨i, hi, rfl⟩ : ∃ (i : ℕ) (hi : i + 1 < (hd :: tl).length), (hd :: tl)[i + 1] = x := by
        simpa only [List.mem_iff_getElem, List.length_cons, Nat.add_lt_add_iff_right,
          List.getElem_cons_succ] using hx
      have hm := (h.2.1 i hi).1; cases hp : unionParity q i <;> rw [hp] at hm <;> tauto
    have hdisj_x (x : α) : ¬ (x ∈ I₁ ∧ x ∈ I₂) := fun ⟨h1, h2⟩ ↦ Set.disjoint_left.mp hdisj h1 h2
    refine ⟨disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_, Set.ext fun x ↦ ?_⟩
    · simp only [unionAugUpdateLeft, unionAugUpdateRight, Set.mem_symmDiff, Set.mem_ofPred_eq,
        List.tail_cons] at hx₁ hx₂
      by_cases hxe : x = hd
      · subst hxe; cases q <;> simp_all
      · have := hsub x; have := hdisj_x x; cases q <;> simp [hxe] at hx₁ hx₂ <;> tauto
    · simp only [unionAugUpdateLeft, unionAugUpdateRight, mem_union, mem_insert_iff,
        Set.mem_symmDiff, Set.mem_ofPred_eq, List.tail_cons]
      by_cases hxe : x = hd
      · subst hxe; cases q <;> simp_all
      · have := hsub x; have := hdisj_x x; cases q <;> simp [hxe] <;> tauto

/-- The updated sets `(I₁', I₂')` along a shortcut-free augmenting path are disjoint. -/
theorem IsUnionAugPath.disjoint_update {M₁ M₂ : Matroid α} {I₁ I₂ : Set α} {e : α} {q : Bool}
    {L : List α} (hdisj : Disjoint I₁ I₂) (heI : e ∉ I₁ ∪ I₂)
    (h : IsUnionAugPath M₁ M₂ I₁ I₂ e q L) :
    Disjoint (unionAugUpdateLeft I₁ q L) (unionAugUpdateRight I₂ q L) :=
  (isUnionAugPath_update_disjoint_and_union hdisj heI h).1

/-- The union of the updated sets `(I₁', I₂')` equals `insert e (I₁ ∪ I₂)`. -/
theorem IsUnionAugPath.union_update_eq_insert {M₁ M₂ : Matroid α} {I₁ I₂ : Set α} {e : α}
    {q : Bool} {L : List α} (hdisj : Disjoint I₁ I₂) (heI : e ∉ I₁ ∪ I₂)
    (h : IsUnionAugPath M₁ M₂ I₁ I₂ e q L) :
    unionAugUpdateLeft I₁ q L ∪ unionAugUpdateRight I₂ q L = insert e (I₁ ∪ I₂) :=
  (isUnionAugPath_update_disjoint_and_union hdisj heI h).2

private lemma symmDiff_union_eq_sdiff_union {I A B : Set α} (hA : Disjoint A I) (hB : B ⊆ I) :
    symmDiff I (A ∪ B) = (I \ B) ∪ A := by
  ext x; simp only [Set.mem_symmDiff, mem_union, mem_sdiff]
  have : x ∈ A → x ∉ I := fun h ↦ Set.disjoint_left.mp hA h; have := @hB x; tauto

private lemma indep_symmDiff_of_alternating_list {M : Matroid α} {I : Set α} (hI : M.Indep I)
    {P : List α} (hP : P.Nodup) (heven : ∀ r (hr : 2 * r < P.length), P[2 * r] ∉ I)
    (hodd : ∀ r (hr : 2 * r + 1 < P.length), P[2 * r + 1] ∈ I ∧ P[2 * r] ∈ M.closure I ∧
      P[2 * r + 1] ∈ M.fundCircuit P[2 * r] I \ {P[2 * r]})
    (hchord : ∀ r r' (hlt : r < r') (hr' : 2 * r' + 1 < P.length),
      P[2 * r' + 1] ∉ M.fundCircuit (P[2 * r]'(by omega)) I)
    (hlast : ∀ m (hm : P.length = 2 * m + 1), M.Indep (insert (P[2 * m]'(by omega)) I)) :
    M.Indep (symmDiff I {x | x ∈ P}) := by
  have hinj : ∀ i j (hi : i < P.length) (hj : j < P.length), P[i] = P[j] → i = j :=
    fun i j hi hj h ↦
      congr_arg Fin.val (List.nodup_iff_injective_getElem.mp hP (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h)
  let m := P.length / 2
  let a : Fin m → α := fun r ↦ P[2 * r.val]'(by omega)
  let b : Fin m → α := fun r ↦ P[2 * r.val + 1]'(by omega)
  have ha_inj : Injective a := fun r₁ r₂ h ↦ Fin.ext (by have := hinj _ _ _ _ h; omega)
  have hb_inj : Injective b := fun r₁ r₂ h ↦ Fin.ext (by have := hinj _ _ _ _ h; omega)
  have hdisj_a : Disjoint (Set.range a) I := disjoint_left.mpr fun _ ⟨r, hr⟩ ↦ hr ▸ heven r.val _
  have hsub_b : Set.range b ⊆ I := fun _ ⟨r, hr⟩ ↦ hr ▸ (hodd r.val _).1
  have hmem_ab (x : α) :
      (∃ (i : ℕ) (hi : i < 2 * m), P[i]'(by omega) = x) ↔ x ∈ Set.range a ∪ Set.range b := by
    simp only [mem_union, mem_range, a, b]
    refine ⟨fun ⟨i, hi, hx⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨r, hr⟩ ↦ ⟨2 * r.val, by omega, hr⟩)
      fun ⟨r, hr⟩ ↦ ⟨2 * r.val + 1, by omega, hr⟩⟩
    rcases Nat.even_or_odd i with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact Or.inl ⟨⟨r, by omega⟩, by simp only [← hx]; congr 1; omega⟩
    · exact Or.inr ⟨⟨r, by omega⟩, by simp only [← hx]; congr 1; omega⟩
  rcases Nat.even_or_odd P.length with ⟨m', hm'⟩ | ⟨m', hm'⟩
  · have hPset : {x | x ∈ P} = Set.range a ∪ Set.range b := by
      ext x; rw [← hmem_ab, Set.mem_ofPred_eq, List.mem_iff_getElem]
      exact ⟨fun ⟨i, hi, hx⟩ ↦ ⟨i, by omega, hx⟩, fun ⟨i, hi, hx⟩ ↦ ⟨i, by omega, hx⟩⟩
    rw [hPset, symmDiff_union_eq_sdiff_union hdisj_a hsub_b]
    exact hI.indep_sdiff_range_union_range_of_chordless ha_inj hb_inj
      (fun r ↦ heven r.val (by omega)) (fun r ↦ (hodd r.val (by omega)).2.1)
      (fun r ↦ (hodd r.val (by omega)).2.2) (fun r r' hlt ↦ hchord r.val r'.val hlt (by omega))
  · have hPset : {x | x ∈ P} = insert (P[2 * m]'(by omega)) (Set.range a) ∪ Set.range b := by
      ext x; rw [insert_union, mem_insert_iff, ← hmem_ab, Set.mem_ofPred_eq, List.mem_iff_getElem]
      refine ⟨fun ⟨i, hi, hx⟩ ↦ ?_, fun h ↦ h.elim (fun h' ↦ ⟨2 * m, by omega, h'.symm⟩)
        fun ⟨i, hi, hx⟩ ↦ ⟨i, by omega, hx⟩⟩
      by_cases him : i = 2 * m
      · exact Or.inl (by simp only [← hx]; congr 1)
      · exact Or.inr ⟨i, by omega, hx⟩
    rw [hPset, symmDiff_union_eq_sdiff_union
      (disjoint_insert_left.mpr ⟨heven m (by omega), hdisj_a⟩) hsub_b, union_insert]
    exact hI.indep_insert_sdiff_range_union_range_of_chordless ha_inj hb_inj
      (fun r ↦ heven r.val (by omega)) (fun r ↦ (hodd r.val (by omega)).2.1)
      (fun r ↦ (hodd r.val (by omega)).2.2) (fun r r' hlt ↦ hchord r.val r'.val hlt (by omega))
      (heven m (by omega)) (hlast m (by omega))

private lemma isUnionAugPath_false_indep_updates {M₁ M₂ : Matroid α} {I₁ I₂ : Set α} {e : α}
    {L : List α} (hI₁ : M₁.Indep I₁) (hI₂ : M₂.Indep I₂) (hdisj : Disjoint I₁ I₂)
    (heI : e ∉ I₁ ∪ I₂) (h : IsUnionAugPath M₁ M₂ I₁ I₂ e false L) :
    M₁.Indep (unionAugUpdateLeft I₁ false L) ∧ M₂.Indep (unionAugUpdateRight I₂ false L) := by
  have hnodup := h.nodup hdisj heI
  have hne : L ≠ [] := fun h0 ↦ by simp [IsUnionAugPath, h0] at h
  have hL0 : L[0]'(List.length_pos_of_ne_nil hne) = e := by
    cases L with | nil => exact (hne rfl).elim | cons _ _ => simpa using h.1
  have hpar_e (r : ℕ) : unionParity false (2 * r) = false := by simp [unionParity]
  have hpar_o (r : ℕ) : unionParity false (2 * r + 1) = true := by simp [unionParity]
  have hodd₁ (r : ℕ) (hr : 2 * r + 1 < L.length) : L[2 * r + 1] ∈ I₁ ∧ L[2 * r] ∈ M₁.closure I₁ ∧
      L[2 * r + 1] ∈ M₁.fundCircuit L[2 * r] I₁ \ {L[2 * r]} := by
    simpa [hpar_e] using h.2.1 (2 * r) hr
  constructor
  · change M₁.Indep (symmDiff I₁ {x | x ∈ L})
    refine indep_symmDiff_of_alternating_list hI₁ hnodup (fun r hr ↦ by
        cases r with
        | zero => simpa [hL0] using fun hm ↦ heI (Or.inl hm)
        | succ r =>
          have hm := (h.2.1 (2 * r + 1) (by omega)).1; rw [hpar_o] at hm
          exact Set.disjoint_right.mp hdisj hm) hodd₁
      (fun r r' hlt hr' ↦ by simpa [hpar_e] using h.2.2.1 (2 * r) (2 * r' + 1) (by omega) hr')
      fun m hm ↦ by
        have hlast := h.2.2.2 hne; rw [List.getLast_eq_getElem] at hlast
        simpa [show L.length - 1 = 2 * m by omega, hpar_e] using hlast
  · change M₂.Indep (symmDiff I₂ {x | x ∈ L.tail})
    have htail_nodup : L.tail.Nodup := by
      cases L with | nil => simp | cons _ _ => exact hnodup.of_cons
    have htail_len : L.tail.length = L.length - 1 := List.length_tail
    have htail_get (k : ℕ) (hk : k < L.tail.length) : L.tail[k] = L[k + 1]'(by omega) := by
      cases L with | nil => simp at hk | cons _ _ => rfl
    refine indep_symmDiff_of_alternating_list hI₂ htail_nodup
      (fun r hr ↦ by rw [htail_get]; exact Set.disjoint_left.mp hdisj (hodd₁ r (by omega)).1)
      (fun r hr ↦ by rw [htail_get, htail_get]; simpa [hpar_o] using h.2.1 (2 * r + 1) (by omega))
      (fun r r' hlt hr' ↦ by
        rw [htail_get, htail_get]
        simpa [hpar_o] using h.2.2.1 (2 * r + 1) (2 * r' + 2) (by omega) (by omega))
      fun m hm ↦ by
        rw [htail_get]; have hlast := h.2.2.2 hne; rw [List.getLast_eq_getElem] at hlast
        simpa [show L.length - 1 = 2 * m + 1 by omega, hpar_o] using hlast

/-- **Soundness (left branch)**: `unionAugUpdateLeft I₁ q L` is independent in `M₁`. -/
theorem IsUnionAugPath.indep_update_left {M₁ M₂ : Matroid α} {I₁ I₂ : Set α} {e : α} {q : Bool}
    {L : List α} (hI₁ : M₁.Indep I₁) (hI₂ : M₂.Indep I₂) (hdisj : Disjoint I₁ I₂)
    (heI : e ∉ I₁ ∪ I₂) (h : IsUnionAugPath M₁ M₂ I₁ I₂ e q L) :
    M₁.Indep (unionAugUpdateLeft I₁ q L) := by
  cases q with
  | false => exact (isUnionAugPath_false_indep_updates hI₁ hI₂ hdisj heI h).1
  | true =>
    exact (isUnionAugPath_false_indep_updates hI₂ hI₁ hdisj.symm (by rwa [union_comm]) h.swap).2

/-- **Soundness (right branch)**: `unionAugUpdateRight I₂ q L` is independent in `M₂`. -/
theorem IsUnionAugPath.indep_update_right {M₁ M₂ : Matroid α} {I₁ I₂ : Set α} {e : α} {q : Bool}
    {L : List α} (hI₁ : M₁.Indep I₁) (hI₂ : M₂.Indep I₂) (hdisj : Disjoint I₁ I₂)
    (heI : e ∉ I₁ ∪ I₂) (h : IsUnionAugPath M₁ M₂ I₁ I₂ e q L) :
    M₂.Indep (unionAugUpdateRight I₂ q L) := by
  cases q with
  | false => exact (isUnionAugPath_false_indep_updates hI₁ hI₂ hdisj heI h).2
  | true =>
    exact (isUnionAugPath_false_indep_updates hI₂ hI₁ hdisj.symm (by rwa [union_comm]) h.swap).1

/-- **Soundness of Edmonds' Augmenting Path**: if a shortcut-free augmenting path exists from
`e ∉ I₁ ∪ I₂`, then `insert e (I₁ ∪ I₂)` is independent in `M₁.matroidUnion M₂`. -/
theorem IsUnionAugPath.matroidUnion_indep_insert {M₁ M₂ : Matroid α} [M₁.Finite] [M₂.Finite]
    {I₁ I₂ : Set α} {e : α} {q : Bool} {L : List α} (hI₁ : M₁.Indep I₁) (hI₂ : M₂.Indep I₂)
    (hdisj : Disjoint I₁ I₂) (heI : e ∉ I₁ ∪ I₂) (h : IsUnionAugPath M₁ M₂ I₁ I₂ e q L) :
    (M₁.matroidUnion M₂).Indep (insert e (I₁ ∪ I₂)) :=
  (matroidUnion_indep_iff_disjoint M₁ M₂).mpr ⟨unionAugUpdateLeft I₁ q L,
    unionAugUpdateRight I₂ q L, h.indep_update_left hI₁ hI₂ hdisj heI,
    h.indep_update_right hI₁ hI₂ hdisj heI, h.disjoint_update hdisj heI,
    (h.union_update_eq_insert hdisj heI).symm⟩

private def IsStepChain (r : α → α → Prop) (e : α) (T : Set α) (L : List α) : Prop :=
  L.head? = some e ∧ (∃ hne : L ≠ [], L.getLast hne ∈ T) ∧
    ∀ i (hi : i + 1 < L.length), r L[i] L[i + 1]

private lemma exists_list_of_reflTransGen {r : α → α → Prop} {e t : α}
    (h : Relation.ReflTransGen r e t) :
    ∃ L : List α, L.head? = some e ∧ (∃ hne : L ≠ [], L.getLast hne = t) ∧
      ∀ i (hi : i + 1 < L.length), r L[i] L[i + 1] := by
  induction h with
  | refl => exact ⟨[e], rfl, ⟨List.cons_ne_nil _ _, rfl⟩, fun _ hi ↦ by simp at hi⟩
  | @tail y z _ hyz ih =>
    obtain ⟨L, hhd, ⟨hne, hlast⟩, hstep⟩ := ih
    refine ⟨L ++ [z], by cases L with | nil => exact (hne rfl).elim | cons _ _ => exact hhd,
      ⟨List.append_ne_nil_of_right_ne_nil L (List.cons_ne_nil _ _), by simp⟩, fun i hi ↦ ?_⟩
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i + 1 < L.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]; exact hstep i hlt
    · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have h1 : L[i]'(by omega) = y := by rw [← hlast, List.getLast_eq_getElem]; congr 1; omega
      simpa [h1, show i + 1 - L.length = 0 by omega] using hyz

private lemma isStepChain_splice {r : α → α → Prop} {e : α} {T : Set α} {L : List α}
    (hL : IsStepChain r e T L) {p j : ℕ} (hpj : p < j) (hj : j < L.length)
    (hhd : (L.take p ++ L.drop j).head? = some e)
    (hbridge : ∀ (hp : 0 < p), r (L[p - 1]'(by omega)) (L[j]'hj)) :
    IsStepChain r e T (L.take p ++ L.drop j) ∧ (L.take p ++ L.drop j).length < L.length := by
  obtain ⟨_, ⟨_, hLlast⟩, hLstep⟩ := hL
  have htake_len : (L.take p).length = p := by rw [List.length_take, Nat.min_eq_left (by omega)]
  have hdrop_ne : L.drop j ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
  have hlen' : (L.take p ++ L.drop j).length = p + (L.length - j) := by
    rw [List.length_append, htake_len, List.length_drop]
  refine ⟨⟨hhd, ⟨List.append_ne_nil_of_right_ne_nil _ hdrop_ne,
    by rwa [List.getLast_append_of_ne_nil _ hdrop_ne, List.getLast_drop]⟩, fun k hk ↦ ?_⟩, by omega⟩
  rw [hlen'] at hk
  by_cases hk1 : k + 1 < p
  · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
      List.getElem_take, List.getElem_take]; exact hLstep k (by omega)
  · by_cases hk2 : k + 1 = p
    · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
        List.getElem_take, List.getElem_drop]
      convert hbridge (by omega) using 1 <;> congr 1 <;> omega
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
        List.getElem_drop, List.getElem_drop]
      convert hLstep (j + (k - (L.take p).length)) (by omega) using 1; congr 1; omega

/-- **Shortest-Path Extraction**: any reachable free-insertion element yields a shortcut-free
augmenting path `IsUnionAugPath M₁ M₂ I₁ I₂ e q L`. -/
theorem exists_isUnionAugPath_of_mem_unionReachable_indep {M₁ M₂ : Matroid α} {I₁ I₂ : Set α}
    {e t : α} (hdisj : Disjoint I₁ I₂) (heI : e ∉ I₁ ∪ I₂)
    (ht_reach : t ∈ unionReachable M₁ M₂ I₁ I₂ e)
    (ht_free : (t ∉ I₁ ∧ M₁.Indep (insert t I₁)) ∨ (t ∉ I₂ ∧ M₂.Indep (insert t I₂))) :
    ∃ q L, IsUnionAugPath M₁ M₂ I₁ I₂ e q L := by
  classical
  let r := UnionExchangeStep M₁ M₂ I₁ I₂
  let T : Set α := {x | (x ∉ I₁ ∧ M₁.Indep (insert x I₁)) ∨ (x ∉ I₂ ∧ M₂.Indep (insert x I₂))}
  have hex : ∃ n, ∃ L, L.length = n ∧ IsStepChain r e T L := by
    obtain ⟨L, hhd, ⟨hne, hlast⟩, hstep⟩ := exists_list_of_reflTransGen ht_reach
    exact ⟨L.length, L, rfl, hhd, ⟨hne, hlast ▸ ht_free⟩, hstep⟩
  obtain ⟨L, hLlen, hL⟩ := Nat.find_spec hex
  have ⟨hLhd, ⟨hLne, hLlast⟩, hLstep⟩ := hL
  have hmin : ∀ L', IsStepChain r e T L' → L.length ≤ L'.length := fun L' hL' ↦
    hLlen ▸ Nat.find_min' hex ⟨L', rfl, hL'⟩
  have hL0 : L[0]'(List.length_pos_of_ne_nil hLne) = e := by
    cases L with | nil => exact (hLne rfl).elim | cons _ _ => simpa using hLhd
  have hno_chord_r : ∀ i j (hij : i + 1 < j) (hj : j < L.length), ¬ r L[i] L[j] :=
    fun i j hij hj hr ↦ by
      have hhd : (L.take (i + 1) ++ L.drop j).head? = some e := by
        cases L with | nil => exact (hLne rfl).elim | cons _ _ => simpa using hLhd
      obtain ⟨hch, hlt⟩ := isStepChain_splice hL hij hj hhd (fun _ ↦ hr)
      exact not_lt_of_ge (hmin _ hch) hlt
  have hnodup : L.Nodup := nodup_of_lt_ne fun a b ha hb hab hLab ↦ by
    have hhd : (L.take a ++ L.drop b).head? = some e := by
      by_cases ha0 : a = 0
      · subst ha0; simp [List.head?_drop, List.getElem?_eq_getElem hb, ← hLab, hL0]
      · cases L with
        | nil => exact (hLne rfl).elim
        | cons _ _ => obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha0; simpa using hLhd
    obtain ⟨hch, hlt'⟩ := isStepChain_splice hL hab hb hhd (fun _ ↦ by
      have hst := hLstep (a - 1) (by omega)
      rwa [show L[a - 1 + 1]'(by omega) = L[b] by convert hLab using 1; congr 1; omega] at hst)
    exact not_lt_of_ge (hmin _ hch) hlt'
  let step (b : Bool) (x y : α) : Prop :=
    y ∈ unionBranchIndep I₁ I₂ b ∧
      x ∈ (unionBranchMatroid M₁ M₂ b).closure (unionBranchIndep I₁ I₂ b) ∧
      y ∈ (unionBranchMatroid M₁ M₂ b).fundCircuit x (unionBranchIndep I₁ I₂ b) \ {x}
  have hstep_branch {b : Bool} {x y : α} (hr : r x y) (hx : x ∈ unionBranchIndep I₁ I₂ (!b)) :
      step b x y := by
    cases b <;> rcases hr with ⟨h1, hcl, hfc⟩ | ⟨h2, hcl, hfc⟩
    · exact ⟨(M₁.fundCircuit_subset_insert _ _ hfc.1).resolve_left hfc.2, hcl, hfc⟩
    · exact (h2 hx).elim
    · exact (h1 hx).elim
    · exact ⟨(M₂.fundCircuit_subset_insert _ _ hfc.1).resolve_left hfc.2, hcl, hfc⟩
  by_cases hlen1 : L.length = 1
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen1; obtain rfl := Option.some.inj hLhd
    have h1 : ∀ q : Bool, (unionBranchMatroid M₁ M₂ q).Indep (insert a (unionBranchIndep I₁ I₂ q)) →
        ∃ q L, IsUnionAugPath M₁ M₂ I₁ I₂ a q L := fun q hq ↦
      ⟨q, [a], rfl, fun _ hi ↦ by simp at hi, fun _ _ _ hj ↦ by simp at hj; omega,
        fun _ ↦ by simpa using hq⟩
    exact hLlast.elim (fun h ↦ h1 false h.2) (fun h ↦ h1 true h.2)
  · have hlen2 : 1 < L.length := by have := List.length_pos_of_ne_nil hLne; omega
    obtain ⟨q, hq0⟩ : ∃ q : Bool, step q L[0] L[1] := by
      rcases hLstep 0 hlen2 with ⟨_, hcl, hfc⟩ | ⟨_, hcl, hfc⟩
      · exact ⟨false, (M₁.fundCircuit_subset_insert _ _ hfc.1).resolve_left hfc.2, hcl, hfc⟩
      · exact ⟨true, (M₂.fundCircuit_subset_insert _ _ hfc.1).resolve_left hfc.2, hcl, hfc⟩
    have hsteps : ∀ i (hi : i + 1 < L.length), step (unionParity q i) L[i] L[i + 1] := by
      intro i; induction i with
      | zero => intro _; simpa using hq0
      | succ k ih =>
        intro hk; rw [unionParity_succ]
        exact hstep_branch (hLstep (k + 1) hk) (by simpa using (ih (by omega)).1)
    refine ⟨q, L, hLhd, hsteps, fun i j hij hj hmem ↦ ?_, fun hne ↦ ?_⟩
    · have hne_ij : L[j] ≠ L[i] := fun heq ↦ by
        have hji : j = i := congr_arg Fin.val
          (List.nodup_iff_injective_getElem.mp hnodup (a₁ := ⟨j, hj⟩) (a₂ := ⟨i, by omega⟩) heq)
        omega
      have hi_notMem : L[i] ∉ unionBranchIndep I₁ I₂ (unionParity q i) := by
        cases i with
        | zero => rw [hL0, unionParity_zero]; cases q <;> exact fun hm ↦ heI (by tauto)
        | succ k =>
          have hprev := (hsteps k (by omega)).1; rw [unionParity_succ]
          cases hp : unionParity q k <;> rw [hp] at hprev
          · exact Set.disjoint_left.mp hdisj hprev
          · exact Set.disjoint_right.mp hdisj hprev
      have hcl_i := (hsteps i (by omega)).2.1
      refine hno_chord_r i j hij hj ?_
      cases hp : unionParity q i <;> rw [hp] at hi_notMem hcl_i hmem
      · exact Or.inl ⟨hi_notMem, hcl_i, hmem, hne_ij⟩
      · exact Or.inr ⟨hi_notMem, hcl_i, hmem, hne_ij⟩
    · have hprev := (hsteps (L.length - 2) (by omega)).1
      dsimp only
      rw [show L.getLast hne = L[L.length - 2 + 1]'(by omega) by
        rw [List.getLast_eq_getElem]; congr 1; omega] at hLlast ⊢
      rw [show L.length - 1 = (L.length - 2) + 1 by omega, unionParity_succ]
      cases hp : unionParity q (L.length - 2) <;> rw [hp] at hprev
      · exact hLlast.elim (fun h ↦ (h.1 hprev).elim) And.right
      · exact hLlast.elim And.right (fun h ↦ (h.1 hprev).elim)

/-- **Reachability Closure Barrier (left matroid)**. -/
theorem unionReachable_inter_ground_subset_closure_left {M₁ M₂ : Matroid α} {I₁ I₂ : Set α}
    {e : α} (hI₁ : M₁.Indep I₁) (hdisj : Disjoint I₁ I₂) (heI : e ∉ I₁ ∪ I₂)
    (hno : ¬ ∃ q L, IsUnionAugPath M₁ M₂ I₁ I₂ e q L) :
    unionReachable M₁ M₂ I₁ I₂ e ∩ M₁.E ⊆ M₁.closure (I₁ ∩ unionReachable M₁ M₂ I₁ I₂ e) := by
  intro x ⟨hxR, hxE⟩
  by_cases hxI : x ∈ I₁
  · exact M₁.subset_closure _ (inter_subset_left.trans hI₁.subset_ground) ⟨hxI, hxR⟩
  · have hxcl : x ∈ M₁.closure I₁ := by
      by_contra hnotcl
      exact hno (exists_isUnionAugPath_of_mem_unionReachable_indep hdisj heI hxR
        (Or.inl ⟨hxI, (hI₁.insert_indep_iff_of_notMem hxI).mpr ⟨hxE, hnotcl⟩⟩))
    have hC_sub : M₁.fundCircuit x I₁ \ {x} ⊆ I₁ ∩ unionReachable M₁ M₂ I₁ I₂ e := fun y hy ↦
      ⟨(M₁.fundCircuit_subset_insert x I₁ hy.1).resolve_left hy.2,
        Relation.ReflTransGen.tail hxR (Or.inl ⟨hxI, hxcl, hy⟩)⟩
    exact M₁.closure_subset_closure hC_sub
      ((hI₁.fundCircuit_isCircuit hxcl hxI).mem_closure_sdiff_singleton_of_mem
        (M₁.mem_fundCircuit x I₁))

/-- **Reachability Closure Barrier (right matroid)**. -/
theorem unionReachable_inter_ground_subset_closure_right {M₁ M₂ : Matroid α} {I₁ I₂ : Set α}
    {e : α} (hI₂ : M₂.Indep I₂) (hdisj : Disjoint I₁ I₂) (heI : e ∉ I₁ ∪ I₂)
    (hno : ¬ ∃ q L, IsUnionAugPath M₁ M₂ I₁ I₂ e q L) :
    unionReachable M₁ M₂ I₁ I₂ e ∩ M₂.E ⊆ M₂.closure (I₂ ∩ unionReachable M₁ M₂ I₁ I₂ e) := by
  have hreach_eq : unionReachable M₂ M₁ I₂ I₁ e = unionReachable M₁ M₂ I₁ I₂ e := by
    ext x; simp only [unionReachable, Set.mem_ofPred_eq]
    rw [show UnionExchangeStep M₂ M₁ I₂ I₁ = UnionExchangeStep M₁ M₂ I₁ I₂ by
      ext _ _; exact or_comm]
  rw [← hreach_eq]
  exact unionReachable_inter_ground_subset_closure_left hI₂ hdisj.symm (by rwa [union_comm])
    fun ⟨q, L, h⟩ ↦ hno ⟨!q, L, h.swap⟩

/-- Common-ground specialization of the left closure barrier (`M₁.E = M₂.E`, `e ∈ M₁.E`). -/
theorem unionReachable_subset_closure_left {M₁ M₂ : Matroid α} {I₁ I₂ : Set α} {e : α}
    (hE : M₁.E = M₂.E) (hI₁ : M₁.Indep I₁) (hI₂ : M₂.Indep I₂) (hdisj : Disjoint I₁ I₂)
    (heE : e ∈ M₁.E) (heI : e ∉ I₁ ∪ I₂) (hno : ¬ ∃ q L, IsUnionAugPath M₁ M₂ I₁ I₂ e q L) :
    unionReachable M₁ M₂ I₁ I₂ e ⊆ M₁.closure (I₁ ∩ unionReachable M₁ M₂ I₁ I₂ e) := by
  have hsubE : unionReachable M₁ M₂ I₁ I₂ e ⊆ M₁.E := (unionReachable_subset_insert _ _ _ _ _).trans
    (insert_subset heE (union_subset hI₁.subset_ground (hE ▸ hI₂.subset_ground)))
  exact (inter_eq_self_of_subset_left hsubE).symm.trans_subset
    (unionReachable_inter_ground_subset_closure_left hI₁ hdisj heI hno)

/-- Common-ground specialization of the right closure barrier (`M₁.E = M₂.E`, `e ∈ M₁.E`). -/
theorem unionReachable_subset_closure_right {M₁ M₂ : Matroid α} {I₁ I₂ : Set α} {e : α}
    (hE : M₁.E = M₂.E) (hI₁ : M₁.Indep I₁) (hI₂ : M₂.Indep I₂) (hdisj : Disjoint I₁ I₂)
    (heE : e ∈ M₁.E) (heI : e ∉ I₁ ∪ I₂) (hno : ¬ ∃ q L, IsUnionAugPath M₁ M₂ I₁ I₂ e q L) :
    unionReachable M₁ M₂ I₁ I₂ e ⊆ M₂.closure (I₂ ∩ unionReachable M₁ M₂ I₁ I₂ e) := by
  have hsubE : unionReachable M₁ M₂ I₁ I₂ e ⊆ M₂.E := (unionReachable_subset_insert _ _ _ _ _).trans
    (insert_subset (hE ▸ heE) (union_subset (hE ▸ hI₁.subset_ground) hI₂.subset_ground))
  exact (inter_eq_self_of_subset_left hsubE).symm.trans_subset
    (unionReachable_inter_ground_subset_closure_right hI₂ hdisj heI hno)

/-- **Rank-Deficiency Barrier**: if no augmenting path exists from `e ∉ I₁ ∪ I₂`, then
`(M₁.matroidUnion M₂).rk (insert e (I₁ ∪ I₂)) ≤ (I₁ ∪ I₂).ncard`. -/
theorem matroidUnion_rk_insert_le_of_not_exists_isUnionAugPath {M₁ M₂ : Matroid α}
    [M₁.Finite] [M₂.Finite] {I₁ I₂ : Set α} {e : α}
    (hI₁ : M₁.Indep I₁) (hI₂ : M₂.Indep I₂) (hdisj : Disjoint I₁ I₂) (heI : e ∉ I₁ ∪ I₂)
    (hno : ¬ ∃ q L, IsUnionAugPath M₁ M₂ I₁ I₂ e q L) :
    (M₁.matroidUnion M₂).rk (insert e (I₁ ∪ I₂)) ≤ (I₁ ∪ I₂).ncard := by
  let R := unionReachable M₁ M₂ I₁ I₂ e
  have hI₁₂_sub : I₁ ∪ I₂ ⊆ M₁.E ∪ M₂.E := union_subset_union hI₁.subset_ground hI₂.subset_ground
  have hI₁₂_fin : (I₁ ∪ I₂).Finite := (M₁.ground_finite.union M₂.ground_finite).subset hI₁₂_sub
  by_cases heE : e ∈ M₁.E ∪ M₂.E
  · have hX_sub : insert e (I₁ ∪ I₂) ⊆ M₁.E ∪ M₂.E := insert_subset heE hI₁₂_sub
    have hnw := matroidUnion_rk_le M₁ M₂ (insert e (I₁ ∪ I₂)) R (by
      rw [inter_eq_self_of_subset_left hX_sub]; exact unionReachable_subset_insert M₁ M₂ I₁ I₂ e)
    rw [inter_eq_self_of_subset_left hX_sub] at hnw
    have hrk_of (M : Matroid α) [M.Finite] {I : Set α} (hI : M.Indep I)
        (hcl : R ∩ M.E ⊆ M.closure (I ∩ R)) : M.rk R ≤ (I ∩ R).ncard := by
      rw [← M.rk_inter_ground R, ← (hI.inter_right R).rk_eq_ncard, ← M.rk_closure_eq (I ∩ R)]
      exact M.rk_mono hcl
    have hrk₁ := hrk_of M₁ hI₁ (unionReachable_inter_ground_subset_closure_left hI₁ hdisj heI hno)
    have hrk₂ := hrk_of M₂ hI₂ (unionReachable_inter_ground_subset_closure_right hI₂ hdisj heI hno)
    have hsdiff_eq : insert e (I₁ ∪ I₂) \ R = (I₁ ∪ I₂) \ R := by
      ext x; simp only [mem_sdiff, mem_insert_iff]
      exact ⟨fun ⟨hx, hxR⟩ ↦ ⟨hx.resolve_left (fun h ↦ hxR (h ▸ mem_unionReachable_self _ _ _ _ _)),
        hxR⟩, fun ⟨hx, hxR⟩ ↦ ⟨Or.inr hx, hxR⟩⟩
    have hsum_inter : (I₁ ∩ R).ncard + (I₂ ∩ R).ncard = ((I₁ ∪ I₂) ∩ R).ncard := by
      rw [union_inter_distrib_right, ncard_union_eq (hdisj.mono inter_subset_left inter_subset_left)
        (M₁.ground_finite.subset (inter_subset_left.trans hI₁.subset_ground))
        (M₂.ground_finite.subset (inter_subset_left.trans hI₂.subset_ground))]
    have hpart := ncard_inter_add_ncard_sdiff_eq_ncard (I₁ ∪ I₂) R hI₁₂_fin
    rw [hsdiff_eq] at hnw; omega
  · have hinter : insert e (I₁ ∪ I₂) ∩ (M₁.E ∪ M₂.E) = I₁ ∪ I₂ := by
      ext x; simp only [mem_inter_iff, mem_insert_iff]
      exact ⟨fun ⟨hx, hxE⟩ ↦ hx.resolve_left (fun h ↦ heE (h ▸ hxE)),
        fun hx ↦ ⟨Or.inr hx, hI₁₂_sub hx⟩⟩
    rw [← (M₁.matroidUnion M₂).rk_inter_ground, matroidUnion_ground, hinter]
    exact (M₁.matroidUnion M₂).rk_le_ncard hI₁₂_fin

/-- **Completeness of Edmonds' Augmenting Path**: if no augmenting path exists from `e ∉ I₁ ∪ I₂`,
then `insert e (I₁ ∪ I₂)` is not independent in `M₁.matroidUnion M₂`. -/
theorem not_matroidUnion_indep_insert_of_not_exists_isUnionAugPath {M₁ M₂ : Matroid α}
    [M₁.Finite] [M₂.Finite] {I₁ I₂ : Set α} {e : α}
    (hI₁ : M₁.Indep I₁) (hI₂ : M₂.Indep I₂) (hdisj : Disjoint I₁ I₂) (heI : e ∉ I₁ ∪ I₂)
    (hno : ¬ ∃ q L, IsUnionAugPath M₁ M₂ I₁ I₂ e q L) :
    ¬ (M₁.matroidUnion M₂).Indep (insert e (I₁ ∪ I₂)) := fun hind ↦ by
  have hle := matroidUnion_rk_insert_le_of_not_exists_isUnionAugPath hI₁ hI₂ hdisj heI hno
  have hfin := (M₁.ground_finite.union M₂.ground_finite).subset
    (union_subset_union hI₁.subset_ground hI₂.subset_ground)
  rw [hind.rk_eq_ncard, ncard_insert_of_notMem heI hfin] at hle; omega

/-- **Edmonds' Augmenting-Path Characterization for Binary Matroid Union**:
for any two finite matroids `M₁, M₂`, disjoint independent sets `I₁, I₂`, and `e ∉ I₁ ∪ I₂`,
`insert e (I₁ ∪ I₂)` is independent in `M₁.matroidUnion M₂` iff there exists a shortcut-free
augmenting path `IsUnionAugPath M₁ M₂ I₁ I₂ e q L`. -/
theorem matroidUnion_indep_insert_iff_exists_isUnionAugPath {M₁ M₂ : Matroid α}
    [M₁.Finite] [M₂.Finite] {I₁ I₂ : Set α} {e : α}
    (hI₁ : M₁.Indep I₁) (hI₂ : M₂.Indep I₂) (hdisj : Disjoint I₁ I₂) (heI : e ∉ I₁ ∪ I₂) :
    (M₁.matroidUnion M₂).Indep (insert e (I₁ ∪ I₂)) ↔
      ∃ q L, IsUnionAugPath M₁ M₂ I₁ I₂ e q L :=
  ⟨fun hind ↦ by_contra fun hno ↦
      not_matroidUnion_indep_insert_of_not_exists_isUnionAugPath hI₁ hI₂ hdisj heI hno hind,
    fun ⟨_, _, h⟩ ↦ h.matroidUnion_indep_insert hI₁ hI₂ hdisj heI⟩

/-- Non-vacuity witness: finite matroids `M₁, M₂` on `Fin 3` admitting a length-`3` shortcut-free
augmenting path (`L = [0, 1, 2]`). -/
theorem exists_isUnionAugPath_length_three :
    ∃ (M₁ M₂ : Matroid (Fin 3)) (I₁ I₂ : Set (Fin 3)) (e : Fin 3) (q : Bool) (L : List (Fin 3)),
      M₁.Indep I₁ ∧ M₂.Indep I₂ ∧ Disjoint I₁ I₂ ∧ e ∉ I₁ ∪ I₂ ∧
      L.length = 3 ∧ IsUnionAugPath M₁ M₂ I₁ I₂ e q L := by
  let f : Fin 3 → Bool := fun i ↦ decide (i = 2)
  let M₁ : Matroid (Fin 3) := (freeOn Set.univ).comap f
  let M₂ : Matroid (Fin 3) := unifOn Set.univ 1
  have hI₁ : M₁.Indep ({1} : Set (Fin 3)) := ⟨freeOn_indep (subset_univ _), Set.injOn_singleton _ _⟩
  have hI₂ : M₂.Indep ({2} : Set (Fin 3)) := by simp [M₂, unifOn_indep_iff]
  have h0_cl₁ : (0 : Fin 3) ∈ M₁.closure {1} := hI₁.mem_closure_iff'.mpr ⟨trivial, fun h ↦
    absurd (h.2 (Or.inl rfl) (Or.inr rfl) (by decide : f 0 = f 1)) (by decide)⟩
  have h1_cl₂ : (1 : Fin 3) ∈ M₂.closure {2} := hI₂.mem_closure_iff'.mpr ⟨trivial, fun h ↦ by
    have hc := (unifOn_indep_iff.mp h).2
    rw [Set.encard_pair (by decide : (1 : Fin 3) ≠ 2)] at hc; exact absurd hc (by decide)⟩
  have h1_fc₁ : (1 : Fin 3) ∈ M₁.fundCircuit 0 {1} \ {0} :=
    ⟨(hI₁.mem_fundCircuit_iff h0_cl₁ (by decide)).mpr (by
      rw [show insert (0 : Fin 3) ({1} : Set (Fin 3)) \ {1} = {0} by ext x; fin_cases x <;> simp]
      exact ⟨freeOn_indep (subset_univ _), Set.injOn_singleton _ _⟩), by decide⟩
  have h2_fc₂ : (2 : Fin 3) ∈ M₂.fundCircuit 1 {2} \ {1} :=
    ⟨(hI₂.mem_fundCircuit_iff h1_cl₂ (by decide)).mpr (by
      rw [show insert (1 : Fin 3) ({2} : Set (Fin 3)) \ {2} = {1} by ext x; fin_cases x <;> simp]
      simp [M₂, unifOn_indep_iff]), by decide⟩
  have h2_ind₁ : M₁.Indep (insert (2 : Fin 3) ({1} : Set (Fin 3))) :=
    ⟨freeOn_indep (subset_univ _), fun a ha b hb hab ↦ by
      rcases ha with rfl | ha <;> rcases hb with rfl | hb <;> simp_all [f]⟩
  refine ⟨M₁, M₂, {1}, {2}, 0, false, [0, 1, 2], hI₁, hI₂, by simp, by simp, rfl, rfl,
    fun i hi ↦ ?_, fun i j hij hj ↦ ?_, fun _ ↦ by simpa [unionParity] using h2_ind₁⟩
  · match i with
    | 0 => exact ⟨rfl, h0_cl₁, h1_fc₁⟩ | 1 => exact ⟨rfl, h1_cl₂, h2_fc₂⟩
    | n + 2 => exact absurd hi (by simp)
  · match i, j with
    | 0, 2 => exact fun hm ↦ by have := M₁.fundCircuit_subset_insert 0 {1} hm; simp at this
    | 0, 0 | 0, 1 => omega | 0, n + 3 => exact absurd hj (by simp)
    | n + 1, j => exact absurd (show n + 1 + 1 < j from hij) (by simp at hj; omega)

/-- Non-tautology witness: on `Fin 3` with `M₁ = M₂ = unifOn Set.univ 1`, `I₁ = {1}`, `I₂ = {2}`,
and `e = 0`, no augmenting path exists. -/
theorem exists_not_isUnionAugPath :
    ∃ (M₁ M₂ : Matroid (Fin 3)) (I₁ I₂ : Set (Fin 3)) (e : Fin 3),
      M₁.Indep I₁ ∧ M₂.Indep I₂ ∧ Disjoint I₁ I₂ ∧ e ∈ M₁.E \ (I₁ ∪ I₂) ∧
      ¬ ∃ q L, IsUnionAugPath M₁ M₂ I₁ I₂ e q L := by
  let M : Matroid (Fin 3) := unifOn Set.univ 1
  have hI₁ : M.Indep ({1} : Set (Fin 3)) := by simp [M, unifOn_indep_iff]
  have hI₂ : M.Indep ({2} : Set (Fin 3)) := by simp [M, unifOn_indep_iff]
  refine ⟨M, M, {1}, {2}, 0, hI₁, hI₂, by simp, by simp [M], fun ⟨_, _, h⟩ ↦ ?_⟩
  obtain ⟨J₁, J₂, hJ₁, hJ₂, hunion⟩ :=
    (matroidUnion_indep_iff M M).mp (h.matroidUnion_indep_insert hI₁ hI₂ (by simp) (by simp))
  have h1 : J₁.ncard ≤ 1 := ENat.toNat_le_of_le_natCast (unifOn_indep_iff.mp hJ₁).2
  have h2 : J₂.ncard ≤ 1 := ENat.toNat_le_of_le_natCast (unifOn_indep_iff.mp hJ₂).2
  have h3 : (J₁ ∪ J₂).ncard = 3 := by
    rw [← hunion, show insert (0 : Fin 3) (({1} : Set (Fin 3)) ∪ {2}) = Set.univ by
      ext x; fin_cases x <;> simp, Set.ncard_univ, Nat.card_fin]
  have := ncard_union_le J₁ J₂; omega

end AugmentingPath

end Matroid
