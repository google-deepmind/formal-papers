module

public import PaperLib.Combinatorics.QMatroid.Duality
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Representable Q-Matroids

This module develops the theory of representable $q$-matroids over an arbitrary field extension
`K / F`: linear-map representations (`QMatroid.ofLinearMap`), matrix representations
(`QMatroid.ofMatrix`) and their row-space rank formula, the universe-clean representability
predicate `QMatroid.IsRepresentable`, matrix/Galois/duality/minor invariance and permanence,
block-diagonal and product-map rank/flat/open-subspace preservation, and a concrete loop witness
over `ZMod 2`.

## Main declarations

- `QMatroid.ofLinearMap`, `QMatroid.ofLinearMap_def`, `QMatroid.ofLinearMap_rk_apply`,
  `QMatroid.ofLinearMap_rank`, `QMatroid.ofLinearMap_comp_linearEquiv`,
  `QMatroid.ofLinearMap_comp_injective`, `QMatroid.ofLinearMap_postcomp_linearEquiv`.
- `QMatroid.matrixToLinearMap`, `QMatroid.matrixToLinearMap_def`,
  `QMatroid.matrixToLinearMap_apply`, `QMatroid.ofMatrix`, `QMatroid.ofMatrix_def`,
  `QMatroid.ofMatrix_rk_apply`, `QMatroid.ofMatrix_rk_rowSpace`, `QMatroid.ofMatrix_rank`,
  `QMatroid.ofMatrix_rank_eq_card`.
- `QMatroid.IsRepresentable`, `QMatroid.isRepresentable_def`, `QMatroid.IsRepresentable.of_isEquiv`,
  `QMatroid.IsEquiv.isRepresentable_iff`, `QMatroid.isRepresentable_ofMatrix`,
  `QMatroid.isRepresentable_ofLinearMap`, `QMatroid.IsRepresentable.exists_ofLinearMap`.
- `QMatroid.ofMatrix_mul_left_of_isUnit`, `QMatroid.ofMatrixMulRightEquiv`,
  `QMatroid.ofMatrix_mul_right_isEquiv`, `QMatroid.ofMatrix_map_algHom`,
  `QMatroid.ofMatrix_map_algEquiv`, `QMatroid.ofMatrix_dual_eq_ofMatrix`,
  `QMatroid.IsRepresentable.dual`, `QMatroid.ofLinearMap_restrict`,
  `QMatroid.ofLinearMap_contract`, `QMatroid.IsRepresentable.restrict`,
  `QMatroid.IsRepresentable.contract`.
- `QMatroid.ofLinearMap_prodMap_rk_prod`, `QMatroid.ofLinearMap_prodMap_isFlat_prod`,
  `QMatroid.ofLinearMap_prodMap_rk_codim_one_of_isOpen`, `QMatroid.ofMatrixFromBlocksEquiv`,
  `QMatroid.ofMatrix_fromBlocks_eq_comap`, `QMatroid.ofMatrix_fromBlocks_equiv_prodMap`.
- `QMatroid.zmod_two_witness_rank`, `QMatroid.zmod_two_witness_rk_loop`,
  `QMatroid.zmod_two_witness_not_isIndep_loop`, `QMatroid.zmod_two_witness_rk_e1`.

## References

* Heide Gluesing-Luerssen, Benjamin Jany, *Decompositions of q-Matroids Using Cyclic Flats*,
  arXiv:2302.02260 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace QMatroid

open Submodule
open scoped Matrix

/-! ### 1. Linear-Map Representations -/

section LinearMapRepr

variable {F E E' : Type*} [Field F]
  [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  [AddCommGroup E'] [Module F E'] [FiniteDimensional F E']

omit [FiniteDimensional F E] in
private lemma span_image_eq_span_range_basis {K W : Type*} [Field K] [Algebra F K]
    [AddCommGroup W] [Module K W] [Module F W] [IsScalarTower F K W]
    (φ : E →ₗ[F] W) (V : Submodule F E) [FiniteDimensional F V] :
    Submodule.span K (φ '' (V : Set E)) =
      Submodule.span K (Set.range fun i : Fin (Module.finrank F V) ↦
        φ ((Module.finBasis F V) i)) := by
  let b := Module.finBasis F V
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨v, hv, rfl⟩
    have hv_eq : v = ∑ i, b.repr ⟨v, hv⟩ i • (b i : E) := by
      have h := b.sum_repr ⟨v, hv⟩
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using (congrArg Subtype.val h).symm
    rw [hv_eq, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [LinearMap.map_smul, ← algebraMap_smul K]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    exact ⟨(b i : E), (b i).property, rfl⟩

/-- The `K`-span of the image of any `F`-subspace `V` under `φ : E →ₗ[F] W` is finite-dimensional
over `K`. -/
theorem finiteDimensional_span_image {K W : Type*} [Field K] [Algebra F K]
    [AddCommGroup W] [Module K W] [Module F W] [IsScalarTower F K W]
    (φ : E →ₗ[F] W) (V : Submodule F E) :
    FiniteDimensional K (Submodule.span K (φ '' (V : Set E))) := by
  rw [span_image_eq_span_range_basis φ V]
  exact FiniteDimensional.span_of_finite K (Set.finite_range _)

omit [FiniteDimensional F E] in
private lemma span_image_sup_aux {K W : Type*} [Field K]
    [AddCommGroup W] [Module K W] [Module F W]
    (φ : E →ₗ[F] W) (V U : Submodule F E) :
    Submodule.span K (φ '' ((V ⊔ U : Submodule F E) : Set E)) =
      Submodule.span K (φ '' (V : Set E)) ⊔ Submodule.span K (φ '' (U : Set E)) := by
  refine le_antisymm (Submodule.span_le.mpr ?_)
    (sup_le (Submodule.span_mono (Set.image_mono (le_sup_left : V ≤ V ⊔ U)))
      (Submodule.span_mono (Set.image_mono (le_sup_right : U ≤ V ⊔ U))))
  rintro _ ⟨x, hx, rfl⟩
  rcases Submodule.mem_sup.mp hx with ⟨v, hv, u, hu, rfl⟩
  rw [map_add]
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨v, hv, rfl⟩)
    (Submodule.subset_span ⟨u, hu, rfl⟩)

/-- The $q$-matroid on `E` represented by an `F`-linear map `φ : E →ₗ[F] W` into a `K`-vector
space `W`, with rank function `V ↦ finrank K (span K (φ '' V))`. -/
noncomputable def ofLinearMap (K : Type*) [Field K] [Algebra F K]
    {W : Type*} [AddCommGroup W] [Module K W] [Module F W] [IsScalarTower F K W]
    (φ : E →ₗ[F] W) : QMatroid F E where
  rk V := Module.finrank K (Submodule.span K (φ '' (V : Set E)))
  rk_le_finrank V := by
    rw [span_image_eq_span_range_basis φ V]
    exact (finrank_range_le_card (R := K) _).trans_eq (Fintype.card_fin _)
  rk_mono V U hVU := by
    have _ : FiniteDimensional K (Submodule.span K (φ '' (U : Set E))) :=
      finiteDimensional_span_image φ U
    exact Submodule.finrank_mono (Submodule.span_mono (Set.image_mono hVU))
  rk_submodular V U := by
    have _ : FiniteDimensional K (Submodule.span K (φ '' (V : Set E))) :=
      finiteDimensional_span_image φ V
    have _ : FiniteDimensional K (Submodule.span K (φ '' (U : Set E))) :=
      finiteDimensional_span_image φ U
    have _ : FiniteDimensional K
        ↥(Submodule.span K (φ '' (V : Set E)) ⊓ Submodule.span K (φ '' (U : Set E))) :=
      Submodule.finiteDimensional_inf_left _ _
    rw [span_image_sup_aux (K := K) φ V U]
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span K (φ '' (V : Set E))) (Submodule.span K (φ '' (U : Set E)))
    have hinf : Submodule.span K (φ '' ((V ⊓ U : Submodule F E) : Set E)) ≤
        Submodule.span K (φ '' (V : Set E)) ⊓ Submodule.span K (φ '' (U : Set E)) :=
      le_inf (Submodule.span_mono (Set.image_mono inf_le_left))
        (Submodule.span_mono (Set.image_mono inf_le_right))
    have hle := Submodule.finrank_mono hinf
    omega

variable {K : Type*} [Field K] [Algebra F K]
  {W W' : Type*} [AddCommGroup W] [Module K W] [Module F W] [IsScalarTower F K W]
  [AddCommGroup W'] [Module K W'] [Module F W'] [IsScalarTower F K W']

/-- Unfolded definition of the rank function of `QMatroid.ofLinearMap`. -/
theorem ofLinearMap_def (φ : E →ₗ[F] W) (V : Submodule F E) :
    (ofLinearMap K φ).rk V = Module.finrank K (Submodule.span K (φ '' (V : Set E))) := rfl

/-- Rank evaluation for `QMatroid.ofLinearMap`. -/
@[simp, grind =] theorem ofLinearMap_rk_apply (φ : E →ₗ[F] W) (V : Submodule F E) :
    (ofLinearMap K φ).rk V = Module.finrank K (Submodule.span K (φ '' (V : Set E))) := rfl

/-- The ambient rank of `ofLinearMap K φ` is the `K`-dimension of the `K`-span of `Set.range φ`. -/
@[simp] theorem ofLinearMap_rank (φ : E →ₗ[F] W) :
    (ofLinearMap K φ).rank = Module.finrank K (Submodule.span K (Set.range φ)) := by
  rw [rank_def, ofLinearMap_rk_apply, Submodule.top_coe, Set.image_univ]

/-- Pulling back `ofLinearMap K φ` along a linear equivalence `e : E' ≃ₗ[F] E` yields the
$q$-matroid represented by `φ.comp e.toLinearMap`. -/
theorem ofLinearMap_comp_linearEquiv (φ : E →ₗ[F] W) (e : E' ≃ₗ[F] E) :
    (ofLinearMap K φ).comap e = ofLinearMap K (φ.comp e.toLinearMap) := by
  refine ext_rk fun V ↦ ?_
  rw [comap_rk_apply, ofLinearMap_rk_apply, ofLinearMap_rk_apply, Submodule.map_coe,
    LinearEquiv.coe_toLinearMap, Set.image_image]
  rfl

/-- Postcomposing a representation `φ` with an injective `K`-linear map `ψ : W →ₗ[K] W'`
preserves `ofLinearMap K φ`. -/
theorem ofLinearMap_comp_injective (φ : E →ₗ[F] W) {ψ : W →ₗ[K] W'}
    (hψ : Function.Injective ψ) :
    ofLinearMap K ((ψ.restrictScalars F).comp φ) = ofLinearMap K φ := by
  refine ext_rk fun V ↦ ?_
  rw [ofLinearMap_rk_apply, ofLinearMap_rk_apply]
  have himg : ((ψ.restrictScalars F).comp φ) '' (V : Set E) = ψ '' (φ '' (V : Set E)) := by
    ext y
    simp [Set.mem_image]
  rw [himg, ← LinearMap.map_span]
  exact (Submodule.equivMapOfInjective ψ hψ _).finrank_eq.symm

/-- Postcomposing a representation `φ` with a `K`-linear equivalence `e : W ≃ₗ[K] W'` preserves
`ofLinearMap K φ`. -/
theorem ofLinearMap_postcomp_linearEquiv (φ : E →ₗ[F] W) (e : W ≃ₗ[K] W') :
    ofLinearMap K ((e.toLinearMap.restrictScalars F).comp φ) = ofLinearMap K φ :=
  ofLinearMap_comp_injective φ e.injective

omit [FiniteDimensional F E] in
private lemma span_image_span (φ : E →ₗ[F] W) (S : Set E) :
    Submodule.span K (φ '' (Submodule.span F S : Set E)) = Submodule.span K (φ '' S) := by
  refine le_antisymm (Submodule.span_le.mpr ?_)
    (Submodule.span_mono (Set.image_mono Submodule.subset_span))
  rintro _ ⟨v, hv, rfl⟩
  have hle : Submodule.span F S ≤
      ((Submodule.span K (φ '' S)).restrictScalars F).comap φ :=
    Submodule.span_le.mpr fun s hs ↦ Submodule.subset_span ⟨s, hs, rfl⟩
  exact hle hv

end LinearMapRepr

/-! ### 2. Matrix Representations -/

section MatrixRepr

/-- The canonical `F`-linear map `(n → F) →ₗ[F] (k → K)` associated to a matrix
`G : Matrix k n K`, given by `x ↦ G *ᵥ (fun j ↦ algebraMap F K (x j))`. -/
def matrixToLinearMap (F : Type*) [Field F] {K k n : Type*} [Field K] [Algebra F K]
    [Fintype n] (G : Matrix k n K) : (n → F) →ₗ[F] (k → K) where
  toFun x := G *ᵥ fun j ↦ algebraMap F K (x j)
  map_add' x y := by
    ext i
    simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext i
    simp [Matrix.mulVec, dotProduct, Algebra.smul_def, Finset.mul_sum, mul_left_comm]

/-- Unfolded definition of `QMatroid.matrixToLinearMap`. -/
theorem matrixToLinearMap_def {F : Type*} [Field F] {K k n : Type*} [Field K] [Algebra F K]
    [Fintype n] (G : Matrix k n K) (x : n → F) :
    matrixToLinearMap F G x = G *ᵥ fun j ↦ algebraMap F K (x j) := rfl

/-- Pointwise evaluation of `QMatroid.matrixToLinearMap`. -/
@[simp, grind =] theorem matrixToLinearMap_apply {F : Type*} [Field F] {K k n : Type*} [Field K]
    [Algebra F K] [Fintype n] (G : Matrix k n K) (x : n → F) :
    matrixToLinearMap F G x = G *ᵥ fun j ↦ algebraMap F K (x j) := rfl

/-- The $q$-matroid on `n → F` represented by a matrix `G : Matrix k n K`, defined as
`ofLinearMap K (matrixToLinearMap F G)`. -/
noncomputable def ofMatrix (F : Type*) [Field F] {K k n : Type*} [Field K] [Algebra F K]
    [Fintype n] (G : Matrix k n K) : QMatroid F (n → F) :=
  ofLinearMap K (matrixToLinearMap F G)

variable {F : Type*} [Field F] {K k n : Type*} [Field K] [Algebra F K] [Fintype n]

/-- Unfolded definition of `QMatroid.ofMatrix`. -/
theorem ofMatrix_def (G : Matrix k n K) :
    ofMatrix F G = ofLinearMap K (matrixToLinearMap F G) := rfl

/-- Rank evaluation for `QMatroid.ofMatrix`. -/
@[simp, grind =] theorem ofMatrix_rk_apply (G : Matrix k n K)
    (V : Submodule F (n → F)) :
    (ofMatrix F G).rk V =
      Module.finrank K (Submodule.span K (matrixToLinearMap F G '' (V : Set (n → F)))) := rfl

/-- Row-space matrix rank formula: for any `Y : Matrix y n F`, the rank of the row space
`Submodule.span F (Set.range Y)` in `ofMatrix F G` equals `(G * (Y.map (algebraMap F K))ᵀ).rank`. -/
theorem ofMatrix_rk_rowSpace {y : Type*} (G : Matrix k n K)
    (Y : Matrix y n F) :
    (ofMatrix F G).rk (Submodule.span F (Set.range Y)) =
      (G * (Y.map (algebraMap F K))ᵀ).rank := by
  rw [ofMatrix_rk_apply, span_image_span, ← Matrix.finrank_span_range_col]
  have himg : matrixToLinearMap F G '' Set.range Y =
      Set.range (G * (Y.map (algebraMap F K))ᵀ).col := by
    have h1 : matrixToLinearMap F G '' Set.range Y =
        Set.range (fun i : y ↦ matrixToLinearMap F G (Y i)) := by
      ext v
      exact ⟨by rintro ⟨x, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩,
        by rintro ⟨i, rfl⟩; exact ⟨Y i, ⟨i, rfl⟩, rfl⟩⟩
    have h2 : (fun i : y ↦ matrixToLinearMap F G (Y i)) =
        (G * (Y.map (algebraMap F K))ᵀ).col := by
      funext i a
      rw [matrixToLinearMap_apply, Matrix.mulVec, dotProduct, Matrix.col_apply, Matrix.mul_apply]
      simp [Matrix.transpose_apply, Matrix.map_apply]
    rw [h1, h2]
  rw [himg]

/-- The ambient rank of `ofMatrix F G` equals `G.rank`. -/
@[simp] theorem ofMatrix_rank (G : Matrix k n K) : (ofMatrix F G).rank = G.rank := by
  classical
  let e : Matrix n n F := 1
  have htop : Submodule.span F (Set.range e) = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    have hx : x = ∑ i : n, x i • e i := by
      ext j
      simp [e, Matrix.one_apply, Finset.sum_ite_eq']
    rw [hx]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hmap : e.map (algebraMap F K) = 1 := by
    ext i j
    simp [e, Matrix.one_apply, apply_ite (algebraMap F K)]
  rw [rank_def, ← htop, ofMatrix_rk_rowSpace, hmap, Matrix.transpose_one, Matrix.mul_one]

/-- When `G` has full row rank `Fintype.card k`, the ambient rank of `ofMatrix F G` is
`Fintype.card k`. -/
theorem ofMatrix_rank_eq_card [Fintype k] (G : Matrix k n K) (hG : G.rank = Fintype.card k) :
    (ofMatrix F G).rank = Fintype.card k := by
  rw [ofMatrix_rank, hG]

end MatrixRepr

/-! ### 3. Representability Predicate -/

section IsRepresentable

variable {F E E₁ E₂ : Type*} [Field F]
  [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
  [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]

/-- A $q$-matroid `M` on `E` is representable over `K` if it is linearly equivalent to
`ofMatrix F G` for some matrix `G` over `K` with `finrank F E` columns. -/
def IsRepresentable (K : Type*) [Field K] [Algebra F K] (M : QMatroid F E) : Prop :=
  ∃ (k : ℕ) (G : Matrix (Fin k) (Fin (Module.finrank F E)) K), M.IsEquiv (ofMatrix F G)

variable {K : Type*} [Field K] [Algebra F K]

/-- Unfolded characterization of `QMatroid.IsRepresentable`. -/
theorem isRepresentable_def (M : QMatroid F E) :
    M.IsRepresentable K ↔
      ∃ (k : ℕ) (G : Matrix (Fin k) (Fin (Module.finrank F E)) K), M.IsEquiv (ofMatrix F G) :=
  Iff.rfl

/-- Reindexing rows and columns of `G` corresponds to pulling back `ofMatrix F G` along the
column-index linear equivalence. -/
theorem ofMatrix_reindex {k k' n n' : Type*} [Fintype n] [Fintype n']
    (G : Matrix k n K) (e₁ : k ≃ k') (e₂ : n ≃ n') :
    (ofMatrix F G).comap (LinearEquiv.funCongrLeft F F e₂) = ofMatrix F (G.reindex e₁ e₂) := by
  rw [ofMatrix_def, ofMatrix_def, ofLinearMap_comp_linearEquiv]
  let ψ : (k → K) ≃ₗ[K] (k' → K) := (LinearEquiv.funCongrLeft K K e₁).symm
  rw [← ofLinearMap_postcomp_linearEquiv ((matrixToLinearMap F G).comp _) ψ]
  congr 1
  ext x i'
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_restrictScalars,
    LinearEquiv.funCongrLeft_apply, ψ, matrixToLinearMap_apply, Matrix.mulVec, dotProduct,
    Matrix.reindex_apply, Matrix.submatrix_apply]
  exact (Equiv.sum_comp e₂.symm fun j ↦ G (e₁.symm i') j * algebraMap F K (x (e₂ j))).symm.trans
    (Finset.sum_congr rfl fun j _ ↦ by simp)

/-- Reindexing rows and columns of `G` yields a linearly equivalent $q$-matroid. -/
theorem ofMatrix_reindex_isEquiv {k k' n n' : Type*} [Fintype n] [Fintype n']
    (G : Matrix k n K) (e₁ : k ≃ k') (e₂ : n ≃ n') :
    (ofMatrix F (G.reindex e₁ e₂)).IsEquiv (ofMatrix F G) := by
  have h := ofMatrix_reindex (F := F) G e₁ e₂
  rw [← h]
  exact ⟨comapEquiv (ofMatrix F G) (LinearEquiv.funCongrLeft F F e₂)⟩

/-- Representability over `K` is preserved under linear equivalence `M₁.IsEquiv M₂`. -/
theorem IsRepresentable.of_isEquiv {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂}
    (h₁ : M₁.IsRepresentable K) (heq : M₁.IsEquiv M₂) : M₂.IsRepresentable K := by
  obtain ⟨k, G, hG⟩ := h₁
  let eFin : Fin (Module.finrank F E₁) ≃ Fin (Module.finrank F E₂) := finCongr heq.finrank_eq
  refine ⟨k, G.reindex (_root_.Equiv.refl (Fin k)) eFin, ?_⟩
  exact heq.symm.trans
    (hG.trans (ofMatrix_reindex_isEquiv G (_root_.Equiv.refl (Fin k)) eFin).symm)

/-- Linearly equivalent $q$-matroids are simultaneously representable or non-representable. -/
theorem IsEquiv.isRepresentable_iff {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂}
    (heq : M₁.IsEquiv M₂) : M₁.IsRepresentable K ↔ M₂.IsRepresentable K :=
  ⟨fun h ↦ h.of_isEquiv heq, fun h ↦ h.of_isEquiv heq.symm⟩

/-- Every linear-map representation `ofLinearMap K φ` (into any `K`-vector space `W` in any
universe) is representable over `K`. -/
theorem isRepresentable_ofLinearMap {W : Type*} [AddCommGroup W] [Module K W] [Module F W]
    [IsScalarTower F K W] (φ : E →ₗ[F] W) :
    (ofLinearMap K φ).IsRepresentable K := by
  let U : Submodule K W := Submodule.span K (Set.range φ)
  have _ : FiniteDimensional K U := by
    rw [show U = Submodule.span K (φ '' ((⊤ : Submodule F E) : Set E)) by simp [U]]
    exact finiteDimensional_span_image φ ⊤
  let bU := Module.finBasis K U
  let φ₀ : E →ₗ[F] U := LinearMap.codRestrict (U.restrictScalars F) φ fun x ↦
    Submodule.subset_span ⟨x, rfl⟩
  have hφ₀ : ofLinearMap K φ = ofLinearMap K φ₀ := by
    have hcomp : (U.subtype.restrictScalars F).comp φ₀ = φ := by ext x; rfl
    rw [← hcomp]
    exact ofLinearMap_comp_injective φ₀ U.injective_subtype
  let ψ : E →ₗ[F] (Fin (Module.finrank K U) → K) :=
    (bU.equivFun.toLinearMap.restrictScalars F).comp φ₀
  have hψ : ofLinearMap K φ = ofLinearMap K ψ := by
    rw [hφ₀]
    exact (ofLinearMap_postcomp_linearEquiv φ₀ bU.equivFun).symm
  let bE := Module.finBasis F E
  let eE : (Fin (Module.finrank F E) → F) ≃ₗ[F] E := bE.equivFun.symm
  let G : Matrix (Fin (Module.finrank K U)) (Fin (Module.finrank F E)) K :=
    Matrix.of fun i j ↦ ψ (bE j) i
  have hcomp : ψ.comp eE.toLinearMap = matrixToLinearMap F G := by
    apply LinearMap.ext
    intro x
    ext i
    have hx : eE x = ∑ j, x j • bE j := by
      simp [eE, Module.Basis.equivFun_symm_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hx, map_sum, LinearMap.map_smul,
      Finset.sum_apply, Algebra.smul_def, matrixToLinearMap_apply,
      Matrix.mulVec, dotProduct, G, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hcomap : (ofLinearMap K φ).comap eE = ofMatrix F G := by
    rw [hψ, ofLinearMap_comp_linearEquiv, hcomp, ofMatrix_def]
  exact ⟨Module.finrank K U, G, hcomap ▸ ⟨(comapEquiv (ofLinearMap K φ) eE).symm⟩⟩

/-- Every matrix representation `ofMatrix F G` is representable over `K`. -/
theorem isRepresentable_ofMatrix {k n : Type*} [Fintype n] (G : Matrix k n K) :
    (ofMatrix F G).IsRepresentable K := by
  rw [ofMatrix_def]
  exact isRepresentable_ofLinearMap _

/-- Converse characterization: every representable $q$-matroid `M` over `K` equals
`ofLinearMap K φ` for some `F`-linear map `φ : E →ₗ[F] (Fin k → K)`. -/
theorem IsRepresentable.exists_ofLinearMap {M : QMatroid F E} (hM : M.IsRepresentable K) :
    ∃ (k : ℕ) (φ : E →ₗ[F] (Fin k → K)), M = ofLinearMap K φ := by
  obtain ⟨k, G, ⟨e⟩⟩ := hM
  refine ⟨k, (matrixToLinearMap F G).comp e.toLinearEquiv.toLinearMap, ext_rk fun V ↦ ?_⟩
  rw [← e.map_rk, ofMatrix_rk_apply, ofLinearMap_rk_apply]
  refine congrArg (fun S : Submodule K (Fin k → K) ↦ Module.finrank K S)
    (congrArg (Submodule.span K) ?_)
  ext y
  simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_map, LinearEquiv.coe_toLinearMap,
    LinearMap.coe_comp, Function.comp_apply, exists_exists_and_eq_and]

end IsRepresentable

/-! ### 4. Matrix, Galois, Duality, and Minor Invariance -/

section Invariance

variable {F K k n : Type*} [Field F] [Field K] [Algebra F K] [Fintype n]

/-- Left multiplication by an invertible matrix `P` over `K` leaves `ofMatrix F G` unchanged. -/
theorem ofMatrix_mul_left_of_isUnit [Fintype k] [DecidableEq k] {P : Matrix k k K}
    (hP : IsUnit P) (G : Matrix k n K) :
    ofMatrix F (P * G) = ofMatrix F G := by
  have hcomp : ((P.mulVecLin.restrictScalars F).comp (matrixToLinearMap F G)) =
      matrixToLinearMap F (P * G) := by
    apply LinearMap.ext
    intro x
    ext i
    simp [matrixToLinearMap_apply, Matrix.mulVec_mulVec]
  rw [ofMatrix_def, ofMatrix_def, ← hcomp]
  exact ofLinearMap_comp_injective (matrixToLinearMap F G)
    (Matrix.mulVec_injective_iff_isUnit.mpr hP)

/-- Bundled linear equivalence `(ofMatrix F (G * Q.map (algebraMap F K))).Equiv (ofMatrix F G)`
for an invertible matrix `Q` over `F`. -/
noncomputable def ofMatrixMulRightEquiv [DecidableEq n] (G : Matrix k n K) {Q : Matrix n n F}
    (hQ : IsUnit Q) :
    (ofMatrix F (G * Q.map (algebraMap F K))).Equiv (ofMatrix F G) where
  toLinearEquiv :=
    { toFun := fun x ↦ Q *ᵥ x
      invFun := fun x ↦ (↑hQ.unit⁻¹ : Matrix n n F) *ᵥ x
      left_inv := fun x ↦ by
        dsimp only
        have hinv : (↑hQ.unit⁻¹ : Matrix n n F) * Q = 1 :=
          (congrArg ((↑hQ.unit⁻¹ : Matrix n n F) * ·) hQ.unit_spec.symm).trans
            (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
        rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
      right_inv := fun x ↦ by
        dsimp only
        have hinv : Q * (↑hQ.unit⁻¹ : Matrix n n F) = 1 :=
          (congrArg (· * (↑hQ.unit⁻¹ : Matrix n n F)) hQ.unit_spec.symm).trans
            (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
        rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
      map_add' := fun x y ↦ Matrix.mulVec_add Q x y
      map_smul' := fun c x ↦ Matrix.mulVec_smul Q c x }
  map_rk' V := by
    rw [ofMatrix_rk_apply, ofMatrix_rk_apply]
    refine congrArg (fun S : Submodule K (k → K) ↦ Module.finrank K S)
      (congrArg (Submodule.span K) ?_)
    have hpt (x : n → F) :
        matrixToLinearMap F G (Q *ᵥ x) =
          matrixToLinearMap F (G * Q.map (algebraMap F K)) x := by
      ext i
      have hmul : (Q.map (algebraMap F K) *ᵥ fun l ↦ algebraMap F K (x l)) =
          fun j ↦ algebraMap F K ((Q *ᵥ x) j) := by
        ext j
        simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
      change (G *ᵥ fun j ↦ algebraMap F K ((Q *ᵥ x) j)) i =
        ((G * Q.map (algebraMap F K)) *ᵥ fun j ↦ algebraMap F K (x j)) i
      rw [← hmul, Matrix.mulVec_mulVec]
    ext y
    simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_map, LinearMap.coe_mk,
      AddHom.coe_mk, exists_exists_and_eq_and]
    exact exists_congr fun x ↦ and_congr_right fun _ ↦ by rw [hpt x]

/-- The underlying linear equivalence of `ofMatrixMulRightEquiv` sends `x` to `Q *ᵥ x`. -/
@[simp] theorem ofMatrixMulRightEquiv_toLinearEquiv_apply [DecidableEq n] (G : Matrix k n K)
    {Q : Matrix n n F} (hQ : IsUnit Q) (x : n → F) :
    (ofMatrixMulRightEquiv (F := F) G hQ).toLinearEquiv x = Q *ᵥ x := rfl

/-- Right multiplication by an invertible matrix `Q` over `F` preserves `ofMatrix` up to linear
equivalence. -/
theorem ofMatrix_mul_right_isEquiv [DecidableEq n] (G : Matrix k n K) {Q : Matrix n n F}
    (hQ : IsUnit Q) :
    (ofMatrix F (G * Q.map (algebraMap F K))).IsEquiv (ofMatrix F G) :=
  ⟨ofMatrixMulRightEquiv G hQ⟩

private lemma span_finBasis_matrix {K' ι : Type*} [Field K'] [Finite ι]
    (V : Submodule K' (ι → K')) :
    Submodule.span K'
        (Set.range (Matrix.of fun i : Fin (Module.finrank K' V) ↦
          ((Module.finBasis K' V) i : ι → K'))) = V := by
  let b := Module.finBasis K' V
  refine le_antisymm (Submodule.span_le.mpr ?_) fun v hv ↦ ?_
  · rintro _ ⟨i, rfl⟩; exact (b i).property
  · have hv_eq : v = ∑ i, b.repr ⟨v, hv⟩ i •
        (Matrix.of (fun j ↦ (b j : ι → K'))) i := by
      have h := b.sum_repr ⟨v, hv⟩
      have h' : v = ∑ i, b.repr ⟨v, hv⟩ i • (b i : ι → K') := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using (congrArg Subtype.val h).symm
      exact h'
    rw [hv_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Applying an `F`-algebra homomorphism `σ : K →ₐ[F] L` entrywise to `G` preserves `ofMatrix`. -/
theorem ofMatrix_map_algHom [Finite k] {L : Type*} [Field L] [Algebra F L] (σ : K →ₐ[F] L)
    (G : Matrix k n K) :
    ofMatrix F (G.map σ) = ofMatrix F G := by
  refine ext_rk fun V ↦ ?_
  let b := Module.finBasis F V
  let Y : Matrix (Fin (Module.finrank F V)) n F := Matrix.of fun i ↦ (b i : n → F)
  have hV : Submodule.span F (Set.range Y) = V := span_finBasis_matrix V
  have hmul : (G.map σ) * (Y.map (algebraMap F L))ᵀ =
      (G * (Y.map (algebraMap F K))ᵀ).map (σ : K →+* L) := by
    ext i j
    simp [Matrix.mul_apply, σ.commutes]
  rw [← hV, ofMatrix_rk_rowSpace, ofMatrix_rk_rowSpace, hmul, Matrix.rank_map]

/-- Galois invariance: applying an `F`-algebra automorphism `σ : K ≃ₐ[F] K` entrywise to `G`
leaves `ofMatrix F G` unchanged. -/
theorem ofMatrix_map_algEquiv [Finite k] (σ : K ≃ₐ[F] K) (G : Matrix k n K) :
    ofMatrix F (G.map σ) = ofMatrix F G :=
  ofMatrix_map_algHom (σ : K →ₐ[F] K) G

omit [Fintype n] in
private lemma finrank_span_map_algebraMap {d : ℕ} [Finite n] (Y : Matrix (Fin d) n F)
    (hY : LinearIndependent F Y) :
    Module.finrank K (Submodule.span K (Set.range (Y.map (algebraMap F K)))) = d := by
  have _ : FaithfulSMul F K :=
    ⟨fun h ↦ (algebraMap F K).injective (by simpa [Algebra.smul_def] using h 1)⟩
  have hli : LinearIndependent K (Y.map (algebraMap F K)) := by
    rw [show (Y.map (algebraMap F K) : Fin d → n → K) = fun i ↦ algebraMap F K ∘ Y i by rfl]
    exact linearIndependent_algebraMap_comp_iff.mpr hY
  rw [finrank_span_eq_card hli, Fintype.card_fin]

private lemma ofMatrix_rk_add_finrank_inf_orthogonal [Finite k] {d : ℕ} (G : Matrix k n K)
    (Y : Matrix (Fin d) n F) :
    (ofMatrix F G).rk (Submodule.span F (Set.range Y)) +
        Module.finrank K ↥(Submodule.span K (Set.range G) ⊓
          (stdDotBilinForm K n).orthogonal
            (Submodule.span K (Set.range (Y.map (algebraMap F K))))) =
      Module.finrank K (Submodule.span K (Set.range G)) := by
  let 𝒞 : Submodule K (n → K) := Submodule.span K (Set.range G)
  let V_K : Submodule K (n → K) := Submodule.span K (Set.range (Y.map (algebraMap F K)))
  let fY : (n → K) →ₗ[K] (Fin d → K) := (Y.map (algebraMap F K)).mulVecLin
  have hrange : LinearMap.range (fY.comp 𝒞.subtype) =
      Submodule.span K (Set.range (G * (Y.map (algebraMap F K))ᵀ).row) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
    have hmap : 𝒞.map fY = Submodule.span K (fY '' Set.range G) := LinearMap.map_span fY _
    rw [hmap]
    congr 1
    have h1 : fY '' Set.range G = Set.range (fun a : k ↦ fY (G a)) := by
      ext v
      exact ⟨by rintro ⟨x, ⟨a, rfl⟩, rfl⟩; exact ⟨a, rfl⟩,
        by rintro ⟨a, rfl⟩; exact ⟨G a, ⟨a, rfl⟩, rfl⟩⟩
    have h2 : (fun a : k ↦ fY (G a)) = (G * (Y.map (algebraMap F K))ᵀ).row := by
      funext a i
      rw [Matrix.row_apply, Matrix.mul_apply]
      simp [fY, Matrix.mulVec, dotProduct, mul_comm]
    rw [h1, h2]
  have hker_map : (LinearMap.ker (fY.comp 𝒞.subtype)).map 𝒞.subtype =
      𝒞 ⊓ (stdDotBilinForm K n).orthogonal V_K := by
    rw [LinearMap.ker_comp]
    ext c
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_ker,
      Subtype.exists, exists_and_left, exists_prop, exists_eq_right_right, Submodule.mem_inf,
      LinearMap.BilinForm.mem_orthogonal_iff]
    refine and_comm.trans (and_congr_right fun _ ↦ ?_)
    constructor
    · intro hc w hw
      have hle : V_K ≤ (stdDotBilinForm K n).orthogonal (K ∙ c) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, LinearMap.BilinForm.mem_orthogonal_iff]
        intro z hz
        rcases Submodule.mem_span_singleton.mp hz with ⟨r, rfl⟩
        have hci : (fY c) i = 0 := congrFun hc i
        simp only [fY, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply] at hci
        rw [stdDotBilinForm_apply]
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.map_apply]
        have hsum : (∑ j, r * c j * algebraMap F K (Y i j)) =
            r * ∑ j, algebraMap F K (Y i j) * c j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum, hci, mul_zero]
      have hmem := hle hw
      rw [LinearMap.BilinForm.mem_orthogonal_iff] at hmem
      exact (stdDotBilinForm_isSymm K n).eq w c ▸ hmem c (Submodule.mem_span_singleton_self c)
    · intro hc
      ext i
      have hi := hc ((Y.map (algebraMap F K)) i) (Submodule.subset_span ⟨i, rfl⟩)
      simpa only [fY, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, stdDotBilinForm_apply,
        mul_comm, Pi.zero_apply] using hi
  have hdim_range : Module.finrank K (LinearMap.range (fY.comp 𝒞.subtype)) =
      (ofMatrix F G).rk (Submodule.span F (Set.range Y)) := by
    rw [hrange, Matrix.finrank_span_range_row, ofMatrix_rk_rowSpace]
  have hdim_ker : Module.finrank K (LinearMap.ker (fY.comp 𝒞.subtype)) =
      Module.finrank K ↥(𝒞 ⊓ (stdDotBilinForm K n).orthogonal V_K) := by
    exact (Submodule.equivMapOfInjective 𝒞.subtype 𝒞.injective_subtype
      (LinearMap.ker (fY.comp 𝒞.subtype))).finrank_eq.trans
      (congrArg (fun T : Submodule K (n → K) ↦ Module.finrank K T) hker_map)
  have hdim := LinearMap.finrank_range_add_finrank_ker (fY.comp 𝒞.subtype)
  rw [hdim_range, hdim_ker] at hdim
  exact hdim

private lemma span_orthogonal_basis_eq {V : Submodule F (n → F)} :
    let bV := Module.finBasis F V
    let bW := Module.finBasis F ((stdDotBilinForm F n).orthogonal V)
    let Y : Matrix (Fin (Module.finrank F V)) n F := Matrix.of fun i ↦ (bV i : n → F)
    let Z : Matrix (Fin (Module.finrank F ((stdDotBilinForm F n).orthogonal V))) n F :=
      Matrix.of fun i ↦ (bW i : n → F)
    Submodule.span K (Set.range (Z.map (algebraMap F K))) =
      (stdDotBilinForm K n).orthogonal (Submodule.span K (Set.range (Y.map (algebraMap F K)))) := by
  intro bV bW Y Z
  have hle : Submodule.span K (Set.range (Z.map (algebraMap F K))) ≤
      (stdDotBilinForm K n).orthogonal (Submodule.span K (Set.range (Y.map (algebraMap F K)))) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨r, rfl⟩
    rw [SetLike.mem_coe, LinearMap.BilinForm.mem_orthogonal_iff]
    intro v hv
    have hleV : Submodule.span K (Set.range (Y.map (algebraMap F K))) ≤
        (stdDotBilinForm K n).orthogonal (K ∙ ((Z.map (algebraMap F K)) r)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, LinearMap.BilinForm.mem_orthogonal_iff]
      intro z hz
      rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
      have horth : stdDotBilinForm F n (Y i) (Z r) = 0 :=
        (LinearMap.BilinForm.mem_orthogonal_iff.mp (bW r).property) (Y i) (bV i).property
      have halg : stdDotBilinForm K n ((Y.map (algebraMap F K)) i)
          ((Z.map (algebraMap F K)) r) = 0 := by
        have h1 : stdDotBilinForm K n ((Y.map (algebraMap F K)) i)
            ((Z.map (algebraMap F K)) r) = algebraMap F K (stdDotBilinForm F n (Y i) (Z r)) := by
          simp [stdDotBilinForm_apply, map_sum, map_mul]
        rw [h1, horth, map_zero]
      rw [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul,
        (stdDotBilinForm_isSymm K n).eq, halg, mul_zero]
    have hmem := LinearMap.BilinForm.mem_orthogonal_iff.mp (hleV hv) _
      (Submodule.mem_span_singleton_self _)
    exact (stdDotBilinForm_isSymm K n).eq _ _ ▸ hmem
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hliY : LinearIndependent F Y := bV.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
  have hliZ : LinearIndependent F Z :=
    bW.linearIndependent.map' ((stdDotBilinForm F n).orthogonal V).subtype
      (Submodule.ker_subtype _)
  rw [finrank_span_map_algebraMap Z hliZ,
    (stdDotBilinForm K n).finrank_orthogonal (stdDotBilinForm_nondegenerate K n),
    finrank_span_map_algebraMap Y hliY, Module.finrank_fintype_fun_eq_card,
    (stdDotBilinForm F n).finrank_orthogonal (stdDotBilinForm_nondegenerate F n),
    Module.finrank_fintype_fun_eq_card]

/-- Dual representability: if the `K`-row space of `H : Matrix m n K` equals the orthogonal
complement of the `K`-row space of `G : Matrix k n K` under the standard dot product on `n → K`,
then the dual of `ofMatrix F G` with respect to `stdDotBilinForm F n` equals `ofMatrix F H`. -/
theorem ofMatrix_dual_eq_ofMatrix {m : Type*} [Finite k] [Finite m]
    (G : Matrix k n K) (H : Matrix m n K)
    (hH : Submodule.span K (Set.range H) =
      (stdDotBilinForm K n).orthogonal (Submodule.span K (Set.range G))) :
    (ofMatrix F G).dual (stdDotBilinForm F n) (stdDotBilinForm_nondegenerate F n)
      (stdDotBilinForm_isSymm F n) = ofMatrix F H := by
  refine ext_rk fun V ↦ ?_
  let 𝒞 : Submodule K (n → K) := Submodule.span K (Set.range G)
  let bV := Module.finBasis F V
  let Y : Matrix (Fin (Module.finrank F V)) n F := Matrix.of fun i ↦ (bV i : n → F)
  have hY : LinearIndependent F Y := bV.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
  have hVY : Submodule.span F (Set.range Y) = V := span_finBasis_matrix V
  let W := (stdDotBilinForm F n).orthogonal V
  let bW := Module.finBasis F W
  let Z : Matrix (Fin (Module.finrank F W)) n F := Matrix.of fun i ↦ (bW i : n → F)
  have hWZ : Submodule.span F (Set.range Z) = W := span_finBasis_matrix W
  let V_K := Submodule.span K (Set.range (Y.map (algebraMap F K)))
  have hWK_eq : Submodule.span K (Set.range (Z.map (algebraMap F K))) =
      (stdDotBilinForm K n).orthogonal V_K := span_orthogonal_basis_eq
  have hG_V := ofMatrix_rk_add_finrank_inf_orthogonal (F := F) G Z
  change (ofMatrix F G).rk (Submodule.span F (Set.range Z)) +
      Module.finrank K ↥(𝒞 ⊓ (stdDotBilinForm K n).orthogonal
        (Submodule.span K (Set.range (Z.map (algebraMap F K))))) =
    Module.finrank K 𝒞 at hG_V
  rw [hWZ, hWK_eq, (stdDotBilinForm K n).orthogonal_orthogonal (stdDotBilinForm_nondegenerate K n)
    (stdDotBilinForm_isSymm K n).isRefl] at hG_V
  dsimp only [W] at hG_V
  have hH_V := ofMatrix_rk_add_finrank_inf_orthogonal (F := F) H Y
  change (ofMatrix F H).rk (Submodule.span F (Set.range Y)) +
      Module.finrank K ↥(Submodule.span K (Set.range H) ⊓
        (stdDotBilinForm K n).orthogonal V_K) =
    Module.finrank K (Submodule.span K (Set.range H)) at hH_V
  rw [hVY, hH] at hH_V
  have hinf_eq : (stdDotBilinForm K n).orthogonal 𝒞 ⊓ (stdDotBilinForm K n).orthogonal V_K =
      (stdDotBilinForm K n).orthogonal (𝒞 ⊔ V_K) :=
    ((stdDotBilinForm K n).orthogonal_sup 𝒞 V_K).symm
  change (ofMatrix F H).rk V +
      Module.finrank K ↥((stdDotBilinForm K n).orthogonal 𝒞 ⊓
        (stdDotBilinForm K n).orthogonal V_K) =
    Module.finrank K ↥((stdDotBilinForm K n).orthogonal 𝒞) at hH_V
  rw [hinf_eq] at hH_V
  have hdim_orth_sup := (stdDotBilinForm K n).finrank_orthogonal (stdDotBilinForm_nondegenerate K n)
    (𝒞 ⊔ V_K)
  have hdim_orth_C := (stdDotBilinForm K n).finrank_orthogonal (stdDotBilinForm_nondegenerate K n) 𝒞
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq 𝒞 V_K
  have hdim_VK : Module.finrank K V_K = Module.finrank F V := finrank_span_map_algebraMap Y hY
  have hdual := (ofMatrix F G).dual_rk_add_rank (stdDotBilinForm F n)
    (stdDotBilinForm_nondegenerate F n) (stdDotBilinForm_isSymm F n) V
  have hGrank : (ofMatrix F G).rank = Module.finrank K 𝒞 := by
    rw [ofMatrix_rank, ← Matrix.finrank_span_range_row]
    rfl
  have hleC : Module.finrank K 𝒞 ≤ Fintype.card n := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le 𝒞
  have hle_sup : Module.finrank K ↥(𝒞 ⊔ V_K) ≤ Fintype.card n := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le (𝒞 ⊔ V_K)
  rw [Module.finrank_fintype_fun_eq_card] at hdim_orth_sup hdim_orth_C
  omega

/-- Duality permanence: the dual of any representable $q$-matroid over `K` with respect to any
non-degenerate symmetric bilinear form is representable over `K`. -/
theorem IsRepresentable.dual {E : Type*} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    {M : QMatroid F E} (hM : M.IsRepresentable K) (B : LinearMap.BilinForm F E)
    (hB : B.Nondegenerate) (hBsymm : B.IsSymm) :
    (M.dual B hB hBsymm).IsRepresentable K := by
  obtain ⟨k, G, ⟨e⟩⟩ := hM
  let 𝒞orth :=
    (stdDotBilinForm K (Fin (Module.finrank F E))).orthogonal (Submodule.span K (Set.range G))
  let bH := Module.finBasis K 𝒞orth
  let H : Matrix (Fin (Module.finrank K 𝒞orth)) (Fin (Module.finrank F E)) K :=
    Matrix.of fun i ↦ (bH i : Fin (Module.finrank F E) → K)
  have hH : Submodule.span K (Set.range H) = 𝒞orth := span_finBasis_matrix 𝒞orth
  have hdual_eq : (ofMatrix F G).dual (stdDotBilinForm F (Fin (Module.finrank F E)))
      (stdDotBilinForm_nondegenerate F _) (stdDotBilinForm_isSymm F _) = ofMatrix F H :=
    ofMatrix_dual_eq_ofMatrix G H hH
  have heq : (M.dual B hB hBsymm).IsEquiv (ofMatrix F H) := by
    rw [← hdual_eq]
    exact ⟨e.dual B hB hBsymm (stdDotBilinForm F _) (stdDotBilinForm_nondegenerate F _)
      (stdDotBilinForm_isSymm F _)⟩
  exact (isRepresentable_ofMatrix H).of_isEquiv heq.symm

end Invariance

section Minors

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  {K : Type*} [Field K] [Algebra F K]
  {W : Type*} [AddCommGroup W] [Module K W] [Module F W] [IsScalarTower F K W]

/-- Restriction of a linear-map representation `ofLinearMap K φ` to `X` is represented by
`φ.comp X.subtype`. -/
theorem ofLinearMap_restrict (φ : E →ₗ[F] W) (X : Submodule F E) :
    (ofLinearMap K φ).restrict X = ofLinearMap K (φ.comp X.subtype) := by
  refine ext_rk fun V ↦ ?_
  rw [restrict_rk_apply, ofLinearMap_rk_apply, ofLinearMap_rk_apply, Submodule.map_coe,
    Submodule.coe_subtype, Set.image_image]
  rfl

/-- Contraction of `X` from `ofLinearMap K φ` is represented by the induced quotient map
`E ⧸ X →ₗ[F] W ⧸ span K (φ '' X)`. -/
theorem ofLinearMap_contract (φ : E →ₗ[F] W) (X : Submodule F E) :
    (ofLinearMap K φ).contract X =
      ofLinearMap K (X.liftQ
        (((Submodule.span K (φ '' (X : Set E))).mkQ.restrictScalars F).comp φ)
        (fun x hx ↦ LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero _).mpr
          (Submodule.subset_span ⟨x, hx, rfl⟩)))) := by
  let W₀ : Submodule K W := Submodule.span K (φ '' (X : Set E))
  let hkerφ : X ≤ LinearMap.ker ((W₀.mkQ.restrictScalars F).comp φ) :=
    fun x hx ↦ LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.subset_span ⟨x, hx, rfl⟩))
  let φbar : (E ⧸ X) →ₗ[F] (W ⧸ W₀) :=
    X.liftQ ((W₀.mkQ.restrictScalars F).comp φ) hkerφ
  refine ext_rk fun U ↦ ?_
  let V : Submodule F E := U.comap X.mkQ
  have hUV : V.map X.mkQ = U := Submodule.map_comap_eq_of_surjective X.mkQ_surjective U
  have hXV : X ≤ V := fun x hx ↦ by
    change X.mkQ x ∈ U
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero X).mpr hx]
    exact U.zero_mem
  have hW₀S : W₀ ≤ Submodule.span K (φ '' (V : Set E)) :=
    Submodule.span_mono (Set.image_mono hXV)
  have himg : φbar '' (U : Set (E ⧸ X)) = W₀.mkQ '' (φ '' (V : Set E)) := by
    rw [← hUV, Submodule.map_coe, Set.image_image, Set.image_image]
    ext q
    simp only [Set.mem_image, SetLike.mem_coe, φbar, Submodule.liftQ_apply, LinearMap.comp_apply,
      LinearMap.coe_restrictScalars, Submodule.mkQ_apply]
  let S : Submodule K W := Submodule.span K (φ '' (V : Set E))
  have _ : FiniteDimensional K S := finiteDimensional_span_image φ V
  let f : S →ₗ[K] (W ⧸ W₀) := W₀.mkQ.comp S.subtype
  have hrange : LinearMap.range f = S.map W₀.mkQ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hker : (LinearMap.ker f).map S.subtype = W₀ := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, Submodule.map_comap_subtype, inf_eq_right.mpr hW₀S]
  have hdim_ker : Module.finrank K (LinearMap.ker f) = Module.finrank K W₀ := by
    exact (Submodule.equivMapOfInjective S.subtype S.injective_subtype
      (LinearMap.ker f)).finrank_eq.trans
      (congrArg (fun T : Submodule K W ↦ Module.finrank K T) hker)
  have hdim := f.finrank_range_add_finrank_ker
  rw [hrange, hdim_ker, LinearMap.map_span, ← himg] at hdim
  have hcon := (ofLinearMap K φ).contract_rk_add_rk X U
  change ((ofLinearMap K φ).contract X).rk U + Module.finrank K W₀ = Module.finrank K S at hcon
  change ((ofLinearMap K φ).contract X).rk U = (ofLinearMap K φbar).rk U
  rw [ofLinearMap_rk_apply]
  omega

/-- Minor permanence: every restriction of a representable $q$-matroid over `K` is representable
over `K`. -/
theorem IsRepresentable.restrict {M : QMatroid F E} (hM : M.IsRepresentable K)
    (X : Submodule F E) : (M.restrict X).IsRepresentable K := by
  obtain ⟨k, φ, rfl⟩ := hM.exists_ofLinearMap
  rw [ofLinearMap_restrict]
  exact isRepresentable_ofLinearMap _

/-- Minor permanence: every contraction of a representable $q$-matroid over `K` is representable
over `K`. -/
theorem IsRepresentable.contract {M : QMatroid F E} (hM : M.IsRepresentable K)
    (X : Submodule F E) : (M.contract X).IsRepresentable K := by
  obtain ⟨k, φ, rfl⟩ := hM.exists_ofLinearMap
  rw [ofLinearMap_contract]
  exact isRepresentable_ofLinearMap _

end Minors

/-! ### 5. Product and Block-Diagonal Representations -/

section ProductRepr

section SpanProd

variable {F K E₁ E₂ W₁ W₂ : Type*} [Field F] [Field K]
  [AddCommGroup E₁] [Module F E₁] [AddCommGroup E₂] [Module F E₂]
  [AddCommGroup W₁] [Module K W₁] [Module F W₁]
  [AddCommGroup W₂] [Module K W₂] [Module F W₂]

private lemma span_prodMap_image_prod (φ₁ : E₁ →ₗ[F] W₁) (φ₂ : E₂ →ₗ[F] W₂)
    (V₁ : Submodule F E₁) (V₂ : Submodule F E₂) :
    Submodule.span K ((φ₁.prodMap φ₂) '' ((V₁.prod V₂ : Submodule F (E₁ × E₂)) : Set (E₁ × E₂))) =
      (Submodule.span K (φ₁ '' (V₁ : Set E₁))).prod
        (Submodule.span K (φ₂ '' (V₂ : Set E₂))) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, rfl⟩
    exact ⟨Submodule.subset_span ⟨x₁, hx₁, rfl⟩, Submodule.subset_span ⟨x₂, hx₂, rfl⟩⟩
  · rintro ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩
    have h₁ : (y₁, (0 : W₂)) ∈ Submodule.span K
        ((φ₁.prodMap φ₂) '' ((V₁.prod V₂ : Submodule F (E₁ × E₂)) : Set (E₁ × E₂))) := by
      have hle : Submodule.span K (φ₁ '' (V₁ : Set E₁)) ≤
          (Submodule.span K
            ((φ₁.prodMap φ₂) '' ((V₁.prod V₂ : Submodule F (E₁ × E₂)) : Set (E₁ × E₂)))).comap
            (LinearMap.inl K W₁ W₂) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨v₁, hv₁, rfl⟩
        exact Submodule.subset_span ⟨(v₁, 0), ⟨hv₁, V₂.zero_mem⟩, by simp⟩
      exact hle hy₁
    have h₂ : ((0 : W₁), y₂) ∈ Submodule.span K
        ((φ₁.prodMap φ₂) '' ((V₁.prod V₂ : Submodule F (E₁ × E₂)) : Set (E₁ × E₂))) := by
      have hle : Submodule.span K (φ₂ '' (V₂ : Set E₂)) ≤
          (Submodule.span K
            ((φ₁.prodMap φ₂) '' ((V₁.prod V₂ : Submodule F (E₁ × E₂)) : Set (E₁ × E₂)))).comap
            (LinearMap.inr K W₁ W₂) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨v₂, hv₂, rfl⟩
        exact Submodule.subset_span ⟨(0, v₂), ⟨V₁.zero_mem, hv₂⟩, by simp⟩
      exact hle hy₂
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using Submodule.add_mem _ h₁ h₂

end SpanProd

variable {F K E₁ E₂ W₁ W₂ : Type*} [Field F] [Field K] [Algebra F K]
  [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
  [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
  [AddCommGroup W₁] [Module K W₁] [Module F W₁] [IsScalarTower F K W₁]
  [AddCommGroup W₂] [Module K W₂] [Module F W₂] [IsScalarTower F K W₂]

/-- Rank of a product subspace under a product linear map `φ₁.prodMap φ₂`. -/
theorem ofLinearMap_prodMap_rk_prod (φ₁ : E₁ →ₗ[F] W₁) (φ₂ : E₂ →ₗ[F] W₂)
    (V₁ : Submodule F E₁) (V₂ : Submodule F E₂) :
    (ofLinearMap K (φ₁.prodMap φ₂)).rk (V₁.prod V₂) =
      (ofLinearMap K φ₁).rk V₁ + (ofLinearMap K φ₂).rk V₂ := by
  have _ : FiniteDimensional K (Submodule.span K (φ₁ '' (V₁ : Set E₁))) :=
    finiteDimensional_span_image φ₁ V₁
  have _ : FiniteDimensional K (Submodule.span K (φ₂ '' (V₂ : Set E₂))) :=
    finiteDimensional_span_image φ₂ V₂
  rw [ofLinearMap_rk_apply, ofLinearMap_rk_apply, ofLinearMap_rk_apply, span_prodMap_image_prod,
    ((Submodule.span K (φ₁ '' (V₁ : Set E₁))).prodEquiv
      (Submodule.span K (φ₂ '' (V₂ : Set E₂)))).finrank_eq,
    Module.finrank_prod]

/-- The product of two flats is a flat of the product linear-map representation `φ₁.prodMap φ₂`. -/
theorem ofLinearMap_prodMap_isFlat_prod (φ₁ : E₁ →ₗ[F] W₁) (φ₂ : E₂ →ₗ[F] W₂)
    {F₁ : Submodule F E₁} {F₂ : Submodule F E₂}
    (hF₁ : (ofLinearMap K φ₁).IsFlat F₁) (hF₂ : (ofLinearMap K φ₂).IsFlat F₂) :
    (ofLinearMap K (φ₁.prodMap φ₂)).IsFlat (F₁.prod F₂) := by
  rintro ⟨x₁, x₂⟩ hx
  let S := Submodule.span K
    ((φ₁.prodMap φ₂) '' ((F₁.prod F₂ : Submodule F (E₁ × E₂)) : Set (E₁ × E₂)))
  let T := Submodule.span K
    ((φ₁.prodMap φ₂) '' (((F₁.prod F₂) ⊔ F ∙ (x₁, x₂) : Submodule F (E₁ × E₂)) : Set (E₁ × E₂)))
  have _ : FiniteDimensional K T := finiteDimensional_span_image (φ₁.prodMap φ₂) _
  have hST : S ≤ T :=
    Submodule.span_mono (Set.image_mono (le_sup_left : F₁.prod F₂ ≤ F₁.prod F₂ ⊔ F ∙ (x₁, x₂)))
  have hmemT : (φ₁ x₁, φ₂ x₂) ∈ T :=
    Submodule.subset_span
      ⟨(x₁, x₂), Submodule.mem_sup_right (Submodule.mem_span_singleton_self _), rfl⟩
  have hnotS : (φ₁ x₁, φ₂ x₂) ∉ S := by
    dsimp only [S]
    rw [span_prodMap_image_prod, Submodule.mem_prod]
    by_cases hx₁ : x₁ ∈ F₁
    · have hx₂ : x₂ ∉ F₂ := fun h2 ↦ hx ⟨hx₁, h2⟩
      intro ⟨_, hmem₂⟩
      have hlt := hF₂ x₂ hx₂
      rw [ofLinearMap_rk_apply, ofLinearMap_rk_apply, span_image_sup_aux] at hlt
      have hle : Submodule.span K (φ₂ '' (F ∙ x₂ : Set E₂)) ≤
          Submodule.span K (φ₂ '' (F₂ : Set E₂)) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨y, hy, rfl⟩
        rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
        rw [LinearMap.map_smul, ← algebraMap_smul K]
        exact Submodule.smul_mem _ _ hmem₂
      rw [sup_eq_left.mpr hle] at hlt
      exact Nat.lt_irrefl _ hlt
    · intro ⟨hmem₁, _⟩
      have hlt := hF₁ x₁ hx₁
      rw [ofLinearMap_rk_apply, ofLinearMap_rk_apply, span_image_sup_aux] at hlt
      have hle : Submodule.span K (φ₁ '' (F ∙ x₁ : Set E₁)) ≤
          Submodule.span K (φ₁ '' (F₁ : Set E₁)) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨y, hy, rfl⟩
        rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
        rw [LinearMap.map_smul, ← algebraMap_smul K]
        exact Submodule.smul_mem _ _ hmem₁
      rw [sup_eq_left.mpr hle] at hlt
      exact Nat.lt_irrefl _ hlt
  exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge hST fun hTS ↦ hnotS (hTS hmemT))

private lemma isOpen_rk_eq_of_finrank_add_one_eq {E : Type*} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] {M : QMatroid F E} {O D : Submodule F E}
    (hO : M.IsOpen O) (hDO : D ≤ O) (hdim : Module.finrank F D + 1 = Module.finrank F O) :
    M.rk D = M.rk O := by
  have hO_sup := (M.isOpen_iff_sSup_circuits O).mp hO
  have hex : ∃ C, M.IsCircuit C ∧ C ≤ O ∧ ¬ C ≤ D := by
    by_contra hnone
    push Not at hnone
    have hOD : O ≤ D := by
      rw [hO_sup]
      exact sSup_le fun C hC ↦ hnone C hC.1 hC.2
    have := Submodule.finrank_mono hOD
    omega
  obtain ⟨C, hC, hCO, hCD⟩ := hex
  have hinf_lt : C ⊓ D < C := lt_of_le_of_ne inf_le_left fun heq ↦
    hCD (heq ▸ inf_le_right)
  have hinf_ind : M.IsIndep (C ⊓ D) := hC.2 (C ⊓ D) hinf_lt
  have hCD_sup : D ⊔ C = O := by
    have hlt : D < D ⊔ C := lt_of_le_of_ne le_sup_left fun heq ↦
      hCD (le_sup_right.trans_eq heq.symm)
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt
    have h2 := Submodule.finrank_mono (sup_le hDO hCO)
    exact Submodule.eq_of_le_of_finrank_eq (sup_le hDO hCO) (by omega)
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq D C
  rw [hCD_sup, inf_comm] at hmod
  have hC_dep := (M.isDep_iff_rk_lt_finrank C).mp hC.1
  have hinf_rk : M.rk (C ⊓ D) = Module.finrank F ↥(C ⊓ D) := hinf_ind.rk_eq_finrank
  have hsub := M.rk_submodular D C
  rw [hCD_sup, inf_comm] at hsub
  have hle := M.rk_mono hDO
  omega

private lemma rk_codim_one_prod_of_prod_rk
    {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂} {N : QMatroid F (E₁ × E₂)}
    (hprod : ∀ V₁ V₂, N.rk (V₁.prod V₂) = M₁.rk V₁ + M₂.rk V₂)
    {O₁ : Submodule F E₁} {O₂ : Submodule F E₂}
    (hO₁ : ∀ W ≤ O₁, Module.finrank F W + 1 = Module.finrank F O₁ → M₁.rk W = M₁.rk O₁)
    (hO₂ : ∀ W ≤ O₂, Module.finrank F W + 1 = Module.finrank F O₂ → M₂.rk W = M₂.rk O₂)
    {D : Submodule F (E₁ × E₂)} (hDO : D ≤ O₁.prod O₂)
    (hdim : Module.finrank F D + 1 = Module.finrank F ↥(O₁.prod O₂)) :
    N.rk D = N.rk (O₁.prod O₂) := by
  let D₁ : Submodule F E₁ := (D ⊓ (O₁.prod (⊥ : Submodule F E₂))).comap (LinearMap.inl F E₁ E₂)
  let D₂ : Submodule F E₂ := (D ⊓ ((⊥ : Submodule F E₁).prod O₂)).comap (LinearMap.inr F E₁ E₂)
  have hD₁_le : D₁ ≤ O₁ := fun x hx ↦ (hx.2).1
  have hD₂_le : D₂ ≤ O₂ := fun y hy ↦ (hy.2).2
  have hD₁_prod : D₁.prod (⊥ : Submodule F E₂) = D ⊓ (O₁.prod (⊥ : Submodule F E₂)) := by
    ext ⟨x₁, x₂⟩
    simp only [Submodule.mem_prod, Submodule.mem_comap, LinearMap.inl_apply, Submodule.mem_inf,
      Submodule.mem_bot, D₁]
    exact ⟨by rintro ⟨⟨hxD, hxO₁, _⟩, rfl⟩; exact ⟨hxD, hxO₁, by simp⟩,
      by rintro ⟨hxD, hxO₁, rfl⟩; exact ⟨⟨hxD, hxO₁, by simp⟩, rfl⟩⟩
  have hD₂_prod : (⊥ : Submodule F E₁).prod D₂ = D ⊓ ((⊥ : Submodule F E₁).prod O₂) := by
    ext ⟨x₁, x₂⟩
    simp only [Submodule.mem_prod, Submodule.mem_bot, Submodule.mem_comap, LinearMap.inr_apply,
      Submodule.mem_inf, D₂]
    exact ⟨by rintro ⟨rfl, hxD, _, hxO₂⟩; exact ⟨hxD, by simp, hxO₂⟩,
      by rintro ⟨hxD, rfl, hxO₂⟩; exact ⟨rfl, hxD, by simp, hxO₂⟩⟩
  have hprod_le_D : D₁.prod D₂ ≤ D := by
    rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
    have hm₁ : (x₁, (0 : E₂)) ∈ D := by
      have hm : (x₁, (0 : E₂)) ∈ D₁.prod (⊥ : Submodule F E₂) := ⟨hx₁, rfl⟩
      rw [hD₁_prod] at hm; exact hm.1
    have hm₂ : ((0 : E₁), x₂) ∈ D := by
      have hm : ((0 : E₁), x₂) ∈ (⊥ : Submodule F E₁).prod D₂ := ⟨rfl, hx₂⟩
      rw [hD₂_prod] at hm; exact hm.1
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using D.add_mem hm₁ hm₂
  have hdim_O : Module.finrank F ↥(O₁.prod O₂) = Module.finrank F O₁ + Module.finrank F O₂ := by
    rw [(O₁.prodEquiv O₂).finrank_eq, Module.finrank_prod]
  let f₂ : D →ₗ[F] E₂ := (LinearMap.snd F E₁ E₂).comp D.subtype
  have hker₂ : (LinearMap.ker f₂).map D.subtype = D₁.prod (⊥ : Submodule F E₂) := by
    rw [hD₁_prod]
    ext ⟨x₁, x₂⟩
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearMap.snd_apply, Subtype.exists, exists_and_left, exists_prop, exists_eq_right_right,
      Submodule.mem_inf, Submodule.mem_prod, Submodule.mem_bot, f₂]
    exact ⟨fun ⟨hx, hxD⟩ ↦ ⟨hxD, (hDO hxD).1, hx⟩, fun ⟨hxD, _, hx⟩ ↦ ⟨hx, hxD⟩⟩
  have hdim_ker₂ : Module.finrank F (LinearMap.ker f₂) = Module.finrank F D₁ := by
    have heq₁ : Module.finrank F (LinearMap.ker f₂) =
        Module.finrank F ↥(D₁.prod (⊥ : Submodule F E₂)) :=
      (Submodule.equivMapOfInjective D.subtype D.injective_subtype
        (LinearMap.ker f₂)).finrank_eq.trans
        (congrArg (fun T : Submodule F (E₁ × E₂) ↦ Module.finrank F T) hker₂)
    rw [heq₁, (D₁.prodEquiv (⊥ : Submodule F E₂)).finrank_eq, Module.finrank_prod, finrank_bot,
      add_zero]
  have hrange₂ : LinearMap.range f₂ ≤ O₂ := by
    rintro _ ⟨⟨x, hxD⟩, rfl⟩
    exact (hDO hxD).2
  have hrk₂ := f₂.finrank_range_add_finrank_ker
  rw [hdim_ker₂] at hrk₂
  have hle_r₂ := Submodule.finrank_mono hrange₂
  let f₁ : D →ₗ[F] E₁ := (LinearMap.fst F E₁ E₂).comp D.subtype
  have hker₁ : (LinearMap.ker f₁).map D.subtype = (⊥ : Submodule F E₁).prod D₂ := by
    rw [hD₂_prod]
    ext ⟨x₁, x₂⟩
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearMap.fst_apply, Subtype.exists, exists_and_left, exists_prop, exists_eq_right_right,
      Submodule.mem_inf, Submodule.mem_prod, Submodule.mem_bot, f₁]
    exact ⟨fun ⟨hx, hxD⟩ ↦ ⟨hxD, hx, (hDO hxD).2⟩, fun ⟨hxD, hx, _⟩ ↦ ⟨hx, hxD⟩⟩
  have hdim_ker₁ : Module.finrank F (LinearMap.ker f₁) = Module.finrank F D₂ := by
    have heq₁ : Module.finrank F (LinearMap.ker f₁) =
        Module.finrank F ↥((⊥ : Submodule F E₁).prod D₂) :=
      (Submodule.equivMapOfInjective D.subtype D.injective_subtype
        (LinearMap.ker f₁)).finrank_eq.trans
        (congrArg (fun T : Submodule F (E₁ × E₂) ↦ Module.finrank F T) hker₁)
    rw [heq₁, ((⊥ : Submodule F E₁).prodEquiv D₂).finrank_eq, Module.finrank_prod, finrank_bot,
      zero_add]
  have hrange₁ : LinearMap.range f₁ ≤ O₁ := by
    rintro _ ⟨⟨x, hxD⟩, rfl⟩
    exact (hDO hxD).1
  have hrk₁ := f₁.finrank_range_add_finrank_ker
  rw [hdim_ker₁] at hrk₁
  have hle_r₁ := Submodule.finrank_mono hrange₁
  have hD₁_dim_le := Submodule.finrank_mono hD₁_le
  have hD₂_dim_le := Submodule.finrank_mono hD₂_le
  by_cases h1 : Module.finrank F D₁ = Module.finrank F O₁
  · have hD₁_eq : D₁ = O₁ := Submodule.eq_of_le_of_finrank_eq hD₁_le h1
    have hD_eq : D = O₁.prod D₂ := by
      refine le_antisymm (fun ⟨x₁, x₂⟩ hxD ↦ ⟨(hDO hxD).1, ?_⟩) (hD₁_eq ▸ hprod_le_D)
      have hx₁ : (x₁, (0 : E₂)) ∈ D := by
        have hm : x₁ ∈ D₁ := hD₁_eq.symm ▸ (hDO hxD).1
        exact hm.1
      have h02 : ((0 : E₁), x₂) ∈ D := by
        simpa only [Prod.mk_sub_mk, sub_self, sub_zero] using D.sub_mem hxD hx₁
      exact ⟨h02, rfl, (hDO hxD).2⟩
    have hdim_prod : Module.finrank F D = Module.finrank F O₁ + Module.finrank F D₂ := by
      rw [hD_eq, (O₁.prodEquiv D₂).finrank_eq, Module.finrank_prod]
    have h2 : Module.finrank F D₂ + 1 = Module.finrank F O₂ := by omega
    rw [hD_eq, hprod, hprod, hO₂ D₂ hD₂_le h2]
  · by_cases h2 : Module.finrank F D₂ = Module.finrank F O₂
    · have hD₂_eq : D₂ = O₂ := Submodule.eq_of_le_of_finrank_eq hD₂_le h2
      have hD_eq : D = D₁.prod O₂ := by
        refine le_antisymm (fun ⟨x₁, x₂⟩ hxD ↦ ⟨?_, (hDO hxD).2⟩) (hD₂_eq ▸ hprod_le_D)
        have hx₂ : ((0 : E₁), x₂) ∈ D := by
          have hm : x₂ ∈ D₂ := hD₂_eq.symm ▸ (hDO hxD).2
          exact hm.1
        have h10 : (x₁, (0 : E₂)) ∈ D := by
          simpa only [Prod.mk_sub_mk, sub_zero, sub_self] using D.sub_mem hxD hx₂
        exact ⟨h10, (hDO hxD).1, rfl⟩
      have hdim_prod : Module.finrank F D = Module.finrank F D₁ + Module.finrank F O₂ := by
        rw [hD_eq, (D₁.prodEquiv O₂).finrank_eq, Module.finrank_prod]
      have h1' : Module.finrank F D₁ + 1 = Module.finrank F O₁ := by omega
      rw [hD_eq, hprod, hprod, hO₁ D₁ hD₁_le h1']
    · have h1' : Module.finrank F D₁ + 1 = Module.finrank F O₁ := by omega
      have h2' : Module.finrank F D₂ + 1 = Module.finrank F O₂ := by omega
      have hlo := N.rk_mono hprod_le_D
      have hhi := N.rk_mono hDO
      rw [hprod, hO₁ D₁ hD₁_le h1', hO₂ D₂ hD₂_le h2', ← hprod] at hlo
      exact le_antisymm hhi hlo

/-- Codimension-1 rank invariance for products of open spaces under `φ₁.prodMap φ₂`. -/
theorem ofLinearMap_prodMap_rk_codim_one_of_isOpen (φ₁ : E₁ →ₗ[F] W₁) (φ₂ : E₂ →ₗ[F] W₂)
    {O₁ : Submodule F E₁} {O₂ : Submodule F E₂}
    (hO₁ : (ofLinearMap K φ₁).IsOpen O₁) (hO₂ : (ofLinearMap K φ₂).IsOpen O₂)
    {D : Submodule F (E₁ × E₂)} (hDO : D ≤ O₁.prod O₂)
    (hdim : Module.finrank F D + 1 = Module.finrank F ↥(O₁.prod O₂)) :
    (ofLinearMap K (φ₁.prodMap φ₂)).rk D =
      (ofLinearMap K (φ₁.prodMap φ₂)).rk (O₁.prod O₂) :=
  rk_codim_one_prod_of_prod_rk
    (ofLinearMap_prodMap_rk_prod (K := K) φ₁ φ₂)
    (fun _ hW hWdim ↦ isOpen_rk_eq_of_finrank_add_one_eq hO₁ hW hWdim)
    (fun _ hW hWdim ↦ isOpen_rk_eq_of_finrank_add_one_eq hO₂ hW hWdim)
    hDO hdim

variable (F) {a₁ a₂ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]

/-- A block-diagonal matrix representation `ofMatrix F (Matrix.fromBlocks G₁ 0 0 G₂)` on
`n₁ ⊕ n₂ → F` equals the pullback along `LinearEquiv.sumArrowLequivProdArrow` of the product-map
representation `ofLinearMap K ((matrixToLinearMap F G₁).prodMap (matrixToLinearMap F G₂))`. -/
theorem ofMatrix_fromBlocks_eq_comap (G₁ : Matrix a₁ n₁ K) (G₂ : Matrix a₂ n₂ K) :
    ofMatrix F (Matrix.fromBlocks G₁ 0 0 G₂) =
      (ofLinearMap K ((matrixToLinearMap F G₁).prodMap (matrixToLinearMap F G₂))).comap
        (LinearEquiv.sumArrowLequivProdArrow n₁ n₂ F F) := by
  let eCod := LinearEquiv.sumArrowLequivProdArrow a₁ a₂ K K
  rw [ofMatrix_def, ofLinearMap_comp_linearEquiv,
    ← ofLinearMap_postcomp_linearEquiv (matrixToLinearMap F (Matrix.fromBlocks G₁ 0 0 G₂)) eCod]
  congr 1
  apply LinearMap.ext
  intro x
  ext i
  · simp [eCod, matrixToLinearMap_apply, Matrix.mulVec, dotProduct]
  · simp [eCod, matrixToLinearMap_apply, Matrix.mulVec, dotProduct]

/-- Bundled linear equivalence between `ofMatrix F (Matrix.fromBlocks G₁ 0 0 G₂)` and
`ofLinearMap K ((matrixToLinearMap F G₁).prodMap (matrixToLinearMap F G₂))` via
`LinearEquiv.sumArrowLequivProdArrow`. -/
noncomputable def ofMatrixFromBlocksEquiv (G₁ : Matrix a₁ n₁ K) (G₂ : Matrix a₂ n₂ K) :
    (ofMatrix F (Matrix.fromBlocks G₁ 0 0 G₂)).Equiv
      (ofLinearMap K ((matrixToLinearMap F G₁).prodMap (matrixToLinearMap F G₂))) where
  toLinearEquiv := LinearEquiv.sumArrowLequivProdArrow n₁ n₂ F F
  map_rk' V := by
    have h := congrArg (fun M : QMatroid F (n₁ ⊕ n₂ → F) ↦ M.rk V)
      (ofMatrix_fromBlocks_eq_comap F G₁ G₂)
    simpa [comap_rk_apply] using h.symm

/-- The underlying linear equivalence of `ofMatrixFromBlocksEquiv` is
`LinearEquiv.sumArrowLequivProdArrow n₁ n₂ F F`. -/
@[simp] theorem ofMatrixFromBlocksEquiv_toLinearEquiv (G₁ : Matrix a₁ n₁ K)
    (G₂ : Matrix a₂ n₂ K) :
    (ofMatrixFromBlocksEquiv F G₁ G₂).toLinearEquiv =
      LinearEquiv.sumArrowLequivProdArrow n₁ n₂ F F := rfl

/-- Block-diagonal matrix representation equivalence:
`ofMatrix F (Matrix.fromBlocks G₁ 0 0 G₂)` is linearly equivalent to
`ofLinearMap K ((matrixToLinearMap F G₁).prodMap (matrixToLinearMap F G₂))`. -/
theorem ofMatrix_fromBlocks_equiv_prodMap (G₁ : Matrix a₁ n₁ K) (G₂ : Matrix a₂ n₂ K) :
    (ofMatrix F (Matrix.fromBlocks G₁ 0 0 G₂)).IsEquiv
      (ofLinearMap K ((matrixToLinearMap F G₁).prodMap (matrixToLinearMap F G₂))) :=
  ⟨ofMatrixFromBlocksEquiv F G₁ G₂⟩

end ProductRepr

/-! ### 6. Concrete Witness over `ZMod 2` -/

section Witnesses

private noncomputable def zmodTwoWitnessMatrix : Matrix (Fin 2) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j ↦ if i.val = j.val then 1 else 0

private lemma zmod_two_rows_linearIndependent :
    LinearIndependent (ZMod 2) zmodTwoWitnessMatrix.row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  simp only [Fin.sum_univ_two, Fin.isValue, Pi.zero_apply] at h0 h1
  fin_cases i
  · simpa [zmodTwoWitnessMatrix] using h0
  · simpa [zmodTwoWitnessMatrix] using h1

/-- Concrete witness over `ZMod 2`: the `2 × 3` matrix `[1 0 0; 0 1 0]` represents a
$q$-matroid of ambient rank `2` on `Fin 3 → ZMod 2`. -/
theorem zmod_two_witness_rank :
    (ofMatrix (ZMod 2)
      (Matrix.of fun (i : Fin 2) (j : Fin 3) ↦ if i.val = j.val then (1 : ZMod 2) else 0)).rank =
      2 := by
  change (ofMatrix (ZMod 2) zmodTwoWitnessMatrix).rank = 2
  rw [ofMatrix_rank, zmod_two_rows_linearIndependent.rank_matrix, Fintype.card_fin]

/-- Concrete witness over `ZMod 2`: the line `span {![0, 0, 1]}` is a loop space of rank `0` in
the $q$-matroid represented by `[1 0 0; 0 1 0]`. -/
theorem zmod_two_witness_rk_loop :
    (ofMatrix (ZMod 2)
      (Matrix.of fun (i : Fin 2) (j : Fin 3) ↦ if i.val = j.val then (1 : ZMod 2) else 0)).rk
      ((ZMod 2) ∙ (![0, 0, 1] : Fin 3 → ZMod 2)) = 0 := by
  let G := Matrix.of fun (i : Fin 2) (j : Fin 3) ↦ if i.val = j.val then (1 : ZMod 2) else 0
  have hzero : matrixToLinearMap (ZMod 2) G ![0, 0, 1] = 0 := by
    ext i
    fin_cases i <;> simp [G, matrixToLinearMap_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hspan : Submodule.span (ZMod 2)
      (matrixToLinearMap (ZMod 2) G '' (((ZMod 2) ∙ (![0, 0, 1] : Fin 3 → ZMod 2)) :
        Set (Fin 3 → ZMod 2))) = ⊥ := by
    refine eq_bot_iff.mpr (Submodule.span_le.mpr ?_)
    rintro _ ⟨v, hv, rfl⟩
    rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
    rw [LinearMap.map_smul, hzero, smul_zero]
    exact (Submodule.mem_bot (ZMod 2)).mpr rfl
  rw [ofMatrix_rk_apply, hspan, finrank_bot]

/-- Concrete non-independence witness over `ZMod 2`: the loop line `span {![0, 0, 1]}` is not
independent in the $q$-matroid represented by `[1 0 0; 0 1 0]`. -/
theorem zmod_two_witness_not_isIndep_loop :
    ¬ (ofMatrix (ZMod 2)
      (Matrix.of fun (i : Fin 2) (j : Fin 3) ↦ if i.val = j.val then (1 : ZMod 2) else 0)).IsIndep
      ((ZMod 2) ∙ (![0, 0, 1] : Fin 3 → ZMod 2)) := by
  rw [isIndep_def, zmod_two_witness_rk_loop,
    finrank_span_singleton (fun h ↦ by have h2 := congrFun h 2; simp at h2)]
  decide

/-- Concrete witness over `ZMod 2`: the line `span {![1, 0, 0]}` has rank `1` in the $q$-matroid
represented by `[1 0 0; 0 1 0]`. -/
theorem zmod_two_witness_rk_e1 :
    (ofMatrix (ZMod 2)
      (Matrix.of fun (i : Fin 2) (j : Fin 3) ↦ if i.val = j.val then (1 : ZMod 2) else 0)).rk
      ((ZMod 2) ∙ (![1, 0, 0] : Fin 3 → ZMod 2)) = 1 := by
  let G := Matrix.of fun (i : Fin 2) (j : Fin 3) ↦ if i.val = j.val then (1 : ZMod 2) else 0
  have he1 : matrixToLinearMap (ZMod 2) G ![1, 0, 0] = ![1, 0] := by
    ext i
    fin_cases i <;> simp [G, matrixToLinearMap_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hspan : Submodule.span (ZMod 2)
      (matrixToLinearMap (ZMod 2) G '' (((ZMod 2) ∙ (![1, 0, 0] : Fin 3 → ZMod 2)) :
        Set (Fin 3 → ZMod 2))) = (ZMod 2) ∙ (![1, 0] : Fin 2 → ZMod 2) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨v, hv, rfl⟩
      rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
      rw [LinearMap.map_smul, he1]
      exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
    · rintro _ rfl
      exact Submodule.subset_span ⟨![1, 0, 0], Submodule.mem_span_singleton_self _, he1⟩
  rw [ofMatrix_rk_apply, hspan]
  exact finrank_span_singleton (fun h ↦ by have h0 := congrFun h 0; simp at h0)

end Witnesses

end QMatroid
