module

public import PaperLib.Combinatorics.QMatroid.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import TauCeti.LinearAlgebra.Matrix.Dual.Basic
import TauCeti.LinearAlgebra.Matrix.Dual.RowRank

/-!
# Duality of Q-Matroids

This module develops duality theory for $q$-matroids on a finite-dimensional vector space `E` over
a field `F` equipped with a non-degenerate symmetric bilinear form `B : LinearMap.BilinForm F E`.
It establishes the existence of such a form in every characteristic (including characteristic `2`),
the dual $q$-matroid `QMatroid.dual`, biduality, independence of the bilinear form up to linear
equivalence, duality of uniform/trivial/free $q$-matroids and of restriction/contraction minors,
duality of bases, circuits, hyperplanes, open spaces, flats, and dual closure, together with
concrete positive and negative witnesses over `ZMod 2`.

## Main declarations

- `LinearMap.BilinForm.orthogonal_sup`, `LinearMap.BilinForm.orthogonal_sSup`,
  `LinearMap.BilinForm.orthogonal_sInf`, `LinearMap.BilinForm.orthogonal_le_orthogonal_iff`,
  `LinearMap.BilinForm.orthogonal_eq_orthogonal_iff`: orthogonal-complement lattice identities.
- `QMatroid.stdDotBilinForm`, `QMatroid.stdDotBilinForm_def`, `QMatroid.stdDotBilinForm_apply`,
  `QMatroid.stdDotBilinForm_nondegenerate`, `QMatroid.stdDotBilinForm_isSymm`,
  `QMatroid.exists_nondegenerate_isSymm_bilinForm`: canonical coordinate dot-product form and
  characteristic-free existence of non-degenerate symmetric bilinear forms.
- `QMatroid.dual`, `QMatroid.dual_def`, `QMatroid.dual_rk_apply`,
  `QMatroid.rank_le_finrank_add_rk_orthogonal`, `QMatroid.dual_rk_add_rank`,
  `QMatroid.dual_rank`, `QMatroid.dual_rank_add_rank`, `QMatroid.dual_dual`.
- `QMatroid.dualEquivDual`, `QMatroid.dual_isEquiv_dual`, `QMatroid.Equiv.dual`,
  `QMatroid.IsEquiv.dual`: equivalence independence of the chosen bilinear form and functoriality
  of duality under linear equivalence.
- `QMatroid.uniform_dual`, `QMatroid.trivial_dual`, `QMatroid.free_dual`,
  `QMatroid.restrictDualEquivDualContract`, `QMatroid.restrictDual_isEquiv_dualContract`,
  `QMatroid.contractDualEquivDualRestrict`, `QMatroid.contractDual_isEquiv_dualRestrict`.
- `QMatroid.isBasis_top_iff_dual_orthogonal`, `QMatroid.dual_isBasis_top_iff`,
  `QMatroid.isCircuit_iff_dual_isHyperplane`, `QMatroid.dual_isHyperplane_iff_isCircuit`,
  `QMatroid.isHyperplane_iff_dual_isCircuit`, `QMatroid.dual_closure_orthogonal_eq_sInf`,
  `QMatroid.dual_closure_orthogonal_eq_orthogonal_sSup`, `QMatroid.isOpen_iff_dual_isFlat`,
  `QMatroid.dual_isFlat_iff_isOpen`, `QMatroid.isFlat_iff_dual_isOpen`.

## References

* Heide Gluesing-Luerssen, Benjamin Jany, *Decompositions of q-Matroids Using Cyclic Flats*,
  arXiv:2302.02260 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Orthogonal-Complement Lattice Identities -/

namespace LinearMap.BilinForm

section OrthogonalLattice

variable {F E : Type*} [CommSemiring F] [AddCommMonoid E] [Module F E]

/-- The orthogonal complement of a join equals the meet of the orthogonal complements. -/
theorem orthogonal_sup (B : LinearMap.BilinForm F E) (V W : Submodule F E) :
    B.orthogonal (V ⊔ W) = B.orthogonal V ⊓ B.orthogonal W :=
  Submodule.orthogonalBilin_sup V W

/-- The orthogonal complement of a supremum equals the infimum of the orthogonal complements. -/
theorem orthogonal_sSup (B : LinearMap.BilinForm F E) (S : Set (Submodule F E)) :
    B.orthogonal (sSup S) = sInf (B.orthogonal '' S) := by
  refine le_antisymm (le_sInf fun _ ⟨V, hVS, hEq⟩ ↦ hEq ▸ B.orthogonal_le (le_sSup hVS)) ?_
  rw [orthogonal, Submodule.orthogonalBilin_sSup]
  exact le_iInf₂ fun V hVS ↦ sInf_le ⟨V, hVS, rfl⟩

end OrthogonalLattice

section OrthogonalLatticeField

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- For a non-degenerate symmetric bilinear form on a finite-dimensional space, taking orthogonal
complements reverses inclusion as an equivalence. -/
theorem orthogonal_le_orthogonal_iff (B : LinearMap.BilinForm F E)
    (hB : B.Nondegenerate) (hBsymm : B.IsSymm) {V W : Submodule F E} :
    B.orthogonal W ≤ B.orthogonal V ↔ V ≤ W :=
  ⟨fun h ↦ by simpa only [B.orthogonal_orthogonal hB hBsymm.isRefl] using B.orthogonal_le h,
    B.orthogonal_le⟩

/-- For a non-degenerate symmetric bilinear form on a finite-dimensional space, taking orthogonal
complements is injective on subspaces. -/
theorem orthogonal_eq_orthogonal_iff (B : LinearMap.BilinForm F E)
    (hB : B.Nondegenerate) (hBsymm : B.IsSymm) {V W : Submodule F E} :
    B.orthogonal V = B.orthogonal W ↔ V = W :=
  ⟨fun h ↦ by
    simpa only [B.orthogonal_orthogonal hB hBsymm.isRefl] using congrArg B.orthogonal h,
    congrArg B.orthogonal⟩

/-- For a non-degenerate symmetric bilinear form on a finite-dimensional space, the orthogonal
complement of an infimum equals the supremum of the orthogonal complements. -/
theorem orthogonal_sInf (B : LinearMap.BilinForm F E)
    (hB : B.Nondegenerate) (hBsymm : B.IsSymm) (S : Set (Submodule F E)) :
    B.orthogonal (sInf S) = sSup (B.orthogonal '' S) := by
  have h : B.orthogonal (sSup (B.orthogonal '' S)) = sInf S := by
    rw [B.orthogonal_sSup, Set.image_image]
    simp_rw [B.orthogonal_orthogonal hB hBsymm.isRefl]
    rw [Set.image_id']
  rw [← h, B.orthogonal_orthogonal hB hBsymm.isRefl]

end OrthogonalLatticeField

end LinearMap.BilinForm

/-! ### 2. Canonical Coordinate Dot-Product Form and Existence of NSBFs -/

namespace QMatroid

open Submodule

section StandardDotForm

/-- The canonical coordinate dot-product bilinear form `(x, y) ↦ ∑ i, x i * y i` on `ι → F`. -/
def stdDotBilinForm (F ι : Type*) [Field F] [Fintype ι] : LinearMap.BilinForm F (ι → F) :=
  dotProductBilin F F

/-- Unfolded definition of `QMatroid.stdDotBilinForm`. -/
theorem stdDotBilinForm_def (F ι : Type*) [Field F] [Fintype ι] :
    stdDotBilinForm F ι = dotProductBilin F F := rfl

/-- Pointwise evaluation of `QMatroid.stdDotBilinForm` as a coordinate sum. -/
@[simp, grind =] theorem stdDotBilinForm_apply (F ι : Type*) [Field F] [Fintype ι] (x y : ι → F) :
    stdDotBilinForm F ι x y = ∑ i, x i * y i := rfl

/-- `QMatroid.stdDotBilinForm` agrees pointwise with `dotProduct`. -/
theorem stdDotBilinForm_apply_eq_dotProduct (F ι : Type*) [Field F] [Fintype ι] (x y : ι → F) :
    stdDotBilinForm F ι x y = dotProduct x y := rfl

/-- The standard dot-product bilinear form is non-degenerate over any field `F`. -/
theorem stdDotBilinForm_nondegenerate (F ι : Type*) [Field F] [Fintype ι] :
    (stdDotBilinForm F ι).Nondegenerate :=
  (TauCeti.dotProductBilin_isPerfPair F ι).nondegenerate

/-- The standard dot-product bilinear form is symmetric over any field `F`. -/
theorem stdDotBilinForm_isSymm (F ι : Type*) [Field F] [Fintype ι] :
    (stdDotBilinForm F ι).IsSymm :=
  TauCeti.isSymm_dotProductBilin

/-- Every finite-dimensional vector space `E` over any field `F` (including characteristic `2`)
admits a non-degenerate symmetric bilinear form. -/
theorem exists_nondegenerate_isSymm_bilinForm (F E : Type*) [Field F] [AddCommGroup E]
    [Module F E] [FiniteDimensional F E] :
    ∃ B : LinearMap.BilinForm F E, B.Nondegenerate ∧ B.IsSymm := by
  let b := Module.finBasis F E
  let B : LinearMap.BilinForm F E :=
    (stdDotBilinForm F (Fin (Module.finrank F E))).congr b.equivFun.symm
  refine ⟨B, (stdDotBilinForm_nondegenerate F _).congr b.equivFun.symm,
    ⟨fun x y ↦ by simpa only [B, LinearMap.BilinForm.congr_apply] using
      (stdDotBilinForm_isSymm F _).eq _ _⟩⟩

end StandardDotForm

/-! ### 3. Dual Q-Matroid, Biduality, and Form Independence -/

section DualDef

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- Subtraction guard for the dual rank formula: `M.rank ≤ finrank F V + M.rk (B.orthogonal V)`. -/
theorem rank_le_finrank_add_rk_orthogonal (M : QMatroid F E)
    (B : LinearMap.BilinForm F E) (hB : B.Nondegenerate) (V : Submodule F E) :
    M.rank ≤ Module.finrank F V + M.rk (B.orthogonal V) := by
  have hnull := M.rk_sub_le_rk_sup_add_finrank (le_top : B.orthogonal V ≤ ⊤)
  rw [M.rk_top, finrank_top, B.finrank_orthogonal hB V] at hnull
  have hV := Submodule.finrank_le V; omega

/-- The dual $q$-matroid `M.dual B hB hBsymm` with respect to a non-degenerate symmetric bilinear
form `B`, with rank function `V ↦ finrank F V + M.rk (B.orthogonal V) - M.rank`. -/
noncomputable def dual (M : QMatroid F E) (B : LinearMap.BilinForm F E)
    (hB : B.Nondegenerate) (hBsymm : B.IsSymm) : QMatroid F E where
  rk V := Module.finrank F V + M.rk (B.orthogonal V) - M.rank
  rk_le_finrank V := by have := M.rk_le_rank (B.orthogonal V); omega
  rk_mono V W hVW := by
    dsimp only
    have hnull := M.rk_sub_le_rk_sup_add_finrank (B.orthogonal_le hVW)
    rw [B.finrank_orthogonal hB V, B.finrank_orthogonal hB W] at hnull
    have := Submodule.finrank_le V; have := Submodule.finrank_le W; omega
  rk_submodular V W := by
    have hsup := B.orthogonal_sup V W
    have hinf : B.orthogonal (V ⊓ W) = B.orthogonal V ⊔ B.orthogonal W := by
      have h := B.orthogonal_sup (B.orthogonal V) (B.orthogonal W)
      rw [B.orthogonal_orthogonal hB hBsymm.isRefl V,
        B.orthogonal_orthogonal hB hBsymm.isRefl W] at h
      rw [← h, B.orthogonal_orthogonal hB hBsymm.isRefl]
    have hsub := M.rk_submodular (B.orthogonal V) (B.orthogonal W)
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq V W
    have hg1 := M.rank_le_finrank_add_rk_orthogonal B hB (V ⊔ W)
    have hg2 := M.rank_le_finrank_add_rk_orthogonal B hB (V ⊓ W)
    have hg3 := M.rank_le_finrank_add_rk_orthogonal B hB V
    have hg4 := M.rank_le_finrank_add_rk_orthogonal B hB W
    rw [hsup] at hg1 ⊢; rw [hinf] at hg2 ⊢; omega

/-- Unfolded definition of the dual rank function `QMatroid.dual`. -/
theorem dual_def (M : QMatroid F E) (B : LinearMap.BilinForm F E)
    (hB : B.Nondegenerate) (hBsymm : B.IsSymm) (V : Submodule F E) :
    (M.dual B hB hBsymm).rk V = Module.finrank F V + M.rk (B.orthogonal V) - M.rank := rfl

/-- Rank evaluation for the dual $q$-matroid `M.dual B hB hBsymm`. -/
@[simp, grind =] theorem dual_rk_apply (M : QMatroid F E) (B : LinearMap.BilinForm F E)
    (hB : B.Nondegenerate) (hBsymm : B.IsSymm) (V : Submodule F E) :
    (M.dual B hB hBsymm).rk V = Module.finrank F V + M.rk (B.orthogonal V) - M.rank := rfl

/-- Truncation-free dual rank identity:
`(M.dual B hB hBsymm).rk V + M.rank = finrank F V + M.rk (B.orthogonal V)`. -/
theorem dual_rk_add_rank (M : QMatroid F E) (B : LinearMap.BilinForm F E)
    (hB : B.Nondegenerate) (hBsymm : B.IsSymm) (V : Submodule F E) :
    (M.dual B hB hBsymm).rk V + M.rank = Module.finrank F V + M.rk (B.orthogonal V) :=
  Nat.sub_add_cancel (M.rank_le_finrank_add_rk_orthogonal B hB V)

/-- Ambient rank of the dual $q$-matroid: `(M.dual B hB hBsymm).rank = finrank F E - M.rank`. -/
@[simp] theorem dual_rank (M : QMatroid F E) (B : LinearMap.BilinForm F E)
    (hB : B.Nondegenerate) (hBsymm : B.IsSymm) :
    (M.dual B hB hBsymm).rank = Module.finrank F E - M.rank := by
  rw [rank_def, dual_rk_apply, finrank_top, B.orthogonal_top_eq_bot hB, M.rk_bot, add_zero]

/-- Truncation-free ambient rank sum: `(M.dual B hB hBsymm).rank + M.rank = finrank F E`. -/
theorem dual_rank_add_rank (M : QMatroid F E) (B : LinearMap.BilinForm F E)
    (hB : B.Nondegenerate) (hBsymm : B.IsSymm) :
    (M.dual B hB hBsymm).rank + M.rank = Module.finrank F E := by
  rw [dual_rank]; exact Nat.sub_add_cancel M.rank_le_finrank

/-- Biduality: taking the dual twice with respect to the same non-degenerate symmetric bilinear
form recovers `M` identically. -/
@[simp] theorem dual_dual (M : QMatroid F E) (B : LinearMap.BilinForm F E)
    (hB : B.Nondegenerate) (hBsymm : B.IsSymm) :
    (M.dual B hB hBsymm).dual B hB hBsymm = M := by
  refine ext_rk fun V ↦ ?_
  have h1 := (M.dual B hB hBsymm).dual_rk_add_rank B hB hBsymm V
  have h2 := M.dual_rk_add_rank B hB hBsymm (B.orthogonal V)
  have h3 := M.dual_rank_add_rank B hB hBsymm
  have h4 := B.finrank_orthogonal hB V; have h5 := Submodule.finrank_le V
  rw [B.orthogonal_orthogonal hB hBsymm.isRefl] at h2; omega

/-- Bundled linear equivalence between the duals of `M` with respect to two non-degenerate
symmetric bilinear forms `B₁` and `B₂`, induced by `(B₁.toDual hB₁).trans (B₂.toDual hB₂).symm`. -/
noncomputable def dualEquivDual (M : QMatroid F E)
    (B₁ : LinearMap.BilinForm F E) (hB₁ : B₁.Nondegenerate) (hB₁symm : B₁.IsSymm)
    (B₂ : LinearMap.BilinForm F E) (hB₂ : B₂.Nondegenerate) (hB₂symm : B₂.IsSymm) :
    (M.dual B₁ hB₁ hB₁symm).Equiv (M.dual B₂ hB₂ hB₂symm) where
  toLinearEquiv := (B₁.toDual hB₁).trans (B₂.toDual hB₂).symm
  map_rk' V := by
    let α : E ≃ₗ[F] E := (B₁.toDual hB₁).trans (B₂.toDual hB₂).symm
    have horth : B₂.orthogonal (V.map α.toLinearMap) = B₁.orthogonal V := by
      ext w
      simp only [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_map]
      refine ⟨fun h v hv ↦ ?_, fun h _ ⟨v, hv, hEq⟩ ↦ ?_⟩
      · simpa only [α, LinearEquiv.trans_apply, LinearMap.BilinForm.apply_toDual_symm_apply,
          LinearMap.BilinForm.toDual_def] using h (α v) ⟨v, hv, rfl⟩
      · subst hEq; simpa only [α, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
          LinearMap.BilinForm.apply_toDual_symm_apply, LinearMap.BilinForm.toDual_def] using h v hv
    have hdim := (Submodule.equivMapOfInjective α.toLinearMap α.injective V).finrank_eq
    rw [dual_rk_apply, dual_rk_apply, horth, hdim]

/-- Underlying linear equivalence of `QMatroid.dualEquivDual`. -/
@[simp] theorem dualEquivDual_toLinearEquiv (M : QMatroid F E)
    (B₁ : LinearMap.BilinForm F E) (hB₁ : B₁.Nondegenerate) (hB₁symm : B₁.IsSymm)
    (B₂ : LinearMap.BilinForm F E) (hB₂ : B₂.Nondegenerate) (hB₂symm : B₂.IsSymm) :
    (M.dualEquivDual B₁ hB₁ hB₁symm B₂ hB₂ hB₂symm).toLinearEquiv =
      (B₁.toDual hB₁).trans (B₂.toDual hB₂).symm := rfl

/-- Different non-degenerate symmetric bilinear forms yield linearly equivalent duals. -/
theorem dual_isEquiv_dual (M : QMatroid F E)
    (B₁ : LinearMap.BilinForm F E) (hB₁ : B₁.Nondegenerate) (hB₁symm : B₁.IsSymm)
    (B₂ : LinearMap.BilinForm F E) (hB₂ : B₂.Nondegenerate) (hB₂symm : B₂.IsSymm) :
    (M.dual B₁ hB₁ hB₁symm).IsEquiv (M.dual B₂ hB₂ hB₂symm) :=
  ⟨M.dualEquivDual B₁ hB₁ hB₁symm B₂ hB₂ hB₂symm⟩

end DualDef

section EquivDual

variable {F E₁ E₂ : Type*} [Field F]
  [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
  [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]

/-- Functoriality of duality under linear equivalence: any bundled equivalence `M₁.Equiv M₂`
induces a bundled equivalence between their duals with respect to arbitrary non-degenerate
symmetric bilinear forms `B₁` and `B₂`. -/
noncomputable def Equiv.dual {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂} (e : M₁.Equiv M₂)
    (B₁ : LinearMap.BilinForm F E₁) (hB₁ : B₁.Nondegenerate) (hB₁symm : B₁.IsSymm)
    (B₂ : LinearMap.BilinForm F E₂) (hB₂ : B₂.Nondegenerate) (hB₂symm : B₂.IsSymm) :
    (M₁.dual B₁ hB₁ hB₁symm).Equiv (M₂.dual B₂ hB₂ hB₂symm) := by
  let B₁' : LinearMap.BilinForm F E₂ := B₁.congr e.toLinearEquiv
  have hB₁' : B₁'.Nondegenerate := hB₁.congr e.toLinearEquiv
  have hB₁'symm : B₁'.IsSymm := ⟨fun _ _ ↦ hB₁symm.eq _ _⟩
  let e' : (M₁.dual B₁ hB₁ hB₁symm).Equiv (M₂.dual B₁' hB₁' hB₁'symm) :=
    { toLinearEquiv := e.toLinearEquiv
      map_rk' := fun V ↦ by
        have horth : B₁'.orthogonal (V.map e.toLinearEquiv.toLinearMap) =
            (B₁.orthogonal V).map e.toLinearEquiv.toLinearMap := by
          ext w
          simp only [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_map]
          refine ⟨fun h ↦ ⟨e.toLinearEquiv.symm w, fun v hv ↦ ?_,
            e.toLinearEquiv.apply_symm_apply w⟩, fun ⟨u, hu, hEq⟩ _ ⟨v, hv, hEqv⟩ ↦ ?_⟩
          · simpa only [B₁', LinearMap.BilinForm.congr_apply, LinearEquiv.symm_apply_apply] using
              h (e.toLinearEquiv v) ⟨v, hv, rfl⟩
          · subst hEq hEqv
            simpa only [B₁', LinearMap.BilinForm.congr_apply, LinearEquiv.coe_toLinearMap,
              LinearEquiv.symm_apply_apply] using hu v hv
        have hdim := (Submodule.equivMapOfInjective
          e.toLinearEquiv.toLinearMap e.toLinearEquiv.injective V).finrank_eq
        rw [dual_rk_apply, dual_rk_apply, horth, hdim, e.map_rk, e.rank_eq] }
  exact e'.trans (M₂.dualEquivDual B₁' hB₁' hB₁'symm B₂ hB₂ hB₂symm)

/-- Linearly equivalent $q$-matroids have linearly equivalent duals. -/
theorem IsEquiv.dual {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂} (h : M₁.IsEquiv M₂)
    (B₁ : LinearMap.BilinForm F E₁) (hB₁ : B₁.Nondegenerate) (hB₁symm : B₁.IsSymm)
    (B₂ : LinearMap.BilinForm F E₂) (hB₂ : B₂.Nondegenerate) (hB₂symm : B₂.IsSymm) :
    (M₁.dual B₁ hB₁ hB₁symm).IsEquiv (M₂.dual B₂ hB₂ hB₂symm) :=
  let ⟨e⟩ := h; ⟨e.dual B₁ hB₁ hB₁symm B₂ hB₂ hB₂symm⟩

end EquivDual

/-! ### 4. Uniform, Trivial, Free Duals and Restriction/Contraction Minor Duality -/

section UniformAndMinorDuality

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- The dual of `uniform F E k` (`k ≤ finrank F E`) is `uniform F E (finrank F E - k)`. -/
theorem uniform_dual (k : ℕ) (hk : k ≤ Module.finrank F E)
    (B : LinearMap.BilinForm F E) (hB : B.Nondegenerate) (hBsymm : B.IsSymm) :
    (uniform F E k).dual B hB hBsymm = uniform F E (Module.finrank F E - k) := by
  refine ext_rk fun V ↦ ?_
  rw [dual_rk_apply, uniform_rk_apply, uniform_rk_apply, uniform_rank, B.finrank_orthogonal hB V]
  have := Submodule.finrank_le V; omega

/-- The dual of the trivial $q$-matroid is the free $q$-matroid. -/
@[simp] theorem trivial_dual (B : LinearMap.BilinForm F E)
    (hB : B.Nondegenerate) (hBsymm : B.IsSymm) :
    (trivial F E).dual B hB hBsymm = free F E := by
  rw [trivial_def, free_def, uniform_dual 0 (Nat.zero_le _) B hB hBsymm, Nat.sub_zero]

/-- The dual of the free $q$-matroid is the trivial $q$-matroid. -/
@[simp] theorem free_dual (B : LinearMap.BilinForm F E)
    (hB : B.Nondegenerate) (hBsymm : B.IsSymm) :
    (free F E).dual B hB hBsymm = trivial F E := by
  rw [free_def, trivial_def, uniform_dual (Module.finrank F E) le_rfl B hB hBsymm, Nat.sub_self]

/-- Bundled linear equivalence between the dual of the restriction `(M.restrict X).dual` and the
contraction `(M.dual B hB hBsymm).contract (B.orthogonal X)`. -/
noncomputable def restrictDualEquivDualContract (M : QMatroid F E)
    (B : LinearMap.BilinForm F E) (hB : B.Nondegenerate) (hBsymm : B.IsSymm)
    (X : Submodule F E) (BX : LinearMap.BilinForm F X)
    (hBX : BX.Nondegenerate) (hBXsymm : BX.IsSymm) :
    ((M.restrict X).dual BX hBX hBXsymm).Equiv
      ((M.dual B hB hBsymm).contract (B.orthogonal X)) := by
  let f : E →ₗ[F] Module.Dual F X :=
    { toFun := fun u ↦ (B u).comp X.subtype
      map_add' := fun _ _ ↦ by ext ⟨_, _⟩; simp
      map_smul' := fun _ _ ↦ by ext ⟨_, _⟩; simp }
  have hker : LinearMap.ker f = B.orthogonal X := by
    ext u
    simp only [f, LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.zero_apply,
      LinearMap.BilinForm.mem_orthogonal_iff, Subtype.forall]
    exact forall₂_congr fun v _ ↦ by rw [hBsymm.eq u v]
  let α₀ : (E ⧸ B.orthogonal X) →ₗ[F] Module.Dual F X :=
    Submodule.liftQ (B.orthogonal X) f (le_of_eq hker.symm)
  have hinj : Function.Injective α₀ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro q hq
    obtain ⟨u, rfl⟩ := (B.orthogonal X).mkQ_surjective q
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hker ▸ hq
  have hdim : Module.finrank F (E ⧸ B.orthogonal X) = Module.finrank F (Module.Dual F X) := by
    have := Submodule.finrank_quotient_add_finrank (B.orthogonal X)
    have := B.finrank_orthogonal hB X; have := Submodule.finrank_le X
    rw [Subspace.dual_finrank_eq]; omega
  let ψ : (E ⧸ B.orthogonal X) ≃ₗ[F] X :=
    (LinearMap.linearEquivOfInjective α₀ hinj hdim).trans (BX.toDual hBX).symm
  have hψ (u : E) (v : X) : BX (ψ ((B.orthogonal X).mkQ u)) v = B u v.val := by
    simp only [ψ, LinearEquiv.trans_apply, LinearMap.BilinForm.apply_toDual_symm_apply]; rfl
  refine { toLinearEquiv := ψ.symm, map_rk' := fun V ↦ ?_ }
  set V' : Submodule F E := (BX.orthogonal V).map X.subtype
  have hcomap : (V.map ψ.symm.toLinearMap).comap (B.orthogonal X).mkQ = B.orthogonal V' := by
    ext u; rw [Submodule.mem_comap, Submodule.mem_map]
    have hmem : (∃ v ∈ V, ψ.symm.toLinearMap v = (B.orthogonal X).mkQ u) ↔
        ψ ((B.orthogonal X).mkQ u) ∈ V :=
      ⟨fun ⟨v, hv, hEq⟩ ↦ by rw [← hEq, LinearEquiv.coe_toLinearMap, ψ.apply_symm_apply]; exact hv,
        fun h ↦ ⟨ψ ((B.orthogonal X).mkQ u), h, ψ.symm_apply_apply _⟩⟩
    rw [hmem, ← BX.orthogonal_orthogonal hBX hBXsymm.isRefl V,
      LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.BilinForm.mem_orthogonal_iff]
    refine ⟨fun h _ ⟨w, hw, hEq⟩ ↦ ?_, fun h w hw ↦ ?_⟩
    · subst hEq; rw [Submodule.coe_subtype, hBsymm.eq, ← hψ u w, hBXsymm.eq]; exact h w hw
    · rw [hBXsymm.eq, hψ u w, hBsymm.eq]; exact h w.val ⟨w, hw, rfl⟩
  have h1 := (M.dual B hB hBsymm).contract_rk_add_rk (B.orthogonal X) (V.map ψ.symm.toLinearMap)
  rw [hcomap] at h1
  have h2 := M.dual_rk_add_rank B hB hBsymm (B.orthogonal V')
  have h3 := M.dual_rk_add_rank B hB hBsymm (B.orthogonal X)
  rw [B.orthogonal_orthogonal hB hBsymm.isRefl] at h2 h3
  have h4 := (M.restrict X).dual_rk_add_rank BX hBX hBXsymm V
  rw [M.restrict_rank, M.restrict_rk_apply,
    show (BX.orthogonal V).map X.subtype = V' from rfl] at h4
  have hdimV' : Module.finrank F V' = Module.finrank F (BX.orthogonal V) :=
    (Submodule.equivMapOfInjective X.subtype X.injective_subtype (BX.orthogonal V)).finrank_eq.symm
  have := B.finrank_orthogonal hB V'; have := B.finrank_orthogonal hB X
  have := BX.finrank_orthogonal hBX V; have := Submodule.finrank_le V'
  have := Submodule.finrank_le X; have := Submodule.finrank_le V; omega

/-- Minor duality: the dual of the restriction `M.restrict X` is linearly equivalent to the
contraction `(M.dual B hB hBsymm).contract (B.orthogonal X)`. -/
theorem restrictDual_isEquiv_dualContract (M : QMatroid F E)
    (B : LinearMap.BilinForm F E) (hB : B.Nondegenerate) (hBsymm : B.IsSymm)
    (X : Submodule F E) (BX : LinearMap.BilinForm F X)
    (hBX : BX.Nondegenerate) (hBXsymm : BX.IsSymm) :
    ((M.restrict X).dual BX hBX hBXsymm).IsEquiv
      ((M.dual B hB hBsymm).contract (B.orthogonal X)) :=
  ⟨M.restrictDualEquivDualContract B hB hBsymm X BX hBX hBXsymm⟩

/-- Bundled linear equivalence between the dual of the contraction `(M.contract X).dual` and the
restriction `(M.dual B hB hBsymm).restrict (B.orthogonal X)`. -/
noncomputable def contractDualEquivDualRestrict (M : QMatroid F E)
    (B : LinearMap.BilinForm F E) (hB : B.Nondegenerate) (hBsymm : B.IsSymm)
    (X : Submodule F E) (BQ : LinearMap.BilinForm F (E ⧸ X))
    (hBQ : BQ.Nondegenerate) (hBQsymm : BQ.IsSymm) :
    ((M.contract X).dual BQ hBQ hBQsymm).Equiv
      ((M.dual B hB hBsymm).restrict (B.orthogonal X)) := by
  let Borth := (exists_nondegenerate_isSymm_bilinForm F (B.orthogonal X)).choose
  have hBorth := (exists_nondegenerate_isSymm_bilinForm F (B.orthogonal X)).choose_spec.1
  have hBorthSymm := (exists_nondegenerate_isSymm_bilinForm F (B.orthogonal X)).choose_spec.2
  have e₁ : (((M.dual B hB hBsymm).restrict (B.orthogonal X)).dual
      Borth hBorth hBorthSymm).Equiv (M.contract X) := by
    have h := (M.dual B hB hBsymm).restrictDualEquivDualContract
      B hB hBsymm (B.orthogonal X) Borth hBorth hBorthSymm
    rwa [M.dual_dual B hB hBsymm, B.orthogonal_orthogonal hB hBsymm.isRefl] at h
  have e₂ := e₁.symm.dual BQ hBQ hBQsymm Borth hBorth hBorthSymm
  rwa [dual_dual] at e₂

/-- Minor duality: the dual of the contraction `M.contract X` is linearly equivalent to the
restriction `(M.dual B hB hBsymm).restrict (B.orthogonal X)`. -/
theorem contractDual_isEquiv_dualRestrict (M : QMatroid F E)
    (B : LinearMap.BilinForm F E) (hB : B.Nondegenerate) (hBsymm : B.IsSymm)
    (X : Submodule F E) (BQ : LinearMap.BilinForm F (E ⧸ X))
    (hBQ : BQ.Nondegenerate) (hBQsymm : BQ.IsSymm) :
    ((M.contract X).dual BQ hBQ hBQsymm).IsEquiv
      ((M.dual B hB hBsymm).restrict (B.orthogonal X)) :=
  ⟨M.contractDualEquivDualRestrict B hB hBsymm X BQ hBQ hBQsymm⟩

end UniformAndMinorDuality

/-! ### 5. Duality of Bases, Circuits, Hyperplanes, Open Spaces, Flats, and Dual Closure -/

section DualBasics

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

private lemma isBasis_top_dual_orthogonal_of (M : QMatroid F E)
    (B : LinearMap.BilinForm F E) (hB : B.Nondegenerate) (hBsymm : B.IsSymm)
    {V : Submodule F E} (hV : M.IsBasis V ⊤) :
    (M.dual B hB hBsymm).IsBasis (B.orthogonal V) ⊤ := by
  rw [isBasis_def, isIndep_def, rk_top] at hV ⊢
  have h1 := M.dual_rk_add_rank B hB hBsymm (B.orthogonal V)
  rw [B.orthogonal_orthogonal hB hBsymm.isRefl] at h1
  have := B.finrank_orthogonal hB V; have := M.dual_rank_add_rank B hB hBsymm
  have := Submodule.finrank_le V; exact ⟨le_top, by omega, by omega⟩

/-- Basis duality: `V` is a base of `M` iff `B.orthogonal V` is a base of `M.dual B hB hBsymm`. -/
theorem isBasis_top_iff_dual_orthogonal (M : QMatroid F E)
    (B : LinearMap.BilinForm F E) (hB : B.Nondegenerate) (hBsymm : B.IsSymm)
    (V : Submodule F E) :
    M.IsBasis V ⊤ ↔ (M.dual B hB hBsymm).IsBasis (B.orthogonal V) ⊤ := by
  refine ⟨isBasis_top_dual_orthogonal_of M B hB hBsymm, fun h ↦ ?_⟩
  have h' := isBasis_top_dual_orthogonal_of (M.dual B hB hBsymm) B hB hBsymm h
  rwa [M.dual_dual B hB hBsymm, B.orthogonal_orthogonal hB hBsymm.isRefl] at h'

/-- Basis duality (dual-side form): `V` is a base of `M.dual B hB hBsymm` iff `B.orthogonal V` is
a base of `M`. -/
theorem dual_isBasis_top_iff (M : QMatroid F E)
    (B : LinearMap.BilinForm F E) (hB : B.Nondegenerate) (hBsymm : B.IsSymm)
    (V : Submodule F E) :
    (M.dual B hB hBsymm).IsBasis V ⊤ ↔ M.IsBasis (B.orthogonal V) ⊤ := by
  simpa only [B.orthogonal_orthogonal hB hBsymm.isRefl] using
    (M.isBasis_top_iff_dual_orthogonal B hB hBsymm (B.orthogonal V)).symm

/-- Circuit-hyperplane duality: `C` is a circuit of `M` iff `B.orthogonal C` is a hyperplane of
`M.dual B hB hBsymm`. -/
theorem isCircuit_iff_dual_isHyperplane (M : QMatroid F E)
    (B : LinearMap.BilinForm F E) (hB : B.Nondegenerate) (hBsymm : B.IsSymm)
    (C : Submodule F E) :
    M.IsCircuit C ↔ (M.dual B hB hBsymm).IsHyperplane (B.orthogonal C) := by
  rw [isCircuit_def, isHyperplane_iff_rk_add_one_eq_rank]
  have h1 := M.dual_rk_add_rank B hB hBsymm (B.orthogonal C)
  rw [B.orthogonal_orthogonal hB hBsymm.isRefl] at h1
  have h2 := B.finrank_orthogonal hB C
  have h3 := M.dual_rank_add_rank B hB hBsymm
  have h4 := Submodule.finrank_le C
  constructor
  · rintro ⟨hdep, hmin⟩
    have hlt : M.rk C < Module.finrank F C := (M.isDep_iff_rk_lt_finrank C).mp hdep
    obtain ⟨W₀, hW₀C, hdimW₀⟩ :=
      Submodule.exists_le_and_finrank_eq C (by omega : Module.finrank F C - 1 ≤ Module.finrank F C)
    have hW₀lt : W₀ < C := lt_of_le_of_ne hW₀C fun heq ↦ by subst heq; omega
    have hW₀rk : M.rk W₀ = Module.finrank F W₀ := (hmin W₀ hW₀lt).rk_eq_finrank
    have hW₀le := M.rk_mono hW₀C
    refine ⟨fun x hx ↦ ?_, by omega⟩
    set U : Submodule F E := B.orthogonal C ⊔ F ∙ x
    set W : Submodule F E := B.orthogonal U
    have hWC : W ≤ C :=
      (B.orthogonal_le le_sup_left).trans_eq (B.orthogonal_orthogonal hB hBsymm.isRefl C)
    have hWne : W ≠ C := fun hEq ↦ hx <|
      (B.orthogonal_orthogonal hB hBsymm.isRefl U ▸ congrArg B.orthogonal hEq ▸ le_rfl :
        U ≤ B.orthogonal C) (mem_sup_right (mem_span_singleton_self x))
    have hWrk : M.rk W = Module.finrank F W := (hmin W (lt_of_le_of_ne hWC hWne)).rk_eq_finrank
    have hU := M.dual_rk_add_rank B hB hBsymm U; have hoU := B.finrank_orthogonal hB U
    have hleU := Submodule.finrank_le U
    rw [show B.orthogonal U = W from rfl] at hU hoU; omega
  · rintro ⟨hflat, hrkH⟩
    refine ⟨(M.isDep_iff_rk_lt_finrank C).mpr (by omega), fun D hDC ↦ ?_⟩
    have hnotle : ¬ B.orthogonal D ≤ B.orthogonal C := fun hle ↦
      hDC.ne (le_antisymm hDC.le ((B.orthogonal_le_orthogonal_iff hB hBsymm).mp hle))
    obtain ⟨x, hxD, hxC⟩ := not_le_iff_exists_mem_notMem.mp hnotle
    have hsup_le : B.orthogonal C ⊔ F ∙ x ≤ B.orthogonal D :=
      sup_le (B.orthogonal_le hDC.le) (span_le.mpr (Set.singleton_subset_iff.mpr hxD))
    have hxrk := ((M.dual B hB hBsymm).isFlat_iff_rk_sup_span_singleton_eq_add_one
      (B.orthogonal C)).mp hflat x hxC
    have hmono := (M.dual B hB hBsymm).rk_mono hsup_le
    have htop := (M.dual B hB hBsymm).rk_le_rank (B.orthogonal D)
    have hD1 := M.dual_rk_add_rank B hB hBsymm (B.orthogonal D)
    rw [B.orthogonal_orthogonal hB hBsymm.isRefl] at hD1
    have := B.finrank_orthogonal hB D; have := Submodule.finrank_le D
    rw [isIndep_def]; omega

/-- Circuit-hyperplane duality (dual-side form): `H` is a hyperplane of `M.dual B hB hBsymm` iff
`B.orthogonal H` is a circuit of `M`. -/
theorem dual_isHyperplane_iff_isCircuit (M : QMatroid F E)
    (B : LinearMap.BilinForm F E) (hB : B.Nondegenerate) (hBsymm : B.IsSymm)
    (H : Submodule F E) :
    (M.dual B hB hBsymm).IsHyperplane H ↔ M.IsCircuit (B.orthogonal H) := by
  simpa only [B.orthogonal_orthogonal hB hBsymm.isRefl] using
    (M.isCircuit_iff_dual_isHyperplane B hB hBsymm (B.orthogonal H)).symm

/-- Hyperplane-circuit duality: `H` is a hyperplane of `M` iff `B.orthogonal H` is a circuit of
`M.dual B hB hBsymm`. -/
theorem isHyperplane_iff_dual_isCircuit (M : QMatroid F E)
    (B : LinearMap.BilinForm F E) (hB : B.Nondegenerate) (hBsymm : B.IsSymm)
    (H : Submodule F E) :
    M.IsHyperplane H ↔ (M.dual B hB hBsymm).IsCircuit (B.orthogonal H) := by
  simpa only [M.dual_dual B hB hBsymm] using
    (M.dual B hB hBsymm).dual_isHyperplane_iff_isCircuit B hB hBsymm H

/-- Dual closure of an orthogonal complement equals the intersection of the orthogonal complements
of all circuits contained in `V`. -/
theorem dual_closure_orthogonal_eq_sInf (M : QMatroid F E)
    (B : LinearMap.BilinForm F E) (hB : B.Nondegenerate) (hBsymm : B.IsSymm)
    (V : Submodule F E) :
    (M.dual B hB hBsymm).closure (B.orthogonal V) =
      sInf (B.orthogonal '' {C | M.IsCircuit C ∧ C ≤ V}) := by
  rw [(M.dual B hB hBsymm).isFlat_eq_sInf_isHyperplane ((M.dual B hB hBsymm).isFlat_closure _)]
  congr 1; ext H; simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨hH, hcl⟩
    have hVH := ((M.dual B hB hBsymm).closure_le_iff hH.1).mp hcl
    refine ⟨B.orthogonal H, ⟨(M.dual_isHyperplane_iff_isCircuit B hB hBsymm H).mp hH, ?_⟩,
      B.orthogonal_orthogonal hB hBsymm.isRefl H⟩
    rw [← B.orthogonal_le_orthogonal_iff hB hBsymm, B.orthogonal_orthogonal hB hBsymm.isRefl]
    exact hVH
  · rintro ⟨C, ⟨hC, hCV⟩, rfl⟩
    have hH := (M.isCircuit_iff_dual_isHyperplane B hB hBsymm C).mp hC
    exact ⟨hH, ((M.dual B hB hBsymm).closure_le_iff hH.1).mpr (B.orthogonal_le hCV)⟩

/-- Dual closure of `B.orthogonal V` equals the orthogonal complement of the join of all circuits
contained in `V`. -/
theorem dual_closure_orthogonal_eq_orthogonal_sSup (M : QMatroid F E)
    (B : LinearMap.BilinForm F E) (hB : B.Nondegenerate) (hBsymm : B.IsSymm)
    (V : Submodule F E) :
    (M.dual B hB hBsymm).closure (B.orthogonal V) =
      B.orthogonal (sSup {C | M.IsCircuit C ∧ C ≤ V}) := by
  rw [M.dual_closure_orthogonal_eq_sInf B hB hBsymm V, B.orthogonal_sSup]

/-- Open-flat duality: `V` is open in `M` iff `B.orthogonal V` is a flat of
`M.dual B hB hBsymm`. -/
theorem isOpen_iff_dual_isFlat (M : QMatroid F E)
    (B : LinearMap.BilinForm F E) (hB : B.Nondegenerate) (hBsymm : B.IsSymm)
    (V : Submodule F E) :
    M.IsOpen V ↔ (M.dual B hB hBsymm).IsFlat (B.orthogonal V) := by
  constructor
  · rintro ⟨S, hS, rfl⟩
    rw [B.orthogonal_sSup]
    refine (M.dual B hB hBsymm).isFlat_sInf ?_
    rintro _ ⟨C, hCS, rfl⟩
    exact ((M.isCircuit_iff_dual_isHyperplane B hB hBsymm C).mp (hS C hCS)).1
  · intro hF
    have hcl := ((M.dual B hB hBsymm).isFlat_iff_closure_eq (B.orthogonal V)).mp hF
    rw [M.dual_closure_orthogonal_eq_orthogonal_sSup B hB hBsymm V] at hcl
    exact (M.isOpen_iff_sSup_circuits V).mpr
      ((B.orthogonal_eq_orthogonal_iff hB hBsymm).mp hcl.symm)

/-- Open-flat duality (dual-side form): `U` is a flat of `M.dual B hB hBsymm` iff `B.orthogonal U`
is open in `M`. -/
theorem dual_isFlat_iff_isOpen (M : QMatroid F E)
    (B : LinearMap.BilinForm F E) (hB : B.Nondegenerate) (hBsymm : B.IsSymm)
    (U : Submodule F E) :
    (M.dual B hB hBsymm).IsFlat U ↔ M.IsOpen (B.orthogonal U) := by
  simpa only [B.orthogonal_orthogonal hB hBsymm.isRefl] using
    (M.isOpen_iff_dual_isFlat B hB hBsymm (B.orthogonal U)).symm

/-- Flat-open duality: `U` is a flat of `M` iff `B.orthogonal U` is open in
`M.dual B hB hBsymm`. -/
theorem isFlat_iff_dual_isOpen (M : QMatroid F E)
    (B : LinearMap.BilinForm F E) (hB : B.Nondegenerate) (hBsymm : B.IsSymm)
    (U : Submodule F E) :
    M.IsFlat U ↔ (M.dual B hB hBsymm).IsOpen (B.orthogonal U) := by
  simpa only [M.dual_dual B hB hBsymm] using
    (M.dual B hB hBsymm).dual_isFlat_iff_isOpen B hB hBsymm U

end DualBasics

/-! ### 6. Concrete Non-Vacuity and Negative Witnesses over `ZMod 2` -/

section Witnesses

private lemma zmod_two_e3_ne_zero : (![0, 0, 1] : Fin 3 → ZMod 2) ≠ 0 := by
  intro h; have h2 := congrFun h 2; simp at h2

private lemma zmod_two_e3_finrank :
    Module.finrank (ZMod 2) ((ZMod 2) ∙ (![0, 0, 1] : Fin 3 → ZMod 2)) = 1 :=
  finrank_span_singleton zmod_two_e3_ne_zero

private lemma zmod_two_orthogonal_plane_eq_e3 :
    (stdDotBilinForm (ZMod 2) (Fin 3)).orthogonal
      (((ZMod 2) ∙ (![1, 0, 0] : Fin 3 → ZMod 2)) ⊔
        ((ZMod 2) ∙ (![0, 1, 0] : Fin 3 → ZMod 2))) =
      (ZMod 2) ∙ (![0, 0, 1] : Fin 3 → ZMod 2) := by
  ext v
  rw [LinearMap.BilinForm.orthogonal_sup, Submodule.mem_inf,
    LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.BilinForm.mem_orthogonal_iff,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    have hv0 : v 0 = 0 := by
      simpa [stdDotBilinForm_apply, Fin.sum_univ_three] using
        h1 ![1, 0, 0] (Submodule.mem_span_singleton_self _)
    have hv1 : v 1 = 0 := by
      simpa [stdDotBilinForm_apply, Fin.sum_univ_three] using
        h2 ![0, 1, 0] (Submodule.mem_span_singleton_self _)
    refine ⟨v 2, funext fun i ↦ ?_⟩; fin_cases i <;> simp [hv0, hv1]
  · rintro ⟨c, rfl⟩
    refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
    · rcases Submodule.mem_span_singleton.mp hn with ⟨a, rfl⟩
      simp [stdDotBilinForm_apply, Fin.sum_univ_three]
    · rcases Submodule.mem_span_singleton.mp hn with ⟨a, rfl⟩
      simp [stdDotBilinForm_apply, Fin.sum_univ_three]

/-- Concrete witness over `ZMod 2`: the dual of `uniform ... 1` on `Fin 3 → ZMod 2` with respect to
`stdDotBilinForm` equals `uniform ... 2`. -/
theorem uniform_one_dual_eq_uniform_two_zmod_two :
    (uniform (ZMod 2) (Fin 3 → ZMod 2) 1).dual (stdDotBilinForm (ZMod 2) (Fin 3))
      (stdDotBilinForm_nondegenerate (ZMod 2) (Fin 3))
      (stdDotBilinForm_isSymm (ZMod 2) (Fin 3)) =
      uniform (ZMod 2) (Fin 3 → ZMod 2) 2 := by
  have h := uniform_dual (F := ZMod 2) (E := Fin 3 → ZMod 2) 1
    (by rw [Module.finrank_fin_fun]; omega)
    (stdDotBilinForm (ZMod 2) (Fin 3))
    (stdDotBilinForm_nondegenerate (ZMod 2) (Fin 3))
    (stdDotBilinForm_isSymm (ZMod 2) (Fin 3))
  simpa only [Module.finrank_fin_fun] using h

/-- Positive circuit-hyperplane duality witness over `ZMod 2`: the orthogonal complement of the
circuit plane `span {e₁, e₂}` in `uniform ... 1` is the hyperplane line `span {e₃}` of the dual. -/
theorem uniform_one_dual_isHyperplane_orthogonal_plane_zmod_two :
    ((uniform (ZMod 2) (Fin 3 → ZMod 2) 1).dual (stdDotBilinForm (ZMod 2) (Fin 3))
      (stdDotBilinForm_nondegenerate (ZMod 2) (Fin 3))
      (stdDotBilinForm_isSymm (ZMod 2) (Fin 3))).IsHyperplane
      ((ZMod 2) ∙ (![0, 0, 1] : Fin 3 → ZMod 2)) := by
  rw [← zmod_two_orthogonal_plane_eq_e3]
  exact ((uniform (ZMod 2) (Fin 3 → ZMod 2) 1).isCircuit_iff_dual_isHyperplane
    (stdDotBilinForm (ZMod 2) (Fin 3))
    (stdDotBilinForm_nondegenerate (ZMod 2) (Fin 3))
    (stdDotBilinForm_isSymm (ZMod 2) (Fin 3)) _).mp uniform_one_zmod_two_isCircuit_plane

/-- Negative hyperplane witness over `ZMod 2`: the plane `span {e₁, e₂}` is not a hyperplane of the
dual of `uniform ... 1` (since its orthogonal complement `span {e₃}` is not a circuit of
`uniform ... 1`). -/
theorem uniform_one_dual_not_isHyperplane_plane_zmod_two :
    ¬ ((uniform (ZMod 2) (Fin 3 → ZMod 2) 1).dual (stdDotBilinForm (ZMod 2) (Fin 3))
      (stdDotBilinForm_nondegenerate (ZMod 2) (Fin 3))
      (stdDotBilinForm_isSymm (ZMod 2) (Fin 3))).IsHyperplane
      (((ZMod 2) ∙ (![1, 0, 0] : Fin 3 → ZMod 2)) ⊔
        ((ZMod 2) ∙ (![0, 1, 0] : Fin 3 → ZMod 2))) := by
  rw [dual_isHyperplane_iff_isCircuit, zmod_two_orthogonal_plane_eq_e3, uniform_isCircuit_iff,
    zmod_two_e3_finrank]
  decide

/-- Positive basis-duality witness over `ZMod 2`: `span {e₃}` is a base of `uniform ... 1` and its
orthogonal complement `span {e₁, e₂}` is a base of the dual. -/
theorem uniform_one_dual_isBasis_top_plane_zmod_two :
    ((uniform (ZMod 2) (Fin 3 → ZMod 2) 1).dual (stdDotBilinForm (ZMod 2) (Fin 3))
      (stdDotBilinForm_nondegenerate (ZMod 2) (Fin 3))
      (stdDotBilinForm_isSymm (ZMod 2) (Fin 3))).IsBasis
      (((ZMod 2) ∙ (![1, 0, 0] : Fin 3 → ZMod 2)) ⊔
        ((ZMod 2) ∙ (![0, 1, 0] : Fin 3 → ZMod 2))) ⊤ := by
  rw [dual_isBasis_top_iff, zmod_two_orthogonal_plane_eq_e3, isBasis_def, uniform_isIndep_iff,
    uniform_rk_apply, rk_top, uniform_rank, zmod_two_e3_finrank, Module.finrank_fin_fun]
  exact ⟨le_top, by decide, by decide⟩

end Witnesses

end QMatroid
