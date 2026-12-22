module

public import PaperLib.Algebra.Lie.YangBaxter
public import Mathlib.Algebra.Lie.CartanSubalgebra
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Algebra.Lie.AffineLine
public import TauCeti.Algebra.Lie.Coadjoint
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Weights.Cartan
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.Lie.GeneralLinear.Finrank
import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.Algebra.Lie.Subalgebra.Cartan
import TauCeti.LinearAlgebra.BilinearForm.LinearIndependent
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Frobenius Lie Algebras, Principal Elements, CYBE, and Saturated Subalgebras

Foundational Layer 3 theory of Frobenius Lie algebras and the index of a Lie algebra, built on
`Module.Dual.kirillovForm` and `Module.Dual.kksForm` (`TauCeti.Algebra.Lie.Coadjoint`), symplectic
bases (`TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis`), and skew-symmetric $r$-matrix CYBE
theory (`PaperLib.Algebra.Lie.YangBaxter`).

## Main declarations

* `LieAlgebra.IsFrobeniusFunctional`, `IsFrobeniusFunctional.toDualEquiv`, `LieAlgebra.IsFrobenius`,
  `functionalIndex`, `index`, `IsIndexFunctional`, `tfae_isFrobeniusFunctional`, `tfae_isFrobenius`,
  `even_finrank_sub_functionalIndex`, `even_finrank_of_isFrobenius`, `even_finrank_sub_index`.
* `LieAlgebra.principalElement`, `kirillovRSharp`, `cybeSchouten_kirillovRSharp`,
  `isLeftSymmetric_cybeDualMul_kirillovRSharp`, `cybe_coord_inv_toMatrix_kirillovForm`.
* `LieSubalgebra.IsSaturated`, `isSaturated_iff_not_exists_lt_ideal`,
  `isSaturated_of_isCartanSubalgebra_le`.
* `not_isFrobenius_of_lieInvariant_surjective`, `not_isFrobenius_of_isKilling`,
  `zero_lt_index_of_isKilling`, `exists_darboux_decomposition`,
  `LinearMap.BilinForm.card_add_finrank_ker_le_of_isUnit_det`, `isFrobenius_affineLine`,
  `not_isFrobenius_of_isLieAbelian`, `not_isFrobenius_sl_fin_two`.
-/

@[expose] public section

open scoped Matrix
open Module (Dual Basis finrank)
open LinearMap (BilinForm)

/-! ### Part 1: Kirillov Form Helpers, Index, and Frobenius Functionals -/

namespace Module.Dual

variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']

/-- The Kirillov form of the zero functional is zero. -/
@[simp] theorem kirillovForm_zero : (0 : Dual R L).kirillovForm = 0 := by
  ext x y; simp [kirillovForm_apply]

/-- The Kirillov form respects scalar multiplication. -/
@[simp] theorem kirillovForm_smul (c : R) (F : Dual R L) :
    (c • F).kirillovForm = c • F.kirillovForm := by ext x y; simp [kirillovForm_apply]

/-- Skew-symmetry of the Kirillov bilinear form. -/
theorem kirillovForm_swap (F : Dual R L) (x y : L) : F.kirillovForm y x = -F.kirillovForm x y := by
  rw [kirillovForm_apply, kirillovForm_apply, ← lie_skew, map_neg]

/-- Unit scalar multiplication preserves the kernel of the Kirillov form. -/
theorem ker_kirillovForm_smul {c : R} (hc : IsUnit c) (F : Dual R L) :
    LinearMap.ker (c • F).kirillovForm = LinearMap.ker F.kirillovForm := by
  ext x; simp only [LinearMap.mem_ker, kirillovForm_smul, LinearMap.smul_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, smul_zero]⟩
  obtain ⟨u, rfl⟩ := hc
  simpa [Units.smul_def, smul_smul] using congrArg (fun g : Dual R L ↦ (u⁻¹ : Rˣ) • g) h

/-- Pulling back a functional along a Lie algebra equivalence pulls back its Kirillov kernel. -/
theorem ker_kirillovForm_comp_lieEquiv (e : L ≃ₗ⁅R⁆ L') (F : Dual R L') :
    LinearMap.ker (Dual.kirillovForm (F.comp (e : L →ₗ[R] L'))) =
      (LinearMap.ker F.kirillovForm).comap (e : L →ₗ[R] L') := by
  ext x; simp only [LinearMap.mem_ker, Submodule.mem_comap, LinearMap.ext_iff, kirillovForm_apply,
    LinearMap.zero_apply, LinearMap.comp_apply]
  refine ⟨fun h y' ↦ ?_, fun h y ↦ by change F (e ⁅x, y⁆) = 0; rw [e.map_lie]; exact h (e y)⟩
  obtain ⟨y, rfl⟩ := e.surjective y'
  have hx := h y; rwa [show (e : L →ₗ[R] L') ⁅x, y⁆ = ⁅e x, e y⁆ from e.map_lie x y] at hx

end Module.Dual

namespace LieAlgebra

/-- A functional `F : Dual R L` is **Frobenius** if `F.kirillovForm` is bijective. -/
def IsFrobeniusFunctional {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (F : Dual R L) : Prop := Function.Bijective F.kirillovForm

/-- A Lie algebra `L` over `R` is **Frobenius** if it admits a Frobenius functional. -/
def IsFrobenius (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] : Prop :=
  ∃ F : Dual R L, IsFrobeniusFunctional F

section CommRingFrobenius
variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']

/-- Definitional unfolding of `LieAlgebra.IsFrobeniusFunctional`. -/
theorem isFrobeniusFunctional_def (F : Dual R L) :
    IsFrobeniusFunctional F ↔ Function.Bijective F.kirillovForm := Iff.rfl

/-- Definitional unfolding of `LieAlgebra.IsFrobenius`. -/
theorem isFrobenius_def : IsFrobenius R L ↔ ∃ F : Dual R L, IsFrobeniusFunctional F := Iff.rfl

/-- A Frobenius functional has trivial Kirillov kernel. -/
theorem IsFrobeniusFunctional.ker_eq_bot {F : Dual R L} (hF : IsFrobeniusFunctional F) :
    LinearMap.ker F.kirillovForm = ⊥ := LinearMap.ker_eq_bot.mpr hF.1

/-- A Frobenius functional has trivial coadjoint stabilizer. -/
theorem IsFrobeniusFunctional.lieAnnihilator_eq_bot {F : Dual R L} (hF : IsFrobeniusFunctional F) :
    TauCeti.lieAnnihilator R L F = ⊥ := by
  rw [← LieSubalgebra.toSubmodule_inj, ← Dual.ker_kirillovForm, hF.ker_eq_bot,
    LieSubalgebra.bot_toSubmodule]

/-- A Frobenius functional has nondegenerate Kirillov bilinear form. -/
theorem IsFrobeniusFunctional.nondegenerate {F : Dual R L} (hF : IsFrobeniusFunctional F) :
    F.kirillovForm.Nondegenerate :=
  (LinearMap.IsRefl.nondegenerate_iff_separatingLeft F.isAlt_kirillovForm.isRefl).mpr <|
    LinearMap.separatingLeft_iff_ker_eq_bot.mpr hF.ker_eq_bot

/-- The linear equivalence `L ≃ₗ[R] Dual R L` induced by `F.kirillovForm`. -/
noncomputable def IsFrobeniusFunctional.toDualEquiv {F : Dual R L}
    (hF : IsFrobeniusFunctional F) : L ≃ₗ[R] Dual R L := LinearEquiv.ofBijective F.kirillovForm hF

/-- Applying `hF.toDualEquiv` evaluates `F.kirillovForm`. -/
@[simp, grind =] theorem IsFrobeniusFunctional.toDualEquiv_apply {F : Dual R L}
    (hF : IsFrobeniusFunctional F) (x : L) : hF.toDualEquiv x = F.kirillovForm x := rfl

/-- Evaluating `F` on `⁅hF.toDualEquiv.symm α, x⁆` recovers `α x`. -/
theorem IsFrobeniusFunctional.apply_lie_toDualEquiv_symm {F : Dual R L}
    (hF : IsFrobeniusFunctional F) (α : Dual R L) (x : L) :
    F ⁅hF.toDualEquiv.symm α, x⁆ = α x := by
  simpa only [toDualEquiv_apply, Dual.kirillovForm_apply] using
    congrArg (fun g : Dual R L ↦ g x) (hF.toDualEquiv.apply_symm_apply α)

/-- The zero functional on a nontrivial Lie algebra is never Frobenius. -/
theorem not_isFrobeniusFunctional_zero [Nontrivial L] : ¬ IsFrobeniusFunctional (0 : Dual R L) :=
  fun h0 ↦ let ⟨x, hx⟩ := exists_ne (0 : L); hx (h0.1 (by simp))

/-- Every Frobenius functional on a nontrivial Lie algebra is nonzero. -/
theorem IsFrobeniusFunctional.ne_zero [Nontrivial L] {F : Dual R L}
    (hF : IsFrobeniusFunctional F) : F ≠ 0 := fun h ↦ not_isFrobeniusFunctional_zero (h ▸ hF)

/-- Scaling a functional by a unit preserves the Frobenius property. -/
theorem isFrobeniusFunctional_smul_iff {c : R} (hc : IsUnit c) (F : Dual R L) :
    IsFrobeniusFunctional (c • F) ↔ IsFrobeniusFunctional F := by
  obtain ⟨u, rfl⟩ := hc
  let sm : Dual R L → Dual R L := ((u : R) • ·)
  have hsm : Function.Bijective sm := Function.bijective_iff_has_inverse.mpr
    ⟨fun g ↦ (u⁻¹ : Rˣ) • g, fun g ↦ by simp [sm, Units.smul_def, smul_smul],
      fun g ↦ by simp [sm, Units.smul_def, smul_smul]⟩
  have hcomp : ⇑(Dual.kirillovForm ((u : R) • F)) = sm ∘ ⇑F.kirillovForm := by
    ext x y; simp [sm, Dual.kirillovForm_apply]
  rw [isFrobeniusFunctional_def, isFrobeniusFunctional_def, hcomp]
  exact hsm.of_comp_iff' F.kirillovForm

/-- Pulling back a functional along a Lie algebra equivalence preserves the Frobenius property. -/
theorem isFrobeniusFunctional_comp_lieEquiv_iff (e : L ≃ₗ⁅R⁆ L') (F : Dual R L') :
    IsFrobeniusFunctional (F.comp (e : L →ₗ[R] L')) ↔ IsFrobeniusFunctional F := by
  let eDual : Dual R L' ≃ₗ[R] Dual R L := e.toLinearEquiv.dualMap
  have hcomp : ⇑(Dual.kirillovForm (F.comp (e : L →ₗ[R] L'))) =
      ⇑eDual ∘ (⇑F.kirillovForm ∘ ⇑e) := by
    ext x y; rw [Dual.kirillovForm_apply]
    simp only [Function.comp_apply, LinearMap.comp_apply, eDual, LinearEquiv.dualMap_apply,
      Dual.kirillovForm_apply]
    exact congrArg F (e.map_lie x y)
  rw [isFrobeniusFunctional_def, isFrobeniusFunctional_def, hcomp, eDual.bijective.of_comp_iff']
  exact Function.Bijective.of_comp_iff F.kirillovForm e.bijective

/-- Transporting a Frobenius functional forward along `e : L ≃ₗ⁅R⁆ L'`. -/
theorem IsFrobeniusFunctional.comp_lieEquiv_symm (e : L ≃ₗ⁅R⁆ L') {F : Dual R L}
    (hF : IsFrobeniusFunctional F) : IsFrobeniusFunctional (F.comp (e.symm : L' →ₗ[R] L)) :=
  (isFrobeniusFunctional_comp_lieEquiv_iff e.symm F).mpr hF

/-- Being Frobenius is invariant under Lie algebra equivalence. -/
theorem isFrobenius_iff_of_lieEquiv (e : L ≃ₗ⁅R⁆ L') : IsFrobenius R L ↔ IsFrobenius R L' :=
  ⟨fun ⟨F, hF⟩ ↦ ⟨F.comp (e.symm : L' →ₗ[R] L), hF.comp_lieEquiv_symm e⟩,
    fun ⟨F, hF⟩ ↦ ⟨F.comp (e : L →ₗ[R] L'), (isFrobeniusFunctional_comp_lieEquiv_iff e F).mpr hF⟩⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Determinant criterion**: `F` is Frobenius iff `IsUnit (toMatrix b F.kirillovForm).det`. -/
theorem isFrobeniusFunctional_iff_isUnit_det (b : Basis ι R L) (F : Dual R L) :
    IsFrobeniusFunctional F ↔ IsUnit (BilinForm.toMatrix b F.kirillovForm).det := by
  let f : L →ₗ[R] Dual R L := F.kirillovForm
  let M : Matrix ι ι R := LinearMap.toMatrix b b.dualBasis f
  have hMt : M = (BilinForm.toMatrix b F.kirillovForm)ᵀ := by
    ext i j; dsimp only [M]
    rw [LinearMap.toMatrix_apply, Matrix.transpose_apply, BilinForm.toMatrix_apply,
      b.dualBasis_repr]
  rw [isFrobeniusFunctional_def, ← Matrix.det_transpose, ← hMt, ← Matrix.isUnit_iff_isUnit_det]
  refine ⟨fun hbij ↦ ?_, fun ⟨U, hU⟩ ↦ ?_⟩
  · let e := LinearEquiv.ofBijective f hbij
    let g : Dual R L →ₗ[R] L := e.symm.toLinearMap
    refine ⟨⟨M, LinearMap.toMatrix b.dualBasis b g, ?_, ?_⟩, rfl⟩
    · rw [← LinearMap.toMatrix_comp b.dualBasis b b.dualBasis f g,
        show f.comp g = LinearMap.id from LinearMap.ext fun α ↦ e.apply_symm_apply α,
        LinearMap.toMatrix_id]
    · rw [← LinearMap.toMatrix_comp b b.dualBasis b g f,
        show g.comp f = LinearMap.id from LinearMap.ext fun x ↦ e.symm_apply_apply x,
        LinearMap.toMatrix_id]
  · let g : Dual R L →ₗ[R] L := (LinearMap.toMatrix b.dualBasis b).symm U.inv
    have hfg : f.comp g = LinearMap.id := (LinearMap.toMatrix b.dualBasis b.dualBasis).injective <|
      by rw [LinearMap.toMatrix_comp b.dualBasis b b.dualBasis f g, LinearMap.toMatrix_id,
          LinearEquiv.apply_symm_apply]; exact (congrArg (· * U.inv) hU.symm).trans U.val_inv
    have hgf : g.comp f = LinearMap.id := (LinearMap.toMatrix b b).injective <|
      by rw [LinearMap.toMatrix_comp b b.dualBasis b g f, LinearMap.toMatrix_id,
          LinearEquiv.apply_symm_apply]; exact (congrArg (U.inv * ·) hU.symm).trans U.inv_val
    exact Function.bijective_iff_has_inverse.mpr
      ⟨g, fun x ↦ LinearMap.congr_fun hgf x, fun α ↦ LinearMap.congr_fun hfg α⟩

/-- The Kirillov Gram matrix in any finite basis `b` is skew-symmetric (`Mᵀ = -M`). -/
theorem transpose_toMatrix_kirillovForm (b : Basis ι R L) (F : Dual R L) :
    (BilinForm.toMatrix b F.kirillovForm)ᵀ = -(BilinForm.toMatrix b F.kirillovForm) := by
  ext i j; rw [Matrix.transpose_apply, Matrix.neg_apply, BilinForm.toMatrix_apply,
    BilinForm.toMatrix_apply, Dual.kirillovForm_swap]

end CommRingFrobenius

/-- Dimension of `LinearMap.ker F.kirillovForm` (intended for finite-dimensional `L`). -/
noncomputable def functionalIndex {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (F : Dual K L) : ℕ := finrank K (LinearMap.ker F.kirillovForm)

/-- Minimum of `functionalIndex F` over `Dual K L` (intended for finite-dimensional `L`). -/
noncomputable def index (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] : ℕ :=
  sInf {k : ℕ | ∃ F : Dual K L, functionalIndex F = k}

section FieldIndexAPI
variable {K L L' : Type*} [Field K] [LieRing L] [LieAlgebra K L] [LieRing L'] [LieAlgebra K L']

/-- Definitional unfolding of `LieAlgebra.functionalIndex`. -/
theorem functionalIndex_def (F : Dual K L) :
    functionalIndex F = finrank K (LinearMap.ker F.kirillovForm) := rfl

/-- `functionalIndex F` equals the dimension of `TauCeti.lieAnnihilator K L F`. -/
theorem functionalIndex_eq_finrank_lieAnnihilator (F : Dual K L) :
    functionalIndex F = finrank K (TauCeti.lieAnnihilator K L F) := by
  rw [functionalIndex_def, Dual.ker_kirillovForm]; rfl

/-- The zero functional has functional index equal to `finrank K L`. -/
@[simp] theorem functionalIndex_zero : functionalIndex (0 : Dual K L) = finrank K L := by
  rw [functionalIndex_def, Dual.kirillovForm_zero, LinearMap.ker_zero]; exact finrank_top K L

/-- On a finite-dimensional Lie algebra, `functionalIndex F ≤ finrank K L`. -/
theorem functionalIndex_le_finrank [FiniteDimensional K L] (F : Dual K L) :
    functionalIndex F ≤ finrank K L := Submodule.finrank_le _

/-- Scaling by a nonzero scalar preserves `functionalIndex`. -/
theorem functionalIndex_smul {c : K} (hc : c ≠ 0) (F : Dual K L) :
    functionalIndex (c • F) = functionalIndex F := by
  rw [functionalIndex_def, functionalIndex_def,
    Dual.ker_kirillovForm_smul (isUnit_iff_ne_zero.mpr hc)]

/-- Pulling back a functional along a Lie algebra equivalence preserves `functionalIndex`. -/
theorem functionalIndex_comp_lieEquiv (e : L ≃ₗ⁅K⁆ L') (F : Dual K L') :
    functionalIndex (F.comp (e : L →ₗ[K] L')) = functionalIndex F := by
  rw [functionalIndex_def, functionalIndex_def, Dual.ker_kirillovForm_comp_lieEquiv]
  exact ({ toFun := fun x ↦ ⟨e x.val, x.property⟩, map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _)
           map_smul' := fun _ _ ↦ Subtype.ext (map_smul e _ _)
           invFun := fun y ↦ ⟨e.symm y.val, by
             change e (e.symm y.val) ∈ LinearMap.ker F.kirillovForm
             rw [e.apply_symm_apply]; exact y.property⟩
           left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
           right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val) } :
    ((LinearMap.ker F.kirillovForm).comap (e : L →ₗ[K] L')) ≃ₗ[K]
      LinearMap.ker F.kirillovForm).finrank_eq

/-- Definitional unfolding of `LieAlgebra.index`. -/
theorem index_def : index K L = sInf {k : ℕ | ∃ F : Dual K L, functionalIndex F = k} := rfl

/-- The index is a lower bound for every functional's index. -/
theorem index_le_functionalIndex (F : Dual K L) : index K L ≤ functionalIndex F :=
  Nat.sInf_le ⟨F, rfl⟩

/-- The index is attained by some linear functional `F : Dual K L`. -/
theorem exists_functionalIndex_eq_index : ∃ F : Dual K L, functionalIndex F = index K L :=
  Nat.sInf_mem (s := {k : ℕ | ∃ F : Dual K L, functionalIndex F = k})
    ⟨functionalIndex (0 : Dual K L), 0, rfl⟩

/-- On a finite-dimensional Lie algebra, `index K L ≤ finrank K L`. -/
theorem index_le_finrank [FiniteDimensional K L] : index K L ≤ finrank K L :=
  (index_le_functionalIndex (0 : Dual K L)).trans (functionalIndex_le_finrank 0)

/-- The index of a Lie algebra is invariant under Lie algebra equivalence. -/
theorem index_congr (e : L ≃ₗ⁅K⁆ L') : index K L = index K L' := by
  refine le_antisymm ?_ ?_
  · obtain ⟨F, hF⟩ := exists_functionalIndex_eq_index (K := K) (L := L')
    exact (index_le_functionalIndex (F.comp (e : L →ₗ[K] L'))).trans_eq
      ((functionalIndex_comp_lieEquiv e F).trans hF)
  · obtain ⟨F, hF⟩ := exists_functionalIndex_eq_index (K := K) (L := L)
    exact (index_le_functionalIndex (F.comp (e.symm : L' →ₗ[K] L))).trans_eq
      ((functionalIndex_comp_lieEquiv e.symm F).trans hF)

/-- A functional `F` is an **index (regular) functional** if `functionalIndex F = index K L`. -/
def IsIndexFunctional (F : Dual K L) : Prop := functionalIndex F = index K L

/-- Definitional unfolding of `LieAlgebra.IsIndexFunctional`. -/
theorem isIndexFunctional_def (F : Dual K L) :
    IsIndexFunctional F ↔ functionalIndex F = index K L := Iff.rfl

/-- Nonzero scalar multiplication preserves index functionals. -/
theorem isIndexFunctional_smul_iff {c : K} (hc : c ≠ 0) (F : Dual K L) :
    IsIndexFunctional (c • F) ↔ IsIndexFunctional F := by
  rw [isIndexFunctional_def, isIndexFunctional_def, functionalIndex_smul hc]

/-- Pulling back along a Lie algebra equivalence preserves index functionals. -/
theorem isIndexFunctional_comp_lieEquiv_iff (e : L ≃ₗ⁅K⁆ L') (F : Dual K L') :
    IsIndexFunctional (F.comp (e : L →ₗ[K] L')) ↔ IsIndexFunctional F := by
  rw [isIndexFunctional_def, isIndexFunctional_def,
    functionalIndex_comp_lieEquiv e F, index_congr e]

/-- Nonzero scalar multiplication preserves Frobenius functionals over a field. -/
theorem isFrobeniusFunctional_smul_iff₀ {c : K} (hc : c ≠ 0) (F : Dual K L) :
    IsFrobeniusFunctional (c • F) ↔ IsFrobeniusFunctional F :=
  isFrobeniusFunctional_smul_iff (isUnit_iff_ne_zero.mpr hc) F

/-- Relative to any finite basis `b` over `K`, `F` is Frobenius iff its Gram det is nonzero. -/
theorem isFrobeniusFunctional_iff_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι K L) (F : Dual K L) :
    IsFrobeniusFunctional F ↔ (BilinForm.toMatrix b F.kirillovForm).det ≠ 0 := by
  rw [isFrobeniusFunctional_iff_isUnit_det b F, isUnit_iff_ne_zero]

section FiniteDim
variable [FiniteDimensional K L]

/-- On a finite-dimensional Lie algebra, `F` is Frobenius iff `ker F.kirillovForm = ⊥`. -/
theorem isFrobeniusFunctional_iff_ker_eq_bot (F : Dual K L) :
    IsFrobeniusFunctional F ↔ LinearMap.ker F.kirillovForm = ⊥ := by
  refine ⟨IsFrobeniusFunctional.ker_eq_bot, fun hker ↦ ?_⟩
  have hinj : Function.Injective (F.kirillovForm : L →ₗ[K] Dual K L) := LinearMap.ker_eq_bot.mp hker
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := K) (V := L)).symm).mp hinj⟩

/-- On a finite-dimensional Lie algebra, `F` is Frobenius iff `F.kirillovForm` is nondegenerate. -/
theorem isFrobeniusFunctional_iff_nondegenerate (F : Dual K L) :
    IsFrobeniusFunctional F ↔ F.kirillovForm.Nondegenerate := by
  rw [isFrobeniusFunctional_iff_ker_eq_bot, BilinForm.nondegenerate_iff_ker_eq_bot]

/-- On a finite-dimensional Lie algebra, `F` is Frobenius iff its coadjoint stabilizer is `⊥`. -/
theorem isFrobeniusFunctional_iff_lieAnnihilator_eq_bot (F : Dual K L) :
    IsFrobeniusFunctional F ↔ TauCeti.lieAnnihilator K L F = ⊥ := by
  rw [isFrobeniusFunctional_iff_ker_eq_bot, Dual.ker_kirillovForm,
    ← LieSubalgebra.toSubmodule_inj, LieSubalgebra.bot_toSubmodule]

/-- On a finite-dimensional Lie algebra, `F` is Frobenius iff `functionalIndex F = 0`. -/
theorem isFrobeniusFunctional_iff_functionalIndex_eq_zero (F : Dual K L) :
    IsFrobeniusFunctional F ↔ functionalIndex F = 0 := by
  rw [isFrobeniusFunctional_iff_ker_eq_bot, functionalIndex_def, Submodule.finrank_eq_zero]

/-- **5-way TFAE for Frobenius functionals** on a finite-dimensional Lie algebra over `K`. -/
theorem tfae_isFrobeniusFunctional {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι K L) (F : Dual K L) :
    [IsFrobeniusFunctional F, F.kirillovForm.Nondegenerate, LinearMap.ker F.kirillovForm = ⊥,
      TauCeti.lieAnnihilator K L F = ⊥, IsUnit (BilinForm.toMatrix b F.kirillovForm).det].TFAE := by
  simp only [List.TFAE, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    ← isFrobeniusFunctional_iff_nondegenerate F, ← isFrobeniusFunctional_iff_ker_eq_bot F,
    ← isFrobeniusFunctional_iff_lieAnnihilator_eq_bot F,
    ← isFrobeniusFunctional_iff_isUnit_det b F, iff_self, and_self]

/-- On a finite-dimensional Lie algebra over `K`, `L` is Frobenius iff `index K L = 0`. -/
theorem isFrobenius_iff_index_eq_zero : IsFrobenius K L ↔ index K L = 0 := by
  refine ⟨fun ⟨F, hF⟩ ↦ Nat.eq_zero_of_le_zero <|
    ((isFrobeniusFunctional_iff_functionalIndex_eq_zero F).mp hF) ▸ index_le_functionalIndex F,
    fun hidx ↦ ?_⟩
  obtain ⟨F, hF⟩ := exists_functionalIndex_eq_index (K := K) (L := L)
  exact ⟨F, (isFrobeniusFunctional_iff_functionalIndex_eq_zero F).mpr (hF.trans hidx)⟩

/-- `L` is Frobenius iff some `F.kirillovForm` is nondegenerate (finite-dimensional case). -/
theorem isFrobenius_iff_exists_nondegenerate_kirillovForm :
    IsFrobenius K L ↔ ∃ F : Dual K L, F.kirillovForm.Nondegenerate :=
  exists_congr isFrobeniusFunctional_iff_nondegenerate

/-- **3-way TFAE for Frobenius Lie algebras** over a field `K`. -/
theorem tfae_isFrobenius :
    [IsFrobenius K L, index K L = 0, ∃ F : Dual K L, F.kirillovForm.Nondegenerate].TFAE := by
  simp only [List.TFAE, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    ← isFrobenius_iff_index_eq_zero, ← isFrobenius_iff_exists_nondegenerate_kirillovForm,
    iff_self, and_self]

/-- **Even parity of coadjoint orbit dimension**: `finrank K L - functionalIndex F` is even. -/
theorem even_finrank_sub_functionalIndex (F : Dual K L) :
    Even (finrank K L - functionalIndex F) := by
  have hadd := Submodule.finrank_quotient_add_finrank (TauCeti.lieAnnihilator K L F).toSubmodule
  have hsub : finrank K L - functionalIndex F =
      finrank K (L ⧸ (TauCeti.lieAnnihilator K L F).toSubmodule) := by
    rw [functionalIndex_def, Dual.ker_kirillovForm]; omega
  exact hsub ▸ BilinForm.IsAlt.even_finrank F.isAlt_kksForm F.kksForm_nondegenerate

/-- Every Frobenius Lie algebra over a field has even dimension. -/
theorem even_finrank_of_isFrobenius (hL : IsFrobenius K L) : Even (finrank K L) :=
  let ⟨F, hF⟩ := hL; BilinForm.IsAlt.even_finrank F.isAlt_kirillovForm hF.nondegenerate

/-- `finrank K L - index K L` is always even on a finite-dimensional Lie algebra. -/
theorem even_finrank_sub_index : Even (finrank K L - index K L) := by
  obtain ⟨F, hF⟩ := exists_functionalIndex_eq_index (K := K) (L := L)
  exact hF ▸ even_finrank_sub_functionalIndex F

end FiniteDim
end FieldIndexAPI

/-! ### Part 2: Principal Element -/

section PrincipalElement
variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']

/-- The **principal element** `hF.toDualEquiv.symm F : L` (zero junk values). -/
noncomputable def principalElement {F : Dual R L} (hF : IsFrobeniusFunctional F) : L :=
  hF.toDualEquiv.symm F

/-- Definitional unfolding of `LieAlgebra.principalElement`. -/
theorem principalElement_def {F : Dual R L} (hF : IsFrobeniusFunctional F) :
    principalElement hF = hF.toDualEquiv.symm F := rfl

/-- Applying `F.kirillovForm` to `principalElement hF` returns `F`. -/
@[simp, grind =] theorem kirillovForm_principalElement {F : Dual R L}
    (hF : IsFrobeniusFunctional F) : F.kirillovForm (principalElement hF) = F :=
  hF.toDualEquiv.apply_symm_apply F

/-- Defining bracket identity `F ⁅principalElement hF, x⁆ = F x`. -/
@[simp, grind =] theorem apply_lie_principalElement {F : Dual R L}
    (hF : IsFrobeniusFunctional F) (x : L) : F ⁅principalElement hF, x⁆ = F x :=
  hF.apply_lie_toDualEquiv_symm F x

/-- Adjoint composition form: `F ∘ₗ ad R L (principalElement hF) = F`. -/
theorem comp_ad_principalElement {F : Dual R L} (hF : IsFrobeniusFunctional F) :
    F.comp (LieAlgebra.ad R L (principalElement hF)) = F :=
  LinearMap.ext (apply_lie_principalElement hF)

/-- Any Frobenius functional vanishes on its own principal element. -/
@[simp] theorem apply_principalElement {F : Dual R L} (hF : IsFrobeniusFunctional F) :
    F (principalElement hF) = 0 := by
  rw [← apply_lie_principalElement hF (principalElement hF), lie_self, map_zero]

/-- Uniqueness characterization of `principalElement hF`. -/
theorem eq_principalElement_iff {F : Dual R L} (hF : IsFrobeniusFunctional F) (x : L) :
    x = principalElement hF ↔ ∀ y : L, F ⁅x, y⁆ = F y :=
  ⟨fun hx y ↦ hx ▸ apply_lie_principalElement hF y, fun hx ↦ hF.1 <| LinearMap.ext fun y ↦ by
    rw [Dual.kirillovForm_apply, kirillovForm_principalElement, hx y]⟩

/-- On a nontrivial Lie algebra, the principal element of any Frobenius functional is nonzero. -/
theorem principalElement_ne_zero [Nontrivial L] {F : Dual R L} (hF : IsFrobeniusFunctional F) :
    principalElement hF ≠ 0 := fun h0 ↦ hF.ne_zero <| LinearMap.ext fun x ↦ by
  rw [← apply_lie_principalElement hF x, h0, zero_lie, map_zero, LinearMap.zero_apply]

/-- Scaling a Frobenius functional by a unit leaves its principal element unchanged. -/
theorem principalElement_smul {c : R} (hc : IsUnit c) {F : Dual R L}
    (hF : IsFrobeniusFunctional F) :
    principalElement ((isFrobeniusFunctional_smul_iff hc F).mpr hF) = principalElement hF :=
  ((eq_principalElement_iff _ _).mpr fun y ↦ by
    simp only [LinearMap.smul_apply, apply_lie_principalElement]).symm

/-- Over a field, scaling `F` by a nonzero scalar preserves its principal element. -/
theorem principalElement_smul₀ {K : Type*} [Field K] [LieAlgebra K L] {c : K} (hc : c ≠ 0)
    {F : Dual K L} (hF : IsFrobeniusFunctional F) :
    principalElement ((isFrobeniusFunctional_smul_iff₀ hc F).mpr hF) = principalElement hF :=
  principalElement_smul (isUnit_iff_ne_zero.mpr hc) hF

/-- Equivariance of `principalElement` under a Lie algebra equivalence `e : L ≃ₗ⁅R⁆ L'`. -/
theorem principalElement_comp_lieEquiv (e : L ≃ₗ⁅R⁆ L') {F : Dual R L}
    (hF : IsFrobeniusFunctional F) :
    e (principalElement hF) = principalElement (hF.comp_lieEquiv_symm e) := by
  rw [eq_principalElement_iff]; intro y
  change F (e.symm ⁅e (principalElement hF), y⁆) = F (e.symm y)
  rw [e.symm.map_lie, e.symm_apply_apply, apply_lie_principalElement]

end PrincipalElement

/-! ### Part 3: Constant Classical Yang–Baxter Equation (`CYBE`) -/

section CYBE
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The inverse Kirillov map `r♯ : Dual R L →ₗ[R] L` of a Frobenius functional `F`. -/
noncomputable def kirillovRSharp {F : Dual R L} (hF : IsFrobeniusFunctional F) :
    Dual R L →ₗ[R] L := hF.toDualEquiv.symm.toLinearMap

/-- Definitional unfolding of `LieAlgebra.kirillovRSharp`. -/
theorem kirillovRSharp_def {F : Dual R L} (hF : IsFrobeniusFunctional F) :
    kirillovRSharp hF = hF.toDualEquiv.symm.toLinearMap := rfl

/-- `F.kirillovForm` is a left inverse to `kirillovRSharp hF`. -/
@[simp] theorem kirillovForm_kirillovRSharp {F : Dual R L} (hF : IsFrobeniusFunctional F)
    (α : Dual R L) : F.kirillovForm (kirillovRSharp hF α) = α := hF.toDualEquiv.apply_symm_apply α

/-- `kirillovRSharp hF` is a left inverse to `F.kirillovForm`. -/
@[simp] theorem kirillovRSharp_kirillovForm {F : Dual R L} (hF : IsFrobeniusFunctional F) (x : L) :
    kirillovRSharp hF (F.kirillovForm x) = x := hF.toDualEquiv.symm_apply_apply x

/-- Applying `kirillovRSharp hF` to `F` recovers `principalElement hF`. -/
@[simp] theorem kirillovRSharp_self {F : Dual R L} (hF : IsFrobeniusFunctional F) :
    kirillovRSharp hF F = principalElement hF := rfl

/-- Evaluation of `F` on `⁅kirillovRSharp hF α, x⁆` recovers `α x`. -/
theorem apply_lie_kirillovRSharp {F : Dual R L} (hF : IsFrobeniusFunctional F)
    (α : Dual R L) (x : L) : F ⁅kirillovRSharp hF α, x⁆ = α x :=
  hF.apply_lie_toDualEquiv_symm α x

/-- The inverse Kirillov map `kirillovRSharp hF` is skew-symmetric. -/
theorem kirillovRSharp_skew {F : Dual R L} (hF : IsFrobeniusFunctional F) (α β : Dual R L) :
    α (kirillovRSharp hF β) = -β (kirillovRSharp hF α) := by
  rw [← apply_lie_kirillovRSharp hF α, ← apply_lie_kirillovRSharp hF β, ← lie_skew, map_neg]

/-- **Constant CYBE for Frobenius Lie algebras**: `cybeSchouten (kirillovRSharp hF) = 0`. -/
theorem cybeSchouten_kirillovRSharp {F : Dual R L} (hF : IsFrobeniusFunctional F) :
    cybeSchouten (kirillovRSharp hF) = 0 := by
  ext α β; rw [cybeSchouten_apply, LinearMap.zero_apply, LinearMap.zero_apply, sub_eq_zero]
  apply hF.1; ext x
  rw [kirillovForm_kirillovRSharp, commBracket_cybeDualMul_apply, Dual.kirillovForm_apply,
    ← apply_lie_kirillovRSharp hF α, ← apply_lie_kirillovRSharp hF β, leibniz_lie, map_add,
    add_sub_cancel_right]

/-- The dual multiplication `cybeDualMul (kirillovRSharp hF)` is left-symmetric. -/
theorem isLeftSymmetric_cybeDualMul_kirillovRSharp {F : Dual R L} (hF : IsFrobeniusFunctional F) :
    LinearMap.IsLeftSymmetric (cybeDualMul (kirillovRSharp hF)) :=
  isLeftSymmetric_cybeDualMul (kirillovRSharp hF) fun α β ↦ by
    rw [cybeSchouten_kirillovRSharp hF]; rfl

/-- Cyclic coordinate-free CYBE: `α ⁅r♯ β, r♯ γ⁆ + β ⁅r♯ γ, r♯ α⁆ + γ ⁅r♯ α, r♯ β⁆ = 0`. -/
theorem cybe_cyclic_kirillovRSharp {F : Dual R L} (hF : IsFrobeniusFunctional F)
    (α β γ : Dual R L) :
    α ⁅kirillovRSharp hF β, kirillovRSharp hF γ⁆ +
      β ⁅kirillovRSharp hF γ, kirillovRSharp hF α⁆ +
      γ ⁅kirillovRSharp hF α, kirillovRSharp hF β⁆ = 0 := by
  have hα := congrArg α (show cybeSchouten (kirillovRSharp hF) β γ = 0 by
    rw [cybeSchouten_kirillovRSharp hF]; rfl)
  rw [map_zero, cybeSchouten_apply, map_sub, kirillovRSharp_skew hF α,
    commBracket_cybeDualMul_apply, ← lie_skew (kirillovRSharp hF β) (kirillovRSharp hF α),
    map_neg] at hα
  exact neg_eq_zero.mp (by rw [← hα]; abel)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The inverse of the Kirillov Gram matrix is skew-symmetric when `IsUnit M.det`. -/
theorem inv_toMatrix_kirillovForm_transpose (b : Basis ι R L) {F : Dual R L}
    (hdet : IsUnit (BilinForm.toMatrix b F.kirillovForm).det) :
    (BilinForm.toMatrix b F.kirillovForm)⁻¹ᵀ = -(BilinForm.toMatrix b F.kirillovForm)⁻¹ := by
  set M := BilinForm.toMatrix b F.kirillovForm
  have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have ht : -(M⁻¹ᵀ * M) = 1 := by
    have h := congrArg Matrix.transpose hmul
    rwa [Matrix.transpose_mul, Matrix.transpose_one, transpose_toMatrix_kirillovForm b F,
      Matrix.mul_neg] at h
  calc M⁻¹ᵀ = (M⁻¹ᵀ * M) * M⁻¹ := by rw [Matrix.mul_assoc, hmul, Matrix.mul_one]
    _ = -M⁻¹ := by rw [neg_eq_iff_eq_neg.mp ht, Matrix.neg_mul, Matrix.one_mul]

/-- Entrywise skew-symmetry of the inverse Kirillov Gram matrix: `M⁻¹ j i = -M⁻¹ i j`. -/
theorem inv_toMatrix_kirillovForm_swap (b : Basis ι R L) {F : Dual R L}
    (hdet : IsUnit (BilinForm.toMatrix b F.kirillovForm).det) (i j : ι) :
    (BilinForm.toMatrix b F.kirillovForm)⁻¹ j i = -(BilinForm.toMatrix b F.kirillovForm)⁻¹ i j :=
  congrArg (fun A : Matrix ι ι R ↦ A i j) (inv_toMatrix_kirillovForm_transpose b hdet)

/-- Action of `kirillovRSharp hF` on the dual basis: `∑ i, M⁻¹ j i • b i`. -/
theorem kirillovRSharp_dualBasis (b : Basis ι R L) {F : Dual R L}
    (hF : IsFrobeniusFunctional F) (j : ι) :
    kirillovRSharp hF (b.dualBasis j) =
      ∑ i : ι, (BilinForm.toMatrix b F.kirillovForm)⁻¹ j i • b i := by
  set M := BilinForm.toMatrix b F.kirillovForm
  have hinv : M⁻¹ * M = 1 :=
    Matrix.nonsing_inv_mul M ((isFrobeniusFunctional_iff_isUnit_det b F).mp hF)
  apply hF.1; rw [kirillovForm_kirillovRSharp]; apply b.ext; intro k
  rw [map_sum, LinearMap.sum_apply,
    show (∑ i : ι, F.kirillovForm (M⁻¹ j i • b i) (b k)) = (M⁻¹ * M) j k from
      (Finset.sum_congr rfl fun i _ ↦ by simp [M, BilinForm.toMatrix_apply, smul_eq_mul]).trans
        (Matrix.mul_apply ..).symm,
    hinv, Matrix.one_apply, b.dualBasis_apply_self]
  by_cases hjk : j = k <;> simp [hjk, eq_comm]

/-- **Coordinate CYBE** over `R`: for a finite basis `b` and `IsUnit M.det`, `M⁻¹` solves CYBE. -/
theorem cybe_coord_inv_toMatrix_kirillovForm (b : Basis ι R L) {F : Dual R L}
    (hdet : IsUnit (BilinForm.toMatrix b F.kirillovForm).det) (a c d : ι) :
    (∑ i : ι, ∑ k : ι, (BilinForm.toMatrix b F.kirillovForm)⁻¹ i c *
        (BilinForm.toMatrix b F.kirillovForm)⁻¹ k d * b.repr ⁅b i, b k⁆ a) +
    (∑ j : ι, ∑ k : ι, (BilinForm.toMatrix b F.kirillovForm)⁻¹ a j *
        (BilinForm.toMatrix b F.kirillovForm)⁻¹ k d * b.repr ⁅b j, b k⁆ c) +
    (∑ j : ι, ∑ l : ι, (BilinForm.toMatrix b F.kirillovForm)⁻¹ a j *
        (BilinForm.toMatrix b F.kirillovForm)⁻¹ c l * b.repr ⁅b j, b l⁆ d) = 0 := by
  set M := BilinForm.toMatrix b F.kirillovForm
  have hF := (isFrobeniusFunctional_iff_isUnit_det b F).mpr hdet
  have hswap := inv_toMatrix_kirillovForm_swap b hdet
  have eval (p q r : ι) :
      b.dualBasis p ⁅kirillovRSharp hF (b.dualBasis q), kirillovRSharp hF (b.dualBasis r)⁆ =
        ∑ i : ι, ∑ k : ι, M⁻¹ q i * M⁻¹ r k * b.repr ⁅b i, b k⁆ p := by
    rw [kirillovRSharp_dualBasis b hF q, kirillovRSharp_dualBasis b hF r, sum_lie_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ (map_sum _ _ _).trans <|
      Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_lie, lie_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, b.dualBasis_apply]; ring
  have hcyc := cybe_cyclic_kirillovRSharp hF (b.dualBasis a) (b.dualBasis c) (b.dualBasis d)
  rw [eval a c d, eval c d a, eval d a c] at hcyc
  have ht1 : (∑ i : ι, ∑ k : ι, M⁻¹ c i * M⁻¹ d k * b.repr ⁅b i, b k⁆ a) =
      ∑ i : ι, ∑ k : ι, M⁻¹ i c * M⁻¹ k d * b.repr ⁅b i, b k⁆ a :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [hswap i c, hswap k d, neg_mul_neg]
  have ht2 : (∑ k : ι, ∑ j : ι, M⁻¹ d k * M⁻¹ a j * b.repr ⁅b k, b j⁆ c) =
      ∑ j : ι, ∑ k : ι, M⁻¹ a j * M⁻¹ k d * b.repr ⁅b j, b k⁆ c :=
    Finset.sum_comm.trans <| Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [hswap k d, ← lie_skew (b j) (b k), map_neg, neg_apply]; ring
  rwa [ht1, ht2] at hcyc

end CYBE
end LieAlgebra

/-! ### Part 4: Saturated (Self-Normalizing) Lie Subalgebras -/

namespace LieSubalgebra
variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']

/-- A Lie subalgebra `f : LieSubalgebra R L` is **saturated** if `f.normalizer = f`. -/
def IsSaturated (f : LieSubalgebra R L) : Prop := f.normalizer = f

/-- Definitional unfolding of `LieSubalgebra.IsSaturated`. -/
theorem isSaturated_def (f : LieSubalgebra R L) : f.IsSaturated ↔ f.normalizer = f := Iff.rfl

/-- `f` is saturated iff `f.normalizer ≤ f`. -/
theorem isSaturated_iff_normalizer_le (f : LieSubalgebra R L) : f.IsSaturated ↔ f.normalizer ≤ f :=
  ⟨fun h ↦ h.le, fun h ↦ le_antisymm h f.le_normalizer⟩

/-- `f` is saturated iff every Lie subalgebra `h ≥ f` in which `f` is an ideal equals `f`. -/
theorem isSaturated_iff_eq_of_le_normalizer (f : LieSubalgebra R L) :
    f.IsSaturated ↔
      ∀ h : LieSubalgebra R L, f ≤ h → (∀ x ∈ h, ∀ y ∈ f, ⁅x, y⁆ ∈ f) → h = f := by
  rw [isSaturated_iff_normalizer_le]
  exact ⟨fun hs h hl hi ↦ le_antisymm (fun x hx ↦ hs ((f.mem_normalizer_iff x).mpr (hi x hx))) hl,
    fun h ↦ (h f.normalizer f.le_normalizer fun x hx ↦ (f.mem_normalizer_iff x).mp hx).le⟩

/-- `f` is saturated iff no strictly larger Lie subalgebra `h > f` contains `f` as an ideal. -/
theorem isSaturated_iff_not_exists_lt_ideal (f : LieSubalgebra R L) :
    f.IsSaturated ↔ ¬ ∃ h : LieSubalgebra R L, f < h ∧ ∀ x ∈ h, ∀ y ∈ f, ⁅x, y⁆ ∈ f := by
  rw [isSaturated_iff_eq_of_le_normalizer]
  refine ⟨fun hs ⟨h, hlt, hi⟩ ↦ hlt.ne' (hs h hlt.le hi), fun hno h hl hi ↦ ?_⟩
  by_contra hne; exact hno ⟨h, lt_of_le_of_ne hl (Ne.symm hne), hi⟩

/-- The whole Lie algebra `⊤` is always saturated. -/
theorem isSaturated_top : (⊤ : LieSubalgebra R L).IsSaturated :=
  (isSaturated_iff_normalizer_le ⊤).mpr le_top

/-- Every Cartan subalgebra is saturated. -/
theorem isSaturated_of_isCartanSubalgebra (H : LieSubalgebra R L) [H.IsCartanSubalgebra] :
    H.IsSaturated := IsCartanSubalgebra.self_normalizing

/-- Saturation is preserved by Lie algebra equivalences. -/
theorem isSaturated_map_lieEquiv_iff (e : L ≃ₗ⁅R⁆ L') (f : LieSubalgebra R L) :
    (f.map (e : L →ₗ⁅R⁆ L')).IsSaturated ↔ f.IsSaturated := by
  rw [isSaturated_def, isSaturated_def, normalizer_map_lieEquiv]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  ext x; simpa [mem_map_submodule, Submodule.mem_map_equiv] using SetLike.ext_iff.mp h (e x)

/-- Every subalgebra containing a Cartan subalgebra is saturated when `L` is Noetherian and
Artinian (in particular, finite-dimensional over a field). -/
theorem isSaturated_of_isCartanSubalgebra_le [IsNoetherian R L] [IsArtinian R L]
    {H f : LieSubalgebra R L} [H.IsCartanSubalgebra] (hHf : H ≤ f) : f.IsSaturated := by
  rw [isSaturated_iff_normalizer_le]
  let N : LieSubmodule R H L :=
    { carrier := f.normalizer, add_mem' := f.normalizer.add_mem
      zero_mem' := f.normalizer.zero_mem, smul_mem' := fun c _ hx ↦ f.normalizer.smul_mem c hx
      lie_mem := fun {h _} hx ↦ f.normalizer.lie_mem (f.le_normalizer (hHf h.property)) hx }
  have hpos_le : ∀ z : N, z ∈ LieModule.posFittingComp R H N → (z : L) ∈ f := by
    intro z hz; rw [LieModule.posFittingComp] at hz
    induction hz using LieSubmodule.iSup_induction' with
    | zero => exact f.zero_mem
    | add _ _ _ _ ha hb => exact f.add_mem ha hb
    | mem h w hw =>
      obtain ⟨y, hy⟩ := (LieModule.mem_posFittingCompOf R h w).mp hw 1
      have hbr : ⁅(h : L), (y : L)⁆ = (w : L) := by
        simpa [pow_one] using congrArg (fun u : N ↦ (u : L)) hy
      rw [← hbr, ← lie_skew]
      exact f.neg_mem (((f.mem_normalizer_iff (y : L)).mp y.property) (h : L) (hHf h.property))
  intro x hx
  have hmem : (⟨x, hx⟩ : N) ∈
      LieModule.genWeightSpace N (0 : H → R) ⊔ LieModule.posFittingComp R H N := by
    rw [(LieModule.isCompl_genWeightSpace_zero_posFittingComp R H N).sup_eq_top]
    exact LieSubmodule.mem_top _
  rcases Submodule.mem_sup.mp hmem with ⟨x₀, hx₀, x₁, hx₁, hsum⟩
  have hx_eq : x = (x₀ : L) + (x₁ : L) := by
    simpa using (congrArg (fun z : N ↦ (z : L)) hsum).symm
  have hx₀_mem : (x₀ : L) ∈ f := hHf <| by
    change (x₀ : L) ∈ H.toLieSubmodule; rw [← LieAlgebra.rootSpace_zero_eq R L H]
    exact LieModule.map_genWeightSpace_le N.incl ⟨x₀, hx₀, rfl⟩
  exact hx_eq ▸ f.add_mem hx₀_mem (hpos_le x₁ hx₁)

end LieSubalgebra

/-! ### Part 5: Non-Frobenius Theorems for Invariant-Form, Killing, and Simple Lie Algebras -/

namespace LieAlgebra

/-- Any nontrivial Lie algebra over `R` with a surjective Lie-invariant form is not Frobenius. -/
theorem not_isFrobenius_of_lieInvariant_surjective {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [Nontrivial L] {B : BilinForm R L} (hinv : B.lieInvariant L)
    (hsurj : Function.Surjective B) : ¬ IsFrobenius R L := by
  rintro ⟨F, hF⟩; obtain ⟨z, hz⟩ := hsurj F
  have hker : F.kirillovForm z = 0 := by
    ext y; rw [Dual.kirillovForm_apply, LinearMap.zero_apply, ← hz]
    have h := hinv z z y; rw [lie_self, map_zero, LinearMap.zero_apply] at h
    exact neg_eq_zero.mp h.symm
  exact hF.ne_zero (by rw [← hz, hF.1 (hker.trans (map_zero _).symm), map_zero])

section NonFrobeniusField
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- No nontrivial Lie algebra over `K` with a nondegenerate invariant form is Frobenius. -/
theorem not_isFrobenius_of_lieInvariant_nondegenerate [Nontrivial L] [FiniteDimensional K L]
    {B : BilinForm K L} (hinv : B.lieInvariant L) (hnd : B.Nondegenerate) : ¬ IsFrobenius K L :=
  not_isFrobenius_of_lieInvariant_surjective hinv <|
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := K) (V := L)).symm).mp
      (LinearMap.ker_eq_bot.mp hnd.ker_eq_bot)

/-- A nontrivial Lie algebra over `K` with a nondegenerate invariant form has `0 < index K L`. -/
theorem zero_lt_index_of_lieInvariant_nondegenerate [Nontrivial L] [FiniteDimensional K L]
    {B : BilinForm K L} (hinv : B.lieInvariant L) (hnd : B.Nondegenerate) : 0 < index K L :=
  Nat.pos_of_ne_zero fun h0 ↦
    not_isFrobenius_of_lieInvariant_nondegenerate hinv hnd (isFrobenius_iff_index_eq_zero.mpr h0)

/-- No nontrivial Killing Lie algebra over `K` is Frobenius (`TauCeti.finite_of_isKilling`). -/
theorem not_isFrobenius_of_isKilling [Nontrivial L] [IsKilling K L] : ¬ IsFrobenius K L := by
  have := TauCeti.finite_of_isKilling (R := K) (L := L)
  exact not_isFrobenius_of_lieInvariant_nondegenerate
    (LieModule.traceForm_lieInvariant K L L) (IsKilling.killingForm_nondegenerate K L)

/-- Every nontrivial Killing Lie algebra over `K` has strictly positive index. -/
theorem zero_lt_index_of_isKilling [Nontrivial L] [IsKilling K L] : 0 < index K L := by
  have := TauCeti.finite_of_isKilling (R := K) (L := L)
  exact Nat.pos_of_ne_zero fun h0 ↦
    not_isFrobenius_of_isKilling (isFrobenius_iff_index_eq_zero.mpr h0)

/-- In characteristic zero, no nontrivial finite-dimensional semisimple Lie algebra is Frobenius. -/
theorem not_isFrobenius_of_hasTrivialRadical [CharZero K] [Nontrivial L] [FiniteDimensional K L]
    [HasTrivialRadical K L] : ¬ IsFrobenius K L := not_isFrobenius_of_isKilling

/-- In characteristic zero, no finite-dimensional simple Lie algebra is Frobenius. -/
theorem not_isFrobenius_of_isSimple [CharZero K] [FiniteDimensional K L] [IsSimple K L] :
    ¬ IsFrobenius K L := by have := IsSimple.nontrivial K L; exact not_isFrobenius_of_isKilling

end NonFrobeniusField
end LieAlgebra

/-! ### Part 6: Symplectic Darboux Decomposition & Gram-Determinant Rank Bound -/

namespace LinearMap.BilinForm

/-- **Gram-determinant rank bound**: `IsUnit det` gives `card ι + finrank ker ≤ finrank V`. -/
theorem card_add_finrank_ker_le_of_isUnit_det {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Fintype ι] [DecidableEq ι] (B : BilinForm K V)
    (u : ι → V) (hdet : IsUnit (Matrix.of fun i j ↦ B (u i) (u j)).det) :
    Fintype.card ι + finrank K (LinearMap.ker B) ≤ finrank K V := by
  set G : Matrix ι ι K := Matrix.of fun i j ↦ B (u i) (u j)
  have hli : LinearIndependent K u := B.linearIndependent_of_det_ne_zero hdet.ne_zero
  have hdisj : Disjoint (Submodule.span K (Set.range u)) (LinearMap.ker B) := by
    rw [Submodule.disjoint_def]; intro v hv_span hv_ker
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hv_span
    have hcG : c ᵥ* G = 0 := by
      ext j; rw [Matrix.vecMul, dotProduct, Pi.zero_apply]
      simpa [G, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using
        congrArg (fun g : Dual K V ↦ g (u j)) (LinearMap.mem_ker.mp hv_ker)
    have hc0 : c = 0 := by
      simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv G hdet] using
        congrArg (fun r : ι → K ↦ r ᵥ* G⁻¹) hcG
    simp [hc0]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span K (Set.range u)) (LinearMap.ker B)
  rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_eq_card hli] at hsup
  exact hsup ▸ Submodule.finrank_le _

end LinearMap.BilinForm

namespace LieAlgebra
section DarbouxAndGram
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

/-- Invertible `(F ⁅u i, u j⁆)` gives `card ι + functionalIndex F ≤ finrank K L`. -/
theorem card_add_functionalIndex_le_of_isUnit_gram_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Dual K L) (u : ι → L) (hdet : IsUnit (Matrix.of fun i j ↦ F ⁅u i, u j⁆).det) :
    Fintype.card ι + functionalIndex F ≤ finrank K L :=
  BilinForm.card_add_finrank_ker_le_of_isUnit_det F.kirillovForm u
    (by simpa only [Dual.kirillovForm_apply] using hdet)

/-- If `(F ⁅u i, u j⁆)` has unit determinant, then `index K L ≤ finrank K L - card ι`. -/
theorem index_le_finrank_sub_of_isUnit_gram_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Dual K L) (u : ι → L) (hdet : IsUnit (Matrix.of fun i j ↦ F ⁅u i, u j⁆).det) :
    index K L ≤ finrank K L - Fintype.card ι := by
  have := card_add_functionalIndex_le_of_isUnit_gram_det F u hdet
  have := index_le_functionalIndex F; omega

/-- **Symplectic Darboux complement decomposition**: lifts a symplectic basis of `F.kksForm` on
`L ⧸ L_F` to a complement `V₁` of `LinearMap.ker F.kirillovForm` with Darboux basis `(x, y)`. -/
theorem exists_darboux_decomposition (F : Dual K L) :
    ∃ (m : ℕ) (V₁ : Submodule K L) (x y : Fin m → L),
      IsCompl V₁ (LinearMap.ker F.kirillovForm) ∧
      V₁ = Submodule.span K (Set.range (Sum.elim x y)) ∧
      LinearIndependent K (Sum.elim x y) ∧ 2 * m + functionalIndex F = finrank K L ∧
      (∀ i j, F ⁅x i, y j⁆ = if i = j then 1 else 0) ∧
      (∀ i j, F ⁅x i, x j⁆ = 0) ∧ (∀ i j, F ⁅y i, y j⁆ = 0) := by
  let Ksub : Submodule K L := (TauCeti.lieAnnihilator K L F).toSubmodule
  have hker : LinearMap.ker F.kirillovForm = Ksub := Dual.ker_kirillovForm F
  obtain ⟨m, b, hb⟩ :=
    BilinForm.IsAlt.exists_basis_toMatrix_eq_J F.isAlt_kksForm F.kksForm_nondegenerate
  let x : Fin m → L := fun i ↦ Quotient.out (b (Sum.inr i))
  let y : Fin m → L := fun i ↦ Quotient.out (b (Sum.inl i))
  have hx_mk (i : Fin m) : Ksub.mkQ (x i) = b (Sum.inr i) := Quotient.out_eq _
  have hy_mk (i : Fin m) : Ksub.mkQ (y i) = b (Sum.inl i) := Quotient.out_eq _
  let u : Fin m ⊕ Fin m → L := Sum.elim x y
  have hu_mk (t : Fin m ⊕ Fin m) : Ksub.mkQ (u t) = b t.swap := by
    cases t with | inl i => exact hx_mk i | inr i => exact hy_mk i
  have hli_q : LinearIndependent K (Ksub.mkQ ∘ u) := by
    rw [show (Ksub.mkQ ∘ u) = b ∘ Equiv.sumComm (Fin m) (Fin m) from funext hu_mk]
    exact b.linearIndependent.comp _ (Equiv.sumComm (Fin m) (Fin m)).injective
  let V₁ : Submodule K L := Submodule.span K (Set.range u)
  have hdisj : Disjoint V₁ (LinearMap.ker F.kirillovForm) := by
    rw [hker, Submodule.disjoint_def]; intro v hv_span hv_ker
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hv_span
    have h0 : ∑ t : Fin m ⊕ Fin m, c t • Ksub.mkQ (u t) = 0 := by
      simp_rw [← map_smul]; rw [← map_sum]; exact (Submodule.Quotient.mk_eq_zero Ksub).mpr hv_ker
    simp [Fintype.linearIndependent_iff.mp hli_q c h0]
  have hcodisj : Codisjoint V₁ (LinearMap.ker F.kirillovForm) := by
    rw [codisjoint_iff, eq_top_iff, hker]; intro w _
    let c := b.repr (Ksub.mkQ w); let v : L := ∑ t : Fin m ⊕ Fin m, c t.swap • u t
    have hv : v ∈ V₁ := Submodule.sum_mem _ fun t _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
    have hmk : Ksub.mkQ v = Ksub.mkQ w := by
      rw [map_sum, Fintype.sum_equiv (Equiv.sumComm (Fin m) (Fin m)) _ (fun s ↦ c s • b s)
        fun t ↦ by rw [map_smul, hu_mk]; rfl]; exact b.sum_repr (Ksub.mkQ w)
    rw [← add_sub_cancel v w]
    exact Submodule.add_mem_sup hv <| (Submodule.Quotient.mk_eq_zero Ksub).mp <|
      show Ksub.mkQ (w - v) = 0 by rw [map_sub, hmk, sub_self]
  have hdim : 2 * m + functionalIndex F = finrank K L := by
    have hq := Submodule.finrank_quotient_add_finrank Ksub
    have hbq : finrank K (L ⧸ Ksub) = 2 * m := by
      rw [Module.finrank_eq_card_basis b, Fintype.card_sum, Fintype.card_fin]; omega
    rw [functionalIndex_def, hker, ← hq, hbq]
  have hkks (p q : Fin m ⊕ Fin m) : F.kksForm (b p) (b q) = Matrix.J (Fin m) K p q := by
    rw [← hb, BilinForm.toMatrix_apply]
  refine ⟨m, V₁, x, y, ⟨hdisj, hcodisj⟩, rfl, LinearIndependent.of_comp Ksub.mkQ hli_q, hdim,
    fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · have h := hkks (Sum.inr i) (Sum.inl j); rw [← hx_mk i, ← hy_mk j] at h
    simpa [Matrix.J, Matrix.fromBlocks, Matrix.one_apply] using h
  · have h := hkks (Sum.inr i) (Sum.inr j); rw [← hx_mk i, ← hx_mk j] at h
    simpa [Matrix.J, Matrix.fromBlocks] using h
  · have h := hkks (Sum.inl i) (Sum.inl j); rw [← hy_mk i, ← hy_mk j] at h
    simpa [Matrix.J, Matrix.fromBlocks] using h

/-- For a Frobenius functional `F` over `K`, there is a global Darboux basis `(x, y)` of `L`. -/
theorem exists_darboux_basis_of_isFrobeniusFunctional {F : Dual K L}
    (hF : IsFrobeniusFunctional F) :
    ∃ (m : ℕ) (x y : Fin m → L), Submodule.span K (Set.range (Sum.elim x y)) = ⊤ ∧
      LinearIndependent K (Sum.elim x y) ∧ 2 * m = finrank K L ∧
      (∀ i j, F ⁅x i, y j⁆ = if i = j then 1 else 0) ∧
      (∀ i j, F ⁅x i, x j⁆ = 0) ∧ (∀ i j, F ⁅y i, y j⁆ = 0) := by
  obtain ⟨m, V₁, x, y, hc, hV₁, hli, hdim, hxy, hxx, hyy⟩ := exists_darboux_decomposition F
  have htop : V₁ = ⊤ := by simpa [hF.ker_eq_bot] using hc.sup_eq_top
  have hidx := (isFrobeniusFunctional_iff_functionalIndex_eq_zero F).mp hF
  exact ⟨m, x, y, hV₁ ▸ htop, hli, by omega, hxy, hxx, hyy⟩

end DarbouxAndGram
end LieAlgebra

/-! ### Part 7: Positive and Negative `[Nontrivial]` Witnesses -/

namespace LieAlgebra

section AffineLineWitness
open TauCeti.LieAlgebra (AffineLine)
variable (R : Type*) [CommRing R]

/-- The standard Frobenius functional `(a, b) ↦ b` on `TauCeti.LieAlgebra.AffineLine R`. -/
def affineLineFrobeniusFunctional : Dual R (AffineLine R) := LinearMap.snd R R R

/-- Evaluation of `affineLineFrobeniusFunctional R`. -/
@[simp, grind =] theorem affineLineFrobeniusFunctional_apply (u : AffineLine R) :
    affineLineFrobeniusFunctional R u = u.2 := rfl

/-- `(a, b) ↦ b` on `AffineLine R` is Frobenius over every commutative ring `R`. -/
theorem isFrobeniusFunctional_affineLineFrobeniusFunctional :
    IsFrobeniusFunctional (affineLineFrobeniusFunctional R) := by
  let inv : Dual R (AffineLine R) → AffineLine R :=
    fun α ↦ (α (AffineLine.translation R), -α (AffineLine.dilation R))
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, fun u ↦ ?_, fun α ↦ LinearMap.ext fun v ↦ ?_⟩
  · ext <;> simp [inv, Dual.kirillovForm_apply]
  · have hv : v = v.1 • AffineLine.dilation R + v.2 • AffineLine.translation R := by ext <;> simp
    rw [Dual.kirillovForm_apply, affineLineFrobeniusFunctional_apply, AffineLine.snd_lie]
    conv_rhs => rw [hv]
    simp only [inv, map_add, map_smul, smul_eq_mul]; ring

/-- **Positive witness**: `AffineLine R` is Frobenius over every commutative ring `R`. -/
theorem isFrobenius_affineLine : IsFrobenius R (AffineLine R) :=
  ⟨affineLineFrobeniusFunctional R, isFrobeniusFunctional_affineLineFrobeniusFunctional R⟩

/-- The principal element of `affineLineFrobeniusFunctional R` is `dilation R = (1, 0)`. -/
theorem principalElement_affineLineFrobeniusFunctional :
    principalElement (isFrobeniusFunctional_affineLineFrobeniusFunctional R) =
      AffineLine.dilation R := ((eq_principalElement_iff _ _).mpr fun _ ↦ by simp).symm

/-- Over any field `K`, `AffineLine K` has index `0`. -/
theorem index_affineLine (K : Type*) [Field K] : index K (AffineLine K) = 0 :=
  isFrobenius_iff_index_eq_zero.mp (isFrobenius_affineLine K)

end AffineLineWitness

section AbelianWitness
variable {R K L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- On an abelian Lie algebra, every Kirillov form is zero. -/
@[simp] theorem kirillovForm_eq_zero_of_isLieAbelian [IsLieAbelian L] (F : Dual R L) :
    F.kirillovForm = 0 := by
  ext x y; rw [Dual.kirillovForm_apply, trivial_lie_zero, map_zero]; rfl

/-- No functional on a nontrivial abelian Lie algebra is Frobenius. -/
theorem not_isFrobeniusFunctional_of_isLieAbelian [IsLieAbelian L] [Nontrivial L]
    (F : Dual R L) : ¬ IsFrobeniusFunctional F := fun hF ↦
  let ⟨x, hx⟩ := exists_ne (0 : L); hx (hF.1 (by simp [kirillovForm_eq_zero_of_isLieAbelian]))

/-- **Negative witness**: no nontrivial abelian Lie algebra is Frobenius. -/
theorem not_isFrobenius_of_isLieAbelian [IsLieAbelian L] [Nontrivial L] : ¬ IsFrobenius R L :=
  fun ⟨F, hF⟩ ↦ not_isFrobeniusFunctional_of_isLieAbelian F hF

/-- On an abelian Lie algebra over `K`, `functionalIndex F = finrank K L`. -/
theorem functionalIndex_of_isLieAbelian [Field K] [LieAlgebra K L] [IsLieAbelian L]
    (F : Dual K L) : functionalIndex F = finrank K L := by
  rw [functionalIndex_def, kirillovForm_eq_zero_of_isLieAbelian, LinearMap.ker_zero, finrank_top]

/-- On an abelian Lie algebra over `K`, `index K L = finrank K L`. -/
theorem index_of_isLieAbelian [Field K] [LieAlgebra K L] [IsLieAbelian L] :
    index K L = finrank K L := by
  obtain ⟨F, hF⟩ := exists_functionalIndex_eq_index (K := K) (L := L)
  rw [← hF, functionalIndex_of_isLieAbelian]

end AbelianWitness

/-- **Negative witness**: `sl₂(K)` is never Frobenius over any field `K` (dimension `3` is odd). -/
theorem not_isFrobenius_sl_fin_two (K : Type*) [Field K] :
    ¬ IsFrobenius K (SpecialLinear.sl (Fin 2) K) := by
  intro hF; have heven := even_finrank_of_isFrobenius hF
  rw [TauCeti.finrank_sl, Fintype.card_fin] at heven; obtain ⟨k, hk⟩ := heven; omega

/-- Over any field `K`, `sl₂(K)` has strictly positive index. -/
theorem zero_lt_index_sl_fin_two (K : Type*) [Field K] :
    0 < index K (SpecialLinear.sl (Fin 2) K) :=
  Nat.pos_of_ne_zero fun h0 ↦ not_isFrobenius_sl_fin_two K (isFrobenius_iff_index_eq_zero.mpr h0)

end LieAlgebra

namespace LieSubalgebra
open TauCeti.LieAlgebra (AffineLine)
variable (R : Type*) [CommRing R]

/-- The dilation line `{(a, 0) | a ∈ R}` inside `AffineLine R`. -/
def affineLineDilation : LieSubalgebra R (AffineLine R) where
  carrier := {u | u.2 = 0}
  add_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq] at hu hv ⊢; rw [Prod.snd_add, hu, hv, add_zero]
  zero_mem' := Prod.snd_zero
  smul_mem' c u hu := by
    simp only [Set.mem_ofPred_eq] at hu ⊢; rw [Prod.smul_snd, smul_eq_mul, hu, mul_zero]
  lie_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq] at hu hv ⊢
    rw [AffineLine.snd_lie, hu, hv, mul_zero, zero_mul, sub_self]

/-- Membership characterization for `affineLineDilation R`. -/
@[simp] theorem mem_affineLineDilation {u : AffineLine R} :
    u ∈ affineLineDilation R ↔ u.2 = 0 := Iff.rfl

/-- **Positive saturation witness**: the dilation line in `AffineLine R` is saturated. -/
theorem isSaturated_affineLineDilation : (affineLineDilation R).IsSaturated := by
  rw [isSaturated_iff_normalizer_le]; intro u hu
  have hd := (mem_normalizer_iff _ _).mp hu (AffineLine.dilation R)
    (by simp [mem_affineLineDilation])
  simpa [mem_affineLineDilation] using hd

/-- **Negative saturation witness**: `translationIdeal R` in `AffineLine R` is not saturated. -/
theorem not_isSaturated_affineLineTranslationIdeal [Nontrivial R] :
    ¬ (AffineLine.translationIdeal R : LieSubalgebra R (AffineLine R)).IsSaturated := by
  intro hsat
  have htop : (AffineLine.translationIdeal R : LieSubalgebra R (AffineLine R)) = ⊤ :=
    hsat.symm.trans (LieIdeal.normalizer_eq_top _)
  simpa using (SetLike.ext_iff.mp htop (AffineLine.dilation R)).mpr (mem_top _)

end LieSubalgebra
