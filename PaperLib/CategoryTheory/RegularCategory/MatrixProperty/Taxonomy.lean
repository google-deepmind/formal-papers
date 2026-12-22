module

public import PaperLib.CategoryTheory.RegularCategory.MatrixProperty.Basic
public import TauCeti.CategoryTheory.Category.Pointed.Limits

import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
import Mathlib.Tactic.FinCases

/-!
# Matrix Taxonomy, Degeneracy, and Two-Row Classification

This module develops the taxonomic hierarchy of extended matrix properties of internal relations
in finitely complete and regular categories, following Janelidze and Hoefnagel–Jacqmin–Janelidze.

## Main declarations

- `PaperLib.CategoryTheory.equivLargeAsSmall`,
  `PaperLib.CategoryTheory.ExtendedMatrix.ImpliesLex`,
  `PaperLib.CategoryTheory.ExtendedMatrix.EquivLex`,
  `PaperLib.CategoryTheory.ExtendedMatrix.ImpliesReg`,
  `PaperLib.CategoryTheory.ExtendedMatrix.EquivReg`, `PaperLib.CategoryTheory.LexCat`,
  `PaperLib.CategoryTheory.RegCat`, `PaperLib.CategoryTheory.mclex`,
  `PaperLib.CategoryTheory.Mclex`, `PaperLib.CategoryTheory.MclexOfShape`,
  `PaperLib.CategoryTheory.mcreg`, `PaperLib.CategoryTheory.Mcreg`: matrix implications,
  equivalences, and posets.
- `PaperLib.CategoryTheory.ExtendedMatrix.HasRightColInLeft`,
  `PaperLib.CategoryTheory.ExtendedMatrix.IsAntiTrivial`,
  `PaperLib.CategoryTheory.ExtendedMatrix.holdsIn_type_iff_hasRightColInLeft`,
  `PaperLib.CategoryTheory.ExtendedMatrix.isAntiTrivial_iff_hasRightColInLeft`: anti-trivial
  matrices.
- `PaperLib.CategoryTheory.ExtendedMatrix.IsBoolNonTrivial`,
  `PaperLib.CategoryTheory.ExtendedMatrix.IsTrivial`,
  `PaperLib.CategoryTheory.ExtendedMatrix.IsDegenerate`,
  `PaperLib.CategoryTheory.not_isThin_typeOp`, `PaperLib.CategoryTheory.not_isThin_pointedOp`,
  `PaperLib.CategoryTheory.ExtendedMatrix.isThin_of_holdsIn_of_not_isBoolNonTrivial`,
  `PaperLib.CategoryTheory.ExtendedMatrix.holdsIn_typeOp_iff_isBoolNonTrivial`,
  `PaperLib.CategoryTheory.ExtendedMatrix.holdsIn_pointedOp_iff_isBoolNonTrivial`,
  `PaperLib.CategoryTheory.ExtendedMatrix.isTrivial_iff_not_isBoolNonTrivial`,
  `PaperLib.CategoryTheory.ExtendedMatrix.not_isTrivial_twoRow`: triviality and two-row
  selections.
- `PaperLib.CategoryTheory.ExtendedMatrix.IsRowClosed`,
  `PaperLib.CategoryTheory.ExtendedMatrix.rowClosure`, `PaperLib.CategoryTheory.RelRowCat`,
  `PaperLib.CategoryTheory.ExtendedMatrix.IsBoolNonTrivial.holdsIn_relRowCatOp`,
  `PaperLib.CategoryTheory.ExtendedMatrix.not_impliesLex_of_exists_isRowClosed`,
  `PaperLib.CategoryTheory.ExtendedMatrix.impliesLex_iff_mem_rowClosure`: relational row-closure
  models.
- `PaperLib.CategoryTheory.ExtendedMatrix.impliesLex_maltsev_of_not_isAntiTrivial`,
  `PaperLib.CategoryTheory.ExtendedMatrix.maltsev_impliesLex_of_not_isTrivial`,
  `PaperLib.CategoryTheory.ExtendedMatrix.twoRow_trichotomy`: the two-row trichotomy.

## References

* Michael Hoefnagel, Pierre-Alain Jacqmin, *A note on the atomicity of arithmeticity*,
  arXiv:2401.06414 (2024) (source licensed under CC BY 4.0).
-/

public section

universe v v₁ u u₁

namespace PaperLib

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite

namespace CategoryTheory

/-! ### Universe lifting, general row selections, matrix implications, and matrix-class posets -/

attribute [local instance] uliftCategory in
/-- Any category `D` (`D : Type u₁`, `[Category.{v₁} D]`) is categorically equivalent to the
`LargeCategory.{max u₁ v₁}` carrier `ULift.{max u₁ v₁ + 1} (AsSmall.{0} D)`. -/
@[expose]
def equivLargeAsSmall (D : Type u₁) [Category.{v₁} D] :
    D ≌ ULift.{max u₁ v₁ + 1} (AsSmall.{0} D) := AsSmall.equiv.trans ULift.equivalence

namespace ExtendedMatrix

/-- Selecting rows of `M` along any (not necessarily injective) map `s : Fin n' → Fin n` preserves
`HoldsIn C` in every finitely complete category `C` via fiber products. -/
theorem HoldsIn.selectRows {n n' m k : ℕ} {M : ExtendedMatrix n m k} (s : Fin n' → Fin n)
    {C : Type u₁} [Category.{v₁} C] [HasFiniteLimits C] (hC : M.HoldsIn C) :
    (M.selectRows s).HoldsIn C := by
  rw [(M.selectRows s).holdsIn_iff]; intro X R r _ S f hr
  let Fiber (i : Fin n) := { a : Fin n' // s a = i }
  let proj : ∀ i : Fin n, ∏ᶜ X ⟶ ∏ᶜ fun a : Fiber i ↦ X a.val :=
    fun i ↦ Pi.lift fun a : Fiber i ↦ Pi.π X a.val
  let c : Fan (fun i : Fin n ↦ ∏ᶜ fun a : Fiber i ↦ X a.val) := Fan.mk (∏ᶜ X) proj
  have hc : IsLimit c := Fan.IsLimit.mk c
    (fun t ↦ Pi.lift fun p : Fin n' ↦ t.proj (s p) ≫ Pi.π (fun a : Fiber (s p) ↦ X a.val) ⟨p, rfl⟩)
    (fun t i ↦ by
      change Pi.lift _ ≫ proj i = t.proj i; apply Pi.hom_ext; rintro ⟨p, rfl⟩; simp [proj])
    (fun t u hu ↦ Pi.hom_ext (f := X) u _ fun p ↦ by
      simpa [c, proj, Category.assoc] using hu (s p) =≫ Pi.π (fun a : Fiber (s p) ↦ X a.val) ⟨p,
        rfl⟩)
  let fY (i : Fin n) (v : Fin k) : S ⟶ ∏ᶜ fun a : Fiber i ↦ X a.val :=
    Pi.lift fun a : Fiber i ↦ f a.val v
  refine hC.factorsThrough_of_isLimit hc r fY ?_ ?_ hr
  · intro j i; change (M.selectRows s).interpLeftCol f j ≫ proj i = fY i (M.left i j)
    apply Pi.hom_ext; rintro ⟨p, rfl⟩; simp [proj, fY]
  · intro i; change (M.selectRows s).interpRightCol f ≫ proj i = fY i (M.right i)
    apply Pi.hom_ext; rintro ⟨p, rfl⟩; simp [proj, fY]

/-- Selecting any pair of rows `i, j : Fin n` preserves `HoldsIn C`. -/
theorem HoldsIn.twoRow {n m k : ℕ} {M : ExtendedMatrix n m k}
    {C : Type u₁} [Category.{v₁} C] [HasFiniteLimits C] (hC : M.HoldsIn C) (i j : Fin n) :
    (M.twoRow i j).HoldsIn C := by rw [M.twoRow_def]; exact hC.selectRows ![i, j]

section Implications
variable {n m k n' m' k' n'' m'' k'' : ℕ}

/-- Finitely complete matrix implication ($M \Rightarrow_{\mathrm{lex}} N$) at universe `u`. -/
@[expose]
def ImpliesLex (M : ExtendedMatrix n m k) (N : ExtendedMatrix n' m' k') : Prop :=
  ∀ (C : Type (u + 1)) [LargeCategory.{u} C] [HasFiniteLimits C], M.HoldsIn C → N.HoldsIn C

theorem impliesLex_def (M : ExtendedMatrix n m k) (N : ExtendedMatrix n' m' k') :
    M.ImpliesLex.{u} N = ∀ (C : Type (u + 1)) [LargeCategory.{u} C] [HasFiniteLimits C],
      M.HoldsIn C → N.HoldsIn C := rfl

@[grind =] theorem impliesLex_iff (M : ExtendedMatrix n m k) (N : ExtendedMatrix n' m' k') :
    M.ImpliesLex.{u} N ↔ ∀ (C : Type (u + 1)) [LargeCategory.{u} C] [HasFiniteLimits C],
      M.HoldsIn C → N.HoldsIn C := Iff.rfl

/-- Finitely complete matrix equivalence ($M \Leftrightarrow_{\mathrm{lex}} N$) at universe `u`. -/
@[expose]
def EquivLex (M : ExtendedMatrix n m k) (N : ExtendedMatrix n' m' k') : Prop :=
  M.ImpliesLex.{u} N ∧ N.ImpliesLex.{u} M

theorem equivLex_def (M : ExtendedMatrix n m k) (N : ExtendedMatrix n' m' k') :
    M.EquivLex.{u} N = (M.ImpliesLex.{u} N ∧ N.ImpliesLex.{u} M) := rfl

@[grind =] theorem equivLex_iff (M : ExtendedMatrix n m k) (N : ExtendedMatrix n' m' k') :
    M.EquivLex.{u} N ↔ M.ImpliesLex.{u} N ∧ N.ImpliesLex.{u} M := Iff.rfl

/-- Regular matrix implication ($M \Rightarrow_{\mathrm{reg}} N$) at universe `u`. -/
@[expose]
def ImpliesReg (M : ExtendedMatrix n m k) (N : ExtendedMatrix n' m' k') : Prop :=
  ∀ (C : Type (u + 1)) [LargeCategory.{u} C] [_root_.CategoryTheory.Regular C],
    M.HoldsIn C → N.HoldsIn C

theorem impliesReg_def (M : ExtendedMatrix n m k) (N : ExtendedMatrix n' m' k') :
    M.ImpliesReg.{u} N =
      ∀ (C : Type (u + 1)) [LargeCategory.{u} C] [_root_.CategoryTheory.Regular C],
        M.HoldsIn C → N.HoldsIn C := rfl

@[grind =] theorem impliesReg_iff (M : ExtendedMatrix n m k) (N : ExtendedMatrix n' m' k') :
    M.ImpliesReg.{u} N ↔
      ∀ (C : Type (u + 1)) [LargeCategory.{u} C] [_root_.CategoryTheory.Regular C],
        M.HoldsIn C → N.HoldsIn C := Iff.rfl

/-- Regular matrix equivalence ($M \Leftrightarrow_{\mathrm{reg}} N$) at universe `u`. -/
@[expose]
def EquivReg (M : ExtendedMatrix n m k) (N : ExtendedMatrix n' m' k') : Prop :=
  M.ImpliesReg.{u} N ∧ N.ImpliesReg.{u} M

theorem equivReg_def (M : ExtendedMatrix n m k) (N : ExtendedMatrix n' m' k') :
    M.EquivReg.{u} N = (M.ImpliesReg.{u} N ∧ N.ImpliesReg.{u} M) := rfl

@[grind =] theorem equivReg_iff (M : ExtendedMatrix n m k) (N : ExtendedMatrix n' m' k') :
    M.EquivReg.{u} N ↔ M.ImpliesReg.{u} N ∧ N.ImpliesReg.{u} M := Iff.rfl

@[simp] theorem ImpliesLex.refl (M : ExtendedMatrix n m k) : M.ImpliesLex.{u} M := fun _ _ _ h ↦ h

theorem ImpliesLex.trans {M : ExtendedMatrix n m k} {N : ExtendedMatrix n' m' k'}
    {P : ExtendedMatrix n'' m'' k''} (hMN : M.ImpliesLex.{u} N) (hNP : N.ImpliesLex.{u} P) :
    M.ImpliesLex.{u} P := fun C _ _ hM ↦ hNP C (hMN C hM)

/-- Every `lex`-implication restricts to a `reg`-implication. -/
theorem ImpliesLex.impliesReg {M : ExtendedMatrix n m k} {N : ExtendedMatrix n' m' k'}
    (h : M.ImpliesLex.{u} N) : M.ImpliesReg.{u} N := fun C _ _ hM ↦ h C hM

attribute [local instance] uliftCategory in
/-- `ImpliesLex.{max u₁ v₁}` eliminates into any finitely complete category `D`. -/
theorem ImpliesLex.holdsIn {M : ExtendedMatrix n m k} {N : ExtendedMatrix n' m' k'}
    {D : Type u₁} [Category.{v₁} D] [HasFiniteLimits D]
    (h : M.ImpliesLex.{max u₁ v₁} N) (hM : M.HoldsIn D) : N.HoldsIn D := by
  let e := equivLargeAsSmall D
  have : HasFiniteLimits (ULift.{max u₁ v₁ + 1} (AsSmall.{0} D)) :=
    ⟨fun J _ _ ↦ Adjunction.hasLimitsOfShape_of_equivalence e.inverse⟩
  exact (h (ULift.{max u₁ v₁ + 1} (AsSmall.{0} D)) (hM.of_equivalence e)).of_equivalence e.symm

@[simp] theorem EquivLex.refl (M : ExtendedMatrix n m k) : M.EquivLex.{u} M := ⟨.refl M, .refl M⟩

theorem EquivLex.symm {M : ExtendedMatrix n m k} {N : ExtendedMatrix n' m' k'}
    (h : M.EquivLex.{u} N) : N.EquivLex.{u} M := ⟨h.2, h.1⟩

theorem EquivLex.trans {M : ExtendedMatrix n m k} {N : ExtendedMatrix n' m' k'}
    {P : ExtendedMatrix n'' m'' k''} (hMN : M.EquivLex.{u} N) (hNP : N.EquivLex.{u} P) :
    M.EquivLex.{u} P := ⟨hMN.1.trans hNP.1, hNP.2.trans hMN.2⟩

/-- Every `lex`-equivalence restricts to a `reg`-equivalence. -/
theorem EquivLex.equivReg {M : ExtendedMatrix n m k} {N : ExtendedMatrix n' m' k'}
    (h : M.EquivLex.{u} N) : M.EquivReg.{u} N := ⟨h.1.impliesReg, h.2.impliesReg⟩

@[simp] theorem ImpliesReg.refl (M : ExtendedMatrix n m k) : M.ImpliesReg.{u} M := fun _ _ _ h ↦ h

theorem ImpliesReg.trans {M : ExtendedMatrix n m k} {N : ExtendedMatrix n' m' k'}
    {P : ExtendedMatrix n'' m'' k''} (hMN : M.ImpliesReg.{u} N) (hNP : N.ImpliesReg.{u} P) :
    M.ImpliesReg.{u} P := fun C _ _ hM ↦ hNP C (hMN C hM)

attribute [local instance] uliftCategory in
/-- `ImpliesReg.{max u₁ v₁}` eliminates into any regular category `D`. -/
theorem ImpliesReg.holdsIn {M : ExtendedMatrix n m k} {N : ExtendedMatrix n' m' k'}
    {D : Type u₁} [Category.{v₁} D] [_root_.CategoryTheory.Regular D]
    (h : M.ImpliesReg.{max u₁ v₁} N) (hM : M.HoldsIn D) : N.HoldsIn D := by
  let e := equivLargeAsSmall D
  have : _root_.CategoryTheory.Regular (ULift.{max u₁ v₁ + 1} (AsSmall.{0} D)) :=
    Regular.ofEquivalence e
  exact (h (ULift.{max u₁ v₁ + 1} (AsSmall.{0} D)) (hM.of_equivalence e)).of_equivalence e.symm

@[simp] theorem EquivReg.refl (M : ExtendedMatrix n m k) : M.EquivReg.{u} M := ⟨.refl M, .refl M⟩

theorem EquivReg.symm {M : ExtendedMatrix n m k} {N : ExtendedMatrix n' m' k'}
    (h : M.EquivReg.{u} N) : N.EquivReg.{u} M := ⟨h.2, h.1⟩

theorem EquivReg.trans {M : ExtendedMatrix n m k} {N : ExtendedMatrix n' m' k'}
    {P : ExtendedMatrix n'' m'' k''} (hMN : M.EquivReg.{u} N) (hNP : N.EquivReg.{u} P) :
    M.EquivReg.{u} P := ⟨hMN.1.trans hNP.1, hNP.2.trans hMN.2⟩
end Implications
end ExtendedMatrix

namespace RelMatrix
/-- Finitely complete matrix implication on bundled `RelMatrix` objects. -/
@[expose]
def ImpliesLex (M N : RelMatrix) : Prop := M.matrix.ImpliesLex.{u} N.matrix

theorem impliesLex_def (M N : RelMatrix) : M.ImpliesLex.{u} N = M.matrix.ImpliesLex.{u} N.matrix :=
  rfl

@[simp, grind =] theorem impliesLex_iff (M N : RelMatrix) :
    M.ImpliesLex.{u} N ↔ M.matrix.ImpliesLex.{u} N.matrix := Iff.rfl

/-- Finitely complete matrix equivalence on bundled `RelMatrix` objects. -/
@[expose]
def EquivLex (M N : RelMatrix) : Prop := M.matrix.EquivLex.{u} N.matrix

theorem equivLex_def (M N : RelMatrix) : M.EquivLex.{u} N = M.matrix.EquivLex.{u} N.matrix := rfl

@[simp, grind =] theorem equivLex_iff (M N : RelMatrix) :
    M.EquivLex.{u} N ↔ M.matrix.EquivLex.{u} N.matrix := Iff.rfl

/-- Regular matrix implication on bundled `RelMatrix` objects. -/
@[expose]
def ImpliesReg (M N : RelMatrix) : Prop := M.matrix.ImpliesReg.{u} N.matrix

theorem impliesReg_def (M N : RelMatrix) : M.ImpliesReg.{u} N = M.matrix.ImpliesReg.{u} N.matrix :=
  rfl

@[simp, grind =] theorem impliesReg_iff (M N : RelMatrix) :
    M.ImpliesReg.{u} N ↔ M.matrix.ImpliesReg.{u} N.matrix := Iff.rfl

/-- Regular matrix equivalence on bundled `RelMatrix` objects. -/
@[expose]
def EquivReg (M N : RelMatrix) : Prop := M.matrix.EquivReg.{u} N.matrix

theorem equivReg_def (M N : RelMatrix) : M.EquivReg.{u} N = M.matrix.EquivReg.{u} N.matrix := rfl

@[simp, grind =] theorem equivReg_iff (M N : RelMatrix) :
    M.EquivReg.{u} N ↔ M.matrix.EquivReg.{u} N.matrix := Iff.rfl
end RelMatrix

/-- Bundled finitely complete `LargeCategory.{u}` carrier for `mclex`. -/
structure LexCat : Type (u + 2) where
  /-- Underlying object type of the finitely complete large category. -/
  carrier : Type (u + 1)
  /-- Large category structure on `carrier`. -/
  [instCategory : LargeCategory.{u} carrier]
  /-- Existence of all finite limits in `carrier`. -/
  [instHasFiniteLimits : HasFiniteLimits carrier]
attribute [instance] LexCat.instCategory LexCat.instHasFiniteLimits

/-- The finitely complete matrix class $\mathrm{mclex}\{M\}$ of categories satisfying `M`. -/
@[expose]
def mclex (M : RelMatrix) : Set LexCat.{u} := {C | M.HoldsIn C.carrier}

theorem mclex_def (M : RelMatrix) : mclex.{u} M = {C | M.HoldsIn C.carrier} := rfl

@[simp, grind =] theorem mem_mclex_iff (M : RelMatrix) (C : LexCat.{u}) :
    C ∈ mclex.{u} M ↔ M.HoldsIn C.carrier := Iff.rfl

/-- The partially ordered collection $\mathrm{Mclex}$ of all finitely complete matrix classes. -/
@[expose]
def Mclex : Set (Set LexCat.{u}) := Set.range mclex.{u}

theorem Mclex_def : Mclex.{u} = Set.range mclex.{u} := rfl

@[grind =] theorem mem_Mclex_iff (S : Set LexCat.{u}) :
    S ∈ Mclex.{u} ↔ ∃ M : RelMatrix, mclex.{u} M = S := Iff.rfl

/-- Subcollection of finitely complete matrix classes of shape `(n, m, k)` with `0 < n`. -/
@[expose]
def MclexOfShape (n m k : ℕ) : Set (Set LexCat.{u}) :=
  {S | ∃ (hn : 0 < n) (M : ExtendedMatrix n m k), S = mclex.{u} (RelMatrix.ofExtended hn M)}

theorem MclexOfShape_def (n m k : ℕ) : MclexOfShape.{u} n m k =
    {S | ∃ (hn : 0 < n) (M : ExtendedMatrix n m k),
      S = mclex.{u} (RelMatrix.ofExtended hn M)} := rfl

@[grind =] theorem mem_MclexOfShape_iff (n m k : ℕ) (S : Set LexCat.{u}) :
    S ∈ MclexOfShape.{u} n m k ↔ ∃ (hn : 0 < n) (M : ExtendedMatrix n m k),
      S = mclex.{u} (RelMatrix.ofExtended hn M) := Iff.rfl

/-- Inclusion of finitely complete matrix classes corresponds to `ImpliesLex`. -/
@[simp, grind =] theorem mclex_subset_mclex_iff {M N : RelMatrix} :
    mclex.{u} M ⊆ mclex.{u} N ↔ M.ImpliesLex.{u} N :=
  ⟨fun h C _ _ hM ↦ h (a := ⟨C⟩) hM, fun h C hM ↦ h C.carrier hM⟩

/-- Equality of finitely complete matrix classes corresponds to `EquivLex`. -/
theorem mclex_eq_mclex_iff {M N : RelMatrix} :
    mclex.{u} M = mclex.{u} N ↔ M.EquivLex.{u} N := by
  rw [Set.Subset.antisymm_iff, mclex_subset_mclex_iff, mclex_subset_mclex_iff,
    RelMatrix.equivLex_iff, ExtendedMatrix.equivLex_iff, RelMatrix.impliesLex_iff,
    RelMatrix.impliesLex_iff]

/-- Bundled regular `LargeCategory.{u}`, serving as the ambient element type for `mcreg M`. -/
structure RegCat : Type (u + 2) where
  /-- Underlying object type of the regular large category. -/
  carrier : Type (u + 1)
  /-- Large category structure on `carrier`. -/
  [instCategory : LargeCategory.{u} carrier]
  /-- Regular category structure on `carrier`. -/
  [instRegular : _root_.CategoryTheory.Regular carrier]
attribute [instance] RegCat.instCategory RegCat.instRegular

/-- The regular matrix class $\mathrm{mcreg}\{M\}$ of bundled regular categories satisfying `M`. -/
@[expose]
def mcreg (M : RelMatrix) : Set RegCat.{u} := {C | M.HoldsIn C.carrier}

theorem mcreg_def (M : RelMatrix) : mcreg.{u} M = {C | M.HoldsIn C.carrier} := rfl

@[simp, grind =] theorem mem_mcreg_iff (M : RelMatrix) (C : RegCat.{u}) :
    C ∈ mcreg.{u} M ↔ M.HoldsIn C.carrier := Iff.rfl

/-- The partially ordered collection $\mathrm{Mcreg}$ of all regular matrix classes. -/
@[expose]
def Mcreg : Set (Set RegCat.{u}) := Set.range mcreg.{u}

theorem Mcreg_def : Mcreg.{u} = Set.range mcreg.{u} := rfl

@[grind =] theorem mem_Mcreg_iff (S : Set RegCat.{u}) :
    S ∈ Mcreg.{u} ↔ ∃ M : RelMatrix, mcreg.{u} M = S := Iff.rfl

/-- Inclusion of regular matrix classes corresponds to `ImpliesReg`. -/
@[simp, grind =] theorem mcreg_subset_mcreg_iff {M N : RelMatrix} :
    mcreg.{u} M ⊆ mcreg.{u} N ↔ M.ImpliesReg.{u} N :=
  ⟨fun h C _ _ hM ↦ h (a := ⟨C⟩) hM, fun h C hM ↦ h C.carrier hM⟩

/-- Equality of regular matrix classes corresponds to `EquivReg`. -/
theorem mcreg_eq_mcreg_iff {M N : RelMatrix} :
    mcreg.{u} M = mcreg.{u} N ↔ M.EquivReg.{u} N := by
  rw [Set.Subset.antisymm_iff, mcreg_subset_mcreg_iff, mcreg_subset_mcreg_iff,
    RelMatrix.equivReg_iff, ExtendedMatrix.equivReg_iff, RelMatrix.impliesReg_iff,
    RelMatrix.impliesReg_iff]

/-! ### Characterization of anti-trivial matrices -/

namespace ExtendedMatrix
section AntiTrivial
variable {n m k : ℕ}

/-- Syntactic anti-triviality criterion: the right column of `M` equals one of its left columns. -/
@[expose]
def HasRightColInLeft (M : ExtendedMatrix n m k) : Prop :=
  ∃ j : Fin m, ∀ i : Fin n, M.left i j = M.right i

theorem hasRightColInLeft_def (M : ExtendedMatrix n m k) :
    M.HasRightColInLeft = ∃ j : Fin m, ∀ i : Fin n, M.left i j = M.right i := rfl

@[grind =] theorem hasRightColInLeft_iff (M : ExtendedMatrix n m k) :
    M.HasRightColInLeft ↔ ∃ j : Fin m, ∀ i : Fin n, M.left i j = M.right i := Iff.rfl

/-- Decidability of `ExtendedMatrix.HasRightColInLeft`. -/
instance instDecidableHasRightColInLeft (M : ExtendedMatrix n m k) :
    Decidable M.HasRightColInLeft :=
  inferInstanceAs (Decidable (∃ j : Fin m, ∀ i : Fin n, M.left i j = M.right i))

/-- An extended matrix `M` is anti-trivial at universe `u` if every finitely complete
`LargeCategory.{u}` satisfies `M`. -/
@[expose]
def IsAntiTrivial (M : ExtendedMatrix n m k) : Prop :=
  ∀ (C : Type (u + 1)) [LargeCategory.{u} C] [HasFiniteLimits C], M.HoldsIn C

theorem isAntiTrivial_def (M : ExtendedMatrix n m k) : M.IsAntiTrivial.{u} =
    ∀ (C : Type (u + 1)) [LargeCategory.{u} C] [HasFiniteLimits C], M.HoldsIn C := rfl

@[grind =] theorem isAntiTrivial_iff (M : ExtendedMatrix n m k) : M.IsAntiTrivial.{u} ↔
    ∀ (C : Type (u + 1)) [LargeCategory.{u} C] [HasFiniteLimits C], M.HoldsIn C := Iff.rfl

/-- If the right column of `M` occurs among its left columns, then `M` holds in every finitely
complete category `C`. -/
theorem HasRightColInLeft.holdsIn {M : ExtendedMatrix n m k} (h : M.HasRightColInLeft)
    (C : Type u₁) [Category.{v₁} C] [HasFiniteLimits C] : M.HoldsIn C := by
  rw [M.holdsIn_iff]; intro X R r _ S f hr; obtain ⟨j, hj⟩ := h
  rw [show M.interpRightCol f = M.interpLeftCol f j by
    ext i; rw [M.interpRightCol_π, M.interpLeftCol_π, hj i]]
  exact hr j

/-- An extended matrix `M` holds in `Type u` iff its right column occurs among its left columns. -/
theorem holdsIn_type_iff_hasRightColInLeft (M : ExtendedMatrix n m k) :
    M.HoldsIn (Type u) ↔ M.HasRightColInLeft := by
  refine ⟨fun hM ↦ ?_, fun h ↦ h.holdsIn (Type u)⟩
  rw [M.holdsIn_iff] at hM; rw [M.hasRightColInLeft_iff]
  let X : Fin n → Type u := fun _ ↦ ULift.{u} (Fin k)
  let R : Type u :=
    { x : Fin n → ULift.{u} (Fin k) // ∃ j : Fin m, ∀ i : Fin n, (x i).down = M.left i j }
  let r : R ⟶ ∏ᶜ X := Pi.lift fun i ↦ TypeCat.ofHom fun x ↦ x.val i
  have : Mono r := (mono_iff_injective r).mpr fun x y hxy ↦
    Subtype.ext <| funext fun i ↦ by simpa [r] using congr_arg (Pi.π X i) hxy
  let f (i : Fin n) (v : Fin k) : PUnit.{u + 1} ⟶ X i := TypeCat.ofHom fun _ ↦ ULift.up v
  obtain ⟨u, hu⟩ := (factorsThrough_iff _ _).mp <| hM r f fun j ↦
    ⟨TypeCat.ofHom fun _ ↦ ⟨fun i ↦ ULift.up (M.left i j), j, fun _ ↦ rfl⟩,
      by ext i ⟨⟩; simp [r, f]⟩
  obtain ⟨j, hj⟩ := (u PUnit.unit).property
  have hi (i : Fin n) := ConcreteCategory.congr_hom (hu =≫ Pi.π X i) PUnit.unit
  exact ⟨j, fun i ↦ (hj i).symm.trans (by simpa [r, f] using congr_arg ULift.down (hi i))⟩

/-- Hoefnagel–Jacqmin–Janelidze characterization of anti-trivial matrices. -/
theorem isAntiTrivial_iff_hasRightColInLeft (M : ExtendedMatrix n m k) :
    M.IsAntiTrivial.{u} ↔ M.HasRightColInLeft :=
  ⟨fun h ↦ (M.holdsIn_type_iff_hasRightColInLeft.{u}).mp (h (Type u)), fun h C _ _ ↦ h.holdsIn C⟩

/-- Any anti-trivial extended matrix holds in every finitely complete category. -/
theorem IsAntiTrivial.holdsIn {M : ExtendedMatrix n m k} (h : M.IsAntiTrivial.{u})
    (C : Type u₁) [Category.{v₁} C] [HasFiniteLimits C] : M.HoldsIn C :=
  ((M.isAntiTrivial_iff_hasRightColInLeft).mp h).holdsIn C
end AntiTrivial
end ExtendedMatrix

namespace RelMatrix
/-- Syntactic right-column-in-left predicate for a bundled `RelMatrix`. -/
@[expose]
def HasRightColInLeft (M : RelMatrix) : Prop := M.matrix.HasRightColInLeft

theorem hasRightColInLeft_def (M : RelMatrix) : M.HasRightColInLeft = M.matrix.HasRightColInLeft :=
  rfl

@[simp, grind =] theorem hasRightColInLeft_iff (M : RelMatrix) :
    M.HasRightColInLeft ↔ M.matrix.HasRightColInLeft := Iff.rfl

/-- Anti-triviality of a bundled `RelMatrix`. -/
@[expose]
def IsAntiTrivial (M : RelMatrix) : Prop := M.matrix.IsAntiTrivial.{u}

theorem isAntiTrivial_def (M : RelMatrix) : M.IsAntiTrivial.{u} = M.matrix.IsAntiTrivial.{u} := rfl

@[simp, grind =] theorem isAntiTrivial_iff (M : RelMatrix) :
    M.IsAntiTrivial.{u} ↔ M.matrix.IsAntiTrivial.{u} := Iff.rfl

/-- Characterization of anti-triviality for a bundled `RelMatrix`. -/
theorem isAntiTrivial_iff_hasRightColInLeft (M : RelMatrix) :
    M.IsAntiTrivial.{u} ↔ M.HasRightColInLeft := M.matrix.isAntiTrivial_iff_hasRightColInLeft
end RelMatrix

/-! ### Trivial matrices, Boolean valuations, `(Type u)ᵒᵖ`, `Pointed.{u}ᵒᵖ`, and two-row -/

/-- The one-point pointed type `Pointed.of PUnit.unit` is a zero object in `Pointed.{u}`. -/
theorem Pointed.isZero_of_pUnit : IsZero (Pointed.of (PUnit.unit : PUnit.{u + 1})) where
  unique_to Y := ⟨⟨⟨fun _ ↦ Y.point, rfl⟩, fun f ↦ Pointed.Hom.ext (funext fun ⟨⟩ ↦ f.map_point)⟩⟩
  unique_from _ := ⟨⟨⟨fun _ ↦ PUnit.unit, rfl⟩, fun _ ↦ Pointed.Hom.ext (funext fun _ ↦ rfl)⟩⟩

/-- `Pointed.{u}` has a zero object (and hence `Pointed.{u}ᵒᵖ` inherits `HasZeroObject`). -/
scoped instance instHasZeroObjectPointed : HasZeroObject Pointed.{u} :=
  Pointed.isZero_of_pUnit.hasZeroObject

/-- The opposite category `(Type u)ᵒᵖ` of sets is not thin. -/
theorem not_isThin_typeOp : ¬ Quiver.IsThin (Type u)ᵒᵖ := fun _ ↦ by
  let g₀ : ULift.{u} Bool ⟶ ULift.{u} Bool := TypeCat.ofHom fun _ ↦ ULift.up false
  let g₁ : ULift.{u} Bool ⟶ ULift.{u} Bool := TypeCat.ofHom fun _ ↦ ULift.up true
  have hg : g₀ = g₁ := Quiver.Hom.op_inj (Subsingleton.elim g₀.op g₁.op)
  exact Bool.false_ne_true (congr_arg ULift.down (ConcreteCategory.congr_hom hg ⟨false⟩))

/-- The opposite category `Pointed.{u}ᵒᵖ` of pointed sets is not thin. -/
theorem not_isThin_pointedOp : ¬ Quiver.IsThin Pointed.{u}ᵒᵖ := fun _ ↦ by
  let B : Pointed.{u} := Pointed.of (ULift.up false : ULift.{u} Bool)
  let g₀ : B ⟶ B := ⟨fun _ ↦ ULift.up false, rfl⟩
  have hg : g₀ = 𝟙 B := Quiver.Hom.op_inj (Subsingleton.elim g₀.op (𝟙 B).op)
  exact Bool.false_ne_true (congr_arg ULift.down (congr_arg (fun h : B ⟶ B ↦ h.toFun ⟨true⟩) hg))

/-- Every epimorphism in `Pointed.{u}` is surjective on underlying carriers. -/
theorem Pointed.surjective_of_epi {X Y : Pointed.{u}} (q : X ⟶ Y) [Epi q] :
    Function.Surjective q.toFun := by
  classical
  intro y₀; by_cases hy₀ : y₀ = Y.point
  · exact ⟨X.point, hy₀ ▸ q.map_point⟩
  · by_contra hmem
    let B : Pointed.{u} := Pointed.of (ULift.up false : ULift.{u} Bool)
    let g₀ : Y ⟶ B := ⟨fun _ ↦ ULift.up false, rfl⟩
    let g₁ : Y ⟶ B := ⟨fun y ↦ ⟨decide (y = y₀)⟩, ULift.ext (decide_eq_false (Ne.symm hy₀))⟩
    have hcomp : q ≫ g₀ = q ≫ g₁ := Pointed.Hom.ext <| funext fun x ↦
      congr_arg ULift.up (decide_eq_false (fun h ↦ hmem ⟨x, h⟩)).symm
    have hval := congr_arg (fun h : Y ⟶ B ↦ h.toFun y₀) ((cancel_epi q).mp hcomp)
    dsimp [g₀, g₁] at hval; rw [decide_eq_true rfl] at hval
    exact Bool.false_ne_true (congr_arg ULift.down hval)

private lemma holdsIn_op_of_cofan {C : Type u₁} [Category.{v₁} C] [HasFiniteColimits C]
    {n m k : ℕ} {M : ExtendedMatrix n m k}
    (c : ∀ Z : Fin n → C, Cofan Z) (hc : ∀ Z : Fin n → C, IsColimit (c Z))
    (hlift : ∀ (Z : Fin n → C) {B T : C} (q : (c Z).pt ⟶ B) [Epi q]
      (g : ∀ i : Fin n, Fin k → (Z i ⟶ T)),
      (∀ j : Fin m, ∃ h : B ⟶ T, ∀ i : Fin n, (c Z).inj i ≫ q ≫ h = g i (M.left i j)) →
      ∃ h : B ⟶ T, q ≫ h = (hc Z).desc (Cofan.mk T fun i ↦ g i (M.right i))) :
    M.HoldsIn Cᵒᵖ := by
  rw [M.holdsIn_iff]; intro X R r _ S f hr
  let Z (i : Fin n) : C := (X i).unop
  let iso : op (c Z).pt ≅ ∏ᶜ X := opCoproductIsoProduct' (hc Z) (productIsProduct X)
  let q : (c Z).pt ⟶ R.unop := (r ≫ iso.inv).unop
  let g (i : Fin n) (v : Fin k) : Z i ⟶ S.unop := (f i v).unop
  have hπ (i : Fin n) : iso.inv ≫ ((c Z).inj i).op = Pi.π X i :=
    opCoproductIsoProduct'_inv_comp_inj (hc Z) (productIsProduct X) i
  obtain ⟨h, hh⟩ := hlift Z q g fun j ↦ by
    obtain ⟨u, hu⟩ := (factorsThrough_iff _ _).mp (hr j)
    refine ⟨u.unop, fun i ↦ Quiver.Hom.op_inj ?_⟩
    calc ((c Z).inj i ≫ q ≫ u.unop).op = u ≫ r ≫ iso.inv ≫ ((c Z).inj i).op := by
          simp [q, Category.assoc]
      _ = (u ≫ r) ≫ Pi.π X i := by rw [hπ i, Category.assoc]
      _ = f i (M.left i j) := by rw [hu, M.interpLeftCol_π]
  have hright : (M.interpRightCol f ≫ iso.inv).unop =
      (hc Z).desc (Cofan.mk S.unop fun i ↦ g i (M.right i)) := by
    refine (hc Z).hom_ext fun ⟨i⟩ ↦ Quiver.Hom.op_inj ?_
    rw [(hc Z).fac (Cofan.mk S.unop fun i ↦ g i (M.right i)) ⟨i⟩]
    calc ((c Z).ι.app ⟨i⟩ ≫ (M.interpRightCol f ≫ iso.inv).unop).op
        = M.interpRightCol f ≫ iso.inv ≫ ((c Z).inj i).op := by simp [Cofan.inj, Category.assoc]
      _ = M.interpRightCol f ≫ Pi.π X i := by rw [hπ i]
      _ = f i (M.right i) := M.interpRightCol_π f i
  rw [← factorsThrough_comp_mono_iff iso.inv, factorsThrough_iff]
  exact ⟨h.op, Quiver.Hom.unop_inj (by simpa [q, hright] using hh)⟩

namespace ExtendedMatrix
section Trivial
variable {n m k : ℕ}

/-- Janelidze's Boolean valuation criterion for non-triviality of an extended matrix `M`. -/
@[expose]
def IsBoolNonTrivial (M : ExtendedMatrix n m k) : Prop :=
  ∀ (i₁ i₂ : Fin n) (w₁ w₂ : Fin k → Bool),
    (∀ j : Fin m, w₁ (M.left i₁ j) = w₂ (M.left i₂ j)) → w₁ (M.right i₁) = w₂ (M.right i₂)

theorem isBoolNonTrivial_def (M : ExtendedMatrix n m k) :
    M.IsBoolNonTrivial = ∀ (i₁ i₂ : Fin n) (w₁ w₂ : Fin k → Bool),
      (∀ j : Fin m, w₁ (M.left i₁ j) = w₂ (M.left i₂ j)) →
        w₁ (M.right i₁) = w₂ (M.right i₂) := rfl

@[grind =] theorem isBoolNonTrivial_iff (M : ExtendedMatrix n m k) :
    M.IsBoolNonTrivial ↔ ∀ (i₁ i₂ : Fin n) (w₁ w₂ : Fin k → Bool),
      (∀ j : Fin m, w₁ (M.left i₁ j) = w₂ (M.left i₂ j)) →
        w₁ (M.right i₁) = w₂ (M.right i₂) := Iff.rfl

/-- Decidability of `ExtendedMatrix.IsBoolNonTrivial`. -/
instance instDecidableIsBoolNonTrivial (M : ExtendedMatrix n m k) : Decidable M.IsBoolNonTrivial :=
  inferInstanceAs (Decidable (∀ (i₁ i₂ : Fin n) (w₁ w₂ : Fin k → Bool),
    (∀ j : Fin m, w₁ (M.left i₁ j) = w₂ (M.left i₂ j)) → w₁ (M.right i₁) = w₂ (M.right i₂)))

/-- Any Boolean-non-trivial matrix with `0 < n` has `0 < m` left columns. -/
theorem IsBoolNonTrivial.leftCols_pos {M : ExtendedMatrix n m k}
    (hn : 0 < n) (h : M.IsBoolNonTrivial) : 0 < m := by
  by_contra hm; obtain rfl := Nat.eq_zero_of_not_pos hm
  exact Bool.false_ne_true
    (h ⟨0, hn⟩ ⟨0, hn⟩ (fun _ ↦ false) (fun _ ↦ true) (fun j ↦ Fin.elim0 j))

/-- `IsBoolNonTrivial` is preserved under arbitrary row selections `M.selectRows s`. -/
theorem IsBoolNonTrivial.selectRows {n' : ℕ} {M : ExtendedMatrix n m k}
    (h : M.IsBoolNonTrivial) (s : Fin n' → Fin n) : (M.selectRows s).IsBoolNonTrivial :=
  fun i₁ i₂ w₁ w₂ hj ↦ h (s i₁) (s i₂) w₁ w₂ hj

/-- Janelidze's two-row selection property for `IsBoolNonTrivial`. -/
theorem IsBoolNonTrivial.twoRow {M : ExtendedMatrix n m k}
    (h : M.IsBoolNonTrivial) (i j : Fin n) : (M.twoRow i j).IsBoolNonTrivial := by
  rw [M.twoRow_def]; exact h.selectRows ![i, j]

/-- Under `M.IsBoolNonTrivial`, evaluations agreeing on all left columns agree on the right. -/
theorem IsBoolNonTrivial.apply_right_eq {M : ExtendedMatrix n m k}
    (h : M.IsBoolNonTrivial) {α : Type*} {i₁ i₂ : Fin n} {g₁ g₂ : Fin k → α}
    (hleft : ∀ j : Fin m, g₁ (M.left i₁ j) = g₂ (M.left i₂ j)) :
    g₁ (M.right i₁) = g₂ (M.right i₂) := by
  classical
  let s₀ : α := g₁ (M.right i₁)
  have hw := h i₁ i₂ (fun v ↦ decide (g₁ v = s₀)) (fun v ↦ decide (g₂ v = s₀))
    (fun j ↦ by rw [hleft j])
  rw [decide_eq_true (rfl : g₁ (M.right i₁) = s₀)] at hw
  exact (of_decide_eq_true hw.symm).symm

/-- An extended matrix `M` is trivial at universe `u` if every finitely complete
`LargeCategory.{u}` satisfying `M` is thin (`Quiver.IsThin`). -/
@[expose]
def IsTrivial (M : ExtendedMatrix n m k) : Prop :=
  ∀ (C : Type (u + 1)) [LargeCategory.{u} C] [HasFiniteLimits C], M.HoldsIn C → Quiver.IsThin C

theorem isTrivial_def (M : ExtendedMatrix n m k) :
    M.IsTrivial.{u} = ∀ (C : Type (u + 1)) [LargeCategory.{u} C] [HasFiniteLimits C],
      M.HoldsIn C → Quiver.IsThin C := rfl

@[grind =] theorem isTrivial_iff (M : ExtendedMatrix n m k) :
    M.IsTrivial.{u} ↔ ∀ (C : Type (u + 1)) [LargeCategory.{u} C] [HasFiniteLimits C],
      M.HoldsIn C → Quiver.IsThin C := Iff.rfl

/-- An extended matrix `M` is degenerate at universe `u` if it is either trivial or anti-trivial. -/
@[expose]
def IsDegenerate (M : ExtendedMatrix n m k) : Prop := M.IsTrivial.{u} ∨ M.IsAntiTrivial.{u}

theorem isDegenerate_def (M : ExtendedMatrix n m k) :
    M.IsDegenerate.{u} = (M.IsTrivial.{u} ∨ M.IsAntiTrivial.{u}) := rfl

@[grind =] theorem isDegenerate_iff (M : ExtendedMatrix n m k) :
    M.IsDegenerate.{u} ↔ M.IsTrivial.{u} ∨ M.IsAntiTrivial.{u} := Iff.rfl

/-- If `M` fails the Boolean valuation criterion `IsBoolNonTrivial`, then every finitely complete
category `C` satisfying `M` is thin. -/
theorem isThin_of_holdsIn_of_not_isBoolNonTrivial {M : ExtendedMatrix n m k}
    (h : ¬ M.IsBoolNonTrivial) (C : Type u₁) [Category.{v₁} C] [HasFiniteLimits C]
    (hC : M.HoldsIn C) : Quiver.IsThin C := by
  classical
  rw [M.isBoolNonTrivial_iff] at h; push Not at h
  obtain ⟨i₁, i₂, w₁', w₂', hleft', hne'⟩ := h
  obtain ⟨w₁, w₂, hleft, hw₁, hw₂⟩ :
      ∃ w₁ w₂ : Fin k → Bool, (∀ j : Fin m, w₁ (M.left i₁ j) = w₂ (M.left i₂ j)) ∧
        w₁ (M.right i₁) = false ∧ w₂ (M.right i₂) = true := by
    cases h₁ : w₁' (M.right i₁) <;> cases h₂ : w₂' (M.right i₂)
    · exact False.elim (hne' (h₁.trans h₂.symm))
    · exact ⟨w₁', w₂', hleft', h₁, h₂⟩
    · exact ⟨Bool.not ∘ w₁', Bool.not ∘ w₂', fun j ↦ congr_arg Bool.not (hleft' j),
        by simp [h₁], by simp [h₂]⟩
    · exact False.elim (hne' (h₁.trans h₂.symm))
  refine fun A B ↦ ⟨fun u v ↦ ?_⟩
  by_cases hi : i₁ = i₂
  · subst hi
    have hnot (j : Fin m) : M.left i₁ j ≠ M.right i₁ := fun heq ↦
      Bool.false_ne_true (hw₁ ▸ hw₂ ▸ heq ▸ hleft j)
    let s : Fin 1 → Fin n := fun _ ↦ i₁
    have hN : (M.selectRows s).HoldsIn C :=
      hC.selectRows_of_injective (Function.injective_of_subsingleton s)
    let c : Fan (fun _ : Fin 1 ↦ A ⨯ B) := Fan.mk (A ⨯ B) fun _ ↦ 𝟙 (A ⨯ B)
    have hc : IsLimit c := Fan.IsLimit.mk c (fun t ↦ t.proj 0)
      (fun t i ↦ by fin_cases i; simp [c]) (fun t m hm ↦ by simpa [c] using hm 0)
    let r : A ⟶ c.pt := Limits.prod.lift (𝟙 A) u
    have : Mono r := mono_of_mono_fac (Limits.prod.lift_fst (𝟙 A) u)
    let f (_ : Fin 1) (z : Fin k) : A ⟶ A ⨯ B :=
      if z = M.right i₁ then Limits.prod.lift (𝟙 A) v else r
    obtain ⟨d, hd⟩ := (factorsThrough_iff _ _).mp <|
      hN.factorsThrough_of_isLimit hc r f (leftHom := fun _ ↦ r)
        (rightHom := Limits.prod.lift (𝟙 A) v)
        (fun j i ↦ by fin_cases i; simp [c, f, s, hnot j])
        (fun i ↦ by fin_cases i; simp [c, f, s]) (fun _ ↦ FactorsThrough.refl r)
    have hd_id : d = 𝟙 A := by simpa [r] using hd =≫ Limits.prod.fst
    have hd_uv : d ≫ u = v := by simpa [r] using hd =≫ Limits.prod.snd
    rwa [hd_id, Category.id_comp] at hd_uv
  · have hs : Function.Injective (![i₁, i₂] : Fin 2 → Fin n) := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
    have hN : (M.selectRows ![i₁, i₂]).HoldsIn C := hC.selectRows_of_injective hs
    let proj (i : Fin 2) : B ⨯ B ⟶ (fun _ : Fin 2 ↦ B) i :=
      match i with | 0 => Limits.prod.fst | 1 => Limits.prod.snd
    let c : Fan (fun _ : Fin 2 ↦ B) := Fan.mk (B ⨯ B) proj
    have hc : IsLimit c := Fan.IsLimit.mk c (fun t ↦ Limits.prod.lift (t.proj 0) (t.proj 1))
      (fun t i ↦ by fin_cases i <;> simp [c, proj])
      (fun t m hm ↦ Limits.prod.hom_ext
        (by simpa [c, proj] using hm 0) (by simpa [c, proj] using hm 1))
    let r : B ⟶ B ⨯ B := Limits.prod.lift (𝟙 B) (𝟙 B)
    have : Mono r := mono_of_mono_fac (Limits.prod.lift_fst (𝟙 B) (𝟙 B))
    let f (i : Fin 2) (z : Fin k) : A ⟶ B :=
      match i with | 0 => if w₁ z then v else u | 1 => if w₂ z then v else u
    let leftHom (j : Fin m) : A ⟶ B ⨯ B := Limits.prod.lift (f 0 (M.left i₁ j)) (f 1 (M.left i₂ j))
    have hleft_fac (j : Fin m) : FactorsThrough (leftHom j) r :=
      ⟨f 0 (M.left i₁ j), Limits.prod.hom_ext (by simp [r, leftHom])
        (by simp [r, leftHom, f, hleft j])⟩
    obtain ⟨d, hd⟩ := (factorsThrough_iff _ _).mp <|
      hN.factorsThrough_of_isLimit hc r f (leftHom := leftHom)
        (rightHom := Limits.prod.lift u v)
        (fun j i ↦ by fin_cases i <;> simp [c, proj, leftHom])
        (fun i ↦ by fin_cases i <;> simp [c, proj, f, hw₁, hw₂]) hleft_fac
    exact (show d = u by simpa [r] using hd =≫ Limits.prod.fst).symm.trans
      (by simpa [r] using hd =≫ Limits.prod.snd)

/-- `(Type u)ᵒᵖ` satisfies `M` iff `M` satisfies `IsBoolNonTrivial`. -/
theorem holdsIn_typeOp_iff_isBoolNonTrivial (M : ExtendedMatrix n m k) :
    M.HoldsIn (Type u)ᵒᵖ ↔ M.IsBoolNonTrivial := by
  refine ⟨fun hHolds ↦ by
    by_contra hnot
    exact not_isThin_typeOp (isThin_of_holdsIn_of_not_isBoolNonTrivial hnot (Type u)ᵒᵖ hHolds),
    fun hBool ↦ ?_⟩
  let c (Z : Fin n → Type u) : Cofan Z :=
    Cofan.mk (Σ i : Fin n, Z i) fun i ↦ TypeCat.ofHom fun z ↦ ⟨i, z⟩
  let hc (Z : Fin n → Type u) : IsColimit (c Z) :=
    Cofan.IsColimit.mk (c Z) (fun s ↦ TypeCat.ofHom fun p ↦ s.inj p.1 p.2) (fun _ _ ↦ rfl)
      (fun _ d hd ↦ ConcreteCategory.hom_ext _ _ fun ⟨i, z⟩ ↦ ConcreteCategory.congr_hom (hd i) z)
  refine holdsIn_op_of_cofan c hc fun Z B T q _ g hleft ↦ ?_
  have hq : Function.Surjective q := (epi_iff_surjective q).mp inferInstance
  have hcompat {p₁ p₂ : Σ i : Fin n, Z i} (hp : q p₁ = q p₂) :
      g p₁.1 (M.right p₁.1) p₁.2 = g p₂.1 (M.right p₂.1) p₂.2 :=
    hBool.apply_right_eq (g₁ := fun v ↦ g p₁.1 v p₁.2) (g₂ := fun v ↦ g p₂.1 v p₂.2) fun j ↦ by
      obtain ⟨hj, hfac⟩ := hleft j
      have h₁ : hj (q p₁) = _ := ConcreteCategory.congr_hom (hfac p₁.1) p₁.2
      have h₂ : hj (q p₂) = _ := ConcreteCategory.congr_hom (hfac p₂.1) p₂.2
      rw [← h₁, ← h₂, hp]
  refine ⟨TypeCat.ofHom fun b ↦ g (hq b).choose.1 (M.right (hq b).choose.1) (hq b).choose.2,
    (hc Z).hom_ext fun ⟨i⟩ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_⟩
  rw [ConcreteCategory.congr_hom ((hc Z).fac (Cofan.mk T fun i ↦ g i (M.right i)) ⟨i⟩) z]
  exact hcompat (hq (q ⟨i, z⟩)).choose_spec

private def pointedWedgeCofan (Z : Fin n → Pointed.{u}) : Cofan Z :=
  let r (a b : Option (Σ i : Fin n, Z i)) : Prop := ∃ i, a = some ⟨i, (Z i).point⟩ ∧ b = none
  Cofan.mk ⟨Quot r, Quot.mk r none⟩ fun i ↦
    ⟨fun z ↦ Quot.mk r (some ⟨i, z⟩), Quot.sound ⟨i, rfl, rfl⟩⟩

private def pointedWedgeCofanIsColimit (Z : Fin n → Pointed.{u}) :
    IsColimit (pointedWedgeCofan Z) :=
  Cofan.IsColimit.mk (pointedWedgeCofan Z)
    (fun s ↦ ⟨Quot.lift (fun | none => s.pt.point | some ⟨i, z⟩ => (s.inj i).toFun z)
      (by rintro _ _ ⟨i, rfl, rfl⟩; exact (s.inj i).map_point), rfl⟩)
    (fun _ _ ↦ Pointed.Hom.ext rfl)
    (fun _ d hd ↦ Pointed.Hom.ext <| funext <| Quot.ind fun
      | none => d.map_point | some p => congr_fun (congr_arg Pointed.Hom.toFun (hd p.1)) p.2)

/-- `Pointed.{u}ᵒᵖ` satisfies `M` iff `M` satisfies `IsBoolNonTrivial`. -/
theorem holdsIn_pointedOp_iff_isBoolNonTrivial (M : ExtendedMatrix n m k) :
    M.HoldsIn Pointed.{u}ᵒᵖ ↔ M.IsBoolNonTrivial := by
  refine ⟨fun hHolds ↦ by
    by_contra hnot
    exact not_isThin_pointedOp
      (isThin_of_holdsIn_of_not_isBoolNonTrivial hnot Pointed.{u}ᵒᵖ hHolds), fun hBool ↦ ?_⟩
  refine holdsIn_op_of_cofan pointedWedgeCofan pointedWedgeCofanIsColimit fun Z B T q _ g hleft ↦ ?_
  have hq : Function.Surjective q.toFun := Pointed.surjective_of_epi q
  let descR := (pointedWedgeCofanIsColimit Z).desc (Cofan.mk T fun i ↦ g i (M.right i))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨⟨fun _ ↦ T.point, rfl⟩, (pointedWedgeCofanIsColimit Z).hom_ext fun ⟨i⟩ ↦ Fin.elim0 i⟩
  · have hcov (w : (pointedWedgeCofan Z).pt) :
        ∃ (i : Fin n) (z : Z i), ((pointedWedgeCofan Z).inj i).toFun z = w := by
      obtain ⟨o, rfl⟩ := Quot.exists_rep w
      exact match o with
        | none => ⟨⟨0, hn⟩, (Z ⟨0, hn⟩).point, ((pointedWedgeCofan Z).inj ⟨0, hn⟩).map_point⟩
        | some p => ⟨p.1, p.2, rfl⟩
    have hcompat {w₁ w₂ : (pointedWedgeCofan Z).pt} (hw : q.toFun w₁ = q.toFun w₂) :
        descR.toFun w₁ = descR.toFun w₂ := by
      obtain ⟨i₁, z₁, rfl⟩ := hcov w₁; obtain ⟨i₂, z₂, rfl⟩ := hcov w₂
      have hd (i : Fin n) (z : Z i) : descR.toFun (((pointedWedgeCofan Z).inj i).toFun z) =
          (g i (M.right i)).toFun z :=
        congr_fun (congr_arg Pointed.Hom.toFun
          ((pointedWedgeCofanIsColimit Z).fac (Cofan.mk T fun i ↦ g i (M.right i)) ⟨i⟩)) z
      rw [hd i₁ z₁, hd i₂ z₂]
      refine hBool.apply_right_eq (g₁ := fun v ↦ (g i₁ v).toFun z₁)
        (g₂ := fun v ↦ (g i₂ v).toFun z₂) fun j ↦ ?_
      obtain ⟨hj, hfac⟩ := hleft j
      have h₁ : hj.toFun (q.toFun _) = _ := congr_fun (congr_arg Pointed.Hom.toFun (hfac i₁)) z₁
      have h₂ : hj.toFun (q.toFun _) = _ := congr_fun (congr_arg Pointed.Hom.toFun (hfac i₂)) z₂
      rw [← h₁, ← h₂, hw]
    let hFun (b : B) : T := descR.toFun (hq b).choose
    have hq_comp (w : (pointedWedgeCofan Z).pt) : hFun (q.toFun w) = descR.toFun w :=
      hcompat (hq (q.toFun w)).choose_spec
    exact ⟨⟨hFun, by rw [← q.map_point, hq_comp, descR.map_point]; rfl⟩,
      Pointed.Hom.ext (funext hq_comp)⟩

/-- Janelidze / Hoefnagel–Jacqmin–Janelidze characterization of trivial matrices. -/
theorem isTrivial_iff_not_isBoolNonTrivial (M : ExtendedMatrix n m k) :
    M.IsTrivial.{u} ↔ ¬ M.IsBoolNonTrivial :=
  ⟨fun hTriv hBool ↦ not_isThin_typeOp.{u}
    (hTriv (Type u)ᵒᵖ (M.holdsIn_typeOp_iff_isBoolNonTrivial.mpr hBool)),
    fun hnot C _ _ hC ↦ isThin_of_holdsIn_of_not_isBoolNonTrivial hnot C hC⟩

/-- Any trivial matrix forces thinness of every finitely complete category satisfying it. -/
theorem IsTrivial.isThin {M : ExtendedMatrix n m k} (h : M.IsTrivial.{u})
    (C : Type u₁) [Category.{v₁} C] [HasFiniteLimits C] (hC : M.HoldsIn C) : Quiver.IsThin C :=
  isThin_of_holdsIn_of_not_isBoolNonTrivial (M.isTrivial_iff_not_isBoolNonTrivial.mp h) C hC

/-- Every anti-trivial matrix is non-trivial (`¬ M.IsTrivial.{u}`). -/
theorem IsAntiTrivial.not_isTrivial {M : ExtendedMatrix n m k} (h : M.IsAntiTrivial.{u}) :
    ¬ M.IsTrivial.{u} := fun hTriv ↦ not_isThin_typeOp.{u} (hTriv (Type u)ᵒᵖ (h (Type u)ᵒᵖ))

/-- Any non-trivial matrix with `0 < n` has `0 < m` left columns. -/
theorem leftCols_pos_of_not_isTrivial {M : ExtendedMatrix n m k}
    (hn : 0 < n) (h : ¬ M.IsTrivial.{u}) : 0 < m := by
  rw [M.isTrivial_iff_not_isBoolNonTrivial, not_not] at h; exact h.leftCols_pos hn

/-- Janelidze's two-row selection theorem: non-triviality is preserved under `M.twoRow i j`. -/
theorem not_isTrivial_twoRow {M : ExtendedMatrix n m k}
    (h : ¬ M.IsTrivial.{u}) (i j : Fin n) : ¬ (M.twoRow i j).IsTrivial.{u} := by
  rw [M.isTrivial_iff_not_isBoolNonTrivial, not_not] at h
  rw [(M.twoRow i j).isTrivial_iff_not_isBoolNonTrivial, not_not]; exact h.twoRow i j
end Trivial
end ExtendedMatrix

namespace RelMatrix
/-- Boolean valuation non-triviality predicate on bundled `RelMatrix` objects. -/
@[expose]
def IsBoolNonTrivial (M : RelMatrix) : Prop := M.matrix.IsBoolNonTrivial

theorem isBoolNonTrivial_def (M : RelMatrix) : M.IsBoolNonTrivial = M.matrix.IsBoolNonTrivial := rfl

@[simp, grind =] theorem isBoolNonTrivial_iff (M : RelMatrix) :
    M.IsBoolNonTrivial ↔ M.matrix.IsBoolNonTrivial := Iff.rfl

/-- Triviality of a bundled `RelMatrix`. -/
@[expose]
def IsTrivial (M : RelMatrix) : Prop := M.matrix.IsTrivial.{u}

theorem isTrivial_def (M : RelMatrix) : M.IsTrivial.{u} = M.matrix.IsTrivial.{u} := rfl

@[simp, grind =] theorem isTrivial_iff (M : RelMatrix) :
    M.IsTrivial.{u} ↔ M.matrix.IsTrivial.{u} := Iff.rfl

/-- Degeneracy (triviality or anti-triviality) of a bundled `RelMatrix`. -/
@[expose]
def IsDegenerate (M : RelMatrix) : Prop := M.matrix.IsDegenerate.{u}

theorem isDegenerate_def (M : RelMatrix) : M.IsDegenerate.{u} = M.matrix.IsDegenerate.{u} := rfl

@[simp, grind =] theorem isDegenerate_iff (M : RelMatrix) :
    M.IsDegenerate.{u} ↔ M.matrix.IsDegenerate.{u} := Iff.rfl

/-- Boolean characterization of triviality for a bundled `RelMatrix`. -/
theorem isTrivial_iff_not_isBoolNonTrivial (M : RelMatrix) :
    M.IsTrivial.{u} ↔ ¬ M.IsBoolNonTrivial := M.matrix.isTrivial_iff_not_isBoolNonTrivial

/-- Two-row selection preserves non-triviality on bundled `RelMatrix` objects. -/
theorem not_isTrivial_twoRow {M : RelMatrix} (h : ¬ M.IsTrivial.{u}) (i j : Fin M.rows) :
    ¬ (M.twoRow i j).IsTrivial.{u} := by
  simp only [isTrivial_iff, twoRow_matrix] at h ⊢; exact ExtendedMatrix.not_isTrivial_twoRow h i j
end RelMatrix

/-! ### Relational row-closure category `RelRowCat` and syntactic implication criterion -/

namespace ExtendedMatrix
section RowClosure
variable {n m k N : ℕ}

/-- An `N`-ary set-theoretic relation `D : Set (Fin N → α)` is `M`-row-closed if it is strictly
closed under every `N`-row selection `M.selectRows w` (`w : Fin N → Fin n`). -/
@[expose]
def IsRowClosed (M : ExtendedMatrix n m k) {α : Type*} (D : Set (Fin N → α)) : Prop :=
  ∀ (w : Fin N → Fin n) (g : Fin N → Fin k → α),
    (∀ l : Fin m, (fun p ↦ g p (M.left (w p) l)) ∈ D) → (fun p ↦ g p (M.right (w p))) ∈ D

theorem isRowClosed_def (M : ExtendedMatrix n m k) {α : Type*} (D : Set (Fin N → α)) :
    M.IsRowClosed D = ∀ (w : Fin N → Fin n) (g : Fin N → Fin k → α),
      (∀ l : Fin m, (fun p ↦ g p (M.left (w p) l)) ∈ D) → (fun p ↦ g p (M.right (w p))) ∈ D := rfl

@[grind =] theorem isRowClosed_iff (M : ExtendedMatrix n m k) {α : Type*} (D : Set (Fin N → α)) :
    M.IsRowClosed D ↔ ∀ (w : Fin N → Fin n) (g : Fin N → Fin k → α),
      (∀ l : Fin m, (fun p ↦ g p (M.left (w p) l)) ∈ D) → (fun p ↦ g p (M.right (w p))) ∈ D :=
  Iff.rfl

theorem isRowClosed_univ (M : ExtendedMatrix n m k) {α : Type*} :
    M.IsRowClosed (Set.univ : Set (Fin N → α)) := fun _ _ _ ↦ trivial

theorem isRowClosed_empty (M : ExtendedMatrix n m k) (hm : 0 < m) {α : Type*} :
    M.IsRowClosed (∅ : Set (Fin N → α)) := fun _ _ hl ↦ False.elim (hl ⟨0, hm⟩)

theorem IsRowClosed.sInter {M : ExtendedMatrix n m k} {α : Type*}
    {S : Set (Set (Fin N → α))} (hS : ∀ D ∈ S, M.IsRowClosed D) : M.IsRowClosed (⋂₀ S) :=
  fun w g hl D hD ↦ hS D hD w g fun l ↦ hl l D hD

theorem IsRowClosed.preimage_comp {M : ExtendedMatrix n m k} {α β : Type*}
    {D : Set (Fin N → β)} (hD : M.IsRowClosed D) (h : α → β) :
    M.IsRowClosed {t : Fin N → α | (h ∘ t) ∈ D} := fun w g hl ↦ hD w (fun p v ↦ h (g p v)) hl

/-- The `M`-row-closure of a subset `S₀ ⊆ α^N`, defined as the intersection of all `M`-row-closed
`N`-ary relations containing `S₀`. -/
@[expose]
def rowClosure (M : ExtendedMatrix n m k) {α : Type*} (S₀ : Set (Fin N → α)) : Set (Fin N → α) :=
  sInf {D | S₀ ⊆ D ∧ M.IsRowClosed D}

theorem rowClosure_def (M : ExtendedMatrix n m k) {α : Type*} (S₀ : Set (Fin N → α)) :
    M.rowClosure S₀ = sInf {D | S₀ ⊆ D ∧ M.IsRowClosed D} := rfl

theorem subset_rowClosure (M : ExtendedMatrix n m k) {α : Type*} (S₀ : Set (Fin N → α)) :
    S₀ ⊆ M.rowClosure S₀ := fun _ ht _ ⟨hsub, _⟩ ↦ hsub ht

theorem isRowClosed_rowClosure (M : ExtendedMatrix n m k) {α : Type*} (S₀ : Set (Fin N → α)) :
    M.IsRowClosed (M.rowClosure S₀) := IsRowClosed.sInter fun _ ⟨_, hD⟩ ↦ hD

theorem rowClosure_minimal (M : ExtendedMatrix n m k) {α : Type*}
    {S₀ D : Set (Fin N → α)} (hsub : S₀ ⊆ D) (hD : M.IsRowClosed D) : M.rowClosure S₀ ⊆ D :=
  fun _ ht ↦ ht D ⟨hsub, hD⟩

@[simp] theorem rowClosure_eq_self {M : ExtendedMatrix n m k} {α : Type*}
    {D : Set (Fin N → α)} (hD : M.IsRowClosed D) : M.rowClosure D = D :=
  Set.Subset.antisymm (M.rowClosure_minimal Set.Subset.rfl hD) (M.subset_rowClosure D)

theorem image_comp_rowClosure_subset (M : ExtendedMatrix n m k) {α β : Type*}
    {S₀ : Set (Fin N → α)} {D : Set (Fin N → β)} (hD : M.IsRowClosed D) (h : α → β)
    (hS₀ : ∀ t ∈ S₀, (h ∘ t) ∈ D) : ∀ t ∈ M.rowClosure S₀, (h ∘ t) ∈ D :=
  M.rowClosure_minimal (D := {t | (h ∘ t) ∈ D}) hS₀ (hD.preimage_comp h)
end RowClosure
end ExtendedMatrix

/-- The relational row-closure category $\mathbf{Rel}_N(M)$ whose objects are types in `Type u`
equipped with an `M`-row-closed `N`-ary relation and whose morphisms preserve the relation. -/
structure RelRowCat {n m k : ℕ} (M : ExtendedMatrix n m k) (N : ℕ) : Type (u + 1) where
  /-- Underlying carrier type of the relational structure. -/
  carrier : Type u
  /-- Bundled `M`-row-closed `N`-ary relation on `carrier`. -/
  rel : { D : Set (Fin N → carrier) // M.IsRowClosed D }

namespace RelRowCat
section CategoryAndColimits
variable {n m k N : ℕ} {M : ExtendedMatrix n m k}

/-- Morphisms in `RelRowCat M N`: carrier maps preserving the `M`-row-closed `N`-ary relation. -/
@[ext] structure Hom (X Y : RelRowCat.{u} M N) : Type u where
  /-- Underlying function between carriers. -/
  toFun : X.carrier → Y.carrier
  /-- Coordinatewise preservation of the `N`-ary relation. -/
  map_rel : ∀ t ∈ X.rel.val, (toFun ∘ t) ∈ Y.rel.val

/-- `LargeCategory` instance on `RelRowCat.{u} M N`. -/
instance instLargeCategory (M : ExtendedMatrix n m k) (N : ℕ) :
    LargeCategory.{u} (RelRowCat.{u} M N) where
  Hom := Hom
  id _ := ⟨_root_.id, fun _ ht ↦ ht⟩
  comp f g := ⟨g.toFun ∘ f.toFun, fun t ht ↦ g.map_rel (f.toFun ∘ t) (f.map_rel t ht)⟩

@[simp] theorem id_toFun (X : RelRowCat.{u} M N) : (𝟙 X : X ⟶ X).toFun = _root_.id := rfl

@[simp] theorem comp_toFun {X Y Z : RelRowCat.{u} M N} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toFun = g.toFun ∘ f.toFun := rfl

@[ext] theorem hom_ext {X Y : RelRowCat.{u} M N} {f g : X ⟶ Y} (h : f.toFun = g.toFun) : f = g :=
  Hom.ext h

private def coprodCofan {p : ℕ} (A : Fin p → RelRowCat.{u} M N) : Cofan A :=
  let S₀ : Set (Fin N → Σ j : Fin p, (A j).carrier) :=
    { u | ∃ (j : Fin p) (t : Fin N → (A j).carrier), t ∈ (A j).rel.val ∧ u = fun q ↦ ⟨j, t q⟩ }
  Cofan.mk ⟨Σ j : Fin p, (A j).carrier, ⟨M.rowClosure S₀, M.isRowClosed_rowClosure S₀⟩⟩
    fun j ↦ ⟨fun x ↦ ⟨j, x⟩, fun t ht ↦ M.subset_rowClosure S₀ ⟨j, t, ht, rfl⟩⟩

private def isColimitCoprodCofan {p : ℕ} (A : Fin p → RelRowCat.{u} M N) :
    IsColimit (coprodCofan A) :=
  Cofan.IsColimit.mk (coprodCofan A)
    (fun s ↦ { toFun := fun x ↦ (s.inj x.1).toFun x.2
               map_rel := M.image_comp_rowClosure_subset s.pt.rel.property _ <| by
                 rintro _ ⟨j, t, ht, rfl⟩; exact (s.inj j).map_rel t ht })
    (fun _ _ ↦ Hom.ext rfl)
    (fun _ d hd ↦ Hom.ext <| funext fun ⟨j, x⟩ ↦ congr_fun (congr_arg Hom.toFun (hd j)) x)

/-- `RelRowCat.{u} M N` has all finite coproducts. -/
instance instHasFiniteCoproducts (M : ExtendedMatrix n m k) (N : ℕ) :
    HasFiniteCoproducts (RelRowCat.{u} M N) := by
  refine ⟨fun _ ↦ ⟨fun F ↦ ?_⟩⟩
  have : HasColimit (Discrete.functor (F.obj ∘ Discrete.mk)) := ⟨⟨⟨_, isColimitCoprodCofan _⟩⟩⟩
  exact hasColimit_of_iso Discrete.natIsoFunctor

/-- `RelRowCat.{u} M N` has all coequalizers. -/
instance instHasCoequalizers (M : ExtendedMatrix n m k) (N : ℕ) :
    HasCoequalizers (RelRowCat.{u} M N) := by
  have : ∀ {X Y : RelRowCat.{u} M N} (f g : X ⟶ Y), HasColimit (parallelPair f g) :=
    fun {X Y} f g ↦ by
      let relv (y₁ y₂ : Y.carrier) : Prop := ∃ x : X.carrier, f.toFun x = y₁ ∧ g.toFun x = y₂
      let S₀ : Set (Fin N → Quot relv) := { u | ∃ t ∈ Y.rel.val, u = Quot.mk relv ∘ t }
      let π : Y ⟶ ⟨Quot relv, ⟨M.rowClosure S₀, M.isRowClosed_rowClosure S₀⟩⟩ :=
        ⟨Quot.mk relv, fun t ht ↦ M.subset_rowClosure S₀ ⟨t, ht, rfl⟩⟩
      let cf : Cofork f g := Cofork.ofπ π (Hom.ext <| funext fun x ↦ Quot.sound ⟨x, rfl, rfl⟩)
      refine ⟨⟨⟨cf, Cofork.IsColimit.mk cf (fun s ↦
        { toFun := Quot.lift s.π.toFun <| by
            rintro _ _ ⟨x, rfl, rfl⟩; exact congr_fun (congr_arg Hom.toFun s.condition) x
          map_rel := M.image_comp_rowClosure_subset s.pt.rel.property _ <| by
            rintro _ ⟨t, ht, rfl⟩; exact s.π.map_rel t ht })
        (fun _ ↦ Hom.ext rfl)
        (fun _ d hd ↦ Hom.ext <| funext <| Quot.ind fun y ↦
          congr_fun (congr_arg Hom.toFun hd) y)⟩⟩⟩
  exact hasCoequalizers_of_hasColimit_parallelPair _

/-- `RelRowCat.{u} M N` has all finite colimits (so `(RelRowCat.{u} M N)ᵒᵖ` has finite limits). -/
instance instHasFiniteColimits (M : ExtendedMatrix n m k) (N : ℕ) :
    HasFiniteColimits (RelRowCat.{u} M N) := by
  exact hasFiniteColimits_of_hasCoequalizers_and_finite_coproducts

/-- Every epimorphism in `RelRowCat.{u} M N` is surjective on underlying carriers. -/
theorem surjective_of_epi {X Y : RelRowCat.{u} M N} (q : X ⟶ Y) [Epi q] :
    Function.Surjective q.toFun := by
  classical
  intro y₀; by_contra hmem
  let B : RelRowCat.{u} M N := ⟨ULift.{u} Bool, ⟨Set.univ, M.isRowClosed_univ⟩⟩
  let g₀ : Y ⟶ B := ⟨fun _ ↦ ULift.up false, fun _ _ ↦ trivial⟩
  let g₁ : Y ⟶ B := ⟨fun y ↦ ULift.up (decide (y = y₀)), fun _ _ ↦ trivial⟩
  have hcomp : q ≫ g₀ = q ≫ g₁ := Hom.ext <| funext fun x ↦
    congr_arg ULift.up (decide_eq_false (fun h ↦ hmem ⟨x, h⟩)).symm
  have hval : ULift.up false = ULift.up (decide (y₀ = y₀)) :=
    congr_arg (fun h : Y ⟶ B ↦ h.toFun y₀) ((cancel_epi q).mp hcomp)
  rw [decide_eq_true rfl] at hval; exact Bool.false_ne_true (congr_arg ULift.down hval)
end CategoryAndColimits
end RelRowCat

namespace ExtendedMatrix

/-- Whenever `M` satisfies the Boolean valuation criterion `IsBoolNonTrivial`, the finitely
complete category `(RelRowCat.{u} M N)ᵒᵖ` satisfies `M` for every arity `N : ℕ`. -/
theorem IsBoolNonTrivial.holdsIn_relRowCatOp {n m k : ℕ} {M : ExtendedMatrix n m k}
    (hBool : M.IsBoolNonTrivial) (N : ℕ) : M.HoldsIn (RelRowCat.{u} M N)ᵒᵖ := by
  refine holdsIn_op_of_cofan RelRowCat.coprodCofan RelRowCat.isColimitCoprodCofan
    fun Z B T q _ g hleft ↦ ?_
  have hq : Function.Surjective q.toFun := RelRowCat.surjective_of_epi q
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hempty : IsEmpty B.carrier := ⟨fun b ↦ let ⟨⟨i, _⟩, _⟩ := hq b; Fin.elim0 i⟩
      have hrel : ∀ t ∈ B.rel.val, (isEmptyElim ∘ t : Fin N → T.carrier) ∈ T.rel.val := by
        rcases Nat.eq_zero_or_pos N with rfl | hN
        · intro t _
          have huniv := T.rel.property Fin.elim0 (fun p _ ↦ p.elim0) (fun l ↦ l.elim0)
          rwa [show (isEmptyElim ∘ t : Fin 0 → T.carrier) = fun p ↦ p.elim0 from
            funext fun p ↦ p.elim0]
        · exact fun t _ ↦ isEmptyElim (t ⟨0, hN⟩)
      exact ⟨⟨isEmptyElim, hrel⟩,
        (RelRowCat.isColimitCoprodCofan Z).hom_ext fun ⟨i⟩ ↦ Fin.elim0 i⟩
    · exact False.elim (Nat.lt_irrefl 0 (hBool.leftCols_pos hn))
  · rcases Nat.eq_zero_or_pos n with rfl | _
    · obtain ⟨h₀, _⟩ := hleft ⟨0, hm⟩
      exact ⟨h₀, (RelRowCat.isColimitCoprodCofan Z).hom_ext fun ⟨i⟩ ↦ Fin.elim0 i⟩
    · choose hj hfac using hleft
      have hcompat {p₁ p₂ : Σ i : Fin n, (Z i).carrier} (hp : q.toFun p₁ = q.toFun p₂) :
          (g p₁.1 (M.right p₁.1)).toFun p₁.2 = (g p₂.1 (M.right p₂.1)).toFun p₂.2 :=
        hBool.apply_right_eq (g₁ := fun v ↦ (g p₁.1 v).toFun p₁.2)
          (g₂ := fun v ↦ (g p₂.1 v).toFun p₂.2) fun j ↦ by
            have h₁ : (hj j).toFun (q.toFun p₁) = _ :=
              congr_fun (congr_arg RelRowCat.Hom.toFun (hfac j p₁.1)) p₁.2
            have h₂ : (hj j).toFun (q.toFun p₂) = _ :=
              congr_fun (congr_arg RelRowCat.Hom.toFun (hfac j p₂.1)) p₂.2
            rw [← h₁, ← h₂, hp]
      let hFun (b : B.carrier) : T.carrier :=
        (g (hq b).choose.1 (M.right (hq b).choose.1)).toFun (hq b).choose.2
      have hq_comp (p : Σ i : Fin n, (Z i).carrier) :
          hFun (q.toFun p) = (g p.1 (M.right p.1)).toFun p.2 := hcompat (hq (q.toFun p)).choose_spec
      have hmap_rel : ∀ t ∈ B.rel.val, (hFun ∘ t) ∈ T.rel.val := fun t ht ↦ by
        let w (p : Fin N) : Fin n := (hq (t p)).choose.1
        let z (p : Fin N) : (Z (w p)).carrier := (hq (t p)).choose.2
        let φ (p : Fin N) (v : Fin k) : T.carrier := (g (w p) v).toFun (z p)
        refine T.rel.property w φ fun l ↦ ?_
        have heq : (fun p ↦ φ p (M.left (w p) l)) = (hj l).toFun ∘ t := funext fun p ↦ by
          have hl : (hj l).toFun (q.toFun ⟨w p, z p⟩) = φ p (M.left (w p) l) :=
            congr_fun (congr_arg RelRowCat.Hom.toFun (hfac l (w p))) (z p)
          rw [← hl]; exact congr_arg (hj l).toFun (hq (t p)).choose_spec
        rw [heq]; exact (hj l).map_rel t ht
      exact ⟨⟨hFun, hmap_rel⟩, (RelRowCat.isColimitCoprodCofan Z).hom_ext fun ⟨i⟩ ↦
        RelRowCat.Hom.ext <| funext fun z ↦ hq_comp ⟨i, z⟩⟩

/-- Syntactic Non-Implication Theorem (Hoefnagel–Jacqmin–Janelidze). -/
theorem not_impliesLex_of_exists_isRowClosed {n m k n' m' k' : ℕ}
    {M : ExtendedMatrix n m k} {N : ExtendedMatrix n' m' k'} (hn : 0 < n) (hM : ¬ M.IsTrivial.{u})
    (hD : ∃ D : Set (Fin n' → Fin k'),
      M.IsRowClosed D ∧ (∀ j : Fin m', N.leftCol j ∈ D) ∧ N.right ∉ D) :
    ¬ M.ImpliesLex.{u} N := by
  have hBool : M.IsBoolNonTrivial := by rwa [M.isTrivial_iff_not_isBoolNonTrivial, not_not] at hM
  have hm : 0 < m := hBool.leftCols_pos hn
  obtain ⟨D, hD_closed, hD_left, hD_right⟩ := hD
  intro hImp
  have hN := hImp (RelRowCat.{u} M n')ᵒᵖ (hBool.holdsIn_relRowCatOp n')
  let Z : Fin n' → RelRowCat.{u} M n' := fun _ ↦ ⟨ULift.{u} PUnit, ⟨∅, M.isRowClosed_empty hm⟩⟩
  let W : RelRowCat.{u} M n' := ⟨ULift.{u} (Fin n'), ⟨∅, M.isRowClosed_empty hm⟩⟩
  let c : Cofan Z := Cofan.mk W fun p ↦ ⟨fun _ ↦ ULift.up p, fun _ h ↦ False.elim h⟩
  let hc : IsColimit c := Cofan.IsColimit.mk c
    (fun s ↦ ⟨fun p ↦ (s.inj p.down).toFun (ULift.up PUnit.unit), fun _ h ↦ False.elim h⟩)
    (fun _ _ ↦ RelRowCat.Hom.ext (funext fun ⟨⟨⟩⟩ ↦ rfl))
    (fun _ d hd ↦ RelRowCat.Hom.ext <| funext fun ⟨p⟩ ↦
      congr_fun (congr_arg RelRowCat.Hom.toFun (hd p)) (ULift.up PUnit.unit))
  let idTuple : Fin n' → ULift.{u} (Fin n') := ULift.up
  let B : RelRowCat.{u} M n' :=
    ⟨ULift.{u} (Fin n'), ⟨M.rowClosure {idTuple}, M.isRowClosed_rowClosure _⟩⟩
  let q : W ⟶ B := ⟨_root_.id, fun _ h ↦ False.elim h⟩
  have : Epi q :=
    ⟨fun _ _ h ↦ RelRowCat.Hom.ext (congr_arg (RelRowCat.Hom.toFun (X := W) (Y := _)) h)⟩
  let T : RelRowCat.{u} M n' :=
    ⟨ULift.{u} (Fin k'), ⟨{t | (ULift.down ∘ t) ∈ D}, hD_closed.preimage_comp ULift.down⟩⟩
  let f (p : Fin n') (v : Fin k') : op T ⟶ op (Z p) :=
    Quiver.Hom.op (X := Z p) (Y := T) ⟨fun _ ↦ ULift.up v, fun _ h ↦ False.elim h⟩
  let leftHom (j : Fin m') : op T ⟶ op W :=
    Quiver.Hom.op (X := W) (Y := T) ⟨fun p ↦ ULift.up (N.left p.down j), fun _ h ↦ False.elim h⟩
  let rightHom : op T ⟶ op W :=
    Quiver.Hom.op (X := W) (Y := T) ⟨fun p ↦ ULift.up (N.right p.down), fun _ h ↦ False.elim h⟩
  obtain ⟨u, hu⟩ := (factorsThrough_iff _ _).mp <|
    hN.factorsThrough_of_isLimit (Cofan.IsColimit.op hc) q.op f
      (leftHom := leftHom) (rightHom := rightHom)
      (fun _ _ ↦ Quiver.Hom.unop_inj (RelRowCat.Hom.ext rfl))
      (fun _ ↦ Quiver.Hom.unop_inj (RelRowCat.Hom.ext rfl)) fun j ↦
        ⟨Quiver.Hom.op (X := B) (Y := T)
          { toFun := fun p ↦ ULift.up (N.left p.down j)
            map_rel := M.image_comp_rowClosure_subset T.rel.property _ <| by
              rintro _ rfl; simpa [T, idTuple, Function.comp_def, N.leftCol_def] using hD_left j },
          Quiver.Hom.unop_inj (RelRowCat.Hom.ext rfl)⟩
  have hu_fun : u.unop.toFun = fun p : ULift.{u} (Fin n') ↦ ULift.up (N.right p.down) :=
    congr_arg RelRowCat.Hom.toFun (Quiver.Hom.op_inj hu)
  have hmem := u.unop.map_rel idTuple (M.subset_rowClosure _ rfl)
  rw [hu_fun] at hmem; exact hD_right hmem

/-- Syntactic sufficiency for `HoldsIn` via `M.rowClosure`. -/
theorem HoldsIn.of_mem_rowClosure {n m k n' m' k' : ℕ}
    {M : ExtendedMatrix n m k} {N : ExtendedMatrix n' m' k'}
    (hmem : N.right ∈ M.rowClosure (Set.range N.leftCol))
    {C : Type u₁} [Category.{v₁} C] [HasFiniteLimits C] (hM : M.HoldsIn C) : N.HoldsIn C := by
  rw [N.holdsIn_iff]; intro X R r _ S f hr
  let D : Set (Fin n' → Fin k') := { t | FactorsThrough (Pi.lift fun p ↦ f p (t p)) r }
  have hsub : Set.range N.leftCol ⊆ D := by
    rintro _ ⟨j, rfl⟩; change FactorsThrough _ r
    rw [show (Pi.lift fun p ↦ f p (N.leftCol j p)) = N.interpLeftCol f j by ext p; simp]
    exact hr j
  have hD : M.IsRowClosed D := fun w g hg ↦ by
    have hsel := (M.selectRows w).holdsIn_iff C |>.mp (hM.selectRows w)
    let f' (p : Fin n') (v : Fin k) : S ⟶ X p := f p (g p v)
    have hout := hsel r f' fun l ↦ by
      rw [show (M.selectRows w).interpLeftCol f' l =
        Pi.lift fun p ↦ f p (g p (M.left (w p) l)) by ext p; simp [f']]
      exact hg l
    rwa [show (M.selectRows w).interpRightCol f' =
      Pi.lift fun p ↦ f p (g p (M.right (w p))) by ext p; simp [f']] at hout
  have hright_mem : FactorsThrough (Pi.lift fun p ↦ f p (N.right p)) r :=
    M.rowClosure_minimal hsub hD hmem
  rwa [show (Pi.lift fun p ↦ f p (N.right p)) = N.interpRightCol f by ext p; simp] at hright_mem

/-- Syntactic decision criterion for `ImpliesLex`. -/
theorem impliesLex_iff_mem_rowClosure {n m k n' m' k' : ℕ}
    {M : ExtendedMatrix n m k} {N : ExtendedMatrix n' m' k'} (hn : 0 < n) (hM : ¬ M.IsTrivial.{u}) :
    M.ImpliesLex.{u} N ↔ N.right ∈ M.rowClosure (Set.range N.leftCol) :=
  ⟨fun hImp ↦ by
    by_contra hnot
    exact not_impliesLex_of_exists_isRowClosed hn hM
      ⟨M.rowClosure (Set.range N.leftCol), M.isRowClosed_rowClosure _,
        fun j ↦ M.subset_rowClosure _ ⟨j, rfl⟩, hnot⟩ hImp,
   fun hmem C _ _ hC ↦ hC.of_mem_rowClosure hmem⟩

/-! ### The two-row trichotomy -/

/-- If a two-row matrix `M` does not contain its right column among its left columns, then every
finitely complete category satisfying `M` is a Mal'tsev category. -/
theorem isMaltsevCategory_of_holdsIn_of_not_hasRightColInLeft {m k : ℕ} {M : ExtendedMatrix 2 m k}
    (h : ¬ M.HasRightColInLeft) {C : Type u₁} [Category.{v₁} C] [HasFiniteLimits C]
    (hC : M.HoldsIn C) : IsMaltsevCategory C := by
  classical
  rw [isMaltsevCategory_iff]
  let σ (i : Fin 2) (v : Fin k) : Fin 2 := if v = M.right i then 0 else 1
  refine hC.of_syntacticInterp σ (fun j ↦ ?_) (fun i ↦ by fin_cases i <;> simp [σ])
  by_cases h0 : M.left 0 j = M.right 0 <;> by_cases h1 : M.left 1 j = M.right 1
  · exact False.elim (h ⟨j, fun i ↦ by fin_cases i <;> assumption⟩)
  · exact ⟨0, fun i ↦ by fin_cases i <;> simp [σ, h0, h1]⟩
  · exact ⟨2, fun i ↦ by fin_cases i <;> simp [σ, h0, h1]⟩
  · exact ⟨1, fun i ↦ by fin_cases i <;> simp [σ, h0, h1]⟩

/-- Every non-anti-trivial two-row matrix `lex`-implies `ExtendedMatrix.maltsev`. -/
theorem impliesLex_maltsev_of_not_isAntiTrivial {m k : ℕ} {M : ExtendedMatrix 2 m k}
    (h : ¬ M.IsAntiTrivial.{u}) : M.ImpliesLex.{u} ExtendedMatrix.maltsev :=
  fun C _ _ hC ↦ (isMaltsevCategory_iff C).mp (isMaltsevCategory_of_holdsIn_of_not_hasRightColInLeft
    (mt M.isAntiTrivial_iff_hasRightColInLeft.mpr h) hC)

private inductive AltOddPath {m k : ℕ} (M : ExtendedMatrix 2 m k) : Fin k → Fin k → Prop
  | base (j : Fin m) : AltOddPath M (M.left 0 j) (M.left 1 j)
  | step {a₀ b₁ a₁ b₂ : Fin k} : AltOddPath M a₀ b₁ → (j₁ j₂ : Fin m) →
      M.left 0 j₁ = a₁ → M.left 1 j₁ = b₁ → M.left 0 j₂ = a₁ → M.left 1 j₂ = b₂ →
      AltOddPath M a₀ b₂

/-- If a two-row matrix `M` satisfies `IsBoolNonTrivial`, every Mal'tsev category satisfies `M`. -/
theorem IsBoolNonTrivial.holdsIn_of_isMaltsevCategory {m k : ℕ} {M : ExtendedMatrix 2 m k}
    (h : M.IsBoolNonTrivial) {C : Type u₁} [Category.{v₁} C] [HasFiniteLimits C]
    (hMal : IsMaltsevCategory C) : M.HoldsIn C := by
  classical
  let P₀ (z₀ : Fin k) : Prop :=
    z₀ = M.right 0 ∨ ∃ j : Fin m, AltOddPath M (M.right 0) (M.left 1 j) ∧ M.left 0 j = z₀
  let P₁ (z₁ : Fin k) : Prop := AltOddPath M (M.right 0) z₁
  have hiff (j : Fin m) : P₀ (M.left 0 j) ↔ P₁ (M.left 1 j) :=
    ⟨by rintro (heq | ⟨j', hp, hj'⟩)
        · dsimp only [P₁]; rw [← heq]; exact AltOddPath.base j
        · exact AltOddPath.step hp j' j rfl rfl hj'.symm rfl, fun hp ↦ Or.inr ⟨j, hp, rfl⟩⟩
  have hbool := h 0 1 (fun z ↦ decide (P₀ z)) (fun z ↦ decide (P₁ z))
    (fun j ↦ decide_eq_decide.mpr (hiff j))
  rw [decide_eq_true (Or.inl rfl : P₀ (M.right 0))] at hbool
  have hpath : AltOddPath M (M.right 0) (M.right 1) := of_decide_eq_true hbool.symm
  rw [M.holdsIn_iff]; intro X R r _ S f hr
  let inv : X 0 ⨯ X 1 ⟶ ∏ᶜ X := Pi.lift fun i ↦
    match i with | 0 => Limits.prod.fst | 1 => Limits.prod.snd
  have : IsIso (piTwo X 0 1) :=
    ⟨⟨inv, ⟨by ext i; fin_cases i <;> simp [inv], by ext <;> simp [inv]⟩⟩⟩
  let r' : R ⟶ X 0 ⨯ X 1 := r ≫ piTwo X 0 1
  have hcol (j : Fin m) :
      FactorsThrough (Limits.prod.lift (f 0 (M.left 0 j)) (f 1 (M.left 1 j))) r' := by
    rw [← show M.interpLeftCol f j ≫ piTwo X 0 1 =
      Limits.prod.lift (f 0 (M.left 0 j)) (f 1 (M.left 1 j)) by ext <;> simp]
    exact (hr j).comp_right (piTwo X 0 1)
  have hind {a b : Fin k} (hp : AltOddPath M a b) :
      FactorsThrough (Limits.prod.lift (f 0 a) (f 1 b)) r' := by
    induction hp with
    | base j => exact hcol j
    | step _ j₁ j₂ hj₁₀ hj₁₁ hj₂₀ hj₂₁ ih =>
      exact hMal.factorsThrough_prod r' ih (hj₁₀ ▸ hj₁₁ ▸ hcol j₁) (hj₂₀ ▸ hj₂₁ ▸ hcol j₂)
  have hout := hind hpath
  rwa [← show M.interpRightCol f ≫ piTwo X 0 1 =
    Limits.prod.lift (f 0 (M.right 0)) (f 1 (M.right 1)) by ext <;> simp,
    factorsThrough_comp_mono_iff] at hout

/-- `ExtendedMatrix.maltsev` `lex`-implies every non-trivial two-row matrix `M`. -/
theorem maltsev_impliesLex_of_not_isTrivial {m k : ℕ} {M : ExtendedMatrix 2 m k}
    (h : ¬ M.IsTrivial.{u}) : ExtendedMatrix.maltsev.ImpliesLex.{u} M := by
  have hBool : M.IsBoolNonTrivial := by rwa [M.isTrivial_iff_not_isBoolNonTrivial, not_not] at h
  exact fun C _ _ hMal ↦ hBool.holdsIn_of_isMaltsevCategory ((isMaltsevCategory_iff C).mpr hMal)

/-- Every non-degenerate two-row matrix is `lex`-equivalent to `ExtendedMatrix.maltsev`. -/
theorem equivLex_maltsev_of_not_isDegenerate {m k : ℕ} {M : ExtendedMatrix 2 m k}
    (h : ¬ M.IsDegenerate.{u}) : M.EquivLex.{u} ExtendedMatrix.maltsev := by
  rw [M.isDegenerate_iff, not_or] at h
  exact ⟨impliesLex_maltsev_of_not_isAntiTrivial h.2, maltsev_impliesLex_of_not_isTrivial h.1⟩

/-- Hoefnagel–Jacqmin–Janelidze Two-Row Trichotomy. -/
theorem twoRow_trichotomy {m k : ℕ} (M : ExtendedMatrix 2 m k) :
    M.IsTrivial.{u} ∨ M.IsAntiTrivial.{u} ∨ M.EquivLex.{u} ExtendedMatrix.maltsev := by
  by_cases hTriv : M.IsTrivial.{u}
  · exact Or.inl hTriv
  · by_cases hAnti : M.IsAntiTrivial.{u}
    · exact Or.inr (Or.inl hAnti)
    · exact Or.inr <| Or.inr
        ⟨impliesLex_maltsev_of_not_isAntiTrivial hAnti, maltsev_impliesLex_of_not_isTrivial hTriv⟩

/-- The Mal'tsev matrix `ExtendedMatrix.maltsev` is not anti-trivial. -/
theorem not_isAntiTrivial_maltsev : ¬ ExtendedMatrix.maltsev.IsAntiTrivial.{u} :=
  fun h ↦ not_isMaltsevCategory_type.{u} ((isMaltsevCategory_iff (Type u)).mpr (h (Type u)))

/-- The Mal'tsev matrix `ExtendedMatrix.maltsev` is not trivial. -/
theorem not_isTrivial_maltsev : ¬ ExtendedMatrix.maltsev.IsTrivial.{u} := by
  rw [ExtendedMatrix.maltsev.isTrivial_iff_not_isBoolNonTrivial, not_not]; intro i₁ i₂ w₁ w₂ h
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  fin_cases i₁ <;> fin_cases i₂ <;> simp at h0 h1 h2 ⊢ <;> grind
end ExtendedMatrix

namespace RelMatrix
/-- Two-row trichotomy for bundled `RelMatrix` objects with `M.rows = 2`. -/
theorem twoRow_trichotomy {M : RelMatrix} (hrows : M.rows = 2) :
    M.IsTrivial.{u} ∨ M.IsAntiTrivial.{u} ∨ M.EquivLex.{u} RelMatrix.maltsev := by
  rcases M with ⟨rows, leftCols, vars, _, _, mat⟩; subst hrows; exact mat.twoRow_trichotomy
end RelMatrix

end CategoryTheory

end PaperLib
