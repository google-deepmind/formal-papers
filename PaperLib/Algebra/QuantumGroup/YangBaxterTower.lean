module

public import PaperLib.GroupTheory.Braid.ArtinRepresentation
public import PaperLib.GroupTheory.Braid.GarsideTwist
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import TauCeti.CategoryTheory.Monoidal.Braided.TensorPow
public import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Categorical Yang–Baxter Automorphisms and Braid Tensor-Power Towers

An isomorphism `c : X ⊗ X ≅ X ⊗ X` on an object `X` of a monoidal category `C` satisfying the
categorical braid (constant Yang–Baxter) equation on `X ⊗ (X ⊗ X)` induces a compatible tower of
Artin braid representations `BraidGroup n →* Aut (tensorPow X n)` on `TauCeti.tensorPow X n`,
specializing to Joyal–Street braided towers, symmetric permutation factorizations, and `ModuleCat`
R-matrix towers.

## Main declarations

- `CategoryTheory.MonoidalCategory.ybLeft3`, `CategoryTheory.MonoidalCategory.ybRight3`,
  `CategoryTheory.MonoidalCategory.IsYangBaxterEnd`,
  `CategoryTheory.MonoidalCategory.IsYangBaxterIso`,
  `CategoryTheory.MonoidalCategory.tensorPowCrossingIso`
- `CategoryTheory.MonoidalCategory.tensorPowCrossingIso_hom_comm`,
  `CategoryTheory.MonoidalCategory.tensorPowCrossingIso_hom_braid`
- `CategoryTheory.MonoidalCategory.yangBaxterBraidRep`,
  `CategoryTheory.MonoidalCategory.yangBaxterDiagramRep`, `TauCeti.BraidGroup.shiftHom`
- `CategoryTheory.MonoidalCategory.isYangBaxterIso_braiding`,
  `CategoryTheory.MonoidalCategory.braidedTensorPowRep`,
  `CategoryTheory.MonoidalCategory.braidedTensorPowDiagramRep`,
  `CategoryTheory.MonoidalCategory.involutiveTensorPowPermRep`,
  `CategoryTheory.MonoidalCategory.symmetricTensorPowPermRep`
- `CategoryTheory.MonoidalCategory.braidedTensorPowDiagramRep_torusBraid`,
  `CategoryTheory.MonoidalCategory.braidedTensorPowRep_descSweep`
- `CategoryTheory.MonoidalCategory.moduleRMatrixIso`,
  `CategoryTheory.MonoidalCategory.moduleRMatrixBraidRep`,
  `CategoryTheory.MonoidalCategory.finTwoTransvectionEquiv`,
  `CategoryTheory.MonoidalCategory.intTwoTransvectionEquiv`

## References

* Willie Aboumrad, *Quantum computing with anyons: an $F$-matrix and braid calculator*,
  arXiv:2212.00831 (2022) (source licensed under CC BY 4.0).
-/

public section

universe v u

namespace TauCeti.BraidGroup

/-- Initial-strand shift `BraidGroup n →* BraidGroup (n + 1)` (`sigma i ↦ sigma (i + 1)`). -/
def shiftHom (n : ℕ) : BraidGroup n →* BraidGroup (n + 1) :=
  lift (fun i : Fin (n - 1) ↦ sigma ⟨(i : ℕ) + 1, by omega⟩)
    (fun h ↦ sigma_mul_sigma_comm (by simp; omega)) (fun h ↦ sigma_braid (by simp; omega))

/-- Defining equation for `BraidGroup.shiftHom`. -/
theorem shiftHom_def (n : ℕ) : shiftHom n =
    lift (fun i : Fin (n - 1) ↦ sigma ⟨(i : ℕ) + 1, by omega⟩)
      (fun h ↦ sigma_mul_sigma_comm (by simp; omega))
      (fun h ↦ sigma_braid (by simp; omega)) := (rfl)

/-- Action of `shiftHom n` on an elementary braid generator `sigma i`. -/
@[simp, grind =] theorem shiftHom_sigma {n : ℕ} (i : Fin (n - 1)) :
    shiftHom n (sigma i) = sigma ⟨(i : ℕ) + 1, by omega⟩ := by rw [shiftHom_def, lift_sigma]

/-- On `0` strands, `shiftHom 0` sends every braid to `1`. -/
@[simp, grind =] theorem shiftHom_zero_apply (b : BraidGroup 0) : shiftHom 0 b = 1 :=
  eq_one_of_le_one le_rfl _

/-- Natural-number generator image under `shiftHom n`: `sigmaNat n k ↦ sigmaNat (n + 1) (k + 1)`. -/
@[simp, grind =] theorem shiftHom_sigmaNat (n k : ℕ) :
    shiftHom n (sigmaNat n k) = sigmaNat (n + 1) (k + 1) := by
  by_cases hk : k < n - 1
  · rw [sigmaNat_eq_sigma hk, shiftHom_sigma, sigmaNat_eq_sigma (by omega)]
  · rw [sigmaNat_of_le (by omega), map_one, sigmaNat_of_le (by omega)]

/-- Shifting an ascending sweep `ascSweep n i len` shifts its start index by `1`. -/
@[simp, grind =] theorem shiftHom_ascSweep (n i len : ℕ) :
    shiftHom n (ascSweep n i len) = ascSweep (n + 1) (i + 1) len := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [ascSweep_succ, ascSweep_succ, map_mul, ih, shiftHom_sigmaNat]
    exact congrArg (ascSweep (n + 1) (i + 1) len * sigmaNat (n + 1) ·) (by omega)

/-- Shifting a descending sweep `descSweep n i len` shifts its start index by `1`. -/
@[simp, grind =] theorem shiftHom_descSweep (n i len : ℕ) :
    shiftHom n (descSweep n i len) = descSweep (n + 1) (i + 1) len := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [descSweep_succ, descSweep_succ, map_mul, shiftHom_sigmaNat, ih]
    exact congrArg (sigmaNat (n + 1) · * descSweep (n + 1) (i + 1) len) (by omega)

end TauCeti.BraidGroup

namespace CategoryTheory.MonoidalCategory

open CategoryTheory MonoidalCategory BraidedCategory TauCeti

section YangBaxterDefs
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X Y : C}
/-- Left three-factor whiskering `c₁₂ = (α_ X X X).inv ≫ c ▷ X ≫ (α_ X X X).hom`. -/
def ybLeft3 (c : X ⊗ X ⟶ X ⊗ X) : X ⊗ (X ⊗ X) ⟶ X ⊗ (X ⊗ X) :=
  (α_ X X X).inv ≫ c ▷ X ≫ (α_ X X X).hom

/-- Defining equation for `ybLeft3`. -/
theorem ybLeft3_def (c : X ⊗ X ⟶ X ⊗ X) :
    ybLeft3 c = (α_ X X X).inv ≫ c ▷ X ≫ (α_ X X X).hom := (rfl)

/-- Left three-factor whiskering preserves the identity morphism on `X ⊗ X`. -/
@[simp, grind =] theorem ybLeft3_id (X : C) : ybLeft3 (𝟙 (X ⊗ X)) = 𝟙 (X ⊗ (X ⊗ X)) := by
  simp [ybLeft3_def]

/-- Left three-factor whiskering preserves composition of endomorphisms on `X ⊗ X`. -/
@[simp, reassoc, grind =] theorem ybLeft3_comp (c₁ c₂ : X ⊗ X ⟶ X ⊗ X) :
    ybLeft3 (c₁ ≫ c₂) = ybLeft3 c₁ ≫ ybLeft3 c₂ := by simp [ybLeft3_def, comp_whiskerRight]

/-- Right three-factor whiskering `c₂₃ = X ◁ c` on `X ⊗ (X ⊗ X)`. -/
def ybRight3 (c : X ⊗ X ⟶ X ⊗ X) : X ⊗ (X ⊗ X) ⟶ X ⊗ (X ⊗ X) := X ◁ c

/-- Defining equation for `ybRight3`. -/
theorem ybRight3_def (c : X ⊗ X ⟶ X ⊗ X) : ybRight3 c = X ◁ c := (rfl)

/-- Right three-factor whiskering preserves the identity morphism on `X ⊗ X`. -/
@[simp, grind =] theorem ybRight3_id (X : C) : ybRight3 (𝟙 (X ⊗ X)) = 𝟙 (X ⊗ (X ⊗ X)) := by
  simp [ybRight3_def]

/-- Right three-factor whiskering preserves composition of endomorphisms on `X ⊗ X`. -/
@[simp, reassoc, grind =] theorem ybRight3_comp (c₁ c₂ : X ⊗ X ⟶ X ⊗ X) :
    ybRight3 (c₁ ≫ c₂) = ybRight3 c₁ ≫ ybRight3 c₂ := by
  simp [ybRight3_def, MonoidalCategory.whiskerLeft_comp]

/-- Categorical braid (constant Yang–Baxter) equation `c₁₂ ≫ c₂₃ ≫ c₁₂ = c₂₃ ≫ c₁₂ ≫ c₂₃`. -/
def IsYangBaxterEnd (c : X ⊗ X ⟶ X ⊗ X) : Prop :=
  ybLeft3 c ≫ ybRight3 c ≫ ybLeft3 c = ybRight3 c ≫ ybLeft3 c ≫ ybRight3 c

/-- Defining equation for `IsYangBaxterEnd`. -/
theorem isYangBaxterEnd_def (c : X ⊗ X ⟶ X ⊗ X) : IsYangBaxterEnd c =
    (ybLeft3 c ≫ ybRight3 c ≫ ybLeft3 c = ybRight3 c ≫ ybLeft3 c ≫ ybRight3 c) := (rfl)

/-- Unfolding equivalence for `IsYangBaxterEnd`. -/
@[simp, grind =] theorem isYangBaxterEnd_iff (c : X ⊗ X ⟶ X ⊗ X) : IsYangBaxterEnd c ↔
    ybLeft3 c ≫ ybRight3 c ≫ ybLeft3 c = ybRight3 c ≫ ybLeft3 c ≫ ybRight3 c := Iff.rfl

/-- The identity morphism on `X ⊗ X` satisfies `IsYangBaxterEnd`. -/
theorem isYangBaxterEnd_id (X : C) : IsYangBaxterEnd (𝟙 (X ⊗ X)) := by simp

/-- Predicate stating that `c : X ⊗ X ≅ X ⊗ X` is a categorical Yang–Baxter automorphism on `X`. -/
def IsYangBaxterIso (c : X ⊗ X ≅ X ⊗ X) : Prop := IsYangBaxterEnd c.hom

/-- Defining equation for `IsYangBaxterIso`. -/
theorem isYangBaxterIso_def (c : X ⊗ X ≅ X ⊗ X) : IsYangBaxterIso c = IsYangBaxterEnd c.hom := (rfl)

/-- Unfolding characterization of `IsYangBaxterIso` via `IsYangBaxterEnd`. -/
theorem isYangBaxterIso_iff (c : X ⊗ X ≅ X ⊗ X) : IsYangBaxterIso c ↔ IsYangBaxterEnd c.hom :=
  Iff.rfl

/-- The identity isomorphism on `X ⊗ X` is a categorical Yang–Baxter automorphism. -/
@[simp] theorem isYangBaxterIso_refl (X : C) : IsYangBaxterIso (Iso.refl (X ⊗ X)) :=
  isYangBaxterEnd_id X

/-- If `c : X ⊗ X ≅ X ⊗ X` is a Yang–Baxter automorphism, then so is its inverse `c.symm`. -/
theorem IsYangBaxterIso.symm {c : X ⊗ X ≅ X ⊗ X} (hc : IsYangBaxterIso c) :
    IsYangBaxterIso c.symm := by
  rw [isYangBaxterIso_iff, isYangBaxterEnd_iff] at hc ⊢
  let lIso := (α_ X X X).symm ≪≫ whiskerRightIso c X ≪≫ α_ X X X; let rIso := whiskerLeftIso X c
  have heq : (lIso ≪≫ rIso ≪≫ lIso).hom = (rIso ≪≫ lIso ≪≫ rIso).hom := by
    simpa [lIso, rIso, ybLeft3_def, ybRight3_def, Category.assoc] using hc
  simpa [lIso, rIso, ybLeft3_def, ybRight3_def, Category.assoc] using congrArg Iso.inv (Iso.ext heq)

/-- `c.symm` is a Yang–Baxter automorphism if and only if `c` is. -/
@[simp, grind =] theorem isYangBaxterIso_symm_iff (c : X ⊗ X ≅ X ⊗ X) :
    IsYangBaxterIso c.symm ↔ IsYangBaxterIso c := ⟨fun h ↦ h.symm, IsYangBaxterIso.symm⟩

/-- Conjugating `c : X ⊗ X ≅ X ⊗ X` along `e ⊗ᵢ e` (`e : X ≅ Y`) preserves `IsYangBaxterIso`. -/
theorem isYangBaxterIso_congr_iff (e : X ≅ Y) (c : X ⊗ X ≅ X ⊗ X) :
    IsYangBaxterIso ((tensorIso e e).symm ≪≫ c ≪≫ tensorIso e e) ↔ IsYangBaxterIso c := by
  let E : X ⊗ (X ⊗ X) ≅ Y ⊗ (Y ⊗ Y) := tensorIso e (tensorIso e e)
  have hL : ybLeft3 ((tensorIso e e).symm ≪≫ c ≪≫ tensorIso e e).hom =
      E.inv ≫ ybLeft3 c.hom ≫ E.hom := by
    simp only [ybLeft3_def, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, tensorIso_inv, E]
    have hw : ((e.inv ⊗ₘ e.inv) ≫ c.hom ≫ (e.hom ⊗ₘ e.hom)) ▷ Y =
        ((e.inv ⊗ₘ e.inv) ⊗ₘ e.inv) ≫ (c.hom ▷ X) ≫ ((e.hom ⊗ₘ e.hom) ⊗ₘ e.hom) := by
      simp only [← tensorHom_id]; rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
      simp only [e.inv_hom_id, Category.id_comp]
    rw [hw]; simp only [← Category.assoc]; rw [(associator_inv_naturality e.inv e.inv e.inv).symm]
    simp only [Category.assoc, associator_naturality e.hom e.hom e.hom]
  have hR : ybRight3 ((tensorIso e e).symm ≪≫ c ≪≫ tensorIso e e).hom =
      E.inv ≫ ybRight3 c.hom ≫ E.hom := by
    simp only [ybRight3_def, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, tensorIso_inv, E,
      ← id_tensorHom]; rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]; simp [e.inv_hom_id]
  rw [isYangBaxterIso_iff, isYangBaxterIso_iff, isYangBaxterEnd_iff, isYangBaxterEnd_iff, hL, hR]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact ⟨fun h ↦ by simpa [Category.assoc] using congrArg (fun f ↦ E.hom ≫ f ≫ E.inv) h,
    fun h ↦ by rw [reassoc_of% h]⟩

/-- Local crossing automorphism `cᵢ⁽ⁿ⁾ : tensorPow X n ≅ tensorPow X n` (`i : Fin (n - 1)`) on
`tensorPow X n`, acting via `c` on strands `i` and `i + 1`. -/
def tensorPowCrossingIso (c : X ⊗ X ≅ X ⊗ X) :
    ∀ {n : ℕ}, Fin (n - 1) → (tensorPow X n ≅ tensorPow X n)
  | 0, i => i.elim0 | 1, i => i.elim0
  | m + 2, i => Fin.cases ((α_ X X (tensorPow X m)).symm ≪≫ whiskerRightIso c (tensorPow X m) ≪≫
      α_ X X (tensorPow X m))
      (fun j : Fin m ↦ whiskerLeftIso X (tensorPowCrossingIso c (n := m + 1) j)) i

/-- Defining equation for `tensorPowCrossingIso` at `i = 0`. -/
theorem tensorPowCrossingIso_zero (c : X ⊗ X ≅ X ⊗ X) (m : ℕ) :
    tensorPowCrossingIso c (n := m + 2) (0 : Fin (m + 1)) = (α_ X X (tensorPow X m)).symm ≪≫
      whiskerRightIso c (tensorPow X m) ≪≫ α_ X X (tensorPow X m) := (rfl)

/-- Forward morphism of the base local crossing `tensorPowCrossingIso c 0`. -/
@[simp, grind =] theorem tensorPowCrossingIso_zero_hom (c : X ⊗ X ≅ X ⊗ X) (m : ℕ) :
    (tensorPowCrossingIso c (n := m + 2) (0 : Fin (m + 1))).hom =
      (α_ X X (tensorPow X m)).inv ≫ c.hom ▷ tensorPow X m ≫ (α_ X X (tensorPow X m)).hom := by
  simp [tensorPowCrossingIso_zero]

/-- Inverse morphism of the base local crossing `tensorPowCrossingIso c 0`. -/
@[simp, grind =] theorem tensorPowCrossingIso_zero_inv (c : X ⊗ X ≅ X ⊗ X) (m : ℕ) :
    (tensorPowCrossingIso c (n := m + 2) (0 : Fin (m + 1))).inv =
      (α_ X X (tensorPow X m)).inv ≫ c.inv ▷ tensorPow X m ≫ (α_ X X (tensorPow X m)).hom := by
  simp [tensorPowCrossingIso_zero, Category.assoc]

/-- Defining equation for `tensorPowCrossingIso` at `j.succ`. -/
theorem tensorPowCrossingIso_succ (c : X ⊗ X ≅ X ⊗ X) {m : ℕ} (j : Fin m) :
    tensorPowCrossingIso c (n := m + 2) j.succ =
      whiskerLeftIso X (tensorPowCrossingIso c (n := m + 1) j) := (rfl)

/-- Forward morphism of the shifted local crossing `tensorPowCrossingIso c j.succ`. -/
@[simp, grind =] theorem tensorPowCrossingIso_succ_hom (c : X ⊗ X ≅ X ⊗ X) {m : ℕ} (j : Fin m) :
    (tensorPowCrossingIso c (n := m + 2) j.succ).hom =
      X ◁ (tensorPowCrossingIso c (n := m + 1) j).hom := by simp [tensorPowCrossingIso_succ]

/-- Inverse morphism of the shifted local crossing `tensorPowCrossingIso c j.succ`. -/
@[simp, grind =] theorem tensorPowCrossingIso_succ_inv (c : X ⊗ X ≅ X ⊗ X) {m : ℕ} (j : Fin m) :
    (tensorPowCrossingIso c (n := m + 2) j.succ).inv =
      X ◁ (tensorPowCrossingIso c (n := m + 1) j).inv := by simp [tensorPowCrossingIso_succ]

/-- Local crossings of the inverse isomorphism `c.symm` equal the inverse local crossings of `c`. -/
@[simp, grind =] theorem tensorPowCrossingIso_symm (c : X ⊗ X ≅ X ⊗ X) :
    ∀ {n : ℕ} (i : Fin (n - 1)), tensorPowCrossingIso c.symm i = (tensorPowCrossingIso c i).symm
  | 0, i => i.elim0 | 1, i => i.elim0
  | m + 2, i => by
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> ext <;> simp [tensorPowCrossingIso_symm c (n := m + 1)]

/-- Local crossings induced by the identity isomorphism `Iso.refl (X ⊗ X)` are identities. -/
@[simp, grind =] theorem tensorPowCrossingIso_refl (X : C) :
    ∀ {n : ℕ} (i : Fin (n - 1)),
      tensorPowCrossingIso (Iso.refl (X ⊗ X)) i = Iso.refl (tensorPow X n)
  | 0, i => i.elim0 | 1, i => i.elim0
  | m + 2, i => by
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> ext <;> simp [tensorPowCrossingIso_refl X (n := m + 1)]
end YangBaxterDefs

section BraidCoherence
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}
private lemma conj_associator_whiskerRight_comm {A B : C} (c : X ⊗ X ⟶ X ⊗ X) (u : A ⟶ B) :
    ((α_ X X A).inv ≫ c ▷ A ≫ (α_ X X A).hom) ≫ X ◁ (X ◁ u) =
      X ◁ (X ◁ u) ≫ ((α_ X X B).inv ≫ c ▷ B ≫ (α_ X X B).hom) := by
  simp only [Category.assoc, ← associator_naturality_right, whisker_exchange_assoc,
    associator_inv_naturality_right_assoc]

private lemma tensorPowCrossingIso_hom_comm_of_le (c : X ⊗ X ≅ X ⊗ X) :
    ∀ {n : ℕ} {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j →
      (tensorPowCrossingIso c i).hom ≫ (tensorPowCrossingIso c j).hom =
        (tensorPowCrossingIso c j).hom ≫ (tensorPowCrossingIso c i).hom
  | 0, i, _, _ => i.elim0 | 1, i, _, _ => i.elim0
  | m + 2, i, j, hij => by
    refine Fin.cases (fun hj ↦ ?_) (fun i' hj ↦ ?_) i hij
    · rcases m with _ | _ | k
      · exact absurd j.isLt (by simp at hj)
      · exact absurd j.isLt (by simp at hj; omega)
      · refine Fin.cases (fun h0 ↦ absurd h0 (by simp)) (fun j₁ hj₁ ↦ ?_) j hj
        refine Fin.cases (fun h1 ↦ absurd h1 (by simp)) (fun r _ ↦ ?_) j₁ hj₁
        rw [tensorPowCrossingIso_zero_hom (m := k + 2), tensorPowCrossingIso_succ_hom,
          tensorPowCrossingIso_succ_hom]
        exact conj_associator_whiskerRight_comm c.hom (tensorPowCrossingIso c (n := k + 2) r).hom
    · refine Fin.cases (fun h0 ↦ absurd h0 (by simp)) (fun j' hj' ↦ ?_) j hj
      simp only [tensorPowCrossingIso_succ_hom, ← MonoidalCategory.whiskerLeft_comp]
      exact congrArg (X ◁ ·) (tensorPowCrossingIso_hom_comm_of_le c (n := m + 1)
        (by simp only [Fin.val_succ] at hj'; omega))

/-- Distant local crossings (`|i - j| ≥ 2`) on `tensorPow X n` commute unconditionally. -/
theorem tensorPowCrossingIso_hom_comm (c : X ⊗ X ≅ X ⊗ X) {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    (tensorPowCrossingIso c i).hom ≫ (tensorPowCrossingIso c j).hom =
      (tensorPowCrossingIso c j).hom ≫ (tensorPowCrossingIso c i).hom :=
  h.elim (tensorPowCrossingIso_hom_comm_of_le c)
    (fun hji ↦ (tensorPowCrossingIso_hom_comm_of_le c hji).symm)

private lemma tensorPowCrossingIso_zero_one_braid {c : X ⊗ X ≅ X ⊗ X} (hc : IsYangBaxterIso c)
    (k : ℕ) : (tensorPowCrossingIso c (n := k + 3) (0 : Fin (k + 2))).hom ≫
        (tensorPowCrossingIso c (n := k + 3) (1 : Fin (k + 2))).hom ≫
        (tensorPowCrossingIso c (n := k + 3) (0 : Fin (k + 2))).hom =
      (tensorPowCrossingIso c (n := k + 3) (1 : Fin (k + 2))).hom ≫
        (tensorPowCrossingIso c (n := k + 3) (0 : Fin (k + 2))).hom ≫
        (tensorPowCrossingIso c (n := k + 3) (1 : Fin (k + 2))).hom := by
  let Z := tensorPow X k; let e := whiskerLeftIso X (α_ X X Z).symm ≪≫ (α_ X (X ⊗ X) Z).symm
  have hc0 : e.hom ≫ (ybLeft3 c.hom ▷ Z) ≫ e.inv =
      (tensorPowCrossingIso c (n := k + 3) (0 : Fin (k + 2))).hom := by
    rw [tensorPowCrossingIso_zero_hom (m := k + 1)]
    simp only [e, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
      Iso.symm_hom, Iso.symm_inv, ybLeft3_def]; monoidal
  have hc1 : e.hom ≫ (ybRight3 c.hom ▷ Z) ≫ e.inv =
      (tensorPowCrossingIso c (n := k + 3) (1 : Fin (k + 2))).hom := by
    rw [show (1 : Fin (k + 2)) = (0 : Fin (k + 1)).succ from rfl, tensorPowCrossingIso_succ_hom,
      tensorPowCrossingIso_zero_hom]
    simp only [e, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
      Iso.symm_hom, Iso.symm_inv, ybRight3_def]; monoidal
  have hyb : (ybLeft3 c.hom ▷ Z) ≫ (ybRight3 c.hom ▷ Z) ≫ (ybLeft3 c.hom ▷ Z) =
      (ybRight3 c.hom ▷ Z) ≫ (ybLeft3 c.hom ▷ Z) ≫ (ybRight3 c.hom ▷ Z) := by
    simp only [← comp_whiskerRight]; exact congrArg (· ▷ Z) ((isYangBaxterIso_iff c).mp hc)
  rw [← hc0, ← hc1]; simp only [Category.assoc, Iso.inv_hom_id_assoc]; rw [reassoc_of% hyb]

private lemma tensorPowCrossingIso_hom_braid_of_succ {c : X ⊗ X ≅ X ⊗ X} (hc : IsYangBaxterIso c) :
    ∀ {n : ℕ} {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      (tensorPowCrossingIso c i).hom ≫ (tensorPowCrossingIso c j).hom ≫
          (tensorPowCrossingIso c i).hom =
        (tensorPowCrossingIso c j).hom ≫ (tensorPowCrossingIso c i).hom ≫
          (tensorPowCrossingIso c j).hom
  | 0, i, _, _ => i.elim0 | 1, i, _, _ => i.elim0
  | m + 2, i, j, hij => by
    refine Fin.cases (fun hj ↦ ?_) (fun i' hj ↦ ?_) i hij
    · rcases m with _ | k
      · exact absurd j.isLt (by simp at hj)
      · obtain rfl : j = (1 : Fin (k + 2)) := Fin.ext (by simpa using hj.symm)
        exact tensorPowCrossingIso_zero_one_braid hc k
    · refine Fin.cases (fun h0 ↦ absurd h0 (by simp)) (fun j' hj' ↦ ?_) j hj
      simp only [tensorPowCrossingIso_succ_hom, ← MonoidalCategory.whiskerLeft_comp]
      exact congrArg (X ◁ ·) (tensorPowCrossingIso_hom_braid_of_succ hc (n := m + 1)
        (by simp only [Fin.val_succ] at hj'; omega))

/-- Adjacent local crossings (`|i - j| = 1`) satisfy the braid relation when `IsYangBaxterIso c`. -/
theorem tensorPowCrossingIso_hom_braid {c : X ⊗ X ≅ X ⊗ X} (hc : IsYangBaxterIso c) {n : ℕ}
    {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    (tensorPowCrossingIso c i).hom ≫ (tensorPowCrossingIso c j).hom ≫
        (tensorPowCrossingIso c i).hom =
      (tensorPowCrossingIso c j).hom ≫ (tensorPowCrossingIso c i).hom ≫
        (tensorPowCrossingIso c j).hom :=
  h.elim (tensorPowCrossingIso_hom_braid_of_succ hc)
    (fun hji ↦ (tensorPowCrossingIso_hom_braid_of_succ hc hji).symm)

/-- Distant local crossings commute in `Aut (tensorPow X n)`. -/
theorem aut_of_tensorPowCrossingIso_comm (c : X ⊗ X ≅ X ⊗ X) {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    Aut.of (tensorPowCrossingIso c i) * Aut.of (tensorPowCrossingIso c j) =
      Aut.of (tensorPowCrossingIso c j) * Aut.of (tensorPowCrossingIso c i) := by
  ext; exact tensorPowCrossingIso_hom_comm c h.symm

/-- Adjacent local crossings satisfy the braid relation in `Aut (tensorPow X n)`. -/
theorem aut_of_tensorPowCrossingIso_braid {c : X ⊗ X ≅ X ⊗ X} (hc : IsYangBaxterIso c) {n : ℕ}
    {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    Aut.of (tensorPowCrossingIso c i) * Aut.of (tensorPowCrossingIso c j) *
        Aut.of (tensorPowCrossingIso c i) =
      Aut.of (tensorPowCrossingIso c j) * Aut.of (tensorPowCrossingIso c i) *
        Aut.of (tensorPowCrossingIso c j) := by
  ext; simpa only [Aut.mul_asIso, Iso.trans_hom, Category.assoc] using
    tensorPowCrossingIso_hom_braid hc h
end BraidCoherence

section UniversalBraidTower
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X Y : C}
/-- Universal categorical braid-group representation `BraidGroup n →* Aut (tensorPow X n)`
sending `sigma i` to `Aut.of (tensorPowCrossingIso c i)` (`(u * v).asIso.hom = v.hom ≫ u.hom`). -/
def yangBaxterBraidRep (c : X ⊗ X ≅ X ⊗ X) (hc : IsYangBaxterIso c) (n : ℕ) :
    BraidGroup n →* Aut (tensorPow X n) :=
  BraidGroup.lift (fun i ↦ Aut.of (tensorPowCrossingIso c i))
    (fun h ↦ aut_of_tensorPowCrossingIso_comm c h) (fun h ↦ aut_of_tensorPowCrossingIso_braid hc h)

/-- Defining equation for `yangBaxterBraidRep`. -/
theorem yangBaxterBraidRep_def (c : X ⊗ X ≅ X ⊗ X) (hc : IsYangBaxterIso c) (n : ℕ) :
    yangBaxterBraidRep c hc n = BraidGroup.lift (fun i ↦ Aut.of (tensorPowCrossingIso c i))
      (fun h ↦ aut_of_tensorPowCrossingIso_comm c h)
      (fun h ↦ aut_of_tensorPowCrossingIso_braid hc h) := (rfl)

/-- Generator evaluation of `yangBaxterBraidRep c hc n` at `BraidGroup.sigma i`. -/
@[simp, grind =] theorem yangBaxterBraidRep_sigma (c : X ⊗ X ≅ X ⊗ X) (hc : IsYangBaxterIso c)
    {n : ℕ} (i : Fin (n - 1)) :
    yangBaxterBraidRep c hc n (BraidGroup.sigma i) = Aut.of (tensorPowCrossingIso c i) := by
  rw [yangBaxterBraidRep_def, BraidGroup.lift_sigma]

/-- Underlying `.hom` morphism of `yangBaxterBraidRep c hc n (BraidGroup.sigma i)`. -/
@[grind =] theorem yangBaxterBraidRep_sigma_hom (c : X ⊗ X ≅ X ⊗ X) (hc : IsYangBaxterIso c)
    {n : ℕ} (i : Fin (n - 1)) : ((yangBaxterBraidRep c hc n (BraidGroup.sigma i)).asIso).hom =
      (tensorPowCrossingIso c i).hom := by simp

/-- Underlying `.inv` morphism of `yangBaxterBraidRep c hc n (BraidGroup.sigma i)`. -/
@[grind =] theorem yangBaxterBraidRep_sigma_inv (c : X ⊗ X ≅ X ⊗ X) (hc : IsYangBaxterIso c)
    {n : ℕ} (i : Fin (n - 1)) : ((yangBaxterBraidRep c hc n (BraidGroup.sigma i)).asIso).inv =
      (tensorPowCrossingIso c i).inv := by simp

/-- Composition order of `yangBaxterBraidRep c hc n` on products `b₁ * b₂`: functional order
`hom b₂ ≫ hom b₁`. -/
@[reassoc, grind =] theorem yangBaxterBraidRep_mul_hom (c : X ⊗ X ≅ X ⊗ X)
    (hc : IsYangBaxterIso c) {n : ℕ} (b₁ b₂ : BraidGroup n) :
    ((yangBaxterBraidRep c hc n (b₁ * b₂)).asIso).hom =
      ((yangBaxterBraidRep c hc n b₂).asIso).hom ≫
        ((yangBaxterBraidRep c hc n b₁).asIso).hom := by rw [map_mul, Aut.mul_asIso, Iso.trans_hom]

/-- Uniqueness of the universal braid-tower homomorphism on `BraidGroup n`. -/
theorem eq_yangBaxterBraidRep_of_sigma (c : X ⊗ X ≅ X ⊗ X) (hc : IsYangBaxterIso c) {n : ℕ}
    {φ : BraidGroup n →* Aut (tensorPow X n)}
    (hφ : ∀ i : Fin (n - 1), φ (BraidGroup.sigma i) = Aut.of (tensorPowCrossingIso c i)) :
    φ = yangBaxterBraidRep c hc n :=
  BraidGroup.hom_ext fun i ↦ by rw [hφ i, yangBaxterBraidRep_sigma]

/-- Diagrammatic left-to-right braid-tower representation
`BraidGroup n →* (Aut (tensorPow X n))ᵐᵒᵖ`, under which `b₁ * b₂` acts as `hom b₁ ≫ hom b₂`. -/
def yangBaxterDiagramRep (c : X ⊗ X ≅ X ⊗ X) (hc : IsYangBaxterIso c) (n : ℕ) :
    BraidGroup n →* (Aut (tensorPow X n))ᵐᵒᵖ :=
  BraidGroup.lift (fun i ↦ MulOpposite.op (Aut.of (tensorPowCrossingIso c i)))
    (fun h ↦ congrArg MulOpposite.op (aut_of_tensorPowCrossingIso_comm c h.symm)) (fun h ↦ by
      simpa only [← MulOpposite.op_mul, mul_assoc] using
        congrArg MulOpposite.op (aut_of_tensorPowCrossingIso_braid hc h))

/-- Defining equation for `yangBaxterDiagramRep`. -/
theorem yangBaxterDiagramRep_def (c : X ⊗ X ≅ X ⊗ X) (hc : IsYangBaxterIso c) (n : ℕ) :
    yangBaxterDiagramRep c hc n =
      BraidGroup.lift (fun i ↦ MulOpposite.op (Aut.of (tensorPowCrossingIso c i)))
        (fun h ↦ congrArg MulOpposite.op (aut_of_tensorPowCrossingIso_comm c h.symm)) (fun h ↦ by
          simpa only [← MulOpposite.op_mul, mul_assoc] using
            congrArg MulOpposite.op (aut_of_tensorPowCrossingIso_braid hc h)) := (rfl)

/-- Generator evaluation of `yangBaxterDiagramRep c hc n` at `BraidGroup.sigma i`. -/
@[simp, grind =] theorem yangBaxterDiagramRep_sigma (c : X ⊗ X ≅ X ⊗ X) (hc : IsYangBaxterIso c)
    {n : ℕ} (i : Fin (n - 1)) : yangBaxterDiagramRep c hc n (BraidGroup.sigma i) =
      MulOpposite.op (Aut.of (tensorPowCrossingIso c i)) := by
  rw [yangBaxterDiagramRep_def, BraidGroup.lift_sigma]

/-- Composition order of `yangBaxterDiagramRep c hc n` on products `b₁ * b₂`: diagrammatic order
`hom b₁ ≫ hom b₂`. -/
@[reassoc, grind =] theorem yangBaxterDiagramRep_mul_hom (c : X ⊗ X ≅ X ⊗ X)
    (hc : IsYangBaxterIso c) {n : ℕ} (b₁ b₂ : BraidGroup n) :
    (((yangBaxterDiagramRep c hc n (b₁ * b₂)).unop).asIso).hom =
      (((yangBaxterDiagramRep c hc n b₁).unop).asIso).hom ≫
        (((yangBaxterDiagramRep c hc n b₂).unop).asIso).hom := by
  rw [map_mul, MulOpposite.unop_mul, Aut.mul_asIso, Iso.trans_hom]

/-- Inversion compatibility on generators: replacing `c` by `c.symm` inverts each `sigma i`. -/
@[grind =] theorem yangBaxterBraidRep_symm_sigma (c : X ⊗ X ≅ X ⊗ X) (hc : IsYangBaxterIso c)
    {n : ℕ} (i : Fin (n - 1)) : yangBaxterBraidRep c.symm hc.symm n (BraidGroup.sigma i) =
      (yangBaxterBraidRep c hc n (BraidGroup.sigma i))⁻¹ := by ext; simp

/-- Global duality relating `yangBaxterBraidRep c.symm` and `yangBaxterDiagramRep c`. -/
theorem yangBaxterBraidRep_symm_eq_diagramRep_inv (c : X ⊗ X ≅ X ⊗ X) (hc : IsYangBaxterIso c)
    (n : ℕ) (b : BraidGroup n) :
    yangBaxterBraidRep c.symm hc.symm n b = ((yangBaxterDiagramRep c hc n b).unop)⁻¹ := by
  let invOpHom : (Aut (tensorPow X n))ᵐᵒᵖ →* Aut (tensorPow X n) :=
    { toFun := fun u ↦ (u.unop)⁻¹, map_one' := by simp
      map_mul' := fun _ _ ↦ by simp [mul_inv_rev] }
  exact DFunLike.congr_fun (BraidGroup.hom_ext fun i ↦ by ext; simp [invOpHom] :
    yangBaxterBraidRep c.symm hc.symm n = invOpHom.comp (yangBaxterDiagramRep c hc n)) b

/-- Left-whiskered shift compatibility along `BraidGroup.shiftHom n`. -/
@[grind =] theorem yangBaxterBraidRep_shiftHom (c : X ⊗ X ≅ X ⊗ X) (hc : IsYangBaxterIso c)
    (n : ℕ) (b : BraidGroup n) : yangBaxterBraidRep c hc (n + 1) (BraidGroup.shiftHom n b) =
      Aut.of (whiskerLeftIso X (yangBaxterBraidRep c hc n b).asIso) := by
  let leftAutHom : Aut (tensorPow X n) →* Aut (tensorPow X (n + 1)) :=
    { toFun := fun u ↦ Aut.of (whiskerLeftIso X u.asIso)
      map_one' := by ext; exact MonoidalCategory.whiskerLeft_id X (tensorPow X n)
      map_mul' := fun _ _ ↦ by ext; exact MonoidalCategory.whiskerLeft_comp X _ _ }
  have h : (yangBaxterBraidRep c hc (n + 1)).comp (BraidGroup.shiftHom n) =
      leftAutHom.comp (yangBaxterBraidRep c hc n) := by
    rcases n with _ | _ | k
    · exact BraidGroup.hom_ext fun i ↦ i.elim0
    · exact BraidGroup.hom_ext fun i ↦ i.elim0
    · refine BraidGroup.hom_ext fun i ↦ ?_; ext
      change ((yangBaxterBraidRep c hc (k + 3))
          (BraidGroup.shiftHom (k + 2) (BraidGroup.sigma i))).asIso.hom =
        X ◁ ((yangBaxterBraidRep c hc (k + 2)) (BraidGroup.sigma i)).asIso.hom
      rw [BraidGroup.shiftHom_sigma (n := k + 2), yangBaxterBraidRep_sigma_hom,
        yangBaxterBraidRep_sigma_hom]; exact tensorPowCrossingIso_succ_hom c i
  exact DFunLike.congr_fun h b

/-- Morphism-level left-whiskered shift compatibility along `BraidGroup.shiftHom n`. -/
@[grind =] theorem yangBaxterBraidRep_shiftHom_hom (c : X ⊗ X ≅ X ⊗ X)
    (hc : IsYangBaxterIso c) (n : ℕ) (b : BraidGroup n) :
    ((yangBaxterBraidRep c hc (n + 1) (BraidGroup.shiftHom n b)).asIso).hom =
      X ◁ ((yangBaxterBraidRep c hc n b).asIso).hom := by rw [yangBaxterBraidRep_shiftHom]; rfl

/-- Morphism-level left-whiskered shift compatibility for `yangBaxterDiagramRep` along
`BraidGroup.shiftHom n`. -/
@[grind =] theorem yangBaxterDiagramRep_shiftHom_hom (c : X ⊗ X ≅ X ⊗ X)
    (hc : IsYangBaxterIso c) (n : ℕ) (b : BraidGroup n) :
    (((yangBaxterDiagramRep c hc (n + 1) (BraidGroup.shiftHom n b)).unop).asIso).hom =
      X ◁ (((yangBaxterDiagramRep c hc n b).unop).asIso).hom := by
  have h1 := congrArg (fun u : Aut (tensorPow X (n + 1)) ↦ (u⁻¹).asIso.hom)
    (yangBaxterBraidRep_symm_eq_diagramRep_inv c hc (n + 1) (BraidGroup.shiftHom n b))
  have h2 := congrArg (fun u : Aut (tensorPow X n) ↦ X ◁ (u⁻¹).asIso.hom)
    (yangBaxterBraidRep_symm_eq_diagramRep_inv c hc n b)
  simp only [inv_inv, Aut.inv_asIso, Iso.symm_hom] at h1 h2
  have hs : (yangBaxterBraidRep c.symm hc.symm (n + 1) (BraidGroup.shiftHom n b)).asIso.inv =
      X ◁ (yangBaxterBraidRep c.symm hc.symm n b).asIso.inv := by
    rw [yangBaxterBraidRep_shiftHom]; rfl
  exact h1.symm.trans (hs.trans h2)

private lemma tensorPowCrossingIso_castSucc_succIso (c : X ⊗ X ≅ X ⊗ X) :
    ∀ {n : ℕ} (i : Fin (n - 1)), (tensorPowCrossingIso c i).hom ▷ X ≫ (tensorPowSuccIso X n).hom =
      (tensorPowSuccIso X n).hom ≫ (tensorPowCrossingIso c (n := n + 1) ⟨(i : ℕ), by omega⟩).hom
  | 0, i => i.elim0 | 1, i => i.elim0
  | m + 2, i => by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [show (⟨((0 : Fin (m + 1)) : ℕ), by omega⟩ : Fin (m + 2)) = (0 : Fin (m + 2)) from rfl,
        tensorPowCrossingIso_zero_hom (m := m), tensorPowCrossingIso_zero_hom (m := m + 1)]
      have hcoh : ((α_ X X (tensorPow X m)).inv ≫ c.hom ▷ tensorPow X m ≫
            (α_ X X (tensorPow X m)).hom) ▷ X ≫
          (α_ X (tensorPow X (m + 1)) X).hom ≫ X ◁ (α_ X (tensorPow X m) X).hom =
        (α_ X (tensorPow X (m + 1)) X).hom ≫ X ◁ (α_ X (tensorPow X m) X).hom ≫
          ((α_ X X (tensorPow X m ⊗ X)).inv ≫ c.hom ▷ (tensorPow X m ⊗ X) ≫
            (α_ X X (tensorPow X m ⊗ X)).hom) := by
        change ((α_ X X (tensorPow X m)).inv ≫ c.hom ▷ tensorPow X m ≫
            (α_ X X (tensorPow X m)).hom) ▷ X ≫
          (α_ X (X ⊗ tensorPow X m) X).hom ≫ X ◁ (α_ X (tensorPow X m) X).hom = _; monoidal
      have hcomm := conj_associator_whiskerRight_comm c.hom (tensorPowSuccIso X m).hom
      simp only [Category.assoc] at hcomm
      rw [tensorPowSuccIso_succ_hom X (m + 1), tensorPowSuccIso_succ_hom X m,
        MonoidalCategory.whiskerLeft_comp, reassoc_of% hcoh, hcomm]; simp only [Category.assoc]
    · rw [show (⟨(j.succ : ℕ), by omega⟩ : Fin (m + 2)) = (⟨(j : ℕ), by omega⟩ : Fin (m + 1)).succ
          from rfl, tensorPowCrossingIso_succ_hom, tensorPowCrossingIso_succ_hom,
        tensorPowSuccIso_succ_hom X (m + 1)]
      have hassoc : (X ◁ (tensorPowCrossingIso c (n := m + 1) j).hom) ▷ X ≫
          (α_ X (tensorPow X (m + 1)) X).hom = (α_ X (tensorPow X (m + 1)) X).hom ≫
            X ◁ ((tensorPowCrossingIso c (n := m + 1) j).hom ▷ X) := by monoidal
      rw [reassoc_of% hassoc, ← MonoidalCategory.whiskerLeft_comp,
        tensorPowCrossingIso_castSucc_succIso c (n := m + 1) j,
        MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- Right-strand inclusion compatibility along `BraidGroup.castSuccHom n` via `tensorPowSuccIso`. -/
@[reassoc] theorem yangBaxterBraidRep_castSuccHom_hom (c : X ⊗ X ≅ X ⊗ X) (hc : IsYangBaxterIso c)
    (n : ℕ) (b : BraidGroup n) :
    ((yangBaxterBraidRep c hc n b).asIso).hom ▷ X ≫ (tensorPowSuccIso X n).hom =
      (tensorPowSuccIso X n).hom ≫
        ((yangBaxterBraidRep c hc (n + 1) (BraidGroup.castSuccHom n b)).asIso).hom := by
  let whiskerRightAut : Aut (tensorPow X n) →* Aut (tensorPow X n ⊗ X) :=
    { toFun := fun u ↦ Aut.of (whiskerRightIso u.asIso X)
      map_one' := by ext; exact id_whiskerRight (tensorPow X n) X
      map_mul' := fun _ _ ↦ by ext; exact comp_whiskerRight _ _ X }
  let rightAutHom := (Aut.autMulEquivOfIso (tensorPowSuccIso X n)).toMonoidHom.comp whiskerRightAut
  have hhom : (yangBaxterBraidRep c hc (n + 1)).comp (BraidGroup.castSuccHom n) =
      rightAutHom.comp (yangBaxterBraidRep c hc n) := BraidGroup.hom_ext fun i ↦ by
    ext; rw [MonoidHom.comp_apply, MonoidHom.comp_apply, BraidGroup.castSuccHom_sigma,
      yangBaxterBraidRep_sigma, yangBaxterBraidRep_sigma]
    exact (Iso.eq_inv_comp (tensorPowSuccIso X n)).mpr
      (tensorPowCrossingIso_castSucc_succIso c i).symm
  have hb := congrArg (fun u : Aut (tensorPow X (n + 1)) ↦ u.asIso.hom) (DFunLike.congr_fun hhom b)
  change ((yangBaxterBraidRep c hc (n + 1) (BraidGroup.castSuccHom n b)).asIso).hom =
    (tensorPowSuccIso X n).inv ≫ ((yangBaxterBraidRep c hc n b).asIso).hom ▷ X ≫
      (tensorPowSuccIso X n).hom at hb; rw [hb, Iso.hom_inv_id_assoc]

/-- Specialization of `yangBaxterBraidRep_castSuccHom_hom` to `TauCeti.BraidGroup.strandIncl`. -/
@[reassoc] theorem yangBaxterBraidRep_strandIncl_hom (c : X ⊗ X ≅ X ⊗ X) (hc : IsYangBaxterIso c)
    (m : ℕ) (b : BraidGroup (m + 1)) :
    ((yangBaxterBraidRep c hc (m + 1) b).asIso).hom ▷ X ≫ (tensorPowSuccIso X (m + 1)).hom =
      (tensorPowSuccIso X (m + 1)).hom ≫
        ((yangBaxterBraidRep c hc (m + 2) (BraidGroup.strandIncl b)).asIso).hom := by
  rw [← BraidGroup.castSuccHom_succ, yangBaxterBraidRep_castSuccHom_hom]

private lemma tensorPowCrossingIso_hom_naturality {c : X ⊗ X ≅ X ⊗ X} {d : Y ⊗ Y ≅ Y ⊗ Y}
    {f : X ⟶ Y} (hf : c.hom ≫ (f ⊗ₘ f) = (f ⊗ₘ f) ≫ d.hom) : ∀ {n : ℕ} (i : Fin (n - 1)),
      (tensorPowCrossingIso c i).hom ≫ tensorPowMap f n =
        tensorPowMap f n ≫ (tensorPowCrossingIso d i).hom
  | 0, i => i.elim0 | 1, i => i.elim0
  | m + 2, i => by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [tensorPowCrossingIso_zero_hom (m := m), tensorPowCrossingIso_zero_hom (m := m),
        tensorPowMap_succ, tensorPowMap_succ]
      have h2 : c.hom ▷ tensorPow X m ≫ ((f ⊗ₘ f) ⊗ₘ tensorPowMap f m) =
          ((f ⊗ₘ f) ⊗ₘ tensorPowMap f m) ≫ d.hom ▷ tensorPow Y m := by
        simp only [← tensorHom_id]; rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hf,
          Category.id_comp, Category.comp_id]
      rw [Category.assoc, Category.assoc, (associator_naturality f f (tensorPowMap f m)).symm,
        reassoc_of% h2, ← associator_inv_naturality_assoc]
    · rw [tensorPowCrossingIso_succ_hom, tensorPowCrossingIso_succ_hom, tensorPowMap_succ]
      simp only [← id_tensorHom]; rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        Category.id_comp, Category.comp_id, tensorPowCrossingIso_hom_naturality hf (n := m + 1) j]

/-- Intertwiner naturality of `yangBaxterBraidRep` along `f : X ⟶ Y` via `tensorPowMap f n`. -/
@[reassoc] theorem yangBaxterBraidRep_hom_naturality {c : X ⊗ X ≅ X ⊗ X} {d : Y ⊗ Y ≅ Y ⊗ Y}
    (hc : IsYangBaxterIso c) (hd : IsYangBaxterIso d) {f : X ⟶ Y}
    (hf : c.hom ≫ (f ⊗ₘ f) = (f ⊗ₘ f) ≫ d.hom) (n : ℕ) (b : BraidGroup n) :
    ((yangBaxterBraidRep c hc n b).asIso).hom ≫ tensorPowMap f n =
      tensorPowMap f n ≫ ((yangBaxterBraidRep d hd n b).asIso).hom := by
  induction b using BraidGroup.sigma_induction_on with
  | sigma i => simpa using tensorPowCrossingIso_hom_naturality hf i
  | one => rw [map_one]; simp
  | mul b₁ b₂ hb₁ hb₂ =>
    rw [yangBaxterBraidRep_mul_hom, yangBaxterBraidRep_mul_hom, Category.assoc, hb₁,
      reassoc_of% hb₂]
  | inv b hb =>
    have hcinv : ((yangBaxterBraidRep c hc n b⁻¹).asIso).hom =
        ((yangBaxterBraidRep c hc n b).asIso).inv := by rw [map_inv]; rfl
    have hdinv : ((yangBaxterBraidRep d hd n b⁻¹).asIso).hom =
        ((yangBaxterBraidRep d hd n b).asIso).inv := by rw [map_inv]; rfl
    rw [hcinv, hdinv, Iso.inv_comp_eq, ← Category.assoc, hb, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
end UniversalBraidTower

section InvolutiveFactorization
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}
private lemma tensorPowCrossingIso_hom_sq_eq_id {c : X ⊗ X ≅ X ⊗ X}
    (hinv : c.hom ≫ c.hom = 𝟙 (X ⊗ X)) : ∀ {n : ℕ} (i : Fin (n - 1)),
      (tensorPowCrossingIso c i).hom ≫ (tensorPowCrossingIso c i).hom = 𝟙 (tensorPow X n)
  | 0, i => i.elim0 | 1, i => i.elim0
  | m + 2, i => by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [tensorPowCrossingIso_zero_hom (m := m)]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, hinv,
        id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
    · simp only [tensorPowCrossingIso_succ_hom, ← MonoidalCategory.whiskerLeft_comp,
        tensorPowCrossingIso_hom_sq_eq_id hinv (n := m + 1) j, MonoidalCategory.whiskerLeft_id]

/-- Coxeter liftability of involutive Yang–Baxter crossings along `CoxeterMatrix.A (n - 1)`. -/
theorem isLiftable_aut_tensorPowCrossingIso {c : X ⊗ X ≅ X ⊗ X} (hc : IsYangBaxterIso c)
    (hinv : c.hom ≫ c.hom = 𝟙 (X ⊗ X)) (n : ℕ) :
    (CoxeterMatrix.A (n - 1)).IsLiftable
      (fun i : Fin (n - 1) ↦ Aut.of (tensorPowCrossingIso c i)) := by
  have hsq (i : Fin (n - 1)) :
      Aut.of (tensorPowCrossingIso c i) * Aut.of (tensorPowCrossingIso c i) = 1 := by
    ext; exact tensorPowCrossingIso_hom_sq_eq_id hinv i
  intro i j; rcases eq_or_ne i j with rfl | hij
  · simp [hsq i]
  have hv : (i : ℕ) ≠ j := fun hv ↦ hij (Fin.ext hv)
  by_cases hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
  · rw [coxeterMatrixA_eq_three hadj]
    let u := Aut.of (tensorPowCrossingIso c i); let v := Aut.of (tensorPowCrossingIso c j)
    calc (u * v) ^ 3 = (u * v * u) * (v * u * v) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = (u * v * u) * (u * v * u) := by rw [aut_of_tensorPowCrossingIso_braid hc hadj]
      _ = u * (v * (u * u) * v) * u := by simp only [mul_assoc]
      _ = 1 := by rw [hsq i, mul_one, hsq j, mul_one, hsq i]
  · have h2 : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i := by omega
    have hcm := aut_of_tensorPowCrossingIso_comm c h2.symm
    set u := Aut.of (tensorPowCrossingIso c i); set v := Aut.of (tensorPowCrossingIso c j)
    rw [coxeterMatrixA_eq_two h2, sq]
    calc u * v * (u * v) = u * (v * u) * v := by simp only [mul_assoc]
      _ = (u * u) * (v * v) := by rw [hcm]; simp only [mul_assoc]
      _ = 1 := by rw [hsq i, hsq j, mul_one]

/-- Symmetric-group representation `Equiv.Perm (Fin n) →* Aut (tensorPow X n)` induced by an
involutive Yang–Baxter automorphism `c` (`c.hom ≫ c.hom = 𝟙 (X ⊗ X)`). -/
noncomputable def involutiveTensorPowPermRep (c : X ⊗ X ≅ X ⊗ X) (hc : IsYangBaxterIso c)
    (hinv : c.hom ≫ c.hom = 𝟙 (X ⊗ X)) (n : ℕ) : Equiv.Perm (Fin n) →* Aut (tensorPow X n) :=
  (permCoxeterSystem n).lift
    ⟨fun i ↦ Aut.of (tensorPowCrossingIso c i), isLiftable_aut_tensorPowCrossingIso hc hinv n⟩

/-- Defining equation for `involutiveTensorPowPermRep`. -/
theorem involutiveTensorPowPermRep_def (c : X ⊗ X ≅ X ⊗ X) (hc : IsYangBaxterIso c)
    (hinv : c.hom ≫ c.hom = 𝟙 (X ⊗ X)) (n : ℕ) : involutiveTensorPowPermRep c hc hinv n =
      (permCoxeterSystem n).lift ⟨fun i ↦ Aut.of (tensorPowCrossingIso c i),
        isLiftable_aut_tensorPowCrossingIso hc hinv n⟩ := (rfl)

/-- Action of `involutiveTensorPowPermRep` on an adjacent transposition
`BraidGroup.transposition i`. -/
@[simp, grind =] theorem involutiveTensorPowPermRep_transposition (c : X ⊗ X ≅ X ⊗ X)
    (hc : IsYangBaxterIso c) (hinv : c.hom ≫ c.hom = 𝟙 (X ⊗ X)) {n : ℕ} (i : Fin (n - 1)) :
    involutiveTensorPowPermRep c hc hinv n (BraidGroup.transposition i) =
      Aut.of (tensorPowCrossingIso c i) := by
  rw [involutiveTensorPowPermRep_def, ← permCoxeterSystem_simple]
  exact CoxeterSystem.lift_apply_simple _ _ i

/-- For involutive `c`, `yangBaxterBraidRep c hc n` factors through `BraidGroup.permHom n`. -/
@[simp, grind =] theorem involutiveTensorPowPermRep_comp_permHom (c : X ⊗ X ≅ X ⊗ X)
    (hc : IsYangBaxterIso c) (hinv : c.hom ≫ c.hom = 𝟙 (X ⊗ X)) (n : ℕ) :
    (involutiveTensorPowPermRep c hc hinv n).comp (BraidGroup.permHom n) =
      yangBaxterBraidRep c hc n := BraidGroup.hom_ext fun i ↦ by simp

/-- Pointwise factorization of `yangBaxterBraidRep` through `BraidGroup.permHom n` for involutive
`c`. -/
@[simp, grind =] theorem involutiveTensorPowPermRep_permHom_apply (c : X ⊗ X ≅ X ⊗ X)
    (hc : IsYangBaxterIso c) (hinv : c.hom ≫ c.hom = 𝟙 (X ⊗ X)) {n : ℕ} (b : BraidGroup n) :
    involutiveTensorPowPermRep c hc hinv n (BraidGroup.permHom n b) = yangBaxterBraidRep c hc n b :=
  DFunLike.congr_fun (involutiveTensorPowPermRep_comp_permHom c hc hinv n) b

/-- Uniqueness of the symmetric-group factorization of `yangBaxterBraidRep` along `permHom n`. -/
theorem eq_involutiveTensorPowPermRep_of_comp_permHom (c : X ⊗ X ≅ X ⊗ X) (hc : IsYangBaxterIso c)
    (hinv : c.hom ≫ c.hom = 𝟙 (X ⊗ X)) {n : ℕ} (ψ : Equiv.Perm (Fin n) →* Aut (tensorPow X n)) :
    ψ.comp (BraidGroup.permHom n) = yangBaxterBraidRep c hc n ↔
      ψ = involutiveTensorPowPermRep c hc hinv n := by
  refine ⟨fun hψ ↦ ?_, fun hψ ↦ by rw [hψ, involutiveTensorPowPermRep_comp_permHom]⟩
  ext σ; obtain ⟨b, rfl⟩ := BraidGroup.permHom_surjective n σ
  simpa only [MonoidHom.comp_apply, ← involutiveTensorPowPermRep_permHom_apply c hc hinv b]
    using congrArg (fun u : Aut (tensorPow X n) ↦ u.asIso.hom) (DFunLike.congr_fun hψ b)

/-- Every pure braid acts trivially under `yangBaxterBraidRep` when `c` is involutive. -/
theorem pureSubgroup_le_ker_yangBaxterBraidRep_of_involutive (c : X ⊗ X ≅ X ⊗ X)
    (hc : IsYangBaxterIso c) (hinv : c.hom ≫ c.hom = 𝟙 (X ⊗ X)) (n : ℕ) :
    BraidGroup.pureSubgroup n ≤ (yangBaxterBraidRep c hc n).ker := fun b hb ↦ by
  rw [MonoidHom.mem_ker, ← involutiveTensorPowPermRep_permHom_apply c hc hinv b,
    BraidGroup.mem_pureSubgroup.mp hb, map_one]
end InvolutiveFactorization

section BraidedJoyalStreet
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
/-- In any braided monoidal category, the self-braiding `β_ X X` is a Yang–Baxter automorphism. -/
theorem isYangBaxterIso_braiding (X : C) : IsYangBaxterIso (β_ X X) := by
  rw [isYangBaxterIso_iff, isYangBaxterEnd_iff, ybLeft3_def, ybRight3_def]
  simpa only [Category.assoc] using yang_baxter X X X

/-- Canonical Joyal–Street representation `BraidGroup n →* Aut (tensorPow X n)`. -/
def braidedTensorPowRep (X : C) (n : ℕ) : BraidGroup n →* Aut (tensorPow X n) :=
  yangBaxterBraidRep (β_ X X) (isYangBaxterIso_braiding X) n

/-- Defining equation for `braidedTensorPowRep`. -/
theorem braidedTensorPowRep_def (X : C) (n : ℕ) :
    braidedTensorPowRep X n = yangBaxterBraidRep (β_ X X) (isYangBaxterIso_braiding X) n := (rfl)

/-- Generator evaluation of `braidedTensorPowRep X n` at `BraidGroup.sigma i`. -/
@[simp, grind =] theorem braidedTensorPowRep_sigma (X : C) {n : ℕ} (i : Fin (n - 1)) :
    braidedTensorPowRep X n (BraidGroup.sigma i) = Aut.of (tensorPowCrossingIso (β_ X X) i) := by
  rw [braidedTensorPowRep_def, yangBaxterBraidRep_sigma]

/-- Naturality of `braidedTensorPowRep` along any morphism `f : X ⟶ Y` in a braided category. -/
@[reassoc] theorem braidedTensorPowRep_hom_naturality {X Y : C} (f : X ⟶ Y) (n : ℕ)
    (b : BraidGroup n) : ((braidedTensorPowRep X n b).asIso).hom ≫ tensorPowMap f n =
      tensorPowMap f n ≫ ((braidedTensorPowRep Y n b).asIso).hom :=
  yangBaxterBraidRep_hom_naturality (isYangBaxterIso_braiding X) (isYangBaxterIso_braiding Y)
    (braiding_naturality f f).symm n b

/-- Diagrammatic Joyal–Street representation `BraidGroup n →* (Aut (tensorPow X n))ᵐᵒᵖ`. -/
def braidedTensorPowDiagramRep (X : C) (n : ℕ) : BraidGroup n →* (Aut (tensorPow X n))ᵐᵒᵖ :=
  yangBaxterDiagramRep (β_ X X) (isYangBaxterIso_braiding X) n

/-- Defining equation for `braidedTensorPowDiagramRep`. -/
theorem braidedTensorPowDiagramRep_def (X : C) (n : ℕ) : braidedTensorPowDiagramRep X n =
    yangBaxterDiagramRep (β_ X X) (isYangBaxterIso_braiding X) n := (rfl)

/-- Generator evaluation of `braidedTensorPowDiagramRep X n` at `BraidGroup.sigma i`. -/
@[simp, grind =] theorem braidedTensorPowDiagramRep_sigma (X : C) {n : ℕ} (i : Fin (n - 1)) :
    braidedTensorPowDiagramRep X n (BraidGroup.sigma i) =
      MulOpposite.op (Aut.of (tensorPowCrossingIso (β_ X X) i)) := by
  rw [braidedTensorPowDiagramRep_def, yangBaxterDiagramRep_sigma]

/-- Under diagrammatic left-to-right composition, `torusBraid (n + 1)` acts on `tensorPow X (n + 1)`
as the braided cyclic shift `TauCeti.tensorPowShiftIso X n`. -/
theorem braidedTensorPowDiagramRep_torusBraid (X : C) (n : ℕ) :
    braidedTensorPowDiagramRep X (n + 1) (BraidGroup.torusBraid (n + 1)) =
      MulOpposite.op (Aut.of (tensorPowShiftIso X n)) := by
  induction n with
  | zero => rw [BraidGroup.torusBraid_one, map_one, tensorPowShiftIso_zero]; rfl
  | succ m ih =>
    have htorus : BraidGroup.torusBraid (m + 2) = BraidGroup.sigma (0 : Fin (m + 1)) *
        BraidGroup.shiftHom (m + 1) (BraidGroup.torusBraid (m + 1)) := by
      have h1 : BraidGroup.torusBraid (m + 2) = BraidGroup.ascSweep (m + 2) 0 (1 + m) := by
        rw [BraidGroup.torusBraid_def]
        exact congrArg (BraidGroup.ascSweep (m + 2) 0) (Nat.add_comm m 1)
      rw [h1, BraidGroup.torusBraid_def (m + 1), BraidGroup.ascSweep_add (m + 2) 0 1 m,
        BraidGroup.ascSweep_one, BraidGroup.sigmaNat_eq_sigma (by omega),
        BraidGroup.shiftHom_ascSweep]; rfl
    apply MulOpposite.unop_injective; ext
    rw [braidedTensorPowDiagramRep_def, htorus, yangBaxterDiagramRep_mul_hom,
      yangBaxterDiagramRep_sigma, MulOpposite.unop_op, yangBaxterDiagramRep_shiftHom_hom,
      ← braidedTensorPowDiagramRep_def, ih, MulOpposite.unop_op]
    change (tensorPowCrossingIso (β_ X X) (n := m + 2) (0 : Fin (m + 1))).hom ≫
        X ◁ (tensorPowShiftIso X m).hom = (tensorPowShiftIso X (m + 1)).hom
    rw [tensorPowCrossingIso_zero_hom, tensorPowShiftIso_succ_hom]; simp only [Category.assoc]

/-- Explicit `.hom` formula identifying `torusBraid (n + 1)` with `(tensorPowShiftIso X n).hom`. -/
theorem braidedTensorPowDiagramRep_torusBraid_hom (X : C) (n : ℕ) :
    (((braidedTensorPowDiagramRep X (n + 1) (BraidGroup.torusBraid (n + 1))).unop).asIso).hom =
      (tensorPowShiftIso X n).hom := by rw [braidedTensorPowDiagramRep_torusBraid]; rfl

/-- Under functional `Aut` multiplication, `descSweep (n + 1) 0 n` acts on `tensorPow X (n + 1)` as
`Aut.of (tensorPowShiftIso X n)`. -/
theorem braidedTensorPowRep_descSweep (X : C) (n : ℕ) :
    braidedTensorPowRep X (n + 1) (BraidGroup.descSweep (n + 1) 0 n) =
      Aut.of (tensorPowShiftIso X n) := by
  induction n with
  | zero => rw [BraidGroup.descSweep_zero, map_one, tensorPowShiftIso_zero]; rfl
  | succ m ih =>
    have hdesc : BraidGroup.descSweep (m + 2) 0 (m + 1) =
        BraidGroup.shiftHom (m + 1) (BraidGroup.descSweep (m + 1) 0 m) *
          BraidGroup.sigma (0 : Fin (m + 1)) := by
      calc BraidGroup.descSweep (m + 2) 0 (m + 1) = BraidGroup.descSweep (m + 2) 0 (1 + m) :=
            congrArg (BraidGroup.descSweep (m + 2) 0) (Nat.add_comm m 1)
        _ = BraidGroup.shiftHom (m + 1) (BraidGroup.descSweep (m + 1) 0 m) *
              BraidGroup.sigma (0 : Fin (m + 1)) := by
          rw [BraidGroup.descSweep_add (m + 2) 0 1 m, BraidGroup.descSweep_one,
            BraidGroup.sigmaNat_eq_sigma (by omega), BraidGroup.shiftHom_descSweep]; rfl
    ext; rw [braidedTensorPowRep_def, hdesc, yangBaxterBraidRep_mul_hom,
      yangBaxterBraidRep_sigma_hom, tensorPowCrossingIso_zero_hom, yangBaxterBraidRep_shiftHom_hom,
      ← braidedTensorPowRep_def, ih]
    change ((α_ X X (tensorPow X m)).inv ≫ (β_ X X).hom ▷ tensorPow X m ≫
        (α_ X X (tensorPow X m)).hom) ≫ X ◁ (tensorPowShiftIso X m).hom =
      (tensorPowShiftIso X (m + 1)).hom
    rw [tensorPowShiftIso_succ_hom, Category.assoc, Category.assoc]

/-- Explicit `.hom` formula for `descSweep (n + 1) 0 n` as `(tensorPowShiftIso X n).hom`. -/
theorem braidedTensorPowRep_descSweep_hom (X : C) (n : ℕ) :
    ((braidedTensorPowRep X (n + 1) (BraidGroup.descSweep (n + 1) 0 n)).asIso).hom =
      (tensorPowShiftIso X n).hom := by rw [braidedTensorPowRep_descSweep]

/-- Direct `Aut`-level formula for `torusBraid (n + 1)` under `yangBaxterBraidRep (β_ X X).symm`. -/
theorem yangBaxterBraidRep_braiding_symm_torusBraid (X : C) (n : ℕ) :
    yangBaxterBraidRep (β_ X X).symm (isYangBaxterIso_braiding X).symm (n + 1)
        (BraidGroup.torusBraid (n + 1)) = (Aut.of (tensorPowShiftIso X n))⁻¹ := by
  rw [yangBaxterBraidRep_symm_eq_diagramRep_inv (β_ X X) (isYangBaxterIso_braiding X),
    ← braidedTensorPowDiagramRep_def, braidedTensorPowDiagramRep_torusBraid, MulOpposite.unop_op]
end BraidedJoyalStreet

section SymmetricSpecialization
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
/-- Canonical symmetric-group action `Equiv.Perm (Fin n) →* Aut (tensorPow X n)` in a symmetric
monoidal category. -/
noncomputable def symmetricTensorPowPermRep (X : C) (n : ℕ) :
    Equiv.Perm (Fin n) →* Aut (tensorPow X n) :=
  involutiveTensorPowPermRep (β_ X X) (isYangBaxterIso_braiding X)
    (SymmetricCategory.symmetry X X) n

/-- Defining equation for `symmetricTensorPowPermRep`. -/
theorem symmetricTensorPowPermRep_def (X : C) (n : ℕ) :
    symmetricTensorPowPermRep X n = involutiveTensorPowPermRep (β_ X X)
      (isYangBaxterIso_braiding X) (SymmetricCategory.symmetry X X) n := (rfl)

/-- Action of `symmetricTensorPowPermRep` on an adjacent transposition
`BraidGroup.transposition i`. -/
@[simp, grind =] theorem symmetricTensorPowPermRep_transposition (X : C) {n : ℕ}
    (i : Fin (n - 1)) : symmetricTensorPowPermRep X n (BraidGroup.transposition i) =
      Aut.of (tensorPowCrossingIso (β_ X X) i) := by
  rw [symmetricTensorPowPermRep_def, involutiveTensorPowPermRep_transposition]

/-- Factorization of `braidedTensorPowRep X n` through `BraidGroup.permHom n` in a symmetric
monoidal category. -/
@[simp, grind =] theorem symmetricTensorPowPermRep_comp_permHom (X : C) (n : ℕ) :
    (symmetricTensorPowPermRep X n).comp (BraidGroup.permHom n) = braidedTensorPowRep X n := by
  rw [symmetricTensorPowPermRep_def, braidedTensorPowRep_def,
    involutiveTensorPowPermRep_comp_permHom]

/-- Uniqueness of the symmetric-group factorization of `braidedTensorPowRep` along `permHom n`. -/
theorem eq_symmetricTensorPowPermRep_of_comp_permHom (X : C) {n : ℕ}
    (ψ : Equiv.Perm (Fin n) →* Aut (tensorPow X n)) :
    ψ.comp (BraidGroup.permHom n) = braidedTensorPowRep X n ↔
      ψ = symmetricTensorPowPermRep X n := by
  rw [symmetricTensorPowPermRep_def, braidedTensorPowRep_def,
    eq_involutiveTensorPowPermRep_of_comp_permHom]

/-- In a symmetric monoidal category, `pureSubgroup n` lies in `(braidedTensorPowRep X n).ker`. -/
theorem pureSubgroup_le_ker_braidedTensorPowRep (X : C) (n : ℕ) :
    BraidGroup.pureSubgroup n ≤ (braidedTensorPowRep X n).ker :=
  pureSubgroup_le_ker_yangBaxterBraidRep_of_involutive (β_ X X) (isYangBaxterIso_braiding X)
    (SymmetricCategory.symmetry X X) n
end SymmetricSpecialization

section ModuleRMatrix
open TensorProduct

section LinearRMatrix
variable {R : Type u} [CommRing R] {M : ModuleCat.{u} R}
/-- Categorical isomorphism `M ⊗ M ≅ M ⊗ M` in `ModuleCat R` induced by `ℛ`. -/
def moduleRMatrixIso (ℛ : (M ⊗ M : ModuleCat.{u} R) ≃ₗ[R] (M ⊗ M : ModuleCat.{u} R)) :
    M ⊗ M ≅ M ⊗ M := ℛ.toModuleIso

/-- Defining equation for `moduleRMatrixIso`. -/
theorem moduleRMatrixIso_def (ℛ : (M ⊗ M : ModuleCat.{u} R) ≃ₗ[R] (M ⊗ M : ModuleCat.{u} R)) :
    moduleRMatrixIso ℛ = ℛ.toModuleIso := (rfl)

/-- Forward linear evaluation of `moduleRMatrixIso ℛ`. -/
@[simp, grind =] theorem moduleRMatrixIso_hom_apply
    (ℛ : (M ⊗ M : ModuleCat.{u} R) ≃ₗ[R] (M ⊗ M : ModuleCat.{u} R))
    (w : (M ⊗ M : ModuleCat.{u} R)) : (moduleRMatrixIso ℛ).hom w = ℛ w := (rfl)

/-- Inverse linear evaluation of `moduleRMatrixIso ℛ`. -/
@[simp, grind =] theorem moduleRMatrixIso_inv_apply
    (ℛ : (M ⊗ M : ModuleCat.{u} R) ≃ₗ[R] (M ⊗ M : ModuleCat.{u} R))
    (w : (M ⊗ M : ModuleCat.{u} R)) : (moduleRMatrixIso ℛ).inv w = ℛ.symm w := (rfl)

/-- Categorical inverse of `moduleRMatrixIso ℛ` equals `moduleRMatrixIso ℛ.symm`. -/
@[simp, grind =] theorem moduleRMatrixIso_symm
    (ℛ : (M ⊗ M : ModuleCat.{u} R) ≃ₗ[R] (M ⊗ M : ModuleCat.{u} R)) :
    (moduleRMatrixIso ℛ).symm = moduleRMatrixIso ℛ.symm := (rfl)

/-- Pure-tensor criterion for `IsYangBaxterIso (moduleRMatrixIso ℛ)` on `M ⊗[R] (M ⊗[R] M)`. -/
theorem isYangBaxterIso_moduleRMatrixIso_iff
    (ℛ : (M ⊗ M : ModuleCat.{u} R) ≃ₗ[R] (M ⊗ M : ModuleCat.{u} R)) :
    IsYangBaxterIso (moduleRMatrixIso ℛ) ↔ ∀ x y z : M,
      (ybLeft3 (moduleRMatrixIso ℛ).hom ≫ ybRight3 (moduleRMatrixIso ℛ).hom ≫
          ybLeft3 (moduleRMatrixIso ℛ).hom) (x ⊗ₜ[R] (y ⊗ₜ[R] z)) =
        (ybRight3 (moduleRMatrixIso ℛ).hom ≫ ybLeft3 (moduleRMatrixIso ℛ).hom ≫
          ybRight3 (moduleRMatrixIso ℛ).hom) (x ⊗ₜ[R] (y ⊗ₜ[R] z)) := by
  rw [isYangBaxterIso_iff, isYangBaxterEnd_iff]
  exact ⟨fun h x y z ↦ congrArg (fun f ↦ f (x ⊗ₜ[R] (y ⊗ₜ[R] z))) h,
    ModuleCat.MonoidalCategory.tensor_ext₃⟩

/-- Braid-group representation `BraidGroup n →* Aut (tensorPow M n)` induced by `ℛ`. -/
def moduleRMatrixBraidRep (ℛ : (M ⊗ M : ModuleCat.{u} R) ≃ₗ[R] (M ⊗ M : ModuleCat.{u} R))
    (hℛ : IsYangBaxterIso (moduleRMatrixIso ℛ)) (n : ℕ) : BraidGroup n →* Aut (tensorPow M n) :=
  yangBaxterBraidRep (moduleRMatrixIso ℛ) hℛ n

/-- Defining equation for `moduleRMatrixBraidRep`. -/
theorem moduleRMatrixBraidRep_def (ℛ : (M ⊗ M : ModuleCat.{u} R) ≃ₗ[R] (M ⊗ M : ModuleCat.{u} R))
    (hℛ : IsYangBaxterIso (moduleRMatrixIso ℛ)) (n : ℕ) :
    moduleRMatrixBraidRep ℛ hℛ n = yangBaxterBraidRep (moduleRMatrixIso ℛ) hℛ n := (rfl)

/-- Generator evaluation of `moduleRMatrixBraidRep ℛ hℛ n` at `BraidGroup.sigma i`. -/
@[simp, grind =] theorem moduleRMatrixBraidRep_sigma
    (ℛ : (M ⊗ M : ModuleCat.{u} R) ≃ₗ[R] (M ⊗ M : ModuleCat.{u} R))
    (hℛ : IsYangBaxterIso (moduleRMatrixIso ℛ)) {n : ℕ} (i : Fin (n - 1)) :
    moduleRMatrixBraidRep ℛ hℛ n (BraidGroup.sigma i) =
      Aut.of (tensorPowCrossingIso (moduleRMatrixIso ℛ) i) := by
  rw [moduleRMatrixBraidRep_def, yangBaxterBraidRep_sigma]
end LinearRMatrix

section FinTwoWitnesses
private abbrev finTwoMod (R : Type u) [CommRing R] : ModuleCat.{u} R := ModuleCat.of R (Fin 2 → R)

private def finTwoE0 (R : Type u) [CommRing R] : finTwoMod R := fun i ↦ if i = 0 then 1 else 0

private def finTwoE1 (R : Type u) [CommRing R] : finTwoMod R := fun i ↦ if i = 1 then 1 else 0

private lemma finTwoE0_zero (R : Type u) [CommRing R] : finTwoE0 R 0 = 1 := rfl

private lemma finTwoE0_one (R : Type u) [CommRing R] : finTwoE0 R 1 = 0 := rfl

private lemma finTwoE1_zero (R : Type u) [CommRing R] : finTwoE1 R 0 = 0 := rfl

private lemma finTwoE1_one (R : Type u) [CommRing R] : finTwoE1 R 1 = 1 := rfl

private def finTwoCoord01 {R : Type u} [CommRing R] :
    (finTwoMod R ⊗ finTwoMod R : ModuleCat.{u} R) →ₗ[R] R :=
  (ModuleCat.MonoidalCategory.tensorLift (M₁ := finTwoMod R) (M₂ := finTwoMod R)
    (M₃ := ModuleCat.of R R) (fun u v ↦ u 0 * v 1) (fun _ _ _ ↦ add_mul _ _ _)
    (fun _ _ _ ↦ by simp [mul_assoc]) (fun _ _ _ ↦ mul_add _ _ _)
    (fun _ _ _ ↦ by simp [mul_left_comm])).hom

private def finTwoNilEnd (R : Type u) [CommRing R] : (finTwoMod R ⊗ finTwoMod R : ModuleCat.{u} R)
    →ₗ[R] (finTwoMod R ⊗ finTwoMod R : ModuleCat.{u} R) :=
  (LinearMap.toSpanSingleton R (finTwoMod R ⊗ finTwoMod R : ModuleCat.{u} R)
    (finTwoE0 R ⊗ₜ[R] finTwoE0 R)).comp finTwoCoord01

private lemma finTwoNilEnd_sq {R : Type u} [CommRing R]
    (w : (finTwoMod R ⊗ finTwoMod R : ModuleCat.{u} R)) :
    finTwoNilEnd R (finTwoNilEnd R w) = 0 := by
  have he00 : finTwoCoord01 (finTwoE0 R ⊗ₜ[R] finTwoE0 R) = 0 := mul_zero 1
  change finTwoCoord01 (finTwoCoord01 w • (finTwoE0 R ⊗ₜ[R] finTwoE0 R)) •
    (finTwoE0 R ⊗ₜ[R] finTwoE0 R) = 0; rw [map_smul, he00, smul_zero, zero_smul]

/-- Elementary `R`-linear transvection on the tensor square of `ModuleCat.of R (Fin 2 → R)`. -/
def finTwoTransvectionEquiv (R : Type u) [CommRing R] :
    (ModuleCat.of R (Fin 2 → R) ⊗ ModuleCat.of R (Fin 2 → R) : ModuleCat.{u} R) ≃ₗ[R]
      (ModuleCat.of R (Fin 2 → R) ⊗ ModuleCat.of R (Fin 2 → R) : ModuleCat.{u} R) :=
  LinearEquiv.ofLinearMap (LinearMap.id + finTwoNilEnd R) (LinearMap.id - finTwoNilEnd R)
    (LinearMap.ext fun w ↦ by
      change (w - finTwoNilEnd R w) + finTwoNilEnd R (w - finTwoNilEnd R w) = w
      rw [map_sub, finTwoNilEnd_sq, sub_zero, sub_add_cancel])
    (LinearMap.ext fun w ↦ by
      change (w + finTwoNilEnd R w) - finTwoNilEnd R (w + finTwoNilEnd R w) = w
      rw [map_add, finTwoNilEnd_sq, add_zero, add_sub_cancel_right])

private lemma finTwoTransvectionEquiv_tmul {R : Type u} [CommRing R] (u v : finTwoMod R) :
    finTwoTransvectionEquiv R (u ⊗ₜ[R] v) =
      u ⊗ₜ[R] v + (u 0 * v 1) • (finTwoE0 R ⊗ₜ[R] finTwoE0 R) := rfl

private def finTwoTripleCoord001 (R : Type u) [CommRing R] :
    finTwoMod R ⊗ (finTwoMod R ⊗ finTwoMod R) ⟶ ModuleCat.of R R :=
  ModuleCat.MonoidalCategory.tensorLift (M₁ := finTwoMod R)
    (M₂ := (finTwoMod R ⊗ finTwoMod R : ModuleCat.{u} R)) (M₃ := ModuleCat.of R R)
    (fun u w ↦ u 0 * finTwoCoord01 w) (fun _ _ _ ↦ add_mul _ _ _) (fun _ _ _ ↦ by simp [mul_assoc])
    (fun _ _ _ ↦ by rw [map_add, mul_add])
    (fun _ _ _ ↦ by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm])

private lemma finTwoTripleCoord001_tmul {R : Type u} [CommRing R] (u v w : finTwoMod R) :
    (finTwoTripleCoord001 R).hom (u ⊗ₜ[R] (v ⊗ₜ[R] w)) = u 0 * (v 0 * w 1) := by
  change finTwoTripleCoord001 R (u ⊗ₜ[R] (v ⊗ₜ[R] w)) = u 0 * (v 0 * w 1)
  rw [finTwoTripleCoord001, ModuleCat.MonoidalCategory.tensorLift_tmul]; rfl

private lemma not_isYangBaxterIso_finTwoTransvection {R : Type u} [CommRing R] [Nontrivial R] :
    ¬ IsYangBaxterIso (moduleRMatrixIso (finTwoTransvectionEquiv R)) := by
  rw [isYangBaxterIso_moduleRMatrixIso_iff]; intro h
  let c := (moduleRMatrixIso (finTwoTransvectionEquiv R)).hom
  have hL (u v w : finTwoMod R) : ybLeft3 c (u ⊗ₜ[R] (v ⊗ₜ[R] w)) =
      u ⊗ₜ[R] (v ⊗ₜ[R] w) + (u 0 * v 1) • (finTwoE0 R ⊗ₜ[R] (finTwoE0 R ⊗ₜ[R] w)) := by
    rw [ybLeft3_def]; simp only [CategoryTheory.comp_apply]
    have hstep : (α_ (finTwoMod R) (finTwoMod R) (finTwoMod R)).hom ((c ▷ finTwoMod R)
          ((α_ (finTwoMod R) (finTwoMod R) (finTwoMod R)).inv (u ⊗ₜ[R] (v ⊗ₜ[R] w)))) =
        (α_ (finTwoMod R) (finTwoMod R) (finTwoMod R)).hom
          ((finTwoTransvectionEquiv R (u ⊗ₜ[R] v)) ⊗ₜ[R] w) := by
      rw [ModuleCat.MonoidalCategory.associator_inv_apply]; rfl
    rw [hstep, finTwoTransvectionEquiv_tmul u v, TensorProduct.add_tmul, map_add,
      ModuleCat.MonoidalCategory.associator_hom_apply, ← TensorProduct.smul_tmul', map_smul,
      ModuleCat.MonoidalCategory.associator_hom_apply]
  have hR (u v w : finTwoMod R) : ybRight3 c (u ⊗ₜ[R] (v ⊗ₜ[R] w)) =
      u ⊗ₜ[R] (v ⊗ₜ[R] w) + (v 0 * w 1) • (u ⊗ₜ[R] (finTwoE0 R ⊗ₜ[R] finTwoE0 R)) := by
    rw [ybRight3_def, ModuleCat.MonoidalCategory.whiskerLeft_apply]
    change u ⊗ₜ[R] (finTwoTransvectionEquiv R (v ⊗ₜ[R] w)) = _
    rw [finTwoTransvectionEquiv_tmul v w, TensorProduct.tmul_add, TensorProduct.tmul_smul]
  have heval := congrArg (finTwoTripleCoord001 R).hom (h (finTwoE0 R) (finTwoE1 R) (finTwoE1 R))
  change (finTwoTripleCoord001 R).hom ((ybLeft3 c ≫ ybRight3 c ≫ ybLeft3 c)
      (finTwoE0 R ⊗ₜ[R] (finTwoE1 R ⊗ₜ[R] finTwoE1 R))) = (finTwoTripleCoord001 R).hom
      ((ybRight3 c ≫ ybLeft3 c ≫ ybRight3 c)
        (finTwoE0 R ⊗ₜ[R] (finTwoE1 R ⊗ₜ[R] finTwoE1 R))) at heval
  simp only [CategoryTheory.comp_apply, hL, hR, map_add, map_smul, smul_eq_mul] at heval
  rw [finTwoTripleCoord001_tmul, finTwoTripleCoord001_tmul, finTwoTripleCoord001_tmul] at heval
  simp only [finTwoE0_zero, finTwoE0_one, finTwoE1_zero, finTwoE1_one, mul_one, mul_zero, add_zero,
    zero_add] at heval
  exact one_ne_zero (add_left_cancel (heval.trans (add_zero (1 : R)).symm))

private lemma braidedTensorPowRep_finTwo_sigma_zero_ne_one {R : Type u} [CommRing R]
    [Nontrivial R] :
    braidedTensorPowRep (ModuleCat.of R (Fin 2 → R)) 2 (BraidGroup.sigma (0 : Fin 1)) ≠ 1 := by
  intro h; let u1 : (𝟙_ (ModuleCat.{u} R) : ModuleCat.{u} R) := (1 : R)
  let proj : tensorPow (finTwoMod R) 2 ⟶ ModuleCat.of R R :=
    (α_ (finTwoMod R) (finTwoMod R) (𝟙_ (ModuleCat.{u} R))).inv ≫
      (ρ_ (finTwoMod R ⊗ finTwoMod R : ModuleCat.{u} R)).hom ≫ ModuleCat.ofHom finTwoCoord01
  have hhom : ((braidedTensorPowRep (finTwoMod R) 2 (BraidGroup.sigma (0 : Fin 1))).asIso).hom
      (finTwoE0 R ⊗ₜ[R] (finTwoE1 R ⊗ₜ[R] u1)) = finTwoE0 R ⊗ₜ[R] (finTwoE1 R ⊗ₜ[R] u1) := by
    rw [h]; rfl
  rw [braidedTensorPowRep_sigma] at hhom
  change (tensorPowCrossingIso (β_ (finTwoMod R) (finTwoMod R)) (n := 2) (0 : Fin 1)).hom
      (finTwoE0 R ⊗ₜ[R] (finTwoE1 R ⊗ₜ[R] u1)) = finTwoE0 R ⊗ₜ[R] (finTwoE1 R ⊗ₜ[R] u1) at hhom
  rw [tensorPowCrossingIso_zero_hom (m := 0)] at hhom
  have heval := congrArg proj.hom hhom
  have hswap : ((α_ (finTwoMod R) (finTwoMod R) (𝟙_ (ModuleCat.{u} R))).inv ≫
        (β_ (finTwoMod R) (finTwoMod R)).hom ▷ 𝟙_ (ModuleCat.{u} R) ≫
      (α_ (finTwoMod R) (finTwoMod R) (𝟙_ (ModuleCat.{u} R))).hom)
      (finTwoE0 R ⊗ₜ[R] (finTwoE1 R ⊗ₜ[R] u1)) = finTwoE1 R ⊗ₜ[R] (finTwoE0 R ⊗ₜ[R] u1) := rfl
  rw [hswap] at heval
  have hp (u v : finTwoMod R) : proj.hom (u ⊗ₜ[R] (v ⊗ₜ[R] u1)) = u 0 * v 1 := by
    simp only [proj, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
    change finTwoCoord01 ((ρ_ (finTwoMod R ⊗ finTwoMod R : ModuleCat.{u} R)).hom
      ((α_ (finTwoMod R) (finTwoMod R) (𝟙_ (ModuleCat.{u} R))).inv
        (u ⊗ₜ[R] (v ⊗ₜ[R] u1)))) = u 0 * v 1
    rw [ModuleCat.MonoidalCategory.associator_inv_apply,
      ModuleCat.MonoidalCategory.rightUnitor_hom_apply, one_smul]; rfl
  rw [hp, hp, finTwoE1_zero, finTwoE0_one, finTwoE0_zero, finTwoE1_one, zero_mul, mul_one] at heval
  exact zero_ne_one heval
end FinTwoWitnesses

/-- Elementary `ℤ`-linear transvection automorphism of
`ModuleCat.of ℤ (Fin 2 → ℤ) ⊗ ModuleCat.of ℤ (Fin 2 → ℤ)` mapping
`e₀ ⊗ₜ e₁ ↦ e₀ ⊗ₜ e₁ + e₀ ⊗ₜ e₀` and fixing the remaining basis pure tensors. -/
def intTwoTransvectionEquiv :
    (ModuleCat.of ℤ (Fin 2 → ℤ) ⊗ ModuleCat.of ℤ (Fin 2 → ℤ) : ModuleCat ℤ) ≃ₗ[ℤ]
      (ModuleCat.of ℤ (Fin 2 → ℤ) ⊗ ModuleCat.of ℤ (Fin 2 → ℤ) : ModuleCat ℤ) :=
  finTwoTransvectionEquiv ℤ

/-- Defining equation for `intTwoTransvectionEquiv`. -/
theorem intTwoTransvectionEquiv_def : intTwoTransvectionEquiv = finTwoTransvectionEquiv ℤ := (rfl)

/-- Action of `intTwoTransvectionEquiv` on a pure tensor `u ⊗ₜ[ℤ] v`. -/
@[simp, grind =] theorem intTwoTransvectionEquiv_tmul (u v : ModuleCat.of ℤ (Fin 2 → ℤ)) :
    intTwoTransvectionEquiv (u ⊗ₜ[ℤ] v) = u ⊗ₜ[ℤ] v + (u 0 * v 1) •
      ((Pi.single 0 1 : ModuleCat.of ℤ (Fin 2 → ℤ)) ⊗ₜ[ℤ]
        (Pi.single 0 1 : ModuleCat.of ℤ (Fin 2 → ℤ))) := by
  have heq : (finTwoE0 ℤ : ModuleCat.of ℤ (Fin 2 → ℤ)) =
      (Pi.single 0 1 : ModuleCat.of ℤ (Fin 2 → ℤ)) := by ext i; fin_cases i <;> rfl
  rw [intTwoTransvectionEquiv_def, finTwoTransvectionEquiv_tmul, heq]

/-- Active non-vacuity witness: on `X = ModuleCat.of ℤ (Fin 2 → ℤ)`, the 2-strand Joyal–Street
braid representation sends `sigma 0` to a non-identity automorphism of `tensorPow X 2`. -/
theorem braidedTensorPowRep_intTwo_sigma_zero_ne_one :
    braidedTensorPowRep (ModuleCat.of ℤ (Fin 2 → ℤ)) 2 (BraidGroup.sigma (0 : Fin 1)) ≠ 1 :=
  braidedTensorPowRep_finTwo_sigma_zero_ne_one (R := ℤ)

/-- Positive `[Nontrivial]` witness: `ModuleCat.of ℤ (Fin 2 → ℤ)` is nontrivial and carries a
Yang–Baxter automorphism whose induced 2-strand braid action is nontrivial. -/
theorem exists_nontrivial_isYangBaxterIso_intTwo : Nontrivial (ModuleCat.of ℤ (Fin 2 → ℤ)) ∧
    ∃ (c : ModuleCat.of ℤ (Fin 2 → ℤ) ⊗ ModuleCat.of ℤ (Fin 2 → ℤ) ≅
          ModuleCat.of ℤ (Fin 2 → ℤ) ⊗ ModuleCat.of ℤ (Fin 2 → ℤ)) (hc : IsYangBaxterIso c),
      yangBaxterBraidRep c hc 2 (BraidGroup.sigma (0 : Fin 1)) ≠ 1 :=
  ⟨⟨(0 : Fin 2 → ℤ), (Pi.single 0 1 : Fin 2 → ℤ), fun h ↦ by
      have h0 : (0 : ℤ) = 1 := congrFun h 0; omega⟩,
    β_ _ _, isYangBaxterIso_braiding _, braidedTensorPowRep_intTwo_sigma_zero_ne_one⟩

/-- The invertible `ℤ`-linear transvection `moduleRMatrixIso intTwoTransvectionEquiv` on
`ModuleCat.of ℤ (Fin 2 → ℤ)` does NOT satisfy the categorical Yang–Baxter equation. -/
theorem not_isYangBaxterIso_intTwoTransvection :
    ¬ IsYangBaxterIso (moduleRMatrixIso intTwoTransvectionEquiv) :=
  not_isYangBaxterIso_finTwoTransvection (R := ℤ)

/-- Negative `[Nontrivial]` separation witness: `ModuleCat.of ℤ (Fin 2 → ℤ)` admits an explicit
automorphism of `X ⊗ X` failing `IsYangBaxterIso`. -/
theorem exists_nontrivial_not_isYangBaxterIso_intTwo : Nontrivial (ModuleCat.of ℤ (Fin 2 → ℤ)) ∧
    ∃ c : ModuleCat.of ℤ (Fin 2 → ℤ) ⊗ ModuleCat.of ℤ (Fin 2 → ℤ) ≅
          ModuleCat.of ℤ (Fin 2 → ℤ) ⊗ ModuleCat.of ℤ (Fin 2 → ℤ), ¬ IsYangBaxterIso c :=
  ⟨exists_nontrivial_isYangBaxterIso_intTwo.1,
    moduleRMatrixIso intTwoTransvectionEquiv, not_isYangBaxterIso_intTwoTransvection⟩
end ModuleRMatrix

end CategoryTheory.MonoidalCategory
