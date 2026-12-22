/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Filtration
public import TauCeti.RingTheory.FilteredAlgebra.Basic
public import TauCeti.RingTheory.GradedAlgebra.CoeffSubalgebra.Basic
public import TauCeti.RingTheory.Ideal.AssociatedGraded

import Mathlib.Data.Nat.Prime.Int

/-!
# Decreasing Filtrations, Associated Graded Modules, and Multiplicative Ideal Filtrations

This module develops decreasing `I`-filtrations on `R`-modules, associated graded modules and
functoriality along filtered linear maps, Rees submodule generic fiber recovery at `X = 1`, and
unbundled multiplicative ideal filtrations bridged directly to `TauCeti.AlgFiltration`,
`TauCeti.coeffSubalgebra`, and `Ideal.AssociatedGraded`.

## Main declarations

* `Ideal.Filtration.IsExhaustive`, `Ideal.Filtration.IsSeparated`, `Ideal.Filtration.IsGood`,
  `Ideal.adicFiltration`, `Ideal.adicFiltration_le_of_isExhaustive`,
  `Ideal.Filtration.isGood_iff_isExhaustive_and_submodule_fg`,
  `Ideal.isSeparated_adicFiltration_of_le_jacobson`,
  `Ideal.isSeparated_adicFiltration_of_isLocalRing`: exhaustive, separated, and `I`-good module
  filtrations, `I`-adic minimality, Rees module finiteness, and Krull separation.
* `Ideal.Filtration.stepSubmodule`, `Ideal.Filtration.GradedPiece`, `Ideal.Filtration.gradedProj`,
  `Ideal.Filtration.AssociatedGraded`, `Ideal.Filtration.IsFilteredLinearMap`,
  `Ideal.Filtration.mapGradedPiece`, `Ideal.Filtration.mapAssociatedGraded`,
  `Ideal.adicFiltrationGradedPieceEquiv`, `Ideal.adicFiltrationAssociatedGradedEquiv`: associated
  graded modules, functoriality, and `R`-linear equivalences to `Ideal.AssociatedGraded`.
* `Ideal.Filtration.mem_N_iff_single_mem_submodule`, `Ideal.Filtration.submodule_injective`,
  `Ideal.Filtration.smul_X_injective`, `Ideal.Filtration.eval_one_mem_N_zero`,
  `Ideal.Filtration.map_eval_one_submodule_eq`,
  `Ideal.Filtration.eval_one_surjective_of_isExhaustive`: Rees submodule injectivity,
  `X`-torsion-freeness on `M[X]`, and generic fiber recovery at `X = 1`.
* `Ideal.IsMulFiltration`, `Ideal.IsMulFiltration.instGradedMonoid`,
  `Ideal.IsMulFiltration.toAlgFiltration`, `Ideal.instIsMulFiltrationAlgFiltrationIdeal`,
  `Ideal.IsFinitelyGeneratedRees`, `Ideal.IsIntegralAssociatedGraded`,
  `Ideal.IsProperFiltration`, `Ideal.IsStableMulFiltration`, `Ideal.veroneseFiltration`,
  `Ideal.IsVeroneseAdic`, `Ideal.IsMulFiltration.toFiltration`,
  `Ideal.shiftedTwoMulFiltration`, `Ideal.not_isVeroneseAdic_shiftedTwoMulFiltration`:
  multiplicative ideal filtrations, `TauCeti` bridges, Veronese stability, and `ℤ` witnesses.
-/

public section

open Polynomial DirectSum
open scoped DirectSum

/-! ### Decreasing module filtrations, good filtrations, and the adic filtration -/

section DecreasingModuleFiltrations

namespace Ideal.Filtration

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {I : Ideal R}

/-- An `I`-filtration `F` on an `R`-module `M` is exhaustive if `F.N 0 = ⊤`. -/
def IsExhaustive (F : I.Filtration M) : Prop := F.N 0 = ⊤

/-- Definitional unfolding of `Ideal.Filtration.IsExhaustive`. -/
lemma isExhaustive_def (F : I.Filtration M) : F.IsExhaustive = (F.N 0 = ⊤) := (rfl)

/-- Unfolding characterization of `Ideal.Filtration.IsExhaustive`. -/
@[simp, grind =]
lemma isExhaustive_iff (F : I.Filtration M) : F.IsExhaustive ↔ F.N 0 = ⊤ := Iff.rfl

/-- An `I`-filtration `F` on an `R`-module `M` is separated if `(⨅ n : ℕ, F.N n) = ⊥`. -/
def IsSeparated (F : I.Filtration M) : Prop := (⨅ n : ℕ, F.N n) = ⊥

/-- Definitional unfolding of `Ideal.Filtration.IsSeparated`. -/
lemma isSeparated_def (F : I.Filtration M) : F.IsSeparated = ((⨅ n : ℕ, F.N n) = ⊥) := (rfl)

/-- Unfolding characterization of `Ideal.Filtration.IsSeparated`. -/
@[grind =]
lemma isSeparated_iff (F : I.Filtration M) : F.IsSeparated ↔ (⨅ n : ℕ, F.N n) = ⊥ := Iff.rfl

/-- An `I`-filtration `F` on `M` is `I`-good if it is exhaustive and `I`-stable. -/
def IsGood (F : I.Filtration M) : Prop := F.IsExhaustive ∧ F.Stable

/-- Definitional unfolding of `Ideal.Filtration.IsGood`. -/
lemma isGood_def (F : I.Filtration M) : F.IsGood = (F.IsExhaustive ∧ F.Stable) := (rfl)

/-- Unfolding characterization of `Ideal.Filtration.IsGood`. -/
@[grind =]
lemma isGood_iff (F : I.Filtration M) : F.IsGood ↔ F.IsExhaustive ∧ F.Stable := Iff.rfl

/-- Every `I`-good module filtration is exhaustive. -/
lemma IsGood.isExhaustive {F : I.Filtration M} (h : F.IsGood) : F.IsExhaustive := h.1

/-- Every `I`-good module filtration is `I`-stable. -/
lemma IsGood.stable {F : I.Filtration M} (h : F.IsGood) : F.Stable := h.2

/-- When each `F.N i` is finitely generated, `F` is `I`-good iff `F` is exhaustive and
`F.submodule` is finitely generated over `reesAlgebra I`. -/
theorem isGood_iff_isExhaustive_and_submodule_fg (F : I.Filtration M) (hFG : ∀ i, (F.N i).FG) :
    F.IsGood ↔ F.IsExhaustive ∧ F.submodule.FG := by
  rw [isGood_iff, F.submodule_fg_iff_stable hFG]

end Ideal.Filtration

namespace Ideal

section AdicFiltrationDefs

variable {R : Type*} [CommRing R]

/-- The `I`-adic filtration on an `R`-module `M`, given in degree `n` by `I ^ n • ⊤`. -/
def adicFiltration (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] : I.Filtration M :=
  I.stableFiltration ⊤

/-- Definitional unfolding of `Ideal.adicFiltration`. -/
lemma adicFiltration_def (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] :
    I.adicFiltration M = I.stableFiltration ⊤ := (rfl)

/-- Degree-`n` level of `I.adicFiltration M`. -/
@[simp, grind =]
lemma adicFiltration_N (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] (n : ℕ) :
    (I.adicFiltration M).N n = I ^ n • ⊤ := (rfl)

/-- On `R` as a module over itself, `(I.adicFiltration R).N n = I ^ n`. -/
theorem adicFiltration_ring_N (I : Ideal R) (n : ℕ) : (I.adicFiltration R).N n = I ^ n := by
  rw [adicFiltration_N, smul_eq_mul, ← Ideal.one_eq_top, mul_one]

/-- The `I`-adic filtration on any `R`-module `M` is exhaustive. -/
@[simp high]
lemma isExhaustive_adicFiltration (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] :
    (I.adicFiltration M).IsExhaustive := by simp

/-- The `I`-adic filtration on any `R`-module `M` is `I`-stable. -/
@[simp]
lemma stable_adicFiltration (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] :
    (I.adicFiltration M).Stable := I.stableFiltration_stable ⊤

/-- The `I`-adic filtration on any `R`-module `M` is `I`-good. -/
theorem isGood_adicFiltration (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] :
    (I.adicFiltration M).IsGood := ⟨I.isExhaustive_adicFiltration M, I.stable_adicFiltration M⟩

end AdicFiltrationDefs

section AdicFiltrationProperties

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {I : Ideal R}

/-- Every exhaustive `I`-filtration `F` on `M` satisfies `I.adicFiltration M ≤ F`. -/
theorem adicFiltration_le_of_isExhaustive {F : I.Filtration M} (hF : F.IsExhaustive) :
    I.adicFiltration M ≤ F := fun n ↦ by
  simpa only [adicFiltration_N, F.isExhaustive_iff.mp hF, Nat.add_zero] using F.pow_smul_le n 0

/-- For Noetherian `R`, finite `M`, and `I ≤ Ring.jacobson R`, `I.adicFiltration M` is separated. -/
theorem isSeparated_adicFiltration_of_le_jacobson [IsNoetherianRing R] [Module.Finite R M]
    (hI : I ≤ Ring.jacobson R) : (I.adicFiltration M).IsSeparated :=
  I.iInf_pow_smul_eq_bot_of_le_jacobson hI

/-- Over a Noetherian local ring `R` with finite `M`, `I ≠ ⊤` implies `I.adicFiltration M` is
separated. -/
theorem isSeparated_adicFiltration_of_isLocalRing [IsNoetherianRing R] [IsLocalRing R]
    [Module.Finite R M] (hI : I ≠ ⊤) : (I.adicFiltration M).IsSeparated :=
  I.iInf_pow_smul_eq_bot_of_isLocalRing hI

end AdicFiltrationProperties

end Ideal

end DecreasingModuleFiltrations

/-! ### Associated graded modules, functoriality, and `TauCeti` adic bridges -/

section AssociatedGradedModules

namespace Ideal.Filtration

variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] {I : Ideal R}

/-- Pullback of `F.N (n + 1)` into `F.N n` along `(F.N n).subtype`. -/
def stepSubmodule (F : I.Filtration M) (n : ℕ) : Submodule R (F.N n) :=
  (F.N (n + 1)).comap (F.N n).subtype

/-- Definitional unfolding of `Ideal.Filtration.stepSubmodule`. -/
lemma stepSubmodule_def (F : I.Filtration M) (n : ℕ) :
    F.stepSubmodule n = (F.N (n + 1)).comap (F.N n).subtype := (rfl)

/-- Membership in `F.stepSubmodule n` reduces to membership in `F.N (n + 1)`. -/
@[simp, grind =]
lemma mem_stepSubmodule_iff (F : I.Filtration M) (n : ℕ) (x : F.N n) :
    x ∈ F.stepSubmodule n ↔ x.val ∈ F.N (n + 1) := by
  rw [stepSubmodule_def, Submodule.mem_comap, Submodule.subtype_apply]

/-- The degree-`n` associated graded piece `F.N n ⧸ F.stepSubmodule n` of an `I`-filtration `F`. -/
abbrev GradedPiece (F : I.Filtration M) (n : ℕ) : Type _ := (F.N n) ⧸ F.stepSubmodule n

/-- Canonical surjective `R`-linear projection `F.N n →ₗ[R] F.GradedPiece n`. -/
def gradedProj (F : I.Filtration M) (n : ℕ) : F.N n →ₗ[R] F.GradedPiece n :=
  Submodule.mkQ (F.stepSubmodule n)

/-- Definitional unfolding of `Ideal.Filtration.gradedProj`. -/
lemma gradedProj_def (F : I.Filtration M) (n : ℕ) :
    F.gradedProj n = Submodule.mkQ (F.stepSubmodule n) := (rfl)

/-- The canonical projection `F.gradedProj n` onto `F.GradedPiece n` is surjective. -/
theorem gradedProj_surjective (F : I.Filtration M) (n : ℕ) :
    Function.Surjective (F.gradedProj n) := Submodule.mkQ_surjective (F.stepSubmodule n)

/-- Kernel characterization of `Ideal.Filtration.gradedProj`. -/
@[simp, grind =]
lemma gradedProj_eq_zero_iff (F : I.Filtration M) (n : ℕ) (x : F.N n) :
    F.gradedProj n x = 0 ↔ x.val ∈ F.N (n + 1) := by
  rw [gradedProj_def, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_stepSubmodule_iff]

/-- The associated graded `R`-module `⨁ n : ℕ, F.GradedPiece n` of an `I`-filtration `F` on `M`. -/
abbrev AssociatedGraded (F : I.Filtration M) : Type _ := ⨁ n : ℕ, F.GradedPiece n

/-- Every scalar `r ∈ I` annihilates the degree-`n` associated graded piece `F.GradedPiece n`. -/
theorem smul_gradedPiece_eq_zero (F : I.Filtration M) (n : ℕ) {r : R} (hr : r ∈ I)
    (z : F.GradedPiece n) : r • z = 0 := by
  obtain ⟨x, rfl⟩ := F.gradedProj_surjective n z
  rw [← map_smul, gradedProj_eq_zero_iff]
  exact F.smul_le n (Submodule.smul_mem_smul hr x.property)

/-- Every scalar `r ∈ I` annihilates the associated graded module `F.AssociatedGraded`. -/
theorem smul_associatedGraded_eq_zero (F : I.Filtration M) {r : R} (hr : r ∈ I)
    (z : F.AssociatedGraded) : r • z = 0 := by
  induction z using DirectSum.induction_on with
  | zero => exact smul_zero r
  | of n x =>
    rw [← DirectSum.lof_eq_of R, ← map_smul, F.smul_gradedPiece_eq_zero n hr x, map_zero]
  | add x y hx hy => rw [smul_add, hx, hy, add_zero]

/-- Predicate that `f : M →ₗ[R] N` satisfies `F.N n ≤ (G.N n).comap f` for all `n : ℕ`. -/
def IsFilteredLinearMap (F : I.Filtration M) (G : I.Filtration N) (f : M →ₗ[R] N) : Prop :=
  ∀ n : ℕ, F.N n ≤ (G.N n).comap f

/-- Definitional unfolding of `Ideal.Filtration.IsFilteredLinearMap`. -/
lemma isFilteredLinearMap_def (F : I.Filtration M) (G : I.Filtration N) (f : M →ₗ[R] N) :
    IsFilteredLinearMap F G f = (∀ n : ℕ, F.N n ≤ (G.N n).comap f) := (rfl)

/-- Unfolding characterization of `Ideal.Filtration.IsFilteredLinearMap`. -/
@[grind =]
lemma isFilteredLinearMap_iff (F : I.Filtration M) (G : I.Filtration N) (f : M →ₗ[R] N) :
    IsFilteredLinearMap F G f ↔ ∀ n : ℕ, F.N n ≤ (G.N n).comap f := Iff.rfl

/-- Canonical `R`-linear map `F.GradedPiece n →ₗ[R] G.GradedPiece n` induced by filtered `f`. -/
def mapGradedPiece (F : I.Filtration M) (G : I.Filtration N) (f : M →ₗ[R] N)
    (hf : IsFilteredLinearMap F G f) (n : ℕ) : F.GradedPiece n →ₗ[R] G.GradedPiece n :=
  Submodule.mapQ (F.stepSubmodule n) (G.stepSubmodule n)
    (LinearMap.restrict f ((isFilteredLinearMap_iff F G f).mp hf n))
    (fun _ hx ↦ (isFilteredLinearMap_iff F G f).mp hf (n + 1) hx)

/-- Evaluation of `Ideal.Filtration.mapGradedPiece` on a projected class `F.gradedProj n x`. -/
@[simp]
lemma mapGradedPiece_gradedProj (F : I.Filtration M) (G : I.Filtration N) (f : M →ₗ[R] N)
    (hf : IsFilteredLinearMap F G f) (n : ℕ) (x : F.N n) :
    mapGradedPiece F G f hf n (F.gradedProj n x) =
      G.gradedProj n ⟨f x.val, (isFilteredLinearMap_iff F G f).mp hf n x.property⟩ := (rfl)

/-- Canonical `R`-linear map `F.AssociatedGraded →ₗ[R] G.AssociatedGraded` induced by `f`. -/
def mapAssociatedGraded (F : I.Filtration M) (G : I.Filtration N) (f : M →ₗ[R] N)
    (hf : IsFilteredLinearMap F G f) : F.AssociatedGraded →ₗ[R] G.AssociatedGraded :=
  DirectSum.lmap fun n ↦ mapGradedPiece F G f hf n

/-- Evaluation of `Ideal.Filtration.mapAssociatedGraded` on a homogeneous summand. -/
@[simp]
lemma mapAssociatedGraded_lof (F : I.Filtration M) (G : I.Filtration N) (f : M →ₗ[R] N)
    (hf : IsFilteredLinearMap F G f) (n : ℕ) (z : F.GradedPiece n) :
    mapAssociatedGraded F G f hf (DirectSum.lof R ℕ _ n z) =
      DirectSum.lof R ℕ _ n (mapGradedPiece F G f hf n z) :=
  DirectSum.lmap_lof (fun k ↦ mapGradedPiece F G f hf k) n z

/-- The identity `R`-linear map preserves every `I`-filtration `F` on `M`. -/
theorem isFilteredLinearMap_id (F : I.Filtration M) :
    IsFilteredLinearMap F F LinearMap.id := fun _ _ hx ↦ hx

/-- Functoriality of `Ideal.Filtration.mapGradedPiece` on the identity linear map. -/
@[simp]
lemma mapGradedPiece_id (F : I.Filtration M) (n : ℕ) :
    mapGradedPiece F F LinearMap.id (isFilteredLinearMap_id F) n = LinearMap.id := by
  apply LinearMap.ext; intro z
  obtain ⟨y, rfl⟩ := F.gradedProj_surjective n z; rfl

/-- Functoriality of `Ideal.Filtration.mapAssociatedGraded` on the identity linear map. -/
@[simp]
lemma mapAssociatedGraded_id (F : I.Filtration M) :
    mapAssociatedGraded F F LinearMap.id (isFilteredLinearMap_id F) = LinearMap.id := by
  ext n x; simp

/-- The composite of two filtration-preserving `R`-linear maps is filtration-preserving. -/
theorem IsFilteredLinearMap.comp {F : I.Filtration M} {G : I.Filtration N} {H : I.Filtration P}
    {g : N →ₗ[R] P} {f : M →ₗ[R] N} (hg : IsFilteredLinearMap G H g)
    (hf : IsFilteredLinearMap F G f) : IsFilteredLinearMap F H (g.comp f) :=
  fun n _ hx ↦ (isFilteredLinearMap_iff G H g).mp hg n ((isFilteredLinearMap_iff F G f).mp hf n hx)

/-- Functoriality of `Ideal.Filtration.mapGradedPiece` under composition. -/
theorem mapGradedPiece_comp {F : I.Filtration M} {G : I.Filtration N} {H : I.Filtration P}
    {g : N →ₗ[R] P} {f : M →ₗ[R] N} (hg : IsFilteredLinearMap G H g)
    (hf : IsFilteredLinearMap F G f) (n : ℕ) :
    mapGradedPiece F H (g.comp f) (hg.comp hf) n =
      (mapGradedPiece G H g hg n).comp (mapGradedPiece F G f hf n) := by
  apply LinearMap.ext; intro z
  obtain ⟨y, rfl⟩ := F.gradedProj_surjective n z; rfl

/-- Functoriality of `Ideal.Filtration.mapAssociatedGraded` under composition. -/
theorem mapAssociatedGraded_comp {F : I.Filtration M} {G : I.Filtration N} {H : I.Filtration P}
    {g : N →ₗ[R] P} {f : M →ₗ[R] N} (hg : IsFilteredLinearMap G H g)
    (hf : IsFilteredLinearMap F G f) :
    mapAssociatedGraded F H (g.comp f) (hg.comp hf) =
      (mapAssociatedGraded G H g hg).comp (mapAssociatedGraded F G f hf) := by
  apply DirectSum.linearMap_ext; intro n
  apply LinearMap.ext; intro z
  obtain ⟨y, rfl⟩ := F.gradedProj_surjective n z; simp

end Ideal.Filtration

namespace Ideal

variable {R : Type*} [CommRing R]

private def adicRingSubmoduleEquiv (I : Ideal R) (n : ℕ) :
    ↥((I.adicFiltration R).N n) ≃ₗ[R] ↥(I ^ n) :=
  LinearEquiv.ofEq _ _ (I.adicFiltration_ring_N n)

private lemma map_stepSubmodule_adicRingSubmoduleEquiv (I : Ideal R) (n : ℕ) :
    ((I.adicFiltration R).stepSubmodule n).map (adicRingSubmoduleEquiv I n).toLinearMap =
      Submodule.comap (I ^ n).subtype (I ^ (n + 1)) := by
  ext ⟨x, hx⟩; simp [adicRingSubmoduleEquiv, Ideal.Filtration.stepSubmodule_def]

/-- Canonical `R`-linear equivalence `(I.adicFiltration R).GradedPiece n ≃ₗ[R] I.GradedPiece n`. -/
noncomputable def adicFiltrationGradedPieceEquiv (I : Ideal R) (n : ℕ) :
    (I.adicFiltration R).GradedPiece n ≃ₗ[R] I.GradedPiece n :=
  Submodule.Quotient.equiv _ _ (adicRingSubmoduleEquiv I n)
    (map_stepSubmodule_adicRingSubmoduleEquiv I n)

/-- Forward evaluation of `Ideal.adicFiltrationGradedPieceEquiv` on projected classes. -/
@[simp]
theorem adicFiltrationGradedPieceEquiv_gradedProj (I : Ideal R) (n : ℕ)
    (x : (I.adicFiltration R).N n) :
    I.adicFiltrationGradedPieceEquiv n ((I.adicFiltration R).gradedProj n x) =
      Submodule.Quotient.mk ⟨x.val, I.adicFiltration_ring_N n ▸ x.property⟩ := (rfl)

/-- Inverse evaluation of `Ideal.adicFiltrationGradedPieceEquiv` on quotient classes. -/
@[simp]
theorem adicFiltrationGradedPieceEquiv_symm_mk (I : Ideal R) (n : ℕ) (x : ↥(I ^ n)) :
    (I.adicFiltrationGradedPieceEquiv n).symm (Submodule.Quotient.mk x) =
      (I.adicFiltration R).gradedProj n ⟨x.val, (I.adicFiltration_ring_N n).symm ▸ x.property⟩ :=
        (rfl)

/-- `R`-linear equivalence `(I.adicFiltration R).AssociatedGraded ≃ₗ[R] I.AssociatedGraded`. -/
noncomputable def adicFiltrationAssociatedGradedEquiv (I : Ideal R) :
    (I.adicFiltration R).AssociatedGraded ≃ₗ[R] I.AssociatedGraded :=
  LinearEquiv.ofLinearMap
    (DirectSum.lmap fun n ↦ (I.adicFiltrationGradedPieceEquiv n).toLinearMap)
    (DirectSum.lmap fun n ↦ (I.adicFiltrationGradedPieceEquiv n).symm.toLinearMap)
    (by ext n x; simp) (by ext n x; simp)

/-- Forward evaluation of `Ideal.adicFiltrationAssociatedGradedEquiv` on homogeneous summands. -/
@[simp]
theorem adicFiltrationAssociatedGradedEquiv_lof (I : Ideal R) (n : ℕ)
    (z : (I.adicFiltration R).GradedPiece n) :
    I.adicFiltrationAssociatedGradedEquiv (DirectSum.lof R ℕ _ n z) =
      DirectSum.lof R ℕ I.GradedPiece n (I.adicFiltrationGradedPieceEquiv n z) :=
  DirectSum.lmap_lof (fun k ↦ (I.adicFiltrationGradedPieceEquiv k).toLinearMap) n z

/-- Inverse evaluation of `Ideal.adicFiltrationAssociatedGradedEquiv` on homogeneous summands. -/
@[simp]
theorem adicFiltrationAssociatedGradedEquiv_symm_lof (I : Ideal R) (n : ℕ)
    (z : I.GradedPiece n) :
    I.adicFiltrationAssociatedGradedEquiv.symm (DirectSum.lof R ℕ I.GradedPiece n z) =
      DirectSum.lof R ℕ _ n ((I.adicFiltrationGradedPieceEquiv n).symm z) :=
  DirectSum.lmap_lof (fun k ↦ (I.adicFiltrationGradedPieceEquiv k).symm.toLinearMap) n z

end Ideal

end AssociatedGradedModules

/-! ### Rees submodule generic fiber recovery at `X = 1` -/

section ReesSubmoduleGenericFiber

open PolynomialModule

namespace Ideal.Filtration

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {I : Ideal R}

/-- `m ∈ F.N n` iff `PolynomialModule.single R n m ∈ F.submodule`. -/
theorem mem_N_iff_single_mem_submodule (F : I.Filtration M) (n : ℕ) (m : M) :
    m ∈ F.N n ↔ PolynomialModule.single R n m ∈ F.submodule := by
  rw [F.mem_submodule]
  refine ⟨fun hm i ↦ ?_, fun h ↦ by simpa [PolynomialModule.coeff_single] using h n⟩
  rw [PolynomialModule.coeff_single, Finsupp.single_apply]
  split_ifs with h
  · rwa [h]
  · exact (F.N i).zero_mem

/-- An `I`-filtration `F` on `M` is uniquely determined by its Rees submodule `F.submodule`. -/
theorem submodule_injective :
    Function.Injective (Ideal.Filtration.submodule (I := I) (M := M)) := by
  intro F₁ F₂ h; ext n m
  rw [F₁.mem_N_iff_single_mem_submodule, F₂.mem_N_iff_single_mem_submodule, h]

/-- Scalar multiplication by `X : R[X]` on `PolynomialModule R M` is injective. -/
theorem smul_X_injective :
    Function.Injective (fun f : PolynomialModule R M ↦ (Polynomial.X : R[X]) • f) := by
  intro f g hfg; ext i
  have hcoeff := congrArg (fun p : PolynomialModule R M ↦ p.coeff (i + 1)) hfg
  simpa [← Polynomial.monomial_one_one_eq_X, PolynomialModule.monomial_smul_apply] using hcoeff

/-- Evaluating any `f ∈ F.submodule` at `1 : R` produces an element of `F.N 0`. -/
theorem eval_one_mem_N_zero (F : I.Filtration M) {f : PolynomialModule R M} (hf : f ∈ F.submodule) :
    PolynomialModule.eval (1 : R) f ∈ F.N 0 := by
  have hmem : f ∈ AddSubmonoid.closure (⋃ i, PolynomialModule.single R i '' (F.N i : Set M)) := by
    rwa [F.submodule_closure_single]
  refine AddSubmonoid.closure_induction ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact (F.N 0).add_mem hx hy) hmem
  rintro _ ⟨_, ⟨i, rfl⟩, m, hm, rfl⟩
  simpa using F.antitone (Nat.zero_le i) hm

/-- The image of the Rees submodule `F.submodule` under evaluation at `1 : R` equals `F.N 0`. -/
theorem map_eval_one_submodule_eq (F : I.Filtration M) :
    (F.submodule.restrictScalars R).map (PolynomialModule.eval (1 : R)) = F.N 0 := by
  refine le_antisymm (by rintro _ ⟨f, hf, rfl⟩; exact F.eval_one_mem_N_zero hf) fun m hm ↦
    ⟨PolynomialModule.single R 0 m, (F.mem_N_iff_single_mem_submodule 0 m).mp hm, by simp⟩

/-- When `F` is exhaustive, evaluating `F.submodule` at `1 : R` is surjective onto `M`. -/
theorem eval_one_surjective_of_isExhaustive {F : I.Filtration M} (hF : F.IsExhaustive) (m : M) :
    ∃ f ∈ F.submodule, PolynomialModule.eval (1 : R) f = m :=
  ⟨PolynomialModule.single R 0 m,
    (F.mem_N_iff_single_mem_submodule 0 m).mp ((F.isExhaustive_iff.mp hF).symm ▸ Submodule.mem_top),
    by simp⟩

end Ideal.Filtration

end ReesSubmoduleGenericFiber

/-! ### Unbundled multiplicative ideal filtrations and `TauCeti` bridges -/

section MultiplicativeIdealFiltrations

namespace Ideal

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Multiplicative ideal filtration `F : ℕ → Ideal R` (`F 0 = ⊤`, antitone, submultiplicative). -/
class IsMulFiltration (F : ℕ → Ideal R) : Prop where
  /-- Degree-zero normalization `F 0 = ⊤`. -/
  zero_eq_top : F 0 = ⊤
  /-- Inclusion antitonicity `k ≤ l → F l ≤ F k`. -/
  antitone : Antitone F
  /-- Submultiplicativity `F k * F l ≤ F (k + l)` across degrees. -/
  mul_le : ∀ k l : ℕ, F k * F l ≤ F (k + l)

/-- Unfolding characterization of `Ideal.IsMulFiltration`. -/
@[grind =]
lemma isMulFiltration_iff (F : ℕ → Ideal R) :
    IsMulFiltration F ↔ F 0 = ⊤ ∧ Antitone F ∧ ∀ k l : ℕ, F k * F l ≤ F (k + l) :=
  ⟨fun h ↦ ⟨h.zero_eq_top, h.antitone, h.mul_le⟩, fun ⟨h0, hant, hmul⟩ ↦ ⟨h0, hant, hmul⟩⟩

/-- Constructor for `IsMulFiltration` from `F 0 = ⊤`, `Antitone F`, and `F k * F l = F (k + l)`. -/
theorem isMulFiltration_of_mul_eq {F : ℕ → Ideal R} (h0 : F 0 = ⊤) (hant : Antitone F)
    (hmul : ∀ k l : ℕ, F k * F l = F (k + l)) : IsMulFiltration F :=
  ⟨h0, hant, fun k l ↦ (hmul k l).le⟩

/-- Constructor for `IsMulFiltration` from `F 0 = ⊤`, `∀ n, F (n + 1) ≤ F n`, and `mul_le`. -/
theorem isMulFiltration_of_succ_le {F : ℕ → Ideal R} (h0 : F 0 = ⊤)
    (hmono : ∀ n : ℕ, F (n + 1) ≤ F n) (hmul : ∀ n m : ℕ, F n * F m ≤ F (n + m)) :
    IsMulFiltration F := ⟨h0, antitone_nat_of_succ_le hmono, hmul⟩

/-- For any ideal `I : Ideal R`, `fun k ↦ I ^ k` is a multiplicative ideal filtration. -/
instance instIsMulFiltrationPow (I : Ideal R) : IsMulFiltration (fun k : ℕ ↦ I ^ k) where
  zero_eq_top := by rw [pow_zero, Ideal.one_eq_top]
  antitone _ _ hab := Ideal.pow_le_pow_right hab
  mul_le k l := (pow_add I k l).symm.le

/-- In a multiplicative ideal filtration `F`, `f ∈ F d` implies `f ^ m ∈ F (m * d)`. -/
theorem IsMulFiltration.pow_mem {F : ℕ → Ideal R} [hF : IsMulFiltration F] {d : ℕ} {f : R}
    (hf : f ∈ F d) (m : ℕ) : f ^ m ∈ F (m * d) := by
  induction m with
  | zero => rw [pow_zero, Nat.zero_mul, hF.zero_eq_top]; exact Submodule.mem_top
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact hF.mul_le (m * d) d (Submodule.mul_mem_mul ih hf)

/-- In a multiplicative ideal filtration `F`, `I ≤ F 1` implies `I ^ n ≤ F n` for all `n : ℕ`. -/
theorem IsMulFiltration.pow_le {F : ℕ → Ideal R} [hF : IsMulFiltration F] {I : Ideal R}
    (hI : I ≤ F 1) (n : ℕ) : I ^ n ≤ F n := by
  induction n with
  | zero => rw [pow_zero, Ideal.one_eq_top, hF.zero_eq_top]
  | succ n ih => exact (pow_succ I n).trans_le ((Ideal.mul_mono ih hI).trans (hF.mul_le n 1))

/-- In a multiplicative ideal filtration `F`, `I ≤ F 1` implies `I * F n ≤ F (n + 1)`. -/
theorem IsMulFiltration.mul_le_succ {F : ℕ → Ideal R} [hF : IsMulFiltration F] {I : Ideal R}
    (hI : I ≤ F 1) (n : ℕ) : I * F n ≤ F (n + 1) :=
  (Ideal.mul_mono_left hI).trans ((hF.mul_le 1 n).trans_eq (congrArg F (Nat.add_comm 1 n)))

namespace IsMulFiltration

/-- Every multiplicative ideal filtration `F` forms a `SetLike.GradedMonoid`. -/
instance instGradedMonoid (F : ℕ → Ideal R) [hF : IsMulFiltration F] :
    SetLike.GradedMonoid F where
  one_mem := hF.zero_eq_top ▸ Submodule.mem_top
  mul_mem k l _ _ hx hy := hF.mul_le k l (Submodule.mul_mem_mul hx hy)

end IsMulFiltration

/-- Bundled `TauCeti.AlgFiltration R` associated to `F : ℕ → Ideal R` with `[IsMulFiltration F]`. -/
def IsMulFiltration.toAlgFiltration (F : ℕ → Ideal R) [hF : IsMulFiltration F] :
    TauCeti.AlgFiltration R where
  ideal := F
  isTwoSided _ := inferInstance
  antitone := hF.antitone
  ideal_zero := hF.zero_eq_top
  mul_mem {a b _ _} hx hy := hF.mul_le a b (Submodule.mul_mem_mul hx hy)

/-- The `k`-th ideal of `Ideal.IsMulFiltration.toAlgFiltration F` equals `F k`. -/
@[simp, grind =]
theorem toAlgFiltration_ideal (F : ℕ → Ideal R) [IsMulFiltration F] (k : ℕ) :
    (IsMulFiltration.toAlgFiltration F).ideal k = F k := (rfl)

/-- Every `G : TauCeti.AlgFiltration R` over a commutative semiring satisfies `IsMulFiltration`. -/
instance instIsMulFiltrationAlgFiltrationIdeal (G : TauCeti.AlgFiltration R) :
    Ideal.IsMulFiltration G.ideal where
  zero_eq_top := G.ideal_zero
  antitone := G.antitone
  mul_le _ _ := Submodule.mul_le.mpr fun _ hx _ hy ↦ G.mul_mem hx hy

/-- Predicate that `TauCeti.coeffSubalgebra F` is finitely generated as an `R`-algebra. -/
class IsFinitelyGeneratedRees (F : ℕ → Ideal R) : Prop extends IsMulFiltration F where
  /-- Existence of a finite `R`-algebra generating set for `TauCeti.coeffSubalgebra F`. -/
  exists_finite_adjoin_eq :
    ∃ t : Set R[X], t.Finite ∧ Algebra.adjoin R t = TauCeti.coeffSubalgebra F

/-- Unfolding characterization of `Ideal.IsFinitelyGeneratedRees`. -/
@[grind =]
lemma isFinitelyGeneratedRees_iff (F : ℕ → Ideal R) :
    IsFinitelyGeneratedRees F ↔
      ∃ (_ : IsMulFiltration F),
        ∃ t : Set R[X], t.Finite ∧ Algebra.adjoin R t = TauCeti.coeffSubalgebra F :=
  ⟨fun h ↦ ⟨h.toIsMulFiltration, h.exists_finite_adjoin_eq⟩,
    fun ⟨hF, ht⟩ ↦ { toIsMulFiltration := hF, exists_finite_adjoin_eq := ht }⟩

/-- `IsFinitelyGeneratedRees F` holds iff `Algebra.FiniteType R (TauCeti.coeffSubalgebra F)`. -/
theorem isFinitelyGeneratedRees_iff_finiteType (F : ℕ → Ideal R) [hF : IsMulFiltration F] :
    IsFinitelyGeneratedRees F ↔ Algebra.FiniteType R (TauCeti.coeffSubalgebra F) :=
  ⟨fun h ↦ let ⟨t, ht, ha⟩ := h.exists_finite_adjoin_eq
    ⟨(Subalgebra.fg_top _).mpr (Subalgebra.fg_def.mpr ⟨t, ht, ha⟩)⟩,
   fun h ↦ let ⟨t, ht, ha⟩ := Subalgebra.fg_def.mp ((Subalgebra.fg_top _).mp h.out)
    { toIsMulFiltration := hF, exists_finite_adjoin_eq := ⟨t, ht, ha⟩ }⟩

/-- If `I : Ideal R` is finitely generated, `fun k ↦ I ^ k` satisfies `IsFinitelyGeneratedRees`. -/
theorem isFinitelyGeneratedRees_pow_of_fg {I : Ideal R} (hI : I.FG) :
    IsFinitelyGeneratedRees (fun k : ℕ ↦ I ^ k) := by
  obtain ⟨s, hs⟩ := hI
  refine { toIsMulFiltration := inferInstance, exists_finite_adjoin_eq :=
    ⟨(Polynomial.monomial 1) '' (s : Set R), s.finite_toSet.image _, ?_⟩ }
  rw [← Submodule.adjoin_map_monomial_one_eq_coeffSubalgebra_pow I, ← hs,
    show Ideal.span (s : Set R) = Submodule.span R (s : Set R) from rfl,
    Submodule.map_span, Algebra.adjoin_span]
  rfl

/-- Associated graded integrality: `1 ∉ F 1` and nonzero classes have nonzero product. -/
class IsIntegralAssociatedGraded (F : ℕ → Ideal R) : Prop where
  /-- Non-degeneracy `1 ∉ F 1` ensuring nontriviality of the associated graded ring. -/
  one_notMem_one : (1 : R) ∉ F 1
  /-- Absence of homogeneous zero-divisors across associated graded pieces. -/
  mul_notMem_add_one :
    ∀ {k l : ℕ} {f g : R}, f ∈ F k → f ∉ F (k + 1) → g ∈ F l → g ∉ F (l + 1) →
      f * g ∉ F (k + l + 1)

/-- Unfolding characterization of `Ideal.IsIntegralAssociatedGraded`. -/
@[grind =]
lemma isIntegralAssociatedGraded_iff (F : ℕ → Ideal R) :
    IsIntegralAssociatedGraded F ↔
      (1 : R) ∉ F 1 ∧ ∀ {k l : ℕ} {f g : R}, f ∈ F k → f ∉ F (k + 1) → g ∈ F l → g ∉ F (l + 1) →
        f * g ∉ F (k + l + 1) :=
  ⟨fun h ↦ ⟨h.one_notMem_one, h.mul_notMem_add_one⟩, fun ⟨h1, hm⟩ ↦ ⟨h1, hm⟩⟩

/-- An ideal family `F : ℕ → Ideal R` is a proper filtration if `F 1 ≠ ⊤`. -/
def IsProperFiltration (F : ℕ → Ideal R) : Prop := F 1 ≠ ⊤

/-- Definitional unfolding of `Ideal.IsProperFiltration`. -/
lemma isProperFiltration_def (F : ℕ → Ideal R) : IsProperFiltration F = (F 1 ≠ ⊤) := (rfl)

/-- Unfolding characterization of `Ideal.IsProperFiltration`. -/
@[simp, grind =]
lemma isProperFiltration_iff (F : ℕ → Ideal R) : IsProperFiltration F ↔ F 1 ≠ ⊤ := Iff.rfl

/-- The `I`-adic ideal filtration `fun n ↦ I ^ n` is proper if and only if `I ≠ ⊤`. -/
theorem isProperFiltration_pow_iff (I : Ideal R) :
    IsProperFiltration (fun n ↦ I ^ n) ↔ I ≠ ⊤ := by
  rw [isProperFiltration_iff, pow_one]

/-- Multiplicative ideal filtration `F` with `I ≤ F 1` and eventual `I * F n = F (n + 1)`. -/
class IsStableMulFiltration (I : Ideal R) (F : ℕ → Ideal R) : Prop extends IsMulFiltration F where
  /-- Degree-one containment `I ≤ F 1`. -/
  le_one : I ≤ F 1
  /-- Eventual multiplicative stability `I * F n = F (n + 1)` for `n ≥ n₀`. -/
  exists_mul_eq : ∃ n₀ : ℕ, ∀ n ≥ n₀, I * F n = F (n + 1)

/-- Unfolding characterization of `Ideal.IsStableMulFiltration`. -/
@[grind =]
lemma isStableMulFiltration_iff (I : Ideal R) (F : ℕ → Ideal R) :
    IsStableMulFiltration I F ↔
      IsMulFiltration F ∧ I ≤ F 1 ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, I * F n = F (n + 1) :=
  ⟨fun h ↦ ⟨h.toIsMulFiltration, h.le_one, h.exists_mul_eq⟩,
    fun ⟨hF, hle, hex⟩ ↦ { toIsMulFiltration := hF, le_one := hle, exists_mul_eq := hex }⟩

/-- If `[IsStableMulFiltration I F]`, then `I ^ m * F k = F (k + m)` for all large `k`. -/
theorem IsStableMulFiltration.exists_pow_mul_eq {I : Ideal R} {F : ℕ → Ideal R}
    [hF : IsStableMulFiltration I F] :
    ∃ n₀ : ℕ, ∀ k ≥ n₀, ∀ m : ℕ, I ^ m * F k = F (k + m) := by
  obtain ⟨n₀, hn₀⟩ := hF.exists_mul_eq
  refine ⟨n₀, fun k hk m ↦ ?_⟩
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', mul_assoc, ih, hn₀ (k + m) (Nat.le_add_right_of_le hk), add_assoc]

/-- For every ideal `I : Ideal R`, the `I`-adic filtration `fun n ↦ I ^ n` is `I`-stable. -/
instance instIsStableMulFiltrationPow (I : Ideal R) :
    IsStableMulFiltration I (fun n ↦ I ^ n) where
  le_one := (pow_one I).ge
  exists_mul_eq := ⟨0, fun n _ ↦ (pow_succ' I n).symm⟩

/-- The `c`-th Veronese subfiltration `fun n ↦ F (n * c)` of an `ℕ`-indexed ideal family `F`. -/
def veroneseFiltration (F : ℕ → Ideal R) (c : ℕ) : ℕ → Ideal R := fun n ↦ F (n * c)

/-- Definitional unfolding of `Ideal.veroneseFiltration`. -/
lemma veroneseFiltration_def (F : ℕ → Ideal R) (c : ℕ) :
    veroneseFiltration F c = fun n ↦ F (n * c) := (rfl)

/-- Degree-`n` level of `Ideal.veroneseFiltration F c`. -/
@[simp, grind =]
lemma veroneseFiltration_apply (F : ℕ → Ideal R) (c n : ℕ) :
    veroneseFiltration F c n = F (n * c) := (rfl)

/-- Every Veronese subfiltration `veroneseFiltration F c` of `F` satisfies `IsMulFiltration`. -/
instance instIsMulFiltrationVeronese (F : ℕ → Ideal R) [hF : IsMulFiltration F] (c : ℕ) :
    IsMulFiltration (veroneseFiltration F c) where
  zero_eq_top := by rw [veroneseFiltration_apply, Nat.zero_mul, hF.zero_eq_top]
  antitone _ _ hab := hF.antitone (Nat.mul_le_mul_right c hab)
  mul_le k l := by simpa only [veroneseFiltration_apply, add_mul] using hF.mul_le (k * c) (l * c)

/-- For `[IsMulFiltration F]` and `I ≤ F 1`, `I ^ c ≤ veroneseFiltration F c 1`. -/
theorem pow_le_veroneseFiltration_one {F : ℕ → Ideal R} [IsMulFiltration F] {I : Ideal R}
    (hI : I ≤ F 1) (c : ℕ) : I ^ c ≤ veroneseFiltration F c 1 := by
  rw [veroneseFiltration_apply, one_mul]; exact IsMulFiltration.pow_le hI c

/-- For `[IsStableMulFiltration I F]` and `0 < c`, `veroneseFiltration F c` is `(I ^ c)`-stable. -/
theorem IsStableMulFiltration.veronese {I : Ideal R} {F : ℕ → Ideal R}
    [hF : IsStableMulFiltration I F] {c : ℕ} (hc : 0 < c) :
    IsStableMulFiltration (I ^ c) (veroneseFiltration F c) where
  le_one := pow_le_veroneseFiltration_one hF.le_one c
  exists_mul_eq := by
    obtain ⟨n₀, hn₀⟩ := hF.exists_pow_mul_eq
    refine ⟨n₀, fun n hn ↦ ?_⟩
    simpa only [veroneseFiltration_apply, add_mul, one_mul] using
      hn₀ (n * c) (le_trans hn (Nat.le_mul_of_pos_right n hc)) c

/-- Predicate that `F (n * c) = (F c) ^ n` holds for all `n : ℕ`. -/
def IsVeroneseAdic (F : ℕ → Ideal R) (c : ℕ) : Prop := ∀ n : ℕ, F (n * c) = (F c) ^ n

/-- Definitional unfolding of `Ideal.IsVeroneseAdic`. -/
lemma isVeroneseAdic_def (F : ℕ → Ideal R) (c : ℕ) :
    IsVeroneseAdic F c = (∀ n : ℕ, F (n * c) = (F c) ^ n) := (rfl)

/-- Unfolding characterization of `Ideal.IsVeroneseAdic`. -/
@[grind =]
lemma isVeroneseAdic_iff (F : ℕ → Ideal R) (c : ℕ) :
    IsVeroneseAdic F c ↔ ∀ n : ℕ, F (n * c) = (F c) ^ n := Iff.rfl

/-- `IsVeroneseAdic F c` holds iff `veroneseFiltration F c = fun n ↦ (F c) ^ n`. -/
theorem isVeroneseAdic_iff_veroneseFiltration_eq (F : ℕ → Ideal R) (c : ℕ) :
    IsVeroneseAdic F c ↔ veroneseFiltration F c = fun n ↦ (F c) ^ n := by
  rw [isVeroneseAdic_iff, funext_iff]; rfl

/-- Every `I`-adic filtration `fun n ↦ I ^ n` is Veronese-adic at every `c : ℕ`. -/
theorem isVeroneseAdic_pow (I : Ideal R) (c : ℕ) : IsVeroneseAdic (fun n ↦ I ^ n) c := fun n ↦ by
  dsimp only; rw [mul_comm, pow_mul]

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- Canonical `I`-filtration on `R` induced by `[IsMulFiltration F]` when `I ≤ F 1`. -/
def IsMulFiltration.toFiltration (F : ℕ → Ideal R) [hF : IsMulFiltration F] {I : Ideal R}
    (hI : I ≤ F 1) : I.Filtration R where
  N := F
  mono n := hF.antitone (Nat.le_succ n)
  smul_le n := (Ideal.smul_eq_mul (I := I) (J := F n)).trans_le (IsMulFiltration.mul_le_succ hI n)

/-- Definitional unfolding of `Ideal.IsMulFiltration.toFiltration`. -/
lemma toFiltration_def (F : ℕ → Ideal R) [hF : IsMulFiltration F] {I : Ideal R} (hI : I ≤ F 1) :
    IsMulFiltration.toFiltration F hI =
      { N := F
        mono := fun n ↦ hF.antitone (Nat.le_succ n)
        smul_le := fun n ↦ (Ideal.smul_eq_mul (I := I) (J := F n)).trans_le
          (IsMulFiltration.mul_le_succ hI n) } := (rfl)

/-- Degree-`n` level of `Ideal.IsMulFiltration.toFiltration F hI`. -/
@[simp, grind =]
lemma toFiltration_N (F : ℕ → Ideal R) [IsMulFiltration F] {I : Ideal R} (hI : I ≤ F 1) (n : ℕ) :
    (IsMulFiltration.toFiltration F hI).N n = F n := (rfl)

/-- For `[IsMulFiltration F]` and `I ≤ F 1`, `IsMulFiltration.toFiltration F hI` is exhaustive. -/
theorem isExhaustive_toFiltration (F : ℕ → Ideal R) [hF : IsMulFiltration F] {I : Ideal R}
    (hI : I ≤ F 1) : (IsMulFiltration.toFiltration F hI).IsExhaustive := hF.zero_eq_top

/-- For `[IsStableMulFiltration I F]`, `IsMulFiltration.toFiltration F` is `I`-stable. -/
theorem IsStableMulFiltration.stable_toFiltration {I : Ideal R} {F : ℕ → Ideal R}
    [hF : IsStableMulFiltration I F] : (IsMulFiltration.toFiltration F hF.le_one).Stable := by
  obtain ⟨n₀, hn₀⟩ := hF.exists_mul_eq
  refine ⟨n₀, fun n hn ↦ ?_⟩
  rw [toFiltration_N, toFiltration_N, smul_eq_mul, hn₀ n hn]

/-- For `[IsStableMulFiltration I F]`, `IsMulFiltration.toFiltration F` is `I`-good. -/
theorem IsStableMulFiltration.isGood_toFiltration {I : Ideal R} {F : ℕ → Ideal R}
    [hF : IsStableMulFiltration I F] : (IsMulFiltration.toFiltration F hF.le_one).IsGood :=
  ⟨isExhaustive_toFiltration F hF.le_one, hF.stable_toFiltration⟩

/-- On the `I`-adic ideal family `fun n ↦ I ^ n`, `toFiltration` recovers `I.adicFiltration R`. -/
@[simp]
theorem toFiltration_pow (I : Ideal R) (hI : I ≤ (fun n ↦ I ^ n) 1 := (pow_one I).ge) :
    IsMulFiltration.toFiltration (fun n ↦ I ^ n) hI = I.adicFiltration R := by
  ext n x; rw [toFiltration_N, Ideal.adicFiltration_ring_N]

end CommRing

end Ideal

end MultiplicativeIdealFiltrations

/-! ### Non-vacuity and non-tautology witnesses over `ℤ` -/

section NonVacuityWitnesses

namespace Ideal

/-- Over `ℤ`, the `(2)`-adic module filtration on `ℤ` is exhaustive. -/
theorem isExhaustive_adicFiltration_span_two_int :
    ((Ideal.span {(2 : ℤ)}).adicFiltration ℤ).IsExhaustive :=
  (Ideal.span {(2 : ℤ)}).isExhaustive_adicFiltration ℤ

/-- Over `ℤ`, the bottom `(2)`-filtration on `ℤ` is not exhaustive. -/
theorem not_isExhaustive_bot_int : ¬ (⊥ : (Ideal.span {(2 : ℤ)}).Filtration ℤ).IsExhaustive := by
  simp

/-- Over `ℤ`, the `(2)`-adic module filtration on `ℤ` is `(2)`-good. -/
theorem isGood_adicFiltration_span_two_int :
    ((Ideal.span {(2 : ℤ)}).adicFiltration ℤ).IsGood :=
  (Ideal.span {(2 : ℤ)}).isGood_adicFiltration ℤ

/-- Over `ℤ`, the bottom `(2)`-filtration on `ℤ` is not `(2)`-good. -/
theorem not_isGood_bot_int : ¬ (⊥ : (Ideal.span {(2 : ℤ)}).Filtration ℤ).IsGood :=
  fun h ↦ not_isExhaustive_bot_int h.isExhaustive

/-- Over `ℤ`, the constant filtration `F.N n = ⊤` is exhaustive but not `(2)`-good. -/
theorem not_isGood_trivialFiltration_top_span_two_int :
    ¬ ((Ideal.span {(2 : ℤ)}).trivialFiltration (⊤ : Submodule ℤ ℤ)).IsGood := by
  rintro ⟨_, n₀, hn₀⟩
  have h1 : (1 : ℤ) ∈ ((Ideal.span {(2 : ℤ)}).trivialFiltration (⊤ : Submodule ℤ ℤ)).N (n₀ + 1) :=
    Submodule.mem_top
  rw [← hn₀ n₀ le_rfl, Ideal.trivialFiltration_N, smul_eq_mul, ← Ideal.one_eq_top, mul_one,
    Ideal.mem_span_singleton] at h1
  omega

/-- Over `ℤ`, the `(2)`-adic module filtration on `ℤ` is separated. -/
theorem isSeparated_adicFiltration_span_two_int :
    ((Ideal.span {(2 : ℤ)}).adicFiltration ℤ).IsSeparated := by
  rw [Ideal.Filtration.isSeparated_iff, eq_bot_iff]
  intro x hx
  by_contra hx0
  have hdvd : (2 : ℤ) ^ x.natAbs ∣ x := by
    have hmem := (Submodule.mem_iInf _).mp hx x.natAbs
    rwa [Ideal.adicFiltration_ring_N, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
  exact Nat.not_lt.mpr (Int.natAbs_le_of_dvd_ne_zero hdvd hx0) Nat.lt_two_pow_self

/-- Over `ℤ`, the constant filtration `F.N n = ⊤` is not separated. -/
theorem not_isSeparated_trivialFiltration_top_int :
    ¬ ((Ideal.span {(2 : ℤ)}).trivialFiltration (⊤ : Submodule ℤ ℤ)).IsSeparated := by
  simp [Ideal.Filtration.isSeparated_iff]

/-- Over `ℤ`, multiplication by `2` preserves the `(2)`-adic filtration on `ℤ`. -/
theorem isFilteredLinearMap_lsmul_two_adicFiltration_span_two_int :
    Ideal.Filtration.IsFilteredLinearMap
      ((Ideal.span {(2 : ℤ)}).adicFiltration ℤ)
      ((Ideal.span {(2 : ℤ)}).adicFiltration ℤ)
      (LinearMap.lsmul ℤ ℤ (2 : ℤ)) := by
  rw [Ideal.Filtration.isFilteredLinearMap_iff]
  intro n x hx
  rw [Submodule.mem_comap, LinearMap.lsmul_apply]
  exact ((Ideal.span {(2 : ℤ)}).adicFiltration ℤ).antitone (Nat.le_succ n)
    (((Ideal.span {(2 : ℤ)}).adicFiltration ℤ).smul_le n
      (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self 2) hx))

/-- Over `ℤ`, `LinearMap.lsmul ℤ ℤ 3` is not filtered from `trivialFiltration ⊤` to `(2)`-adic. -/
theorem not_isFilteredLinearMap_lsmul_three_trivial_adic_span_two_int :
    ¬ Ideal.Filtration.IsFilteredLinearMap
      ((Ideal.span {(2 : ℤ)}).trivialFiltration (⊤ : Submodule ℤ ℤ))
      ((Ideal.span {(2 : ℤ)}).adicFiltration ℤ)
      (LinearMap.lsmul ℤ ℤ (3 : ℤ)) := by
  rw [Ideal.Filtration.isFilteredLinearMap_iff]
  intro h
  have h3 := h 1 (Submodule.mem_top : (1 : ℤ) ∈ _)
  rw [Submodule.mem_comap, LinearMap.lsmul_apply, smul_eq_mul, mul_one,
    Ideal.adicFiltration_ring_N, pow_one, Ideal.mem_span_singleton] at h3
  omega

/-- Over `ℤ`, the `(2)`-adic multiplicative filtration `fun n ↦ (2) ^ n` is proper. -/
theorem isProperFiltration_pow_span_two_int :
    IsProperFiltration (fun n : ℕ ↦ (Ideal.span {(2 : ℤ)}) ^ n) :=
  (isProperFiltration_pow_iff (Ideal.span {(2 : ℤ)})).mpr
    (Ideal.isPrime_span_singleton_of_prime Int.prime_two).ne_top

/-- Over `ℤ`, the `⊤`-adic multiplicative filtration `fun n ↦ ⊤ ^ n` is not proper. -/
theorem not_isProperFiltration_pow_top_int :
    ¬ IsProperFiltration (fun n : ℕ ↦ (⊤ : Ideal ℤ) ^ n) := by
  rw [isProperFiltration_pow_iff]; exact not_not.mpr rfl

/-- Over `ℤ`, the `(2)`-adic multiplicative filtration is `(2)`-stable. -/
theorem isStableMulFiltration_pow_span_two_int :
    IsStableMulFiltration (Ideal.span {(2 : ℤ)}) (fun n : ℕ ↦ (Ideal.span {(2 : ℤ)}) ^ n) :=
  inferInstance

/-- Over `ℤ`, the `⊤`-adic multiplicative filtration is not `⊥`-stable. -/
theorem not_isStableMulFiltration_bot_pow_top_int :
    ¬ IsStableMulFiltration (⊥ : Ideal ℤ) (fun n : ℕ ↦ (⊤ : Ideal ℤ) ^ n) := by
  rintro ⟨_, n₀, hn₀⟩
  have h := hn₀ n₀ le_rfl
  rw [← Ideal.one_eq_top, one_pow, one_pow, Ideal.one_eq_top, bot_mul] at h
  exact bot_ne_top h

/-- Over `ℤ`, the `(2)`-adic multiplicative filtration is Veronese-adic at `c = 1`. -/
theorem isVeroneseAdic_pow_span_two_int :
    IsVeroneseAdic (fun n : ℕ ↦ (Ideal.span {(2 : ℤ)}) ^ n) 1 :=
  isVeroneseAdic_pow (Ideal.span {(2 : ℤ)}) 1

/-- Shifted `(2)`-adic filtration on `ℤ`: `F 0 = ⊤` and `F n = (2 ^ (n + 1))` for `n ≥ 1`. -/
def shiftedTwoMulFiltration : ℕ → Ideal ℤ :=
  fun n ↦ if n = 0 then ⊤ else Ideal.span {((2 : ℤ) ^ (n + 1))}

/-- `Ideal.shiftedTwoMulFiltration` is a multiplicative ideal filtration on `ℤ`. -/
instance instIsMulFiltrationShiftedTwoMulFiltration :
    IsMulFiltration shiftedTwoMulFiltration :=
  isMulFiltration_of_succ_le (rfl)
    (fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · exact le_top
      · simp only [shiftedTwoMulFiltration, hn, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte, Ideal.span_singleton_le_span_singleton]
        exact ⟨2, by rw [pow_succ]⟩)
    (fun n m ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [shiftedTwoMulFiltration]
      · rcases eq_or_ne m 0 with rfl | hm
        · simp [shiftedTwoMulFiltration]
        · have hnm : n + m ≠ 0 := by omega
          simp only [shiftedTwoMulFiltration, hn, hm, hnm, ↓reduceIte,
            Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_span_singleton]
          exact ⟨2, by rw [← pow_add, ← pow_succ]; congr 1; omega⟩)

/-- `Ideal.shiftedTwoMulFiltration` on `ℤ` is not Veronese-adic at `c = 1`. -/
theorem not_isVeroneseAdic_shiftedTwoMulFiltration :
    ¬ IsVeroneseAdic shiftedTwoMulFiltration 1 := fun h ↦ by
  have h2 := (isVeroneseAdic_iff shiftedTwoMulFiltration 1).mp h 2
  simp only [shiftedTwoMulFiltration, mul_one, OfNat.ofNat_ne_zero, one_ne_zero, ↓reduceIte,
    Ideal.span_singleton_pow] at h2
  rcases Ideal.mem_span_singleton.mp (h2 ▸ Ideal.subset_span (Set.mem_singleton _)) with ⟨k, hk⟩
  omega

end Ideal

end NonVacuityWitnesses
