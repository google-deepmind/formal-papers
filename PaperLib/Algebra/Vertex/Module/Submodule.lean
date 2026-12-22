module

public import PaperLib.Algebra.Vertex.Module.Basic
public import PaperLib.Algebra.Vertex.Morphism.Quotient

import PaperLib.Algebra.Vertex.Borcherds.LieQuotient

/-!
# Vertex Submodules, Quotients, First Isomorphism Theorem, Irreducibility, and Annihilators

Submodule, quotient, irreducibility, and annihilator theory for modules over formal vertex algebras
(`PaperLib.Algebra.Vertex.FormalVertexModule`) over any commutative ring $R$:

- **Vertex submodules, quotients, and First Isomorphism Theorem**:
  `PaperLib.Algebra.Vertex.FormalVertexModule.IsSubmodule` characterizes mode-stable $R$-submodules
  $U \le M$, inducing vertex module structures on $U$ (`IsSubmodule.submodule`) and $M / U$
  (`IsSubmodule.quotient`) with canonical inclusion `IsSubmodule.subtypeHom`, quotient projection
  `IsSubmodule.mkHom`, universal quotient lift `IsSubmodule.lift`, and the First Isomorphism
  Theorems `PaperLib.Algebra.Vertex.FormalVertexModuleHom.quotientKerEquivRange`
  ($M_1 / \ker f \simeq \mathrm{im}\,f$) and
  `PaperLib.Algebra.Vertex.FormalVertexModuleHom.quotientKerEquivOfSurjective`
  ($M_1 / \ker f \simeq M_2$).
- **Irreducibility, Schur dichotomy, and ideal--submodule bridge**:
  `PaperLib.Algebra.Vertex.FormalVertexModule.IsIrreducible` yields the Schur dichotomy
  (`PaperLib.Algebra.Vertex.FormalVertexModuleHom.eq_zero_or_bijective_of_isIrreducible`), and over
  $\mathbb{Q}$-algebras links two-sided vertex ideals of $A$ with $T$-invariant submodules of
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule A` and simplicity
  (`PaperLib.Algebra.Vertex.FormalVertexAxioms.isSimple_of_isIrreducible_selfModule`), via
  `FormalVertexAxioms.isVertexIdeal_iff_isSubmodule_selfModule_and_translation`.
- **Annihilator vertex ideals and module descent**:
  `PaperLib.Algebra.Vertex.FormalVertexModule.annihilator` ($\mathrm{Ann}_V(M) = \ker Y_M$) is a
  two-sided vertex ideal containing $\lvert 0 \rangle$ iff $M$ is subsingleton, governing unique
  descent (`PaperLib.Algebra.Vertex.FormalVertexModule.descend`,
  `PaperLib.Algebra.Vertex.FormalVertexModule.le_annihilator_iff_exists_comap_mkHom`,
  `PaperLib.Algebra.Vertex.FormalVertexModule.annihilator_descend`) to $A / I$.
- **Differential-polynomial non-vacuity and separation witnesses**: Irreducibility of
  `(K, D).selfModule` over fields, reducibility of `(ℚ[X], d/dX).selfModule` and
  `(ℚ[X], 0).selfModule`, and an active annihilator / faithful descent witness on `ℚ[X] ⧸ (X)`.

## Main declarations

- `PaperLib.Algebra.Vertex.FormalVertexModule.IsSubmodule`,
  `PaperLib.Algebra.Vertex.FormalVertexModule.IsSubmodule.submodule`,
  `PaperLib.Algebra.Vertex.FormalVertexModule.IsSubmodule.subtypeHom`,
  `PaperLib.Algebra.Vertex.FormalVertexModule.IsSubmodule.quotient`,
  `PaperLib.Algebra.Vertex.FormalVertexModule.IsSubmodule.mkHom`,
  `PaperLib.Algebra.Vertex.FormalVertexModule.IsSubmodule.lift`.
- `PaperLib.Algebra.Vertex.FormalVertexModuleHom.rangeRestrict`,
  `PaperLib.Algebra.Vertex.FormalVertexModuleHom.quotientKerEquivRange`,
  `PaperLib.Algebra.Vertex.FormalVertexModuleHom.quotientKerEquivOfSurjective`,
  `PaperLib.Algebra.Vertex.FormalVertexModuleEquiv.isSubmodule_map_iff`.
- `PaperLib.Algebra.Vertex.FormalVertexModule.IsIrreducible`,
  `PaperLib.Algebra.Vertex.FormalVertexModuleHom.eq_zero_or_bijective_of_isIrreducible`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.isSimple_of_isIrreducible_selfModule`, and
  `FormalVertexAxioms.isVertexIdeal_iff_isSubmodule_selfModule_and_translation`.
- `PaperLib.Algebra.Vertex.FormalVertexModule.annihilator`,
  `PaperLib.Algebra.Vertex.FormalVertexModule.isVertexIdeal_annihilator`,
  `PaperLib.Algebra.Vertex.FormalVertexModule.vacuum_mem_annihilator_iff_subsingleton`,
  `PaperLib.Algebra.Vertex.FormalVertexModule.descend`,
  `PaperLib.Algebra.Vertex.FormalVertexModule.eq_descend`,
  `PaperLib.Algebra.Vertex.FormalVertexModule.le_annihilator_iff_exists_comap_mkHom`,
  `PaperLib.Algebra.Vertex.FormalVertexModule.annihilator_descend`,
  `PaperLib.Algebra.Vertex.FormalVertexModule.quotientSpanXZeroDerivationModuleRat`.
-/

public section

noncomputable section

open TauCeti VertexOperator
open scoped VertexOperator

namespace PaperLib.Algebra.Vertex
namespace FormalVertexModule

/-! ### 1. Vertex submodules and quotients -/

section SubmoduleAndQuotient
variable {R V M N : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {A : FormalVertexAxioms R V} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- An `R`-submodule `U ≤ M` is a vertex submodule of `W` if it is stable under all `a^M_{(n)}`. -/
def IsSubmodule (W : FormalVertexModule A M) (U : Submodule R M) : Prop :=
  ∀ (a : V) ⦃u : M⦄, u ∈ U → ∀ n : ℤ, ((W.field a)[[n]]) u ∈ U

/-- Definitional unfolding of `FormalVertexModule.IsSubmodule`. -/
lemma isSubmodule_def (W : FormalVertexModule A M) (U : Submodule R M) :
    W.IsSubmodule U = (∀ (a : V) ⦃u : M⦄, u ∈ U → ∀ n : ℤ, ((W.field a)[[n]]) u ∈ U) := by rfl

/-- Characterization of `FormalVertexModule.IsSubmodule` by mode stability on `U`. -/
@[grind =] theorem isSubmodule_iff {W : FormalVertexModule A M} {U : Submodule R M} :
    W.IsSubmodule U ↔ ∀ (a : V) ⦃u : M⦄, u ∈ U → ∀ n : ℤ, ((W.field a)[[n]]) u ∈ U := Iff.rfl

/-- The zero submodule `⊥` is a vertex submodule of every vertex module. -/
theorem isSubmodule_bot (W : FormalVertexModule A M) : W.IsSubmodule (⊥ : Submodule R M) := by
  intro a u hu n; rw [Submodule.mem_bot] at hu; subst hu; simp

/-- The full module `⊤` is a vertex submodule of every vertex module. -/
theorem isSubmodule_top (W : FormalVertexModule A M) : W.IsSubmodule (⊤ : Submodule R M) :=
  fun _ _ _ _ ↦ trivial

/-- Arbitrary intersections of vertex submodules are vertex submodules. -/
theorem isSubmodule_sInf {W : FormalVertexModule A M} {𝒮 : Set (Submodule R M)}
    (h𝒮 : ∀ U ∈ 𝒮, W.IsSubmodule U) : W.IsSubmodule (sInf 𝒮) :=
  fun a _ hu n ↦ Submodule.mem_sInf.mpr fun U hU ↦ h𝒮 U hU a (Submodule.mem_sInf.mp hu U hU) n

/-- Indexed intersections of vertex submodules are vertex submodules. -/
theorem isSubmodule_iInf {ι : Sort*} {W : FormalVertexModule A M}
    {U : ι → Submodule R M} (hU : ∀ i, W.IsSubmodule (U i)) : W.IsSubmodule (⨅ i, U i) := by
  intro a u hu n; simp only [Submodule.mem_iInf] at hu ⊢; exact fun i ↦ hU i a (hu i) n

namespace IsSubmodule
variable {W : FormalVertexModule A M} {W₂ : FormalVertexModule A N} {U U₁ U₂ : Submodule R M}

/-- Mode stability of a vertex submodule: `a^M_{(n)} u ∈ U` whenever `u ∈ U`. -/
theorem ncoeff_mem (hU : W.IsSubmodule U) (a : V) {u : M} (hu : u ∈ U) (n : ℤ) :
    ((W.field a)[[n]]) u ∈ U := hU a hu n

/-- Binary intersection `U₁ ⊓ U₂` of vertex submodules is a vertex submodule. -/
theorem inf (h₁ : W.IsSubmodule U₁) (h₂ : W.IsSubmodule U₂) : W.IsSubmodule (U₁ ⊓ U₂) :=
  fun a _ hu n ↦ ⟨h₁.ncoeff_mem a hu.1 n, h₂.ncoeff_mem a hu.2 n⟩

/-- Binary sum `U₁ ⊔ U₂` of vertex submodules is a vertex submodule. -/
theorem sup (h₁ : W.IsSubmodule U₁) (h₂ : W.IsSubmodule U₂) : W.IsSubmodule (U₁ ⊔ U₂) := by
  intro a u hu n; rcases Submodule.mem_sup.mp hu with ⟨x, hx, y, hy, rfl⟩
  rw [map_add]; exact Submodule.add_mem_sup (h₁.ncoeff_mem a hx n) (h₂.ncoeff_mem a hy n)

private def submoduleFieldLinear (hU : W.IsSubmodule U) : V →ₗ[R] VertexOperator R U where
  toFun a := VertexOperator.ofNcoeff
    (fun n ↦ ⟨⟨fun u ↦ ⟨((W.field a)[[n]]) u.val, hU.ncoeff_mem a u.property n⟩,
      fun _ _ ↦ by ext; simp⟩, fun _ _ ↦ by ext; simp⟩)
    fun u ↦ let ⟨K, hK⟩ := (W.field a).exists_forall_ncoeff_apply_eq_zero u.val
      ⟨K, fun n hn ↦ Subtype.ext (hK n hn)⟩
  map_add' _ _ := VertexOperator.ext_ncoeff fun _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (by simp)
  map_smul' _ _ := VertexOperator.ext_ncoeff fun _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (by simp)

/-- Induced `FormalVertexModule` structure on a vertex submodule `U ≤ M`. -/
def submodule (hU : W.IsSubmodule U) : FormalVertexModule A U :=
  W.ofInjectiveLinearMap U.subtype U.injective_subtype (submoduleFieldLinear hU) fun _ _ _ ↦ by
    simp [submoduleFieldLinear]

/-- Normalized field modes on `hU.submodule` agree with the ambient action on `M`. -/
@[simp, grind =] theorem coe_ncoeff_submodule_field_apply (hU : W.IsSubmodule U) (a : V) (n : ℤ)
    (u : U) : (((hU.submodule.field a)[[n]]) u : M) = ((W.field a)[[n]]) u.val := by
  simp [submodule, submoduleFieldLinear]

/-- Canonical injective homomorphism `U → M` from a vertex submodule into the ambient module. -/
def subtypeHom (hU : W.IsSubmodule U) : FormalVertexModuleHom hU.submodule W :=
  ⟨U.subtype, hU.coe_ncoeff_submodule_field_apply⟩

/-- The underlying linear map of `hU.subtypeHom` is `U.subtype`. -/
lemma subtypeHom_def (hU : W.IsSubmodule U) : hU.subtypeHom.toLinearMap = U.subtype := by rfl

/-- Applying `hU.subtypeHom` to `u : U` returns `(u : M)`. -/
@[simp, grind =] theorem subtypeHom_apply (hU : W.IsSubmodule U) (u : U) :
    hU.subtypeHom u = u.val := by rfl

/-- `subtypeHom` of a vertex submodule is injective. -/
theorem subtypeHom_injective (hU : W.IsSubmodule U) : Function.Injective hU.subtypeHom :=
  Subtype.coe_injective

/-- The range of `hU.subtypeHom` is `U`. -/
@[simp] theorem range_subtypeHom (hU : W.IsSubmodule U) :
    LinearMap.range hU.subtypeHom.toLinearMap = U := U.range_subtype

private def quotientFieldLinear (hU : W.IsSubmodule U) : V →ₗ[R] VertexOperator R (M ⧸ U) where
  toFun a := VertexOperator.ofNcoeff
    (fun n ↦ Submodule.mapQ U U ((W.field a)[[n]]) fun _ hu ↦ hU.ncoeff_mem a hu n) fun q ↦
      Submodule.Quotient.induction_on U q fun u ↦ by
        obtain ⟨K, hK⟩ := (W.field a).exists_forall_ncoeff_apply_eq_zero u
        refine ⟨K, fun n hn ↦ ?_⟩; change Submodule.Quotient.mk (((W.field a)[[n]]) u) = 0
        rw [hK n hn, Submodule.Quotient.mk_zero]
  map_add' _ _ := VertexOperator.ext_ncoeff fun _ ↦ LinearMap.ext fun q ↦
    Submodule.Quotient.induction_on U q fun _ ↦ by simp
  map_smul' _ _ := VertexOperator.ext_ncoeff fun _ ↦ LinearMap.ext fun q ↦
    Submodule.Quotient.induction_on U q fun _ ↦ by simp

/-- Quotient `FormalVertexModule` structure on `M ⧸ U` induced by a vertex submodule `U ≤ M`. -/
def quotient (hU : W.IsSubmodule U) : FormalVertexModule A (M ⧸ U) :=
  W.ofSurjectiveLinearMap U.mkQ (Submodule.mkQ_surjective U) (quotientFieldLinear hU) fun _ _ _ ↦ by
    simp [quotientFieldLinear]

/-- Normalized field modes on `hU.quotient` act on cosets via those of `W`. -/
@[simp, grind =] theorem ncoeff_quotient_field_mk (hU : W.IsSubmodule U) (a : V) (n : ℤ) (u : M) :
    ((hU.quotient.field a)[[n]]) (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk (((W.field a)[[n]]) u) := by
  simp [quotient, quotientFieldLinear]

/-- Canonical surjective quotient homomorphism `M → M ⧸ U` of vertex modules. -/
def mkHom (hU : W.IsSubmodule U) : FormalVertexModuleHom W hU.quotient :=
  ⟨U.mkQ, fun a n u ↦ (hU.ncoeff_quotient_field_mk a n u).symm⟩

/-- The underlying linear map of `hU.mkHom` is `U.mkQ`. -/
lemma mkHom_def (hU : W.IsSubmodule U) : hU.mkHom.toLinearMap = U.mkQ := by rfl

/-- Applying `hU.mkHom` to `u : M` yields the coset `Submodule.Quotient.mk u`. -/
@[simp, grind =] theorem mkHom_apply (hU : W.IsSubmodule U) (u : M) :
    hU.mkHom u = Submodule.Quotient.mk u := by rfl

/-- The quotient projection `hU.mkHom` onto `M ⧸ U` is surjective. -/
theorem mkHom_surjective (hU : W.IsSubmodule U) : Function.Surjective hU.mkHom :=
  Submodule.Quotient.mk_surjective U

/-- The kernel of `hU.mkHom` is `U`. -/
@[simp] theorem ker_mkHom (hU : W.IsSubmodule U) : LinearMap.ker hU.mkHom.toLinearMap = U :=
  Submodule.ker_mkQ U

/-- Universal quotient lift: `f : W → W₂` vanishing on `U` factors through `M ⧸ U`. -/
def lift (hU : W.IsSubmodule U) (f : FormalVertexModuleHom W W₂)
    (hf : U ≤ LinearMap.ker f.toLinearMap) : FormalVertexModuleHom hU.quotient W₂ where
  toLinearMap := U.liftQ f.toLinearMap hf
  map_ncoeff' a n q := Submodule.Quotient.induction_on U q fun u ↦ by
    rw [hU.ncoeff_quotient_field_mk]; exact f.map_ncoeff a n u

/-- The underlying linear map of `hU.lift f hf` is `U.liftQ f.toLinearMap hf`. -/
lemma lift_def (hU : W.IsSubmodule U) (f : FormalVertexModuleHom W W₂)
    (hf : U ≤ LinearMap.ker f.toLinearMap) :
    (hU.lift f hf).toLinearMap = U.liftQ f.toLinearMap hf := by rfl

/-- Evaluating `hU.lift f hf` on a coset `Submodule.Quotient.mk u` returns `f u`. -/
@[simp, grind =] theorem lift_mk (hU : W.IsSubmodule U) (f : FormalVertexModuleHom W W₂)
    (hf : U ≤ LinearMap.ker f.toLinearMap) (u : M) :
    hU.lift f hf (Submodule.Quotient.mk u) = f u := by rfl

/-- Composing `hU.lift f hf` with `hU.mkHom` recovers `f`. -/
@[simp] theorem lift_comp_mkHom (hU : W.IsSubmodule U) (f : FormalVertexModuleHom W W₂)
    (hf : U ≤ LinearMap.ker f.toLinearMap) : (hU.lift f hf).comp hU.mkHom = f := by
  ext u; simp

/-- Uniqueness of the universal quotient module morphism `hU.lift`. -/
theorem lift_unique (hU : W.IsSubmodule U) (f : FormalVertexModuleHom W W₂)
    (hf : U ≤ LinearMap.ker f.toLinearMap) {g : FormalVertexModuleHom hU.quotient W₂}
    (hg : g.comp hU.mkHom = f) : g = hU.lift f hf := by
  ext q; refine Submodule.Quotient.induction_on U q fun u ↦ ?_; simpa using DFunLike.congr_fun hg u

/-- `hU.lift f hf` is injective if and only if `ker f = U`. -/
theorem injective_lift_iff (hU : W.IsSubmodule U) (f : FormalVertexModuleHom W W₂)
    (hf : U ≤ LinearMap.ker f.toLinearMap) :
    Function.Injective (hU.lift f hf) ↔ LinearMap.ker f.toLinearMap = U := by
  refine ⟨fun hinj ↦ le_antisymm (fun u hu ↦ ?_) hf, fun heq q₁ q₂ ↦ ?_⟩
  · rw [LinearMap.mem_ker, FormalVertexModuleHom.coe_toLinearMap] at hu
    exact (Submodule.Quotient.mk_eq_zero U).mp
      (hinj (show hU.lift f hf (Submodule.Quotient.mk u) = hU.lift f hf 0 by simp [hu]))
  · refine Submodule.Quotient.induction_on U q₁ fun u₁ ↦
      Submodule.Quotient.induction_on U q₂ fun u₂ hq ↦ (Submodule.Quotient.eq U).mpr ?_
    rw [← heq, LinearMap.mem_ker, FormalVertexModuleHom.coe_toLinearMap, map_sub, sub_eq_zero]
    simpa using hq
end IsSubmodule
end SubmoduleAndQuotient
end FormalVertexModule

namespace FormalVertexModuleHom
section SubmoduleAndFirstIso
variable {R V M₁ M₂ : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {A : FormalVertexAxioms R V} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  {W₁ : FormalVertexModule A M₁} {W₂ : FormalVertexModule A M₂}

/-- Preimage of a vertex submodule along a module homomorphism is a vertex submodule. -/
theorem isSubmodule_comap (f : FormalVertexModuleHom W₁ W₂) {U : Submodule R M₂}
    (hU : W₂.IsSubmodule U) : W₁.IsSubmodule (U.comap f.toLinearMap) := by
  intro a u hu n; simp only [Submodule.mem_comap, coe_toLinearMap, f.map_ncoeff] at hu ⊢
  exact hU.ncoeff_mem a hu n

/-- Image of a vertex submodule along a module homomorphism is a vertex submodule. -/
theorem isSubmodule_map (f : FormalVertexModuleHom W₁ W₂) {U : Submodule R M₁}
    (hU : W₁.IsSubmodule U) : W₂.IsSubmodule (U.map f.toLinearMap) := by
  rintro a _ ⟨u, hu, rfl⟩ n; exact ⟨((W₁.field a)[[n]]) u, hU.ncoeff_mem a hu n, f.map_ncoeff a n u⟩

/-- The kernel of every formal vertex module homomorphism is a vertex submodule. -/
theorem isSubmodule_ker (f : FormalVertexModuleHom W₁ W₂) :
    W₁.IsSubmodule (LinearMap.ker f.toLinearMap) := f.isSubmodule_comap W₂.isSubmodule_bot

/-- The range of every formal vertex module homomorphism is a vertex submodule. -/
theorem isSubmodule_range (f : FormalVertexModuleHom W₁ W₂) :
    W₂.IsSubmodule (LinearMap.range f.toLinearMap) := by
  rw [← Submodule.map_top]; exact f.isSubmodule_map W₁.isSubmodule_top

/-- Corestriction of a `FormalVertexModuleHom` onto its image vertex submodule. -/
def rangeRestrict (f : FormalVertexModuleHom W₁ W₂) :
    FormalVertexModuleHom W₁ f.isSubmodule_range.submodule :=
  ⟨f.toLinearMap.rangeRestrict, fun _ _ _ ↦ Subtype.ext (by simp)⟩

/-- The underlying linear map of `f.rangeRestrict` is `f.toLinearMap.rangeRestrict`. -/
lemma rangeRestrict_def (f : FormalVertexModuleHom W₁ W₂) :
    f.rangeRestrict.toLinearMap = f.toLinearMap.rangeRestrict := by rfl

/-- Evaluating `f.rangeRestrict` in the ambient module `M₂` agrees with `f`. -/
@[simp, grind =] theorem coe_rangeRestrict_apply (f : FormalVertexModuleHom W₁ W₂) (u : M₁) :
    (f.rangeRestrict u : M₂) = f u := by rfl

/-- `f.rangeRestrict` is surjective. -/
theorem rangeRestrict_surjective (f : FormalVertexModuleHom W₁ W₂) :
    Function.Surjective f.rangeRestrict := f.toLinearMap.surjective_rangeRestrict

/-- Composing the image inclusion with `f.rangeRestrict` recovers `f`. -/
@[simp] theorem subtypeHom_comp_rangeRestrict (f : FormalVertexModuleHom W₁ W₂) :
    f.isSubmodule_range.subtypeHom.comp f.rangeRestrict = f := by ext u; simp

/-- **First Isomorphism Theorem for formal vertex modules**: `M₁ ⧸ ker f ≃ im f`. -/
def quotientKerEquivRange (f : FormalVertexModuleHom W₁ W₂) :
    FormalVertexModuleEquiv f.isSubmodule_ker.quotient f.isSubmodule_range.submodule where
  toLinearEquiv := f.toLinearMap.quotKerEquivRange
  map_ncoeff' a n q := Submodule.Quotient.induction_on _ q fun u ↦ Subtype.ext <| by
    rw [f.isSubmodule_ker.ncoeff_quotient_field_mk]; simp

/-- The underlying linear equivalence of `f.quotientKerEquivRange` is
`f.toLinearMap.quotKerEquivRange`. -/
lemma quotientKerEquivRange_def (f : FormalVertexModuleHom W₁ W₂) :
    f.quotientKerEquivRange.toLinearEquiv = f.toLinearMap.quotKerEquivRange := by rfl

/-- Applying `f.quotientKerEquivRange` to a coset gives `f.rangeRestrict u`. -/
@[simp, grind =] theorem quotientKerEquivRange_mk (f : FormalVertexModuleHom W₁ W₂) (u : M₁) :
    f.quotientKerEquivRange (Submodule.Quotient.mk u) = f.rangeRestrict u := by rfl

/-- Evaluating `f.quotientKerEquivRange` on a coset representative yields `f u` in `M₂`. -/
@[grind =] theorem coe_quotientKerEquivRange_mk (f : FormalVertexModuleHom W₁ W₂) (u : M₁) :
    (f.quotientKerEquivRange (Submodule.Quotient.mk u) : M₂) = f u := by rfl

/-- Applying the inverse of `f.quotientKerEquivRange` to `f.rangeRestrict u` returns the coset
of `u`. -/
@[simp] theorem quotientKerEquivRange_symm_rangeRestrict (f : FormalVertexModuleHom W₁ W₂)
    (u : M₁) : f.quotientKerEquivRange.symm (f.rangeRestrict u) = Submodule.Quotient.mk u :=
  f.quotientKerEquivRange.symm_apply_apply (Submodule.Quotient.mk u)

/-- **First Isomorphism Theorem for surjective module homomorphisms**: `M₁ ⧸ ker f ≃ M₂`. -/
def quotientKerEquivOfSurjective (f : FormalVertexModuleHom W₁ W₂)
    (hf : Function.Surjective f) : FormalVertexModuleEquiv f.isSubmodule_ker.quotient W₂ where
  toLinearEquiv := f.toLinearMap.quotKerEquivOfSurjective hf
  map_ncoeff' a n q := Submodule.Quotient.induction_on _ q fun u ↦ by
    rw [f.isSubmodule_ker.ncoeff_quotient_field_mk]; exact f.map_ncoeff a n u

/-- The underlying linear equivalence of `f.quotientKerEquivOfSurjective hf` is
`f.toLinearMap.quotKerEquivOfSurjective hf`. -/
lemma quotientKerEquivOfSurjective_def (f : FormalVertexModuleHom W₁ W₂)
    (hf : Function.Surjective f) :
    (f.quotientKerEquivOfSurjective hf).toLinearEquiv =
      f.toLinearMap.quotKerEquivOfSurjective hf := by rfl

/-- Applying `f.quotientKerEquivOfSurjective hf` to a coset returns `f u`. -/
@[simp, grind =] theorem quotientKerEquivOfSurjective_mk (f : FormalVertexModuleHom W₁ W₂)
    (hf : Function.Surjective f) (u : M₁) :
    f.quotientKerEquivOfSurjective hf (Submodule.Quotient.mk u) = f u := by rfl

/-- Applying the inverse of `f.quotientKerEquivOfSurjective hf` to `f u` returns the coset
of `u`. -/
@[simp, grind =] theorem quotientKerEquivOfSurjective_symm_apply (f : FormalVertexModuleHom W₁ W₂)
    (hf : Function.Surjective f) (u : M₁) :
    (f.quotientKerEquivOfSurjective hf).symm (f u) = Submodule.Quotient.mk u :=
  (f.quotientKerEquivOfSurjective hf).symm_apply_apply (Submodule.Quotient.mk u)
end SubmoduleAndFirstIso
end FormalVertexModuleHom

namespace FormalVertexModuleEquiv
section Submodule
variable {R V M₁ M₂ : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {A : FormalVertexAxioms R V} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  {W₁ : FormalVertexModule A M₁} {W₂ : FormalVertexModule A M₂}

/-- Formal vertex module equivalences preserve and reflect vertex submodules under pushforward. -/
theorem isSubmodule_map_iff (e : FormalVertexModuleEquiv W₁ W₂) {U : Submodule R M₁} :
    W₂.IsSubmodule (U.map e.toLinearEquiv.toLinearMap) ↔ W₁.IsSubmodule U := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    rw [← e.toFormalVertexModuleHom_def]; exact e.toFormalVertexModuleHom.isSubmodule_map h⟩
  have hcomap := e.toFormalVertexModuleHom.isSubmodule_comap h
  rwa [toFormalVertexModuleHom_def, Submodule.comap_map_eq_of_injective e.injective] at hcomap
end Submodule
end FormalVertexModuleEquiv

namespace FormalVertexModule

/-! ### 2. Irreducible modules, Schur dichotomy, and ideal--submodule bridge -/

section Irreducible
variable {R V M N : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {A : FormalVertexAxioms R V} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- A module `W` over `A` is irreducible if `M` is nontrivial and its only vertex submodules are
`⊥` and `⊤`. -/
def IsIrreducible (W : FormalVertexModule A M) : Prop :=
  Nontrivial M ∧ ∀ U : Submodule R M, W.IsSubmodule U → U = ⊥ ∨ U = ⊤

/-- Definitional unfolding of `FormalVertexModule.IsIrreducible`. -/
lemma isIrreducible_def (W : FormalVertexModule A M) :
    W.IsIrreducible = (Nontrivial M ∧ ∀ U : Submodule R M, W.IsSubmodule U → U = ⊥ ∨ U = ⊤) := by
  rfl

/-- Characterization of `FormalVertexModule.IsIrreducible` by nontriviality and trivial submodule
lattice. -/
@[grind =] theorem isIrreducible_iff {W : FormalVertexModule A M} :
    W.IsIrreducible ↔ Nontrivial M ∧ ∀ U : Submodule R M, W.IsSubmodule U → U = ⊥ ∨ U = ⊤ := by rfl

/-- No vertex module on a subsingleton carrier is irreducible. -/
theorem not_isIrreducible_of_subsingleton [Subsingleton M] (W : FormalVertexModule A M) :
    ¬ W.IsIrreducible := fun h ↦
  by have : Nontrivial M := h.1; exact false_of_nontrivial_of_subsingleton M

namespace IsIrreducible
variable {W : FormalVertexModule A M}
/-- The underlying `R`-module of an irreducible vertex module is nontrivial. -/
theorem nontrivial (hW : W.IsIrreducible) : Nontrivial M := hW.1

/-- Every vertex submodule of an irreducible vertex module is `⊥` or `⊤`. -/
theorem eq_bot_or_eq_top (hW : W.IsIrreducible) {U : Submodule R M} (hU : W.IsSubmodule U) :
    U = ⊥ ∨ U = ⊤ := hW.2 U hU
end IsIrreducible

private lemma isIrreducible_of_equiv {W₁ : FormalVertexModule A M} {W₂ : FormalVertexModule A N}
    (e : FormalVertexModuleEquiv W₁ W₂) (hW₁ : W₁.IsIrreducible) : W₂.IsIrreducible := by
  have : Nontrivial M := hW₁.nontrivial
  refine ⟨e.symm.toEquiv.nontrivial, fun U hU ↦ ?_⟩
  rcases hW₁.eq_bot_or_eq_top (e.toFormalVertexModuleHom.isSubmodule_comap hU) with hbot | htop
  · left; rw [eq_bot_iff]; intro y hy; obtain ⟨x, rfl⟩ := EquivLike.surjective e y
    have hx : x ∈ (⊥ : Submodule R M) := by
      rw [← hbot, Submodule.mem_comap, FormalVertexModuleHom.coe_toLinearMap,
        FormalVertexModuleEquiv.coe_toFormalVertexModuleHom]
      exact hy
    rw [Submodule.mem_bot] at hx ⊢; simp [hx]
  · right; rw [eq_top_iff]; intro y _; obtain ⟨x, rfl⟩ := EquivLike.surjective e y
    have hx : x ∈ (⊤ : Submodule R M) := trivial
    rw [← htop, Submodule.mem_comap, FormalVertexModuleHom.coe_toLinearMap,
      FormalVertexModuleEquiv.coe_toFormalVertexModuleHom] at hx
    exact hx
end Irreducible
end FormalVertexModule

namespace FormalVertexModuleEquiv
section Irreducible
variable {R V M N : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {A : FormalVertexAxioms R V} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Formal vertex module equivalences preserve and reflect irreducibility. -/
theorem isIrreducible_iff {W₁ : FormalVertexModule A M}
    {W₂ : FormalVertexModule A N} (e : FormalVertexModuleEquiv W₁ W₂) :
    W₁.IsIrreducible ↔ W₂.IsIrreducible :=
  ⟨FormalVertexModule.isIrreducible_of_equiv e, FormalVertexModule.isIrreducible_of_equiv e.symm⟩
end Irreducible
end FormalVertexModuleEquiv

namespace FormalVertexModuleHom
section Irreducible
variable {R V M N : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {A : FormalVertexAxioms R V} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Every nonzero homomorphism out of an irreducible vertex module is injective. -/
theorem injective_of_isIrreducible
    {W₁ : FormalVertexModule A M} {W₂ : FormalVertexModule A N}
    (hW₁ : W₁.IsIrreducible) {f : FormalVertexModuleHom W₁ W₂} (hf : f ≠ 0) :
    Function.Injective f := by
  rw [← FormalVertexModuleHom.coe_toLinearMap, ← LinearMap.ker_eq_bot]
  rcases hW₁.eq_bot_or_eq_top f.isSubmodule_ker with hbot | htop; · exact hbot
  exact absurd (FormalVertexModuleHom.ext fun u ↦ by
    simpa using show u ∈ LinearMap.ker f.toLinearMap by simp [htop]) hf

/-- Every nonzero homomorphism into an irreducible vertex module is surjective. -/
theorem surjective_of_isIrreducible
    {W₁ : FormalVertexModule A M} {W₂ : FormalVertexModule A N}
    (hW₂ : W₂.IsIrreducible) {f : FormalVertexModuleHom W₁ W₂} (hf : f ≠ 0) :
    Function.Surjective f := by
  rw [← FormalVertexModuleHom.coe_toLinearMap, ← LinearMap.range_eq_top]
  rcases hW₂.eq_bot_or_eq_top f.isSubmodule_range with hbot | htop; swap; · exact htop
  exact absurd (FormalVertexModuleHom.toLinearMap_injective (LinearMap.range_eq_bot.mp hbot)) hf

/-- **Schur Dichotomy**: any morphism between irreducible vertex modules is `0` or bijective. -/
theorem eq_zero_or_bijective_of_isIrreducible
    {W₁ : FormalVertexModule A M} {W₂ : FormalVertexModule A N}
    (hW₁ : W₁.IsIrreducible) (hW₂ : W₂.IsIrreducible) (f : FormalVertexModuleHom W₁ W₂) :
    f = 0 ∨ Function.Bijective f := by
  by_cases hf : f = 0; · exact Or.inl hf
  exact Or.inr ⟨f.injective_of_isIrreducible hW₁ hf, f.surjective_of_isIrreducible hW₂ hf⟩
end Irreducible
end FormalVertexModuleHom

section IdealBridge
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Over a `ℚ`-algebra `R`, any vertex ideal `I` of `A` is a submodule of
`FormalVertexAxioms.selfModule A`. -/
theorem FormalVertexAxioms.IsVertexIdeal.isSubmodule_selfModule [Algebra ℚ R]
    {A : FormalVertexAxioms R V} {I : Submodule R V} (hI : A.IsVertexIdeal I) :
    (FormalVertexAxioms.selfModule A).IsSubmodule I := fun a _ hx n ↦ by
  rw [FormalVertexAxioms.selfModule_field]; exact hI.ncoeff_right_mem a hx n

/-- Over a `ℚ`-algebra `R`, `I` is a vertex ideal iff `I` is a `T`-invariant submodule of `A`. -/
theorem FormalVertexAxioms.isVertexIdeal_iff_isSubmodule_selfModule_and_translation
    [Algebra ℚ R] (A : FormalVertexAxioms R V) (I : Submodule R V) :
    A.IsVertexIdeal I ↔
      (FormalVertexAxioms.selfModule A).IsSubmodule I ∧ ∀ ⦃x : V⦄, x ∈ I → A.translation x ∈ I := by
  refine ⟨fun hI ↦ ⟨FormalVertexAxioms.IsVertexIdeal.isSubmodule_selfModule hI,
    fun _ hx ↦ hI.translation_mem hx⟩, ?_⟩
  rintro ⟨hI, hT⟩; rw [TauCeti.FormalVertexAxioms.isVertexIdeal_iff]; intro a x hx n
  have hImode : ∀ (b : V) ⦃y : V⦄, y ∈ I → ∀ k : ℤ, ((A.field b)[[k]]) y ∈ I := by
    intro b y hy k; simpa [FormalVertexAxioms.selfModule_field] using hI b hy k
  refine ⟨hImode a hx n, ?_⟩
  obtain ⟨M, hM⟩ := (A.field a).exists_forall_ncoeff_apply_eq_zero x
  have hpow (k : ℕ) : ∀ {y : V}, y ∈ I → (A.translation ^ k) y ∈ I := by
    induction k with
    | zero => intro _ hy; exact hy
    | succ k ih => intro _ hy; rw [pow_succ', mul_apply_eq_comp]; exact hT (ih hy)
  rw [A.ncoeff_apply_eq_sum_translation_pow x a n (M := M + n.natAbs) fun _ _ ↦ hM _ (by omega)]
  refine Submodule.sum_mem I fun j _ ↦ ?_; rw [← Int.cast_smul_eq_zsmul R]
  exact I.smul_mem _ (I.smul_mem _ (hpow j (hImode a hx (n + j))))

/-- Over a `ℚ`-algebra `R`, if `FormalVertexAxioms.selfModule A` is irreducible, then `A` is
simple. -/
theorem FormalVertexAxioms.isSimple_of_isIrreducible_selfModule [Algebra ℚ R]
    {A : FormalVertexAxioms R V} (h : (FormalVertexAxioms.selfModule A).IsIrreducible) :
    A.IsSimple :=
  TauCeti.FormalVertexAxioms.isSimple_iff.mpr
    ⟨h.nontrivial, fun _ hI ↦
      h.eq_bot_or_eq_top (FormalVertexAxioms.IsVertexIdeal.isSubmodule_selfModule hI)⟩
end IdealBridge

/-! ### 3. Annihilator vertex ideals and module descent along vertex ideals -/

namespace FormalVertexModule
section AnnihilatorAndDescent
variable {R V V' M N : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']
  {A : FormalVertexAxioms R V} {A' : FormalVertexAxioms R V'}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The annihilator `Ann_V(M) = ker Y_M` of a vertex module `W : FormalVertexModule A M` in `V`. -/
def annihilator (W : FormalVertexModule A M) : Submodule R V := LinearMap.ker W.field

/-- Definitional unfolding of `FormalVertexModule.annihilator`. -/
lemma annihilator_def (W : FormalVertexModule A M) : W.annihilator = LinearMap.ker W.field := by rfl

/-- Membership in `W.annihilator` means all normalized modes `(W.field a)[[n]]` vanish. -/
@[grind =] theorem mem_annihilator_iff {W : FormalVertexModule A M} {a : V} :
    a ∈ W.annihilator ↔ ∀ n : ℤ, (W.field a)[[n]] = 0 := by
  rw [annihilator_def, LinearMap.mem_ker, VertexOperator.ext_ncoeff_iff]; simp

/-- **Annihilator Ideal Theorem (part 1)**: `W.annihilator` is a two-sided vertex ideal of `A`. -/
theorem isVertexIdeal_annihilator (W : FormalVertexModule A M) :
    A.IsVertexIdeal W.annihilator := by
  rw [TauCeti.FormalVertexAxioms.isVertexIdeal_iff]
  intro a x hx n; have hx0 : W.field x = 0 := hx
  exact ⟨show W.field (((A.field a)[[n]]) x) = 0 by rw [W.field_ncoeff_apply, hx0, map_zero],
    show W.field (((A.field x)[[n]]) a) = 0 by
      rw [W.field_ncoeff_apply, hx0, map_zero, LinearMap.zero_apply]⟩

/-- The annihilator of any vertex module is invariant under `A.translation`. -/
theorem translation_mem_annihilator (W : FormalVertexModule A M) {x : V}
    (hx : x ∈ W.annihilator) : A.translation x ∈ W.annihilator :=
  TauCeti.FormalVertexAxioms.IsVertexIdeal.translation_mem W.isVertexIdeal_annihilator hx

/-- **Annihilator Ideal Theorem (part 2)**: `A.vacuum ∈ W.annihilator ↔ Subsingleton M`. -/
theorem vacuum_mem_annihilator_iff_subsingleton (W : FormalVertexModule A M) :
    A.vacuum ∈ W.annihilator ↔ Subsingleton M := by
  rw [mem_annihilator_iff]
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun _ _ ↦ LinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩
  have h1 := LinearMap.congr_fun (h (-1)) x; have h2 := LinearMap.congr_fun (h (-1)) y
  rw [W.ncoeff_neg_one_field_vacuum, one_apply_eq_self, LinearMap.zero_apply] at h1 h2
  exact h1.trans h2.symm

/-- On any nontrivial `A`-module `W`, `A.vacuum ∉ W.annihilator`. -/
theorem vacuum_notMem_annihilator [Nontrivial M] (W : FormalVertexModule A M) :
    A.vacuum ∉ W.annihilator :=
  W.vacuum_mem_annihilator_iff_subsingleton.not.mpr (not_subsingleton M)

/-- The annihilator of a vertex module on a subsingleton carrier is `⊤`. -/
@[simp] theorem annihilator_eq_top_of_subsingleton [Subsingleton M] (W : FormalVertexModule A M) :
    W.annihilator = ⊤ :=
  (TauCeti.FormalVertexAxioms.IsVertexIdeal.vacuum_mem_iff_eq_top W.isVertexIdeal_annihilator).mp
    (W.vacuum_mem_annihilator_iff_subsingleton.mpr inferInstance)

/-- Over a `ℚ`-algebra `R`, the canonical adjoint module `FormalVertexAxioms.selfModule A` is
faithful (`annihilator = ⊥`). -/
@[simp] theorem annihilator_selfModule [Algebra ℚ R] (A : FormalVertexAxioms R V) :
    (FormalVertexAxioms.selfModule A).annihilator = ⊥ := by
  rw [annihilator_def, FormalVertexAxioms.selfModule_field, LinearMap.ker_eq_bot]
  exact A.field_injective

/-- The annihilator of a pullback module `W.comap f` is the preimage of `W.annihilator`
under `f`. -/
@[simp] theorem annihilator_comap (f : FormalVertexHom A' A) (W : FormalVertexModule A M) :
    (W.comap f).annihilator = W.annihilator.comap f.toLinearMap := by
  rw [annihilator_def, annihilator_def, comap_def]
  exact LinearMap.ker_comp f.toLinearMap W.field

/-- **Module Descent**: for `I ≤ W.annihilator`, `W` descends to an `hI.quotient`-module. -/
def descend (W : FormalVertexModule A M) {I : Submodule R V} (hI : A.IsVertexIdeal I)
    (h : I ≤ W.annihilator) : FormalVertexModule hI.quotient M where
  field := I.liftQ W.field h
  field_vacuum := by rw [hI.quotient_vacuum]; exact W.field_vacuum
  field_translation q := Submodule.Quotient.induction_on I q fun a ↦ by
    rw [hI.quotient_translation_mk]; exact W.field_translation a
  exists_isLocalOfOrder q₁ q₂ := Submodule.Quotient.induction_on I q₁ fun a ↦
    Submodule.Quotient.induction_on I q₂ fun b ↦ W.exists_isLocalOfOrder a b
  field_ncoeff_apply q₁ q₂ n := Submodule.Quotient.induction_on I q₁ fun a ↦
    Submodule.Quotient.induction_on I q₂ fun b ↦ by
      rw [hI.ncoeff_quotient_field_mk]; exact W.field_ncoeff_apply a b n

/-- The state--field map of `W.descend hI h` evaluates on cosets via `W.field`. -/
@[simp, grind =] theorem descend_field_mk (W : FormalVertexModule A M) {I : Submodule R V}
    (hI : A.IsVertexIdeal I) (h : I ≤ W.annihilator) (a : V) :
    (W.descend hI h).field (Submodule.Quotient.mk a) = W.field a := by rfl

/-- Pulling back the descended module `W.descend hI h` along `hI.mkHom` recovers `W`. -/
@[simp] theorem comap_mkHom_descend (W : FormalVertexModule A M) {I : Submodule R V}
    (hI : A.IsVertexIdeal I) (h : I ≤ W.annihilator) : (W.descend hI h).comap hI.mkHom = W :=
  ext <| LinearMap.ext fun _ ↦ by simp

/-- Uniqueness of module descent along `hI.mkHom : A → hI.quotient`. -/
theorem eq_descend (W : FormalVertexModule A M) {I : Submodule R V} (hI : A.IsVertexIdeal I)
    (h : I ≤ W.annihilator) {Wbar : FormalVertexModule hI.quotient M}
    (hWbar : Wbar.comap hI.mkHom = W) : Wbar = W.descend hI h :=
  ext <| LinearMap.ext fun q ↦ Submodule.Quotient.induction_on I q fun a ↦ by
    calc Wbar.field (Submodule.Quotient.mk a) = (Wbar.comap hI.mkHom).field a := by simp
      _ = W.field a := by rw [hWbar]
      _ = (W.descend hI h).field (Submodule.Quotient.mk a) := by simp

/-- **Two-way Descent Criterion**: `I ≤ W.annihilator` iff `W` is pulled back along `hI.mkHom`. -/
theorem le_annihilator_iff_exists_comap_mkHom (W : FormalVertexModule A M) {I : Submodule R V}
    (hI : A.IsVertexIdeal I) :
    I ≤ W.annihilator ↔ ∃ Wbar : FormalVertexModule hI.quotient M, Wbar.comap hI.mkHom = W := by
  refine ⟨fun h ↦ ⟨W.descend hI h, W.comap_mkHom_descend hI h⟩, ?_⟩
  rintro ⟨Wbar, rfl⟩ x hx
  rw [annihilator_comap, Submodule.mem_comap, FormalVertexHom.coe_toLinearMap, hI.mkHom_apply,
    (Submodule.Quotient.mk_eq_zero I).mpr hx]
  exact Wbar.annihilator.zero_mem

/-- **Annihilator of Descended Module**: `(W.descend hI h).annihilator = W.annihilator / I`. -/
theorem annihilator_descend (W : FormalVertexModule A M) {I : Submodule R V}
    (hI : A.IsVertexIdeal I) (h : I ≤ W.annihilator) :
    (W.descend hI h).annihilator = W.annihilator.map hI.mkHom.toLinearMap := by
  ext q; refine Submodule.Quotient.induction_on I q fun a ↦ ⟨fun hq ↦ ?_, ?_⟩
  · refine Submodule.mem_map.mpr ⟨a, ?_, by simp⟩; rw [mem_annihilator_iff] at hq ⊢; simpa using hq
  · rintro ⟨b, hb, hmk⟩; rw [FormalVertexHom.coe_toLinearMap, hI.mkHom_apply] at hmk
    have hba : b - a ∈ W.annihilator := h ((Submodule.Quotient.eq I).mp hmk)
    have ha : a ∈ W.annihilator := by simpa using W.annihilator.sub_mem hb hba
    rw [mem_annihilator_iff] at ha ⊢; simpa using ha

/-- The preimage of `(W.descend hI h).annihilator` under `hI.mkHom` is `W.annihilator`. -/
@[simp] theorem comap_mkHom_annihilator_descend (W : FormalVertexModule A M) {I : Submodule R V}
    (hI : A.IsVertexIdeal I) (h : I ≤ W.annihilator) :
    (W.descend hI h).annihilator.comap hI.mkHom.toLinearMap = W.annihilator := by
  rw [← annihilator_comap, comap_mkHom_descend]

/-- Descending `W` modulo its full annihilator `W.annihilator` produces a faithful module. -/
@[simp] theorem annihilator_descend_self (W : FormalVertexModule A M) :
    (W.descend W.isVertexIdeal_annihilator le_rfl).annihilator = ⊥ := by
  rw [annihilator_descend, TauCeti.FormalVertexAxioms.IsVertexIdeal.mkHom_def,
    Submodule.mkQ_map_self]
end AnnihilatorAndDescent
end FormalVertexModule

namespace FormalVertexModuleEquiv
section Annihilator
variable {R V M N : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {A : FormalVertexAxioms R V} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Equivalent vertex modules have identical annihilators in `V`. -/
theorem annihilator_eq {W₁ : FormalVertexModule A M} {W₂ : FormalVertexModule A N}
    (e : FormalVertexModuleEquiv W₁ W₂) : W₁.annihilator = W₂.annihilator := by
  ext a; simp only [FormalVertexModule.mem_annihilator_iff]
  refine ⟨fun h n ↦ LinearMap.ext fun y ↦ ?_, fun h n ↦ LinearMap.ext fun x ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := EquivLike.surjective e y
    rw [← e.map_ncoeff, h n, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
  · apply EquivLike.injective e
    rw [e.map_ncoeff, h n, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
end Annihilator
end FormalVertexModuleEquiv

/-! ### 4. Non-vacuity and separation witnesses on differential polynomial modules -/

namespace FormalVertexModule
section PolynomialWitnesses
open Polynomial

/-- Faithful irreducibility witness: `(K, D).selfModule` is irreducible for any derivation `D` on a
field `K` over a `ℚ`-algebra `R` (e.g. `D = 0` on `ℚ` or `d/dX` on `RatFunc ℚ`). -/
theorem isIrreducible_selfModule_derivation_field {R K : Type*} [CommRing R] [Algebra ℚ R]
    [Field K] [Algebra R K] [Algebra ℚ K] (D : Derivation R K K) :
    (FormalVertexAxioms.selfModule (Derivation.formalVertexAxioms D)).IsIrreducible := by
  rw [isIrreducible_iff]; refine ⟨inferInstance, fun U hU ↦ ?_⟩
  rw [or_iff_not_imp_left]; intro hbot
  obtain ⟨r, hrU, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have h1 : (1 : K) ∈ U := by
    simpa [FormalVertexAxioms.selfModule_field,
      Derivation.ncoeff_neg_one_formalVertexAxioms_field_apply, inv_mul_cancel₀ hr0] using
      hU.ncoeff_mem r⁻¹ hrU (-1)
  rw [eq_top_iff]; intro x _
  simpa [FormalVertexAxioms.selfModule_field,
    Derivation.ncoeff_neg_one_formalVertexAxioms_field_apply] using hU.ncoeff_mem x h1 (-1)

private lemma span_X_ne_bot_and_ne_top_rat :
    ((Ideal.span ({X} : Set ℚ[X])).restrictScalars ℚ) ≠ ⊥ ∧
      ((Ideal.span ({X} : Set ℚ[X])).restrictScalars ℚ) ≠ ⊤ := by
  refine ⟨fun hbot ↦ X_ne_zero (R := ℚ) ?_, fun htop ↦ ?_⟩
  · have hX : (X : ℚ[X]) ∈ ((Ideal.span ({X} : Set ℚ[X])).restrictScalars ℚ) :=
      Ideal.subset_span (Set.mem_singleton X)
    rwa [hbot, Submodule.mem_bot] at hX
  · have h1 : (1 : ℚ[X]) ∈ Ideal.span ({X} : Set ℚ[X]) := by
      change (1 : ℚ[X]) ∈ (Ideal.span ({X} : Set ℚ[X])).restrictScalars ℚ; rw [htop]; trivial
    rcases Ideal.mem_span_singleton.mp h1 with ⟨q, hq⟩
    have heval := congrArg (Polynomial.eval 0) hq; simp at heval

/-- In `(ℚ[X], d/dX)`, `(X)` is a proper nonzero non-`T`-invariant submodule of `selfModule`. -/
theorem isSubmodule_span_X_selfModule_derivative_polynomial_rat :
    (FormalVertexAxioms.selfModule
      (Derivation.formalVertexAxioms (derivative' : Derivation ℚ ℚ[X] ℚ[X]))).IsSubmodule
      ((Ideal.span ({X} : Set ℚ[X])).restrictScalars ℚ) := by
  intro a p hp n; rw [FormalVertexAxioms.selfModule_field]; rcases le_or_gt 0 n with hn | hn
  · simp [Derivation.ncoeff_formalVertexAxioms_field_of_nonneg _ _ hn]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
    rw [Derivation.ncoeff_formalVertexAxioms_field_neg, LinearMap.mulLeft_apply]
    exact Ideal.mul_mem_left _ _ hp

/-- Separation witness: `(ℚ[X], d/dX).selfModule` is faithful over a simple VOA yet reducible. -/
theorem not_isIrreducible_selfModule_derivative_polynomial_rat :
    ¬ (FormalVertexAxioms.selfModule
      (Derivation.formalVertexAxioms
        (derivative' : Derivation ℚ ℚ[X] ℚ[X]))).IsIrreducible := fun hIrr ↦
  (hIrr.eq_bot_or_eq_top isSubmodule_span_X_selfModule_derivative_polynomial_rat).elim
    span_X_ne_bot_and_ne_top_rat.1 span_X_ne_bot_and_ne_top_rat.2

/-- Separation witness: `(ℚ[X], 0).selfModule` is **not** irreducible. -/
theorem not_isIrreducible_selfModule_zero_derivation_polynomial_rat :
    ¬ (FormalVertexAxioms.selfModule
      (Derivation.formalVertexAxioms (0 : Derivation ℚ ℚ[X] ℚ[X]))).IsIrreducible :=
  fun h ↦ TauCeti.FormalVertexAxioms.not_isSimple_zero_derivation_polynomial_rat
    (FormalVertexAxioms.isSimple_of_isIrreducible_selfModule h)

/-- The quotient `ℚ[X] ⧸ Ideal.span {X}` viewed as a module over `(ℚ[X], 0)`. -/
def quotientSpanXZeroDerivationModuleRat :
    FormalVertexModule (Derivation.formalVertexAxioms (0 : Derivation ℚ ℚ[X] ℚ[X]))
      (ℚ[X] ⧸ (Ideal.span ({X} : Set ℚ[X])).restrictScalars ℚ) :=
  (FormalVertexAxioms.IsVertexIdeal.isSubmodule_selfModule
    TauCeti.FormalVertexAxioms.isVertexIdeal_span_X_zero_derivation_rat).quotient

/-- Normalized field modes on `quotientSpanXZeroDerivationModuleRat` act on cosets via the
zero-derivation algebra `(ℚ[X], 0)`. -/
@[simp, grind =] theorem ncoeff_quotientSpanXZeroDerivationModuleRat_mk (a p : ℚ[X]) (n : ℤ) :
    ((quotientSpanXZeroDerivationModuleRat.field a)[[n]]) (Submodule.Quotient.mk p) =
      Submodule.Quotient.mk
        ((((Derivation.formalVertexAxioms (0 : Derivation ℚ ℚ[X] ℚ[X])).field a)[[n]]) p) := by
  simp [quotientSpanXZeroDerivationModuleRat, FormalVertexAxioms.selfModule_field]

private lemma mk_span_X_eq_eval_zero_smul_one (p : ℚ[X]) :
    (Submodule.Quotient.mk p : ℚ[X] ⧸ (Ideal.span ({X} : Set ℚ[X])).restrictScalars ℚ) =
      p.eval 0 • Submodule.Quotient.mk (1 : ℚ[X]) := by
  rw [← Submodule.Quotient.mk_smul, smul_eq_C_mul, mul_one, Submodule.Quotient.eq,
    Submodule.restrictScalars_mem, Ideal.mem_span_singleton]
  have hroot : Polynomial.IsRoot (p - C (p.eval 0)) 0 := by simp
  simpa using Polynomial.dvd_iff_isRoot.mpr hroot

/-- Positive `[Nontrivial]` irreducibility witness: `ℚ[X] ⧸ (X)` over `(ℚ[X], 0)` is irreducible. -/
theorem isIrreducible_quotientSpanXZeroDerivationModuleRat :
    quotientSpanXZeroDerivationModuleRat.IsIrreducible := by
  let I : Submodule ℚ ℚ[X] := (Ideal.span ({X} : Set ℚ[X])).restrictScalars ℚ
  rw [isIrreducible_iff]
  refine ⟨Submodule.Quotient.nontrivial_iff.mpr span_X_ne_bot_and_ne_top_rat.2, fun U _ ↦ ?_⟩
  rw [or_iff_not_imp_left]; intro hUbot
  obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUbot
  obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective I u
  have hp0 : p.eval 0 ≠ 0 := fun hev ↦ hu0 <| by
    rw [Submodule.Quotient.mk_eq_zero, Submodule.restrictScalars_mem, Ideal.mem_span_singleton]
    have hroot : Polynomial.IsRoot p 0 := hev
    simpa using Polynomial.dvd_iff_isRoot.mpr hroot
  have h1mem : (Submodule.Quotient.mk (1 : ℚ[X]) : ℚ[X] ⧸ I) ∈ U := by
    have hsmul := U.smul_mem (p.eval 0)⁻¹ huU
    rwa [mk_span_X_eq_eval_zero_smul_one p, inv_smul_smul₀ hp0] at hsmul
  rw [eq_top_iff]; intro y _; obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective I y
  rw [mk_span_X_eq_eval_zero_smul_one q]; exact U.smul_mem (q.eval 0) h1mem

/-- Active annihilator witness: `ℚ[X] ⧸ (X)` over `(ℚ[X], 0)` has annihilator `(X)`. -/
theorem annihilator_quotientSpanXZeroDerivationModuleRat :
    quotientSpanXZeroDerivationModuleRat.annihilator =
      (Ideal.span ({X} : Set ℚ[X])).restrictScalars ℚ := by
  let I : Submodule ℚ ℚ[X] := (Ideal.span ({X} : Set ℚ[X])).restrictScalars ℚ
  refine le_antisymm (fun a ha ↦ ?_) (fun a ha ↦ mem_annihilator_iff.mpr fun n ↦ LinearMap.ext
    fun q ↦ Submodule.Quotient.induction_on I q fun p ↦ ?_)
  · have h0 := LinearMap.congr_fun (mem_annihilator_iff.mp ha (-1)) (Submodule.Quotient.mk 1)
    rwa [ncoeff_quotientSpanXZeroDerivationModuleRat_mk,
      Derivation.ncoeff_neg_one_formalVertexAxioms_field_apply, mul_one, LinearMap.zero_apply,
      Submodule.Quotient.mk_eq_zero] at h0
  · rw [ncoeff_quotientSpanXZeroDerivationModuleRat_mk, LinearMap.zero_apply,
      Submodule.Quotient.mk_eq_zero]
    exact TauCeti.FormalVertexAxioms.isVertexIdeal_span_X_zero_derivation_rat.ncoeff_left_mem ha p n

/-- Descending `ℚ[X] ⧸ (X)` modulo `(X)` yields a faithful irreducible `ℚ[X] ⧸ (X)`-module. -/
theorem isIrreducible_and_faithful_descend_quotientSpanXZeroDerivationModuleRat :
    let W := quotientSpanXZeroDerivationModuleRat.descend
      TauCeti.FormalVertexAxioms.isVertexIdeal_span_X_zero_derivation_rat
      annihilator_quotientSpanXZeroDerivationModuleRat.ge
    W.IsIrreducible ∧ W.annihilator = ⊥ := by
  intro W
  refine ⟨⟨isIrreducible_quotientSpanXZeroDerivationModuleRat.nontrivial, fun U hU ↦ ?_⟩, ?_⟩
  · refine isIrreducible_quotientSpanXZeroDerivationModuleRat.eq_bot_or_eq_top fun a u hu n ↦ ?_
    simpa [W] using hU (Submodule.Quotient.mk a) hu n
  · rw [annihilator_descend, annihilator_quotientSpanXZeroDerivationModuleRat,
      TauCeti.FormalVertexAxioms.IsVertexIdeal.mkHom_def, Submodule.mkQ_map_self]
end PolynomialWitnesses
end FormalVertexModule
end PaperLib.Algebra.Vertex
