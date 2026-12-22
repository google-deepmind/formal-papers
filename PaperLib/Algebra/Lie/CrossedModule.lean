module

public import Mathlib.Algebra.Lie.AdjointAction.Derivation
public import TauCeti.Algebra.Lie.Heisenberg.Basic
public import TauCeti.Algebra.Lie.Quotient
public import TauCeti.Algebra.Lie.SemiDirect.Basic

/-!
# Crossed Modules of Lie Algebras

This module develops the general theory of **crossed modules of Lie algebras** over an arbitrary
commutative ring `R`, together with their cohomology Lie algebras, canonical constructions,
morphisms, quasi-isomorphisms, quotient-equivalence criteria, and concrete non-vacuity and
separation witnesses on the three-dimensional Heisenberg Lie algebra:

1. **Crossed modules and core ideals**: `LieAlgebra.CrossedModule R M L` bundles a boundary Lie
   algebra homomorphism `bdry : M →ₗ⁅R⁆ L` and a Lie algebra homomorphism
   `act : L →ₗ⁅R⁆ LieDerivation R M M` satisfying equivariance `bdry (act x m) = ⁅x, bdry m⁆`
   and the Peiffer identity `act (bdry m) n = ⁅m, n⁆`. Its image `rangeIdeal : LieIdeal R L` is a
   Lie ideal of `L`, and its kernel `kerIdeal : LieIdeal R M` is a central (hence abelian) Lie
   ideal of `M` stabilized by `L` and annihilated by `rangeIdeal`.
2. **Cohomology Lie algebras**: `H0 := L ⧸ C.rangeIdeal` (with quotient homomorphism `mkH0`) and
   `H1 := C.kerIdeal` (equipped with `IsLieAbelian C.H1`), with exact triviality characterizations
   `subsingleton_h0_iff` and `subsingleton_h1_iff`.
3. **Canonical constructions**: `ofLieAlgebra R L` (`0 → L`), `ofLieIdeal I` (`I ↪ L`),
   `self R L` (`id : L → L`), `adjoint R L` (`ad : L → Der_R(L)` with `H¹ ≃ₗ⁅R⁆ center R L`),
   and `ofZero act` (`0 : M → L` for abelian `M`).
4. **Morphisms, functoriality, and quasi-isomorphisms**: `CrossedModule.Hom`, `Hom.id`,
   `Hom.comp`, induced cohomology homomorphisms `Hom.mapH0` and `Hom.mapH1`, `Hom.IsQuasiIso`
   with `IsQuasiIso.h0Equiv` and `IsQuasiIso.h1Equiv`, and the quotient bridges
   `toOfLieAlgebra`, `isQuasiIso_toOfLieAlgebra_iff`, `toQuotient`, `isQuasiIso_toQuotient_iff`,
   `homOfQuotientEquiv`, and `quasiIsoOfQuotientEquiv`.
5. **Non-vacuity and separation witnesses**: over any `[CommRing R] [Nontrivial R]`,
   `TauCeti.heisenberg R` furnishes crossed modules with nontrivial `H⁰`, nontrivial `H¹`, a
   nontrivial quasi-isomorphism, and a morphism failing to be a quasi-isomorphism.

## Main declarations

* `LieAlgebra.CrossedModule`, `LieAlgebra.CrossedModule.rangeIdeal`,
  `LieAlgebra.CrossedModule.kerIdeal`, `LieAlgebra.CrossedModule.H0`,
  `LieAlgebra.CrossedModule.H1`, `LieAlgebra.CrossedModule.mkH0`.
* `LieAlgebra.CrossedModule.ofLieAlgebra`, `LieAlgebra.CrossedModule.h0OfLieAlgebraEquiv`,
  `LieAlgebra.CrossedModule.ofLieIdeal`, `LieAlgebra.CrossedModule.h0OfLieIdealEquiv`,
  `LieAlgebra.CrossedModule.self`, `LieAlgebra.CrossedModule.adjoint`,
  `LieAlgebra.CrossedModule.h1AdjointEquivCenter`, `LieAlgebra.CrossedModule.ofZero`.
* `LieAlgebra.CrossedModule.Hom`, `LieAlgebra.CrossedModule.Hom.mapH0`,
  `LieAlgebra.CrossedModule.Hom.mapH1`, `LieAlgebra.CrossedModule.Hom.IsQuasiIso`,
  `LieAlgebra.CrossedModule.Hom.IsQuasiIso.h0Equiv`,
  `LieAlgebra.CrossedModule.Hom.IsQuasiIso.h1Equiv`.
* `LieAlgebra.CrossedModule.toOfLieAlgebra`,
  `LieAlgebra.CrossedModule.isQuasiIso_toOfLieAlgebra_iff`,
  `LieAlgebra.CrossedModule.toQuotient`, `LieAlgebra.CrossedModule.isQuasiIso_toQuotient_iff`,
  `LieAlgebra.CrossedModule.homOfQuotientEquiv`,
  `LieAlgebra.CrossedModule.quasiIsoOfQuotientEquiv`.
* `LieAlgebra.CrossedModule.nontrivial_h0_ofLieIdeal_center_heisenberg`,
  `LieAlgebra.CrossedModule.isQuasiIso_toQuotient_ofLieIdeal_center_heisenberg`,
  `LieAlgebra.CrossedModule.nontrivial_h1_adjoint_heisenberg`,
  `LieAlgebra.CrossedModule.not_isQuasiIso_toQuotient_adjoint_heisenberg`,
  `LieAlgebra.CrossedModule.nontrivial_h0_ofLieAlgebra_heisenberg`.

## References

* Antonio Maglio, Fabricio Valencia, *Basic sections of LA-groupoids*, arXiv:2511.04289 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace LieAlgebra

/-- A crossed module of `R`-Lie algebras consists of a boundary Lie algebra homomorphism
`bdry : M →ₗ⁅R⁆ L` and a Lie algebra homomorphism `act : L →ₗ⁅R⁆ LieDerivation R M M`
satisfying the equivariance identity `bdry (act x m) = ⁅x, bdry m⁆` and the Peiffer identity
`act (bdry m) n = ⁅m, n⁆`. -/
@[ext]
structure CrossedModule (R : Type*) [CommRing R] (M L : Type*)
    [LieRing M] [LieAlgebra R M] [LieRing L] [LieAlgebra R L] where
  /-- The boundary Lie algebra homomorphism `∂ : M → L`. -/
  bdry : M →ₗ⁅R⁆ L
  /-- The action of `L` on `M` by Lie derivations. -/
  act : L →ₗ⁅R⁆ LieDerivation R M M
  /-- Equivariance of the boundary homomorphism: `∂(x · m) = [x, ∂(m)]`. -/
  bdry_act : ∀ (x : L) (m : M), bdry (act x m) = ⁅x, bdry m⁆
  /-- The Peiffer identity: `∂(m) · n = [m, n]`. -/
  act_bdry : ∀ (m n : M), act (bdry m) n = ⁅m, n⁆

namespace CrossedModule

attribute [simp] bdry_act act_bdry

section Basic

variable {R M L : Type*} [CommRing R] [LieRing M] [LieAlgebra R M] [LieRing L] [LieAlgebra R L]
variable (C : CrossedModule R M L)

/-- Each `C.act x` acts as a derivation on the Lie bracket of `M`. -/
theorem act_lie (x : L) (m n : M) :
    C.act x ⁅m, n⁆ = ⁅C.act x m, n⁆ + ⁅m, C.act x n⁆ := by
  rw [LieDerivation.apply_lie_eq_add, add_comm]

/-- The action `C.act` respects the Lie bracket of `L` via the commutator of derivations. -/
theorem act_lie_left (x y : L) (m : M) :
    C.act ⁅x, y⁆ m = C.act x (C.act y m) - C.act y (C.act x m) := by
  rw [LieHom.map_lie, LieDerivation.lie_apply]

/-- The image of `C.bdry` as a Lie ideal of `L`. -/
def rangeIdeal : LieIdeal R L :=
  { (C.bdry : M →ₗ[R] L).range with
    lie_mem := fun {x _} hy => by
      rcases hy with ⟨m, rfl⟩
      exact ⟨C.act x m, C.bdry_act x m⟩ }

/-- The underlying `R`-submodule of `C.rangeIdeal` is the linear range of `C.bdry`. -/
theorem rangeIdeal_toSubmodule :
    C.rangeIdeal.toSubmodule = LinearMap.range (C.bdry : M →ₗ[R] L) := rfl

@[simp] theorem mem_rangeIdeal (x : L) : x ∈ C.rangeIdeal ↔ ∃ m : M, C.bdry m = x := Iff.rfl

/-- Every element in the image of `C.bdry` belongs to `C.rangeIdeal`. -/
theorem bdry_mem_rangeIdeal (m : M) : C.bdry m ∈ C.rangeIdeal := ⟨m, rfl⟩

/-- The boundary homomorphism of a crossed module is an ideal morphism in the sense of Mathlib. -/
theorem bdry_isIdealMorphism : C.bdry.IsIdealMorphism := by
  rw [LieHom.isIdealMorphism_iff]
  intro x m
  exact ⟨C.act x m, (C.bdry_act x m).symm⟩

/-- `C.rangeIdeal` agrees with Mathlib's `LieHom.idealRange` of `C.bdry`. -/
theorem rangeIdeal_eq_idealRange : C.rangeIdeal = C.bdry.idealRange := by
  ext x
  rw [mem_rangeIdeal, C.bdry.mem_idealRange_iff C.bdry_isIdealMorphism]

/-- `C.rangeIdeal` is `⊥` if and only if `C.bdry = 0`. -/
theorem rangeIdeal_eq_bot_iff : C.rangeIdeal = ⊥ ↔ C.bdry = 0 := by
  constructor
  · intro h
    ext m
    have hm : C.bdry m ∈ (⊥ : LieIdeal R L) := h ▸ C.bdry_mem_rangeIdeal m
    simpa using hm
  · intro h
    ext x
    simp [mem_rangeIdeal, h, eq_comm]

/-- `C.rangeIdeal` is `⊤` if and only if `C.bdry` is surjective. -/
theorem rangeIdeal_eq_top_iff : C.rangeIdeal = ⊤ ↔ Function.Surjective C.bdry := by
  simp [LieSubmodule.ext_iff, Function.Surjective]

/-- The kernel of `C.bdry` as a Lie ideal of `M`. -/
def kerIdeal : LieIdeal R M := C.bdry.ker

/-- Definitional characterization of `C.kerIdeal` as `C.bdry.ker`. -/
theorem kerIdeal_def : C.kerIdeal = C.bdry.ker := rfl

@[simp] theorem mem_kerIdeal (m : M) : m ∈ C.kerIdeal ↔ C.bdry m = 0 := LieHom.mem_ker

/-- `C.kerIdeal` is `⊥` if and only if `C.bdry` is injective. -/
theorem kerIdeal_eq_bot_iff : C.kerIdeal = ⊥ ↔ Function.Injective C.bdry :=
  LieHom.ker_eq_bot C.bdry

/-- Every element of `C.kerIdeal` commutes on the left with every element of `M`. -/
theorem lie_eq_zero_of_mem_kerIdeal {m : M} (hm : m ∈ C.kerIdeal) (n : M) : ⁅m, n⁆ = 0 := by
  rw [← C.act_bdry m n, (C.mem_kerIdeal m).mp hm, map_zero, LieDerivation.zero_apply]

/-- Every element of `C.kerIdeal` commutes on the right with every element of `M`. -/
theorem lie_eq_zero_of_mem_kerIdeal_right (m : M) {n : M} (hn : n ∈ C.kerIdeal) : ⁅m, n⁆ = 0 := by
  rw [← lie_skew, C.lie_eq_zero_of_mem_kerIdeal hn m, neg_zero]

/-- The kernel ideal of a crossed module is central in `M`. -/
theorem kerIdeal_le_center : C.kerIdeal ≤ LieAlgebra.center R M :=
  fun _ hm x => C.lie_eq_zero_of_mem_kerIdeal_right x hm

/-- The kernel ideal `C.kerIdeal` is preserved by the action of `L`. -/
theorem act_mem_kerIdeal (x : L) {m : M} (hm : m ∈ C.kerIdeal) : C.act x m ∈ C.kerIdeal := by
  rw [mem_kerIdeal, C.bdry_act, (C.mem_kerIdeal m).mp hm, lie_zero]

/-- The image ideal `C.rangeIdeal` acts trivially on `C.kerIdeal`. -/
theorem act_eq_zero_of_mem_rangeIdeal_of_mem_kerIdeal {x : L} (hx : x ∈ C.rangeIdeal)
    {m : M} (hm : m ∈ C.kerIdeal) : C.act x m = 0 := by
  rcases (C.mem_rangeIdeal x).mp hx with ⟨n, rfl⟩
  rw [C.act_bdry]
  exact C.lie_eq_zero_of_mem_kerIdeal_right n hm

/-- The zeroth cohomology (cokernel Lie algebra) `H⁰(C) = L ⧸ im(∂)` of a crossed module. -/
abbrev H0 : Type _ := L ⧸ C.rangeIdeal

/-- The first cohomology (kernel Lie algebra) `H¹(C) = ker(∂)` of a crossed module. -/
abbrev H1 : Type _ := C.kerIdeal

/-- The first cohomology `H¹(C) = ker(∂)` of a crossed module is an abelian Lie algebra. -/
instance instIsLieAbelianH1 : IsLieAbelian C.H1 :=
  LieAlgebra.abelian_of_le_center R M C.kerIdeal C.kerIdeal_le_center

/-- The canonical quotient Lie algebra homomorphism `L → H⁰(C)`. -/
def mkH0 : L →ₗ⁅R⁆ C.H0 := C.rangeIdeal.mkQ

/-- Definitional identity for `C.mkH0`. -/
theorem mkH0_def : C.mkH0 = C.rangeIdeal.mkQ := rfl

@[simp] theorem mkH0_apply (x : L) : C.mkH0 x = LieSubmodule.Quotient.mk x := rfl

/-- The quotient homomorphism `C.mkH0 : L → H⁰(C)` is surjective. -/
theorem mkH0_surjective : Function.Surjective C.mkH0 := C.rangeIdeal.surjective_mkQ

/-- The quotient homomorphism `C.mkH0` vanishes on the image of `C.bdry`. -/
theorem mkH0_bdry (m : M) : C.mkH0 (C.bdry m) = 0 :=
  (LieIdeal.mkQ_eq_zero C.rangeIdeal).mpr (C.bdry_mem_rangeIdeal m)

/-- An element of `L` vanishes in `H⁰(C)` if and only if it belongs to `C.rangeIdeal`. -/
theorem mkH0_eq_zero_iff (x : L) : C.mkH0 x = 0 ↔ x ∈ C.rangeIdeal :=
  LieIdeal.mkQ_eq_zero C.rangeIdeal

/-- `H⁰(C)` is subsingleton if and only if `C.bdry` is surjective. -/
theorem subsingleton_h0_iff : Subsingleton C.H0 ↔ Function.Surjective C.bdry := by
  rw [← C.rangeIdeal_eq_top_iff]
  constructor
  · intro h
    ext x
    simp only [LieSubmodule.mem_top, iff_true, ← C.mkH0_eq_zero_iff]
    exact Subsingleton.elim _ _
  · intro h
    refine ⟨fun a b => ?_⟩
    obtain ⟨x, rfl⟩ := C.mkH0_surjective a
    obtain ⟨y, rfl⟩ := C.mkH0_surjective b
    have hx : C.mkH0 x = 0 := (C.mkH0_eq_zero_iff x).mpr (h.symm ▸ trivial)
    have hy : C.mkH0 y = 0 := (C.mkH0_eq_zero_iff y).mpr (h.symm ▸ trivial)
    rw [hx, hy]

/-- `H¹(C)` is subsingleton if and only if `C.bdry` is injective. -/
theorem subsingleton_h1_iff : Subsingleton C.H1 ↔ Function.Injective C.bdry := by
  rw [← C.kerIdeal_eq_bot_iff]
  constructor
  · intro h
    rw [LieSubmodule.eq_bot_iff]
    intro m hm
    exact congrArg Subtype.val (Subsingleton.elim (⟨m, hm⟩ : C.H1) 0)
  · intro h
    refine ⟨fun a b => ?_⟩
    apply Subtype.ext
    have ha : (a : M) = 0 := by simpa [h] using a.property
    have hb : (b : M) = 0 := by simpa [h] using b.property
    rw [ha, hb]

end Basic

section Constructors

/-- The zero Lie ring structure on `PUnit`. -/
instance (priority := low) instLieRingPUnit : LieRing PUnit where
  bracket _ _ := 0
  add_lie _ _ _ := rfl
  lie_add _ _ _ := rfl
  lie_self _ := rfl
  leibniz_lie _ _ _ := rfl

/-- The zero `R`-Lie algebra structure on `PUnit`. -/
instance (priority := low) instLieAlgebraPUnit (R : Type*) [CommRing R] :
    LieAlgebra R PUnit where
  lie_smul _ _ _ := rfl

section OfLieAlgebra

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The trivial crossed module `0 → L` associated to a Lie algebra `L`. -/
def ofLieAlgebra : CrossedModule R PUnit.{1} L where
  bdry := 0
  act := 0
  bdry_act _ _ := by simp
  act_bdry _ _ := rfl

@[simp] theorem ofLieAlgebra_bdry : (ofLieAlgebra R L).bdry = 0 := rfl

@[simp] theorem ofLieAlgebra_act : (ofLieAlgebra R L).act = 0 := rfl

/-- The image ideal of `ofLieAlgebra R L` is `⊥`. -/
@[simp] theorem ofLieAlgebra_rangeIdeal_eq_bot : (ofLieAlgebra R L).rangeIdeal = ⊥ :=
  (ofLieAlgebra R L).rangeIdeal_eq_bot_iff.mpr rfl

@[simp] theorem ofLieAlgebra_kerIdeal_eq_top : (ofLieAlgebra R L).kerIdeal = ⊤ := by ext m; simp

/-- The first cohomology of `ofLieAlgebra R L` is subsingleton. -/
theorem ofLieAlgebra_h1_subsingleton : Subsingleton (ofLieAlgebra R L).H1 := inferInstance

/-- Canonical Lie algebra equivalence `H⁰(ofLieAlgebra R L) ≃ₗ⁅R⁆ L`. -/
def h0OfLieAlgebraEquiv : (ofLieAlgebra R L).H0 ≃ₗ⁅R⁆ L where
  toLieHom := (ofLieAlgebra R L).rangeIdeal.liftQ LieHom.id (by simp)
  invFun := (ofLieAlgebra R L).mkH0
  left_inv q := Quotient.inductionOn q fun x => by
    change (ofLieAlgebra R L).mkH0
      ((ofLieAlgebra R L).rangeIdeal.liftQ LieHom.id _ (LieSubmodule.Quotient.mk x)) = _
    simp only [LieIdeal.liftQ_apply, LieHom.id_apply, mkH0_apply]
    rfl
  right_inv x := by
    change (ofLieAlgebra R L).rangeIdeal.liftQ LieHom.id _ (LieSubmodule.Quotient.mk x) = x
    simp only [LieIdeal.liftQ_apply, LieHom.id_apply]

@[simp] theorem h0OfLieAlgebraEquiv_mk (x : L) :
    h0OfLieAlgebraEquiv R L (LieSubmodule.Quotient.mk x) = x := by
  change (ofLieAlgebra R L).rangeIdeal.liftQ LieHom.id _ (LieSubmodule.Quotient.mk x) = x
  simp only [LieIdeal.liftQ_apply, LieHom.id_apply]

/-- Evaluation of `h0OfLieAlgebraEquiv` on `mkH0 x`. -/
theorem h0OfLieAlgebraEquiv_mkH0 (x : L) :
    h0OfLieAlgebraEquiv R L ((ofLieAlgebra R L).mkH0 x) = x :=
  h0OfLieAlgebraEquiv_mk R L x

@[simp] theorem h0OfLieAlgebraEquiv_symm_apply (x : L) :
    (h0OfLieAlgebraEquiv R L).symm x = LieSubmodule.Quotient.mk x := rfl

end OfLieAlgebra

section OfLieIdeal

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (I : LieIdeal R L)

/-- The crossed module `I ↪ L` associated to a Lie ideal `I` of `L` with its adjoint action. -/
def ofLieIdeal : CrossedModule R I L where
  bdry := (I : LieSubalgebra R L).incl
  act := LieIdeal.ad I
  bdry_act x m := by rw [LieIdeal.ad_apply_apply]; rfl
  act_bdry m n := by ext; rw [LieIdeal.ad_apply_apply]; rfl

@[simp] theorem ofLieIdeal_bdry : (ofLieIdeal I).bdry = (I : LieSubalgebra R L).incl := rfl

@[simp] theorem ofLieIdeal_act : (ofLieIdeal I).act = LieIdeal.ad I := rfl

/-- The boundary map of `ofLieIdeal I` is injective. -/
theorem ofLieIdeal_bdry_injective : Function.Injective (ofLieIdeal I).bdry := Subtype.val_injective

/-- The image ideal of `ofLieIdeal I` is `I`. -/
@[simp] theorem ofLieIdeal_rangeIdeal : (ofLieIdeal I).rangeIdeal = I := by
  ext x
  exact ⟨fun ⟨m, hm⟩ => hm ▸ m.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

@[simp] theorem ofLieIdeal_kerIdeal : (ofLieIdeal I).kerIdeal = ⊥ :=
  (ofLieIdeal I).kerIdeal_eq_bot_iff.mpr (ofLieIdeal_bdry_injective I)

/-- The first cohomology of `ofLieIdeal I` is subsingleton. -/
theorem ofLieIdeal_h1_subsingleton : Subsingleton (ofLieIdeal I).H1 :=
  (ofLieIdeal I).subsingleton_h1_iff.mpr (ofLieIdeal_bdry_injective I)

/-- Canonical Lie algebra equivalence `H⁰(ofLieIdeal I) ≃ₗ⁅R⁆ L ⧸ I`. -/
def h0OfLieIdealEquiv : (ofLieIdeal I).H0 ≃ₗ⁅R⁆ L ⧸ I where
  toLieHom := LieIdeal.factor (ofLieIdeal_rangeIdeal I).le
  invFun := LieIdeal.factor (ofLieIdeal_rangeIdeal I).ge
  left_inv q := Quotient.inductionOn q fun x => by
    change LieIdeal.factor _ (LieIdeal.factor _ (LieSubmodule.Quotient.mk x)) = _
    simp only [LieIdeal.factor_apply]
    rfl
  right_inv q := Quotient.inductionOn q fun x => by
    change LieIdeal.factor _ (LieIdeal.factor _ (LieSubmodule.Quotient.mk x)) = _
    simp only [LieIdeal.factor_apply]
    rfl

@[simp] theorem h0OfLieIdealEquiv_mk (x : L) :
    h0OfLieIdealEquiv I (LieSubmodule.Quotient.mk x) = LieSubmodule.Quotient.mk x := by
  change LieIdeal.factor _ (LieSubmodule.Quotient.mk x) = _
  simp only [LieIdeal.factor_apply]

@[simp] theorem h0OfLieIdealEquiv_symm_mk (x : L) :
    (h0OfLieIdealEquiv I).symm (LieSubmodule.Quotient.mk x) = LieSubmodule.Quotient.mk x := by
  change LieIdeal.factor _ (LieSubmodule.Quotient.mk x) = _
  simp only [LieIdeal.factor_apply]

end OfLieIdeal

section SelfAndAdjoint

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The identity crossed module `id : L → L` with the adjoint derivation action. -/
def self : CrossedModule R L L where
  bdry := LieHom.id
  act := LieDerivation.ad R L
  bdry_act x m := by simp
  act_bdry m n := by simp

@[simp] theorem self_bdry : (self R L).bdry = LieHom.id := rfl

@[simp] theorem self_act : (self R L).act = LieDerivation.ad R L := rfl

@[simp] theorem self_rangeIdeal : (self R L).rangeIdeal = ⊤ :=
  (self R L).rangeIdeal_eq_top_iff.mpr Function.surjective_id

@[simp] theorem self_kerIdeal : (self R L).kerIdeal = ⊥ :=
  (self R L).kerIdeal_eq_bot_iff.mpr Function.injective_id

/-- The zeroth cohomology of `self R L` is subsingleton. -/
theorem self_h0_subsingleton : Subsingleton (self R L).H0 :=
  (self R L).subsingleton_h0_iff.mpr Function.surjective_id

/-- The first cohomology of `self R L` is subsingleton. -/
theorem self_h1_subsingleton : Subsingleton (self R L).H1 :=
  (self R L).subsingleton_h1_iff.mpr Function.injective_id

/-- The adjoint derivation crossed module `ad : L → Der_R(L)` with tautological action of
derivations on `L`. Its `H¹` is the center `LieAlgebra.center R L` and its `H⁰` is the Lie
algebra of outer derivations `Der_R(L) ⧸ InnDer_R(L)`. -/
def adjoint : CrossedModule R L (LieDerivation R L L) where
  bdry := LieDerivation.ad R L
  act := LieHom.id
  bdry_act D m := (LieDerivation.lie_der_ad_eq_ad_der D m).symm
  act_bdry m n := by simp

@[simp] theorem adjoint_bdry : (adjoint R L).bdry = LieDerivation.ad R L := rfl

@[simp] theorem adjoint_act : (adjoint R L).act = LieHom.id := rfl

/-- The kernel ideal of `adjoint R L` is the center `LieAlgebra.center R L`. -/
@[simp] theorem adjoint_kerIdeal : (adjoint R L).kerIdeal = LieAlgebra.center R L :=
  LieDerivation.ad_ker_eq_center R L

/-- The image ideal of `adjoint R L` is the ideal of inner derivations. -/
theorem adjoint_rangeIdeal :
    (adjoint R L).rangeIdeal = (LieDerivation.ad R L).idealRange :=
  (adjoint R L).rangeIdeal_eq_idealRange

/-- Canonical Lie algebra equivalence identifying `H¹(adjoint R L)` with `LieAlgebra.center R L`. -/
def h1AdjointEquivCenter : (adjoint R L).H1 ≃ₗ⁅R⁆ LieAlgebra.center R L where
  toFun m := ⟨m.val, (adjoint_kerIdeal R L) ▸ m.property⟩
  invFun m := ⟨m.val, (adjoint_kerIdeal R L).symm ▸ m.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem coe_h1AdjointEquivCenter_apply (m : (adjoint R L).H1) :
    (h1AdjointEquivCenter R L m : L) = m := rfl

@[simp] theorem coe_h1AdjointEquivCenter_symm_apply (m : LieAlgebra.center R L) :
    ((h1AdjointEquivCenter R L).symm m : L) = m := rfl

end SelfAndAdjoint

section OfZero

variable {R M L : Type*} [CommRing R] [LieRing M] [LieAlgebra R M] [LieRing L] [LieAlgebra R L]

/-- A zero-boundary crossed module `0 : M → L` from an action by derivations on an abelian Lie
algebra `M`. -/
def ofZero [IsLieAbelian M] (act : L →ₗ⁅R⁆ LieDerivation R M M) : CrossedModule R M L where
  bdry := 0
  act := act
  bdry_act _ _ := by simp
  act_bdry m n := by simp [trivial_lie_zero]

@[simp] theorem ofZero_bdry [IsLieAbelian M] (act : L →ₗ⁅R⁆ LieDerivation R M M) :
    (ofZero act).bdry = 0 := rfl

@[simp] theorem ofZero_act [IsLieAbelian M] (act : L →ₗ⁅R⁆ LieDerivation R M M) :
    (ofZero act).act = act := rfl

@[simp] theorem ofZero_rangeIdeal [IsLieAbelian M] (act : L →ₗ⁅R⁆ LieDerivation R M M) :
    (ofZero act).rangeIdeal = ⊥ := (ofZero act).rangeIdeal_eq_bot_iff.mpr rfl

@[simp] theorem ofZero_kerIdeal [IsLieAbelian M] (act : L →ₗ⁅R⁆ LieDerivation R M M) :
    (ofZero act).kerIdeal = ⊤ := by ext m; simp

/-- Canonical Lie algebra equivalence `H⁰(ofZero act) ≃ₗ⁅R⁆ L`. -/
def h0OfZeroEquiv [IsLieAbelian M] (act : L →ₗ⁅R⁆ LieDerivation R M M) :
    (ofZero act).H0 ≃ₗ⁅R⁆ L where
  toLieHom := (ofZero act).rangeIdeal.liftQ LieHom.id (by simp)
  invFun := (ofZero act).mkH0
  left_inv q := Quotient.inductionOn q fun x => by
    change (ofZero act).mkH0
      ((ofZero act).rangeIdeal.liftQ LieHom.id _ (LieSubmodule.Quotient.mk x)) = _
    simp only [LieIdeal.liftQ_apply, LieHom.id_apply, mkH0_apply]
    rfl
  right_inv x := by
    change (ofZero act).rangeIdeal.liftQ LieHom.id _ (LieSubmodule.Quotient.mk x) = x
    simp only [LieIdeal.liftQ_apply, LieHom.id_apply]

@[simp] theorem h0OfZeroEquiv_mk [IsLieAbelian M] (act : L →ₗ⁅R⁆ LieDerivation R M M) (x : L) :
    h0OfZeroEquiv act (LieSubmodule.Quotient.mk x) = x := by
  change (ofZero act).rangeIdeal.liftQ LieHom.id _ (LieSubmodule.Quotient.mk x) = x
  simp only [LieIdeal.liftQ_apply, LieHom.id_apply]

@[simp] theorem h0OfZeroEquiv_symm_apply [IsLieAbelian M] (act : L →ₗ⁅R⁆ LieDerivation R M M)
    (x : L) : (h0OfZeroEquiv act).symm x = LieSubmodule.Quotient.mk x := rfl

/-- Canonical Lie algebra equivalence `H¹(ofZero act) ≃ₗ⁅R⁆ M`. -/
def h1OfZeroEquiv [IsLieAbelian M] (act : L →ₗ⁅R⁆ LieDerivation R M M) :
    (ofZero act).H1 ≃ₗ⁅R⁆ M where
  toFun m := m.val
  invFun m := ⟨m, by simp⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem h1OfZeroEquiv_apply [IsLieAbelian M] (act : L →ₗ⁅R⁆ LieDerivation R M M)
    (m : (ofZero act).H1) : h1OfZeroEquiv act m = m.val := rfl

@[simp] theorem coe_h1OfZeroEquiv_symm_apply [IsLieAbelian M] (act : L →ₗ⁅R⁆ LieDerivation R M M)
    (m : M) : ((h1OfZeroEquiv act).symm m : M) = m := rfl

end OfZero

end Constructors

section Morphisms

variable {R M₁ L₁ M₂ L₂ M₃ L₃ M₄ L₄ : Type*} [CommRing R]
variable [LieRing M₁] [LieAlgebra R M₁] [LieRing L₁] [LieAlgebra R L₁]
variable [LieRing M₂] [LieAlgebra R M₂] [LieRing L₂] [LieAlgebra R L₂]
variable [LieRing M₃] [LieAlgebra R M₃] [LieRing L₃] [LieAlgebra R L₃]
variable [LieRing M₄] [LieAlgebra R M₄] [LieRing L₄] [LieAlgebra R L₄]

/-- A morphism of crossed modules of `R`-Lie algebras from `C₁` to `C₂` is a pair of Lie algebra
homomorphisms `(toFunM, toFunL)` commuting with the boundary maps and the derivation actions. -/
@[ext]
structure Hom (C₁ : CrossedModule R M₁ L₁) (C₂ : CrossedModule R M₂ L₂) where
  /-- The Lie algebra homomorphism on the top Lie algebras `M₁ → M₂`. -/
  toFunM : M₁ →ₗ⁅R⁆ M₂
  /-- The Lie algebra homomorphism on the base Lie algebras `L₁ → L₂`. -/
  toFunL : L₁ →ₗ⁅R⁆ L₂
  /-- Compatibility with the boundary maps: `∂₂(f_M(m)) = f_L(∂₁(m))`. -/
  comm_bdry : ∀ m : M₁, C₂.bdry (toFunM m) = toFunL (C₁.bdry m)
  /-- Equivariance with respect to the actions: `f_M(x · m) = f_L(x) · f_M(m)`. -/
  comm_act : ∀ (x : L₁) (m : M₁), toFunM (C₁.act x m) = C₂.act (toFunL x) (toFunM m)

namespace Hom

variable {C₁ : CrossedModule R M₁ L₁} {C₂ : CrossedModule R M₂ L₂}
variable {C₃ : CrossedModule R M₃ L₃} {C₄ : CrossedModule R M₄ L₄}

/-- The identity morphism on a crossed module. -/
def id (C : CrossedModule R M₁ L₁) : Hom C C where
  toFunM := LieHom.id
  toFunL := LieHom.id
  comm_bdry _ := rfl
  comm_act _ _ := rfl

@[simp] theorem id_toFunM (C : CrossedModule R M₁ L₁) : (id C).toFunM = LieHom.id := rfl

@[simp] theorem id_toFunL (C : CrossedModule R M₁ L₁) : (id C).toFunL = LieHom.id := rfl

/-- Composition of crossed-module morphisms. -/
def comp (g : Hom C₂ C₃) (f : Hom C₁ C₂) : Hom C₁ C₃ where
  toFunM := g.toFunM.comp f.toFunM
  toFunL := g.toFunL.comp f.toFunL
  comm_bdry m := by simp only [LieHom.comp_apply, g.comm_bdry, f.comm_bdry]
  comm_act x m := by simp only [LieHom.comp_apply, f.comm_act, g.comm_act]

@[simp] theorem comp_toFunM (g : Hom C₂ C₃) (f : Hom C₁ C₂) :
    (g.comp f).toFunM = g.toFunM.comp f.toFunM := rfl

@[simp] theorem comp_toFunL (g : Hom C₂ C₃) (f : Hom C₁ C₂) :
    (g.comp f).toFunL = g.toFunL.comp f.toFunL := rfl

@[simp] theorem id_comp (f : Hom C₁ C₂) : (id C₂).comp f = f := by ext <;> rfl

@[simp] theorem comp_id (f : Hom C₁ C₂) : f.comp (id C₁) = f := by ext <;> rfl

@[simp] theorem comp_assoc (h : Hom C₃ C₄) (g : Hom C₂ C₃) (f : Hom C₁ C₂) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext <;> rfl

/-- A crossed-module morphism carries `C₁.rangeIdeal` into `C₂.rangeIdeal`. -/
theorem toFunL_mem_rangeIdeal (f : Hom C₁ C₂) {x : L₁} (hx : x ∈ C₁.rangeIdeal) :
    f.toFunL x ∈ C₂.rangeIdeal := by
  rcases (C₁.mem_rangeIdeal x).mp hx with ⟨m, rfl⟩
  exact ⟨f.toFunM m, f.comm_bdry m⟩

/-- A crossed-module morphism carries `C₁.kerIdeal` into `C₂.kerIdeal`. -/
theorem toFunM_mem_kerIdeal (f : Hom C₁ C₂) {m : M₁} (hm : m ∈ C₁.kerIdeal) :
    f.toFunM m ∈ C₂.kerIdeal := by
  rw [mem_kerIdeal, f.comm_bdry, (C₁.mem_kerIdeal m).mp hm, map_zero]

/-- The Lie algebra homomorphism `H⁰(C₁) → H⁰(C₂)` induced by a morphism of crossed modules. -/
def mapH0 (f : Hom C₁ C₂) : C₁.H0 →ₗ⁅R⁆ C₂.H0 :=
  C₁.rangeIdeal.liftQ (C₂.mkH0.comp f.toFunL) fun x hx => by
    rw [LieHom.mem_ker, LieHom.comp_apply, C₂.mkH0_eq_zero_iff]
    exact f.toFunL_mem_rangeIdeal hx

@[simp] theorem mapH0_mk (f : Hom C₁ C₂) (x : L₁) :
    f.mapH0 (LieSubmodule.Quotient.mk x) = LieSubmodule.Quotient.mk (f.toFunL x) := by
  simp [mapH0]

/-- Evaluation of `f.mapH0` on `C₁.mkH0 x`. -/
theorem mapH0_mkH0 (f : Hom C₁ C₂) (x : L₁) :
    f.mapH0 (C₁.mkH0 x) = C₂.mkH0 (f.toFunL x) :=
  mapH0_mk f x

@[simp] theorem mapH0_comp_mkH0 (f : Hom C₁ C₂) :
    f.mapH0.comp C₁.mkH0 = C₂.mkH0.comp f.toFunL := by
  ext x; simp

/-- Functoriality of `mapH0` on identity morphisms. -/
@[simp] theorem mapH0_id (C : CrossedModule R M₁ L₁) : (id C).mapH0 = LieHom.id := by
  apply C.rangeIdeal.lieHom_qext
  intro x; simp [LieIdeal.mkQ_apply]

/-- Functoriality of `mapH0` on compositions. -/
@[simp] theorem mapH0_comp (g : Hom C₂ C₃) (f : Hom C₁ C₂) :
    (g.comp f).mapH0 = g.mapH0.comp f.mapH0 := by
  apply C₁.rangeIdeal.lieHom_qext
  intro x; simp [LieIdeal.mkQ_apply]

/-- The Lie algebra homomorphism `H¹(C₁) → H¹(C₂)` induced by a morphism of crossed modules. -/
def mapH1 (f : Hom C₁ C₂) : C₁.H1 →ₗ⁅R⁆ C₂.H1 where
  toFun m := ⟨f.toFunM m.val, f.toFunM_mem_kerIdeal m.property⟩
  map_add' _ _ := Subtype.ext (map_add f.toFunM _ _)
  map_smul' _ _ := Subtype.ext (map_smul f.toFunM _ _)
  map_lie' := Subtype.ext (LieHom.map_lie f.toFunM _ _)

@[simp] theorem coe_mapH1_apply (f : Hom C₁ C₂) (m : C₁.H1) : (f.mapH1 m : M₂) = f.toFunM m := rfl

/-- Functoriality of `mapH1` on identity morphisms. -/
@[simp] theorem mapH1_id (C : CrossedModule R M₁ L₁) : (id C).mapH1 = LieHom.id := by ext m; rfl

/-- Functoriality of `mapH1` on compositions. -/
@[simp] theorem mapH1_comp (g : Hom C₂ C₃) (f : Hom C₁ C₂) :
    (g.comp f).mapH1 = g.mapH1.comp f.mapH1 := by ext m; rfl

/-- A morphism of crossed modules is a **quasi-isomorphism** if the induced Lie algebra
homomorphisms on `H¹` and `H⁰` are both bijective. -/
def IsQuasiIso (f : Hom C₁ C₂) : Prop :=
  Function.Bijective f.mapH1 ∧ Function.Bijective f.mapH0

/-- Unfolding characterization of `Hom.IsQuasiIso`. -/
theorem isQuasiIso_iff (f : Hom C₁ C₂) :
    f.IsQuasiIso ↔ Function.Bijective f.mapH1 ∧ Function.Bijective f.mapH0 := Iff.rfl

/-- The identity morphism on a crossed module is a quasi-isomorphism. -/
theorem IsQuasiIso.id (C : CrossedModule R M₁ L₁) : (Hom.id C).IsQuasiIso := by
  rw [isQuasiIso_iff, mapH1_id, mapH0_id]
  exact ⟨Function.bijective_id, Function.bijective_id⟩

/-- The composite of two quasi-isomorphisms is a quasi-isomorphism. -/
theorem IsQuasiIso.comp {g : Hom C₂ C₃} {f : Hom C₁ C₂}
    (hg : g.IsQuasiIso) (hf : f.IsQuasiIso) : (g.comp f).IsQuasiIso := by
  rw [isQuasiIso_iff, mapH1_comp, mapH0_comp]
  exact ⟨hg.1.comp hf.1, hg.2.comp hf.2⟩

/-- A morphism whose component maps `toFunM` and `toFunL` are bijective is a quasi-isomorphism. -/
theorem IsQuasiIso.of_bijective {f : Hom C₁ C₂}
    (hM : Function.Bijective f.toFunM) (hL : Function.Bijective f.toFunL) : f.IsQuasiIso := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro m₁ m₂ h
    exact Subtype.ext (hM.1 (congrArg Subtype.val h))
  · intro m₂
    obtain ⟨m₁, hm₁⟩ := hM.2 m₂.val
    refine ⟨⟨m₁, ?_⟩, Subtype.ext hm₁⟩
    rw [mem_kerIdeal]
    apply hL.1
    rw [map_zero, ← f.comm_bdry, hm₁]
    exact (C₂.mem_kerIdeal _).mp m₂.property
  · intro q₁ q₂ h
    obtain ⟨x₁, rfl⟩ := C₁.mkH0_surjective q₁
    obtain ⟨x₂, rfl⟩ := C₁.mkH0_surjective q₂
    rw [← sub_eq_zero, ← map_sub, ← map_sub, mapH0_mkH0, C₂.mkH0_eq_zero_iff] at h
    rcases (C₂.mem_rangeIdeal _).mp h with ⟨m₂, hm₂⟩
    obtain ⟨m₁, rfl⟩ := hM.2 m₂
    rw [f.comm_bdry] at hm₂
    have hx : C₁.bdry m₁ = x₁ - x₂ := hL.1 (by simpa [map_sub] using hm₂)
    rw [← sub_eq_zero, ← map_sub, C₁.mkH0_eq_zero_iff]
    exact ⟨m₁, hx⟩
  · intro q₂
    obtain ⟨x₂, rfl⟩ := C₂.mkH0_surjective q₂
    obtain ⟨x₁, rfl⟩ := hL.2 x₂
    exact ⟨C₁.mkH0 x₁, mapH0_mkH0 f x₁⟩

/-- The induced Lie algebra equivalence `H⁰(C₁) ≃ₗ⁅R⁆ H⁰(C₂)` of a quasi-isomorphism. -/
noncomputable def IsQuasiIso.h0Equiv {f : Hom C₁ C₂} (hf : f.IsQuasiIso) :
    C₁.H0 ≃ₗ⁅R⁆ C₂.H0 :=
  LieEquiv.ofBijective f.mapH0 hf.2

/-- The induced Lie algebra equivalence `H¹(C₁) ≃ₗ⁅R⁆ H¹(C₂)` of a quasi-isomorphism. -/
noncomputable def IsQuasiIso.h1Equiv {f : Hom C₁ C₂} (hf : f.IsQuasiIso) :
    C₁.H1 ≃ₗ⁅R⁆ C₂.H1 :=
  LieEquiv.ofBijective f.mapH1 hf.1

@[simp] theorem IsQuasiIso.h0Equiv_apply {f : Hom C₁ C₂} (hf : f.IsQuasiIso) (x : C₁.H0) :
    hf.h0Equiv x = f.mapH0 x := rfl

@[simp] theorem IsQuasiIso.h1Equiv_apply {f : Hom C₁ C₂} (hf : f.IsQuasiIso) (m : C₁.H1) :
    hf.h1Equiv m = f.mapH1 m := rfl

end Hom

end Morphisms

section QuotientBridge

variable {R M L L' : Type*} [CommRing R]
variable [LieRing M] [LieAlgebra R M] [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']

/-- A Lie algebra homomorphism `φ : L → L'` annihilating the boundary of a crossed module `C`
induces a morphism of crossed modules `C → ofLieAlgebra R L'`. -/
def toOfLieAlgebra (C : CrossedModule R M L) (φ : L →ₗ⁅R⁆ L')
    (hφ : ∀ m : M, φ (C.bdry m) = 0) : Hom C (ofLieAlgebra R L') where
  toFunM := 0
  toFunL := φ
  comm_bdry m := by simp [hφ m]
  comm_act _ _ := rfl

@[simp] theorem toOfLieAlgebra_toFunM (C : CrossedModule R M L) (φ : L →ₗ⁅R⁆ L')
    (hφ : ∀ m : M, φ (C.bdry m) = 0) : (C.toOfLieAlgebra φ hφ).toFunM = 0 := rfl

@[simp] theorem toOfLieAlgebra_toFunL (C : CrossedModule R M L) (φ : L →ₗ⁅R⁆ L')
    (hφ : ∀ m : M, φ (C.bdry m) = 0) : (C.toOfLieAlgebra φ hφ).toFunL = φ := rfl

/-- Evaluating `(C.toOfLieAlgebra φ hφ).mapH0` under `h0OfLieAlgebraEquiv` recovers `φ`. -/
theorem h0OfLieAlgebraEquiv_mapH0_toOfLieAlgebra_mk (C : CrossedModule R M L)
    (φ : L →ₗ⁅R⁆ L') (hφ : ∀ m : M, φ (C.bdry m) = 0) (x : L) :
    h0OfLieAlgebraEquiv R L'
      ((C.toOfLieAlgebra φ hφ).mapH0 (LieSubmodule.Quotient.mk x)) = φ x := by
  simp

/-- A morphism `C.toOfLieAlgebra φ hφ : C → ofLieAlgebra R L'` is a quasi-isomorphism if and only
if `C.bdry` is injective, `φ` is surjective, and `ker φ = im(C.bdry)`. -/
theorem isQuasiIso_toOfLieAlgebra_iff (C : CrossedModule R M L) (φ : L →ₗ⁅R⁆ L')
    (hφ : ∀ m : M, φ (C.bdry m) = 0) :
    (C.toOfLieAlgebra φ hφ).IsQuasiIso ↔
      Function.Injective C.bdry ∧ Function.Surjective φ ∧ ∀ x, φ x = 0 ↔ x ∈ C.rangeIdeal := by
  have hle : C.rangeIdeal ≤ φ.ker := by
    intro x hx
    rcases (C.mem_rangeIdeal x).mp hx with ⟨m, rfl⟩
    exact hφ m
  have hcomp :
      ((h0OfLieAlgebraEquiv R L' : (ofLieAlgebra R L').H0 → L') ∘
        (C.toOfLieAlgebra φ hφ).mapH0) = C.rangeIdeal.liftQ φ hle := by
    funext q
    obtain ⟨x, rfl⟩ := C.mkH0_surjective q
    simp [Function.comp_apply]
  have hH1 : Function.Bijective (C.toOfLieAlgebra φ hφ).mapH1 ↔ Function.Injective C.bdry := by
    rw [← C.subsingleton_h1_iff]
    constructor
    · intro hbij; exact ⟨fun a b => hbij.1 (Subsingleton.elim _ _)⟩
    · intro hsub; exact ⟨fun a b _ => Subsingleton.elim a b, fun y => ⟨0, Subsingleton.elim _ y⟩⟩
  have hH0 :
      Function.Bijective (C.toOfLieAlgebra φ hφ).mapH0 ↔
        Function.Surjective φ ∧ ∀ x, φ x = 0 ↔ x ∈ C.rangeIdeal := by
    have hbij :
        Function.Bijective (C.toOfLieAlgebra φ hφ).mapH0 ↔
          Function.Bijective (C.rangeIdeal.liftQ φ hle) := by
      rw [← hcomp]
      exact (Function.Bijective.of_comp_iff' (h0OfLieAlgebraEquiv R L').bijective _).symm
    rw [hbij]
    constructor
    · intro ⟨hinj, hsurj⟩
      refine ⟨fun y => ?_, fun x => ⟨fun hx => ?_, fun hx => hle hx⟩⟩
      · obtain ⟨q, rfl⟩ := hsurj y
        obtain ⟨x, rfl⟩ := C.mkH0_surjective q
        exact ⟨x, (C.rangeIdeal.liftQ_apply φ hle x).symm⟩
      · have hq : C.rangeIdeal.liftQ φ hle (C.mkH0 x) = C.rangeIdeal.liftQ φ hle 0 := by
          simpa using hx
        exact (C.mkH0_eq_zero_iff x).mp (hinj hq)
    · intro ⟨hsurj, hker⟩
      refine ⟨(C.rangeIdeal.liftQ_injective_iff φ hle).mpr fun x hx => (hker x).mp hx,
        (C.rangeIdeal.liftQ_surjective_iff φ hle).mpr hsurj⟩
  rw [Hom.isQuasiIso_iff, hH1, hH0]

/-- The canonical crossed-module morphism `C → ofLieAlgebra R (L ⧸ C.rangeIdeal)`. -/
def toQuotient (C : CrossedModule R M L) : Hom C (ofLieAlgebra R (L ⧸ C.rangeIdeal)) :=
  C.toOfLieAlgebra C.mkH0 C.mkH0_bdry

@[simp] theorem toQuotient_toFunM (C : CrossedModule R M L) : C.toQuotient.toFunM = 0 := rfl

@[simp] theorem toQuotient_toFunL (C : CrossedModule R M L) : C.toQuotient.toFunL = C.mkH0 := rfl

/-- `C.toQuotient : C → ofLieAlgebra R (L ⧸ C.rangeIdeal)` is a quasi-isomorphism if and only if
`C.bdry` is injective. -/
theorem isQuasiIso_toQuotient_iff (C : CrossedModule R M L) :
    C.toQuotient.IsQuasiIso ↔ Function.Injective C.bdry := by
  rw [toQuotient, isQuasiIso_toOfLieAlgebra_iff]
  simp [C.mkH0_surjective]

/-- Given a crossed module `C` and a Lie algebra equivalence `e : (L ⧸ C.rangeIdeal) ≃ₗ⁅R⁆ L'`,
the induced crossed-module morphism `C → ofLieAlgebra R L'`. -/
def homOfQuotientEquiv (C : CrossedModule R M L) (e : (L ⧸ C.rangeIdeal) ≃ₗ⁅R⁆ L') :
    Hom C (ofLieAlgebra R L') :=
  C.toOfLieAlgebra (e.toLieHom.comp C.mkH0) fun m => by simp

@[simp] theorem homOfQuotientEquiv_toFunM (C : CrossedModule R M L)
    (e : (L ⧸ C.rangeIdeal) ≃ₗ⁅R⁆ L') : (C.homOfQuotientEquiv e).toFunM = 0 := rfl

@[simp] theorem homOfQuotientEquiv_toFunL (C : CrossedModule R M L)
    (e : (L ⧸ C.rangeIdeal) ≃ₗ⁅R⁆ L') :
    (C.homOfQuotientEquiv e).toFunL = e.toLieHom.comp C.mkH0 := rfl

/-- `C.homOfQuotientEquiv e` is a quasi-isomorphism if and only if `C.bdry` is injective. -/
theorem isQuasiIso_homOfQuotientEquiv_iff (C : CrossedModule R M L)
    (e : (L ⧸ C.rangeIdeal) ≃ₗ⁅R⁆ L') :
    (C.homOfQuotientEquiv e).IsQuasiIso ↔ Function.Injective C.bdry := by
  rw [homOfQuotientEquiv, isQuasiIso_toOfLieAlgebra_iff]
  have hsurj : Function.Surjective (e.toLieHom.comp C.mkH0) :=
    e.surjective.comp C.mkH0_surjective
  have hker : ∀ x : L, (e.toLieHom.comp C.mkH0) x = 0 ↔ x ∈ C.rangeIdeal := by
    intro x; simp [LieHom.comp_apply]
  exact ⟨fun h => h.1, fun h => ⟨h, hsurj, hker⟩⟩

/-- Given a crossed module `C` with injective boundary and a Lie algebra equivalence
`e : (L ⧸ C.rangeIdeal) ≃ₗ⁅R⁆ L'`, the bundled quasi-isomorphism `C → ofLieAlgebra R L'`. -/
def quasiIsoOfQuotientEquiv (C : CrossedModule R M L) (h_inj : Function.Injective C.bdry)
    (e : (L ⧸ C.rangeIdeal) ≃ₗ⁅R⁆ L') :
    { f : Hom C (ofLieAlgebra R L') // f.IsQuasiIso } :=
  ⟨C.homOfQuotientEquiv e, (C.isQuasiIso_homOfQuotientEquiv_iff e).mpr h_inj⟩

@[simp] theorem coe_quasiIsoOfQuotientEquiv (C : CrossedModule R M L)
    (h_inj : Function.Injective C.bdry) (e : (L ⧸ C.rangeIdeal) ≃ₗ⁅R⁆ L') :
    (C.quasiIsoOfQuotientEquiv h_inj e : Hom C (ofLieAlgebra R L')) =
      C.homOfQuotientEquiv e := rfl

end QuotientBridge

section Witnesses

/-- The quotient morphism from the center ideal crossed module of the Heisenberg Lie algebra to
its quotient Lie algebra is a quasi-isomorphism over any commutative ring. -/
theorem isQuasiIso_toQuotient_ofLieIdeal_center_heisenberg (R : Type*) [CommRing R] :
    (ofLieIdeal (LieAlgebra.center R (TauCeti.heisenberg R))).toQuotient.IsQuasiIso :=
  (isQuasiIso_toQuotient_iff _).mpr (ofLieIdeal_bdry_injective _)

variable (R : Type*) [CommRing R] [Nontrivial R]

/-- The ideal crossed module of the center inside the three-dimensional Heisenberg Lie algebra has
nontrivial zeroth cohomology `H⁰`. -/
theorem nontrivial_h0_ofLieIdeal_center_heisenberg :
    Nontrivial (ofLieIdeal (LieAlgebra.center R (TauCeti.heisenberg R))).H0 := by
  refine ⟨0, (ofLieIdeal (LieAlgebra.center R (TauCeti.heisenberg R))).mkH0
    (TauCeti.heisenbergX R), fun h => ?_⟩
  have hx : TauCeti.heisenbergX R ∈ LieAlgebra.center R (TauCeti.heisenberg R) := by
    have hmem := ((ofLieIdeal (LieAlgebra.center R (TauCeti.heisenberg R))).mkH0_eq_zero_iff
      (TauCeti.heisenbergX R)).mp h.symm
    simpa [ofLieIdeal_rangeIdeal] using hmem
  have hzero : ⁅TauCeti.heisenbergY R, TauCeti.heisenbergX R⁆ = 0 :=
    hx (TauCeti.heisenbergY R)
  rw [TauCeti.lie_heisenbergY_heisenbergX, neg_eq_zero] at hzero
  exact TauCeti.heisenbergZ_ne_zero hzero

/-- The adjoint derivation crossed module of the three-dimensional Heisenberg Lie algebra has
nontrivial first cohomology `H¹` (its central line `R ∙ z`). -/
theorem nontrivial_h1_adjoint_heisenberg :
    Nontrivial (adjoint R (TauCeti.heisenberg R)).H1 := by
  have hz : TauCeti.heisenbergZ R ∈ (adjoint R (TauCeti.heisenberg R)).kerIdeal := by
    rw [adjoint_kerIdeal]
    intro a
    exact TauCeti.lie_heisenbergZ a
  refine ⟨0, ⟨TauCeti.heisenbergZ R, hz⟩, fun h => ?_⟩
  exact TauCeti.heisenbergZ_ne_zero (congrArg Subtype.val h).symm

/-- The quotient morphism out of the adjoint derivation crossed module of the Heisenberg Lie
algebra is not a quasi-isomorphism, witnessing that `IsQuasiIso` is non-vacuous in both
directions. -/
theorem not_isQuasiIso_toQuotient_adjoint_heisenberg :
    ¬ (adjoint R (TauCeti.heisenberg R)).toQuotient.IsQuasiIso := by
  rw [isQuasiIso_toQuotient_iff, ← subsingleton_h1_iff]
  exact not_subsingleton_iff_nontrivial.mpr (nontrivial_h1_adjoint_heisenberg R)

/-- The trivial crossed module `ofLieAlgebra R (TauCeti.heisenberg R)` has nontrivial `H⁰`. -/
theorem nontrivial_h0_ofLieAlgebra_heisenberg :
    Nontrivial (ofLieAlgebra R (TauCeti.heisenberg R)).H0 := by
  refine ⟨0, (ofLieAlgebra R (TauCeti.heisenberg R)).mkH0 (TauCeti.heisenbergZ R), fun h => ?_⟩
  have hval := congrArg (h0OfLieAlgebraEquiv R (TauCeti.heisenberg R)) h
  simp only [map_zero, h0OfLieAlgebraEquiv_mkH0] at hval
  exact TauCeti.heisenbergZ_ne_zero hval.symm

end Witnesses

end CrossedModule

end LieAlgebra
