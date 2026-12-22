module

public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.SimpleRing.Field

import Mathlib.LinearAlgebra.Matrix.Module
import TauCeti.RingTheory.Jacobson.MulOpposite

/-!
# Left and Right Primitive Rings, Artinian Collapse, and Endomorphism Separation

This module develops the structure theory of left and right primitive unital rings, their
equivalent ideal- and module-theoretic characterizations, their position in the noncommutative
ring hierarchy, collapse theorems in the commutative and left Artinian settings, matrix Morita
invariance, and the infinite-dimensional endomorphism ring separation witness:

- **Left and right primitive rings (`IsLeftPrimitiveRing`, `IsRightPrimitiveRing`)**: defined via
  existence of a universe-small faithful simple left module (resp. on `Rᵐᵒᵖ`), bridged to arbitrary
  universe faithful simple modules, primitive ideals (`Ideal.IsPrimitive`), maximal left ideals
  containing no nonzero two-sided ideal (`(∀ x : R, r * x ∈ M) → r = 0`), four-way `List.TFAE`
  equivalence `isLeftPrimitiveRing_tfae`, and quotient characterization
  `Ideal.Quotient.isLeftPrimitiveRing_iff_isPrimitive` /
  `TwoSidedIdeal.isLeftPrimitiveRing_quotient_iff_isPrimitive`.
- **Hierarchy and collapse theorems**: every simple unital ring is both left and right primitive;
  every left or right primitive ring is nontrivial, has zero Jacobson radical
  (`Ring.jacobson R = ⊥`), and is a prime ring (`IsPrimeRing R`); over a commutative ring, left
  primitivity, simplicity, and being a field coincide; over a left Artinian ring, left primitivity
  coincides with simplicity; and for any nonempty finite index type `n`, `Matrix n n R` is left
  primitive iff `R` is.
- **Infinite-dimensional endomorphism ring separation (`Module.End.finiteRankIdeal`)**: for any
  division ring `D` and non-finitely-generated left `D`-vector space `V` (instantiated concretely by
  `ℕ →₀ ℚ`), `V` is a faithful simple left `Module.End D V`-module making `Module.End D V` left
  primitive, whereas the finite-rank operators form a proper nonzero two-sided ideal
  (`Module.End.finiteRankIdeal D V ≠ ⊥` and `≠ ⊤`), proving `¬ IsSimpleRing (Module.End D V)`.
  Meanwhile `ℤ` is a prime ring with `Ring.jacobson ℤ = ⊥` that is not left primitive.

## Main declarations

* `IsLeftPrimitiveRing`, `isLeftPrimitiveRing_iff`, `IsRightPrimitiveRing`,
  `isRightPrimitiveRing_iff`, `RingEquiv.isLeftPrimitiveRing_iff`,
  `RingEquiv.isRightPrimitiveRing_iff`.
* `isLeftPrimitiveRing_iff_isPrimitive_bot`,
  `isLeftPrimitiveRing_iff_exists_isMaximal_forall_mul_mem`,
  `IsLeftPrimitiveRing.of_faithful_simple_module`,
  `isLeftPrimitiveRing_iff_exists_faithful_simple_ulift`, `isLeftPrimitiveRing_tfae`,
  `Ideal.Quotient.isLeftPrimitiveRing_iff_isPrimitive`,
  `TwoSidedIdeal.isLeftPrimitiveRing_quotient_iff_isPrimitive`.
* `IsSimpleRing.instIsLeftPrimitiveRing`, `IsSimpleRing.instIsRightPrimitiveRing`,
  `IsLeftPrimitiveRing.instNontrivial`, `IsLeftPrimitiveRing.jacobson_eq_bot`,
  `IsLeftPrimitiveRing.instIsPrimeRing`, `IsRightPrimitiveRing.instNontrivial`,
  `IsRightPrimitiveRing.jacobson_eq_bot`, `IsRightPrimitiveRing.instIsPrimeRing`.
* `CommRing.isLeftPrimitiveRing_iff_isSimpleRing`, `CommRing.isLeftPrimitiveRing_iff_isField`,
  `IsArtinianRing.isLeftPrimitiveRing_iff_isSimpleRing`,
  `Matrix.isLeftPrimitiveRing_iff`.
* `Module.End.instIsLeftPrimitiveRing`, `Module.End.finiteRankIdeal`,
  `Module.End.finiteRankIdeal_ne_bot`, `Module.End.finiteRankIdeal_ne_top`,
  `Module.End.not_isSimpleRing_of_not_finite`,
  `Module.End.isLeftPrimitiveRing_and_not_isSimpleRing_finsupp_rat`,
  `Int.jacobson_eq_bot`, `Int.not_isLeftPrimitiveRing`,
  `Int.isPrimeRing_and_jacobson_eq_bot_and_not_isLeftPrimitiveRing`.
-/

public section

universe u v w

/-! ### 1. Definitions and equivalent characterizations of left and right primitivity -/

section PrimitiveDefs

/-- An associative unital ring `R : Type u` is *left primitive* if there exists a simple faithful
left `R`-module (canonically witnessed in `Type u`, and equivalent to existence in any universe by
`IsLeftPrimitiveRing.of_faithful_simple_module`). -/
class IsLeftPrimitiveRing (R : Type u) [Ring R] : Prop where
  /-- Existence of a faithful simple left `R`-module in `Type u`. -/
  exists_faithful_simple' :
    ∃ (M : Type u) (instG : AddCommGroup M) (instM : Module R M),
      @IsSimpleModule R _ M instG instM ∧ @FaithfulSMul R M instM.toSMul

/-- An associative unital ring `R` is *right primitive* if its opposite ring `Rᵐᵒᵖ` is left
primitive. -/
class IsRightPrimitiveRing (R : Type u) [Ring R] : Prop where
  /-- Left primitivity of the opposite ring `Rᵐᵒᵖ`. -/
  mulOpposite' : IsLeftPrimitiveRing Rᵐᵒᵖ

variable {R : Type u} [Ring R]

/-- Characterization of `IsLeftPrimitiveRing R` as existence of a faithful simple left `R`-module
in `Type u`. -/
@[simp, grind =]
theorem isLeftPrimitiveRing_iff :
    IsLeftPrimitiveRing R ↔
      ∃ (M : Type u) (instG : AddCommGroup M) (instM : Module R M),
        @IsSimpleModule R _ M instG instM ∧ @FaithfulSMul R M instM.toSMul :=
  ⟨fun h ↦ h.exists_faithful_simple', fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsRightPrimitiveRing R` as left primitivity of `Rᵐᵒᵖ`. -/
@[simp, grind =]
theorem isRightPrimitiveRing_iff :
    IsRightPrimitiveRing R ↔ IsLeftPrimitiveRing Rᵐᵒᵖ :=
  ⟨fun h ↦ h.mulOpposite', fun h ↦ ⟨h⟩⟩

/-- Any faithful simple left `R`-module `M : Type v` in an arbitrary universe `v` witnesses that
`R` is left primitive. -/
theorem IsLeftPrimitiveRing.of_faithful_simple_module (M : Type v) [AddCommGroup M] [Module R M]
    [IsSimpleModule R M] [hF : FaithfulSMul R M] : IsLeftPrimitiveRing R := by
  have hbot : Module.annihilator R M = ⊥ := Module.annihilator_eq_bot.mpr hF
  have hprim : (⊥ : Ideal R).IsPrimitive := hbot ▸ Ideal.isPrimitive_annihilator M
  obtain ⟨N, instA, instM, hSN, hNann⟩ := hprim.exists_annihilator
  exact ⟨⟨N, instA, instM, hSN, Module.annihilator_eq_bot.mp hNann⟩⟩

/-- **Primitive-ideal characterization**: `R` is left primitive if and only if `(⊥ : Ideal R)` is a
primitive ideal (`∃ M : Ideal R, M.IsMaximal ∧ Module.annihilator R (R ⧸ M) = ⊥`). -/
theorem isLeftPrimitiveRing_iff_isPrimitive_bot :
    IsLeftPrimitiveRing R ↔ (⊥ : Ideal R).IsPrimitive := by
  refine ⟨fun ⟨⟨M, _, _, _, hF⟩⟩ ↦ ?_, fun hprim ↦ ?_⟩
  · have hbot : Module.annihilator R M = ⊥ := Module.annihilator_eq_bot.mpr hF
    exact hbot ▸ Ideal.isPrimitive_annihilator M
  · obtain ⟨N, instA, instM, hSN, hNann⟩ := hprim.exists_annihilator
    exact ⟨⟨N, instA, instM, hSN, Module.annihilator_eq_bot.mp hNann⟩⟩

/-- **Maximal left ideal core characterization**: `R` is left primitive if and only if there exists
a maximal left ideal `M : Ideal R` containing no nonzero two-sided ideal of `R`, i.e. satisfying
`(∀ x : R, r * x ∈ M) → r = 0` for all `r : R`. -/
theorem isLeftPrimitiveRing_iff_exists_isMaximal_forall_mul_mem :
    IsLeftPrimitiveRing R ↔
      ∃ M : Ideal R, M.IsMaximal ∧ ∀ r : R, (∀ x : R, r * x ∈ M) → r = 0 := by
  rw [isLeftPrimitiveRing_iff_isPrimitive_bot, Ideal.isPrimitive_iff_exists_isMaximal]
  refine exists_congr fun M ↦ and_congr_right fun _ ↦ ?_
  rw [Submodule.eq_bot_iff]
  refine forall_congr' fun r ↦ imp_congr_left ?_
  rw [Module.mem_annihilator]
  refine ⟨fun h x ↦ ?_, fun h q ↦ ?_⟩
  · have h0 := h (Submodule.Quotient.mk x)
    change Submodule.Quotient.mk (r * x) = (0 : R ⧸ M) at h0
    exact (Submodule.Quotient.mk_eq_zero M).mp h0
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective M q
    change Submodule.Quotient.mk (r * x) = (0 : R ⧸ M)
    exact (Submodule.Quotient.mk_eq_zero M).mpr (h x)

/-- Universe-polymorphic characterization of `IsLeftPrimitiveRing`: `R : Type u` is left primitive
iff it admits a faithful simple left module in `Type (max u v)` for any universe `v`. -/
theorem isLeftPrimitiveRing_iff_exists_faithful_simple_ulift :
    IsLeftPrimitiveRing R ↔
      ∃ (M : Type (max u v)) (instG : AddCommGroup M) (instM : Module R M),
        @IsSimpleModule R _ M instG instM ∧ @FaithfulSMul R M instM.toSMul := by
  refine ⟨fun ⟨⟨M, _, _, _, _⟩⟩ ↦ ?_, fun ⟨M, _, _, _, _⟩ ↦
    IsLeftPrimitiveRing.of_faithful_simple_module M⟩
  refine ⟨ULift.{v} M, inferInstance, inferInstance,
    IsSimpleModule.congr ULift.moduleEquiv, ⟨fun {r₁ r₂} h ↦ ?_⟩⟩
  exact eq_of_smul_eq_smul fun m : M ↦ congrArg ULift.down (h (ULift.up m))

variable (R) in
/-- **Four-way equivalence (`TFAE`) for left primitive rings**:
1. `IsLeftPrimitiveRing R`;
2. `(⊥ : Ideal R).IsPrimitive`;
3. `∃ M : Ideal R, M.IsMaximal ∧ ∀ r : R, (∀ x : R, r * x ∈ M) → r = 0`;
4. existence of a faithful simple left `R`-module in `Type u`. -/
theorem isLeftPrimitiveRing_tfae :
    List.TFAE
      [IsLeftPrimitiveRing R,
       (⊥ : Ideal R).IsPrimitive,
       ∃ M : Ideal R, M.IsMaximal ∧ ∀ r : R, (∀ x : R, r * x ∈ M) → r = 0,
       ∃ (S : Type u) (instG : AddCommGroup S) (instM : Module R S),
         @IsSimpleModule R _ S instG instM ∧ @FaithfulSMul R S instM.toSMul] := by
  tfae_have 1 ↔ 2 := isLeftPrimitiveRing_iff_isPrimitive_bot
  tfae_have 1 ↔ 3 := isLeftPrimitiveRing_iff_exists_isMaximal_forall_mul_mem
  tfae_have 1 ↔ 4 := isLeftPrimitiveRing_iff
  tfae_finish

private lemma isLeftPrimitiveRing_of_ringEquiv {A : Type*} [Ring A] {B : Type*} [Ring B]
    (f : A ≃+* B) [IsLeftPrimitiveRing A] : IsLeftPrimitiveRing B := by
  obtain ⟨⟨M, _, _, hSM, _⟩⟩ := ‹IsLeftPrimitiveRing A›
  let _ : Module B M := Module.compHom M f.symm.toRingHom
  have : RingHomSurjective f.symm.toRingHom := ⟨f.symm.surjective⟩
  let l : M →ₛₗ[f.symm.toRingHom] M :=
    { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have : IsSimpleModule B M :=
    (LinearMap.isSimpleModule_iff_of_bijective l Function.bijective_id).mpr hSM
  have : FaithfulSMul B M := ⟨fun h ↦
    f.symm.injective (eq_of_smul_eq_smul (α := M) h)⟩
  exact IsLeftPrimitiveRing.of_faithful_simple_module M

/-- Ring isomorphisms preserve and reflect `IsLeftPrimitiveRing`. -/
theorem RingEquiv.isLeftPrimitiveRing_iff {S : Type v} [Ring S] (e : R ≃+* S) :
    IsLeftPrimitiveRing R ↔ IsLeftPrimitiveRing S :=
  ⟨fun _ ↦ isLeftPrimitiveRing_of_ringEquiv e, fun _ ↦ isLeftPrimitiveRing_of_ringEquiv e.symm⟩

/-- Ring isomorphisms preserve and reflect `IsRightPrimitiveRing`. -/
theorem RingEquiv.isRightPrimitiveRing_iff {S : Type v} [Ring S] (e : R ≃+* S) :
    IsRightPrimitiveRing R ↔ IsRightPrimitiveRing S :=
  (_root_.isRightPrimitiveRing_iff (R := R)).trans
    (e.op.isLeftPrimitiveRing_iff.trans (_root_.isRightPrimitiveRing_iff (R := S)).symm)

/-- **Quotient characterization of primitive ideals (`Ideal` form)**: for any two-sided ideal
`I : Ideal R`, the quotient ring `R ⧸ I` is left primitive if and only if `I` is a primitive ideal
of `R`. -/
theorem Ideal.Quotient.isLeftPrimitiveRing_iff_isPrimitive (I : Ideal R) [I.IsTwoSided] :
    IsLeftPrimitiveRing (R ⧸ I) ↔ I.IsPrimitive := by
  rw [isLeftPrimitiveRing_iff_isPrimitive_bot, Ideal.isPrimitive_iff_exists_isMaximal,
    Ideal.isPrimitive_iff_exists_isMaximal]
  let π : R →+* R ⧸ I := Ideal.Quotient.mk I
  have : RingHomSurjective π := ⟨Ideal.Quotient.mk_surjective⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨J, hJ, hann⟩
    have : IsSimpleModule (R ⧸ I) ((R ⧸ I) ⧸ J) :=
      isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hJ)
    let _ : Module R ((R ⧸ I) ⧸ J) := Module.compHom ((R ⧸ I) ⧸ J) π
    let f : ((R ⧸ I) ⧸ J) →ₛₗ[π] ((R ⧸ I) ⧸ J) :=
      { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have : IsSimpleModule R ((R ⧸ I) ⧸ J) :=
      (LinearMap.isSimpleModule_iff_of_bijective f Function.bijective_id).mpr ‹_›
    have hannR : Module.annihilator R ((R ⧸ I) ⧸ J) = I := by
      ext r
      rw [Module.mem_annihilator]
      change (∀ x : (R ⧸ I) ⧸ J, π r • x = 0) ↔ r ∈ I
      rw [← Module.mem_annihilator (R := R ⧸ I), hann, Submodule.mem_bot]
      exact Ideal.Quotient.eq_zero_iff_mem
    exact (Ideal.isPrimitive_iff_exists_isMaximal I).mp
      (hannR ▸ Ideal.isPrimitive_annihilator ((R ⧸ I) ⧸ J))
  · rintro ⟨M, hM, rfl⟩
    have : IsSimpleModule R (R ⧸ M) :=
      isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hM)
    have htor := Module.isTorsionBySet_annihilator R (R ⧸ M)
    let _ : Module (R ⧸ Module.annihilator R (R ⧸ M)) (R ⧸ M) := htor.module
    have : IsSimpleModule (R ⧸ Module.annihilator R (R ⧸ M)) (R ⧸ M) :=
      (htor.semilinearMap.isSimpleModule_iff_of_bijective Function.bijective_id).mp ‹_›
    have hannQ : Module.annihilator (R ⧸ Module.annihilator R (R ⧸ M)) (R ⧸ M) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro q hq
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hr : r ∈ Module.annihilator R (R ⧸ M) :=
        Module.mem_annihilator.mpr fun x ↦ Module.mem_annihilator.mp hq x
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hr
    exact (Ideal.isPrimitive_iff_exists_isMaximal ⊥).mp
      (hannQ ▸ Ideal.isPrimitive_annihilator (R ⧸ M))

/-- **Quotient characterization of primitive ideals (`TwoSidedIdeal` form)**: for any two-sided
ideal `I : TwoSidedIdeal R`, `R ⧸ I` is left primitive if and only if `I.asIdeal` is primitive. -/
theorem TwoSidedIdeal.isLeftPrimitiveRing_quotient_iff_isPrimitive (I : TwoSidedIdeal R) :
    IsLeftPrimitiveRing (R ⧸ I) ↔ I.asIdeal.IsPrimitive :=
  Ideal.Quotient.isLeftPrimitiveRing_iff_isPrimitive I.asIdeal

end PrimitiveDefs

/-! ### 2. Ring hierarchy, commutative and Artinian collapse, and matrix invariance -/

section HierarchyAndCollapse

namespace IsSimpleRing

/-- Every simple unital ring is left primitive. -/
instance instIsLeftPrimitiveRing (R : Type u) [Ring R] [IsSimpleRing R] :
    IsLeftPrimitiveRing R := by
  rw [isLeftPrimitiveRing_iff_isPrimitive_bot, Ideal.isPrimitive_iff_exists_isMaximal]
  obtain ⟨M, hM⟩ := Ideal.exists_maximal R
  refine ⟨M, hM, ?_⟩
  let A : TwoSidedIdeal R := (Module.annihilator R (R ⧸ M)).toTwoSided
  have hA_ne_top : A ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ Module.annihilator R (R ⧸ M) := by
      have : (1 : R) ∈ A := htop.symm ▸ TwoSidedIdeal.mem_top R
      rwa [Ideal.mem_toTwoSided] at this
    have h0 := Module.mem_annihilator.mp h1 (Submodule.Quotient.mk 1)
    rw [one_smul] at h0
    exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr ((Submodule.Quotient.mk_eq_zero M).mp h0))
  have hAbot : A = ⊥ := (IsSimpleOrder.eq_bot_or_eq_top A).resolve_right hA_ne_top
  ext r
  rw [Submodule.mem_bot, ← TwoSidedIdeal.mem_bot R, ← hAbot, Ideal.mem_toTwoSided]

/-- Every simple unital ring is right primitive. -/
instance instIsRightPrimitiveRing (R : Type u) [Ring R] [IsSimpleRing R] :
    IsRightPrimitiveRing R :=
  ⟨inferInstance⟩

end IsSimpleRing

namespace IsLeftPrimitiveRing

/-- Every left primitive ring is nontrivial (`0 ≠ 1`). -/
instance instNontrivial (R : Type u) [Ring R] [IsLeftPrimitiveRing R] :
    Nontrivial R := by
  have hprim := isLeftPrimitiveRing_iff_isPrimitive_bot.mp ‹IsLeftPrimitiveRing R›
  rw [← not_subsingleton_iff_nontrivial]
  exact fun _ ↦ hprim.ne_top (Subsingleton.elim _ _)

/-- Every left primitive ring has zero Jacobson radical (`Ring.jacobson R = ⊥`). -/
theorem jacobson_eq_bot (R : Type u) [Ring R] [IsLeftPrimitiveRing R] :
    Ring.jacobson R = ⊥ :=
  le_bot_iff.mp (isLeftPrimitiveRing_iff_isPrimitive_bot.mp ‹IsLeftPrimitiveRing R›).jacobson_le

/-- Every left primitive ring is a prime ring (`IsPrimeRing R`). -/
instance instIsPrimeRing (R : Type u) [Ring R] [IsLeftPrimitiveRing R] :
    IsPrimeRing R := by
  have hprim := isLeftPrimitiveRing_iff_isPrimitive_bot.mp ‹IsLeftPrimitiveRing R›
  exact ⟨TwoSidedIdeal.isPrime_of_isPrimitive (P := ⊥) (by simpa using hprim)⟩

end IsLeftPrimitiveRing

namespace IsRightPrimitiveRing

/-- Every right primitive ring is nontrivial (`0 ≠ 1`). -/
instance instNontrivial (R : Type u) [Ring R] [IsRightPrimitiveRing R] :
    Nontrivial R := by
  have : IsLeftPrimitiveRing Rᵐᵒᵖ := ‹IsRightPrimitiveRing R›.mulOpposite'
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Rᵐᵒᵖ
  exact ⟨⟨x.unop, y.unop, fun h ↦ hxy (MulOpposite.unop_injective h)⟩⟩

/-- Every right primitive ring has zero Jacobson radical (`Ring.jacobson R = ⊥`). -/
theorem jacobson_eq_bot (R : Type u) [Ring R] [IsRightPrimitiveRing R] :
    Ring.jacobson R = ⊥ := by
  have : IsLeftPrimitiveRing Rᵐᵒᵖ := ‹IsRightPrimitiveRing R›.mulOpposite'
  have hop : Ring.jacobson Rᵐᵒᵖ = ⊥ := IsLeftPrimitiveRing.jacobson_eq_bot Rᵐᵒᵖ
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hxop : MulOpposite.op x ∈ Ring.jacobson Rᵐᵒᵖ :=
    TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hx
  rw [hop, Submodule.mem_bot] at hxop
  exact MulOpposite.op_injective hxop

/-- Every right primitive ring is a prime ring (`IsPrimeRing R`). -/
instance instIsPrimeRing (R : Type u) [Ring R] [IsRightPrimitiveRing R] :
    IsPrimeRing R := by
  have : IsLeftPrimitiveRing Rᵐᵒᵖ := ‹IsRightPrimitiveRing R›.mulOpposite'
  have : IsPrimeRing Rᵐᵒᵖ := inferInstance
  have : Nontrivial R := inferInstance
  rw [isPrimeRing_iff_forall_mul_mul_eq_zero]
  refine ⟨inferInstance, fun a b hab ↦ ?_⟩
  have hop := (isPrimeRing_iff_forall_mul_mul_eq_zero (R := Rᵐᵒᵖ)).mp inferInstance |>.2
    (MulOpposite.op b) (MulOpposite.op a) fun r ↦ by
      obtain ⟨x, rfl⟩ := MulOpposite.op_surjective r
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← mul_assoc, hab x, MulOpposite.op_zero]
  exact hop.symm.imp (fun h ↦ MulOpposite.op_injective h) (fun h ↦ MulOpposite.op_injective h)

end IsRightPrimitiveRing

/-- **Commutative collapse (simplicity criterion)**: a commutative ring `R` is left primitive if
and only if `R` is a simple ring. -/
theorem CommRing.isLeftPrimitiveRing_iff_isSimpleRing (R : Type u) [CommRing R] :
    IsLeftPrimitiveRing R ↔ IsSimpleRing R := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  have hmax : (⊥ : Ideal R).IsMaximal :=
    (Ideal.isPrimitive_iff_isMaximal (⊥ : Ideal R)).mp
      (isLeftPrimitiveRing_iff_isPrimitive_bot.mp ‹_›)
  have hnt : Nontrivial R := inferInstance
  refine @IsSimpleRing.of_eq_bot_or_eq_top R _ hnt fun I ↦ ?_
  rw [or_iff_not_imp_left]
  intro hI
  have hlt : (⊥ : Ideal R) < I.asIdeal :=
    bot_lt_iff_ne_bot.mpr fun h0 ↦ hI (TwoSidedIdeal.asIdeal_injective (by simpa using h0))
  exact TwoSidedIdeal.asIdeal_injective (by simpa using Ideal.isMaximal_def.mp hmax |>.2 _ hlt)

/-- **Commutative collapse (field criterion)**: a commutative ring `R` is left primitive if and
only if `R` is a field. -/
theorem CommRing.isLeftPrimitiveRing_iff_isField (R : Type u) [CommRing R] :
    IsLeftPrimitiveRing R ↔ IsField R :=
  (CommRing.isLeftPrimitiveRing_iff_isSimpleRing R).trans (isSimpleRing_iff_isField R)

/-- **Artinian collapse**: a left Artinian ring `R` is left primitive if and only if `R` is a
simple ring. -/
theorem IsArtinianRing.isLeftPrimitiveRing_iff_isSimpleRing (R : Type u) [Ring R]
    [IsArtinianRing R] : IsLeftPrimitiveRing R ↔ IsSimpleRing R := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  have : IsSemisimpleRing R :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (IsLeftPrimitiveRing.jacobson_eq_bot R)
  have hprime : (⊥ : TwoSidedIdeal R).IsPrime := (inferInstance : IsPrimeRing R).isPrime_bot
  have hnt : Nontrivial R := inferInstance
  refine @IsSimpleRing.of_eq_bot_or_eq_top R _ hnt fun I ↦ ?_
  obtain ⟨L, hL⟩ := ComplementedLattice.exists_isCompl I.asIdeal
  have hmul : ∀ a ∈ I.asIdeal, ∀ b ∈ L, a * b ∈ (⊥ : TwoSidedIdeal R).asIdeal := by
    intro a ha b hb
    have hmem : a * b ∈ I.asIdeal ⊓ L :=
      ⟨TwoSidedIdeal.mem_asIdeal.mpr (I.mul_mem_right a b (TwoSidedIdeal.mem_asIdeal.mp ha)),
       L.mul_mem_left a hb⟩
    rw [hL.inf_eq_bot, Submodule.mem_bot] at hmem
    rw [hmem]
    exact Submodule.zero_mem _
  rcases ((TwoSidedIdeal.isPrime_iff_forall_ideal_mul_le (P := ⊥)).mp hprime).2 I.asIdeal L
    (Ideal.mul_le.mpr hmul) with hI0 | hL0
  · have hIbot : I.asIdeal = ⊥ := le_bot_iff.mp (fun x hx ↦ TwoSidedIdeal.mem_bot R |>.mp (hI0 hx))
    exact Or.inl (TwoSidedIdeal.asIdeal_injective (by simpa using hIbot))
  · have hLbot : L = ⊥ := le_bot_iff.mp (fun x hx ↦ TwoSidedIdeal.mem_bot R |>.mp (hL0 hx))
    have hItop : I.asIdeal = ⊤ := by
      have hsup := hL.sup_eq_top
      rwa [hLbot, sup_bot_eq] at hsup
    exact Or.inr (TwoSidedIdeal.asIdeal_injective (by simpa using hItop))

section MatrixInvariance

open scoped Matrix.Module

/-- **Matrix Morita invariance of left primitivity**: for any nonempty finite index type `n`,
`Matrix n n R` is left primitive if and only if `R` is left primitive. -/
theorem Matrix.isLeftPrimitiveRing_iff (R : Type u) [Ring R] (n : Type v) [Fintype n]
    [DecidableEq n] [Nonempty n] :
    IsLeftPrimitiveRing (Matrix n n R) ↔ IsLeftPrimitiveRing R := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  refine ⟨fun ⟨⟨N, _, _, hSN, hFN⟩⟩ ↦ ?_, fun ⟨⟨M, _, _, hSM, hFM⟩⟩ ↦ ?_⟩
  · let e : Matrix n n R := Matrix.single i₀ i₀ 1
    let _ : Module R N := Module.compHom N (Matrix.scalar n)
    have hscalar_single : ∀ (i j : n) (r : R),
        Matrix.scalar n r * Matrix.single i j (1 : R) = Matrix.single i j r := fun i j r ↦ by
      rw [Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul, Matrix.smul_single, smul_eq_mul,
        mul_one]
    let Ssub : Submodule R N :=
      { carrier := {x : N | e • x = x}
        zero_mem' := smul_zero e
        add_mem' := fun {a b} ha hb ↦ by change e • (a + b) = a + b; rw [smul_add, ha, hb]
        smul_mem' := fun r {x} hx ↦ by
          change e • (Matrix.scalar n r • x) = Matrix.scalar n r • x
          have hcomm : e * Matrix.scalar n r = Matrix.scalar n r * e := by
            rw [hscalar_single, Matrix.scalar_apply, ← Matrix.op_smul_eq_mul_diagonal,
              Matrix.smul_single, op_smul_eq_mul, one_mul]
          rw [← mul_smul, hcomm, mul_smul, hx] }
    have hS_nt : Nontrivial Ssub := by
      have : Nontrivial N := IsSimpleModule.nontrivial (Matrix n n R) N
      obtain ⟨y, hy⟩ := exists_ne (0 : N)
      have hsum : ∑ i : n, (Matrix.single i i (1 : R)) • y = y := by
        rw [← Finset.sum_smul, Matrix.sum_single_one, one_smul]
      have ⟨j, hj⟩ : ∃ j : n, (Matrix.single j j (1 : R)) • y ≠ 0 := by
        by_contra! hall
        exact hy (hsum.symm.trans (Finset.sum_eq_zero fun i _ ↦ hall i))
      have hsub : (Matrix.single i₀ j (1 : R)) • y ≠ 0 := fun h0 ↦ hj <| by
        calc (Matrix.single j j (1 : R)) • y
          _ = (Matrix.single j i₀ (1 : R) * Matrix.single i₀ j (1 : R)) • y := by
              rw [Matrix.single_mul_single_same, one_mul]
          _ = (Matrix.single j i₀ (1 : R)) • ((Matrix.single i₀ j (1 : R)) • y) := mul_smul _ _ _
          _ = 0 := by rw [h0, smul_zero]
      refine ⟨⟨0, ⟨(Matrix.single i₀ j (1 : R)) • y, ?_⟩,
        fun h ↦ hsub (congrArg Subtype.val h).symm⟩⟩
      change e • ((Matrix.single i₀ j (1 : R)) • y) = (Matrix.single i₀ j (1 : R)) • y
      rw [← mul_smul, show e * Matrix.single i₀ j 1 = Matrix.single i₀ j 1 by
        simp [e, Matrix.single_mul_single_same]]
    have : IsSimpleModule R Ssub := by
      rw [isSimpleModule_iff_toSpanSingleton_surjective]
      refine ⟨hS_nt, fun x hx w ↦ ?_⟩
      have hx_self : e • (x : N) = x := x.property
      have hw_self : e • (w : N) = w.val := w.property
      have hxN : (x : N) ≠ 0 := fun h ↦ hx (Subtype.ext h)
      obtain ⟨A, hA⟩ := IsSimpleModule.toSpanSingleton_surjective (Matrix n n R) hxN (w : N)
      refine ⟨A i₀ i₀, Subtype.ext ?_⟩
      change Matrix.scalar n (A i₀ i₀) • (x : N) = (w : N)
      calc Matrix.scalar n (A i₀ i₀) • (x : N)
        _ = Matrix.scalar n (A i₀ i₀) • (e • (x : N)) := by rw [hx_self]
        _ = (Matrix.scalar n (A i₀ i₀) * e) • (x : N) := (mul_smul _ _ _).symm
        _ = (e * A * e) • (x : N) := by
            rw [hscalar_single, Matrix.single_mul_mul_single, one_mul, mul_one]
        _ = e • (A • (e • (x : N))) := by rw [mul_smul, mul_smul]
        _ = e • (A • (x : N)) := by rw [hx_self]
        _ = e • (w : N) := by rw [LinearMap.toSpanSingleton_apply] at hA; rw [hA]
        _ = (w : N) := hw_self
    have : FaithfulSMul R Ssub := by
      refine ⟨fun {r₁ r₂} hr ↦ ?_⟩
      suffices hmat : Matrix.scalar n r₁ = Matrix.scalar n r₂ by
        have := congrFun (congrFun hmat i₀) i₀
        simpa [Matrix.scalar_apply] using this
      apply eq_of_smul_eq_smul (α := N)
      intro y
      have hsum : ∀ r : R, Matrix.scalar n r • y =
          ∑ i : n, (Matrix.single i i₀ (1 : R)) •
            (Matrix.scalar n r • ((Matrix.single i₀ i (1 : R)) • y)) := by
        intro r
        have hcomm : ∀ i : n,
            Matrix.single i i₀ (1 : R) * (Matrix.scalar n r * Matrix.single i₀ i (1 : R)) =
            Matrix.scalar n r * Matrix.single i i (1 : R) := fun i ↦ by
          rw [hscalar_single, Matrix.single_mul_single_same, one_mul, hscalar_single]
        simp_rw [← mul_smul, hcomm]
        rw [← Finset.sum_smul, ← Finset.mul_sum, Matrix.sum_single_one, mul_one]
      rw [hsum r₁, hsum r₂]
      refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
      have hmem : (Matrix.single i₀ i (1 : R)) • y ∈ Ssub := by
        change e • ((Matrix.single i₀ i (1 : R)) • y) = (Matrix.single i₀ i (1 : R)) • y
        rw [← mul_smul, show e * Matrix.single i₀ i 1 = Matrix.single i₀ i 1 by
          simp [e, Matrix.single_mul_single_same]]
      exact congrArg Subtype.val (hr ⟨(Matrix.single i₀ i (1 : R)) • y, hmem⟩)
    exact IsLeftPrimitiveRing.of_faithful_simple_module Ssub
  · have : Nontrivial M := IsSimpleModule.nontrivial R M
    have : IsSimpleModule (Matrix n n R) (n → M) := by
      rw [isSimpleModule_iff_toSpanSingleton_surjective]
      refine ⟨inferInstance, fun v hv w ↦ ?_⟩
      have ⟨j, hvj⟩ : ∃ j : n, v j ≠ 0 := by
        by_contra! hall
        exact hv (funext hall)
      have hgen : ∀ i : n, ∃ r : R, r • v j = w i := fun i ↦
        IsSimpleModule.toSpanSingleton_surjective R hvj (w i)
      choose r hr using hgen
      refine ⟨Matrix.of (fun i k ↦ if k = j then r i else 0), ?_⟩
      ext i
      simp [Matrix.Module.smul_apply, hr i]
    have : FaithfulSMul (Matrix n n R) (n → M) := ⟨fun {A B} hAB ↦ by
      ext i j
      apply eq_of_smul_eq_smul (α := M)
      intro m
      have h := congrFun (hAB (Pi.single j m)) i
      simpa [Matrix.Module.smul_apply, Pi.single_apply] using h⟩
    exact IsLeftPrimitiveRing.of_faithful_simple_module (n → M)

end MatrixInvariance

end HierarchyAndCollapse

/-! ### 3. Infinite-dimensional endomorphism ring witness and integer separation -/

section EndomorphismSeparation

namespace Module.End

/-- Over any division ring `D` and nontrivial left `D`-vector space `V`, `Module.End D V` is a left
primitive ring. -/
instance instIsLeftPrimitiveRing (D V : Type*) [DivisionRing D] [AddCommGroup V]
    [Module D V] [Nontrivial V] : IsLeftPrimitiveRing (Module.End D V) :=
  IsLeftPrimitiveRing.of_faithful_simple_module V

end Module.End

/-- The **finite-rank endomorphism ideal**
$F(V) = \{f \in \mathrm{End}_D(V) \mid \mathrm{im}(f) \text{ is finitely generated over } D\}$
of a vector space `V` over a division ring `D`, bundled as a `TwoSidedIdeal (Module.End D V)`. -/
def Module.End.finiteRankIdeal (D V : Type*) [DivisionRing D] [AddCommGroup V] [Module D V] :
    TwoSidedIdeal (Module.End D V) :=
  TwoSidedIdeal.mk' {f : Module.End D V | Module.Finite D (LinearMap.range f)}
    (by
      change Module.Finite D (LinearMap.range (0 : Module.End D V))
      rw [LinearMap.range_zero]
      infer_instance)
    (fun {f g} hf hg ↦ by
      have : Module.Finite D (LinearMap.range f) := hf
      have : Module.Finite D (LinearMap.range g) := hg
      have hle := LinearMap.range_add_le f g
      exact Module.Finite.of_injective (Submodule.inclusion hle)
        (Submodule.inclusion_injective hle))
    (fun {f} hf ↦ by
      change Module.Finite D (LinearMap.range (-f))
      rw [LinearMap.range_neg]
      exact hf)
    (fun {h f} hf ↦ by
      have : Module.Finite D (LinearMap.range f) := hf
      change Module.Finite D (LinearMap.range (h.comp f))
      rw [LinearMap.range_comp]
      infer_instance)
    (fun {f h} hf ↦ by
      have : Module.Finite D (LinearMap.range f) := hf
      have hle := LinearMap.range_comp_le_range h f
      exact Module.Finite.of_injective (Submodule.inclusion hle)
        (Submodule.inclusion_injective hle))

/-- Definitional carrier expansion of `Module.End.finiteRankIdeal`. -/
theorem Module.End.finiteRankIdeal_def (D V : Type*) [DivisionRing D] [AddCommGroup V]
    [Module D V] :
    (Module.End.finiteRankIdeal D V : Set (Module.End D V)) =
      {f : Module.End D V | Module.Finite D (LinearMap.range f)} :=
  TwoSidedIdeal.coe_mk' _ _ _ _ _ _

/-- Membership criterion for `Module.End.finiteRankIdeal`: `f` has finite rank iff
`LinearMap.range f` is finitely generated over `D`. -/
@[simp, grind =]
theorem Module.End.mem_finiteRankIdeal_iff {D V : Type*} [DivisionRing D] [AddCommGroup V]
    [Module D V] {f : Module.End D V} :
    f ∈ Module.End.finiteRankIdeal D V ↔ Module.Finite D (LinearMap.range f) :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ f

/-- Whenever `V` is nontrivial, `Module.End.finiteRankIdeal D V` is nonzero (`≠ ⊥`), witnessed by a
rank-`1` projection onto a nonzero vector. -/
theorem Module.End.finiteRankIdeal_ne_bot (D V : Type*) [DivisionRing D] [AddCommGroup V]
    [Module D V] [Nontrivial V] : Module.End.finiteRankIdeal D V ≠ ⊥ := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hv₀_bot : v₀ ∉ (⊥ : Submodule D V) := by simp [hv₀]
  obtain ⟨lf, _, hlv₀⟩ := LinearMap.exists_extend_of_notMem
    (0 : (⊥ : Submodule D V) →ₗ[D] D) hv₀_bot (1 : D)
  let p : Module.End D V := (LinearMap.toSpanSingleton D V v₀).comp lf
  have hp_v₀ : p v₀ = v₀ := by simp [p, hlv₀]
  have hp_ne : p ≠ 0 := fun hp0 ↦ hv₀ (by simpa [hp0] using hp_v₀.symm)
  have hp_mem : p ∈ Module.End.finiteRankIdeal D V := by
    rw [Module.End.mem_finiteRankIdeal_iff]
    have hle : LinearMap.range p ≤ D ∙ v₀ :=
      (LinearMap.range_comp_le_range lf (LinearMap.toSpanSingleton D V v₀)).trans
        (by rw [LinearMap.span_singleton_eq_range])
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  exact fun hbot ↦ hp_ne ((TwoSidedIdeal.mem_bot _).mp (hbot ▸ hp_mem))

/-- Whenever `V` is not finitely generated over `D` (`¬ Module.Finite D V`), the finite-rank ideal
`Module.End.finiteRankIdeal D V` is proper (`≠ ⊤`). -/
theorem Module.End.finiteRankIdeal_ne_top (D V : Type*) [DivisionRing D] [AddCommGroup V]
    [Module D V] (hinf : ¬ Module.Finite D V) : Module.End.finiteRankIdeal D V ≠ ⊤ := by
  intro htop
  have hid : (1 : Module.End D V) ∈ Module.End.finiteRankIdeal D V :=
    htop ▸ TwoSidedIdeal.mem_top _
  rw [Module.End.mem_finiteRankIdeal_iff] at hid
  have hEq : LinearMap.range (1 : Module.End D V) = ⊤ := LinearMap.range_id
  rw [hEq] at hid
  exact hinf (Module.Finite.equiv (Submodule.topEquiv : (⊤ : Submodule D V) ≃ₗ[D] V))

/-- **Endomorphism separation over infinite-dimensional vector spaces**: if `V` is a left `D`-vector
space over a division ring `D` with `¬ Module.Finite D V`, then `Module.End D V` is left primitive
yet *not* a simple ring (`¬ IsSimpleRing (Module.End D V)`). -/
theorem Module.End.not_isSimpleRing_of_not_finite (D V : Type*) [DivisionRing D] [AddCommGroup V]
    [Module D V] (hinf : ¬ Module.Finite D V) :
    IsLeftPrimitiveRing (Module.End D V) ∧ ¬ IsSimpleRing (Module.End D V) := by
  have : Nontrivial V := by
    rw [← not_subsingleton_iff_nontrivial]
    exact fun _ ↦ hinf Module.Finite.of_finite
  refine ⟨inferInstance, fun hS ↦ ?_⟩
  rcases hS.simple.eq_bot_or_eq_top (Module.End.finiteRankIdeal D V) with h | h
  · exact Module.End.finiteRankIdeal_ne_bot D V h
  · exact Module.End.finiteRankIdeal_ne_top D V hinf h

/-- Concrete `[Nontrivial]` witness separating left primitive rings from simple rings:
`Module.End ℚ (ℕ →₀ ℚ)` is nontrivial and left primitive, its finite-rank ideal satisfies
`finiteRankIdeal ≠ ⊥` and `finiteRankIdeal ≠ ⊤`, and `Module.End ℚ (ℕ →₀ ℚ)` is not simple. -/
theorem Module.End.isLeftPrimitiveRing_and_not_isSimpleRing_finsupp_rat :
    Nontrivial (Module.End ℚ (ℕ →₀ ℚ)) ∧
      IsLeftPrimitiveRing (Module.End ℚ (ℕ →₀ ℚ)) ∧
      Module.End.finiteRankIdeal ℚ (ℕ →₀ ℚ) ≠ ⊥ ∧
      Module.End.finiteRankIdeal ℚ (ℕ →₀ ℚ) ≠ ⊤ ∧
      ¬ IsSimpleRing (Module.End ℚ (ℕ →₀ ℚ)) := by
  have hinf : ¬ Module.Finite ℚ (ℕ →₀ ℚ) := by
    rw [Module.finite_finsupp_self_iff]
    rintro (hsub | hfin)
    · exact not_subsingleton ℚ hsub
    · exact not_finite ℕ
  obtain ⟨hprim, hns⟩ := Module.End.not_isSimpleRing_of_not_finite ℚ (ℕ →₀ ℚ) hinf
  exact ⟨inferInstance, hprim, Module.End.finiteRankIdeal_ne_bot ℚ (ℕ →₀ ℚ),
    Module.End.finiteRankIdeal_ne_top ℚ (ℕ →₀ ℚ) hinf, hns⟩

/-- The ring of integers `ℤ` has zero Jacobson radical (`Ring.jacobson ℤ = ⊥`). -/
theorem Int.jacobson_eq_bot : Ring.jacobson ℤ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro n hn
  by_contra hn0
  have hu2 := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hn (-2)
  have hu1 := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hn 2
  rcases Int.isUnit_iff.mp hu2 with h2 | h2 <;> rcases Int.isUnit_iff.mp hu1 with h1 | h1 <;> omega

/-- The ring of integers `ℤ` is *not* left primitive (`¬ IsLeftPrimitiveRing ℤ`). -/
theorem Int.not_isLeftPrimitiveRing : ¬ IsLeftPrimitiveRing ℤ := by
  rw [CommRing.isLeftPrimitiveRing_iff_isField]
  exact Int.not_isField

/-- `ℤ` is a prime ring (`IsPrimeRing ℤ`). -/
theorem Int.isPrimeRing : IsPrimeRing ℤ := by
  rw [isPrimeRing_iff_forall_mul_mul_eq_zero]
  refine ⟨inferInstance, fun a b hab ↦ ?_⟩
  exact mul_eq_zero.mp (by simpa using hab 1)

/-- Concrete `[Nontrivial]` witness separating prime Jacobson-semisimple rings from left primitive
rings: `ℤ` is nontrivial, a prime ring, and satisfies `Ring.jacobson ℤ = ⊥`, yet is not left
primitive. -/
theorem Int.isPrimeRing_and_jacobson_eq_bot_and_not_isLeftPrimitiveRing :
    Nontrivial ℤ ∧ IsPrimeRing ℤ ∧ Ring.jacobson ℤ = ⊥ ∧ ¬ IsLeftPrimitiveRing ℤ :=
  ⟨inferInstance, Int.isPrimeRing, Int.jacobson_eq_bot, Int.not_isLeftPrimitiveRing⟩

end EndomorphismSeparation
