module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.Module.ProjectiveCover.Basic
public import TauCeti.RingTheory.KrullSchmidt.Multiplicity

import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.Algebra.Module.ProjectiveCover.Simple
import TauCeti.RingTheory.Artinian.FiniteLength
import TauCeti.RingTheory.KrullSchmidt.Cancellation
import TauCeti.RingTheory.Semisimple.Schur

/-!
# Projective-Free Modules, Artinian Core Decompositions, and Projective Hom Multiplicity

This module develops projective-free modules (`Module.IsProjectiveFree`), the Artinian
projective-free / projective core decomposition $M \simeq_R U_0 \times P$ together with its
Krull–Schmidt uniqueness, and the projective cover Hom-dimension multiplicity formula
$\dim_k \mathrm{Hom}_A(Q, T) = [Q : P_T]_{\oplus} \cdot \dim_k \mathrm{End}_A(T)$ over left
Artinian $k$-algebras, building directly on Layer 2 `TauCeti.RingTheory.KrullSchmidt` and
`TauCeti.Algebra.Module.ProjectiveCover`.

## Main declarations

- `Module.IsProjectiveFree`: `Prop`-valued predicate on a module `M` over a semiring `R` asserting
  that every complemented projective submodule `C ≤ M` vanishes (`C = ⊥`), with
  `Module.isProjectiveFree_iff`, `LinearEquiv.isProjectiveFree_iff`,
  `Module.IsProjectiveFree.of_isCompl`, `Module.IsProjectiveFree.of_split`,
  `Module.isProjectiveFree_iff_forall_split`,
  `Module.isProjectiveFree_zmod_four_quotient_span_two`, and `Module.not_isProjectiveFree_self`.
- `Module.isProjectiveFree_iff_forall_isIndecomposableModule`,
  `Module.indecomposableMultiplicity_eq_zero_of_isProjectiveFree`,
  `Module.exists_isCompl_isProjectiveFree_projective`,
  `Module.exists_linearEquiv_isProjectiveFree_prod_projective`,
  `Module.nonempty_linearEquiv_right_of_isProjectiveFree_prod_projective`,
  `Module.nonempty_linearEquiv_left_of_isProjectiveFree_prod_projective`,
  `Module.indecomposableMultiplicity_eq_of_isProjectiveFree_prod`: Artinian indecomposable-summand
  criterion, vanishing Krull–Schmidt multiplicity, existence of the projective-free / projective
  decomposition, and Krull–Schmidt uniqueness of both factors.
- `TauCeti.IsProjectiveCover.nonempty_linearMap_linearEquiv_end`,
  `TauCeti.IsProjectiveCover.finrank_linearMap_eq_finrank_end_of_nonempty_linearEquiv`,
  `TauCeti.IsProjectiveCover.subsingleton_linearMap_of_isEmpty_linearEquiv`,
  `TauCeti.IsProjectiveCover.finrank_linearMap_eq_zero_of_isEmpty_linearEquiv`,
  `TauCeti.IsProjectiveCover.nonempty_linearMap_linearEquiv_pi_end`,
  `TauCeti.IsProjectiveCover.finrank_linearMap_eq_multiplicity_mul_finrank_end`,
  `TauCeti.IsProjectiveCover.finrank_linearMap_eq_indecomposableMultiplicity`: projective cover
  dichotomy on finitely generated projective indecomposables and Hom-dimension multiplicity
  formulas over general and algebraically closed fields.
-/

public section

namespace Module

section Semiring

/-- A module `M` over a semiring `R` is **projective-free** (`Module.IsProjectiveFree R M`) if
every complemented submodule `C` of `M` that is projective over `R` is trivial (`C = ⊥`). -/
def IsProjectiveFree (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] : Prop :=
  ∀ C : Submodule R M, (∃ D : Submodule R M, IsCompl C D) → Module.Projective R C → C = ⊥

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- Unfolding characterization of `Module.IsProjectiveFree`. -/
theorem isProjectiveFree_iff :
    IsProjectiveFree R M ↔
      ∀ C : Submodule R M, (∃ D : Submodule R M, IsCompl C D) → Module.Projective R C → C = ⊥ :=
  (Iff.rfl)

/-- Any complemented projective submodule of a projective-free module vanishes. -/
theorem IsProjectiveFree.eq_bot_of_isCompl {C D : Submodule R M} [Module.Projective R C]
    (hM : IsProjectiveFree R M) (hCD : IsCompl C D) : C = ⊥ :=
  hM C ⟨D, hCD⟩ ‹_›

/-- Every subsingleton module is projective-free. -/
@[simp]
theorem isProjectiveFree_of_subsingleton [Subsingleton M] : IsProjectiveFree R M :=
  fun C _ _ ↦ Subsingleton.elim C ⊥

private lemma isProjectiveFree_of_linearEquiv {A B : Type*} [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] (e : A ≃ₗ[R] B) (hA : IsProjectiveFree R A) :
    IsProjectiveFree R B := by
  intro C ⟨D, hCD⟩ hproj
  have hCD' := (Submodule.orderIsoMapComap e.symm).isCompl hCD
  let eqC := C.equivMapOfInjective (e.symm : B →ₗ[R] A) e.symm.injective
  have hbot := hA _ ⟨_, hCD'⟩ (Module.Projective.of_equiv eqC)
  exact (Submodule.orderIsoMapComap e.symm).injective
    (by simpa only [Submodule.orderIsoMapComap_apply, map_bot] using hbot)

/-- Projective-freeness is invariant under `R`-linear equivalences. -/
theorem _root_.LinearEquiv.isProjectiveFree_iff (e : M ≃ₗ[R] N) :
    IsProjectiveFree R M ↔ IsProjectiveFree R N :=
  ⟨isProjectiveFree_of_linearEquiv e, isProjectiveFree_of_linearEquiv e.symm⟩

/-- Over any nontrivial semiring `R`, the regular module `R` is not projective-free. -/
theorem not_isProjectiveFree_self [Nontrivial R] : ¬ IsProjectiveFree R R := by
  intro h
  have hproj : Module.Projective R (⊤ : Submodule R R) :=
    Module.Projective.of_equiv (Submodule.topEquiv.symm : R ≃ₗ[R] (⊤ : Submodule R R))
  exact top_ne_bot (h ⊤ ⟨⊥, isCompl_top_bot⟩ hproj)

end Semiring

section RingBasic

universe u

variable {R : Type*} [Ring R]

private lemma isCompl_map_subtype_sup {M : Type*} [AddCommGroup M] [Module R M]
    {U V : Submodule R M} (hUV : IsCompl U V) {C D : Submodule R U} (hCD : IsCompl C D) :
    IsCompl (C.map U.subtype) (D.map U.subtype ⊔ V) := by
  have hCD_sup : C.map U.subtype ⊔ D.map U.subtype = U := by
    rw [← Submodule.map_sup, hCD.sup_eq_top, Submodule.map_top, Submodule.range_subtype]
  have hCD_disj : Disjoint (C.map U.subtype) (D.map U.subtype) := by
    rw [disjoint_iff, ← Submodule.map_inf U.subtype U.injective_subtype, hCD.disjoint.eq_bot,
      Submodule.map_bot]
  refine ⟨disjoint_iff.mpr ((Submodule.eq_bot_iff _).mpr fun x ⟨hxC, hxDV⟩ ↦ ?_),
    codisjoint_iff.mpr (by rw [← sup_assoc, hCD_sup, hUV.sup_eq_top])⟩
  rcases Submodule.mem_sup.mp hxDV with ⟨d, hd, v, hv, hdv⟩
  have hv0 : v ∈ U ⊓ V := ⟨eq_sub_of_add_eq' hdv ▸
    U.sub_mem (Submodule.map_subtype_le U C hxC) (Submodule.map_subtype_le U D hd), hv⟩
  rw [hUV.disjoint.eq_bot, Submodule.mem_bot] at hv0
  subst hv0; rw [add_zero] at hdv
  have hx0 : x ∈ C.map U.subtype ⊓ D.map U.subtype := ⟨hxC, hdv ▸ hd⟩
  rwa [hCD_disj.eq_bot] at hx0

/-- Any complemented submodule of a projective-free module over a ring is projective-free. -/
theorem IsProjectiveFree.of_isCompl {M : Type*} [AddCommGroup M] [Module R M]
    {U V : Submodule R M} (hM : IsProjectiveFree R M) (hUV : IsCompl U V) :
    IsProjectiveFree R U := by
  intro C ⟨D, hCD⟩ hproj
  let eqC : C ≃ₗ[R] C.map U.subtype := C.equivMapOfInjective U.subtype U.injective_subtype
  have hbot := hM (C.map U.subtype) ⟨D.map U.subtype ⊔ V, isCompl_map_subtype_sup hUV hCD⟩
    (Module.Projective.of_equiv eqC)
  rw [Submodule.eq_bot_iff]
  exact fun c hc ↦ Subtype.ext ((Submodule.mem_bot R).mp (hbot ▸ Submodule.mem_map_of_mem hc))

/-- Any split retract (external direct summand) of a projective-free module over a ring is
projective-free. -/
theorem IsProjectiveFree.of_split {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (hM : IsProjectiveFree R M)
    {i : N →ₗ[R] M} {r : M →ₗ[R] N} (hri : r ∘ₗ i = LinearMap.id) :
    IsProjectiveFree R N := by
  have hinj : Function.Injective i :=
    Function.LeftInverse.injective (fun x ↦ DFunLike.congr_fun hri x)
  have hcompl : IsCompl (LinearMap.range i) (LinearMap.ker (i.rangeRestrict ∘ₗ r)) :=
    LinearMap.isCompl_of_proj fun ⟨_, x, rfl⟩ ↦ Subtype.ext (congrArg i (DFunLike.congr_fun hri x))
  exact ((LinearEquiv.ofInjective i hinj).symm.isProjectiveFree_iff).mp (hM.of_isCompl hcompl)

/-- Any projective split retract of a projective-free module over a ring is a subsingleton. -/
theorem IsProjectiveFree.subsingleton_of_split {M P : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup P] [Module R P] [Module.Projective R P] (hM : IsProjectiveFree R M)
    {i : P →ₗ[R] M} {r : M →ₗ[R] P} (hri : r ∘ₗ i = LinearMap.id) :
    Subsingleton P := by
  have hinj : Function.Injective i :=
    Function.LeftInverse.injective (fun x ↦ DFunLike.congr_fun hri x)
  have hcompl : IsCompl (LinearMap.range i) (LinearMap.ker (i.rangeRestrict ∘ₗ r)) :=
    LinearMap.isCompl_of_proj fun ⟨_, x, rfl⟩ ↦ Subtype.ext (congrArg i (DFunLike.congr_fun hri x))
  have hbot : LinearMap.range i = ⊥ :=
    hM _ ⟨_, hcompl⟩ (Module.Projective.of_equiv (LinearEquiv.ofInjective i hinj))
  refine ⟨fun x y ↦ hinj ?_⟩
  exact ((Submodule.mem_bot R).mp (hbot ▸ ⟨x, rfl⟩)).trans
    ((Submodule.mem_bot R).mp (hbot ▸ ⟨y, rfl⟩)).symm

/-- Split-retract characterization of `Module.IsProjectiveFree`: a module `M` in `Type u` is
projective-free if and only if every projective split retract `P` of `M` in `Type u` is a
subsingleton. -/
theorem isProjectiveFree_iff_forall_split {M : Type u} [AddCommGroup M] [Module R M] :
    IsProjectiveFree R M ↔
      ∀ {P : Type u} [AddCommGroup P] [Module R P] [Module.Projective R P]
        (i : P →ₗ[R] M) (r : M →ₗ[R] P), r ∘ₗ i = LinearMap.id → Subsingleton P := by
  refine ⟨fun hM _ _ _ _ _ _ hri ↦ hM.subsingleton_of_split hri, fun h C ⟨D, hCD⟩ _ ↦ ?_⟩
  let r : M →ₗ[R] C :=
    (LinearMap.fst R C D).comp (Submodule.prodEquivOfIsCompl C D hCD).symm.toLinearMap
  have hsub : Subsingleton C := h C.subtype r (by ext c; simp [r])
  exact (Submodule.eq_bot_iff _).mpr fun x hx ↦ congrArg Subtype.val (hsub.elim (⟨x, hx⟩ : C) 0)

/-- The cyclic `(ZMod 4)`-module `ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}` is nontrivial. -/
theorem nontrivial_zmod_four_quotient_span_two :
    Nontrivial (ZMod 4 ⧸ Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4))) := by
  refine ⟨Submodule.Quotient.mk 0, Submodule.Quotient.mk 1, fun h ↦ ?_⟩
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp
    (by simpa using (Submodule.Quotient.eq _).mp h.symm : (1 : ZMod 4) ∈ _)
  revert hk; fin_cases k <;> decide

/-- Over `ZMod 4`, the nontrivial cyclic quotient `ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}` is
projective-free (`Module.IsProjectiveFree`). -/
theorem isProjectiveFree_zmod_four_quotient_span_two :
    IsProjectiveFree (ZMod 4) (ZMod 4 ⧸ Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4))) := by
  intro C _ hproj
  obtain ⟨s, hs⟩ := hproj.out
  rw [Submodule.eq_bot_iff]
  intro x hx
  have h2q : ∀ y : ZMod 4 ⧸ Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4)),
      (2 : ZMod 4) • y = 0 := fun y ↦ by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_span_singleton.mpr ⟨a, rfl⟩)
  have h2c : (2 : ZMod 4) • (⟨x, hx⟩ : C) = 0 := Subtype.ext (h2q x)
  have hs_mem : ∀ z, s ⟨x, hx⟩ z ∈ Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4)) := fun z ↦ by
    have hz := congrArg (fun f ↦ f z) (s.map_smul (2 : ZMod 4) ⟨x, hx⟩)
    rw [h2c, map_zero, zero_apply, smul_apply, smul_eq_mul] at hz
    have hdiv : ∀ b : ZMod 4, (2 : ZMod 4) * b = 0 →
        b ∈ Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4)) := fun b hb ↦ by
      fin_cases b
      · exact Ideal.zero_mem _
      · exact absurd hb (by decide)
      · exact Ideal.subset_span rfl
      · exact absurd hb (by decide)
    exact hdiv _ hz.symm
  have hsum : ∑ z ∈ (s ⟨x, hx⟩).support, (s ⟨x, hx⟩ z) • id z = 0 := by
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (hs_mem z)
    rw [hk, mul_comm, mul_smul]
    exact Subtype.ext (by simp [h2q z.val])
  have hlin := hs ⟨x, hx⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum, hsum] at hlin
  exact congrArg Subtype.val hlin.symm

/-- Non-vacuity witness: there exists a nontrivial ring `R` and a nontrivial `R`-module `M` that is
projective-free. -/
theorem exists_isProjectiveFree :
    ∃ (R M : Type) (_ : Ring R) (_ : Nontrivial R) (_ : AddCommGroup M) (_ : Module R M)
      (_ : Nontrivial M), IsProjectiveFree R M :=
  ⟨ZMod 4, ZMod 4 ⧸ Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4)), inferInstance,
    ⟨0, 1, by decide⟩, inferInstance, inferInstance, nontrivial_zmod_four_quotient_span_two,
    isProjectiveFree_zmod_four_quotient_span_two⟩

/-- Non-tautology witness: there exists a nontrivial ring `R` and a nontrivial `R`-module `M` that
is not projective-free. -/
theorem exists_not_isProjectiveFree :
    ∃ (R M : Type) (_ : Ring R) (_ : Nontrivial R) (_ : AddCommGroup M) (_ : Module R M)
      (_ : Nontrivial M), ¬ IsProjectiveFree R M :=
  ⟨ℤ, ℤ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    not_isProjectiveFree_self⟩

end RingBasic

section ArtinianDecomposition

universe u₁ u₂ u₃ u₄

variable {R : Type*} [Ring R]

private lemma projective_of_isCompl {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Projective R M] {U V : Submodule R M} (hUV : IsCompl U V) :
    Module.Projective R U := by
  let r : M →ₗ[R] U :=
    (LinearMap.fst R U V).comp (Submodule.prodEquivOfIsCompl U V hUV).symm.toLinearMap
  exact Module.Projective.of_split U.subtype r (by ext u; simp [r])

/-- An Artinian `R`-module `M` is projective-free if and only if no complemented indecomposable
submodule of `M` is projective. -/
theorem isProjectiveFree_iff_forall_isIndecomposableModule {M : Type*} [AddCommGroup M]
    [Module R M] [IsArtinian R M] :
    IsProjectiveFree R M ↔
      ∀ U : Submodule R M, (∃ V : Submodule R M, IsCompl U V) →
        TauCeti.IsIndecomposableModule R U → ¬ Module.Projective R U := by
  refine ⟨fun hM U ⟨V, hUV⟩ hU hproj ↦
    (Submodule.nontrivial_iff_ne_bot.mp hU.nontrivial) (hM U ⟨V, hUV⟩ hproj),
    fun h C ⟨D, hCD⟩ hproj ↦ ?_⟩
  by_contra hC_ne
  have : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC_ne
  obtain ⟨N, Q, hNQ, hN_ind⟩ := TauCeti.exists_isCompl_isIndecomposableModule (A := R) (M := C)
  let eqN : N ≃ₗ[R] N.map C.subtype := N.equivMapOfInjective C.subtype C.injective_subtype
  have hN_proj : Module.Projective R N := projective_of_isCompl hNQ
  exact h (N.map C.subtype) ⟨Q.map C.subtype ⊔ D, isCompl_map_subtype_sup hCD hNQ⟩
    (hN_ind.of_linearEquiv eqN) (Module.Projective.of_equiv eqN)

/-- In any independent spanning finite decomposition `s` of a projective-free module `U₀` into
indecomposable submodules, the multiplicity of any projective module `P` vanishes. -/
theorem decompositionMultiplicity_eq_zero_of_isProjectiveFree {U₀ P : Type*}
    [AddCommGroup U₀] [Module R U₀] [AddCommGroup P] [Module R P] [Module.Projective R P]
    (hU₀ : IsProjectiveFree R U₀) {s : Finset (Submodule R U₀)}
    (hs : ∀ Q ∈ s, TauCeti.IsIndecomposableModule R Q)
    (hsi : s.SupIndep id) (hsup : s.sup id = ⊤) :
    TauCeti.decompositionMultiplicity s P = 0 := by
  rw [TauCeti.decompositionMultiplicity_def]
  have : IsEmpty {Q : Submodule R U₀ // Q ∈ s ∧ Nonempty (↥Q ≃ₗ[R] P)} := ⟨fun ⟨Q, hQs, ⟨eQP⟩⟩ ↦
    (Submodule.nontrivial_iff_ne_bot.mp (hs Q hQs).nontrivial)
      (hU₀ Q ⟨(s.erase Q).sup id, hsi.isCompl_sup_erase hsup hQs⟩
        (Module.Projective.of_equiv eQP.symm))⟩
  exact Nat.card_of_isEmpty

/-- For an Artinian and Noetherian projective-free module `U₀`, the Krull–Schmidt multiplicity of
every projective module `P` in `U₀` is zero (`TauCeti.indecomposableMultiplicity R U₀ P = 0`). -/
theorem indecomposableMultiplicity_eq_zero_of_isProjectiveFree {U₀ P : Type*}
    [AddCommGroup U₀] [Module R U₀] [IsNoetherian R U₀] [IsArtinian R U₀]
    [AddCommGroup P] [Module R P] [Module.Projective R P] (hU₀ : IsProjectiveFree R U₀) :
    TauCeti.indecomposableMultiplicity R U₀ P = 0 := by
  obtain ⟨s, hs, hsi, hsup⟩ :=
    Submodule.exists_finset_isIndecomposableModule_supIndep_sup_eq (A := R) (⊤ : Submodule R U₀)
  rw [← TauCeti.decompositionMultiplicity_eq_indecomposableMultiplicity_of_supIndep hs hsi hsup]
  exact decompositionMultiplicity_eq_zero_of_isProjectiveFree hU₀ hs hsi hsup

/-- For an indecomposable Artinian projective-free module `U₀` (without assuming `IsNoetherian`),
the multiplicity of every projective module `P` in `U₀` is zero. -/
theorem IsProjectiveFree.indecomposableMultiplicity_eq_zero_of_indecomposable
    {U₀ P : Type*} [AddCommGroup U₀] [Module R U₀] [IsArtinian R U₀]
    [AddCommGroup P] [Module R P] [Module.Projective R P]
    (hU₀ : IsProjectiveFree R U₀) (hInd : TauCeti.IsIndecomposableModule R U₀) :
    TauCeti.indecomposableMultiplicity R U₀ P = 0 := by
  refine TauCeti.indecomposableMultiplicity_eq_zero_of_isEmpty_linearEquiv hInd ⟨fun e ↦ ?_⟩
  have hproj : Module.Projective R (⊤ : Submodule R U₀) :=
    Module.Projective.of_equiv (e.symm.trans Submodule.topEquiv.symm)
  have := hInd.nontrivial
  exact top_ne_bot (hU₀ ⊤ ⟨⊥, isCompl_top_bot⟩ hproj)

/-- **Internal Projective-Free / Projective Decomposition**: every Artinian `R`-module `M` admits
complementary submodules `U₀` and `P` (`IsCompl U₀ P`) such that `U₀` is projective-free and `P`
is projective. -/
theorem exists_isCompl_isProjectiveFree_projective {M : Type*} [AddCommGroup M] [Module R M]
    [IsArtinian R M] :
    ∃ U₀ P : Submodule R M, IsCompl U₀ P ∧ IsProjectiveFree R U₀ ∧ Module.Projective R P := by
  let S : Set (Submodule R M) :=
    {U₀ : Submodule R M | ∃ P : Submodule R M, IsCompl U₀ P ∧ Module.Projective R P}
  have htop : (⊤ : Submodule R M) ∈ S :=
    ⟨⊥, isCompl_top_bot, Module.Projective.of_equiv (LinearEquiv.ofSubsingleton (Fin 0 → R) _)⟩
  obtain ⟨U₀, ⟨P, hcompl, hproj⟩, hmin⟩ := IsArtinian.set_has_minimal S ⟨⊤, htop⟩
  refine ⟨U₀, P, hcompl, fun C ⟨D, hCD⟩ hC_proj ↦ ?_, hproj⟩
  by_contra hC_ne
  let D' : Submodule R M := D.map U₀.subtype
  let C' : Submodule R M := C.map U₀.subtype
  have : Module.Projective R C' :=
    Module.Projective.of_equiv (C.equivMapOfInjective U₀.subtype U₀.injective_subtype)
  have hCP_disj : Disjoint C' P := hcompl.disjoint.mono_left (Submodule.map_subtype_le U₀ C)
  let cop : (C' × P) →ₗ[R] ↥(C' ⊔ P) :=
    (C'.subtype.coprod P.subtype).codRestrict (C' ⊔ P) fun p ↦
      Submodule.add_mem_sup p.1.property p.2.property
  have hcop_bij : Function.Bijective cop := by
    refine ⟨fun ⟨c₁, p₁⟩ ⟨c₂, p₂⟩ h ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
    · have hval : (c₁ : M) + p₁ = c₂ + p₂ := congrArg Subtype.val h
      have hc0 : (c₁ : M) - c₂ ∈ C' ⊓ P := ⟨C'.sub_mem c₁.property c₂.property,
        sub_eq_sub_iff_add_eq_add.mpr (hval.trans
          (add_comm _ _)) ▸ P.sub_mem p₂.property p₁.property⟩
      rw [hCP_disj.eq_bot, Submodule.mem_bot] at hc0
      have hc_val : (c₁ : M) = c₂ := sub_eq_zero.mp hc0
      exact Prod.ext (Subtype.ext hc_val) (Subtype.ext (add_left_cancel (hc_val ▸ hval)))
    · rcases Submodule.mem_sup.mp hz with ⟨c, hc, p, hp, rfl⟩
      exact ⟨(⟨c, hc⟩, ⟨p, hp⟩), rfl⟩
  have hDC_disj : Disjoint D' C' := by
    rw [disjoint_iff, ← Submodule.map_inf U₀.subtype U₀.injective_subtype,
      hCD.symm.disjoint.eq_bot, Submodule.map_bot]
  have hD'_lt : D' < U₀ := by
    refine lt_of_le_of_ne (Submodule.map_subtype_le U₀ D) fun hEq ↦ hC_ne ?_
    refine (Submodule.eq_bot_iff _).mpr fun c hc ↦ ?_
    have hc0 : (c : M) ∈ D' ⊓ C' := ⟨hEq.symm ▸ c.property, Submodule.mem_map_of_mem hc⟩
    rw [hDC_disj.eq_bot, Submodule.mem_bot] at hc0
    exact Subtype.ext hc0
  exact hmin D' ⟨C' ⊔ P, isCompl_map_subtype_sup hcompl hCD.symm,
    Module.Projective.of_equiv (LinearEquiv.ofBijective cop hcop_bij)⟩ hD'_lt

/-- **External Projective-Free / Projective Decomposition**: every Artinian `R`-module `M` in
`Type u₁` is `R`-linearly isomorphic to `U₀ × P` for some projective-free `R`-module `U₀` and
projective `R`-module `P` in `Type u₁`. -/
theorem exists_linearEquiv_isProjectiveFree_prod_projective {M : Type u₁} [AddCommGroup M]
    [Module R M] [IsArtinian R M] :
    ∃ (U₀ P : Type u₁) (_ : AddCommGroup U₀) (_ : Module R U₀)
      (_ : AddCommGroup P) (_ : Module R P),
      IsProjectiveFree R U₀ ∧ Module.Projective R P ∧ Nonempty (M ≃ₗ[R] (U₀ × P)) := by
  obtain ⟨U₀, P, hcompl, hU₀, hP⟩ := exists_isCompl_isProjectiveFree_projective (R := R) (M := M)
  exact ⟨U₀, P, inferInstance, inferInstance, inferInstance, inferInstance, hU₀, hP,
    ⟨(Submodule.prodEquivOfIsCompl U₀ P hcompl).symm⟩⟩

private noncomputable def piEquivOfSupIndep {M : Type*} [AddCommGroup M] [Module R M]
    {s : Finset (Submodule R M)} (hsi : s.SupIndep id) (hsup : s.sup id = ⊤) :
    (∀ N : s, ↥(N : Submodule R M)) ≃ₗ[R] M := by
  classical
  have hInt : DirectSum.IsInternal (fun N : s ↦ (N : Submodule R M)) :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
      ⟨hsi.independent, by simpa only [Finset.sup_eq_iSup, iSup_subtype, id_eq] using hsup⟩
  exact (DirectSum.linearEquivFunOnFintype R ↥s (fun N : s ↦ ↥(N : Submodule R M))).symm.trans
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap (fun N : s ↦ (N : Submodule R M))) hInt)

private lemma isInternal_union_image_map {A B M : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup M] [Module R M] [DecidableEq (Submodule R M)]
    {fA : A →ₗ[R] M} {fB : B →ₗ[R] M} (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    (hCompl : IsCompl (LinearMap.range fA) (LinearMap.range fB))
    {sA : Finset (Submodule R A)} {sB : Finset (Submodule R B)}
    (hsA : ∀ N ∈ sA, TauCeti.IsIndecomposableModule R N)
    (hsiA : sA.SupIndep id) (hsupA : sA.sup id = ⊤)
    (hsB : ∀ N ∈ sB, TauCeti.IsIndecomposableModule R N)
    (hsiB : sB.SupIndep id) (hsupB : sB.sup id = ⊤) :
    (∀ Q ∈ sA.image (Submodule.map fA) ∪ sB.image (Submodule.map fB),
      TauCeti.IsIndecomposableModule R Q) ∧
    DirectSum.IsInternal
      (fun Q : ↥(sA.image (Submodule.map fA) ∪ sB.image (Submodule.map fB)) ↦
        (Q : Submodule R M)) := by
  set s' := sA.image (Submodule.map fA)
  set t' := sB.image (Submodule.map fB)
  have hsup' : s'.sup id = LinearMap.range fA :=
    LinearMap.sup_image_map_eq_range_of_sup_eq_top _ hsupA
  have htup' : t'.sup id = LinearMap.range fB :=
    LinearMap.sup_image_map_eq_range_of_sup_eq_top _ hsupB
  have hind : ∀ Q ∈ s' ∪ t', TauCeti.IsIndecomposableModule R Q := fun Q hQ ↦ by
    rcases Finset.mem_union.mp hQ with hQ | hQ
    · obtain ⟨N, hN, rfl⟩ := Finset.mem_image.mp hQ
      exact (hsA N hN).of_linearEquiv (Submodule.equivMapOfInjective fA hfA N)
    · obtain ⟨N, hN, rfl⟩ := Finset.mem_image.mp hQ
      exact (hsB N hN).of_linearEquiv (Submodule.equivMapOfInjective fB hfB N)
  have hsi_u : (s' ∪ t').SupIndep id :=
    (LinearMap.supIndep_image_map fA hfA hsiA).union
      (LinearMap.supIndep_image_map fB hfB hsiB) (hsup' ▸ htup' ▸ hCompl.disjoint)
  have hsup_u : (s' ∪ t').sup id = ⊤ := by rw [Finset.sup_union, hsup', htup', hCompl.sup_eq_top]
  refine ⟨hind, (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨hsi_u.independent, ?_⟩⟩
  simpa only [Finset.sup_eq_iSup, iSup_subtype, id_eq] using hsup_u

private noncomputable def equivProjectiveSummands {A B M : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [Module.Projective R B]
    [AddCommGroup M] [Module R M] [DecidableEq (Submodule R M)]
    (hA : IsProjectiveFree R A) {fA : A →ₗ[R] M} {fB : B →ₗ[R] M}
    (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    {sA : Finset (Submodule R A)} {sB : Finset (Submodule R B)}
    (hsA : ∀ N ∈ sA, TauCeti.IsIndecomposableModule R N)
    (hsiA : sA.SupIndep id) (hsupA : sA.sup id = ⊤)
    (hsiB : sB.SupIndep id) (hsupB : sB.sup id = ⊤) :
    ↥sB ≃ {Q : ↥(sA.image (Submodule.map fA) ∪ sB.image (Submodule.map fB)) //
      Module.Projective R Q.val} := by
  classical
  let s := sA.image (Submodule.map fA) ∪ sB.image (Submodule.map fB)
  have hmem : ∀ Q : ↥s, Q.val ∈ sB.image (Submodule.map fB) ↔ Module.Projective R Q.val :=
    fun Q ↦ by
    refine ⟨fun hQ ↦ ?_, fun hpr ↦ ?_⟩
    · obtain ⟨N, hN, hNQ⟩ := Finset.mem_image.mp hQ
      rw [← hNQ]
      have : Module.Projective R N := projective_of_isCompl (hsiB.isCompl_sup_erase hsupB hN)
      exact Module.Projective.of_equiv (Submodule.equivMapOfInjective fB hfB N)
    · rcases Finset.mem_union.mp Q.property with hU | hP
      · exfalso
        obtain ⟨N, hN, hNQ⟩ := Finset.mem_image.mp hU
        rw [← hNQ] at hpr
        exact (Submodule.nontrivial_iff_ne_bot.mp (hsA N hN).nontrivial)
          (hA N ⟨_, hsiA.isCompl_sup_erase hsupA hN⟩
            (Module.Projective.of_equiv (Submodule.equivMapOfInjective fA hfA N).symm))
      · exact hP
  exact
    { toFun := fun b ↦ ⟨⟨b.val.map fB,
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ b.property)⟩,
        (hmem _).mp (Finset.mem_image_of_mem _ b.property)⟩
      invFun := fun q ↦
        have hq := (hmem q.val).mpr q.property
        ⟨(Finset.mem_image.mp hq).choose, (Finset.mem_image.mp hq).choose_spec.1⟩
      left_inv := fun b ↦ Subtype.ext <| Submodule.map_injective_of_injective hfB
        (Finset.mem_image.mp (Finset.mem_image_of_mem (Submodule.map fB) b.property)).choose_spec.2
      right_inv := fun q ↦ Subtype.ext <| Subtype.ext
        (Finset.mem_image.mp ((hmem q.val).mpr q.property)).choose_spec.2 }

/-- **Uniqueness of the Projective Part**: for Artinian `R`-modules `U₀, P` and Artinian and
Noetherian `R`-modules `U₀', P'` with `U₀, U₀'` projective-free and `P, P'` projective, any
`R`-linear equivalence `(U₀ × P) ≃ₗ[R] (U₀' × P')` induces an `R`-linear equivalence
`P ≃ₗ[R] P'`. -/
theorem nonempty_linearEquiv_right_of_isProjectiveFree_prod_projective
    {U₀ : Type u₁} {P : Type u₂} {U₀' : Type u₃} {P' : Type u₄}
    [AddCommGroup U₀] [Module R U₀] [IsArtinian R U₀]
    [AddCommGroup P] [Module R P] [IsArtinian R P] [Module.Projective R P]
    [AddCommGroup U₀'] [Module R U₀'] [IsNoetherian R U₀'] [IsArtinian R U₀']
    [AddCommGroup P'] [Module R P'] [IsNoetherian R P'] [IsArtinian R P'] [Module.Projective R P']
    (hU₀ : IsProjectiveFree R U₀) (hU₀' : IsProjectiveFree R U₀')
    (e : (U₀ × P) ≃ₗ[R] (U₀' × P')) :
    Nonempty (P ≃ₗ[R] P') := by
  classical
  obtain ⟨sU₀, hsU₀, hsiU₀, hsupU₀⟩ :=
    Submodule.exists_finset_isIndecomposableModule_supIndep_sup_eq (A := R) (⊤ : Submodule R U₀)
  obtain ⟨sP, hsP, hsiP, hsupP⟩ :=
    Submodule.exists_finset_isIndecomposableModule_supIndep_sup_eq (A := R) (⊤ : Submodule R P)
  obtain ⟨sU₀', hsU₀', hsiU₀', hsupU₀'⟩ :=
    Submodule.exists_finset_isIndecomposableModule_supIndep_sup_eq (A := R) (⊤ : Submodule R U₀')
  obtain ⟨sP', hsP', hsiP', hsupP'⟩ :=
    Submodule.exists_finset_isIndecomposableModule_supIndep_sup_eq (A := R) (⊤ : Submodule R P')
  let fU₀ : U₀ →ₗ[R] U₀' × P' := e.toLinearMap ∘ₗ LinearMap.inl R U₀ P
  let fP : P →ₗ[R] U₀' × P' := e.toLinearMap ∘ₗ LinearMap.inr R U₀ P
  have hfU₀ : Function.Injective fU₀ := e.injective.comp LinearMap.inl_injective
  have hfP : Function.Injective fP := e.injective.comp LinearMap.inr_injective
  have hCompl₁ : IsCompl (LinearMap.range fU₀) (LinearMap.range fP) := by
    rw [show LinearMap.range fU₀ = (LinearMap.range (LinearMap.inl R U₀ P)).map e.toLinearMap from
        LinearMap.range_comp _ _,
      show LinearMap.range fP = (LinearMap.range (LinearMap.inr R U₀ P)).map e.toLinearMap from
        LinearMap.range_comp _ _]
    exact (Submodule.orderIsoMapComap e).isCompl LinearMap.isCompl_range_inl_inr
  obtain ⟨hs₁, hInt₁⟩ := isInternal_union_image_map hfU₀ hfP hCompl₁
    hsU₀ hsiU₀ hsupU₀ hsP hsiP hsupP
  obtain ⟨hs₂, hInt₂⟩ := isInternal_union_image_map
    (fA := LinearMap.inl R U₀' P') (fB := LinearMap.inr R U₀' P')
    LinearMap.inl_injective LinearMap.inr_injective LinearMap.isCompl_range_inl_inr
    hsU₀' hsiU₀' hsupU₀' hsP' hsiP' hsupP'
  obtain ⟨σ, hσ⟩ := TauCeti.exists_equiv_linearEquiv_of_finset
    (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩)
    hs₁ hInt₁ hs₂ hInt₂
  let eImg₁ := equivProjectiveSummands hU₀ hfU₀ hfP hsU₀ hsiU₀ hsupU₀ hsiP hsupP
  let eImg₂ := equivProjectiveSummands hU₀'
    (fA := LinearMap.inl R U₀' P') (fB := LinearMap.inr R U₀' P')
    LinearMap.inl_injective LinearMap.inr_injective hsU₀' hsiU₀' hsupU₀' hsiP' hsupP'
  let σProj := Equiv.subtypeEquiv σ (p := fun Q ↦ Module.Projective R Q.val)
    (q := fun Q' ↦ Module.Projective R Q'.val) fun Q ↦
      ⟨fun hQ ↦ by have := hQ; exact Module.Projective.of_equiv (hσ Q).some,
       fun hQ' ↦ by have := hQ'; exact Module.Projective.of_equiv (hσ Q).some.symm⟩
  let τ : ↥sP ≃ ↥sP' := eImg₁.trans (σProj.trans eImg₂.symm)
  have hτ_iso : ∀ b : ↥sP, ↥(b : Submodule R P) ≃ₗ[R] ↥(τ b : Submodule R P') := fun b ↦ by
    have hEq : (eImg₂ (τ b)).val = σ (eImg₁ b).val :=
      congrArg Subtype.val (eImg₂.apply_symm_apply (σProj (eImg₁ b)))
    let eq₁ : b.val ≃ₗ[R] (eImg₁ b).val.val := Submodule.equivMapOfInjective fP hfP b.val
    let eq₂ : (eImg₂ (τ b)).val.val ≃ₗ[R] (τ b).val :=
      (Submodule.equivMapOfInjective (LinearMap.inr R U₀' P') LinearMap.inr_injective
        (τ b).val).symm
    exact eq₁.trans (((hσ (eImg₁ b).val).some.trans
      (LinearEquiv.ofEq _ _ (congrArg Subtype.val hEq.symm))).trans eq₂)
  exact ⟨(piEquivOfSupIndep hsiP hsupP).symm.trans
    (((LinearEquiv.piCongrRight hτ_iso).trans
      (LinearEquiv.piCongrLeft R (fun b' : ↥sP' ↦ ↥(b' : Submodule R P')) τ)).trans
      (piEquivOfSupIndep hsiP' hsupP'))⟩

/-- **Uniqueness of the Projective-Free Part**: for Artinian `R`-modules `U₀, P` and Artinian and
Noetherian `R`-modules `U₀', P'` with `U₀, U₀'` projective-free and `P, P'` projective, any
`R`-linear equivalence `(U₀ × P) ≃ₗ[R] (U₀' × P')` induces an `R`-linear equivalence
`U₀ ≃ₗ[R] U₀'`. -/
theorem nonempty_linearEquiv_left_of_isProjectiveFree_prod_projective
    {U₀ : Type u₁} {P : Type u₂} {U₀' : Type u₃} {P' : Type u₄}
    [AddCommGroup U₀] [Module R U₀] [IsArtinian R U₀]
    [AddCommGroup P] [Module R P] [IsArtinian R P] [Module.Projective R P]
    [AddCommGroup U₀'] [Module R U₀'] [IsNoetherian R U₀'] [IsArtinian R U₀']
    [AddCommGroup P'] [Module R P'] [IsNoetherian R P'] [IsArtinian R P'] [Module.Projective R P']
    (hU₀ : IsProjectiveFree R U₀) (hU₀' : IsProjectiveFree R U₀')
    (e : (U₀ × P) ≃ₗ[R] (U₀' × P')) :
    Nonempty (U₀ ≃ₗ[R] U₀') := by
  obtain ⟨eqP⟩ := nonempty_linearEquiv_right_of_isProjectiveFree_prod_projective hU₀ hU₀' e
  have : IsNoetherian R P := isNoetherian_of_linearEquiv eqP.symm
  exact TauCeti.nonempty_linearEquiv_of_prod_linearEquiv_of_isFiniteLength
    (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩)
    ⟨e.trans ((LinearEquiv.refl R U₀').prodCongr eqP.symm)⟩

/-- If `U ≃ₗ[R] U₀ × P` with `U₀` Artinian, Noetherian, and projective-free and `P` Artinian and
Noetherian, then for every projective `R`-module `Q`,
`TauCeti.indecomposableMultiplicity R U Q = TauCeti.indecomposableMultiplicity R P Q`. -/
theorem indecomposableMultiplicity_eq_of_isProjectiveFree_prod {U U₀ P Q : Type*}
    [AddCommGroup U] [Module R U] [IsArtinian R U]
    [AddCommGroup U₀] [Module R U₀] [IsNoetherian R U₀] [IsArtinian R U₀]
    [AddCommGroup P] [Module R P] [IsNoetherian R P] [IsArtinian R P]
    [AddCommGroup Q] [Module R Q] [Module.Projective R Q]
    (hU₀ : IsProjectiveFree R U₀) (e : U ≃ₗ[R] (U₀ × P)) :
    TauCeti.indecomposableMultiplicity R U Q = TauCeti.indecomposableMultiplicity R P Q := by
  have : IsNoetherian R U := isNoetherian_of_linearEquiv e.symm
  have hEq : TauCeti.indecomposableMultiplicity R U Q =
      TauCeti.indecomposableMultiplicity R (U₀ × P) Q := by
    convert TauCeti.indecomposableMultiplicity_eq_of_linearEquiv (N := Q) e
  rw [hEq, TauCeti.indecomposableMultiplicity_prod,
    indecomposableMultiplicity_eq_zero_of_isProjectiveFree hU₀, zero_add]

end ArtinianDecomposition

end Module

namespace TauCeti

section SplitMultiplicity

/-- For an Artinian and Noetherian left `R`-module `U` and an indecomposable left `R`-module `P`,
`TauCeti.indecomposableMultiplicity R U P` is nonzero if and only if `P` is an external direct
summand (split retract) of `U`. -/
theorem indecomposableMultiplicity_ne_zero_iff_exists_split
    {R U P : Type*} [Ring R] [AddCommGroup U] [Module R U] [IsNoetherian R U] [IsArtinian R U]
    [AddCommGroup P] [Module R P] (hP : IsIndecomposableModule R P) :
    indecomposableMultiplicity R U P ≠ 0 ↔
      ∃ (i : P →ₗ[R] U) (r : U →ₗ[R] P), r ∘ₗ i = LinearMap.id := by
  constructor
  · intro hne
    classical
    obtain ⟨s, hs, hsi, hsup⟩ :=
      Submodule.exists_finset_isIndecomposableModule_supIndep_sup_eq (A := R) (⊤ : Submodule R U)
    rw [← decompositionMultiplicity_eq_indecomposableMultiplicity_of_supIndep hs hsi hsup,
      decompositionMultiplicity_def] at hne
    have hnonempty : Nonempty {Q : Submodule R U // Q ∈ s ∧ Nonempty (↥Q ≃ₗ[R] P)} := by
      rw [← not_isEmpty_iff]
      exact fun _ ↦ hne Nat.card_of_isEmpty
    obtain ⟨Q, hQ, ⟨eQP⟩⟩ := hnonempty
    have hc : IsCompl Q ((s.erase Q).sup id) := hsi.isCompl_sup_erase hsup hQ
    let eU := Submodule.prodEquivOfIsCompl Q ((s.erase Q).sup id) hc
    refine ⟨Q.subtype ∘ₗ eQP.symm.toLinearMap,
      eQP.toLinearMap ∘ₗ (LinearMap.fst R ↥Q ↥((s.erase Q).sup id)) ∘ₗ eU.symm.toLinearMap, ?_⟩
    ext x
    simp [eU]
  · rintro ⟨i, r, hri⟩
    have hl : Function.LeftInverse r i := fun x ↦ DFunLike.congr_fun hri x
    have : IsNoetherian R P := isNoetherian_of_injective i hl.injective
    have : IsArtinian R P := isArtinian_of_injective i hl.injective
    have hadd := indecomposableMultiplicity_eq_add_of_exact_of_rightInverse (N := P)
      (LinearMap.ker r).subtype_injective (LinearMap.exact_subtype_ker_map r) hl
    rw [hadd, indecomposableMultiplicity_self hP (LinearEquiv.refl R P)]
    omega

/-- For an Artinian and Noetherian left `R`-module `U` and an indecomposable left `R`-module `P`,
`TauCeti.indecomposableMultiplicity R U P = 0` if and only if `P` is not an external direct summand
(split retract) of `U`. -/
theorem indecomposableMultiplicity_eq_zero_iff_not_exists_split
    {R U P : Type*} [Ring R] [AddCommGroup U] [Module R U] [IsNoetherian R U] [IsArtinian R U]
    [AddCommGroup P] [Module R P] (hP : IsIndecomposableModule R P) :
    indecomposableMultiplicity R U P = 0 ↔
      ¬ ∃ (i : P →ₗ[R] U) (r : U →ₗ[R] P), r ∘ₗ i = LinearMap.id :=
  by rw [← not_ne_iff, indecomposableMultiplicity_ne_zero_iff_exists_split hP]

end SplitMultiplicity

section ProjectiveHomMultiplicity

private def piDomainLinearEquiv (k : Type*) [Semiring k] {A : Type*} [Semiring A]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ι → Type*}
    [∀ i, AddCommMonoid (N i)] [∀ i, Module A (N i)]
    {T : Type*} [AddCommMonoid T] [Module k T] [Module A T] [SMulCommClass A k T] :
    ((∀ i, N i) →ₗ[A] T) ≃ₗ[k] (∀ i, (N i →ₗ[A] T)) where
  toFun f i := f.comp (LinearMap.single A N i)
  invFun g := ∑ i, (g i).comp (LinearMap.proj i)
  left_inv f := LinearMap.ext fun x ↦ by
    have hsum : ∑ i : ι, Pi.single i (x i) = x := by
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j (fun i _ hij ↦ Pi.single_eq_of_ne hij.symm _)
        (fun hj ↦ absurd (Finset.mem_univ j) hj), Pi.single_eq_same]
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.single_apply,
      LinearMap.proj_apply]
    rw [← map_sum, hsum]
  right_inv g := funext fun j ↦ LinearMap.ext fun y ↦ by
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.proj_apply,
      LinearMap.single_apply]
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [Pi.single_eq_of_ne hij, map_zero])
      (fun hj ↦ absurd (Finset.mem_univ j) hj), Pi.single_eq_same]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def piSubtypeLinearEquiv (k : Type*) [Semiring k] {α : Type*} (p : α → Prop)
    [DecidablePred p] (M : α → Type*) [∀ a, AddCommMonoid (M a)] [∀ a, Module k (M a)]
    (h0 : ∀ a, ¬ p a → Subsingleton (M a)) :
    (∀ a, M a) ≃ₗ[k] (∀ a : {a // p a}, M a.val) where
  toFun f a := f a.val
  invFun g a := if ha : p a then g ⟨a, ha⟩ else 0
  left_inv f := funext fun a ↦ by
    by_cases ha : p a
    · simp [ha]
    · have := h0 a ha; exact Subsingleton.elim _ _
  right_inv g := funext fun ⟨a, ha⟩ ↦ by simp [ha]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Projective Cover Dichotomy (Isomorphic Equivalence Form)**: if `f : P_T →ₗ[A] T` is a
projective cover of a semisimple `A`-module `T` (in particular any simple `A`-module) and `P` is
`A`-linearly isomorphic to `P_T`, then `Hom_A(P, T)` is `k`-linearly isomorphic to
`Module.End A T`. -/
theorem IsProjectiveCover.nonempty_linearMap_linearEquiv_end
    (k : Type*) [CommSemiring k] {A P P_T T : Type*} [Ring A] [Algebra k A]
    [AddCommGroup P] [Module A P] [AddCommGroup P_T] [Module A P_T]
    [AddCommGroup T] [Module k T] [Module A T] [IsScalarTower k A T] [IsSemisimpleModule A T]
    {f : P_T →ₗ[A] T} (hf : IsProjectiveCover f) (hPP : Nonempty (P ≃ₗ[A] P_T)) :
    Nonempty ((P →ₗ[A] T) ≃ₗ[k] Module.End A T) := by
  obtain ⟨ePP⟩ := hPP
  exact ⟨(LinearEquiv.congrLeft T k ePP).trans
    (hf.homEquivOfIsSemisimpleModule k (T := T)).symm⟩

/-- **Projective Cover Dichotomy (Isomorphic Dimension Form)**: over a commutative semiring `k`, if
`f : P_T →ₗ[A] T` is a projective cover of a semisimple `A`-module `T` and `P` is `A`-linearly
isomorphic to `P_T`, then `Module.finrank k (P →ₗ[A] T) = Module.finrank k (Module.End A T)`. -/
theorem IsProjectiveCover.finrank_linearMap_eq_finrank_end_of_nonempty_linearEquiv
    (k : Type*) [CommSemiring k] {A P P_T T : Type*} [Ring A] [Algebra k A]
    [AddCommGroup P] [Module A P] [AddCommGroup P_T] [Module A P_T]
    [AddCommGroup T] [Module k T] [Module A T] [IsScalarTower k A T] [IsSemisimpleModule A T]
    {f : P_T →ₗ[A] T} (hf : IsProjectiveCover f) (hPP : Nonempty (P ≃ₗ[A] P_T)) :
    Module.finrank k (P →ₗ[A] T) = Module.finrank k (Module.End A T) := by
  obtain ⟨e⟩ := hf.nonempty_linearMap_linearEquiv_end k hPP
  exact e.finrank_eq

/-- **Projective Cover Dichotomy (Non-Isomorphic Subsingleton Form)**: over a left Artinian ring
`A`, if `f : P_T →ₗ[A] T` is a projective cover of a simple left `A`-module `T` and `P` is a
finitely generated projective indecomposable left `A`-module with `IsEmpty (P ≃ₗ[A] P_T)`, then
`Subsingleton (P →ₗ[A] T)`. -/
theorem IsProjectiveCover.subsingleton_linearMap_of_isEmpty_linearEquiv
    {A P P_T T : Type*} [Ring A] [IsArtinianRing A]
    [AddCommGroup P] [Module A P] [Module.Finite A P] [Module.Projective A P]
    (hP : IsIndecomposableModule A P) [AddCommGroup P_T] [Module A P_T]
    [AddCommGroup T] [Module A T] [IsSimpleModule A T]
    {f : P_T →ₗ[A] T} (hf : IsProjectiveCover f) (hPP : IsEmpty (P ≃ₗ[A] P_T)) :
    Subsingleton (P →ₗ[A] T) := by
  have : IsSimpleModule A (P ⧸ Ring.jacobson A • (⊤ : Submodule A P)) :=
    hP.isSimpleModule_quotient_jacobson_smul_top (isFiniteLength_of_finite A P)
  have : Nontrivial T := IsSimpleModule.nontrivial A T
  have hzero : ∀ g : P →ₗ[A] T, g = 0 := fun g ↦ by
    by_contra hg
    obtain ⟨e, -⟩ := (isProjectiveCover_of_isSimpleModule_quotient_jacobson_smul_top
      (LinearMap.surjective_of_ne_zero hg)).exists_linearEquiv hf
    exact hPP.false e
  exact ⟨fun g₁ g₂ ↦ (hzero g₁).trans (hzero g₂).symm⟩

/-- **Projective Cover Dichotomy (Non-Isomorphic Dimension Form)**: over a left Artinian
`k`-algebra `A`, if `f : P_T →ₗ[A] T` is a projective cover of a simple left `A`-module `T` and
`P` is a finitely generated projective indecomposable left `A`-module with `IsEmpty (P ≃ₗ[A] P_T)`,
then `Module.finrank k (P →ₗ[A] T) = 0`. -/
theorem IsProjectiveCover.finrank_linearMap_eq_zero_of_isEmpty_linearEquiv
    (k : Type*) [Field k] {A P P_T T : Type*} [Ring A] [IsArtinianRing A] [Algebra k A]
    [AddCommGroup P] [Module A P] [Module.Finite A P] [Module.Projective A P]
    (hP : IsIndecomposableModule A P) [AddCommGroup P_T] [Module A P_T]
    [AddCommGroup T] [Module k T] [Module A T] [IsScalarTower k A T] [IsSimpleModule A T]
    {f : P_T →ₗ[A] T} (hf : IsProjectiveCover f) (hPP : IsEmpty (P ≃ₗ[A] P_T)) :
    Module.finrank k (P →ₗ[A] T) = 0 := by
  have : Subsingleton (P →ₗ[A] T) := hf.subsingleton_linearMap_of_isEmpty_linearEquiv hP hPP
  exact Module.finrank_zero_of_subsingleton

/-- **Projective Hom Decomposition Equivalence**: over a left Artinian `k`-algebra `A`, for any
simple left `A`-module `T` with projective cover `f : P_T →ₗ[A] T` and any finitely generated
projective left `A`-module `Q`, `Hom_A(Q, T)` is `k`-linearly isomorphic to the product of
`indecomposableMultiplicity A Q P_T` copies of `Module.End A T`. -/
theorem IsProjectiveCover.nonempty_linearMap_linearEquiv_pi_end
    (k : Type*) [CommSemiring k] {A Q P_T T : Type*} [Ring A] [Algebra k A] [IsArtinianRing A]
    [AddCommGroup Q] [Module A Q] [Module.Finite A Q] [Module.Projective A Q]
    [AddCommGroup P_T] [Module A P_T]
    [AddCommGroup T] [Module k T] [Module A T] [IsScalarTower k A T] [IsSimpleModule A T]
    {f : P_T →ₗ[A] T} (hf : IsProjectiveCover f) :
    Nonempty ((Q →ₗ[A] T) ≃ₗ[k]
      (Fin (indecomposableMultiplicity A Q P_T) → Module.End A T)) := by
  classical
  obtain ⟨s, hs, hsi, hsup⟩ :=
    Submodule.exists_finset_isIndecomposableModule_supIndep_sup_eq (A := A) (⊤ : Submodule A Q)
  have hInt : DirectSum.IsInternal (fun P : s ↦ (P : Submodule A Q)) :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
      ⟨hsi.independent, by simpa only [Finset.sup_eq_iSup, iSup_subtype, id_eq] using hsup⟩
  let eQ : (∀ P : s, ↥(P : Submodule A Q)) ≃ₗ[A] Q :=
    (DirectSum.linearEquivFunOnFintype A ↥s (fun P : s ↦ ↥(P : Submodule A Q))).symm.trans
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap (fun P : s ↦ (P : Submodule A Q))) hInt)
  have hP_proj : ∀ P : s, Module.Projective A ↥(P : Submodule A Q) := fun P ↦ by
    have hc : IsCompl (P : Submodule A Q) ((s.erase P.val).sup id) :=
      hsi.isCompl_sup_erase hsup P.property
    let r : Q →ₗ[A] ↥(P : Submodule A Q) :=
      (LinearMap.fst A ↥(P : Submodule A Q) ↥((s.erase P.val).sup id)).comp
        (Submodule.prodEquivOfIsCompl _ _ hc).symm.toLinearMap
    exact Module.Projective.of_split (P : Submodule A Q).subtype r (by ext x; simp [r])
  let p : ↥s → Prop := fun P ↦ Nonempty (↥(P : Submodule A Q) ≃ₗ[A] P_T)
  let eStep1 : (Q →ₗ[A] T) ≃ₗ[k] (∀ P : ↥s, (↥(P : Submodule A Q) →ₗ[A] T)) :=
    (LinearEquiv.congrLeft T k eQ.symm).trans (piDomainLinearEquiv k)
  let eStep2 : (∀ P : ↥s, (↥(P : Submodule A Q) →ₗ[A] T)) ≃ₗ[k]
      (∀ P : {P : ↥s // p P}, (↥(P.val : Submodule A Q) →ₗ[A] T)) :=
    piSubtypeLinearEquiv k p (fun P : ↥s ↦ (↥(P : Submodule A Q) →ₗ[A] T)) fun P hnp ↦ by
      have _ := hP_proj P
      exact hf.subsingleton_linearMap_of_isEmpty_linearEquiv (hs P.val P.property)
        (not_nonempty_iff.mp hnp)
  let eIso : ∀ P : {P : ↥s // p P}, (↥(P.val : Submodule A Q) →ₗ[A] T) ≃ₗ[k] Module.End A T :=
    fun P ↦ (LinearEquiv.congrLeft T k P.property.some).trans
      (hf.homEquivOfIsSemisimpleModule k (T := T)).symm
  have hcard : Fintype.card {P : ↥s // p P} = indecomposableMultiplicity A Q P_T := by
    rw [← decompositionMultiplicity_eq_indecomposableMultiplicity_of_supIndep hs hsi hsup,
      decompositionMultiplicity_def, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr <| Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ s)
      (fun P : Submodule A Q ↦ Nonempty (↥P ≃ₗ[A] P_T))
  exact ⟨eStep1.trans (eStep2.trans ((LinearEquiv.piCongrRight eIso).trans
    (LinearEquiv.piCongrLeft k (fun _ ↦ Module.End A T) (Fintype.equivFinOfCardEq hcard))))⟩

/-- **General Projective Hom-Dimension Multiplicity Formula**: over a left Artinian `k`-algebra `A`
over a field `k`, for every simple left `A`-module `T` with finite-dimensional endomorphism algebra
`Module.End A T` and projective cover `f : P_T →ₗ[A] T` and every finitely generated projective left
`A`-module `Q`, `Module.finrank k (Q →ₗ[A] T)` equals
`indecomposableMultiplicity A Q P_T * Module.finrank k (Module.End A T)`. -/
theorem IsProjectiveCover.finrank_linearMap_eq_multiplicity_mul_finrank_end
    (k : Type*) [Field k] {A Q P_T T : Type*} [Ring A] [Algebra k A] [IsArtinianRing A]
    [AddCommGroup Q] [Module A Q] [Module.Finite A Q] [Module.Projective A Q]
    [AddCommGroup P_T] [Module A P_T]
    [AddCommGroup T] [Module k T] [Module A T] [IsScalarTower k A T] [IsSimpleModule A T]
    [FiniteDimensional k (Module.End A T)]
    {f : P_T →ₗ[A] T} (hf : IsProjectiveCover f) :
    Module.finrank k (Q →ₗ[A] T) =
      indecomposableMultiplicity A Q P_T * Module.finrank k (Module.End A T) := by
  obtain ⟨eHom⟩ := hf.nonempty_linearMap_linearEquiv_pi_end k (Q := Q)
  rw [eHom.finrank_eq, Module.finrank_pi_fintype k, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- **Algebraically Closed Projective Hom-Dimension Multiplicity Formula**: over a left Artinian
`k`-algebra `A` over an algebraically closed field `k`, for every finite-dimensional simple left
`A`-module `T` with projective cover `f : P_T →ₗ[A] T` and every finitely generated projective left
`A`-module `Q`, `Module.finrank k (Q →ₗ[A] T) = indecomposableMultiplicity A Q P_T`. -/
theorem IsProjectiveCover.finrank_linearMap_eq_indecomposableMultiplicity
    (k : Type*) [Field k] [IsAlgClosed k] {A Q P_T T : Type*} [Ring A] [Algebra k A]
    [IsArtinianRing A] [AddCommGroup Q] [Module A Q] [Module.Finite A Q] [Module.Projective A Q]
    [AddCommGroup P_T] [Module A P_T]
    [AddCommGroup T] [Module k T] [Module A T] [IsScalarTower k A T] [IsSimpleModule A T]
    [FiniteDimensional k T] {f : P_T →ₗ[A] T} (hf : IsProjectiveCover f) :
    Module.finrank k (Q →ₗ[A] T) = indecomposableMultiplicity A Q P_T := by
  let eEnd := (endAlgEquivSelfOfIsSimpleModule (k := k) (A := A) (S := T)).toLinearEquiv
  have : FiniteDimensional k (Module.End A T) := Module.Finite.equiv eEnd.symm
  rw [hf.finrank_linearMap_eq_multiplicity_mul_finrank_end k, eEnd.finrank_eq,
    Module.finrank_self, mul_one]

end ProjectiveHomMultiplicity

end TauCeti

end
