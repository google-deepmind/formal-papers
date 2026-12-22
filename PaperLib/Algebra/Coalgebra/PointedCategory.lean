module

public import PaperLib.Algebra.Coalgebra.Limits
public import PaperLib.Algebra.Coalgebra.Pointed
public import Mathlib.CategoryTheory.Adjunction.Reflective

import PaperLib.Algebra.Coalgebra.LeftCoideal
import Mathlib.CategoryTheory.Monad.Limits
import Mathlib.RingTheory.Idempotents

/-!
# Pointed Coalgebra Retractions and the Coreflective Category `PointedCoalgCat K`

This module builds on `PaperLib.Algebra.Coalgebra.Pointed` and
`PaperLib.Algebra.Coalgebra.Limits` to establish two main results for pointed coalgebras over an
arbitrary field `K` under standard Lean axioms:

1. **Coradical coalgebra retractions (`Coalgebra.IsPointed.exists_coradical_retraction`)**:
   canonical equivalence `(GroupLike K C →₀ K) ≃ₗc[K] coradical K C` for pointed coalgebras,
   and existence of a coalgebra retraction `C →ₗc[K] coradical K C` (and onto `GroupLike K C →₀ K`)
   proved via finite-dimensional orthogonal idempotent lifting modulo nilpotent ideals and Zorn's
   lemma.
2. **The coreflective category `Coalgebra.PointedCoalgCat K`**:
   full faithful forgetful functor to `CoalgCat K`, right adjoint `coreflector` via `pointedPart`,
   `CategoryTheory.Coreflective` instance, and resulting completeness and cocompleteness
   (`HasLimits`, `HasColimits`), accompanied by concrete rational witnesses.

## Main declarations

- `Coalgebra.IsPointed.groupLikeFinsuppEquivCoradical`,
  `Coalgebra.IsPointed.coe_groupLikeFinsuppEquivCoradical_single`,
  `Coalgebra.IsPointed.exists_coradical_retraction`,
  `Coalgebra.IsPointed.exists_groupLike_retraction`.
- `Coalgebra.PointedCoalgCat`, `Coalgebra.PointedCoalgCat.of`,
  `Coalgebra.PointedCoalgCat.Hom`, `Coalgebra.PointedCoalgCat.ofHom`,
  `Coalgebra.PointedCoalgCat.forgetToCoalgCat`, `Coalgebra.PointedCoalgCat.coreflector`,
  `Coalgebra.PointedCoalgCat.adjunction`, `Coalgebra.PointedCoalgCat.instCoreflective`,
  `Coalgebra.PointedCoalgCat.instHasLimits`, `Coalgebra.PointedCoalgCat.instHasColimits`.
- `Coalgebra.isCosimple_and_not_isPointed_matrixCoalgebra_fin_two_rat`,
  `Coalgebra.isCosimple_and_isPointed_matrixCoalgebra_fin_one_rat`,
  `Coalgebra.pointedPart_matrix_bot_and_finsupp_top_rat`,
  `Coalgebra.exists_coradical_retraction_pointedPrimitive_fin_one_rat`.

## References

* Yang Mo, *The structure of simply colored coalgebras*, arXiv:2301.08462 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct

universe u v w

namespace Coalgebra

/-! ### 5. Existence of a coradical coalgebra retraction on every pointed coalgebra -/

section CoradicalRetraction

variable {K : Type u} [Field K]

/-- Pullback of a subcoalgebra `E ≤ D` along `PaperLib.Subcoalgebra.subtypeCoalgHom D`. -/
private noncomputable def subcoalgebraComapOfLe {C : Type v}
    [AddCommGroup C] [Module K C] [Coalgebra K C]
    (D E : TauCeti.Subcoalgebra K C) (hED : E ≤ D) :
    TauCeti.Subcoalgebra K D where
  carrier := E.toSubmodule.comap (PaperLib.Subcoalgebra.subtypeCoalgHom D).toLinearMap
  comul_mem' {d} hd := by
    obtain ⟨t, ht⟩ := E.comul_mem (by
      rw [Submodule.mem_comap, CoalgHom.toLinearMap_eq_ofClass, CoalgHom.coe_linearMapOfClass,
        PaperLib.Subcoalgebra.subtypeCoalgHom_apply] at hd
      exact hd)
    let ι' : E.carrier →ₗ[K]
        E.toSubmodule.comap (PaperLib.Subcoalgebra.subtypeCoalgHom D).toLinearMap :=
      { toFun := fun x ↦ ⟨⟨x.val, hED x.property⟩, by
          rw [Submodule.mem_comap, CoalgHom.toLinearMap_eq_ofClass, CoalgHom.coe_linearMapOfClass,
            PaperLib.Subcoalgebra.subtypeCoalgHom_apply]
          exact x.property⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    refine ⟨_root_.TensorProduct.map ι' ι' t, ?_⟩
    apply _root_.TensorProduct.map_injective_of_flat_flat
      (PaperLib.Subcoalgebra.subtypeCoalgHom D).toLinearMap
      (PaperLib.Subcoalgebra.subtypeCoalgHom D).toLinearMap
      (PaperLib.Subcoalgebra.subtypeCoalgHom_injective D)
      (PaperLib.Subcoalgebra.subtypeCoalgHom_injective D)
    rw [_root_.TensorProduct.map_map, _root_.TensorProduct.map_map]
    have hcomp : (PaperLib.Subcoalgebra.subtypeCoalgHom D).toLinearMap ∘ₗ
        (E.toSubmodule.comap
          (PaperLib.Subcoalgebra.subtypeCoalgHom D).toLinearMap).subtype ∘ₗ ι' =
        E.carrier.subtype := by
      ext x
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, CoalgHom.toLinearMap_eq_ofClass,
        CoalgHom.coe_linearMapOfClass, PaperLib.Subcoalgebra.subtypeCoalgHom_apply]
      rfl
    rw [LinearMap.comp_assoc, hcomp, ht, ← PaperLib.Subcoalgebra.subtypeCoalgHom_apply D d]
    exact (CoalgHomClass.map_comp_comul_apply (PaperLib.Subcoalgebra.subtypeCoalgHom D) d).symm

/-- Canonical coalgebra equivalence `(GroupLike K C →₀ K) ≃ₗc[K] coradical K C` for a pointed
`K`-coalgebra `C`. -/
noncomputable def IsPointed.groupLikeFinsuppEquivCoradical {C : Type v}
    [AddCommGroup C] [Module K C] [Coalgebra K C] (hC : IsPointed K C) :
    (GroupLike K C →₀ K) ≃ₗc[K] coradical K C :=
  CoalgEquiv.ofBijective
    (f := PaperLib.CoalgHom.codRestrict (evalGroupLikeCoalgHom K C) (coradical K C) fun z ↦ by
      rw [coradical_eq_groupLikeSetSpan_of_isPointed hC,
        ← TauCeti.Subcoalgebra.mem_toSubmodule, TauCeti.Subcoalgebra.groupLikeSetSpan_toSubmodule,
        Set.image_univ, ← range_evalGroupLikeCoalgHom]
      exact ⟨z, rfl⟩)
    (show Function.Bijective _ from ⟨fun x y h ↦
      evalGroupLikeCoalgHom_injective_of_field K C (by
        have := congrArg Subtype.val h
        simpa [PaperLib.CoalgHom.coe_codRestrict_apply] using this),
      fun ⟨c, hc⟩ ↦ by
        rw [coradical_eq_groupLikeSetSpan_of_isPointed hC,
          ← TauCeti.Subcoalgebra.mem_toSubmodule, TauCeti.Subcoalgebra.groupLikeSetSpan_toSubmodule,
          Set.image_univ, ← range_evalGroupLikeCoalgHom] at hc
        obtain ⟨z, hz⟩ := hc
        exact ⟨z, Subtype.ext (by
          simpa [PaperLib.CoalgHom.coe_codRestrict_apply] using hz)⟩⟩)

@[simp, grind =] theorem IsPointed.coe_groupLikeFinsuppEquivCoradical_single {C : Type v}
    [AddCommGroup C] [Module K C] [Coalgebra K C] (hC : IsPointed K C)
    (g : GroupLike K C) (r : K) :
    (hC.groupLikeFinsuppEquivCoradical (Finsupp.single g r) : C) = r • (g : C) := by
  have h1 : (hC.groupLikeFinsuppEquivCoradical (Finsupp.single g r) : C) =
      evalGroupLikeCoalgHom K C (Finsupp.single g r) := by
    rw [IsPointed.groupLikeFinsuppEquivCoradical, CoalgEquiv.coe_ofBijective,
      PaperLib.CoalgHom.coe_codRestrict_apply]
  rw [h1, evalGroupLikeCoalgHom_single]

/-- Extension of a coradical coalgebra retraction from a subcoalgebra `A` containing `coradical K F`
to a finite-dimensional pointed coalgebra `F` via orthogonal idempotent lifting modulo nilpotent
ideals. -/
private lemma exists_coradical_retraction_extend_of_finiteDimensional {F : Type v}
    [AddCommGroup F] [Module K F] [Coalgebra K F] [FiniteDimensional K F]
    (hF : IsPointed K F) (A : TauCeti.Subcoalgebra K F) (hle : coradical K F ≤ A)
    (δA : A →ₗc[K] coradical K F) :
    ∃ δF : F →ₗc[K] coradical K F, ∀ a : A, δF a.val = δA a := by
  classical
  let e₀ : (GroupLike K F →₀ K) ≃ₗc[K] coradical K F := hF.groupLikeFinsuppEquivCoradical
  have _ : FiniteDimensional K (coradical K F) :=
    Module.Finite.equiv (PaperLib.Subcoalgebra.toSubmoduleLinearEquiv (coradical K F))
  have _ : FiniteDimensional K (GroupLike K F →₀ K) :=
    Module.Finite.equiv e₀.toLinearEquiv.symm
  have hfinG : Finite (GroupLike K F) :=
    Module.Finite.finite_basis
      (Finsupp.basisSingleOne : Module.Basis (GroupLike K F) K (GroupLike K F →₀ K))
  cases nonempty_fintype (GroupLike K F)
  let coord : GroupLike K F → (coradical K F →ₗ[K] K) := fun g ↦
    FunLike.evalLinearMap K (GroupLike K F →₀ K) g ∘ₗ e₀.symm.toLinearMap
  have hcoord_single : ∀ g h : GroupLike K F,
      coord g (e₀ (Finsupp.single h 1)) = if g = h then 1 else 0 := fun g h ↦ by
    change e₀.symm (e₀ (Finsupp.single h 1)) g = if g = h then 1 else 0
    rw [e₀.symm_apply_apply, Finsupp.single_apply]
  have hsum_coord : ∀ x : coradical K F,
      ∑ g : GroupLike K F, coord g x • e₀ (Finsupp.single g 1) = x := fun x ↦ by
    have hx : e₀ (e₀.symm x) = x := e₀.apply_symm_apply x
    conv_rhs => rw [← hx]
    have hfin : e₀.symm x = ∑ g : GroupLike K F, (e₀.symm x g) • Finsupp.single g (1 : K) := by
      ext h
      simp
    conv_rhs => rw [hfin, map_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [map_smul]; rfl
  have hsum_counit : ∀ x : coradical K F,
      ∑ g : GroupLike K F, coord g x = Coalgebra.counit (R := K) x := fun x ↦ by
    conv_rhs => rw [← hsum_coord x, map_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [map_smul, smul_eq_mul, CoalgHomClass.counit_comp_apply e₀,
      (Finsupp.isGroupLikeElem_single_one K g).counit_eq_one, mul_one]
  let ebar : GroupLike K F → TauCeti.ConvolutionDual K A := fun g ↦
    WithConv.toConv (coord g ∘ₗ δA.toLinearMap)
  have hebar_mul : ∀ g h : GroupLike K F,
      ebar g * ebar h = if g = h then ebar g else 0 := fun g h ↦ by
    apply WithConv.ext; ext a
    change LinearMap.mul' K K (_root_.TensorProduct.map (coord g ∘ₗ δA.toLinearMap)
      (coord h ∘ₗ δA.toLinearMap) (Coalgebra.comul (R := K) a)) = _
    rw [_root_.TensorProduct.map_comp, LinearMap.comp_apply,
      CoalgHom.toLinearMap_eq_ofClass, CoalgHomClass.map_comp_comul_apply δA a]
    conv_lhs => rw [← hsum_coord (δA a), map_sum, map_sum, map_sum]
    have hterm : ∀ k : GroupLike K F,
        LinearMap.mul' K K (_root_.TensorProduct.map (coord g) (coord h)
          (Coalgebra.comul (R := K) (coord k (δA a) • e₀ (Finsupp.single k 1)))) =
          if g = k ∧ h = k then coord k (δA a) else 0 := fun k ↦ by
      rw [map_smul, ← CoalgHomClass.map_comp_comul_apply e₀,
        (Finsupp.isGroupLikeElem_single_one K k).comul_eq_tmul_self,
        _root_.TensorProduct.map_tmul, map_smul, map_smul, _root_.TensorProduct.map_tmul,
        LinearMap.mul'_apply]
      change coord k (δA a) • (coord g (e₀ (Finsupp.single k 1)) *
        coord h (e₀ (Finsupp.single k 1))) = _
      rw [hcoord_single, hcoord_single]
      by_cases hgk : g = k <;> by_cases hhk : h = k <;> simp [hgk, hhk]
    simp_rw [hterm]
    by_cases hgh : g = h
    · subst hgh
      simp only [↓reduceIte, and_self]
      rw [Finset.sum_eq_single g]
      · simp [ebar]
      · intro k _ hkg; simp [hkg.symm]
      · intro hg; exact absurd (Finset.mem_univ g) hg
    · simp only [hgh, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : ¬(g = k ∧ h = k) := fun ⟨h1, h2⟩ ↦ hgh (h1.trans h2.symm)
      simp [hne]
  have hebar_comp : CompleteOrthogonalIdempotents ebar := by
    refine CompleteOrthogonalIdempotents.iff_ortho_complete.mpr ⟨fun g h hgh ↦ ?_, ?_⟩
    · dsimp only
      rw [hebar_mul]
      simp [hgh]
    · apply WithConv.ext; ext a
      rw [WithConv.ofConv_sum, LinearMap.sum_apply]
      simpa [ebar, CoalgHomClass.counit_comp_apply δA] using hsum_counit (δA a)
  let π : TauCeti.ConvolutionDual K F →+* TauCeti.ConvolutionDual K A :=
    A.dualRestrictAlgHom.toRingHom
  have hker_nilp : ∀ x ∈ RingHom.ker π, IsNilpotent x := fun x hx ↦ by
    have _ : IsArtinianRing (TauCeti.ConvolutionDual K F) := IsArtinianRing.of_finite K _
    obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson (TauCeti.ConvolutionDual K F)
    have hxJ : x ∈ Ring.jacobson (TauCeti.ConvolutionDual K F) := by
      rw [jacobson_convDual_eq_convAnnihilator_coradical,
        TauCeti.Subcoalgebra.mem_convAnnihilatorIdeal]
      intro c hc
      have hx0 : A.dualRestrictAlgHom x = 0 := RingHom.mem_ker.mp hx
      have h1 := DFunLike.congr_fun (congrArg WithConv.ofConv hx0) ⟨c, hle hc⟩
      simpa [TauCeti.Subcoalgebra.dualRestrictAlgHom_apply] using h1
    exact ⟨N, (Submodule.mem_bot _).mp (hN ▸ Ideal.pow_mem_pow hxJ N)⟩
  obtain ⟨e, he_comp, he_lift⟩ :=
    hebar_comp.lift_of_isNilpotent_ker π hker_nilp fun g ↦ A.dualRestrictAlgHom_surjective (ebar g)
  let δlin : F →ₗ[K] coradical K F :=
    ∑ g : GroupLike K F, LinearMap.smulRight (e g).ofConv (e₀ (Finsupp.single g 1))
  have hδlin_apply : ∀ y : F,
      δlin y = ∑ g : GroupLike K F, (e g).ofConv y • e₀ (Finsupp.single g 1) :=
    fun y ↦ by simp [δlin]
  let δF : F →ₗc[K] coradical K F :=
    { toLinearMap := δlin
      counit_comp := LinearMap.ext fun y ↦ by
        rw [LinearMap.comp_apply, hδlin_apply, map_sum]
        have h1 : ∑ g : GroupLike K F, Coalgebra.counit (R := K)
            ((e g).ofConv y • e₀ (Finsupp.single g 1)) = (∑ g : GroupLike K F, e g).ofConv y := by
          trans ∑ g : GroupLike K F, (e g).ofConv y
          · refine Finset.sum_congr rfl fun g _ ↦ ?_
            rw [map_smul, smul_eq_mul, CoalgHomClass.counit_comp_apply e₀,
              (Finsupp.isGroupLikeElem_single_one K g).counit_eq_one, mul_one]
          · simp
        rw [h1, he_comp.complete]
        rfl
      map_comp_comul := LinearMap.ext fun y ↦ by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, hδlin_apply, map_sum]
        have htensor : ∀ t : F ⊗[K] F, _root_.TensorProduct.map δlin δlin t =
            ∑ g : GroupLike K F, ∑ h : GroupLike K F,
              LinearMap.mul' K K (_root_.TensorProduct.map (e g).ofConv (e h).ofConv t) •
                (e₀ (Finsupp.single g 1) ⊗ₜ[K] e₀ (Finsupp.single h 1)) := fun t ↦ by
          induction t using _root_.TensorProduct.inductionOn with
          | tmul u v =>
            rw [_root_.TensorProduct.map_tmul, hδlin_apply, hδlin_apply,
              _root_.TensorProduct.sum_tmul]
            refine Finset.sum_congr rfl fun g _ ↦ ?_
            rw [_root_.TensorProduct.tmul_sum]
            refine Finset.sum_congr rfl fun h _ ↦ ?_
            simp [_root_.TensorProduct.smul_tmul', _root_.TensorProduct.tmul_smul, smul_smul,
              mul_comm]
          | add t₁ t₂ ht₁ ht₂ =>
            simp only [map_add, ht₁, ht₂, add_smul, Finset.sum_add_distrib]
        rw [htensor]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [map_smul, ← CoalgHomClass.map_comp_comul_apply e₀,
          (Finsupp.isGroupLikeElem_single_one K g).comul_eq_tmul_self,
          _root_.TensorProduct.map_tmul]
        change (∑ h, (e g * e h).ofConv y •
          (e₀ (Finsupp.single g 1) ⊗ₜ[K] e₀ (Finsupp.single h 1))) =
          (e g).ofConv y • (e₀ (Finsupp.single g 1) ⊗ₜ[K] e₀ (Finsupp.single g 1))
        rw [Finset.sum_eq_single g]
        · have hgg : (e g * e g).ofConv y = (e g).ofConv y := by rw [(he_comp.idem g).eq]
          exact congrArg (· • _) hgg
        · intro h _ hhg
          have hgh : (e g * e h).ofConv y = 0 := by rw [he_comp.ortho hhg.symm]; rfl
          rw [hgh, zero_smul]
        · intro hg; exact absurd (Finset.mem_univ g) hg }
  refine ⟨δF, fun a ↦ ?_⟩
  change δlin a.val = δA a
  rw [hδlin_apply]
  have hlift_a : ∀ g : GroupLike K F, (e g).ofConv a.val = coord g (δA a) := fun g ↦ by
    have h1 := congrFun he_lift g
    have h2 := DFunLike.congr_fun (congrArg WithConv.ofConv h1) a
    simpa [π, ebar, TauCeti.Subcoalgebra.dualRestrictAlgHom_apply] using h2
  simp_rw [hlift_a]
  exact hsum_coord (δA a)

/-- Addition map `D₁ × D₂ →ₗ[K] D₁ ⊔ D₂` for subcoalgebras. -/
private noncomputable def subcoalgebraAddMap {C : Type*}
    [AddCommGroup C] [Module K C] [Coalgebra K C]
    (D₁ D₂ : TauCeti.Subcoalgebra K C) :
    D₁ × D₂ →ₗ[K] (D₁ ⊔ D₂ : TauCeti.Subcoalgebra K C) where
  toFun p := ⟨p.1.val + p.2.val,
    TauCeti.Subcoalgebra.mem_sup.mpr ⟨p.1.val, p.1.property, p.2.val, p.2.property, rfl⟩⟩
  map_add' _ _ := Subtype.ext (by
    simp only [Prod.fst_add, Prod.snd_add, AddMemClass.coe_add]
    abel)
  map_smul' _ _ := Subtype.ext (by
    simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply, smul_add])

private lemma subcoalgebraAddMap_surjective {C : Type*}
    [AddCommGroup C] [Module K C] [Coalgebra K C]
    (D₁ D₂ : TauCeti.Subcoalgebra K C) :
    Function.Surjective (subcoalgebraAddMap (K := K) D₁ D₂) := fun ⟨c, hc⟩ ↦ by
  obtain ⟨a, ha, b, hb, hab⟩ := TauCeti.Subcoalgebra.mem_sup.mp hc
  exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext hab⟩

/-- Gluing two coalgebra homomorphisms on subcoalgebras `D₁, D₂` that agree on `D₁ ⊓ D₂` to a
coalgebra homomorphism on `D₁ ⊔ D₂`. -/
private noncomputable def glueSubcoalgebraCoalgHom {C E : Type*}
    [AddCommGroup C] [Module K C] [Coalgebra K C]
    [AddCommGroup E] [Module K E] [Coalgebra K E]
    (D₁ D₂ : TauCeti.Subcoalgebra K C) (f₁ : D₁ →ₗc[K] E) (f₂ : D₂ →ₗc[K] E)
    (hagree : ∀ (x : C) (h₁ : x ∈ D₁) (h₂ : x ∈ D₂), f₁ ⟨x, h₁⟩ = f₂ ⟨x, h₂⟩) :
    (D₁ ⊔ D₂ : TauCeti.Subcoalgebra K C) →ₗc[K] E := by
  let addMap := subcoalgebraAddMap (K := K) D₁ D₂
  have hadd_surj : Function.Surjective addMap := subcoalgebraAddMap_surjective D₁ D₂
  let sumF : D₁ × D₂ →ₗ[K] E :=
    f₁.toLinearMap.comp (LinearMap.fst K D₁ D₂) + f₂.toLinearMap.comp (LinearMap.snd K D₁ D₂)
  have hker : LinearMap.ker addMap ≤ LinearMap.ker sumF := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ hab
    rw [LinearMap.mem_ker] at hab ⊢
    have h0 : a + b = 0 := congrArg Subtype.val hab
    have hba : b = -a := eq_neg_of_add_eq_zero_right h0
    have ha₂ : a ∈ D₂ := by
      have : -b ∈ D₂ := neg_mem hb
      rwa [hba, neg_neg] at this
    change f₁ ⟨a, ha⟩ + f₂ ⟨b, hb⟩ = 0
    have hfb : f₂ ⟨b, hb⟩ = -f₂ ⟨a, ha₂⟩ := by
      have h1 : (⟨b, hb⟩ : D₂) = -⟨a, ha₂⟩ := Subtype.ext hba
      rw [h1, map_neg]
    rw [hfb, hagree a ha ha₂, add_neg_cancel]
  let qEquiv : ((D₁ × D₂) ⧸ LinearMap.ker addMap) ≃ₗ[K] (D₁ ⊔ D₂ : TauCeti.Subcoalgebra K C) :=
    LinearMap.quotKerEquivOfSurjective addMap hadd_surj
  let gLin : (D₁ ⊔ D₂ : TauCeti.Subcoalgebra K C) →ₗ[K] E :=
    ((LinearMap.ker addMap).liftQ sumF hker).comp qEquiv.symm.toLinearMap
  have hg_add : ∀ (a : D₁) (b : D₂), gLin (addMap (a, b)) = f₁ a + f₂ b := fun a b ↦ by
    have hq : qEquiv.symm (addMap (a, b)) = Submodule.Quotient.mk (a, b) :=
      qEquiv.injective (by
        rw [LinearEquiv.apply_symm_apply, LinearMap.quotKerEquivOfSurjective_apply_mk])
    simp only [gLin, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hq, Submodule.liftQ_apply]
    rfl
  let ι₁ : D₁ →ₗc[K] (D₁ ⊔ D₂ : TauCeti.Subcoalgebra K C) :=
    PaperLib.CoalgHom.codRestrict (PaperLib.Subcoalgebra.subtypeCoalgHom D₁) (D₁ ⊔ D₂)
      fun x ↦ by
        rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply]
        exact (le_sup_left : D₁ ≤ D₁ ⊔ D₂) x.property
  let ι₂ : D₂ →ₗc[K] (D₁ ⊔ D₂ : TauCeti.Subcoalgebra K C) :=
    PaperLib.CoalgHom.codRestrict (PaperLib.Subcoalgebra.subtypeCoalgHom D₂) (D₁ ⊔ D₂)
      fun x ↦ by
        rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply]
        exact (le_sup_right : D₂ ≤ D₁ ⊔ D₂) x.property
  have hg₁ : ∀ a : D₁, gLin (ι₁ a) = f₁ a := fun a ↦ by
    have h1 : ι₁ a = addMap (a, 0) := Subtype.ext (by
      simp [ι₁, addMap, subcoalgebraAddMap, PaperLib.CoalgHom.coe_codRestrict_apply,
        PaperLib.Subcoalgebra.subtypeCoalgHom_apply])
    rw [h1, hg_add, map_zero, add_zero]
  have hg₂ : ∀ b : D₂, gLin (ι₂ b) = f₂ b := fun b ↦ by
    have h2 : ι₂ b = addMap (0, b) := Subtype.ext (by
      simp [ι₂, addMap, subcoalgebraAddMap, PaperLib.CoalgHom.coe_codRestrict_apply,
        PaperLib.Subcoalgebra.subtypeCoalgHom_apply])
    rw [h2, hg_add, map_zero, zero_add]
  refine
    { toLinearMap := gLin
      counit_comp := LinearMap.ext fun z ↦ by
        obtain ⟨⟨a, b⟩, rfl⟩ := hadd_surj z
        have hab : addMap (a, b) = ι₁ a + ι₂ b := Subtype.ext (by
          simp [ι₁, ι₂, addMap, subcoalgebraAddMap, PaperLib.CoalgHom.coe_codRestrict_apply,
            PaperLib.Subcoalgebra.subtypeCoalgHom_apply])
        rw [hab, LinearMap.comp_apply, map_add, map_add, map_add, hg₁, hg₂,
          CoalgHomClass.counit_comp_apply f₁, CoalgHomClass.counit_comp_apply f₂,
          CoalgHomClass.counit_comp_apply ι₁, CoalgHomClass.counit_comp_apply ι₂]
      map_comp_comul := LinearMap.ext fun z ↦ by
        obtain ⟨⟨a, b⟩, rfl⟩ := hadd_surj z
        have hab : addMap (a, b) = ι₁ a + ι₂ b := Subtype.ext (by
          simp [ι₁, ι₂, addMap, subcoalgebraAddMap, PaperLib.CoalgHom.coe_codRestrict_apply,
            PaperLib.Subcoalgebra.subtypeCoalgHom_apply])
        have hcomp₁ : gLin ∘ₗ ι₁.toLinearMap = f₁.toLinearMap := LinearMap.ext hg₁
        have hcomp₂ : gLin ∘ₗ ι₂.toLinearMap = f₂.toLinearMap := LinearMap.ext hg₂
        have hstep₁ : _root_.TensorProduct.map gLin gLin (Coalgebra.comul (R := K) (ι₁ a)) =
            Coalgebra.comul (R := K) (f₁ a) := by
          rw [← CoalgHomClass.map_comp_comul_apply ι₁, ← CoalgHom.toLinearMap_eq_ofClass,
            ← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp, hcomp₁,
            CoalgHom.toLinearMap_eq_ofClass, CoalgHomClass.map_comp_comul_apply f₁]
        have hstep₂ : _root_.TensorProduct.map gLin gLin (Coalgebra.comul (R := K) (ι₂ b)) =
            Coalgebra.comul (R := K) (f₂ b) := by
          rw [← CoalgHomClass.map_comp_comul_apply ι₂, ← CoalgHom.toLinearMap_eq_ofClass,
            ← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp, hcomp₂,
            CoalgHom.toLinearMap_eq_ofClass, CoalgHomClass.map_comp_comul_apply f₂]
        rw [hab, LinearMap.comp_apply, LinearMap.comp_apply, map_add, map_add, map_add, map_add,
          hg₁, hg₂, hstep₁, hstep₂] }

private lemma glueSubcoalgebraCoalgHom_left {C E : Type*}
    [AddCommGroup C] [Module K C] [Coalgebra K C]
    [AddCommGroup E] [Module K E] [Coalgebra K E]
    (D₁ D₂ : TauCeti.Subcoalgebra K C) (f₁ : D₁ →ₗc[K] E) (f₂ : D₂ →ₗc[K] E)
    (hagree : ∀ (x : C) (h₁ : x ∈ D₁) (h₂ : x ∈ D₂), f₁ ⟨x, h₁⟩ = f₂ ⟨x, h₂⟩) (a : D₁) :
    glueSubcoalgebraCoalgHom D₁ D₂ f₁ f₂ hagree ⟨a.val, (le_sup_left : D₁ ≤ D₁ ⊔ D₂) a.property⟩ =
      f₁ a := by
  dsimp only [glueSubcoalgebraCoalgHom]
  have h0 : (⟨a.val, (le_sup_left : D₁ ≤
      D₁ ⊔ D₂) a.property⟩ : (D₁ ⊔ D₂ : TauCeti.Subcoalgebra K C)) =
      subcoalgebraAddMap (K := K) D₁ D₂ (a, 0) :=
    Subtype.ext (by change a.val = a.val + (0 : C); exact (add_zero a.val).symm)
  rw [h0]
  have hmk :
      (LinearMap.quotKerEquivOfSurjective (subcoalgebraAddMap (K := K) D₁ D₂)
          (subcoalgebraAddMap_surjective D₁ D₂)).symm
        (subcoalgebraAddMap (K := K) D₁ D₂ (a, 0)) =
      Submodule.Quotient.mk (a, (0 : D₂)) :=
    (LinearMap.quotKerEquivOfSurjective _ _).injective (by
      rw [LinearEquiv.apply_symm_apply, LinearMap.quotKerEquivOfSurjective_apply_mk])
  simp only [CoalgHom.coe_mk, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [hmk]
  simp only [Submodule.liftQ_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, CoalgHom.toLinearMap_eq_ofClass,
    CoalgHom.coe_linearMapOfClass, map_zero, add_zero]

variable (K) in
private structure PartialCoradRetract (C : Type v)
    [AddCommGroup C] [Module K C] [Coalgebra K C] where
  sub : TauCeti.Subcoalgebra K C
  le_sub : coradical K C ≤ sub
  retract : sub →ₗc[K] coradical K C
  retract_corad : ∀ x : coradical K C, retract ⟨x.val, le_sub x.property⟩ = x

variable (K) in
private instance instPartialOrderPartialCoradRetract (C : Type v)
    [AddCommGroup C] [Module K C] [Coalgebra K C] :
    PartialOrder (PartialCoradRetract K C) where
  le p q := ∃ h : p.sub ≤ q.sub, ∀ x : p.sub, q.retract ⟨x.val, h x.property⟩ = p.retract x
  le_refl p := ⟨le_rfl, fun _ ↦ rfl⟩
  le_trans p q r := fun ⟨hpq, hfpq⟩ ⟨hqr, hfqr⟩ ↦
    ⟨hpq.trans hqr, fun x ↦ (hfqr ⟨x.val, hpq x.property⟩).trans (hfpq x)⟩
  le_antisymm p q := fun ⟨hpq, hfpq⟩ ⟨hqp, _⟩ ↦ by
    have hsub : p.sub = q.sub := le_antisymm hpq hqp
    rcases p with ⟨sp, lp, rp, rcp⟩
    rcases q with ⟨sq, lq, rq, rcq⟩
    dsimp only at hsub hfpq
    subst hsub
    congr
    exact CoalgHom.ext fun x ↦ (hfpq x).symm

/-- **Existence of a coradical coalgebra retraction**: every pointed coalgebra `C` over an
arbitrary field `K` admits a coalgebra retraction `δ : C →ₗc[K] coradical K C`. -/
theorem IsPointed.exists_coradical_retraction {C : Type v}
    [AddCommGroup C] [Module K C] [Coalgebra K C] (hC : IsPointed K C) :
    ∃ δ : C →ₗc[K] coradical K C,
      δ.comp (PaperLib.Subcoalgebra.subtypeCoalgHom (coradical K C)) =
        CoalgHom.id K (coradical K C) := by
  classical
  have hzorn : ∀ c : Set (PartialCoradRetract K C), IsChain (· ≤ ·) c →
      ∃ ub : PartialCoradRetract K C, ∀ p ∈ c, p ≤ ub := fun c hc ↦ by
    by_cases hne : c.Nonempty
    · let D : TauCeti.Subcoalgebra K C := sSup (PartialCoradRetract.sub '' c)
      have hdir : DirectedOn (· ≤ ·) (PartialCoradRetract.sub '' c) := by
        rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
        rcases hc.total hp hq with ⟨hpq, _⟩ | ⟨hqp, _⟩
        · exact ⟨q.sub, ⟨q, hq, rfl⟩, hpq, le_rfl⟩
        · exact ⟨p.sub, ⟨p, hp, rfl⟩, le_rfl, hqp⟩
      have hmemD : ∀ x : C, x ∈ D ↔ ∃ p ∈ c, x ∈ p.sub := fun x ↦ by
        rw [TauCeti.Subcoalgebra.mem_sSup_of_directedOn (hne.image _) hdir]
        exact ⟨fun ⟨_, ⟨p, hp, rfl⟩, hx⟩ ↦ ⟨p, hp, hx⟩, fun ⟨p, hp, hx⟩ ↦ ⟨p.sub, ⟨p, hp, rfl⟩, hx⟩⟩
      obtain ⟨p₀, hp₀⟩ := hne
      have hleD : coradical K C ≤ D := p₀.le_sub.trans (le_sSup ⟨p₀, hp₀, rfl⟩)
      have huniq : ∀ (p q : PartialCoradRetract K C), p ∈ c → q ∈ c →
          ∀ (x : C) (hp : x ∈ p.sub) (hq : x ∈ q.sub), p.retract ⟨x, hp⟩ = q.retract ⟨x, hq⟩ :=
        fun p q hpc hqc x hp hq ↦ by
          rcases hc.total hpc hqc with ⟨hpq, hfpq⟩ | ⟨hqp, hfqp⟩
          · exact (hfpq ⟨x, hp⟩).symm
          · exact hfqp ⟨x, hq⟩
      let val : D → coradical K C := fun x ↦
        let p := ((hmemD x.val).mp x.property).choose
        let hp := ((hmemD x.val).mp x.property).choose_spec
        p.retract ⟨x.val, hp.2⟩
      have hval_eq : ∀ (p : PartialCoradRetract K C) (_ : p ∈ c) (x : C) (hx : x ∈ p.sub),
          val ⟨x, (hmemD x).mpr ⟨p, ‹p ∈ c›, hx⟩⟩ = p.retract ⟨x, hx⟩ := fun p hpc x hx ↦
        huniq _ p (((hmemD x).mp ((hmemD x).mpr ⟨p, hpc, hx⟩)).choose_spec.1) hpc x
          (((hmemD x).mp ((hmemD x).mpr ⟨p, hpc, hx⟩)).choose_spec.2) hx
      have hval_eq' : ∀ (p : PartialCoradRetract K C) (_ : p ∈ c) (x : D) (hx : x.val ∈ p.sub),
          val x = p.retract ⟨x.val, hx⟩ := fun p hpc x hx ↦ by
        have h := hval_eq p hpc x.val hx
        rwa [show (⟨x.val, (hmemD x.val).mpr ⟨p, hpc, hx⟩⟩ : D) = x from Subtype.ext rfl] at h
      let valLin : D →ₗ[K] coradical K C :=
        { toFun := val
          map_add' := fun x y ↦ by
            obtain ⟨p, hpc, hxp⟩ := (hmemD x.val).mp x.property
            obtain ⟨q, hqc, hyq⟩ := (hmemD y.val).mp y.property
            rcases hc.total hpc hqc with ⟨hpq, _⟩ | ⟨hqp, _⟩
            · have hx' : x.val ∈ q.sub := hpq hxp
              have hxy : (x + y : D).val ∈ q.sub := by
                rw [AddMemClass.coe_add]; exact add_mem hx' hyq
              rw [hval_eq' q hqc (x + y) hxy, hval_eq' q hqc x hx', hval_eq' q hqc y hyq]
              have heq : (⟨(x + y : D).val, hxy⟩ : q.sub) = ⟨x.val, hx'⟩ + ⟨y.val, hyq⟩ :=
                Subtype.ext (by rw [AddMemClass.coe_add, AddMemClass.coe_add])
              rw [heq, map_add]
            · have hy' : y.val ∈ p.sub := hqp hyq
              have hxy : (x + y : D).val ∈ p.sub := by
                rw [AddMemClass.coe_add]; exact add_mem hxp hy'
              rw [hval_eq' p hpc (x + y) hxy, hval_eq' p hpc x hxp, hval_eq' p hpc y hy']
              have heq : (⟨(x + y : D).val, hxy⟩ : p.sub) = ⟨x.val, hxp⟩ + ⟨y.val, hy'⟩ :=
                Subtype.ext (by rw [AddMemClass.coe_add, AddMemClass.coe_add])
              rw [heq, map_add]
          map_smul' := fun r x ↦ by
            obtain ⟨p, hpc, hxp⟩ := (hmemD x.val).mp x.property
            have hrx : (r • x : D).val ∈ p.sub := by
              rw [SetLike.val_smul]; exact SMulMemClass.smul_mem r hxp
            rw [hval_eq' p hpc (r • x) hrx, hval_eq' p hpc x hxp]
            have heq : (⟨(r • x : D).val, hrx⟩ : p.sub) = r • ⟨x.val, hxp⟩ :=
              Subtype.ext (by rw [SetLike.val_smul, SetLike.val_smul])
            rw [heq, map_smul]; rfl }
      let valCoalg : D →ₗc[K] coradical K C :=
        { toLinearMap := valLin
          counit_comp := LinearMap.ext fun x ↦ by
            obtain ⟨p, hpc, hxp⟩ := (hmemD x.val).mp x.property
            rw [LinearMap.comp_apply]
            change Coalgebra.counit (R := K) (val x) = Coalgebra.counit (R := K) x
            rw [hval_eq' p hpc x hxp, CoalgHomClass.counit_comp_apply p.retract]
            have h1 := CoalgHomClass.counit_comp_apply
              (PaperLib.Subcoalgebra.subtypeCoalgHom p.sub) ⟨x.val, hxp⟩
            have h2 := CoalgHomClass.counit_comp_apply
              (PaperLib.Subcoalgebra.subtypeCoalgHom D) x
            rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply] at h1 h2
            exact h1.symm.trans h2
          map_comp_comul := LinearMap.ext fun x ↦ by
            obtain ⟨p, hpc, hxp⟩ := (hmemD x.val).mp x.property
            let ιp : p.sub →ₗc[K] D :=
              PaperLib.CoalgHom.codRestrict (PaperLib.Subcoalgebra.subtypeCoalgHom p.sub) D
                fun y ↦ by
                  rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply]
                  exact (hmemD y.val).mpr ⟨p, hpc, y.property⟩
            have hιp_val : ∀ y : p.sub, (ιp y : C) = y.val := fun y ↦ by
              simp [ιp, PaperLib.CoalgHom.coe_codRestrict_apply,
                PaperLib.Subcoalgebra.subtypeCoalgHom_apply]
            have hcomp : valLin ∘ₗ ιp.toLinearMap = p.retract.toLinearMap :=
              LinearMap.ext fun y ↦ by
                change val (ιp y) = p.retract y
                have hy : (ιp y : C) ∈ p.sub := by rw [hιp_val]; exact y.property
                rw [hval_eq' p hpc (ιp y) hy]
                exact congrArg p.retract (Subtype.ext (hιp_val y))
            have hxι : x = ιp ⟨x.val, hxp⟩ := Subtype.ext (hιp_val ⟨x.val, hxp⟩).symm
            rw [LinearMap.comp_apply, LinearMap.comp_apply, hxι,
              ← CoalgHomClass.map_comp_comul_apply ιp, ← CoalgHom.toLinearMap_eq_ofClass,
              ← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp, hcomp,
              CoalgHom.toLinearMap_eq_ofClass, CoalgHomClass.map_comp_comul_apply p.retract]
            have heval : valLin (ιp ⟨x.val, hxp⟩) = p.retract ⟨x.val, hxp⟩ :=
              LinearMap.congr_fun hcomp ⟨x.val, hxp⟩
            rw [heval] }
      refine ⟨⟨D, hleD, valCoalg, fun x ↦ ?_⟩, fun p hpc ↦
        ⟨le_sSup ⟨p, hpc, rfl⟩, fun x ↦ hval_eq' p hpc _ x.property⟩⟩
      exact (hval_eq' p₀ hp₀ _ (p₀.le_sub x.property)).trans (p₀.retract_corad x)
    · refine ⟨⟨coradical K C, le_rfl, CoalgHom.id K _, fun _ ↦ rfl⟩, fun p hp ↦ ?_⟩
      exact absurd ⟨p, hp⟩ hne
  obtain ⟨m, hm⟩ := zorn_le hzorn
  have hm_top : m.sub = ⊤ := by
    by_contra hne
    have hex : ∃ x : C, x ∉ m.sub := by
      by_contra hall; push Not at hall
      exact hne (by ext x; simp [hall x])
    obtain ⟨x, hxm⟩ := hex
    obtain ⟨F, hFfin, hxF⟩ :=
      TauCeti.Subcoalgebra.exists_finiteDimensional_subcoalgebra_mem (k := K) x
    let e₀ : (GroupLike K C →₀ K) ≃ₗc[K] coradical K C := hC.groupLikeFinsuppEquivCoradical
    let MF : Submodule K (m.sub.toSubmodule) :=
      (m.sub ⊓ F).toSubmodule.comap m.sub.toSubmodule.subtype
    have _ : FiniteDimensional K MF := by
      have hle : LinearMap.range (m.sub.toSubmodule.subtype ∘ₗ MF.subtype) ≤ F.toSubmodule := by
        rintro c ⟨y, rfl⟩
        exact y.property.2
      have _ : FiniteDimensional K (LinearMap.range (m.sub.toSubmodule.subtype ∘ₗ MF.subtype)) :=
        Submodule.finiteDimensional_of_le hle
      exact Module.Finite.equiv (LinearEquiv.ofInjective
        (m.sub.toSubmodule.subtype ∘ₗ MF.subtype)
        (Subtype.val_injective.comp Subtype.val_injective)).symm
    let N : Submodule K (GroupLike K C →₀ K) :=
      MF.map (e₀.symm.toLinearMap ∘ₗ m.retract.toLinearMap ∘ₗ
        (PaperLib.Subcoalgebra.toSubmoduleLinearEquiv m.sub).toLinearMap)
    have _ : FiniteDimensional K N := Module.Finite.map _ _
    let bN := Module.Basis.ofVectorSpace K N
    have : Fintype (Module.Basis.ofVectorSpaceIndex K N) := Fintype.ofFinite _
    let S : Finset (GroupLike K C) :=
      Finset.univ.biUnion fun i ↦ (bN i : GroupLike K C →₀ K).support
    have hN_le : ∀ z ∈ N, (z : GroupLike K C →₀ K).support ⊆ S := fun z hz ↦ by
      have hz_eq : (⟨z, hz⟩ : N) = ∑ i, bN.repr ⟨z, hz⟩ i • bN i := (bN.sum_repr ⟨z, hz⟩).symm
      have hz' : z = ∑ i, bN.repr ⟨z, hz⟩ i • (bN i : GroupLike K C →₀ K) := by
        simpa only [map_sum, map_smul, Submodule.subtype_apply] using congrArg N.subtype hz_eq
      rw [hz']
      have hsupp_sum : ∀ (t : Finset (Module.Basis.ofVectorSpaceIndex K N)),
          (∑ i ∈ t, bN.repr ⟨z, hz⟩ i • (bN i : GroupLike K C →₀ K)).support ⊆ S := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => simp
        | @insert a t hat ih =>
          rw [Finset.sum_insert hat]
          exact Finset.Subset.trans Finsupp.support_add
            (Finset.union_subset (Finset.Subset.trans Finsupp.support_smul
              (Finset.subset_biUnion_of_mem
                (fun i ↦ (bN i : GroupLike K C →₀ K).support) (Finset.mem_univ a))) ih)
      exact hsupp_sum Finset.univ
    let Gsub : TauCeti.Subcoalgebra K C :=
      TauCeti.Subcoalgebra.groupLikeSetSpan (S : Set (GroupLike K C))
    have hGfin : FiniteDimensional K Gsub.toSubmodule :=
      TauCeti.Subcoalgebra.groupLikeSetSpan_finite (S : Set (GroupLike K C)) S.finite_toSet
    let F' : TauCeti.Subcoalgebra K C := F ⊔ Gsub
    have _ : FiniteDimensional K F'.toSubmodule := TauCeti.Subcoalgebra.sup_finite F Gsub
    have _ : FiniteDimensional K F' :=
      Module.Finite.equiv (PaperLib.Subcoalgebra.toSubmoduleLinearEquiv F')
    have hF'pt : IsPointed K F' := hC.subcoalgebra F'
    have hG_le_cor : Gsub ≤ coradical K C :=
      (TauCeti.Subcoalgebra.groupLikeSetSpan_mono (Set.subset_univ _)).trans
        groupLikeSetSpan_univ_le_coradical
    have hret_mem : ∀ (y : C) (hym : y ∈ m.sub) (hyF' : y ∈ F'),
        (m.retract ⟨y, hym⟩ : C) ∈ F' ⊓ coradical K C := fun y hym hyF' ↦ by
      obtain ⟨a, haF, b, hbG, hab⟩ := TauCeti.Subcoalgebra.mem_sup.mp hyF'
      have hb_cor : b ∈ coradical K C := hG_le_cor hbG
      have hbm : b ∈ m.sub := m.le_sub hb_cor
      have ham : a ∈ m.sub := by
        have : y - b ∈ m.sub := sub_mem hym hbm
        rwa [← hab, add_sub_cancel_right] at this
      have hsplit : m.retract ⟨y, hym⟩ = m.retract ⟨a, ham⟩ + m.retract ⟨b, hbm⟩ := by
        have hy_eq : (⟨y, hym⟩ : m.sub) = ⟨a, ham⟩ + ⟨b, hbm⟩ := Subtype.ext hab.symm
        rw [hy_eq, map_add]
      have hrb : (m.retract ⟨b, hbm⟩ : C) = b :=
        congrArg Subtype.val (m.retract_corad ⟨b, hb_cor⟩)
      have hra : (m.retract ⟨a, ham⟩ : C) ∈ Gsub := by
        have haMF : (⟨a, ham⟩ : m.sub.toSubmodule) ∈ MF := ⟨ham, haF⟩
        have hzN : e₀.symm (m.retract ⟨a, ham⟩) ∈ N := by
          refine ⟨⟨a, ham⟩, haMF, ?_⟩
          change e₀.symm (m.retract (PaperLib.Subcoalgebra.toSubmoduleLinearEquiv m.sub ⟨a, ham⟩)) =
            e₀.symm (m.retract ⟨a, ham⟩)
          congr 2
          exact Subtype.ext (PaperLib.Subcoalgebra.toSubmoduleLinearEquiv_def m.sub ⟨a, ham⟩)
        have hsupp : (e₀.symm (m.retract ⟨a, ham⟩)).support ⊆ S := hN_le _ hzN
        have hsum_eq : e₀.symm (m.retract ⟨a, ham⟩) =
            ∑ g ∈ (e₀.symm (m.retract ⟨a, ham⟩)).support,
              (e₀.symm (m.retract ⟨a, ham⟩) g) • Finsupp.single g (1 : K) := by
          ext g
          rw [sum_apply]
          simp only [smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
            mul_zero, Finset.sum_ite_eq]
          by_cases hg : g ∈ (e₀.symm (m.retract ⟨a, ham⟩)).support
          · simp [hg]
          · simp only [hg, ↓reduceIte]
            exact Finsupp.notMem_support_iff.mp hg
        have happly : (m.retract ⟨a, ham⟩ : C) =
            ∑ g ∈ (e₀.symm (m.retract ⟨a, ham⟩)).support,
              (e₀.symm (m.retract ⟨a, ham⟩) g) • (g : C) := by
          have h1 := congrArg (fun u ↦ (e₀ u : C)) hsum_eq
          rw [e₀.apply_symm_apply] at h1
          rw [h1]
          have hcoe : ∀ t : coradical K C,
              (t : C) = PaperLib.Subcoalgebra.subtypeCoalgHom (coradical K C) t :=
            fun t ↦ (PaperLib.Subcoalgebra.subtypeCoalgHom_apply _ t).symm
          rw [hcoe, map_sum, map_sum]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [map_smul, map_smul, PaperLib.Subcoalgebra.subtypeCoalgHom_apply,
            IsPointed.coe_groupLikeFinsuppEquivCoradical_single, one_smul]
        rw [happly]
        exact sum_mem fun g hg ↦ SMulMemClass.smul_mem _
          (TauCeti.Subcoalgebra.groupLike_mem_groupLikeSetSpan (hsupp hg))
      refine ⟨?_, (m.retract ⟨y, hym⟩).property⟩
      rw [hsplit]
      change (m.retract ⟨a, ham⟩ : C) + (m.retract ⟨b, hbm⟩ : C) ∈ F'
      rw [hrb]
      exact add_mem ((le_sup_right : Gsub ≤ F') hra) ((le_sup_right : Gsub ≤ F') hbG)
    let A : TauCeti.Subcoalgebra K F' := subcoalgebraComapOfLe F' (m.sub ⊓ F') inf_le_right
    have hcor_le_A : coradical K F' ≤ A := fun u hu ↦ by
      have hm := TauCeti.Subcoalgebra.mem_map_of_mem (PaperLib.Subcoalgebra.subtypeCoalgHom F') hu
      rw [coradical_inf_eq, PaperLib.Subcoalgebra.subtypeCoalgHom_apply] at hm
      change PaperLib.Subcoalgebra.subtypeCoalgHom F' u ∈ (m.sub ⊓ F').toSubmodule
      rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply, TauCeti.Subcoalgebra.mem_toSubmodule]
      exact ⟨m.le_sub hm.2, hm.1⟩
    let jF' : coradical K F' →ₗc[K] coradical K C :=
      PaperLib.CoalgHom.codRestrict
        ((PaperLib.Subcoalgebra.subtypeCoalgHom F').comp
          (PaperLib.Subcoalgebra.subtypeCoalgHom (coradical K F')))
        (coradical K C)
        fun u ↦ by
          have hm := TauCeti.Subcoalgebra.mem_map_of_mem
            (PaperLib.Subcoalgebra.subtypeCoalgHom F') u.property
          rw [coradical_inf_eq, PaperLib.Subcoalgebra.subtypeCoalgHom_apply] at hm
          simpa [CoalgHom.comp_apply, PaperLib.Subcoalgebra.subtypeCoalgHom_apply] using hm.2
    have hcorF'_mem : ∀ u : F', (u : C) ∈ coradical K C → u ∈ coradical K F' := fun u hu ↦ by
      have hm : (u : C) ∈ (coradical K F').map (PaperLib.Subcoalgebra.subtypeCoalgHom F') := by
        rw [coradical_inf_eq]; exact ⟨u.property, hu⟩
      obtain ⟨v, hv, hvu⟩ := TauCeti.Subcoalgebra.mem_map.mp hm
      rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply] at hvu
      exact (Subtype.ext hvu) ▸ hv
    let toMsubLin : A →ₗ[K] m.sub :=
      { toFun := fun a ↦ ⟨a.val.val, by
          have ha := a.property
          change PaperLib.Subcoalgebra.subtypeCoalgHom F' a.val ∈ (m.sub ⊓ F').toSubmodule at ha
          rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply,
            TauCeti.Subcoalgebra.mem_toSubmodule] at ha
          exact ha.1⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let toMsub : A →ₗc[K] m.sub :=
      { toLinearMap := toMsubLin
        counit_comp := LinearMap.ext fun a ↦ by
          rw [LinearMap.comp_apply]
          have h1 := CoalgHomClass.counit_comp_apply
            (PaperLib.Subcoalgebra.subtypeCoalgHom m.sub) (toMsubLin a)
          have h2 := CoalgHomClass.counit_comp_apply
            (PaperLib.Subcoalgebra.subtypeCoalgHom F') a.val
          have h3 := CoalgHomClass.counit_comp_apply (PaperLib.Subcoalgebra.subtypeCoalgHom A) a
          rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply] at h1 h2 h3
          exact h1.symm.trans (h2.trans h3)
        map_comp_comul := LinearMap.ext fun a ↦ by
          apply _root_.TensorProduct.map_injective_of_flat_flat
            (PaperLib.Subcoalgebra.subtypeCoalgHom m.sub).toLinearMap
            (PaperLib.Subcoalgebra.subtypeCoalgHom m.sub).toLinearMap
            (PaperLib.Subcoalgebra.subtypeCoalgHom_injective m.sub)
            (PaperLib.Subcoalgebra.subtypeCoalgHom_injective m.sub)
          rw [LinearMap.comp_apply, LinearMap.comp_apply, ← LinearMap.comp_apply,
            ← _root_.TensorProduct.map_comp, CoalgHom.toLinearMap_eq_ofClass,
            CoalgHomClass.map_comp_comul_apply (PaperLib.Subcoalgebra.subtypeCoalgHom m.sub)]
          have hcomp :
              (PaperLib.Subcoalgebra.subtypeCoalgHom m.sub : m.sub →ₗ[K] C) ∘ₗ toMsubLin =
                (PaperLib.Subcoalgebra.subtypeCoalgHom F' : F' →ₗ[K] C) ∘ₗ
                  (PaperLib.Subcoalgebra.subtypeCoalgHom A : A →ₗ[K] F') := by
            ext x
            simp only [LinearMap.comp_apply, CoalgHom.coe_linearMapOfClass,
              PaperLib.Subcoalgebra.subtypeCoalgHom_apply]
            rfl
          rw [hcomp, _root_.TensorProduct.map_comp, LinearMap.comp_apply,
            CoalgHomClass.map_comp_comul_apply (PaperLib.Subcoalgebra.subtypeCoalgHom A),
            CoalgHomClass.map_comp_comul_apply (PaperLib.Subcoalgebra.subtypeCoalgHom F')]
          simp only [PaperLib.Subcoalgebra.subtypeCoalgHom_apply]
          rfl }
    let δA_to_F' : A →ₗc[K] F' :=
      PaperLib.CoalgHom.codRestrict
        (((PaperLib.Subcoalgebra.subtypeCoalgHom (coradical K C)).comp m.retract).comp toMsub)
        F' fun a ↦ by
          have ha := a.property
          change PaperLib.Subcoalgebra.subtypeCoalgHom F' a.val ∈ (m.sub ⊓ F').toSubmodule at ha
          rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply,
            TauCeti.Subcoalgebra.mem_toSubmodule] at ha
          have hmem : (m.retract ⟨a.val.val, ha.1⟩ : C) ∈ F' := (hret_mem a.val.val ha.1 ha.2).1
          have hto : toMsub a = ⟨a.val.val, ha.1⟩ := rfl
          rw [CoalgHom.comp_apply, CoalgHom.comp_apply,
            PaperLib.Subcoalgebra.subtypeCoalgHom_apply, hto]
          exact hmem
    let δA : A →ₗc[K] coradical K F' :=
      PaperLib.CoalgHom.codRestrict δA_to_F' (coradical K F') fun a ↦ hcorF'_mem (δA_to_F' a) (by
        simp [δA_to_F', PaperLib.CoalgHom.coe_codRestrict_apply,
          PaperLib.Subcoalgebra.subtypeCoalgHom_apply])
    obtain ⟨δF', hδF'⟩ :=
      exists_coradical_retraction_extend_of_finiteDimensional hF'pt A hcor_le_A δA
    let rF' : F' →ₗc[K] coradical K C := jF'.comp δF'
    have hagree : ∀ (y : C) (hym : y ∈ m.sub) (hyF' : y ∈ F'),
        m.retract ⟨y, hym⟩ = rF' ⟨y, hyF'⟩ := fun y hym hyF' ↦ by
      have hyA : (⟨y, hyF'⟩ : F') ∈ A := by
        change PaperLib.Subcoalgebra.subtypeCoalgHom F' ⟨y, hyF'⟩ ∈ (m.sub ⊓ F').toSubmodule
        rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply, TauCeti.Subcoalgebra.mem_toSubmodule]
        exact ⟨hym, hyF'⟩
      have h1 := hδF' ⟨⟨y, hyF'⟩, hyA⟩
      apply Subtype.ext
      change (m.retract ⟨y, hym⟩ : C) = ((jF' (δF' ⟨y, hyF'⟩)) : C)
      rw [h1]
      simp [jF', δA, δA_to_F', toMsub, toMsubLin, PaperLib.CoalgHom.coe_codRestrict_apply,
        PaperLib.Subcoalgebra.subtypeCoalgHom_apply]
    let rGlue : (m.sub ⊔ F' : TauCeti.Subcoalgebra K C) →ₗc[K] coradical K C :=
      glueSubcoalgebraCoalgHom m.sub F' m.retract rF' hagree
    let q : PartialCoradRetract K C :=
      { sub := m.sub ⊔ F'
        le_sub := m.le_sub.trans le_sup_left
        retract := rGlue
        retract_corad := fun u ↦
          (glueSubcoalgebraCoalgHom_left m.sub F' m.retract rF' hagree ⟨u.val, m.le_sub
              u.property⟩).trans
            (m.retract_corad u) }
    have hmq : m ≤ q :=
      ⟨le_sup_left, fun u ↦ glueSubcoalgebraCoalgHom_left m.sub F' m.retract rF' hagree u⟩
    have hqm : q ≤ m := hm hmq
    have hsub_le : m.sub ⊔ F' ≤ m.sub := hqm.1
    exact hxm (hsub_le ((le_sup_right : F' ≤ m.sub ⊔ F') ((le_sup_left : F ≤ F') hxF)))
  let φTopLin : C →ₗ[K] m.sub :=
    { toFun := fun c ↦ ⟨c, hm_top.symm ▸ trivial⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let φTop : C →ₗc[K] m.sub :=
    { toLinearMap := φTopLin
      counit_comp := LinearMap.ext fun c ↦ by
        rw [LinearMap.comp_apply]
        have h1 := CoalgHomClass.counit_comp_apply
          (PaperLib.Subcoalgebra.subtypeCoalgHom m.sub) (φTopLin c)
        rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply] at h1
        exact h1.symm
      map_comp_comul := LinearMap.ext fun c ↦ by
        apply _root_.TensorProduct.map_injective_of_flat_flat
          (PaperLib.Subcoalgebra.subtypeCoalgHom m.sub).toLinearMap
          (PaperLib.Subcoalgebra.subtypeCoalgHom m.sub).toLinearMap
          (PaperLib.Subcoalgebra.subtypeCoalgHom_injective m.sub)
          (PaperLib.Subcoalgebra.subtypeCoalgHom_injective m.sub)
        rw [LinearMap.comp_apply, LinearMap.comp_apply, ← LinearMap.comp_apply,
          ← _root_.TensorProduct.map_comp, CoalgHom.toLinearMap_eq_ofClass,
          CoalgHomClass.map_comp_comul_apply (PaperLib.Subcoalgebra.subtypeCoalgHom m.sub)]
        have hid :
            (PaperLib.Subcoalgebra.subtypeCoalgHom m.sub : m.sub →ₗ[K] C) ∘ₗ φTopLin =
              LinearMap.id := by
          ext x
          simp only [LinearMap.comp_apply, LinearMap.id_apply, CoalgHom.coe_linearMapOfClass,
            PaperLib.Subcoalgebra.subtypeCoalgHom_apply]
          rfl
        rw [hid, _root_.TensorProduct.map_id, LinearMap.id_apply,
          PaperLib.Subcoalgebra.subtypeCoalgHom_apply]
        rfl }
  have hφTop_bij : Function.Bijective φTop :=
    ⟨fun _ _ h ↦ congrArg Subtype.val h, fun ⟨c, _⟩ ↦ ⟨c, rfl⟩⟩
  let eTop : C ≃ₗc[K] m.sub := CoalgEquiv.ofBijective (f := φTop) hφTop_bij
  refine ⟨m.retract.comp eTop.toCoalgHom, CoalgHom.ext fun x ↦ ?_⟩
  simp only [CoalgHom.comp_apply, CoalgHom.id_apply, PaperLib.Subcoalgebra.subtypeCoalgHom_apply]
  change m.retract (eTop x.val) = x
  rw [show eTop x.val = ⟨x.val, m.le_sub x.property⟩ from Subtype.ext (by
    dsimp only [eTop]; rw [CoalgEquiv.coe_ofBijective]; rfl)]
  exact m.retract_corad x

/-- Every pointed coalgebra `C` over an arbitrary field `K` admits a coalgebra retraction onto the
group-like coalgebra `GroupLike K C →₀ K`. -/
theorem IsPointed.exists_groupLike_retraction {C : Type v}
    [AddCommGroup C] [Module K C] [Coalgebra K C] (hC : IsPointed K C) :
    ∃ δ : C →ₗc[K] (GroupLike K C →₀ K),
      δ.comp (evalGroupLikeCoalgHom K C) = CoalgHom.id K (GroupLike K C →₀ K) := by
  obtain ⟨δ₀, hδ₀⟩ := hC.exists_coradical_retraction
  let e₀ := hC.groupLikeFinsuppEquivCoradical
  refine ⟨e₀.symm.toCoalgHom.comp δ₀, Finsupp.coalgHom_ext_single fun g ↦ ?_⟩
  simp only [CoalgHom.comp_apply, CoalgHom.id_apply, evalGroupLikeCoalgHom_single, one_smul]
  have h1 : δ₀ (g : C) = ⟨g.val, groupLikeSetSpan_univ_le_coradical
      (TauCeti.Subcoalgebra.groupLike_mem_groupLikeSetSpan trivial)⟩ := by
    simpa [PaperLib.Subcoalgebra.subtypeCoalgHom_apply] using
      CoalgHom.congr_fun hδ₀ ⟨g.val, groupLikeSetSpan_univ_le_coradical
        (TauCeti.Subcoalgebra.groupLike_mem_groupLikeSetSpan trivial)⟩
  have h2 : e₀ (Finsupp.single g 1) = ⟨g.val, groupLikeSetSpan_univ_le_coradical
      (TauCeti.Subcoalgebra.groupLike_mem_groupLikeSetSpan trivial)⟩ :=
    Subtype.ext (by simp [e₀])
  rw [h1, ← h2]
  exact e₀.symm_apply_apply (Finsupp.single g 1)

end CoradicalRetraction

/-! ### 6. The coreflective category `PointedCoalgCat K` and bicompleteness -/

section PointedCategory

open CategoryTheory CategoryTheory.Limits

/-- The category `PointedCoalgCat.{u, v} K` of pointed `K`-coalgebras (full subcategory of
`CoalgCat.{v, u} K` spanned by coalgebras satisfying `Coalgebra.IsPointed K`). -/
structure PointedCoalgCat (K : Type u) [Field K] extends CoalgCat.{v, u} K where
  /-- Pointedness witness on the underlying coalgebra. -/
  isPointed : IsPointed K carrier

namespace PointedCoalgCat

variable (K : Type u) [Field K]

/-- Coercion from an object of `PointedCoalgCat.{u, v} K` to its carrier type. -/
instance instCoeSort : CoeSort (PointedCoalgCat.{u, v} K) (Type v) :=
  ⟨fun X ↦ X.toCoalgCat⟩

/-- Constructor packaging a pointed `K`-coalgebra as an object of `PointedCoalgCat.{u, v} K`. -/
abbrev of (X : Type v) [AddCommGroup X] [Module K X] [Coalgebra K X]
    (hX : IsPointed K X) : PointedCoalgCat.{u, v} K :=
  { CoalgCat.of K X with isPointed := hX }

/-- Morphisms in `PointedCoalgCat.{u, v} K` are morphisms in `CoalgCat.{v, u} K`. -/
@[ext]
structure Hom (X Y : PointedCoalgCat.{u, v} K) where
  /-- Underlying morphism in `CoalgCat.{v, u} K`. -/
  toCoalgCatHom : X.toCoalgCat ⟶ Y.toCoalgCat

/-- Category instance on `PointedCoalgCat.{u, v} K`. -/
instance instCategory : Category (PointedCoalgCat.{u, v} K) where
  Hom X Y := Hom K X Y
  id X := ⟨𝟙 X.toCoalgCat⟩
  comp f g := ⟨f.toCoalgCatHom ≫ g.toCoalgCatHom⟩

/-- Constructor turning a coalgebra homomorphism between pointed coalgebras into a morphism in
`PointedCoalgCat.{u, v} K`. -/
abbrev ofHom {X Y : PointedCoalgCat.{u, v} K} (f : X →ₗc[K] Y) : X ⟶ Y :=
  ⟨CoalgCat.ofHom f⟩

@[ext] theorem hom_ext {X Y : PointedCoalgCat.{u, v} K} {f g : X ⟶ Y}
    (h : f.toCoalgCatHom = g.toCoalgCatHom) : f = g :=
  Hom.ext h

@[simp] theorem toCoalgCatHom_id (X : PointedCoalgCat.{u, v} K) :
    (𝟙 X : X ⟶ X).toCoalgCatHom = 𝟙 X.toCoalgCat := rfl

@[simp] theorem toCoalgCatHom_comp {X Y Z : PointedCoalgCat.{u, v} K} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toCoalgCatHom = f.toCoalgCatHom ≫ g.toCoalgCatHom := rfl

/-- The full and faithful forgetful functor `PointedCoalgCat.{u, v} K ⥤ CoalgCat.{v, u} K`. -/
def forgetToCoalgCat : PointedCoalgCat.{u, v} K ⥤ CoalgCat.{v, u} K where
  obj X := X.toCoalgCat
  map f := f.toCoalgCatHom

/-- `forgetToCoalgCat K` is faithful. -/
instance instFaithfulForgetToCoalgCat : (forgetToCoalgCat.{u, v} K).Faithful where
  map_injective h := Hom.ext h

/-- `forgetToCoalgCat K` is full. -/
instance instFullForgetToCoalgCat : (forgetToCoalgCat.{u, v} K).Full where
  map_surjective f := ⟨⟨f⟩, rfl⟩

/-- Any coalgebra homomorphism out of a pointed coalgebra factors through the pointed part of its
codomain. -/
private noncomputable def factorThroughPointedPart {X : Type v} {Y : Type v}
    [AddCommGroup X] [Module K X] [Coalgebra K X]
    [AddCommGroup Y] [Module K Y] [Coalgebra K Y]
    (hX : IsPointed K X) (f : X →ₗc[K] Y) : X →ₗc[K] pointedPart K Y :=
  PaperLib.CoalgHom.codRestrict f (pointedPart K Y) fun x ↦ by
    let im : TauCeti.Subcoalgebra K Y := (⊤ : TauCeti.Subcoalgebra K X).map f
    have him_pt : IsPointed K im := by
      let surjMap : X →ₗc[K] im := PaperLib.CoalgHom.codRestrict f im fun a ↦
        TauCeti.Subcoalgebra.mem_map_of_mem f (TauCeti.Subcoalgebra.mem_top a)
      have hsurj : Function.Surjective surjMap := fun ⟨y, hy⟩ ↦ by
        obtain ⟨a, _, rfl⟩ := TauCeti.Subcoalgebra.mem_map.mp hy
        exact ⟨a, Subtype.ext (by simp [surjMap, PaperLib.CoalgHom.coe_codRestrict_apply])⟩
      exact hX.of_surjective hsurj
    have hle : im ≤ pointedPart K Y := le_pointedPart_iff.mpr him_pt
    exact hle (TauCeti.Subcoalgebra.mem_map_of_mem f (TauCeti.Subcoalgebra.mem_top x))

private lemma coe_factorThroughPointedPart {X : Type v} {Y : Type v}
    [AddCommGroup X] [Module K X] [Coalgebra K X]
    [AddCommGroup Y] [Module K Y] [Coalgebra K Y]
    (hX : IsPointed K X) (f : X →ₗc[K] Y) (x : X) :
    (factorThroughPointedPart K hX f x : Y) = f x :=
  PaperLib.CoalgHom.coe_codRestrict_apply f (pointedPart K Y) _ x

/-- The coreflector functor `CoalgCat.{v, u} K ⥤ PointedCoalgCat.{u, v} K` sending every coalgebra
`C` to its largest pointed subcoalgebra `pointedPart K C`. -/
noncomputable def coreflector : CoalgCat.{v, u} K ⥤ PointedCoalgCat.{u, v} K where
  obj C := of K (pointedPart K C) (isPointed_pointedPart K C)
  map {C D} f :=
    ⟨CoalgCat.ofHom (factorThroughPointedPart K (isPointed_pointedPart K C)
      (f.toCoalgHom.comp (PaperLib.Subcoalgebra.subtypeCoalgHom (pointedPart K C))))⟩
  map_id C := by
    apply hom_ext; apply CoalgCat.hom_ext; apply CoalgHom.ext; intro x
    apply Subtype.ext
    have h := coe_factorThroughPointedPart K (isPointed_pointedPart K C)
      ((CoalgCat.Hom.toCoalgHom (𝟙 C)).comp
        (PaperLib.Subcoalgebra.subtypeCoalgHom (pointedPart K C))) x
    rw [CoalgHom.comp_apply, PaperLib.Subcoalgebra.subtypeCoalgHom_apply,
      CoalgCat.toCoalgHom_id, CoalgHom.id_apply] at h
    exact h
  map_comp {C D E} f g := by
    apply hom_ext; apply CoalgCat.hom_ext; apply CoalgHom.ext; intro x
    apply Subtype.ext
    have hL := coe_factorThroughPointedPart K (isPointed_pointedPart K C)
      ((f ≫ g).toCoalgHom.comp (PaperLib.Subcoalgebra.subtypeCoalgHom (pointedPart K C))) x
    have h1 := coe_factorThroughPointedPart K (isPointed_pointedPart K C)
      (f.toCoalgHom.comp (PaperLib.Subcoalgebra.subtypeCoalgHom (pointedPart K C))) x
    have h2 := coe_factorThroughPointedPart K (isPointed_pointedPart K D)
      (g.toCoalgHom.comp (PaperLib.Subcoalgebra.subtypeCoalgHom (pointedPart K D)))
      (factorThroughPointedPart K (isPointed_pointedPart K C)
        (f.toCoalgHom.comp (PaperLib.Subcoalgebra.subtypeCoalgHom (pointedPart K C))) x)
    rw [CoalgHom.comp_apply, PaperLib.Subcoalgebra.subtypeCoalgHom_apply, h1,
      CoalgHom.comp_apply, PaperLib.Subcoalgebra.subtypeCoalgHom_apply] at h2
    rw [CoalgHom.comp_apply, CoalgCat.toCoalgHom_comp, CoalgHom.comp_apply,
      PaperLib.Subcoalgebra.subtypeCoalgHom_apply] at hL
    exact hL.trans h2.symm

/-- Coreflector adjunction `forgetToCoalgCat K ⊣ coreflector K`. -/
noncomputable def adjunction : forgetToCoalgCat.{u, v} K ⊣ coreflector.{u, v} K :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦
        { toFun := fun f ↦
            ⟨CoalgCat.ofHom (factorThroughPointedPart K X.isPointed f.toCoalgHom)⟩
          invFun := fun g ↦
            CoalgCat.ofHom
              ((PaperLib.Subcoalgebra.subtypeCoalgHom (pointedPart K Y)).comp
                g.toCoalgCatHom.toCoalgHom)
          left_inv := fun f ↦ by
            apply CoalgCat.hom_ext; apply CoalgHom.ext; intro x
            have h := coe_factorThroughPointedPart K X.isPointed f.toCoalgHom x
            change PaperLib.Subcoalgebra.subtypeCoalgHom (pointedPart K Y)
              (factorThroughPointedPart K X.isPointed f.toCoalgHom x) = f.toCoalgHom x
            rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply]
            exact h
          right_inv := fun g ↦ by
            apply hom_ext; apply CoalgCat.hom_ext; apply CoalgHom.ext; intro x
            apply Subtype.ext
            let g' : (X : Type v) →ₗc[K] pointedPart K Y := g.toCoalgCatHom.toCoalgHom
            have h := coe_factorThroughPointedPart K X.isPointed
              ((PaperLib.Subcoalgebra.subtypeCoalgHom (pointedPart K Y)).comp g') x
            have hr :
                ((PaperLib.Subcoalgebra.subtypeCoalgHom (pointedPart K Y)).comp g') x =
                  (g' x).val := by
              rw [CoalgHom.comp_apply, PaperLib.Subcoalgebra.subtypeCoalgHom_apply]
            exact h.trans hr }
      homEquiv_naturality_left_symm := fun f g ↦ by
        apply CoalgCat.hom_ext; apply CoalgHom.ext; intro x; rfl
      homEquiv_naturality_right := fun {X Y Z} f g ↦ by
        apply hom_ext; apply CoalgCat.hom_ext; apply CoalgHom.ext; intro x
        apply Subtype.ext
        have hL := coe_factorThroughPointedPart K X.isPointed (f ≫ g).toCoalgHom x
        have h1 := coe_factorThroughPointedPart K X.isPointed f.toCoalgHom x
        have h2 := coe_factorThroughPointedPart K (isPointed_pointedPart K Y)
          (g.toCoalgHom.comp (PaperLib.Subcoalgebra.subtypeCoalgHom (pointedPart K Y)))
          (factorThroughPointedPart K X.isPointed f.toCoalgHom x)
        rw [CoalgHom.comp_apply, PaperLib.Subcoalgebra.subtypeCoalgHom_apply, h1] at h2
        have hfg : (f ≫ g).toCoalgHom x = g.toCoalgHom (f.toCoalgHom x) := rfl
        exact (hL.trans hfg).trans h2.symm }

/-- `PointedCoalgCat.{u, v} K` is a coreflective full subcategory of `CoalgCat.{v, u} K`. -/
noncomputable instance instCoreflective : Coreflective (forgetToCoalgCat.{u, v} K) where
  R := coreflector.{u, v} K
  adj := adjunction.{u, v} K

/-- `PointedCoalgCat.{u, v} K` has all small limits (inherited via coreflectivity from
`CoalgCat.{v, u} K`). -/
noncomputable instance instHasLimits : HasLimits (PointedCoalgCat.{u, v} K) := by
  open scoped CoalgCat in
  exact hasLimits_of_coreflective (forgetToCoalgCat.{u, v} K)

/-- `PointedCoalgCat.{u, v} K` has all small colimits (inherited via coreflectivity from
`CoalgCat.{v, u} K`). -/
noncomputable instance instHasColimits : HasColimits (PointedCoalgCat.{u, v} K) := by
  open scoped CoalgCat in
  exact hasColimits_of_coreflective (forgetToCoalgCat.{u, v} K)

end PointedCoalgCat

end PointedCategory

/-! ### 7. Rational non-vacuity and separating witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` cosimplicity and non-pointedness witness: `MatrixCoalgebra (Fin 2) ℚ`
is cosimple but not pointed. -/
theorem isCosimple_and_not_isPointed_matrixCoalgebra_fin_two_rat :
    IsCosimple ℚ (MatrixCoalgebra (Fin 2) ℚ) ∧ ¬ IsPointed ℚ (MatrixCoalgebra (Fin 2) ℚ) := by
  refine ⟨isCosimple_matrixCoalgebra ℚ (Fin 2), ?_⟩
  rw [isPointed_matrixCoalgebra_iff]
  decide

/-- Positive `[Nontrivial]` witness: `MatrixCoalgebra (Fin 1) ℚ` is both cosimple and pointed. -/
theorem isCosimple_and_isPointed_matrixCoalgebra_fin_one_rat :
    IsCosimple ℚ (MatrixCoalgebra (Fin 1) ℚ) ∧ IsPointed ℚ (MatrixCoalgebra (Fin 1) ℚ) := by
  refine ⟨isCosimple_matrixCoalgebra ℚ (Fin 1), ?_⟩
  rw [isPointed_matrixCoalgebra_iff]
  decide

/-- Separating witness for `pointedPart`: the pointed part of `MatrixCoalgebra (Fin 2) ℚ` is `⊥`,
while the pointed part of `Fin 2 →₀ ℚ` is `⊤`. -/
theorem pointedPart_matrix_bot_and_finsupp_top_rat :
    pointedPart ℚ (MatrixCoalgebra (Fin 2) ℚ) = ⊥ ∧ pointedPart ℚ (Fin 2 →₀ ℚ) = ⊤ := by
  refine ⟨?_, (pointedPart_eq_top_iff).mpr (isPointed_finsupp ℚ (Fin 2))⟩
  have hcos := isCosimple_matrixCoalgebra ℚ (Fin 2)
  rcases ((isCosimple_def ℚ _).mp hcos).2 (pointedPart ℚ (MatrixCoalgebra (Fin 2) ℚ)) with
    hbot | htop
  · exact hbot
  · exfalso
    exact isCosimple_and_not_isPointed_matrixCoalgebra_fin_two_rat.2
      (pointedPart_eq_top_iff.mp htop)

/-- Non-vacuity witness for `IsPointed.exists_coradical_retraction` on `PointedPrimitive ℚ (Fin 1)`.
-/
theorem exists_coradical_retraction_pointedPrimitive_fin_one_rat :
    ∃ δ : PointedPrimitive ℚ (Fin 1) →ₗc[ℚ] coradical ℚ (PointedPrimitive ℚ (Fin 1)),
      δ.comp (PaperLib.Subcoalgebra.subtypeCoalgHom
          (coradical ℚ (PointedPrimitive ℚ (Fin 1)))) =
        CoalgHom.id ℚ (coradical ℚ (PointedPrimitive ℚ (Fin 1))) := by
  have hpt : IsPointed ℚ (PointedPrimitive ℚ (Fin 1)) := (isPointed_def _ _).mpr fun S ↦ by
    have hS : S.val = PointedPrimitive.subcoalgebraG ℚ (Fin 1) :=
      PointedPrimitive.eq_subcoalgebraG_of_isAtom S.property
    rw [hS,
      ← (PaperLib.Subcoalgebra.toSubmoduleLinearEquiv
        (PointedPrimitive.subcoalgebraG ℚ (Fin 1))).finrank_eq,
      PointedPrimitive.subcoalgebraG_toSubmodule]
    exact finrank_span_singleton
      (PointedPrimitive.isGroupLikeElem_g (R := ℚ) (I := Fin 1)).ne_zero
  exact hpt.exists_coradical_retraction

end Witnesses

end Coalgebra
