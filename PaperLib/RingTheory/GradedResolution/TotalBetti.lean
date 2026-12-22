module

public import PaperLib.RingTheory.GradedResolution.MinimalResolution

import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
import TauCeti.Algebra.Homology.EulerCharacteristic.ExtEuler.Graded.ForgetGrading.Comparison
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Total Betti Numbers, Projective Resolution Bounds, and Graded-Ungraded Comparison

This module develops ungraded total Betti numbers over multivariate polynomial rings
`MvPolynomial V k`, general `ProjectiveResolution` Betti bounds and equalities in any `k`-linear
abelian category, free-module `Hom(-, k)` dimensions and constant-coefficient differential
criteria, graded total Betti numbers `TauCeti.polyTotalBetti` with their graded-ungraded
comparison `TauCeti.polyTotalBetti_eq_mvPolyTotalBetti` and universe-lift bridge, and concrete
`[Nontrivial]` witnesses on `MvPolynomial (Fin 2) ℚ`.

## Main declarations

* `TauCeti.mvPolyResidueModule`, `TauCeti.mvPolyResidueLinearEquiv`,
  `TauCeti.mvPolyQuotientModule`, `TauCeti.mvPolyTotalBetti`,
  `TauCeti.mvPolyTotalBetti_def`, `TauCeti.mvPolyTotalBetti_of_iso`,
  `TauCeti.mvPolyTotalBetti_quotient_zero_of_le_idealOfVars`,
  `TauCeti.mvPolyTotalBetti_quotient_zero_of_eq_top`,
  `TauCeti.mvPolyTotalBetti_quotient_renameEquiv`: ungraded total Betti numbers over
  `MvPolynomial V k` and their basic invariance and boundary properties.
* `TauCeti.finrank_ext_le_finrank_hom`,
  `TauCeti.finrank_ext_lt_finrank_hom_of_differential_comp_ne_zero`,
  `TauCeti.finrank_ext_eq_finrank_hom_zero_of_differential_comp_eq_zero`,
  `TauCeti.finrank_ext_eq_finrank_hom_succ_of_differential_comp_eq_zero`: general
  `ProjectiveResolution` Betti dimension bounds and minimal-differential equalities.
* `TauCeti.mvPolyFreeModule`, `TauCeti.freeHomResidueEquiv`,
  `TauCeti.finrank_freeHomResidue_eq_card`,
  `TauCeti.forall_comp_freeHomResidue_eq_zero_iff`,
  `TauCeti.exists_comp_freeHomResidue_ne_zero_iff`: free polynomial module `Hom` into the residue
  field and constant-coefficient criteria for differentials.
* `TauCeti.polyTotalBetti`, `TauCeti.polyTotalBetti_def`,
  `TauCeti.polyTotalBetti_eq_mvPolyTotalBetti`, `TauCeti.polyTotalBetti_eq_zero_of_gt_card`,
  `TauCeti.mvPolyTotalBetti_quotient_eq_polyTotalBetti_ulift`: graded total Betti numbers,
  agreement with ungraded total Betti numbers after forgetting the grading, and universe-lift
  comparison.
* `TauCeti.witness_totalBetti_finTwo_rat`, `TauCeti.witness_freeHom_constCoeff_finTwo_rat`:
  concrete `[Nontrivial]` and `I = ⊤` witnesses on `MvPolynomial (Fin 2) ℚ`.

## References

* Guillermo Alesandroni, Christopher Chin, Noah Ripke, *Characterizing Steiner systems via Betti
  numbers of monomial ideals*, arXiv:2609.31783 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators DirectSum

namespace TauCeti

open CategoryTheory CategoryTheory.Abelian

/-! ### 1. Ungraded total Betti numbers over polynomial rings -/

section UngradedTotalBetti

universe uV uW uk

section ResidueModule

variable (V : Type uV) (k : Type uk) [CommRing k]

/-- The residue field `MvPolynomial V k ⧸ MvPolynomial.idealOfVars V k` as an object of
`ModuleCat (MvPolynomial V k)`. -/
noncomputable def mvPolyResidueModule : ModuleCat.{max uV uk} (MvPolynomial V k) :=
  ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ MvPolynomial.idealOfVars V k)

/-- Definitional formula for `TauCeti.mvPolyResidueModule`. -/
theorem mvPolyResidueModule_def :
    mvPolyResidueModule V k =
      ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ MvPolynomial.idealOfVars V k) := rfl

/-- Canonical `MvPolynomial V k`-linear equivalence identifying `mvPolyResidueModule V k` with
the quotient ring `MvPolynomial V k ⧸ MvPolynomial.idealOfVars V k`. -/
noncomputable def mvPolyResidueLinearEquiv :
    mvPolyResidueModule V k ≃ₗ[MvPolynomial V k]
      (MvPolynomial V k ⧸ MvPolynomial.idealOfVars V k) :=
  LinearEquiv.refl (MvPolynomial V k) _

/-- Definitional formula for `TauCeti.mvPolyResidueLinearEquiv`. -/
theorem mvPolyResidueLinearEquiv_def :
    mvPolyResidueLinearEquiv V k = LinearEquiv.refl (MvPolynomial V k) _ := rfl

end ResidueModule

section QuotientModule

variable {V : Type uV} {k : Type uk} [CommRing k]

/-- The quotient module `MvPolynomial V k ⧸ I` as an object of `ModuleCat (MvPolynomial V k)`. -/
noncomputable abbrev mvPolyQuotientModule (I : Ideal (MvPolynomial V k)) :
    ModuleCat.{max uV uk} (MvPolynomial V k) :=
  ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ I)

/-- Definitional formula for `TauCeti.mvPolyQuotientModule`. -/
theorem mvPolyQuotientModule_def (I : Ideal (MvPolynomial V k)) :
    mvPolyQuotientModule I = ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ I) := rfl

end QuotientModule

section BettiDef

variable {V : Type uV} {W : Type uW} {k : Type uk} [Field k]

/-- The `i`-th ungraded total Betti number of an `MvPolynomial V k`-module `M`, defined as
`Module.finrank k (Ext M (mvPolyResidueModule V k) i)`. -/
noncomputable def mvPolyTotalBetti (M : ModuleCat.{max uV uk} (MvPolynomial V k))
    (i : ℕ) : ℕ :=
  Module.finrank k (Ext.{max uV uk} M (mvPolyResidueModule V k) i)

/-- Definitional formula for `TauCeti.mvPolyTotalBetti`. -/
theorem mvPolyTotalBetti_def (M : ModuleCat.{max uV uk} (MvPolynomial V k)) (i : ℕ) :
    mvPolyTotalBetti M i = Module.finrank k (Ext.{max uV uk} M (mvPolyResidueModule V k) i) := rfl

/-- Total Betti numbers are invariant under isomorphism in `ModuleCat (MvPolynomial V k)`. -/
theorem mvPolyTotalBetti_of_iso {M N : ModuleCat.{max uV uk} (MvPolynomial V k)}
    (e : M ≅ N) (i : ℕ) : mvPolyTotalBetti M i = mvPolyTotalBetti N i :=
  (extLinearEquivOfIso k e (Iso.refl _) i).finrank_eq

/-- Total Betti numbers of a zero module vanish in every homological degree. -/
theorem mvPolyTotalBetti_of_isZero {M : ModuleCat.{max uV uk} (MvPolynomial V k)}
    (hM : Limits.IsZero M) (i : ℕ) : mvPolyTotalBetti M i = 0 := by
  have := subsingleton_ext_of_isZero_left hM (mvPolyResidueModule V k) i
  exact Module.finrank_zero_of_subsingleton

/-- Total Betti numbers of a subsingleton module vanish in every homological degree. -/
theorem mvPolyTotalBetti_of_subsingleton {M : ModuleCat.{max uV uk} (MvPolynomial V k)}
    [Subsingleton M] (i : ℕ) : mvPolyTotalBetti M i = 0 :=
  mvPolyTotalBetti_of_isZero (@ModuleCat.isZero_of_subsingleton _ _ _ inferInstance) i

/-- Total Betti numbers of the zero quotient `MvPolynomial V k ⧸ ⊤` vanish in every degree. -/
@[simp]
theorem mvPolyTotalBetti_quotient_top (i : ℕ) :
    mvPolyTotalBetti (mvPolyQuotientModule (⊤ : Ideal (MvPolynomial V k))) i = 0 := by
  have : Subsingleton (mvPolyQuotientModule (⊤ : Ideal (MvPolynomial V k))) :=
    Submodule.Quotient.subsingleton_iff.mpr rfl
  exact mvPolyTotalBetti_of_subsingleton i

/-- For `I = ⊤`, all total Betti numbers of `mvPolyQuotientModule I` vanish. -/
theorem mvPolyTotalBetti_quotient_eq_zero_of_eq_top {I : Ideal (MvPolynomial V k)}
    (hI : I = ⊤) (i : ℕ) : mvPolyTotalBetti (mvPolyQuotientModule I) i = 0 := by
  subst hI
  exact mvPolyTotalBetti_quotient_top i

/-- The `0`-th total Betti number of `mvPolyQuotientModule ⊤` (or any `I = ⊤`) is `0`. -/
theorem mvPolyTotalBetti_quotient_zero_of_eq_top {I : Ideal (MvPolynomial V k)}
    (hI : I = ⊤) : mvPolyTotalBetti (mvPolyQuotientModule I) 0 = 0 :=
  mvPolyTotalBetti_quotient_eq_zero_of_eq_top hI 0

/-- For an ideal `I ≤ MvPolynomial.idealOfVars V k`, `Hom(R ⧸ I, k)` is `k`-linearly equivalent to
`k` via evaluation at `1 + I`. -/
noncomputable def mvPolyQuotientHomResidueEquiv {I : Ideal (MvPolynomial V k)}
    (hI : I ≤ MvPolynomial.idealOfVars V k) :
    (mvPolyQuotientModule I ⟶ mvPolyResidueModule V k) ≃ₗ[k] k where
  toFun f :=
    mvPolynomialResidueAlgEquiv V k (mvPolyResidueLinearEquiv V k (f.hom (Ideal.Quotient.mk I 1)))
  invFun c := c • ModuleCat.ofHom
    ((mvPolyResidueLinearEquiv V k).symm.toLinearMap.comp (Submodule.factor hI))
  left_inv f := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h1 : Ideal.Quotient.mk I a = a • Ideal.Quotient.mk I 1 := by
      change Ideal.Quotient.mk I a = Ideal.Quotient.mk I a * Ideal.Quotient.mk I 1
      rw [← map_mul, mul_one]
    rw [h1, map_smul, map_smul]
    congr 1
    apply (mvPolyResidueLinearEquiv V k).injective
    apply (mvPolynomialResidueAlgEquiv V k).injective
    set c : k := mvPolynomialResidueAlgEquiv V k
      (mvPolyResidueLinearEquiv V k (f.hom (Ideal.Quotient.mk I 1)))
    have hsm : mvPolyResidueLinearEquiv V k (((c • ModuleCat.ofHom
          ((mvPolyResidueLinearEquiv V k).symm.toLinearMap.comp (Submodule.factor hI))).hom)
          (Ideal.Quotient.mk I 1)) =
        Ideal.Quotient.mk (MvPolynomial.idealOfVars V k) (MvPolynomial.C c) := by
      change (MvPolynomial.C c : MvPolynomial V k) •
          Ideal.Quotient.mk (MvPolynomial.idealOfVars V k) 1 = _
      change Ideal.Quotient.mk (MvPolynomial.idealOfVars V k) (MvPolynomial.C c) *
        Ideal.Quotient.mk (MvPolynomial.idealOfVars V k) 1 = _
      rw [← map_mul, mul_one]
    rw [hsm, mvPolynomialResidueAlgEquiv_mk, MvPolynomial.constantCoeff_C]
  right_inv c := by
    change mvPolynomialResidueAlgEquiv V k ((MvPolynomial.C c : MvPolynomial V k) •
      Ideal.Quotient.mk (MvPolynomial.idealOfVars V k) 1) = c
    have hsm : (MvPolynomial.C c : MvPolynomial V k) •
          Ideal.Quotient.mk (MvPolynomial.idealOfVars V k) 1 =
        Ideal.Quotient.mk (MvPolynomial.idealOfVars V k) (MvPolynomial.C c) := by
      change Ideal.Quotient.mk (MvPolynomial.idealOfVars V k) (MvPolynomial.C c) *
        Ideal.Quotient.mk (MvPolynomial.idealOfVars V k) 1 = _
      rw [← map_mul, mul_one]
    rw [hsm, mvPolynomialResidueAlgEquiv_mk, MvPolynomial.constantCoeff_C]
  map_add' f g := by
    change mvPolynomialResidueAlgEquiv V k
        (mvPolyResidueLinearEquiv V k (f.hom (Ideal.Quotient.mk I 1)) +
          mvPolyResidueLinearEquiv V k (g.hom (Ideal.Quotient.mk I 1))) = _
    rw [map_add]
  map_smul' r f := by
    change mvPolynomialResidueAlgEquiv V k
      ((MvPolynomial.C r : MvPolynomial V k) •
        mvPolyResidueLinearEquiv V k (f.hom (Ideal.Quotient.mk I 1))) =
      r * mvPolynomialResidueAlgEquiv V k
        (mvPolyResidueLinearEquiv V k (f.hom (Ideal.Quotient.mk I 1)))
    have hsm : (MvPolynomial.C r : MvPolynomial V k) •
          mvPolyResidueLinearEquiv V k (f.hom (Ideal.Quotient.mk I 1)) =
        algebraMap k (MvPolynomial V k ⧸ MvPolynomial.idealOfVars V k) r *
          mvPolyResidueLinearEquiv V k (f.hom (Ideal.Quotient.mk I 1)) := rfl
    rw [hsm, map_mul]
    congr 1
    exact (mvPolynomialResidueAlgEquiv V k).commutes r

/-- Evaluating `mvPolyQuotientHomResidueEquiv` applies `mvPolynomialResidueAlgEquiv` at `1 + I`. -/
@[simp]
theorem mvPolyQuotientHomResidueEquiv_apply {I : Ideal (MvPolynomial V k)}
    (hI : I ≤ MvPolynomial.idealOfVars V k)
    (f : mvPolyQuotientModule I ⟶ mvPolyResidueModule V k) :
    mvPolyQuotientHomResidueEquiv hI f =
      mvPolynomialResidueAlgEquiv V k (f.hom (Ideal.Quotient.mk I 1)) := rfl

/-- Evaluating `(mvPolyQuotientHomResidueEquiv hI).symm c` at `1 + I` yields `C c` modulo
`idealOfVars V k`. -/
@[simp]
theorem mvPolyQuotientHomResidueEquiv_symm_apply {I : Ideal (MvPolynomial V k)}
    (hI : I ≤ MvPolynomial.idealOfVars V k) (c : k) :
    mvPolyResidueLinearEquiv V k
        (((mvPolyQuotientHomResidueEquiv hI).symm c).hom 1) =
      Ideal.Quotient.mk (MvPolynomial.idealOfVars V k) (MvPolynomial.C c) := by
  change (MvPolynomial.C c : MvPolynomial V k) •
      Ideal.Quotient.mk (MvPolynomial.idealOfVars V k) 1 = _
  change Ideal.Quotient.mk (MvPolynomial.idealOfVars V k) (MvPolynomial.C c) *
    Ideal.Quotient.mk (MvPolynomial.idealOfVars V k) 1 = _
  rw [← map_mul, mul_one]

/-- The `0`-th total Betti number of `mvPolyQuotientModule I` is `1` whenever
`I ≤ MvPolynomial.idealOfVars V k`. -/
theorem mvPolyTotalBetti_quotient_zero_of_le_idealOfVars {I : Ideal (MvPolynomial V k)}
    (hI : I ≤ MvPolynomial.idealOfVars V k) :
    mvPolyTotalBetti (mvPolyQuotientModule I) 0 = 1 := by
  rw [mvPolyTotalBetti_def, (Ext.linearEquiv₀ (R := k)).finrank_eq,
    (mvPolyQuotientHomResidueEquiv hI).finrank_eq, Module.finrank_self]

/-- The `0`-th total Betti number of `mvPolyQuotientModule I` vanishes when
`¬ (I ≤ MvPolynomial.idealOfVars V k)`. -/
theorem mvPolyTotalBetti_quotient_zero_of_not_le_idealOfVars {I : Ideal (MvPolynomial V k)}
    (hI : ¬ I ≤ MvPolynomial.idealOfVars V k) :
    mvPolyTotalBetti (mvPolyQuotientModule I) 0 = 0 := by
  have hsub : Subsingleton (mvPolyQuotientModule I ⟶ mvPolyResidueModule V k) := by
    refine subsingleton_of_forall_eq 0 fun f ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hnot : ∃ b ∈ I, MvPolynomial.constantCoeff b ≠ 0 := by
      by_contra hnone
      push Not at hnone
      refine hI fun b hb ↦ ?_
      rw [← MvPolynomial.ker_constantCoeff, RingHom.mem_ker]
      exact hnone b hb
    obtain ⟨b, hbI, hb0⟩ := hnot
    have hbm : b • mvPolyResidueLinearEquiv V k (f.hom (Ideal.Quotient.mk I 1)) = 0 := by
      rw [← map_smul, ← map_smul]
      have hb1 : b • Ideal.Quotient.mk I 1 = (0 : MvPolynomial V k ⧸ I) := by
        change Ideal.Quotient.mk I b * Ideal.Quotient.mk I 1 = 0
        rw [← map_mul, mul_one, Ideal.Quotient.eq_zero_iff_mem]
        exact hbI
      rw [hb1, map_zero, map_zero]
    have hmul := congrArg (mvPolynomialResidueAlgEquiv V k) hbm
    have hsm : b • mvPolyResidueLinearEquiv V k (f.hom (Ideal.Quotient.mk I 1)) =
        Ideal.Quotient.mk (MvPolynomial.idealOfVars V k) b *
          mvPolyResidueLinearEquiv V k (f.hom (Ideal.Quotient.mk I 1)) := rfl
    rw [hsm, map_mul, mvPolynomialResidueAlgEquiv_mk, map_zero, mul_eq_zero] at hmul
    have hf1 : mvPolyResidueLinearEquiv V k (f.hom (Ideal.Quotient.mk I 1)) = 0 :=
      (mvPolynomialResidueAlgEquiv V k).injective
        ((hmul.resolve_left hb0).trans (map_zero _).symm)
    have hf1' : f.hom (Ideal.Quotient.mk I 1) = 0 :=
      (mvPolyResidueLinearEquiv V k).injective (hf1.trans (map_zero _).symm)
    have ha1 : Ideal.Quotient.mk I a = a • Ideal.Quotient.mk I 1 := by
      change Ideal.Quotient.mk I a = Ideal.Quotient.mk I a * Ideal.Quotient.mk I 1
      rw [← map_mul, mul_one]
    rw [ha1, map_smul, hf1', smul_zero, ModuleCat.hom_zero, LinearMap.zero_apply]
  have hsubExt : Subsingleton (Ext.{max uV uk} (mvPolyQuotientModule I)
      (mvPolyResidueModule V k) 0) :=
    (Ext.linearEquiv₀ (R := k) (X := mvPolyQuotientModule I)
      (Y := mvPolyResidueModule V k)).toEquiv.subsingleton
  rw [mvPolyTotalBetti_def]
  exact Module.finrank_zero_of_subsingleton

private theorem ideal_map_renameEquiv_idealOfVars (e : V ≃ W) :
    Ideal.map (MvPolynomial.renameEquiv k e).toRingEquiv.toRingHom
        (MvPolynomial.idealOfVars V k) =
      MvPolynomial.idealOfVars W k := by
  rw [MvPolynomial.idealOfVars, Ideal.map_span, ← Set.range_comp]
  have hr : (MvPolynomial.renameEquiv k e).toRingEquiv.toRingHom ∘
      (MvPolynomial.X : V → MvPolynomial V k) = MvPolynomial.X ∘ e := by
    ext v
    simp [MvPolynomial.renameEquiv_apply]
  rw [hr, Set.range_comp, e.range_eq_univ, Set.image_univ, MvPolynomial.idealOfVars]

/-- Variable reindexing `e : V ≃ W` preserves ungraded total Betti numbers of quotients. -/
theorem mvPolyTotalBetti_quotient_renameEquiv (e : V ≃ W) (I : Ideal (MvPolynomial V k))
    (i : ℕ) :
    mvPolyTotalBetti (mvPolyQuotientModule (Ideal.map (MvPolynomial.rename e).toRingHom I)) i =
      mvPolyTotalBetti (mvPolyQuotientModule I) i := by
  let U₁ := ModuleCat.uliftFunctor.{uW, max uV uk} (MvPolynomial V k)
  let U₂ := ModuleCat.uliftFunctor.{uV, max uW uk} (MvPolynomial W k)
  let _ : U₁.Linear k := ⟨fun f c ↦ by apply ModuleCat.hom_ext; ext x; rfl⟩
  let _ : U₂.Linear k := ⟨fun f c ↦ by apply ModuleCat.hom_ext; ext x; rfl⟩
  have hU₁ : Ext.{max uV uk} (mvPolyQuotientModule I) (mvPolyResidueModule V k) i ≃ₗ[k]
      Ext.{max (max uV uk) uW} (U₁.obj (mvPolyQuotientModule I))
        (U₁.obj (mvPolyResidueModule V k)) i :=
    LinearEquiv.ofBijective (U₁.mapExtLinearMap k _ _ i)
      (U₁.mapExt_bijective_of_preservesProjectiveObjects _ _ i)
  have hU₂ : Ext.{max uW uk}
      (mvPolyQuotientModule (Ideal.map (MvPolynomial.rename e).toRingHom I))
      (mvPolyResidueModule W k) i ≃ₗ[k]
      Ext.{max (max uW uk) uV}
        (U₂.obj (mvPolyQuotientModule (Ideal.map (MvPolynomial.rename e).toRingHom I)))
        (U₂.obj (mvPolyResidueModule W k)) i :=
    LinearEquiv.ofBijective (U₂.mapExtLinearMap k _ _ i)
      (U₂.mapExt_bijective_of_preservesProjectiveObjects _ _ i)
  let re : MvPolynomial V k ≃ₐ[k] MvPolynomial W k := MvPolynomial.renameEquiv k e
  let J : Ideal (MvPolynomial W k) := Ideal.map (MvPolynomial.rename e).toRingHom I
  let Eqv : ModuleCat.{max (max uV uk) uW} (MvPolynomial W k) ≌
      ModuleCat.{max (max uV uk) uW} (MvPolynomial V k) :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv re.toRingEquiv
  have hEqv := extLinearEquivOfEquivalence k Eqv
    (U₂.obj (mvPolyQuotientModule J)) (U₂.obj (mvPolyResidueModule W k)) i
  let qEquiv : (MvPolynomial V k ⧸ I) ≃+* (MvPolynomial W k ⧸ J) :=
    Ideal.quotientEquiv I J re.toRingEquiv rfl
  let isoQ : Eqv.functor.obj (U₂.obj (mvPolyQuotientModule J)) ≅
      U₁.obj (mvPolyQuotientModule I) :=
    ({ toFun := fun x ↦ ULift.up (qEquiv.symm x.down)
       invFun := fun y ↦ ULift.up (qEquiv y.down)
       left_inv := fun x ↦ ULift.ext (qEquiv.apply_symm_apply x.down)
       right_inv := fun y ↦ ULift.ext (qEquiv.symm_apply_apply y.down)
       map_add' := fun x₁ x₂ ↦ ULift.ext (qEquiv.symm.map_add x₁.down x₂.down)
       map_smul' := fun a x ↦ by
         apply congrArg ULift.up
         change qEquiv.symm (re a • x.down) = a • qEquiv.symm x.down
         obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective x.down
         rw [← hb]
         change qEquiv.symm (Ideal.Quotient.mk J (re a) * Ideal.Quotient.mk J b) =
           Ideal.Quotient.mk I a * qEquiv.symm (Ideal.Quotient.mk J b)
         rw [map_mul]
         congr 1
         apply qEquiv.injective
         rw [qEquiv.apply_symm_apply]
         rfl } : Eqv.functor.obj (U₂.obj (mvPolyQuotientModule J)) ≃ₗ[MvPolynomial V k]
        U₁.obj (mvPolyQuotientModule I)).toModuleIso
  let rEquiv : (MvPolynomial V k ⧸ MvPolynomial.idealOfVars V k) ≃+*
      (MvPolynomial W k ⧸ MvPolynomial.idealOfVars W k) :=
    Ideal.quotientEquiv (MvPolynomial.idealOfVars V k) (MvPolynomial.idealOfVars W k)
      re.toRingEquiv (ideal_map_renameEquiv_idealOfVars e).symm
  let isoR : Eqv.functor.obj (U₂.obj (mvPolyResidueModule W k)) ≅
      U₁.obj (mvPolyResidueModule V k) :=
    ({ toFun := fun x ↦ ULift.up (rEquiv.symm (mvPolyResidueLinearEquiv W k x.down))
       invFun := fun y ↦ ULift.up
         ((mvPolyResidueLinearEquiv W k).symm (rEquiv (mvPolyResidueLinearEquiv V k y.down)))
       left_inv := fun x ↦ ULift.ext (by
         change (mvPolyResidueLinearEquiv W k).symm
           (rEquiv (rEquiv.symm (mvPolyResidueLinearEquiv W k x.down))) = _
         rw [rEquiv.apply_symm_apply]; rfl)
       right_inv := fun y ↦ ULift.ext (by
         change rEquiv.symm (rEquiv (mvPolyResidueLinearEquiv V k y.down)) = _
         rw [rEquiv.symm_apply_apply]; rfl)
       map_add' := fun x₁ x₂ ↦ ULift.ext (by
         change rEquiv.symm (mvPolyResidueLinearEquiv W k x₁.down +
             mvPolyResidueLinearEquiv W k x₂.down) =
           rEquiv.symm (mvPolyResidueLinearEquiv W k x₁.down) +
             rEquiv.symm (mvPolyResidueLinearEquiv W k x₂.down)
         exact rEquiv.symm.map_add _ _)
       map_smul' := fun a x ↦ by
         apply congrArg ULift.up
         change rEquiv.symm (re a • mvPolyResidueLinearEquiv W k x.down) =
           a • rEquiv.symm (mvPolyResidueLinearEquiv W k x.down)
         obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (mvPolyResidueLinearEquiv W k x.down)
         rw [← hb]
         change rEquiv.symm (Ideal.Quotient.mk _ (re a) * Ideal.Quotient.mk _ b) =
           Ideal.Quotient.mk _ a * rEquiv.symm (Ideal.Quotient.mk _ b)
         rw [map_mul]
         congr 1
         apply rEquiv.injective
         rw [rEquiv.apply_symm_apply]
         rfl } : Eqv.functor.obj (U₂.obj (mvPolyResidueModule W k)) ≃ₗ[MvPolynomial V k]
        U₁.obj (mvPolyResidueModule V k)).toModuleIso
  have hIso := extLinearEquivOfIso k isoQ isoR i
  rw [mvPolyTotalBetti_def, mvPolyTotalBetti_def, hU₂.finrank_eq, hEqv.finrank_eq, hIso.finrank_eq,
    ← hU₁.finrank_eq]

end BettiDef

end UngradedTotalBetti

/-! ### 2. Projective resolution Betti bounds in linear abelian categories -/

section ProjectiveResolutionBounds

universe w v u uk

variable {C : Type u} [Category.{v} C] [Abelian C] (k : Type uk) [Field k] [Linear k C]
  [HasExt.{w} C] {X Y : C}

private noncomputable def cocycleToExt (R : ProjectiveResolution X) (m : ℕ) :
    LinearMap.ker (Linear.leftComp k Y (R.complex.d (m + 2) (m + 1))) →ₗ[k]
      Ext.{w} X Y (m + 1) where
  toFun f := R.extMk f.val (m + 2) rfl f.property
  map_add' f g := (R.add_extMk f.val g.val (m + 2) rfl f.property g.property).symm
  map_smul' c f := (R.smul_extMk c f.val (m + 2) rfl f.property).symm

private theorem cocycleToExt_surjective (R : ProjectiveResolution X) (m : ℕ) :
    Function.Surjective (cocycleToExt k (Y := Y) R m) := fun α ↦ by
  obtain ⟨f, hf, rfl⟩ := R.extMk_surjective α (m + 2) rfl
  exact ⟨⟨f, hf⟩, rfl⟩

/-- In any `k`-linear abelian category, `dim_k Extⁿ(X, Y) ≤ dim_k Hom(Rₙ, Y)` for every
projective resolution `R` of `X` and every `n : ℕ` (assuming the `Hom` space is
finite-dimensional). -/
theorem finrank_ext_le_finrank_hom (R : ProjectiveResolution X) (n : ℕ)
    [FiniteDimensional k (R.complex.X n ⟶ Y)] :
    Module.finrank k (Ext.{w} X Y n) ≤ Module.finrank k (R.complex.X n ⟶ Y) := by
  cases n with
  | zero =>
      have hinj : Function.Injective (Linear.leftComp k Y (R.π.f 0)) := fun f g hfg ↦
        (cancel_epi (R.π.f 0)).mp hfg
      rw [(Ext.linearEquiv₀ (R := k)).finrank_eq]
      exact LinearMap.finrank_le_finrank_of_injective hinj
  | succ m =>
      exact (LinearMap.finrank_le_finrank_of_surjective (cocycleToExt_surjective k R m)).trans
        (Submodule.finrank_le _)

private theorem finrank_submodule_lt_of_lt_top {E : Type*} [AddCommGroup E] [Module k E]
    [FiniteDimensional k E] {S : Submodule k E} (hS : S < ⊤) :
    Module.finrank k S < Module.finrank k E := by
  have : Nontrivial (E ⧸ S) := Submodule.Quotient.nontrivial_iff.mpr hS.ne
  have hpos : 0 < Module.finrank k (E ⧸ S) := Module.finrank_pos
  have hsum := S.finrank_quotient_add_finrank
  omega

/-- Strict Betti drop: if `∃ f : Rₙ ⟶ Y` with `R.d (n + 1) n ≫ f ≠ 0`, then
`dim_k Extⁿ(X, Y) < dim_k Hom(Rₙ, Y)`. -/
theorem finrank_ext_lt_finrank_hom_of_differential_comp_ne_zero (R : ProjectiveResolution X)
    (n : ℕ) [FiniteDimensional k (R.complex.X n ⟶ Y)]
    (hne : ∃ f : R.complex.X n ⟶ Y, R.complex.d (n + 1) n ≫ f ≠ 0) :
    Module.finrank k (Ext.{w} X Y n) < Module.finrank k (R.complex.X n ⟶ Y) := by
  let Z : Submodule k (R.complex.X n ⟶ Y) :=
    LinearMap.ker (Linear.leftComp k Y (R.complex.d (n + 1) n))
  have hZlt : Z < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    obtain ⟨f, hf⟩ := hne
    exact hf (htop ▸ Submodule.mem_top : f ∈ Z)
  have hZdim : Module.finrank k Z < Module.finrank k (R.complex.X n ⟶ Y) :=
    finrank_submodule_lt_of_lt_top k hZlt
  cases n with
  | zero =>
      let ι : (X ⟶ Y) →ₗ[k] Z :=
        { toFun := fun g ↦ ⟨R.π.f 0 ≫ g, by
            let g' : ((ChainComplex.single₀ C).obj X).X 0 ⟶ Y := g
            change R.complex.d 1 0 ≫ R.π.f 0 ≫ g' = 0
            rw [← Category.assoc, R.complex_d_comp_π_f_zero, Limits.zero_comp]⟩
          map_add' := fun _ _ ↦ Subtype.ext (Preadditive.comp_add _ _ _ _ _ _)
          map_smul' := fun c g ↦
            Subtype.ext (Linear.comp_smul (R.complex.X 0) X Y (R.π.f 0) c g) }
      have hinj : Function.Injective ι := fun g₁ g₂ hg ↦
        (cancel_epi (R.π.f 0)).mp (congrArg Subtype.val hg)
      rw [(Ext.linearEquiv₀ (R := k)).finrank_eq]
      exact (LinearMap.finrank_le_finrank_of_injective hinj).trans_lt hZdim
  | succ m =>
      exact (LinearMap.finrank_le_finrank_of_surjective
        (cocycleToExt_surjective k R m)).trans_lt hZdim

/-- Strict Betti drop in degree `n + 1` from a nonzero coboundary `R.d (n + 1) n ≫ g ≠ 0`. -/
theorem finrank_ext_succ_lt_finrank_hom_of_differential_comp_ne_zero (R : ProjectiveResolution X)
    (n : ℕ) [FiniteDimensional k (R.complex.X (n + 1) ⟶ Y)]
    (hne : ∃ g : R.complex.X n ⟶ Y, R.complex.d (n + 1) n ≫ g ≠ 0) :
    Module.finrank k (Ext.{w} X Y (n + 1)) < Module.finrank k (R.complex.X (n + 1) ⟶ Y) := by
  let q := cocycleToExt k (Y := Y) R n
  obtain ⟨g, hg⟩ := hne
  let dg : LinearMap.ker (Linear.leftComp k Y (R.complex.d (n + 2) (n + 1))) :=
    ⟨R.complex.d (n + 1) n ≫ g, by
      change R.complex.d (n + 2) (n + 1) ≫ (R.complex.d (n + 1) n ≫ g) = 0
      rw [← Category.assoc, R.complex.d_comp_d, Limits.zero_comp]⟩
  have hdg0 : dg ≠ 0 := fun h0 ↦ hg (congrArg Subtype.val h0)
  have hker : q dg = 0 := (R.extMk_eq_zero_iff dg.val (n + 2) rfl dg.property n rfl).mpr ⟨g, rfl⟩
  have hker_ne : LinearMap.ker q ≠ ⊥ := fun hbot ↦ hdg0 <| by
    rw [← Submodule.mem_bot k, ← hbot, LinearMap.mem_ker]; exact hker
  have hker_pos : 0 < Module.finrank k (LinearMap.ker q) :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hker_ne)
  have hrank := q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (cocycleToExt_surjective k R n), finrank_top] at hrank
  have hZ : Module.finrank k (LinearMap.ker (Linear.leftComp k Y (R.complex.d (n + 2) (n + 1)))) ≤
      Module.finrank k (R.complex.X (n + 1) ⟶ Y) := Submodule.finrank_le _
  omega

/-- Degree-`0` equality: if `R.d 1 0` vanishes on `Hom(-, Y)`, then
`dim_k Ext⁰(X, Y) = dim_k Hom(R₀, Y)`. -/
theorem finrank_ext_eq_finrank_hom_zero_of_differential_comp_eq_zero
    (R : ProjectiveResolution X)
    (h : ∀ f : R.complex.X 0 ⟶ Y, R.complex.d 1 0 ≫ f = 0) :
    Module.finrank k (Ext.{w} X Y 0) = Module.finrank k (R.complex.X 0 ⟶ Y) := by
  have hbij : Function.Bijective (Linear.leftComp k Y (R.π.f 0)) := by
    refine ⟨fun g₁ g₂ hg ↦ (cancel_epi (R.π.f 0)).mp hg, fun f ↦ ?_⟩
    let cf : Limits.CokernelCofork (R.complex.d 1 0) := Limits.CokernelCofork.ofπ f (h f)
    refine ⟨R.isColimitCokernelCofork.desc cf, ?_⟩
    exact R.isColimitCokernelCofork.fac cf Limits.WalkingParallelPair.one
  exact (Ext.linearEquiv₀ (R := k)).finrank_eq.trans
    (LinearEquiv.ofBijective (Linear.leftComp k Y (R.π.f 0)) hbij).finrank_eq

/-- Positive-degree equality: if both differentials adjacent to degree `n + 1` vanish on
`Hom(-, Y)`, then `dim_k Extⁿ⁺¹(X, Y) = dim_k Hom(Rₙ₊₁, Y)`. -/
theorem finrank_ext_eq_finrank_hom_succ_of_differential_comp_eq_zero
    (R : ProjectiveResolution X) (n : ℕ)
    (h₁ : ∀ f : R.complex.X (n + 1) ⟶ Y, R.complex.d (n + 2) (n + 1) ≫ f = 0)
    (h₂ : ∀ g : R.complex.X n ⟶ Y, R.complex.d (n + 1) n ≫ g = 0) :
    Module.finrank k (Ext.{w} X Y (n + 1)) = Module.finrank k (R.complex.X (n + 1) ⟶ Y) :=
  (R.extLinearEquiv (k := k) n h₁ h₂).symm.finrank_eq

end ProjectiveResolutionBounds

/-! ### 3. Free polynomial modules, Hom dimension, and constant-coefficient criteria -/

section FreePolynomialModules

universe uV uk

section FreeDef

variable (V : Type uV) (k : Type uk) [CommRing k]

/-- Free `MvPolynomial V k`-module on a `Type 0` index set `ι` as an object of
`ModuleCat.{max uV uk} (MvPolynomial V k)`. -/
noncomputable abbrev mvPolyFreeModule (ι : Type 0) :
    ModuleCat.{max uV uk} (MvPolynomial V k) :=
  ModuleCat.of (MvPolynomial V k) (DirectSum ι fun _ ↦ MvPolynomial V k)

/-- Definitional formula for `TauCeti.mvPolyFreeModule`. -/
theorem mvPolyFreeModule_def (ι : Type 0) :
    mvPolyFreeModule V k ι =
      ModuleCat.of (MvPolynomial V k) (DirectSum ι fun _ ↦ MvPolynomial V k) := rfl

/-- The `i`-th canonical basis generator of `mvPolyFreeModule V k ι`. -/
noncomputable def mvPolyFreeGenerator {ι : Type 0} (i : ι) : mvPolyFreeModule V k ι := by
  classical
  exact DirectSum.lof (MvPolynomial V k) ι (fun _ ↦ MvPolynomial V k) i 1

/-- The generator `mvPolyFreeGenerator V k i` agrees with `DirectSum.lof` for any `[DecidableEq]`
instance. -/
@[simp]
theorem mvPolyFreeGenerator_eq_lof {ι : Type 0} [DecidableEq ι] (i : ι) :
    mvPolyFreeGenerator V k i =
      DirectSum.lof (MvPolynomial V k) ι (fun _ ↦ MvPolynomial V k) i 1 := by
  classical
  cases Subsingleton.elim ‹DecidableEq ι› (Classical.decEq ι)
  rfl

end FreeDef

section FreeHomResidue

variable (V : Type uV) (k : Type uk) [Field k] (ι : Type 0)

/-- `k`-linear equivalence `(mvPolyFreeModule V k ι ⟶ mvPolyResidueModule V k) ≃ₗ[k] (ι → k)`
evaluating a morphism on each basis generator and applying `mvPolynomialResidueAlgEquiv`. -/
noncomputable def freeHomResidueEquiv :
    (mvPolyFreeModule V k ι ⟶ mvPolyResidueModule V k) ≃ₗ[k] (ι → k) where
  toFun f i :=
    mvPolynomialResidueAlgEquiv V k
      (mvPolyResidueLinearEquiv V k (f.hom (mvPolyFreeGenerator V k i)))
  invFun c := by
    classical
    exact ModuleCat.ofHom
      (DirectSum.toModule (MvPolynomial V k) ι
        (MvPolynomial V k ⧸ MvPolynomial.idealOfVars V k) fun i ↦
        LinearMap.toSpanSingleton (MvPolynomial V k)
          (MvPolynomial V k ⧸ MvPolynomial.idealOfVars V k)
          ((mvPolynomialResidueAlgEquiv V k).symm (c i)))
  left_inv f := by
    classical
    apply ModuleCat.hom_ext
    apply DirectSum.linearMap_ext (MvPolynomial V k)
    intro i
    apply LinearMap.ext_ring
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    change (ModuleCat.ofHom (DirectSum.toModule (MvPolynomial V k) ι
        (MvPolynomial V k ⧸ MvPolynomial.idealOfVars V k) fun j ↦
        LinearMap.toSpanSingleton (MvPolynomial V k)
          (MvPolynomial V k ⧸ MvPolynomial.idealOfVars V k)
          ((mvPolynomialResidueAlgEquiv V k).symm
            (mvPolynomialResidueAlgEquiv V k
              (mvPolyResidueLinearEquiv V k (f.hom (mvPolyFreeGenerator V k j))))))).hom
        (DirectSum.lof (MvPolynomial V k) ι (fun _ ↦ MvPolynomial V k) i 1) =
      f.hom (DirectSum.lof (MvPolynomial V k) ι (fun _ ↦ MvPolynomial V k) i 1)
    rw [ModuleCat.hom_ofHom, DirectSum.toModule_lof, LinearMap.toSpanSingleton_apply, one_smul]
    apply (mvPolyResidueLinearEquiv V k).injective
    change (mvPolynomialResidueAlgEquiv V k).symm
        (mvPolynomialResidueAlgEquiv V k
          (mvPolyResidueLinearEquiv V k (f.hom (mvPolyFreeGenerator V k i)))) =
      mvPolyResidueLinearEquiv V k
        (f.hom (DirectSum.lof (MvPolynomial V k) ι (fun _ ↦ MvPolynomial V k) i 1))
    rw [(mvPolynomialResidueAlgEquiv V k).symm_apply_apply]
    exact congrArg (fun x ↦ mvPolyResidueLinearEquiv V k (f.hom x))
      (mvPolyFreeGenerator_eq_lof V k i).symm
  right_inv c := by
    classical
    ext i
    change mvPolynomialResidueAlgEquiv V k ((ModuleCat.ofHom
      (DirectSum.toModule (MvPolynomial V k) ι
        (MvPolynomial V k ⧸ MvPolynomial.idealOfVars V k) fun j ↦
        LinearMap.toSpanSingleton (MvPolynomial V k)
          (MvPolynomial V k ⧸ MvPolynomial.idealOfVars V k)
          ((mvPolynomialResidueAlgEquiv V k).symm (c j)))).hom
      (mvPolyFreeGenerator V k i)) = c i
    rw [ModuleCat.hom_ofHom, mvPolyFreeGenerator_eq_lof V k i, DirectSum.toModule_lof,
      LinearMap.toSpanSingleton_apply, one_smul,
      (mvPolynomialResidueAlgEquiv V k).apply_symm_apply]
  map_add' f g := by
    ext i
    change mvPolynomialResidueAlgEquiv V k
      (mvPolyResidueLinearEquiv V k (f.hom (mvPolyFreeGenerator V k i)) +
        mvPolyResidueLinearEquiv V k (g.hom (mvPolyFreeGenerator V k i))) = _
    rw [map_add]
    rfl
  map_smul' r f := by
    ext i
    change mvPolynomialResidueAlgEquiv V k
      ((MvPolynomial.C r : MvPolynomial V k) •
        mvPolyResidueLinearEquiv V k (f.hom (mvPolyFreeGenerator V k i))) =
      r * mvPolynomialResidueAlgEquiv V k
        (mvPolyResidueLinearEquiv V k (f.hom (mvPolyFreeGenerator V k i)))
    have hsm : (MvPolynomial.C r : MvPolynomial V k) •
          mvPolyResidueLinearEquiv V k (f.hom (mvPolyFreeGenerator V k i)) =
        algebraMap k (MvPolynomial V k ⧸ MvPolynomial.idealOfVars V k) r *
          mvPolyResidueLinearEquiv V k (f.hom (mvPolyFreeGenerator V k i)) := rfl
    rw [hsm, map_mul]
    congr 1
    exact (mvPolynomialResidueAlgEquiv V k).commutes r

/-- Evaluating `freeHomResidueEquiv V k ι f` at `i` applies `mvPolynomialResidueAlgEquiv` at
`mvPolyFreeGenerator V k i`. -/
@[simp]
theorem freeHomResidueEquiv_apply (f : mvPolyFreeModule V k ι ⟶ mvPolyResidueModule V k)
    (i : ι) :
    freeHomResidueEquiv V k ι f i =
      mvPolynomialResidueAlgEquiv V k (f.hom (mvPolyFreeGenerator V k i)) := rfl

/-- The inverse of `freeHomResidueEquiv V k ι` sends `c : ι → k` to the morphism taking
`mvPolyFreeGenerator V k i` to `(mvPolynomialResidueAlgEquiv V k).symm (c i)`. -/
@[simp]
theorem freeHomResidueEquiv_symm_apply_generator (c : ι → k) (i : ι) :
    ((freeHomResidueEquiv V k ι).symm c).hom (mvPolyFreeGenerator V k i) =
      (mvPolyResidueLinearEquiv V k).symm ((mvPolynomialResidueAlgEquiv V k).symm (c i)) := by
  classical
  apply (mvPolyResidueLinearEquiv V k).injective
  change (ModuleCat.ofHom (DirectSum.toModule (MvPolynomial V k) ι
      (MvPolynomial V k ⧸ MvPolynomial.idealOfVars V k) fun j ↦
      LinearMap.toSpanSingleton (MvPolynomial V k)
        (MvPolynomial V k ⧸ MvPolynomial.idealOfVars V k)
        ((mvPolynomialResidueAlgEquiv V k).symm (c j)))).hom
      (mvPolyFreeGenerator V k i) =
    (mvPolynomialResidueAlgEquiv V k).symm (c i)
  rw [ModuleCat.hom_ofHom, mvPolyFreeGenerator_eq_lof V k i, DirectSum.toModule_lof,
    LinearMap.toSpanSingleton_apply, one_smul]

/-- For finite `ι`, `mvPolyFreeModule V k ι ⟶ mvPolyResidueModule V k` is finite-dimensional over
`k`. -/
instance instFiniteFreeHomResidue [Finite ι] :
    Module.Finite k (mvPolyFreeModule V k ι ⟶ mvPolyResidueModule V k) :=
  Module.Finite.equiv (freeHomResidueEquiv V k ι).symm

/-- For `[Fintype ι]`, `dim_k Hom(mvPolyFreeModule V k ι, mvPolyResidueModule V k) = card ι`. -/
theorem finrank_freeHomResidue_eq_card [Fintype ι] :
    Module.finrank k (mvPolyFreeModule V k ι ⟶ mvPolyResidueModule V k) = Fintype.card ι :=
  (freeHomResidueEquiv V k ι).finrank_eq.trans (Module.finrank_fintype_fun_eq_card k)

end FreeHomResidue

section DifferentialCriteria

variable {V : Type uV} {k : Type uk} [CommRing k] {ι₁ ι₂ : Type 0} [DecidableEq ι₁]

/-- A morphism `φ : mvPolyFreeModule V k ι₁ ⟶ mvPolyFreeModule V k ι₂` vanishes after
postcomposition with every `f : mvPolyFreeModule V k ι₂ ⟶ mvPolyResidueModule V k` iff all
matrix entries `(φ.hom (DirectSum.lof _ _ _ j 1)) i` have zero constant coefficient. -/
theorem forall_comp_freeHomResidue_eq_zero_iff
    (φ : mvPolyFreeModule V k ι₁ ⟶ mvPolyFreeModule V k ι₂) :
    (∀ j i, MvPolynomial.constantCoeff
        ((φ.hom (DirectSum.lof (MvPolynomial V k) ι₁ (fun _ ↦ MvPolynomial V k) j 1)) i) = 0) ↔
      (∀ f : mvPolyFreeModule V k ι₂ ⟶ mvPolyResidueModule V k, φ ≫ f = 0) := by
  classical
  constructor
  · intro hcc f
    apply ModuleCat.hom_ext
    apply DirectSum.linearMap_ext (MvPolynomial V k)
    intro j
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, ModuleCat.hom_comp, ModuleCat.hom_zero,
      LinearMap.zero_apply]
    set y : DirectSum ι₂ (fun _ ↦ MvPolynomial V k) :=
      φ.hom (DirectSum.lof (MvPolynomial V k) ι₁ (fun _ ↦ MvPolynomial V k) j 1)
    have hy : y = ∑ i ∈ y.support,
        DirectSum.lof (MvPolynomial V k) ι₂ (fun _ ↦ MvPolynomial V k) i (y i) :=
      (DFinsupp.sum_single (f := y)).symm
    have hsmul : ∀ (a : MvPolynomial V k)
        (z : MvPolynomial V k ⧸ MvPolynomial.idealOfVars V k),
        mvPolynomialResidueAlgEquiv V k (a • z) =
          MvPolynomial.constantCoeff a * mvPolynomialResidueAlgEquiv V k z := by
      intro a z
      change mvPolynomialResidueAlgEquiv V k
        (Ideal.Quotient.mk (MvPolynomial.idealOfVars V k) a * z) = _
      rw [map_mul, mvPolynomialResidueAlgEquiv_mk]
    apply (mvPolyResidueLinearEquiv V k).injective
    apply (mvPolynomialResidueAlgEquiv V k).injective
    rw [map_zero, map_zero, hy, map_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hlof : DirectSum.lof (MvPolynomial V k) ι₂ (fun _ ↦ MvPolynomial V k) i (y i) =
        y i • DirectSum.lof (MvPolynomial V k) ι₂ (fun _ ↦ MvPolynomial V k) i 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [hlof, map_smul, map_smul, hsmul, hcc j i, zero_mul]
  · intro hcomp j i
    let f : mvPolyFreeModule V k ι₂ ⟶ mvPolyResidueModule V k :=
      ModuleCat.ofHom ((mvPolyResidueLinearEquiv V k).symm.toLinearMap.comp
        ((MvPolynomial.idealOfVars V k).mkQ.comp
          (DirectSum.component (MvPolynomial V k) ι₂ (fun _ ↦ MvPolynomial V k) i)))
    have h0 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hcomp f))
      (DirectSum.lof (MvPolynomial V k) ι₁ (fun _ ↦ MvPolynomial V k) j 1)
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at h0
    have hmk : Ideal.Quotient.mk (MvPolynomial.idealOfVars V k)
        ((φ.hom (DirectSum.lof (MvPolynomial V k) ι₁ (fun _ ↦ MvPolynomial V k) j 1)) i) = 0 :=
      (mvPolyResidueLinearEquiv V k).injective
        ((congrArg (mvPolyResidueLinearEquiv V k) h0).trans (map_zero _))
    rw [← mvPolynomialResidueAlgEquiv_mk (V := V) (k := k), hmk, map_zero]

/-- Negation equivalence to `TauCeti.forall_comp_freeHomResidue_eq_zero_iff`: some matrix entry
has nonzero constant coefficient iff some morphism to the residue field witnesses `φ ≫ f ≠ 0`. -/
theorem exists_comp_freeHomResidue_ne_zero_iff
    (φ : mvPolyFreeModule V k ι₁ ⟶ mvPolyFreeModule V k ι₂) :
    (∃ j i, MvPolynomial.constantCoeff
        ((φ.hom (DirectSum.lof (MvPolynomial V k) ι₁ (fun _ ↦ MvPolynomial V k) j 1)) i) ≠ 0) ↔
      (∃ f : mvPolyFreeModule V k ι₂ ⟶ mvPolyResidueModule V k, φ ≫ f ≠ 0) := by
  simpa only [not_forall] using not_iff_not.mpr (forall_comp_freeHomResidue_eq_zero_iff φ)

end DifferentialCriteria

end FreePolynomialModules

/-! ### 4. Graded total Betti numbers and graded-ungraded comparison -/

section GradedTotalBetti

universe u

section GradedDef

variable {V k : Type u} [Field k] [Finite V]

attribute [local instance] mvPolynomialGradedAlgebra

/-- The `i`-th graded total Betti number `∑ j, polyBetti M i j` of a finitely generated graded
`MvPolynomial V k`-module `M`, summed over the finite internal support in degree `i`. -/
noncomputable def polyTotalBetti (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M] (i : ℕ) : ℕ :=
  ∑ j ∈ ((GradedModuleCat.isGradedExtInternallyFinite_of_finite.{u}
    M (mvPolynomialResidueObj V k)).finiteLaurentSupport i).finite_finrankSupport.toFinset,
    polyBetti M i j

/-- Definitional formula for `TauCeti.polyTotalBetti`. -/
theorem polyTotalBetti_def (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M] (i : ℕ) :
    polyTotalBetti M i =
      ∑ j ∈ ((GradedModuleCat.isGradedExtInternallyFinite_of_finite.{u}
        M (mvPolynomialResidueObj V k)).finiteLaurentSupport i).finite_finrankSupport.toFinset,
        polyBetti M i j := rfl

private lemma notMem_finrankSupport_subsingleton
    (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M]
    (i : ℕ) {j : ℤ}
    (hj : j ∉ ((GradedModuleCat.isGradedExtInternallyFinite_of_finite.{u}
      M (mvPolynomialResidueObj V k)).finiteLaurentSupport i).finite_finrankSupport.toFinset) :
    Subsingleton (GradedExt.{u} (GradedModuleCat.shift (mvPolynomialGrade V k))
      M (mvPolynomialResidueObj V k) i j) := by
  have hsupp := (GradedModuleCat.isGradedExtInternallyFinite_of_finite.{u}
    M (mvPolynomialResidueObj V k)).finiteLaurentSupport i
  have := hsupp.finiteDimensional j
  rw [← Module.finrank_zero_iff (R := k)]
  by_contra hne; exact hj (by simpa using hne)

/-- Any finite set `s : Finset ℤ` outside which `polyBetti M i j = 0` computes `polyTotalBetti`. -/
theorem polyTotalBetti_eq_sum (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M] (i : ℕ) (s : Finset ℤ)
    (hs : ∀ j ∉ s, polyBetti M i j = 0) :
    polyTotalBetti M i = ∑ j ∈ s, polyBetti M i j := by
  classical
  let s₀ := ((GradedModuleCat.isGradedExtInternallyFinite_of_finite.{u}
    M (mvPolynomialResidueObj V k)).finiteLaurentSupport i).finite_finrankSupport.toFinset
  have hs₀ : ∀ j ∉ s₀, polyBetti M i j = 0 := fun j hj ↦
    (polyBetti_eq_zero_iff M i j).mpr (notMem_finrankSupport_subsingleton M i hj)
  have h1 : ∑ j ∈ s₀, polyBetti M i j = ∑ j ∈ s₀ ∪ s, polyBetti M i j :=
    Finset.sum_subset Finset.subset_union_left fun j hj hjn ↦ hs₀ j hjn
  have h2 : ∑ j ∈ s, polyBetti M i j = ∑ j ∈ s₀ ∪ s, polyBetti M i j :=
    Finset.sum_subset Finset.subset_union_right fun j hj hjn ↦ hs j hjn
  exact (polyTotalBetti_def M i).trans (h1.trans h2.symm)

/-- **Graded-ungraded total Betti comparison**: `polyTotalBetti M i` equals the ungraded total
Betti number `mvPolyTotalBetti (GradedModuleCat.toModuleCat.obj M) i`. -/
theorem polyTotalBetti_eq_mvPolyTotalBetti
    (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M] (i : ℕ) :
    polyTotalBetti M i = mvPolyTotalBetti (GradedModuleCat.toModuleCat.obj M) i := by
  let hsupp := (GradedModuleCat.isGradedExtInternallyFinite_of_finite.{u}
    M (mvPolynomialResidueObj V k)).finiteLaurentSupport i
  let s := hsupp.finite_finrankSupport.toFinset
  have hs : ∀ j ∉ s, Subsingleton (GradedExt.{u}
      (GradedModuleCat.shift (mvPolynomialGrade V k)) M (mvPolynomialResidueObj V k) i j) :=
    fun _ hj ↦ notMem_finrankSupport_subsingleton M i hj
  have : ∀ j : s, Module.Finite k (GradedExt.{u}
      (GradedModuleCat.shift (mvPolynomialGrade V k)) M (mvPolynomialResidueObj V k) i j) :=
    fun j ↦ hsupp.finiteDimensional j
  have heqv := GradedModuleCat.gradedExtForgetEquiv.{u, u} M (mvPolynomialResidueObj V k) i
  have hiso : GradedModuleCat.toModuleCat.obj (mvPolynomialResidueObj V k) ≅
      mvPolyResidueModule V k := (LinearEquiv.refl (MvPolynomial V k) _).toModuleIso
  have hext : Ext.{u} (GradedModuleCat.toModuleCat.obj M)
      (GradedModuleCat.toModuleCat.obj (mvPolynomialResidueObj V k)) i ≃ₗ[k]
      Ext.{u} (GradedModuleCat.toModuleCat.obj M) (mvPolyResidueModule V k) i :=
    extLinearEquivOfIso k (Iso.refl _) hiso i
  rw [mvPolyTotalBetti_def, ← (heqv.trans hext).finrank_eq, finrank_directSum_eq_sum _ s hs,
    polyTotalBetti_def]
  exact Finset.sum_congr rfl fun j _ ↦ (polyBetti_def M i j).symm

/-- Graded total Betti numbers are invariant under isomorphism in `GradedModuleCat`. -/
theorem polyTotalBetti_of_iso {M N : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    [Module.Finite (MvPolynomial V k) M] [Module.Finite (MvPolynomial V k) N]
    (e : M ≅ N) (i : ℕ) : polyTotalBetti M i = polyTotalBetti N i := by
  rw [polyTotalBetti_eq_mvPolyTotalBetti, polyTotalBetti_eq_mvPolyTotalBetti]
  exact mvPolyTotalBetti_of_iso (GradedModuleCat.toModuleCat.mapIso e) i

/-- Shifting a graded module preserves `polyTotalBetti`. -/
theorem polyTotalBetti_shiftObj (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M] (d : ℤ) (i : ℕ) :
    polyTotalBetti (M.shiftObj d) i = polyTotalBetti M i := by
  have : Module.Finite (MvPolynomial V k) (M.shiftObj d) :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) M)
  rw [polyTotalBetti_eq_mvPolyTotalBetti, polyTotalBetti_eq_mvPolyTotalBetti]
  exact mvPolyTotalBetti_of_iso
    ((GradedModuleCat.shiftFunctorCompToModuleCatIso (𝒜 := mvPolynomialGrade V k) d).app M) i

/-- Graded total Betti numbers of the regular module `MvPolynomial V k`. -/
theorem polyTotalBetti_regular (i : ℕ) :
    polyTotalBetti (GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k)) i =
      if i = 0 then 1 else 0 := by
  rw [polyTotalBetti_eq_sum _ i {0} fun j hj ↦ by
    rw [Finset.mem_singleton] at hj; simp [polyBetti_regular, hj]]
  rw [Finset.sum_singleton, polyBetti_regular]; simp

/-- Homological shift of graded total Betti numbers for a proper homogeneous ideal `I ≠ ⊤`. -/
theorem polyTotalBetti_ofIdealObj_eq_succ_quotient {I : Ideal (MvPolynomial V k)}
    (hI : I.IsHomogeneous (mvPolynomialGrade V k)) (hItop : I ≠ ⊤) (i : ℕ) :
    polyTotalBetti (ofIdealObj V k I hI) i =
      polyTotalBetti (quotientIdealObj V k I hI) (i + 1) := by
  let s := ((GradedModuleCat.isGradedExtInternallyFinite_of_finite.{u}
    (quotientIdealObj V k I hI) (mvPolynomialResidueObj V k)).finiteLaurentSupport
      (i + 1)).finite_finrankSupport.toFinset
  have hsQ : ∀ j ∉ s, polyBetti (quotientIdealObj V k I hI) (i + 1) j = 0 := fun j hj ↦
    (polyBetti_eq_zero_iff _ (i + 1) j).mpr (notMem_finrankSupport_subsingleton _ (i + 1) hj)
  have hsI : ∀ j ∉ s, polyBetti (ofIdealObj V k I hI) i j = 0 := fun j hj ↦ by
    rw [polyBetti_ofIdealObj_eq_succ_quotient hI hItop i j]; exact hsQ j hj
  rw [polyTotalBetti_eq_sum _ i s hsI, polyTotalBetti_eq_sum _ (i + 1) s hsQ]
  exact Finset.sum_congr rfl fun j _ ↦ polyBetti_ofIdealObj_eq_succ_quotient hI hItop i j

end GradedDef

section FintypeVanishing

variable {V k : Type u} [Field k] [Fintype V]

attribute [local instance] mvPolynomialGradedAlgebra

/-- Graded total Betti numbers vanish above homological degree `Fintype.card V`. -/
theorem polyTotalBetti_eq_zero_of_gt_card (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M] {i : ℕ} (hi : Fintype.card V < i) :
    polyTotalBetti M i = 0 := by
  rw [polyTotalBetti_eq_sum _ i ∅ fun j _ ↦ polyBetti_eq_zero_of_gt_card M hi j, Finset.sum_empty]

end FintypeVanishing

section UliftBridge

attribute [local instance] mvPolynomialGradedAlgebra

/-- **Universe-lift bridge** connecting ungraded total Betti numbers of `MvPolynomial V k ⧸ I`
(`V : Type 0`, `k : Type u`) to graded total Betti numbers of the `ULift`-reindexed graded
quotient over `MvPolynomial (ULift.{u} V) k`. -/
theorem mvPolyTotalBetti_quotient_eq_polyTotalBetti_ulift {V : Type 0} {k : Type u} [Field k]
    [Finite V] (I : Ideal (MvPolynomial V k)) (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    (i : ℕ) :
    mvPolyTotalBetti (mvPolyQuotientModule I) i =
      polyTotalBetti (quotientIdealObj (ULift.{u} V) k
        (Ideal.map (MvPolynomial.rename (Equiv.ulift.{u} (α := V)).symm).toRingHom I)
        (isHomogeneous_map_rename _ hI)) i := by
  have : Finite (ULift.{u} V) := Finite.of_equiv V Equiv.ulift.symm
  rw [polyTotalBetti_eq_mvPolyTotalBetti]
  exact (mvPolyTotalBetti_quotient_renameEquiv (Equiv.ulift.{u} (α := V)).symm I i).symm

end UliftBridge

end GradedTotalBetti

/-! ### 5. Concrete `[Nontrivial]` witnesses on `MvPolynomial (Fin 2) ℚ` -/

section ConcreteWitness

attribute [local instance] mvPolynomialGradedAlgebra

/-- Concrete `[Nontrivial]` and `I = ⊤` witnesses on `MvPolynomial (Fin 2) ℚ`:
for `I = Ideal.span {MvPolynomial.X 0}`, `mvPolyTotalBetti (mvPolyQuotientModule I)` equals
`1` in degrees `0` and `1` and `0` in degree `2`, while for `I = ⊤` it is `0` in degree `0`. -/
theorem witness_totalBetti_finTwo_rat :
    let I : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {MvPolynomial.X (0 : Fin 2)}
    mvPolyTotalBetti (mvPolyQuotientModule I) 0 = 1 ∧
      mvPolyTotalBetti (mvPolyQuotientModule I) 1 = 1 ∧
      mvPolyTotalBetti (mvPolyQuotientModule I) 2 = 0 ∧
      mvPolyTotalBetti (mvPolyQuotientModule (⊤ : Ideal (MvPolynomial (Fin 2) ℚ))) 0 = 0 := by
  let I : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {MvPolynomial.X (0 : Fin 2)}
  have hI : I.IsHomogeneous (mvPolynomialGrade (Fin 2) ℚ) :=
    Ideal.homogeneous_span _ _ (by rintro _ rfl; exact ⟨1, X_mem_mvPolynomialGrade_one _ _ 0⟩)
  have hle : I ≤ MvPolynomial.idealOfVars (Fin 2) ℚ :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (Ideal.subset_span (Set.mem_range_self (0 : Fin 2))))
  have hX0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ≠ 0 := MvPolynomial.X_ne_zero 0
  have hItop : I ≠ ⊤ := fun h ↦ hle (h ▸ Submodule.mem_top) |> fun h1 ↦ by
    rw [← MvPolynomial.ker_constantCoeff, RingHom.mem_ker, map_one] at h1; exact one_ne_zero h1
  have hb0 : mvPolyTotalBetti (mvPolyQuotientModule I) 0 = 1 :=
    mvPolyTotalBetti_quotient_zero_of_le_idealOfVars hle
  have hiso : (GradedModuleCat.regular (𝒜 := mvPolynomialGrade (Fin 2) ℚ)).shiftObj 1 ≅
      ofIdealObj (Fin 2) ℚ I hI := by
    let g : (GradedModuleCat.regular (𝒜 := mvPolynomialGrade (Fin 2) ℚ)).shiftObj 1 ⟶
        ofIdealObj (Fin 2) ℚ I hI :=
      GradedModuleCat.ofHom
        { toFun := fun a ↦ ⟨a * MvPolynomial.X 0, Ideal.mem_span_singleton'.mpr ⟨a, rfl⟩⟩
          map_add' := fun a b ↦ Subtype.ext (add_mul a b _)
          map_smul' := fun r a ↦ Subtype.ext (mul_assoc r a _) }
        (LinearMap.isHomogeneous_def.mpr fun p a ha ↦ by
          rw [add_zero, GradedModuleCat.mem_ofIdeal_piece_iff]
          rw [GradedModuleCat.mem_shiftObj_piece_iff,
            InternalGrading.ofDecomposition_piece] at ha
          simpa [sub_add_cancel] using
            SetLike.mul_mem_graded ha (X_mem_mvPolynomialGrade_one (Fin 2) ℚ 0))
    have : IsIso g := (GradedModuleCat.isIso_iff_bijective g).mpr
      ⟨fun _ _ hab ↦ mul_right_cancel₀ hX0 (congrArg Subtype.val hab),
        fun ⟨_, hy⟩ ↦ let ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hy; ⟨a, Subtype.ext ha⟩⟩
    exact asIso g
  have hb_succ (d : ℕ) :
      mvPolyTotalBetti (mvPolyQuotientModule I) (d + 1) = if d = 0 then 1 else 0 := by
    change mvPolyTotalBetti
      (GradedModuleCat.toModuleCat.obj (quotientIdealObj (Fin 2) ℚ I hI)) (d + 1) = _
    rw [← polyTotalBetti_eq_mvPolyTotalBetti,
      ← polyTotalBetti_ofIdealObj_eq_succ_quotient hI hItop d,
      ← polyTotalBetti_of_iso hiso d, polyTotalBetti_shiftObj, polyTotalBetti_regular]
  exact ⟨hb0, hb_succ 0, hb_succ 1, mvPolyTotalBetti_quotient_zero_of_eq_top rfl⟩

/-- Concrete witness on `MvPolynomial (Fin 2) ℚ` verifying the free `Hom` dimension `2`,
constant-coefficient vanishing for multiplication by `X 0`, and nonvanishing for the identity. -/
theorem witness_freeHom_constCoeff_finTwo_rat :
    Module.finrank ℚ
        (mvPolyFreeModule (Fin 2) ℚ (Fin 2) ⟶ mvPolyResidueModule (Fin 2) ℚ) = 2 ∧
      (∀ f : mvPolyFreeModule (Fin 2) ℚ (Fin 2) ⟶ mvPolyResidueModule (Fin 2) ℚ,
        ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) •
          𝟙 (mvPolyFreeModule (Fin 2) ℚ (Fin 2))) ≫ f = 0) ∧
      (∃ f : mvPolyFreeModule (Fin 2) ℚ (Fin 2) ⟶ mvPolyResidueModule (Fin 2) ℚ,
        𝟙 (mvPolyFreeModule (Fin 2) ℚ (Fin 2)) ≫ f ≠ 0) := by
  have hdim : Module.finrank ℚ
      (mvPolyFreeModule (Fin 2) ℚ (Fin 2) ⟶ mvPolyResidueModule (Fin 2) ℚ) = 2 := by
    rw [finrank_freeHomResidue_eq_card, Fintype.card_fin]
  have hzero : ∀ f : mvPolyFreeModule (Fin 2) ℚ (Fin 2) ⟶ mvPolyResidueModule (Fin 2) ℚ,
      ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) •
        𝟙 (mvPolyFreeModule (Fin 2) ℚ (Fin 2))) ≫ f = 0 := by
    refine (forall_comp_freeHomResidue_eq_zero_iff
      ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) •
        𝟙 (mvPolyFreeModule (Fin 2) ℚ (Fin 2)))).mp fun j i ↦ ?_
    change MvPolynomial.constantCoeff
      (((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) •
        DirectSum.lof (MvPolynomial (Fin 2) ℚ) (Fin 2) (fun _ ↦ MvPolynomial (Fin 2) ℚ) j 1) i) =
      0
    rw [DirectSum.smul_apply, DirectSum.lof_eq_of, DirectSum.of_apply]; split_ifs <;> simp
  have hnonzero : ∃ f : mvPolyFreeModule (Fin 2) ℚ (Fin 2) ⟶ mvPolyResidueModule (Fin 2) ℚ,
      𝟙 (mvPolyFreeModule (Fin 2) ℚ (Fin 2)) ≫ f ≠ 0 := by
    refine (exists_comp_freeHomResidue_ne_zero_iff
      (𝟙 (mvPolyFreeModule (Fin 2) ℚ (Fin 2)))).mp ⟨0, 0, ?_⟩
    rw [ModuleCat.hom_id, LinearMap.id_apply, DirectSum.lof_eq_of, DirectSum.of_apply]; simp
  exact ⟨hdim, hzero, hnonzero⟩

end ConcreteWitness

end TauCeti
