module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Spectrum.Maximal.Defs
public import TauCeti.RingTheory.Etale.Torsor.Trivial

import Mathlib.FieldTheory.Galois.NormalBasis
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nakayama
import TauCeti.RingTheory.Etale.Torsor.Descent
import TauCeti.RingTheory.Etale.Torsor.GaloisMap
import TauCeti.RingTheory.Ideal.Pointwise
import TauCeti.RingTheory.Invariant.ModuleDescent

/-!
# Galois Extensions of Rings, Permanence, Semilocal Normal Bases, and Resolvents

This module develops Chase--Harrison--Rosenberg Galois theory for commutative rings on top of
`TauCeti.Algebra.IsFiniteEtaleTorsor`, together with Mazur's resolvent criterion for normal basis
generators:

1. **Torsor characterization and rank**: equivalence between `TauCeti.Algebra.IsFiniteEtaleTorsor`
   and the Chase--Harrison--Rosenberg conditions (`FaithfulSMul`, `Algebra.IsInvariant`, and
   bijectivity of `TauCeti.MulSemiringAction.tensorToPi`), with projectivity and rank `Nat.card G`.
2. **Normal basis generators and group-algebra evaluation**: `Algebra.IsNormalBasisGenerator`, its
   `Module.Basis`, base-change and equivariant transport lemmas, and the equivalences with
   bijectivity of `Algebra.groupAlgebraEval` and `Algebra.groupFunEval`.
3. **Subgroup and quotient permanence (Chase--Harrison--Rosenberg Theorem 2.2)**: `S` is a finite
   étale `H`-torsor over `FixedPoints.subalgebra R S H` for every subgroup `H ≤ G`, and
   `FixedPoints.subalgebra R S H` is a finite étale `(G ⧸ H)`-torsor over `R` when `H ⊴ G`.
4. **Semilocal normal basis theorem (Chase--Harrison--Rosenberg Theorem 4.2(c))**: every finite
   étale `G`-torsor over a semilocal commutative ring admits a normal basis generator.
5. **Resolvent criterion (Mazur 2001, Proposition 1)**: `x : S` is a normal basis generator of a
   finite étale `G`-torsor `S` over `R` if and only if
   `Algebra.resolvent G S x = ∑ g : G, MonoidAlgebra.single g⁻¹ (g • x)` is a unit in
   `MonoidAlgebra S G`.
6. **Non-vacuity and separation witnesses**: explicit witnesses on the trivial torsor `G → R` and
   on `R × R` / `ZMod 3 × ZMod 3` under the swap action of `Multiplicative (ZMod 2)`.

## Main declarations

* `Algebra.isFiniteEtaleTorsor_iff_isInvariant_and_bijective_tensorToPi`,
  `Algebra.projective_of_isFiniteEtaleTorsor`, `Algebra.finrank_eq_card_of_isFiniteEtaleTorsor`,
  `Algebra.rank_eq_card_of_isFiniteEtaleTorsor`.
* `Algebra.IsNormalBasisGenerator`, `Algebra.IsNormalBasisGenerator.basis`,
  `Algebra.groupAlgebraEval`, `Algebra.isNormalBasisGenerator_iff_bijective_groupAlgebraEval`,
  `Algebra.groupFunEval`, `Algebra.isNormalBasisGenerator_iff_bijective_groupFunEval`.
* `Algebra.isFiniteEtaleTorsor_fixedPoints`, `Algebra.isFiniteEtaleTorsor_quotient_fixedPoints`.
* `Algebra.exists_normalBasis_of_field`, `Algebra.exists_normalBasis_of_finite_maximals`.
* `Algebra.resolvent`, `Algebra.coeff_resolvent`,
  `Algebra.isNormalBasisGenerator_iff_isUnit_resolvent`.
* `Algebra.isNormalBasisGenerator_pi_single_one`, `Algebra.prodSwapMulSemiringAction`,
  `Algebra.isFiniteEtaleTorsor_prodSwap`, `Algebra.isNormalBasisGenerator_zmod3_prod_one_zero`,
  `Algebra.not_isNormalBasisGenerator_zmod3_prod_one_two`.

## References

* Patrik Lundström, *An infinite completely normal basis theorem*, arXiv:2610.22247 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open TensorProduct
open scoped Pointwise

namespace Algebra

/-! ### 1. Chase--Harrison--Rosenberg Torsor Equivalences and Rank Bridges -/

section TorsorEquiv

variable {G R S : Type*} [Group G] [Finite G] [CommRing R] [CommRing S] [Algebra R S]
  [MulSemiringAction G S] [SMulCommClass G R S]

/-- A commutative `R`-algebra `S` with a `G`-action is a finite étale `G`-torsor over `R`
if and only if `R → S` is injective (`FaithfulSMul R S`), `R` is the invariant subring
(`Algebra.IsInvariant R S G`), and the Galois map `tensorToPi R S G : S ⊗[R] S → (G → S)` is
bijective. -/
theorem isFiniteEtaleTorsor_iff_isInvariant_and_bijective_tensorToPi :
    TauCeti.Algebra.IsFiniteEtaleTorsor G R S ↔
      FaithfulSMul R S ∧ Algebra.IsInvariant R S G ∧
        Function.Bijective (TauCeti.MulSemiringAction.tensorToPi R S G) := by
  constructor
  · intro h
    obtain ⟨hfaith, hinv, -⟩ := TauCeti.Algebra.isFiniteEtaleTorsor_iff.mp h
    exact ⟨hfaith, hinv, h.bijective_tensorToPi⟩
  · rintro ⟨hfaith, hinv, hbij⟩
    exact TauCeti.Algebra.isFiniteEtaleTorsor_iff.mpr
      ⟨hfaith, hinv, TauCeti.MulSemiringAction.tensorToPi_surjective_iff.mp hbij.2⟩

/-- Every finite étale `G`-torsor `S` over `R` is a projective `R`-module. -/
theorem projective_of_isFiniteEtaleTorsor [h : TauCeti.Algebra.IsFiniteEtaleTorsor G R S] :
    Module.Projective R S := by
  obtain ⟨_, _, hfree⟩ := TauCeti.Algebra.isFiniteEtaleTorsor_iff.mp h
  exact TauCeti.MulSemiringAction.projective hfree

/-- A finite étale `G`-torsor over a nonzero ring that is free as an `R`-module has finite rank
equal to `Nat.card G`. -/
theorem finrank_eq_card_of_isFiniteEtaleTorsor [Nontrivial R] [Module.Free R S]
    [h : TauCeti.Algebra.IsFiniteEtaleTorsor G R S] :
    Module.finrank R S = Nat.card G := by
  have := h.finite
  obtain ⟨p⟩ := PrimeSpectrum.nonempty_iff_nontrivial.mpr (inferInstance : Nontrivial R)
  have hrank : Module.rankAtStalk S p = ↑(Module.finrank R S) :=
    congr_fun (Module.rankAtStalk_eq_finrank_of_free (R := R) (M := S)) p
  have hcard : Module.rankAtStalk S p = ↑(Nat.card G) :=
    TauCeti.Algebra.IsFiniteEtaleTorsor.rankAtStalk_eq_card (G := G) (A := R) (B := S) p
  exact Nat.cast_injective (hrank.symm.trans hcard)

/-- A finite étale `G`-torsor over a nonzero ring that is free as an `R`-module has `Module.rank`
equal to `Nat.card G`. -/
theorem rank_eq_card_of_isFiniteEtaleTorsor [Nontrivial R] [Module.Free R S]
    [h : TauCeti.Algebra.IsFiniteEtaleTorsor G R S] :
    Module.rank R S = Nat.card G := by
  have := h.finite
  rw [← Module.finrank_eq_rank, finrank_eq_card_of_isFiniteEtaleTorsor (G := G) (R := R) (S := S)]

end TorsorEquiv

/-! ### 2. Normal Basis Generators and Group-Algebra Evaluation -/

section NormalBasis

variable (G R S : Type*) [Group G] [CommRing R] [CommRing S] [Algebra R S]
  [MulSemiringAction G S]

/-- An element `x : S` is a *normal basis generator* of an `R`-algebra `S` under a
`MulSemiringAction G S` if its orbit `{g • x | g : G}` is an `R`-basis of `S`. -/
def IsNormalBasisGenerator (x : S) : Prop :=
  LinearIndependent R (fun g : G ↦ g • x) ∧
    Submodule.span R (Set.range fun g : G ↦ g • x) = ⊤

theorem isNormalBasisGenerator_def (x : S) :
    IsNormalBasisGenerator G R S x = (LinearIndependent R (fun g : G ↦ g • x) ∧
      Submodule.span R (Set.range fun g : G ↦ g • x) = ⊤) := by
  with_unfolding_all rfl

theorem isNormalBasisGenerator_iff (x : S) :
    IsNormalBasisGenerator G R S x ↔
      LinearIndependent R (fun g : G ↦ g • x) ∧
        Submodule.span R (Set.range fun g : G ↦ g • x) = ⊤ := by
  rw [isNormalBasisGenerator_def]

variable {G R S}

/-- Linear independence of the `G`-orbit of a normal basis generator. -/
theorem IsNormalBasisGenerator.linearIndependent {x : S} (hx : IsNormalBasisGenerator G R S x) :
    LinearIndependent R (fun g : G ↦ g • x) :=
  (isNormalBasisGenerator_iff G R S x).mp hx |>.1

/-- Spanning property of the `G`-orbit of a normal basis generator. -/
theorem IsNormalBasisGenerator.span_eq_top {x : S} (hx : IsNormalBasisGenerator G R S x) :
    Submodule.span R (Set.range fun g : G ↦ g • x) = ⊤ :=
  (isNormalBasisGenerator_iff G R S x).mp hx |>.2

/-- The `R`-basis of `S` generated by the `G`-orbit of a normal basis generator `x : S`. -/
noncomputable def IsNormalBasisGenerator.basis {x : S} (hx : IsNormalBasisGenerator G R S x) :
    Module.Basis G R S :=
  Module.Basis.mk hx.linearIndependent hx.span_eq_top.ge

@[simp, grind =]
theorem IsNormalBasisGenerator.basis_apply {x : S} (hx : IsNormalBasisGenerator G R S x)
    (g : G) : hx.basis g = g • x := by
  simp [IsNormalBasisGenerator.basis]

/-- An algebra admitting a normal basis generator is free as an `R`-module. -/
theorem IsNormalBasisGenerator.moduleFree {x : S} (hx : IsNormalBasisGenerator G R S x) :
    Module.Free R S :=
  Module.Free.of_basis hx.basis

/-- Any translate `h • x` of a normal basis generator `x` is again a normal basis generator. -/
theorem IsNormalBasisGenerator.smul {x : S} (hx : IsNormalBasisGenerator G R S x) (h : G) :
    IsNormalBasisGenerator G R S (h • x) := by
  have hfun : (fun g : G ↦ g • (h • x)) = (fun g : G ↦ g • x) ∘ Equiv.mulRight h := by
    ext g
    simp [mul_smul]
  rw [isNormalBasisGenerator_iff, hfun, Set.range_comp, (Equiv.mulRight h).range_eq_univ,
    Set.image_univ]
  exact ⟨hx.linearIndependent.comp _ (Equiv.mulRight h).injective, hx.span_eq_top⟩

/-- A `G`-equivariant `R`-algebra isomorphism carries normal basis generators to normal basis
generators. -/
theorem IsNormalBasisGenerator.of_algEquiv {S' : Type*} [CommRing S'] [Algebra R S']
    [MulSemiringAction G S'] {x : S} (hx : IsNormalBasisGenerator G R S x) (e : S ≃ₐ[R] S')
    (he : ∀ (g : G) (s : S), e (g • s) = g • e s) :
    IsNormalBasisGenerator G R S' (e x) := by
  have hfun : (fun g : G ↦ g • e x) = e.toLinearMap ∘ (fun g : G ↦ g • x) := by
    ext g
    exact (he g x).symm
  rw [isNormalBasisGenerator_iff, hfun, Set.range_comp, ← Submodule.map_span, hx.span_eq_top,
    Submodule.map_top, LinearMap.range_eq_top]
  exact ⟨hx.linearIndependent.map' e.toLinearMap (LinearEquiv.ker e.toLinearEquiv), e.surjective⟩

attribute [local instance] Algebra.TensorProduct.rightMulSemiringAction in
/-- Base change preserves normal basis generators: if `x : S` is a normal basis generator over
`R`, then `1 ⊗ₜ[R] x` is a normal basis generator of `A' ⊗[R] S` over `A'`. -/
theorem IsNormalBasisGenerator.baseChange [SMulCommClass G R S] (A' : Type*) [CommRing A']
    [Algebra R A'] {x : S} (hx : IsNormalBasisGenerator G R S x) :
    IsNormalBasisGenerator G A' (A' ⊗[R] S) ((1 : A') ⊗ₜ[R] x) := by
  let b : Module.Basis G A' (A' ⊗[R] S) := hx.basis.baseChange A'
  have hfun : (fun g : G ↦ g • ((1 : A') ⊗ₜ[R] x)) = ⇑b := by
    ext g
    simp [b, Algebra.TensorProduct.rightMulSemiringAction_smul_def]
  rw [isNormalBasisGenerator_iff, hfun]
  exact ⟨b.linearIndependent, b.span_eq⟩

variable (G R S)

/-- The `R`-linear evaluation map `MonoidAlgebra R G →ₗ[R] S` attached to `x : S`, sending the
standard basis element `single g 1` to `g • x`. -/
noncomputable def groupAlgebraEval (x : S) : MonoidAlgebra R G →ₗ[R] S :=
  (Finsupp.linearCombination R fun g : G ↦ g • x).comp
    (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

theorem groupAlgebraEval_def (x : S) :
    groupAlgebraEval G R S x =
      (Finsupp.linearCombination R fun g : G ↦ g • x).comp
        (MonoidAlgebra.coeffLinearEquiv R).toLinearMap := by
  with_unfolding_all rfl

@[simp, grind =]
theorem groupAlgebraEval_single (x : S) (g : G) (r : R) :
    groupAlgebraEval G R S x (MonoidAlgebra.single g r) = r • (g • x) := by
  simp [groupAlgebraEval_def]

theorem groupAlgebraEval_apply (x : S) (a : MonoidAlgebra R G) :
    groupAlgebraEval G R S x a = a.coeff.sum fun g r ↦ r • (g • x) := by
  simp [groupAlgebraEval_def, Finsupp.linearCombination_apply]

/-- An element `x : S` is a normal basis generator over `R` if and only if the associated
`R`-linear group-algebra evaluation map `MonoidAlgebra R G →ₗ[R] S` is bijective. -/
theorem isNormalBasisGenerator_iff_bijective_groupAlgebraEval (x : S) :
    IsNormalBasisGenerator G R S x ↔ Function.Bijective (groupAlgebraEval G R S x) := by
  have heq : ⇑(groupAlgebraEval G R S x) =
      (Finsupp.linearCombination R fun g : G ↦ g • x) ∘
        ⇑(MonoidAlgebra.coeffLinearEquiv R (M := G)) := by
    rw [groupAlgebraEval_def]
    rfl
  rw [isNormalBasisGenerator_iff, LinearIndependent, ← Finsupp.range_linearCombination,
    LinearMap.range_eq_top, heq,
    Function.Bijective.of_comp_iff _ (MonoidAlgebra.coeffLinearEquiv R).bijective]
  rfl

/-- For a finite group `G`, the `R`-linear evaluation map `(G → R) →ₗ[R] S` attached to `x : S`,
sending `f` to `∑ g : G, f g • (g • x)`. -/
noncomputable def groupFunEval [Fintype G] (x : S) : (G → R) →ₗ[R] S :=
  Fintype.linearCombination R fun g : G ↦ g • x

theorem groupFunEval_def [Fintype G] (x : S) :
    groupFunEval G R S x = Fintype.linearCombination R fun g : G ↦ g • x := by
  with_unfolding_all rfl

@[simp, grind =]
theorem groupFunEval_apply [Fintype G] (x : S) (f : G → R) :
    groupFunEval G R S x f = ∑ g : G, f g • (g • x) := by
  simp [groupFunEval_def, Fintype.linearCombination_apply]

/-- For a finite group `G`, an element `x : S` is a normal basis generator over `R` if and only if
`groupFunEval G R S x : (G → R) →ₗ[R] S` is bijective. -/
theorem isNormalBasisGenerator_iff_bijective_groupFunEval [Fintype G] (x : S) :
    IsNormalBasisGenerator G R S x ↔ Function.Bijective (groupFunEval G R S x) := by
  rw [isNormalBasisGenerator_iff, linearIndependent_iff_injective_fintypeLinearCombination,
    ← Fintype.range_linearCombination, LinearMap.range_eq_top, groupFunEval_def]
  rfl

end NormalBasis

section BaseChangeEval

private noncomputable def baseChangeMonoidAlgebraEquiv (G R A' : Type*) [CommRing R]
    [CommRing A'] [Algebra R A'] :
    A' ⊗[R] MonoidAlgebra R G ≃ₗ[A'] MonoidAlgebra A' G :=
  ((MonoidAlgebra.basis G R).baseChange A').equiv (MonoidAlgebra.basis G A') (Equiv.refl G)

private theorem baseChangeMonoidAlgebraEquiv_symm_single {G R : Type*} (A' : Type*) [Monoid G]
    [CommRing R] [CommRing A'] [Algebra R A'] (g : G) (a' : A') :
    (baseChangeMonoidAlgebraEquiv G R A').symm (MonoidAlgebra.single g a') =
      a' ⊗ₜ[R] MonoidAlgebra.single g (1 : R) := by
  have hsingle : MonoidAlgebra.single g a' = a' • (MonoidAlgebra.basis G A' g) := by
    simp [MonoidAlgebra.basis_apply, MonoidAlgebra.smul_single]
  rw [hsingle, map_smul, baseChangeMonoidAlgebraEquiv, Module.Basis.equiv_symm,
    Module.Basis.equiv_apply]
  simp [Module.Basis.baseChange_apply, MonoidAlgebra.basis_apply, smul_tmul']

private theorem baseChange_groupAlgebraEval_comp {G R S : Type*} [Group G] [CommRing R]
    [CommRing S] [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S] (A' : Type*)
    [CommRing A'] [Algebra R A'] (x : S) :
    ((groupAlgebraEval G R S x).baseChange A') ∘ₗ
        (baseChangeMonoidAlgebraEquiv G R A').symm.toLinearMap =
      @groupAlgebraEval G A' (A' ⊗[R] S) _ _ _ _
        (Algebra.TensorProduct.rightMulSemiringAction (K := R) A' S G) ((1 : A') ⊗ₜ[R] x) := by
  let _ := Algebra.TensorProduct.rightMulSemiringAction (K := R) A' S G
  refine MonoidAlgebra.lhom_ext' fun g ↦ LinearMap.ext fun a' ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, MonoidAlgebra.lsingle_apply,
    baseChangeMonoidAlgebraEquiv_symm_single, LinearMap.baseChange_tmul,
    groupAlgebraEval_single]
  simp [Algebra.TensorProduct.rightMulSemiringAction_smul_def, smul_tmul']

end BaseChangeEval

/-! ### 3. Subgroup and Quotient Permanence (Chase--Harrison--Rosenberg Theorem 2.2) -/

section Permanence

private theorem quotientGroup_eq_out_mul {G : Type*} [Group G] (H : Subgroup G) (r : G) :
    ∃ k : H, r = (QuotientGroup.mk (s := H) r).out * k.val := by
  have hq : QuotientGroup.mk (s := H) (QuotientGroup.mk (s := H) r).out =
      QuotientGroup.mk (s := H) r := Quotient.out_eq' _
  have hk : (QuotientGroup.mk (s := H) r).out⁻¹ * r ∈ H :=
    QuotientGroup.leftRel_apply.mp (Quotient.exact' hq)
  exact ⟨⟨_, hk⟩, by simp⟩

private noncomputable def fixedPointsTensorInclusion (G R S : Type*) [Group G] [CommRing R]
    [CommRing S] [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S] (H : Subgroup G) :
    S ⊗[R] FixedPoints.subalgebra R S H →ₐ[S] S ⊗[R] S :=
  Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft
    ((Algebra.TensorProduct.includeRight.restrictScalars R).comp
      (FixedPoints.subalgebra R S H).val)
    (fun _ _ ↦ Commute.all _ _)

private theorem galoisMap_fixedPoints_right {G R S : Type*} [Group G] [Finite G] [CommRing R]
    [CommRing S] [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S]
    [TauCeti.Algebra.IsFiniteEtaleTorsor G R S]
    (H : Subgroup G) (z : S ⊗[R] FixedPoints.subalgebra R S H) (g : G) (k : H) :
    TauCeti.Algebra.IsFiniteEtaleTorsor.galoisMap G R S
        (fixedPointsTensorInclusion G R S H z) (g * k.val) =
      TauCeti.Algebra.IsFiniteEtaleTorsor.galoisMap G R S
        (fixedPointsTensorInclusion G R S H z) g := by
  induction z using TensorProduct.inductionOn with
  | tmul s a =>
    have hk : (k.val : G) • (a : S) = a := a.property k
    simp [fixedPointsTensorInclusion, mul_smul, hk]
  | add x y hx hy => simp [hx, hy]

private noncomputable def tensorFixedPointsAlgHom (G R S : Type*) [Group G] [Finite G]
    [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S]
    [TauCeti.Algebra.IsFiniteEtaleTorsor G R S] (H : Subgroup G) :
    S ⊗[R] FixedPoints.subalgebra R S H →ₐ[S] ((G ⧸ H) → S) where
  toFun z q := Quotient.liftOn q
    (fun g ↦ TauCeti.Algebra.IsFiniteEtaleTorsor.galoisMap G R S
      (fixedPointsTensorInclusion G R S H z) g)
    fun g₁ g₂ hrel ↦ by
      have hk : g₁⁻¹ * g₂ ∈ H := QuotientGroup.leftRel_apply.mp hrel
      rw [← mul_inv_cancel_left g₁ g₂]
      exact (galoisMap_fixedPoints_right H z g₁ ⟨g₁⁻¹ * g₂, hk⟩).symm
  map_one' := by ext q; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q; simp
  map_mul' x y := by ext q; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q; simp
  map_zero' := by ext q; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q; simp
  map_add' x y := by ext q; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q; simp
  commutes' s := by
    ext q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    simp [fixedPointsTensorInclusion]

variable {G R S : Type*} [Group G] [Finite G] [CommRing R] [CommRing S] [Algebra R S]
  [MulSemiringAction G S] [SMulCommClass G R S]

/-- **Chase--Harrison--Rosenberg Theorem 2.2 (subgroup permanence).** If `S` is a finite étale
`G`-torsor over `R` and `H ≤ G` is any subgroup, then `S` is a finite étale `H`-torsor over the
fixed-point subalgebra `FixedPoints.subalgebra R S H`. -/
theorem isFiniteEtaleTorsor_fixedPoints [h : TauCeti.Algebra.IsFiniteEtaleTorsor G R S]
    (H : Subgroup G) :
    TauCeti.Algebra.IsFiniteEtaleTorsor H (FixedPoints.subalgebra R S H) S := by
  obtain ⟨_, _, hfree⟩ := TauCeti.Algebra.isFiniteEtaleTorsor_iff.mp h
  refine TauCeti.Algebra.isFiniteEtaleTorsor_iff.mpr ⟨?_, inferInstance, fun k hk ↦ ?_⟩
  · exact (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
  · exact hfree k.val (mt (fun hk1 ↦ Subtype.ext hk1) hk)

private theorem tensorFixedPointsAlgHom_mk_tmul [TauCeti.Algebra.IsFiniteEtaleTorsor G R S]
    (H : Subgroup G) (s : S) (a : FixedPoints.subalgebra R S H) (u : G) :
    tensorFixedPointsAlgHom G R S H (s ⊗ₜ[R] a) (QuotientGroup.mk u) = s * u • a.val := by
  simp [tensorFixedPointsAlgHom, fixedPointsTensorInclusion]

private theorem tensorFixedPointsAlgHom_bijective [h : TauCeti.Algebra.IsFiniteEtaleTorsor G R S]
    (H : Subgroup G) :
    Function.Bijective (tensorFixedPointsAlgHom G R S H) := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite H
  have hH : TauCeti.Algebra.IsFiniteEtaleTorsor H (FixedPoints.subalgebra R S H) S :=
    isFiniteEtaleTorsor_fixedPoints H
  obtain ⟨_, _, hfreeH⟩ := TauCeti.Algebra.isFiniteEtaleTorsor_iff.mp hH
  have hex := TauCeti.MulSemiringAction.exists_sum_smul_eq_one hfreeH
  let A_H := FixedPoints.subalgebra R S H
  have : SMulCommClass A_H H S := SMulCommClass.symm H A_H S
  let eInv := TauCeti.MulSemiringAction.invariantsBaseChangeEquiv A_H S H (A_H ⊗[R] S) hex
  let eCancel : S ⊗[A_H] (A_H ⊗[R] S) ≃ₐ[S] S ⊗[R] S :=
    Algebra.TensorProduct.cancelBaseChange R A_H S S S
  let ι := fixedPointsTensorInclusion G R S H
  have : SMulCommClass H A_H (S ⊗[A_H] (A_H ⊗[R] S)) :=
    ⟨fun k a z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul s m => exact congrArg (· ⊗ₜ[A_H] m) (smul_comm k a s)
      | add x y hx hy => simp [smul_add, hx, hy]⟩
  have hsub (w : S ⊗[R] A_H) :
      eCancel (eInv.toEquiv (TensorProduct.comm R S A_H w) : S ⊗[A_H] (A_H ⊗[R] S)) =
        (TensorProduct.comm R S S).symm (ι w) := by
    induction w using TensorProduct.inductionOn with
    | tmul s a =>
      rw [TensorProduct.comm_tmul]
      have hcoe : (eInv.toEquiv (a ⊗ₜ[R] s) : S ⊗[A_H] (A_H ⊗[R] S)) =
          (1 : S) ⊗ₜ[A_H] (a ⊗ₜ[R] s) :=
        TauCeti.MulSemiringAction.coe_invariantsBaseChangeEquiv_apply hex (a ⊗ₜ[R] s)
      rw [hcoe]
      simp [eCancel, ι, fixedPointsTensorInclusion, Algebra.smul_def, mul_comm]
    | add u v hu hv =>
      have hcomm_add : TensorProduct.comm R S A_H (u + v) =
          TensorProduct.comm R S A_H u + TensorProduct.comm R S A_H v := map_add _ u v
      have hinv_add : eInv.toEquiv (TensorProduct.comm R S A_H (u + v)) =
          eInv.toEquiv (TensorProduct.comm R S A_H u) +
            eInv.toEquiv (TensorProduct.comm R S A_H v) := by
        rw [hcomm_add]
        exact LinearEquiv.map_add eInv _ _
      have hval := congrArg
        (fun z : (Representation.ofDistribMulAction A_H H (S ⊗[A_H] (A_H ⊗[R] S))).invariants ↦
          eCancel (z : S ⊗[A_H] (A_H ⊗[R] S))) hinv_add
      rw [hval, Submodule.coe_add, map_add, hu, hv, ← map_add, ← map_add]
  refine ⟨fun x y hxy ↦ ?_, fun f ↦ ?_⟩
  · have hγeq : TauCeti.Algebra.IsFiniteEtaleTorsor.galoisMap G R S (ι x) =
        TauCeti.Algebra.IsFiniteEtaleTorsor.galoisMap G R S (ι y) := funext fun g ↦
      congr_fun hxy (QuotientGroup.mk g)
    have hcomm : (TensorProduct.comm R S S).symm (ι x) = (TensorProduct.comm R S S).symm (ι y) :=
      congrArg (TensorProduct.comm R S S).symm
        ((TauCeti.Algebra.IsFiniteEtaleTorsor.galoisMap G R S).injective hγeq)
    have heq' : eInv.toEquiv (TensorProduct.comm R S A_H x) =
        eInv.toEquiv (TensorProduct.comm R S A_H y) :=
      Subtype.ext (eCancel.injective (by rw [hsub x, hsub y, hcomm]))
    exact (TensorProduct.comm R S A_H).injective (eInv.toEquiv.injective heq')
  · let fG : G → S := fun g ↦ f (QuotientGroup.mk g)
    obtain ⟨w, hw⟩ := (TauCeti.Algebra.IsFiniteEtaleTorsor.galoisMap G R S).surjective fG
    let w' : S ⊗[A_H] (A_H ⊗[R] S) := eCancel.symm ((TensorProduct.comm R S S).symm w)
    have hv : (TensorProduct.comm R S S) (eCancel w') = w := by simp [w']
    have hw'_inv : ∀ k : H, k • w' = w' := fun k ↦ by
      apply eCancel.injective
      apply (TensorProduct.comm R S S).injective
      apply (TauCeti.Algebra.IsFiniteEtaleTorsor.galoisMap G R S).injective
      have hcomm : (TensorProduct.comm R S S) (eCancel (k • w')) =
          Algebra.TensorProduct.map (AlgHom.id R S) (MulSemiringAction.toAlgHom R S k.val) w := by
        rw [← hv]
        clear hv hw fG
        induction w' using TensorProduct.inductionOn with
        | tmul s' u =>
          induction u using TensorProduct.inductionOn with
          | tmul a s =>
            have hk : (k.val : G) • (a : S) = a := a.property k
            simp [eCancel, Algebra.smul_def, smul_tmul', smul_mul', hk, Subgroup.smul_def]
          | add u₁ u₂ hu₁ hu₂ =>
            simp only [tmul_add, smul_add, map_add] at hu₁ hu₂ ⊢
            rw [hu₁, hu₂]
        | add x y hx hy =>
          simp only [smul_add, map_add] at hx hy ⊢
          rw [hx, hy]
      rw [hcomm, hv]
      ext g
      rw [TauCeti.Algebra.IsFiniteEtaleTorsor.coe_galoisMap,
        TauCeti.MulSemiringAction.tensorToPi_map_toAlgHom]
      have hwg : TauCeti.MulSemiringAction.tensorToPi R S G w g = fG g := by
        rw [← TauCeti.Algebra.IsFiniteEtaleTorsor.coe_galoisMap, hw]
      have hwgk : TauCeti.MulSemiringAction.tensorToPi R S G w (g * k.val) = fG (g * k.val) := by
        rw [← TauCeti.Algebra.IsFiniteEtaleTorsor.coe_galoisMap, hw]
      rw [hwg, hwgk]
      simp [fG]
    obtain ⟨u, hu⟩ := eInv.toEquiv.surjective ⟨w', (Representation.mem_invariants _ w').mpr hw'_inv⟩
    refine ⟨(TensorProduct.comm R S A_H).symm u, funext fun q ↦ ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hu' : ι ((TensorProduct.comm R S A_H).symm u) = w := by
      have h1 : eCancel (eInv.toEquiv u : S ⊗[A_H] (A_H ⊗[R] S)) = eCancel w' :=
        congrArg eCancel (congrArg Subtype.val hu)
      nth_rw 1 [← (TensorProduct.comm R S A_H).apply_symm_apply u] at h1
      rw [hsub ((TensorProduct.comm R S A_H).symm u)] at h1
      simpa [w'] using congrArg (TensorProduct.comm R S S) h1
    change TauCeti.Algebra.IsFiniteEtaleTorsor.galoisMap G R S
      (ι ((TensorProduct.comm R S A_H).symm u)) g = f (QuotientGroup.mk g)
    rw [hu', hw]

attribute [local instance] Algebra.TensorProduct.rightMulSemiringAction in
/-- **Chase--Harrison--Rosenberg Theorem 2.2 (quotient permanence).** If `S` is a finite étale
`G`-torsor over `R` and `H ⊴ G` is a normal subgroup, then `FixedPoints.subalgebra R S H` is a
finite étale `(G ⧸ H)`-torsor over `R`. -/
theorem isFiniteEtaleTorsor_quotient_fixedPoints [h : TauCeti.Algebra.IsFiniteEtaleTorsor G R S]
    (H : Subgroup G) [H.Normal] :
    TauCeti.Algebra.IsFiniteEtaleTorsor (G ⧸ H) R (FixedPoints.subalgebra R S H) := by
  have := h.faithfullyFlat
  let e : S ⊗[R] FixedPoints.subalgebra R S H ≃ₐ[S] ((G ⧸ H) → S) :=
    AlgEquiv.ofBijective (tensorFixedPointsAlgHom G R S H)
      (tensorFixedPointsAlgHom_bijective H)
  refine TauCeti.Algebra.IsFiniteEtaleTorsor.of_baseChange_algEquiv_pi (A := R)
    (G := G ⧸ H) (B := FixedPoints.subalgebra R S H) S e fun q z k ↦ ?_
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [smul_add, map_add, Pi.add_apply, hx, hy, ← Pi.add_apply, ← map_add]
  | tmul s a =>
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨h', rfl⟩ := QuotientGroup.mk_surjective k
    have hsmul : (QuotientGroup.mk (s := H) g • a : FixedPoints.subalgebra R S H).val = g • a.val :=
      rfl
    change tensorFixedPointsAlgHom G R S H
        (s ⊗ₜ[R] (QuotientGroup.mk (s := H) g • a)) (QuotientGroup.mk (s := H) h') =
      tensorFixedPointsAlgHom G R S H
        (s ⊗ₜ[R] a) (QuotientGroup.mk (s := H) h' * QuotientGroup.mk (s := H) g)
    rw [← QuotientGroup.mk_mul, tensorFixedPointsAlgHom_mk_tmul, tensorFixedPointsAlgHom_mk_tmul,
      hsmul, mul_smul]

end Permanence

/-! ### 4. Semilocal Normal Basis Theorem (Chase--Harrison--Rosenberg Theorem 4.2(c)) -/

section SemilocalNormalBasis

attribute [local instance] Algebra.TensorProduct.rightMulSemiringAction

private theorem map_mem_ideal_of_mem_smul_top {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (I : Ideal R) (f : M →ₗ[R] R) {x : M} (hx : x ∈ I • (⊤ : Submodule R M)) :
    f x ∈ I :=
  Submodule.smul_induction_on hx
    (fun r hr y _ ↦ by simpa [smul_eq_mul] using I.mul_mem_right (f y) hr)
    fun _ _ hx hy ↦ by simpa using I.add_mem hx hy

/-- Auxiliary field-case lemma: over a field `k`, every finite étale `G`-torsor `S` admits a
normal basis generator. -/
theorem exists_normalBasis_of_field {G k S : Type*} [Group G] [Finite G] [Field k] [CommRing S]
    [Algebra k S] [MulSemiringAction G S] [SMulCommClass G k S]
    [h : TauCeti.Algebra.IsFiniteEtaleTorsor G k S] :
    ∃ x : S, IsNormalBasisGenerator G k S x := by
  classical
  have := Fintype.ofFinite G
  have := h.etale
  have := h.finite
  have := h.faithfullyFlat
  have : IsArtinianRing S := isArtinian_of_tower k inferInstance
  have : IsReduced S := Algebra.FormallyUnramified.isReduced_of_field k S
  have : Nontrivial S := (FaithfulSMul.algebraMap_injective k S).nontrivial
  obtain ⟨m₀⟩ := (inferInstance : Nonempty (MaximalSpectrum S))
  let L := S ⧸ m₀.asIdeal
  let H := MulAction.stabilizer G m₀.asIdeal
  let ρ : H →* (L ≃ₐ[k] L) :=
    { toFun := fun g ↦ AlgEquiv.ofCommutes
        (e := (Ideal.Quotient.stabilizerHom m₀.asIdeal (⊥ : Ideal k) G g).toRingEquiv)
        fun a ↦ (Ideal.Quotient.stabilizerHom m₀.asIdeal (⊥ : Ideal k) G g).commutes
          (Ideal.Quotient.mk ⊥ a)
      map_one' := by ext y; simp
      map_mul' := fun g₁ g₂ ↦ by ext y; simp }
  let : MulSemiringAction H L := MulSemiringAction.compHom L ρ
  have hρ_apply (g : H) (s : S) :
      g • Ideal.Quotient.mk m₀.asIdeal s = Ideal.Quotient.mk m₀.asIdeal (g.val • s) := rfl
  obtain ⟨-, hinvS, hfreeS⟩ := TauCeti.Algebra.isFiniteEtaleTorsor_iff.mp h
  have hfaithHL : FaithfulSMul H L := ⟨fun {g₁ g₂} hg ↦ by
    by_contra hne
    have hne' : (g₂⁻¹ * g₁).val ≠ 1 := fun h1 ↦ hne (Subtype.ext (inv_mul_eq_one.mp h1).symm)
    have hle : Ideal.span (Set.range fun s : S ↦ (g₂⁻¹ * g₁).val • s - s) ≤ m₀.asIdeal := by
      rw [Ideal.span_le]
      rintro _ ⟨s, rfl⟩
      rw [SetLike.mem_coe, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero,
        ← hρ_apply (g₂⁻¹ * g₁) s, mul_smul, inv_smul_eq_iff, hg (Ideal.Quotient.mk m₀.asIdeal s)]
    rw [hfreeS _ hne'] at hle
    exact m₀.isMaximal.ne_top (top_le_iff.mp hle)⟩
  let ePi : S ≃ₐ[k] ∀ m : MaximalSpectrum S, S ⧸ m.asIdeal :=
    (IsArtinianRing.equivPi S).restrictScalars k
  have hePi (s : S) (m : MaximalSpectrum S) : ePi s m = Ideal.Quotient.mk m.asIdeal s := rfl
  have hinvHL : Algebra.IsInvariant k L H := ⟨fun z hz ↦ by
    let b : S := ePi.symm (Pi.single m₀ z)
    have hbm₀ : Ideal.Quotient.mk m₀.asIdeal b = z := by
      rw [← hePi, AlgEquiv.apply_symm_apply, Pi.single_eq_same]
    have hbne {I : Ideal S} [I.IsMaximal] (hI : I ≠ m₀.asIdeal) : b ∈ I := by
      have hm : (⟨I, inferInstance⟩ : MaximalSpectrum S) ≠ m₀ :=
        fun h ↦ hI (congrArg MaximalSpectrum.asIdeal h)
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change ePi b ⟨I, inferInstance⟩ = 0
      rw [AlgEquiv.apply_symm_apply, Pi.single_eq_of_ne hm]
    have hbH (h' : H) : h'.val • b = b := by
      apply ePi.injective
      ext m
      rw [hePi, hePi]
      by_cases hm : m = m₀
      · subst hm; rw [← hρ_apply h' b, hbm₀, hz h']
      · have hne : h'.val⁻¹ • m.asIdeal ≠ m₀.asIdeal := fun heq ↦
          hm (MaximalSpectrum.ext (by
            have h1 := congrArg (h'.val • ·) heq
            simpa [MulAction.mem_stabilizer_iff.mp h'.property] using h1))
        have hmem : b ∈ h'.val⁻¹ • m.asIdeal :=
          @hbne (h'.val⁻¹ • m.asIdeal) (m.isMaximal.smul h'.val⁻¹) hne
        rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv] at hmem
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr hmem).trans
          (Ideal.Quotient.eq_zero_iff_mem.mpr (hbne fun h ↦ hm (MaximalSpectrum.ext h))).symm
    let sumCoset : S := ∑ q : G ⧸ H, q.out • b
    have hsum_inv : ∀ g : G, g • sumCoset = sumCoset := fun g ↦ by
      rw [Finset.smul_sum]
      refine Fintype.sum_equiv (MulAction.toPerm g) _ _ fun q ↦ ?_
      obtain ⟨k, hk⟩ := quotientGroup_eq_out_mul H (g * q.out)
      have hqout : QuotientGroup.mk (s := H) (g * q.out) = g • q := by
        obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
        have hr : QuotientGroup.mk (s := H) (QuotientGroup.mk (s := H) r).out =
            QuotientGroup.mk (s := H) r := Quotient.out_eq' _
        simp
      calc g • (q.out • b) = (g * q.out) • b := (mul_smul g q.out b).symm
        _ = ((QuotientGroup.mk (s := H) (g * q.out)).out * k.val) • b := by nth_rw 1 [hk]
        _ = (QuotientGroup.mk (s := H) (g * q.out)).out • (k.val • b) := mul_smul _ _ _
        _ = (g • q).out • b := by rw [hbH k, hqout]
    obtain ⟨a, ha⟩ := hinvS.isInvariant sumCoset hsum_inv
    refine ⟨a, ?_⟩
    have haL : algebraMap k L a = Ideal.Quotient.mk m₀.asIdeal sumCoset := by
      rw [← ha]; rfl
    rw [haL, map_sum, Finset.sum_eq_single (QuotientGroup.mk (s := H) (1 : G))]
    · have h1 : (QuotientGroup.mk (s := H) (1 : G)).out ∈ H := by
        simp
      rw [hbH ⟨_, h1⟩, hbm₀]
    · intro q _ hq
      have hq_not : q.out ∉ H := fun hmem ↦ by
        apply hq
        rw [← Quotient.out_eq' q]
        exact (QuotientGroup.eq (s := H)).mpr (by simpa using H.inv_mem hmem)
      have hne : q.out⁻¹ • m₀.asIdeal ≠ m₀.asIdeal := fun heq ↦
        hq_not (H.inv_mem_iff.mp (MulAction.mem_stabilizer_iff.mpr heq))
      have hmem : b ∈ q.out⁻¹ • m₀.asIdeal :=
        @hbne (q.out⁻¹ • m₀.asIdeal) (m₀.isMaximal.smul q.out⁻¹) hne
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv] at hmem
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    · simp⟩
  let : Field L := Ideal.Quotient.field m₀.asIdeal
  have : SMulCommClass H k L :=
    ⟨fun g c z ↦ by
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [hρ_apply g s]
      change g • Ideal.Quotient.mk m₀.asIdeal (c • s) =
        Ideal.Quotient.mk m₀.asIdeal (c • (g.val • s))
      rw [hρ_apply g (c • s), smul_comm]⟩
  have : IsGaloisGroup H k L := ⟨hfaithHL, inferInstance, hinvHL⟩
  have : IsGalois k L := IsGaloisGroup.isGalois H k L
  have : FiniteDimensional k L := IsGaloisGroup.finiteDimensional H k L
  let y₀ : L := IsGalois.normalBasis k L 1
  have hy₀_span : Submodule.span k (Set.range fun h' : H ↦ h' • y₀) = ⊤ := by
    have heq : (Set.range fun h' : H ↦ h' • y₀) =
        Set.range (fun σ : Gal(L/k) ↦ IsGalois.normalBasis k L σ) := by
      ext y
      simp only [Set.mem_range]
      constructor
      · rintro ⟨h', rfl⟩
        exact ⟨IsGaloisGroup.mulEquivAlgEquiv H k L h', by rw [IsGalois.normalBasis_apply]; rfl⟩
      · rintro ⟨σ, rfl⟩
        obtain ⟨h', hh'⟩ := (IsGaloisGroup.mulEquivAlgEquiv H k L).surjective σ
        exact ⟨h', by rw [← hh', IsGalois.normalBasis_apply]; rfl⟩
    rw [heq]
    exact (IsGalois.normalBasis k L).span_eq
  set x : S := ePi.symm (Pi.single m₀ y₀)
  have hxm₀ : Ideal.Quotient.mk m₀.asIdeal x = y₀ := by
    rw [← hePi, AlgEquiv.apply_symm_apply, Pi.single_eq_same]
  have hxne {I : Ideal S} [I.IsMaximal] (hI : I ≠ m₀.asIdeal) : x ∈ I := by
    have hm : (⟨I, inferInstance⟩ : MaximalSpectrum S) ≠ m₀ :=
      fun h ↦ hI (congrArg MaximalSpectrum.asIdeal h)
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change ePi x ⟨I, inferInstance⟩ = 0
    rw [AlgEquiv.apply_symm_apply, Pi.single_eq_of_ne hm]
  have := Fintype.ofFinite (MaximalSpectrum S)
  have hspan : Submodule.span k (Set.range fun g : G ↦ g • x) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro s
    have hs_decomp : s = ∑ m : MaximalSpectrum S, ePi.symm (Pi.single m (ePi s m)) := by
      apply ePi.injective
      ext m'
      simp
    rw [hs_decomp]
    refine Submodule.sum_mem _ fun m _ ↦ ?_
    have hp₀ : (m₀.asIdeal.under k).IsPrime := m₀.isMaximal.isPrime.under k
    have hpm : (m.asIdeal.under k).IsPrime := m.isMaximal.isPrime.under k
    have hunder : m₀.asIdeal.under k = m.asIdeal.under k := by
      rw [Ideal.eq_bot_of_prime (m₀.asIdeal.under k), Ideal.eq_bot_of_prime (m.asIdeal.under k)]
    obtain ⟨g₀, hg₀⟩ := Ideal.exists_smul_eq_of_under_eq k G m₀.asIdeal m.asIdeal hunder
    set u : S := ePi.symm (Pi.single m (ePi s m))
    have hune {I : Ideal S} [I.IsMaximal] (hI : I ≠ m.asIdeal) : u ∈ I := by
      have hm' : (⟨I, inferInstance⟩ : MaximalSpectrum S) ≠ m :=
        fun h ↦ hI (congrArg MaximalSpectrum.asIdeal h)
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change ePi u ⟨I, inferInstance⟩ = 0
      rw [AlgEquiv.apply_symm_apply, Pi.single_eq_of_ne hm']
    let w₀ : L := Ideal.Quotient.mk m₀.asIdeal (g₀⁻¹ • u)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp
      (hy₀_span.symm ▸ Submodule.mem_top (x := w₀))
    have hmatch : g₀⁻¹ • u = ∑ h' : H, c h' • (h'.val • x) := by
      apply ePi.injective
      ext m'
      rw [hePi, map_sum, Finset.sum_apply]
      by_cases hm' : m' = m₀
      · rw [hm']
        have hrhs : (∑ h' : H, ePi (c h' • (h'.val • x)) m₀) = w₀ := by
          rw [← hc]
          refine Finset.sum_congr rfl fun h' _ ↦ ?_
          have hterm : ePi (c h' • (h'.val • x)) m₀ = c h' • ePi (h'.val • x) m₀ :=
            congr_fun (map_smul ePi (c h') (h'.val • x)) m₀
          rw [hterm, hePi, ← hρ_apply h' x, hxm₀]
        rw [hrhs]
      · have hne_g : g₀ • m'.asIdeal ≠ m.asIdeal := fun heq ↦
          hm' (MaximalSpectrum.ext (by
            have h1 := congrArg (g₀⁻¹ • ·) heq
            simpa [inv_smul_eq_iff.mpr hg₀] using h1))
        have humem : u ∈ g₀ • m'.asIdeal :=
          @hune (g₀ • m'.asIdeal) (m'.isMaximal.smul g₀) hne_g
        rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem] at humem
        have hlhs : Ideal.Quotient.mk m'.asIdeal (g₀⁻¹ • u) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr humem
        rw [hlhs]
        symm
        refine Finset.sum_eq_zero fun h' _ ↦ ?_
        have hne_h : h'.val⁻¹ • m'.asIdeal ≠ m₀.asIdeal := fun heq ↦
          hm' (MaximalSpectrum.ext (by
            have h1 := congrArg (h'.val • ·) heq
            simpa [MulAction.mem_stabilizer_iff.mp h'.property] using h1))
        have hxmem : x ∈ h'.val⁻¹ • m'.asIdeal :=
          @hxne (h'.val⁻¹ • m'.asIdeal) (m'.isMaximal.smul h'.val⁻¹) hne_h
        rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv] at hxmem
        have hterm : ePi (c h' • (h'.val • x)) m' = c h' • ePi (h'.val • x) m' :=
          congr_fun (map_smul ePi (c h') (h'.val • x)) m'
        rw [hterm, hePi, Ideal.Quotient.eq_zero_iff_mem.mpr hxmem, smul_zero]
    have hu_eq : u = ∑ h' : H, c h' • ((g₀ * h'.val) • x) := by
      calc u = g₀ • (g₀⁻¹ • u) := by simp
        _ = g₀ • ∑ h' : H, c h' • (h'.val • x) := by rw [hmatch]
        _ = ∑ h' : H, c h' • ((g₀ * h'.val) • x) := by
          simp only [Finset.smul_sum, smul_comm g₀ (c _), mul_smul]
    rw [hu_eq]
    exact Submodule.sum_mem _ fun h' _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨g₀ * h'.val, rfl⟩)
  refine ⟨x, ?_, hspan⟩
  refine linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge ?_
  rw [Fintype.card_eq_nat_card, finrank_eq_card_of_isFiniteEtaleTorsor (G := G) (R := k) (S := S)]

/-- **Chase--Harrison--Rosenberg Theorem 4.2(c).** If `R` is a semilocal commutative ring
(`Finite (MaximalSpectrum R)`) and `S` is a finite étale `G`-torsor over `R`, then `S` admits a
normal basis generator over `R`. -/
theorem exists_normalBasis_of_finite_maximals {G R S : Type*} [Group G] [Finite G] [CommRing R]
    [Finite (MaximalSpectrum R)] [CommRing S] [Algebra R S] [MulSemiringAction G S]
    [SMulCommClass G R S] [h : TauCeti.Algebra.IsFiniteEtaleTorsor G R S] :
    ∃ x : S, IsNormalBasisGenerator G R S x := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite (MaximalSpectrum R)
  have := h.finite
  have : Module.Projective R S := projective_of_isFiniteEtaleTorsor (G := G) (R := R) (S := S)
  let J : Ideal R := Ring.jacobson R
  have hJ_eq : J = ⨅ m : MaximalSpectrum R, m.asIdeal := by
    rw [show J = Ring.jacobson R from rfl, Ring.jacobson_eq_sInf_isMaximal,
      ← MaximalSpectrum.range_asIdeal, sInf_range]
  have hcoprime : Pairwise (Function.onFun IsCoprime (fun m : MaximalSpectrum R ↦ m.asIdeal)) :=
    fun _ _ hne ↦ MaximalSpectrum.isCoprime_of_ne hne
  have hNB_m (m : MaximalSpectrum R) :
      ∃ y : (R ⧸ m.asIdeal) ⊗[R] S,
        IsNormalBasisGenerator G (R ⧸ m.asIdeal) ((R ⧸ m.asIdeal) ⊗[R] S) y := by
    let : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
    exact exists_normalBasis_of_field (G := G) (k := R ⧸ m.asIdeal) (S := (R ⧸ m.asIdeal) ⊗[R] S)
  choose y hy using hNB_m
  have hy_tmul (m : MaximalSpectrum R) : ∃ s : S, (1 : R ⧸ m.asIdeal) ⊗ₜ[R] s = y m := by
    let q := TensorProduct.quotTensorEquivQuotSMul S m.asIdeal
    obtain ⟨s, hs⟩ := Submodule.mkQ_surjective _ (q (y m))
    refine ⟨s, q.injective ?_⟩
    rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul]
    exact hs
  choose s hs using hy_tmul
  have he_m (m : MaximalSpectrum R) : ∃ em : R,
      ∀ m' : MaximalSpectrum R, Ideal.Quotient.mk m'.asIdeal em = if m' = m then 1 else 0 := by
    obtain ⟨em, hem⟩ := Ideal.pi_quotient_surjective hcoprime (Pi.single m (1 : R ⧸ m.asIdeal))
    refine ⟨em, fun m' ↦ ?_⟩
    by_cases h' : m' = m
    · subst h'
      simpa using hem m'
    · simpa [Pi.single_eq_of_ne h', h'] using hem m'
  choose em hem using he_m
  let x : S := ∑ m : MaximalSpectrum R, em m • s m
  have hx_fiber (m : MaximalSpectrum R) : (1 : R ⧸ m.asIdeal) ⊗ₜ[R] x = y m := by
    simp only [x, tmul_sum]
    have hterm (m' : MaximalSpectrum R) :
        (1 : R ⧸ m.asIdeal) ⊗ₜ[R] (em m' • s m') =
          (if m = m' then (1 : R ⧸ m.asIdeal) ⊗ₜ[R] s m' else 0) := by
      rw [← smul_tmul, Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq, hem m' m]
      split_ifs <;> simp
    simp_rw [hterm]
    simp [Finset.sum_ite_eq, hs m]
  refine ⟨x, ?_⟩
  rw [isNormalBasisGenerator_iff_bijective_groupAlgebraEval]
  let φ : MonoidAlgebra R G →ₗ[R] S := groupAlgebraEval G R S x
  have hsurj_mod : Function.Surjective ((J • (⊤ : Submodule R S)).mkQ ∘ₗ φ) := by
    intro z
    obtain ⟨s₀, rfl⟩ := Submodule.mkQ_surjective _ z
    have hcoeff_m (m : MaximalSpectrum R) :
        ∃ c : G → R ⧸ m.asIdeal,
          (1 : R ⧸ m.asIdeal) ⊗ₜ[R] s₀ = ∑ g : G, c g • (g • y m) := by
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R ⧸ m.asIdeal)).mp
        ((hy m).span_eq_top.symm ▸ Submodule.mem_top)
      exact ⟨c, hc.symm⟩
    choose c hc using hcoeff_m
    have hr_exists (g : G) :
        ∃ r : R, ∀ m : MaximalSpectrum R, Ideal.Quotient.mk m.asIdeal r = c m g :=
      Ideal.pi_quotient_surjective hcoprime fun m ↦ c m g
    choose r hr using hr_exists
    let u : MonoidAlgebra R G := ∑ g : G, MonoidAlgebra.single g (r g)
    refine ⟨u, ?_⟩
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    have hmod_m (m : MaximalSpectrum R) : (1 : R ⧸ m.asIdeal) ⊗ₜ[R] (φ u - s₀) = 0 := by
      have hφu : φ u = ∑ g : G, r g • (g • x) := by simp [φ, u, map_sum]
      rw [tmul_sub, sub_eq_zero, hc m, hφu, tmul_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      have hsmul_tmul : c m g ⊗ₜ[R] (g • x) = c m g • ((1 : R ⧸ m.asIdeal) ⊗ₜ[R] (g • x)) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have hg_tmul : (1 : R ⧸ m.asIdeal) ⊗ₜ[R] (g • x) = g • ((1 : R ⧸ m.asIdeal) ⊗ₜ[R] x) := by
        rw [Algebra.TensorProduct.rightMulSemiringAction_smul_def]
        simp
      rw [← smul_tmul, Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq, hr g m,
        hsmul_tmul, hg_tmul, hx_fiber m]
    have hmem_m (m : MaximalSpectrum R) : φ u - s₀ ∈ m.asIdeal • (⊤ : Submodule R S) := by
      have hq := congrArg (TensorProduct.quotTensorEquivQuotSMul S m.asIdeal) (hmod_m m)
      rwa [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, map_zero,
        Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨σ, hσ⟩ := (inferInstance : Module.Projective R S).out
    have hcoeff_J (z' : S) : σ (φ u - s₀) z' ∈ J := by
      rw [hJ_eq]
      exact Ideal.mem_iInf.mpr fun m ↦
        map_mem_ideal_of_mem_smul_top m.asIdeal
          ((FunLike.evalLinearMap R (S →₀ R) z').comp σ) (hmem_m m)
    rw [← hσ (φ u - s₀), Finsupp.linearCombination_apply, Finsupp.sum]
    exact Submodule.sum_mem _ fun z' _ ↦ Submodule.smul_mem_smul (hcoeff_J z') Submodule.mem_top
  have hsurj : Function.Surjective φ :=
    LinearMap.surjective_of_surjective_comp_mkQ φ J le_rfl hsurj_mod
  refine ⟨LinearMap.ker_eq_bot.mp ?_, hsurj⟩
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective φ (LinearMap.range_eq_top.mpr hsurj)
  let K : Submodule R (MonoidAlgebra R G) := LinearMap.ker φ
  let q : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G := LinearMap.id - σ ∘ₗ φ
  have hK_range : K = LinearMap.range q := by
    ext w
    simp only [K, q, LinearMap.mem_ker, LinearMap.mem_range, LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.comp_apply]
    refine ⟨fun hw ↦ ⟨w, by simp [hw]⟩, ?_⟩
    rintro ⟨v, rfl⟩
    have hφσ : φ (σ (φ v)) = φ v := DFunLike.congr_fun hσ (φ v)
    simp [hφσ]
  have hK_fg : K.FG := by
    rw [hK_range, ← Submodule.map_top]
    have : Module.Finite R (MonoidAlgebra R G) := Module.Finite.of_basis (MonoidAlgebra.basis G R)
    exact Module.Finite.fg_top.map q
  have hK_le : K ≤ J • K := by
    intro v hv
    have hv_ker : φ v = 0 := hv
    have hv_in_J : v ∈ J • (⊤ : Submodule R (MonoidAlgebra R G)) := by
      have hv_coeff (m : MaximalSpectrum R) (g : G) : v.coeff g ∈ m.asIdeal := by
        let ψm := groupAlgebraEval G (R ⧸ m.asIdeal) ((R ⧸ m.asIdeal) ⊗[R] S)
          ((1 : R ⧸ m.asIdeal) ⊗ₜ[R] x)
        have hψm_inj : Function.Injective ψm := by
          have := (isNormalBasisGenerator_iff_bijective_groupAlgebraEval
            (G := G) (R := R ⧸ m.asIdeal) (S := (R ⧸ m.asIdeal) ⊗[R] S) (y m)).mp (hy m)
          simpa [ψm, hx_fiber m] using this.1
        have h0 : ψm (baseChangeMonoidAlgebraEquiv G R (R ⧸ m.asIdeal)
            ((1 : R ⧸ m.asIdeal) ⊗ₜ[R] v)) = 0 := by
          have hcomp := congrArg
            (· (baseChangeMonoidAlgebraEquiv G R (R ⧸ m.asIdeal) ((1 : R ⧸ m.asIdeal) ⊗ₜ[R] v)))
            (baseChange_groupAlgebraEval_comp (G := G) (R := R) (S := S) (R ⧸ m.asIdeal) x)
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            LinearEquiv.symm_apply_apply,
            LinearMap.baseChange_tmul] at hcomp
          rw [← hcomp]
          change (1 : R ⧸ m.asIdeal) ⊗ₜ[R] φ v = 0
          rw [hv_ker, tmul_zero]
        have h1 : (1 : R ⧸ m.asIdeal) ⊗ₜ[R] v = 0 :=
          (baseChangeMonoidAlgebraEquiv G R (R ⧸ m.asIdeal)).injective
            (by rw [map_zero]; exact hψm_inj h0)
        have hmem : v ∈ m.asIdeal • (⊤ : Submodule R (MonoidAlgebra R G)) := by
          have hq := congrArg (TensorProduct.quotTensorEquivQuotSMul (MonoidAlgebra R G) m.asIdeal)
            h1
          rwa [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, map_zero,
            Submodule.Quotient.mk_eq_zero] at hq
        exact map_mem_ideal_of_mem_smul_top m.asIdeal
          ((FunLike.evalLinearMap R (G →₀ R) g).comp
            (MonoidAlgebra.coeffLinearEquiv R).toLinearMap) hmem
      have hv_sum : v = ∑ g : G, v.coeff g • MonoidAlgebra.single g (1 : R) := by
        ext g
        simp [MonoidAlgebra.smul_single]
      rw [hv_sum]
      refine Submodule.sum_mem _ fun g _ ↦ Submodule.smul_mem_smul ?_ Submodule.mem_top
      rw [hJ_eq]
      exact Ideal.mem_iInf.mpr fun m ↦ hv_coeff m g
    have hqv : q v = v := by simp [q, hv_ker]
    rw [← hqv, hK_range, ← Submodule.map_top, ← Submodule.map_smul'']
    exact Submodule.mem_map_of_mem hv_in_J
  exact Submodule.eq_bot_of_le_smul_of_le_jacobson J K hK_fg hK_le le_rfl

end SemilocalNormalBasis

/-! ### 5. The Resolvent Criterion (Mazur 2001, Proposition 1) -/

section Resolvent

variable (G S : Type*) [Group G] [Fintype G] [CommRing S] [MulSemiringAction G S]

/-- The *Mazur resolvent* of `x : S` in the group algebra `MonoidAlgebra S G`, defined by
`∑ g : G, MonoidAlgebra.single g⁻¹ (g • x)`. -/
noncomputable def resolvent (x : S) : MonoidAlgebra S G :=
  ∑ g : G, MonoidAlgebra.single g⁻¹ (g • x)

theorem resolvent_def (x : S) :
    resolvent G S x = ∑ g : G, MonoidAlgebra.single g⁻¹ (g • x) := by
  with_unfolding_all rfl

variable {G S}

@[simp, grind =]
theorem coeff_resolvent (x : S) (g : G) : (resolvent G S x).coeff g = g⁻¹ • x := by
  classical
  let cg : MonoidAlgebra S G →ₗ[S] S :=
    (FunLike.evalLinearMap S (G →₀ S) g).comp (MonoidAlgebra.coeffLinearEquiv S).toLinearMap
  change cg (resolvent G S x) = g⁻¹ • x
  rw [resolvent_def, map_sum]
  rw [Finset.sum_eq_single g⁻¹]
  · simp [cg]
  · intro b _ hb
    have hne : b⁻¹ ≠ g := fun heq ↦ hb (inv_injective (heq.trans (inv_inv g).symm))
    simp [cg, Finsupp.single_eq_of_ne (Ne.symm hne)]
  · simp

/-- **Mazur (2001), Proposition 1.** In a finite étale `G`-torsor `S` over `R`, an element `x : S`
is a normal basis generator over `R` if and only if its resolvent `resolvent G S x` is a unit in
the group algebra `MonoidAlgebra S G`. -/
theorem isNormalBasisGenerator_iff_isUnit_resolvent {R : Type*} [CommRing R] [Algebra R S]
    [SMulCommClass G R S] [h : TauCeti.Algebra.IsFiniteEtaleTorsor G R S] (x : S) :
    IsNormalBasisGenerator G R S x ↔ IsUnit (resolvent G S x) := by
  classical
  have := h.faithfullyFlat
  rw [isNormalBasisGenerator_iff_bijective_groupAlgebraEval,
    ← Module.FaithfullyFlat.lTensor_bijective_iff_bijective R S (groupAlgebraEval G R S x),
    ← LinearMap.baseChange_eq_lTensor]
  let eL : MonoidAlgebra S G ≃ₗ[S] S ⊗[R] MonoidAlgebra R G :=
    (baseChangeMonoidAlgebraEquiv G R S).symm
  let eR : (G → S) ≃ₗ[S] MonoidAlgebra S G :=
    { toFun := fun f ↦ ∑ h : G, MonoidAlgebra.single h (f h⁻¹)
      invFun := fun a k ↦ a.coeff k⁻¹
      map_add' := fun f₁ f₂ ↦ by simp [Finset.sum_add_distrib, MonoidAlgebra.single_add]
      map_smul' := fun s f ↦ by simp [Finset.smul_sum, MonoidAlgebra.smul_single]
      left_inv := fun f ↦ funext fun k ↦ by
        let ck : MonoidAlgebra S G →ₗ[S] S :=
          (FunLike.evalLinearMap S (G →₀ S) k⁻¹).comp
            (MonoidAlgebra.coeffLinearEquiv S).toLinearMap
        dsimp only [LinearEquiv.coe_mk, Equiv.coe_fn_mk]
        change ck (∑ h : G, MonoidAlgebra.single h (f h⁻¹)) = f k
        rw [map_sum, Finset.sum_eq_single k⁻¹]
        · simp [ck]
        · intro b _ hb
          simp [ck, Finsupp.single_eq_of_ne (Ne.symm hb)]
        · simp
      right_inv := fun a ↦ by
        ext h
        let ch : MonoidAlgebra S G →ₗ[S] S :=
          (FunLike.evalLinearMap S (G →₀ S) h).comp
            (MonoidAlgebra.coeffLinearEquiv S).toLinearMap
        dsimp only [LinearEquiv.coe_mk, Equiv.coe_fn_mk]
        change ch (∑ k : G, MonoidAlgebra.single k (a.coeff k⁻¹⁻¹)) = a.coeff h
        rw [map_sum, Finset.sum_eq_single h]
        · simp [ch]
        · intro b _ hb
          simp [ch, Finsupp.single_eq_of_ne (Ne.symm hb)]
        · simp }
  let Φ : MonoidAlgebra S G →ₗ[S] MonoidAlgebra S G :=
    eR ∘ₗ (TauCeti.Algebra.IsFiniteEtaleTorsor.galoisMap G R S).toLinearMap ∘ₗ
      ((groupAlgebraEval G R S x).baseChange S) ∘ₗ eL.toLinearMap
  have hΦ : Φ = LinearMap.mulRight S (resolvent G S x) := by
    refine MonoidAlgebra.lhom_ext' fun g ↦ LinearMap.ext fun s ↦ ?_
    ext h
    let ch : MonoidAlgebra S G →ₗ[S] S :=
      (FunLike.evalLinearMap S (G →₀ S) h).comp (MonoidAlgebra.coeffLinearEquiv S).toLinearMap
    have hch (a : MonoidAlgebra S G) : a.coeff h = ch a := rfl
    have hrhs :
        ((LinearMap.mulRight S (resolvent G S x) ∘ₗ MonoidAlgebra.lsingle (R := S) g) s).coeff h =
          s * (g⁻¹ * h)⁻¹ • x := by
      rw [LinearMap.comp_apply, LinearMap.mulRight_apply, MonoidAlgebra.lsingle_apply,
        MonoidAlgebra.coeff_single_mul_apply, coeff_resolvent]
    rw [hrhs, hch]
    simp only [Φ, eL, eR, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      MonoidAlgebra.lsingle_apply,
      baseChangeMonoidAlgebraEquiv_symm_single, LinearMap.baseChange_tmul, groupAlgebraEval_single,
      one_smul, AlgEquiv.toLinearMap_apply, TauCeti.Algebra.IsFiniteEtaleTorsor.galoisMap_tmul,
      LinearMap.coe_mk, AddHom.coe_mk, map_sum]
    rw [Finset.sum_eq_single h]
    · simp [ch, mul_inv_rev, mul_smul]
    · intro k _ hk
      simp [ch, Finsupp.single_eq_of_ne (Ne.symm hk)]
    · simp
  have hbij_Φ : Function.Bijective Φ ↔
      Function.Bijective ((groupAlgebraEval G R S x).baseChange S) := by
    rw [← Function.Bijective.of_comp_iff _ eL.bijective,
      ← Function.Bijective.of_comp_iff'
        ((TauCeti.Algebra.IsFiniteEtaleTorsor.galoisMap G R S).toEquiv.trans eR.toEquiv).bijective]
    exact Iff.rfl
  rw [← hbij_Φ, hΦ]
  constructor
  · intro hbij
    obtain ⟨u, hu⟩ := hbij.2 1
    rw [LinearMap.mulRight_apply] at hu
    have hyu : resolvent G S x * u = 1 := hbij.1 <| by
      change (resolvent G S x * u) * resolvent G S x = 1 * resolvent G S x
      rw [mul_assoc, hu, mul_one, one_mul]
    exact ⟨⟨resolvent G S x, u, hyu, hu⟩, rfl⟩
  · rintro ⟨u, hu⟩
    refine ⟨Function.LeftInverse.injective
        (g := LinearMap.mulRight S ((u⁻¹ : (MonoidAlgebra S G)ˣ) : MonoidAlgebra S G))
        fun a ↦ by simp [← hu, mul_assoc],
      Function.RightInverse.surjective
        (g := LinearMap.mulRight S ((u⁻¹ : (MonoidAlgebra S G)ˣ) : MonoidAlgebra S G))
        fun a ↦ by simp [← hu, mul_assoc]⟩

end Resolvent

/-! ### 6. Non-Vacuity and Separation Witnesses -/

section Witnesses

section TrivialWitness

attribute [local instance] TauCeti.rightRegularMulSemiringAction

/-- In the trivial finite étale `G`-torsor `G → R` over any commutative ring `R`, the indicator
function `Pi.single 1 1` is a normal basis generator. -/
theorem isNormalBasisGenerator_pi_single_one (G R : Type*) [Group G] [Finite G] [DecidableEq G]
    [CommRing R] :
    IsNormalBasisGenerator G R (G → R) (Pi.single (1 : G) (1 : R)) := by
  have := Fintype.ofFinite G
  have horbit : (fun g : G ↦ g • (Pi.single (1 : G) (1 : R) : G → R)) =
      fun g : G ↦ Pi.single g⁻¹ (1 : R) := by
    ext g h
    simp [Pi.single_apply, mul_eq_one_iff_eq_inv]
  let hbasis := Pi.basisFun R G
  have hcomp : (fun g : G ↦ Pi.single g⁻¹ (1 : R)) = (⇑hbasis) ∘ Equiv.inv G := by
    ext g h
    simp [hbasis, Pi.basisFun_apply]
  rw [isNormalBasisGenerator_iff, horbit, hcomp, Set.range_comp, (Equiv.inv G).range_eq_univ,
    Set.image_univ]
  exact ⟨hbasis.linearIndependent.comp _ (Equiv.inv G).injective, hbasis.span_eq⟩

/-- The resolvent of `Pi.single 1 1` in the trivial torsor `G → R` is a unit in
`MonoidAlgebra (G → R) G`. -/
theorem isUnit_resolvent_pi_single_one (G R : Type*) [Group G] [Fintype G] [DecidableEq G]
    [CommRing R] :
    IsUnit (resolvent G (G → R) (Pi.single (1 : G) (1 : R))) :=
  (isNormalBasisGenerator_iff_isUnit_resolvent (G := G) (R := R) (S := G → R)
    (Pi.single 1 1)).mp (isNormalBasisGenerator_pi_single_one G R)

/-- Over a nonzero ring `R` and nontrivial group `G`, the constant function `1 : G → R` is not a
normal basis generator of the trivial torsor `G → R`, and its resolvent is not a unit. -/
theorem not_isNormalBasisGenerator_const_one (G R : Type*) [Group G] [Fintype G]
    [CommRing R] [Nontrivial R] (hg : ∃ g : G, g ≠ 1) :
    ¬ IsNormalBasisGenerator G R (G → R) (1 : G → R) ∧
      ¬ IsUnit (resolvent G (G → R) (1 : G → R)) := by
  obtain ⟨g, hne⟩ := hg
  have hnot : ¬ IsNormalBasisGenerator G R (G → R) (1 : G → R) := by
    intro hnb
    have heq : (g • (1 : G → R)) = (1 : G) • (1 : G → R) := by ext k; simp
    exact hne (hnb.linearIndependent.injective heq)
  exact ⟨hnot, mt (isNormalBasisGenerator_iff_isUnit_resolvent (R := R) (1 : G → R)).mpr hnot⟩

end TrivialWitness

private def prodSwapRingEquiv (R : Type*) [CommSemiring R] : R × R ≃+* R × R where
  toFun p := (p.2, p.1)
  invFun p := (p.2, p.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private theorem multiplicative_zmod2_eq_or (g : Multiplicative (ZMod 2)) :
    g = 1 ∨ g = Multiplicative.ofAdd 1 :=
  match g with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

/-- Swap action of `Multiplicative (ZMod 2)` on `R × R`, where `Multiplicative.ofAdd 1` exchanges
the two factors. -/
@[instance_reducible]
def prodSwapMulSemiringAction (R : Type*) [CommSemiring R] :
    MulSemiringAction (Multiplicative (ZMod 2)) (R × R) :=
  MulSemiringAction.compHom (R × R)
    { toFun := fun g ↦ if g.toAdd = 0 then RingEquiv.refl (R × R) else prodSwapRingEquiv R
      map_one' := by ext p <;> rfl
      map_mul' := fun g₁ g₂ ↦ by
        rcases multiplicative_zmod2_eq_or g₁ with rfl | rfl <;>
          rcases multiplicative_zmod2_eq_or g₂ with rfl | rfl <;>
          ext p <;> rfl }

/-- The swap action on `R × R` commutes with scalar multiplication by `R`. -/
theorem prodSwapSMulCommClass (R : Type*) [CommSemiring R] :
    @SMulCommClass (Multiplicative (ZMod 2)) R (R × R)
      (prodSwapMulSemiringAction R).toSMul inferInstance :=
  let _ := prodSwapMulSemiringAction R
  ⟨fun g r p ↦ by
    rcases multiplicative_zmod2_eq_or g with rfl | rfl <;> rfl⟩

section SwapWitness

attribute [local instance] prodSwapMulSemiringAction prodSwapSMulCommClass

private theorem prodSwap_smul_zero (R : Type*) [CommRing R] (p : R × R) :
    (1 : Multiplicative (ZMod 2)) • p = p :=
  one_smul _ p

private theorem prodSwap_smul_one (R : Type*) [CommRing R] (p : R × R) :
    Multiplicative.ofAdd (1 : ZMod 2) • p = (p.2, p.1) := by
  change (if (Multiplicative.ofAdd (1 : ZMod 2)).toAdd = 0 then RingEquiv.refl (R × R)
    else prodSwapRingEquiv R) p = (p.2, p.1)
  simp [prodSwapRingEquiv]

/-- For every commutative ring `R`, `R × R` with the swap action of `Multiplicative (ZMod 2)` is a
finite étale `Multiplicative (ZMod 2)`-torsor over `R`. -/
theorem isFiniteEtaleTorsor_prodSwap (R : Type*) [CommRing R] :
    TauCeti.Algebra.IsFiniteEtaleTorsor (Multiplicative (ZMod 2)) R (R × R) := by
  let _ := TauCeti.rightRegularMulSemiringAction (Multiplicative (ZMod 2)) R
  let e : (Multiplicative (ZMod 2) → R) ≃ₐ[R] R × R :=
    AlgEquiv.ofCommutes
      { toFun := fun f ↦ (f 1, f (Multiplicative.ofAdd 1))
        invFun := fun p g ↦ if g.toAdd = 0 then p.1 else p.2
        left_inv := fun f ↦ funext fun g ↦ by
          rcases multiplicative_zmod2_eq_or g with rfl | rfl <;> rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
      fun _ ↦ rfl
  refine TauCeti.Algebra.IsFiniteEtaleTorsor.of_algEquiv e fun g f ↦ ?_
  rcases multiplicative_zmod2_eq_or g with rfl | rfl
  · simp
  · simp [e, prodSwap_smul_one]; rfl

/-- `(1, 0)` is a normal basis generator of `R × R` over `R` under the swap action of
`Multiplicative (ZMod 2)` (even when `2` is not invertible in `R`, e.g. `R = ZMod 2`). -/
theorem isNormalBasisGenerator_prodSwap_one_zero (R : Type*) [CommRing R] :
    IsNormalBasisGenerator (Multiplicative (ZMod 2)) R (R × R) ((1 : R), (0 : R)) := by
  rw [isNormalBasisGenerator_iff]
  refine ⟨?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc g
    have hsum : (∑ a : ZMod 2, c (Multiplicative.ofAdd a) •
        (Multiplicative.ofAdd a • ((1 : R), (0 : R)))) = 0 := by
      rw [← hc]
      exact (Fintype.sum_equiv (Multiplicative.toAdd : Multiplicative (ZMod 2) ≃ ZMod 2)
        (fun x ↦ c x • (x • ((1 : R), (0 : R))))
        (fun a : ZMod 2 ↦
          c (Multiplicative.ofAdd a) • (Multiplicative.ofAdd a • ((1 : R), (0 : R))))
        fun _ ↦ rfl).symm
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [huniv, Finset.sum_pair (by decide)] at hsum
    have hpair : (c 1, c (Multiplicative.ofAdd 1)) = (0, 0) := by
      simpa [prodSwap_smul_zero, prodSwap_smul_one] using hsum
    rcases multiplicative_zmod2_eq_or g with rfl | rfl
    · exact (Prod.ext_iff.mp hpair).1
    · exact (Prod.ext_iff.mp hpair).2
  · rw [Submodule.eq_top_iff']
    rintro ⟨a, b⟩
    have hmem : (a, b) = a • ((1 : Multiplicative (ZMod 2)) • ((1 : R), (0 : R))) +
        b • (Multiplicative.ofAdd (1 : ZMod 2) • ((1 : R), (0 : R))) := by
      simp [prodSwap_smul_one]
    rw [hmem]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Multiplicative.ofAdd 1, rfl⟩))

/-- Positive witness in `ZMod 3 × ZMod 3` under `Multiplicative (ZMod 2)`: `(1, 0)` is a normal
basis generator over `ZMod 3` and its resolvent is a unit. -/
theorem isNormalBasisGenerator_zmod3_prod_one_zero :
    IsNormalBasisGenerator (Multiplicative (ZMod 2)) (ZMod 3) (ZMod 3 × ZMod 3) (1, 0) ∧
      IsUnit (resolvent (Multiplicative (ZMod 2)) (ZMod 3 × ZMod 3) (1, 0)) := by
  have := isFiniteEtaleTorsor_prodSwap (ZMod 3)
  have hnb := isNormalBasisGenerator_prodSwap_one_zero (ZMod 3)
  exact ⟨hnb, (isNormalBasisGenerator_iff_isUnit_resolvent (R := ZMod 3) (1, 0)).mp hnb⟩

/-- Negative separation witness in `ZMod 3 × ZMod 3` under `Multiplicative (ZMod 2)`: `(1, 2)`
has trivial stabilizer and generates `ZMod 3 × ZMod 3` as an algebra, yet fails to be a normal
basis generator (since `(1, 2) + (2, 1) = 0`), and its resolvent is not a unit. -/
theorem not_isNormalBasisGenerator_zmod3_prod_one_two :
    ¬ IsNormalBasisGenerator (Multiplicative (ZMod 2)) (ZMod 3) (ZMod 3 × ZMod 3) (1, 2) ∧
      ¬ IsUnit (resolvent (Multiplicative (ZMod 2)) (ZMod 3 × ZMod 3) (1, 2)) := by
  have := isFiniteEtaleTorsor_prodSwap (ZMod 3)
  have hnot : ¬ IsNormalBasisGenerator (Multiplicative (ZMod 2)) (ZMod 3)
      (ZMod 3 × ZMod 3) (1, 2) := by
    intro hnb
    have hsum : (∑ g : Multiplicative (ZMod 2), (1 : ZMod 3) • g • ((1 : ZMod 3), (2 : ZMod 3))) =
        0 := by
      have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      rw [Fintype.sum_equiv (Multiplicative.toAdd : Multiplicative (ZMod 2) ≃ ZMod 2)
        (fun x ↦ (1 : ZMod 3) • x • ((1 : ZMod 3), (2 : ZMod 3)))
        (fun a : ZMod 2 ↦
          (1 : ZMod 3) • (Multiplicative.ofAdd a • ((1 : ZMod 3), (2 : ZMod 3))))
        fun _ ↦ rfl, huniv, Finset.sum_pair (by decide)]
      simp only [ofAdd_zero, one_smul, prodSwap_smul_one]
      decide
    have hcoeff := (Fintype.linearIndependent_iff.mp hnb.linearIndependent) (fun _ ↦ 1) hsum 1
    exact one_ne_zero hcoeff
  exact ⟨hnot, mt (isNormalBasisGenerator_iff_isUnit_resolvent (R := ZMod 3) (1, 2)).mpr hnot⟩

end SwapWitness

end Witnesses

end Algebra
