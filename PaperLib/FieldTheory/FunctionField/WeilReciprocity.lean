module

public import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
public import TauCeti.FieldTheory.FunctionField.Divisor.Eval
public import TauCeti.FieldTheory.FunctionField.Divisor.WeilReciprocity

import TauCeti.Algebra.Polynomial.XPow.SubC
import TauCeti.FieldTheory.FunctionField.Consequences.Conic
import TauCeti.FieldTheory.FunctionField.Divisor.Equiv
import TauCeti.FieldTheory.FunctionField.Place.Extension.Independence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Norm

/-!
# Divisor Norms, Norm-Evaluation Adjointness, and Weil Reciprocity Corollaries

Along any algebraic extension `F' / F` sharing a constant field `k`, weighting prime pushforwards
along `Place.restrict k F` by `Place.relativeDegree k F P'` defines `Divisor.norm F`. We establish
order, support, degree, tower, conorm, base-evaluation, principal divisor, divisor class group, and
conorm-evaluation adjointness properties across arbitrary finite extensions, together with
corollaries and a non-rational conic witness for global Weil reciprocity
(`TauCeti.Divisor.eval_principal_comm`, imported from
`TauCeti.FieldTheory.FunctionField.Divisor.WeilReciprocity`).

## Main declarations

* `TauCeti.Divisor.norm`: divisor norm `Divisor k F' →+ Divisor k F`, with degree, tower, conorm
  (`norm_conorm`, `norm_conorm_of_isSeparable`), and base-evaluation (`eval_unitsMap_algebraMap`).
* `TauCeti.Divisor.norm_principal`, `TauCeti.Divisor.normClassGroup`,
  `TauCeti.Divisor.normDegreeZeroClassGroup`, and `TauCeti.Divisor.eval_conorm`.
* `TauCeti.Divisor.eval_principal_eq_one_of_isAlgebraic` and
  `TauCeti.Divisor.exists_nonrational_conic_weil_reciprocity`.
-/

public section

open Polynomial

namespace TauCeti
open AlgebraicGeometry

namespace Place
/-- Transporting a place and a unit along `e : F ≃ₐ[k] F'` preserves `Place.normResidueOrOne`. -/
@[simp] theorem normResidueOrOne_map {k F F' : Type*} [Field k] [Field F] [Field F']
    [Algebra k F] [Algebra k F'] (e : F ≃ₐ[k] F') (P : Place k F) (f : Fˣ) :
    (P.map e).normResidueOrOne (Units.map (e : F →* F') f) = P.normResidueOrOne f := by
  have hord : (P.map e).ord ((Units.map (e : F →* F') f : F'ˣ) : F') = P.ord (f : F) := by
    rw [Units.coe_map, MonoidHom.coe_ofClass, ord_map_apply]
  by_cases hf : P.ord (f : F) = 0
  · rw [normResidueOrOne_of_ord_eq_zero (hord.trans hf), normResidueOrOne_of_ord_eq_zero hf]; ext
    rw [coe_normResidue, coe_normResidue, ← Algebra.norm_eq_of_algEquiv (residueFieldEquivMap e P),
      coe_residueUnit, coe_residueUnit, residueFieldEquivMap_residue]
    refine congrArg (Algebra.norm k ∘ IsLocalRing.residue (P.map e).integers) (Subtype.ext ?_)
    change ((Units.map (e : F →* F') f : F'ˣ) : F') = ((integersEquivMap e P ⟨f.val, _⟩).val : F')
    rw [coe_integersEquivMap, Units.coe_map, MonoidHom.coe_ofClass]
  · rw [normResidueOrOne_of_ord_ne_zero (hord ▸ hf), normResidueOrOne_of_ord_ne_zero hf]
end Place

namespace Divisor
section NormDef
universe u v v'
variable {k : Type u} (F : Type v) {F' : Type v'} [Field k] [Field F] [Field F']
  [Algebra k F] [Algebra k F'] [Algebra F F'] [IsScalarTower k F F'] [Algebra.IsIntegral F F']
/-- **Divisor norm** along an algebraic extension `F' / F` sharing a constant field `k`: the unique
additive homomorphism `Divisor k F' →+ Divisor k F` sending `P'` to `f(P' ∣ P'|_F) • (P'|_F)`. -/
noncomputable def norm : Divisor k F' →+ Divisor k F := Finsupp.liftAddHom fun P' : Place k F' ↦
  { toFun := fun n ↦ (n * (Place.relativeDegree k F P' : ℤ)) • WeilDivisor.ofPoint (P'.restrict k F)
    map_zero' := by simp, map_add' := fun _ _ ↦ by rw [add_mul, add_smul] }
end NormDef

section Norm
universe u v v'
variable {k : Type u} {F : Type v} {F' : Type v'} [Field k] [Field F] [Field F']
  [Algebra k F] [Algebra k F'] [Algebra F F'] [IsScalarTower k F F'] [Algebra.IsIntegral F F']
/-- Explicit finite-support sum expansion of `Divisor.norm`. -/
theorem norm_def (D' : Divisor k F') : norm F D' = D'.sum fun P' n ↦
    (n * (Place.relativeDegree k F P' : ℤ)) • WeilDivisor.ofPoint (P'.restrict k F) := by
  rw [norm, Finsupp.liftAddHom_apply]; rfl

/-- On `single P' n`, `Divisor.norm` scales `P'.restrict k F` by `n * f(P' ∣ P'|_F)`. -/
@[simp, grind =] theorem norm_single (P' : Place k F') (n : ℤ) :
    norm F (Finsupp.single P' n : Divisor k F') =
      (n * (Place.relativeDegree k F P' : ℤ)) • WeilDivisor.ofPoint (P'.restrict k F) :=
  Finsupp.liftAddHom_apply_single _ P' n

/-- On a prime divisor `P'`, `Divisor.norm` sends `P'` to `f(P' ∣ P'|_F) • (P'|_F)`. -/
@[simp, grind =] theorem norm_ofPoint (P' : Place k F') :
    norm F (WeilDivisor.ofPoint P' : Divisor k F') =
      (Place.relativeDegree k F P' : ℤ) • WeilDivisor.ofPoint (P'.restrict k F) := by
  rw [← one_zsmul (WeilDivisor.ofPoint P'), ← WeilDivisor.single_eq_zsmul_ofPoint, norm_single,
    one_mul]

/-- Support-filtered fiber-sum formula for `(norm F D').coeff P`. -/
theorem coeff_norm [DecidableEq (Place k F)] (D' : Divisor k F') (P : Place k F) :
    (norm F D').coeff P = ∑ P' ∈ D'.support with P'.restrict k F = P,
      (Place.relativeDegree k F P' : ℤ) * D'.coeff P' := by
  rw [norm_def, Finsupp.sum, WeilDivisor.coeff, sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun P' _ ↦ ?_; rw [← WeilDivisor.coeff, WeilDivisor.coeff_zsmul]
  rcases eq_or_ne (P'.restrict k F) P with h | h
  · rw [ite_eq_left h, h, WeilDivisor.coeff_ofPoint_self, mul_one, mul_comm, WeilDivisor.coeff]
  · rw [ite_eq_right h, WeilDivisor.coeff_ofPoint_of_ne (Ne.symm h), mul_zero]

/-- Full restriction-fiber sum formula for `(norm F D').coeff P` when fibers are finite. -/
theorem coeff_norm_eq_sum_fibre
    [hfinite : ∀ P : Place k F, Finite {P' : Place k F' // P'.restrict k F = P}]
    (D' : Divisor k F') (P : Place k F) : (norm F D').coeff P =
      ∑ P' ∈ (@Set.toFinite _ {P' : Place k F' | P'.restrict k F = P} (hfinite P)).toFinset,
        (Place.relativeDegree k F P' : ℤ) * D'.coeff P' := by
  classical
  rw [coeff_norm]; refine Finset.sum_subset
    (fun P' hP' ↦ (Set.Finite.mem_toFinset _).mpr (Finset.mem_filter.mp hP').2) fun P' hP' hnot ↦ ?_
  have hnot' : P' ∉ D'.support :=
    fun hm ↦ hnot (Finset.mem_filter.mpr ⟨hm, (Set.Finite.mem_toFinset _).mp hP'⟩)
  rw [WeilDivisor.mem_support_iff.not_left.mp hnot', mul_zero]

/-- Monotonicity of `Divisor.norm` with respect to the coefficientwise order. -/
theorem norm_mono : Monotone (norm F : Divisor k F' → Divisor k F) := fun _ _ h ↦ by
  classical
  refine WeilDivisor.le_iff.mpr fun P ↦ ?_
  rw [← sub_nonneg, ← WeilDivisor.coeff_sub, ← map_sub, coeff_norm]; exact Finset.sum_nonneg
    fun P' _ ↦ mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (WeilDivisor.coeff_le_coeff h P'))

/-- The divisor norm of an effective divisor is effective. -/
theorem norm_nonneg {D' : Divisor k F'} (hD' : 0 ≤ D') : 0 ≤ norm F D' := by
  simpa using norm_mono (k := k) (F := F) (F' := F') hD'

/-- Every place in `(norm F D').support` is the restriction of a place in `D'.support`. -/
theorem exists_mem_support_of_mem_support_norm {D' : Divisor k F'} {P : Place k F}
    (hP : P ∈ (norm F D').support) : ∃ P' ∈ D'.support, P'.restrict k F = P := by
  classical
  obtain ⟨P', hP', _⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (coeff_norm D' P ▸ WeilDivisor.mem_support_iff.mp hP)
  exact ⟨P', (Finset.mem_filter.mp hP').1, (Finset.mem_filter.mp hP').2⟩

/-- `supp(norm F D')` is contained in the image of `supp(D')` under `Place.restrict`. -/
theorem support_norm_subset (D' : Divisor k F') : ((norm F D').support : Set (Place k F)) ⊆
    (fun P' : Place k F' ↦ P'.restrict k F) '' (D'.support : Set (Place k F')) := fun _ hP ↦
  let ⟨P', hP', hEq⟩ := exists_mem_support_of_mem_support_norm (Finset.mem_coe.mp hP)
  ⟨P', Finset.mem_coe.mpr hP', hEq⟩

private theorem mem_support_norm_iff_of_nonneg_aux
    (hf_pos : ∀ P' : Place k F', 1 ≤ Place.relativeDegree k F P') {D' : Divisor k F'}
    (hD' : 0 ≤ D') {P : Place k F} :
    P ∈ (norm F D').support ↔ ∃ P' ∈ D'.support, P'.restrict k F = P := by
  classical
  refine ⟨exists_mem_support_of_mem_support_norm, ?_⟩; rintro ⟨P', hP's, rfl⟩
  rw [WeilDivisor.mem_support_iff, coeff_norm]
  have hf : (1 : ℤ) ≤ Place.relativeDegree k F P' := by exact_mod_cast hf_pos P'
  have hc := lt_of_le_of_ne (WeilDivisor.coeff_nonneg hD' P')
    (Ne.symm (WeilDivisor.mem_support_iff.mp hP's))
  have hmem : P' ∈ {Q' ∈ D'.support | Q'.restrict k F = P'.restrict k F} :=
    Finset.mem_filter.mpr ⟨hP's, rfl⟩
  exact (lt_of_lt_of_le (mul_pos (by omega) hc) (Finset.single_le_sum (f := fun Q' ↦
    (Place.relativeDegree k F Q' : ℤ) * D'.coeff Q') (fun Q' _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (WeilDivisor.coeff_nonneg hD' Q')) hmem)).ne'

/-- When `D' ≥ 0` and `F' / k` is a function field, `P ∈ supp(norm F D')` iff `P = P'|_F` for
some `P' ∈ D'.support`. -/
theorem mem_support_norm_iff_of_nonneg (hF' : IsFunctionField k F') {D' : Divisor k F'}
    (hD' : 0 ≤ D') {P : Place k F} :
    P ∈ (norm F D').support ↔ ∃ P' ∈ D'.support, P'.restrict k F = P :=
  mem_support_norm_iff_of_nonneg_aux (fun P' ↦ by
    have := P'.finiteDimensional_residueField hF'
    have := FiniteDimensional.right k (P'.restrict k F).ResidueField P'.ResidueField
    rw [Place.relativeDegree_def]; exact Module.finrank_pos) hD'

/-- Set-level support equality `supp(Norm_{F'/F}(D')) = {P'|_F | P' ∈ supp(D')}` when `D' ≥ 0`. -/
theorem support_norm_eq_image_of_nonneg (hF' : IsFunctionField k F') {D' : Divisor k F'}
    (hD' : 0 ≤ D') : ((norm F D').support : Set (Place k F)) =
      (fun P' : Place k F' ↦ P'.restrict k F) '' (D'.support : Set (Place k F')) := by
  ext P; simp only [Finset.mem_coe, Set.mem_image, mem_support_norm_iff_of_nonneg hF' hD']

/-- Support characterization for `norm F D'` when `D' ≥ 0` and `F' / F` is finite-dimensional. -/
theorem mem_support_norm_iff_of_nonneg_of_finiteDimensional [FiniteDimensional F F']
    {D' : Divisor k F'} (hD' : 0 ≤ D') {P : Place k F} :
    P ∈ (norm F D').support ↔ ∃ P' ∈ D'.support, P'.restrict k F = P :=
  mem_support_norm_iff_of_nonneg_aux (fun P' ↦ by
    have := Place.finiteDimensional_residueField_restrict k F P'
    exact Place.one_le_relativeDegree k F P') hD'

/-- **Unconditional degree preservation**: `deg (norm F D') = deg D'`. -/
@[simp] theorem degree_norm (D' : Divisor k F') : degree (norm F D') = degree D' := by
  induction D' using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | single P' n => rw [norm_single, degree_zsmul, degree_ofPoint, degree_single,
      Place.degree_eq_degree_restrict_mul_relativeDegree k F P']; push_cast; ring

/-- Along the identity extension `F / F`, the divisor norm is the identity map. -/
@[simp] theorem norm_self (D : Divisor k F) : norm F D = D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | single P n => rw [norm_single, Place.relativeDegree_self, Place.restrict_self, Nat.cast_one,
      mul_one, ← WeilDivisor.single_eq_zsmul_ofPoint]
end Norm
section Tower
universe u v₀ v₁ v₂
variable {k : Type u} {F : Type v₀} {F' : Type v₁} {F'' : Type v₂}
  [Field k] [Field F] [Field F'] [Field F''] [Algebra k F] [Algebra k F'] [Algebra k F'']
  [Algebra F F'] [Algebra F' F''] [Algebra F F''] [IsScalarTower F F' F'']
  [IsScalarTower k F F'] [IsScalarTower k F' F''] [IsScalarTower k F F'']
  [Algebra.IsIntegral F F'] [Algebra.IsIntegral F' F'']
/-- **Tower transitivity of divisor norms**: `norm F (norm F' D'') = norm F D''`. -/
@[simp] theorem norm_norm (D'' : Divisor k F'') :
    let _ : Algebra.IsIntegral F F'' := Algebra.IsIntegral.trans F'
    norm F (norm F' D'') = norm F D'' := by
  intro
  induction D'' using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | single P'' n => rw [norm_single, map_zsmul, norm_ofPoint, smul_smul, norm_single,
      Place.restrict_restrict (k₀ := k) (k₁ := k) (k₂ := k) (F₀ := F) (F₁ := F') P'',
      Place.relativeDegree_restrict_mul (k₀ := k) (k₁ := k) (k₂ := k) (F₀ := F) (F₁ := F') P'']
                    push_cast; ring_nf
end Tower
section ConormAndBaseEval
universe u v v'
variable {k : Type u} {F : Type v} {F' : Type v'} [Field k] [Field F] [Field F']
  [Algebra k F] [Algebra k F'] [Algebra F F'] [IsScalarTower k F F'] [FiniteDimensional F F']
private theorem norm_conorm_of_fundamental_identity (hfund : ∀ P : Place k F,
    ∑ P' ∈ (Place.finite_setOf_restrict_eq (k' := k) (F' := F') k F P).toFinset,
      Place.ramificationIdx F P' * Place.relativeDegree k F P' = Module.finrank F F')
    (D : Divisor k F) : norm F (conorm k F' D) = (Module.finrank F F' : ℤ) • D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂, smul_add]
  | single P n => rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, map_zsmul, smul_comm]; congr 1
                  rw [conorm_ofPoint, WeilDivisor.ofFinsetWithMultiplicity_eq_sum, map_sum,
                    Finset.sum_congr rfl fun P' hP' ↦ by
                      rw [map_zsmul, norm_ofPoint, smul_smul, (Set.Finite.mem_toFinset _).mp hP',
                        ← Nat.cast_mul], ← Finset.sum_smul, ← Nat.cast_sum, hfund P]

/-- **Separable norm-conorm identity**: `norm F (conorm k F' D) = [F' : F] • D`. -/
theorem norm_conorm_of_isSeparable [Algebra.IsSeparable F F'] (D : Divisor k F) :
    norm F (conorm k F' D) = (Module.finrank F F' : ℤ) • D :=
  norm_conorm_of_fundamental_identity (F' := F') (fun P ↦
    Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isSeparable k F P
      fun _ ↦ Set.Finite.mem_toFinset _) D

/-- **Composition of divisor norm and conorm**: `norm F (conorm k F' D) = [F' : F] • D`. -/
theorem norm_conorm (hF : IsFunctionField k F) (D : Divisor k F) :
    norm F (conorm k F' D) = (Module.finrank F F' : ℤ) • D :=
  norm_conorm_of_fundamental_identity (F' := F') (fun P ↦
    Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isFunctionField k F hF P
      fun _ ↦ Set.Finite.mem_toFinset _) D

/-- **Base-function evaluation projection**: `(ι f)(D') = f(Norm_{F'/F}(D'))` in `kˣ`. -/
theorem eval_unitsMap_algebraMap (D' : Divisor k F') (f : Fˣ) :
    eval D' (Units.map (algebraMap F F' : F →* F') f) = eval (norm F D') f := by
  induction D' using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | single P' n =>
    rw [eval_single, norm_single, eval_zsmul, eval_ofPoint, mul_comm n, zpow_mul,
      Place.normResidueOrOne_map_algebraMap_restrict, zpow_natCast]

/-- If `ι f` is admissible for `D'`, then `f` is admissible for `norm F D'`. -/
theorem IsUnitAtSupport.norm_of_unitsMap {D' : Divisor k F'} {f : Fˣ}
    (hf : IsUnitAtSupport D' (Units.map (algebraMap F F' : F →* F') f)) :
    IsUnitAtSupport (norm F D') f := isUnitAtSupport_iff.mpr fun _ hP ↦ by
  obtain ⟨P', hP's, rfl⟩ := exists_mem_support_of_mem_support_norm hP
  have hord := isUnitAtSupport_iff.mp hf P' hP's
  rw [Units.coe_map, MonoidHom.coe_ofClass, Place.ord_algebraMap_restrict k F P'] at hord
  exact (mul_eq_zero.mp hord).resolve_left
    (Nat.cast_ne_zero.mpr (Place.ramificationIdx_pos F P').ne')

/-- For `D' ≥ 0` in a finite extension `F' / F`, `f` is admissible for `norm F D'` iff `ι f` is. -/
theorem isUnitAtSupport_norm_iff_of_nonneg {D' : Divisor k F'} (hD' : 0 ≤ D') {f : Fˣ} :
    IsUnitAtSupport (norm F D') f ↔
      IsUnitAtSupport D' (Units.map (algebraMap F F' : F →* F') f) := by
  refine ⟨fun hf ↦ isUnitAtSupport_iff.mpr fun P' hP' ↦ ?_, IsUnitAtSupport.norm_of_unitsMap⟩
  have hmem := (mem_support_norm_iff_of_nonneg_of_finiteDimensional (F := F) hD').mpr ⟨P', hP', rfl⟩
  rw [Units.coe_map, MonoidHom.coe_ofClass, Place.ord_algebraMap_restrict k F P',
    isUnitAtSupport_iff.mp hf (P'.restrict k F) hmem, mul_zero]
end ConormAndBaseEval
end Divisor
section FiniteExtensionNormExplicit
universe u v v'
variable {k : Type u} {F : Type v} {F' : Type v'} [Field k] [Field F] [Field F']
  [Algebra k F] [Algebra k F'] [Algebra F F'] [IsScalarTower k F F'] [FiniteDimensional F F']
variable (F)
namespace Divisor
/-- **Norm of a principal divisor**: `norm F (principal hF' z) = principal hF (normUnits F z)`. -/
theorem norm_principal (hF : IsFunctionField k F) (hF' : IsFunctionField k F') (z : F'ˣ) :
    norm F (principal hF' z) = principal hF (Algebra.normUnits F z) :=
  WeilDivisor.ext fun P ↦ by
    rw [coeff_norm_eq_sum_fibre, coeff_principal, Algebra.coe_normUnits,
      Place.ord_norm_of_isFunctionField hF P
        (s := (Place.finite_setOf_restrict_eq (k' := k) (F' := F') k F P).toFinset)
        (fun _ ↦ Set.Finite.mem_toFinset _) (z : F')]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [coeff_principal]
end Divisor
namespace Place
/-- **Valuation order of a field norm**: `ord_P(N_{F'/F}(z)) = ∑ f(P' ∣ P) · ord_{P'}(z)`. -/
theorem ord_norm (hF : IsFunctionField k F) (P : Place k F) (z : F'ˣ) :
    P.ord (Algebra.norm F (z : F')) =
      ∑ P' ∈ (Place.finite_setOf_restrict_eq (k' := k) (F' := F') k F P).toFinset,
        (Place.relativeDegree k F P' : ℤ) * P'.ord (z : F') :=
  Place.ord_norm_of_isFunctionField hF P (fun _ ↦ Set.Finite.mem_toFinset _) (z : F')
end Place
namespace Divisor
/-- `Divisor.norm` carries principal divisors into the principal subgroup. -/
theorem norm_mem_principalSubgroup (hF : IsFunctionField k F) (hF' : IsFunctionField k F')
    {D' : Divisor k F'} (hD' : D' ∈ (Place.orderSystem hF').principalSubgroup) :
    norm F D' ∈ (Place.orderSystem hF).principalSubgroup := by
  obtain ⟨z, rfl⟩ := (mem_principalSubgroup_iff hF').mp hD'
  exact (mem_principalSubgroup_iff hF).mpr ⟨Algebra.normUnits F z, (norm_principal F hF hF' z).symm⟩

/-- `Divisor.norm` respects linear equivalence of divisors. -/
theorem linearlyEquivalent_norm (hF : IsFunctionField k F) (hF' : IsFunctionField k F')
    {A' B' : Divisor k F'} (h : (Place.orderSystem hF').LinearlyEquivalent A' B') :
    (Place.orderSystem hF).LinearlyEquivalent (norm F A') (norm F B') := by
  rw [WeilDivisor.OrderSystem.linearlyEquivalent_iff] at h ⊢
  rw [← map_sub]; exact norm_mem_principalSubgroup F hF hF' h

/-- **Induced norm homomorphism on divisor class groups** `Cl(F' / k) →+ Cl(F / k)`. -/
noncomputable def normClassGroup (hF : IsFunctionField k F) (hF' : IsFunctionField k F') :
    (Place.orderSystem hF').ClassGroup →+ (Place.orderSystem hF).ClassGroup :=
  WeilDivisor.OrderSystem.ClassGroup.lift (Place.orderSystem hF')
    ((Place.orderSystem hF).divisorClass.comp (norm F)) fun z ↦ by
      rw [AddMonoidHom.coe_comp, Function.comp_apply,
        WeilDivisor.OrderSystem.divisorClass_eq_zero_iff]; exact norm_mem_principalSubgroup F hF hF'
        ((Place.orderSystem hF').principalDivisor_mem_principalSubgroup z)

/-- `normClassGroup` sends the class of `D'` to the class of `norm F D'`. -/
@[simp] theorem normClassGroup_divisorClass (hF : IsFunctionField k F) (hF' : IsFunctionField k F')
    (D' : Divisor k F') : normClassGroup F hF hF' ((Place.orderSystem hF').divisorClass D') =
      (Place.orderSystem hF).divisorClass (norm F D') :=
  WeilDivisor.OrderSystem.ClassGroup.lift_divisorClass _ _ _ D'

/-- Composition of `normClassGroup` and `conormClassGroup` multiplies classes by `[F' : F]`. -/
@[simp] theorem normClassGroup_conormClassGroup (hF : IsFunctionField k F)
    (hF' : IsFunctionField k F') (c : (Place.orderSystem hF).ClassGroup) :
    normClassGroup F hF hF' (conormClassGroup k F' hF hF' c) = Module.finrank F F' • c := by
  obtain ⟨D, rfl⟩ := (Place.orderSystem hF).divisorClass_surjective c
  rw [conormClassGroup_divisorClass, normClassGroup_divisorClass, norm_conorm hF, map_zsmul,
    natCast_zsmul]

/-- Bundled identity `normClassGroup ∘ conormClassGroup = [F' : F] • id` on `Cl(F / k)`. -/
theorem normClassGroup_comp_conormClassGroup (hF : IsFunctionField k F)
    (hF' : IsFunctionField k F') : (normClassGroup F hF hF').comp (conormClassGroup k F' hF hF') =
      Module.finrank F F' • AddMonoidHom.id (Place.orderSystem hF).ClassGroup := by
  ext c; simp [normClassGroup_conormClassGroup]

/-- `normClassGroup` preserves the degree of every divisor class. -/
@[simp] theorem degreeClass_normClassGroup (hF : IsFunctionField k F) (hF' : IsFunctionField k F')
    (c' : (Place.orderSystem hF').ClassGroup) :
    degreeClass hF (normClassGroup F hF hF' c') = degreeClass hF' c' := by
  obtain ⟨D', rfl⟩ := (Place.orderSystem hF').divisorClass_surjective c'
  rw [normClassGroup_divisorClass, degreeClass_divisorClass, degreeClass_divisorClass, degree_norm]

/-- **Induced norm homomorphism on degree-zero class groups** `Cl⁰(F' / k) →+ Cl⁰(F / k)`. -/
noncomputable def normDegreeZeroClassGroup (hF : IsFunctionField k F) (hF' : IsFunctionField k F') :
    (degreeClass hF').ker →+ (degreeClass hF).ker where
  toFun c' := ⟨normClassGroup F hF hF' c'.val, by
    rw [AddMonoidHom.mem_ker, degreeClass_normClassGroup]; exact c'.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x.val y.val)

/-- `normDegreeZeroClassGroup` agrees with `normClassGroup` on underlying divisor classes. -/
@[simp] theorem coe_normDegreeZeroClassGroup_apply (hF : IsFunctionField k F)
    (hF' : IsFunctionField k F') (c' : (degreeClass hF').ker) :
    (normDegreeZeroClassGroup F hF hF' c' : (Place.orderSystem hF).ClassGroup) =
      normClassGroup F hF hF' (c' : (Place.orderSystem hF').ClassGroup) := by
  rw [normDegreeZeroClassGroup]; rfl
end Divisor
namespace Divisor
variable {F}
/-- If `z : F'ˣ` is admissible for `conorm k F' D`, then `normUnits F z` is admissible for `D`. -/
theorem isUnitAtSupport_normUnits_of_conorm (hF : IsFunctionField k F)
    {D : Divisor k F} {z : F'ˣ} (hz : IsUnitAtSupport (conorm k F' D) z) :
    IsUnitAtSupport D (Algebra.normUnits F z) := isUnitAtSupport_iff.mpr fun P hP ↦ by
  let s := (Place.finite_setOf_restrict_eq (k' := k) (F' := F') k F P).toFinset
  have hs (P' : Place k F') : P' ∈ s ↔ P'.restrict k F = P := Set.Finite.mem_toFinset _
  rw [Algebra.coe_normUnits, Place.ord_norm_of_isFunctionField hF P hs (z : F')]
  refine Finset.sum_eq_zero fun P' hP' ↦ ?_
  rw [isUnitAtSupport_iff.mp hz P' ((mem_support_conorm_iff k F').mpr ((hs P').mp hP' ▸ hP)),
    mul_zero]

/-- **Conorm-evaluation adjointness**: `z(Con_{F'/F}(D)) = (N_{F'/F}(z))(D)` in `kˣ`. -/
theorem eval_conorm (hF : IsFunctionField k F) {D : Divisor k F} {z : F'ˣ}
    (hz : IsUnitAtSupport (conorm k F' D) z) :
    eval (conorm k F' D) z = eval D (Algebra.normUnits F z) := by
  classical
  have hofPoint (P : Place k F) (hP : P ∈ D.support) :
      eval (conorm k F' (WeilDivisor.ofPoint P)) z =
        eval (WeilDivisor.ofPoint P) (Algebra.normUnits F z) := by
    let s := (Place.finite_setOf_restrict_eq (k' := k) (F' := F') k F P).toFinset
    have hs (P' : Place k F') : P' ∈ s ↔ P'.restrict k F = P := Set.Finite.mem_toFinset _
    have hsum : ∀ t : Finset (Place k F'),
        eval (∑ P' ∈ t, (Place.ramificationIdx F P' : ℤ) • WeilDivisor.ofPoint P') z =
          ∏ P' ∈ t, P'.normResidueOrOne z ^ Place.ramificationIdx F P' := fun t ↦ by
      induction t using Finset.cons_induction with
      | empty => simp
      | cons P' u _ ih =>
        rw [Finset.sum_cons, eval_add, eval_zsmul, eval_ofPoint, zpow_natCast, ih,
          Finset.prod_cons]
    rw [conorm_ofPoint, WeilDivisor.ofFinsetWithMultiplicity_eq_sum, hsum s, eval_ofPoint,
      Place.normResidueOrOne_normUnits hF P hs fun P' hP' ↦
        isUnitAtSupport_iff.mp hz P' ((mem_support_conorm_iff k F').mpr ((hs P').mp hP' ▸ hP))]
  have hfin (t : Finset (Place k F)) (ht : t ⊆ D.support) :
      eval (conorm k F' (∑ P ∈ t, D.coeff P • WeilDivisor.ofPoint P)) z =
        eval (∑ P ∈ t, D.coeff P • WeilDivisor.ofPoint P) (Algebra.normUnits F z) := by
    induction t using Finset.cons_induction with
    | empty => simp
    | cons P u _ ih =>
      rw [Finset.sum_cons, map_add, eval_add, eval_add, map_zsmul, eval_zsmul, eval_zsmul,
        hofPoint P (ht (Finset.mem_cons_self P u)),
        ih (fun Q hQ ↦ ht (Finset.mem_cons_of_mem hQ))]
  conv_lhs => rw [WeilDivisor.eq_sum_coeff_smul_ofPoint D]
  conv_rhs => rw [WeilDivisor.eq_sum_coeff_smul_ofPoint D]
  exact hfin D.support (Finset.Subset.refl _)
end Divisor
end FiniteExtensionNormExplicit

namespace Divisor
section WeilReciprocity
/-- Reindexing a divisor and mapping a function along `e : F ≃ₐ[k] F'` preserves `eval`. -/
@[simp↓] theorem eval_domCongr_mapEquiv {k F F' : Type*} [Field k] [Field F] [Field F']
    [Algebra k F] [Algebra k F'] (e : F ≃ₐ[k] F') (D : Divisor k F) (f : Fˣ) :
    eval (Finsupp.domCongr (Place.mapEquiv e) D) (Units.map (e : F →* F') f) = eval D f := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => rw [map_add, eval_add, eval_add, h₁, h₂]
  | single P n => rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, WeilDivisor.domCongr_ofPoint,
      Place.mapEquiv_apply, eval_zsmul, eval_zsmul, eval_ofPoint, eval_ofPoint,
      Place.normResidueOrOne_map]

/-- Reindexing `principal hF z` along `Place.mapEquiv e` gives `principal hF' (e z)`. -/
theorem domCongr_mapEquiv_principal {k F F' : Type*} [Field k] [Field F] [Field F']
    [Algebra k F] [Algebra k F'] (e : F ≃ₐ[k] F') (hF : IsFunctionField k F)
    (hF' : IsFunctionField k F') (z : Fˣ) : Finsupp.domCongr (Place.mapEquiv e) (principal hF z) =
      principal hF' (Units.map (e : F →* F') z) := by
  rw [Place.mapEquiv_eq_equivOfRingEquiv, domCongr_equivOfRingEquiv_principal]
  exact congrArg _ (Units.ext rfl)

/-- Evaluating any `g : Fˣ` algebraic over `k` on `principal hF f` yields `1 : kˣ`. -/
theorem eval_principal_eq_one_of_isAlgebraic {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (f : Fˣ) {g : Fˣ} (hg : IsAlgebraic k (g : F)) :
    eval (principal hF f) g = 1 := by
  have hg0 : principal hF g = 0 := principal_eq_zero_of_isAlgebraic hF hg
  rw [← eval_principal_comm hF
      (by rw [hg0, Finsupp.support_zero]; exact Finset.disjoint_empty_right _),
    hg0, eval_zero]
end WeilReciprocity

section Witness
/-- Concrete non-vacuity witness on the pointless genus-zero conic `x² + y² + 1 = 0` over any
strictly ordered field `K`: `F` is non-rational (`IsEmpty (F ≃ₐ[K] RatFunc K)`), and `f = y`,
`g = (x - 2) / (x - 1)` have nonzero disjointly supported principal divisors with `5 / 2 ∈ Kˣ`. -/
theorem exists_nonrational_conic_weil_reciprocity.{u} (K : Type u) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : ∃ (F : Type u) (instF : Field F) (instAlg : Algebra K F)
      (hF : @IsFunctionField K F _ instF instAlg), @IsEmpty (F ≃ₐ[K] RatFunc K) ∧ ∃ f g : Fˣ,
        @principal K F _ instF instAlg hF f ≠ 0 ∧ @principal K F _ instF instAlg hF g ≠ 0 ∧
        Disjoint (@principal K F _ instF instAlg hF f).support
          (@principal K F _ instF instAlg hF g).support ∧
        @eval K F _ instF instAlg (@principal K F _ instF instAlg hF g) f =
          Units.mk0 (5 / 2 : K) (by norm_num) ∧
        @eval K F _ instF instAlg (@principal K F _ instF instAlg hF f) g =
          Units.mk0 (5 / 2 : K) (by norm_num) := by
  let p : (RatFunc K)[X] := X ^ 2 - C (-(RatFunc.X ^ 2 + 1) : RatFunc K)
  have hp : Irreducible p := _root_.irreducible_X_pow_sub_C_of_prime Nat.prime_two fun r hr ↦ by
    have hirr := Polynomial.irreducible_X_sq_add_one K
    have hord := congrArg (Place.adicOfIrreducible hirr).ord (show r ^ 2 =
      -(algebraMap K[X] (RatFunc K) (X ^ 2 + 1)) by
        simpa only [map_add, map_pow, map_one, RatFunc.algebraMap_X] using hr)
    rw [Place.ord_pow, Place.ord_neg,
      Place.ord_adicOfIrreducible_algebraMap_irreducible hirr hirr] at hord
    simp [Associated.rfl] at hord; omega
  let _ : Fact (Irreducible p) := ⟨hp⟩; let F := AdjoinRoot p; let y : F := AdjoinRoot.root p
  have hy_rel : algebraMap (RatFunc K) F RatFunc.X ^ 2 + y ^ 2 + 1 = 0 := by
    have h0 := AdjoinRoot.eval₂_root p; rw [eval₂_sub, eval₂_X_pow, eval₂_C] at h0
    change y ^ 2 - algebraMap (RatFunc K) F _ = 0 at h0
    rw [map_neg, map_add, map_pow, map_one] at h0; linear_combination h0
  have hF := isFunctionField_of_sq_add_sq_add_one_eq_zero
    (IntermediateField.adjoin_root_eq_top p) hy_rel
  have : FiniteDimensional (RatFunc K) F :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hp.ne_zero).basis
  have hnorm_y : Algebra.norm (RatFunc K) y = RatFunc.X ^ 2 + 1 := by
    have h := AdjoinRoot.norm_algebraMap_sub_root (monic_X_pow_sub_C _ two_ne_zero : p.Monic) 0
    have hn1 : Algebra.norm (RatFunc K) (-1 : F) = 1 := by
      rw [show (-1 : F) = algebraMap (RatFunc K) F (-1) by simp, Algebra.norm_algebraMap,
        (AdjoinRoot.powerBasis hp.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
        natDegree_X_pow_sub_C (n := 2)]; norm_num
    rw [map_zero, zero_sub, show -AdjoinRoot.root p = (-1 : F) * y by change -y = _; ring,
      map_mul, hn1, one_mul] at h; simpa [p] using h
  let f : Fˣ := Units.mk0 y fun h0 ↦ RatFunc.algebraMap_ne_zero
    (Polynomial.irreducible_X_sq_add_one K).ne_zero
    (by simpa [h0, RatFunc.algebraMap_X] using hnorm_y.symm)
  let g₀ : (RatFunc K)ˣ := Units.mk0 (algebraMap K[X] (RatFunc K) (X - C 2))
      (RatFunc.algebraMap_ne_zero (irreducible_X_sub_C 2).ne_zero) /
    Units.mk0 (algebraMap K[X] (RatFunc K) (X - C 1))
      (RatFunc.algebraMap_ne_zero (irreducible_X_sub_C 1).ne_zero)
  let g : Fˣ := Units.map (algebraMap (RatFunc K) F : RatFunc K →* F) g₀
  have hF₀ := IsFunctionField.ratFunc K; have hdiv_g₀ : principal hF₀ g₀ =
      WeilDivisor.ofPoint (Place.adicOfIrreducible (irreducible_X_sub_C 2)) -
      WeilDivisor.ofPoint (Place.adicOfIrreducible (irreducible_X_sub_C 1)) := by
    rw [principal_div, principal_irreducible (irreducible_X_sub_C 2),
      principal_irreducible (irreducible_X_sub_C 1), natDegree_X_sub_C, natDegree_X_sub_C]; abel
  have hNf : Algebra.normUnits (RatFunc K) f = Units.mk0 (algebraMap K[X] (RatFunc K) (X ^ 2 + 1))
      (RatFunc.algebraMap_ne_zero (Polynomial.irreducible_X_sq_add_one K).ne_zero) := by
    ext; rw [Algebra.coe_normUnits, Units.val_mk0, Units.val_mk0, hnorm_y]
    simp [RatFunc.algebraMap_X]
  have hf_adm : IsUnitAtSupport (conorm K F (principal hF₀ g₀)) f := by
    rw [isUnitAtSupport_iff]; intro P' hP'; rw [mem_support_conorm_iff, hdiv_g₀] at hP'
    obtain ⟨c, hc⟩ : ∃ c : K, P'.restrict K (RatFunc K) =
        Place.adicOfIrreducible (irreducible_X_sub_C c) := by
      by_contra! hne; rw [WeilDivisor.mem_support_iff, WeilDivisor.coeff_sub,
        WeilDivisor.coeff_ofPoint_of_ne (hne 2), WeilDivisor.coeff_ofPoint_of_ne (hne 1),
        sub_zero] at hP'; exact hP' rfl
    have hN0 : (P'.restrict K (RatFunc K)).ord ((Algebra.normUnits (RatFunc K) f).val) = 0 := by
      rw [hc, hNf, Units.val_mk0, Place.ord_adicOfIrreducible_algebraMap_irreducible _
        (Polynomial.irreducible_X_sq_add_one K)]
      have hnot : ¬ Associated (X - C c) (X ^ 2 + 1) := fun ha ↦ by
        have hd := natDegree_eq_of_degree_eq (degree_eq_degree_of_associated ha)
        rw [natDegree_X_sub_C, ← C_1, natDegree_X_pow_add_C] at hd; omega
      simp [hnot]
    have h2ord := congrArg P'.ord (show (f : F) ^ 2 = -(algebraMap (RatFunc K) F
        ((Algebra.normUnits (RatFunc K) f).val)) by
      rw [Algebra.coe_normUnits]; change y ^ 2 = -(algebraMap (RatFunc K) F (Algebra.norm _ y))
      rw [hnorm_y, map_add, map_pow, map_one]; linear_combination hy_rel)
    rw [P'.ord_pow, P'.ord_neg, Place.ord_algebraMap_restrict K (RatFunc K) P', hN0,
      mul_zero] at h2ord; omega
  have hdisj : Disjoint (principal hF f).support (principal hF g).support :=
    conorm_principal K F hF₀ hF g₀ ▸ Finset.disjoint_left.mpr fun P' hPf hPg ↦
      (mem_support_principal_iff hF).mp hPf (isUnitAtSupport_iff.mp hf_adm P' hPg)
  have hloc_c (c : K) : ((Place.adicOfIrreducible (irreducible_X_sub_C c)).normResidueOrOne
      (Algebra.normUnits (RatFunc K) f) : K) = c ^ 2 + 1 := by
    rw [hNf, Place.coe_normResidueOrOne_adicOfIrreducible (irreducible_X_sub_C c) (monic_X_sub_C c)
      (by rw [Units.val_mk0, RatFunc.num_algebraMap, dvd_iff_isRoot]; simp; nlinarith [sq_nonneg c])
      (by rw [Units.val_mk0, RatFunc.denom_algebraMap, dvd_iff_isRoot]; simp),
      Units.val_mk0, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, natDegree_X_sub_C,
      resultant_X_sub_C_left (X ^ 2 + 1) _ c le_rfl, natDegree_one, resultant_one_right]; simp
  have heval_fg : eval (principal hF g) f = Units.mk0 (5 / 2 : K) (by norm_num) := by
    rw [← conorm_principal K F hF₀ hF g₀, eval_conorm hF₀ hf_adm, hdiv_g₀, eval_sub,
      eval_ofPoint, eval_ofPoint]
    ext; rw [Units.val_div_eq_div_val, Units.val_mk0, hloc_c 2, hloc_c 1]; norm_num
  have hne1 : Units.mk0 (5 / 2 : K) (by norm_num) ≠ 1 :=
    fun h ↦ by have h' := congrArg Units.val h; norm_num at h'
  exact ⟨F, inferInstance, inferInstance, hF, isEmpty_algEquiv_ratFunc_of_sq_add_sq_add_one_eq_zero
      (fun a b h ↦ by nlinarith [sq_nonneg a, sq_nonneg b]) hy_rel, f, g,
    fun h0 ↦ hne1 (by rw [← (eval_principal_comm hF hdisj).symm.trans heval_fg, h0, eval_zero]),
    fun h0 ↦ hne1 (by rw [← heval_fg, h0, eval_zero]),
    hdisj, heval_fg, (eval_principal_comm hF hdisj).symm.trans heval_fg⟩
end Witness
end Divisor
end TauCeti
