module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
public import TauCeti.FieldTheory.FunctionField.Place.Completion.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Unramified
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
public import TauCeti.RingTheory.Polynomial.Monic.Irreducible

import Mathlib.FieldTheory.Finite.Extension
import TauCeti.FieldTheory.FunctionField.Place.BoundedDegree

/-!
# Global Function-Field Adeles, Ideles, Artin Symbols, and Gauss's Prime Polynomial Theorem

Under standard Lean axioms, idelic, Galois-theoretic, and polynomial-counting infrastructure for
one-variable
algebraic function fields over finite fields on top of `TauCeti.Place`:

1. Global function-field adele ring `FunctionFieldAdeleRing` and idele group
   `FunctionFieldIdeleGroup`, with diagonal, principal, and single-place completion homomorphisms.
2. Global idele degree `ideleDegree` (`ideleDegreeHom`) and product-formula triviality on principal
   ideles (`ideleDegree_principal`).
3. Constant-field Frobenius compatibility (`galRestrictConstantField`, `constantFieldFrobenius`,
   `IsFrobeniusCompatibleAtDeg`), canonical unramified place Artin symbols
   (`HasUnramifiedPlaceArtinSymbol`, existence, conjugacy uniqueness, exact abelian uniqueness),
   and Chebotarev place counts (`placeFrobeniusSet`, `chebotarevPlaceCount`).
4. Gauss's Prime Polynomial Theorem (`sum_divisors_mul_card_monicIrreduciblesOfDegree`,
   `abs_card_monicIrreduciblesOfDegree_sub_div_le`) and the `RatFunc` base case.

## Main declarations

* `TauCeti.FunctionField.FunctionFieldAdeleRing`, `TauCeti.FunctionField.FunctionFieldIdeleGroup`,
  `TauCeti.FunctionField.functionFieldAdeleRingHom`,
  `TauCeti.FunctionField.functionFieldPrincipalIdeleHom`,
  `TauCeti.FunctionField.ofPlaceCompletionUnits`, `TauCeti.FunctionField.localUnitIdeleSubgroup`.
* `TauCeti.FunctionField.ideleDegree`, `TauCeti.FunctionField.ideleDegreeHom`,
  `TauCeti.FunctionField.ideleDegree_principal`, `TauCeti.FunctionField.IsFrobeniusCompatibleAtDeg`,
  `TauCeti.FunctionField.HasUnramifiedPlaceArtinSymbol`, `TauCeti.FunctionField.placeFrobeniusSet`,
  `TauCeti.FunctionField.chebotarevPlaceCount`.
* `TauCeti.FunctionField.sum_divisors_mul_card_monicIrreduciblesOfDegree`,
  `TauCeti.FunctionField.abs_card_monicIrreduciblesOfDegree_sub_div_le`,
  `TauCeti.FunctionField.isBigO_chebotarevPlaceCount_ratFunc_self`.
-/

@[expose] public section

open TauCeti Filter Asymptotics
open scoped RestrictedProduct BigOperators

namespace TauCeti.FunctionField

/-! ### Global function-field adele ring and idele group -/

section AdelesAndIdeles

variable (k F : Type*) [Field k] [Field F] [Algebra k F]

/-- Global adele ring $\mathbb{A}_F = \prod'_{P \in \Omega(F/k)} (F_P, \widehat{\mathcal{O}}_P)$
of a $k$-field $F$ over all normalized places `TauCeti.Place k F`. -/
abbrev FunctionFieldAdeleRing : Type _ :=
  Πʳ P : Place k F, [P.Completion, P.completionPlace.integers]

/-- Global idele group $\mathbb{A}_F^\times = (\mathrm{FunctionFieldAdeleRing}\,k\,F)^\times$
equipped with the induced unit-group topology. -/
abbrev FunctionFieldIdeleGroup : Type _ :=
  (FunctionFieldAdeleRing k F)ˣ

/-- Each completed valuation ring $\widehat{\mathcal{O}}_P$ is open in $F_P$, equipping
`TauCeti.FunctionField.FunctionFieldAdeleRing` with its restricted-product topological ring
structure. -/
instance instIsTopologicalRingFunctionFieldAdeleRing :
    IsTopologicalRing (FunctionFieldAdeleRing k F) := by
  have _ : Fact (∀ P : Place k F, IsOpen (P.completionPlace.integers : Set P.Completion)) :=
    ⟨fun P ↦ by
      convert Valued.isOpen_valuationSubring P.Completion
      ext x
      simp [Place.mem_integers_iff, Valuation.mem_valuationSubring_iff]⟩
  exact RestrictedProduct.isTopologicalRing (fun P : Place k F ↦ P.Completion)

variable {k F}

/-- Diagonal ring homomorphism $F \to \mathbb{A}_F$ for an algebraic function field $F / k$. -/
noncomputable def functionFieldAdeleRingHom (hF : IsFunctionField k F) :
    F →+* FunctionFieldAdeleRing k F where
  toFun x := ⟨fun P ↦ P.completionEmbedding x, by
    rw [Filter.eventually_cofinite]
    refine (Place.finite_setOf_ord_neg hF x).subset fun P hP ↦ ?_
    rw [Set.mem_ofPred_eq] at hP ⊢
    by_contra hge
    exact hP (P.completionPlace.mem_integers_iff_ord_nonneg.mpr
      (by rw [P.ord_completionEmbedding]; omega))⟩
  map_one' := Subtype.ext <| funext fun _ ↦ map_one _
  map_mul' x y := Subtype.ext <| funext fun _ ↦ map_mul _ x y
  map_zero' := Subtype.ext <| funext fun _ ↦ map_zero _
  map_add' x y := Subtype.ext <| funext fun _ ↦ map_add _ x y

/-- Coordinatewise evaluation of `functionFieldAdeleRingHom` at a place $P$. -/
@[simp, grind =]
lemma functionFieldAdeleRingHom_apply (hF : IsFunctionField k F) (x : F) (P : Place k F) :
    functionFieldAdeleRingHom hF x P = P.completionEmbedding x := rfl

/-- Principal idele homomorphism $F^\times \to* \mathbb{A}_F^\times$ for a function field
$F / k$. -/
noncomputable def functionFieldPrincipalIdeleHom (hF : IsFunctionField k F) :
    Fˣ →* FunctionFieldIdeleGroup k F :=
  Units.map (functionFieldAdeleRingHom hF).toMonoidHom

/-- Unfolding identity for `functionFieldPrincipalIdeleHom`. -/
lemma functionFieldPrincipalIdeleHom_def (hF : IsFunctionField k F) :
    functionFieldPrincipalIdeleHom hF = Units.map (functionFieldAdeleRingHom hF).toMonoidHom := rfl

/-- Coordinatewise evaluation of `functionFieldPrincipalIdeleHom` at a place $P$. -/
@[simp, grind =]
lemma functionFieldPrincipalIdeleHom_val_apply (hF : IsFunctionField k F) (x : Fˣ)
    (P : Place k F) :
    (functionFieldPrincipalIdeleHom hF x).val P = P.completionEmbedding (x : F) := rfl

/-- Single-place completion idele homomorphism $(F_P)^\times \to* \mathbb{A}_F^\times$ placing
$u$ at place $P$ and $1$ at all other places. -/
noncomputable def ofPlaceCompletionUnits (P : Place k F) :
    P.Completionˣ →* FunctionFieldIdeleGroup k F :=
  let _ := Classical.decEq (Place k F)
  Units.map (RestrictedProduct.mulSingleMonoidHom
    (fun Q : Place k F ↦ Q.completionPlace.integers) P)

/-- Unfolding identity for `ofPlaceCompletionUnits`. -/
lemma ofPlaceCompletionUnits_def (P : Place k F) :
    ofPlaceCompletionUnits P =
      let _ := Classical.decEq (Place k F)
      Units.map (RestrictedProduct.mulSingleMonoidHom
        (fun Q : Place k F ↦ Q.completionPlace.integers) P) := rfl

/-- Evaluating a single-place completion idele at its supporting place $P$ recovers $u$. -/
@[simp, grind =]
lemma ofPlaceCompletionUnits_val_same (P : Place k F) (u : P.Completionˣ) :
    (ofPlaceCompletionUnits P u).val P = (u : P.Completion) := by
  classical
  exact RestrictedProduct.mulSingle_eq_same
    (fun Q : Place k F ↦ Q.completionPlace.integers) P (u : P.Completion)

/-- Evaluating a single-place completion idele supported at $P$ at any place $Q \ne P$ yields
$1$. -/
lemma ofPlaceCompletionUnits_val_of_ne {P Q : Place k F} (hQP : Q ≠ P) (u : P.Completionˣ) :
    (ofPlaceCompletionUnits P u).val Q = 1 := by
  classical
  exact RestrictedProduct.mulSingle_eq_of_ne
    (fun R : Place k F ↦ R.completionPlace.integers) (u : P.Completion) hQP

/-- Local integral unit subgroup $\widehat{\mathcal{O}}_P^\times \hookrightarrow
\mathbb{A}_F^\times$ embedded at place $P$. -/
noncomputable def localUnitIdeleSubgroup (P : Place k F) :
    Subgroup (FunctionFieldIdeleGroup k F) :=
  (P.completionPlace.integers.toSubring.toSubmonoid.units).map (ofPlaceCompletionUnits P)

/-- Unfolding identity for `localUnitIdeleSubgroup`. -/
lemma localUnitIdeleSubgroup_def (P : Place k F) :
    localUnitIdeleSubgroup P =
      (P.completionPlace.integers.toSubring.toSubmonoid.units).map (ofPlaceCompletionUnits P) := rfl

/-- Membership characterization for `localUnitIdeleSubgroup`. -/
@[simp, grind =]
lemma mem_localUnitIdeleSubgroup_iff {P : Place k F} {z : FunctionFieldIdeleGroup k F} :
    z ∈ localUnitIdeleSubgroup P ↔
      ∃ u ∈ P.completionPlace.integers.toSubring.toSubmonoid.units,
        ofPlaceCompletionUnits P u = z := Iff.rfl

end AdelesAndIdeles

/-! ### Global idele degree and product formula -/

section IdeleDegree

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private lemma idele_coord_ne_zero (z : FunctionFieldIdeleGroup k F) (P : Place k F) :
    z.val P ≠ 0 :=
  left_ne_zero_of_mul_eq_one (congrArg (fun a : FunctionFieldAdeleRing k F ↦ a P) z.val_inv)

/-- Finite support of $P \mapsto \deg(P) \cdot \widehat{\mathrm{ord}}_P(z_P)$ across all places $P$
of $F / k$ for any idele $z \in \mathbb{A}_F^\times$. -/
theorem hasFiniteSupport_completionOrd_mul_degree (z : FunctionFieldIdeleGroup k F) :
    (Function.support fun P : Place k F ↦
      (P.degree : ℤ) * P.completionPlace.ord (z.val P)).Finite := by
  refine (z.val.property.and (z⁻¹).val.property).subset fun P hP ⟨hz1, hz2⟩ ↦ hP ?_
  have h1 : 0 ≤ P.completionPlace.ord (z.val P) :=
    P.completionPlace.mem_integers_iff_ord_nonneg.mp hz1
  have h2 : 0 ≤ P.completionPlace.ord ((z⁻¹).val P) :=
    P.completionPlace.mem_integers_iff_ord_nonneg.mp hz2
  have hmul : z.val P * (z⁻¹).val P = 1 :=
    congrArg (fun a : FunctionFieldAdeleRing k F ↦ a P) z.val_inv
  have hsum : P.completionPlace.ord (z.val P) + P.completionPlace.ord ((z⁻¹).val P) = 0 := by
    rw [← P.completionPlace.ord_mul (idele_coord_ne_zero z P) (idele_coord_ne_zero z⁻¹ P),
      hmul, P.completionPlace.ord_one]
  dsimp only
  rw [show P.completionPlace.ord (z.val P) = 0 by omega, mul_zero]

/-- Global idele degree $\deg(z) = \sum_{P \in \Omega(F/k)} \deg(P)\,
\widehat{\mathrm{ord}}_P(z_P) \in \mathbb{Z}$ of an idele $z \in \mathbb{A}_F^\times$. -/
noncomputable def ideleDegree (z : FunctionFieldIdeleGroup k F) : ℤ :=
  ∑ᶠ P : Place k F, (P.degree : ℤ) * P.completionPlace.ord (z.val P)

/-- Unfolding identity for `ideleDegree`. -/
lemma ideleDegree_def (z : FunctionFieldIdeleGroup k F) :
    ideleDegree z = ∑ᶠ P : Place k F, (P.degree : ℤ) * P.completionPlace.ord (z.val P) := rfl

/-- The identity idele has global idele degree $0$. -/
@[simp, grind =]
lemma ideleDegree_one : ideleDegree (1 : FunctionFieldIdeleGroup k F) = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun P ↦ by simp

/-- Global idele degree converts multiplication of ideles into addition in $\mathbb{Z}$. -/
@[simp, grind =]
lemma ideleDegree_mul (x y : FunctionFieldIdeleGroup k F) :
    ideleDegree (x * y) = ideleDegree x + ideleDegree y := by
  rw [ideleDegree_def, ideleDegree_def, ideleDegree_def,
    ← finsum_add_distrib (hasFiniteSupport_completionOrd_mul_degree x)
      (hasFiniteSupport_completionOrd_mul_degree y)]
  refine finsum_congr fun P ↦ ?_
  rw [Units.val_mul, RestrictedProduct.mul_apply,
    P.completionPlace.ord_mul (idele_coord_ne_zero x P) (idele_coord_ne_zero y P), mul_add]

variable (k F) in
/-- Global idele degree packaged as an additive group homomorphism on
`Additive (FunctionFieldIdeleGroup k F)`. -/
noncomputable def ideleDegreeHom : Additive (FunctionFieldIdeleGroup k F) →+ ℤ where
  toFun z := ideleDegree (Additive.toMul z)
  map_zero' := ideleDegree_one
  map_add' x y := by rw [toMul_add, ideleDegree_mul]

/-- Unfolding identity for `ideleDegreeHom`. -/
lemma ideleDegreeHom_def (z : Additive (FunctionFieldIdeleGroup k F)) :
    ideleDegreeHom k F z = ideleDegree (Additive.toMul z) := rfl

/-- Evaluating `ideleDegreeHom` on `Additive.ofMul z` recovers `ideleDegree z`. -/
@[simp, grind =]
lemma ideleDegreeHom_ofMul (z : FunctionFieldIdeleGroup k F) :
    ideleDegreeHom k F (Additive.ofMul z) = ideleDegree z := rfl

/-- Inverting an idele negates its global idele degree. -/
@[simp, grind =]
lemma ideleDegree_inv (z : FunctionFieldIdeleGroup k F) : ideleDegree z⁻¹ = -ideleDegree z :=
  eq_neg_of_add_eq_zero_left (by rw [← ideleDegree_mul, inv_mul_cancel, ideleDegree_one])

/-- Natural-number powers scale global idele degree multiplicatively. -/
@[simp, grind =]
lemma ideleDegree_pow (z : FunctionFieldIdeleGroup k F) (n : ℕ) :
    ideleDegree (z ^ n) = n * ideleDegree z := by
  rw [← ideleDegreeHom_ofMul, ofMul_pow, map_nsmul, ideleDegreeHom_ofMul, nsmul_eq_mul]

/-- Integer powers scale global idele degree multiplicatively. -/
@[simp, grind =]
lemma ideleDegree_zpow (z : FunctionFieldIdeleGroup k F) (n : ℤ) :
    ideleDegree (z ^ n) = n * ideleDegree z := by
  rw [← ideleDegreeHom_ofMul, ofMul_zpow, map_zsmul, ideleDegreeHom_ofMul, zsmul_eq_mul,
    Int.cast_id]

/-- Evaluation of `TauCeti.FunctionField.ideleDegree` on a single-place completion idele. -/
@[simp, grind =]
theorem ideleDegree_ofPlaceCompletionUnits (P : Place k F) (u : P.Completionˣ) :
    ideleDegree (ofPlaceCompletionUnits P u) =
      (P.degree : ℤ) * P.completionPlace.ord (u : P.Completion) := by
  rw [ideleDegree_def, finsum_eq_single _ P]
  · rw [ofPlaceCompletionUnits_val_same]
  · intro Q hQ; rw [ofPlaceCompletionUnits_val_of_ne hQ, Q.completionPlace.ord_one, mul_zero]

/-- Product-formula triviality of `TauCeti.FunctionField.ideleDegree` on principal ideles
$F^\times$, deduced directly from `TauCeti.Divisor.degree_principal`. -/
@[simp, grind =]
theorem ideleDegree_principal (hF : IsFunctionField k F) (x : Fˣ) :
    ideleDegree (functionFieldPrincipalIdeleHom hF x) = 0 := by
  rw [ideleDegree_def]
  have hcongr : (fun P : Place k F ↦ (P.degree : ℤ) *
      P.completionPlace.ord ((functionFieldPrincipalIdeleHom hF x).val P)) =
      fun P : Place k F ↦ (P.degree : ℤ) * P.ord (x : F) :=
    funext fun P ↦ by rw [functionFieldPrincipalIdeleHom_val_apply, P.ord_completionEmbedding]
  rw [hcongr, finsum_eq_sum_of_support_subset _ (s := (Divisor.principal hF x).support)]
  · calc ∑ P ∈ (Divisor.principal hF x).support, (P.degree : ℤ) * P.ord (x : F)
        = ∑ P ∈ (Divisor.principal hF x).support, (Divisor.principal hF x) P * (P.degree : ℤ) :=
          Finset.sum_congr rfl fun P _ ↦ by
            change (P.degree : ℤ) * P.ord (x : F) =
              (Divisor.principal hF x).coeff P * (P.degree : ℤ)
            rw [Divisor.coeff_principal, mul_comm]
      _ = Divisor.degree (Divisor.principal hF x) := (Divisor.degree_eq_sum_support _).symm
      _ = 0 := Divisor.degree_principal hF x
  · intro P hP
    exact Finset.mem_coe.mpr <| (Divisor.mem_support_principal_iff hF).mpr fun h0 ↦
      hP (by simp [h0])

/-- Every local integral unit $z \in \widehat{\mathcal{O}}_P^\times \hookrightarrow
\mathbb{A}_F^\times$ has global idele degree $0$. -/
theorem ideleDegree_mem_localUnitIdeleSubgroup {P : Place k F} {z : FunctionFieldIdeleGroup k F}
    (hz : z ∈ localUnitIdeleSubgroup P) : ideleDegree z = 0 := by
  rcases hz with ⟨u, hu, rfl⟩
  rw [ideleDegree_ofPlaceCompletionUnits]
  have hu1 : 0 ≤ P.completionPlace.ord (u : P.Completion) :=
    P.completionPlace.mem_integers_iff_ord_nonneg.mp hu.1
  have hu2 : 0 ≤ P.completionPlace.ord ((u⁻¹ : P.Completionˣ) : P.Completion) :=
    P.completionPlace.mem_integers_iff_ord_nonneg.mp hu.2
  rw [Units.val_inv_eq_inv_val, P.completionPlace.ord_inv] at hu2
  rw [show P.completionPlace.ord (u : P.Completion) = 0 by omega, mul_zero]

/-- For every place $P$ of $F / k$, there exists a single-place uniformizer idele
$z \in \mathbb{A}_F^\times$ supported at $P$ with global idele degree $\deg(P)$. -/
theorem exists_ideleDegree_eq_degree (P : Place k F) :
    ∃ z : FunctionFieldIdeleGroup k F, ideleDegree z = (P.degree : ℤ) := by
  obtain ⟨π, hπ0, hπ1⟩ := P.completionPlace.exists_ne_zero_ord_eq 1
  exact ⟨ofPlaceCompletionUnits P (Units.mk0 π hπ0), by
    rw [ideleDegree_ofPlaceCompletionUnits, Units.val_mk0, hπ1, mul_one]⟩

end IdeleDegree

/-! ### Constant-field restriction, Frobenius compatibility, and unramified Artin symbols -/

section ConstantFieldAndArtinSymbol

section ConstantField

variable (k K L : Type*) [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
  [IsScalarTower k K L]

/-- Restriction homomorphism $\mathrm{Gal}(L/K) \to* \mathrm{Gal}(\mathbb{F}_L / k)$ from the
Galois group of an extension $L/K$ of $k$-fields to the $k$-automorphism group of the relative
algebraic closure `algebraicClosure k L`. -/
def galRestrictConstantField :
    (L ≃ₐ[K] L) →* (algebraicClosure k L ≃ₐ[k] algebraicClosure k L) where
  toFun σ :=
    { toFun := fun c ↦ ⟨σ c.val, mem_algebraicClosure_iff.mpr
        ((isAlgebraic_algHom_iff (σ.restrictScalars k).toAlgHom σ.injective).mpr
          (mem_algebraicClosure_iff.mp c.property))⟩
      invFun := fun c ↦ ⟨σ.symm c.val, mem_algebraicClosure_iff.mpr
        ((isAlgebraic_algHom_iff (σ.symm.restrictScalars k).toAlgHom σ.symm.injective).mpr
          (mem_algebraicClosure_iff.mp c.property))⟩
      left_inv := fun c ↦ Subtype.ext (σ.symm_apply_apply c.val)
      right_inv := fun c ↦ Subtype.ext (σ.apply_symm_apply c.val)
      map_mul' := fun a b ↦ Subtype.ext (map_mul σ a.val b.val)
      map_add' := fun a b ↦ Subtype.ext (map_add σ a.val b.val)
      map_smul' := fun r c ↦ Subtype.ext (map_smul (σ.restrictScalars k) r c.val) }
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

/-- Coercion of `galRestrictConstantField` to $L$ coincides with the action of $\sigma$. -/
@[simp, grind =]
lemma galRestrictConstantField_apply_coe (σ : L ≃ₐ[K] L) (c : algebraicClosure k L) :
    (galRestrictConstantField k K L σ c : L) = σ c.val := rfl

variable {k K L} in
private lemma residueAut_conj_smul [Algebra.IsIntegral K L] {Q : Place k L} {σ : L ≃ₐ[K] L}
    (hσ : σ ∈ Q.integers.decompositionSubgroup K) (τ : L ≃ₐ[K] L)
    (hσ' : τ * σ * τ⁻¹ ∈ (τ • Q).integers.decompositionSubgroup K) (x : (τ • Q).ResidueField) :
    Place.residueAut K (τ • Q) ⟨τ * σ * τ⁻¹, hσ'⟩ x =
      Place.residueFieldEquivMap (τ.restrictScalars k) Q
        (Place.residueAut K Q ⟨σ, hσ⟩
          ((Place.residueFieldEquivMap (τ.restrictScalars k) Q).symm x)) := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := (τ • Q).integers) x
  let b : Q.integers := (Place.integersEquivMap (τ.restrictScalars k) Q).symm a
  have hsymm : (Place.residueFieldEquivMap (τ.restrictScalars k) Q).symm
      (IsLocalRing.residue (τ • Q).integers a) = IsLocalRing.residue Q.integers b := by
    rw [AlgEquiv.symm_apply_eq, Place.residueFieldEquivMap_residue]
    exact congrArg (IsLocalRing.residue (τ • Q).integers)
      ((Place.integersEquivMap (τ.restrictScalars k) Q).apply_symm_apply a).symm
  rw [Place.residueAut_residue, hsymm, Place.residueAut_residue,
    Place.residueFieldEquivMap_residue]
  refine congrArg (IsLocalRing.residue (τ • Q).integers) (Subtype.ext ?_)
  rw [ValuationSubring.coe_decompositionSubgroup_smul, Place.coe_integersEquivMap,
    ValuationSubring.coe_decompositionSubgroup_smul, Place.coe_integersEquivMap_symm]
  rfl

end ConstantField

section FrobeniusCompatibility

variable (Fq : Type*) [Field Fq] [Fintype Fq]

/-- Arithmetic $q$-power Frobenius automorphism $x \mapsto x^{|\mathbb{F}_q|}$ on the constant
field `algebraicClosure Fq L` of an $\mathbb{F}_q$-field $L$. -/
noncomputable def constantFieldFrobenius (L : Type*) [Field L] [Algebra Fq L] :
    algebraicClosure Fq L ≃ₐ[Fq] algebraicClosure Fq L :=
  FiniteField.frobeniusAlgEquivOfAlgebraic Fq (algebraicClosure Fq L)

/-- Unfolding identity for `constantFieldFrobenius`. -/
lemma constantFieldFrobenius_def (L : Type*) [Field L] [Algebra Fq L] :
    constantFieldFrobenius Fq L =
      FiniteField.frobeniusAlgEquivOfAlgebraic Fq (algebraicClosure Fq L) := rfl

/-- Evaluation of `constantFieldFrobenius` as raising to the $|\mathbb{F}_q|$-th power. -/
@[simp, grind =]
lemma constantFieldFrobenius_apply (L : Type*) [Field L] [Algebra Fq L]
    (c : algebraicClosure Fq L) :
    constantFieldFrobenius Fq L c = c ^ Fintype.card Fq := rfl

private lemma constantFieldFrobenius_pow_coe {L : Type*} [Field L] [Algebra Fq L]
    (c : algebraicClosure Fq L) (d : ℕ) :
    (((constantFieldFrobenius Fq L) ^ d) c : L) = (c : L) ^ (Fintype.card Fq ^ d) := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', AlgEquiv.mul_apply, constantFieldFrobenius_apply,
      SubmonoidClass.coe_pow, ih, ← pow_mul, pow_succ]

variable (K L : Type*) [Field K] [Field L] [Algebra Fq K] [Algebra Fq L] [Algebra K L]
  [IsScalarTower Fq K L]

/-- Degree-$n$ Frobenius compatibility predicate: $g \in \mathrm{Gal}(L/K)$ restricts on the
constant field `algebraicClosure Fq L` to $\mathrm{Frob}_{\mathbb{F}_L / \mathbb{F}_q}^n$. -/
def IsFrobeniusCompatibleAtDeg (g : L ≃ₐ[K] L) (n : ℤ) : Prop :=
  galRestrictConstantField Fq K L g = (constantFieldFrobenius Fq L) ^ n

/-- Characterization of `IsFrobeniusCompatibleAtDeg` by constant-field restriction. -/
@[simp, grind =]
theorem isFrobeniusCompatibleAtDeg_iff (g : L ≃ₐ[K] L) (n : ℤ) :
    IsFrobeniusCompatibleAtDeg Fq K L g n ↔
      galRestrictConstantField Fq K L g = (constantFieldFrobenius Fq L) ^ n := Iff.rfl

variable {Fq K L} in
/-- In a geometric extension (`IsIntegrallyClosedIn Fq L`, i.e., $\mathbb{F}_L = \mathbb{F}_q$),
every automorphism $g \in \mathrm{Gal}(L/K)$ is Frobenius-compatible at every integer degree
$n \in \mathbb{Z}$. -/
theorem isFrobeniusCompatibleAtDeg_of_isIntegrallyClosedIn
    (hgeom : IsIntegrallyClosedIn Fq L) (g : L ≃ₐ[K] L) (n : ℤ) :
    IsFrobeniusCompatibleAtDeg Fq K L g n := by
  have hbot : algebraicClosure Fq L = ⊥ :=
    algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.mpr hgeom
  rw [isFrobeniusCompatibleAtDeg_iff]
  apply AlgEquiv.ext
  intro c
  have hmem : (c : L) ∈ (⊥ : IntermediateField Fq L) := hbot ▸ c.property
  obtain ⟨x, hx⟩ := IntermediateField.mem_bot.mp hmem
  have hcx : algebraMap Fq (algebraicClosure Fq L) x = c := Subtype.ext hx
  rw [← hcx, AlgEquiv.commutes, AlgEquiv.commutes]

end FrobeniusCompatibility

section UnramifiedPlaceArtinSymbol

variable (Fq K L : Type*) [Field Fq] [Fintype Fq] [Field K] [Field L]
  [Algebra Fq K] [Algebra Fq L] [Algebra K L] [IsScalarTower Fq K L] [Algebra.IsIntegral K L]

/-- Canonical predicate asserting that $\sigma \in \mathrm{Gal}(L/K)$ is an unramified local
Artin symbol at a place $P \in \Omega(K / \mathbb{F}_q)$: $P$ is unramified in $L$
(`TauCeti.Place.IsUnramified`) and there exists a place $Q \in \Omega(L / \mathbb{F}_q)$ lying over
$P$ such that $\sigma$ belongs to the decomposition group of $Q$ over $K$ and acts on the residue
field `Q.ResidueField` via `TauCeti.Place.residueAut` as the arithmetic Frobenius
$x \mapsto x^{q^{\deg(P)}}$. -/
def HasUnramifiedPlaceArtinSymbol (P : Place Fq K) (σ : L ≃ₐ[K] L) : Prop :=
  P.IsUnramified (k' := Fq) (F' := L) ∧
    ∃ (Q : Place Fq L), Q.restrict Fq K = P ∧
      ∃ (hσ : σ ∈ Q.integers.decompositionSubgroup K),
        ∀ x : Q.ResidueField,
          Place.residueAut K Q ⟨σ, hσ⟩ x = x ^ (Fintype.card Fq ^ P.degree)

/-- Unfolding characterization of `HasUnramifiedPlaceArtinSymbol`. -/
@[grind =]
theorem hasUnramifiedPlaceArtinSymbol_iff (P : Place Fq K) (σ : L ≃ₐ[K] L) :
    HasUnramifiedPlaceArtinSymbol Fq K L P σ ↔
      P.IsUnramified (k' := Fq) (F' := L) ∧
        ∃ (Q : Place Fq L), Q.restrict Fq K = P ∧
          ∃ (hσ : σ ∈ Q.integers.decompositionSubgroup K),
            ∀ x : Q.ResidueField,
              Place.residueAut K Q ⟨σ, hσ⟩ x = x ^ (Fintype.card Fq ^ P.degree) := Iff.rfl

variable {Fq K L}

/-- Any place admitting an unramified local Artin symbol is unramified in $L$. -/
lemma HasUnramifiedPlaceArtinSymbol.isUnramified {P : Place Fq K} {σ : L ≃ₐ[K] L}
    (h : HasUnramifiedPlaceArtinSymbol Fq K L P σ) :
    P.IsUnramified (k' := Fq) (F' := L) := h.1

/-- For an algebraic function field $K / \mathbb{F}_q$, the residue-field power condition in
`TauCeti.FunctionField.HasUnramifiedPlaceArtinSymbol` coincides with equality of
`TauCeti.Place.residueAut` and `FiniteField.frobeniusAlgEquivOfAlgebraic`. -/
theorem hasUnramifiedPlaceArtinSymbol_iff_residueAut_eq_frobenius
    (hK : IsFunctionField Fq K) (P : Place Fq K) (σ : L ≃ₐ[K] L) :
    HasUnramifiedPlaceArtinSymbol Fq K L P σ ↔
      P.IsUnramified (k' := Fq) (F' := L) ∧
        ∃ (Q : Place Fq L) (hQ : Q.restrict Fq K = P)
          (hσ : σ ∈ Q.integers.decompositionSubgroup K),
          let _ : FiniteDimensional Fq (Q.restrict Fq K).ResidueField :=
            hQ ▸ P.finiteDimensional_residueField hK
          let _ : Finite (Q.restrict Fq K).ResidueField := Module.finite_of_finite Fq
          let _ : Fintype (Q.restrict Fq K).ResidueField :=
            Fintype.ofFinite (Q.restrict Fq K).ResidueField
          Place.residueAut K Q ⟨σ, hσ⟩ =
            FiniteField.frobeniusAlgEquivOfAlgebraic (Q.restrict Fq K).ResidueField
              Q.ResidueField := by
  rw [hasUnramifiedPlaceArtinSymbol_iff]
  refine and_congr_right fun _ ↦ exists_congr fun Q ↦ ?_
  constructor <;> rintro ⟨hQ, hσ, h⟩ <;> refine ⟨hQ, hσ, ?_⟩ <;>
    let _ : FiniteDimensional Fq (Q.restrict Fq K).ResidueField :=
      hQ ▸ P.finiteDimensional_residueField hK <;>
    let _ : Finite (Q.restrict Fq K).ResidueField := Module.finite_of_finite Fq <;>
    let _ : Fintype (Q.restrict Fq K).ResidueField := Fintype.ofFinite _ <;>
    have hcard : Fintype.card (Q.restrict Fq K).ResidueField = Fintype.card Fq ^ P.degree := by
      rw [Module.card_eq_pow_finrank (K := Fq) (V := (Q.restrict Fq K).ResidueField),
        ← Place.degree_eq_finrank, hQ]
  · exact AlgEquiv.ext fun x ↦ by
      rw [h x, FiniteField.frobeniusAlgEquivOfAlgebraic_apply, hcard]
  · exact fun x ↦ by rw [h, FiniteField.frobeniusAlgEquivOfAlgebraic_apply, hcard]

/-- Any unramified local Artin symbol $\sigma \in \mathrm{Gal}(L/K)$ at $P \in \Omega(K)$ restricts
on the constant field `algebraicClosure Fq L` to
$\mathrm{Frob}_{\mathbb{F}_L / \mathbb{F}_q}^{\deg(P)}$. -/
theorem HasUnramifiedPlaceArtinSymbol.isFrobeniusCompatibleAtDeg {P : Place Fq K}
    {σ : L ≃ₐ[K] L} (h : HasUnramifiedPlaceArtinSymbol Fq K L P σ) :
    IsFrobeniusCompatibleAtDeg Fq K L σ (P.degree : ℤ) := by
  obtain ⟨_, Q, _, hσ, hfrob⟩ := h
  rw [isFrobeniusCompatibleAtDeg_iff, zpow_natCast]
  ext c
  rw [galRestrictConstantField_apply_coe, constantFieldFrobenius_pow_coe]
  let c' : Q.integers := ⟨c.val, Q.mem_integers_of_mem_algebraicClosure c.property⟩
  let g : Q.integers.decompositionSubgroup K := ⟨σ, hσ⟩
  have hres : IsLocalRing.residue Q.integers (g • c' - c' ^ (Fintype.card Fq ^ P.degree)) = 0 := by
    rw [map_sub, map_pow, ← Place.residueAut_residue K Q g c', hfrob, sub_self]
  have hlt : Q.valuation (σ c.val - c.val ^ (Fintype.card Fq ^ P.degree)) < 1 := by
    simpa [c', g, ValuationSubring.coe_decompositionSubgroup_smul] using
      Q.residue_eq_zero_iff_valuation_lt_one.mp hres
  have halg : IsAlgebraic Fq (σ c.val - c.val ^ (Fintype.card Fq ^ P.degree)) :=
    mem_algebraicClosure_iff.mp <|
      sub_mem (galRestrictConstantField Fq K L σ c).property (pow_mem c.property _)
  by_contra hne
  exact lt_irrefl 1 (Q.valuation_eq_one_of_isAlgebraic halg (sub_ne_zero.mpr hne) ▸ hlt)

/-- On the trivial extension $L = K$, the identity automorphism $1 \in \mathrm{Gal}(K/K)$ is an
unramified local Artin symbol at every place $P \in \Omega(K / \mathbb{F}_q)$. -/
theorem hasUnramifiedPlaceArtinSymbol_self (hK : IsFunctionField Fq K) (P : Place Fq K) :
    HasUnramifiedPlaceArtinSymbol Fq K K P 1 := by
  have hunram : P.IsUnramified (k' := Fq) (F' := K) := by
    rw [Place.isUnramified_iff]
    refine ⟨⟨P, P.restrict_self⟩, fun Q _ ↦ ⟨Place.ramificationIdx_self Q, ?_⟩⟩
    have _ : FiniteDimensional Fq Q.ResidueField := Q.finiteDimensional_residueField hK
    exact Algebra.isSeparable_tower_top_of_isSeparable Fq (Q.restrict Fq K).ResidueField
      Q.ResidueField
  refine ⟨hunram, P, P.restrict_self, Subgroup.one_mem _, fun x ↦ ?_⟩
  let _ : FiniteDimensional Fq P.ResidueField := P.finiteDimensional_residueField hK
  let _ : Finite P.ResidueField := Module.finite_of_finite Fq
  let _ : Fintype P.ResidueField := Fintype.ofFinite P.ResidueField
  have hcard : Fintype.card Fq ^ P.degree = Fintype.card P.ResidueField := by
    rw [Place.degree_eq_finrank, ← Module.card_eq_pow_finrank (K := Fq) (V := P.ResidueField)]
  have h1 : (⟨(1 : K ≃ₐ[K] K), Subgroup.one_mem _⟩ : P.integers.decompositionSubgroup K) = 1 := rfl
  rw [h1, map_one, AlgEquiv.one_apply, hcard, FiniteField.pow_card]

/-- Conjugating an unramified local Artin symbol by any $\tau \in \mathrm{Gal}(L/K)$ yields an
unramified local Artin symbol at the same place $P$ (corresponding to the conjugate place
$\tau \cdot Q$). -/
theorem HasUnramifiedPlaceArtinSymbol.conj {P : Place Fq K} {σ : L ≃ₐ[K] L}
    (h : HasUnramifiedPlaceArtinSymbol Fq K L P σ) (τ : L ≃ₐ[K] L) :
    HasUnramifiedPlaceArtinSymbol Fq K L P (τ * σ * τ⁻¹) := by
  obtain ⟨hunram, Q, hQ, hσ, hfrob⟩ := h
  have hσ' : τ * σ * τ⁻¹ ∈ (τ • Q).integers.decompositionSubgroup K := by
    rw [Place.decompositionSubgroup_integers_smul]; exact ⟨σ, hσ, rfl⟩
  refine ⟨hunram, τ • Q, by rw [Place.restrict_smul, hQ], hσ', fun x ↦ ?_⟩
  rw [residueAut_conj_smul hσ τ hσ' x, hfrob, map_pow, AlgEquiv.apply_symm_apply]

/-- **Existence of unramified local Artin symbols**: in any finite Galois extension $L / K$ of
an algebraic function field $K / \mathbb{F}_q$, every unramified place $P \in \Omega(K)$ admits an
unramified local Artin symbol $\sigma \in \mathrm{Gal}(L/K)$. -/
theorem exists_hasUnramifiedPlaceArtinSymbol [FiniteDimensional K L] [IsGalois K L]
    (hK : IsFunctionField Fq K) {P : Place Fq K} (hP : P.IsUnramified (k' := Fq) (F' := L)) :
    ∃ σ : L ≃ₐ[K] L, HasUnramifiedPlaceArtinSymbol Fq K L P σ := by
  obtain ⟨Q, hQ⟩ := hP.exists_restrict_eq
  let _ : FiniteDimensional Fq (Q.restrict Fq K).ResidueField :=
    hQ ▸ P.finiteDimensional_residueField hK
  let _ : Finite (Q.restrict Fq K).ResidueField := Module.finite_of_finite Fq
  let _ : Fintype (Q.restrict Fq K).ResidueField := Fintype.ofFinite _
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic (Q.restrict Fq K).ResidueField Q.ResidueField
  obtain ⟨g, hg⟩ := Place.residueAut_surjective K Q φ
  exact ⟨(g : L ≃ₐ[K] L),
    (hasUnramifiedPlaceArtinSymbol_iff_residueAut_eq_frobenius hK P _).mpr ⟨hP, Q, hQ, g.property,
      hg⟩⟩

/-- **Uniqueness up to conjugacy of the unramified local Artin symbol**: in any finite Galois
extension $L / K$, any two unramified local Artin symbols $\sigma_1, \sigma_2 \in \mathrm{Gal}(L/K)$
at the same place $P \in \Omega(K)$ are conjugate in $\mathrm{Gal}(L/K)$. -/
theorem HasUnramifiedPlaceArtinSymbol.isConj [FiniteDimensional K L] [IsGalois K L]
    {P : Place Fq K} {σ₁ σ₂ : L ≃ₐ[K] L}
    (h₁ : HasUnramifiedPlaceArtinSymbol Fq K L P σ₁)
    (h₂ : HasUnramifiedPlaceArtinSymbol Fq K L P σ₂) :
    IsConj σ₁ σ₂ := by
  obtain ⟨hunram, Q₁, hQ₁, hσ₁, hfrob₁⟩ := h₁
  obtain ⟨_, Q₂, hQ₂, hσ₂, hfrob₂⟩ := h₂
  obtain ⟨τ, hτ⟩ := Place.exists_smul_eq_of_restrict_eq (hQ₁.trans hQ₂.symm)
  have hσ₁' : τ * σ₁ * τ⁻¹ ∈ Q₂.integers.decompositionSubgroup K := by
    rw [← hτ, Place.decompositionSubgroup_integers_smul]; exact ⟨σ₁, hσ₁, rfl⟩
  have hres_eq : Place.residueAut K Q₂ ⟨τ * σ₁ * τ⁻¹, hσ₁'⟩ =
      Place.residueAut K Q₂ ⟨σ₂, hσ₂⟩ := by
    subst hτ; ext x
    rw [residueAut_conj_smul hσ₁ τ hσ₁' x, hfrob₁, map_pow, AlgEquiv.apply_symm_apply, hfrob₂]
  have hker : (⟨τ * σ₁ * τ⁻¹, hσ₁'⟩ : Q₂.integers.decompositionSubgroup K)⁻¹ * ⟨σ₂, hσ₂⟩ ∈
      Q₂.integers.inertiaSubgroup K := by
    rw [← Place.ker_residueAut K Q₂, MonoidHom.mem_ker, map_mul, map_inv, hres_eq, inv_mul_cancel]
  have _ : Algebra.IsSeparable (Q₂.restrict Fq K).ResidueField Q₂.ResidueField :=
    hunram.isSeparable hQ₂
  have hcard : Nat.card (Q₂.integers.inertiaSubgroup K) = 1 := by
    rw [Place.card_inertiaSubgroup K Q₂, hunram.ramificationIdx_eq_one hQ₂]
  have h1 : (⟨τ * σ₁ * τ⁻¹, hσ₁'⟩ : Q₂.integers.decompositionSubgroup K)⁻¹ * ⟨σ₂, hσ₂⟩ = 1 :=
    congrArg Subtype.val ((Nat.card_eq_one_iff_unique.mp hcard).1.elim ⟨_, hker⟩ 1)
  exact isConj_iff.mpr ⟨τ, congrArg Subtype.val (inv_mul_eq_one.mp h1)⟩

/-- **Exact uniqueness in abelian extensions**: when $\mathrm{Gal}(L/K)$ is commutative, at most
one automorphism $\sigma \in \mathrm{Gal}(L/K)$ is an unramified local Artin symbol at $P$. -/
theorem HasUnramifiedPlaceArtinSymbol.eq_of_isMulCommutative [FiniteDimensional K L]
    [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)] {P : Place Fq K} {σ₁ σ₂ : L ≃ₐ[K] L}
    (h₁ : HasUnramifiedPlaceArtinSymbol Fq K L P σ₁)
    (h₂ : HasUnramifiedPlaceArtinSymbol Fq K L P σ₂) : σ₁ = σ₂ := by
  obtain ⟨τ, hτ⟩ := isConj_iff.mp (h₁.isConj h₂)
  rw [← hτ, IsMulCommutative.is_comm.comm τ σ₁, mul_assoc, mul_inv_cancel, mul_one]

end UnramifiedPlaceArtinSymbol

section PlaceFrobeniusAndCounting

variable (Fq K L : Type*) [Field Fq] [Fintype Fq] [Field K] [Field L]
  [Algebra Fq K] [Algebra Fq L] [Algebra K L] [IsScalarTower Fq K L] [Algebra.IsIntegral K L]

/-- The set of places $P \in \Omega(K / \mathbb{F}_q)$ unramified in $L$ whose Artin conjugacy
class in $\mathrm{Gal}(L/K)$ is $C$. -/
def placeFrobeniusSet (C : ConjClasses (L ≃ₐ[K] L)) : Set (Place Fq K) :=
  {P | ∃ σ ∈ C.carrier, HasUnramifiedPlaceArtinSymbol Fq K L P σ}

/-- Membership characterization for `placeFrobeniusSet`. -/
@[simp, grind =]
theorem mem_placeFrobeniusSet_iff {C : ConjClasses (L ≃ₐ[K] L)} {P : Place Fq K} :
    P ∈ placeFrobeniusSet Fq K L C ↔
      ∃ σ ∈ C.carrier, HasUnramifiedPlaceArtinSymbol Fq K L P σ := Iff.rfl

/-- Every place in `TauCeti.FunctionField.placeFrobeniusSet` is unramified in $L$, hence avoids
`TauCeti.Place.branchPlaces`. -/
theorem placeFrobeniusSet_subset_compl_branchPlaces (C : ConjClasses (L ≃ₐ[K] L)) :
    placeFrobeniusSet Fq K L C ⊆ (Place.branchPlaces Fq L)ᶜ :=
  fun _ ⟨_, _, hP⟩ hbr ↦ (Place.mem_branchPlaces_iff.mp hbr) hP.isUnramified

/-- For a conjugacy class `ConjClasses.mk σ`, a place $P$ lies in
`TauCeti.FunctionField.placeFrobeniusSet` precisely when $\sigma$ is an unramified local Artin
symbol at $P$. -/
theorem mem_placeFrobeniusSet_mk_iff {P : Place Fq K} {σ : L ≃ₐ[K] L} :
    P ∈ placeFrobeniusSet Fq K L (ConjClasses.mk σ) ↔
      HasUnramifiedPlaceArtinSymbol Fq K L P σ := by
  refine ⟨fun ⟨σ', hσ', hP⟩ ↦ ?_, fun hP ↦ ⟨σ, ConjClasses.mem_carrier_iff_mk_eq.mpr rfl, hP⟩⟩
  have hconj : IsConj σ' σ := by
    simpa [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] using hσ'
  obtain ⟨τ, hτ⟩ := isConj_iff.mp hconj
  exact hτ ▸ hP.conj τ

/-- Distinct conjugacy classes of a finite Galois extension have disjoint Frobenius place sets. -/
theorem disjoint_placeFrobeniusSet [FiniteDimensional K L] [IsGalois K L]
    {C₁ C₂ : ConjClasses (L ≃ₐ[K] L)} (hne : C₁ ≠ C₂) :
    Disjoint (placeFrobeniusSet Fq K L C₁) (placeFrobeniusSet Fq K L C₂) :=
  Set.disjoint_left.mpr fun _ ⟨_, hσ₁, hP₁⟩ ⟨_, hσ₂, hP₂⟩ ↦
    hne <| (ConjClasses.mem_carrier_iff_mk_eq.mp hσ₁).symm.trans <|
      (ConjClasses.mk_eq_mk_iff_isConj.mpr (hP₁.isConj hP₂)).trans
        (ConjClasses.mem_carrier_iff_mk_eq.mp hσ₂)

variable {Fq K} in
/-- On the trivial extension $L = K$ of an algebraic function field $K / \mathbb{F}_q$, the unique
Frobenius place set is all of $\Omega(K / \mathbb{F}_q)$. -/
@[simp]
theorem placeFrobeniusSet_self (hK : IsFunctionField Fq K) (C : ConjClasses (K ≃ₐ[K] K)) :
    placeFrobeniusSet Fq K K C = Set.univ := by
  have _ : Subsingleton (K ≃ₐ[K] K) :=
    ⟨fun a b ↦ AlgEquiv.ext fun x ↦ (a.commutes x).trans (b.commutes x).symm⟩
  have _ : Subsingleton (ConjClasses (K ≃ₐ[K] K)) := Quot.Subsingleton
  exact Set.eq_univ_of_forall fun P ↦
    ⟨1, ConjClasses.mem_carrier_iff_mk_eq.mpr (Subsingleton.elim _ _),
      hasUnramifiedPlaceArtinSymbol_self hK P⟩

/-- Chebotarev place-counting function $|\{P \in \Omega(K / \mathbb{F}_q) \setminus S :
\deg(P) = n \text{ and } P \in \mathrm{placeFrobeniusSet}(C)\}|$ for an excluded place set $S$,
conjugacy class $C \in \mathrm{ConjClasses}(\mathrm{Gal}(L/K))$, and degree $n \in \mathbb{N}$. -/
noncomputable def chebotarevPlaceCount (S : Set (Place Fq K))
    (C : ConjClasses (L ≃ₐ[K] L)) (n : ℕ) : ℕ :=
  ({P : Place Fq K | P ∉ S ∧ P.degree = n ∧ P ∈ placeFrobeniusSet Fq K L C}).ncard

/-- Unfolding identity for `chebotarevPlaceCount`. -/
lemma chebotarevPlaceCount_def (S : Set (Place Fq K))
    (C : ConjClasses (L ≃ₐ[K] L)) (n : ℕ) :
    chebotarevPlaceCount Fq K L S C n =
      ({P : Place Fq K | P ∉ S ∧ P.degree = n ∧ P ∈ placeFrobeniusSet Fq K L C}).ncard := rfl

variable {Fq K L}

/-- No place of an algebraic function field has degree $0$, so the degree-$0$ Chebotarev place
count vanishes. -/
@[simp, grind =]
lemma chebotarevPlaceCount_zero (hK : IsFunctionField Fq K)
    (S : Set (Place Fq K)) (C : ConjClasses (L ≃ₐ[K] L)) :
    chebotarevPlaceCount Fq K L S C 0 = 0 := by
  have hempty : {P : Place Fq K | P ∉ S ∧ P.degree = 0 ∧ P ∈ placeFrobeniusSet Fq K L C} = ∅ :=
    Set.eq_empty_of_forall_notMem fun P hP ↦
      (P.one_le_degree_of_isFunctionField hK).not_gt (by have := hP.2.1; omega)
  rw [chebotarevPlaceCount_def, hempty, Set.ncard_empty]

private lemma ncard_le_add_symmDiff {α : Type*} {A B D : Set α}
    (hB : B.Finite) (hD : D.Finite) (hsub : A \ B ⊆ D) : A.ncard ≤ B.ncard + D.ncard :=
  calc A.ncard ≤ (B ∪ (A \ B)).ncard := Set.ncard_le_ncard
        (fun x hx ↦ by by_cases h : x ∈ B <;> simp [h, hx]) (hB.union (hD.subset hsub))
    _ ≤ B.ncard + (A \ B).ncard := Set.ncard_union_le B (A \ B)
    _ ≤ B.ncard + D.ncard := Nat.add_le_add_left (Set.ncard_le_ncard hsub hD) _

/-- Finite-set stability of `TauCeti.FunctionField.chebotarevPlaceCount`: changing the excluded
set of places from $S_1$ to $S_2$ changes the count by at most $|S_1 \triangle S_2|$. -/
theorem abs_chebotarevPlaceCount_sub_le_ncard (hK : IsFunctionField Fq K)
    {S₁ S₂ : Set (Place Fq K)} (hdiff : (symmDiff S₁ S₂).Finite)
    (C : ConjClasses (L ≃ₐ[K] L)) (n : ℕ) :
    |(chebotarevPlaceCount Fq K L S₁ C n : ℝ) -
      (chebotarevPlaceCount Fq K L S₂ C n : ℝ)| ≤ ((symmDiff S₁ S₂).ncard : ℝ) := by
  let A : Set (Place Fq K) :=
    {P : Place Fq K | P ∉ S₁ ∧ P.degree = n ∧ P ∈ placeFrobeniusSet Fq K L C}
  let B : Set (Place Fq K) :=
    {P : Place Fq K | P ∉ S₂ ∧ P.degree = n ∧ P ∈ placeFrobeniusSet Fq K L C}
  have hfin : {P : Place Fq K | P.degree ≤ n}.Finite := Place.finite_setOf_degree_le hK n
  have hA : A.Finite := hfin.subset fun _ h ↦ h.2.1.le
  have hB : B.Finite := hfin.subset fun _ h ↦ h.2.1.le
  have hAB : A \ B ⊆ symmDiff S₁ S₂ := fun _ ⟨⟨h1, hd, hf⟩, hn⟩ ↦
    Or.inr ⟨by by_contra h2; exact hn ⟨h2, hd, hf⟩, h1⟩
  have hBA : B \ A ⊆ symmDiff S₁ S₂ := fun _ ⟨⟨h2, hd, hf⟩, hn⟩ ↦
    Or.inl ⟨by by_contra h1; exact hn ⟨h1, hd, hf⟩, h2⟩
  have h1r : (A.ncard : ℝ) ≤ (B.ncard : ℝ) + ((symmDiff S₁ S₂).ncard : ℝ) := by
    exact_mod_cast ncard_le_add_symmDiff hB hdiff hAB
  have h2r : (B.ncard : ℝ) ≤ (A.ncard : ℝ) + ((symmDiff S₁ S₂).ncard : ℝ) := by
    exact_mod_cast ncard_le_add_symmDiff hA hdiff hBA
  rw [chebotarevPlaceCount_def, chebotarevPlaceCount_def, abs_le]; constructor <;> linarith

/-- Finite-set perturbation invariance for effective $O(q^{n/2})$ Chebotarev asymptotics. -/
theorem isBigO_chebotarevPlaceCount_of_finite_symmDiff (hK : IsFunctionField Fq K)
    {S₁ S₂ : Set (Place Fq K)} (hdiff : (symmDiff S₁ S₂).Finite)
    (C : ConjClasses (L ≃ₐ[K] L)) (mainTerm : ℕ → ℝ)
    (hO : IsBigO atTop (fun n : ℕ ↦ (chebotarevPlaceCount Fq K L S₁ C n : ℝ) - mainTerm n)
      (fun n : ℕ ↦ (Fintype.card Fq : ℝ) ^ ((n : ℝ) / 2))) :
    IsBigO atTop (fun n : ℕ ↦ (chebotarevPlaceCount Fq K L S₂ C n : ℝ) - mainTerm n)
      (fun n : ℕ ↦ (Fintype.card Fq : ℝ) ^ ((n : ℝ) / 2)) := by
  have hshift : IsBigO atTop (fun n : ℕ ↦ (chebotarevPlaceCount Fq K L S₂ C n : ℝ) -
        (chebotarevPlaceCount Fq K L S₁ C n : ℝ))
      (fun n : ℕ ↦ (Fintype.card Fq : ℝ) ^ ((n : ℝ) / 2)) := by
    refine IsBigO.of_bound ((symmDiff S₁ S₂).ncard : ℝ) ?_
    filter_upwards [eventually_ge_atTop 0] with n _
    rw [Real.norm_eq_abs, abs_sub_comm, Real.norm_of_nonneg (by positivity)]
    refine (abs_chebotarevPlaceCount_sub_le_ncard hK hdiff C n).trans ?_
    have hq1 : (1 : ℝ) ≤ (Fintype.card Fq : ℝ) := by exact_mod_cast Fintype.one_lt_card.le
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hq1 (by positivity))
  exact (hshift.add hO).congr' (Eventually.of_forall fun n ↦ by dsimp only; ring) EventuallyEq.rfl

end PlaceFrobeniusAndCounting

end ConstantFieldAndArtinSymbol

/-! ### Gauss's Prime Polynomial Theorem and the `RatFunc` base case -/

section GaussPrimePolynomialTheorem

open _root_.Polynomial

private lemma separable_X_pow_card_pow_sub_X (Fq : Type*) [Field Fq] [Finite Fq]
    {n : ℕ} (hn : 1 ≤ n) : (X ^ (Nat.card Fq ^ n) - X : Fq[X]).Separable := by
  let _ := Fintype.ofFinite Fq
  obtain ⟨p, _, k, _, hcard⟩ := FiniteField.card' Fq
  have hcast : ((Nat.card Fq ^ n : ℕ) : Fq) = 0 := by
    rw [Nat.card_eq_fintype_card, hcard, ← pow_mul, Nat.cast_pow, CharP.cast_eq_zero Fq p,
      zero_pow (Nat.mul_ne_zero k.pos.ne' (by omega))]
  have hderiv : derivative (X ^ (Nat.card Fq ^ n) - X : Fq[X]) = -1 := by
    rw [derivative_sub, derivative_X_pow, derivative_X, hcast, map_zero, zero_mul, zero_sub]
  exact ⟨0, -1, by rw [hderiv]; ring⟩

/-- **Gauss's Prime Polynomial Identity**: over any finite field $\mathbb{F}_q$ and for every
$n \ge 1$, the degrees of all monic irreducible polynomials of degree dividing $n$ sum to
$q^n$. -/
theorem sum_divisors_mul_card_monicIrreduciblesOfDegree (Fq : Type*) [Field Fq] [Finite Fq]
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, d * (monicIrreduciblesOfDegree Fq d).ncard = Nat.card Fq ^ n := by
  classical
  have hqn : 1 < Nat.card Fq ^ n := Nat.one_lt_pow (by omega) Finite.one_lt_card
  let f : Fq[X] := X ^ (Nat.card Fq ^ n) - X
  have hf_monic : f.Monic := (monic_X_pow (Nat.card Fq ^ n)).sub_of_left
    (by rw [degree_X, degree_X_pow]; exact_mod_cast hqn)
  have hf_deg : f.natDegree = Nat.card Fq ^ n := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using hqn), natDegree_X_pow]
  have hf_ne : f ≠ 0 := hf_monic.ne_zero
  have hnodup : (UniqueFactorizationMonoid.normalizedFactors f).Nodup :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hf_ne).mp
      (separable_X_pow_card_pow_sub_X Fq hn).squarefree
  let S : Finset Fq[X] := (UniqueFactorizationMonoid.normalizedFactors f).toFinset
  have hmem_monic : ∀ g ∈ S, g.Monic := fun g hg ↦ by
    have hm := Multiset.mem_toFinset.mp hg
    exact (normalize_eq_self_iff_monic
      (UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hm)).mp
      (UniqueFactorizationMonoid.normalize_normalized_factor g hm)
  have hprod_eq : ∏ g ∈ S, g = f := by
    refine eq_of_monic_of_associated (monic_prod_of_monic S _ hmem_monic) hf_monic ?_
    change Associated (S.val.map fun g ↦ g).prod f
    rw [Multiset.map_id', show S.val = UniqueFactorizationMonoid.normalizedFactors f from
      hnodup.dedup]
    exact UniqueFactorizationMonoid.prod_normalizedFactors hf_ne
  have hS_eq : S = n.divisors.biUnion
      fun d ↦ (finite_monicIrreduciblesOfDegree Fq d).toFinset := by
    ext g
    simp only [S, Multiset.mem_toFinset, Finset.mem_biUnion, Nat.mem_divisors,
      Set.Finite.mem_toFinset, mem_monicIrreduciblesOfDegree_iff]
    constructor
    · intro hg
      have hgi := UniqueFactorizationMonoid.irreducible_of_normalized_factor g hg
      have hdvd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hg
      exact ⟨g.natDegree, ⟨hgi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr hdvd, by omega⟩,
        hmem_monic g (Multiset.mem_toFinset.mpr hg), hgi, rfl⟩
    · rintro ⟨d, ⟨hd, _⟩, hgm, hgi, rfl⟩
      rw [UniqueFactorizationMonoid.mem_normalizedFactors_iff' hf_ne]
      exact ⟨hgi, hgm.normalize_eq_self, hgi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hd⟩
  have hdisj : Set.PairwiseDisjoint (n.divisors : Set ℕ)
      fun d ↦ (finite_monicIrreduciblesOfDegree Fq d).toFinset := by
    intro d₁ _ d₂ _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]
    intro g hg₁ hg₂
    have h1 := (mem_monicIrreduciblesOfDegree_iff.mp
      ((finite_monicIrreduciblesOfDegree Fq d₁).mem_toFinset.mp hg₁)).2.2
    have h2 := (mem_monicIrreduciblesOfDegree_iff.mp
      ((finite_monicIrreduciblesOfDegree Fq d₂).mem_toFinset.mp hg₂)).2.2
    exact hne (h1.symm.trans h2)
  rw [← hf_deg, ← hprod_eq, natDegree_prod_of_monic S _ hmem_monic, hS_eq, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.sum_congr rfl fun g hg ↦
      (mem_monicIrreduciblesOfDegree_iff.mp
        ((finite_monicIrreduciblesOfDegree Fq d).mem_toFinset.mp hg)).2.2,
    Finset.sum_const, smul_eq_mul, mul_comm,
    ← Set.ncard_eq_toFinset_card _ (finite_monicIrreduciblesOfDegree Fq d)]

private lemma mul_sum_Icc_pow_le {q : ℝ} (hq : 1 < q) (m : ℕ) :
    (q - 1) * ∑ d ∈ Finset.Icc 1 m, q ^ d ≤ q * q ^ m := by
  induction m with
  | zero => simp; linarith
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), mul_add, pow_succ]; linarith

/-- **Quantitative Gauss Prime Polynomial Theorem**: over a finite field $\mathbb{F}_q$ of
cardinality $q$, for every $n \ge 1$ the number $I_n$ of monic irreducible polynomials of degree $n$
satisfies $|I_n - q^n / n| \le \frac{q}{q - 1} \frac{q^{n/2}}{n}$. -/
theorem abs_card_monicIrreduciblesOfDegree_sub_div_le (Fq : Type*) [Field Fq] [Finite Fq]
    {n : ℕ} (hn : 1 ≤ n) :
    |((monicIrreduciblesOfDegree Fq n).ncard : ℝ) - (Nat.card Fq : ℝ) ^ n / (n : ℝ)| ≤
      ((Nat.card Fq : ℝ) / ((Nat.card Fq : ℝ) - 1)) *
        ((Nat.card Fq : ℝ) ^ ((n : ℝ) / 2) / (n : ℝ)) := by
  have hq : (1 : ℝ) < (Nat.card Fq : ℝ) := by exact_mod_cast Finite.one_lt_card (α := Fq)
  have hq1_pos : (0 : ℝ) < (Nat.card Fq : ℝ) - 1 := sub_pos.mpr hq
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsplit : n * (monicIrreduciblesOfDegree Fq n).ncard +
      ∑ d ∈ n.properDivisors, d * (monicIrreduciblesOfDegree Fq d).ncard = Nat.card Fq ^ n := by
    rw [← sum_divisors_mul_card_monicIrreduciblesOfDegree Fq hn,
      ← Nat.insert_self_properDivisors (by omega : n ≠ 0),
      Finset.sum_insert Nat.self_notMem_properDivisors]
  have hproper_le : ∑ d ∈ n.properDivisors, d * (monicIrreduciblesOfDegree Fq d).ncard ≤
      ∑ d ∈ Finset.Icc 1 (n / 2), Nat.card Fq ^ d := by
    calc ∑ d ∈ n.properDivisors, d * (monicIrreduciblesOfDegree Fq d).ncard
        ≤ ∑ d ∈ n.properDivisors, Nat.card Fq ^ d := Finset.sum_le_sum fun d hd ↦ by
          have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp hd).1 (by omega)
          rw [← sum_divisors_mul_card_monicIrreduciblesOfDegree Fq hd_pos]
          exact Finset.single_le_sum (f := fun k ↦ k * (monicIrreduciblesOfDegree Fq k).ncard)
            (fun _ _ ↦ Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_rfl, (by omega : d ≠ 0)⟩)
      _ ≤ ∑ d ∈ Finset.Icc 1 (n / 2), Nat.card Fq ^ d :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun d hd ↦ by
            obtain ⟨⟨k, hk⟩, hlt⟩ := Nat.mem_properDivisors.mp hd
            have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos ⟨k, hk⟩ (by omega)
            have hk2 : 2 ≤ k := by rcases k with _ | _ | k <;> omega
            have h2d : 2 * d ≤ n := by nlinarith
            exact Finset.mem_Icc.mpr ⟨hd_pos, by omega⟩) (fun _ _ _ ↦ Nat.zero_le _)
  have hgeom : ∑ d ∈ Finset.Icc 1 (n / 2), (Nat.card Fq : ℝ) ^ d ≤
      ((Nat.card Fq : ℝ) / ((Nat.card Fq : ℝ) - 1)) * (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2) := by
    have h1 := mul_sum_Icc_pow_le hq (n / 2)
    have hdiv : ∑ d ∈ Finset.Icc 1 (n / 2), (Nat.card Fq : ℝ) ^ d ≤
        ((Nat.card Fq : ℝ) / ((Nat.card Fq : ℝ) - 1)) * (Nat.card Fq : ℝ) ^ (n / 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hq1_pos]; linarith
    refine hdiv.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← Real.rpow_natCast]
    have h2r : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 2
    exact Real.rpow_le_rpow_of_exponent_le hq.le (by linarith)
  have hsplit_r : (n : ℝ) * ((monicIrreduciblesOfDegree Fq n).ncard : ℝ) +
      (∑ d ∈ n.properDivisors, ((d * (monicIrreduciblesOfDegree Fq d).ncard : ℕ) : ℝ)) =
      (Nat.card Fq : ℝ) ^ n := by exact_mod_cast hsplit
  have hprop_r : (∑ d ∈ n.properDivisors,
      ((d * (monicIrreduciblesOfDegree Fq d).ncard : ℕ) : ℝ)) ≤
      ∑ d ∈ Finset.Icc 1 (n / 2), (Nat.card Fq : ℝ) ^ d := by exact_mod_cast hproper_le
  have hler : (n : ℝ) * ((monicIrreduciblesOfDegree Fq n).ncard : ℝ) ≤ (Nat.card Fq : ℝ) ^ n := by
    exact_mod_cast (show n * (monicIrreduciblesOfDegree Fq n).ncard ≤ Nat.card Fq ^ n by omega)
  have habs_eq : |((monicIrreduciblesOfDegree Fq n).ncard : ℝ) - (Nat.card Fq : ℝ) ^ n / (n : ℝ)| =
      ((Nat.card Fq : ℝ) ^ n - (n : ℝ) * ((monicIrreduciblesOfDegree Fq n).ncard : ℝ)) / (n : ℝ) :=
    by rw [abs_sub_comm, abs_of_nonneg (by rw [sub_nonneg, le_div_iff₀ hn_pos]; linarith)]
       field_simp [hn_pos.ne']
  rw [habs_eq, ← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hn_pos.le

/-- Exact identification on $\mathbb{F}_q(T) / \mathbb{F}_q(T)$: excluding the place at infinity,
the degree-$n$ Chebotarev place count equals the number of monic irreducible polynomials of degree
$n$ over $\mathbb{F}_q$. -/
theorem chebotarevPlaceCount_ratFunc_self_eq_card_monicIrreduciblesOfDegree
    (Fq : Type*) [Field Fq] [Fintype Fq]
    (C : ConjClasses (RatFunc Fq ≃ₐ[RatFunc Fq] RatFunc Fq)) (n : ℕ) :
    chebotarevPlaceCount Fq (RatFunc Fq) (RatFunc Fq) {Place.infty Fq} C n =
      (monicIrreduciblesOfDegree Fq n).ncard := by
  rw [chebotarevPlaceCount_def, placeFrobeniusSet_self (IsFunctionField.ratFunc Fq) C,
    ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  let f : {g : Fq[X] // g ∈ monicIrreduciblesOfDegree Fq n} →
      {P : Place Fq (RatFunc Fq) // P ∉ ({Place.infty Fq} : Set _) ∧ P.degree = n ∧
        P ∈ (Set.univ : Set _)} := fun ⟨g, hg⟩ ↦
    ⟨Place.adicOfIrreducible (mem_monicIrreduciblesOfDegree_iff.mp hg).2.1, by
      have h := mem_monicIrreduciblesOfDegree_iff.mp hg
      simp [Place.adicOfIrreducible_ne_infty, h.2.2]⟩
  refine (Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)).symm
  · rintro ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ h
    have h₁ := mem_monicIrreduciblesOfDegree_iff.mp hg₁
    have h₂ := mem_monicIrreduciblesOfDegree_iff.mp hg₂
    have hval := congrArg (Place.ratFuncEquivMonicIrreducible Fq).symm (congrArg Subtype.val h)
    dsimp only [f] at hval
    rw [Place.ratFuncEquivMonicIrreducible_symm_adicOfIrreducible Fq ⟨g₁, h₁.1, h₁.2.1⟩,
      Place.ratFuncEquivMonicIrreducible_symm_adicOfIrreducible Fq ⟨g₂, h₂.1, h₂.2.1⟩] at hval
    exact Subtype.ext <|
      congrArg (fun x : {q : Fq[X] // q.Monic ∧ Irreducible q} ↦ x.val) (Option.some.inj hval)
  · rintro ⟨P, hP⟩
    rcases hopt : (Place.ratFuncEquivMonicIrreducible Fq).symm P with _ | ⟨g, hm, hi⟩
    · exact False.elim <| hP.1 <| by
        simpa using (Place.ratFuncEquivMonicIrreducible Fq).symm_apply_eq.mp hopt
    · have hPeq : P = Place.adicOfIrreducible hi := by
        simpa using (Place.ratFuncEquivMonicIrreducible Fq).symm_apply_eq.mp hopt
      exact ⟨⟨g, mem_monicIrreduciblesOfDegree_iff.mpr
        ⟨hm, hi, by rw [← Place.degree_adicOfIrreducible hi, ← hPeq, hP.2.1]⟩⟩,
        Subtype.ext hPeq.symm⟩

/-- Unconditional effective Chebotarev $O(q^{n/2})$ asymptotic on
$\mathbb{F}_q(T) / \mathbb{F}_q(T)$ for any finite excluded place set
$S \subseteq \Omega(\mathbb{F}_q(T))$. -/
theorem isBigO_chebotarevPlaceCount_ratFunc_self (Fq : Type*) [Field Fq] [Fintype Fq]
    {S : Set (Place Fq (RatFunc Fq))} (hS : S.Finite)
    (C : ConjClasses (RatFunc Fq ≃ₐ[RatFunc Fq] RatFunc Fq)) :
    IsBigO atTop (fun n : ℕ ↦ (chebotarevPlaceCount Fq (RatFunc Fq) (RatFunc Fq) S C n : ℝ) -
        (Fintype.card Fq : ℝ) ^ n / (n : ℝ))
      (fun n : ℕ ↦ (Fintype.card Fq : ℝ) ^ ((n : ℝ) / 2)) := by
  refine isBigO_chebotarevPlaceCount_of_finite_symmDiff (IsFunctionField.ratFunc Fq)
    ((Set.finite_singleton (Place.infty Fq)).symmDiff hS) C _ ?_
  have hq : (1 : ℝ) < (Fintype.card Fq : ℝ) := by exact_mod_cast Fintype.one_lt_card
  refine IsBigO.of_bound ((Fintype.card Fq : ℝ) / ((Fintype.card Fq : ℝ) - 1)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [chebotarevPlaceCount_ratFunc_self_eq_card_monicIrreduciblesOfDegree,
    Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  have hbound := abs_card_monicIrreduciblesOfDegree_sub_div_le Fq hn
  rw [Nat.card_eq_fintype_card] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_left
    (div_le_self (by positivity) (by exact_mod_cast hn)) (by positivity))

end GaussPrimePolynomialTheorem

end TauCeti.FunctionField
