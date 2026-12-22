module

public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldLayer
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Permutation.Augmentation
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Pi

import TauCeti.FieldTheory.FunctionField.Different.Divisor
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.FieldTheory.FunctionField.RiemannRoch.ClassNumber
import TauCeti.NumberTheory.ClassFieldTheory.ClassField
import TauCeti.NumberTheory.ClassFieldTheory.Formation.PrimeDegree

/-!
# The Herbrand Quotient and First Fundamental Inequality for Function Fields

For a cyclic finite Galois extension `L / F` of global function fields over a finite field `k`,
this file computes the Herbrand quotient of the idele class group:

```text
h(C_L) = [L : F]
```

(`herbrandQuotient_ffIdeleClassRep_eq_finrank`) and deduces the first fundamental inequality on
every cyclic layer of `ffGlobalFormation hK` (`herbrandQuotient_rep_ffGlobalFormation_eq_degree`,
`degree_le_natCard_normQuotient_ffGlobalFormation_of_isCyclic`,
`finrank_le_index_range_ffIdeleClassNorm`).

## Proof outline

Choose a nonempty finite set `S` of places of `F` containing all ramified places and enough places
so that the classes of places of `L` above `S` generate `Cl(L)`. Then:
1. `0 → U_{L,S} → I_{L,S} → C_L → 0` is a short exact sequence of `Gal(L/F)`-representations
   (`ffSIdeleShortComplex_shortExact`).
2. `I_{L,S} ≅ ∏_{P ∈ S} (F_P ⊗_F L)ˣ × ∏_{P ∉ S} ∏_{Q ∣ P} 𝒪_Qˣ` (`ffSIdelesPiIso`), so
   `h(I_{L,S}) = ∏_{P ∈ S} [L_{Q_P} : F_P]` by `TateCohomology.herbrandQuotient_pi` and
   cohomological triviality of unramified local units (`herbrandQuotient_ffSIdelesRep`).
3. The degree-weighted order map `u ↦ ∑_{Q ∈ S_L} (ord_Q(u) · deg Q) · [Q]` maps `U_{L,S}`
   equivariantly into the augmentation subrepresentation of `ℤ[S_L]` (by the product formula
   `Divisor.degree_principal`) with finite kernel (constants `(algebraicClosure k L)ˣ`) and
   finite cokernel (killed by `h_L · ∏_{Q ∈ S_L} deg Q`), giving
   `h(U_{L,S}) = (∏_{P ∈ S} [L_{Q_P} : F_P]) / [L : F]` (`herbrandQuotient_ffSUnitsRep`).
4. Dividing the two Herbrand quotients gives `h(C_L) = [L : F]`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti.ClassFieldTheory TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace TauCeti.FunctionField

section SObjects

variable {k F L : Type} [Field k] [Field F] [Field L]
  [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L] [Algebra.IsIntegral F L]

private theorem ord_eq_zero_iff_val_eq_one {k₀ E : Type*} [Field k₀] [Field E] [Algebra k₀ E]
    (Q : Place k₀ E) {x : E} (hx : x ≠ 0) :
    Q.ord x = 0 ↔ Q.valuation x = 1 := by
  rw [Q.valuation_eq_exp_neg_ord hx]
  constructor
  · intro h; simp [h]
  · intro h
    have h1 : WithZero.exp (-Q.ord x) = WithZero.exp (0 : ℤ) := by simpa using h
    have h2 := WithZero.exp_injective h1
    omega

variable (F L) in
/-- Places of `L` lying above a finite set `S` of places of `F`. -/
def ffPlacesAbove (S : Finset (Place k F)) : Set (Place k L) :=
  {Q : Place k L | Q.restrict k F ∈ S}

theorem finite_ffPlacesAbove [FiniteDimensional F L] (S : Finset (Place k F)) :
    (ffPlacesAbove F L S).Finite := by
  refine (S.finite_toSet.biUnion fun P _ ↦
    Place.finite_setOf_restrict_eq (k' := k) (F' := L) k F P).subset fun Q hQ ↦ ?_
  rw [Set.mem_iUnion₂]
  exact ⟨Q.restrict k F, hQ, rfl⟩

theorem nonempty_ffPlacesAbove [FiniteDimensional F L] (hF : IsFunctionField k F)
    {S : Finset (Place k F)} (hS : S.Nonempty) :
    Nonempty ↥(ffPlacesAbove F L S) := by
  obtain ⟨P, hP⟩ := hS
  obtain ⟨Q, hQ⟩ := Place.restrict_surjective_of_finiteDimensional (k' := k)
    hF (hF.finite_extension (E := L)) P
  dsimp only at hQ
  exact ⟨⟨Q, show Q.restrict k F ∈ S by rwa [hQ]⟩⟩

instance instMulActionFFPlacesAbove (S : Finset (Place k F)) :
    MulAction (L ≃ₐ[F] L) ↥(ffPlacesAbove F L S) where
  smul σ Q := ⟨σ • Q.val, by
    simpa only [ffPlacesAbove, Set.mem_ofPred_eq, Place.restrict_smul] using Q.property⟩
  one_smul _ := Subtype.ext (one_smul _ _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)

@[simp]
theorem coe_smul_ffPlacesAbove (S : Finset (Place k F)) (σ : L ≃ₐ[F] L)
    (Q : ↥(ffPlacesAbove F L S)) : ((σ • Q : ↥(ffPlacesAbove F L S)) : Place k L) = σ • Q.val := by
  rfl

variable (F L) in
/-- The `S`-units of `L`: elements of `Lˣ` that are units at every place not above `S`. -/
def ffSUnits (S : Finset (Place k F)) : Subgroup Lˣ where
  carrier := {u : Lˣ | ∀ Q : Place k L, Q.restrict k F ∉ S → Q.valuation (u : L) = 1}
  one_mem' Q _ := map_one _
  mul_mem' {u v} hu hv Q hQ := by rw [Units.val_mul, map_mul, hu Q hQ, hv Q hQ, mul_one]
  inv_mem' {u} hu Q hQ := by
    have h : Q.valuation (u : L) * Q.valuation ((u⁻¹ : Lˣ) : L) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    rw [hu Q hQ, one_mul] at h
    exact h

theorem mem_ffSUnits_iff {S : Finset (Place k F)} {u : Lˣ} :
    u ∈ ffSUnits F L S ↔ ∀ Q : Place k L, Q.restrict k F ∉ S → Q.valuation (u : L) = 1 :=
  Iff.rfl

theorem mem_ffSUnits_iff_ord {S : Finset (Place k F)} {u : Lˣ} :
    u ∈ ffSUnits F L S ↔ ∀ Q : Place k L, Q.restrict k F ∉ S → Q.ord (u : L) = 0 := by
  refine forall₂_congr fun Q _ ↦ ?_
  exact (ord_eq_zero_iff_val_eq_one Q u.ne_zero).symm

private theorem smul_mem_ffSUnits (S : Finset (Place k F)) (σ : L ≃ₐ[F] L) {u : Lˣ}
    (hu : u ∈ ffSUnits F L S) : Units.map σ.toMonoidHom u ∈ ffSUnits F L S := by
  intro Q hQ
  change Q.valuation (σ (u : L)) = 1
  have h1 : (σ⁻¹ • Q).valuation (u : L) = Q.valuation (σ (u : L)) := by
    rw [Place.valuation_smul]; rfl
  rw [← h1]
  exact hu (σ⁻¹ • Q) (by simpa [Place.restrict_smul] using hQ)

/-- Galois action of `Aut(L/F)` on `ffSUnits F L S`. -/
@[instance_reducible]
def ffSUnitsMulDistribMulAction (S : Finset (Place k F)) :
    MulDistribMulAction (L ≃ₐ[F] L) (ffSUnits F L S) := by
  let _ : SMul (L ≃ₐ[F] L) (ffSUnits F L S) :=
    ⟨fun σ u ↦ ⟨Units.map σ.toMonoidHom u.val, smul_mem_ffSUnits S σ u.property⟩⟩
  exact Subtype.coe_injective.mulDistribMulAction (ffSUnits F L S).subtype fun _ _ ↦ rfl

variable (F L) in
/-- The `S`-units of `L` as an integral `Aut(L/F)`-representation. -/
abbrev ffSUnitsRep (S : Finset (Place k F)) : Rep ℤ (L ≃ₐ[F] L) :=
  let _ := ffSUnitsMulDistribMulAction (k := k) (F := F) (L := L) S
  Rep.ofMulDistribMulAction (L ≃ₐ[F] L) (ffSUnits F L S)

variable (F L) in
/-- The `S`-ideles of `L`: ideles that are local units at every place not above `S`. -/
def ffSIdeles (S : Finset (Place k F)) : Subgroup (FunctionFieldIdeleGroup k L) where
  carrier := {a | ∀ Q : Place k L, Q.restrict k F ∉ S →
    Valued.v ((a : FunctionFieldAdeleRing k L) Q) = 1}
  one_mem' Q _ := map_one _
  mul_mem' {a b} ha hb Q hQ := by
    change Valued.v ((a : FunctionFieldAdeleRing k L) Q * (b : FunctionFieldAdeleRing k L) Q) = 1
    rw [map_mul, ha Q hQ, hb Q hQ, mul_one]
  inv_mem' {a} ha Q hQ := by
    have hmul : (a : FunctionFieldAdeleRing k L) Q *
        ((a⁻¹ : FunctionFieldIdeleGroup k L) : FunctionFieldAdeleRing k L) Q = 1 := by
      have h := congrArg (fun x : FunctionFieldAdeleRing k L ↦ x Q)
        (Units.mul_inv a : (a : FunctionFieldAdeleRing k L) *
          ((a⁻¹ : FunctionFieldIdeleGroup k L) : FunctionFieldAdeleRing k L) = 1)
      exact h
    have hv : Valued.v ((a : FunctionFieldAdeleRing k L) Q) *
        Valued.v (((a⁻¹ : FunctionFieldIdeleGroup k L) : FunctionFieldAdeleRing k L) Q) = 1 := by
      rw [← map_mul, hmul, map_one]
    rw [ha Q hQ, one_mul] at hv
    exact hv

theorem mem_ffSIdeles_iff {S : Finset (Place k F)} {a : FunctionFieldIdeleGroup k L} :
    a ∈ ffSIdeles F L S ↔
      ∀ Q : Place k L, Q.restrict k F ∉ S → Valued.v ((a : FunctionFieldAdeleRing k L) Q) = 1 :=
  Iff.rfl

private theorem smul_mem_ffSIdeles (S : Finset (Place k F)) (σ : L ≃ₐ[F] L)
    {a : FunctionFieldIdeleGroup k L} (ha : a ∈ ffSIdeles F L S) :
    ffIdeleGaloisAction k F L σ a ∈ ffSIdeles F L S := by
  intro Q hQ
  rw [coe_ffIdeleGaloisAction, ffAdeleGaloisAction_apply, ffAdeleEquiv_apply,
    Place.valuation_completionCongr]
  exact ha (Q.map (σ.symm.restrictScalars k))
    (by simpa only [Place.restrict_map_restrictScalars] using hQ)

/-- Galois action of `Aut(L/F)` on `ffSIdeles F L S`. -/
@[instance_reducible]
def ffSIdelesMulDistribMulAction (S : Finset (Place k F)) :
    MulDistribMulAction (L ≃ₐ[F] L) (ffSIdeles F L S) := by
  let _ : MulDistribMulAction (L ≃ₐ[F] L) (FunctionFieldIdeleGroup k L) :=
    MulDistribMulAction.compHom _ (ffIdeleGaloisAction k F L)
  let _ : SMul (L ≃ₐ[F] L) (ffSIdeles F L S) :=
    ⟨fun σ a ↦ ⟨ffIdeleGaloisAction k F L σ a.val, smul_mem_ffSIdeles S σ a.property⟩⟩
  exact Subtype.coe_injective.mulDistribMulAction (ffSIdeles F L S).subtype fun _ _ ↦ rfl

variable (F L) in
/-- The `S`-ideles of `L` as an integral `Aut(L/F)`-representation. -/
abbrev ffSIdelesRep (S : Finset (Place k F)) : Rep ℤ (L ≃ₐ[F] L) :=
  let _ := ffSIdelesMulDistribMulAction (k := k) (F := F) (L := L) S
  Rep.ofMulDistribMulAction (L ≃ₐ[F] L) (ffSIdeles F L S)

/-! ### The short exact sequence `0 → U_{L,S} → I_{L,S} → C_L → 0` -/

private theorem principalIdele_mem_ffSIdeles_iff (hL : IsFunctionField k L)
    (S : Finset (Place k F)) (u : Lˣ) :
    functionFieldPrincipalIdeleHom hL u ∈ ffSIdeles F L S ↔ u ∈ ffSUnits F L S := by
  refine forall₂_congr fun Q _ ↦ ?_
  change Valued.v (Q.completionEmbedding (u : L)) = 1 ↔ Q.valuation (u : L) = 1
  rw [Q.valuation_completionEmbedding]

private def ffSUnitsToSIdelesHom (hL : IsFunctionField k L) (S : Finset (Place k F)) :
    ffSUnits F L S →* ffSIdeles F L S where
  toFun u := ⟨functionFieldPrincipalIdeleHom hL u.val,
    (principalIdele_mem_ffSIdeles_iff hL S u.val).2 u.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

/-- Inclusion `U_{L,S} → I_{L,S}` of `S`-units as principal `S`-ideles. -/
def ffSUnitsToSIdeles (hL : IsFunctionField k L) (S : Finset (Place k F)) :
    ffSUnitsRep F L S ⟶ ffSIdelesRep F L S :=
  let _ := ffSUnitsMulDistribMulAction (k := k) (F := F) (L := L) S
  let _ := ffSIdelesMulDistribMulAction (k := k) (F := F) (L := L) S
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (ffSUnitsToSIdelesHom hL S).toAdditive.toIntLinearMap fun σ u ↦ by
      change Additive.ofMul
          (⟨functionFieldPrincipalIdeleHom hL (Units.map σ.toMonoidHom u.toMul.val), _⟩ :
            ffSIdeles F L S) =
        Additive.ofMul
          (⟨ffIdeleGaloisAction k F L σ (functionFieldPrincipalIdeleHom hL u.toMul.val), _⟩ :
            ffSIdeles F L S)
      exact congrArg Additive.ofMul <| Subtype.ext <|
        (ffIdeleGaloisAction_principal (F := F) hL σ u.toMul.val).symm

/-- Projection `I_{L,S} → C_L` sending an `S`-idele to its idele class. -/
def ffSIdelesToIdeleClass (hL : IsFunctionField k L) (S : Finset (Place k F)) :
    ffSIdelesRep F L S ⟶ ffIdeleClassRep (k := k) (F := F) hL :=
  let _ := ffSIdelesMulDistribMulAction (k := k) (F := F) (L := L) S
  let _ := ffIdeleClassMulDistribMulAction (F := F) hL
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    ((QuotientGroup.mk' (principalIdeleSubgroup hL)).comp
      (ffSIdeles F L S).subtype).toAdditive.toIntLinearMap fun σ a ↦ by
        change Additive.ofMul
            ((ffIdeleGaloisAction k F L σ a.toMul.val : FunctionFieldIdeleGroup k L) :
              FunctionFieldIdeleClassGroup hL) =
          Additive.ofMul (σ • (a.toMul.val : FunctionFieldIdeleClassGroup hL))
        exact congrArg Additive.ofMul (ffIdeleClass_smul_mk hL σ a.toMul.val).symm

/-- Short complex `U_{L,S} → I_{L,S} → C_L` of `Aut(L/F)`-representations. -/
@[expose]
def ffSIdeleShortComplex (hL : IsFunctionField k L) (S : Finset (Place k F)) :
    ShortComplex (Rep ℤ (L ≃ₐ[F] L)) :=
  ShortComplex.mk (ffSUnitsToSIdeles hL S) (ffSIdelesToIdeleClass hL S) <| by
    refine Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun u ↦ ?_
    exact congrArg Additive.ofMul ((QuotientGroup.eq_one_iff _).2 ⟨u.toMul.val, rfl⟩)

/-- Divisor attached to an idele `a : 𝕀_L`: `div(a) = ∑_Q ord_Q(a_Q) · Q`. -/
private def ideleDivisor (a : FunctionFieldIdeleGroup k L) : Divisor k L :=
  Finsupp.ofSupportFinite
    (fun Q : Place k L ↦ Q.completionPlace.ord ((a : FunctionFieldAdeleRing k L) Q))
    (by
      have h₁ : {Q : Place k L | (a : FunctionFieldAdeleRing k L) Q ∉
          Q.completionPlace.integers}.Finite := Filter.eventually_cofinite.mp a.val.property
      have h₂ : {Q : Place k L | ((a⁻¹ : FunctionFieldIdeleGroup k L) :
          FunctionFieldAdeleRing k L) Q ∉ Q.completionPlace.integers}.Finite :=
        Filter.eventually_cofinite.mp a.inv.property
      refine (h₁.union h₂).subset fun Q hQ ↦ ?_
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
      have hmul : (a : FunctionFieldAdeleRing k L) Q *
          ((a⁻¹ : FunctionFieldIdeleGroup k L) : FunctionFieldAdeleRing k L) Q = 1 :=
        congrArg (fun x : FunctionFieldAdeleRing k L ↦ x Q) (Units.mul_inv a)
      have hv1 : Q.completionPlace.valuation ((a : FunctionFieldAdeleRing k L) Q) ≤ 1 :=
        Q.completionPlace.mem_integers_iff.1 hnot.1
      have hv2 : Q.completionPlace.valuation (((a⁻¹ : FunctionFieldIdeleGroup k L) :
          FunctionFieldAdeleRing k L) Q) ≤ 1 :=
        Q.completionPlace.mem_integers_iff.1 hnot.2
      have hvprod : Q.completionPlace.valuation ((a : FunctionFieldAdeleRing k L) Q) *
          Q.completionPlace.valuation (((a⁻¹ : FunctionFieldIdeleGroup k L) :
            FunctionFieldAdeleRing k L) Q) = 1 := by
        rw [← map_mul, hmul, map_one]
      have hveq : Q.completionPlace.valuation ((a : FunctionFieldAdeleRing k L) Q) = 1 := by
        refine le_antisymm hv1 ?_
        have h1 : Q.completionPlace.valuation ((a : FunctionFieldAdeleRing k L) Q) *
            Q.completionPlace.valuation (((a⁻¹ : FunctionFieldIdeleGroup k L) :
              FunctionFieldAdeleRing k L) Q) ≤
            Q.completionPlace.valuation ((a : FunctionFieldAdeleRing k L) Q) * 1 := by
          gcongr
        rw [hvprod, mul_one] at h1
        exact h1
      have hne : (a : FunctionFieldAdeleRing k L) Q ≠ 0 := by
        intro hz; rw [hz, map_zero] at hveq; exact zero_ne_one hveq
      have hord : Q.completionPlace.ord ((a : FunctionFieldAdeleRing k L) Q) = 0 :=
        (ord_eq_zero_iff_val_eq_one Q.completionPlace hne).2 hveq
      exact hQ hord)

private theorem coeff_ideleDivisor (a : FunctionFieldIdeleGroup k L) (Q : Place k L) :
    (ideleDivisor a).coeff Q = Q.completionPlace.ord ((a : FunctionFieldAdeleRing k L) Q) := by
  rfl

/-- The sequence `0 → U_{L,S} → I_{L,S} → C_L → 0` is short exact whenever every divisor of `L` is
linearly equivalent to a divisor supported on `ffPlacesAbove F L S`. -/
theorem ffSIdeleShortComplex_shortExact (hL : IsFunctionField k L) {S : Finset (Place k F)}
    (hgen : ∀ D : Divisor k L, ∃ u : Lˣ,
      ∀ Q : Place k L, Q.restrict k F ∉ S → Q.ord (u : L) = D.coeff Q) :
    (ffSIdeleShortComplex hL S).ShortExact where
  exact := by
    rw [Rep.exact_iff_function_exact]
    intro (a : Additive (ffSIdeles F L S))
    refine ⟨fun ha ↦ ?_, ?_⟩
    · obtain ⟨u, hu⟩ := (QuotientGroup.eq_one_iff _).1 (congrArg Additive.toMul ha)
      have huS : u ∈ ffSUnits F L S :=
        (principalIdele_mem_ffSIdeles_iff hL S u).1 (hu.symm ▸ a.toMul.property)
      exact ⟨Additive.ofMul ⟨u, huS⟩, congrArg Additive.ofMul (Subtype.ext hu)⟩
    · rintro ⟨(u : Additive (ffSUnits F L S)), rfl⟩
      exact congrArg Additive.ofMul ((QuotientGroup.eq_one_iff _).2 ⟨u.toMul.val, rfl⟩)
  mono_f := by
    rw [Rep.mono_iff_injective]
    intro (u : Additive (ffSUnits F L S)) (v : Additive (ffSUnits F L S)) huv
    have h := congrArg (fun x : Additive (ffSIdeles F L S) ↦
      ((x.toMul : FunctionFieldIdeleGroup k L) : FunctionFieldAdeleRing k L)) huv
    exact Additive.toMul.injective <| Subtype.ext <| Units.ext <|
      functionFieldAdeleRingHom_injective hL h
  epi_g := by
    rw [Rep.epi_iff_surjective]
    intro (c : Additive (FunctionFieldIdeleClassGroup hL))
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (Additive.toMul c)
    obtain ⟨u, hu⟩ := hgen (ideleDivisor a)
    set b : FunctionFieldIdeleGroup k L := a * (functionFieldPrincipalIdeleHom hL u)⁻¹
    have hbS : b ∈ ffSIdeles F L S := by
      intro Q hQ
      have ha_ne : (a : FunctionFieldAdeleRing k L) Q ≠ 0 := by
        intro hz
        have h1 : (a : FunctionFieldAdeleRing k L) Q *
            ((a⁻¹ : FunctionFieldIdeleGroup k L) : FunctionFieldAdeleRing k L) Q = 1 :=
          congrArg (fun x : FunctionFieldAdeleRing k L ↦ x Q) (Units.mul_inv a)
        rw [hz, zero_mul] at h1
        exact zero_ne_one h1
      have hu_ne : Q.completionEmbedding (u : L) ≠ 0 :=
        map_ne_zero_of_mem_nonZeroDivisors _ Q.completionEmbedding.injective
          (mem_nonZeroDivisors_of_ne_zero u.ne_zero)
      have hbQ : (b : FunctionFieldAdeleRing k L) Q =
          (a : FunctionFieldAdeleRing k L) Q * (Q.completionEmbedding (u : L))⁻¹ := by
        change (a : FunctionFieldAdeleRing k L) Q *
          (((functionFieldPrincipalIdeleHom hL u)⁻¹ : FunctionFieldIdeleGroup k L) :
            FunctionFieldAdeleRing k L) Q = _
        have hinv : (((functionFieldPrincipalIdeleHom hL u)⁻¹ : FunctionFieldIdeleGroup k L) :
            FunctionFieldAdeleRing k L) Q = (Q.completionEmbedding (u : L))⁻¹ := by
          apply mul_left_cancel₀ hu_ne
          rw [mul_inv_cancel₀ hu_ne]
          exact congrArg (fun x : FunctionFieldAdeleRing k L ↦ x Q)
            (Units.mul_inv (functionFieldPrincipalIdeleHom hL u))
        rw [hinv]
      have hord_u : Q.completionPlace.ord (Q.completionEmbedding (u : L)) = Q.ord (u : L) :=
        Q.ord_completionEmbedding (u : L)
      have hord_a : Q.completionPlace.ord ((a : FunctionFieldAdeleRing k L) Q) = Q.ord (u : L) := by
        rw [hu Q hQ, coeff_ideleDivisor]
      have hveq : Valued.v ((a : FunctionFieldAdeleRing k L) Q) =
          Valued.v (Q.completionEmbedding (u : L)) := by
        rw [← Q.completionPlace_valuation, ← Q.completionPlace_valuation,
          Q.completionPlace.valuation_eq_exp_neg_ord ha_ne,
          Q.completionPlace.valuation_eq_exp_neg_ord hu_ne, hord_a, hord_u]
      rw [hbQ, map_mul, map_inv₀, hveq, mul_inv_cancel₀
        (by rw [Q.valuation_completionEmbedding]; exact Q.valuation.ne_zero_iff.2 u.ne_zero)]
    refine ⟨(Additive.ofMul ⟨b, hbS⟩ : Additive (ffSIdeles F L S)), ?_⟩
    change Additive.ofMul (b : FunctionFieldIdeleClassGroup hL) = c
    rw [← ofMul_toMul c, ← ha]
    congr 1
    rw [QuotientGroup.eq]
    refine ⟨u, ?_⟩
    simp [b]

/-- Existence of a nonempty finite set `S` of places of `F` containing all ramified places such
that every divisor of `L` is linearly equivalent to a divisor supported above `S`. -/
theorem exists_finset_good_places [Finite k] [FiniteDimensional F L] [Algebra.IsSeparable F L]
    (hF : IsFunctionField k F) :
    ∃ S : Finset (Place k F), S.Nonempty ∧
      (∀ Q : Place k L, Q.restrict k F ∉ S → Place.ramificationIdx F Q = 1) ∧
      (∀ D : Divisor k L, ∃ u : Lˣ,
        ∀ Q : Place k L, Q.restrict k F ∉ S → Q.ord (u : L) = D.coeff Q) := by
  classical
  have hL : IsFunctionField k L := hF.finite_extension (E := L)
  have _ : Finite (Divisor.degreeClass hL).ker := Divisor.finite_ker_degreeClass hL
  let _ : Fintype (Divisor.degreeClass hL).ker := Fintype.ofFinite _
  -- Generator of the image of `Divisor.degree : Divisor k L →+ ℤ`.
  have _ := AddSubgroup.isAddCyclic (Divisor.degree (k := k) (F := L)).range
  obtain ⟨⟨d, hd_mem⟩, hd⟩ :=
    IsAddCyclic.exists_generator (α := (Divisor.degree (k := k) (F := L)).range)
  obtain ⟨D₀, hD₀⟩ := hd_mem
  -- Representative divisor for every degree-zero divisor class.
  have hrep : ∀ c : (Divisor.degreeClass hL).ker,
      ∃ D : Divisor k L, (Place.orderSystem hL).divisorClass D = c.val := fun c ↦
    (Place.orderSystem hL).divisorClass_surjective c.val
  choose Drep hDrep using hrep
  -- Finite set of places of `L` supporting `D₀`, all `Drep c`, and all ramified places.
  have hram : {Q : Place k L | Place.ramificationIdx F Q ≠ 1}.Finite :=
    Place.finite_setOf_ramificationIdx_ne_one k F hF
  obtain ⟨P₀⟩ := Place.nonempty hF
  let T_L : Finset (Place k L) :=
    D₀.support ∪ Finset.univ.biUnion (fun c ↦ (Drep c).support) ∪ hram.toFinset
  let S : Finset (Place k F) := insert P₀ (T_L.image fun Q : Place k L ↦ Q.restrict k F)
  refine ⟨S, Finset.insert_nonempty _ _, ?_, ?_⟩
  · intro Q hQ
    by_contra hne
    have hQmem : Q ∈ T_L :=
      Finset.mem_union_right _ (hram.mem_toFinset.2 hne)
    exact hQ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hQmem))
  · intro D
    obtain ⟨m, hm⟩ := hd ⟨Divisor.degree D, D, rfl⟩
    have hm' : m • d = Divisor.degree D := congrArg Subtype.val hm
    have hdeg0 : Divisor.degree (D - m • D₀) = 0 := by
      rw [map_sub, map_zsmul, hD₀, hm', sub_self]
    let c : (Divisor.degreeClass hL).ker :=
      ⟨(Place.orderSystem hL).divisorClass (D - m • D₀), by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass, hdeg0]⟩
    have hdiff : (Place.orderSystem hL).divisorClass (D - m • D₀ - Drep c) = 0 := by
      rw [map_sub, hDrep c, sub_self]
    obtain ⟨u, hu⟩ := (Divisor.divisorClass_eq_zero_iff hL).1 hdiff
    refine ⟨u, fun Q hQ ↦ ?_⟩
    have hQnotT : Q ∉ T_L := fun hQT ↦
      hQ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hQT))
    have hQnotD₀ : Q ∉ D₀.support := fun h ↦
      hQnotT (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hQnotDc : Q ∉ (Drep c).support := fun h ↦
      hQnotT (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨c, Finset.mem_univ c, h⟩)))
    have hD₀Q : D₀.coeff Q = 0 := Finsupp.notMem_support_iff.1 hQnotD₀
    have hDcQ : (Drep c).coeff Q = 0 := Finsupp.notMem_support_iff.1 hQnotDc
    have hcoeff := congrArg (fun E : Divisor k L ↦ E.coeff Q) hu
    rw [Divisor.coeff_principal, WeilDivisor.coeff_sub, WeilDivisor.coeff_sub,
      WeilDivisor.coeff_zsmul, hD₀Q, hDcQ] at hcoeff
    simpa using hcoeff

end SObjects

/-! ### Herbrand quotient of the `S`-ideles -/

section SIdelesHerbrand

variable {k F L : Type} [Field k] [Finite k] [Field F] [Field L]
  [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L] [FiniteDimensional F L]

/-- Product of semilocal representations over `S` (all units) and `Sᶜ` (integral units). -/
abbrev ffSIdelesPiRep (hF : IsFunctionField k F) (S : Finset (Place k F)) :
    Rep ℤ (L ≃ₐ[F] L) :=
  Rep.pi (Sum.elim (fun P : S ↦ ffSemilocalUnitsRep L P.val)
    (fun P : {P : Place k F // P ∉ S} ↦ ffSemilocalIntegralUnitsRep L P.val hF))

private def ffSIdelesToPiFun (hF : IsFunctionField k F) (S : Finset (Place k F))
    (a : ffSIdeles F L S) :
    (i : S ⊕ {P : Place k F // P ∉ S}) →
      (Sum.elim (fun P : S ↦ ffSemilocalUnitsRep L P.val)
        (fun P : {P : Place k F // P ∉ S} ↦ ffSemilocalIntegralUnitsRep L P.val hF) i).V
  | Sum.inl P => Additive.ofMul (Units.map (ffAdeleSemilocalHom (L :=
      L) hF P.val).toMonoidHom a.val)
  | Sum.inr P => Additive.ofMul ⟨Units.map (ffAdeleSemilocalHom (L :=
      L) hF P.val).toMonoidHom a.val,
      (mem_ffSemilocalIntegralUnits_iff L P.val hF _).2 fun Q ↦ by
        let _ : ∀ Q' : {Q' : Place k L // Q'.restrict k F = P.val},
            Algebra P.val.Completion Q'.val.Completion :=
          fun Q' ↦ P.val.completionExtensionAlgebra Q'.val Q'.property
        rw [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
          ffSemilocalEquiv_ffAdeleSemilocalHom]
        exact a.property Q.val (by rw [Q.property]; exact P.property)⟩

private def ffSIdelesOfPiAdele (hF : IsFunctionField k F) (S : Finset (Place k F))
    (y : (ffSIdelesPiRep (L := L) hF S).V) (inv : Bool) : FunctionFieldAdeleRing k L :=
  ⟨fun Q ↦
    let P := Q.restrict k F
    let _ := Classical.propDecidable (P ∈ S)
    let _ : ∀ Q' : {Q' : Place k L // Q'.restrict k F =
        P}, Algebra P.Completion Q'.val.Completion :=
      fun Q' ↦ P.completionExtensionAlgebra Q'.val Q'.property
    if hP : P ∈ S then
      let u : (P.Completion ⊗[F] L)ˣ := Additive.toMul (y (Sum.inl ⟨P, hP⟩))
      ffSemilocalEquiv (L := L) hF P (if inv then (u⁻¹ : (P.Completion ⊗[F] L)ˣ) else u) ⟨Q, rfl⟩
    else
      let u : ffSemilocalIntegralUnits L P hF := Additive.toMul (y (Sum.inr ⟨P, hP⟩))
      ffSemilocalEquiv (L := L) hF P
        (if inv then ((u⁻¹ : ffSemilocalIntegralUnits L P hF).val :
            (P.Completion ⊗[F] L)ˣ) else u.val)
        ⟨Q, rfl⟩,
    by
      rw [Filter.eventually_cofinite]
      refine (finite_ffPlacesAbove (k := k) (F := F) (L := L) S).subset fun Q hQ ↦ ?_
      by_contra hnot
      have hP : Q.restrict k F ∉ S := hnot
      apply hQ
      dsimp only
      simp only [hP, ↓reduceDIte]
      refine Q.completionPlace.mem_integers_iff.2 ?_
      rw [Place.completionPlace_valuation]
      let u : ffSemilocalIntegralUnits L (Q.restrict k F) hF :=
        Additive.toMul (y (Sum.inr ⟨Q.restrict k F, hP⟩))
      cases inv
      · exact ((mem_ffSemilocalIntegralUnits_iff L
          (Q.restrict k F) hF u.val).1 u.property ⟨Q, rfl⟩).le
      · exact ((mem_ffSemilocalIntegralUnits_iff L (Q.restrict k F) hF (u⁻¹).val).1 (u⁻¹).property
          ⟨Q, rfl⟩).le⟩

private theorem ffSIdelesOfPiAdele_apply (hF : IsFunctionField k F) (S : Finset (Place k F))
    (y : (ffSIdelesPiRep (L := L) hF S).V) (inv : Bool) (Q : Place k L) :
    (ffSIdelesOfPiAdele hF S y inv) Q =
      let P := Q.restrict k F
      let _ := Classical.propDecidable (P ∈ S)
      let _ : ∀ Q' : {Q' : Place k L // Q'.restrict k F = P},
          Algebra P.Completion Q'.val.Completion :=
        fun Q' ↦ P.completionExtensionAlgebra Q'.val Q'.property
      if hP : P ∈ S then
        let u : (P.Completion ⊗[F] L)ˣ := Additive.toMul (y (Sum.inl ⟨P, hP⟩))
        ffSemilocalEquiv (L := L) hF P (if inv then (u⁻¹ : (P.Completion ⊗[F] L)ˣ) else u) ⟨Q, rfl⟩
      else
        let u : ffSemilocalIntegralUnits L P hF := Additive.toMul (y (Sum.inr ⟨P, hP⟩))
        ffSemilocalEquiv (L := L) hF P
          (if inv then ((u⁻¹ : ffSemilocalIntegralUnits L P hF).val : (P.Completion ⊗[F] L)ˣ)
            else u.val)
          ⟨Q, rfl⟩ :=
  rfl

private def ffSIdelesOfPiFun (hF : IsFunctionField k F) (S : Finset (Place k F))
    (y : (ffSIdelesPiRep (L := L) hF S).V) : ffSIdeles F L S := by
  let a := ffSIdelesOfPiAdele hF S y false
  let b := ffSIdelesOfPiAdele hF S y true
  have hab : a * b = 1 := by
    ext Q
    change a Q * b Q = 1
    dsimp only [a, b]
    rw [ffSIdelesOfPiAdele_apply, ffSIdelesOfPiAdele_apply]
    dsimp only
    by_cases hP : Q.restrict k F ∈ S
    · simp only [hP, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      rw [← Pi.mul_apply, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one,
        Pi.one_apply]
    · simp only [hP, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      rw [← Pi.mul_apply, ← map_mul, ← Units.val_mul, Subgroup.coe_inv, mul_inv_cancel,
        Units.val_one, map_one, Pi.one_apply]
  have hba : b * a = 1 := mul_comm a b ▸ hab
  refine ⟨⟨a, b, hab, hba⟩, fun Q hQ ↦ ?_⟩
  change Valued.v (a Q) = 1
  dsimp only [a]
  rw [ffSIdelesOfPiAdele_apply]
  dsimp only
  simp only [hQ, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
  let u : ffSemilocalIntegralUnits L (Q.restrict k F) hF :=
    Additive.toMul (y (Sum.inr ⟨Q.restrict k F, hQ⟩))
  exact (mem_ffSemilocalIntegralUnits_iff L (Q.restrict k F) hF u.val).1 u.property ⟨Q, rfl⟩

private def ffSIdelesToSemilocalUnits (hF : IsFunctionField k F) (S : Finset (Place k F))
    (P : Place k F) : ffSIdelesRep F L S ⟶ ffSemilocalUnitsRep L P :=
  let _ := ffSIdelesMulDistribMulAction (k := k) (F := F) (L := L) S
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    ((Units.map (ffAdeleSemilocalHom (L := L) hF P).toMonoidHom).comp
      (ffSIdeles F L S).subtype).toAdditive.toIntLinearMap fun σ a ↦
    congrArg Additive.ofMul <| Units.ext <| by
      change ffAdeleSemilocalHom (L := L) hF P
          ((ffIdeleGaloisAction k F L σ a.toMul.val : FunctionFieldIdeleGroup k L) :
            FunctionFieldAdeleRing k L) =
        Algebra.TensorProduct.baseChangeAutHom P.Completion L σ
          (ffAdeleSemilocalHom (L := L) hF P
            ((a.toMul.val : FunctionFieldIdeleGroup k L) : FunctionFieldAdeleRing k L))
      rw [coe_ffIdeleGaloisAction]
      exact ffAdeleSemilocalHom_ffAdeleGaloisAction hF P σ _

private def ffSIdelesToSemilocalIntegralUnits (hF : IsFunctionField k F) (S : Finset (Place k F))
    (P : Place k F) (hP : P ∉ S) : ffSIdelesRep F L S ⟶ ffSemilocalIntegralUnitsRep L P hF :=
  let _ := ffSIdelesMulDistribMulAction (k := k) (F := F) (L := L) S
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (((Units.map (ffAdeleSemilocalHom (L := L) hF P).toMonoidHom).comp
      (ffSIdeles F L S).subtype).codRestrict (ffSemilocalIntegralUnits L P hF) fun a ↦
        (mem_ffSemilocalIntegralUnits_iff L P hF _).2 fun Q ↦ by
          let _ : ∀ Q' : {Q' : Place k L // Q'.restrict k F = P},
              Algebra P.Completion Q'.val.Completion :=
            fun Q' ↦ P.completionExtensionAlgebra Q'.val Q'.property
          rw [MonoidHom.comp_apply, Subgroup.coe_subtype, Units.coe_map,
            RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
            ffSemilocalEquiv_ffAdeleSemilocalHom]
          exact a.property Q.val
              (by rw [Q.property]; exact hP)).toAdditive.toIntLinearMap fun σ a ↦ by
    let _ := ffSemilocalIntegralUnitsMulDistribMulAction L P hF
    let f : ffSIdeles F L S →* ffSemilocalIntegralUnits L P hF :=
      ((Units.map (ffAdeleSemilocalHom (L := L) hF P).toMonoidHom).comp
        (ffSIdeles F L S).subtype).codRestrict (ffSemilocalIntegralUnits L P hF) fun b ↦
        (mem_ffSemilocalIntegralUnits_iff L P hF _).2 fun Q ↦ by
          let _ : ∀ Q' : {Q' : Place k L // Q'.restrict k F = P},
              Algebra P.Completion Q'.val.Completion :=
            fun Q' ↦ P.completionExtensionAlgebra Q'.val Q'.property
          rw [MonoidHom.comp_apply, Subgroup.coe_subtype, Units.coe_map,
            RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
            ffSemilocalEquiv_ffAdeleSemilocalHom]
          exact b.property Q.val (by rw [Q.property]; exact hP)
    change Additive.ofMul (f (σ • a.toMul)) = Additive.ofMul (σ • f a.toMul)
    refine congrArg Additive.ofMul (Subtype.ext ?_)
    rw [coe_smul_ffSemilocalIntegralUnits L P hF]
    exact Units.ext <| by
      change ffAdeleSemilocalHom (L := L) hF P
          ((ffIdeleGaloisAction k F L σ a.toMul.val : FunctionFieldIdeleGroup k L) :
            FunctionFieldAdeleRing k L) =
        Algebra.TensorProduct.baseChangeAutHom P.Completion L σ
          (ffAdeleSemilocalHom (L := L) hF P
            ((a.toMul.val : FunctionFieldIdeleGroup k L) : FunctionFieldAdeleRing k L))
      rw [coe_ffIdeleGaloisAction]
      exact ffAdeleSemilocalHom_ffAdeleGaloisAction hF P σ _

private def ffSIdelesPiHom (hF : IsFunctionField k F) (S : Finset (Place k F)) :
    ffSIdelesRep F L S ⟶ ffSIdelesPiRep (L := L) hF S :=
  Rep.piLift fun
    | Sum.inl P => ffSIdelesToSemilocalUnits hF S P.val
    | Sum.inr P => ffSIdelesToSemilocalIntegralUnits hF S P.val P.property

/-- Product decomposition of `S`-ideles:
`I_{L,S} ≅ ∏_{P ∈ S} (F_P ⊗_F L)ˣ × ∏_{P ∉ S} ∏_{Q ∣ P} 𝒪_Qˣ`. -/
def ffSIdelesPiIso (hF : IsFunctionField k F) (S : Finset (Place k F)) :
    ffSIdelesRep F L S ≅ ffSIdelesPiRep (L := L) hF S := by
  let _ := ffSIdelesMulDistribMulAction (k := k) (F := F) (L := L) S
  have hf_eq (a : (ffSIdelesRep F L S).V) :
      (ffSIdelesPiHom (L := L) hF S).hom a = ffSIdelesToPiFun hF S a.toMul := by
    funext i
    rcases i with P | P
    · exact Rep.piLift_hom_apply _ _ _
    · exact Rep.piLift_hom_apply _ _ _
  have hbij : Function.Bijective (ffSIdelesPiHom (L := L) hF S).hom := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun y ↦ Additive.ofMul (ffSIdelesOfPiFun hF S y),
      fun a ↦ ?_, fun y ↦ ?_⟩
    · refine Additive.toMul.injective <| Subtype.ext <| Units.ext ?_
      ext Q
      dsimp only
      rw [hf_eq]
      change ffSIdelesOfPiAdele hF S (ffSIdelesToPiFun hF S a.toMul) false Q =
        ((a.toMul.val : FunctionFieldIdeleGroup k L) : FunctionFieldAdeleRing k L) Q
      rw [ffSIdelesOfPiAdele_apply]
      dsimp only
      by_cases hP : Q.restrict k F ∈ S
      · simp only [hP, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, ffSIdelesToPiFun]
        exact ffSemilocalEquiv_ffAdeleSemilocalHom hF (Q.restrict k F)
          ((a.toMul.val : FunctionFieldIdeleGroup k L) : FunctionFieldAdeleRing k L) ⟨Q, rfl⟩
      · simp only [hP, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, ffSIdelesToPiFun]
        exact ffSemilocalEquiv_ffAdeleSemilocalHom hF (Q.restrict k F)
          ((a.toMul.val : FunctionFieldIdeleGroup k L) : FunctionFieldAdeleRing k L) ⟨Q, rfl⟩
    · funext i
      dsimp only
      rw [congrFun (hf_eq (Additive.ofMul (ffSIdelesOfPiFun hF S y))) i]
      rcases i with ⟨P, hP⟩ | ⟨P, hP⟩
      · refine Additive.toMul.injective <| Units.ext ?_
        let _ : ∀ Q : {Q : Place k L // Q.restrict k F = P},
            Algebra P.Completion Q.val.Completion :=
          fun Q ↦ P.completionExtensionAlgebra Q.val Q.property
        apply (ffSemilocalEquiv (L := L) hF P).injective
        funext ⟨Q, hQP⟩
        change ffSemilocalEquiv (L := L) hF P
          (ffAdeleSemilocalHom (L := L) hF P (ffSIdelesOfPiAdele hF S y false)) ⟨Q, hQP⟩ = _
        rw [ffSemilocalEquiv_ffAdeleSemilocalHom]
        subst hQP
        rw [ffSIdelesOfPiAdele_apply]
        dsimp only
        simp only [hP, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
        rfl
      · refine Additive.toMul.injective <| Subtype.ext <| Units.ext ?_
        let _ : ∀ Q : {Q : Place k L // Q.restrict k F = P},
            Algebra P.Completion Q.val.Completion :=
          fun Q ↦ P.completionExtensionAlgebra Q.val Q.property
        apply (ffSemilocalEquiv (L := L) hF P).injective
        funext ⟨Q, hQP⟩
        change ffSemilocalEquiv (L := L) hF P
          (ffAdeleSemilocalHom (L := L) hF P (ffSIdelesOfPiAdele hF S y false)) ⟨Q, hQP⟩ = _
        rw [ffSemilocalEquiv_ffAdeleSemilocalHom]
        subst hQP
        rw [ffSIdelesOfPiAdele_apply]
        dsimp only
        simp only [hP, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
        rfl
  have _ : IsIso (ffSIdelesPiHom (L := L) hF S) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hbij
  exact asIso (ffSIdelesPiHom (L := L) hF S)

/-- **Herbrand quotient of the `S`-ideles** for a cyclic Galois extension unramified outside `S`:
`h(I_{L,S}) = ∏_{P ∈ S} e(Q_P ∣ P) · f(Q_P ∣ P)`. -/
theorem herbrandQuotient_ffSIdelesRep [IsGalois F L] [IsCyclic (L ≃ₐ[F] L)]
    (hF : IsFunctionField k F) (S : Finset (Place k F))
    (hS : ∀ Q : Place k L, Q.restrict k F ∉ S → Place.ramificationIdx F Q = 1)
    (q : ∀ P : S, {Q : Place k L // Q.restrict k F = P.val}) :
    TateCohomology.herbrandQuotient (ffSIdelesRep F L S) =
      ∏ P : S, ((Place.ramificationIdx F (q P).val * Place.relativeDegree k F
          (q P).val : ℕ) : ℚ) := by
  have hzero (P : Place k F) (hP : P ∉ S) (n : ℤ) :
      Subsingleton (tateCohomology (ffSemilocalIntegralUnitsRep L P hF) n) := by
    obtain ⟨Q, hQ⟩ := Place.restrict_surjective_of_finiteDimensional (k' := k)
      hF (hF.finite_extension (E := L)) P
    dsimp only at hQ
    exact ModuleCat.subsingleton_of_isZero <|
      isZero_tateCohomology_ffSemilocalIntegralUnitsRep P hF Q hQ (hS Q (by rwa [hQ])) n
  have hS' (i : S ⊕ {P : Place k F // P ∉ S})
      (hi : i ∉ Finset.univ.map Function.Embedding.inl) :
      ∃ P : {P : Place k F // P ∉ S}, i = Sum.inr P := by
    rcases i with P | P
    · exact absurd (Finset.mem_map_of_mem _ (Finset.mem_univ P)) hi
    · exact ⟨P, rfl⟩
  rw [TateCohomology.herbrandQuotient_eq_of_iso (ffSIdelesPiIso hF S),
    TateCohomology.herbrandQuotient_pi _ (Finset.univ.map Function.Embedding.inl)
      (fun i hi ↦ by obtain ⟨P, rfl⟩ := hS' i hi; exact hzero P.val P.property 0)
      (fun i hi ↦ by obtain ⟨P, rfl⟩ := hS' i hi; exact hzero P.val P.property (-1)),
    Finset.prod_map]
  refine Finset.prod_congr rfl fun P _ ↦ ?_
  exact herbrandQuotient_ffSemilocalUnitsRep P.val hF (q P).val (q P).property

end SIdelesHerbrand

/-! ### Herbrand quotient of the `S`-units and the idele classes -/

section SUnitsHerbrand

variable {k F L : Type} [Field k] [Finite k] [Field F] [Field L]
  [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L] [FiniteDimensional F L]

@[instance_reducible]
private def ffPlacesAboveFintype (S : Finset (Place k F)) :
    Fintype ↥(ffPlacesAbove F L S) :=
  @Fintype.ofFinite _ (finite_ffPlacesAbove (F := F) (L := L) S).to_subtype

/-- Degree-weighted order map `U_{L,S} → augmentationSubrepresentation ℤ Gal(L/F) S_L`,
sending `u ↦ ∑_{Q ∈ S_L} (ord_Q(u) · deg Q) · [Q]`. -/
private def ffSUnitsWeightedOrdHom (hF : IsFunctionField k F) (S : Finset (Place k F)) :
    Additive (ffSUnits F L S) →+
      (augmentationSubrepresentation ℤ (L ≃ₐ[F] L) ↥(ffPlacesAbove F L S)).toSubmodule := by
  have hL : IsFunctionField k L := hF.finite_extension (E := L)
  let _ : Fintype ↥(ffPlacesAbove F L S) := ffPlacesAboveFintype S
  let f : Additive (ffSUnits F L S) →+ MonoidAlgebra ℤ ↥(ffPlacesAbove F L S) :=
    { toFun u := ∑ Q : ↥(ffPlacesAbove F L S),
        MonoidAlgebra.single Q (Q.val.ord (u.toMul.val : L) * (Q.val.degree : ℤ))
      map_zero' := by simp
      map_add' u v := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun Q _ ↦ ?_
        rw [← MonoidAlgebra.single_add, ← add_mul]
        congr 2
        exact Q.val.ord_mul u.toMul.val.ne_zero v.toMul.val.ne_zero }
  refine f.codRestrict _ fun u ↦ ?_
  rw [toSubmodule_augmentationSubrepresentation, LinearMap.mem_ker]
  change (MonoidAlgebra.basis ↥(ffPlacesAbove F L S) ℤ).sumCoords
      (∑ Q : ↥(ffPlacesAbove F L S),
        MonoidAlgebra.single Q (Q.val.ord (u.toMul.val : L) * (Q.val.degree : ℤ))) = 0
  rw [map_sum]
  have hterm : ∀ Q : ↥(ffPlacesAbove F L S),
      (MonoidAlgebra.basis ↥(ffPlacesAbove F L S) ℤ).sumCoords
        (MonoidAlgebra.single Q (Q.val.ord (u.toMul.val : L) * (Q.val.degree : ℤ))) =
      Q.val.ord (u.toMul.val : L) * (Q.val.degree : ℤ) := fun Q ↦ by
    simp
  rw [Finset.sum_congr rfl fun Q _ ↦ hterm Q]
  have hsupp : (Divisor.principal hL u.toMul.val).support ⊆
      (finite_ffPlacesAbove (k := k) (F := F) (L := L) S).toFinset := by
    intro Q hQ
    rw [Divisor.mem_support_principal_iff] at hQ
    rw [Set.Finite.mem_toFinset]
    by_contra hnot
    exact hQ ((mem_ffSUnits_iff_ord.1 u.toMul.property) Q hnot)
  have hdeg := Divisor.degree_principal hL u.toMul.val
  rw [Divisor.degree_apply,
    Finsupp.sum_of_support_subset _ hsupp (fun Q n ↦ n * (Q.degree : ℤ)) (by simp)] at hdeg
  let e : ↥(ffPlacesAbove F L S) ≃ (finite_ffPlacesAbove (k := k) (F := F) (L := L) S).toFinset :=
    Equiv.subtypeEquivRight fun Q ↦ (Set.Finite.mem_toFinset _).symm
  rw [← hdeg]
  refine (Fintype.sum_equiv e _
    (fun Q ↦ (Divisor.principal hL u.toMul.val) Q.val * (Q.val.degree : ℤ)) fun Q ↦ ?_).trans
    (Finset.sum_coe_sort (finite_ffPlacesAbove (k := k) (F := F) (L := L) S).toFinset
      (fun Q ↦ (Divisor.principal hL u.toMul.val) Q * (Q.degree : ℤ)))
  have hc : (Divisor.principal hL u.toMul.val) Q.val = Q.val.ord (u.toMul.val : L) :=
    Divisor.coeff_principal hL u.toMul.val Q.val
  change Q.val.ord (u.toMul.val : L) * (Q.val.degree : ℤ) =
    (Divisor.principal hL u.toMul.val) Q.val * (Q.val.degree : ℤ)
  rw [hc]

omit [Finite k] in
private theorem coeff_ffSUnitsWeightedOrdHom (hF : IsFunctionField k F) (S : Finset (Place k F))
    (u : Additive (ffSUnits F L S)) (Q : ↥(ffPlacesAbove F L S)) :
    (ffSUnitsWeightedOrdHom hF S u).val.coeff Q =
        Q.val.ord (u.toMul.val : L) * (Q.val.degree : ℤ) := by
  let _ : Fintype ↥(ffPlacesAbove F L S) := ffPlacesAboveFintype S
  dsimp only [ffSUnitsWeightedOrdHom, AddMonoidHom.codRestrict_apply]
  have hcoeff_add (f g : MonoidAlgebra ℤ ↥(ffPlacesAbove F L S)) :
      (f + g).coeff Q = f.coeff Q + g.coeff Q := by
    rw [MonoidAlgebra.coeff_add]; rfl
  let ev : MonoidAlgebra ℤ ↥(ffPlacesAbove F L S) →+ ℤ :=
    AddMonoidHom.mk' (fun f ↦ f.coeff Q) hcoeff_add
  change ev (∑ Q' : ↥(ffPlacesAbove F L S),
      MonoidAlgebra.single Q' (Q'.val.ord (u.toMul.val : L) * (Q'.val.degree : ℤ))) = _
  rw [map_sum, Finset.sum_eq_single Q]
  · dsimp only [ev]
    rw [AddMonoidHom.mk'_apply, MonoidAlgebra.coeff_single]
    exact Finsupp.single_eq_same
  · intro Q' _ hne
    dsimp only [ev]
    rw [AddMonoidHom.mk'_apply, MonoidAlgebra.coeff_single]
    exact Finsupp.single_eq_of_ne hne.symm
  · intro h; exact absurd (Finset.mem_univ Q) h

/-- Degree-weighted order map as a morphism of `Aut(L/F)`-representations. -/
private def ffSUnitsWeightedOrd (hF : IsFunctionField k F) (S : Finset (Place k F)) :
    ffSUnitsRep F L S ⟶ Rep.of
      (augmentationSubrepresentation ℤ (L ≃ₐ[F] L) ↥(ffPlacesAbove F L S)).toRepresentation :=
  let _ := ffSUnitsMulDistribMulAction (k := k) (F := F) (L := L) S
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (ffSUnitsWeightedOrdHom hF S).toIntLinearMap fun σ u ↦ Subtype.ext <| by
      apply MonoidAlgebra.ext
      apply Finsupp.ext
      intro Q
      simp only [AddMonoidHom.coe_toIntLinearMap]
      rw [coeff_ffSUnitsWeightedOrdHom]
      have hact : ((Representation.ofMulAction ℤ (L ≃ₐ[F] L) ↥(ffPlacesAbove F L S) σ
          (ffSUnitsWeightedOrdHom hF S u).val)).coeff Q =
          (ffSUnitsWeightedOrdHom hF S u).val.coeff (σ⁻¹ • Q) := by
        change Finsupp.mapDomain (MulAction.toPerm σ)
            (ffSUnitsWeightedOrdHom hF S u).val.coeff Q = _
        rw [Finsupp.mapDomain_equiv_apply]
        rfl
      change _ = ((Representation.ofMulAction ℤ (L ≃ₐ[F] L) ↥(ffPlacesAbove F L S) σ
          (ffSUnitsWeightedOrdHom hF S u).val)).coeff Q
      rw [hact, coeff_ffSUnitsWeightedOrdHom, coe_smul_ffPlacesAbove, Place.ord_smul,
        Place.degree_smul]
      rfl

private theorem finite_kernel_ffSUnitsWeightedOrd (hF : IsFunctionField k F)
    (S : Finset (Place k F)) :
    Finite ↑(kernel (ffSUnitsWeightedOrd (L := L) hF S)) := by
  have hL : IsFunctionField k L := hF.finite_extension (E := L)
  have _ : FiniteDimensional k (algebraicClosure k L) := hL.finiteDimensional_algebraicClosure
  have _ : Finite (algebraicClosure k L) := Module.finite_of_finite k
  have hker : Finite (LinearMap.ker ((forget₂ (Rep ℤ (L ≃ₐ[F] L)) (ModuleCat ℤ)).map
      (ffSUnitsWeightedOrd (L := L) hF S)).hom) := by
    refine Finite.of_injective (fun u ↦ (⟨(u.val.toMul.val : L), ?_⟩ : algebraicClosure k L)) ?_
    · rw [← Divisor.principal_eq_zero_iff_mem_algebraicClosure hL u.val.toMul.val]
      apply WeilDivisor.ext
      intro Q
      rw [Divisor.coeff_principal, WeilDivisor.coeff_zero]
      by_cases hQ : Q.restrict k F ∈ S
      · let u' : Additive (ffSUnits F L S) := u.val
        have h0 : (ffSUnitsWeightedOrdHom hF S u').val.coeff ⟨Q, hQ⟩ = 0 := by
          have hmem : ffSUnitsWeightedOrdHom hF S u' = 0 := u.property
          rw [hmem]; rfl
        rw [coeff_ffSUnitsWeightedOrdHom, mul_eq_zero] at h0
        exact h0.resolve_right
          (Nat.cast_ne_zero.2 (lt_of_lt_of_le Nat.zero_lt_one
            (Place.one_le_degree_of_isFunctionField (P := Q) hL)).ne')
      · exact (mem_ffSUnits_iff_ord.1 u.val.toMul.property) Q hQ
    · intro u v huv
      exact Subtype.ext <| Additive.toMul.injective <| Subtype.ext <| Units.ext <|
        congrArg Subtype.val huv
  exact Finite.of_equiv _ (PreservesKernel.iso (forget₂ (Rep ℤ (L ≃ₐ[F] L)) (ModuleCat ℤ))
    (ffSUnitsWeightedOrd (L := L) hF S) ≪≫ ModuleCat.kernelIsoKer _).toLinearEquiv.toEquiv.symm

/-- A finitely generated `ℤ`-module annihilated by a positive natural number `N` is finite. -/
private theorem finite_of_moduleFinite_of_nsmul_eq_zero {M : Type*} [AddCommGroup M]
    [Module.Finite ℤ M] {N : ℕ} (hN : 0 < N) (hkill : ∀ x : M, N • x = 0) : Finite M := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := M)
  have _ : NeZero N := ⟨hN.ne'⟩
  let φ : (s → ZMod N) → M := fun f ↦ ∑ x : s, (f x).val • (x : M)
  refine Finite.of_surjective φ fun m ↦ ?_
  have hm : m ∈ Submodule.span ℤ (s : Set M) := hs.symm ▸ Submodule.mem_top
  rw [Submodule.mem_span_finset] at hm
  obtain ⟨c, -, rfl⟩ := hm
  refine ⟨fun x ↦ (c x.val : ZMod N), ?_⟩
  dsimp only [φ]
  rw [Finset.univ_eq_attach, ← Finset.sum_attach s fun x ↦ c x • x]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hmod : (((c x.val : ZMod N).val : ℤ) - c x.val) =
      (N : ℤ) * ((((c x.val : ZMod N).val : ℤ) - c x.val) / N) := by
    have hdvd : (N : ℤ) ∣ (((c x.val : ZMod N).val : ℤ) - c x.val) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp
    exact (Int.mul_ediv_cancel' hdvd).symm
  have hzero : (((c x.val : ZMod N).val : ℤ) - c x.val) • (x : M) = 0 := by
    rw [hmod, mul_comm, mul_zsmul, natCast_zsmul, hkill, zsmul_zero]
  rw [sub_zsmul] at hzero
  have heq : (((c x.val : ZMod N).val : ℤ) • (x : M)) = c x.val • (x : M) :=
    sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hzero)
  rw [← natCast_zsmul]
  exact heq

private theorem finite_cokernel_ffSUnitsWeightedOrd (hF : IsFunctionField k F)
    (S : Finset (Place k F)) :
    Finite ↑(cokernel (ffSUnitsWeightedOrd (L := L) hF S)) := by
  have hL : IsFunctionField k L := hF.finite_extension (E := L)
  have _ : Finite ↥(ffPlacesAbove F L S) := (finite_ffPlacesAbove (F := F) (L := L) S).to_subtype
  let _ : Fintype ↥(ffPlacesAbove F L S) := ffPlacesAboveFintype S
  have _ : Finite (Divisor.degreeClass hL).ker := Divisor.finite_ker_degreeClass hL
  let h : ℕ := Divisor.classNumber hL
  have hh_pos : 0 < h := Divisor.classNumber_pos hL
  let D₀ : ℕ := ∏ Q : ↥(ffPlacesAbove F L S), Q.val.degree
  have hD₀_pos : 0 < D₀ := Finset.prod_pos fun Q _ ↦
    lt_of_lt_of_le Nat.zero_lt_one (Place.one_le_degree_of_isFunctionField (P := Q.val) hL)
  let N : ℕ := h * D₀
  have hN_pos : 0 < N := Nat.mul_pos hh_pos hD₀_pos
  set A := (augmentationSubrepresentation ℤ (L ≃ₐ[F] L) ↥(ffPlacesAbove F L S)).toSubmodule
  set rg := LinearMap.range ((forget₂ (Rep ℤ (L ≃ₐ[F] L)) (ModuleCat ℤ)).map
    (ffSUnitsWeightedOrd (L := L) hF S)).hom
  have hkill : ∀ v : A, N • (Submodule.Quotient.mk v : A ⧸ rg) = 0 := by
    intro v
    change Submodule.Quotient.mk (N • v) = (0 : A ⧸ rg)
    rw [Submodule.Quotient.mk_eq_zero]
    let D : Divisor k L := ∑ Q : ↥(ffPlacesAbove F L S),
      (((D₀ / Q.val.degree : ℕ) : ℤ) * v.val.coeff Q) • WeilDivisor.ofPoint Q.val
    have hD_deg : Divisor.degree D = 0 := by
      rw [map_sum]
      have hterm : ∀ Q : ↥(ffPlacesAbove F L S),
          Divisor.degree ((((D₀ / Q.val.degree : ℕ) : ℤ) * v.val.coeff Q) •
            WeilDivisor.ofPoint Q.val) = (D₀ : ℤ) * v.val.coeff Q := fun Q ↦ by
        rw [map_zsmul, Divisor.degree_ofPoint, zsmul_eq_mul]
        have hdvd : Q.val.degree ∣ D₀ := Finset.dvd_prod_of_mem _ (Finset.mem_univ Q)
        have hmul : ((D₀ / Q.val.degree : ℕ) : ℤ) * (Q.val.degree : ℤ) = (D₀ : ℤ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        calc (((D₀ / Q.val.degree : ℕ) : ℤ) * v.val.coeff Q) * (Q.val.degree : ℤ)
            = (((D₀ / Q.val.degree : ℕ) : ℤ) * (Q.val.degree : ℤ)) * v.val.coeff Q := by ring
          _ = (D₀ : ℤ) * v.val.coeff Q := by rw [hmul]
      rw [Finset.sum_congr rfl fun Q _ ↦ hterm Q, ← Finset.mul_sum]
      have hsum0 : ∑ Q : ↥(ffPlacesAbove F L S), v.val.coeff Q = 0 := by
        have hv0 := mem_augmentationSubrepresentation_iff.1 v.property
        rw [Module.Basis.coe_sumCoords] at hv0
        dsimp only at hv0
        rw [MonoidAlgebra.basis_repr] at hv0
        simpa [Finsupp.sum_fintype] using hv0
      rw [hsum0, mul_zero]
    let c : (Divisor.degreeClass hL).ker :=
      ⟨(Place.orderSystem hL).divisorClass D, by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass, hD_deg]⟩
    have hc_kill : h • c = 0 := by
      obtain ⟨k, hk⟩ := addOrderOf_dvd_natCard c
      have hh : h = Nat.card (Divisor.degreeClass hL).ker := Divisor.classNumber_def hL
      rw [hh, hk, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
    have hclass0 : (Place.orderSystem hL).divisorClass (h • D) = 0 := by
      rw [map_nsmul]
      exact congrArg Subtype.val hc_kill
    obtain ⟨u, hu⟩ := (Divisor.divisorClass_eq_zero_iff hL).1 hclass0
    have hcoeff_D : ∀ Q : Place k L, D.coeff Q =
        let _ := Classical.propDecidable (Q.restrict k F ∈ S)
        if hQ : Q.restrict k F ∈ S then ((D₀ / Q.degree : ℕ) : ℤ) * v.val.coeff ⟨Q, hQ⟩ else 0 := by
      intro Q
      change FunLike.evalAddMonoidHom (Divisor k L) Q D = _
      dsimp only [D]
      rw [map_sum]
      change ∑ x : ↥(ffPlacesAbove F L S),
        ((((D₀ / x.val.degree : ℕ) : ℤ) * v.val.coeff x) • WeilDivisor.ofPoint x.val).coeff Q = _
      by_cases hQ : Q.restrict k F ∈ S
      · simp only [hQ, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨Q, hQ⟩]
        · simp [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self]
        · intro Q' _ hne
          have hne' : Q'.val ≠ Q := fun h ↦ hne (Subtype.ext h)
          rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hne'.symm, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · simp only [hQ, ↓reduceDIte]
        refine Finset.sum_eq_zero fun Q' _ ↦ ?_
        have hne : Q'.val ≠ Q := fun h ↦ hQ (h ▸ Q'.property)
        rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hne.symm, mul_zero]
    have huS : u ∈ ffSUnits F L S := by
      rw [mem_ffSUnits_iff_ord]
      intro Q hQ
      have h1 := congrArg (fun E : Divisor k L ↦ E.coeff Q) hu
      rw [Divisor.coeff_principal, WeilDivisor.coeff_nsmul, hcoeff_D Q] at h1
      dsimp only at h1
      simp only [hQ, ↓reduceDIte] at h1
      exact h1
    refine ⟨Additive.ofMul ⟨u, huS⟩, Subtype.ext <| MonoidAlgebra.ext <| Finsupp.ext fun Q ↦ ?_⟩
    change (ffSUnitsWeightedOrdHom hF S (Additive.ofMul ⟨u, huS⟩)).val.coeff Q = (N • v).val.coeff Q
    rw [coeff_ffSUnitsWeightedOrdHom, toMul_ofMul]
    have h1 := congrArg (fun E : Divisor k L ↦ E.coeff Q.val) hu
    rw [Divisor.coeff_principal, WeilDivisor.coeff_nsmul, hcoeff_D Q.val] at h1
    dsimp only at h1
    have hQ2 : Q.val.restrict k F ∈ S := Q.property
    simp only [hQ2, ↓reduceDIte] at h1
    rw [h1]
    have hdvd : Q.val.degree ∣ D₀ := Finset.dvd_prod_of_mem _ (Finset.mem_univ Q)
    have hmul : ((D₀ / Q.val.degree : ℕ) : ℤ) * (Q.val.degree : ℤ) = (D₀ : ℤ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    change (h : ℤ) * (((D₀ / Q.val.degree : ℕ) : ℤ) * v.val.coeff Q) * (Q.val.degree : ℤ) =
      (N : ℤ) * v.val.coeff Q
    calc (h : ℤ) * (((D₀ / Q.val.degree : ℕ) : ℤ) * v.val.coeff Q) * (Q.val.degree : ℤ)
        = (h : ℤ) * (((D₀ / Q.val.degree : ℕ) : ℤ) * (Q.val.degree : ℤ)) * v.val.coeff Q := by ring
      _ = (h : ℤ) * (D₀ : ℤ) * v.val.coeff Q := by rw [hmul]
      _ = (N : ℤ) * v.val.coeff Q := by push_cast [N]; rfl
  have hkill_quot : ∀ x : A ⧸ rg, N • x = 0 := fun x ↦
    Quotient.inductionOn x fun v ↦ hkill v
  have _ : Finite (A ⧸ rg) := finite_of_moduleFinite_of_nsmul_eq_zero hN_pos hkill_quot
  exact Finite.of_equiv _ (PreservesCokernel.iso (forget₂ (Rep ℤ (L ≃ₐ[F] L)) (ModuleCat ℤ))
    (ffSUnitsWeightedOrd (L := L) hF S) ≪≫
      ModuleCat.cokernelIsoRangeQuotient _).toLinearEquiv.toEquiv.symm

omit [Finite k] in
/-- For Galois `L / F`, the stabilizer order of a place `Q` above `P` is `e(Q ∣ P) · f(Q ∣ P)`. -/
private theorem natCard_stabilizer_place_eq [IsGalois F L] (Q : Place k L) :
    Nat.card (MulAction.stabilizer (L ≃ₐ[F] L) Q) =
      Place.ramificationIdx F Q * Place.relativeDegree k F Q := by
  let P := Q.restrict k F
  let _ := P.completionExtensionAlgebra Q rfl
  have _ : FiniteDimensional P.Completion Q.Completion := P.finiteDimensional_completion Q rfl
  have _ : IsGalois P.Completion Q.Completion := isGalois_completion P Q rfl
  rw [Nat.card_congr (ffStabilizerDecompositionEquiv P Q rfl).toEquiv,
    IsGalois.card_aut_eq_finrank, P.finrank_completion Q rfl]

/-- **Herbrand quotient of the `S`-units** for cyclic Galois `L / F` and nonempty finite `S`:
`h(U_{L,S}) = (∏_{P ∈ S} e(Q_P ∣ P) · f(Q_P ∣ P)) / [L : F]`. -/
theorem herbrandQuotient_ffSUnitsRep [IsGalois F L] [IsCyclic (L ≃ₐ[F] L)]
    (hF : IsFunctionField k F) {S : Finset (Place k F)} (hS : S.Nonempty)
    (q : ∀ P : S, {Q : Place k L // Q.restrict k F = P.val}) :
    TateCohomology.herbrandQuotient (ffSUnitsRep F L S) =
      (∏ P : S, ((Place.ramificationIdx F (q P).val * Place.relativeDegree k F
          (q P).val : ℕ) : ℚ)) /
        (Module.finrank F L : ℚ) := by
  have _ : Finite ↥(ffPlacesAbove F L S) := (finite_ffPlacesAbove (F := F) (L := L) S).to_subtype
  have _ : Nonempty ↥(ffPlacesAbove F L S) := nonempty_ffPlacesAbove hF hS
  let _ : Fintype (MulAction.orbitRel.Quotient (L ≃ₐ[F] L) ↥(ffPlacesAbove F L S)) :=
    Fintype.ofFinite _
  have _ : Finite ↑(kernel (ffSUnitsWeightedOrd (L := L) hF S)) :=
    finite_kernel_ffSUnitsWeightedOrd hF S
  have _ : Finite ↑(cokernel (ffSUnitsWeightedOrd (L := L) hF S)) :=
    finite_cokernel_ffSUnitsWeightedOrd hF S
  rw [TateCohomology.herbrandQuotient_eq_of_finite_kernel_of_finite_cokernel
      (ffSUnitsWeightedOrd (L := L) hF S),
    TateCohomology.herbrandQuotient_augmentationSubrepresentation,
    IsGalois.card_aut_eq_finrank]
  congr 1
  -- Identify orbits on `S_L` with `S`.
  let φ : MulAction.orbitRel.Quotient (L ≃ₐ[F] L) ↥(ffPlacesAbove F L S) → S :=
    Quotient.lift (fun Q ↦ ⟨Q.val.restrict k F, Q.property⟩) fun Q₁ Q₂ h ↦ by
      obtain ⟨σ, rfl⟩ := h
      exact Subtype.ext (Place.restrict_smul σ Q₂.val)
  have hφ : Function.Bijective φ := by
    refine ⟨fun ω₁ ω₂ h ↦ ?_,
      fun P ↦ ⟨Quotient.mk _ ⟨(q P).val, show
          (q P).val.restrict k F ∈ S by rw [(q P).property]; exact P.property⟩,
        Subtype.ext (q P).property⟩⟩
    induction ω₁ using Quotient.inductionOn with | h Q₁ => ?_
    induction ω₂ using Quotient.inductionOn with | h Q₂ => ?_
    obtain ⟨σ, hσ⟩ := Place.exists_smul_eq_of_restrict_eq (F := F) (congrArg Subtype.val h).symm
    exact Quotient.sound ⟨σ, Subtype.ext hσ⟩
  let e : MulAction.orbitRel.Quotient (L ≃ₐ[F] L) ↥(ffPlacesAbove F L S) ≃ S :=
    Equiv.ofBijective φ hφ
  refine Fintype.prod_equiv e _ _ fun ω ↦ ?_
  have hres : ω.out.val.restrict k F = (q (e ω)).val.restrict k F := by
    have h1 : (e ω).val = ω.out.val.restrict k F := by
      change (φ ω).val = _
      conv_lhs => rw [← Quotient.out_eq ω]
      rfl
    rw [← h1, (q (e ω)).property]
  have hstab : MulAction.stabilizer (L ≃ₐ[F] L) ω.out =
      MulAction.stabilizer (L ≃ₐ[F] L) ω.out.val := by
    ext σ
    exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
  rw [hstab, natCard_stabilizer_place_eq ω.out.val,
    Place.ramificationIdx_eq_of_restrict_eq hres, Place.relativeDegree_eq_of_restrict_eq hres]

/-- **The Herbrand quotient of the idele classes** of a cyclic Galois extension `L / F` of global
function fields is the degree: `h(C_L) = [L : F]`. -/
theorem herbrandQuotient_ffIdeleClassRep_eq_finrank [IsGalois F L] [IsCyclic (L ≃ₐ[F] L)]
    (hF : IsFunctionField k F) :
    TateCohomology.herbrandQuotient
        (ffIdeleClassRep (k := k) (F := F) (hF.finite_extension (E := L))) =
      Module.finrank F L := by
  have hL : IsFunctionField k L := hF.finite_extension (E := L)
  obtain ⟨S, hSne, hunram, hgen⟩ := exists_finset_good_places (L := L) hF
  have hq : ∀ P : S, ∃ Q : Place k L, Q.restrict k F = P.val := fun P ↦
    Place.restrict_surjective_of_finiteDimensional (k' := k) hF hL P.val
  let q : ∀ P : S, {Q : Place k L // Q.restrict k F = P.val} := fun P ↦
    ⟨(hq P).choose, (hq P).choose_spec⟩
  have hprod_ne : (∏ P : S,
      ((Place.ramificationIdx F (q P).val * Place.relativeDegree k F (q P).val : ℕ) : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun P _ ↦ Nat.cast_ne_zero.2
      (mul_ne_zero (Place.ramificationIdx_pos F (q P).val).ne'
        (lt_of_lt_of_le Nat.zero_lt_one (Place.one_le_relativeDegree k F (q P).val)).ne')
  have hfin_ne : (Module.finrank F L : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have hU : TateCohomology.herbrandQuotient (ffSUnitsRep F L S) ≠ 0 := by
    rw [herbrandQuotient_ffSUnitsRep hF hSne q]
    exact div_ne_zero hprod_ne hfin_ne
  obtain ⟨hfin0, hfin1⟩ := TateCohomology.finite_tateCohomology_of_herbrandQuotient_ne_zero hU
  have _ : Finite ↑(tateCohomology (ffSIdeleShortComplex hL S).X₁ 0) := hfin0
  have _ : Finite ↑(tateCohomology (ffSIdeleShortComplex hL S).X₁ (-1)) := hfin1
  have hdiv := TateCohomology.herbrandQuotient_eq_div_of_shortExact
    (ffSIdeleShortComplex_shortExact hL hgen)
  change TateCohomology.herbrandQuotient (ffIdeleClassRep (k := k) (F := F) hL) =
    TateCohomology.herbrandQuotient (ffSIdelesRep F L S) /
      TateCohomology.herbrandQuotient (ffSUnitsRep F L S) at hdiv
  rw [hdiv, herbrandQuotient_ffSIdelesRep hF S hunram q,
    herbrandQuotient_ffSUnitsRep hF hSne q]
  field_simp

end SUnitsHerbrand

/-! ### The first fundamental inequality for `ffGlobalFormation` -/

section FirstInequality

open _root_.IntermediateField

variable {Fq K : Type} [Field Fq] [Finite Fq] [Field K] [Algebra Fq K]
  [Algebra Fq (SeparableClosure K)] [IsScalarTower Fq K (SeparableClosure K)]

/-- **A cyclic layer of `ffGlobalFormation hK` has Herbrand quotient its degree.** -/
theorem herbrandQuotient_rep_ffGlobalFormation_eq_degree (hK : IsFunctionField Fq K)
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) [IsCyclic Lay.Gal] :
    TateCohomology.herbrandQuotient (Lay.rep (ffGlobalFormation hK)) = Lay.degree := by
  have hle : fixedField Lay.ground.toSubgroup ≤ fixedField Lay.top.toSubgroup :=
    fixedField_le (OpenSubgroup.toSubgroup_le.2 Lay.top_le_ground)
  let _ := ffInclAlg hle
  have _ : IsScalarTower (fixedField Lay.ground.toSubgroup) (fixedField Lay.top.toSubgroup)
      (SeparableClosure K) := ⟨fun _ _ _ ↦ mul_assoc _ _ _⟩
  have _ : IsScalarTower Fq (fixedField Lay.ground.toSubgroup) (fixedField Lay.top.toSubgroup) :=
    ⟨fun c _ _ ↦ Subtype.ext (smul_mul_assoc c _ _)⟩
  have _ : IsScalarTower K (fixedField Lay.ground.toSubgroup) (fixedField Lay.top.toSubgroup) :=
    ⟨fun c _ _ ↦ Subtype.ext (smul_mul_assoc c _ _)⟩
  have _ : FiniteDimensional (fixedField Lay.ground.toSubgroup) (fixedField Lay.top.toSubgroup) :=
    Module.Finite.of_restrictScalars_finite K _ _
  have _ := Lay.isGalois_of_fixedField rfl rfl
  let e := Lay.galEquivOfFixedField rfl rfl
  have _ : IsCyclic Gal(fixedField Lay.top.toSubgroup/fixedField Lay.ground.toSubgroup) :=
    e.isCyclic.1 ‹_›
  rw [herbrandQuotient_rep_ffGlobalFormation hK Lay rfl
      (Lay.coe_galEquivOfFixedField_mk_apply rfl rfl),
    herbrandQuotient_ffIdeleClassRep_eq_finrank (hK.finite_extension (E := _)),
    NormalLayer.degree_eq_natCard_gal, Nat.card_congr e.toEquiv, IsGalois.card_aut_eq_finrank]

/-- **The first fundamental inequality on a cyclic layer of `ffGlobalFormation hK`.** -/
theorem degree_le_natCard_normQuotient_ffGlobalFormation_of_isCyclic (hK : IsFunctionField Fq K)
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) [IsCyclic Lay.Gal] :
    Lay.degree ≤ Nat.card (Lay.NormQuotient (ffGlobalFormation hK)) :=
  Lay.degree_le_natCard_normQuotient_of_herbrandQuotient_eq _
    (herbrandQuotient_rep_ffGlobalFormation_eq_degree hK Lay)

/-- **The first fundamental inequality** for a cyclic Galois extension `L / K` of global function
fields: `[L : K] ≤ [C_K : N_{L/K}(C_L)]`. -/
theorem finrank_le_index_range_ffIdeleClassNorm (hK : IsFunctionField Fq K)
    (L : Type) [Field L] [Algebra Fq L] [Algebra K L] [IsScalarTower Fq K L]
    [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)] :
    Module.finrank K L ≤ (ffIdeleClassNorm (L := L) hK).toMonoidHom.range.index := by
  let ι : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  let e := layerGalEquiv ι
  have _ : IsCyclic (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).Gal :=
    e.isCyclic.2 ‹_›
  calc Module.finrank K L
      = (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).degree := by
        rw [NormalLayer.degree_eq_natCard_gal, Nat.card_congr e.toEquiv,
          IsGalois.card_aut_eq_finrank]
    _ ≤ Nat.card ((NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).NormQuotient
          (ffGlobalFormation hK)) :=
        degree_le_natCard_normQuotient_ffGlobalFormation_of_isCyclic hK _
    _ = (ffIdeleClassNorm (L := L) hK).toMonoidHom.range.index := by
        rw [Subgroup.index_eq_card]
        exact (Nat.card_congr (ffGlobalLayerNormQuotientEquiv L hK).toEquiv).symm.trans
          (Nat.card_congr Additive.ofMul.symm)

/-- A cyclic Galois extension of global function fields with surjective idele-class norm is
trivial. -/
theorem finrank_eq_one_of_surjective_ffIdeleClassNorm (hK : IsFunctionField Fq K)
    (L : Type) [Field L] [Algebra Fq L] [Algebra K L] [IsScalarTower Fq K L]
    [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)]
    (h : Function.Surjective (ffIdeleClassNorm (L := L) hK)) :
    Module.finrank K L = 1 := by
  have hle := finrank_le_index_range_ffIdeleClassNorm hK L
  rw [MonoidHom.range_eq_top_of_surjective _ h, Subgroup.index_top] at hle
  exact le_antisymm hle Module.finrank_pos

end FirstInequality

end TauCeti.FunctionField
