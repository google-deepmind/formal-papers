module

public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.IdeleClassHom

import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.OpenSubgroup
import TauCeti.NumberTheory.NumberField.Units.SUnit.FundamentalSystem
import TauCeti.RingTheory.ClassGroup.HeightOneSpectrum

/-!
# Idelic Local-Unit Descent and Double-Pigeonhole Factory for Sonn's Proof

This module constructs the `S`-idelic local-unit descent and the double-pigeonhole factory
underlying J. Sonn's theorem (*$\mathbb{Q}$-admissibility of solvable groups*, Journal of Algebra
**84** (1983), 411–419):

1. **`S`-unit finiteness and class-group generation**:
   - `exists_finset_primes_generate_classGroup` enlarges any finite set of rational primes `S₀` to
     a finite set `S ⊇ S₀` whose primes above in `K` generate `ClassGroup (𝓞 K)`.
   - `finite_sUnit_hom` and `instFiniteSUnitHom` prove finiteness of
     `((primesAbove (𝓞 ℚ) (𝓞 K) S).unit K) →* M` via the finite generation of `S`-units
     (`SUnit.closure_fundSystem_sup_torsion_eq_top`).
2. **Descending `Gal(K/ℚ)`-equivariant local tame unit maps via `S`-ideles**:
   - `adicCompletionIntegersUnitToUnit`, `unitOfValuedEqOne`, `adicCompletionIntegersUnitsCongr`,
     and `sUnitToLocalUnits` provide the local integral-unit transport and `S`-unit specialization
     interface.
   - `EquivariantLocalUnitsHom K T M` and `exists_equivariantIdeleClassHom_of_localUnits` descend
     any `Gal(K/ℚ)`-equivariant open-kernel family of local integral-unit homomorphisms above `T`
     (`Disjoint S T`) vanishing on all `S`-units along `0 → U_{K,S} → I_{K,S} → C_K → 0`.
3. **Double-pigeonhole factory**:
   - `exists_split_hom_from_sequence` extracts `i < j` with
     `fundamentalClassPushforward (Φ i * (Φ j)⁻¹) = 0` from any sequence in
     `EquivariantIdeleClassHom K M`.
   - `exists_equivariantIdeleClassHom_from_localUnits_sequence` and
     `exists_split_hom_from_localUnits_sequence` combine `S`-unit pigeonhole with `H²` pigeonhole
     on sequences of `Gal(K/ℚ)`-equivariant local-unit maps supported at distinct rational primes.

## Main declarations

- `TauCeti.Algebra.SchacherSonnProof.exists_finset_primes_generate_classGroup`,
  `TauCeti.Algebra.SchacherSonnProof.finite_sUnit_hom`,
  `TauCeti.Algebra.SchacherSonnProof.instFiniteSUnitHom`
- `TauCeti.Algebra.SchacherSonnProof.adicCompletionIntegersUnitToUnit`,
  `TauCeti.Algebra.SchacherSonnProof.unitOfValuedEqOne`,
  `TauCeti.Algebra.SchacherSonnProof.adicCompletionIntegersUnitsCongr`,
  `TauCeti.Algebra.SchacherSonnProof.sUnitToLocalUnits`
- `TauCeti.Algebra.SchacherSonnProof.EquivariantLocalUnitsHom`,
  `TauCeti.Algebra.SchacherSonnProof.EquivariantLocalUnitsHom.toSUnitHom`,
  `TauCeti.Algebra.SchacherSonnProof.EquivariantLocalUnitsHom.coindOfStabilizer`,
  `TauCeti.Algebra.SchacherSonnProof.exists_equivariantIdeleClassHom_of_localUnits`
- `TauCeti.Algebra.SchacherSonnProof.exists_split_hom_from_sequence`,
  `TauCeti.Algebra.SchacherSonnProof.exists_equivariantIdeleClassHom_from_localUnits_sequence`,
  `TauCeti.Algebra.SchacherSonnProof.exists_split_hom_from_localUnits_sequence`
-/

public section
noncomputable section

open CategoryTheory IntermediateField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  NumberField
open scoped NumberField AdeleGaloisAction AdicCompletionExtension Pointwise

namespace TauCeti.Algebra.SchacherSonnProof

open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields

attribute [local instance high] Algebra.toModule

/-! ### 1. `S`-unit finiteness and class-group generation -/

/-- For any finite extension `K : IntermediateField ℚ (SeparableClosure ℚ)` and any finite set
`S₀` of finite places of `ℚ`, there exists a finite set `S ⊇ S₀` such that the primes of `K`
above `S` generate `ClassGroup (𝓞 K)`. -/
theorem exists_finset_primes_generate_classGroup
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K]
    (S₀ : Finset (HeightOneSpectrum (𝓞 ℚ))) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 ℚ)), S₀ ⊆ S ∧
      Subgroup.closure (HeightOneSpectrum.classGroupMk ''
        primesAbove (𝓞 ℚ) (𝓞 K) (S : Set (HeightOneSpectrum (𝓞 ℚ)))) = ⊤ := by
  classical
  obtain ⟨T₀, hT₀_fin, hT₀_gen⟩ :=
    ClassGroup.exists_finite_closure_classGroupMk_image_eq_top (R := 𝓞 K)
  let S : Finset (HeightOneSpectrum (𝓞 ℚ)) :=
    S₀ ∪ (hT₀_fin.image (HeightOneSpectrum.under (𝓞 ℚ))).toFinset
  refine ⟨S, Finset.subset_union_left, eq_top_iff.mpr ?_⟩
  rw [← hT₀_gen]
  refine Subgroup.closure_mono (Set.image_mono fun w hw ↦ ?_)
  rw [mem_primesAbove_iff]
  exact Finset.mem_coe.mpr
    (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr ⟨w, hw, rfl⟩))

/-- For any finite set `S` of rational primes and any finite commutative group `M`, the group of
homomorphisms `((primesAbove (𝓞 ℚ) (𝓞 K) S).unit K) →* M` out of the `S`-units of `K` is
finite. -/
theorem finite_sUnit_hom
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K]
    (S : Finset (HeightOneSpectrum (𝓞 ℚ))) (M : Type) [CommGroup M] [Finite M] :
    Finite ((primesAbove (𝓞 ℚ) (𝓞 K)
      (S : Set (HeightOneSpectrum (𝓞 ℚ)))).unit K →* M) := by
  classical
  set S_K : Set (HeightOneSpectrum (𝓞 K)) :=
    primesAbove (𝓞 ℚ) (𝓞 K) (S : Set (HeightOneSpectrum (𝓞 ℚ)))
  have _ : Finite S_K := (primesAbove_finite (𝓞 ℚ) (𝓞 K) S.finite_toSet).to_subtype
  have hfg : Group.FG (S_K.unit K) := inferInstance
  obtain ⟨G, hG, hG_fin⟩ := Group.fg_iff.mp hfg
  let _ : Finite G := hG_fin.to_subtype
  refine Finite.of_injective (fun (f : S_K.unit K →* M) (g : G) ↦ f g.val) fun f₁ f₂ h ↦ ?_
  have hle : Subgroup.closure G ≤ f₁.eqLocus f₂ :=
    (Subgroup.closure_le (f₁.eqLocus f₂)).mpr fun g hg ↦ congrFun h ⟨g, hg⟩
  rw [hG] at hle
  ext x; exact hle (Subgroup.mem_top x)

/-- Finiteness instance for homomorphisms out of the `S`-units of `K` into a finite commutative
group `M`. -/
instance instFiniteSUnitHom
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K]
    (S : Finset (HeightOneSpectrum (𝓞 ℚ))) (M : Type) [CommGroup M] [Finite M] :
    Finite
      ((primesAbove (𝓞 ℚ) (𝓞 K) (S : Set (HeightOneSpectrum (𝓞 ℚ)))).unit K →* M) :=
  finite_sUnit_hom K S M

/-! ### 2. Local integral-unit API and `S`-idele descent -/

section LocalUnitsAPI

variable {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]

/-- Canonical inclusion `(w.adicCompletionIntegers K)ˣ →* (w.adicCompletion K)ˣ` of local
integral units into local field units. -/
def adicCompletionIntegersUnitToUnit (w : HeightOneSpectrum (𝓞 K)) :
    (w.adicCompletionIntegers K)ˣ →* (w.adicCompletion K)ˣ :=
  Units.map (w.adicCompletionIntegers K).subtype.toMonoidHom

/-- Unfolded formula for `adicCompletionIntegersUnitToUnit`. -/
theorem adicCompletionIntegersUnitToUnit_def (w : HeightOneSpectrum (𝓞 K)) :
    adicCompletionIntegersUnitToUnit w =
      Units.map (w.adicCompletionIntegers K).subtype.toMonoidHom := (rfl)

/-- Coercion of `adicCompletionIntegersUnitToUnit w u` to `w.adicCompletion K`. -/
@[simp, grind =]
theorem coe_adicCompletionIntegersUnitToUnit (w : HeightOneSpectrum (𝓞 K))
    (u : (w.adicCompletionIntegers K)ˣ) :
    (adicCompletionIntegersUnitToUnit w u : w.adicCompletion K) =
      ((u : w.adicCompletionIntegers K) : w.adicCompletion K) := (rfl)

/-- Every local integral unit has valuation `1` in `w.adicCompletion K`. -/
theorem valued_adicCompletionIntegersUnitToUnit (w : HeightOneSpectrum (𝓞 K))
    (u : (w.adicCompletionIntegers K)ˣ) :
    Valued.v (adicCompletionIntegersUnitToUnit w u : w.adicCompletion K) = 1 :=
  (adicCompletionIntegers.integers K w).valuation_unit u

/-- Lift a unit `u : (w.adicCompletion K)ˣ` of valuation `1` to
`(w.adicCompletionIntegers K)ˣ`. -/
def unitOfValuedEqOne {w : HeightOneSpectrum (𝓞 K)} (u : (w.adicCompletion K)ˣ)
    (hu : Valued.v (u : w.adicCompletion K) = 1) :
    (w.adicCompletionIntegers K)ˣ where
  val := ⟨u, (w.mem_adicCompletionIntegers (𝓞 K) K).mpr hu.le⟩
  inv := ⟨(u⁻¹ : (w.adicCompletion K)ˣ), by
    rw [w.mem_adicCompletionIntegers (𝓞 K) K, Units.val_inv_eq_inv_val, map_inv₀, hu,
      inv_one]⟩
  val_inv := Subtype.ext u.mul_inv
  inv_val := Subtype.ext u.inv_mul

/-- Unfolded coercion formula for `unitOfValuedEqOne`. -/
theorem unitOfValuedEqOne_def {w : HeightOneSpectrum (𝓞 K)} (u : (w.adicCompletion K)ˣ)
    (hu : Valued.v (u : w.adicCompletion K) = 1) :
    ((unitOfValuedEqOne u hu : w.adicCompletionIntegers K) : w.adicCompletion K) = u := (rfl)

/-- Coercing `unitOfValuedEqOne u hu` to `w.adicCompletion K` recovers `u`. -/
@[simp, grind =]
theorem coe_unitOfValuedEqOne {w : HeightOneSpectrum (𝓞 K)} (u : (w.adicCompletion K)ˣ)
    (hu : Valued.v (u : w.adicCompletion K) = 1) :
    ((unitOfValuedEqOne u hu : w.adicCompletionIntegers K) : w.adicCompletion K) = u := (rfl)

/-- `adicCompletionIntegersUnitToUnit` is a left inverse to `unitOfValuedEqOne`. -/
@[simp, grind =]
theorem adicCompletionIntegersUnitToUnit_unitOfValuedEqOne {w : HeightOneSpectrum (𝓞 K)}
    (u : (w.adicCompletion K)ˣ) (hu : Valued.v (u : w.adicCompletion K) = 1) :
    adicCompletionIntegersUnitToUnit w (unitOfValuedEqOne u hu) = u :=
  Units.ext rfl

/-- `unitOfValuedEqOne` is a left inverse to `adicCompletionIntegersUnitToUnit`. -/
@[simp, grind =]
theorem unitOfValuedEqOne_adicCompletionIntegersUnitToUnit {w : HeightOneSpectrum (𝓞 K)}
    (u : (w.adicCompletionIntegers K)ˣ)
    (hu : Valued.v (adicCompletionIntegersUnitToUnit w u : w.adicCompletion K) = 1) :
    unitOfValuedEqOne (adicCompletionIntegersUnitToUnit w u) hu = u :=
  Units.ext (Subtype.ext rfl)

/-- `unitOfValuedEqOne` sends `1` to `1`. -/
@[simp]
theorem unitOfValuedEqOne_one {w : HeightOneSpectrum (𝓞 K)}
    (h1 : Valued.v ((1 : (w.adicCompletion K)ˣ) : w.adicCompletion K) = 1) :
    unitOfValuedEqOne (1 : (w.adicCompletion K)ˣ) h1 = 1 :=
  Units.ext (Subtype.ext rfl)

/-- `unitOfValuedEqOne` respects multiplication. -/
@[simp]
theorem unitOfValuedEqOne_mul {w : HeightOneSpectrum (𝓞 K)} (u₁ u₂ : (w.adicCompletion K)ˣ)
    (hu₁ : Valued.v (u₁ : w.adicCompletion K) = 1)
    (hu₂ : Valued.v (u₂ : w.adicCompletion K) = 1)
    (hu : Valued.v ((u₁ * u₂ : (w.adicCompletion K)ˣ) : w.adicCompletion K) = 1) :
    unitOfValuedEqOne (u₁ * u₂) hu =
      unitOfValuedEqOne u₁ hu₁ * unitOfValuedEqOne u₂ hu₂ :=
  Units.ext (Subtype.ext rfl)

/-- Ring isomorphism `w.adicCompletionIntegers K ≃+* w'.adicCompletionIntegers K` induced by an
automorphism `σ : K ≃ₐ[ℚ] K` carrying `w` to `w'`. -/
def adicCompletionIntegersCongr (σ : K ≃ₐ[ℚ] K) {w w' : HeightOneSpectrum (𝓞 K)}
    (h : w'.asIdeal = σ • w.asIdeal) :
    w.adicCompletionIntegers K ≃+* w'.adicCompletionIntegers K :=
  let f := adicCompletionCongr w w' σ.toRingEquiv (valuation_apply_eq_of_asIdeal_eq_smul σ h)
  { toFun := fun x ↦ ⟨f x.val, by
      rw [w'.mem_adicCompletionIntegers (𝓞 K) K, valued_adicCompletionCongr]
      exact (w.mem_adicCompletionIntegers (𝓞 K) K).mp x.property⟩
    invFun := fun y ↦ ⟨f.symm y.val, by
      have hsymm : f.symm = adicCompletionCongr w' w σ.symm.toRingEquiv
          (valuation_apply_eq_of_asIdeal_eq_smul σ⁻¹ (by rw [h, inv_smul_smul])) :=
        adicCompletionCongr_symm _
      rw [w.mem_adicCompletionIntegers (𝓞 K) K, hsymm, valued_adicCompletionCongr]
      exact (w'.mem_adicCompletionIntegers (𝓞 K) K).mp y.property⟩
    left_inv := fun x ↦ Subtype.ext (f.symm_apply_apply x.val)
    right_inv := fun y ↦ Subtype.ext (f.apply_symm_apply y.val)
    map_mul' := fun x y ↦ Subtype.ext (map_mul f x.val y.val)
    map_add' := fun x y ↦ Subtype.ext (map_add f x.val y.val) }

/-- Isomorphism `(w.adicCompletionIntegers K)ˣ ≃* (w'.adicCompletionIntegers K)ˣ` induced by an
automorphism `σ : K ≃ₐ[ℚ] K` carrying `w` to `w'` (`w'.asIdeal = σ • w.asIdeal`). -/
def adicCompletionIntegersUnitsCongr (σ : K ≃ₐ[ℚ] K) {w w' : HeightOneSpectrum (𝓞 K)}
    (h : w'.asIdeal = σ • w.asIdeal) :
    (w.adicCompletionIntegers K)ˣ ≃* (w'.adicCompletionIntegers K)ˣ :=
  Units.mapEquiv (adicCompletionIntegersCongr σ h).toMulEquiv

/-- Unfolded coercion formula for `adicCompletionIntegersUnitsCongr`. -/
theorem adicCompletionIntegersUnitsCongr_def (σ : K ≃ₐ[ℚ] K)
    {w w' : HeightOneSpectrum (𝓞 K)}
    (h : w'.asIdeal = σ • w.asIdeal) (u : (w.adicCompletionIntegers K)ˣ) :
    ((adicCompletionIntegersUnitsCongr σ h u : w'.adicCompletionIntegers K) :
        w'.adicCompletion K) =
      adicCompletionCongr w w' σ.toRingEquiv (valuation_apply_eq_of_asIdeal_eq_smul σ h)
        ((u : w.adicCompletionIntegers K) : w.adicCompletion K) := (rfl)

/-- Coercing `adicCompletionIntegersUnitsCongr σ h u` to `w'.adicCompletion K` applies
`adicCompletionCongr`. -/
@[simp, grind =]
theorem coe_adicCompletionIntegersUnitsCongr (σ : K ≃ₐ[ℚ] K)
    {w w' : HeightOneSpectrum (𝓞 K)}
    (h : w'.asIdeal = σ • w.asIdeal) (u : (w.adicCompletionIntegers K)ˣ) :
    ((adicCompletionIntegersUnitsCongr σ h u : w'.adicCompletionIntegers K) :
        w'.adicCompletion K) =
      adicCompletionCongr w w' σ.toRingEquiv (valuation_apply_eq_of_asIdeal_eq_smul σ h)
        ((u : w.adicCompletionIntegers K) : w.adicCompletion K) := (rfl)

/-- `adicCompletionIntegersUnitsCongr` at `1` is `MulEquiv.refl`. -/
@[simp]
theorem adicCompletionIntegersUnitsCongr_one {w : HeightOneSpectrum (𝓞 K)} :
    adicCompletionIntegersUnitsCongr (1 : K ≃ₐ[ℚ] K) (w := w) (w' := w) (by simp) =
      MulEquiv.refl _ := by
  refine MulEquiv.ext fun u ↦ Units.ext (Subtype.ext ?_)
  rw [coe_adicCompletionIntegersUnitsCongr]
  exact congrArg (fun f : w.adicCompletion K ≃+* w.adicCompletion K ↦ f _)
    (adicCompletionCongr_one (v := w))

/-- `adicCompletionIntegersUnitsCongr` respects composition of Galois automorphisms. -/
@[simp]
theorem adicCompletionIntegersUnitsCongr_trans (σ τ : K ≃ₐ[ℚ] K)
    {w w' w'' : HeightOneSpectrum (𝓞 K)} (hσ : w'.asIdeal = σ • w.asIdeal)
    (hτ : w''.asIdeal = τ • w'.asIdeal) :
    (adicCompletionIntegersUnitsCongr σ hσ).trans (adicCompletionIntegersUnitsCongr τ hτ) =
      adicCompletionIntegersUnitsCongr (τ * σ) (by rw [hτ, hσ, mul_smul]) := by
  refine MulEquiv.ext fun u ↦ Units.ext (Subtype.ext ?_)
  rw [MulEquiv.trans_apply, coe_adicCompletionIntegersUnitsCongr,
    coe_adicCompletionIntegersUnitsCongr, coe_adicCompletionIntegersUnitsCongr]
  have htr := adicCompletionCongr_trans (v := w) (w := w') (σ := σ.toRingEquiv)
    (valuation_apply_eq_of_asIdeal_eq_smul σ hσ) w'' τ.toRingEquiv
    (valuation_apply_eq_of_asIdeal_eq_smul τ hτ)
  exact congrArg (fun f : w.adicCompletion K ≃+* w''.adicCompletion K ↦ f _) htr

private theorem continuous_adicCompletionIntegersUnitsCongr (σ : K ≃ₐ[ℚ] K)
    {w w' : HeightOneSpectrum (𝓞 K)} (h : w'.asIdeal = σ • w.asIdeal) :
    Continuous (adicCompletionIntegersUnitsCongr σ h :
      (w.adicCompletionIntegers K)ˣ → (w'.adicCompletionIntegers K)ˣ) := by
  have hf : Continuous (adicCompletionIntegersCongr σ h :
      w.adicCompletionIntegers K → w'.adicCompletionIntegers K) :=
    ((continuous_adicCompletionCongr _).comp continuous_subtypeVal).subtype_mk _
  exact Units.continuous_iff.mpr ⟨hf.comp Units.continuous_val,
    (hf.comp Units.continuous_coe_inv).congr fun u ↦ by
      change (adicCompletionIntegersCongr σ h) (u⁻¹ : (w.adicCompletionIntegers K)ˣ) =
        (((adicCompletionIntegersUnitsCongr σ h u)⁻¹ : (w'.adicCompletionIntegers K)ˣ) :
          w'.adicCompletionIntegers K)
      rw [← map_inv (adicCompletionIntegersUnitsCongr σ h) u]
      rfl⟩

/-- Canonical embedding of `S`-units into `(w.adicCompletionIntegers K)ˣ` at any prime `w` of `K`
not lying above `S`. -/
def sUnitToLocalUnits {S : Set (HeightOneSpectrum (𝓞 ℚ))} {w : HeightOneSpectrum (𝓞 K)}
    (hw : w.under (𝓞 ℚ) ∉ S) :
    (primesAbove (𝓞 ℚ) (𝓞 K) S).unit K →* (w.adicCompletionIntegers K)ˣ where
  toFun a := unitOfValuedEqOne (w.ideleFiniteCoord (IdeleGroup.unitEmbedding (𝓞 K) K a.val))
    (mem_sIdeles_iff.mp ((unitEmbedding_mem_sIdeles_iff S a.val).mpr a.property) w hw)
  map_one' := Units.ext (Subtype.ext (by simp))
  map_mul' a b := Units.ext (Subtype.ext (by simp))

/-- Unfolded coercion formula for `sUnitToLocalUnits`. -/
theorem sUnitToLocalUnits_def {S : Set (HeightOneSpectrum (𝓞 ℚ))}
    {w : HeightOneSpectrum (𝓞 K)}
    (hw : w.under (𝓞 ℚ) ∉ S) (a : (primesAbove (𝓞 ℚ) (𝓞 K) S).unit K) :
    ((sUnitToLocalUnits hw a : w.adicCompletionIntegers K) : w.adicCompletion K) =
      algebraMap K (w.adicCompletion K) (a.val : K) := by
  rw [sUnitToLocalUnits, MonoidHom.coe_mk, OneHom.coe_mk, coe_unitOfValuedEqOne,
    HeightOneSpectrum.ideleFiniteCoord_unitEmbedding, Units.coe_map]
  rfl

/-- Coercing `sUnitToLocalUnits hw a` to `w.adicCompletion K` gives `algebraMap K _ a`. -/
@[simp, grind =]
theorem coe_sUnitToLocalUnits {S : Set (HeightOneSpectrum (𝓞 ℚ))}
    {w : HeightOneSpectrum (𝓞 K)}
    (hw : w.under (𝓞 ℚ) ∉ S) (a : (primesAbove (𝓞 ℚ) (𝓞 K) S).unit K) :
    ((sUnitToLocalUnits hw a : w.adicCompletionIntegers K) : w.adicCompletion K) =
      algebraMap K (w.adicCompletion K) (a.val : K) :=
  sUnitToLocalUnits_def hw a

end LocalUnitsAPI

/-- A continuous `Gal(K/ℚ)`-equivariant family of local integral-unit homomorphisms above a finite
set `T` of rational primes. -/
structure EquivariantLocalUnitsHom (K : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K] (T : Finset (HeightOneSpectrum (𝓞 ℚ))) (M : Type) [CommGroup M]
    [MulDistribMulAction (K ≃ₐ[ℚ] K) M] where
  /-- Local integral-unit homomorphism at each prime `w` of `K` above `T`. -/
  toLocalHom : ∀ w ∈ primesAbove (𝓞 ℚ) (𝓞 K) (T : Set (HeightOneSpectrum (𝓞 ℚ))),
    (w.adicCompletionIntegers K)ˣ →* M
  /-- Openness of `(toLocalHom w hw).ker` in `(w.adicCompletionIntegers K)ˣ`. -/
  isOpen_ker : ∀ w
    (hw : w ∈ primesAbove (𝓞 ℚ) (𝓞 K) (T : Set (HeightOneSpectrum (𝓞 ℚ)))),
    IsOpen ((toLocalHom w hw).ker : Set (w.adicCompletionIntegers K)ˣ)
  /-- `Gal(K/ℚ)`-equivariance across primes `w, w'` above `T` with
  `w'.asIdeal = σ • w.asIdeal`. -/
  map_smul : ∀ (σ : K ≃ₐ[ℚ] K) {w w' : HeightOneSpectrum (𝓞 K)}
    (hw : w ∈ primesAbove (𝓞 ℚ) (𝓞 K) (T : Set (HeightOneSpectrum (𝓞 ℚ))))
    (hw' : w' ∈ primesAbove (𝓞 ℚ) (𝓞 K) (T : Set (HeightOneSpectrum (𝓞 ℚ))))
    (h : w'.asIdeal = σ • w.asIdeal) (u : (w.adicCompletionIntegers K)ˣ),
    toLocalHom w' hw' (adicCompletionIntegersUnitsCongr σ h u) = σ • toLocalHom w hw u

namespace EquivariantLocalUnitsHom

variable {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
  {T : Finset (HeightOneSpectrum (𝓞 ℚ))}
  {M : Type} [CommGroup M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]

/-- Extensionality for `EquivariantLocalUnitsHom`. -/
@[ext]
theorem ext {φ₁ φ₂ : EquivariantLocalUnitsHom K T M}
    (h : ∀ w (hw : w ∈ primesAbove (𝓞 ℚ) (𝓞 K) (T : Set (HeightOneSpectrum (𝓞 ℚ))))
      (u : (w.adicCompletionIntegers K)ˣ), φ₁.toLocalHom w hw u = φ₂.toLocalHom w hw u) :
    φ₁ = φ₂ := by
  cases φ₁; cases φ₂; congr
  funext w hw; exact MonoidHom.ext (h w hw)

/-- Pointwise identity in `EquivariantLocalUnitsHom K T M`. -/
instance instOne : One (EquivariantLocalUnitsHom K T M) where
  one :=
    { toLocalHom := fun _ _ ↦ 1
      isOpen_ker := fun _ _ ↦ by rw [MonoidHom.ker_one, Subgroup.coe_top]; exact isOpen_univ
      map_smul := fun _ _ _ _ _ _ _ ↦ by simp }

/-- Pointwise multiplication in `EquivariantLocalUnitsHom K T M`. -/
instance instMul : Mul (EquivariantLocalUnitsHom K T M) where
  mul φ₁ φ₂ :=
    { toLocalHom := fun w hw ↦ φ₁.toLocalHom w hw * φ₂.toLocalHom w hw
      isOpen_ker := fun w hw ↦ Subgroup.isOpen_mono
        (H₁ := (φ₁.toLocalHom w hw).ker ⊓ (φ₂.toLocalHom w hw).ker)
        (fun u hu ↦ by
          obtain ⟨hu₁, hu₂⟩ := Subgroup.mem_inf.mp hu
          rw [MonoidHom.mem_ker] at hu₁ hu₂ ⊢
          rw [MonoidHom.mul_apply, hu₁, hu₂, one_mul])
        ((φ₁.isOpen_ker w hw).inter (φ₂.isOpen_ker w hw))
      map_smul := fun σ _ _ hw hw' h u ↦ by
        rw [MonoidHom.mul_apply, MonoidHom.mul_apply, φ₁.map_smul σ hw hw' h u,
          φ₂.map_smul σ hw hw' h u, smul_mul'] }

/-- Pointwise inversion in `EquivariantLocalUnitsHom K T M`. -/
instance instInv : Inv (EquivariantLocalUnitsHom K T M) where
  inv φ :=
    { toLocalHom := fun w hw ↦ (φ.toLocalHom w hw)⁻¹
      isOpen_ker := fun w hw ↦ Subgroup.isOpen_mono (H₁ := (φ.toLocalHom w hw).ker)
        (fun u hu ↦ by
          rw [MonoidHom.mem_ker] at hu ⊢
          rw [MonoidHom.inv_apply, hu, inv_one])
        (φ.isOpen_ker w hw)
      map_smul := fun σ _ _ hw hw' h u ↦ by
        rw [MonoidHom.inv_apply, MonoidHom.inv_apply, φ.map_smul σ hw hw' h u, smul_inv'] }

/-- Local component of `(1 : EquivariantLocalUnitsHom K T M)`. -/
@[simp, grind =]
theorem toLocalHom_one (w : HeightOneSpectrum (𝓞 K))
    (hw : w ∈ primesAbove (𝓞 ℚ) (𝓞 K) (T : Set (HeightOneSpectrum (𝓞 ℚ)))) :
    (1 : EquivariantLocalUnitsHom K T M).toLocalHom w hw = 1 := (rfl)

/-- Local component of `φ₁ * φ₂` in `EquivariantLocalUnitsHom K T M`. -/
@[simp, grind =]
theorem toLocalHom_mul (φ₁ φ₂ : EquivariantLocalUnitsHom K T M)
    (w : HeightOneSpectrum (𝓞 K))
    (hw : w ∈ primesAbove (𝓞 ℚ) (𝓞 K) (T : Set (HeightOneSpectrum (𝓞 ℚ)))) :
    (φ₁ * φ₂).toLocalHom w hw = φ₁.toLocalHom w hw * φ₂.toLocalHom w hw := (rfl)

/-- Local component of `φ⁻¹` in `EquivariantLocalUnitsHom K T M`. -/
@[simp, grind =]
theorem toLocalHom_inv (φ : EquivariantLocalUnitsHom K T M) (w : HeightOneSpectrum (𝓞 K))
    (hw : w ∈ primesAbove (𝓞 ℚ) (𝓞 K) (T : Set (HeightOneSpectrum (𝓞 ℚ)))) :
    φ⁻¹.toLocalHom w hw = (φ.toLocalHom w hw)⁻¹ := (rfl)

/-- Pointwise `CommGroup` structure on `EquivariantLocalUnitsHom K T M`. -/
instance instCommGroup : CommGroup (EquivariantLocalUnitsHom K T M) where
  mul_assoc _ _ _ := ext fun _ _ _ ↦ mul_assoc _ _ _
  one_mul _ := ext fun _ _ _ ↦ one_mul _
  mul_one _ := ext fun _ _ _ ↦ mul_one _
  inv_mul_cancel _ := ext fun _ _ _ ↦ inv_mul_cancel _
  mul_comm _ _ := ext fun _ _ _ ↦ mul_comm _ _

private def toSUnitTerm {S : Finset (HeightOneSpectrum (𝓞 ℚ))} (hST : Disjoint S T)
    (φ : EquivariantLocalUnitsHom K T M)
    (w : primesAbove (𝓞 ℚ) (𝓞 K) (T : Set (HeightOneSpectrum (𝓞 ℚ)))) :
    (primesAbove (𝓞 ℚ) (𝓞 K) (S : Set (HeightOneSpectrum (𝓞 ℚ)))).unit K →* M :=
  (φ.toLocalHom w.val w.property).comp
    (sUnitToLocalUnits
      (Finset.disjoint_right.mp hST ((mem_primesAbove_iff (𝓞 ℚ) (𝓞 K) _ _).mp w.property)))

/-- Restriction of `φ : EquivariantLocalUnitsHom K T M` to the `S`-units of `K` when
`Disjoint S T`, given by the product over all primes `w` above `T`. -/
def toSUnitHom {S : Finset (HeightOneSpectrum (𝓞 ℚ))} (hST : Disjoint S T)
    (φ : EquivariantLocalUnitsHom K T M) :
    (primesAbove (𝓞 ℚ) (𝓞 K) (S : Set (HeightOneSpectrum (𝓞 ℚ)))).unit K →* M where
  toFun a := ∏ᶠ w, toSUnitTerm hST φ w a
  map_one' := finprod_eq_one_of_forall_eq_one fun w ↦ map_one (toSUnitTerm hST φ w)
  map_mul' a b := by
    have _ : Finite (primesAbove (𝓞 ℚ) (𝓞 K) (T : Set (HeightOneSpectrum (𝓞 ℚ)))) :=
      (primesAbove_finite (𝓞 ℚ) (𝓞 K) T.finite_toSet).to_subtype
    rw [← finprod_mul_distrib (Set.toFinite _) (Set.toFinite _)]
    exact finprod_congr fun w ↦ map_mul (toSUnitTerm hST φ w) a b

/-- Unfolded formula for `toSUnitHom`. -/
theorem toSUnitHom_def {S : Finset (HeightOneSpectrum (𝓞 ℚ))} (hST : Disjoint S T)
    (φ : EquivariantLocalUnitsHom K T M)
    (a : (primesAbove (𝓞 ℚ) (𝓞 K) (S : Set (HeightOneSpectrum (𝓞 ℚ)))).unit K) :
    φ.toSUnitHom hST a =
      ∏ᶠ w : primesAbove (𝓞 ℚ) (𝓞 K) (T : Set (HeightOneSpectrum (𝓞 ℚ))),
        φ.toLocalHom w.val w.property (sUnitToLocalUnits
          (Finset.disjoint_right.mp hST
            ((mem_primesAbove_iff (𝓞 ℚ) (𝓞 K) _ _).mp w.property)) a) := (rfl)

/-- Evaluation of `toSUnitHom` on an `S`-unit `a`. -/
@[simp, grind =]
theorem toSUnitHom_apply {S : Finset (HeightOneSpectrum (𝓞 ℚ))} (hST : Disjoint S T)
    (φ : EquivariantLocalUnitsHom K T M)
    (a : (primesAbove (𝓞 ℚ) (𝓞 K) (S : Set (HeightOneSpectrum (𝓞 ℚ)))).unit K) :
    φ.toSUnitHom hST a =
      ∏ᶠ w : primesAbove (𝓞 ℚ) (𝓞 K) (T : Set (HeightOneSpectrum (𝓞 ℚ))),
        φ.toLocalHom w.val w.property (sUnitToLocalUnits
          (Finset.disjoint_right.mp hST
            ((mem_primesAbove_iff (𝓞 ℚ) (𝓞 K) _ _).mp w.property)) a) := (rfl)

/-- `toSUnitHom` respects pointwise multiplication. -/
@[simp]
theorem toSUnitHom_mul {S : Finset (HeightOneSpectrum (𝓞 ℚ))} (hST : Disjoint S T)
    (φ₁ φ₂ : EquivariantLocalUnitsHom K T M) :
    (φ₁ * φ₂).toSUnitHom hST = φ₁.toSUnitHom hST * φ₂.toSUnitHom hST := by
  have _ : Finite (primesAbove (𝓞 ℚ) (𝓞 K) (T : Set (HeightOneSpectrum (𝓞 ℚ)))) :=
    (primesAbove_finite (𝓞 ℚ) (𝓞 K) T.finite_toSet).to_subtype
  ext a
  change (∏ᶠ w, toSUnitTerm hST (φ₁ * φ₂) w a) =
    (∏ᶠ w, toSUnitTerm hST φ₁ w a) * ∏ᶠ w, toSUnitTerm hST φ₂ w a
  rw [← finprod_mul_distrib (Set.toFinite _) (Set.toFinite _)]
  exact finprod_congr fun _ ↦ rfl

/-- `toSUnitHom` respects pointwise inversion. -/
@[simp]
theorem toSUnitHom_inv {S : Finset (HeightOneSpectrum (𝓞 ℚ))} (hST : Disjoint S T)
    (φ : EquivariantLocalUnitsHom K T M) :
    φ⁻¹.toSUnitHom hST = (φ.toSUnitHom hST)⁻¹ := by
  ext a
  apply mul_left_cancel (a := φ.toSUnitHom hST a)
  rw [← MonoidHom.mul_apply, ← toSUnitHom_mul, mul_inv_cancel,
    ← MonoidHom.mul_apply, mul_inv_cancel, MonoidHom.one_apply]
  exact finprod_eq_one_of_forall_eq_one fun _ ↦ rfl

private theorem exists_galois_smul_eq_of_mem_primesAbove_singleton [IsGalois ℚ K]
    {v : HeightOneSpectrum (𝓞 ℚ)} (w₀ : HeightOneSpectrum (𝓞 K))
    (hw₀ : w₀.under (𝓞 ℚ) = v) {w : HeightOneSpectrum (𝓞 K)}
    (hw : w ∈ primesAbove (𝓞 ℚ) (𝓞 K)
      (({v} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ)))) :
    ∃ τ : K ≃ₐ[ℚ] K, w.asIdeal = τ • w₀.asIdeal := by
  have _ : w₀.asIdeal.LiesOver v.asIdeal := under_eq_iff_liesOver.mp hw₀
  have hv : w.under (𝓞 ℚ) = v := by simpa [mem_primesAbove_iff] using hw
  have _ : w.asIdeal.LiesOver v.asIdeal := under_eq_iff_liesOver.mp hv
  obtain ⟨τ, hτ⟩ :=
    Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal w₀.asIdeal w.asIdeal (K ≃ₐ[ℚ] K)
  exact ⟨τ, hτ.symm⟩

/-- Underlying local homomorphism of `coindOfStabilizer` at a prime `w` above `v`. -/
def coindOfStabilizerToLocalHom [IsGalois ℚ K] {v : HeightOneSpectrum (𝓞 ℚ)}
    (w₀ : HeightOneSpectrum (𝓞 K)) (hw₀ : w₀.under (𝓞 ℚ) = v)
    (φ₀ : (w₀.adicCompletionIntegers K)ˣ →* M)
    (w : HeightOneSpectrum (𝓞 K))
    (hw : w ∈ primesAbove (𝓞 ℚ) (𝓞 K)
      (({v} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ)))) :
    (w.adicCompletionIntegers K)ˣ →* M :=
  let h := exists_galois_smul_eq_of_mem_primesAbove_singleton w₀ hw₀ hw
  let τ := h.choose
  let hτ : w₀.asIdeal = τ⁻¹ • w.asIdeal := by rw [h.choose_spec, inv_smul_smul]
  (MulDistribMulAction.toMonoidHom M τ).comp
    (φ₀.comp (adicCompletionIntegersUnitsCongr τ⁻¹ hτ).toMonoidHom)

private theorem coindOfStabilizerToLocalHom_apply_congr [IsGalois ℚ K]
    {v : HeightOneSpectrum (𝓞 ℚ)} (w₀ : HeightOneSpectrum (𝓞 K))
    (hw₀ : w₀.under (𝓞 ℚ) = v)
    (φ₀ : (w₀.adicCompletionIntegers K)ˣ →* M)
    (hstab : ∀ (d : MulAction.stabilizer (K ≃ₐ[ℚ] K) w₀.asIdeal)
      (u : (w₀.adicCompletionIntegers K)ˣ),
      φ₀ (adicCompletionIntegersUnitsCongr (d : K ≃ₐ[ℚ] K)
        (MulAction.mem_stabilizer_iff.mp d.property).symm u) = (d : K ≃ₐ[ℚ] K) • φ₀ u)
    {w : HeightOneSpectrum (𝓞 K)}
    (hw : w ∈ primesAbove (𝓞 ℚ) (𝓞 K)
      (({v} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ))))
    (τ : K ≃ₐ[ℚ] K) (hτ : w.asIdeal = τ • w₀.asIdeal)
    (u : (w₀.adicCompletionIntegers K)ˣ) :
    coindOfStabilizerToLocalHom w₀ hw₀ φ₀ w hw (adicCompletionIntegersUnitsCongr τ hτ u) =
      τ • φ₀ u := by
  let h := exists_galois_smul_eq_of_mem_primesAbove_singleton w₀ hw₀ hw
  set τ₁ := h.choose
  have hτ₁ : w.asIdeal = τ₁ • w₀.asIdeal := h.choose_spec
  have hτ₁_inv : w₀.asIdeal = τ₁⁻¹ • w.asIdeal := by rw [hτ₁, inv_smul_smul]
  have hd_mem : τ₁⁻¹ * τ ∈ MulAction.stabilizer (K ≃ₐ[ℚ] K) w₀.asIdeal := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, ← hτ, ← hτ₁_inv]
  change τ₁ • φ₀ ((adicCompletionIntegersUnitsCongr τ hτ).trans
    (adicCompletionIntegersUnitsCongr τ₁⁻¹ hτ₁_inv) u) = τ • φ₀ u
  rw [adicCompletionIntegersUnitsCongr_trans]
  have hst := hstab ⟨τ₁⁻¹ * τ, hd_mem⟩ u
  change φ₀ (adicCompletionIntegersUnitsCongr (τ₁⁻¹ * τ) _ u) =
    (τ₁⁻¹ * τ) • φ₀ u at hst
  rw [hst, mul_smul, smul_inv_smul]

private theorem isOpen_ker_coindOfStabilizerToLocalHom [IsGalois ℚ K]
    {v : HeightOneSpectrum (𝓞 ℚ)} (w₀ : HeightOneSpectrum (𝓞 K))
    (hw₀ : w₀.under (𝓞 ℚ) = v)
    (φ₀ : (w₀.adicCompletionIntegers K)ˣ →* M)
    (hopen₀ : IsOpen (φ₀.ker : Set (w₀.adicCompletionIntegers K)ˣ))
    (w : HeightOneSpectrum (𝓞 K))
    (hw : w ∈ primesAbove (𝓞 ℚ) (𝓞 K)
      (({v} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ)))) :
    IsOpen ((coindOfStabilizerToLocalHom w₀ hw₀ φ₀ w hw).ker :
      Set (w.adicCompletionIntegers K)ˣ) := by
  let h := exists_galois_smul_eq_of_mem_primesAbove_singleton w₀ hw₀ hw
  set τ := h.choose
  have hτ : w₀.asIdeal = τ⁻¹ • w.asIdeal := by rw [h.choose_spec, inv_smul_smul]
  have hcont : Continuous (adicCompletionIntegersUnitsCongr τ⁻¹ hτ :
      (w.adicCompletionIntegers K)ˣ → (w₀.adicCompletionIntegers K)ˣ) :=
    continuous_adicCompletionIntegersUnitsCongr τ⁻¹ hτ
  have hker : (coindOfStabilizerToLocalHom w₀ hw₀ φ₀ w hw).ker =
      φ₀.ker.comap (adicCompletionIntegersUnitsCongr τ⁻¹ hτ).toMonoidHom := by
    ext u
    rw [MonoidHom.mem_ker, Subgroup.mem_comap, MonoidHom.mem_ker]
    change τ • φ₀ (adicCompletionIntegersUnitsCongr τ⁻¹ hτ u) = 1 ↔
      φ₀ (adicCompletionIntegersUnitsCongr τ⁻¹ hτ u) = 1
    constructor
    · intro h1
      have h2 := congrArg (τ⁻¹ • ·) h1
      rwa [inv_smul_smul, smul_one] at h2
    · intro h1
      rw [h1, smul_one]
  rw [hker, Subgroup.coe_comap]
  exact hopen₀.preimage hcont

private theorem map_smul_coindOfStabilizerToLocalHom [IsGalois ℚ K]
    {v : HeightOneSpectrum (𝓞 ℚ)} (w₀ : HeightOneSpectrum (𝓞 K))
    (hw₀ : w₀.under (𝓞 ℚ) = v)
    (φ₀ : (w₀.adicCompletionIntegers K)ˣ →* M)
    (hstab : ∀ (d : MulAction.stabilizer (K ≃ₐ[ℚ] K) w₀.asIdeal)
      (u : (w₀.adicCompletionIntegers K)ˣ),
      φ₀ (adicCompletionIntegersUnitsCongr (d : K ≃ₐ[ℚ] K)
        (MulAction.mem_stabilizer_iff.mp d.property).symm u) = (d : K ≃ₐ[ℚ] K) • φ₀ u)
    (σ : K ≃ₐ[ℚ] K) {w w' : HeightOneSpectrum (𝓞 K)}
    (hw : w ∈ primesAbove (𝓞 ℚ) (𝓞 K)
      (({v} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ))))
    (hw' : w' ∈ primesAbove (𝓞 ℚ) (𝓞 K)
      (({v} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ))))
    (h : w'.asIdeal = σ • w.asIdeal) (u : (w.adicCompletionIntegers K)ˣ) :
    coindOfStabilizerToLocalHom w₀ hw₀ φ₀ w' hw' (adicCompletionIntegersUnitsCongr σ h u) =
      σ • coindOfStabilizerToLocalHom w₀ hw₀ φ₀ w hw u := by
  obtain ⟨τ, hτ⟩ := exists_galois_smul_eq_of_mem_primesAbove_singleton w₀ hw₀ hw
  obtain ⟨u₀, rfl⟩ := (adicCompletionIntegersUnitsCongr τ hτ).surjective u
  have hcomp :
      adicCompletionIntegersUnitsCongr σ h (adicCompletionIntegersUnitsCongr τ hτ u₀) =
        adicCompletionIntegersUnitsCongr (σ * τ) (by rw [h, hτ, mul_smul]) u₀ := by
    rw [← adicCompletionIntegersUnitsCongr_trans]; rfl
  rw [hcomp, coindOfStabilizerToLocalHom_apply_congr w₀ hw₀ φ₀ hstab hw' (σ * τ) _ u₀,
    coindOfStabilizerToLocalHom_apply_congr w₀ hw₀ φ₀ hstab hw τ hτ u₀, mul_smul]

/-- Coinduce a decomposition-group-equivariant open-kernel local integral-unit homomorphism at a
single prime `w₀` of `K` above `v` to a `Gal(K/ℚ)`-equivariant family above `{v}`. -/
def coindOfStabilizer [IsGalois ℚ K] {v : HeightOneSpectrum (𝓞 ℚ)}
    (w₀ : HeightOneSpectrum (𝓞 K)) (hw₀ : w₀.under (𝓞 ℚ) = v)
    (φ₀ : (w₀.adicCompletionIntegers K)ˣ →* M)
    (hopen₀ : IsOpen (φ₀.ker : Set (w₀.adicCompletionIntegers K)ˣ))
    (hstab : ∀ (d : MulAction.stabilizer (K ≃ₐ[ℚ] K) w₀.asIdeal)
      (u : (w₀.adicCompletionIntegers K)ˣ),
      φ₀ (adicCompletionIntegersUnitsCongr (d : K ≃ₐ[ℚ] K)
        (MulAction.mem_stabilizer_iff.mp d.property).symm u) = (d : K ≃ₐ[ℚ] K) • φ₀ u) :
    EquivariantLocalUnitsHom K {v} M where
  toLocalHom := coindOfStabilizerToLocalHom w₀ hw₀ φ₀
  isOpen_ker := isOpen_ker_coindOfStabilizerToLocalHom w₀ hw₀ φ₀ hopen₀
  map_smul := map_smul_coindOfStabilizerToLocalHom w₀ hw₀ φ₀ hstab

/-- Evaluating `coindOfStabilizer` at the base prime `w₀` recovers `φ₀`. -/
@[simp, grind =]
theorem coindOfStabilizer_apply_self [IsGalois ℚ K] {v : HeightOneSpectrum (𝓞 ℚ)}
    (w₀ : HeightOneSpectrum (𝓞 K)) (hw₀ : w₀.under (𝓞 ℚ) = v)
    (φ₀ : (w₀.adicCompletionIntegers K)ˣ →* M)
    (hopen₀ : IsOpen (φ₀.ker : Set (w₀.adicCompletionIntegers K)ˣ))
    (hstab : ∀ (d : MulAction.stabilizer (K ≃ₐ[ℚ] K) w₀.asIdeal)
      (u : (w₀.adicCompletionIntegers K)ˣ),
      φ₀ (adicCompletionIntegersUnitsCongr (d : K ≃ₐ[ℚ] K)
        (MulAction.mem_stabilizer_iff.mp d.property).symm u) = (d : K ≃ₐ[ℚ] K) • φ₀ u)
    (hw₀_mem : w₀ ∈ primesAbove (𝓞 ℚ) (𝓞 K)
      (({v} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ))))
    (u : (w₀.adicCompletionIntegers K)ˣ) :
    (coindOfStabilizer w₀ hw₀ φ₀ hopen₀ hstab).toLocalHom w₀ hw₀_mem u = φ₀ u := by
  have h1 : u = adicCompletionIntegersUnitsCongr (1 : K ≃ₐ[ℚ] K) (by simp) u := by simp
  conv_lhs => rw [h1]
  change coindOfStabilizerToLocalHom w₀ hw₀ φ₀ w₀ hw₀_mem
    (adicCompletionIntegersUnitsCongr (1 : K ≃ₐ[ℚ] K) (by simp) u) = φ₀ u
  rw [coindOfStabilizerToLocalHom_apply_congr w₀ hw₀ φ₀ hstab hw₀_mem 1 (by simp) u,
    one_smul]

end EquivariantLocalUnitsHom

section LocalUnitsDescent

variable {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]

private theorem exists_unitFiltration_le_map_open_subgroup
    (w : HeightOneSpectrum (𝓞 K)) (H : Subgroup (w.adicCompletionIntegers K)ˣ)
    (hH : IsOpen (H : Set (w.adicCompletionIntegers K)ˣ)) :
    ∃ n : ℕ, 0 < n ∧ TauCeti.unitFiltration (w.adicCompletion K) n ≤
      H.map (adicCompletionIntegersUnitToUnit w) := by
  obtain ⟨W₁, hW₁, W₂, hW₂, hW⟩ := Units.mem_nhds_iff.mp (hH.mem_nhds H.one_mem)
  rw [nhds_induced] at hW₁ hW₂
  obtain ⟨U₁, hU₁, hU₁_sub⟩ := Filter.mem_comap.mp hW₁
  obtain ⟨U₂, hU₂, hU₂_sub⟩ := Filter.mem_comap.mp hW₂
  have hU : U₁ ∩ U₂ ∈ nhds (1 : w.adicCompletion K) := Filter.inter_mem hU₁ hU₂
  let emb : (w.adicCompletion K)ˣ → w.adicCompletion K × w.adicCompletion K :=
    fun x ↦ ((x : w.adicCompletion K), ((x⁻¹ : (w.adicCompletion K)ˣ) : w.adicCompletion K))
  have hemb_cont : Continuous emb :=
    Units.continuous_val.prodMk Units.continuous_coe_inv
  have hpre : emb ⁻¹' ((U₁ ∩ U₂) ×ˢ (U₁ ∩ U₂)) ∈
      nhds (1 : (w.adicCompletion K)ˣ) :=
    hemb_cont.continuousAt.preimage_mem_nhds <| by
      have hemb1 : emb 1 = ((1 : w.adicCompletion K), (1 : w.adicCompletion K)) := by
        simp [emb]
      rw [hemb1]; exact prod_mem_nhds hU hU
  obtain ⟨n₀, -, hn₀⟩ := TauCeti.hasBasis_nhds_one_unitFiltration.mem_iff.mp hpre
  refine ⟨n₀ + 1, Nat.succ_pos n₀, fun x hx ↦ ?_⟩
  have hx0 : x ∈ TauCeti.unitFiltration (w.adicCompletion K) n₀ :=
    TauCeti.unitFiltration_antitone (Nat.le_succ n₀) hx
  have hx_val : Valued.v (x : w.adicCompletion K) = 1 :=
    (HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff w).mp hx0 |>.1
  let u := unitOfValuedEqOne x hx_val
  obtain ⟨hxU, hxinvU⟩ := hn₀ hx0
  exact ⟨u, hW u (hU₁_sub hxU.1) (hU₂_sub hxinvU.2),
    adicCompletionIntegersUnitToUnit_unitOfValuedEqOne x hx_val⟩

omit [FiniteDimensional ℚ K] in
private theorem under_eq_of_asIdeal_eq_smul
    (σ : K ≃ₐ[ℚ] K) {w w' : HeightOneSpectrum (𝓞 K)} (h : w'.asIdeal = σ • w.asIdeal) :
    w'.under (𝓞 ℚ) = w.under (𝓞 ℚ) := by
  apply HeightOneSpectrum.ext
  rw [under_asIdeal, under_asIdeal, h, Ideal.under_def, Ideal.under_def]
  ext q
  rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have hq : σ⁻¹ • algebraMap (𝓞 ℚ) (𝓞 K) q = algebraMap (𝓞 ℚ) (𝓞 K) q :=
    NumberField.RingOfIntegers.ext (σ⁻¹.commutes _)
  rw [hq]

private theorem ideleFiniteCoord_smul_eq_adicCompletionCongr
    (σ : K ≃ₐ[ℚ] K) {w w' : HeightOneSpectrum (𝓞 K)} (h : w.asIdeal = σ • w'.asIdeal)
    (x : IdeleGroup (𝓞 K) K) :
    ((w.ideleFiniteCoord (σ • x) : (w.adicCompletion K)ˣ) : w.adicCompletion K) =
      adicCompletionCongr w' w σ.toRingEquiv (valuation_apply_eq_of_asIdeal_eq_smul σ h)
        ((w'.ideleFiniteCoord x : (w'.adicCompletion K)ˣ) : w'.adicCompletion K) := by
  rw [HeightOneSpectrum.coe_ideleFiniteCoord, coe_idele_smul,
    adeleGaloisAction_apply, adeleEquiv_snd,
    finiteAdeleEquiv_apply_eq_adicCompletionCongr σ.toRingEquiv
      (valuation_apply_eq_of_asIdeal_eq_smul σ h),
    HeightOneSpectrum.coe_ideleFiniteCoord]

private def primesAbovePerm
    (T : Finset (HeightOneSpectrum (𝓞 ℚ))) (σ : K ≃ₐ[ℚ] K) :
    primesAbove (𝓞 ℚ) (𝓞 K) (T : Set (HeightOneSpectrum (𝓞 ℚ))) ≃
      primesAbove (𝓞 ℚ) (𝓞 K) (T : Set (HeightOneSpectrum (𝓞 ℚ))) := by
  let T_set : Set (HeightOneSpectrum (𝓞 ℚ)) := (T : Set (HeightOneSpectrum (𝓞 ℚ)))
  let perm (τ : K ≃ₐ[ℚ] K) (w : primesAbove (𝓞 ℚ) (𝓞 K) T_set) :
      primesAbove (𝓞 ℚ) (𝓞 K) T_set :=
    let v := w.val.under (𝓞 ℚ)
    let w₀ : {u : HeightOneSpectrum (𝓞 K) // u.asIdeal.LiesOver v.asIdeal} :=
      ⟨w.val, inferInstance⟩
    let w' := (liesOverEquivPrimesOver (𝓞 K) v).symm
      (τ • liesOverEquivPrimesOver (𝓞 K) v w₀)
    ⟨w'.val, by
      rw [mem_primesAbove_iff, under_eq_iff_liesOver.mpr w'.property]
      exact (mem_primesAbove_iff (𝓞 ℚ) (𝓞 K) T_set w.val).mp w.property⟩
  have hperm_ideal (τ : K ≃ₐ[ℚ] K) (w : primesAbove (𝓞 ℚ) (𝓞 K) T_set) :
      (perm τ w).val.asIdeal = τ • w.val.asIdeal := by
    simp [perm, liesOverEquivPrimesOver_symm_apply, coe_smul_primesOver_ringOfIntegers,
      liesOverEquivPrimesOver_apply]
  exact
    { toFun := perm σ⁻¹
      invFun := perm σ
      left_inv := fun w ↦ Subtype.ext <| HeightOneSpectrum.ext <| by
        rw [hperm_ideal, hperm_ideal, smul_inv_smul]
      right_inv := fun w ↦ Subtype.ext <| HeightOneSpectrum.ext <| by
        rw [hperm_ideal, hperm_ideal, inv_smul_smul] }

private theorem primesAbovePerm_asIdeal
    (T : Finset (HeightOneSpectrum (𝓞 ℚ))) (σ : K ≃ₐ[ℚ] K)
    (w : primesAbove (𝓞 ℚ) (𝓞 K) (T : Set (HeightOneSpectrum (𝓞 ℚ)))) :
    w.val.asIdeal = σ • (primesAbovePerm T σ w).val.asIdeal := by
  simp [primesAbovePerm, liesOverEquivPrimesOver_symm_apply,
    coe_smul_primesOver_ringOfIntegers, liesOverEquivPrimesOver_apply, smul_inv_smul]

private def sIdelesUnitAt
    {S T : Finset (HeightOneSpectrum (𝓞 ℚ))} (hST : Disjoint S T)
    (x : sIdeles K (S : Set (HeightOneSpectrum (𝓞 ℚ))))
    (w : primesAbove (𝓞 ℚ) (𝓞 K) (T : Set (HeightOneSpectrum (𝓞 ℚ)))) :
    (w.val.adicCompletionIntegers K)ˣ :=
  unitOfValuedEqOne (w.val.ideleFiniteCoord x.val)
    (mem_sIdeles_iff.mp x.property w.val
      (Finset.disjoint_right.mp hST ((mem_primesAbove_iff (𝓞 ℚ) (𝓞 K) _ _).mp w.property)))

private theorem coe_sIdelesUnitAt
    {S T : Finset (HeightOneSpectrum (𝓞 ℚ))} (hST : Disjoint S T)
    (x : sIdeles K (S : Set (HeightOneSpectrum (𝓞 ℚ))))
    (w : primesAbove (𝓞 ℚ) (𝓞 K) (T : Set (HeightOneSpectrum (𝓞 ℚ)))) :
    ((sIdelesUnitAt hST x w : w.val.adicCompletionIntegers K) : w.val.adicCompletion K) =
      (w.val.ideleFiniteCoord x.val : w.val.adicCompletion K) := (rfl)

section SIdelesHom

variable {M : Type} [CommGroup M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
  {S T : Finset (HeightOneSpectrum (𝓞 ℚ))} (hST : Disjoint S T)

private def sIdelesLocalUnitsTerm (φ : EquivariantLocalUnitsHom K T M)
    (w : primesAbove (𝓞 ℚ) (𝓞 K) (T : Set (HeightOneSpectrum (𝓞 ℚ)))) :
    sIdeles K (S : Set (HeightOneSpectrum (𝓞 ℚ))) →* M where
  toFun x := φ.toLocalHom w.val w.property (sIdelesUnitAt hST x w)
  map_one' := by
    have h1 : sIdelesUnitAt hST 1 w = 1 :=
      Units.ext (Subtype.ext (by simp [coe_sIdelesUnitAt]))
    rw [h1, map_one]
  map_mul' x y := by
    have hm : sIdelesUnitAt hST (x * y) w =
        sIdelesUnitAt hST x w * sIdelesUnitAt hST y w :=
      Units.ext (Subtype.ext (by simp [coe_sIdelesUnitAt]))
    rw [hm, map_mul]

private def sIdelesLocalUnitsHom (φ : EquivariantLocalUnitsHom K T M) :
    sIdeles K (S : Set (HeightOneSpectrum (𝓞 ℚ))) →* M where
  toFun x := ∏ᶠ w, sIdelesLocalUnitsTerm hST φ w x
  map_one' := finprod_eq_one_of_forall_eq_one fun w ↦ map_one (sIdelesLocalUnitsTerm hST φ w)
  map_mul' x y := by
    have _ : Finite (primesAbove (𝓞 ℚ) (𝓞 K) (T : Set (HeightOneSpectrum (𝓞 ℚ)))) :=
      (primesAbove_finite (𝓞 ℚ) (𝓞 K) T.finite_toSet).to_subtype
    rw [← finprod_mul_distrib (Set.toFinite _) (Set.toFinite _)]
    exact finprod_congr fun w ↦ map_mul (sIdelesLocalUnitsTerm hST φ w) x y

private theorem sIdelesLocalUnitsHom_apply (φ : EquivariantLocalUnitsHom K T M)
    (x : sIdeles K (S : Set (HeightOneSpectrum (𝓞 ℚ)))) :
    sIdelesLocalUnitsHom hST φ x = ∏ᶠ w, sIdelesLocalUnitsTerm hST φ w x := (rfl)

private theorem sIdelesUnitAt_smul (σ : K ≃ₐ[ℚ] K) (x : IdeleGroup (𝓞 K) K)
    (hx : x ∈ sIdeles K (S : Set (HeightOneSpectrum (𝓞 ℚ))))
    (w : primesAbove (𝓞 ℚ) (𝓞 K) (T : Set (HeightOneSpectrum (𝓞 ℚ)))) :
    sIdelesUnitAt hST ⟨σ • x, smul_mem_sIdeles σ hx⟩ w =
      adicCompletionIntegersUnitsCongr σ (primesAbovePerm_asIdeal T σ w)
        (sIdelesUnitAt hST ⟨x, hx⟩ (primesAbovePerm T σ w)) := by
  let w' := primesAbovePerm T σ w
  have hw' : w.val.asIdeal = σ • w'.val.asIdeal := primesAbovePerm_asIdeal T σ w
  have h1 : ((sIdelesUnitAt hST ⟨σ • x, smul_mem_sIdeles σ hx⟩ w :
      w.val.adicCompletionIntegers K) : w.val.adicCompletion K) =
      (w.val.ideleFiniteCoord (σ • x) : w.val.adicCompletion K) :=
    coe_sIdelesUnitAt hST ⟨σ • x, smul_mem_sIdeles σ hx⟩ w
  have h2 : ((adicCompletionIntegersUnitsCongr σ hw'
      (sIdelesUnitAt hST ⟨x, hx⟩ w') : w.val.adicCompletionIntegers K) : w.val.adicCompletion K) =
      adicCompletionCongr w'.val w.val σ.toRingEquiv (valuation_apply_eq_of_asIdeal_eq_smul σ hw')
        ((sIdelesUnitAt hST ⟨x, hx⟩ w' : w'.val.adicCompletionIntegers K) :
          w'.val.adicCompletion K) :=
    coe_adicCompletionIntegersUnitsCongr σ hw' (sIdelesUnitAt hST ⟨x, hx⟩ w')
  have h3 : ((sIdelesUnitAt hST ⟨x, hx⟩ w' : w'.val.adicCompletionIntegers K) :
      w'.val.adicCompletion K) = (w'.val.ideleFiniteCoord x : w'.val.adicCompletion K) :=
    coe_sIdelesUnitAt hST ⟨x, hx⟩ w'
  have h4 := ideleFiniteCoord_smul_eq_adicCompletionCongr σ hw' x
  refine Units.ext (Subtype.ext ?_)
  exact h1.trans (h4.trans ((congrArg (adicCompletionCongr w'.val w.val σ.toRingEquiv
    (valuation_apply_eq_of_asIdeal_eq_smul σ hw')) h3.symm).trans h2.symm))

private theorem sIdelesLocalUnitsTerm_smul
    (φ : EquivariantLocalUnitsHom K T M) (σ : K ≃ₐ[ℚ] K)
    (x : IdeleGroup (𝓞 K) K) (hx : x ∈ sIdeles K (S : Set (HeightOneSpectrum (𝓞 ℚ))))
    (w : primesAbove (𝓞 ℚ) (𝓞 K) (T : Set (HeightOneSpectrum (𝓞 ℚ)))) :
    sIdelesLocalUnitsTerm hST φ w ⟨σ • x, smul_mem_sIdeles σ hx⟩ =
      σ • sIdelesLocalUnitsTerm hST φ (primesAbovePerm T σ w) ⟨x, hx⟩ := by
  have hu := sIdelesUnitAt_smul hST σ x hx w
  exact (congrArg (φ.toLocalHom w.val w.property) hu).trans
    (φ.map_smul σ (primesAbovePerm T σ w).property w.property (primesAbovePerm_asIdeal T σ w)
      (sIdelesUnitAt hST ⟨x, hx⟩ (primesAbovePerm T σ w)))

private theorem sIdelesLocalUnitsHom_smul
    (φ : EquivariantLocalUnitsHom K T M) (σ : K ≃ₐ[ℚ] K)
    (x : IdeleGroup (𝓞 K) K) (hx : x ∈ sIdeles K (S : Set (HeightOneSpectrum (𝓞 ℚ)))) :
    sIdelesLocalUnitsHom hST φ ⟨σ • x, smul_mem_sIdeles σ hx⟩ =
      σ • sIdelesLocalUnitsHom hST φ ⟨x, hx⟩ := by
  have _ : Finite (primesAbove (𝓞 ℚ) (𝓞 K) (T : Set (HeightOneSpectrum (𝓞 ℚ)))) :=
    (primesAbove_finite (𝓞 ℚ) (𝓞 K) T.finite_toSet).to_subtype
  let f : primesAbove (𝓞 ℚ) (𝓞 K) (T : Set (HeightOneSpectrum (𝓞 ℚ))) → M :=
    fun w ↦ σ • sIdelesLocalUnitsTerm hST φ w ⟨x, hx⟩
  have h1 : sIdelesLocalUnitsHom hST φ ⟨σ • x, smul_mem_sIdeles σ hx⟩ =
      ∏ᶠ w, f (primesAbovePerm T σ w) :=
    finprod_congr (sIdelesLocalUnitsTerm_smul hST φ σ x hx)
  have h2 : (∏ᶠ w, f (primesAbovePerm T σ w)) = ∏ᶠ w, f w :=
    finprod_comp_equiv (primesAbovePerm T σ) (f := f)
  have h3 : σ • sIdelesLocalUnitsHom hST φ ⟨x, hx⟩ =
      (MulDistribMulAction.toMonoidHom M σ)
        (∏ᶠ w, sIdelesLocalUnitsTerm hST φ w ⟨x, hx⟩) := rfl
  rw [h1, h2, h3, map_finprod _ (Set.toFinite _)]
  rfl

private theorem isOpen_ker_of_sIdelesLocalUnitsHom (φ : EquivariantLocalUnitsHom K T M)
    (f : IdeleClassGroup (𝓞 K) K →* M)
    (hf_mk : ∀ (x : IdeleGroup (𝓞 K) K)
      (hx : x ∈ sIdeles K (S : Set (HeightOneSpectrum (𝓞 ℚ)))),
      f (x : IdeleClassGroup (𝓞 K) K) = sIdelesLocalUnitsHom hST φ ⟨x, hx⟩) :
    IsOpen (f.ker : Set (IdeleClassGroup (𝓞 K) K)) := by
  set T_set : Set (HeightOneSpectrum (𝓞 ℚ)) := (T : Set (HeightOneSpectrum (𝓞 ℚ)))
  have _ : Finite (primesAbove (𝓞 ℚ) (𝓞 K) T_set) :=
    (primesAbove_finite (𝓞 ℚ) (𝓞 K) T.finite_toSet).to_subtype
  let _ := Fintype.ofFinite (primesAbove (𝓞 ℚ) (𝓞 K) T_set)
  choose n _ hn_le using fun w : primesAbove (𝓞 ℚ) (𝓞 K) T_set ↦
    exists_unitFiltration_le_map_open_subgroup w.val (φ.toLocalHom w.val w.property).ker
      (φ.isOpen_ker w.val w.property)
  let 𝔪 : Modulus K :=
    { finitePart := ∏ w : primesAbove (𝓞 ℚ) (𝓞 K) T_set, w.val.asIdeal ^ n w
      finitePart_ne_bot := by
        rw [ne_eq, ← Ideal.zero_eq_bot]
        exact Finset.prod_ne_zero_iff.mpr fun w _ ↦
          pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact w.val.ne_bot)
      infinitePart := ∅ }
  refine Subgroup.isOpen_mono (H₁ := raySubgroup 𝔪) (fun c hc ↦ ?_) (isOpen_raySubgroup 𝔪)
  obtain ⟨x, hx, rfl⟩ := mem_raySubgroup_iff.mp hc
  have hx_s : x ∈ sIdeles K (S : Set (HeightOneSpectrum (𝓞 ℚ))) :=
    mem_sIdeles_iff.mpr fun w _ ↦ ideleCongruenceSubgroup.valued_ideleFiniteCoord_eq_one hx w
  rw [MonoidHom.mem_ker, QuotientGroup.mk'_apply, hf_mk x hx_s, sIdelesLocalUnitsHom_apply]
  refine finprod_eq_one_of_forall_eq_one fun w ↦ ?_
  have hdvd : w.val.asIdeal ^ n w ∣ 𝔪.finitePart := Finset.dvd_prod_of_mem _ (Finset.mem_univ w)
  have hle_exp : n w ≤ 𝔪.exponent w.val := (𝔪.pow_dvd_finitePart_iff_le_exponent w.val).mp hdvd
  have hcoord_fil : w.val.ideleFiniteCoord x ∈
      TauCeti.unitFiltration (w.val.adicCompletion K) (n w) :=
    TauCeti.unitFiltration_antitone hle_exp
      (ideleCongruenceSubgroup.ideleFiniteCoord_mem_unitFiltration hx w.val)
  obtain ⟨u₀, hu₀_ker, hu₀_eq⟩ := hn_le w hcoord_fil
  have hu_eq : sIdelesUnitAt hST ⟨x, hx_s⟩ w = u₀ := by
    apply Units.ext; apply Subtype.ext
    rw [coe_sIdelesUnitAt, ← hu₀_eq]; rfl
  exact (congrArg (φ.toLocalHom w.val w.property) hu_eq).trans hu₀_ker

private theorem sIdelesLocalUnitsHom_eq_toSUnitHom_of_unitEmbedding
    (φ : EquivariantLocalUnitsHom K T M)
    (x : sIdeles K (S : Set (HeightOneSpectrum (𝓞 ℚ)))) (a : Kˣ)
    (ha : a ∈ (primesAbove (𝓞 ℚ) (𝓞 K) (S : Set (HeightOneSpectrum (𝓞 ℚ)))).unit K)
    (hax : IdeleGroup.unitEmbedding (𝓞 K) K a = x.val) :
    sIdelesLocalUnitsHom hST φ x = φ.toSUnitHom hST ⟨a, ha⟩ := by
  rw [sIdelesLocalUnitsHom_apply, EquivariantLocalUnitsHom.toSUnitHom_apply]
  refine finprod_congr fun w ↦ congrArg (φ.toLocalHom w.val w.property) ?_
  apply Units.ext; apply Subtype.ext
  have hw : w.val.under (𝓞 ℚ) ∉ (S : Set (HeightOneSpectrum (𝓞 ℚ))) :=
    Finset.disjoint_right.mp hST ((mem_primesAbove_iff (𝓞 ℚ) (𝓞 K) _ _).mp w.property)
  rw [coe_sIdelesUnitAt, ← hax, coe_sUnitToLocalUnits hw ⟨a, ha⟩,
    HeightOneSpectrum.ideleFiniteCoord_unitEmbedding, Units.coe_map]
  rfl

private theorem sIdelesLocalUnitsHom_ofInfiniteIdele (φ : EquivariantLocalUnitsHom K T M)
    (x : (InfiniteAdeleRing K)ˣ) :
    sIdelesLocalUnitsHom hST φ
      ⟨IdeleGroup.ofInfiniteIdele (𝓞 K) K x, ofInfiniteIdele_mem_sIdeles _ x⟩ = 1 := by
  rw [sIdelesLocalUnitsHom_apply]
  refine finprod_eq_one_of_forall_eq_one fun w ↦ ?_
  have h1 : sIdelesUnitAt hST
      ⟨IdeleGroup.ofInfiniteIdele (𝓞 K) K x, ofInfiniteIdele_mem_sIdeles _ x⟩ w = 1 := by
    apply Units.ext; apply Subtype.ext
    rw [coe_sIdelesUnitAt, HeightOneSpectrum.coe_ideleFiniteCoord,
      IdeleGroup.coe_ofInfiniteIdele]
    rfl
  exact (congrArg (φ.toLocalHom w.val w.property) h1).trans (map_one _)

private theorem sIdelesLocalUnitsHom_ofAdicCompletion_eq_one_of_not_mem
    (φ : EquivariantLocalUnitsHom K T M) (w : HeightOneSpectrum (𝓞 K))
    (hwT : w ∉ primesAbove (𝓞 ℚ) (𝓞 K) (T : Set (HeightOneSpectrum (𝓞 ℚ))))
    (u : (w.adicCompletion K)ˣ)
    (hx_s : IdeleGroup.ofAdicCompletion (𝓞 K) K w u ∈
      sIdeles K (S : Set (HeightOneSpectrum (𝓞 ℚ)))) :
    sIdelesLocalUnitsHom hST φ ⟨IdeleGroup.ofAdicCompletion (𝓞 K) K w u, hx_s⟩ = 1 := by
  rw [sIdelesLocalUnitsHom_apply]
  refine finprod_eq_one_of_forall_eq_one fun w₁ ↦ ?_
  have hne : w₁.val ≠ w := fun heq ↦ hwT (heq ▸ w₁.property)
  have h1 : sIdelesUnitAt hST ⟨IdeleGroup.ofAdicCompletion (𝓞 K) K w u, hx_s⟩ w₁ = 1 := by
    apply Units.ext; apply Subtype.ext
    rw [coe_sIdelesUnitAt,
      HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne w₁.val hne]
    rfl
  exact (congrArg (φ.toLocalHom w₁.val w₁.property) h1).trans (map_one _)

private theorem sIdelesLocalUnitsHom_ofAdicCompletion_mem (φ : EquivariantLocalUnitsHom K T M)
    (w : HeightOneSpectrum (𝓞 K))
    (hw : w ∈ primesAbove (𝓞 ℚ) (𝓞 K) (T : Set (HeightOneSpectrum (𝓞 ℚ))))
    (u : (w.adicCompletionIntegers K)ˣ)
    (hx_s : IdeleGroup.ofAdicCompletion (𝓞 K) K w (adicCompletionIntegersUnitToUnit w u) ∈
      sIdeles K (S : Set (HeightOneSpectrum (𝓞 ℚ)))) :
    sIdelesLocalUnitsHom hST φ
      ⟨IdeleGroup.ofAdicCompletion (𝓞 K) K w (adicCompletionIntegersUnitToUnit w u), hx_s⟩ =
      φ.toLocalHom w hw u := by
  rw [sIdelesLocalUnitsHom_apply, finprod_eq_single _
    (⟨w, hw⟩ : primesAbove (𝓞 ℚ) (𝓞 K) (T : Set (HeightOneSpectrum (𝓞 ℚ))))]
  · refine congrArg (φ.toLocalHom w hw) ?_
    apply Units.ext; apply Subtype.ext
    rw [coe_sIdelesUnitAt, HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_self]
    rfl
  · intro w₁ hne
    have hne' : w₁.val ≠ w := fun heq ↦ hne (Subtype.ext heq)
    have h1 : sIdelesUnitAt hST
        ⟨IdeleGroup.ofAdicCompletion (𝓞 K) K w
          (adicCompletionIntegersUnitToUnit w u), hx_s⟩ w₁ = 1 := by
      apply Units.ext; apply Subtype.ext
      rw [coe_sIdelesUnitAt,
        HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne w₁.val hne']
      rfl
    exact (congrArg (φ.toLocalHom w₁.val w₁.property) h1).trans (map_one _)

end SIdelesHom

/-- **Descending `Gal(K/ℚ)`-equivariant local tame unit maps via `S`-ideles**: if `S` generates
`ClassGroup (𝓞 K)`, `Disjoint S T`, and `φ : EquivariantLocalUnitsHom K T M` vanishes on all
`S`-units of `K` (`φ.toSUnitHom hST = 1`), then there exists `Φ : EquivariantIdeleClassHom K M`
such that `Φ` kills all infinite ideles, kills `(w.adicCompletion K)ˣ` at every `w` above `S`,
kills `(w.adicCompletionIntegers K)ˣ` at every `w` not above `S ∪ T`, and restricts to
`φ.toLocalHom w hw` on `(w.adicCompletionIntegers K)ˣ` at every `w` above `T`. -/
theorem exists_equivariantIdeleClassHom_of_localUnits
    {M : Type} [CommGroup M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    {S T : Finset (HeightOneSpectrum (𝓞 ℚ))}
    (hS : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      primesAbove (𝓞 ℚ) (𝓞 K) (S : Set (HeightOneSpectrum (𝓞 ℚ)))) = ⊤)
    (hST : Disjoint S T)
    (φ : EquivariantLocalUnitsHom K T M)
    (hSUnit : φ.toSUnitHom hST = 1) :
    ∃ Φ : EquivariantIdeleClassHom K M,
      (∀ x : (InfiniteAdeleRing K)ˣ,
        Φ.toMonoidHom (IdeleGroup.ofInfiniteIdele (𝓞 K) K x) = 1) ∧
      (∀ w ∈ primesAbove (𝓞 ℚ) (𝓞 K) (S : Set (HeightOneSpectrum (𝓞 ℚ))),
        ∀ u : (w.adicCompletion K)ˣ,
          Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w u) = 1) ∧
      (∀ w : HeightOneSpectrum (𝓞 K),
        w ∉ primesAbove (𝓞 ℚ) (𝓞 K) (S : Set (HeightOneSpectrum (𝓞 ℚ))) →
        w ∉ primesAbove (𝓞 ℚ) (𝓞 K) (T : Set (HeightOneSpectrum (𝓞 ℚ))) →
        ∀ u : (w.adicCompletionIntegers K)ˣ,
          Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w
            (adicCompletionIntegersUnitToUnit w u)) = 1) ∧
      (∀ w (hw : w ∈ primesAbove (𝓞 ℚ) (𝓞 K) (T : Set (HeightOneSpectrum (𝓞 ℚ))))
        (u : (w.adicCompletionIntegers K)ˣ),
          Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w
            (adicCompletionIntegersUnitToUnit w u)) = φ.toLocalHom w hw u) := by
  set S_set : Set (HeightOneSpectrum (𝓞 ℚ)) := (S : Set (HeightOneSpectrum (𝓞 ℚ)))
  let ψ_S : sIdeles K S_set →* M := sIdelesLocalUnitsHom hST φ
  let π_S : sIdeles K S_set →* IdeleClassGroup (𝓞 K) K :=
    (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K)).comp (sIdeles K S_set).subtype
  have hπ_surj : Function.Surjective π_S := fun c ↦ by
    obtain ⟨x, hx, hxc⟩ := exists_mem_sIdeles_mk_eq hS c
    exact ⟨⟨x, hx⟩, hxc⟩
  have hker_le : π_S.ker ≤ ψ_S.ker := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx ⊢
    obtain ⟨a, ha, hax⟩ :=
      (mem_principalSubgroup_iff_exists_mem_unit_of_mem_sIdeles x.property).mp
        ((QuotientGroup.eq_one_iff x.val).mp hx)
    rw [sIdelesLocalUnitsHom_eq_toSUnitHom_of_unitEmbedding hST φ x a ha hax,
      hSUnit, MonoidHom.one_apply]
  let f : IdeleClassGroup (𝓞 K) K →* M :=
    π_S.liftOfSurjective hπ_surj ⟨ψ_S, hker_le⟩
  have hf_mk (x : IdeleGroup (𝓞 K) K) (hx : x ∈ sIdeles K S_set) :
      f (x : IdeleClassGroup (𝓞 K) K) = ψ_S ⟨x, hx⟩ :=
    DFunLike.congr_fun
      (π_S.liftOfRightInverse_comp (Function.surjInv hπ_surj)
        (Function.rightInverse_surjInv hπ_surj) ⟨ψ_S, hker_le⟩)
      ⟨x, hx⟩
  have hf_open : IsOpen (f.ker : Set (IdeleClassGroup (𝓞 K) K)) :=
    isOpen_ker_of_sIdelesLocalUnitsHom hST φ f hf_mk
  have hf_smul (σ : K ≃ₐ[ℚ] K) (c : IdeleClassGroup (𝓞 K) K) :
      f (σ • c) = σ • f c := by
    obtain ⟨⟨x, hx⟩, rfl⟩ := hπ_surj c
    change f (σ • (x : IdeleClassGroup (𝓞 K) K)) = σ • f (x : IdeleClassGroup (𝓞 K) K)
    rw [ideleClass_smul_mk, hf_mk (σ • x) (smul_mem_sIdeles σ hx), hf_mk x hx]
    exact sIdelesLocalUnitsHom_smul hST φ σ x hx
  have hunit_mem_sIdeles (w : HeightOneSpectrum (𝓞 K)) (u : (w.adicCompletionIntegers K)ˣ) :
      IdeleGroup.ofAdicCompletion (𝓞 K) K w (adicCompletionIntegersUnitToUnit w u) ∈
        sIdeles K S_set :=
    mem_sIdeles_iff.mpr fun w' _ ↦ by
      rcases eq_or_ne w' w with rfl | hne
      · rw [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_self,
          valued_adicCompletionIntegersUnitToUnit]
      · rw [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne w' hne, Units.val_one,
          map_one]
  refine ⟨⟨f, hf_open, hf_smul⟩,
    fun x ↦ (hf_mk _ (ofInfiniteIdele_mem_sIdeles S_set x)).trans
      (sIdelesLocalUnitsHom_ofInfiniteIdele hST φ x),
    fun w hw u ↦ ?_,
    fun w _ hwT u ↦ (hf_mk _ (hunit_mem_sIdeles w u)).trans
      (sIdelesLocalUnitsHom_ofAdicCompletion_eq_one_of_not_mem hST φ w hwT _
        (hunit_mem_sIdeles w u)),
    fun w hw u ↦ (hf_mk _ (hunit_mem_sIdeles w u)).trans
      (sIdelesLocalUnitsHom_ofAdicCompletion_mem hST φ w hw u (hunit_mem_sIdeles w u))⟩
  have hx_s : IdeleGroup.ofAdicCompletion (𝓞 K) K w u ∈ sIdeles K S_set :=
    mem_sIdeles_iff.mpr fun w' hw' ↦ by
      have hne : w' ≠ w :=
        fun heq ↦ hw' (heq ▸ (mem_primesAbove_iff (𝓞 ℚ) (𝓞 K) S_set w).mp hw)
      rw [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne w' hne, Units.val_one,
        map_one]
  have hwT : w ∉ primesAbove (𝓞 ℚ) (𝓞 K) (T : Set (HeightOneSpectrum (𝓞 ℚ))) :=
    fun hwT ↦ Finset.disjoint_left.mp hST
      ((mem_primesAbove_iff (𝓞 ℚ) (𝓞 K) S_set w).mp hw)
      ((mem_primesAbove_iff (𝓞 ℚ) (𝓞 K) _ w).mp hwT)
  exact (hf_mk _ hx_s).trans
    (sIdelesLocalUnitsHom_ofAdicCompletion_eq_one_of_not_mem hST φ w hwT u hx_s)

end LocalUnitsDescent

/-! ### 3. Double-pigeonhole factory -/

/-- **Cohomological pigeonhole on equivariant idele-class homomorphisms**: for any sequence
`Φ : ℕ → EquivariantIdeleClassHom K M` into a finite `Gal(K/ℚ)`-module `M`, there exist
`i < j` such that `fundamentalClassPushforward (Φ i * (Φ j)⁻¹) = 0`. -/
theorem exists_split_hom_from_sequence
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K] [IsGalois ℚ K]
    {M : Type} [CommGroup M] [Finite M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    (Φ : ℕ → EquivariantIdeleClassHom K M) :
    ∃ i j : ℕ, i < j ∧ fundamentalClassPushforward (Φ i * (Φ j)⁻¹) = 0 := by
  obtain ⟨a, b, hab, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ fundamentalClassPushforward (Φ n))
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact ⟨a, b, hlt, fundamentalClassPushforward_mul_inv_eq_zero_of_eq heq⟩
  · exact (hab rfl).elim
  · exact ⟨b, a, hgt, fundamentalClassPushforward_mul_inv_eq_zero_of_eq heq.symm⟩

/-- Combine two `EquivariantLocalUnitsHom`s supported at distinct rational primes `v₁, v₂` into
an `EquivariantLocalUnitsHom` on `{v₁, v₂}`. -/
private def pairEquivariantLocalUnitsHom
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
    {M : Type} [CommGroup M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    [DecidableEq (HeightOneSpectrum (𝓞 ℚ))]
    {v₁ v₂ : HeightOneSpectrum (𝓞 ℚ)}
    (ψ₁ : EquivariantLocalUnitsHom K {v₁} M)
    (ψ₂ : EquivariantLocalUnitsHom K {v₂} M) :
    EquivariantLocalUnitsHom K ({v₁, v₂} : Finset (HeightOneSpectrum (𝓞 ℚ))) M where
  toLocalHom w hw :=
    if h₁ : w.under (𝓞 ℚ) = v₁ then
      ψ₁.toLocalHom w (by simpa [mem_primesAbove_iff] using h₁)
    else
      ψ₂.toLocalHom w (by
        have hsplit : w.under (𝓞 ℚ) = v₁ ∨ w.under (𝓞 ℚ) = v₂ := by
          simpa [mem_primesAbove_iff] using hw
        simpa [mem_primesAbove_iff] using hsplit.resolve_left h₁)
  isOpen_ker w hw := by
    split_ifs with h₁
    · exact ψ₁.isOpen_ker w _
    · exact ψ₂.isOpen_ker w _
  map_smul σ w w' hw hw' h u := by
    have hunder := under_eq_of_asIdeal_eq_smul σ h
    by_cases h₁ : w.under (𝓞 ℚ) = v₁
    · have h₁' : w'.under (𝓞 ℚ) = v₁ := hunder.trans h₁
      simp only [h₁', h₁, ↓reduceDIte]; exact ψ₁.map_smul σ _ _ h u
    · have h₁' : w'.under (𝓞 ℚ) ≠ v₁ := fun hc ↦ h₁ (hunder.symm.trans hc)
      simp only [h₁', h₁, ↓reduceDIte]; exact ψ₂.map_smul σ _ _ h u

private theorem pairEquivariantLocalUnitsHom_toLocalHom_left
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
    {M : Type} [CommGroup M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    [DecidableEq (HeightOneSpectrum (𝓞 ℚ))]
    {v₁ v₂ : HeightOneSpectrum (𝓞 ℚ)}
    (ψ₁ : EquivariantLocalUnitsHom K {v₁} M)
    (ψ₂ : EquivariantLocalUnitsHom K {v₂} M)
    {w : HeightOneSpectrum (𝓞 K)}
    (hw₁ : w ∈ primesAbove (𝓞 ℚ) (𝓞 K)
      (({v₁} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ))))
    (hw : w ∈ primesAbove (𝓞 ℚ) (𝓞 K)
      (({v₁, v₂} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ)))) :
    (pairEquivariantLocalUnitsHom ψ₁ ψ₂).toLocalHom w hw = ψ₁.toLocalHom w hw₁ := by
  have h₁ : w.under (𝓞 ℚ) = v₁ := by simpa [mem_primesAbove_iff] using hw₁
  simp [pairEquivariantLocalUnitsHom, h₁]

private theorem pairEquivariantLocalUnitsHom_toLocalHom_right
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
    {M : Type} [CommGroup M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    [DecidableEq (HeightOneSpectrum (𝓞 ℚ))]
    {v₁ v₂ : HeightOneSpectrum (𝓞 ℚ)} (hne : v₁ ≠ v₂)
    (ψ₁ : EquivariantLocalUnitsHom K {v₁} M)
    (ψ₂ : EquivariantLocalUnitsHom K {v₂} M)
    {w : HeightOneSpectrum (𝓞 K)}
    (hw₂ : w ∈ primesAbove (𝓞 ℚ) (𝓞 K)
      (({v₂} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ))))
    (hw : w ∈ primesAbove (𝓞 ℚ) (𝓞 K)
      (({v₁, v₂} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ)))) :
    (pairEquivariantLocalUnitsHom ψ₁ ψ₂).toLocalHom w hw = ψ₂.toLocalHom w hw₂ := by
  have h₂ : w.under (𝓞 ℚ) = v₂ := by simpa [mem_primesAbove_iff] using hw₂
  have h₁ : w.under (𝓞 ℚ) ≠ v₁ := fun hc ↦ hne (hc.symm.trans h₂)
  simp [pairEquivariantLocalUnitsHom, h₁]

private def primesAbovePairSumEquiv
    (K : IntermediateField ℚ (SeparableClosure ℚ))
    [DecidableEq (HeightOneSpectrum (𝓞 ℚ))]
    {v₁ v₂ : HeightOneSpectrum (𝓞 ℚ)} (hne : v₁ ≠ v₂) :
    primesAbove (𝓞 ℚ) (𝓞 K) (({v₁} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ))) ⊕
      primesAbove (𝓞 ℚ) (𝓞 K) (({v₂} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ))) ≃
      primesAbove (𝓞 ℚ) (𝓞 K)
        (({v₁, v₂} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ))) where
  toFun := Sum.elim
    (fun w ↦ ⟨w.val, by
      have hw : w.val.under (𝓞 ℚ) = v₁ := by simpa [mem_primesAbove_iff] using w.property
      simp [mem_primesAbove_iff, hw]⟩)
    (fun w ↦ ⟨w.val, by
      have hw : w.val.under (𝓞 ℚ) = v₂ := by simpa [mem_primesAbove_iff] using w.property
      simp [mem_primesAbove_iff, hw]⟩)
  invFun w :=
    if hw₁ : w.val.under (𝓞 ℚ) = v₁ then
      Sum.inl ⟨w.val, by simpa [mem_primesAbove_iff] using hw₁⟩
    else
      Sum.inr ⟨w.val, by
        have hw : w.val.under (𝓞 ℚ) = v₁ ∨ w.val.under (𝓞 ℚ) = v₂ := by
          simpa [mem_primesAbove_iff] using w.property
        simpa [mem_primesAbove_iff] using hw.resolve_left hw₁⟩
  left_inv := by
    rintro (w | w)
    · have hw₁ : w.val.under (𝓞 ℚ) = v₁ := by simpa [mem_primesAbove_iff] using w.property
      simp [hw₁]
    · have hw₂ : w.val.under (𝓞 ℚ) = v₂ := by simpa [mem_primesAbove_iff] using w.property
      have hw₁ : w.val.under (𝓞 ℚ) ≠ v₁ := fun hc ↦ hne (hc.symm.trans hw₂)
      simp [hw₁]
  right_inv w := by dsimp only; split_ifs <;> rfl

private theorem pairEquivariantLocalUnitsHom_toSUnitHom
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
    {M : Type} [CommGroup M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    [DecidableEq (HeightOneSpectrum (𝓞 ℚ))]
    {S : Finset (HeightOneSpectrum (𝓞 ℚ))}
    {v₁ v₂ : HeightOneSpectrum (𝓞 ℚ)} (hne : v₁ ≠ v₂)
    (h₁ : Disjoint S {v₁}) (h₂ : Disjoint S {v₂}) (h₁₂ : Disjoint S {v₁, v₂})
    (ψ₁ : EquivariantLocalUnitsHom K {v₁} M)
    (ψ₂ : EquivariantLocalUnitsHom K {v₂} M) :
    (pairEquivariantLocalUnitsHom ψ₁ ψ₂).toSUnitHom h₁₂ =
      ψ₁.toSUnitHom h₁ * ψ₂.toSUnitHom h₂ := by
  have _ : Finite (primesAbove (𝓞 ℚ) (𝓞 K)
      (({v₁} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ)))) :=
    (primesAbove_finite (𝓞 ℚ) (𝓞 K) (Finset.finite_toSet {v₁})).to_subtype
  have _ : Finite (primesAbove (𝓞 ℚ) (𝓞 K)
      (({v₂} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ)))) :=
    (primesAbove_finite (𝓞 ℚ) (𝓞 K) (Finset.finite_toSet {v₂})).to_subtype
  ext u
  rw [MonoidHom.mul_apply, EquivariantLocalUnitsHom.toSUnitHom_apply,
    EquivariantLocalUnitsHom.toSUnitHom_apply, EquivariantLocalUnitsHom.toSUnitHom_apply]
  let term : primesAbove (𝓞 ℚ) (𝓞 K)
      (({v₁, v₂} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ))) → M :=
    fun w ↦ (pairEquivariantLocalUnitsHom ψ₁ ψ₂).toLocalHom w.val w.property
      (sUnitToLocalUnits
        (Finset.disjoint_right.mp h₁₂ ((mem_primesAbove_iff (𝓞 ℚ) (𝓞 K) _ _).mp w.property)) u)
  change (∏ᶠ w, term w) = _
  refine (finprod_comp_equiv (primesAbovePairSumEquiv K hne) (f := term)).symm.trans
    ((TauCeti.finprod_sum_type (term ∘ primesAbovePairSumEquiv K hne) (Set.toFinite _)
      (Set.toFinite _)).trans (congrArg₂ (· * ·)
      (finprod_congr fun w ↦ ?_) (finprod_congr fun w ↦ ?_)))
  · have hl := pairEquivariantLocalUnitsHom_toLocalHom_left ψ₁ ψ₂ w.property
      (primesAbovePairSumEquiv K hne (Sum.inl w)).property
    have hsu : sUnitToLocalUnits (w := w.val)
        (Finset.disjoint_right.mp h₁₂
          ((mem_primesAbove_iff (𝓞 ℚ) (𝓞 K) _ _).mp
            (primesAbovePairSumEquiv K hne (Sum.inl w)).property)) u =
        sUnitToLocalUnits (Finset.disjoint_right.mp h₁
          ((mem_primesAbove_iff (𝓞 ℚ) (𝓞 K) _ _).mp w.property)) u :=
      Units.ext (Subtype.ext rfl)
    exact (DFunLike.congr_fun hl _).trans (congrArg (ψ₁.toLocalHom w.val w.property) hsu)
  · have hr := pairEquivariantLocalUnitsHom_toLocalHom_right hne ψ₁ ψ₂ w.property
      (primesAbovePairSumEquiv K hne (Sum.inr w)).property
    have hsu : sUnitToLocalUnits (w := w.val)
        (Finset.disjoint_right.mp h₁₂
          ((mem_primesAbove_iff (𝓞 ℚ) (𝓞 K) _ _).mp
            (primesAbovePairSumEquiv K hne (Sum.inr w)).property)) u =
        sUnitToLocalUnits (Finset.disjoint_right.mp h₂
          ((mem_primesAbove_iff (𝓞 ℚ) (𝓞 K) _ _).mp w.property)) u :=
      Units.ext (Subtype.ext rfl)
    exact (DFunLike.congr_fun hr _).trans (congrArg (ψ₂.toLocalHom w.val w.property) hsu)

/-- **Two-prime `S`-unit pigeonhole descent**: given `S` generating `ClassGroup (𝓞 K)`, pairwise
distinct rational primes `v : ℕ → HeightOneSpectrum (𝓞 ℚ)` disjoint from `S`, and
`Gal(K/ℚ)`-equivariant open-kernel local-unit maps `ψ n` above `{v n}`, there exist `i < j` and
`Φ : EquivariantIdeleClassHom K M` matching `ψ i` above `v i`, `(ψ j)⁻¹` above `v j`,
killing all infinite ideles, killing `(w.adicCompletion K)ˣ` above `S`, and killing
`(w.adicCompletionIntegers K)ˣ` outside `S` and `{v i, v j}`. -/
theorem exists_equivariantIdeleClassHom_from_localUnits_sequence
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
    {M : Type} [CommGroup M] [Finite M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    {S : Finset (HeightOneSpectrum (𝓞 ℚ))}
    (hS : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      primesAbove (𝓞 ℚ) (𝓞 K) (S : Set (HeightOneSpectrum (𝓞 ℚ)))) = ⊤)
    {v : ℕ → HeightOneSpectrum (𝓞 ℚ)} (hv_inj : Function.Injective v)
    (hvS : ∀ n : ℕ, v n ∉ S)
    (ψ : ∀ n : ℕ, EquivariantLocalUnitsHom K {v n} M) :
    ∃ (i j : ℕ) (Φ : EquivariantIdeleClassHom K M),
      i < j ∧
      (∀ x : (InfiniteAdeleRing K)ˣ,
        Φ.toMonoidHom (IdeleGroup.ofInfiniteIdele (𝓞 K) K x) = 1) ∧
      (∀ w ∈ primesAbove (𝓞 ℚ) (𝓞 K) (S : Set (HeightOneSpectrum (𝓞 ℚ))),
        ∀ u : (w.adicCompletion K)ˣ,
          Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w u) = 1) ∧
      (∀ w : HeightOneSpectrum (𝓞 K),
        w.under (𝓞 ℚ) ∉ S → w.under (𝓞 ℚ) ≠ v i → w.under (𝓞 ℚ) ≠ v j →
        ∀ u : (w.adicCompletionIntegers K)ˣ,
          Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w
            (adicCompletionIntegersUnitToUnit w u)) = 1) ∧
      (∀ w (hw : w ∈ primesAbove (𝓞 ℚ) (𝓞 K)
          (({v i} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ))))
        (u : (w.adicCompletionIntegers K)ˣ),
          Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w
            (adicCompletionIntegersUnitToUnit w u)) = (ψ i).toLocalHom w hw u) ∧
      (∀ w (hw : w ∈ primesAbove (𝓞 ℚ) (𝓞 K)
          (({v j} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ))))
        (u : (w.adicCompletionIntegers K)ˣ),
          Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w
            (adicCompletionIntegersUnitToUnit w u)) = (ψ j)⁻¹.toLocalHom w hw u) := by
  let _ : DecidableEq (HeightOneSpectrum (𝓞 ℚ)) := Classical.decEq _
  have hdisj (n : ℕ) : Disjoint S {v n} := Finset.disjoint_singleton_right.mpr (hvS n)
  obtain ⟨a, b, hab, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ (ψ n).toSUnitHom (hdisj n))
  obtain ⟨i, j, hij, hS_eq⟩ :
      ∃ i j : ℕ, i < j ∧ (ψ i).toSUnitHom (hdisj i) = (ψ j).toSUnitHom (hdisj j) := by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact ⟨a, b, hlt, heq⟩
    · exact (hab rfl).elim
    · exact ⟨b, a, hgt, heq.symm⟩
  have hne : v i ≠ v j := hv_inj.ne hij.ne
  have hST : Disjoint S {v i, v j} := Finset.disjoint_insert_right.mpr ⟨hvS i, hdisj j⟩
  have hφ_SUnit : (pairEquivariantLocalUnitsHom (ψ i) (ψ j)⁻¹).toSUnitHom hST = 1 := by
    rw [pairEquivariantLocalUnitsHom_toSUnitHom hne (hdisj i) (hdisj j) hST (ψ i) (ψ j)⁻¹,
      EquivariantLocalUnitsHom.toSUnitHom_inv, hS_eq, mul_inv_cancel]
  obtain ⟨Φ, hinf, hS_kill, hout, hT_eval⟩ :=
    exists_equivariantIdeleClassHom_of_localUnits hS hST
      (pairEquivariantLocalUnitsHom (ψ i) (ψ j)⁻¹) hφ_SUnit
  refine ⟨i, j, Φ, hij, hinf, hS_kill, ?_, ?_, ?_⟩
  · intro w hwS hvi hvj u
    exact hout w (by simpa [mem_primesAbove_iff] using hwS)
      (by simp [mem_primesAbove_iff, hvi, hvj]) u
  · intro w hw u
    have h₁ : w.under (𝓞 ℚ) = v i := by simpa [mem_primesAbove_iff] using hw
    have hwT : w ∈ primesAbove (𝓞 ℚ) (𝓞 K)
        (({v i, v j} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ))) := by
      simp [mem_primesAbove_iff, h₁]
    exact (hT_eval w hwT u).trans (DFunLike.congr_fun
      (pairEquivariantLocalUnitsHom_toLocalHom_left (ψ i) (ψ j)⁻¹ hw hwT) u)
  · intro w hw u
    have h₂ : w.under (𝓞 ℚ) = v j := by simpa [mem_primesAbove_iff] using hw
    have hwT : w ∈ primesAbove (𝓞 ℚ) (𝓞 K)
        (({v i, v j} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ))) := by
      simp [mem_primesAbove_iff, h₂]
    exact (hT_eval w hwT u).trans (DFunLike.congr_fun
      (pairEquivariantLocalUnitsHom_toLocalHom_right hne (ψ i) (ψ j)⁻¹ hw hwT) u)

private structure LocalUnitsPairStep
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
    {M : Type} [CommGroup M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    (S : Finset (HeightOneSpectrum (𝓞 ℚ)))
    (v : ℕ → HeightOneSpectrum (𝓞 ℚ))
    (ψ : ∀ n : ℕ, EquivariantLocalUnitsHom K {v n} M) (start : ℕ) where
  idxI : ℕ
  idxJ : ℕ
  hom : EquivariantIdeleClassHom K M
  start_le : start ≤ idxI
  lt_ij : idxI < idxJ
  map_inf : ∀ x : (InfiniteAdeleRing K)ˣ,
    hom.toMonoidHom (IdeleGroup.ofInfiniteIdele (𝓞 K) K x) = 1
  map_S : ∀ w ∈ primesAbove (𝓞 ℚ) (𝓞 K) (S : Set (HeightOneSpectrum (𝓞 ℚ))),
    ∀ u : (w.adicCompletion K)ˣ,
      hom.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w u) = 1
  map_out : ∀ w : HeightOneSpectrum (𝓞 K),
    w.under (𝓞 ℚ) ∉ S → w.under (𝓞 ℚ) ≠ v idxI → w.under (𝓞 ℚ) ≠ v idxJ →
    ∀ u : (w.adicCompletionIntegers K)ˣ,
      hom.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w
        (adicCompletionIntegersUnitToUnit w u)) = 1
  map_i : ∀ w (hw : w ∈ primesAbove (𝓞 ℚ) (𝓞 K)
      (({v idxI} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ))))
    (u : (w.adicCompletionIntegers K)ˣ),
      hom.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w
        (adicCompletionIntegersUnitToUnit w u)) = (ψ idxI).toLocalHom w hw u
  map_j : ∀ w (hw : w ∈ primesAbove (𝓞 ℚ) (𝓞 K)
      (({v idxJ} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ))))
    (u : (w.adicCompletionIntegers K)ˣ),
      hom.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w
        (adicCompletionIntegersUnitToUnit w u)) = (ψ idxJ)⁻¹.toLocalHom w hw u

private def nextLocalUnitsPairStep
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
    {M : Type} [CommGroup M] [Finite M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    {S : Finset (HeightOneSpectrum (𝓞 ℚ))}
    (hS : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      primesAbove (𝓞 ℚ) (𝓞 K) (S : Set (HeightOneSpectrum (𝓞 ℚ)))) = ⊤)
    {v : ℕ → HeightOneSpectrum (𝓞 ℚ)} (hv_inj : Function.Injective v)
    (hvS : ∀ n : ℕ, v n ∉ S)
    (ψ : ∀ n : ℕ, EquivariantLocalUnitsHom K {v n} M) (start : ℕ) :
    LocalUnitsPairStep S v ψ start := by
  have hex : Nonempty (LocalUnitsPairStep S v ψ start) := by
    have hv_shift : Function.Injective (fun n : ℕ ↦ v (start + n)) :=
      hv_inj.comp (add_right_injective start)
    obtain ⟨a, b, Φ₀, hab, h1, h2, h3, h4, h5⟩ :=
      exists_equivariantIdeleClassHom_from_localUnits_sequence hS hv_shift
        (fun n ↦ hvS (start + n)) (fun n ↦ ψ (start + n))
    exact ⟨⟨start + a, start + b, Φ₀, Nat.le_add_right start a,
      Nat.add_lt_add_left hab start, h1, h2, h3, h4, h5⟩⟩
  exact Classical.choice hex

private theorem toMonoidHom_mul_inv_eq_of_right_one
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
    {M : Type} [CommGroup M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    (Φ₁ Φ₂ : EquivariantIdeleClassHom K M) (c : IdeleClassGroup (𝓞 K) K)
    (m : M) (h₁ : Φ₁.toMonoidHom c = m) (h₂ : Φ₂.toMonoidHom c = 1) :
    (Φ₁ * Φ₂⁻¹).toMonoidHom c = m := by
  rw [EquivariantIdeleClassHom.toMonoidHom_mul, EquivariantIdeleClassHom.toMonoidHom_inv,
    MonoidHom.mul_apply, MonoidHom.inv_apply, h₁, h₂, inv_one, mul_one]

private theorem toMonoidHom_mul_inv_eq_inv_of_left_one
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
    {M : Type} [CommGroup M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    (Φ₁ Φ₂ : EquivariantIdeleClassHom K M) (c : IdeleClassGroup (𝓞 K) K)
    (m : M) (h₁ : Φ₁.toMonoidHom c = 1) (h₂ : Φ₂.toMonoidHom c = m) :
    (Φ₁ * Φ₂⁻¹).toMonoidHom c = m⁻¹ := by
  rw [EquivariantIdeleClassHom.toMonoidHom_mul, EquivariantIdeleClassHom.toMonoidHom_inv,
    MonoidHom.mul_apply, MonoidHom.inv_apply, h₁, h₂, one_mul]

/-- **Combined double-pigeonhole factory** (`S`-unit pigeonhole followed by `H²` pigeonhole):
given `S` generating `ClassGroup (𝓞 K)`, pairwise distinct rational primes `v n ∉ S`, and
`Gal(K/ℚ)`-equivariant open-kernel local-unit maps `ψ n` above `{v n}`, there exist strictly
increasing indices `i₁ < j₁ < i₂ < j₂` and `Φ : EquivariantIdeleClassHom K M` with
`fundamentalClassPushforward Φ = 0` killing infinite ideles, killing `(w.adicCompletion K)ˣ`
above `S`, killing `(w.adicCompletionIntegers K)ˣ` outside
`S ∪ {v i₁, v j₁, v i₂, v j₂}`, and evaluating to `ψ i₁`, `(ψ j₁)⁻¹`,
`(ψ i₂)⁻¹`, and `ψ j₂` above `v i₁`, `v j₁`, `v i₂`, `v j₂` respectively. -/
theorem exists_split_hom_from_localUnits_sequence
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K] [IsGalois ℚ K]
    {M : Type} [CommGroup M] [Finite M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    {S : Finset (HeightOneSpectrum (𝓞 ℚ))}
    (hS : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      primesAbove (𝓞 ℚ) (𝓞 K) (S : Set (HeightOneSpectrum (𝓞 ℚ)))) = ⊤)
    {v : ℕ → HeightOneSpectrum (𝓞 ℚ)} (hv_inj : Function.Injective v)
    (hvS : ∀ n : ℕ, v n ∉ S)
    (ψ : ∀ n : ℕ, EquivariantLocalUnitsHom K {v n} M) :
    ∃ (i₁ j₁ i₂ j₂ : ℕ) (Φ : EquivariantIdeleClassHom K M),
      i₁ < j₁ ∧ j₁ < i₂ ∧ i₂ < j₂ ∧
      fundamentalClassPushforward Φ = 0 ∧
      (∀ x : (InfiniteAdeleRing K)ˣ,
        Φ.toMonoidHom (IdeleGroup.ofInfiniteIdele (𝓞 K) K x) = 1) ∧
      (∀ w ∈ primesAbove (𝓞 ℚ) (𝓞 K) (S : Set (HeightOneSpectrum (𝓞 ℚ))),
        ∀ u : (w.adicCompletion K)ˣ,
          Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w u) = 1) ∧
      (∀ w : HeightOneSpectrum (𝓞 K),
        w.under (𝓞 ℚ) ∉ S → w.under (𝓞 ℚ) ≠ v i₁ →
        w.under (𝓞 ℚ) ≠ v j₁ → w.under (𝓞 ℚ) ≠ v i₂ →
        w.under (𝓞 ℚ) ≠ v j₂ →
        ∀ u : (w.adicCompletionIntegers K)ˣ,
          Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w
            (adicCompletionIntegersUnitToUnit w u)) = 1) ∧
      (∀ w (hw : w ∈ primesAbove (𝓞 ℚ) (𝓞 K)
          (({v i₁} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ))))
        (u : (w.adicCompletionIntegers K)ˣ),
          Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w
            (adicCompletionIntegersUnitToUnit w u)) = (ψ i₁).toLocalHom w hw u) ∧
      (∀ w (hw : w ∈ primesAbove (𝓞 ℚ) (𝓞 K)
          (({v j₁} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ))))
        (u : (w.adicCompletionIntegers K)ˣ),
          Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w
            (adicCompletionIntegersUnitToUnit w u)) = (ψ j₁)⁻¹.toLocalHom w hw u) ∧
      (∀ w (hw : w ∈ primesAbove (𝓞 ℚ) (𝓞 K)
          (({v i₂} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ))))
        (u : (w.adicCompletionIntegers K)ˣ),
          Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w
            (adicCompletionIntegersUnitToUnit w u)) = (ψ i₂)⁻¹.toLocalHom w hw u) ∧
      (∀ w (hw : w ∈ primesAbove (𝓞 ℚ) (𝓞 K)
          (({v j₂} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ))))
        (u : (w.adicCompletionIntegers K)ˣ),
          Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w
            (adicCompletionIntegersUnitToUnit w u)) = (ψ j₂).toLocalHom w hw u) := by
  let step := nextLocalUnitsPairStep hS hv_inj hvS ψ
  let startSeq : ℕ → ℕ := fun k ↦ Nat.rec 0 (fun _ prev ↦ (step prev).idxJ + 1) k
  have hstart_mono : StrictMono startSeq := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_succ_of_le (((step (startSeq k)).start_le).trans (step (startSeq k)).lt_ij.le)
  obtain ⟨k₁, k₂, hk, hpush⟩ :=
    exists_split_hom_from_sequence (fun k ↦ (step (startSeq k)).hom)
  let st₁ := step (startSeq k₁)
  let st₂ := step (startSeq k₂)
  have hj₁_lt_i₂ : st₁.idxJ < st₂.idxI := by
    have hsucc : k₁ + 1 ≤ k₂ := Nat.succ_le_of_lt hk
    calc st₁.idxJ < st₁.idxJ + 1 := Nat.lt_succ_self _
      _ = startSeq (k₁ + 1) := rfl
      _ ≤ startSeq k₂ := hstart_mono.monotone hsucc
      _ ≤ st₂.idxI := st₂.start_le
  have hi₁_lt_i₂ : st₁.idxI < st₂.idxI := st₁.lt_ij.trans hj₁_lt_i₂
  have hj₁_lt_j₂ : st₁.idxJ < st₂.idxJ := hj₁_lt_i₂.trans st₂.lt_ij
  have hi₁_lt_j₂ : st₁.idxI < st₂.idxJ := hi₁_lt_i₂.trans st₂.lt_ij
  refine ⟨st₁.idxI, st₁.idxJ, st₂.idxI, st₂.idxJ, st₁.hom * st₂.hom⁻¹,
    st₁.lt_ij, hj₁_lt_i₂, st₂.lt_ij, hpush,
    fun x ↦ toMonoidHom_mul_inv_eq_of_right_one _ _ _ 1 (st₁.map_inf x) (st₂.map_inf x),
    fun w hw u ↦
      toMonoidHom_mul_inv_eq_of_right_one _ _ _ 1 (st₁.map_S w hw u) (st₂.map_S w hw u),
    fun w hwS h1 h2 h3 h4 u ↦ toMonoidHom_mul_inv_eq_of_right_one _ _ _ 1
      (st₁.map_out w hwS h1 h2 u) (st₂.map_out w hwS h3 h4 u),
    ?_, ?_, ?_, ?_⟩
  · intro w hw u
    have h1 : w.under (𝓞 ℚ) = v st₁.idxI := by simpa [mem_primesAbove_iff] using hw
    exact toMonoidHom_mul_inv_eq_of_right_one _ _ _ _ (st₁.map_i w hw u)
      (st₂.map_out w (h1 ▸ hvS st₁.idxI)
        (fun hc ↦ hv_inj.ne hi₁_lt_i₂.ne (h1.symm.trans hc))
        (fun hc ↦ hv_inj.ne hi₁_lt_j₂.ne (h1.symm.trans hc)) u)
  · intro w hw u
    have h2 : w.under (𝓞 ℚ) = v st₁.idxJ := by simpa [mem_primesAbove_iff] using hw
    exact toMonoidHom_mul_inv_eq_of_right_one _ _ _ _ (st₁.map_j w hw u)
      (st₂.map_out w (h2 ▸ hvS st₁.idxJ)
        (fun hc ↦ hv_inj.ne hj₁_lt_i₂.ne (h2.symm.trans hc))
        (fun hc ↦ hv_inj.ne hj₁_lt_j₂.ne (h2.symm.trans hc)) u)
  · intro w hw u
    have h3 : w.under (𝓞 ℚ) = v st₂.idxI := by simpa [mem_primesAbove_iff] using hw
    exact toMonoidHom_mul_inv_eq_inv_of_left_one _ _ _ _
      (st₁.map_out w (h3 ▸ hvS st₂.idxI)
        (fun hc ↦ hv_inj.ne hi₁_lt_i₂.ne' (h3.symm.trans hc))
        (fun hc ↦ hv_inj.ne hj₁_lt_i₂.ne' (h3.symm.trans hc)) u)
      (st₂.map_i w hw u)
  · intro w hw u
    have h4 : w.under (𝓞 ℚ) = v st₂.idxJ := by simpa [mem_primesAbove_iff] using hw
    exact (toMonoidHom_mul_inv_eq_inv_of_left_one _ _ _ _
      (st₁.map_out w (h4 ▸ hvS st₂.idxJ)
        (fun hc ↦ hv_inj.ne hi₁_lt_j₂.ne' (h4.symm.trans hc))
        (fun hc ↦ hv_inj.ne hj₁_lt_j₂.ne' (h4.symm.trans hc)) u)
      (st₂.map_j w hw u)).trans (inv_inv _)

end TauCeti.Algebra.SchacherSonnProof
