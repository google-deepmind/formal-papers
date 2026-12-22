/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.SemidirectProduct

import Mathlib.Algebra.QuadraticAlgebra.AlgHom
import TauCeti.FieldTheory.Galois.FixedField

/-!
# Fields of Moduli, Non-Abelian Galois Cocycles, and Weil–Dèbes–Douai Obstructions

For a field extension `L / K` with Galois automorphism group `Γ = (L ≃ₐ[K] L)` acting on a set `M`
of `L`-isomorphism classes of algebro-geometric objects, following Weil, Shimura, Koizumi, and
Dèbes–Douai, the **field of moduli** `IntermediateField.fieldOfModuli K L c` of `c : M` is the
intermediate field fixed pointwise by `IntermediateField.moduliStabilizer K L c`. Descent to a model
over the field of moduli is governed by non-abelian Galois `1`-cocycles and the twisted `2`-cocycle
defect of comparison cochains valued in the automorphism group of a representative object. All
results are verified under standard Lean axioms.

## Main definitions

- `IntermediateField.moduliStabilizer`: moduli stabilizer `Γ_c ≤ (L ≃ₐ[K] L)` of a class `c : M`.
- `IntermediateField.fieldOfModuli`: field of moduli `M_{L/K}(c)` as the fixed field of `Γ_c`.
- `IntermediateField.StabilizesModuliClass`: Galois-compatible stabilization predicate for an
  intermediate field `E`.
- `MulDistribMulAction.NonabelianOneCocycle`,
  `MulDistribMulAction.NonabelianOneCocycle.Cohomologous`, `MulDistribMulAction.NonabelianH1`:
  non-abelian `1`-cocycles, coboundary equivalence, and the pointed cohomology set `H¹(G, A)`.
- `MulDistribMulAction.debesDouaiDefect`, `MulDistribMulAction.twistedConj`: Dèbes–Douai
  `2`-cochain defect and `f`-twisted conjugation action.
- `QuadraticAlgebra.GaussianRat`, `QuadraticAlgebra.signOneCocycleGaussianRat`,
  `QuadraticAlgebra.conicObstructionCocycle`: `ℚ(i) / ℚ` witnesses and pointless-conic norm `-1`
  obstruction cocycle.

## Main results

- `IntermediateField.moduliStabilizer_smul`, `IntermediateField.fieldOfModuli_smul`,
  `IntermediateField.moduliStabilizer_le_of_equivariant`,
  `IntermediateField.fieldOfModuli_le_of_equivariant`,
  `IntermediateField.moduliStabilizer_eq_of_injOn_orbit`,
  `IntermediateField.fieldOfModuli_eq_of_injOn_orbit`,
  `IntermediateField.fieldOfModuli_le_of_stabilizesModuliClass`,
  `IntermediateField.fieldOfModuli_le_iff_stabilizesModuliClass`,
  `IntermediateField.fieldOfModuli_le_iff_stabilizesModuliClass_of_isGalois`,
  `IntermediateField.fixingSubgroup_fieldOfModuli`, `IntermediateField.instIsGaloisFieldOfModuli`,
  `IntermediateField.instFiniteDimensionalFieldOfModuli`,
  `IntermediateField.finrank_fieldOfModuli_eq_index`,
  `IntermediateField.finrank_fieldOfModuli_eq_card_orbit`: equivariance, forgetful functoriality,
  minimality, and finite Galois orbit-degree laws for fields of moduli.
- `MulDistribMulAction.NonabelianOneCocycle.semidirectSectionEquiv`,
  `MulDistribMulAction.forall_debesDouaiDefect_eq_one_iff`,
  `MulDistribMulAction.twistedConj_debesDouaiDefect_mul`,
  `MulDistribMulAction.debesDouaiDefect_eq_one_of_subsingleton`,
  `MulDistribMulAction.existsUnique_nonabelianOneCocycle_of_subsingleton`,
  `MulDistribMulAction.instSubsingletonNonabelianH1`, `MulDistribMulAction.instUniqueNonabelianH1`,
  `MulDistribMulAction.smul_debesDouaiDefect_mul`, `MulDistribMulAction.debesDouaiDefect_mul`,
  `MulDistribMulAction.exists_mul_debesDouaiDefect_eq_one_iff`: semidirect section equivalence,
  Giraud–Dèbes–Douai `2`-cocycle identity, Weil rigidity, and abelian `H²` coboundary criteria.
- `QuadraticAlgebra.fieldOfModuli_omega_gaussianRat`,
  `QuadraticAlgebra.fieldOfModuli_one_gaussianRat`,
  `QuadraticAlgebra.stabilizesModuliClass_top_omega_gaussianRat`,
  `QuadraticAlgebra.not_stabilizesModuliClass_bot_omega_gaussianRat`,
  `QuadraticAlgebra.conicObstructionCocycle_cocycle`,
  `QuadraticAlgebra.not_exists_coboundary_conicObstructionCocycle`: explicit `ℚ(i) / ℚ` witnesses
  and non-coboundary proof for the pointless-conic `2`-cocycle.

## References

- A. Weil, *The field of definition of a variety*, Amer. J. Math. **78** (1956), 509–524,
  doi:10.2307/2372670.
- G. Shimura, *On the field of rationality for an abelian variety*, Nagoya Math. J. **45** (1972),
  167–178, doi:10.1017/S0027763000014756.
- S. Koizumi, *The fields of moduli for polarized abelian varieties and for curves*, Nagoya Math. J.
  **48** (1972), 37–55, doi:10.1017/S0027763000014914.
- P. Dèbes and J.-C. Douai, *Algebraic covers: field of moduli versus field of definition*,
  Ann. Sci. École Norm. Sup. (4) **30** (1997), no. 3, 303–338, doi:10.1016/S0012-9593(97)89922-3.
- J. Giraud, *Cohomologie non abélienne*, Grundlehren der mathematischen Wissenschaften **179**,
  Springer, 1971, ISBN 978-3-540-05307-1.
-/

public section

/-! ### 1. General Fields of Moduli and Galois Stabilizer Correspondence -/

namespace IntermediateField

section General

variable (K L : Type*) [Field K] [Field L] [Algebra K L]
variable {M : Type*} [MulAction (L ≃ₐ[K] L) M]

/-- The **moduli stabilizer** `Γ_c ≤ (L ≃ₐ[K] L)` of a moduli class `c : M` under the left action of
the `K`-automorphism group `L ≃ₐ[K] L`. -/
@[expose] def moduliStabilizer (c : M) : Subgroup (L ≃ₐ[K] L) :=
  MulAction.stabilizer (L ≃ₐ[K] L) c

/-- Definitional unfolding of `IntermediateField.moduliStabilizer`. -/
theorem moduliStabilizer_def (c : M) :
    moduliStabilizer K L c = MulAction.stabilizer (L ≃ₐ[K] L) c := rfl

variable {K L} in
/-- An automorphism `σ : L ≃ₐ[K] L` lies in `moduliStabilizer K L c` iff `σ • c = c`. -/
@[simp, grind =] theorem mem_moduliStabilizer_iff {c : M} {σ : L ≃ₐ[K] L} :
    σ ∈ moduliStabilizer K L c ↔ σ • c = c := Iff.rfl

/-- The **field of moduli** `M_{L/K}(c)` of a moduli class `c : M` in `L` over `K`, defined as the
intermediate field fixed pointwise by `moduliStabilizer K L c`. -/
@[expose] noncomputable def fieldOfModuli (c : M) : IntermediateField K L :=
  fixedField (moduliStabilizer K L c)

/-- Definitional unfolding of `IntermediateField.fieldOfModuli`. -/
theorem fieldOfModuli_def (c : M) :
    fieldOfModuli K L c = fixedField (moduliStabilizer K L c) := rfl

variable {K L} in
/-- An element `x : L` belongs to `fieldOfModuli K L c` iff every `σ` fixing `c` fixes `x`. -/
@[simp, grind =] theorem mem_fieldOfModuli_iff {c : M} {x : L} :
    x ∈ fieldOfModuli K L c ↔ ∀ σ : L ≃ₐ[K] L, σ • c = c → σ x = x := by
  simp [fieldOfModuli_def]

variable {K L} in
/-- An intermediate field `E` of `L / K` **stabilizes** a moduli class `c : M` (acting as a
Galois-compatible field of definition at the moduli-class level) if every `K`-automorphism of `L`
fixing `E` pointwise fixes `c`. -/
@[expose] def StabilizesModuliClass (E : IntermediateField K L) (c : M) : Prop :=
  ∀ σ : L ≃ₐ[K] L, (∀ y ∈ E, σ y = y) → σ • c = c

variable {K L} in
/-- Pointwise-fixer characterization of `IntermediateField.StabilizesModuliClass`. -/
@[grind =] theorem stabilizesModuliClass_iff {E : IntermediateField K L} {c : M} :
    E.StabilizesModuliClass c ↔ ∀ σ : L ≃ₐ[K] L, (∀ y ∈ E, σ y = y) → σ • c = c := Iff.rfl

variable {K L} in
/-- An intermediate field `E` stabilizes `c` if and only if its fixing subgroup in `L ≃ₐ[K] L` is
contained in `moduliStabilizer K L c`. -/
theorem stabilizesModuliClass_iff_fixingSubgroup_le {E : IntermediateField K L} {c : M} :
    E.StabilizesModuliClass c ↔ E.fixingSubgroup ≤ moduliStabilizer K L c := by
  simp [stabilizesModuliClass_iff, le_iff_mem_imp_mem]

/-- Conjugation equivariance of the moduli stabilizer: `Γ_{σ • c} = σ Γ_c σ⁻¹`. -/
@[simp, grind =] theorem moduliStabilizer_smul (σ : L ≃ₐ[K] L) (c : M) :
    moduliStabilizer K L (σ • c) = (moduliStabilizer K L c).map (MulAut.conj σ) := by
  rw [moduliStabilizer_def, moduliStabilizer_def,
    MulAction.stabilizer_smul_eq_stabilizer_map_conj, MulEquiv.toMonoidHom_eq_coe]

/-- Galois conjugation equivariance of the field of moduli: `M_{L/K}(σ • c) = σ(M_{L/K}(c))`. -/
@[simp, grind =] theorem fieldOfModuli_smul (σ : L ≃ₐ[K] L) (c : M) :
    fieldOfModuli K L (σ • c) = (fieldOfModuli K L c).map σ.toAlgHom := by
  rw [fieldOfModuli_def, moduliStabilizer_smul, Subgroup.fixedField_map_conj, fieldOfModuli_def]

variable {K L} in
private theorem fixingSubgroup_map_algEquiv (E : IntermediateField K L) (σ : L ≃ₐ[K] L) :
    (E.map σ.toAlgHom).fixingSubgroup = E.fixingSubgroup.map (MulAut.conj σ) := by
  ext τ
  simp only [mem_fixingSubgroup_iff, mem_map, Subgroup.mem_map]
  constructor
  · intro h
    refine ⟨σ⁻¹ * τ * σ, fun y hy ↦ ?_, by simp [MulAut.conj_apply, mul_assoc]⟩
    have hτ := h (σ y) ⟨y, hy, rfl⟩
    simpa [AlgEquiv.mul_apply, AlgEquiv.aut_inv] using congrArg σ.symm hτ
  · rintro ⟨ρ, hρ, rfl⟩ _ ⟨y, hy, rfl⟩
    simp [MulAut.conj_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv, hρ y hy]

variable {K L} in
/-- Stabilization of a moduli class transfers across `K`-automorphisms: `E` stabilizes `c` if and
only if `E.map σ.toAlgHom` stabilizes `σ • c`. -/
theorem stabilizesModuliClass_map_smul_iff (E : IntermediateField K L) (σ : L ≃ₐ[K] L) (c : M) :
    (E.map σ.toAlgHom).StabilizesModuliClass (σ • c) ↔ E.StabilizesModuliClass c := by
  rw [stabilizesModuliClass_iff_fixingSubgroup_le, stabilizesModuliClass_iff_fixingSubgroup_le,
    fixingSubgroup_map_algEquiv, moduliStabilizer_smul,
    Subgroup.map_le_map_iff_of_injective (MulAut.conj σ).injective]

variable {K L} in
/-- Forgetful functoriality of moduli stabilizers: any `(L ≃ₐ[K] L)`-equivariant map `π : M₁ → M₂`
sends `moduliStabilizer K L c` into `moduliStabilizer K L (π c)`. -/
theorem moduliStabilizer_le_of_equivariant {M₁ M₂ : Type*}
    [MulAction (L ≃ₐ[K] L) M₁] [MulAction (L ≃ₐ[K] L) M₂]
    {π : M₁ → M₂} (hπ : ∀ (σ : L ≃ₐ[K] L) (x : M₁), π (σ • x) = σ • π x) (c : M₁) :
    moduliStabilizer K L c ≤ moduliStabilizer K L (π c) := fun σ hσ ↦ by
  rw [mem_moduliStabilizer_iff] at hσ ⊢
  rw [← hπ, hσ]

variable {K L} in
/-- Forgetful functoriality of fields of moduli: for any `(L ≃ₐ[K] L)`-equivariant map
`π : M₁ → M₂`, `fieldOfModuli K L (π c) ≤ fieldOfModuli K L c`. -/
theorem fieldOfModuli_le_of_equivariant {M₁ M₂ : Type*}
    [MulAction (L ≃ₐ[K] L) M₁] [MulAction (L ≃ₐ[K] L) M₂]
    {π : M₁ → M₂} (hπ : ∀ (σ : L ≃ₐ[K] L) (x : M₁), π (σ • x) = σ • π x) (c : M₁) :
    fieldOfModuli K L (π c) ≤ fieldOfModuli K L c :=
  fixedField_le (moduliStabilizer_le_of_equivariant hπ c)

variable {K L} in
/-- If an `(L ≃ₐ[K] L)`-equivariant map `π : M₁ → M₂` is injective on the `(L ≃ₐ[K] L)`-orbit of
`c`, then `π c` and `c` have the exact same moduli stabilizer. -/
theorem moduliStabilizer_eq_of_injOn_orbit {M₁ M₂ : Type*}
    [MulAction (L ≃ₐ[K] L) M₁] [MulAction (L ≃ₐ[K] L) M₂]
    {π : M₁ → M₂} (hπ : ∀ (σ : L ≃ₐ[K] L) (x : M₁), π (σ • x) = σ • π x) {c : M₁}
    (hinj : Set.InjOn π (MulAction.orbit (L ≃ₐ[K] L) c)) :
    moduliStabilizer K L (π c) = moduliStabilizer K L c := by
  refine le_antisymm (fun σ hσ ↦ ?_) (moduliStabilizer_le_of_equivariant hπ c)
  rw [mem_moduliStabilizer_iff] at hσ ⊢
  apply hinj (MulAction.mem_orbit _ σ) (MulAction.mem_orbit_self c)
  rw [hπ, hσ]

variable {K L} in
/-- If an `(L ≃ₐ[K] L)`-equivariant map `π : M₁ → M₂` is injective on the `(L ≃ₐ[K] L)`-orbit of
`c`, then `fieldOfModuli K L (π c) = fieldOfModuli K L c`. -/
theorem fieldOfModuli_eq_of_injOn_orbit {M₁ M₂ : Type*}
    [MulAction (L ≃ₐ[K] L) M₁] [MulAction (L ≃ₐ[K] L) M₂]
    {π : M₁ → M₂} (hπ : ∀ (σ : L ≃ₐ[K] L) (x : M₁), π (σ • x) = σ • π x) {c : M₁}
    (hinj : Set.InjOn π (MulAction.orbit (L ≃ₐ[K] L) c)) :
    fieldOfModuli K L (π c) = fieldOfModuli K L c := by
  rw [fieldOfModuli_def, fieldOfModuli_def, moduliStabilizer_eq_of_injOn_orbit hπ hinj]

variable {K L} in
/-- **Minimality of the field of moduli**: for any intermediate field `E` of `L / K` such that
`L / E` is Galois (with no assumption on `L / K`), if `E` stabilizes `c` then
`fieldOfModuli K L c ≤ E`. -/
theorem fieldOfModuli_le_of_stabilizesModuliClass {E : IntermediateField K L} [IsGalois E L]
    {c : M} (hE : E.StabilizesModuliClass c) :
    fieldOfModuli K L c ≤ E :=
  (fixedField_le (stabilizesModuliClass_iff_fixingSubgroup_le.mp hE)).trans
    (fixedField_fixingSubgroup E).le

/-- For the tautological Galois action of `L ≃ₐ[K] L` on `L`, when `L / K` is Galois the field of
moduli of an element `x : L` is the simple extension `K⟮x⟯`. -/
theorem fieldOfModuli_self_eq_adjoin_simple [IsGalois K L] (x : L) :
    fieldOfModuli K L x = K⟮x⟯ := by
  rw [fieldOfModuli_def, moduliStabilizer_def, fixedField_stabilizer_eq_adjoin_simple]

end General

section FiniteExtension

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
variable {M : Type*} [MulAction (L ≃ₐ[K] L) M]

/-- Over a finite-dimensional extension `L / K`, the fixing subgroup of `fieldOfModuli K L c` is
exactly `moduliStabilizer K L c`. -/
@[simp, grind =] theorem fixingSubgroup_fieldOfModuli (c : M) :
    (fieldOfModuli K L c).fixingSubgroup = moduliStabilizer K L c := by
  rw [fieldOfModuli_def, fixingSubgroup_fixedField]

/-- Over a finite-dimensional extension `L / K`, the field of moduli `fieldOfModuli K L c` always
stabilizes `c`. -/
theorem stabilizesModuliClass_fieldOfModuli (c : M) :
    (fieldOfModuli K L c).StabilizesModuliClass c := by
  rw [stabilizesModuliClass_iff_fixingSubgroup_le, fixingSubgroup_fieldOfModuli]

/-- Over a finite-dimensional extension `L / K`, `L` is Galois over `fieldOfModuli K L c`. -/
instance instIsGaloisFieldOfModuli (c : M) :
    IsGalois (fieldOfModuli K L c) L :=
  IsGalois.of_fixed_field L (moduliStabilizer K L c)

/-- Over a finite-dimensional extension `L / K`, `fieldOfModuli K L c` is finite-dimensional over
`K`. -/
scoped instance instFiniteDimensionalFieldOfModuli (c : M) :
    FiniteDimensional K (fieldOfModuli K L c) :=
  inferInstance

variable {K L} in
/-- Over a finite-dimensional extension `L / K`, for any intermediate field `E` with `L / E`
Galois, `fieldOfModuli K L c ≤ E` holds if and only if `E` stabilizes `c`. -/
theorem fieldOfModuli_le_iff_stabilizesModuliClass {E : IntermediateField K L}
    [IsGalois E L] {c : M} :
    fieldOfModuli K L c ≤ E ↔ E.StabilizesModuliClass c := by
  refine ⟨fun hle ↦ stabilizesModuliClass_iff_fixingSubgroup_le.mpr ?_,
    fieldOfModuli_le_of_stabilizesModuliClass⟩
  exact (fixingSubgroup_antitone hle).trans (fixingSubgroup_fieldOfModuli K L c).le

end FiniteExtension

section FiniteGalois

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
variable {M : Type*} [MulAction (L ≃ₐ[K] L) M]

variable {K L} in
/-- In a finite Galois extension `L / K`, an arbitrary intermediate field `E` contains
`fieldOfModuli K L c` if and only if `E` stabilizes `c`. -/
theorem fieldOfModuli_le_iff_stabilizesModuliClass_of_isGalois
    {E : IntermediateField K L} {c : M} :
    fieldOfModuli K L c ≤ E ↔ E.StabilizesModuliClass c :=
  fieldOfModuli_le_iff_stabilizesModuliClass

/-- **Finite Galois degree law (index form)**: when `L / K` is finite Galois, the degree
`[M_{L/K}(c) : K]` equals the subgroup index `(moduliStabilizer K L c).index`. -/
theorem finrank_fieldOfModuli_eq_index (c : M) :
    Module.finrank K (fieldOfModuli K L c) = (moduliStabilizer K L c).index := by
  rw [finrank_eq_fixingSubgroup_index, fixingSubgroup_fieldOfModuli]

/-- **Finite Galois degree law (orbit form)**: when `L / K` is finite Galois, the degree
`[M_{L/K}(c) : K]` equals the cardinality of the Galois orbit of `c`. -/
theorem finrank_fieldOfModuli_eq_card_orbit (c : M) :
    Module.finrank K (fieldOfModuli K L c) = Nat.card (MulAction.orbit (L ≃ₐ[K] L) c) := by
  rw [finrank_fieldOfModuli_eq_index, moduliStabilizer_def, MulAction.index_stabilizer,
    Nat.card_coe_set_eq]

end FiniteGalois

end IntermediateField

/-! ### 2. Non-Abelian Galois `1`-Cocycles, `H¹(G, A)`, and Dèbes–Douai `2`-Cocycle Obstructions -/

namespace MulDistribMulAction

section NonabelianOneCocycle

variable (G A : Type*) [Group G] [Group A] [MulDistribMulAction G A]

/-- A **non-abelian `1`-cocycle** (crossed homomorphism) from a group `G` to a (not necessarily
abelian) `G`-group `A` is a map `f : G → A` satisfying `f (σ * τ) = f σ * (σ • f τ)` for all
`σ, τ : G`. -/
@[ext]
structure NonabelianOneCocycle where
  /-- Underlying `1`-cochain `G → A`. -/
  toFun : G → A
  /-- Non-abelian `1`-cocycle law `f (σ * τ) = f σ * (σ • f τ)`. -/
  map_mul' : ∀ σ τ : G, toFun (σ * τ) = toFun σ * (σ • toFun τ)

namespace NonabelianOneCocycle

variable {G A}

/-- Coercion of a non-abelian `1`-cocycle to its underlying function `G → A`. -/
instance instFunLike : FunLike (NonabelianOneCocycle G A) G A where
  coe := toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

/-- Coercing a `NonabelianOneCocycle` constructed from `f` recovers the underlying function `f`. -/
@[simp, grind =] theorem coe_mk (f : G → A) (hf : ∀ σ τ : G, f (σ * τ) = f σ * (σ • f τ)) :
    ⇑(⟨f, hf⟩ : NonabelianOneCocycle G A) = f := rfl

/-- Evaluation of a `NonabelianOneCocycle` constructed from `f` at `σ : G`. -/
@[simp, grind =]
theorem mk_apply (f : G → A) (hf : ∀ σ τ : G, f (σ * τ) = f σ * (σ • f τ)) (σ : G) :
    (⟨f, hf⟩ : NonabelianOneCocycle G A) σ = f σ := rfl

/-- Multiplicative `1`-cocycle identity `f (σ * τ) = f σ * (σ • f τ)`. -/
theorem map_mul (f : NonabelianOneCocycle G A) (σ τ : G) :
    f (σ * τ) = f σ * (σ • f τ) :=
  f.map_mul' σ τ

/-- Every non-abelian `1`-cocycle sends `1 : G` to `1 : A`. -/
@[simp, grind =] theorem map_one (f : NonabelianOneCocycle G A) : f 1 = 1 := by
  simpa using f.map_mul 1 1

/-- Inversion formula for a non-abelian `1`-cocycle: `f σ⁻¹ = (σ⁻¹ • f σ)⁻¹`. -/
theorem map_inv (f : NonabelianOneCocycle G A) (σ : G) :
    f σ⁻¹ = (σ⁻¹ • f σ)⁻¹ := by
  have h := f.map_mul σ⁻¹ σ
  rw [inv_mul_cancel, map_one, eq_comm, mul_eq_one_iff_eq_inv] at h
  exact h

/-- The trivial `1`-cocycle sending every element of `G` to `1 : A`. -/
instance instOne : One (NonabelianOneCocycle G A) where
  one := ⟨fun _ ↦ 1, fun _ _ ↦ by simp⟩

/-- Pointedness of `NonabelianOneCocycle G A` at the trivial `1`-cocycle `1`. -/
instance instInhabited : Inhabited (NonabelianOneCocycle G A) where
  default := 1

/-- The trivial `1`-cocycle evaluates to `1` at every `σ : G`. -/
@[simp, grind =] theorem one_apply (σ : G) : (1 : NonabelianOneCocycle G A) σ = 1 := rfl

/-- Two non-abelian `1`-cocycles `f, f'` are **cohomologous** if there exists `a : A` such that
`f' σ = a⁻¹ * f σ * (σ • a)` for all `σ : G`. -/
@[expose] def Cohomologous (f f' : NonabelianOneCocycle G A) : Prop :=
  ∃ a : A, ∀ σ : G, f' σ = a⁻¹ * f σ * (σ • a)

/-- Explicit coboundary characterization of `NonabelianOneCocycle.Cohomologous`. -/
@[grind =] theorem cohomologous_iff {f f' : NonabelianOneCocycle G A} :
    Cohomologous f f' ↔ ∃ a : A, ∀ σ : G, f' σ = a⁻¹ * f σ * (σ • a) := Iff.rfl

/-- Reflexivity of `Cohomologous`. -/
theorem cohomologous_refl (f : NonabelianOneCocycle G A) : Cohomologous f f :=
  ⟨1, fun _ ↦ by simp⟩

/-- Symmetry of `Cohomologous`. -/
theorem cohomologous_symm {f f' : NonabelianOneCocycle G A} (h : Cohomologous f f') :
    Cohomologous f' f := by
  rcases h with ⟨a, ha⟩
  exact ⟨a⁻¹, fun σ ↦ by simp [ha σ, mul_assoc]⟩

/-- Transitivity of `Cohomologous`. -/
theorem cohomologous_trans {f f' f'' : NonabelianOneCocycle G A}
    (h₁ : Cohomologous f f') (h₂ : Cohomologous f' f'') :
    Cohomologous f f'' := by
  rcases h₁ with ⟨a, ha⟩
  rcases h₂ with ⟨b, hb⟩
  exact ⟨a * b, fun σ ↦ by simp [ha σ, hb σ, mul_assoc, smul_mul']⟩

/-- The twist `σ ↦ a⁻¹ * f σ * (σ • a)` of a non-abelian `1`-cocycle `f` by an element `a : A`. -/
@[expose] def twist (f : NonabelianOneCocycle G A) (a : A) : NonabelianOneCocycle G A where
  toFun σ := a⁻¹ * f σ * (σ • a)
  map_mul' σ τ := by
    simp only [f.map_mul, mul_smul, smul_mul', smul_inv', mul_assoc, mul_inv_cancel_left]

/-- Evaluation formula for `f.twist a` at `σ : G`. -/
@[simp, grind =] theorem twist_apply (f : NonabelianOneCocycle G A) (a : A) (σ : G) :
    f.twist a σ = a⁻¹ * f σ * (σ • a) := rfl

/-- Twisting a non-abelian `1`-cocycle by `1 : A` leaves it unchanged. -/
@[simp, grind =] theorem twist_one (f : NonabelianOneCocycle G A) : f.twist 1 = f :=
  DFunLike.ext _ _ fun σ ↦ by simp

/-- Twisting twice composes via multiplication in `A`. -/
theorem twist_twist (f : NonabelianOneCocycle G A) (a b : A) :
    (f.twist a).twist b = f.twist (a * b) :=
  DFunLike.ext _ _ fun σ ↦ by simp [mul_assoc, smul_mul']

/-- Every cocycle is cohomologous to its twist by `a : A`. -/
theorem cohomologous_twist (f : NonabelianOneCocycle G A) (a : A) :
    Cohomologous f (f.twist a) :=
  ⟨a, fun _ ↦ rfl⟩

variable (G A) in
/-- Setoid of non-abelian `1`-cocycles modulo `Cohomologous`. -/
@[expose] def cohomologousSetoid : Setoid (NonabelianOneCocycle G A) where
  r := Cohomologous
  iseqv := ⟨cohomologous_refl, cohomologous_symm, cohomologous_trans⟩

/-- Group homomorphism `G →* A ⋊ G` sending `σ` to `(f σ, σ)` associated to a `1`-cocycle `f`. -/
@[expose] def toSemidirectSection (f : NonabelianOneCocycle G A) :
    G →* A ⋊[MulDistribMulAction.toMulAut G A] G where
  toFun σ := ⟨f σ, σ⟩
  map_one' := by ext <;> simp
  map_mul' σ τ := by ext <;> simp [f.map_mul]

/-- Evaluation of the semidirect-product section `f.toSemidirectSection` at `σ : G`. -/
@[simp, grind =] theorem toSemidirectSection_apply (f : NonabelianOneCocycle G A) (σ : G) :
    f.toSemidirectSection σ = ⟨f σ, σ⟩ := rfl

/-- `f.toSemidirectSection` is a right inverse (section) of `SemidirectProduct.rightHom`. -/
@[simp, grind =] theorem rightHom_comp_toSemidirectSection (f : NonabelianOneCocycle G A) :
    SemidirectProduct.rightHom.comp f.toSemidirectSection = MonoidHom.id G := by
  ext σ
  rfl

/-- Non-abelian `1`-cocycle extracted from the left component of a homomorphic section of
`SemidirectProduct.rightHom : A ⋊ G →* G`. -/
@[expose] def ofSemidirectSection
    (s : { s : G →* A ⋊[MulDistribMulAction.toMulAut G A] G //
      SemidirectProduct.rightHom.comp s = MonoidHom.id G }) :
    NonabelianOneCocycle G A where
  toFun σ := (s.val σ).left
  map_mul' σ τ := by
    have hs : ∀ g : G, (s.val g).right = g := fun g ↦ DFunLike.congr_fun s.property g
    have hmul := congrArg SemidirectProduct.left (s.val.map_mul σ τ)
    simp only [SemidirectProduct.mul_left, MulDistribMulAction.toMulAut_apply,
      MulDistribMulAction.toMulEquiv_apply, hs σ] at hmul
    exact hmul

/-- Evaluation of the `1`-cocycle `ofSemidirectSection s` at `σ : G`. -/
@[simp, grind =] theorem ofSemidirectSection_apply
    (s : { s : G →* A ⋊[MulDistribMulAction.toMulAut G A] G //
      SemidirectProduct.rightHom.comp s = MonoidHom.id G }) (σ : G) :
    ofSemidirectSection s σ = (s.val σ).left := rfl

variable (G A) in
/-- **Semidirect section equivalence**: non-abelian `1`-cocycles `G → A` are in canonical bijection
with group homomorphisms `s : G →* A ⋊ G` splitting `SemidirectProduct.rightHom`. -/
@[expose] def semidirectSectionEquiv :
    NonabelianOneCocycle G A ≃
      { s : G →* A ⋊[MulDistribMulAction.toMulAut G A] G //
        SemidirectProduct.rightHom.comp s = MonoidHom.id G } where
  toFun f := ⟨f.toSemidirectSection, f.rightHom_comp_toSemidirectSection⟩
  invFun := ofSemidirectSection
  left_inv f := by
    ext σ
    rfl
  right_inv s := by
    ext σ
    · rfl
    · exact (DFunLike.congr_fun s.property σ).symm

/-- The underlying homomorphism of `semidirectSectionEquiv G A f` is `f.toSemidirectSection`. -/
@[simp, grind =] theorem coe_semidirectSectionEquiv_apply (f : NonabelianOneCocycle G A) :
    ((semidirectSectionEquiv G A f).val : G →* A ⋊[MulDistribMulAction.toMulAut G A] G) =
      f.toSemidirectSection := rfl

/-- Evaluation of the inverse equivalence `(semidirectSectionEquiv G A).symm s` at `σ : G`. -/
@[simp, grind =] theorem semidirectSectionEquiv_symm_apply
    (s : { s : G →* A ⋊[MulDistribMulAction.toMulAut G A] G //
      SemidirectProduct.rightHom.comp s = MonoidHom.id G }) (σ : G) :
    (semidirectSectionEquiv G A).symm s σ = (s.val σ).left := rfl

end NonabelianOneCocycle

end NonabelianOneCocycle

/-- The **first non-abelian cohomology pointed set** `H¹(G, A)`, defined as the quotient of
`NonabelianOneCocycle G A` by `Cohomologous`, pointed at the class of the trivial cocycle `1`. -/
@[expose] def NonabelianH1 (G A : Type*) [Group G] [Group A] [MulDistribMulAction G A] : Type _ :=
  Quotient (NonabelianOneCocycle.cohomologousSetoid G A)

namespace NonabelianH1

variable {G A : Type*} [Group G] [Group A] [MulDistribMulAction G A]

/-- Cohomology class `[f] ∈ H¹(G, A)` of a non-abelian `1`-cocycle `f`. -/
@[expose] def mk (f : NonabelianOneCocycle G A) : NonabelianH1 G A :=
  Quotient.mk (NonabelianOneCocycle.cohomologousSetoid G A) f

/-- Surjectivity of the quotient projection `NonabelianH1.mk`. -/
theorem mk_surjective : Function.Surjective (mk : NonabelianOneCocycle G A → NonabelianH1 G A) :=
  Quotient.mk_surjective

/-- Basepoint of `NonabelianH1 G A`, given by the class of the trivial `1`-cocycle `1`. -/
instance instOne : One (NonabelianH1 G A) where
  one := mk 1

/-- `NonabelianH1 G A` is inhabited by its basepoint `1`. -/
instance instInhabited : Inhabited (NonabelianH1 G A) where
  default := 1

/-- Definitional unfolding of `(1 : NonabelianH1 G A)`. -/
theorem one_def : (1 : NonabelianH1 G A) = mk 1 := rfl

/-- The cohomology class of the trivial `1`-cocycle `1` is the basepoint `1 : NonabelianH1 G A`. -/
@[simp, grind =] theorem mk_one : mk (1 : NonabelianOneCocycle G A) = 1 := rfl

/-- Two `1`-cocycles have the same class in `NonabelianH1 G A` iff they are cohomologous. -/
@[simp, grind =] theorem mk_eq_mk_iff {f f' : NonabelianOneCocycle G A} :
    mk f = mk f' ↔ NonabelianOneCocycle.Cohomologous f f' :=
  Quotient.eq

/-- A non-abelian `1`-cocycle represents the trivial class in `H¹(G, A)` if and only if it is a
non-abelian `1`-coboundary `σ ↦ a⁻¹ * (σ • a)`. -/
theorem mk_eq_one_iff {f : NonabelianOneCocycle G A} :
    mk f = 1 ↔ ∃ a : A, ∀ σ : G, f σ = a⁻¹ * (σ • a) := by
  rw [one_def, eq_comm, mk_eq_mk_iff, NonabelianOneCocycle.cohomologous_iff]
  simp

/-- Twisting a `1`-cocycle by `a : A` does not change its cohomology class in `H¹(G, A)`. -/
@[simp, grind =] theorem mk_twist (f : NonabelianOneCocycle G A) (a : A) :
    mk (f.twist a) = mk f :=
  (Quotient.sound (f.cohomologous_twist a)).symm

/-- Non-trivial `1`-cocycle `ConjAct ℤˣ → ℤˣ` sending `g` to `ConjAct.ofConjAct g` under the
conjugation action on `ℤˣ`. -/
@[expose] def conjActUnitsIntCocycle : NonabelianOneCocycle (ConjAct ℤˣ) ℤˣ where
  toFun := ConjAct.ofConjAct
  map_mul' g h := by
    rw [map_mul, ConjAct.smul_def, mul_right_comm, mul_inv_cancel, one_mul]

/-- Evaluation of `conjActUnitsIntCocycle` at `g : ConjAct ℤˣ`. -/
@[simp, grind =] theorem conjActUnitsIntCocycle_apply (g : ConjAct ℤˣ) :
    conjActUnitsIntCocycle g = ConjAct.ofConjAct g := rfl

/-- Negative witness for `Cohomologous`: `conjActUnitsIntCocycle` is not cohomologous to `1`. -/
theorem not_cohomologous_one_conjActUnitsIntCocycle :
    ¬ NonabelianOneCocycle.Cohomologous 1 conjActUnitsIntCocycle := by
  rintro ⟨a, ha⟩
  have h1 := ha (ConjAct.toConjAct (-1 : ℤˣ))
  rw [conjActUnitsIntCocycle_apply, ConjAct.ofConjAct_toConjAct,
    NonabelianOneCocycle.one_apply, mul_one, ConjAct.smul_def,
    ConjAct.ofConjAct_toConjAct, mul_right_comm, mul_inv_cancel, one_mul, inv_mul_cancel] at h1
  exact absurd (congrArg Units.val h1) (by decide)

/-- Non-triviality witness for `NonabelianH1`: `NonabelianH1 (ConjAct ℤˣ) ℤˣ` has at least two
distinct cohomology classes. -/
scoped instance instNontrivialNonabelianH1ConjActUnitsInt :
    Nontrivial (NonabelianH1 (ConjAct ℤˣ) ℤˣ) :=
  ⟨⟨1, mk conjActUnitsIntCocycle, fun h ↦
    not_cohomologous_one_conjActUnitsIntCocycle (mk_eq_mk_iff.mp h)⟩⟩

end NonabelianH1

section DebesDouai

variable {G A : Type*} [Group G] [Group A] [MulDistribMulAction G A]

/-- The **Dèbes–Douai `2`-cochain defect** `δ_f(σ, τ) = f(σ) · (σ • f(τ)) · f(σ τ)⁻¹` measuring the
failure of a `1`-cochain `f : G → A` to satisfy the non-abelian `1`-cocycle law. -/
@[expose] def debesDouaiDefect (f : G → A) (σ τ : G) : A :=
  f σ * (σ • f τ) * (f (σ * τ))⁻¹

/-- Definitional unfolding of `MulDistribMulAction.debesDouaiDefect`. -/
theorem debesDouaiDefect_def (f : G → A) (σ τ : G) :
    debesDouaiDefect f σ τ = f σ * (σ • f τ) * (f (σ * τ))⁻¹ := rfl

/-- The Dèbes–Douai defect of the underlying cochain of any `NonabelianOneCocycle` is `1`. -/
@[simp, grind =] theorem debesDouaiDefect_coe (c : NonabelianOneCocycle G A) (σ τ : G) :
    debesDouaiDefect (⇑c) σ τ = 1 := by
  rw [debesDouaiDefect_def, c.map_mul, mul_inv_cancel]

/-- A `1`-cochain `f : G → A` has vanishing Dèbes–Douai defect everywhere if and only if `f` is the
underlying map of a non-abelian `1`-cocycle. -/
theorem forall_debesDouaiDefect_eq_one_iff {f : G → A} :
    (∀ σ τ : G, debesDouaiDefect f σ τ = 1) ↔
      ∃ c : NonabelianOneCocycle G A, ⇑c = f := by
  constructor
  · intro hf
    refine ⟨⟨f, fun σ τ ↦ ?_⟩, rfl⟩
    have h := hf σ τ
    rw [debesDouaiDefect_def, mul_inv_eq_one] at h
    exact h.symm
  · rintro ⟨c, rfl⟩ σ τ
    exact debesDouaiDefect_coe c σ τ

/-- The **`f`-twisted action** `σ̃_f(x) = f(σ) · (σ • x) · f(σ)⁻¹` associated to a `1`-cochain
`f : G → A`. -/
@[expose] def twistedConj (f : G → A) (σ : G) (x : A) : A :=
  f σ * (σ • x) * (f σ)⁻¹

/-- Definitional unfolding of `MulDistribMulAction.twistedConj`. -/
theorem twistedConj_def (f : G → A) (σ : G) (x : A) :
    twistedConj f σ x = f σ * (σ • x) * (f σ)⁻¹ := rfl

/-- For every `1`-cochain `f` and `σ : G`, `twistedConj f σ` fixes `1 : A`. -/
@[simp, grind =] theorem twistedConj_one (f : G → A) (σ : G) :
    twistedConj f σ 1 = 1 := by
  simp [twistedConj_def]

/-- For each `σ : G`, `twistedConj f σ` preserves multiplication on `A`. -/
theorem twistedConj_mul (f : G → A) (σ : G) (x y : A) :
    twistedConj f σ (x * y) = twistedConj f σ x * twistedConj f σ y := by
  simp only [twistedConj_def, smul_mul']
  group

/-- **Giraud–Dèbes–Douai Non-Abelian `2`-Cocycle Identity**: for any `1`-cochain `f : G → A` and
all `σ, τ, ρ : G`,
`twistedConj f σ (debesDouaiDefect f τ ρ) * debesDouaiDefect f σ (τ * ρ) =
  debesDouaiDefect f σ τ * debesDouaiDefect f (σ * τ) ρ`. -/
theorem twistedConj_debesDouaiDefect_mul (f : G → A) (σ τ ρ : G) :
    twistedConj f σ (debesDouaiDefect f τ ρ) * debesDouaiDefect f σ (τ * ρ) =
      debesDouaiDefect f σ τ * debesDouaiDefect f (σ * τ) ρ := by
  simp only [twistedConj_def, debesDouaiDefect_def, smul_mul', smul_inv', mul_smul]
  group

/-- **Weil Rigidity (defect vanishing)**: when the automorphism group `A` is trivial
(`[Subsingleton A]`), every `1`-cochain `f : G → A` has vanishing Dèbes–Douai defect. -/
theorem debesDouaiDefect_eq_one_of_subsingleton [Subsingleton A] (f : G → A) (σ τ : G) :
    debesDouaiDefect f σ τ = 1 :=
  Subsingleton.elim _ _

/-- **Weil Rigidity (unique cocycle lift)**: when `[Subsingleton A]`, every `1`-cochain `f : G → A`
lifts uniquely to a `NonabelianOneCocycle G A`. -/
theorem existsUnique_nonabelianOneCocycle_of_subsingleton [Subsingleton A] (f : G → A) :
    ∃! c : NonabelianOneCocycle G A, ⇑c = f := by
  refine ⟨⟨f, fun _ _ ↦ Subsingleton.elim _ _⟩, rfl, fun c _ ↦ ?_⟩
  ext σ
  exact Subsingleton.elim _ _

/-- When `[Subsingleton A]`, `NonabelianOneCocycle G A` is a subsingleton. -/
instance instSubsingletonNonabelianOneCocycle [Subsingleton A] :
    Subsingleton (NonabelianOneCocycle G A) where
  allEq _ _ := by
    ext _
    exact Subsingleton.elim _ _

/-- When `[Subsingleton A]`, `NonabelianOneCocycle G A` has a unique element `1`. -/
instance instUniqueNonabelianOneCocycle [Subsingleton A] :
    Unique (NonabelianOneCocycle G A) where
  default := 1
  uniq _ := Subsingleton.elim _ _

/-- **Weil Rigidity (`H¹` triviality)**: when `[Subsingleton A]`, `NonabelianH1 G A` is a
subsingleton. -/
instance instSubsingletonNonabelianH1 [Subsingleton A] :
    Subsingleton (NonabelianH1 G A) where
  allEq x y :=
    Quotient.inductionOn₂ x y fun c₁ c₂ ↦
      congrArg NonabelianH1.mk (Subsingleton.elim c₁ c₂)

/-- **Weil Rigidity (`H¹` uniqueness)**: when `[Subsingleton A]`, `NonabelianH1 G A` consists of the
unique basepoint `1`. -/
instance instUniqueNonabelianH1 [Subsingleton A] :
    Unique (NonabelianH1 G A) where
  default := 1
  uniq _ := Subsingleton.elim _ _

end DebesDouai

section AbelianObstruction

variable {G C : Type*} [Group G] [CommGroup C] [MulDistribMulAction G C]

/-- On a commutative coefficient group `C`, `twistedConj f σ` coincides with the untwisted
`G`-action `σ • -`. -/
@[simp, grind =] theorem twistedConj_eq_smul (f : G → C) (σ : G) (x : C) :
    twistedConj f σ x = σ • x := by
  rw [twistedConj_def, mul_right_comm, mul_inv_cancel, one_mul]

/-- **Abelian Dèbes–Douai `2`-cocycle identity**: when `C` is commutative, `debesDouaiDefect f`
satisfies the untwisted `2`-cocycle equation
`(σ • debesDouaiDefect f τ ρ) * debesDouaiDefect f σ (τ * ρ) =
  debesDouaiDefect f σ τ * debesDouaiDefect f (σ * τ) ρ`. -/
theorem smul_debesDouaiDefect_mul (f : G → C) (σ τ ρ : G) :
    (σ • debesDouaiDefect f τ ρ) * debesDouaiDefect f σ (τ * ρ) =
      debesDouaiDefect f σ τ * debesDouaiDefect f (σ * τ) ρ := by
  rw [← twistedConj_eq_smul f, twistedConj_debesDouaiDefect_mul]

/-- **Abelian cochain-shift formula**: for `1`-cochains `f, b : G → C` into a commutative `G`-group
`C`, multiplying `f` by `b` multiplies `debesDouaiDefect f` by the `2`-coboundary of `b`. -/
theorem debesDouaiDefect_mul (f b : G → C) (σ τ : G) :
    debesDouaiDefect (fun ρ ↦ f ρ * b ρ) σ τ =
      debesDouaiDefect f σ τ * (b σ * (σ • b τ) * (b (σ * τ))⁻¹) := by
  simp only [debesDouaiDefect_def, smul_mul', mul_inv_rev, mul_assoc, mul_left_comm, mul_comm]

/-- **Abelian `H²` coboundary criterion**: a `1`-cochain `f : G → C` into a commutative `G`-group
can be modified by some `1`-cochain `b : G → C` into a `1`-cocycle if and only if
`debesDouaiDefect f` is the inverse `2`-coboundary `(b σ)⁻¹ * (σ • b τ)⁻¹ * b (σ * τ)`. -/
theorem exists_mul_debesDouaiDefect_eq_one_iff (f : G → C) :
    (∃ b : G → C, ∀ σ τ : G, debesDouaiDefect (fun ρ ↦ f ρ * b ρ) σ τ = 1) ↔
      ∃ b : G → C, ∀ σ τ : G, debesDouaiDefect f σ τ = (b σ)⁻¹ * (σ • b τ)⁻¹ * b (σ * τ) := by
  refine exists_congr fun b ↦ forall₂_congr fun σ τ ↦ ?_
  rw [debesDouaiDefect_mul, mul_eq_one_iff_eq_inv]
  simp only [mul_inv_rev, inv_inv]
  exact ⟨fun h ↦ by rw [h]; ac_rfl, fun h ↦ by rw [h]; ac_rfl⟩

end AbelianObstruction

end MulDistribMulAction

/-! ### 3. Arithmetic Witnesses over `ℚ` and `ℚ(i)` and Pointless-Conic Norm Obstruction -/

namespace QuadraticAlgebra

/-- The **Gaussian rationals** `ℚ(i) = ℚ[X]/(X² + 1)`, modeled canonically as the quadratic algebra
`QuadraticAlgebra ℚ (-1) 0` with generator `ω` satisfying `ω² = -1`. -/
abbrev GaussianRat : Type :=
  QuadraticAlgebra ℚ (-1) 0

/-- `-1` is not a square in `ℚ`, equipping `GaussianRat` with its canonical `Field` instance. -/
scoped instance instFactNotIsSquareNegOneRat : Fact (¬ IsSquare (-1 : ℚ)) :=
  ⟨fun ⟨r, hr⟩ ↦ by nlinarith [sq_nonneg r]⟩

/-- Decidable equality on `GaussianRat ≃ₐ[ℚ] GaussianRat`, determined by evaluation on the
generator `ω`. -/
scoped instance instDecidableEqGaussianRatAut : DecidableEq (GaussianRat ≃ₐ[ℚ] GaussianRat) :=
  fun σ τ ↦ decidable_of_iff (σ (ω : GaussianRat) = τ (ω : GaussianRat))
    ⟨fun h ↦ AlgEquiv.coe_toAlgHom_injective (algHom_ext h), fun h ↦ DFunLike.congr_fun h _⟩

/-- The defining relation `ω² = -1` in `GaussianRat`. -/
@[grind =] theorem omega_sq_gaussianRat : (ω : GaussianRat) ^ 2 = -1 := by
  rw [sq, omega_mul_omega_eq_add]
  simp

/-- The degree `[ℚ(i) : ℚ]` equals `2`. -/
@[grind =] theorem finrank_gaussianRat : Module.finrank ℚ GaussianRat = 2 :=
  finrank_eq_two (-1 : ℚ) 0

/-- Complex conjugation `starAlgEquiv` on `GaussianRat` is distinct from the identity `1`. -/
theorem starAlgEquiv_gaussianRat_ne_one :
    (starAlgEquiv : GaussianRat ≃ₐ[ℚ] GaussianRat) ≠ 1 := by
  intro h
  have him : (starAlgEquiv (ω : GaussianRat)).im =
      ((1 : GaussianRat ≃ₐ[ℚ] GaussianRat) (ω : GaussianRat)).im :=
    congrArg im (DFunLike.congr_fun h ω)
  simp [starAlgEquiv] at him
  norm_num at him

/-- Complex conjugation `starAlgEquiv` on `GaussianRat` is an involution in the Galois group. -/
@[grind =] theorem starAlgEquiv_gaussianRat_mul_self :
    (starAlgEquiv : GaussianRat ≃ₐ[ℚ] GaussianRat) * starAlgEquiv = 1 := by
  ext z <;> simp [starAlgEquiv]

/-- Every `ℚ`-automorphism of `GaussianRat` is either `1` or complex conjugation `starAlgEquiv`. -/
theorem gaussianRat_aut_eq_one_or_starAlgEquiv (σ : GaussianRat ≃ₐ[ℚ] GaussianRat) :
    σ = 1 ∨ σ = starAlgEquiv := by
  have hω : σ (ω : GaussianRat) ^ 2 = -1 := by
    rw [← map_pow, omega_sq_gaussianRat, map_neg, map_one]
  have hsq : (σ (ω : GaussianRat) - ω) * (σ (ω : GaussianRat) + ω) = 0 := by
    linear_combination hω - omega_sq_gaussianRat
  rcases mul_eq_zero.mp hsq with hpos | hneg
  · left
    apply AlgEquiv.coe_toAlgHom_injective
    apply algHom_ext
    simpa using sub_eq_zero.mp hpos
  · right
    apply AlgEquiv.coe_toAlgHom_injective
    apply algHom_ext
    change σ (ω : GaussianRat) = star (ω : GaussianRat)
    rw [eq_neg_of_add_eq_zero_left hneg]
    ext <;> simp

private theorem fixedField_top_gaussianRat :
    IntermediateField.fixedField (⊤ : Subgroup (GaussianRat ≃ₐ[ℚ] GaussianRat)) = ⊥ := by
  ext z
  rw [IntermediateField.mem_fixedField_iff, IntermediateField.mem_bot]
  refine ⟨fun hz ↦ ?_, fun ⟨q, hq⟩ σ _ ↦ hq ▸ σ.commutes q⟩
  have him : z.im = 0 := by
    have h1 : (star z).im = z.im := congrArg im (hz starAlgEquiv (Subgroup.mem_top _))
    simp at h1
    linarith
  exact ⟨z.re, by ext <;> simp [him]⟩

/-- `GaussianRat` is a Galois extension of `ℚ`. -/
scoped instance instIsGaloisGaussianRat : IsGalois ℚ GaussianRat := by
  have hgal : IsGalois
      (IntermediateField.fixedField (⊤ : Subgroup (GaussianRat ≃ₐ[ℚ] GaussianRat)))
      GaussianRat :=
    IsGalois.of_fixed_field GaussianRat (⊤ : Subgroup (GaussianRat ≃ₐ[ℚ] GaussianRat))
  rw [fixedField_top_gaussianRat] at hgal
  exact (isGalois_iff_isGalois_bot (F := ℚ) (E := GaussianRat)).mp hgal

/-- The moduli stabilizer in `Gal(ℚ(i)/ℚ)` of the imaginary unit `ω` is trivial. -/
@[grind =] theorem moduliStabilizer_omega_gaussianRat :
    IntermediateField.moduliStabilizer ℚ GaussianRat (ω : GaussianRat) = ⊥ := by
  ext σ
  rw [IntermediateField.mem_moduliStabilizer_iff, Subgroup.mem_bot]
  constructor
  · intro hσ
    rcases gaussianRat_aut_eq_one_or_starAlgEquiv σ with rfl | rfl
    · rfl
    · exfalso
      have him : (star (ω : GaussianRat)).im = (ω : GaussianRat).im := congrArg im hσ
      simp at him
      norm_num at him
  · rintro rfl
    rfl

/-- **Active degree-`2` field-of-moduli witness**: the field of moduli of `ω ∈ ℚ(i)` over `ℚ` is
the full top field `⊤` (`ℚ(i)`). -/
@[grind =] theorem fieldOfModuli_omega_gaussianRat :
    IntermediateField.fieldOfModuli ℚ GaussianRat (ω : GaussianRat) = ⊤ := by
  rw [IntermediateField.fieldOfModuli_def, moduliStabilizer_omega_gaussianRat,
    IntermediateField.fixedField_bot]

/-- The field of moduli of `ω ∈ ℚ(i)` has degree `2` over `ℚ`. -/
@[grind =] theorem finrank_fieldOfModuli_omega_gaussianRat :
    Module.finrank ℚ (IntermediateField.fieldOfModuli ℚ GaussianRat (ω : GaussianRat)) = 2 := by
  rw [fieldOfModuli_omega_gaussianRat, IntermediateField.finrank_top', finrank_gaussianRat]

/-- The moduli stabilizer in `Gal(ℚ(i)/ℚ)` of `(1 : GaussianRat)` is the whole Galois group `⊤`. -/
@[grind =] theorem moduliStabilizer_one_gaussianRat :
    IntermediateField.moduliStabilizer ℚ GaussianRat (1 : GaussianRat) = ⊤ := by
  ext σ
  simp

/-- **Degree-`1` field-of-moduli witness**: the field of moduli of `(1 : GaussianRat)` over `ℚ` is
the base field `⊥` (`ℚ`). -/
@[grind =] theorem fieldOfModuli_one_gaussianRat :
    IntermediateField.fieldOfModuli ℚ GaussianRat (1 : GaussianRat) = ⊥ := by
  rw [IntermediateField.fieldOfModuli_def, moduliStabilizer_one_gaussianRat,
    IsGalois.fixedField_top]

/-- The field of moduli of `(1 : GaussianRat)` has degree `1` over `ℚ`. -/
@[grind =] theorem finrank_fieldOfModuli_one_gaussianRat :
    Module.finrank ℚ (IntermediateField.fieldOfModuli ℚ GaussianRat (1 : GaussianRat)) = 1 := by
  rw [fieldOfModuli_one_gaussianRat, IntermediateField.finrank_bot]

/-- Positive witness for `StabilizesModuliClass`: the top intermediate field `⊤` stabilizes `ω`. -/
theorem stabilizesModuliClass_top_omega_gaussianRat :
    (⊤ : IntermediateField ℚ GaussianRat).StabilizesModuliClass (ω : GaussianRat) := by
  rw [← IntermediateField.fieldOfModuli_le_iff_stabilizesModuliClass_of_isGalois]
  exact le_top

/-- Negative witness for `StabilizesModuliClass`: the base intermediate field `⊥` (`ℚ`) does not
stabilize `ω`, since complex conjugation fixes `ℚ` pointwise while sending `ω` to `-ω ≠ ω`. -/
theorem not_stabilizesModuliClass_bot_omega_gaussianRat :
    ¬ (⊥ : IntermediateField ℚ GaussianRat).StabilizesModuliClass (ω : GaussianRat) := by
  rw [← IntermediateField.fieldOfModuli_le_iff_stabilizesModuliClass_of_isGalois,
    fieldOfModuli_omega_gaussianRat, top_le_iff]
  intro htop
  have hfin := congrArg (fun E : IntermediateField ℚ GaussianRat ↦ Module.finrank ℚ E) htop
  rw [IntermediateField.finrank_top', finrank_gaussianRat, IntermediateField.finrank_bot] at hfin
  omega

/-- Non-trivial `1`-cocycle from `Gal(ℚ(i)/ℚ)` to `GaussianRatˣ` sending `1 ↦ 1` and
`starAlgEquiv ↦ -1`. -/
@[expose] def signOneCocycleGaussianRat :
    MulDistribMulAction.NonabelianOneCocycle (GaussianRat ≃ₐ[ℚ] GaussianRat) GaussianRatˣ where
  toFun σ := if σ = 1 then 1 else -1
  map_mul' σ τ := by
    rcases gaussianRat_aut_eq_one_or_starAlgEquiv σ with rfl | rfl <;>
    rcases gaussianRat_aut_eq_one_or_starAlgEquiv τ with rfl | rfl <;>
    simp [starAlgEquiv_gaussianRat_ne_one, starAlgEquiv_gaussianRat_mul_self]

/-- Evaluating `signOneCocycleGaussianRat` at complex conjugation `starAlgEquiv` gives `-1`. -/
@[scoped simp, grind =] theorem signOneCocycleGaussianRat_starAlgEquiv :
    signOneCocycleGaussianRat (starAlgEquiv : GaussianRat ≃ₐ[ℚ] GaussianRat) = -1 := by
  simp [signOneCocycleGaussianRat, starAlgEquiv_gaussianRat_ne_one]

/-- Non-vacuity witness for `NonabelianOneCocycle`: `signOneCocycleGaussianRat` is a non-identity
`1`-cocycle from `Gal(ℚ(i)/ℚ)` to `GaussianRatˣ`. -/
theorem signOneCocycleGaussianRat_ne_one :
    signOneCocycleGaussianRat ≠ 1 := by
  intro h
  have hval := DFunLike.congr_fun h starAlgEquiv
  rw [signOneCocycleGaussianRat_starAlgEquiv,
    MulDistribMulAction.NonabelianOneCocycle.one_apply] at hval
  have h1 : (-1 : GaussianRat).re = (1 : GaussianRat).re :=
    congrArg re (congrArg Units.val hval)
  simp at h1
  norm_num at h1

/-- Positive witness for `Cohomologous` (Hilbert 90 on `ℚ(i) / ℚ`): `signOneCocycleGaussianRat` is
cohomologous to `1` via the imaginary unit `ω`, even though `signOneCocycleGaussianRat ≠ 1`. -/
theorem cohomologous_one_signOneCocycleGaussianRat :
    MulDistribMulAction.NonabelianOneCocycle.Cohomologous 1 signOneCocycleGaussianRat := by
  have hω0 : (ω : GaussianRat) ≠ 0 := by
    intro h0
    have him : (ω : GaussianRat).im = (0 : GaussianRat).im := congrArg im h0
    simp at him
  refine ⟨Units.mk0 (ω : GaussianRat) hω0, fun σ ↦ ?_⟩
  rcases gaussianRat_aut_eq_one_or_starAlgEquiv σ with rfl | rfl
  · simp
  · apply Units.ext
    rw [signOneCocycleGaussianRat_starAlgEquiv]
    change (-1 : GaussianRat) =
      (Units.mk0 (ω : GaussianRat) hω0 : GaussianRat)⁻¹ * 1 * star (ω : GaussianRat)
    have hmul : (ω : GaussianRat) * (-ω) = 1 := by linear_combination -omega_sq_gaussianRat
    rw [Units.val_mk0, inv_eq_of_mul_eq_one_right hmul, mul_one]
    ext <;> simp

/-- The normalized **pointless-conic `2`-cocycle** `c : Gal(ℚ(i)/ℚ) → Gal(ℚ(i)/ℚ) → GaussianRatˣ`
associated to the quaternion/conic obstruction `X² + Y² + Z² = 0`, taking the value `-1` when both
automorphisms are non-identity and `1` otherwise. -/
@[expose] def conicObstructionCocycle (σ τ : GaussianRat ≃ₐ[ℚ] GaussianRat) : GaussianRatˣ :=
  if σ = 1 ∨ τ = 1 then 1 else -1

/-- Definitional unfolding of `QuadraticAlgebra.conicObstructionCocycle`. -/
theorem conicObstructionCocycle_def (σ τ : GaussianRat ≃ₐ[ℚ] GaussianRat) :
    conicObstructionCocycle σ τ = if σ = 1 ∨ τ = 1 then 1 else -1 := rfl

/-- Normalization of `conicObstructionCocycle` on the left argument: `c(1, τ) = 1`. -/
@[scoped simp, grind =] theorem conicObstructionCocycle_one_left
    (τ : GaussianRat ≃ₐ[ℚ] GaussianRat) :
    conicObstructionCocycle 1 τ = 1 := by
  simp [conicObstructionCocycle_def]

/-- Normalization of `conicObstructionCocycle` on the right argument: `c(σ, 1) = 1`. -/
@[scoped simp, grind =] theorem conicObstructionCocycle_one_right
    (σ : GaussianRat ≃ₐ[ℚ] GaussianRat) :
    conicObstructionCocycle σ 1 = 1 := by
  simp [conicObstructionCocycle_def]

/-- Evaluating `conicObstructionCocycle` on `(starAlgEquiv, starAlgEquiv)` gives `-1`. -/
@[scoped simp, grind =] theorem conicObstructionCocycle_starAlgEquiv_self :
    conicObstructionCocycle starAlgEquiv starAlgEquiv = -1 := by
  simp [conicObstructionCocycle_def, starAlgEquiv_gaussianRat_ne_one]

/-- `conicObstructionCocycle` satisfies the `2`-cocycle identity
`(σ • c τ ρ) * c σ (τ * ρ) = c σ τ * c (σ * τ) ρ` on `Gal(ℚ(i)/ℚ)` with coefficients in
`GaussianRatˣ`. -/
theorem conicObstructionCocycle_cocycle (σ τ ρ : GaussianRat ≃ₐ[ℚ] GaussianRat) :
    (σ • conicObstructionCocycle τ ρ) * conicObstructionCocycle σ (τ * ρ) =
      conicObstructionCocycle σ τ * conicObstructionCocycle (σ * τ) ρ := by
  rcases gaussianRat_aut_eq_one_or_starAlgEquiv σ with rfl | rfl <;>
  rcases gaussianRat_aut_eq_one_or_starAlgEquiv τ with rfl | rfl <;>
  rcases gaussianRat_aut_eq_one_or_starAlgEquiv ρ with rfl | rfl <;>
  simp [conicObstructionCocycle_def, starAlgEquiv_gaussianRat_ne_one,
    starAlgEquiv_gaussianRat_mul_self]

/-- **Pointless-conic / norm `-1` non-coboundary theorem**: there is no `1`-cochain
`b : Gal(ℚ(i)/ℚ) → GaussianRatˣ` whose `2`-coboundary equals `conicObstructionCocycle`, because
every norm `u² + v²` from `ℚ(i)ˣ` to `ℚ` is nonnegative and hence distinct from `-1`. -/
theorem not_exists_coboundary_conicObstructionCocycle :
    ¬ ∃ b : (GaussianRat ≃ₐ[ℚ] GaussianRat) → GaussianRatˣ,
      ∀ σ τ : GaussianRat ≃ₐ[ℚ] GaussianRat,
        conicObstructionCocycle σ τ = b σ * (σ • b τ) * (b (σ * τ))⁻¹ := by
  rintro ⟨b, hb⟩
  have hb1 : b 1 = 1 := by
    have h11 := hb 1 1
    simp only [conicObstructionCocycle_one_left, one_smul, one_mul, mul_inv_cancel_right] at h11
    exact h11.symm
  let σ₀ : GaussianRat ≃ₐ[ℚ] GaussianRat := starAlgEquiv
  have hσσ := hb σ₀ σ₀
  rw [show σ₀ * σ₀ = 1 from starAlgEquiv_gaussianRat_mul_self, hb1, inv_one, mul_one,
    show conicObstructionCocycle σ₀ σ₀ = -1 from conicObstructionCocycle_starAlgEquiv_self] at hσσ
  have hval : (-1 : GaussianRat) = (b σ₀ : GaussianRat) * star (b σ₀ : GaussianRat) := by
    simpa [σ₀, starAlgEquiv] using congrArg Units.val hσσ
  have hre : (-1 : ℚ) = (b σ₀ : GaussianRat).re ^ 2 + (b σ₀ : GaussianRat).im ^ 2 := by
    have h1 := congrArg re hval
    simp only [re_neg, re_one, re_mul, re_star, im_star] at h1
    linarith [h1, sq (b σ₀ : GaussianRat).re, sq (b σ₀ : GaussianRat).im]
  nlinarith [sq_nonneg (b σ₀ : GaussianRat).re, sq_nonneg (b σ₀ : GaussianRat).im]

end QuadraticAlgebra

end
