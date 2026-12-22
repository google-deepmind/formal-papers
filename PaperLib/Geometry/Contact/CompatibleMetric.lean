module

public import TauCeti.Geometry.Symplectic.Standard.Compatible
public import TauCeti.Geometry.Symplectic.Transport
public import TauCeti.LinearAlgebra.BilinearForm.Contact

import TauCeti.Geometry.Symplectic.CompatibleMetric
import TauCeti.Geometry.Symplectic.ExistsCompatible
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Almost Contact Structures, Compatible Metrics, and Cylindrical Lifts

This module develops pointwise almost contact structures `(φ, ξ, η)` on real vector spaces, their
canonical equivalence with almost complex structures on the contact hyperplane `ker η`, compatible
almost contact metric structures for alternating bilinear forms, universal existence of compatible
almost contact structures on finite-dimensional contact vector spaces, the cylindrical almost
complex lift on the symplectization `ℝ × V`, and the standard model on `V × V × ℝ`.

## Main declarations
- `TauCeti.AlmostContactStructure`: a pointwise almost contact structure `(φ, ξ, η)` on a real
  module `V`, satisfying `η ξ = 1` and `φ (φ v) = -v + η v • ξ`.
- `TauCeti.AlmostContactStructure.kerAlmostComplex`,
  `TauCeti.AlmostContactStructure.ofKerAlmostComplex`,
  `TauCeti.AlmostContactStructure.kerAlmostComplexEquiv`: equivalence between almost contact
  structures with fixed `(ξ, η)` (`η ξ = 1`) and almost complex structures on `LinearMap.ker η`.
- `TauCeti.AlmostContactStructure.Compatible`: compatibility of `(φ, ξ, η)` with a bilinear form
  `B`, combining radicality `B ξ v = 0`, `φ`-invariance `B (φ v) (φ w) = B v w`, and positivity
  `0 < B v (φ v)` on nonzero vectors of `LinearMap.ker η`.
- `TauCeti.AlmostContactStructure.associatedMetric`,
  `TauCeti.AlmostContactStructure.Compatible.innerProductCore`: the associated metric bilinear form
  `g(v, w) = B v (φ w) + η v * η w` and its `InnerProductSpace.Core ℝ V` packaging.
- `Module.Dual.IsContact.exists_compatible_almostContactStructure`: every contact covector on a
  finite-dimensional real vector space admits a compatible almost contact structure with the same
  covector and Reeb vector.
- `TauCeti.AlmostContactStructure.cylindricalAlmostComplex`,
  `TauCeti.AlmostContactStructure.compatible_iff_symplectizationForm_compatible`,
  `TauCeti.AlmostContactStructure.Compatible.symplectizationForm_cylindricalAlmostComplex`:
  the cylindrical almost complex lift `J̃(s, v) = (-η v, φ v + s • ξ)` on `ℝ × V`, the two-way
  compatibility equivalence with the symplectization form, and the orthogonal sum metric identity.
- `TauCeti.AlmostContactStructure.standard`,
  `TauCeti.AlmostContactStructure.standardBilinForm`,
  `TauCeti.AlmostContactStructure.compatible_standard`: the standard compatible almost contact
  structure on `V × V × ℝ` for any real inner product space `V`, together with nontrivial positive
  and negative witnesses on `ℝ × ℝ × ℝ`.
-/

@[expose] public section

namespace TauCeti

/-! ### Pointwise Almost Contact Structures -/

/-- A pointwise almost contact structure on a real module `V` consists of a real-linear
endomorphism `φ : V →ₗ[ℝ] V`, a characteristic (Reeb) vector `ξ : V`, and a contact covector
`η : Module.Dual ℝ V` satisfying `η ξ = 1` and `φ (φ v) = -v + η v • ξ` for all `v : V`. -/
structure AlmostContactStructure (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- The real-linear endomorphism `φ` of the almost contact structure. -/
  φ : V →ₗ[ℝ] V
  /-- The characteristic (Reeb) vector `ξ`. -/
  ξ : V
  /-- The contact covector `η`. -/
  η : Module.Dual ℝ V
  /-- Normalization `η(ξ) = 1`. -/
  η_ξ : η ξ = 1
  /-- Defining identity `φ(φ(v)) = -v + η(v) ξ`. -/
  φ_apply_φ : ∀ v : V, φ (φ v) = -v + η v • ξ

namespace AlmostContactStructure

section Module

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Coercion of an almost contact structure to a function via its endomorphism `φ`. -/
instance instCoeFun : CoeFun (AlmostContactStructure V) (fun _ ↦ V → V) :=
  ⟨fun S ↦ S.φ⟩

/-- Two almost contact structures with the same endomorphism, Reeb vector, and covector are
equal. -/
@[ext]
theorem ext {S₁ S₂ : AlmostContactStructure V}
    (hφ : ∀ v, S₁.φ v = S₂.φ v) (hξ : S₁.ξ = S₂.ξ) (hη : ∀ v, S₁.η v = S₂.η v) :
    S₁ = S₂ := by
  cases S₁
  cases S₂
  simp only [mk.injEq]
  exact ⟨LinearMap.ext hφ, hξ, LinearMap.ext hη⟩

attribute [simp, grind =] AlmostContactStructure.η_ξ AlmostContactStructure.φ_apply_φ

/-- The characteristic vector `ξ` of an almost contact structure is nonzero. -/
theorem ξ_ne_zero (S : AlmostContactStructure V) : S.ξ ≠ 0 := by
  intro h
  have h1 := S.η_ξ
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- The covector `η` of an almost contact structure is nonzero. -/
theorem η_ne_zero (S : AlmostContactStructure V) : S.η ≠ 0 := by
  intro h
  have h1 := S.η_ξ
  rw [h, LinearMap.zero_apply] at h1
  exact zero_ne_one h1

/-- The endomorphism `φ` vanishes on the characteristic vector `ξ`. -/
@[simp, grind =]
theorem φ_ξ (S : AlmostContactStructure V) : S.φ S.ξ = 0 := by
  set u := S.φ S.ξ
  have hu1 : S.φ u = 0 := by
    change S.φ (S.φ S.ξ) = 0
    rw [S.φ_apply_φ, S.η_ξ, one_smul, neg_add_cancel]
  have hu2 : u = S.η u • S.ξ := by
    have h := S.φ_apply_φ u
    rw [hu1, map_zero, neg_add_eq_sub, eq_comm, sub_eq_zero] at h
    exact h.symm
  have hu3 : S.η u * S.η u = 0 := by
    have h := congrArg S.φ hu2
    rw [hu1, map_smul, show S.φ S.ξ = u from rfl, hu2, smul_smul] at h
    have hη := congrArg S.η h
    simpa [map_smul, S.η_ξ] using hη.symm
  have hηu : S.η u = 0 := mul_self_eq_zero.mp hu3
  rw [hu2, hηu, zero_smul]

/-- Applying `φ` three times negates `φ v`: `φ (φ (φ v)) = -φ v`. -/
@[grind =]
theorem φ_φ_φ (S : AlmostContactStructure V) (v : V) :
    S.φ (S.φ (S.φ v)) = -S.φ v := by
  rw [S.φ_apply_φ v, map_add, map_neg, map_smul, S.φ_ξ, smul_zero, add_zero]

/-- The covector `η` vanishes on the image of `φ`: `η (φ v) = 0`. -/
@[simp, grind =]
theorem η_φ (S : AlmostContactStructure V) (v : V) : S.η (S.φ v) = 0 := by
  have h1 := S.φ_φ_φ v
  rw [S.φ_apply_φ (S.φ v)] at h1
  have h2 : S.η (S.φ v) • S.ξ = 0 := by
    have hadd := congrArg (fun x ↦ S.φ v + x) h1
    rwa [add_neg_cancel_left, add_neg_cancel] at hadd
  have h3 := congrArg S.η h2
  simpa [map_smul, S.η_ξ] using h3

/-- Negating the endomorphism `φ` preserves the almost contact axioms with the same `(ξ, η)`. -/
def negPhi (S : AlmostContactStructure V) : AlmostContactStructure V where
  φ := -S.φ
  ξ := S.ξ
  η := S.η
  η_ξ := S.η_ξ
  φ_apply_φ v := by simp

/-- Explicit formula for `AlmostContactStructure.negPhi`. -/
theorem negPhi_def (S : AlmostContactStructure V) :
    S.negPhi = ⟨-S.φ, S.ξ, S.η, S.η_ξ, fun v ↦ by simp⟩ :=
  rfl

/-- The endomorphism of `S.negPhi` is `-S.φ`. -/
@[simp, grind =]
theorem negPhi_φ (S : AlmostContactStructure V) : S.negPhi.φ = -S.φ := rfl

/-- The characteristic vector of `S.negPhi` is `S.ξ`. -/
@[simp, grind =]
theorem negPhi_ξ (S : AlmostContactStructure V) : S.negPhi.ξ = S.ξ := rfl

/-- The contact covector of `S.negPhi` is `S.η`. -/
@[simp, grind =]
theorem negPhi_η (S : AlmostContactStructure V) : S.negPhi.η = S.η := rfl

/-- The kernel of `φ` is the line `ℝ ∙ ξ` spanned by the characteristic vector. -/
theorem ker_φ (S : AlmostContactStructure V) :
    LinearMap.ker S.φ = ℝ ∙ S.ξ := by
  ext v
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  refine ⟨fun hv ↦ ⟨S.η v, ?_⟩, ?_⟩
  · have h := S.φ_apply_φ v
    rw [hv, map_zero, neg_add_eq_sub, eq_comm, sub_eq_zero] at h
    exact h
  · rintro ⟨c, rfl⟩
    rw [map_smul, S.φ_ξ, smul_zero]

/-- The image of `φ` is the contact hyperplane `ker η`. -/
theorem range_φ (S : AlmostContactStructure V) :
    LinearMap.range S.φ = LinearMap.ker S.η := by
  ext w
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  refine ⟨?_, fun hw ↦ ⟨-S.φ w, ?_⟩⟩
  · rintro ⟨v, rfl⟩
    exact S.η_φ v
  · rw [map_neg, S.φ_apply_φ, hw, zero_smul, add_zero, neg_neg]

/-- The hyperplane `ker η` is invariant under `φ`. -/
theorem φ_mem_ker_η (S : AlmostContactStructure V) (v : V) :
    S.φ v ∈ LinearMap.ker S.η :=
  LinearMap.mem_ker.mpr (S.η_φ v)

/-- Restricting `φ` to the `φ`-invariant hyperplane `ker η` defines an almost complex structure on
`ker η`. -/
def kerAlmostComplex (S : AlmostContactStructure V) :
    AlmostComplexStructure (LinearMap.ker S.η) where
  toLinearMap := S.φ.restrict fun u _ ↦ S.φ_mem_ker_η u
  square_neg := by
    ext ⟨u, hu⟩
    simp [LinearMap.mem_ker.mp hu]

/-- Explicit definition of `AlmostContactStructure.kerAlmostComplex`. -/
theorem kerAlmostComplex_def (S : AlmostContactStructure V) :
    S.kerAlmostComplex.toLinearMap = S.φ.restrict (fun u _ ↦ S.φ_mem_ker_η u) :=
  rfl

/-- Coercing `S.kerAlmostComplex u` to `V` yields `S.φ u`. -/
@[simp, grind =]
theorem coe_kerAlmostComplex_apply (S : AlmostContactStructure V) (u : LinearMap.ker S.η) :
    (S.kerAlmostComplex u : V) = S.φ u :=
  rfl

/-- Horizontal projection `v ↦ v - η v • ξ` onto `ker η` along `ℝ ∙ ξ` when `η ξ = 1`. -/
def kerProj {η : Module.Dual ℝ V} {ξ : V} (hηξ : η ξ = 1) : V →ₗ[ℝ] LinearMap.ker η :=
  (LinearMap.id - η.smulRight ξ).codRestrict (LinearMap.ker η) fun v ↦ by
    simp [LinearMap.mem_ker, hηξ]

/-- Explicit linear-map definition of `AlmostContactStructure.kerProj`. -/
theorem kerProj_def {η : Module.Dual ℝ V} {ξ : V} (hηξ : η ξ = 1) :
    (LinearMap.ker η).subtype.comp (kerProj hηξ) = LinearMap.id - η.smulRight ξ :=
  rfl

/-- Coercing `kerProj hηξ v` to `V` yields `v - η v • ξ`. -/
@[simp, grind =]
theorem coe_kerProj_apply {η : Module.Dual ℝ V} {ξ : V} (hηξ : η ξ = 1) (v : V) :
    (kerProj hηξ v : V) = v - η v • ξ :=
  rfl

/-- The horizontal projection `kerProj hηξ` restricts to the identity on `ker η`. -/
@[simp, grind =]
theorem kerProj_coe {η : Module.Dual ℝ V} {ξ : V} (hηξ : η ξ = 1) (u : LinearMap.ker η) :
    kerProj hηξ (u : V) = u := by
  ext
  simp [LinearMap.mem_ker.mp u.property]

/-- The horizontal projection `kerProj hηξ` vanishes on `ξ`. -/
@[simp, grind =]
theorem kerProj_ξ {η : Module.Dual ℝ V} {ξ : V} (hηξ : η ξ = 1) :
    kerProj hηξ ξ = 0 := by
  ext
  simp [hηξ]

/-- The contact hyperplane `ker η` and the characteristic line `ℝ ∙ ξ` are complementary in `V`. -/
theorem isCompl_ker_η_span_ξ (S : AlmostContactStructure V) :
    IsCompl (LinearMap.ker S.η) (ℝ ∙ S.ξ) := by
  have h := LinearMap.isCompl_of_proj (kerProj_coe S.η_ξ)
  rwa [kerProj, LinearMap.ker_codRestrict, Module.Dual.ker_id_sub_smulRight S.η S.η_ξ] at h

/-- Extending an almost complex structure `J` on `ker η` by `φ_J(v) = J(v - η(v) ξ)` constructs an
almost contact structure `(φ_J, ξ, η)` on `V` whenever `η ξ = 1`. -/
def ofKerAlmostComplex {η : Module.Dual ℝ V} {ξ : V} (hηξ : η ξ = 1)
    (J : AlmostComplexStructure (LinearMap.ker η)) : AlmostContactStructure V where
  φ := (LinearMap.ker η).subtype.comp (J.toLinearMap.comp (kerProj hηξ))
  ξ := ξ
  η := η
  η_ξ := hηξ
  φ_apply_φ v := by
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, kerProj_coe,
      AlmostComplexStructure.apply_apply, Submodule.coe_neg, coe_kerProj_apply]
    abel

/-- Explicit endomorphism formula for `AlmostContactStructure.ofKerAlmostComplex`. -/
theorem ofKerAlmostComplex_def {η : Module.Dual ℝ V} {ξ : V} (hηξ : η ξ = 1)
    (J : AlmostComplexStructure (LinearMap.ker η)) :
    (ofKerAlmostComplex hηξ J).φ =
      (LinearMap.ker η).subtype.comp (J.toLinearMap.comp (kerProj hηξ)) :=
  rfl

/-- Applying `(ofKerAlmostComplex hηξ J).φ` to `v` yields `(J (kerProj hηξ v) : V)`. -/
@[simp, grind =]
theorem ofKerAlmostComplex_φ_apply {η : Module.Dual ℝ V} {ξ : V} (hηξ : η ξ = 1)
    (J : AlmostComplexStructure (LinearMap.ker η)) (v : V) :
    (ofKerAlmostComplex hηξ J).φ v = (J (kerProj hηξ v) : V) :=
  rfl

/-- The characteristic vector of `ofKerAlmostComplex hηξ J` is `ξ`. -/
@[simp, grind =]
theorem ofKerAlmostComplex_ξ {η : Module.Dual ℝ V} {ξ : V} (hηξ : η ξ = 1)
    (J : AlmostComplexStructure (LinearMap.ker η)) :
    (ofKerAlmostComplex hηξ J).ξ = ξ :=
  rfl

/-- The contact covector of `ofKerAlmostComplex hηξ J` is `η`. -/
@[simp, grind =]
theorem ofKerAlmostComplex_η {η : Module.Dual ℝ V} {ξ : V} (hηξ : η ξ = 1)
    (J : AlmostComplexStructure (LinearMap.ker η)) :
    (ofKerAlmostComplex hηξ J).η = η :=
  rfl

/-- Extending `S.kerAlmostComplex` back to `V` recovers `S`. -/
@[simp, grind =]
theorem ofKerAlmostComplex_kerAlmostComplex (S : AlmostContactStructure V) :
    ofKerAlmostComplex S.η_ξ S.kerAlmostComplex = S := by
  ext v
  · simp [map_sub, map_smul, S.φ_ξ]
  · rfl
  · rfl

/-- Restricting `ofKerAlmostComplex hηξ J` to `ker η` recovers `J`. -/
@[simp, grind =]
theorem kerAlmostComplex_ofKerAlmostComplex {η : Module.Dual ℝ V} {ξ : V} (hηξ : η ξ = 1)
    (J : AlmostComplexStructure (LinearMap.ker η)) :
    (ofKerAlmostComplex hηξ J).kerAlmostComplex = J :=
  AlmostComplexStructure.ext fun u ↦ Subtype.ext <|
    congrArg Subtype.val <| congrArg J <| kerProj_coe hηξ u

/-- Canonical bijection between almost contact structures on `V` with fixed `(ξ, η)` (`η ξ = 1`)
and almost complex structures on the hyperplane `ker η`. -/
def kerAlmostComplexEquiv {η : Module.Dual ℝ V} {ξ : V} (hηξ : η ξ = 1) :
    { S : AlmostContactStructure V // S.ξ = ξ ∧ S.η = η } ≃
      AlmostComplexStructure (LinearMap.ker η) where
  toFun S :=
    S.val.kerAlmostComplex.transport (LinearEquiv.ofEq _ _ (congrArg LinearMap.ker S.property.2))
  invFun J := ⟨ofKerAlmostComplex hηξ J, rfl, rfl⟩
  left_inv := by
    rintro ⟨⟨φ, ξ', η', hηξ', hφ⟩, rfl, rfl⟩
    apply Subtype.ext
    change ofKerAlmostComplex hηξ'
      ((AlmostContactStructure.mk φ ξ' η' hηξ' hφ).kerAlmostComplex.transport
        (LinearEquiv.refl ℝ _)) = AlmostContactStructure.mk φ ξ' η' hηξ' hφ
    rw [AlmostComplexStructure.transport_refl]
    exact ofKerAlmostComplex_kerAlmostComplex _
  right_inv J := by
    change (ofKerAlmostComplex hηξ J).kerAlmostComplex.transport (LinearEquiv.refl ℝ _) = J
    rw [AlmostComplexStructure.transport_refl]
    exact kerAlmostComplex_ofKerAlmostComplex hηξ J

/-- Coercing `kerAlmostComplexEquiv hηξ S u` to `V` yields `S.1.φ u`. -/
@[simp, grind =]
theorem coe_kerAlmostComplexEquiv_apply {η : Module.Dual ℝ V} {ξ : V} (hηξ : η ξ = 1)
    (S : { S : AlmostContactStructure V // S.ξ = ξ ∧ S.η = η }) (u : LinearMap.ker η) :
    (kerAlmostComplexEquiv hηξ S u : V) = S.val.φ u := by
  rcases S with ⟨S, rfl, rfl⟩
  rfl

/-- The underlying almost contact structure of `(kerAlmostComplexEquiv hηξ).symm J` is
`ofKerAlmostComplex hηξ J`. -/
@[simp, grind =]
theorem kerAlmostComplexEquiv_symm_apply {η : Module.Dual ℝ V} {ξ : V} (hηξ : η ξ = 1)
    (J : AlmostComplexStructure (LinearMap.ker η)) :
    ((kerAlmostComplexEquiv hηξ).symm J).val = ofKerAlmostComplex hηξ J :=
  rfl

/-! ### Compatible Almost Contact Metric Structures -/

/-- An almost contact structure `S = (φ, ξ, η)` is compatible with a bilinear form `B` on `V` if:
1. `ξ` lies in the left radical of `B` (`∀ v, B S.ξ v = 0`),
2. `B` is `φ`-invariant (`∀ v w, B (S.φ v) (S.φ w) = B v w`), and
3. `B` tames `φ` on `ker η` (`∀ v ∈ ker S.η, v ≠ 0 → 0 < B v (S.φ v)`). -/
def Compatible (S : AlmostContactStructure V) (B : LinearMap.BilinForm ℝ V) : Prop :=
  (∀ v : V, B S.ξ v = 0) ∧
    (∀ v w : V, B (S.φ v) (S.φ w) = B v w) ∧
    (∀ v ∈ LinearMap.ker S.η, v ≠ 0 → 0 < B v (S.φ v))

/-- Pointwise characterization of `AlmostContactStructure.Compatible`. -/
@[grind =]
theorem compatible_iff (S : AlmostContactStructure V) (B : LinearMap.BilinForm ℝ V) :
    S.Compatible B ↔
      (∀ v : V, B S.ξ v = 0) ∧
        (∀ v w : V, B (S.φ v) (S.φ w) = B v w) ∧
        (∀ v ∈ LinearMap.ker S.η, v ≠ 0 → 0 < B v (S.φ v)) :=
  Iff.rfl

/-- The associated metric bilinear form `g(v, w) = B(v, φ w) + η(v) η(w)` of an almost contact
structure `S` and a bilinear form `B`. -/
def associatedMetric (S : AlmostContactStructure V) (B : LinearMap.BilinForm ℝ V) :
    LinearMap.BilinForm ℝ V :=
  B.compRight S.φ + S.η.smulRight S.η

/-- Explicit definition of `AlmostContactStructure.associatedMetric`. -/
theorem associatedMetric_def (S : AlmostContactStructure V) (B : LinearMap.BilinForm ℝ V) :
    S.associatedMetric B = B.compRight S.φ + S.η.smulRight S.η :=
  rfl

/-- Evaluation formula for the associated metric: `g(v, w) = B v (S.φ w) + S.η v * S.η w`. -/
@[simp, grind =]
theorem associatedMetric_apply (S : AlmostContactStructure V) (B : LinearMap.BilinForm ℝ V)
    (v w : V) :
    S.associatedMetric B v w = B v (S.φ w) + S.η v * S.η w :=
  rfl

/-- Applying `φ` to the right argument of `g(v, w) = B(v, φ w) + η(v) η(w)` yields `-B(v, w)`
whenever `B(v, ξ) = 0`. -/
theorem associatedMetric_φ_right_of_apply_ξ_eq_zero (S : AlmostContactStructure V)
    {B : LinearMap.BilinForm ℝ V} {v : V} (hv : B v S.ξ = 0) (w : V) :
    S.associatedMetric B v (S.φ w) = -B v w := by
  rw [associatedMetric_apply, S.φ_apply_φ, S.η_φ, mul_zero, add_zero, map_add, map_neg, map_smul,
    hv, smul_zero, add_zero]

/-- Evaluating `associatedMetric` on `ξ` on the right recovers `η(v)` for any `B`. -/
@[grind =]
theorem associatedMetric_ξ_right (S : AlmostContactStructure V) (B : LinearMap.BilinForm ℝ V)
    (v : V) :
    S.associatedMetric B v S.ξ = S.η v := by
  rw [associatedMetric_apply, S.φ_ξ, map_zero, zero_add, S.η_ξ, mul_one]

namespace Compatible

section General

variable {S : AlmostContactStructure V} {B : LinearMap.BilinForm ℝ V}

/-- Left radicality `B(ξ, v) = 0` for a compatible almost contact structure. -/
theorem apply_ξ_left (hS : S.Compatible B) (v : V) : B S.ξ v = 0 :=
  hS.1 v

/-- Right radicality `B(v, ξ) = 0` when `B` is alternating and `S` is compatible with `B`. -/
theorem apply_ξ_right (hS : S.Compatible B) (hB : B.IsAlt) (v : V) : B v S.ξ = 0 := by
  rw [← hB.neg_eq, hS.apply_ξ_left, neg_zero]

/-- `φ`-invariance `B(φ v, φ w) = B(v, w)` for a compatible almost contact structure. -/
theorem apply_φ_φ (hS : S.Compatible B) (v w : V) : B (S.φ v) (S.φ w) = B v w :=
  hS.2.1 v w

/-- Positivity `0 < B(v, φ v)` on nonzero vectors `v ∈ ker η` for a compatible almost contact
structure. -/
theorem pos_of_mem_ker (hS : S.Compatible B) {v : V} (hv : v ∈ LinearMap.ker S.η) (hne : v ≠ 0) :
    0 < B v (S.φ v) :=
  hS.2.2 v hv hne

/-- If `(φ, ξ, η)` is compatible with an alternating bilinear form `B`, then `η` is a contact
covector for `B`. -/
theorem isContact (hS : S.Compatible B) (hB : B.IsAlt) : S.η.IsContact B := by
  rw [Module.Dual.isContact_iff_of_isRefl hB.isRefl]
  refine ⟨S.η_ne_zero, fun v hv hvw ↦ ?_⟩
  by_contra hne
  have hpos : 0 < B v (S.φ v) := hS.pos_of_mem_ker (LinearMap.mem_ker.mpr hv) hne
  have hzero : B v (S.φ v) = 0 := hvw (S.φ v) (S.η_φ v)
  exact hpos.ne' hzero

/-- On a finite-dimensional real vector space, the characteristic vector `ξ` of an almost contact
structure compatible with an alternating form `B` is the Reeb vector of `(η, B)`. -/
theorem reebVector_eq [FiniteDimensional ℝ V] (hS : S.Compatible B) (hB : B.IsAlt) :
    S.η.reebVector B = S.ξ := by
  symm
  rw [(hS.isContact hB).eq_reebVector_iff]
  exact ⟨S.η_ξ, fun w _ ↦ hS.apply_ξ_left w⟩

/-- For an alternating form `B` and a compatible `S`, `B(v, φ w) = B(w, φ v)`. -/
theorem apply_φ_comm (hS : S.Compatible B) (hB : B.IsAlt) (v w : V) :
    B v (S.φ w) = B w (S.φ v) := by
  calc
    B v (S.φ w) = B (S.φ v) (S.φ (S.φ w)) := (hS.apply_φ_φ v (S.φ w)).symm
    _ = B (S.φ v) (-w + S.η w • S.ξ) := by rw [S.φ_apply_φ]
    _ = -B (S.φ v) w + S.η w * B (S.φ v) S.ξ := by
      rw [map_add, map_neg, map_smul, smul_eq_mul]
    _ = -B (S.φ v) w := by rw [hS.apply_ξ_right hB, mul_zero, add_zero]
    _ = B w (S.φ v) := hB.neg_eq (S.φ v) w

/-- The associated metric `g(v, w) = B(v, φ w) + η(v) η(w)` of a compatible almost contact
structure with an alternating form `B` is symmetric. -/
theorem isSymm_associatedMetric (hS : S.Compatible B) (hB : B.IsAlt) :
    (S.associatedMetric B).IsSymm := by
  refine ⟨fun v w ↦ ?_⟩
  simp only [associatedMetric_apply, hS.apply_φ_comm hB v w, mul_comm (S.η v) (S.η w)]

/-- Evaluating `associatedMetric` on `ξ` on the left recovers `η(v)`: `g(ξ, v) = η(v)`. -/
@[grind =]
theorem associatedMetric_ξ_left (hS : S.Compatible B) (v : V) :
    S.associatedMetric B S.ξ v = S.η v := by
  rw [associatedMetric_apply, hS.apply_ξ_left, zero_add, S.η_ξ, one_mul]

/-- The characteristic vector `ξ` has unit norm squared `g(ξ, ξ) = 1`. -/
theorem associatedMetric_ξ_self (hS : S.Compatible B) :
    S.associatedMetric B S.ξ S.ξ = 1 := by
  rw [hS.associatedMetric_ξ_left, S.η_ξ]

/-- Decomposition of `g(v, v)` along `ker η ⊕ ℝ ξ`:
`g(v, v) = B(v - η(v) ξ, φ(v - η(v) ξ)) + η(v)^2`. -/
theorem associatedMetric_self_eq (hS : S.Compatible B) (v : V) :
    S.associatedMetric B v v =
      B (v - S.η v • S.ξ) (S.φ (v - S.η v • S.ξ)) + S.η v ^ 2 := by
  have hφ : S.φ (v - S.η v • S.ξ) = S.φ v := by
    rw [map_sub, map_smul, S.φ_ξ, smul_zero, sub_zero]
  rw [hφ, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, hS.apply_ξ_left,
    smul_zero, sub_zero, associatedMetric_apply, sq]

/-- The associated metric `g(v, v)` is nonnegative for every `v : V`. -/
theorem associatedMetric_self_nonneg (hS : S.Compatible B) (v : V) :
    0 ≤ S.associatedMetric B v v := by
  rw [hS.associatedMetric_self_eq]
  set u := v - S.η v • S.ξ
  have hu : u ∈ LinearMap.ker S.η := by
    simp [u, LinearMap.mem_ker]
  by_cases h0 : u = 0
  · rw [h0]
    simpa using sq_nonneg (S.η v)
  · exact add_nonneg (hS.pos_of_mem_ker hu h0).le (sq_nonneg _)

/-- The associated metric `g(v, v)` is strictly positive for every nonzero `v : V`. -/
theorem associatedMetric_self_pos (hS : S.Compatible B) {v : V} (hv : v ≠ 0) :
    0 < S.associatedMetric B v v := by
  rw [hS.associatedMetric_self_eq]
  set u := v - S.η v • S.ξ
  have hu : u ∈ LinearMap.ker S.η := by
    simp [u, LinearMap.mem_ker]
  by_cases h0 : u = 0
  · have hη : S.η v ≠ 0 := by
      intro hη0
      apply hv
      have hv_eq : v = S.η v • S.ξ := sub_eq_zero.mp h0
      rw [hv_eq, hη0, zero_smul]
    rw [h0, map_zero, LinearMap.zero_apply, zero_add]
    exact sq_pos_of_ne_zero hη
  · exact add_pos_of_pos_of_nonneg (hS.pos_of_mem_ker hu h0) (sq_nonneg _)

/-- The diagonal `g(v, v)` vanishes if and only if `v = 0`. -/
theorem associatedMetric_self_eq_zero (hS : S.Compatible B) {v : V} :
    S.associatedMetric B v v = 0 ↔ v = 0 := by
  refine ⟨fun hv ↦ ?_, ?_⟩
  · by_contra hne
    exact (hS.associatedMetric_self_pos hne).ne' hv
  · rintro rfl
    simp

/-- Contact metric identity `g(φ v, φ w) = g(v, w) - η(v) η(w)`. -/
theorem associatedMetric_φ_φ (hS : S.Compatible B) (v w : V) :
    S.associatedMetric B (S.φ v) (S.φ w) = S.associatedMetric B v w - S.η v * S.η w := by
  rw [associatedMetric_apply, S.η_φ, zero_mul, add_zero, hS.apply_φ_φ, associatedMetric_apply,
    add_sub_cancel_right]

/-- Contact metric identity `g(v, φ w) = -B(v, w)`. -/
theorem associatedMetric_φ_right (hS : S.Compatible B) (hB : B.IsAlt) (v w : V) :
    S.associatedMetric B v (S.φ w) = -B v w :=
  S.associatedMetric_φ_right_of_apply_ξ_eq_zero (hS.apply_ξ_right hB v) w

/-- Contact metric identity `g(φ v, w) = B(v, w)`. -/
theorem associatedMetric_φ_left (hS : S.Compatible B) (hB : B.IsAlt) (v w : V) :
    S.associatedMetric B (S.φ v) w = B v w := by
  rw [(hS.isSymm_associatedMetric hB).eq (S.φ v) w, hS.associatedMetric_φ_right hB w v,
    hB.neg_eq w v]

/-- The endomorphism `φ` is skew-adjoint with respect to the associated metric `g`:
`g(φ v, w) = -g(v, φ w)`. -/
theorem associatedMetric_φ_skewAdjoint (hS : S.Compatible B) (hB : B.IsAlt) (v w : V) :
    S.associatedMetric B (S.φ v) w = -S.associatedMetric B v (S.φ w) := by
  rw [hS.associatedMetric_φ_left hB, hS.associatedMetric_φ_right hB, neg_neg]

/-- On `ker η`, the endomorphism `φ` acts as a `g`-isometry: `g(φ u, φ w) = g(u, w)` whenever
`u ∈ ker η`. -/
theorem associatedMetric_φ_φ_of_mem_ker (hS : S.Compatible B) {u : V} (hu : u ∈ LinearMap.ker S.η)
    (w : V) :
    S.associatedMetric B (S.φ u) (S.φ w) = S.associatedMetric B u w := by
  rw [hS.associatedMetric_φ_φ, LinearMap.mem_ker.mp hu, zero_mul, sub_zero]

/-- The associated metric `g(v, w) = B(v, φ w) + η(v) η(w)` of a compatible almost contact
structure with an alternating form `B`, packaged as an `InnerProductSpace.Core ℝ V`. -/
@[implicit_reducible]
noncomputable def innerProductCore (hS : S.Compatible B) (hB : B.IsAlt) :
    InnerProductSpace.Core ℝ V where
  inner v w := S.associatedMetric B v w
  conj_inner_symm v w := by
    simpa [RCLike.conj_to_real] using (hS.isSymm_associatedMetric hB).eq w v
  re_inner_nonneg v := by
    simpa using hS.associatedMetric_self_nonneg v
  add_left v w x := by simp
  smul_left v w r := by simp [smul_eq_mul]
  definite v hv := hS.associatedMetric_self_eq_zero.mp hv

/-- The inner product induced by `innerProductCore` evaluates as `S.associatedMetric B v w`. -/
@[simp]
theorem innerProductCore_inner (hS : S.Compatible B) (hB : B.IsAlt) (v w : V) :
    @inner ℝ V (hS.innerProductCore hB).toInner v w = S.associatedMetric B v w :=
  rfl

/-- Restricting a compatible almost contact structure `(S, B)` (with `B` alternating) to `ker η`
yields a compatible symplectic pair `(B|_{ker η}, φ|_{ker η})`. -/
theorem compatible_kerAlmostComplex (hS : S.Compatible B) (hB : B.IsAlt) :
    (SymplecticForm.mk (B.restrict (LinearMap.ker S.η))
      (fun u ↦ hB u) (hS.isContact hB).nondegenerate_restrict).Compatible S.kerAlmostComplex := by
  refine SymplecticForm.Compatible.of_tames ?_ ?_
  · rw [SymplecticForm.invariant_iff]
    intro u w
    exact hS.apply_φ_φ u w
  · intro u hu
    exact hS.pos_of_mem_ker u.property (Subtype.coe_ne_coe.mpr hu)

end General

end Compatible

/-- Conversely, extending an almost complex structure `J` on `ker η` that is compatible with the
symplectic restriction `B|_{ker η}` along a vector `ξ` with `η ξ = 1` and `B ξ = 0` yields a
`B`-compatible almost contact structure on `V`. -/
theorem compatible_ofKerAlmostComplex {η : Module.Dual ℝ V} {ξ : V} (hηξ : η ξ = 1)
    {B : LinearMap.BilinForm ℝ V} (hB : B.IsAlt) (hξB : ∀ v, B ξ v = 0)
    (hnd : (B.restrict (LinearMap.ker η)).Nondegenerate)
    {J : AlmostComplexStructure (LinearMap.ker η)}
    (hJ : (SymplecticForm.mk (B.restrict (LinearMap.ker η)) (fun u ↦ hB u) hnd).Compatible J) :
    (ofKerAlmostComplex hηξ J).Compatible B := by
  have hBξ_right : ∀ v, B v ξ = 0 := fun v ↦ by rw [← hB.neg_eq, hξB, neg_zero]
  have hB_proj : ∀ v w, B (kerProj hηξ v : V) (kerProj hηξ w : V) = B v w := fun v w ↦ by
    simp [coe_kerProj_apply, map_sub, map_smul, hξB, hBξ_right]
  refine ⟨hξB, fun v w ↦ ?_, fun v hv hne ↦ ?_⟩
  · have hinv := hJ.invariant_apply (kerProj hηξ v) (kerProj hηξ w)
    change B (J (kerProj hηξ v) : V) (J (kerProj hηξ w) : V) =
      B (kerProj hηξ v : V) (kerProj hηξ w : V) at hinv
    rw [ofKerAlmostComplex_φ_apply, ofKerAlmostComplex_φ_apply, hinv, hB_proj]
  · have hpos := hJ.tames ⟨v, hv⟩ (Subtype.coe_ne_coe.mp hne)
    simpa [kerProj_coe hηξ ⟨v, hv⟩] using hpos

/-! ### Cylindrical Almost Complex Structure on the Symplectization -/

/-- The shift-invariant cylindrical almost complex structure on the symplectization `ℝ × V`
associated to an almost contact structure `S = (φ, ξ, η)` on `V`, defined by
`J̃(s, v) = (-η v, φ v + s • ξ)`. -/
def cylindricalAlmostComplex (S : AlmostContactStructure V) :
    AlmostComplexStructure (ℝ × V) where
  toLinearMap :=
    ((-S.η).comp (LinearMap.snd ℝ ℝ V)).prod
      (S.φ.comp (LinearMap.snd ℝ ℝ V) + (LinearMap.fst ℝ ℝ V).smulRight S.ξ)
  square_neg := by
    apply LinearMap.ext
    rintro ⟨s, v⟩
    refine Prod.ext ?_ ?_ <;> simp

/-- Explicit linear-map definition of `AlmostContactStructure.cylindricalAlmostComplex`. -/
theorem cylindricalAlmostComplex_def (S : AlmostContactStructure V) :
    S.cylindricalAlmostComplex.toLinearMap =
      ((-S.η).comp (LinearMap.snd ℝ ℝ V)).prod
        (S.φ.comp (LinearMap.snd ℝ ℝ V) + (LinearMap.fst ℝ ℝ V).smulRight S.ξ) :=
  rfl

/-- Evaluation formula for the cylindrical almost complex structure:
`J̃(s, v) = (-η v, φ v + s • ξ)`. -/
@[simp, grind =]
theorem cylindricalAlmostComplex_apply (S : AlmostContactStructure V) (p : ℝ × V) :
    S.cylindricalAlmostComplex p = (-S.η p.2, S.φ p.2 + p.1 • S.ξ) :=
  rfl

/-- The cylindrical almost complex structure maps the radial generator `(1, 0)` to `(0, ξ)`. -/
@[grind =]
theorem cylindricalAlmostComplex_one_zero (S : AlmostContactStructure V) :
    S.cylindricalAlmostComplex (1, 0) = (0, S.ξ) := by
  simp

/-- The cylindrical almost complex structure maps `(0, ξ)` to `(-1, 0)`. -/
@[grind =]
theorem cylindricalAlmostComplex_zero_ξ (S : AlmostContactStructure V) :
    S.cylindricalAlmostComplex (0, S.ξ) = (-1, 0) := by
  simp

/-- On `{0} × ker η`, the cylindrical almost complex structure acts as `(0, u) ↦ (0, φ u)`. -/
theorem cylindricalAlmostComplex_zero_of_mem_ker (S : AlmostContactStructure V) {u : V}
    (hu : u ∈ LinearMap.ker S.η) :
    S.cylindricalAlmostComplex (0, u) = (0, S.φ u) := by
  simp [LinearMap.mem_ker.mp hu]

/-- Evaluating the symplectization form `Ω_{η, B}` against `J̃` yields
`p.1 * q.1 + g(p.2, q.2)` whenever `B(p.2, ξ) = 0`. -/
theorem symplectizationForm_cylindricalAlmostComplex_of_apply_ξ_eq_zero
    (S : AlmostContactStructure V) {B : LinearMap.BilinForm ℝ V} (p q : ℝ × V)
    (hp : B p.2 S.ξ = 0) :
    S.η.symplectizationForm B p (S.cylindricalAlmostComplex q) =
      p.1 * q.1 + S.associatedMetric B p.2 q.2 := by
  simp only [Module.Dual.symplectizationForm_apply, cylindricalAlmostComplex_apply, map_add,
    map_smul, S.η_φ, S.η_ξ, smul_eq_mul, mul_one, zero_add, hp, mul_zero, add_zero,
    associatedMetric_apply]
  ring

/-- **Orthogonal direct-sum metric identity on the symplectization.** When `S` is compatible with
an alternating bilinear form `B`, the symplectic metric `Ω_{η, B}(p, J̃ q)` on `ℝ × V` equals the
orthogonal direct sum `p.1 * q.1 + g_{φ, B}(p.2, q.2)`. -/
theorem Compatible.symplectizationForm_cylindricalAlmostComplex {S : AlmostContactStructure V}
    {B : LinearMap.BilinForm ℝ V} (hS : S.Compatible B) (hB : B.IsAlt) (p q : ℝ × V) :
    S.η.symplectizationForm B p (S.cylindricalAlmostComplex q) =
      p.1 * q.1 + S.associatedMetric B p.2 q.2 :=
  S.symplectizationForm_cylindricalAlmostComplex_of_apply_ξ_eq_zero p q (hS.apply_ξ_right hB p.2)

/-- If `S` is compatible with an alternating bilinear form `B`, then the symplectization form
`S.η.symplectizationForm B` is nondegenerate and compatible with `S.cylindricalAlmostComplex`. -/
theorem Compatible.symplectizationForm_compatible {S : AlmostContactStructure V}
    {B : LinearMap.BilinForm ℝ V} (hS : S.Compatible B) (hB : B.IsAlt) :
    (SymplecticForm.mk (S.η.symplectizationForm B) (S.η.isAlt_symplectizationForm hB)
      (Module.Dual.isContact_iff_nondegenerate_symplectizationForm.mp
        (hS.isContact hB))).Compatible S.cylindricalAlmostComplex := by
  set Ω : SymplecticForm (ℝ × V) :=
    SymplecticForm.mk (S.η.symplectizationForm B) (S.η.isAlt_symplectizationForm hB)
      (Module.Dual.isContact_iff_nondegenerate_symplectizationForm.mp (hS.isContact hB))
  have hmet : ∀ p q : ℝ × V, Ω p (S.cylindricalAlmostComplex q) =
      p.1 * q.1 + S.associatedMetric B p.2 q.2 :=
    hS.symplectizationForm_cylindricalAlmostComplex hB
  refine SymplecticForm.Compatible.of_tames ?_ ?_
  · rw [SymplecticForm.invariant_iff]
    intro p q
    have hsymm : Ω p (S.cylindricalAlmostComplex (S.cylindricalAlmostComplex q)) =
        Ω (S.cylindricalAlmostComplex q) (S.cylindricalAlmostComplex p) := by
      rw [hmet, hmet, mul_comm p.1, (hS.isSymm_associatedMetric hB).eq p.2]
    have hleft : Ω p (S.cylindricalAlmostComplex (S.cylindricalAlmostComplex q)) = -Ω p q :=
      Ω.associatedBilinForm_apply_right_apply p q
    have hskew := Ω.neg_eq (S.cylindricalAlmostComplex p) (S.cylindricalAlmostComplex q)
    linarith
  · intro p hp
    rw [hmet]
    by_cases hp1 : p.1 = 0
    · have hp2 : p.2 ≠ 0 := fun hp2 ↦ hp (Prod.ext hp1 hp2)
      rw [hp1, zero_mul, zero_add]
      exact hS.associatedMetric_self_pos hp2
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hp1) (hS.associatedMetric_self_nonneg p.2)

/-- **Cylindrical Symplectization Compatibility Theorem.** For an almost contact structure `S` on
`V` and an alternating bilinear form `B` on `V`, `S` is compatible with `B` if and only if the
symplectization form `S.η.symplectizationForm B` is nondegenerate (so defines a `SymplecticForm` on
`ℝ × V`) and is compatible with the cylindrical almost complex structure
`S.cylindricalAlmostComplex`. -/
theorem compatible_iff_symplectizationForm_compatible (S : AlmostContactStructure V)
    {B : LinearMap.BilinForm ℝ V} (hB : B.IsAlt) :
    S.Compatible B ↔
      ∃ hnd : (S.η.symplectizationForm B).Nondegenerate,
        (SymplecticForm.mk (S.η.symplectizationForm B)
          (S.η.isAlt_symplectizationForm hB) hnd).Compatible S.cylindricalAlmostComplex := by
  refine ⟨fun hS ↦ ⟨Module.Dual.isContact_iff_nondegenerate_symplectizationForm.mp
    (hS.isContact hB), hS.symplectizationForm_compatible hB⟩, ?_⟩
  rintro ⟨hnd, hcomp⟩
  have hBξ_φ : ∀ v : V, B S.ξ (S.φ v) = 0 := fun v ↦ by
    have hinv := hcomp.invariant_apply (1, 0) (0, v)
    change S.η.symplectizationForm B (S.cylindricalAlmostComplex (1, 0))
        (S.cylindricalAlmostComplex (0, v)) =
      S.η.symplectizationForm B (1, 0) (0, v) at hinv
    rw [S.cylindricalAlmostComplex_one_zero, S.cylindricalAlmostComplex_apply] at hinv
    simp only [Module.Dual.symplectizationForm_apply, zero_smul, add_zero, S.η_ξ, mul_one,
      zero_mul, sub_zero, map_zero, LinearMap.zero_apply] at hinv
    linarith
  have hBξ : ∀ v : V, B S.ξ v = 0 := fun v ↦ by
    have hv : v = -S.φ (S.φ v) + S.η v • S.ξ := by
      rw [S.φ_apply_φ]
      abel
    rw [hv, map_add, map_neg, map_smul, hBξ_φ (S.φ v), hB S.ξ, neg_zero, smul_zero, add_zero]
  refine ⟨hBξ, fun v w ↦ ?_, fun u hu hne ↦ ?_⟩
  · have hinv := hcomp.invariant_apply (0, v) (0, w)
    change S.η.symplectizationForm B (S.cylindricalAlmostComplex (0, v))
        (S.cylindricalAlmostComplex (0, w)) =
      S.η.symplectizationForm B (0, v) (0, w) at hinv
    simpa [cylindricalAlmostComplex_apply, S.η_φ] using hinv
  · have hpos := hcomp.tames (0, u) (fun h ↦ hne (Prod.mk.inj h).2)
    change 0 < S.η.symplectizationForm B (0, u) (S.cylindricalAlmostComplex (0, u)) at hpos
    rwa [S.cylindricalAlmostComplex_zero_of_mem_ker hu, Module.Dual.symplectizationForm_apply,
      zero_mul, zero_mul, sub_self, zero_add] at hpos

end Module

/-! ### Standard Model on `V × V × ℝ` and Nontrivial Witnesses -/

section Standard

open scoped InnerProductSpace

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The standard pointwise almost contact structure on `V × V × ℝ` with coordinates `(q, p, z)`:
`φ(q, p, z) = (-p, q, 0)`, `ξ = (0, 0, 1)`, and `η(q, p, z) = z`. -/
def standard : AlmostContactStructure (V × V × ℝ) where
  φ :=
    { toFun := fun x ↦ (-x.2.1, x.1, 0)
      map_add' := fun x y ↦ by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [add_comm]
      map_smul' := fun c x ↦ by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp }
  ξ := (0, 0, 1)
  η := (LinearMap.snd ℝ V ℝ).comp (LinearMap.snd ℝ V (V × ℝ))
  η_ξ := rfl
  φ_apply_φ x := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp

/-- Evaluation of the standard almost contact endomorphism on `V × V × ℝ`. -/
@[simp, grind =]
theorem standard_φ_apply (x : V × V × ℝ) :
    (standard V).φ x = (-x.2.1, x.1, 0) :=
  rfl

/-- The characteristic vector of `standard V` is `(0, 0, 1)`. -/
@[simp, grind =]
theorem standard_ξ :
    (standard V).ξ = (0, 0, 1) :=
  rfl

/-- Evaluation of the standard contact covector on `V × V × ℝ`. -/
@[simp, grind =]
theorem standard_η_apply (x : V × V × ℝ) :
    (standard V).η x = x.2.2 :=
  rfl

/-- Projection `(q, p, z) ↦ (q, p)` from `V × V × ℝ` onto the symplectic factor `V × V`. -/
def standardSymplecticProj : (V × V × ℝ) →ₗ[ℝ] V × V :=
  (LinearMap.fst ℝ V (V × ℝ)).prod ((LinearMap.fst ℝ V ℝ).comp (LinearMap.snd ℝ V (V × ℝ)))

/-- Evaluation of `standardSymplecticProj V` as `(x.1, x.2.1)`. -/
@[simp, grind =]
theorem standardSymplecticProj_apply (x : V × V × ℝ) :
    standardSymplecticProj V x = (x.1, x.2.1) :=
  rfl

/-- Pullback of `stdSymplecticForm` along `(q, p, z) ↦ (q, p)` to `V × V × ℝ`, giving
`B((q₁, p₁, z₁), (q₂, p₂, z₂)) = ⟪q₁, p₂⟫ - ⟪p₁, q₂⟫`. -/
noncomputable def standardBilinForm : LinearMap.BilinForm ℝ (V × V × ℝ) :=
  (stdSymplecticForm (V := V)).toBilinForm.compl₁₂
    (standardSymplecticProj V) (standardSymplecticProj V)

/-- Explicit definition of `AlmostContactStructure.standardBilinForm`. -/
theorem standardBilinForm_def :
    standardBilinForm V =
      (stdSymplecticForm (V := V)).toBilinForm.compl₁₂
        (standardSymplecticProj V) (standardSymplecticProj V) :=
  rfl

/-- Evaluation formula for `standardBilinForm V` as `⟪x.1, y.2.1⟫_ℝ - ⟪x.2.1, y.1⟫_ℝ`. -/
@[simp, grind =]
theorem standardBilinForm_apply (x y : V × V × ℝ) :
    standardBilinForm V x y = ⟪x.1, y.2.1⟫_ℝ - ⟪x.2.1, y.1⟫_ℝ := by
  simp [standardBilinForm]

/-- The standard bilinear form on `V × V × ℝ` is alternating. -/
theorem isAlt_standardBilinForm : (standardBilinForm V).IsAlt := fun x ↦ by
  simp [standardBilinForm, (stdSymplecticForm (V := V)).self_eq_zero]

/-- The standard almost contact structure on `V × V × ℝ` is compatible with
`standardBilinForm V`. -/
theorem compatible_standard : (standard V).Compatible (standardBilinForm V) := by
  refine ⟨fun x ↦ by simp, fun x y ↦ ?_, fun x hx hne ↦ ?_⟩
  · simp [sub_eq_add_neg, add_comm]
  · have hz : x.2.2 = 0 := LinearMap.mem_ker.mp hx
    have hqp : (x.1, x.2.1) ≠ 0 := by
      intro h0
      apply hne
      exact Prod.ext (Prod.mk.inj h0).1 (Prod.ext (Prod.mk.inj h0).2 hz)
    have hpos := (stdSymplecticForm_tames_product (V := V)) (x.1, x.2.1) hqp
    simpa [stdSymplecticForm_apply_product_self] using hpos

/-- The associated metric of `standard V` and `standardBilinForm V` is the Euclidean product inner
product `⟪q₁, q₂⟫ + ⟪p₁, p₂⟫ + z₁ * z₂` on `V × V × ℝ`. -/
@[grind =]
theorem associatedMetric_standard_apply (x y : V × V × ℝ) :
    (standard V).associatedMetric (standardBilinForm V) x y =
      ⟪x.1, y.1⟫_ℝ + ⟪x.2.1, y.2.1⟫_ℝ + x.2.2 * y.2.2 := by
  simp [sub_neg_eq_add]

/-- Negating `φ` in `standard ℝ` produces an almost contact structure on `ℝ × ℝ × ℝ` that is not
compatible with `standardBilinForm ℝ`. -/
theorem not_compatible_negPhi_standard_real :
    ¬ (standard ℝ).negPhi.Compatible (standardBilinForm ℝ) := by
  intro h
  have hker : ((1 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ LinearMap.ker (standard ℝ).negPhi.η := by
    simp [LinearMap.mem_ker]
  have hne : ((1 : ℝ), (0 : ℝ), (0 : ℝ)) ≠ 0 := by
    intro h0
    exact one_ne_zero (congrArg Prod.fst h0)
  have hpos := h.pos_of_mem_ker hker hne
  simp at hpos
  linarith

/-- Nontrivial positive witness: `ℝ × ℝ × ℝ` carries an almost contact structure compatible with
`standardBilinForm ℝ`. -/
theorem exists_compatible_standard_real :
    ∃ S : AlmostContactStructure (ℝ × ℝ × ℝ), S.Compatible (standardBilinForm ℝ) :=
  ⟨standard ℝ, compatible_standard ℝ⟩

/-- Nontrivial negative witness: `ℝ × ℝ × ℝ` carries an almost contact structure (sharing the same
`ξ` and `η`) that is not compatible with `standardBilinForm ℝ`. -/
theorem exists_not_compatible_standard_real :
    ∃ S : AlmostContactStructure (ℝ × ℝ × ℝ), ¬ S.Compatible (standardBilinForm ℝ) :=
  ⟨(standard ℝ).negPhi, not_compatible_negPhi_standard_real⟩

end Standard

end AlmostContactStructure

end TauCeti

namespace Module.Dual

/-- **Existence of compatible almost contact metric structures.** On any finite-dimensional real
vector space `V`, every contact covector `a` for an alternating bilinear form `B` admits a
`B`-compatible almost contact structure `(φ, ξ, η)` with `η = a` and `ξ = a.reebVector B`. -/
theorem IsContact.exists_compatible_almostContactStructure {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] {a : Module.Dual ℝ V} {B : LinearMap.BilinForm ℝ V}
    (hB : B.IsAlt) (ha : a.IsContact B) :
    ∃ S : TauCeti.AlmostContactStructure V,
      S.η = a ∧ S.ξ = a.reebVector B ∧ S.Compatible B := by
  let ω_ker : TauCeti.SymplecticForm (LinearMap.ker a) :=
    ⟨B.restrict (LinearMap.ker a), fun u ↦ hB u, ha.nondegenerate_restrict⟩
  obtain ⟨J, hJ⟩ := ω_ker.exists_compatible
  refine ⟨TauCeti.AlmostContactStructure.ofKerAlmostComplex ha.apply_reebVector J, rfl, rfl,
    TauCeti.AlmostContactStructure.compatible_ofKerAlmostComplex ha.apply_reebVector hB
      (ha.apply_reebVector_left hB) ha.nondegenerate_restrict hJ⟩

end Module.Dual
