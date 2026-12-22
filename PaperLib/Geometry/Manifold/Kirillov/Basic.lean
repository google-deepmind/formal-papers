module

public import PaperLib.Geometry.Manifold.JacobiManifold.Poissonization
public import PaperLib.Geometry.Manifold.PoissonManifold.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
public import TauCeti.Geometry.Manifold.VectorField.Derivation

/-!
# Kirillov Structures on Smooth Real Line Bundles

A **Kirillov structure** (also called a **Jacobi bundle** or **local Lie algebra**) on a smooth
real line bundle `L → K` over a Hausdorff boundaryless finite-dimensional `C^∞` real manifold `K`
is a Lie algebra bracket `B : Γ(L*) × Γ(L*) → Γ(L*)` on the space `Cₛ^∞⟮I; ℝ, L*⟯` of smooth
sections of the dual line bundle `L* → K` such that for every `h₂ ∈ Γ(L*)`, the operator
`h₁ ↦ B h₁ h₂` is a derivation of the module `Γ(L*)` over `C^∞(K, ℝ)` with a smooth vector field
symbol `X_{h₂} ∈ 𝔛(K)`:

`B (f • h₁) h₂ = f • B h₁ h₂ + (X_{h₂}(f)) • h₁`

for all `f ∈ C^∞(K, ℝ)` and `h₁, h₂ ∈ Γ(L*)`.

## Main declarations

- `Kirillov.IsKirillovBracket`: predicate characterizing a Kirillov bracket on smooth sections of a
  smooth real line bundle `V → K` (taking `V = L*` as the section bundle).
- `Kirillov.IsKirillovBracket.symbolVectorField`: the smooth vector field `X_{h₂} ∈ 𝔛(K)`
  associated to `h₂ ∈ Γ(V)` under `TauCeti.derivationEquivSmoothVectorField`.
- `Kirillov.IsKirillovBracket.mlieBracket_symbolVectorField`: the symbol assignment is a Lie
  anti-homomorphism `[X_{h₁}, X_{h₂}] = -X_{B h₁ h₂}` (matching `[h₁, h₂]` in the second-slot
  convention).
- `Kirillov.trivialLineSectionEquiv`, `Kirillov.trivialLineBracket`,
  `Kirillov.isKirillovBracket_trivialLineBracket_iff`,
  `Kirillov.symbolVectorField_trivialLineBracket`: equivalence between Kirillov brackets on the
  trivial line bundle `Bundle.Trivial K ℝ` and Jacobi brackets on `C^∞(K, ℝ)`.

## References

* A. Bravetti, S. Grillo, J. C. Marrero, E. Padrón, *Kirillov structures and reduction of
  Hamiltonian systems by scaling and standard symmetries*, arXiv:2307.04177 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Manifold VectorField TauCeti
open scoped ContDiff Manifold Topology

namespace Kirillov

section KirillovDefinition

variable {E H K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace K] [ChartedSpace H K] [IsManifold I ∞ K]
  {V : K → Type*} [TopologicalSpace (TotalSpace ℝ V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle ℝ V] [VectorBundle ℝ ℝ V]

/-- A real bilinear bracket `B` on the space `Cₛ^∞⟮I; ℝ, V⟯` of smooth sections of a smooth real
line bundle `V → K` is a **Kirillov bracket** if it is alternating (`B h h = 0`), satisfies the
cyclic Jacobi identity, and for every `h₂` there exists a smooth vector field `X` on `K` (the
*symbol* of `B · h₂`) satisfying the derivation identity
`B (f • h₁) h₂ = f • B h₁ h₂ + (vectorFieldDerivation X f) • h₁` for all `f ∈ C^∞(K, ℝ)` and
`h₁ ∈ Γ(V)`. -/
def IsKirillovBracket
    (B : Cₛ^∞⟮I; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; ℝ, V⟯) : Prop :=
  (∀ h : Cₛ^∞⟮I; ℝ, V⟯, B h h = 0) ∧
  (∀ h₁ h₂ h₃ : Cₛ^∞⟮I; ℝ, V⟯, B h₁ (B h₂ h₃) + B h₂ (B h₃ h₁) + B h₃ (B h₁ h₂) = 0) ∧
  (∀ h₂ : Cₛ^∞⟮I; ℝ, V⟯, ∃ X : Cₛ^∞⟮I; E, (TangentSpace I : K → Type _)⟯,
    ∀ (f : C^∞⟮I, K; ℝ⟯) (h₁ : Cₛ^∞⟮I; ℝ, V⟯),
      B (f • h₁) h₂ = f • B h₁ h₂ + (vectorFieldDerivation X f) • h₁)

/-- Unfolding characterization of `Kirillov.IsKirillovBracket`. -/
@[simp, grind =] theorem isKirillovBracket_iff
    (B : Cₛ^∞⟮I; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; ℝ, V⟯) :
    IsKirillovBracket B ↔
      (∀ h : Cₛ^∞⟮I; ℝ, V⟯, B h h = 0) ∧
      (∀ h₁ h₂ h₃ : Cₛ^∞⟮I; ℝ, V⟯, B h₁ (B h₂ h₃) + B h₂ (B h₃ h₁) + B h₃ (B h₁ h₂) = 0) ∧
      (∀ h₂ : Cₛ^∞⟮I; ℝ, V⟯, ∃ X : Cₛ^∞⟮I; E, (TangentSpace I : K → Type _)⟯,
        ∀ (f : C^∞⟮I, K; ℝ⟯) (h₁ : Cₛ^∞⟮I; ℝ, V⟯),
          B (f • h₁) h₂ = f • B h₁ h₂ + (vectorFieldDerivation X f) • h₁) :=
  Iff.rfl

/-- Diagonal vanishing `B h h = 0` of a Kirillov bracket. -/
theorem IsKirillovBracket.apply_self
    {B : Cₛ^∞⟮I; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; ℝ, V⟯}
    (hB : IsKirillovBracket B) (h : Cₛ^∞⟮I; ℝ, V⟯) : B h h = 0 :=
  hB.1 h

/-- Cyclic Jacobi identity of a Kirillov bracket. -/
theorem IsKirillovBracket.jacobi
    {B : Cₛ^∞⟮I; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; ℝ, V⟯}
    (hB : IsKirillovBracket B) (h₁ h₂ h₃ : Cₛ^∞⟮I; ℝ, V⟯) :
    B h₁ (B h₂ h₃) + B h₂ (B h₃ h₁) + B h₃ (B h₁ h₂) = 0 :=
  hB.2.1 h₁ h₂ h₃

/-- Skew-symmetry `B h₁ h₂ = -B h₂ h₁` of a Kirillov bracket. -/
theorem IsKirillovBracket.skew
    {B : Cₛ^∞⟮I; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; ℝ, V⟯}
    (hB : IsKirillovBracket B) (h₁ h₂ : Cₛ^∞⟮I; ℝ, V⟯) : B h₁ h₂ = -B h₂ h₁ := by
  have h := hB.apply_self (h₁ + h₂)
  simp only [map_add, LinearMap.add_apply, hB.apply_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- The **symbol vector field** `X_{h₂} ∈ 𝔛(K)` of the derivation `B · h₂` associated to a section
`h₂` of a Kirillov structure. -/
def IsKirillovBracket.symbolVectorField
    {B : Cₛ^∞⟮I; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; ℝ, V⟯}
    (hB : IsKirillovBracket B) (h₂ : Cₛ^∞⟮I; ℝ, V⟯) :
    Cₛ^∞⟮I; E, (TangentSpace I : K → Type _)⟯ :=
  (hB.2.2 h₂).choose

/-- Characteristic derivation rule for `IsKirillovBracket.symbolVectorField`:
`B (f • h₁) h₂ = f • B h₁ h₂ + (X_{h₂}(f)) • h₁`. -/
theorem IsKirillovBracket.bracket_smul_left
    {B : Cₛ^∞⟮I; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; ℝ, V⟯}
    (hB : IsKirillovBracket B) (f : C^∞⟮I, K; ℝ⟯) (h₁ h₂ : Cₛ^∞⟮I; ℝ, V⟯) :
    B (f • h₁) h₂ = f • B h₁ h₂ + (vectorFieldDerivation (hB.symbolVectorField h₂) f) • h₁ :=
  (hB.2.2 h₂).choose_spec f h₁

/-- Right derivation rule for a Kirillov bracket:
`B h₁ (f • h₂) = f • B h₁ h₂ - (X_{h₁}(f)) • h₂`. -/
theorem IsKirillovBracket.bracket_smul_right
    {B : Cₛ^∞⟮I; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; ℝ, V⟯}
    (hB : IsKirillovBracket B) (f : C^∞⟮I, K; ℝ⟯) (h₁ h₂ : Cₛ^∞⟮I; ℝ, V⟯) :
    B h₁ (f • h₂) = f • B h₁ h₂ - (vectorFieldDerivation (hB.symbolVectorField h₁) f) • h₂ := by
  rw [hB.skew h₁ (f • h₂), hB.bracket_smul_left, hB.skew h₂ h₁]
  simp only [smul_neg, neg_add, neg_neg, sub_eq_add_neg]

end KirillovDefinition

section LineBundleNonvanishing

variable {E H K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace K] [ChartedSpace H K] [IsManifold I ∞ K] [T2Space K]
  {V : K → Type*} [TopologicalSpace (TotalSpace ℝ V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle ℝ V] [VectorBundle ℝ ℝ V] [ContMDiffVectorBundle ∞ ℝ V I]

/-- Every fiber of a smooth real line bundle admits a global smooth section nonvanishing at `x`. -/
theorem exists_section_apply_ne_zero (x : K) : ∃ h : Cₛ^∞⟮I; ℝ, V⟯, h x ≠ 0 := by
  let e := trivializationAt ℝ V x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt ℝ V x
  let v : V x := e.symmL ℝ x 1
  have hv : v ≠ 0 := by
    intro h0
    have h1 := e.continuousLinearMapAt_symmL (R := ℝ) hx (1 : ℝ)
    rw [show e.symmL ℝ x 1 = v from rfl, h0, map_zero] at h1
    exact one_ne_zero h1.symm
  obtain ⟨h, hh⟩ := ContMDiffSection.evalLinearMap_surjective (I := I) (F := ℝ) (V := V) ∞ x v
  refine ⟨h, ?_⟩
  rw [ContMDiffSection.evalLinearMap_apply] at hh
  rwa [hh]

/-- Scalar multiplication by a smooth function on smooth sections of a smooth real line bundle is
faithful: if `g • h = 0` for all `h ∈ Γ(V)`, then `g = 0`. -/
theorem eq_zero_of_forall_smul_section_eq_zero {g : C^∞⟮I, K; ℝ⟯}
    (hg : ∀ h : Cₛ^∞⟮I; ℝ, V⟯, g • h = 0) : g = 0 := by
  ext x
  obtain ⟨h, hh⟩ := exists_section_apply_ne_zero (I := I) (V := V) x
  have hx : (g • h) x = 0 := by rw [hg h]; rfl
  rw [ContMDiffSection.smul_apply] at hx
  exact (smul_eq_zero.mp hx).resolve_right hh

end LineBundleNonvanishing

section KirillovSymbolProperties

variable {E H K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace K] [ChartedSpace H K] [IsManifold I ∞ K] [T2Space K]
  [BoundarylessManifold I K]
  {V : K → Type*} [TopologicalSpace (TotalSpace ℝ V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle ℝ V] [VectorBundle ℝ ℝ V] [ContMDiffVectorBundle ∞ ℝ V I]

/-- If two smooth vector fields act identically on all smooth functions by differentiation, they
are equal. -/
theorem eq_of_vectorFieldDerivation_eq {X Y : Cₛ^∞⟮I; E, (TangentSpace I : K → Type _)⟯}
    (hXY : ∀ f : C^∞⟮I, K; ℝ⟯, vectorFieldDerivation X f = vectorFieldDerivation Y f) : X = Y := by
  have hD : vectorFieldDerivation X = vectorFieldDerivation Y := Derivation.ext hXY
  have h1 : derivationEquivSmoothVectorField (vectorFieldDerivation X) = X := by
    rw [← ContMDiffSection.derivationEquivSmoothVectorField_symm_apply]
    exact derivationEquivSmoothVectorField.apply_symm_apply X
  have h2 : derivationEquivSmoothVectorField (vectorFieldDerivation Y) = Y := by
    rw [← ContMDiffSection.derivationEquivSmoothVectorField_symm_apply]
    exact derivationEquivSmoothVectorField.apply_symm_apply Y
  rw [← h1, ← h2, hD]

/-- **Uniqueness of the symbol vector field**: the vector field `X` satisfying the Kirillov
derivation identity for `B · h₂` is uniquely determined. -/
theorem eq_of_kirillov_symbol_spec
    {B : Cₛ^∞⟮I; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; ℝ, V⟯} {h₂ : Cₛ^∞⟮I; ℝ, V⟯}
    {X Y : Cₛ^∞⟮I; E, (TangentSpace I : K → Type _)⟯}
    (hX : ∀ (f : C^∞⟮I, K; ℝ⟯) (h₁ : Cₛ^∞⟮I; ℝ, V⟯),
      B (f • h₁) h₂ = f • B h₁ h₂ + (vectorFieldDerivation X f) • h₁)
    (hY : ∀ (f : C^∞⟮I, K; ℝ⟯) (h₁ : Cₛ^∞⟮I; ℝ, V⟯),
      B (f • h₁) h₂ = f • B h₁ h₂ + (vectorFieldDerivation Y f) • h₁) :
    X = Y := by
  apply eq_of_vectorFieldDerivation_eq
  intro f
  apply sub_eq_zero.mp
  apply eq_zero_of_forall_smul_section_eq_zero (I := I) (V := V)
  intro h₁
  have h := (hX f h₁).symm.trans (hY f h₁)
  have h' : (vectorFieldDerivation X f) • h₁ = (vectorFieldDerivation Y f) • h₁ :=
    add_left_cancel h
  rw [sub_smul, h', sub_self]

/-- Uniqueness characterization of `IsKirillovBracket.symbolVectorField`. -/
theorem IsKirillovBracket.symbolVectorField_eq
    {B : Cₛ^∞⟮I; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; ℝ, V⟯}
    (hB : IsKirillovBracket B) {h₂ : Cₛ^∞⟮I; ℝ, V⟯}
    {X : Cₛ^∞⟮I; E, (TangentSpace I : K → Type _)⟯}
    (hX : ∀ (f : C^∞⟮I, K; ℝ⟯) (h₁ : Cₛ^∞⟮I; ℝ, V⟯),
      B (f • h₁) h₂ = f • B h₁ h₂ + (vectorFieldDerivation X f) • h₁) :
    hB.symbolVectorField h₂ = X :=
  eq_of_kirillov_symbol_spec (hB.bracket_smul_left · · h₂) hX

/-- The symbol vector field is additive in the Hamiltonian section. -/
@[simp] theorem IsKirillovBracket.symbolVectorField_add
    {B : Cₛ^∞⟮I; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; ℝ, V⟯}
    (hB : IsKirillovBracket B) (h₁ h₂ : Cₛ^∞⟮I; ℝ, V⟯) :
    hB.symbolVectorField (h₁ + h₂) = hB.symbolVectorField h₁ + hB.symbolVectorField h₂ := by
  apply hB.symbolVectorField_eq
  intro f s
  rw [map_add, map_add, hB.bracket_smul_left, hB.bracket_smul_left, map_add,
    add_apply, add_smul, smul_add]
  abel

/-- The symbol vector field is `ℝ`-homogeneous in the Hamiltonian section. -/
@[simp] theorem IsKirillovBracket.symbolVectorField_smul
    {B : Cₛ^∞⟮I; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; ℝ, V⟯}
    (hB : IsKirillovBracket B) (c : ℝ) (h : Cₛ^∞⟮I; ℝ, V⟯) :
    hB.symbolVectorField (c • h) = c • hB.symbolVectorField h := by
  apply hB.symbolVectorField_eq
  intro f s
  rw [map_smul, hB.bracket_smul_left f s h, map_smul, map_smul,
    smul_apply, smul_add, smul_comm c f, smul_assoc]

/-- The symbol vector field of `0` is `0`. -/
@[simp] theorem IsKirillovBracket.symbolVectorField_zero
    {B : Cₛ^∞⟮I; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; ℝ, V⟯}
    (hB : IsKirillovBracket B) : hB.symbolVectorField 0 = 0 := by
  simpa using hB.symbolVectorField_smul 0 0

/-- **Lie bracket of symbol vector fields**: for any Kirillov bracket `B`, the map
`h ↦ X_h` is a Lie algebra anti-homomorphism: `[X_{h₁}, X_{h₂}] = -X_{B h₁ h₂}`
(corresponding to the convention `B (f • s) h = f • B s h + X_h(f) • s`). -/
theorem IsKirillovBracket.mlieBracket_symbolVectorField
    {B : Cₛ^∞⟮I; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; ℝ, V⟯}
    (hB : IsKirillovBracket B) (h₁ h₂ : Cₛ^∞⟮I; ℝ, V⟯) (x : K) :
    mlieBracket I (hB.symbolVectorField h₁) (hB.symbolVectorField h₂) x =
      -hB.symbolVectorField (B h₁ h₂) x := by
  let D₁ := vectorFieldDerivation (hB.symbolVectorField h₁)
  let D₂ := vectorFieldDerivation (hB.symbolVectorField h₂)
  let D₁₂ := vectorFieldDerivation (hB.symbolVectorField (B h₁ h₂))
  have hcomm : ⁅D₁, D₂⁆ = -D₁₂ := by
    refine Derivation.ext fun f ↦ ?_
    apply sub_eq_zero.mp
    apply eq_zero_of_forall_smul_section_eq_zero (I := I) (V := V)
    intro s
    have hjac1 : B (f • s) (B h₁ h₂) + B h₁ (B h₂ (f • s)) + B h₂ (B (f • s) h₁) = 0 :=
      hB.jacobi (f • s) h₁ h₂
    have hjac0 : B s (B h₁ h₂) + B h₁ (B h₂ s) + B h₂ (B s h₁) = 0 :=
      hB.jacobi s h₁ h₂
    have h1 : B (f • s) (B h₁ h₂) = f • B s (B h₁ h₂) + (D₁₂ f) • s :=
      hB.bracket_smul_left f s (B h₁ h₂)
    have h2 : B h₂ (B (f • s) h₁) =
        f • B h₂ (B s h₁) - (D₂ f) • B s h₁ +
          (D₁ f) • B h₂ s - (D₂ (D₁ f)) • s := by
      rw [hB.bracket_smul_left f s h₁, map_add, hB.bracket_smul_right f h₂ (B s h₁),
        hB.bracket_smul_right (D₁ f) h₂ s]
      abel
    have h3 : B h₁ (B h₂ (f • s)) =
        f • B h₁ (B h₂ s) - (D₁ f) • B h₂ s +
          (D₂ f) • B s h₁ + (D₁ (D₂ f)) • s := by
      rw [hB.bracket_smul_right f h₂ s, map_sub, hB.bracket_smul_right f h₁ (B h₂ s),
        hB.bracket_smul_right (D₂ f) h₁ s, hB.skew h₁ s, smul_neg]
      abel
    have hsum : (D₁₂ f + D₁ (D₂ f) - D₂ (D₁ f)) • s = 0 := by
      have htot := hjac1
      rw [h1, h2, h3] at htot
      have hf0 : f • (B s (B h₁ h₂) + B h₁ (B h₂ s) + B h₂ (B s h₁)) = 0 := by
        rw [hjac0, smul_zero]
      rw [smul_add, smul_add] at hf0
      calc (D₁₂ f + D₁ (D₂ f) - D₂ (D₁ f)) • s
          = (D₁₂ f) • s + (D₁ (D₂ f)) • s - (D₂ (D₁ f)) • s := by
              rw [sub_smul, add_smul]
        _ = (f • B s (B h₁ h₂) + (D₁₂ f) • s +
              (f • B h₁ (B h₂ s) - (D₁ f) • B h₂ s + (D₂ f) • B s h₁ + (D₁ (D₂ f)) • s) +
              (f • B h₂ (B s h₁) - (D₂ f) • B s h₁ + (D₁ f) • B h₂ s - (D₂ (D₁ f)) • s)) -
            (f • B s (B h₁ h₂) + f • B h₁ (B h₂ s) + f • B h₂ (B s h₁)) := by abel
        _ = 0 - 0 := by rw [htot, hf0]
        _ = 0 := sub_self 0
    have hcomm_apply : (⁅D₁, D₂⁆ f - (-D₁₂) f) = D₁₂ f + D₁ (D₂ f) - D₂ (D₁ f) := by
      rw [Derivation.commutator_apply, neg_apply, sub_neg_eq_add]
      ring
    rw [hcomm_apply]
    exact hsum
  have hvf := Derivation.vectorField_lie D₁ D₂ x
  have hneg : (-D₁₂).vectorField x = -D₁₂.vectorField x := by
    have := D₁₂.vectorField_const_smul (-1 : ℝ) x
    simpa only [neg_one_smul] using this
  have hD₁ : D₁.vectorField = ⇑(hB.symbolVectorField h₁) :=
    funext (ContMDiffSection.vectorField_vectorFieldDerivation _)
  have hD₂ : D₂.vectorField = ⇑(hB.symbolVectorField h₂) :=
    funext (ContMDiffSection.vectorField_vectorFieldDerivation _)
  have hD₁₂ : D₁₂.vectorField x = hB.symbolVectorField (B h₁ h₂) x :=
    ContMDiffSection.vectorField_vectorFieldDerivation _ x
  rw [hcomm, hneg, hD₁, hD₂, hD₁₂] at hvf
  exact hvf.symm

end KirillovSymbolProperties

section TrivialLineBundleBasic

variable {E H K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace K] [ChartedSpace H K]

/-- Canonical `C^∞(K, ℝ)`-linear equivalence identifying smooth sections of the trivial real line
bundle `Bundle.Trivial K ℝ` with smooth functions `C^∞⟮I, K; ℝ⟯`. -/
def trivialLineSectionEquiv :
    Cₛ^∞⟮I; ℝ, Bundle.Trivial K ℝ⟯ ≃ₗ[C^∞⟮I, K; ℝ⟯] C^∞⟮I, K; ℝ⟯ where
  toFun s := ⟨fun x ↦ s x, fun x ↦ (Bundle.contMDiffAt_totalSpace_iff.mp (s.contMDiff x)).2⟩
  invFun f := ⟨fun x ↦ f x, fun x ↦
    Bundle.contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_id, f.contMDiff.contMDiffAt⟩⟩
  left_inv s := ContMDiffSection.ext fun _ ↦ rfl
  right_inv f := ContMDiffMap.ext fun _ ↦ rfl
  map_add' _ _ := ContMDiffMap.ext fun _ ↦ rfl
  map_smul' f s := ContMDiffMap.ext fun x ↦ by
    change (f • s) x = (f * ⟨fun y ↦ s y, _⟩) x
    rw [ContMDiffSection.smul_apply]
    rfl

@[simp] theorem trivialLineSectionEquiv_apply (s : Cₛ^∞⟮I; ℝ, Bundle.Trivial K ℝ⟯) (x : K) :
    trivialLineSectionEquiv s x = s x := by
  rfl

@[simp] theorem trivialLineSectionEquiv_symm_apply (f : C^∞⟮I, K; ℝ⟯) (x : K) :
    (trivialLineSectionEquiv (I := I) (K := K)).symm f x = f x := by
  rfl

/-- Transport a real bilinear bracket on `C^∞⟮I, K; ℝ⟯` to a real bilinear bracket on smooth
sections of the trivial line bundle `Bundle.Trivial K ℝ`. -/
def trivialLineBracket (J : C^∞⟮I, K; ℝ⟯ →ₗ[ℝ] C^∞⟮I, K; ℝ⟯ →ₗ[ℝ] C^∞⟮I, K; ℝ⟯) :
    Cₛ^∞⟮I; ℝ, Bundle.Trivial K ℝ⟯ →ₗ[ℝ]
      Cₛ^∞⟮I; ℝ, Bundle.Trivial K ℝ⟯ →ₗ[ℝ]
        Cₛ^∞⟮I; ℝ, Bundle.Trivial K ℝ⟯ :=
  let e : Cₛ^∞⟮I; ℝ, Bundle.Trivial K ℝ⟯ ≃ₗ[ℝ] C^∞⟮I, K; ℝ⟯ :=
    trivialLineSectionEquiv.restrictScalars ℝ
  { toFun := fun s₁ ↦
      { toFun := fun s₂ ↦ e.symm (J (e s₁) (e s₂))
        map_add' := fun s₂ s₃ ↦ by simp only [map_add]
        map_smul' := fun c s₂ ↦ by simp only [map_smul, RingHom.id_apply] }
    map_add' := fun s₁ s₂ ↦ LinearMap.ext fun s₃ ↦ by
      simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
    map_smul' := fun c s₁ ↦ LinearMap.ext fun s₂ ↦ by
      simp only [map_smul, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
        RingHom.id_apply] }

@[simp] theorem trivialLineBracket_apply
    (J : C^∞⟮I, K; ℝ⟯ →ₗ[ℝ] C^∞⟮I, K; ℝ⟯ →ₗ[ℝ] C^∞⟮I, K; ℝ⟯)
    (s₁ s₂ : Cₛ^∞⟮I; ℝ, Bundle.Trivial K ℝ⟯) (x : K) :
    trivialLineBracket J s₁ s₂ x = J (trivialLineSectionEquiv s₁) (trivialLineSectionEquiv s₂) x :=
  trivialLineSectionEquiv_symm_apply _ x

@[simp] theorem trivialLineSectionEquiv_trivialLineBracket
    (J : C^∞⟮I, K; ℝ⟯ →ₗ[ℝ] C^∞⟮I, K; ℝ⟯ →ₗ[ℝ] C^∞⟮I, K; ℝ⟯)
    (s₁ s₂ : Cₛ^∞⟮I; ℝ, Bundle.Trivial K ℝ⟯) :
    trivialLineSectionEquiv (trivialLineBracket J s₁ s₂) =
      J (trivialLineSectionEquiv s₁) (trivialLineSectionEquiv s₂) := by
  ext x
  exact (trivialLineSectionEquiv_apply _ x).trans (trivialLineBracket_apply J s₁ s₂ x)

end TrivialLineBundleBasic

section TrivialLineBundle

variable {E H K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace K] [ChartedSpace H K] [IsManifold I ∞ K] [T2Space K]
  [BoundarylessManifold I K]

private theorem trivialLineBracket_smul_left_eq
    {J : C^∞⟮I, K; ℝ⟯ →ₗ[ℝ] C^∞⟮I, K; ℝ⟯ →ₗ[ℝ] C^∞⟮I, K; ℝ⟯}
    (hJ : J.IsJacobiBracket) (f : C^∞⟮I, K; ℝ⟯) (s₁ s₂ : Cₛ^∞⟮I; ℝ, Bundle.Trivial K ℝ⟯) :
    trivialLineBracket J (f • s₁) s₂ =
      f • trivialLineBracket J s₁ s₂ +
        (vectorFieldDerivation (-hJ.jacobiHamiltonianVectorField (trivialLineSectionEquiv s₂)) f) •
          s₁ := by
  ext x
  have hleft := hJ.leibniz_left f (trivialLineSectionEquiv s₁) (trivialLineSectionEquiv s₂)
  have hder := hJ.mvfderiv_jacobiHamiltonianVectorField (trivialLineSectionEquiv s₂) f x
  have hskew1 : J f (trivialLineSectionEquiv s₂) x = -J (trivialLineSectionEquiv s₂) f x := by
    rw [hJ.skew f]; rfl
  have hskew2 : J 1 (trivialLineSectionEquiv s₂) x = -J (trivialLineSectionEquiv s₂) 1 x := by
    rw [hJ.skew 1]; rfl
  have hleft_x := congrArg (fun g : C^∞⟮I, K; ℝ⟯ ↦ g x) hleft
  simp only [ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.smul_apply,
    trivialLineBracket_apply, map_neg, neg_apply, ContMDiffMap.coe_neg, Pi.neg_apply,
    ContMDiffSection.vectorFieldDerivation_apply_apply, hder, smul_eq_mul,
    LinearEquiv.map_smul]
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, Pi.add_apply,
    Pi.sub_apply, Pi.mul_apply, hskew1, hskew2, trivialLineSectionEquiv_apply] at hleft_x
  change J (f * trivialLineSectionEquiv s₁) (trivialLineSectionEquiv s₂) x = _
  rw [hleft_x]
  ring

/-- **Trivial Kirillov structures are Jacobi structures**: a bilinear bracket `J` on `C^∞⟮I, K; ℝ⟯`
is a Jacobi bracket if and only if its transport to the trivial real line bundle
`Bundle.Trivial K ℝ` is a Kirillov bracket. -/
theorem isKirillovBracket_trivialLineBracket_iff
    (J : C^∞⟮I, K; ℝ⟯ →ₗ[ℝ] C^∞⟮I, K; ℝ⟯ →ₗ[ℝ] C^∞⟮I, K; ℝ⟯) :
    IsKirillovBracket (trivialLineBracket J) ↔ J.IsJacobiBracket := by
  rw [isKirillovBracket_iff, LinearMap.isJacobiBracket_iff_leibniz]
  constructor
  · rintro ⟨hself, hjac, hsym⟩
    have hself' : ∀ f : C^∞⟮I, K; ℝ⟯, J f f = 0 := fun f ↦ by
      have h := hself (trivialLineSectionEquiv.symm f)
      ext x
      simpa using congrArg (fun s : Cₛ^∞⟮I; ℝ, Bundle.Trivial K ℝ⟯ ↦ s x) h
    have hskew : ∀ f g : C^∞⟮I, K; ℝ⟯, J f g = -J g f := fun f g ↦ by
      have h := hself' (f + g)
      simp only [map_add, LinearMap.add_apply, hself', zero_add, add_zero] at h
      exact eq_neg_of_add_eq_zero_right h
    refine ⟨hself', fun f g k ↦ ?_, fun f g k ↦ ?_⟩
    · have h := hjac (trivialLineSectionEquiv.symm f) (trivialLineSectionEquiv.symm g)
        (trivialLineSectionEquiv.symm k)
      ext x
      have hx := congrArg (fun s : Cₛ^∞⟮I; ℝ, Bundle.Trivial K ℝ⟯ ↦ s x) h
      simpa [trivialLineSectionEquiv_trivialLineBracket] using hx
    · obtain ⟨X, hX⟩ := hsym (trivialLineSectionEquiv.symm f)
      have hmul : ∀ a b : C^∞⟮I, K; ℝ⟯,
          J (a * b) f = a * J b f + vectorFieldDerivation X a * b := by
        intro a b
        have h := hX a (trivialLineSectionEquiv.symm b)
        ext x
        have hx := congrArg (fun s : Cₛ^∞⟮I; ℝ, Bundle.Trivial K ℝ⟯ ↦ s x) h
        simp only [ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.smul_apply,
          trivialLineBracket_apply, LinearEquiv.map_smul, LinearEquiv.apply_symm_apply,
          trivialLineSectionEquiv_symm_apply, smul_eq_mul] at hx
        simpa only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply,
          Pi.mul_apply] using hx
      have h1 := hmul g 1
      rw [mul_one, mul_one] at h1
      have hX_eq : vectorFieldDerivation X g = J g f - g * J 1 f := by
        linear_combination h1.symm
      have hgk := hmul g k
      rw [hX_eq] at hgk
      rw [hskew f (g * k), hgk, hskew f k, hskew f g, hskew f 1]
      ring
  · rintro ⟨hself, hjac, hleib⟩
    have hJ : J.IsJacobiBracket :=
      (LinearMap.isJacobiBracket_iff_leibniz J).mpr ⟨hself, hjac, hleib⟩
    refine ⟨fun s ↦ by ext x; simp [hself], fun s₁ s₂ s₃ ↦ by
      ext x
      have h := congrArg (fun f : C^∞⟮I, K; ℝ⟯ ↦ f x)
        (hjac (trivialLineSectionEquiv s₁) (trivialLineSectionEquiv s₂)
          (trivialLineSectionEquiv s₃))
      simpa [trivialLineSectionEquiv_trivialLineBracket] using h, fun s₂ ↦ ?_⟩
    exact ⟨-hJ.jacobiHamiltonianVectorField (trivialLineSectionEquiv s₂),
      fun f s₁ ↦ trivialLineBracket_smul_left_eq hJ f s₁ s₂⟩

/-- On the trivial line bundle `Bundle.Trivial K ℝ`, the Kirillov symbol of `s₂` for
`trivialLineBracket J` equals the negative of `hJ.jacobiHamiltonianVectorField` (since
`hJ.jacobiHamiltonianVectorField` corresponds to the first-slot convention `J h ·`, whereas the
Kirillov symbol corresponds to the second-slot convention `J · h`). -/
theorem symbolVectorField_trivialLineBracket
    {J : C^∞⟮I, K; ℝ⟯ →ₗ[ℝ] C^∞⟮I, K; ℝ⟯ →ₗ[ℝ] C^∞⟮I, K; ℝ⟯}
    (hJ : J.IsJacobiBracket) (s₂ : Cₛ^∞⟮I; ℝ, Bundle.Trivial K ℝ⟯) :
    ((isKirillovBracket_trivialLineBracket_iff J).mpr hJ).symbolVectorField s₂ =
      -hJ.jacobiHamiltonianVectorField (trivialLineSectionEquiv s₂) :=
  ((isKirillovBracket_trivialLineBracket_iff J).mpr hJ).symbolVectorField_eq
    fun f s₁ ↦ trivialLineBracket_smul_left_eq hJ f s₁ s₂

end TrivialLineBundle

end Kirillov
