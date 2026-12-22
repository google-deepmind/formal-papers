module

public import PaperLib.Geometry.Contact.AlmostContactMetric
public import PaperLib.Geometry.Contact.SasakianSphere
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.Riemannian.Coercive
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Related

/-!
# Framed Metric `φ`-Structures, `S`-Manifolds, and Kenmotsu `S`-Manifolds

Pointwise and smooth Riemannian `s`-framed metric `φ`-structures
`(φ, ξ₁, …, ξₛ, η₁, …, ηₛ, g)` (`s : ℕ` indexed by `Fin s`), generalizing almost contact
metric structures (`s = 1`) and almost Hermitian manifolds (`s = 0`), together with the theories
of `S`-manifolds and Kenmotsu `S`-manifolds (generalized Kenmotsu manifolds).

## Main declarations

- **Pointwise `s`-framed `φ`-structures (`ContactGeometry`)**:
  `FramedPhiStructure`, `FramedPhiStructure.η_φ`, `FramedPhiStructure.φ_φ_φ`,
  `FramedPhiStructure.linearIndependent_ξ`, `FramedPhiStructure.ξ_ne_zero`,
  `FramedPhiStructure.ker_φ`, `FramedPhiStructure.range_φ`,
  `FramedPhiStructure.isCompl_span_ξ_iInf_ker_η`,
  `FramedPhiStructure.ofAlmostContact`, `FramedPhiStructure.toAlmostContact`,
  `FramedPhiStructure.IsMetricCompatible` with `inner_ξ_right`, `inner_ξ_ξ`, `orthonormal_ξ`,
  and `inner_φ_left`.
- **Smooth Riemannian `s`-framed metric `φ`-structures (`ContactGeometry`)**:
  `FramedMetricPhiStructure`, accessors `φ`, `ξ`, `η`, smoothness `contMDiff_η_apply`,
  `mdifferentiableAt_η_apply`, `mdifferentiableAt_φ_apply`, covariant derivative `covDerivPhi`,
  `covDerivPhi_ξ`, `η_covDeriv_ξ_add`, and `ofAlmostContactMetric`.
- **`S`-manifolds and Kenmotsu `S`-manifolds (`ContactGeometry`)**:
  `FramedMetricPhiStructure.IsSManifold`, `FramedMetricPhiStructure.IsKenmotsuSManifold`,
  `IsSManifold.covDerivEta_eq`, `IsKenmotsuSManifold.covDerivEta_eq`,
  `IsSManifold.not_isKenmotsuSManifold`, `isSManifold_of_isAlphaSasakian`, and
  `isKenmotsuSManifold_of_isBetaKenmotsu`.
- **Nontrivial positive and negative witnesses (`ContactGeometry`)**:
  - `stdSphere3FramedPhi`: `S³` as a non-degenerate `1`-framed `S`-manifold
    (`isSManifold_stdSphere3FramedPhi`, `not_isKenmotsuSManifold_stdSphere3FramedPhi`).
  - `KenmotsuS7` and `kenmotsuS7FramedPhi`: `7`-dimensional warped-product Kenmotsu `S`-manifold
    with `s = 3` (`isKenmotsuSManifold_kenmotsuS7FramedPhi`, `exists_φ_ne_zero_kenmotsuS7FramedPhi`,
    `not_isSManifold_kenmotsuS7FramedPhi`).
  - `stdCosymplecticR3FramedPhi`: flat cosymplectic `ℝ³` is neither `IsSManifold` nor
    `IsKenmotsuSManifold`.

## References

* Payel Karmakar, *CR-submanifolds of Some Lorentzian Manifolds and K-manifolds*,
  arXiv:2106.04946 (2021) (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace ContactGeometry

open TauCeti (AlmostContactStructure)

/-! ### 1. Pointwise `s`-Framed `φ`-Structures -/

/-- A pointwise `s`-framed `φ`-structure on a real vector space `V` consists of an endomorphism
`φ : V →ₗ[ℝ] V`, characteristic vectors `ξ : Fin s → V`, and dual functionals
`η : Fin s → Module.Dual ℝ V` satisfying `η α (ξ β) = δ_{αβ}`, `φ (ξ α) = 0`, and
`φ (φ v) = -v + ∑ α, η α v • ξ α`. -/
structure FramedPhiStructure (s : ℕ) (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- The real-linear endomorphism `φ`. -/
  φ : V →ₗ[ℝ] V
  /-- The `s` characteristic (Reeb) vectors `ξ α`. -/
  ξ : Fin s → V
  /-- The `s` contact-type covectors `η α`. -/
  η : Fin s → Module.Dual ℝ V
  /-- Orthonormality pairing `η α (ξ β) = δ_{αβ}`. -/
  η_ξ : ∀ α β : Fin s, η α (ξ β) = if α = β then 1 else 0
  /-- Kernel condition `φ (ξ α) = 0`. -/
  φ_ξ : ∀ α : Fin s, φ (ξ α) = 0
  /-- Defining identity `φ (φ v) = -v + ∑ α, η α v • ξ α`. -/
  φ_apply_φ : ∀ v : V, φ (φ v) = -v + ∑ α : Fin s, η α v • ξ α

namespace FramedPhiStructure

section Module

variable {s : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Coercion of a `FramedPhiStructure` to a function via its endomorphism `φ`. -/
instance instCoeFun : CoeFun (FramedPhiStructure s V) (fun _ ↦ V → V) :=
  ⟨fun S ↦ S.φ⟩

/-- Two `s`-framed `φ`-structures with the same `φ`, `ξ`, and `η` are equal. -/
@[ext]
theorem ext {S₁ S₂ : FramedPhiStructure s V}
    (hφ : ∀ v, S₁.φ v = S₂.φ v) (hξ : ∀ α, S₁.ξ α = S₂.ξ α)
    (hη : ∀ α v, S₁.η α v = S₂.η α v) : S₁ = S₂ := by
  cases S₁; cases S₂; simp only [mk.injEq]
  exact ⟨LinearMap.ext hφ, funext hξ, funext fun α ↦ LinearMap.ext (hη α)⟩

attribute [simp, grind =] FramedPhiStructure.η_ξ FramedPhiStructure.φ_ξ
  FramedPhiStructure.φ_apply_φ

/-- Diagonal normalization `η α (ξ α) = 1`. -/
theorem η_ξ_self (S : FramedPhiStructure s V) (α : Fin s) : S.η α (S.ξ α) = 1 := by simp

/-- Off-diagonal orthogonality `η α (ξ β) = 0` for `α ≠ β`. -/
theorem η_ξ_of_ne (S : FramedPhiStructure s V) {α β : Fin s} (h : α ≠ β) :
    S.η α (S.ξ β) = 0 := by simp [h]

/-- Applying `φ` three times negates `φ v`: `φ (φ (φ v)) = -φ v`. -/
@[grind =]
theorem φ_φ_φ (S : FramedPhiStructure s V) (v : V) :
    S.φ (S.φ (S.φ v)) = -S.φ v := by
  rw [S.φ_apply_φ v, map_add, map_neg, map_sum]; simp

/-- The cubic `f`-structure identity `φ³ + φ = 0`. -/
theorem φ_φ_φ_add_φ (S : FramedPhiStructure s V) (v : V) :
    S.φ (S.φ (S.φ v)) + S.φ v = 0 := by rw [S.φ_φ_φ, neg_add_cancel]

/-- Each covector `η α` vanishes on the image of `φ`. -/
@[simp, grind =]
theorem η_φ (S : FramedPhiStructure s V) (α : Fin s) (v : V) : S.η α (S.φ v) = 0 := by
  have h1 := S.φ_φ_φ v
  rw [S.φ_apply_φ (S.φ v)] at h1
  have hsum : ∑ β : Fin s, S.η β (S.φ v) • S.ξ β = 0 := by
    have hadd := congrArg (fun x ↦ S.φ v + x) h1
    rwa [add_neg_cancel_left, add_neg_cancel] at hadd
  have hη := congrArg (S.η α) hsum
  rw [map_sum, map_zero] at hη; simpa [S.η_ξ] using hη

/-- The characteristic vectors `S.ξ` are linearly independent over `ℝ`. -/
theorem linearIndependent_ξ (S : FramedPhiStructure s V) : LinearIndependent ℝ S.ξ := by
  rw [Fintype.linearIndependent_iff]; intro g hg α
  have h := congrArg (S.η α) hg
  rw [map_sum, map_zero] at h; simpa [S.η_ξ] using h

/-- Each characteristic vector `S.ξ α` is nonzero. -/
theorem ξ_ne_zero (S : FramedPhiStructure s V) (α : Fin s) : S.ξ α ≠ 0 :=
  S.linearIndependent_ξ.ne_zero α

/-- Each covector `S.η α` is nonzero. -/
theorem η_ne_zero (S : FramedPhiStructure s V) (α : Fin s) : S.η α ≠ 0 := by
  intro h; have h1 := S.η_ξ_self α; rw [h, LinearMap.zero_apply] at h1; exact zero_ne_one h1

/-- The kernel of `φ` is the subspace spanned by the characteristic vectors `ξ α`. -/
theorem ker_φ (S : FramedPhiStructure s V) :
    LinearMap.ker S.φ = Submodule.span ℝ (Set.range S.ξ) := by
  ext v; rw [LinearMap.mem_ker, Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun hv ↦ ⟨fun α ↦ S.η α v, ?_⟩, ?_⟩
  · have h := S.φ_apply_φ v
    rw [hv, map_zero, neg_add_eq_sub, eq_comm, sub_eq_zero] at h; exact h
  · rintro ⟨c, rfl⟩; simp

/-- The range of `φ` is the joint kernel `⋂ α, ker (η α)`. -/
theorem range_φ (S : FramedPhiStructure s V) :
    LinearMap.range S.φ = ⨅ α : Fin s, LinearMap.ker (S.η α) := by
  ext w; rw [LinearMap.mem_range, Submodule.mem_iInf]
  refine ⟨?_, fun hw ↦ ⟨-S.φ w, ?_⟩⟩
  · rintro ⟨v, rfl⟩ α; exact LinearMap.mem_ker.mpr (S.η_φ α v)
  · simp only [LinearMap.mem_ker] at hw; simp [hw]

/-- Direct-sum decomposition `V = span {ξ α} ⊕ ⋂ α, ker (η α)`. -/
theorem isCompl_span_ξ_iInf_ker_η (S : FramedPhiStructure s V) :
    IsCompl (Submodule.span ℝ (Set.range S.ξ)) (⨅ α : Fin s, LinearMap.ker (S.η α)) := by
  rw [isCompl_iff, disjoint_iff, eq_bot_iff, codisjoint_iff, eq_top_iff]
  refine ⟨fun v hv ↦ ?_, fun v _ ↦ ?_⟩
  · rw [Submodule.mem_inf, Submodule.mem_span_range_iff_exists_fun, Submodule.mem_iInf] at hv
    obtain ⟨⟨c, rfl⟩, hker⟩ := hv
    have hc : ∀ α, c α = 0 := fun α ↦ by
      simpa [map_sum, map_smul, S.η_ξ] using LinearMap.mem_ker.mp (hker α)
    simp [hc]
  · rw [show v = (∑ α, S.η α v • S.ξ α) + (v - ∑ α, S.η α v • S.ξ α) by abel]
    refine Submodule.add_mem_sup (Submodule.sum_mem _ fun α _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)) ?_
    rw [Submodule.mem_iInf]; intro β
    rw [LinearMap.mem_ker, map_sub, map_sum]; simp [S.η_ξ]

/-- Negating `φ` preserves all axioms of a `FramedPhiStructure`. -/
@[expose] def negPhi (S : FramedPhiStructure s V) : FramedPhiStructure s V where
  φ := -S.φ; ξ := S.ξ; η := S.η; η_ξ := S.η_ξ
  φ_ξ α := by simp
  φ_apply_φ v := by simp

theorem negPhi_def (S : FramedPhiStructure s V) :
    S.negPhi = ⟨-S.φ, S.ξ, S.η, S.η_ξ, fun α ↦ by simp, fun v ↦ by simp⟩ := rfl

@[simp, grind =] theorem negPhi_φ (S : FramedPhiStructure s V) : S.negPhi.φ = -S.φ := rfl

@[simp, grind =] theorem negPhi_ξ (S : FramedPhiStructure s V) : S.negPhi.ξ = S.ξ := rfl

@[simp, grind =] theorem negPhi_η (S : FramedPhiStructure s V) : S.negPhi.η = S.η := rfl

/-- Lift a pointwise `AlmostContactStructure` to a `1`-framed `φ`-structure. -/
@[expose] def ofAlmostContact (S : AlmostContactStructure V) : FramedPhiStructure 1 V where
  φ := S.φ; ξ := fun _ ↦ S.ξ; η := fun _ ↦ S.η
  η_ξ α β := by fin_cases α; fin_cases β; simp [S.η_ξ]
  φ_ξ _ := S.φ_ξ
  φ_apply_φ v := by simp [S.φ_apply_φ]

@[simp, grind =] theorem ofAlmostContact_φ (S : AlmostContactStructure V) :
    (ofAlmostContact S).φ = S.φ := rfl

@[simp, grind =] theorem ofAlmostContact_ξ (S : AlmostContactStructure V) (α : Fin 1) :
    (ofAlmostContact S).ξ α = S.ξ := rfl

@[simp, grind =] theorem ofAlmostContact_η (S : AlmostContactStructure V) (α : Fin 1) :
    (ofAlmostContact S).η α = S.η := rfl

/-- Project a `1`-framed `φ`-structure to a pointwise `AlmostContactStructure`. -/
@[expose] def toAlmostContact (S : FramedPhiStructure 1 V) : AlmostContactStructure V where
  φ := S.φ; ξ := S.ξ 0; η := S.η 0
  η_ξ := S.η_ξ_self 0
  φ_apply_φ v := by simp [S.φ_apply_φ v]

@[simp, grind =] theorem toAlmostContact_φ (S : FramedPhiStructure 1 V) :
    S.toAlmostContact.φ = S.φ := rfl

@[simp, grind =] theorem toAlmostContact_ξ (S : FramedPhiStructure 1 V) :
    S.toAlmostContact.ξ = S.ξ 0 := rfl

@[simp, grind =] theorem toAlmostContact_η (S : FramedPhiStructure 1 V) :
    S.toAlmostContact.η = S.η 0 := rfl

@[simp] theorem toAlmostContact_ofAlmostContact (S : AlmostContactStructure V) :
    (ofAlmostContact S).toAlmostContact = S := by ext <;> rfl

@[simp] theorem ofAlmostContact_toAlmostContact (S : FramedPhiStructure 1 V) :
    ofAlmostContact S.toAlmostContact = S := by ext v <;> simp [Fin.eq_zero]

end Module

/-! #### Pointwise Metric Compatibility -/

section Inner

variable {s : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A `FramedPhiStructure` on a real inner product space `V` is **metric compatible** if
`⟪φ u, φ v⟫ = ⟪u, v⟫ - ∑ α, η α u * η α v` for all `u, v : V`. -/
@[expose] def IsMetricCompatible (S : FramedPhiStructure s V) : Prop :=
  ∀ u v : V, inner ℝ (S.φ u) (S.φ v) = inner ℝ u v - ∑ α : Fin s, S.η α u * S.η α v

/-- Unfolding lemma for `FramedPhiStructure.IsMetricCompatible`. -/
theorem isMetricCompatible_def (S : FramedPhiStructure s V) :
    S.IsMetricCompatible ↔
      ∀ u v : V, inner ℝ (S.φ u) (S.φ v) = inner ℝ u v - ∑ α : Fin s, S.η α u * S.η α v :=
  Iff.rfl

/-- Characterization of `FramedPhiStructure.IsMetricCompatible`. -/
@[grind =]
theorem isMetricCompatible_iff (S : FramedPhiStructure s V) :
    S.IsMetricCompatible ↔
      ∀ u v : V, inner ℝ (S.φ u) (S.φ v) = inner ℝ u v - ∑ α : Fin s, S.η α u * S.η α v :=
  Iff.rfl

namespace IsMetricCompatible

variable {S : FramedPhiStructure s V}

/-- Compatibility identity `⟪φ u, φ v⟫ = ⟪u, v⟫ - ∑ α, η α u * η α v`. -/
theorem inner_φ_φ (h : S.IsMetricCompatible) (u v : V) :
    inner ℝ (S.φ u) (S.φ v) = inner ℝ u v - ∑ α : Fin s, S.η α u * S.η α v :=
  h u v

/-- Pairing with `ξ α` on the right recovers `η α`: `⟪u, ξ α⟫ = η α u`. -/
theorem inner_ξ_right (h : S.IsMetricCompatible) (u : V) (α : Fin s) :
    inner ℝ u (S.ξ α) = S.η α u := by
  have h1 := h.inner_φ_φ u (S.ξ α)
  simp only [S.φ_ξ, inner_zero_right, S.η_ξ, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
  linarith

/-- Pairing with `ξ α` on the left recovers `η α`: `⟪ξ α, u⟫ = η α u`. -/
theorem inner_ξ_left (h : S.IsMetricCompatible) (α : Fin s) (u : V) :
    inner ℝ (S.ξ α) u = S.η α u := by rw [real_inner_comm, h.inner_ξ_right]

/-- Orthonormality of the frame: `⟪ξ α, ξ β⟫ = δ_{αβ}`. -/
theorem inner_ξ_ξ (h : S.IsMetricCompatible) (α β : Fin s) :
    inner ℝ (S.ξ α) (S.ξ β) = if α = β then 1 else 0 := by
  rw [h.inner_ξ_right, S.η_ξ]; simp only [eq_comm]

/-- The characteristic vectors `S.ξ` form an orthonormal family. -/
theorem orthonormal_ξ (h : S.IsMetricCompatible) : Orthonormal ℝ S.ξ := by
  rw [orthonormal_iff_ite]; exact h.inner_ξ_ξ

/-- Each characteristic vector `S.ξ α` has unit norm. -/
theorem norm_ξ (h : S.IsMetricCompatible) (α : Fin s) : ‖S.ξ α‖ = 1 :=
  h.orthonormal_ξ.norm_eq_one α

/-- Skew-adjointness of `φ`: `⟪φ u, v⟫ = -⟪u, φ v⟫`. -/
theorem inner_φ_left (h : S.IsMetricCompatible) (u v : V) :
    inner ℝ (S.φ u) v = -inner ℝ u (S.φ v) := by
  have h1 := h.inner_φ_φ u (S.φ v)
  rw [S.φ_apply_φ, inner_add_right, inner_neg_right, inner_sum] at h1
  simp only [real_inner_smul_right, h.inner_ξ_right, S.η_φ, mul_zero,
    Finset.sum_const_zero, add_zero, sub_zero] at h1
  linarith

/-- Skew-adjointness of `φ` on the right: `⟪u, φ v⟫ = -⟪φ u, v⟫`. -/
theorem inner_φ_right (h : S.IsMetricCompatible) (u v : V) :
    inner ℝ u (S.φ v) = -inner ℝ (S.φ u) v := by rw [h.inner_φ_left, neg_neg]

/-- Orthogonality of `φ u` and `u`: `⟪φ u, u⟫ = 0`. -/
theorem inner_φ_self (h : S.IsMetricCompatible) (u : V) :
    inner ℝ (S.φ u) u = 0 := by
  have h1 := h.inner_φ_left u u
  have h2 : inner ℝ u (S.φ u) = inner ℝ (S.φ u) u := real_inner_comm _ _
  linarith

end IsMetricCompatible

end Inner

end FramedPhiStructure

/-! ### 2. Smooth Riemannian `s`-Framed Metric `φ`-Structures -/

open TauCeti.Manifold

section Definition

variable
  (s : ℕ)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A smooth Riemannian `s`-framed metric `φ`-structure on a smooth Riemannian manifold `M`
assigns a pointwise `s`-framed `φ`-structure `(φₓ, ξ₁(x), …, ξₛ(x), η₁(x), …, ηₛ(x))` to
every tangent space `TₓM`, such that each `ξ α` is smooth, `φ` preserves smooth vector fields,
and `g(φ u, φ v) = g(u, v) - ∑ α, η α u * η α v`. -/
structure FramedMetricPhiStructure where
  /-- Pointwise `s`-framed `φ`-structure on each tangent space `TₓM`. -/
  toFramedPhi : ∀ x : M, FramedPhiStructure s (TangentSpace I x)
  /-- Each characteristic vector field `ξ α` is smooth. -/
  contMDiff_ξ : ∀ α : Fin s, CMDiff ∞ (T% fun x ↦ (toFramedPhi x).ξ α)
  /-- Applying `φ` pointwise preserves smooth vector fields. -/
  contMDiff_φ_apply : ∀ ⦃X : Π x : M, TangentSpace I x⦄,
    CMDiff ∞ (T% X) → CMDiff ∞ (T% fun x ↦ (toFramedPhi x).φ (X x))
  /-- Metric compatibility `⟪φ u, φ v⟫ = ⟪u, v⟫ - ∑ α, η α u * η α v`. -/
  inner_φ_φ : ∀ (x : M) (u v : TangentSpace I x),
    inner ℝ ((toFramedPhi x).φ u) ((toFramedPhi x).φ v) =
      inner ℝ u v - ∑ α : Fin s, (toFramedPhi x).η α u * (toFramedPhi x).η α v

end Definition

namespace FramedMetricPhiStructure

section Pointwise

variable
  {s : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  (S : FramedMetricPhiStructure s I M)

/-- The endomorphism field `φ` of a `FramedMetricPhiStructure`. -/
@[expose] def φ (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x := (S.toFramedPhi x).φ

/-- The characteristic vector fields `ξ` of a `FramedMetricPhiStructure`. -/
@[expose] def ξ (x : M) (α : Fin s) : TangentSpace I x := (S.toFramedPhi x).ξ α

/-- The `1`-forms `η` of a `FramedMetricPhiStructure`. -/
@[expose] def η (x : M) (α : Fin s) : Module.Dual ℝ (TangentSpace I x) := (S.toFramedPhi x).η α

theorem φ_def (x : M) : S.φ x = (S.toFramedPhi x).φ := rfl

theorem ξ_def (x : M) (α : Fin s) : S.ξ x α = (S.toFramedPhi x).ξ α := rfl

theorem η_def (x : M) (α : Fin s) : S.η x α = (S.toFramedPhi x).η α := rfl

/-- Two `FramedMetricPhiStructure`s with equal pointwise structures are equal. -/
@[ext]
theorem ext {S₁ S₂ : FramedMetricPhiStructure s I M}
    (h : ∀ x : M, S₁.toFramedPhi x = S₂.toFramedPhi x) : S₁ = S₂ := by
  cases S₁; cases S₂; simp only [mk.injEq]; exact funext h

/-- Pointwise metric compatibility of `S.toFramedPhi x`. -/
theorem isMetricCompatible (x : M) : (S.toFramedPhi x).IsMetricCompatible := S.inner_φ_φ x

@[simp, grind =] theorem η_ξ (x : M) (α β : Fin s) :
    S.η x α (S.ξ x β) = if α = β then 1 else 0 := (S.toFramedPhi x).η_ξ α β

theorem η_ξ_self (x : M) (α : Fin s) : S.η x α (S.ξ x α) = 1 := (S.toFramedPhi x).η_ξ_self α

theorem η_ξ_of_ne (x : M) {α β : Fin s} (h : α ≠ β) : S.η x α (S.ξ x β) = 0 :=
  (S.toFramedPhi x).η_ξ_of_ne h

@[simp, grind =] theorem φ_ξ (x : M) (α : Fin s) : S.φ x (S.ξ x α) = 0 :=
  (S.toFramedPhi x).φ_ξ α

@[simp, grind =] theorem φ_apply_φ (x : M) (v : TangentSpace I x) :
    S.φ x (S.φ x v) = -v + ∑ α : Fin s, S.η x α v • S.ξ x α :=
  (S.toFramedPhi x).φ_apply_φ v

@[grind =] theorem φ_φ_φ (x : M) (v : TangentSpace I x) :
    S.φ x (S.φ x (S.φ x v)) = -S.φ x v := (S.toFramedPhi x).φ_φ_φ v

@[simp, grind =] theorem η_φ (x : M) (α : Fin s) (v : TangentSpace I x) :
    S.η x α (S.φ x v) = 0 := (S.toFramedPhi x).η_φ α v

theorem linearIndependent_ξ (x : M) : LinearIndependent ℝ (S.ξ x) :=
  (S.toFramedPhi x).linearIndependent_ξ

theorem ξ_ne_zero (x : M) (α : Fin s) : S.ξ x α ≠ 0 := (S.toFramedPhi x).ξ_ne_zero α

theorem η_ne_zero (x : M) (α : Fin s) : S.η x α ≠ 0 := (S.toFramedPhi x).η_ne_zero α

theorem inner_ξ_right (x : M) (u : TangentSpace I x) (α : Fin s) :
    inner ℝ u (S.ξ x α) = S.η x α u := (S.isMetricCompatible x).inner_ξ_right u α

theorem inner_ξ_left (x : M) (α : Fin s) (u : TangentSpace I x) :
    inner ℝ (S.ξ x α) u = S.η x α u := (S.isMetricCompatible x).inner_ξ_left α u

theorem inner_ξ_ξ (x : M) (α β : Fin s) :
    inner ℝ (S.ξ x α) (S.ξ x β) = if α = β then 1 else 0 :=
  (S.isMetricCompatible x).inner_ξ_ξ α β

theorem orthonormal_ξ (x : M) : Orthonormal ℝ (S.ξ x) := (S.isMetricCompatible x).orthonormal_ξ

theorem norm_ξ (x : M) (α : Fin s) : ‖S.ξ x α‖ = 1 := (S.isMetricCompatible x).norm_ξ α

theorem inner_φ_left (x : M) (u v : TangentSpace I x) :
    inner ℝ (S.φ x u) v = -inner ℝ u (S.φ x v) := (S.isMetricCompatible x).inner_φ_left u v

theorem inner_φ_right (x : M) (u v : TangentSpace I x) :
    inner ℝ u (S.φ x v) = -inner ℝ (S.φ x u) v := (S.isMetricCompatible x).inner_φ_right u v

theorem inner_φ_self (x : M) (u : TangentSpace I x) : inner ℝ (S.φ x u) u = 0 :=
  (S.isMetricCompatible x).inner_φ_self u

end Pointwise

section Smooth

variable
  {s : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  (S : FramedMetricPhiStructure s I M)

/-- Each characteristic vector field `ξ α` is differentiable at every point. -/
theorem mdifferentiableAt_ξ (α : Fin s) (x : M) :
    MDiffAt (T% fun y ↦ S.ξ y α) x :=
  (S.contMDiff_ξ α x).mdifferentiableAt (by simp)

section MetricSmooth

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Pairing a smooth vector field `X` with `η α` gives a smooth scalar function. -/
theorem contMDiff_η_apply (α : Fin s) {X : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ S.η x α (X x)) := by
  have heq : (fun x ↦ S.η x α (X x)) = fun x ↦ inner ℝ (X x) (S.ξ x α) :=
    funext fun x ↦ (S.inner_ξ_right x (X x) α).symm
  rw [heq]
  exact ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) hX
    (S.contMDiff_ξ α)

/-- Pairing a differentiable vector field `X` at `x` with `η α` is differentiable at `x`. -/
theorem mdifferentiableAt_η_apply (α : Fin s) {X : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) :
    MDiffAt (fun y ↦ S.η y α (X y)) x := by
  have heq : (fun y ↦ S.η y α (X y)) = fun y ↦ inner ℝ (X y) (S.ξ y α) :=
    funext fun y ↦ (S.inner_ξ_right y (X y) α).symm
  rw [heq]
  exact MDifferentiableAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) hX
    (S.mdifferentiableAt_ξ α x)

end MetricSmooth

/-- Applying `φ` pointwise preserves differentiability at a point on a Hausdorff
finite-dimensional manifold. -/
theorem mdifferentiableAt_φ_apply [FiniteDimensional ℝ E] [T2Space M]
    {X : Π y : M, TangentSpace I y} {x : M} (hX : MDiffAt (T% X) x) :
    MDiffAt (T% fun y ↦ S.φ y (X y)) x := by
  let e := trivializationAt E (TangentSpace I) x
  let b := Module.finBasis ℝ E
  have hxe : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  obtain ⟨F, hF, hFeq⟩ := e.exists_contMDiff_eventuallyEq_localFrame (I := I) b le_rfl hxe
  let c : _ → M → ℝ := fun i ↦ LinearMap.piApply (e.localFrameCoeff I b i) X
  have hcoeff : ∀ i, MDiffAt (c i) x := fun i ↦ mdifferentiableAt_localFrameCoeff b hxe hX i
  let φXloc : Π z : M, TangentSpace I z := fun z ↦ ∑ i, c i z • S.φ z (F i z)
  have hlocal : ∀ᶠ y in 𝓝 x, S.φ y (X y) = φXloc y := by
    filter_upwards [e.eventually_eq_localFrame_sum_coeff_smul (I := I) b (s := X) hxe,
      hFeq] with y hy hFy
    rw [hy, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_smul, hFy i]; rfl
  have hsum : MDiffAt (T% φXloc) x :=
    MDifferentiableAt.sum_section fun i _ ↦ (hcoeff i).smul_section
      (((S.contMDiff_φ_apply (hF i)) x).mdifferentiableAt (by simp))
  exact hsum.congr_of_eventuallyEq (hlocal.mono fun y hy ↦ congrArg (TotalSpace.mk' E y) hy)

end Smooth

section CovariantDerivative

variable
  {s : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (S : FramedMetricPhiStructure s I M)

/-- The Levi-Civita covariant derivative of `φ`: `(∇_u φ) Y = ∇_u (φ Y) - φ (∇_u Y)`. -/
@[expose] def covDerivPhi (Y : Π x : M, TangentSpace I x) (x : M)
    (u : TangentSpace I x) : TangentSpace I x :=
  leviCivitaConnection I M (fun y ↦ S.φ y (Y y)) x u -
    S.φ x (leviCivitaConnection I M Y x u)

theorem covDerivPhi_def (Y : Π x : M, TangentSpace I x) (x : M) (u : TangentSpace I x) :
    S.covDerivPhi Y x u =
      leviCivitaConnection I M (fun y ↦ S.φ y (Y y)) x u -
        S.φ x (leviCivitaConnection I M Y x u) := rfl

/-- Applying `(∇_u φ)` to `ξ α` gives `-φ(∇_u ξ α)`. -/
theorem covDerivPhi_ξ (α : Fin s) (x : M) (u : TangentSpace I x) :
    S.covDerivPhi (fun y ↦ S.ξ y α) x u =
      -S.φ x (leviCivitaConnection I M (fun y ↦ S.ξ y α) x u) := by
  have hzero : (fun y ↦ S.φ y (S.ξ y α)) = 0 := funext fun y ↦ S.φ_ξ y α
  rw [covDerivPhi_def, hzero,
    ((leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)).zero (Set.mem_univ x),
    zero_apply, zero_sub]

/-- Skew-symmetry of `⟪∇_u ξ α, ξ β⟫`: `η β (∇_u ξ α) + η α (∇_u ξ β) = 0`. -/
theorem η_covDeriv_ξ_add (α β : Fin s) (x : M) (u : TangentSpace I x) :
    S.η x β (leviCivitaConnection I M (fun y ↦ S.ξ y α) x u) +
      S.η x α (leviCivitaConnection I M (fun y ↦ S.ξ y β) x u) = 0 := by
  have hm := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).mvfderiv_inner_eq
    (FiberBundle.extend E u) (S.mdifferentiableAt_ξ α x) (S.mdifferentiableAt_ξ β x)
  dsimp only at hm
  have hc : (fun y ↦ inner ℝ (S.ξ y α) (S.ξ y β)) = fun _ ↦ (if α = β then (1 : ℝ) else 0) :=
    funext fun y ↦ S.inner_ξ_ξ y α β
  rw [hc, mvfderiv_const, zero_apply, FiberBundle.extend_apply_self,
    S.inner_ξ_right, S.inner_ξ_left] at hm
  exact hm.symm

/-- Every `ξ α` satisfies `η α (∇_u ξ α) = 0`. -/
theorem η_covDeriv_ξ_self (α : Fin s) (x : M) (u : TangentSpace I x) :
    S.η x α (leviCivitaConnection I M (fun y ↦ S.ξ y α) x u) = 0 := by
  have h := S.η_covDeriv_ξ_add α α x u
  linarith

/-- If two vector fields agree near `x` and are differentiable at `x`, their `covDerivPhi`
values at `x` agree, assuming `φ` preserves differentiability at `x`. -/
theorem covDerivPhi_congr_of_eventuallyEq [T2Space M]
    {Y Y' : Π y : M, TangentSpace I y} {x : M} (u : TangentSpace I x)
    (hY : MDiffAt (T% Y) x) (hY' : MDiffAt (T% Y') x) (heq : Y =ᶠ[𝓝 x] Y') :
    S.covDerivPhi Y x u = S.covDerivPhi Y' x u := by
  have hφeq : (fun y ↦ S.φ y (Y y)) =ᶠ[𝓝 x] fun y ↦ S.φ y (Y' y) :=
    heq.mono fun y hy ↦ by dsimp only; rw [hy]
  have h1 := ((leviCivitaConnection I M).isCovariantDerivativeOn
    (s := Set.univ)).congr_of_eventuallyEq (S.mdifferentiableAt_φ_apply hY)
    (S.mdifferentiableAt_φ_apply hY') Filter.univ_mem hφeq
  have h2 := ((leviCivitaConnection I M).isCovariantDerivativeOn
    (s := Set.univ)).congr_of_eventuallyEq hY hY' Filter.univ_mem heq
  simp only [covDerivPhi_def]
  rw [congrArg (fun L ↦ L u) h1, congrArg (fun L ↦ L u) h2]

end CovariantDerivative

section LiftAlmostContact

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Lift a smooth `AlmostContactMetricStructure` to a `1`-framed `FramedMetricPhiStructure`. -/
@[expose] def ofAlmostContactMetric (S : AlmostContactMetricStructure I M) :
    FramedMetricPhiStructure 1 I M where
  toFramedPhi x := ContactGeometry.FramedPhiStructure.ofAlmostContact (S.toAlmostContact x)
  contMDiff_ξ _ := S.contMDiff_ξ
  contMDiff_φ_apply _ hX := S.contMDiff_φ_apply hX
  inner_φ_φ x u v := by
    simpa [ContactGeometry.FramedPhiStructure.ofAlmostContact] using S.inner_φ_φ x u v

@[simp, grind =] theorem ofAlmostContactMetric_φ (S : AlmostContactMetricStructure I M) (x : M) :
    (ofAlmostContactMetric S).φ x = S.φ x := rfl

@[simp, grind =] theorem ofAlmostContactMetric_ξ (S : AlmostContactMetricStructure I M)
    (x : M) (α : Fin 1) : (ofAlmostContactMetric S).ξ x α = S.ξ x := rfl

@[simp, grind =] theorem ofAlmostContactMetric_η (S : AlmostContactMetricStructure I M)
    (x : M) (α : Fin 1) : (ofAlmostContactMetric S).η x α = S.η x := rfl

/-- Project a `1`-framed `FramedMetricPhiStructure` to an `AlmostContactMetricStructure`. -/
@[expose] def toAlmostContactMetric (S : FramedMetricPhiStructure 1 I M) :
    AlmostContactMetricStructure I M where
  toAlmostContact x := (S.toFramedPhi x).toAlmostContact
  contMDiff_ξ := S.contMDiff_ξ 0
  contMDiff_φ_apply _ hX := S.contMDiff_φ_apply hX
  inner_φ_φ x u v := by simpa using S.inner_φ_φ x u v

@[simp, grind =] theorem toAlmostContactMetric_φ (S : FramedMetricPhiStructure 1 I M) (x : M) :
    S.toAlmostContactMetric.φ x = S.φ x := rfl

@[simp, grind =] theorem toAlmostContactMetric_ξ (S : FramedMetricPhiStructure 1 I M) (x : M) :
    S.toAlmostContactMetric.ξ x = S.ξ x 0 := rfl

@[simp, grind =] theorem toAlmostContactMetric_η (S : FramedMetricPhiStructure 1 I M) (x : M) :
    S.toAlmostContactMetric.η x = S.η x 0 := rfl

theorem ofAlmostContactMetric_covDerivPhi [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) (X Y : Π x : M, TangentSpace I x) (x : M) :
    (ofAlmostContactMetric S).covDerivPhi Y x (X x) = S.covDerivPhi X Y x := by
  rw [covDerivPhi_def, AlmostContactMetricStructure.covDerivPhi_def]; rfl

end LiftAlmostContact

end FramedMetricPhiStructure

/-! ### 3. `S`-Manifolds and Kenmotsu `S`-Manifolds -/

section Classes

variable
  {s : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- An `s`-framed metric `φ`-structure is an **`S`-manifold** if for every point `x`, tangent
direction `u`, and differentiable vector field `Y` at `x`:
1. `(∇_u φ) Y = ∑ α, (⟪φ u, φ Y⟫ ξ_α + η_α(Y) φ² u)`, and
2. `∇_u ξ_α = -φ u` for every `α : Fin s`. -/
structure FramedMetricPhiStructure.IsSManifold (S : FramedMetricPhiStructure s I M) : Prop where
  /-- Covariant derivative formula for `φ` on an `S`-manifold. -/
  covDerivPhi_eq : ∀ ⦃Y : Π x : M, TangentSpace I x⦄ (x : M) (u : TangentSpace I x),
    MDiffAt (T% Y) x →
      S.covDerivPhi Y x u =
        ∑ α : Fin s, (inner ℝ (S.φ x u) (S.φ x (Y x)) • S.ξ x α +
          S.η x α (Y x) • S.φ x (S.φ x u))
  /-- Covariant derivative of each characteristic vector field `ξ α`. -/
  cov_ξ_eq : ∀ (α : Fin s) (x : M) (u : TangentSpace I x),
    leviCivitaConnection I M (fun y ↦ S.ξ y α) x u = -S.φ x u

/-- An `s`-framed metric `φ`-structure is a **Kenmotsu `S`-manifold** (generalized Kenmotsu
manifold / GKM-manifold) if for every point `x`, tangent direction `u`, and differentiable vector
field `Y` at `x`:
1. `(∇_u φ) Y = ∑ α, (⟪φ u, Y⟫ ξ_α - η_α(Y) φ u)`, and
2. `∇_u ξ_α = -φ² u` for every `α : Fin s`. -/
structure FramedMetricPhiStructure.IsKenmotsuSManifold
    (S : FramedMetricPhiStructure s I M) : Prop where
  /-- Covariant derivative formula for `φ` on a Kenmotsu `S`-manifold. -/
  covDerivPhi_eq : ∀ ⦃Y : Π x : M, TangentSpace I x⦄ (x : M) (u : TangentSpace I x),
    MDiffAt (T% Y) x →
      S.covDerivPhi Y x u =
        ∑ α : Fin s, (inner ℝ (S.φ x u) (Y x) • S.ξ x α - S.η x α (Y x) • S.φ x u)
  /-- Covariant derivative of each characteristic vector field `ξ α`. -/
  cov_ξ_eq : ∀ (α : Fin s) (x : M) (u : TangentSpace I x),
    leviCivitaConnection I M (fun y ↦ S.ξ y α) x u = -S.φ x (S.φ x u)

namespace FramedMetricPhiStructure

/-- On an `S`-manifold, the covariant derivative of `η α` satisfies
`u(η_α(Y)) - η_α(∇_u Y) = ⟪u, φ Y⟫`. -/
theorem IsSManifold.covDerivEta_eq {S : FramedMetricPhiStructure s I M} (h : S.IsSManifold)
    (α : Fin s) {x : M} {Y : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ S.η y α (Y y)) x u - S.η x α (leviCivitaConnection I M Y x u) =
      inner ℝ u (S.φ x (Y x)) := by
  have hm := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).mvfderiv_inner_eq
    (FiberBundle.extend E u) hY (S.mdifferentiableAt_ξ α x)
  dsimp only at hm
  have hfun : (fun y ↦ inner ℝ (Y y) (S.ξ y α)) = fun y ↦ S.η y α (Y y) :=
    funext fun y ↦ S.inner_ξ_right y (Y y) α
  rw [hfun, FiberBundle.extend_apply_self, S.inner_ξ_right, h.cov_ξ_eq α,
    inner_neg_right, S.inner_φ_right, neg_neg] at hm
  rw [real_inner_comm] at hm
  linarith

/-- On a Kenmotsu `S`-manifold, the covariant derivative of `η α` satisfies
`u(η_α(Y)) - η_α(∇_u Y) = ⟪φ u, φ Y⟫` (which is symmetric in `u` and `Y x`, so `dη_α = 0`). -/
theorem IsKenmotsuSManifold.covDerivEta_eq {S : FramedMetricPhiStructure s I M}
    (h : S.IsKenmotsuSManifold) (α : Fin s) {x : M} {Y : Π y : M, TangentSpace I y}
    (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ S.η y α (Y y)) x u - S.η x α (leviCivitaConnection I M Y x u) =
      inner ℝ (S.φ x u) (S.φ x (Y x)) := by
  have hm := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).mvfderiv_inner_eq
    (FiberBundle.extend E u) hY (S.mdifferentiableAt_ξ α x)
  dsimp only at hm
  have hfun : (fun y ↦ inner ℝ (Y y) (S.ξ y α)) = fun y ↦ S.η y α (Y y) :=
    funext fun y ↦ S.inner_ξ_right y (Y y) α
  rw [hfun, FiberBundle.extend_apply_self, S.inner_ξ_right, h.cov_ξ_eq α,
    inner_neg_right, real_inner_comm, S.inner_φ_left, neg_neg] at hm
  linarith

/-- Any `s`-framed metric `φ`-structure with `s ≥ 1` and nonvanishing `φ` cannot be both an
`S`-manifold and a Kenmotsu `S`-manifold. -/
theorem IsSManifold.not_isKenmotsuSManifold {S : FramedMetricPhiStructure s I M}
    (hs : 0 < s) (hS : S.IsSManifold) (hne : ∃ (x : M) (u : TangentSpace I x), S.φ x u ≠ 0) :
    ¬ S.IsKenmotsuSManifold := by
  intro hK
  obtain ⟨x, u, hu⟩ := hne
  let α₀ : Fin s := ⟨0, hs⟩
  have h1 := hS.cov_ξ_eq α₀ x u
  have h2 := hK.cov_ξ_eq α₀ x u
  have hsq : S.φ x (S.φ x u) = S.φ x u := neg_inj.mp (h2.symm.trans h1)
  have h3 := congrArg (S.φ x) hsq
  rw [S.φ_φ_φ] at h3
  apply hu
  have h2φ : (2 : ℝ) • S.φ x u = 0 := by
    calc (2 : ℝ) • S.φ x u = S.φ x u + S.φ x u := two_smul ℝ _
      _ = -S.φ x u + S.φ x u := by nth_rw 1 [← h3.trans hsq]
      _ = 0 := neg_add_cancel _
  exact (smul_eq_zero.mp h2φ).resolve_left two_ne_zero

end FramedMetricPhiStructure

end Classes

section LiftFromAlmostContact

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Expand `covDerivPhi` in a smooth local frame near `x` to extend a fiberwise linear
`covDerivPhi` formula from globally smooth fields to `MDiffAt` fields at `x`. -/
private theorem almostContact_covDerivPhi_eq_of_smooth
    (S : AlmostContactMetricStructure I M)
    (rhs : ∀ (x : M), TangentSpace I x → TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (hSmooth : ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
        S.covDerivPhi X Y x = rhs x (X x) (Y x))
    {Y : Π x : M, TangentSpace I x} (x : M) (u : TangentSpace I x)
    (hY : MDiffAt (T% Y) x) :
    (FramedMetricPhiStructure.ofAlmostContactMetric S).covDerivPhi Y x u =
      rhs x u (Y x) := by
  let e := trivializationAt E (TangentSpace I) x
  let b := Module.finBasis ℝ E
  have hxe : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  obtain ⟨F, hF, hFeq⟩ := e.exists_contMDiff_eventuallyEq_localFrame (I := I) b le_rfl hxe
  obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  let c : _ → M → ℝ := fun i ↦ LinearMap.piApply (e.localFrameCoeff I b i) Y
  have hc : ∀ i, MDiffAt (c i) x := fun i ↦ mdifferentiableAt_localFrameCoeff b hxe hY i
  have hFd : ∀ i, MDiffAt (T% (F i)) x := fun i ↦ (hF i x).mdifferentiableAt (by simp)
  have hφFd : ∀ i, MDiffAt (T% fun y ↦ S.φ y (F i y)) x :=
    fun i ↦ ((S.contMDiff_φ_apply (hF i)) x).mdifferentiableAt (by simp)
  let Yloc : Π y : M, TangentSpace I y := fun y ↦ ∑ i, c i y • F i y
  let φYloc : Π y : M, TangentSpace I y := fun y ↦ ∑ i, c i y • S.φ y (F i y)
  have hY_eq : Y =ᶠ[𝓝 x] Yloc := by
    filter_upwards [e.eventually_eq_localFrame_sum_coeff_smul (I := I) b (s := Y) hxe,
      hFeq] with y hy hFy
    rw [hy]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hFy i]; rfl
  have hφY_eq : (fun y ↦ S.φ y (Y y)) =ᶠ[𝓝 x] φYloc := by
    filter_upwards [hY_eq] with y hy
    dsimp only [Yloc] at hy
    rw [hy, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
  have hsumY : MDiffAt (T% Yloc) x :=
    MDifferentiableAt.sum_section fun i _ ↦ (hc i).smul_section (hFd i)
  have hsumφY : MDiffAt (T% φYloc) x :=
    MDifferentiableAt.sum_section fun i _ ↦ (hc i).smul_section (hφFd i)
  have hφY_d : MDiffAt (T% fun y ↦ S.φ y (Y y)) x :=
    hsumφY.congr_of_eventuallyEq (hφY_eq.mono fun y hy ↦ congrArg (TotalSpace.mk' E y) hy)
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)
  have hnablaY := hcov.congr_of_eventuallyEq hY hsumY Filter.univ_mem hY_eq
  have hnablaφY := hcov.congr_of_eventuallyEq hφY_d hsumφY Filter.univ_mem hφY_eq
  have heqY : Yloc = ∑ i, c i • F i := funext fun y ↦ by simp [Yloc, Finset.sum_apply]
  have heqφY : φYloc = ∑ i, c i • (fun y ↦ S.φ y (F i y)) :=
    funext fun y ↦ by simp [φYloc, Finset.sum_apply]
  have hnablaY_u : leviCivitaConnection I M Y x u =
      ∑ i, (c i x • leviCivitaConnection I M (F i) x u + mvfderiv I (c i) x u • F i x) := by
    rw [congrArg (fun L ↦ L u) hnablaY, heqY,
      hcov.sum (fun i _ ↦ (hc i).smul_section (hFd i)) (Set.mem_univ x), sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [congrArg (fun L ↦ L u) (hcov.leibniz (hFd i) (hc i) (Set.mem_univ x))]; simp [add_comm]
  have hnablaφY_u : leviCivitaConnection I M (fun y ↦ S.φ y (Y y)) x u =
      ∑ i, (c i x • leviCivitaConnection I M (fun y ↦ S.φ y (F i y)) x u +
        mvfderiv I (c i) x u • S.φ x (F i x)) := by
    rw [congrArg (fun L ↦ L u) hnablaφY, heqφY,
      hcov.sum (fun i _ ↦ (hc i).smul_section (hφFd i)) (Set.mem_univ x), sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [congrArg (fun L ↦ L u) (hcov.leibniz (hφFd i) (hc i) (Set.mem_univ x))]; simp [add_comm]
  rw [FramedMetricPhiStructure.covDerivPhi_def]
  simp only [FramedMetricPhiStructure.ofAlmostContactMetric_φ]
  rw [hnablaφY_u, hnablaY_u, map_sum]
  simp only [map_add, map_smul, Finset.sum_add_distrib, add_sub_add_right_eq_sub,
    ← Finset.sum_sub_distrib, ← smul_sub]
  have hterm : ∀ i, leviCivitaConnection I M (fun y ↦ S.φ y (F i y)) x u -
      S.φ x (leviCivitaConnection I M (F i) x u) = rhs x u (F i x) := fun i ↦ by
    have hs := hSmooth hX (hF i) x; rwa [AlmostContactMetricStructure.covDerivPhi_def, hXu] at hs
  simp_rw [hterm, ← map_smul, ← map_sum]
  have hYx : Y x = ∑ i, c i x • F i x := hY_eq.self_of_nhds
  rw [← hYx]

/-- Every `1`-Sasakian manifold gives an `S`-manifold with `s = 1`. -/
theorem isSManifold_of_isAlphaSasakian
    {S : AlmostContactMetricStructure I M} (h : S.IsAlphaSasakian (fun _ ↦ 1)) :
    (FramedMetricPhiStructure.ofAlmostContactMetric S).IsSManifold := by
  let rhs : ∀ (x : M), TangentSpace I x → TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    fun x u ↦
      { toFun := fun v ↦ inner ℝ u v • S.ξ x - S.η x v • u
        map_add' := fun v₁ v₂ ↦ by simp only [inner_add_right, map_add, add_smul]; abel
        map_smul' := fun r v ↦ by
          simp only [real_inner_smul_right, map_smul, RingHom.id_apply, smul_eq_mul, smul_sub,
            smul_smul] }
  refine ⟨fun Y x u hY ↦ ?_, fun α x u ↦ ?_⟩
  · have hS : ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
        CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
          S.covDerivPhi X Y x = rhs x (X x) (Y x) := fun X Y hX hY x ↦ by
      simpa [rhs] using h.covDerivPhi_eq hX hY x
    rw [almostContact_covDerivPhi_eq_of_smooth S rhs hS x u hY]
    change inner ℝ u (Y x) • S.ξ x - S.η x (Y x) • u = _
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      FramedMetricPhiStructure.ofAlmostContactMetric_φ,
      FramedMetricPhiStructure.ofAlmostContactMetric_ξ,
      FramedMetricPhiStructure.ofAlmostContactMetric_η]
    rw [S.inner_φ_φ' x u (Y x), S.φ_apply_φ x u]
    simp only [smul_add, smul_neg, smul_smul, sub_smul, mul_comm (S.η x (Y x))]
    module
  · simpa using h.covDeriv_ξ x u

/-- Every `1`-Kenmotsu manifold gives a Kenmotsu `S`-manifold with `s = 1`. -/
theorem isKenmotsuSManifold_of_isBetaKenmotsu
    {S : AlmostContactMetricStructure I M} (h : S.IsBetaKenmotsu (fun _ ↦ 1)) :
    (FramedMetricPhiStructure.ofAlmostContactMetric S).IsKenmotsuSManifold := by
  let rhs : ∀ (x : M), TangentSpace I x → TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    fun x u ↦
      { toFun := fun v ↦ inner ℝ (S.φ x u) v • S.ξ x - S.η x v • S.φ x u
        map_add' := fun v₁ v₂ ↦ by simp only [inner_add_right, map_add, add_smul]; abel
        map_smul' := fun r v ↦ by
          simp only [real_inner_smul_right, map_smul, RingHom.id_apply, smul_eq_mul, smul_sub,
            smul_smul] }
  refine ⟨fun Y x u hY ↦ ?_, fun α x u ↦ ?_⟩
  · have hS : ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
        CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
          S.covDerivPhi X Y x = rhs x (X x) (Y x) := fun X Y hX hY x ↦ by
      simpa [rhs] using h.covDerivPhi_eq hX hY x
    rw [almostContact_covDerivPhi_eq_of_smooth S rhs hS x u hY]
    simp [rhs]
  · simpa [S.φ_apply_φ, sub_eq_neg_add] using h.covDeriv_ξ x u

end LiftFromAlmostContact

/-! ### 4. Positive and Negative Witnesses -/

section Sphere3Witness

/-- Canonical `1`-framed metric `φ`-structure on the unit sphere `S³ ⊂ ℝ⁴`. -/
@[expose] def stdSphere3FramedPhi :
    FramedMetricPhiStructure 1 (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  FramedMetricPhiStructure.ofAlmostContactMetric (stdSphereSasakianStructure 1)

/-- Positive witness: `S³` with `stdSphere3FramedPhi` is a `1`-framed `S`-manifold. -/
theorem isSManifold_stdSphere3FramedPhi : stdSphere3FramedPhi.IsSManifold :=
  isSManifold_of_isAlphaSasakian (isAlphaSasakian_one_stdSphereSasakianStructure 1)

/-- Non-degeneracy of `stdSphere3FramedPhi`: `φ ≠ 0` on `S³`. -/
theorem exists_φ_ne_zero_stdSphere3FramedPhi :
    ∃ (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (u : TangentSpace (𝓡 3) p), stdSphere3FramedPhi.φ p u ≠ 0 := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  let p0 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  have hp0 : p0 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by simp [p0]
  let p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨p0, hp0⟩
  let v : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 2 1
  have hv_orth : v ∈ (ℝ ∙ (p : EuclideanSpace ℝ (Fin 4)))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [v, p, p0, EuclideanSpace.inner_single_right]
  let eqv : TangentSpace (𝓡 3) p ≃ₗᵢ[ℝ] (ℝ ∙ (p : EuclideanSpace ℝ (Fin 4)))ᗮ :=
    TauCeti.sphereTangentEquiv p
  obtain ⟨u, hu⟩ := eqv.surjective ⟨v, hv_orth⟩
  have hdu : mvfderiv (𝓡 3) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      EuclideanSpace ℝ (Fin 4)) p u = v := by
    rw [TauCeti.mvfderiv_subtypeVal_sphere_eq_sphereTangentEquiv,
      show TauCeti.sphereTangentEquiv p u = eqv u from rfl, hu]
  refine ⟨p, u, fun h0 ↦ ?_⟩
  have hcomp := stdSphere3FramedPhi.inner_φ_φ p u u
  rw [← stdSphere3FramedPhi.φ_def p, h0, inner_zero_left] at hcomp
  have hun : inner ℝ u u = 1 := by
    rw [← eqv.inner_map_map u u, hu]; simp [v]
  have hη : stdSphere3FramedPhi.η p 0 u = 0 := by
    change (stdSphereSasakianStructure 1).η p u = 0
    rw [stdSphereSasakianStructure_def, sphereSasakianStructure_η_apply, hdu]
    have hJv : standardComplexStructure 1 v 0 = 0 := by
      simp [standardComplexStructure_apply, v]
    simp [p, p0, EuclideanSpace.inner_single_right, hJv]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    ← FramedMetricPhiStructure.η_def, hη, mul_zero, sub_zero, hun] at hcomp
  linarith

/-- Negative witness: `S³` with `stdSphere3FramedPhi` is not a Kenmotsu `S`-manifold. -/
theorem not_isKenmotsuSManifold_stdSphere3FramedPhi :
    ¬ stdSphere3FramedPhi.IsKenmotsuSManifold :=
  isSManifold_stdSphere3FramedPhi.not_isKenmotsuSManifold one_pos
    exists_φ_ne_zero_stdSphere3FramedPhi

end Sphere3Witness

section WithMetricConnection

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
private theorem mpullback_toWithMetric
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, F) ∞ F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x))
    (V : Π y : TauCeti.WithMetric g, TangentSpace 𝓘(ℝ, F) y) :
    mpullback 𝓘(ℝ, F) 𝓘(ℝ, F) (TauCeti.WithMetric.toWithMetric g) V =
      fun z : F ↦ V (TauCeti.WithMetric.toWithMetric g z) := funext fun z ↦ by
  rw [mpullback_apply, TauCeti.WithMetric.mfderiv_toWithMetric]
  exact (ContinuousLinearMap.IsInvertible.inverse_apply_eq
    ⟨ContinuousLinearEquiv.refl ℝ F, rfl⟩).2 rfl

omit [FiniteDimensional ℝ F] in
private theorem mpullback_ofWithMetric
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, F) ∞ F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x))
    (V : Π z : F, TangentSpace 𝓘(ℝ, F) z) :
    mpullback 𝓘(ℝ, F) 𝓘(ℝ, F) (TauCeti.WithMetric.ofWithMetric (g := g)) V =
      fun y : TauCeti.WithMetric g ↦ V y.ofWithMetric := funext fun y ↦ by
  rw [mpullback_apply, TauCeti.WithMetric.mfderiv_ofWithMetric]
  exact (ContinuousLinearMap.IsInvertible.inverse_apply_eq
    ⟨ContinuousLinearEquiv.refl ℝ F, rfl⟩).2 rfl

/-- Differential of `y ↦ V y` read on the base vector space `F` from a `TauCeti.WithMetric g`. -/
private theorem withMetric_differentiableAt_comp_toWithMetric
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, F) ∞ F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x))
    {V : Π y : TauCeti.WithMetric g, TangentSpace 𝓘(ℝ, F) y}
    {x : TauCeti.WithMetric g} (hV : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F).tangent (T% V) x) :
    DifferentiableAt ℝ (fun z : F ↦ V (TauCeti.WithMetric.toWithMetric g z)) x.ofWithMetric := by
  have hinv : (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (TauCeti.WithMetric.toWithMetric g)
      x.ofWithMetric).IsInvertible := by
    rw [TauCeti.WithMetric.mfderiv_toWithMetric]; exact ⟨ContinuousLinearEquiv.refl ℝ F, rfl⟩
  have hmd := hV.mpullback_vectorField
    (TauCeti.WithMetric.contMDiff_toWithMetric (k := ∞) x.ofWithMetric) hinv (by simp)
  rw [mpullback_toWithMetric] at hmd
  exact (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt).1 hmd

/-- Christoffel formula of the first kind on `TauCeti.WithMetric g` over a normed space `F`. -/
private theorem withMetric_leviCivitaConnection_eq_fderiv_add
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, F) ∞ F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x))
    {G : F → F →L[ℝ] F →L[ℝ] ℝ} (hG : ∀ z (v w : F), g.inner z v w = G z v w)
    (hGx : ∀ x : F, DifferentiableAt ℝ G x)
    {V : Π y : TauCeti.WithMetric g, TangentSpace 𝓘(ℝ, F) y}
    {x : TauCeti.WithMetric g} (hV : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F).tangent (T% V) x)
    (u γ : F)
    (hγ : ∀ w : F, 2 * G x.ofWithMetric γ w =
      fderiv ℝ G x.ofWithMetric u (V x) w + fderiv ℝ G x.ofWithMetric (V x) w u -
        fderiv ℝ G x.ofWithMetric w u (V x)) :
    leviCivitaConnection 𝓘(ℝ, F) (TauCeti.WithMetric g) V x u =
      fderiv ℝ (fun z : F ↦ V (TauCeti.WithMetric.toWithMetric g z)) x.ofWithMetric u + γ := by
  let M := TauCeti.WithMetric g
  let C (a : F) : Π y : M, TangentSpace 𝓘(ℝ, F) y := fun _ ↦ a
  let cfun (a : F) : Π z : F, TangentSpace 𝓘(ℝ, F) z := fun _ ↦ a
  have hof_c2 : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) 2 (TauCeti.WithMetric.ofWithMetric (g := g)) x :=
    TauCeti.WithMetric.contMDiff_ofWithMetric (k := 2) x
  have hof_inv : (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F)
      (TauCeti.WithMetric.ofWithMetric (g := g)) x).IsInvertible := by
    rw [TauCeti.WithMetric.mfderiv_ofWithMetric]; exact ⟨ContinuousLinearEquiv.refl ℝ F, rfl⟩
  have hconst_md (a : F) : MDiffAt (T% (cfun a)) x.ofWithMetric :=
    (((contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := cfun a)).2 contDiff_const)
      x.ofWithMetric).mdifferentiableAt (by simp)
  have hC_md (a : F) : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F).tangent (T% (C a)) x := by
    have hpb := (hconst_md a).mpullback_vectorField
      (TauCeti.WithMetric.contMDiff_ofWithMetric (k := ∞) x) hof_inv (by simp)
    rwa [mpullback_ofWithMetric] at hpb
  let V₀ : Π z : F, TangentSpace 𝓘(ℝ, F) z := fun z ↦ V (TauCeti.WithMetric.toWithMetric g z)
  have hV₀_diff := withMetric_differentiableAt_comp_toWithMetric g hV
  have hV₀_md : MDiffAt (T% V₀) x.ofWithMetric :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 hV₀_diff
  have hrelC (a : F) : ∀ᶠ z in 𝓝 x, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F)
      (TauCeti.WithMetric.ofWithMetric (g := g)) z (C a z) = cfun a z.ofWithMetric :=
    Filter.Eventually.of_forall fun z ↦ TauCeti.WithMetric.mfderiv_ofWithMetric_apply z (C a z)
  have hrelV : ∀ᶠ z in 𝓝 x, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F)
      (TauCeti.WithMetric.ofWithMetric (g := g)) z (V z) = V₀ z.ofWithMetric :=
    Filter.Eventually.of_forall fun z ↦ TauCeti.WithMetric.mfderiv_ofWithMetric_apply z (V z)
  have hbr₁ : mlieBracket 𝓘(ℝ, F) (C u) V x = fderiv ℝ V₀ x.ofWithMetric u := by
    have h := TauCeti.mfderiv_mlieBracket_of_eventually_related hof_c2 (by simp)
      (hC_md u) hV (hconst_md u) hV₀_md (hrelC u) hrelV
    rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply] at h
    exact h.trans (mlieBracket_const_left_model_space u V₀ x.ofWithMetric)
  have hbr₂ (w : F) : mlieBracket 𝓘(ℝ, F) (C u) (C w) x = 0 := by
    have h := TauCeti.mfderiv_mlieBracket_of_eventually_related hof_c2 (by simp)
      (hC_md u) (hC_md w) (hconst_md u) (hconst_md w) (hrelC u) (hrelC w)
    rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply] at h
    exact h.trans (mlieBracket_const_model_space u w x.ofWithMetric)
  have hbr₃ (w : F) : mlieBracket 𝓘(ℝ, F) V (C w) x = -fderiv ℝ V₀ x.ofWithMetric w := by
    have h := TauCeti.mfderiv_mlieBracket_of_eventually_related hof_c2 (by simp)
      hV (hC_md w) hV₀_md (hconst_md w) hrelV (hrelC w)
    rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply] at h
    exact h.trans (mlieBracket_const_right_model_space V₀ w x.ofWithMetric)
  have hinner_pt (y : M) (a b : TangentSpace 𝓘(ℝ, F) y) : inner ℝ a b = G y.ofWithMetric a b := by
    let a0 : F := a; let b0 : F := b
    rw [TauCeti.WithMetric.inner_def, TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
      TauCeti.WithMetric.mfderiv_ofWithMetric_apply]; exact hG y.ofWithMetric a0 b0
  have hcomm (a b : F) : G x.ofWithMetric a b = G x.ofWithMetric b a := by
    rw [← hG, ← hG]; exact g.symm x.ofWithMetric a b
  have hfd_inner (A B : F → F) (hA : DifferentiableAt ℝ A x.ofWithMetric)
      (hB : DifferentiableAt ℝ B x.ofWithMetric) (d : F) :
      mvfderiv 𝓘(ℝ, F) (fun y : M ↦ G y.ofWithMetric (A y.ofWithMetric) (B y.ofWithMetric)) x d =
        fderiv ℝ G x.ofWithMetric d (A x.ofWithMetric) (B x.ofWithMetric) +
          G x.ofWithMetric (fderiv ℝ A x.ofWithMetric d) (B x.ofWithMetric) +
          G x.ofWithMetric (A x.ofWithMetric) (fderiv ℝ B x.ofWithMetric d) := by
    have hcomp : mvfderiv 𝓘(ℝ, F)
        (fun y : M ↦ G y.ofWithMetric (A y.ofWithMetric) (B y.ofWithMetric)) x d =
        mvfderiv 𝓘(ℝ, F) (fun z : F ↦ G z (A z) (B z)) x.ofWithMetric d := by
      let d₀ : TangentSpace 𝓘(ℝ, F) x := d
      have h0 := TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply
        (g := g) (fun z : F ↦ G z (A z) (B z)) x d₀
      rwa [TauCeti.WithMetric.mfderiv_ofWithMetric_apply] at h0
    rw [hcomp, mvfderiv_eq_fderiv]
    change fderiv ℝ (fun z : F ↦ G z (A z) (B z)) x.ofWithMetric d = _
    rw [TauCeti.fderiv_bilin_apply (hGx x.ofWithMetric) hA hB]
  refine ext_inner_right ℝ fun w ↦ ?_
  let w0 : F := w
  have hk :=
    two_inner_leviCivitaConnection_eq_koszul (I := 𝓘(ℝ, F)) (M := M) (hC_md u) hV (hC_md w0)
  rw [TauCeti.Manifold.koszul_apply,
    show (fun y : M ↦ inner ℝ (V y) (C w0 y)) = fun y : M ↦ G y.ofWithMetric (V₀ y.ofWithMetric) w0
      from funext fun y ↦ hinner_pt y _ _,
    show (fun y : M ↦ inner ℝ (C w0 y) (C u y)) = fun y : M ↦ G y.ofWithMetric w0 u from
      funext fun y ↦ hinner_pt y _ _,
    show (fun y : M ↦ inner ℝ (C u y) (V y)) = fun y : M ↦ G y.ofWithMetric u (V₀ y.ofWithMetric)
      from funext fun y ↦ hinner_pt y _ _,
    hfd_inner V₀ (fun _ ↦ w0) hV₀_diff (differentiableAt_const w0) u,
    hfd_inner (fun _ ↦ w0) (fun _ ↦ u) (differentiableAt_const w0) (differentiableAt_const u) (V x),
    hfd_inner (fun _ ↦ u) V₀ (differentiableAt_const u) hV₀_diff w0, hbr₁, hbr₂, hbr₃] at hk
  simp only [fderiv_const_apply, map_zero, zero_apply, add_zero, inner_zero_left, sub_zero] at hk
  have hV₀x : V₀ x.ofWithMetric = V x := by cases x; rfl
  rw [hV₀x] at hk
  let v2 : TangentSpace 𝓘(ℝ, F) x := fderiv ℝ V₀ x.ofWithMetric u
  let v3 : TangentSpace 𝓘(ℝ, F) x := -(fderiv ℝ V₀ x.ofWithMetric w0)
  let v5 : TangentSpace 𝓘(ℝ, F) x := fderiv ℝ V₀ x.ofWithMetric u + γ
  rw [hinner_pt x _ _, hinner_pt x v2 _, hinner_pt x v3 _] at hk
  rw [hinner_pt x _ w0, hinner_pt x v5 w0]
  dsimp only [C, v2, v3, v5] at hk ⊢
  have h0R' : (0 : F →L[ℝ] ℝ) (V x) = 0 := rfl
  have h0F' : (0 : F →L[ℝ] F) (V x) = 0 := rfl; have h0Ru : (0 : F →L[ℝ] ℝ) u = 0 := rfl
  rw [h0F', h0R'] at hk; simp only [map_neg, neg_apply, map_zero, h0Ru, add_zero] at hk
  rw [hcomm u (fderiv ℝ V₀ x.ofWithMetric w0)] at hk; dsimp only [M, w0] at hk
  have h_rhs : G x.ofWithMetric (fderiv ℝ V₀ x.ofWithMetric u + γ) w =
      G x.ofWithMetric (fderiv ℝ V₀ x.ofWithMetric u) w + G x.ofWithMetric γ w := by
    rw [map_add]; rfl
  rw [h_rhs]; linarith [hk, hγ w0]

end WithMetricConnection

section KenmotsuS7Witness

/-- Seven-dimensional base Euclidean space for the warped-product Kenmotsu `S`-manifold model. -/
abbrev KenmotsuS7Base : Type := EuclideanSpace ℝ (Fin 7)

private def kenmotsuS7CoordL (i : Fin 7) : KenmotsuS7Base →L[ℝ] ℝ := EuclideanSpace.proj i

@[simp]
private theorem kenmotsuS7CoordL_apply (i : Fin 7) (v : KenmotsuS7Base) :
    kenmotsuS7CoordL i v = v i := rfl

/-- Conformal warping weight `exp(2(z₀ + z₁ + z₂))` on the `4`-dimensional horizontal
distribution of `KenmotsuS7`. -/
@[expose] def kenmotsuS7Weight (p : KenmotsuS7Base) : ℝ :=
  Real.exp (2 * (p 4 + p 5 + p 6))

private def kenmotsuS7VertBilin : KenmotsuS7Base →L[ℝ] KenmotsuS7Base →L[ℝ] ℝ :=
  (kenmotsuS7CoordL 4).smulRight (kenmotsuS7CoordL 4) +
    (kenmotsuS7CoordL 5).smulRight (kenmotsuS7CoordL 5) +
    (kenmotsuS7CoordL 6).smulRight (kenmotsuS7CoordL 6)

/-- Bilinear form field defining the `7`-dimensional Kenmotsu `S`-manifold metric:
`g(p)(u, v) = exp(2(z₀ + z₁ + z₂)) ∑_{j < 4} uⱼ vⱼ + ∑_{j ≥ 4} uⱼ vⱼ`. -/
def kenmotsuS7Form (p : KenmotsuS7Base) : KenmotsuS7Base →L[ℝ] KenmotsuS7Base →L[ℝ] ℝ :=
  (kenmotsuS7Weight p • kenmotsuS7CoordL 0).smulRight (kenmotsuS7CoordL 0) +
    (kenmotsuS7Weight p • kenmotsuS7CoordL 1).smulRight (kenmotsuS7CoordL 1) +
    (kenmotsuS7Weight p • kenmotsuS7CoordL 2).smulRight (kenmotsuS7CoordL 2) +
    (kenmotsuS7Weight p • kenmotsuS7CoordL 3).smulRight (kenmotsuS7CoordL 3) +
    kenmotsuS7VertBilin

/-- Evaluation formula for `kenmotsuS7Form`. -/
theorem kenmotsuS7Form_apply (p u v : KenmotsuS7Base) :
    kenmotsuS7Form p u v =
      kenmotsuS7Weight p * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3) +
        (u 4 * v 4 + u 5 * v 5 + u 6 * v 6) := by
  simp only [kenmotsuS7Form, kenmotsuS7VertBilin, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, kenmotsuS7CoordL_apply, smul_eq_mul]
  ring

private theorem contDiff_kenmotsuS7Weight : ContDiff ℝ ω kenmotsuS7Weight := by
  have hsum : ContDiff ℝ ω (fun p : KenmotsuS7Base ↦ p 4 + p 5 + p 6) :=
    ((kenmotsuS7CoordL 4).contDiff.add (kenmotsuS7CoordL 5).contDiff).add
      (kenmotsuS7CoordL 6).contDiff
  exact (contDiff_const.mul hsum).exp

private theorem contDiff_kenmotsuS7Form : ContDiff ℝ ∞ kenmotsuS7Form := by
  have hterm : ∀ i : Fin 7,
      ContDiff ℝ ∞ fun p : KenmotsuS7Base ↦
        (kenmotsuS7Weight p • kenmotsuS7CoordL i).smulRight (kenmotsuS7CoordL i) := fun i ↦
    ((contDiff_kenmotsuS7Weight.of_le le_top).smul
      (contDiff_const (c := kenmotsuS7CoordL i))).smulRight contDiff_const
  exact ((((hterm 0).add (hterm 1)).add (hterm 2)).add (hterm 3)).add contDiff_const

private theorem isCoercive_kenmotsuS7Form (p : KenmotsuS7Base) :
    IsCoercive (kenmotsuS7Form p) := by
  refine ⟨min (kenmotsuS7Weight p) 1, lt_min (Real.exp_pos _) one_pos, fun v ↦ ?_⟩
  have hnorm : ‖v‖ * ‖v‖ = (v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 3 * v 3) +
      (v 4 * v 4 + v 5 * v 5 + v 6 * v 6) := by
    rw [← sq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.reduceSucc,
      Fin.isValue]; ring
  rw [mul_assoc, hnorm, kenmotsuS7Form_apply]
  have h1 : min (kenmotsuS7Weight p) 1 ≤ kenmotsuS7Weight p := min_le_left _ _
  have h2 : min (kenmotsuS7Weight p) 1 ≤ 1 := min_le_right _ _
  have hsH : 0 ≤ v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 3 * v 3 := by
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  have hsV : 0 ≤ v 4 * v 4 + v 5 * v 5 + v 6 * v 6 := by
    nlinarith [sq_nonneg (v 4), sq_nonneg (v 5), sq_nonneg (v 6)]
  nlinarith

/-- Smooth Riemannian metric `kenmotsuS7Form` on `ℝ⁷`. -/
def kenmotsuS7Metric :
    ContMDiffRiemannianMetric 𝓘(ℝ, KenmotsuS7Base) ∞ KenmotsuS7Base
      (fun x : KenmotsuS7Base ↦ TangentSpace 𝓘(ℝ, KenmotsuS7Base) x) :=
  TauCeti.coerciveRiemannianMetric kenmotsuS7Form contDiff_kenmotsuS7Form
    (fun p u v ↦ by rw [kenmotsuS7Form_apply, kenmotsuS7Form_apply]; ring)
    isCoercive_kenmotsuS7Form

/-- Inner product of `kenmotsuS7Metric` on `KenmotsuS7Base` evaluates to `kenmotsuS7Form`. -/
theorem kenmotsuS7Metric_inner (z : KenmotsuS7Base)
    (u v : TangentSpace 𝓘(ℝ, KenmotsuS7Base) z) :
    kenmotsuS7Metric.inner z u v =
      kenmotsuS7Form z (tangentSpaceCastModel 𝓘(ℝ, KenmotsuS7Base) z u)
        (tangentSpaceCastModel 𝓘(ℝ, KenmotsuS7Base) z v) :=
  TauCeti.coerciveRiemannianMetric_inner _ _ _ _ z u v

/-- Seven-dimensional warped-product manifold `(ℝ⁷, g)` carrying the `s = 3` Kenmotsu
`S`-manifold metric. -/
abbrev KenmotsuS7 : Type :=
  TauCeti.WithMetric kenmotsuS7Metric

/-- Riemannian inner product on `KenmotsuS7` in terms of `kenmotsuS7Form`. -/
theorem kenmotsuS7_inner_eq (x : KenmotsuS7) (u v : TangentSpace 𝓘(ℝ, KenmotsuS7Base) x) :
    inner ℝ u v = kenmotsuS7Form x.ofWithMetric
      (tangentSpaceCastModel 𝓘(ℝ, KenmotsuS7Base) x u)
      (tangentSpaceCastModel 𝓘(ℝ, KenmotsuS7Base) x v) := by
  rw [TauCeti.WithMetric.inner_def (g := kenmotsuS7Metric),
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply (g := kenmotsuS7Metric),
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply (g := kenmotsuS7Metric)]
  exact kenmotsuS7Metric_inner x.ofWithMetric _ _

private def kenmotsuS7PhiCLM : KenmotsuS7Base →L[ℝ] KenmotsuS7Base :=
  ((EuclideanSpace.basisFun (Fin 7) ℝ).toBasis.constr ℝ
    ![EuclideanSpace.single 1 1, -EuclideanSpace.single 0 1,
      EuclideanSpace.single 3 1, -EuclideanSpace.single 2 1, 0, 0, 0]).toContinuousLinearMap

private theorem kenmotsuS7PhiCLM_apply (v : KenmotsuS7Base) (i : Fin 7) :
    kenmotsuS7PhiCLM v i =
      match i with | 0 => -v 1 | 1 => v 0 | 2 => -v 3 | 3 => v 2 | 4 | 5 | 6 => 0 := by
  have hv : v = ∑ j : Fin 7, v j • (EuclideanSpace.basisFun (Fin 7) ℝ).toBasis j := by
    simpa [EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin 7) ℝ).toBasis.sum_repr v).symm
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [map_smul, kenmotsuS7PhiCLM, LinearMap.coe_toContinuousLinearMap',
    Module.Basis.constr_basis, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.reduceSucc, Fin.isValue]
  fin_cases i <;> simp

private def kenmotsuS7XiVec (α : Fin 3) : KenmotsuS7Base :=
  EuclideanSpace.single ⟨α.val + 4, by omega⟩ 1

private theorem kenmotsuS7XiVec_apply (α : Fin 3) (i : Fin 7) :
    kenmotsuS7XiVec α i = if i.val = α.val + 4 then 1 else 0 := by
  rw [show kenmotsuS7XiVec α i = Pi.single (M := fun _ : Fin 7 ↦ ℝ) ⟨α.val + 4, by omega⟩ 1 i
      from rfl, Pi.single_apply]
  simp only [Fin.ext_iff]

private theorem kenmotsuS7PhiCLM_xi (α : Fin 3) :
    kenmotsuS7PhiCLM (kenmotsuS7XiVec α) = 0 := by
  ext i; fin_cases α <;> fin_cases i <;> simp [kenmotsuS7PhiCLM_apply, kenmotsuS7XiVec_apply]

private theorem kenmotsuS7PhiCLM_sq (v : KenmotsuS7Base) :
    kenmotsuS7PhiCLM (kenmotsuS7PhiCLM v) =
      -v + ∑ α : Fin 3, kenmotsuS7CoordL ⟨α.val + 4, by omega⟩ v • kenmotsuS7XiVec α := by
  ext i; fin_cases i <;> simp [kenmotsuS7PhiCLM_apply, Fin.sum_univ_three, kenmotsuS7XiVec_apply]

/-- Smooth `3`-framed metric `φ`-structure on `KenmotsuS7`. -/
def kenmotsuS7FramedPhi :
    FramedMetricPhiStructure 3 𝓘(ℝ, KenmotsuS7Base) KenmotsuS7 where
  toFramedPhi x :=
    { φ := (kenmotsuS7PhiCLM.toLinearMap :
        TangentSpace 𝓘(ℝ, KenmotsuS7Base) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, KenmotsuS7Base) x)
      ξ := fun α ↦ (kenmotsuS7XiVec α : TangentSpace 𝓘(ℝ, KenmotsuS7Base) x)
      η := fun α ↦ ((kenmotsuS7CoordL ⟨α.val + 4, by omega⟩).toLinearMap :
        Module.Dual ℝ (TangentSpace 𝓘(ℝ, KenmotsuS7Base) x))
      η_ξ α β := by
        change kenmotsuS7XiVec β ⟨α.val + 4, by omega⟩ = if α = β then 1 else 0
        fin_cases α <;> fin_cases β <;> simp [kenmotsuS7XiVec_apply]
      φ_ξ := kenmotsuS7PhiCLM_xi
      φ_apply_φ := kenmotsuS7PhiCLM_sq }
  contMDiff_ξ α := by
    let c₀ : Π z : KenmotsuS7Base, TangentSpace 𝓘(ℝ, KenmotsuS7Base) z :=
      fun _ ↦ kenmotsuS7XiVec α
    have hc₀ : ContMDiff 𝓘(ℝ, KenmotsuS7Base) 𝓘(ℝ, KenmotsuS7Base).tangent ∞ (T% c₀) :=
      (contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := c₀)).2 contDiff_const
    have hpb := hc₀.mpullback_vectorField
      (TauCeti.WithMetric.contMDiff_ofWithMetric (k := ∞) (g := kenmotsuS7Metric))
      (fun _ ↦ by
        rw [TauCeti.WithMetric.mfderiv_ofWithMetric]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩)
      (by simp)
    rwa [mpullback_ofWithMetric] at hpb
  contMDiff_φ_apply X hX := by
    let X₀ : Π z : KenmotsuS7Base, TangentSpace 𝓘(ℝ, KenmotsuS7Base) z :=
      mpullback 𝓘(ℝ, KenmotsuS7Base) 𝓘(ℝ, KenmotsuS7Base)
        (TauCeti.WithMetric.toWithMetric kenmotsuS7Metric) X
    have hX₀ : ContMDiff 𝓘(ℝ, KenmotsuS7Base) 𝓘(ℝ, KenmotsuS7Base).tangent ∞ (T% X₀) :=
      hX.mpullback_vectorField
        (TauCeti.WithMetric.contMDiff_toWithMetric (k := ∞) (g := kenmotsuS7Metric))
        (fun _ ↦ by
          rw [TauCeti.WithMetric.mfderiv_toWithMetric]
          exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩)
        (by simp)
    let φX₀ : Π z : KenmotsuS7Base, TangentSpace 𝓘(ℝ, KenmotsuS7Base) z :=
      fun z ↦ kenmotsuS7PhiCLM (X₀ z)
    have hφX₀ : ContMDiff 𝓘(ℝ, KenmotsuS7Base) 𝓘(ℝ, KenmotsuS7Base).tangent ∞ (T% φX₀) :=
      (contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := φX₀)).2
        (kenmotsuS7PhiCLM.contDiff.comp ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).1 hX₀))
    have hpb := hφX₀.mpullback_vectorField
      (TauCeti.WithMetric.contMDiff_ofWithMetric (k := ∞) (g := kenmotsuS7Metric))
      (fun _ ↦ by
        rw [TauCeti.WithMetric.mfderiv_ofWithMetric]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩)
      (by simp)
    have heq : (fun y : KenmotsuS7 ↦ φX₀ y.ofWithMetric) = fun y ↦ kenmotsuS7PhiCLM (X y) :=
      funext fun y ↦ by cases y; simp [φX₀, X₀, mpullback_toWithMetric]; rfl
    rwa [mpullback_ofWithMetric, heq] at hpb
  inner_φ_φ x u v := by
    rw [kenmotsuS7_inner_eq x _ _, kenmotsuS7_inner_eq x u v]
    let u0 : KenmotsuS7Base := tangentSpaceCastModel 𝓘(ℝ, KenmotsuS7Base) x u
    let v0 : KenmotsuS7Base := tangentSpaceCastModel 𝓘(ℝ, KenmotsuS7Base) x v
    change kenmotsuS7Form x.ofWithMetric (kenmotsuS7PhiCLM u0) (kenmotsuS7PhiCLM v0) =
      kenmotsuS7Form x.ofWithMetric u0 v0 -
        ∑ α : Fin 3, u0 ⟨α.val + 4, by omega⟩ * v0 ⟨α.val + 4, by omega⟩
    have h0 : (⟨(0 : Fin 3).val + 4, by omega⟩ : Fin 7) = 4 := rfl
    have h1 : (⟨(1 : Fin 3).val + 4, by omega⟩ : Fin 7) = 5 := rfl
    have h2 : (⟨(2 : Fin 3).val + 4, by omega⟩ : Fin 7) = 6 := rfl
    rw [kenmotsuS7Form_apply, kenmotsuS7Form_apply]
    simp only [kenmotsuS7PhiCLM_apply, Fin.sum_univ_three, Fin.isValue, h0, h1, h2]; ring

/-- Coordinate formula for `kenmotsuS7FramedPhi.φ` in `KenmotsuS7Base`. -/
@[simp] theorem kenmotsuS7FramedPhi_φ_apply
    (x : KenmotsuS7) (u : TangentSpace 𝓘(ℝ, KenmotsuS7Base) x) (i : Fin 7) :
    tangentSpaceCastModel 𝓘(ℝ, KenmotsuS7Base) x (kenmotsuS7FramedPhi.φ x u) i =
      match i with
      | 0 => -(tangentSpaceCastModel 𝓘(ℝ, KenmotsuS7Base) x u 1)
      | 1 => tangentSpaceCastModel 𝓘(ℝ, KenmotsuS7Base) x u 0
      | 2 => -(tangentSpaceCastModel 𝓘(ℝ, KenmotsuS7Base) x u 3)
      | 3 => tangentSpaceCastModel 𝓘(ℝ, KenmotsuS7Base) x u 2
      | 4 | 5 | 6 => 0 :=
  kenmotsuS7PhiCLM_apply u i

/-- Coordinate formula for `kenmotsuS7FramedPhi.ξ` in `KenmotsuS7Base`. -/
@[simp] theorem kenmotsuS7FramedPhi_ξ_apply
    (x : KenmotsuS7) (α : Fin 3) (i : Fin 7) :
    tangentSpaceCastModel 𝓘(ℝ, KenmotsuS7Base) x (kenmotsuS7FramedPhi.ξ x α) i =
      if i.val = α.val + 4 then 1 else 0 :=
  kenmotsuS7XiVec_apply α i

/-- Coordinate formula for `kenmotsuS7FramedPhi.η` in `KenmotsuS7Base`. -/
@[simp] theorem kenmotsuS7FramedPhi_η_apply
    (x : KenmotsuS7) (α : Fin 3) (u : TangentSpace 𝓘(ℝ, KenmotsuS7Base) x) :
    kenmotsuS7FramedPhi.η x α u =
      tangentSpaceCastModel 𝓘(ℝ, KenmotsuS7Base) x u ⟨α.val + 4, by omega⟩ := by
  change kenmotsuS7CoordL ⟨α.val + 4, by omega⟩ (tangentSpaceCastModel 𝓘(ℝ, KenmotsuS7Base) x u) = _
  exact kenmotsuS7CoordL_apply _ _

private theorem fderiv_kenmotsuS7Form_apply (p u a b : KenmotsuS7Base) :
    fderiv ℝ kenmotsuS7Form p u a b =
      2 * (u 4 + u 5 + u 6) * kenmotsuS7Weight p *
        (a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3) := by
  have hd : DifferentiableAt ℝ kenmotsuS7Form p :=
    contDiff_kenmotsuS7Form.differentiable (by simp) p
  rw [← TauCeti.fderiv_clm_apply_const_apply₂ hd a b u]
  let L : KenmotsuS7Base →L[ℝ] ℝ :=
    kenmotsuS7CoordL 4 + kenmotsuS7CoordL 5 + kenmotsuS7CoordL 6
  have hsum : HasFDerivAt (fun q : KenmotsuS7Base ↦ q 4 + q 5 + q 6) L p :=
    ((kenmotsuS7CoordL 4).hasFDerivAt.add (kenmotsuS7CoordL 5).hasFDerivAt).add
      (kenmotsuS7CoordL 6).hasFDerivAt
  have hw : HasFDerivAt kenmotsuS7Weight ((2 * kenmotsuS7Weight p) • L) p :=
    (hsum.const_mul 2).exp.congr_fderiv <| by
      ext v; simp [kenmotsuS7Weight]; ring
  have hform_eq : (fun q ↦ kenmotsuS7Form q a b) =
      fun q ↦ (a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3) * kenmotsuS7Weight q +
        (a 4 * b 4 + a 5 * b 5 + a 6 * b 6) :=
    funext fun q ↦ by rw [kenmotsuS7Form_apply, mul_comm]
  have hf : HasFDerivAt (fun q ↦ kenmotsuS7Form q a b)
      ((a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3) • ((2 * kenmotsuS7Weight p) • L)) p := by
    rw [hform_eq]
    exact (hw.const_mul _).add_const _
  rw [hf.fderiv]
  simp only [smul_apply, add_apply, kenmotsuS7CoordL_apply, smul_eq_mul, L]; ring

private def kenmotsuS7Gamma (p u v : KenmotsuS7Base) : KenmotsuS7Base :=
  WithLp.toLp 2 fun i : Fin 7 ↦ match i with
    | 0 => (u 4 + u 5 + u 6) * v 0 + (v 4 + v 5 + v 6) * u 0
    | 1 => (u 4 + u 5 + u 6) * v 1 + (v 4 + v 5 + v 6) * u 1
    | 2 => (u 4 + u 5 + u 6) * v 2 + (v 4 + v 5 + v 6) * u 2
    | 3 => (u 4 + u 5 + u 6) * v 3 + (v 4 + v 5 + v 6) * u 3
    | 4 | 5 | 6 => -kenmotsuS7Weight p * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3)

private theorem kenmotsuS7_leviCivitaConnection_eq
    {V : Π y : KenmotsuS7, TangentSpace 𝓘(ℝ, KenmotsuS7Base) y} {x : KenmotsuS7}
    (hV : MDifferentiableAt 𝓘(ℝ, KenmotsuS7Base) 𝓘(ℝ, KenmotsuS7Base).tangent (T% V) x)
    (u : TangentSpace 𝓘(ℝ, KenmotsuS7Base) x) :
    leviCivitaConnection 𝓘(ℝ, KenmotsuS7Base) KenmotsuS7 V x u =
      fderiv ℝ (fun z : KenmotsuS7Base ↦ V (TauCeti.WithMetric.toWithMetric _ z))
        x.ofWithMetric u + kenmotsuS7Gamma x.ofWithMetric u (V x) := by
  let u0 : KenmotsuS7Base := u; let v0 : KenmotsuS7Base := V x
  refine withMetric_leviCivitaConnection_eq_fderiv_add kenmotsuS7Metric
    (fun z v w ↦ TauCeti.coerciveRiemannianMetric_inner _ _ _ _ z v w)
    (fun z ↦ contDiff_kenmotsuS7Form.differentiable (by simp) z)
    hV u0 (kenmotsuS7Gamma x.ofWithMetric u0 v0) fun w ↦ ?_
  change 2 * kenmotsuS7Form x.ofWithMetric (kenmotsuS7Gamma x.ofWithMetric u0 v0) w =
    fderiv ℝ kenmotsuS7Form x.ofWithMetric u0 v0 w +
      fderiv ℝ kenmotsuS7Form x.ofWithMetric v0 w u0 -
      fderiv ℝ kenmotsuS7Form x.ofWithMetric w u0 v0
  rw [kenmotsuS7Form_apply, fderiv_kenmotsuS7Form_apply, fderiv_kenmotsuS7Form_apply,
    fderiv_kenmotsuS7Form_apply]
  simp only [kenmotsuS7Gamma]; ring

/-- Positive witness: `kenmotsuS7FramedPhi` is a Kenmotsu `S`-manifold. -/
theorem isKenmotsuSManifold_kenmotsuS7FramedPhi :
    kenmotsuS7FramedPhi.IsKenmotsuSManifold := by
  refine ⟨fun Y x u hY ↦ ?_, fun α x u ↦ ?_⟩
  · have hY₀ : DifferentiableAt ℝ (fun z : KenmotsuS7Base ↦ Y (TauCeti.WithMetric.toWithMetric _ z))
        x.ofWithMetric := withMetric_differentiableAt_comp_toWithMetric kenmotsuS7Metric hY
    have hφY_md : MDifferentiableAt 𝓘(ℝ, KenmotsuS7Base) 𝓘(ℝ, KenmotsuS7Base).tangent
        (T% fun y ↦ kenmotsuS7FramedPhi.φ y (Y y)) x := by
      let _ : T2Space KenmotsuS7 := (TauCeti.WithMetric.homeomorph kenmotsuS7Metric).symm.t2Space
      exact kenmotsuS7FramedPhi.mdifferentiableAt_φ_apply hY
    have h1 := kenmotsuS7_leviCivitaConnection_eq hφY_md u
    have h2 := kenmotsuS7_leviCivitaConnection_eq hY u
    let u0 : KenmotsuS7Base := u; let y0 : KenmotsuS7Base := Y x
    have hfd : fderiv ℝ (fun z : KenmotsuS7Base ↦
          kenmotsuS7PhiCLM (Y (TauCeti.WithMetric.toWithMetric _ z))) x.ofWithMetric u0 =
        kenmotsuS7PhiCLM (fderiv ℝ (fun z : KenmotsuS7Base ↦
          Y (TauCeti.WithMetric.toWithMetric _ z)) x.ofWithMetric u0) :=
      DFunLike.congr_fun
        ((kenmotsuS7PhiCLM.hasFDerivAt.comp x.ofWithMetric hY₀.hasFDerivAt).fderiv) u0
    have hinner : inner ℝ (kenmotsuS7FramedPhi.φ x u) (Y x) =
        kenmotsuS7Weight x.ofWithMetric *
          ((-u0 1) * y0 0 + u0 0 * y0 1 + (-u0 3) * y0 2 + u0 2 * y0 3) := by
      rw [kenmotsuS7_inner_eq x (kenmotsuS7FramedPhi.φ x u) (Y x)]
      dsimp only [kenmotsuS7FramedPhi, FramedMetricPhiStructure.φ]
      change kenmotsuS7Form x.ofWithMetric (kenmotsuS7PhiCLM u0) y0 = _
      rw [kenmotsuS7Form_apply]; simp [kenmotsuS7PhiCLM_apply]
    rw [FramedMetricPhiStructure.covDerivPhi_def, h1, h2, hinner]
    dsimp only [kenmotsuS7FramedPhi, FramedMetricPhiStructure.φ, FramedMetricPhiStructure.ξ,
      FramedMetricPhiStructure.η]
    change fderiv ℝ (fun z : KenmotsuS7Base ↦
          kenmotsuS7PhiCLM (Y (TauCeti.WithMetric.toWithMetric _ z))) x.ofWithMetric u0 +
        kenmotsuS7Gamma x.ofWithMetric u0 (kenmotsuS7PhiCLM y0) -
      kenmotsuS7PhiCLM (fderiv ℝ (fun z : KenmotsuS7Base ↦
          Y (TauCeti.WithMetric.toWithMetric _ z)) x.ofWithMetric u0 +
        kenmotsuS7Gamma x.ofWithMetric u0 y0) =
      ∑ α : Fin 3, ((kenmotsuS7Weight x.ofWithMetric *
        ((-u0 1) * y0 0 + u0 0 * y0 1 + (-u0 3) * y0 2 + u0 2 * y0 3)) • kenmotsuS7XiVec α -
        (y0 ⟨α.val + 4, by omega⟩) • kenmotsuS7PhiCLM u0)
    rw [hfd, map_add, add_sub_add_left_eq_sub]; ext i
    fin_cases i <;>
      simp [kenmotsuS7Gamma, kenmotsuS7PhiCLM_apply, kenmotsuS7XiVec_apply,
        Fin.sum_univ_three] <;> ring
  · have hξ_md : MDifferentiableAt 𝓘(ℝ, KenmotsuS7Base) 𝓘(ℝ, KenmotsuS7Base).tangent
        (T% fun y : KenmotsuS7 ↦ kenmotsuS7FramedPhi.ξ y α) x :=
      kenmotsuS7FramedPhi.mdifferentiableAt_ξ α x
    let u0 : KenmotsuS7Base := u; rw [kenmotsuS7_leviCivitaConnection_eq hξ_md u]
    have hconst : fderiv ℝ (fun _ : KenmotsuS7Base ↦ kenmotsuS7XiVec α) x.ofWithMetric u0 = 0 := by
      rw [fderiv_const_apply]; rfl
    dsimp only [kenmotsuS7FramedPhi, FramedMetricPhiStructure.φ, FramedMetricPhiStructure.ξ]
    change fderiv ℝ (fun _ : KenmotsuS7Base ↦ kenmotsuS7XiVec α) x.ofWithMetric u0 +
        kenmotsuS7Gamma x.ofWithMetric u0 (kenmotsuS7XiVec α) =
      -kenmotsuS7PhiCLM (kenmotsuS7PhiCLM u0)
    rw [hconst, zero_add]; ext i
    fin_cases α <;> fin_cases i <;>
      simp [kenmotsuS7Gamma, kenmotsuS7XiVec_apply, kenmotsuS7PhiCLM_apply]

/-- Non-degeneracy of `kenmotsuS7FramedPhi`: `φ ≠ 0` on `KenmotsuS7`. -/
theorem exists_φ_ne_zero_kenmotsuS7FramedPhi :
    ∃ (p : KenmotsuS7) (u : TangentSpace 𝓘(ℝ, KenmotsuS7Base) p),
      kenmotsuS7FramedPhi.φ p u ≠ 0 := by
  refine ⟨TauCeti.WithMetric.toWithMetric kenmotsuS7Metric 0,
    (EuclideanSpace.single 0 1 : KenmotsuS7Base), fun h0 ↦ ?_⟩
  have h' : kenmotsuS7PhiCLM (EuclideanSpace.single (0 : Fin 7) (1 : ℝ)) = 0 := h0
  have h1 : (kenmotsuS7PhiCLM (EuclideanSpace.single (0 : Fin 7) (1 : ℝ))) 1 = 0 := by
    have hc := congrArg (fun v : KenmotsuS7Base ↦ v 1) h'
    change _ = (0 : KenmotsuS7Base) 1 at hc
    rwa [show (0 : KenmotsuS7Base) 1 = 0 from rfl] at hc
  simp [kenmotsuS7PhiCLM_apply] at h1

/-- Negative witness: `kenmotsuS7FramedPhi` is not an `S`-manifold. -/
theorem not_isSManifold_kenmotsuS7FramedPhi :
    ¬ kenmotsuS7FramedPhi.IsSManifold := fun hS ↦
  (hS.not_isKenmotsuSManifold (by norm_num) exists_φ_ne_zero_kenmotsuS7FramedPhi)
    isKenmotsuSManifold_kenmotsuS7FramedPhi

end KenmotsuS7Witness

section FlatWitness

/-- Canonical `1`-framed metric `φ`-structure of flat cosymplectic `ℝ³`. -/
@[expose] def stdCosymplecticR3FramedPhi :
    FramedMetricPhiStructure 1 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  FramedMetricPhiStructure.ofAlmostContactMetric standardCosymplecticR3

private theorem exists_nonzero_ker_eta_stdCosymplecticR3 :
    ∃ v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (0 : EuclideanSpace ℝ (Fin 3)),
      v ≠ 0 ∧ stdCosymplecticR3FramedPhi.η (0 : EuclideanSpace ℝ (Fin 3)) 0 v = 0 := by
  let p : EuclideanSpace ℝ (Fin 3) := 0
  let cast := tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p
  let u₀ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p := cast.symm (WithLp.toLp 2 ![1, 0, 0])
  let u₁ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p := cast.symm (WithLp.toLp 2 ![0, 1, 0])
  by_cases h0 : stdCosymplecticR3FramedPhi.η p 0 u₀ = 0
  · refine ⟨u₀, fun h ↦ ?_, h0⟩
    have hc := congrArg (fun w ↦ cast w 0) h
    rw [ContinuousLinearEquiv.apply_symm_apply, map_zero] at hc
    change (1 : ℝ) = 0 at hc; norm_num at hc
  · refine ⟨stdCosymplecticR3FramedPhi.η p 0 u₁ • u₀ -
        stdCosymplecticR3FramedPhi.η p 0 u₀ • u₁, fun h ↦ h0 ?_, ?_⟩
    · have hc := congrArg (fun w ↦ cast w 1) h
      rw [map_sub, map_smul, map_smul, ContinuousLinearEquiv.apply_symm_apply,
        ContinuousLinearEquiv.apply_symm_apply, map_zero] at hc
      change stdCosymplecticR3FramedPhi.η p 0 u₁ * 0 - stdCosymplecticR3FramedPhi.η p 0 u₀ * 1 = 0
        at hc
      linarith
    · rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]

private theorem cov_ξ_zero_stdCosymplecticR3
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (0 : EuclideanSpace ℝ (Fin 3))) :
    leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
      (fun y ↦ stdCosymplecticR3FramedPhi.ξ y 0) (0 : EuclideanSpace ℝ (Fin 3)) v = 0 := by
  rw [show (fun y ↦ stdCosymplecticR3FramedPhi.ξ y 0) = standardCosymplecticR3.ξ from rfl]
  simpa using isCosymplectic_standardCosymplecticR3.covDeriv_ξ (0 : EuclideanSpace ℝ (Fin 3)) v

/-- Negative witness: flat cosymplectic `ℝ³` is not an `S`-manifold. -/
theorem not_isSManifold_stdCosymplecticR3FramedPhi :
    ¬ stdCosymplecticR3FramedPhi.IsSManifold := by
  intro hS; obtain ⟨v, hv0, hη⟩ := exists_nonzero_ker_eta_stdCosymplecticR3
  have hcov := hS.cov_ξ_eq 0 (0 : EuclideanSpace ℝ (Fin 3)) v
  rw [cov_ξ_zero_stdCosymplecticR3 v, eq_comm, neg_eq_zero] at hcov
  have hinner := congrArg (fun w ↦ inner ℝ w w) hcov
  have hz : inner ℝ (0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (0 : EuclideanSpace ℝ (Fin 3))) 0 = 0 := inner_zero_left _
  have hφ := stdCosymplecticR3FramedPhi.inner_φ_φ (0 : EuclideanSpace ℝ (Fin 3)) v v
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    ← FramedMetricPhiStructure.φ_def, ← FramedMetricPhiStructure.η_def, hη, mul_zero,
    sub_zero] at hφ
  exact hv0 (inner_self_eq_zero.mp (by rw [← hφ, hinner, hz]))

/-- Negative witness: flat cosymplectic `ℝ³` is not a Kenmotsu `S`-manifold. -/
theorem not_isKenmotsuSManifold_stdCosymplecticR3FramedPhi :
    ¬ stdCosymplecticR3FramedPhi.IsKenmotsuSManifold := by
  intro hK; obtain ⟨v, hv0, hη⟩ := exists_nonzero_ker_eta_stdCosymplecticR3
  have hcov := hK.cov_ξ_eq 0 (0 : EuclideanSpace ℝ (Fin 3)) v
  rw [cov_ξ_zero_stdCosymplecticR3 v, eq_comm, neg_eq_zero] at hcov
  have hinner := congrArg (fun w ↦ inner ℝ w w) hcov
  have hz : inner ℝ (0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (0 : EuclideanSpace ℝ (Fin 3))) 0 = 0 := inner_zero_left _
  have h1 := stdCosymplecticR3FramedPhi.inner_φ_φ (0 : EuclideanSpace ℝ (Fin 3))
    (stdCosymplecticR3FramedPhi.φ (0 : EuclideanSpace ℝ (Fin 3)) v)
    (stdCosymplecticR3FramedPhi.φ (0 : EuclideanSpace ℝ (Fin 3)) v)
  have h2 := stdCosymplecticR3FramedPhi.inner_φ_φ (0 : EuclideanSpace ℝ (Fin 3)) v v
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    ← FramedMetricPhiStructure.φ_def, ← FramedMetricPhiStructure.η_def,
    FramedMetricPhiStructure.η_φ, hη, mul_zero, sub_zero] at h1 h2
  exact hv0 (inner_self_eq_zero.mp (by rw [← h2, ← h1, hinner, hz]))

end FlatWitness

end ContactGeometry
