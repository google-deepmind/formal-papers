module

public import Mathlib.Analysis.Convex.Contractible
public import TauCeti.Geometry.Contact.Distribution
public import TauCeti.Geometry.Contact.Reeb
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.Riemannian.LieGroup.LeftInvariant
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality

/-!
# Pointwise Almost Paracontact Structures and the Hyperbolic Heisenberg Group

This module develops pointwise almost paracontact structures `(φ, ξ, η)` on real vector spaces,
the eigenspace splitting of `ker η` into `±1`-eigenspaces of `φ`, compatible bilinear forms and
associated metrics `g(v, w) = (1 / 2) B(φ v, w) + σ η(v) η(w)`, and the `(2n + 1)`-dimensional
hyperbolic Heisenberg group `HyperbolicHeisenbergGroup n` as the canonical Lie-group model of
paracontact pseudo-Riemannian geometry of signature `(n, n + 1)`.

## Main declarations

- `TauCeti.ParacontactStructure`: pointwise almost paracontact structure `(φ, ξ, η)` on a real
  module `V` (`η ξ = 1`, `φ (φ v) = v - η v • ξ`).
- `TauCeti.ParacontactStructure.plusEigen`, `TauCeti.ParacontactStructure.minusEigen`: `±1`
  eigenspaces of `φ` inside `ker η`, decomposing `ker η` as an internal direct sum.
- `TauCeti.ParacontactStructure.Compatible`: compatibility of `(φ, ξ, η)` with a bilinear form
  `B` (`B ξ v = 0`, `B (φ v) (φ w) = -B v w`, nondegeneracy of `B` on `ker η`).
- `TauCeti.ParacontactStructure.associatedMetric`: indefinite metric
  `g(v, w) = (1 / 2) * B (φ v) w + σ * η v * η w` (`σ ≠ 0`), symmetric and nondegenerate when
  `B` is alternating and compatible with `S`.
- `TauCeti.HyperbolicHeisenbergGroup`: `(2n + 1)`-dimensional hyperbolic Heisenberg Lie group
  with `(u₁, v₁, t₁) * (u₂, v₂, t₂) = (u₁ + u₂, v₁ + v₂, t₁ + t₂ - (⟪u₁, v₂⟫ - ⟪v₁, u₂⟫))`.
- `TauCeti.HyperbolicHeisenbergGroup.contactForm`,
  `TauCeti.HyperbolicHeisenbergGroup.isContactForm_contactForm`,
  `TauCeti.HyperbolicHeisenbergGroup.reebVectorField_contactForm`: left-invariant contact
  one-form `-dt - (⟪u, dv⟫ - ⟪v, du⟫)`, contactness for all `n : ℕ`, Reeb field `(0, 0, -1)`,
  and non-involutivity of `ker α` for `0 < n` vs involutivity at `n = 0`.
- `TauCeti.HyperbolicHeisenbergGroup.paracontactStructureAt`,
  `TauCeti.HyperbolicHeisenbergGroup.compatible_paracontactStructureAt`,
  `TauCeti.HyperbolicHeisenbergGroup.hyperbolicMetric`,
  `TauCeti.HyperbolicHeisenbergGroup.hyperbolicMetric_signature`: canonical compatible paracontact
  structure, left-invariant metric of signature `(n, n + 1)` (`(1, 2)` at `n = 1`), compatibility
  identities, and `[Nontrivial]` `n = 1` witnesses.
-/

@[expose] public section

open Bundle Manifold Module VectorField
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti

/-! ### Pointwise Almost Paracontact Structures -/

/-- A pointwise almost paracontact structure on a real module `V` consists of a real-linear
endomorphism `φ : V →ₗ[ℝ] V`, a characteristic (Reeb) vector `ξ : V`, and a contact covector
`η : Module.Dual ℝ V` satisfying `η ξ = 1` and `φ (φ v) = v - η v • ξ` for all `v : V`. -/
structure ParacontactStructure (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- The real-linear endomorphism `φ` of the almost paracontact structure. -/
  φ : V →ₗ[ℝ] V
  /-- The characteristic (Reeb) vector `ξ`. -/
  ξ : V
  /-- The contact covector `η`. -/
  η : Module.Dual ℝ V
  /-- Normalization `η(ξ) = 1`. -/
  η_ξ : η ξ = 1
  /-- Defining identity `φ(φ(v)) = v - η(v) ξ`. -/
  φ_apply_φ : ∀ v : V, φ (φ v) = v - η v • ξ

namespace ParacontactStructure

section Module

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Coercion of an almost paracontact structure to a function via its endomorphism `φ`. -/
instance instCoeFun : CoeFun (ParacontactStructure V) (fun _ ↦ V → V) :=
  ⟨fun S ↦ S.φ⟩

/-- Two almost paracontact structures with the same endomorphism, Reeb vector, and covector are
equal. -/
@[ext]
theorem ext {S₁ S₂ : ParacontactStructure V}
    (hφ : ∀ v, S₁.φ v = S₂.φ v) (hξ : S₁.ξ = S₂.ξ) (hη : ∀ v, S₁.η v = S₂.η v) :
    S₁ = S₂ := by
  cases S₁; cases S₂; simp only [mk.injEq]
  exact ⟨LinearMap.ext hφ, hξ, LinearMap.ext hη⟩

attribute [simp, grind =] ParacontactStructure.η_ξ ParacontactStructure.φ_apply_φ

/-- The characteristic vector `ξ` of an almost paracontact structure is nonzero. -/
theorem ξ_ne_zero (S : ParacontactStructure V) : S.ξ ≠ 0 := by
  intro h; have h1 := S.η_ξ; rw [h, map_zero] at h1; exact zero_ne_one h1

/-- The covector `η` of an almost paracontact structure is nonzero. -/
theorem η_ne_zero (S : ParacontactStructure V) : S.η ≠ 0 := by
  intro h; have h1 := S.η_ξ; rw [h, LinearMap.zero_apply] at h1; exact zero_ne_one h1

/-- The endomorphism `φ` vanishes on the characteristic vector `ξ`. -/
@[simp, grind =]
theorem φ_ξ (S : ParacontactStructure V) : S.φ S.ξ = 0 := by
  set u := S.φ S.ξ
  have hu1 : S.φ u = 0 := by
    change S.φ (S.φ S.ξ) = 0; rw [S.φ_apply_φ, S.η_ξ, one_smul, sub_self]
  have hu2 : u = S.η u • S.ξ := by
    have h := S.φ_apply_φ u; rw [hu1, map_zero, eq_comm, sub_eq_zero] at h; exact h
  have hu3 : S.η u * S.η u = 0 := by
    have h := congrArg S.φ hu2
    rw [hu1, map_smul, show S.φ S.ξ = u from rfl, hu2, smul_smul] at h
    simpa [map_smul, S.η_ξ] using (congrArg S.η h).symm
  rw [hu2, mul_self_eq_zero.mp hu3, zero_smul]

/-- Applying `φ` three times recovers `φ`: `φ (φ (φ v)) = φ v`. -/
@[grind =]
theorem φ_φ_φ (S : ParacontactStructure V) (v : V) : S.φ (S.φ (S.φ v)) = S.φ v := by
  rw [S.φ_apply_φ v, map_sub, map_smul, S.φ_ξ, smul_zero, sub_zero]

/-- The covector `η` vanishes on the image of `φ`: `η (φ v) = 0`. -/
@[simp, grind =]
theorem η_φ (S : ParacontactStructure V) (v : V) : S.η (S.φ v) = 0 := by
  have h1 := S.φ_φ_φ v
  rw [S.φ_apply_φ (S.φ v)] at h1
  have h2 : S.η (S.φ v) • S.ξ = 0 := by
    simpa only [sub_sub_cancel, sub_self] using congrArg (fun x ↦ S.φ v - x) h1
  simpa [map_smul, S.η_ξ] using congrArg S.η h2

/-- Negating `φ` preserves the almost paracontact axioms with the same `(ξ, η)`. -/
def negPhi (S : ParacontactStructure V) : ParacontactStructure V where
  φ := -S.φ
  ξ := S.ξ
  η := S.η
  η_ξ := S.η_ξ
  φ_apply_φ v := by simp

theorem negPhi_def (S : ParacontactStructure V) :
    S.negPhi = ⟨-S.φ, S.ξ, S.η, S.η_ξ, fun v ↦ by simp⟩ := rfl

@[simp, grind =] theorem negPhi_φ (S : ParacontactStructure V) : S.negPhi.φ = -S.φ := rfl

@[simp, grind =] theorem negPhi_ξ (S : ParacontactStructure V) : S.negPhi.ξ = S.ξ := rfl

@[simp, grind =] theorem negPhi_η (S : ParacontactStructure V) : S.negPhi.η = S.η := rfl

theorem φ_mem_ker_η (S : ParacontactStructure V) (v : V) : S.φ v ∈ LinearMap.ker S.η :=
  LinearMap.mem_ker.mpr (S.η_φ v)

/-- The kernel of `φ` is the line `ℝ ∙ ξ` spanned by the characteristic vector. -/
theorem ker_φ (S : ParacontactStructure V) : LinearMap.ker S.φ = ℝ ∙ S.ξ := by
  ext v; rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  refine ⟨fun hv ↦ ⟨S.η v, ?_⟩, ?_⟩
  · have h := S.φ_apply_φ v; rw [hv, map_zero, eq_comm, sub_eq_zero] at h; exact h.symm
  · rintro ⟨c, rfl⟩; rw [map_smul, S.φ_ξ, smul_zero]

/-- The image of `φ` is the hyperplane `ker η`. -/
theorem range_φ (S : ParacontactStructure V) : LinearMap.range S.φ = LinearMap.ker S.η := by
  ext w; rw [LinearMap.mem_range, LinearMap.mem_ker]
  refine ⟨?_, fun hw ↦ ⟨S.φ w, ?_⟩⟩
  · rintro ⟨v, rfl⟩; exact S.η_φ v
  · rw [S.φ_apply_φ, hw, zero_smul, sub_zero]

/-- The vector space `V` splits as the direct sum `ker η ⊕ ℝ ∙ ξ`. -/
theorem isCompl_ker_η_span_ξ (S : ParacontactStructure V) :
    IsCompl (LinearMap.ker S.η) (ℝ ∙ S.ξ) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨eq_bot_iff.mpr fun v hv ↦ ?_, eq_top_iff.mpr fun v _ ↦ Submodule.mem_sup.mpr ?_⟩
  · rcases Submodule.mem_inf.mp hv with ⟨hv_ker, hv_span⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv_span
    rw [LinearMap.mem_ker, map_smul, S.η_ξ, smul_eq_mul, mul_one] at hv_ker
    rw [hv_ker, zero_smul]; exact Submodule.zero_mem _
  · refine ⟨v - S.η v • S.ξ, ?_, S.η v • S.ξ,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self S.ξ), sub_add_cancel v _⟩
    simp [LinearMap.mem_ker, S.η_ξ]

/-! #### Eigenspace splitting of `ker η` -/

/-- The `+1`-eigenspace `{v ∈ ker η | φ v = v}` of `φ` inside `ker η`. -/
def plusEigen (S : ParacontactStructure V) : Submodule ℝ V where
  carrier := {v : V | v ∈ LinearMap.ker S.η ∧ S.φ v = v}
  zero_mem' := ⟨Submodule.zero_mem _, map_zero S.φ⟩
  add_mem' ha hb := ⟨Submodule.add_mem _ ha.1 hb.1, by rw [map_add, ha.2, hb.2]⟩
  smul_mem' c _ ha := ⟨Submodule.smul_mem _ c ha.1, by rw [map_smul, ha.2]⟩

/-- The `-1`-eigenspace `{v ∈ ker η | φ v = -v}` of `φ` inside `ker η`. -/
def minusEigen (S : ParacontactStructure V) : Submodule ℝ V where
  carrier := {v : V | v ∈ LinearMap.ker S.η ∧ S.φ v = -v}
  zero_mem' := ⟨Submodule.zero_mem _, by rw [map_zero, neg_zero]⟩
  add_mem' ha hb := ⟨Submodule.add_mem _ ha.1 hb.1, by rw [map_add, ha.2, hb.2, neg_add]⟩
  smul_mem' c _ ha := ⟨Submodule.smul_mem _ c ha.1, by rw [map_smul, ha.2, smul_neg]⟩

theorem plusEigen_le_ker_η (S : ParacontactStructure V) : S.plusEigen ≤ LinearMap.ker S.η :=
  fun _ hv ↦ hv.1

theorem minusEigen_le_ker_η (S : ParacontactStructure V) : S.minusEigen ≤ LinearMap.ker S.η :=
  fun _ hv ↦ hv.1

@[simp, grind =]
theorem mem_plusEigen (S : ParacontactStructure V) {v : V} :
    v ∈ S.plusEigen ↔ S.η v = 0 ∧ S.φ v = v := Iff.rfl

@[simp, grind =]
theorem mem_minusEigen (S : ParacontactStructure V) {v : V} :
    v ∈ S.minusEigen ↔ S.η v = 0 ∧ S.φ v = -v := Iff.rfl

theorem mem_plusEigen_iff_φ_eq (S : ParacontactStructure V) {v : V} :
    v ∈ S.plusEigen ↔ S.φ v = v :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨LinearMap.mem_ker.mpr (by rw [← h, S.η_φ]), h⟩⟩

theorem mem_minusEigen_iff_φ_eq_neg (S : ParacontactStructure V) {v : V} :
    v ∈ S.minusEigen ↔ S.φ v = -v :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨LinearMap.mem_ker.mpr (by rw [← neg_neg v, ← h, map_neg, S.η_φ,
    neg_zero]), h⟩⟩

/-- The `+1` and `-1` eigenspaces `S.plusEigen` and `S.minusEigen` are disjoint. -/
theorem disjoint_plusEigen_minusEigen (S : ParacontactStructure V) :
    Disjoint S.plusEigen S.minusEigen := by
  rw [disjoint_iff]; refine eq_bot_iff.mpr fun v hv ↦ ?_
  rcases Submodule.mem_inf.mp hv with ⟨hp, hm⟩
  have hneg : v = -v := hp.2.symm.trans hm.2
  have h2 : (2 : ℝ) • v = 0 := by rw [two_smul]; conv_rhs => rw [← add_neg_cancel v, ← hneg]
  exact smul_eq_zero.mp h2 |>.resolve_left (by norm_num)

theorem half_smul_add_φ_mem_plusEigen (S : ParacontactStructure V) {u : V}
    (hu : u ∈ LinearMap.ker S.η) : ((1 / 2 : ℝ) • (u + S.φ u)) ∈ S.plusEigen := by
  refine ⟨by simp [LinearMap.mem_ker.mp hu], ?_⟩
  rw [map_smul, map_add, S.φ_apply_φ, LinearMap.mem_ker.mp hu, zero_smul, sub_zero, add_comm]

theorem half_smul_sub_φ_mem_minusEigen (S : ParacontactStructure V) {u : V}
    (hu : u ∈ LinearMap.ker S.η) : ((1 / 2 : ℝ) • (u - S.φ u)) ∈ S.minusEigen := by
  refine ⟨by simp [LinearMap.mem_ker.mp hu], ?_⟩
  rw [map_smul, map_sub, S.φ_apply_φ, LinearMap.mem_ker.mp hu, zero_smul, sub_zero, ← smul_neg]
  congr 1; abel

/-- Every vector `u` splits algebraically as `(1 / 2) • (u + φ u) + (1 / 2) • (u - φ u)`. -/
theorem eq_half_smul_add_φ_add_sub_φ (S : ParacontactStructure V) (u : V) :
    u = (1 / 2 : ℝ) • (u + S.φ u) + (1 / 2 : ℝ) • (u - S.φ u) := by
  rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ u, smul_smul]; norm_num

/-- The hyperplane `ker η` is the internal direct sum `S.plusEigen ⊔ S.minusEigen`. -/
theorem plusEigen_sup_minusEigen (S : ParacontactStructure V) :
    S.plusEigen ⊔ S.minusEigen = LinearMap.ker S.η := by
  refine le_antisymm (sup_le S.plusEigen_le_ker_η S.minusEigen_le_ker_η) fun u hu ↦ ?_
  rw [S.eq_half_smul_add_φ_add_sub_φ u]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (S.half_smul_add_φ_mem_plusEigen hu))
    (Submodule.mem_sup_right (S.half_smul_sub_φ_mem_minusEigen hu))

/-! #### Compatible Alternating Bilinear Forms and Associated Metrics -/

/-- An almost paracontact structure `S = (φ, ξ, η)` is compatible with a bilinear form `B` on `V`
if `∀ v, B S.ξ v = 0`, `∀ v w, B (S.φ v) (S.φ w) = -B v w`, and
`(B.restrict (LinearMap.ker S.η)).Nondegenerate`. -/
def Compatible (S : ParacontactStructure V) (B : LinearMap.BilinForm ℝ V) : Prop :=
  (∀ v : V, B S.ξ v = 0) ∧
    (∀ v w : V, B (S.φ v) (S.φ w) = -B v w) ∧
    (B.restrict (LinearMap.ker S.η)).Nondegenerate

@[grind =]
theorem compatible_iff (S : ParacontactStructure V) (B : LinearMap.BilinForm ℝ V) :
    S.Compatible B ↔
      (∀ v : V, B S.ξ v = 0) ∧
        (∀ v w : V, B (S.φ v) (S.φ w) = -B v w) ∧
        (B.restrict (LinearMap.ker S.η)).Nondegenerate := Iff.rfl

/-- The associated bilinear form `g(v, w) = (1 / 2) * B (φ v) w + σ * η v * η w` for `σ : ℝ`. -/
noncomputable def associatedMetric (S : ParacontactStructure V)
    (B : LinearMap.BilinForm ℝ V) (σ : ℝ) : LinearMap.BilinForm ℝ V :=
  (1 / 2 : ℝ) • (B ∘ₗ S.φ) + (σ • S.η).smulRight S.η

theorem associatedMetric_def (S : ParacontactStructure V) (B : LinearMap.BilinForm ℝ V) (σ : ℝ) :
    S.associatedMetric B σ = (1 / 2 : ℝ) • (B ∘ₗ S.φ) + (σ • S.η).smulRight S.η := rfl

@[simp, grind =]
theorem associatedMetric_apply (S : ParacontactStructure V) (B : LinearMap.BilinForm ℝ V)
    (σ : ℝ) (v w : V) :
    S.associatedMetric B σ v w = (1 / 2 : ℝ) * B (S.φ v) w + σ * S.η v * S.η w := rfl

/-- Evaluating `associatedMetric` on `(ξ, ξ)` yields `σ`. -/
@[grind =]
theorem associatedMetric_ξ_ξ (S : ParacontactStructure V) (B : LinearMap.BilinForm ℝ V) (σ : ℝ) :
    S.associatedMetric B σ S.ξ S.ξ = σ := by simp

@[grind =]
theorem associatedMetric_ξ_left (S : ParacontactStructure V) (B : LinearMap.BilinForm ℝ V)
    (σ : ℝ) (v : V) : S.associatedMetric B σ S.ξ v = σ * S.η v := by simp

namespace Compatible

variable {S : ParacontactStructure V} {B : LinearMap.BilinForm ℝ V}

theorem apply_ξ_left (hS : S.Compatible B) (v : V) : B S.ξ v = 0 := hS.1 v

theorem apply_ξ_right (hS : S.Compatible B) (hB : B.IsAlt) (v : V) : B v S.ξ = 0 := by
  rw [← hB.neg_eq, hS.apply_ξ_left, neg_zero]

theorem apply_φ_φ (hS : S.Compatible B) (v w : V) : B (S.φ v) (S.φ w) = -B v w := hS.2.1 v w

theorem nondegenerate_restrict (hS : S.Compatible B) :
    (B.restrict (LinearMap.ker S.η)).Nondegenerate := hS.2.2

/-- If `(φ, ξ, η)` is compatible with `B`, then `η` is a contact covector for `B`. -/
theorem isContact (hS : S.Compatible B) : S.η.IsContact B :=
  Module.Dual.isContact_def.mpr ⟨S.η_ne_zero, hS.nondegenerate_restrict⟩

/-- In finite dimensions, `ξ` of a `B`-compatible structure is the Reeb vector of `(η, B)`. -/
theorem reebVector_eq [FiniteDimensional ℝ V] (hS : S.Compatible B) :
    S.η.reebVector B = S.ξ := by
  symm; rw [hS.isContact.eq_reebVector_iff]
  exact ⟨S.η_ξ, fun w _ ↦ hS.apply_ξ_left w⟩

/-- For any compatible `S`, `φ` is `B`-skew-adjoint: `B (φ v) w = -B v (φ w)`. -/
theorem apply_φ_left_eq_neg_φ_right (hS : S.Compatible B) (v w : V) :
    B (S.φ v) w = -B v (S.φ w) := by
  have h := hS.apply_φ_φ (S.φ v) w
  rw [S.φ_apply_φ v, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
    hS.apply_ξ_left, smul_zero, sub_zero] at h
  linarith

/-- For an alternating form `B` and compatible `S`, `B (φ v) w = B (φ w) v`. -/
theorem apply_φ_comm (hS : S.Compatible B) (hB : B.IsAlt) (v w : V) :
    B (S.φ v) w = B (S.φ w) v := by
  rw [hS.apply_φ_left_eq_neg_φ_right v w, hB.neg_eq v (S.φ w)]

theorem negPhi (hS : S.Compatible B) : S.negPhi.Compatible B :=
  ⟨hS.apply_ξ_left, fun v w ↦ by simp [hS.apply_φ_φ], hS.nondegenerate_restrict⟩

/-- The associated metric `g(v, w) = (1 / 2) * B(φ v, w) + σ * η(v) η(w)` is symmetric when
`S` is compatible with an alternating form `B`. -/
theorem isSymm_associatedMetric (hS : S.Compatible B) (hB : B.IsAlt) (σ : ℝ) :
    (S.associatedMetric B σ).IsSymm := by
  refine ⟨fun v w ↦ ?_⟩
  simp only [associatedMetric_apply, hS.apply_φ_comm hB v w]; ring

@[grind =]
theorem associatedMetric_ξ_right (hS : S.Compatible B) (hB : B.IsAlt) (σ : ℝ) (v : V) :
    S.associatedMetric B σ v S.ξ = σ * S.η v := by
  rw [(hS.isSymm_associatedMetric hB σ).eq, S.associatedMetric_ξ_left]

/-- Vectors in `ker η` are `g`-orthogonal to `ξ`: `g(v, ξ) = 0`. -/
theorem associatedMetric_ker_ξ (hS : S.Compatible B) (hB : B.IsAlt) (σ : ℝ)
    {v : V} (hv : v ∈ LinearMap.ker S.η) : S.associatedMetric B σ v S.ξ = 0 := by
  rw [hS.associatedMetric_ξ_right hB, LinearMap.mem_ker.mp hv, mul_zero]

/-- Anti-unitarity identity `g(φ v, φ w) = -g(v, w) + σ * η(v) * η(w)`. -/
theorem associatedMetric_φ_φ (hS : S.Compatible B) (σ : ℝ) (v w : V) :
    S.associatedMetric B σ (S.φ v) (S.φ w) =
      -S.associatedMetric B σ v w + σ * S.η v * S.η w := by
  rw [associatedMetric_apply, S.η_φ, mul_zero, zero_mul, add_zero, hS.apply_φ_φ,
    associatedMetric_apply]; ring

/-- Fundamental form identity `2 * g(φ v, w) = B(v, w)`. -/
theorem two_mul_associatedMetric_φ_left (hS : S.Compatible B) (σ : ℝ) (v w : V) :
    2 * S.associatedMetric B σ (S.φ v) w = B v w := by
  rw [associatedMetric_apply, S.η_φ, mul_zero, zero_mul, add_zero, S.φ_apply_φ, map_sub,
    LinearMap.sub_apply, map_smul, LinearMap.smul_apply, hS.apply_ξ_left, smul_zero, sub_zero]
  ring

theorem two_mul_associatedMetric_φ_right (hS : S.Compatible B) (hB : B.IsAlt) (σ : ℝ) (v w : V) :
    2 * S.associatedMetric B σ v (S.φ w) = -B v w := by
  rw [(hS.isSymm_associatedMetric hB σ).eq v (S.φ w), hS.two_mul_associatedMetric_φ_left,
    ← hB.neg_eq w v, neg_neg]

/-- For `σ ≠ 0`, `S.associatedMetric B σ` is nondegenerate whenever `S` is compatible with an
alternating form `B`. -/
theorem nondegenerate_associatedMetric (hS : S.Compatible B) (hB : B.IsAlt)
    {σ : ℝ} (hσ : σ ≠ 0) : (S.associatedMetric B σ).Nondegenerate := by
  refine ((hS.isSymm_associatedMetric hB σ).isRefl.nondegenerate_iff_separatingLeft).mpr ?_
  intro v hv
  have hξ : S.η v = 0 := by
    have h0 := hv S.ξ; rw [hS.associatedMetric_ξ_right hB σ v, mul_eq_zero] at h0
    exact h0.resolve_left hσ
  have hker : ∀ w : LinearMap.ker S.η,
      (B.restrict (LinearMap.ker S.η)) ⟨v, LinearMap.mem_ker.mpr hξ⟩ w = 0 := by
    intro w
    have h0 : 2 * S.associatedMetric B σ v (S.φ w) = 0 := by rw [hv (S.φ w), mul_zero]
    rw [hS.two_mul_associatedMetric_φ_right hB σ v w, neg_eq_zero] at h0; exact h0
  exact congrArg Subtype.val (hS.nondegenerate_restrict.1 ⟨v, LinearMap.mem_ker.mpr hξ⟩ hker)

theorem apply_eq_zero_of_mem_plusEigen (hS : S.Compatible B)
    {u₁ u₂ : V} (h₁ : u₁ ∈ S.plusEigen) (h₂ : u₂ ∈ S.plusEigen) : B u₁ u₂ = 0 := by
  have hφ : B u₁ u₂ = -B u₁ u₂ := by
    calc B u₁ u₂ = B (S.φ u₁) (S.φ u₂) := by rw [h₁.2, h₂.2]
      _ = -B u₁ u₂ := hS.apply_φ_φ u₁ u₂
  linarith

theorem apply_eq_zero_of_mem_minusEigen (hS : S.Compatible B)
    {u₁ u₂ : V} (h₁ : u₁ ∈ S.minusEigen) (h₂ : u₂ ∈ S.minusEigen) : B u₁ u₂ = 0 := by
  have hφ : B u₁ u₂ = -B u₁ u₂ := by
    calc B u₁ u₂ = B (-S.φ u₁) (-S.φ u₂) := by rw [h₁.2, h₂.2, neg_neg, neg_neg]
      _ = B (S.φ u₁) (S.φ u₂) := by simp
      _ = -B u₁ u₂ := hS.apply_φ_φ u₁ u₂
  linarith

theorem associatedMetric_eq_zero_of_mem_plusEigen (hS : S.Compatible B) (σ : ℝ)
    {u₁ u₂ : V} (h₁ : u₁ ∈ S.plusEigen) (h₂ : u₂ ∈ S.plusEigen) :
    S.associatedMetric B σ u₁ u₂ = 0 := by
  rw [associatedMetric_apply, h₁.2, LinearMap.mem_ker.mp h₁.1, LinearMap.mem_ker.mp h₂.1,
    mul_zero, add_zero, hS.apply_eq_zero_of_mem_plusEigen h₁ h₂, mul_zero]

theorem associatedMetric_eq_zero_of_mem_minusEigen (hS : S.Compatible B) (σ : ℝ)
    {u₁ u₂ : V} (h₁ : u₁ ∈ S.minusEigen) (h₂ : u₂ ∈ S.minusEigen) :
    S.associatedMetric B σ u₁ u₂ = 0 := by
  rw [associatedMetric_apply, h₁.2, map_neg, LinearMap.neg_apply,
    LinearMap.mem_ker.mp h₁.1, LinearMap.mem_ker.mp h₂.1, mul_zero, add_zero,
    hS.apply_eq_zero_of_mem_minusEigen h₁ h₂, neg_zero, mul_zero]

end Compatible

end Module

end ParacontactStructure

end TauCeti

end

/-! ### The `(2n + 1)`-Dimensional Hyperbolic Heisenberg Group -/

public section

noncomputable section

open Bundle Manifold Module VectorField
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti

/-- The `(2n + 1)`-dimensional hyperbolic Heisenberg group `ℝⁿ × ℝⁿ × ℝ`, with coordinates
`(u, v, t)` and product
`(u₁, v₁, t₁) * (u₂, v₂, t₂) = (u₁ + u₂, v₁ + v₂, t₁ + t₂ - (⟪u₁, v₂⟫_ℝ - ⟪v₁, u₂⟫_ℝ))`. -/
def HyperbolicHeisenbergGroup (n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ

namespace HyperbolicHeisenbergGroup

section Manifold

variable {n : ℕ}

/-- The coordinates `(u, v, t)` of a point of `HyperbolicHeisenbergGroup n`. -/
def toProd :
    HyperbolicHeisenbergGroup n ≃
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ := Equiv.refl _

instance : TopologicalSpace (HyperbolicHeisenbergGroup n) :=
  inferInstanceAs
    (TopologicalSpace (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ))

instance : T2Space (HyperbolicHeisenbergGroup n) :=
  inferInstanceAs (T2Space (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ))

/-- `HyperbolicHeisenbergGroup n` is contractible: its underlying topology is Euclidean. -/
instance : ContractibleSpace (HyperbolicHeisenbergGroup n) :=
  inferInstanceAs
    (ContractibleSpace (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ))

instance :
    ChartedSpace (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
      (HyperbolicHeisenbergGroup n) :=
  inferInstanceAs
    (ChartedSpace (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ))

instance :
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ω
      (HyperbolicHeisenbergGroup n) :=
  inferInstanceAs
    (IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ω
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ))

/-- Construct a point of `HyperbolicHeisenbergGroup n` from `(u, v, t)`. -/
def mk (u v : EuclideanSpace ℝ (Fin n)) (t : ℝ) : HyperbolicHeisenbergGroup n :=
  toProd.symm (u, v, t)

/-- The first `ℝⁿ` coordinate `u` of a point of `HyperbolicHeisenbergGroup n`. -/
def u (p : HyperbolicHeisenbergGroup n) : EuclideanSpace ℝ (Fin n) := (toProd p).1

/-- The second `ℝⁿ` coordinate `v` of a point of `HyperbolicHeisenbergGroup n`. -/
def v (p : HyperbolicHeisenbergGroup n) : EuclideanSpace ℝ (Fin n) := (toProd p).2.1

/-- The central real coordinate `t` of a point of `HyperbolicHeisenbergGroup n`. -/
def t (p : HyperbolicHeisenbergGroup n) : ℝ := (toProd p).2.2

@[simp] theorem u_mk (a b : EuclideanSpace ℝ (Fin n)) (c : ℝ) : (mk a b c).u = a := (rfl)

@[simp] theorem v_mk (a b : EuclideanSpace ℝ (Fin n)) (c : ℝ) : (mk a b c).v = b := (rfl)

@[simp] theorem t_mk (a b : EuclideanSpace ℝ (Fin n)) (c : ℝ) : (mk a b c).t = c := (rfl)

@[simp] theorem toProd_mk (a b : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    toProd (mk a b c) = (a, b, c) := (rfl)

@[simp] theorem u_toProd_symm (r : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) :
    (toProd.symm r).u = r.1 := (rfl)

@[simp] theorem v_toProd_symm (r : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) :
    (toProd.symm r).v = r.2.1 := (rfl)

@[simp] theorem t_toProd_symm (r : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) :
    (toProd.symm r).t = r.2.2 := (rfl)

@[simp] theorem fst_toProd (p : HyperbolicHeisenbergGroup n) : (toProd p).1 = p.u := (rfl)

@[simp] theorem fst_snd_toProd (p : HyperbolicHeisenbergGroup n) : (toProd p).2.1 = p.v := (rfl)

@[simp] theorem snd_snd_toProd (p : HyperbolicHeisenbergGroup n) : (toProd p).2.2 = p.t := (rfl)

/-- A point of `HyperbolicHeisenbergGroup n` is determined by its coordinates `(u, v, t)`. -/
@[ext]
theorem ext {p q : HyperbolicHeisenbergGroup n}
    (hu : p.u = q.u) (hv : p.v = q.v) (ht : p.t = q.t) : p = q :=
  toProd.injective (Prod.ext hu (Prod.ext hv ht))

@[simp] theorem mk_u_v_t (p : HyperbolicHeisenbergGroup n) : mk p.u p.v p.t = p := (rfl)

/-- The global coordinate diffeomorphism of `HyperbolicHeisenbergGroup n` with its model
space. -/
def toProdDiffeomorph (n : ℕ) :
    HyperbolicHeisenbergGroup n ≃ₘ⟮
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ),
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)⟯
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) where
  toEquiv := toProd
  contMDiff_toFun := contMDiff_id
  contMDiff_invFun := contMDiff_id

@[simp] theorem coe_toProdDiffeomorph : ⇑(toProdDiffeomorph n) = toProd := (rfl)

@[simp] theorem coe_toProdDiffeomorph_symm : ⇑(toProdDiffeomorph n).symm = toProd.symm := (rfl)

/-! #### Group and Lie-group structure -/

/-- Multiplication in `HyperbolicHeisenbergGroup n`. -/
instance : Mul (HyperbolicHeisenbergGroup n) :=
  ⟨fun p q ↦ mk (p.u + q.u) (p.v + q.v) (p.t + q.t - (⟪p.u, q.v⟫_ℝ - ⟪p.v, q.u⟫_ℝ))⟩

instance : One (HyperbolicHeisenbergGroup n) := ⟨mk 0 0 0⟩

instance : Inv (HyperbolicHeisenbergGroup n) := ⟨fun p ↦ mk (-p.u) (-p.v) (-p.t)⟩

@[simp] theorem u_mul (p q : HyperbolicHeisenbergGroup n) : (p * q).u = p.u + q.u := (rfl)

@[simp] theorem v_mul (p q : HyperbolicHeisenbergGroup n) : (p * q).v = p.v + q.v := (rfl)

@[simp] theorem t_mul (p q : HyperbolicHeisenbergGroup n) :
    (p * q).t = p.t + q.t - (⟪p.u, q.v⟫_ℝ - ⟪p.v, q.u⟫_ℝ) := (rfl)

@[simp] theorem u_one : (1 : HyperbolicHeisenbergGroup n).u = 0 := (rfl)

@[simp] theorem v_one : (1 : HyperbolicHeisenbergGroup n).v = 0 := (rfl)

@[simp] theorem t_one : (1 : HyperbolicHeisenbergGroup n).t = 0 := (rfl)

@[simp] theorem u_inv (p : HyperbolicHeisenbergGroup n) : p⁻¹.u = -p.u := (rfl)

@[simp] theorem v_inv (p : HyperbolicHeisenbergGroup n) : p⁻¹.v = -p.v := (rfl)

@[simp] theorem t_inv (p : HyperbolicHeisenbergGroup n) : p⁻¹.t = -p.t := (rfl)

/-- `HyperbolicHeisenbergGroup n` is a group. -/
instance instGroup : Group (HyperbolicHeisenbergGroup n) where
  mul_assoc p q r := by
    refine HyperbolicHeisenbergGroup.ext (add_assoc p.u q.u r.u) (add_assoc p.v q.v r.v) ?_
    simp only [t_mul, u_mul, v_mul, inner_add_left, inner_add_right]; ring
  one_mul p := by ext <;> simp
  mul_one p := by ext <;> simp
  inv_mul_cancel p := by
    refine HyperbolicHeisenbergGroup.ext (neg_add_cancel p.u) (neg_add_cancel p.v) ?_
    simp only [t_mul, t_inv, u_inv, v_inv, neg_add_cancel, inner_neg_left,
      real_inner_comm p.v p.u, sub_self, t_one]

/-- `HyperbolicHeisenbergGroup n` is an analytic Lie group. -/
instance instLieGroup :
    LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ω
      (HyperbolicHeisenbergGroup n) where
  contMDiff_inv :=
    (contDiff_fst.neg.prodMk
      ((contDiff_fst.comp contDiff_snd).neg.prodMk
        (contDiff_snd.comp contDiff_snd).neg)).contMDiff
  contMDiff_mul := by
    let E := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ
    have hmul : ContDiff ℝ ω
        (fun p : E × E ↦ (p.1.1 + p.2.1, p.1.2.1 + p.2.2.1,
          p.1.2.2 + p.2.2.2 - (⟪p.1.1, p.2.2.1⟫_ℝ - ⟪p.1.2.1, p.2.1⟫_ℝ))) := by
      refine (contDiff_fst.comp contDiff_fst |>.add (contDiff_fst.comp contDiff_snd)).prodMk ?_
      refine ((contDiff_fst.comp contDiff_snd |>.comp contDiff_fst).add
        (contDiff_fst.comp contDiff_snd |>.comp contDiff_snd)).prodMk ?_
      have h12 : ContDiff ℝ ω (fun p : E × E ↦ ⟪p.1.1, p.2.2.1⟫_ℝ) :=
        ContDiff.inner ℝ (contDiff_fst.comp contDiff_fst)
          ((contDiff_fst.comp contDiff_snd).comp contDiff_snd)
      have h21 : ContDiff ℝ ω (fun p : E × E ↦ ⟪p.1.2.1, p.2.1⟫_ℝ) :=
        ContDiff.inner ℝ ((contDiff_fst.comp contDiff_snd).comp contDiff_fst)
          (contDiff_fst.comp contDiff_snd)
      exact ((contDiff_snd.comp contDiff_snd |>.comp contDiff_fst).add
        (contDiff_snd.comp contDiff_snd |>.comp contDiff_snd)).sub (h12.sub h21)
    exact hmul.contMDiff.comp
      ((contMDiff_fst (I := 𝓘(ℝ, E))).prodMk_space contMDiff_snd)

/-! #### Left-invariant vector fields -/

private def tangentToModel (x : HyperbolicHeisenbergGroup n) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) x ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) where
  toFun v := v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := v
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] private theorem tangentToModel_apply (x : HyperbolicHeisenbergGroup n)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) x) :
    (tangentToModel x v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) = v := rfl

@[simp] private theorem tangentToModel_symm_apply (x : HyperbolicHeisenbergGroup n)
    (v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) :
    ((tangentToModel x).symm v :
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) = v := rfl

private def fstCLM (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n) × ℝ)

private def sndFstCLM (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n) × ℝ))

private def sndSndCLM (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n) × ℝ))

private def leftMulCLM (x : HyperbolicHeisenbergGroup n) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) :=
  (fstCLM n).prod ((sndFstCLM n).prod
    (sndSndCLM n - ((innerSL ℝ x.u).comp (sndFstCLM n) - (innerSL ℝ x.v).comp (fstCLM n))))

private theorem leftMulCLM_apply (x : HyperbolicHeisenbergGroup n)
    (a : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) :
    leftMulCLM x a = (a.1, a.2.1, a.2.2 - (⟪x.u, a.2.1⟫_ℝ - ⟪x.v, a.1⟫_ℝ)) := rfl

private theorem mul_left_eq (x : HyperbolicHeisenbergGroup n) :
    (x * ·) = toProd.symm ∘ (fun r ↦ leftMulCLM x r + toProd x) ∘ toProd := by
  funext y; refine HyperbolicHeisenbergGroup.ext ?_ ?_ ?_
  · simp [leftMulCLM_apply, add_comm]
  · simp [leftMulCLM_apply, add_comm]
  · simp only [t_mul, Function.comp_apply, t_toProd_symm, Prod.snd_add, leftMulCLM_apply,
      snd_snd_toProd, fst_toProd, fst_snd_toProd]; ring

private theorem hasMFDerivAt_mul_left (x y : HyperbolicHeisenbergGroup n) :
    HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
      (x * ·) y (leftMulCLM x) := by
  rw [mul_left_eq]; exact ((leftMulCLM x).hasFDerivAt.add_const (toProd x)).hasMFDerivAt

/-- Explicit formula for the left-invariant vector field generated by `a` at `x`:
`X_a(x) = (a.1, a.2.1, a.2.2 - (⟪x.u, a.2.1⟫_ℝ - ⟪x.v, a.1⟫_ℝ))`. -/
theorem mulInvariantVectorField_apply (x : HyperbolicHeisenbergGroup n)
    (a : GroupLieAlgebra
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
      (HyperbolicHeisenbergGroup n)) :
    mulInvariantVectorField a x =
      (a.1, a.2.1, a.2.2 - (⟪x.u, a.2.1⟫_ℝ - ⟪x.v, a.1⟫_ℝ)) := by
  rw [GroupLieAlgebra.mulInvariantVectorField_apply, (hasMFDerivAt_mul_left x 1).mfderiv]; rfl

/-- Explicit formula for `d(L_{x⁻¹})_x`:
`w ↦ (w.1, w.2.1, w.2.2 + (⟪x.u, w.2.1⟫_ℝ - ⟪x.v, w.1⟫_ℝ))`. -/
theorem mfderiv_inv_mul_apply (x : HyperbolicHeisenbergGroup n)
    (w : TangentSpace
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) x) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) (x⁻¹ * ·) x w =
      (w.1, w.2.1, w.2.2 + (⟪x.u, w.2.1⟫_ℝ - ⟪x.v, w.1⟫_ℝ)) := by
  rw [(hasMFDerivAt_mul_left x⁻¹ x).mfderiv]
  let w₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ := w
  refine (leftMulCLM_apply x⁻¹ w₀).trans (Prod.ext rfl (Prod.ext rfl ?_))
  simp only [u_inv, v_inv, inner_neg_left, w₀]; ring

end Manifold

/-! #### Canonical contact one-form, Reeb field, and contact distribution -/

section ContactForm

variable (n : ℕ)

private def contactFormFun
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ℝ (0 : Fin 1)
    (-sndSndCLM n - ((innerSL ℝ x.1).comp (sndFstCLM n) - (innerSL ℝ x.2.1).comp (fstCLM n)))

private theorem contactFormFun_apply
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
    (w : Fin 1 → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) :
    contactFormFun n x w = -(w 0).2.2 - (⟪x.1, (w 0).2.1⟫_ℝ - ⟪x.2.1, (w 0).1⟫_ℝ) := rfl

private theorem contDiff_contactFormFun : ContDiff ℝ ∞ (contactFormFun n) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) (F := ℝ)
    (0 : Fin 1)).contDiff.comp <| contDiff_const.sub <|
      (((innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp
        contDiff_fst).clm_comp contDiff_const).sub
      (((innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp
        (contDiff_fst.comp contDiff_snd)).clm_comp contDiff_const)

private def contactFormModel :
    SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ℝ 1 :=
  ⟨contactFormFun n,
    (isSmoothForm_modelSpace_iff.mpr (contDiff_contactFormFun n)).mem_smoothBundleForms⟩

private theorem hasFDerivAt_contactFormFun_apply
    (w : Fin 1 → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) :
    HasFDerivAt (fun y ↦ contactFormFun n y w)
      (-((innerSL ℝ (w 0).2.1).comp (fstCLM n) - (innerSL ℝ (w 0).1).comp (sndFstCLM n))) x := by
  have h : (fun y ↦ contactFormFun n y w) = fun y ↦ -(w 0).2.2 -
      ((innerSL ℝ (w 0).2.1).comp (fstCLM n) - (innerSL ℝ (w 0).1).comp (sndFstCLM n)) y := by
    funext y
    simp only [contactFormFun_apply, sub_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    change -(w 0).2.2 - (⟪y.1, (w 0).2.1⟫_ℝ - ⟪y.2.1, (w 0).1⟫_ℝ) =
      -(w 0).2.2 - (⟪(w 0).2.1, y.1⟫_ℝ - ⟪(w 0).1, y.2.1⟫_ℝ)
    rw [real_inner_comm y.1, real_inner_comm y.2.1]
  rw [h]
  exact ((hasFDerivAt_const _ x).sub (ContinuousLinearMap.hasFDerivAt _)).congr_fderiv (zero_sub _)

private theorem extDeriv_contactFormFun_apply
    (x a b : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) :
    extDeriv (contactFormFun n) x ![a, b] = -2 * (⟪a.1, b.2.1⟫_ℝ - ⟪a.2.1, b.1⟫_ℝ) := by
  have hsa : Fin.succAbove (1 : Fin 2) 0 = 0 := rfl
  rw [extDeriv_apply ((contDiff_contactFormFun n).differentiable (by simp) x), Fin.sum_univ_two,
    (hasFDerivAt_contactFormFun_apply n _ x).fderiv,
    (hasFDerivAt_contactFormFun_apply n _ x).fderiv]
  simp only [Fin.isValue, Fin.val_zero, pow_zero, one_smul, neg_apply, sub_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, Fin.removeNth, Fin.succAbove_zero, hsa,
    Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_one, pow_one, neg_smul,
    fstCLM, sndFstCLM, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  rw [real_inner_comm b.2.1 a.1, real_inner_comm b.1 a.2.1]; ring

private theorem extDeriv_contactFormModel_apply
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
    (a b : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) x) :
    mextDeriv (contactFormModel n).val x ![a, b] = -2 * (⟪a.1, b.2.1⟫_ℝ - ⟪a.2.1, b.1⟫_ℝ) :=
  (congrArg (fun A ↦ A ![a, b]) (mextDeriv_eq_extDeriv (contactFormModel n).val x)).trans
    (extDeriv_contactFormFun_apply n x a b)

/-- The canonical left-invariant contact one-form `-dt - (⟪u, dv⟫_ℝ - ⟪v, du⟫_ℝ)` on
`HyperbolicHeisenbergGroup n`. -/
def contactForm (n : ℕ) :
    SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
      (HyperbolicHeisenbergGroup n) ℝ 1 :=
  SmoothForm.mpullback (toProdDiffeomorph n) (toProdDiffeomorph n).contMDiff (contactFormModel n)

private theorem mfderiv_toProdDiffeomorph (x : HyperbolicHeisenbergGroup n) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
      (toProdDiffeomorph n) x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) :=
  (hasMFDerivAt_id (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ))
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)).mfderiv

/-- Evaluation formula for `contactForm n`: at `x = (u, v, t)`, it maps `(du, dv, dt)` to
`-dt - (⟪u, dv⟫_ℝ - ⟪v, du⟫_ℝ)`. -/
@[simp]
theorem contactForm_apply (x : HyperbolicHeisenbergGroup n)
    (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) x) :
    (contactForm n).val x ![w] = -w.2.2 - (⟪x.u, w.2.1⟫_ℝ - ⟪x.v, w.1⟫_ℝ) := by
  rw [contactForm, SmoothForm.coe_mpullback, mpullback_apply, mfderiv_toProdDiffeomorph]; rfl

/-- Evaluating `contactForm n` on a left-invariant vector field `mulInvariantVectorField a` yields
the constant `-a.2.2`. -/
theorem contactForm_mulInvariantVectorField (x : HyperbolicHeisenbergGroup n)
    (a : GroupLieAlgebra
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
      (HyperbolicHeisenbergGroup n)) :
    (contactForm n).val x ![mulInvariantVectorField a x] = -a.2.2 := by
  rw [contactForm_apply, mulInvariantVectorField_apply]; dsimp only; ring

/-- The contact one-form `contactForm n` is left-invariant. -/
theorem mpullback_mul_left_contactForm (g : HyperbolicHeisenbergGroup n) :
    SmoothForm.mpullback (fun y : HyperbolicHeisenbergGroup n ↦ g * y)
      (contMDiff_const.mul contMDiff_id) (contactForm n) = contactForm n := by
  ext x w
  have hw : w = ![w 0] := by ext i; fin_cases i; rfl
  rw [SmoothForm.coe_mpullback, mpullback_apply]
  let lw : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) (g * x) :=
    (tangentToModel (g * x)).symm (leftMulCLM g (tangentToModel x (w 0)))
  have harg : (fun i : Fin 1 ↦ mfderiv
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
      (fun y ↦ g * y) x (w i)) = ![lw] := by
    ext i; fin_cases i
    exact congrArg (fun L ↦ L (w 0)) (hasMFDerivAt_mul_left g x).mfderiv
  rw [harg, contactForm_apply, hw, contactForm_apply]
  let w₀ := tangentToModel x (w 0)
  change -(leftMulCLM g w₀).2.2 -
      (⟪(g * x).u, (leftMulCLM g w₀).2.1⟫_ℝ - ⟪(g * x).v, (leftMulCLM g w₀).1⟫_ℝ) = _
  rw [leftMulCLM_apply]
  simp only [u_mul, v_mul, inner_add_left, w₀, tangentToModel_apply]; ring

/-- Exterior derivative of `contactForm n`:
`dα(a, b) = -2 * (⟪a.1, b.2.1⟫_ℝ - ⟪a.2.1, b.1⟫_ℝ)`. -/
theorem mextDeriv_contactForm_apply (x : HyperbolicHeisenbergGroup n)
    (a b : TangentSpace
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) x) :
    mextDeriv (contactForm n).val x ![a, b] = -2 * (⟪a.1, b.2.1⟫_ℝ - ⟪a.2.1, b.1⟫_ℝ) := by
  let la : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
      ((toProdDiffeomorph n) x) :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((toProdDiffeomorph n) x)).symm (tangentToModel x a)
  let lb : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
      ((toProdDiffeomorph n) x) :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((toProdDiffeomorph n) x)).symm (tangentToModel x b)
  have harg : (fun i : Fin 2 ↦ mfderiv
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
      (toProdDiffeomorph n) x (![a, b] i)) = ![la, lb] := by
    funext i; fin_cases i <;> dsimp
    · exact (congrArg (fun L ↦ L a) (mfderiv_toProdDiffeomorph (n := n) x)).trans rfl
    · exact (congrArg (fun L ↦ L b) (mfderiv_toProdDiffeomorph (n := n) x)).trans rfl
  rw [contactForm, ← mextDerivₗ_apply, SmoothForm.mextDerivₗ_mpullback,
    SmoothForm.coe_mpullback, mpullback_apply, mextDerivₗ_apply, harg]
  exact (extDeriv_contactFormModel_apply n ((toProdDiffeomorph n) x) la lb).trans (by
    dsimp only [la, lb]; rfl)

/-- `contactForm n` is a contact form for every dimension `n : ℕ`. -/
theorem isContactForm_contactForm : (contactForm n).IsContactForm := by
  refine SmoothForm.isContactForm_iff.2 fun x ↦ ⟨?_, fun v hv hvw ↦ ?_⟩
  · obtain ⟨e, he⟩ : ∃ e : TangentSpace
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) x, e = (0, 0, -1) :=
      ⟨_, rfl⟩
    exact ⟨e, by rw [contactForm_apply, he]; simp⟩
  obtain ⟨e₁, he₁⟩ : ∃ e : TangentSpace
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) x,
      e = (0, (tangentToModel x v).1, -⟪x.u, (tangentToModel x v).1⟫_ℝ) := ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ e : TangentSpace
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) x,
      e = ((tangentToModel x v).2.1, 0, ⟪x.v, (tangentToModel x v).2.1⟫_ℝ) := ⟨_, rfl⟩
  have h₁ := hvw e₁ (by rw [contactForm_apply, he₁]; simp)
  have h₂ := hvw e₂ (by rw [contactForm_apply, he₂]; simp)
  rw [mextDeriv_contactForm_apply, he₁] at h₁
  rw [mextDeriv_contactForm_apply, he₂] at h₂
  simp only [inner_zero_right, sub_zero, zero_sub, mul_neg, neg_eq_zero, mul_eq_zero,
    OfNat.ofNat_ne_zero, false_or, inner_self_eq_zero, tangentToModel_apply] at h₁ h₂
  rw [contactForm_apply, h₁, h₂] at hv
  simp only [inner_zero_right, sub_self, sub_zero, neg_eq_zero] at hv
  exact (tangentToModel x).injective (Prod.ext h₁ (Prod.ext h₂ hv))

/-- The Reeb vector field of `contactForm n` is the constant vector `(0, 0, -1)`. -/
theorem reebVectorField_contactForm (x : HyperbolicHeisenbergGroup n) :
    (contactForm n).reebVectorField x =
      ((0, 0, -1) : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) := by
  symm
  obtain ⟨e, he⟩ : ∃ e : TangentSpace
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) x, e = (0, 0, -1) :=
    ⟨_, rfl⟩
  rw [← he]
  refine (isContactForm_contactForm n).eq_reebVectorField_iff.2 ⟨?_, fun w ↦ ?_⟩
  · rw [contactForm_apply, he]; simp
  · rw [mextDeriv_contactForm_apply, he]; simp

/-- The Reeb vector field of `contactForm n` is the left-invariant vector field `(0, 0, -1)`. -/
theorem reebVectorField_contactForm_eq_mulInvariantVectorField
    (x : HyperbolicHeisenbergGroup n) :
    (contactForm n).reebVectorField x =
      mulInvariantVectorField
        ((0, 0, -1) : GroupLieAlgebra
          𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
          (HyperbolicHeisenbergGroup n)) x := by
  obtain ⟨a, ha⟩ : ∃ a : GroupLieAlgebra
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
      (HyperbolicHeisenbergGroup n), a = (0, 0, -1) := ⟨_, rfl⟩
  rw [← ha, mulInvariantVectorField_apply, reebVectorField_contactForm, ha]
  apply (tangentToModel x).injective; simp

/-- The kernel distribution of `contactForm n` is a `C^m` contact distribution. -/
theorem isContactDistribution_kerDistribution {m : ℕ∞ω} [ENat.LEInfty m] :
    IsContactDistribution 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) m
      (contactForm n).kerDistribution :=
  (isContactForm_contactForm n).isContactDistribution_kerDistribution

/-- For `0 < n`, the contact distribution `ker (contactForm n)` is not involutive. -/
theorem not_isInvolutiveDistribution_kerDistribution (hn : 0 < n) :
    ¬IsInvolutiveDistribution
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
      (contactForm n).kerDistribution := by
  have hdim : 1 < Module.finrank ℝ
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) := by
    rw [Module.finrank_prod, Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
    omega
  exact (isContactDistribution_kerDistribution n (m := ∞)).not_isInvolutiveDistribution hdim

/-- At `n = 0`, `ker (contactForm 0)` is the trivial zero distribution and hence involutive. -/
theorem isInvolutiveDistribution_kerDistribution_zero :
    IsInvolutiveDistribution
      𝓘(ℝ, EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 0) × ℝ)
      (contactForm 0).kerDistribution := by
  have hbot : ∀ x : HyperbolicHeisenbergGroup 0,
      ∀ v ∈ (contactForm 0).kerDistribution x, v = 0 := by
    intro x v hv
    rw [SmoothForm.mem_kerDistribution, contactForm_apply] at hv
    have hv1 : (tangentToModel x v).1 = 0 := Subsingleton.elim _ _
    have hv2 : (tangentToModel x v).2.1 = 0 := Subsingleton.elim _ _
    rw [tangentToModel_apply] at hv1 hv2
    rw [hv1, hv2] at hv
    simp only [inner_zero_right, sub_self, sub_zero, neg_eq_zero] at hv
    exact (tangentToModel x).injective (Prod.ext hv1 (Prod.ext hv2 hv))
  rw [isInvolutiveDistribution_iff]
  intro U _ V W _ _ hV hW x hx
  rw [mlieBracket_eq_zero_of_eq_zero (hbot x _ (hV x hx)) (hbot x _ (hW x hx))]
  exact Submodule.zero_mem _

end ContactForm

/-! #### Canonical Paracontact Structure and Left-Invariant Pseudo-Riemannian Metric -/

section ParacontactAndMetric

private def paracontactPhiModel (n : ℕ) (x : HyperbolicHeisenbergGroup n) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) where
  toFun w := (w.2.1, w.1, -(⟪x.u, w.1⟫_ℝ - ⟪x.v, w.2.1⟫_ℝ))
  map_add' a b := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [Prod.snd_add, Prod.fst_add, inner_add_right]; ring
  map_smul' c a := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, inner_smul_right, RingHom.id_apply]; ring

/-- The canonical almost paracontact structure on `T_x (HyperbolicHeisenbergGroup n)` with
`ξ = (0, 0, -1)`, `η = (contactForm n)_x`, and
`φ (du, dv, dt) = (dv, du, -(⟪x.u, du⟫_ℝ - ⟪x.v, dv⟫_ℝ))`. -/
def paracontactStructureAt (n : ℕ) (x : HyperbolicHeisenbergGroup n) :
    ParacontactStructure
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) x) where
  φ := (tangentToModel x).symm.toLinearMap.comp
    ((paracontactPhiModel n x).comp (tangentToModel x).toLinearMap)
  ξ := (tangentToModel x).symm (0, 0, -1)
  η := (SmoothForm.degreeOneEquiv (contactForm n) x :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) x →ₗ[ℝ] ℝ)
  η_ξ := by
    rw [SmoothForm.degreeOneEquiv_coe_apply, contactForm_apply]
    simp
  φ_apply_φ w := by
    let w₀ := tangentToModel x w
    apply (tangentToModel x).injective
    rw [map_sub, map_smul, LinearEquiv.apply_symm_apply]
    change paracontactPhiModel n x (paracontactPhiModel n x w₀) =
      w₀ - (SmoothForm.degreeOneEquiv (contactForm n) x :
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) x →ₗ[ℝ] ℝ) w •
        ((0, 0, -1) : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
    rw [SmoothForm.degreeOneEquiv_coe_apply, contactForm_apply]
    refine Prod.ext (by simp [paracontactPhiModel]) (Prod.ext (by simp [paracontactPhiModel]) ?_)
    change -(⟪x.u, w₀.2.1⟫_ℝ - ⟪x.v, w₀.1⟫_ℝ) =
      w₀.2.2 - (-w₀.2.2 - (⟪x.u, w₀.2.1⟫_ℝ - ⟪x.v, w₀.1⟫_ℝ)) * (-1)
    ring

@[simp]
theorem paracontactStructureAt_φ_apply (n : ℕ) (x : HyperbolicHeisenbergGroup n)
    (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) x) :
    (paracontactStructureAt n x).φ w = (w.2.1, w.1, -(⟪x.u, w.1⟫_ℝ - ⟪x.v, w.2.1⟫_ℝ)) := (rfl)

@[simp]
theorem paracontactStructureAt_ξ (n : ℕ) (x : HyperbolicHeisenbergGroup n) :
    (paracontactStructureAt n x).ξ =
      ((0, 0, -1) : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) := (rfl)

@[simp]
theorem paracontactStructureAt_η_apply (n : ℕ) (x : HyperbolicHeisenbergGroup n)
    (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) x) :
    (paracontactStructureAt n x).η w = -w.2.2 - (⟪x.u, w.2.1⟫_ℝ - ⟪x.v, w.1⟫_ℝ) := by
  change (SmoothForm.degreeOneEquiv (contactForm n) x :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) x →ₗ[ℝ] ℝ) w = _
  rw [SmoothForm.degreeOneEquiv_coe_apply, contactForm_apply]

/-- The canonical paracontact structure `paracontactStructureAt n x` is compatible with
`(d α)_x`. -/
theorem compatible_paracontactStructureAt (n : ℕ) (x : HyperbolicHeisenbergGroup n) :
    (paracontactStructureAt n x).Compatible
      ((mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) 1
        (contactForm n)).bilinFormAt x) := by
  refine ⟨fun v ↦ ?_, fun v w ↦ ?_, ?_⟩
  · obtain ⟨e, he⟩ : ∃ e : TangentSpace
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) x, e = (0, 0, -1) :=
      ⟨_, rfl⟩
    rw [show (paracontactStructureAt n x).ξ = e from (paracontactStructureAt_ξ n x).trans he.symm,
      ← SmoothForm.mextDeriv_eq_bilinFormAt, mextDeriv_contactForm_apply, he]
    simp
  · obtain ⟨φv, hφv⟩ : ∃ u : TangentSpace
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) x,
        u = (paracontactStructureAt n x).φ v := ⟨_, rfl⟩
    obtain ⟨φw, hφw⟩ : ∃ u : TangentSpace
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) x,
        u = (paracontactStructureAt n x).φ w := ⟨_, rfl⟩
    rw [← hφv, ← hφw, ← SmoothForm.mextDeriv_eq_bilinFormAt, ← SmoothForm.mextDeriv_eq_bilinFormAt,
      mextDeriv_contactForm_apply, mextDeriv_contactForm_apply, hφv, hφw,
      paracontactStructureAt_φ_apply, paracontactStructureAt_φ_apply]
    let v₀ := tangentToModel x v
    let w₀ := tangentToModel x w
    have h1 : ⟪v₀.2.1, w₀.1⟫_ℝ = ⟪w₀.1, v₀.2.1⟫_ℝ := real_inner_comm _ _
    have h2 : ⟪v₀.1, w₀.2.1⟫_ℝ = ⟪w₀.2.1, v₀.1⟫_ℝ := real_inner_comm _ _
    change -2 * (⟪v₀.2.1, w₀.1⟫_ℝ - ⟪v₀.1, w₀.2.1⟫_ℝ) =
      -(-2 * (⟪v₀.1, w₀.2.1⟫_ℝ - ⟪v₀.2.1, w₀.1⟫_ℝ))
    linarith
  · exact (SmoothForm.isContactForm_def.1 (isContactForm_contactForm n) x).nondegenerate_restrict

private def innerBilinCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ where
  toFun := (innerSL ℝ (E := EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  map_add' x y := map_add (innerSL ℝ) x y
  map_smul' c x := by simp [RingHom.id_apply]
  cont := (innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).continuous

private theorem innerBilinCLM_apply (n : ℕ) (a b : EuclideanSpace ℝ (Fin n)) :
    innerBilinCLM n a b = ⟪a, b⟫_ℝ := rfl

private def hyperbolicMetricAtOne (n : ℕ) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
        (1 : HyperbolicHeisenbergGroup n) →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
        (1 : HyperbolicHeisenbergGroup n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ (fstCLM n)).comp ((innerBilinCLM n).comp (fstCLM n)) -
    (ContinuousLinearMap.precomp ℝ (sndFstCLM n)).comp ((innerBilinCLM n).comp (sndFstCLM n)) -
    (ContinuousLinearMap.precomp ℝ (sndSndCLM n)).comp
      ((ContinuousLinearMap.mul ℝ ℝ).comp (sndSndCLM n))

private theorem hyperbolicMetricAtOne_apply (n : ℕ)
    (a c : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) :
    hyperbolicMetricAtOne n a c = ⟪a.1, c.1⟫_ℝ - ⟪a.2.1, c.2.1⟫_ℝ - a.2.2 * c.2.2 := rfl

private theorem hyperbolicMetricAtOne_symm (n : ℕ) :
    (hyperbolicMetricAtOne n).toBilinForm.IsSymm := by
  refine ⟨fun a c ↦ ?_⟩
  let a₀ := tangentToModel (1 : HyperbolicHeisenbergGroup n) a
  let c₀ := tangentToModel (1 : HyperbolicHeisenbergGroup n) c
  refine (hyperbolicMetricAtOne_apply n a₀ c₀).trans ?_
  refine Eq.trans ?_ (hyperbolicMetricAtOne_apply n c₀ a₀).symm
  rw [real_inner_comm a₀.1 c₀.1, real_inner_comm a₀.2.1 c₀.2.1, mul_comm a₀.2.2 c₀.2.2]

private theorem hyperbolicMetricAtOne_nondegenerate (n : ℕ) :
    (hyperbolicMetricAtOne n).toBilinForm.Nondegenerate := by
  refine ((hyperbolicMetricAtOne_symm n).isRefl.nondegenerate_iff_separatingLeft).mpr ?_
  intro a ha
  let a₀ := tangentToModel (1 : HyperbolicHeisenbergGroup n) a
  have h0 : hyperbolicMetricAtOne n a₀ (a₀.1, -a₀.2.1, -a₀.2.2) = 0 :=
    ha ((tangentToModel (1 : HyperbolicHeisenbergGroup n)).symm (a₀.1, -a₀.2.1, -a₀.2.2))
  rw [hyperbolicMetricAtOne_apply] at h0
  simp only [inner_neg_right, sub_neg_eq_add, mul_neg, real_inner_self_eq_norm_sq] at h0
  have hn := sq_nonneg ‖a₀.1‖
  have hm := sq_nonneg ‖a₀.2.1‖
  have hk := sq_nonneg a₀.2.2
  have h1 : ‖a₀.1‖ ^ 2 = 0 := by nlinarith
  have h2 : ‖a₀.2.1‖ ^ 2 = 0 := by nlinarith
  have h3 : a₀.2.2 * a₀.2.2 = 0 := by nlinarith
  exact (tangentToModel (1 : HyperbolicHeisenbergGroup n)).injective <|
    Prod.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp h1))
      (Prod.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp h2)) (mul_self_eq_zero.mp h3))

private theorem hyperbolicMetric_symm (n : ℕ) (x : HyperbolicHeisenbergGroup n) :
    (TauCeti.leftInvariantBilinearForm (hyperbolicMetricAtOne n) x).toBilinForm.IsSymm := by
  refine ⟨fun v w ↦ ?_⟩
  change TauCeti.leftInvariantBilinearForm (hyperbolicMetricAtOne n) x v w =
    TauCeti.leftInvariantBilinearForm (hyperbolicMetricAtOne n) x w v
  rw [leftInvariantBilinearForm_apply, leftInvariantBilinearForm_apply]
  exact (hyperbolicMetricAtOne_symm n).eq _ _

private theorem hyperbolicMetric_nondegenerate (n : ℕ) (x : HyperbolicHeisenbergGroup n) :
    (TauCeti.leftInvariantBilinearForm (hyperbolicMetricAtOne n) x).toBilinForm.Nondegenerate := by
  refine ((hyperbolicMetric_symm n x).isRefl.nondegenerate_iff_separatingLeft).mpr fun v hv ↦ ?_
  have hinv : ∀ c : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
      (1 : HyperbolicHeisenbergGroup n),
      (hyperbolicMetricAtOne n).toBilinForm
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
          𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) (x⁻¹ * ·) x v) c = 0 := by
    intro c
    let c₀ := tangentToModel (1 : HyperbolicHeisenbergGroup n) c
    let w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) x :=
      (tangentToModel x).symm (c₀.1, c₀.2.1, c₀.2.2 - (⟪x.u, c₀.2.1⟫_ℝ - ⟪x.v, c₀.1⟫_ℝ))
    have hw : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) (x⁻¹ * ·) x w = c := by
      rw [mfderiv_inv_mul_apply]
      apply (tangentToModel (1 : HyperbolicHeisenbergGroup n)).injective
      refine Prod.ext rfl (Prod.ext rfl ?_)
      change (c₀.2.2 - (⟪x.u, c₀.2.1⟫_ℝ - ⟪x.v, c₀.1⟫_ℝ)) + (⟪x.u, c₀.2.1⟫_ℝ - ⟪x.v, c₀.1⟫_ℝ) =
        c₀.2.2
      ring
    have hvw := hv w
    rw [ContinuousLinearMap.toBilinForm_apply, leftInvariantBilinearForm_apply, hw] at hvw
    exact hvw
  exact mfderiv_inv_mul_injective x
    (((hyperbolicMetricAtOne_nondegenerate n).1 _ hinv).trans (map_zero _).symm)

/-- The canonical left-invariant smooth nondegenerate pseudo-Riemannian metric on
`HyperbolicHeisenbergGroup n`, extending `⟪a₁, a₂⟫_ℝ - ⟪b₁, b₂⟫_ℝ - c₁ * c₂` from `T₁G`. -/
def hyperbolicMetric (n : ℕ) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ))
      (M := HyperbolicHeisenbergGroup n) where
  toContMDiffSection :=
    ⟨TauCeti.leftInvariantBilinearForm (hyperbolicMetricAtOne n),
      TauCeti.contMDiff_leftInvariantBilinearForm (m := ∞) (n := ω) (by simp) _⟩
  symm := hyperbolicMetric_symm n
  nondegenerate := hyperbolicMetric_nondegenerate n

/-- Explicit coordinate formula for `hyperbolicMetric n`. -/
@[simp]
theorem hyperbolicMetric_apply (n : ℕ) (x : HyperbolicHeisenbergGroup n)
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) x) :
    hyperbolicMetric n x v w =
      ⟪v.1, w.1⟫_ℝ - ⟪v.2.1, w.2.1⟫_ℝ -
        (v.2.2 + (⟪x.u, v.2.1⟫_ℝ - ⟪x.v, v.1⟫_ℝ)) *
          (w.2.2 + (⟪x.u, w.2.1⟫_ℝ - ⟪x.v, w.1⟫_ℝ)) := by
  have hL : hyperbolicMetric n x v w =
      TauCeti.leftInvariantBilinearForm (hyperbolicMetricAtOne n) x v w := rfl
  rw [hL, leftInvariantBilinearForm_apply, mfderiv_inv_mul_apply, mfderiv_inv_mul_apply]
  exact hyperbolicMetricAtOne_apply n _ _

/-- On left-invariant vector fields, `hyperbolicMetric n` is constant. -/
theorem hyperbolicMetric_mulInvariantVectorField (n : ℕ) (x : HyperbolicHeisenbergGroup n)
    (a c : GroupLieAlgebra
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
      (HyperbolicHeisenbergGroup n)) :
    hyperbolicMetric n x (mulInvariantVectorField a x) (mulInvariantVectorField c x) =
      ⟪a.1, c.1⟫_ℝ - ⟪a.2.1, c.2.1⟫_ℝ - a.2.2 * c.2.2 := by
  rw [hyperbolicMetric_apply, mulInvariantVectorField_apply, mulInvariantVectorField_apply]
  dsimp only; ring_nf

/-- `hyperbolicMetric n` coincides fiberwise with the paracontact associated metric for `σ = -1`. -/
theorem hyperbolicMetric_eq_associatedMetric (n : ℕ) (x : HyperbolicHeisenbergGroup n) :
    (hyperbolicMetric n x).toBilinForm =
      (paracontactStructureAt n x).associatedMetric
        ((mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) 1
          (contactForm n)).bilinFormAt x) (-1) := by
  ext v w
  rw [ContinuousLinearMap.toBilinForm_apply, hyperbolicMetric_apply,
    ParacontactStructure.associatedMetric_apply, ← SmoothForm.mextDeriv_eq_bilinFormAt]
  obtain ⟨φv, hφv⟩ : ∃ u : TangentSpace
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) x,
      u = (paracontactStructureAt n x).φ v := ⟨_, rfl⟩
  rw [← hφv, mextDeriv_contactForm_apply, hφv, paracontactStructureAt_φ_apply,
    paracontactStructureAt_η_apply, paracontactStructureAt_η_apply]
  dsimp only; ring

/-- The exterior derivative of `contactForm n` satisfies `dα(v, w) = 2 * g(φ v, w)`. -/
theorem mextDeriv_contactForm_eq_two_mul_hyperbolicMetric (n : ℕ)
    (x : HyperbolicHeisenbergGroup n)
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) x) :
    mextDeriv (contactForm n).val x ![v, w] =
      2 * hyperbolicMetric n x ((paracontactStructureAt n x).φ v) w := by
  have h := (compatible_paracontactStructureAt n x).two_mul_associatedMetric_φ_left (-1) v w
  rw [← hyperbolicMetric_eq_associatedMetric n x, ContinuousLinearMap.toBilinForm_apply,
    ← SmoothForm.mextDeriv_eq_bilinFormAt] at h
  exact h.symm

/-- Paracontact metric anti-unitarity: `g(φ v, φ w) = -g(v, w) - α(v) * α(w)`. -/
theorem hyperbolicMetric_φ_φ (n : ℕ) (x : HyperbolicHeisenbergGroup n)
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) x) :
    hyperbolicMetric n x ((paracontactStructureAt n x).φ v) ((paracontactStructureAt n x).φ w) =
      -hyperbolicMetric n x v w - (contactForm n).val x ![v] * (contactForm n).val x ![w] := by
  have h := (compatible_paracontactStructureAt n x).associatedMetric_φ_φ (-1) v w
  rw [← hyperbolicMetric_eq_associatedMetric n x, ContinuousLinearMap.toBilinForm_apply,
    ContinuousLinearMap.toBilinForm_apply, paracontactStructureAt_η_apply,
    paracontactStructureAt_η_apply] at h
  rw [h, contactForm_apply, contactForm_apply]; ring

/-- At every point `x` of `HyperbolicHeisenbergGroup n`, `hyperbolicMetric n` has signature
`(n, n + 1)`. -/
theorem hyperbolicMetric_signature (n : ℕ) (x : HyperbolicHeisenbergGroup n) :
    (hyperbolicMetric n).signature x = (n, n + 1) := by
  rw [(hyperbolicMetric n).signature_eq x 1]
  set Q_E : QuadraticForm ℝ (EuclideanSpace ℝ (Fin n)) :=
    (innerBilinCLM n).toBilinForm.toQuadraticMap
  set Q_R : QuadraticForm ℝ ℝ := (ContinuousLinearMap.mul ℝ ℝ).toBilinForm.toQuadraticMap
  have hQ_E_neg : sigNeg Q_E = 0 :=
    (QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero Q_E).mp fun a ↦ by
      change 0 ≤ innerBilinCLM n a a; rw [innerBilinCLM_apply]; exact real_inner_self_nonneg
  have hQ_E_posdef : Q_E.PosDef := fun a ha ↦ by
    change 0 < innerBilinCLM n a a; rw [innerBilinCLM_apply]; exact real_inner_self_pos.mpr ha
  have hQ_E_pos : sigPos Q_E = n := by
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q_E
      hQ_E_posdef.anisotropic.nondegenerate
    rw [hQ_E_neg, add_zero, finrank_euclideanSpace_fin] at hsum; exact hsum
  have hQ_R_neg : sigNeg Q_R = 0 :=
    (QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero Q_R).mp fun c ↦ mul_self_nonneg c
  have hQ_R_posdef : Q_R.PosDef := fun c hc ↦ mul_self_pos.mpr hc
  have hQ_R_pos : sigPos Q_R = 1 := by
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q_R
      hQ_R_posdef.anisotropic.nondegenerate
    rw [hQ_R_neg, add_zero, Module.finrank_self] at hsum; exact hsum
  let iso : QuadraticMap.IsometryEquiv (Q_E.prod ((-Q_E).prod (-Q_R)))
      ((hyperbolicMetric n (1 : HyperbolicHeisenbergGroup n)).toBilinForm.toQuadraticMap) :=
    { toLinearEquiv := (tangentToModel (1 : HyperbolicHeisenbergGroup n)).symm
      map_app' := fun v ↦ by
        change hyperbolicMetric n 1 ((tangentToModel (1 : HyperbolicHeisenbergGroup n)).symm v)
            ((tangentToModel (1 : HyperbolicHeisenbergGroup n)).symm v) =
          Q_E v.1 + (-(Q_E v.2.1) + -(Q_R v.2.2))
        rw [hyperbolicMetric_apply]
        simp only [u_one, v_one, inner_zero_left, sub_self, add_zero]
        change ⟪v.1, v.1⟫_ℝ - ⟪v.2.1, v.2.1⟫_ℝ - v.2.2 * v.2.2 =
          innerBilinCLM n v.1 v.1 + (-(innerBilinCLM n v.2.1 v.2.1) + -(v.2.2 * v.2.2))
        rw [innerBilinCLM_apply, innerBilinCLM_apply]; ring }
  have hequiv : QuadraticMap.Equivalent (Q_E.prod ((-Q_E).prod (-Q_R)))
      ((hyperbolicMetric n (1 : HyperbolicHeisenbergGroup n)).toBilinForm.toQuadraticMap) := ⟨iso⟩
  refine Prod.ext ?_ ?_
  · rw [Manifold.ContMDiffNondegenerateMetric.signature_fst, ← hequiv.sigPos_eq,
      QuadraticForm.sigPos_prod, QuadraticForm.sigPos_prod, sigPos_neg, sigPos_neg,
      hQ_E_pos, hQ_E_neg, hQ_R_neg]
    simp
  · rw [Manifold.ContMDiffNondegenerateMetric.signature_snd, ← hequiv.sigNeg_eq,
      QuadraticForm.sigNeg_prod, QuadraticForm.sigNeg_prod, sigNeg_neg, sigNeg_neg,
      hQ_E_neg, hQ_E_pos, hQ_R_pos]
    omega

/-- For `n = 1` (`dim = 3`), `hyperbolicMetric 1` is Lorentzian of signature `(1, 2)` at every
point. -/
theorem hyperbolicMetric_signature_one (x : HyperbolicHeisenbergGroup 1) :
    (hyperbolicMetric 1).signature x = (1, 2) := hyperbolicMetric_signature 1 x

end ParacontactAndMetric

/-! #### Nontrivial `n = 1` Witnesses -/

section Witnesses

private def trivialPhiModelOne :
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ) where
  toFun w := (w.1, w.2.1, 0)
  map_add' _ _ := Prod.ext rfl (Prod.ext rfl (add_zero 0).symm)
  map_smul' c _ := Prod.ext rfl (Prod.ext rfl (smul_zero c).symm)

private def trivialParacontactAtOne :
    ParacontactStructure
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ)
        (1 : HyperbolicHeisenbergGroup 1)) where
  φ := (tangentToModel (1 : HyperbolicHeisenbergGroup 1)).symm.toLinearMap.comp
    (trivialPhiModelOne.comp (tangentToModel (1 : HyperbolicHeisenbergGroup 1)).toLinearMap)
  ξ := ((0, 0, -1) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ)
  η := (paracontactStructureAt 1 1).η
  η_ξ := by
    obtain ⟨e, he⟩ : ∃ e : TangentSpace
        𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ)
        (1 : HyperbolicHeisenbergGroup 1), e = (0, 0, -1) := ⟨_, rfl⟩
    rw [← he, paracontactStructureAt_η_apply, he]; simp
  φ_apply_φ w := by
    let w₀ := tangentToModel (1 : HyperbolicHeisenbergGroup 1) w
    obtain ⟨ξ₀, hξ₀⟩ : ∃ e : TangentSpace
        𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ)
        (1 : HyperbolicHeisenbergGroup 1), e = (0, 0, -1) := ⟨_, rfl⟩
    rw [← hξ₀]
    apply (tangentToModel (1 : HyperbolicHeisenbergGroup 1)).injective
    rw [map_sub, map_smul, hξ₀]
    change trivialPhiModelOne (trivialPhiModelOne w₀) =
      w₀ - (paracontactStructureAt 1 1).η w •
        ((0, 0, -1) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ)
    rw [paracontactStructureAt_η_apply]
    refine Prod.ext (by simp [trivialPhiModelOne]) (Prod.ext (by simp [trivialPhiModelOne]) ?_)
    simp only [u_one, v_one, inner_zero_left, sub_self, sub_zero, Prod.smul_mk, smul_eq_mul,
      Prod.snd_sub, trivialPhiModelOne, LinearMap.coe_mk, AddHom.coe_mk]
    change (0 : ℝ) = w₀.2.2 - -w₀.2.2 * (-1)
    ring

private theorem single_zero_one_ne_zero : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ≠ 0 := by
  intro h
  have hn : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by simp
  rw [h, norm_zero] at hn; exact zero_ne_one hn

private theorem tangent_fst_single_ne_zero (b : EuclideanSpace ℝ (Fin 1)) (c : ℝ) :
    ((tangentToModel (1 : HyperbolicHeisenbergGroup 1)).symm
      (EuclideanSpace.single 0 1, b, c)) ≠ 0 := fun hv0 ↦
  single_zero_one_ne_zero
    (congrArg (fun z ↦ (tangentToModel (1 : HyperbolicHeisenbergGroup 1) z).1) hv0)

/-- Positive compatibility witness on `HyperbolicHeisenbergGroup 1`. -/
theorem exists_compatible_paracontactStructure_one :
    ∃ S : ParacontactStructure
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ)
        (1 : HyperbolicHeisenbergGroup 1)),
      S.Compatible
        ((mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ) 1
          (contactForm 1)).bilinFormAt 1) :=
  ⟨paracontactStructureAt 1 1, compatible_paracontactStructureAt 1 1⟩

/-- Negative compatibility witness on `HyperbolicHeisenbergGroup 1`: the involution
`(du, dv, dt) ↦ (du, dv, 0)` preserves `dα` rather than negating it. -/
theorem exists_not_compatible_paracontactStructure_one :
    ∃ S : ParacontactStructure
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ)
        (1 : HyperbolicHeisenbergGroup 1)),
      ¬S.Compatible
        ((mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ) 1
          (contactForm 1)).bilinFormAt 1) := by
  refine ⟨trivialParacontactAtOne, fun h ↦ ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  obtain ⟨v, hv⟩ : ∃ v : TangentSpace
      𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ)
      (1 : HyperbolicHeisenbergGroup 1), v = (e₀, 0, 0) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : TangentSpace
      𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ)
      (1 : HyperbolicHeisenbergGroup 1), w = (0, e₀, 0) := ⟨_, rfl⟩
  have hanti := h.apply_φ_φ v w
  have hφv : trivialParacontactAtOne.φ v = v := by
    apply (tangentToModel (1 : HyperbolicHeisenbergGroup 1)).injective
    change trivialPhiModelOne (tangentToModel 1 v) = tangentToModel 1 v
    rw [tangentToModel_apply, hv]; exact Prod.ext rfl (Prod.ext rfl rfl)
  have hφw : trivialParacontactAtOne.φ w = w := by
    apply (tangentToModel (1 : HyperbolicHeisenbergGroup 1)).injective
    change trivialPhiModelOne (tangentToModel 1 w) = tangentToModel 1 w
    rw [tangentToModel_apply, hw]; exact Prod.ext rfl (Prod.ext rfl rfl)
  rw [hφv, hφw, ← SmoothForm.mextDeriv_eq_bilinFormAt, mextDeriv_contactForm_apply, hv, hw] at hanti
  have he0 : ⟪e₀, e₀⟫_ℝ = 1 := by simp [e₀]
  simp only [inner_zero_right, sub_zero, he0] at hanti; linarith

/-- Negative bilinear-form compatibility witness for `paracontactStructureAt 1 1`: the zero
bilinear form fails nondegeneracy on `ker η`. -/
theorem exists_not_compatible_bilinForm_one :
    ∃ B : LinearMap.BilinForm ℝ
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ)
        (1 : HyperbolicHeisenbergGroup 1)),
      ¬(paracontactStructureAt 1 1).Compatible B := by
  refine ⟨0, fun h ↦ ?_⟩
  let v := (tangentToModel (1 : HyperbolicHeisenbergGroup 1)).symm
    (EuclideanSpace.single 0 1, 0, 0)
  have hv_ker : v ∈ LinearMap.ker (paracontactStructureAt 1 1).η := by
    rw [LinearMap.mem_ker, paracontactStructureAt_η_apply]; simp [v]
  exact tangent_fst_single_ne_zero 0 0
    (congrArg Subtype.val (h.nondegenerate_restrict.1 ⟨v, hv_ker⟩ fun _ ↦ rfl))

/-- Nontrivial spacelike tangent vector witness in `HyperbolicHeisenbergGroup 1`. -/
theorem exists_spacelike_tangent_one :
    ∃ v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ)
        (1 : HyperbolicHeisenbergGroup 1),
      v ≠ 0 ∧ 0 < hyperbolicMetric 1 1 v v := by
  let v := (tangentToModel (1 : HyperbolicHeisenbergGroup 1)).symm
    (EuclideanSpace.single 0 1, 0, 0)
  refine ⟨v, tangent_fst_single_ne_zero 0 0, ?_⟩
  rw [hyperbolicMetric_apply]; simp [v]

/-- Nontrivial timelike tangent vector witness in `HyperbolicHeisenbergGroup 1`. -/
theorem exists_timelike_tangent_one :
    ∃ v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ)
        (1 : HyperbolicHeisenbergGroup 1),
      v ≠ 0 ∧ hyperbolicMetric 1 1 v v < 0 := by
  obtain ⟨v, hv⟩ : ∃ v : TangentSpace
      𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ)
      (1 : HyperbolicHeisenbergGroup 1), v = (0, 0, -1) := ⟨_, rfl⟩
  refine ⟨v, fun hv0 ↦ ?_, ?_⟩
  · have hve : ((0, 0, -1) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ) = 0 :=
      hv.symm.trans hv0
    have h3 : (-1 : ℝ) = 0 := congrArg (fun z ↦ z.2.2) hve; norm_num at h3
  · rw [hyperbolicMetric_apply, hv]; simp

/-- Nontrivial lightlike (null) tangent vector witness in `HyperbolicHeisenbergGroup 1`. -/
theorem exists_null_tangent_one :
    ∃ v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ)
        (1 : HyperbolicHeisenbergGroup 1),
      v ≠ 0 ∧ hyperbolicMetric 1 1 v v = 0 := by
  let v := (tangentToModel (1 : HyperbolicHeisenbergGroup 1)).symm
    (EuclideanSpace.single 0 1, EuclideanSpace.single 0 1, 0)
  refine ⟨v, tangent_fst_single_ne_zero (EuclideanSpace.single 0 1) 0, ?_⟩
  rw [hyperbolicMetric_apply]; simp [v]

/-- Explicit `n = 1` witness that `ker (contactForm 1)` is non-involutive (contrast
`isInvolutiveDistribution_kerDistribution_zero` at `n = 0`). -/
theorem not_isInvolutiveDistribution_kerDistribution_one :
    ¬IsInvolutiveDistribution
      𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ)
      (contactForm 1).kerDistribution :=
  not_isInvolutiveDistribution_kerDistribution 1 one_pos

end Witnesses

end HyperbolicHeisenbergGroup

end TauCeti

end
