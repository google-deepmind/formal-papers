module

public import PaperLib.Geometry.Contact.Paracontact

import TauCeti.LinearAlgebra.Alternating.Alternatization
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Basic
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Esymm
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Trace

/-!
# Pointwise Almost Paracontact Metric Structures, Eigenstructure, and Volume Forms

Pointwise linear algebra of almost paracontact metric structures `(φ, ξ, η, g)` on a real vector
space `V`, extending `TauCeti.ParacontactStructure`: `φ`-eigenspace decomposition
`ℝ × V⁺¹ × V⁻¹ ≃ₗ[ℝ] V`, duality pairing `V⁺¹ ≃ₗ[ℝ] Dual ℝ V⁻¹`, multiplicities `(1, n, n)`,
fundamental alternating 2-form `Φ(u, v) = g u (φ v)`, Artin frames and hyperbolic gauge group,
Sylvester signature `(n + 1, n)` via `TauCeti`'s `sigPos`/`sigNeg`, non-vanishing of `η ∧ Φ^n`,
pointwise `D`-homotheties, and the standard flat `(2n + 1)`-dimensional model. All results are
proved under standard Lean axioms.

## Main declarations

- `ParacontactStructure.{ker_φ_eq_eigenspace_zero, plusEigen_eq_eigenspace_one,
  minusEigen_eq_eigenspace_neg_one, eigenspaceDecompEquiv, hasEigenvalue_φ_imp}`: eigenspaces.
- `ParacontactMetric`, `ofCompatible`, `fundamentalForm`, `fundamentalAltForm`,
  `compatible_fundamentalForm`, `isContact_fundamentalForm`: metric & fundamental 2-form `Φ`.
- `plusMinusPairingEquiv`, `finrank_plusEigen_eq_finrank_minusEigen`, `finrank_eq_two_mul_add_one`,
  `finrank_eigenspace_one`, `finrank_eigenspace_neg_one`, `hasEigenvalue_φ_iff`: `(1, n, n)`.
- `IsArtinFrame`, `basis`, `decomp`, `of_finrank`, `exists_isArtinFrame`, `artinGaugeEPos`,
  `artinGaugeENeg`, `IsArtinFrame.gauge`: Kronecker-`δ_{ij}` Artin frames & gauge invariance.
- `sigPos_g`, `sigNeg_g`: Sylvester signature `(n + 1, n)`.
- `altWedge`, `altWedgePow`, `etaWedgePhiPow`, `etaWedgePhiPow_artinInterleavedVec`,
  `etaWedgePhiPow_ne_zero`: contact volume form `η ∧ Φ^n`.
- `dHomothety`: pointwise `D`-homothety for `α ≠ 0`.
- `stdParacontactMetric`, `stdArtinEPos`, `stdArtinENeg`, `stdArtin_isArtinFrame`,
  `stdParacontactMetric_sigPos`, `stdParacontactMetric_sigNeg`,
  `stdParacontactMetric_etaWedgePhiPow_ne_zero`, `not_isArtinFrame_swapped_std`:
  standard flat `(2n + 1)`-dimensional model and Artin-frame sharpness.

## References

- S. Kaneyuki and F. L. Williams, *Almost paracontact and parahodge structures on manifolds*,
  Nagoya Math. J. **99** (1985), 173–187, DOI `10.1017/s0027763000021565`.
- S. Zamkovoy, *Canonical connections on paracontact manifolds*,
  Ann. Global Anal. Geom. **36** (2009), 37–60, DOI `10.1007/s10455-008-9147-3`.
- K. Yano and M. Kon, *Structures on Manifolds*, World Scientific, 1985, DOI `10.1142/0067`.
- B.-Y. Chen, *Pseudo-Riemannian Geometry, δ-Invariants and Applications*,
  World Scientific, 2011, DOI `10.1142/8003`.
-/

public section

open Module TensorProduct

namespace TauCeti

/-! ### Eigenspace bridges and splitting for `ParacontactStructure` -/

namespace ParacontactStructure
section Eigenspace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (S : ParacontactStructure V)

/-- The kernel `ker φ` coincides with Mathlib's `0`-eigenspace `Module.End.eigenspace S.φ 0`. -/
theorem ker_φ_eq_eigenspace_zero : LinearMap.ker S.φ = Module.End.eigenspace S.φ 0 :=
  (Module.End.eigenspace_zero S.φ).symm

/-- The `+1`-eigenspace `S.plusEigen` coincides with `Module.End.eigenspace S.φ 1`. -/
theorem plusEigen_eq_eigenspace_one : S.plusEigen = Module.End.eigenspace S.φ 1 := by
  ext v; rw [S.mem_plusEigen_iff_φ_eq, Module.End.mem_eigenspace_iff, one_smul]

/-- The `-1`-eigenspace `S.minusEigen` coincides with `Module.End.eigenspace S.φ (-1)`. -/
theorem minusEigen_eq_eigenspace_neg_one : S.minusEigen = Module.End.eigenspace S.φ (-1) := by
  ext v; rw [S.mem_minusEigen_iff_φ_eq_neg, Module.End.mem_eigenspace_iff, neg_one_smul]

/-- The kernel `ker φ` is one-dimensional (spanned by `ξ ≠ 0`). -/
theorem finrank_ker_φ : Module.finrank ℝ (LinearMap.ker S.φ) = 1 := by
  rw [S.ker_φ]; exact finrank_span_singleton S.ξ_ne_zero

/-- The `0`-eigenspace of `φ` is one-dimensional. -/
theorem finrank_eigenspace_zero : Module.finrank ℝ (Module.End.eigenspace S.φ 0) = 1 := by
  rw [← S.ker_φ_eq_eigenspace_zero]; exact S.finrank_ker_φ

/-- The `+1`-eigenspace projection `(1 / 2) • (w - η w • ξ + φ w)` lies in `S.plusEigen`. -/
theorem projPlus_mem_plusEigen (w : V) :
    (1 / 2 : ℝ) • (w - S.η w • S.ξ + S.φ w) ∈ S.plusEigen := by
  refine ⟨by simp, ?_⟩
  simp only [map_smul, map_add, map_sub, S.φ_ξ, smul_zero, sub_zero, S.φ_apply_φ]; module

/-- The `-1`-eigenspace projection `(1 / 2) • (w - η w • ξ - φ w)` lies in `S.minusEigen`. -/
theorem projMinus_mem_minusEigen (w : V) :
    (1 / 2 : ℝ) • (w - S.η w • S.ξ - S.φ w) ∈ S.minusEigen := by
  refine ⟨by simp, ?_⟩
  simp only [map_smul, map_sub, S.φ_ξ, smul_zero, sub_zero, S.φ_apply_φ]; module

/-- Canonical linear equivalence `ℝ × S.plusEigen × S.minusEigen ≃ₗ[ℝ] V` sending
`(c, u, v) ↦ c • ξ + u + v`, with explicit inverse
`w ↦ (η w, (1 / 2) • (w - η w • ξ + φ w), (1 / 2) • (w - η w • ξ - φ w))`. -/
@[expose] noncomputable def eigenspaceDecompEquiv : (ℝ × S.plusEigen × S.minusEigen) ≃ₗ[ℝ] V where
  toFun p := p.1 • S.ξ + p.2.1.val + p.2.2.val
  invFun w := (S.η w, ⟨(1 / 2 : ℝ) • (w - S.η w • S.ξ + S.φ w), S.projPlus_mem_plusEigen w⟩,
    ⟨(1 / 2 : ℝ) • (w - S.η w • S.ξ - S.φ w), S.projMinus_mem_minusEigen w⟩)
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; module
  map_smul' r p := by
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower, smul_eq_mul,
      RingHom.id_apply]; module
  left_inv := fun ⟨c, u, v⟩ ↦ by
    rcases (S.mem_plusEigen).mp u.property with ⟨huη, huφ⟩
    rcases (S.mem_minusEigen).mp v.property with ⟨hvη, hvφ⟩
    have hη : S.η (c • S.ξ + u.val + v.val) = c := by simp [huη, hvη]
    have hφ : S.φ (c • S.ξ + u.val + v.val) = u.val - v.val := by
      rw [map_add, map_add, map_smul, S.φ_ξ, smul_zero, zero_add, huφ, hvφ, sub_eq_add_neg]
    refine Prod.ext hη (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) <;>
      · dsimp only; rw [hη, hφ]; module
  right_inv w := by dsimp only; module

@[simp, grind =] theorem eigenspaceDecompEquiv_apply (p : ℝ × S.plusEigen × S.minusEigen) :
    S.eigenspaceDecompEquiv p = p.1 • S.ξ + p.2.1.val + p.2.2.val := rfl

@[simp, grind =] theorem eigenspaceDecompEquiv_symm_apply (w : V) :
    S.eigenspaceDecompEquiv.symm w =
      (S.η w, ⟨(1 / 2 : ℝ) • (w - S.η w • S.ξ + S.φ w), S.projPlus_mem_plusEigen w⟩,
        ⟨(1 / 2 : ℝ) • (w - S.η w • S.ξ - S.φ w), S.projMinus_mem_minusEigen w⟩) := rfl

/-- Every real eigenvalue of `φ` belongs to `{0, 1, -1}` (since `φ³ = φ`). -/
theorem hasEigenvalue_φ_imp {lam : ℝ} (hlam : Module.End.HasEigenvalue S.φ lam) :
    lam = 0 ∨ lam = 1 ∨ lam = -1 := by
  obtain ⟨v, hv⟩ := hlam.exists_hasEigenvector
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hv
  have h3 : (lam ^ 3 - lam) • v = 0 := by
    have hp := S.φ_φ_φ v; simp only [hv.1, map_smul, smul_smul] at hp
    rw [sub_smul]; exact sub_eq_zero.mpr (by simpa [pow_succ, mul_assoc] using hp)
  have hpoly : lam * (lam - 1) * (lam + 1) = 0 := by
    linear_combination (smul_eq_zero.mp h3).resolve_right hv.2
  rcases mul_eq_zero.mp hpoly with h1 | h2
  · rcases mul_eq_zero.mp h1 with h0 | h1'; exacts [Or.inl h0, Or.inr (Or.inl (by linarith))]
  · exact Or.inr (Or.inr (by linarith))

/-- `0` is always an eigenvalue of `φ`, witnessed by the Reeb vector `ξ ≠ 0`. -/
theorem hasEigenvalue_φ_zero : Module.End.HasEigenvalue S.φ 0 :=
  Module.End.hasEigenvalue_of_hasEigenvector (x := S.ξ) <| by
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, zero_smul]
    exact ⟨S.φ_ξ, S.ξ_ne_zero⟩

/-- `1` is an eigenvalue of `φ` whenever `S.plusEigen ≠ ⊥`. -/
theorem hasEigenvalue_φ_one_of_ne_bot (h : S.plusEigen ≠ ⊥) : Module.End.HasEigenvalue S.φ 1 := by
  change Module.End.eigenspace S.φ 1 ≠ ⊥; rwa [← S.plusEigen_eq_eigenspace_one]

/-- `-1` is an eigenvalue of `φ` whenever `S.minusEigen ≠ ⊥`. -/
theorem hasEigenvalue_φ_neg_one_of_ne_bot (h : S.minusEigen ≠ ⊥) :
    Module.End.HasEigenvalue S.φ (-1) := by
  change Module.End.eigenspace S.φ (-1) ≠ ⊥; rwa [← S.minusEigen_eq_eigenspace_neg_one]

end Eigenspace
end ParacontactStructure

/-! ### Pointwise Almost Paracontact Metric Structures -/

/-- A pointwise almost paracontact metric structure `(φ, ξ, η, g)` on a real vector space `V`
extends `TauCeti.ParacontactStructure V` with a symmetric nondegenerate bilinear form `g`
satisfying the anti-unitarity compatibility law `g (φ u) (φ v) = -g u v + η u * η v`. -/
structure ParacontactMetric (V : Type*) [AddCommGroup V] [Module ℝ V]
    extends ParacontactStructure V where
  /-- The symmetric nondegenerate pseudo-Riemannian metric `g`. -/
  g : LinearMap.BilinForm ℝ V
  /-- Symmetry of `g`. -/
  g_symm : g.IsSymm
  /-- Nondegeneracy of `g`. -/
  g_nondegenerate : g.Nondegenerate
  /-- Compatibility identity `g (φ u) (φ v) = -g u v + η u * η v`. -/
  g_φ_φ : ∀ u v : V, g (φ u) (φ v) = -g u v + η u * η v

namespace ParacontactMetric
section Basic

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Two almost paracontact metric structures with the same `(φ, ξ, η, g)` are equal. -/
@[ext] theorem ext {S₁ S₂ : ParacontactMetric V} (hφ : ∀ v, S₁.φ v = S₂.φ v) (hξ : S₁.ξ = S₂.ξ)
    (hη : ∀ v, S₁.η v = S₂.η v) (hg : ∀ u v, S₁.g u v = S₂.g u v) : S₁ = S₂ := by
  cases S₁; cases S₂; simp only [mk.injEq]
  exact ⟨ParacontactStructure.ext hφ hξ hη, LinearMap.ext₂ hg⟩

attribute [simp, grind =] ParacontactMetric.g_φ_φ

/-- Construct a `ParacontactMetric V` from an almost paracontact structure `S` compatible with an
alternating bilinear form `B` (at `σ = 1`). -/
@[expose] noncomputable def ofCompatible (S : ParacontactStructure V) (B : LinearMap.BilinForm ℝ V)
    (hS : S.Compatible B) (hB : B.IsAlt) : ParacontactMetric V where
  toParacontactStructure := S
  g := S.associatedMetric B 1
  g_symm := hS.isSymm_associatedMetric hB 1
  g_nondegenerate := hS.nondegenerate_associatedMetric hB one_ne_zero
  g_φ_φ u v := by simpa [one_mul] using hS.associatedMetric_φ_φ 1 u v

@[simp, grind =] theorem ofCompatible_toParacontactStructure (S : ParacontactStructure V)
    (B : LinearMap.BilinForm ℝ V) (hS : S.Compatible B) (hB : B.IsAlt) :
    (ofCompatible S B hS hB).toParacontactStructure = S := rfl

@[simp, grind =] theorem ofCompatible_g (S : ParacontactStructure V) (B : LinearMap.BilinForm ℝ V)
    (hS : S.Compatible B) (hB : B.IsAlt) :
    (ofCompatible S B hS hB).g = S.associatedMetric B 1 := rfl

section WithMetric
variable (S : ParacontactMetric V)

/-- Symmetry of the metric `g`: `g u v = g v u`. -/
theorem g_comm (u v : V) : S.g u v = S.g v u := S.g_symm.eq u v

/-- Pairing `ξ` on the left with any vector `u` recovers `η u`: `g ξ u = η u`. -/
@[simp, grind =] theorem g_ξ_left (u : V) : S.g S.ξ u = S.η u := by
  have h := S.g_φ_φ S.ξ u
  rw [S.φ_ξ, map_zero, LinearMap.zero_apply, S.η_ξ, one_mul] at h; linarith

/-- Pairing `ξ` on the right with any vector `u` recovers `η u`: `g u ξ = η u`. -/
@[simp, grind =] theorem g_ξ_right (u : V) : S.g u S.ξ = S.η u := by rw [S.g_comm, S.g_ξ_left]

/-- The characteristic vector `ξ` is unit spacelike: `g ξ ξ = 1`. -/
@[grind =] theorem g_ξ_ξ : S.g S.ξ S.ξ = 1 := by rw [S.g_ξ_left, S.η_ξ]

/-- Skew-adjointness of `φ` with respect to `g`: `g (φ u) v = -g u (φ v)`. -/
theorem g_φ_left (u v : V) : S.g (S.φ u) v = -S.g u (S.φ v) := by
  have h := S.g_φ_φ (S.φ u) v
  simp only [S.φ_apply_φ, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, S.g_ξ_left,
    S.η_φ, smul_zero, sub_zero, zero_mul, add_zero] at h; linarith

/-- Right skew-adjointness of `φ` with respect to `g`: `g u (φ v) = -g (φ u) v`. -/
theorem g_φ_right (u v : V) : S.g u (S.φ v) = -S.g (S.φ u) v := by rw [S.g_φ_left, neg_neg]

/-- Every vector `u` is `g`-orthogonal to `φ u`: `g u (φ u) = 0`. -/
@[simp, grind =] theorem g_φ_self (u : V) : S.g u (S.φ u) = 0 := by
  have h := S.g_φ_right u u; rw [S.g_comm (S.φ u) u] at h; linarith

/-- Left orthogonality `g (φ u) u = 0`. -/
@[simp, grind =] theorem g_φ_self_left (u : V) : S.g (S.φ u) u = 0 := by
  rw [S.g_comm, S.g_φ_self]

/-- The `+1`-eigenspace `S.plusEigen` is totally `g`-isotropic. -/
theorem g_eq_zero_of_mem_plusEigen {u v : V} (hu : u ∈ S.plusEigen) (hv : v ∈ S.plusEigen) :
    S.g u v = 0 := by
  have h := S.g_φ_φ u v
  rw [hu.2, hv.2, LinearMap.mem_ker.mp hu.1, zero_mul, add_zero] at h; linarith

/-- The `-1`-eigenspace `S.minusEigen` is totally `g`-isotropic. -/
theorem g_eq_zero_of_mem_minusEigen {u v : V} (hu : u ∈ S.minusEigen) (hv : v ∈ S.minusEigen) :
    S.g u v = 0 := by
  have h := S.g_φ_φ u v
  simp only [hu.2, hv.2, map_neg, LinearMap.neg_apply, neg_neg, LinearMap.mem_ker.mp hu.1,
    zero_mul, add_zero] at h; linarith

/-- The quadratic form `S.g.toQuadraticMap` associated to `g` is nondegenerate. -/
theorem nondegenerate_toQuadraticMap : S.g.toQuadraticMap.Nondegenerate :=
  S.g_nondegenerate.toQuadraticMap (LinearMap.ext₂ fun u v ↦ S.g_comm v u)

/-! #### Fundamental 2-form `Φ(u, v) = g u (φ v)` -/

/-- The fundamental 2-form `Φ(u, v) = g u (φ v)` as a bilinear form on `V`. -/
@[expose] def fundamentalForm : LinearMap.BilinForm ℝ V := S.g.compl₂ S.φ

theorem fundamentalForm_def : S.fundamentalForm = S.g.compl₂ S.φ := rfl

@[simp, grind =] theorem fundamentalForm_apply (u v : V) :
    S.fundamentalForm u v = S.g u (S.φ v) := rfl

/-- Skew-symmetry of the fundamental 2-form: `Φ(u, v) = -Φ(v, u)`. -/
theorem fundamentalForm_skew (u v : V) : S.fundamentalForm u v = -S.fundamentalForm v u := by
  simp only [fundamentalForm_apply]; rw [S.g_φ_right, S.g_comm]

/-- The fundamental 2-form vanishes on the diagonal: `Φ(u, u) = 0`. -/
@[grind =] theorem fundamentalForm_self (u : V) : S.fundamentalForm u u = 0 := S.g_φ_self u

/-- The fundamental 2-form is alternating. -/
theorem isAlt_fundamentalForm : S.fundamentalForm.IsAlt := S.fundamentalForm_self

/-- The Reeb vector `ξ` lies in the left kernel of `Φ`: `Φ(ξ, u) = 0`. -/
@[grind =] theorem fundamentalForm_ξ_left (u : V) : S.fundamentalForm S.ξ u = 0 := by simp

/-- The Reeb vector `ξ` lies in the right kernel of `Φ`: `Φ(u, ξ) = 0`. -/
@[grind =] theorem fundamentalForm_ξ_right (u : V) : S.fundamentalForm u S.ξ = 0 := by simp

/-- Anti-invariance of `Φ` under `φ`: `Φ(φ u, φ v) = -Φ(u, v)`. -/
theorem fundamentalForm_φ_φ (u v : V) :
    S.fundamentalForm (S.φ u) (S.φ v) = -S.fundamentalForm u v := by
  rw [fundamentalForm_apply, fundamentalForm_apply, S.g_φ_φ, S.η_φ, mul_zero, add_zero]

/-- The restriction of `Φ` to the hyperplane `ker η` is nondegenerate. -/
theorem nondegenerate_fundamentalForm_restrict :
    (S.fundamentalForm.restrict (LinearMap.ker S.η)).Nondegenerate := by
  have halt : (S.fundamentalForm.restrict (LinearMap.ker S.η)).IsAlt := fun x ↦ S.g_φ_self x.val
  refine halt.isRefl.nondegenerate_iff_separatingLeft.mpr fun ⟨u, hu⟩ hker ↦ Subtype.ext ?_
  refine S.g_nondegenerate.1 u fun v ↦ ?_
  have hv : v = S.φ (S.φ v) + S.η v • S.ξ := by rw [S.φ_apply_φ]; abel
  rw [hv, map_add, map_smul, S.g_ξ_right, LinearMap.mem_ker.mp hu, smul_zero, add_zero]
  exact hker ⟨S.φ v, S.φ_mem_ker_η v⟩

/-- The underlying almost paracontact structure is compatible with its fundamental 2-form `Φ`. -/
theorem compatible_fundamentalForm : S.toParacontactStructure.Compatible S.fundamentalForm :=
  ⟨S.fundamentalForm_ξ_left, S.fundamentalForm_φ_φ, S.nondegenerate_fundamentalForm_restrict⟩

/-- The contact covector `η` is contact with respect to the fundamental 2-form `Φ`. -/
theorem isContact_fundamentalForm : S.η.IsContact S.fundamentalForm :=
  S.compatible_fundamentalForm.isContact

/-- The fundamental 2-form `Φ(u, v) = g u (φ v)` packaged as an alternating 2-form
`V [⋀^Fin 2]→ₗ[ℝ] ℝ`. -/
@[expose] def fundamentalAltForm : V [⋀^Fin 2]→ₗ[ℝ] ℝ where
  toFun v := S.fundamentalForm (v 0) (v 1)
  map_update_add' {dec} v i x y := by
    rw [Subsingleton.elim dec (instDecidableEqFin 2)]; fin_cases i <;> simp
  map_update_smul' {dec} v i c x := by
    rw [Subsingleton.elim dec (instDecidableEqFin 2)]; fin_cases i <;> simp
  map_eq_zero_of_eq' v i j hv hij := by fin_cases i <;> fin_cases j <;> simp_all

@[simp, grind =] theorem fundamentalAltForm_apply (v : Fin 2 → V) :
    S.fundamentalAltForm v = S.g (v 0) (S.φ (v 1)) := rfl

end WithMetric

/-- On `ofCompatible S B hS hB`, `2 * Φ(u, v) = -B(u, v)`. -/
theorem two_mul_fundamentalForm_ofCompatible (S : ParacontactStructure V)
    (B : LinearMap.BilinForm ℝ V) (hS : S.Compatible B) (hB : B.IsAlt) (u v : V) :
    2 * (ofCompatible S B hS hB).fundamentalForm u v = -B u v :=
  hS.two_mul_associatedMetric_φ_right hB 1 u v

end Basic

/-! ### Duality pairing and eigenvalue multiplicities `(1, n, n)` -/

section Duality
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (S : ParacontactMetric V)

/-- The linear pairing `S.plusEigen →ₗ[ℝ] Module.Dual ℝ S.minusEigen` sending `u ↦ (v ↦ g u v)`. -/
@[expose] def plusMinusPairing : S.plusEigen →ₗ[ℝ] Module.Dual ℝ S.minusEigen :=
  LinearMap.mk₂ ℝ (fun u v ↦ S.g u.val v.val)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

@[simp, grind =] theorem plusMinusPairing_apply (u : S.plusEigen) (v : S.minusEigen) :
    S.plusMinusPairing u v = S.g u.val v.val := rfl

/-- The transpose pairing `S.minusEigen →ₗ[ℝ] Module.Dual ℝ S.plusEigen` via `v ↦ (u ↦ g u v)`. -/
@[expose] def minusPlusPairing : S.minusEigen →ₗ[ℝ] Module.Dual ℝ S.plusEigen :=
  S.plusMinusPairing.flip

@[simp, grind =] theorem minusPlusPairing_apply (v : S.minusEigen) (u : S.plusEigen) :
    S.minusPlusPairing v u = S.g u.val v.val := rfl

/-- The pairing `plusMinusPairing` is injective (even without finite-dimensionality). -/
theorem injective_plusMinusPairing : Function.Injective S.plusMinusPairing := by
  rw [injective_iff_map_eq_zero]; intro u hu
  refine Subtype.ext (S.g_nondegenerate.1 u.val fun w ↦ ?_)
  set p := S.eigenspaceDecompEquiv.symm w
  have huξ : S.g u.val S.ξ = 0 := by rw [S.g_ξ_right]; exact LinearMap.mem_ker.mp u.property.1
  rw [← S.eigenspaceDecompEquiv.apply_symm_apply w,
    ParacontactStructure.eigenspaceDecompEquiv_apply, map_add, map_add, map_smul, huξ, smul_zero,
    zero_add, S.g_eq_zero_of_mem_plusEigen u.property p.2.1.property, zero_add]
  exact DFunLike.congr_fun hu p.2.2

/-- The transpose pairing `minusPlusPairing` is injective (even without finite-dimensionality). -/
theorem injective_minusPlusPairing : Function.Injective S.minusPlusPairing := by
  rw [injective_iff_map_eq_zero]; intro v hv
  refine Subtype.ext (S.g_nondegenerate.1 v.val fun w ↦ ?_)
  rw [S.g_comm]; set p := S.eigenspaceDecompEquiv.symm w
  have hvξ : S.g S.ξ v.val = 0 := by rw [S.g_ξ_left]; exact LinearMap.mem_ker.mp v.property.1
  have hvp : S.g p.2.1.val v.val = 0 := DFunLike.congr_fun hv p.2.1
  rw [← S.eigenspaceDecompEquiv.apply_symm_apply w,
    ParacontactStructure.eigenspaceDecompEquiv_apply, map_add, map_add, map_smul,
    LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, hvξ, smul_zero, zero_add, hvp,
    zero_add]
  exact S.g_eq_zero_of_mem_minusEigen p.2.2.property v.property

variable [FiniteDimensional ℝ V]

/-- In finite dimensions, `V⁺¹` and `V⁻¹` have equal dimension. -/
theorem finrank_plusEigen_eq_finrank_minusEigen :
    Module.finrank ℝ S.plusEigen = Module.finrank ℝ S.minusEigen := by
  have h1 := LinearMap.finrank_le_finrank_of_injective S.injective_plusMinusPairing
  have h2 := LinearMap.finrank_le_finrank_of_injective S.injective_minusPlusPairing
  rw [Subspace.dual_finrank_eq] at h1 h2; exact le_antisymm h1 h2

/-- Nondegenerate duality isomorphism `S.plusEigen ≃ₗ[ℝ] Module.Dual ℝ S.minusEigen`. -/
@[expose] noncomputable def plusMinusPairingEquiv : S.plusEigen ≃ₗ[ℝ] Module.Dual ℝ S.minusEigen :=
  LinearEquiv.ofBijective S.plusMinusPairing ⟨S.injective_plusMinusPairing, by
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [Subspace.dual_finrank_eq, S.finrank_plusEigen_eq_finrank_minusEigen])).mp
      S.injective_plusMinusPairing⟩

@[simp, grind =] theorem plusMinusPairingEquiv_apply (u : S.plusEigen) (v : S.minusEigen) :
    S.plusMinusPairingEquiv u v = S.g u.val v.val := rfl

/-- Nondegenerate transpose duality isomorphism `S.minusEigen ≃ₗ[ℝ] Module.Dual ℝ S.plusEigen`. -/
@[expose] noncomputable def minusPlusPairingEquiv : S.minusEigen ≃ₗ[ℝ] Module.Dual ℝ S.plusEigen :=
  LinearEquiv.ofBijective S.minusPlusPairing ⟨S.injective_minusPlusPairing, by
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [Subspace.dual_finrank_eq, S.finrank_plusEigen_eq_finrank_minusEigen])).mp
      S.injective_minusPlusPairing⟩

@[simp, grind =] theorem minusPlusPairingEquiv_apply (v : S.minusEigen) (u : S.plusEigen) :
    S.minusPlusPairingEquiv v u = S.g u.val v.val := rfl

/-- Every finite-dimensional almost paracontact metric space has `dim V = 2 * dim V⁺¹ + 1`. -/
theorem finrank_eq_two_mul_add_one :
    Module.finrank ℝ V = 2 * Module.finrank ℝ S.plusEigen + 1 := by
  have heq := S.eigenspaceDecompEquiv.finrank_eq
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
    ← S.finrank_plusEigen_eq_finrank_minusEigen] at heq; omega

/-- If `dim V = 2 * n + 1`, then `dim S.plusEigen = n`. -/
theorem finrank_plusEigen_eq {n : ℕ} (hdim : Module.finrank ℝ V = 2 * n + 1) :
    Module.finrank ℝ S.plusEigen = n := by have h := S.finrank_eq_two_mul_add_one; omega

/-- If `dim V = 2 * n + 1`, then `dim S.minusEigen = n`. -/
theorem finrank_minusEigen_eq {n : ℕ} (hdim : Module.finrank ℝ V = 2 * n + 1) :
    Module.finrank ℝ S.minusEigen = n := by
  rw [← S.finrank_plusEigen_eq_finrank_minusEigen]; exact S.finrank_plusEigen_eq hdim

/-- If `dim V = 2 * n + 1`, `Module.End.eigenspace S.φ 1` has dimension `n`. -/
theorem finrank_eigenspace_one {n : ℕ} (hdim : Module.finrank ℝ V = 2 * n + 1) :
    Module.finrank ℝ (Module.End.eigenspace S.φ 1) = n := by
  rw [← S.plusEigen_eq_eigenspace_one]; exact S.finrank_plusEigen_eq hdim

/-- If `dim V = 2 * n + 1`, `Module.End.eigenspace S.φ (-1)` has dimension `n`. -/
theorem finrank_eigenspace_neg_one {n : ℕ} (hdim : Module.finrank ℝ V = 2 * n + 1) :
    Module.finrank ℝ (Module.End.eigenspace S.φ (-1)) = n := by
  rw [← S.minusEigen_eq_eigenspace_neg_one]; exact S.finrank_minusEigen_eq hdim

/-- When `0 < finrank ℝ S.plusEigen`, the real eigenvalues of `φ` are precisely `{0, 1, -1}`. -/
theorem hasEigenvalue_φ_iff (hpos : 0 < Module.finrank ℝ S.plusEigen) (lam : ℝ) :
    Module.End.HasEigenvalue S.φ lam ↔ lam = 0 ∨ lam = 1 ∨ lam = -1 := by
  refine ⟨S.hasEigenvalue_φ_imp, ?_⟩
  rintro (rfl | rfl | rfl)
  · exact S.hasEigenvalue_φ_zero
  · exact S.hasEigenvalue_φ_one_of_ne_bot fun hbot ↦ by rw [hbot, finrank_bot] at hpos; omega
  · exact S.hasEigenvalue_φ_neg_one_of_ne_bot fun hbot ↦ by
      rw [S.finrank_plusEigen_eq_finrank_minusEigen, hbot, finrank_bot] at hpos; omega

/-- When `dim V = 2 * n + 1` with `0 < n`, the real eigenvalues of `φ` are `{0, 1, -1}`. -/
theorem hasEigenvalue_φ_iff_of_finrank {n : ℕ} (hdim : Module.finrank ℝ V = 2 * n + 1)
    (hn : 0 < n) (lam : ℝ) : Module.End.HasEigenvalue S.φ lam ↔ lam = 0 ∨ lam = 1 ∨ lam = -1 :=
  S.hasEigenvalue_φ_iff (by rwa [S.finrank_plusEigen_eq hdim]) lam

end Duality

/-! ### Artin frames and gauge transformations -/

section ArtinIndexing
variable {V : Type*} (ξ : V) {n : ℕ} (EPos ENeg : Fin n → V)

/-- Indexed `(2n + 1)`-element Artin frame family `(ξ, EPos, ENeg)` on `Unit ⊕ Fin n ⊕ Fin n`. -/
@[expose] def artinFrameVec : Unit ⊕ Fin n ⊕ Fin n → V
  | Sum.inl () => ξ | Sum.inr (Sum.inl i) => EPos i | Sum.inr (Sum.inr i) => ENeg i

@[simp, grind =] theorem artinFrameVec_inl : artinFrameVec ξ EPos ENeg (Sum.inl ()) = ξ := rfl

@[simp, grind =] theorem artinFrameVec_inr_inl (i : Fin n) :
    artinFrameVec ξ EPos ENeg (Sum.inr (Sum.inl i)) = EPos i := rfl

@[simp, grind =] theorem artinFrameVec_inr_inr (i : Fin n) :
    artinFrameVec ξ EPos ENeg (Sum.inr (Sum.inr i)) = ENeg i := rfl

private lemma range_artinFrameVec :
    Set.range (artinFrameVec ξ EPos ENeg) = {ξ} ∪ Set.range EPos ∪ Set.range ENeg := by
  ext v; simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
  exact ⟨by rintro ⟨⟨⟩ | (i | i), rfl⟩; exacts [Or.inl (Or.inl rfl), Or.inl (Or.inr ⟨i, rfl⟩),
      Or.inr ⟨i, rfl⟩],
    by rintro ((rfl | ⟨i, rfl⟩) | ⟨i, rfl⟩); exacts [⟨Sum.inl (), rfl⟩, ⟨Sum.inr (Sum.inl i), rfl⟩,
      ⟨Sum.inr (Sum.inr i), rfl⟩]⟩

/-- Interleaved `(2 * n + 1)`-tuple `(ξ, EPos 0, ENeg 0, ..., EPos (n - 1), ENeg (n - 1))`. -/
@[expose] def artinInterleavedVec : Fin (2 * n + 1) → V :=
  Matrix.vecCons ξ fun r : Fin (2 * n) ↦
    let p := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) r)
    if p.2 = 0 then EPos p.1 else ENeg p.1

@[simp, grind =] theorem artinInterleavedVec_zero : artinInterleavedVec ξ EPos ENeg 0 = ξ := rfl

@[simp, grind =] theorem artinInterleavedVec_succ (r : Fin (2 * n)) :
    artinInterleavedVec ξ EPos ENeg r.succ =
      let p := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) r)
      if p.2 = 0 then EPos p.1 else ENeg p.1 := rfl

end ArtinIndexing

section ArtinFrames
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A pair `(EPos, ENeg)` of `n`-tuples in `V` is an **Artin frame** of `S : ParacontactMetric V`
if `φ (EPos i) = EPos i`, `φ (ENeg i) = -ENeg i`, `g (EPos i) (ENeg j) = δ_{ij}`, and
`{ξ} ∪ range EPos ∪ range ENeg` spans `V`. Reeb-orthogonality and isotropy follow automatically. -/
def IsArtinFrame (S : ParacontactMetric V) {n : ℕ} (EPos ENeg : Fin n → V) : Prop :=
  (∀ i, S.φ (EPos i) = EPos i) ∧ (∀ i, S.φ (ENeg i) = -ENeg i) ∧
    (∀ i j, S.g (EPos i) (ENeg j) = if i = j then 1 else 0) ∧
    Submodule.span ℝ ({S.ξ} ∪ Set.range EPos ∪ Set.range ENeg) = ⊤

@[grind =] theorem isArtinFrame_iff (S : ParacontactMetric V) {n : ℕ} (EPos ENeg : Fin n → V) :
    S.IsArtinFrame EPos ENeg ↔
      (∀ i, S.φ (EPos i) = EPos i) ∧ (∀ i, S.φ (ENeg i) = -ENeg i) ∧
        (∀ i j, S.g (EPos i) (ENeg j) = if i = j then 1 else 0) ∧
        Submodule.span ℝ ({S.ξ} ∪ Set.range EPos ∪ Set.range ENeg) = ⊤ := Iff.rfl

private lemma linearIndependent_artinFrameVec_of_eqs (S : ParacontactMetric V) {n : ℕ}
    {EPos ENeg : Fin n → V} (hφP : ∀ i, S.φ (EPos i) = EPos i)
    (hφN : ∀ i, S.φ (ENeg i) = -ENeg i)
    (hgPN : ∀ i j, S.g (EPos i) (ENeg j) = if i = j then 1 else 0) :
    LinearIndependent ℝ (artinFrameVec S.ξ EPos ENeg) := by
  have hmP i : EPos i ∈ S.plusEigen := S.mem_plusEigen_iff_φ_eq.mpr (hφP i)
  have hmN i : ENeg i ∈ S.minusEigen := S.mem_minusEigen_iff_φ_eq_neg.mpr (hφN i)
  have hηP i : S.η (EPos i) = 0 := LinearMap.mem_ker.mp (hmP i).1
  have hηN i : S.η (ENeg i) = 0 := LinearMap.mem_ker.mp (hmN i).1
  have hgPP i j := S.g_eq_zero_of_mem_plusEigen (hmP i) (hmP j)
  have hgNN i j := S.g_eq_zero_of_mem_minusEigen (hmN i) (hmN j)
  rw [Fintype.linearIndependent_iff]; intro c hc idx
  rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Fintype.sum_sum_type] at hc
  simp only [PUnit.default_eq_unit, artinFrameVec_inl, artinFrameVec_inr_inl,
    artinFrameVec_inr_inr] at hc
  rcases idx with ⟨⟩ | (i | i)
  · simpa [hηP, hηN] using congrArg S.η hc
  · simpa [map_add, map_sum, map_smul, S.g_ξ_left, hηN, hgNN, hgPN, mul_ite, Finset.sum_ite_eq']
      using congrArg (fun v ↦ S.g v (ENeg i)) hc
  · simpa [map_add, map_sum, map_smul, S.g_ξ_right, hηP, hgPP, hgPN, mul_ite, Finset.sum_ite_eq]
      using congrArg (fun v ↦ S.g (EPos i) v) hc

namespace IsArtinFrame
section Projections
variable {S : ParacontactMetric V} {n : ℕ} {EPos ENeg : Fin n → V} (hA : S.IsArtinFrame EPos ENeg)
include hA

theorem φ_ePos (i : Fin n) : S.φ (EPos i) = EPos i := hA.1 i

theorem φ_eNeg (i : Fin n) : S.φ (ENeg i) = -ENeg i := hA.2.1 i

theorem g_ePos_eNeg (i j : Fin n) : S.g (EPos i) (ENeg j) = if i = j then 1 else 0 := hA.2.2.1 i j

theorem g_ePos_eNeg_self (i : Fin n) : S.g (EPos i) (ENeg i) = 1 := by simp [hA.g_ePos_eNeg i i]

theorem g_ePos_eNeg_of_ne {i j : Fin n} (hij : i ≠ j) : S.g (EPos i) (ENeg j) = 0 := by
  simp [hA.g_ePos_eNeg i j, hij]

theorem span_eq_top : Submodule.span ℝ ({S.ξ} ∪ Set.range EPos ∪ Set.range ENeg) = ⊤ := hA.2.2.2

theorem mem_plusEigen (i : Fin n) : EPos i ∈ S.plusEigen := S.mem_plusEigen_iff_φ_eq.mpr (hA.1 i)

theorem mem_minusEigen (i : Fin n) : ENeg i ∈ S.minusEigen :=
  S.mem_minusEigen_iff_φ_eq_neg.mpr (hA.2.1 i)

theorem η_ePos (i : Fin n) : S.η (EPos i) = 0 := LinearMap.mem_ker.mp (hA.mem_plusEigen i).1

theorem η_eNeg (i : Fin n) : S.η (ENeg i) = 0 := LinearMap.mem_ker.mp (hA.mem_minusEigen i).1

theorem g_ξ_ePos (i : Fin n) : S.g S.ξ (EPos i) = 0 := by rw [S.g_ξ_left, hA.η_ePos]

theorem g_ξ_eNeg (i : Fin n) : S.g S.ξ (ENeg i) = 0 := by rw [S.g_ξ_left, hA.η_eNeg]

theorem g_ePos_ePos (i j : Fin n) : S.g (EPos i) (EPos j) = 0 :=
  S.g_eq_zero_of_mem_plusEigen (hA.mem_plusEigen i) (hA.mem_plusEigen j)

theorem g_eNeg_eNeg (i j : Fin n) : S.g (ENeg i) (ENeg j) = 0 :=
  S.g_eq_zero_of_mem_minusEigen (hA.mem_minusEigen i) (hA.mem_minusEigen j)

/-- Linear independence of `(ξ, EPos, ENeg)` for any Artin frame. -/
theorem linearIndependent : LinearIndependent ℝ (artinFrameVec S.ξ EPos ENeg) :=
  linearIndependent_artinFrameVec_of_eqs S hA.φ_ePos hA.φ_eNeg hA.g_ePos_eNeg

/-- The `Module.Basis` of `V` indexed by `Unit ⊕ Fin n ⊕ Fin n` induced by an Artin frame. -/
noncomputable def basis : Module.Basis (Unit ⊕ Fin n ⊕ Fin n) ℝ V :=
  Module.Basis.mk hA.linearIndependent (by rw [range_artinFrameVec, hA.span_eq_top])

@[simp, grind =] theorem basis_apply (idx : Unit ⊕ Fin n ⊕ Fin n) :
    hA.basis idx = artinFrameVec S.ξ EPos ENeg idx := by simp [basis]

/-- Dual expansion `v = η(v) ξ + ∑ i, g(v, E_i^-) E_i^+ + ∑ i, g(v, E_i^+) E_i^-`. -/
theorem decomp (v : V) :
    v = S.η v • S.ξ + ∑ i, S.g v (ENeg i) • EPos i + ∑ i, S.g v (EPos i) • ENeg i := by
  let L : V →ₗ[ℝ] V :=
    { toFun w := S.η w • S.ξ + ∑ i, S.g w (ENeg i) • EPos i + ∑ i, S.g w (EPos i) • ENeg i
      map_add' u w := by simp [add_smul, Finset.sum_add_distrib]; abel
      map_smul' r u := by simp [smul_smul, Finset.smul_sum, smul_add] }
  suffices hLv : L v = v from hLv.symm
  refine Submodule.span_induction (p := fun w _ ↦ L w = w) ?_ (map_zero L)
    (fun u w _ _ hu hw ↦ by rw [map_add, hu, hw]) (fun c u _ hu ↦ by rw [map_smul, hu])
    (hA.span_eq_top.symm ▸ Submodule.mem_top)
  rintro w ((rfl | ⟨j, rfl⟩) | ⟨j, rfl⟩)
  · simp [L, hA.η_ePos, hA.η_eNeg]
  · simp [L, hA.η_ePos, hA.g_ePos_ePos, hA.g_ePos_eNeg, ite_smul]
  · simp [L, hA.η_eNeg, hA.g_eNeg_eNeg, S.g_comm (ENeg j), hA.g_ePos_eNeg, ite_smul]

/-- An Artin frame of `n` pairs implies `dim V = 2 * n + 1`. -/
theorem finrank_eq : Module.finrank ℝ V = 2 * n + 1 := by
  rw [Module.finrank_eq_card_basis hA.basis, Fintype.card_sum, Fintype.card_sum,
    Fintype.card_unit, Fintype.card_fin]; omega
end Projections

/-- When `dim V = 2 * n + 1`, spanning is automatic from the eigenvector and Kronecker-`δ_{ij}`
equations. -/
theorem of_finrank {S : ParacontactMetric V} {n : ℕ} {EPos ENeg : Fin n → V}
    (hdim : Module.finrank ℝ V = 2 * n + 1) (hφP : ∀ i, S.φ (EPos i) = EPos i)
    (hφN : ∀ i, S.φ (ENeg i) = -ENeg i)
    (hgPN : ∀ i j, S.g (EPos i) (ENeg j) = if i = j then 1 else 0) :
    S.IsArtinFrame EPos ENeg := by
  refine ⟨hφP, hφN, hgPN, ?_⟩
  have hli := linearIndependent_artinFrameVec_of_eqs S hφP hφN hgPN
  have hcard : Fintype.card (Unit ⊕ Fin n ⊕ Fin n) = Module.finrank ℝ V := by
    rw [hdim, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]; omega
  rw [← range_artinFrameVec]
  simpa using (basisOfLinearIndependentOfCardEqFinrank hli hcard).span_eq
end IsArtinFrame

/-- Every `(2n + 1)`-dimensional almost paracontact metric space admits an Artin frame. -/
theorem exists_isArtinFrame [FiniteDimensional ℝ V] (S : ParacontactMetric V) {n : ℕ}
    (hdim : Module.finrank ℝ V = 2 * n + 1) :
    ∃ EPos ENeg : Fin n → V, S.IsArtinFrame EPos ENeg := by
  let bPos := Module.finBasisOfFinrankEq ℝ S.plusEigen (S.finrank_plusEigen_eq hdim)
  refine ⟨fun i ↦ (bPos i).val, fun i ↦ (S.minusPlusPairingEquiv.symm (bPos.dualBasis i)).val,
    IsArtinFrame.of_finrank hdim (fun i ↦ (bPos i).property.2)
      (fun i ↦ (S.minusPlusPairingEquiv.symm (bPos.dualBasis i)).property.2) fun i j ↦ ?_⟩
  have hev : S.g (bPos i).val (S.minusPlusPairingEquiv.symm (bPos.dualBasis j)).val =
      bPos.dualBasis j (bPos i) :=
    DFunLike.congr_fun (S.minusPlusPairingEquiv.apply_symm_apply (bPos.dualBasis j)) (bPos i)
  rw [hev, bPos.dualBasis_apply_self]

/-- Hyperbolic gauge rescaling `E_i^+ ↦ f i • E_i^+` of the positive Artin vectors. -/
@[expose] def artinGaugeEPos {n : ℕ} (f : Fin n → ℝ) (EPos : Fin n → V) (i : Fin n) : V :=
  f i • EPos i

@[simp, grind =] theorem artinGaugeEPos_apply {n : ℕ} (f : Fin n → ℝ) (EPos : Fin n → V)
    (i : Fin n) : artinGaugeEPos f EPos i = f i • EPos i := rfl

/-- Hyperbolic gauge rescaling `E_i^- ↦ (f i)⁻¹ • E_i^-` of the negative Artin vectors. -/
@[expose] noncomputable def artinGaugeENeg {n : ℕ} (f : Fin n → ℝ) (ENeg : Fin n → V)
    (i : Fin n) : V :=
  (f i)⁻¹ • ENeg i

@[simp, grind =] theorem artinGaugeENeg_apply {n : ℕ} (f : Fin n → ℝ) (ENeg : Fin n → V)
    (i : Fin n) : artinGaugeENeg f ENeg i = (f i)⁻¹ • ENeg i := rfl

/-- Hyperbolic gauge invariance of Artin frames: scaling `E_i^+ ↦ f_i E_i^+` and
`E_i^- ↦ f_i⁻¹ E_i^-` for nowhere-zero `f : Fin n → ℝ` preserves `IsArtinFrame`. -/
theorem IsArtinFrame.gauge {S : ParacontactMetric V} {n : ℕ} {EPos ENeg : Fin n → V}
    (hA : S.IsArtinFrame EPos ENeg) {f : Fin n → ℝ} (hf : ∀ i, f i ≠ 0) :
    S.IsArtinFrame (artinGaugeEPos f EPos) (artinGaugeENeg f ENeg) := by
  refine ⟨fun i ↦ by simp [hA.φ_ePos i], fun i ↦ by simp [hA.φ_eNeg i, smul_neg],
    fun i j ↦ ?_, eq_top_iff.mpr (le_trans hA.span_eq_top.ge (Submodule.span_le.mpr ?_))⟩
  · simp only [artinGaugeEPos_apply, artinGaugeENeg_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, hA.g_ePos_eNeg i j]
    split_ifs with hij
    · subst hij; simp [inv_mul_cancel₀ (hf i)]
    · simp
  · rintro v ((rfl | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact Submodule.subset_span (Or.inl (Or.inl rfl))
    · rw [← one_smul ℝ (EPos i), ← inv_mul_cancel₀ (hf i), mul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl (Or.inr ⟨i, rfl⟩)))
    · rw [← one_smul ℝ (ENeg i), ← mul_inv_cancel₀ (hf i), mul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨i, rfl⟩))
end ArtinFrames

/-! ### Sylvester signature `(n + 1, n)` -/

section Signature
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- From an Artin frame of `n` pairs, `sigPos g = n + 1` and `sigNeg g = n`. -/
theorem sigPos_and_sigNeg_of_isArtinFrame {S : ParacontactMetric V} {n : ℕ}
    {EPos ENeg : Fin n → V} (hA : S.IsArtinFrame EPos ENeg) :
    sigPos S.g.toQuadraticMap = n + 1 ∧ sigNeg S.g.toQuadraticMap = n := by
  let vp : Option (Fin n) → V | none => S.ξ | some i => EPos i + ENeg i
  let vn : Fin n → V := fun i ↦ EPos i - ENeg i
  have hpos : n + 1 ≤ sigPos S.g.toQuadraticMap := by
    have hortho : S.g.iIsOrtho vp := by
      rw [LinearMap.BilinForm.iIsOrtho_def]; rintro (none | i) (none | j) hij
      · exact (hij rfl).elim
      · simp [vp, hA.η_ePos, hA.η_eNeg]
      · simp [vp, hA.η_ePos, hA.η_eNeg]
      · have hne : i ≠ j := fun h ↦ hij (congrArg some h)
        simp [vp, hA.g_ePos_ePos, hA.g_eNeg_eNeg, hA.g_ePos_eNeg_of_ne hne,
          S.g_comm (ENeg i), hA.g_ePos_eNeg_of_ne hne.symm]
    have hgt : ∀ o, 0 < S.g (vp o) (vp o) := fun o ↦ by
      cases o with
      | none => simp only [vp, S.g_ξ_ξ]; norm_num
      | some i => simp only [vp, map_add, LinearMap.add_apply, hA.g_ePos_ePos, hA.g_eNeg_eNeg,
          hA.g_ePos_eNeg_self, zero_add, add_zero, S.g_comm (ENeg i)]; norm_num
    simpa [Fintype.card_option, Fintype.card_fin] using
      S.g.card_le_sigPos_toQuadraticMap_of_iIsOrtho hortho hgt
  have hneg : n ≤ sigNeg S.g.toQuadraticMap := by
    have hortho : S.g.iIsOrtho vn := by
      rw [LinearMap.BilinForm.iIsOrtho_def]; intro i j hij
      simp [vn, hA.g_ePos_ePos, hA.g_eNeg_eNeg, hA.g_ePos_eNeg_of_ne hij,
        S.g_comm (ENeg i), hA.g_ePos_eNeg_of_ne hij.symm]
    have hlt : ∀ i, S.g (vn i) (vn i) < 0 := fun i ↦ by
      simp only [vn, map_sub, LinearMap.sub_apply, hA.g_ePos_ePos, hA.g_eNeg_eNeg,
        hA.g_ePos_eNeg_self, sub_zero, zero_sub, S.g_comm (ENeg i)]; norm_num
    simpa [Fintype.card_fin] using S.g.card_le_sigNeg_toQuadraticMap_of_iIsOrtho hortho hlt
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate S.g.toQuadraticMap
    S.nondegenerate_toQuadraticMap
  rw [hA.finrank_eq] at hsum; exact ⟨by omega, by omega⟩

variable (S : ParacontactMetric V)
/-- On any finite-dimensional almost paracontact metric space, `sigPos g = dim V⁺¹ + 1`. -/
theorem sigPos_g_eq_finrank_plusEigen_add_one :
    sigPos S.g.toQuadraticMap = Module.finrank ℝ S.plusEigen + 1 :=
  let ⟨_, _, hA⟩ := S.exists_isArtinFrame S.finrank_eq_two_mul_add_one
  (sigPos_and_sigNeg_of_isArtinFrame hA).1

/-- On any finite-dimensional almost paracontact metric space, `sigNeg g = dim V⁺¹`. -/
theorem sigNeg_g_eq_finrank_plusEigen : sigNeg S.g.toQuadraticMap = Module.finrank ℝ S.plusEigen :=
  let ⟨_, _, hA⟩ := S.exists_isArtinFrame S.finrank_eq_two_mul_add_one
  (sigPos_and_sigNeg_of_isArtinFrame hA).2

/-- Sylvester signature: in dimension `2 * n + 1`, the positive index of inertia is `n + 1`. -/
theorem sigPos_g {n : ℕ} (hdim : Module.finrank ℝ V = 2 * n + 1) :
    sigPos S.g.toQuadraticMap = n + 1 := by
  rw [S.sigPos_g_eq_finrank_plusEigen_add_one, S.finrank_plusEigen_eq hdim]

/-- Sylvester signature: in dimension `2 * n + 1`, the negative index of inertia is `n`. -/
theorem sigNeg_g {n : ℕ} (hdim : Module.finrank ℝ V = 2 * n + 1) : sigNeg S.g.toQuadraticMap = n :=
  by rw [S.sigNeg_g_eq_finrank_plusEigen, S.finrank_plusEigen_eq hdim]

end Signature
end ParacontactMetric

/-! ### Algebraic wedge product and contact volume form `η ∧ Φ^n` -/

section ContactVolume
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Scalar-valued exterior (wedge) product of alternating forms on `V` via
`AlternatingMap.domCoprod`, with the standard shuffle normalization. -/
@[expose] noncomputable def altWedge {p q : ℕ} (α : V [⋀^Fin p]→ₗ[ℝ] ℝ)
    (β : V [⋀^Fin q]→ₗ[ℝ] ℝ) :
    V [⋀^Fin (p + q)]→ₗ[ℝ] ℝ :=
  ((LinearMap.mul' ℝ ℝ).compAlternatingMap (α.domCoprod β)).domDomCongr finSumFinEquiv

theorem altWedge_def {p q : ℕ} (α : V [⋀^Fin p]→ₗ[ℝ] ℝ) (β : V [⋀^Fin q]→ₗ[ℝ] ℝ) :
    altWedge α β =
      ((LinearMap.mul' ℝ ℝ).compAlternatingMap (α.domCoprod β)).domDomCongr finSumFinEquiv := rfl

/-- The `n`-th exterior power `ω^n : V [⋀^Fin (2 * n)]→ₗ[ℝ] ℝ` of a 2-form `ω`. -/
@[expose] noncomputable def altWedgePow (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) :
    (n : ℕ) → V [⋀^Fin (2 * n)]→ₗ[ℝ] ℝ
  | 0 => AlternatingMap.constOfIsEmpty ℝ V (Fin 0) 1
  | n + 1 => altWedge (altWedgePow ω n) ω

@[simp, grind =] theorem altWedgePow_zero_apply (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (v : Fin 0 → V) :
    altWedgePow ω 0 v = 1 := rfl

theorem altWedgePow_succ (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (n : ℕ) :
    altWedgePow ω (n + 1) = altWedge (altWedgePow ω n) ω := rfl

private def toContAlt [TopologicalSpace V] [DiscreteTopology V] {k : ℕ}
    (α : V [⋀^Fin k]→ₗ[ℝ] ℝ) : V [⋀^Fin k]→L[ℝ] ℝ :=
  { toContinuousMultilinearMap := ⟨α.toMultilinearMap, continuous_of_discreteTopology⟩
    map_eq_zero_of_eq' := α.map_eq_zero_of_eq' }

private lemma altWedge_eq_pairedWedge_discrete {p q : ℕ} [TopologicalSpace V] [DiscreteTopology V]
    (α : V [⋀^Fin p]→ₗ[ℝ] ℝ) (β : V [⋀^Fin q]→ₗ[ℝ] ℝ) :
    altWedge α β = (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (toContAlt α) (toContAlt β)).toAlternatingMap := by
  have hmul : ContinuousAlternatingMap.pairingLinear (ContinuousLinearMap.mul ℝ ℝ) =
      LinearMap.mul' ℝ ℝ :=
    TensorProduct.ext' fun a b ↦ by simp [ContinuousAlternatingMap.pairingLinear_tmul]
  rw [ContinuousAlternatingMap.pairedWedge_toAlternatingMap,
    ContinuousAlternatingMap.wedgeWithUnalternated_def, hmul,
    LinearMap.compMultilinearMap_alternatization, MultilinearMap.alternatization_domDomCongr,
    MultilinearMap.domCoprod_alternatization_eq, Fintype.card_fin, Fintype.card_fin,
    AlternatingMap.domDomCongr_smul, LinearMap.compAlternatingMap_smul]
  change altWedge α β =
    ((p.factorial : ℝ) * (q.factorial : ℝ))⁻¹ • ((p.factorial * q.factorial : ℕ) • altWedge α β)
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_mul,
    inv_mul_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q))), one_smul]

private lemma altWedgePow_eq_wedgePow_discrete [TopologicalSpace V] [DiscreteTopology V]
    (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (n : ℕ) :
    altWedgePow ω n = (ContinuousAlternatingMap.wedgePow (toContAlt ω) n).toAlternatingMap := by
  induction n with
  | zero =>
    ext v; exact (altWedgePow_zero_apply ω v).trans
      (ContinuousAlternatingMap.wedgePow_zero_apply (toContAlt ω) v).symm
  | succ n ih =>
    rw [altWedgePow_succ, ContinuousAlternatingMap.wedgePow_succ, altWedge_eq_pairedWedge_discrete]
    congr 1; rw [ih]; rfl

namespace ParacontactMetric
variable (S : ParacontactMetric V)

/-- The contact 1-form `η` viewed as an alternating 1-form `V [⋀^Fin 1]→ₗ[ℝ] ℝ`. -/
@[expose] def etaAltForm : V [⋀^Fin 1]→ₗ[ℝ] ℝ := AlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) S.η

theorem etaAltForm_def : S.etaAltForm = AlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) S.η := rfl

@[simp, grind =] theorem etaAltForm_apply (v : Fin 1 → V) : S.etaAltForm v = S.η (v 0) := rfl

/-- The top contact alternating `(2 * n + 1)`-form `η ∧ Φ^n : V [⋀^Fin (2 * n + 1)]→ₗ[ℝ] ℝ`
constructed via `AlternatingMap.domCoprod`. -/
@[expose] noncomputable def etaWedgePhiPow (n : ℕ) : V [⋀^Fin (2 * n + 1)]→ₗ[ℝ] ℝ :=
  (altWedge S.etaAltForm (altWedgePow S.fundamentalAltForm n)).domDomCongr
    (finCongr (Nat.add_comm 1 (2 * n)))

theorem etaWedgePhiPow_def (n : ℕ) :
    S.etaWedgePhiPow n = (altWedge S.etaAltForm (altWedgePow S.fundamentalAltForm n)).domDomCongr
      (finCongr (Nat.add_comm 1 (2 * n))) := rfl

/-- Exact evaluation of the contact volume form `η ∧ Φ^n` on an interleaved Artin frame tuple:
`(η ∧ Φ^n)(ξ, E_0^+, E_0^-, ..., E_{n-1}^+, E_{n-1}^-) = (-1)^n * n!`. -/
theorem etaWedgePhiPow_artinInterleavedVec {S : ParacontactMetric V} {n : ℕ}
    {EPos ENeg : Fin n → V} (hA : S.IsArtinFrame EPos ENeg) :
    S.etaWedgePhiPow n (artinInterleavedVec S.ξ EPos ENeg) = (-1 : ℝ) ^ n * (n.factorial : ℝ) := by
  let _ : TopologicalSpace V := ⊥; have _ : DiscreteTopology V := ⟨rfl⟩
  let ηc := toContAlt S.etaAltForm; let Φc := toContAlt S.fundamentalAltForm
  let b : Fin n × Fin 2 → V := fun p ↦ if p.2 = 0 then EPos p.1 else ENeg p.1
  let w : Fin (2 * n) → V := fun r ↦ b (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) r))
  have hηw : ∀ r : Fin (2 * n), ηc ![w r] = 0 := fun r ↦ by
    change S.η (w r) = 0; dsimp only [w, b]; split_ifs; exacts [hA.η_ePos _, hA.η_eNeg _]
  have hcomp : S.etaWedgePhiPow n (Matrix.vecCons S.ξ w) =
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ ηc (Φc.wedgePow n)
        (Matrix.vecCons S.ξ w ∘ Fin.cast (Nat.add_comm 1 (2 * n))) := by
    rw [etaWedgePhiPow_def, AlternatingMap.domDomCongr_apply,
      altWedge_eq_pairedWedge_discrete, altWedgePow_eq_wedgePow_discrete]; rfl
  change S.etaWedgePhiPow n (Matrix.vecCons S.ξ w) = _
  rw [hcomp, ContinuousAlternatingMap.pairedWedge_apply_vecCons_of_forall
    (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ ηc
    (Φc.wedgePow n) S.ξ w hηw]
  have hpow : (-Φc).wedgePow n w = (n.factorial : ℝ) :=
    ContinuousAlternatingMap.wedgePow_apply_finProdFinEquiv (-Φc) b
      (fun i j ↦ by change -(S.g (EPos i) (S.φ (EPos j))) = 0; simp [hA.φ_ePos, hA.g_ePos_ePos])
      (fun i j ↦ by change -(S.g (EPos i) (S.φ (ENeg j))) = if i = j then 1 else 0
                    simp [hA.φ_eNeg, hA.g_ePos_eNeg])
  have hneg : (-Φc).wedgePow n = ((-1 : ℝ) ^ n) • Φc.wedgePow n := by
    simpa [neg_one_smul] using ContinuousAlternatingMap.wedgePow_smul (-1 : ℝ) Φc n
  have h1 : ((-1 : ℝ) ^ n) * (Φc.wedgePow n w) = (n.factorial : ℝ) := by
    have := congrArg (fun f : V [⋀^Fin (2 * n)]→L[ℝ] ℝ ↦ f w) hneg
    rw [hpow] at this; simpa [smul_apply] using this.symm
  have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  have hΦw : Φc.wedgePow n w = (-1 : ℝ) ^ n * (n.factorial : ℝ) := by
    rw [show Φc.wedgePow n w = (-1 : ℝ) ^ n * (((-1 : ℝ) ^ n) * Φc.wedgePow n w) by
      rw [← mul_assoc, hsq, one_mul], h1]
  simp [show ηc ![S.ξ] = 1 from S.η_ξ, hΦw]

/-- Under any Artin frame, the contact volume form `η ∧ Φ^n` is nonzero. -/
theorem etaWedgePhiPow_ne_zero_of_isArtinFrame {S : ParacontactMetric V} {n : ℕ}
    {EPos ENeg : Fin n → V} (hA : S.IsArtinFrame EPos ENeg) : S.etaWedgePhiPow n ≠ 0 := by
  intro h0; have hev := etaWedgePhiPow_artinInterleavedVec hA; rw [h0, zero_apply] at hev
  exact (mul_ne_zero (pow_ne_zero n (by norm_num))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))) hev.symm

/-- On any `(2n + 1)`-dimensional almost paracontact metric space, `η ∧ Φ^n ≠ 0`. -/
theorem etaWedgePhiPow_ne_zero [FiniteDimensional ℝ V] {n : ℕ}
    (hdim : Module.finrank ℝ V = 2 * n + 1) : S.etaWedgePhiPow n ≠ 0 :=
  let ⟨_, _, hA⟩ := S.exists_isArtinFrame hdim; etaWedgePhiPow_ne_zero_of_isArtinFrame hA

end ParacontactMetric
end ContactVolume

/-! ### Pointwise `D`-homothety -/

namespace ParacontactMetric
section DHomothety
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (S : ParacontactMetric V)

private lemma isSymm_dHomothety_g (α : ℝ) :
    (α • S.g + (α * (α - 1)) • (S.η.smulRight S.η)).IsSymm := ⟨fun u v ↦ by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    smul_eq_mul, S.g_comm u v]; ring⟩

/-- The pointwise `D`-homothety of an almost paracontact metric structure `(φ, ξ, η, g)` by a
nonzero real parameter `α ≠ 0`: `(φ, α⁻¹ • ξ, α • η, α • g + α * (α - 1) • (η ⊗ η))`. -/
@[expose] noncomputable def dHomothety (α : ℝ) (hα : α ≠ 0) : ParacontactMetric V where
  φ := S.φ
  ξ := α⁻¹ • S.ξ
  η := α • S.η
  η_ξ := by simp [inv_mul_cancel₀ hα]
  φ_apply_φ v := by
    rw [S.φ_apply_φ, LinearMap.smul_apply, smul_eq_mul, smul_smul,
      show α * S.η v * α⁻¹ = S.η v by field_simp]
  g := α • S.g + (α * (α - 1)) • (S.η.smulRight S.η)
  g_symm := by exact isSymm_dHomothety_g S α
  g_nondegenerate := by
    refine (isSymm_dHomothety_g S α).isRefl.nondegenerate_iff_separatingLeft.mpr fun u hu ↦ ?_
    have hξ : S.η u = 0 := by
      have h0 := hu S.ξ
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
        smul_eq_mul, S.g_ξ_right, S.η_ξ, mul_one] at h0
      exact (mul_eq_zero.mp (by linarith : α * α * S.η u = 0)).resolve_left (mul_ne_zero hα hα)
    refine S.g_nondegenerate.1 u fun v ↦ ?_
    have h0 := hu v
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
      smul_eq_mul, hξ, mul_zero, zero_mul, add_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left hα
  g_φ_φ u v := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
      smul_eq_mul, S.η_φ, mul_zero, add_zero, S.g_φ_φ]; ring

theorem dHomothety_g (α : ℝ) (hα : α ≠ 0) :
    (S.dHomothety α hα).g = α • S.g + (α * (α - 1)) • (S.η.smulRight S.η) := rfl

@[simp, grind =] theorem dHomothety_φ (α : ℝ) (hα : α ≠ 0) : (S.dHomothety α hα).φ = S.φ := rfl

@[simp, grind =] theorem dHomothety_ξ (α : ℝ) (hα : α ≠ 0) :
    (S.dHomothety α hα).ξ = α⁻¹ • S.ξ := rfl

@[simp, grind =] theorem dHomothety_η (α : ℝ) (hα : α ≠ 0) :
    (S.dHomothety α hα).η = α • S.η := rfl

@[simp, grind =] theorem dHomothety_g_apply (α : ℝ) (hα : α ≠ 0) (u v : V) :
    (S.dHomothety α hα).g u v = α * S.g u v + α * (α - 1) * (S.η u * S.η v) := by
  simp [dHomothety, mul_assoc]

/-- The `D`-homothety at `α = 1` is the identity transformation. -/
theorem dHomothety_one : S.dHomothety 1 one_ne_zero = S := by ext v <;> simp

/-- Composition of two `D`-homotheties multiplies their parameters. -/
theorem dHomothety_dHomothety {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    (S.dHomothety α hα).dHomothety β hβ = S.dHomothety (β * α) (mul_ne_zero hβ hα) := by
  ext u v
  · rfl
  · simp [smul_smul, mul_inv_rev, mul_comm]
  · simp [mul_assoc]
  · simp only [dHomothety_g_apply, dHomothety_η, LinearMap.smul_apply, smul_eq_mul]; ring

/-- The fundamental 2-form scales linearly under `D`-homothety: `Φ' = α • Φ`. -/
theorem fundamentalForm_dHomothety (α : ℝ) (hα : α ≠ 0) :
    (S.dHomothety α hα).fundamentalForm = α • S.fundamentalForm := by
  ext u v; simp [fundamentalForm_apply, S.η_φ]

end DHomothety
end ParacontactMetric

/-! ### Standard flat `(2n + 1)`-dimensional model and witnesses -/

section StandardModel
variable (n : ℕ)

/-- The standard hyperbolic-signature bilinear form
`g((t₁, x₁, y₁), (t₂, x₂, y₂)) = t₁ * t₂ + ∑ i, (x₁ i * y₂ i + y₁ i * x₂ i)` on
`ℝ × (Fin n → ℝ) × (Fin n → ℝ)`. -/
@[expose] def stdMetricForm : LinearMap.BilinForm ℝ (ℝ × (Fin n → ℝ) × (Fin n → ℝ)) :=
  let t : (ℝ × (Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] ℝ := LinearMap.fst ℝ _ _
  let x (i : Fin n) : (ℝ × (Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] ℝ :=
    (LinearMap.proj i).comp ((LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _))
  let y (i : Fin n) : (ℝ × (Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] ℝ :=
    (LinearMap.proj i).comp ((LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _))
  t.smulRight t + ∑ i : Fin n, ((x i).smulRight (y i) + (y i).smulRight (x i))

@[simp, grind =] theorem stdMetricForm_apply (u v : ℝ × (Fin n → ℝ) × (Fin n → ℝ)) :
    stdMetricForm n u v =
      u.1 * v.1 + ∑ i : Fin n, (u.2.1 i * v.2.2 i + u.2.2 i * v.2.1 i) := by
  simp [stdMetricForm, LinearMap.sum_apply, smul_eq_mul]

private lemma isSymm_stdMetricForm : (stdMetricForm n).IsSymm := ⟨fun u v ↦ by
  simp only [stdMetricForm_apply]
  exact congrArg₂ (· + ·) (mul_comm _ _) (Finset.sum_congr rfl fun i _ ↦ by ring)⟩

/-- The standard flat `(2n + 1)`-dimensional almost paracontact metric structure on
`ℝ × (Fin n → ℝ) × (Fin n → ℝ)` in hyperbolic Artin coordinates `(t, x, y)`. -/
@[expose] def stdParacontactMetric : ParacontactMetric (ℝ × (Fin n → ℝ) × (Fin n → ℝ)) where
  φ :=
    { toFun := fun v ↦ (0, v.2.1, -v.2.2)
      map_add' := fun u v ↦ by ext <;> simp; ring
      map_smul' := fun r v ↦ by ext <;> simp [smul_neg] }
  ξ := (1, 0, 0)
  η := LinearMap.fst ℝ ℝ ((Fin n → ℝ) × (Fin n → ℝ))
  η_ξ := rfl
  φ_apply_φ v := by ext <;> simp
  g := stdMetricForm n
  g_symm := by exact isSymm_stdMetricForm n
  g_nondegenerate := by
    refine (isSymm_stdMetricForm n).isRefl.nondegenerate_iff_separatingLeft.mpr fun u hu ↦ ?_
    refine Prod.ext ?_ (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
    · simpa using hu (1, 0, 0)
    · simpa [Pi.single_apply, Finset.sum_ite_eq'] using hu (0, 0, Pi.single i 1)
    · simpa [Pi.single_apply, Finset.sum_ite_eq'] using hu (0, Pi.single i 1, 0)
  g_φ_φ u v := by
    simp only [stdMetricForm_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.fst_apply,
      zero_mul, zero_add, Pi.neg_apply, mul_neg, neg_mul, ← neg_add, Finset.sum_neg_distrib]; ring

@[simp, grind =] theorem stdParacontactMetric_ξ : (stdParacontactMetric n).ξ = (1, 0, 0) := rfl

@[simp, grind =] theorem stdParacontactMetric_η_apply (v : ℝ × (Fin n → ℝ) × (Fin n → ℝ)) :
    (stdParacontactMetric n).η v = v.1 := rfl

@[simp, grind =] theorem stdParacontactMetric_φ_apply (v : ℝ × (Fin n → ℝ) × (Fin n → ℝ)) :
    (stdParacontactMetric n).φ v = (0, v.2.1, -v.2.2) := rfl

@[simp, grind =] theorem stdParacontactMetric_g :
    (stdParacontactMetric n).g = stdMetricForm n := rfl

private lemma finrank_stdCarrier :
    Module.finrank ℝ (ℝ × (Fin n → ℝ) × (Fin n → ℝ)) = 2 * n + 1 := by
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]; omega

/-- Standard positive null Artin basis vector `e_i^+ = (0, δ_i, 0)` on the flat model. -/
@[expose] def stdArtinEPos (i : Fin n) : ℝ × (Fin n → ℝ) × (Fin n → ℝ) := (0, Pi.single i 1, 0)

@[simp, grind =] theorem stdArtinEPos_fst (i : Fin n) : (stdArtinEPos n i).1 = 0 := rfl

@[simp, grind =] theorem stdArtinEPos_snd_fst (i : Fin n) :
    (stdArtinEPos n i).2.1 = Pi.single i 1 := rfl

@[simp, grind =] theorem stdArtinEPos_snd_snd (i : Fin n) : (stdArtinEPos n i).2.2 = 0 := rfl

/-- Standard negative null Artin basis vector `e_i^- = (0, 0, δ_i)` on the flat model. -/
@[expose] def stdArtinENeg (i : Fin n) : ℝ × (Fin n → ℝ) × (Fin n → ℝ) := (0, 0, Pi.single i 1)

@[simp, grind =] theorem stdArtinENeg_fst (i : Fin n) : (stdArtinENeg n i).1 = 0 := rfl

@[simp, grind =] theorem stdArtinENeg_snd_fst (i : Fin n) : (stdArtinENeg n i).2.1 = 0 := rfl

@[simp, grind =] theorem stdArtinENeg_snd_snd (i : Fin n) :
    (stdArtinENeg n i).2.2 = Pi.single i 1 := rfl

/-- The standard pair `(stdArtinEPos n, stdArtinENeg n)` is an Artin frame for every `n : ℕ`. -/
theorem stdArtin_isArtinFrame :
    (stdParacontactMetric n).IsArtinFrame (stdArtinEPos n) (stdArtinENeg n) :=
  ParacontactMetric.IsArtinFrame.of_finrank (finrank_stdCarrier n)
    (fun i ↦ by ext <;> simp [stdArtinEPos]) (fun i ↦ by ext <;> simp [stdArtinENeg])
    fun i j ↦ by simp [Pi.single_apply, eq_comm]

/-- Sylvester signature of the standard flat model: `sigPos = n + 1`. -/
theorem stdParacontactMetric_sigPos :
    sigPos (stdParacontactMetric n).g.toQuadraticMap = n + 1 :=
  (stdParacontactMetric n).sigPos_g (finrank_stdCarrier n)

/-- Sylvester signature of the standard flat model: `sigNeg = n`. -/
theorem stdParacontactMetric_sigNeg :
    sigNeg (stdParacontactMetric n).g.toQuadraticMap = n :=
  (stdParacontactMetric n).sigNeg_g (finrank_stdCarrier n)

/-- Non-vanishing of the contact volume form `η ∧ Φ^n` on the standard flat model. -/
theorem stdParacontactMetric_etaWedgePhiPow_ne_zero :
    (stdParacontactMetric n).etaWedgePhiPow n ≠ 0 :=
  (stdParacontactMetric n).etaWedgePhiPow_ne_zero (finrank_stdCarrier n)

/-- Swapping the positive and negative standard Artin vectors violates `φ (EPos i) = EPos i`
whenever `0 < n`, so `(stdArtinENeg n, stdArtinEPos n)` is not an Artin frame. -/
theorem not_isArtinFrame_swapped_std {n : ℕ} (hn : 0 < n) :
    ¬ (stdParacontactMetric n).IsArtinFrame (stdArtinENeg n) (stdArtinEPos n) := by
  intro hA
  have h0 := congrArg (fun v : ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ v.2.2 ⟨0, hn⟩)
    (hA.φ_ePos ⟨0, hn⟩)
  simp [stdArtinENeg] at h0; norm_num at h0

end StandardModel

section Witnesses

-- Non-degenerate 3D (`n = 1`) and 5D (`n = 2`) instantiations of signature and volume form.
example :
    sigPos (stdParacontactMetric 1).g.toQuadraticMap = 2 ∧
      sigNeg (stdParacontactMetric 1).g.toQuadraticMap = 1 ∧
      (stdParacontactMetric 1).etaWedgePhiPow 1 ≠ 0 :=
  ⟨stdParacontactMetric_sigPos 1, stdParacontactMetric_sigNeg 1,
    stdParacontactMetric_etaWedgePhiPow_ne_zero 1⟩

example :
    sigPos (stdParacontactMetric 2).g.toQuadraticMap = 3 ∧
      sigNeg (stdParacontactMetric 2).g.toQuadraticMap = 2 ∧
      (stdParacontactMetric 2).etaWedgePhiPow 2 ≠ 0 :=
  ⟨stdParacontactMetric_sigPos 2, stdParacontactMetric_sigNeg 2,
    stdParacontactMetric_etaWedgePhiPow_ne_zero 2⟩

-- Sharpness for `n ≥ 2`: shearing `E_1^+ = e_0^+ + e_1^+` preserves the eigenvector equations,
-- diagonal normalization `g(E_i^+, E_i^-) = 1`, and spanning, yet fails off-diagonal
-- orthogonality `g(E_1^+, e_0^-) = 1 ≠ 0` and hence is not an Artin frame.
example {n : ℕ} (hn : 2 ≤ n) :
    ∃ EPos : Fin n → ℝ × (Fin n → ℝ) × (Fin n → ℝ),
      (∀ i, (stdParacontactMetric n).φ (EPos i) = EPos i) ∧
        (∀ i, (stdParacontactMetric n).g (EPos i) (stdArtinENeg n i) = 1) ∧
        Submodule.span ℝ ({(stdParacontactMetric n).ξ} ∪ Set.range EPos ∪
          Set.range (stdArtinENeg n)) = ⊤ ∧
        ¬ (stdParacontactMetric n).IsArtinFrame EPos (stdArtinENeg n) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i1 ≠ i0 := by intro h; have hval := congrArg Fin.val h; simp [i0, i1] at hval
  let EPos : Fin n → ℝ × (Fin n → ℝ) × (Fin n → ℝ) := fun i ↦
    if i = i1 then stdArtinEPos n i0 + stdArtinEPos n i1 else stdArtinEPos n i
  have hstd := stdArtin_isArtinFrame n
  refine ⟨EPos, fun i ↦ ?_, fun i ↦ ?_, eq_top_iff.mpr (le_trans hstd.span_eq_top.ge
    (Submodule.span_le.mpr ?_)), fun hA ↦ ?_⟩
  · dsimp only [EPos]; split_ifs
    · simp [map_add, hstd.φ_ePos]
    · exact hstd.φ_ePos i
  · dsimp only [EPos]; split_ifs with hi
    · rw [hi, map_add, LinearMap.add_apply, hstd.g_ePos_eNeg_of_ne hne.symm,
        hstd.g_ePos_eNeg_self, zero_add]
    · exact hstd.g_ePos_eNeg_self i
  · rintro v ((rfl | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact Submodule.subset_span (Or.inl (Or.inl rfl))
    · by_cases hi : i = i1
      · subst hi
        have h0mem : stdArtinEPos n i0 ∈ Submodule.span ℝ ({(stdParacontactMetric n).ξ} ∪
            Set.range EPos ∪ Set.range (stdArtinENeg n)) := by
          refine Submodule.subset_span (Or.inl (Or.inr ⟨i0, ?_⟩))
          simp [EPos, hne.symm]
        have h1mem : stdArtinEPos n i0 + stdArtinEPos n i1 ∈
            Submodule.span ℝ ({(stdParacontactMetric n).ξ} ∪ Set.range EPos ∪
              Set.range (stdArtinENeg n)) := by
          refine Submodule.subset_span (Or.inl (Or.inr ⟨i1, ?_⟩))
          simp [EPos]
        simpa using Submodule.sub_mem _ h1mem h0mem
      · exact Submodule.subset_span (Or.inl (Or.inr ⟨i, by simp [EPos, hi]⟩))
    · exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
  · have h10 : (stdParacontactMetric n).g (EPos i1) (stdArtinENeg n i0) = 1 := by
      simp only [EPos, ↓reduceIte, map_add, LinearMap.add_apply, hstd.g_ePos_eNeg_self,
        hstd.g_ePos_eNeg_of_ne hne, add_zero]
    linarith [h10, hA.g_ePos_eNeg_of_ne hne]

end Witnesses
end TauCeti
