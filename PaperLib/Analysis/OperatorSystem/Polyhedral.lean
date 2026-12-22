module

public import PaperLib.Analysis.OperatorSystem.Basic
public import PaperLib.Analysis.OperatorSystem.MatrixIsometry
public import PaperLib.Optimization.Conic.FinitelyGenerated

import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Polyhedral Cones, Simplicial Cones, and Facet Block-Splitting

This module develops the polyhedral and simplicial structure theory for regular convex cones on
`EuclideanSpace ℝ (Fin d)` and the facet block-splitting theorem for spectrahedral cones:

1. **Polyhedral and simplicial cones**: `ProperCone.IsPolyhedralCone` (finite halfspace
   intersection) and `ProperCone.IsSimplexCone` (linear preimage of the nonnegative orthant),
   Weyl–Minkowski finite-generation characterization
   (`ProperCone.isPolyhedralCone_iff_exists_fgSpan`) and duality
   (`ProperCone.isPolyhedralCone_dual_iff`), simplicial basis characterization
   (`ProperCone.isSimplexCone_iff_exists_basis`) and duality (`ProperCone.isSimplexCone_dual_iff`),
   the planar classification `ProperCone.isSimplexCone_of_isPolyhedralCone_of_le_two` for `d ≤ 2`,
   irredundant normalized ray generation with exposing dual functionals
   (`ProperCone.exists_minimal_normalized_fgSpan`), and existence of disjoint exposed faces of
   dimension at least two on non-simplicial polyhedral cones
   (`ProperCone.exists_disjoint_rank_two_face`).
2. **Bhardwaj–Rostalski–Sanyal facet block-splitting**:
   `Matrix.exists_unitary_blockDiagSplit_of_facet` and `Matrix.exists_blockDiagSplit_of_facet`,
   splitting off a `1 × 1` common-eigenvector block along any `(d - 1)`-dimensional facet of a
   regular spectrahedral cone.

## Main declarations

- `ProperCone.IsPolyhedralCone`, `ProperCone.IsSimplexCone`,
  `ProperCone.IsSimplexCone.isRegular`, `ProperCone.IsSimplexCone.isPolyhedralCone`,
  `ProperCone.isPolyhedralCone_iff_exists_fgSpan`, `ProperCone.isPolyhedralCone_dual_iff`,
  `ProperCone.isSimplexCone_dual_iff`, `ProperCone.isSimplexCone_iff_exists_basis`,
  `ProperCone.isSimplexCone_of_isPolyhedralCone_of_le_two`,
  `ProperCone.exists_minimal_normalized_fgSpan`, `ProperCone.exists_disjoint_rank_two_face`.
- `Matrix.exists_unitary_blockDiagSplit_of_facet`, `Matrix.exists_blockDiagSplit_of_facet`.

## References

* Martin Berger, Tom Drescher, Tim Netzer, *Classifying linear matrix inequalities via abstract
  operator systems*, arXiv:2301.11054 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Kronecker Matrix
  OperatorSystemOrder Topology

/-! ### Polyhedral and Simplicial Cones on `EuclideanSpace ℝ (Fin d)` -/

namespace ProperCone

section PolyhedralSimplex

/-- A proper cone `C ⊆ EuclideanSpace ℝ (Fin d)` is *polyhedral* if it is the intersection of
finitely many closed homogeneous halfspaces `{x | 0 ≤ inner ℝ (f j) x}`. -/
@[expose] def IsPolyhedralCone {d : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (k : ℕ) (f : Fin k → EuclideanSpace ℝ (Fin d)), ∀ x : EuclideanSpace ℝ (Fin d),
    x ∈ C ↔ ∀ j : Fin k, 0 ≤ inner ℝ (f j) x

/-- Definitional equality for `ProperCone.IsPolyhedralCone`. -/
lemma isPolyhedralCone_def {d : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin d))) :
    C.IsPolyhedralCone = ∃ (k : ℕ) (f : Fin k → EuclideanSpace ℝ (Fin d)),
      ∀ x : EuclideanSpace ℝ (Fin d), x ∈ C ↔ ∀ j : Fin k, 0 ≤ inner ℝ (f j) x := rfl

/-- Characterization of `ProperCone.IsPolyhedralCone`. -/
@[simp, grind =] lemma isPolyhedralCone_iff {d : ℕ}
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin d))) :
    C.IsPolyhedralCone ↔ ∃ (k : ℕ) (f : Fin k → EuclideanSpace ℝ (Fin d)),
      ∀ x : EuclideanSpace ℝ (Fin d), x ∈ C ↔ ∀ j : Fin k, 0 ≤ inner ℝ (f j) x := .rfl

/-- A proper cone `C ⊆ EuclideanSpace ℝ (Fin d)` is a *simplex cone* if it is the preimage of the
nonnegative orthant `ProperCone.nonnegOrthant (Fin d)` under a continuous `ℝ`-linear equivalence. -/
@[expose] def IsSimplexCone {d : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d),
    C = (ProperCone.nonnegOrthant (Fin d)).comap e.toContinuousLinearMap

/-- Definitional equality for `ProperCone.IsSimplexCone`. -/
lemma isSimplexCone_def {d : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin d))) :
    C.IsSimplexCone = ∃ e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d),
      C = (ProperCone.nonnegOrthant (Fin d)).comap e.toContinuousLinearMap := rfl

/-- Characterization of `ProperCone.IsSimplexCone`. -/
@[simp, grind =] lemma isSimplexCone_iff {d : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin d))) :
    C.IsSimplexCone ↔ ∃ e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d),
      C = (ProperCone.nonnegOrthant (Fin d)).comap e.toContinuousLinearMap := .rfl

/-- Every simplex cone in `EuclideanSpace ℝ (Fin d)` is regular. -/
theorem IsSimplexCone.isRegular {d : ℕ} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin d))}
    (hC : C.IsSimplexCone) : C.IsRegular := by
  obtain ⟨e, rfl⟩ := hC
  refine ⟨(isRegular_nonnegOrthant (Fin d)).isSalient.comap_of_injective e.injective, ?_⟩
  obtain ⟨u, hu⟩ := (isRegular_nonnegOrthant (Fin d)).isSolid
  refine ⟨e.symm u, ?_⟩
  let he := e.toHomeomorph
  have hpre : ((nonnegOrthant (Fin d)).comap e.toContinuousLinearMap :
      Set (EuclideanSpace ℝ (Fin d))) = he ⁻¹' (nonnegOrthant (Fin d) : Set _) := rfl
  rw [hpre, ← he.preimage_interior, Set.mem_preimage]
  simpa [he] using hu

/-- Every simplex cone in `EuclideanSpace ℝ (Fin d)` is polyhedral. -/
theorem IsSimplexCone.isPolyhedralCone {d : ℕ} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin d))}
    (hC : C.IsSimplexCone) : C.IsPolyhedralCone := by
  obtain ⟨e, rfl⟩ := hC
  refine ⟨d, fun j ↦ e.toContinuousLinearMap.adjoint (EuclideanSpace.single j (1 : ℝ)), fun x ↦ ?_⟩
  rw [mem_comap, mem_nonnegOrthant_iff]
  refine forall_congr' fun j ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearEquiv.coe_coe,
    PiLp.inner_apply, Finset.sum_eq_single j]
  · simp [RCLike.inner_apply]
  · intro i _ hi; simp [hi]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

private lemma isPolyhedralCone_iff_fg {d : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin d))) :
    C.IsPolyhedralCone ↔ (C : PointedCone ℝ (EuclideanSpace ℝ (Fin d))).FG := by
  classical
  constructor
  · rintro ⟨k, f, hf⟩
    let s : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image f
    have hdual : PointedCone.dual (innerₗ (EuclideanSpace ℝ (Fin d))) (s : Set _) =
        (C : PointedCone ℝ (EuclideanSpace ℝ (Fin d))) := by
      ext x
      change (∀ ⦃x_1⦄, x_1 ∈ (s : Set (EuclideanSpace ℝ (Fin d))) → 0 ≤ inner ℝ x_1 x) ↔ x ∈ C
      rw [hf x]
      simp [s]
    have hdualfg : (C : PointedCone ℝ (EuclideanSpace ℝ (Fin d))).DualFG
        (innerₗ (EuclideanSpace ℝ (Fin d))) := ⟨s, hdual⟩
    exact hdualfg.fg
  · intro hfg
    obtain ⟨s, hs⟩ := hfg.cone_dualFG
    let e := s.equivFin
    let f : Fin s.card → EuclideanSpace ℝ (Fin d) :=
      fun j ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        (e.symm j).val.toContinuousLinearMap
    refine ⟨s.card, f, fun x ↦ ?_⟩
    have hmem : x ∈ (C : PointedCone ℝ (EuclideanSpace ℝ (Fin d))) ↔
        x ∈ PointedCone.dual (LinearMap.id :
          Module.Dual ℝ (EuclideanSpace ℝ (Fin d)) →ₗ[ℝ]
            Module.Dual ℝ (EuclideanSpace ℝ (Fin d))) (s : Set _) := by rw [hs]
    change x ∈ (C : PointedCone ℝ (EuclideanSpace ℝ (Fin d))) ↔ _
    rw [hmem, PointedCone.mem_dual]
    refine ⟨fun h j ↦ ?_, fun h φ hφ ↦ ?_⟩
    · have h0 := h (e.symm j).property
      simpa [f, InnerProductSpace.toDual_symm_apply] using h0
    · have h0 := h (e ⟨φ, hφ⟩)
      simpa [f, InnerProductSpace.toDual_symm_apply, e] using h0

/-- Weyl–Minkowski finite-generation characterization: a proper cone in `EuclideanSpace ℝ (Fin d)`
is polyhedral if and only if it is the finite conic hull `ProperCone.fgSpan g` of finitely many
generators. -/
theorem isPolyhedralCone_iff_exists_fgSpan {d : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin d))) :
    C.IsPolyhedralCone ↔ ∃ (m : ℕ) (g : Fin m → EuclideanSpace ℝ (Fin d)), C = fgSpan g := by
  classical
  rw [isPolyhedralCone_iff_fg]
  constructor
  · intro ⟨s, hs⟩
    let e := s.equivFin
    let g : Fin s.card → EuclideanSpace ℝ (Fin d) := fun j ↦ (e.symm j).val
    refine ⟨s.card, g, ProperCone.ext fun x ↦ ?_⟩
    change x ∈ (C : PointedCone ℝ (EuclideanSpace ℝ (Fin d))) ↔ x ∈ fgSpan g
    rw [← hs, fgSpan_def, mem_ofFG_iff]
    have hrange : Set.range g = (s : Set (EuclideanSpace ℝ (Fin d))) := by
      ext y; simp only [Set.mem_range, Finset.mem_coe, g]
      exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e.symm j).property, fun hy ↦ ⟨e ⟨y, hy⟩, by simp [e]⟩⟩
    rw [hrange]
  · rintro ⟨m, g, rfl⟩
    rw [fgSpan_def, ofFG_def]
    exact Submodule.fg_span (Set.finite_range g)

/-- **Farkas / Weyl–Minkowski polyhedral duality**: the inner dual cone of a proper cone in
`EuclideanSpace ℝ (Fin d)` is polyhedral if and only if the cone itself is polyhedral. -/
theorem isPolyhedralCone_dual_iff {d : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin d))) :
    (ProperCone.innerDual (C : Set (EuclideanSpace ℝ (Fin d)))).IsPolyhedralCone ↔
      C.IsPolyhedralCone := by
  have hfwd : ∀ K : ProperCone ℝ (EuclideanSpace ℝ (Fin d)),
      K.IsPolyhedralCone →
        (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin d)))).IsPolyhedralCone := by
    rintro K ⟨k, f, hf⟩
    have hK_eq : K = ProperCone.innerDual (fgSpan f : Set (EuclideanSpace ℝ (Fin d))) := by
      ext x; rw [hf x, mem_innerDual_fgSpan_iff]
    have hdual_eq : ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin d))) = fgSpan f := by
      conv_lhs => rw [hK_eq]
      exact ProperCone.innerDual_innerDual (fgSpan f)
    exact (isPolyhedralCone_iff_exists_fgSpan _).mpr ⟨k, f, hdual_eq⟩
  exact ⟨fun h ↦ C.innerDual_innerDual ▸ hfwd _ h, hfwd C⟩

/-- **Simplicial cone duality**: the inner dual cone of a proper cone in
`EuclideanSpace ℝ (Fin d)` is a simplex cone if and only if the cone itself is a simplex cone. -/
theorem isSimplexCone_dual_iff {d : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin d))) :
    (ProperCone.innerDual (C : Set (EuclideanSpace ℝ (Fin d)))).IsSimplexCone ↔
      C.IsSimplexCone := by
  have hfwd : ∀ K : ProperCone ℝ (EuclideanSpace ℝ (Fin d)),
      K.IsSimplexCone →
        (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin d)))).IsSimplexCone := by
    rintro K ⟨e, rfl⟩
    let L₁ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      e.symm.toContinuousLinearMap.adjoint
    let L₂ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      e.toContinuousLinearMap.adjoint
    have h12 : ∀ x, L₁ (L₂ x) = x := fun x ↦ ext_inner_right ℝ fun y ↦ by
      dsimp only [L₁, L₂]
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
      simp
    have h21 : ∀ x, L₂ (L₁ x) = x := fun x ↦ ext_inner_right ℝ fun y ↦ by
      dsimp only [L₁, L₂]
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
      simp
    let e' : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
      { toLinearEquiv :=
          { toFun := L₁, invFun := L₂, map_add' := map_add L₁, map_smul' := map_smul L₁,
            left_inv := h21, right_inv := h12 }
        continuous_toFun := L₁.continuous
        continuous_invFun := L₂.continuous }
    refine ⟨e', ProperCone.ext fun y ↦ ?_⟩
    rw [mem_innerDual, mem_comap, (isSelfDual_nonnegOrthant (Fin d)).mem_iff_forall_inner_nonneg]
    refine ⟨fun h z hz ↦ ?_, fun h x hx ↦ ?_⟩
    · have hex : e.symm z ∈ (nonnegOrthant (Fin d)).comap e.toContinuousLinearMap := by
        rw [mem_comap, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
        exact hz
      have h0 := h hex
      have hadj : inner ℝ (e'.toContinuousLinearMap y) z = inner ℝ (e.symm z) y := by
        change inner ℝ (L₁ y) z = inner ℝ (e.symm z) y
        rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearEquiv.coe_coe, real_inner_comm]
      rwa [hadj]
    · rw [SetLike.mem_coe, mem_comap, ContinuousLinearEquiv.coe_coe] at hx
      have h0 := h (e x) hx
      have hadj : inner ℝ (e'.toContinuousLinearMap y) (e x) = inner ℝ x y := by
        change inner ℝ (L₁ y) (e x) = inner ℝ x y
        rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.symm_apply_apply, real_inner_comm]
      rwa [← hadj]
  exact ⟨fun h ↦ C.innerDual_innerDual ▸ hfwd _ h, hfwd C⟩

/-- Basis characterization: a proper cone in `EuclideanSpace ℝ (Fin d)` is a simplex cone if and
only if it equals `ProperCone.fgSpan b` for an `ℝ`-basis `b : Module.Basis (Fin d) ℝ _`. -/
theorem isSimplexCone_iff_exists_basis {d : ℕ} (C : ProperCone ℝ (EuclideanSpace ℝ (Fin d))) :
    C.IsSimplexCone ↔
      ∃ b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)), C = fgSpan b := by
  constructor
  · rintro ⟨e, rfl⟩
    let b₀ : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    let b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) := b₀.map e.symm.toLinearEquiv
    refine ⟨b, ProperCone.ext fun x ↦ ?_⟩
    rw [mem_comap, mem_nonnegOrthant_iff, mem_fgSpan_iff]
    refine ⟨fun hx ↦ ⟨fun j ↦ (e x).ofLp j, hx, ?_⟩, fun ⟨lam, hlam, hsum⟩ j ↦ ?_⟩
    · have hb_apply (j : Fin d) : b j = e.symm (b₀ j) := rfl
      simp_rw [hb_apply, ← map_smul, ← map_sum]
      have hex : ∑ j : Fin d, (e x).ofLp j • b₀ j = e x := by
        apply (WithLp.ext_iff 2).mpr; ext k
        simp [b₀, Pi.single_apply]
      rw [hex, ContinuousLinearEquiv.symm_apply_apply]
    · rw [← hsum]
      have heb (i : Fin d) : (e (b i)).ofLp j = if i = j then 1 else 0 := by
        change (e (e.symm (b₀ i))).ofLp j = _
        rw [e.apply_symm_apply]
        simp [b₀, eq_comm]
      rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      change 0 ≤ lam i * (e (b i)).ofLp j
      rw [heb i]
      split_ifs <;> simp [hlam i]
  · rintro ⟨b, rfl⟩
    let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      { toFun := fun x ↦ WithLp.toLp 2 (b.repr x)
        map_add' := fun x y ↦ by apply (WithLp.ext_iff 2).mpr; ext j; simp
        map_smul' := fun r x ↦ by apply (WithLp.ext_iff 2).mpr; ext j; simp }
    let Linv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      { toFun := fun y ↦ ∑ j : Fin d, y.ofLp j • b j
        map_add' := fun x y ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r x ↦ by simp [Finset.smul_sum, smul_smul] }
    have hLR : ∀ y, L (Linv y) = y := fun y ↦ by
      apply (WithLp.ext_iff 2).mpr; ext j
      simp [L, Linv, map_sum, map_smul, Finsupp.single_apply]
    have hRL : ∀ x, Linv (L x) = x := fun x ↦ by
      change ∑ j : Fin d, (b.repr x) j • b j = x
      exact b.sum_repr x
    let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
      { toLinearEquiv :=
          { toFun := L, invFun := Linv, map_add' := map_add L, map_smul' := map_smul L,
            left_inv := hRL, right_inv := hLR }
        continuous_toFun := L.toContinuousLinearMap.continuous
        continuous_invFun := Linv.toContinuousLinearMap.continuous }
    refine ⟨e, ProperCone.ext fun x ↦ ?_⟩
    rw [mem_fgSpan_iff, mem_comap, mem_nonnegOrthant_iff]
    refine ⟨fun ⟨lam, hlam, hsum⟩ j ↦ ?_, fun hx ↦ ⟨fun j ↦ (e x).ofLp j, hx, hRL x⟩⟩
    rw [← hsum]
    have hej (i : Fin d) : (e (b i)).ofLp j = if i = j then 1 else 0 := by
      simp [e, L, Finsupp.single_apply, eq_comm]
    simp [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, hej, hlam j]

/-- Every regular polyhedral cone in `EuclideanSpace ℝ (Fin d)` with `d ≤ 2` is a simplex cone. -/
theorem isSimplexCone_of_isPolyhedralCone_of_le_two {d : ℕ}
    {C : ProperCone ℝ (EuclideanSpace ℝ (Fin d))}
    (hC : C.IsRegular) (hpoly : C.IsPolyhedralCone) (hd : d ≤ 2) : C.IsSimplexCone := by
  classical
  obtain ⟨m, g, rfl⟩ := (isPolyhedralCone_iff_exists_fgSpan C).mp hpoly
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · rw [isSimplexCone_iff_exists_basis]
    refine ⟨Module.Basis.empty (EuclideanSpace ℝ (Fin 0)), ?_⟩
    ext x
    rw [Subsingleton.elim (x : EuclideanSpace ℝ (Fin 0)) 0]
    exact ⟨fun _ ↦ (fgSpan _).zero_mem, fun _ ↦ (fgSpan _).zero_mem⟩
  · have hne_bot : (fgSpan g : Set (EuclideanSpace ℝ (Fin d))) ≠ {0} := by
      intro hbot
      have hCbot : fgSpan g = ⊥ := ProperCone.ext fun x ↦ by
        rw [← SetLike.mem_coe, hbot, Set.mem_singleton_iff]; rfl
      obtain ⟨x, hx⟩ := hC.isSolid
      have h0 : x = 0 := by simpa [hbot] using interior_subset hx
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
      let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd_pos⟩ (1 : ℝ)
      have he0_mem : x + (ε / 2) • e0 ∈ (fgSpan g : Set (EuclideanSpace ℝ (Fin d))) := by
        refine hball ?_
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (half_pos hε).le, PiLp.norm_single, norm_one, mul_one]
        exact half_lt_self hε
      rw [hbot, Set.mem_singleton_iff, h0, zero_add, smul_eq_zero] at he0_mem
      rcases he0_mem with hε2 | he0_0
      · linarith
      · have hval := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp ⟨0, hd_pos⟩) he0_0
        simp [e0] at hval
    have hex_nonzero : ∃ j₀ : Fin m, g j₀ ≠ 0 := by
      by_contra hall; push Not at hall
      apply hne_bot; ext x; simp only [SetLike.mem_coe, mem_fgSpan_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨lam, _, hsum⟩ ↦ by simp [hall] at hsum; exact hsum.symm,
        fun hx ↦ ⟨0, fun _ ↦ le_rfl, by simp [hx]⟩⟩
    obtain ⟨j₀, hj₀⟩ := hex_nonzero
    have hd_cases : d = 1 ∨ d = 2 := by omega
    rcases hd_cases with rfl | rfl
    · rw [isSimplexCone_iff_exists_basis]
      have hg0 : (g j₀).ofLp 0 ≠ 0 := fun h0 ↦ hj₀ <| (WithLp.ext_iff 2).mpr (funext fun i ↦ by
        fin_cases i; exact h0)
      let b : Module.Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)) :=
        Module.Basis.ofRepr
          { toFun := fun x ↦ Finsupp.single 0 (x.ofLp 0 / (g j₀).ofLp 0)
            map_add' := fun x y ↦ Finsupp.ext fun i ↦ by fin_cases i; simp [add_div]
            map_smul' := fun r x ↦ Finsupp.ext fun i ↦ by fin_cases i; simp [mul_div_assoc]
            invFun := fun f ↦ (f 0) • g j₀
            left_inv := fun x ↦ by
              apply (WithLp.ext_iff 2).mpr; ext i; fin_cases i
              simp [div_mul_cancel₀ _ hg0]
            right_inv := fun f ↦ Finsupp.ext fun i ↦ by
              fin_cases i; simp [mul_div_cancel_right₀ _ hg0] }
      have hb0 : b 0 = g j₀ := by
        apply (WithLp.ext_iff 2).mpr; ext i; fin_cases i; simp [b]
      refine ⟨b, ProperCone.ext fun x ↦ ?_⟩
      simp only [mem_fgSpan_iff, Fin.sum_univ_one, hb0]
      refine ⟨fun ⟨lam, hlam, hsum⟩ ↦ ?_, fun ⟨c, hc, hsum⟩ ↦
        ⟨fun j ↦ if j = j₀ then c 0 else 0,
          fun j ↦ by dsimp only; split_ifs with hj <;> simp [hc], by simp [hsum]⟩⟩
      let c : ℝ := ∑ j : Fin m, lam j * ((g j).ofLp 0 / (g j₀).ofLp 0)
      have hc_eq : c • g j₀ = x := by
        rw [← hsum]; apply (WithLp.ext_iff 2).mpr; ext i; fin_cases i
        simp [c, Finset.sum_mul, mul_assoc, div_mul_cancel₀ _ hg0]
      refine ⟨fun _ ↦ c, fun _ ↦ ?_, by simpa using hc_eq⟩
      refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (hlam j) ?_
      by_contra hneg; push Not at hneg
      let α : ℝ := -((g j).ofLp 0 / (g j₀).ofLp 0)
      have hα : 0 < α := neg_pos.mpr hneg
      have hneg_mem : -g j₀ ∈ fgSpan g := by
        have heq : -g j₀ = (α⁻¹) • g j := by
          apply (WithLp.ext_iff 2).mpr; ext i; fin_cases i
          have hα_ne : α ≠ 0 := hα.ne'
          have hgj : (g j).ofLp 0 = -α * (g j₀).ofLp 0 := by
            dsimp only [α]; field_simp [hg0]
          simp [hgj, inv_mul_cancel_left₀ hα_ne]
        rw [heq]; exact (fgSpan g).smul_mem (gen_mem_fgSpan g j) (inv_nonneg.mpr hα.le)
      exact hj₀ (hC.isSalient (gen_mem_fgSpan g j₀) hneg_mem)
    · let Sne := {j : Fin m // g j ≠ 0}
      have hSne : Nonempty Sne := ⟨⟨j₀, hj₀⟩⟩
      let u : Sne → EuclideanSpace ℝ (Fin 2) := fun j ↦ ‖g j.val‖⁻¹ • g j.val
      have hu_norm (j : Sne) : ‖u j‖ = 1 := by
        simp only [u, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr j.property)
      have hC_eq_u : fgSpan g = fgSpan u := by
        ext x; simp only [mem_fgSpan_iff]
        refine ⟨fun ⟨lam, hlam, hsum⟩ ↦ ?_, fun ⟨mu, hmu, hsum⟩ ↦ ?_⟩
        · refine ⟨fun j ↦ lam j.val * ‖g j.val‖, fun j ↦ mul_nonneg (hlam j.val)
            (norm_nonneg _), ?_⟩
          have hterm (j : Sne) : (lam j.val * ‖g j.val‖) • u j = lam j.val • g j.val := by
            simp only [u, smul_smul, mul_assoc, mul_inv_cancel₀
                (norm_ne_zero_iff.mpr j.property), mul_one]
          simp_rw [hterm]
          let Sfin := Finset.univ.filter fun j : Fin m ↦ g j ≠ 0
          have hsub : (∑ j : Sne, lam j.val • g j.val) = ∑ j ∈ Sfin, lam j • g j :=
            (Finset.sum_subtype Sfin (fun j ↦ by simp [Sfin]) (fun j ↦ lam j • g j)).symm
          rw [hsub, ← hsum]
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
          have hgj0 : g j = 0 := by simpa [Sfin] using hj
          simp [hgj0]
        · refine ⟨fun j ↦ if hj : g j ≠ 0 then mu ⟨j, hj⟩ * ‖g j‖⁻¹ else 0, fun j ↦ ?_, ?_⟩
          · dsimp only; split_ifs with hj
            · exact mul_nonneg (hmu ⟨j, hj⟩) (inv_nonneg.mpr (norm_nonneg _))
            · exact le_rfl
          · let Sfin := Finset.univ.filter fun j : Fin m ↦ g j ≠ 0
            have hsub : (∑ j : Fin m, (if hj : g j ≠ 0 then mu ⟨j, hj⟩ * ‖g j‖⁻¹ else 0) • g j) =
                ∑ j ∈ Sfin, (if hj : g j ≠ 0 then mu ⟨j, hj⟩ * ‖g j‖⁻¹ else 0) • g j := by
              symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
              have hgj0 : g j = 0 := by simpa [Sfin] using hj
              simp [hgj0]
            rw [hsub]
            have hsub2 : (∑ j ∈ Sfin, (if hj : g j ≠ 0 then mu ⟨j, hj⟩ * ‖g j‖⁻¹ else 0) • g j) =
                ∑ j : Sne, mu j • u j := by
              symm
              refine Finset.sum_bij (i := fun (j : Sne) _ ↦ j.val)
                (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.property⟩)
                (fun _ _ _ _ h ↦ Subtype.ext h)
                (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
                (fun j _ ↦ by simp [j.property, u, smul_smul])
            rw [hsub2, hsum]
      obtain ⟨ω, hω⟩ := (isSolid_innerDual_iff_isSalient.mpr hC.isSalient)
      have hα_pos (j : Sne) : 0 < inner ℝ ω (u j) :=
        inner_pos_of_mem_interior_of_mem_innerDual hω
          (ProperCone.mem_innerDual.mpr fun y hy ↦ by
            rw [real_inner_comm]
            exact ProperCone.mem_innerDual.mp hy (hC_eq_u ▸ gen_mem_fgSpan u j))
          (by intro h0; have := hu_norm j; simp [h0] at this)
      let η : EuclideanSpace ℝ (Fin 2) := !₂[-(ω.ofLp 1), ω.ofLp 0]
      have hωη : inner ℝ ω η = 0 := by
        simp [PiLp.inner_apply, Fin.sum_univ_two, η]; ring
      have hdecomp (x : EuclideanSpace ℝ (Fin 2)) :
          (inner ℝ ω ω) • x = (inner ℝ ω x) • ω + (inner ℝ η x) • η := by
        apply (WithLp.ext_iff 2).mpr; ext i; fin_cases i
        · simp [PiLp.inner_apply, Fin.sum_univ_two, η, EuclideanSpace.norm_sq_eq]; ring
        · simp [PiLp.inner_apply, Fin.sum_univ_two, η, EuclideanSpace.norm_sq_eq]; ring
      have hω_ne : ω ≠ 0 := fun h0 ↦ by have := hα_pos hSne.some; simp [h0] at this
      have hω_sq_pos : 0 < inner ℝ ω ω := real_inner_self_pos.mpr hω_ne
      let slope : Sne → ℝ := fun j ↦ inner ℝ η (u j) / inner ℝ ω (u j)
      obtain ⟨jmin, _, hjmin⟩ := Finset.exists_min_image Finset.univ slope Finset.univ_nonempty
      obtain ⟨jmax, _, hjmax⟩ := Finset.exists_max_image Finset.univ slope Finset.univ_nonempty
      have hsl_lt : slope jmin < slope jmax := by
        by_contra hle; push Not at hle
        have hsl_eq (j : Sne) : slope j = slope jmin :=
          le_antisymm ((hjmax j (Finset.mem_univ j)).trans hle) (hjmin j (Finset.mem_univ j))
        let φ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
          (innerSL ℝ η).toLinearMap - slope jmin • (innerSL ℝ ω).toLinearMap
        have hφ_ne : φ ≠ 0 := by
          intro h0
          have hval := LinearMap.congr_fun h0 η
          have hη_sq : inner ℝ η η = inner ℝ ω ω := by
            rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
              EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
              Fin.sum_univ_two, Fin.sum_univ_two]
            simp [η]; ring
          simp only [φ, LinearMap.sub_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
            innerSL_apply_apply, hωη, smul_eq_mul, mul_zero, sub_zero, LinearMap.zero_apply] at hval
          linarith
        have hspan_le : Submodule.span ℝ (fgSpan g : Set (EuclideanSpace ℝ (Fin 2))) ≤
            LinearMap.ker φ := by
          rw [hC_eq_u]
          refine Submodule.span_le.mpr ?_
          rintro x hx
          obtain ⟨mu, _, rfl⟩ := mem_fgSpan_iff.mp hx
          rw [SetLike.mem_coe, LinearMap.mem_ker, map_sum]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [map_smul, smul_eq_mul]
          have hxj : φ (u j) = 0 := by
            simp only [φ, LinearMap.sub_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
              innerSL_apply_apply, smul_eq_mul, sub_eq_zero]
            have h1 := hsl_eq j
            dsimp only [slope] at h1
            exact (div_eq_iff (hα_pos j).ne').mp h1
          rw [hxj, mul_zero]
        rw [hC.isSolid.span_eq_top, top_le_iff] at hspan_le
        exact hφ_ne (LinearMap.ker_eq_top.mp hspan_le)
      have hli : LinearIndependent ℝ ![u jmin, u jmax] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        rw [Fin.sum_univ_two] at hc
        change c 0 • u jmin + c 1 • u jmax = 0 at hc
        have h1 : c 0 * inner ℝ ω (u jmin) + c 1 * inner ℝ ω (u jmax) = 0 := by
          have h1' := congrArg (inner ℝ ω) hc
          simpa [inner_add_right, real_inner_smul_right] using h1'
        have h2 : c 0 * inner ℝ η (u jmin) + c 1 * inner ℝ η (u jmax) = 0 := by
          have h2' := congrArg (inner ℝ η) hc
          simpa [inner_add_right, real_inner_smul_right] using h2'
        have hη_min : inner ℝ η (u jmin) = slope jmin * inner ℝ ω (u jmin) :=
          (div_eq_iff (hα_pos jmin).ne').mp rfl
        have hη_max : inner ℝ η (u jmax) = slope jmax * inner ℝ ω (u jmax) :=
          (div_eq_iff (hα_pos jmax).ne').mp rfl
        rw [hη_min, hη_max] at h2
        have hc1 : c 1 * inner ℝ ω (u jmax) * (slope jmax - slope jmin) = 0 := by
          linear_combination h2 - slope jmin * h1
        have hc1_zero : c 1 = 0 := by
          rcases mul_eq_zero.mp hc1 with h12 | hdiff
          · exact (mul_eq_zero.mp h12).resolve_right (hα_pos jmax).ne'
          · exact False.elim (hsl_lt.ne' (sub_eq_zero.mp hdiff))
        have hc0_zero : c 0 = 0 := by
          rw [hc1_zero, zero_mul, add_zero] at h1
          exact (mul_eq_zero.mp h1).resolve_right (hα_pos jmin).ne'
        intro i; fin_cases i <;> assumption
      let b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
        basisOfLinearIndependentOfCardEqFinrank hli (by simp)
      rw [isSimplexCone_iff_exists_basis]
      refine ⟨b, hC_eq_u.trans (ProperCone.ext fun x ↦ ?_)⟩
      simp only [mem_fgSpan_iff, Fin.sum_univ_two]
      have hb0 : b 0 = u jmin := by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
      have hb1 : b 1 = u jmax := by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
      rw [hb0, hb1]
      refine ⟨fun ⟨mu, hmu, hsum⟩ ↦ ?_, fun ⟨lam, hlam, hsum⟩ ↦
        ⟨fun j ↦ if j = jmin then lam 0 else if j = jmax then lam 1 else 0,
          fun j ↦ by dsimp only; split_ifs <;> simp [hlam], ?_⟩⟩
      · let sdiff : ℝ := slope jmax - slope jmin
        have hsdiff : 0 < sdiff := sub_pos.mpr hsl_lt
        let c0 : ℝ := ∑ j : Sne, mu j * ((inner ℝ ω (u j) / inner ℝ ω (u jmin)) *
          ((slope jmax - slope j) / sdiff))
        let c1 : ℝ := ∑ j : Sne, mu j * ((inner ℝ ω (u j) / inner ℝ ω (u jmax)) *
          ((slope j - slope jmin) / sdiff))
        refine ⟨![c0, c1], fun i ↦ ?_, ?_⟩
        · fin_cases i
          · change 0 ≤ c0
            refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (hmu j) (mul_nonneg
              (div_nonneg (hα_pos j).le (hα_pos jmin).le)
              (div_nonneg (sub_nonneg.mpr (hjmax j (Finset.mem_univ j))) hsdiff.le))
          · change 0 ≤ c1
            refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (hmu j) (mul_nonneg
              (div_nonneg (hα_pos j).le (hα_pos jmax).le)
              (div_nonneg (sub_nonneg.mpr (hjmin j (Finset.mem_univ j))) hsdiff.le))
        · change c0 • u jmin + c1 • u jmax = x
          rw [← hsum]
          have hterm (j : Sne) :
              (mu j * ((inner ℝ ω (u j) / inner ℝ ω (u jmin)) *
                ((slope jmax - slope j) / sdiff))) • u jmin +
              (mu j * ((inner ℝ ω (u j) / inner ℝ ω (u jmax)) *
                ((slope j - slope jmin) / sdiff))) • u jmax = mu j • u j := by
            have huj_eq : u j =
                ((inner ℝ ω (u j) / inner ℝ ω (u jmin)) * ((slope jmax - slope j) / sdiff)) •
                  u jmin +
                ((inner ℝ ω (u j) / inner ℝ ω (u jmax)) * ((slope j - slope jmin) / sdiff)) •
                  u jmax := by
              apply smul_right_injective (EuclideanSpace ℝ (Fin 2)) hω_sq_pos.ne'
              dsimp only
              calc (inner ℝ ω ω) • u j
                  = ((inner ℝ ω (u j) / inner ℝ ω (u jmin)) *
                      ((slope jmax - slope j) / sdiff)) • ((inner ℝ ω ω) • u jmin) +
                    ((inner ℝ ω (u j) / inner ℝ ω (u jmax)) *
                      ((slope j - slope jmin) / sdiff)) • ((inner ℝ ω ω) • u jmax) := by
                    rw [hdecomp (u j), hdecomp (u jmin), hdecomp (u jmax)]
                    have hη_j : inner ℝ η (u j) = slope j * inner ℝ ω (u j) :=
                      (div_eq_iff (hα_pos j).ne').mp rfl
                    have hη_min : inner ℝ η (u jmin) = slope jmin * inner ℝ ω (u jmin) :=
                      (div_eq_iff (hα_pos jmin).ne').mp rfl
                    have hη_max : inner ℝ η (u jmax) = slope jmax * inner ℝ ω (u jmax) :=
                      (div_eq_iff (hα_pos jmax).ne').mp rfl
                    rw [hη_j, hη_min, hη_max]
                    have hαmin_ne := (hα_pos jmin).ne'
                    have hαmax_ne := (hα_pos jmax).ne'
                    have hsd_ne := hsdiff.ne'
                    simp only [smul_add]
                    conv_rhs =>
                      congr
                      · congr
                        · rw [← mul_smul]
                        · rw [← mul_smul]
                      · congr
                        · rw [← mul_smul]
                        · rw [← mul_smul]
                    rw [add_add_add_comm, ← add_smul, ← add_smul]
                    congr 1
                    · congr 1; dsimp only [sdiff]; field_simp [hαmin_ne, hαmax_ne, hsd_ne]; ring
                    · congr 1; dsimp only [sdiff]; field_simp [hαmin_ne, hαmax_ne, hsd_ne]; ring
                _ = (inner ℝ ω ω) • (((inner ℝ ω (u j) / inner ℝ ω (u jmin)) *
                      ((slope jmax - slope j) / sdiff)) • u jmin +
                    ((inner ℝ ω (u j) / inner ℝ ω (u jmax)) *
                      ((slope j - slope jmin) / sdiff)) • u jmax) := by
                    rw [smul_add]; exact congrArg₂ (· + ·) (smul_comm _ _ _) (smul_comm _ _ _)
            conv_rhs =>
              rw [huj_eq, smul_add]
              congr
              · rw [← mul_smul]
              · rw [← mul_smul]
          simp_rw [c0, c1, Finset.sum_smul, ← Finset.sum_add_distrib, hterm]
      · have hne_min_max : jmin ≠ jmax := fun heq ↦ hsl_lt.ne (by rw [heq])
        rw [← hsum]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jmin)]
        have hmem_max : jmax ∈ Finset.univ.erase jmin :=
          Finset.mem_erase.mpr ⟨hne_min_max.symm, Finset.mem_univ jmax⟩
        rw [← Finset.add_sum_erase _ _ hmem_max]
        have hrest : ∑ j ∈ (Finset.univ.erase jmin).erase jmax,
            (if j = jmin then lam 0 else if j = jmax then lam 1 else 0) • u j = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [Finset.mem_erase, Finset.mem_erase] at hj
          simp [hj.1, hj.2.1]
        rw [hrest, add_zero]
        simp [hne_min_max.symm]

private lemma exists_innerDual_inner_neg_of_not_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : ProperCone ℝ E} {z : E} (hz : z ∉ K) :
    ∃ y ∈ ProperCone.innerDual (K : Set E), inner ℝ y z < 0 := by
  let w : E := z - K.proj z
  have hw_ne : w ≠ 0 := fun h0 ↦ hz (K.proj_eq_self_iff.mp (sub_eq_zero.mp h0).symm)
  refine ⟨-w, ProperCone.mem_polar_iff_neg_mem_innerDual.mp (K.sub_proj_mem_polar z), ?_⟩
  have hz_eq : z = w + K.proj z := (sub_add_cancel z (K.proj z)).symm
  calc inner ℝ (-w) z
      = -(inner ℝ w w + inner ℝ w (K.proj z)) := by
        conv_lhs => rw [hz_eq]
        rw [inner_neg_left, inner_add_right]
    _ = -inner ℝ w w := by rw [K.inner_sub_proj_self z, add_zero]
    _ < 0 := neg_lt_zero.mpr (real_inner_self_pos.mpr hw_ne)

/-- Every polyhedral cone `K ⊆ EuclideanSpace ℝ (Fin d)` whose dual cone has interior point `u`
admits a minimal-cardinality generating family `c : Fin m → EuclideanSpace ℝ (Fin d)` normalized by
`⟪u, c j⟫_ℝ = 1` such that `c` is injective, irredundant, and each ray `c j₀` is strictly exposed by
some `h ∈ K*`. -/
theorem exists_minimal_normalized_fgSpan {d : ℕ}
    (K : ProperCone ℝ (EuclideanSpace ℝ (Fin d)))
    (hpoly : K.IsPolyhedralCone) {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ interior (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin d))) : Set _)) :
    ∃ (m : ℕ) (c : Fin m → EuclideanSpace ℝ (Fin d)),
      K = ProperCone.fgSpan c ∧
        (∀ j, inner ℝ u (c j) = 1) ∧
        (∀ j₀ : Fin m, c j₀ ∉ ProperCone.fgSpan (fun k : {k : Fin m // k ≠ j₀} ↦ c k.val)) ∧
        Function.Injective c ∧
        ∀ j₀ : Fin m, ∃ h ∈ ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin d))),
          inner ℝ h (c j₀) = 0 ∧ ∀ k : Fin m, k ≠ j₀ → 0 < inner ℝ h (c k) := by
  classical
  obtain ⟨m₀, g₀, hK_g₀⟩ := (isPolyhedralCone_iff_exists_fgSpan K).mp hpoly
  have hex : ∃ m : ℕ, ∃ c : Fin m → EuclideanSpace ℝ (Fin d),
      (∀ j, inner ℝ u (c j) = 1) ∧ K = ProperCone.fgSpan c := by
    let S₀ := Finset.univ.filter fun j : Fin m₀ ↦ g₀ j ≠ 0
    let e₀ := S₀.equivFin
    have hpos (j : S₀) : 0 < inner ℝ u (g₀ j.val) :=
      ProperCone.inner_pos_of_mem_interior_of_mem_innerDual hu
        (K.innerDual_innerDual.symm ▸ hK_g₀ ▸ ProperCone.gen_mem_fgSpan g₀ j.val)
        (Finset.mem_filter.mp j.property).2
    let c₀ : Fin S₀.card → EuclideanSpace ℝ (Fin d) := fun l ↦
      (inner ℝ u (g₀ (e₀.symm l).val))⁻¹ • g₀ (e₀.symm l).val
    refine ⟨S₀.card, c₀, fun l ↦ ?_, ProperCone.ext fun x ↦ ?_⟩
    · simp only [c₀, real_inner_smul_right]; exact inv_mul_cancel₀ (hpos (e₀.symm l)).ne'
    · rw [hK_g₀, ProperCone.mem_fgSpan_iff, ProperCone.mem_fgSpan_iff]
      constructor
      · rintro ⟨lam, hlam, rfl⟩
        refine ⟨fun l ↦ lam (e₀.symm l).val * inner ℝ u (g₀ (e₀.symm l).val),
          fun l ↦ mul_nonneg (hlam _) (hpos (e₀.symm l)).le, ?_⟩
        rw [← e₀.sum_comp]
        have hterm (j : S₀) :
            (lam (e₀.symm (e₀ j)).val * inner ℝ u (g₀ (e₀.symm (e₀ j)).val)) • c₀ (e₀ j) =
              lam j.val • g₀ j.val := by
          simp only [c₀, e₀.symm_apply_apply, smul_smul, mul_assoc,
            mul_inv_cancel₀ (hpos j).ne', mul_one]
        simp_rw [hterm]
        rw [(Finset.sum_subtype S₀ (fun _ ↦ Iff.rfl) (fun j ↦ lam j • g₀ j)).symm]
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        have hgj0 : g₀ j = 0 := by simpa [S₀] using hj
        simp [hgj0]
      · rintro ⟨mu, hmu, rfl⟩
        refine ⟨fun j ↦ if hj : j ∈ S₀ then mu (e₀ ⟨j, hj⟩) * (inner ℝ u (g₀ j))⁻¹ else 0,
          fun j ↦ ?_, ?_⟩
        · dsimp only; split_ifs with hj
          · exact mul_nonneg (hmu _) (inv_nonneg.mpr (hpos ⟨j, hj⟩).le)
          · exact le_rfl
        · refine (Finset.sum_subset (s₁ := S₀) (Finset.subset_univ _) fun j _ hj ↦ ?_).symm.trans ?_
          · dsimp only; split_ifs; exact zero_smul _ _
          · symm
            rw [← e₀.sum_comp]
            exact Finset.sum_bij (i := fun (j : S₀) _ ↦ j.val)
              (fun j _ ↦ j.property) (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun j hj ↦ ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩)
              (fun j _ ↦ by simp [j.property, c₀, smul_smul])
  let m : ℕ := Nat.find hex
  obtain ⟨c, hc_u, hK_eq⟩ := Nat.find_spec hex
  have hc_min (j₀ : Fin m) :
      c j₀ ∉ ProperCone.fgSpan (fun k : {k : Fin m // k ≠ j₀} ↦ c k.val) := by
    intro hmem
    let S₁ := Finset.univ.erase j₀
    let e₁ := S₁.equivFin
    have hcard : S₁.card < m := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]
      exact Nat.sub_lt j₀.pos Nat.one_pos
    let c' : Fin S₁.card → EuclideanSpace ℝ (Fin d) := fun l ↦ c (e₁.symm l).val
    have hle₁ : ProperCone.fgSpan c' ≤ K := fun x hx ↦ by
      rw [ProperCone.mem_fgSpan_iff] at hx
      obtain ⟨lam, hlam, rfl⟩ := hx
      exact Submodule.sum_mem K.toSubmodule fun l _ ↦
        K.smul_mem (hK_eq ▸ ProperCone.gen_mem_fgSpan c (e₁.symm l).val) (hlam l)
    have hcj_mem (j : Fin m) : c j ∈ ProperCone.fgSpan c' := by
      by_cases hj : j = j₀
      · subst hj
        rw [ProperCone.mem_fgSpan_iff] at hmem ⊢
        obtain ⟨lam, hlam, hsum⟩ := hmem
        refine ⟨fun l ↦ lam ⟨(e₁.symm l).val, (Finset.mem_erase.mp (e₁.symm l).property).1⟩,
          fun _ ↦ hlam _, ?_⟩
        rw [← hsum, ← e₁.sum_comp]
        exact Finset.sum_bij (i := fun (j : S₁) _ ↦ ⟨j.val, (Finset.mem_erase.mp j.property).1⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun (j₁ : S₁) _ (j₂ : S₁) _ h ↦
            Subtype.ext (congrArg (Subtype.val : {k : Fin m // k ≠ j} → Fin m) h))
          (fun k _ ↦ ⟨⟨k.val, Finset.mem_erase.mpr ⟨k.property, Finset.mem_univ _⟩⟩,
            Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ by simp [c'])
      · have hjS : j ∈ S₁ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
        simpa [c'] using ProperCone.gen_mem_fgSpan c' (e₁ ⟨j, hjS⟩)
    have hK_le : K ≤ ProperCone.fgSpan c' := fun x hx ↦ by
      rw [hK_eq, ProperCone.mem_fgSpan_iff] at hx
      obtain ⟨lam, hlam, rfl⟩ := hx
      exact Submodule.sum_mem (ProperCone.fgSpan c').toSubmodule fun j _ ↦
        (ProperCone.fgSpan c').smul_mem (hcj_mem j) (hlam j)
    exact Nat.find_min hex hcard ⟨c', fun l ↦ hc_u (e₁.symm l).val, le_antisymm hK_le hle₁⟩
  have hc_inj : Function.Injective c := fun j₁ j₂ heq ↦ by
    by_contra hne
    exact hc_min j₁ (by
      simpa [heq] using ProperCone.gen_mem_fgSpan
        (fun k : {k : Fin m // k ≠ j₁} ↦ c k.val) ⟨j₂, Ne.symm hne⟩)
  refine ⟨m, c, hK_eq, hc_u, hc_min, hc_inj, fun j₀ ↦ ?_⟩
  obtain ⟨w, hw_dual, hw_neg⟩ := exists_innerDual_inner_neg_of_not_mem
    (K := ProperCone.fgSpan (fun k : {k : Fin m // k ≠ j₀} ↦ c k.val)) (hc_min j₀)
  let h : EuclideanSpace ℝ (Fin d) := w + (-inner ℝ w (c j₀)) • u
  have hh_j₀ : inner ℝ h (c j₀) = 0 := by
    simp [h, inner_add_left, real_inner_smul_left, hc_u j₀]
  have hh_ne (k : Fin m) (hk : k ≠ j₀) : 0 < inner ℝ h (c k) := by
    have hwk : 0 ≤ inner ℝ w (c k) := by
      rw [real_inner_comm]; exact (ProperCone.mem_innerDual_fgSpan_iff.mp hw_dual) ⟨k, hk⟩
    have hval : inner ℝ h (c k) = inner ℝ w (c k) - inner ℝ w (c j₀) := by
      simp [h, inner_add_left, real_inner_smul_left, hc_u k, sub_eq_add_neg]
    linarith
  have hh_dual : h ∈ ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [hK_eq, ProperCone.mem_innerDual_fgSpan_iff]
    intro k; rw [real_inner_comm]
    by_cases hk : k = j₀
    · subst hk; exact hh_j₀.ge
    · exact (hh_ne k hk).le
  exact ⟨h, hh_dual, hh_j₀, hh_ne⟩

/-- If `1 ≤ d` and `C = fgSpan c` is generated by `m ≥ d + 1` pairwise distinct `u`-normalized
strictly exposed rays `c j`, and `m_pos ∈ C*` vanishes on at most `d - 1` of the `c j`, then there
exists `m_neg ∈ C*` whose exposed face `{x ∈ C | ⟪m_neg, x⟫_ℝ = 0}` has linear span of dimension at
least `2` and is disjoint from `{x ∈ C | ⟪m_pos, x⟫_ℝ = 0}` (`⟪m_pos, c j⟫_ℝ + ⟪m_neg, c j⟫_ℝ > 0`
for all `j`). -/
theorem exists_disjoint_rank_two_face {d m : ℕ} (hd : 1 ≤ d)
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin d)))
    {c : Fin m → EuclideanSpace ℝ (Fin d)} (hC_eq : C = ProperCone.fgSpan c)
    {u : EuclideanSpace ℝ (Fin d)} (hc_u : ∀ j : Fin m, inner ℝ u (c j) = 1)
    (hc_inj : Function.Injective c)
    (hc_exp : ∀ j₀ : Fin m, ∃ h ∈ ProperCone.innerDual (C : Set (EuclideanSpace ℝ (Fin d))),
      inner ℝ h (c j₀) = 0 ∧ ∀ k : Fin m, k ≠ j₀ → 0 < inner ℝ h (c k))
    {m_pos : EuclideanSpace ℝ (Fin d)}
    (hm_pos : m_pos ∈ ProperCone.innerDual (C : Set (EuclideanSpace ℝ (Fin d))))
    (hm_ge : d + 1 ≤ m)
    (hcard_zero : (Finset.univ.filter fun j : Fin m ↦ inner ℝ m_pos (c j) = 0).card ≤ d - 1) :
    ∃ m_neg ∈ ProperCone.innerDual (C : Set (EuclideanSpace ℝ (Fin d))),
      2 ≤ Module.finrank ℝ
        (Submodule.span ℝ {x ∈ (C : Set (EuclideanSpace ℝ (Fin d))) | inner ℝ m_neg x = 0}) ∧
        ∀ j : Fin m, 0 < inner ℝ m_pos (c j) + inner ℝ m_neg (c j) := by
  classical
  have hc_nn (j : Fin m) : 0 ≤ inner ℝ m_pos (c j) := by
    rw [real_inner_comm]
    exact ProperCone.mem_innerDual.mp hm_pos (hC_eq ▸ ProperCone.gen_mem_fgSpan c j)
  let Izero := Finset.univ.filter fun j : Fin m ↦ inner ℝ m_pos (c j) = 0
  let Jpos := Finset.univ.filter fun j : Fin m ↦ 0 < inner ℝ m_pos (c j)
  have hpart : Izero ∪ Jpos = Finset.univ := by
    ext j
    simp only [Finset.mem_union, Izero, Jpos, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact (hc_nn j).eq_or_lt.imp Eq.symm id
  have hdisj : Disjoint Izero Jpos :=
    Finset.disjoint_filter.mpr fun _ _ h0 hpos ↦ hpos.ne' h0
  have hcard_Jpos : 2 ≤ Jpos.card := by
    have hsum : Izero.card + Jpos.card = m := by
      rw [← Finset.card_union_of_disjoint hdisj, hpart, Finset.card_fin]
    have h1 : Izero.card + 2 ≤ Izero.card + Jpos.card :=
      calc Izero.card + 2
          ≤ (d - 1) + 2 := Nat.add_le_add_right hcard_zero 2
        _ = d + 1 := by omega
        _ ≤ m := hm_ge
        _ = Izero.card + Jpos.card := hsum.symm
    exact Nat.le_of_add_le_add_left h1
  have hne_univ : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨jmax, _, hjmax⟩ :=
    Finset.exists_max_image Finset.univ (fun j ↦ inner ℝ m_pos (c j)) hne_univ
  let μmax : ℝ := inner ℝ m_pos (c jmax)
  obtain ⟨q₀, hq₀_mem⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_two hcard_Jpos)
  have hμmax_pos : 0 < μmax :=
    lt_of_lt_of_le (Finset.mem_filter.mp hq₀_mem).2 (hjmax q₀ (Finset.mem_univ q₀))
  let Jmax := Finset.univ.filter fun j : Fin m ↦ inner ℝ m_pos (c j) = μmax
  have hex_pair : ∃ m_neg ∈ ProperCone.innerDual (C : Set (EuclideanSpace ℝ (Fin d))),
      (∃ q₁ q₂ : Fin m, q₁ ≠ q₂ ∧ inner ℝ m_neg (c q₁) = 0 ∧ inner ℝ m_neg (c q₂) = 0) ∧
        ∀ j : Fin m, inner ℝ m_pos (c j) = 0 → 0 < inner ℝ m_neg (c j) := by
    by_cases hJmax2 : 2 ≤ Jmax.card
    · obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le one_lt_two hJmax2)
      let m_neg : EuclideanSpace ℝ (Fin d) := μmax • u - m_pos
      have hm_neg_val (j : Fin m) : inner ℝ m_neg (c j) = μmax - inner ℝ m_pos (c j) := by
        simp [m_neg, inner_sub_left, real_inner_smul_left, hc_u j]
      have hm_neg_dual : m_neg ∈ ProperCone.innerDual (C : Set (EuclideanSpace ℝ (Fin d))) := by
        rw [hC_eq, ProperCone.mem_innerDual_fgSpan_iff]
        intro j; rw [real_inner_comm, hm_neg_val j]
        exact sub_nonneg.mpr (hjmax j (Finset.mem_univ j))
      refine ⟨m_neg, hm_neg_dual, ⟨q₁, q₂, hne, ?_, ?_⟩, fun j hj ↦ ?_⟩
      · rw [hm_neg_val q₁, (Finset.mem_filter.mp hq₁).2, sub_self]
      · rw [hm_neg_val q₂, (Finset.mem_filter.mp hq₂).2, sub_self]
      · rw [hm_neg_val j, hj, sub_zero]; exact hμmax_pos
    · obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le one_lt_two hcard_Jpos)
      obtain ⟨q₁, hq₁_pos_mem, hq₁_ne_max⟩ : ∃ q₁ ∈ Jpos, q₁ ≠ jmax :=
        if ha : a₁ = jmax then ⟨a₂, ha₂, ha ▸ hne.symm⟩ else ⟨a₁, ha₁, ha⟩
      have hq₁_pos : 0 < inner ℝ m_pos (c q₁) := (Finset.mem_filter.mp hq₁_pos_mem).2
      have hq₁_lt_max : inner ℝ m_pos (c q₁) < μmax := by
        refine lt_of_le_of_ne (hjmax q₁ (Finset.mem_univ q₁)) fun heq ↦ hJmax2 ?_
        have hmem1 : q₁ ∈ Jmax := Finset.mem_filter.mpr ⟨Finset.mem_univ q₁, heq⟩
        have hmem2 : jmax ∈ Jmax := Finset.mem_filter.mpr ⟨Finset.mem_univ jmax, rfl⟩
        simpa [hq₁_ne_max] using Finset.card_le_card
          (Finset.insert_subset_iff.mpr ⟨hmem1, Finset.singleton_subset_iff.mpr hmem2⟩)
      obtain ⟨h₁, hh₁_dual, hh₁_zero, hh₁_pos⟩ := hc_exp q₁
      let Sgt := Finset.univ.filter fun j : Fin m ↦ inner ℝ m_pos (c q₁) < inner ℝ m_pos (c j)
      let ratio : Fin m → ℝ := fun j ↦
        inner ℝ h₁ (c j) / (inner ℝ m_pos (c j) - inner ℝ m_pos (c q₁))
      obtain ⟨q₂, hq₂_Sgt, hq₂_min⟩ := Sgt.exists_min_image ratio
        ⟨jmax, Finset.mem_filter.mpr ⟨Finset.mem_univ jmax, hq₁_lt_max⟩⟩
      have hq₂_gt : inner ℝ m_pos (c q₁) < inner ℝ m_pos (c q₂) := (Finset.mem_filter.mp hq₂_Sgt).2
      have hq₁_ne_q₂ : q₁ ≠ q₂ := fun heq ↦ hq₂_gt.ne (by rw [heq])
      let tstar : ℝ := ratio q₂
      have htstar_pos : 0 < tstar := div_pos (hh₁_pos q₂ hq₁_ne_q₂.symm) (sub_pos.mpr hq₂_gt)
      let m_neg : EuclideanSpace ℝ (Fin d) :=
        h₁ - tstar • m_pos + (tstar * inner ℝ m_pos (c q₁)) • u
      have hm_neg_val (j : Fin m) : inner ℝ m_neg (c j) =
          inner ℝ h₁ (c j) - tstar * (inner ℝ m_pos (c j) - inner ℝ m_pos (c q₁)) := by
        simp only [m_neg, inner_add_left, inner_sub_left, real_inner_smul_left, hc_u j]; ring
      have hh₁_nn (j : Fin m) : 0 ≤ inner ℝ h₁ (c j) := by
        rw [real_inner_comm]
        exact ProperCone.mem_innerDual.mp hh₁_dual (hC_eq ▸ ProperCone.gen_mem_fgSpan c j)
      have hm_neg_dual : m_neg ∈ ProperCone.innerDual (C : Set (EuclideanSpace ℝ (Fin d))) := by
        rw [hC_eq, ProperCone.mem_innerDual_fgSpan_iff]
        intro j; rw [real_inner_comm, hm_neg_val j]
        by_cases hj : inner ℝ m_pos (c q₁) < inner ℝ m_pos (c j)
        · have hle := hq₂_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
          have hmul := (le_div_iff₀ (sub_pos.mpr hj)).mp hle
          linarith
        · have hmul_np := mul_nonpos_of_nonneg_of_nonpos htstar_pos.le
            (sub_nonpos.mpr (not_lt.mp hj))
          linarith [hh₁_nn j]
      refine ⟨m_neg, hm_neg_dual, ⟨q₁, q₂, hq₁_ne_q₂, ?_, ?_⟩, fun j hj ↦ ?_⟩
      · rw [hm_neg_val q₁, hh₁_zero, sub_self, mul_zero, sub_zero]
      · rw [hm_neg_val q₂]; dsimp only [tstar, ratio]
        rw [div_mul_cancel₀ _ (sub_pos.mpr hq₂_gt).ne', sub_self]
      · rw [hm_neg_val j, hj, zero_sub, mul_neg, sub_neg_eq_add]
        linarith [hh₁_nn j, mul_pos htstar_pos hq₁_pos]
  obtain ⟨m_neg, hm_neg_dual, ⟨q₁, q₂, hne, hq₁_z, hq₂_z⟩, hpos_on_zero⟩ := hex_pair
  refine ⟨m_neg, hm_neg_dual, ?_, fun j ↦ ?_⟩
  · have hli : LinearIndependent ℝ ![c q₁, c q₂] := by
      rw [Fintype.linearIndependent_iff]; intro a ha
      rw [Fin.sum_univ_two] at ha
      change a 0 • c q₁ + a 1 • c q₂ = 0 at ha
      have hu_eq : a 0 + a 1 = 0 := by
        simpa [inner_add_right, real_inner_smul_right, hc_u q₁, hc_u q₂] using
          congrArg (inner ℝ u) ha
      have ha1 : a 1 = -a 0 := eq_neg_of_add_eq_zero_right hu_eq
      rw [ha1, neg_smul, ← sub_eq_add_neg, ← smul_sub, smul_eq_zero] at ha
      have ha0 : a 0 = 0 := ha.resolve_right (sub_ne_zero.mpr (hc_inj.ne hne))
      intro i; fin_cases i <;> simp [ha0, ha1]
    have hsub : Set.range ![c q₁, c q₂] ⊆
        {x ∈ (C : Set _) | inner ℝ m_neg x = 0} := by
      rintro x ⟨i, rfl⟩
      fin_cases i
      · exact ⟨hC_eq ▸ ProperCone.gen_mem_fgSpan c q₁, hq₁_z⟩
      · exact ⟨hC_eq ▸ ProperCone.gen_mem_fgSpan c q₂, hq₂_z⟩
    have hle_fin := Submodule.finrank_mono (R := ℝ) (Submodule.span_mono (R := ℝ) hsub)
    rwa [finrank_span_eq_card hli, Fintype.card_fin] at hle_fin
  · have hnn_neg : 0 ≤ inner ℝ m_neg (c j) := by
      rw [real_inner_comm]
      exact ProperCone.mem_innerDual.mp hm_neg_dual (hC_eq ▸ ProperCone.gen_mem_fgSpan c j)
    by_cases hj : inner ℝ m_pos (c j) = 0
    · linarith [hpos_on_zero j hj]
    · linarith [lt_of_le_of_ne (hc_nn j) (Ne.symm hj)]

end PolyhedralSimplex

end ProperCone

/-! ### Bhardwaj–Rostalski–Sanyal Facet Block-Splitting -/

namespace Matrix

section FacetSplitting

private lemma finrank_orth_eq_one_of_finrank_eq_sub_one {d : ℕ} (hd : 1 ≤ d)
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hS : Module.finrank ℝ S = d - 1) :
    Module.finrank ℝ Sᗮ = 1 := by
  have hsum := S.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin, hS] at hsum
  omega

private lemma mem_subspace_of_inner_eq_zero_of_finrank_eq_sub_one {d : ℕ} (hd : 1 ≤ d)
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hS : Module.finrank ℝ S = d - 1)
    {m : EuclideanSpace ℝ (Fin d)} (hm_ne : m ≠ 0) (hm_orth : m ∈ Sᗮ)
    {z : EuclideanSpace ℝ (Fin d)} (hz : inner ℝ m z = 0) : z ∈ S := by
  have hfin1 : Module.finrank ℝ Sᗮ = 1 := finrank_orth_eq_one_of_finrank_eq_sub_one hd hS
  let m_sub : Sᗮ := ⟨m, hm_orth⟩
  have hm_sub_ne : m_sub ≠ 0 := fun h0 ↦ hm_ne (congrArg Subtype.val h0)
  have hspan : Submodule.span ℝ ({m_sub} : Set Sᗮ) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hm_sub_ne).trans hfin1.symm)
  rw [← S.orthogonal_orthogonal, Submodule.mem_orthogonal']
  intro y hy
  have hy_mem : (⟨y, hy⟩ : Sᗮ) ∈ Submodule.span ℝ ({m_sub} : Set Sᗮ) := by
    rw [hspan]; exact Submodule.mem_top
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hy_mem
  have hy_eq : y = α • m := (congrArg Subtype.val hα).symm
  rw [hy_eq, real_inner_smul_right, real_inner_comm m z, hz, mul_zero]

private lemma unitary_blockDiagSplit_one_of_eigenvector {d r : ℕ} (hr : 1 ≤ r)
    (M : Fin d → Matrix (Fin r) (Fin r) ℂ) (hM : ∀ i, (M i).IsHermitian)
    {v : Fin r → ℂ} (hv_norm : ‖WithLp.toLp 2 v‖ = 1)
    {μ : Fin d → ℂ} (heig : ∀ i, M i *ᵥ v = μ i • v) :
    ∃ (U : Matrix.unitaryGroup (Fin r) ℂ)
      (Mtilde : Fin d → Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ),
      (∀ i, (Mtilde i).IsHermitian) ∧
        ∀ i, (U : Matrix (Fin r) (Fin r) ℂ)ᴴ * M i * (U : Matrix (Fin r) (Fin r) ℂ) =
          Matrix.blockDiagSplit hr !![μ i] (Mtilde i) := by
  classical
  let vp : EuclideanSpace ℂ (Fin r) := WithLp.toLp 2 v
  let K : Submodule ℂ (EuclideanSpace ℂ (Fin r)) := ℂ ∙ vp
  have hvp_ne : vp ≠ 0 := by
    intro h0; change ‖vp‖ = 1 at hv_norm; rw [h0, norm_zero] at hv_norm; norm_num at hv_norm
  have hdim_K : Module.finrank ℂ K = 1 := finrank_span_singleton hvp_ne
  have hdim_orth : Module.finrank ℂ Kᗮ = r - 1 := by
    have hsum := K.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin, hdim_K] at hsum; omega
  let b := stdOrthonormalBasis ℂ Kᗮ
  let eIdx : Fin (r - 1) ≃ Fin (Module.finrank ℂ Kᗮ) := finCongr hdim_orth.symm
  let Um : Matrix (Fin r) (Fin r) ℂ :=
    Matrix.of fun k j ↦
      if hj : (j : ℕ) = 0 then v k
      else ((b (eIdx ⟨(j : ℕ) - 1, by omega⟩) : EuclideanSpace ℂ (Fin r)).ofLp k)
  have hvp_orth (l : Fin (r - 1)) :
      ⟪vp, (b (eIdx l) : EuclideanSpace ℂ (Fin r))⟫_ℂ = 0 := by
    rw [← inner_conj_symm,
      (Submodule.mem_orthogonal' K _).mp (b (eIdx l)).property vp
          (Submodule.mem_span_singleton_self vp),
      map_zero]
  have hUm_unitary : Um ∈ Matrix.unitaryGroup (Fin r) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext j₁ j₂
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply, Um, Matrix.of_apply]
    by_cases hj₁ : (j₁ : ℕ) = 0 <;> by_cases hj₂ : (j₂ : ℕ) = 0
    · have heq : j₁ = j₂ := Fin.ext (hj₁.trans hj₂.symm)
      subst heq; simp only [hj₁, ↓reduceDIte, ↓reduceIte]
      have hsq : ∑ x : Fin r, ‖v x‖ ^ 2 = 1 := by
        have hn := congrArg (· ^ 2) hv_norm
        rwa [one_pow, EuclideanSpace.norm_sq_eq] at hn
      refine Complex.ext ?_ ?_
      · simp only [Complex.re_sum, Complex.one_re, ← hsq]
        exact Finset.sum_congr rfl fun x _ ↦ by
          rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      · simp only [Complex.im_sum, Complex.one_im]
        exact Finset.sum_eq_zero fun x _ ↦ by
          rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]
    · have hne : j₁ ≠ j₂ := fun h ↦ hj₂ (congrArg Fin.val h ▸ hj₁)
      simp only [hj₁, hj₂, ↓reduceDIte, hne, ↓reduceIte]
      simpa [vp, PiLp.inner_apply, mul_comm] using hvp_orth ⟨(j₂ : ℕ) - 1, by omega⟩
    · have hne : j₁ ≠ j₂ := fun h ↦ hj₁ (congrArg Fin.val h ▸ hj₂)
      simp only [hj₁, hj₂, ↓reduceDIte, hne, ↓reduceIte]
      have h0 := congrArg star (hvp_orth ⟨(j₁ : ℕ) - 1, by omega⟩)
      simpa [vp, PiLp.inner_apply, star_sum, mul_comm] using h0
    · simp only [hj₁, hj₂, ↓reduceDIte]
      let l₁ : Fin (r - 1) := ⟨(j₁ : ℕ) - 1, by omega⟩
      let l₂ : Fin (r - 1) := ⟨(j₂ : ℕ) - 1, by omega⟩
      have hinner : (∑ x : Fin r, star ((b (eIdx l₁) : EuclideanSpace ℂ (Fin r)).ofLp x) *
          (b (eIdx l₂) : EuclideanSpace ℂ (Fin r)).ofLp x) =
          ⟪(b (eIdx l₁) : EuclideanSpace ℂ (Fin r)),
            (b (eIdx l₂) : EuclideanSpace ℂ (Fin r))⟫_ℂ := by
        simp [PiLp.inner_apply, mul_comm]
      rw [hinner, ← Submodule.coe_inner Kᗮ, orthonormal_iff_ite.mp b.orthonormal]
      have hl_iff : eIdx l₁ = eIdx l₂ ↔ j₁ = j₂ := by
        rw [eIdx.injective.eq_iff]; simp only [l₁, l₂, Fin.ext_iff]; omega
      simp [hl_iff]
  let W : Matrix (Fin r) (Fin (r - 1)) ℂ :=
    Matrix.of fun k l ↦ ((b (eIdx l) : EuclideanSpace ℂ (Fin r)).ofLp k)
  let Mtilde : Fin d → Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ := fun i ↦ Wᴴ * M i * W
  have hMtilde_herm (i : Fin d) : (Mtilde i).IsHermitian :=
    isHermitian_conjTranspose_mul_mul W (hM i)
  refine ⟨⟨Um, hUm_unitary⟩, Mtilde, hMtilde_herm, fun i ↦ ?_⟩
  ext j₁ j₂
  rw [Matrix.blockDiagSplit_apply]
  by_cases hj₁ : (j₁ : ℕ) < 1 <;> by_cases hj₂ : (j₂ : ℕ) < 1
  · simp only [hj₁, hj₂, ↓reduceDIte, Matrix.of_apply, Matrix.cons_val_fin_one]
    have hj₁0 : j₁ = ⟨0, hr⟩ := Fin.ext (Nat.lt_one_iff.mp hj₁)
    have hj₂0 : j₂ = ⟨0, hr⟩ := Fin.ext (Nat.lt_one_iff.mp hj₂)
    subst hj₁0 hj₂0
    have hv1 : star v ⬝ᵥ v = 1 := by
      have hu0 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hUm_unitary) ⟨0, hr⟩) ⟨0, hr⟩
      rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply] at hu0
      simpa [Um, Matrix.conjTranspose_apply, dotProduct] using hu0
    have hmul : (Umᴴ * M i * Um) ⟨0, hr⟩ ⟨0, hr⟩ = star v ⬝ᵥ (M i *ᵥ v) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Um, Matrix.of_apply,
        ↓reduceDIte, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum,
        mul_assoc]
      exact Finset.sum_comm
    change (Umᴴ * M i * Um) ⟨0, hr⟩ ⟨0, hr⟩ = μ i
    rw [hmul, heig i, dotProduct_smul, smul_eq_mul, hv1, mul_one]
  · simp only [hj₁, hj₂, ↓reduceDIte]
    have hj₁0 : j₁ = ⟨0, hr⟩ := Fin.ext (Nat.lt_one_iff.mp hj₁)
    have hj₂_ne : (j₂ : ℕ) ≠ 0 := fun h0 ↦ hj₂ (h0 ▸ Nat.zero_lt_one)
    subst hj₁0
    change (Umᴴ * M i * Um) ⟨0, hr⟩ j₂ = 0
    have hmul : (Umᴴ * M i * Um) ⟨0, hr⟩ j₂ = star (M i *ᵥ v) ⬝ᵥ fun k ↦ Um k j₂ := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Um, Matrix.of_apply, hj₂_ne,
        ↓reduceDIte, dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul, Finset.sum_mul,
        mul_assoc]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hhk : star (M i x k) = M i k x := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hM i) k) x
      exact congrArg (star (v k) * ·) (congrArg (· * _) hhk.symm)
    rw [hmul, heig i, star_smul, smul_dotProduct, smul_eq_mul]
    have horth0 : star v ⬝ᵥ (fun k ↦ Um k j₂) = 0 := by
      simpa [vp, hj₂_ne, Um, PiLp.inner_apply, dotProduct, mul_comm] using
        hvp_orth ⟨(j₂ : ℕ) - 1, by omega⟩
    rw [horth0, mul_zero]
  · simp only [hj₁, hj₂, ↓reduceDIte]
    have hj₁_ne : (j₁ : ℕ) ≠ 0 := fun h0 ↦ hj₁ (h0 ▸ Nat.zero_lt_one)
    have hj₂0 : j₂ = ⟨0, hr⟩ := Fin.ext (Nat.lt_one_iff.mp hj₂)
    subst hj₂0
    change (Umᴴ * M i * Um) j₁ ⟨0, hr⟩ = 0
    have hmul : (Umᴴ * M i * Um) j₁ ⟨0, hr⟩ = star (fun k ↦ Um k j₁) ⬝ᵥ (M i *ᵥ v) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Um, Matrix.of_apply, hj₁_ne,
        ↓reduceDIte, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum,
        mul_assoc]
      exact Finset.sum_comm
    rw [hmul, heig i, dotProduct_smul, smul_eq_mul]
    have horth0 : star (fun k ↦ Um k j₁) ⬝ᵥ v = 0 := by
      have h0 := congrArg star (hvp_orth ⟨(j₁ : ℕ) - 1, by omega⟩)
      simpa [vp, hj₁_ne, Um, PiLp.inner_apply, dotProduct, star_sum, mul_comm] using h0
    rw [horth0, mul_zero]
  · simp only [hj₁, hj₂, ↓reduceDIte]
    have hj₁_ne : (j₁ : ℕ) ≠ 0 := by omega
    have hj₂_ne : (j₂ : ℕ) ≠ 0 := by omega
    change (Umᴴ * M i * Um) j₁ j₂ =
      (Wᴴ * M i * W) ⟨(j₁ : ℕ) - 1, by omega⟩ ⟨(j₂ : ℕ) - 1, by omega⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Um, W, Matrix.of_apply,
      hj₁_ne, hj₂_ne, ↓reduceDIte]

/-- **Unital Bhardwaj–Rostalski–Sanyal facet block-splitting**: if `(M i)` is a Hermitian matrix
tuple whose classical spectrahedral cone `C` is regular, `u ∈ interior C` satisfies the unital
normalization `∑ i, u_i M_i = 1`, and `m ∈ C* \ {0}` with `⟪m, u⟫ = 1` defines a `(d - 1)`-facet
`F = {x ∈ C | ⟪m, x⟫ = 0}`, then `1 ≤ r` and there exist `U ∈ U(r)` and Hermitian matrices
`Mtilde i` of size `(r - 1) × (r - 1)` with `Uᴴ * M i * U = diag(m_i, Mtilde i)` for all `i`. -/
theorem exists_unitary_blockDiagSplit_of_facet {d r : ℕ}
    (M : Fin d → Matrix (Fin r) (Fin r) ℂ) (hM : ∀ i, (M i).IsHermitian)
    (hReg : (ProperCone.spectrahedralCone M hM).IsRegular)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ interior (ProperCone.spectrahedralCone M hM : Set _))
    (hunital : ∑ i : Fin d, (u.ofLp i : ℂ) • M i = 1)
    {m : EuclideanSpace ℝ (Fin d)}
    (hm : m ∈ ProperCone.innerDual (ProperCone.spectrahedralCone M hM :
      Set (EuclideanSpace ℝ (Fin d))))
    (hm_ne : m ≠ 0) (hmu : inner ℝ m u = 1)
    (hfacet : Module.finrank ℝ (Submodule.span ℝ
      {x ∈ (ProperCone.spectrahedralCone M hM : Set (EuclideanSpace ℝ (Fin d))) |
        inner ℝ m x = 0}) = d - 1) :
    ∃ (hr : 1 ≤ r) (U : Matrix.unitaryGroup (Fin r) ℂ)
      (Mtilde : Fin d → Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ),
      (∀ i, (Mtilde i).IsHermitian) ∧
        ∀ i, (U : Matrix (Fin r) (Fin r) ℂ)ᴴ * M i * (U : Matrix (Fin r) (Fin r) ℂ) =
          Matrix.blockDiagSplit hr !![(m.ofLp i : ℂ)] (Mtilde i) := by
  classical
  let C := ProperCone.spectrahedralCone M hM
  have hd_pos : 1 ≤ d := by
    by_contra hd0; have hd_zero : d = 0 := by omega
    subst hd_zero; exact hm_ne (Subsingleton.elim m 0)
  have hr : 1 ≤ r := by
    by_contra hr0; have hr_zero : r = 0 := by omega
    subst hr_zero
    have htop : (C : Set (EuclideanSpace ℝ (Fin d))) = Set.univ := by
      ext x; simp only [C, SetLike.mem_coe, ProperCone.mem_spectrahedralCone_iff, Set.mem_univ,
        iff_true]
      exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (Matrix.ext fun i ↦ i.elim0) (fun v ↦ by simp [show v = 0 from funext fun i ↦ i.elim0])
    exact hm_ne (hReg.isSalient (by change m ∈ (C : Set _); rw [htop]; trivial)
      (by change -m ∈ (C : Set _); rw [htop]; trivial))
  let Fset : Set (EuclideanSpace ℝ (Fin d)) := {x ∈ (C : Set _) | inner ℝ m x = 0}
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ Fset
  have hm_Sorth : m ∈ Sᗮ := by
    rw [Submodule.mem_orthogonal']; intro y hy
    refine Submodule.span_induction (fun x hx ↦ hx.2) (inner_zero_right m)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [inner_add_right, h₁, h₂, add_zero])
      (fun a _ _ hx ↦ by rw [real_inner_smul_right, hx, mul_zero]) hy
  let bS := Module.finBasis ℝ S
  have hbS_mem (l : Fin (Module.finrank ℝ S)) :
      ∃ c : EuclideanSpace ℝ (Fin d) →₀ ℝ,
        (c.support : Set (EuclideanSpace ℝ (Fin d))) ⊆ Fset ∧
        (∑ x ∈ c.support, c x • x) = (bS l : EuclideanSpace ℝ (Fin d)) :=
    Submodule.mem_span_set.mp (bS l).property
  choose cS hcS_sub hcS_sum using hbS_mem
  let T : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.biUnion fun l ↦ (cS l).support
  have hT_sub : (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ Fset := by
    intro y hy; rw [Finset.mem_coe, Finset.mem_biUnion] at hy
    obtain ⟨l, _, hl⟩ := hy; exact hcS_sub l hl
  have hT_span : Submodule.span ℝ (T : Set (EuclideanSpace ℝ (Fin d))) = S := by
    refine le_antisymm (Submodule.span_mono hT_sub) fun z hz ↦ ?_
    have hz_val : ∑ l, (bS.repr ⟨z, hz⟩) l • (bS l : EuclideanSpace ℝ (Fin d)) = z := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        congrArg Subtype.val (bS.sum_repr ⟨z, hz⟩)
    rw [← hz_val]
    refine Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ ?_
    rw [← hcS_sum l]
    exact Submodule.sum_mem _ fun y hy ↦ Submodule.smul_mem _ _ <| Submodule.subset_span <|
      Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, hy⟩)
  let x₀ : EuclideanSpace ℝ (Fin d) := ∑ y ∈ T, y
  have hx₀_C : x₀ ∈ C := Submodule.sum_mem C.toSubmodule fun y hy ↦ (hT_sub hy).1
  have hx₀_orth : inner ℝ m x₀ = 0 := by
    rw [inner_sum]; exact Finset.sum_eq_zero fun y hy ↦ (hT_sub hy).2
  let P₀ : Matrix (Fin r) (Fin r) ℂ := ∑ i : Fin d, (x₀.ofLp i : ℂ) • M i
  have hP₀_psd : P₀.PosSemidef := ProperCone.mem_spectrahedralCone_iff.mp hx₀_C
  have hP₀_not_pd : ¬ P₀.PosDef := by
    intro hpd
    let L := Matrix.lmiHermCLM M hM
    have hLx₀_int : L x₀ ∈ interior (ProperCone.hermPsdCone (Fin r) : Set _) := by
      rw [ProperCone.mem_interior_hermPsdCone_iff, Matrix.toMatrix_lmiHermCLM]; exact hpd
    have hpre_sub : L ⁻¹' (ProperCone.hermPsdCone (Fin r) : Set _) ⊆ (C : Set _) := fun x hx ↦ by
      rw [SetLike.mem_coe, ProperCone.mem_spectrahedralCone_iff]
      simpa [L] using ProperCone.mem_hermPsdCone_iff.mp hx
    have hx₀_int : x₀ ∈ interior (C : Set _) :=
      mem_interior.mpr ⟨L ⁻¹' interior (ProperCone.hermPsdCone (Fin r) : Set _),
        (Set.preimage_mono interior_subset).trans hpre_sub,
        isOpen_interior.preimage L.continuous, Set.mem_preimage.mpr hLx₀_int⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀_int)
    have hm_norm_pos : 0 < ‖m‖ := norm_pos_iff.mpr hm_ne
    let δ : ℝ := ε / (2 * ‖m‖)
    have hδ_pos : 0 < δ := div_pos hε (by positivity)
    have hmem_C : x₀ - δ • m ∈ C := hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hδ_pos.le]
      have h1 : δ * ‖m‖ = ε / 2 := by dsimp only [δ]; field_simp [hm_norm_pos.ne']
      linarith)
    have hnn : 0 ≤ inner ℝ m (x₀ - δ • m) := by
      rw [real_inner_comm]; exact ProperCone.mem_innerDual.mp hm hmem_C
    rw [inner_sub_right, hx₀_orth, zero_sub, real_inner_smul_right,
      real_inner_self_eq_norm_sq] at hnn
    have hpos_prod : 0 < δ * ‖m‖ ^ 2 := mul_pos hδ_pos (sq_pos_of_pos hm_norm_pos)
    linarith
  have hnot_inj : ¬ Function.Injective P₀.mulVec := fun hinj ↦
    hP₀_not_pd (hP₀_psd.posDef_iff_mulVec_injective.mpr hinj)
  simp only [Function.Injective, not_forall] at hnot_inj
  obtain ⟨z₁, z₂, hz_eq, hz_ne⟩ := hnot_inj
  let w : Fin r → ℂ := z₁ - z₂
  have hw_norm_ne : ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin r))‖ ≠ 0 :=
    norm_ne_zero_iff.mpr fun h0 ↦ sub_ne_zero.mpr hz_ne (congrArg WithLp.ofLp h0)
  let v : Fin r → ℂ := (‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin r))‖⁻¹ : ℝ) • w
  have hv_norm : ‖WithLp.toLp 2 v‖ = 1 := by
    change ‖‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin r))‖⁻¹ •
      (WithLp.toLp 2 w : EuclideanSpace ℂ (Fin r))‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hw_norm_ne]
  have hP₀_v : P₀ *ᵥ v = 0 := by
    change P₀ *ᵥ (((‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin r))‖⁻¹ : ℝ) : ℂ) • w) = 0
    rw [Matrix.mulVec_smul, Matrix.mulVec_sub, hz_eq, sub_self, smul_zero]
  let Ψ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] (Fin r → ℂ) :=
    { toFun := fun x ↦ (∑ j : Fin d, (x.ofLp j : ℂ) • M j) *ᵥ v
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib, Matrix.add_mulVec]
      map_smul' := fun a x ↦ by
        ext k
        simp only [WithLp.ofLp_smul, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
          Complex.ofReal_mul, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
          Finset.mul_sum, Finset.sum_mul, RingHom.id_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring }
  have hΨ_T (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ T) : Ψ y = 0 := by
    let x_rest : EuclideanSpace ℝ (Fin d) := ∑ y' ∈ T.erase y, y'
    have hx₀_split : x₀ = y + x_rest := (Finset.add_sum_erase T id hy).symm
    let Py : Matrix (Fin r) (Fin r) ℂ := ∑ j : Fin d, (y.ofLp j : ℂ) • M j
    let Prest : Matrix (Fin r) (Fin r) ℂ := ∑ j : Fin d, (x_rest.ofLp j : ℂ) • M j
    have hPy_psd : Py.PosSemidef := ProperCone.mem_spectrahedralCone_iff.mp (hT_sub hy).1
    have hPrest_psd : Prest.PosSemidef := ProperCone.mem_spectrahedralCone_iff.mp <|
      Submodule.sum_mem C.toSubmodule fun y' hy' ↦ (hT_sub (Finset.mem_of_mem_erase hy')).1
    have hP_sum : Py + Prest = P₀ := by
      dsimp only [Py, Prest, P₀]; rw [hx₀_split, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [add_smul]
    have hq_sum : (star v ⬝ᵥ (Py *ᵥ v)).re + (star v ⬝ᵥ (Prest *ᵥ v)).re = 0 := by
      rw [← Complex.add_re, ← dotProduct_add, ← Matrix.add_mulVec, hP_sum, hP₀_v,
        dotProduct_zero, Complex.zero_re]
    have hq_y_nn : 0 ≤ (star v ⬝ᵥ (Py *ᵥ v)).re := hPy_psd.re_dotProduct_nonneg v
    have hq_rest_nn : 0 ≤ (star v ⬝ᵥ (Prest *ᵥ v)).re := hPrest_psd.re_dotProduct_nonneg v
    have hq_y_re : (star v ⬝ᵥ (Py *ᵥ v)).re = 0 := by linarith
    have hq_y_im : (star v ⬝ᵥ (Py *ᵥ v)).im = 0 :=
      (Complex.im_eq_zero_iff_isSelfAdjoint _).mpr
        (hPy_psd.isHermitian.star_dotProduct_mulVec_comm v v)
    exact hPy_psd.dotProduct_mulVec_zero_iff.mp (Complex.ext hq_y_re hq_y_im)
  have hS_ker : S ≤ LinearMap.ker Ψ := hT_span ▸ Submodule.span_le.mpr hΨ_T
  have heig (i : Fin d) : M i *ᵥ v = (m.ofLp i : ℂ) • v := by
    let zi : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ) - (m.ofLp i) • u
    have hzi_orth : inner ℝ m zi = 0 := by
      rw [inner_sub_right, real_inner_smul_right, hmu, mul_one, PiLp.inner_apply,
        Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    have hΨ_zi : Ψ zi = 0 := hS_ker
      (mem_subspace_of_inner_eq_zero_of_finrank_eq_sub_one hd_pos hfacet hm_ne hm_Sorth hzi_orth)
    have hΨ_ei : Ψ (EuclideanSpace.single i (1 : ℝ)) = M i *ᵥ v := by
      change (∑ j : Fin d, ((EuclideanSpace.single i (1 : ℝ)).ofLp j : ℂ) • M j) *ᵥ v = M i *ᵥ v
      congr 1; rw [Finset.sum_eq_single i]; · simp
      · intro j _ hj; simp [hj.symm]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    have hΨ_u : Ψ u = v := by
      change (∑ j : Fin d, (u.ofLp j : ℂ) • M j) *ᵥ v = v; rw [hunital, Matrix.one_mulVec]
    rw [map_sub, map_smul, hΨ_ei, hΨ_u, sub_eq_zero] at hΨ_zi
    exact hΨ_zi.trans (by ext k; simp [Complex.real_smul])
  obtain ⟨U, Mtilde, hMtilde_herm, hU_split⟩ :=
    unitary_blockDiagSplit_one_of_eigenvector hr M hM hv_norm heig
  exact ⟨hr, U, Mtilde, hMtilde_herm, hU_split⟩

/-- **General Bhardwaj–Rostalski–Sanyal facet block-splitting**: if `(M i)` is a Hermitian matrix
tuple whose classical spectrahedral cone `C` is regular and `m ∈ C* \ {0}` defines a
`(d - 1)`-dimensional facet `F = {x ∈ C | ⟪m, x⟫ = 0}`, then `1 ≤ r` and there exist an invertible
matrix `A ∈ GL(r, ℂ)` and Hermitian matrices `Mtilde i` of size `(r - 1) × (r - 1)` such that
`Aᴴ * M i * A = diag(m_i, Mtilde i)` for all `i`. -/
theorem exists_blockDiagSplit_of_facet {d r : ℕ}
    (M : Fin d → Matrix (Fin r) (Fin r) ℂ) (hM : ∀ i, (M i).IsHermitian)
    (hReg : (ProperCone.spectrahedralCone M hM).IsRegular)
    {m : EuclideanSpace ℝ (Fin d)}
    (hm : m ∈ ProperCone.innerDual (ProperCone.spectrahedralCone M hM :
      Set (EuclideanSpace ℝ (Fin d))))
    (hm_ne : m ≠ 0)
    (hfacet : Module.finrank ℝ (Submodule.span ℝ
      {x ∈ (ProperCone.spectrahedralCone M hM : Set (EuclideanSpace ℝ (Fin d))) |
        inner ℝ m x = 0}) = d - 1) :
    ∃ (hr : 1 ≤ r) (A : Matrix.GeneralLinearGroup (Fin r) ℂ)
      (Mtilde : Fin d → Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ),
      (∀ i, (Mtilde i).IsHermitian) ∧
        ∀ i, (A : Matrix (Fin r) (Fin r) ℂ)ᴴ * M i * (A : Matrix (Fin r) (Fin r) ℂ) =
          Matrix.blockDiagSplit hr !![(m.ofLp i : ℂ)] (Mtilde i) := by
  classical
  open scoped MatrixOrder in
  let C := ProperCone.spectrahedralCone M hM
  obtain ⟨u₀, hu₀⟩ := hReg.isSolid
  have hmu₀_pos : 0 < inner ℝ m u₀ := by
    rw [real_inner_comm]
    exact ProperCone.inner_pos_of_mem_interior_of_mem_innerDual hu₀ hm hm_ne
  let u : EuclideanSpace ℝ (Fin d) := (inner ℝ m u₀)⁻¹ • u₀
  have hu : u ∈ interior (C : Set (EuclideanSpace ℝ (Fin d))) := by
    let hsmul : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
      Homeomorph.smul (Units.mk0 (inner ℝ m u₀)⁻¹ (inv_ne_zero hmu₀_pos.ne'))
    have himg : (C : Set (EuclideanSpace ℝ (Fin d))) = hsmul '' (C : Set _) := by
      ext x; simp only [Set.mem_image]
      refine ⟨fun hx ↦ ⟨(inner ℝ m u₀) • x, C.smul_mem hx hmu₀_pos.le,
        inv_smul_smul₀ hmu₀_pos.ne' x⟩,
        fun ⟨y, hy, hyx⟩ ↦ hyx ▸ C.smul_mem hy (inv_nonneg.mpr hmu₀_pos.le)⟩
    rw [himg, ← hsmul.image_interior]; exact ⟨u₀, hu₀, rfl⟩
  have hmu : inner ℝ m u = 1 := by
    simp only [u, real_inner_smul_right, inv_mul_cancel₀ hmu₀_pos.ne']
  obtain ⟨r₁, M', W₁, W₂, hM'_herm, hM'_unital, hM'_eq, hM_eq, hspec_eq, _, _⟩ :=
    exists_unital_reduction_of_mem_interior_spectrahedralCone hM hu
  have hC_eq : ProperCone.spectrahedralCone M' hM'_herm = C :=
    ProperCone.ext fun x ↦ by
      rw [ProperCone.mem_spectrahedralCone_iff, ProperCone.mem_spectrahedralCone_iff,
        ← Matrix.mem_spectrahedralCone_iff, ← Matrix.mem_spectrahedralCone_iff, hspec_eq]
  obtain ⟨hr₁, U₁, M₁tilde, hM₁tilde_herm, hU₁_split⟩ :=
    exists_unitary_blockDiagSplit_of_facet M' hM'_herm (hC_eq.symm ▸ hReg) (hC_eq.symm ▸ hu)
      hM'_unital (hC_eq.symm ▸ hm) hm_ne hmu (hC_eq.symm ▸ hfacet)
  let W₁U : Matrix (Fin r) (Fin r₁) ℂ := W₁ * (U₁ : Matrix (Fin r₁) (Fin r₁) ℂ)
  let P₀ : Matrix (Fin r) (Fin r) ℂ := ∑ i : Fin d, (u.ofLp i : ℂ) • M i
  have hP₀_eq : P₀ = W₂ᴴ * W₂ := by
    dsimp only [P₀]
    calc ∑ i : Fin d, (u.ofLp i : ℂ) • M i
        = ∑ i : Fin d, W₂ᴴ * ((u.ofLp i : ℂ) • M' i) * W₂ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hM_eq i, Matrix.mul_smul, Matrix.smul_mul]
      _ = W₂ᴴ * (∑ i : Fin d, (u.ofLp i : ℂ) • M' i) * W₂ := by rw [rect_mul_sum, rect_sum_mul]
      _ = W₂ᴴ * W₂ := by rw [hM'_unital, Matrix.mul_one]
  have hW₁W₂_sq : (W₁ᴴ * W₂ᴴ) * (W₂ * W₁) = 1 := by
    calc (W₁ᴴ * W₂ᴴ) * (W₂ * W₁) = W₁ᴴ * (W₂ᴴ * W₂) * W₁ := by simp only [Matrix.mul_assoc]
      _ = ∑ i : Fin d, (u.ofLp i : ℂ) • M' i := by
          rw [← hP₀_eq]; dsimp only [P₀]; rw [rect_mul_sum, rect_sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [hM'_eq i, Matrix.mul_smul, Matrix.smul_mul]
      _ = 1 := hM'_unital
  let T : Matrix (Fin r₁) (Fin r₁) ℂ := W₂ * W₁
  have hT_right_inv : T * (W₁ᴴ * W₂ᴴ) = 1 := mul_eq_one_comm.mp hW₁W₂_sq
  let C₁ : Matrix (Fin r) (Fin r₁) ℂ := W₁U
  let C₁inv : Matrix (Fin r₁) (Fin r) ℂ :=
    (U₁ : Matrix (Fin r₁) (Fin r₁) ℂ)ᴴ * (W₁ᴴ * W₂ᴴ) * W₂
  have hU₁_id : (U₁ : Matrix (Fin r₁) (Fin r₁) ℂ)ᴴ * (U₁ : Matrix (Fin r₁) (Fin r₁) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U₁.property
  have hC₁inv_C₁ : C₁inv * C₁ = 1 := by
    dsimp only [C₁inv, C₁, W₁U]
    calc ((U₁ : Matrix (Fin r₁) (Fin r₁) ℂ)ᴴ * (W₁ᴴ * W₂ᴴ) * W₂) *
            (W₁ * (U₁ : Matrix (Fin r₁) (Fin r₁) ℂ))
        = (U₁ : Matrix (Fin r₁) (Fin r₁) ℂ)ᴴ * ((W₁ᴴ * W₂ᴴ) * (W₂ * W₁)) *
            (U₁ : Matrix (Fin r₁) (Fin r₁) ℂ) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hW₁W₂_sq, Matrix.mul_one, hU₁_id]
  let K : Submodule ℂ (EuclideanSpace ℂ (Fin r)) := LinearMap.ker (Matrix.toEuclideanLin P₀)
  let r₀ : ℕ := Module.finrank ℂ K
  have hK_eq_kerW₂ : K = LinearMap.ker (Matrix.toEuclideanLin W₂) := by
    ext x; simp only [K, LinearMap.mem_ker]
    refine ⟨fun hx ↦ ?_, fun hx ↦ by
      apply (WithLp.ext_iff 2).mpr
      have hkx : W₂ *ᵥ x.ofLp = 0 := congrArg WithLp.ofLp hx
      change P₀ *ᵥ x.ofLp = 0
      rw [hP₀_eq, ← Matrix.mulVec_mulVec, hkx, Matrix.mulVec_zero]⟩
    have h0 : star (W₂ *ᵥ x.ofLp) ⬝ᵥ (W₂ *ᵥ x.ofLp) = 0 := by
      have hp : P₀ *ᵥ x.ofLp = 0 := congrArg WithLp.ofLp hx
      have h1 : star x.ofLp ⬝ᵥ (P₀ *ᵥ x.ofLp) = 0 := by rw [hp, dotProduct_zero]
      simpa only [hP₀_eq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_conjTranspose, star_star] using h1
    apply (WithLp.ext_iff 2).mpr
    exact dotProduct_star_self_eq_zero.mp h0
  have hrange_W₂ : LinearMap.range (Matrix.toEuclideanLin W₂) = ⊤ := by
    rw [eq_top_iff]; rintro y -
    refine ⟨Matrix.toEuclideanLin (W₁ * W₁ᴴ * W₂ᴴ) y, (WithLp.ext_iff 2).mpr ?_⟩
    change W₂ *ᵥ ((W₁ * W₁ᴴ * W₂ᴴ) *ᵥ y.ofLp) = y.ofLp
    rw [Matrix.mulVec_mulVec]
    have hmul : W₂ * (W₁ * W₁ᴴ * W₂ᴴ) = 1 := by
      calc W₂ * (W₁ * W₁ᴴ * W₂ᴴ) = T * (W₁ᴴ * W₂ᴴ) := by simp only [T, Matrix.mul_assoc]
        _ = 1 := hT_right_inv
    rw [hmul, Matrix.one_mulVec]
  have hr_sum : r₁ + r₀ = r := by
    have hrk := LinearMap.finrank_range_add_finrank_ker (Matrix.toEuclideanLin W₂)
    rw [hrange_W₂, finrank_top, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      ← hK_eq_kerW₂] at hrk
    exact hrk
  have hr : 1 ≤ r := by omega
  let b₀ := stdOrthonormalBasis ℂ K
  let V₀ : Matrix (Fin r) (Fin r₀) ℂ :=
    Matrix.of fun k j ↦ ((b₀ j : EuclideanSpace ℂ (Fin r)).ofLp k)
  have hW₂V₀ : W₂ * V₀ = 0 := by
    ext l j
    have hmem : (b₀ j : EuclideanSpace ℂ (Fin r)) ∈ LinearMap.ker (Matrix.toEuclideanLin W₂) := by
      rw [← hK_eq_kerW₂]; exact (b₀ j).property
    have hker : W₂ *ᵥ (fun x ↦ V₀ x j) = 0 := congrArg WithLp.ofLp hmem
    exact congrFun hker l
  have hMV₀ (i : Fin d) : M i * V₀ = 0 := by
    rw [hM_eq i, Matrix.mul_assoc, hW₂V₀, Matrix.mul_zero]
  have hV₀M (i : Fin d) : V₀ᴴ * M i = 0 := by
    simpa [Matrix.conjTranspose_mul, (hM i).eq] using congrArg Matrix.conjTranspose (hMV₀ i)
  let Q : Matrix (Fin r) (Fin r₁) ℂ := (1 - V₀ * V₀ᴴ) * C₁
  let Am : Matrix (Fin r) (Fin r) ℂ :=
    Matrix.of fun k j ↦
      if hj : (j : ℕ) < r₁ then Q k ⟨j, hj⟩ else V₀ k ⟨(j : ℕ) - r₁, by omega⟩
  let Bm : Matrix (Fin r) (Fin r) ℂ :=
    Matrix.of fun j k ↦
      if hj : (j : ℕ) < r₁ then C₁inv ⟨j, hj⟩ k else V₀ᴴ ⟨(j : ℕ) - r₁, by omega⟩ k
  have hV₀_id : V₀ᴴ * V₀ = 1 := by
    ext j₁ j₂; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V₀, Matrix.of_apply,
      Matrix.one_apply]
    have hinner : (∑ x : Fin r, star ((b₀ j₁ : EuclideanSpace ℂ (Fin r)).ofLp x) *
        (b₀ j₂ : EuclideanSpace ℂ (Fin r)).ofLp x) =
        ⟪(b₀ j₁ : EuclideanSpace ℂ (Fin r)), (b₀ j₂ : EuclideanSpace ℂ (Fin r))⟫_ℂ := by
      simp [PiLp.inner_apply, mul_comm]
    rw [hinner, ← Submodule.coe_inner K, orthonormal_iff_ite.mp b₀.orthonormal]
  have hC₁inv_Q : C₁inv * Q = 1 := by
    have hC₁inv_V₀ : C₁inv * V₀ = 0 := by
      dsimp only [C₁inv]; rw [Matrix.mul_assoc, hW₂V₀, Matrix.mul_zero]
    calc C₁inv * ((1 - V₀ * V₀ᴴ) * C₁)
        = (C₁inv - (C₁inv * V₀) * V₀ᴴ) * C₁ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hC₁inv_V₀, Matrix.zero_mul, sub_zero, hC₁inv_C₁]
  have hV₀_Q : V₀ᴴ * Q = 0 := by
    calc V₀ᴴ * ((1 - V₀ * V₀ᴴ) * C₁)
        = (V₀ᴴ - (V₀ᴴ * V₀) * V₀ᴴ) * C₁ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hV₀_id, Matrix.one_mul, sub_self, Matrix.zero_mul]
  have hBm_Am : Bm * Am = 1 := by
    have hC₁inv_V₀ : C₁inv * V₀ = 0 := by
      dsimp only [C₁inv]; rw [Matrix.mul_assoc, hW₂V₀, Matrix.mul_zero]
    ext j₁ j₂; rw [Matrix.mul_apply, Matrix.one_apply]; simp only [Bm, Am, Matrix.of_apply]
    by_cases hj₁ : (j₁ : ℕ) < r₁ <;> by_cases hj₂ : (j₂ : ℕ) < r₁
    · simp only [hj₁, hj₂, ↓reduceDIte]
      have hentry := congrFun (congrFun hC₁inv_Q ⟨j₁, hj₁⟩) ⟨j₂, hj₂⟩
      rw [Matrix.mul_apply, Matrix.one_apply] at hentry
      exact hentry.trans (by simp [Fin.ext_iff])
    · have hne : j₁ ≠ j₂ := fun h ↦ hj₂ (congrArg Fin.val h ▸ hj₁)
      simp only [hj₁, hj₂, ↓reduceDIte, hne, ↓reduceIte]
      simpa [Matrix.mul_apply] using
        congrFun (congrFun hC₁inv_V₀ ⟨j₁, hj₁⟩) ⟨(j₂ : ℕ) - r₁, by omega⟩
    · have hne : j₁ ≠ j₂ := fun h ↦ hj₁ (congrArg Fin.val h ▸ hj₂)
      simp only [hj₁, hj₂, ↓reduceDIte, hne, ↓reduceIte]
      simpa [Matrix.mul_apply] using congrFun (congrFun hV₀_Q ⟨(j₁ : ℕ) - r₁, by omega⟩) ⟨j₂, hj₂⟩
    · simp only [hj₁, hj₂, ↓reduceDIte]
      have hentry := congrFun (congrFun hV₀_id ⟨(j₁ : ℕ) - r₁, by omega⟩) ⟨(j₂ : ℕ) - r₁, by omega⟩
      rw [Matrix.mul_apply, Matrix.one_apply] at hentry
      have heq_iff :
          (⟨(j₁ : ℕ) - r₁, by omega⟩ : Fin r₀) = ⟨(j₂ : ℕ) - r₁, by omega⟩ ↔ j₁ = j₂ := by
        simp only [Fin.ext_iff]; omega
      exact hentry.trans (by simp [heq_iff])
  let A_gl : Matrix.GeneralLinearGroup (Fin r) ℂ := ⟨Am, Bm, mul_eq_one_comm.mp hBm_Am, hBm_Am⟩
  let Mtilde : Fin d → Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ := fun i ↦
    Matrix.of fun a b ↦
      if ha : (a : ℕ) < r₁ - 1 then
        if hb : (b : ℕ) < r₁ - 1 then M₁tilde i ⟨a, ha⟩ ⟨b, hb⟩ else 0
      else 0
  have hMtilde_herm (i : Fin d) : (Mtilde i).IsHermitian := by
    ext a b; simp only [Mtilde, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases ha : (a : ℕ) < r₁ - 1 <;> by_cases hb : (b : ℕ) < r₁ - 1
    · simp only [ha, hb, ↓reduceDIte]
      simpa [Matrix.conjTranspose_apply] using
        congrFun (congrFun (hM₁tilde_herm i) ⟨a, ha⟩) ⟨b, hb⟩
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
  refine ⟨hr, A_gl, Mtilde, hMtilde_herm, fun i ↦ ?_⟩
  have hMQ (i : Fin d) : M i * Q = M i * C₁ := by
    calc M i * ((1 - V₀ * V₀ᴴ) * C₁)
        = (M i - (M i * V₀) * V₀ᴴ) * C₁ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = M i * C₁ := by rw [hMV₀ i, Matrix.zero_mul, sub_zero]
  have hQM (i : Fin d) : Qᴴ * M i = C₁ᴴ * M i := by
    simpa only [Matrix.conjTranspose_mul, (hM i).eq] using congrArg Matrix.conjTranspose (hMQ i)
  have hblock₁ (j₁ j₂ : Fin r₁) :
      (Qᴴ * M i * Q) j₁ j₂ =
      Matrix.blockDiagSplit hr₁ !![(m.ofLp i : ℂ)] (M₁tilde i) j₁ j₂ := by
    rw [hQM i, Matrix.mul_assoc, hMQ i, ← Matrix.mul_assoc, ← hU₁_split i]
    exact congrFun (congrFun (by
      simp only [C₁, W₁U, hM'_eq i, Matrix.conjTranspose_mul, Matrix.mul_assoc]; rfl) j₁) j₂
  ext j₁ j₂
  change (Amᴴ * M i * Am) j₁ j₂ = Matrix.blockDiagSplit hr !![(m.ofLp i : ℂ)] (Mtilde i) j₁ j₂
  by_cases hj₁ : (j₁ : ℕ) < r₁ <;> by_cases hj₂ : (j₂ : ℕ) < r₁
  · have lhs_eq : (Amᴴ * M i * Am) j₁ j₂ = (Qᴴ * M i * Q) ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Am, Matrix.of_apply,
        hj₁, hj₂, ↓reduceDIte]
    rw [lhs_eq, hblock₁ ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩, Matrix.blockDiagSplit_apply,
      Matrix.blockDiagSplit_apply]
    by_cases hk₁ : (j₁ : ℕ) < 1 <;> by_cases hk₂ : (j₂ : ℕ) < 1
    · simp [hk₁, hk₂]
    · simp [hk₁, hk₂]
    · simp [hk₁, hk₂]
    · have ha : (j₁ : ℕ) - 1 < r₁ - 1 := by omega
      have hb : (j₂ : ℕ) - 1 < r₁ - 1 := by omega
      simp [hk₁, hk₂, Mtilde, ha, hb]
  · have lhs_eq : (Amᴴ * M i * Am) j₁ j₂ =
        (Qᴴ * (M i * V₀)) ⟨j₁, hj₁⟩ ⟨(j₂ : ℕ) - r₁, by omega⟩ := by
      rw [← Matrix.mul_assoc]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Am, Matrix.of_apply,
        hj₁, hj₂, ↓reduceDIte]
    rw [lhs_eq, hMV₀ i, Matrix.mul_zero, Matrix.zero_apply, Matrix.blockDiagSplit_apply]
    have hk₂ : ¬ (j₂ : ℕ) < 1 := by omega
    by_cases hk₁ : (j₁ : ℕ) < 1
    · simp [hk₁, hk₂]
    · have ha : (j₁ : ℕ) - 1 < r₁ - 1 := by omega
      have hb : ¬ (j₂ : ℕ) - 1 < r₁ - 1 := by omega
      simp [hk₁, hk₂, Mtilde, ha, hb]
  · have lhs_eq : (Amᴴ * M i * Am) j₁ j₂ =
        ((V₀ᴴ * M i) * Q) ⟨(j₁ : ℕ) - r₁, by omega⟩ ⟨j₂, hj₂⟩ := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Am, Matrix.of_apply,
        hj₁, hj₂, ↓reduceDIte]
    rw [lhs_eq, hV₀M i, Matrix.zero_mul, Matrix.zero_apply, Matrix.blockDiagSplit_apply]
    have hk₁ : ¬ (j₁ : ℕ) < 1 := by omega
    by_cases hk₂ : (j₂ : ℕ) < 1
    · simp [hk₁, hk₂]
    · have ha : ¬ (j₁ : ℕ) - 1 < r₁ - 1 := by omega
      simp [hk₁, hk₂, Mtilde, ha]
  · have lhs_eq : (Amᴴ * M i * Am) j₁ j₂ =
        (V₀ᴴ * (M i * V₀)) ⟨(j₁ : ℕ) - r₁, by omega⟩ ⟨(j₂ : ℕ) - r₁, by omega⟩ := by
      rw [← Matrix.mul_assoc]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Am, Matrix.of_apply,
        hj₁, hj₂, ↓reduceDIte]
    rw [lhs_eq, hMV₀ i, Matrix.mul_zero, Matrix.zero_apply, Matrix.blockDiagSplit_apply]
    have hk₁ : ¬ (j₁ : ℕ) < 1 := by omega
    have hk₂ : ¬ (j₂ : ℕ) < 1 := by omega
    have ha : ¬ (j₁ : ℕ) - 1 < r₁ - 1 := by omega
    simp [hk₁, hk₂, Mtilde, ha]

end FacetSplitting

end Matrix


end
