module

public import PaperLib.Geometry.Convex.PolyhedralFan.Basic
public import PaperLib.Geometry.Convex.SphericalPolytope.AffineModel
public import Mathlib.Geometry.Convex.Cone.Dual

import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Geometry.Convex.Cone.Face.Exposed
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Hyperplane-Arrangement Fans, Spherical Complexes, and Common Refinements

Hyperplane-arrangement polyhedral fans, spherical polyhedral complexes, existence of antipodally
invariant common refinements, and refinement-membership criteria:

- **Hyperplane-arrangement fan (`Convex.halfspaceOfSign`, `Convex.signMeet`, `Convex.coneOfSign`,
  `Convex.arrangementFan`)**: finite, finitely generated (via `PointedCone.DualFG` and
  Minkowski–Weyl), salient (when `⨅ f ∈ S, LinearMap.ker f = ⊥`), face-closed, meeting in common
  faces via sign-vector meet `pos ⊓ neg = zero`, complete, and invariant under `-LinearMap.id`.
- **Spherical complexes and common refinements (`Convex.IsSphericalComplex`,
  `Convex.subdivisionPieces`, `Convex.IsCommonSphericalRefinement`)**: finite complexes of
  spherical polytopes closed under nonempty spherical faces and meeting in common spherical faces,
  with pairwise disjoint `sphericalRelint` for distinct members.
- **Common refinement and membership criteria (`Convex.exists_commonSphericalRefinement`,
  `Convex.sphericalRefinement_subset_of_inter_relint_nonempty`,
  `Convex.sphericalRefinement_subset_iff_of_refines`)**: existence of an antipodally invariant
  common refinement for any finite family of spherical polytopes, and the two refinement
  membership criteria.
- **Euclidean witness**: the coordinate-hyperplane arrangement fan on `EuclideanSpace ℝ (Fin 2)`
  and a concrete spherical complex check on the positive orthant spherical `1`-polytope.

## Main declarations

- `Convex.halfspaceOfSign`, `Convex.signMeet`, `Convex.coneOfSign`, `Convex.arrangementFan`,
  `Convex.isComplete_arrangementFan`, `Convex.neg_mem_arrangementFan_cones`,
  `Convex.mapEquiv_neg_arrangementFan`.
- `Convex.IsSphericalComplex`, `Convex.IsSphericalComplex.eq_of_mem_sphericalRelint`,
  `Convex.IsSphericalComplex.disjoint_sphericalRelint`, `Convex.subdivisionPieces`,
  `Convex.IsCommonSphericalRefinement`.
- `Convex.exists_commonSphericalRefinement`,
  `Convex.sphericalRefinement_subset_of_inter_relint_nonempty`,
  `Convex.sphericalRefinement_subset_iff_of_refines`,
  `Convex.exists_mem_refinement_of_isCommonSphericalRefinement`.
- `Convex.coordDualFinTwo`, `Convex.arrangementFan_coordDualFinTwo_complete`,
  `Convex.orthantSphericalComplexFinTwo`, `Convex.isSphericalComplex_orthantFinTwo`.

## References

* Hehui Wu, Ningyuan Yang, *A Chain-Level Borsuk--Ulam Obstruction Proof of Norine's
  Antipodal-Coloring Conjecture*, arXiv:2607.19276 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter Topology
open scoped Pointwise RealInnerProductSpace

namespace Convex

/-! ### 1. Sign-vector cones and hyperplane-arrangement fans -/

section SignCones

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The closed half-space or hyperplane cone determined by a linear functional `f` and a sign
`s : SignType` (`pos ↦ {f ≥ 0}`, `neg ↦ {f ≤ 0}`, `zero ↦ ker f`). -/
def halfspaceOfSign (f : Module.Dual ℝ E) (s : SignType) : PointedCone ℝ E :=
  match s with
  | .zero => PointedCone.ofSubmodule (LinearMap.ker f)
  | .pos => PointedCone.dual LinearMap.id {f}
  | .neg => PointedCone.dual LinearMap.id {-f}

/-- Membership in `halfspaceOfSign f .zero`. -/
theorem mem_halfspaceOfSign_zero {f : Module.Dual ℝ E} {x : E} :
    x ∈ halfspaceOfSign f .zero ↔ f x = 0 := by simp [halfspaceOfSign]

/-- Membership in `halfspaceOfSign f .pos`. -/
theorem mem_halfspaceOfSign_pos {f : Module.Dual ℝ E} {x : E} :
    x ∈ halfspaceOfSign f .pos ↔ 0 ≤ f x := by simp [halfspaceOfSign, PointedCone.mem_dual]

/-- Membership in `halfspaceOfSign f .neg`. -/
theorem mem_halfspaceOfSign_neg {f : Module.Dual ℝ E} {x : E} :
    x ∈ halfspaceOfSign f .neg ↔ f x ≤ 0 := by simp [halfspaceOfSign, PointedCone.mem_dual]

/-- Negating `halfspaceOfSign f s` negates the sign `s`. -/
@[simp] theorem halfspaceOfSign_neg (f : Module.Dual ℝ E) (s : SignType) :
    -halfspaceOfSign f s = halfspaceOfSign f (-s) := by
  ext x; simp only [Submodule.mem_neg]
  cases s with
  | zero =>
    rw [show -SignType.zero = .zero from rfl, mem_halfspaceOfSign_zero, mem_halfspaceOfSign_zero,
      map_neg, neg_eq_zero]
  | pos =>
    rw [show -SignType.pos = .neg from rfl, mem_halfspaceOfSign_pos, mem_halfspaceOfSign_neg,
      map_neg, neg_nonneg]
  | neg =>
    rw [show -SignType.neg = .pos from rfl, mem_halfspaceOfSign_neg, mem_halfspaceOfSign_pos,
      map_neg, neg_nonpos]

/-- Sign-vector meet operation on `SignType` (`pos ⊓ pos = pos`, `neg ⊓ neg = neg`, and all
other pairs yield `zero`, in particular `pos ⊓ neg = zero`). -/
def signMeet (a b : SignType) : SignType :=
  match a, b with
  | .pos, .pos => .pos
  | .neg, .neg => .neg
  | _, _ => .zero

theorem signMeet_pos_pos : signMeet .pos .pos = .pos := rfl

theorem signMeet_neg_neg : signMeet .neg .neg = .neg := rfl

theorem signMeet_pos_neg : signMeet .pos .neg = .zero := rfl

theorem signMeet_neg_pos : signMeet .neg .pos = .zero := rfl

theorem signMeet_zero_left (b : SignType) : signMeet .zero b = .zero := by cases b <;> rfl

theorem signMeet_zero_right (a : SignType) : signMeet a .zero = .zero := by cases a <;> rfl

/-- Intersection of two signed half-spaces for `f` corresponds to `signMeet`. -/
theorem halfspaceOfSign_inf (f : Module.Dual ℝ E) (a b : SignType) :
    halfspaceOfSign f a ⊓ halfspaceOfSign f b = halfspaceOfSign f (signMeet a b) := by
  cases a <;> cases b <;> ext x <;>
    simp only [Submodule.mem_inf, mem_halfspaceOfSign_zero, mem_halfspaceOfSign_pos,
      mem_halfspaceOfSign_neg, signMeet] <;>
    exact ⟨fun h ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩

/-- The cone `coneOfSign S σ` cut out by a finite set of dual functionals `S` and a sign vector
`σ : S → SignType`. -/
def coneOfSign (S : Finset (Module.Dual ℝ E)) (σ : S → SignType) : PointedCone ℝ E :=
  ⨅ f : S, halfspaceOfSign f.val (σ f)

/-- Definitional unfolding of `Convex.coneOfSign`. -/
theorem coneOfSign_def (S : Finset (Module.Dual ℝ E)) (σ : S → SignType) :
    coneOfSign S σ = ⨅ f : S, halfspaceOfSign f.val (σ f) := rfl

/-- Membership characterization for `Convex.coneOfSign`. -/
@[simp, grind =] theorem mem_coneOfSign_iff {S : Finset (Module.Dual ℝ E)} {σ : S → SignType}
    {x : E} : x ∈ coneOfSign S σ ↔ ∀ f : S, x ∈ halfspaceOfSign f.val (σ f) := by
  simp [coneOfSign_def]

/-- Intersection of two sign-vector cones `coneOfSign S σ₁ ⊓ coneOfSign S σ₂` equals
`coneOfSign S (fun f ↦ signMeet (σ₁ f) (σ₂ f))`. -/
theorem coneOfSign_inf (S : Finset (Module.Dual ℝ E)) (σ₁ σ₂ : S → SignType) :
    coneOfSign S σ₁ ⊓ coneOfSign S σ₂ = coneOfSign S (fun f ↦ signMeet (σ₁ f) (σ₂ f)) := by
  ext x; simp only [Submodule.mem_inf, mem_coneOfSign_iff]
  refine ⟨fun ⟨h₁, h₂⟩ f ↦ halfspaceOfSign_inf f.val (σ₁ f) (σ₂ f) ▸ ⟨h₁ f, h₂ f⟩, fun h ↦
    ⟨fun f ↦ by have hf := h f; rw [← halfspaceOfSign_inf] at hf; exact hf.1,
     fun f ↦ by have hf := h f; rw [← halfspaceOfSign_inf] at hf; exact hf.2⟩⟩

/-- Negating a sign-vector cone negates the sign vector. -/
@[simp] theorem coneOfSign_neg (S : Finset (Module.Dual ℝ E)) (σ : S → SignType) :
    -coneOfSign S σ = coneOfSign S (fun f ↦ -(σ f)) := by
  ext x; simp only [Submodule.mem_neg, mem_coneOfSign_iff]
  refine forall_congr' fun f ↦ ?_
  rw [← halfspaceOfSign_neg]; rfl

/-- Every point `x : E` belongs to `coneOfSign S (fun f ↦ SignType.sign (f.1 x))`. -/
theorem mem_coneOfSign_sign (S : Finset (Module.Dual ℝ E)) (x : E) :
    x ∈ coneOfSign S (fun f ↦ SignType.sign (f.val x)) := by
  classical rw [mem_coneOfSign_iff]
  intro f; rcases lt_trichotomy (f.val x) 0 with hneg | hzero | hpos
  · rw [_root_.sign_neg hneg]; exact mem_halfspaceOfSign_neg.mpr hneg.le
  · rw [hzero, _root_.sign_zero]; exact mem_halfspaceOfSign_zero.mpr hzero
  · rw [_root_.sign_pos hpos]; exact mem_halfspaceOfSign_pos.mpr hpos.le

/-- `coneOfSign S σ₁ ⊓ coneOfSign S σ₂` is a face of `coneOfSign S σ₁`. -/
theorem coneOfSign_inf_isFaceOf_left (S : Finset (Module.Dual ℝ E)) (σ₁ σ₂ : S → SignType) :
    (coneOfSign S σ₁ ⊓ coneOfSign S σ₂).IsFaceOf (coneOfSign S σ₁) := by
  classical
  rw [coneOfSign_inf]
  let J : Finset S := Finset.univ.filter fun f ↦ signMeet (σ₁ f) (σ₂ f) = .zero ∧ σ₁ f ≠ .zero
  let g : S → Module.Dual ℝ E := fun f ↦ match σ₁ f with
    | .pos => f.val | .neg => -f.val | .zero => 0
  let φ : Module.Dual ℝ E := ∑ f ∈ J, g f
  have hg_nn (f : S) (x : E) (hx : x ∈ coneOfSign S σ₁) : 0 ≤ g f x := by
    have hf := mem_coneOfSign_iff.mp hx f
    cases hσ : σ₁ f with
    | zero => simp [g, hσ]
    | pos => simp only [g, hσ]; rw [hσ] at hf; exact mem_halfspaceOfSign_pos.mp hf
    | neg => simp only [g, hσ, LinearMap.neg_apply, neg_nonneg]; rw [hσ] at hf
             exact mem_halfspaceOfSign_neg.mp hf
  have hφ_nn : ∀ x ∈ coneOfSign S σ₁, 0 ≤ φ x := fun x hx ↦ by
    rw [LinearMap.sum_apply]; exact Finset.sum_nonneg fun f _ ↦ hg_nn f x hx
  have heq : coneOfSign S (fun f ↦ signMeet (σ₁ f) (σ₂ f)) =
      coneOfSign S σ₁ ⊓ PointedCone.ofSubmodule (LinearMap.ker φ) := by
    ext x
    simp only [mem_coneOfSign_iff, Submodule.mem_inf, PointedCone.mem_ofSubmodule_iff,
      LinearMap.mem_ker, φ, LinearMap.sum_apply]
    constructor
    · intro hx
      refine ⟨fun f ↦ (halfspaceOfSign_inf f.val (σ₁ f) (σ₂ f) ▸ hx f).1,
        Finset.sum_eq_zero fun f hf ↦ ?_⟩
      have hf0 := hx f
      rw [(Finset.mem_filter.mp hf).2.1, mem_halfspaceOfSign_zero] at hf0
      cases hσ : σ₁ f <;> simp [g, hσ, hf0]
    · rintro ⟨hx₁, hsum⟩ f
      have hx₁' : x ∈ coneOfSign S σ₁ := mem_coneOfSign_iff.mpr hx₁
      by_cases hfJ : f ∈ J
      · have hg0 : g f x = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun f' _ ↦ hg_nn f' x hx₁').mp hsum f hfJ
        have hmeet := (Finset.mem_filter.mp hfJ).2.1
        have hne0 := (Finset.mem_filter.mp hfJ).2.2
        rw [hmeet, mem_halfspaceOfSign_zero]
        cases hσ : σ₁ f <;> simp_all [g]
      · have hnot : ¬ (signMeet (σ₁ f) (σ₂ f) = .zero ∧ σ₁ f ≠ .zero) :=
          fun h ↦ hfJ (Finset.mem_filter.mpr ⟨Finset.mem_univ f, h⟩)
        cases h₁ : σ₁ f <;> cases h₂ : σ₂ f <;> simp [h₁, h₂, signMeet] at hnot ⊢ <;>
          simpa [h₁] using hx₁ f
  rw [heq]; exact PointedCone.isFaceOf_inf_ker hφ_nn

/-- If `⨅ f ∈ S, LinearMap.ker f = ⊥`, every sign-vector cone `coneOfSign S σ` is salient. -/
theorem coneOfSign_salient {S : Finset (Module.Dual ℝ E)}
    (hS : ⨅ f ∈ S, LinearMap.ker f = ⊥) (σ : S → SignType) :
    (coneOfSign S σ : ConvexCone ℝ E).Salient := by
  intro x hx hne hnx; apply hne
  have hker : x ∈ ⨅ f ∈ S, LinearMap.ker f := by
    rw [Submodule.mem_iInf]; intro f; rw [Submodule.mem_iInf]; intro hf
    have h1 := mem_coneOfSign_iff.mp hx ⟨f, hf⟩
    have h2 := mem_coneOfSign_iff.mp hnx ⟨f, hf⟩
    rw [LinearMap.mem_ker]
    cases hσ : σ ⟨f, hf⟩ with
    | zero => rw [hσ] at h1; exact mem_halfspaceOfSign_zero.mp h1
    | pos =>
      rw [hσ, mem_halfspaceOfSign_pos] at h1 h2; simp only [map_neg] at h2; linarith
    | neg =>
      rw [hσ, mem_halfspaceOfSign_neg] at h1 h2; simp only [map_neg] at h2; linarith
  exact (Submodule.mem_bot ℝ).mp (hS ▸ hker)

private noncomputable def dualGeneratorsOfSign (S : Finset (Module.Dual ℝ E))
    (σ : S → SignType) : Finset (Module.Dual ℝ E) := by
  classical
  exact (S.attach.filter (fun f ↦ σ f = .pos ∨ σ f = .zero)).image Subtype.val ∪
    (S.attach.filter (fun f ↦ σ f = .neg ∨ σ f = .zero)).image fun f ↦ -f.val

private lemma dual_dualGeneratorsOfSign_eq (S : Finset (Module.Dual ℝ E)) (σ : S → SignType) :
    PointedCone.dual (LinearMap.id : Module.Dual ℝ E →ₗ[ℝ] Module.Dual ℝ E)
      (dualGeneratorsOfSign S σ : Set (Module.Dual ℝ E)) = coneOfSign S σ := by
  classical
  ext x
  simp only [PointedCone.mem_dual, LinearMap.id_apply, Finset.mem_coe, dualGeneratorsOfSign,
    Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
    mem_coneOfSign_iff]
  constructor
  · intro hx f
    cases hσ : σ f with
    | zero =>
      have hp : 0 ≤ f.val x := hx (Or.inl ⟨f, Or.inr hσ, rfl⟩)
      have hn : 0 ≤ (-f.val) x := hx (Or.inr ⟨f, Or.inr hσ, rfl⟩)
      rw [mem_halfspaceOfSign_zero]; linarith [show (-f.val) x = -f.val x from rfl]
    | pos => exact mem_halfspaceOfSign_pos.mpr (hx (Or.inl ⟨f, Or.inl hσ, rfl⟩))
    | neg =>
      have hn : 0 ≤ (-f.val) x := hx (Or.inr ⟨f, Or.inl hσ, rfl⟩)
      rw [mem_halfspaceOfSign_neg]; linarith [show (-f.val) x = -f.val x from rfl]
  · rintro hx g (⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩)
    · have hf' := hx f; rcases hf with h | h <;> rw [h] at hf'
      · exact mem_halfspaceOfSign_pos.mp hf'
      · exact (mem_halfspaceOfSign_zero.mp hf').ge
    · have hf' := hx f; rcases hf with h | h <;> rw [h] at hf'
      · simp [mem_halfspaceOfSign_neg.mp hf']
      · simp [mem_halfspaceOfSign_zero.mp hf']

variable [Module.Finite ℝ E]

/-- Every sign-vector cone `coneOfSign S σ` in a finite-dimensional real vector space is finitely
generated. -/
theorem coneOfSign_fg (S : Finset (Module.Dual ℝ E)) (σ : S → SignType) :
    (coneOfSign S σ).FG :=
  PointedCone.fg_iff_dualFG.mpr ⟨dualGeneratorsOfSign S σ, dual_dualGeneratorsOfSign_eq S σ⟩

private lemma isFaceOf_coneOfSign_exists {S : Finset (Module.Dual ℝ E)} {σ : S → SignType}
    {τ : PointedCone ℝ E} (hτ : τ.IsFaceOf (coneOfSign S σ)) :
    ∃ σ' : S → SignType, τ = coneOfSign S σ' := by
  classical
  obtain ⟨φ, hφ_nn, hφ_eq⟩ := hτ.exists_nonneg_linear_inf_ker (coneOfSign_fg S σ)
  let T := dualGeneratorsOfSign S σ
  have hT_eq := dual_dualGeneratorsOfSign_eq S σ
  have hφ_hull : φ ∈ PointedCone.hull ℝ (T : Set (Module.Dual ℝ E)) := by
    by_contra hnot
    obtain ⟨Ψ, hΨ_nn, hΨ_lt⟩ :=
      (Submodule.fg_span T.finite_toSet : (PointedCone.hull ℝ (T : Set (Module.Dual ℝ E))).FG)
        |>.exists_cone_dual_nonneg_and_lt_zero hnot
    let x : E := (Module.evalEquiv ℝ E).symm Ψ
    have hxC : x ∈ coneOfSign S σ := by
      rw [← hT_eq, PointedCone.mem_dual]
      intro g hg; simpa [x] using hΨ_nn g (PointedCone.subset_hull hg)
    have hφx : φ x = Ψ φ := by simp [x]
    linarith [hφ_nn x hxC]
  obtain ⟨c, hsupp, hc0, hsum⟩ := PointedCone.mem_hull_set.mp hφ_hull
  let σ' : S → SignType := fun f ↦ if ∀ y ∈ τ, f.val y = 0 then .zero else σ f
  refine ⟨σ', le_antisymm (fun y hy ↦ mem_coneOfSign_iff.mpr fun f ↦ ?_) ?_⟩
  · by_cases hzero : ∀ z ∈ τ, f.val z = 0
    · dsimp only [σ']; split_ifs
      exact mem_halfspaceOfSign_zero.mpr (hzero y hy)
    · dsimp only [σ']; split_ifs
      exact mem_coneOfSign_iff.mp (hτ.le hy) f
  · have hsub : coneOfSign S σ' ≤ coneOfSign S σ := fun x hx ↦ mem_coneOfSign_iff.mpr fun f ↦ by
      have hf := mem_coneOfSign_iff.mp hx f
      dsimp only [σ'] at hf
      split_ifs at hf
      · rw [mem_halfspaceOfSign_zero] at hf
        cases hσ : σ f with
        | zero => exact mem_halfspaceOfSign_zero.mpr hf
        | pos => exact mem_halfspaceOfSign_pos.mpr hf.ge
        | neg => exact mem_halfspaceOfSign_neg.mpr hf.le
      · exact hf
    rw [← hφ_eq]
    refine fun x hx ↦ ⟨hsub hx, ?_⟩
    change φ x = 0
    rw [← hsum, Finsupp.sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun g hg ↦ ?_
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rcases eq_or_ne (c g) 0 with hcg | hcg
    · simp [hcg]
    · have hcg_pos : 0 < c g := lt_of_le_of_ne (hc0 g) (Ne.symm hcg)
      have hg_tau : ∀ y ∈ τ, g y = 0 := fun y hy ↦ by
        have hgy_nn : ∀ g' ∈ c.support, 0 ≤ c g' * g' y := fun g' hg' ↦
          mul_nonneg (hc0 g') (by
            have hyC : y ∈ coneOfSign S σ := hτ.le hy
            rw [← hT_eq, PointedCone.mem_dual] at hyC
            exact hyC (hsupp hg'))
        have hy_sum : ∑ g' ∈ c.support, c g' * g' y = 0 := by
          have hyker : φ y = 0 := (hφ_eq.symm ▸ hy).2
          rw [← hsum, Finsupp.sum, LinearMap.sum_apply] at hyker
          simpa [LinearMap.smul_apply, smul_eq_mul] using hyker
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg hgy_nn).mp hy_sum g hg
        exact (mul_eq_zero.mp h0).resolve_left hcg_pos.ne'
      have hgT : g ∈ T := hsupp hg
      simp only [T, dualGeneratorsOfSign, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_attach, true_and] at hgT
      rcases hgT with ⟨f, -, rfl⟩ | ⟨f, -, rfl⟩
      · have hzero : ∀ y ∈ τ, f.val y = 0 := hg_tau
        have hf0 : f.val x = 0 := by
          have hxf := mem_coneOfSign_iff.mp hx f
          dsimp only [σ'] at hxf; split_ifs at hxf
          exact mem_halfspaceOfSign_zero.mp hxf
        simp [hf0]
      · have hzero : ∀ y ∈ τ, f.val y = 0 := fun y hy ↦ by simpa using hg_tau y hy
        have hf0 : f.val x = 0 := by
          have hxf := mem_coneOfSign_iff.mp hx f
          dsimp only [σ'] at hxf; split_ifs at hxf
          exact mem_halfspaceOfSign_zero.mp hxf
        simp [hf0]

/-- The **hyperplane-arrangement polyhedral fan** `arrangementFan S hS` cut out by a finite set of
dual functionals `S` with `⨅ f ∈ S, LinearMap.ker f = ⊥`. -/
noncomputable def arrangementFan (S : Finset (Module.Dual ℝ E))
    (hS : ⨅ f ∈ S, LinearMap.ker f = ⊥) : PolyhedralFan E where
  cones := Set.range (coneOfSign S)
  finite_cones := Set.finite_range (coneOfSign S)
  isFG := by rintro _ ⟨σ, rfl⟩; exact coneOfSign_fg S σ
  salient := by rintro _ ⟨σ, rfl⟩; exact coneOfSign_salient hS σ
  mem_of_isFaceOf := by
    rintro _ τ ⟨σ, rfl⟩ hτ
    obtain ⟨σ', rfl⟩ := isFaceOf_coneOfSign_exists hτ
    exact ⟨σ', rfl⟩
  inf_isFaceOf_left := by
    rintro _ _ ⟨σ₁, rfl⟩ ⟨σ₂, rfl⟩; exact coneOfSign_inf_isFaceOf_left S σ₁ σ₂

/-- Definitional unfolding of `(arrangementFan S hS).cones`. -/
theorem arrangementFan_cones_def (S : Finset (Module.Dual ℝ E))
    (hS : ⨅ f ∈ S, LinearMap.ker f = ⊥) :
    (arrangementFan S hS).cones = Set.range (coneOfSign S) := rfl

@[simp, grind =] theorem mem_arrangementFan_cones {S : Finset (Module.Dual ℝ E)}
    {hS : ⨅ f ∈ S, LinearMap.ker f = ⊥} {σ : PointedCone ℝ E} :
    σ ∈ (arrangementFan S hS).cones ↔ ∃ s : S → SignType, coneOfSign S s = σ := Iff.rfl

/-- Every hyperplane-arrangement fan `arrangementFan S hS` is complete. -/
theorem isComplete_arrangementFan (S : Finset (Module.Dual ℝ E))
    (hS : ⨅ f ∈ S, LinearMap.ker f = ⊥) : (arrangementFan S hS).IsComplete :=
  (arrangementFan S hS).isComplete_iff.mpr fun x ↦
    ⟨coneOfSign S (fun f ↦ SignType.sign (f.val x)), ⟨_, rfl⟩, mem_coneOfSign_sign S x⟩

/-- Negation maps cones of `arrangementFan S hS` to cones of `arrangementFan S hS`. -/
theorem neg_mem_arrangementFan_cones {S : Finset (Module.Dual ℝ E)}
    {hS : ⨅ f ∈ S, LinearMap.ker f = ⊥} {σ : PointedCone ℝ E}
    (hσ : σ ∈ (arrangementFan S hS).cones) : -σ ∈ (arrangementFan S hS).cones := by
  obtain ⟨s, rfl⟩ := mem_arrangementFan_cones.mp hσ
  exact ⟨fun f ↦ -(s f), (coneOfSign_neg S s).symm⟩

/-- `arrangementFan S hS` is invariant under negation `-LinearMap.id`. -/
theorem mapEquiv_neg_arrangementFan (S : Finset (Module.Dual ℝ E))
    (hS : ⨅ f ∈ S, LinearMap.ker f = ⊥) :
    (arrangementFan S hS).mapEquiv
        (LinearEquiv.mk (-LinearMap.id) Neg.neg (fun _ ↦ by simp) (fun _ ↦ by simp)) =
      arrangementFan S hS := by
  let e : E ≃ₗ[ℝ] E :=
    LinearEquiv.mk (-LinearMap.id) Neg.neg (fun _ ↦ by simp) (fun _ ↦ by simp)
  ext τ; rw [PolyhedralFan.mem_mapEquiv_cones]
  have hmap_neg (C : PointedCone ℝ E) : PointedCone.map (e : E →ₗ[ℝ] E) C = -C := by
    ext x; simp only [PointedCone.mem_map, Submodule.mem_neg, LinearEquiv.coe_toLinearMap]
    exact ⟨fun ⟨y, hy, h⟩ ↦ (show y = -x by simpa [e] using congrArg Neg.neg h) ▸ hy,
      fun h ↦ ⟨-x, h, by simp [e]⟩⟩
  refine ⟨fun ⟨σ, hσ, hEq⟩ ↦ hEq ▸ hmap_neg σ ▸ neg_mem_arrangementFan_cones hσ, fun hτ ↦ ?_⟩
  refine ⟨-τ, neg_mem_arrangementFan_cones hτ, ?_⟩
  rw [hmap_neg, neg_neg]

/-- Any cone cut out by a subset `T ⊆ S` is the union of the cones of `arrangementFan S hS`
contained in it. -/
theorem eq_biUnion_arrangementFan_of_dual {S T : Finset (Module.Dual ℝ E)}
    (hS : ⨅ f ∈ S, LinearMap.ker f = ⊥) (hTS : T ⊆ S) :
    (PointedCone.dual (LinearMap.id : Module.Dual ℝ E →ₗ[ℝ] Module.Dual ℝ E)
      (T : Set (Module.Dual ℝ E)) : Set E) =
      ⋃ D ∈ {D ∈ (arrangementFan S hS).cones |
        D ≤ PointedCone.dual LinearMap.id (T : Set (Module.Dual ℝ E))}, (D : Set E) := by
  refine Subset.antisymm (fun x hx ↦ ?_) (iUnion₂_subset fun D hD ↦ hD.2)
  let σ : S → SignType := fun f ↦ SignType.sign (f.val x)
  have hxσ : x ∈ coneOfSign S σ := mem_coneOfSign_sign S x
  have hle : coneOfSign S σ ≤ PointedCone.dual LinearMap.id (T : Set (Module.Dual ℝ E)) := by
    intro y hy
    rw [PointedCone.mem_dual]
    intro f hf
    have hfS : f ∈ S := hTS hf
    have hfx : 0 ≤ f x := by simpa [PointedCone.mem_dual] using hx hf
    have hyf := mem_coneOfSign_iff.mp hy ⟨f, hfS⟩
    rcases hfx.eq_or_lt with h0 | hpos
    · have hσ0 : σ ⟨f, hfS⟩ = .zero := by simp [σ, ← h0]
      rw [hσ0, mem_halfspaceOfSign_zero] at hyf; simp [hyf]
    · have hσp : σ ⟨f, hfS⟩ = .pos := _root_.sign_pos hpos
      rw [hσp, mem_halfspaceOfSign_pos] at hyf; simpa using hyf
  exact mem_iUnion₂.mpr ⟨coneOfSign S σ, ⟨⟨σ, rfl⟩, hle⟩, hxσ⟩

end SignCones

/-! ### 2. Spherical polyhedral complexes and common refinements -/

section ComplexDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A finite collection `K` of spherical polytopes is a **spherical polyhedral complex** if it is
closed under nonempty spherical faces and every nonempty intersection of two members is a common
spherical face. -/
def IsSphericalComplex (K : Finset (Σ j, SphericalPolytope E j)) : Prop :=
  (∀ ⦃j : ℕ⦄ ⦃P : SphericalPolytope E j⦄, ⟨j, P⟩ ∈ K →
    ∀ ⦃k : ℕ⦄ ⦃Q : SphericalPolytope E k⦄, IsSphericalFace (P : Set E) (Q : Set E) → ⟨k, Q⟩ ∈ K) ∧
  ∀ ⦃j₁ j₂ : ℕ⦄ ⦃P₁ : SphericalPolytope E j₁⦄ ⦃P₂ : SphericalPolytope E j₂⦄,
    ⟨j₁, P₁⟩ ∈ K → ⟨j₂, P₂⟩ ∈ K → ((P₁ : Set E) ∩ (P₂ : Set E)).Nonempty →
      IsSphericalFace (P₁ : Set E) ((P₁ : Set E) ∩ (P₂ : Set E)) ∧
        IsSphericalFace (P₂ : Set E) ((P₁ : Set E) ∩ (P₂ : Set E))

/-- Definitional unfolding of `Convex.IsSphericalComplex`. -/
theorem isSphericalComplex_def (K : Finset (Σ j, SphericalPolytope E j)) :
    IsSphericalComplex K =
      ((∀ ⦃j : ℕ⦄ ⦃P : SphericalPolytope E j⦄, ⟨j, P⟩ ∈ K →
        ∀ ⦃k : ℕ⦄ ⦃Q : SphericalPolytope E k⦄, IsSphericalFace (P : Set E) (Q : Set E) →
          ⟨k, Q⟩ ∈ K) ∧
      ∀ ⦃j₁ j₂ : ℕ⦄ ⦃P₁ : SphericalPolytope E j₁⦄ ⦃P₂ : SphericalPolytope E j₂⦄,
        ⟨j₁, P₁⟩ ∈ K → ⟨j₂, P₂⟩ ∈ K → ((P₁ : Set E) ∩ (P₂ : Set E)).Nonempty →
          IsSphericalFace (P₁ : Set E) ((P₁ : Set E) ∩ (P₂ : Set E)) ∧
            IsSphericalFace (P₂ : Set E) ((P₁ : Set E) ∩ (P₂ : Set E))) := rfl

/-- Characterization of `Convex.IsSphericalComplex`. -/
theorem isSphericalComplex_iff {K : Finset (Σ j, SphericalPolytope E j)} :
    IsSphericalComplex K ↔
      (∀ ⦃j : ℕ⦄ ⦃P : SphericalPolytope E j⦄, ⟨j, P⟩ ∈ K →
        ∀ ⦃k : ℕ⦄ ⦃Q : SphericalPolytope E k⦄, IsSphericalFace (P : Set E) (Q : Set E) →
          ⟨k, Q⟩ ∈ K) ∧
      ∀ ⦃j₁ j₂ : ℕ⦄ ⦃P₁ : SphericalPolytope E j₁⦄ ⦃P₂ : SphericalPolytope E j₂⦄,
        ⟨j₁, P₁⟩ ∈ K → ⟨j₂, P₂⟩ ∈ K → ((P₁ : Set E) ∩ (P₂ : Set E)).Nonempty →
          IsSphericalFace (P₁ : Set E) ((P₁ : Set E) ∩ (P₂ : Set E)) ∧
            IsSphericalFace (P₂ : Set E) ((P₁ : Set E) ∩ (P₂ : Set E)) := Iff.rfl

/-- Two members of a spherical complex whose `sphericalRelint`s meet are equal. -/
theorem IsSphericalComplex.eq_of_mem_sphericalRelint {K : Finset (Σ j, SphericalPolytope E j)}
    (hK : IsSphericalComplex K) {j₁ j₂ : ℕ} {P₁ : SphericalPolytope E j₁}
    {P₂ : SphericalPolytope E j₂} (h₁ : ⟨j₁, P₁⟩ ∈ K) (h₂ : ⟨j₂, P₂⟩ ∈ K)
    {x : E} (hx₁ : x ∈ sphericalRelint (P₁ : Set E))
    (hx₂ : x ∈ sphericalRelint (P₂ : Set E)) :
    (⟨j₁, P₁⟩ : Σ j, SphericalPolytope E j) = ⟨j₂, P₂⟩ := by
  have hx1P : x ∈ (P₁ : Set E) := sphericalRelint_subset P₁.isSphericalPolytope hx₁
  have hx2P : x ∈ (P₂ : Set E) := sphericalRelint_subset P₂.isSphericalPolytope hx₂
  obtain ⟨hf₁, hf₂⟩ := hK.2 h₁ h₂ ⟨x, hx1P, hx2P⟩
  have hEq₁ : (P₁ : Set E) ∩ (P₂ : Set E) = P₁ :=
    hf₁.eq_of_inter_sphericalRelint_nonempty P₁.isSphericalPolytope ⟨x, ⟨hx1P, hx2P⟩, hx₁⟩
  have hEq₂ : (P₁ : Set E) ∩ (P₂ : Set E) = P₂ :=
    hf₂.eq_of_inter_sphericalRelint_nonempty P₂.isSphericalPolytope ⟨x, ⟨hx1P, hx2P⟩, hx₂⟩
  exact SphericalPolytope.sigma_eq_of_coe_eq (hEq₁.symm.trans hEq₂)

/-- Distinct members of a spherical complex have disjoint `sphericalRelint`. -/
theorem IsSphericalComplex.disjoint_sphericalRelint {K : Finset (Σ j, SphericalPolytope E j)}
    (hK : IsSphericalComplex K) {j₁ j₂ : ℕ} {P₁ : SphericalPolytope E j₁}
    {P₂ : SphericalPolytope E j₂} (h₁ : ⟨j₁, P₁⟩ ∈ K) (h₂ : ⟨j₂, P₂⟩ ∈ K)
    (hne : (⟨j₁, P₁⟩ : Σ j, SphericalPolytope E j) ≠ ⟨j₂, P₂⟩) :
    Disjoint (sphericalRelint (P₁ : Set E)) (sphericalRelint (P₂ : Set E)) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne (hK.eq_of_mem_sphericalRelint h₁ h₂ hx₁ hx₂)

/-- The finite set of `j`-dimensional members of `K` contained in `P : SphericalPolytope E j`. -/
noncomputable def subdivisionPieces (K : Finset (Σ j, SphericalPolytope E j))
    {j : ℕ} (P : SphericalPolytope E j) : Finset (SphericalPolytope E j) := by
  classical
  let S : Set (SphericalPolytope E j) := {Q | ⟨j, Q⟩ ∈ K ∧ (Q : Set E) ⊆ (P : Set E)}
  let ι : SphericalPolytope E j → Σ k, SphericalPolytope E k := fun Q ↦ ⟨j, Q⟩
  have hι : Function.Injective ι := fun Q₁ Q₂ h ↦ SetLike.coe_injective
    (by simpa [ι] using congrArg (fun q : Σ k, SphericalPolytope E k ↦ (q.2 : Set E)) h)
  have hSfin : S.Finite := (K.finite_toSet.preimage hι.injOn).subset fun Q hQ ↦ hQ.1
  exact hSfin.toFinset

@[simp, grind =] theorem mem_subdivisionPieces_iff {K : Finset (Σ j, SphericalPolytope E j)}
    {j : ℕ} {P Q : SphericalPolytope E j} :
    Q ∈ subdivisionPieces K P ↔ ⟨j, Q⟩ ∈ K ∧ (Q : Set E) ⊆ (P : Set E) := by
  classical simp [subdivisionPieces]

/-- `K` is a **common spherical refinement** of `F` if `K` is a spherical complex such that for
every `⟨j, P⟩ ∈ F`, `subdivisionPieces K P` is a face-to-face spherical subdivision of `P`. -/
def IsCommonSphericalRefinement (K F : Finset (Σ j, SphericalPolytope E j)) : Prop :=
  IsSphericalComplex K ∧
    ∀ ⦃j : ℕ⦄ ⦃P : SphericalPolytope E j⦄, ⟨j, P⟩ ∈ F →
      IsSphericalSubdivision P (subdivisionPieces K P)

/-- Definitional unfolding of `Convex.IsCommonSphericalRefinement`. -/
theorem isCommonSphericalRefinement_def (K F : Finset (Σ j, SphericalPolytope E j)) :
    IsCommonSphericalRefinement K F =
      (IsSphericalComplex K ∧
        ∀ ⦃j : ℕ⦄ ⦃P : SphericalPolytope E j⦄, ⟨j, P⟩ ∈ F →
          IsSphericalSubdivision P (subdivisionPieces K P)) := rfl

/-- Characterization of `Convex.IsCommonSphericalRefinement`. -/
theorem isCommonSphericalRefinement_iff {K F : Finset (Σ j, SphericalPolytope E j)} :
    IsCommonSphericalRefinement K F ↔
      IsSphericalComplex K ∧
        ∀ ⦃j : ℕ⦄ ⦃P : SphericalPolytope E j⦄, ⟨j, P⟩ ∈ F →
          IsSphericalSubdivision P (subdivisionPieces K P) := Iff.rfl

end ComplexDefs

/-! ### 3. Common refinement existence and refinement membership criteria -/

section CommonRefinement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma biUnion_filter_affineDim_eq_of_isPolytope_subset
    {Q : Set E} (hQ : IsPolytope Q) (_ : Q.Nonempty)
    {𝔉 : Finset (Set E)} (hclosed : ∀ A ∈ 𝔉, IsClosed A)
    (hcov : Q ⊆ ⋃ A ∈ 𝔉, A) :
    Q ⊆ ⋃ A ∈ 𝔉.filter (fun A ↦ affineDim Q ≤ affineDim A), A := by
  classical
  intro y hyQ
  let ℬ := 𝔉.filter fun A ↦ affineDim A < affineDim Q
  let 𝒯 := 𝔉.filter fun A ↦ affineDim Q ≤ affineDim A
  have hy_cl : y ∈ closure (intrinsicInterior ℝ Q) := by
    rw [closure_intrinsicInterior_eq_of_isClosed (IsPolytope.convex hQ)
      (IsPolytope.isCompact hQ).isClosed]
    exact hyQ
  have hex_step (n : ℕ) : ∃ A ∈ 𝒯, ∃ z ∈ Q, dist z y < ((n : ℝ) + 1)⁻¹ ∧ z ∈ A := by
    let r : ℝ := ((n : ℝ) + 1)⁻¹
    have hr : 0 < r := by positivity
    obtain ⟨p, hp_int, hp_dist⟩ := Metric.mem_closure_iff.mp hy_cl r hr
    have hp_ball : p ∈ Metric.ball y r := Metric.mem_ball'.mpr hp_dist
    let U : Set E := Q ∩ Metric.ball y r
    have hpU : p ∈ U := ⟨intrinsicInterior_subset hp_int, hp_ball⟩
    have hUconv : Convex ℝ U := (IsPolytope.convex hQ).inter (convex_ball y r)
    have hUspan : affineSpan ℝ U = affineSpan ℝ Q := by
      refine le_antisymm (affineSpan_mono ℝ inter_subset_left) ?_
      have hdir : (affineSpan ℝ Q).direction ≤ (affineSpan ℝ U).direction := fun v hv ↦ by
        rw [direction_affineSpan] at hv ⊢
        have hcont : ContinuousAt (fun t : ℝ ↦ p + t • v) 0 := by fun_prop
        have hball_nhds : (fun t : ℝ ↦ p + t • v) ⁻¹' Metric.ball y r ∈ 𝓝 (0 : ℝ) :=
          hcont.preimage_mem_nhds (by simpa using Metric.isOpen_ball.mem_nhds hp_ball)
        have hQ_ev := TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hp_int
          (direction_affineSpan ℝ Q ▸ hv)
        obtain ⟨ε, ⟨hεQ, hεball⟩, hεpos⟩ :=
          ((hQ_ev.and hball_nhds).filter_mono nhdsWithin_le_nhds |>.and
            (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
        have hpos : (0 : ℝ) < ε := mem_Ioi.mp hεpos
        have hεU : p + ε • v ∈ U := ⟨hεQ, hεball⟩
        have hvsub : ε • v ∈ vectorSpan ℝ U := by
          simpa [vsub_eq_sub, add_sub_cancel_left] using vsub_mem_vectorSpan ℝ hεU hpU
        simpa [inv_smul_smul₀ hpos.ne'] using (vectorSpan ℝ U).smul_mem ε⁻¹ hvsub
      intro w hwQ
      have hvw : w -ᵥ p ∈ (affineSpan ℝ U).direction :=
        hdir (AffineSubspace.vsub_mem_direction hwQ
          (subset_affineSpan ℝ Q (intrinsicInterior_subset hp_int)))
      simpa [vsub_vadd] using
        AffineSubspace.vadd_mem_of_mem_direction hvw (subset_affineSpan ℝ U hpU)
    have hnot_sub : ¬ U ⊆ ⋃ S ∈ ℬ.image (affineSpan ℝ), (S : Set E) := by
      refine not_subset_biUnion_proper_affineSubspace ⟨p, hpU⟩ hUconv _ fun S hS hle ↦ ?_
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hS
      have hdim_lt : affineDim A < affineDim Q := (Finset.mem_filter.mp hA).2
      have hdir_le : (affineSpan ℝ U).direction ≤ (affineSpan ℝ A).direction :=
        AffineSubspace.direction_le hle
      have hdim_le : affineDim Q ≤ affineDim A := by
        rw [affineDim_eq_finrank_direction_affineSpan Q,
          affineDim_eq_finrank_direction_affineSpan A, ← hUspan]
        exact Submodule.finrank_mono hdir_le
      omega
    rw [not_subset] at hnot_sub
    obtain ⟨z, ⟨hzQ, hzball⟩, hznot⟩ := hnot_sub
    obtain ⟨A, hA𝔉, hzA⟩ := mem_iUnion₂.mp (hcov hzQ)
    have hnotℬ : A ∉ ℬ := fun hAℬ ↦ hznot (mem_iUnion₂.mpr
      ⟨affineSpan ℝ A, Finset.mem_image_of_mem _ hAℬ, subset_affineSpan ℝ A hzA⟩)
    have hA𝒯 : A ∈ 𝒯 := Finset.mem_filter.mpr ⟨hA𝔉, by_contra fun hlt ↦
      hnotℬ (Finset.mem_filter.mpr ⟨hA𝔉, Nat.lt_of_not_ge hlt⟩)⟩
    exact ⟨A, hA𝒯, z, hzQ, Metric.mem_ball.mp hzball, hzA⟩
  choose A hA𝒯 z _ hzdist hzA using hex_step
  have hex_inf : ∃ A₀ ∈ 𝒯, {n : ℕ | A n = A₀}.Infinite := by
    by_contra hnot; push Not at hnot
    have hfin : (⋃ A₀ ∈ 𝒯, {n : ℕ | A n = A₀}).Finite := 𝒯.finite_toSet.biUnion hnot
    exact Set.infinite_univ (hfin.subset fun n _ ↦ mem_iUnion₂.mpr ⟨A n, hA𝒯 n, rfl⟩)
  obtain ⟨A₀, hA₀𝒯, hinf⟩ := hex_inf
  have hfreq : ∃ᶠ n in atTop, z n ∈ A₀ := Filter.frequently_atTop.mpr fun N ↦ by
    obtain ⟨n, hn_inf, hn_ge⟩ := hinf.exists_gt N
    exact ⟨n, hn_ge.le, (hn_inf : A n = A₀) ▸ hzA n⟩
  have h1n : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [one_div] using hdiv
  have htend : Tendsto z atTop (𝓝 y) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hzdist n).le) h1n
  exact mem_iUnion₂.mpr ⟨A₀, hA₀𝒯,
    (hclosed A₀ (Finset.mem_filter.mp hA₀𝒯).1).mem_of_frequently_of_tendsto hfreq htend⟩

/-- **Existence of antipodally invariant common refinements**: every finite family `F` of
spherical polytopes admits a finite common refinement `K`, which is closed under `.neg` whenever `F`
is closed under `.neg`. -/
theorem exists_commonSphericalRefinement (F : Finset (Σ j, SphericalPolytope E j)) :
    ∃ K : Finset (Σ j, SphericalPolytope E j),
      IsCommonSphericalRefinement K F ∧
        ((∀ ⦃j : ℕ⦄ ⦃P : SphericalPolytope E j⦄, ⟨j, P⟩ ∈ F → ⟨j, P.neg⟩ ∈ F) →
          ∀ ⦃j : ℕ⦄ ⦃Q : SphericalPolytope E j⦄, ⟨j, Q⟩ ∈ K → ⟨j, Q.neg⟩ ∈ K) := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · refine ⟨∅, ⟨⟨fun _ _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ _ _ _ h ↦ (Finset.notMem_empty _ h).elim⟩,
      fun _ _ h ↦ (Finset.notMem_empty _ h).elim⟩,
      fun _ _ _ h ↦ (Finset.notMem_empty _ h).elim⟩
  · have hDual_ex : ∀ p : Σ j, SphericalPolytope E j, p ∈ F →
        ∃ S_p : Finset (Module.Dual ℝ E),
          PointedCone.dual (LinearMap.id : Module.Dual ℝ E →ₗ[ℝ] Module.Dual ℝ E)
            (S_p : Set (Module.Dual ℝ E)) = p.2.cone := fun p _ ↦
      PointedCone.fg_iff_dualFG.mp p.2.cone_fg
    choose S_p hS_p using hDual_ex
    let S : Finset (Module.Dual ℝ E) := F.attach.biUnion fun p ↦ S_p p.val p.property
    have hS : ⨅ f ∈ S, LinearMap.ker f = ⊥ := by
      obtain ⟨p₀, hp₀⟩ := hFne
      refine le_antisymm (fun x hx ↦ ?_) bot_le
      have hx_dual (y : E) (hy : y ∈ ⨅ f ∈ S, LinearMap.ker f) : y ∈ p₀.2.cone := by
        rw [← hS_p p₀ hp₀, PointedCone.mem_dual]
        intro f hf
        have hfS : f ∈ S := Finset.mem_biUnion.mpr ⟨⟨p₀, hp₀⟩, Finset.mem_attach _ _, hf⟩
        rw [Submodule.mem_iInf] at hy
        have hy' := hy f; rw [Submodule.mem_iInf] at hy'
        simp [LinearMap.mem_ker.mp (hy' hfS)]
      have hx1 := hx_dual x hx
      have hx2 := hx_dual (-x) (Submodule.neg_mem _ hx)
      by_contra hne
      exact p₀.2.cone_salient x hx1 hne hx2
    let fan := arrangementFan S hS
    let Kset : Set (Σ j, SphericalPolytope E j) :=
      {q | q.2.cone ∈ fan.cones ∧ ∃ p ∈ F, q.2.cone ≤ p.2.cone}
    have hKfin : Kset.Finite := by
      have hinj : Set.InjOn (fun q : Σ j, SphericalPolytope E j ↦ q.2.cone) Kset := by
        intro q₁ _ q₂ _ hcone
        apply SphericalPolytope.sigma_eq_of_coe_eq
        have hcone' : q₁.2.cone = q₂.2.cone := hcone
        rw [q₁.2.coe_eq_sphere_inter_cone, q₂.2.coe_eq_sphere_inter_cone, hcone']
      refine (fan.finite_cones.subset ?_).of_finite_image hinj
      rintro D ⟨q, hq, rfl⟩; exact hq.1
    let K := hKfin.toFinset
    have mem_K_iff {j : ℕ} {Q : SphericalPolytope E j} :
        ⟨j, Q⟩ ∈ K ↔ Q.cone ∈ fan.cones ∧ ∃ p ∈ F, Q.cone ≤ p.2.cone := by
      simp [K, Kset]
    have hK_complex : IsSphericalComplex K := by
      refine ⟨fun j P hP k Q hPQ ↦ ?_, fun j₁ j₂ P₁ P₂ h₁ h₂ hne ↦ ?_⟩
      · obtain ⟨hPfan, p, hpF, hPp⟩ := mem_K_iff.mp hP
        have hQface : Q.cone.IsFaceOf P.cone := by
          simpa [SphericalPolytope.cone_def] using hPQ.cone_isFaceOf
        exact mem_K_iff.mpr ⟨fan.mem_of_isFaceOf hPfan hQface, p, hpF, hQface.le.trans hPp⟩
      · have h₁fan := (mem_K_iff.mp h₁).1; have h₂fan := (mem_K_iff.mp h₂).1
        have hinter_sp : (P₁ : Set E) ∩ (P₂ : Set E) =
            Metric.sphere (0 : E) 1 ∩ ((P₁.cone ⊓ P₂.cone : PointedCone ℝ E) : Set E) := by
          rw [P₁.coe_eq_sphere_inter_cone, P₂.coe_eq_sphere_inter_cone]
          ext x; simp only [Set.mem_inter_iff, SetLike.mem_coe, Submodule.mem_inf]; tauto
        have hneD : P₁.cone ⊓ P₂.cone ≠ ⊥ := by
          rw [← sphere_inter_cone_nonempty_iff, ← hinter_sp]; exact hne
        exact ⟨⟨P₁.cone ⊓ P₂.cone, P₁.cone_def ▸ fan.inf_isFaceOf_left h₁fan h₂fan, hneD,
            hinter_sp⟩,
          ⟨P₁.cone ⊓ P₂.cone, P₂.cone_def ▸ fan.inf_isFaceOf_right h₁fan h₂fan, hneD,
            hinter_sp⟩⟩
    refine ⟨K, ⟨hK_complex, fun j P hPF ↦ ?_⟩, fun hFneg j Q hQK ↦ ?_⟩
    · refine ⟨?_, fun Q₁ hQ₁ Q₂ hQ₂ hne ↦ hK_complex.disjoint_sphericalRelint
        (mem_subdivisionPieces_iff.mp hQ₁).1 (mem_subdivisionPieces_iff.mp hQ₂).1
        (fun heq ↦ hne (SetLike.coe_injective (by
          simpa using congrArg (fun q : Σ k, SphericalPolytope E k ↦ (q.2 : Set E)) heq))),
        fun Q₁ hQ₁ Q₂ hQ₂ hne ↦ hK_complex.2
          (mem_subdivisionPieces_iff.mp hQ₁).1 (mem_subdivisionPieces_iff.mp hQ₂).1 hne⟩
      refine Subset.antisymm (fun x hxP ↦ ?_) (iUnion₂_subset fun Q hQ ↦
        (mem_subdivisionPieces_iff.mp hQ).2)
      let ℓ := minNormDual P.cone
      have hℓP : ∀ z ∈ P.cone, z ≠ 0 → 0 < ℓ z := fun z hz hz0 ↦
        minNormDual_pos_of_mem_cone_ne_zero P.cone_ne_bot P.cone_salient P.cone_fg hz hz0
      let Dset : Set (PointedCone ℝ E) := {D ∈ fan.cones | D ≤ P.cone ∧ D ≠ ⊥}
      have hDfin : Dset.Finite := fan.finite_cones.subset fun D hD ↦ hD.1
      let 𝔉 : Finset (Set E) := hDfin.toFinset.image fun D ↦ coneSection D ℓ
      have hclosed : ∀ A ∈ 𝔉, IsClosed A := fun A hA ↦ by
        obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hA
        have hD' := hDfin.mem_toFinset.mp hD
        exact (IsPolytope.isCompact (isPolytope_coneSection (fan.isFG hD'.1) ℓ fun z hz hz0 ↦
          hℓP z (hD'.2.1 hz) hz0)).isClosed
      have hcov : affinePolytope P.cone ⊆ ⋃ A ∈ 𝔉, A := by
        intro y ⟨hyC, hy1⟩
        have hSp_sub : S_p ⟨j, P⟩ hPF ⊆ S :=
          Finset.subset_biUnion_of_mem (fun p : F ↦ S_p p.val p.property)
            (Finset.mem_attach _ ⟨⟨j, P⟩, hPF⟩)
        have hPC_cov := eq_biUnion_arrangementFan_of_dual hS hSp_sub
        rw [hS_p ⟨j, P⟩ hPF] at hPC_cov
        have hyC' : y ∈ (P.cone : Set E) := hyC
        rw [hPC_cov] at hyC'
        obtain ⟨D, ⟨hDfan, hDC⟩, hyD⟩ := mem_iUnion₂.mp hyC'
        have hDne : D ≠ ⊥ := fun hbot ↦ by
          rw [hbot, Submodule.bot_coe, mem_singleton_iff] at hyD
          have hy1' : ℓ y = 1 := hy1
          rw [hyD, map_zero] at hy1'; exact zero_ne_one hy1'
        exact mem_iUnion₂.mpr ⟨coneSection D ℓ, Finset.mem_image_of_mem _
          (hDfin.mem_toFinset.mpr ⟨hDfan, hDC, hDne⟩), hyD, hy1⟩
      have htop_cov := biUnion_filter_affineDim_eq_of_isPolytope_subset
        (isPolytope_affinePolytope P.cone_ne_bot P.cone_salient P.cone_fg)
        (nonempty_affinePolytope P.cone_ne_bot P.cone_salient P.cone_fg) hclosed hcov
      have hℓx := hℓP x (P.mem_cone_of_mem hxP) (P.ne_zero_of_mem hxP)
      have hyP : (ℓ x)⁻¹ • x ∈ affinePolytope P.cone := by
        rw [mem_affinePolytope_iff]
        exact ⟨PointedCone.smul_mem P.cone (inv_nonneg.mpr hℓx.le) (P.mem_cone_of_mem hxP),
          by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hℓx.ne']⟩
      obtain ⟨A, hA, hyA⟩ := mem_iUnion₂.mp (htop_cov hyP)
      obtain ⟨hA𝔉, hAdim⟩ := Finset.mem_filter.mp hA
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hA𝔉
      obtain ⟨hDfan, hDC, hDne⟩ := hDfin.mem_toFinset.mp hD
      have hDdim_le : Module.finrank ℝ (Submodule.span ℝ (D : Set E)) ≤ j + 1 := by
        rw [← P.finrank_span_cone]; exact Submodule.finrank_mono (Submodule.span_mono hDC)
      have hDdim_ge : affineDim (affinePolytope P.cone) + 1 ≤
          Module.finrank ℝ (Submodule.span ℝ (D : Set E)) := by
        have hdimD := affineDim_coneSection hDne (fan.isFG hDfan) ℓ fun z hz hz0 ↦
          hℓP z (hDC hz) hz0
        omega
      have hPdim := affineDim_affinePolytope P.cone_ne_bot P.cone_salient P.cone_fg
      rw [P.finrank_span_cone] at hPdim
      have hDdim : Module.finrank ℝ (Submodule.span ℝ (D : Set E)) = j + 1 := by omega
      let Q : SphericalPolytope E j :=
        SphericalPolytope.ofCone D (fan.salient hDfan) (fan.isFG hDfan) hDdim
      have hQK : ⟨j, Q⟩ ∈ K := mem_K_iff.mpr ⟨by simpa [Q] using hDfan, ⟨j, P⟩, hPF,
        by simpa [Q] using hDC⟩
      have hQP : (Q : Set E) ⊆ (P : Set E) := fun z hz ↦ by
        rw [P.coe_eq_sphere_inter_cone]
        exact ⟨Q.subset_sphere hz, hDC (by simpa [Q] using Q.mem_cone_of_mem hz)⟩
      refine mem_iUnion₂.mpr ⟨Q, mem_subdivisionPieces_iff.mpr ⟨hQK, hQP⟩, ?_⟩
      have hxD : x ∈ D := by
        simpa [smul_inv_smul₀ hℓx.ne'] using PointedCone.smul_mem D hℓx.le hyA.1
      exact Q.mem_iff_norm_one_and_mem_cone.mpr
        ⟨P.norm_eq_one_of_mem hxP, by simpa [Q] using hxD⟩
    · obtain ⟨hQfan, ⟨j₀, P₀⟩, hp₀F, hQP₀⟩ := mem_K_iff.mp hQK
      refine mem_K_iff.mpr
        ⟨by rw [SphericalPolytope.cone_neg]; exact neg_mem_arrangementFan_cones hQfan,
        ⟨j₀, P₀.neg⟩, hFneg hp₀F, ?_⟩
      rw [SphericalPolytope.cone_neg, SphericalPolytope.cone_neg]
      intro z hz; exact hQP₀ (by simpa [Submodule.mem_neg] using hz)

/-- **Refinement membership criterion (i)**: if `K` is a spherical complex subdividing `P` and
`Q ∈ K` has dimension `j` with `(sphericalRelint Q ∩ sphericalRelint P).Nonempty`, then `Q ⊆ P`. -/
theorem sphericalRefinement_subset_of_inter_relint_nonempty
    {K : Finset (Σ j, SphericalPolytope E j)} (hK : IsSphericalComplex K)
    {j : ℕ} {P Q : SphericalPolytope E j}
    (hsub : IsSphericalSubdivision P (subdivisionPieces K P))
    (hQK : ⟨j, Q⟩ ∈ K)
    (hrel : (sphericalRelint (Q : Set E) ∩ sphericalRelint (P : Set E)).Nonempty) :
    (Q : Set E) ⊆ (P : Set E) := by
  obtain ⟨x, hxQ, hxP⟩ := hrel
  have hxP_mem : x ∈ (P : Set E) := sphericalRelint_subset P.isSphericalPolytope hxP
  rw [hsub.1] at hxP_mem
  obtain ⟨R, hRsub, hxR⟩ := mem_iUnion₂.mp hxP_mem
  have hxR_cone : x ∈ R.cone := R.mem_cone_of_mem hxR
  obtain ⟨D, ⟨hD, hxintD⟩, -⟩ :=
    PointedCone.FG.existsUnique_isFaceOf_mem_intrinsicInterior R.cone_fg hxR_cone
  have hDne : D ≠ ⊥ := fun hbot ↦ by
    have hxD : x ∈ D := intrinsicInterior_subset hxintD
    rw [hbot] at hxD
    exact R.ne_zero_of_mem hxR ((Submodule.mem_bot ℝ).mp hxD)
  let F : Set E := Metric.sphere (0 : E) 1 ∩ (D : Set E)
  have hFface : IsSphericalFace (R : Set E) F := ⟨D, R.cone_def ▸ hD, hDne, rfl⟩
  obtain ⟨k, -, Q', hQ'F, _⟩ := SphericalPolytope.exists_mem_facesFinset_of_isSphericalFace hFface
  have hRK : ⟨j, R⟩ ∈ K := (mem_subdivisionPieces_iff.mp hRsub).1
  have hQ'K : ⟨k, Q'⟩ ∈ K := hK.1 hRK (hQ'F.symm ▸ hFface)
  have hxQ' : x ∈ sphericalRelint (Q' : Set E) := by
    rw [hQ'F, mem_sphericalRelint_iff]
    refine ⟨R.subset_sphere hxR, ?_⟩
    rwa [hull_eq_of_eq_sphere_inter_cone (P := F) (C := D) rfl]
  have hEq : (⟨j, Q⟩ : Σ m, SphericalPolytope E m) = ⟨k, Q'⟩ :=
    hK.eq_of_mem_sphericalRelint hQK hQ'K hxQ hxQ'
  have hQQ' : (Q : Set E) = (Q' : Set E) := by
    simpa using congrArg (fun q : Σ m, SphericalPolytope E m ↦ (q.2 : Set E)) hEq
  rw [hQQ', hQ'F]
  exact (hFface.subset R.isSphericalPolytope).trans (hsub.subset_of_mem hRsub)

/-- **Refinement membership criterion (ii)**: if `K` is a spherical complex subdividing `P`,
`Q ∈ K` has dimension `j`, and `H : SphericalPolytope E j` satisfies `H ⊆ Q`, then
`H ⊆ P ↔ Q ⊆ P`. -/
theorem sphericalRefinement_subset_iff_of_refines
    {K : Finset (Σ j, SphericalPolytope E j)} (hK : IsSphericalComplex K)
    {j : ℕ} {P Q H : SphericalPolytope E j}
    (hsub : IsSphericalSubdivision P (subdivisionPieces K P))
    (hQK : ⟨j, Q⟩ ∈ K) (hHQ : (H : Set E) ⊆ (Q : Set E)) :
    (H : Set E) ⊆ (P : Set E) ↔ (Q : Set E) ⊆ (P : Set E) := by
  refine ⟨fun hHP ↦ ?_, fun hQP ↦ hHQ.trans hQP⟩
  obtain ⟨x, hxH⟩ := sphericalRelint_nonempty H.isSphericalPolytope
  exact sphericalRefinement_subset_of_inter_relint_nonempty hK hsub hQK
    ⟨x, sphericalRelint_mono_of_subset hHQ hxH, sphericalRelint_mono_of_subset hHP hxH⟩

/-- When a spherical complex `L` refines `K` (subdividing every member of `K`), every
`j`-dimensional member `Q ∈ K` contains a `j`-dimensional member `H ∈ L` with
`sphericalRelint H ⊆ sphericalRelint Q`. -/
theorem exists_mem_refinement_of_isCommonSphericalRefinement
    {L K : Finset (Σ j, SphericalPolytope E j)}
    (hLK : IsCommonSphericalRefinement L K) {j : ℕ} {Q : SphericalPolytope E j}
    (hQK : ⟨j, Q⟩ ∈ K) :
    ∃ H : SphericalPolytope E j, ⟨j, H⟩ ∈ L ∧ (H : Set E) ⊆ (Q : Set E) ∧
      sphericalRelint (H : Set E) ⊆ sphericalRelint (Q : Set E) := by
  have hsub := hLK.2 hQK
  obtain ⟨x, hxQ⟩ := Q.nonempty
  rw [hsub.1] at hxQ
  obtain ⟨H, hHL, -⟩ := mem_iUnion₂.mp hxQ
  obtain ⟨hHmem, hHQ⟩ := mem_subdivisionPieces_iff.mp hHL
  exact ⟨H, hHmem, hHQ, sphericalRelint_mono_of_subset hHQ⟩

end CommonRefinement

/-! ### 4. Concrete `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- The two coordinate dual functionals on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def coordDualFinTwo : Finset (Module.Dual ℝ (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact { (innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).toLinearMap,
    (innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).toLinearMap }

/-- The coordinate dual functionals have trivial common kernel in `EuclideanSpace ℝ (Fin 2)`. -/
theorem iInf_ker_coordDualFinTwo :
    ⨅ f ∈ coordDualFinTwo, LinearMap.ker f = ⊥ := by
  classical
  refine le_antisymm (fun x hx ↦ ?_) bot_le
  rw [Submodule.mem_bot]
  rw [Submodule.mem_iInf] at hx
  have h0k := hx (innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).toLinearMap
  have h1k := hx (innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).toLinearMap
  rw [Submodule.mem_iInf] at h0k h1k
  have h0 : (innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).toLinearMap x = 0 :=
    LinearMap.mem_ker.mp (h0k (by simp [coordDualFinTwo]))
  have h1 : (innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).toLinearMap x = 0 :=
    LinearMap.mem_ker.mp (h1k (by simp [coordDualFinTwo]))
  simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply, EuclideanSpace.inner_single_left,
    conj_trivial, one_mul] at h0 h1
  ext i; fin_cases i <;> simp [h0, h1]

/-- The coordinate arrangement fan in `EuclideanSpace ℝ (Fin 2)` is complete. -/
theorem arrangementFan_coordDualFinTwo_complete :
    (arrangementFan coordDualFinTwo iInf_ker_coordDualFinTwo).IsComplete :=
  isComplete_arrangementFan coordDualFinTwo iInf_ker_coordDualFinTwo

/-- The spherical complex formed by the positive orthant `1`-polytope and its two vertex faces
in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def orthantSphericalComplexFinTwo :
    Finset (Σ j, SphericalPolytope (EuclideanSpace ℝ (Fin 2)) j) := by
  classical
  exact orthantSphericalPolytopeFinTwo.facesFinset

/-- `orthantSphericalComplexFinTwo` is a spherical polyhedral complex. -/
theorem isSphericalComplex_orthantFinTwo :
    IsSphericalComplex orthantSphericalComplexFinTwo := by
  classical
  refine ⟨fun j P hP k Q hPQ ↦ ?_, fun j₁ j₂ P₁ P₂ h₁ h₂ hne ↦ ?_⟩
  · have hPface := SphericalPolytope.mem_facesFinset_iff.mp hP
    exact SphericalPolytope.mem_facesFinset_iff.mpr (hPface.trans hPQ)
  · have h₁face := SphericalPolytope.mem_facesFinset_iff.mp h₁
    have h₂face := SphericalPolytope.mem_facesFinset_iff.mp h₂
    have hinter := h₁face.inter h₂face hne
    exact ⟨hinter.mono (h₁face.subset orthantSphericalPolytopeFinTwo.isSphericalPolytope)
      inter_subset_left,
      hinter.mono (h₂face.subset orthantSphericalPolytopeFinTwo.isSphericalPolytope)
      inter_subset_right⟩

end Witness

end Convex
