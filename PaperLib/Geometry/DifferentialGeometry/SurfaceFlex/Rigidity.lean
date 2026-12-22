module

public import PaperLib.Geometry.DifferentialGeometry.SurfaceFlex.Basic
public import PaperLib.Geometry.DifferentialGeometry.SurfaceFlex.Parametric
public import PaperLib.Geometry.Euclidean.RigidMotion
public import Mathlib.LinearAlgebra.CrossProduct
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Euclidean

import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# Trivial First-Order Flexes, Surface Rigidity, Isometric Flows, and Planar Obstructions

Geometric rigidity and higher-order extension theory for first-order infinitesimal flexes of
boundaryless smooth manifolds immersed in real inner product spaces, following Darboux (1896),
Rembs (1932), and Efimov (1948):

1. **Trivial first-order flexes and rigidity**: `Manifold.IsTrivialFirstOrderFlex` models
   generation by a smooth family of Euclidean affine isometries `Φ : ℝ → (V ≃ᵃⁱ[ℝ] V)` (or
   equivalently `TauCeti.RiemannianIsometry` via
   `Manifold.isTrivialFirstOrderFlex_iff_riemannianIsometry`, or families fixing $x(M)$ at $t = 0$
   via `Manifold.isTrivialFirstOrderFlex_iff_fixing_image`), paired with
   `Manifold.IsFirstOrderRigid` and `Manifold.IsFirstOrderNonrigid`.
2. **Affine Killing characterization, Cayley flows, and all-order Rembs extension**:
   differentiating $\|\Phi_t(y) - \Phi_t(z)\|^2 = \|y - z\|^2$ extracts an ambient infinitesimal
   rigid motion (`Manifold.IsTrivialFirstOrderFlex.exists_infinitesimalRigidMotion`) and the chord
   identity (`Manifold.IsTrivialFirstOrderFlex.inner_sub_eq_zero`). On finite-dimensional spaces,
   the orthogonal Cayley flow integrates every skew-symmetric affine field $A y + c$ to a globally
   smooth Euclidean isometry family, proving
   `Manifold.isTrivialFirstOrderFlex_iff_exists_skewSymmetric`,
   `Manifold.isTrivialFirstOrderFlex_iff_exists_infinitesimalRigidMotion`, Darboux's 3D cross
   product characterization `Manifold.isTrivialFirstOrderFlex_iff_exists_crossProduct`, the
   affinely spanning chord converse
   `Manifold.isTrivialFirstOrderFlex_iff_inner_sub_eq_zero_of_affineSpan_eq_top`, and all-order
   extendability (`Manifold.IsTrivialFirstOrderFlex.exists_isNthOrderFlex`).
3. **Isometric flows and planar Monge--Ampère / Rembs--Efimov benchmarks**: half-velocities of
   smooth metric-preserving immersion families are first-order flexes
   (`Manifold.isFirstOrderFlex_half_paramVelocity_of_isometricFamily`). On `Manifold.planarSurface`,
   second-order extendability of a normal flex $(0, 0, h)$ forces $h_{uu} h_{vv} - h_{uv}^2 = 0$
   (`Manifold.mongeAmpere_eq_zero_of_extendsToSecondOrderFlex_planarNormal`), obstructing
   `Manifold.paraboloidFlex` (`Manifold.not_extendsToSecondOrderFlex_planarSurface_paraboloidFlex`)
   while `Manifold.cylindricalFlex₁` extends
   (`Manifold.extendsToSecondOrderFlex_planarSurface_cylindricalFlex₁`).

## Main declarations

* `Manifold.IsTrivialFirstOrderFlex`, `Manifold.isTrivialFirstOrderFlex_iff_riemannianIsometry`,
  `Manifold.isTrivialFirstOrderFlex_iff_fixing_image`, `Manifold.IsFirstOrderRigid`,
  `Manifold.IsFirstOrderNonrigid`.
* `Manifold.IsTrivialFirstOrderFlex.exists_infinitesimalRigidMotion`,
  `Manifold.IsTrivialFirstOrderFlex.inner_sub_eq_zero`,
  `Manifold.not_isTrivialFirstOrderFlex_of_inner_sub_ne_zero`,
  `Manifold.isTrivialFirstOrderFlex_iff_exists_infinitesimalRigidMotion`,
  `Manifold.isTrivialFirstOrderFlex_iff_exists_skewSymmetric`,
  `Manifold.isTrivialFirstOrderFlex_iff_exists_crossProduct`,
  `Manifold.isTrivialFirstOrderFlex_iff_inner_sub_eq_zero_of_affineSpan_eq_top`,
  `Manifold.IsTrivialFirstOrderFlex.exists_isNthOrderFlex`,
  `Manifold.IsTrivialFirstOrderFlex.extendsToSecondOrderFlex`.
* `Manifold.isFirstOrderFlex_half_paramVelocity_of_isometricFamily`.
* `Manifold.planarSurface`, `Manifold.isImmersion_planarSurface`,
  `Manifold.isSmoothEmbedding_planarSurface`, `Manifold.paraboloidFlex`,
  `Manifold.isFirstOrderFlex_planarSurface_paraboloidFlex`,
  `Manifold.not_isTrivialFirstOrderFlex_planarSurface_paraboloidFlex`,
  `Manifold.isFirstOrderNonrigid_planarSurface`,
  `Manifold.mongeAmpere_eq_zero_of_extendsToSecondOrderFlex_planarNormal`,
  `Manifold.not_extendsToSecondOrderFlex_planarSurface_paraboloidFlex`,
  `Manifold.cylindricalFlex₁`, `Manifold.cylindricalFlex₂`,
  `Manifold.isSecondOrderFlex_planarSurface_cylindricalFlex`,
  `Manifold.extendsToSecondOrderFlex_planarSurface_cylindricalFlex₁`,
  `Manifold.not_isTrivialFirstOrderFlex_planarSurface_cylindricalFlex₁`.

## References

* Victor Alexandrov, *A note on the first-order flexes of smooth surfaces which are tangent to
  the set of all nonrigid surfaces*, arXiv:2109.03503 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set WithLp
open scoped Bundle ContDiff EuclideanGeometry InnerProductSpace Manifold Matrix Topology

namespace Manifold

/-! ### Trivial first-order flexes and first-order rigidity -/

section TrivialDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable (I) in
/-- A smooth vector field `ξ₁ : M → V` is a **trivial first-order infinitesimal flex** of
`x : M → V` if it is a first-order flex generated at $t = 0$ (with factor $2$ matching
`Manifold.polyDeformation`) by a family `Φ : ℝ → (V ≃ᵃⁱ[ℝ] V)` of Euclidean affine isometries
jointly $C^\infty$ on $(-1, 1) \times V$ with $\Phi_0 = \mathrm{id}_V$. -/
def IsTrivialFirstOrderFlex (x ξ₁ : M → V) : Prop :=
  IsFirstOrderFlex I x ξ₁ ∧
    ∃ Φ : ℝ → (V ≃ᵃⁱ[ℝ] V),
      Φ 0 = AffineIsometryEquiv.refl ℝ V ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞
          (fun q : ℝ × V ↦ Φ q.1 q.2) (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ) ∧
        ∀ p : M, HasDerivAt (fun t ↦ Φ t (x p)) ((2 : ℝ) • ξ₁ p) 0

/-- Definitional unfolding of `Manifold.IsTrivialFirstOrderFlex`. -/
theorem isTrivialFirstOrderFlex_def {x ξ₁ : M → V} :
    IsTrivialFirstOrderFlex I x ξ₁ =
      (IsFirstOrderFlex I x ξ₁ ∧
        ∃ Φ : ℝ → (V ≃ᵃⁱ[ℝ] V),
          Φ 0 = AffineIsometryEquiv.refl ℝ V ∧
            ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞
              (fun q : ℝ × V ↦ Φ q.1 q.2) (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ) ∧
            ∀ p : M, HasDerivAt (fun t ↦ Φ t (x p)) ((2 : ℝ) • ξ₁ p) 0) := rfl

@[simp, grind =]
theorem isTrivialFirstOrderFlex_iff {x ξ₁ : M → V} :
    IsTrivialFirstOrderFlex I x ξ₁ ↔
      IsFirstOrderFlex I x ξ₁ ∧
        ∃ Φ : ℝ → (V ≃ᵃⁱ[ℝ] V),
          Φ 0 = AffineIsometryEquiv.refl ℝ V ∧
            ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞
              (fun q : ℝ × V ↦ Φ q.1 q.2) (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ) ∧
            ∀ p : M, HasDerivAt (fun t ↦ Φ t (x p)) ((2 : ℝ) • ξ₁ p) 0 := Iff.rfl

/-- Every trivial first-order infinitesimal flex is a first-order infinitesimal flex. -/
theorem IsTrivialFirstOrderFlex.isFirstOrderFlex {x ξ₁ : M → V}
    (h : IsTrivialFirstOrderFlex I x ξ₁) : IsFirstOrderFlex I x ξ₁ := h.1

/-- Equivalence of `Manifold.IsTrivialFirstOrderFlex` with generation by a smooth family of
Riemannian self-isometries `TauCeti.RiemannianIsometry 𝓘(ℝ, V) 𝓘(ℝ, V) V V` (`Isom 𝓘(ℝ, V) V`). -/
theorem isTrivialFirstOrderFlex_iff_riemannianIsometry {x ξ₁ : M → V} :
    IsTrivialFirstOrderFlex I x ξ₁ ↔
      IsFirstOrderFlex I x ξ₁ ∧
        ∃ Φ : ℝ → TauCeti.RiemannianIsometry 𝓘(ℝ, V) 𝓘(ℝ, V) V V,
          Φ 0 = TauCeti.RiemannianIsometry.refl 𝓘(ℝ, V) V ∧
            ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞
              (fun q : ℝ × V ↦ Φ q.1 q.2) (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ) ∧
            ∀ p : M, HasDerivAt (fun t ↦ Φ t (x p)) ((2 : ℝ) • ξ₁ p) 0 := by
  rw [isTrivialFirstOrderFlex_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨Φ, hΦ0, hΦs, hΦd⟩
    refine ⟨fun t ↦ TauCeti.RiemannianIsometry.affineIsometryMulEquiv.symm (Φ t),
      by ext y; simp [hΦ0], ?_, fun p ↦ ?_⟩
    · simpa only [TauCeti.RiemannianIsometry.affineIsometryMulEquiv_symm_apply,
        AffineIsometryEquiv.coe_toRiemannianIsometry] using hΦs
    · simpa only [TauCeti.RiemannianIsometry.affineIsometryMulEquiv_symm_apply,
        AffineIsometryEquiv.coe_toRiemannianIsometry] using hΦd p
  · rintro ⟨Φ, hΦ0, hΦs, hΦd⟩
    refine ⟨fun t ↦ TauCeti.RiemannianIsometry.affineIsometryMulEquiv (Φ t),
      by ext y; simp [hΦ0], ?_, fun p ↦ ?_⟩
    · simpa only [TauCeti.RiemannianIsometry.affineIsometryMulEquiv_apply,
        TauCeti.RiemannianIsometry.coe_toAffineIsometryEquiv] using hΦs
    · simpa only [TauCeti.RiemannianIsometry.affineIsometryMulEquiv_apply,
        TauCeti.RiemannianIsometry.coe_toAffineIsometryEquiv] using hΦd p

/-- Relaxed basepoint characterization of `Manifold.IsTrivialFirstOrderFlex`: requiring only that
$\Phi_0$ fixes $x(M)$ pointwise ($\Phi_0(x(p)) = x(p)$ for all $p \in M$) is equivalent to
requiring $\Phi_0 = \mathrm{id}_V$. -/
theorem isTrivialFirstOrderFlex_iff_fixing_image {x ξ₁ : M → V} :
    IsTrivialFirstOrderFlex I x ξ₁ ↔
      IsFirstOrderFlex I x ξ₁ ∧
        ∃ Φ : ℝ → (V ≃ᵃⁱ[ℝ] V),
          (∀ p : M, Φ 0 (x p) = x p) ∧
            ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞
              (fun q : ℝ × V ↦ Φ q.1 q.2) (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ) ∧
            ∀ p : M, HasDerivAt (fun t ↦ Φ t (x p)) ((2 : ℝ) • ξ₁ p) 0 := by
  rw [isTrivialFirstOrderFlex_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨Φ, hΦ0, hΦs, hΦd⟩ ↦
    ⟨Φ, fun p ↦ by simp [hΦ0], hΦs, hΦd⟩, ?_⟩
  rintro ⟨Φ, hfix, hΦs, hΦd⟩
  let Ψ : ℝ → (V ≃ᵃⁱ[ℝ] V) := fun t ↦ (Φ 0).symm.trans (Φ t)
  have hsymm : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (Φ 0).symm :=
    (Φ 0).symm.toAffineIsometry.toContinuousAffineMap.contDiff.contMDiff
  have hΨx : ∀ (p : M) (t : ℝ), Ψ t (x p) = Φ t (x p) := fun p t ↦ by
    have hx0 : (Φ 0).symm (x p) = x p := (Φ 0).injective (by simp [hfix p])
    simp [Ψ, hx0]
  exact ⟨Ψ, by ext y; simp [Ψ], hΦs.comp (contMDiffOn_id.prodMap hsymm.contMDiffOn)
    (MapsTo.prodMap (mapsTo_id _) (mapsTo_univ _ _)), fun p ↦ by simpa only [hΨx p] using hΦd p⟩

variable (I) in
/-- A map `x : M → V` is **first-order infinitesimally rigid** if every first-order infinitesimal
flex of `x` is trivial. -/
def IsFirstOrderRigid (x : M → V) : Prop :=
  ∀ ξ₁ : M → V, IsFirstOrderFlex I x ξ₁ → IsTrivialFirstOrderFlex I x ξ₁

/-- Definitional unfolding of `Manifold.IsFirstOrderRigid`. -/
theorem isFirstOrderRigid_def {x : M → V} :
    IsFirstOrderRigid I x =
      (∀ ξ₁ : M → V, IsFirstOrderFlex I x ξ₁ → IsTrivialFirstOrderFlex I x ξ₁) := rfl

@[simp, grind =]
theorem isFirstOrderRigid_iff {x : M → V} :
    IsFirstOrderRigid I x ↔
      ∀ ξ₁ : M → V, IsFirstOrderFlex I x ξ₁ → IsTrivialFirstOrderFlex I x ξ₁ := Iff.rfl

variable (I) in
/-- A map `x : M → V` is **first-order infinitesimally nonrigid** if it admits a nontrivial
first-order infinitesimal flex. -/
def IsFirstOrderNonrigid (x : M → V) : Prop := ¬ IsFirstOrderRigid I x

/-- Definitional unfolding of `Manifold.IsFirstOrderNonrigid`. -/
theorem isFirstOrderNonrigid_def {x : M → V} :
    IsFirstOrderNonrigid I x = ¬ IsFirstOrderRigid I x := rfl

@[simp, grind =]
theorem isFirstOrderNonrigid_iff {x : M → V} :
    IsFirstOrderNonrigid I x ↔
      ∃ ξ₁ : M → V, IsFirstOrderFlex I x ξ₁ ∧ ¬ IsTrivialFirstOrderFlex I x ξ₁ := by
  rw [isFirstOrderNonrigid_def, isFirstOrderRigid_def]; push Not; rfl

end TrivialDefs

/-! ### Forward characterization of trivial flexes and chord obstruction -/

section ForwardCharacterization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Every trivial first-order flex `ξ₁` on an arbitrary real inner product space `V` is the
restriction $\xi_1(p) = v(x(p))$ of an ambient infinitesimal rigid motion $v : V \to V$. -/
theorem IsTrivialFirstOrderFlex.exists_infinitesimalRigidMotion {x ξ₁ : M → V}
    (h : IsTrivialFirstOrderFlex I x ξ₁) :
    ∃ v : V → V, EuclideanGeometry.IsInfinitesimalRigidMotion v ∧ ∀ p : M, ξ₁ p = v (x p) := by
  obtain ⟨_, Φ, hΦ0, hΦs, hΦd⟩ := h
  let F : ℝ → V → V := fun t y ↦ Φ t y
  have hd : ∀ y : V, HasDerivAt (fun t ↦ F t y) (paramVelocity F 0 y) 0 :=
    hasDerivAt_paramVelocity isOpen_Ioo (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1) hΦs
  let v : V → V := fun y ↦ (1 / 2 : ℝ) • paramVelocity F 0 y
  refine ⟨v, fun y z ↦ ?_, fun p ↦ ?_⟩
  · have hnsq : HasDerivAt (fun t ↦ ‖F t y - F t z‖ ^ 2)
        (2 * ⟪F 0 y - F 0 z, paramVelocity F 0 y - paramVelocity F 0 z⟫_ℝ) 0 :=
      ((hd y).fun_sub (hd z)).norm_sq
    have hconst_eq : (fun t ↦ ‖F t y - F t z‖ ^ 2) = fun _ : ℝ ↦ ‖y - z‖ ^ 2 := funext fun t ↦ by
      have hdist := (Φ t).isometry.dist_eq y z
      rw [dist_eq_norm, dist_eq_norm] at hdist
      exact congrArg (· ^ 2) hdist
    have hzero := hnsq.unique (hconst_eq ▸ hasDerivAt_const (0 : ℝ) (‖y - z‖ ^ 2))
    rw [show F 0 y - F 0 z = y - z by simp [F, hΦ0]] at hzero
    rw [show v y - v z = (1 / 2 : ℝ) • (paramVelocity F 0 y - paramVelocity F 0 z) from
      (smul_sub (1 / 2 : ℝ) _ _).symm, real_inner_smul_left, real_inner_comm]
    linarith
  · change ξ₁ p = (1 / 2 : ℝ) • paramVelocity F 0 (x p)
    rw [(hd (x p)).unique (hΦd p), smul_smul]; norm_num

/-- Extrinsic chord-variation identity: every trivial first-order flex satisfies
$\langle \xi_1(p) - \xi_1(q), x(p) - x(q) \rangle = 0$ for all $p, q \in M$. -/
theorem IsTrivialFirstOrderFlex.inner_sub_eq_zero {x ξ₁ : M → V}
    (h : IsTrivialFirstOrderFlex I x ξ₁) (p q : M) :
    ⟪ξ₁ p - ξ₁ q, x p - x q⟫_ℝ = 0 := by
  obtain ⟨v, hv, hξ⟩ := h.exists_infinitesimalRigidMotion
  rw [hξ p, hξ q]; exact hv (x p) (x q)

/-- Nonzero chord variation between any two points of $M$ obstructs triviality of a first-order
flex. -/
theorem not_isTrivialFirstOrderFlex_of_inner_sub_ne_zero {x ξ₁ : M → V}
    (h : ∃ p q : M, ⟪ξ₁ p - ξ₁ q, x p - x q⟫_ℝ ≠ 0) :
    ¬ IsTrivialFirstOrderFlex I x ξ₁ :=
  fun htriv ↦ let ⟨p, q, hpq⟩ := h; hpq (htriv.inner_sub_eq_zero p q)

end ForwardCharacterization

/-! ### Orthogonal Cayley isometry flow, full equivalences, and all-order Rembs extension -/

section CayleyAndReverse

private noncomputable def specialOrthogonalToLinearIsometryEquiv {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun u := toLp 2 (Q *ᵥ ofLp u)
  map_add' u w := by ext i; simp [Matrix.mulVec_add]
  map_smul' c u := by ext i; simp [Matrix.mulVec_smul]
  invFun u := toLp 2 (Qᵀ *ᵥ ofLp u)
  left_inv u := by
    have hQtQ : Qᵀ * Q = 1 := by
      simpa [Matrix.mem_orthogonalGroup_iff'] using (Matrix.mem_specialOrthogonalGroup_iff.mp hQ).1
    ext i; change (Qᵀ *ᵥ (Q *ᵥ ofLp u)) i = ofLp u i
    rw [Matrix.mulVec_mulVec, hQtQ, Matrix.one_mulVec]
  right_inv u := by
    have hQQt : Q * Qᵀ = 1 := by
      simpa [Matrix.mem_orthogonalGroup_iff] using (Matrix.mem_specialOrthogonalGroup_iff.mp hQ).1
    ext i; change (Q *ᵥ (Qᵀ *ᵥ ofLp u)) i = ofLp u i
    rw [Matrix.mulVec_mulVec, hQQt, Matrix.one_mulVec]
  norm_map' u := by
    have hQtQ : Qᵀ * Q = 1 := by
      simpa [Matrix.mem_orthogonalGroup_iff'] using (Matrix.mem_specialOrthogonalGroup_iff.mp hQ).1
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, star_trivial]
    change (Q *ᵥ ofLp u) ⬝ᵥ (Q *ᵥ ofLp u) = ofLp u ⬝ᵥ ofLp u
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_mul, Matrix.transpose_transpose, hQtQ, Matrix.one_mulVec]

private lemma contDiff_inv_one_add_neg_smul_entry {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℝ)) (i j : Fin d) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ (1 + (-t) • B)⁻¹ i j) := by
  let H : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ 1 + (-t) • B
  have hH_entry : ∀ a b : Fin d, ContDiff ℝ ∞ (fun t : ℝ ↦ H t a b) := fun a b ↦
    contDiff_const.add (contDiff_id.neg.mul contDiff_const)
  have hdet_smooth : ∀ M : ℝ → Matrix (Fin d) (Fin d) ℝ,
      (∀ a b : Fin d, ContDiff ℝ ∞ (fun t : ℝ ↦ M t a b)) →
        ContDiff ℝ ∞ (fun t : ℝ ↦ (M t).det) := fun M hM ↦ by
    have heq : (fun t : ℝ ↦ (M t).det) = fun t ↦
        ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k : Fin d, M t (σ k) k := by
      ext t; rw [Matrix.det_apply]
      exact Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
    rw [heq]; exact ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun k _ ↦ hM (σ k) k)
  have hD : ContDiff ℝ ∞ (fun t : ℝ ↦ (H t).det) := hdet_smooth H hH_entry
  have hD_ne : ∀ t : ℝ, (H t).det ≠ 0 := fun t ↦ by
    refine Matrix.det_one_add_ne_zero_of_mem_skewAdjoint ?_
    rw [Matrix.mem_skewAdjoint_matrix_iff] at hB ⊢; rw [Matrix.transpose_smul, hB, smul_neg]
  have hadj : ContDiff ℝ ∞ (fun t : ℝ ↦ (H t).adjugate i j) := by
    rw [show (fun t : ℝ ↦ (H t).adjugate i j) =
        fun t ↦ ((H t).updateRow j (Pi.single i 1)).det from
      funext fun _ ↦ Matrix.adjugate_apply ..]
    refine hdet_smooth _ fun a b ↦ ?_
    by_cases haj : a = j
    · subst haj; simpa [Matrix.updateRow_self] using (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ ↦
        (Pi.single i (1 : ℝ) : Fin d → ℝ) b)
    · simpa [Matrix.updateRow_ne haj] using hH_entry a b
  rw [show (fun t : ℝ ↦ (H t)⁻¹ i j) = fun t ↦ ((H t).det)⁻¹ * (H t).adjugate i j from
    funext fun t ↦ by rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]]
  exact (hD.inv hD_ne).mul hadj

private theorem exists_cayley_affineIsometryEquiv_family
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (A : V →ₗ[ℝ] V) (hA : EuclideanGeometry.IsSkewSymmetricLinearMap A) (c : V) :
    ∃ Φ : ℝ → (V ≃ᵃⁱ[ℝ] V),
      Φ 0 = AffineIsometryEquiv.refl ℝ V ∧
        ContDiff ℝ ∞ (fun q : ℝ × V ↦ Φ q.1 q.2) ∧
        ∀ y : V, HasDerivAt (fun t ↦ Φ t y) ((2 : ℝ) • (A y + c)) 0 := by
  let d := Module.finrank ℝ V
  let e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (stdOrthonormalBasis ℝ V).repr
  let A₀ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := e.toLinearEquiv.conj A
  have hA₀_skew : EuclideanGeometry.IsSkewSymmetricLinearMap A₀ := fun u w ↦ by
    have h1 : ⟪A₀ u, w⟫_ℝ = ⟪A (e.symm u), e.symm w⟫_ℝ := by
      simpa [A₀] using e.inner_map_map (A (e.symm u)) (e.symm w)
    have h2 : ⟪u, A₀ w⟫_ℝ = ⟪e.symm u, A (e.symm w)⟫_ℝ := by
      simpa [A₀] using e.inner_map_map (e.symm u) (A (e.symm w))
    rw [h1, h2]; exact hA (e.symm u) (e.symm w)
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let B : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix b.toBasis b.toBasis A₀
  have hB : B ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℝ) :=
    (EuclideanGeometry.toMatrix_mem_skewAdjoint_iff A₀).mp hA₀_skew
  have hB_mulVec : ∀ u : EuclideanSpace ℝ (Fin d), toLp 2 (B *ᵥ ofLp u) = A₀ u := fun u ↦ by
    have hm := LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis A₀ u
    have hrepr : ∀ w : EuclideanSpace ℝ (Fin d), (b.toBasis.repr w : Fin d → ℝ) = ofLp w :=
      fun w ↦ funext fun i ↦ by simp [b]
    ext i; have hi := congr_fun hm i; rw [hrepr u, hrepr (A₀ u)] at hi; exact hi
  have hnegB : ∀ t : ℝ, (-t) • B ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℝ) := fun t ↦ by
    rw [Matrix.mem_skewAdjoint_matrix_iff] at hB ⊢; rw [Matrix.transpose_smul, hB, smul_neg]
  let Q : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ Matrix.orthCayley ((-t) • B)
  let R : ℝ → (V ≃ₗᵢ[ℝ] V) := fun t ↦
    e.trans ((specialOrthogonalToLinearIsometryEquiv
      (Matrix.orthCayley_mem_specialOrthogonalGroup (hnegB t))).trans e.symm)
  let Φ : ℝ → (V ≃ᵃⁱ[ℝ] V) := fun t ↦
    (R t).toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ V ((2 * t) • c))
  have hΦ_apply : ∀ (t : ℝ) (y : V),
      Φ t y = e.symm (toLp 2 (Q t *ᵥ ofLp (e y))) + (2 * t) • c := fun t y ↦
    add_comm ((2 * t) • c) _
  have hΦ0 : Φ 0 = AffineIsometryEquiv.refl ℝ V := by
    ext y; rw [hΦ_apply, show Q 0 = 1 by simp [Q]]; simp [Matrix.one_mulVec]
  have hQ_entry : ∀ i j : Fin d, ContDiff ℝ ∞ (fun t : ℝ ↦ Q t i j) := fun i j ↦ by
    rw [show (fun t : ℝ ↦ Q t i j) = fun t ↦
        ∑ k : Fin d, ((1 : Matrix (Fin d) (Fin d) ℝ) i k + t * B i k) *
          (1 + (-t) • B)⁻¹ k j from funext fun t ↦ by
      simp [Q, Matrix.orthCayley_def, Matrix.mul_apply, sub_neg_eq_add]]
    exact ContDiff.sum fun k _ ↦
      (contDiff_const.add (contDiff_id.mul contDiff_const)).mul
        (contDiff_inv_one_add_neg_smul_entry hB k j)
  have hΦ_cd : ContDiff ℝ ∞ (fun q : ℝ × V ↦ Φ q.1 q.2) := by
    have hrot : ContDiff ℝ ∞ (fun q : ℝ × V ↦ toLp 2 (Q q.1 *ᵥ ofLp (e q.2))) := by
      refine contDiff_euclidean.mpr fun i ↦ ?_
      rw [show (fun q : ℝ × V ↦ (toLp 2 (Q q.1 *ᵥ ofLp (e q.2))).ofLp i) =
          fun q ↦ ∑ j : Fin d, Q q.1 i j * (e q.2).ofLp j from
        funext fun q ↦ by simp [Matrix.mulVec, dotProduct]]
      exact ContDiff.sum fun j _ ↦ ((hQ_entry i j).comp contDiff_fst).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp
          (e.toContinuousLinearEquiv.contDiff.comp contDiff_snd))
    have hsum : ContDiff ℝ ∞ (fun q : ℝ × V ↦
        e.symm (toLp 2 (Q q.1 *ᵥ ofLp (e q.2))) + (2 * q.1) • c) :=
      (e.symm.toContinuousLinearEquiv.contDiff.comp hrot).add
        ((contDiff_const.mul contDiff_fst).smul contDiff_const)
    exact (funext fun q : ℝ × V ↦ hΦ_apply q.1 q.2) ▸ hsum
  have hQtaylor : ∀ t : ℝ,
      Q t = 1 + (2 * t) • B + (2 * t ^ 2) • ((B * B) * (1 + (-t) • B)⁻¹) := fun t ↦ by
    have hu : IsUnit (1 + (-t) • B).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_one_add_of_mem_skewAdjoint (hnegB t))
    have halg : (1 - (-t) • B) - (1 + (2 * t) • B) * (1 + (-t) • B) =
        (2 * t ^ 2) • (B * B) := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
        smul_eq_mul]; ring
    calc
      Q t = ((1 + (2 * t) • B) * (1 + (-t) • B) + (2 * t ^ 2) • (B * B)) *
            (1 + (-t) • B)⁻¹ := by
        dsimp only [Q]; rw [Matrix.orthCayley_def, ← halg, add_sub_cancel]
      _ = 1 + (2 * t) • B + (2 * t ^ 2) • ((B * B) * (1 + (-t) • B)⁻¹) := by
        rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one,
          Matrix.smul_mul]
  refine ⟨Φ, hΦ0, hΦ_cd, fun y ↦ ?_⟩
  let rem : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦
    toLp 2 (((B * B) * (1 + (-t) • B)⁻¹) *ᵥ ofLp (e y))
  have hrem_cd : ContDiff ℝ ∞ rem := contDiff_euclidean.mpr fun i ↦ by
    rw [show (fun t : ℝ ↦ (rem t).ofLp i) = fun t ↦
        ∑ j : Fin d, (∑ k : Fin d, (B * B) i k * (1 + (-t) • B)⁻¹ k j) * (e y).ofLp j from
      funext fun _ ↦ by simp [rem, Matrix.mulVec, dotProduct, Matrix.mul_apply]]
    exact ContDiff.sum fun j _ ↦
      (ContDiff.sum fun k _ ↦ contDiff_const.mul
        (contDiff_inv_one_add_neg_smul_entry hB k j)).mul contDiff_const
  have hpow2 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (2 : ℝ)
  have hrem_term : HasDerivAt (fun t : ℝ ↦ (2 * t ^ 2) • rem t) 0 0 := by
    simpa using hpow2.fun_smul (hrem_cd.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have hmul2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
  have hrot_d : HasDerivAt (fun t ↦ toLp 2 (Q t *ᵥ ofLp (e y))) ((2 : ℝ) • A₀ (e y)) 0 := by
    have heq : (fun t ↦ toLp 2 (Q t *ᵥ ofLp (e y))) =
        fun t ↦ (e y + (2 * t) • A₀ (e y)) + (2 * t ^ 2) • rem t := by
      ext t i
      have hB_ey := congr_arg (fun w : EuclideanSpace ℝ (Fin d) ↦ w.ofLp i) (hB_mulVec (e y))
      simp only [hQtaylor t, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at *
      change (ofLp (e y) + (2 * t) • (B *ᵥ ofLp (e y)) +
          (2 * t ^ 2) • (((B * B) * (1 + (-t) • B)⁻¹) *ᵥ ofLp (e y))) i =
        (e y).ofLp i + (2 * t) * (A₀ (e y)).ofLp i + (2 * t ^ 2) * (rem t).ofLp i
      rw [← hB_ey]; rfl
    rw [heq]
    simpa only [zero_add, add_zero] using
      ((hasDerivAt_const (0 : ℝ) (e y)).fun_add (hmul2.smul_const (A₀ (e y)))).fun_add hrem_term
  have hesymm_d : HasDerivAt (fun t ↦ e.symm (toLp 2 (Q t *ᵥ ofLp (e y)))) ((2 : ℝ) • A y) 0 := by
    have hA_eq : e.symm ((2 : ℝ) • A₀ (e y)) = (2 : ℝ) • A y := by simp [A₀]
    exact hA_eq ▸ e.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      0 hrot_d
  have hsum_d := hesymm_d.fun_add (hmul2.smul_const c)
  rw [← smul_add] at hsum_d
  exact hsum_d.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ hΦ_apply t y)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem isNthOrderFlex_of_skewSymmetric {x : M → V}
    (hx : IsImmersion I 𝓘(ℝ, V) ∞ x) (A : V →ₗ[ℝ] V)
    (hA : EuclideanGeometry.IsSkewSymmetricLinearMap A) (c : V) (n : ℕ) :
    IsNthOrderFlex I x
      (fun k : Fin n ↦ fun p : M ↦ if k.val = 0 then A (x p) + c else (A ^ (k.val + 1)) (x p)) := by
  let ξ : Fin n → M → V := fun k p ↦
    if k.val = 0 then A (x p) + c else (A ^ (k.val + 1)) (x p)
  have hξ_smooth : ∀ k : Fin n, ContMDiff I 𝓘(ℝ, V) ∞ (ξ k) := fun k ↦ by
    by_cases hk : k.val = 0
    · rw [show ξ k = (fun y : V ↦ A.toContinuousLinearMap y + c) ∘ x from
        funext fun p ↦ by simp [ξ, hk]]
      exact (A.toContinuousLinearMap.contDiff.add contDiff_const).contMDiff.comp hx.contMDiff
    · rw [show ξ k = (A ^ (k.val + 1)).toContinuousLinearMap ∘ x from
        funext fun p ↦ by simp [ξ, hk]]
      exact (A ^ (k.val + 1)).toContinuousLinearMap.contDiff.contMDiff.comp hx.contMDiff
  have hξ_mfderiv : ∀ (k : Fin n) (p : M) (v : TangentSpace I p),
      (mfderiv I 𝓘(ℝ, V) (ξ k) p v : V) =
        (A ^ (k.val + 1)) (mfderiv I 𝓘(ℝ, V) x p v : V) := fun k p v ↦ by
    have hx_md : MDifferentiableAt I 𝓘(ℝ, V) x p :=
      (hx.contMDiff p).mdifferentiableAt (by simp)
    by_cases hk : k.val = 0
    · have heq : ξ k = (fun y : V ↦ A.toContinuousLinearMap y + c) ∘ x :=
        funext fun q ↦ by simp [ξ, hk]
      have hg : HasFDerivAt (fun y : V ↦ A.toContinuousLinearMap y + c)
          A.toContinuousLinearMap (x p) := by
        simpa only [add_zero] using
          A.toContinuousLinearMap.hasFDerivAt.fun_add (hasFDerivAt_const c (x p))
      have hcomp := heq ▸ hg.hasMFDerivAt.comp p hx_md.hasMFDerivAt
      rw [hk, zero_add, pow_one]; exact DFunLike.congr_fun hcomp.mfderiv v
    · have heq : ξ k = (A ^ (k.val + 1)).toContinuousLinearMap ∘ x :=
        funext fun q ↦ by simp [ξ, hk]
      have hcomp := heq ▸ (A ^ (k.val + 1)).toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.comp p
        hx_md.hasMFDerivAt
      exact DFunLike.congr_fun hcomp.mfderiv v
  rw [isNthOrderFlex_iff_diffEq hx, isNthOrderFlexDiffEq_iff]
  refine ⟨hξ_smooth, fun m p v ↦ ?_⟩
  let u : V := mfderiv I 𝓘(ℝ, V) x p v
  have hquad_eq : rembsJetQuad I x ξ m p v =
      ∑ k : Fin (m.val + 1), ⟪(A ^ k.val) u, (A ^ (m.val + 1 - k.val)) u⟫_ℝ := by
    rw [rembsJetQuad_def, Fin.sum_univ_succ]
    congr 1
    · change ⟪u, (mfderiv I 𝓘(ℝ, V) (ξ m) p v : V)⟫_ℝ = ⟪(A ^ 0) u, (A ^ (m.val + 1)) u⟫_ℝ
      rw [hξ_mfderiv m p v, pow_zero, one_apply_eq_self]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ⟪(mfderiv I 𝓘(ℝ, V) (ξ ⟨j.val, j.isLt.trans m.isLt⟩) p v : V),
          (mfderiv I 𝓘(ℝ, V) (ξ ⟨m.val - 1 - j.val, by omega⟩) p v : V)⟫_ℝ =
        ⟪(A ^ (j.val + 1)) u, (A ^ (m.val + 1 - (j.val + 1))) u⟫_ℝ
      rw [hξ_mfderiv, hξ_mfderiv, show m.val - 1 - j.val + 1 =
          m.val + 1 - (j.val + 1) by omega]; rfl
  rw [hquad_eq]
  let S : ℝ := ∑ k : Fin (m.val + 1), ⟪(A ^ k.val) u, (A ^ (m.val + 1 - k.val)) u⟫_ℝ
  have hterm : ∀ k : Fin (m.val + 1),
      ⟪(A ^ k.val) u, (A ^ (m.val + 1 - k.val)) u⟫_ℝ =
        -⟪(A ^ (Fin.revPerm k).val) u, (A ^ (m.val + 1 - (Fin.revPerm k).val)) u⟫_ℝ := fun k ↦ by
    have hk_le : k.val ≤ m.val := Nat.lt_succ_iff.mp k.isLt
    have h1 : m.val + 1 - k.val = 1 + (m.val - k.val) := by omega
    have hrev1 : (Fin.revPerm k).val = m.val - k.val := by simp [Fin.revPerm]
    have hrev2 : m.val + 1 - (Fin.revPerm k).val = k.val + 1 := by rw [hrev1]; omega
    have hpow_r : (A ^ (m.val + 1 - k.val)) u = A ((A ^ (m.val - k.val)) u) := by
      rw [h1, pow_add, pow_one, mul_apply_eq_comp]
    have hpow_l : A ((A ^ k.val) u) = (A ^ (k.val + 1)) u := by rw [pow_succ', mul_apply_eq_comp]
    have hskew := hA ((A ^ k.val) u) ((A ^ (m.val - k.val)) u)
    have hc : ⟪(A ^ (m.val - k.val)) u, A ((A ^ k.val) u)⟫_ℝ =
        ⟪A ((A ^ k.val) u), (A ^ (m.val - k.val)) u⟫_ℝ :=
      real_inner_comm (A ((A ^ k.val) u)) ((A ^ (m.val - k.val)) u)
    rw [hpow_r, hrev2, hrev1, ← hpow_l]
    linarith
  have hS_neg : S = -S := by
    calc
      S = ∑ k : Fin (m.val + 1), -⟪(A ^ (Fin.revPerm k).val) u,
            (A ^ (m.val + 1 - (Fin.revPerm k).val)) u⟫_ℝ := Finset.sum_congr rfl fun k _ ↦ hterm k
      _ = -∑ k : Fin (m.val + 1), ⟪(A ^ (Fin.revPerm k).val) u,
            (A ^ (m.val + 1 - (Fin.revPerm k).val)) u⟫_ℝ :=
        Finset.sum_neg_distrib (f := fun k : Fin (m.val + 1) ↦
          ⟪(A ^ (Fin.revPerm k).val) u, (A ^ (m.val + 1 - (Fin.revPerm k).val)) u⟫_ℝ)
      _ = -S := congr_arg Neg.neg (Equiv.sum_comp Fin.revPerm fun k : Fin (m.val + 1) ↦
          ⟪(A ^ k.val) u, (A ^ (m.val + 1 - k.val)) u⟫_ℝ)
  change S = 0; linarith

/-- Skew-symmetric affine characterization of trivial first-order flexes for smooth immersions into
a finite-dimensional inner product space: `IsTrivialFirstOrderFlex I x ξ₁` holds if and only if
$\xi_1(p) = A x(p) + c$ for some skew-symmetric linear map $A \in \mathfrak{so}(V)$ and
$c \in V$. -/
theorem isTrivialFirstOrderFlex_iff_exists_skewSymmetric {x ξ₁ : M → V}
    (hx : IsImmersion I 𝓘(ℝ, V) ∞ x) :
    IsTrivialFirstOrderFlex I x ξ₁ ↔
      ∃ (A : V →ₗ[ℝ] V) (c : V),
        EuclideanGeometry.IsSkewSymmetricLinearMap A ∧ ∀ p : M, ξ₁ p = A (x p) + c := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨v, hv, hξ⟩ := h.exists_infinitesimalRigidMotion
    obtain ⟨A, hA, c, hvc⟩ :=
      EuclideanGeometry.isInfinitesimalRigidMotion_iff_exists_skewSymmetric_add_const.mp hv
    exact ⟨A, c, hA, fun p ↦ (hξ p).trans (hvc (x p))⟩
  · rintro ⟨A, c, hA, hξ⟩
    have hflex1 : IsFirstOrderFlex I x ξ₁ := by
      have h1 := isNthOrderFlex_of_skewSymmetric hx A hA c 1
      have heq : (fun k : Fin 1 ↦ fun p : M ↦
          if k.val = 0 then A (x p) + c else (A ^ (k.val + 1)) (x p)) = ![ξ₁] := by
        ext k p; fin_cases k; simp [hξ p]
      rwa [isFirstOrderFlex_iff, ← heq]
    obtain ⟨Φ, hΦ0, hΦ_cd, hΦ_d⟩ := exists_cayley_affineIsometryEquiv_family A hA c
    have hid : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, ℝ × V) ∞ (@id (ℝ × V)) := by
      rw [contMDiff_prod_module_iff, ← contMDiff_prod_iff]; exact contMDiff_id
    exact ⟨hflex1, Φ, hΦ0, (hΦ_cd.contMDiff.comp hid).contMDiffOn,
      fun p ↦ by simpa only [hξ p] using hΦ_d (x p)⟩

/-- Infinitesimal rigid motion characterization of trivial first-order flexes for smooth immersions
into a finite-dimensional inner product space. -/
theorem isTrivialFirstOrderFlex_iff_exists_infinitesimalRigidMotion {x ξ₁ : M → V}
    (hx : IsImmersion I 𝓘(ℝ, V) ∞ x) :
    IsTrivialFirstOrderFlex I x ξ₁ ↔
      ∃ v : V → V, EuclideanGeometry.IsInfinitesimalRigidMotion v ∧ ∀ p : M, ξ₁ p = v (x p) := by
  refine ⟨IsTrivialFirstOrderFlex.exists_infinitesimalRigidMotion, ?_⟩
  rintro ⟨v, hv, hξ⟩
  obtain ⟨A, hA, c, hvc⟩ :=
    EuclideanGeometry.isInfinitesimalRigidMotion_iff_exists_skewSymmetric_add_const.mp hv
  exact (isTrivialFirstOrderFlex_iff_exists_skewSymmetric hx).mpr
    ⟨A, c, hA, fun p ↦ (hξ p).trans (hvc (x p))⟩

/-- Affinely spanning chord-variation characterization of trivial first-order flexes: when the
affine span of $x(M)$ equals $V$, `ξ₁` is a trivial first-order flex of `x` if and only if all
pairwise chord variations $\langle \xi_1(p) - \xi_1(q), x(p) - x(q) \rangle$ vanish. -/
theorem isTrivialFirstOrderFlex_iff_inner_sub_eq_zero_of_affineSpan_eq_top {x ξ₁ : M → V}
    (hx : IsImmersion I 𝓘(ℝ, V) ∞ x) (hspan : affineSpan ℝ (Set.range x) = ⊤) :
    IsTrivialFirstOrderFlex I x ξ₁ ↔
      ∀ p q : M, ⟪ξ₁ p - ξ₁ q, x p - x q⟫_ℝ = 0 := by
  refine ⟨fun h p q ↦ h.inner_sub_eq_zero p q, fun hchord ↦ ?_⟩
  have hmem : ξ₁ ∈
      LinearMap.ker (EuclideanGeometry.asimowRothRigidityMap (⊤ : SimpleGraph M) x) := by
    rw [← EuclideanGeometry.infinitesimalFlexSubmodule_def,
      EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff]
    intro p q _; rw [real_inner_comm]; exact hchord p q
  rw [(EuclideanGeometry.isInfinitesimallyRigid_top_of_affineSpan_eq_top x hspan :
      LinearMap.ker (EuclideanGeometry.asimowRothRigidityMap (⊤ : SimpleGraph M) x) =
        EuclideanGeometry.trivialFlexSubmodule x),
    EuclideanGeometry.mem_trivialFlexSubmodule_iff] at hmem
  obtain ⟨v, hv, rfl⟩ := hmem
  exact (isTrivialFirstOrderFlex_iff_exists_infinitesimalRigidMotion hx).mpr ⟨v, hv, fun _ ↦ rfl⟩

/-- **All-order Rembs extension of trivial first-order flexes**: for every $n \ge 1$, every trivial
first-order flex `ξ₁` of a smooth immersion `x : M → V` extends to a geometric $n$-th order
infinitesimal flex `ξ : Fin n → M → V` with `ξ ⟨0, hn⟩ = ξ₁`. -/
theorem IsTrivialFirstOrderFlex.exists_isNthOrderFlex {x ξ₁ : M → V}
    (h : IsTrivialFirstOrderFlex I x ξ₁) (hx : IsImmersion I 𝓘(ℝ, V) ∞ x)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ ξ : Fin n → M → V, ξ ⟨0, hn⟩ = ξ₁ ∧ IsNthOrderFlex I x ξ := by
  obtain ⟨A, c, hA, hξ₁⟩ := (isTrivialFirstOrderFlex_iff_exists_skewSymmetric hx).mp h
  exact ⟨fun k p ↦ if k.val = 0 then A (x p) + c else (A ^ (k.val + 1)) (x p),
    funext fun p ↦ (hξ₁ p).symm, isNthOrderFlex_of_skewSymmetric hx A hA c n⟩

/-- Every trivial first-order flex of a smooth immersion `x : M → V` extends to a second-order
infinitesimal flex. -/
theorem IsTrivialFirstOrderFlex.extendsToSecondOrderFlex {x ξ₁ : M → V}
    (h : IsTrivialFirstOrderFlex I x ξ₁) (hx : IsImmersion I 𝓘(ℝ, V) ∞ x) :
    ExtendsToSecondOrderFlex I x ξ₁ := by
  obtain ⟨ξ, hξ0, hξ⟩ := h.exists_isNthOrderFlex hx (by decide : 1 ≤ 2)
  refine ⟨ξ 1, ?_⟩
  rw [isSecondOrderFlex_iff]
  have heq : (![ξ₁, ξ 1] : Fin 2 → M → V) = ξ := by
    ext k p; fin_cases k
    · exact (congr_fun hξ0 p).symm
    · rfl
  rwa [heq]

end CayleyAndReverse

section CrossProduct3D

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Darboux's cross-product characterization of trivial flexes in $\mathbb{R}^3$**: for a smooth
immersion `x : M → EuclideanSpace ℝ (Fin 3)`, a vector field `ξ₁` is a trivial first-order flex if
and only if $\xi_1(p) = a \times x(p) + c$ for some angular-velocity and translation vectors
$a, c \in \mathbb{R}^3$. -/
theorem isTrivialFirstOrderFlex_iff_exists_crossProduct
    {x ξ₁ : M → EuclideanSpace ℝ (Fin 3)}
    (hx : IsImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ x) :
    IsTrivialFirstOrderFlex I x ξ₁ ↔
      ∃ a c : EuclideanSpace ℝ (Fin 3),
        ∀ p : M, ξ₁ p = toLp 2 (ofLp a ⨯₃ ofLp (x p)) + c := by
  rw [isTrivialFirstOrderFlex_iff_exists_skewSymmetric hx]
  constructor
  · rintro ⟨A, c, hA, hξ⟩
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    set Mmat := LinearMap.toMatrix b.toBasis b.toBasis A
    have hM : Mmatᵀ = -Mmat :=
      Matrix.mem_skewAdjoint_matrix_iff.mp
        ((EuclideanGeometry.toMatrix_mem_skewAdjoint_iff A).mp hA)
    have hent : ∀ i j : Fin 3, Mmat j i = -Mmat i j := fun i j ↦ by
      simpa only [Matrix.transpose_apply, Matrix.neg_apply] using congr_fun (congr_fun hM i) j
    have h00 : Mmat 0 0 = 0 := by linarith [hent 0 0]
    have h11 : Mmat 1 1 = 0 := by linarith [hent 1 1]
    have h22 : Mmat 2 2 = 0 := by linarith [hent 2 2]
    have h01 : Mmat 0 1 = -Mmat 1 0 := hent 1 0
    have h12 : Mmat 1 2 = -Mmat 2 1 := hent 2 1
    have h20 : Mmat 2 0 = -Mmat 0 2 := hent 0 2
    let a : EuclideanSpace ℝ (Fin 3) := toLp 2 ![Mmat 2 1, Mmat 0 2, Mmat 1 0]
    refine ⟨a, c, fun p ↦ ?_⟩
    rw [hξ p]; congr 1
    have hm : Mmat *ᵥ (b.toBasis.repr (x p) : Fin 3 → ℝ) = b.toBasis.repr (A (x p)) :=
      LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis A (x p)
    have hrepr : ∀ w : EuclideanSpace ℝ (Fin 3), (b.toBasis.repr w : Fin 3 → ℝ) = ofLp w :=
      fun w ↦ funext fun i ↦ by simp [b]
    rw [hrepr (x p), hrepr (A (x p))] at hm
    ext i
    have hi : (A (x p)).ofLp i = (Mmat *ᵥ ofLp (x p)) i := (congr_fun hm i).symm
    rw [hi]
    fin_cases i <;>
      simp [a, Matrix.mulVec, dotProduct, Fin.sum_univ_three, cross_apply,
        h00, h11, h22, h01, h12, h20] <;> ring
  · rintro ⟨a, c, hξ⟩
    let A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      { toFun := fun u ↦ toLp 2 (ofLp a ⨯₃ ofLp u)
        map_add' := fun u w ↦ by ext i; fin_cases i <;> simp [cross_apply] <;> ring
        map_smul' := fun r u ↦ by ext i; fin_cases i <;> simp [cross_apply] }
    have hAskew : EuclideanGeometry.IsSkewSymmetricLinearMap A := fun u w ↦ by
      rw [PiLp.inner_apply, PiLp.inner_apply]
      simp [A, Fin.sum_univ_three, cross_apply]; ring
    exact ⟨A, c, hAskew, hξ⟩

end CrossProduct3D

/-! ### Isometric immersion flows and first-order flex half-velocities -/

section IsometricFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- If `X : ℝ → M → V` is jointly $C^\infty$ on $U \times M$ with $U \subseteq \mathbb{R}$ open,
$r_0, r \in U$, $X_r$ is a smooth immersion, and every slice $X_s$ ($s \in U$) induces the same
tangent norm $\|d(X_s)_p v\| = \|d(X_{r_0})_p v\|$, then $\frac{1}{2} \partial_s X(s, \cdot)|_{s=r}$
is a first-order infinitesimal flex of $X_r$. -/
theorem isFirstOrderFlex_half_paramVelocity_of_isometricFamily
    {U : Set ℝ} (hU : IsOpen U) {r₀ r : ℝ} (hr₀ : r₀ ∈ U) (hr : r ∈ U) {X : ℝ → M → V}
    (hX : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞ (Function.uncurry X) (U ×ˢ Set.univ))
    (hx : IsImmersion I 𝓘(ℝ, V) ∞ (X r))
    (hiso : ∀ s ∈ U, ∀ (p : M) (v : TangentSpace I p),
      ‖mfderiv I 𝓘(ℝ, V) (X s) p v‖ = ‖mfderiv I 𝓘(ℝ, V) (X r₀) p v‖) :
    IsFirstOrderFlex I (X r) (fun p ↦ (1 / 2 : ℝ) • paramVelocity X r p) := by
  have hvel_smooth : ContMDiff I 𝓘(ℝ, V) ∞ (paramVelocity X r) :=
    contMDiff_paramVelocity hU hr hX
  let Lhalf : V →L[ℝ] V := ContinuousLinearMap.lsmul ℝ ℝ (1 / 2 : ℝ)
  rw [isFirstOrderFlex_iff_inner_mfderiv_eq_zero hx]
  refine ⟨Lhalf.contMDiff.comp hvel_smooth, fun p v ↦ ?_⟩
  have hconst : HasDerivAt
      (fun s ↦ ⟪mfderiv I 𝓘(ℝ, V) (X s) p v, mfderiv I 𝓘(ℝ, V) (X s) p v⟫_ℝ) 0 r := by
    have hr₀_eq : ‖mfderiv I 𝓘(ℝ, V) (X r₀) p v‖ ^ 2 =
        ⟪mfderiv I 𝓘(ℝ, V) (X r₀) p v, mfderiv I 𝓘(ℝ, V) (X r₀) p v⟫_ℝ := by
      have hmd₀ : MDifferentiableAt I 𝓘(ℝ, V) (X r₀) p :=
        (contMDiff_slice_of_contMDiffOn_uncurry hU hX hr₀ p).mdifferentiableAt (by simp)
      rw [hmd₀.hasMFDerivAt.mfderiv, real_inner_self_eq_norm_sq]
    refine (hasDerivAt_const r
      ⟪mfderiv I 𝓘(ℝ, V) (X r₀) p v, mfderiv I 𝓘(ℝ, V) (X r₀) p v⟫_ℝ).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hr] with s hs
    rw [real_inner_self_eq_norm_sq, hiso s hs p v, hr₀_eq]
  let u₁ : V := mfderiv I 𝓘(ℝ, V) (X r) p v
  let u₂ : V := mfderiv I 𝓘(ℝ, V) (paramVelocity X r) p v
  have hsum : @inner ℝ V _ u₂ u₁ + @inner ℝ V _ u₁ u₂ = 0 :=
    (hasDerivAt_inner_mfderiv hU hr hX hX p v v).unique hconst
  have hc : @inner ℝ V _ u₂ u₁ = @inner ℝ V _ u₁ u₂ := real_inner_comm u₁ u₂
  have horth : @inner ℝ V _ u₁ u₂ = 0 := by linarith
  have hmfd_half : (mfderiv I 𝓘(ℝ, V) (fun q ↦ (1 / 2 : ℝ) • paramVelocity X r q) p v : V) =
      (1 / 2 : ℝ) • u₂ := by
    have hcomp : HasMFDerivAt I 𝓘(ℝ, V) (Lhalf ∘ paramVelocity X r) p
        (Lhalf.comp (mfderiv I 𝓘(ℝ, V) (paramVelocity X r) p)) :=
      Lhalf.hasFDerivAt.hasMFDerivAt.comp p
        ((hvel_smooth p).mdifferentiableAt (by simp)).hasMFDerivAt
    exact DFunLike.congr_fun hcomp.mfderiv v
  change @inner ℝ V _ u₁ (mfderiv I 𝓘(ℝ, V) (fun q ↦ (1 / 2 : ℝ) • paramVelocity X r q) p v) = 0
  rw [hmfd_half, real_inner_smul_right, horth, mul_zero]

end IsometricFlow

/-! ### Planar surface, Monge--Ampère normal obstruction, and Rembs--Efimov benchmarks -/

section PlanarBenchmarks

/-- Standard isometric embedding $(u, v) \mapsto (u, v, 0)$ of the Euclidean plane
$\mathbb{R}^2$ into $\mathbb{R}^3$. -/
def planarSurface (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![p (0 : Fin 2), p (1 : Fin 2), 0]

/-- Definitional unfolding of `Manifold.planarSurface`. -/
theorem planarSurface_def (p : EuclideanSpace ℝ (Fin 2)) :
    planarSurface p = toLp 2 ![p (0 : Fin 2), p (1 : Fin 2), 0] := rfl

@[simp, grind =]
theorem planarSurface_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    planarSurface p (0 : Fin 3) = p (0 : Fin 2) := rfl

@[simp, grind =]
theorem planarSurface_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    planarSurface p (1 : Fin 3) = p (1 : Fin 2) := rfl

@[simp, grind =]
theorem planarSurface_apply_two (p : EuclideanSpace ℝ (Fin 2)) :
    planarSurface p (2 : Fin 3) = 0 := rfl

private noncomputable def planarSurfaceCLM :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 3) 1) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 3) 1)

private lemma planarSurfaceCLM_eq : (planarSurfaceCLM : EuclideanSpace ℝ (Fin 2) → _) =
    planarSurface := by
  ext p i; fin_cases i <;> simp [planarSurfaceCLM, planarSurface_def]

/-- `Manifold.planarSurface` is a smooth immersion of $\mathbb{R}^2$ into $\mathbb{R}^3$. -/
theorem isImmersion_planarSurface :
    IsImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ planarSurface := by
  let proj2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (EuclideanSpace.single (0 : Fin 2) 1) +
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (EuclideanSpace.single (1 : Fin 2) 1)
  have hsmooth : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ planarSurface :=
    planarSurfaceCLM_eq ▸ planarSurfaceCLM.contMDiff
  refine hsmooth.isImmersion_of_leftInverse (g := proj2) (by simp)
    (fun p ↦ (proj2.contMDiff (n := ∞) (planarSurface p)).mdifferentiableAt (by simp)) fun p ↦ ?_
  ext i; fin_cases i <;> simp [proj2]

/-- `Manifold.planarSurface` is a smooth embedding of $\mathbb{R}^2$ into $\mathbb{R}^3$. -/
theorem isSmoothEmbedding_planarSurface :
    IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ planarSurface := by
  let proj2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (EuclideanSpace.single (0 : Fin 2) 1) +
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (EuclideanSpace.single (1 : Fin 2) 1)
  have hleft : LeftInverse proj2 planarSurface := fun p ↦ by ext i; fin_cases i <;> simp [proj2]
  refine ⟨isImmersion_planarSurface,
    Topology.IsEmbedding.of_comp isImmersion_planarSurface.contMDiff.continuous proj2.continuous ?_⟩
  simpa only [show proj2 ∘ planarSurface = id from funext hleft] using Topology.IsEmbedding.id

private noncomputable def dirDeriv2D (v : EuclideanSpace ℝ (Fin 2))
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (q : EuclideanSpace ℝ (Fin 2)) : ℝ := fderiv ℝ g q v

private lemma contDiff_dirDeriv2D (v : EuclideanSpace ℝ (Fin 2))
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (dirDeriv2D v g) :=
  (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma dirDeriv2D_comm (u w : EuclideanSpace ℝ (Fin 2))
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContDiff ℝ ∞ g) (q : EuclideanSpace ℝ (Fin 2)) :
    dirDeriv2D u (dirDeriv2D w g) q = dirDeriv2D w (dirDeriv2D u g) q := by
  have hfg : DifferentiableAt ℝ (fderiv ℝ g) q :=
    ((hg.fderiv_right (m := ∞) (by simp)).contDiffAt (x := q)).differentiableAt (by simp)
  have huw : HasFDerivAt (dirDeriv2D w g)
      ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ g) q)) q :=
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp q hfg.hasFDerivAt
  have hwu : HasFDerivAt (dirDeriv2D u g)
      ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ g) q)) q :=
    (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp q hfg.hasFDerivAt
  change fderiv ℝ (dirDeriv2D w g) q u = fderiv ℝ (dirDeriv2D u g) q w
  rw [huw.fderiv, hwu.fderiv]
  exact hg.contDiffAt.isSymmSndFDerivAt (by simp) u w

private lemma dirDeriv2D_add (v : EuclideanSpace ℝ (Fin 2))
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (q : EuclideanSpace ℝ (Fin 2)) :
    dirDeriv2D v (fun y ↦ f y + g y) q = dirDeriv2D v f q + dirDeriv2D v g q := by
  have hd : HasFDerivAt (fun y ↦ f y + g y) (fderiv ℝ f q + fderiv ℝ g q) q :=
    ((hf.contDiffAt (x := q)).differentiableAt (by simp)).hasFDerivAt.fun_add
      ((hg.contDiffAt (x := q)).differentiableAt (by simp)).hasFDerivAt
  simp [dirDeriv2D, hd.fderiv]

private lemma dirDeriv2D_mul (v : EuclideanSpace ℝ (Fin 2))
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (q : EuclideanSpace ℝ (Fin 2)) :
    dirDeriv2D v (fun y ↦ f y * g y) q = dirDeriv2D v f q * g q + f q * dirDeriv2D v g q := by
  have hd : HasFDerivAt (fun y ↦ f y * g y) (f q • fderiv ℝ g q + g q • fderiv ℝ f q) q :=
    ((hf.contDiffAt (x := q)).differentiableAt (by simp)).hasFDerivAt.fun_mul
      ((hg.contDiffAt (x := q)).differentiableAt (by simp)).hasFDerivAt
  dsimp [dirDeriv2D]; rw [hd.fderiv]; simp only [add_apply, smul_apply, smul_eq_mul]; ring

private lemma dirDeriv2D_const_mul (v : EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ ∞ f) (q : EuclideanSpace ℝ (Fin 2)) :
    dirDeriv2D v (fun y ↦ c * f y) q = c * dirDeriv2D v f q := by
  have hd : HasFDerivAt (fun y ↦ c * f y) (c • fderiv ℝ f q) q :=
    ((hf.contDiffAt (x := q)).differentiableAt (by simp)).hasFDerivAt.const_mul c
  simp [dirDeriv2D, hd.fderiv]

/-- **Monge--Ampère obstruction for normal planar flexes**: if a smooth normal displacement
$(u, v) \mapsto (0, 0, h(u, v))$ of `Manifold.planarSurface` extends to a smooth second-order
infinitesimal flex, then its Hessian determinant $h_{uu} h_{vv} - h_{uv}^2$ vanishes identically
on $\mathbb{R}^2$. -/
theorem mongeAmpere_eq_zero_of_extendsToSecondOrderFlex_planarNormal
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : ContDiff ℝ ∞ h)
    (hext : ExtendsToSecondOrderFlex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      planarSurface (fun q ↦ toLp 2 ![0, 0, h q]))
    (p : EuclideanSpace ℝ (Fin 2)) :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
    fderiv ℝ (fun q ↦ fderiv ℝ h q e₀) p e₀ * fderiv ℝ (fun q ↦ fderiv ℝ h q e₁) p e₁ -
      fderiv ℝ (fun q ↦ fderiv ℝ h q e₁) p e₀ ^ 2 = 0 := by
  intro e₀ e₁
  obtain ⟨ξ₂, hsec⟩ := hext
  obtain ⟨_, hξ₂_md, hpde⟩ :=
    (isSecondOrderFlex_iff_inner_mfderiv_eq_zero isImmersion_planarSurface).mp hsec
  have hξ₂ : ContDiff ℝ ∞ ξ₂ := contMDiff_iff_contDiff.mp hξ₂_md
  let b₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) 1
  let ξ₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun q ↦ toLp 2 ![0, 0, h q]
  have hξ₁_eq : ξ₁ = fun q ↦ h q • b₂ := by ext q i; fin_cases i <;> simp [ξ₁, b₂]
  let α : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ (ξ₂ q).ofLp (0 : Fin 3)
  let β : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ (ξ₂ q).ofLp (1 : Fin 3)
  have hα : ContDiff ℝ ∞ α := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hξ₂
  have hβ : ContDiff ℝ ∞ β := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hξ₂
  have hquad : ∀ q v : EuclideanSpace ℝ (Fin 2),
      v.ofLp 0 * dirDeriv2D v α q + v.ofLp 1 * dirDeriv2D v β q +
        (dirDeriv2D v h q) ^ 2 = 0 := fun q v ↦ by
    have h2 := (hpde q ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q).symm v)).2
    have hm1 : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        planarSurface q ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q).symm v) :
        EuclideanSpace ℝ (Fin 3)) = planarSurface v := by
      rw [mfderiv_eq_fderiv, ← planarSurfaceCLM_eq, planarSurfaceCLM.fderiv]; rfl
    have hm2 : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        ξ₂ q ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q).symm v) :
        EuclideanSpace ℝ (Fin 3)) = fderiv ℝ ξ₂ q v := by rw [mfderiv_eq_fderiv]; rfl
    have hm3 : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        ξ₁ q ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q).symm v) :
        EuclideanSpace ℝ (Fin 3)) = (dirDeriv2D v h q) • b₂ := by
      have hd : HasFDerivAt ξ₁ ((fderiv ℝ h q).smulRight b₂) q :=
        hξ₁_eq ▸ (hh.contDiffAt.differentiableAt (by simp)).hasFDerivAt.smul_const b₂
      rw [mfderiv_eq_fderiv]; change fderiv ℝ ξ₁ q v = (dirDeriv2D v h q) • b₂; rw [hd.fderiv]; rfl
    have hαd : (fderiv ℝ ξ₂ q v).ofLp 0 = dirDeriv2D v α q := by
      have hd : HasFDerivAt α
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp (fderiv ℝ ξ₂ q)) q :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp q
          ((hξ₂.contDiffAt (x := q)).differentiableAt (by simp)).hasFDerivAt
      change (fderiv ℝ ξ₂ q v).ofLp 0 = fderiv ℝ α q v
      rw [hd.fderiv]; rfl
    have hβd : (fderiv ℝ ξ₂ q v).ofLp 1 = dirDeriv2D v β q := by
      have hd : HasFDerivAt β
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).comp (fderiv ℝ ξ₂ q)) q :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp q
          ((hξ₂.contDiffAt (x := q)).differentiableAt (by simp)).hasFDerivAt
      change (fderiv ℝ ξ₂ q v).ofLp 1 = fderiv ℝ β q v
      rw [hd.fderiv]; rfl
    change @inner ℝ (EuclideanSpace ℝ (Fin 3)) _
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          planarSurface q ((tangentSpaceCastModel _ q).symm v))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          ξ₂ q ((tangentSpaceCastModel _ q).symm v)) +
      @inner ℝ (EuclideanSpace ℝ (Fin 3)) _
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          ξ₁ q ((tangentSpaceCastModel _ q).symm v))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          ξ₁ q ((tangentSpaceCastModel _ q).symm v)) = 0 at h2
    rw [hm1, hm2, hm3, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three,
      Fin.sum_univ_three] at h2
    simp only [planarSurface_apply_zero, planarSurface_apply_one, planarSurface_apply_two,
      RCLike.inner_apply, conj_trivial, mul_zero, add_zero, hαd, hβd, b₂] at h2
    have hb2_0 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)).ofLp 0 = 0 := by simp
    have hb2_1 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)).ofLp 1 = 0 := by simp
    have hb2_2 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)).ofLp 2 = 1 := by simp
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hb2_0, hb2_1, hb2_2, mul_zero,
      mul_one, zero_add] at h2
    linarith
  have heq1 : dirDeriv2D e₀ α = fun q ↦ -(1 : ℝ) * (dirDeriv2D e₀ h q * dirDeriv2D e₀ h q) :=
    funext fun q ↦ by
      have h0 := hquad q e₀
      rw [show e₀.ofLp 0 = 1 by simp [e₀], show e₀.ofLp 1 = 0 by simp [e₀]] at h0; linarith
  have heq2 : dirDeriv2D e₁ β = fun q ↦ -(1 : ℝ) * (dirDeriv2D e₁ h q * dirDeriv2D e₁ h q) :=
    funext fun q ↦ by
      have h1 := hquad q e₁
      rw [show e₁.ofLp 0 = 0 by simp [e₁], show e₁.ofLp 1 = 1 by simp [e₁]] at h1; linarith
  have heq3 : (fun q ↦ dirDeriv2D e₁ α q + dirDeriv2D e₀ β q) =
      fun q ↦ (-2 : ℝ) * (dirDeriv2D e₀ h q * dirDeriv2D e₁ h q) := funext fun q ↦ by
    have h01 := hquad q (e₀ + e₁)
    rw [show (e₀ + e₁).ofLp 0 = 1 by simp [e₀, e₁], show (e₀ + e₁).ofLp 1 = 1 by simp [e₀, e₁],
      show dirDeriv2D (e₀ + e₁) α q = dirDeriv2D e₀ α q + dirDeriv2D e₁ α q from
        map_add (fderiv ℝ α q) e₀ e₁,
      show dirDeriv2D (e₀ + e₁) β q = dirDeriv2D e₀ β q + dirDeriv2D e₁ β q from
        map_add (fderiv ℝ β q) e₀ e₁,
      show dirDeriv2D (e₀ + e₁) h q = dirDeriv2D e₀ h q + dirDeriv2D e₁ h q from
        map_add (fderiv ℝ h q) e₀ e₁] at h01
    linarith [congr_fun heq1 q, congr_fun heq2 q]
  have hD0h : ContDiff ℝ ∞ (dirDeriv2D e₀ h) := contDiff_dirDeriv2D e₀ hh
  have hD1h : ContDiff ℝ ∞ (dirDeriv2D e₁ h) := contDiff_dirDeriv2D e₁ hh
  have hD11h : ContDiff ℝ ∞ (dirDeriv2D e₁ (dirDeriv2D e₁ h)) := contDiff_dirDeriv2D e₁ hD1h
  have hD10h : ContDiff ℝ ∞ (dirDeriv2D e₁ (dirDeriv2D e₀ h)) := contDiff_dirDeriv2D e₁ hD0h
  have hD01h : ContDiff ℝ ∞ (dirDeriv2D e₀ (dirDeriv2D e₁ h)) := contDiff_dirDeriv2D e₀ hD1h
  have hcomm_h : dirDeriv2D e₁ (dirDeriv2D e₀ h) = dirDeriv2D e₀ (dirDeriv2D e₁ h) :=
    funext (dirDeriv2D_comm e₁ e₀ hh)
  have hlhs_zero :
      dirDeriv2D e₁ (dirDeriv2D e₁ (dirDeriv2D e₀ α)) p +
        dirDeriv2D e₀ (dirDeriv2D e₀ (dirDeriv2D e₁ β)) p -
        dirDeriv2D e₀ (dirDeriv2D e₁ (fun q ↦ dirDeriv2D e₁ α q + dirDeriv2D e₀ β q)) p = 0 := by
    rw [funext (dirDeriv2D_add e₁ (contDiff_dirDeriv2D e₁ hα) (contDiff_dirDeriv2D e₀ hβ)),
      dirDeriv2D_add e₀ (contDiff_dirDeriv2D e₁ (contDiff_dirDeriv2D e₁ hα))
        (contDiff_dirDeriv2D e₁ (contDiff_dirDeriv2D e₀ hβ)),
      funext (dirDeriv2D_comm e₁ e₀ hα),
      dirDeriv2D_comm e₁ e₀ (contDiff_dirDeriv2D e₁ hα) p,
      ← funext (dirDeriv2D_comm e₀ e₁ hβ)]
    ring
  have hrhs1 : dirDeriv2D e₁ (dirDeriv2D e₁ (dirDeriv2D e₀ α)) p =
      -(2 : ℝ) * (dirDeriv2D e₀ (dirDeriv2D e₁ h) p ^ 2 +
        dirDeriv2D e₀ h p * dirDeriv2D e₀ (dirDeriv2D e₁ (dirDeriv2D e₁ h)) p) := by
    have hstep1 : dirDeriv2D e₁ (dirDeriv2D e₀ α) =
        fun q ↦ -(1 : ℝ) * (dirDeriv2D e₁ (dirDeriv2D e₀ h) q * dirDeriv2D e₀ h q +
          dirDeriv2D e₀ h q * dirDeriv2D e₁ (dirDeriv2D e₀ h) q) := by
      rw [heq1]; ext q
      rw [dirDeriv2D_const_mul e₁ (-1) (hD0h.mul hD0h) q, dirDeriv2D_mul e₁ hD0h hD0h q]
    rw [hstep1, dirDeriv2D_const_mul e₁ (-1) ((hD10h.mul hD0h).add (hD0h.mul hD10h)) p,
      dirDeriv2D_add e₁ (hD10h.mul hD0h) (hD0h.mul hD10h) p,
      dirDeriv2D_mul e₁ hD10h hD0h p, dirDeriv2D_mul e₁ hD0h hD10h p]
    have hc_third : dirDeriv2D e₁ (dirDeriv2D e₁ (dirDeriv2D e₀ h)) p =
        dirDeriv2D e₀ (dirDeriv2D e₁ (dirDeriv2D e₁ h)) p := by
      rw [hcomm_h, dirDeriv2D_comm e₁ e₀ hD1h p]
    rw [hc_third, hcomm_h]; ring
  have hrhs2 : dirDeriv2D e₀ (dirDeriv2D e₀ (dirDeriv2D e₁ β)) p =
      -(2 : ℝ) * (dirDeriv2D e₀ (dirDeriv2D e₁ h) p ^ 2 +
        dirDeriv2D e₁ h p * dirDeriv2D e₀ (dirDeriv2D e₀ (dirDeriv2D e₁ h)) p) := by
    have hstep1 : dirDeriv2D e₀ (dirDeriv2D e₁ β) =
        fun q ↦ -(1 : ℝ) * (dirDeriv2D e₀ (dirDeriv2D e₁ h) q * dirDeriv2D e₁ h q +
          dirDeriv2D e₁ h q * dirDeriv2D e₀ (dirDeriv2D e₁ h) q) := by
      rw [heq2]; ext q
      rw [dirDeriv2D_const_mul e₀ (-1) (hD1h.mul hD1h) q, dirDeriv2D_mul e₀ hD1h hD1h q]
    rw [hstep1, dirDeriv2D_const_mul e₀ (-1) ((hD01h.mul hD1h).add (hD1h.mul hD01h)) p,
      dirDeriv2D_add e₀ (hD01h.mul hD1h) (hD1h.mul hD01h) p,
      dirDeriv2D_mul e₀ hD01h hD1h p, dirDeriv2D_mul e₀ hD1h hD01h p]
    ring
  have hrhs3 : dirDeriv2D e₀ (dirDeriv2D e₁ (fun q ↦ dirDeriv2D e₁ α q + dirDeriv2D e₀ β q)) p =
      (-2 : ℝ) * (dirDeriv2D e₀ (dirDeriv2D e₀ (dirDeriv2D e₁ h)) p * dirDeriv2D e₁ h p +
        dirDeriv2D e₀ (dirDeriv2D e₁ h) p * dirDeriv2D e₀ (dirDeriv2D e₁ h) p +
        dirDeriv2D e₀ (dirDeriv2D e₀ h) p * dirDeriv2D e₁ (dirDeriv2D e₁ h) p +
        dirDeriv2D e₀ h p * dirDeriv2D e₀ (dirDeriv2D e₁ (dirDeriv2D e₁ h)) p) := by
    have hstep1 : dirDeriv2D e₁ (fun q ↦ dirDeriv2D e₁ α q + dirDeriv2D e₀ β q) =
        fun q ↦ (-2 : ℝ) * (dirDeriv2D e₁ (dirDeriv2D e₀ h) q * dirDeriv2D e₁ h q +
          dirDeriv2D e₀ h q * dirDeriv2D e₁ (dirDeriv2D e₁ h) q) := by
      rw [heq3]; ext q
      rw [dirDeriv2D_const_mul e₁ (-2) (hD0h.mul hD1h) q, dirDeriv2D_mul e₁ hD0h hD1h q]
    rw [hstep1, dirDeriv2D_const_mul e₀ (-2) ((hD10h.mul hD1h).add (hD0h.mul hD11h)) p,
      dirDeriv2D_add e₀ (hD10h.mul hD1h) (hD0h.mul hD11h) p,
      dirDeriv2D_mul e₀ hD10h hD1h p, dirDeriv2D_mul e₀ hD0h hD11h p, hcomm_h]
    ring
  rw [hrhs1, hrhs2, hrhs3] at hlhs_zero
  change dirDeriv2D e₀ (dirDeriv2D e₀ h) p * dirDeriv2D e₁ (dirDeriv2D e₁ h) p -
    dirDeriv2D e₀ (dirDeriv2D e₁ h) p ^ 2 = 0
  linarith

/-- Rembs--Efimov paraboloidal normal velocity field
$(u, v) \mapsto \bigl(0, 0, \frac{1}{2}(u^2 + v^2)\bigr)$ on $\mathbb{R}^2$. -/
noncomputable def paraboloidFlex (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![0, 0, (p (0 : Fin 2) ^ 2 + p (1 : Fin 2) ^ 2) / 2]

/-- Definitional unfolding of `Manifold.paraboloidFlex`. -/
theorem paraboloidFlex_def (p : EuclideanSpace ℝ (Fin 2)) :
    paraboloidFlex p = toLp 2 ![0, 0, (p (0 : Fin 2) ^ 2 + p (1 : Fin 2) ^ 2) / 2] := rfl

@[simp, grind =]
theorem paraboloidFlex_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    paraboloidFlex p (0 : Fin 3) = 0 := rfl

@[simp, grind =]
theorem paraboloidFlex_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    paraboloidFlex p (1 : Fin 3) = 0 := rfl

@[simp, grind =]
theorem paraboloidFlex_apply_two (p : EuclideanSpace ℝ (Fin 2)) :
    paraboloidFlex p (2 : Fin 3) = (p (0 : Fin 2) ^ 2 + p (1 : Fin 2) ^ 2) / 2 := rfl

private lemma isFirstOrderFlex_planarSurface_normal {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : ContDiff ℝ ∞ h) :
    IsFirstOrderFlex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      planarSurface (fun p ↦ toLp 2 ![0, 0, h p]) := by
  let b₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) 1
  let ξ₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun p ↦ toLp 2 ![0, 0, h p]
  have hξ₁_eq : ξ₁ = fun p ↦ h p • b₂ := by ext p i; fin_cases i <;> simp [ξ₁, b₂]
  have hξ₁_cd : ContDiff ℝ ∞ ξ₁ := hξ₁_eq.symm ▸ (hh.smul contDiff_const)
  rw [isFirstOrderFlex_iff_coordPDE isImmersion_planarSurface]
  refine ⟨hξ₁_cd, fun p ↦ ?_⟩
  have hps_fd : ∀ v : EuclideanSpace ℝ (Fin 2), fderiv ℝ planarSurface p v = planarSurface v :=
    fun _ ↦ by rw [← planarSurfaceCLM_eq, planarSurfaceCLM.fderiv]
  have hξ_fd : ∀ v : EuclideanSpace ℝ (Fin 2), fderiv ℝ ξ₁ p v = (fderiv ℝ h p v) • b₂ := fun v ↦ by
    have hd : HasFDerivAt ξ₁ ((fderiv ℝ h p).smulRight b₂) p :=
      hξ₁_eq ▸ (hh.contDiffAt.differentiableAt (by simp)).hasFDerivAt.smul_const b₂
    rw [hd.fderiv]; rfl
  change ⟪fderiv ℝ planarSurface p (EuclideanSpace.single 0 1),
        fderiv ℝ ξ₁ p (EuclideanSpace.single 0 1)⟫_ℝ = 0 ∧
      ⟪fderiv ℝ planarSurface p (EuclideanSpace.single 0 1),
        fderiv ℝ ξ₁ p (EuclideanSpace.single 1 1)⟫_ℝ +
        ⟪fderiv ℝ planarSurface p (EuclideanSpace.single 1 1),
          fderiv ℝ ξ₁ p (EuclideanSpace.single 0 1)⟫_ℝ = 0 ∧
      ⟪fderiv ℝ planarSurface p (EuclideanSpace.single 1 1),
        fderiv ℝ ξ₁ p (EuclideanSpace.single 1 1)⟫_ℝ = 0
  simp [hps_fd, hξ_fd, PiLp.inner_apply, b₂]

/-- `Manifold.paraboloidFlex` is a first-order infinitesimal flex of `Manifold.planarSurface`. -/
theorem isFirstOrderFlex_planarSurface_paraboloidFlex :
    IsFirstOrderFlex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) planarSurface paraboloidFlex :=
  isFirstOrderFlex_planarSurface_normal
    ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)).div_const 2)

/-- `Manifold.paraboloidFlex` is a **nontrivial** first-order flex of `Manifold.planarSurface`: it
cannot be generated by any smooth family of ambient Euclidean rigid motions. -/
theorem not_isTrivialFirstOrderFlex_planarSurface_paraboloidFlex :
    ¬ IsTrivialFirstOrderFlex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) planarSurface paraboloidFlex := by
  intro htriv
  obtain ⟨A, c, _, hξ⟩ :=
    (isTrivialFirstOrderFlex_iff_exists_skewSymmetric isImmersion_planarSurface).mp htriv
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  have hps_neg : planarSurface (-e₀) = -planarSurface e₀ := by
    ext i; fin_cases i <;> simp [planarSurface_def]
  have hps_zero : planarSurface 0 = 0 := by ext i; fin_cases i <;> simp [planarSurface_def]
  have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w (2 : Fin 3)) (hξ 0)
  have hpos := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w (2 : Fin 3)) (hξ e₀)
  have hneg := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w (2 : Fin 3)) (hξ (-e₀))
  rw [hps_zero, map_zero, zero_add] at h0
  rw [hps_neg, map_neg] at hneg
  simp only [paraboloidFlex_apply_two, PiLp.add_apply, PiLp.neg_apply, PiLp.zero_apply,
    show e₀ (0 : Fin 2) = 1 by simp [e₀], show e₀ (1 : Fin 2) = 0 by simp [e₀]] at h0 hpos hneg
  norm_num at h0 hpos hneg; linarith

/-- The Euclidean plane `Manifold.planarSurface` is first-order infinitesimally nonrigid in
$\mathbb{R}^3$. -/
theorem isFirstOrderNonrigid_planarSurface :
    IsFirstOrderNonrigid 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) planarSurface :=
  isFirstOrderNonrigid_iff.mpr
    ⟨paraboloidFlex, isFirstOrderFlex_planarSurface_paraboloidFlex,
      not_isTrivialFirstOrderFlex_planarSurface_paraboloidFlex⟩

/-- **Rembs--Efimov planar second-order obstruction**: the nontrivial first-order flex
`Manifold.paraboloidFlex` of `Manifold.planarSurface` does not extend to any smooth second-order
infinitesimal flex on $\mathbb{R}^2$. -/
theorem not_extendsToSecondOrderFlex_planarSurface_paraboloidFlex :
    ¬ ExtendsToSecondOrderFlex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) planarSurface paraboloidFlex := by
  intro hext
  let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ (q (0 : Fin 2) ^ 2 + q (1 : Fin 2) ^ 2) / 2
  have hh : ContDiff ℝ ∞ h :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)).div_const 2
  have hma := mongeAmpere_eq_zero_of_extendsToSecondOrderFlex_planarNormal hh hext 0
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
  have hfd_h : ∀ q : EuclideanSpace ℝ (Fin 2), HasFDerivAt h
      ((2⁻¹ : ℝ) • ((2 • q 0 ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (2 • q 1 ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) q := fun q ↦ by
    have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := q)
    have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := q)
    have heq : h = fun y : EuclideanSpace ℝ (Fin 2) ↦ (2⁻¹ : ℝ) * (y 0 ^ 2 + y 1 ^ 2) :=
      funext fun _ ↦ by dsimp [h]; ring
    rw [heq]; exact ((hp0.pow 2).fun_add (hp1.pow 2)).const_mul (2⁻¹ : ℝ)
  have hd0 : (fun q ↦ fderiv ℝ h q e₀) = (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) := by
    ext q; rw [(hfd_h q).fderiv]; simp [e₀]
  have hd1 : (fun q ↦ fderiv ℝ h q e₁) = (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := by
    ext q; rw [(hfd_h q).fderiv]; simp [e₁]
  dsimp only at hma
  change fderiv ℝ (fun q ↦ fderiv ℝ h q e₀) 0 e₀ * fderiv ℝ (fun q ↦ fderiv ℝ h q e₁) 0 e₁ -
    fderiv ℝ (fun q ↦ fderiv ℝ h q e₁) 0 e₀ ^ 2 = 0 at hma
  rw [hd0, hd1, (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).fderiv,
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).fderiv] at hma
  simp [e₀, e₁] at hma

/-- Developable cylindrical normal velocity field $(u, v) \mapsto \bigl(0, 0, \frac{1}{2} u^2\bigr)$
on $\mathbb{R}^2$. -/
noncomputable def cylindricalFlex₁ (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![0, 0, p (0 : Fin 2) ^ 2 / 2]

/-- Companion tangential second-order field $(u, v) \mapsto \bigl(-\frac{1}{3} u^3, 0, 0\bigr)$
for `Manifold.cylindricalFlex₁`. -/
noncomputable def cylindricalFlex₂ (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![-(p (0 : Fin 2) ^ 3) / 3, 0, 0]

/-- Definitional unfolding of `Manifold.cylindricalFlex₁`. -/
theorem cylindricalFlex₁_def (p : EuclideanSpace ℝ (Fin 2)) :
    cylindricalFlex₁ p = toLp 2 ![0, 0, p (0 : Fin 2) ^ 2 / 2] := rfl

@[simp, grind =]
theorem cylindricalFlex₁_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    cylindricalFlex₁ p (0 : Fin 3) = 0 := rfl

@[simp, grind =]
theorem cylindricalFlex₁_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    cylindricalFlex₁ p (1 : Fin 3) = 0 := rfl

@[simp, grind =]
theorem cylindricalFlex₁_apply_two (p : EuclideanSpace ℝ (Fin 2)) :
    cylindricalFlex₁ p (2 : Fin 3) = p (0 : Fin 2) ^ 2 / 2 := rfl

/-- Definitional unfolding of `Manifold.cylindricalFlex₂`. -/
theorem cylindricalFlex₂_def (p : EuclideanSpace ℝ (Fin 2)) :
    cylindricalFlex₂ p = toLp 2 ![-(p (0 : Fin 2) ^ 3) / 3, 0, 0] := rfl

@[simp, grind =]
theorem cylindricalFlex₂_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    cylindricalFlex₂ p (0 : Fin 3) = -(p (0 : Fin 2) ^ 3) / 3 := rfl

@[simp, grind =]
theorem cylindricalFlex₂_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    cylindricalFlex₂ p (1 : Fin 3) = 0 := rfl

@[simp, grind =]
theorem cylindricalFlex₂_apply_two (p : EuclideanSpace ℝ (Fin 2)) :
    cylindricalFlex₂ p (2 : Fin 3) = 0 := rfl

/-- `Manifold.cylindricalFlex₁` is a nontrivial first-order flex of `Manifold.planarSurface`. -/
theorem not_isTrivialFirstOrderFlex_planarSurface_cylindricalFlex₁ :
    ¬ IsTrivialFirstOrderFlex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) planarSurface cylindricalFlex₁ := by
  intro htriv
  obtain ⟨A, c, _, hξ⟩ :=
    (isTrivialFirstOrderFlex_iff_exists_skewSymmetric isImmersion_planarSurface).mp htriv
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  have hps_neg : planarSurface (-e₀) = -planarSurface e₀ := by
    ext i; fin_cases i <;> simp [planarSurface_def]
  have hps_zero : planarSurface 0 = 0 := by ext i; fin_cases i <;> simp [planarSurface_def]
  have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w (2 : Fin 3)) (hξ 0)
  have hpos := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w (2 : Fin 3)) (hξ e₀)
  have hneg := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w (2 : Fin 3)) (hξ (-e₀))
  rw [hps_zero, map_zero, zero_add] at h0
  rw [hps_neg, map_neg] at hneg
  simp only [cylindricalFlex₁_def, PiLp.add_apply, PiLp.neg_apply, PiLp.zero_apply,
    show e₀ (0 : Fin 2) = 1 by simp [e₀]] at h0 hpos hneg
  norm_num at h0 hpos hneg; linarith

/-- `(cylindricalFlex₁, cylindricalFlex₂)` is a smooth second-order infinitesimal flex of
`Manifold.planarSurface`, demonstrating that nontrivial planar normal flexes satisfying the
Monge--Ampère condition $h_{uu} h_{vv} - h_{uv}^2 = 0$ can extend to second order. -/
theorem isSecondOrderFlex_planarSurface_cylindricalFlex :
    IsSecondOrderFlex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      planarSurface cylindricalFlex₁ cylindricalFlex₂ := by
  let b₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) 1
  let b₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) 1
  have hc1_eq : cylindricalFlex₁ = fun q : EuclideanSpace ℝ (Fin 2) ↦ (q 0 ^ 2 / 2) • b₂ := by
    ext q i; fin_cases i <;> simp [cylindricalFlex₁_def, b₂]
  have hc2_eq : cylindricalFlex₂ = fun q : EuclideanSpace ℝ (Fin 2) ↦ (-(q 0 ^ 3) / 3) • b₀ := by
    ext q i; fin_cases i <;> simp [cylindricalFlex₂_def, b₀]
  have hc1_cd : ContDiff ℝ ∞ cylindricalFlex₁ :=
    hc1_eq ▸ (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).div_const 2).smul
      contDiff_const
  have hc2_cd : ContDiff ℝ ∞ cylindricalFlex₂ :=
    hc2_eq ▸ (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 3).neg.div_const 3).smul
      contDiff_const
  rw [isSecondOrderFlex_iff_inner_mfderiv_eq_zero isImmersion_planarSurface]
  refine ⟨hc1_cd.contMDiff, hc2_cd.contMDiff, fun q v ↦ ?_⟩
  let w : EuclideanSpace ℝ (Fin 2) := v
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := q)
  have hd1 : HasFDerivAt cylindricalFlex₁
      (((2⁻¹ : ℝ) • (2 • q 0 ^ (2 - 1)) •
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight b₂) q := by
    rw [hc1_eq]
    have hs : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 / 2)
        ((2⁻¹ : ℝ) • (2 • q 0 ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) q := by
      rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 / 2) =
          fun y ↦ (2⁻¹ : ℝ) * y 0 ^ 2 from funext fun _ ↦ by ring]
      exact (hp0.pow 2).const_mul (2⁻¹ : ℝ)
    exact hs.smul_const b₂
  have hd2 : HasFDerivAt cylindricalFlex₂
      (((-3⁻¹ : ℝ) • (3 • q 0 ^ (3 - 1)) •
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight b₀) q := by
    rw [hc2_eq]
    have hs : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(y 0 ^ 3) / 3)
        ((-3⁻¹ : ℝ) • (3 • q 0 ^ (3 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) q := by
      rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(y 0 ^ 3) / 3) =
          fun y ↦ (-3⁻¹ : ℝ) * y 0 ^ 3 from funext fun _ ↦ by ring]
      exact (hp0.pow 3).const_mul (-3⁻¹ : ℝ)
    exact hs.smul_const b₀
  have hps_v : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      planarSurface q v : EuclideanSpace ℝ (Fin 3)) = planarSurface w := by
    rw [mfderiv_eq_fderiv, ← planarSurfaceCLM_eq, planarSurfaceCLM.fderiv]; rfl
  have hc1_v : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      cylindricalFlex₁ q v : EuclideanSpace ℝ (Fin 3)) = (q 0 * w 0) • b₂ := by
    rw [mfderiv_eq_fderiv]; change fderiv ℝ cylindricalFlex₁ q w = (q 0 * w 0) • b₂
    rw [hd1.fderiv]; ext i; fin_cases i <;> simp [b₂]; ring
  have hc2_v : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      cylindricalFlex₂ q v : EuclideanSpace ℝ (Fin 3)) = (-(q 0 ^ 2 * w 0)) • b₀ := by
    rw [mfderiv_eq_fderiv]; change fderiv ℝ cylindricalFlex₂ q w = (-(q 0 ^ 2 * w 0)) • b₀
    rw [hd2.fderiv]; ext i; fin_cases i <;> simp [b₀]; ring
  constructor
  · change @inner ℝ (EuclideanSpace ℝ (Fin 3)) _
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) planarSurface q v)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylindricalFlex₁ q v) =
      0
    rw [hps_v, hc1_v, PiLp.inner_apply, Fin.sum_univ_three]; simp [b₂]
  · change @inner ℝ (EuclideanSpace ℝ (Fin 3)) _
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) planarSurface q v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          cylindricalFlex₂ q v) +
      @inner ℝ (EuclideanSpace ℝ (Fin 3)) _
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          cylindricalFlex₁ q v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          cylindricalFlex₁ q v) = 0
    rw [hps_v, hc2_v, hc1_v, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, show ‖b₂‖ = 1 by simp [b₂], one_pow, mul_one, PiLp.inner_apply, Fin.sum_univ_three]
    simp [b₀]; ring

/-- The nontrivial planar normal flex `Manifold.cylindricalFlex₁` extends to a second-order
infinitesimal flex of `Manifold.planarSurface`. -/
theorem extendsToSecondOrderFlex_planarSurface_cylindricalFlex₁ :
    ExtendsToSecondOrderFlex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) planarSurface cylindricalFlex₁ :=
  isSecondOrderFlex_planarSurface_cylindricalFlex.extendsToSecondOrderFlex

end PlanarBenchmarks

end Manifold
