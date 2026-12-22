module

public import PaperLib.Dynamics.NBody.Conservation
public import PaperLib.Dynamics.NBody.Basic
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Planar $N$-Body Shape Space, Congruence Symmetries, and the Jacobi–Hopf Map

Coordinate-free and complex-analytic geometry of the planar $N$-body shape space (with scale
retained), spatial symmetry fixed-point loci (rotational freeness, involutive rotations,
general-position affine rigidity, and affine reflections), and the planar three-body Jacobi–Hopf
shape projection together with its exact submersion failure at total collision $0$.

## Main declarations

- `Dynamics.OrientedCongruent`, `Dynamics.orientedCongruenceSetoid`, `Dynamics.ShapeSpace`,
  `Dynamics.toShapeSpace`, `Dynamics.orientedCongruent_iff_exists_rotation_sub_barycenter`,
  `Dynamics.orientedCongruent_iff_exists_rotation_of_barycenter_eq`,
  `Dynamics.orientedCongruent_iff_exists_rotation_of_barycenter_eq_zero`: planar oriented
  congruence, the shape-space quotient, and barycentric reduction of oriented congruence.
- `Dynamics.forall_rotation_eq_self_iff`,
  `Dynamics.not_isCollisionFree_of_forall_rotation_add_eq_self`,
  `Dynamics.rotation_trans_self_eq_refl_iff`,
  `Dynamics.angle_eq_pi_of_rotation_sq_eq_refl_of_ne_zero`,
  `Dynamics.affineMap_eq_id_of_fixes_triangle`: freeness of $\mathrm{SO}(2)$ away from total
  collision, classification of involutive planar rotations, and affine rigidity on affinely
  independent planar triangles.
- `Dynamics.affineSubspaceReflection`, `Dynamics.affineSubspaceReflection_involutive`,
  `Dynamics.affineSubspaceReflection_eq_self_iff`: orthogonal reflection across an affine subspace
  $p_0 + K$ and its fixed-point locus.
- `Dynamics.standardHopf`, `Dynamics.standardHopf_eq_iff`,
  `Dynamics.surjective_fderiv_standardHopf_iff`, `Dynamics.jacobiFirst`, `Dynamics.jacobiSecond`,
  `Dynamics.planarThreeBodyHopf`, `Dynamics.jacobiEquiv`,
  `Dynamics.planarThreeBodyHopf_eq_iff_toShapeSpace_eq`,
  `Dynamics.surjective_fderiv_planarThreeBodyHopf_centered_iff`: the standard planar Hopf map,
  three-body Jacobi coordinates, centered Jacobi–Hopf shape projection on
  `Dynamics.centerOfMassSubspace`, and exact submersion theorem characterizing total collision $0$
  as the unique critical point on the center-of-mass subspace.

## References

* Richard Montgomery, *Dropping Bodies*, arXiv:2207.02582 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open scoped InnerProductSpace ComplexConjugate

attribute [local instance] Complex.finrank_real_complex_fact

/-! ### Planar oriented congruence and shape space -/

section OrientedCongruence

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)]

/-- Two labelled planar $N$-body configurations $q_1, q_2 : \mathrm{Fin}\, N \to E$ are oriented
congruent if there exist an oriented rotation angle $\theta \in \mathrm{Real.Angle}$ and a
translation vector $v \in E$ such that $q_2(a) = R_\theta(q_1(a)) + v$ for every body $a$. -/
def OrientedCongruent (o : Orientation ℝ E (Fin 2)) (q₁ q₂ : Fin N → E) : Prop :=
  ∃ (θ : Real.Angle) (v : E), ∀ a, q₂ a = o.rotation θ (q₁ a) + v

lemma orientedCongruent_def (o : Orientation ℝ E (Fin 2)) (q₁ q₂ : Fin N → E) :
    OrientedCongruent o q₁ q₂ =
      ∃ (θ : Real.Angle) (v : E), ∀ a, q₂ a = o.rotation θ (q₁ a) + v := by rfl

@[simp, grind =]
lemma orientedCongruent_iff {o : Orientation ℝ E (Fin 2)} {q₁ q₂ : Fin N → E} :
    OrientedCongruent o q₁ q₂ ↔
      ∃ (θ : Real.Angle) (v : E), ∀ a, q₂ a = o.rotation θ (q₁ a) + v := by rfl

/-- Reflexivity of `Dynamics.OrientedCongruent`. -/
lemma OrientedCongruent.refl (o : Orientation ℝ E (Fin 2)) (q : Fin N → E) :
    OrientedCongruent o q q := ⟨0, 0, fun a ↦ by simp⟩

/-- Symmetry of `Dynamics.OrientedCongruent`. -/
lemma OrientedCongruent.symm {o : Orientation ℝ E (Fin 2)} {q₁ q₂ : Fin N → E}
    (h : OrientedCongruent o q₁ q₂) : OrientedCongruent o q₂ q₁ := by
  rcases h with ⟨θ, v, h⟩
  refine ⟨-θ, -o.rotation (-θ) v, fun a ↦ ?_⟩
  have ha : o.rotation (-θ) (q₂ a) = q₁ a + o.rotation (-θ) v := by
    rw [h a, map_add, o.rotation_rotation, neg_add_cancel, o.rotation_zero,
      LinearIsometryEquiv.coe_refl, id_eq]
  rw [ha, add_neg_cancel_right]

/-- Transitivity of `Dynamics.OrientedCongruent`. -/
lemma OrientedCongruent.trans {o : Orientation ℝ E (Fin 2)} {q₁ q₂ q₃ : Fin N → E}
    (h₁₂ : OrientedCongruent o q₁ q₂) (h₂₃ : OrientedCongruent o q₂ q₃) :
    OrientedCongruent o q₁ q₃ := by
  rcases h₁₂ with ⟨θ₁, v₁, h₁₂⟩
  rcases h₂₃ with ⟨θ₂, v₂, h₂₃⟩
  refine ⟨θ₂ + θ₁, o.rotation θ₂ v₁ + v₂, fun a ↦ ?_⟩
  rw [h₂₃ a, h₁₂ a, map_add, o.rotation_rotation, add_assoc]

end OrientedCongruence

section ShapeSpaceQuotient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)]

/-- Setoid on labelled planar $N$-body configurations identifying configurations related by an
orientation-preserving Euclidean congruence (planar rotation plus translation). -/
def orientedCongruenceSetoid (o : Orientation ℝ E (Fin 2)) (N : ℕ) : Setoid (Fin N → E) where
  r := OrientedCongruent o
  iseqv := ⟨OrientedCongruent.refl o, OrientedCongruent.symm, OrientedCongruent.trans⟩

/-- Montgomery's planar $N$-body shape space (with scale retained): the quotient of labelled planar
configurations $\mathrm{Fin}\, N \to E$ by orientation-preserving Euclidean congruences. -/
@[expose]
def ShapeSpace (o : Orientation ℝ E (Fin 2)) (N : ℕ) : Type _ :=
  Quotient (orientedCongruenceSetoid o N)

end ShapeSpaceQuotient

section ShapeSpaceAPI

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)]

/-- Canonical quotient projection from labelled planar $N$-body configurations to
`Dynamics.ShapeSpace`. -/
def toShapeSpace (o : Orientation ℝ E (Fin 2)) (q : Fin N → E) : ShapeSpace o N :=
  Quotient.mk (orientedCongruenceSetoid o N) q

lemma toShapeSpace_def (o : Orientation ℝ E (Fin 2)) (q : Fin N → E) :
    toShapeSpace o q = Quotient.mk (orientedCongruenceSetoid o N) q := by rfl

@[simp, grind =]
lemma toShapeSpace_eq_iff {o : Orientation ℝ E (Fin 2)} {q₁ q₂ : Fin N → E} :
    toShapeSpace o q₁ = toShapeSpace o q₂ ↔ OrientedCongruent o q₁ q₂ := by exact Quotient.eq

lemma toShapeSpace_surjective (o : Orientation ℝ E (Fin 2)) :
    Function.Surjective (toShapeSpace o (N := N)) := Quotient.mk_surjective

@[simp]
lemma toShapeSpace_add_const (o : Orientation ℝ E (Fin 2)) (q : Fin N → E) (v : E) :
    toShapeSpace o (fun a ↦ q a + v) = toShapeSpace o q :=
  (toShapeSpace_eq_iff.mpr ⟨0, v, fun a ↦ by simp⟩).symm

@[simp]
lemma toShapeSpace_rotation (o : Orientation ℝ E (Fin 2)) (θ : Real.Angle) (q : Fin N → E) :
    toShapeSpace o (fun a ↦ o.rotation θ (q a)) = toShapeSpace o q :=
  (toShapeSpace_eq_iff.mpr ⟨θ, 0, fun a ↦ by simp⟩).symm

/-- **Barycentric reduction of oriented congruence**: for nonzero total mass, two planar $N$-body
configurations are oriented congruent if and only if their barycenter-recentered displacements are
related by a pure planar rotation. -/
theorem orientedCongruent_iff_exists_rotation_sub_barycenter {o : Orientation ℝ E (Fin 2)}
    {m : Fin N → ℝ} (hm : totalMass m ≠ 0) {q₁ q₂ : Fin N → E} :
    OrientedCongruent o q₁ q₂ ↔
      ∃ θ : Real.Angle, ∀ a, q₂ a = o.rotation θ (q₁ a - barycenter m q₁) + barycenter m q₂ := by
  constructor
  · rintro ⟨θ, v, h⟩
    refine ⟨θ, fun a ↦ ?_⟩
    have hb₂ : barycenter m q₂ = o.rotation θ (barycenter m q₁) + v := by
      have hfun : q₂ = fun b ↦ (o.rotation θ).toLinearIsometry (q₁ b) + v := funext h
      rw [hfun, barycenter_add_const hm]
      have hcomp : (fun b ↦ (o.rotation θ).toLinearIsometry (q₁ b)) =
          (o.rotation θ).toLinearIsometry ∘ q₁ := rfl
      rw [hcomp, barycenter_comp_linearIsometry]; rfl
    have hv : v = barycenter m q₂ - o.rotation θ (barycenter m q₁) := eq_sub_of_add_eq' hb₂.symm
    rw [h a, hv, map_sub]; abel
  · rintro ⟨θ, h⟩
    refine ⟨θ, barycenter m q₂ - o.rotation θ (barycenter m q₁), fun a ↦ ?_⟩
    rw [h a, map_sub]; abel

/-- **Equal-barycenter reduction of oriented congruence**: when $q_1$ and $q_2$ share the same
barycenter $c$ for a mass vector of nonzero total mass, $q_1$ and $q_2$ are oriented congruent if
and only if $q_2$ is obtained from $q_1$ by rotating around $c$. -/
theorem orientedCongruent_iff_exists_rotation_of_barycenter_eq {o : Orientation ℝ E (Fin 2)}
    {m : Fin N → ℝ} (hm : totalMass m ≠ 0) {q₁ q₂ : Fin N → E}
    (hb : barycenter m q₁ = barycenter m q₂) :
    OrientedCongruent o q₁ q₂ ↔
      ∃ θ : Real.Angle, ∀ a, q₂ a = o.rotation θ (q₁ a - barycenter m q₁) + barycenter m q₁ := by
  rw [orientedCongruent_iff_exists_rotation_sub_barycenter hm, hb]

/-- **Centered reduction of oriented congruence**: on the center-of-mass subspace
$\mathrm{barycenter}(m, q) = 0$ with nonzero total mass, oriented congruence reduces to the action
of planar rotations $\mathrm{SO}(2)$. -/
theorem orientedCongruent_iff_exists_rotation_of_barycenter_eq_zero
    {o : Orientation ℝ E (Fin 2)} {m : Fin N → ℝ} (hm : totalMass m ≠ 0) {q₁ q₂ : Fin N → E}
    (hb₁ : barycenter m q₁ = 0) (hb₂ : barycenter m q₂ = 0) :
    OrientedCongruent o q₁ q₂ ↔ ∃ θ : Real.Angle, ∀ a, q₂ a = o.rotation θ (q₁ a) := by
  simpa [hb₁, hb₂] using orientedCongruent_iff_exists_rotation_sub_barycenter (o := o) hm
    (q₁ := q₁) (q₂ := q₂)

end ShapeSpaceAPI

/-! ### Rotational freeness, involutive rotations, and general-position rigidity -/

section RotationalRigidity

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)]

/-- **Freeness of $\mathrm{SO}(2)$ away from total collision**: a planar rotation $R_\theta$ fixes
every particle of an $N$-body configuration $q$ if and only if either $q = 0$ (total collision at
the origin) or $\theta = 0$. -/
theorem forall_rotation_eq_self_iff {o : Orientation ℝ E (Fin 2)} {θ : Real.Angle}
    {q : Fin N → E} :
    (∀ a : Fin N, o.rotation θ (q a) = q a) ↔ q = 0 ∨ θ = 0 := by
  constructor
  · intro h
    by_cases hθ : θ = 0
    · exact Or.inr hθ
    · exact Or.inl (funext fun a ↦ ((o.rotation_eq_self_iff (q a) θ).mp (h a)).resolve_right hθ)
  · rintro (rfl | rfl) a <;> simp

/-- **No collision-free fixed points of nontrivial orientation-preserving Euclidean rotations**:
for $N \ge 2$ and $\theta \ne 0$, any configuration fixed by $x \mapsto R_\theta x + v$ has all
particles collapsed to the unique fixed point of $x \mapsto R_\theta x + v$ and is therefore not
collision-free. -/
theorem not_isCollisionFree_of_forall_rotation_add_eq_self (hN : 2 ≤ N)
    {o : Orientation ℝ E (Fin 2)} {θ : Real.Angle} (hθ : θ ≠ 0) {v : E} {q : Fin N → E}
    (hq : ∀ a : Fin N, o.rotation θ (q a) + v = q a) :
    ¬ IsCollisionFree q := by
  intro hcf
  let a₀ : Fin N := ⟨0, by omega⟩
  let a₁ : Fin N := ⟨1, by omega⟩
  have hdiff : o.rotation θ (q a₀ - q a₁) = q a₀ - q a₁ := by
    rw [map_sub]
    calc o.rotation θ (q a₀) - o.rotation θ (q a₁)
        = (o.rotation θ (q a₀) + v) - (o.rotation θ (q a₁) + v) := by abel
      _ = q a₀ - q a₁ := by rw [hq a₀, hq a₁]
  have hsub0 : q a₀ - q a₁ = 0 :=
    ((o.rotation_eq_self_iff (q a₀ - q a₁) θ).mp hdiff).resolve_right hθ
  exact hcf.sub_ne_zero (by simp [a₀, a₁, Fin.ext_iff]) hsub0

private lemma rotation_eq_refl_iff {o : Orientation ℝ E (Fin 2)} {θ : Real.Angle} :
    o.rotation θ = LinearIsometryEquiv.refl ℝ E ↔ θ = 0 := by
  constructor
  · intro h
    have : Nontrivial E :=
      Module.nontrivial_of_finrank_eq_succ (Fact.out : Module.finrank ℝ E = 2)
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    exact (o.rotation_eq_self_iff_angle_eq_zero hx θ).mp (DFunLike.congr_fun h x)
  · rintro rfl; exact o.rotation_zero

/-- **Classification of involutive planar rotations**: a planar rotation $R_\theta$ satisfies
$R_\theta^2 = \mathrm{id}_E$ if and only if $\theta = 0$ or $\theta = \pi$. -/
theorem rotation_trans_self_eq_refl_iff {o : Orientation ℝ E (Fin 2)} {θ : Real.Angle} :
    (o.rotation θ).trans (o.rotation θ) = LinearIsometryEquiv.refl ℝ E ↔
      θ = 0 ∨ θ = (Real.pi : Real.Angle) := by
  rw [o.rotation_trans, rotation_eq_refl_iff, ← two_nsmul, Real.Angle.two_nsmul_eq_zero_iff]

/-- **Central-inversion characterization of nontrivial involutive rotations**: any nontrivial
planar rotation $R_\theta$ ($\theta \ne 0$) satisfying $R_\theta^2 = \mathrm{id}_E$ has angle
$\theta = \pi$ and acts as central inversion $x \mapsto -x$. -/
theorem angle_eq_pi_of_rotation_sq_eq_refl_of_ne_zero {o : Orientation ℝ E (Fin 2)}
    {θ : Real.Angle} (hsq : (o.rotation θ).trans (o.rotation θ) = LinearIsometryEquiv.refl ℝ E)
    (hθ : θ ≠ 0) : θ = (Real.pi : Real.Angle) ∧ ∀ x : E, o.rotation θ x = -x := by
  have hπ : θ = (Real.pi : Real.Angle) := (rotation_trans_self_eq_refl_iff.mp hsq).resolve_left hθ
  exact ⟨hπ, fun x ↦ by rw [hπ, o.rotation_pi_apply]⟩

end RotationalRigidity

section AffineTriangleRigidity

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Fact (Module.finrank ℝ E = 2)]

/-- **General-position affine rigidity in the plane**: any real affine endomorphism of a
two-dimensional real vector space $E$ fixing all three vertices of an affinely independent
triangle $q_0 : \mathrm{Fin}\, 3 \to E$ is the identity affine map. -/
theorem affineMap_eq_id_of_fixes_triangle {q₀ : Fin 3 → E} (hq₀ : AffineIndependent ℝ q₀)
    {Φ : E →ᵃ[ℝ] E} (hΦ : ∀ a : Fin 3, Φ (q₀ a) = q₀ a) :
    Φ = AffineMap.id ℝ E := by
  have hfin : FiniteDimensional ℝ E :=
    .of_finrank_pos (by rw [Fact.out (p := Module.finrank ℝ E = 2)]; positivity)
  have htop : vectorSpan ℝ (Set.range q₀) = ⊤ :=
    hq₀.vectorSpan_eq_top_of_card_eq_finrank_add_one
      (by rw [Fintype.card_fin, Fact.out (p := Module.finrank ℝ E = 2)])
  have hlin_mem : ∀ v ∈ vectorSpan ℝ (Set.range q₀), Φ.linear v = v := by
    rw [vectorSpan_def]
    intro v hv
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy])
      (fun c x _ hx ↦ by rw [map_smul, hx]) hv
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    have hvsub := Φ.linear_apply_vsub (q₀ a) (q₀ b)
    rw [hΦ a, hΦ b] at hvsub
    dsimp only
    exact hvsub
  ext x
  have hx : x = (x -ᵥ q₀ 0) +ᵥ q₀ 0 := (vsub_vadd x (q₀ 0)).symm
  calc Φ x
      = Φ ((x -ᵥ q₀ 0) +ᵥ q₀ 0) := by rw [← hx]
    _ = Φ.linear (x -ᵥ q₀ 0) +ᵥ Φ (q₀ 0) := Φ.map_vadd (q₀ 0) (x -ᵥ q₀ 0)
    _ = (x -ᵥ q₀ 0) +ᵥ q₀ 0 := by
        rw [hlin_mem (x -ᵥ q₀ 0) (by rw [htop]; trivial), hΦ 0]
    _ = x := hx.symm

end AffineTriangleRigidity

/-! ### Affine subspace reflections and collinear syzygies -/

section AffineReflection

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Orthogonal reflection of a real inner-product space $F$ across the affine subspace $p_0 + K$
directed by an orthocomplemented submodule $K \le F$. -/
noncomputable def affineSubspaceReflection (K : Submodule ℝ F) [K.HasOrthogonalProjection]
    (p₀ x : F) : F :=
  K.reflection (x - p₀) + p₀

lemma affineSubspaceReflection_def (K : Submodule ℝ F) [K.HasOrthogonalProjection] (p₀ x : F) :
    affineSubspaceReflection K p₀ x = K.reflection (x - p₀) + p₀ := by rfl

@[simp, grind =]
lemma affineSubspaceReflection_zero (K : Submodule ℝ F) [K.HasOrthogonalProjection] (x : F) :
    affineSubspaceReflection K 0 x = K.reflection x := by simp [affineSubspaceReflection_def]

@[simp, grind =]
lemma affineSubspaceReflection_self (K : Submodule ℝ F) [K.HasOrthogonalProjection] (p₀ : F) :
    affineSubspaceReflection K p₀ p₀ = p₀ := by simp [affineSubspaceReflection_def]

/-- Orthogonal reflection across an affine subspace $p_0 + K$ is involutive. -/
theorem affineSubspaceReflection_involutive (K : Submodule ℝ F) [K.HasOrthogonalProjection]
    (p₀ : F) : Function.Involutive (affineSubspaceReflection K p₀) :=
  fun x ↦ by simp [affineSubspaceReflection_def]

@[simp, grind =]
lemma affineSubspaceReflection_apply_self (K : Submodule ℝ F) [K.HasOrthogonalProjection]
    (p₀ x : F) : affineSubspaceReflection K p₀ (affineSubspaceReflection K p₀ x) = x :=
  affineSubspaceReflection_involutive K p₀ x

/-- **Fixed-point locus of an affine reflection**: a point $x \in F$ is fixed by reflection across
$p_0 + K$ if and only if $x - p_0 \in K$ (i.e., when $\dim K = 1$, $x$ lies on the reflection
line $p_0 + K$). -/
@[simp]
theorem affineSubspaceReflection_eq_self_iff {K : Submodule ℝ F} [K.HasOrthogonalProjection]
    {p₀ x : F} :
    affineSubspaceReflection K p₀ x = x ↔ x - p₀ ∈ K := by
  rw [affineSubspaceReflection_def, eq_sub_iff_add_eq.symm, K.reflection_eq_self_iff]

/-- Orthogonal reflection across $p_0 + K$ preserves pairwise Euclidean distances. -/
@[simp, grind =]
lemma norm_affineSubspaceReflection_sub (K : Submodule ℝ F) [K.HasOrthogonalProjection]
    (p₀ x y : F) :
    ‖affineSubspaceReflection K p₀ x - affineSubspaceReflection K p₀ y‖ = ‖x - y‖ := by
  have hsub : affineSubspaceReflection K p₀ x - affineSubspaceReflection K p₀ y =
      K.reflection (x - y) := by
    rw [affineSubspaceReflection_def, affineSubspaceReflection_def, add_sub_add_right_eq_sub,
      ← map_sub, sub_sub_sub_cancel_right]
  rw [hsub, LinearIsometryEquiv.norm_map]

end AffineReflection

/-! ### Planar three-body Jacobi–Hopf projection and submersion failure at total collision -/

section StandardHopf

/-- The standard planar Hopf map $\mathbb{C} \times \mathbb{C} \to \mathbb{R} \times \mathbb{C}$,
sending $(z_1, z_2) \mapsto (\|z_1\|^2 - \|z_2\|^2,\, 2 \overline{z_1} z_2)$. -/
noncomputable def standardHopf (z : ℂ × ℂ) : ℝ × ℂ :=
  (‖z.1‖ ^ 2 - ‖z.2‖ ^ 2, 2 * starRingEnd ℂ z.1 * z.2)

lemma standardHopf_def (z : ℂ × ℂ) :
    standardHopf z = (‖z.1‖ ^ 2 - ‖z.2‖ ^ 2, 2 * starRingEnd ℂ z.1 * z.2) := by rfl

@[simp, grind =]
lemma standardHopf_zero : standardHopf 0 = 0 := by simp [standardHopf_def]

lemma standardHopf_fst (z : ℂ × ℂ) : (standardHopf z).1 = ‖z.1‖ ^ 2 - ‖z.2‖ ^ 2 := by rfl

lemma standardHopf_snd (z : ℂ × ℂ) : (standardHopf z).2 = 2 * starRingEnd ℂ z.1 * z.2 := by rfl

private lemma sq_fst_add_norm_sq_snd_standardHopf (z : ℂ × ℂ) :
    (standardHopf z).1 ^ 2 + ‖(standardHopf z).2‖ ^ 2 = (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ^ 2 := by
  rw [standardHopf_fst, standardHopf_snd, norm_mul, norm_mul, Complex.norm_two, Complex.norm_conj]
  ring

private lemma conj_toCircle_mul_self (θ : Real.Angle) :
    starRingEnd ℂ (θ.toCircle : ℂ) * (θ.toCircle : ℂ) = 1 := by
  rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]

private lemma toCircle_mul_conj_self (θ : Real.Angle) :
    (θ.toCircle : ℂ) * starRingEnd ℂ (θ.toCircle : ℂ) = 1 := by
  rw [mul_comm, conj_toCircle_mul_self]

/-- **Fiber characterization of the standard planar Hopf map**: two pairs
$z, w \in \mathbb{C} \times \mathbb{C}$ have the same image under `Dynamics.standardHopf` if and
only if they lie in the same diagonal $\mathrm{SO}(2)$ orbit under
`Complex.orientation.rotation`. -/
theorem standardHopf_eq_iff {z w : ℂ × ℂ} :
    standardHopf z = standardHopf w ↔
      ∃ θ : Real.Angle,
        w.1 = Complex.orientation.rotation θ z.1 ∧ w.2 = Complex.orientation.rotation θ z.2 := by
  constructor
  · intro h
    have hfst : ‖z.1‖ ^ 2 - ‖z.2‖ ^ 2 = ‖w.1‖ ^ 2 - ‖w.2‖ ^ 2 := congr_arg Prod.fst h
    have hsnd : 2 * starRingEnd ℂ z.1 * z.2 = 2 * starRingEnd ℂ w.1 * w.2 := congr_arg Prod.snd h
    have hsum_sq : (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ^ 2 = (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) ^ 2 := by
      rw [← sq_fst_add_norm_sq_snd_standardHopf, ← sq_fst_add_norm_sq_snd_standardHopf, h]
    have hsum : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 := by
      nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖, sq_nonneg ‖w.1‖, sq_nonneg ‖w.2‖]
    have hnorm₁ : ‖z.1‖ = ‖w.1‖ := by
      nlinarith [show ‖z.1‖ ^ 2 = ‖w.1‖ ^ 2 by linarith, norm_nonneg z.1, norm_nonneg w.1]
    have hnorm₂ : ‖z.2‖ = ‖w.2‖ := by
      nlinarith [show ‖z.2‖ ^ 2 = ‖w.2‖ ^ 2 by linarith, norm_nonneg z.2, norm_nonneg w.2]
    by_cases hz₁ : z.1 = 0
    · have hw₁ : w.1 = 0 := norm_eq_zero.mp (by simpa [hz₁] using hnorm₁.symm)
      refine ⟨Complex.orientation.oangle z.2 w.2, by simp [hz₁, hw₁], ?_⟩
      exact ((Complex.orientation.rotation_oangle_eq_iff_norm_eq z.2 w.2).mpr hnorm₂).symm
    · set θ : Real.Angle := Complex.orientation.oangle z.1 w.1
      have hw₁_rot : Complex.orientation.rotation θ z.1 = w.1 :=
        (Complex.orientation.rotation_oangle_eq_iff_norm_eq z.1 w.1).mpr hnorm₁
      refine ⟨θ, hw₁_rot.symm, ?_⟩
      have hw₁ : w.1 = (θ.toCircle : ℂ) * z.1 := by
        simpa [Complex.rotation] using hw₁_rot.symm
      have h2z₁ : 2 * starRingEnd ℂ z.1 ≠ 0 :=
        mul_ne_zero two_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hz₁)
      have hz₂_eq : z.2 = starRingEnd ℂ (θ.toCircle : ℂ) * w.2 := by
        apply mul_left_cancel₀ h2z₁
        calc (2 * starRingEnd ℂ z.1) * z.2
            = 2 * starRingEnd ℂ w.1 * w.2 := hsnd
          _ = 2 * starRingEnd ℂ ((θ.toCircle : ℂ) * z.1) * w.2 := by rw [hw₁]
          _ = (2 * starRingEnd ℂ z.1) * (starRingEnd ℂ (θ.toCircle : ℂ) * w.2) := by
                rw [map_mul]; ring
      rw [Complex.rotation, hz₂_eq, ← mul_assoc, toCircle_mul_conj_self, one_mul]
  · rintro ⟨θ, hw₁, hw₂⟩
    rw [Complex.rotation] at hw₁ hw₂
    apply Prod.ext
    · simp only [standardHopf_fst, hw₁, hw₂, norm_mul, Circle.norm_coe, one_mul]
    · simp only [standardHopf_snd, hw₁, hw₂, map_mul]
      calc 2 * starRingEnd ℂ z.1 * z.2
          = 2 * (starRingEnd ℂ (θ.toCircle : ℂ) * (θ.toCircle : ℂ)) *
              starRingEnd ℂ z.1 * z.2 := by rw [conj_toCircle_mul_self, mul_one]
        _ = 2 * (starRingEnd ℂ (θ.toCircle : ℂ) * starRingEnd ℂ z.1) *
              ((θ.toCircle : ℂ) * z.2) := by ring

private noncomputable def standardHopfFDerivCLM (z : ℂ × ℂ) : (ℂ × ℂ) →L[ℝ] ℝ × ℂ :=
  (2 • (innerSL ℝ z.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ) -
      2 • (innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).prod
    ((2 : ℝ) •
      (starRingEnd ℂ z.1 • ContinuousLinearMap.snd ℝ ℂ ℂ +
        z.2 • Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)))

private lemma hasFDerivAt_standardHopf (z : ℂ × ℂ) :
    HasFDerivAt standardHopf (standardHopfFDerivCLM z) z := by
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℂ ℂ) z := hasFDerivAt_fst
  have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℂ ℂ) z := hasFDerivAt_snd
  have h₁ : HasFDerivAt (fun w : ℂ × ℂ ↦ ‖w.1‖ ^ 2 - ‖w.2‖ ^ 2)
      (2 • (innerSL ℝ z.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ) -
        2 • (innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) z :=
    hfst.norm_sq.sub hsnd.norm_sq
  have hconj : HasFDerivAt (fun w : ℂ × ℂ ↦ starRingEnd ℂ w.1)
      (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) z :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hfst
  have hmul := hconj.mul hsnd
  have h₂ : HasFDerivAt (fun w : ℂ × ℂ ↦ 2 * starRingEnd ℂ w.1 * w.2)
      ((2 : ℝ) •
        (starRingEnd ℂ z.1 • ContinuousLinearMap.snd ℝ ℂ ℂ +
          z.2 • Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))) z :=
    (hmul.const_smul (2 : ℝ)).congr_of_eventuallyEq
      (.of_forall fun w ↦ by simp [Complex.real_smul, mul_assoc])
  exact h₁.prodMk h₂

private lemma fderiv_standardHopf_apply (z u : ℂ × ℂ) :
    fderiv ℝ standardHopf z u =
      (2 * (⟪z.1, u.1⟫_ℝ - ⟪z.2, u.2⟫_ℝ),
        2 * (starRingEnd ℂ u.1 * z.2 + starRingEnd ℂ z.1 * u.2)) := by
  rw [(hasFDerivAt_standardHopf z).fderiv]
  ext <;> simp [standardHopfFDerivCLM, Complex.real_smul] <;> ring

/-- **Exact submersion theorem for the standard planar Hopf map**: the real Fréchet derivative of
`Dynamics.standardHopf` at $z \in \mathbb{C} \times \mathbb{C}$ is surjective if and only if
$z \ne 0$. -/
theorem surjective_fderiv_standardHopf_iff (z : ℂ × ℂ) :
    Function.Surjective (fderiv ℝ standardHopf z) ↔ z ≠ 0 := by
  constructor
  · intro hsurj hz
    subst hz
    obtain ⟨u, hu⟩ := hsurj (1, 0)
    rw [fderiv_standardHopf_apply] at hu
    have h01 : (0 : ℝ) = 1 := by simpa using congr_arg Prod.fst hu
    norm_num at h01
  · intro hz ⟨r, w⟩
    have hpos : 0 < ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
      by_contra hle
      push Not at hle
      have hz1 : ‖z.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]
      have hz2 : ‖z.2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]
      exact hz (Prod.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp hz1))
        (norm_eq_zero.mp (sq_eq_zero_iff.mp hz2)))
    have hdenom : 2 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ≠ 0 := mul_ne_zero two_ne_zero hpos.ne'
    by_cases hz₁ : z.1 ≠ 0
    · set w₀ : ℂ := w / (2 * starRingEnd ℂ z.1)
      set t : ℝ := (r + 2 * ⟪z.2, w₀⟫_ℝ) / (2 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2))
      refine ⟨(t • z.1, w₀ - t • z.2), ?_⟩
      rw [fderiv_standardHopf_apply]
      apply Prod.ext
      · simp only [real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq]
        have ht : 2 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) * t = r + 2 * ⟪z.2, w₀⟫_ℝ :=
          mul_div_cancel₀ _ hdenom
        linarith
      · have h2z₁ : 2 * starRingEnd ℂ z.1 ≠ 0 :=
          mul_ne_zero two_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hz₁)
        simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
        calc 2 * (↑t * starRingEnd ℂ z.1 * z.2 + starRingEnd ℂ z.1 * (w₀ - ↑t * z.2))
            = (2 * starRingEnd ℂ z.1) * w₀ := by ring
          _ = w := mul_div_cancel₀ w h2z₁
    · push Not at hz₁
      have hz₂ : z.2 ≠ 0 := fun hz₂ ↦ hz (Prod.ext hz₁ hz₂)
      set w₀ : ℂ := starRingEnd ℂ (w / (2 * z.2))
      set t : ℝ := (r - 2 * ⟪z.1, w₀⟫_ℝ) / (2 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2))
      refine ⟨(w₀ + t • z.1, -(t • z.2)), ?_⟩
      rw [fderiv_standardHopf_apply]
      apply Prod.ext
      · simp only [inner_add_right, inner_neg_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq]
        have ht : 2 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) * t = r - 2 * ⟪z.1, w₀⟫_ℝ :=
          mul_div_cancel₀ _ hdenom
        linarith
      · have h2z₂ : 2 * z.2 ≠ 0 := mul_ne_zero two_ne_zero hz₂
        have hw₀ : starRingEnd ℂ w₀ = w / (2 * z.2) := Complex.conj_conj (w / (2 * z.2))
        simp only [Complex.real_smul, map_add, map_mul, Complex.conj_ofReal, hw₀]
        calc 2 * ((w / (2 * z.2) + ↑t * starRingEnd ℂ z.1) * z.2 +
                starRingEnd ℂ z.1 * -(↑t * z.2))
            = (w / (2 * z.2)) * (2 * z.2) := by ring
          _ = w := div_mul_cancel₀ w h2z₂

end StandardHopf

section ThreeBodyJacobiHopf

/-- First planar three-body Jacobi coordinate $\zeta_1(q) = q_1 - q_0 \in \mathbb{C}$. -/
def jacobiFirst (q : Fin 3 → ℂ) : ℂ :=
  q 1 - q 0

lemma jacobiFirst_def (q : Fin 3 → ℂ) : jacobiFirst q = q 1 - q 0 := by rfl

@[simp, grind =]
lemma jacobiFirst_zero : jacobiFirst 0 = 0 := by simp [jacobiFirst_def]

/-- Second planar three-body Jacobi coordinate
$\zeta_2(m, q) = q_2 - \frac{m_0}{m_0 + m_1} q_0 - \frac{m_1}{m_0 + m_1} q_1 \in \mathbb{C}$,
measuring the displacement of body $2$ from the binary center of mass of bodies $0$ and $1$. -/
noncomputable def jacobiSecond (m : Fin 3 → ℝ) (q : Fin 3 → ℂ) : ℂ :=
  q 2 - ((m 0 / (m 0 + m 1) : ℝ) • q 0 + (m 1 / (m 0 + m 1) : ℝ) • q 1)

lemma jacobiSecond_def (m : Fin 3 → ℝ) (q : Fin 3 → ℂ) :
    jacobiSecond m q =
      q 2 - ((m 0 / (m 0 + m 1) : ℝ) • q 0 + (m 1 / (m 0 + m 1) : ℝ) • q 1) := by rfl

@[simp, grind =]
lemma jacobiSecond_zero (m : Fin 3 → ℝ) : jacobiSecond m 0 = 0 := by simp [jacobiSecond_def]

/-- Planar three-body Jacobi–Hopf shape projection
$\Pi_m(q) = \mathrm{standardHopf}(\zeta_1(q), \zeta_2(m, q)) \in \mathbb{R} \times \mathbb{C}$. -/
noncomputable def planarThreeBodyHopf (m : Fin 3 → ℝ) (q : Fin 3 → ℂ) : ℝ × ℂ :=
  standardHopf (jacobiFirst q, jacobiSecond m q)

lemma planarThreeBodyHopf_def (m : Fin 3 → ℝ) (q : Fin 3 → ℂ) :
    planarThreeBodyHopf m q = standardHopf (jacobiFirst q, jacobiSecond m q) := by rfl

@[simp, grind =]
lemma planarThreeBodyHopf_zero (m : Fin 3 → ℝ) : planarThreeBodyHopf m 0 = 0 := by
  simp [planarThreeBodyHopf_def, standardHopf_def]

private noncomputable def jacobiAmbientCLM (m : Fin 3 → ℝ) : (Fin 3 → ℂ) →L[ℝ] ℂ × ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 1 -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 0).prod
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 2 -
      ((m 0 / (m 0 + m 1)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 0 +
        (m 1 / (m 0 + m 1)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 1))

private noncomputable def jacobiInvAmbientCLM (m : Fin 3 → ℝ) : (ℂ × ℂ) →L[ℝ] Fin 3 → ℂ :=
  ContinuousLinearMap.pi
    ![-((m 1 / (m 0 + m 1)) • ContinuousLinearMap.fst ℝ ℂ ℂ) -
        (m 2 / (m 0 + m 1 + m 2)) • ContinuousLinearMap.snd ℝ ℂ ℂ,
      (m 0 / (m 0 + m 1)) • ContinuousLinearMap.fst ℝ ℂ ℂ -
        (m 2 / (m 0 + m 1 + m 2)) • ContinuousLinearMap.snd ℝ ℂ ℂ,
      ((m 0 + m 1) / (m 0 + m 1 + m 2)) • ContinuousLinearMap.snd ℝ ℂ ℂ]

private lemma jacobiInvAmbientCLM_apply_zero (m : Fin 3 → ℝ) (z : ℂ × ℂ) :
    jacobiInvAmbientCLM m z 0 =
      -((m 1 / (m 0 + m 1) : ℝ) • z.1) - (m 2 / (m 0 + m 1 + m 2) : ℝ) • z.2 := by rfl

private lemma jacobiInvAmbientCLM_apply_one (m : Fin 3 → ℝ) (z : ℂ × ℂ) :
    jacobiInvAmbientCLM m z 1 =
      (m 0 / (m 0 + m 1) : ℝ) • z.1 - (m 2 / (m 0 + m 1 + m 2) : ℝ) • z.2 := by rfl

private lemma jacobiInvAmbientCLM_apply_two (m : Fin 3 → ℝ) (z : ℂ × ℂ) :
    jacobiInvAmbientCLM m z 2 =
      ((m 0 + m 1) / (m 0 + m 1 + m 2) : ℝ) • z.2 := by rfl

private lemma jacobiInvAmbientCLM_mem (m : Fin 3 → ℝ) (hm : ∀ a : Fin 3, 0 < m a)
    (z : ℂ × ℂ) : jacobiInvAmbientCLM m z ∈ centerOfMassSubspace m ℂ := by
  have h12 : (m 0 + m 1 : ℂ) ≠ 0 := by exact_mod_cast (add_pos (hm 0) (hm 1)).ne'
  have hM : (m 0 + m 1 + m 2 : ℂ) ≠ 0 := by
    exact_mod_cast (add_pos (add_pos (hm 0) (hm 1)) (hm 2)).ne'
  rw [mem_centerOfMassSubspace_iff, Fin.sum_univ_three, jacobiInvAmbientCLM_apply_zero,
    jacobiInvAmbientCLM_apply_one, jacobiInvAmbientCLM_apply_two]
  simp only [Complex.real_smul]; push_cast; field_simp [h12, hM]; ring

/-- **Jacobi continuous linear equivalence**: for strictly positive three-body masses, the pair of
Jacobi coordinates $(\zeta_1, \zeta_2)$ defines a real continuous linear isomorphism between the
center-of-mass subspace `Dynamics.centerOfMassSubspace m ℂ` and $\mathbb{C} \times \mathbb{C}$. -/
noncomputable def jacobiEquiv (m : Fin 3 → ℝ) (hm : ∀ a : Fin 3, 0 < m a) :
    centerOfMassSubspace m ℂ ≃L[ℝ] ℂ × ℂ :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    ((jacobiAmbientCLM m).comp (centerOfMassSubspace m ℂ).subtypeL)
    ((jacobiInvAmbientCLM m).codRestrict (centerOfMassSubspace m ℂ)
      (jacobiInvAmbientCLM_mem m hm))
    (ContinuousLinearMap.ext fun ⟨z₁, z₂⟩ ↦ by
      have h12 : (m 0 + m 1 : ℂ) ≠ 0 := by exact_mod_cast (add_pos (hm 0) (hm 1)).ne'
      have hM : (m 0 + m 1 + m 2 : ℂ) ≠ 0 := by
        exact_mod_cast (add_pos (add_pos (hm 0) (hm 1)) (hm 2)).ne'
      change (jacobiFirst (jacobiInvAmbientCLM m (z₁, z₂)),
          jacobiSecond m (jacobiInvAmbientCLM m (z₁, z₂))) = (z₁, z₂)
      apply Prod.ext
      · rw [jacobiFirst_def, jacobiInvAmbientCLM_apply_one, jacobiInvAmbientCLM_apply_zero]
        simp only [Complex.real_smul]; push_cast; field_simp [h12, hM]; ring
      · rw [jacobiSecond_def, jacobiInvAmbientCLM_apply_zero, jacobiInvAmbientCLM_apply_one,
          jacobiInvAmbientCLM_apply_two]
        simp only [Complex.real_smul]; push_cast; field_simp [h12, hM]; ring)
    (ContinuousLinearMap.ext fun ⟨q, hq⟩ ↦ by
      have h12 : (m 0 + m 1 : ℂ) ≠ 0 := by exact_mod_cast (add_pos (hm 0) (hm 1)).ne'
      have hM : (m 0 + m 1 + m 2 : ℂ) ≠ 0 := by
        exact_mod_cast (add_pos (add_pos (hm 0) (hm 1)) (hm 2)).ne'
      have hsum : (m 0 : ℂ) * q 0 + (m 1 : ℂ) * q 1 + (m 2 : ℂ) * q 2 = 0 := by
        simpa [Fin.sum_univ_three, Complex.real_smul] using mem_centerOfMassSubspace_iff.mp hq
      have heq : ∀ a : Fin 3, jacobiInvAmbientCLM m (jacobiFirst q, jacobiSecond m q) a = q a
        | 0 => by
          rw [jacobiInvAmbientCLM_apply_zero, jacobiFirst_def, jacobiSecond_def]
          simp only [Complex.real_smul]; push_cast; field_simp [h12, hM]
          linear_combination -(m 0 + m 1 : ℂ) * hsum
        | 1 => by
          rw [jacobiInvAmbientCLM_apply_one, jacobiFirst_def, jacobiSecond_def]
          simp only [Complex.real_smul]; push_cast; field_simp [h12, hM]
          linear_combination -(m 0 + m 1 : ℂ) * hsum
        | 2 => by
          rw [jacobiInvAmbientCLM_apply_two, jacobiFirst_def, jacobiSecond_def]
          simp only [Complex.real_smul]; push_cast; field_simp [h12, hM]
          linear_combination -hsum
      exact Subtype.ext (funext heq))

@[simp, grind =]
lemma jacobiEquiv_apply (m : Fin 3 → ℝ) (hm : ∀ a : Fin 3, 0 < m a)
    (q : centerOfMassSubspace m ℂ) :
    jacobiEquiv m hm q = (jacobiFirst q.val, jacobiSecond m q.val) := by rfl

@[simp, grind =]
lemma jacobiEquiv_symm_apply_zero (m : Fin 3 → ℝ) (hm : ∀ a : Fin 3, 0 < m a) (z : ℂ × ℂ) :
    ((jacobiEquiv m hm).symm z).val 0 =
      -((m 1 / (m 0 + m 1) : ℝ) • z.1) - (m 2 / (m 0 + m 1 + m 2) : ℝ) • z.2 := by rfl

@[simp, grind =]
lemma jacobiEquiv_symm_apply_one (m : Fin 3 → ℝ) (hm : ∀ a : Fin 3, 0 < m a) (z : ℂ × ℂ) :
    ((jacobiEquiv m hm).symm z).val 1 =
      (m 0 / (m 0 + m 1) : ℝ) • z.1 - (m 2 / (m 0 + m 1 + m 2) : ℝ) • z.2 := by rfl

@[simp, grind =]
lemma jacobiEquiv_symm_apply_two (m : Fin 3 → ℝ) (hm : ∀ a : Fin 3, 0 < m a) (z : ℂ × ℂ) :
    ((jacobiEquiv m hm).symm z).val 2 =
      ((m 0 + m 1) / (m 0 + m 1 + m 2) : ℝ) • z.2 := by rfl

lemma planarThreeBodyHopf_coe_centered {m : Fin 3 → ℝ} (hm : ∀ a : Fin 3, 0 < m a)
    (q : centerOfMassSubspace m ℂ) :
    planarThreeBodyHopf m q.val = standardHopf (jacobiEquiv m hm q) := by rfl

/-- **Jacobi–Hopf shape-space identification**: on the center-of-mass subspace
`Dynamics.centerOfMassSubspace m ℂ` for strictly positive masses, two three-body configurations
have the same Jacobi–Hopf image in $\mathbb{R} \times \mathbb{C}$ if and only if they represent the
same oriented congruence class in `Dynamics.ShapeSpace Complex.orientation 3`. -/
theorem planarThreeBodyHopf_eq_iff_toShapeSpace_eq {m : Fin 3 → ℝ} (hm : ∀ a : Fin 3, 0 < m a)
    {q₁ q₂ : Fin 3 → ℂ} (hq₁ : q₁ ∈ centerOfMassSubspace m ℂ)
    (hq₂ : q₂ ∈ centerOfMassSubspace m ℂ) :
    planarThreeBodyHopf m q₁ = planarThreeBodyHopf m q₂ ↔
      toShapeSpace Complex.orientation q₁ = toShapeSpace Complex.orientation q₂ := by
  have hM : totalMass m ≠ 0 := totalMass_ne_zero (by decide) hm
  have hb₁ : barycenter m q₁ = 0 :=
    (mem_centerOfMassSubspace_iff_barycenter_eq_zero hM).mp hq₁
  have hb₂ : barycenter m q₂ = 0 :=
    (mem_centerOfMassSubspace_iff_barycenter_eq_zero hM).mp hq₂
  rw [planarThreeBodyHopf_def, planarThreeBodyHopf_def, standardHopf_eq_iff, toShapeSpace_eq_iff,
    orientedCongruent_iff_exists_rotation_of_barycenter_eq_zero hM hb₁ hb₂]
  refine exists_congr fun θ ↦ ?_
  have hrot_mem : (fun a ↦ Complex.orientation.rotation θ (q₁ a)) ∈ centerOfMassSubspace m ℂ := by
    rw [mem_centerOfMassSubspace_iff]
    have hsum : (∑ a, m a • Complex.orientation.rotation θ (q₁ a)) =
        Complex.orientation.rotation θ (∑ a, m a • q₁ a) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun a _ ↦
        (map_smul (Complex.orientation.rotation θ) (m a) (q₁ a)).symm
    rw [hsum, mem_centerOfMassSubspace_iff.mp hq₁, map_zero]
  have hj₁ : jacobiFirst (fun a ↦ Complex.orientation.rotation θ (q₁ a)) =
      Complex.orientation.rotation θ (jacobiFirst q₁) := by simp only [jacobiFirst_def, map_sub]
  have hj₂ : jacobiSecond m (fun a ↦ Complex.orientation.rotation θ (q₁ a)) =
      Complex.orientation.rotation θ (jacobiSecond m q₁) := by
    simp only [jacobiSecond_def, map_sub, map_add, map_smul]
  rw [← hj₁, ← hj₂]
  let x₂ : centerOfMassSubspace m ℂ := ⟨q₂, hq₂⟩
  let x₁ : centerOfMassSubspace m ℂ := ⟨fun a ↦ Complex.orientation.rotation θ (q₁ a), hrot_mem⟩
  change (jacobiEquiv m hm x₂).1 = (jacobiEquiv m hm x₁).1 ∧
      (jacobiEquiv m hm x₂).2 = (jacobiEquiv m hm x₁).2 ↔ ∀ a, q₂ a = x₁.val a
  rw [← Prod.ext_iff, (jacobiEquiv m hm).injective.eq_iff, Subtype.ext_iff, funext_iff]

/-- **Montgomery's submersion theorem (the hole in shape space)**: for strictly positive three-body
masses, the restriction of the planar three-body Jacobi–Hopf projection
`Dynamics.planarThreeBodyHopf m` to the center-of-mass subspace `Dynamics.centerOfMassSubspace m ℂ`
has surjective real Fréchet derivative at $q$ if and only if $q \ne 0$ (i.e., it is a smooth
submersion everywhere except at total collision $0$). -/
theorem surjective_fderiv_planarThreeBodyHopf_centered_iff {m : Fin 3 → ℝ}
    (hm : ∀ a : Fin 3, 0 < m a) (q : centerOfMassSubspace m ℂ) :
    Function.Surjective
        (fderiv ℝ (fun x : centerOfMassSubspace m ℂ ↦ planarThreeBodyHopf m x.val) q) ↔
      q ≠ 0 := by
  let e : centerOfMassSubspace m ℂ ≃L[ℝ] ℂ × ℂ := jacobiEquiv m hm
  have hcomp : (fun x : centerOfMassSubspace m ℂ ↦ planarThreeBodyHopf m x.val) =
      standardHopf ∘ e :=
    funext fun x ↦ planarThreeBodyHopf_coe_centered hm x
  have hfderiv : fderiv ℝ (standardHopf ∘ e) q =
      (fderiv ℝ standardHopf (e q)).comp (e : centerOfMassSubspace m ℂ →L[ℝ] ℂ × ℂ) := by
    rw [((hasFDerivAt_standardHopf (e q)).comp q e.hasFDerivAt).fderiv,
      (hasFDerivAt_standardHopf (e q)).fderiv]
  rw [hcomp, hfderiv, ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
    e.surjective.of_comp_iff, surjective_fderiv_standardHopf_iff, ne_eq,
    map_eq_zero_iff e e.injective]

end ThreeBodyJacobiHopf

end Dynamics
