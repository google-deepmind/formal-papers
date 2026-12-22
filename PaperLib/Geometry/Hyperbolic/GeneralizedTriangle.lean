module

public import PaperLib.Geometry.Hyperbolic.Trigonometry.Basic
public import PaperLib.Geometry.Hyperbolic.Trigonometry.Lobachevsky
public import PaperLib.Geometry.Hyperbolic.Trigonometry.SecondLaw

/-!
# Congruence of Ordinary and Generalized Hyperbolic Triangles

This module proves that two generalized hyperbolic triangles in the hyperboloid model
$\mathbb{H}^2 \subset \mathbb{R}^{2,1}$ (allowing ordinary, ideal, and ultra-ideal vertices)
are congruent under the orthochronous Lorentz group $O^+(2,1)$ if and only if they have the same
angles, encoded by the Lorentz Gram matrix of their three outward space-like unit normals
(Ratcliffe, *Foundations of Hyperbolic Manifolds*, §3.5).

It also upgrades the intrinsic angle-angle-angle (AAA) distance rigidity from
`PaperLib.Geometry.Hyperbolic.Trigonometry` into full Lorentz-isometric congruence of
noncollinear ordinary hyperbolic triangles on `TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2))`.

## Main declarations

- `TauCeti.Hyperboloid.Minkowski21`, `TauCeti.Hyperboloid.minkowskiInner`,
  `TauCeti.Hyperboloid.hyperbolicPlane`, `TauCeti.Hyperboloid.IsSpacelikeUnit21`,
  `TauCeti.Hyperboloid.halfPlane`, `TauCeti.Hyperboloid.triangleSet`: the $(2,1)$-Minkowski
  hyperboloid model and closed hyperbolic half-planes bounded by space-like unit normals.
- `TauCeti.Hyperboloid.GeneralizedHyperbolicTriangle`, `TauCeti.Hyperboloid.OPlus21`,
  `TauCeti.Hyperboloid.GeneralizedHyperbolicTriangle.Congruent`,
  `TauCeti.Hyperboloid.GeneralizedHyperbolicTriangle.SameAngles`: generalized hyperbolic
  triangles, the orthochronous Lorentz group $O^+(2,1)$, congruence, and Gram-matrix angle
  equivalence.
- `TauCeti.Hyperboloid.GeneralizedHyperbolicTriangle.linearIndependent_normals`: the three
  essential outward space-like unit normals of a generalized hyperbolic triangle form a basis
  of $\mathbb{R}^{2,1}$.
- `TauCeti.Hyperboloid.GeneralizedHyperbolicTriangle.congruent_iff_sameAngles`: two
  generalized hyperbolic triangles are $O^+(2,1)$-congruent if and only if they have the same
  angles.
- `TauCeti.Hyperboloid.linearIndependent_of_isNoncollinearTriple`,
  `TauCeti.Hyperboloid.hyperboloid_triangle_congruent_iff_same_angles`: linear independence of
  noncollinear vertex triples on `TauCeti.hyperboloid E` and full Lorentz-isometric congruence
  characterization of ordinary hyperbolic triangles from vertex angles.
- `TauCeti.Hyperboloid.sampleTriangle₁_congruent_reflected`,
  `TauCeti.Hyperboloid.not_sampleTriangle₁_congruent_sampleTriangle₂`: explicit positive and
  negative witnesses for generalized hyperbolic triangle congruence.

## References

* Te Ba, Chao Zheng, *Combinatorial curvature flows for generalized hyperbolic circle packings*,
  arXiv:2309.08901 (2023) (source licensed under CC BY 4.0).
-/

public section

open Real Set Topology Filter

namespace TauCeti.Hyperboloid

/-! ### Minkowski $(2,1)$-space and generalized hyperbolic triangles -/

/-- Three-dimensional Minkowski space $\mathbb{R}^{2,1}$. -/
abbrev Minkowski21 : Type := Fin 3 → ℝ

/-- The Lorentzian bilinear form $\langle x, y \rangle = -x_0 y_0 + x_1 y_1 + x_2 y_2$ on
$\mathbb{R}^{2,1}$. -/
@[expose] def minkowskiInner (x y : Minkowski21) : ℝ :=
  -(x 0 * y 0) + x 1 * y 1 + x 2 * y 2

/-- Definitional unfolding of `minkowskiInner`. -/
lemma minkowskiInner_def (x y : Minkowski21) :
    minkowskiInner x y = -(x 0 * y 0) + x 1 * y 1 + x 2 * y 2 := rfl

/-- The upper sheet of the two-sheeted hyperboloid
$\mathbb{H}^2 = \{x \in \mathbb{R}^{2,1} : \langle x, x \rangle = -1,\ x_0 > 0\}$. -/
@[expose] def hyperbolicPlane : Set Minkowski21 :=
  {x : Minkowski21 | minkowskiInner x x = -1 ∧ 0 < x 0}

/-- Membership characterization for `hyperbolicPlane`. -/
@[grind =]
lemma mem_hyperbolicPlane_iff {x : Minkowski21} :
    x ∈ hyperbolicPlane ↔ minkowskiInner x x = -1 ∧ 0 < x 0 := Iff.rfl

/-- A vector $e \in \mathbb{R}^{2,1}$ is a space-like unit normal if $\langle e, e \rangle = 1$. -/
@[expose] def IsSpacelikeUnit21 (e : Minkowski21) : Prop :=
  minkowskiInner e e = 1

/-- Unfolding characterization of `IsSpacelikeUnit21`. -/
@[simp, grind =]
lemma isSpacelikeUnit21_iff {e : Minkowski21} :
    IsSpacelikeUnit21 e ↔ minkowskiInner e e = 1 := Iff.rfl

/-- The closed hyperbolic half-plane $H_e = \{x \in \mathbb{H}^2 : \langle x, e \rangle \le 0\}$
determined by an outward space-like normal $e$. -/
@[expose] def halfPlane (e : Minkowski21) : Set Minkowski21 :=
  {x ∈ hyperbolicPlane | minkowskiInner x e ≤ 0}

/-- Membership characterization for `halfPlane`. -/
@[grind =]
lemma mem_halfPlane_iff {e x : Minkowski21} :
    x ∈ halfPlane e ↔ x ∈ hyperbolicPlane ∧ minkowskiInner x e ≤ 0 := Iff.rfl

/-- The intersection $H_{e_0} \cap H_{e_1} \cap H_{e_2} \subset \mathbb{H}^2$ of three closed
hyperbolic half-planes. -/
@[expose] def triangleSet (e : Fin 3 → Minkowski21) : Set Minkowski21 :=
  ⋂ i : Fin 3, halfPlane (e i)

/-- Membership characterization for `triangleSet`. -/
@[grind =]
lemma mem_triangleSet_iff {e : Fin 3 → Minkowski21} {x : Minkowski21} :
    x ∈ triangleSet e ↔ x ∈ hyperbolicPlane ∧ ∀ i : Fin 3, minkowskiInner x (e i) ≤ 0 := by
  simp only [triangleSet, Set.mem_iInter, mem_halfPlane_iff]
  exact ⟨fun h ↦ ⟨(h 0).1, fun i ↦ (h i).2⟩, fun ⟨hx, hle⟩ i ↦ ⟨hx, hle i⟩⟩

/-- A **generalized hyperbolic triangle** in $\mathbb{H}^2 \subset \mathbb{R}^{2,1}$, determined
by three outward space-like unit normals $e_0, e_1, e_2$ such that $T = \bigcap_{i} H_{e_i}$ has
nonempty interior in $\mathbb{H}^2$ and none of the three half-planes is redundant. -/
structure GeneralizedHyperbolicTriangle where
  /-- The three outward space-like unit normal vectors bounding the sides of the triangle. -/
  e : Fin 3 → Minkowski21
  /-- Each normal vector is a space-like unit vector. -/
  spacelike_unit : ∀ i : Fin 3, IsSpacelikeUnit21 (e i)
  /-- The triangle has nonempty interior in the subspace topology on `hyperbolicPlane`. -/
  nonempty_interior :
    (interior (Subtype.val ⁻¹' triangleSet e : Set hyperbolicPlane)).Nonempty
  /-- Every bounding half-plane is essential (omitting any one strictly enlarges the region). -/
  essential : ∀ i : Fin 3, triangleSet e ⊂ ⋂ (j : Fin 3) (_ : j ≠ i), halfPlane (e j)

/-- The underlying closed convex region $T \subset \mathbb{H}^2$ of a generalized hyperbolic
triangle. -/
abbrev GeneralizedHyperbolicTriangle.set (T : GeneralizedHyperbolicTriangle) :
    Set Minkowski21 :=
  triangleSet T.e

/-- The **orthochronous Lorentz group** $O^+(2,1)$ of linear automorphisms of $\mathbb{R}^{2,1}$
preserving the Lorentz form and the upper sheet $\mathbb{H}^2$. -/
@[expose] def OPlus21 : Set (Minkowski21 ≃ₗ[ℝ] Minkowski21) :=
  {A | (∀ x y : Minkowski21, minkowskiInner (A x) (A y) = minkowskiInner x y) ∧
    A '' hyperbolicPlane = hyperbolicPlane}

/-- Membership characterization for `OPlus21`. -/
@[grind =]
lemma mem_OPlus21_iff {A : Minkowski21 ≃ₗ[ℝ] Minkowski21} :
    A ∈ OPlus21 ↔
      (∀ x y : Minkowski21, minkowskiInner (A x) (A y) = minkowskiInner x y) ∧
        A '' hyperbolicPlane = hyperbolicPlane := Iff.rfl

/-- Two generalized hyperbolic triangles $T$ and $T'$ are **congruent** if there exists an
orthochronous Lorentz transformation $A \in O^+(2,1)$ such that $A(T) = T'$. -/
@[expose] def GeneralizedHyperbolicTriangle.Congruent
    (T T' : GeneralizedHyperbolicTriangle) : Prop :=
  ∃ A ∈ OPlus21, A '' T.set = T'.set

/-- Unfolding characterization of `GeneralizedHyperbolicTriangle.Congruent`. -/
lemma GeneralizedHyperbolicTriangle.congruent_def (T T' : GeneralizedHyperbolicTriangle) :
    T.Congruent T' = (∃ A ∈ OPlus21, A '' T.set = T'.set) := rfl

/-- Two generalized hyperbolic triangles $T$ and $T'$ **have the same angles** (including zero
angles at ideal vertices and common-perpendicular lengths at ultra-ideal pairs) if their outward
unit normals have the same Lorentz Gram matrix up to permutation. -/
@[expose] def GeneralizedHyperbolicTriangle.SameAngles
    (T T' : GeneralizedHyperbolicTriangle) : Prop :=
  ∃ σ : Equiv.Perm (Fin 3), ∀ i j : Fin 3,
    minkowskiInner (T.e i) (T.e j) = minkowskiInner (T'.e (σ i)) (T'.e (σ j))

/-- Unfolding characterization of `GeneralizedHyperbolicTriangle.SameAngles`. -/
lemma GeneralizedHyperbolicTriangle.sameAngles_def (T T' : GeneralizedHyperbolicTriangle) :
    T.SameAngles T' =
      (∃ σ : Equiv.Perm (Fin 3), ∀ i j : Fin 3,
        minkowskiInner (T.e i) (T.e j) = minkowskiInner (T'.e (σ i)) (T'.e (σ j))) := rfl

/-! ### Algebraic and geometric properties of `minkowskiInner` -/

/-- Symmetry of `minkowskiInner`. -/
lemma minkowskiInner_comm (x y : Minkowski21) : minkowskiInner x y = minkowskiInner y x := by
  rw [minkowskiInner_def, minkowskiInner_def]; ring

/-- Left additivity of `minkowskiInner`. -/
lemma minkowskiInner_add_left (x y z : Minkowski21) :
    minkowskiInner (x + y) z = minkowskiInner x z + minkowskiInner y z := by
  simp only [minkowskiInner_def, Fin.isValue, Pi.add_apply]; ring

/-- Right additivity of `minkowskiInner`. -/
lemma minkowskiInner_add_right (x y z : Minkowski21) :
    minkowskiInner x (y + z) = minkowskiInner x y + minkowskiInner x z := by
  simp only [minkowskiInner_def, Fin.isValue, Pi.add_apply]; ring

/-- Left scalar linearity of `minkowskiInner`. -/
lemma minkowskiInner_smul_left (c : ℝ) (x y : Minkowski21) :
    minkowskiInner (c • x) y = c * minkowskiInner x y := by
  simp only [minkowskiInner_def, Fin.isValue, Pi.smul_apply, smul_eq_mul]; ring

/-- Right scalar linearity of `minkowskiInner`. -/
lemma minkowskiInner_smul_right (c : ℝ) (x y : Minkowski21) :
    minkowskiInner x (c • y) = c * minkowskiInner x y := by
  simp only [minkowskiInner_def, Fin.isValue, Pi.smul_apply, smul_eq_mul]; ring

/-- Left negation of `minkowskiInner`. -/
lemma minkowskiInner_neg_left (x y : Minkowski21) :
    minkowskiInner (-x) y = -minkowskiInner x y := by
  simp only [minkowskiInner_def, Fin.isValue, Pi.neg_apply]; ring

/-- Right negation of `minkowskiInner`. -/
lemma minkowskiInner_neg_right (x y : Minkowski21) :
    minkowskiInner x (-y) = -minkowskiInner x y := by
  simp only [minkowskiInner_def, Fin.isValue, Pi.neg_apply]; ring

/-- Left subtraction of `minkowskiInner`. -/
lemma minkowskiInner_sub_left (x y z : Minkowski21) :
    minkowskiInner (x - y) z = minkowskiInner x z - minkowskiInner y z := by
  simp only [minkowskiInner_def, Fin.isValue, Pi.sub_apply]; ring

/-- Right subtraction of `minkowskiInner`. -/
lemma minkowskiInner_sub_right (x y z : Minkowski21) :
    minkowskiInner x (y - z) = minkowskiInner x y - minkowskiInner x z := by
  simp only [minkowskiInner_def, Fin.isValue, Pi.sub_apply]; ring

/-- Left zero evaluation of `minkowskiInner`. -/
@[simp]
lemma minkowskiInner_zero_left (y : Minkowski21) : minkowskiInner 0 y = 0 := by
  rw [minkowskiInner_def]; simp

/-- Right zero evaluation of `minkowskiInner`. -/
@[simp]
lemma minkowskiInner_zero_right (x : Minkowski21) : minkowskiInner x 0 = 0 := by
  rw [minkowskiInner_def]; simp

private lemma minkowskiInner_sum_right (v : Minkowski21) (g : Fin 3 → ℝ)
    (e : Fin 3 → Minkowski21) :
    minkowskiInner v (∑ i : Fin 3, g i • e i) =
      g 0 * minkowskiInner v (e 0) + g 1 * minkowskiInner v (e 1) +
        g 2 * minkowskiInner v (e 2) := by
  rw [Fin.sum_univ_three, minkowskiInner_add_right, minkowskiInner_add_right,
    minkowskiInner_smul_right, minkowskiInner_smul_right, minkowskiInner_smul_right]

private lemma minkowskiInner_lt_zero_of_mem_hyperbolicPlane {x y : Minkowski21}
    (hx : x ∈ hyperbolicPlane) (hy : y ∈ hyperbolicPlane) :
    minkowskiInner x y < 0 := by
  rcases hx with ⟨hx_norm, hx_pos⟩
  rcases hy with ⟨hy_norm, hy_pos⟩
  simp only [minkowskiInner_def] at *
  nlinarith [sq_nonneg (x 1 * y 2 - x 2 * y 1), mul_pos hx_pos hy_pos]

private lemma orth_sq_identity {p u : Minkowski21}
    (hp : p ∈ hyperbolicPlane) (hpu : minkowskiInner p u = 0) :
    (p 0 * p 0) * minkowskiInner u u =
      u 1 * u 1 + u 2 * u 2 + (p 1 * u 2 - p 2 * u 1) ^ 2 := by
  rcases hp with ⟨hp_norm, _⟩
  simp only [minkowskiInner_def] at *
  have hp0u0 : p 0 * u 0 = p 1 * u 1 + p 2 * u 2 := by linarith
  have hp0sq : p 0 * p 0 = 1 + p 1 * p 1 + p 2 * p 2 := by linarith
  calc (p 0 * p 0) * (-(u 0 * u 0) + u 1 * u 1 + u 2 * u 2)
      = -((p 0 * u 0) * (p 0 * u 0)) + (p 0 * p 0) * (u 1 * u 1 + u 2 * u 2) := by ring
    _ = -((p 1 * u 1 + p 2 * u 2) * (p 1 * u 1 + p 2 * u 2)) +
          (1 + p 1 * p 1 + p 2 * p 2) * (u 1 * u 1 + u 2 * u 2) := by rw [hp0u0, hp0sq]
    _ = u 1 * u 1 + u 2 * u 2 + (p 1 * u 2 - p 2 * u 1) ^ 2 := by ring

private lemma eq_zero_of_mem_hyperbolicPlane_orthogonal {p u : Minkowski21}
    (hp : p ∈ hyperbolicPlane) (hpu : minkowskiInner p u = 0) (huu : minkowskiInner u u = 0) :
    u = 0 := by
  have h_id := orth_sq_identity hp hpu
  rw [huu, mul_zero] at h_id
  have hu1 : u 1 = 0 := by nlinarith [sq_nonneg (p 1 * u 2 - p 2 * u 1)]
  have hu2 : u 2 = 0 := by nlinarith [sq_nonneg (p 1 * u 2 - p 2 * u 1)]
  have hu0 : u 0 = 0 := by
    have hpu' := hpu
    rw [minkowskiInner_def] at hpu'
    rw [hu1, hu2] at hpu'
    have hp0 : 0 < p 0 := hp.2
    nlinarith
  ext i; fin_cases i <;> assumption

private lemma minkowskiInner_self_pos_of_mem_hyperbolicPlane_orthogonal {p u : Minkowski21}
    (hp : p ∈ hyperbolicPlane) (hpu : minkowskiInner p u = 0) (hu : u ≠ 0) :
    0 < minkowskiInner u u := by
  have h_nonneg : 0 ≤ minkowskiInner u u := by
    have h_id := orth_sq_identity hp hpu
    nlinarith [sq_nonneg (p 1 * u 2 - p 2 * u 1), mul_pos hp.2 hp.2]
  rcases lt_or_eq_of_le h_nonneg with h_pos | h_zero
  · exact h_pos
  · exact absurd (eq_zero_of_mem_hyperbolicPlane_orthogonal hp hpu h_zero.symm) hu

/-- Geodesic curve $\gamma(t) = \cosh(t) p + \sinh(t) u$ in $\mathbb{H}^2$. -/
private noncomputable def hypCurve (p u : Minkowski21) (t : ℝ) : Minkowski21 :=
  cosh t • p + sinh t • u

private lemma hypCurve_zero (p u : Minkowski21) : hypCurve p u 0 = p := by
  simp [hypCurve]

private lemma continuous_hypCurve (p u : Minkowski21) : Continuous (hypCurve p u) :=
  (continuous_cosh.smul continuous_const).add (continuous_sinh.smul continuous_const)

private lemma minkowskiInner_hypCurve_left (p u w : Minkowski21) (t : ℝ) :
    minkowskiInner (hypCurve p u t) w =
      cosh t * minkowskiInner p w + sinh t * minkowskiInner u w := by
  rw [hypCurve, minkowskiInner_add_left, minkowskiInner_smul_left, minkowskiInner_smul_left]

private lemma minkowskiInner_hypCurve_self {p u : Minkowski21}
    (hp : p ∈ hyperbolicPlane) (hpu : minkowskiInner p u = 0) (hu : IsSpacelikeUnit21 u) (t : ℝ) :
    minkowskiInner (hypCurve p u t) (hypCurve p u t) = -1 := by
  rw [hypCurve, minkowskiInner_add_left, minkowskiInner_add_right, minkowskiInner_add_right,
    minkowskiInner_smul_left, minkowskiInner_smul_left, minkowskiInner_smul_left,
    minkowskiInner_smul_left, minkowskiInner_smul_right, minkowskiInner_smul_right,
    minkowskiInner_smul_right, minkowskiInner_smul_right, minkowskiInner_comm u p, hpu, hp.1,
    isSpacelikeUnit21_iff.mp hu]
  linarith [cosh_sq_sub_sinh_sq t]

private lemma exists_interior_point_strict (T : GeneralizedHyperbolicTriangle) :
    ∃ x₀ ∈ hyperbolicPlane, ∀ i : Fin 3, minkowskiInner x₀ (T.e i) < 0 := by
  rcases T.nonempty_interior with ⟨x_sub, hx_int⟩
  refine ⟨x_sub.val, x_sub.property, fun i ↦ ?_⟩
  have hx_mem : x_sub.val ∈ triangleSet T.e :=
    interior_subset (s := Subtype.val ⁻¹' triangleSet T.e) hx_int
  rw [mem_triangleSet_iff] at hx_mem
  rcases lt_or_eq_of_le (hx_mem.2 i) with h_lt | h_eq
  · exact h_lt
  · exfalso
    have h_nhds : Subtype.val ⁻¹' triangleSet T.e ∈ 𝓝 x_sub :=
      mem_interior_iff_mem_nhds.mp hx_int
    rw [nhds_induced, Filter.mem_comap] at h_nhds
    rcases h_nhds with ⟨U, hU_nhds, hU_sub⟩
    let γ := hypCurve x_sub.val (T.e i)
    have hγ_cont : Continuous γ := continuous_hypCurve x_sub.val (T.e i)
    have hγ0 : γ 0 = x_sub.val := hypCurve_zero x_sub.val (T.e i)
    have h_ev1 : ∀ᶠ t : ℝ in 𝓝 0, γ t ∈ U :=
      hγ_cont.continuousAt.preimage_mem_nhds (by rwa [hγ0])
    have h_ev2 : ∀ᶠ t : ℝ in 𝓝 0, 0 < (γ t) 0 :=
      ((continuous_apply 0).comp hγ_cont).continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (by change 0 < (γ 0) 0; rw [hγ0]; exact x_sub.property.2))
    have h_ev : ∀ᶠ t : ℝ in 𝓝 0, γ t ∈ U ∧ 0 < (γ t) 0 := h_ev1.and h_ev2
    rw [Metric.eventually_nhds_iff] at h_ev
    rcases h_ev with ⟨ε, hε_pos, h_ball⟩
    let t := ε / 2
    have ht_pos : 0 < t := half_pos hε_pos
    have ht_dist : dist t 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact half_lt_self hε_pos
    rcases h_ball ht_dist with ⟨hγt_U, hγt_pos⟩
    have hγt_hyp : γ t ∈ hyperbolicPlane :=
      ⟨minkowskiInner_hypCurve_self x_sub.property h_eq (T.spacelike_unit i) t, hγt_pos⟩
    have hγt_tri : γ t ∈ triangleSet T.e := @hU_sub ⟨γ t, hγt_hyp⟩ hγt_U
    rw [mem_triangleSet_iff] at hγt_tri
    have h_le_t : minkowskiInner (γ t) (T.e i) ≤ 0 := hγt_tri.2 i
    have h_val_t : minkowskiInner (γ t) (T.e i) = sinh t := by
      rw [minkowskiInner_hypCurve_left, h_eq, isSpacelikeUnit21_iff.mp (T.spacelike_unit i)]
      ring
    linarith [sinh_pos_iff.mpr ht_pos]

private lemma exists_essential_point (T : GeneralizedHyperbolicTriangle) (i : Fin 3) :
    ∃ y ∈ hyperbolicPlane, 0 < minkowskiInner y (T.e i) ∧
      ∀ j : Fin 3, j ≠ i → minkowskiInner y (T.e j) ≤ 0 := by
  rcases Set.exists_of_ssubset (T.essential i) with ⟨y, hy_in, hy_not⟩
  have hy_j : ∀ j : Fin 3, j ≠ i → y ∈ halfPlane (T.e j) := by
    intro j hj
    simp only [Set.mem_iInter] at hy_in
    exact hy_in j hj
  have hy_hyp : y ∈ hyperbolicPlane := by
    by_cases hi : i = 0
    · exact (hy_j 1 (by rw [hi]; decide)).1
    · exact (hy_j 0 (Ne.symm hi)).1
  refine ⟨y, hy_hyp, ?_, fun j hj ↦ (hy_j j hj).2⟩
  by_contra h_not_pos
  push Not at h_not_pos
  apply hy_not
  rw [mem_triangleSet_iff]
  exact ⟨hy_hyp, fun j ↦ if hji : j = i then hji ▸ h_not_pos else (hy_j j hji).2⟩

/-- The three outward space-like unit normals of a generalized hyperbolic triangle are linearly
independent (hence form a basis of $\mathbb{R}^{2,1}$). -/
theorem GeneralizedHyperbolicTriangle.linearIndependent_normals
    (T : GeneralizedHyperbolicTriangle) : LinearIndependent ℝ T.e := by
  rw [Fintype.linearIndependent_iff]
  intro g hsum i
  rcases exists_interior_point_strict T with ⟨x₀, _, hx0_all⟩
  rcases exists_essential_point T 0 with ⟨y₀, _, hy0_pos, hy0_le⟩
  rcases exists_essential_point T 1 with ⟨y₁, _, hy1_pos, hy1_le⟩
  rcases exists_essential_point T 2 with ⟨y₂, _, hy2_pos, hy2_le⟩
  have hx0 := hx0_all 0
  have hx1 := hx0_all 1
  have hx2 := hx0_all 2
  have hy0_1 := hy0_le 1 (by decide)
  have hy0_2 := hy0_le 2 (by decide)
  have hy1_0 := hy1_le 0 (by decide)
  have hy1_2 := hy1_le 2 (by decide)
  have hy2_0 := hy2_le 0 (by decide)
  have hy2_1 := hy2_le 1 (by decide)
  have eq_x0 : g 0 * minkowskiInner x₀ (T.e 0) + g 1 * minkowskiInner x₀ (T.e 1) +
      g 2 * minkowskiInner x₀ (T.e 2) = 0 := by
    rw [← minkowskiInner_sum_right, hsum, minkowskiInner_zero_right]
  have eq_y0 : g 0 * minkowskiInner y₀ (T.e 0) + g 1 * minkowskiInner y₀ (T.e 1) +
      g 2 * minkowskiInner y₀ (T.e 2) = 0 := by
    rw [← minkowskiInner_sum_right, hsum, minkowskiInner_zero_right]
  have eq_y1 : g 0 * minkowskiInner y₁ (T.e 0) + g 1 * minkowskiInner y₁ (T.e 1) +
      g 2 * minkowskiInner y₁ (T.e 2) = 0 := by
    rw [← minkowskiInner_sum_right, hsum, minkowskiInner_zero_right]
  have eq_y2 : g 0 * minkowskiInner y₂ (T.e 0) + g 1 * minkowskiInner y₂ (T.e 1) +
      g 2 * minkowskiInner y₂ (T.e 2) = 0 := by
    rw [← minkowskiInner_sum_right, hsum, minkowskiInner_zero_right]
  have hg : g 0 = 0 ∧ g 1 = 0 ∧ g 2 = 0 := by
    rcases le_total 0 (g 0) with h0 | h0 <;>
    rcases le_total 0 (g 1) with h1 | h1 <;>
    rcases le_total 0 (g 2) with h2 | h2
    · exact ⟨by nlinarith only [eq_x0, hx0, hx1, hx2, h0, h1, h2],
        by nlinarith only [eq_x0, hx0, hx1, hx2, h0, h1, h2],
        by nlinarith only [eq_x0, hx0, hx1, hx2, h0, h1, h2]⟩
    · have hg2 : g 2 = 0 := by nlinarith only [eq_y2, hy2_0, hy2_1, hy2_pos, h0, h1, h2]
      exact ⟨by nlinarith only [eq_x0, hx0, hx1, hx2, h0, h1, hg2],
        by nlinarith only [eq_x0, hx0, hx1, hx2, h0, h1, hg2], hg2⟩
    · have hg1 : g 1 = 0 := by nlinarith only [eq_y1, hy1_0, hy1_pos, hy1_2, h0, h1, h2]
      exact ⟨by nlinarith only [eq_x0, hx0, hx1, hx2, h0, hg1, h2], hg1,
        by nlinarith only [eq_x0, hx0, hx1, hx2, h0, hg1, h2]⟩
    · have hg0 : g 0 = 0 := by nlinarith only [eq_y0, hy0_pos, hy0_1, hy0_2, h0, h1, h2]
      exact ⟨hg0, by nlinarith only [eq_x0, hx0, hx1, hx2, hg0, h1, h2],
        by nlinarith only [eq_x0, hx0, hx1, hx2, hg0, h1, h2]⟩
    · have hg0 : g 0 = 0 := by nlinarith only [eq_y0, hy0_pos, hy0_1, hy0_2, h0, h1, h2]
      exact ⟨hg0, by nlinarith only [eq_x0, hx0, hx1, hx2, hg0, h1, h2],
        by nlinarith only [eq_x0, hx0, hx1, hx2, hg0, h1, h2]⟩
    · have hg1 : g 1 = 0 := by nlinarith only [eq_y1, hy1_0, hy1_pos, hy1_2, h0, h1, h2]
      exact ⟨by nlinarith only [eq_x0, hx0, hx1, hx2, h0, hg1, h2], hg1,
        by nlinarith only [eq_x0, hx0, hx1, hx2, h0, hg1, h2]⟩
    · have hg2 : g 2 = 0 := by nlinarith only [eq_y2, hy2_0, hy2_1, hy2_pos, h0, h1, h2]
      exact ⟨by nlinarith only [eq_x0, hx0, hx1, hx2, h0, h1, hg2],
        by nlinarith only [eq_x0, hx0, hx1, hx2, h0, h1, hg2], hg2⟩
    · exact ⟨by nlinarith only [eq_x0, hx0, hx1, hx2, h0, h1, h2],
        by nlinarith only [eq_x0, hx0, hx1, hx2, h0, h1, h2],
        by nlinarith only [eq_x0, hx0, hx1, hx2, h0, h1, h2]⟩
  fin_cases i
  · exact hg.1
  · exact hg.2.1
  · exact hg.2.2

/-! ### Congruence iff same angles for generalized hyperbolic triangles -/

private lemma lorentz_same_sheet {A : Minkowski21 → Minkowski21}
    (hA_inner : ∀ x y, minkowskiInner (A x) (A y) = minkowskiInner x y)
    {x z : Minkowski21} (hx : x ∈ hyperbolicPlane) (hz : z ∈ hyperbolicPlane)
    (hAz : A z ∈ hyperbolicPlane) :
    A x ∈ hyperbolicPlane := by
  have h_norm : minkowskiInner (A x) (A x) = -1 := by rw [hA_inner, hx.1]
  refine ⟨h_norm, ?_⟩
  by_contra h_not_pos
  push Not at h_not_pos
  have h_neg_pos : 0 < (-A x) 0 := by
    rw [minkowskiInner_def] at h_norm
    have h_ne : (A x) 0 ≠ 0 := fun h0 ↦ by rw [h0] at h_norm; nlinarith
    have h_lt : (A x) 0 < 0 := lt_of_le_of_ne h_not_pos h_ne
    simp only [Pi.neg_apply]; linarith
  have h_neg_mem : -A x ∈ hyperbolicPlane :=
    ⟨by rw [minkowskiInner_neg_left, minkowskiInner_neg_right, neg_neg, h_norm], h_neg_pos⟩
  have h1 := minkowskiInner_lt_zero_of_mem_hyperbolicPlane h_neg_mem hAz
  rw [minkowskiInner_neg_left, hA_inner] at h1
  linarith [minkowskiInner_lt_zero_of_mem_hyperbolicPlane hx hz]

private lemma lorentz_opp_sheet {A : Minkowski21 → Minkowski21}
    (hA_inner : ∀ x y, minkowskiInner (A x) (A y) = minkowskiInner x y)
    {x z : Minkowski21} (hx : x ∈ hyperbolicPlane) (hz : z ∈ hyperbolicPlane)
    (nhAz : -A z ∈ hyperbolicPlane) :
    -A x ∈ hyperbolicPlane :=
  lorentz_same_sheet (A := fun u ↦ -A u)
    (fun u v ↦ by
      simp only [minkowskiInner_neg_left, minkowskiInner_neg_right, neg_neg]
      exact hA_inner u v)
    hx hz nhAz

private lemma lorentz_same_sheet_of_normals_equiv {T T' : GeneralizedHyperbolicTriangle}
    {σ : Equiv.Perm (Fin 3)} {A : Minkowski21 ≃ₗ[ℝ] Minkowski21}
    (hAe : ∀ i : Fin 3, A (T.e i) = T'.e (σ i))
    (hA_inner : ∀ x y : Minkowski21, minkowskiInner (A x) (A y) = minkowskiInner x y)
    {x₀ : Minkowski21} (hx₀_hyp : x₀ ∈ hyperbolicPlane)
    (hx₀_neg : ∀ i : Fin 3, minkowskiInner x₀ (T.e i) < 0) :
    A x₀ ∈ hyperbolicPlane := by
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ Minkowski21 := by
    simp only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card]
  let bT' : Module.Basis (Fin 3) ℝ Minkowski21 :=
    basisOfLinearIndependentOfCardEqFinrank T'.linearIndependent_normals hcard
  have hbT' : ∀ i : Fin 3, bT' i = T'.e i := fun i ↦ by
    simp only [coe_basisOfLinearIndependentOfCardEqFinrank, bT']
  have h_norm : minkowskiInner (A x₀) (A x₀) = -1 := by rw [hA_inner, hx₀_hyp.1]
  refine ⟨h_norm, ?_⟩
  by_contra h_not_pos
  push Not at h_not_pos
  have h_neg_pos : 0 < (-A x₀) 0 := by
    rw [minkowskiInner_def] at h_norm
    have h_ne : (A x₀) 0 ≠ 0 := fun h0 ↦ by rw [h0] at h_norm; nlinarith
    have h_lt : (A x₀) 0 < 0 := lt_of_le_of_ne h_not_pos h_ne
    simp only [Pi.neg_apply]; linarith
  have nhAx₀ : -A x₀ ∈ hyperbolicPlane :=
    ⟨by rw [minkowskiInner_neg_left, minkowskiInner_neg_right, neg_neg, h_norm], h_neg_pos⟩
  let α := bT'.repr (A x₀)
  have hAx₀_sum : A x₀ = ∑ j : Fin 3, α j • T'.e j := by
    simpa [α, hbT'] using (bT'.sum_repr (A x₀)).symm
  have hw_neg : ∀ j : Fin 3, minkowskiInner (A x₀) (T'.e j) < 0 := fun j ↦ by
    have hj : T'.e j = A (T.e (σ.symm j)) := by rw [hAe, Equiv.apply_symm_apply]
    rw [hj, hA_inner]
    exact hx₀_neg (σ.symm j)
  have hw0 := hw_neg 0
  have hw1 := hw_neg 1
  have hw2 := hw_neg 2
  have eq_norm : α 0 * minkowskiInner (A x₀) (T'.e 0) + α 1 * minkowskiInner (A x₀) (T'.e 1) +
      α 2 * minkowskiInner (A x₀) (T'.e 2) = -1 := by
    rw [← minkowskiInner_sum_right, ← hAx₀_sum, h_norm]
  have h_pos_of_hyp : ∀ p ∈ hyperbolicPlane,
      0 < α 0 * minkowskiInner p (T'.e 0) + α 1 * minkowskiInner p (T'.e 1) +
        α 2 * minkowskiInner p (T'.e 2) := fun p hp ↦ by
    rw [← minkowskiInner_sum_right, ← hAx₀_sum]
    have hlt := minkowskiInner_lt_zero_of_mem_hyperbolicPlane hp nhAx₀
    rw [minkowskiInner_neg_right] at hlt
    linarith
  rcases exists_interior_point_strict T' with ⟨x'₀, hx'₀_hyp, hx'₀_neg⟩
  have hx'0 := hx'₀_neg 0
  have hx'1 := hx'₀_neg 1
  have hx'2 := hx'₀_neg 2
  have pos_x'0 := h_pos_of_hyp x'₀ hx'₀_hyp
  rcases exists_essential_point T' 0 with ⟨y'₀, hy'₀_hyp, hy'0_pos, hy'0_le⟩
  rcases exists_essential_point T' 1 with ⟨y'₁, hy'₁_hyp, hy'1_pos, hy'1_le⟩
  rcases exists_essential_point T' 2 with ⟨y'₂, hy'₂_hyp, hy'2_pos, hy'2_le⟩
  have hy'0_1 := hy'0_le 1 (by decide)
  have hy'0_2 := hy'0_le 2 (by decide)
  have hy'1_0 := hy'1_le 0 (by decide)
  have hy'1_2 := hy'1_le 2 (by decide)
  have hy'2_0 := hy'2_le 0 (by decide)
  have hy'2_1 := hy'2_le 1 (by decide)
  have pos_y'0 := h_pos_of_hyp y'₀ hy'₀_hyp
  have pos_y'1 := h_pos_of_hyp y'₁ hy'₁_hyp
  have pos_y'2 := h_pos_of_hyp y'₂ hy'₂_hyp
  have h_u : ∀ k : Fin 3, ∃ u ∈ hyperbolicPlane,
      minkowskiInner u (T'.e k) < 0 ∧ ∀ j : Fin 3, j ≠ k → 0 ≤ minkowskiInner u (T'.e j) := by
    intro k
    rcases exists_essential_point T (σ.symm k) with ⟨y, hy_hyp, hy_pos, hy_le⟩
    refine ⟨-A y, lorentz_opp_sheet hA_inner hy_hyp hx₀_hyp nhAx₀, ?_, ?_⟩
    · have hk : T'.e k = A (T.e (σ.symm k)) := by rw [hAe, Equiv.apply_symm_apply]
      rw [minkowskiInner_neg_left, hk, hA_inner]; linarith
    · intro j hjk
      have hj : T'.e j = A (T.e (σ.symm j)) := by rw [hAe, Equiv.apply_symm_apply]
      rw [minkowskiInner_neg_left, hj, hA_inner]
      have hle := hy_le (σ.symm j) (fun h ↦ hjk (σ.symm.injective h))
      linarith
  rcases h_u 0 with ⟨u₀, hu₀_hyp, hu0_neg, hu0_ge⟩
  rcases h_u 1 with ⟨u₁, hu₁_hyp, hu1_neg, hu1_ge⟩
  rcases h_u 2 with ⟨u₂, hu₂_hyp, hu2_neg, hu2_ge⟩
  have hu0_1 := hu0_ge 1 (by decide)
  have hu0_2 := hu0_ge 2 (by decide)
  have hu1_0 := hu1_ge 0 (by decide)
  have hu1_2 := hu1_ge 2 (by decide)
  have hu2_0 := hu2_ge 0 (by decide)
  have hu2_1 := hu2_ge 1 (by decide)
  have pos_u0 := h_pos_of_hyp u₀ hu₀_hyp
  have pos_u1 := h_pos_of_hyp u₁ hu₁_hyp
  have pos_u2 := h_pos_of_hyp u₂ hu₂_hyp
  rcases le_total 0 (α 0) with h0 | h0 <;>
  rcases le_total 0 (α 1) with h1 | h1 <;>
  rcases le_total 0 (α 2) with h2 | h2
  · nlinarith only [pos_x'0, hx'0, hx'1, hx'2, h0, h1, h2]
  · nlinarith only [pos_y'2, hy'2_0, hy'2_1, hy'2_pos, h0, h1, h2]
  · nlinarith only [pos_y'1, hy'1_0, hy'1_pos, hy'1_2, h0, h1, h2]
  · nlinarith only [pos_u0, hu0_neg, hu0_1, hu0_2, h0, h1, h2]
  · nlinarith only [pos_y'0, hy'0_pos, hy'0_1, hy'0_2, h0, h1, h2]
  · nlinarith only [pos_u1, hu1_0, hu1_neg, hu1_2, h0, h1, h2]
  · nlinarith only [pos_u2, hu2_0, hu2_1, hu2_neg, h0, h1, h2]
  · nlinarith only [eq_norm, hw0, hw1, hw2, h0, h1, h2]

private lemma sameAngles_imp_congruent {T T' : GeneralizedHyperbolicTriangle}
    (h : T.SameAngles T') : T.Congruent T' := by
  rcases h with ⟨σ, hσ⟩
  have hli := T.linearIndependent_normals
  have hli' : LinearIndependent ℝ (T'.e ∘ σ) := T'.linearIndependent_normals.comp σ σ.injective
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ Minkowski21 := by
    simp only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card]
  let b : Module.Basis (Fin 3) ℝ Minkowski21 := basisOfLinearIndependentOfCardEqFinrank hli hcard
  let b' : Module.Basis (Fin 3) ℝ Minkowski21 := basisOfLinearIndependentOfCardEqFinrank hli' hcard
  have hb : ∀ i : Fin 3, b i = T.e i := fun i ↦ by
    simp only [coe_basisOfLinearIndependentOfCardEqFinrank, b]
  have hb' : ∀ i : Fin 3, b' i = T'.e (σ i) := fun i ↦ by
    simp only [coe_basisOfLinearIndependentOfCardEqFinrank, Function.comp_apply, b']
  let A : Minkowski21 ≃ₗ[ℝ] Minkowski21 := b.equiv b' (Equiv.refl (Fin 3))
  have hAe : ∀ i : Fin 3, A (T.e i) = T'.e (σ i) := fun i ↦ by
    calc A (T.e i) = A (b i) := by rw [hb i]
      _ = b' i := by simp only [Module.Basis.equiv_apply, Equiv.refl_apply, A]
      _ = T'.e (σ i) := hb' i
  have hA_inner : ∀ x y : Minkowski21, minkowskiInner (A x) (A y) = minkowskiInner x y := by
    intro x y
    conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
    conv_rhs => rw [← b.sum_repr x, ← b.sum_repr y]
    simp only [map_sum, map_smul, hb, hAe]
    rw [minkowskiInner_sum_right, minkowskiInner_sum_right]
    rw [minkowskiInner_comm (∑ i, (b.repr x) i • T'.e (σ i)),
      minkowskiInner_comm (∑ i, (b.repr x) i • T'.e (σ i)),
      minkowskiInner_comm (∑ i, (b.repr x) i • T'.e (σ i)),
      minkowskiInner_sum_right, minkowskiInner_sum_right, minkowskiInner_sum_right]
    rw [minkowskiInner_comm (∑ i, (b.repr x) i • T.e i),
      minkowskiInner_comm (∑ i, (b.repr x) i • T.e i),
      minkowskiInner_comm (∑ i, (b.repr x) i • T.e i),
      minkowskiInner_sum_right, minkowskiInner_sum_right, minkowskiInner_sum_right]
    simp only [minkowskiInner_comm (T'.e _) (T'.e _), minkowskiInner_comm (T.e _) (T.e _)]
    simp only [← hσ]
  rcases exists_interior_point_strict T with ⟨x₀, hx₀_hyp, hx₀_neg⟩
  have hAx₀_hyp : A x₀ ∈ hyperbolicPlane :=
    lorentz_same_sheet_of_normals_equiv hAe hA_inner hx₀_hyp hx₀_neg
  have hA_hyp : A '' hyperbolicPlane = hyperbolicPlane := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact lorentz_same_sheet hA_inner hx hx₀_hyp hAx₀_hyp
    · intro hy
      refine ⟨A.symm y, ?_, A.apply_symm_apply y⟩
      have hAsymm_inner : ∀ u v, minkowskiInner (A.symm u) (A.symm v) = minkowskiInner u v := by
        intro u v
        calc minkowskiInner (A.symm u) (A.symm v)
            = minkowskiInner (A (A.symm u)) (A (A.symm v)) := (hA_inner _ _).symm
          _ = minkowskiInner u v := by rw [A.apply_symm_apply, A.apply_symm_apply]
      have hAsymm_z : A.symm (A x₀) ∈ hyperbolicPlane := by
        rw [A.symm_apply_apply]; exact hx₀_hyp
      exact lorentz_same_sheet hAsymm_inner hy hAx₀_hyp hAsymm_z
  refine ⟨A, ⟨hA_inner, hA_hyp⟩, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_triangleSet_iff] at hx ⊢
    refine ⟨lorentz_same_sheet hA_inner hx.1 hx₀_hyp hAx₀_hyp, fun j ↦ ?_⟩
    have hj : T'.e j = A (T.e (σ.symm j)) := by rw [hAe, Equiv.apply_symm_apply]
    rw [hj, hA_inner]
    exact hx.2 (σ.symm j)
  · intro hy
    rw [mem_triangleSet_iff] at hy
    refine ⟨A.symm y, ?_, A.apply_symm_apply y⟩
    rw [mem_triangleSet_iff]
    have hAsymm_y_hyp : A.symm y ∈ hyperbolicPlane := by
      rw [← hA_hyp] at hy
      rcases hy.1 with ⟨z, hz, hAz⟩
      rwa [← hAz, A.symm_apply_apply]
    refine ⟨hAsymm_y_hyp, fun i ↦ ?_⟩
    rw [← hA_inner, A.apply_symm_apply, hAe]
    exact hy.2 (σ i)

private lemma exists_hypCurve_step {p u : Minkowski21}
    (hp : p ∈ hyperbolicPlane) (hpu : minkowskiInner p u = 0) (hu : IsSpacelikeUnit21 u)
    {g : Fin 3 → Minkowski21} {S : Finset (Fin 3)}
    (hS : ∀ k ∈ S, minkowskiInner p (g k) < 0) :
    ∃ t : ℝ, 0 < t ∧ hypCurve p u t ∈ hyperbolicPlane ∧
      ∀ k ∈ S, minkowskiInner (hypCurve p u t) (g k) < 0 := by
  let γ := hypCurve p u
  have hγ_cont : Continuous γ := continuous_hypCurve p u
  have hγ0 : γ 0 = p := hypCurve_zero p u
  have h_ev0 : ∀ᶠ t : ℝ in 𝓝 0, 0 < (γ t) 0 :=
    ((continuous_apply 0).comp hγ_cont).continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (by change 0 < (γ 0) 0; rw [hγ0]; exact hp.2))
  have h_evS : ∀ᶠ t : ℝ in 𝓝 0, ∀ k ∈ S, minkowskiInner (γ t) (g k) < 0 := by
    rw [Filter.eventually_all_finset]
    intro k hk
    have h_cont_k : Continuous (fun t : ℝ ↦ minkowskiInner (γ t) (g k)) := by
      have : (fun t : ℝ ↦ minkowskiInner (γ t) (g k)) =
          fun t ↦ cosh t * minkowskiInner p (g k) + sinh t * minkowskiInner u (g k) :=
        funext (fun t ↦ minkowskiInner_hypCurve_left p u (g k) t)
      rw [this]
      exact (continuous_cosh.mul continuous_const).add (continuous_sinh.mul continuous_const)
    exact h_cont_k.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by rw [hγ0]; exact hS k hk))
  have h_ev := h_ev0.and h_evS
  rw [Metric.eventually_nhds_iff] at h_ev
  rcases h_ev with ⟨ε, hε_pos, h_ball⟩
  let t := ε / 2
  have ht_pos : 0 < t := half_pos hε_pos
  have ht_dist : dist t 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact half_lt_self hε_pos
  rcases h_ball ht_dist with ⟨hγt_pos, hγt_S⟩
  exact ⟨t, ht_pos, ⟨minkowskiInner_hypCurve_self hp hpu hu t, hγt_pos⟩, hγt_S⟩

private lemma exists_boundary_point_on_side {f : Fin 3 → Minkowski21} (i : Fin 3)
    {x₁ z_i : Minkowski21} (hx₁_hyp : x₁ ∈ hyperbolicPlane)
    (hx₁_neg : ∀ k : Fin 3, minkowskiInner x₁ (f k) < 0)
    (hz_i_hyp : z_i ∈ hyperbolicPlane) (hz_i_pos : 0 < minkowskiInner z_i (f i))
    (hz_i_le : ∀ k : Fin 3, k ≠ i → minkowskiInner z_i (f k) ≤ 0) :
    ∃ p_i ∈ hyperbolicPlane, minkowskiInner p_i (f i) = 0 ∧
      ∀ k : Fin 3, k ≠ i → minkowskiInner p_i (f k) < 0 := by
  let s : ℝ := minkowskiInner z_i (f i)
  let t : ℝ := -minkowskiInner x₁ (f i)
  have hs_pos : 0 < s := hz_i_pos
  have ht_pos : 0 < t := neg_pos.mpr (hx₁_neg i)
  let v_i : Minkowski21 := s • x₁ + t • z_i
  have hv_norm_neg : minkowskiInner v_i v_i < 0 := by
    have h_inner_xz := minkowskiInner_lt_zero_of_mem_hyperbolicPlane hx₁_hyp hz_i_hyp
    have h_calc : minkowskiInner v_i v_i =
        -(s ^ 2 + t ^ 2) + 2 * s * t * minkowskiInner x₁ z_i := by
      dsimp [v_i]
      rw [minkowskiInner_add_left, minkowskiInner_add_right, minkowskiInner_add_right,
        minkowskiInner_smul_left, minkowskiInner_smul_left, minkowskiInner_smul_left,
        minkowskiInner_smul_left, minkowskiInner_smul_right, minkowskiInner_smul_right,
        minkowskiInner_smul_right, minkowskiInner_smul_right,
        minkowskiInner_comm z_i x₁, hx₁_hyp.1, hz_i_hyp.1]
      ring
    rw [h_calc]
    nlinarith [sq_nonneg s, sq_nonneg t, mul_pos hs_pos ht_pos]
  let r : ℝ := (Real.sqrt (-minkowskiInner v_i v_i))⁻¹
  have h_sqrt_pos : 0 < Real.sqrt (-minkowskiInner v_i v_i) :=
    Real.sqrt_pos.mpr (neg_pos.mpr hv_norm_neg)
  have hr_pos : 0 < r := inv_pos.mpr h_sqrt_pos
  let p_i : Minkowski21 := r • v_i
  have hp_hyp : p_i ∈ hyperbolicPlane := by
    refine ⟨?_, ?_⟩
    · dsimp [p_i]
      rw [minkowskiInner_smul_left, minkowskiInner_smul_right]
      dsimp [r]
      have hsq : Real.sqrt (-minkowskiInner v_i v_i) ^ 2 = -minkowskiInner v_i v_i :=
        Real.sq_sqrt (by linarith)
      have hne : Real.sqrt (-minkowskiInner v_i v_i) ≠ 0 := h_sqrt_pos.ne'
      field_simp
      linarith
    · simp only [p_i, v_i, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      exact mul_pos hr_pos (add_pos (mul_pos hs_pos hx₁_hyp.2) (mul_pos ht_pos hz_i_hyp.2))
  have hp_inner : ∀ w : Minkowski21, minkowskiInner p_i w =
      r * (s * minkowskiInner x₁ w + t * minkowskiInner z_i w) := fun w ↦ by
    dsimp [p_i, v_i]
    rw [minkowskiInner_smul_left, minkowskiInner_add_left,
      minkowskiInner_smul_left, minkowskiInner_smul_left]
  refine ⟨p_i, hp_hyp, by rw [hp_inner]; dsimp [s, t]; ring, fun k hki ↦ ?_⟩
  rw [hp_inner]
  have h1 : s * minkowskiInner x₁ (f k) < 0 := mul_neg_of_pos_of_neg hs_pos (hx₁_neg k)
  have h2 : t * minkowskiInner z_i (f k) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos ht_pos.le (hz_i_le k hki)
  exact mul_neg_of_pos_of_neg hr_pos (by linarith)

private lemma normal_eq_of_boundary_halfspace {p_i v₁ v₂ : Minkowski21}
    (hp_hyp : p_i ∈ hyperbolicPlane) (hv₁ : IsSpacelikeUnit21 v₁) (hv₂ : IsSpacelikeUnit21 v₂)
    (hpv₁ : minkowskiInner p_i v₁ = 0) (hpv₂ : minkowskiInner p_i v₂ = 0)
    (h_half : ∀ u : Minkowski21, minkowskiInner p_i u = 0 →
      minkowskiInner u v₁ ≤ 0 → minkowskiInner u v₂ ≤ 0) :
    v₂ = v₁ := by
  let c : ℝ := minkowskiInner v₂ v₁
  let v : Minkowski21 := v₂ - c • v₁
  have hpv : minkowskiInner p_i v = 0 := by
    dsimp [v]; rw [minkowskiInner_sub_right, minkowskiInner_smul_right, hpv₂, hpv₁]; ring
  have hvv₁ : minkowskiInner v v₁ = 0 := by
    dsimp [v, c]
    rw [minkowskiInner_sub_left, minkowskiInner_smul_left, isSpacelikeUnit21_iff.mp hv₁]
    ring
  have hvv₂_le : minkowskiInner v v₂ ≤ 0 := h_half v hpv (by rw [hvv₁])
  have hvv₂_ge : 0 ≤ minkowskiInner v v₂ := by
    have h3 := h_half (-v) (by rw [minkowskiInner_neg_right, hpv, neg_zero])
      (by rw [minkowskiInner_neg_left, hvv₁, neg_zero])
    rw [minkowskiInner_neg_left] at h3; linarith
  have hvv₂ : minkowskiInner v v₂ = 0 := le_antisymm hvv₂_le hvv₂_ge
  have hvv : minkowskiInner v v = 0 := by
    dsimp [v]; rw [minkowskiInner_sub_right, minkowskiInner_smul_right, hvv₂, hvv₁]; ring
  have hv₂_eq : v₂ = c • v₁ :=
    sub_eq_zero.mp (eq_zero_of_mem_hyperbolicPlane_orthogonal hp_hyp hpv hvv)
  have hc_nonneg : 0 ≤ c := by
    have h3 := h_half (-v₁) (by rw [minkowskiInner_neg_right, hpv₁, neg_zero])
      (by rw [minkowskiInner_neg_left, isSpacelikeUnit21_iff.mp hv₁]; norm_num)
    rw [minkowskiInner_neg_left, minkowskiInner_comm v₁ v₂] at h3
    dsimp [c]; linarith
  have hc_sq : c ^ 2 = 1 := by
    have h1 : minkowskiInner v₂ v₂ = 1 := isSpacelikeUnit21_iff.mp hv₂
    rw [hv₂_eq, minkowskiInner_smul_left, minkowskiInner_smul_right,
      isSpacelikeUnit21_iff.mp hv₁] at h1
    linarith
  have hc_one : c = 1 := by nlinarith
  rw [hv₂_eq, hc_one, one_smul]

private lemma congruent_imp_sameAngles {T T' : GeneralizedHyperbolicTriangle}
    (h : T.Congruent T') : T.SameAngles T' := by
  rcases h with ⟨A, ⟨hA_inner, hA_hyp⟩, hA_set⟩
  let f : Fin 3 → Minkowski21 := fun i ↦ A (T.e i)
  have hf_unit : ∀ i : Fin 3, IsSpacelikeUnit21 (f i) := fun i ↦ by
    rw [isSpacelikeUnit21_iff, hA_inner]; exact T.spacelike_unit i
  have hA_mem_hyp : ∀ x : Minkowski21, x ∈ hyperbolicPlane → A x ∈ hyperbolicPlane := fun x hx ↦ by
    rw [← hA_hyp]; exact ⟨x, hx, rfl⟩
  have h_tri_eq : triangleSet f = triangleSet T'.e := by
    change triangleSet f = T'.set; rw [← hA_set]
    ext y
    constructor
    · intro hy
      rw [mem_triangleSet_iff] at hy
      have hy_mem : y ∈ A '' hyperbolicPlane := by rw [hA_hyp]; exact hy.1
      rcases hy_mem with ⟨x, hx, rfl⟩
      refine ⟨x, ?_, rfl⟩
      rw [mem_triangleSet_iff]
      exact ⟨hx, fun i ↦ by rw [← hA_inner]; exact hy.2 i⟩
    · rintro ⟨x, hx, rfl⟩
      rw [mem_triangleSet_iff] at hx ⊢
      exact ⟨hA_mem_hyp x hx.1, fun i ↦ by rw [hA_inner]; exact hx.2 i⟩
  rcases exists_interior_point_strict T with ⟨x₀, hx₀_hyp, hx₀_neg⟩
  let x₁ : Minkowski21 := A x₀
  have hx₁_hyp : x₁ ∈ hyperbolicPlane := hA_mem_hyp x₀ hx₀_hyp
  have hx₁_neg : ∀ k : Fin 3, minkowskiInner x₁ (f k) < 0 := fun k ↦ by
    rw [hA_inner]; exact hx₀_neg k
  have h_match : ∀ i : Fin 3, ∃ j : Fin 3, T'.e j = f i := by
    intro i
    rcases exists_essential_point T i with ⟨y_i, hy_i_hyp, hy_i_pos, hy_i_le⟩
    obtain ⟨p_i, hp_hyp, hp_fi, hp_fk⟩ := exists_boundary_point_on_side i hx₁_hyp hx₁_neg
      (hA_mem_hyp y_i hy_i_hyp) (by rw [hA_inner]; exact hy_i_pos)
      (fun k hk ↦ by rw [hA_inner]; exact hy_i_le k hk)
    have hp_mem_T' : p_i ∈ triangleSet T'.e := by
      rw [← h_tri_eq, mem_triangleSet_iff]
      refine ⟨hp_hyp, fun k ↦ ?_⟩
      by_cases hki : k = i
      · rw [hki, hp_fi]
      · exact (hp_fk k hki).le
    rw [mem_triangleSet_iff] at hp_mem_T'
    have h_exists_j : ∃ j : Fin 3, minkowskiInner p_i (T'.e j) = 0 := by
      by_contra h_no_j
      push Not at h_no_j
      have h_all_neg : ∀ m ∈ (Finset.univ : Finset (Fin 3)), minkowskiInner p_i (T'.e m) < 0 :=
        fun m _ ↦ lt_of_le_of_ne (hp_mem_T'.2 m) (h_no_j m)
      rcases exists_hypCurve_step hp_hyp hp_fi (hf_unit i) h_all_neg with
        ⟨step_t, hstep_t_pos, hγ_hyp, hγ_neg⟩
      have hγ_mem : hypCurve p_i (f i) step_t ∈ triangleSet f := by
        rw [h_tri_eq, mem_triangleSet_iff]
        exact ⟨hγ_hyp, fun m ↦ (hγ_neg m (Finset.mem_univ m)).le⟩
      rw [mem_triangleSet_iff] at hγ_mem
      have h_le : minkowskiInner (hypCurve p_i (f i) step_t) (f i) ≤ 0 := hγ_mem.2 i
      rw [minkowskiInner_hypCurve_left, hp_fi, isSpacelikeUnit21_iff.mp (hf_unit i)] at h_le
      linarith [sinh_pos_iff.mpr hstep_t_pos]
    rcases h_exists_j with ⟨j, hp_ej⟩
    refine ⟨j, normal_eq_of_boundary_halfspace hp_hyp (hf_unit i) (T'.spacelike_unit j)
      hp_fi hp_ej fun u hpu hufi ↦ ?_⟩
    by_cases hu : u = 0
    · rw [hu, minkowskiInner_zero_left]
    · have huu_pos := minkowskiInner_self_pos_of_mem_hyperbolicPlane_orthogonal hp_hyp hpu hu
      let α : ℝ := Real.sqrt (minkowskiInner u u)
      have hα_pos : 0 < α := Real.sqrt_pos.mpr huu_pos
      have hα_inv_pos : 0 < α⁻¹ := inv_pos.mpr hα_pos
      let u_hat : Minkowski21 := α⁻¹ • u
      have hpu_hat : minkowskiInner p_i u_hat = 0 := by
        dsimp [u_hat]; rw [minkowskiInner_smul_right, hpu, mul_zero]
      have hu_hat_unit : IsSpacelikeUnit21 u_hat := by
        rw [isSpacelikeUnit21_iff]; dsimp [u_hat]
        rw [minkowskiInner_smul_left, minkowskiInner_smul_right]
        dsimp [α]
        have hsq : Real.sqrt (minkowskiInner u u) ^ 2 = minkowskiInner u u :=
          Real.sq_sqrt huu_pos.le
        have hne : Real.sqrt (minkowskiInner u u) ≠ 0 := hα_pos.ne'
        field_simp; linarith
      have hS_neg : ∀ k ∈ (Finset.univ.erase i : Finset (Fin 3)),
          minkowskiInner p_i (f k) < 0 := fun k hk ↦ hp_fk k (Finset.ne_of_mem_erase hk)
      rcases exists_hypCurve_step hp_hyp hpu_hat hu_hat_unit hS_neg with
        ⟨step_t, hstep_t_pos, hγ_hyp, hγ_S⟩
      have hγ_mem : hypCurve p_i u_hat step_t ∈ triangleSet T'.e := by
        rw [← h_tri_eq, mem_triangleSet_iff]
        refine ⟨hγ_hyp, fun k ↦ ?_⟩
        by_cases hki : k = i
        · rw [hki, minkowskiInner_hypCurve_left, hp_fi]
          dsimp [u_hat]; rw [minkowskiInner_smul_left]
          nlinarith [mul_pos (sinh_pos_iff.mpr hstep_t_pos) hα_inv_pos]
        · exact (hγ_S k (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)).le
      rw [mem_triangleSet_iff] at hγ_mem
      have h_le : minkowskiInner (hypCurve p_i u_hat step_t) (T'.e j) ≤ 0 := hγ_mem.2 j
      rw [minkowskiInner_hypCurve_left, hp_ej] at h_le
      dsimp [u_hat] at h_le
      rw [minkowskiInner_smul_left] at h_le
      nlinarith [mul_pos (sinh_pos_iff.mpr hstep_t_pos) hα_inv_pos]
  choose g hg using h_match
  have hf_inj : Function.Injective f := fun i₁ i₂ h12 ↦
    T.linearIndependent_normals.injective (A.injective h12)
  have hg_inj : Function.Injective g := fun i₁ i₂ hg12 ↦
    hf_inj (by rw [← hg i₁, ← hg i₂, hg12])
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  exact ⟨σ, fun i j ↦ by
    have hσi : T'.e (σ i) = A (T.e i) := hg i
    have hσj : T'.e (σ j) = A (T.e j) := hg j
    rw [hσi, hσj, hA_inner]⟩

/-- **Congruence of generalized hyperbolic triangles.**
Two generalized hyperbolic triangles in $\mathbb{H}^2$ are $O^+(2,1)$-congruent if and only if
they have the same angles (equivalently, the same Lorentz Gram matrix of outward unit normals up
to permutation). -/
theorem GeneralizedHyperbolicTriangle.congruent_iff_sameAngles
    (T T' : GeneralizedHyperbolicTriangle) : T.Congruent T' ↔ T.SameAngles T' :=
  ⟨congruent_imp_sameAngles, sameAngles_imp_congruent⟩

/-- Reflexivity of `GeneralizedHyperbolicTriangle.SameAngles`. -/
theorem GeneralizedHyperbolicTriangle.SameAngles.refl (T : GeneralizedHyperbolicTriangle) :
    T.SameAngles T :=
  ⟨Equiv.refl _, fun _ _ ↦ rfl⟩

/-- Symmetry of `GeneralizedHyperbolicTriangle.SameAngles`. -/
theorem GeneralizedHyperbolicTriangle.SameAngles.symm {T T' : GeneralizedHyperbolicTriangle}
    (h : T.SameAngles T') : T'.SameAngles T := by
  rcases h with ⟨σ, hσ⟩
  exact ⟨σ.symm, fun i j ↦ by simpa using (hσ (σ.symm i) (σ.symm j)).symm⟩

/-- Transitivity of `GeneralizedHyperbolicTriangle.SameAngles`. -/
theorem GeneralizedHyperbolicTriangle.SameAngles.trans {T₁ T₂ T₃ : GeneralizedHyperbolicTriangle}
    (h₁₂ : T₁.SameAngles T₂) (h₂₃ : T₂.SameAngles T₃) : T₁.SameAngles T₃ := by
  rcases h₁₂ with ⟨σ₁, h₁⟩
  rcases h₂₃ with ⟨σ₂, h₂⟩
  exact ⟨σ₁.trans σ₂, fun i j ↦ (h₁ i j).trans (h₂ (σ₁ i) (σ₁ j))⟩

/-- Reflexivity of `GeneralizedHyperbolicTriangle.Congruent`. -/
theorem GeneralizedHyperbolicTriangle.Congruent.refl (T : GeneralizedHyperbolicTriangle) :
    T.Congruent T :=
  (T.congruent_iff_sameAngles T).mpr (SameAngles.refl T)

/-- Symmetry of `GeneralizedHyperbolicTriangle.Congruent`. -/
theorem GeneralizedHyperbolicTriangle.Congruent.symm {T T' : GeneralizedHyperbolicTriangle}
    (h : T.Congruent T') : T'.Congruent T :=
  (T'.congruent_iff_sameAngles T).mpr ((T.congruent_iff_sameAngles T').mp h).symm

/-- Transitivity of `GeneralizedHyperbolicTriangle.Congruent`. -/
theorem GeneralizedHyperbolicTriangle.Congruent.trans {T₁ T₂ T₃ : GeneralizedHyperbolicTriangle}
    (h₁₂ : T₁.Congruent T₂) (h₂₃ : T₂.Congruent T₃) : T₁.Congruent T₃ :=
  (T₁.congruent_iff_sameAngles T₃).mpr
    (((T₁.congruent_iff_sameAngles T₂).mp h₁₂).trans ((T₂.congruent_iff_sameAngles T₃).mp h₂₃))

/-! ### Ordinary hyperbolic triangle congruence on `TauCeti.hyperboloid` -/

/-- The vertex vectors of any noncollinear triple `(p, q, r)` on `TauCeti.hyperboloid E` are
linearly independent in `ℝ × E`. -/
theorem linearIndependent_of_isNoncollinearTriple
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p q r : hyperboloid E} (hnc : IsNoncollinearTriple p q r) :
    LinearIndependent ℝ ![(p : ℝ × E), (q : ℝ × E), (r : ℝ × E)] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
  have hproj : g 1 • tangentProjection p q + g 2 • tangentProjection p r = 0 := by
    have h := congrArg (tangentProjection p) hg
    simp only [map_add, map_smul, map_zero, tangentProjection_self, smul_zero, zero_add] at h
    exact h
  have hsin_pos : 0 < sin (hyperboloidAngle p q r) :=
    sin_hyperboloidAngle_pos_of_isNoncollinearTriple hnc
  have hcos_sq_lt : hyperboloidCosAngle p q r ^ 2 < 1 := by
    have htrig := sin_sq_add_cos_sq (hyperboloidAngle p q r)
    rw [cos_hyperboloidAngle] at htrig
    nlinarith [sq_pos_of_pos hsin_pos]
  have hsq : 0 < sinh (hyperboloidDist p q) :=
    sinh_pos_iff.mpr ((hyperboloidDist_pos_iff p q).mpr (ne_of_isNoncollinearTriple_pq hnc))
  have hsr : 0 < sinh (hyperboloidDist p r) :=
    sinh_pos_iff.mpr ((hyperboloidDist_pos_iff p r).mpr (ne_of_isNoncollinearTriple_pr hnc))
  have hg2 : g 2 = 0 := by
    by_contra h2
    have htr :
        (tangentProjection p r : ℝ × E) = (-(g 1 / g 2)) • (tangentProjection p q : ℝ × E) := by
      have h0 :
          g 2 • (tangentProjection p r : ℝ × E) = (-g 1) • (tangentProjection p q : ℝ × E) := by
        have h' := congrArg Subtype.val hproj
        simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero] at h'
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_right h'
      calc (tangentProjection p r : ℝ × E)
          = (g 2)⁻¹ • (g 2 • (tangentProjection p r : ℝ × E)) := by
            rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
        _ = (g 2)⁻¹ • ((-g 1) • (tangentProjection p q : ℝ × E)) := by rw [h0]
        _ = (-(g 1 / g 2)) • (tangentProjection p q : ℝ × E) := by
            rw [smul_smul]; congr 1; ring
    have hqq : lorentzForm (tangentProjection p q : ℝ × E) (tangentProjection p q : ℝ × E) =
        sinh (hyperboloidDist p q) ^ 2 := lorentzForm_tangentProjection_self_eq_sinh_sq p q
    have hrr : lorentzForm (tangentProjection p r : ℝ × E) (tangentProjection p r : ℝ × E) =
        sinh (hyperboloidDist p r) ^ 2 := lorentzForm_tangentProjection_self_eq_sinh_sq p r
    have hqr : lorentzForm (tangentProjection p q : ℝ × E) (tangentProjection p r : ℝ × E) =
        (-(g 1 / g 2)) * sinh (hyperboloidDist p q) ^ 2 := by
      rw [htr, map_smul, smul_eq_mul, hqq]
    have hrr' : sinh (hyperboloidDist p r) ^ 2 =
        (-(g 1 / g 2)) ^ 2 * sinh (hyperboloidDist p q) ^ 2 := by
      rw [← hrr, htr, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, hqq]
      ring
    have hg1_ne : g 1 ≠ 0 := fun h1 ↦ by
      rw [h1, zero_div, neg_zero, zero_pow two_ne_zero, zero_mul] at hrr'
      nlinarith [sq_pos_of_pos hsr]
    have hcos_sq : hyperboloidCosAngle p q r ^ 2 = 1 := by
      rw [hyperboloidCosAngle_def, hqr, div_pow, mul_pow, mul_pow, hrr']
      have hden : sinh (hyperboloidDist p q) ^ 2 * ((-(g 1 / g 2)) ^ 2 *
          sinh (hyperboloidDist p q) ^ 2) ≠ 0 := by
        rw [← hrr']; positivity
      field_simp [hg1_ne, h2]
    linarith
  have hg1 : g 1 = 0 := by
    rw [hg2, zero_smul, add_zero] at hproj
    have hval := congrArg (fun v : tangent p ↦ lorentzForm (v : ℝ × E) (v : ℝ × E)) hproj
    simp only [Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero, map_zero,
      map_smul, smul_apply, smul_eq_mul,
      lorentzForm_tangentProjection_self_eq_sinh_sq] at hval
    have hprod : g 1 ^ 2 * sinh (hyperboloidDist p q) ^ 2 = 0 := by linarith
    have hsq0 : g 1 ^ 2 = 0 := (mul_eq_zero.mp hprod).resolve_right (sq_pos_of_pos hsq).ne'
    exact sq_eq_zero_iff.mp hsq0
  have hg0 : g 0 = 0 := by
    rw [hg1, hg2, zero_smul, zero_smul, add_zero, add_zero] at hg
    have hval := congrArg (fun v : ℝ × E ↦ lorentzForm v v) hg
    simp only [map_smul, smul_apply, smul_eq_mul, map_zero,
      lorentzForm_self_eq_neg_one] at hval
    nlinarith
  fin_cases i <;> assumption

private lemma lorentzForm_lt_zero_of_mem_futureCone
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : ℝ × E} (hu : u ∈ futureCone E) (hv : v ∈ futureCone E) :
    lorentzForm u v < 0 := by
  rw [mem_futureCone] at hu hv
  rw [lorentzForm_apply]
  have hcs : inner ℝ u.2 v.2 ≤ ‖u.2‖ * ‖v.2‖ := real_inner_le_norm u.2 v.2
  have hmul : ‖u.2‖ * ‖v.2‖ < u.1 * v.1 := by
    nlinarith [norm_nonneg u.2, norm_nonneg v.2]
  linarith

private lemma mapsTo_futureCone_of_lorentzForm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : (ℝ × E) →L[ℝ] ℝ × E)
    (hL : ∀ u v, lorentzForm (L u) (L v) = lorentzForm u v)
    {p : hyperboloid E} (hLp : L p.val ∈ futureCone E) :
    MapsTo L (futureCone E) (futureCone E) := by
  intro v hv
  have hq : minkowskiNormSq (L v) = minkowskiNormSq v := by
    have := hL v v
    rw [lorentzForm_apply, lorentzForm_apply, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq] at this
    rw [minkowskiNormSq_def, minkowskiNormSq_def]
    linarith
  have hpos : 0 < minkowskiNormSq (L v) := hq ▸ minkowskiNormSq_pos hv
  rw [minkowskiNormSq_def] at hpos
  rw [mem_futureCone]
  by_contra hnot
  push Not at hnot
  have hneg : ‖(-L v).2‖ < (-L v).1 := by
    simp only [Prod.snd_neg, norm_neg, Prod.fst_neg]
    nlinarith [norm_nonneg (L v).2]
  have h1 : lorentzForm (-L v) (L p.val) < 0 :=
    lorentzForm_lt_zero_of_mem_futureCone (mem_futureCone.mpr hneg) hLp
  have h2 : lorentzForm v p.val < 0 :=
    lorentzForm_lt_zero_of_mem_futureCone hv (hyperboloid_subset_futureCone p.property)
  rw [map_neg, neg_apply, hL] at h1
  linarith

/-- **Full Lorentz-isometric congruence of ordinary hyperbolic triangles from angles.**
Two noncollinear hyperbolic triangles `(p, q, r)` and `(p', q', r')` on
`TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2))` have equal corresponding interior angles if and
only if there exists an orthochronous Lorentz linear isometry `L` mapping `(p, q, r)` to
`(p', q', r')`. -/
theorem hyperboloid_triangle_congruent_iff_same_angles
    {p q r p' q' r' : hyperboloid (EuclideanSpace ℝ (Fin 2))}
    (h : IsNoncollinearTriple p q r) (h' : IsNoncollinearTriple p' q' r') :
    (∃ (L : (ℝ × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2))
        (hq : ∀ v, minkowskiNormSq (L v) = minkowskiNormSq v)
        (hL : MapsTo L (futureCone (EuclideanSpace ℝ (Fin 2)))
          (futureCone (EuclideanSpace ℝ (Fin 2)))),
        hyperboloidMap hq hL p = p' ∧
        hyperboloidMap hq hL q = q' ∧
        hyperboloidMap hq hL r = r') ↔
      hyperboloidAngle p q r = hyperboloidAngle p' q' r' ∧
      hyperboloidAngle q r p = hyperboloidAngle q' r' p' ∧
      hyperboloidAngle r p q = hyperboloidAngle r' p' q' := by
  constructor
  · rintro ⟨L, hq, hL, hp, hq', hr⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← hp, ← hq', ← hr, hyperboloidAngle_hyperboloidMap]
    · rw [← hp, ← hq', ← hr, hyperboloidAngle_hyperboloidMap]
    · rw [← hp, ← hq', ← hr, hyperboloidAngle_hyperboloidMap]
  · rintro ⟨hα, hβ, hγ⟩
    obtain ⟨hqr, hpr, hpq⟩ := hyperboloidDist_eq_of_hyperboloidAngle_eq h h' hα hβ hγ
    let V := ℝ × EuclideanSpace ℝ (Fin 2)
    have hli : LinearIndependent ℝ ![(p : V), (q : V), (r : V)] :=
      linearIndependent_of_isNoncollinearTriple h
    have hli' : LinearIndependent ℝ ![(p' : V), (q' : V), (r' : V)] :=
      linearIndependent_of_isNoncollinearTriple h'
    have hcard : Fintype.card (Fin 3) = Module.finrank ℝ V := by
      simp only [V, Fintype.card_fin, Module.finrank_prod, Module.finrank_self,
        finrank_euclideanSpace_fin]
    let b : Module.Basis (Fin 3) ℝ V := basisOfLinearIndependentOfCardEqFinrank hli hcard
    let b' : Module.Basis (Fin 3) ℝ V := basisOfLinearIndependentOfCardEqFinrank hli' hcard
    let eL : V ≃ₗ[ℝ] V := b.equiv b' (Equiv.refl (Fin 3))
    let L : V →L[ℝ] V := eL.toLinearMap.toContinuousLinearMap
    have hLb : ∀ i : Fin 3, L (b i) = b' i := fun i ↦ by
      simp [L, eL]
    have hLp : L p.val = p'.val := by simpa [b, b'] using hLb 0
    have hLq : L q.val = q'.val := by simpa [b, b'] using hLb 1
    have hLr : L r.val = r'.val := by simpa [b, b'] using hLb 2
    have hgram_eq : ∀ i j : Fin 3, lorentzForm (b' i) (b' j) = lorentzForm (b i) (b j) := by
      have hl_eq : ∀ u v : hyperboloid (EuclideanSpace ℝ (Fin 2)),
          ∀ u' v' : hyperboloid (EuclideanSpace ℝ (Fin 2)),
          hyperboloidDist u v = hyperboloidDist u' v' →
          lorentzForm (u' : V) (v' : V) = lorentzForm (u : V) (v : V) := fun u v u' v' hd ↦ by
        have h1 := cosh_hyperboloidDist u v
        have h2 := cosh_hyperboloidDist u' v'
        rw [hd] at h1; linarith
      intro i j
      fin_cases i <;> fin_cases j
      · simpa [b, b'] using hl_eq p p p' p' (by simp)
      · simpa [b, b'] using hl_eq p q p' q' hpq
      · simpa [b, b'] using hl_eq p r p' r' hpr
      · simpa [b, b'] using hl_eq q p q' p' (by rw [hyperboloidDist_comm q p,
          hyperboloidDist_comm q' p', hpq])
      · simpa [b, b'] using hl_eq q q q' q' (by simp)
      · simpa [b, b'] using hl_eq q r q' r' hqr
      · simpa [b, b'] using hl_eq r p r' p' (by rw [hyperboloidDist_comm r p,
          hyperboloidDist_comm r' p', hpr])
      · simpa [b, b'] using hl_eq r q r' q' (by rw [hyperboloidDist_comm r q,
          hyperboloidDist_comm r' q', hqr])
      · simpa [b, b'] using hl_eq r r r' r' (by simp)
    have hL_form : ∀ u v : V, lorentzForm (L u) (L v) = lorentzForm u v := by
      intro u v
      conv_lhs => rw [← b.sum_repr u, ← b.sum_repr v]
      conv_rhs => rw [← b.sum_repr u, ← b.sum_repr v]
      simp only [map_sum, map_smul, FunLike.coe_sum, smul_apply,
        Finset.sum_apply, smul_eq_mul, hLb, hgram_eq]
    have hq : ∀ v : V, minkowskiNormSq (L v) = minkowskiNormSq v := fun v ↦ by
      have hvv := hL_form v v
      rw [lorentzForm_apply, lorentzForm_apply, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq] at hvv
      rw [minkowskiNormSq_def, minkowskiNormSq_def]
      linarith
    have hL_cone : MapsTo L (futureCone (EuclideanSpace ℝ (Fin 2)))
        (futureCone (EuclideanSpace ℝ (Fin 2))) :=
      mapsTo_futureCone_of_lorentzForm L hL_form
        (by rw [hLp]; exact hyperboloid_subset_futureCone p'.property)
    refine ⟨L, hq, hL_cone, ?_, ?_, ?_⟩
    · exact Subtype.ext (by rw [coe_hyperboloidMap_apply]; exact hLp)
    · exact Subtype.ext (by rw [coe_hyperboloidMap_apply]; exact hLq)
    · exact Subtype.ext (by rw [coe_hyperboloidMap_apply]; exact hLr)

/-! ### Explicit positive and negative witnesses -/

private lemma continuous_minkowskiInner_right (w : Minkowski21) :
    Continuous (fun x : Minkowski21 ↦ minkowskiInner x w) := by
  simp only [minkowskiInner_def]
  have h0 : Continuous (fun x : Minkowski21 ↦ x 0) := continuous_apply 0
  have h1 : Continuous (fun x : Minkowski21 ↦ x 1) := continuous_apply 1
  have h2 : Continuous (fun x : Minkowski21 ↦ x 2) := continuous_apply 2
  exact (((h0.mul continuous_const).neg).add (h1.mul continuous_const)).add
    (h2.mul continuous_const)

private lemma nonempty_interior_of_strict {e : Fin 3 → Minkowski21}
    {x₀ : Minkowski21} (hx₀ : x₀ ∈ hyperbolicPlane)
    (hstrict : ∀ i : Fin 3, minkowskiInner x₀ (e i) < 0) :
    (interior (Subtype.val ⁻¹' triangleSet e : Set hyperbolicPlane)).Nonempty := by
  let U : Set hyperbolicPlane := ⋂ i : Fin 3, {x : hyperbolicPlane | minkowskiInner x.val (e i) < 0}
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦
    isOpen_lt ((continuous_minkowskiInner_right (e i)).comp continuous_subtypeVal) continuous_const
  have hU_sub : U ⊆ Subtype.val ⁻¹' triangleSet e := fun x hx ↦ by
    rw [Set.mem_preimage, mem_triangleSet_iff]
    refine ⟨x.property, fun i ↦ ?_⟩
    simp only [U, Set.mem_iInter, Set.mem_ofPred] at hx
    exact (hx i).le
  have hx₀_U : (⟨x₀, hx₀⟩ : hyperbolicPlane) ∈ U := by
    simp only [U, Set.mem_iInter, Set.mem_ofPred]
    exact hstrict
  exact ⟨⟨x₀, hx₀⟩, mem_interior.mpr ⟨U, hU_sub, hU_open, hx₀_U⟩⟩

private lemma essential_of_witness {e : Fin 3 → Minkowski21} (i : Fin 3)
    {y : Minkowski21} (hy : y ∈ hyperbolicPlane) (hpos : 0 < minkowskiInner y (e i))
    (hle : ∀ j : Fin 3, j ≠ i → minkowskiInner y (e j) ≤ 0) :
    triangleSet e ⊂ ⋂ (j : Fin 3) (_ : j ≠ i), halfPlane (e j) := by
  rw [Set.ssubset_iff_subset_ne]
  refine ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
  · rw [mem_triangleSet_iff] at hx
    simp only [Set.mem_iInter, mem_halfPlane_iff]
    exact fun j _ ↦ ⟨hx.1, hx.2 j⟩
  · have hy_rhs : y ∈ ⋂ (j : Fin 3) (_ : j ≠ i), halfPlane (e j) := by
      simp only [Set.mem_iInter, mem_halfPlane_iff]
      exact fun j hj ↦ ⟨hy, hle j hj⟩
    rw [← heq, mem_triangleSet_iff] at hy_rhs
    linarith [hy_rhs.2 i]

/-- First concrete generalized hyperbolic triangle with rational outward normals
`![1, 1, 1]`, `![1, -1, 1]`, and `![3 / 4, 0, -5 / 4]`. -/
@[expose] noncomputable def sampleTriangle₁ : GeneralizedHyperbolicTriangle where
  e := ![![1, 1, 1], ![1, -1, 1], ![3 / 4, 0, -5 / 4]]
  spacelike_unit i := by
    fin_cases i <;> (rw [isSpacelikeUnit21_iff, minkowskiInner_def]; norm_num)
  nonempty_interior := by
    exact nonempty_interior_of_strict (x₀ := ![1, 0, 0])
      (by rw [mem_hyperbolicPlane_iff, minkowskiInner_def]; norm_num)
      (fun i ↦ by fin_cases i <;> (rw [minkowskiInner_def]; norm_num))
  essential i := by
    fin_cases i
    · exact essential_of_witness 0 (y := ![3, 2, 2])
        (by rw [mem_hyperbolicPlane_iff, minkowskiInner_def]; norm_num)
        (by rw [minkowskiInner_def]; norm_num)
        (fun j hj ↦ by
          fin_cases j <;> first | exact absurd rfl hj | (rw [minkowskiInner_def]; norm_num))
    · exact essential_of_witness 1 (y := ![3, -2, 2])
        (by rw [mem_hyperbolicPlane_iff, minkowskiInner_def]; norm_num)
        (by rw [minkowskiInner_def]; norm_num)
        (fun j hj ↦ by
          fin_cases j <;> first | exact absurd rfl hj | (rw [minkowskiInner_def]; norm_num))
    · exact essential_of_witness 2 (y := ![5 / 3, 0, -4 / 3])
        (by rw [mem_hyperbolicPlane_iff, minkowskiInner_def]; norm_num)
        (by rw [minkowskiInner_def]; norm_num)
        (fun j hj ↦ by
          fin_cases j <;> first | exact absurd rfl hj | (rw [minkowskiInner_def]; norm_num))

/-- Explicit outward normals of `sampleTriangle₁`. -/
@[simp] theorem sampleTriangle₁_e :
    sampleTriangle₁.e = ![![1, 1, 1], ![1, -1, 1], ![3 / 4, 0, -5 / 4]] := rfl

/-- Reflected copy of `sampleTriangle₁` obtained by swapping its first two normals. -/
@[expose] noncomputable def sampleTriangle₁Reflected : GeneralizedHyperbolicTriangle where
  e := ![![1, -1, 1], ![1, 1, 1], ![3 / 4, 0, -5 / 4]]
  spacelike_unit i := by
    fin_cases i <;> (rw [isSpacelikeUnit21_iff, minkowskiInner_def]; norm_num)
  nonempty_interior := by
    exact nonempty_interior_of_strict (x₀ := ![1, 0, 0])
      (by rw [mem_hyperbolicPlane_iff, minkowskiInner_def]; norm_num)
      (fun i ↦ by fin_cases i <;> (rw [minkowskiInner_def]; norm_num))
  essential i := by
    fin_cases i
    · exact essential_of_witness 0 (y := ![3, -2, 2])
        (by rw [mem_hyperbolicPlane_iff, minkowskiInner_def]; norm_num)
        (by rw [minkowskiInner_def]; norm_num)
        (fun j hj ↦ by
          fin_cases j <;> first | exact absurd rfl hj | (rw [minkowskiInner_def]; norm_num))
    · exact essential_of_witness 1 (y := ![3, 2, 2])
        (by rw [mem_hyperbolicPlane_iff, minkowskiInner_def]; norm_num)
        (by rw [minkowskiInner_def]; norm_num)
        (fun j hj ↦ by
          fin_cases j <;> first | exact absurd rfl hj | (rw [minkowskiInner_def]; norm_num))
    · exact essential_of_witness 2 (y := ![5 / 3, 0, -4 / 3])
        (by rw [mem_hyperbolicPlane_iff, minkowskiInner_def]; norm_num)
        (by rw [minkowskiInner_def]; norm_num)
        (fun j hj ↦ by
          fin_cases j <;> first | exact absurd rfl hj | (rw [minkowskiInner_def]; norm_num))

/-- Explicit outward normals of `sampleTriangle₁Reflected`. -/
@[simp] theorem sampleTriangle₁Reflected_e :
    sampleTriangle₁Reflected.e = ![![1, -1, 1], ![1, 1, 1], ![3 / 4, 0, -5 / 4]] := rfl

/-- Second concrete generalized hyperbolic triangle with distinct Gram matrix, having third
outward normal `![5 / 12, 0, -13 / 12]`. -/
@[expose] noncomputable def sampleTriangle₂ : GeneralizedHyperbolicTriangle where
  e := ![![1, 1, 1], ![1, -1, 1], ![5 / 12, 0, -13 / 12]]
  spacelike_unit i := by
    fin_cases i <;> (rw [isSpacelikeUnit21_iff, minkowskiInner_def]; norm_num)
  nonempty_interior := by
    exact nonempty_interior_of_strict (x₀ := ![1, 0, 0])
      (by rw [mem_hyperbolicPlane_iff, minkowskiInner_def]; norm_num)
      (fun i ↦ by fin_cases i <;> (rw [minkowskiInner_def]; norm_num))
  essential i := by
    fin_cases i
    · exact essential_of_witness 0 (y := ![3, 2, 2])
        (by rw [mem_hyperbolicPlane_iff, minkowskiInner_def]; norm_num)
        (by rw [minkowskiInner_def]; norm_num)
        (fun j hj ↦ by
          fin_cases j <;> first | exact absurd rfl hj | (rw [minkowskiInner_def]; norm_num))
    · exact essential_of_witness 1 (y := ![3, -2, 2])
        (by rw [mem_hyperbolicPlane_iff, minkowskiInner_def]; norm_num)
        (by rw [minkowskiInner_def]; norm_num)
        (fun j hj ↦ by
          fin_cases j <;> first | exact absurd rfl hj | (rw [minkowskiInner_def]; norm_num))
    · exact essential_of_witness 2 (y := ![5 / 3, 0, -4 / 3])
        (by rw [mem_hyperbolicPlane_iff, minkowskiInner_def]; norm_num)
        (by rw [minkowskiInner_def]; norm_num)
        (fun j hj ↦ by
          fin_cases j <;> first | exact absurd rfl hj | (rw [minkowskiInner_def]; norm_num))

/-- Explicit outward normals of `sampleTriangle₂`. -/
@[simp] theorem sampleTriangle₂_e :
    sampleTriangle₂.e = ![![1, 1, 1], ![1, -1, 1], ![5 / 12, 0, -13 / 12]] := rfl

/-- Positive witness: `sampleTriangle₁` and `sampleTriangle₁Reflected` are $O^+(2,1)$-congruent
via swapping the first two bounding half-planes. -/
theorem sampleTriangle₁_congruent_reflected :
    sampleTriangle₁.Congruent sampleTriangle₁Reflected := by
  rw [GeneralizedHyperbolicTriangle.congruent_iff_sameAngles]
  refine ⟨Equiv.swap (0 : Fin 3) 1, fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp [sampleTriangle₁, sampleTriangle₁Reflected, minkowskiInner_def, Equiv.swap_apply_def]

/-- Negative witness: `sampleTriangle₁` and `sampleTriangle₂` are not $O^+(2,1)$-congruent,
because the Gram entry $\langle e_0, e_2 \rangle = -2$ of `sampleTriangle₁` does not appear in
the Gram matrix of `sampleTriangle₂`. -/
theorem not_sampleTriangle₁_congruent_sampleTriangle₂ :
    ¬ sampleTriangle₁.Congruent sampleTriangle₂ := by
  rw [GeneralizedHyperbolicTriangle.congruent_iff_sameAngles]
  rintro ⟨σ, hσ⟩
  have h02 := hσ 0 2
  have hval : minkowskiInner (sampleTriangle₁.e 0) (sampleTriangle₁.e 2) = -2 := by
    simp only [sampleTriangle₁, minkowskiInner_def]; norm_num
  rw [hval] at h02
  generalize ha : σ 0 = a at h02
  generalize hb : σ 2 = b at h02
  fin_cases a <;> fin_cases b <;>
    (simp only [sampleTriangle₂, minkowskiInner_def] at h02; norm_num at h02)

end TauCeti.Hyperboloid
