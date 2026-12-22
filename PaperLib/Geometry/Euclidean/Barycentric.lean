module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.MongePoint

/-!
# Homogeneous Barycentric Coordinates and Geometric Isogonal Conjugation

Homogeneous barycentric coordinates in real affine torsors and real vector spaces, affine-span and
orthogonal-projection coordinate functionals on affinely independent triangles, algebraic and
geometric isogonal conjugation, and barycentric representations and isogonal duality of the
centroid, symmedian point, circumcenter, and orthocenter of a Euclidean triangle.

## Main declarations
* `EuclideanGeometry.baryWeights`, `EuclideanGeometry.baryPoint`,
  `EuclideanGeometry.HasHomogeneousBarycentric`: normalized barycentric weights, homogeneous
  barycentric point, and intrinsic vector-space homogeneous barycentric relation.
* `EuclideanGeometry.triangleSpanBasis`, `EuclideanGeometry.spanBaryCoord`,
  `EuclideanGeometry.triangleOrthProj`, `EuclideanGeometry.orthBaryCoord`,
  `EuclideanGeometry.triangleAffineBasis`: `AffineBasis` and coordinate maps on
  $\mathrm{aff}(A, B, C)$, orthogonal projection and coordinates, and ambient planar basis.
* `EuclideanGeometry.map_baryPoint`, `EuclideanGeometry.baryPoint_eq_baryPoint_iff`,
  `EuclideanGeometry.orthBaryCoord_baryPoint`: affine covariance, projective uniqueness, and
  coordinate recovery.
* `EuclideanGeometry.innerFactorA`, `EuclideanGeometry.innerFactorB`,
  `EuclideanGeometry.innerFactorC`, `EuclideanGeometry.algIsogonal`,
  `EuclideanGeometry.paramIsogonalPoint`, `EuclideanGeometry.isogonalConjugate`,
  `EuclideanGeometry.symmedianPoint`, `EuclideanGeometry.baryCircumcenter`,
  `EuclideanGeometry.baryOrthocenter`: vertex inner factors, isogonal maps, and classical centers.
* `EuclideanGeometry.baryCircumcenter_eq_circumcenter`,
  `EuclideanGeometry.baryOrthocenter_eq_orthocenter`,
  `EuclideanGeometry.isogonalConjugate_centroid`,
  `EuclideanGeometry.isogonalConjugate_circumcenter`,
  `EuclideanGeometry.isogonalConjugate_orthocenter`: center bridges and isogonal dualities.

## References

* Stanley Rabinowitz, *Relationships Between Six Excircles*, arXiv:1910.00418 (2019) (source
  licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace

namespace EuclideanGeometry

section AffineBarycentric
/-- Normalized barycentric weight vector
$\omega(u, v, w) = ((u + v + w)^{-1} u, (u + v + w)^{-1} v, (u + v + w)^{-1} w)$ on `Fin 3`. -/
noncomputable def baryWeights (u v w : ℝ) : Fin 3 → ℝ :=
  ![(u + v + w)⁻¹ * u, (u + v + w)⁻¹ * v, (u + v + w)⁻¹ * w]

/-- Definitional unfolding of `EuclideanGeometry.baryWeights`. -/
theorem baryWeights_def (u v w : ℝ) :
    baryWeights u v w = ![(u + v + w)⁻¹ * u, (u + v + w)⁻¹ * v, (u + v + w)⁻¹ * w] := by rfl

/-- Zeroth coordinate of `baryWeights u v w`, equal to `(u + v + w)⁻¹ * u`. -/
@[simp, grind =] theorem baryWeights_zero (u v w : ℝ) :
    baryWeights u v w 0 = (u + v + w)⁻¹ * u := by rfl

/-- First coordinate of `baryWeights u v w`, equal to `(u + v + w)⁻¹ * v`. -/
@[simp, grind =] theorem baryWeights_one (u v w : ℝ) :
    baryWeights u v w 1 = (u + v + w)⁻¹ * v := by rfl

/-- Second coordinate of `baryWeights u v w`, equal to `(u + v + w)⁻¹ * w`. -/
@[simp, grind =] theorem baryWeights_two (u v w : ℝ) :
    baryWeights u v w 2 = (u + v + w)⁻¹ * w := by rfl

/-- Whenever $u + v + w \ne 0$, the normalized weights `baryWeights u v w` sum to $1$. -/
theorem sum_baryWeights {u v w : ℝ} (h : u + v + w ≠ 0) : ∑ i : Fin 3, baryWeights u v w i = 1 := by
  rw [Fin.sum_univ_three, baryWeights_zero, baryWeights_one, baryWeights_two]
  exact (by ring : (u + v + w)⁻¹ * u + (u + v + w)⁻¹ * v + (u + v + w)⁻¹ * w =
    (u + v + w)⁻¹ * (u + v + w)).trans (inv_mul_cancel₀ h)

/-- Nonzero scalar multiplication leaves `baryWeights` invariant on all of $\mathbb{R}^3$. -/
theorem baryWeights_smul {k : ℝ} (hk : k ≠ 0) (u v w : ℝ) :
    baryWeights (k * u) (k * v) (k * w) = baryWeights u v w := by
  have hfactor : k * u + k * v + k * w = k * (u + v + w) := by ring
  have hcancel (x : ℝ) : (k * (u + v + w))⁻¹ * (k * x) = (u + v + w)⁻¹ * x := by
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ hk]
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    baryWeights_zero, baryWeights_one, baryWeights_two, hfactor, hcancel]

section Torsor
variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

/-- Homogeneous barycentric point $\mathrm{bary}_{A, B, C}(u, v, w) \in P$ in a real affine torsor
$P$ over $V$, defined as the affine combination of $(A, B, C)$ with weights `baryWeights u v w`. -/
noncomputable def baryPoint (A B C : P) (u v w : ℝ) : P :=
  (Finset.univ : Finset (Fin 3)).affineCombination ℝ ![A, B, C] (baryWeights u v w)

/-- Definitional affine-combination unfolding of `EuclideanGeometry.baryPoint`. -/
theorem baryPoint_def (A B C : P) (u v w : ℝ) :
    baryPoint A B C u v w =
      (Finset.univ : Finset (Fin 3)).affineCombination ℝ ![A, B, C] (baryWeights u v w) := by rfl

/-- Projective scaling invariance of `baryPoint` for every $k \in \mathbb{R} \setminus \{0\}$. -/
theorem baryPoint_smul (A B C : P) {k : ℝ} (hk : k ≠ 0) (u v w : ℝ) :
    baryPoint A B C (k * u) (k * v) (k * w) = baryPoint A B C u v w := by
  rw [baryPoint_def, baryPoint_def, baryWeights_smul hk]

private theorem baryPoint_piSingle (A B C : P) {u v w : ℝ} {i : Fin 3}
    (hw : baryWeights u v w = Pi.single i (1 : ℝ)) : baryPoint A B C u v w = ![A, B, C] i := by
  rw [baryPoint_def, hw,
    Finset.affineCombination_piSingle ℝ Finset.univ ![A, B, C] (Finset.mem_univ i)]

/-- Evaluating `baryPoint A B C` at homogeneous coordinates `(1, 0, 0)` yields `A`. -/
@[simp, grind =] theorem baryPoint_one_zero_zero (A B C : P) : baryPoint A B C 1 0 0 = A :=
  baryPoint_piSingle A B C (i := 0) (by ext j; fin_cases j <;> simp)

/-- Evaluating `baryPoint A B C` at homogeneous coordinates `(0, 1, 0)` yields `B`. -/
@[simp, grind =] theorem baryPoint_zero_one_zero (A B C : P) : baryPoint A B C 0 1 0 = B :=
  baryPoint_piSingle A B C (i := 1) (by ext j; fin_cases j <;> simp)

/-- Evaluating `baryPoint A B C` at homogeneous coordinates `(0, 0, 1)` yields `C`. -/
@[simp, grind =] theorem baryPoint_zero_zero_one (A B C : P) : baryPoint A B C 0 0 1 = C :=
  baryPoint_piSingle A B C (i := 2) (by ext j; fin_cases j <;> simp)

/-- Evaluating `baryPoint` at $(1, 1, 1)$ yields the affine centroid of $(A, B, C)$. -/
@[simp, grind =] theorem baryPoint_one_one_one (A B C : P) :
    baryPoint A B C 1 1 1 = (Finset.univ : Finset (Fin 3)).centroid ℝ ![A, B, C] := by
  have hw : baryWeights 1 1 1 = Finset.centroidWeights ℝ (Finset.univ : Finset (Fin 3)) := by
    ext i; fin_cases i <;> simp [Finset.centroidWeights] <;> norm_num
  rw [baryPoint_def, hw, ← Finset.centroid_def]

/-- Evaluating `baryPoint` at $(1, 1, 1)$ on an `Affine.Triangle` recovers `T.centroid`. -/
theorem baryPoint_triangle_one_one_one (T : Affine.Triangle ℝ P) :
    baryPoint (T.points 0) (T.points 1) (T.points 2) 1 1 1 = T.centroid := by
  have hp : ![T.points 0, T.points 1, T.points 2] = T.points := by ext i; fin_cases i <;> rfl
  rw [baryPoint_one_one_one, hp, Affine.Simplex.centroid]

/-- Displacement from $O \in P$ to `baryPoint A B C u v w` when $u + v + w \ne 0$. -/
theorem baryPoint_vsub_right (A B C O : P) {u v w : ℝ} (h : u + v + w ≠ 0) :
    baryPoint A B C u v w -ᵥ O =
      ((u + v + w)⁻¹ * u) • (A -ᵥ O) + ((u + v + w)⁻¹ * v) • (B -ᵥ O) +
        ((u + v + w)⁻¹ * w) • (C -ᵥ O) := by
  rw [baryPoint_def,
    Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ (sum_baryWeights h) O,
    vadd_vsub, Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
  simp [add_assoc]

/-- Displacement vector from `baryPoint A B C u v w` to $O \in P$ when $u + v + w \ne 0$. -/
theorem vsub_baryPoint_left (O A B C : P) {u v w : ℝ} (h : u + v + w ≠ 0) :
    O -ᵥ baryPoint A B C u v w =
      ((u + v + w)⁻¹ * u) • (O -ᵥ A) + ((u + v + w)⁻¹ * v) • (O -ᵥ B) +
        ((u + v + w)⁻¹ * w) • (O -ᵥ C) := by
  rw [← neg_vsub_eq_vsub_rev, baryPoint_vsub_right A B C O h]
  have hneg (X : P) : -(X -ᵥ O) = O -ᵥ X := neg_vsub_eq_vsub_rev X O
  rw [neg_add, neg_add, ← smul_neg, ← smul_neg, ← smul_neg, hneg A, hneg B, hneg C]

/-- Displacement vector between two homogeneous barycentric points with nonzero weight sums,
expressed in the basis $(A -_{\mathrm{v}} C, B -_{\mathrm{v}} C)$. -/
theorem baryPoint_vsub_baryPoint (A B C : P) {u₁ v₁ w₁ u₂ v₂ w₂ : ℝ}
    (h₁ : u₁ + v₁ + w₁ ≠ 0) (h₂ : u₂ + v₂ + w₂ ≠ 0) :
    baryPoint A B C u₁ v₁ w₁ -ᵥ baryPoint A B C u₂ v₂ w₂ =
      ((u₁ + v₁ + w₁)⁻¹ * u₁ - (u₂ + v₂ + w₂)⁻¹ * u₂) • (A -ᵥ C) +
        ((u₁ + v₁ + w₁)⁻¹ * v₁ - (u₂ + v₂ + w₂)⁻¹ * v₂) • (B -ᵥ C) := by
  rw [← vsub_sub_vsub_cancel_right (baryPoint A B C u₁ v₁ w₁) (baryPoint A B C u₂ v₂ w₂) C,
    baryPoint_vsub_right A B C C h₁, baryPoint_vsub_right A B C C h₂]
  simp only [vsub_self, smul_zero, add_zero]; module

/-- Displacement vector between two normalized barycentric points ($x_1 + y_1 + z_1 = 1$ and
$x_2 + y_2 + z_2 = 1$) in the basis $(A -_{\mathrm{v}} C, B -_{\mathrm{v}} C)$. -/
theorem baryPoint_vsub_baryPoint_of_sum_eq_one (A B C : P) {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (h₁ : x₁ + y₁ + z₁ = 1) (h₂ : x₂ + y₂ + z₂ = 1) :
    baryPoint A B C x₁ y₁ z₁ -ᵥ baryPoint A B C x₂ y₂ z₂ =
      (x₁ - x₂) • (A -ᵥ C) + (y₁ - y₂) • (B -ᵥ C) := by
  rw [baryPoint_vsub_baryPoint A B C (h₁ ▸ one_ne_zero) (h₂ ▸ one_ne_zero), h₁, h₂]; simp

/-- Whenever $u + v + w \ne 0$, `baryPoint A B C u v w` lies in $\mathrm{aff}(A, B, C)$. -/
theorem baryPoint_mem_affineSpan {A B C : P} {u v w : ℝ} (h : u + v + w ≠ 0) :
    baryPoint A B C u v w ∈ affineSpan ℝ (Set.range ![A, B, C]) := by
  rw [baryPoint_def]; exact affineCombination_mem_affineSpan (sum_baryWeights h) ![A, B, C]

private theorem affineSpan_triangleSubtype_eq_top (A B C : P) :
    affineSpan ℝ (Set.range fun i : Fin 3 ↦
      (⟨![A, B, C] i, subset_affineSpan ℝ _ ⟨i, rfl⟩⟩ :
        affineSpan ℝ (Set.range ![A, B, C]))) = ⊤ := by
  refine eq_top_iff.mpr fun y _ ↦ ?_
  have hy : (y : P) ∈ AffineSubspace.map (affineSpan ℝ (Set.range ![A, B, C])).subtype
      (affineSpan ℝ (Set.range fun i : Fin 3 ↦
        (⟨![A, B, C] i, subset_affineSpan ℝ _ ⟨i, rfl⟩⟩ :
          affineSpan ℝ (Set.range ![A, B, C])))) := by
    rw [AffineSubspace.map_span, ← Set.range_comp]; exact y.property
  rcases hy with ⟨z, hz, hzy⟩; exact Subtype.ext hzy ▸ hz

/-- Canonical `AffineBasis` on the affine span $S_{A, B, C} = \mathrm{aff}(A, B, C)$ of an affinely
independent triple $(A, B, C)$ in a real affine torsor $P$. -/
noncomputable def triangleSpanBasis {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    AffineBasis (Fin 3) ℝ (affineSpan ℝ (Set.range ![A, B, C])) :=
  ⟨fun i ↦ ⟨![A, B, C] i, subset_affineSpan ℝ _ ⟨i, rfl⟩⟩,
    AffineIndependent.of_comp (affineSpan ℝ (Set.range ![A, B, C])).subtype h,
    affineSpan_triangleSubtype_eq_top A B C⟩

/-- Definitional unfolding of the vertex family of `EuclideanGeometry.triangleSpanBasis`. -/
theorem triangleSpanBasis_def {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    ⇑(triangleSpanBasis h) = fun i ↦ ⟨![A, B, C] i, subset_affineSpan ℝ _ ⟨i, rfl⟩⟩ := by rfl

/-- Coercion of the `i`-th vertex of `triangleSpanBasis h` back to `P` is `![A, B, C] i`. -/
@[simp, grind =] theorem coe_triangleSpanBasis_apply {A B C : P}
    (h : AffineIndependent ℝ ![A, B, C]) (i : Fin 3) :
    (triangleSpanBasis h i : P) = ![A, B, C] i := by rfl

/-- Canonical $i$-th affine-span barycentric coordinate functional
$\lambda^S_i \colon \mathrm{aff}(A, B, C) \to^{\mathrm{a}}_{\mathbb{R}} \mathbb{R}$. -/
noncomputable def spanBaryCoord {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) (i : Fin 3) :
    affineSpan ℝ (Set.range ![A, B, C]) →ᵃ[ℝ] ℝ :=
  (triangleSpanBasis h).coord i

/-- Definitional unfolding of `EuclideanGeometry.spanBaryCoord`. -/
theorem spanBaryCoord_def {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) (i : Fin 3) :
    spanBaryCoord h i = (triangleSpanBasis h).coord i := by rfl

/-- Kronecker-delta evaluation of `spanBaryCoord h i` on basis vertex `triangleSpanBasis h j`. -/
@[simp, grind =] theorem spanBaryCoord_triangleSpanBasis {A B C : P}
    (h : AffineIndependent ℝ ![A, B, C]) (i j : Fin 3) :
    spanBaryCoord h i (triangleSpanBasis h j) = if i = j then 1 else 0 := by
  exact (triangleSpanBasis h).coord_apply i j

/-- Evaluation of `spanBaryCoord h i` at vertex `A`. -/
@[simp, grind =] theorem spanBaryCoord_vertex_zero {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    (hA : A ∈ affineSpan ℝ (Set.range ![A, B, C])) (i : Fin 3) :
    spanBaryCoord h i ⟨A, hA⟩ = if i = 0 then 1 else 0 := by
  exact spanBaryCoord_triangleSpanBasis h i 0

/-- Evaluation of `spanBaryCoord h i` at vertex `B`. -/
@[simp, grind =] theorem spanBaryCoord_vertex_one {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    (hB : B ∈ affineSpan ℝ (Set.range ![A, B, C])) (i : Fin 3) :
    spanBaryCoord h i ⟨B, hB⟩ = if i = 1 then 1 else 0 := by
  exact spanBaryCoord_triangleSpanBasis h i 1

/-- Evaluation of `spanBaryCoord h i` at vertex `C`. -/
@[simp, grind =] theorem spanBaryCoord_vertex_two {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    (hC : C ∈ affineSpan ℝ (Set.range ![A, B, C])) (i : Fin 3) :
    spanBaryCoord h i ⟨C, hC⟩ = if i = 2 then 1 else 0 := by
  exact spanBaryCoord_triangleSpanBasis h i 2

/-- Evaluating `spanBaryCoord h i` on `baryPoint A B C u v w` ($u + v + w \ne 0$) recovers
`baryWeights u v w i`. -/
@[simp, grind =] theorem spanBaryCoord_baryPoint {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    {u v w : ℝ} (huvw : u + v + w ≠ 0)
    (hmem : baryPoint A B C u v w ∈ affineSpan ℝ (Set.range ![A, B, C])) (i : Fin 3) :
    spanBaryCoord h i ⟨baryPoint A B C u v w, hmem⟩ = baryWeights u v w i := by
  have hsum := sum_baryWeights huvw
  have hcomb : (⟨baryPoint A B C u v w, hmem⟩ : affineSpan ℝ (Set.range ![A, B, C])) =
      Finset.univ.affineCombination ℝ (triangleSpanBasis h) (baryWeights u v w) := by
    apply Subtype.ext
    exact (baryPoint_def A B C u v w).trans (Finset.map_affineCombination Finset.univ
      (triangleSpanBasis h) (baryWeights u v w) hsum
      (affineSpan ℝ (Set.range ![A, B, C])).subtype).symm
  rw [spanBaryCoord_def, hcomb]
  exact (triangleSpanBasis h).coord_apply_combination_of_mem (Finset.mem_univ i) hsum

/-- The three affine-span barycentric coordinates of any point `X` in `aff(A, B, C)` sum to `1`. -/
@[simp] theorem sum_spanBaryCoord {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    (X : affineSpan ℝ (Set.range ![A, B, C])) : ∑ i : Fin 3, spanBaryCoord h i X = 1 := by
  exact (triangleSpanBasis h).sum_coord_apply_eq_one X

/-- Reconstructing `baryPoint` from `spanBaryCoord` recovers the point `X` in `aff(A, B, C)`. -/
@[simp] theorem baryPoint_spanBaryCoord {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    (X : affineSpan ℝ (Set.range ![A, B, C])) :
    baryPoint A B C
      (spanBaryCoord h 0 X) (spanBaryCoord h 1 X) (spanBaryCoord h 2 X) = (X : P) := by
  have hsum3 : (triangleSpanBasis h).coord 0 X + (triangleSpanBasis h).coord 1 X +
      (triangleSpanBasis h).coord 2 X = 1 := by
    simpa only [Fin.sum_univ_three, spanBaryCoord_def, add_assoc] using sum_spanBaryCoord h X
  have hw : baryWeights (spanBaryCoord h 0 X) (spanBaryCoord h 1 X) (spanBaryCoord h 2 X) =
      fun i ↦ (triangleSpanBasis h).coord i X := by
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      baryWeights_zero, baryWeights_one, baryWeights_two, spanBaryCoord_def, hsum3, inv_one,
      one_mul]
  have hmap := Finset.map_affineCombination Finset.univ (triangleSpanBasis h)
    (fun i ↦ (triangleSpanBasis h).coord i X) ((triangleSpanBasis h).sum_coord_apply_eq_one X)
    (affineSpan ℝ (Set.range ![A, B, C])).subtype
  have hpts : ((affineSpan ℝ (Set.range ![A, B, C])).subtype ∘ ⇑(triangleSpanBasis h)) =
      ![A, B, C] := by ext i; fin_cases i <;> rfl
  rw [hpts] at hmap
  rw [baryPoint_def, hw, ← hmap, (triangleSpanBasis h).affineCombination_coord_eq_self X]; rfl

/-- Projective uniqueness on an affinely independent $(A, B, C)$: for nonzero weight sums, two
`baryPoint`s coincide iff their coordinate triples are proportional by a nonzero scalar. -/
theorem baryPoint_eq_baryPoint_iff {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    {u₁ v₁ w₁ u₂ v₂ w₂ : ℝ} (h₁ : u₁ + v₁ + w₁ ≠ 0) (h₂ : u₂ + v₂ + w₂ ≠ 0) :
    baryPoint A B C u₁ v₁ w₁ = baryPoint A B C u₂ v₂ w₂ ↔
      ∃ k : ℝ, k ≠ 0 ∧ u₁ = k * u₂ ∧ v₁ = k * v₂ ∧ w₁ = k * w₂ := by
  refine ⟨fun heq ↦ ?_, fun ⟨k, hk, hku, hkv, hkw⟩ ↦
    hku ▸ hkv ▸ hkw ▸ baryPoint_smul A B C hk u₂ v₂ w₂⟩
  have hvsub : Finset.univ.weightedVSub ![A, B, C]
      (baryWeights u₁ v₁ w₁ - baryWeights u₂ v₂ w₂) = 0 := by
    rw [← Finset.affineCombination_vsub, ← baryPoint_def, ← baryPoint_def, heq, vsub_self]
  have hsum0 : ∑ i : Fin 3, (baryWeights u₁ v₁ w₁ - baryWeights u₂ v₂ w₂) i = 0 := by
    simp [Finset.sum_sub_distrib, sum_baryWeights h₁, sum_baryWeights h₂]
  have hw (i : Fin 3) : baryWeights u₁ v₁ w₁ i = baryWeights u₂ v₂ w₂ i :=
    sub_eq_zero.mp (h Finset.univ _ hsum0 hvsub i (Finset.mem_univ i))
  have hmul (x₁ x₂ : ℝ) (hx : (u₁ + v₁ + w₁)⁻¹ * x₁ = (u₂ + v₂ + w₂)⁻¹ * x₂) :
      x₁ = (u₁ + v₁ + w₁) * (u₂ + v₂ + w₂)⁻¹ * x₂ := by
    calc x₁ = (u₁ + v₁ + w₁) * ((u₁ + v₁ + w₁)⁻¹ * x₁) := by
          rw [← mul_assoc, mul_inv_cancel₀ h₁, one_mul]
      _ = (u₁ + v₁ + w₁) * (u₂ + v₂ + w₂)⁻¹ * x₂ := by rw [hx, mul_assoc]
  exact ⟨(u₁ + v₁ + w₁) * (u₂ + v₂ + w₂)⁻¹, mul_ne_zero h₁ (inv_ne_zero h₂),
    hmul u₁ u₂ (by simpa only [baryWeights_zero] using hw 0),
    hmul v₁ v₂ (by simpa only [baryWeights_one] using hw 1),
    hmul w₁ w₂ (by simpa only [baryWeights_two] using hw 2)⟩

/-- The explicit vertex triple $(P_0, P_1, P_2)$ of an `Affine.Triangle` is affinely independent. -/
theorem triangle_affineIndependent (T : Affine.Triangle ℝ P) :
    AffineIndependent ℝ ![T.points 0, T.points 1, T.points 2] := by
  have hp : ![T.points 0, T.points 1, T.points 2] = T.points := by ext i; fin_cases i <;> rfl
  exact hp.symm ▸ T.independent

/-- An ordered triple $(A, B, C)$ in a real affine torsor $P$ is affinely independent if and only if
the displacement vectors $(B -_{\mathrm{v}} A, C -_{\mathrm{v}} A)$ are $\mathbb{R}$-linearly
independent. -/
theorem affineIndependent_fin_three_iff_linearIndependent_vsub {A B C : P} :
    AffineIndependent ℝ ![A, B, C] ↔ LinearIndependent ℝ ![B -ᵥ A, C -ᵥ A] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![A, B, C] (0 : Fin 3)]
  let e : {k : Fin 3 // k ≠ 0} ≃ Fin 2 :=
    ⟨fun ⟨k, hk⟩ ↦ k.pred hk, fun j ↦ ⟨j.succ, Fin.succ_ne_zero j⟩,
      fun ⟨k, hk⟩ ↦ Subtype.ext (Fin.succ_pred k hk), fun j ↦ Fin.pred_succ j⟩
  rw [← linearIndependent_equiv e.symm]
  have hcomp : ((fun k : {k : Fin 3 // k ≠ 0} ↦ ![A, B, C] k -ᵥ ![A, B, C] 0) ∘ e.symm) =
      ![B -ᵥ A, C -ᵥ A] := by ext j; fin_cases j <;> rfl
  rw [hcomp]

/-- For any affinely independent triple $(A, B, C)$ in a real affine torsor $P$, the displacement
vectors $(A -_{\mathrm{v}} C, B -_{\mathrm{v}} C)$ are $\mathbb{R}$-linearly independent. -/
theorem linearIndependent_vsub_right_of_affineIndependent {A B C : P}
    (h : AffineIndependent ℝ ![A, B, C]) : LinearIndependent ℝ ![A -ᵥ C, B -ᵥ C] := by
  have hperm : AffineIndependent ℝ ![C, A, B] := by
    let σ : Fin 3 ≃ Fin 3 :=
      ⟨![2, 0, 1], ![1, 2, 0], fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
    have hcomp : ![A, B, C] ∘ σ = ![C, A, B] := by ext i; fin_cases i <;> rfl
    exact hcomp ▸ h.comp_embedding σ.toEmbedding
  exact affineIndependent_fin_three_iff_linearIndependent_vsub.mp hperm
end Torsor

section AffineCovariance
variable {V₁ P₁ V₂ P₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁] [AddTorsor V₁ P₁]
  [AddCommGroup V₂] [Module ℝ V₂] [AddTorsor V₂ P₂]

/-- Every $\mathbb{R}$-affine map $f \colon P_1 \to^{\mathrm{a}}_{\mathbb{R}} P_2$ commutes with
`baryPoint` whenever $u + v + w \ne 0$. -/
theorem map_baryPoint (f : P₁ →ᵃ[ℝ] P₂) (A B C : P₁) {u v w : ℝ} (h : u + v + w ≠ 0) :
    f (baryPoint A B C u v w) = baryPoint (f A) (f B) (f C) u v w := by
  rw [baryPoint_def, baryPoint_def,
    Finset.univ.map_affineCombination ![A, B, C] (baryWeights u v w) (sum_baryWeights h) f]
  have hf : (f ∘ ![A, B, C]) = ![f A, f B, f C] := by ext i; fin_cases i <;> rfl
  rw [hf]
end AffineCovariance

section VectorSpace
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Intrinsic homogeneous barycentric coordinate relation $u + v + w \ne 0 \land
(u + v + w) X = u A + v B + w C$ on a real vector space $V$. -/
def HasHomogeneousBarycentric (A B C X : V) (u v w : ℝ) : Prop :=
  u + v + w ≠ 0 ∧ (u + v + w) • X = u • A + v • B + w • C

/-- Definitional unfolding of `EuclideanGeometry.HasHomogeneousBarycentric`. -/
theorem hasHomogeneousBarycentric_def (A B C X : V) (u v w : ℝ) :
    HasHomogeneousBarycentric A B C X u v w =
      (u + v + w ≠ 0 ∧ (u + v + w) • X = u • A + v • B + w • C) := by rfl

/-- Equivalence unfolding of `EuclideanGeometry.HasHomogeneousBarycentric`. -/
@[simp, grind =] theorem hasHomogeneousBarycentric_iff {A B C X : V} {u v w : ℝ} :
    HasHomogeneousBarycentric A B C X u v w ↔
      u + v + w ≠ 0 ∧ (u + v + w) • X = u • A + v • B + w • C := by rfl

/-- Explicit linear-combination formula for `baryPoint` on $V$ when $u + v + w \ne 0$. -/
theorem baryPoint_eq_linear_combination (A B C : V) {u v w : ℝ} (h : u + v + w ≠ 0) :
    baryPoint A B C u v w =
      ((u + v + w)⁻¹ * u) • A + ((u + v + w)⁻¹ * v) • B + ((u + v + w)⁻¹ * w) • C := by
  simpa using baryPoint_vsub_right A B C (0 : V) h

/-- Clearing the weight-sum denominator of `baryPoint` on $V$ when $u + v + w \ne 0$. -/
theorem smul_baryPoint (A B C : V) {u v w : ℝ} (h : u + v + w ≠ 0) :
    (u + v + w) • baryPoint A B C u v w = u • A + v • B + w • C := by
  rw [baryPoint_eq_linear_combination A B C h, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
  have hcancel (x : ℝ) : (u + v + w) * ((u + v + w)⁻¹ * x) = x := by
    rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]
  rw [hcancel u, hcancel v, hcancel w]

/-- On a real vector space $V$, `HasHomogeneousBarycentric A B C X u v w` holds if and only if
$u + v + w \ne 0$ and $X = \mathrm{bary}_{A, B, C}(u, v, w)$. -/
theorem hasHomogeneousBarycentric_iff_eq_baryPoint {A B C X : V} {u v w : ℝ} :
    HasHomogeneousBarycentric A B C X u v w ↔
      u + v + w ≠ 0 ∧ X = baryPoint A B C u v w := by
  refine ⟨fun ⟨huvw, hsmul⟩ ↦ ⟨huvw, ?_⟩, fun ⟨huvw, hX⟩ ↦ ⟨huvw, hX ▸ smul_baryPoint A B C huvw⟩⟩
  have h1 := congrArg ((u + v + w)⁻¹ • ·) hsmul
  rwa [smul_smul, inv_mul_cancel₀ huvw, one_smul, smul_add, smul_add,
    smul_smul, smul_smul, smul_smul, ← baryPoint_eq_linear_combination A B C huvw] at h1

/-- Nonzero scalar rescaling preserves `HasHomogeneousBarycentric`. -/
theorem HasHomogeneousBarycentric.smul {A B C X : V} {u v w k : ℝ}
    (h : HasHomogeneousBarycentric A B C X u v w) (hk : k ≠ 0) :
    HasHomogeneousBarycentric A B C X (k * u) (k * v) (k * w) := by
  rcases hasHomogeneousBarycentric_iff_eq_baryPoint.mp h with ⟨huvw, rfl⟩
  have hfactor : k * u + k * v + k * w = k * (u + v + w) := by ring
  exact hasHomogeneousBarycentric_iff_eq_baryPoint.mpr
    ⟨hfactor ▸ mul_ne_zero hk huvw, (baryPoint_smul A B C hk u v w).symm⟩

/-- Vector formula $\frac{1}{3}(A + B + C)$ for the affine centroid of $(A, B, C)$ in $V$. -/
theorem centroid_three_eq_smul_add (A B C : V) :
    (Finset.univ : Finset (Fin 3)).centroid ℝ ![A, B, C] = (1 / 3 : ℝ) • (A + B + C) := by
  rw [← baryPoint_one_one_one, baryPoint_eq_linear_combination A B C (by norm_num)]; module
end VectorSpace
end AffineBarycentric

section EuclideanOrthoCoord
section GeneralEuclidean
variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Orthogonal projection $\pi_{A, B, C}(X) \in \mathrm{aff}(A, B, C)$ of $X \in P$ onto the
finite-dimensional affine span of $(A, B, C)$, defined via `Submodule.starProjection`. -/
noncomputable def triangleOrthProj (A B C X : P) : affineSpan ℝ (Set.range ![A, B, C]) :=
  ⟨(affineSpan ℝ (Set.range ![A, B, C])).direction.starProjection (X -ᵥ A) +ᵥ A,
    AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.starProjection_apply_mem _ _) (subset_affineSpan ℝ _ ⟨0, rfl⟩)⟩

/-- Definitional unfolding of the ambient point of `EuclideanGeometry.triangleOrthProj`. -/
theorem triangleOrthProj_def (A B C X : P) :
    (triangleOrthProj A B C X : P) =
      (affineSpan ℝ (Set.range ![A, B, C])).direction.starProjection (X -ᵥ A) +ᵥ A := by rfl

/-- On $\mathrm{aff}(A, B, C)$, `triangleOrthProj A B C` acts as the identity. -/
theorem triangleOrthProj_of_mem_affineSpan (A B C : P)
    {X : P} (hX : X ∈ affineSpan ℝ (Set.range ![A, B, C])) :
    triangleOrthProj A B C X = ⟨X, hX⟩ := by
  have hA : A ∈ affineSpan ℝ (Set.range ![A, B, C]) := subset_affineSpan ℝ _ ⟨0, rfl⟩
  apply Subtype.ext
  rw [triangleOrthProj_def, Submodule.starProjection_eq_self_iff.mpr
    ((affineSpan ℝ (Set.range ![A, B, C])).vsub_mem_direction hX hA), vsub_vadd]

/-- The residual $X -_{\mathrm{v}} \pi_{A, B, C}(X)$ is orthogonal to $\mathrm{aff}(A, B, C)$. -/
theorem vsub_triangleOrthProj_mem_orthogonal (A B C X : P) :
    X -ᵥ (triangleOrthProj A B C X : P) ∈ (affineSpan ℝ (Set.range ![A, B, C])).directionᗮ := by
  rw [triangleOrthProj_def, vsub_vadd_eq_vsub_sub]
  exact Submodule.sub_starProjection_mem_orthogonal _

/-- Orthogonal-projection barycentric coordinate functional
$\mu_i(X) = \lambda^S_i(\pi_{A, B, C}(X))$ relative to an affinely independent $(A, B, C)$. -/
noncomputable def orthBaryCoord {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) (i : Fin 3)
    (X : P) : ℝ :=
  spanBaryCoord h i (triangleOrthProj A B C X)

/-- Definitional unfolding of `EuclideanGeometry.orthBaryCoord`. -/
theorem orthBaryCoord_def {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) (i : Fin 3) (X : P) :
    orthBaryCoord h i X = spanBaryCoord h i (triangleOrthProj A B C X) := by rfl

/-- On $\mathrm{aff}(A, B, C)$, `orthBaryCoord h i` agrees with `spanBaryCoord h i`. -/
theorem orthBaryCoord_of_mem_affineSpan {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    {X : P} (hX : X ∈ affineSpan ℝ (Set.range ![A, B, C])) (i : Fin 3) :
    orthBaryCoord h i X = spanBaryCoord h i ⟨X, hX⟩ := by
  rw [orthBaryCoord_def, triangleOrthProj_of_mem_affineSpan A B C hX]

/-- Orthogonal-projection coordinate recovery: whenever $u + v + w \ne 0$, evaluating
`orthBaryCoord h i` on `baryPoint A B C u v w` recovers `baryWeights u v w i`. -/
@[simp, grind =] theorem orthBaryCoord_baryPoint {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    {u v w : ℝ} (huvw : u + v + w ≠ 0) (i : Fin 3) :
    orthBaryCoord h i (baryPoint A B C u v w) = baryWeights u v w i := by
  have hmem := baryPoint_mem_affineSpan (A := A) (B := B) (C := C) huvw
  rw [orthBaryCoord_of_mem_affineSpan h hmem i, spanBaryCoord_baryPoint h huvw hmem i]

/-- Evaluation of `orthBaryCoord h i` at vertex `A`. -/
@[simp, grind =] theorem orthBaryCoord_vertex_zero {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    (i : Fin 3) : orthBaryCoord h i A = if i = 0 then 1 else 0 := by
  have hA : A ∈ affineSpan ℝ (Set.range ![A, B, C]) := subset_affineSpan ℝ _ ⟨0, rfl⟩
  rw [orthBaryCoord_of_mem_affineSpan h hA i, spanBaryCoord_vertex_zero]

/-- Evaluation of `orthBaryCoord h i` at vertex `B`. -/
@[simp, grind =] theorem orthBaryCoord_vertex_one {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    (i : Fin 3) : orthBaryCoord h i B = if i = 1 then 1 else 0 := by
  have hB : B ∈ affineSpan ℝ (Set.range ![A, B, C]) := subset_affineSpan ℝ _ ⟨1, rfl⟩
  rw [orthBaryCoord_of_mem_affineSpan h hB i, spanBaryCoord_vertex_one]

/-- Evaluation of `orthBaryCoord h i` at vertex `C`. -/
@[simp, grind =] theorem orthBaryCoord_vertex_two {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    (i : Fin 3) : orthBaryCoord h i C = if i = 2 then 1 else 0 := by
  have hC : C ∈ affineSpan ℝ (Set.range ![A, B, C]) := subset_affineSpan ℝ _ ⟨2, rfl⟩
  rw [orthBaryCoord_of_mem_affineSpan h hC i, spanBaryCoord_vertex_two]

/-- For every $X \in P$, the orthogonal-projection coordinates `orthBaryCoord h i X` sum to $1$. -/
@[simp] theorem sum_orthBaryCoord {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) (X : P) :
    ∑ i : Fin 3, orthBaryCoord h i X = 1 := by
  exact sum_spanBaryCoord h (triangleOrthProj A B C X)

/-- Reconstructing `baryPoint` from `orthBaryCoord` recovers $\pi_{A, B, C}(X)$. -/
theorem baryPoint_orthBaryCoord {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) (X : P) :
    baryPoint A B C (orthBaryCoord h 0 X) (orthBaryCoord h 1 X) (orthBaryCoord h 2 X) =
      (triangleOrthProj A B C X : P) := by
  exact baryPoint_spanBaryCoord h (triangleOrthProj A B C X)
end GeneralEuclidean

section PlanarBasis
/-- Canonical ambient `AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2))` formed by an affinely
independent planar triangle $(A, B, C)$ in $\mathbb{R}^2$. -/
noncomputable def triangleAffineBasis {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) :
    AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![A, B, C], h, (h.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by simp)⟩

/-- Definitional unfolding of `EuclideanGeometry.triangleAffineBasis`. -/
theorem triangleAffineBasis_def {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) :
    triangleAffineBasis h =
      ⟨![A, B, C], h, (h.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by simp)⟩ := by rfl

/-- The underlying vertex family of `triangleAffineBasis h` is `![A, B, C]`. -/
@[simp, grind =] theorem coe_triangleAffineBasis {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) : ⇑(triangleAffineBasis h) = ![A, B, C] := by rfl

/-- Evaluating `(triangleAffineBasis h).coord i` on `baryPoint A B C u v w` ($u + v + w \ne 0$)
recovers `baryWeights u v w i`. -/
@[simp] theorem triangleAffineBasis_coord_baryPoint {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) {u v w : ℝ} (huvw : u + v + w ≠ 0) (i : Fin 3) :
    (triangleAffineBasis h).coord i (baryPoint A B C u v w) = baryWeights u v w i := by
  rw [baryPoint_def, ← coe_triangleAffineBasis h]
  exact (triangleAffineBasis h).coord_apply_combination_of_mem (Finset.mem_univ i)
    (sum_baryWeights huvw)

/-- On $\mathbb{R}^2$, `orthBaryCoord h i X` coincides with `(triangleAffineBasis h).coord i X`. -/
theorem orthBaryCoord_eq_triangleAffineBasis_coord {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) (i : Fin 3) (X : EuclideanSpace ℝ (Fin 2)) :
    orthBaryCoord h i X = (triangleAffineBasis h).coord i X := by
  have htot : affineSpan ℝ (Set.range ![A, B, C]) = ⊤ :=
    (h.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by simp)
  have hmem : X ∈ affineSpan ℝ (Set.range ![A, B, C]) := htot ▸ AffineSubspace.mem_top ℝ _ X
  have hsum : ∑ j : Fin 3, (triangleAffineBasis h).coord j X = 1 :=
    (triangleAffineBasis h).sum_coord_apply_eq_one X
  have hcomb : (⟨X, hmem⟩ : affineSpan ℝ (Set.range ![A, B, C])) =
      Finset.univ.affineCombination ℝ (triangleSpanBasis h)
        (fun j ↦ (triangleAffineBasis h).coord j X) := by
    apply Subtype.ext
    calc X = Finset.univ.affineCombination ℝ ![A, B, C]
            (fun j ↦ (triangleAffineBasis h).coord j X) := by
            rw [← coe_triangleAffineBasis h]
            exact ((triangleAffineBasis h).affineCombination_coord_eq_self X).symm
      _ = ↑(Finset.univ.affineCombination ℝ (triangleSpanBasis h)
            (fun j ↦ (triangleAffineBasis h).coord j X)) :=
          (Finset.map_affineCombination Finset.univ (triangleSpanBasis h) _ hsum
            (affineSpan ℝ (Set.range ![A, B, C])).subtype).symm
  rw [orthBaryCoord_of_mem_affineSpan h hmem i, spanBaryCoord_def, hcomb]
  exact (triangleSpanBasis h).coord_apply_combination_of_mem (Finset.mem_univ i) hsum

/-- On $\mathbb{R}^2$, the tuple of orthogonal-projection barycentric coordinates `orthBaryCoord`
coincides with the ambient `AffineBasis.coords` map `(triangleAffineBasis h).coords X`. -/
theorem orthBaryCoord_eq_triangleAffineBasis_coords {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) (X : EuclideanSpace ℝ (Fin 2)) :
    (fun i : Fin 3 ↦ orthBaryCoord h i X) = (triangleAffineBasis h).coords X := by
  ext i; exact orthBaryCoord_eq_triangleAffineBasis_coord h i X
end PlanarBasis
end EuclideanOrthoCoord

section IsogonalAndCenters
section AlgebraicIsogonal
/-- Algebraic isogonal map $\mathrm{isog}_{a_2, b_2, c_2}(u, v, w) = (a_2 v w, b_2 u w, c_2 u v)$ on
$\mathbb{R} \times \mathbb{R} \times \mathbb{R}$. -/
def algIsogonal (a₂ b₂ c₂ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (a₂ * p.2.1 * p.2.2, b₂ * p.1 * p.2.2, c₂ * p.1 * p.2.1)

/-- Definitional unfolding of `EuclideanGeometry.algIsogonal`. -/
theorem algIsogonal_def (a₂ b₂ c₂ : ℝ) (p : ℝ × ℝ × ℝ) :
    algIsogonal a₂ b₂ c₂ p = (a₂ * p.2.1 * p.2.2, b₂ * p.1 * p.2.2, c₂ * p.1 * p.2.1) := by rfl

/-- First coordinate of `algIsogonal a₂ b₂ c₂ p`. -/
@[simp, grind =] theorem algIsogonal_fst (a₂ b₂ c₂ : ℝ) (p : ℝ × ℝ × ℝ) :
    (algIsogonal a₂ b₂ c₂ p).1 = a₂ * p.2.1 * p.2.2 := by rfl

/-- Second coordinate of `algIsogonal a₂ b₂ c₂ p`. -/
@[simp, grind =] theorem algIsogonal_snd_fst (a₂ b₂ c₂ : ℝ) (p : ℝ × ℝ × ℝ) :
    (algIsogonal a₂ b₂ c₂ p).2.1 = b₂ * p.1 * p.2.2 := by rfl

/-- Third coordinate of `algIsogonal a₂ b₂ c₂ p`. -/
@[simp, grind =] theorem algIsogonal_snd_snd (a₂ b₂ c₂ : ℝ) (p : ℝ × ℝ × ℝ) :
    (algIsogonal a₂ b₂ c₂ p).2.2 = c₂ * p.1 * p.2.1 := by rfl

/-- Double algebraic isogonal conjugation scales every triple $(u, v, w) \in \mathbb{R}^3$ by
$a_2 b_2 c_2 u v w$. -/
theorem algIsogonal_algIsogonal (a₂ b₂ c₂ : ℝ) (p : ℝ × ℝ × ℝ) :
    algIsogonal a₂ b₂ c₂ (algIsogonal a₂ b₂ c₂ p) =
      ((a₂ * b₂ * c₂ * p.1 * p.2.1 * p.2.2) * p.1,
        (a₂ * b₂ * c₂ * p.1 * p.2.1 * p.2.2) * p.2.1,
        (a₂ * b₂ * c₂ * p.1 * p.2.1 * p.2.2) * p.2.2) := by ext <;> simp <;> ring
end AlgebraicIsogonal

section GeometricIsogonal
variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Inner-product vertex factor $S_A = \langle B -_{\mathrm{v}} A, C -_{\mathrm{v}} A \rangle$ at
vertex $A$ of $(A, B, C)$ in $P$. -/
def innerFactorA (A B C : P) : ℝ := ⟪B -ᵥ A, C -ᵥ A⟫_ℝ

/-- Definitional function-level unfolding of `EuclideanGeometry.innerFactorA`. -/
theorem innerFactorA_def :
    (innerFactorA (V := V) : P → P → P → ℝ) = fun A B C ↦ ⟪B -ᵥ A, C -ᵥ A⟫_ℝ := by rfl

/-- Pointwise evaluation formula for `EuclideanGeometry.innerFactorA`. -/
@[simp, grind =]
theorem innerFactorA_apply (A B C : P) : innerFactorA A B C = ⟪B -ᵥ A, C -ᵥ A⟫_ℝ := by rfl

/-- Inner-product vertex factor $S_B = \langle C -_{\mathrm{v}} B, A -_{\mathrm{v}} B \rangle$ at
vertex $B$ of $(A, B, C)$ in $P$. -/
def innerFactorB (A B C : P) : ℝ := ⟪C -ᵥ B, A -ᵥ B⟫_ℝ

/-- Definitional function-level unfolding of `EuclideanGeometry.innerFactorB`. -/
theorem innerFactorB_def :
    (innerFactorB (V := V) : P → P → P → ℝ) = fun A B C ↦ ⟪C -ᵥ B, A -ᵥ B⟫_ℝ := by rfl

/-- Pointwise evaluation formula for `EuclideanGeometry.innerFactorB`. -/
@[simp, grind =]
theorem innerFactorB_apply (A B C : P) : innerFactorB A B C = ⟪C -ᵥ B, A -ᵥ B⟫_ℝ := by rfl

/-- Inner-product vertex factor $S_C = \langle A -_{\mathrm{v}} C, B -_{\mathrm{v}} C \rangle$ at
vertex $C$ of $(A, B, C)$ in $P$. -/
def innerFactorC (A B C : P) : ℝ := ⟪A -ᵥ C, B -ᵥ C⟫_ℝ

/-- Definitional function-level unfolding of `EuclideanGeometry.innerFactorC`. -/
theorem innerFactorC_def :
    (innerFactorC (V := V) : P → P → P → ℝ) = fun A B C ↦ ⟪A -ᵥ C, B -ᵥ C⟫_ℝ := by rfl

/-- Pointwise evaluation formula for `EuclideanGeometry.innerFactorC`. -/
@[simp, grind =]
theorem innerFactorC_apply (A B C : P) : innerFactorC A B C = ⟪A -ᵥ C, B -ᵥ C⟫_ℝ := by rfl

/-- Law-of-cosines identity at vertex $A$: $2 S_A = d(A, B)^2 + d(C, A)^2 - d(B, C)^2$. -/
theorem two_mul_innerFactorA (A B C : P) :
    2 * innerFactorA A B C = dist A B ^ 2 + dist C A ^ 2 - dist B C ^ 2 := by
  rw [innerFactorA_apply, dist_eq_norm_vsub V A B, dist_eq_norm_vsub V C A, dist_eq_norm_vsub V B C,
    show A -ᵥ B = -(B -ᵥ A) from (neg_vsub_eq_vsub_rev B A).symm, norm_neg,
    show B -ᵥ C = (B -ᵥ A) - (C -ᵥ A) from (vsub_sub_vsub_cancel_right B C A).symm,
    norm_sub_sq_real]; ring

/-- Law-of-cosines identity at vertex $B$: $2 S_B = d(B, C)^2 + d(A, B)^2 - d(C, A)^2$. -/
theorem two_mul_innerFactorB (A B C : P) :
    2 * innerFactorB A B C = dist B C ^ 2 + dist A B ^ 2 - dist C A ^ 2 := by
  simpa only [innerFactorB_apply, innerFactorA_apply] using two_mul_innerFactorA B C A

/-- Law-of-cosines identity at vertex $C$: $2 S_C = d(C, A)^2 + d(B, C)^2 - d(A, B)^2$. -/
theorem two_mul_innerFactorC (A B C : P) :
    2 * innerFactorC A B C = dist C A ^ 2 + dist B C ^ 2 - dist A B ^ 2 := by
  simpa only [innerFactorC_apply, innerFactorA_apply] using two_mul_innerFactorA C A B

/-- Parameterized point isogonal map $I_{A, B, C; a_2, b_2, c_2}(X)$ on $P$ attached to an affinely
independent triangle $(A, B, C)$ and parameters $(a_2, b_2, c_2) \in \mathbb{R}^3$. -/
noncomputable def paramIsogonalPoint {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    (a₂ b₂ c₂ : ℝ) (X : P) : P :=
  baryPoint A B C (a₂ * orthBaryCoord h 1 X * orthBaryCoord h 2 X)
    (b₂ * orthBaryCoord h 0 X * orthBaryCoord h 2 X)
    (c₂ * orthBaryCoord h 0 X * orthBaryCoord h 1 X)

/-- Definitional unfolding of `EuclideanGeometry.paramIsogonalPoint`. -/
theorem paramIsogonalPoint_def {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    (a₂ b₂ c₂ : ℝ) (X : P) :
    paramIsogonalPoint h a₂ b₂ c₂ X =
      baryPoint A B C (a₂ * orthBaryCoord h 1 X * orthBaryCoord h 2 X)
        (b₂ * orthBaryCoord h 0 X * orthBaryCoord h 2 X)
        (c₂ * orthBaryCoord h 0 X * orthBaryCoord h 1 X) := by rfl

/-- Geometric isogonal conjugate $I_{A, B, C}(X) = I_{A, B, C; a^2, b^2, c^2}(X)$ on $P$ attached
to an affinely independent triangle $(A, B, C)$. -/
noncomputable def isogonalConjugate {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) (X : P) : P :=
  paramIsogonalPoint h (‖B -ᵥ C‖ ^ 2) (‖C -ᵥ A‖ ^ 2) (‖A -ᵥ B‖ ^ 2) X

/-- Definitional unfolding of `EuclideanGeometry.isogonalConjugate`. -/
theorem isogonalConjugate_def {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) (X : P) :
    isogonalConjugate h X =
      paramIsogonalPoint h (‖B -ᵥ C‖ ^ 2) (‖C -ᵥ A‖ ^ 2) (‖A -ᵥ B‖ ^ 2) X := by rfl

/-- Symmedian point $K(A, B, C) = \mathrm{bary}_{A, B, C}(a^2, b^2, c^2)$ in $P$. -/
noncomputable def symmedianPoint (A B C : P) : P :=
  baryPoint A B C (‖B -ᵥ C‖ ^ 2) (‖C -ᵥ A‖ ^ 2) (‖A -ᵥ B‖ ^ 2)

/-- Definitional unfolding of `EuclideanGeometry.symmedianPoint`. -/
theorem symmedianPoint_def (A B C : P) :
    symmedianPoint A B C = baryPoint A B C (‖B -ᵥ C‖ ^ 2) (‖C -ᵥ A‖ ^ 2) (‖A -ᵥ B‖ ^ 2) := by rfl

/-- Barycentric circumcenter $O_{\mathrm{bary}}(A, B, C) =
\mathrm{bary}_{A, B, C}(a^2 S_A, b^2 S_B, c^2 S_C)$ in $P$. -/
noncomputable def baryCircumcenter (A B C : P) : P :=
  baryPoint A B C (‖B -ᵥ C‖ ^ 2 * innerFactorA A B C) (‖C -ᵥ A‖ ^ 2 * innerFactorB A B C)
    (‖A -ᵥ B‖ ^ 2 * innerFactorC A B C)

/-- Definitional unfolding of `EuclideanGeometry.baryCircumcenter`. -/
theorem baryCircumcenter_def (A B C : P) :
    baryCircumcenter A B C =
      baryPoint A B C (‖B -ᵥ C‖ ^ 2 * innerFactorA A B C) (‖C -ᵥ A‖ ^ 2 * innerFactorB A B C)
        (‖A -ᵥ B‖ ^ 2 * innerFactorC A B C) := by rfl

/-- Barycentric orthocenter $H_{\mathrm{bary}}(A, B, C) =
\mathrm{bary}_{A, B, C}(S_B S_C, S_C S_A, S_A S_B)$ in $P$. -/
noncomputable def baryOrthocenter (A B C : P) : P :=
  baryPoint A B C (innerFactorB A B C * innerFactorC A B C)
    (innerFactorC A B C * innerFactorA A B C) (innerFactorA A B C * innerFactorB A B C)

/-- Definitional unfolding of `EuclideanGeometry.baryOrthocenter`. -/
theorem baryOrthocenter_def (A B C : P) :
    baryOrthocenter A B C =
      baryPoint A B C (innerFactorB A B C * innerFactorC A B C)
        (innerFactorC A B C * innerFactorA A B C)
        (innerFactorA A B C * innerFactorB A B C) := by rfl

/-- Evaluating `paramIsogonalPoint` on `baryPoint A B C u v w` when $u + v + w \ne 0$ returns
`baryPoint A B C (a₂ * v * w) (b₂ * u * w) (c₂ * u * v)`. -/
theorem paramIsogonalPoint_baryPoint {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    {a₂ b₂ c₂ u v w : ℝ} (huvw : u + v + w ≠ 0) :
    paramIsogonalPoint h a₂ b₂ c₂ (baryPoint A B C u v w) =
      baryPoint A B C (a₂ * v * w) (b₂ * u * w) (c₂ * u * v) := by
  rw [paramIsogonalPoint_def, orthBaryCoord_baryPoint h huvw 0, orthBaryCoord_baryPoint h huvw 1,
    orthBaryCoord_baryPoint h huvw 2, baryWeights_zero, baryWeights_one, baryWeights_two,
    ← baryPoint_smul A B C (mul_ne_zero (inv_ne_zero huvw) (inv_ne_zero huvw))
      (a₂ * v * w) (b₂ * u * w) (c₂ * u * v)]
  congr 1 <;> ring

/-- Double-isogonal involution for `paramIsogonalPoint` whenever $a_2, b_2, c_2, u, v, w \ne 0$,
$u + v + w \ne 0$, and $a_2 v w + b_2 u w + c_2 u v \ne 0$. -/
theorem paramIsogonalPoint_involutive {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    {a₂ b₂ c₂ u v w : ℝ} (ha : a₂ ≠ 0) (hb : b₂ ≠ 0) (hc : c₂ ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (huvw : u + v + w ≠ 0)
    (hcirc : a₂ * v * w + b₂ * u * w + c₂ * u * v ≠ 0) :
    paramIsogonalPoint h a₂ b₂ c₂
      (paramIsogonalPoint h a₂ b₂ c₂ (baryPoint A B C u v w)) = baryPoint A B C u v w := by
  have hk : a₂ * b₂ * c₂ * u * v * w ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hu) hv) hw
  rw [paramIsogonalPoint_baryPoint h huvw, paramIsogonalPoint_baryPoint h hcirc,
    ← baryPoint_smul A B C hk u v w]
  congr 1 <;> ring

/-- Evaluating geometric `isogonalConjugate` on `baryPoint A B C u v w` when $u + v + w \ne 0$
returns `baryPoint` with weights $(a^2 v w, b^2 u w, c^2 u v)$. -/
theorem isogonalConjugate_baryPoint {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    {u v w : ℝ} (huvw : u + v + w ≠ 0) :
    isogonalConjugate h (baryPoint A B C u v w) =
      baryPoint A B C (‖B -ᵥ C‖ ^ 2 * v * w) (‖C -ᵥ A‖ ^ 2 * u * w) (‖A -ᵥ B‖ ^ 2 * u * v) := by
  rw [isogonalConjugate_def]; exact paramIsogonalPoint_baryPoint h huvw

private theorem norm_vsub_sq_pos_of_affineIndependent {A B C : P}
    (h : AffineIndependent ℝ ![A, B, C]) {i j : Fin 3} (hij : i ≠ j) :
    0 < ‖![A, B, C] i -ᵥ ![A, B, C] j‖ ^ 2 :=
  sq_pos_of_pos (norm_pos_iff.mpr (vsub_ne_zero.mpr (h.injective.ne hij)))

/-- Strictly positive squared side length $d(B, C)^2 > 0$ for affinely independent $(A, B, C)$. -/
theorem dist_sq_BC_pos {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) : 0 < dist B C ^ 2 := by
  rw [dist_eq_norm_vsub V B C]
  simpa using norm_vsub_sq_pos_of_affineIndependent h (by decide : (1 : Fin 3) ≠ 2)

/-- Strictly positive squared side length $d(C, A)^2 > 0$ for affinely independent $(A, B, C)$. -/
theorem dist_sq_CA_pos {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) : 0 < dist C A ^ 2 := by
  rw [dist_eq_norm_vsub V C A]
  simpa using norm_vsub_sq_pos_of_affineIndependent h (by decide : (2 : Fin 3) ≠ 0)

/-- Strictly positive squared side length $d(A, B)^2 > 0$ for affinely independent $(A, B, C)$. -/
theorem dist_sq_AB_pos {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) : 0 < dist A B ^ 2 := by
  rw [dist_eq_norm_vsub V A B]
  simpa using norm_vsub_sq_pos_of_affineIndependent h (by decide : (0 : Fin 3) ≠ 1)

private theorem norm_vsub_sq_ne_zero_of_affineIndependent {A B C : P}
    (h : AffineIndependent ℝ ![A, B, C]) :
    ‖B -ᵥ C‖ ^ 2 ≠ 0 ∧ ‖C -ᵥ A‖ ^ 2 ≠ 0 ∧ ‖A -ᵥ B‖ ^ 2 ≠ 0 := by
  have ha := dist_sq_BC_pos h; have hb := dist_sq_CA_pos h; have hc := dist_sq_AB_pos h
  rw [dist_eq_norm_vsub V] at ha hb hc; exact ⟨ha.ne', hb.ne', hc.ne'⟩

/-- Double geometric `isogonalConjugate` recovers `baryPoint A B C u v w` away from sidelines, the
line at infinity, and the circumcircle locus $a^2 v w + b^2 u w + c^2 u v = 0$. -/
theorem isogonalConjugate_involutive {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    {u v w : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (huvw : u + v + w ≠ 0)
    (hcirc : ‖B -ᵥ C‖ ^ 2 * v * w + ‖C -ᵥ A‖ ^ 2 * u * w + ‖A -ᵥ B‖ ^ 2 * u * v ≠ 0) :
    isogonalConjugate h (isogonalConjugate h (baryPoint A B C u v w)) = baryPoint A B C u v w := by
  have ⟨ha, hb, hc⟩ := norm_vsub_sq_ne_zero_of_affineIndependent h
  rw [isogonalConjugate_def, isogonalConjugate_def]
  exact paramIsogonalPoint_involutive h ha hb hc hu hv hw huvw hcirc

/-- Strict Gram determinant positivity $0 < \|B -_{\mathrm{v}} A\|^2 \|C -_{\mathrm{v}} A\|^2 -
\langle B -_{\mathrm{v}} A, C -_{\mathrm{v}} A \rangle^2$ for affinely independent $(A, B, C)$. -/
theorem gram_det_pos {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    0 < ‖B -ᵥ A‖ ^ 2 * ‖C -ᵥ A‖ ^ 2 - ⟪B -ᵥ A, C -ᵥ A⟫_ℝ ^ 2 := by
  let x : V := B -ᵥ A; let y : V := C -ᵥ A
  have hx0 : x ≠ 0 := vsub_ne_zero.mpr (h.injective.ne (by decide : (1 : Fin 3) ≠ 0))
  have hv0 : ⟪x, y⟫_ℝ • x - (‖x‖ ^ 2) • y ≠ 0 := fun hzero ↦ by
    have hdep := Fintype.linearIndependent_iff.mp
      (affineIndependent_fin_three_iff_linearIndependent_vsub.mp h) ![⟪x, y⟫_ℝ, -(‖x‖ ^ 2)]
    have hsum : (∑ i : Fin 2, ![⟪x, y⟫_ℝ, -(‖x‖ ^ 2)] i • ![x, y] i) = 0 := by
      simpa [Fin.sum_univ_two, sub_eq_add_neg] using hzero
    simpa [hx0] using hdep hsum 1
  have hpos : 0 < ‖⟪x, y⟫_ℝ • x - (‖x‖ ^ 2) • y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
  have hexp : ‖⟪x, y⟫_ℝ • x - (‖x‖ ^ 2) • y‖ ^ 2 =
      ‖x‖ ^ 2 * (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2) := by
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]; ring
  exact pos_of_mul_pos_right (hexp ▸ hpos) (sq_nonneg ‖x‖)

private theorem innerFactors_in_basisA (A B C : P) :
    innerFactorB A B C = ‖B -ᵥ A‖ ^ 2 - ⟪B -ᵥ A, C -ᵥ A⟫_ℝ ∧
      innerFactorC A B C = ‖C -ᵥ A‖ ^ 2 - ⟪B -ᵥ A, C -ᵥ A⟫_ℝ := by
  let x : V := B -ᵥ A; let y : V := C -ᵥ A
  refine ⟨?_, ?_⟩
  · rw [innerFactorB_apply, show C -ᵥ B = y - x from (vsub_sub_vsub_cancel_right C B A).symm,
      show A -ᵥ B = -x from (neg_vsub_eq_vsub_rev B A).symm, inner_sub_left, inner_neg_right,
      inner_neg_right, real_inner_self_eq_norm_sq, real_inner_comm x y]; ring
  · rw [innerFactorC_apply, show A -ᵥ C = -y from (neg_vsub_eq_vsub_rev C A).symm,
      show B -ᵥ C = x - y from (vsub_sub_vsub_cancel_right B C A).symm, inner_neg_left,
      inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm x y]; ring

private theorem orthocenter_weight_sum_eq_gram_det (A B C : P) :
    innerFactorB A B C * innerFactorC A B C + innerFactorC A B C * innerFactorA A B C +
      innerFactorA A B C * innerFactorB A B C =
      ‖B -ᵥ A‖ ^ 2 * ‖C -ᵥ A‖ ^ 2 - ⟪B -ᵥ A, C -ᵥ A⟫_ℝ ^ 2 := by
  obtain ⟨hsB, hsC⟩ := innerFactors_in_basisA A B C; rw [innerFactorA_apply, hsB, hsC]; ring

private theorem circumcenter_weight_sum_eq_two_mul_gram_det (A B C : P) :
    ‖B -ᵥ C‖ ^ 2 * innerFactorA A B C + ‖C -ᵥ A‖ ^ 2 * innerFactorB A B C +
      ‖A -ᵥ B‖ ^ 2 * innerFactorC A B C =
      2 * (‖B -ᵥ A‖ ^ 2 * ‖C -ᵥ A‖ ^ 2 - ⟪B -ᵥ A, C -ᵥ A⟫_ℝ ^ 2) := by
  obtain ⟨hsB, hsC⟩ := innerFactors_in_basisA A B C
  rw [innerFactorA_apply, hsB, hsC,
    show B -ᵥ C = (B -ᵥ A) - (C -ᵥ A) from (vsub_sub_vsub_cancel_right B C A).symm,
    norm_sub_sq_real, show A -ᵥ B = -(B -ᵥ A) from (neg_vsub_eq_vsub_rev B A).symm, norm_neg]; ring

/-- Strict positivity of the orthocenter weight sum $S_B S_C + S_C S_A + S_A S_B > 0$. -/
theorem orthocenter_weight_sum_pos {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    0 < innerFactorB A B C * innerFactorC A B C + innerFactorC A B C * innerFactorA A B C +
      innerFactorA A B C * innerFactorB A B C := by
  rw [orthocenter_weight_sum_eq_gram_det]; exact gram_det_pos h

/-- Strict positivity of the circumcenter weight sum $a^2 S_A + b^2 S_B + c^2 S_C > 0$. -/
theorem circumcenter_weight_sum_pos {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    0 < ‖B -ᵥ C‖ ^ 2 * innerFactorA A B C + ‖C -ᵥ A‖ ^ 2 * innerFactorB A B C +
      ‖A -ᵥ B‖ ^ 2 * innerFactorC A B C := by
  rw [circumcenter_weight_sum_eq_two_mul_gram_det]; exact mul_pos zero_lt_two (gram_det_pos h)

/-- For any `Affine.Triangle` $T$, `baryCircumcenter` coincides with `T.circumcenter`. -/
@[simp] theorem baryCircumcenter_eq_circumcenter (T : Affine.Triangle ℝ P) :
    baryCircumcenter (T.points 0) (T.points 1) (T.points 2) = T.circumcenter := by
  set A := T.points 0; set B := T.points 1; set C := T.points 2
  have hp : ![A, B, C] = T.points := by ext i; fin_cases i <;> rfl
  have hABC : AffineIndependent ℝ ![A, B, C] := triangle_affineIndependent T
  obtain ⟨hsB, hsC⟩ := innerFactors_in_basisA A B C
  set x : V := B -ᵥ A; set y : V := C -ᵥ A
  set u := ‖B -ᵥ C‖ ^ 2 * innerFactorA A B C
  set v := ‖C -ᵥ A‖ ^ 2 * innerFactorB A B C
  set w := ‖A -ᵥ B‖ ^ 2 * innerFactorC A B C
  have hv : v = ‖y‖ ^ 2 * (‖x‖ ^ 2 - ⟪x, y⟫_ℝ) := by
    change ‖C -ᵥ A‖ ^ 2 * innerFactorB A B C = ‖y‖ ^ 2 * (‖x‖ ^ 2 - ⟪x, y⟫_ℝ); rw [hsB]
  have hw : w = ‖x‖ ^ 2 * (‖y‖ ^ 2 - ⟪x, y⟫_ℝ) := by
    change ‖A -ᵥ B‖ ^ 2 * innerFactorC A B C = ‖x‖ ^ 2 * (‖y‖ ^ 2 - ⟪x, y⟫_ℝ)
    rw [show A -ᵥ B = -x from (neg_vsub_eq_vsub_rev B A).symm, norm_neg, hsC]
  have hsum_eq : u + v + w = 2 * (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2) :=
    circumcenter_weight_sum_eq_two_mul_gram_det A B C
  have hdet : ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2 ≠ 0 := (gram_det_pos hABC).ne'
  have hsum : u + v + w ≠ 0 := (circumcenter_weight_sum_pos hABC).ne'
  have hO_eq : baryCircumcenter A B C = baryPoint A B C u v w := rfl
  have hmem : baryCircumcenter A B C ∈ affineSpan ℝ (Set.range T.points) := by
    rw [hO_eq, ← hp]; exact baryPoint_mem_affineSpan hsum
  refine T.eq_circumcenter_of_dist_eq hmem (r := dist A (baryCircumcenter A B C)) fun i ↦ ?_
  set O := baryCircumcenter A B C
  have hvsubA : O -ᵥ A = ((u + v + w)⁻¹ * v) • x + ((u + v + w)⁻¹ * w) • y := by
    rw [hO_eq, baryPoint_vsub_right A B C A hsum, vsub_self, smul_zero, zero_add]
  have hix : 2 * ⟪x, O -ᵥ A⟫_ℝ = ‖x‖ ^ 2 := by
    rw [hvsubA, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hsum_eq, hv, hw]; field_simp [hdet]; ring
  have hiy : 2 * ⟪y, O -ᵥ A⟫_ℝ = ‖y‖ ^ 2 := by
    rw [hvsubA, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm x y, hsum_eq, hv, hw]; field_simp [hdet]; ring
  have hdist (P₁ : P) (hP₁ : 2 * ⟪P₁ -ᵥ A, O -ᵥ A⟫_ℝ = ‖P₁ -ᵥ A‖ ^ 2) : dist P₁ O = dist A O := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_eq_norm_vsub V, dist_eq_norm_vsub V,
      show P₁ -ᵥ O = (P₁ -ᵥ A) - (O -ᵥ A) from (vsub_sub_vsub_cancel_right P₁ O A).symm,
      show A -ᵥ O = -(O -ᵥ A) from (neg_vsub_eq_vsub_rev O A).symm, norm_neg, norm_sub_sq_real]
    linarith
  fin_cases i
  · rfl
  · exact hdist B hix
  · exact hdist C hiy

private theorem mem_mongePlane_of_inner_vsub_eq_zero {T : Affine.Triangle ℝ P} {H : P}
    (hmem : H ∈ affineSpan ℝ (Set.range T.points)) {i₁ i₂ i₃ : Fin 3}
    (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃)
    (hc : ({i₂, i₃}ᶜ : Finset (Fin 3)) = {i₁})
    (horth : ⟪H -ᵥ T.points i₁, T.points i₂ -ᵥ T.points i₃⟫_ℝ = 0) : H ∈ T.altitude i₁ := by
  rw [T.altitude_eq_mongePlane h₁₂ h₁₃ h₂₃, Affine.Simplex.mongePlane_def,
    AffineSubspace.mem_inf_iff]
  refine ⟨?_, hmem⟩
  rw [hc, Finset.centroid_singleton, ← AffineSubspace.vsub_right_mem_direction_iff_mem
    (AffineSubspace.self_mem_mk' _ _), AffineSubspace.direction_mk', Submodule.mem_orthogonal']
  intro z hz; rcases Submodule.mem_span_singleton.mp hz with ⟨r, rfl⟩
  rw [real_inner_smul_right, horth, mul_zero]

/-- For any `Affine.Triangle` $T$, `baryOrthocenter` coincides with `T.orthocenter`. -/
@[simp] theorem baryOrthocenter_eq_orthocenter (T : Affine.Triangle ℝ P) :
    baryOrthocenter (T.points 0) (T.points 1) (T.points 2) = T.orthocenter := by
  set A := T.points 0; set B := T.points 1; set C := T.points 2
  have hp : ![A, B, C] = T.points := by ext i; fin_cases i <;> rfl
  have hABC : AffineIndependent ℝ ![A, B, C] := triangle_affineIndependent T
  obtain ⟨hsB, hsC⟩ := innerFactors_in_basisA A B C
  set x : V := B -ᵥ A; set y : V := C -ᵥ A
  set u := innerFactorB A B C * innerFactorC A B C
  set v := innerFactorC A B C * innerFactorA A B C
  set w := innerFactorA A B C * innerFactorB A B C
  have hsum : u + v + w ≠ 0 := (orthocenter_weight_sum_pos hABC).ne'
  have hH_eq : baryOrthocenter A B C = baryPoint A B C u v w := rfl
  have hmem : baryOrthocenter A B C ∈ affineSpan ℝ (Set.range T.points) := by
    rw [hH_eq, ← hp]; exact baryPoint_mem_affineSpan hsum
  refine T.eq_orthocenter_of_forall_mem_altitude (i₁ := 0) (i₂ := 1) (by decide) ?_ ?_
  · refine mem_mongePlane_of_inner_vsub_eq_zero hmem (i₂ := 1) (i₃ := 2)
      (by decide) (by decide) (by decide) (by decide) ?_
    have hvsubA : baryOrthocenter A B C -ᵥ A =
        ((u + v + w)⁻¹ * v) • x + ((u + v + w)⁻¹ * w) • y := by
      rw [hH_eq, baryPoint_vsub_right A B C A hsum, vsub_self, smul_zero, zero_add]
    change ⟪baryOrthocenter A B C -ᵥ A, B -ᵥ C⟫_ℝ = 0
    rw [hvsubA, show B -ᵥ C = x - y from (vsub_sub_vsub_cancel_right B C A).symm,
      inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm x y,
      show v = (‖y‖ ^ 2 - ⟪x, y⟫_ℝ) * ⟪x, y⟫_ℝ by
        change innerFactorC A B C * innerFactorA A B C = _; rw [innerFactorA_apply, hsC],
      show w = ⟪x, y⟫_ℝ * (‖x‖ ^ 2 - ⟪x, y⟫_ℝ) by
        change innerFactorA A B C * innerFactorB A B C = _; rw [innerFactorA_apply, hsB]]
    ring
  · refine mem_mongePlane_of_inner_vsub_eq_zero hmem (i₂ := 2) (i₃ := 0)
      (by decide) (by decide) (by decide) (by decide) ?_
    have hvsubB : baryOrthocenter A B C -ᵥ B =
        ((u + v + w)⁻¹ * u) • (A -ᵥ B) + ((u + v + w)⁻¹ * w) • (C -ᵥ B) := by
      rw [hH_eq, baryPoint_vsub_right A B C B hsum, vsub_self, smul_zero, add_zero]
    change ⟪baryOrthocenter A B C -ᵥ B, y⟫_ℝ = 0
    rw [hvsubB, show A -ᵥ B = -x from (neg_vsub_eq_vsub_rev B A).symm,
      show C -ᵥ B = y - x from (vsub_sub_vsub_cancel_right C B A).symm,
      inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_neg_left, inner_sub_left,
      real_inner_self_eq_norm_sq,
      show u = (‖x‖ ^ 2 - ⟪x, y⟫_ℝ) * (‖y‖ ^ 2 - ⟪x, y⟫_ℝ) by
        change innerFactorB A B C * innerFactorC A B C = _; rw [hsB, hsC],
      show w = ⟪x, y⟫_ℝ * (‖x‖ ^ 2 - ⟪x, y⟫_ℝ) by
        change innerFactorA A B C * innerFactorB A B C = _; rw [innerFactorA_apply, hsB]]
    ring

/-- Geometric isogonal conjugation maps the affine centroid of $(A, B, C)$ to `symmedianPoint`. -/
@[simp] theorem isogonalConjugate_centroid {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    isogonalConjugate h ((Finset.univ : Finset (Fin 3)).centroid ℝ ![A, B, C]) =
      symmedianPoint A B C := by
  rw [← baryPoint_one_one_one, isogonalConjugate_baryPoint h (by norm_num), symmedianPoint_def]
  simp

/-- Geometric isogonal conjugation maps `T.centroid` of an `Affine.Triangle` to `symmedianPoint`. -/
@[simp] theorem isogonalConjugate_triangle_centroid (T : Affine.Triangle ℝ P) :
    isogonalConjugate (triangle_affineIndependent T) T.centroid =
      symmedianPoint (T.points 0) (T.points 1) (T.points 2) := by
  rw [← baryPoint_triangle_one_one_one, baryPoint_one_one_one, isogonalConjugate_centroid]

/-- Geometric isogonal conjugation maps `symmedianPoint A B C` back to the affine centroid. -/
@[simp] theorem isogonalConjugate_symmedianPoint {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    isogonalConjugate h (symmedianPoint A B C) =
      (Finset.univ : Finset (Fin 3)).centroid ℝ ![A, B, C] := by
  have ⟨ha, hb, hc⟩ := norm_vsub_sq_ne_zero_of_affineIndependent h
  have hsum : ‖B -ᵥ C‖ ^ 2 + ‖C -ᵥ A‖ ^ 2 + ‖A -ᵥ B‖ ^ 2 ≠ 0 := by
    have ha' := dist_sq_BC_pos h; have hb' := dist_sq_CA_pos h; have hc' := dist_sq_AB_pos h
    rw [dist_eq_norm_vsub V] at ha' hb' hc'; linarith
  have hk : ‖B -ᵥ C‖ ^ 2 * ‖C -ᵥ A‖ ^ 2 * ‖A -ᵥ B‖ ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hc
  rw [symmedianPoint_def, isogonalConjugate_baryPoint h hsum, ← baryPoint_one_one_one,
    ← baryPoint_smul A B C hk 1 1 1]
  congr 1 <;> ring

/-- Geometric isogonal conjugation maps `T.circumcenter` unconditionally to `T.orthocenter`. -/
@[simp] theorem isogonalConjugate_circumcenter (T : Affine.Triangle ℝ P) :
    isogonalConjugate (triangle_affineIndependent T) T.circumcenter = T.orthocenter := by
  let A := T.points 0; let B := T.points 1; let C := T.points 2
  have hABC := triangle_affineIndependent T
  have ⟨ha, hb, hc⟩ := norm_vsub_sq_ne_zero_of_affineIndependent hABC
  have hk : ‖B -ᵥ C‖ ^ 2 * ‖C -ᵥ A‖ ^ 2 * ‖A -ᵥ B‖ ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hc
  rw [← baryCircumcenter_eq_circumcenter T, ← baryOrthocenter_eq_orthocenter T,
    baryCircumcenter_def, baryOrthocenter_def,
    isogonalConjugate_baryPoint hABC (circumcenter_weight_sum_pos hABC).ne',
    ← baryPoint_smul A B C hk (innerFactorB A B C * innerFactorC A B C)
      (innerFactorC A B C * innerFactorA A B C) (innerFactorA A B C * innerFactorB A B C)]
  congr 1 <;> ring

/-- When $S_A, S_B, S_C \ne 0$, geometric isogonal conjugation maps `T.orthocenter` to
`T.circumcenter`. -/
theorem isogonalConjugate_orthocenter (T : Affine.Triangle ℝ P)
    (hsA : innerFactorA (T.points 0) (T.points 1) (T.points 2) ≠ 0)
    (hsB : innerFactorB (T.points 0) (T.points 1) (T.points 2) ≠ 0)
    (hsC : innerFactorC (T.points 0) (T.points 1) (T.points 2) ≠ 0) :
    isogonalConjugate (triangle_affineIndependent T) T.orthocenter = T.circumcenter := by
  let A := T.points 0; let B := T.points 1; let C := T.points 2
  have hABC := triangle_affineIndependent T
  have hk : innerFactorA A B C * innerFactorB A B C * innerFactorC A B C ≠ 0 :=
    mul_ne_zero (mul_ne_zero hsA hsB) hsC
  rw [← baryOrthocenter_eq_orthocenter T, ← baryCircumcenter_eq_circumcenter T,
    baryOrthocenter_def, baryCircumcenter_def,
    isogonalConjugate_baryPoint hABC (orthocenter_weight_sum_pos hABC).ne',
    ← baryPoint_smul A B C hk (‖B -ᵥ C‖ ^ 2 * innerFactorA A B C)
      (‖C -ᵥ A‖ ^ 2 * innerFactorB A B C) (‖A -ᵥ B‖ ^ 2 * innerFactorC A B C)]
  congr 1 <;> ring
end GeometricIsogonal

section PlanarWitnesses
/-- On $\mathbb{R}^2$, the explicit planar witness triangle $((0, 0), (1, 0), (0, 2))$ is affinely
independent over $\mathbb{R}$. -/
theorem affineIndependent_planarWitness :
    AffineIndependent ℝ ![!₂[(0 : ℝ), 0], !₂[1, 0], !₂[0, 2]] := by
  rw [affineIndependent_fin_three_iff_linearIndependent_vsub, linearIndependent_fin2]
  refine ⟨fun h ↦ by simpa [vsub_eq_sub] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h,
    fun a h ↦ by simpa [vsub_eq_sub] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h⟩

/-- On $\mathbb{R}^2$, the planar triangle $((0, 0), (1, 0), (0, 2))$ has symmedian point distinct
from its affine centroid ($4 / 10 \ne 1 / 3$ in the first coordinate). -/
theorem symmedianPoint_ne_centroid_planarWitness :
    symmedianPoint !₂[(0 : ℝ), 0] !₂[1, 0] !₂[0, 2] ≠
      (Finset.univ : Finset (Fin 3)).centroid ℝ ![!₂[(0 : ℝ), 0], !₂[1, 0], !₂[0, 2]] := by
  let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  let B : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let C : EuclideanSpace ℝ (Fin 2) := !₂[0, 2]
  have hBC : ‖B -ᵥ C‖ ^ 2 = 5 := by
    rw [vsub_eq_sub, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [B, C]
  have hCA : ‖C -ᵥ A‖ ^ 2 = 4 := by
    rw [vsub_eq_sub, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [C, A]
  have hAB : ‖A -ᵥ B‖ ^ 2 = 1 := by
    rw [vsub_eq_sub, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [A, B]
  have hsum : ‖B -ᵥ C‖ ^ 2 + ‖C -ᵥ A‖ ^ 2 + ‖A -ᵥ B‖ ^ 2 ≠ 0 := by rw [hBC, hCA, hAB]; norm_num
  intro heq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  change (symmedianPoint A B C) 0 =
    ((Finset.univ : Finset (Fin 3)).centroid ℝ ![A, B, C]) 0 at h0
  rw [symmedianPoint_def, baryPoint_eq_linear_combination A B C hsum,
    centroid_three_eq_smul_add, hBC, hCA, hAB] at h0
  norm_num [A, B, C] at h0

/-- Nontrivial positive witness on `EuclideanSpace ℝ (Fin 2)` for `HasHomogeneousBarycentric` with
$K(A, B, C) \ne \mathrm{cent}(A, B, C)$. -/
theorem exists_hasHomogeneousBarycentric_euclideanFinTwo :
    ∃ (A B C X : EuclideanSpace ℝ (Fin 2)) (u v w : ℝ),
      AffineIndependent ℝ ![A, B, C] ∧
        HasHomogeneousBarycentric A B C X u v w ∧
        symmedianPoint A B C ≠ (Finset.univ : Finset (Fin 3)).centroid ℝ ![A, B, C] := by
  let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  let B : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let C : EuclideanSpace ℝ (Fin 2) := !₂[0, 2]
  have hsum : ‖B -ᵥ C‖ ^ 2 + ‖C -ᵥ A‖ ^ 2 + ‖A -ᵥ B‖ ^ 2 ≠ 0 := by
    have ha := dist_sq_BC_pos affineIndependent_planarWitness
    have hb := dist_sq_CA_pos affineIndependent_planarWitness
    have hc := dist_sq_AB_pos affineIndependent_planarWitness
    rw [dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2))] at ha hb hc; linarith
  exact ⟨A, B, C, symmedianPoint A B C, ‖B -ᵥ C‖ ^ 2, ‖C -ᵥ A‖ ^ 2, ‖A -ᵥ B‖ ^ 2,
    affineIndependent_planarWitness, hasHomogeneousBarycentric_iff_eq_baryPoint.mpr ⟨hsum, rfl⟩,
    symmedianPoint_ne_centroid_planarWitness⟩

/-- Nontrivial negative witness on `EuclideanSpace ℝ (Fin 2)` refuting `HasHomogeneousBarycentric`
with $u + v + w \ne 0$. -/
theorem exists_not_hasHomogeneousBarycentric_euclideanFinTwo :
    ∃ (A B C X : EuclideanSpace ℝ (Fin 2)) (u v w : ℝ),
      AffineIndependent ℝ ![A, B, C] ∧ u + v + w ≠ 0 ∧
        ¬ HasHomogeneousBarycentric A B C X u v w := by
  refine ⟨!₂[0, 0], !₂[1, 0], !₂[0, 2], !₂[1, 0], 1, 0, 0,
    affineIndependent_planarWitness, by norm_num, fun h ↦ ?_⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h.2
  norm_num at h0
end PlanarWitnesses
end IsogonalAndCenters
end EuclideanGeometry
