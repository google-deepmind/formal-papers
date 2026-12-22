module

public import PaperLib.Geometry.Euclidean.Barycentric
public import PaperLib.Geometry.Euclidean.EquilateralTriangle

/-!
# Homogeneous Barycentric Lines, Determinants, Distance Calculus, and the Euler Line

Homogeneous barycentric lines in real affine torsors, algebraic cross products and $3 \times 3$
determinants over commutative rings, $1$-dimensional direction submodules and parallelism criteria,
cross-product join and intersection duality, determinant criteria for collinearity and concurrence,
barycentric Euclidean squared-distance formulas, Conway--Heron identities, the circumsphere locus,
and the barycentric Euler line of a non-equilateral Euclidean triangle.

## Main declarations
* `EuclideanGeometry.baryCross`, `EuclideanGeometry.baryDet3`,
  `EuclideanGeometry.IsBaryNonDegenerate`, `EuclideanGeometry.AreBaryParallel`,
  `EuclideanGeometry.baryDisp`, `EuclideanGeometry.baryLine`: algebraic cross product, $3 \times 3$
  determinant, non-degeneracy and parallelism predicates, homogeneous displacements, and lines.
* `EuclideanGeometry.baryPoint_mem_baryLine_iff`, `EuclideanGeometry.direction_baryLine`,
  `EuclideanGeometry.finrank_direction_baryLine`, `EuclideanGeometry.baryLine_parallel_iff`:
  incidence, $1$-dimensional direction submodule, and parallelism criterion.
* `EuclideanGeometry.baryLine_baryCross_eq_line`,
  `EuclideanGeometry.baryLine_inter_baryLine_eq_singleton`,
  `EuclideanGeometry.collinear_baryPoint_iff_baryDet3_eq_zero`,
  `EuclideanGeometry.baryDet3_eq_zero_iff_nonempty_inter_or_parallel`,
  `EuclideanGeometry.existsUnique_mem_baryLine_triple_iff`, `EuclideanGeometry.norm_baryDisp_sq`,
  `EuclideanGeometry.dist_baryPoint_sq_of_sum_eq_one`: joins, intersections, determinants, distance.
* `EuclideanGeometry.conwaySA`, `EuclideanGeometry.conwaySB`, `EuclideanGeometry.conwaySC`,
  `EuclideanGeometry.heronPoly16`, `EuclideanGeometry.eulerLineForm`,
  `EuclideanGeometry.baryPoint_mem_circumsphere_iff`,
  `EuclideanGeometry.orthocenter_vsub_circumcenter`,
  `EuclideanGeometry.line_circumcenter_centroid_eq_baryLine`,
  `EuclideanGeometry.baryPoint_mem_eulerLine_iff`: Conway--Heron symbols, circumsphere, Euler line.

## References

* Ercole Suppa, Stanley Rabinowitz, *A Triad of Circles Associated with a Triangle*,
  arXiv:2311.01549 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Affine EuclideanGeometry RealInnerProductSpace

namespace EuclideanGeometry

section AlgebraicBarycentric
section NonDegenerate
variable {R : Type*}

/-- A coordinate triple $(u, v, w) \in R^3$ is non-degenerate if $\neg(u = v \land v = w)$. -/
def IsBaryNonDegenerate (u v w : R) : Prop := ¬(u = v ∧ v = w)

/-- Definitional unfolding of `EuclideanGeometry.IsBaryNonDegenerate`. -/
theorem isBaryNonDegenerate_def (u v w : R) :
    IsBaryNonDegenerate u v w = ¬(u = v ∧ v = w) := by rfl

/-- Equivalence unfolding of `EuclideanGeometry.IsBaryNonDegenerate`. -/
@[simp, grind =] theorem isBaryNonDegenerate_iff {u v w : R} :
    IsBaryNonDegenerate u v w ↔ ¬(u = v ∧ v = w) := by rfl
end NonDegenerate

section CommRing
variable {R : Type*} [CommRing R]

/-- Algebraic cross product $(x_1, y_1, z_1) \times_{\mathrm{b}} (x_2, y_2, z_2) =
(y_1 z_2 - z_1 y_2, z_1 x_2 - x_1 z_2, x_1 y_2 - y_1 x_2)$ on $R \times R \times R$. -/
def baryCross (p q : R × R × R) : R × R × R :=
  (p.2.1 * q.2.2 - p.2.2 * q.2.1, p.2.2 * q.1 - p.1 * q.2.2, p.1 * q.2.1 - p.2.1 * q.1)

/-- Definitional unfolding of `EuclideanGeometry.baryCross`. -/
theorem baryCross_def (p q : R × R × R) :
    baryCross p q =
      (p.2.1 * q.2.2 - p.2.2 * q.2.1, p.2.2 * q.1 - p.1 * q.2.2, p.1 * q.2.1 - p.2.1 * q.1) := by
  rfl

/-- First coordinate of `baryCross p q`. -/
@[simp, grind =] theorem baryCross_fst (p q : R × R × R) :
    (baryCross p q).1 = p.2.1 * q.2.2 - p.2.2 * q.2.1 := by rfl

/-- Second coordinate of `baryCross p q`. -/
@[simp, grind =] theorem baryCross_snd_fst (p q : R × R × R) :
    (baryCross p q).2.1 = p.2.2 * q.1 - p.1 * q.2.2 := by rfl

/-- Third coordinate of `baryCross p q`. -/
@[simp, grind =] theorem baryCross_snd_snd (p q : R × R × R) :
    (baryCross p q).2.2 = p.1 * q.2.1 - p.2.1 * q.1 := by rfl

/-- Explicit $3 \times 3$ determinant $\Delta_3(x_1, y_1, z_1; x_2, y_2, z_2; x_3, y_3, z_3)$
over a commutative ring $R$. -/
def baryDet3 (x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ : R) : R :=
  x₁ * (y₂ * z₃ - z₂ * y₃) + y₁ * (z₂ * x₃ - x₂ * z₃) + z₁ * (x₂ * y₃ - y₂ * x₃)

/-- Definitional function-level unfolding of `EuclideanGeometry.baryDet3`. -/
theorem baryDet3_def :
    (baryDet3 : R → R → R → R → R → R → R → R → R → R) =
      fun x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ ↦
        x₁ * (y₂ * z₃ - z₂ * y₃) + y₁ * (z₂ * x₃ - x₂ * z₃) + z₁ * (x₂ * y₃ - y₂ * x₃) := by rfl

/-- Pointwise evaluation formula for `EuclideanGeometry.baryDet3`. -/
@[simp, grind =] theorem baryDet3_apply (x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ : R) :
    baryDet3 x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ =
      x₁ * (y₂ * z₃ - z₂ * y₃) + y₁ * (z₂ * x₃ - x₂ * z₃) + z₁ * (x₂ * y₃ - y₂ * x₃) := by rfl

/-- Two coordinate triples $(u_1, v_1, w_1), (u_2, v_2, w_2) \in R^3$ are algebraically parallel
if $\Delta_3(1, 1, 1; u_1, v_1, w_1; u_2, v_2, w_2) = 0$. -/
def AreBaryParallel (u₁ v₁ w₁ u₂ v₂ w₂ : R) : Prop :=
  baryDet3 1 1 1 u₁ v₁ w₁ u₂ v₂ w₂ = 0

/-- Definitional unfolding of `EuclideanGeometry.AreBaryParallel`. -/
theorem areBaryParallel_def (u₁ v₁ w₁ u₂ v₂ w₂ : R) :
    AreBaryParallel u₁ v₁ w₁ u₂ v₂ w₂ = (baryDet3 1 1 1 u₁ v₁ w₁ u₂ v₂ w₂ = 0) := by rfl

/-- Equivalence unfolding of `EuclideanGeometry.AreBaryParallel`. -/
@[simp, grind =] theorem areBaryParallel_iff {u₁ v₁ w₁ u₂ v₂ w₂ : R} :
    AreBaryParallel u₁ v₁ w₁ u₂ v₂ w₂ ↔ baryDet3 1 1 1 u₁ v₁ w₁ u₂ v₂ w₂ = 0 := by rfl

/-- Coordinate sum of `baryCross (u₁, v₁, w₁) (u₂, v₂, w₂)` equals
`baryDet3 1 1 1 u₁ v₁ w₁ u₂ v₂ w₂`. -/
theorem sum_baryCross_eq_baryDet3_one (u₁ v₁ w₁ u₂ v₂ w₂ : R) :
    (baryCross (u₁, v₁, w₁) (u₂, v₂, w₂)).1 + (baryCross (u₁, v₁, w₁) (u₂, v₂, w₂)).2.1 +
      (baryCross (u₁, v₁, w₁) (u₂, v₂, w₂)).2.2 = baryDet3 1 1 1 u₁ v₁ w₁ u₂ v₂ w₂ := by
  simp only [baryCross_fst, baryCross_snd_fst, baryCross_snd_snd, baryDet3_apply]; ring

/-- Non-parallel triples are both non-degenerate. -/
theorem isBaryNonDegenerate_of_not_areBaryParallel {u₁ v₁ w₁ u₂ v₂ w₂ : R}
    (h : ¬ AreBaryParallel u₁ v₁ w₁ u₂ v₂ w₂) :
    IsBaryNonDegenerate u₁ v₁ w₁ ∧ IsBaryNonDegenerate u₂ v₂ w₂ := by
  refine ⟨fun ⟨hu₁, hv₁⟩ ↦ h ?_, fun ⟨hu₂, hv₂⟩ ↦ h ?_⟩
  · rw [areBaryParallel_iff, baryDet3_apply, hu₁, hv₁]; ring
  · rw [areBaryParallel_iff, baryDet3_apply, hu₂, hv₂]; ring
end CommRing
end AlgebraicBarycentric

section AffineBarycentricLine
variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

/-- Homogeneous displacement vector $\mathrm{disp}_{A, B, C}(x, y) =
x(A -_{\mathrm{v}} C) + y(B -_{\mathrm{v}} C) \in V$ relative to $(A, B, C)$ in $P$. -/
def baryDisp (A B C : P) (x y : ℝ) : V := x • (A -ᵥ C) + y • (B -ᵥ C)

/-- Definitional unfolding of `EuclideanGeometry.baryDisp`. -/
theorem baryDisp_def (A B C : P) (x y : ℝ) :
    baryDisp A B C x y = x • (A -ᵥ C) + y • (B -ᵥ C) := by rfl

/-- Evaluating `baryDisp A B C` at `(0, 0)` gives `0`. -/
@[simp, grind =] theorem baryDisp_zero_zero (A B C : P) : baryDisp A B C 0 0 = 0 := by
  simp [baryDisp_def]

/-- Evaluating `baryDisp A B C` at `(1, 0)` gives `A -ᵥ C`. -/
@[simp, grind =] theorem baryDisp_one_zero (A B C : P) : baryDisp A B C 1 0 = A -ᵥ C := by
  simp [baryDisp_def]

/-- Evaluating `baryDisp A B C` at `(0, 1)` gives `B -ᵥ C`. -/
@[simp, grind =] theorem baryDisp_zero_one (A B C : P) : baryDisp A B C 0 1 = B -ᵥ C := by
  simp [baryDisp_def]

/-- Scalar multiplication distributes into the coordinates of `EuclideanGeometry.baryDisp`. -/
@[simp] theorem baryDisp_smul (A B C : P) (r x y : ℝ) :
    r • baryDisp A B C x y = baryDisp A B C (r * x) (r * y) := by
  simp only [baryDisp_def, smul_add, smul_smul]

/-- `EuclideanGeometry.baryDisp` is additive in its coordinate pair `(x, y)`. -/
@[simp] theorem baryDisp_add (A B C : P) (x₁ y₁ x₂ y₂ : ℝ) :
    baryDisp A B C (x₁ + x₂) (y₁ + y₂) = baryDisp A B C x₁ y₁ + baryDisp A B C x₂ y₂ := by
  simp only [baryDisp_def]; module

private theorem baryDisp_eq_zero_iff {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    {x y : ℝ} : baryDisp A B C x y = 0 ↔ x = 0 ∧ y = 0 := by
  refine ⟨fun hzero ↦ ?_, fun ⟨hx, hy⟩ ↦ by simp [baryDisp_def, hx, hy]⟩
  have hdep := Fintype.linearIndependent_iff.mp
    (linearIndependent_vsub_right_of_affineIndependent h) ![x, y]
  have hsum : (∑ i : Fin 2, ![x, y] i • ![A -ᵥ C, B -ᵥ C] i) = 0 := by
    simpa [Fin.sum_univ_two, baryDisp_def] using hzero
  exact ⟨by simpa using hdep hsum 0, by simpa using hdep hsum 1⟩

private theorem baryDisp_ne_zero_of_isBaryNonDegenerate {A B C : P}
    (h : AffineIndependent ℝ ![A, B, C]) {u v w : ℝ} (hnd : IsBaryNonDegenerate u v w) :
    baryDisp A B C (v - w) (w - u) ≠ 0 := by
  rw [ne_eq, baryDisp_eq_zero_iff h, sub_eq_zero, sub_eq_zero]
  exact fun ⟨hvw, hwu⟩ ↦ hnd ⟨(hvw.trans hwu).symm, hvw⟩

/-- Homogeneous barycentric line $L_{A, B, C}[u : v : w] = \{X \in \mathrm{aff}(A, B, C) \mid
u \lambda^S_0(X) + v \lambda^S_1(X) + w \lambda^S_2(X) = 0\}$ as an `AffineSubspace ℝ P`. -/
noncomputable def baryLine {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    (u v w : ℝ) : AffineSubspace ℝ P :=
  (({0} : AffineSubspace ℝ ℝ).comap
    (u • spanBaryCoord h 0 + v • spanBaryCoord h 1 + w • spanBaryCoord h 2)).map
    (affineSpan ℝ (Set.range ![A, B, C])).subtype

/-- Definitional unfolding of `EuclideanGeometry.baryLine`. -/
theorem baryLine_def {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) (u v w : ℝ) :
    baryLine h u v w =
      (({0} : AffineSubspace ℝ ℝ).comap
        (u • spanBaryCoord h 0 + v • spanBaryCoord h 1 + w • spanBaryCoord h 2)).map
        (affineSpan ℝ (Set.range ![A, B, C])).subtype := by rfl

/-- Membership characterization of `baryLine h u v w` inside $\mathrm{aff}(A, B, C)$. -/
@[simp, grind =]
theorem mem_baryLine_iff {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    (u v w : ℝ) (X : P) :
    X ∈ baryLine h u v w ↔
      ∃ hX : X ∈ affineSpan ℝ (Set.range ![A, B, C]),
        u * spanBaryCoord h 0 ⟨X, hX⟩ + v * spanBaryCoord h 1 ⟨X, hX⟩ +
          w * spanBaryCoord h 2 ⟨X, hX⟩ = 0 := by
  rw [baryLine_def, AffineSubspace.mem_map]
  refine ⟨fun ⟨⟨Y, hY⟩, hmem, hYX⟩ ↦ ?_, fun ⟨hX, hform⟩ ↦ ⟨⟨X, hX⟩, ?_, rfl⟩⟩
  · cases (show Y = X from hYX)
    simpa only [AffineSubspace.mem_comap, AffineSubspace.mem_singleton_iff, FunLike.coe_add,
      FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using ⟨hY, hmem⟩
  · simpa only [AffineSubspace.mem_comap, AffineSubspace.mem_singleton_iff, FunLike.coe_add,
      FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hform

/-- Every homogeneous barycentric line `baryLine h u v w` lies in $\mathrm{aff}(A, B, C)$. -/
theorem baryLine_le_affineSpan {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) (u v w : ℝ) :
    baryLine h u v w ≤ affineSpan ℝ (Set.range ![A, B, C]) :=
  fun X hX ↦ ((mem_baryLine_iff h u v w X).mp hX).1

/-- Homogeneous incidence criterion: whenever $x + y + z \ne 0$, `baryPoint A B C x y z` belongs to
`baryLine h u v w` if and only if $u x + v y + w z = 0$. -/
theorem baryPoint_mem_baryLine_iff {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    {x y z : ℝ} (hxyz : x + y + z ≠ 0) (u v w : ℝ) :
    baryPoint A B C x y z ∈ baryLine h u v w ↔ u * x + v * y + w * z = 0 := by
  have hmem := baryPoint_mem_affineSpan (A := A) (B := B) (C := C) hxyz
  rw [mem_baryLine_iff]
  refine ⟨fun ⟨hX, hform⟩ ↦ ?_, fun hzero ↦ ⟨hmem, ?_⟩⟩
  · have hEq : (⟨baryPoint A B C x y z, hX⟩ : affineSpan ℝ (Set.range ![A, B, C])) =
        ⟨baryPoint A B C x y z, hmem⟩ := rfl
    rw [hEq, spanBaryCoord_baryPoint h hxyz hmem 0, spanBaryCoord_baryPoint h hxyz hmem 1,
      spanBaryCoord_baryPoint h hxyz hmem 2, baryWeights_zero, baryWeights_one, baryWeights_two]
      at hform
    have hf : u * ((x + y + z)⁻¹ * x) + v * ((x + y + z)⁻¹ * y) + w * ((x + y + z)⁻¹ * z) =
        (x + y + z)⁻¹ * (u * x + v * y + w * z) := by ring
    exact (mul_eq_zero.mp (hf ▸ hform)).resolve_left (inv_ne_zero hxyz)
  · rw [spanBaryCoord_baryPoint h hxyz hmem 0, spanBaryCoord_baryPoint h hxyz hmem 1,
      spanBaryCoord_baryPoint h hxyz hmem 2, baryWeights_zero, baryWeights_one, baryWeights_two]
    linear_combination (x + y + z)⁻¹ * hzero

/-- Projective scaling invariance of `baryLine h` for every $k \in \mathbb{R} \setminus \{0\}$. -/
theorem baryLine_smul {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    {k : ℝ} (hk : k ≠ 0) (u v w : ℝ) :
    baryLine h (k * u) (k * v) (k * w) = baryLine h u v w := by
  ext X; simp only [mem_baryLine_iff]
  refine ⟨fun ⟨hX, hform⟩ ↦ ⟨hX, ?_⟩, fun ⟨hX, hform⟩ ↦ ⟨hX, by linear_combination k * hform⟩⟩
  have hf : k * u * spanBaryCoord h 0 ⟨X, hX⟩ + k * v * spanBaryCoord h 1 ⟨X, hX⟩ +
      k * w * spanBaryCoord h 2 ⟨X, hX⟩ =
      k * (u * spanBaryCoord h 0 ⟨X, hX⟩ + v * spanBaryCoord h 1 ⟨X, hX⟩ +
        w * spanBaryCoord h 2 ⟨X, hX⟩) := by ring
  exact (mul_eq_zero.mp (hf ▸ hform)).resolve_left hk

private theorem vsub_eq_baryDisp_spanBaryCoord {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    {X₁ X₂ : P} (hX₁ : X₁ ∈ affineSpan ℝ (Set.range ![A, B, C]))
    (hX₂ : X₂ ∈ affineSpan ℝ (Set.range ![A, B, C])) :
    X₁ -ᵥ X₂ = baryDisp A B C
      (spanBaryCoord h 0 ⟨X₁, hX₁⟩ - spanBaryCoord h 0 ⟨X₂, hX₂⟩)
      (spanBaryCoord h 1 ⟨X₁, hX₁⟩ - spanBaryCoord h 1 ⟨X₂, hX₂⟩) := by
  have hs (Y : affineSpan ℝ (Set.range ![A, B, C])) :
      spanBaryCoord h 0 Y + spanBaryCoord h 1 Y + spanBaryCoord h 2 Y = 1 := by
    simpa only [Fin.sum_univ_three, add_assoc] using sum_spanBaryCoord h Y
  have hpt₁ : baryPoint A B C (spanBaryCoord h 0 ⟨X₁, hX₁⟩)
      (spanBaryCoord h 1 ⟨X₁, hX₁⟩) (spanBaryCoord h 2 ⟨X₁, hX₁⟩) = X₁ :=
    baryPoint_spanBaryCoord h ⟨X₁, hX₁⟩
  have hpt₂ : baryPoint A B C (spanBaryCoord h 0 ⟨X₂, hX₂⟩)
      (spanBaryCoord h 1 ⟨X₂, hX₂⟩) (spanBaryCoord h 2 ⟨X₂, hX₂⟩) = X₂ :=
    baryPoint_spanBaryCoord h ⟨X₂, hX₂⟩
  nth_rw 1 [← hpt₁, ← hpt₂]
  exact baryPoint_vsub_baryPoint_of_sum_eq_one A B C (hs ⟨X₁, hX₁⟩) (hs ⟨X₂, hX₂⟩)

/-- Every non-degenerate homogeneous barycentric line `baryLine h u v w` is nonempty. -/
theorem baryLine_nonempty {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    {u v w : ℝ} (hnd : IsBaryNonDegenerate u v w) :
    (baryLine h u v w : Set P).Nonempty := by
  by_cases huv : u = v
  · have hvw : v ≠ w := fun hvw ↦ hnd ⟨huv, hvw⟩
    refine ⟨baryPoint A B C 0 w (-v), ?_⟩
    rw [SetLike.mem_coe, baryPoint_mem_baryLine_iff h (fun hs : 0 + w + -v = 0 ↦ hvw (by linarith))]
    ring
  · refine ⟨baryPoint A B C v (-u) 0, ?_⟩
    rw [SetLike.mem_coe, baryPoint_mem_baryLine_iff h (fun hs : v + -u + 0 = 0 ↦ huv (by linarith))]
    ring

/-- The direction submodule of a non-degenerate barycentric line `baryLine h u v w` equals
$\mathbb{R} \cdot \mathrm{disp}_{A, B, C}(v - w, w - u)$. -/
theorem direction_baryLine {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    {u v w : ℝ} (hnd : IsBaryNonDegenerate u v w) :
    (baryLine h u v w).direction = ℝ ∙ baryDisp A B C (v - w) (w - u) := by
  rcases baryLine_nonempty h hnd with ⟨P₀, hP₀⟩
  rcases (mem_baryLine_iff h u v w P₀).mp hP₀ with ⟨hP₀_span, hP₀_form⟩
  set x₀ := spanBaryCoord h 0 ⟨P₀, hP₀_span⟩; set y₀ := spanBaryCoord h 1 ⟨P₀, hP₀_span⟩
  set z₀ := spanBaryCoord h 2 ⟨P₀, hP₀_span⟩
  have hsum₀ : x₀ + y₀ + z₀ = 1 := by
    simpa only [Fin.sum_univ_three, add_assoc] using sum_spanBaryCoord h ⟨P₀, hP₀_span⟩
  have hP₀_eq : P₀ = baryPoint A B C x₀ y₀ z₀ := (baryPoint_spanBaryCoord h ⟨P₀, hP₀_span⟩).symm
  ext d
  rw [← AffineSubspace.vadd_mem_iff_mem_direction _ hP₀, Submodule.mem_span_singleton]
  constructor
  · intro hd
    rcases (mem_baryLine_iff h u v w (d +ᵥ P₀)).mp hd with ⟨hd_span, hd_form⟩
    set x₁ := spanBaryCoord h 0 ⟨d +ᵥ P₀, hd_span⟩; set y₁ := spanBaryCoord h 1 ⟨d +ᵥ P₀, hd_span⟩
    set z₁ := spanBaryCoord h 2 ⟨d +ᵥ P₀, hd_span⟩
    have hsum₁ : x₁ + y₁ + z₁ = 1 := by
      simpa only [Fin.sum_univ_three, add_assoc] using sum_spanBaryCoord h ⟨d +ᵥ P₀, hd_span⟩
    have hd_eq : d = baryDisp A B C (x₁ - x₀) (y₁ - y₀) := by
      simpa only [vadd_vsub] using vsub_eq_baryDisp_spanBaryCoord h hd_span hP₀_span
    have hlin : (u - w) * (x₁ - x₀) + (v - w) * (y₁ - y₀) = 0 := by
      linear_combination hd_form - hP₀_form - w * (hsum₁ - hsum₀)
    by_cases hvw : v = w
    · have hwu : w - u ≠ 0 := sub_ne_zero.mpr fun hwu ↦ hnd ⟨(hvw.trans hwu).symm, hvw⟩
      have hx : x₁ - x₀ = 0 := by
        have hmul : -(w - u) * (x₁ - x₀) = 0 := by linear_combination hlin - (y₁ - y₀) * hvw
        exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hwu)
      refine ⟨(y₁ - y₀) / (w - u), ?_⟩
      rw [baryDisp_smul, hd_eq, hx, hvw, sub_self, mul_zero, div_mul_cancel₀ _ hwu]
    · have hvw' : v - w ≠ 0 := sub_ne_zero.mpr hvw
      refine ⟨(x₁ - x₀) / (v - w), ?_⟩
      have hy : (x₁ - x₀) / (v - w) * (w - u) = y₁ - y₀ := by
        rw [div_mul_eq_mul_div, div_eq_iff hvw']; linear_combination -hlin
      rw [baryDisp_smul, hd_eq, div_mul_cancel₀ _ hvw', hy]
  · rintro ⟨r, rfl⟩
    rw [baryDisp_smul]
    have hsum_r : (x₀ + r * (v - w)) + (y₀ + r * (w - u)) + (z₀ + r * (u - v)) = 1 := by
      linear_combination hsum₀
    have hpt : baryDisp A B C (r * (v - w)) (r * (w - u)) +ᵥ P₀ =
        baryPoint A B C (x₀ + r * (v - w)) (y₀ + r * (w - u)) (z₀ + r * (u - v)) := by
      apply eq_of_vsub_eq_zero
      rw [vadd_vsub_assoc, hP₀_eq, ← neg_vsub_eq_vsub_rev,
        baryPoint_vsub_baryPoint_of_sum_eq_one A B C hsum_r hsum₀]
      have hx : x₀ + r * (v - w) - x₀ = r * (v - w) := by ring
      have hy : y₀ + r * (w - u) - y₀ = r * (w - u) := by ring
      rw [hx, hy, baryDisp_def]; abel
    rw [hpt, baryPoint_mem_baryLine_iff h (hsum_r ▸ one_ne_zero)]
    linear_combination hP₀_form

/-- Every non-degenerate barycentric line `baryLine h u v w` has $1$-dimensional direction
submodule. -/
theorem finrank_direction_baryLine {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    {u v w : ℝ} (hnd : IsBaryNonDegenerate u v w) :
    Module.finrank ℝ (baryLine h u v w).direction = 1 := by
  rw [direction_baryLine h hnd]
  exact finrank_span_singleton (baryDisp_ne_zero_of_isBaryNonDegenerate h hnd)

/-- Two non-degenerate barycentric lines `baryLine h u₁ v₁ w₁` and `baryLine h u₂ v₂ w₂` are
parallel if and only if $\Delta_3(1, 1, 1; u_1, v_1, w_1; u_2, v_2, w_2) = 0$. -/
theorem baryLine_parallel_iff_baryDet3_eq_zero {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    {u₁ v₁ w₁ u₂ v₂ w₂ : ℝ} (h₁ : IsBaryNonDegenerate u₁ v₁ w₁)
    (h₂ : IsBaryNonDegenerate u₂ v₂ w₂) :
    baryLine h u₁ v₁ w₁ ∥ baryLine h u₂ v₂ w₂ ↔
      baryDet3 (1 : ℝ) 1 1 u₁ v₁ w₁ u₂ v₂ w₂ = 0 := by
  have hne₁ := (AffineSubspace.nonempty_iff_ne_bot _).mp (baryLine_nonempty h h₁)
  have hne₂ := (AffineSubspace.nonempty_iff_ne_bot _).mp (baryLine_nonempty h h₂)
  rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot,
    iff_true_intro (iff_of_false hne₁ hne₂), and_true, direction_baryLine h h₁,
    direction_baryLine h h₂, Submodule.span_singleton_eq_span_singleton]
  have hdet : (v₁ - w₁) * (w₂ - u₂) - (w₁ - u₁) * (v₂ - w₂) =
      baryDet3 (1 : ℝ) 1 1 u₁ v₁ w₁ u₂ v₂ w₂ := by simp only [baryDet3_apply]; ring
  constructor
  · rintro ⟨z, hz⟩
    have heq : baryDisp A B C ((z : ℝ) * (v₁ - w₁) - (v₂ - w₂))
        ((z : ℝ) * (w₁ - u₁) - (w₂ - u₂)) = 0 := by
      have hz' : baryDisp A B C ((z : ℝ) * (v₁ - w₁)) ((z : ℝ) * (w₁ - u₁)) =
          baryDisp A B C (v₂ - w₂) (w₂ - u₂) := by rw [← baryDisp_smul]; exact hz
      rw [baryDisp_def]; convert sub_eq_zero.mpr hz' using 1
      rw [baryDisp_def, baryDisp_def]; module
    rcases (baryDisp_eq_zero_iff h).mp heq with ⟨hx, hy⟩
    have hmul : (z : ℝ) * ((v₁ - w₁) * (w₂ - u₂) - (w₁ - u₁) * (v₂ - w₂)) = 0 := by
      linear_combination (w₂ - u₂) * hx - (v₂ - w₂) * hy
    rw [← hdet]; exact (mul_eq_zero.mp hmul).resolve_left z.ne_zero
  · intro hzero
    rw [← hdet] at hzero
    by_cases hv₁ : v₁ = w₁
    · have hw₁ : w₁ - u₁ ≠ 0 := sub_ne_zero.mpr fun hwu ↦ h₁ ⟨(hv₁.trans hwu).symm, hv₁⟩
      have hv₂ : v₂ - w₂ = 0 := by
        have hmul : -(w₁ - u₁) * (v₂ - w₂) = 0 := by linear_combination hzero - (w₂ - u₂) * hv₁
        exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hw₁)
      have hw₂ : w₂ - u₂ ≠ 0 := sub_ne_zero.mpr fun hwu ↦
        h₂ ⟨((sub_eq_zero.mp hv₂).trans hwu).symm, sub_eq_zero.mp hv₂⟩
      refine ⟨Units.mk0 ((w₂ - u₂) / (w₁ - u₁)) (div_ne_zero hw₂ hw₁), ?_⟩
      change ((w₂ - u₂) / (w₁ - u₁)) • baryDisp A B C (v₁ - w₁) (w₁ - u₁) = _
      rw [baryDisp_smul, hv₁, sub_self, mul_zero, hv₂, div_mul_cancel₀ _ hw₁]
    · have hv₁' : v₁ - w₁ ≠ 0 := sub_ne_zero.mpr hv₁
      have hv₂' : v₂ - w₂ ≠ 0 := fun hv₂ ↦ by
        have hmul : (v₁ - w₁) * (w₂ - u₂) = 0 := by linear_combination hzero + (w₁ - u₁) * hv₂
        have hw₂ := (mul_eq_zero.mp hmul).resolve_left hv₁'
        exact h₂ ⟨((sub_eq_zero.mp hv₂).trans (sub_eq_zero.mp hw₂)).symm, sub_eq_zero.mp hv₂⟩
      refine ⟨Units.mk0 ((v₂ - w₂) / (v₁ - w₁)) (div_ne_zero hv₂' hv₁'), ?_⟩
      change ((v₂ - w₂) / (v₁ - w₁)) • baryDisp A B C (v₁ - w₁) (w₁ - u₁) = _
      have hy : (v₂ - w₂) / (v₁ - w₁) * (w₁ - u₁) = w₂ - u₂ := by
        rw [div_mul_eq_mul_div, div_eq_iff hv₁']; linear_combination -hzero
      rw [baryDisp_smul, div_mul_cancel₀ _ hv₁', hy]

/-- Equivalent form of `baryLine_parallel_iff_baryDet3_eq_zero` using `AreBaryParallel`. -/
theorem baryLine_parallel_iff {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    {u₁ v₁ w₁ u₂ v₂ w₂ : ℝ} (h₁ : IsBaryNonDegenerate u₁ v₁ w₁)
    (h₂ : IsBaryNonDegenerate u₂ v₂ w₂) :
    baryLine h u₁ v₁ w₁ ∥ baryLine h u₂ v₂ w₂ ↔ AreBaryParallel u₁ v₁ w₁ u₂ v₂ w₂ :=
  baryLine_parallel_iff_baryDet3_eq_zero h h₁ h₂

/-- When two homogeneous barycentric points with nonzero coordinate sums are distinct, the cross
product of their coordinate triples is non-degenerate. -/
theorem isBaryNonDegenerate_baryCross_of_baryPoint_ne {A B C : P}
    (h : AffineIndependent ℝ ![A, B, C]) {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (hs₁ : x₁ + y₁ + z₁ ≠ 0) (hs₂ : x₂ + y₂ + z₂ ≠ 0)
    (hne : baryPoint A B C x₁ y₁ z₁ ≠ baryPoint A B C x₂ y₂ z₂) :
    IsBaryNonDegenerate (baryCross (x₁, y₁, z₁) (x₂, y₂, z₂)).1
      (baryCross (x₁, y₁, z₁) (x₂, y₂, z₂)).2.1
      (baryCross (x₁, y₁, z₁) (x₂, y₂, z₂)).2.2 := by
  rintro ⟨hc₁₂, hc₂₃⟩
  set c₁ := (baryCross (x₁, y₁, z₁) (x₂, y₂, z₂)).1
  have hc₂ : (baryCross (x₁, y₁, z₁) (x₂, y₂, z₂)).2.1 = c₁ := hc₁₂.symm
  have hc₃ : (baryCross (x₁, y₁, z₁) (x₂, y₂, z₂)).2.2 = c₁ := (hc₁₂.trans hc₂₃).symm
  have horth₁ : c₁ * (x₁ + y₁ + z₁) = 0 := by
    calc c₁ * (x₁ + y₁ + z₁) =
        (baryCross (x₁, y₁, z₁) (x₂, y₂, z₂)).1 * x₁ +
          (baryCross (x₁, y₁, z₁) (x₂, y₂, z₂)).2.1 * y₁ +
          (baryCross (x₁, y₁, z₁) (x₂, y₂, z₂)).2.2 * z₁ := by rw [hc₂, hc₃]; ring
      _ = 0 := by simp only [baryCross_fst, baryCross_snd_fst, baryCross_snd_snd]; ring
  have hc₁_zero : c₁ = 0 := (mul_eq_zero.mp horth₁).resolve_right hs₁
  have hf₁ : y₁ * z₂ - z₁ * y₂ = 0 := hc₁_zero
  have hf₂ : z₁ * x₂ - x₁ * z₂ = 0 := hc₂.trans hc₁_zero
  have hf₃ : x₁ * y₂ - y₁ * x₂ = 0 := hc₃.trans hc₁_zero
  apply hne; rw [baryPoint_eq_baryPoint_iff h hs₁ hs₂]
  refine ⟨(x₁ + y₁ + z₁) / (x₂ + y₂ + z₂), div_ne_zero hs₁ hs₂, ?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, eq_div_iff hs₂]; linear_combination -hf₂ + hf₃
  · rw [div_mul_eq_mul_div, eq_div_iff hs₂]; linear_combination hf₁ - hf₃
  · rw [div_mul_eq_mul_div, eq_div_iff hs₂]; linear_combination -hf₁ + hf₂

/-- Cross-product join line: for distinct points $P_i = \mathrm{bary}_{A, B, C}(x_i, y_i, z_i)$ with
nonzero coordinate sums and $c = (x_1, y_1, z_1) \times_{\mathrm{b}} (x_2, y_2, z_2)$, the
barycentric line $L_{A, B, C}[c_1 : c_2 : c_3]$ equals `line[ℝ, P₁, P₂]`. -/
theorem baryLine_baryCross_eq_line {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ} (hs₁ : x₁ + y₁ + z₁ ≠ 0) (hs₂ : x₂ + y₂ + z₂ ≠ 0)
    (hne : baryPoint A B C x₁ y₁ z₁ ≠ baryPoint A B C x₂ y₂ z₂) :
    baryLine h (baryCross (x₁, y₁, z₁) (x₂, y₂, z₂)).1
      (baryCross (x₁, y₁, z₁) (x₂, y₂, z₂)).2.1
      (baryCross (x₁, y₁, z₁) (x₂, y₂, z₂)).2.2 =
      line[ℝ, baryPoint A B C x₁ y₁ z₁, baryPoint A B C x₂ y₂ z₂] := by
  set P₁ := baryPoint A B C x₁ y₁ z₁; set P₂ := baryPoint A B C x₂ y₂ z₂
  set c := baryCross (x₁, y₁, z₁) (x₂, y₂, z₂)
  have hnd := isBaryNonDegenerate_baryCross_of_baryPoint_ne h hs₁ hs₂ hne
  have hP₁ : P₁ ∈ baryLine h c.1 c.2.1 c.2.2 :=
    (baryPoint_mem_baryLine_iff h hs₁ _ _ _).mpr (by simp [c]; ring)
  have hP₂ : P₂ ∈ baryLine h c.1 c.2.1 c.2.2 :=
    (baryPoint_mem_baryLine_iff h hs₂ _ _ _).mpr (by simp [c]; ring)
  have hdir_le : line[ℝ, P₁, P₂].direction ≤ (baryLine h c.1 c.2.1 c.2.2).direction :=
    AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem hP₁ hP₂)
  have hfd : FiniteDimensional ℝ (baryLine h c.1 c.2.1 c.2.2).direction := by
    rw [direction_baryLine h hnd]; infer_instance
  have hdir_eq : line[ℝ, P₁, P₂].direction = (baryLine h c.1 c.2.1 c.2.2).direction := by
    apply Submodule.eq_of_le_of_finrank_eq hdir_le
    rw [finrank_direction_baryLine h hnd, direction_affineSpan, vectorSpan_pair_rev]
    exact finrank_span_singleton (vsub_ne_zero.mpr hne.symm)
  exact ((AffineSubspace.eq_iff_direction_eq_of_mem
    (left_mem_affineSpan_pair ℝ P₁ P₂) hP₁).mpr hdir_eq).symm

/-- Dual cross-product intersection: whenever $(u_1, v_1, w_1)$ and $(u_2, v_2, w_2)$ are not
algebraically parallel (`¬ AreBaryParallel u₁ v₁ w₁ u₂ v₂ w₂`) and $p$ is their cross product,
the intersection of the two barycentric lines is the singleton
`{baryPoint A B C p.1 p.2.1 p.2.2}`. -/
theorem baryLine_inter_baryLine_eq_singleton {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    {u₁ v₁ w₁ u₂ v₂ w₂ : ℝ} (hnp : ¬ AreBaryParallel u₁ v₁ w₁ u₂ v₂ w₂) :
    (baryLine h u₁ v₁ w₁ : Set P) ∩ (baryLine h u₂ v₂ w₂ : Set P) =
      {baryPoint A B C (baryCross (u₁, v₁, w₁) (u₂, v₂, w₂)).1
        (baryCross (u₁, v₁, w₁) (u₂, v₂, w₂)).2.1
        (baryCross (u₁, v₁, w₁) (u₂, v₂, w₂)).2.2} := by
  set p := baryCross (u₁, v₁, w₁) (u₂, v₂, w₂)
  have hpsum : p.1 + p.2.1 + p.2.2 ≠ 0 := by
    rw [sum_baryCross_eq_baryDet3_one]; simpa only [areBaryParallel_iff] using hnp
  ext X; simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hX₁, hX₂⟩
    rcases (mem_baryLine_iff h u₁ v₁ w₁ X).mp hX₁ with ⟨hX, hf₁⟩
    rcases (mem_baryLine_iff h u₂ v₂ w₂ X).mp hX₂ with ⟨hX', hf₂⟩
    have hEq : (⟨X, hX'⟩ : affineSpan ℝ (Set.range ![A, B, C])) = ⟨X, hX⟩ := rfl
    rw [hEq] at hf₂
    set x := spanBaryCoord h 0 ⟨X, hX⟩; set y := spanBaryCoord h 1 ⟨X, hX⟩
    set z := spanBaryCoord h 2 ⟨X, hX⟩
    have hsum : x + y + z = 1 := by
      simpa only [Fin.sum_univ_three, add_assoc] using sum_spanBaryCoord h ⟨X, hX⟩
    have hX_eq : X = baryPoint A B C x y z := (baryPoint_spanBaryCoord h ⟨X, hX⟩).symm
    rw [hX_eq, baryPoint_eq_baryPoint_iff h (hsum ▸ one_ne_zero) hpsum]
    refine ⟨(p.1 + p.2.1 + p.2.2)⁻¹, inv_ne_zero hpsum, ?_, ?_, ?_⟩ <;>
      rw [eq_inv_mul_iff_mul_eq₀ hpsum] <;>
      simp only [p, baryCross_fst, baryCross_snd_fst, baryCross_snd_snd]
    · linear_combination (v₂ - w₂) * hf₁ - (v₁ - w₁) * hf₂ + (v₁ * w₂ - w₁ * v₂) * hsum
    · linear_combination (w₂ - u₂) * hf₁ - (w₁ - u₁) * hf₂ + (w₁ * u₂ - u₁ * w₂) * hsum
    · linear_combination (u₂ - v₂) * hf₁ - (u₁ - v₁) * hf₂ + (u₁ * v₂ - v₁ * u₂) * hsum
  · rintro rfl
    refine ⟨(baryPoint_mem_baryLine_iff h hpsum _ _ _).mpr (by simp [p]; ring),
      (baryPoint_mem_baryLine_iff h hpsum _ _ _).mpr (by simp [p]; ring)⟩

/-- Determinant criterion for collinearity of three homogeneous barycentric points with nonzero
coordinate sums. -/
theorem collinear_baryPoint_iff_baryDet3_eq_zero {A B C : P}
    (h : AffineIndependent ℝ ![A, B, C]) {x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ : ℝ}
    (hs₁ : x₁ + y₁ + z₁ ≠ 0) (hs₂ : x₂ + y₂ + z₂ ≠ 0) (hs₃ : x₃ + y₃ + z₃ ≠ 0) :
    Collinear ℝ ({baryPoint A B C x₁ y₁ z₁, baryPoint A B C x₂ y₂ z₂,
      baryPoint A B C x₃ y₃ z₃} : Set P) ↔
      baryDet3 x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ = 0 := by
  set P₁ := baryPoint A B C x₁ y₁ z₁; set P₂ := baryPoint A B C x₂ y₂ z₂
  set P₃ := baryPoint A B C x₃ y₃ z₃
  by_cases h₁₂ : P₁ = P₂
  · refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
    · rcases (baryPoint_eq_baryPoint_iff h hs₁ hs₂).mp h₁₂ with ⟨k, _, hkx, hky, hkz⟩
      rw [baryDet3_apply, hkx, hky, hkz]; ring
    · rw [h₁₂]
      have hset : ({P₂, P₂, P₃} : Set P) = {P₂, P₃} := by ext; simp
      rw [hset]; exact collinear_pair ℝ P₂ P₃
  · set c := baryCross (x₁, y₁, z₁) (x₂, y₂, z₂)
    have hline : baryLine h c.1 c.2.1 c.2.2 = line[ℝ, P₁, P₂] :=
      baryLine_baryCross_eq_line h hs₁ hs₂ h₁₂
    have hdet : c.1 * x₃ + c.2.1 * y₃ + c.2.2 * z₃ =
        baryDet3 x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ := by
      simp only [c, baryCross_fst, baryCross_snd_fst, baryCross_snd_snd, baryDet3_apply]; ring
    have hmem_iff : P₃ ∈ line[ℝ, P₁, P₂] ↔ baryDet3 x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ = 0 := by
      rw [← hline, ← hdet]; exact baryPoint_mem_baryLine_iff h hs₃ c.1 c.2.1 c.2.2
    rw [← hmem_iff]
    refine ⟨fun hcol ↦ hcol.mem_affineSpan_of_mem_of_ne (Set.mem_insert _ _)
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))) h₁₂,
      fun hmem ↦ ?_⟩
    have hcol' := collinear_insert_of_mem_affineSpan_pair hmem
    have hset : ({P₁, P₂, P₃} : Set P) = {P₃, P₁, P₂} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [hset]

/-- Determinant criterion for three non-degenerate barycentric lines:
$\Delta_3(u_1, v_1, w_1; u_2, v_2, w_2; u_3, v_3, w_3) = 0$ holds if and only if either the three
lines have a common point or all three are mutually parallel. -/
theorem baryDet3_eq_zero_iff_nonempty_inter_or_parallel {A B C : P}
    (h : AffineIndependent ℝ ![A, B, C]) {u₁ v₁ w₁ u₂ v₂ w₂ u₃ v₃ w₃ : ℝ}
    (h₁ : IsBaryNonDegenerate u₁ v₁ w₁) (h₂ : IsBaryNonDegenerate u₂ v₂ w₂)
    (h₃ : IsBaryNonDegenerate u₃ v₃ w₃) :
    baryDet3 u₁ v₁ w₁ u₂ v₂ w₂ u₃ v₃ w₃ = 0 ↔
      (((baryLine h u₁ v₁ w₁ : Set P) ∩ (baryLine h u₂ v₂ w₂ : Set P) ∩
          (baryLine h u₃ v₃ w₃ : Set P)).Nonempty ∨
        (baryLine h u₁ v₁ w₁ ∥ baryLine h u₂ v₂ w₂ ∧
          baryLine h u₂ v₂ w₂ ∥ baryLine h u₃ v₃ w₃ ∧
          baryLine h u₁ v₁ w₁ ∥ baryLine h u₃ v₃ w₃)) := by
  set L₁ := baryLine h u₁ v₁ w₁; set L₂ := baryLine h u₂ v₂ w₂; set L₃ := baryLine h u₃ v₃ w₃
  by_cases hpar₁₂ : L₁ ∥ L₂
  · by_cases hpar₂₃ : L₂ ∥ L₃
    · have hpar₁₃ : L₁ ∥ L₃ := hpar₁₂.trans hpar₂₃
      refine ⟨fun _ ↦ Or.inr ⟨hpar₁₂, hpar₂₃, hpar₁₃⟩, fun _ ↦ ?_⟩
      have hd₁₂ := (baryLine_parallel_iff_baryDet3_eq_zero h h₁ h₂).mp hpar₁₂
      have hd₂₃ := (baryLine_parallel_iff_baryDet3_eq_zero h h₂ h₃).mp hpar₂₃
      simp only [baryDet3_apply] at hd₁₂ hd₂₃ ⊢
      by_cases hv₂ : v₂ = w₂
      · have hw₂ : w₂ - u₂ ≠ 0 := sub_ne_zero.mpr fun hwu ↦ h₂ ⟨(hv₂.trans hwu).symm, hv₂⟩
        have hmul : (w₂ - u₂) * (u₁ * (v₂ * w₃ - w₂ * v₃) + v₁ * (w₂ * u₃ - u₂ * w₃) +
            w₁ * (u₂ * v₃ - v₂ * u₃)) = 0 := by
          linear_combination (w₂ * u₃ - u₂ * w₃) * hd₁₂ - (w₁ * u₂ - u₁ * w₂) * hd₂₃
        exact (mul_eq_zero.mp hmul).resolve_left hw₂
      · have hv₂' : v₂ - w₂ ≠ 0 := sub_ne_zero.mpr hv₂
        have hmul : (v₂ - w₂) * (u₁ * (v₂ * w₃ - w₂ * v₃) + v₁ * (w₂ * u₃ - u₂ * w₃) +
            w₁ * (u₂ * v₃ - v₂ * u₃)) = 0 := by
          linear_combination (v₂ * w₃ - w₂ * v₃) * hd₁₂ - (v₁ * w₂ - w₁ * v₂) * hd₂₃
        exact (mul_eq_zero.mp hmul).resolve_left hv₂'
    · have hnp : ¬ AreBaryParallel u₂ v₂ w₂ u₃ v₃ w₃ := by rwa [← baryLine_parallel_iff h h₂ h₃]
      set q := baryCross (u₂, v₂, w₂) (u₃, v₃, w₃)
      have hqs : q.1 + q.2.1 + q.2.2 ≠ 0 := by
        rw [sum_baryCross_eq_baryDet3_one]; simpa only [areBaryParallel_iff] using hnp
      have hm : baryPoint A B C q.1 q.2.1 q.2.2 ∈ L₁ ↔ baryDet3 u₁ v₁ w₁ u₂ v₂ w₂ u₃ v₃ w₃ = 0 :=
        baryPoint_mem_baryLine_iff h hqs u₁ v₁ w₁
      rw [← hm, Set.inter_assoc,
        show (L₂ : Set P) ∩ L₃ = {baryPoint A B C q.1 q.2.1 q.2.2} from
          baryLine_inter_baryLine_eq_singleton h hnp]
      exact ⟨fun hq ↦ Or.inl ⟨_, hq, rfl⟩, fun hr ↦
        hr.elim (fun ⟨_, hX₁, hXq⟩ ↦ Set.mem_singleton_iff.mp hXq ▸ hX₁)
          (fun ⟨_, h₂₃, _⟩ ↦ (hpar₂₃ h₂₃).elim)⟩
  · have hnp : ¬ AreBaryParallel u₁ v₁ w₁ u₂ v₂ w₂ := by rwa [← baryLine_parallel_iff h h₁ h₂]
    set p := baryCross (u₁, v₁, w₁) (u₂, v₂, w₂)
    have hps : p.1 + p.2.1 + p.2.2 ≠ 0 := by
      rw [sum_baryCross_eq_baryDet3_one]; simpa only [areBaryParallel_iff] using hnp
    have hdet : u₃ * p.1 + v₃ * p.2.1 + w₃ * p.2.2 = baryDet3 u₁ v₁ w₁ u₂ v₂ w₂ u₃ v₃ w₃ := by
      simp only [p, baryCross_fst, baryCross_snd_fst, baryCross_snd_snd, baryDet3_apply]; ring
    rw [← hdet, ← baryPoint_mem_baryLine_iff h hps u₃ v₃ w₃,
      show (L₁ : Set P) ∩ L₂ = {baryPoint A B C p.1 p.2.1 p.2.2} from
        baryLine_inter_baryLine_eq_singleton h hnp]
    exact ⟨fun hp ↦ Or.inl ⟨_, rfl, hp⟩, fun hr ↦
      hr.elim (fun ⟨_, hXp, hX₃⟩ ↦ Set.mem_singleton_iff.mp hXp ▸ hX₃)
        (fun ⟨h₁₂, _, _⟩ ↦ (hpar₁₂ h₁₂).elim)⟩

/-- Unique concurrence criterion for three non-degenerate barycentric lines: they concur at a
unique point if and only if their determinant vanishes and they are not all mutually parallel. -/
theorem existsUnique_mem_baryLine_triple_iff {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    {u₁ v₁ w₁ u₂ v₂ w₂ u₃ v₃ w₃ : ℝ}
    (h₁ : IsBaryNonDegenerate u₁ v₁ w₁) (h₂ : IsBaryNonDegenerate u₂ v₂ w₂)
    (h₃ : IsBaryNonDegenerate u₃ v₃ w₃) :
    (∃! X : P, X ∈ baryLine h u₁ v₁ w₁ ∧ X ∈ baryLine h u₂ v₂ w₂ ∧ X ∈ baryLine h u₃ v₃ w₃) ↔
      (baryDet3 u₁ v₁ w₁ u₂ v₂ w₂ u₃ v₃ w₃ = 0 ∧
        ¬(baryLine h u₁ v₁ w₁ ∥ baryLine h u₂ v₂ w₂ ∧
          baryLine h u₂ v₂ w₂ ∥ baryLine h u₃ v₃ w₃)) := by
  set L₁ := baryLine h u₁ v₁ w₁; set L₂ := baryLine h u₂ v₂ w₂; set L₃ := baryLine h u₃ v₃ w₃
  constructor
  · rintro ⟨X, ⟨hX₁, hX₂, hX₃⟩, huniq⟩
    refine ⟨(baryDet3_eq_zero_iff_nonempty_inter_or_parallel h h₁ h₂ h₃).mpr
      (Or.inl ⟨X, ⟨hX₁, hX₂⟩, hX₃⟩), ?_⟩
    rintro ⟨hpar₁₂, hpar₂₃⟩
    have hL₁₂ : L₁ = L₂ :=
      (AffineSubspace.eq_iff_direction_eq_of_mem hX₁ hX₂).mpr hpar₁₂.direction_eq
    have hL₂₃ : L₂ = L₃ :=
      (AffineSubspace.eq_iff_direction_eq_of_mem hX₂ hX₃).mpr hpar₂₃.direction_eq
    set d := baryDisp A B C (v₁ - w₁) (w₁ - u₁)
    have hd_dir : d ∈ L₁.direction := by
      rw [direction_baryLine h h₁]; exact Submodule.mem_span_singleton_self d
    have hY₁ : d +ᵥ X ∈ L₁ := AffineSubspace.vadd_mem_of_mem_direction hd_dir hX₁
    have hYX := huniq (d +ᵥ X) ⟨hY₁, hL₁₂ ▸ hY₁, (hL₁₂.trans hL₂₃) ▸ hY₁⟩
    exact baryDisp_ne_zero_of_isBaryNonDegenerate h h₁
      (by simpa only [vadd_vsub, vsub_self] using congrArg (· -ᵥ X) hYX)
  · rintro ⟨hdet, hnotpar⟩
    rcases (baryDet3_eq_zero_iff_nonempty_inter_or_parallel h h₁ h₂ h₃).mp hdet with
      ⟨X, ⟨hX₁, hX₂⟩, hX₃⟩ | ⟨h₁₂, h₂₃, _⟩
    · refine ⟨X, ⟨hX₁, hX₂, hX₃⟩, fun Y ⟨hY₁, hY₂, hY₃⟩ ↦ ?_⟩
      have heq_of_npar {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ} (hnpar : ¬ AreBaryParallel a₁ b₁ c₁ a₂ b₂ c₂)
          (hYa : Y ∈ baryLine h a₁ b₁ c₁) (hYb : Y ∈ baryLine h a₂ b₂ c₂)
          (hXa : X ∈ baryLine h a₁ b₁ c₁) (hXb : X ∈ baryLine h a₂ b₂ c₂) : Y = X := by
        have hinter := baryLine_inter_baryLine_eq_singleton h hnpar
        have hYm : Y ∈ (baryLine h a₁ b₁ c₁ : Set P) ∩ (baryLine h a₂ b₂ c₂ : Set P) := ⟨hYa, hYb⟩
        have hXm : X ∈ (baryLine h a₁ b₁ c₁ : Set P) ∩ (baryLine h a₂ b₂ c₂ : Set P) := ⟨hXa, hXb⟩
        rw [hinter, Set.mem_singleton_iff] at hYm hXm
        exact hYm.trans hXm.symm
      by_cases hpar₁₂ : L₁ ∥ L₂
      · exact heq_of_npar (mt (baryLine_parallel_iff h h₂ h₃).mpr fun h₂₃ ↦ hnotpar ⟨hpar₁₂, h₂₃⟩)
          hY₂ hY₃ hX₂ hX₃
      · exact heq_of_npar (mt (baryLine_parallel_iff h h₁ h₂).mpr hpar₁₂) hY₁ hY₂ hX₁ hX₂
    · exact (hnotpar ⟨h₁₂, h₂₃⟩).elim
end AffineBarycentricLine

section EuclideanDistanceCalculus
variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Squared Euclidean norm of a homogeneous displacement vector $\mathrm{disp}_{A, B, C}(d_x, d_y)$
when $d_x + d_y + d_z = 0$:
$\|\mathrm{disp}_{A, B, C}(d_x, d_y)\|^2 = -(a^2 d_y d_z + b^2 d_z d_x + c^2 d_x d_y)$. -/
theorem norm_baryDisp_sq (A B C : P) {dx dy dz : ℝ} (hsum : dx + dy + dz = 0) :
    ‖baryDisp A B C dx dy‖ ^ 2 =
      -(dist B C ^ 2 * dy * dz + dist C A ^ 2 * dz * dx + dist A B ^ 2 * dx * dy) := by
  have htwoC := two_mul_innerFactorC A B C
  rw [innerFactorC_apply] at htwoC
  have hBC : ‖B -ᵥ C‖ ^ 2 = dist B C ^ 2 := by rw [dist_eq_norm_vsub V B C]
  have hAC : ‖A -ᵥ C‖ ^ 2 = dist C A ^ 2 := by rw [dist_comm C A, dist_eq_norm_vsub V A C]
  simp only [baryDisp_def, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, real_inner_smul_right, hBC, hAC]
  linear_combination dx * dy * htwoC + (dist B C ^ 2 * dy + dist C A ^ 2 * dx) * hsum

/-- Squared Euclidean distance between two normalized homogeneous barycentric points
($x_1 + y_1 + z_1 = 1$ and $x_2 + y_2 + z_2 = 1$). -/
theorem dist_baryPoint_sq_of_sum_eq_one (A B C : P) {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (h₁ : x₁ + y₁ + z₁ = 1) (h₂ : x₂ + y₂ + z₂ = 1) :
    dist (baryPoint A B C x₁ y₁ z₁) (baryPoint A B C x₂ y₂ z₂) ^ 2 =
      -(dist B C ^ 2 * (y₁ - y₂) * (z₁ - z₂) + dist C A ^ 2 * (z₁ - z₂) * (x₁ - x₂) +
        dist A B ^ 2 * (x₁ - x₂) * (y₁ - y₂)) := by
  rw [dist_eq_norm_vsub V, baryPoint_vsub_baryPoint_of_sum_eq_one A B C h₁ h₂, ← baryDisp_def]
  exact norm_baryDisp_sq A B C (dz := z₁ - z₂) (by linear_combination h₁ - h₂)
end EuclideanDistanceCalculus

section ConwayHeronEulerLine
section CommRingConway
variable {R : Type*} [CommRing R]

/-- Conway symbol $S_A(a, b, c) = b^2 + c^2 - a^2$ over a commutative ring $R$. -/
def conwaySA (a b c : R) : R := b ^ 2 + c ^ 2 - a ^ 2

/-- Definitional function-level unfolding of `EuclideanGeometry.conwaySA`. -/
theorem conwaySA_def : (conwaySA : R → R → R → R) = fun a b c ↦ b ^ 2 + c ^ 2 - a ^ 2 := by rfl

/-- Pointwise evaluation formula for `EuclideanGeometry.conwaySA`. -/
@[simp, grind =]
theorem conwaySA_apply (a b c : R) : conwaySA a b c = b ^ 2 + c ^ 2 - a ^ 2 := by rfl

/-- Conway symbol $S_B(a, b, c) = c^2 + a^2 - b^2$ over a commutative ring $R$. -/
def conwaySB (a b c : R) : R := c ^ 2 + a ^ 2 - b ^ 2

/-- Definitional function-level unfolding of `EuclideanGeometry.conwaySB`. -/
theorem conwaySB_def : (conwaySB : R → R → R → R) = fun a b c ↦ c ^ 2 + a ^ 2 - b ^ 2 := by rfl

/-- Pointwise evaluation formula for `EuclideanGeometry.conwaySB`. -/
@[simp, grind =]
theorem conwaySB_apply (a b c : R) : conwaySB a b c = c ^ 2 + a ^ 2 - b ^ 2 := by rfl

/-- Conway symbol $S_C(a, b, c) = a^2 + b^2 - c^2$ over a commutative ring $R$. -/
def conwaySC (a b c : R) : R := a ^ 2 + b ^ 2 - c ^ 2

/-- Definitional function-level unfolding of `EuclideanGeometry.conwaySC`. -/
theorem conwaySC_def : (conwaySC : R → R → R → R) = fun a b c ↦ a ^ 2 + b ^ 2 - c ^ 2 := by rfl

/-- Pointwise evaluation formula for `EuclideanGeometry.conwaySC`. -/
@[simp, grind =]
theorem conwaySC_apply (a b c : R) : conwaySC a b c = a ^ 2 + b ^ 2 - c ^ 2 := by rfl

/-- Heron's polynomial $H_{16}(a, b, c) = 2 a^2 b^2 + 2 b^2 c^2 + 2 c^2 a^2 - a^4 - b^4 - c^4$
over a commutative ring $R$. -/
def heronPoly16 (a b c : R) : R :=
  2 * a ^ 2 * b ^ 2 + 2 * b ^ 2 * c ^ 2 + 2 * c ^ 2 * a ^ 2 - a ^ 4 - b ^ 4 - c ^ 4

/-- Definitional function-level unfolding of `EuclideanGeometry.heronPoly16`. -/
theorem heronPoly16_def :
    (heronPoly16 : R → R → R → R) = fun a b c ↦
      2 * a ^ 2 * b ^ 2 + 2 * b ^ 2 * c ^ 2 + 2 * c ^ 2 * a ^ 2 - a ^ 4 - b ^ 4 - c ^ 4 := by rfl

/-- Pointwise evaluation formula for `EuclideanGeometry.heronPoly16`. -/
@[simp, grind =] theorem heronPoly16_apply (a b c : R) :
    heronPoly16 a b c =
      2 * a ^ 2 * b ^ 2 + 2 * b ^ 2 * c ^ 2 + 2 * c ^ 2 * a ^ 2 - a ^ 4 - b ^ 4 - c ^ 4 := by rfl

/-- Algebraic Euler-line linear form
$E_{a, b, c}(x, y, z) = S_A(S_B - S_C)x + S_B(S_C - S_A)y + S_C(S_A - S_B)z$ over $R$. -/
def eulerLineForm (a b c x y z : R) : R :=
  conwaySA a b c * (conwaySB a b c - conwaySC a b c) * x +
    conwaySB a b c * (conwaySC a b c - conwaySA a b c) * y +
    conwaySC a b c * (conwaySA a b c - conwaySB a b c) * z

/-- Definitional function-level unfolding of `EuclideanGeometry.eulerLineForm`. -/
theorem eulerLineForm_def :
    (eulerLineForm : R → R → R → R → R → R → R) = fun a b c x y z ↦
      conwaySA a b c * (conwaySB a b c - conwaySC a b c) * x +
        conwaySB a b c * (conwaySC a b c - conwaySA a b c) * y +
        conwaySC a b c * (conwaySA a b c - conwaySB a b c) * z := by rfl

/-- Pointwise evaluation formula for `EuclideanGeometry.eulerLineForm`. -/
@[simp, grind =] theorem eulerLineForm_apply (a b c x y z : R) :
    eulerLineForm a b c x y z =
      conwaySA a b c * (conwaySB a b c - conwaySC a b c) * x +
        conwaySB a b c * (conwaySC a b c - conwaySA a b c) * y +
        conwaySC a b c * (conwaySA a b c - conwaySB a b c) * z := by rfl

/-- Linear factorization $H_{16}(a, b, c) = (a + b + c)(-a + b + c)(a - b + c)(a + b - c)$. -/
theorem heronPoly16_eq_factored (a b c : R) :
    heronPoly16 a b c = (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) := by
  simp only [heronPoly16_apply]; ring

/-- Conway square identity $H_{16}(a, b, c) = 4 b^2 c^2 - S_A(a, b, c)^2$. -/
theorem heronPoly16_eq_four_mul_sq_sub_conwaySA_sq (a b c : R) :
    heronPoly16 a b c = 4 * b ^ 2 * c ^ 2 - conwaySA a b c ^ 2 := by
  simp only [heronPoly16_apply, conwaySA_apply]; ring

/-- Quadratic Conway identity $H_{16}(a, b, c) = S_B S_C + S_C S_A + S_A S_B$. -/
theorem heronPoly16_eq_sum_mul_conway (a b c : R) :
    heronPoly16 a b c = conwaySB a b c * conwaySC a b c + conwaySC a b c * conwaySA a b c +
      conwaySA a b c * conwaySB a b c := by
  simp only [heronPoly16_apply, conwaySA_apply, conwaySB_apply, conwaySC_apply]; ring

/-- Weighted Conway identity $H_{16}(a, b, c) = a^2 S_A + b^2 S_B + c^2 S_C$. -/
theorem heronPoly16_eq_sum_sq_mul_conway (a b c : R) :
    heronPoly16 a b c = a ^ 2 * conwaySA a b c + b ^ 2 * conwaySB a b c +
      c ^ 2 * conwaySC a b c := by
  simp only [heronPoly16_apply, conwaySA_apply, conwaySB_apply, conwaySC_apply]; ring

/-- `eulerLineForm a b c` vanishes at the centroid coordinate triple $(1, 1, 1)$. -/
theorem eulerLineForm_one_one_one (a b c : R) : eulerLineForm a b c 1 1 1 = 0 := by
  simp only [eulerLineForm_apply]; ring

/-- `eulerLineForm a b c` vanishes at $(a^2 S_A, b^2 S_B, c^2 S_C)$. -/
theorem eulerLineForm_circumcenter_weights (a b c : R) :
    eulerLineForm a b c (a ^ 2 * conwaySA a b c) (b ^ 2 * conwaySB a b c)
      (c ^ 2 * conwaySC a b c) = 0 := by
  simp only [eulerLineForm_apply, conwaySA_apply, conwaySB_apply, conwaySC_apply]; ring

/-- `eulerLineForm a b c` vanishes at $(S_B S_C, S_C S_A, S_A S_B)$. -/
theorem eulerLineForm_orthocenter_weights (a b c : R) :
    eulerLineForm a b c (conwaySB a b c * conwaySC a b c) (conwaySC a b c * conwaySA a b c)
      (conwaySA a b c * conwaySB a b c) = 0 := by
  simp only [eulerLineForm_apply]; ring
end CommRingConway

section RealConway
/-- For strictly positive real side lengths $a, b, c > 0$, all three coefficients of
`eulerLineForm a b c` vanish simultaneously if and only if $a = b = c$. -/
theorem eulerLine_coeffs_eq_zero_iff_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (conwaySA a b c * (conwaySB a b c - conwaySC a b c) = 0 ∧
      conwaySB a b c * (conwaySC a b c - conwaySA a b c) = 0 ∧
      conwaySC a b c * (conwaySA a b c - conwaySB a b c) = 0) ↔
      (a = b ∧ b = c) := by
  refine ⟨fun ⟨hA, hB, hC⟩ ↦ ?_, fun ⟨hab, hbc⟩ ↦ ?_⟩
  · simp only [conwaySA_apply, conwaySB_apply, conwaySC_apply] at hA hB hC
    have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
    have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
    have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
    have hfA : (b ^ 2 + c ^ 2 - a ^ 2) * (2 * (c ^ 2 - b ^ 2)) = 0 := by linear_combination hA
    have hfB : (c ^ 2 + a ^ 2 - b ^ 2) * (2 * (a ^ 2 - c ^ 2)) = 0 := by linear_combination hB
    have hfC : (a ^ 2 + b ^ 2 - c ^ 2) * (2 * (b ^ 2 - a ^ 2)) = 0 := by linear_combination hC
    have hcb : c ^ 2 = b ^ 2 := by
      rcases mul_eq_zero.mp hfA with hsA | hdA
      · have hac : a ^ 2 = c ^ 2 := by
          linarith [(mul_eq_zero.mp hfB).resolve_left (by linarith : c ^ 2 + a ^ 2 - b ^ 2 ≠ 0)]
        linarith [(mul_eq_zero.mp hfC).resolve_left (by linarith : a ^ 2 + b ^ 2 - c ^ 2 ≠ 0)]
      · linarith
    have hac : a ^ 2 = c ^ 2 := by
      rcases mul_eq_zero.mp hfB with hsB | hdB
      · linarith [(mul_eq_zero.mp hfC).resolve_left (by linarith : a ^ 2 + b ^ 2 - c ^ 2 ≠ 0)]
      · linarith
    exact ⟨(sq_eq_sq₀ ha.le hb.le).mp (hac.trans hcb), (sq_eq_sq₀ hb.le hc.le).mp hcb.symm⟩
  · subst hab; subst hbc
    simp only [conwaySA_apply, conwaySB_apply, conwaySC_apply, sub_self, mul_zero, and_self]
end RealConway

section EuclideanEulerLine
variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

private theorem mul_sq_dist_baryPoint_circumcenter (T : Affine.Triangle ℝ P)
    {u v w : ℝ} (huvw : u + v + w ≠ 0) :
    (u + v + w) ^ 2 *
        dist (baryPoint (T.points 0) (T.points 1) (T.points 2) u v w) T.circumcenter ^ 2 =
      (u + v + w) ^ 2 * T.circumradius ^ 2 -
        (dist (T.points 1) (T.points 2) ^ 2 * v * w +
          dist (T.points 2) (T.points 0) ^ 2 * u * w +
          dist (T.points 0) (T.points 1) ^ 2 * u * v) := by
  set O := T.circumcenter
  set R := T.circumradius
  have hv (i : Fin 3) : ‖T.points i -ᵥ O‖ ^ 2 = R ^ 2 := by
    rw [← dist_eq_norm_vsub V, T.dist_circumcenter_eq_circumradius i]
  have hij : ∀ i j : Fin 3, (2 : ℝ) * ⟪T.points i -ᵥ O, T.points j -ᵥ O⟫ =
      2 * R ^ 2 - dist (T.points i) (T.points j) ^ 2 := fun i j ↦ by
    have hd : dist (T.points i) (T.points j) ^ 2 =
        ‖(T.points i -ᵥ O) - (T.points j -ᵥ O)‖ ^ 2 := by
      rw [dist_eq_norm_vsub V, vsub_sub_vsub_cancel_right]
    rw [hd, norm_sub_sq_real, hv i, hv j]; ring
  have hsmul : (u + v + w) • (baryPoint (T.points 0) (T.points 1) (T.points 2) u v w -ᵥ O) =
      u • (T.points 0 -ᵥ O) + v • (T.points 1 -ᵥ O) + w • (T.points 2 -ᵥ O) := by
    rw [baryPoint_vsub_right _ _ _ O huvw, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    have hc (x : ℝ) : (u + v + w) * ((u + v + w)⁻¹ * x) = x := by
      rw [← mul_assoc, mul_inv_cancel₀ huvw, one_mul]
    rw [hc u, hc v, hc w]
  have hnorm : (u + v + w) ^ 2 *
      dist (baryPoint (T.points 0) (T.points 1) (T.points 2) u v w) O ^ 2 =
      ‖u • (T.points 0 -ᵥ O) + v • (T.points 1 -ᵥ O) + w • (T.points 2 -ᵥ O)‖ ^ 2 := by
    rw [← hsmul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, dist_eq_norm_vsub V]
  simp only [hnorm, norm_add_sq_real, inner_add_left, real_inner_smul_left,
    real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hv 0, hv 1, hv 2,
    real_inner_comm (T.points 2 -ᵥ O) (T.points 0 -ᵥ O)]
  linear_combination u * v * hij 0 1 + u * w * hij 2 0 + v * w * hij 1 2

/-- Barycentric circumcenter-distance criterion: for $u + v + w \ne 0$, the point
$\mathrm{bary}_{P_0, P_1, P_2}(u, v, w)$ lies at distance `T.circumradius` from `T.circumcenter`
if and only if $a^2 v w + b^2 u w + c^2 u v = 0$. -/
theorem dist_baryPoint_circumcenter_eq_circumradius_iff (T : Affine.Triangle ℝ P)
    {u v w : ℝ} (huvw : u + v + w ≠ 0) :
    dist (baryPoint (T.points 0) (T.points 1) (T.points 2) u v w) T.circumcenter =
      T.circumradius ↔
      dist (T.points 1) (T.points 2) ^ 2 * v * w +
        dist (T.points 2) (T.points 0) ^ 2 * u * w +
        dist (T.points 0) (T.points 1) ^ 2 * u * v = 0 := by
  have hR_nonneg : 0 ≤ T.circumradius := by
    rw [← T.dist_circumcenter_eq_circumradius 0]; exact dist_nonneg
  rw [← sq_eq_sq₀ dist_nonneg hR_nonneg]
  have hid := mul_sq_dist_baryPoint_circumcenter T huvw
  refine ⟨fun heq ↦ by rw [heq] at hid; linarith,
    fun hzero ↦ mul_left_cancel₀ (pow_ne_zero 2 huvw) (by rwa [hzero, sub_zero] at hid)⟩

/-- Barycentric circumsphere criterion: for $u + v + w \ne 0$, the point
$\mathrm{bary}_{P_0, P_1, P_2}(u, v, w)$ belongs to `T.circumsphere` if and only if
$a^2 v w + b^2 u w + c^2 u v = 0$. -/
theorem baryPoint_mem_circumsphere_iff (T : Affine.Triangle ℝ P)
    {u v w : ℝ} (huvw : u + v + w ≠ 0) :
    baryPoint (T.points 0) (T.points 1) (T.points 2) u v w ∈ T.circumsphere ↔
      dist (T.points 1) (T.points 2) ^ 2 * v * w +
        dist (T.points 2) (T.points 0) ^ 2 * u * w +
        dist (T.points 0) (T.points 1) ^ 2 * u * v = 0 := by
  rw [EuclideanGeometry.mem_sphere, T.circumsphere_center, T.circumsphere_radius]
  exact dist_baryPoint_circumcenter_eq_circumradius_iff T huvw

/-- Euler-line vector ratio on a Euclidean triangle $T$:
$H(T) -_{\mathrm{v}} O(T) = 3(G(T) -_{\mathrm{v}} O(T))$. -/
theorem orthocenter_vsub_circumcenter (T : Affine.Triangle ℝ P) :
    T.orthocenter -ᵥ T.circumcenter = (3 : ℝ) • (T.centroid -ᵥ T.circumcenter) := by
  rw [T.orthocenter_eq_smul_vsub_vadd_circumcenter, vadd_vsub, Affine.Simplex.centroid]

/-- For every non-equilateral Euclidean triangle $T$, the affine line through `T.circumcenter` and
`T.orthocenter` coincides with the affine line through `T.circumcenter` and `T.centroid`. -/
theorem line_circumcenter_orthocenter_eq_line_circumcenter_centroid
    {T : Affine.Triangle ℝ P} (hT : ¬ T.Equilateral) :
    line[ℝ, T.circumcenter, T.orthocenter] = line[ℝ, T.circumcenter, T.centroid] := by
  have hGO : T.centroid ≠ T.circumcenter := mt T.centroid_eq_circumcenter_iff_equilateral.mp hT
  have hHO : T.orthocenter ≠ T.circumcenter := fun hEq ↦ by
    have hv : (3 : ℝ) • (T.centroid -ᵥ T.circumcenter) = 0 := by
      rw [← orthocenter_vsub_circumcenter, hEq, vsub_self]
    exact hGO (vsub_eq_zero_iff_eq.mp ((smul_eq_zero.mp hv).resolve_left (by norm_num)))
  have hH_mem : T.orthocenter ∈ line[ℝ, T.circumcenter, T.centroid] := by
    have hvadd : T.orthocenter = (3 : ℝ) • (T.centroid -ᵥ T.circumcenter) +ᵥ T.circumcenter := by
      rw [← orthocenter_vsub_circumcenter, vsub_vadd]
    rw [hvadd]; exact smul_vsub_vadd_mem_affineSpan_pair 3 T.circumcenter T.centroid
  exact affineSpan_pair_eq_of_right_mem_of_ne hH_mem hHO

private theorem two_mul_innerFactors_eq_conway (A B C : P) :
    2 * innerFactorA A B C = conwaySA (dist B C) (dist C A) (dist A B) ∧
    2 * innerFactorB A B C = conwaySB (dist B C) (dist C A) (dist A B) ∧
    2 * innerFactorC A B C = conwaySC (dist B C) (dist C A) (dist A B) :=
  ⟨by rw [two_mul_innerFactorA, conwaySA_apply]; ring,
    by rw [two_mul_innerFactorB, conwaySB_apply]; ring,
    by rw [two_mul_innerFactorC, conwaySC_apply]; ring⟩

/-- For every non-equilateral Euclidean triangle $T$ with side lengths
$(a, b, c) = (d(P_1, P_2), d(P_2, P_0), d(P_0, P_1))$ and Conway symbols $(S_A, S_B, S_C)$, the
Euler line `line[ℝ, T.circumcenter, T.centroid]` equals the homogeneous barycentric line with
coefficients $(S_A(S_B - S_C), S_B(S_C - S_A), S_C(S_A - S_B))$. -/
theorem line_circumcenter_centroid_eq_baryLine {T : Affine.Triangle ℝ P}
    (hT : ¬ T.Equilateral) :
    line[ℝ, T.circumcenter, T.centroid] =
      baryLine (triangle_affineIndependent T)
        (conwaySA (dist (T.points 1) (T.points 2)) (dist (T.points 2) (T.points 0))
            (dist (T.points 0) (T.points 1)) *
          (conwaySB (dist (T.points 1) (T.points 2)) (dist (T.points 2) (T.points 0))
            (dist (T.points 0) (T.points 1)) - conwaySC (dist (T.points 1) (T.points 2))
            (dist (T.points 2) (T.points 0)) (dist (T.points 0) (T.points 1))))
        (conwaySB (dist (T.points 1) (T.points 2)) (dist (T.points 2) (T.points 0))
            (dist (T.points 0) (T.points 1)) *
          (conwaySC (dist (T.points 1) (T.points 2)) (dist (T.points 2) (T.points 0))
            (dist (T.points 0) (T.points 1)) - conwaySA (dist (T.points 1) (T.points 2))
            (dist (T.points 2) (T.points 0)) (dist (T.points 0) (T.points 1))))
        (conwaySC (dist (T.points 1) (T.points 2)) (dist (T.points 2) (T.points 0))
            (dist (T.points 0) (T.points 1)) *
          (conwaySA (dist (T.points 1) (T.points 2)) (dist (T.points 2) (T.points 0))
            (dist (T.points 0) (T.points 1)) - conwaySB (dist (T.points 1) (T.points 2))
            (dist (T.points 2) (T.points 0)) (dist (T.points 0) (T.points 1)))) := by
  set A := T.points 0; set B := T.points 1; set C := T.points 2
  set a := dist B C; set b := dist C A; set c := dist A B
  have hABC := triangle_affineIndependent T
  obtain ⟨hSA, hSB, hSC⟩ := two_mul_innerFactors_eq_conway A B C
  have hO : T.circumcenter =
      baryPoint A B C (a ^ 2 * conwaySA a b c) (b ^ 2 * conwaySB a b c)
        (c ^ 2 * conwaySC a b c) := by
    rw [← baryCircumcenter_eq_circumcenter T, baryCircumcenter_def,
      ← dist_eq_norm_vsub V B C, ← dist_eq_norm_vsub V C A, ← dist_eq_norm_vsub V A B,
      ← baryPoint_smul A B C (two_ne_zero : (2 : ℝ) ≠ 0)]
    congr 1
    · linear_combination a ^ 2 * hSA
    · linear_combination b ^ 2 * hSB
    · linear_combination c ^ 2 * hSC
  have hG : T.centroid = baryPoint A B C 1 1 1 := (baryPoint_triangle_one_one_one T).symm
  have hOsum : a ^ 2 * conwaySA a b c + b ^ 2 * conwaySB a b c + c ^ 2 * conwaySC a b c ≠ 0 := by
    have hpos := circumcenter_weight_sum_pos hABC
    rw [← dist_eq_norm_vsub V B C, ← dist_eq_norm_vsub V C A, ← dist_eq_norm_vsub V A B] at hpos
    have hsum2 : a ^ 2 * conwaySA a b c + b ^ 2 * conwaySB a b c + c ^ 2 * conwaySC a b c =
        2 * (a ^ 2 * innerFactorA A B C + b ^ 2 * innerFactorB A B C +
          c ^ 2 * innerFactorC A B C) := by
      linear_combination a ^ 2 * hSA.symm + b ^ 2 * hSB.symm + c ^ 2 * hSC.symm
    rw [hsum2]; positivity
  have hOG' : baryPoint A B C (a ^ 2 * conwaySA a b c) (b ^ 2 * conwaySB a b c)
      (c ^ 2 * conwaySC a b c) ≠ baryPoint A B C 1 1 1 := by
    rw [← hO, ← hG]; exact Ne.symm (mt T.centroid_eq_circumcenter_iff_equilateral.mp hT)
  have hjoin := baryLine_baryCross_eq_line hABC hOsum (by norm_num) hOG'
  rw [← hO, ← hG] at hjoin
  rw [← hjoin, ← baryLine_smul hABC (two_ne_zero : (2 : ℝ) ≠ 0)]
  congr 1 <;> simp only [baryCross_fst, baryCross_snd_fst, baryCross_snd_snd,
    conwaySA_apply, conwaySB_apply, conwaySC_apply] <;> ring

/-- Homogeneous barycentric equation of the Euler line: for any non-equilateral Euclidean triangle
$T$ and $(x, y, z) \in \mathbb{R}^3$ with $x + y + z \ne 0$, `baryPoint P₀ P₁ P₂ x y z` belongs to
`line[ℝ, T.circumcenter, T.centroid]` if and only if `eulerLineForm a b c x y z = 0`. -/
theorem baryPoint_mem_eulerLine_iff {T : Affine.Triangle ℝ P} (hT : ¬ T.Equilateral)
    {x y z : ℝ} (hxyz : x + y + z ≠ 0) :
    baryPoint (T.points 0) (T.points 1) (T.points 2) x y z ∈
      line[ℝ, T.circumcenter, T.centroid] ↔
      eulerLineForm (dist (T.points 1) (T.points 2)) (dist (T.points 2) (T.points 0))
        (dist (T.points 0) (T.points 1)) x y z = 0 := by
  rw [line_circumcenter_centroid_eq_baryLine hT,
    baryPoint_mem_baryLine_iff (triangle_affineIndependent T) hxyz, eulerLineForm_apply]
end EuclideanEulerLine

section PlanarWitnesses
/-- Nontrivial positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)` for
`IsBaryNonDegenerate` (inducing a nonempty $1$-dimensional barycentric line vs. the empty
degenerate locus `(1, 1, 1)`). -/
theorem exists_isBaryNonDegenerate_and_not_euclideanFinTwo :
    (∃ (u v w : ℝ), IsBaryNonDegenerate u v w ∧
      (baryLine affineIndependent_rightIsoscelesVertices u v w :
        Set (EuclideanSpace ℝ (Fin 2))).Nonempty) ∧
    (∃ (u v w : ℝ), ¬ IsBaryNonDegenerate u v w ∧
      (baryLine affineIndependent_rightIsoscelesVertices u v w :
        Set (EuclideanSpace ℝ (Fin 2))) = ∅) := by
  have hnd : IsBaryNonDegenerate (1 : ℝ) 0 0 := by simp
  refine ⟨⟨1, 0, 0, hnd, baryLine_nonempty affineIndependent_rightIsoscelesVertices hnd⟩,
    ⟨1, 1, 1, by simp, Set.eq_empty_iff_forall_notMem.mpr fun X hmem ↦ ?_⟩⟩
  rcases (mem_baryLine_iff affineIndependent_rightIsoscelesVertices 1 1 1 X).mp hmem with ⟨hX, hf⟩
  have hsum := sum_spanBaryCoord affineIndependent_rightIsoscelesVertices ⟨X, hX⟩
  rw [Fin.sum_univ_three] at hsum; linarith

/-- Nontrivial positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)` for
`AreBaryParallel` and geometric parallelism of `baryLine`s. -/
theorem exists_areBaryParallel_and_not_euclideanFinTwo :
    (∃ (u₁ v₁ w₁ u₂ v₂ w₂ : ℝ),
      IsBaryNonDegenerate u₁ v₁ w₁ ∧ IsBaryNonDegenerate u₂ v₂ w₂ ∧
        AreBaryParallel u₁ v₁ w₁ u₂ v₂ w₂ ∧
        baryLine affineIndependent_rightIsoscelesVertices u₁ v₁ w₁ ∥
          baryLine affineIndependent_rightIsoscelesVertices u₂ v₂ w₂) ∧
    (∃ (u₁ v₁ w₁ u₂ v₂ w₂ : ℝ),
      IsBaryNonDegenerate u₁ v₁ w₁ ∧ IsBaryNonDegenerate u₂ v₂ w₂ ∧
        ¬ AreBaryParallel u₁ v₁ w₁ u₂ v₂ w₂ ∧
        ¬(baryLine affineIndependent_rightIsoscelesVertices u₁ v₁ w₁ ∥
          baryLine affineIndependent_rightIsoscelesVertices u₂ v₂ w₂)) := by
  have hnd₁ : IsBaryNonDegenerate (1 : ℝ) 0 0 := by simp
  have hnd₂ : IsBaryNonDegenerate (2 : ℝ) 1 1 := by simp
  have hnd₃ : IsBaryNonDegenerate (0 : ℝ) 1 0 := by simp
  have hpar : AreBaryParallel (1 : ℝ) 0 0 2 1 1 := by simp
  have hnpar : ¬ AreBaryParallel (1 : ℝ) 0 0 0 1 0 := by simp
  exact ⟨⟨1, 0, 0, 2, 1, 1, hnd₁, hnd₂, hpar,
      (baryLine_parallel_iff affineIndependent_rightIsoscelesVertices hnd₁ hnd₂).mpr hpar⟩,
    ⟨1, 0, 0, 0, 1, 0, hnd₁, hnd₃, hnpar,
      mt (baryLine_parallel_iff affineIndependent_rightIsoscelesVertices hnd₁ hnd₃).mp hnpar⟩⟩

/-- Nontrivial positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)` for Euler-line
membership on the non-equilateral right-isosceles triangle `rightIsoscelesTriangle`. -/
theorem exists_mem_and_notMem_eulerLine_rightIsoscelesTriangle :
    (∃ X : EuclideanSpace ℝ (Fin 2),
      X ∈ line[ℝ, rightIsoscelesTriangle.circumcenter, rightIsoscelesTriangle.centroid]) ∧
    (∃ X : EuclideanSpace ℝ (Fin 2),
      X ∉ line[ℝ, rightIsoscelesTriangle.circumcenter, rightIsoscelesTriangle.centroid]) := by
  refine ⟨⟨rightIsoscelesTriangle.orthocenter, ?_⟩,
    ⟨rightIsoscelesTriangle.points 1, ?_⟩⟩
  · rw [← line_circumcenter_orthocenter_eq_line_circumcenter_centroid
      not_equilateral_rightIsoscelesTriangle]
    exact right_mem_affineSpan_pair ℝ _ _
  · rw [← baryPoint_zero_one_zero (rightIsoscelesTriangle.points 0)
      (rightIsoscelesTriangle.points 1) (rightIsoscelesTriangle.points 2),
      baryPoint_mem_eulerLine_iff not_equilateral_rightIsoscelesTriangle (by norm_num)]
    rw [eulerLineForm_apply, conwaySA_apply, conwaySB_apply, conwaySC_apply]
    simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Fin.isValue,
      rightIsoscelesTriangle_points, rightIsoscelesVertices_zero, rightIsoscelesVertices_one,
      rightIsoscelesVertices_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
end PlanarWitnesses
end ConwayHeronEulerLine
end EuclideanGeometry
