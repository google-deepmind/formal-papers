module

public import PaperLib.Geometry.Euclidean.Ellipse
public import PaperLib.Geometry.Euclidean.ProjectiveConic

/-!
# Confocal Conic Family and Pencil Eigenvalue Diagonalization

Confocal conic geometry in projective and affine coordinates, the oriented-ray phase space
$\mathcal{L}_{a, b} = \{(\alpha, p) \in \mathbb{R}^2 \mid \lambda_{a, b}(\alpha, p) > 0\}$ with
Joachimsthal parameter $\lambda_{a, b}(\alpha, p) = a^2 \sin^2\alpha + b^2 \cos^2\alpha - p^2$,
the pencil confocal matrix $M_O$ through an interior point $O$, its non-focal spectral trichotomy,
trigonometric diagonalization, and the universal tangency-curvature identity.

## Main declarations

* `Dynamics.confocalParam`, `Dynamics.ellipsePhaseSpace`, `Dynamics.isOpen_ellipsePhaseSpace`,
  `Dynamics.ellipseInterior`, `Dynamics.ellipseInterior_subset_axisEllipse`,
  `Dynamics.confocalConicMatrix`, `Dynamics.isOnConic_confocalConicMatrix_zero_iff`,
  `Dynamics.isOnConic_confocalConicMatrix_iff_div`,
  `Dynamics.isTangentToConic_confocalConicMatrix_iff`, `Dynamics.confocalTangencyProj`,
  `Dynamics.confocalTangencyProj_ne_zero`,
  `Dynamics.isOnConic_confocalConicMatrix_confocalTangencyProj`,
  `Dynamics.dotProduct_ray_confocalTangencyProj_eq_zero`.
* `Dynamics.confocalParam_pencil`, `Dynamics.IsFocusOfEllipse`,
  `Dynamics.isFocusOfEllipse_iff_eq_sqrt`, `Dynamics.isFocusOfEllipse_circle_iff`,
  `Dynamics.confocalPencilTrace`, `Dynamics.confocalPencilDisc`,
  `Dynamics.confocalEllipseParam`, `Dynamics.confocalHyperbolaParam`,
  `Dynamics.confocalPencilDisc_eq_zero_iff`,
  `Dynamics.confocalEllipseParam_lt_confocalHyperbolaParam`,
  `Dynamics.confocalEllipseParam_pos`, `Dynamics.confocalEllipseParam_le_sq_b`,
  `Dynamics.sq_b_le_confocalHyperbolaParam`, `Dynamics.confocalHyperbolaParam_le_sq_a`,
  `Dynamics.confocalEllipseParam_eq_sq_b_iff`, `Dynamics.confocalHyperbolaParam_eq_sq_b_iff`,
  `Dynamics.confocalHyperbolaParam_eq_sq_a_iff`, `Dynamics.confocalEllipseParam_circle`,
  `Dynamics.confocalHyperbolaParam_circle`, `Dynamics.exists_confocalParam_pencil_diag`,
  `Dynamics.confocalParam_pencil_diag_hyperbola`, `Dynamics.confocal_tangency_curvature_ellipse`,
  `Dynamics.confocal_tangency_curvature_hyperbola`, `Dynamics.ellipseImpactTime`,
  `Dynamics.ellipseImpactPoint`, `Dynamics.ellipseImpactPoint_mem_axisEllipseBoundary`,
  `Dynamics.ellipseImpactPoint_on_ray`, `Dynamics.ellipseImpactPoint_dot_normal`.

## References

* Gil Bor, Mark Spivakovsky, Serge Tabachnikov, *Cusps of caustics by reflection in ellipses*,
  arXiv:2406.11074 (2024) (source licensed under CC BY 4.0).
-/

public section

open Matrix Set

namespace Dynamics

/-! ### Confocal Conic Family and Phase Space -/

section ConfocalConics

/-- Joachimsthal confocal parameter
$\lambda_{a,b}(\alpha, p) = a^2 \sin^2\alpha + b^2 \cos^2\alpha - p^2$. -/
@[expose]
noncomputable def confocalParam (a b : ℝ) (r : ℝ × ℝ) : ℝ :=
  a ^ 2 * Real.sin r.1 ^ 2 + b ^ 2 * Real.cos r.1 ^ 2 - r.2 ^ 2

theorem confocalParam_def (a b : ℝ) (r : ℝ × ℝ) :
    confocalParam a b r = a ^ 2 * Real.sin r.1 ^ 2 + b ^ 2 * Real.cos r.1 ^ 2 - r.2 ^ 2 := rfl

@[simp, grind =]
theorem confocalParam_apply (a b α p : ℝ) :
    confocalParam a b (α, p) = a ^ 2 * Real.sin α ^ 2 + b ^ 2 * Real.cos α ^ 2 - p ^ 2 := rfl

/-- Circle specialization: `confocalParam a a r = a ^ 2 - r.2 ^ 2`. -/
theorem confocalParam_circle (a : ℝ) (r : ℝ × ℝ) : confocalParam a a r = a ^ 2 - r.2 ^ 2 := by
  rw [confocalParam_def]; linear_combination a ^ 2 * Real.sin_sq_add_cos_sq r.1

/-- Oriented-ray phase space $\mathcal{L}_{a, b} = \{r \mid \lambda_{a, b}(r) > 0\}$. -/
@[expose]
def ellipsePhaseSpace (a b : ℝ) : Set (ℝ × ℝ) := {r | 0 < confocalParam a b r}

theorem ellipsePhaseSpace_def (a b : ℝ) :
    ellipsePhaseSpace a b = {r | 0 < confocalParam a b r} := rfl

@[simp, grind =]
theorem mem_ellipsePhaseSpace_iff {a b : ℝ} {r : ℝ × ℝ} :
    r ∈ ellipsePhaseSpace a b ↔ 0 < confocalParam a b r := Iff.rfl

/-- The phase space `ellipsePhaseSpace a b` is open in $\mathbb{R} \times \mathbb{R}$. -/
theorem isOpen_ellipsePhaseSpace (a b : ℝ) : IsOpen (ellipsePhaseSpace a b) :=
  isOpen_lt continuous_const (by unfold confocalParam; fun_prop)

/-- $2\pi$-periodicity of `ellipsePhaseSpace` in the direction angle. -/
theorem add_two_pi_mem_ellipsePhaseSpace_iff (a b : ℝ) (r : ℝ × ℝ) :
    (r.1 + 2 * Real.pi, r.2) ∈ ellipsePhaseSpace a b ↔ r ∈ ellipsePhaseSpace a b := by
  simp [confocalParam_def]

/-- Invariance of `ellipsePhaseSpace` under $(\alpha, p) \mapsto (\alpha + \pi, -p)$. -/
theorem add_pi_neg_mem_ellipsePhaseSpace_iff (a b : ℝ) (r : ℝ × ℝ) :
    (r.1 + Real.pi, -r.2) ∈ ellipsePhaseSpace a b ↔ r ∈ ellipsePhaseSpace a b := by
  simp [confocalParam_def]

/-- Invariance of `ellipsePhaseSpace` under $(\alpha, p) \mapsto (-\alpha, -p)$. -/
theorem neg_neg_mem_ellipsePhaseSpace_iff (a b : ℝ) (r : ℝ × ℝ) :
    (-r.1, -r.2) ∈ ellipsePhaseSpace a b ↔ r ∈ ellipsePhaseSpace a b := by
  simp [confocalParam_def]

/-- Invariance of `ellipsePhaseSpace` under $(\alpha, p) \mapsto (\pi - \alpha, -p)$. -/
theorem pi_sub_neg_mem_ellipsePhaseSpace_iff (a b : ℝ) (r : ℝ × ℝ) :
    (Real.pi - r.1, -r.2) ∈ ellipsePhaseSpace a b ↔ r ∈ ellipsePhaseSpace a b := by
  simp [confocalParam_def]

/-- For a circle of radius $a > 0$, $r \in \mathcal{L}_{a, a} \iff |r.2| < a$. -/
theorem mem_ellipsePhaseSpace_circle_iff {a : ℝ} (ha : 0 < a) {r : ℝ × ℝ} :
    r ∈ ellipsePhaseSpace a a ↔ |r.2| < a := by
  rw [mem_ellipsePhaseSpace_iff, confocalParam_circle, sub_pos, ← sq_abs r.2,
    sq_lt_sq₀ (abs_nonneg r.2) ha.le]

/-- For the unit circle $a = b = 1$, $r \in \mathcal{L}_{1, 1} \iff |r.2| < 1$. -/
theorem mem_ellipsePhaseSpace_one_iff {r : ℝ × ℝ} :
    r ∈ ellipsePhaseSpace 1 1 ↔ |r.2| < 1 := mem_ellipsePhaseSpace_circle_iff zero_lt_one

/-- Open interior $\{q \in \mathbb{R}^2 \mid q_0^2 / a^2 + q_1^2 / b^2 < 1\}$ of the ellipse. -/
@[expose]
def ellipseInterior (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | q 0 ^ 2 / a ^ 2 + q 1 ^ 2 / b ^ 2 < 1}

theorem ellipseInterior_def (a b : ℝ) :
    ellipseInterior a b = {q | q 0 ^ 2 / a ^ 2 + q 1 ^ 2 / b ^ 2 < 1} := rfl

@[simp, grind =]
theorem mem_ellipseInterior_iff {a b : ℝ} {q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ ellipseInterior a b ↔ q 0 ^ 2 / a ^ 2 + q 1 ^ 2 / b ^ 2 < 1 := Iff.rfl

/-- The open ellipse interior `ellipseInterior a b` is open in $\mathbb{R}^2$. -/
theorem isOpen_ellipseInterior (a b : ℝ) : IsOpen (ellipseInterior a b) :=
  isOpen_lt ((((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).pow 2).div_const (a ^ 2)).add
    (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).pow 2).div_const (b ^ 2))) continuous_const

/-- The open ellipse interior is contained in `EuclideanGeometry.axisEllipse 0 a b`. -/
theorem ellipseInterior_subset_axisEllipse (a b : ℝ) :
    ellipseInterior a b ⊆ EuclideanGeometry.axisEllipse 0 a b := fun _ hq ↦ by
  rw [EuclideanGeometry.mem_axisEllipse_iff]; simpa using le_of_lt hq

/-- Projective conic matrix
$\mathrm{diag}(b^2 - \lambda, a^2 - \lambda, -(a^2 - \lambda)(b^2 - \lambda))$. -/
@[expose]
def confocalConicMatrix (a b lam : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![b ^ 2 - lam, a ^ 2 - lam, -(a ^ 2 - lam) * (b ^ 2 - lam)]

theorem confocalConicMatrix_def (a b lam : ℝ) :
    confocalConicMatrix a b lam =
      Matrix.diagonal ![b ^ 2 - lam, a ^ 2 - lam, -(a ^ 2 - lam) * (b ^ 2 - lam)] := rfl

@[simp, grind =]
theorem confocalConicMatrix_apply (a b lam : ℝ) (i j : Fin 3) :
    confocalConicMatrix a b lam i j =
      Matrix.diagonal ![b ^ 2 - lam, a ^ 2 - lam, -(a ^ 2 - lam) * (b ^ 2 - lam)] i j := rfl

/-- The confocal conic matrix `confocalConicMatrix a b lam` is symmetric. -/
theorem confocalConicMatrix_isSymm (a b lam : ℝ) : (confocalConicMatrix a b lam).IsSymm :=
  Matrix.isSymm_diagonal _

/-- Polynomial incidence equation for an affine point on `confocalConicMatrix a b lam`. -/
theorem isOnConic_confocalConicMatrix_iff (a b lam : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.IsOnConic (confocalConicMatrix a b lam) (EuclideanGeometry.affineToProj q) ↔
      (b ^ 2 - lam) * q 0 ^ 2 + (a ^ 2 - lam) * q 1 ^ 2 - (a ^ 2 - lam) * (b ^ 2 - lam) = 0 := by
  rw [EuclideanGeometry.isOnConic_iff, confocalConicMatrix_def]
  simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three,
    EuclideanGeometry.affineToProj_zero, EuclideanGeometry.affineToProj_one,
    EuclideanGeometry.affineToProj_two, Matrix.cons_val]
  constructor <;> intro h <;> linarith

private lemma conic_poly_iff_div {u v x y : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    v * x ^ 2 + u * y ^ 2 - u * v = 0 ↔ x ^ 2 / u + y ^ 2 / v = 1 :=
  ⟨fun h ↦ by field_simp [hu, hv]; linarith, fun h ↦ by
    have hmul := congrArg (· * (u * v)) h
    have hlhs : (x ^ 2 / u + y ^ 2 / v) * (u * v) = v * x ^ 2 + u * y ^ 2 := by field_simp [hu, hv]
    linarith⟩

/-- For $a, b \ne 0$, incidence on `confocalConicMatrix a b 0` coincides with
`EuclideanGeometry.axisEllipseBoundary 0 a b`. -/
theorem isOnConic_confocalConicMatrix_zero_iff {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.IsOnConic (confocalConicMatrix a b 0) (EuclideanGeometry.affineToProj q) ↔
      q ∈ EuclideanGeometry.axisEllipseBoundary 0 a b := by
  rw [isOnConic_confocalConicMatrix_iff, EuclideanGeometry.mem_axisEllipseBoundary_iff]
  simpa only [sub_zero, PiLp.zero_apply] using conic_poly_iff_div (pow_ne_zero 2 ha)
    (pow_ne_zero 2 hb) (x := q 0) (y := q 1)

/-- For $\lambda \ne a^2, b^2$, incidence on `confocalConicMatrix a b lam` is equivalent to
$q_0^2 / (a^2 - \lambda) + q_1^2 / (b^2 - \lambda) = 1$. -/
theorem isOnConic_confocalConicMatrix_iff_div {a b lam : ℝ} (ha : lam ≠ a ^ 2) (hb : lam ≠ b ^ 2)
    (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.IsOnConic (confocalConicMatrix a b lam) (EuclideanGeometry.affineToProj q) ↔
      q 0 ^ 2 / (a ^ 2 - lam) + q 1 ^ 2 / (b ^ 2 - lam) = 1 := by
  rw [isOnConic_confocalConicMatrix_iff]
  exact conic_poly_iff_div (sub_ne_zero.mpr ha.symm) (sub_ne_zero.mpr hb.symm)

/-- Dual tangency: `![sin r.1, -cos r.1, -r.2]` is tangent to `confocalConicMatrix a b lam` iff
$(a^2 - \lambda)(b^2 - \lambda)(\lambda_{a,b}(r) - \lambda) = 0$. -/
theorem isTangentToConic_confocalConicMatrix_iff (a b lam : ℝ) (r : ℝ × ℝ) :
    EuclideanGeometry.IsTangentToConic (confocalConicMatrix a b lam)
        ![Real.sin r.1, -Real.cos r.1, -r.2] ↔
      (a ^ 2 - lam) * (b ^ 2 - lam) * (confocalParam a b r - lam) = 0 := by
  rw [EuclideanGeometry.isTangentToConic_iff, confocalConicMatrix_def]
  have hval : dotProduct ![Real.sin r.1, -Real.cos r.1, -r.2]
      ((Matrix.diagonal ![b ^ 2 - lam, a ^ 2 - lam, -(a ^ 2 - lam) * (b ^ 2 - lam)]).adjugate.mulVec
        ![Real.sin r.1, -Real.cos r.1, -r.2]) =
      -((a ^ 2 - lam) * (b ^ 2 - lam) * (confocalParam a b r - lam)) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.adjugate_fin_three,
      Matrix.diagonal_apply, Fin.isValue, Matrix.cons_val, confocalParam_def]; norm_num
    linear_combination (a ^ 2 - lam) * (b ^ 2 - lam) * lam * Real.sin_sq_add_cos_sq r.1
  rw [hval, neg_eq_zero]

/-- Homogeneous projective tangency point
$((a^2 - \lambda)\sin\alpha,\; -(b^2 - \lambda)\cos\alpha,\; p)$. -/
@[expose]
noncomputable def confocalTangencyProj (a b lam : ℝ) (r : ℝ × ℝ) : Fin 3 → ℝ :=
  ![(a ^ 2 - lam) * Real.sin r.1, -(b ^ 2 - lam) * Real.cos r.1, r.2]

theorem confocalTangencyProj_def (a b lam : ℝ) (r : ℝ × ℝ) :
    confocalTangencyProj a b lam r =
      ![(a ^ 2 - lam) * Real.sin r.1, -(b ^ 2 - lam) * Real.cos r.1, r.2] := rfl

@[simp, grind =]
theorem confocalTangencyProj_zero (a b lam : ℝ) (r : ℝ × ℝ) :
    confocalTangencyProj a b lam r 0 = (a ^ 2 - lam) * Real.sin r.1 := rfl

@[simp, grind =]
theorem confocalTangencyProj_one (a b lam : ℝ) (r : ℝ × ℝ) :
    confocalTangencyProj a b lam r 1 = -(b ^ 2 - lam) * Real.cos r.1 := rfl

@[simp, grind =]
theorem confocalTangencyProj_two (a b lam : ℝ) (r : ℝ × ℝ) :
    confocalTangencyProj a b lam r 2 = r.2 := rfl

/-- For $\lambda \ne a^2, b^2$, `confocalTangencyProj a b lam r` is nonzero. -/
theorem confocalTangencyProj_ne_zero {a b lam : ℝ} (ha : lam ≠ a ^ 2) (hb : lam ≠ b ^ 2)
    (r : ℝ × ℝ) : confocalTangencyProj a b lam r ≠ 0 := fun h ↦ by
  have hs := (mul_eq_zero.mp (congrFun h 0)).resolve_left (sub_ne_zero.mpr ha.symm)
  have hc := (mul_eq_zero.mp (congrFun h 1)).resolve_left
    (neg_ne_zero.mpr (sub_ne_zero.mpr hb.symm))
  have hsc := Real.sin_sq_add_cos_sq r.1; rw [hs, hc] at hsc; norm_num at hsc

/-- When $\lambda_{a, b}(r) = \lambda$, `confocalTangencyProj a b lam r` lies on
`confocalConicMatrix a b lam`. -/
theorem isOnConic_confocalConicMatrix_confocalTangencyProj {a b lam : ℝ} {r : ℝ × ℝ}
    (hlam : confocalParam a b r = lam) :
    EuclideanGeometry.IsOnConic (confocalConicMatrix a b lam) (confocalTangencyProj a b lam r) := by
  rw [EuclideanGeometry.isOnConic_iff, confocalConicMatrix_def]
  simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three, confocalTangencyProj_zero,
    confocalTangencyProj_one, confocalTangencyProj_two, Matrix.cons_val]
  rw [confocalParam_def] at hlam
  linear_combination (a ^ 2 - lam) * (b ^ 2 - lam) * (hlam - lam * Real.sin_sq_add_cos_sq r.1)

/-- Pairing `![sin r.1, -cos r.1, -r.2] ⬝ᵥ confocalTangencyProj a b lam r = λ(r) - λ`. -/
theorem dotProduct_ray_confocalTangencyProj (a b lam : ℝ) (r : ℝ × ℝ) :
    dotProduct ![Real.sin r.1, -Real.cos r.1, -r.2] (confocalTangencyProj a b lam r) =
      confocalParam a b r - lam := by
  simp only [dotProduct, Fin.sum_univ_three, confocalTangencyProj_zero, confocalTangencyProj_one,
    confocalTangencyProj_two, Matrix.cons_val, confocalParam_def]
  linear_combination -lam * Real.sin_sq_add_cos_sq r.1

/-- When $\lambda_{a, b}(r) = \lambda$, `confocalTangencyProj a b lam r` is incident to the ray. -/
theorem dotProduct_ray_confocalTangencyProj_eq_zero {a b lam : ℝ} {r : ℝ × ℝ}
    (hlam : confocalParam a b r = lam) :
    dotProduct ![Real.sin r.1, -Real.cos r.1, -r.2] (confocalTangencyProj a b lam r) = 0 := by
  rw [dotProduct_ray_confocalTangencyProj, hlam, sub_self]

end ConfocalConics

/-! ### Pencil Confocal Matrix, Eigenvalues, and Non-Focal Trichotomy -/

section PencilEigenvalues

/-- Quadratic-form expansion of `confocalParam` along the ray pencil through $O \in \mathbb{R}^2$.
-/
theorem confocalParam_pencil (a b : ℝ) (O : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    confocalParam a b (α, O 0 * Real.sin α - O 1 * Real.cos α) =
      (a ^ 2 - O 0 ^ 2) * Real.sin α ^ 2 + 2 * O 0 * O 1 * Real.sin α * Real.cos α +
        (b ^ 2 - O 1 ^ 2) * Real.cos α ^ 2 := by rw [confocalParam_apply]; ring

/-- Predicate characterizing the foci of a centered ellipse with horizontal major axis
($b \le a$): $O_1 = 0 \land O_0^2 = a^2 - b^2$. -/
@[expose]
def IsFocusOfEllipse (a b : ℝ) (O : EuclideanSpace ℝ (Fin 2)) : Prop :=
  O 1 = 0 ∧ O 0 ^ 2 = a ^ 2 - b ^ 2

theorem isFocusOfEllipse_def (a b : ℝ) (O : EuclideanSpace ℝ (Fin 2)) :
    IsFocusOfEllipse a b O = (O 1 = 0 ∧ O 0 ^ 2 = a ^ 2 - b ^ 2) := rfl

@[simp, grind =]
theorem isFocusOfEllipse_iff {a b : ℝ} {O : EuclideanSpace ℝ (Fin 2)} :
    IsFocusOfEllipse a b O ↔ O 1 = 0 ∧ O 0 ^ 2 = a ^ 2 - b ^ 2 := Iff.rfl

/-- For $0 < b \le a$, $O \in \mathbb{R}^2$ is a focus iff $O = (\pm\sqrt{a^2 - b^2}, 0)$. -/
theorem isFocusOfEllipse_iff_eq_sqrt {a b : ℝ} (hb : 0 < b) (hba : b ≤ a)
    (O : EuclideanSpace ℝ (Fin 2)) :
    IsFocusOfEllipse a b O ↔ O = WithLp.toLp 2 ![Real.sqrt (a ^ 2 - b ^ 2), 0] ∨
      O = WithLp.toLp 2 ![-Real.sqrt (a ^ 2 - b ^ 2), 0] := by
  rw [isFocusOfEllipse_iff, ← Real.sq_sqrt (show 0 ≤ a ^ 2 - b ^ 2 by nlinarith),
    sq_eq_sq_iff_eq_or_eq_neg]
  exact ⟨fun ⟨h1, h0⟩ ↦ h0.imp (fun h ↦ by ext i; fin_cases i <;> simp [h, h1])
      (fun h ↦ by ext i; fin_cases i <;> simp [h, h1]), by rintro (rfl | rfl) <;> simp⟩

/-- For a circle $a = b$, the unique focus is the center $O = 0$. -/
theorem isFocusOfEllipse_circle_iff (a : ℝ) (O : EuclideanSpace ℝ (Fin 2)) :
    IsFocusOfEllipse a a O ↔ O = 0 := by
  rw [isFocusOfEllipse_iff, sub_self, sq_eq_zero_iff]
  exact ⟨fun ⟨h1, h0⟩ ↦ by ext i; fin_cases i <;> simp [h0, h1], fun h ↦ by simp [h]⟩

/-- Trace $(a^2 - O_0^2) + (b^2 - O_1^2)$ of the pencil confocal matrix $M_O$. -/
@[expose]
def confocalPencilTrace (a b : ℝ) (O : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (a ^ 2 - O 0 ^ 2) + (b ^ 2 - O 1 ^ 2)

theorem confocalPencilTrace_def (a b : ℝ) (O : EuclideanSpace ℝ (Fin 2)) :
    confocalPencilTrace a b O = (a ^ 2 - O 0 ^ 2) + (b ^ 2 - O 1 ^ 2) := rfl

/-- Discriminant $((a^2 - O_0^2) - (b^2 - O_1^2))^2 + 4 (O_0 O_1)^2$ of $M_O$. -/
@[expose]
def confocalPencilDisc (a b : ℝ) (O : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((a ^ 2 - O 0 ^ 2) - (b ^ 2 - O 1 ^ 2)) ^ 2 + 4 * (O 0 * O 1) ^ 2

theorem confocalPencilDisc_def (a b : ℝ) (O : EuclideanSpace ℝ (Fin 2)) :
    confocalPencilDisc a b O =
      ((a ^ 2 - O 0 ^ 2) - (b ^ 2 - O 1 ^ 2)) ^ 2 + 4 * (O 0 * O 1) ^ 2 := rfl

/-- Smaller eigenvalue $\lambda_E(O) = (\mathrm{tr}(M_O) - \sqrt{\Delta(M_O)}) / 2$ of $M_O$. -/
@[expose]
noncomputable def confocalEllipseParam (a b : ℝ) (O : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (confocalPencilTrace a b O - Real.sqrt (confocalPencilDisc a b O)) / 2

theorem confocalEllipseParam_def (a b : ℝ) (O : EuclideanSpace ℝ (Fin 2)) :
    confocalEllipseParam a b O =
      (confocalPencilTrace a b O - Real.sqrt (confocalPencilDisc a b O)) / 2 := rfl

/-- Larger eigenvalue $\lambda_H(O) = (\mathrm{tr}(M_O) + \sqrt{\Delta(M_O)}) / 2$ of $M_O$. -/
@[expose]
noncomputable def confocalHyperbolaParam (a b : ℝ) (O : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (confocalPencilTrace a b O + Real.sqrt (confocalPencilDisc a b O)) / 2

theorem confocalHyperbolaParam_def (a b : ℝ) (O : EuclideanSpace ℝ (Fin 2)) :
    confocalHyperbolaParam a b O =
      (confocalPencilTrace a b O + Real.sqrt (confocalPencilDisc a b O)) / 2 := rfl

private lemma confocalPencilDisc_nonneg (a b : ℝ) (O : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ confocalPencilDisc a b O := by rw [confocalPencilDisc_def]; positivity

private lemma sqrt_eq_iff {x y : ℝ} (hx : 0 ≤ x) : Real.sqrt x = y ↔ 0 ≤ y ∧ y ^ 2 = x :=
  ⟨fun h ↦ ⟨h ▸ Real.sqrt_nonneg x, by rw [← h, Real.sq_sqrt hx]⟩,
    fun ⟨hy, hsq⟩ ↦ (Real.sqrt_eq_iff_eq_sq hx hy).mpr hsq.symm⟩

private lemma confocalEllipseParam_add_confocalHyperbolaParam (a b : ℝ)
    (O : EuclideanSpace ℝ (Fin 2)) :
    confocalEllipseParam a b O + confocalHyperbolaParam a b O = confocalPencilTrace a b O := by
  rw [confocalEllipseParam_def, confocalHyperbolaParam_def]; ring

private lemma confocalEllipseParam_mul_confocalHyperbolaParam (a b : ℝ)
    (O : EuclideanSpace ℝ (Fin 2)) :
    confocalEllipseParam a b O * confocalHyperbolaParam a b O =
      a ^ 2 * b ^ 2 - b ^ 2 * O 0 ^ 2 - a ^ 2 * O 1 ^ 2 := by
  rw [confocalEllipseParam_def, confocalHyperbolaParam_def]
  have hsq := Real.sq_sqrt (confocalPencilDisc_nonneg a b O)
  rw [confocalPencilDisc_def] at hsq ⊢; rw [confocalPencilTrace_def]
  linear_combination -(1 / 4 : ℝ) * hsq

private lemma confocal_charpoly_factor (a b lam : ℝ) (O : EuclideanSpace ℝ (Fin 2)) :
    (b ^ 2 - lam) * O 0 ^ 2 + (a ^ 2 - lam) * O 1 ^ 2 - (a ^ 2 - lam) * (b ^ 2 - lam) =
      -((lam - confocalEllipseParam a b O) * (lam - confocalHyperbolaParam a b O)) := by
  have hadd := confocalEllipseParam_add_confocalHyperbolaParam a b O
  rw [confocalPencilTrace_def] at hadd
  linear_combination -lam * hadd + confocalEllipseParam_mul_confocalHyperbolaParam a b O

/-- When $b^2 \le a^2$, the pencil discriminant vanishes iff $O$ is a focus of the ellipse. -/
theorem confocalPencilDisc_eq_zero_iff {a b : ℝ} (hba : b ^ 2 ≤ a ^ 2)
    (O : EuclideanSpace ℝ (Fin 2)) : confocalPencilDisc a b O = 0 ↔ IsFocusOfEllipse a b O := by
  rw [confocalPencilDisc_def, isFocusOfEllipse_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h0⟩ ↦ by rw [h1, h0]; ring⟩
  have h1 : (a ^ 2 - O 0 ^ 2) - (b ^ 2 - O 1 ^ 2) = 0 := by nlinarith
  rcases mul_eq_zero.mp (by nlinarith : O 0 * O 1 = 0) with h0 | h1'
  · have hO1 : O 1 = 0 := by nlinarith [sq_nonneg (O 1)]
    exact ⟨hO1, by nlinarith [h0, hO1]⟩
  · exact ⟨h1', by nlinarith [h1']⟩

/-- Ordering $\lambda_E(O) \le \lambda_H(O)$ holds unconditionally. -/
theorem confocalEllipseParam_le_confocalHyperbolaParam (a b : ℝ) (O : EuclideanSpace ℝ (Fin 2)) :
    confocalEllipseParam a b O ≤ confocalHyperbolaParam a b O := by
  rw [confocalEllipseParam_def, confocalHyperbolaParam_def]
  linarith [Real.sqrt_nonneg (confocalPencilDisc a b O)]

/-- For $0 < b \le a$, a non-focal point $O \in \mathbb{R}^2$ has $\lambda_E(O) < \lambda_H(O)$. -/
theorem confocalEllipseParam_lt_confocalHyperbolaParam {a b : ℝ} (hb : 0 < b) (hba : b ≤ a)
    {O : EuclideanSpace ℝ (Fin 2)} (hO : ¬ IsFocusOfEllipse a b O) :
    confocalEllipseParam a b O < confocalHyperbolaParam a b O := by
  have hdisc_pos : 0 < confocalPencilDisc a b O := lt_of_le_of_ne (confocalPencilDisc_nonneg a b O)
    (Ne.symm (by rw [ne_eq, confocalPencilDisc_eq_zero_iff (by nlinarith)]; exact hO))
  rw [confocalEllipseParam_def, confocalHyperbolaParam_def]
  linarith [Real.sqrt_pos.mpr hdisc_pos]

/-- For $0 < b \le a$ and $O \in \mathrm{ellipseInterior}(a, b)$, $\lambda_E(O) > 0$. -/
theorem confocalEllipseParam_pos {a b : ℝ} (hb : 0 < b) (hba : b ≤ a)
    {O : EuclideanSpace ℝ (Fin 2)} (hO : O ∈ ellipseInterior a b) :
    0 < confocalEllipseParam a b O := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
  rw [mem_ellipseInterior_iff] at hO
  have hdet : 0 < a ^ 2 * b ^ 2 - b ^ 2 * O 0 ^ 2 - a ^ 2 * O 1 ^ 2 := by
    have hmul := mul_lt_mul_of_pos_right hO (mul_pos ha2 hb2)
    have hlhs : (O 0 ^ 2 / a ^ 2 + O 1 ^ 2 / b ^ 2) * (a ^ 2 * b ^ 2) =
        b ^ 2 * O 0 ^ 2 + a ^ 2 * O 1 ^ 2 := by field_simp [ha.ne', hb.ne']
    linarith
  have htr : 0 < confocalPencilTrace a b O := by
    rw [confocalPencilTrace_def]
    have h0 : O 0 ^ 2 < a ^ 2 := (div_lt_one ha2).mp
      (lt_of_le_of_lt (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hb2.le)) hO)
    have h1 : O 1 ^ 2 < b ^ 2 := (div_lt_one hb2).mp
      (lt_of_le_of_lt (le_add_of_nonneg_left (div_nonneg (sq_nonneg _) ha2.le)) hO)
    linarith
  nlinarith [confocalEllipseParam_mul_confocalHyperbolaParam a b O,
    confocalEllipseParam_add_confocalHyperbolaParam a b O,
    confocalEllipseParam_le_confocalHyperbolaParam a b O]

private lemma confocal_params_bracket_sq_b {a b : ℝ} (hba : b ^ 2 ≤ a ^ 2)
    (O : EuclideanSpace ℝ (Fin 2)) :
    confocalEllipseParam a b O ≤ b ^ 2 ∧ b ^ 2 ≤ confocalHyperbolaParam a b O := by
  have hprod : (b ^ 2 - confocalEllipseParam a b O) * (b ^ 2 - confocalHyperbolaParam a b O) =
      -(a ^ 2 - b ^ 2) * O 1 ^ 2 := by linear_combination confocal_charpoly_factor a b (b ^ 2) O
  have hle := confocalEllipseParam_le_confocalHyperbolaParam a b O
  have hnp : (b ^ 2 - confocalEllipseParam a b O) * (b ^ 2 - confocalHyperbolaParam a b O) ≤ 0 := by
    rw [hprod]; nlinarith [sq_nonneg (O 1)]
  constructor <;> by_contra h <;> push Not at h <;> nlinarith

/-- For $0 < b \le a$, $\lambda_E(O) \le b^2$. -/
theorem confocalEllipseParam_le_sq_b {a b : ℝ} (hb : 0 < b) (hba : b ≤ a)
    (O : EuclideanSpace ℝ (Fin 2)) : confocalEllipseParam a b O ≤ b ^ 2 :=
  (confocal_params_bracket_sq_b (by nlinarith) O).1

/-- For $0 < b \le a$, $b^2 \le \lambda_H(O)$. -/
theorem sq_b_le_confocalHyperbolaParam {a b : ℝ} (hb : 0 < b) (hba : b ≤ a)
    (O : EuclideanSpace ℝ (Fin 2)) : b ^ 2 ≤ confocalHyperbolaParam a b O :=
  (confocal_params_bracket_sq_b (by nlinarith) O).2

/-- For $0 < b \le a$, $\lambda_H(O) \le a^2$. -/
theorem confocalHyperbolaParam_le_sq_a {a b : ℝ} (hb : 0 < b) (hba : b ≤ a)
    (O : EuclideanSpace ℝ (Fin 2)) : confocalHyperbolaParam a b O ≤ a ^ 2 := by
  have hprod : (a ^ 2 - confocalEllipseParam a b O) * (a ^ 2 - confocalHyperbolaParam a b O) =
      (a ^ 2 - b ^ 2) * O 0 ^ 2 := by linear_combination confocal_charpoly_factor a b (a ^ 2) O
  have hadd := confocalEllipseParam_add_confocalHyperbolaParam a b O
  rw [confocalPencilTrace_def] at hadd
  have hsum : confocalEllipseParam a b O + confocalHyperbolaParam a b O ≤ 2 * a ^ 2 := by
    nlinarith [sq_nonneg (O 0), sq_nonneg (O 1)]
  have hnn : 0 ≤ (a ^ 2 - confocalEllipseParam a b O) * (a ^ 2 - confocalHyperbolaParam a b O) := by
    rw [hprod]; exact mul_nonneg (by nlinarith) (sq_nonneg (O 0))
  by_contra h; push Not at h; nlinarith

/-- Exact boundary characterization for $0 < b \le a$:
$\lambda_E(O) = b^2 \iff O_1 = 0 \land O_0^2 \le a^2 - b^2$. -/
theorem confocalEllipseParam_eq_sq_b_iff {a b : ℝ} (hb : 0 < b) (hba : b ≤ a)
    (O : EuclideanSpace ℝ (Fin 2)) :
    confocalEllipseParam a b O = b ^ 2 ↔ O 1 = 0 ∧ O 0 ^ 2 ≤ a ^ 2 - b ^ 2 := by
  rw [confocalEllipseParam_def, show (confocalPencilTrace a b O -
      Real.sqrt (confocalPencilDisc a b O)) / 2 = b ^ 2 ↔
      Real.sqrt (confocalPencilDisc a b O) = confocalPencilTrace a b O - 2 * b ^ 2 from
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩, sqrt_eq_iff (confocalPencilDisc_nonneg a b O)]
  have hdiff : confocalPencilDisc a b O - (confocalPencilTrace a b O - 2 * b ^ 2) ^ 2 =
      4 * (a ^ 2 - b ^ 2) * O 1 ^ 2 := by rw [confocalPencilDisc_def, confocalPencilTrace_def]; ring
  rw [confocalPencilTrace_def] at hdiff ⊢
  refine ⟨fun ⟨hnn, heq⟩ ↦ ?_, fun ⟨hO1, hO0⟩ ↦ ⟨by rw [hO1]; linarith,
    by rw [hO1] at hdiff ⊢; linarith⟩⟩
  rcases eq_or_lt_of_le hba with rfl | hlt
  · exact ⟨by nlinarith [sq_nonneg (O 0), sq_nonneg (O 1)],
      by nlinarith [sq_nonneg (O 0), sq_nonneg (O 1)]⟩
  · have hO1 := sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (by linarith : (a ^ 2 - b ^ 2) * O 1 ^ 2 = 0)).resolve_left (by nlinarith))
    exact ⟨hO1, by nlinarith [hO1]⟩

/-- Exact boundary characterization for $0 < b < a$:
$\lambda_H(O) = b^2 \iff O_1 = 0 \land a^2 - b^2 \le O_0^2$. -/
theorem confocalHyperbolaParam_eq_sq_b_iff {a b : ℝ} (hb : 0 < b) (hba : b < a)
    (O : EuclideanSpace ℝ (Fin 2)) :
    confocalHyperbolaParam a b O = b ^ 2 ↔ O 1 = 0 ∧ a ^ 2 - b ^ 2 ≤ O 0 ^ 2 := by
  rw [confocalHyperbolaParam_def, show (confocalPencilTrace a b O +
      Real.sqrt (confocalPencilDisc a b O)) / 2 = b ^ 2 ↔
      Real.sqrt (confocalPencilDisc a b O) = 2 * b ^ 2 - confocalPencilTrace a b O from
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩, sqrt_eq_iff (confocalPencilDisc_nonneg a b O)]
  have hdiff : confocalPencilDisc a b O - (2 * b ^ 2 - confocalPencilTrace a b O) ^ 2 =
      4 * (a ^ 2 - b ^ 2) * O 1 ^ 2 := by rw [confocalPencilDisc_def, confocalPencilTrace_def]; ring
  rw [confocalPencilTrace_def] at hdiff ⊢
  refine ⟨fun ⟨hnn, heq⟩ ↦ ?_, fun ⟨hO1, hO0⟩ ↦ ⟨by rw [hO1]; linarith,
    by rw [hO1] at hdiff ⊢; linarith⟩⟩
  have hO1 := sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (by linarith : (a ^ 2 - b ^ 2) * O 1 ^ 2 = 0)).resolve_left (by nlinarith))
  exact ⟨hO1, by nlinarith [hO1]⟩

/-- Exact boundary characterization for $0 < b < a$: $\lambda_H(O) = a^2 \iff O_0 = 0$. -/
theorem confocalHyperbolaParam_eq_sq_a_iff {a b : ℝ} (hb : 0 < b) (hba : b < a)
    (O : EuclideanSpace ℝ (Fin 2)) : confocalHyperbolaParam a b O = a ^ 2 ↔ O 0 = 0 := by
  rw [confocalHyperbolaParam_def, show (confocalPencilTrace a b O +
      Real.sqrt (confocalPencilDisc a b O)) / 2 = a ^ 2 ↔
      Real.sqrt (confocalPencilDisc a b O) = 2 * a ^ 2 - confocalPencilTrace a b O from
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩, sqrt_eq_iff (confocalPencilDisc_nonneg a b O)]
  have hdiff : (2 * a ^ 2 - confocalPencilTrace a b O) ^ 2 - confocalPencilDisc a b O =
      4 * (a ^ 2 - b ^ 2) * O 0 ^ 2 := by rw [confocalPencilDisc_def, confocalPencilTrace_def]; ring
  have hnn : 0 ≤ 2 * a ^ 2 - confocalPencilTrace a b O := by
    rw [confocalPencilTrace_def]; nlinarith [sq_nonneg (O 0), sq_nonneg (O 1)]
  exact ⟨fun ⟨_, heq⟩ ↦ sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (by linarith : (a ^ 2 - b ^ 2) * O 0 ^ 2 = 0)).resolve_left (by nlinarith)),
    fun hO0 ↦ ⟨hnn, by rw [hO0] at hdiff; linarith⟩⟩

/-- Circle specialization: $\lambda_E(O) = a^2 - (O_0^2 + O_1^2)$. -/
theorem confocalEllipseParam_circle (a : ℝ) (O : EuclideanSpace ℝ (Fin 2)) :
    confocalEllipseParam a a O = a ^ 2 - (O 0 ^ 2 + O 1 ^ 2) := by
  rw [confocalEllipseParam_def, confocalPencilTrace_def, confocalPencilDisc_def,
    show ((a ^ 2 - O 0 ^ 2) - (a ^ 2 - O 1 ^ 2)) ^ 2 + 4 * (O 0 * O 1) ^ 2 =
      (O 0 ^ 2 + O 1 ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]; ring

/-- Circle specialization: $\lambda_H(O) = a^2$. -/
theorem confocalHyperbolaParam_circle (a : ℝ) (O : EuclideanSpace ℝ (Fin 2)) :
    confocalHyperbolaParam a a O = a ^ 2 := by
  rw [confocalHyperbolaParam_def, confocalPencilTrace_def, confocalPencilDisc_def,
    show ((a ^ 2 - O 0 ^ 2) - (a ^ 2 - O 1 ^ 2)) ^ 2 + 4 * (O 0 * O 1) ^ 2 =
      (O 0 ^ 2 + O 1 ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]; ring

private lemma exists_angle_cos_sin {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = x ∧ Real.sin θ = y := by
  have hx1 : -1 ≤ x := by nlinarith [sq_nonneg y]
  have hx2 : x ≤ 1 := by nlinarith [sq_nonneg y]
  have hsq : Real.sqrt (1 - x ^ 2) = |y| := by
    rw [show 1 - x ^ 2 = y ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases hy : 0 ≤ y
  · exact ⟨Real.arccos x, Real.cos_arccos hx1 hx2, by rw [Real.sin_arccos, hsq, abs_of_nonneg hy]⟩
  · exact ⟨-Real.arccos x, by rw [Real.cos_neg, Real.cos_arccos hx1 hx2],
      by rw [Real.sin_neg, Real.sin_arccos, hsq, abs_of_neg (lt_of_not_ge hy), neg_neg]⟩

/-- Trigonometric diagonalization of the ray pencil through a non-focal point $O$ ($0 < b \le a$).
-/
theorem exists_confocalParam_pencil_diag {a b : ℝ} (hb : 0 < b) (hba : b ≤ a)
    {O : EuclideanSpace ℝ (Fin 2)} (hO : ¬ IsFocusOfEllipse a b O) :
    ∃ αE : ℝ, ∀ α : ℝ, confocalParam a b (α, O 0 * Real.sin α - O 1 * Real.cos α) =
      confocalEllipseParam a b O +
        (confocalHyperbolaParam a b O - confocalEllipseParam a b O) * Real.sin (α - αE) ^ 2 := by
  have hdisc_pos : 0 < confocalPencilDisc a b O := lt_of_le_of_ne (confocalPencilDisc_nonneg a b O)
    (Ne.symm (by rw [ne_eq, confocalPencilDisc_eq_zero_iff (by nlinarith)]; exact hO))
  set d := Real.sqrt (confocalPencilDisc a b O)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hdisc_pos
  have hd_sq : d ^ 2 = confocalPencilDisc a b O := Real.sq_sqrt hdisc_pos.le
  set x := ((a ^ 2 - O 0 ^ 2) - (b ^ 2 - O 1 ^ 2)) / d; set y := -(2 * (O 0 * O 1)) / d
  obtain ⟨θ, hcos, hsin⟩ := exists_angle_cos_sin (x := x) (y := y)
    (by dsimp [x, y]; field_simp [hd_pos.ne']; rw [hd_sq, confocalPencilDisc_def]; ring)
  refine ⟨θ / 2, fun α ↦ ?_⟩
  rw [confocalParam_pencil, confocalEllipseParam_def, confocalHyperbolaParam_def,
    confocalPencilTrace_def]
  have h2α : Real.sin (α - θ / 2) ^ 2 = (1 - Real.cos (2 * α - θ)) / 2 := by
    have h1 := Real.cos_two_mul (α - θ / 2); rw [show 2 * (α - θ / 2) = 2 * α - θ by ring] at h1
    linarith [Real.sin_sq_add_cos_sq (α - θ / 2)]
  have hcos2α : Real.cos (2 * α) = Real.cos α ^ 2 - Real.sin α ^ 2 := by
    linarith [Real.cos_two_mul α, Real.sin_sq_add_cos_sq α]
  have hdx : d * x = (a ^ 2 - O 0 ^ 2) - (b ^ 2 - O 1 ^ 2) := mul_div_cancel₀ _ hd_pos.ne'
  have hdy : d * y = -(2 * (O 0 * O 1)) := mul_div_cancel₀ _ hd_pos.ne'
  rw [h2α, Real.cos_sub, hcos, hsin, hcos2α, Real.sin_two_mul]
  change (a ^ 2 - O 0 ^ 2) * Real.sin α ^ 2 + 2 * O 0 * O 1 * Real.sin α * Real.cos α +
      (b ^ 2 - O 1 ^ 2) * Real.cos α ^ 2 =
    ((a ^ 2 - O 0 ^ 2) + (b ^ 2 - O 1 ^ 2) - d) / 2 +
      (((a ^ 2 - O 0 ^ 2) + (b ^ 2 - O 1 ^ 2) + d) / 2 -
        ((a ^ 2 - O 0 ^ 2) + (b ^ 2 - O 1 ^ 2) - d) / 2) *
        ((1 - ((Real.cos α ^ 2 - Real.sin α ^ 2) * x + 2 * Real.sin α * Real.cos α * y)) / 2)
  linear_combination ((Real.cos α ^ 2 - Real.sin α ^ 2) / 2) * hdx +
    (Real.sin α * Real.cos α) * hdy +
    ((a ^ 2 - O 0 ^ 2) + (b ^ 2 - O 1 ^ 2)) / 2 * Real.sin_sq_add_cos_sq α

/-- Dual hyperbola form of the pencil diagonalization at $\alpha_H = \alpha_E + \pi / 2$. -/
theorem confocalParam_pencil_diag_hyperbola {a b αE : ℝ} {O : EuclideanSpace ℝ (Fin 2)}
    (hdiag : ∀ α : ℝ, confocalParam a b (α, O 0 * Real.sin α - O 1 * Real.cos α) =
      confocalEllipseParam a b O +
        (confocalHyperbolaParam a b O - confocalEllipseParam a b O) * Real.sin (α - αE) ^ 2)
    (α : ℝ) : confocalParam a b (α, O 0 * Real.sin α - O 1 * Real.cos α) =
      confocalHyperbolaParam a b O -
        (confocalHyperbolaParam a b O - confocalEllipseParam a b O) *
          Real.sin (α - (αE + Real.pi / 2)) ^ 2 := by
  rw [hdiag α, show Real.sin (α - αE) = Real.cos (α - (αE + Real.pi / 2)) by
    rw [show α - αE = (α - (αE + Real.pi / 2)) + Real.pi / 2 by ring, Real.sin_add_pi_div_two]]
  linear_combination (confocalHyperbolaParam a b O - confocalEllipseParam a b O) *
    Real.sin_sq_add_cos_sq (α - (αE + Real.pi / 2))

/-- The point $O$ lies on the confocal conic of parameter $\lambda_E(O)$. -/
theorem isOnConic_confocalConicMatrix_confocalEllipseParam (a b : ℝ)
    (O : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.IsOnConic (confocalConicMatrix a b (confocalEllipseParam a b O))
      (EuclideanGeometry.affineToProj O) := by
  rw [isOnConic_confocalConicMatrix_iff, confocal_charpoly_factor]; ring

/-- The point $O$ lies on the confocal conic of parameter $\lambda_H(O)$. -/
theorem isOnConic_confocalConicMatrix_confocalHyperbolaParam (a b : ℝ)
    (O : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.IsOnConic (confocalConicMatrix a b (confocalHyperbolaParam a b O))
      (EuclideanGeometry.affineToProj O) := by
  rw [isOnConic_confocalConicMatrix_iff, confocal_charpoly_factor]; ring

private lemma confocal_eigenvector_tangency_curvature {a b lam₁ lam₂ α₀ : ℝ}
    {O : EuclideanSpace ℝ (Fin 2)} (hsum : lam₁ + lam₂ = confocalPencilTrace a b O)
    (hdiag : ∀ α : ℝ, confocalParam a b (α, O 0 * Real.sin α - O 1 * Real.cos α) =
      lam₁ + (lam₂ - lam₁) * Real.sin (α - α₀) ^ 2)
    (ha : lam₁ ≠ a ^ 2) (hb : lam₁ ≠ b ^ 2) :
    let p₀ := O 0 * Real.sin α₀ - O 1 * Real.cos α₀
    p₀ ≠ 0 ∧ p₀ ^ 2 * (lam₂ - lam₁) = (a ^ 2 - lam₁) * (b ^ 2 - lam₁) ∧
      confocalTangencyProj a b lam₁ (α₀, p₀) = p₀ • EuclideanGeometry.affineToProj O := by
  set s := Real.sin α₀; set c := Real.cos α₀; set p₀ := O 0 * s - O 1 * c
  set A := a ^ 2 - O 0 ^ 2; set B := b ^ 2 - O 1 ^ 2; set C := O 0 * O 1
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq α₀
  have h0 : A * s ^ 2 + 2 * C * s * c + B * c ^ 2 = lam₁ := by
    have h := hdiag α₀; rw [confocalParam_pencil, sub_self, Real.sin_zero] at h
    dsimp [A, B, C, s, c]; linarith
  have hπ2 : A * c ^ 2 - 2 * C * s * c + B * s ^ 2 = lam₂ := by
    have h := hdiag (α₀ + Real.pi / 2)
    rw [confocalParam_pencil, show α₀ + Real.pi / 2 - α₀ = Real.pi / 2 by ring,
      Real.sin_pi_div_two, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two] at h
    dsimp [A, B, C, s, c]; linarith
  have hπ4 : (A - B) * s * c + C * (c ^ 2 - s ^ 2) = 0 := by
    have h := hdiag (α₀ + Real.pi / 4)
    rw [confocalParam_pencil, show α₀ + Real.pi / 4 - α₀ = Real.pi / 4 by ring,
      Real.sin_add, Real.cos_add, Real.sin_pi_div_four, Real.cos_pi_div_four] at h
    have h1 : (A * (s + c) ^ 2 + 2 * C * (s + c) * (c - s) + B * (c - s) ^ 2) *
        (Real.sqrt 2 ^ 2 / 4) = lam₁ + (lam₂ - lam₁) * (Real.sqrt 2 ^ 2 / 4) := by
      dsimp [A, B, C, s, c]; linarith
    rw [Real.sq_sqrt (by norm_num)] at h1; linarith
  have heig1 : (a ^ 2 - lam₁) * s = p₀ * O 0 := by
    have h : A * s + C * c - lam₁ * s = 0 := by
      linear_combination s * h0 + c * hπ4 - (A * s + C * c) * hsc
    dsimp [A, C, p₀] at h ⊢; linarith
  have heig2 : -(b ^ 2 - lam₁) * c = p₀ * O 1 := by
    have h : C * s + B * c - lam₁ * c = 0 := by
      linear_combination c * h0 - s * hπ4 - (C * s + B * c) * hsc
    dsimp [B, C, p₀] at h ⊢; linarith
  have hp_ne : p₀ ≠ 0 := fun hp0 ↦ by
    rw [hp0, zero_mul] at heig1 heig2
    have hs0 := (mul_eq_zero.mp heig1).resolve_left (sub_ne_zero.mpr ha.symm)
    have hc0 := (mul_eq_zero.mp heig2).resolve_left (neg_ne_zero.mpr (sub_ne_zero.mpr hb.symm))
    rw [hs0, hc0] at hsc; norm_num at hsc
  have hp_sq : p₀ ^ 2 = (a ^ 2 - lam₁) * s ^ 2 + (b ^ 2 - lam₁) * c ^ 2 := by
    dsimp [p₀]; linear_combination -s * heig1 + c * heig2
  have hcurv : p₀ ^ 2 * (lam₂ - lam₁) = (a ^ 2 - lam₁) * (b ^ 2 - lam₁) := by
    rw [confocalPencilTrace_def] at hsum
    linear_combination p₀ ^ 2 * hsum + ((a ^ 2 - lam₁) + (b ^ 2 - lam₁)) * hp_sq +
      (p₀ * O 0 + (a ^ 2 - lam₁) * s) * heig1 + (p₀ * O 1 - (b ^ 2 - lam₁) * c) * heig2 +
      (a ^ 2 - lam₁) * (b ^ 2 - lam₁) * hsc
  exact ⟨hp_ne, hcurv, by
    ext i; fin_cases i
    · simpa [s, p₀] using heig1
    · simpa [c, p₀] using heig2
    · simp⟩

/-- Universal tangency-curvature identity at $\lambda_E(O)$ ($0 < b \le a$, $\lambda_E < b^2$). -/
theorem confocal_tangency_curvature_ellipse {a b αE : ℝ} (hb : 0 < b) (hba : b ≤ a)
    {O : EuclideanSpace ℝ (Fin 2)} (hE_lt : confocalEllipseParam a b O < b ^ 2)
    (hdiag : ∀ α : ℝ, confocalParam a b (α, O 0 * Real.sin α - O 1 * Real.cos α) =
      confocalEllipseParam a b O +
        (confocalHyperbolaParam a b O - confocalEllipseParam a b O) * Real.sin (α - αE) ^ 2) :
    let lamE := confocalEllipseParam a b O; let lamH := confocalHyperbolaParam a b O
    let pE := O 0 * Real.sin αE - O 1 * Real.cos αE
    pE ≠ 0 ∧ pE ^ 2 * (lamH - lamE) = (a ^ 2 - lamE) * (b ^ 2 - lamE) ∧
      EuclideanGeometry.IsOnConic (confocalConicMatrix a b lamE)
        (EuclideanGeometry.affineToProj O) ∧
      confocalTangencyProj a b lamE (αE, pE) = pE • EuclideanGeometry.affineToProj O := by
  obtain ⟨hp, hcurv, hproj⟩ := confocal_eigenvector_tangency_curvature
    (confocalEllipseParam_add_confocalHyperbolaParam a b O) hdiag (by nlinarith) hE_lt.ne
  exact ⟨hp, hcurv, isOnConic_confocalConicMatrix_confocalEllipseParam a b O, hproj⟩

/-- Universal tangency-curvature identity at $\lambda_H(O)$ ($b^2 < \lambda_H < a^2$,
$\alpha_H = \alpha_E + \pi / 2$). -/
theorem confocal_tangency_curvature_hyperbola {a b αE : ℝ} {O : EuclideanSpace ℝ (Fin 2)}
    (hb_lt : b ^ 2 < confocalHyperbolaParam a b O) (hH_lt : confocalHyperbolaParam a b O < a ^ 2)
    (hdiag : ∀ α : ℝ, confocalParam a b (α, O 0 * Real.sin α - O 1 * Real.cos α) =
      confocalEllipseParam a b O +
        (confocalHyperbolaParam a b O - confocalEllipseParam a b O) * Real.sin (α - αE) ^ 2) :
    let lamE := confocalEllipseParam a b O; let lamH := confocalHyperbolaParam a b O
    let αH := αE + Real.pi / 2; let pH := O 0 * Real.sin αH - O 1 * Real.cos αH
    pH ≠ 0 ∧ pH ^ 2 * (lamE - lamH) = (a ^ 2 - lamH) * (b ^ 2 - lamH) ∧
      EuclideanGeometry.IsOnConic (confocalConicMatrix a b lamH)
        (EuclideanGeometry.affineToProj O) ∧
      confocalTangencyProj a b lamH (αH, pH) = pH • EuclideanGeometry.affineToProj O := by
  have hdiagH : ∀ α : ℝ, confocalParam a b (α, O 0 * Real.sin α - O 1 * Real.cos α) =
      confocalHyperbolaParam a b O + (confocalEllipseParam a b O - confocalHyperbolaParam a b O) *
        Real.sin (α - (αE + Real.pi / 2)) ^ 2 := fun α ↦ by
    rw [confocalParam_pencil_diag_hyperbola hdiag α]; ring
  have hsum := (add_comm _ _).trans (confocalEllipseParam_add_confocalHyperbolaParam a b O)
  obtain ⟨hp, hcurv, hproj⟩ :=
    confocal_eigenvector_tangency_curvature hsum hdiagH hH_lt.ne hb_lt.ne'
  exact ⟨hp, hcurv, isOnConic_confocalConicMatrix_confocalHyperbolaParam a b O, hproj⟩

end PencilEigenvalues

/-! ### Ellipse Boundary Impact Time and Point -/

section EllipseImpact

/-- Forward impact time along $r = (\alpha, p)$ to the centered ellipse with semi-axes $(a, b)$. -/
@[expose]
noncomputable def ellipseImpactTime (a b : ℝ) (r : ℝ × ℝ) : ℝ :=
  (-r.2 * (b ^ 2 - a ^ 2) * Real.sin r.1 * Real.cos r.1 +
      a * b * Real.sqrt (confocalParam a b r)) /
    (b ^ 2 * Real.cos r.1 ^ 2 + a ^ 2 * Real.sin r.1 ^ 2)

theorem ellipseImpactTime_def (a b : ℝ) (r : ℝ × ℝ) :
    ellipseImpactTime a b r = (-r.2 * (b ^ 2 - a ^ 2) * Real.sin r.1 * Real.cos r.1 +
      a * b * Real.sqrt (confocalParam a b r)) /
      (b ^ 2 * Real.cos r.1 ^ 2 + a ^ 2 * Real.sin r.1 ^ 2) := rfl

@[simp, grind =]
theorem ellipseImpactTime_apply (a b α p : ℝ) :
    ellipseImpactTime a b (α, p) = (-p * (b ^ 2 - a ^ 2) * Real.sin α * Real.cos α +
      a * b * Real.sqrt (confocalParam a b (α, p))) /
      (b ^ 2 * Real.cos α ^ 2 + a ^ 2 * Real.sin α ^ 2) := rfl

/-- Forward impact point $Q_{a,b}(r) \in \mathbb{R}^2$ where $r = (\alpha, p)$ exits the ellipse.
-/
@[expose]
noncomputable def ellipseImpactPoint (a b : ℝ) (r : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![r.2 * Real.sin r.1 + ellipseImpactTime a b r * Real.cos r.1,
    -r.2 * Real.cos r.1 + ellipseImpactTime a b r * Real.sin r.1]

theorem ellipseImpactPoint_def (a b : ℝ) (r : ℝ × ℝ) :
    ellipseImpactPoint a b r =
      WithLp.toLp 2 ![r.2 * Real.sin r.1 + ellipseImpactTime a b r * Real.cos r.1,
        -r.2 * Real.cos r.1 + ellipseImpactTime a b r * Real.sin r.1] := rfl

@[simp, grind =]
theorem ellipseImpactPoint_zero (a b : ℝ) (r : ℝ × ℝ) :
    ellipseImpactPoint a b r 0 = r.2 * Real.sin r.1 + ellipseImpactTime a b r * Real.cos r.1 := rfl

@[simp, grind =]
theorem ellipseImpactPoint_one (a b : ℝ) (r : ℝ × ℝ) :
    ellipseImpactPoint a b r 1 =
      -r.2 * Real.cos r.1 + ellipseImpactTime a b r * Real.sin r.1 := rfl

private lemma impact_denom_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (α : ℝ) :
    0 < b ^ 2 * Real.cos α ^ 2 + a ^ 2 * Real.sin α ^ 2 := by
  have hsc := Real.sin_sq_add_cos_sq α
  have hmin : 0 < min (a ^ 2) (b ^ 2) := lt_min (sq_pos_of_pos ha) (sq_pos_of_pos hb)
  nlinarith [min_le_left (a ^ 2) (b ^ 2), min_le_right (a ^ 2) (b ^ 2),
    sq_nonneg (Real.sin α), sq_nonneg (Real.cos α)]

/-- The impact point `ellipseImpactPoint a b r` lies on $x\sin\alpha - y\cos\alpha = p$. -/
theorem ellipseImpactPoint_on_ray (a b : ℝ) (r : ℝ × ℝ) :
    ellipseImpactPoint a b r 0 * Real.sin r.1 -
      ellipseImpactPoint a b r 1 * Real.cos r.1 = r.2 := by
  rw [ellipseImpactPoint_zero, ellipseImpactPoint_one]
  linear_combination r.2 * Real.sin_sq_add_cos_sq r.1

/-- Outward-normal dot product: $b^2 Q_0 \cos\alpha + a^2 Q_1 \sin\alpha = a b \sqrt{\lambda}$. -/
theorem ellipseImpactPoint_dot_normal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (r : ℝ × ℝ) :
    b ^ 2 * ellipseImpactPoint a b r 0 * Real.cos r.1 +
        a ^ 2 * ellipseImpactPoint a b r 1 * Real.sin r.1 =
      a * b * Real.sqrt (confocalParam a b r) := by
  have ht : (b ^ 2 * Real.cos r.1 ^ 2 + a ^ 2 * Real.sin r.1 ^ 2) * ellipseImpactTime a b r =
      -r.2 * (b ^ 2 - a ^ 2) * Real.sin r.1 * Real.cos r.1 +
        a * b * Real.sqrt (confocalParam a b r) := by
    rw [ellipseImpactTime_def]; exact mul_div_cancel₀ _ (impact_denom_pos ha hb r.1).ne'
  rw [ellipseImpactPoint_zero, ellipseImpactPoint_one]; linarith

/-- For $a, b > 0$ and $r \in \mathcal{L}_{a, b}$, the outward-normal dot product is positive. -/
theorem ellipseImpactPoint_dot_normal_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {r : ℝ × ℝ}
    (hr : r ∈ ellipsePhaseSpace a b) :
    0 < b ^ 2 * ellipseImpactPoint a b r 0 * Real.cos r.1 +
        a ^ 2 * ellipseImpactPoint a b r 1 * Real.sin r.1 := by
  rw [ellipseImpactPoint_dot_normal ha hb r]
  exact mul_pos (mul_pos ha hb) (Real.sqrt_pos.mpr hr)

/-- Polynomial boundary equation $b^2 Q_0^2 + a^2 Q_1^2 = a^2 b^2$ for `ellipseImpactPoint`. -/
theorem ellipseImpactPoint_eq_poly {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {r : ℝ × ℝ}
    (hr : r ∈ ellipsePhaseSpace a b) :
    b ^ 2 * ellipseImpactPoint a b r 0 ^ 2 + a ^ 2 * ellipseImpactPoint a b r 1 ^ 2 =
      a ^ 2 * b ^ 2 := by
  set D := b ^ 2 * Real.cos r.1 ^ 2 + a ^ 2 * Real.sin r.1 ^ 2
  have hD : D ≠ 0 := (impact_denom_pos ha hb r.1).ne'; set t := ellipseImpactTime a b r
  have ht : D * t = -r.2 * (b ^ 2 - a ^ 2) * Real.sin r.1 * Real.cos r.1 +
      a * b * Real.sqrt (confocalParam a b r) := mul_div_cancel₀ _ hD
  have hsq : Real.sqrt (confocalParam a b r) ^ 2 = confocalParam a b r := Real.sq_sqrt hr.le
  have hlam : confocalParam a b r =
      a ^ 2 * Real.sin r.1 ^ 2 + b ^ 2 * Real.cos r.1 ^ 2 - r.2 ^ 2 := confocalParam_def a b r
  rw [ellipseImpactPoint_zero, ellipseImpactPoint_one]
  have hmul : D * (b ^ 2 * (r.2 * Real.sin r.1 + t * Real.cos r.1) ^ 2 +
      a ^ 2 * (-r.2 * Real.cos r.1 + t * Real.sin r.1) ^ 2 - a ^ 2 * b ^ 2) = 0 := by
    dsimp [D] at ht ⊢
    linear_combination (D * t + r.2 * (b ^ 2 - a ^ 2) * Real.sin r.1 * Real.cos r.1 +
        a * b * Real.sqrt (confocalParam a b r)) * ht + a ^ 2 * b ^ 2 * (hsq + hlam) +
      a ^ 2 * b ^ 2 * r.2 ^ 2 * (Real.sin r.1 ^ 2 + Real.cos r.1 ^ 2 + 1) *
        Real.sin_sq_add_cos_sq r.1
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hD)

/-- For $a, b > 0$ and $r \in \mathcal{L}_{a, b}$, `ellipseImpactPoint a b r` lies on
`EuclideanGeometry.axisEllipseBoundary 0 a b`. -/
theorem ellipseImpactPoint_mem_axisEllipseBoundary {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {r : ℝ × ℝ} (hr : r ∈ ellipsePhaseSpace a b) :
    ellipseImpactPoint a b r ∈ EuclideanGeometry.axisEllipseBoundary 0 a b := by
  rw [EuclideanGeometry.mem_axisEllipseBoundary_iff]; simp only [PiLp.zero_apply, sub_zero]
  have hpoly := ellipseImpactPoint_eq_poly ha hb hr
  field_simp [pow_ne_zero 2 ha.ne', pow_ne_zero 2 hb.ne']; linarith

/-- Joachimsthal boundary identity: for $(x, y)$ on $b^2 x^2 + a^2 y^2 = a^2 b^2$,
$a^2 b^2 \lambda_{a,b}(\alpha, x\sin\alpha - y\cos\alpha) = (b^2 x\cos\alpha + a^2 y\sin\alpha)^2$.
-/
theorem joachimsthal_boundary_identity (a b x y α : ℝ)
    (hE : b ^ 2 * x ^ 2 + a ^ 2 * y ^ 2 = a ^ 2 * b ^ 2) :
    a ^ 2 * b ^ 2 * confocalParam a b (α, x * Real.sin α - y * Real.cos α) =
      (b ^ 2 * x * Real.cos α + a ^ 2 * y * Real.sin α) ^ 2 := by
  rw [confocalParam_apply]
  linear_combination -(a ^ 2 * Real.sin α ^ 2 + b ^ 2 * Real.cos α ^ 2) * hE

/-- Uniqueness of the forward boundary impact point from boundary incidence, ray incidence, and
positive outward-normal dot product. -/
theorem ellipseImpactPoint_eq_of_boundary {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {r : ℝ × ℝ} {x y : ℝ} (hE : b ^ 2 * x ^ 2 + a ^ 2 * y ^ 2 = a ^ 2 * b ^ 2)
    (hray : x * Real.sin r.1 - y * Real.cos r.1 = r.2)
    (hpos : 0 < b ^ 2 * x * Real.cos r.1 + a ^ 2 * y * Real.sin r.1) :
    ellipseImpactPoint a b r = WithLp.toLp 2 ![x, y] := by
  have hJ : a ^ 2 * b ^ 2 * confocalParam a b r =
      (b ^ 2 * x * Real.cos r.1 + a ^ 2 * y * Real.sin r.1) ^ 2 := by
    have := joachimsthal_boundary_identity a b x y r.1 hE; rwa [hray] at this
  have hsqrt : a * b * Real.sqrt (confocalParam a b r) =
      b ^ 2 * x * Real.cos r.1 + a ^ 2 * y * Real.sin r.1 := by
    have hlam : 0 ≤ confocalParam a b r := by nlinarith [sq_pos_of_pos (mul_pos ha hb)]
    have hsq : (a * b * Real.sqrt (confocalParam a b r)) ^ 2 =
        (b ^ 2 * x * Real.cos r.1 + a ^ 2 * y * Real.sin r.1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hlam]; linarith
    have hnn := mul_nonneg (mul_pos ha hb).le (Real.sqrt_nonneg (confocalParam a b r))
    nlinarith
  have hsc := Real.sin_sq_add_cos_sq r.1; set t := x * Real.cos r.1 + y * Real.sin r.1
  have ht : ellipseImpactTime a b r = t := by
    rw [ellipseImpactTime_def, div_eq_iff (impact_denom_pos ha hb r.1).ne', hsqrt]; dsimp [t]
    linear_combination (b ^ 2 - a ^ 2) * Real.sin r.1 * Real.cos r.1 * hray -
      (b ^ 2 * Real.cos r.1 * x + a ^ 2 * Real.sin r.1 * y) * hsc
  ext i; fin_cases i
  · change r.2 * Real.sin r.1 + ellipseImpactTime a b r * Real.cos r.1 = x
    rw [ht]; dsimp [t]; linear_combination -Real.sin r.1 * hray + x * hsc
  · change -r.2 * Real.cos r.1 + ellipseImpactTime a b r * Real.sin r.1 = y
    rw [ht]; dsimp [t]; linear_combination Real.cos r.1 * hray + y * hsc

end EllipseImpact

end Dynamics
