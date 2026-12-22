module

public import TauCeti.Analysis.InnerProductSpace.Trace.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Nil.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Einstein
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Weyl.Basic

import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Traceless Ricci Tensor and Orthogonal Curvature Decomposition

Hilbert–Schmidt pairings and squared norms on bilinear and quadrilinear forms
(`namespace LinearMap.BilinForm`), Kulkarni–Nomizu norm identities, the traceless Ricci tensor and
Einstein predicates (`namespace CovariantDerivative`), the Besse–Singer–Thorpe three-component
orthogonal curvature decomposition, and witnesses on round spheres and `TauCeti.Nil`.

## Main declarations
* `LinearMap.BilinForm.hilbertSchmidtInner`, `LinearMap.BilinForm.hilbertSchmidtNormSq`,
  `LinearMap.BilinForm.quadHilbertSchmidtInner`, `LinearMap.BilinForm.quadHilbertSchmidtNormSq`,
  `LinearMap.BilinForm.quadHilbertSchmidtInner_kulkarniNomizu_innerₗ`,
  `LinearMap.BilinForm.IsSymm.quadHilbertSchmidtNormSq_kulkarniNomizu_innerₗ`.
* `CovariantDerivative.tracelessRicciTensor`, `CovariantDerivative.IsEinsteinAt`,
  `CovariantDerivative.IsEinstein`, `CovariantDerivative.isEinsteinAt_tfae`,
  `CovariantDerivative.ricciTensor_hilbertSchmidtNormSq_eq`,
  `CovariantDerivative.riemannCurvatureTensor_eq_weyl_add_tracelessRicci_add_scalar`,
  `CovariantDerivative.riemannCurvatureTensor_hilbertSchmidtNormSq_eq_tracelessRicci`,
  `CovariantDerivative.riemannCurvatureTensor_hilbertSchmidtNormSq_eq_ricci`,
  `CovariantDerivative.exists_hasSectionalCurvatureAt_iff`,
  `CovariantDerivative.riemannCurvatureTensor_eq_zero_iff_weyl_einstein_scalar`.
* `TauCeti.isEinstein_sphere`, `TauCeti.riemannCurvatureTensor_hilbertSchmidtNormSq_sphere`,
  `TauCeti.Nil.not_isEinsteinAt`, `TauCeti.Nil.riemannCurvatureTensor_hilbertSchmidtNormSq`.

## References

* Valter Borges, *Rigidity of bach-flat gradient schouten solitons*, arXiv:2103.12796 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Bundle LinearMap.BilinForm Manifold Metric Module
open LinearMap (BilinForm BilinMap)
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace LinearMap.BilinForm


section BasisChange
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

private theorem sum_apply_mul_apply_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f g : W →ₗ[ℝ] ℝ) (b : OrthonormalBasis ι ℝ W) (c : OrthonormalBasis κ ℝ W) :
    ∑ i, f (b i) * g (b i) = ∑ k, f (c k) * g (c k) := by
  classical
  have hb (i : ι) : b i = ∑ k, ⟪c k, b i⟫ • c k := (c.sum_repr' (b i)).symm
  have horth (k l : κ) : ∑ i, ⟪c k, b i⟫ * ⟪c l, b i⟫ = ⟪c k, c l⟫ := by
    simpa only [real_inner_comm (b _)] using b.sum_inner_mul_inner (c k) (c l)
  calc ∑ i, f (b i) * g (b i)
      = ∑ k, ∑ l, f (c k) * g (c l) * ∑ i, ⟪c k, b i⟫ * ⟪c l, b i⟫ := by
          trans ∑ i, (∑ k, ⟪c k, b i⟫ * f (c k)) * (∑ l, ⟪c l, b i⟫ * g (c l))
          · exact Finset.sum_congr rfl fun i _ ↦ by
              conv_lhs => rw [hb i]; simp only [map_sum, map_smul, smul_eq_mul]
          · simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm.trans
              (Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring)
    _ = ∑ k, f (c k) * g (c k) := by
          simp only [horth, orthonormal_iff_ite.mp c.orthonormal, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private def shiftQuad (S : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun z u ↦ LinearMap.mk₂ ℝ (fun v w ↦ S u v w z)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp))
    (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)

private theorem sum4_shiftQuad {ι₁ ι₂ ι₃ κ₁ κ₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype κ₁] [Fintype κ₂]
    (S T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (b₁ : ι₁ → W) (b₂ : ι₂ → W)
    (b₃ : ι₃ → W)
    (c₁ : OrthonormalBasis κ₁ ℝ W) (c₂ : OrthonormalBasis κ₂ ℝ W) :
    ∑ i, ∑ j, ∑ k, ∑ l, S (b₁ i) (b₂ j) (b₃ k) (c₁ l) * T (b₁ i) (b₂ j) (b₃ k) (c₁ l) =
    ∑ l, ∑ i, ∑ j, ∑ k,
      shiftQuad S (c₂ l) (b₁ i) (b₂ j) (b₃ k) * shiftQuad T (c₂ l) (b₁ i) (b₂ j) (b₃ k) := by
  refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    (Finset.sum_congr rfl fun k _ ↦
      sum_apply_mul_apply_eq (S (b₁ i) (b₂ j) (b₃ k)) (T (b₁ i) (b₂ j) (b₃ k)) c₁ c₂).trans
        Finset.sum_comm).trans ?_
  exact (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans Finset.sum_comm
end BasisChange

section HilbertSchmidt
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The Hilbert–Schmidt inner product of two real bilinear forms on `W`, independent of the
orthonormal basis (`hilbertSchmidtInner_eq_sum`). -/
def hilbertSchmidtInner (h k : BilinForm ℝ W) : ℝ :=
  ∑ i, ∑ j, h (stdOrthonormalBasis ℝ W i) (stdOrthonormalBasis ℝ W j) *
    k (stdOrthonormalBasis ℝ W i) (stdOrthonormalBasis ℝ W j)

/-- Unfolding identity for `hilbertSchmidtInner` in the standard orthonormal basis. -/
theorem hilbertSchmidtInner_def (h k : BilinForm ℝ W) :
    hilbertSchmidtInner h k = ∑ i, ∑ j, h (stdOrthonormalBasis ℝ W i) (stdOrthonormalBasis ℝ W j) *
      k (stdOrthonormalBasis ℝ W i) (stdOrthonormalBasis ℝ W j) := (rfl)

/-- Orthonormal-basis formula for the Hilbert–Schmidt inner product on `BilinForm ℝ W`. -/
theorem hilbertSchmidtInner_eq_sum {ι : Type*} [Fintype ι]
    (h k : BilinForm ℝ W) (b : OrthonormalBasis ι ℝ W) :
    hilbertSchmidtInner h k = ∑ i, ∑ j, h (b i) (b j) * k (b i) (b j) := by
  let e := stdOrthonormalBasis ℝ W
  refine (Finset.sum_congr rfl fun i _ ↦ sum_apply_mul_apply_eq (h (e i)) (k (e i)) e b).trans ?_
  refine Finset.sum_comm.trans ((Finset.sum_congr rfl fun j _ ↦
    sum_apply_mul_apply_eq (h.flip (b j)) (k.flip (b j)) e b).trans Finset.sum_comm)

/-- Left zero law for `hilbertSchmidtInner`. -/
@[simp, grind =] theorem hilbertSchmidtInner_zero_left (k : BilinForm ℝ W) :
    hilbertSchmidtInner (0 : BilinForm ℝ W) k = 0 := by simp [hilbertSchmidtInner_def]

/-- Right zero law for `hilbertSchmidtInner`. -/
@[simp, grind =] theorem hilbertSchmidtInner_zero_right (h : BilinForm ℝ W) :
    hilbertSchmidtInner h (0 : BilinForm ℝ W) = 0 := by simp [hilbertSchmidtInner_def]

/-- Symmetry of the Hilbert–Schmidt inner product on bilinear forms. -/
theorem hilbertSchmidtInner_comm (h k : BilinForm ℝ W) :
    hilbertSchmidtInner h k = hilbertSchmidtInner k h := by
  rw [hilbertSchmidtInner_def, hilbertSchmidtInner_def]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Left additivity of `hilbertSchmidtInner`. -/
theorem hilbertSchmidtInner_add_left (h₁ h₂ k : BilinForm ℝ W) :
    hilbertSchmidtInner (h₁ + h₂) k = hilbertSchmidtInner h₁ k + hilbertSchmidtInner h₂ k := by
  simp only [hilbertSchmidtInner_def, LinearMap.add_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `hilbertSchmidtInner`. -/
theorem hilbertSchmidtInner_add_right (h k₁ k₂ : BilinForm ℝ W) :
    hilbertSchmidtInner h (k₁ + k₂) = hilbertSchmidtInner h k₁ + hilbertSchmidtInner h k₂ := by
  rw [hilbertSchmidtInner_comm, hilbertSchmidtInner_add_left, hilbertSchmidtInner_comm k₁,
    hilbertSchmidtInner_comm k₂]

/-- Left scalar homogeneity of `hilbertSchmidtInner`. -/
@[simp, grind =] theorem hilbertSchmidtInner_smul_left (c : ℝ) (h k : BilinForm ℝ W) :
    hilbertSchmidtInner (c • h) k = c * hilbertSchmidtInner h k := by
  simp only [hilbertSchmidtInner_def, LinearMap.smul_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum]

/-- Right scalar homogeneity of `hilbertSchmidtInner`. -/
@[simp, grind =] theorem hilbertSchmidtInner_smul_right (c : ℝ) (h k : BilinForm ℝ W) :
    hilbertSchmidtInner h (c • k) = c * hilbertSchmidtInner h k := by
  rw [hilbertSchmidtInner_comm, hilbertSchmidtInner_smul_left, hilbertSchmidtInner_comm]

/-- Pairing a bilinear form on the right with the metric `innerₗ W` yields its metric trace. -/
@[simp, grind =] theorem hilbertSchmidtInner_innerₗ_right (h : BilinForm ℝ W) :
    hilbertSchmidtInner h (innerₗ W) = BilinMap.metricTrace h := by
  classical
  let b := stdOrthonormalBasis ℝ W
  rw [hilbertSchmidtInner_eq_sum _ _ b, BilinMap.metricTrace_eq_sum h b]
  simp only [innerₗ_apply_apply, orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Pairing a bilinear form on the left with the metric `innerₗ W` yields its metric trace. -/
@[simp, grind =] theorem hilbertSchmidtInner_innerₗ_left (h : BilinForm ℝ W) :
    hilbertSchmidtInner (innerₗ W) h = BilinMap.metricTrace h := by
  rw [hilbertSchmidtInner_comm, hilbertSchmidtInner_innerₗ_right]

/-- The squared Hilbert–Schmidt norm `‖h‖_HS² = ⟨h, h⟩_HS` of a real bilinear form on `W`. -/
def hilbertSchmidtNormSq (h : BilinForm ℝ W) : ℝ := hilbertSchmidtInner h h

/-- Unfolding identity for `hilbertSchmidtNormSq`. -/
theorem hilbertSchmidtNormSq_def (h : BilinForm ℝ W) :
    hilbertSchmidtNormSq h = hilbertSchmidtInner h h := (rfl)

/-- Orthonormal-basis formula for the squared Hilbert–Schmidt norm on `BilinForm ℝ W`. -/
theorem hilbertSchmidtNormSq_eq_sum {ι : Type*} [Fintype ι]
    (h : BilinForm ℝ W) (b : OrthonormalBasis ι ℝ W) :
    hilbertSchmidtNormSq h = ∑ i, ∑ j, (h (b i) (b j)) ^ 2 := by
  rw [hilbertSchmidtNormSq_def, hilbertSchmidtInner_eq_sum _ _ b]; simp only [sq]

/-- The squared Hilbert–Schmidt norm of the zero bilinear form is `0`. -/
@[simp, grind =] theorem hilbertSchmidtNormSq_zero :
    hilbertSchmidtNormSq (0 : BilinForm ℝ W) = 0 := by simp [hilbertSchmidtNormSq_def]

/-- Scaling a bilinear form by `c` scales its squared Hilbert–Schmidt norm by `c ^ 2`. -/
@[simp, grind =] theorem hilbertSchmidtNormSq_smul (c : ℝ) (h : BilinForm ℝ W) :
    hilbertSchmidtNormSq (c • h) = c ^ 2 * hilbertSchmidtNormSq h := by
  rw [hilbertSchmidtNormSq_def, hilbertSchmidtInner_smul_left, hilbertSchmidtInner_smul_right,
    ← hilbertSchmidtNormSq_def]; ring

/-- The squared Hilbert–Schmidt norm of the inner-product form `innerₗ W` equals `finrank ℝ W`. -/
@[simp, grind =] theorem hilbertSchmidtNormSq_innerₗ :
    hilbertSchmidtNormSq (innerₗ W) = (Module.finrank ℝ W : ℝ) := by
  rw [hilbertSchmidtNormSq_def, hilbertSchmidtInner_innerₗ_right, BilinMap.metricTrace_inner]

/-- Nonnegativity of the squared Hilbert–Schmidt norm on bilinear forms. -/
theorem hilbertSchmidtNormSq_nonneg (h : BilinForm ℝ W) : 0 ≤ hilbertSchmidtNormSq h := by
  rw [hilbertSchmidtNormSq_eq_sum h (stdOrthonormalBasis ℝ W)]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Positive definiteness of `hilbertSchmidtNormSq`: `‖h‖_HS² = 0 ↔ h = 0`. -/
@[simp, grind =] theorem hilbertSchmidtNormSq_eq_zero_iff {h : BilinForm ℝ W} :
    hilbertSchmidtNormSq h = 0 ↔ h = 0 := by
  refine ⟨fun H ↦ ?_, fun H ↦ by rw [H, hilbertSchmidtNormSq_zero]⟩
  let b := stdOrthonormalBasis ℝ W
  rw [hilbertSchmidtNormSq_eq_sum h b,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _] at H
  ext u v; change h u v = (0 : ℝ); rw [← b.sum_repr' u, ← b.sum_repr' v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun j _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ ?_)
  have hij := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
    (H i (Finset.mem_univ i)) j (Finset.mem_univ j)
  rw [sq_eq_zero_iff.mp hij, mul_zero]

/-- The Hilbert–Schmidt inner product of two quadrilinear forms on `W`, independent of the
orthonormal basis (`quadHilbertSchmidtInner_eq_sum`). -/
def quadHilbertSchmidtInner (S T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l,
    S (stdOrthonormalBasis ℝ W i) (stdOrthonormalBasis ℝ W j)
      (stdOrthonormalBasis ℝ W k) (stdOrthonormalBasis ℝ W l) *
    T (stdOrthonormalBasis ℝ W i) (stdOrthonormalBasis ℝ W j)
      (stdOrthonormalBasis ℝ W k) (stdOrthonormalBasis ℝ W l)

/-- Unfolding identity for `quadHilbertSchmidtInner` in the standard orthonormal basis. -/
theorem quadHilbertSchmidtInner_def (S T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    quadHilbertSchmidtInner S T = ∑ i, ∑ j, ∑ k, ∑ l,
      S (stdOrthonormalBasis ℝ W i) (stdOrthonormalBasis ℝ W j)
        (stdOrthonormalBasis ℝ W k) (stdOrthonormalBasis ℝ W l) *
      T (stdOrthonormalBasis ℝ W i) (stdOrthonormalBasis ℝ W j)
        (stdOrthonormalBasis ℝ W k) (stdOrthonormalBasis ℝ W l) := (rfl)

/-- Orthonormal-basis formula for the Hilbert–Schmidt inner product on quadrilinear forms. -/
theorem quadHilbertSchmidtInner_eq_sum {ι : Type*} [Fintype ι]
    (S T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (b : OrthonormalBasis ι ℝ W) :
    quadHilbertSchmidtInner S T =
      ∑ i, ∑ j, ∑ k, ∑ l, S (b i) (b j) (b k) (b l) * T (b i) (b j) (b k) (b l) :=
  let e := stdOrthonormalBasis ℝ W
  (sum4_shiftQuad S T e e e e b).trans <| (sum4_shiftQuad _ _ b e e e b).trans <|
    (sum4_shiftQuad _ _ b b e e b).trans (sum4_shiftQuad _ _ b b b e b)

/-- Left zero law for `quadHilbertSchmidtInner`. -/
@[simp, grind =] theorem quadHilbertSchmidtInner_zero_left
    (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    quadHilbertSchmidtInner (0 : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) T = 0 := by
  simp [quadHilbertSchmidtInner_def]

/-- Right zero law for `quadHilbertSchmidtInner`. -/
@[simp, grind =] theorem quadHilbertSchmidtInner_zero_right
    (S : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    quadHilbertSchmidtInner S (0 : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) = 0 := by
  simp [quadHilbertSchmidtInner_def]

/-- Symmetry of the Hilbert–Schmidt inner product on quadrilinear forms. -/
theorem quadHilbertSchmidtInner_comm (S T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    quadHilbertSchmidtInner S T = quadHilbertSchmidtInner T S := by
  rw [quadHilbertSchmidtInner_def, quadHilbertSchmidtInner_def]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Left additivity of `quadHilbertSchmidtInner`. -/
theorem quadHilbertSchmidtInner_add_left (S₁ S₂ T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    quadHilbertSchmidtInner (S₁ + S₂) T =
      quadHilbertSchmidtInner S₁ T + quadHilbertSchmidtInner S₂ T := by
  simp only [quadHilbertSchmidtInner_def, LinearMap.add_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `quadHilbertSchmidtInner`. -/
theorem quadHilbertSchmidtInner_add_right (S T₁ T₂ : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    quadHilbertSchmidtInner S (T₁ + T₂) =
      quadHilbertSchmidtInner S T₁ + quadHilbertSchmidtInner S T₂ := by
  rw [quadHilbertSchmidtInner_comm, quadHilbertSchmidtInner_add_left,
    quadHilbertSchmidtInner_comm T₁, quadHilbertSchmidtInner_comm T₂]

/-- Left scalar homogeneity of `quadHilbertSchmidtInner`. -/
@[simp, grind =] theorem quadHilbertSchmidtInner_smul_left (c : ℝ)
    (S T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    quadHilbertSchmidtInner (c • S) T = c * quadHilbertSchmidtInner S T := by
  simp only [quadHilbertSchmidtInner_def, LinearMap.smul_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum]

/-- Right scalar homogeneity of `quadHilbertSchmidtInner`. -/
@[simp, grind =] theorem quadHilbertSchmidtInner_smul_right (c : ℝ)
    (S T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    quadHilbertSchmidtInner S (c • T) = c * quadHilbertSchmidtInner S T := by
  rw [quadHilbertSchmidtInner_comm, quadHilbertSchmidtInner_smul_left, quadHilbertSchmidtInner_comm]

/-- The squared Hilbert–Schmidt norm `‖T‖_HS² = ⟨T, T⟩_HS` of a quadrilinear form on `W`. -/
def quadHilbertSchmidtNormSq (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) : ℝ :=
  quadHilbertSchmidtInner T T

/-- Unfolding identity for `quadHilbertSchmidtNormSq`. -/
theorem quadHilbertSchmidtNormSq_def (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    quadHilbertSchmidtNormSq T = quadHilbertSchmidtInner T T := (rfl)

/-- Orthonormal-basis formula for the squared Hilbert–Schmidt norm on quadrilinear forms. -/
theorem quadHilbertSchmidtNormSq_eq_sum {ι : Type*} [Fintype ι]
    (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (b : OrthonormalBasis ι ℝ W) :
    quadHilbertSchmidtNormSq T = ∑ i, ∑ j, ∑ k, ∑ l, (T (b i) (b j) (b k) (b l)) ^ 2 := by
  rw [quadHilbertSchmidtNormSq_def, quadHilbertSchmidtInner_eq_sum _ _ b]; simp only [sq]

/-- The squared Hilbert–Schmidt norm of the zero quadrilinear form is `0`. -/
@[simp, grind =] theorem quadHilbertSchmidtNormSq_zero :
    quadHilbertSchmidtNormSq (0 : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) = 0 := by
  simp [quadHilbertSchmidtNormSq_def]

/-- Scaling a quadrilinear form by `c` scales its squared Hilbert–Schmidt norm by `c ^ 2`. -/
@[simp, grind =] theorem quadHilbertSchmidtNormSq_smul (c : ℝ)
    (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    quadHilbertSchmidtNormSq (c • T) = c ^ 2 * quadHilbertSchmidtNormSq T := by
  rw [quadHilbertSchmidtNormSq_def, quadHilbertSchmidtInner_smul_left,
    quadHilbertSchmidtInner_smul_right, ← quadHilbertSchmidtNormSq_def]; ring

/-- Nonnegativity of the squared Hilbert–Schmidt norm on quadrilinear forms. -/
theorem quadHilbertSchmidtNormSq_nonneg (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    0 ≤ quadHilbertSchmidtNormSq T := by
  rw [quadHilbertSchmidtNormSq_eq_sum T (stdOrthonormalBasis ℝ W)]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Positive definiteness of `quadHilbertSchmidtNormSq`: `‖T‖_HS² = 0 ↔ T = 0`. -/
@[simp, grind =] theorem quadHilbertSchmidtNormSq_eq_zero_iff
    {T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ} :
    quadHilbertSchmidtNormSq T = 0 ↔ T = 0 := by
  refine ⟨fun H ↦ ?_, fun H ↦ by rw [H, quadHilbertSchmidtNormSq_zero]⟩
  let b := stdOrthonormalBasis ℝ W
  rw [quadHilbertSchmidtNormSq_eq_sum T b,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ sq_nonneg _] at H
  ext u v w z; change T u v w z = (0 : ℝ)
  rw [← b.sum_repr' u, ← b.sum_repr' v, ← b.sum_repr' w, ← b.sum_repr' z]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun l _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ ↦
    mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦ mul_eq_zero_of_right _
      (Finset.sum_eq_zero fun i _ ↦ ?_)))
  have h₁ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp
    (H i (Finset.mem_univ i)) j (Finset.mem_univ j)
  have h₂ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp h₁ k (Finset.mem_univ k)
  have h₃ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h₂ l (Finset.mem_univ l)
  rw [sq_eq_zero_iff.mp h₃, mul_zero]

private theorem quadHilbertSchmidtNormSq_add_three_of_orth
    {A B C : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    (hAB : quadHilbertSchmidtInner A B = 0) (hAC : quadHilbertSchmidtInner A C = 0)
    (hBC : quadHilbertSchmidtInner B C = 0) :
    quadHilbertSchmidtNormSq (A + B + C) =
      quadHilbertSchmidtNormSq A + quadHilbertSchmidtNormSq B + quadHilbertSchmidtNormSq C := by
  have horth {S T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ}
      (hST : quadHilbertSchmidtInner S T = 0) :
      quadHilbertSchmidtNormSq (S + T) =
        quadHilbertSchmidtNormSq S + quadHilbertSchmidtNormSq T := by
    rw [quadHilbertSchmidtNormSq_def, quadHilbertSchmidtInner_add_left,
      quadHilbertSchmidtInner_add_right, quadHilbertSchmidtInner_add_right,
      quadHilbertSchmidtInner_comm T S, hST, ← quadHilbertSchmidtNormSq_def,
      ← quadHilbertSchmidtNormSq_def]; ring
  rw [horth (by rw [quadHilbertSchmidtInner_add_left, hAC, hBC, add_zero]), horth hAB]

/-- For any quadrilinear form `T` on `W` that is antisymmetric in its first pair and in its last
pair of arguments, and any bilinear form `h` on `W`, `<T, h ⊙ g>_HS` equals `4` times the pairing
of `h` with the Ricci-type contraction of `T`. -/
theorem quadHilbertSchmidtInner_kulkarniNomizu_innerₗ {ι : Type*} [Fintype ι]
    (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (h₁ : ∀ u v w z, T u v w z = -T v u w z) (h₂ : ∀ u v w z, T u v w z = -T u v z w)
    (h : BilinForm ℝ W) (b : OrthonormalBasis ι ℝ W) :
    quadHilbertSchmidtInner T (kulkarniNomizu h (innerₗ W)) =
      4 * ∑ i, ∑ j, h (b i) (b j) * ∑ k, T (b k) (b i) (b j) (b k) := by
  classical
  have hreord (F G : ι → ι → ι → ℝ) (hFG : ∀ i j k, F i k j = h (b i) (b j) * G i j k) :
      ∑ i, ∑ k, ∑ j, F i k j = ∑ i, ∑ j, h (b i) (b j) * ∑ k, G i j k := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm.trans ?_
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ hFG i j k
  rw [quadHilbertSchmidtInner_eq_sum _ _ b]
  simp only [kulkarniNomizu_apply, innerₗ_apply_apply, mul_sub, mul_add, ← mul_assoc,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hterm₁ : ∑ a, ∑ c, ∑ d, ∑ q, T (b a) (b c) (b d) (b q) * h (b a) (b q) * ⟪b c, b d⟫ =
      ∑ i, ∑ j, h (b i) (b j) * ∑ k, T (b k) (b i) (b j) (b k) := by
    refine (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦
      Finset.sum_comm).trans ?_
    simp only [orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact hreord _ _ fun i j k ↦ by rw [h₁ (b i) (b k), h₂ (b k) (b i)]; ring
  have hterm₂ : ∑ a, ∑ c, ∑ d, ∑ q, T (b a) (b c) (b d) (b q) * h (b c) (b d) * ⟪b a, b q⟫ =
      ∑ i, ∑ j, h (b i) (b j) * ∑ k, T (b k) (b i) (b j) (b k) := by
    simp only [orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_comm.trans (hreord _ _ fun _ _ _ ↦ mul_comm _ _)
  have hterm₃ : ∑ a, ∑ c, ∑ d, ∑ q, T (b a) (b c) (b d) (b q) * h (b a) (b d) * ⟪b c, b q⟫ =
      -∑ i, ∑ j, h (b i) (b j) * ∑ k, T (b k) (b i) (b j) (b k) := by
    simp only [orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simpa only [mul_neg, Finset.sum_neg_distrib] using
      hreord _ (fun i j k ↦ -T (b k) (b i) (b j) (b k)) fun i j k ↦ by rw [h₁ (b i) (b k)]; ring
  have hterm₄ : ∑ a, ∑ c, ∑ d, ∑ q, T (b a) (b c) (b d) (b q) * h (b c) (b q) * ⟪b a, b d⟫ =
      -∑ i, ∑ j, h (b i) (b j) * ∑ k, T (b k) (b i) (b j) (b k) := by
    refine (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦
      Finset.sum_comm).trans ?_
    simp only [orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simpa only [mul_neg, Finset.sum_neg_distrib] using Finset.sum_comm.trans
      (hreord _ (fun i j k ↦ -T (b k) (b i) (b j) (b k)) fun i j k ↦ by
        rw [h₂ (b k) (b i) (b k) (b j)]; ring)
  rw [hterm₁, hterm₂, hterm₃, hterm₄]; ring

/-- Vanishing Ricci-type contraction implies Hilbert–Schmidt orthogonality to `h ⊙ g`. -/
theorem quadHilbertSchmidtInner_kulkarniNomizu_innerₗ_eq_zero {ι : Type*} [Fintype ι]
    {T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    (h₁ : ∀ u v w z, T u v w z = -T v u w z) (h₂ : ∀ u v w z, T u v w z = -T u v z w)
    {b : OrthonormalBasis ι ℝ W} (htr : ∀ u v, ∑ k, T (b k) u v (b k) = 0) (h : BilinForm ℝ W) :
    quadHilbertSchmidtInner T (kulkarniNomizu h (innerₗ W)) = 0 := by
  rw [quadHilbertSchmidtInner_kulkarniNomizu_innerₗ T h₁ h₂ h b]; simp [htr]

/-- For symmetric `h : BilinForm ℝ W`, `‖h ⊙ g‖_HS² = 4 (dim W - 2) ‖h‖_HS² + 4 (tr_g h)²`. -/
theorem IsSymm.quadHilbertSchmidtNormSq_kulkarniNomizu_innerₗ {h : BilinForm ℝ W} (hh : h.IsSymm) :
    quadHilbertSchmidtNormSq (kulkarniNomizu h (innerₗ W)) =
      4 * ((Module.finrank ℝ W : ℝ) - 2) * hilbertSchmidtNormSq h +
        4 * (BilinMap.metricTrace h) ^ 2 := by
  let b := stdOrthonormalBasis ℝ W
  rw [quadHilbertSchmidtNormSq_def, quadHilbertSchmidtInner_kulkarniNomizu_innerₗ _
    (kulkarniNomizu_antisymm_first h (innerₗ W)) (kulkarniNomizu_antisymm_last h (innerₗ W)) h b]
  have hexp : ∑ i, ∑ j, h (b i) (b j) *
      (∑ k, kulkarniNomizu h (innerₗ W) (b k) (b i) (b j) (b k)) =
      ((Module.finrank ℝ W : ℝ) - 2) * hilbertSchmidtNormSq h +
        BilinMap.metricTrace h * hilbertSchmidtInner h (innerₗ W) := by
    simp only [sum_kulkarniNomizu_innerₗ, hilbertSchmidtNormSq_eq_sum h b,
      hilbertSchmidtInner_eq_sum h (innerₗ W) b, innerₗ_apply_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [hh.eq (b i) (b j), hh.eq (b j) (b i)]; ring
  rw [hexp, hilbertSchmidtInner_innerₗ_right]; ring

/-- Orthonormal-basis form of the Kulkarni–Nomizu squared-norm formula for symmetric `h`. -/
theorem IsSymm.sum_sq_kulkarniNomizu_innerₗ {ι : Type*} [Fintype ι] {h : BilinForm ℝ W}
    (hh : h.IsSymm) (b : OrthonormalBasis ι ℝ W) :
    ∑ i, ∑ j, ∑ k, ∑ l, (kulkarniNomizu h (innerₗ W) (b i) (b j) (b k) (b l)) ^ 2 =
      4 * ((Module.finrank ℝ W : ℝ) - 2) * (∑ i, ∑ j, (h (b i) (b j)) ^ 2) +
        4 * (BilinMap.metricTrace h) ^ 2 := by
  rw [← quadHilbertSchmidtNormSq_eq_sum _ b, ← hilbertSchmidtNormSq_eq_sum h b,
    hh.quadHilbertSchmidtNormSq_kulkarniNomizu_innerₗ]

/-- For `g = innerₗ W` on an `n`-dimensional inner product space, `‖g ⊙ g‖_HS² = 8 n (n - 1)`. -/
@[simp, grind =] theorem quadHilbertSchmidtNormSq_kulkarniNomizu_innerₗ_self :
    quadHilbertSchmidtNormSq (kulkarniNomizu (innerₗ W) (innerₗ W)) =
      8 * (Module.finrank ℝ W : ℝ) * ((Module.finrank ℝ W : ℝ) - 1) := by
  have hg : LinearMap.BilinForm.IsSymm (innerₗ W) := isSymm_iff.mpr isSymm_inner
  rw [LinearMap.BilinForm.IsSymm.quadHilbertSchmidtNormSq_kulkarniNomizu_innerₗ hg,
    hilbertSchmidtNormSq_innerₗ, BilinMap.metricTrace_inner]; ring

/-- For symmetric trace-free `h` (`tr_g h = 0`), `‖h ⊙ g‖_HS² = 4 (dim W - 2) ‖h‖_HS²`. -/
theorem IsSymm.quadHilbertSchmidtNormSq_kulkarniNomizu_innerₗ_of_trace_eq_zero
    {h : BilinForm ℝ W} (hh : h.IsSymm) (htr : BilinMap.metricTrace h = 0) :
    quadHilbertSchmidtNormSq (kulkarniNomizu h (innerₗ W)) =
      4 * ((Module.finrank ℝ W : ℝ) - 2) * hilbertSchmidtNormSq h := by
  rw [hh.quadHilbertSchmidtNormSq_kulkarniNomizu_innerₗ, htr]; ring

/-- If `tr_g h = 0`, then `h ⊙ g` and `g ⊙ g` are Hilbert–Schmidt orthogonal. -/
theorem quadHilbertSchmidtInner_kulkarniNomizu_innerₗ_self_eq_zero
    {h : BilinForm ℝ W} (htr : BilinMap.metricTrace h = 0) :
    quadHilbertSchmidtInner (kulkarniNomizu h (innerₗ W))
      (kulkarniNomizu (innerₗ W) (innerₗ W)) = 0 := by
  let b := stdOrthonormalBasis ℝ W
  rw [quadHilbertSchmidtInner_comm, quadHilbertSchmidtInner_kulkarniNomizu_innerₗ _
    (kulkarniNomizu_antisymm_first (innerₗ W) (innerₗ W))
    (kulkarniNomizu_antisymm_last (innerₗ W) (innerₗ W)) h b]
  have hsum : ∑ i, ∑ j, h (b i) (b j) *
      (∑ k, kulkarniNomizu (innerₗ W) (innerₗ W) (b k) (b i) (b j) (b k)) = 0 := by
    trans (2 * ((Module.finrank ℝ W : ℝ) - 1)) * hilbertSchmidtInner h (innerₗ W)
    · simp only [sum_kulkarniNomizu_innerₗ, BilinMap.metricTrace_inner, innerₗ_apply_apply,
        hilbertSchmidtInner_eq_sum _ _ b, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [hilbertSchmidtInner_innerₗ_right, htr, mul_zero]
  rw [hsum, mul_zero]
end HilbertSchmidt

end LinearMap.BilinForm

namespace CovariantDerivative
section GeneralConnection
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [RiemannianBundle (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) [ContMDiffCovariantDerivative cov ∞]

local notation "curvature" => cov.curvatureTensor (I := I) (M := M) (F := E) (V := TangentSpace I)

/-- The **traceless (trace-free) Ricci tensor** `Ric_x - (Scal(x) / n) g_x` at `x : M`. -/
def tracelessRicciTensor (x : M) : BilinForm ℝ (TangentSpace I x) :=
  cov.ricciTensor x -
    (cov.scalarCurvature x / (Module.finrank ℝ (TangentSpace I x) : ℝ)) • innerₗ (TangentSpace I x)

/-- Unfolding identity for `tracelessRicciTensor`. -/
theorem tracelessRicciTensor_def (x : M) :
    cov.tracelessRicciTensor x = cov.ricciTensor x -
      (cov.scalarCurvature x / (Module.finrank ℝ (TangentSpace I x) : ℝ)) •
        innerₗ (TangentSpace I x) := (rfl)

/-- Pointwise evaluation formula for `tracelessRicciTensor`. -/
@[simp, grind =] theorem tracelessRicciTensor_apply (x : M) (u v : TangentSpace I x) :
    cov.tracelessRicciTensor x u v = cov.ricciTensor x u v -
      (cov.scalarCurvature x / (Module.finrank ℝ (TangentSpace I x) : ℝ)) * ⟪u, v⟫ := (rfl)

/-- A smooth connection `cov` on a Riemannian tangent bundle is **Einstein at `x`** if its
traceless Ricci tensor vanishes at `x`. -/
def IsEinsteinAt (x : M) : Prop := cov.tracelessRicciTensor x = 0

/-- Definitional characterization of `IsEinsteinAt` via vanishing of `tracelessRicciTensor`. -/
@[simp, grind =] theorem isEinsteinAt_iff (x : M) :
    cov.IsEinsteinAt x ↔ cov.tracelessRicciTensor x = 0 := Iff.rfl

/-- A smooth connection `cov` is **Einstein** on `M` if `cov.IsEinsteinAt x` holds for every `x`. -/
def IsEinstein : Prop := ∀ x : M, cov.IsEinsteinAt x

/-- Definitional characterization of `IsEinstein` as pointwise `IsEinsteinAt`. -/
@[simp, grind =] theorem isEinstein_iff : cov.IsEinstein ↔ ∀ x : M, cov.IsEinsteinAt x := Iff.rfl

variable {cov} in
/-- A globally Einstein connection is Einstein at every point `x : M`. -/
theorem IsEinstein.isEinsteinAt (h : cov.IsEinstein) (x : M) :
    cov.IsEinsteinAt x := h x

/-- The metric trace of the traceless Ricci tensor vanishes in every dimension `n ≥ 0`. -/
@[simp, grind =] theorem bilinFormTrace_tracelessRicciTensor (x : M) :
    BilinMap.metricTrace (cov.tracelessRicciTensor x) = 0 := by
  have hsub := map_sub BilinMap.metricTrace (cov.ricciTensor x)
    ((cov.scalarCurvature x / (Module.finrank ℝ (TangentSpace I x) : ℝ)) •
      innerₗ (TangentSpace I x))
  rw [map_smul, BilinMap.metricTrace_inner, smul_eq_mul, ← cov.scalarCurvature_apply] at hsub
  rw [tracelessRicciTensor_def, hsub]
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ (TangentSpace I x)) with hn | hn
  · have hcurv : curvature x = 0 := cov.curvatureTensor_eq_zero_of_finrank_le_one x (by omega)
    simp [hn, cov.scalarCurvature_eq_zero_of_curvatureTensor_eq_zero x hcurv]
  · have hn' : (Module.finrank ℝ (TangentSpace I x) : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp; ring

/-- The Kulkarni–Nomizu products `tracelessRicci_x ⊙ g_x` and `g_x ⊙ g_x` are Hilbert–Schmidt
orthogonal in every dimension. -/
theorem tracelessRicci_kulkarniNomizu_quadHilbertSchmidtInner_innerₗ_eq_zero (x : M) :
    quadHilbertSchmidtInner
      (kulkarniNomizu (cov.tracelessRicciTensor x) (innerₗ (TangentSpace I x)))
      (kulkarniNomizu (innerₗ (TangentSpace I x)) (innerₗ (TangentSpace I x))) = 0 :=
  quadHilbertSchmidtInner_kulkarniNomizu_innerₗ_self_eq_zero
    (cov.bilinFormTrace_tracelessRicciTensor x)

/-- Equivalence between `cov.IsEinsteinAt x` and `Ric_x = (Scal(x) / n) g_x`. -/
theorem isEinsteinAt_iff_ricciTensor_eq_scalarCurvature_div_smul (x : M) :
    cov.IsEinsteinAt x ↔ cov.ricciTensor x =
      (cov.scalarCurvature x / (Module.finrank ℝ (TangentSpace I x) : ℝ)) •
        innerₗ (TangentSpace I x) := by
  rw [isEinsteinAt_iff, tracelessRicciTensor_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by ext u v; simp [h]⟩
  ext u v; have huv := congr($h u v)
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.zero_apply, sub_eq_zero] at huv
  simpa only [LinearMap.smul_apply] using huv

/-- In dimension `1 ≤ n`, `cov.IsEinsteinAt x` holds iff `Ric_x = λ g_x` for some `λ : ℝ`. -/
theorem isEinsteinAt_iff_exists_ricciTensor_eq_smul (x : M)
    (hn : 1 ≤ Module.finrank ℝ (TangentSpace I x)) :
    cov.IsEinsteinAt x ↔ ∃ lam : ℝ, cov.ricciTensor x = lam • innerₗ (TangentSpace I x) := by
  rw [cov.isEinsteinAt_iff_ricciTensor_eq_scalarCurvature_div_smul x]
  refine ⟨fun h ↦ ⟨_, h⟩, fun ⟨lam, hlam⟩ ↦ ?_⟩
  have hn' : (Module.finrank ℝ (TangentSpace I x) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rwa [cov.scalarCurvature_eq_of_ricciTensor_eq_smul_inner x lam hlam, mul_div_cancel_left₀ _ hn']

/-- **Pointwise Einstein equivalence**: for `1 ≤ dim T_x M`, `cov.IsEinsteinAt x`,
`∃ λ, Ric_x = λ g_x`, and `Ric_x = (Scal(x) / n) g_x` are equivalent. -/
theorem isEinsteinAt_tfae (x : M) (hn : 1 ≤ Module.finrank ℝ (TangentSpace I x)) :
    List.TFAE [cov.IsEinsteinAt x, ∃ lam : ℝ, cov.ricciTensor x = lam • innerₗ (TangentSpace I x),
      cov.ricciTensor x = (cov.scalarCurvature x / (Module.finrank ℝ (TangentSpace I x) : ℝ)) •
        innerₗ (TangentSpace I x)] := by
  tfae_have 1 ↔ 2 := cov.isEinsteinAt_iff_exists_ricciTensor_eq_smul x hn
  tfae_have 1 ↔ 3 := cov.isEinsteinAt_iff_ricciTensor_eq_scalarCurvature_div_smul x
  tfae_finish

/-- **Ricci Hilbert–Schmidt Pythagorean identity**: for `1 ≤ dim T_x M`,
`‖Ric_x‖_HS² = ‖tracelessRicci_x‖_HS² + Scal(x)² / n`. -/
theorem ricciTensor_hilbertSchmidtNormSq_eq (x : M)
    (hn : 1 ≤ Module.finrank ℝ (TangentSpace I x)) :
    hilbertSchmidtNormSq (cov.ricciTensor x) =
      hilbertSchmidtNormSq (cov.tracelessRicciTensor x) +
        (cov.scalarCurvature x) ^ 2 / (Module.finrank ℝ (TangentSpace I x) : ℝ) := by
  have hn' : (Module.finrank ℝ (TangentSpace I x) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  have hric : cov.ricciTensor x = cov.tracelessRicciTensor x +
      (cov.scalarCurvature x / (Module.finrank ℝ (TangentSpace I x) : ℝ)) •
        innerₗ (TangentSpace I x) := by ext u v; simp [tracelessRicciTensor_apply]
  rw [hric, hilbertSchmidtNormSq_def, hilbertSchmidtInner_add_left, hilbertSchmidtInner_add_right,
    hilbertSchmidtInner_add_right, hilbertSchmidtInner_smul_right, hilbertSchmidtInner_smul_left,
    hilbertSchmidtInner_innerₗ_right, hilbertSchmidtInner_innerₗ_left,
    cov.bilinFormTrace_tracelessRicciTensor x, ← hilbertSchmidtNormSq_def,
    ← hilbertSchmidtNormSq_def, hilbertSchmidtNormSq_smul, hilbertSchmidtNormSq_innerₗ]
  field_simp; ring

/-- Orthonormal-basis form of the Ricci Hilbert–Schmidt Pythagorean identity. -/
theorem sum_sq_ricciTensor_eq {ι : Type*} [Fintype ι] (x : M)
    (hn : 1 ≤ Module.finrank ℝ (TangentSpace I x)) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, ∑ j, (cov.ricciTensor x (b i) (b j)) ^ 2 =
      (∑ i, ∑ j, (cov.tracelessRicciTensor x (b i) (b j)) ^ 2) +
        (cov.scalarCurvature x) ^ 2 / (Module.finrank ℝ (TangentSpace I x) : ℝ) := by
  rw [← hilbertSchmidtNormSq_eq_sum _ b, ← hilbertSchmidtNormSq_eq_sum _ b,
    cov.ricciTensor_hilbertSchmidtNormSq_eq x hn]

/-- Cauchy–Schwarz inequality `Scal(x)² / n ≤ ‖Ric_x‖_HS²` whenever `1 ≤ n`. -/
theorem scalarCurvature_sq_div_finrank_le_ricciTensor_hilbertSchmidtNormSq (x : M)
    (hn : 1 ≤ Module.finrank ℝ (TangentSpace I x)) :
    (cov.scalarCurvature x) ^ 2 / (Module.finrank ℝ (TangentSpace I x) : ℝ) ≤
      hilbertSchmidtNormSq (cov.ricciTensor x) := by
  rw [cov.ricciTensor_hilbertSchmidtNormSq_eq x hn]
  linarith [hilbertSchmidtNormSq_nonneg (cov.tracelessRicciTensor x)]

/-- Equality `Scal(x)² / n = ‖Ric_x‖_HS²` holds for `1 ≤ n` iff `cov.IsEinsteinAt x`. -/
theorem scalarCurvature_sq_div_finrank_eq_ricciTensor_hilbertSchmidtNormSq_iff (x : M)
    (hn : 1 ≤ Module.finrank ℝ (TangentSpace I x)) :
    (cov.scalarCurvature x) ^ 2 / (Module.finrank ℝ (TangentSpace I x) : ℝ) =
      hilbertSchmidtNormSq (cov.ricciTensor x) ↔ cov.IsEinsteinAt x := by
  rw [cov.ricciTensor_hilbertSchmidtNormSq_eq x hn, isEinsteinAt_iff,
    ← hilbertSchmidtNormSq_eq_zero_iff]
  constructor <;> intro h <;> linarith

/-- **Schouten decomposition**: for `1 ≤ n` and `n ≠ 2`,
`P_x = (n - 2)⁻¹ tracelessRicci_x + (Scal(x) / (2 n (n - 1))) g_x`. -/
theorem schoutenTensor_eq_smul_tracelessRicciTensor_add (x : M)
    (hn1 : 1 ≤ Module.finrank ℝ (TangentSpace I x))
    (hn2 : Module.finrank ℝ (TangentSpace I x) ≠ 2) :
    cov.schoutenTensor x =
      ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 2)⁻¹ • cov.tracelessRicciTensor x +
        (cov.scalarCurvature x / (2 * (Module.finrank ℝ (TangentSpace I x) : ℝ) *
          ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1))) • innerₗ (TangentSpace I x) := by
  rcases eq_or_lt_of_le hn1 with h1 | h3
  · have hcurv : curvature x = 0 := cov.curvatureTensor_eq_zero_of_finrank_le_one x h1.symm.le
    ext u v; simp [cov.schoutenTensor_eq_zero_of_curvatureTensor_eq_zero x hcurv,
      tracelessRicciTensor_apply, cov.ricciTensor_eq_zero_of_curvatureTensor_eq_zero x hcurv,
      cov.scalarCurvature_eq_zero_of_curvatureTensor_eq_zero x hcurv]
  · have hn_r : (3 : ℝ) ≤ Module.finrank ℝ (TangentSpace I x) := by
      exact_mod_cast (show 3 ≤ _ by omega)
    have ⟨h0, h1', h2'⟩ : (Module.finrank ℝ (TangentSpace I x) : ℝ) ≠ 0 ∧
        (Module.finrank ℝ (TangentSpace I x) : ℝ) - 1 ≠ 0 ∧
        (Module.finrank ℝ (TangentSpace I x) : ℝ) - 2 ≠ 0 := ⟨by linarith, by linarith, by linarith⟩
    ext u v
    rw [schoutenTensor_apply, LinearMap.add_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      tracelessRicciTensor_apply, innerₗ_apply_apply, smul_eq_mul, smul_eq_mul]
    field_simp; ring

/-- **Three-component tensor decomposition of `Rm`**: for `3 ≤ n`,
`Rm_x = W_x + (n - 2)⁻¹ (tracelessRicci_x ⊙ g_x) + (Scal(x) / (2 n (n - 1))) (g_x ⊙ g_x)`. -/
theorem riemannCurvatureTensor_eq_weyl_add_tracelessRicci_add_scalar (x : M)
    (hn : 3 ≤ Module.finrank ℝ (TangentSpace I x)) :
    cov.riemannCurvatureTensor x = cov.weylTensor x +
      ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 2)⁻¹ •
        kulkarniNomizu (cov.tracelessRicciTensor x) (innerₗ (TangentSpace I x)) +
      (cov.scalarCurvature x / (2 * (Module.finrank ℝ (TangentSpace I x) : ℝ) *
        ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1))) •
        kulkarniNomizu (innerₗ (TangentSpace I x)) (innerₗ (TangentSpace I x)) := by
  have hP := cov.schoutenTensor_eq_smul_tracelessRicciTensor_add x (by omega) (by omega)
  ext u v w z; have hW := cov.weylTensor_apply x u v w z; rw [hP] at hW
  simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, smul_eq_mul] at hW ⊢
  linarith
end GeneralConnection
section EinsteinConstancy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov ∞]

/-- Bridge to Einstein's constancy theorem: on a preconnected manifold of dimension `n ≠ 2`, an
Einstein metric-compatible torsion-free connection has globally constant factor `Scal(x) / n`. -/
theorem IsEinstein.scalarCurvature_div_finrank_eq [PreconnectedSpace M]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (ht : cov.torsion = 0) (hdim : Module.finrank ℝ E ≠ 2)
    (heinst : cov.IsEinstein) (x y : M) :
    cov.scalarCurvature x / (Module.finrank ℝ (TangentSpace I x) : ℝ) =
      cov.scalarCurvature y / (Module.finrank ℝ (TangentSpace I y) : ℝ) :=
  eq_of_ricciTensor_eq_smul_inner hcov ht hdim
    (fun z ↦ (cov.isEinsteinAt_iff_ricciTensor_eq_scalarCurvature_div_smul z).mp (heinst z)) x y
end EinsteinConstancy
private theorem finrank_ne_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (n : ℝ) ≠ 0 ∧ (n : ℝ) - 1 ≠ 0 ∧ (n : ℝ) - 2 ≠ 0 :=
  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
  ⟨by linarith, by linarith, by linarith⟩
section MetricCompatibleDecomposition
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- For a metric-compatible torsion-free connection, the traceless Ricci tensor is symmetric. -/
theorem IsMetricCompatible.tracelessRicciTensor_comm
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (x : M) (u v : TangentSpace I x) :
    cov.tracelessRicciTensor x u v = cov.tracelessRicciTensor x v u := by
  rw [tracelessRicciTensor_apply, tracelessRicciTensor_apply,
    IsMetricCompatible.ricciTensor_comm cov hcov ht x u v, real_inner_comm u v]

/-- For a metric-compatible torsion-free connection, `tracelessRicciTensor x` is symmetric. -/
theorem IsMetricCompatible.tracelessRicciTensor_isSymm
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (x : M) : (cov.tracelessRicciTensor x).IsSymm :=
  ⟨IsMetricCompatible.tracelessRicciTensor_comm cov hcov ht x⟩

/-- Away from dimension `2`, `W_x` is Hilbert–Schmidt orthogonal to `h ⊙ g_x` for all `h`. -/
theorem weylTensor_quadHilbertSchmidtInner_kulkarniNomizu_eq_zero
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (x : M) (hn : Module.finrank ℝ (TangentSpace I x) ≠ 2) (h : BilinForm ℝ (TangentSpace I x)) :
    quadHilbertSchmidtInner (cov.weylTensor x) (kulkarniNomizu h (innerₗ _)) = 0 :=
  quadHilbertSchmidtInner_kulkarniNomizu_innerₗ_eq_zero (cov.weylTensor_antisymm_first x)
    (IsMetricCompatible.weylTensor_antisymm_last cov hcov x)
    (cov.sum_weylTensor_eq_zero x hn (stdOrthonormalBasis ℝ _)) h

/-- **Pythagorean Hilbert–Schmidt norm formula for `Rm` (traceless-Ricci form)** for `n ≥ 3`. -/
theorem riemannCurvatureTensor_hilbertSchmidtNormSq_eq_tracelessRicci
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (x : M) (hn : 3 ≤ Module.finrank ℝ (TangentSpace I x)) :
    quadHilbertSchmidtNormSq (cov.riemannCurvatureTensor x) =
      quadHilbertSchmidtNormSq (cov.weylTensor x) +
        (4 / ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 2)) *
          hilbertSchmidtNormSq (cov.tracelessRicciTensor x) +
        (2 / ((Module.finrank ℝ (TangentSpace I x) : ℝ) *
          ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1))) * (cov.scalarCurvature x) ^ 2 := by
  obtain ⟨hn0, hn1, hn2⟩ := finrank_ne_of_three_le hn
  have hW_orth (c : ℝ) (h : BilinForm ℝ (TangentSpace I x)) :
      quadHilbertSchmidtInner (cov.weylTensor x)
        (c • kulkarniNomizu h (innerₗ (TangentSpace I x))) = 0 := by
    rw [quadHilbertSchmidtInner_smul_right,
      cov.weylTensor_quadHilbertSchmidtInner_kulkarniNomizu_eq_zero hcov x (by omega), mul_zero]
  have horth₁ := hW_orth ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 2)⁻¹
    (cov.tracelessRicciTensor x)
  have horth₂ := hW_orth (cov.scalarCurvature x / (2 * (Module.finrank ℝ (TangentSpace I x) : ℝ) *
    ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1))) (innerₗ (TangentSpace I x))
  have horth₃ : quadHilbertSchmidtInner
      (((Module.finrank ℝ (TangentSpace I x) : ℝ) - 2)⁻¹ •
        kulkarniNomizu (cov.tracelessRicciTensor x) (innerₗ (TangentSpace I x)))
      ((cov.scalarCurvature x / (2 * (Module.finrank ℝ (TangentSpace I x) : ℝ) *
        ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1))) •
        kulkarniNomizu (innerₗ (TangentSpace I x)) (innerₗ (TangentSpace I x))) = 0 := by
    simp [cov.tracelessRicci_kulkarniNomizu_quadHilbertSchmidtInner_innerₗ_eq_zero x]
  rw [cov.riemannCurvatureTensor_eq_weyl_add_tracelessRicci_add_scalar x hn,
    quadHilbertSchmidtNormSq_add_three_of_orth horth₁ horth₂ horth₃,
    quadHilbertSchmidtNormSq_smul, quadHilbertSchmidtNormSq_smul,
    LinearMap.BilinForm.IsSymm.quadHilbertSchmidtNormSq_kulkarniNomizu_innerₗ_of_trace_eq_zero
      (IsMetricCompatible.tracelessRicciTensor_isSymm cov hcov ht x)
      (cov.bilinFormTrace_tracelessRicciTensor x),
    quadHilbertSchmidtNormSq_kulkarniNomizu_innerₗ_self]
  field_simp; ring

/-- **Pythagorean Hilbert–Schmidt norm formula for `Rm` (full-Ricci form)** for `n ≥ 3`. -/
theorem riemannCurvatureTensor_hilbertSchmidtNormSq_eq_ricci
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (x : M) (hn : 3 ≤ Module.finrank ℝ (TangentSpace I x)) :
    quadHilbertSchmidtNormSq (cov.riemannCurvatureTensor x) =
      quadHilbertSchmidtNormSq (cov.weylTensor x) +
        (4 / ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 2)) *
          hilbertSchmidtNormSq (cov.ricciTensor x) -
        (2 / (((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1) *
          ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 2))) * (cov.scalarCurvature x) ^ 2 := by
  obtain ⟨hn0, hn1, hn2⟩ := finrank_ne_of_three_le hn
  have hric := cov.ricciTensor_hilbertSchmidtNormSq_eq x (by omega)
  have htr : hilbertSchmidtNormSq (cov.tracelessRicciTensor x) =
      hilbertSchmidtNormSq (cov.ricciTensor x) -
        (cov.scalarCurvature x) ^ 2 / (Module.finrank ℝ (TangentSpace I x) : ℝ) := by linarith
  rw [cov.riemannCurvatureTensor_hilbertSchmidtNormSq_eq_tracelessRicci hcov ht x hn, htr]
  field_simp; ring

/-- Orthonormal-basis form of the Riemann Hilbert–Schmidt norm-squared identity. -/
theorem sum_sq_riemannCurvatureTensor_eq {ι : Type*} [Fintype ι]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (x : M) (hn : 3 ≤ Module.finrank ℝ (TangentSpace I x))
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, ∑ j, ∑ k, ∑ l, (cov.riemannCurvatureTensor x (b i) (b j) (b k) (b l)) ^ 2 =
      (∑ i, ∑ j, ∑ k, ∑ l, (cov.weylTensor x (b i) (b j) (b k) (b l)) ^ 2) +
        (4 / ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 2)) *
          (∑ i, ∑ j, (cov.tracelessRicciTensor x (b i) (b j)) ^ 2) +
        (2 / ((Module.finrank ℝ (TangentSpace I x) : ℝ) *
          ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1))) * (cov.scalarCurvature x) ^ 2 := by
  rw [← quadHilbertSchmidtNormSq_eq_sum _ b, ← quadHilbertSchmidtNormSq_eq_sum _ b,
    ← hilbertSchmidtNormSq_eq_sum _ b,
    cov.riemannCurvatureTensor_hilbertSchmidtNormSq_eq_tracelessRicci hcov ht x hn]

/-- In dimension `n ≥ 3`, `cov` has sectional curvature `Scal(x) / (n (n - 1))` at `x` iff both
`W_x = 0` and `tracelessRicci_x = 0`. -/
theorem hasSectionalCurvatureAt_iff_weylTensor_eq_zero_and_isEinsteinAt
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (x : M) (hn : 3 ≤ Module.finrank ℝ (TangentSpace I x)) :
    cov.HasSectionalCurvatureAt hcov x
        (cov.scalarCurvature x / ((Module.finrank ℝ (TangentSpace I x) : ℝ) *
          ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1))) ↔
      cov.weylTensor x = 0 ∧ cov.IsEinsteinAt x := by
  obtain ⟨hn0, hn1, -⟩ := finrank_ne_of_three_le hn
  refine ⟨fun hsec ↦ ?_, fun ⟨hW, heinst⟩ ↦ ?_⟩
  · have hcurv := hsec.curvatureTensor_eq_smul_inner_sub ht
    refine ⟨cov.weylTensor_eq_zero_of_curvatureTensor_eq_smul_inner_sub x _ (by omega) hcurv, ?_⟩
    rw [cov.isEinsteinAt_iff_exists_ricciTensor_eq_smul x (by omega)]
    exact ⟨_, hsec.ricciTensor_eq ht⟩
  · rw [hasSectionalCurvatureAt_iff_curvatureTensor_eq_smul_inner_sub cov hcov ht]
    intro u v w; refine ext_inner_right ℝ fun z ↦ ?_
    have hRm := congr($(cov.riemannCurvatureTensor_eq_weyl_add_tracelessRicci_add_scalar x hn)
      u v w z)
    rw [isEinsteinAt_iff] at heinst; rw [hW, heinst] at hRm
    simp only [riemannCurvatureTensor_apply, map_zero, smul_zero, add_zero, zero_add,
      LinearMap.smul_apply, LinearMap.zero_apply, kulkarniNomizu_apply, innerₗ_apply_apply,
      smul_eq_mul] at hRm
    rw [hRm]; simp only [inner_smul_left, inner_sub_left, RCLike.conj_to_real]; field_simp; ring

/-- **Constant-curvature characterization via curvature components**: in dimension `n ≥ 3`, `cov`
has constant sectional curvature at `x` iff `W_x = 0` and `cov.IsEinsteinAt x`. -/
theorem exists_hasSectionalCurvatureAt_iff
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (x : M) (hn : 3 ≤ Module.finrank ℝ (TangentSpace I x)) :
    (∃ κ : ℝ, cov.HasSectionalCurvatureAt hcov x κ) ↔
      cov.weylTensor x = 0 ∧ cov.IsEinsteinAt x := by
  obtain ⟨hn0, hn1, -⟩ := finrank_ne_of_three_le hn
  rw [← cov.hasSectionalCurvatureAt_iff_weylTensor_eq_zero_and_isEinsteinAt hcov ht x hn]
  refine ⟨fun ⟨κ, hκ⟩ ↦ ?_, fun h ↦ ⟨_, h⟩⟩
  have hκ_eq : κ = cov.scalarCurvature x / ((Module.finrank ℝ (TangentSpace I x) : ℝ) *
      ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1)) := by rw [hκ.scalarCurvature_eq]; field_simp
  rwa [← hκ_eq]

/-- Equivalent tensor form of constant sectional curvature at `x` in dimension `n ≥ 3`:
`Rm_x = (Scal(x) / (2 n (n - 1))) (g_x ⊙ g_x)` iff `W_x = 0` and `cov.IsEinsteinAt x`. -/
theorem riemannCurvatureTensor_eq_scalar_kulkarniNomizu_iff
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (x : M) (hn : 3 ≤ Module.finrank ℝ (TangentSpace I x)) :
    cov.riemannCurvatureTensor x =
        (cov.scalarCurvature x / (2 * (Module.finrank ℝ (TangentSpace I x) : ℝ) *
          ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1))) •
          kulkarniNomizu (innerₗ (TangentSpace I x)) (innerₗ (TangentSpace I x)) ↔
      cov.weylTensor x = 0 ∧ cov.IsEinsteinAt x := by
  obtain ⟨hn0, hn1, -⟩ := finrank_ne_of_three_le hn
  rw [← cov.hasSectionalCurvatureAt_iff_weylTensor_eq_zero_and_isEinsteinAt hcov ht x hn,
    hasSectionalCurvatureAt_iff_curvatureTensor_eq_smul_inner_sub cov hcov ht]
  refine ⟨fun hRm u v w ↦ ?_, fun hcurv ↦ ?_⟩
  · refine ext_inner_right ℝ fun z ↦ ?_; have hz := congr($hRm u v w z)
    simp only [riemannCurvatureTensor_apply, LinearMap.smul_apply, kulkarniNomizu_apply,
      innerₗ_apply_apply, smul_eq_mul] at hz
    rw [hz]; simp only [inner_smul_left, inner_sub_left, RCLike.conj_to_real]; field_simp; ring
  · ext u v w z; rw [riemannCurvatureTensor_apply, hcurv u v w]
    simp only [LinearMap.smul_apply, kulkarniNomizu_apply, innerₗ_apply_apply, smul_eq_mul,
      inner_smul_left, inner_sub_left, RCLike.conj_to_real]; field_simp; ring

/-- **Flatness characterization via curvature components**: in dimension `n ≥ 3`, `Rm_x = 0` iff
`W_x = 0`, `cov.IsEinsteinAt x`, and `Scal(x) = 0`. -/
theorem riemannCurvatureTensor_eq_zero_iff_weyl_einstein_scalar
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (x : M) (hn : 3 ≤ Module.finrank ℝ (TangentSpace I x)) :
    cov.riemannCurvatureTensor x = 0 ↔
      cov.weylTensor x = 0 ∧ cov.IsEinsteinAt x ∧ cov.scalarCurvature x = 0 := by
  have hn_r : (3 : ℝ) ≤ Module.finrank ℝ (TangentSpace I x) := by exact_mod_cast hn
  have hc₁ : 0 < 4 / ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 2) :=
    div_pos (by norm_num) (by linarith)
  have hc₂ : 0 < 2 / ((Module.finrank ℝ (TangentSpace I x) : ℝ) *
      ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1)) := div_pos (by norm_num) (by nlinarith)
  rw [← quadHilbertSchmidtNormSq_eq_zero_iff,
    cov.riemannCurvatureTensor_hilbertSchmidtNormSq_eq_tracelessRicci hcov ht x hn,
    ← quadHilbertSchmidtNormSq_eq_zero_iff, isEinsteinAt_iff, ← hilbertSchmidtNormSq_eq_zero_iff]
  refine ⟨fun h0 ↦ ?_, fun ⟨hW, hR, hS⟩ ↦ by rw [hW, hR, hS]; ring⟩
  have hsum : ∀ {a b c : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 := fun ha hb hc h ↦ ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨hW0, hR0, hS0⟩ := hsum (quadHilbertSchmidtNormSq_nonneg _)
    (mul_nonneg hc₁.le (hilbertSchmidtNormSq_nonneg _)) (mul_nonneg hc₂.le (sq_nonneg _)) h0
  exact ⟨hW0, (mul_eq_zero.mp hR0).resolve_left hc₁.ne',
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hS0).resolve_left hc₂.ne')⟩
end MetricCompatibleDecomposition

end CovariantDerivative

namespace TauCeti
section SphereWitness
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

local notation "∇S" => CovariantDerivative.leviCivitaConnection (𝓡 n) (sphere (0 : E) 1)

/-- For `n ≥ 1`, the round unit `n`-sphere `sphere (0 : E) 1` is nontrivial. -/
theorem nontrivial_sphere_of_one_le (hn : 1 ≤ n) : Nontrivial (sphere (0 : E) 1) := by
  have hfin : FiniteDimensional ℝ E := FiniteDimensional.of_fact_finrank_eq_succ (K := ℝ) (V := E) n
  let b := stdOrthonormalBasis ℝ E
  have hi : Fin (finrank ℝ E) := ⟨0, by rw [(Fact.out : finrank ℝ E = n + 1)]; omega⟩
  refine ⟨⟨b hi, by simp [b.orthonormal.1 hi]⟩, ⟨-(b hi), by simp [b.orthonormal.1 hi]⟩, fun h ↦ ?_⟩
  have hv : b hi = -(b hi) := congrArg Subtype.val h
  have htwo : (2 : ℝ) • b hi = 0 := by rw [two_smul]; nth_rw 2 [hv]; exact add_neg_cancel _
  have hb0 : b hi = 0 := (smul_eq_zero.mp htwo).resolve_left two_ne_zero
  have hnorm := b.orthonormal.1 hi; simp [hb0] at hnorm

/-- On the round unit `n`-sphere (`n ≠ 2`), the Weyl tensor vanishes identically. -/
theorem weylTensor_sphere (hn : n ≠ 2) (p : sphere (0 : E) 1) : ∇S.weylTensor p = 0 := by
  have hdim : finrank ℝ (TangentSpace (𝓡 n) p) = n := by
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
  exact ∇S.weylTensor_eq_zero_of_curvatureTensor_eq_smul_inner_sub p 1
    (by rw [hdim]; exact hn) fun w u v ↦ by rw [curvatureTensor_sphere, one_smul]

/-- At every point of the round unit `n`-sphere, the traceless Ricci tensor vanishes. -/
@[simp] theorem tracelessRicciTensor_sphere (p : sphere (0 : E) 1) :
    ∇S.tracelessRicciTensor p = 0 := by
  have hdim : finrank ℝ (TangentSpace (𝓡 n) p) = n := by
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
  by_cases hn0 : n = 0
  · have hcurv : ∇S.curvatureTensor p = 0 :=
      ∇S.curvatureTensor_eq_zero_of_finrank_le_one p (by rw [hdim]; omega)
    ext u v
    simp [CovariantDerivative.tracelessRicciTensor_apply,
      ∇S.ricciTensor_eq_zero_of_curvatureTensor_eq_zero p hcurv,
      ∇S.scalarCurvature_eq_zero_of_curvatureTensor_eq_zero p hcurv]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    ext u v
    rw [CovariantDerivative.tracelessRicciTensor_apply, ricciTensor_sphere, scalarCurvature_sphere,
      hdim, LinearMap.zero_apply, LinearMap.zero_apply]
    field_simp; ring

/-- The Levi-Civita connection of the round unit `n`-sphere is Einstein at every point. -/
theorem isEinsteinAt_sphere (p : sphere (0 : E) 1) : ∇S.IsEinsteinAt p :=
  tracelessRicciTensor_sphere p

/-- The Levi-Civita connection of the round unit `n`-sphere is globally Einstein. -/
theorem isEinstein_sphere : ∇S.IsEinstein := isEinsteinAt_sphere

/-- On the round unit `n`-sphere (`n ≥ 3`), `‖Rm_p‖_HS² = 2 n (n - 1) > 0`. -/
theorem riemannCurvatureTensor_hilbertSchmidtNormSq_sphere (hn : 3 ≤ n) (p : sphere (0 : E) 1) :
    quadHilbertSchmidtNormSq (∇S.riemannCurvatureTensor p) = 2 * (n : ℝ) * ((n : ℝ) - 1) ∧
      0 < quadHilbertSchmidtNormSq (∇S.riemannCurvatureTensor p) := by
  have hdim : finrank ℝ (TangentSpace (𝓡 n) p) = n := by
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
  have hn_r : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have ⟨hn0, hn1⟩ : (n : ℝ) ≠ 0 ∧ (n : ℝ) - 1 ≠ 0 := ⟨by linarith, by linarith⟩
  have heq : quadHilbertSchmidtNormSq (∇S.riemannCurvatureTensor p) =
      2 * (n : ℝ) * ((n : ℝ) - 1) := by
    rw [∇S.riemannCurvatureTensor_hilbertSchmidtNormSq_eq_tracelessRicci
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 n))
        (CovariantDerivative.torsion_leviCivitaConnection_eq_zero (𝓡 n)) p (by rw [hdim]; exact hn),
      weylTensor_sphere (by omega) p, tracelessRicciTensor_sphere p,
      scalarCurvature_sphere p, hdim, quadHilbertSchmidtNormSq_zero, hilbertSchmidtNormSq_zero]
    field_simp; ring
  exact ⟨heq, by rw [heq]; nlinarith⟩
end SphereWitness

namespace Nil

local notation "P" => ℝ × ℝ × ℝ
local notation "J" => 𝓘(ℝ, P)
local notation "∇N" => CovariantDerivative.leviCivitaConnection J Nil

/-- `TauCeti.Nil` is nontrivial (`0 ≠ (1, 0, 0)`). -/
instance instNontrivial : Nontrivial Nil :=
  ⟨mk 0 0 0, mk 1 0 0, fun h ↦ by simpa using congrArg x h⟩

private def orthoFrame (p : Nil) : Fin 3 → TangentSpace J p
  | 0 => (tangentSpaceCastModel J p).symm (1, 0, 0)
  | 1 => (tangentSpaceCastModel J p).symm (0, 1, p.x)
  | 2 => (tangentSpaceCastModel J p).symm (0, 0, 1)

private def orthoBasis (p : Nil) : OrthonormalBasis (Fin 3) ℝ (TangentSpace J p) :=
  OrthonormalBasis.mk (v := orthoFrame p)
    (by
      refine orthonormal_iff_ite.mpr fun i j ↦ ?_
      rw [inner_def p (orthoFrame p i) (orthoFrame p j)]
      fin_cases i <;> fin_cases j <;> simp [orthoFrame])
    (by
      rw [top_le_iff]; refine Submodule.eq_top_iff'.mpr fun v ↦ ?_
      set V := tangentSpaceCastModel J p v
      have hv : v = V.1 • orthoFrame p 0 + V.2.1 • orthoFrame p 1 +
          (V.2.2 - p.x * V.2.1) • orthoFrame p 2 := by
        apply (tangentSpaceCastModel J p).injective
        simp only [orthoFrame, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
        exact Prod.ext (by simp [V]) (Prod.ext (by simp [V]) (by simp [V]; ring))
      rw [hv]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)))

@[simp] private theorem orthoBasis_apply (p : Nil) (i : Fin 3) :
    orthoBasis p i = orthoFrame p i := by rw [orthoBasis, OrthonormalBasis.coe_mk]

/-- Every tangent space of Thurston's Heisenberg manifold `Nil` has real dimension `3`. -/
private theorem finrank_tangentSpace (p : Nil) : finrank ℝ (TangentSpace J p) = 3 := by
  simp [TauCeti.finrank_tangentSpace]

/-- On the three-dimensional Heisenberg manifold `Nil`, the Weyl tensor vanishes identically. -/
@[simp, grind =] theorem weylTensor_eq_zero (p : Nil) : ∇N.weylTensor p = 0 :=
  CovariantDerivative.IsMetricCompatible.weylTensor_eq_zero_of_finrank_eq_three ∇N
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection J) p (finrank_tangentSpace p)

/-- The scalar curvature of `Nil` is identically `-1 / 2`. -/
@[simp, grind =] theorem scalarCurvature_eq (p : Nil) : ∇N.scalarCurvature p = -1 / 2 := by
  rw [∇N.scalarCurvature_eq_sum p (orthoBasis p), Fin.sum_univ_three]
  simp only [orthoBasis_apply, orthoFrame, ricciTensor_eq, ContinuousLinearEquiv.apply_symm_apply]
  norm_num

/-- On `Nil`, the squared Hilbert–Schmidt norm of the Ricci tensor at every point is `3 / 4`. -/
@[simp, grind =] theorem ricciTensor_hilbertSchmidtNormSq (p : Nil) :
    hilbertSchmidtNormSq (∇N.ricciTensor p) = 3 / 4 := by
  rw [hilbertSchmidtNormSq_eq_sum _ (orthoBasis p)]
  simp only [Fin.sum_univ_three, orthoBasis_apply, orthoFrame, ricciTensor_eq,
    ContinuousLinearEquiv.apply_symm_apply]; norm_num

/-- On `Nil`, `‖tracelessRicci_p‖_HS² = 2 / 3` at every point `p`. -/
@[simp, grind =] theorem tracelessRicciTensor_hilbertSchmidtNormSq (p : Nil) :
    hilbertSchmidtNormSq (∇N.tracelessRicciTensor p) = 2 / 3 := by
  have h := ∇N.ricciTensor_hilbertSchmidtNormSq_eq p (by rw [finrank_tangentSpace]; omega)
  rw [ricciTensor_hilbertSchmidtNormSq, scalarCurvature_eq, finrank_tangentSpace] at h; linarith

/-- At every point `p` of `Nil`, the traceless Ricci tensor is nonzero. -/
theorem tracelessRicciTensor_ne_zero (p : Nil) : ∇N.tracelessRicciTensor p ≠ 0 := fun h0 ↦ by
  have hnorm := hilbertSchmidtNormSq_eq_zero_iff.mpr h0
  rw [tracelessRicciTensor_hilbertSchmidtNormSq] at hnorm; norm_num at hnorm

/-- Thurston's Heisenberg manifold `Nil` is not Einstein at any point. -/
theorem not_isEinsteinAt (p : Nil) : ¬ ∇N.IsEinsteinAt p := tracelessRicciTensor_ne_zero p

/-- Thurston's Heisenberg manifold `Nil` is not Einstein (`¬ ∇N.IsEinstein`). -/
theorem not_isEinstein : ¬ ∇N.IsEinstein := fun h ↦ not_isEinsteinAt (1 : Nil) (h (1 : Nil))

/-- On `Nil`, `‖Rm_p‖_HS² = 11 / 4` at every point `p`. -/
@[simp, grind =] theorem riemannCurvatureTensor_hilbertSchmidtNormSq (p : Nil) :
    quadHilbertSchmidtNormSq (∇N.riemannCurvatureTensor p) = 11 / 4 := by
  rw [∇N.riemannCurvatureTensor_hilbertSchmidtNormSq_eq_ricci
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection J)
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero J) p
      (by rw [finrank_tangentSpace]),
    weylTensor_eq_zero p, quadHilbertSchmidtNormSq_zero, ricciTensor_hilbertSchmidtNormSq p,
    scalarCurvature_eq p, finrank_tangentSpace p]
  norm_num
end Nil

end TauCeti
