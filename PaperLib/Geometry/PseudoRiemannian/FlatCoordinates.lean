module

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import TauCeti.Analysis.ODE.Frobenius
public import TauCeti.Geometry.Manifold.ExtChartAt
public import TauCeti.Geometry.Manifold.ExtChartAt.ExtendTrans
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial

import TauCeti.LinearAlgebra.QuadraticForm.Real

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Coordinates
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.LinearAlgebra.QuadraticForm.Signature
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Local Flat Coordinate Charts and Pseudo-Orthonormal Normal Forms

This module develops local flat coordinate charts and algebraic pseudo-orthonormal normal forms
for smooth symmetric nondegenerate pseudo-Riemannian metrics of arbitrary signature under standard
Lean axioms:

1. **Ordered pseudo-orthonormal frames**: diagonalization of any symmetric nondegenerate real
   bilinear form into `±1` weights with the `sigNeg` negative signs first, specializing to
   Minkowski normal form `![-1, 1, ..., 1]` in Lorentzian signature.
2. **Flat charts from vanishing curvature**: Frobenius integration of the parallel frame system
   `Dφ = L`, `DL(a) = L ∘ Γ(a, ·)` produces a smooth chart onto `Metric.ball 0 r` where `g` has
   constant diagonal `±1` coefficients; conversely, constant metric coefficients in a smooth chart
   imply parallel coordinate vector fields, vanishing Christoffel symbols, and vanishing curvature.
3. **Parallel 1-forms in flat charts**: differentiable parallel 1-forms have constant coordinate
   coefficients on any connected flat chart.
4. **Minkowski 3-space witness**: explicit instantiation of Minkowski flat-chart reordering and
   constant parallel 1-form coefficients on `minkowskiMetric3`.

## Main declarations

- `PseudoRiemannian.orderedSignatureSigns`, `PseudoRiemannian.exists_pseudoOrthonormalLinearEquiv`,
  `PseudoRiemannian.exists_pseudoOrthonormalCLE`, `PseudoRiemannian.exists_pseudoOrthonormalBasis`
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.exists_pseudoOrthonormalEquiv`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.exists_lorentzian_orthonormalEquiv`
- `PseudoRiemannian.coordCurvature`, `PseudoRiemannian.coordCurvatureEndo`,
  `PseudoRiemannian.coordRicci`, `PseudoRiemannian.flatFrameODE`,
  `PseudoRiemannian.isFrobeniusIntegrableAt_flatFrameODE`,
  `PseudoRiemannian.eq_of_flatFrameODE_solution`,
  `PseudoRiemannian.exists_flatChart_of_coordCurvature_eq_zero`
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.exists_flatChart_of_curvatureTensor_eq_zero`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.exists_minkowskiChart_of_curvatureTensor_eq_zero`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.curvatureTensor_eq_zero_of_const_chart`
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.parallel_oneForm_eq_const_in_flatChart`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.parallel_oneForm_eq_sum_const_in_flatChart`
- `PseudoRiemannian.minkowskiMetric3_minkowskiChart_and_parallelOneForm_witness`

## References

* Sjors Heefer, *Berwald m-Kropina spaces of arbitrary signature: Metrizability and
  Ricci-flatness*, arXiv:2407.00094 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle FiberBundle Filter Module Set Topology
open CovariantDerivative (ContMDiffCovariantDerivative)
open scoped ContDiff Manifold

/-! ### 1. Ordered Pseudo-Orthonormal Frames and Signature Normal Forms -/

namespace PseudoRiemannian

/-- Canonical ordered `±1` signature weights on `Fin n` with `q` negative signs first (`-1`)
followed by `n - q` positive signs (`+1`). -/
def orderedSignatureSigns (q n : ℕ) (i : Fin n) : ℝ :=
  if i.val < q then (-1 : ℝ) else 1

theorem orderedSignatureSigns_def (q n : ℕ) (i : Fin n) :
    orderedSignatureSigns q n i = if i.val < q then (-1 : ℝ) else 1 := by rfl

/-- Each ordered signature weight is `1` or `-1`. -/
theorem orderedSignatureSigns_eq_one_or_neg_one (q n : ℕ) (i : Fin n) :
    orderedSignatureSigns q n i = 1 ∨ orderedSignatureSigns q n i = -1 := by
  rw [orderedSignatureSigns_def]; split_ifs <;> simp

/-- Every ordered signature weight squares to `1`. -/
@[simp, grind =]
theorem orderedSignatureSigns_sq (q n : ℕ) (i : Fin n) :
    orderedSignatureSigns q n i ^ 2 = 1 := by
  rcases orderedSignatureSigns_eq_one_or_neg_one q n i with h | h <;> rw [h] <;> norm_num

/-- Every ordered signature weight is nonzero. -/
theorem orderedSignatureSigns_ne_zero (q n : ℕ) (i : Fin n) :
    orderedSignatureSigns q n i ≠ 0 := by
  rcases orderedSignatureSigns_eq_one_or_neg_one q n i with h | h <;> rw [h] <;> norm_num

@[simp]
theorem orderedSignatureSigns_of_lt {q n : ℕ} {i : Fin n} (hi : i.val < q) :
    orderedSignatureSigns q n i = -1 := by
  rw [orderedSignatureSigns_def, ite_eq_left_iff.mpr fun h ↦ absurd hi h]

@[simp]
theorem orderedSignatureSigns_of_le {q n : ℕ} {i : Fin n} (hi : q ≤ i.val) :
    orderedSignatureSigns q n i = 1 := by
  rw [orderedSignatureSigns_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hi)]

theorem orderedSignatureSigns_one_zero {n : ℕ} (hn : 0 < n) :
    orderedSignatureSigns 1 n ⟨0, hn⟩ = -1 :=
  orderedSignatureSigns_of_lt Nat.zero_lt_one

@[simp]
theorem orderedSignatureSigns_one_of_val_ne_zero {n : ℕ} {i : Fin n} (hi : i.val ≠ 0) :
    orderedSignatureSigns 1 n i = 1 :=
  orderedSignatureSigns_of_le (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hi))

theorem orderedSignatureSigns_one_of_ne_zero {n : ℕ} [NeZero n] {i : Fin n} (hi : i ≠ 0) :
    orderedSignatureSigns 1 n i = 1 :=
  orderedSignatureSigns_one_of_val_ne_zero (Fin.val_ne_of_ne hi)

private theorem orderedSignatureSigns_one_eq {n : ℕ} (hn : 0 < n) (i : Fin n) :
    orderedSignatureSigns 1 n i = if i.val = 0 then (-1 : ℝ) else 1 := by
  by_cases hi : i.val = 0
  · rw [show i = ⟨0, hn⟩ from Fin.ext hi, orderedSignatureSigns_one_zero hn]; simp
  · rw [orderedSignatureSigns_one_of_val_ne_zero hi]; simp [hi]

section BilinearAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
private theorem bilinForm_apply_eq_polar {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm) (x y : V) :
    B x y = (2⁻¹ : ℝ) * (B.toQuadraticMap (x + y) - B.toQuadraticMap x - B.toQuadraticMap y) := by
  simp only [LinearMap.BilinMap.toQuadraticMap_apply, map_add, LinearMap.add_apply, hB.eq y x]; ring

/-- Any symmetric nondegenerate real bilinear form `B` on a finite-dimensional space `V` admits a
linear equivalence `e : (Fin (finrank ℝ V) → ℝ) ≃ₗ[ℝ] V` diagonalizing `B` into ordered `±1`
weights `orderedSignatureSigns (sigNeg B.toQuadraticMap)`. -/
theorem exists_pseudoOrthonormalLinearEquiv (B : LinearMap.BilinForm ℝ V)
    (hB : B.IsSymm) (hnd : B.Nondegenerate) :
    ∃ e : (Fin (Module.finrank ℝ V) → ℝ) ≃ₗ[ℝ] V,
      ∀ u v : Fin (Module.finrank ℝ V) → ℝ,
        B (e u) (e v) =
          ∑ i, orderedSignatureSigns (sigNeg B.toQuadraticMap)
            (Module.finrank ℝ V) i * u i * v i := by
  have hQ : B.toQuadraticMap.Nondegenerate :=
    hnd.toQuadraticMap (LinearMap.BilinForm.isSymm_iff_flip.mp hB)
  obtain ⟨iso⟩ := QuadraticForm.equivalent_weightedSumSquares_ite_lt_sigNeg B.toQuadraticMap hQ
  let e : (Fin (Module.finrank ℝ V) → ℝ) ≃ₗ[ℝ] V := iso.symm.toLinearEquiv
  refine ⟨e, fun u v ↦ ?_⟩
  have hsq (w : Fin (Module.finrank ℝ V) → ℝ) :
      B.toQuadraticMap (e w) =
        ∑ i, orderedSignatureSigns (sigNeg B.toQuadraticMap)
          (Module.finrank ℝ V) i * (w i * w i) := by
    change B.toQuadraticMap (iso.symm w) = _
    rw [iso.symm.map_app w]
    simp [QuadraticMap.weightedSumSquares_apply, orderedSignatureSigns_def]
  rw [bilinForm_apply_eq_polar hB, ← map_add, hsq (u + v), hsq u, hsq v]
  simp only [Pi.add_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Basis formulation of `exists_pseudoOrthonormalLinearEquiv`. -/
theorem exists_pseudoOrthonormalBasis (B : LinearMap.BilinForm ℝ V)
    (hB : B.IsSymm) (hnd : B.Nondegenerate) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V,
      ∀ i j : Fin (Module.finrank ℝ V),
        B (b i) (b j) =
          if i = j then orderedSignatureSigns (sigNeg B.toQuadraticMap) (Module.finrank ℝ V) i
          else 0 := by
  obtain ⟨e, he⟩ := exists_pseudoOrthonormalLinearEquiv B hB hnd
  refine ⟨(Pi.basisFun ℝ (Fin (Module.finrank ℝ V))).map e, fun i j ↦ ?_⟩
  simp only [Module.Basis.map_apply, Pi.basisFun_apply, he]
  classical
  rw [Finset.sum_eq_single i]
  · simp [Pi.single_apply]
  · intro k _ hki; simp [Pi.single_apply, hki]
  · simp

end BilinearAlgebra

section NormedLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Continuous linear equivalence form of `exists_pseudoOrthonormalLinearEquiv`. -/
theorem exists_pseudoOrthonormalCLE (B : LinearMap.BilinForm ℝ E)
    (hB : B.IsSymm) (hnd : B.Nondegenerate) {n : ℕ} (hn : Module.finrank ℝ E = n) :
    ∃ e : (Fin n → ℝ) ≃L[ℝ] E,
      ∀ u v : Fin n → ℝ,
        B (e u) (e v) = ∑ i, orderedSignatureSigns (sigNeg B.toQuadraticMap) n i * u i * v i := by
  subst hn
  obtain ⟨e₀, he₀⟩ := exists_pseudoOrthonormalLinearEquiv B hB hnd
  exact ⟨e₀.toContinuousLinearEquiv, fun u v ↦ he₀ u v⟩

end NormedLinear

end PseudoRiemannian

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- At any point `x : M`, a smooth nondegenerate metric `g` admits a continuous linear equivalence
`e : (Fin n → ℝ) ≃L[ℝ] TangentSpace I x` diagonalizing `g x` with ordered `±1` weights. -/
theorem exists_pseudoOrthonormalEquiv (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {n : ℕ} (hn : Module.finrank ℝ E = n) (x : M) :
    ∃ e : (Fin n → ℝ) ≃L[ℝ] TangentSpace I x,
      ∀ u v : Fin n → ℝ,
        g x (e u) (e v) =
          ∑ i, PseudoRiemannian.orderedSignatureSigns (g.signature x).2 n i * u i * v i := by
  have hmem := FiberBundle.mem_baseSet_trivializationAt' (F := E) (E := TangentSpace I) x
  let t := (trivializationAt E (TangentSpace I) x).continuousLinearEquivAt ℝ x hmem
  obtain ⟨e₀, he₀⟩ := PseudoRiemannian.exists_pseudoOrthonormalCLE
    (g.inCoordinates x x).toBilinForm (g.isSymm_inCoordinates x hmem)
    (g.nondegenerate_inCoordinates x hmem) hn
  have hsig : sigNeg (g.inCoordinates x x).toBilinForm.toQuadraticMap = (g.signature x).2 := by
    rw [g.inCoordinates_eq_tangentBilinFormInCoordinates]
    exact (Prod.mk.inj (sigPos_sigNeg_tangentBilinFormInCoordinates (I := I) x hmem (g x))).2.trans
      (g.signature_snd x).symm
  refine ⟨e₀.trans t.symm, fun u v ↦ ?_⟩
  simp only [t, ContinuousLinearEquiv.trans_apply,
    Trivialization.continuousLinearEquivAt_symm_apply]
  rw [← g.inCoordinates_apply x hmem (e₀ u) (e₀ v)]
  simpa only [hsig, ContinuousLinearMap.toBilinForm_apply] using he₀ u v

/-- At any point `x : M` of a Lorentzian manifold of spatial dimension `n - 1`, `g x` admits an
orthonormal frame `e : (Fin n → ℝ) ≃L[ℝ] TangentSpace I x` putting `g x` in Minkowski form. -/
theorem exists_lorentzian_orthonormalEquiv (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {n : ℕ} (hn : Module.finrank ℝ E = n) (hg : IsLorentzianMetric (n - 1) g) (x : M) :
    0 < n ∧
      ∃ e : (Fin n → ℝ) ≃L[ℝ] TangentSpace I x,
        ∀ u v : Fin n → ℝ,
          g x (e u) (e v) = ∑ i : Fin n, (if i.val = 0 then (-1 : ℝ) else 1) * u i * v i := by
  have hsig : g.signature x = (n - 1, 1) := (isLorentzianMetric_iff (n - 1) g).mp hg x
  have hmem := FiberBundle.mem_baseSet_trivializationAt' (F := E) (E := TangentSpace I) x
  have hsigIn := sigPos_sigNeg_tangentBilinFormInCoordinates (I := I) x hmem (g x)
  have hQ := (g.nondegenerate_inCoordinates x hmem).toQuadraticMap
    (LinearMap.BilinForm.isSymm_iff_flip.mp (g.isSymm_inCoordinates x hmem))
  have hsum : (g.signature x).1 + (g.signature x).2 = n := by
    rw [g.signature_fst, g.signature_snd, ← (Prod.mk.inj hsigIn).1, ← (Prod.mk.inj hsigIn).2,
      ← g.inCoordinates_eq_tangentBilinFormInCoordinates]
    exact (QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _ hQ).trans hn
  have hpos : 0 < n := by rw [hsig] at hsum; omega
  obtain ⟨e, he⟩ := g.exists_pseudoOrthonormalEquiv hn x
  refine ⟨hpos, e, fun u v ↦ ?_⟩
  rw [he u v, congrArg Prod.snd hsig]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [PseudoRiemannian.orderedSignatureSigns_one_eq hpos i]

end TauCeti.Manifold.ContMDiffNondegenerateMetric

/-! ### 2. Local Flat Coordinate Charts from Vanishing Curvature -/

namespace PseudoRiemannian

section CoordCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coordinate Riemann curvature of a field of bilinear forms `G : E → E →L[ℝ] E →L[ℝ] ℝ` at `z`,
expressed via its Christoffel symbols of the second kind `Γ = christoffelSecondKind G`. -/
def coordCurvature (G : E → E →L[ℝ] E →L[ℝ] ℝ) (z a c w : E) : E :=
  let Γ := TauCeti.Manifold.christoffelSecondKind G
  fderiv ℝ Γ z a w c - fderiv ℝ Γ z c w a + Γ z (Γ z w c) a - Γ z (Γ z w a) c

theorem coordCurvature_def (G : E → E →L[ℝ] E →L[ℝ] ℝ) (z a c w : E) :
    coordCurvature G z a c w =
      fderiv ℝ (TauCeti.Manifold.christoffelSecondKind G) z a w c -
        fderiv ℝ (TauCeti.Manifold.christoffelSecondKind G) z c w a +
        TauCeti.Manifold.christoffelSecondKind G z
          (TauCeti.Manifold.christoffelSecondKind G z w c) a -
        TauCeti.Manifold.christoffelSecondKind G z
          (TauCeti.Manifold.christoffelSecondKind G z w a) c := by rfl

theorem coordCurvature_eq_zero_iff (G : E → E →L[ℝ] E →L[ℝ] ℝ) (z : E) :
    coordCurvature G z = 0 ↔ ∀ a c w : E, coordCurvature G z a c w = 0 := by
  simp only [funext_iff, Pi.zero_apply]

/-- Antisymmetry of `coordCurvature` in its first two arguments. -/
theorem coordCurvature_antisymm (G : E → E →L[ℝ] E →L[ℝ] ℝ) (z a c w : E) :
    coordCurvature G z a c w = -coordCurvature G z c a w := by
  rw [coordCurvature_def, coordCurvature_def]; abel

/-- Vanishing of `coordCurvature` when its first two arguments agree. -/
@[simp, grind =]
theorem coordCurvature_self (G : E → E →L[ℝ] E →L[ℝ] ℝ) (z a w : E) :
    coordCurvature G z a a w = 0 := by
  simp only [coordCurvature_def, sub_self, zero_add]

theorem coordCurvature_add_left (G : E → E →L[ℝ] E →L[ℝ] ℝ) (z a₁ a₂ c w : E) :
    coordCurvature G z (a₁ + a₂) c w = coordCurvature G z a₁ c w + coordCurvature G z a₂ c w := by
  simp only [coordCurvature_def, map_add, add_apply]; abel

theorem coordCurvature_smul_left (G : E → E →L[ℝ] E →L[ℝ] ℝ) (z : E) (r : ℝ) (a c w : E) :
    coordCurvature G z (r • a) c w = r • coordCurvature G z a c w := by
  simp only [coordCurvature_def, map_smul, smul_apply, smul_sub, smul_add]

theorem coordCurvature_add_mid (G : E → E →L[ℝ] E →L[ℝ] ℝ) (z a c₁ c₂ w : E) :
    coordCurvature G z a (c₁ + c₂) w = coordCurvature G z a c₁ w + coordCurvature G z a c₂ w := by
  simp only [coordCurvature_def, map_add, add_apply]; abel

theorem coordCurvature_smul_mid (G : E → E →L[ℝ] E →L[ℝ] ℝ) (z a : E) (r : ℝ) (c w : E) :
    coordCurvature G z a (r • c) w = r • coordCurvature G z a c w := by
  simp only [coordCurvature_def, map_smul, smul_apply, smul_sub, smul_add]

theorem coordCurvature_add_right (G : E → E →L[ℝ] E →L[ℝ] ℝ) (z a c w₁ w₂ : E) :
    coordCurvature G z a c (w₁ + w₂) = coordCurvature G z a c w₁ + coordCurvature G z a c w₂ := by
  simp only [coordCurvature_def, map_add, add_apply]; abel

theorem coordCurvature_smul_right (G : E → E →L[ℝ] E →L[ℝ] ℝ) (z a c : E) (r : ℝ) (w : E) :
    coordCurvature G z a c (r • w) = r • coordCurvature G z a c w := by
  simp only [coordCurvature_def, map_smul, smul_apply, smul_sub, smul_add]

/-- Endomorphism `w ↦ coordCurvature G z w u v` whose trace defines `coordRicci`. -/
def coordCurvatureEndo (G : E → E →L[ℝ] E →L[ℝ] ℝ) (z u v : E) : E →ₗ[ℝ] E where
  toFun w := coordCurvature G z w u v
  map_add' w₁ w₂ := coordCurvature_add_left G z w₁ w₂ u v
  map_smul' r w := by simpa only [RingHom.id_apply] using coordCurvature_smul_left G z r w u v

theorem coordCurvatureEndo_def (G : E → E →L[ℝ] E →L[ℝ] ℝ) (z u v : E) :
    (coordCurvatureEndo G z u v : E → E) = fun w ↦ coordCurvature G z w u v := by rfl

@[simp, grind =]
theorem coordCurvatureEndo_apply (G : E → E →L[ℝ] E →L[ℝ] ℝ) (z u v w : E) :
    coordCurvatureEndo G z u v w = coordCurvature G z w u v := by rfl

/-- Coordinate Ricci tensor `Ric_coord(G)_z(u, v) = tr(w ↦ coordCurvature G z w u v)`. -/
def coordRicci (G : E → E →L[ℝ] E →L[ℝ] ℝ) (z u v : E) : ℝ :=
  LinearMap.trace ℝ E (coordCurvatureEndo G z u v)

theorem coordRicci_def (G : E → E →L[ℝ] E →L[ℝ] ℝ) (z u v : E) :
    coordRicci G z u v = LinearMap.trace ℝ E (coordCurvatureEndo G z u v) := by rfl

theorem coordRicci_eq_zero_iff (G : E → E →L[ℝ] E →L[ℝ] ℝ) (z : E) :
    coordRicci G z = 0 ↔ ∀ u v : E, coordRicci G z u v = 0 := by
  simp only [funext_iff, Pi.zero_apply]

@[simp]
theorem coordRicci_eq_zero_of_coordCurvature_eq_zero {G : E → E →L[ℝ] E →L[ℝ] ℝ} {z : E}
    (h : coordCurvature G z = 0) : coordRicci G z = 0 := by
  ext u v
  have hz : coordCurvatureEndo G z u v = 0 := by ext w; simp [coordCurvatureEndo_apply, h]
  simp [coordRicci_def, hz]

/-- Locally constant metric coefficients have vanishing Christoffel symbols of the second kind. -/
theorem christoffelSecondKind_eq_zero_of_eventually_const {G : E → E →L[ℝ] E →L[ℝ] ℝ} {z : E}
    (hconst : ∀ᶠ y in 𝓝 z, G y = G z) :
    TauCeti.Manifold.christoffelSecondKind G z = 0 := by
  have hd : fderiv ℝ G z = 0 :=
    (hasFDerivAt_const (G z) z).congr_of_eventuallyEq hconst |>.fderiv
  have hΓ₁ : ∀ u v, TauCeti.Manifold.christoffelFirstKind G z u v = 0 := fun u v ↦ by
    ext w; simp [hd]
  ext u v; simp [TauCeti.Manifold.christoffelSecondKind_apply, hΓ₁]

/-- Locally constant metric coefficients have vanishing coordinate curvature. -/
theorem coordCurvature_eq_zero_of_eventually_const {G : E → E →L[ℝ] E →L[ℝ] ℝ} {z : E}
    (hconst : ∀ᶠ y in 𝓝 z, G y = G z) :
    coordCurvature G z = 0 := by
  have hΓ : ∀ᶠ y in 𝓝 z, TauCeti.Manifold.christoffelSecondKind G y = 0 := by
    filter_upwards [hconst.eventually_nhds] with y hy
    exact christoffelSecondKind_eq_zero_of_eventually_const
      (hy.mono fun _ hw ↦ hw.trans hy.self_of_nhds.symm)
  have hdΓ : fderiv ℝ (TauCeti.Manifold.christoffelSecondKind G) z = 0 :=
    (hasFDerivAt_const (0 : E →L[ℝ] E →L[ℝ] E) z).congr_of_eventuallyEq hΓ |>.fderiv
  ext a c w; simp [coordCurvature_def, hΓ.self_of_nhds, hdΓ]

/-- Parallel-frame total differential system on `E × (E × (E →L[ℝ] E))`:
`F_G (z, (φ, L)) a = (L a, L ∘ Γ_z(a, ·))`. -/
def flatFrameODE (G : E → E →L[ℝ] E →L[ℝ] ℝ) :
    E × (E × (E →L[ℝ] E)) → E →L[ℝ] E × (E →L[ℝ] E) :=
  fun p ↦
    p.2.2.prod ((ContinuousLinearMap.compL ℝ E E E p.2.2).comp
      (TauCeti.Manifold.christoffelSecondKind G p.1))

theorem flatFrameODE_def (G : E → E →L[ℝ] E →L[ℝ] ℝ) (p : E × (E × (E →L[ℝ] E))) :
    flatFrameODE G p =
      p.2.2.prod ((ContinuousLinearMap.compL ℝ E E E p.2.2).comp
        (TauCeti.Manifold.christoffelSecondKind G p.1)) := by rfl

@[simp, grind =]
theorem flatFrameODE_apply (G : E → E →L[ℝ] E →L[ℝ] ℝ) (p : E × (E × (E →L[ℝ] E))) (a : E) :
    flatFrameODE G p a =
      (p.2.2 a, p.2.2.comp (TauCeti.Manifold.christoffelSecondKind G p.1 a)) := by rfl

section FrameODE

variable [FiniteDimensional ℝ E]

private theorem contDiffOn_flatFrameODE {G : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (hnd : ∀ z ∈ U, (G z).toBilinForm.Nondegenerate) :
    ContDiffOn ℝ ∞ (flatFrameODE G) (U ×ˢ (Set.univ : Set (E × (E →L[ℝ] E)))) := by
  have hΓp : ContDiffOn ℝ ∞
      (fun p : E × (E × (E →L[ℝ] E)) ↦ TauCeti.Manifold.christoffelSecondKind G p.1)
      (U ×ˢ Set.univ) :=
    (TauCeti.Manifold.contDiffOn_christoffelSecondKind hU hG (by simp) hnd).comp
      contDiffOn_fst fun p hp ↦ hp.1
  intro p hp
  refine contDiffWithinAt_clm_apply.2 fun a ↦
    ((contDiff_snd.snd.contDiffAt.clm_apply contDiffAt_const).contDiffWithinAt).prodMk
      ((contDiff_snd.snd.contDiffAt.contDiffWithinAt).clm_comp
        ((hΓp p hp).clm_apply contDiffWithinAt_const))

/-- Frobenius integrability of `flatFrameODE G` at any point `(z, q)` where `z ∈ U` and
`coordCurvature G z = 0`. -/
theorem isFrobeniusIntegrableAt_flatFrameODE {G : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hsymm : ∀ z ∈ U, (G z).toBilinForm.IsSymm)
    (hnd : ∀ z ∈ U, (G z).toBilinForm.Nondegenerate)
    {z : E} (hz : z ∈ U) (hcurv : coordCurvature G z = 0) (q : E × (E →L[ℝ] E)) :
    TauCeti.IsFrobeniusIntegrableAt (flatFrameODE G) (z, q) := by
  let Γ := TauCeti.Manifold.christoffelSecondKind G
  have hΓ_comm : ∀ y ∈ U, ∀ u v : E, Γ y u v = Γ y v u := fun y hy u v ↦
    TauCeti.Manifold.christoffelSecondKind_comm (Filter.eventually_of_mem (hU.mem_nhds hy) hsymm)
      u v
  have hΓ_diff : DifferentiableAt ℝ Γ z :=
    (TauCeti.Manifold.contDiffAt_christoffelSecondKind (hg := hG.contDiffAt (hU.mem_nhds hz))
      (m := ∞) (n := 1) (by simp) (hnd z hz)).differentiableAt one_ne_zero
  have hF_diff : DifferentiableAt ℝ (flatFrameODE G) (z, q) :=
    ((contDiffOn_flatFrameODE hU hG hnd).contDiffAt
      ((hU.prod isOpen_univ).mem_nhds ⟨hz, Set.mem_univ q⟩)).differentiableAt (by simp)
  have h_deriv (d : E × (E × (E →L[ℝ] E))) (c w : E) :
      (fderiv ℝ (flatFrameODE G) (z, q) d c).1 = d.2.2 c ∧
      (fderiv ℝ (flatFrameODE G) (z, q) d c).2 w =
        d.2.2 (Γ z c w) + q.2 (fderiv ℝ Γ z d.1 c w) := by
    let γ : ℝ → E × (E × (E →L[ℝ] E)) :=
      fun t ↦ (z + t • d.1, (q.1 + t • d.2.1, q.2 + t • d.2.2))
    have hγ : HasDerivAt γ d 0 := by
      refine ((((hasDerivAt_id (0 : ℝ)).smul_const d.1).const_add z).prodMk
        ((((hasDerivAt_id (0 : ℝ)).smul_const d.2.1).const_add q.1).prodMk
          (((hasDerivAt_id (0 : ℝ)).smul_const d.2.2).const_add q.2))).congr_deriv (by simp)
    have hF_γ0 : HasFDerivAt (flatFrameODE G) (fderiv ℝ (flatFrameODE G) (z, q)) (γ 0) := by
      simpa [γ] using hF_diff.hasFDerivAt
    have hF0 : HasDerivAt (fun t : ℝ ↦ flatFrameODE G (γ t))
        (fderiv ℝ (flatFrameODE G) (z, q) d) 0 :=
      hF_γ0.comp_hasDerivAt (0 : ℝ) hγ
    have hFγ : HasDerivAt (fun t : ℝ ↦ flatFrameODE G (γ t) c)
        (fderiv ℝ (flatFrameODE G) (z, q) d c) 0 :=
      (hF0.clm_apply (hasDerivAt_const (0 : ℝ) c)).congr_deriv (by simp [γ])
    have hFγ1 : HasDerivAt (fun t : ℝ ↦ (flatFrameODE G (γ t) c).1)
        (fderiv ℝ (flatFrameODE G) (z, q) d c).1 0 :=
      (ContinuousLinearMap.fst ℝ E (E →L[ℝ] E)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hFγ
    have hFγ2 : HasDerivAt (fun t : ℝ ↦ (flatFrameODE G (γ t) c).2 w)
        ((fderiv ℝ (flatFrameODE G) (z, q) d c).2 w) 0 :=
      (((ContinuousLinearMap.snd ℝ E (E →L[ℝ] E)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        hFγ).clm_apply (hasDerivAt_const (0 : ℝ) w)).congr_deriv (by simp)
    have hLγ : HasDerivAt (fun t : ℝ ↦ q.2 + t • d.2.2) d.2.2 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const d.2.2).const_add q.2).congr_deriv (by simp)
    have h1 : HasDerivAt (fun t : ℝ ↦ (q.2 + t • d.2.2) c) (d.2.2 c) 0 :=
      (hLγ.clm_apply (hasDerivAt_const (0 : ℝ) c)).congr_deriv (by simp)
    have hΓγ : HasDerivAt (fun t : ℝ ↦ Γ (z + t • d.1) c w) (fderiv ℝ Γ z d.1 c w) 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ z + t • d.1) d.1 0 :=
        (((hasDerivAt_id (0 : ℝ)).smul_const d.1).const_add z).congr_deriv (by simp)
      have hΓ_z0 : HasFDerivAt Γ (fderiv ℝ Γ z) (z + (0 : ℝ) • d.1) := by
        simpa using hΓ_diff.hasFDerivAt
      have hΓ0 : HasDerivAt (fun t : ℝ ↦ Γ (z + t • d.1)) (fderiv ℝ Γ z d.1) 0 :=
        hΓ_z0.comp_hasDerivAt (0 : ℝ) hline
      have hΓ1 : HasDerivAt (fun t : ℝ ↦ Γ (z + t • d.1) c) (fderiv ℝ Γ z d.1 c) 0 :=
        (hΓ0.clm_apply (hasDerivAt_const (0 : ℝ) c)).congr_deriv (by simp)
      exact (hΓ1.clm_apply (hasDerivAt_const (0 : ℝ) w)).congr_deriv (by simp)
    have h2 : HasDerivAt (fun t : ℝ ↦ (q.2 + t • d.2.2) (Γ (z + t • d.1) c w))
        (d.2.2 (Γ z c w) + q.2 (fderiv ℝ Γ z d.1 c w)) 0 :=
      (hLγ.clm_apply hΓγ).congr_deriv (by simp)
    exact ⟨hFγ1.unique h1, hFγ2.unique h2⟩
  rw [TauCeti.isFrobeniusIntegrableAt_iff]
  intro a c
  refine Prod.ext ?_ (ContinuousLinearMap.ext fun w ↦ ?_)
  · rw [(h_deriv _ c 0).1, (h_deriv _ a 0).1]
    simp only [flatFrameODE_apply, ContinuousLinearMap.comp_apply]
    exact congrArg q.2 (hΓ_comm z hz a c)
  · rw [(h_deriv _ c w).2, (h_deriv _ a w).2]
    simp only [flatFrameODE_apply, ContinuousLinearMap.comp_apply]
    have hsymm_dΓ (u v₁ v₂ : E) : fderiv ℝ Γ z u v₁ v₂ = fderiv ℝ Γ z u v₂ v₁ :=
      TauCeti.fderiv_apply_apply_comm
        (Filter.eventually_of_mem (hU.mem_nhds hz) fun y hy ↦ hΓ_comm y hy v₁ v₂) u
    have hdiff :
        fderiv ℝ Γ z a c w + Γ z a (Γ z c w) - (fderiv ℝ Γ z c a w + Γ z c (Γ z a w)) = 0 := by
      have hc0 : coordCurvature G z a c w = 0 := by simp [hcurv]
      rw [← hc0, coordCurvature_def, hsymm_dΓ a c w, hsymm_dΓ c a w,
        hΓ_comm z hz a (Γ z c w), hΓ_comm z hz c (Γ z a w), hΓ_comm z hz c w, hΓ_comm z hz a w]
      abel
    rw [← map_add q.2, ← map_add q.2, add_comm (Γ z a (Γ z c w)), add_comm (Γ z c (Γ z a w)),
      sub_eq_zero.mp hdiff]

/-- Along any invertible solution `L` of `DL(z) a = L(z) ∘ Γ_z(a, ·)` on a convex open ball
`B ⊆ U` around `z₀`, the pulled-back metric `(u', v') ↦ G_z(L(z)⁻¹ u', L(z)⁻¹ v')` is constant
on `B`. -/
theorem eq_of_flatFrameODE_solution {G : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} (hU : IsOpen U)
    (hsymm : ∀ z ∈ U, (G z).toBilinForm.IsSymm)
    (hnd : ∀ z ∈ U, (G z).toBilinForm.Nondegenerate)
    (hG_diff : ∀ z ∈ U, DifferentiableAt ℝ G z)
    {z₀ : E} {ρ : ℝ} (hρ : 0 < ρ) (hB : Metric.ball z₀ ρ ⊆ U)
    {L : E → E →L[ℝ] E}
    (hL_diff : ∀ z ∈ Metric.ball z₀ ρ, DifferentiableAt ℝ L z)
    (hL_inv : ∀ z ∈ Metric.ball z₀ ρ, (L z).IsInvertible)
    (hL_ode : ∀ z ∈ Metric.ball z₀ ρ, ∀ a : E,
      fderiv ℝ L z a = (L z).comp (TauCeti.Manifold.christoffelSecondKind G z a))
    {z : E} (hz : z ∈ Metric.ball z₀ ρ) (u' v' : E) :
    G z ((L z).inverse u') ((L z).inverse v') = G z₀ ((L z₀).inverse u') ((L z₀).inverse v') := by
  let Γ := TauCeti.Manifold.christoffelSecondKind G
  let F : E → ℝ := fun y ↦ G y ((L y).inverse u') ((L y).inverse v')
  have hF_deriv (y : E) (hy : y ∈ Metric.ball z₀ ρ) :
      DifferentiableWithinAt ℝ F (Metric.ball z₀ ρ) y ∧
        fderivWithin ℝ F (Metric.ball z₀ ρ) y = 0 := by
    have hLinv_diff : DifferentiableAt ℝ (fun y' ↦ (L y').inverse) y :=
      (hL_diff y hy).clm_inverse_of_completeSpace (hL_inv y hy)
    have h_diff (w : E) : DifferentiableAt ℝ (fun y' ↦ (L y').inverse w) y :=
      hLinv_diff.clm_apply (differentiableAt_const w)
    have hG_y : DifferentiableAt ℝ G y := hG_diff y (hB hy)
    have hF_at : DifferentiableAt ℝ F y := (hG_y.clm_apply (h_diff u')).clm_apply (h_diff v')
    refine ⟨hF_at.differentiableWithinAt, ?_⟩
    rw [fderivWithin_eq_fderiv (Metric.isOpen_ball.uniqueDiffWithinAt hy) hF_at]
    ext a
    have h_fd (w : E) : fderiv ℝ (fun y' ↦ (L y').inverse w) y a = -(Γ y a ((L y).inverse w)) := by
      rw [TauCeti.fderiv_clm_apply_const_apply hLinv_diff w a,
        (hL_diff y hy).fderiv_clm_inverse (hL_inv y hy) a, neg_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hL_ode y hy a,
        ContinuousLinearMap.comp_apply, (hL_inv y hy).inverse_apply_self]
    rw [TauCeti.fderiv_bilin_apply hG_y (h_diff u') (h_diff v') a, h_fd u', h_fd v',
      TauCeti.Manifold.fderiv_apply_eq_christoffelSecondKind_add
        (Filter.eventually_of_mem (hU.mem_nhds (hB hy)) hsymm) (hnd y (hB hy))
        a ((L y).inverse u') ((L y).inverse v')]
    simp only [map_neg, neg_apply, zero_apply]; ring
  exact (convex_ball z₀ ρ).is_const_of_fderivWithin_eq_zero
    (fun y hy ↦ (hF_deriv y hy).1) (fun y hy ↦ (hF_deriv y hy).2) hz (Metric.mem_ball_self hρ)

/-- Local flat coordinate chart on an open neighborhood `U` in a finite-dimensional real normed
space `E`, constructed by Frobenius integration of `flatFrameODE G`. -/
theorem exists_flatChart_of_coordCurvature_eq_zero {G : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hsymm : ∀ z ∈ U, (G z).toBilinForm.IsSymm)
    (hnd : ∀ z ∈ U, (G z).toBilinForm.Nondegenerate)
    (hcurv : ∀ z ∈ U, coordCurvature G z = 0)
    {z₀ : E} (hz₀ : z₀ ∈ U) :
    ∃ Θ : OpenPartialHomeomorph E E,
      z₀ ∈ Θ.source ∧ Θ.source ⊆ U ∧ Θ z₀ = 0 ∧
        ContDiffOn ℝ ∞ Θ Θ.source ∧ ContDiffOn ℝ ∞ Θ.symm Θ.target ∧
        ∀ w ∈ Θ.target, ∀ u v : E,
          G (Θ.symm w) (fderiv ℝ Θ.symm w u) (fderiv ℝ Θ.symm w v) = G z₀ u v := by
  let q₀ : E × (E →L[ℝ] E) := (0, ContinuousLinearMap.id ℝ E)
  have hint : ∀ᶠ p : E × (E × (E →L[ℝ] E)) in 𝓝 (z₀, q₀),
      TauCeti.IsFrobeniusIntegrableAt (flatFrameODE G) p :=
    Filter.eventually_of_mem ((hU.prod isOpen_univ).mem_nhds ⟨hz₀, Set.mem_univ _⟩)
      fun p hp ↦ isFrobeniusIntegrableAt_flatFrameODE hU hG hsymm hnd hp.1 (hcurv p.1 hp.1) p.2
  have hF_smooth : ContDiffOn ℝ (((⊤ : ℕ∞) : ℕ∞ω) + 1) (flatFrameODE G) (U ×ˢ Set.univ) := by
    simpa using contDiffOn_flatFrameODE hU hG hnd
  obtain ⟨U_sol, V_sol, hV_open, hz₀_V, hU_smooth, hU₀, -, hU_ode⟩ :=
    TauCeti.exists_contDiffOn_solution_family_of_isFrobeniusIntegrableAt (n := ⊤) hF_smooth
      ((hU.prod isOpen_univ).mem_nhds ⟨hz₀, Set.mem_univ _⟩) hint
  let S_sol : Set E := {z | (z, q₀) ∈ V_sol}
  have hS_open : IsOpen S_sol := hV_open.preimage (continuous_id.prodMk continuous_const)
  let sol : E → E × (E →L[ℝ] E) := fun z ↦ U_sol (z, q₀)
  have hsol_S : ContDiffOn ℝ ∞ sol S_sol :=
    (hU_smooth.of_le (by simp)).comp (contDiffOn_id.prodMk contDiffOn_const) fun z hz ↦ hz
  let φ : E → E := fun z ↦ (sol z).1
  let L : E → E →L[ℝ] E := fun z ↦ (sol z).2
  have hφ₀ : φ z₀ = 0 := congrArg Prod.fst hU₀
  have hL₀ : L z₀ = ContinuousLinearMap.id ℝ E := congrArg Prod.snd hU₀
  have hφ_S : ContDiffOn ℝ ∞ φ S_sol := contDiff_fst.comp_contDiffOn hsol_S
  have hL_S : ContDiffOn ℝ ∞ L S_sol := contDiff_snd.comp_contDiffOn hsol_S
  have hL_cont : ContinuousAt L z₀ :=
    (hL_S.contDiffAt (hS_open.mem_nhds hz₀_V)).continuousAt
  have hL_inv_nhds : ∀ᶠ z in 𝓝 z₀, (L z).IsInvertible := by
    let M : ℝ := 1 + ‖(ContinuousLinearMap.id ℝ E).inverse‖
    have htend : Filter.Tendsto (fun z ↦ M * ‖L z - ContinuousLinearMap.id ℝ E‖) (𝓝 z₀)
        (𝓝 (M * ‖L z₀ - ContinuousLinearMap.id ℝ E‖)) :=
      continuousAt_const.mul ((hL_cont.sub continuousAt_const).norm)
    have hid_inv : (ContinuousLinearMap.id ℝ E).IsInvertible :=
      ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ E)
    have hlt : M * ‖L z₀ - ContinuousLinearMap.id ℝ E‖ < (1 : ℝ) := by simp [hL₀]
    filter_upwards [htend.eventually (Iio_mem_nhds hlt)] with z hz
    exact hid_inv.of_mul_norm_sub_lt (le_add_of_nonneg_left zero_le_one) hz
  have hUS_nhds : ∀ᶠ z in 𝓝 z₀, z ∈ U ∧ z ∈ S_sol :=
    Filter.eventually_of_mem (Filter.inter_mem (hU.mem_nhds hz₀) (hS_open.mem_nhds hz₀_V))
      fun _ h ↦ h
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hUS_nhds.and hL_inv_nhds)
  have hB_U : Metric.ball z₀ ρ ⊆ U := fun z hz ↦ (hball z hz).1.1
  have hB_S : Metric.ball z₀ ρ ⊆ S_sol := fun z hz ↦ (hball z hz).1.2
  have hφ_B : ContDiffOn ℝ ∞ φ (Metric.ball z₀ ρ) := hφ_S.mono hB_S
  have hL_B : ContDiffOn ℝ ∞ L (Metric.ball z₀ ρ) := hL_S.mono hB_S
  have hL_diff : ∀ z ∈ Metric.ball z₀ ρ, DifferentiableAt ℝ L z := fun z hz ↦
    (hL_B.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
  have hL_inv : ∀ z ∈ Metric.ball z₀ ρ, (L z).IsInvertible := fun z hz ↦ (hball z hz).2
  have hsol_fderiv : ∀ z ∈ Metric.ball z₀ ρ, HasFDerivAt sol (flatFrameODE G (z, sol z)) z :=
    fun z hz ↦ hU_ode (z, q₀) (hB_S hz)
  have hφ_fderiv : ∀ z ∈ Metric.ball z₀ ρ, HasFDerivAt φ (L z) z :=
    fun z hz ↦ (hsol_fderiv z hz).fst
  have hL_ode : ∀ z ∈ Metric.ball z₀ ρ, ∀ a : E,
      fderiv ℝ L z a = (L z).comp (TauCeti.Manifold.christoffelSecondKind G z a) := fun z hz a ↦ by
    rw [(hsol_fderiv z hz).snd.fderiv]; rfl
  have hz₀B : z₀ ∈ Metric.ball z₀ ρ := Metric.mem_ball_self hρ
  obtain ⟨Θ, hΘ_fun, hz₀Θ, hΘ_src, hΘ_symm⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hφ_B Metric.isOpen_ball hz₀B (by simp)
      (e := ContinuousLinearEquiv.refl ℝ E) (by rw [(hφ_fderiv z₀ hz₀B).fderiv, hL₀]; rfl)
  refine ⟨Θ, hz₀Θ, hΘ_src.trans hB_U, by simp [hΘ_fun, hφ₀],
    by simpa only [hΘ_fun] using hφ_B.mono hΘ_src, hΘ_symm, fun w hw u v ↦ ?_⟩
  have hz'_B : Θ.symm w ∈ Metric.ball z₀ ρ := hΘ_src (Θ.map_target hw)
  have hcomp : (id : E → E) =ᶠ[𝓝 w] Θ ∘ Θ.symm :=
    Filter.eventually_of_mem (Θ.open_target.mem_nhds hw) fun w' hw' ↦ (Θ.right_inv hw').symm
  have hΘ_at : HasFDerivAt Θ (L (Θ.symm w)) (Θ.symm w) := by
    simpa only [← hΘ_fun] using hφ_fderiv (Θ.symm w) hz'_B
  have hΘs_at : DifferentiableAt ℝ Θ.symm w :=
    (hΘ_symm.contDiffAt (Θ.open_target.mem_nhds hw)).differentiableAt (by simp)
  have hchain : (L (Θ.symm w)).comp (fderiv ℝ Θ.symm w) = ContinuousLinearMap.id ℝ E :=
    ((hΘ_at.comp w hΘs_at.hasFDerivAt).congr_of_eventuallyEq hcomp).unique (hasFDerivAt_id w)
  have hderiv_symm : fderiv ℝ Θ.symm w = (L (Θ.symm w)).inverse := by
    ext y
    apply (hL_inv (Θ.symm w) hz'_B).injective
    have h2 := DFunLike.congr_fun hchain y
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h2
    rw [h2, (hL_inv (Θ.symm w) hz'_B).self_apply_inverse]
  rw [hderiv_symm]
  have hconst := eq_of_flatFrameODE_solution hU hsymm hnd
    (fun z hz ↦ (hG.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
    hρ hB_U hL_diff hL_inv hL_ode hz'_B u v
  simpa only [hL₀, ContinuousLinearMap.inverse_id, ContinuousLinearMap.coe_id', id_eq] using hconst

end FrameODE

end CoordCurvature

end PseudoRiemannian

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

section ChartCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [I.Boundaryless]

/-- On a boundaryless Hausdorff manifold, the Riemann curvature tensor of a Levi-Civita connection
`cov` at `y ∈ (extChartAt I x₀).source`, read in the canonical tangent-bundle trivialization at
`x₀`, coincides with `PseudoRiemannian.coordCurvature (g.chartMetric x₀) (extChartAt I x₀ y)`. -/
theorem IsLeviCivitaConnection.curvatureTensor_trivializationAt_eq_coordCurvature
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I)} [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsLeviCivitaConnection cov) (x₀ : M) {y : M}
    (hy : y ∈ (extChartAt I x₀).source) (a c w : E) :
    cov.curvatureTensor y
      ((trivializationAt E (TangentSpace I) x₀).symm y a)
      ((trivializationAt E (TangentSpace I) x₀).symm y c)
      ((trivializationAt E (TangentSpace I) x₀).symm y w) =
      (trivializationAt E (TangentSpace I) x₀).symm y
        (PseudoRiemannian.coordCurvature (g.chartMetric x₀) (extChartAt I x₀ y) a c w) := by
  let e := trivializationAt E (TangentSpace I) x₀
  let b := Module.finBasis ℝ E
  let hcovOn := cov.isCovariantDerivativeOn (s := e.baseSet)
  let Γm := christoffelMap b hcovOn
  let G := g.chartMetric x₀
  let Γc := TauCeti.Manifold.christoffelSecondKind G
  have hint (y' : M) : extChartAt I x₀ y' ∈ interior (Set.range I) := by
    rw [I.range_eq_univ, interior_univ]; exact Set.mem_univ _
  have hΓ_eq : Γm =ᶠ[𝓝 y] fun y' ↦ Γc (extChartAt I x₀ y') := by
    filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hy] with y' hy'
    ext v u
    rw [hcov.christoffelMap_apply_eq_christoffelSecondKind b hy' (hint y') v u]
    exact TauCeti.Manifold.christoffelSecondKind_comm
      (Filter.eventually_of_mem ((isOpen_extChartAt_target x₀).mem_nhds
        ((extChartAt I x₀).map_source hy')) fun z hz ↦
          LinearMap.BilinForm.isSymm_iff.mpr (g.isSymm_chartMetric hz)) u v
  have hΓc_diff : DifferentiableAt ℝ Γc (extChartAt I x₀ y) :=
    (TauCeti.Manifold.contDiffAt_christoffelSecondKind (hg := g.contDiffAt_chartMetric hy (hint y))
      (m := ∞) (n := 1) (by simp)
      (g.nondegenerate_chartMetric ((extChartAt I x₀).map_source hy))).differentiableAt one_ne_zero
  have hy_chart : y ∈ (chartAt H x₀).source := by rwa [← extChartAt_source I x₀]
  have hmvf : mvfderiv I Γm y =
      (fderiv ℝ Γc (extChartAt I x₀ y)).comp (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y) :=
    ((hΓc_diff.hasFDerivAt.hasMFDerivAt.comp y
      (mdifferentiableAt_extChartAt hy_chart).hasMFDerivAt).congr_of_eventuallyEq hΓ_eq).mfderiv
  have he_symm_inv (u : E) : mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y (e.symm y u) = u := by
    have hbase : y ∈ e.baseSet := by
      simpa only [e, TangentBundle.trivializationAt_baseSet] using hy_chart
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt hy_chart,
      ← e.symmL_apply (R := ℝ) hbase]
    exact e.continuousLinearMapAt_symmL hbase u
  have hmvf_apply (u : E) : mvfderiv I Γm y (e.symm y u) = fderiv ℝ Γc (extChartAt I x₀ y) u := by
    rw [hmvf]; exact congrArg (fderiv ℝ Γc (extChartAt I x₀ y)) (he_symm_inv u)
  have hΓ_y : christoffelMap b hcovOn y = Γc (extChartAt I x₀ y) := hΓ_eq.self_of_nhds
  rw [cov.curvatureTensor_symm_trivializationAt b x₀ hy a c w]
  congr 1
  rw [PseudoRiemannian.coordCurvature_def, hmvf_apply a, hmvf_apply c, hΓ_y]

/-- Vanishing of `cov.curvatureTensor` at `y ∈ (extChartAt I x₀).source` is equivalent to
vanishing of `PseudoRiemannian.coordCurvature (g.chartMetric x₀) (extChartAt I x₀ y)`. -/
theorem IsLeviCivitaConnection.curvatureTensor_eq_zero_iff_coordCurvature_eq_zero
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I)} [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsLeviCivitaConnection cov) (x₀ : M) {y : M}
    (hy : y ∈ (extChartAt I x₀).source) :
    cov.curvatureTensor y = 0 ↔
      PseudoRiemannian.coordCurvature (g.chartMetric x₀) (extChartAt I x₀ y) = 0 := by
  let e := trivializationAt E (TangentSpace I) x₀
  have hy_chart : y ∈ (chartAt H x₀).source := by rwa [← extChartAt_source I x₀]
  have hbase : y ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet] using hy_chart
  let eqv := e.continuousLinearEquivAt ℝ y hbase
  have heqv_symm (u : E) : eqv.symm u = e.symm y u :=
    congrFun (e.continuousLinearEquivAt_symm_apply ℝ y hbase) u
  constructor
  · intro h
    rw [PseudoRiemannian.coordCurvature_eq_zero_iff]
    intro a c w
    have h0 := hcov.curvatureTensor_trivializationAt_eq_coordCurvature x₀ hy a c w
    rw [h, LinearMap.zero_apply, ← heqv_symm] at h0
    exact eqv.symm.injective (h0.symm.trans (map_zero eqv.symm).symm)
  · intro h
    ext u v w
    obtain ⟨a, rfl⟩ := eqv.symm.surjective u
    obtain ⟨c, rfl⟩ := eqv.symm.surjective v
    obtain ⟨w', rfl⟩ := eqv.symm.surjective w
    rw [heqv_symm, heqv_symm, heqv_symm,
      hcov.curvatureTensor_trivializationAt_eq_coordCurvature x₀ hy a c w', h]
    change e.symm y 0 = 0
    rw [← heqv_symm 0, map_zero]

/-- **Local flat coordinate charts.** Around any point `x₀ : M` where the Riemann curvature tensor
of the Levi-Civita connection vanishes on an open neighborhood `U₀`, there exists `r > 0` and a
smooth coordinate chart `c : OpenPartialHomeomorph M (Fin n → ℝ)` onto `Metric.ball 0 r` with
`c x₀ = 0` in which `g` has constant diagonal `±1` coefficients ordered by
`orderedSignatureSigns (g.signature x₀).2 n`. -/
theorem exists_flatChart_of_curvatureTensor_eq_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {cov : CovariantDerivative I E (TangentSpace I)} [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsLeviCivitaConnection cov)
    {n : ℕ} (hn : Module.finrank ℝ E = n)
    {x₀ : M} {U₀ : Set M} (hU₀_open : IsOpen U₀) (hx₀U₀ : x₀ ∈ U₀)
    (hcurv : ∀ y ∈ U₀, cov.curvatureTensor y = 0) :
    ∃ (r : ℝ) (c : OpenPartialHomeomorph M (Fin n → ℝ)),
      0 < r ∧
      c.IsExtendTransChart I ∞ ∧
      ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ c c.source ∧
      ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ∞ c.symm c.target ∧
      x₀ ∈ c.source ∧
      c x₀ = 0 ∧
      c.target = Metric.ball 0 r ∧
      ∀ z ∈ Metric.ball 0 r, ∀ u v : Fin n → ℝ,
        g (c.symm z) (mfderiv 𝓘(ℝ, Fin n → ℝ) I c.symm z u)
          (mfderiv 𝓘(ℝ, Fin n → ℝ) I c.symm z v) =
          ∑ i : Fin n,
            PseudoRiemannian.orderedSignatureSigns (g.signature x₀).2 n i * u i * v i := by
  let e₀ := extChartAt I x₀
  let z₀ := e₀ x₀
  let G := g.chartMetric x₀
  let U : Set E := e₀.target ∩ e₀.symm ⁻¹' U₀
  have hU_open : IsOpen U :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀) hU₀_open
  have hz₀U : z₀ ∈ U := ⟨mem_extChartAt_target x₀, by simpa [z₀, e₀] using hx₀U₀⟩
  have hG_symm : ∀ z ∈ U, (G z).toBilinForm.IsSymm := fun _ hz ↦
    LinearMap.BilinForm.isSymm_iff.mpr (g.isSymm_chartMetric hz.1)
  have hG_nd : ∀ z ∈ U, (G z).toBilinForm.Nondegenerate := fun _ hz ↦
    g.nondegenerate_chartMetric hz.1
  have hG_curv : ∀ z ∈ U, PseudoRiemannian.coordCurvature G z = 0 := fun _ hz ↦ by
    have hiff := (hcov.curvatureTensor_eq_zero_iff_coordCurvature_eq_zero x₀
      (e₀.map_target hz.1)).mp (hcurv _ hz.2)
    rwa [e₀.right_inv hz.1] at hiff
  obtain ⟨Θ, hz₀Θ, hΘ_srcU, hΘ_z₀, hΘ_smooth, hΘ_symm_smooth, hΘ_metric⟩ :=
    PseudoRiemannian.exists_flatChart_of_coordCurvature_eq_zero hU_open
      ((g.contDiffOn_chartMetric x₀).mono Set.inter_subset_left) hG_symm hG_nd hG_curv hz₀U
  obtain ⟨e_diag, he_diag⟩ := PseudoRiemannian.exists_pseudoOrthonormalCLE (G z₀).toBilinForm
    (hG_symm z₀ hz₀U) (hG_nd z₀ hz₀U) hn
  have hsig : sigNeg (G z₀).toBilinForm.toQuadraticMap = (g.signature x₀).2 := by
    have hp := sigPos_sigNeg_tangentBilinFormInCoordinates (I := I) x₀
      (FiberBundle.mem_baseSet_trivializationAt' (F := E) (E := TangentSpace I) x₀) (g x₀)
    have hGz₀ : G z₀ = g.inCoordinates x₀ x₀ := by simp [G, z₀, e₀, chartMetric_def]
    rw [hGz₀, g.inCoordinates_eq_tangentBilinFormInCoordinates]
    exact (Prod.mk.inj hp).2.trans (g.signature_snd x₀).symm
  have h0_pre : (0 : Fin n → ℝ) ∈ e_diag ⁻¹' Θ.target := by
    simpa only [Set.mem_preimage, map_zero, ← hΘ_z₀] using Θ.map_source hz₀Θ
  obtain ⟨r, hr, hr_sub⟩ :=
    Metric.isOpen_iff.mp (Θ.open_target.preimage e_diag.continuous) 0 h0_pre
  let V_E : Set E := e_diag '' Metric.ball (0 : Fin n → ℝ) r
  have hV_E_open : IsOpen V_E := e_diag.toHomeomorph.isOpenMap _ Metric.isOpen_ball
  have hV_E_sub : V_E ⊆ Θ.target := Set.image_subset_iff.mpr hr_sub
  let Θ_r : OpenPartialHomeomorph E E := (Θ.symm.restrOpen V_E hV_E_open).symm
  have hΘ_r_tgt : Θ_r.target = V_E := Set.inter_eq_right.mpr hV_E_sub
  have hz₀_r : z₀ ∈ Θ_r.source := by
    refine ⟨hz₀Θ, ?_⟩
    rw [Set.mem_preimage, Θ.symm_symm, hΘ_z₀]
    exact ⟨0, Metric.mem_ball_self hr, map_zero e_diag⟩
  have hΘ_r_atlas : Θ_r ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ E :=
    Θ_r.mem_maximalAtlas_of_contMDiffOn
      (contMDiffOn_iff_contDiffOn.mpr (hΘ_smooth.mono Set.inter_subset_left))
      (contMDiffOn_iff_contDiffOn.mpr (hΘ_symm_smooth.mono (hΘ_r_tgt.symm ▸ hV_E_sub)))
  let c₀ : OpenPartialHomeomorph M H :=
    (((chartAt H x₀).transHomeomorph I.toHomeomorph).trans Θ_r).transHomeomorph
      I.toHomeomorph.symm
  have hc₀_atlas : c₀ ∈ IsManifold.maximalAtlas I ∞ M :=
    TauCeti.conj_chartAt_mem_maximalAtlas x₀ hΘ_r_atlas
  let c : OpenPartialHomeomorph M (Fin n → ℝ) := c₀.extendTrans I e_diag.symm.toHomeomorph
  have he_symm (z : Fin n → ℝ) : e_diag.symm.toHomeomorph.symm z = e_diag z := rfl
  have hI_right (x : E) : I (I.symm x) = x := I.right_inv (I.range_eq_univ ▸ Set.mem_univ x)
  have hc_tgt : c.target = Metric.ball 0 r := by
    ext z
    simp only [c, OpenPartialHomeomorph.extendTrans_target, Set.mem_preimage, he_symm]
    constructor
    · intro hz
      have hz_r : e_diag z ∈ Θ_r.target := by
        simpa [c₀, e₀, OpenPartialHomeomorph.transHomeomorph, hI_right] using hz.1
      rw [hΘ_r_tgt] at hz_r
      obtain ⟨z', hz', heqz'⟩ := hz_r
      rwa [← e_diag.injective heqz']
    · intro hz
      have hV : e_diag z ∈ Θ_r.target := hΘ_r_tgt ▸ ⟨z, hz, rfl⟩
      have hsrc : Θ_r.symm (e_diag z) ∈ e₀.target :=
        (hΘ_srcU (Set.inter_subset_left (Θ_r.map_target hV))).1
      have hI : I.symm (Θ_r.symm (e_diag z)) ∈ (chartAt H x₀).target := by
        have hsrc' : Θ_r.symm (e_diag z) ∈ Set.range I ∧
            I.symm (Θ_r.symm (e_diag z)) ∈ (chartAt H x₀).target := by
          simpa [e₀, extChartAt] using hsrc
        exact hsrc'.2
      simpa [c₀, OpenPartialHomeomorph.transHomeomorph, ModelWithCorners.toHomeomorph_apply,
        ModelWithCorners.toHomeomorph_symm_apply, hI_right] using And.intro hV hI
  refine ⟨r, c, hr,
    OpenPartialHomeomorph.isExtendTransChart_extendTrans hc₀_atlas
      e_diag.symm.contDiff e_diag.contDiff,
    c₀.contMDiffOn_extendTrans hc₀_atlas e_diag.symm.contDiff.contDiffOn,
    c₀.contMDiffOn_extendTrans_symm hc₀_atlas e_diag.contDiff.contDiffOn, ?_, ?_, hc_tgt, ?_⟩
  · rw [OpenPartialHomeomorph.extendTrans_source]
    exact ⟨mem_chart_source H x₀, by simpa [z₀, e₀, extChartAt] using hz₀_r⟩
  · rw [show c = c₀.extendTrans I e_diag.symm.toHomeomorph from rfl,
      OpenPartialHomeomorph.extendTrans_apply]
    simpa [c₀, hI_right, Θ_r, z₀, e₀, extChartAt] using hΘ_z₀
  · intro z hz u v
    have hzc : z ∈ c.target := hc_tgt.symm ▸ hz
    have hwΘ : e_diag z ∈ Θ.target := hV_E_sub ⟨z, hz, rfl⟩
    have hcsymm_eq : c.symm =ᶠ[𝓝 z] fun z' ↦ e₀.symm (Θ.symm (e_diag z')) := by
      filter_upwards [c.open_target.mem_nhds hzc] with z' _
      rw [show c = c₀.extendTrans I e_diag.symm.toHomeomorph from rfl,
        OpenPartialHomeomorph.extendTrans_symm_apply, he_symm]
      simp [c₀, hI_right, e₀, extChartAt, Θ_r]
    have hc_symm_diff : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) I c.symm z :=
      ((c₀.contMDiffOn_extendTrans_symm hc₀_atlas e_diag.contDiff.contDiffOn).contMDiffAt
        (c.open_target.mem_nhds hzc)).mdifferentiableAt (by simp)
    have hcsymm_val : c.symm z = e₀.symm (Θ.symm (e_diag z)) := hcsymm_eq.self_of_nhds
    have hz'_tgt : Θ.symm (e_diag z) ∈ e₀.target := (hΘ_srcU (Θ.map_target hwΘ)).1
    have hy'_chart : e₀.symm (Θ.symm (e_diag z)) ∈ (chartAt H x₀).source := by
      rw [← extChartAt_source I x₀]; exact e₀.map_target hz'_tgt
    have he₀_diff : MDifferentiableAt I 𝓘(ℝ, E) e₀ (c.symm z) :=
      hcsymm_val ▸ mdifferentiableAt_extChartAt hy'_chart
    have hcomp_eq : Θ.symm ∘ e_diag =ᶠ[𝓝 z] e₀ ∘ c.symm := by
      filter_upwards [hcsymm_eq, e_diag.continuous.continuousAt.preimage_mem_nhds
        (Θ.open_target.mem_nhds hwΘ)] with z' hz' hzw'
      rw [Function.comp_apply, Function.comp_apply, hz',
        e₀.right_inv (hΘ_srcU (Θ.map_target hzw')).1]
    have hΘs_diff : DifferentiableAt ℝ Θ.symm (e_diag z) :=
      (hΘ_symm_smooth.contDiffAt (Θ.open_target.mem_nhds hwΘ)).differentiableAt (by simp)
    have hderiv_eq :
        (mfderiv I 𝓘(ℝ, E) e₀ (c.symm z)).comp (mfderiv 𝓘(ℝ, Fin n → ℝ) I c.symm z) =
          (fderiv ℝ Θ.symm (e_diag z)).comp (e_diag : (Fin n → ℝ) →L[ℝ] E) :=
      (((he₀_diff.hasMFDerivAt.comp z hc_symm_diff.hasMFDerivAt).congr_of_eventuallyEq
        hcomp_eq).mfderiv).symm.trans
        (hΘs_diff.hasFDerivAt.comp z e_diag.hasFDerivAt).hasMFDerivAt.mfderiv
    have hmf_eval (ξ : TangentSpace 𝓘(ℝ, Fin n → ℝ) z) :
        (mfderiv I 𝓘(ℝ, E) e₀ (c.symm z) (mfderiv 𝓘(ℝ, Fin n → ℝ) I c.symm z ξ) : E) =
          fderiv ℝ Θ.symm (e_diag z) (e_diag ξ) :=
      DFunLike.congr_fun hderiv_eq ξ
    have hinv_e₀ (v' : TangentSpace I (c.symm z)) :
        (trivializationAt E (TangentSpace I) x₀).symm (c.symm z)
          (mfderiv I 𝓘(ℝ, E) e₀ (c.symm z) v' : E) = v' := by
      have hy_chart : c.symm z ∈ (chartAt H x₀).source := hcsymm_val ▸ hy'_chart
      have hbase : c.symm z ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by
        simpa only [TangentBundle.trivializationAt_baseSet] using hy_chart
      have hclm : (mfderiv I 𝓘(ℝ, E) e₀ (c.symm z) v' : E) =
          (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ (c.symm z) v' :=
        (DFunLike.congr_fun
          (TangentBundle.continuousLinearMapAt_trivializationAt hy_chart) v').symm
      rw [hclm, ← (trivializationAt E (TangentSpace I) x₀).symmL_apply (R := ℝ) hbase]
      exact (trivializationAt E (TangentSpace I) x₀).symmL_continuousLinearMapAt hbase v'
    let u' : TangentSpace 𝓘(ℝ, Fin n → ℝ) z := u
    let v' : TangentSpace 𝓘(ℝ, Fin n → ℝ) z := v
    have hG_eval :
        g (c.symm z) (mfderiv 𝓘(ℝ, Fin n → ℝ) I c.symm z u')
          (mfderiv 𝓘(ℝ, Fin n → ℝ) I c.symm z v') =
          G (Θ.symm (e_diag z)) (fderiv ℝ Θ.symm (e_diag z) (e_diag u))
            (fderiv ℝ Θ.symm (e_diag z) (e_diag v)) := by
      rw [← hinv_e₀ (mfderiv 𝓘(ℝ, Fin n → ℝ) I c.symm z u'),
        ← hinv_e₀ (mfderiv 𝓘(ℝ, Fin n → ℝ) I c.symm z v'),
        hmf_eval u', hmf_eval v', hcsymm_val]
      exact (g.chartMetric_apply hz'_tgt _ _).symm
    change g (c.symm z) (mfderiv 𝓘(ℝ, Fin n → ℝ) I c.symm z u')
      (mfderiv 𝓘(ℝ, Fin n → ℝ) I c.symm z v') = _
    rw [hG_eval, hΘ_metric (e_diag z) hwΘ (e_diag u) (e_diag v)]
    simpa only [hsig, ContinuousLinearMap.toBilinForm_apply] using he_diag u v

/-- **Local Minkowski coordinates on flat Lorentzian manifolds.** -/
theorem exists_minkowskiChart_of_curvatureTensor_eq_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {cov : CovariantDerivative I E (TangentSpace I)} [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsLeviCivitaConnection cov)
    {n : ℕ} (hn : Module.finrank ℝ E = n) (hg : IsLorentzianMetric (n - 1) g)
    {x₀ : M} {U₀ : Set M} (hU₀_open : IsOpen U₀) (hx₀U₀ : x₀ ∈ U₀)
    (hcurv : ∀ y ∈ U₀, cov.curvatureTensor y = 0) :
    0 < n ∧
      ∃ (r : ℝ) (c : OpenPartialHomeomorph M (Fin n → ℝ)),
        0 < r ∧
        c.IsExtendTransChart I ∞ ∧
        ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ c c.source ∧
        ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ∞ c.symm c.target ∧
        x₀ ∈ c.source ∧
        c x₀ = 0 ∧
        c.target = Metric.ball 0 r ∧
        ∀ z ∈ Metric.ball 0 r, ∀ u v : Fin n → ℝ,
          g (c.symm z) (mfderiv 𝓘(ℝ, Fin n → ℝ) I c.symm z u)
            (mfderiv 𝓘(ℝ, Fin n → ℝ) I c.symm z v) =
            ∑ i : Fin n, (if i.val = 0 then (-1 : ℝ) else 1) * u i * v i := by
  obtain ⟨hpos, -⟩ := g.exists_lorentzian_orthonormalEquiv hn hg x₀
  obtain ⟨r, c, hr, hc_ext, hc_src, hc_tgt, hx₀c, hcx₀, hctgt, hmetric⟩ :=
    g.exists_flatChart_of_curvatureTensor_eq_zero hcov hn hU₀_open hx₀U₀ hcurv
  refine ⟨hpos, r, c, hr, hc_ext, hc_src, hc_tgt, hx₀c, hcx₀, hctgt, fun z hz u v ↦ ?_⟩
  rw [hmetric z hz u v, congrArg Prod.snd ((isLorentzianMetric_iff (n - 1) g).mp hg x₀)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [PseudoRiemannian.orderedSignatureSigns_one_eq hpos i]

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] in
/-- Converse in the preferred chart: locally constant `g.chartMetric x₀` near `extChartAt I x₀ x₀`
has vanishing Christoffel symbols and vanishing coordinate curvature. -/
theorem chartMetric_christoffelSecondKind_eq_zero_and_coordCurvature_eq_zero_of_eventually_const
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x₀ : M)
    (hconst : ∀ᶠ z in 𝓝 (extChartAt I x₀ x₀),
      g.chartMetric x₀ z = g.chartMetric x₀ (extChartAt I x₀ x₀)) :
    TauCeti.Manifold.christoffelSecondKind (g.chartMetric x₀) (extChartAt I x₀ x₀) = 0 ∧
      PseudoRiemannian.coordCurvature (g.chartMetric x₀) (extChartAt I x₀ x₀) = 0 :=
  ⟨PseudoRiemannian.christoffelSecondKind_eq_zero_of_eventually_const hconst,
    PseudoRiemannian.coordCurvature_eq_zero_of_eventually_const hconst⟩

end ChartCurvature

section ConverseConstantChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem isInvertible_mfderiv_chart_and_symm {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {c : OpenPartialHomeomorph M F}
    (hc_src : ContMDiffOn I 𝓘(ℝ, F) ∞ c c.source)
    (hc_tgt : ContMDiffOn 𝓘(ℝ, F) I ∞ c.symm c.target) {y : M} (hy : y ∈ c.source) :
    (mfderiv I 𝓘(ℝ, F) c y).IsInvertible ∧
      (mfderiv 𝓘(ℝ, F) I c.symm (c y)).IsInvertible ∧
      (mfderiv I 𝓘(ℝ, F) c y).inverse = mfderiv 𝓘(ℝ, F) I c.symm (c y) := by
  have hc_diff : MDifferentiableAt I 𝓘(ℝ, F) c y :=
    (hc_src.contMDiffAt (c.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hcs_diff : MDifferentiableAt 𝓘(ℝ, F) I c.symm (c y) :=
    (hc_tgt.contMDiffAt (c.open_target.mem_nhds (c.map_source hy))).mdifferentiableAt (by simp)
  have hleft_eq : (id : M → M) =ᶠ[𝓝 y] c.symm ∘ c :=
    Filter.eventually_of_mem (c.open_source.mem_nhds hy) fun y' hy' ↦ (c.left_inv hy').symm
  have hleft :
      (mfderiv 𝓘(ℝ, F) I c.symm (c y)).comp (mfderiv I 𝓘(ℝ, F) c y) =
        ContinuousLinearMap.id ℝ (TangentSpace I y) :=
    (((hcs_diff.hasMFDerivAt.comp y hc_diff.hasMFDerivAt).congr_of_eventuallyEq
      hleft_eq).mfderiv).symm.trans (hasMFDerivAt_id y).mfderiv
  have hright_eq : (id : F → F) =ᶠ[𝓝 (c y)] c ∘ c.symm :=
    Filter.eventually_of_mem (c.open_target.mem_nhds (c.map_source hy))
      fun z hz ↦ (c.right_inv hz).symm
  have hc_diff_symm : HasMFDerivAt I 𝓘(ℝ, F) c (c.symm (c y)) (mfderiv I 𝓘(ℝ, F) c y) := by
    rw [c.left_inv hy]; exact hc_diff.hasMFDerivAt
  have hright :
      (mfderiv I 𝓘(ℝ, F) c y).comp (mfderiv 𝓘(ℝ, F) I c.symm (c y)) =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, F) (c y)) :=
    (((hc_diff_symm.comp (c y) hcs_diff.hasMFDerivAt).congr_of_eventuallyEq
      hright_eq).mfderiv).symm.trans (hasMFDerivAt_id (c y)).mfderiv
  exact ⟨ContinuousLinearMap.IsInvertible.of_inverse hright hleft,
    ContinuousLinearMap.IsInvertible.of_inverse hleft hright,
    ContinuousLinearMap.inverse_eq hright hleft⟩

/-- Coordinate vector fields of a smooth chart in which `g` has constant coefficients are
`cov`-parallel on the chart domain. -/
theorem covariantDerivative_coordVectorField_eq_zero_of_const_chart
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {cov : CovariantDerivative I E (TangentSpace I)}
    (hcov : g.IsLeviCivitaConnection cov)
    {c : OpenPartialHomeomorph M F}
    (hc_src : ContMDiffOn I 𝓘(ℝ, F) ∞ c c.source)
    (hc_tgt : ContMDiffOn 𝓘(ℝ, F) I ∞ c.symm c.target)
    (K : F →L[ℝ] F →L[ℝ] ℝ)
    (hconst : ∀ z ∈ c.target, ∀ u v : F,
      g (c.symm z) (mfderiv 𝓘(ℝ, F) I c.symm z u) (mfderiv 𝓘(ℝ, F) I c.symm z v) = K u v) :
    let X : F → Π y : M, TangentSpace I y :=
      fun u ↦ VectorField.mpullback I 𝓘(ℝ, F) c (fun _ : F ↦ u)
    (∀ u : F, ContMDiffOn I I.tangent ∞ (fun y ↦ (X u y : TangentBundle I M)) c.source) ∧
    (∀ y ∈ c.source, ∀ u : F, X u y = mfderiv 𝓘(ℝ, F) I c.symm (c y) u) ∧
    (∀ y ∈ c.source, ∀ u v : F, VectorField.mlieBracket I (X u) (X v) y = 0) ∧
    (∀ y ∈ c.source, ∀ u v : F, cov (X v) y (X u y) = 0) := by
  let V_const : F → Π z : F, TangentSpace 𝓘(ℝ, F) z := fun w _ ↦ w
  let X : F → Π y : M, TangentSpace I y := fun u ↦ VectorField.mpullback I 𝓘(ℝ, F) c (V_const u)
  have hV_smooth (w : F) :
      ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F).tangent ∞ (fun z ↦ (V_const w z : TangentBundle 𝓘(ℝ, F) F)) :=
    (contMDiff_vectorSpace_iff_contDiff (V := V_const w)).2 contDiff_const
  have hX_val : ∀ y ∈ c.source, ∀ u : F, X u y = mfderiv 𝓘(ℝ, F) I c.symm (c y) u :=
    fun y hy u ↦ congrArg (fun L : TangentSpace 𝓘(ℝ, F) (c y) →L[ℝ] TangentSpace I y ↦ L u)
      (isInvertible_mfderiv_chart_and_symm hc_src hc_tgt hy).2.2
  have hX_smooth : ∀ u : F,
      ContMDiffOn I I.tangent ∞ (fun y ↦ (X u y : TangentBundle I M)) c.source :=
    fun u y hy ↦ ((hV_smooth u (c y)).mpullback_vectorField_preimage
      (hc_src.contMDiffAt (c.open_source.mem_nhds hy))
      (isInvertible_mfderiv_chart_and_symm hc_src hc_tgt hy).1 (by simp)).contMDiffWithinAt
  have hX_bracket : ∀ y ∈ c.source, ∀ u v : F, VectorField.mlieBracket I (X u) (X v) y = 0 := by
    intro y hy u v
    let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsManifold 𝓘(ℝ, F) (minSmoothness ℝ 2) F := IsManifold.of_le (n := ∞) (by simp)
    have hmp := VectorField.mpullback_mlieBracket
      (hV := (hV_smooth u (c y)).mdifferentiableAt (by simp))
      (hW := (hV_smooth v (c y)).mdifferentiableAt (by simp))
      (hf := hc_src.contMDiffAt (c.open_source.mem_nhds hy)) (by simp)
    have hzero : VectorField.mlieBracket 𝓘(ℝ, F) (V_const u) (V_const v) = 0 := by
      ext z; exact VectorField.mlieBracket_const_model_space u v z
    rw [← hmp, hzero, VectorField.mpullback_zero]; rfl
  refine ⟨hX_smooth, hX_val, hX_bracket, fun y hy u v ↦ ?_⟩
  have hderiv_zero (a b : F) (Z : Π y' : M, TangentSpace I y') :
      mvfderiv I (fun y' ↦ g y' (X a y') (X b y')) y (Z y) = 0 := by
    have hpair_eq : (fun y' ↦ g y' (X a y') (X b y')) =ᶠ[𝓝 y] fun _ ↦ K a b := by
      filter_upwards [c.open_source.mem_nhds hy] with y' hy'
      rw [hX_val y' hy' a, hX_val y' hy' b]
      have hconst' := hconst (c y') (c.map_source hy') a b
      rwa [c.left_inv hy'] at hconst'
    have hfd : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun y' ↦ g y' (X a y') (X b y')) y 0 :=
      (hasMFDerivAt_const (I := I) (I' := 𝓘(ℝ, ℝ)) (K a b) y).congr_of_eventuallyEq hpair_eq
    rw [mvfderiv, hfd.mfderiv]; rfl
  have hXu_diff : MDiffAt (T% (X u)) y :=
    ((hX_smooth u).contMDiffAt (c.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hXv_diff : MDiffAt (T% (X v)) y :=
    ((hX_smooth v).contMDiffAt (c.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hcov_zero_w (w : F) : g y (cov (X v) y (X u y)) (X w y) = 0 := by
    have hXw_diff : MDiffAt (T% (X w)) y :=
      ((hX_smooth w).contMDiffAt (c.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
    have hkos := hcov.two_apply_eq_koszul hXu_diff hXv_diff hXw_diff
    rw [g.koszul_apply, hderiv_zero v w (X u), hderiv_zero w u (X v), hderiv_zero u v (X w),
      hX_bracket y hy u v, hX_bracket y hy u w, hX_bracket y hy v w] at hkos
    simp only [map_zero, zero_apply, add_zero, sub_zero] at hkos
    linarith
  refine (g.nondegenerate y).1 _ fun ξ ↦ ?_
  obtain ⟨w, hw⟩ := (isInvertible_mfderiv_chart_and_symm hc_src hc_tgt hy).2.1.surjective ξ
  rw [← hw, ← hX_val y hy w]
  exact hcov_zero_w w

/-- **Converse: constant metric coefficients in any smooth chart imply vanishing curvature.** -/
theorem curvatureTensor_eq_zero_of_const_chart {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {cov : CovariantDerivative I E (TangentSpace I)} [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsLeviCivitaConnection cov)
    {c : OpenPartialHomeomorph M F}
    (hc_src : ContMDiffOn I 𝓘(ℝ, F) ∞ c c.source)
    (hc_tgt : ContMDiffOn 𝓘(ℝ, F) I ∞ c.symm c.target)
    (K : F →L[ℝ] F →L[ℝ] ℝ)
    (hconst : ∀ z ∈ c.target, ∀ u v : F,
      g (c.symm z) (mfderiv 𝓘(ℝ, F) I c.symm z u) (mfderiv 𝓘(ℝ, F) I c.symm z v) = K u v)
    {y : M} (hy : y ∈ c.source) :
    cov.curvatureTensor y = 0 := by
  let X : F → Π z : M, TangentSpace I z :=
    fun u ↦ VectorField.mpullback I 𝓘(ℝ, F) c (fun _ : F ↦ u)
  obtain ⟨hX_smooth, hX_val, hX_bracket, hX_cov⟩ :=
    covariantDerivative_coordVectorField_eq_zero_of_const_chart g hcov hc_src hc_tgt K hconst
  have hsurj : Function.Surjective (fun u : F ↦ X u y) := fun ξ ↦ by
    obtain ⟨u, hu⟩ := (isInvertible_mfderiv_chart_and_symm hc_src hc_tgt hy).2.1.surjective ξ
    exact ⟨u, (hX_val y hy u).trans hu⟩
  ext ξ₁ ξ₂ ξ₃
  obtain ⟨a, rfl⟩ := hsurj ξ₁
  obtain ⟨b, rfl⟩ := hsurj ξ₂
  obtain ⟨d, rfl⟩ := hsurj ξ₃
  rw [cov.curvatureTensor_apply_of_contMDiffOn y c.open_source hy
    (hX_smooth a) (hX_smooth b) (hX_smooth d), cov.curvatureOperator_apply]
  have hiter_zero (u v : F) : cov (fun y' ↦ cov (X d) y' (X u y')) y (X v y) = 0 := by
    have heq : (fun y' ↦ cov (X d) y' (X u y')) =ᶠ[𝓝 y] (0 : Π z : M, TangentSpace I z) :=
      Filter.eventually_of_mem (c.open_source.mem_nhds hy) fun y' hy' ↦ hX_cov y' hy' u d
    have hcov_on : ContMDiffCovariantDerivativeOn E ∞ cov.toFun c.source :=
      cov.contMDiffCovariantDerivativeOn_of_isOpen (n := ∞) c.open_source
    have hsmooth : ContMDiffOn I I.tangent ∞
        (fun y' ↦ TotalSpace.mk' E y' (cov (X d) y' (X u y'))) c.source :=
      (hcov_on.contMDiff (by simpa using hX_smooth d)).clm_bundle_apply (hX_smooth u)
    have hd₁ : MDiffAt (T% (fun y' ↦ cov (X d) y' (X u y'))) y :=
      (hsmooth.contMDiffAt (c.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
    have hd₂ : MDiffAt (T% (0 : Π z : M, TangentSpace I z)) y :=
      (contMDiff_zeroSection ℝ (TangentSpace I : M → Type _) (n := ∞)).mdifferentiable (by simp) y
    rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hd₁ hd₂ Filter.univ_mem heq]
    simp only [cov.isCovariantDerivativeOnUniv.zero, zero_apply]
  rw [hiter_zero b a, hiter_zero a b, hX_bracket y hy a b, map_zero, sub_zero, sub_zero]
  simp

end ConverseConstantChart

end TauCeti.Manifold.ContMDiffNondegenerateMetric

/-! ### 3. Parallel 1-Forms in Flat Coordinate Charts -/

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Parallel 1-forms have constant coefficients in flat charts.** Let `c : M ⇀ F` be a smooth
chart with nonempty preconnected target in which `g` has constant coefficients. Any differentiable
1-form `b` parallel for `cov.hom (CovariantDerivative.trivial ℝ)` on `c.source` has constant
coordinate representation `z ↦ b (c.symm z) (mfderiv ... c.symm z u) = α u`. -/
theorem parallel_oneForm_eq_const_in_flatChart {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {cov : CovariantDerivative I E (TangentSpace I)}
    (hcov : g.IsLeviCivitaConnection cov)
    {c : OpenPartialHomeomorph M F}
    (hc_src : ContMDiffOn I 𝓘(ℝ, F) ∞ c c.source)
    (hc_tgt : ContMDiffOn 𝓘(ℝ, F) I ∞ c.symm c.target)
    (hconn : IsPreconnected c.target) (hne : c.target.Nonempty)
    (K : F →L[ℝ] F →L[ℝ] ℝ)
    (hconst : ∀ z ∈ c.target, ∀ u v : F,
      g (c.symm z) (mfderiv 𝓘(ℝ, F) I c.symm z u) (mfderiv 𝓘(ℝ, F) I c.symm z v) = K u v)
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb_diff : ∀ x ∈ c.source, MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)) x)
    (hb_par : ∀ x ∈ c.source, cov.hom (CovariantDerivative.trivial ℝ) b x = 0) :
    ∃ α : F →L[ℝ] ℝ, ∀ z ∈ c.target, ∀ u : F,
      b (c.symm z) (mfderiv 𝓘(ℝ, F) I c.symm z u) = α u := by
  let X : F → Π y : M, TangentSpace I y :=
    fun u ↦ VectorField.mpullback I 𝓘(ℝ, F) c (fun _ : F ↦ u)
  obtain ⟨hX_smooth, hX_val, -, hX_cov⟩ :=
    covariantDerivative_coordVectorField_eq_zero_of_const_chart g hcov hc_src hc_tgt K hconst
  obtain ⟨z₀, hz₀⟩ := hne
  refine ⟨(b (c.symm z₀)).comp (mfderiv 𝓘(ℝ, F) I c.symm z₀), fun z hz u ↦ ?_⟩
  let f_u : M → ℝ := fun y ↦ b y (X u y)
  have hf_u_diff : ∀ y ∈ c.source, MDifferentiableAt I 𝓘(ℝ, ℝ) f_u y := fun y hy ↦ by
    have hXu : MDiffAt (T% (X u)) y :=
      ((hX_smooth u).contMDiffAt (c.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
    have happ := (hb_diff y hy).clm_bundle_apply (E₂ := Bundle.Trivial M ℝ) hXu
    have hsec := (mdifferentiableAt_section_iff I (F := ℝ) (E := Bundle.Trivial M ℝ) f_u
      (b₀ := y)).mp happ
    simpa only [Bundle.Trivial.eq_trivialization M ℝ (trivializationAt ℝ (Bundle.Trivial M ℝ) y),
      Bundle.Trivial.trivialization_apply] using hsec
  have hf_u_deriv : ∀ y ∈ c.source, mfderiv I 𝓘(ℝ, ℝ) f_u y = 0 := fun y hy ↦ by
    ext ξ
    obtain ⟨v', hv⟩ := (isInvertible_mfderiv_chart_and_symm hc_src hc_tgt hy).2.1.surjective ξ
    have hXv : X v' y = ξ := (hX_val y hy v').trans hv
    have hXu : MDiffAt (T% (X u)) y :=
      ((hX_smooth u).contMDiffAt (c.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
    have hpar := congrArg (fun T : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ ↦
      T (X v' y) (X u y)) (hb_par y hy)
    rw [CovariantDerivative.hom_apply cov (CovariantDerivative.trivial ℝ) (hb_diff y hy) hXu
      (X v' y), CovariantDerivative.trivial_apply, hX_cov y hy v' u, map_zero, sub_zero, hXv]
      at hpar
    have hpar' : NormedSpace.fromTangentSpace (f_u y) (mfderiv I 𝓘(ℝ, ℝ) f_u y ξ) = 0 := by
      simpa [f_u, mvfderiv] using hpar
    exact (NormedSpace.fromTangentSpace (f_u y)).map_eq_zero_iff.mp hpar'
  let ψ_u : F → ℝ := fun w ↦ b (c.symm w) (mfderiv 𝓘(ℝ, F) I c.symm w u)
  have heq_w (w : F) (hw : w ∈ c.target) : ψ_u =ᶠ[𝓝 w] f_u ∘ c.symm := by
    filter_upwards [c.open_target.mem_nhds hw] with w' hw'
    dsimp only [ψ_u, Function.comp_apply, f_u]
    have hx_val := hX_val (c.symm w') (c.map_target hw') u
    rw [c.right_inv hw'] at hx_val
    exact congrArg (b (c.symm w')) hx_val.symm
  have hψ_diff : MDifferentiableOn 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ψ_u c.target := fun w hw ↦
    (((hf_u_diff _ (c.map_target hw)).comp w ((hc_tgt.contMDiffAt
      (c.open_target.mem_nhds hw)).mdifferentiableAt (by simp))).congr_of_eventuallyEq
      (heq_w w hw)).mdifferentiableWithinAt
  have hψ_zero : ∀ w ∈ c.target, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ψ_u w = 0 := fun w hw ↦ by
    have hsw := c.map_target hw
    have hcs_at := (hc_tgt.contMDiffAt (c.open_target.mem_nhds hw)).mdifferentiableAt (by simp)
    have hcomp := (hf_u_diff _ hsw).hasMFDerivAt.comp w hcs_at.hasMFDerivAt
    rw [hf_u_deriv _ hsw, ContinuousLinearMap.zero_comp] at hcomp
    exact (hcomp.congr_of_eventuallyEq (heq_w w hw)).mfderiv
  have hψ_loc : ∀ w ∈ c.target, ψ_u =ᶠ[𝓝 w] fun _ ↦ ψ_u w :=
    fun w hw ↦ hψ_diff.eventuallyEq_const_of_mfderiv_eq_zero c.open_target hψ_zero hw
  let S₁ : Set F := c.target ∩ {w | ψ_u w = ψ_u z₀}
  let S₂ : Set F := c.target ∩ {w | ψ_u w ≠ ψ_u z₀}
  have hS₁_open : IsOpen S₁ := isOpen_iff_mem_nhds.2 fun w hw ↦ by
    filter_upwards [c.open_target.mem_nhds hw.1, hψ_loc w hw.1] with w' hw' hval
    exact ⟨hw', hval.trans hw.2⟩
  have hS₂_open : IsOpen S₂ := isOpen_iff_mem_nhds.2 fun w hw ↦ by
    filter_upwards [c.open_target.mem_nhds hw.1, hψ_loc w hw.1] with w' hw' hval
    exact ⟨hw', fun h ↦ hw.2 (hval.symm.trans h)⟩
  have hsplit := hconn.subset_or_subset hS₁_open hS₂_open
    (Set.disjoint_left.2 fun _ h₁ h₂ ↦ h₂.2 h₁.2) fun w hw ↦
    (Classical.em (ψ_u w = ψ_u z₀)).imp (fun h ↦ ⟨hw, h⟩) (fun h ↦ ⟨hw, h⟩)
  change ψ_u z = b (c.symm z₀) (mfderiv 𝓘(ℝ, F) I c.symm z₀ u)
  rcases hsplit with h1 | h2
  · exact (h1 hz).2
  · exact False.elim ((h2 hz₀).2 rfl)

/-- Coordinate-sum specialization of `parallel_oneForm_eq_const_in_flatChart` on an open ball. -/
theorem parallel_oneForm_eq_sum_const_in_flatChart {n : ℕ}
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {cov : CovariantDerivative I E (TangentSpace I)}
    (hcov : g.IsLeviCivitaConnection cov)
    {c : OpenPartialHomeomorph M (Fin n → ℝ)}
    (hc_src : ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ c c.source)
    (hc_tgt : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ∞ c.symm c.target)
    {r : ℝ} (hr : 0 < r) (hball : c.target = Metric.ball 0 r)
    (K : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ)
    (hconst : ∀ z ∈ c.target, ∀ u v : Fin n → ℝ,
      g (c.symm z) (mfderiv 𝓘(ℝ, Fin n → ℝ) I c.symm z u)
        (mfderiv 𝓘(ℝ, Fin n → ℝ) I c.symm z v) = K u v)
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb_diff : ∀ x ∈ c.source, MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)) x)
    (hb_par : ∀ x ∈ c.source, cov.hom (CovariantDerivative.trivial ℝ) b x = 0) :
    ∃ coeff : Fin n → ℝ, ∀ z ∈ Metric.ball (0 : Fin n → ℝ) r, ∀ u : Fin n → ℝ,
      b (c.symm z) (mfderiv 𝓘(ℝ, Fin n → ℝ) I c.symm z u) = ∑ i : Fin n, coeff i * u i := by
  obtain ⟨α, hα⟩ := g.parallel_oneForm_eq_const_in_flatChart hcov hc_src hc_tgt
    (hball ▸ (convex_ball (0 : Fin n → ℝ) r).isPreconnected)
    (hball ▸ ⟨0, Metric.mem_ball_self hr⟩) K hconst hb_diff hb_par
  refine ⟨fun i ↦ α (Pi.single i 1), fun z hz u ↦ ?_⟩
  rw [hα z (hball ▸ hz) u]
  have hu : u = ∑ i : Fin n, u i • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
    ext j; simp [Pi.single_apply]
  conv_lhs => rw [hu]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

end TauCeti.Manifold.ContMDiffNondegenerateMetric

/-! ### 4. Concrete Witness on Minkowski 3-Space -/

namespace PseudoRiemannian

open TauCeti.Manifold

private theorem isLeviCivitaConnection_minkowskiMetric3 :
    minkowskiMetric3.IsLeviCivitaConnection
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))) := by
  let cov0 := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3))
  refine ⟨?_, CovariantDerivative.torsion_leviCivitaConnection_eq_zero _⟩
  rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]
  intro x Y Z hY hZ v
  have hfY : DifferentiableAt ℝ Y x :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hY
  have hfZ : DifferentiableAt ℝ Z x :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hZ
  have hd := (minkowskiBilin3CLM.isBoundedBilinearMap.hasFDerivAt (p := (Y x, Z x))).comp x
    (hfY.hasFDerivAt.prodMk hfZ.hasFDerivAt)
  have hY' := leviCivitaConnection_eq_fderiv_model_space (x := x) hfY v
  have hZ' := leviCivitaConnection_eq_fderiv_model_space (x := x) hfZ v
  have hfun : (fun y ↦ minkowskiMetric3 y (Y y) (Z y)) =
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        minkowskiBilin3CLM p.1 p.2) ∘ fun y ↦ (Y y, Z y) := by
    ext y; exact minkowskiMetric3_apply y (Y y) (Z y)
  rw [mvfderiv_eq_fderiv, hfun, hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    IsBoundedBilinearMap.deriv_apply, minkowskiMetric3_apply, NormedSpace.fromTangentSpace]
  simp only [tangentSpaceCastModel] at hY' hZ'
  change minkowskiBilin3CLM (Y x) (fderiv ℝ Z x v) +
      minkowskiBilin3CLM (fderiv ℝ Y x v) (Z x) =
    minkowskiBilin3CLM (cov0 Y x v) (Z x) + minkowskiBilin3CLM (Y x) (cov0 Z x v)
  change cov0 Y x v = fderiv ℝ Y x v at hY'
  change cov0 Z x v = fderiv ℝ Z x v at hZ'
  rw [hY', hZ', add_comm]

private theorem isLorentzianMetric_minkowskiMetric3 :
    IsLorentzianMetric 2 minkowskiMetric3 := by
  refine isLorentzianMetric_of_signature_eq (x₀ := (0 : EuclideanSpace ℝ (Fin 3))) ?_
  have hmem := FiberBundle.mem_baseSet_trivializationAt'
    (F := EuclideanSpace ℝ (Fin 3)) (E := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    (0 : EuclideanSpace ℝ (Fin 3))
  have hsig := sigPos_sigNeg_tangentBilinFormInCoordinates
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (0 : EuclideanSpace ℝ (Fin 3)) hmem (minkowskiMetric3 0)
  let w : Fin 3 → ℝ := ![1, 1, -1]
  have heq : (tangentBilinFormInCoordinates (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) 0 0
      (minkowskiMetric3 0)).toBilinForm.toQuadraticMap.Equivalent
      (QuadraticMap.weightedSumSquares ℝ w) := by
    refine ⟨⟨(EuclideanSpace.equiv (Fin 3) ℝ).toLinearEquiv, fun v ↦ ?_⟩⟩
    have hm : minkowskiMetric3 (0 : EuclideanSpace ℝ (Fin 3))
        (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (0 : EuclideanSpace ℝ (Fin 3)))
        (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (0 : EuclideanSpace ℝ (Fin 3))) =
        minkowskiBilin3CLM v v := minkowskiMetric3_apply _ _ _
    rw [LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply,
      tangentBilinFormInCoordinates_apply 0 hmem (minkowskiMetric3 0) v v,
      TangentBundle.trivializationAt_symm_apply_self, hm]
    simp [w, Fin.sum_univ_three, QuadraticMap.weightedSumSquares_apply,
      minkowskiBilin3CLM_apply]
    ring
  refine Prod.ext ?_ ?_
  · rw [minkowskiMetric3.signature_fst 0, ← (Prod.mk.inj hsig).1,
      QuadraticForm.sigPos_of_equiv_weightedSumSquares heq]
    have hp : {i : Fin 3 | 0 < w i} = ({0, 1} : Set (Fin 3)) := by ext i; fin_cases i <;> simp [w]
    rw [hp]; simp
  · rw [minkowskiMetric3.signature_snd 0, ← (Prod.mk.inj hsig).2,
      QuadraticForm.sigNeg_of_equiv_weightedSumSquares heq]
    have hn : {i : Fin 3 | w i < 0} = ({2} : Set (Fin 3)) := by ext i; fin_cases i <;> simp [w]
    rw [hn]; simp

/-- **Concrete Minkowski 3-space witness.** On `EuclideanSpace ℝ (Fin 3)` equipped with
`minkowskiMetric3` (whose coordinate diagonal is `![1, 1, -1]`),
`exists_minkowskiChart_of_curvatureTensor_eq_zero` produces a smooth chart `c` around `0`
reordering the metric into canonical Minkowski form `![-1, 1, 1]`, and the nonzero parallel
1-form `dx₀` expands with constant coefficients in `c`. -/
theorem minkowskiMetric3_minkowskiChart_and_parallelOneForm_witness :
    ∃ (r : ℝ) (c : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (Fin 3 → ℝ))
      (b : (x : EuclideanSpace ℝ (Fin 3)) →
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x →L[ℝ] ℝ)
      (coeff : Fin 3 → ℝ),
      0 < r ∧
      (0 : EuclideanSpace ℝ (Fin 3)) ∈ c.source ∧
      c 0 = 0 ∧
      c.target = Metric.ball 0 r ∧
      b 0 (EuclideanSpace.basisFun (Fin 3) ℝ 0) = 1 ∧
      (∀ z ∈ Metric.ball (0 : Fin 3 → ℝ) r, ∀ u v : Fin 3 → ℝ,
        minkowskiMetric3 (c.symm z)
          (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) c.symm z u)
          (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) c.symm z v) =
          ∑ i : Fin 3, (if i.val = 0 then (-1 : ℝ) else 1) * u i * v i) ∧
      (∀ z ∈ Metric.ball (0 : Fin 3 → ℝ) r, ∀ u : Fin 3 → ℝ,
        b (c.symm z)
          (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) c.symm z u) =
          ∑ i : Fin 3, coeff i * u i) := by
  let cov0 := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3))
  obtain ⟨-, r, c, hr, -, hc_src, hc_tgt, h0c, hc0, hctgt, hmetric⟩ :=
    minkowskiMetric3.exists_minkowskiChart_of_curvatureTensor_eq_zero
      isLeviCivitaConnection_minkowskiMetric3 finrank_euclideanSpace_fin
      isLorentzianMetric_minkowskiMetric3 isOpen_univ
      (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 3)))
      (fun y _ ↦ curvatureTensor_leviCivitaConnection_model_space y)
  let b : (x : EuclideanSpace ℝ (Fin 3)) →
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x →L[ℝ] ℝ :=
    fun _ ↦ EuclideanSpace.proj 0
  have hb_smooth : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        (E := fun z ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) z →L[ℝ] ℝ) y (b y)) := by
    refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
      (F₁ := EuclideanSpace ℝ (Fin 3)) (V := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (F₂ := ℝ) (W := Bundle.Trivial (EuclideanSpace ℝ (Fin 3)) ℝ)
      (c := fun _ ↦ EuclideanSpace.proj 0) fun _ _ _ _ ↦ ?_
    ext u
    simp only [ContinuousLinearMap.inCoordinates, b, ContinuousLinearMap.comp_apply,
      TangentBundle.symmL_model_space, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
    rfl
  have hb_diff := fun x (_ : x ∈ c.source) ↦ hb_smooth.mdifferentiable (by simp) x
  have hb_par : ∀ x ∈ c.source, cov0.hom (CovariantDerivative.trivial ℝ) b x = 0 := by
    intro x _
    ext v w
    let w₀ : EuclideanSpace ℝ (Fin 3) := w
    let W_const : Π y : EuclideanSpace ℝ (Fin 3),
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y := fun _ ↦ w₀
    have hW : MDiffAt (T% W_const) x :=
      ((contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := W_const)).2
        contDiff_const).mdifferentiableAt (by simp)
    change cov0.hom (CovariantDerivative.trivial ℝ) b x v (W_const x) = 0
    rw [cov0.hom_apply (CovariantDerivative.trivial ℝ) (hb_smooth.mdifferentiable (by simp) x)
      hW v, CovariantDerivative.trivial_apply]
    have hcov0 : cov0 W_const x = 0 := leviCivitaConnection_const_model_space w₀ x
    have hfd :
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) (fun y ↦ b y (W_const y)) x = 0 :=
      ((hasMFDerivAt_const (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (I' := 𝓘(ℝ, ℝ))
        (b x (W_const x)) x).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).mfderiv
    rw [hcov0, zero_apply, map_zero, sub_zero, mvfderiv, hfd,
      ContinuousLinearMap.comp_zero, zero_apply]
  let K : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ∑ i : Fin 3, (if i.val = 0 then (-1 : ℝ) else 1) •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).smulRight
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i)
  have hconst : ∀ z ∈ c.target, ∀ u v : Fin 3 → ℝ,
      minkowskiMetric3 (c.symm z)
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) c.symm z u)
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) c.symm z v) = K u v := by
    intro z hz u v
    rw [hmetric z (hctgt ▸ hz) u v]
    simp only [K, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  obtain ⟨coeff, hcoeff⟩ := minkowskiMetric3.parallel_oneForm_eq_sum_const_in_flatChart
    isLeviCivitaConnection_minkowskiMetric3 hc_src hc_tgt hr hctgt K hconst hb_diff hb_par
  have hb0 : b 0 (EuclideanSpace.basisFun (Fin 3) ℝ 0) = 1 := by
    change (EuclideanSpace.basisFun (Fin 3) ℝ 0).ofLp 0 = 1
    simp [EuclideanSpace.basisFun_apply]
  exact ⟨r, c, b, coeff, hr, h0c, hc0, hctgt, hb0, hmetric, hcoeff⟩

end PseudoRiemannian

end
