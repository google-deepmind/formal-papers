module

public import PaperLib.Analysis.Matrix.TridiagonalPosDef
public import PaperLib.Geometry.Riemannian.EllipsoidBridge
public import PaperLib.Geometry.Riemannian.EllipsoidGeometry

import PaperLib.Analysis.Spectral.FormPerturbation
import Mathlib.Analysis.InnerProductSpace.Completion
import TauCeti.Geometry.Manifold.Riemannian.Conformal
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal

/-!
# Perturbative Laplace–Beltrami Spectrum of Ellipsoids Near the Round Two-Sphere

Analytic perturbation formulas, scaling laws, positive-shift comparison corollaries, and
unconditional base-case and sharpness witnesses for the variational Laplace–Beltrami spectrum of
ellipsoids near the unit round sphere `S² ⊂ ℝ³`:

1. **First-order perturbation shifts and symmetric tridiagonal blocks**: `biaxialShift`,
   `triaxialEvenDiag`, `triaxialEvenOffDiag`, `triaxialCosOddDiag`, `triaxialSinOddDiag`,
   `triaxialOddOffDiag`, the four symmetric tridiagonal block matrices `triaxialCosEvenMatrix`,
   `triaxialSinEvenMatrix`, `triaxialCosOddMatrix`, `triaxialSinOddMatrix`, and their combined
   eigenvalue multiset `triaxialEigenvalues`.
2. **Metric-rescaling laws under standard Lean axioms**:
   `laplaceEigenvalue_withMetric_rescale_const` (`λ_k(c g) = c⁻¹ λ_k(g)` for any compact smooth
   Hausdorff boundaryless manifold `M` and `c > 0`) and `laplaceEigenvalue_ellipsoid_self_eq`
   (`λ_k(E_{c,c,c}) = c⁻¹ ^ 2 * λ_k(S²)`).
3. **Analytic perturbation theorems**:
   `ek_biaxial_ellipsoid_perturbation` and `ek_triaxial_ellipsoid_perturbation`
   (Eswarathasan–Kolokolnikov 2021, DOI `10.1093/imamat/hxab045`, Theorems 2 and 4).
4. **Positive-shift spectral comparison**:
   `laplaceEigenvalue_ge_sphere_of_biaxialShift_pos`,
   `laplaceEigenvalue_ge_sphere_of_biaxialShift_symm_pos`, and
   `laplaceEigenvalue_ge_sphere_of_triaxial_posDef`.
5. **Unconditional base cases, ground producers, and sharpness witnesses**:
   `laplaceEigenvalue_ellipsoid_self_one`,
   `laplaceEigenvalue_ellipsoid_self_sub_multiplicity_witness`, and `unitPerturbation_producers_eq`.

## Main declarations

* `TauCeti.Manifold.biaxialShift`, `TauCeti.Manifold.triaxialCosEvenMatrix`,
  `TauCeti.Manifold.triaxialSinEvenMatrix`, `TauCeti.Manifold.triaxialCosOddMatrix`,
  `TauCeti.Manifold.triaxialSinOddMatrix`, `TauCeti.Manifold.triaxialEigenvalues`.
* `TauCeti.Manifold.laplaceEigenvalue_withMetric_rescale_const`,
  `TauCeti.Manifold.laplaceEigenvalue_ellipsoid_self_eq`.
* `TauCeti.Manifold.ek_biaxial_ellipsoid_perturbation`,
  `TauCeti.Manifold.ek_triaxial_ellipsoid_perturbation`.
* `TauCeti.Manifold.laplaceEigenvalue_ge_sphere_of_biaxialShift_pos`,
  `TauCeti.Manifold.laplaceEigenvalue_ge_sphere_of_biaxialShift_symm_pos`,
  `TauCeti.Manifold.laplaceEigenvalue_ge_sphere_of_triaxial_posDef`.
* `TauCeti.Manifold.laplaceEigenvalue_ellipsoid_self_one`,
  `TauCeti.Manifold.laplaceEigenvalue_ellipsoid_self_sub_multiplicity_witness`.

## References

* Anandateertha Mangasuli, Aditya Tiwari, *On the eigenvalues of the Laplacian on ellipsoids
  obtained as perturbation of unit sphere*, arXiv:2201.07015 (2022) (source licensed under CC0
  1.0).
-/

@[expose] public section

noncomputable section

open Bundle LinearMap Manifold MeasureTheory Metric Module Set
open PaperLib.Geometry.Riemannian
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti
  TauCeti.WithMetric

namespace TauCeti.Manifold

/-! ### 1. First-Order Perturbation Shifts and Tridiagonal Blocks -/

section PerturbationFormulas

/-- First-order eigenvalue perturbation coefficient `λ₁(l, m)` for the biaxial ellipsoid
`E_{1 + α ε, 1 + α ε, 1 + β ε}`. -/
def biaxialShift (α β : ℝ) (l : ℕ) (m : ℤ) : ℝ :=
  -2 * α * (l : ℝ) * ((l : ℝ) + 1) +
    (α - β) *
      (2 * (l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) + 3) * (2 * (l : ℝ) - 1))) *
      (2 * (l : ℝ) ^ 2 - 2 * (m : ℝ) ^ 2 + 2 * (l : ℝ) - 1)

/-- Definitional expansion of `biaxialShift`. -/
theorem biaxialShift_def (α β : ℝ) (l : ℕ) (m : ℤ) :
    biaxialShift α β l m =
      -2 * α * (l : ℝ) * ((l : ℝ) + 1) +
        (α - β) *
          (2 * (l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) + 3) * (2 * (l : ℝ) - 1))) *
          (2 * (l : ℝ) ^ 2 - 2 * (m : ℝ) ^ 2 + 2 * (l : ℝ) - 1) :=
  (rfl)

/-- Vanishing of `biaxialShift` at degree `l = 0`. -/
@[scoped simp]
theorem biaxialShift_zero (α β : ℝ) (m : ℤ) : biaxialShift α β 0 m = 0 := by
  simp [biaxialShift_def]

/-- Isotropic specialization `biaxialShift α α l m = -2 α l (l + 1)`. -/
@[scoped simp]
theorem biaxialShift_self (α : ℝ) (l : ℕ) (m : ℤ) :
    biaxialShift α α l m = -2 * α * (l : ℝ) * ((l : ℝ) + 1) := by
  simp [biaxialShift_def]

/-- Even-block diagonal coefficient `a_p` for the triaxial perturbation matrices `M_{cos,e}` and
`M_{sin,e}`. -/
def triaxialEvenDiag (α β γ : ℝ) (l p : ℕ) : ℝ :=
  -(2 * γ * (l : ℝ) * ((l : ℝ) + 1) +
    (α + β - 2 * γ) *
      (2 * (l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) - 1) * (2 * (l : ℝ) + 3))) *
      ((l : ℝ) ^ 2 + 4 * (p : ℝ) ^ 2 + (l : ℝ) - 1))

/-- Definitional expansion of `triaxialEvenDiag`. -/
theorem triaxialEvenDiag_def (α β γ : ℝ) (l p : ℕ) :
    triaxialEvenDiag α β γ l p =
      -(2 * γ * (l : ℝ) * ((l : ℝ) + 1) +
        (α + β - 2 * γ) *
          (2 * (l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) - 1) * (2 * (l : ℝ) + 3))) *
          ((l : ℝ) ^ 2 + 4 * (p : ℝ) ^ 2 + (l : ℝ) - 1)) :=
  (rfl)

/-- Even-block off-diagonal coefficient `b_p` for `M_{cos,e}` and `M_{sin,e}`. -/
def triaxialEvenOffDiag (α β : ℝ) (l p : ℕ) : ℝ :=
  if p = 0 then
    -(Real.sqrt 2 * (β - α) *
      ((l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) + 3) * (2 * (l : ℝ) - 1))) *
      Real.sqrt (((l : ℝ) - 1) * (l : ℝ) * ((l : ℝ) + 1) * ((l : ℝ) + 2)))
  else
    -((β - α) *
      ((l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) + 3) * (2 * (l : ℝ) - 1))) *
      Real.sqrt (((l : ℝ) - 2 * (p : ℝ) - 1) * ((l : ℝ) - 2 * (p : ℝ)) *
        ((l : ℝ) + 2 * (p : ℝ) + 1) * ((l : ℝ) + 2 * (p : ℝ) + 2)))

/-- Definitional expansion of `triaxialEvenOffDiag`. -/
theorem triaxialEvenOffDiag_def (α β : ℝ) (l p : ℕ) :
    triaxialEvenOffDiag α β l p =
      if p = 0 then
        -(Real.sqrt 2 * (β - α) *
          ((l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) + 3) * (2 * (l : ℝ) - 1))) *
          Real.sqrt (((l : ℝ) - 1) * (l : ℝ) * ((l : ℝ) + 1) * ((l : ℝ) + 2)))
      else
        -((β - α) *
          ((l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) + 3) * (2 * (l : ℝ) - 1))) *
          Real.sqrt (((l : ℝ) - 2 * (p : ℝ) - 1) * ((l : ℝ) - 2 * (p : ℝ)) *
            ((l : ℝ) + 2 * (p : ℝ) + 1) * ((l : ℝ) + 2 * (p : ℝ) + 2))) :=
  (rfl)

/-- Odd-block cosine diagonal coefficient `ϕ_p` for `M_{cos,o}` and (`p ≥ 1`) `M_{sin,o}`. -/
def triaxialCosOddDiag (α β γ : ℝ) (l p : ℕ) : ℝ :=
  if p = 0 then
    -((3 * α / 2 + β / 2 - 2 * γ) *
        (2 * (l : ℝ) ^ 2 * ((l : ℝ) + 1) ^ 2 / ((2 * (l : ℝ) - 1) * (2 * (l : ℝ) + 3))) +
      2 * (l : ℝ) * ((l : ℝ) + 1) * γ)
  else
    -((α + β) *
        (2 * (l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) + 3) * (2 * (l : ℝ) - 1))) *
        ((l : ℝ) ^ 2 + 4 * (p : ℝ) ^ 2 + 4 * (p : ℝ) + (l : ℝ)) +
      2 * γ *
        ((l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) - 1) * (2 * (l : ℝ) + 3))) *
        (2 * (l : ℝ) ^ 2 - 8 * (p : ℝ) ^ 2 - 8 * (p : ℝ) + 2 * (l : ℝ) - 3))

/-- Definitional expansion of `triaxialCosOddDiag`. -/
theorem triaxialCosOddDiag_def (α β γ : ℝ) (l p : ℕ) :
    triaxialCosOddDiag α β γ l p =
      if p = 0 then
        -((3 * α / 2 + β / 2 - 2 * γ) *
            (2 * (l : ℝ) ^ 2 * ((l : ℝ) + 1) ^ 2 / ((2 * (l : ℝ) - 1) * (2 * (l : ℝ) + 3))) +
          2 * (l : ℝ) * ((l : ℝ) + 1) * γ)
      else
        -((α + β) *
            (2 * (l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) + 3) * (2 * (l : ℝ) - 1))) *
            ((l : ℝ) ^ 2 + 4 * (p : ℝ) ^ 2 + 4 * (p : ℝ) + (l : ℝ)) +
          2 * γ *
            ((l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) - 1) * (2 * (l : ℝ) + 3))) *
            (2 * (l : ℝ) ^ 2 - 8 * (p : ℝ) ^ 2 - 8 * (p : ℝ) + 2 * (l : ℝ) - 3)) :=
  (rfl)

/-- Odd-block sine diagonal coefficient for `M_{sin,o}` (`\tilde{ϕ}_0` at `p = 0`, `ϕ_p` for
`p ≥ 1`). -/
def triaxialSinOddDiag (α β γ : ℝ) (l p : ℕ) : ℝ :=
  if p = 0 then triaxialCosOddDiag β α γ l 0 else triaxialCosOddDiag α β γ l p

/-- Definitional expansion of `triaxialSinOddDiag`. -/
theorem triaxialSinOddDiag_def (α β γ : ℝ) (l p : ℕ) :
    triaxialSinOddDiag α β γ l p =
      if p = 0 then triaxialCosOddDiag β α γ l 0 else triaxialCosOddDiag α β γ l p :=
  (rfl)

/-- Odd-block off-diagonal coefficient `ψ_p` for `M_{cos,o}` and `M_{sin,o}`. -/
def triaxialOddOffDiag (α β : ℝ) (l p : ℕ) : ℝ :=
  -((β - α) *
    ((l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) + 3) * (2 * (l : ℝ) - 1))) *
    Real.sqrt (((l : ℝ) - 2 * (p : ℝ) - 2) * ((l : ℝ) - 2 * (p : ℝ) - 1) *
      ((l : ℝ) + 2 * (p : ℝ) + 2) * ((l : ℝ) + 2 * (p : ℝ) + 3)))

/-- Definitional expansion of `triaxialOddOffDiag`. -/
theorem triaxialOddOffDiag_def (α β : ℝ) (l p : ℕ) :
    triaxialOddOffDiag α β l p =
      -((β - α) *
        ((l : ℝ) * ((l : ℝ) + 1) / ((2 * (l : ℝ) + 3) * (2 * (l : ℝ) - 1))) *
        Real.sqrt (((l : ℝ) - 2 * (p : ℝ) - 2) * ((l : ℝ) - 2 * (p : ℝ) - 1) *
          ((l : ℝ) + 2 * (p : ℝ) + 2) * ((l : ℝ) + 2 * (p : ℝ) + 3))) :=
  (rfl)

/-- Symmetric tridiagonal block `M_{cos,e}(l)` of size `(l / 2 + 1) × (l / 2 + 1)`. -/
def triaxialCosEvenMatrix (α β γ : ℝ) (l : ℕ) :
    Matrix (Fin (l / 2 + 1)) (Fin (l / 2 + 1)) ℝ :=
  Matrix.symTridiag (l / 2 + 1)
    (fun p ↦ triaxialEvenDiag α β γ l p.val)
    (fun p ↦ triaxialEvenOffDiag α β l p.val)

/-- Symmetric tridiagonal block `M_{sin,e}(l)` of size `(l / 2) × (l / 2)`. -/
def triaxialSinEvenMatrix (α β γ : ℝ) (l : ℕ) :
    Matrix (Fin (l / 2)) (Fin (l / 2)) ℝ :=
  Matrix.symTridiag (l / 2)
    (fun p ↦ triaxialEvenDiag α β γ l (p.val + 1))
    (fun p ↦ triaxialEvenOffDiag α β l (p.val + 1))

/-- Symmetric tridiagonal block `M_{cos,o}(l)` of size `((l + 1) / 2) × ((l + 1) / 2)`. -/
def triaxialCosOddMatrix (α β γ : ℝ) (l : ℕ) :
    Matrix (Fin ((l + 1) / 2)) (Fin ((l + 1) / 2)) ℝ :=
  Matrix.symTridiag ((l + 1) / 2)
    (fun p ↦ triaxialCosOddDiag α β γ l p.val)
    (fun p ↦ triaxialOddOffDiag α β l p.val)

/-- Symmetric tridiagonal block `M_{sin,o}(l)` of size `((l + 1) / 2) × ((l + 1) / 2)`. -/
def triaxialSinOddMatrix (α β γ : ℝ) (l : ℕ) :
    Matrix (Fin ((l + 1) / 2)) (Fin ((l + 1) / 2)) ℝ :=
  Matrix.symTridiag ((l + 1) / 2)
    (fun p ↦ triaxialSinOddDiag α β γ l p.val)
    (fun p ↦ triaxialOddOffDiag α β l p.val)

/-- Symmetry (`IsHermitian`) of `triaxialCosEvenMatrix`. -/
theorem isHermitian_triaxialCosEvenMatrix (α β γ : ℝ) (l : ℕ) :
    (triaxialCosEvenMatrix α β γ l).IsHermitian :=
  Matrix.isHermitian_symTridiag _ _ _

/-- Symmetry (`IsHermitian`) of `triaxialSinEvenMatrix`. -/
theorem isHermitian_triaxialSinEvenMatrix (α β γ : ℝ) (l : ℕ) :
    (triaxialSinEvenMatrix α β γ l).IsHermitian :=
  Matrix.isHermitian_symTridiag _ _ _

/-- Symmetry (`IsHermitian`) of `triaxialCosOddMatrix`. -/
theorem isHermitian_triaxialCosOddMatrix (α β γ : ℝ) (l : ℕ) :
    (triaxialCosOddMatrix α β γ l).IsHermitian :=
  Matrix.isHermitian_symTridiag _ _ _

/-- Symmetry (`IsHermitian`) of `triaxialSinOddMatrix`. -/
theorem isHermitian_triaxialSinOddMatrix (α β γ : ℝ) (l : ℕ) :
    (triaxialSinOddMatrix α β γ l).IsHermitian :=
  Matrix.isHermitian_symTridiag _ _ _

/-- The four triaxial tridiagonal block dimensions sum to `2 * l + 1`. -/
private theorem triaxialBlockSize_sum (l : ℕ) :
    (l / 2 + 1) + l / 2 + (l + 1) / 2 + (l + 1) / 2 = 2 * l + 1 := by
  omega

/-- Combined multiset of first-order perturbation eigenvalues from `M_{cos,e}`, `M_{sin,e}`,
`M_{cos,o}`, and `M_{sin,o}` at degree `l`. -/
def triaxialEigenvalues (α β γ : ℝ) (l : ℕ) : Multiset ℝ :=
  (Finset.univ : Finset (Fin (l / 2 + 1))).val.map
      (isHermitian_triaxialCosEvenMatrix α β γ l).eigenvalues +
    (Finset.univ : Finset (Fin (l / 2))).val.map
      (isHermitian_triaxialSinEvenMatrix α β γ l).eigenvalues +
    (Finset.univ : Finset (Fin ((l + 1) / 2))).val.map
      (isHermitian_triaxialCosOddMatrix α β γ l).eigenvalues +
    (Finset.univ : Finset (Fin ((l + 1) / 2))).val.map
      (isHermitian_triaxialSinOddMatrix α β γ l).eigenvalues

/-- Number of first-order perturbation eigenvalues in `triaxialEigenvalues α β γ l` is
`2 * l + 1`. -/
@[scoped simp]
theorem card_triaxialEigenvalues (α β γ : ℝ) (l : ℕ) :
    (triaxialEigenvalues α β γ l).card = 2 * l + 1 := by
  simp only [triaxialEigenvalues, Multiset.card_add, Multiset.card_map, Finset.card_val,
    Finset.card_univ, Fintype.card_fin]
  exact triaxialBlockSize_sum l

/-- Strict positivity of every first-order perturbation shift when the four tridiagonal blocks
at degree `l ≥ 1` are positive definite. -/
theorem triaxialEigenvalues_pos_of_posDef {α β γ : ℝ} {l : ℕ}
    (hce : (triaxialCosEvenMatrix α β γ l).PosDef)
    (hse : 2 ≤ l → (triaxialSinEvenMatrix α β γ l).PosDef)
    (hco : (triaxialCosOddMatrix α β γ l).PosDef)
    (hso : (triaxialSinOddMatrix α β γ l).PosDef) :
    ∀ μ ∈ triaxialEigenvalues α β γ l, 0 < μ := by
  intro μ hμ
  rw [triaxialEigenvalues, Multiset.mem_add, Multiset.mem_add, Multiset.mem_add] at hμ
  rcases hμ with ((h1 | h2) | h3) | h4
  · rw [Multiset.mem_map] at h1
    obtain ⟨k, _, rfl⟩ := h1
    exact hce.eigenvalues_pos k
  · rw [Multiset.mem_map] at h2
    obtain ⟨k, _, rfl⟩ := h2
    by_cases hl2 : 2 ≤ l
    · exact (hse hl2).eigenvalues_pos k
    · exfalso
      have hk := k.isLt
      omega
  · rw [Multiset.mem_map] at h3
    obtain ⟨k, _, rfl⟩ := h3
    exact hco.eigenvalues_pos k
  · rw [Multiset.mem_map] at h4
    obtain ⟨k, _, rfl⟩ := h4
    exact hso.eigenvalues_pos k

end PerturbationFormulas

/-! ### 2. Pure-Lean Metric Rescaling Laws for Variational Eigenvalues -/

section PureLeanRescaling

section WithMetricIsometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Smooth Riemannian isometry between `WithMetric g₁` and `WithMetric g₂` whenever two
metrics have identical pointwise inner products. -/
private def withMetricIsometryOfInnerEq
    (g₁ g₂ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hinner : ∀ (x : M) (v w : TangentSpace I x), g₁.inner x v w = g₂.inner x v w) :
    RiemannianIsometry I I (WithMetric g₁) (WithMetric g₂) where
  toDiffeomorph := WithMetric.diffeomorphWithMetric g₁ g₂ ∞
  inner_mfderiv' x v w := by
    let d := WithMetric.diffeomorphWithMetric g₁ g₂ ∞
    have hd_base : (d x).ofWithMetric = x.ofWithMetric := by
      simp [d]
    have hd_diff (z : TangentSpace I x) :
        mfderiv I I WithMetric.ofWithMetric (d x) (mfderiv I I d x z) =
          mfderiv I I WithMetric.ofWithMetric x z := by
      rw [WithMetric.mfderiv_ofWithMetric_apply, WithMetric.mfderiv_ofWithMetric_apply,
        WithMetric.mfderiv_diffeomorphWithMetric]
      rfl
    change inner ℝ (mfderiv I I d x v) (mfderiv I I d x w) = inner ℝ v w
    rw [WithMetric.inner_def, WithMetric.inner_def, hd_diff v, hd_diff w, hd_base]
    exact (hinner x.ofWithMetric _ _).symm

end WithMetricIsometry

section RescaleGeneral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private def smoothMapRescaleEquiv
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) :
    C^∞⟮I, WithMetric g; ℝ⟯ ≃ₗ[ℝ]
      C^∞⟮I, WithMetric (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc); ℝ⟯ :=
  let g_c := g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc
  let d := WithMetric.diffeomorphWithMetric g g_c ∞
  { toFun := fun u ↦ ⟨(u : WithMetric g → ℝ) ∘ d.symm, u.contMDiff.comp d.symm.contMDiff⟩
    invFun := fun v ↦ ⟨(v : WithMetric g_c → ℝ) ∘ d, v.contMDiff.comp d.contMDiff⟩
    left_inv := fun u ↦ DFunLike.ext _ _ fun x ↦ by simp
    right_inv := fun v ↦ DFunLike.ext _ _ fun y ↦ by simp
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

@[scoped simp]
private theorem smoothMapRescaleEquiv_apply
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (u : C^∞⟮I, WithMetric g; ℝ⟯)
    (y : WithMetric (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc)) :
    smoothMapRescaleEquiv g hc u y = u (WithMetric.toWithMetric g y.ofWithMetric) := by
  change u ((WithMetric.diffeomorphWithMetric g
    (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc) ∞).symm y) = _
  simp

@[scoped simp]
private theorem smoothMapRescaleEquiv_symm_apply
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c)
    (v : C^∞⟮I, WithMetric (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc); ℝ⟯)
    (x : WithMetric g) :
    (smoothMapRescaleEquiv g hc).symm v x =
      v (WithMetric.toWithMetric (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc)
        x.ofWithMetric) := by
  change v ((WithMetric.diffeomorphWithMetric g
    (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc) ∞) x) = _
  simp

variable [FiniteDimensional ℝ E] [CompactSpace M]

private theorem closed_forms_comp_rescale_const
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) :
    let g_c := g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc
    let e := smoothMapRescaleEquiv g hc
    let α : ℝ := c ^ ((Module.finrank ℝ E : ℝ) / 2)
    (closedMassBilinForm I (WithMetric g_c)).comp e.toLinearMap e.toLinearMap =
        α • closedMassBilinForm I (WithMetric g) ∧
      (closedDirichletBilinForm I (WithMetric g_c)).comp e.toLinearMap e.toLinearMap =
        (α * c⁻¹) • closedDirichletBilinForm I (WithMetric g) := by
  intro g_c e α
  constructor
  · ext u v
    simp only [BilinForm.comp_apply, LinearEquiv.coe_toLinearMap, closedMassBilinForm_apply,
      LinearMap.smul_apply, smul_eq_mul]
    have heu : ∀ z : WithMetric g_c,
        (e u : WithMetric g_c → ℝ) z = u (WithMetric.toWithMetric g z.ofWithMetric) :=
      fun z ↦ smoothMapRescaleEquiv_apply g hc u z
    have hev : ∀ z : WithMetric g_c,
        (e v : WithMetric g_c → ℝ) z = v (WithMetric.toWithMetric g z.ofWithMetric) :=
      fun z ↦ smoothMapRescaleEquiv_apply g hc v z
    rw [integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by rw [heu z, hev z])]
    have hvol := WithMetric.integral_riemannianVolume_rescale (g := g) (hf := contMDiff_const)
      (hf_pos := fun _ ↦ hc) (fun y : M ↦
        u (WithMetric.toWithMetric g y) * v (WithMetric.toWithMetric g y))
    simp only [smul_eq_mul, WithMetric.toWithMetric_ofWithMetric, integral_const_mul] at hvol
    exact hvol
  · ext u v
    simp only [BilinForm.comp_apply, LinearEquiv.coe_toLinearMap, closedDirichletBilinForm_apply,
      LinearMap.smul_apply, smul_eq_mul]
    let u₀ : M → ℝ := fun y ↦ u (WithMetric.toWithMetric g y)
    let v₀ : M → ℝ := fun y ↦ v (WithMetric.toWithMetric g y)
    have hu : (u : WithMetric g → ℝ) = u₀ ∘ WithMetric.ofWithMetric :=
      funext fun z ↦ by simp [u₀]
    have hv : (v : WithMetric g → ℝ) = v₀ ∘ WithMetric.ofWithMetric :=
      funext fun z ↦ by simp [v₀]
    have heu : (e u : WithMetric g_c → ℝ) = u₀ ∘ WithMetric.ofWithMetric :=
      funext fun z ↦ smoothMapRescaleEquiv_apply g hc u z
    have hev : (e v : WithMetric g_c → ℝ) = v₀ ∘ WithMetric.ofWithMetric :=
      funext fun z ↦ smoothMapRescaleEquiv_apply g hc v z
    have hpt : ∀ z : WithMetric g_c,
        ⟪mgradient I (e u : WithMetric g_c → ℝ) z,
            mgradient I (e v : WithMetric g_c → ℝ) z⟫_ℝ =
          c⁻¹ * ⟪mgradient I (u : WithMetric g → ℝ) (WithMetric.toWithMetric g z.ofWithMetric),
            mgradient I (v : WithMetric g → ℝ) (WithMetric.toWithMetric g z.ofWithMetric)⟫_ℝ :=
      fun z ↦ by
        have h := WithMetric.inner_mgradient_rescale (g := g) (hf := contMDiff_const)
          (hf_pos := fun _ ↦ hc) u₀ v₀ z.ofWithMetric
        rw [heu, hev, hu, hv]
        simpa only [WithMetric.toWithMetric_ofWithMetric] using h
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul]
    have hvol := WithMetric.integral_riemannianVolume_rescale (g := g) (hf := contMDiff_const)
      (hf_pos := fun _ ↦ hc) (fun y : M ↦
        ⟪mgradient I (u : WithMetric g → ℝ) (WithMetric.toWithMetric g y),
          mgradient I (v : WithMetric g → ℝ) (WithMetric.toWithMetric g y)⟫_ℝ)
    simp only [smul_eq_mul, integral_const_mul] at hvol
    rw [hvol]
    dsimp only [α]
    ring

private def sobolevH1RescaleEquiv
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) :
    SobolevH1 I (WithMetric g) ≃L[ℝ]
      SobolevH1 I (WithMetric (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc)) := by
  let g_c := g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc
  obtain ⟨hmass, hdir⟩ := closed_forms_comp_rescale_const g hc
  let e := smoothMapRescaleEquiv g hc
  let α : ℝ := c ^ ((Module.finrank ℝ E : ℝ) / 2)
  have hα : 0 < α := Real.rpow_pos_of_pos hc _
  have hαc : 0 < α * c⁻¹ := mul_pos hα (inv_pos.mpr hc)
  have hmass_apply : ∀ u v : C^∞⟮I, WithMetric g; ℝ⟯,
      closedMassBilinForm I (WithMetric g_c) (e u) (e v) =
        α * closedMassBilinForm I (WithMetric g) u v := fun u v ↦
    LinearMap.congr_fun₂ hmass u v
  have hdir_apply : ∀ u v : C^∞⟮I, WithMetric g; ℝ⟯,
      closedDirichletBilinForm I (WithMetric g_c) (e u) (e v) =
        (α * c⁻¹) * closedDirichletBilinForm I (WithMetric g) u v := fun u v ↦
    LinearMap.congr_fun₂ hdir u v
  let C₁ : ℝ := Real.sqrt (max α (α * c⁻¹))
  let C₂ : ℝ := Real.sqrt (max α⁻¹ (c * α⁻¹))
  have hC₁ : 0 ≤ C₁ := Real.sqrt_nonneg _
  have hC₂ : 0 ≤ C₂ := Real.sqrt_nonneg _
  let preF : PreSobolevH1 I (WithMetric g) →L[ℝ] SobolevH1 I (WithMetric g_c) :=
    LinearMap.mkContinuous
      (SobolevH1.ofSmooth ∘ₗ e.toLinearMap ∘ₗ PreSobolevH1.ofPreSobolevH1.toLinearMap) C₁
      fun u ↦ by
        obtain ⟨u, rfl⟩ := PreSobolevH1.toPreSobolevH1.surjective u
        rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC₁ (norm_nonneg _)), mul_pow,
          ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          Real.sq_sqrt (le_max_of_le_left hα.le)]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          PreSobolevH1.ofPreSobolevH1_toPreSobolevH1, SobolevH1.inner_ofSmooth,
          PreSobolevH1.inner_toPreSobolevH1]
        have hm := hmass_apply u u
        have hd := hdir_apply u u
        simp only [closedMassBilinForm_apply, closedDirichletBilinForm_apply] at hm hd
        rw [hm, hd]
        have hm_nn : 0 ≤ ∫ x, u x * u x ∂riemannianVolume I (WithMetric g) :=
          integral_nonneg fun x ↦ mul_self_nonneg (u x)
        have hd_nn : 0 ≤ ∫ x, ⟪mgradient I (u : WithMetric g → ℝ) x,
            mgradient I (u : WithMetric g → ℝ) x⟫_ℝ ∂riemannianVolume I (WithMetric g) :=
          integral_nonneg fun _ ↦ real_inner_self_nonneg
        nlinarith [le_max_left α (α * c⁻¹), le_max_right α (α * c⁻¹)]
  let preG : PreSobolevH1 I (WithMetric g_c) →L[ℝ] SobolevH1 I (WithMetric g) :=
    LinearMap.mkContinuous
      (SobolevH1.ofSmooth ∘ₗ e.symm.toLinearMap ∘ₗ PreSobolevH1.ofPreSobolevH1.toLinearMap) C₂
      fun v ↦ by
        obtain ⟨v, rfl⟩ := PreSobolevH1.toPreSobolevH1.surjective v
        rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC₂ (norm_nonneg _)), mul_pow,
          ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          Real.sq_sqrt (le_max_of_le_left (inv_nonneg.mpr hα.le))]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          PreSobolevH1.ofPreSobolevH1_toPreSobolevH1, SobolevH1.inner_ofSmooth,
          PreSobolevH1.inner_toPreSobolevH1]
        have hm := hmass_apply (e.symm v) (e.symm v)
        have hd := hdir_apply (e.symm v) (e.symm v)
        rw [e.apply_symm_apply] at hm hd
        simp only [closedMassBilinForm_apply, closedDirichletBilinForm_apply] at hm hd
        have hm_symm : ∫ x, (e.symm v) x * (e.symm v) x ∂riemannianVolume I (WithMetric g) =
            α⁻¹ * ∫ x, v x * v x ∂riemannianVolume I (WithMetric g_c) := by
          rw [hm, ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
        have hd_symm :
            ∫ x, ⟪mgradient I (e.symm v : WithMetric g → ℝ) x,
                mgradient I (e.symm v : WithMetric g → ℝ) x⟫_ℝ
              ∂riemannianVolume I (WithMetric g) =
            (c * α⁻¹) *
              ∫ x, ⟪mgradient I (v : WithMetric g_c → ℝ) x,
                  mgradient I (v : WithMetric g_c → ℝ) x⟫_ℝ
                ∂riemannianVolume I (WithMetric g_c) := by
          rw [hd]
          have hmul : c * α⁻¹ * (α * c⁻¹) = 1 := by field_simp [hc.ne', hα.ne']
          rw [← mul_assoc, hmul, one_mul]
        rw [hm_symm, hd_symm]
        have hm_nn : 0 ≤ ∫ x, v x * v x ∂riemannianVolume I (WithMetric g_c) :=
          integral_nonneg fun x ↦ mul_self_nonneg (v x)
        have hd_nn : 0 ≤ ∫ x, ⟪mgradient I (v : WithMetric g_c → ℝ) x,
            mgradient I (v : WithMetric g_c → ℝ) x⟫_ℝ ∂riemannianVolume I (WithMetric g_c) :=
          integral_nonneg fun _ ↦ real_inner_self_nonneg
        nlinarith [le_max_left α⁻¹ (c * α⁻¹), le_max_right α⁻¹ (c * α⁻¹)]
  let F : SobolevH1 I (WithMetric g) →L[ℝ] SobolevH1 I (WithMetric g_c) := preF.fromCompletion
  let G : SobolevH1 I (WithMetric g_c) →L[ℝ] SobolevH1 I (WithMetric g) := preG.fromCompletion
  have hF_smooth : ∀ u : C^∞⟮I, WithMetric g; ℝ⟯,
      F (SobolevH1.ofSmooth u) = SobolevH1.ofSmooth (e u) := fun u ↦ by
    rw [SobolevH1.ofSmooth_apply]
    exact (ContinuousLinearMap.fromCompletion_apply_coe preF
      (PreSobolevH1.toPreSobolevH1 u)).trans (by simp [preF])
  have hG_smooth : ∀ v : C^∞⟮I, WithMetric g_c; ℝ⟯,
      G (SobolevH1.ofSmooth v) = SobolevH1.ofSmooth (e.symm v) := fun v ↦ by
    rw [SobolevH1.ofSmooth_apply]
    exact (ContinuousLinearMap.fromCompletion_apply_coe preG
      (PreSobolevH1.toPreSobolevH1 v)).trans (by simp [preG])
  exact
    { toFun := F
      invFun := G
      left_inv := fun w ↦ by
        refine SobolevH1.induction_on w (isClosed_eq (by fun_prop) continuous_id) fun u ↦ ?_
        rw [hF_smooth, hG_smooth, e.symm_apply_apply]
      right_inv := fun w ↦ by
        refine SobolevH1.induction_on w (isClosed_eq (by fun_prop) continuous_id) fun v ↦ ?_
        rw [hG_smooth, hF_smooth, e.apply_symm_apply]
      map_add' := F.map_add
      map_smul' := F.map_smul
      continuous_toFun := F.continuous
      continuous_invFun := G.continuous }

private theorem sobolevH1RescaleEquiv_ofSmooth
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (u : C^∞⟮I, WithMetric g; ℝ⟯) :
    sobolevH1RescaleEquiv g hc (SobolevH1.ofSmooth u) =
      SobolevH1.ofSmooth (smoothMapRescaleEquiv g hc u) := by
  dsimp only [sobolevH1RescaleEquiv]
  rw [SobolevH1.ofSmooth_apply]
  exact (ContinuousLinearMap.fromCompletion_apply_coe _ _).trans (by simp)

variable [I.Boundaryless] [T2Space M]

/-- **Constant metric rescaling law for variational Laplace–Beltrami eigenvalues**:
for any compact smooth boundaryless Hausdorff manifold `M` with smooth metric `g` and `c > 0`,
`λ_k(c g) = c⁻¹ * λ_k(g)` for every `k : ℕ`. -/
theorem laplaceEigenvalue_withMetric_rescale_const
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (k : ℕ) :
    laplaceEigenvalue I (WithMetric (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc)) k =
      c⁻¹ * laplaceEigenvalue I (WithMetric g) k := by
  let g_c := g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc
  let E_iso := sobolevH1RescaleEquiv g hc
  let α : ℝ := c ^ ((Module.finrank ℝ E : ℝ) / 2)
  have hα : 0 < α := Real.rpow_pos_of_pos hc _
  obtain ⟨hmass_sm, hdir_sm⟩ := closed_forms_comp_rescale_const g hc
  have hmass_pt : ∀ w v : SobolevH1 I (WithMetric g),
      SobolevH1.massForm (E_iso w) (E_iso v) = α * SobolevH1.massForm w v := fun w v ↦ by
    refine SobolevH1.induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
    refine SobolevH1.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun z ↦ ?_
    rw [sobolevH1RescaleEquiv_ofSmooth, sobolevH1RescaleEquiv_ofSmooth,
      SobolevH1.massForm_ofSmooth, SobolevH1.massForm_ofSmooth]
    have h := LinearMap.congr_fun₂ hmass_sm u z
    simpa only [BilinForm.comp_apply, LinearEquiv.coe_toLinearMap,
      closedMassBilinForm_apply, LinearMap.smul_apply, smul_eq_mul, α] using h
  have hdir_pt : ∀ w v : SobolevH1 I (WithMetric g),
      SobolevH1.dirichletForm (E_iso w) (E_iso v) = (α * c⁻¹) * SobolevH1.dirichletForm w v :=
    fun w v ↦ by
      refine SobolevH1.induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
      refine SobolevH1.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun z ↦ ?_
      rw [sobolevH1RescaleEquiv_ofSmooth, sobolevH1RescaleEquiv_ofSmooth,
        SobolevH1.dirichletForm_ofSmooth, SobolevH1.dirichletForm_ofSmooth]
      have h := LinearMap.congr_fun₂ hdir_sm u z
      simpa only [BilinForm.comp_apply, LinearEquiv.coe_toLinearMap,
        closedDirichletBilinForm_apply, LinearMap.smul_apply, smul_eq_mul, α] using h
  have hmass :
      (SobolevH1.massForm (I := I) (M := WithMetric g_c)).toBilinForm.comp
          E_iso.toLinearEquiv.toLinearMap E_iso.toLinearEquiv.toLinearMap =
        α • (SobolevH1.massForm (I := I) (M := WithMetric g)).toBilinForm := by
    ext w v
    exact hmass_pt w v
  have hdir :
      (SobolevH1.dirichletForm (I := I) (M := WithMetric g_c)).toBilinForm.comp
          E_iso.toLinearEquiv.toLinearMap E_iso.toLinearEquiv.toLinearMap =
        (α * c⁻¹) • (SobolevH1.dirichletForm (I := I) (M := WithMetric g)).toBilinForm := by
    ext w v
    exact hdir_pt w v
  have htop : (⊤ : Submodule ℝ (SobolevH1 I (WithMetric g))).map E_iso.toLinearEquiv.toLinearMap =
      ⊤ := by
    rw [Submodule.map_top, LinearMap.range_eq_top]
    exact E_iso.surjective
  rw [laplaceEigenvalue_def, laplaceEigenvalue_def, ← htop,
    ← BilinForm.courantFischer_comp_linearEquiv _ _ E_iso.toLinearEquiv, hdir, hmass]
  by_cases hne :
      ((SobolevH1.dirichletForm (I := I) (M := WithMetric g)).toBilinForm.courantFischerSet
        (SobolevH1.massForm (I := I) (M := WithMetric g)).toBilinForm ⊤ k).Nonempty
  · let _ : T2Space (WithMetric g) := (WithMetric.homeomorph g).symm.t2Space
    rw [BilinForm.courantFischer_smul_both (mul_pos hα (inv_pos.mpr hc)) hα
      SobolevH1.dirichletForm_isNonnegOn SobolevH1.isPosDefOn_massForm hne,
      mul_div_cancel_left₀ _ hα.ne']
  · have hne' :
        LinearMap.BilinForm.courantFischerSet
          ((α * c⁻¹) • (SobolevH1.dirichletForm (I := I) (M := WithMetric g)).toBilinForm)
          (α • (SobolevH1.massForm (I := I) (M := WithMetric g)).toBilinForm) ⊤ k = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro _ ⟨W, hW, rfl⟩
      exact hne ⟨_, W, hW, rfl⟩
    have hset :
        ((SobolevH1.dirichletForm (I := I) (M := WithMetric g)).toBilinForm.courantFischerSet
          (SobolevH1.massForm (I := I) (M := WithMetric g)).toBilinForm ⊤ k) = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hne
    rw [BilinForm.courantFischer_def, BilinForm.courantFischer_def, hne', hset, Real.sInf_empty,
      mul_zero]

end RescaleGeneral

section EllipsoidScaling

private theorem ellipsoidMetric_inner_eq {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (u : UnitSphereTwo) (v w : TangentSpace (𝓡 2) u) :
    (ellipsoidMetric hA hB hC).inner u v w =
      inner ℝ (mvfderiv (𝓡 2) (ellipsoidImmersion A B C) u v)
        (mvfderiv (𝓡 2) (ellipsoidImmersion A B C) u w) := by
  let g := ellipsoidMetric hA hB hC
  let p : Ellipsoid hA hB hC := WithMetric.toWithMetric g u
  let v' : TangentSpace (𝓡 2) p := mfderiv (𝓡 2) (𝓡 2) (WithMetric.toWithMetric g) u v
  let w' : TangentSpace (𝓡 2) p := mfderiv (𝓡 2) (𝓡 2) (WithMetric.toWithMetric g) u w
  have hv : mfderiv (𝓡 2) (𝓡 2) WithMetric.ofWithMetric p v' = v :=
    WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric u v
  have hw : mfderiv (𝓡 2) (𝓡 2) WithMetric.ofWithMetric p w' = w :=
    WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric u w
  have h1 : inner ℝ v' w' = g.inner u v w := by
    rw [WithMetric.inner_def, hv, hw]
  have hiso := ((isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)).mp
    (isIsometricImmersion_ellipsoidCoe hA hB hC)).2 p v' w'
  rw [inner_mfderiv_eq_inner_mvfderiv, ellipsoidCoe_def,
    WithMetric.mvfderiv_comp_ofWithMetric_apply,
    WithMetric.mvfderiv_comp_ofWithMetric_apply, hv, hw] at hiso
  exact h1.symm.trans hiso.symm

/-- **Homothetic scaling law for round ellipsoids**: for every `c > 0` and `k : ℕ`,
`λ_k(E_{c, c, c}) = c⁻¹ ^ 2 * λ_k(S²)`. -/
theorem laplaceEigenvalue_ellipsoid_self_eq {c : ℝ} (hc : 0 < c) (k : ℕ) :
    laplaceEigenvalue (𝓡 2) (Ellipsoid hc hc hc) k =
      c⁻¹ ^ 2 * laplaceEigenvalue (𝓡 2) UnitSphereTwo k := by
  let g₁ := ellipsoidMetric one_pos one_pos one_pos
  let g_c := g₁.rescale (fun _ ↦ c ^ 2) contMDiff_const (fun _ ↦ sq_pos_of_pos hc)
  have hinner : ∀ (u : UnitSphereTwo) (v w : TangentSpace (𝓡 2) u),
      (ellipsoidMetric hc hc hc).inner u v w = g_c.inner u v w := fun u v w ↦ by
    dsimp only [g_c, g₁]
    rw [ContMDiffRiemannianMetric.rescale_inner,
      ellipsoidMetric_inner_eq hc hc hc, ellipsoidMetric_inner_eq one_pos one_pos one_pos,
      mvfderiv_ellipsoidImmersion, mvfderiv_ellipsoidImmersion, ellipsoidScale_one,
      ContinuousLinearMap.id_comp]
    have hsmul : ∀ z : EllipsoidAmbient, ellipsoidScale c c c z = c • z := fun z ↦ by
      ext i
      fin_cases i
      · simp [ellipsoidScale_apply]
      · simp [ellipsoidScale_apply]
      · simp [ellipsoidScale_apply]
    simp_rw [ContinuousLinearMap.comp_apply, hsmul, real_inner_smul_left, real_inner_smul_right]
    ring
  let Φ : RiemannianIsometry (𝓡 2) (𝓡 2) (Ellipsoid hc hc hc) (WithMetric g_c) :=
    withMetricIsometryOfInnerEq (ellipsoidMetric hc hc hc) g_c hinner
  let _ : CompactSpace UnitSphereTwo :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EllipsoidAmbient) 1)
  rw [laplaceEigenvalue_eq_of_isometry Φ k, laplaceEigenvalue_withMetric_rescale_const g₁
    (sq_pos_of_pos hc) k, ← laplaceEigenvalue_ellipsoid_one_one_one k, inv_pow]

end EllipsoidScaling

end PureLeanRescaling

/-! ### 3. Analytic Perturbation Theorems and Corollaries -/

section PerturbationTheoremsAndCorollaries

/-- **Biaxial ellipsoid analytic eigenvalue perturbation** (Eswarathasan–Kolokolnikov 2021,
*IMA J. Appl. Math.*, DOI `10.1093/imamat/hxab045`, Theorem 2):
For `L : ℕ` and real perturbation rates `α, β`, there exist `ε₀ > 0` and `C > 0` such that for
every `0 < ε < ε₀`, `1 + α ε > 0`, `1 + β ε > 0`, the variational Laplace–Beltrami eigenvalues of
`E_{1 + α ε, 1 + α ε, 1 + β ε}` up to block `L` match `l (l + 1) + biaxialShift α β l m * ε`
up to `C ε²`, and when `α ≠ β` the eigenvalues below `L (L + 1) + C ε + C ε²` split by `|m|`
into multiplicity `1` (`m = 0`) and multiplicity `2` (`m ≠ 0`, `±m`). -/
theorem ek_biaxial_ellipsoid_perturbation (L : ℕ) (α β : ℝ) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (0 < 1 + α * ε ∧ 0 < 1 + β * ε) ∧
      ∀ (hA : 0 < 1 + α * ε) (hB : 0 < 1 + β * ε),
        ∃ σ : (l : ℕ) → Equiv.Perm (Fin (2 * l + 1)),
          (∀ l ≤ L, ∀ j : Fin (2 * l + 1),
            let m : ℤ := ((σ l j : ℕ) : ℤ) - (l : ℤ)
            |laplaceEigenvalue (𝓡 2) (Ellipsoid hA hA hB) (l ^ 2 + j.val) -
              ((l : ℝ) * ((l : ℝ) + 1) + biaxialShift α β l m * ε)| ≤ C * ε ^ 2) ∧
          (α ≠ β →
            (∀ i : ℕ, (L + 1) ^ 2 ≤ i →
              (L : ℝ) * ((L : ℝ) + 1) + C * ε + C * ε ^ 2 <
                laplaceEigenvalue (𝓡 2) (Ellipsoid hA hA hB) i) ∧
            (∀ l ≤ L, ∀ j : Fin (2 * l + 1),
              laplaceEigenvalue (𝓡 2) (Ellipsoid hA hA hB) (l ^ 2 + j.val) ≤
                (L : ℝ) * ((L : ℝ) + 1) + C * ε + C * ε ^ 2) ∧
            (∀ l₁ ≤ L, ∀ l₂ ≤ L, ∀ (j₁ : Fin (2 * l₁ + 1)) (j₂ : Fin (2 * l₂ + 1)),
              let m₁ : ℤ := ((σ l₁ j₁ : ℕ) : ℤ) - (l₁ : ℤ)
              let m₂ : ℤ := ((σ l₂ j₂ : ℕ) : ℤ) - (l₂ : ℤ)
              laplaceEigenvalue (𝓡 2) (Ellipsoid hA hA hB) (l₁ ^ 2 + j₁.val) =
                laplaceEigenvalue (𝓡 2) (Ellipsoid hA hA hB) (l₂ ^ 2 + j₂.val) ↔
                  l₁ = l₂ ∧ |m₁| = |m₂|)) := by
  obtain ⟨ε₀, hε₀, C, hC, hmain⟩ := ek_biaxial_ellipsoid_perturbation_bridge L α β
  refine ⟨ε₀, hε₀, C, hC, fun ε hε hlt ↦ ?_⟩
  obtain ⟨haxes, hbody⟩ := hmain ε hε hlt
  refine ⟨haxes, fun hA hB ↦ ?_⟩
  obtain ⟨σ, hblk, hsplit⟩ := hbody hA hB
  refine ⟨σ, fun l hl j ↦ ?_, hsplit⟩
  have hshift_eq (m : ℤ) :
      quadModeShift (biaxialBaseConst α β l) (biaxialQuadCoeff α β l) m =
        biaxialShift α β l m := by
    rw [quadModeShift_def, biaxialBaseConst_def, biaxialQuadCoeff_def, biaxialShift_def]
    ring
  simpa only [hshift_eq] using hblk l hl j

/-- **Triaxial ellipsoid analytic eigenvalue perturbation** (Eswarathasan–Kolokolnikov 2021,
*IMA J. Appl. Math.*, DOI `10.1093/imamat/hxab045`, Theorem 4):
For `L : ℕ` and nonzero `(α, β, γ) : ℝ³`, there exist `ε₀ > 0` and `K > 0` such that for every
`0 < ε < ε₀`, `1 + α ε, 1 + β ε, 1 + γ ε > 0`, and for every `1 ≤ l ≤ L` the `2 l + 1` variational
eigenvalues `λ_{l² + j}` (`0 ≤ j < 2 l + 1`) match the combined eigenvalue multiset
`triaxialEigenvalues α β γ l` of `M_{cos,e}`, `M_{sin,e}`, `M_{cos,o}`, `M_{sin,o}` up to
`K ε²`. -/
theorem ek_triaxial_ellipsoid_perturbation (L : ℕ) (α β γ : ℝ)
    (hne : α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0) :
    ∃ ε₀ > 0, ∃ K > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (0 < 1 + α * ε ∧ 0 < 1 + β * ε ∧ 0 < 1 + γ * ε) ∧
      ∀ (hA : 0 < 1 + α * ε) (hB : 0 < 1 + β * ε) (hC : 0 < 1 + γ * ε),
        ∀ l : ℕ, 1 ≤ l → l ≤ L →
          ∃ μ : Fin (2 * l + 1) → ℝ,
            Multiset.ofList (List.ofFn μ) = triaxialEigenvalues α β γ l ∧
            ∀ j : Fin (2 * l + 1),
              |laplaceEigenvalue (𝓡 2) (Ellipsoid hA hB hC) (l ^ 2 + j.val) -
                ((l : ℝ) * ((l : ℝ) + 1) + μ j * ε)| ≤ K * ε ^ 2 := by
  have hrate_pos : 0 < |α| + |β| + |γ| := by
    rcases hne with ha | hb | hc
    · linarith [abs_pos.mpr ha, abs_nonneg β, abs_nonneg γ]
    · linarith [abs_nonneg α, abs_pos.mpr hb, abs_nonneg γ]
    · linarith [abs_nonneg α, abs_nonneg β, abs_pos.mpr hc]
  obtain ⟨ε₀, hε₀, K, hK, hmain⟩ := ek_triaxial_ellipsoid_perturbation_bridge L α β γ
  refine ⟨min ε₀ (|α| + |β| + |γ|), lt_min hε₀ hrate_pos, K, hK, fun ε hε hlt ↦ ?_⟩
  exact hmain ε hε (hlt.trans_le (min_le_left _ _))

private theorem exists_pos_axes_perturbation (α β γ : ℝ) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      0 < 1 + α * ε ∧ 0 < 1 + β * ε ∧ 0 < 1 + γ * ε := by
  refine ⟨(|α| + |β| + |γ| + 1)⁻¹, by positivity, fun ε hε hlt ↦ ?_⟩
  have hden : 0 < |α| + |β| + |γ| + 1 := by positivity
  have hbd : ∀ r : ℝ, |r| ≤ |α| + |β| + |γ| + 1 → 0 < 1 + r * ε := fun r hr ↦ by
    have hmul : |r| * ε < 1 := by
      have h1 : |r| * ε ≤ (|α| + |β| + |γ| + 1) * ε := mul_le_mul_of_nonneg_right hr hε.le
      have h2 : (|α| + |β| + |γ| + 1) * ε < (|α| + |β| + |γ| + 1) * (|α| + |β| + |γ| + 1)⁻¹ :=
        mul_lt_mul_of_pos_left hlt hden
      rw [mul_inv_cancel₀ hden.ne'] at h2
      exact h1.trans_lt h2
    have hmul' : |r * ε| < 1 := by simpa [abs_mul, abs_of_pos hε] using hmul
    linarith [neg_abs_le (r * ε)]
  exact ⟨hbd α (by linarith [abs_nonneg β, abs_nonneg γ]),
    hbd β (by linarith [abs_nonneg α, abs_nonneg γ]),
    hbd γ (by linarith [abs_nonneg α, abs_nonneg β])⟩

private theorem sphere_le_of_eig_approx {A B C : ℝ} {hA : 0 < A} {hB : 0 < B} {hC : 0 < C}
    {ε K δ μ : ℝ} (hε : 0 < ε) (hδμ : δ ≤ μ) (hKε : K * ε < δ) {l j : ℕ} (hj : j < 2 * l + 1)
    (happ : |laplaceEigenvalue (𝓡 2) (Ellipsoid hA hB hC) (l ^ 2 + j) -
      ((l : ℝ) * ((l : ℝ) + 1) + μ * ε)| ≤ K * ε ^ 2) :
    laplaceEigenvalue (𝓡 2) UnitSphereTwo (l ^ 2 + j) ≤
      laplaceEigenvalue (𝓡 2) (Ellipsoid hA hB hC) (l ^ 2 + j) := by
  rw [laplaceEigenvalue_sphere_two l j hj]
  have hlo := (abs_le.mp happ).1
  have h1 : K * ε ^ 2 < δ * ε := by nlinarith
  have h2 : δ * ε ≤ μ * ε := mul_le_mul_of_nonneg_right hδμ hε.le
  linarith

/-- **Biaxial positive-shift eigenvalue comparison (`E_{A,A,B}`)**:
if every first-order biaxial perturbation shift `biaxialShift α β l m` for `1 ≤ l ≤ L` and
`|m| ≤ l` is strictly positive, then for sufficiently small `ε > 0`, all variational eigenvalues
`λ_i(E_{1 + α ε, 1 + α ε, 1 + β ε})` with `i < (L + 1)²` satisfy `λ_i ≥ λ_i(S²)`. -/
theorem laplaceEigenvalue_ge_sphere_of_biaxialShift_pos (L : ℕ) (α β : ℝ)
    (hshift : ∀ l : ℕ, 1 ≤ l → l ≤ L → ∀ m : ℤ, |m| ≤ (l : ℤ) → 0 < biaxialShift α β l m) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (0 < 1 + α * ε ∧ 0 < 1 + β * ε) ∧
      ∀ (hA : 0 < 1 + α * ε) (hB : 0 < 1 + β * ε) (i : ℕ), i < (L + 1) ^ 2 →
        laplaceEigenvalue (𝓡 2) UnitSphereTwo i ≤
          laplaceEigenvalue (𝓡 2) (Ellipsoid hA hA hB) i := by
  by_cases hL : L = 0
  · subst hL
    obtain ⟨ε₀, hε₀, hax⟩ := exists_pos_axes_perturbation α β α
    refine ⟨ε₀, hε₀, fun ε hε hlt ↦ ⟨⟨(hax ε hε hlt).1, (hax ε hε hlt).2.1⟩, fun hA hB i hi ↦ ?_⟩⟩
    have hi0 : i = 0 := by omega
    subst hi0
    have hs : laplaceEigenvalue (𝓡 2) UnitSphereTwo 0 = 0 := by
      simpa using laplaceEigenvalue_sphere_two 0 0 zero_lt_one
    rw [hs, laplaceEigenvalue_zero]
  · have hL1 : 1 ≤ L := Nat.pos_of_ne_zero hL
    obtain ⟨ε₀, hε₀, C, hC, hek⟩ := ek_biaxial_ellipsoid_perturbation L α β
    let pairFinset : Finset ℕ := Finset.Icc 1 L
    let mRange : ℕ → Finset ℤ := fun l ↦ Finset.Icc (-(l : ℤ)) (l : ℤ)
    let shifts : Finset ℝ :=
      pairFinset.biUnion fun l ↦ (mRange l).image fun m ↦ biaxialShift α β l m
    have hshifts_ne : shifts.Nonempty := by
      refine ⟨biaxialShift α β 1 0, Finset.mem_biUnion.mpr
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL1⟩, ?_⟩⟩
      exact Finset.mem_image.mpr ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
    let δ : ℝ := shifts.min' hshifts_ne
    have hδ_pos : 0 < δ := by
      obtain ⟨l, hl, hm⟩ := Finset.mem_biUnion.mp (Finset.min'_mem shifts hshifts_ne)
      obtain ⟨m, hmI, heq⟩ := Finset.mem_image.mp hm
      dsimp only [δ]
      rw [← heq]
      rw [Finset.mem_Icc] at hl hmI
      exact hshift l hl.1 hl.2 m (abs_le.mpr hmI)
    refine ⟨min ε₀ (δ / C), lt_min hε₀ (div_pos hδ_pos hC), fun ε hε hlt ↦ ?_⟩
    have hε0 : ε < ε₀ := hlt.trans_le (min_le_left _ _)
    have hεC : C * ε < δ := by
      have hlt' : ε < δ / C := hlt.trans_le (min_le_right _ _)
      exact (lt_div_iff₀' hC).mp hlt'
    obtain ⟨haxes, hev⟩ := hek ε hε hε0
    refine ⟨haxes, fun hA hB i hi ↦ ?_⟩
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · have hs : laplaceEigenvalue (𝓡 2) UnitSphereTwo 0 = 0 := by
        simpa using laplaceEigenvalue_sphere_two 0 0 zero_lt_one
      rw [hs, laplaceEigenvalue_zero]
    · set l : ℕ := Nat.sqrt i
      have hl_sq : l ^ 2 ≤ i := by simpa [sq] using Nat.sqrt_le i
      have hi_lt_succ : i < (l + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt i
      have hsq : (l + 1) ^ 2 = l ^ 2 + (2 * l + 1) := by ring
      have hl1 : 1 ≤ l := Nat.succ_le_of_lt (Nat.sqrt_pos.mpr hipos)
      have hlL : l ≤ L := by
        by_contra hnot
        have h1 : L + 1 ≤ l := Nat.lt_of_not_ge hnot
        have h2 : (L + 1) ^ 2 ≤ l ^ 2 := Nat.pow_le_pow_left h1 2
        exact absurd (h2.trans_lt (hl_sq.trans_lt hi)) (lt_irrefl _)
      set j : ℕ := i - l ^ 2
      have hi_lt : i < l ^ 2 + (2 * l + 1) := by linarith
      have hj_lt : j < 2 * l + 1 := by omega
      have hij : l ^ 2 + j = i := Nat.add_sub_cancel' hl_sq
      obtain ⟨σ, hσ, -⟩ := hev hA hB
      let jf : Fin (2 * l + 1) := ⟨j, hj_lt⟩
      let m : ℤ := ((σ l jf : ℕ) : ℤ) - (l : ℤ)
      have hm_le : |m| ≤ (l : ℤ) := by
        have hlt_s : (σ l jf : ℕ) < 2 * l + 1 := (σ l jf).isLt
        exact abs_le.mpr ⟨by omega, by omega⟩
      have hδμ : δ ≤ biaxialShift α β l m := by
        apply Finset.min'_le
        rw [Finset.mem_biUnion]
        refine ⟨l, Finset.mem_Icc.mpr ⟨hl1, hlL⟩, Finset.mem_image.mpr ⟨m, ?_, rfl⟩⟩
        exact Finset.mem_Icc.mpr (abs_le.mp hm_le)
      rw [← hij]
      exact sphere_le_of_eig_approx hε hδμ hεC hj_lt (hσ l hlL jf)

/-- **Biaxial positive-shift eigenvalue comparison (`E_{A,B,B}`)**:
symmetric version obtained by permuting coordinates `(x, y, z) ↦ (y, z, x)` via
`laplaceEigenvalue_ellipsoid_perm`. -/
theorem laplaceEigenvalue_ge_sphere_of_biaxialShift_symm_pos (L : ℕ) (α β : ℝ)
    (hshift : ∀ l : ℕ, 1 ≤ l → l ≤ L → ∀ m : ℤ, |m| ≤ (l : ℤ) → 0 < biaxialShift β α l m) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (0 < 1 + α * ε ∧ 0 < 1 + β * ε) ∧
      ∀ (hA : 0 < 1 + α * ε) (hB : 0 < 1 + β * ε) (i : ℕ), i < (L + 1) ^ 2 →
        laplaceEigenvalue (𝓡 2) UnitSphereTwo i ≤
          laplaceEigenvalue (𝓡 2) (Ellipsoid hA hB hB) i := by
  obtain ⟨ε₀, hε₀, hmain⟩ := laplaceEigenvalue_ge_sphere_of_biaxialShift_pos L β α hshift
  refine ⟨ε₀, hε₀, fun ε hε hlt ↦ ?_⟩
  obtain ⟨⟨hBpos, hApos⟩, hcomp⟩ := hmain ε hε hlt
  refine ⟨⟨hApos, hBpos⟩, fun hA hB i hi ↦ ?_⟩
  let σ : Equiv.Perm (Fin 3) :=
    { toFun := fun k ↦ if k = 0 then 2 else if k = 1 then 0 else 1
      invFun := fun k ↦ if k = 0 then 1 else if k = 1 then 2 else 0
      left_inv := fun k ↦ by
        fin_cases k
        · rfl
        · rfl
        · rfl
      right_inv := fun k ↦ by
        fin_cases k
        · rfl
        · rfl
        · rfl }
  have hσ : ∀ k, ellipsoidWeight (1 + β * ε) (1 + β * ε) (1 + α * ε) (σ k) =
      ellipsoidWeight (1 + α * ε) (1 + β * ε) (1 + β * ε) k := fun k ↦ by
    fin_cases k
    · rfl
    · rfl
    · rfl
  rw [laplaceEigenvalue_ellipsoid_perm (hA := hA) (hB := hB) (hC := hB)
    (hA' := hB) (hB' := hB) (hC' := hA) σ hσ i]
  exact hcomp hB hA i hi

/-- **Triaxial positive-shift eigenvalue comparison**:
if all four perturbation tridiagonal matrices `triaxialCosEvenMatrix`, `triaxialSinEvenMatrix`
(`l ≥ 2`), `triaxialCosOddMatrix`, and `triaxialSinOddMatrix` are positive definite for every
`1 ≤ l ≤ L`, then for sufficiently small `ε > 0`, all variational eigenvalues `λ_i` with
`i < (L + 1)²` satisfy `λ_i(E_{1 + α ε, 1 + β ε, 1 + γ ε}) ≥ λ_i(S²)`. -/
theorem laplaceEigenvalue_ge_sphere_of_triaxial_posDef (L : ℕ) (α β γ : ℝ)
    (hce : ∀ l : ℕ, 1 ≤ l → l ≤ L → (triaxialCosEvenMatrix α β γ l).PosDef)
    (hse : ∀ l : ℕ, 2 ≤ l → l ≤ L → (triaxialSinEvenMatrix α β γ l).PosDef)
    (hco : ∀ l : ℕ, 1 ≤ l → l ≤ L → (triaxialCosOddMatrix α β γ l).PosDef)
    (hso : ∀ l : ℕ, 1 ≤ l → l ≤ L → (triaxialSinOddMatrix α β γ l).PosDef) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (0 < 1 + α * ε ∧ 0 < 1 + β * ε ∧ 0 < 1 + γ * ε) ∧
      ∀ (hA : 0 < 1 + α * ε) (hB : 0 < 1 + β * ε) (hC : 0 < 1 + γ * ε) (i : ℕ),
        i < (L + 1) ^ 2 →
        laplaceEigenvalue (𝓡 2) UnitSphereTwo i ≤
          laplaceEigenvalue (𝓡 2) (Ellipsoid hA hB hC) i := by
  by_cases hL : L = 0
  · subst hL
    obtain ⟨ε₀, hε₀, hax⟩ := exists_pos_axes_perturbation α β γ
    refine ⟨ε₀, hε₀, fun ε hε hlt ↦ ⟨hax ε hε hlt, fun hA hB hC i hi ↦ ?_⟩⟩
    have hi0 : i = 0 := by omega
    subst hi0
    have hs : laplaceEigenvalue (𝓡 2) UnitSphereTwo 0 = 0 := by
      simpa using laplaceEigenvalue_sphere_two 0 0 zero_lt_one
    rw [hs, laplaceEigenvalue_zero]
  · have hL1 : 1 ≤ L := Nat.pos_of_ne_zero hL
    have hne : α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 := by
      by_contra hzero
      push Not at hzero
      rcases hzero with ⟨rfl, rfl, rfl⟩
      have hpos := (hce 1 le_rfl hL1).diag_pos (i := 0)
      simp only [triaxialCosEvenMatrix, Matrix.symTridiag_apply_self, Fin.val_zero] at hpos
      norm_num [triaxialEvenDiag] at hpos
    obtain ⟨ε₀, hε₀, K, hK, hek⟩ := ek_triaxial_ellipsoid_perturbation L α β γ hne
    let shifts : Finset ℝ :=
      (Finset.Icc 1 L).biUnion fun l ↦ (triaxialEigenvalues α β γ l).toFinset
    have hshifts_ne : shifts.Nonempty := by
      have hne_m : (triaxialEigenvalues α β γ 1).card ≠ 0 := by
        rw [card_triaxialEigenvalues]
        omega
      obtain ⟨μ, hμ⟩ := Multiset.card_pos_iff_exists_mem.mp (Nat.pos_of_ne_zero hne_m)
      exact ⟨μ, Finset.mem_biUnion.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL1⟩,
        Multiset.mem_toFinset.mpr hμ⟩⟩
    let δ : ℝ := shifts.min' hshifts_ne
    have hδ_pos : 0 < δ := by
      obtain ⟨l, hl, hμ⟩ := Finset.mem_biUnion.mp (Finset.min'_mem shifts hshifts_ne)
      rw [Finset.mem_Icc] at hl
      rw [Multiset.mem_toFinset] at hμ
      exact triaxialEigenvalues_pos_of_posDef (hce l hl.1 hl.2) (fun hl2 ↦ hse l hl2 hl.2)
        (hco l hl.1 hl.2) (hso l hl.1 hl.2) _ hμ
    refine ⟨min ε₀ (δ / K), lt_min hε₀ (div_pos hδ_pos hK), fun ε hε hlt ↦ ?_⟩
    have hε0 : ε < ε₀ := hlt.trans_le (min_le_left _ _)
    have hεK : K * ε < δ := (lt_div_iff₀' hK).mp (hlt.trans_le (min_le_right _ _))
    obtain ⟨haxes, hev⟩ := hek ε hε hε0
    refine ⟨haxes, fun hA hB hC i hi ↦ ?_⟩
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · have hs : laplaceEigenvalue (𝓡 2) UnitSphereTwo 0 = 0 := by
        simpa using laplaceEigenvalue_sphere_two 0 0 zero_lt_one
      rw [hs, laplaceEigenvalue_zero]
    · set l : ℕ := Nat.sqrt i
      have hl_sq : l ^ 2 ≤ i := by simpa [sq] using Nat.sqrt_le i
      have hi_lt_succ : i < (l + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt i
      have hsq : (l + 1) ^ 2 = l ^ 2 + (2 * l + 1) := by ring
      have hl1 : 1 ≤ l := Nat.succ_le_of_lt (Nat.sqrt_pos.mpr hipos)
      have hlL : l ≤ L := by
        by_contra hnot
        have h1 : L + 1 ≤ l := Nat.lt_of_not_ge hnot
        have h2 : (L + 1) ^ 2 ≤ l ^ 2 := Nat.pow_le_pow_left h1 2
        exact absurd (h2.trans_lt (hl_sq.trans_lt hi)) (lt_irrefl _)
      set j : ℕ := i - l ^ 2
      have hi_lt : i < l ^ 2 + (2 * l + 1) := by linarith
      have hj_lt : j < 2 * l + 1 := by omega
      have hij : l ^ 2 + j = i := Nat.add_sub_cancel' hl_sq
      obtain ⟨μ, hμ_ms, hμ_app⟩ := hev hA hB hC l hl1 hlL
      let jf : Fin (2 * l + 1) := ⟨j, hj_lt⟩
      have hμ_mem : μ jf ∈ triaxialEigenvalues α β γ l := by
        rw [← hμ_ms, Multiset.mem_coe, List.mem_ofFn]
        exact ⟨jf, rfl⟩
      have hδμ : δ ≤ μ jf := by
        apply Finset.min'_le
        exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_Icc.mpr ⟨hl1, hlL⟩,
          Multiset.mem_toFinset.mpr hμ_mem⟩
      rw [← hij]
      exact sphere_le_of_eig_approx hε hδμ hεK hj_lt (hμ_app jf)

end PerturbationTheoremsAndCorollaries

/-! ### 4. Unconditional Base Cases, Ground Producers, and Sharpness Witnesses -/

section UnmarkedWitnesses

/-- **Unconditional base case (`α = β = γ = 0`)**: at `A = B = C = 1`, all variational
eigenvalues of `Ellipsoid` agree with `UnitSphereTwo`, and `λ₀ = 0` for every ellipsoid. -/
theorem laplaceEigenvalue_ellipsoid_self_one (i : ℕ)
    {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    laplaceEigenvalue (𝓡 2) (Ellipsoid one_pos one_pos one_pos) i =
        laplaceEigenvalue (𝓡 2) UnitSphereTwo i ∧
      laplaceEigenvalue (𝓡 2) (Ellipsoid hA hB hC) 0 = 0 :=
  ⟨laplaceEigenvalue_ellipsoid_one_one_one i, laplaceEigenvalue_zero⟩

/-- **Multiplicity and cutoff sharpness witness (`α = β = γ = -1`)**:
for every `0 < ε < 1`, the equal-axes shrunken sphere `E_{1 - ε, 1 - ε, 1 - ε}` has exact `l = 1`
eigenvalues `2 * (1 - ε)⁻¹ ^ 2` at `i = 1, 2, 3`, which coincide with multiplicity `3` (refuting
the `(2, 1)` multiplicity split when `α = β`) and lie strictly above `2` (refuting the naive
`[0, L (L + 1)]` cutoff at `L = 1`). -/
theorem laplaceEigenvalue_ellipsoid_self_sub_multiplicity_witness {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    let hc : 0 < 1 + (-1 : ℝ) * ε := by linarith
    laplaceEigenvalue (𝓡 2) (Ellipsoid hc hc hc) 1 = 2 * (1 - ε)⁻¹ ^ 2 ∧
      laplaceEigenvalue (𝓡 2) (Ellipsoid hc hc hc) 2 = 2 * (1 - ε)⁻¹ ^ 2 ∧
      laplaceEigenvalue (𝓡 2) (Ellipsoid hc hc hc) 3 = 2 * (1 - ε)⁻¹ ^ 2 ∧
      2 < laplaceEigenvalue (𝓡 2) (Ellipsoid hc hc hc) 1 := by
  intro hc
  have hc_eq : 1 + (-1 : ℝ) * ε = 1 - ε := by ring
  have hs1 : laplaceEigenvalue (𝓡 2) UnitSphereTwo 1 = 2 := by
    have h := laplaceEigenvalue_sphere_two 1 0 (by omega)
    norm_num at h
    exact h
  have hs2 : laplaceEigenvalue (𝓡 2) UnitSphereTwo 2 = 2 := by
    have h := laplaceEigenvalue_sphere_two 1 1 (by omega)
    norm_num at h
    exact h
  have hs3 : laplaceEigenvalue (𝓡 2) UnitSphereTwo 3 = 2 := by
    have h := laplaceEigenvalue_sphere_two 1 2 (by omega)
    norm_num at h
    exact h
  have h1 : laplaceEigenvalue (𝓡 2) (Ellipsoid hc hc hc) 1 = 2 * (1 - ε)⁻¹ ^ 2 := by
    rw [laplaceEigenvalue_ellipsoid_self_eq hc 1, hs1, hc_eq]
    ring
  have h2 : laplaceEigenvalue (𝓡 2) (Ellipsoid hc hc hc) 2 = 2 * (1 - ε)⁻¹ ^ 2 := by
    rw [laplaceEigenvalue_ellipsoid_self_eq hc 2, hs2, hc_eq]
    ring
  have h3 : laplaceEigenvalue (𝓡 2) (Ellipsoid hc hc hc) 3 = 2 * (1 - ε)⁻¹ ^ 2 := by
    rw [laplaceEigenvalue_ellipsoid_self_eq hc 3, hs3, hc_eq]
    ring
  have hgt : 2 < 2 * (1 - ε)⁻¹ ^ 2 := by
    have hinv : 1 < (1 - ε)⁻¹ := (one_lt_inv₀ (by linarith)).mpr (by linarith)
    nlinarith [sq_nonneg ((1 - ε)⁻¹ - 1)]
  exact ⟨h1, h2, h3, h1 ▸ hgt⟩

/-- Closed `0`-parameter ground producer for `biaxialShift`. -/
def unitBiaxialShift : ℝ := biaxialShift 1 0 1 1

/-- Closed `0`-parameter ground producer for `triaxialEvenDiag`. -/
def unitEvenDiag : ℝ := triaxialEvenDiag 1 1 1 1 0

/-- Closed `0`-parameter ground producer for `triaxialEvenOffDiag`. -/
def unitEvenOffDiag : ℝ := triaxialEvenOffDiag 1 1 2 0

/-- Closed `0`-parameter ground producer for `triaxialCosOddDiag`. -/
def unitCosOddDiag : ℝ := triaxialCosOddDiag 1 1 1 1 0

/-- Closed `0`-parameter ground producer for `triaxialSinOddDiag`. -/
def unitSinOddDiag : ℝ := triaxialSinOddDiag 1 1 1 1 0

/-- Closed `0`-parameter ground producer for `triaxialOddOffDiag`. -/
def unitOddOffDiag : ℝ := triaxialOddOffDiag 1 1 3 0

/-- Closed `0`-parameter ground producer for `triaxialCosEvenMatrix`. -/
def unitCosEvenMat : Matrix (Fin 1) (Fin 1) ℝ := triaxialCosEvenMatrix 1 1 1 1

/-- Closed `0`-parameter ground producer for `triaxialSinEvenMatrix`. -/
def unitSinEvenMat : Matrix (Fin 1) (Fin 1) ℝ := triaxialSinEvenMatrix 1 1 1 2

/-- Closed `0`-parameter ground producer for `triaxialCosOddMatrix`. -/
def unitCosOddMat : Matrix (Fin 1) (Fin 1) ℝ := triaxialCosOddMatrix 1 1 1 1

/-- Closed `0`-parameter ground producer for `triaxialSinOddMatrix`. -/
def unitSinOddMat : Matrix (Fin 1) (Fin 1) ℝ := triaxialSinOddMatrix 1 1 1 1

/-- Closed `0`-parameter ground producer for `triaxialEigenvalues`. -/
def unitTriaxialEigs : Multiset ℝ := triaxialEigenvalues 1 1 1 1

/-- Concrete evaluations of the perturbation formula ground producers. -/
theorem unitPerturbation_producers_eq :
    unitBiaxialShift = -16 / 5 ∧
      unitEvenDiag + unitCosOddDiag + unitSinOddDiag = -12 ∧
      unitEvenOffDiag + unitOddOffDiag + unitCosEvenMat 0 0 + unitSinEvenMat 0 0 +
          unitCosOddMat 0 0 + unitSinOddMat 0 0 = -24 ∧
      unitTriaxialEigs.card = 3 := by
  refine ⟨?_, ?_, ?_, card_triaxialEigenvalues 1 1 1 1⟩
  · norm_num [unitBiaxialShift, biaxialShift]
  · norm_num [unitEvenDiag, unitCosOddDiag, unitSinOddDiag, triaxialEvenDiag, triaxialCosOddDiag,
      triaxialSinOddDiag]
  · simp only [unitEvenOffDiag, unitOddOffDiag, unitCosEvenMat, unitSinEvenMat, unitCosOddMat,
      unitSinOddMat, triaxialCosEvenMatrix, triaxialSinEvenMatrix, triaxialCosOddMatrix,
      triaxialSinOddMatrix, Matrix.symTridiag_apply_self, Fin.val_zero]
    norm_num [triaxialEvenOffDiag, triaxialOddOffDiag, triaxialEvenDiag, triaxialCosOddDiag,
      triaxialSinOddDiag]

end UnmarkedWitnesses

end TauCeti.Manifold
