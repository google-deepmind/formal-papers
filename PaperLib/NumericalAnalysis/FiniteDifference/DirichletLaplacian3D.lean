module

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import PaperLib.NumericalAnalysis.LinearAlgebra.FastDiagonalization
public import PaperLib.Analysis.Matrix.Interlacing
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Three-Dimensional Finite-Difference Dirichlet Laplacian

Spectral and finite-difference theory for the seven-point 3D Dirichlet Laplacian on an interior
`(m × m) × m` uniform Cartesian grid:

1. **Discrete 3D Dirichlet Laplacian**: `Matrix.dirichletLaplacian3DCube` defined as the
   three-factor Kronecker sum `Matrix.kroneckerSum3` of `Matrix.dirichletLaplacian1D m h`, with
   entrywise seven-point stencil formulas, diagonal value `6 / h ^ 2`, axial off-diagonal values
   `-1 / h ^ 2`, symmetry, and positive definiteness (`Matrix.posDef_dirichletLaplacian3DCube`,
   proved via `Matrix.PosDef.kroneckerSum3_of_posSemidef_left_posDef`).
2. **Discrete and continuous 3D Dirichlet eigenpairs**: tensor sine eigenvectors
   `Matrix.dirichletLaplacian3DCubeMode`, eigenvalues `Matrix.dirichletLaplacian3DCubeEig`, exact
   eigenpair relation `Matrix.mulVec_dirichletLaplacian3DCube_mode`, Rayleigh quotient identity,
   continuous eigenfunctions `Matrix.dirichletEigenfunction3D`, boundary vanishing on
   `frontier (Set.Icc 0 1 ×ˢ Set.Icc 0 1 ×ˢ Set.Icc 0 1)`, continuous PDE eigenvalue equation
   `-Δ u = (k₁² + k₂² + k₃²) π² u`, and exact grid sampling equivalence.

## Main declarations

* `Matrix.dirichletLaplacian3DCube`, `Matrix.dirichletLaplacian3DCube_def`,
  `Matrix.dirichletLaplacian3DCube_apply`, `Matrix.dirichletLaplacian3DCube_apply_diag`,
  `Matrix.dirichletLaplacian3DCube_apply_adj_fst`, `Matrix.isSymm_dirichletLaplacian3DCube`,
  `Matrix.posDef_dirichletLaplacian3DCube`, `Matrix.isUnit_dirichletLaplacian3DCube`.
* `Matrix.dirichletLaplacian3DCubeEig`, `Matrix.dirichletLaplacian3DCubeMode`,
  `Matrix.dirichletLaplacian3DCubeEig_pos`, `Matrix.dirichletLaplacian3DCubeMode_ne_zero`,
  `Matrix.mulVec_dirichletLaplacian3DCube_mode`,
  `Matrix.dirichletLaplacian3DCube_rayleighQuotient_mode`.
* `Matrix.dirichletEigenfunction3D`, `Matrix.dirichletEigenfunction3D_eq_zero_on_boundary`,
  `Matrix.dirichletEigenfunction3D_eq_zero_on_frontier`,
  `Matrix.neg_laplacian_dirichletEigenfunction3D`, `Matrix.dirichletEigenfunction3D_grid_eq_mode`.

## References

* Zhongjie Lu, *A sparse approximate inverse for triangular matrices based on Jacobi iteration*,
  arXiv:2106.12836 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace Matrix

open Finset
open scoped Kronecker

/-! ### 1. Discrete seven-point 3D Dirichlet Laplacian -/

section DiscreteOperator

/-- Seven-point 3D finite-difference Dirichlet Laplacian on an interior `(m × m) × m` uniform grid
with spacing `h`, defined as the 3-factor Kronecker sum of `Matrix.dirichletLaplacian1D m h`. -/
noncomputable def dirichletLaplacian3DCube (m : ℕ) (h : ℝ) :
    Matrix ((Fin m × Fin m) × Fin m) ((Fin m × Fin m) × Fin m) ℝ :=
  kroneckerSum3 (dirichletLaplacian1D m h) (dirichletLaplacian1D m h) (dirichletLaplacian1D m h)

/-- Definitional expansion of `Matrix.dirichletLaplacian3DCube`. -/
theorem dirichletLaplacian3DCube_def (m : ℕ) (h : ℝ) :
    dirichletLaplacian3DCube m h =
      kroneckerSum3 (dirichletLaplacian1D m h) (dirichletLaplacian1D m h)
        (dirichletLaplacian1D m h) :=
  rfl

/-- Entrywise seven-point stencil formula for `Matrix.dirichletLaplacian3DCube`. -/
@[simp, grind =]
theorem dirichletLaplacian3DCube_apply (m : ℕ) (h : ℝ) (p q : (Fin m × Fin m) × Fin m) :
    dirichletLaplacian3DCube m h p q =
      (if p.2 = q.2 then
        (if p.1.2 = q.1.2 then dirichletLaplacian1D m h p.1.1 q.1.1 else 0) +
          (if p.1.1 = q.1.1 then dirichletLaplacian1D m h p.1.2 q.1.2 else 0)
      else 0) +
      (if p.1 = q.1 then dirichletLaplacian1D m h p.2 q.2 else 0) := by
  rw [dirichletLaplacian3DCube_def, kroneckerSum3_apply]

/-- Main-diagonal entry `6 / h ^ 2` of `Matrix.dirichletLaplacian3DCube`. -/
theorem dirichletLaplacian3DCube_apply_diag (m : ℕ) (h : ℝ) (p : (Fin m × Fin m) × Fin m) :
    dirichletLaplacian3DCube m h p p = 6 / h ^ 2 := by
  simp only [dirichletLaplacian3DCube_apply, ↓reduceIte, dirichletLaplacian1D_apply,
    poissonTridiag_apply]
  ring

private lemma dirichletLaplacian1D_apply_adj (m : ℕ) (h : ℝ) {i j : Fin m}
    (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    dirichletLaplacian1D m h i j = -1 / h ^ 2 := by
  have hij : (i : ℕ) ≠ (j : ℕ) := by omega
  rw [dirichletLaplacian1D_apply, poissonTridiag_apply]
  simp only [hij, ↓reduceIte, hadj]
  ring

/-- Off-diagonal entry `-1 / h ^ 2` along adjacent first-axis grid neighbors. -/
theorem dirichletLaplacian3DCube_apply_adj_fst (m : ℕ) (h : ℝ) {i₁ j₁ : Fin m}
    (hadj : i₁.val + 1 = j₁.val ∨ j₁.val + 1 = i₁.val) (i₂ i₃ : Fin m) :
    dirichletLaplacian3DCube m h ((i₁, i₂), i₃) ((j₁, i₂), i₃) = -1 / h ^ 2 := by
  have hij : i₁ ≠ j₁ := fun h ↦ by omega
  have hp1 : (i₁, i₂) ≠ (j₁, i₂) := fun h ↦ hij (congrArg Prod.fst h)
  simp only [dirichletLaplacian3DCube_apply, hp1, hij, ↓reduceIte, add_zero,
    dirichletLaplacian1D_apply_adj m h hadj]

/-- Off-diagonal entry `-1 / h ^ 2` along adjacent second-axis grid neighbors. -/
theorem dirichletLaplacian3DCube_apply_adj_snd (m : ℕ) (h : ℝ) (i₁ : Fin m) {i₂ j₂ : Fin m}
    (hadj : i₂.val + 1 = j₂.val ∨ j₂.val + 1 = i₂.val) (i₃ : Fin m) :
    dirichletLaplacian3DCube m h ((i₁, i₂), i₃) ((i₁, j₂), i₃) = -1 / h ^ 2 := by
  have hij : i₂ ≠ j₂ := fun h ↦ by omega
  have hp1 : (i₁, i₂) ≠ (i₁, j₂) := fun h ↦ hij (congrArg Prod.snd h)
  simp only [dirichletLaplacian3DCube_apply, hp1, hij, ↓reduceIte, add_zero, zero_add,
    dirichletLaplacian1D_apply_adj m h hadj]

/-- Off-diagonal entry `-1 / h ^ 2` along adjacent third-axis grid neighbors. -/
theorem dirichletLaplacian3DCube_apply_adj_trd (m : ℕ) (h : ℝ) (i₁ i₂ : Fin m) {i₃ j₃ : Fin m}
    (hadj : i₃.val + 1 = j₃.val ∨ j₃.val + 1 = i₃.val) :
    dirichletLaplacian3DCube m h ((i₁, i₂), i₃) ((i₁, i₂), j₃) = -1 / h ^ 2 := by
  have hne : i₃ ≠ j₃ := fun h ↦ by omega
  simp only [dirichletLaplacian3DCube_apply, hne, ↓reduceIte, zero_add,
    dirichletLaplacian1D_apply_adj m h hadj]

/-- `Matrix.dirichletLaplacian3DCube m h` is symmetric for every `m` and `h`. -/
theorem isSymm_dirichletLaplacian3DCube (m : ℕ) (h : ℝ) :
    (dirichletLaplacian3DCube m h).IsSymm :=
  (isSymm_dirichletLaplacian1D m h).kroneckerSum3
    (isSymm_dirichletLaplacian1D m h) (isSymm_dirichletLaplacian1D m h)

/-- `Matrix.dirichletLaplacian3DCube m h` is symmetric positive definite whenever `h ≠ 0`. -/
theorem posDef_dirichletLaplacian3DCube (m : ℕ) {h : ℝ} (hh : h ≠ 0) :
    (dirichletLaplacian3DCube m h).PosDef :=
  PosDef.kroneckerSum3_of_posSemidef_left_posDef
    (posDef_dirichletLaplacian1D m hh).posSemidef
    (posDef_dirichletLaplacian1D m hh).posSemidef
    (posDef_dirichletLaplacian1D m hh)

/-- `Matrix.dirichletLaplacian3DCube m h` is invertible (`IsUnit`) whenever `h ≠ 0`. -/
theorem isUnit_dirichletLaplacian3DCube (m : ℕ) {h : ℝ} (hh : h ≠ 0) :
    IsUnit (dirichletLaplacian3DCube m h) :=
  (posDef_dirichletLaplacian3DCube m hh).isUnit

end DiscreteOperator

/-! ### 2. Discrete and continuous 3D Dirichlet eigenpairs -/

section Eigenpairs

/-- Eigenvalues of `dirichletLaplacian3DCube m h` indexed by `(Fin m × Fin m) × Fin m`, given as
the sum of the three 1D Dirichlet Laplacian eigenvalues. -/
noncomputable def dirichletLaplacian3DCubeEig (m : ℕ) (h : ℝ) (k : (Fin m × Fin m) × Fin m) : ℝ :=
  (1 / h ^ 2) * (poissonTridiagEig m k.1.1 + poissonTridiagEig m k.1.2 +
    poissonTridiagEig m k.2)

/-- Definitional expansion of `Matrix.dirichletLaplacian3DCubeEig`. -/
theorem dirichletLaplacian3DCubeEig_def (m : ℕ) (h : ℝ) (k : (Fin m × Fin m) × Fin m) :
    dirichletLaplacian3DCubeEig m h k =
      (1 / h ^ 2) * (poissonTridiagEig m k.1.1 + poissonTridiagEig m k.1.2 +
        poissonTridiagEig m k.2) :=
  rfl

/-- Product of 1D discrete sine modes forming an eigenvector of `dirichletLaplacian3DCube m h`. -/
noncomputable def dirichletLaplacian3DCubeMode (m : ℕ) (k : (Fin m × Fin m) × Fin m) :
    (Fin m × Fin m) × Fin m → ℝ :=
  fun p ↦ discreteSineMode m k.1.1 p.1.1 * discreteSineMode m k.1.2 p.1.2 *
    discreteSineMode m k.2 p.2

/-- Definitional expansion of `Matrix.dirichletLaplacian3DCubeMode`. -/
theorem dirichletLaplacian3DCubeMode_def (m : ℕ) (k : (Fin m × Fin m) × Fin m) :
    dirichletLaplacian3DCubeMode m k =
      fun p ↦ discreteSineMode m k.1.1 p.1.1 * discreteSineMode m k.1.2 p.1.2 *
        discreteSineMode m k.2 p.2 :=
  rfl

/-- Entrywise formula for `Matrix.dirichletLaplacian3DCubeMode`. -/
@[simp, grind =]
theorem dirichletLaplacian3DCubeMode_apply (m : ℕ) (k p : (Fin m × Fin m) × Fin m) :
    dirichletLaplacian3DCubeMode m k p =
      discreteSineMode m k.1.1 p.1.1 * discreteSineMode m k.1.2 p.1.2 *
        discreteSineMode m k.2 p.2 :=
  rfl

/-- Every eigenvalue `dirichletLaplacian3DCubeEig m h k` is strictly positive whenever `h ≠ 0`. -/
theorem dirichletLaplacian3DCubeEig_pos (m : ℕ) {h : ℝ} (hh : h ≠ 0)
    (k : (Fin m × Fin m) × Fin m) :
    0 < dirichletLaplacian3DCubeEig m h k := by
  have h1 := poissonTridiagEig_pos m k.1.1
  have h2 := poissonTridiagEig_pos m k.1.2
  have h3 := poissonTridiagEig_pos m k.2
  rw [dirichletLaplacian3DCubeEig_def]
  positivity

/-- Every 3D tensor sine mode `dirichletLaplacian3DCubeMode m k` is nonzero. -/
theorem dirichletLaplacian3DCubeMode_ne_zero (m : ℕ) (k : (Fin m × Fin m) × Fin m) :
    dirichletLaplacian3DCubeMode m k ≠ 0 := by
  obtain ⟨j₁, hj₁⟩ := Function.ne_iff.mp (discreteSineMode_ne_zero m k.1.1)
  obtain ⟨j₂, hj₂⟩ := Function.ne_iff.mp (discreteSineMode_ne_zero m k.1.2)
  obtain ⟨j₃, hj₃⟩ := Function.ne_iff.mp (discreteSineMode_ne_zero m k.2)
  intro hzero
  have hval := congr_fun hzero ((j₁, j₂), j₃)
  rw [dirichletLaplacian3DCubeMode_apply] at hval
  exact mul_ne_zero (mul_ne_zero hj₁ hj₂) hj₃ hval

/-- Exact discrete sine eigenpair relation `dirichletLaplacian3DCube m h *ᵥ u = λ • u` for the
3D finite-difference Dirichlet Laplacian. -/
theorem mulVec_dirichletLaplacian3DCube_mode (m : ℕ) (h : ℝ) (k : (Fin m × Fin m) × Fin m) :
    dirichletLaplacian3DCube m h *ᵥ dirichletLaplacian3DCubeMode m k =
      dirichletLaplacian3DCubeEig m h k • dirichletLaplacian3DCubeMode m k := by
  have h1d (r : Fin m) :
      dirichletLaplacian1D m h *ᵥ discreteSineMode m r =
        ((1 / h ^ 2) * poissonTridiagEig m r) • discreteSineMode m r := by
    rw [dirichletLaplacian1D_def, smul_mulVec,
      mulVec_poissonTridiag_discreteSineMode, smul_smul, ← poissonTridiagEig_def]
  have h2d :
      kroneckerSum (dirichletLaplacian1D m h) (dirichletLaplacian1D m h) *ᵥ
          (fun p : Fin m × Fin m ↦
            discreteSineMode m k.1.1 p.1 * discreteSineMode m k.1.2 p.2) =
        ((1 / h ^ 2) * poissonTridiagEig m k.1.1 +
            (1 / h ^ 2) * poissonTridiagEig m k.1.2) •
          (fun p : Fin m × Fin m ↦
            discreteSineMode m k.1.1 p.1 * discreteSineMode m k.1.2 p.2) :=
    kroneckerSum_mulVec_mul_of_mulVec_eq_smul (h1d k.1.1) (h1d k.1.2)
  have h3d := kroneckerSum_mulVec_mul_of_mulVec_eq_smul h2d (h1d k.2)
  have heig :
      ((1 / h ^ 2) * poissonTridiagEig m k.1.1 +
          (1 / h ^ 2) * poissonTridiagEig m k.1.2) +
        (1 / h ^ 2) * poissonTridiagEig m k.2 =
      dirichletLaplacian3DCubeEig m h k := by
    rw [dirichletLaplacian3DCubeEig_def]
    ring
  rw [dirichletLaplacian3DCube_def, kroneckerSum3_def]
  simpa only [heig, dirichletLaplacian3DCubeMode_def] using h3d

/-- Rayleigh quotient of `dirichletLaplacian3DCube m h` at `dirichletLaplacian3DCubeMode m k`
equals `dirichletLaplacian3DCubeEig m h k`. -/
theorem dirichletLaplacian3DCube_rayleighQuotient_mode (m : ℕ) (h : ℝ)
    (k : (Fin m × Fin m) × Fin m) :
    rayleighQuotient (dirichletLaplacian3DCube m h) (dirichletLaplacian3DCubeMode m k) =
      dirichletLaplacian3DCubeEig m h k := by
  rw [rayleighQuotient_def, mulVec_dirichletLaplacian3DCube_mode, dotProduct_smul, smul_eq_mul]
  have hdot : dirichletLaplacian3DCubeMode m k ⬝ᵥ dirichletLaplacian3DCubeMode m k ≠ 0 :=
    mt dotProduct_self_eq_zero.mp (dirichletLaplacian3DCubeMode_ne_zero m k)
  exact mul_div_cancel_right₀ _ hdot

/-- Continuous 3D Dirichlet Laplacian eigenfunction
`sin(k₁ π x) sin(k₂ π y) sin(k₃ π z)` on `[0, 1]³`. -/
noncomputable def dirichletEigenfunction3D (k₁ k₂ k₃ : ℕ) (x y z : ℝ) : ℝ :=
  Real.sin (k₁ * Real.pi * x) * Real.sin (k₂ * Real.pi * y) * Real.sin (k₃ * Real.pi * z)

/-- Definitional expansion of `Matrix.dirichletEigenfunction3D`. -/
theorem dirichletEigenfunction3D_def (k₁ k₂ k₃ : ℕ) (x y z : ℝ) :
    dirichletEigenfunction3D k₁ k₂ k₃ x y z =
      Real.sin (k₁ * Real.pi * x) * Real.sin (k₂ * Real.pi * y) *
        Real.sin (k₃ * Real.pi * z) :=
  rfl

/-- Every continuous 3D sine mode `dirichletEigenfunction3D k₁ k₂ k₃` vanishes identically on the
faces of `[0, 1]³`. -/
theorem dirichletEigenfunction3D_eq_zero_on_boundary (k₁ k₂ k₃ : ℕ) {x y z : ℝ}
    (hbd : x = 0 ∨ x = 1 ∨ y = 0 ∨ y = 1 ∨ z = 0 ∨ z = 1) :
    dirichletEigenfunction3D k₁ k₂ k₃ x y z = 0 := by
  rw [dirichletEigenfunction3D_def]
  rcases hbd with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Real.sin_nat_mul_pi]

private lemma mem_frontier_Icc_zero_one {t : ℝ} (ht : t ∈ frontier (Set.Icc (0 : ℝ) 1)) :
    t = 0 ∨ t = 1 := by
  rw [frontier_Icc (by norm_num : (0 : ℝ) ≤ 1)] at ht
  rcases ht with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Topological boundary vanishing: every continuous 3D sine mode vanishes identically on
`frontier (Set.Icc 0 1 ×ˢ Set.Icc 0 1 ×ˢ Set.Icc 0 1)`. -/
theorem dirichletEigenfunction3D_eq_zero_on_frontier (k₁ k₂ k₃ : ℕ) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ frontier (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :
    dirichletEigenfunction3D k₁ k₂ k₃ p.1 p.2.1 p.2.2 = 0 := by
  rcases p with ⟨x, y, z⟩
  simp only [frontier_prod_eq, IsClosed.closure_eq isClosed_Icc,
    IsClosed.closure_eq (isClosed_Icc.prod isClosed_Icc)] at hp
  rcases hp with ⟨-, ⟨-, hz⟩ | ⟨hy, -⟩⟩ | ⟨hx, -⟩
  · exact dirichletEigenfunction3D_eq_zero_on_boundary k₁ k₂ k₃
      ((mem_frontier_Icc_zero_one hz).elim
        (fun h ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        (fun h ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  · exact dirichletEigenfunction3D_eq_zero_on_boundary k₁ k₂ k₃
      ((mem_frontier_Icc_zero_one hy).elim (fun h ↦ Or.inr (Or.inr (Or.inl h)))
        (fun h ↦ Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact dirichletEigenfunction3D_eq_zero_on_boundary k₁ k₂ k₃
      ((mem_frontier_Icc_zero_one hx).elim Or.inl (fun h ↦ Or.inr (Or.inl h)))

private lemma deriv_deriv_const_mul_sin (a c t₀ : ℝ) :
    deriv (fun t ↦ deriv (fun s ↦ a * Real.sin (c * s)) t) t₀ =
      -(c ^ 2 * (a * Real.sin (c * t₀))) := by
  have h1 : (fun t ↦ deriv (fun s ↦ a * Real.sin (c * s)) t) =
      fun t ↦ a * (Real.cos (c * t) * c) := by
    ext t
    have hlin : HasDerivAt (fun s ↦ c * s) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    exact (((Real.hasDerivAt_sin (c * t)).comp t hlin).const_mul a).deriv
  rw [h1]
  have hlin0 : HasDerivAt (fun t ↦ c * t) c t₀ := by
    simpa using (hasDerivAt_id t₀).const_mul c
  have hd2 : HasDerivAt (fun t ↦ a * (Real.cos (c * t) * c))
      (a * (-Real.sin (c * t₀) * c * c)) t₀ :=
    (((Real.hasDerivAt_cos (c * t₀)).comp t₀ hlin0).mul_const c).const_mul a
  rw [hd2.deriv]
  ring

/-- Continuous 3D Dirichlet Laplacian eigenvalue PDE `-Δ u = ((k₁² + k₂² + k₃²) π²) u` for
`u(x, y, z) = sin(k₁ π x) sin(k₂ π y) sin(k₃ π z)`. -/
theorem neg_laplacian_dirichletEigenfunction3D (k₁ k₂ k₃ : ℕ) (x y z : ℝ) :
    -(deriv (fun t ↦ deriv (fun s ↦ dirichletEigenfunction3D k₁ k₂ k₃ s y z) t) x +
        deriv (fun t ↦ deriv (fun s ↦ dirichletEigenfunction3D k₁ k₂ k₃ x s z) t) y +
        deriv (fun t ↦ deriv (fun s ↦ dirichletEigenfunction3D k₁ k₂ k₃ x y s) t) z) =
      ((k₁ : ℝ) ^ 2 + (k₂ : ℝ) ^ 2 + (k₃ : ℝ) ^ 2) * Real.pi ^ 2 *
        dirichletEigenfunction3D k₁ k₂ k₃ x y z := by
  have hx_fn : (fun s ↦ dirichletEigenfunction3D k₁ k₂ k₃ s y z) =
      fun s ↦ (Real.sin (k₂ * Real.pi * y) * Real.sin (k₃ * Real.pi * z)) *
        Real.sin ((k₁ * Real.pi) * s) := by
    ext s
    rw [dirichletEigenfunction3D_def]
    ring
  have hy_fn : (fun s ↦ dirichletEigenfunction3D k₁ k₂ k₃ x s z) =
      fun s ↦ (Real.sin (k₁ * Real.pi * x) * Real.sin (k₃ * Real.pi * z)) *
        Real.sin ((k₂ * Real.pi) * s) := by
    ext s
    rw [dirichletEigenfunction3D_def]
    ring
  have hz_fn : (fun s ↦ dirichletEigenfunction3D k₁ k₂ k₃ x y s) =
      fun s ↦ (Real.sin (k₁ * Real.pi * x) * Real.sin (k₂ * Real.pi * y)) *
        Real.sin ((k₃ * Real.pi) * s) := by
    ext s
    rw [dirichletEigenfunction3D_def, mul_assoc]
  rw [hx_fn, hy_fn, hz_fn, deriv_deriv_const_mul_sin, deriv_deriv_const_mul_sin,
    deriv_deriv_const_mul_sin, dirichletEigenfunction3D_def]
  ring

/-- Sampling `dirichletEigenfunction3D` at the interior grid point
`((p₁ + 1) h, (p₂ + 1) h, (p₃ + 1) h)` with `h = 1 / (m + 1)` recovers
`dirichletLaplacian3DCubeMode` identically. -/
theorem dirichletEigenfunction3D_grid_eq_mode (m : ℕ) (k p : (Fin m × Fin m) × Fin m) :
    let h : ℝ := 1 / ((m : ℝ) + 1)
    dirichletEigenfunction3D (k.1.1.val + 1) (k.1.2.val + 1) (k.2.val + 1)
      ((p.1.1.val + 1 : ℝ) * h) ((p.1.2.val + 1 : ℝ) * h) ((p.2.val + 1 : ℝ) * h) =
      dirichletLaplacian3DCubeMode m k p := by
  dsimp only
  rw [dirichletEigenfunction3D_def, dirichletLaplacian3DCubeMode_apply,
    discreteSineMode_apply, discreteSineMode_apply, discreteSineMode_apply]
  have harg (a b : ℕ) :
      ((a + 1 : ℕ) : ℝ) * Real.pi * (((b : ℝ) + 1) * (1 / ((m : ℝ) + 1))) =
        (((b + 1) * (a + 1) : ℕ) : ℝ) * Real.pi / ((m : ℝ) + 1) := by
    push_cast
    ring
  rw [harg k.1.1.val p.1.1.val, harg k.1.2.val p.1.2.val, harg k.2.val p.2.val]

end Eigenpairs

end Matrix
