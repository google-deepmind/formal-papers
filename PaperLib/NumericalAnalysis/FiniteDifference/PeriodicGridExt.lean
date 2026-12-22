module

public import PaperLib.NumericalAnalysis.FiniteDifference.MobilityDiffusion
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Star.Real

/-!
# Periodic Cartesian Finite-Difference Operators and Summation-by-Parts Identities

This module develops multi-dimensional periodic finite-difference operators on the uniform discrete
torus `(Fin d → ZMod N)` with step size `Δx > 0`, together with the canonical discrete
$L^2_\Delta$ inner products, $L^\infty_\Delta$ norms, summation-by-parts (SBP) identities, and
discrete inverse estimates:

1. **Grid geometry and operators (`PeriodicDiffGrid`)**:
   Unit coordinate shifts `gridShiftIdx`, forward/backward directional difference operators
   `diffFwd`, `diffBwd`, discrete forward/backward gradients `gradFwd`, `gradBwd`, discrete
   backward divergence `divBwd`, and five-point / $(2d+1)$-point scalar and vector discrete
   Laplacians `laplacian` and `vecLaplacian`.
2. **Discrete inner products and norms**:
   Weighted discrete $L^2_\Delta$ scalar and Euclidean-vector inner products `discreteInner`,
   `discreteVecInner`, squared norms `discreteNormSq`, `discreteVecNormSq`, `discreteGradNormSq`,
   `discreteVecGradNormSq`, and discrete $L^\infty_\Delta$ norm `discreteLinftyNorm`.
3. **Summation-by-parts and inverse estimates**:
   Exact adjointness `discreteInner_gradFwd_eq_neg_divBwd`, Laplacian energy identities
   `discreteInner_laplacian_self` and `discreteVecInner_laplacian_self`, divergence-gradient
   Cauchy-Schwarz bound `discreteNormSq_divBwd_le` (factor `d`, as well as the sharp factor-`1`
   periodic bound), and discrete inverse estimates `discreteNormSq_laplacian_le` and
   `discreteVecNormSq_laplacian_le` with constant $C_d = 4d$.
4. **Matrix representations and definiteness**:
   The periodic discrete Laplacian matrix `laplacianMatrix` on `(Fin d → ZMod N)`, symmetry,
   negative semidefiniteness `posSemidef_neg_laplacianMatrix`, and positive definiteness of
   shifted implicit operators `posDef_one_sub_smul_laplacianMatrix`.
5. **Non-vacuity and sharpness witnesses** on $d = 1, 2$ and $N = 2$.

## Main declarations

* `NumericalAnalysis.PeriodicDiffGrid`, `NumericalAnalysis.gridShiftIdx`,
  `NumericalAnalysis.diffFwd`, `NumericalAnalysis.diffBwd`,
  `NumericalAnalysis.gradFwd`, `NumericalAnalysis.gradBwd`, `NumericalAnalysis.divBwd`,
  `NumericalAnalysis.laplacian`, `NumericalAnalysis.vecLaplacian`.
* `NumericalAnalysis.discreteInner`, `NumericalAnalysis.discreteVecInner`,
  `NumericalAnalysis.discreteNormSq`, `NumericalAnalysis.discreteVecNormSq`,
  `NumericalAnalysis.discreteGradNormSq`, `NumericalAnalysis.discreteVecGradNormSq`,
  `NumericalAnalysis.discreteLinftyNorm`.
* `NumericalAnalysis.discreteInner_gradFwd_eq_neg_divBwd`,
  `NumericalAnalysis.discreteInner_divBwd_eq_neg_gradFwd`,
  `NumericalAnalysis.discreteInner_laplacian_self`,
  `NumericalAnalysis.discreteVecInner_laplacian_self`,
  `NumericalAnalysis.discreteNormSq_divBwd_le`,
  `NumericalAnalysis.discreteNormSq_divBwd_le_sharp`,
  `NumericalAnalysis.discreteNormSq_laplacian_le`,
  `NumericalAnalysis.discreteVecNormSq_laplacian_le`.
* `NumericalAnalysis.laplacianMatrix`, `NumericalAnalysis.laplacianMatrix_isSymm`,
  `NumericalAnalysis.posSemidef_neg_laplacianMatrix`,
  `NumericalAnalysis.posDef_one_sub_smul_laplacianMatrix`.

## References

* Rahul Barthwal, Rahuldev Ghorai, *A structure-preserving implicit-explicit method for a
  hyperbolic approximation of fourth-order PDEs*, arXiv:2609.05939 (2026) (source licensed under
  CC BY 4.0).
-/

public section

open scoped BigOperators Matrix RealInnerProductSpace

namespace NumericalAnalysis

/-- Uniform periodic $d$-dimensional Cartesian finite-difference grid of `N` cells per axis
(`N ≥ 1`, `d ≥ 1`) with uniform mesh spacing `dx > 0`. -/
@[ext]
structure PeriodicDiffGrid (d N : ℕ) where
  /-- Spatial dimension positivity (`d ≥ 1`). -/
  dim_pos : 0 < d
  /-- Grid points per axis positivity (`N ≥ 1`). -/
  npts_pos : 0 < N
  /-- Uniform grid spacing $\Delta x > 0$. -/
  dx : ℝ
  /-- Positivity of the mesh size $\Delta x$. -/
  dx_pos : 0 < dx

namespace PeriodicDiffGrid

/-- Canonical `NeZero N` evidence supplied by a `PeriodicDiffGrid d N`. -/
theorem neZeroN {d N : ℕ} (G : PeriodicDiffGrid d N) : NeZero N :=
  ⟨Nat.pos_iff_ne_zero.mp G.npts_pos⟩

/-- Canonical `NeZero d` evidence supplied by a `PeriodicDiffGrid d N`. -/
theorem neZeroD {d N : ℕ} (G : PeriodicDiffGrid d N) : NeZero d :=
  ⟨Nat.pos_iff_ne_zero.mp G.dim_pos⟩

/-- Nonemptiness of the grid index type `Fin d → ZMod N`. -/
lemma nonempty_idx {d N : ℕ} (G : PeriodicDiffGrid d N) : Nonempty (Fin d → ZMod N) :=
  let _ := G.neZeroN
  ⟨fun _ ↦ 0⟩

/-- Cell volume $\Delta x^d$ associated with `G : PeriodicDiffGrid d N`. -/
@[expose] noncomputable def cellVol {d N : ℕ} (G : PeriodicDiffGrid d N) : ℝ := G.dx ^ d

lemma cellVol_def {d N : ℕ} (G : PeriodicDiffGrid d N) : G.cellVol = G.dx ^ d := rfl

lemma cellVol_pos {d N : ℕ} (G : PeriodicDiffGrid d N) : 0 < G.cellVol :=
  pow_pos G.dx_pos d

end PeriodicDiffGrid

/-! ### 1. Periodic Grid Shifts and Finite-Difference Operators -/

section Operators

variable {d N : ℕ}

/-- Shift a periodic multi-index `j : Fin d → ZMod N` by `s : ℤ` along axis `α : Fin d`,
corresponding to $\mathbf{j} + s \mathbf{e}_\alpha$. -/
@[expose] def gridShiftIdx (j : Fin d → ZMod N) (α : Fin d) (s : ℤ) : Fin d → ZMod N :=
  Function.update j α (j α + (s : ZMod N))

lemma gridShiftIdx_def (j : Fin d → ZMod N) (α : Fin d) (s : ℤ) :
    gridShiftIdx j α s = Function.update j α (j α + (s : ZMod N)) := rfl

@[simp, grind =]
lemma gridShiftIdx_apply_self (j : Fin d → ZMod N) (α : Fin d) (s : ℤ) :
    gridShiftIdx j α s α = j α + (s : ZMod N) := by
  simp [gridShiftIdx]

@[simp, grind =]
lemma gridShiftIdx_apply_ne (j : Fin d → ZMod N) {α β : Fin d} (h : β ≠ α) (s : ℤ) :
    gridShiftIdx j α s β = j β := by
  simp [gridShiftIdx, h]

@[simp]
lemma gridShiftIdx_zero (j : Fin d → ZMod N) (α : Fin d) : gridShiftIdx j α 0 = j := by
  ext β; by_cases h : β = α <;> simp [h]

lemma gridShiftIdx_add (j : Fin d → ZMod N) (α : Fin d) (s₁ s₂ : ℤ) :
    gridShiftIdx (gridShiftIdx j α s₁) α s₂ = gridShiftIdx j α (s₁ + s₂) := by
  ext β; by_cases h : β = α
  · subst h; simp only [gridShiftIdx_apply_self, Int.cast_add]; ring
  · simp [h]

lemma gridShiftIdx_comm (j : Fin d → ZMod N) (α β : Fin d) (s₁ s₂ : ℤ) :
    gridShiftIdx (gridShiftIdx j α s₁) β s₂ = gridShiftIdx (gridShiftIdx j β s₂) α s₁ := by
  ext γ
  by_cases h1 : γ = α <;> by_cases h2 : γ = β
  · subst h1; subst h2; simp only [gridShiftIdx_apply_self]; ring
  · subst h1; simp [h2]
  · subst h2; simp [h1]
  · simp [h1, h2]

lemma gridShiftIdx_sub_add (j : Fin d → ZMod N) (α : Fin d) (s : ℤ) :
    gridShiftIdx (gridShiftIdx j α s) α (-s) = j := by
  rw [gridShiftIdx_add, add_neg_cancel, gridShiftIdx_zero]

lemma gridShiftIdx_one_eq_add_single (j : Fin d → ZMod N) (α : Fin d) :
    gridShiftIdx j α 1 = j + Pi.single α 1 := by
  ext β; by_cases h : β = α <;> simp [gridShiftIdx, h]

lemma gridShiftIdx_neg_one_eq_sub_single (j : Fin d → ZMod N) (α : Fin d) :
    gridShiftIdx j α (-1) = j - Pi.single α 1 := by
  ext β; by_cases h : β = α <;> simp [gridShiftIdx, h, sub_eq_add_neg]

/-- Equiv on `Fin d → ZMod N` given by shifting coordinate `α` by `s : ℤ`. -/
@[expose] def gridShiftEquiv (α : Fin d) (s : ℤ) :
    (Fin d → ZMod N) ≃ (Fin d → ZMod N) where
  toFun j := gridShiftIdx j α s
  invFun j := gridShiftIdx j α (-s)
  left_inv j := by dsimp only; exact gridShiftIdx_sub_add j α s
  right_inv j := by dsimp only; rw [gridShiftIdx_add, neg_add_cancel, gridShiftIdx_zero]

@[simp]
lemma gridShiftEquiv_apply (α : Fin d) (s : ℤ) (j : Fin d → ZMod N) :
    gridShiftEquiv (N := N) α s j = gridShiftIdx j α s := rfl

/-- Forward finite-difference operator $(D_\alpha^+ f)_{\mathbf{j}} =
(f_{\mathbf{j}+\mathbf{e}_\alpha} - f_{\mathbf{j}}) / \Delta x$. -/
@[expose] noncomputable def diffFwd (dx : ℝ) (α : Fin d) (f : (Fin d → ZMod N) → ℝ)
    (j : Fin d → ZMod N) : ℝ :=
  (f (gridShiftIdx j α 1) - f j) / dx

lemma diffFwd_def (dx : ℝ) (α : Fin d) (f : (Fin d → ZMod N) → ℝ) :
    diffFwd dx α f = fun j ↦ (f (gridShiftIdx j α 1) - f j) / dx := rfl

@[simp, grind =]
lemma diffFwd_apply (dx : ℝ) (α : Fin d) (f : (Fin d → ZMod N) → ℝ) (j : Fin d → ZMod N) :
    diffFwd dx α f j = (f (gridShiftIdx j α 1) - f j) / dx := rfl

/-- Backward finite-difference operator $(D_\alpha^- f)_{\mathbf{j}} =
(f_{\mathbf{j}} - f_{\mathbf{j}-\mathbf{e}_\alpha}) / \Delta x$. -/
@[expose] noncomputable def diffBwd (dx : ℝ) (α : Fin d) (f : (Fin d → ZMod N) → ℝ)
    (j : Fin d → ZMod N) : ℝ :=
  (f j - f (gridShiftIdx j α (-1))) / dx

lemma diffBwd_def (dx : ℝ) (α : Fin d) (f : (Fin d → ZMod N) → ℝ) :
    diffBwd dx α f = fun j ↦ (f j - f (gridShiftIdx j α (-1))) / dx := rfl

@[simp, grind =]
lemma diffBwd_apply (dx : ℝ) (α : Fin d) (f : (Fin d → ZMod N) → ℝ) (j : Fin d → ZMod N) :
    diffBwd dx α f j = (f j - f (gridShiftIdx j α (-1))) / dx := rfl

lemma diffBwd_eq_diffFwd_shift (dx : ℝ) (α : Fin d) (f : (Fin d → ZMod N) → ℝ)
    (j : Fin d → ZMod N) :
    diffBwd dx α f j = diffFwd dx α f (gridShiftIdx j α (-1)) := by
  simp only [diffBwd_apply, diffFwd_apply, gridShiftIdx_add, neg_add_cancel, gridShiftIdx_zero]

lemma diffFwd_eq_diffBwd_shift (dx : ℝ) (α : Fin d) (f : (Fin d → ZMod N) → ℝ)
    (j : Fin d → ZMod N) :
    diffFwd dx α f j = diffBwd dx α f (gridShiftIdx j α 1) := by
  simp only [diffFwd_apply, diffBwd_apply, gridShiftIdx_add, add_neg_cancel, gridShiftIdx_zero]

lemma diffFwd_add (dx : ℝ) (α : Fin d) (f g : (Fin d → ZMod N) → ℝ) (j : Fin d → ZMod N) :
    diffFwd dx α (f + g) j = diffFwd dx α f j + diffFwd dx α g j := by
  simp only [diffFwd_apply, Pi.add_apply]; ring

lemma diffFwd_sub (dx : ℝ) (α : Fin d) (f g : (Fin d → ZMod N) → ℝ) (j : Fin d → ZMod N) :
    diffFwd dx α (f - g) j = diffFwd dx α f j - diffFwd dx α g j := by
  simp only [diffFwd_apply, Pi.sub_apply]; ring

lemma diffFwd_smul (dx c : ℝ) (α : Fin d) (f : (Fin d → ZMod N) → ℝ) (j : Fin d → ZMod N) :
    diffFwd dx α (c • f) j = c * diffFwd dx α f j := by
  simp only [diffFwd_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma diffBwd_add (dx : ℝ) (α : Fin d) (f g : (Fin d → ZMod N) → ℝ) (j : Fin d → ZMod N) :
    diffBwd dx α (f + g) j = diffBwd dx α f j + diffBwd dx α g j := by
  simp only [diffBwd_apply, Pi.add_apply]; ring

lemma diffBwd_smul (dx c : ℝ) (α : Fin d) (f : (Fin d → ZMod N) → ℝ) (j : Fin d → ZMod N) :
    diffBwd dx α (c • f) j = c * diffBwd dx α f j := by
  simp only [diffBwd_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma diffFwd_neg (dx : ℝ) (α : Fin d) (f : (Fin d → ZMod N) → ℝ) (j : Fin d → ZMod N) :
    diffFwd dx α (-f) j = -diffFwd dx α f j := by
  simp only [diffFwd_apply, Pi.neg_apply]; ring

lemma diffFwd_const (dx c : ℝ) (α : Fin d) (j : Fin d → ZMod N) :
    diffFwd (N := N) dx α (fun _ ↦ c) j = 0 := by
  simp only [diffFwd_apply, sub_self, zero_div]

lemma diffBwd_sub (dx : ℝ) (α : Fin d) (f g : (Fin d → ZMod N) → ℝ) (j : Fin d → ZMod N) :
    diffBwd dx α (f - g) j = diffBwd dx α f j - diffBwd dx α g j := by
  simp only [diffBwd_apply, Pi.sub_apply]; ring

lemma diffBwd_neg (dx : ℝ) (α : Fin d) (f : (Fin d → ZMod N) → ℝ) (j : Fin d → ZMod N) :
    diffBwd dx α (-f) j = -diffBwd dx α f j := by
  simp only [diffBwd_apply, Pi.neg_apply]; ring

lemma diffBwd_const (dx c : ℝ) (α : Fin d) (j : Fin d → ZMod N) :
    diffBwd (N := N) dx α (fun _ ↦ c) j = 0 := by
  simp only [diffBwd_apply, sub_self, zero_div]

/-- Forward discrete gradient $(\nabla_h^+ f)_{\mathbf{j}} \in \mathbb{R}^d$ in
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def gradFwd (dx : ℝ) (f : (Fin d → ZMod N) → ℝ) (j : Fin d → ZMod N) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun α ↦ diffFwd dx α f j

lemma gradFwd_def (dx : ℝ) (f : (Fin d → ZMod N) → ℝ) :
    gradFwd dx f = fun j ↦ WithLp.toLp 2 fun α ↦ diffFwd dx α f j := rfl

@[simp, grind =]
lemma gradFwd_apply (dx : ℝ) (f : (Fin d → ZMod N) → ℝ) (j : Fin d → ZMod N) (α : Fin d) :
    gradFwd dx f j α = diffFwd dx α f j := rfl

lemma gradFwd_add (dx : ℝ) (f g : (Fin d → ZMod N) → ℝ) (j : Fin d → ZMod N) :
    gradFwd dx (f + g) j = gradFwd dx f j + gradFwd dx g j := by
  ext α
  change diffFwd dx α (f + g) j = diffFwd dx α f j + diffFwd dx α g j
  exact diffFwd_add dx α f g j

lemma gradFwd_smul (dx c : ℝ) (f : (Fin d → ZMod N) → ℝ) (j : Fin d → ZMod N) :
    gradFwd dx (c • f) j = c • gradFwd dx f j := by
  ext α
  change diffFwd dx α (c • f) j = c * diffFwd dx α f j
  exact diffFwd_smul dx c α f j

/-- Backward discrete gradient $(\nabla_h^- f)_{\mathbf{j}} \in \mathbb{R}^d$ in
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def gradBwd (dx : ℝ) (f : (Fin d → ZMod N) → ℝ) (j : Fin d → ZMod N) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun α ↦ diffBwd dx α f j

lemma gradBwd_def (dx : ℝ) (f : (Fin d → ZMod N) → ℝ) :
    gradBwd dx f = fun j ↦ WithLp.toLp 2 fun α ↦ diffBwd dx α f j := rfl

@[simp, grind =]
lemma gradBwd_apply (dx : ℝ) (f : (Fin d → ZMod N) → ℝ) (j : Fin d → ZMod N) (α : Fin d) :
    gradBwd dx f j α = diffBwd dx α f j := rfl

/-- Backward discrete divergence $(\nabla_h^- \cdot \mathbf{v})_{\mathbf{j}} =
\sum_{\alpha=1}^d (D_\alpha^- v^\alpha)_{\mathbf{j}}$. -/
@[expose] noncomputable def divBwd (dx : ℝ) (v : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d))
    (j : Fin d → ZMod N) : ℝ :=
  ∑ α : Fin d, diffBwd dx α (fun k ↦ v k α) j

lemma divBwd_def (dx : ℝ) (v : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)) :
    divBwd dx v = fun j ↦ ∑ α : Fin d, diffBwd dx α (fun k ↦ v k α) j := rfl

@[simp, grind =]
lemma divBwd_apply (dx : ℝ) (v : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d))
    (j : Fin d → ZMod N) :
    divBwd dx v j = ∑ α : Fin d, diffBwd dx α (fun k ↦ v k α) j := rfl

lemma divBwd_add (dx : ℝ) (u v : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d))
    (j : Fin d → ZMod N) :
    divBwd dx (u + v) j = divBwd dx u j + divBwd dx v j := by
  simp only [divBwd_apply, Pi.add_apply, PiLp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  exact diffBwd_add dx α (fun k ↦ u k α) (fun k ↦ v k α) j

lemma divBwd_smul (dx c : ℝ) (v : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d))
    (j : Fin d → ZMod N) :
    divBwd dx (c • v) j = c * divBwd dx v j := by
  simp only [divBwd_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  exact diffBwd_smul dx c α (fun k ↦ v k α) j

/-- Centered second-order discrete Laplacian $(\Delta_h f)_{\mathbf{j}} =
\sum_{\alpha=1}^d (D_\alpha^- D_\alpha^+ f)_{\mathbf{j}}$. -/
@[expose] noncomputable def laplacian (dx : ℝ) (f : (Fin d → ZMod N) → ℝ)
    (j : Fin d → ZMod N) : ℝ :=
  divBwd dx (gradFwd dx f) j

lemma laplacian_def (dx : ℝ) (f : (Fin d → ZMod N) → ℝ) :
    laplacian dx f = fun j ↦ divBwd dx (gradFwd dx f) j := rfl

@[simp, grind =]
lemma laplacian_apply (dx : ℝ) (f : (Fin d → ZMod N) → ℝ) (j : Fin d → ZMod N) :
    laplacian dx f j = ∑ α : Fin d, diffBwd dx α (diffFwd dx α f) j := rfl

lemma laplacian_eq_stencil (dx : ℝ) (f : (Fin d → ZMod N) → ℝ) (j : Fin d → ZMod N) :
    laplacian dx f j =
      ∑ α : Fin d,
        (f (gridShiftIdx j α 1) - 2 * f j + f (gridShiftIdx j α (-1))) / dx ^ 2 := by
  simp only [laplacian_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [diffBwd_apply, diffFwd_apply, gridShiftIdx_add, neg_add_cancel, gridShiftIdx_zero]
  ring

lemma laplacian_add (dx : ℝ) (f g : (Fin d → ZMod N) → ℝ) (j : Fin d → ZMod N) :
    laplacian dx (f + g) j = laplacian dx f j + laplacian dx g j := by
  simp only [laplacian_def]
  rw [show gradFwd dx (f + g) = gradFwd dx f + gradFwd dx g from funext (gradFwd_add dx f g)]
  exact divBwd_add dx (gradFwd dx f) (gradFwd dx g) j

lemma laplacian_smul (dx c : ℝ) (f : (Fin d → ZMod N) → ℝ) (j : Fin d → ZMod N) :
    laplacian dx (c • f) j = c * laplacian dx f j := by
  simp only [laplacian_def]
  rw [show gradFwd dx (c • f) = c • gradFwd dx f from funext (gradFwd_smul dx c f)]
  exact divBwd_smul dx c (gradFwd dx f) j

lemma laplacian_sub (dx : ℝ) (f g : (Fin d → ZMod N) → ℝ) (j : Fin d → ZMod N) :
    laplacian dx (f - g) j = laplacian dx f j - laplacian dx g j := by
  simp only [laplacian_eq_stencil, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ by ring

lemma laplacian_neg (dx : ℝ) (f : (Fin d → ZMod N) → ℝ) (j : Fin d → ZMod N) :
    laplacian dx (-f) j = -laplacian dx f j := by
  simpa only [neg_one_smul, neg_one_mul] using laplacian_smul dx (-1) f j

lemma laplacian_const (dx c : ℝ) (j : Fin d → ZMod N) :
    laplacian (d := d) (N := N) dx (fun _ ↦ c) j = 0 := by
  simp only [laplacian_eq_stencil]
  exact Finset.sum_eq_zero fun _ _ ↦ by ring

/-- Componentwise discrete Laplacian $(\Delta_h \mathbf{v})_{\mathbf{j}}$ of a vector-valued
grid function $\mathbf{v} : (\mathrm{Fin}\ d \to \mathrm{ZMod}\ N) \to \mathbb{R}^d$. -/
@[expose] noncomputable def vecLaplacian (dx : ℝ) (v : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d))
    (j : Fin d → ZMod N) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun β ↦ laplacian dx (fun k ↦ v k β) j

lemma vecLaplacian_def (dx : ℝ) (v : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)) :
    vecLaplacian dx v = fun j ↦ WithLp.toLp 2 fun β ↦ laplacian dx (fun k ↦ v k β) j := rfl

@[simp, grind =]
lemma vecLaplacian_apply (dx : ℝ) (v : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d))
    (j : Fin d → ZMod N) (β : Fin d) :
    vecLaplacian dx v j β = laplacian dx (fun k ↦ v k β) j := rfl

lemma vecLaplacian_add (dx : ℝ) (u v : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d))
    (j : Fin d → ZMod N) :
    vecLaplacian dx (u + v) j = vecLaplacian dx u j + vecLaplacian dx v j := by
  ext β
  simp only [vecLaplacian_apply, PiLp.add_apply, Pi.add_apply]
  exact laplacian_add dx (fun k ↦ u k β) (fun k ↦ v k β) j

lemma vecLaplacian_smul (dx c : ℝ) (v : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d))
    (j : Fin d → ZMod N) :
    vecLaplacian dx (c • v) j = c • vecLaplacian dx v j := by
  ext β
  simp only [vecLaplacian_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul]
  exact laplacian_smul dx c (fun k ↦ v k β) j

end Operators

/-! ### 2. Discrete $L^2_\Delta$ Inner Products and Norms -/

section InnerAndNorms

variable {d N : ℕ} [NeZero N]

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Discrete scalar $L^2_\Delta$ inner product
$\langle f, g \rangle_\Delta = \Delta x^d \sum_{\mathbf{j}} f_{\mathbf{j}} g_{\mathbf{j}}$,
forwarded to `NumericalAnalysis.DiscreteVariational.discreteInner` with cell weight
$\Delta x^d$. -/
noncomputable abbrev discreteInner (dx : ℝ) (f g : (Fin d → ZMod N) → ℝ) : ℝ :=
  DiscreteVariational.discreteInner (dx ^ d) f g

lemma discreteInner_def (dx : ℝ) (f g : (Fin d → ZMod N) → ℝ) :
    discreteInner dx f g = dx ^ d * ∑ j : Fin d → ZMod N, f j * g j := by
  simp only [discreteInner, DiscreteVariational.discreteInner_apply, ← Finset.sum_mul, mul_comm]

/-- Discrete vector $L^2_\Delta$ inner product
$\langle \mathbf{u}, \mathbf{v} \rangle_\Delta =
\Delta x^d \sum_{\mathbf{j}} \mathbf{u}_{\mathbf{j}} \cdot \mathbf{v}_{\mathbf{j}}$. -/
@[expose] noncomputable def discreteVecInner (dx : ℝ)
    (u v : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  dx ^ d * ∑ j : Fin d → ZMod N, ⟪u j, v j⟫

lemma discreteVecInner_def (dx : ℝ)
    (u v : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)) :
    discreteVecInner dx u v = dx ^ d * ∑ j : Fin d → ZMod N, ⟪u j, v j⟫ := rfl

lemma discreteVecInner_eq_sum_coord (dx : ℝ)
    (u v : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)) :
    discreteVecInner dx u v = ∑ β : Fin d, discreteInner dx (fun j ↦ u j β) (fun j ↦ v j β) := by
  simp only [discreteVecInner_def, discreteInner_def, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm ((v j).ofLp β) ((u j).ofLp β)

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Squared discrete $L^2_\Delta$ norm $\|f\|_{2,\Delta}^2 = \langle f, f \rangle_\Delta$,
forwarded to `NumericalAnalysis.DiscreteVariational.discreteNormSq` with cell weight
$\Delta x^d$. -/
noncomputable abbrev discreteNormSq (dx : ℝ) (f : (Fin d → ZMod N) → ℝ) : ℝ :=
  DiscreteVariational.discreteNormSq (dx ^ d) f

lemma discreteNormSq_def (dx : ℝ) (f : (Fin d → ZMod N) → ℝ) :
    discreteNormSq dx f = dx ^ d * ∑ j : Fin d → ZMod N, f j ^ 2 := by
  simp only [discreteNormSq, DiscreteVariational.discreteNormSq_apply, Finset.mul_sum, mul_comm]

lemma discreteInner_self (dx : ℝ) (f : (Fin d → ZMod N) → ℝ) :
    discreteInner dx f f = discreteNormSq dx f :=
  rfl

lemma discreteNormSq_nonneg {dx : ℝ} (hdx : 0 ≤ dx) (f : (Fin d → ZMod N) → ℝ) :
    0 ≤ discreteNormSq dx f :=
  DiscreteVariational.discreteNormSq_nonneg (pow_nonneg hdx d) f

/-- Squared discrete vector $L^2_\Delta$ norm
$\|\mathbf{v}\|_{2,\Delta}^2 = \Delta x^d \sum_{\mathbf{j}} |\mathbf{v}_{\mathbf{j}}|^2$. -/
@[expose] noncomputable def discreteVecNormSq (dx : ℝ)
    (v : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  dx ^ d * ∑ j : Fin d → ZMod N, ‖v j‖ ^ 2

lemma discreteVecNormSq_def (dx : ℝ) (v : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)) :
    discreteVecNormSq dx v = dx ^ d * ∑ j : Fin d → ZMod N, ‖v j‖ ^ 2 := rfl

lemma discreteVecInner_self (dx : ℝ) (v : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)) :
    discreteVecInner dx v v = discreteVecNormSq dx v := by
  simp only [discreteVecInner_def, discreteVecNormSq_def, real_inner_self_eq_norm_sq]

lemma discreteVecNormSq_eq_sum_coord (dx : ℝ)
    (v : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)) :
    discreteVecNormSq dx v = ∑ β : Fin d, discreteNormSq dx (fun j ↦ v j β) := by
  rw [← discreteVecInner_self, discreteVecInner_eq_sum_coord]
  exact Finset.sum_congr rfl fun β _ ↦ discreteInner_self dx (fun j ↦ v j β)

lemma discreteVecNormSq_nonneg {dx : ℝ} (hdx : 0 ≤ dx)
    (v : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ discreteVecNormSq dx v :=
  mul_nonneg (pow_nonneg hdx d) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Squared discrete $L^2_\Delta$ norm of the forward gradient $\|\nabla_h^+ f\|_{2,\Delta}^2$. -/
@[expose] noncomputable def discreteGradNormSq (dx : ℝ) (f : (Fin d → ZMod N) → ℝ) : ℝ :=
  discreteVecNormSq dx (gradFwd dx f)

lemma discreteGradNormSq_def (dx : ℝ) (f : (Fin d → ZMod N) → ℝ) :
    discreteGradNormSq dx f = discreteVecNormSq dx (gradFwd dx f) := rfl

lemma discreteGradNormSq_nonneg {dx : ℝ} (hdx : 0 ≤ dx) (f : (Fin d → ZMod N) → ℝ) :
    0 ≤ discreteGradNormSq dx f :=
  discreteVecNormSq_nonneg hdx (gradFwd dx f)

/-- Squared discrete $L^2_\Delta$ norm of the componentwise forward Jacobian
$\|\nabla_h^+ \mathbf{v}\|_{2,\Delta}^2 =
\sum_{\beta=1}^d \|\nabla_h^+ v^\beta\|_{2,\Delta}^2$. -/
@[expose] noncomputable def discreteVecGradNormSq (dx : ℝ)
    (v : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ β : Fin d, discreteGradNormSq dx (fun j ↦ v j β)

lemma discreteVecGradNormSq_def (dx : ℝ)
    (v : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)) :
    discreteVecGradNormSq dx v = ∑ β : Fin d, discreteGradNormSq dx (fun j ↦ v j β) := rfl

lemma discreteGradNormSq_eq_sum_diffFwd (dx : ℝ) (f : (Fin d → ZMod N) → ℝ) :
    discreteGradNormSq dx f = ∑ α : Fin d, discreteNormSq dx (diffFwd dx α f) := by
  rw [discreteGradNormSq_def, discreteVecNormSq_eq_sum_coord]
  simp only [gradFwd_apply]

lemma discreteGradNormSq_eq_sum_diffBwd (dx : ℝ) (f : (Fin d → ZMod N) → ℝ) :
    discreteGradNormSq dx f = ∑ α : Fin d, discreteNormSq dx (diffBwd dx α f) := by
  rw [discreteGradNormSq_eq_sum_diffFwd]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [discreteNormSq_def]
  congr 1
  refine Fintype.sum_equiv (gridShiftEquiv α 1) _ _ fun j ↦ ?_
  rw [gridShiftEquiv_apply, diffFwd_eq_diffBwd_shift]

/-- Discrete $L^\infty_\Delta$ norm $\|f\|_{\infty,\Delta} = \sup_{\mathbf{j}} |f_{\mathbf{j}}|$. -/
@[expose] noncomputable def discreteLinftyNorm (f : (Fin d → ZMod N) → ℝ) : ℝ :=
  Finset.univ.sup' ⟨fun _ ↦ 0, Finset.mem_univ _⟩ (fun j ↦ |f j|)

lemma discreteLinftyNorm_def (f : (Fin d → ZMod N) → ℝ) :
    discreteLinftyNorm f = Finset.univ.sup' ⟨fun _ ↦ 0, Finset.mem_univ _⟩ (fun j ↦ |f j|) := rfl

lemma abs_le_discreteLinftyNorm (f : (Fin d → ZMod N) → ℝ) (j : Fin d → ZMod N) :
    |f j| ≤ discreteLinftyNorm f :=
  Finset.le_sup' (fun j ↦ |f j|) (Finset.mem_univ j)

lemma discreteLinftyNorm_nonneg (f : (Fin d → ZMod N) → ℝ) :
    0 ≤ discreteLinftyNorm f :=
  (abs_nonneg (f 0)).trans (abs_le_discreteLinftyNorm f 0)

lemma discreteLinftyNorm_le_iff (f : (Fin d → ZMod N) → ℝ) (C : ℝ) :
    discreteLinftyNorm f ≤ C ↔ ∀ j, |f j| ≤ C :=
  ⟨fun h j ↦ (abs_le_discreteLinftyNorm f j).trans h,
   fun h ↦ Finset.sup'_le _ _ fun j _ ↦ h j⟩

end InnerAndNorms

/-! ### 3. Summation by Parts and Discrete Inverse Estimates -/

section SummationByParts

variable {d N : ℕ} [NeZero N]

private lemma sum_diffFwd_mul_eq_neg_sum_mul_diffBwd (dx : ℝ) (α : Fin d)
    (f g : (Fin d → ZMod N) → ℝ) :
    ∑ j : Fin d → ZMod N, diffFwd dx α f j * g j =
      - ∑ j : Fin d → ZMod N, f j * diffBwd dx α g j := by
  simp only [diffFwd_apply, diffBwd_apply]
  have hdiv1 : ∀ j : Fin d → ZMod N,
      (f (gridShiftIdx j α 1) - f j) / dx * g j =
        (f (gridShiftIdx j α 1) * g j - f j * g j) / dx := fun j ↦ by ring
  have hdiv2 : ∀ j : Fin d → ZMod N,
      f j * ((g j - g (gridShiftIdx j α (-1))) / dx) =
        (f j * g j - f j * g (gridShiftIdx j α (-1))) / dx := fun j ↦ by ring
  simp_rw [hdiv1, hdiv2, ← Finset.sum_div, Finset.sum_sub_distrib]
  have hshift :
      ∑ j : Fin d → ZMod N, f (gridShiftIdx j α 1) * g j =
        ∑ j : Fin d → ZMod N, f j * g (gridShiftIdx j α (-1)) := by
    refine Fintype.sum_equiv (gridShiftEquiv α 1) _ _ fun j ↦ ?_
    rw [gridShiftEquiv_apply, gridShiftIdx_sub_add]
  rw [hshift]
  ring

/-- Discrete directional summation by parts:
$\langle D_\alpha^+ f, g \rangle_\Delta = -\langle f, D_\alpha^- g \rangle_\Delta$. -/
theorem discreteInner_diffFwd_eq_neg_diffBwd (dx : ℝ) (α : Fin d)
    (f g : (Fin d → ZMod N) → ℝ) :
    discreteInner dx (diffFwd dx α f) g = -discreteInner dx f (diffBwd dx α g) := by
  simp only [discreteInner_def, sum_diffFwd_mul_eq_neg_sum_mul_diffBwd]
  ring

/-- Discrete integration by parts (SBP property):
$\langle \nabla_h^+ f, \mathbf{v} \rangle_\Delta =
-\langle f, \nabla_h^- \cdot \mathbf{v} \rangle_\Delta$. -/
theorem discreteInner_gradFwd_eq_neg_divBwd (dx : ℝ) (f : (Fin d → ZMod N) → ℝ)
    (v : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)) :
    discreteVecInner dx (gradFwd dx f) v = -discreteInner dx f (divBwd dx v) := by
  rw [discreteVecInner_eq_sum_coord]
  simp only [gradFwd_apply]
  simp_rw [discreteInner_diffFwd_eq_neg_diffBwd]
  simp only [discreteInner_def, divBwd_apply]
  calc
    ∑ α : Fin d, -(dx ^ d * ∑ j : Fin d → ZMod N, f j * diffBwd dx α (fun k ↦ v k α) j)
        = -(dx ^ d * ∑ α : Fin d, ∑ j : Fin d → ZMod N,
            f j * diffBwd dx α (fun k ↦ v k α) j) := by
          rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
    _ = -(dx ^ d * ∑ j : Fin d → ZMod N, ∑ α : Fin d,
          f j * diffBwd dx α (fun k ↦ v k α) j) := by
          rw [Finset.sum_comm]
    _ = -(dx ^ d * ∑ j : Fin d → ZMod N, f j * ∑ α : Fin d,
          diffBwd dx α (fun k ↦ v k α) j) := by
          congr 2
          exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm

/-- Equivalent form of discrete integration by parts:
$\langle \nabla_h^- \cdot \mathbf{v}, f \rangle_\Delta =
-\langle \mathbf{v}, \nabla_h^+ f \rangle_\Delta$. -/
theorem discreteInner_divBwd_eq_neg_gradFwd (dx : ℝ)
    (v : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)) (f : (Fin d → ZMod N) → ℝ) :
    discreteInner dx (divBwd dx v) f = -discreteVecInner dx v (gradFwd dx f) := by
  have hcomm1 : discreteInner dx (divBwd dx v) f = discreteInner dx f (divBwd dx v) :=
    DiscreteVariational.discreteInner_comm (dx ^ d) (divBwd dx v) f
  have hcomm2 : discreteVecInner dx v (gradFwd dx f) = discreteVecInner dx (gradFwd dx f) v := by
    simp only [discreteVecInner_def, real_inner_comm]
  rw [hcomm1, hcomm2, discreteInner_gradFwd_eq_neg_divBwd, neg_neg]

/-- Discrete conservation law: the periodic grid Laplacian sums to zero over the torus. -/
theorem sum_laplacian (dx : ℝ) (f : (Fin d → ZMod N) → ℝ) :
    ∑ j : Fin d → ZMod N, laplacian dx f j = 0 := by
  simp_rw [laplacian_eq_stencil]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  have h1 : ∑ j : Fin d → ZMod N, f (gridShiftIdx j α 1) = ∑ j : Fin d → ZMod N, f j :=
    Fintype.sum_equiv (gridShiftEquiv α 1) _ _ fun _ ↦ rfl
  have h2 : ∑ j : Fin d → ZMod N, f (gridShiftIdx j α (-1)) = ∑ j : Fin d → ZMod N, f j :=
    Fintype.sum_equiv (gridShiftEquiv α (-1)) _ _ fun _ ↦ rfl
  simp_rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    h1, h2]
  ring

/-- General discrete summation by parts for the periodic Laplacian:
$\langle \Delta_h f, g \rangle_\Delta =
-\sum_{\alpha=1}^d \langle D_\alpha^+ f, D_\alpha^+ g \rangle_\Delta$. -/
theorem discreteInner_laplacian_eq (dx : ℝ) (f g : (Fin d → ZMod N) → ℝ) :
    discreteInner dx (laplacian dx f) g =
      -∑ α : Fin d, discreteInner dx (diffFwd dx α f) (diffFwd dx α g) := by
  rw [laplacian_def, discreteInner_divBwd_eq_neg_gradFwd, discreteVecInner_eq_sum_coord]
  simp only [gradFwd_apply]

/-- Symmetry of `laplacian` with respect to `discreteInner`. -/
theorem discreteInner_laplacian_comm (dx : ℝ) (f g : (Fin d → ZMod N) → ℝ) :
    discreteInner dx (laplacian dx f) g = discreteInner dx f (laplacian dx g) := by
  rw [discreteInner_laplacian_eq,
    show discreteInner dx f (laplacian dx g) = discreteInner dx (laplacian dx g) f from
      DiscreteVariational.discreteInner_comm (dx ^ d) f (laplacian dx g),
    discreteInner_laplacian_eq]
  congr 1
  exact Finset.sum_congr rfl fun α _ ↦ DiscreteVariational.discreteInner_comm (dx ^ d) _ _

/-- Negative semidefiniteness of `laplacian` with respect to `discreteInner` for `0 ≤ dx`. -/
theorem discreteInner_laplacian_self_nonpos {dx : ℝ} (hdx : 0 ≤ dx)
    (f : (Fin d → ZMod N) → ℝ) :
    discreteInner dx (laplacian dx f) f ≤ 0 := by
  rw [discreteInner_laplacian_eq, neg_nonpos]
  exact Finset.sum_nonneg fun α _ ↦
    DiscreteVariational.discreteInner_self_nonneg (pow_nonneg hdx d) _

/-- Discrete Laplacian energy identity for scalar grid functions:
$\langle \Delta_h f, f \rangle_\Delta = -\|\nabla_h^+ f\|_{2,\Delta}^2$. -/
theorem discreteInner_laplacian_self (dx : ℝ) (f : (Fin d → ZMod N) → ℝ) :
    discreteInner dx (laplacian dx f) f = -discreteGradNormSq dx f := by
  rw [laplacian_def, discreteInner_divBwd_eq_neg_gradFwd, discreteVecInner_self,
    discreteGradNormSq_def]

/-- Discrete Laplacian energy identity for vector grid functions:
$\langle \Delta_h \mathbf{v}, \mathbf{v} \rangle_\Delta =
-\|\nabla_h^+ \mathbf{v}\|_{2,\Delta}^2$. -/
theorem discreteVecInner_laplacian_self (dx : ℝ)
    (v : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)) :
    discreteVecInner dx (vecLaplacian dx v) v = -discreteVecGradNormSq dx v := by
  rw [discreteVecInner_eq_sum_coord, discreteVecGradNormSq_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  exact discreteInner_laplacian_self dx (fun j ↦ v j β)

private lemma sq_sum_le_card_mul_sum_sq_fin {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    (∑ i : ι, a i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, a i ^ 2 := by
  simpa [Finset.card_univ] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := a)

/-- Elementary discrete divergence-gradient Cauchy--Schwarz bound:
$\|\nabla_h^- \cdot \mathbf{v}\|_{2,\Delta}^2 \le d\,\|\nabla_h^+ \mathbf{v}\|_{2,\Delta}^2$. -/
theorem discreteNormSq_divBwd_le {dx : ℝ} (hdx : 0 ≤ dx)
    (v : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)) :
    discreteNormSq dx (divBwd dx v) ≤ (d : ℝ) * discreteVecGradNormSq dx v := by
  simp only [discreteNormSq_def, divBwd_apply, discreteVecGradNormSq_def,
    discreteGradNormSq_eq_sum_diffBwd]
  have hsum_sq :
      ∑ j : Fin d → ZMod N, (∑ α : Fin d, diffBwd dx α (fun k ↦ v k α) j) ^ 2 ≤
        (d : ℝ) * ∑ β : Fin d, ∑ j : Fin d → ZMod N,
          diffBwd dx β (fun k ↦ v k β) j ^ 2 := by
    calc
      ∑ j : Fin d → ZMod N, (∑ α : Fin d, diffBwd dx α (fun k ↦ v k α) j) ^ 2
          ≤ ∑ j : Fin d → ZMod N,
              (d : ℝ) * ∑ α : Fin d, diffBwd dx α (fun k ↦ v k α) j ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            simpa [Fintype.card_fin] using
              sq_sum_le_card_mul_sum_sq_fin (fun α ↦ diffBwd dx α (fun k ↦ v k α) j)
      _ = (d : ℝ) * ∑ j : Fin d → ZMod N, ∑ α : Fin d, diffBwd dx α (fun k ↦ v k α) j ^ 2 := by
            rw [← Finset.mul_sum]
      _ = (d : ℝ) * ∑ α : Fin d, ∑ j : Fin d → ZMod N, diffBwd dx α (fun k ↦ v k α) j ^ 2 := by
            rw [Finset.sum_comm]
  have hstep :
      dx ^ d * ∑ j : Fin d → ZMod N, (∑ α : Fin d, diffBwd dx α (fun k ↦ v k α) j) ^ 2 ≤
        (d : ℝ) * ∑ β : Fin d, dx ^ d * ∑ j : Fin d → ZMod N,
          diffBwd dx β (fun k ↦ v k β) j ^ 2 := by
    calc
      dx ^ d * ∑ j : Fin d → ZMod N, (∑ α : Fin d, diffBwd dx α (fun k ↦ v k α) j) ^ 2
          ≤ dx ^ d * ((d : ℝ) * ∑ β : Fin d, ∑ j : Fin d → ZMod N,
              diffBwd dx β (fun k ↦ v k β) j ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_sq (pow_nonneg hdx d)
      _ = (d : ℝ) * ∑ β : Fin d, dx ^ d * ∑ j : Fin d → ZMod N,
            diffBwd dx β (fun k ↦ v k β) j ^ 2 := by
          rw [← Finset.mul_sum]; ring
  refine hstep.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d))
  refine Finset.sum_le_sum fun β _ ↦ ?_
  simpa only [discreteNormSq_def] using Finset.single_le_sum
    (fun α _ ↦ discreteNormSq_nonneg (N := N) hdx (diffBwd dx α (fun k ↦ v k β)))
    (Finset.mem_univ β)

/-- Sharp periodic discrete divergence-gradient bound without dimension factor:
$\|\nabla_h^- \cdot \mathbf{v}\|_{2,\Delta}^2 \le \|\nabla_h^+ \mathbf{v}\|_{2,\Delta}^2$. -/
theorem discreteNormSq_divBwd_le_sharp {dx : ℝ} (hdx : 0 ≤ dx)
    (v : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)) :
    discreteNormSq dx (divBwd dx v) ≤ discreteVecGradNormSq dx v := by
  have hsbp1' : ∀ α β : Fin d,
      discreteInner dx (diffBwd dx α (fun k ↦ v k α)) (diffBwd dx β (fun k ↦ v k β)) =
        discreteInner dx (diffFwd dx β (fun k ↦ v k α)) (diffFwd dx α (fun k ↦ v k β)) := by
    intro α β
    have h1 : discreteInner dx (diffBwd dx α (fun k ↦ v k α)) (diffBwd dx β (fun k ↦ v k β)) =
        -discreteInner dx (fun k ↦ v k β) (diffFwd dx β (diffBwd dx α (fun k ↦ v k α))) := by
      have hcomm1 := DiscreteVariational.discreteInner_comm (dx ^ d)
        (diffBwd dx α (fun k ↦ v k α)) (diffBwd dx β (fun k ↦ v k β))
      have h' := discreteInner_diffFwd_eq_neg_diffBwd dx β
        (diffBwd dx α (fun k ↦ v k α)) (fun k ↦ v k β)
      have hcomm2 := DiscreteVariational.discreteInner_comm (dx ^ d)
        (diffFwd dx β (diffBwd dx α (fun k ↦ v k α))) (fun k ↦ v k β)
      linarith
    have h2 : discreteInner dx (diffFwd dx β (fun k ↦ v k α)) (diffFwd dx α (fun k ↦ v k β)) =
        -discreteInner dx (fun k ↦ v k β) (diffBwd dx α (diffFwd dx β (fun k ↦ v k α))) := by
      have h' := discreteInner_diffFwd_eq_neg_diffBwd dx α
        (fun k ↦ v k β) (diffFwd dx β (fun k ↦ v k α))
      have hcomm' := DiscreteVariational.discreteInner_comm (dx ^ d)
        (diffFwd dx α (fun k ↦ v k β)) (diffFwd dx β (fun k ↦ v k α))
      linarith
    have hdiff : diffFwd dx β (diffBwd dx α fun k ↦ v k α) =
        diffBwd dx α (diffFwd dx β fun k ↦ v k α) := by
      ext j
      simp only [diffFwd_apply, diffBwd_apply, gridShiftIdx_comm]
      ring
    rw [h1, h2, hdiff]
  have hexp_div : discreteNormSq dx (divBwd dx v) =
      ∑ α : Fin d, ∑ β : Fin d,
        discreteInner dx (diffBwd dx α (fun k ↦ v k α)) (diffBwd dx β (fun k ↦ v k β)) := by
    simp only [discreteNormSq_def, divBwd_apply, sq, Finset.sum_mul, discreteInner_def,
      ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
  have hcurl : 0 ≤ ∑ α : Fin d, ∑ β : Fin d,
      discreteNormSq dx (fun k ↦ diffFwd dx β (fun m ↦ v m α) k -
        diffFwd dx α (fun m ↦ v m β) k) :=
    Finset.sum_nonneg fun α _ ↦
      Finset.sum_nonneg fun β _ ↦ discreteNormSq_nonneg hdx _
  have hid : ∑ α : Fin d, ∑ β : Fin d,
      discreteNormSq dx (fun k ↦ diffFwd dx β (fun m ↦ v m α) k -
        diffFwd dx α (fun m ↦ v m β) k) =
      2 * (discreteVecGradNormSq dx v - discreteNormSq dx (divBwd dx v)) := by
    rw [hexp_div]
    simp_rw [hsbp1']
    simp only [discreteNormSq_def, discreteInner_def, discreteVecGradNormSq_def,
      discreteGradNormSq_eq_sum_diffFwd]
    have hpair : ∀ α β : Fin d,
        dx ^ d * ∑ k : Fin d → ZMod N,
            (diffFwd dx β (fun m ↦ v m α) k - diffFwd dx α (fun m ↦ v m β) k) ^ 2 =
          dx ^ d * ∑ k : Fin d → ZMod N, diffFwd dx β (fun m ↦ v m α) k ^ 2 +
            dx ^ d * ∑ k : Fin d → ZMod N, diffFwd dx α (fun m ↦ v m β) k ^ 2 -
            2 * (dx ^ d * ∑ k : Fin d → ZMod N,
              diffFwd dx β (fun m ↦ v m α) k * diffFwd dx α (fun m ↦ v m β) k) := by
      intro α β
      have hsq : ∀ k : Fin d → ZMod N,
          (diffFwd dx β (fun m ↦ v m α) k - diffFwd dx α (fun m ↦ v m β) k) ^ 2 =
            diffFwd dx β (fun m ↦ v m α) k ^ 2 + diffFwd dx α (fun m ↦ v m β) k ^ 2 -
              2 * (diffFwd dx β (fun m ↦ v m α) k * diffFwd dx α (fun m ↦ v m β) k) :=
        fun k ↦ by ring
      simp_rw [hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    simp_rw [hpair, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hswap :
        (∑ α : Fin d, ∑ β : Fin d,
            ∑ k : Fin d → ZMod N, diffFwd dx α (fun m ↦ v m β) k ^ 2) =
          ∑ α : Fin d, ∑ β : Fin d,
            ∑ k : Fin d → ZMod N, diffFwd dx β (fun m ↦ v m α) k ^ 2 :=
      Finset.sum_comm
    rw [hswap]
    ring
  linarith

/-- Discrete inverse estimate for the scalar periodic Laplacian with $C_d = 4d$:
$\|\Delta_h f\|_{2,\Delta}^2 \le \frac{4d}{\Delta x^2} \|\nabla_h^+ f\|_{2,\Delta}^2$. -/
theorem discreteNormSq_laplacian_le {dx : ℝ} (hdx : 0 < dx)
    (f : (Fin d → ZMod N) → ℝ) :
    discreteNormSq dx (laplacian dx f) ≤ (4 * (d : ℝ) / dx ^ 2) * discreteGradNormSq dx f := by
  have h1 : ∀ j : Fin d → ZMod N, (laplacian dx f j) ^ 2 ≤
      (d : ℝ) * ∑ α : Fin d,
        ((diffFwd dx α f j - diffFwd dx α f (gridShiftIdx j α (-1))) / dx) ^ 2 := by
    intro j
    have hrew : laplacian dx f j =
        ∑ α : Fin d, (diffFwd dx α f j - diffFwd dx α f (gridShiftIdx j α (-1))) / dx := by
      simp only [laplacian_apply]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [diffBwd_apply, ← diffBwd_eq_diffFwd_shift, diffBwd_apply]
    rw [hrew]
    simpa [Fintype.card_fin] using
      sq_sum_le_card_mul_sum_sq_fin
        (fun α ↦ (diffFwd dx α f j - diffFwd dx α f (gridShiftIdx j α (-1))) / dx)
  have h2 : ∀ α : Fin d,
      ∑ j : Fin d → ZMod N,
        ((diffFwd dx α f j - diffFwd dx α f (gridShiftIdx j α (-1))) / dx) ^ 2 ≤
          (4 / dx ^ 2) * ∑ j : Fin d → ZMod N, diffFwd dx α f j ^ 2 := by
    intro α
    have hpt : ∀ j : Fin d → ZMod N,
        ((diffFwd dx α f j - diffFwd dx α f (gridShiftIdx j α (-1))) / dx) ^ 2 ≤
          (2 / dx ^ 2) * (diffFwd dx α f j ^ 2 + diffFwd dx α f (gridShiftIdx j α (-1)) ^ 2) := by
      intro j
      have hsq : (diffFwd dx α f j - diffFwd dx α f (gridShiftIdx j α (-1))) ^ 2 ≤
          2 * (diffFwd dx α f j ^ 2 + diffFwd dx α f (gridShiftIdx j α (-1)) ^ 2) := by
        nlinarith [sq_nonneg (diffFwd dx α f j + diffFwd dx α f (gridShiftIdx j α (-1)))]
      rw [div_pow]
      calc
        (diffFwd dx α f j - diffFwd dx α f (gridShiftIdx j α (-1))) ^ 2 / dx ^ 2
            ≤ (2 * (diffFwd dx α f j ^ 2 + diffFwd dx α f (gridShiftIdx j α (-1)) ^ 2)) /
                dx ^ 2 :=
              div_le_div_of_nonneg_right hsq (sq_nonneg dx)
        _ = (2 / dx ^ 2) * (diffFwd dx α f j ^ 2 + diffFwd dx α f (gridShiftIdx j α (-1)) ^ 2) :=
              by ring
    calc
      ∑ j : Fin d → ZMod N,
          ((diffFwd dx α f j - diffFwd dx α f (gridShiftIdx j α (-1))) / dx) ^ 2
          ≤ ∑ j : Fin d → ZMod N,
              (2 / dx ^ 2) *
                (diffFwd dx α f j ^ 2 + diffFwd dx α f (gridShiftIdx j α (-1)) ^ 2) :=
            Finset.sum_le_sum fun j _ ↦ hpt j
      _ = (2 / dx ^ 2) * ((∑ j : Fin d → ZMod N, diffFwd dx α f j ^ 2) +
            ∑ j : Fin d → ZMod N, diffFwd dx α f (gridShiftIdx j α (-1)) ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = (4 / dx ^ 2) * ∑ j : Fin d → ZMod N, diffFwd dx α f j ^ 2 := by
            have hshift :
                ∑ j : Fin d → ZMod N, diffFwd dx α f (gridShiftIdx j α (-1)) ^ 2 =
                  ∑ j : Fin d → ZMod N, diffFwd dx α f j ^ 2 :=
              Fintype.sum_equiv (gridShiftEquiv α (-1))
                (fun j ↦ diffFwd dx α f (gridShiftIdx j α (-1)) ^ 2)
                (fun j ↦ diffFwd dx α f j ^ 2)
                (fun _ ↦ rfl)
            rw [hshift]; ring
  calc
    discreteNormSq dx (laplacian dx f)
        = dx ^ d * ∑ j : Fin d → ZMod N, (laplacian dx f j) ^ 2 :=
          discreteNormSq_def dx (laplacian dx f)
    _ ≤ dx ^ d * ∑ j : Fin d → ZMod N, (d : ℝ) * ∑ α : Fin d,
          ((diffFwd dx α f j - diffFwd dx α f (gridShiftIdx j α (-1))) / dx) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ h1 j) (pow_nonneg hdx.le d)
    _ = dx ^ d * (d : ℝ) * ∑ α : Fin d, ∑ j : Fin d → ZMod N,
          ((diffFwd dx α f j - diffFwd dx α f (gridShiftIdx j α (-1))) / dx) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]; ring
    _ ≤ dx ^ d * (d : ℝ) * ∑ α : Fin d, (4 / dx ^ 2) *
          ∑ j : Fin d → ZMod N, diffFwd dx α f j ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ ↦ h2 α)
          (mul_nonneg (pow_nonneg hdx.le d) (Nat.cast_nonneg d))
    _ = (4 * (d : ℝ) / dx ^ 2) * discreteGradNormSq dx f := by
        rw [discreteGradNormSq_eq_sum_diffFwd]
        simp only [discreteNormSq_def, ← Finset.mul_sum]
        ring

/-- Discrete inverse estimate for the vector periodic Laplacian with $C_d = 4d$:
$\|\Delta_h \mathbf{v}\|_{2,\Delta}^2 \le
\frac{4d}{\Delta x^2} \|\nabla_h^+ \mathbf{v}\|_{2,\Delta}^2$. -/
theorem discreteVecNormSq_laplacian_le {dx : ℝ} (hdx : 0 < dx)
    (v : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)) :
    discreteVecNormSq dx (vecLaplacian dx v) ≤
      (4 * (d : ℝ) / dx ^ 2) * discreteVecGradNormSq dx v := by
  rw [discreteVecNormSq_eq_sum_coord, discreteVecGradNormSq_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun β _ ↦ ?_
  exact discreteNormSq_laplacian_le hdx (fun j ↦ v j β)

end SummationByParts

/-! ### 4. Periodic Discrete Laplacian Matrix and Implicit Invertibility -/

section MatrixRep

/-- Explicit `(Fin d → ZMod N) × (Fin d → ZMod N)` matrix representing the discrete
Laplacian $\Delta_h$ on the periodic grid (`laplacianMatrix dx *ᵥ f = laplacian dx f`). -/
@[expose] noncomputable def laplacianMatrix {d N : ℕ} (dx : ℝ) :
    Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ :=
  Matrix.of fun j k ↦
    ∑ α : Fin d,
      ((if k = gridShiftIdx j α 1 then (1 : ℝ) else 0) - 2 * (if k = j then 1 else 0) +
        (if k = gridShiftIdx j α (-1) then 1 else 0)) / dx ^ 2

lemma laplacianMatrix_def {d N : ℕ} (dx : ℝ) :
    laplacianMatrix (d := d) (N := N) dx =
      Matrix.of fun j k ↦
        ∑ α : Fin d,
          ((if k = gridShiftIdx j α 1 then (1 : ℝ) else 0) - 2 * (if k = j then 1 else 0) +
            (if k = gridShiftIdx j α (-1) then 1 else 0)) / dx ^ 2 := rfl

@[simp, grind =]
lemma laplacianMatrix_apply {d N : ℕ} (dx : ℝ) (j k : Fin d → ZMod N) :
    laplacianMatrix (d := d) (N := N) dx j k =
      ∑ α : Fin d,
        ((if k = gridShiftIdx j α 1 then (1 : ℝ) else 0) - 2 * (if k = j then 1 else 0) +
          (if k = gridShiftIdx j α (-1) then 1 else 0)) / dx ^ 2 := rfl

/-- Symmetry of the periodic discrete Laplacian matrix `laplacianMatrix dx`. -/
theorem laplacianMatrix_isSymm {d N : ℕ} (dx : ℝ) :
    (laplacianMatrix (d := d) (N := N) dx).IsSymm := by
  ext j k
  simp only [Matrix.transpose_apply, laplacianMatrix_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have h1 : (j = gridShiftIdx k α 1) ↔ (k = gridShiftIdx j α (-1)) :=
    ⟨fun h ↦ by rw [h, gridShiftIdx_add, add_neg_cancel, gridShiftIdx_zero],
     fun h ↦ by rw [h, gridShiftIdx_add, neg_add_cancel, gridShiftIdx_zero]⟩
  have h2 : (j = gridShiftIdx k α (-1)) ↔ (k = gridShiftIdx j α 1) :=
    ⟨fun h ↦ by rw [h, gridShiftIdx_add, neg_add_cancel, gridShiftIdx_zero],
     fun h ↦ by rw [h, gridShiftIdx_add, add_neg_cancel, gridShiftIdx_zero]⟩
  have h0 : (j = k) ↔ (k = j) := eq_comm
  simp only [h1, h2, h0]
  ring

variable {d N : ℕ} [NeZero N]

/-- `laplacianMatrix dx *ᵥ f = laplacian dx f` pointwise for every scalar grid function `f`. -/
theorem laplacianMatrix_mulVec (dx : ℝ) (f : (Fin d → ZMod N) → ℝ) :
    laplacianMatrix (d := d) (N := N) dx *ᵥ f = laplacian dx f := by
  ext j
  rw [Matrix.mulVec, dotProduct, laplacian_eq_stencil]
  simp only [laplacianMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hterm : ∀ k : Fin d → ZMod N,
      ((if k = gridShiftIdx j α 1 then (1 : ℝ) else 0) - 2 * (if k = j then 1 else 0) +
        (if k = gridShiftIdx j α (-1) then 1 else 0)) / dx ^ 2 * f k =
      ((if k = gridShiftIdx j α 1 then f k else 0) - 2 * (if k = j then f k else 0) +
        (if k = gridShiftIdx j α (-1) then f k else 0)) / dx ^ 2 := by
    intro k; split_ifs <;> ring
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The negative discrete Laplacian matrix `-laplacianMatrix dx` is positive semidefinite. -/
theorem posSemidef_neg_laplacianMatrix {dx : ℝ} (hdx : 0 < dx) :
    (-laplacianMatrix (d := d) (N := N) dx).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_neg, (laplacianMatrix_isSymm (d := d) (N := N) dx).eq]
  · intro x
    rw [Matrix.neg_mulVec, dotProduct_neg, laplacianMatrix_mulVec, star_trivial]
    have hdx_pow_pos : 0 < dx ^ d := pow_pos hdx d
    have h1 : dx ^ d * (dotProduct x (laplacian dx x)) =
        discreteInner dx (laplacian dx x) x := by
      change dx ^ d * (dotProduct x (laplacian dx x)) =
        DiscreteVariational.discreteInner (dx ^ d) (laplacian dx x) x
      rw [DiscreteVariational.discreteInner_comm,
        DiscreteVariational.discreteInner_eq_dotProduct_mul, mul_comm]
    rw [discreteInner_laplacian_self] at h1
    have hnn := discreteGradNormSq_nonneg hdx.le x
    nlinarith

/-- For every `α ≥ 0` and `dx > 0`, the shifted implicit operator
`1 - α • laplacianMatrix dx` is symmetric positive definite (hence invertible). -/
theorem posDef_one_sub_smul_laplacianMatrix {dx α : ℝ} (hdx : 0 < dx) (hα : 0 ≤ α) :
    (1 - α • laplacianMatrix (d := d) (N := N) dx).PosDef := by
  have heq : (1 - α • laplacianMatrix (d := d) (N := N) dx) =
      1 + α • (-laplacianMatrix (d := d) (N := N) dx) := by
    simp [sub_eq_add_neg, smul_neg]
  rw [heq]
  exact Matrix.PosDef.one.add_posSemidef ((posSemidef_neg_laplacianMatrix hdx).smul hα)

end MatrixRep

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- In 1D on a 2-point periodic grid (`d = 1, N = 2, Δx = 1`), the alternating function
`f j = (-1)^(j 0)` attains exact equality in the discrete inverse estimate
`discreteNormSq_laplacian_le` with `C_1 = 4`. -/
theorem periodicGrid_inverse_sharpness_1d :
    let f : (Fin 1 → ZMod 2) → ℝ := fun j ↦ if j 0 = 0 then 1 else -1
    discreteNormSq (1 : ℝ) (laplacian (1 : ℝ) f) =
      (4 * ((1 : ℕ) : ℝ) / (1 : ℝ) ^ 2) * discreteGradNormSq (1 : ℝ) f ∧
    0 < discreteGradNormSq (1 : ℝ) f := by
  have : Fact (1 < 2) := ⟨by decide⟩
  let f : (Fin 1 → ZMod 2) → ℝ := fun j ↦ if j 0 = 0 then 1 else -1
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z ↦ by
    fin_cases z <;> [left; right] <;> rfl
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h0ne1 : (1 : ZMod 2) ≠ 0 := by decide
  have h1 : laplacian (1 : ℝ) f = fun j ↦ -4 * f j := by
    ext j
    have hj : j = (fun _ ↦ 0) ∨ j = (fun _ ↦ 1) := by
      rcases hz2 (j 0) with h0 | h1
      · left; ext a; fin_cases a; exact h0
      · right; ext a; fin_cases a; exact h1
    rcases hj with rfl | rfl
    · simp only [f, laplacian_eq_stencil, gridShiftIdx, Function.update_self, Fin.sum_univ_one,
        one_pow, div_one, Int.cast_one, Int.cast_neg, zero_add, h0ne1, ↓reduceIte,
        show (0 : ZMod 2) + -(1 : ZMod 2) = 1 from by decide]
      norm_num
    · simp only [f, laplacian_eq_stencil, gridShiftIdx, Function.update_self, Fin.sum_univ_one,
        one_pow, div_one, h0ne1, ↓reduceIte, Int.cast_one, Int.cast_neg,
        show (1 : ZMod 2) + -(1 : ZMod 2) = 0 from by decide, h11]
      norm_num
  let e : Bool ≃ (Fin 1 → ZMod 2) :=
    { toFun := fun b _ ↦ if b then 1 else 0
      invFun := fun j ↦ decide (j 0 = 1)
      left_inv := fun b ↦ by cases b <;> decide
      right_inv := fun j ↦ by
        ext a; fin_cases a
        rcases hz2 (j 0) with h | h <;> simp [h] }
  have heT : e true = fun _ ↦ 1 := rfl
  have heF : e false = fun _ ↦ 0 := rfl
  have hgrad : discreteGradNormSq (1 : ℝ) f = 8 := by
    simp only [discreteGradNormSq_eq_sum_diffFwd, discreteNormSq_def, diffFwd_apply,
      Fin.sum_univ_one, one_pow, one_mul, div_one]
    have hsum : (∑ j : Fin 1 → ZMod 2, (f (gridShiftIdx j 0 1) - f j) ^ 2) =
        ((f (gridShiftIdx (fun _ ↦ 0) 0 1) - f (fun _ ↦ 0)) ^ 2 +
          (f (gridShiftIdx (fun _ ↦ 1) 0 1) - f (fun _ ↦ 1)) ^ 2) := by
      rw [← Fintype.sum_equiv e (fun b ↦ (f (gridShiftIdx (e b) 0 1) - f (e b)) ^ 2)
        (fun j ↦ (f (gridShiftIdx j 0 1) - f j) ^ 2) (fun _ ↦ rfl)]
      rw [Fintype.sum_bool, heT, heF]
      ring
    rw [hsum]
    simp only [f, gridShiftIdx, Function.update_self, Int.cast_one, zero_add, h11, h0ne1,
      ↓reduceIte]
    norm_num
  have hlap : discreteNormSq (1 : ℝ) (laplacian (1 : ℝ) f) = 32 := by
    rw [h1]
    simp only [discreteNormSq_def, one_pow, one_mul]
    have hsum : (∑ j : Fin 1 → ZMod 2, (-4 * f j) ^ 2) =
        (-4 * f (fun _ ↦ 0)) ^ 2 + (-4 * f (fun _ ↦ 1)) ^ 2 := by
      rw [← Fintype.sum_equiv e (fun b ↦ (-4 * f (e b)) ^ 2)
        (fun j ↦ (-4 * f j) ^ 2) (fun _ ↦ rfl)]
      rw [Fintype.sum_bool, heT, heF]
      ring
    rw [hsum]
    simp only [f, h0ne1, ↓reduceIte]
    norm_num
  dsimp only
  rw [hlap, hgrad]
  norm_num

/-- In 2D on `(Fin 2 → ZMod 2)` with `Δx = 1`, `1 - laplacianMatrix 1` is positive definite
while `laplacianMatrix 1` is not positive definite (annihilated by constants). -/
theorem posDef_one_sub_laplacianMatrix_2d_two :
    (1 - (1 : ℝ) • laplacianMatrix (d := 2) (N := 2) 1).PosDef ∧
      laplacianMatrix (d := 2) (N := 2) 1 *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  refine ⟨posDef_one_sub_smul_laplacianMatrix (d := 2) (N := 2) zero_lt_one (by norm_num), ?_⟩
  rw [laplacianMatrix_mulVec]
  ext j
  simp only [Pi.zero_apply]
  rw [laplacian_eq_stencil]
  simp only [one_pow, div_one]
  ring_nf

/-- Concrete 2D periodic grid instance `d = 2, N = 4, dx = 1/2`. -/
@[expose] noncomputable def witnessPeriodicGrid2D : PeriodicDiffGrid 2 4 where
  dim_pos := by decide
  npts_pos := by decide
  dx := 1 / 2
  dx_pos := by norm_num

end Witnesses

end NumericalAnalysis
