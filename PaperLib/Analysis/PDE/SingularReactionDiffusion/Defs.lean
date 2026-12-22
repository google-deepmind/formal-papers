/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.PDE.ClassicalSolution

import PaperLib.Analysis.PDE.EllipticAnalytic.ConcentricH2
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-!
# Singularly Perturbed Planar Reaction-Diffusion Foundations

Foundations under standard Lean axioms for singularly perturbed planar reaction-diffusion
boundary-value problems $-\varepsilon^2 \Delta u + b u = f$ in $\Omega \subset \mathbb{R}^2$,
$u = 0$ on $\partial\Omega$:

1. **Planar coordinate derivatives and differential operators**: `planarPartialX`,
   `planarPartialY`, `planarIteratedPartial`, `planarLaplacian`, `reactionDiffusionOp2D`,
   `SatisfiesReactionDiffusionPDE2D`, `SatisfiesPlanarDirichletBC`, and
   `SatisfiesReactionDiffusionBVP2D`, together with compact-set real-analytic Cauchy factorial
   bounds `exists_planarIteratedPartial_factorial_bound_of_isCompact`.
2. **Real-analytic bounded planar domains and inward boundary collar charts**:
   `IsAnalyticBoundedDomain2D`, the global sublevel criterion
   `isAnalyticBoundedDomain2D_of_sublevel`, axis-aligned ellipses and disks
   (`isAnalyticBoundedDomain2D_ellipse`, `isAnalyticBoundedDomain2D_unitDisk`), and inward normal
   collar coordinates `boundaryCollarMap2D` / `IsBoundaryCollarChart2D`.
3. **Real-analytic reaction-diffusion data, canonical `TauCeti.W1p0` weak solvability, and
   classical uniqueness**: `IsAnalyticReactionDiffusion2D`, isometric Euclidean-plane bridge
   `eucTwoToProd` / `prodToEucTwo` / `planarEucSet` / `planarOpensOfOpen`, weak formulation
   `IsWeakReactionDiffusionDirichlet2D` over `TauCeti.W1p0`, Lax--Milgram existence and uniqueness
   `existsUnique_isWeakReactionDiffusionDirichlet2D`, classical maximum-principle uniqueness
   `eq_on_closure_of_satisfiesReactionDiffusionBVP2D`, and weak--classical consistency
   `exists_w1p0_ae_eq_of_satisfiesReactionDiffusionBVP2D`.

## Main definitions

* `PaperLib.PDE.planarPartialX`, `PaperLib.PDE.planarPartialY`,
  `PaperLib.PDE.planarIteratedPartial`, `PaperLib.PDE.planarLaplacian`,
  `PaperLib.PDE.reactionDiffusionOp2D`
* `PaperLib.PDE.SatisfiesReactionDiffusionPDE2D`, `PaperLib.PDE.SatisfiesPlanarDirichletBC`,
  `PaperLib.PDE.SatisfiesReactionDiffusionBVP2D`
* `PaperLib.PDE.IsAnalyticBoundedDomain2D`, `PaperLib.PDE.boundaryCollarMap2D`,
  `PaperLib.PDE.IsBoundaryCollarChart2D`, `PaperLib.PDE.IsAnalyticReactionDiffusion2D`
* `PaperLib.PDE.eucTwoToProd`, `PaperLib.PDE.prodToEucTwo`, `PaperLib.PDE.eucTwoEquivProd`,
  `PaperLib.PDE.planarEucSet`, `PaperLib.PDE.planarOpensOfOpen`, `PaperLib.PDE.PlanarL2`,
  `PaperLib.PDE.PlanarH10`, `PaperLib.PDE.PlanarH10AeEq`,
  `PaperLib.PDE.IsWeakReactionDiffusionDirichlet2D`

## Main results

* `PaperLib.PDE.exists_planarIteratedPartial_factorial_bound_of_isCompact`
* `PaperLib.PDE.isAnalyticBoundedDomain2D_of_sublevel`,
  `PaperLib.PDE.isAnalyticBoundedDomain2D_ellipse`,
  `PaperLib.PDE.isAnalyticBoundedDomain2D_unitDisk`
* `PaperLib.PDE.isAnalyticReactionDiffusion2D_const`
* `PaperLib.PDE.existsUnique_isWeakReactionDiffusionDirichlet2D`,
  `PaperLib.PDE.eq_on_closure_of_satisfiesReactionDiffusionBVP2D`,
  `PaperLib.PDE.exists_w1p0_ae_eq_of_satisfiesReactionDiffusionBVP2D`

## References

* J. M. Melenk and C. Schwab, *hp FEM for reaction-diffusion equations I: Robust exponential
  convergence*, SIAM J. Numer. Anal. **35** (1998), no. 4, 1520--1557,
  DOI: `10.1137/S0036142997317602`.
* J. M. Melenk, *hp-Finite Element Methods for Singular Perturbations*, Lecture Notes in
  Mathematics, vol. 1796, Springer, 2002, ISBN: `978-3-540-44201-1`, DOI: `10.1007/b84212`.

## Tags

singular perturbation, reaction-diffusion, analytic domain, boundary collar, weak solution
-/

public section

noncomputable section

namespace PaperLib.PDE

open InnerProductSpace Laplacian TauCeti _root_.TauCeti.PDE
open _root_.MeasureTheory Metric Set Filter TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Topology

/-! ### 1. Planar Coordinate Derivatives, Reaction-Diffusion Operator, and Cauchy Bounds -/

section PlanarOperators

/-- First coordinate partial derivative $\partial_x u(x, y)$. -/
@[expose]
def planarPartialX (u : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun t ↦ u (t, y)) x

/-- Second coordinate partial derivative $\partial_y u(x, y)$. -/
@[expose]
def planarPartialY (u : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun t ↦ u (x, t)) y

/-- Iterated coordinate partial derivative $\partial_x^{\alpha_1} \partial_y^{\alpha_2} u(x, y)$. -/
@[expose]
def planarIteratedPartial (α₁ α₂ : ℕ) (u : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  iteratedDeriv α₁ (fun s ↦ iteratedDeriv α₂ (fun t ↦ u (s, t)) y) x

/-- Planar Laplacian $\Delta u(x, y) = \partial_x^2 u(x, y) + \partial_y^2 u(x, y)$. -/
@[expose]
def planarLaplacian (u : ℝ × ℝ → ℝ) (pt : ℝ × ℝ) : ℝ :=
  planarIteratedPartial 2 0 u pt.1 pt.2 + planarIteratedPartial 0 2 u pt.1 pt.2

/-- Singularly perturbed planar reaction-diffusion operator
$(-\varepsilon^2 \Delta u + b u)(x, y)$. -/
@[expose]
def reactionDiffusionOp2D (ε : ℝ) (b u : ℝ × ℝ → ℝ) (pt : ℝ × ℝ) : ℝ :=
  -ε ^ 2 * planarLaplacian u pt + b pt * u pt

/-- Classical pointwise PDE $-\varepsilon^2 \Delta u + b u = f$ on $\Omega \subset \mathbb{R}^2$. -/
@[expose]
def SatisfiesReactionDiffusionPDE2D (Ω : Set (ℝ × ℝ)) (ε : ℝ) (b f u : ℝ × ℝ → ℝ) : Prop :=
  ∀ pt ∈ Ω, reactionDiffusionOp2D ε b u pt = f pt

/-- Classical homogeneous Dirichlet boundary condition $u = 0$ on $\partial\Omega$. -/
@[expose]
def SatisfiesPlanarDirichletBC (Ω : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) : Prop :=
  ∀ pt ∈ frontier Ω, u pt = 0

/-- Classical homogeneous Dirichlet boundary-value problem
$-\varepsilon^2 \Delta u + b u = f$ in $\Omega$, $u = 0$ on $\partial\Omega$. -/
@[expose]
def SatisfiesReactionDiffusionBVP2D (Ω : Set (ℝ × ℝ)) (ε : ℝ) (b f u : ℝ × ℝ → ℝ) : Prop :=
  SatisfiesReactionDiffusionPDE2D Ω ε b f u ∧ SatisfiesPlanarDirichletBC Ω u

section PlanarOperatorsAPI

variable (Ω : Set (ℝ × ℝ)) (ε c : ℝ) (b f u : ℝ × ℝ → ℝ) (x y : ℝ) (pt : ℝ × ℝ)

lemma planarPartialX_def : planarPartialX u x y = deriv (fun t ↦ u (t, y)) x := rfl

lemma planarPartialY_def : planarPartialY u x y = deriv (fun t ↦ u (x, t)) y := rfl

lemma planarIteratedPartial_def (α₁ α₂ : ℕ) :
    planarIteratedPartial α₁ α₂ u x y =
      iteratedDeriv α₁ (fun s ↦ iteratedDeriv α₂ (fun t ↦ u (s, t)) y) x := rfl

lemma planarLaplacian_def :
    planarLaplacian u pt =
      planarIteratedPartial 2 0 u pt.1 pt.2 + planarIteratedPartial 0 2 u pt.1 pt.2 := rfl

lemma reactionDiffusionOp2D_def :
    reactionDiffusionOp2D ε b u pt = -ε ^ 2 * planarLaplacian u pt + b pt * u pt := rfl

lemma satisfiesReactionDiffusionPDE2D_iff :
    SatisfiesReactionDiffusionPDE2D Ω ε b f u ↔
      ∀ p ∈ Ω, reactionDiffusionOp2D ε b u p = f p := Iff.rfl

lemma satisfiesPlanarDirichletBC_iff :
    SatisfiesPlanarDirichletBC Ω u ↔ ∀ p ∈ frontier Ω, u p = 0 := Iff.rfl

lemma satisfiesReactionDiffusionBVP2D_iff :
    SatisfiesReactionDiffusionBVP2D Ω ε b f u ↔
      SatisfiesReactionDiffusionPDE2D Ω ε b f u ∧ SatisfiesPlanarDirichletBC Ω u := Iff.rfl

@[simp] lemma planarIteratedPartial_zero_zero : planarIteratedPartial 0 0 u x y = u (x, y) := by
  simp [planarIteratedPartial]

@[simp] lemma planarIteratedPartial_one_zero :
    planarIteratedPartial 1 0 u x y = planarPartialX u x y := by
  simp [planarIteratedPartial, planarPartialX]

@[simp] lemma planarIteratedPartial_zero_one :
    planarIteratedPartial 0 1 u x y = planarPartialY u x y := by
  simp [planarIteratedPartial, planarPartialY]

@[simp] lemma planarPartialX_const : planarPartialX (fun _ ↦ c) x y = 0 := by
  simp [planarPartialX]

@[simp] lemma planarPartialY_const : planarPartialY (fun _ ↦ c) x y = 0 := by
  simp [planarPartialY]

lemma planarIteratedPartial_const (α₁ α₂ : ℕ) :
    planarIteratedPartial α₁ α₂ (fun _ ↦ c) x y = if α₁ = 0 ∧ α₂ = 0 then c else 0 := by
  rw [planarIteratedPartial_def]
  rcases α₂ with _ | k₂
  · rcases α₁ with _ | k₁ <;> simp [iteratedDeriv_succ']
  · simp [show (fun _ : ℝ ↦ iteratedDeriv (k₂ + 1) (fun _ : ℝ ↦ c) y) = 0 from
      funext fun _ ↦ by rw [iteratedDeriv_succ']; simp]

@[simp] lemma planarLaplacian_const : planarLaplacian (fun _ ↦ c) pt = 0 := by
  simp [planarLaplacian_def, planarIteratedPartial_const]

@[simp] lemma reactionDiffusionOp2D_zero :
    reactionDiffusionOp2D ε b (fun _ ↦ 0) pt = 0 := by
  simp [reactionDiffusionOp2D_def]

end PlanarOperatorsAPI

private lemma nat_le_top_enat (k : ℕ) : (k : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by simp

private def dirDerivPlanar (v : ℝ × ℝ) (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ g p v

private lemma contDiff_dirDerivPlanar (v : ℝ × ℝ) {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (dirDerivPlanar v g) :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hg.fderiv_right (by simp))

private lemma norm_iteratedFDeriv_dirDerivPlanar_le {v : ℝ × ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (k : ℕ) (p : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ k (dirDerivPlanar v g) p‖ ≤ ‖v‖ * ‖iteratedFDeriv ℝ (k + 1) g p‖ := by
  let L : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hL : ‖L‖ ≤ ‖v‖ := ContinuousLinearMap.opNorm_le_bound L (norm_nonneg v) fun f ↦ by
    simpa [L, mul_comm] using f.le_opNorm v
  have h1 : ‖iteratedFDeriv ℝ k (L ∘ fderiv ℝ g) p‖ ≤
      ‖L‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ g) p‖ :=
    L.norm_iteratedFDeriv_comp_left ((hg.fderiv_right (by simp)).contDiffAt) (nat_le_top_enat k)
  rw [norm_iteratedFDeriv_fderiv] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))

private lemma contDiff_iterate_dirDerivPlanar (v : ℝ × ℝ) (m : ℕ) {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) : ContDiff ℝ (⊤ : ℕ∞) ((dirDerivPlanar v)^[m] g) := by
  induction m generalizing g with
  | zero => exact hg
  | succ m ih => simpa [Function.iterate_succ_apply] using ih (contDiff_dirDerivPlanar v hg)

private lemma norm_iteratedFDeriv_iterate_dirDerivPlanar_le {v : ℝ × ℝ} (hv : ‖v‖ ≤ 1) (m : ℕ)
    {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (k : ℕ) (p : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ k ((dirDerivPlanar v)^[m] g) p‖ ≤ ‖iteratedFDeriv ℝ (k + m) g p‖ := by
  induction m generalizing g k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    calc ‖iteratedFDeriv ℝ k ((dirDerivPlanar v)^[m] (dirDerivPlanar v g)) p‖
        ≤ ‖iteratedFDeriv ℝ (k + m) (dirDerivPlanar v g) p‖ :=
          ih (contDiff_dirDerivPlanar v hg) k
      _ ≤ ‖v‖ * ‖iteratedFDeriv ℝ (k + m + 1) g p‖ :=
          norm_iteratedFDeriv_dirDerivPlanar_le hg (k + m) p
      _ ≤ 1 * ‖iteratedFDeriv ℝ (k + m + 1) g p‖ :=
          mul_le_mul_of_nonneg_right hv (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ (k + (m + 1)) g p‖ := by rw [one_mul, Nat.add_assoc]

private lemma iteratedDeriv_snd_eq_iterate_dirDerivPlanar (m : ℕ) {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x y : ℝ) :
    iteratedDeriv m (fun t ↦ g (x, t)) y = ((dirDerivPlanar (0, 1))^[m] g) (x, y) := by
  induction m generalizing g y with
  | zero => rfl
  | succ m ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have hstep : (deriv fun u ↦ g (x, u)) = fun t ↦ dirDerivPlanar (0, 1) g (x, t) :=
      funext fun t ↦ by
        have hd : HasFDerivAt g (fderiv ℝ g (x, t)) (x, t) :=
          (hg.differentiable (by decide) (x, t)).hasFDerivAt
        have hc : HasDerivAt (fun u : ℝ ↦ (x, u)) (0, 1) t :=
          (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
        exact (hd.comp_hasDerivAt t hc).deriv
    rw [hstep]
    exact ih (contDiff_dirDerivPlanar (0, 1) hg) y

private lemma iteratedDeriv_fst_eq_iterate_dirDerivPlanar (m : ℕ) {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x y : ℝ) :
    iteratedDeriv m (fun s ↦ g (s, y)) x = ((dirDerivPlanar (1, 0))^[m] g) (x, y) := by
  induction m generalizing g x with
  | zero => rfl
  | succ m ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have hstep : (deriv fun u ↦ g (u, y)) = fun s ↦ dirDerivPlanar (1, 0) g (s, y) :=
      funext fun s ↦ by
        have hd : HasFDerivAt g (fderiv ℝ g (s, y)) (s, y) :=
          (hg.differentiable (by decide) (s, y)).hasFDerivAt
        have hc : HasDerivAt (fun u : ℝ ↦ (u, y)) (1, 0) s :=
          (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
        exact (hd.comp_hasDerivAt s hc).deriv
    rw [hstep]
    exact ih (contDiff_dirDerivPlanar (1, 0) hg) x

/-- Pointwise bound $|\partial_x^{\alpha_1} \partial_y^{\alpha_2} g(x, y)| \le
\|D^{\alpha_1 + \alpha_2} g(x, y)\|$ for any smooth planar function $g$. -/
theorem abs_planarIteratedPartial_le_norm_iteratedFDeriv {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (α₁ α₂ : ℕ) (x y : ℝ) :
    |planarIteratedPartial α₁ α₂ g x y| ≤ ‖iteratedFDeriv ℝ (α₁ + α₂) g (x, y)‖ := by
  have h1 : planarIteratedPartial α₁ α₂ g x y =
      ((dirDerivPlanar (1, 0))^[α₁] ((dirDerivPlanar (0, 1))^[α₂] g)) (x, y) := by
    rw [planarIteratedPartial_def, show (fun s ↦ iteratedDeriv α₂ (fun t ↦ g (s, t)) y) =
        fun s ↦ ((dirDerivPlanar (0, 1))^[α₂] g) (s, y) from
      funext fun s ↦ iteratedDeriv_snd_eq_iterate_dirDerivPlanar α₂ hg s y]
    exact iteratedDeriv_fst_eq_iterate_dirDerivPlanar α₁
      (contDiff_iterate_dirDerivPlanar (0, 1) α₂ hg) x y
  have hn10 : ‖((1 : ℝ), (0 : ℝ))‖ ≤ 1 := by rw [Prod.norm_def]; norm_num
  have hn01 : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by rw [Prod.norm_def]; norm_num
  rw [h1, ← Real.norm_eq_abs, ← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
  calc ‖iteratedFDeriv ℝ 0 ((dirDerivPlanar (1, 0))^[α₁]
          ((dirDerivPlanar (0, 1))^[α₂] g)) (x, y)‖
      ≤ ‖iteratedFDeriv ℝ (0 + α₁) ((dirDerivPlanar (0, 1))^[α₂] g) (x, y)‖ :=
        norm_iteratedFDeriv_iterate_dirDerivPlanar_le hn10 α₁
          (contDiff_iterate_dirDerivPlanar (0, 1) α₂ hg) 0 (x, y)
    _ ≤ ‖iteratedFDeriv ℝ (0 + α₁ + α₂) g (x, y)‖ :=
        norm_iteratedFDeriv_iterate_dirDerivPlanar_le hn01 α₂ hg (0 + α₁) (x, y)
    _ = ‖iteratedFDeriv ℝ (α₁ + α₂) g (x, y)‖ := by rw [zero_add]

private lemma add_factorial_le_two_pow_mul_factorial (α₁ α₂ : ℕ) :
    ((α₁ + α₂).factorial : ℝ) ≤
      (2 : ℝ) ^ (α₁ + α₂) * ((α₁.factorial * α₂.factorial : ℕ) : ℝ) := by
  have hchoose : (α₁ + α₂).choose α₁ ≤ 2 ^ (α₁ + α₂) :=
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (by omega : α₁ < α₁ + α₂ + 1))).trans_eq
      (Nat.sum_range_choose (α₁ + α₂))
  have hid : (α₁ + α₂).factorial = (α₁ + α₂).choose α₁ * (α₁.factorial * α₂.factorial) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right α₁ α₂)
    rw [Nat.add_sub_cancel_left] at h
    linarith
  exact_mod_cast hid ▸ Nat.mul_le_mul_right _ hchoose

/-- **Uniform Cauchy factorial bounds on compact planar sets.** Any smooth function
$g : \mathbb{R}^2 \to \mathbb{R}$ that is real-analytic at every point of a compact set
$K \subseteq \mathbb{R}^2$ admits positive constants $C, \gamma > 0$ bounding all iterated
coordinate partial derivatives on $K$ in both $(\alpha_1! \, \alpha_2!)$ and
$(\alpha_1 + \alpha_2)!$ forms. -/
theorem exists_planarIteratedPartial_factorial_bound_of_isCompact {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (han : ∀ p ∈ K, AnalyticAt ℝ g p) :
    ∃ C > 0, ∃ γ > 0, ∀ α₁ α₂ : ℕ, ∀ p ∈ K,
      |planarIteratedPartial α₁ α₂ g p.1 p.2| ≤
        C * ((α₁.factorial * α₂.factorial : ℕ) : ℝ) * γ ^ (α₁ + α₂) ∧
      |planarIteratedPartial α₁ α₂ g p.1 p.2| ≤
        C * γ ^ (α₁ + α₂) * ((α₁ + α₂).factorial : ℝ) := by
  by_cases hne : K.Nonempty
  · choose r hr C₀ hC₀ B₀ hB₀ hbd using fun p : K ↦
      _root_.TauCeti.PDE.exists_norm_iteratedFDeriv_le_factorial_of_analyticAt
          (han p.val p.property)
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun p : K ↦ ball p.val (r p))
      (fun _ ↦ isOpen_ball) fun p hp ↦ mem_iUnion.mpr ⟨⟨p, hp⟩, mem_ball_self (hr ⟨p, hp⟩)⟩
    let C : ℝ := t.sup' (by
      rcases hne with ⟨p₀, hp₀⟩
      rcases mem_iUnion₂.mp (ht hp₀) with ⟨i, hi, _⟩
      exact ⟨i, hi⟩) (fun i ↦ C₀ i + 1)
    let B : ℝ := t.sup' (by
      rcases hne with ⟨p₀, hp₀⟩
      rcases mem_iUnion₂.mp (ht hp₀) with ⟨i, hi, _⟩
      exact ⟨i, hi⟩) B₀
    have hC_pos : 0 < C := by
      rcases hne with ⟨p₀, hp₀⟩
      rcases mem_iUnion₂.mp (ht hp₀) with ⟨i, hi, _⟩
      exact lt_of_lt_of_le (by linarith [hC₀ i]) (Finset.le_sup' (fun j ↦ C₀ j + 1) hi)
    have hB_pos : 0 < B := by
      rcases hne with ⟨p₀, hp₀⟩
      rcases mem_iUnion₂.mp (ht hp₀) with ⟨i, hi, _⟩
      exact lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (hB₀ i)) (Finset.le_sup' B₀ hi)
    refine ⟨C, hC_pos, 2 * B, by positivity, fun α₁ α₂ p hp ↦ ?_⟩
    rcases mem_iUnion₂.mp (ht hp) with ⟨i, hi, hp_ball⟩
    have hCi : C₀ i ≤ C := (by linarith : C₀ i ≤ C₀ i + 1).trans
      (Finset.le_sup' (fun j ↦ C₀ j + 1) hi)
    have hBi : B₀ i ≤ B := Finset.le_sup' B₀ hi
    have h1 : |planarIteratedPartial α₁ α₂ g p.1 p.2| ≤
        C * B ^ (α₁ + α₂) * ((α₁ + α₂).factorial : ℝ) := by
      calc |planarIteratedPartial α₁ α₂ g p.1 p.2|
          ≤ ‖iteratedFDeriv ℝ (α₁ + α₂) g p‖ :=
            abs_planarIteratedPartial_le_norm_iteratedFDeriv hg α₁ α₂ p.1 p.2
        _ ≤ C₀ i * B₀ i ^ (α₁ + α₂) * ((α₁ + α₂).factorial : ℝ) := hbd i (α₁ + α₂) p hp_ball
        _ ≤ C * B ^ (α₁ + α₂) * ((α₁ + α₂).factorial : ℝ) := by
            have := hC₀ i
            have : 0 ≤ B₀ i := by linarith [hB₀ i]
            gcongr
    refine ⟨?_, ?_⟩
    · calc |planarIteratedPartial α₁ α₂ g p.1 p.2|
          ≤ C * B ^ (α₁ + α₂) *
              ((2 : ℝ) ^ (α₁ + α₂) * ((α₁.factorial * α₂.factorial : ℕ) : ℝ)) :=
            h1.trans (mul_le_mul_of_nonneg_left (add_factorial_le_two_pow_mul_factorial α₁ α₂)
              (by positivity))
        _ = C * ((α₁.factorial * α₂.factorial : ℕ) : ℝ) * (2 * B) ^ (α₁ + α₂) := by
            rw [mul_pow]; ring
    · calc |planarIteratedPartial α₁ α₂ g p.1 p.2|
          ≤ C * B ^ (α₁ + α₂) * ((α₁ + α₂).factorial : ℝ) := h1
        _ ≤ C * (2 * B) ^ (α₁ + α₂) * ((α₁ + α₂).factorial : ℝ) := by
            gcongr; linarith
  · rw [not_nonempty_iff_eq_empty] at hne
    exact ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ _ hp ↦ (hne ▸ hp).elim⟩

end PlanarOperators

/-! ### 2. Real-Analytic Bounded Planar Domains and Inward Boundary Collar Charts -/

section AnalyticDomainsAndCollars

/-- A subset $\Omega \subset \mathbb{R}^2$ is a **real-analytic bounded planar domain** if it is
nonempty, open, and bounded, and every boundary point $x_0 \in \partial\Omega$ admits a local
real-analytic smooth defining function $\varphi$ with $\varphi(x_0) = 0$,
$\nabla\varphi(x_0) \ne (0, 0)$, and $V \cap \Omega = V \cap \{\varphi < 0\}$. -/
@[expose]
def IsAnalyticBoundedDomain2D (Ω : Set (ℝ × ℝ)) : Prop :=
  Ω.Nonempty ∧ IsOpen Ω ∧ Bornology.IsBounded Ω ∧
    ∀ x₀ ∈ frontier Ω,
      ∃ (V : Set (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ),
        IsOpen V ∧ x₀ ∈ V ∧ AnalyticOnNhd ℝ φ V ∧ ContDiff ℝ (⊤ : ℕ∞) φ ∧ φ x₀ = 0 ∧
          (planarPartialX φ x₀.1 x₀.2 ≠ 0 ∨ planarPartialY φ x₀.1 x₀.2 ≠ 0) ∧
          V ∩ Ω = V ∩ {x | φ x < 0}

theorem isAnalyticBoundedDomain2D_iff {Ω : Set (ℝ × ℝ)} :
    IsAnalyticBoundedDomain2D Ω ↔
      Ω.Nonempty ∧ IsOpen Ω ∧ Bornology.IsBounded Ω ∧
        ∀ x₀ ∈ frontier Ω,
          ∃ (V : Set (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ),
            IsOpen V ∧ x₀ ∈ V ∧ AnalyticOnNhd ℝ φ V ∧ ContDiff ℝ (⊤ : ℕ∞) φ ∧ φ x₀ = 0 ∧
              (planarPartialX φ x₀.1 x₀.2 ≠ 0 ∨ planarPartialY φ x₀.1 x₀.2 ≠ 0) ∧
              V ∩ Ω = V ∩ {x | φ x < 0} :=
  Iff.rfl

/-- **Global sublevel criterion for real-analytic bounded planar domains.** -/
theorem isAnalyticBoundedDomain2D_of_sublevel {φ : ℝ × ℝ → ℝ} (han : AnalyticOnNhd ℝ φ univ)
    (hcd : ContDiff ℝ (⊤ : ℕ∞) φ) (hne : {x : ℝ × ℝ | φ x < 0}.Nonempty)
    (hbdd : Bornology.IsBounded {x : ℝ × ℝ | φ x < 0})
    (hgrad : ∀ x₀ : ℝ × ℝ, φ x₀ = 0 →
      planarPartialX φ x₀.1 x₀.2 ≠ 0 ∨ planarPartialY φ x₀.1 x₀.2 ≠ 0) :
    IsAnalyticBoundedDomain2D {x : ℝ × ℝ | φ x < 0} := by
  have hopen : IsOpen {x : ℝ × ℝ | φ x < 0} := isOpen_lt hcd.continuous continuous_const
  refine ⟨hne, hopen, hbdd, fun x₀ hx₀ ↦ ?_⟩
  rw [hopen.frontier_eq] at hx₀
  have hsub : ({x : ℝ × ℝ | φ x < 0} : Set (ℝ × ℝ)) ⊆ {x : ℝ × ℝ | φ x ≤ 0} :=
    fun p (hp : φ p < 0) ↦ show φ p ≤ 0 from hp.le
  have hle : φ x₀ ≤ 0 :=
    closure_minimal hsub (isClosed_le hcd.continuous continuous_const) hx₀.1
  have h0 : φ x₀ = 0 := le_antisymm hle (not_lt.mp hx₀.2)
  exact ⟨univ, φ, isOpen_univ, mem_univ x₀, han, hcd, h0, hgrad x₀ h0, rfl⟩

/-- Every open axis-aligned ellipse $\{(x/a_1)^2 + (y/a_2)^2 < 1\}$ with $a_1, a_2 > 0$ is a
real-analytic bounded planar domain. -/
theorem isAnalyticBoundedDomain2D_ellipse {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    IsAnalyticBoundedDomain2D {x : ℝ × ℝ | (x.1 / a₁) ^ 2 + (x.2 / a₂) ^ 2 < 1} := by
  let φ : ℝ × ℝ → ℝ := fun x ↦ (x.1 / a₁) ^ 2 + (x.2 / a₂) ^ 2 - 1
  have heq : {x : ℝ × ℝ | (x.1 / a₁) ^ 2 + (x.2 / a₂) ^ 2 < 1} = {x | φ x < 0} := by
    ext x; simp [φ]
  rw [heq]
  refine isAnalyticBoundedDomain2D_of_sublevel ?_ (by fun_prop) ?_ ?_ ?_
  · intro x _
    exact (((analyticAt_fst.mul analyticAt_const).pow 2).add
      ((analyticAt_snd.mul analyticAt_const).pow 2)).sub analyticAt_const
  · exact ⟨(0, 0), by simp [φ]⟩
  · refine (isCompact_Icc (a := -a₁) (b := a₁) |>.prod
      (isCompact_Icc (a := -a₂) (b := a₂))).isBounded.subset fun x (hx : φ x < 0) ↦ ?_
    have hx1 : (x.1 / a₁) ^ 2 ≤ 1 := by dsimp [φ] at hx; nlinarith [sq_nonneg (x.2 / a₂)]
    have hx2 : (x.2 / a₂) ^ 2 ≤ 1 := by dsimp [φ] at hx; nlinarith [sq_nonneg (x.1 / a₁)]
    have habs1 : |x.1 / a₁| ≤ 1 := by simpa using Real.sqrt_le_sqrt hx1
    have habs2 : |x.2 / a₂| ≤ 1 := by simpa using Real.sqrt_le_sqrt hx2
    rw [abs_div, abs_of_pos ha₁, div_le_one ha₁, abs_le] at habs1
    rw [abs_div, abs_of_pos ha₂, div_le_one ha₂, abs_le] at habs2
    exact ⟨habs1, habs2⟩
  · intro x₀ hx₀
    have hpx : planarPartialX φ x₀.1 x₀.2 = 2 * x₀.1 / a₁ ^ 2 := by
      rw [planarPartialX_def]
      have hd := ((((hasDerivAt_id x₀.1).div_const a₁).fun_pow 2).fun_add
        (hasDerivAt_const x₀.1 ((x₀.2 / a₂) ^ 2))).fun_sub (hasDerivAt_const x₀.1 1)
      exact hd.deriv.trans (by simp only [id_eq]; ring)
    have hpy : planarPartialY φ x₀.1 x₀.2 = 2 * x₀.2 / a₂ ^ 2 := by
      rw [planarPartialY_def]
      have hd := ((hasDerivAt_const x₀.2 ((x₀.1 / a₁) ^ 2)).fun_add
        (((hasDerivAt_id x₀.2).div_const a₂).fun_pow 2)).fun_sub (hasDerivAt_const x₀.2 1)
      exact hd.deriv.trans (by simp only [id_eq]; ring)
    rw [hpx, hpy]
    by_contra! hzero
    have hx1 : x₀.1 = 0 := by
      have := (div_eq_zero_iff.mp hzero.1).resolve_right (pow_ne_zero 2 ha₁.ne')
      linarith
    have hx2 : x₀.2 = 0 := by
      have := (div_eq_zero_iff.mp hzero.2).resolve_right (pow_ne_zero 2 ha₂.ne')
      linarith
    dsimp [φ] at hx₀
    rw [hx1, hx2] at hx₀
    norm_num at hx₀

/-- The open unit disk $\{x_1^2 + x_2^2 < 1\}$ is a real-analytic bounded planar domain. -/
theorem isAnalyticBoundedDomain2D_unitDisk :
    IsAnalyticBoundedDomain2D {x : ℝ × ℝ | x.1 ^ 2 + x.2 ^ 2 < 1} := by
  simpa using isAnalyticBoundedDomain2D_ellipse zero_lt_one zero_lt_one

/-- Inward normal boundary collar map
$\psi(\rho, \theta) = (X(\theta) - \rho Y'(\theta), Y(\theta) + \rho X'(\theta))$ associated with a
positively oriented unit-speed boundary curve $(X, Y)$. -/
@[expose]
def boundaryCollarMap2D (X Y : ℝ → ℝ) (pt : ℝ × ℝ) : ℝ × ℝ :=
  (X pt.2 - pt.1 * deriv Y pt.2, Y pt.2 + pt.1 * deriv X pt.2)

lemma boundaryCollarMap2D_def (X Y : ℝ → ℝ) (ρ θ : ℝ) :
    boundaryCollarMap2D X Y (ρ, θ) = (X θ - ρ * deriv Y θ, Y θ + ρ * deriv X θ) := rfl

/-- Inward boundary collar chart $(L, \rho_0, X, Y, \chi)$ for a planar domain $\Omega$,
formalizing boundary-fitted normal--arclength coordinates $(\rho, \theta)$ and collar cutoff
$\chi$. -/
@[expose]
def IsBoundaryCollarChart2D (Ω : Set (ℝ × ℝ)) (L ρ₀ : ℝ) (X Y χ : ℝ → ℝ) : Prop :=
  0 < L ∧ 0 < ρ₀ ∧
    AnalyticOnNhd ℝ X univ ∧ AnalyticOnNhd ℝ Y univ ∧
    ContDiff ℝ (⊤ : ℕ∞) X ∧ ContDiff ℝ (⊤ : ℕ∞) Y ∧ ContDiff ℝ (⊤ : ℕ∞) χ ∧
    Function.Periodic X L ∧ Function.Periodic Y L ∧
    (∀ θ : ℝ, deriv X θ ^ 2 + deriv Y θ ^ 2 = 1) ∧
    InjOn (fun θ ↦ (X θ, Y θ)) (Ico 0 L) ∧
    (fun θ ↦ (X θ, Y θ)) '' Ico 0 L = frontier Ω ∧
    InjOn (boundaryCollarMap2D X Y) (Ioc 0 ρ₀ ×ˢ Ico 0 L) ∧
    boundaryCollarMap2D X Y '' (Ioc 0 ρ₀ ×ˢ Ico 0 L) ⊆ Ω ∧
    (∀ ρ ∈ Icc (0 : ℝ) ρ₀, ∀ θ : ℝ,
      LinearMap.det (fderiv ℝ (boundaryCollarMap2D X Y) (ρ, θ)).toLinearMap ≠ 0) ∧
    (∀ r : ℝ, 0 ≤ χ r ∧ χ r ≤ 1) ∧
    (∀ r : ℝ, r ≤ ρ₀ / 3 → χ r = 1) ∧
    (∀ r : ℝ, 2 * ρ₀ / 3 ≤ r → χ r = 0)

lemma isBoundaryCollarChart2D_iff {Ω : Set (ℝ × ℝ)} {L ρ₀ : ℝ} {X Y χ : ℝ → ℝ} :
    IsBoundaryCollarChart2D Ω L ρ₀ X Y χ ↔
      0 < L ∧ 0 < ρ₀ ∧ AnalyticOnNhd ℝ X univ ∧ AnalyticOnNhd ℝ Y univ ∧
        ContDiff ℝ (⊤ : ℕ∞) X ∧ ContDiff ℝ (⊤ : ℕ∞) Y ∧ ContDiff ℝ (⊤ : ℕ∞) χ ∧
        Function.Periodic X L ∧ Function.Periodic Y L ∧
        (∀ θ : ℝ, deriv X θ ^ 2 + deriv Y θ ^ 2 = 1) ∧ InjOn (fun θ ↦ (X θ, Y θ)) (Ico 0 L) ∧
        (fun θ ↦ (X θ, Y θ)) '' Ico 0 L = frontier Ω ∧
        InjOn (boundaryCollarMap2D X Y) (Ioc 0 ρ₀ ×ˢ Ico 0 L) ∧
        boundaryCollarMap2D X Y '' (Ioc 0 ρ₀ ×ˢ Ico 0 L) ⊆ Ω ∧
        (∀ ρ ∈ Icc (0 : ℝ) ρ₀, ∀ θ : ℝ,
          LinearMap.det (fderiv ℝ (boundaryCollarMap2D X Y) (ρ, θ)).toLinearMap ≠ 0) ∧
        (∀ r : ℝ, 0 ≤ χ r ∧ χ r ≤ 1) ∧ (∀ r : ℝ, r ≤ ρ₀ / 3 → χ r = 1) ∧
        (∀ r : ℝ, 2 * ρ₀ / 3 ≤ r → χ r = 0) := Iff.rfl

end AnalyticDomainsAndCollars

/-! ### 3. Real-Analytic Reaction-Diffusion Data, `W1p0` Weak Solvability & Uniqueness -/

section WeakAndClassicalTheory

/-- Real-analyticity and uniform reaction positivity predicate for $(b, f)$ on
$\Omega \subset \mathbb{R}^2$: $b, f \in C^\infty(\mathbb{R}^2)$ satisfy Cauchy factorial
derivative bounds on $\Omega$ and $b \ge c_b > 0$ on $\Omega$. -/
@[expose]
def IsAnalyticReactionDiffusion2D (Ω : Set (ℝ × ℝ)) (b f : ℝ × ℝ → ℝ) : Prop :=
  ∃ Cf > 0, ∃ γf > 0, ∃ Cb > 0, ∃ γb > 0, ∃ cb > 0,
    ContDiff ℝ (⊤ : ℕ∞) b ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧
    (∀ α₁ α₂ : ℕ, ∀ pt ∈ Ω,
      |planarIteratedPartial α₁ α₂ f pt.1 pt.2| ≤
        Cf * γf ^ (α₁ + α₂) * ((α₁ + α₂).factorial : ℝ)) ∧
    (∀ α₁ α₂ : ℕ, ∀ pt ∈ Ω,
      |planarIteratedPartial α₁ α₂ b pt.1 pt.2| ≤
        Cb * γb ^ (α₁ + α₂) * ((α₁ + α₂).factorial : ℝ)) ∧
    (∀ pt ∈ Ω, cb ≤ b pt)

theorem isAnalyticReactionDiffusion2D_iff {Ω : Set (ℝ × ℝ)} {b f : ℝ × ℝ → ℝ} :
    IsAnalyticReactionDiffusion2D Ω b f ↔
      ∃ Cf > 0, ∃ γf > 0, ∃ Cb > 0, ∃ γb > 0, ∃ cb > 0,
        ContDiff ℝ (⊤ : ℕ∞) b ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧
        (∀ α₁ α₂ : ℕ, ∀ pt ∈ Ω,
          |planarIteratedPartial α₁ α₂ f pt.1 pt.2| ≤
            Cf * γf ^ (α₁ + α₂) * ((α₁ + α₂).factorial : ℝ)) ∧
        (∀ α₁ α₂ : ℕ, ∀ pt ∈ Ω,
          |planarIteratedPartial α₁ α₂ b pt.1 pt.2| ≤
            Cb * γb ^ (α₁ + α₂) * ((α₁ + α₂).factorial : ℝ)) ∧
        (∀ pt ∈ Ω, cb ≤ b pt) :=
  Iff.rfl

/-- Constant positive reaction $b \equiv b_0 > 0$ and constant forcing $f \equiv f_0$ satisfy
`IsAnalyticReactionDiffusion2D` on every planar domain $\Omega$. -/
theorem isAnalyticReactionDiffusion2D_const (Ω : Set (ℝ × ℝ)) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (f₀ : ℝ) : IsAnalyticReactionDiffusion2D Ω (fun _ ↦ b₀) (fun _ ↦ f₀) := by
  refine ⟨|f₀| + 1, by positivity, 1, zero_lt_one, b₀, hb₀, 1, zero_lt_one, b₀, hb₀,
    contDiff_const, contDiff_const, fun α₁ α₂ pt _ ↦ ?_, fun α₁ α₂ pt _ ↦ ?_, fun _ _ ↦ le_rfl⟩
  · rw [planarIteratedPartial_const]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩; simp
    · simp only [abs_zero]; positivity
  · rw [planarIteratedPartial_const]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩; simp [abs_of_pos hb₀]
    · simp only [abs_zero]; positivity

/-- Canonical coordinate map `EuclideanSpace ℝ (Fin 2) → ℝ × ℝ`. -/
@[expose]
def eucTwoToProd (x : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ := (x 0, x 1)

lemma eucTwoToProd_def (x : EuclideanSpace ℝ (Fin 2)) : eucTwoToProd x = (x 0, x 1) := rfl

/-- Canonical coordinate map `ℝ × ℝ → EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
def prodToEucTwo (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[p.1, p.2]

lemma prodToEucTwo_def (p : ℝ × ℝ) : prodToEucTwo p = !₂[p.1, p.2] := rfl

/-- Continuous linear equivalence between `EuclideanSpace ℝ (Fin 2)` and `ℝ × ℝ`. -/
@[expose]
def eucTwoEquivProd : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (ℝ × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := eucTwoToProd
      invFun := prodToEucTwo
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun x ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }

@[simp] lemma eucTwoEquivProd_apply (x : EuclideanSpace ℝ (Fin 2)) :
    eucTwoEquivProd x = eucTwoToProd x := rfl

@[simp] lemma eucTwoEquivProd_symm_apply (p : ℝ × ℝ) :
    eucTwoEquivProd.symm p = prodToEucTwo p := rfl

@[simp] lemma eucTwoToProd_prodToEucTwo (p : ℝ × ℝ) :
    eucTwoToProd (prodToEucTwo p) = p := rfl

@[simp] lemma prodToEucTwo_eucTwoToProd (x : EuclideanSpace ℝ (Fin 2)) :
    prodToEucTwo (eucTwoToProd x) = x := by
  ext i; fin_cases i <;> rfl

/-- Canonical subset of `EuclideanSpace ℝ (Fin 2)` corresponding to
$\Omega \subset \mathbb{R}^2$. -/
abbrev planarEucSet (Ω : Set (ℝ × ℝ)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  eucTwoToProd ⁻¹' Ω

/-- Canonical open subset of `EuclideanSpace ℝ (Fin 2)` associated with an open set
$\Omega \subset \mathbb{R}^2$. -/
@[expose]
def planarOpensOfOpen {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨planarEucSet Ω, hΩ.preimage eucTwoEquivProd.continuous⟩

@[simp] lemma coe_planarOpensOfOpen {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) :
    (planarOpensOfOpen hΩ : Set (EuclideanSpace ℝ (Fin 2))) = planarEucSet Ω := rfl

@[simp] lemma mem_planarOpensOfOpen {Ω : Set (ℝ × ℝ)} {hΩ : IsOpen Ω}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarOpensOfOpen hΩ ↔ eucTwoToProd x ∈ Ω := Iff.rfl

/-- Canonical $L^2(\Omega)$ space (`MeasureTheory.Lp ℝ 2`) on a planar domain
$\Omega \subset \mathbb{R}^2$. -/
abbrev PlanarL2 (Ω : Set (ℝ × ℝ)) : Type :=
  Lp ℝ 2 (volume.restrict (planarEucSet Ω))

/-- Canonical $H_0^1(\Omega) = W_0^{1,2}(\Omega)$ Sobolev space (`TauCeti.W1p0`) on an open planar
domain $\Omega \subset \mathbb{R}^2$. -/
abbrev PlanarH10 {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) : Type :=
  W1p0 volume (planarOpensOfOpen hΩ) 2

/-- Almost-everywhere agreement on $\Omega$ between a canonical $H_0^1(\Omega)$ element
`u_weak : PlanarH10 hΩ` and a planar function `u_cl : ℝ × ℝ → ℝ`. -/
@[expose]
def PlanarH10AeEq {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (u_weak : PlanarH10 hΩ) (u_cl : ℝ × ℝ → ℝ) : Prop :=
  W1p.value (u_weak : W1p volume (planarOpensOfOpen hΩ) 2)
    =ᵐ[volume.restrict (planarEucSet Ω)] (u_cl ∘ eucTwoToProd)

lemma planarH10AeEq_iff {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (u_weak : PlanarH10 hΩ) (u_cl : ℝ × ℝ → ℝ) :
    PlanarH10AeEq hΩ u_weak u_cl ↔
      W1p.value (u_weak : W1p volume (planarOpensOfOpen hΩ) 2)
        =ᵐ[volume.restrict (planarEucSet Ω)] (u_cl ∘ eucTwoToProd) := Iff.rfl

/-- Canonical `TauCeti.W1p0` ($H_0^1(\Omega)$) weak formulation of
$-\varepsilon^2 \Delta u + b u = f$ on an open planar domain $\Omega$. -/
@[expose]
def IsWeakReactionDiffusionDirichlet2D {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (ε : ℝ)
    (b : ℝ × ℝ → ℝ) (f : PlanarL2 Ω)
    (u : PlanarH10 hΩ) : Prop :=
  IsWeakSolutionDirichlet (fun _ ↦ (ε ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0
    (b ∘ eucTwoToProd) f u

lemma isWeakReactionDiffusionDirichlet2D_iff {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (ε : ℝ)
    (b : ℝ × ℝ → ℝ) (f : PlanarL2 Ω) (u : PlanarH10 hΩ) :
    IsWeakReactionDiffusionDirichlet2D hΩ ε b f u ↔
      IsWeakSolutionDirichlet (fun _ ↦ (ε ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0
        (b ∘ eucTwoToProd) f u := Iff.rfl

/-- **Existence and uniqueness of weak solutions in $H_0^1(\Omega)$ (under standard Lean axioms)**:
  for every open
planar domain $\Omega$, $\varepsilon > 0$, continuous bounded reaction coefficient
$0 < c_b \le b \le C_b$ on $\Omega$, and $f \in L^2(\Omega)$, there exists a unique weak Dirichlet
solution $u_\varepsilon \in H_0^1(\Omega)$ (`TauCeti.W1p0`). -/
theorem existsUnique_isWeakReactionDiffusionDirichlet2D {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {ε cb Cb : ℝ} (hε : 0 < ε) (hcb : 0 < cb) {b : ℝ × ℝ → ℝ} (hb_cont : ContinuousOn b Ω)
    (hb_lo : ∀ pt ∈ Ω, cb ≤ b pt) (hb_hi : ∀ pt ∈ Ω, |b pt| ≤ Cb)
    (f : Lp ℝ 2 (volume.restrict (planarEucSet Ω))) :
    ∃! u : W1p0 volume (planarOpensOfOpen hΩ) 2,
      IsWeakReactionDiffusionDirichlet2D hΩ ε b f u := by
  set ΩE : Opens (EuclideanSpace ℝ (Fin 2)) := planarOpensOfOpen hΩ
  have hell : UniformlyEllipticOn (planarEucSet Ω)
      (fun _ ↦ (ε ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (ε ^ 2) (ε ^ 2) :=
    uniformlyEllipticOn_const_smul_one_self _ (sq_pos_of_pos hε)
  have hc_cont : ContinuousOn (b ∘ eucTwoToProd) (planarEucSet Ω) :=
    hb_cont.comp eucTwoEquivProd.continuous.continuousOn fun _ hx ↦ hx
  have hc_meas : AEStronglyMeasurable (b ∘ eucTwoToProd) (volume.restrict (planarEucSet Ω)) :=
    hc_cont.aestronglyMeasurable ΩE.isOpen.measurableSet
  exact hell.existsUnique_isWeakSolutionDirichlet_of_mass_lower_bound (Omega := ΩE)
    aestronglyMeasurable_const aestronglyMeasurable_const hc_meas
    (fun _ _ ↦ le_rfl)
    (fun x hx ↦ by simpa [Real.norm_eq_abs] using hb_hi (eucTwoToProd x) hx)
    (fun x hx ↦ hb_lo (eucTwoToProd x) hx)
    (by simpa using mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos hε)) hcb) f

private lemma second_deriv_nonpos_of_isLocalMax {g : ℝ → ℝ} {t₀ : ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hmax : IsLocalMax g t₀) : iteratedDeriv 2 g t₀ ≤ 0 := by
  rw [iteratedDeriv_succ', iteratedDeriv_one]
  by_contra hpos
  push Not at hpos
  have hd_eq : deriv g = fun t ↦ fderiv ℝ g t 1 :=
    funext fun t ↦ (hg.differentiable (by decide) t).hasFDerivAt.hasDerivAt.deriv
  have hd_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv g) := by
    rw [hd_eq]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp (hg.fderiv_right (by simp))
  have hd2 : HasDerivAt (deriv g) (deriv (deriv g) t₀) t₀ :=
    (hd_cd.differentiable (by decide) t₀).hasDerivAt
  have hd0 : deriv g t₀ = 0 := hmax.deriv_eq_zero
  have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < deriv g (t₀ + s) := by
    filter_upwards [(tendsto_order.mp hd2.tendsto_slope_zero_right).1 0 hpos, self_mem_nhdsWithin]
      with s hs hs₀
    dsimp [smul_eq_mul] at hs
    rw [hd0, sub_zero] at hs
    have hmul := mul_pos (show 0 < s from hs₀) hs
    rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hs₀), one_mul] at hmul
  obtain ⟨δ₁, hδ₁, hmax_ball⟩ := Metric.eventually_nhds_iff.mp hmax
  obtain ⟨δ₂, hδ₂, hderiv_pos⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h1)
  let δ := min (δ₁ / 2) (δ₂ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁) (half_pos hδ₂)
  let t₁ := t₀ + δ
  have ht₁_gt : t₀ < t₁ := by dsimp [t₁]; linarith
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g ht₁_gt hg.continuous.continuousOn
    ((hg.differentiable (by decide)).differentiableOn)
  have hs_pos : 0 < c - t₀ := sub_pos.mpr hc.1
  have hs_dist : dist (c - t₀) 0 < δ₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
    have hsub_le : t₁ - t₀ ≤ δ₂ / 2 := by
      dsimp [t₁, δ]
      linarith [min_le_right (δ₁ / 2) (δ₂ / 2)]
    linarith [hc.2]
  have hc_pos : 0 < deriv g c := by
    simpa [add_sub_cancel] using hderiv_pos hs_dist hs_pos
  rw [hslope, div_pos_iff_of_pos_right (sub_pos.mpr ht₁_gt), sub_pos] at hc_pos
  have ht₁_dist : dist t₁ t₀ < δ₁ := by
    rw [Real.dist_eq, show t₁ - t₀ = δ by ring, abs_of_pos hδ_pos]
    dsimp [δ]
    linarith [min_le_left (δ₁ / 2) (δ₂ / 2)]
  linarith [hmax_ball ht₁_dist]

private lemma nonpos_on_closure_of_subsolution {Ω : Set (ℝ × ℝ)} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (ε : ℝ) {b w : ℝ × ℝ → ℝ} (hb : ∀ pt ∈ Ω, 0 < b pt)
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hpde : ∀ pt ∈ Ω, reactionDiffusionOp2D ε b w pt ≤ 0)
    (hbc : SatisfiesPlanarDirichletBC Ω w) :
    ∀ pt ∈ closure Ω, w pt ≤ 0 := by
  by_cases hne : (closure Ω).Nonempty
  · obtain ⟨p₀, hp₀, hmax⟩ := hΩ_bdd.isCompact_closure.exists_isMaxOn hne hw.continuous.continuousOn
    suffices h0 : w p₀ ≤ 0 from fun pt hpt ↦ (hmax hpt).trans h0
    by_contra hpos
    push Not at hpos
    have hp₀_mem : p₀ ∈ Ω := by
      by_contra hnot
      have hfr : p₀ ∈ frontier Ω := by rw [hΩ_open.frontier_eq]; exact ⟨hp₀, hnot⟩
      linarith [hbc p₀ hfr]
    have hloc : IsLocalMax w p₀ :=
      Filter.eventually_of_mem (hΩ_open.mem_nhds hp₀_mem) fun q hq ↦ hmax (subset_closure hq)
    have hlocX : IsLocalMax (fun t ↦ w (t, p₀.2)) p₀.1 :=
      hloc.comp_continuous (continuous_id.prodMk continuous_const).continuousAt
    have hlocY : IsLocalMax (fun t ↦ w (p₀.1, t)) p₀.2 :=
      hloc.comp_continuous (continuous_const.prodMk continuous_id).continuousAt
    have hd2x : planarIteratedPartial 2 0 w p₀.1 p₀.2 ≤ 0 :=
      second_deriv_nonpos_of_isLocalMax (hw.comp (contDiff_id.prodMk contDiff_const)) hlocX
    have hd2y : planarIteratedPartial 0 2 w p₀.1 p₀.2 ≤ 0 :=
      second_deriv_nonpos_of_isLocalMax (hw.comp (contDiff_const.prodMk contDiff_id)) hlocY
    have hlap : planarLaplacian w p₀ ≤ 0 := by rw [planarLaplacian_def]; linarith
    have hop := hpde p₀ hp₀_mem
    rw [reactionDiffusionOp2D_def] at hop
    have hdiff_nn : 0 ≤ -ε ^ 2 * planarLaplacian w p₀ := by nlinarith [sq_nonneg ε]
    have hreact_pos : 0 < b p₀ * w p₀ := mul_pos (hb p₀ hp₀_mem) hpos
    linarith
  · rw [not_nonempty_iff_eq_empty] at hne
    exact fun _ hpt ↦ (hne ▸ hpt).elim

/-- **Classical maximum-principle uniqueness**: any two smooth solutions of
$-\varepsilon^2 \Delta u + b u = f$ in a bounded open planar set $\Omega$ with $b > 0$ on $\Omega$
and $u_1 = u_2 = 0$ on $\partial\Omega$ coincide on $\overline{\Omega}$ and have identical iterated
partial derivatives of all orders on $\Omega$. -/
theorem eq_on_closure_of_satisfiesReactionDiffusionBVP2D {Ω : Set (ℝ × ℝ)} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {ε : ℝ} {b f u₁ u₂ : ℝ × ℝ → ℝ} (hb : ∀ pt ∈ Ω, 0 < b pt)
    (hu₁ : ContDiff ℝ (⊤ : ℕ∞) u₁) (hu₂ : ContDiff ℝ (⊤ : ℕ∞) u₂)
    (hbvp₁ : SatisfiesReactionDiffusionBVP2D Ω ε b f u₁)
    (hbvp₂ : SatisfiesReactionDiffusionBVP2D Ω ε b f u₂) :
    (∀ pt ∈ closure Ω, u₁ pt = u₂ pt) ∧
      ∀ α₁ α₂ : ℕ, ∀ pt ∈ Ω,
        planarIteratedPartial α₁ α₂ u₁ pt.1 pt.2 = planarIteratedPartial α₁ α₂ u₂ pt.1 pt.2 := by
  have hlin : ∀ {v₁ v₂ : ℝ × ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) v₁ → ContDiff ℝ (⊤ : ℕ∞) v₂ →
      SatisfiesReactionDiffusionBVP2D Ω ε b f v₁ →
      SatisfiesReactionDiffusionBVP2D Ω ε b f v₂ →
      ∀ pt ∈ closure Ω, v₁ pt - v₂ pt ≤ 0 := fun {v₁ v₂} hv₁ hv₂ h₁ h₂ ↦ by
    refine nonpos_on_closure_of_subsolution hΩ_open hΩ_bdd ε hb (hv₁.sub hv₂)
      (w := fun pt ↦ v₁ pt - v₂ pt) (fun pt hpt ↦ ?_)
      (fun pt hpt ↦ by simp [h₁.2 pt hpt, h₂.2 pt hpt])
    have hx2 : planarIteratedPartial 2 0 (fun q ↦ v₁ q - v₂ q) pt.1 pt.2 =
        planarIteratedPartial 2 0 v₁ pt.1 pt.2 - planarIteratedPartial 2 0 v₂ pt.1 pt.2 := by
      rw [planarIteratedPartial_def, planarIteratedPartial_def, planarIteratedPartial_def]
      simp only [iteratedDeriv_zero]
      exact iteratedDeriv_sub (n := 2) (f := fun s ↦ v₁ (s, pt.2)) (g := fun s ↦ v₂ (s, pt.2))
        ((hv₁.comp (contDiff_id.prodMk contDiff_const)).contDiffAt.of_le (nat_le_top_enat 2))
        ((hv₂.comp (contDiff_id.prodMk contDiff_const)).contDiffAt.of_le (nat_le_top_enat 2))
    have hy2 : planarIteratedPartial 0 2 (fun q ↦ v₁ q - v₂ q) pt.1 pt.2 =
        planarIteratedPartial 0 2 v₁ pt.1 pt.2 - planarIteratedPartial 0 2 v₂ pt.1 pt.2 := by
      rw [planarIteratedPartial_def, planarIteratedPartial_def, planarIteratedPartial_def,
        iteratedDeriv_zero, iteratedDeriv_zero, iteratedDeriv_zero]
      exact iteratedDeriv_sub (n := 2) (f := fun t ↦ v₁ (pt.1, t)) (g := fun t ↦ v₂ (pt.1, t))
        ((hv₁.comp (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le (nat_le_top_enat 2))
        ((hv₂.comp (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le (nat_le_top_enat 2))
    have hp1 := h₁.1 pt hpt
    have hp2 := h₂.1 pt hpt
    rw [reactionDiffusionOp2D_def, planarLaplacian_def] at hp1 hp2 ⊢
    rw [hx2, hy2]
    linarith
  have hcl : ∀ pt ∈ closure Ω, u₁ pt = u₂ pt := fun pt hpt ↦
    le_antisymm (sub_nonpos.mp (hlin hu₁ hu₂ hbvp₁ hbvp₂ pt hpt))
      (sub_nonpos.mp (hlin hu₂ hu₁ hbvp₂ hbvp₁ pt hpt))
  refine ⟨hcl, fun α₁ α₂ pt hpt ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ_open pt hpt
  have heqY : ∀ s, |s - pt.1| < r →
      iteratedDeriv α₂ (fun t ↦ u₁ (s, t)) pt.2 = iteratedDeriv α₂ (fun t ↦ u₂ (s, t)) pt.2 :=
    fun s hs ↦ Filter.EventuallyEq.iteratedDeriv_eq α₂ <|
      Filter.eventually_of_mem (Metric.ball_mem_nhds pt.2 (sub_pos.mpr hs)) fun t ht ↦
        hcl (s, t) (subset_closure (hball (by
          rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          rw [Metric.mem_ball, Real.dist_eq] at ht
          exact max_lt hs (lt_of_lt_of_le ht (sub_le_self r (abs_nonneg _))))))
  exact Filter.EventuallyEq.iteratedDeriv_eq α₁ <|
    Filter.eventually_of_mem (Metric.ball_mem_nhds pt.1 hr) fun s hs ↦
      heqY s (by rwa [Metric.mem_ball, Real.dist_eq] at hs)

private lemma fderiv_comp_eucTwoToProd_apply {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (y v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (g ∘ eucTwoToProd) y v = dirDerivPlanar (eucTwoToProd v) g (eucTwoToProd y) := by
  have hd : HasFDerivAt (g ∘ eucTwoToProd)
      ((fderiv ℝ g (eucTwoEquivProd y)).comp eucTwoEquivProd.toContinuousLinearMap) y :=
    ((hg.differentiable (by decide) (eucTwoEquivProd y)).hasFDerivAt).comp y
      eucTwoEquivProd.hasFDerivAt
  simpa [dirDerivPlanar] using DFunLike.congr_fun hd.fderiv v

private lemma laplacian_comp_eucTwoToProd {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (u ∘ eucTwoToProd) x = planarLaplacian u (eucTwoToProd x) := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (u ∘ eucTwoToProd) := hu.comp eucTwoEquivProd.contDiff
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis (u ∘ eucTwoToProd) b) x,
    Fin.sum_univ_two, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, planarLaplacian_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have heval : ∀ v : EuclideanSpace ℝ (Fin 2),
      ((fderiv ℝ (fderiv ℝ (u ∘ eucTwoToProd)) x) v) v =
        fderiv ℝ (fun y ↦ fderiv ℝ (u ∘ eucTwoToProd) y v) x v := fun v ↦ by
    have hd : HasFDerivAt (fun y ↦ (ContinuousLinearMap.apply ℝ ℝ v)
        (fderiv ℝ (u ∘ eucTwoToProd) y))
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ (u ∘ eucTwoToProd)) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x
        (((hcd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by decide) x).hasFDerivAt)
    exact (DFunLike.congr_fun hd.fderiv v).symm
  rw [heval (b 0), heval (b 1)]
  have hb0 : eucTwoToProd (b 0) = (1, 0) := by simp [eucTwoToProd, b, EuclideanSpace.basisFun_apply]
  have hb1 : eucTwoToProd (b 1) = (0, 1) := by simp [eucTwoToProd, b, EuclideanSpace.basisFun_apply]
  have hstep0 : (fun y ↦ fderiv ℝ (u ∘ eucTwoToProd) y (b 0)) =
      (dirDerivPlanar (1, 0) u ∘ eucTwoToProd) :=
    funext fun y ↦ by rw [fderiv_comp_eucTwoToProd_apply hu y (b 0), hb0]; rfl
  have hstep1 : (fun y ↦ fderiv ℝ (u ∘ eucTwoToProd) y (b 1)) =
      (dirDerivPlanar (0, 1) u ∘ eucTwoToProd) :=
    funext fun y ↦ by rw [fderiv_comp_eucTwoToProd_apply hu y (b 1), hb1]; rfl
  rw [hstep0, fderiv_comp_eucTwoToProd_apply (contDiff_dirDerivPlanar (1, 0) hu) x (b 0), hb0,
    hstep1, fderiv_comp_eucTwoToProd_apply (contDiff_dirDerivPlanar (0, 1) hu) x (b 1), hb1]
  have hd0 : dirDerivPlanar (1, 0) (dirDerivPlanar (1, 0) u) (eucTwoToProd x) =
      planarIteratedPartial 2 0 u (x 0) (x 1) := by
    rw [planarIteratedPartial_def]
    simp only [iteratedDeriv_zero]
    exact (iteratedDeriv_fst_eq_iterate_dirDerivPlanar 2 hu (x 0) (x 1)).symm
  have hd1 : dirDerivPlanar (0, 1) (dirDerivPlanar (0, 1) u) (eucTwoToProd x) =
      planarIteratedPartial 0 2 u (x 0) (x 1) := by
    rw [planarIteratedPartial_def, iteratedDeriv_zero]
    exact (iteratedDeriv_snd_eq_iterate_dirDerivPlanar 2 hu (x 0) (x 1)).symm
  rw [hd0, hd1, eucTwoToProd]

/-- Every real-analytic reaction-diffusion forcing $f$ on a bounded open planar domain $\Omega$
admits an $L^2(\Omega)$ `Lp` representative `f_lp =ᵐ f ∘ eucTwoToProd`. -/
theorem exists_lp_ae_eq_of_isAnalyticReactionDiffusion2D {Ω : Set (ℝ × ℝ)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) {b f : ℝ × ℝ → ℝ}
    (hbf : IsAnalyticReactionDiffusion2D Ω b f) :
    ∃ f_lp : Lp ℝ 2 (volume.restrict (planarEucSet Ω)),
      (f_lp : EuclideanSpace ℝ (Fin 2) → ℝ)
        =ᵐ[volume.restrict (planarEucSet Ω)] (f ∘ eucTwoToProd) := by
  rcases hbf with ⟨Cf, _, _, _, _, _, _, _, _, _, _, hf_cd, hf_bd, _, _⟩
  have hΩE_bdd : Bornology.IsBounded (planarEucSet Ω) := by
    have heq : planarEucSet Ω = prodToEucTwo '' Ω := by
      ext x
      constructor
      · intro hx; exact ⟨eucTwoToProd x, hx, prodToEucTwo_eucTwoToProd x⟩
      · rintro ⟨p, hp, rfl⟩; simpa [planarEucSet] using hp
    rw [heq]
    exact eucTwoEquivProd.symm.toContinuousLinearMap.lipschitzWith.isBounded_image hΩ_bdd
  have hOm : MeasurableSet (planarEucSet Ω) := (planarOpensOfOpen hΩ_open).isOpen.measurableSet
  have : IsFiniteMeasure (volume.restrict (planarEucSet Ω)) :=
    isFiniteMeasure_restrict.2 hΩE_bdd.measure_lt_top.ne
  have hfm : AEStronglyMeasurable (f ∘ eucTwoToProd) (volume.restrict (planarEucSet Ω)) :=
    (hf_cd.continuous.comp eucTwoEquivProd.continuous).continuousOn.aestronglyMeasurable hOm
  have hf_mem : MemLp (f ∘ eucTwoToProd) 2 (volume.restrict (planarEucSet Ω)) := by
    refine MemLp.of_bound hfm Cf ((ae_restrict_iff' hOm).2 (ae_of_all _ fun x hx ↦ ?_))
    simpa [Real.norm_eq_abs] using hf_bd 0 0 (eucTwoToProd x) hx
  exact ⟨hf_mem.toLp _, hf_mem.coeFn_toLp⟩

/-- **Weak--classical consistency in $H_0^1(\Omega)$**: every smooth classical solution
$u_{\mathrm{cl}} \in C^\infty(\mathbb{R}^2)$ of $-\varepsilon^2 \Delta u + b u = f$ on a bounded
open planar domain $\Omega$ ($\varepsilon > 0$, $|b| \le C_b$) represents a weak solution
$u_\varepsilon \in \mathrm{W1p0}$ (`H_0^1(\Omega)`), agreeing almost everywhere on $\Omega$ with
`W1p.value u_ε`. -/
theorem exists_w1p0_ae_eq_of_satisfiesReactionDiffusionBVP2D {Ω : Set (ℝ × ℝ)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) {ε Cb : ℝ} (hε : 0 < ε)
    {b f u_cl : ℝ × ℝ → ℝ} (hb_cont : ContinuousOn b Ω)
    (hb_hi : ∀ pt ∈ Ω, |b pt| ≤ Cb)
    (f_lp : Lp ℝ 2 (volume.restrict (planarEucSet Ω)))
    (hf_lp : (f_lp : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (planarEucSet Ω)] (f ∘ eucTwoToProd))
    (hu_cl : ContDiff ℝ (⊤ : ℕ∞) u_cl)
    (hbvp : SatisfiesReactionDiffusionBVP2D Ω ε b f u_cl) :
    ∃ u : W1p0 volume (planarOpensOfOpen hΩ_open) 2,
      W1p.value (u : W1p volume (planarOpensOfOpen hΩ_open) 2)
        =ᵐ[volume.restrict (planarEucSet Ω)] (u_cl ∘ eucTwoToProd) ∧
      IsWeakReactionDiffusionDirichlet2D hΩ_open ε b f_lp u := by
  set ΩE : Opens (EuclideanSpace ℝ (Fin 2)) := planarOpensOfOpen hΩ_open
  have hΩE_bdd : Bornology.IsBounded (ΩE : Set (EuclideanSpace ℝ (Fin 2))) := by
    have heq : (ΩE : Set (EuclideanSpace ℝ (Fin 2))) = prodToEucTwo '' Ω := by
      ext x
      constructor
      · intro hx; exact ⟨eucTwoToProd x, hx, prodToEucTwo_eucTwoToProd x⟩
      · rintro ⟨p, hp, rfl⟩; simpa [ΩE] using hp
    rw [heq]
    exact eucTwoEquivProd.symm.toContinuousLinearMap.lipschitzWith.isBounded_image hΩ_bdd
  have hOm : MeasurableSet (ΩE : Set (EuclideanSpace ℝ (Fin 2))) := ΩE.isOpen.measurableSet
  have : IsFiniteMeasure (volume.restrict (ΩE : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict.2 hΩE_bdd.measure_lt_top.ne
  let w : EuclideanSpace ℝ (Fin 2) → ℝ := u_cl ∘ eucTwoToProd
  have hw_cd : ContDiff ℝ (⊤ : ℕ∞) w := hu_cl.comp eucTwoEquivProd.contDiff
  have hw0 : ∀ x ∈ frontier (ΩE : Set (EuclideanSpace ℝ (Fin 2))), w x = 0 := fun x hx ↦ by
    have hfr : eucTwoToProd x ∈ frontier Ω := by
      let hhomeo := eucTwoEquivProd.toHomeomorph
      have himg : hhomeo '' (ΩE : Set (EuclideanSpace ℝ (Fin 2))) = Ω := by
        ext p
        constructor
        · rintro ⟨y, hy, rfl⟩; exact hy
        · intro hp; exact ⟨prodToEucTwo p, hp, eucTwoToProd_prodToEucTwo p⟩
      rw [← himg, ← hhomeo.image_frontier]
      exact ⟨x, hx, rfl⟩
    exact hbvp.2 (eucTwoToProd x) hfr
  obtain ⟨S, hS⟩ := hΩE_bdd.isCompact_closure.exists_bound_of_continuousOn
    hw_cd.continuous.continuousOn
  have hbw_mem : MemLp (fun x ↦ b (eucTwoToProd x) * w x) 2
      (volume.restrict (ΩE : Set (EuclideanSpace ℝ (Fin 2)))) := by
    have hbm : AEStronglyMeasurable (b ∘ eucTwoToProd)
        (volume.restrict (ΩE : Set (EuclideanSpace ℝ (Fin 2)))) :=
      (hb_cont.comp eucTwoEquivProd.continuous.continuousOn fun _ hx ↦ hx).aestronglyMeasurable hOm
    refine MemLp.of_bound (hbm.mul (hw_cd.continuous.continuousOn.aestronglyMeasurable hOm))
      (|Cb| * max S 0) ((ae_restrict_iff' hOm).2 (ae_of_all _ fun x hx ↦ ?_))
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hb_hi _ hx).trans (le_abs_self Cb))
      ((hS x (subset_closure hx)).trans (le_max_left S 0)) (abs_nonneg _) (abs_nonneg Cb)
  have hf_mem : MemLp (f ∘ eucTwoToProd) 2
      (volume.restrict (ΩE : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (Lp.memLp f_lp).ae_eq hf_lp
  have hΔ_eq : ∀ x ∈ (ΩE : Set (EuclideanSpace ℝ (Fin 2))),
      Δ w x = (ε ^ 2)⁻¹ * (b (eucTwoToProd x) * w x - f (eucTwoToProd x)) := fun x hx ↦ by
    rw [laplacian_comp_eucTwoToProd hu_cl x]
    have hp := hbvp.1 (eucTwoToProd x) hx
    rw [reactionDiffusionOp2D_def] at hp
    have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
    dsimp [w]
    field_simp [hε2]
    linarith
  have hΔ_mem : MemLp (Δ w) 2 (volume.restrict (ΩE : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ((hbw_mem.sub hf_mem).const_mul (ε ^ 2)⁻¹).ae_eq
      ((ae_restrict_iff' hOm).2 (ae_of_all _ fun x hx ↦ (hΔ_eq x hx).symm))
  obtain ⟨u, huv, hlap_weak⟩ := exists_isWeakSolutionDirichlet_laplacian_of_contDiffOn
    (Omega := ΩE) hΩE_bdd (hw_cd.contDiffOn.of_le (nat_le_top_enat 2))
    hw_cd.continuous.continuousOn hw0 hΔ_mem
  refine ⟨u, huv, (isWeakSolutionDirichlet_iff _ _).2 fun v ↦ ?_⟩
  let u1 : W1p volume ΩE 2 := u
  let v1 : W1p volume ΩE 2 := v
  have hlap_v : energyFormH1 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 u1 v1 =
      ∫ x in (ΩE : Set (EuclideanSpace ℝ (Fin 2))),
        hΔ_mem.neg.toLp (-Δ w) x * W1p.value v1 x :=
    (isWeakSolutionDirichlet_iff _ _).1 hlap_weak v
  have hv_lp : MemLp (W1p.value v1) 2
      (volume.restrict (ΩE : Set (EuclideanSpace ℝ (Fin 2)))) :=
    Lp.memLp (W1p.value v1)
  have hbu : MemLp (fun x ↦ b (eucTwoToProd x) * W1p.value u1 x) 2
      (volume.restrict (ΩE : Set (EuclideanSpace ℝ (Fin 2)))) :=
    hbw_mem.ae_eq (huv.symm.mono fun x hx ↦ by dsimp [u1]; rw [hx])
  have hintB : Integrable (fun x ↦ b (eucTwoToProd x) * W1p.value u1 x * W1p.value v1 x)
      (volume.restrict (ΩE : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (hbu.integrable_mul hv_lp).congr (ae_of_all _ fun _ ↦ rfl)
  have hform_split : energyFormH1 (fun _ ↦ (ε ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0
      (b ∘ eucTwoToProd) u1 v1 =
      ε ^ 2 * energyFormH1 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 u1 v1 +
      ∫ x in (ΩE : Set (EuclideanSpace ℝ (Fin 2))),
        b (eucTwoToProd x) * W1p.value u1 x * W1p.value v1 x := by
    rw [energyFormH1_def, energyFormH1_zero_zero_eq_setIntegral, ← integral_const_mul]
    have hint1 : Integrable (fun x ↦ ε ^ 2 * matrixBilinearForm (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (W1p.gradient v1 x) (W1p.gradient u1 x))
        (volume.restrict (ΩE : Set (EuclideanSpace ℝ (Fin 2)))) := by
      refine Integrable.const_mul ?_ (ε ^ 2)
      refine (L2.integrable_inner (𝕜 := ℝ) (W1p.gradient v1) (W1p.gradient u1)).congr
        (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [matrixBilinearForm_one_apply, EuclideanSpace.inner_eq_star_dotProduct]
      exact (dotProduct_comm _ _).symm
    rw [← integral_add hint1 hintB]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hmat : ∀ ξ η : EuclideanSpace ℝ (Fin 2),
        matrixBilinearForm ((ε ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ξ η =
          ε ^ 2 * matrixBilinearForm (1 : Matrix (Fin 2) (Fin 2) ℝ) ξ η := fun ξ η ↦ by
      simp [matrixBilinearForm_apply]
    simp [energyIntegrand_apply, jetField_apply, driftForm_apply, massForm_apply, mul_assoc]
  rw [show energyFormH1 (fun _ ↦ (ε ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0
      (b ∘ eucTwoToProd) (u : W1p volume ΩE 2) (v : W1p volume ΩE 2) =
      energyFormH1 (fun _ ↦ (ε ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0
      (b ∘ eucTwoToProd) u1 v1 from rfl, hform_split, hlap_v, ← integral_const_mul]
  have hintA : Integrable (fun x ↦ ε ^ 2 * (hΔ_mem.neg.toLp (-Δ w) x * W1p.value v1 x))
      (volume.restrict (ΩE : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ((Lp.memLp (hΔ_mem.neg.toLp (-Δ w))).integrable_mul hv_lp).const_mul (ε ^ 2)
  rw [← integral_add hintA hintB]
  refine integral_congr_ae ?_
  filter_upwards [hΔ_mem.neg.coeFn_toLp, huv, hf_lp, ae_restrict_mem hOm]
    with x hxΔ hxu hxf hxΩ
  change ε ^ 2 * (hΔ_mem.neg.toLp (-Δ w) x * W1p.value v1 x) +
      b (eucTwoToProd x) * W1p.value u1 x * W1p.value v1 x =
      f_lp x * W1p.value v1 x
  have hxu' : W1p.value u1 x = w x := hxu
  rw [hxΔ, Pi.neg_apply, hΔ_eq x hxΩ, hxu', hxf]
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
  dsimp [w]
  field_simp [hε2]
  ring

end WeakAndClassicalTheory

end PaperLib.PDE
