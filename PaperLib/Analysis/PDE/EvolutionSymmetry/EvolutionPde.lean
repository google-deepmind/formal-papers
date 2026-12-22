module

public import PaperLib.Analysis.PDE.EvolutionSymmetry.Prolongation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Generalized Reaction-Diffusion-Convection Equations and Determining Systems

Prolongation calculus and Lie point symmetry determining systems for `(1+1)`-dimensional
generalized reaction-diffusion-convection (G-RDC) equations
`u_t = (f(x, u) u_x)_x + h(x, u) u_x + k(x, u)`:

* Two-variable partial derivatives `partial1` and `partial2` on `ℝ × ℝ → ℝ`, Fréchet coordinate
  expansion `fderiv_prod2_eq_coord_sum`, `C^{n+1} → C^n` regularity, and Schwarz symmetry
  `partial1_partial2_eq`.
* The G-RDC differential function `grdcDelta`, its evaluation on second-order jet extensions
  `grdcDelta_jet2Ext2D_eq`, its second prolongation action `prolong2Action_grdcDelta_eq`, the full
  expanded polynomial formula `prolong2Action_grdcDelta_expanded`, and the on-shell reductions
  `prolong2Action_grdcDelta_on_shell` and `prolong2Action_grdcDelta_on_shell_reduced`.
* The full pointwise determining system `IsGrdcDeterminingAt` and the necessary-and-sufficient
  characterization `isSecondOrderPdeSymmetryOn_grdcDelta_iff` on open sets where `f ≠ 0`.
* The restricted determining system `IsRestrictedGrdcDeterminingAt` (imposing `φ_u = η_t`) and
  sufficiency `isSecondOrderPdeSymmetryOn_grdcDelta_of_restricted`.
* Concrete witnesses for the 1D heat equation (showing `IsRestrictedGrdcDeterminingAt` is strictly
  stronger than `IsGrdcDeterminingAt`) and the viscous Burgers equation (`transX`, `transT`, and
  Galilean boost `t ∂_x + ∂_u`).

## Main declarations

* `EvolutionSymmetry.partial1`, `EvolutionSymmetry.partial2`,
  `EvolutionSymmetry.fderiv_prod2_eq_coord_sum`, `EvolutionSymmetry.partial1_partial2_eq`.
* `EvolutionSymmetry.grdcDelta`, `EvolutionSymmetry.grdcDelta_jet2Ext2D_eq`,
  `EvolutionSymmetry.prolong2Action_grdcDelta_eq`,
  `EvolutionSymmetry.prolong2Action_grdcDelta_expanded`,
  `EvolutionSymmetry.prolong2Action_grdcDelta_on_shell`.
* `EvolutionSymmetry.IsGrdcDeterminingAt`,
  `EvolutionSymmetry.isSecondOrderPdeSymmetryOn_grdcDelta_iff`.
* `EvolutionSymmetry.IsRestrictedGrdcDeterminingAt`,
  `EvolutionSymmetry.isSecondOrderPdeSymmetryOn_grdcDelta_of_restricted`.

## References

* Mehdi Nadjafikhah, Saeed Dodangeh, *Group analysis for generalized reaction-diffusion
  convection equation*, arXiv:1007.1113 (2010) (source licensed under CC BY 3.0).
-/

public section

open Filter Topology
open scoped ContDiff

namespace EvolutionSymmetry

/-! ### 1. Two-variable partial derivatives on `ℝ × ℝ → ℝ` -/

section Partials2

private lemma hasDerivAt_line1 (q : ℝ × ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (τ, q.2)) (1, 0) q.1 :=
  (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)

private lemma hasDerivAt_line2 (q : ℝ × ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (q.1, τ)) (0, 1) q.2 :=
  (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)

private lemma decomp_coord2 (δ : ℝ × ℝ) :
    δ = δ.1 • ((1 : ℝ), (0 : ℝ)) + δ.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp

/-- Partial derivative `∂_1 g(x, u)` with respect to the first coordinate on `ℝ × ℝ`. -/
noncomputable def partial1 (g : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  deriv (fun τ : ℝ ↦ g (τ, q.2)) q.1

/-- Partial derivative `∂_2 g(x, u)` with respect to the second coordinate on `ℝ × ℝ`. -/
noncomputable def partial2 (g : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  deriv (fun τ : ℝ ↦ g (q.1, τ)) q.2

section Basic2
variable (c : ℝ) (g : ℝ × ℝ → ℝ) (q : ℝ × ℝ)

lemma partial1_def : partial1 g q = deriv (fun τ : ℝ ↦ g (τ, q.2)) q.1 := by rfl

lemma partial2_def : partial2 g q = deriv (fun τ : ℝ ↦ g (q.1, τ)) q.2 := by rfl

private lemma p1d : partial1 g q = deriv (fun τ : ℝ ↦ g (τ, q.2)) q.1 := rfl

private lemma p2d : partial2 g q = deriv (fun τ : ℝ ↦ g (q.1, τ)) q.2 := rfl

@[simp] lemma partial1_zero : partial1 (0 : ℝ × ℝ → ℝ) q = 0 := by simp [p1d]

@[simp] lemma partial1_const : partial1 (fun _ ↦ c) q = 0 := by simp [p1d]

@[simp] lemma partial1_neg : partial1 (fun z ↦ -g z) q = -partial1 g q := deriv.neg

@[simp] lemma partial1_smul : partial1 (fun z ↦ c * g z) q = c * partial1 g q :=
  deriv_const_mul_field c

@[simp] lemma partial1_fst : partial1 (fun z : ℝ × ℝ ↦ z.1) q = 1 := by simp [p1d]

@[simp] lemma partial1_snd : partial1 (fun z : ℝ × ℝ ↦ z.2) q = 0 := by simp [p1d]

@[simp] lemma partial2_zero : partial2 (0 : ℝ × ℝ → ℝ) q = 0 := by simp [p2d]

@[simp] lemma partial2_const : partial2 (fun _ ↦ c) q = 0 := by simp [p2d]

@[simp] lemma partial2_neg : partial2 (fun z ↦ -g z) q = -partial2 g q := deriv.neg

@[simp] lemma partial2_smul : partial2 (fun z ↦ c * g z) q = c * partial2 g q :=
  deriv_const_mul_field c

@[simp] lemma partial2_fst : partial2 (fun z : ℝ × ℝ ↦ z.1) q = 0 := by simp [p2d]

@[simp] lemma partial2_snd : partial2 (fun z : ℝ × ℝ ↦ z.2) q = 1 := by simp [p2d]
end Basic2

variable {g₁ g₂ : ℝ × ℝ → ℝ} {q : ℝ × ℝ}

lemma partial1_of_hasFDerivAt {L : ℝ × ℝ →L[ℝ] ℝ} (hg : HasFDerivAt g₁ L q) :
    partial1 g₁ q = L (1, 0) := (hg.comp_hasDerivAt q.1 (hasDerivAt_line1 q)).deriv

lemma partial2_of_hasFDerivAt {L : ℝ × ℝ →L[ℝ] ℝ} (hg : HasFDerivAt g₁ L q) :
    partial2 g₁ q = L (0, 1) := (hg.comp_hasDerivAt q.2 (hasDerivAt_line2 q)).deriv

lemma partial1_eq_fderiv (hg : DifferentiableAt ℝ g₁ q) :
    partial1 g₁ q = fderiv ℝ g₁ q (1, 0) := partial1_of_hasFDerivAt hg.hasFDerivAt

lemma partial2_eq_fderiv (hg : DifferentiableAt ℝ g₁ q) :
    partial2 g₁ q = fderiv ℝ g₁ q (0, 1) := partial2_of_hasFDerivAt hg.hasFDerivAt

lemma hasDerivAt_slice1 (hg : DifferentiableAt ℝ g₁ q) :
    HasDerivAt (fun τ : ℝ ↦ g₁ (τ, q.2)) (partial1 g₁ q) q.1 := by
  rw [partial1_eq_fderiv hg]; exact hg.hasFDerivAt.comp_hasDerivAt q.1 (hasDerivAt_line1 q)

lemma hasDerivAt_slice2 (hg : DifferentiableAt ℝ g₁ q) :
    HasDerivAt (fun τ : ℝ ↦ g₁ (q.1, τ)) (partial2 g₁ q) q.2 := by
  rw [partial2_eq_fderiv hg]; exact hg.hasFDerivAt.comp_hasDerivAt q.2 (hasDerivAt_line2 q)

/-- Coordinate expansion of the Fréchet derivative on `ℝ × ℝ`. -/
theorem fderiv_prod2_eq_coord_sum (hg : DifferentiableAt ℝ g₁ q) (δ : ℝ × ℝ) :
    fderiv ℝ g₁ q δ = partial1 g₁ q * δ.1 + partial2 g₁ q * δ.2 := by
  conv_lhs => rw [decomp_coord2 δ]
  simp only [map_add, map_smul, smul_eq_mul, partial1_eq_fderiv hg, partial2_eq_fderiv hg]
  ring

lemma partial1_add (h1 : DifferentiableAt ℝ g₁ q) (h2 : DifferentiableAt ℝ g₂ q) :
    partial1 (fun z ↦ g₁ z + g₂ z) q = partial1 g₁ q + partial1 g₂ q :=
  ((hasDerivAt_slice1 h1).add (hasDerivAt_slice1 h2)).deriv

lemma partial1_sub (h1 : DifferentiableAt ℝ g₁ q) (h2 : DifferentiableAt ℝ g₂ q) :
    partial1 (fun z ↦ g₁ z - g₂ z) q = partial1 g₁ q - partial1 g₂ q :=
  ((hasDerivAt_slice1 h1).sub (hasDerivAt_slice1 h2)).deriv

lemma partial1_mul (h1 : DifferentiableAt ℝ g₁ q) (h2 : DifferentiableAt ℝ g₂ q) :
    partial1 (fun z ↦ g₁ z * g₂ z) q = partial1 g₁ q * g₂ q + g₁ q * partial1 g₂ q :=
  ((hasDerivAt_slice1 h1).mul (hasDerivAt_slice1 h2)).deriv

lemma partial2_add (h1 : DifferentiableAt ℝ g₁ q) (h2 : DifferentiableAt ℝ g₂ q) :
    partial2 (fun z ↦ g₁ z + g₂ z) q = partial2 g₁ q + partial2 g₂ q :=
  ((hasDerivAt_slice2 h1).add (hasDerivAt_slice2 h2)).deriv

lemma partial2_sub (h1 : DifferentiableAt ℝ g₁ q) (h2 : DifferentiableAt ℝ g₂ q) :
    partial2 (fun z ↦ g₁ z - g₂ z) q = partial2 g₁ q - partial2 g₂ q :=
  ((hasDerivAt_slice2 h1).sub (hasDerivAt_slice2 h2)).deriv

lemma partial2_mul (h1 : DifferentiableAt ℝ g₁ q) (h2 : DifferentiableAt ℝ g₂ q) :
    partial2 (fun z ↦ g₁ z * g₂ z) q = partial2 g₁ q * g₂ q + g₁ q * partial2 g₂ q :=
  ((hasDerivAt_slice2 h1).mul (hasDerivAt_slice2 h2)).deriv

lemma partial1_congr_nhds (h : g₁ =ᶠ[𝓝 q] g₂) : partial1 g₁ q = partial1 g₂ q :=
  (h.comp_tendsto (hasDerivAt_line1 q).continuousAt.tendsto).deriv_eq

lemma partial2_congr_nhds (h : g₁ =ᶠ[𝓝 q] g₂) : partial2 g₁ q = partial2 g₂ q :=
  (h.comp_tendsto (hasDerivAt_line2 q).continuousAt.tendsto).deriv_eq

private lemma ev_diff_of_contDiffAt_succ {n : ℕ∞ω} (hg : ContDiffAt ℝ (n + 1) g₁ q) :
    ∀ᶠ z in 𝓝 q, DifferentiableAt ℝ g₁ z := by
  have h1 : ContDiffAt ℝ 1 g₁ q := hg.of_le (by simp)
  exact (h1.eventually (by norm_num)).mono fun _ hz ↦ hz.differentiableAt one_ne_zero

/-- If `g` is `C^{n+1}` at `q`, then `partial1 g` is `C^n` at `q`. -/
theorem contDiffAt_partial1 {n : ℕ∞ω} (hg : ContDiffAt ℝ (n + 1) g₁ q) :
    ContDiffAt ℝ n (partial1 g₁) q :=
  ((hg.fderiv_right le_rfl).clm_apply contDiffAt_const).congr_of_eventuallyEq
    ((ev_diff_of_contDiffAt_succ hg).mono fun _ hz ↦ partial1_eq_fderiv hz)

/-- If `g` is `C^{n+1}` at `q`, then `partial2 g` is `C^n` at `q`. -/
theorem contDiffAt_partial2 {n : ℕ∞ω} (hg : ContDiffAt ℝ (n + 1) g₁ q) :
    ContDiffAt ℝ n (partial2 g₁) q :=
  ((hg.fderiv_right le_rfl).clm_apply contDiffAt_const).congr_of_eventuallyEq
    ((ev_diff_of_contDiffAt_succ hg).mono fun _ hz ↦ partial2_eq_fderiv hz)

lemma differentiableAt_partial1 (hg : ContDiffAt ℝ 2 g₁ q) : DifferentiableAt ℝ (partial1 g₁) q :=
  (contDiffAt_partial1 hg).differentiableAt one_ne_zero

lemma differentiableAt_partial2 (hg : ContDiffAt ℝ 2 g₁ q) : DifferentiableAt ℝ (partial2 g₁) q :=
  (contDiffAt_partial2 hg).differentiableAt one_ne_zero

private lemma partial1_fderiv_apply (hg : ContDiffAt ℝ 2 g₁ q) (e : ℝ × ℝ) :
    partial1 (fun z ↦ fderiv ℝ g₁ z e) q = fderiv ℝ (fderiv ℝ g₁) q (1, 0) e := by
  simpa using partial1_of_hasFDerivAt ((hg.fderiv_right le_rfl).differentiableAt
    one_ne_zero |>.hasFDerivAt.clm_apply (hasFDerivAt_const e q))

private lemma partial2_fderiv_apply (hg : ContDiffAt ℝ 2 g₁ q) (e : ℝ × ℝ) :
    partial2 (fun z ↦ fderiv ℝ g₁ z e) q = fderiv ℝ (fderiv ℝ g₁) q (0, 1) e := by
  simpa using partial2_of_hasFDerivAt ((hg.fderiv_right le_rfl).differentiableAt
    one_ne_zero |>.hasFDerivAt.clm_apply (hasFDerivAt_const e q))

/-- Schwarz symmetry `∂_1 ∂_2 g = ∂_2 ∂_1 g` at a `C²` point on `ℝ × ℝ`. -/
theorem partial1_partial2_eq (hg : ContDiffAt ℝ 2 g₁ q) :
    partial1 (partial2 g₁) q = partial2 (partial1 g₁) q := by
  have hev := ev_diff_of_contDiffAt_succ (n := 1) hg
  rw [partial1_congr_nhds (hev.mono fun _ hz ↦ partial2_eq_fderiv hz),
    partial2_congr_nhds (hev.mono fun _ hz ↦ partial1_eq_fderiv hz),
    partial1_fderiv_apply hg, partial2_fderiv_apply hg]
  exact (hg.isSymmSndFDerivAt (by simp)).eq _ _

end Partials2

/-! ### 2. Generalized reaction-diffusion-convection (G-RDC) differential function -/

/-- The second-order G-RDC differential function
`Δ = u_t - (f_x u_x + f_u u_x² + f u_{xx} + h u_x + k)` representing
`u_t = (f(x, u) u_x)_x + h(x, u) u_x + k(x, u)`. -/
noncomputable def grdcDelta (f h k : ℝ × ℝ → ℝ) (q2 : Jet2Pt2D) : ℝ :=
  q2.2.1.2 - (partial1 f (q2.1.1, q2.1.2.2) * q2.2.1.1 +
    partial2 f (q2.1.1, q2.1.2.2) * q2.2.1.1 ^ 2 + f (q2.1.1, q2.1.2.2) * q2.2.2.1 +
    h (q2.1.1, q2.1.2.2) * q2.2.1.1 + k (q2.1.1, q2.1.2.2))

lemma grdcDelta_def (f h k : ℝ × ℝ → ℝ) (q2 : Jet2Pt2D) : grdcDelta f h k q2 =
    q2.2.1.2 - (partial1 f (q2.1.1, q2.1.2.2) * q2.2.1.1 +
      partial2 f (q2.1.1, q2.1.2.2) * q2.2.1.1 ^ 2 + f (q2.1.1, q2.1.2.2) * q2.2.2.1 +
      h (q2.1.1, q2.1.2.2) * q2.2.1.1 + k (q2.1.1, q2.1.2.2)) := by rfl

lemma grdcDelta_eq_zero_iff (f h k : ℝ × ℝ → ℝ) (q2 : Jet2Pt2D) :
    grdcDelta f h k q2 = 0 ↔ q2.2.1.2 =
      partial1 f (q2.1.1, q2.1.2.2) * q2.2.1.1 + partial2 f (q2.1.1, q2.1.2.2) * q2.2.1.1 ^ 2 +
        f (q2.1.1, q2.1.2.2) * q2.2.2.1 + h (q2.1.1, q2.1.2.2) * q2.2.1.1 +
        k (q2.1.1, q2.1.2.2) := by
  rw [grdcDelta_def, sub_eq_zero]

/-- On the second jet extension of a function `u : ℝ × ℝ → ℝ` that is twice differentiable in `x`,
`grdcDelta` evaluates to `u_t - ((f(x, u) u_x)_x + h(x, u) u_x + k(x, u))`. -/
theorem grdcDelta_jet2Ext2D_eq (f h k u : ℝ × ℝ → ℝ) {x t : ℝ}
    (hu_x : DifferentiableAt ℝ (fun τ ↦ u (τ, t)) x)
    (hu_xx : DifferentiableAt ℝ (fun ξ ↦ deriv (fun τ ↦ u (τ, t)) ξ) x)
    (hf : DifferentiableAt ℝ f (x, u (x, t))) :
    grdcDelta f h k (jet2Ext2D u x t) = deriv (fun τ ↦ u (x, τ)) t -
      (deriv (fun ξ ↦ f (ξ, u (ξ, t)) * deriv (fun τ ↦ u (τ, t)) ξ) x +
        h (x, u (x, t)) * deriv (fun τ ↦ u (τ, t)) x + k (x, u (x, t))) := by
  have hcomp : HasDerivAt (fun ξ ↦ f (ξ, u (ξ, t)))
      (partial1 f (x, u (x, t)) * 1 +
        partial2 f (x, u (x, t)) * deriv (fun τ ↦ u (τ, t)) x) x := by
    have hd := hf.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk hu_x.hasDerivAt)
    rwa [fderiv_prod2_eq_coord_sum hf] at hd
  have hprod : deriv (fun ξ ↦ f (ξ, u (ξ, t)) * deriv (fun τ ↦ u (τ, t)) ξ) x =
      (partial1 f (x, u (x, t)) * 1 + partial2 f (x, u (x, t)) * deriv (fun τ ↦ u (τ, t)) x) *
        deriv (fun τ ↦ u (τ, t)) x +
      f (x, u (x, t)) * deriv (fun ξ ↦ deriv (fun τ ↦ u (τ, t)) ξ) x :=
    (hcomp.mul hu_xx.hasDerivAt).deriv
  rw [grdcDelta_def, jet2Ext2D_fst, jet2Ext2D_snd_fst, jet2Ext2D_snd_snd_fst, hprod]
  ring

/-! ### 3. Second prolongation identity for `grdcDelta` -/

section ProlongGrdc

private noncomputable def projXUCLM : Jet2Pt2D →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) ((ℝ × ℝ) × (ℝ × ℝ × ℝ)))
    |>.prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) ((ℝ × ℝ) × (ℝ × ℝ × ℝ)))))

private lemma hasFDerivAt_comp_projXU {g : ℝ × ℝ → ℝ} {q2 : Jet2Pt2D}
    (hg : DifferentiableAt ℝ g (q2.1.1, q2.1.2.2)) :
    HasFDerivAt (fun q : Jet2Pt2D ↦ g (q.1.1, q.1.2.2))
      ((fderiv ℝ g (q2.1.1, q2.1.2.2)).comp projXUCLM) q2 :=
  hg.hasFDerivAt.comp q2 projXUCLM.hasFDerivAt

private lemma fderiv_comp_projXU_apply {g : ℝ × ℝ → ℝ} {q2 v : Jet2Pt2D}
    (hg : DifferentiableAt ℝ g (q2.1.1, q2.1.2.2)) :
    fderiv ℝ g (q2.1.1, q2.1.2.2) (projXUCLM v) =
      partial1 g (q2.1.1, q2.1.2.2) * v.1.1 + partial2 g (q2.1.1, q2.1.2.2) * v.1.2.2 := by
  simp [projXUCLM, fderiv_prod2_eq_coord_sum hg]

/-- Exact second prolongation action `X^{(2)}(grdcDelta f h k)` at any 2-jet point `q2`. -/
theorem prolong2Action_grdcDelta_eq {f h k : ℝ × ℝ → ℝ} {X : PointVectorField2D} {q2 : Jet2Pt2D}
    (hf : ContDiffAt ℝ 2 f (q2.1.1, q2.1.2.2))
    (hh : DifferentiableAt ℝ h (q2.1.1, q2.1.2.2))
    (hk : DifferentiableAt ℝ k (q2.1.1, q2.1.2.2)) :
    X.prolong2Action (grdcDelta f h k) q2 = X.prolongT (j2ToJ1 q2) -
      ((partial1 (partial1 f) (q2.1.1, q2.1.2.2) * q2.2.1.1 +
          partial1 (partial2 f) (q2.1.1, q2.1.2.2) * q2.2.1.1 ^ 2 +
          partial1 f (q2.1.1, q2.1.2.2) * q2.2.2.1 +
          partial1 h (q2.1.1, q2.1.2.2) * q2.2.1.1 +
          partial1 k (q2.1.1, q2.1.2.2)) * X.xi q2.1 +
        (partial1 (partial2 f) (q2.1.1, q2.1.2.2) * q2.2.1.1 +
          partial2 (partial2 f) (q2.1.1, q2.1.2.2) * q2.2.1.1 ^ 2 +
          partial2 f (q2.1.1, q2.1.2.2) * q2.2.2.1 +
          partial2 h (q2.1.1, q2.1.2.2) * q2.2.1.1 +
          partial2 k (q2.1.1, q2.1.2.2)) * X.phi q2.1 +
        (partial1 f (q2.1.1, q2.1.2.2) + 2 * partial2 f (q2.1.1, q2.1.2.2) * q2.2.1.1 +
          h (q2.1.1, q2.1.2.2)) * X.prolongX (j2ToJ1 q2) +
        f (q2.1.1, q2.1.2.2) * X.prolongXX q2) := by
  have hfx := hasFDerivAt_comp_projXU (differentiableAt_partial1 hf)
  have hfu := hasFDerivAt_comp_projXU (differentiableAt_partial2 hf)
  have hf0 := hasFDerivAt_comp_projXU (hf.differentiableAt (by norm_num))
  have hh0 := hasFDerivAt_comp_projXU hh
  have hk0 := hasFDerivAt_comp_projXU hk
  have hux := (hasFDerivAt_snd (𝕜 := ℝ) (p := q2)).fst.fst
  have hut := (hasFDerivAt_snd (𝕜 := ℝ) (p := q2)).fst.snd
  have huxx := (hasFDerivAt_snd (𝕜 := ℝ) (p := q2)).snd.fst
  have hd : HasFDerivAt (grdcDelta f h k) _ q2 :=
    hut.sub (((((hfx.mul hux).add (hfu.mul (hux.pow 2))).add (hf0.mul huxx)).add
      (hh0.mul hux)).add hk0)
  rw [PointVectorField2D.prolong2Action_def, hd.fderiv]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply, smul_eq_mul]
  rw [fderiv_comp_projXU_apply (differentiableAt_partial1 hf),
    fderiv_comp_projXU_apply (differentiableAt_partial2 hf),
    fderiv_comp_projXU_apply (hf.differentiableAt (by norm_num)),
    fderiv_comp_projXU_apply hh, fderiv_comp_projXU_apply hk, partial1_partial2_eq hf]
  ring

/-- Full expanded polynomial representation of `X^{(2)}(grdcDelta f h k)` in the jet derivative
monomials before enforcing the PDE shell relation. -/
theorem prolong2Action_grdcDelta_expanded {f h k : ℝ × ℝ → ℝ} {X : PointVectorField2D}
    {q2 : Jet2Pt2D} (hf : ContDiffAt ℝ 2 f (q2.1.1, q2.1.2.2))
    (hh : DifferentiableAt ℝ h (q2.1.1, q2.1.2.2))
    (hk : DifferentiableAt ℝ k (q2.1.1, q2.1.2.2))
    (hxi : ContDiffAt ℝ 2 X.xi q2.1) (heta : ContDiffAt ℝ 2 X.eta q2.1)
    (hphi : ContDiffAt ℝ 2 X.phi q2.1) :
    X.prolong2Action (grdcDelta f h k) q2 =
      (partialT X.phi q2.1 - partial1 k (q2.1.1, q2.1.2.2) * X.xi q2.1 -
        partial2 k (q2.1.1, q2.1.2.2) * X.phi q2.1 -
        (partial1 f (q2.1.1, q2.1.2.2) + h (q2.1.1, q2.1.2.2)) * partialX X.phi q2.1 -
        f (q2.1.1, q2.1.2.2) * partialX (partialX X.phi) q2.1) +
      (-partialT X.xi q2.1 -
        (partial1 (partial1 f) (q2.1.1, q2.1.2.2) + partial1 h (q2.1.1, q2.1.2.2)) * X.xi q2.1 -
        (partial1 (partial2 f) (q2.1.1, q2.1.2.2) + partial2 h (q2.1.1, q2.1.2.2)) * X.phi q2.1 -
        (partial1 f (q2.1.1, q2.1.2.2) + h (q2.1.1, q2.1.2.2)) *
          (partialU X.phi q2.1 - partialX X.xi q2.1) -
        2 * partial2 f (q2.1.1, q2.1.2.2) * partialX X.phi q2.1 -
        f (q2.1.1, q2.1.2.2) *
          (2 * partialX (partialU X.phi) q2.1 - partialX (partialX X.xi) q2.1)) * q2.2.1.1 +
      ((partialU X.phi q2.1 - partialT X.eta q2.1) +
        (partial1 f (q2.1.1, q2.1.2.2) + h (q2.1.1, q2.1.2.2)) * partialX X.eta q2.1 +
        f (q2.1.1, q2.1.2.2) * partialX (partialX X.eta) q2.1) * q2.2.1.2 +
      (-partialU X.xi q2.1 +
        (partial1 f (q2.1.1, q2.1.2.2) + h (q2.1.1, q2.1.2.2)) * partialU X.eta q2.1 +
        2 * partial2 f (q2.1.1, q2.1.2.2) * partialX X.eta q2.1 +
        2 * f (q2.1.1, q2.1.2.2) * partialX (partialU X.eta) q2.1) * (q2.2.1.1 * q2.2.1.2) +
      (-partialU X.eta q2.1) * q2.2.1.2 ^ 2 +
      (-partial1 (partial2 f) (q2.1.1, q2.1.2.2) * X.xi q2.1 -
        partial2 (partial2 f) (q2.1.1, q2.1.2.2) * X.phi q2.1 +
        (partial1 f (q2.1.1, q2.1.2.2) + h (q2.1.1, q2.1.2.2)) * partialU X.xi q2.1 -
        2 * partial2 f (q2.1.1, q2.1.2.2) * (partialU X.phi q2.1 - partialX X.xi q2.1) -
        f (q2.1.1, q2.1.2.2) *
          (partialU (partialU X.phi) q2.1 - 2 * partialX (partialU X.xi) q2.1)) * q2.2.1.1 ^ 2 +
      (2 * partial2 f (q2.1.1, q2.1.2.2) * partialU X.xi q2.1 +
        f (q2.1.1, q2.1.2.2) * partialU (partialU X.xi) q2.1) * q2.2.1.1 ^ 3 +
      (2 * partial2 f (q2.1.1, q2.1.2.2) * partialU X.eta q2.1 +
        f (q2.1.1, q2.1.2.2) * partialU (partialU X.eta) q2.1) * (q2.2.1.1 ^ 2 * q2.2.1.2) +
      (-partial1 f (q2.1.1, q2.1.2.2) * X.xi q2.1 - partial2 f (q2.1.1, q2.1.2.2) * X.phi q2.1 -
        f (q2.1.1, q2.1.2.2) * (partialU X.phi q2.1 - 2 * partialX X.xi q2.1)) * q2.2.2.1 +
      2 * f (q2.1.1, q2.1.2.2) * partialX X.eta q2.1 * q2.2.2.2.1 +
      2 * f (q2.1.1, q2.1.2.2) * partialU X.eta q2.1 * (q2.2.1.1 * q2.2.2.2.1) +
      3 * f (q2.1.1, q2.1.2.2) * partialU X.xi q2.1 * (q2.2.1.1 * q2.2.2.1) +
      f (q2.1.1, q2.1.2.2) * partialU X.eta q2.1 * (q2.2.1.2 * q2.2.2.1) := by
  have hxid : DifferentiableAt ℝ X.xi (j2ToJ1 q2).1 :=
    j2ToJ1_fst q2 ▸ hxi.differentiableAt (by norm_num)
  have hetad : DifferentiableAt ℝ X.eta (j2ToJ1 q2).1 :=
    j2ToJ1_fst q2 ▸ heta.differentiableAt (by norm_num)
  have hphid : DifferentiableAt ℝ X.phi (j2ToJ1 q2).1 :=
    j2ToJ1_fst q2 ▸ hphi.differentiableAt (by norm_num)
  rw [prolong2Action_grdcDelta_eq hf hh hk,
    PointVectorField2D.prolongT_eq_coord_sum hxid hetad hphid,
    PointVectorField2D.prolongX_eq_coord_sum hxid hetad hphid,
    PointVectorField2D.prolongXX_eq_coord_sum hxi heta hphi]
  simp only [j2ToJ1_fst, j2ToJ1_snd]
  ring

/-- On-shell prolongation identity for `grdcDelta`: substituting
`u_t = f_{x} u_x + f_u u_x^2 + f u_{xx} + h u_x + k` cancels all `u_{xx}^2` terms. -/
theorem prolong2Action_grdcDelta_on_shell {f h k : ℝ × ℝ → ℝ} {X : PointVectorField2D}
    {q2 : Jet2Pt2D} (hf : ContDiffAt ℝ 2 f (q2.1.1, q2.1.2.2))
    (hh : DifferentiableAt ℝ h (q2.1.1, q2.1.2.2))
    (hk : DifferentiableAt ℝ k (q2.1.1, q2.1.2.2))
    (hxi : ContDiffAt ℝ 2 X.xi q2.1) (heta : ContDiffAt ℝ 2 X.eta q2.1)
    (hphi : ContDiffAt ℝ 2 X.phi q2.1) (hΔ : grdcDelta f h k q2 = 0) :
    let p := q2.1
    let xu := (p.1, p.2.2)
    let ux := q2.2.1.1
    let uxx := q2.2.2.1
    let uxt := q2.2.2.2.1
    let B := partial1 f xu * ux + partial2 f xu * ux ^ 2 + h xu * ux + k xu
    X.prolong2Action (grdcDelta f h k) q2 =
      2 * f xu * (partialX X.eta p + partialU X.eta p * ux) * uxt +
      (f xu * (2 * partialX X.xi p - partialT X.eta p) -
        (partial1 f xu * X.xi p + partial2 f xu * X.phi p) +
        2 * f xu * partialU X.xi p * ux +
        f xu ^ 2 * (partialX (partialX X.eta) p + 2 * partialX (partialU X.eta) p * ux +
          partialU (partialU X.eta) p * ux ^ 2) +
        f xu * (partialX X.eta p + partialU X.eta p * ux) *
          (partial1 f xu + 2 * partial2 f xu * ux + h xu) -
        f xu * partialU X.eta p * B) * uxx +
      (partialT X.phi p - partialT X.xi p * ux +
        (partialU X.phi p - partialT X.eta p - partialU X.xi p * ux) * B -
        partialU X.eta p * B ^ 2 -
        f xu * (partialX (partialX X.phi) p +
          (2 * partialX (partialU X.phi) p - partialX (partialX X.xi) p) * ux +
          (partialU (partialU X.phi) p - 2 * partialX (partialU X.xi) p) * ux ^ 2 -
          partialU (partialU X.xi) p * ux ^ 3 -
          (partialX (partialX X.eta) p + 2 * partialX (partialU X.eta) p * ux +
            partialU (partialU X.eta) p * ux ^ 2) * B) -
        (partial1 f xu + 2 * partial2 f xu * ux + h xu) *
          (partialX X.phi p + (partialU X.phi p - partialX X.xi p) * ux -
            partialU X.xi p * ux ^ 2 -
            (partialX X.eta p + partialU X.eta p * ux) * B) -
        X.xi p * (partial1 (partial2 f) xu * ux ^ 2 +
          (partial1 (partial1 f) xu + partial1 h xu) * ux + partial1 k xu) -
        X.phi p * (partial2 (partial2 f) xu * ux ^ 2 +
          (partial1 (partial2 f) xu + partial2 h xu) * ux + partial2 k xu)) := by
  dsimp only
  have hut := (grdcDelta_eq_zero_iff f h k q2).mp hΔ
  rw [prolong2Action_grdcDelta_expanded hf hh hk hxi heta hphi, hut]
  ring

/-- Reduced on-shell prolongation identity when `η_x = η_u = ξ_u = 0` and their relevant second
partials vanish at `q2.1`. -/
theorem prolong2Action_grdcDelta_on_shell_reduced {f h k : ℝ × ℝ → ℝ} {X : PointVectorField2D}
    {q2 : Jet2Pt2D} (hf : ContDiffAt ℝ 2 f (q2.1.1, q2.1.2.2))
    (hh : DifferentiableAt ℝ h (q2.1.1, q2.1.2.2))
    (hk : DifferentiableAt ℝ k (q2.1.1, q2.1.2.2))
    (hxi : ContDiffAt ℝ 2 X.xi q2.1) (heta : ContDiffAt ℝ 2 X.eta q2.1)
    (hphi : ContDiffAt ℝ 2 X.phi q2.1) (hΔ : grdcDelta f h k q2 = 0)
    (h1 : partialX X.eta q2.1 = 0) (h2 : partialU X.eta q2.1 = 0)
    (h3 : partialU X.xi q2.1 = 0)
    (h4 : partialX (partialX X.eta) q2.1 = 0) (h5 : partialX (partialU X.eta) q2.1 = 0)
    (h6 : partialU (partialU X.eta) q2.1 = 0)
    (h7 : partialX (partialU X.xi) q2.1 = 0) (h8 : partialU (partialU X.xi) q2.1 = 0) :
    let p := q2.1
    let xu := (p.1, p.2.2)
    X.prolong2Action (grdcDelta f h k) q2 =
      (f xu * (2 * partialX X.xi p - partialT X.eta p) -
        partial1 f xu * X.xi p - partial2 f xu * X.phi p) * q2.2.2.1 +
      (-f xu * partialU (partialU X.phi) p +
        partial2 f xu * (2 * partialX X.xi p - partialT X.eta p - partialU X.phi p) -
        (partial1 (partial2 f) xu * X.xi p + partial2 (partial2 f) xu * X.phi p)) *
          q2.2.1.1 ^ 2 +
      (-partialT X.xi p - f xu * (2 * partialX (partialU X.phi) p - partialX (partialX X.xi) p) +
        (partial1 f xu + h xu) * (partialX X.xi p - partialT X.eta p) -
        2 * partial2 f xu * partialX X.phi p -
        (partial1 (partial1 f) xu + partial1 h xu) * X.xi p -
        (partial1 (partial2 f) xu + partial2 h xu) * X.phi p) * q2.2.1.1 +
      (partialT X.phi p - f xu * partialX (partialX X.phi) p -
        (partial1 f xu + h xu) * partialX X.phi p +
        (partialU X.phi p - partialT X.eta p) * k xu -
        partial1 k xu * X.xi p - partial2 k xu * X.phi p) := by
  dsimp only
  rw [prolong2Action_grdcDelta_on_shell hf hh hk hxi heta hphi hΔ,
    h1, h2, h3, h4, h5, h6, h7, h8]
  ring

end ProlongGrdc

/-! ### 4. Determining PDE systems for G-RDC equations -/

/-- Pointwise determining PDE system at `p = (x, t, u)` for Lie point symmetries of the
nondegenerate G-RDC equation `u_t = (f(x, u) u_x)_x + h(x, u) u_x + k(x, u)`. -/
def IsGrdcDeterminingAt (f h k : ℝ × ℝ → ℝ) (X : PointVectorField2D) (p : ℝ × ℝ × ℝ) : Prop :=
  partialX X.eta p = 0 ∧
  partialU X.eta p = 0 ∧
  partialU X.xi p = 0 ∧
  partialU (partialU X.phi) p = 0 ∧
  partial1 f (p.1, p.2.2) * X.xi p + partial2 f (p.1, p.2.2) * X.phi p +
    f (p.1, p.2.2) * (partialT X.eta p - 2 * partialX X.xi p) = 0 ∧
  partial1 (partial2 f) (p.1, p.2.2) * X.xi p +
    partial2 (partial2 f) (p.1, p.2.2) * X.phi p +
    partial2 f (p.1, p.2.2) * (partialU X.phi p + partialT X.eta p - 2 * partialX X.xi p) = 0 ∧
  partialT X.xi p +
    (partial1 (partial1 f) (p.1, p.2.2) + partial1 h (p.1, p.2.2)) * X.xi p +
    (partial1 (partial2 f) (p.1, p.2.2) + partial2 h (p.1, p.2.2)) * X.phi p +
    (partial1 f (p.1, p.2.2) + h (p.1, p.2.2)) * (partialT X.eta p - partialX X.xi p) +
    2 * partial2 f (p.1, p.2.2) * partialX X.phi p +
    2 * f (p.1, p.2.2) * partialX (partialU X.phi) p -
    f (p.1, p.2.2) * partialX (partialX X.xi) p = 0 ∧
  partialT X.phi p -
    (partial1 f (p.1, p.2.2) + h (p.1, p.2.2)) * partialX X.phi p -
    f (p.1, p.2.2) * partialX (partialX X.phi) p -
    partial1 k (p.1, p.2.2) * X.xi p - partial2 k (p.1, p.2.2) * X.phi p +
    k (p.1, p.2.2) * (partialU X.phi p - partialT X.eta p) = 0

lemma isGrdcDeterminingAt_def (f h k : ℝ × ℝ → ℝ) (X : PointVectorField2D) (p : ℝ × ℝ × ℝ) :
    IsGrdcDeterminingAt f h k X p = (
      partialX X.eta p = 0 ∧
      partialU X.eta p = 0 ∧
      partialU X.xi p = 0 ∧
      partialU (partialU X.phi) p = 0 ∧
      partial1 f (p.1, p.2.2) * X.xi p + partial2 f (p.1, p.2.2) * X.phi p +
        f (p.1, p.2.2) * (partialT X.eta p - 2 * partialX X.xi p) = 0 ∧
      partial1 (partial2 f) (p.1, p.2.2) * X.xi p +
        partial2 (partial2 f) (p.1, p.2.2) * X.phi p +
        partial2 f (p.1, p.2.2) * (partialU X.phi p + partialT X.eta p - 2 * partialX X.xi p) = 0 ∧
      partialT X.xi p +
        (partial1 (partial1 f) (p.1, p.2.2) + partial1 h (p.1, p.2.2)) * X.xi p +
        (partial1 (partial2 f) (p.1, p.2.2) + partial2 h (p.1, p.2.2)) * X.phi p +
        (partial1 f (p.1, p.2.2) + h (p.1, p.2.2)) * (partialT X.eta p - partialX X.xi p) +
        2 * partial2 f (p.1, p.2.2) * partialX X.phi p +
        2 * f (p.1, p.2.2) * partialX (partialU X.phi) p -
        f (p.1, p.2.2) * partialX (partialX X.xi) p = 0 ∧
      partialT X.phi p -
        (partial1 f (p.1, p.2.2) + h (p.1, p.2.2)) * partialX X.phi p -
        f (p.1, p.2.2) * partialX (partialX X.phi) p -
        partial1 k (p.1, p.2.2) * X.xi p - partial2 k (p.1, p.2.2) * X.phi p +
        k (p.1, p.2.2) * (partialU X.phi p - partialT X.eta p) = 0) := by rfl

@[simp, grind =]
lemma isGrdcDeterminingAt_iff (f h k : ℝ × ℝ → ℝ) (X : PointVectorField2D) (p : ℝ × ℝ × ℝ) :
    IsGrdcDeterminingAt f h k X p ↔ (
      partialX X.eta p = 0 ∧
      partialU X.eta p = 0 ∧
      partialU X.xi p = 0 ∧
      partialU (partialU X.phi) p = 0 ∧
      partial1 f (p.1, p.2.2) * X.xi p + partial2 f (p.1, p.2.2) * X.phi p +
        f (p.1, p.2.2) * (partialT X.eta p - 2 * partialX X.xi p) = 0 ∧
      partial1 (partial2 f) (p.1, p.2.2) * X.xi p +
        partial2 (partial2 f) (p.1, p.2.2) * X.phi p +
        partial2 f (p.1, p.2.2) * (partialU X.phi p + partialT X.eta p - 2 * partialX X.xi p) = 0 ∧
      partialT X.xi p +
        (partial1 (partial1 f) (p.1, p.2.2) + partial1 h (p.1, p.2.2)) * X.xi p +
        (partial1 (partial2 f) (p.1, p.2.2) + partial2 h (p.1, p.2.2)) * X.phi p +
        (partial1 f (p.1, p.2.2) + h (p.1, p.2.2)) * (partialT X.eta p - partialX X.xi p) +
        2 * partial2 f (p.1, p.2.2) * partialX X.phi p +
        2 * f (p.1, p.2.2) * partialX (partialU X.phi) p -
        f (p.1, p.2.2) * partialX (partialX X.xi) p = 0 ∧
      partialT X.phi p -
        (partial1 f (p.1, p.2.2) + h (p.1, p.2.2)) * partialX X.phi p -
        f (p.1, p.2.2) * partialX (partialX X.phi) p -
        partial1 k (p.1, p.2.2) * X.xi p - partial2 k (p.1, p.2.2) * X.phi p +
        k (p.1, p.2.2) * (partialU X.phi p - partialT X.eta p) = 0) := Iff.rfl

section DeterminingProofs

private noncomputable def mkGrdcOnShell (f h k : ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ)
    (ux uxx uxt : ℝ) : Jet2Pt2D :=
  (p, (ux, partial1 f (p.1, p.2.2) * ux + partial2 f (p.1, p.2.2) * ux ^ 2 +
    f (p.1, p.2.2) * uxx + h (p.1, p.2.2) * ux + k (p.1, p.2.2)), (uxx, uxt, 0))

private lemma grdcDelta_mkGrdcOnShell (f h k : ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) (ux uxx uxt : ℝ) :
    grdcDelta f h k (mkGrdcOnShell f h k p ux uxx uxt) = 0 := by
  rw [grdcDelta_def, mkGrdcOnShell]; ring

private lemma diffAt_comp_xu {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hg : DifferentiableAt ℝ g (p.1, p.2.2)) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ g (q.1, q.2.2)) p :=
  hg.comp p (differentiableAt_fst.prodMk differentiableAt_snd.snd)

private lemma partialU_comp_xu (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    partialU (fun q : ℝ × ℝ × ℝ ↦ g (q.1, q.2.2)) p = partial2 g (p.1, p.2.2) := by
  rw [partialU_def, partial2_def]

private lemma partialX_zero_of_open {U : Set (ℝ × ℝ × ℝ)} {F : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hU : IsOpen U) (hp : p ∈ U) (hF : ∀ q ∈ U, F q = 0) : partialX F p = 0 := by
  rw [partialX_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hp) hF)]; simp

private lemma partialT_zero_of_open {U : Set (ℝ × ℝ × ℝ)} {F : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hU : IsOpen U) (hp : p ∈ U) (hF : ∀ q ∈ U, F q = 0) : partialT F p = 0 := by
  rw [partialT_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hp) hF)]; simp

private lemma partialU_zero_of_open {U : Set (ℝ × ℝ × ℝ)} {F : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hU : IsOpen U) (hp : p ∈ U) (hF : ∀ q ∈ U, F q = 0) : partialU F p = 0 := by
  rw [partialU_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hp) hF)]; simp

/-- Sufficiency of `IsGrdcDeterminingAt` on an open set `U` (without assuming `f ≠ 0`). -/
theorem isSecondOrderPdeSymmetryOn_grdcDelta_of_determining {U : Set (ℝ × ℝ × ℝ)}
    {f h k : ℝ × ℝ → ℝ} {X : PointVectorField2D} (hU : IsOpen U)
    (hf : ∀ p ∈ U, ContDiffAt ℝ 2 f (p.1, p.2.2))
    (hh : ∀ p ∈ U, DifferentiableAt ℝ h (p.1, p.2.2))
    (hk : ∀ p ∈ U, DifferentiableAt ℝ k (p.1, p.2.2))
    (hxi : ∀ p ∈ U, ContDiffAt ℝ 2 X.xi p)
    (heta : ∀ p ∈ U, ContDiffAt ℝ 2 X.eta p)
    (hphi : ∀ p ∈ U, ContDiffAt ℝ 2 X.phi p)
    (hdet : ∀ p ∈ U, IsGrdcDeterminingAt f h k X p) :
    IsSecondOrderPdeSymmetryOn U X (grdcDelta f h k) := by
  rw [isSecondOrderPdeSymmetryOn_iff]
  intro q2 hq2 hΔ
  set p := q2.1
  have h1 : ∀ q ∈ U, partialX X.eta q = 0 := fun q hq ↦ (hdet q hq).1
  have h2 : ∀ q ∈ U, partialU X.eta q = 0 := fun q hq ↦ (hdet q hq).2.1
  have h3 : ∀ q ∈ U, partialU X.xi q = 0 := fun q hq ↦ (hdet q hq).2.2.1
  have hdetp := hdet p hq2
  rw [isGrdcDeterminingAt_iff] at hdetp
  rcases hdetp with ⟨he1, he2, he3, he4, he5, he6, he7, he8⟩
  rw [prolong2Action_grdcDelta_on_shell_reduced (hf p hq2) (hh p hq2) (hk p hq2)
    (hxi p hq2) (heta p hq2) (hphi p hq2) hΔ he1 he2 he3
    (partialX_zero_of_open hU hq2 h1) (partialX_zero_of_open hU hq2 h2)
    (partialU_zero_of_open hU hq2 h2) (partialX_zero_of_open hU hq2 h3)
    (partialU_zero_of_open hU hq2 h3)]
  linear_combination (-q2.2.2.1) * he5 + (-q2.2.1.1 ^ 2 * f (p.1, p.2.2)) * he4 +
    (-q2.2.1.1 ^ 2) * he6 + (-q2.2.1.1) * he7 + he8

/-- Necessary and sufficient determining PDE system for nondegenerate G-RDC equations on an open
set `U` where `f ≠ 0`. -/
theorem isSecondOrderPdeSymmetryOn_grdcDelta_iff {U : Set (ℝ × ℝ × ℝ)} {f h k : ℝ × ℝ → ℝ}
    {X : PointVectorField2D} (hU : IsOpen U) (hf0 : ∀ p ∈ U, f (p.1, p.2.2) ≠ 0)
    (hf : ∀ p ∈ U, ContDiffAt ℝ 2 f (p.1, p.2.2))
    (hh : ∀ p ∈ U, DifferentiableAt ℝ h (p.1, p.2.2))
    (hk : ∀ p ∈ U, DifferentiableAt ℝ k (p.1, p.2.2))
    (hxi : ∀ p ∈ U, ContDiffAt ℝ 2 X.xi p)
    (heta : ∀ p ∈ U, ContDiffAt ℝ 2 X.eta p)
    (hphi : ∀ p ∈ U, ContDiffAt ℝ 2 X.phi p) :
    IsSecondOrderPdeSymmetryOn U X (grdcDelta f h k) ↔
      ∀ p ∈ U, IsGrdcDeterminingAt f h k X p := by
  refine ⟨?_, isSecondOrderPdeSymmetryOn_grdcDelta_of_determining hU hf hh hk hxi heta hphi⟩
  intro hsym
  rw [isSecondOrderPdeSymmetryOn_iff] at hsym
  have hetaX : ∀ q ∈ U, partialX X.eta q = 0 := fun q hq ↦ by
    have ha := hsym _ hq (grdcDelta_mkGrdcOnShell f h k q 0 0 1)
    have hb := hsym _ hq (grdcDelta_mkGrdcOnShell f h k q 0 0 0)
    rw [prolong2Action_grdcDelta_on_shell (hf q hq) (hh q hq) (hk q hq)
      (hxi q hq) (heta q hq) (hphi q hq) (grdcDelta_mkGrdcOnShell f h k q 0 0 1)] at ha
    rw [prolong2Action_grdcDelta_on_shell (hf q hq) (hh q hq) (hk q hq)
      (hxi q hq) (heta q hq) (hphi q hq) (grdcDelta_mkGrdcOnShell f h k q 0 0 0)] at hb
    have hdiff : 2 * f (q.1, q.2.2) * partialX X.eta q = 0 := by
      dsimp only [mkGrdcOnShell] at ha hb
      linear_combination ha - hb
    exact (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero two_ne_zero (hf0 q hq))
  have hetaU : ∀ q ∈ U, partialU X.eta q = 0 := fun q hq ↦ by
    have ha := hsym _ hq (grdcDelta_mkGrdcOnShell f h k q 1 0 1)
    have hb := hsym _ hq (grdcDelta_mkGrdcOnShell f h k q 1 0 0)
    rw [prolong2Action_grdcDelta_on_shell (hf q hq) (hh q hq) (hk q hq)
      (hxi q hq) (heta q hq) (hphi q hq) (grdcDelta_mkGrdcOnShell f h k q 1 0 1)] at ha
    rw [prolong2Action_grdcDelta_on_shell (hf q hq) (hh q hq) (hk q hq)
      (hxi q hq) (heta q hq) (hphi q hq) (grdcDelta_mkGrdcOnShell f h k q 1 0 0)] at hb
    have hdiff : 2 * f (q.1, q.2.2) * partialU X.eta q = 0 := by
      dsimp only [mkGrdcOnShell] at ha hb
      rw [hetaX q hq] at ha hb
      linear_combination ha - hb
    exact (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero two_ne_zero (hf0 q hq))
  have h5_all : ∀ q ∈ U, partial1 f (q.1, q.2.2) * X.xi q + partial2 f (q.1, q.2.2) * X.phi q +
      f (q.1, q.2.2) * (partialT X.eta q - 2 * partialX X.xi q) = 0 := fun q hq ↦ by
    have ha := hsym _ hq (grdcDelta_mkGrdcOnShell f h k q 0 1 0)
    have hb := hsym _ hq (grdcDelta_mkGrdcOnShell f h k q 0 0 0)
    rw [prolong2Action_grdcDelta_on_shell (hf q hq) (hh q hq) (hk q hq)
      (hxi q hq) (heta q hq) (hphi q hq) (grdcDelta_mkGrdcOnShell f h k q 0 1 0)] at ha
    rw [prolong2Action_grdcDelta_on_shell (hf q hq) (hh q hq) (hk q hq)
      (hxi q hq) (heta q hq) (hphi q hq) (grdcDelta_mkGrdcOnShell f h k q 0 0 0)] at hb
    dsimp only [mkGrdcOnShell] at ha hb
    rw [hetaX q hq, hetaU q hq, partialX_zero_of_open hU hq hetaX,
      partialX_zero_of_open hU hq hetaU, partialU_zero_of_open hU hq hetaU] at ha hb
    linear_combination -(ha - hb)
  have hxiU : ∀ q ∈ U, partialU X.xi q = 0 := fun q hq ↦ by
    have ha := hsym _ hq (grdcDelta_mkGrdcOnShell f h k q 1 1 0)
    have hb := hsym _ hq (grdcDelta_mkGrdcOnShell f h k q 1 0 0)
    rw [prolong2Action_grdcDelta_on_shell (hf q hq) (hh q hq) (hk q hq)
      (hxi q hq) (heta q hq) (hphi q hq) (grdcDelta_mkGrdcOnShell f h k q 1 1 0)] at ha
    rw [prolong2Action_grdcDelta_on_shell (hf q hq) (hh q hq) (hk q hq)
      (hxi q hq) (heta q hq) (hphi q hq) (grdcDelta_mkGrdcOnShell f h k q 1 0 0)] at hb
    dsimp only [mkGrdcOnShell] at ha hb
    rw [hetaX q hq, hetaU q hq, partialX_zero_of_open hU hq hetaX,
      partialX_zero_of_open hU hq hetaU, partialU_zero_of_open hU hq hetaU] at ha hb
    have hdiff : 2 * f (q.1, q.2.2) * partialU X.xi q = 0 := by
      linear_combination ha - hb + h5_all q hq
    exact (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero two_ne_zero (hf0 q hq))
  intro p hp
  have hetaXX := partialX_zero_of_open hU hp hetaX
  have hetaXU := partialX_zero_of_open hU hp hetaU
  have hetaUU := partialU_zero_of_open hU hp hetaU
  have hxiXU := partialX_zero_of_open hU hp hxiU
  have hxiUU := partialU_zero_of_open hU hp hxiU
  have hred (ux : ℝ) :
      (-f (p.1, p.2.2) * partialU (partialU X.phi) p +
        partial2 f (p.1, p.2.2) * (2 * partialX X.xi p - partialT X.eta p - partialU X.phi p) -
        (partial1 (partial2 f) (p.1, p.2.2) * X.xi p +
          partial2 (partial2 f) (p.1, p.2.2) * X.phi p)) * ux ^ 2 +
      (-partialT X.xi p - f (p.1, p.2.2) *
          (2 * partialX (partialU X.phi) p - partialX (partialX X.xi) p) +
        (partial1 f (p.1, p.2.2) + h (p.1, p.2.2)) * (partialX X.xi p - partialT X.eta p) -
        2 * partial2 f (p.1, p.2.2) * partialX X.phi p -
        (partial1 (partial1 f) (p.1, p.2.2) + partial1 h (p.1, p.2.2)) * X.xi p -
        (partial1 (partial2 f) (p.1, p.2.2) + partial2 h (p.1, p.2.2)) * X.phi p) * ux +
      (partialT X.phi p - f (p.1, p.2.2) * partialX (partialX X.phi) p -
        (partial1 f (p.1, p.2.2) + h (p.1, p.2.2)) * partialX X.phi p +
        (partialU X.phi p - partialT X.eta p) * k (p.1, p.2.2) -
        partial1 k (p.1, p.2.2) * X.xi p - partial2 k (p.1, p.2.2) * X.phi p) = 0 := by
    have hq := hsym _ hp (grdcDelta_mkGrdcOnShell f h k p ux 0 0)
    rw [prolong2Action_grdcDelta_on_shell_reduced (hf p hp) (hh p hp) (hk p hp)
      (hxi p hp) (heta p hp) (hphi p hp) (grdcDelta_mkGrdcOnShell f h k p ux 0 0)
      (hetaX p hp) (hetaU p hp) (hxiU p hp) hetaXX hetaXU hetaUU hxiXU hxiUU] at hq
    dsimp only [mkGrdcOnShell] at hq
    linear_combination hq
  have h8 : partialT X.phi p -
      (partial1 f (p.1, p.2.2) + h (p.1, p.2.2)) * partialX X.phi p -
      f (p.1, p.2.2) * partialX (partialX X.phi) p -
      partial1 k (p.1, p.2.2) * X.xi p - partial2 k (p.1, p.2.2) * X.phi p +
      k (p.1, p.2.2) * (partialU X.phi p - partialT X.eta p) = 0 := by
    have hq := hred 0
    linear_combination hq
  have h7 : partialT X.xi p +
      (partial1 (partial1 f) (p.1, p.2.2) + partial1 h (p.1, p.2.2)) * X.xi p +
      (partial1 (partial2 f) (p.1, p.2.2) + partial2 h (p.1, p.2.2)) * X.phi p +
      (partial1 f (p.1, p.2.2) + h (p.1, p.2.2)) * (partialT X.eta p - partialX X.xi p) +
      2 * partial2 f (p.1, p.2.2) * partialX X.phi p +
      2 * f (p.1, p.2.2) * partialX (partialU X.phi) p -
      f (p.1, p.2.2) * partialX (partialX X.xi) p = 0 := by
    have hp1 := hred 1
    have hm1 := hred (-1)
    linear_combination -(hp1 - hm1) / 2
  have hC2 : -f (p.1, p.2.2) * partialU (partialU X.phi) p +
      partial2 f (p.1, p.2.2) * (2 * partialX X.xi p - partialT X.eta p - partialU X.phi p) -
      (partial1 (partial2 f) (p.1, p.2.2) * X.xi p +
        partial2 (partial2 f) (p.1, p.2.2) * X.phi p) = 0 := by
    have hp1 := hred 1
    have hm1 := hred (-1)
    linear_combination (hp1 + hm1) / 2 - h8
  have h6 : partial1 (partial2 f) (p.1, p.2.2) * X.xi p +
      partial2 (partial2 f) (p.1, p.2.2) * X.phi p + partial2 f (p.1, p.2.2) *
        (partialU X.phi p + partialT X.eta p - 2 * partialX X.xi p) = 0 := by
    have hdu := partialU_zero_of_open hU hp h5_all
    have hfx_d := diffAt_comp_xu (differentiableAt_partial1 (hf p hp))
    have hfu_d := diffAt_comp_xu (differentiableAt_partial2 (hf p hp))
    have hf0_d := diffAt_comp_xu ((hf p hp).differentiableAt (by norm_num))
    have hxid := (hxi p hp).differentiableAt (by norm_num)
    have hphid := (hphi p hp).differentiableAt (by norm_num)
    have hetatd := differentiableAt_partialT (heta p hp)
    have hxixd := differentiableAt_partialX (hxi p hp)
    rw [partialU_add ((hfx_d.fun_mul hxid).fun_add (hfu_d.fun_mul hphid))
        (hf0_d.fun_mul (hetatd.fun_sub (hxixd.const_mul 2))),
      partialU_add (hfx_d.fun_mul hxid) (hfu_d.fun_mul hphid),
      partialU_mul hfx_d hxid, partialU_mul hfu_d hphid,
      partialU_mul hf0_d (hetatd.fun_sub (hxixd.const_mul 2)),
      partialU_sub hetatd (hxixd.const_mul 2), partialU_smul,
      partialU_comp_xu, partialU_comp_xu, partialU_comp_xu,
      ← partial1_partial2_eq (hf p hp), hxiU p hp,
      ← partialT_partialU_eq (heta p hp), partialT_zero_of_open hU hp hetaU,
      ← partialX_partialU_eq (hxi p hp), hxiXU] at hdu
    linear_combination hdu
  have h4 : partialU (partialU X.phi) p = 0 := by
    have hmul : f (p.1, p.2.2) * partialU (partialU X.phi) p = 0 := by
      linear_combination -(hC2 + h6)
    exact (mul_eq_zero.mp hmul).resolve_left (hf0 p hp)
  exact ⟨hetaX p hp, hetaU p hp, hxiU p hp, h4, h5_all p hp, h6, h7, h8⟩

end DeterminingProofs

/-- Restricted determining PDE system obtained by imposing the stronger condition `φ_u = η_t`
(matching equation (2.5) of standard G-RDC Lie symmetry literature). -/
def IsRestrictedGrdcDeterminingAt (f h k : ℝ × ℝ → ℝ) (X : PointVectorField2D)
    (p : ℝ × ℝ × ℝ) : Prop :=
  partialX X.eta p = 0 ∧
  partialU X.eta p = 0 ∧
  partialU X.xi p = 0 ∧
  partialU X.phi p = partialT X.eta p ∧
  partial1 f (p.1, p.2.2) * X.xi p + partial2 f (p.1, p.2.2) * X.phi p +
    f (p.1, p.2.2) * (partialT X.eta p - 2 * partialX X.xi p) = 0 ∧
  partial1 (partial2 f) (p.1, p.2.2) * X.xi p +
    partial2 (partial2 f) (p.1, p.2.2) * X.phi p +
    partial2 f (p.1, p.2.2) * (partialU X.phi p + partialT X.eta p - 2 * partialX X.xi p) = 0 ∧
  partialT X.xi p +
    (partial1 (partial1 f) (p.1, p.2.2) + partial1 h (p.1, p.2.2)) * X.xi p +
    (partial1 (partial2 f) (p.1, p.2.2) + partial2 h (p.1, p.2.2)) * X.phi p +
    (partial1 f (p.1, p.2.2) + h (p.1, p.2.2)) * (partialT X.eta p - partialX X.xi p) +
    2 * partial2 f (p.1, p.2.2) * partialX X.phi p -
    f (p.1, p.2.2) * partialX (partialX X.xi) p = 0 ∧
  partialT X.phi p -
    (partial1 f (p.1, p.2.2) + h (p.1, p.2.2)) * partialX X.phi p -
    f (p.1, p.2.2) * partialX (partialX X.phi) p -
    partial1 k (p.1, p.2.2) * X.xi p - partial2 k (p.1, p.2.2) * X.phi p = 0

lemma isRestrictedGrdcDeterminingAt_def (f h k : ℝ × ℝ → ℝ) (X : PointVectorField2D)
    (p : ℝ × ℝ × ℝ) : IsRestrictedGrdcDeterminingAt f h k X p = (
      partialX X.eta p = 0 ∧
      partialU X.eta p = 0 ∧
      partialU X.xi p = 0 ∧
      partialU X.phi p = partialT X.eta p ∧
      partial1 f (p.1, p.2.2) * X.xi p + partial2 f (p.1, p.2.2) * X.phi p +
        f (p.1, p.2.2) * (partialT X.eta p - 2 * partialX X.xi p) = 0 ∧
      partial1 (partial2 f) (p.1, p.2.2) * X.xi p +
        partial2 (partial2 f) (p.1, p.2.2) * X.phi p +
        partial2 f (p.1, p.2.2) * (partialU X.phi p + partialT X.eta p - 2 * partialX X.xi p) = 0 ∧
      partialT X.xi p +
        (partial1 (partial1 f) (p.1, p.2.2) + partial1 h (p.1, p.2.2)) * X.xi p +
        (partial1 (partial2 f) (p.1, p.2.2) + partial2 h (p.1, p.2.2)) * X.phi p +
        (partial1 f (p.1, p.2.2) + h (p.1, p.2.2)) * (partialT X.eta p - partialX X.xi p) +
        2 * partial2 f (p.1, p.2.2) * partialX X.phi p -
        f (p.1, p.2.2) * partialX (partialX X.xi) p = 0 ∧
      partialT X.phi p -
        (partial1 f (p.1, p.2.2) + h (p.1, p.2.2)) * partialX X.phi p -
        f (p.1, p.2.2) * partialX (partialX X.phi) p -
        partial1 k (p.1, p.2.2) * X.xi p - partial2 k (p.1, p.2.2) * X.phi p = 0) := by rfl

@[simp, grind =]
lemma isRestrictedGrdcDeterminingAt_iff (f h k : ℝ × ℝ → ℝ) (X : PointVectorField2D)
    (p : ℝ × ℝ × ℝ) : IsRestrictedGrdcDeterminingAt f h k X p ↔ (
      partialX X.eta p = 0 ∧
      partialU X.eta p = 0 ∧
      partialU X.xi p = 0 ∧
      partialU X.phi p = partialT X.eta p ∧
      partial1 f (p.1, p.2.2) * X.xi p + partial2 f (p.1, p.2.2) * X.phi p +
        f (p.1, p.2.2) * (partialT X.eta p - 2 * partialX X.xi p) = 0 ∧
      partial1 (partial2 f) (p.1, p.2.2) * X.xi p +
        partial2 (partial2 f) (p.1, p.2.2) * X.phi p +
        partial2 f (p.1, p.2.2) * (partialU X.phi p + partialT X.eta p - 2 * partialX X.xi p) = 0 ∧
      partialT X.xi p +
        (partial1 (partial1 f) (p.1, p.2.2) + partial1 h (p.1, p.2.2)) * X.xi p +
        (partial1 (partial2 f) (p.1, p.2.2) + partial2 h (p.1, p.2.2)) * X.phi p +
        (partial1 f (p.1, p.2.2) + h (p.1, p.2.2)) * (partialT X.eta p - partialX X.xi p) +
        2 * partial2 f (p.1, p.2.2) * partialX X.phi p -
        f (p.1, p.2.2) * partialX (partialX X.xi) p = 0 ∧
      partialT X.phi p -
        (partial1 f (p.1, p.2.2) + h (p.1, p.2.2)) * partialX X.phi p -
        f (p.1, p.2.2) * partialX (partialX X.phi) p -
        partial1 k (p.1, p.2.2) * X.xi p - partial2 k (p.1, p.2.2) * X.phi p = 0) := Iff.rfl

/-- On an open set `U`, the restricted determining system implies the full determining system
`IsGrdcDeterminingAt`. -/
theorem isGrdcDeterminingAt_of_restricted {U : Set (ℝ × ℝ × ℝ)} {f h k : ℝ × ℝ → ℝ}
    {X : PointVectorField2D} (hU : IsOpen U) (heta : ∀ p ∈ U, ContDiffAt ℝ 2 X.eta p)
    (hres : ∀ p ∈ U, IsRestrictedGrdcDeterminingAt f h k X p) {p : ℝ × ℝ × ℝ} (hp : p ∈ U) :
    IsGrdcDeterminingAt f h k X p := by
  have hev := hU.mem_nhds hp
  have h1 : ∀ q ∈ U, partialX X.eta q = 0 := fun q hq ↦ (hres q hq).1
  have h2 : ∀ q ∈ U, partialU X.eta q = 0 := fun q hq ↦ (hres q hq).2.1
  have h4eq : ∀ q ∈ U, partialU X.phi q = partialT X.eta q := fun q hq ↦ (hres q hq).2.2.2.1
  have hphiUU : partialU (partialU X.phi) p = 0 := by
    rw [partialU_congr_nhds (Filter.eventually_of_mem hev h4eq), ← partialT_partialU_eq (heta p hp),
      partialT_zero_of_open hU hp h2]
  have hphiXU : partialX (partialU X.phi) p = 0 := by
    rw [partialX_congr_nhds (Filter.eventually_of_mem hev h4eq), partialX_partialT_eq (heta p hp)]
    exact partialT_zero_of_open hU hp h1
  rcases hres p hp with ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩
  refine ⟨r1, r2, r3, hphiUU, r5, r6, ?_, ?_⟩
  · linear_combination r7 + 2 * f (p.1, p.2.2) * hphiXU
  · linear_combination r8 + k (p.1, p.2.2) * r4

/-- Sufficiency of the restricted determining system `IsRestrictedGrdcDeterminingAt` on an open set
`U`. -/
theorem isSecondOrderPdeSymmetryOn_grdcDelta_of_restricted {U : Set (ℝ × ℝ × ℝ)}
    {f h k : ℝ × ℝ → ℝ} {X : PointVectorField2D} (hU : IsOpen U)
    (hf : ∀ p ∈ U, ContDiffAt ℝ 2 f (p.1, p.2.2))
    (hh : ∀ p ∈ U, DifferentiableAt ℝ h (p.1, p.2.2))
    (hk : ∀ p ∈ U, DifferentiableAt ℝ k (p.1, p.2.2))
    (hxi : ∀ p ∈ U, ContDiffAt ℝ 2 X.xi p)
    (heta : ∀ p ∈ U, ContDiffAt ℝ 2 X.eta p)
    (hphi : ∀ p ∈ U, ContDiffAt ℝ 2 X.phi p)
    (hres : ∀ p ∈ U, IsRestrictedGrdcDeterminingAt f h k X p) :
    IsSecondOrderPdeSymmetryOn U X (grdcDelta f h k) :=
  isSecondOrderPdeSymmetryOn_grdcDelta_of_determining hU hf hh hk hxi heta hphi
    fun _ hp ↦ isGrdcDeterminingAt_of_restricted hU heta hres hp

/-! ### 5. Concrete witnesses: heat equation and viscous Burgers equation -/

section ConcreteWitnesses

private lemma gen_vf_eqs :
    (PointVectorField2D.transX.xi = fun _ ↦ 1) ∧ PointVectorField2D.transX.eta = 0 ∧
      PointVectorField2D.transX.phi = 0 ∧ PointVectorField2D.transT.xi = 0 ∧
      (PointVectorField2D.transT.eta = fun _ ↦ 1) ∧ PointVectorField2D.transT.phi = 0 ∧
      (PointVectorField2D.scaleX.xi = fun q ↦ q.1) ∧ PointVectorField2D.scaleX.eta = 0 ∧
      PointVectorField2D.scaleX.phi = 0 ∧ PointVectorField2D.scaleT.xi = 0 ∧
      (PointVectorField2D.scaleT.eta = fun q ↦ q.2.1) ∧ PointVectorField2D.scaleT.phi = 0 ∧
      PointVectorField2D.scaleU.xi = 0 ∧ PointVectorField2D.scaleU.eta = 0 ∧
      (PointVectorField2D.scaleU.phi = fun q ↦ q.2.2) :=
  ⟨funext PointVectorField2D.transX_xi, funext PointVectorField2D.transX_eta,
    funext PointVectorField2D.transX_phi, funext PointVectorField2D.transT_xi,
    funext PointVectorField2D.transT_eta, funext PointVectorField2D.transT_phi,
    funext PointVectorField2D.scaleX_xi, funext PointVectorField2D.scaleX_eta,
    funext PointVectorField2D.scaleX_phi, funext PointVectorField2D.scaleT_xi,
    funext PointVectorField2D.scaleT_eta, funext PointVectorField2D.scaleT_phi,
    funext PointVectorField2D.scaleU_xi, funext PointVectorField2D.scaleU_eta,
    funext PointVectorField2D.scaleU_phi⟩

private lemma partial_const_fns (c : ℝ) :
    partial1 (fun _ : ℝ × ℝ ↦ c) = 0 ∧ partial2 (fun _ : ℝ × ℝ ↦ c) = 0 ∧
      partialX (0 : ℝ × ℝ × ℝ → ℝ) = 0 ∧ partialT (0 : ℝ × ℝ × ℝ → ℝ) = 0 ∧
      partialU (0 : ℝ × ℝ × ℝ → ℝ) = 0 ∧
      partialX (fun _ : ℝ × ℝ × ℝ ↦ c) = 0 ∧ partialT (fun _ : ℝ × ℝ × ℝ ↦ c) = 0 ∧
      partialU (fun _ : ℝ × ℝ × ℝ ↦ c) = 0 :=
  ⟨funext fun _ ↦ partial1_const c _, funext fun _ ↦ partial2_const c _,
    funext fun _ ↦ partialX_zero _, funext fun _ ↦ partialT_zero _,
    funext fun _ ↦ partialU_zero _, funext fun _ ↦ partialX_const c _,
    funext fun _ ↦ partialT_const c _, funext fun _ ↦ partialU_const c _⟩

private lemma partial_coord_fns :
    (partialX (fun q : ℝ × ℝ × ℝ ↦ q.1) = fun _ ↦ 1) ∧
      (partialX (fun q : ℝ × ℝ × ℝ ↦ q.2.1) = 0) ∧
      (partialX (fun q : ℝ × ℝ × ℝ ↦ q.2.2) = 0) ∧
      (partialU (fun q : ℝ × ℝ × ℝ ↦ q.2.2) = fun _ ↦ 1) :=
  ⟨funext fun _ ↦ partialX_fst _, funext fun _ ↦ partialX_snd_fst _,
    funext fun _ ↦ partialX_snd_snd _, funext fun _ ↦ partialU_snd_snd _⟩

/-- For the 1D heat equation (`f = 1, h = 0, k = 0`), `u ∂_u` satisfies `IsGrdcDeterminingAt`
everywhere. -/
theorem isGrdcDeterminingAt_heat_scaleU (p : ℝ × ℝ × ℝ) :
    IsGrdcDeterminingAt (fun _ ↦ 1) 0 0 PointVectorField2D.scaleU p := by
  rcases gen_vf_eqs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hxi, heta, hphi⟩
  rcases partial_const_fns 1 with ⟨hp1, hp2, hpX0, _, _, _, _, _⟩
  rcases partial_coord_fns with ⟨_, _, hpX2, hpU2⟩
  simp [hxi, heta, hphi, hp1, hp2, hpX0, hpX2, hpU2]

/-- For the 1D heat equation (`f = 1, h = 0, k = 0`), `u ∂_u` does NOT satisfy
`IsRestrictedGrdcDeterminingAt` anywhere (since `φ_u = 1 ≠ 0 = η_t`). -/
theorem not_isRestrictedGrdcDeterminingAt_heat_scaleU (p : ℝ × ℝ × ℝ) :
    ¬ IsRestrictedGrdcDeterminingAt (fun _ ↦ 1) 0 0 PointVectorField2D.scaleU p := by
  rcases gen_vf_eqs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, heta, hphi⟩
  simp [heta, hphi]

/-- For the 1D heat equation (`f = 1, h = 0, k = 0`), `x ∂_x + 2 t ∂_t` satisfies
`IsGrdcDeterminingAt` everywhere. -/
theorem isGrdcDeterminingAt_heat_scaling (p : ℝ × ℝ × ℝ) :
    IsGrdcDeterminingAt (fun _ ↦ 1) 0 0
      (PointVectorField2D.scaleX + (2 : ℝ) • PointVectorField2D.scaleT) p := by
  rcases partial_const_fns 1 with ⟨hp1, hp2, hpX0, _, hpU0, _, _, _⟩
  have hxi : (PointVectorField2D.scaleX + (2 : ℝ) • PointVectorField2D.scaleT).xi =
      fun q ↦ q.1 := by ext q; simp
  have heta : (PointVectorField2D.scaleX + (2 : ℝ) • PointVectorField2D.scaleT).eta =
      fun q ↦ 2 * q.2.1 := by ext q; simp
  have hphi : (PointVectorField2D.scaleX + (2 : ℝ) • PointVectorField2D.scaleT).phi = 0 := by
    ext q; simp
  have hpx : partialX (fun q : ℝ × ℝ × ℝ ↦ q.1) = fun _ ↦ 1 := partial_coord_fns.1
  simp [hxi, heta, hphi, hpx, hp1, hp2, hpX0, hpU0]

/-- For the 1D heat equation (`f = 1, h = 0, k = 0`), `x ∂_x + 2 t ∂_t` does NOT satisfy
`IsRestrictedGrdcDeterminingAt` anywhere (since `φ_u = 0 ≠ 2 = η_t`). -/
theorem not_isRestrictedGrdcDeterminingAt_heat_scaling (p : ℝ × ℝ × ℝ) :
    ¬ IsRestrictedGrdcDeterminingAt (fun _ ↦ 1) 0 0
      (PointVectorField2D.scaleX + (2 : ℝ) • PointVectorField2D.scaleT) p := by
  have heta : (PointVectorField2D.scaleX + (2 : ℝ) • PointVectorField2D.scaleT).eta =
      fun q ↦ 2 * q.2.1 := by ext q; simp
  have hphi : (PointVectorField2D.scaleX + (2 : ℝ) • PointVectorField2D.scaleT).phi = 0 := by
    ext q; simp
  simp [heta, hphi]

/-- Separation theorem: `IsRestrictedGrdcDeterminingAt` is strictly stronger than
`IsGrdcDeterminingAt`. -/
theorem exists_isGrdcDeterminingAt_and_not_restricted :
    ∃ (f h k : ℝ × ℝ → ℝ) (X : PointVectorField2D) (p : ℝ × ℝ × ℝ),
      IsGrdcDeterminingAt f h k X p ∧ ¬ IsRestrictedGrdcDeterminingAt f h k X p :=
  ⟨fun _ ↦ 1, 0, 0, PointVectorField2D.scaleU, (0, 0, 0),
    isGrdcDeterminingAt_heat_scaleU _, not_isRestrictedGrdcDeterminingAt_heat_scaleU _⟩

/-- Spatial translation `∂_x` is a symmetry of the viscous Burgers equation
`u_t = u_{xx} - u u_x`. -/
theorem isSecondOrderPdeSymmetryOn_burgers_transX : IsSecondOrderPdeSymmetryOn Set.univ
    PointVectorField2D.transX (grdcDelta (fun _ ↦ 1) (fun q ↦ -q.2) 0) := by
  rcases gen_vf_eqs with ⟨hxi, heta, hphi, _⟩
  rcases partial_const_fns 1 with ⟨hp1, hp2, hpX0, _, _, hpXc, _, _⟩
  refine isSecondOrderPdeSymmetryOn_grdcDelta_of_restricted isOpen_univ
    (fun _ _ ↦ contDiffAt_const) (fun _ _ ↦ differentiableAt_snd.neg)
    (fun _ _ ↦ differentiableAt_const _)
    (fun _ _ ↦ hxi.symm ▸ contDiffAt_const)
    (fun _ _ ↦ heta.symm ▸ contDiffAt_const)
    (fun _ _ ↦ hphi.symm ▸ contDiffAt_const)
    fun p _ ↦ ?_
  simp [hxi, heta, hphi, hp1, hp2, hpX0, hpXc]

/-- Time translation `∂_t` is a symmetry of the viscous Burgers equation
`u_t = u_{xx} - u u_x`. -/
theorem isSecondOrderPdeSymmetryOn_burgers_transT : IsSecondOrderPdeSymmetryOn Set.univ
    PointVectorField2D.transT (grdcDelta (fun _ ↦ 1) (fun q ↦ -q.2) 0) := by
  rcases gen_vf_eqs with ⟨_, _, _, hxi, heta, hphi, _⟩
  rcases partial_const_fns 1 with ⟨_, _, hpX0, _, _, _, _, _⟩
  refine isSecondOrderPdeSymmetryOn_grdcDelta_of_restricted isOpen_univ
    (fun _ _ ↦ contDiffAt_const) (fun _ _ ↦ differentiableAt_snd.neg)
    (fun _ _ ↦ differentiableAt_const _)
    (fun _ _ ↦ hxi.symm ▸ contDiffAt_const)
    (fun _ _ ↦ heta.symm ▸ contDiffAt_const)
    (fun _ _ ↦ hphi.symm ▸ contDiffAt_const)
    fun p _ ↦ ?_
  simp [hxi, heta, hphi, hpX0]

/-- Galilean boost `t ∂_x + ∂_u` is a symmetry of the viscous Burgers equation
`u_t = u_{xx} - u u_x`. -/
theorem isSecondOrderPdeSymmetryOn_burgers_galilean : IsSecondOrderPdeSymmetryOn Set.univ
    ⟨fun p ↦ p.2.1, 0, fun _ ↦ 1⟩ (grdcDelta (fun _ ↦ 1) (fun q ↦ -q.2) 0) := by
  rcases partial_const_fns 1 with ⟨hp1, hp2, _, _, _, hpXc, _, _⟩
  refine isSecondOrderPdeSymmetryOn_grdcDelta_of_restricted isOpen_univ
    (fun _ _ ↦ contDiffAt_const) (fun _ _ ↦ differentiableAt_snd.neg)
    (fun _ _ ↦ differentiableAt_const _)
    (fun _ _ ↦ contDiffAt_snd.fst)
    (fun _ _ ↦ contDiffAt_const)
    (fun _ _ ↦ contDiffAt_const)
    fun p _ ↦ ?_
  simp [hp1, hp2, hpXc, partial_coord_fns.2.1]

end ConcreteWitnesses

end EvolutionSymmetry
