module

public import PaperLib.Analysis.PDE.EvolutionSymmetry.VectorField

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Jet Spaces, Total Derivatives, and Second Prolongations for `(1+1)`-Dimensional PDEs

Prolongation and total-derivative infrastructure on `(1+1)`-dimensional jet spaces over
`ℝ × ℝ × ℝ` with coordinates `(x, t, u)`:
* Jet points `Jet1Pt2D`, `Jet2Pt2D`, `Jet3Pt2D`, projection `j2ToJ1`, `jet1Ext2D`, `jet2Ext2D`.
* Total derivatives `totalDerivBaseX`/`T`, `totalDerivJ1X`/`T`, `totalDerivJ2X`/`T`, coordinate
  expansions, linearity, product rules, and Schwarz commutation.
* `PointVectorField2D.characteristic`, prolongations `prolongX`/`T`/`XX`/`XT`/`TT`,
  evolutionary characteristic formulas, and `C²` coordinate expansions.
* Second prolongation action `prolong2Action`, `IsSecondOrderPdeSymmetryOn`, closure lemmas, and
  1D heat-equation symmetry witnesses.

## Main declarations

* `EvolutionSymmetry.Jet1Pt2D`, `Jet2Pt2D`, `Jet3Pt2D`, `j2ToJ1`, `jet1Ext2D`, `jet2Ext2D`.
* `EvolutionSymmetry.totalDerivBaseX`, `totalDerivBaseT`, `totalDerivJ1X`, `totalDerivJ1T`,
  `totalDerivJ2X`, `totalDerivJ2T`, `IsSecondOrderPdeSymmetryOn`.
* `EvolutionSymmetry.PointVectorField2D.characteristic`, `prolongX`, `prolongT`, `prolongXX`,
  `prolongXT`, `prolongTT`, `prolong2Action`.

## References

* Mehdi Nadjafikhah, Saeed Dodangeh, *Group analysis for generalized reaction-diffusion
  convection equation*, arXiv:1007.1113 (2010) (source licensed under CC BY 3.0).
-/

public section

open Filter Topology
open scoped ContDiff

namespace EvolutionSymmetry

/-! ### 1. Canonical jet spaces for `(1+1)`-dimensional scalar PDEs -/

/-- First-order jet point `((x, t, u), (u_x, u_t))` for `(1+1)`-dimensional scalar PDEs. -/
abbrev Jet1Pt2D := (ℝ × ℝ × ℝ) × (ℝ × ℝ)

/-- Second-order jet point `((x, t, u), (u_x, u_t), (u_{xx}, u_{xt}, u_{tt}))`. -/
abbrev Jet2Pt2D := (ℝ × ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ × ℝ)

/-- Third-order jet point `(q_2, (u_{xxx}, u_{xxt}, u_{xtt}, u_{ttt}))`. -/
abbrev Jet3Pt2D := Jet2Pt2D × (ℝ × ℝ × ℝ × ℝ)

/-- Canonical projection from second-order jet points to first-order jet points. -/
def j2ToJ1 (q : Jet2Pt2D) : Jet1Pt2D := (q.1, q.2.1)

lemma j2ToJ1_def (q : Jet2Pt2D) : j2ToJ1 q = (q.1, q.2.1) := by rfl

@[simp] lemma j2ToJ1_fst (q : Jet2Pt2D) : (j2ToJ1 q).1 = q.1 := by rfl

@[simp] lemma j2ToJ1_snd (q : Jet2Pt2D) : (j2ToJ1 q).2 = q.2.1 := by rfl

@[simp] lemma j2ToJ1_mk (p : ℝ × ℝ × ℝ) (d1 : ℝ × ℝ) (d2 : ℝ × ℝ × ℝ) :
    j2ToJ1 (p, d1, d2) = (p, d1) := by rfl

/-- First-order jet prolongation of a function `u : ℝ × ℝ → ℝ` at `(x, t)`. -/
noncomputable def jet1Ext2D (u : ℝ × ℝ → ℝ) (x t : ℝ) : Jet1Pt2D :=
  ((x, t, u (x, t)), (deriv (fun τ ↦ u (τ, t)) x, deriv (fun τ ↦ u (x, τ)) t))

/-- Second-order jet prolongation of a function `u : ℝ × ℝ → ℝ` at `(x, t)`. -/
noncomputable def jet2Ext2D (u : ℝ × ℝ → ℝ) (x t : ℝ) : Jet2Pt2D :=
  ((x, t, u (x, t)), (deriv (fun τ ↦ u (τ, t)) x, deriv (fun τ ↦ u (x, τ)) t),
    (deriv (fun ξ ↦ deriv (fun τ ↦ u (τ, t)) ξ) x, deriv (fun η ↦ deriv (fun τ ↦ u (τ, η)) x) t,
     deriv (fun η ↦ deriv (fun τ ↦ u (x, τ)) η) t))

section JetExt
variable (u : ℝ × ℝ → ℝ) (x t : ℝ)
lemma jet1Ext2D_def : jet1Ext2D u x t =
    ((x, t, u (x, t)), (deriv (fun τ ↦ u (τ, t)) x, deriv (fun τ ↦ u (x, τ)) t)) := by rfl

@[simp] lemma jet1Ext2D_fst : (jet1Ext2D u x t).1 = (x, t, u (x, t)) := by rfl

@[simp] lemma jet1Ext2D_snd_fst : (jet1Ext2D u x t).2.1 = deriv (fun τ ↦ u (τ, t)) x := by rfl

@[simp] lemma jet1Ext2D_snd_snd : (jet1Ext2D u x t).2.2 = deriv (fun τ ↦ u (x, τ)) t := by rfl

lemma jet2Ext2D_def : jet2Ext2D u x t =
    ((x, t, u (x, t)), (deriv (fun τ ↦ u (τ, t)) x, deriv (fun τ ↦ u (x, τ)) t),
      (deriv (fun ξ ↦ deriv (fun τ ↦ u (τ, t)) ξ) x, deriv (fun η ↦ deriv (fun τ ↦ u (τ, η)) x) t,
       deriv (fun η ↦ deriv (fun τ ↦ u (x, τ)) η) t)) := by rfl

@[simp] lemma j2ToJ1_jet2Ext2D : j2ToJ1 (jet2Ext2D u x t) = jet1Ext2D u x t := by rfl

@[simp] lemma jet2Ext2D_fst : (jet2Ext2D u x t).1 = (x, t, u (x, t)) := by rfl

@[simp] lemma jet2Ext2D_snd_fst :
    (jet2Ext2D u x t).2.1 = (deriv (fun τ ↦ u (τ, t)) x, deriv (fun τ ↦ u (x, τ)) t) := by rfl

@[simp] lemma jet2Ext2D_snd_snd_fst :
    (jet2Ext2D u x t).2.2.1 = deriv (fun ξ ↦ deriv (fun τ ↦ u (τ, t)) ξ) x := by rfl

@[simp] lemma jet2Ext2D_snd_snd_snd_fst :
    (jet2Ext2D u x t).2.2.2.1 = deriv (fun η ↦ deriv (fun τ ↦ u (τ, η)) x) t := by rfl

@[simp] lemma jet2Ext2D_snd_snd_snd_snd :
    (jet2Ext2D u x t).2.2.2.2 = deriv (fun η ↦ deriv (fun τ ↦ u (x, τ)) η) t := by rfl
end JetExt

section Helpers
private lemma fderiv_const_mul_uncond {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (f : E → ℝ) (z : E) : fderiv ℝ (fun p ↦ c * f p) z = c • fderiv ℝ f z := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hf : DifferentiableAt ℝ f z
    · exact (hf.hasFDerivAt.const_mul c).fderiv
    · have hcf : ¬ DifferentiableAt ℝ (fun p ↦ c * f p) z := fun h ↦
        hf ((funext fun p ↦ by field_simp : (fun p ↦ c⁻¹ * (c * f p)) = f) ▸ h.const_mul c⁻¹)
      rw [fderiv_zero_of_not_differentiableAt hcf, fderiv_zero_of_not_differentiableAt hf,
        smul_zero]

private lemma ev_diff_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {p : E} (hF : ContDiffAt ℝ 2 F p) : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ F q :=
  ((hF.of_le (by norm_num)).eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt one_ne_zero

private lemma fderiv_comp_retract {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (r : F → E) (g : F → ℝ) (q : E)
    (hr : DifferentiableAt ℝ r (L q)) (hlr : ∀ y, L (r y) = y) (hrq : r (L q) = q) (v : E) :
    fderiv ℝ (fun x ↦ g (L x)) q v = fderiv ℝ g (L q) (L v) := by
  by_cases hg : DifferentiableAt ℝ g (L q)
  · have h := (hg.hasFDerivAt.comp q L.hasFDerivAt).fderiv
    change fderiv ℝ (fun x ↦ g (L x)) q = (fderiv ℝ g (L q)).comp L at h; rw [h]; rfl
  · have h : ¬ DifferentiableAt ℝ (fun x ↦ g (L x)) q := fun h ↦
      hg ((funext fun y ↦ by simp [hlr] : g = (fun x ↦ g (L x)) ∘ r) ▸ (hrq ▸ h).comp (L q) hr)
    rw [fderiv_zero_of_not_differentiableAt hg, fderiv_zero_of_not_differentiableAt h]; simp

private noncomputable def j2ToJ1CLM : Jet2Pt2D →L[ℝ] Jet1Pt2D :=
  (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) ((ℝ × ℝ) × (ℝ × ℝ × ℝ))).prod
    ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ × ℝ)).comp
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) ((ℝ × ℝ) × (ℝ × ℝ × ℝ))))

private lemma fderiv_comp_fst_apply_uncond {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (f : E₁ → ℝ) (a : E₁)
    (b : E₂) (v : E₁ × E₂) : fderiv ℝ (fun p : E₁ × E₂ ↦ f p.1) (a, b) v = fderiv ℝ f a v.1 :=
  fderiv_comp_retract (ContinuousLinearMap.fst ℝ E₁ E₂) (fun e ↦ (e, b)) f (a, b)
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) a b).differentiableAt (fun _ ↦ rfl) rfl v

private lemma fderiv_comp_j2ToJ1_apply_uncond (G : Jet1Pt2D → ℝ) (q2 : Jet2Pt2D) (v : Jet2Pt2D) :
    fderiv ℝ (fun q : Jet2Pt2D ↦ G (j2ToJ1 q)) q2 v = fderiv ℝ G (j2ToJ1 q2) (j2ToJ1 v) :=
  fderiv_comp_retract j2ToJ1CLM (fun q1 ↦ (q1.1, q1.2, q2.2.2)) G q2
    (differentiableAt_fst.prodMk (differentiableAt_snd.prodMk (differentiableAt_const _)))
    (fun _ ↦ rfl) rfl v
end Helpers

/-! ### 2. Total derivative operators (Cartan contact vector derivatives) -/

/-- Spatial total derivative `D_x F` on base functions `F : ℝ × ℝ × ℝ → ℝ` at `q1 : Jet1Pt2D`. -/
noncomputable def totalDerivBaseX (F : ℝ × ℝ × ℝ → ℝ) (q1 : Jet1Pt2D) : ℝ :=
  fderiv ℝ F q1.1 (1, 0, q1.2.1)

/-- Temporal total derivative `D_t F` on base functions `F : ℝ × ℝ × ℝ → ℝ` at `q1 : Jet1Pt2D`. -/
noncomputable def totalDerivBaseT (F : ℝ × ℝ × ℝ → ℝ) (q1 : Jet1Pt2D) : ℝ :=
  fderiv ℝ F q1.1 (0, 1, q1.2.2)

/-- Spatial total derivative `D_x G` on 1-jet functions `G : Jet1Pt2D → ℝ` at `q2 : Jet2Pt2D`. -/
noncomputable def totalDerivJ1X (G : Jet1Pt2D → ℝ) (q2 : Jet2Pt2D) : ℝ :=
  fderiv ℝ G (q2.1, q2.2.1) ((1, 0, q2.2.1.1), (q2.2.2.1, q2.2.2.2.1))

/-- Temporal total derivative `D_t G` on 1-jet functions `G : Jet1Pt2D → ℝ` at `q2 : Jet2Pt2D`. -/
noncomputable def totalDerivJ1T (G : Jet1Pt2D → ℝ) (q2 : Jet2Pt2D) : ℝ :=
  fderiv ℝ G (q2.1, q2.2.1) ((0, 1, q2.2.1.2), (q2.2.2.2.1, q2.2.2.2.2))

/-- Spatial total derivative `D_x H` on 2-jet functions `H : Jet2Pt2D → ℝ` at `q3 : Jet3Pt2D`. -/
noncomputable def totalDerivJ2X (H : Jet2Pt2D → ℝ) (q3 : Jet3Pt2D) : ℝ :=
  fderiv ℝ H q3.1 ((1, 0, q3.1.2.1.1), (q3.1.2.2.1, q3.1.2.2.2.1), (q3.2.1, q3.2.2.1, q3.2.2.2.1))

/-- Temporal total derivative `D_t H` on 2-jet functions `H : Jet2Pt2D → ℝ` at `q3 : Jet3Pt2D`. -/
noncomputable def totalDerivJ2T (H : Jet2Pt2D → ℝ) (q3 : Jet3Pt2D) : ℝ :=
  fderiv ℝ H q3.1 ((0, 1, q3.1.2.1.2), (q3.1.2.2.2.1, q3.1.2.2.2.2),
    (q3.2.2.1, q3.2.2.2.1, q3.2.2.2.2))

section TotalDerivBase
variable (c : ℝ) (F G : ℝ × ℝ × ℝ → ℝ) (q1 : Jet1Pt2D)

lemma totalDerivBaseX_def : totalDerivBaseX F q1 = fderiv ℝ F q1.1 (1, 0, q1.2.1) := by rfl

lemma totalDerivBaseT_def : totalDerivBaseT F q1 = fderiv ℝ F q1.1 (0, 1, q1.2.2) := by rfl

private lemma dbx : totalDerivBaseX F q1 = fderiv ℝ F q1.1 (1, 0, q1.2.1) := rfl

private lemma dbt : totalDerivBaseT F q1 = fderiv ℝ F q1.1 (0, 1, q1.2.2) := rfl

@[simp] lemma totalDerivBaseX_zero : totalDerivBaseX (0 : ℝ × ℝ × ℝ → ℝ) q1 = 0 := by simp [dbx]

@[simp] lemma totalDerivBaseX_const : totalDerivBaseX (fun _ ↦ c) q1 = 0 := by simp [dbx]

@[simp] lemma totalDerivBaseX_neg :
    totalDerivBaseX (fun p ↦ -F p) q1 = -totalDerivBaseX F q1 := by rw [dbx, fderiv_fun_neg]; rfl

@[simp] lemma totalDerivBaseX_smul :
    totalDerivBaseX (fun p ↦ c * F p) q1 = c * totalDerivBaseX F q1 := by
  simp [dbx, fderiv_const_mul_uncond]

@[simp] lemma totalDerivBaseX_fst :
    totalDerivBaseX (fun p : ℝ × ℝ × ℝ ↦ p.1) q1 = 1 := by simp [dbx, fderiv_fst]

@[simp] lemma totalDerivBaseX_snd_fst : totalDerivBaseX (fun p : ℝ × ℝ × ℝ ↦ p.2.1) q1 = 0 := by
  have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := q1.1)).fst; simp [dbx, h.fderiv]

@[simp] lemma totalDerivBaseX_snd_snd :
    totalDerivBaseX (fun p : ℝ × ℝ × ℝ ↦ p.2.2) q1 = q1.2.1 := by
  have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := q1.1)).snd; simp [dbx, h.fderiv]

@[simp] lemma totalDerivBaseT_zero : totalDerivBaseT (0 : ℝ × ℝ × ℝ → ℝ) q1 = 0 := by simp [dbt]

@[simp] lemma totalDerivBaseT_const : totalDerivBaseT (fun _ ↦ c) q1 = 0 := by simp [dbt]

@[simp] lemma totalDerivBaseT_neg :
    totalDerivBaseT (fun p ↦ -F p) q1 = -totalDerivBaseT F q1 := by rw [dbt, fderiv_fun_neg]; rfl

@[simp] lemma totalDerivBaseT_smul :
    totalDerivBaseT (fun p ↦ c * F p) q1 = c * totalDerivBaseT F q1 := by
  simp [dbt, fderiv_const_mul_uncond]

@[simp] lemma totalDerivBaseT_fst :
    totalDerivBaseT (fun p : ℝ × ℝ × ℝ ↦ p.1) q1 = 0 := by simp [dbt, fderiv_fst]

@[simp] lemma totalDerivBaseT_snd_fst : totalDerivBaseT (fun p : ℝ × ℝ × ℝ ↦ p.2.1) q1 = 1 := by
  have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := q1.1)).fst; simp [dbt, h.fderiv]

@[simp] lemma totalDerivBaseT_snd_snd :
    totalDerivBaseT (fun p : ℝ × ℝ × ℝ ↦ p.2.2) q1 = q1.2.2 := by
  have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := q1.1)).snd; simp [dbt, h.fderiv]

variable {F G q1}
lemma totalDerivBaseX_add (hF : DifferentiableAt ℝ F q1.1) (hG : DifferentiableAt ℝ G q1.1) :
    totalDerivBaseX (fun p ↦ F p + G p) q1 = totalDerivBaseX F q1 + totalDerivBaseX G q1 := by
  rw [dbx, fderiv_fun_add hF hG, add_apply]; rfl

lemma totalDerivBaseX_sub (hF : DifferentiableAt ℝ F q1.1) (hG : DifferentiableAt ℝ G q1.1) :
    totalDerivBaseX (fun p ↦ F p - G p) q1 = totalDerivBaseX F q1 - totalDerivBaseX G q1 := by
  rw [dbx, fderiv_fun_sub hF hG, sub_apply]; rfl

lemma totalDerivBaseT_add (hF : DifferentiableAt ℝ F q1.1) (hG : DifferentiableAt ℝ G q1.1) :
    totalDerivBaseT (fun p ↦ F p + G p) q1 = totalDerivBaseT F q1 + totalDerivBaseT G q1 := by
  rw [dbt, fderiv_fun_add hF hG, add_apply]; rfl

lemma totalDerivBaseT_sub (hF : DifferentiableAt ℝ F q1.1) (hG : DifferentiableAt ℝ G q1.1) :
    totalDerivBaseT (fun p ↦ F p - G p) q1 = totalDerivBaseT F q1 - totalDerivBaseT G q1 := by
  rw [dbt, fderiv_fun_sub hF hG, sub_apply]; rfl

/-- Coordinate expansion `D_x F = ∂_x F + u_x ∂_u F` for differentiable `F`. -/
theorem totalDerivBaseX_eq_coord_sum (hF : DifferentiableAt ℝ F q1.1) :
    totalDerivBaseX F q1 = partialX F q1.1 + q1.2.1 * partialU F q1.1 := by
  rw [dbx, fderiv_base_eq_coord_sum hF]; ring

/-- Coordinate expansion `D_t F = ∂_t F + u_t ∂_u F` for differentiable `F`. -/
theorem totalDerivBaseT_eq_coord_sum (hF : DifferentiableAt ℝ F q1.1) :
    totalDerivBaseT F q1 = partialT F q1.1 + q1.2.2 * partialU F q1.1 := by
  rw [dbt, fderiv_base_eq_coord_sum hF]; ring

/-- Along a differentiable graph `u(x, t)`, `D_x F` equals `∂_x(F(x, t, u(x, t)))`. -/
theorem hasDerivAt_comp_jetBaseX {u : ℝ × ℝ → ℝ} {x t : ℝ} (hu : DifferentiableAt ℝ u (x, t))
    (hF : DifferentiableAt ℝ F (x, t, u (x, t))) :
    HasDerivAt (fun ξ ↦ F (ξ, t, u (ξ, t))) (totalDerivBaseX F (jet1Ext2D u x t)) x := by
  rw [dbx, jet1Ext2D_def]
  exact hF.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk
    ((hasDerivAt_const x t).prodMk (TauCeti.hasDerivAt_slice_left hu).differentiableAt.hasDerivAt))

/-- Along a differentiable graph `u(x, t)`, `D_t F` equals `∂_t(F(x, t, u(x, t)))`. -/
theorem hasDerivAt_comp_jetBaseT {u : ℝ × ℝ → ℝ} {x t : ℝ} (hu : DifferentiableAt ℝ u (x, t))
    (hF : DifferentiableAt ℝ F (x, t, u (x, t))) :
    HasDerivAt (fun η ↦ F (x, η, u (x, η))) (totalDerivBaseT F (jet1Ext2D u x t)) t := by
  rw [dbt, jet1Ext2D_def]
  exact hF.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk
    ((hasDerivAt_id t).prodMk (TauCeti.hasDerivAt_slice_right hu).differentiableAt.hasDerivAt))
end TotalDerivBase

section TotalDerivJ1
variable (c : ℝ) (F : ℝ × ℝ × ℝ → ℝ) (G₁ G₂ : Jet1Pt2D → ℝ) (q2 : Jet2Pt2D)

lemma totalDerivJ1X_def : totalDerivJ1X G₁ q2 =
    fderiv ℝ G₁ (q2.1, q2.2.1) ((1, 0, q2.2.1.1), (q2.2.2.1, q2.2.2.2.1)) := by rfl

lemma totalDerivJ1T_def : totalDerivJ1T G₁ q2 =
    fderiv ℝ G₁ (q2.1, q2.2.1) ((0, 1, q2.2.1.2), (q2.2.2.2.1, q2.2.2.2.2)) := by rfl

private lemma d1x : totalDerivJ1X G₁ q2 =
    fderiv ℝ G₁ (q2.1, q2.2.1) ((1, 0, q2.2.1.1), (q2.2.2.1, q2.2.2.2.1)) := rfl

private lemma d1t : totalDerivJ1T G₁ q2 =
    fderiv ℝ G₁ (q2.1, q2.2.1) ((0, 1, q2.2.1.2), (q2.2.2.2.1, q2.2.2.2.2)) := rfl

@[simp] lemma totalDerivJ1X_zero : totalDerivJ1X (0 : Jet1Pt2D → ℝ) q2 = 0 := by simp [d1x]

@[simp] lemma totalDerivJ1X_const : totalDerivJ1X (fun _ ↦ c) q2 = 0 := by simp [d1x]

@[simp] lemma totalDerivJ1X_neg :
    totalDerivJ1X (fun q ↦ -G₁ q) q2 = -totalDerivJ1X G₁ q2 := by rw [d1x, fderiv_fun_neg]; rfl

@[simp] lemma totalDerivJ1X_smul :
    totalDerivJ1X (fun q ↦ c * G₁ q) q2 = c * totalDerivJ1X G₁ q2 := by
  simp [d1x, fderiv_const_mul_uncond]

@[simp] lemma totalDerivJ1X_u_x : totalDerivJ1X (fun q : Jet1Pt2D ↦ q.2.1) q2 = q2.2.2.1 := by
  have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := (q2.1, q2.2.1))).fst; simp [d1x, h.fderiv]

@[simp] lemma totalDerivJ1X_u_t : totalDerivJ1X (fun q : Jet1Pt2D ↦ q.2.2) q2 = q2.2.2.2.1 := by
  have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := (q2.1, q2.2.1))).snd; simp [d1x, h.fderiv]

@[simp] lemma totalDerivJ1X_comp_base : totalDerivJ1X (fun q : Jet1Pt2D ↦ F q.1) q2 =
    totalDerivBaseX F (j2ToJ1 q2) := fderiv_comp_fst_apply_uncond F q2.1 q2.2.1 _

@[simp] lemma totalDerivJ1T_zero : totalDerivJ1T (0 : Jet1Pt2D → ℝ) q2 = 0 := by simp [d1t]

@[simp] lemma totalDerivJ1T_const : totalDerivJ1T (fun _ ↦ c) q2 = 0 := by simp [d1t]

@[simp] lemma totalDerivJ1T_neg :
    totalDerivJ1T (fun q ↦ -G₁ q) q2 = -totalDerivJ1T G₁ q2 := by rw [d1t, fderiv_fun_neg]; rfl

@[simp] lemma totalDerivJ1T_smul :
    totalDerivJ1T (fun q ↦ c * G₁ q) q2 = c * totalDerivJ1T G₁ q2 := by
  simp [d1t, fderiv_const_mul_uncond]

@[simp] lemma totalDerivJ1T_u_x : totalDerivJ1T (fun q : Jet1Pt2D ↦ q.2.1) q2 = q2.2.2.2.1 := by
  have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := (q2.1, q2.2.1))).fst; simp [d1t, h.fderiv]

@[simp] lemma totalDerivJ1T_u_t : totalDerivJ1T (fun q : Jet1Pt2D ↦ q.2.2) q2 = q2.2.2.2.2 := by
  have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := (q2.1, q2.2.1))).snd; simp [d1t, h.fderiv]

@[simp] lemma totalDerivJ1T_comp_base : totalDerivJ1T (fun q : Jet1Pt2D ↦ F q.1) q2 =
    totalDerivBaseT F (j2ToJ1 q2) := fderiv_comp_fst_apply_uncond F q2.1 q2.2.1 _

variable {F G₁ G₂ q2}
lemma totalDerivJ1X_congr_nhds (h : G₁ =ᶠ[𝓝 (j2ToJ1 q2)] G₂) :
    totalDerivJ1X G₁ q2 = totalDerivJ1X G₂ q2 := by rw [d1x, ← j2ToJ1_def, h.fderiv_eq]; rfl

lemma totalDerivJ1T_congr_nhds (h : G₁ =ᶠ[𝓝 (j2ToJ1 q2)] G₂) :
    totalDerivJ1T G₁ q2 = totalDerivJ1T G₂ q2 := by rw [d1t, ← j2ToJ1_def, h.fderiv_eq]; rfl

lemma totalDerivJ1X_add (h1 : DifferentiableAt ℝ G₁ (j2ToJ1 q2))
    (h2 : DifferentiableAt ℝ G₂ (j2ToJ1 q2)) :
    totalDerivJ1X (fun q ↦ G₁ q + G₂ q) q2 = totalDerivJ1X G₁ q2 + totalDerivJ1X G₂ q2 := by
  rw [d1x, ← j2ToJ1_def, fderiv_fun_add h1 h2, add_apply]; rfl

lemma totalDerivJ1X_sub (h1 : DifferentiableAt ℝ G₁ (j2ToJ1 q2))
    (h2 : DifferentiableAt ℝ G₂ (j2ToJ1 q2)) :
    totalDerivJ1X (fun q ↦ G₁ q - G₂ q) q2 = totalDerivJ1X G₁ q2 - totalDerivJ1X G₂ q2 := by
  rw [d1x, ← j2ToJ1_def, fderiv_fun_sub h1 h2, sub_apply]; rfl

lemma totalDerivJ1X_mul (h1 : DifferentiableAt ℝ G₁ (j2ToJ1 q2))
    (h2 : DifferentiableAt ℝ G₂ (j2ToJ1 q2)) : totalDerivJ1X (fun q ↦ G₁ q * G₂ q) q2 =
      totalDerivJ1X G₁ q2 * G₂ (j2ToJ1 q2) + G₁ (j2ToJ1 q2) * totalDerivJ1X G₂ q2 := by
  rw [d1x, ← j2ToJ1_def, fderiv_fun_mul h1 h2]; simp [d1x, j2ToJ1_def, add_comm, mul_comm]

lemma totalDerivJ1T_add (h1 : DifferentiableAt ℝ G₁ (j2ToJ1 q2))
    (h2 : DifferentiableAt ℝ G₂ (j2ToJ1 q2)) :
    totalDerivJ1T (fun q ↦ G₁ q + G₂ q) q2 = totalDerivJ1T G₁ q2 + totalDerivJ1T G₂ q2 := by
  rw [d1t, ← j2ToJ1_def, fderiv_fun_add h1 h2, add_apply]; rfl

lemma totalDerivJ1T_sub (h1 : DifferentiableAt ℝ G₁ (j2ToJ1 q2))
    (h2 : DifferentiableAt ℝ G₂ (j2ToJ1 q2)) :
    totalDerivJ1T (fun q ↦ G₁ q - G₂ q) q2 = totalDerivJ1T G₁ q2 - totalDerivJ1T G₂ q2 := by
  rw [d1t, ← j2ToJ1_def, fderiv_fun_sub h1 h2, sub_apply]; rfl

lemma totalDerivJ1T_mul (h1 : DifferentiableAt ℝ G₁ (j2ToJ1 q2))
    (h2 : DifferentiableAt ℝ G₂ (j2ToJ1 q2)) : totalDerivJ1T (fun q ↦ G₁ q * G₂ q) q2 =
      totalDerivJ1T G₁ q2 * G₂ (j2ToJ1 q2) + G₁ (j2ToJ1 q2) * totalDerivJ1T G₂ q2 := by
  rw [d1t, ← j2ToJ1_def, fderiv_fun_mul h1 h2]; simp [d1t, j2ToJ1_def, add_comm, mul_comm]

private lemma hasFDerivAt_totalDerivBase_dir {F : ℝ × ℝ × ℝ → ℝ} {q1 : Jet1Pt2D} (dx dt : ℝ)
    (pr : (ℝ × ℝ) →L[ℝ] ℝ) (hpr : HasFDerivAt (fun q : Jet1Pt2D ↦ pr q.2)
      (pr.comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ))) q1)
    (hF : ContDiffAt ℝ 2 F q1.1) : HasFDerivAt (fun q : Jet1Pt2D ↦ fderiv ℝ F q.1 (dx, dt, pr q.2))
      ((fderiv ℝ F q1.1).comp ((0 : Jet1Pt2D →L[ℝ] ℝ).prod ((0 : Jet1Pt2D →L[ℝ] ℝ).prod
        (pr.comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ))))) +
        ((fderiv ℝ (fderiv ℝ F) q1.1).comp
          (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ))).flip (dx, dt, pr q1.2)) q1 :=
  ((hF.hasFDerivAt_fderiv le_rfl).comp q1 hasFDerivAt_fst).clm_apply
    ((hasFDerivAt_const dx q1).prodMk ((hasFDerivAt_const dt q1).prodMk hpr))

lemma differentiableAt_totalDerivBaseX (hF : ContDiffAt ℝ 2 F q2.1) :
    DifferentiableAt ℝ (totalDerivBaseX F) (j2ToJ1 q2) :=
  (hasFDerivAt_totalDerivBase_dir 1 0 (ContinuousLinearMap.fst ℝ ℝ ℝ)
    (hasFDerivAt_snd (𝕜 := ℝ) (p := j2ToJ1 q2)).fst hF).differentiableAt

lemma differentiableAt_totalDerivBaseT (hF : ContDiffAt ℝ 2 F q2.1) :
    DifferentiableAt ℝ (totalDerivBaseT F) (j2ToJ1 q2) :=
  (hasFDerivAt_totalDerivBase_dir 0 1 (ContinuousLinearMap.snd ℝ ℝ ℝ)
    (hasFDerivAt_snd (𝕜 := ℝ) (p := j2ToJ1 q2)).snd hF).differentiableAt

/-- Schwarz commutation of total derivatives on `C²` base functions:
`D_t (D_x F) = D_x (D_t F)`. -/
theorem totalDerivJ1T_totalDerivBaseX_eq (hF : ContDiffAt ℝ 2 F q2.1) :
    totalDerivJ1T (totalDerivBaseX F) q2 = totalDerivJ1X (totalDerivBaseT F) q2 := by
  have hx : HasFDerivAt (totalDerivBaseX F) _ (j2ToJ1 q2) := hasFDerivAt_totalDerivBase_dir 1 0
    (ContinuousLinearMap.fst ℝ ℝ ℝ) (hasFDerivAt_snd (𝕜 := ℝ) (p := j2ToJ1 q2)).fst hF
  have ht : HasFDerivAt (totalDerivBaseT F) _ (j2ToJ1 q2) := hasFDerivAt_totalDerivBase_dir 0 1
    (ContinuousLinearMap.snd ℝ ℝ ℝ) (hasFDerivAt_snd (𝕜 := ℝ) (p := j2ToJ1 q2)).snd hF
  rw [d1t, d1x, ← j2ToJ1_def, hx.fderiv, ht.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.prod_apply, zero_apply, j2ToJ1_fst, j2ToJ1_snd]
  rw [(hF.isSymmSndFDerivAt (by simp)).eq (0, 1, q2.2.1.2) (1, 0, q2.2.1.1)]

lemma totalDerivJ1X_totalDerivBaseX_eq_coord_sum (hF : ContDiffAt ℝ 2 F q2.1) :
    totalDerivJ1X (totalDerivBaseX F) q2 = partialX (partialX F) q2.1 +
      2 * q2.2.1.1 * partialX (partialU F) q2.1 + q2.2.1.1 ^ 2 * partialU (partialU F) q2.1 +
        q2.2.2.1 * partialU F q2.1 := by
  have hev : totalDerivBaseX F =ᶠ[𝓝 (j2ToJ1 q2)]
      fun q1 ↦ partialX F q1.1 + q1.2.1 * partialU F q1.1 :=
    ((continuousAt_fst (p := j2ToJ1 q2)).eventually (ev_diff_two hF)).mono
      fun _ hq ↦ totalDerivBaseX_eq_coord_sum hq
  have hdX : DifferentiableAt ℝ (fun q1 : Jet1Pt2D ↦ partialX F q1.1) (j2ToJ1 q2) :=
    (differentiableAt_partialX hF).comp (j2ToJ1 q2) differentiableAt_fst
  have hdU : DifferentiableAt ℝ (fun q1 : Jet1Pt2D ↦ partialU F q1.1) (j2ToJ1 q2) :=
    (differentiableAt_partialU hF).comp (j2ToJ1 q2) differentiableAt_fst
  rw [totalDerivJ1X_congr_nhds hev, totalDerivJ1X_add hdX (differentiableAt_snd.fst.fun_mul hdU),
    totalDerivJ1X_mul differentiableAt_snd.fst hdU, totalDerivJ1X_comp_base,
    totalDerivJ1X_comp_base, totalDerivJ1X_u_x, totalDerivBaseX_eq_coord_sum
      (differentiableAt_partialX hF), totalDerivBaseX_eq_coord_sum (differentiableAt_partialU hF)]
  simp only [j2ToJ1_fst, j2ToJ1_snd]; rw [← partialX_partialU_eq hF]; ring

/-- Coordinate expansion of `D_x (D_t F)` for a `C²` base function `F`. -/
lemma totalDerivJ1X_totalDerivBaseT_eq_coord_sum (hF : ContDiffAt ℝ 2 F q2.1) :
    totalDerivJ1X (totalDerivBaseT F) q2 = partialX (partialT F) q2.1 +
      q2.2.1.2 * partialX (partialU F) q2.1 + q2.2.1.1 * partialT (partialU F) q2.1 +
        q2.2.1.1 * q2.2.1.2 * partialU (partialU F) q2.1 + q2.2.2.2.1 * partialU F q2.1 := by
  have hev : totalDerivBaseT F =ᶠ[𝓝 (j2ToJ1 q2)]
      fun q1 ↦ partialT F q1.1 + q1.2.2 * partialU F q1.1 :=
    ((continuousAt_fst (p := j2ToJ1 q2)).eventually (ev_diff_two hF)).mono
      fun _ hq ↦ totalDerivBaseT_eq_coord_sum hq
  have hdT : DifferentiableAt ℝ (fun q1 : Jet1Pt2D ↦ partialT F q1.1) (j2ToJ1 q2) :=
    (differentiableAt_partialT hF).comp (j2ToJ1 q2) differentiableAt_fst
  have hdU : DifferentiableAt ℝ (fun q1 : Jet1Pt2D ↦ partialU F q1.1) (j2ToJ1 q2) :=
    (differentiableAt_partialU hF).comp (j2ToJ1 q2) differentiableAt_fst
  rw [totalDerivJ1X_congr_nhds hev, totalDerivJ1X_add hdT (differentiableAt_snd.snd.fun_mul hdU),
    totalDerivJ1X_mul differentiableAt_snd.snd hdU, totalDerivJ1X_comp_base,
    totalDerivJ1X_comp_base, totalDerivJ1X_u_t, totalDerivBaseX_eq_coord_sum
      (differentiableAt_partialT hF), totalDerivBaseX_eq_coord_sum (differentiableAt_partialU hF)]
  simp only [j2ToJ1_fst, j2ToJ1_snd]; rw [← partialT_partialU_eq hF]; ring

/-- Coordinate expansion of `D_t (D_t F)` for a `C²` base function `F`. -/
lemma totalDerivJ1T_totalDerivBaseT_eq_coord_sum (hF : ContDiffAt ℝ 2 F q2.1) :
    totalDerivJ1T (totalDerivBaseT F) q2 = partialT (partialT F) q2.1 +
      2 * q2.2.1.2 * partialT (partialU F) q2.1 + q2.2.1.2 ^ 2 * partialU (partialU F) q2.1 +
        q2.2.2.2.2 * partialU F q2.1 := by
  have hev : totalDerivBaseT F =ᶠ[𝓝 (j2ToJ1 q2)]
      fun q1 ↦ partialT F q1.1 + q1.2.2 * partialU F q1.1 :=
    ((continuousAt_fst (p := j2ToJ1 q2)).eventually (ev_diff_two hF)).mono
      fun _ hq ↦ totalDerivBaseT_eq_coord_sum hq
  have hdT : DifferentiableAt ℝ (fun q1 : Jet1Pt2D ↦ partialT F q1.1) (j2ToJ1 q2) :=
    (differentiableAt_partialT hF).comp (j2ToJ1 q2) differentiableAt_fst
  have hdU : DifferentiableAt ℝ (fun q1 : Jet1Pt2D ↦ partialU F q1.1) (j2ToJ1 q2) :=
    (differentiableAt_partialU hF).comp (j2ToJ1 q2) differentiableAt_fst
  rw [totalDerivJ1T_congr_nhds hev, totalDerivJ1T_add hdT (differentiableAt_snd.snd.fun_mul hdU),
    totalDerivJ1T_mul differentiableAt_snd.snd hdU, totalDerivJ1T_comp_base,
    totalDerivJ1T_comp_base, totalDerivJ1T_u_t, totalDerivBaseT_eq_coord_sum
      (differentiableAt_partialT hF), totalDerivBaseT_eq_coord_sum (differentiableAt_partialU hF)]
  simp only [j2ToJ1_fst, j2ToJ1_snd]; rw [← partialT_partialU_eq hF]; ring
end TotalDerivJ1

section TotalDerivJ2
variable (c : ℝ) (H₁ H₂ : Jet2Pt2D → ℝ) (q3 : Jet3Pt2D)

lemma totalDerivJ2X_def : totalDerivJ2X H₁ q3 = fderiv ℝ H₁ q3.1
    ((1, 0, q3.1.2.1.1), (q3.1.2.2.1, q3.1.2.2.2.1), (q3.2.1, q3.2.2.1, q3.2.2.2.1)) := by rfl

lemma totalDerivJ2T_def : totalDerivJ2T H₁ q3 = fderiv ℝ H₁ q3.1
    ((0, 1, q3.1.2.1.2), (q3.1.2.2.2.1, q3.1.2.2.2.2), (q3.2.2.1, q3.2.2.2.1, q3.2.2.2.2)) := by rfl

private lemma d2x : totalDerivJ2X H₁ q3 = fderiv ℝ H₁ q3.1
    ((1, 0, q3.1.2.1.1), (q3.1.2.2.1, q3.1.2.2.2.1), (q3.2.1, q3.2.2.1, q3.2.2.2.1)) := rfl

private lemma d2t : totalDerivJ2T H₁ q3 = fderiv ℝ H₁ q3.1
    ((0, 1, q3.1.2.1.2), (q3.1.2.2.2.1, q3.1.2.2.2.2), (q3.2.2.1, q3.2.2.2.1, q3.2.2.2.2)) := rfl

@[simp] lemma totalDerivJ2X_zero : totalDerivJ2X (0 : Jet2Pt2D → ℝ) q3 = 0 := by simp [d2x]

@[simp] lemma totalDerivJ2X_const : totalDerivJ2X (fun _ ↦ c) q3 = 0 := by simp [d2x]

@[simp] lemma totalDerivJ2X_neg :
    totalDerivJ2X (fun q ↦ -H₁ q) q3 = -totalDerivJ2X H₁ q3 := by rw [d2x, fderiv_fun_neg]; rfl

@[simp] lemma totalDerivJ2X_smul :
    totalDerivJ2X (fun q ↦ c * H₁ q) q3 = c * totalDerivJ2X H₁ q3 := by
  simp [d2x, fderiv_const_mul_uncond]

@[simp] lemma totalDerivJ2X_u_xx : totalDerivJ2X (fun q : Jet2Pt2D ↦ q.2.2.1) q3 = q3.2.1 := by
  have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := q3.1)).snd.fst; simp [d2x, h.fderiv]

@[simp] lemma totalDerivJ2X_u_xt : totalDerivJ2X (fun q : Jet2Pt2D ↦ q.2.2.2.1) q3 = q3.2.2.1 := by
  have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := q3.1)).snd.snd.fst; simp [d2x, h.fderiv]

@[simp] lemma totalDerivJ2X_u_tt :
    totalDerivJ2X (fun q : Jet2Pt2D ↦ q.2.2.2.2) q3 = q3.2.2.2.1 := by
  have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := q3.1)).snd.snd.snd; simp [d2x, h.fderiv]

@[simp] lemma totalDerivJ2X_comp_j1 (G : Jet1Pt2D → ℝ) : totalDerivJ2X (fun q : Jet2Pt2D ↦
    G (j2ToJ1 q)) q3 = totalDerivJ1X G q3.1 := fderiv_comp_j2ToJ1_apply_uncond G q3.1 _

@[simp] lemma totalDerivJ2X_comp_base (F : ℝ × ℝ × ℝ → ℝ) : totalDerivJ2X (fun q : Jet2Pt2D ↦
    F q.1) q3 = totalDerivBaseX F (j2ToJ1 q3.1) := by
  simpa using totalDerivJ2X_comp_j1 q3 (fun q1 : Jet1Pt2D ↦ F q1.1)

@[simp] lemma totalDerivJ2T_zero : totalDerivJ2T (0 : Jet2Pt2D → ℝ) q3 = 0 := by simp [d2t]

@[simp] lemma totalDerivJ2T_const : totalDerivJ2T (fun _ ↦ c) q3 = 0 := by simp [d2t]

@[simp] lemma totalDerivJ2T_neg :
    totalDerivJ2T (fun q ↦ -H₁ q) q3 = -totalDerivJ2T H₁ q3 := by rw [d2t, fderiv_fun_neg]; rfl

@[simp] lemma totalDerivJ2T_smul :
    totalDerivJ2T (fun q ↦ c * H₁ q) q3 = c * totalDerivJ2T H₁ q3 := by
  simp [d2t, fderiv_const_mul_uncond]

@[simp] lemma totalDerivJ2T_u_xx : totalDerivJ2T (fun q : Jet2Pt2D ↦ q.2.2.1) q3 = q3.2.2.1 := by
  have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := q3.1)).snd.fst; simp [d2t, h.fderiv]

@[simp] lemma totalDerivJ2T_u_xt :
    totalDerivJ2T (fun q : Jet2Pt2D ↦ q.2.2.2.1) q3 = q3.2.2.2.1 := by
  have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := q3.1)).snd.snd.fst; simp [d2t, h.fderiv]

@[simp] lemma totalDerivJ2T_u_tt :
    totalDerivJ2T (fun q : Jet2Pt2D ↦ q.2.2.2.2) q3 = q3.2.2.2.2 := by
  have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := q3.1)).snd.snd.snd; simp [d2t, h.fderiv]

@[simp] lemma totalDerivJ2T_comp_j1 (G : Jet1Pt2D → ℝ) : totalDerivJ2T (fun q : Jet2Pt2D ↦
    G (j2ToJ1 q)) q3 = totalDerivJ1T G q3.1 := fderiv_comp_j2ToJ1_apply_uncond G q3.1 _

@[simp] lemma totalDerivJ2T_comp_base (F : ℝ × ℝ × ℝ → ℝ) : totalDerivJ2T (fun q : Jet2Pt2D ↦
    F q.1) q3 = totalDerivBaseT F (j2ToJ1 q3.1) := by
  simpa using totalDerivJ2T_comp_j1 q3 (fun q1 : Jet1Pt2D ↦ F q1.1)

variable {H₁ H₂ q3}
lemma totalDerivJ2X_congr_nhds (h : H₁ =ᶠ[𝓝 q3.1] H₂) :
    totalDerivJ2X H₁ q3 = totalDerivJ2X H₂ q3 := by simp only [d2x, h.fderiv_eq]

lemma totalDerivJ2T_congr_nhds (h : H₁ =ᶠ[𝓝 q3.1] H₂) :
    totalDerivJ2T H₁ q3 = totalDerivJ2T H₂ q3 := by simp only [d2t, h.fderiv_eq]

lemma totalDerivJ2X_add (h1 : DifferentiableAt ℝ H₁ q3.1) (h2 : DifferentiableAt ℝ H₂ q3.1) :
    totalDerivJ2X (fun q ↦ H₁ q + H₂ q) q3 = totalDerivJ2X H₁ q3 + totalDerivJ2X H₂ q3 := by
  rw [d2x, fderiv_fun_add h1 h2, add_apply]; rfl

lemma totalDerivJ2X_sub (h1 : DifferentiableAt ℝ H₁ q3.1) (h2 : DifferentiableAt ℝ H₂ q3.1) :
    totalDerivJ2X (fun q ↦ H₁ q - H₂ q) q3 = totalDerivJ2X H₁ q3 - totalDerivJ2X H₂ q3 := by
  rw [d2x, fderiv_fun_sub h1 h2, sub_apply]; rfl

lemma totalDerivJ2X_mul (h1 : DifferentiableAt ℝ H₁ q3.1) (h2 : DifferentiableAt ℝ H₂ q3.1) :
    totalDerivJ2X (fun q ↦ H₁ q * H₂ q) q3 = totalDerivJ2X H₁ q3 * H₂ q3.1 +
      H₁ q3.1 * totalDerivJ2X H₂ q3 := by
  rw [d2x, fderiv_fun_mul h1 h2]; simp [d2x, add_comm, mul_comm]

lemma totalDerivJ2T_add (h1 : DifferentiableAt ℝ H₁ q3.1) (h2 : DifferentiableAt ℝ H₂ q3.1) :
    totalDerivJ2T (fun q ↦ H₁ q + H₂ q) q3 = totalDerivJ2T H₁ q3 + totalDerivJ2T H₂ q3 := by
  rw [d2t, fderiv_fun_add h1 h2, add_apply]; rfl

lemma totalDerivJ2T_sub (h1 : DifferentiableAt ℝ H₁ q3.1) (h2 : DifferentiableAt ℝ H₂ q3.1) :
    totalDerivJ2T (fun q ↦ H₁ q - H₂ q) q3 = totalDerivJ2T H₁ q3 - totalDerivJ2T H₂ q3 := by
  rw [d2t, fderiv_fun_sub h1 h2, sub_apply]; rfl

lemma totalDerivJ2T_mul (h1 : DifferentiableAt ℝ H₁ q3.1) (h2 : DifferentiableAt ℝ H₂ q3.1) :
    totalDerivJ2T (fun q ↦ H₁ q * H₂ q) q3 = totalDerivJ2T H₁ q3 * H₂ q3.1 +
      H₁ q3.1 * totalDerivJ2T H₂ q3 := by
  rw [d2t, fderiv_fun_mul h1 h2]; simp [d2t, add_comm, mul_comm]
end TotalDerivJ2

/-! ### 3. Characteristic and first/second prolongations -/

namespace PointVectorField2D

/-- Evolutionary characteristic `Q = φ - ξ u_x - η u_t` of a point vector field `X`. -/
def characteristic (X : PointVectorField2D) (q1 : Jet1Pt2D) : ℝ :=
  X.phi q1.1 - X.xi q1.1 * q1.2.1 - X.eta q1.1 * q1.2.2

/-- First prolongation coefficient `φ^x = D_x φ - u_x D_x ξ - u_t D_x η`. -/
noncomputable def prolongX (X : PointVectorField2D) (q1 : Jet1Pt2D) : ℝ :=
  totalDerivBaseX X.phi q1 - q1.2.1 * totalDerivBaseX X.xi q1 - q1.2.2 * totalDerivBaseX X.eta q1

/-- First prolongation coefficient `φ^t = D_t φ - u_x D_t ξ - u_t D_t η`. -/
noncomputable def prolongT (X : PointVectorField2D) (q1 : Jet1Pt2D) : ℝ :=
  totalDerivBaseT X.phi q1 - q1.2.1 * totalDerivBaseT X.xi q1 - q1.2.2 * totalDerivBaseT X.eta q1

/-- Second prolongation coefficient `φ^{xx} = D_x φ^x - u_{xx} D_x ξ - u_{xt} D_x η`. -/
noncomputable def prolongXX (X : PointVectorField2D) (q2 : Jet2Pt2D) : ℝ :=
  totalDerivJ1X X.prolongX q2 - q2.2.2.1 * totalDerivBaseX X.xi (j2ToJ1 q2) -
    q2.2.2.2.1 * totalDerivBaseX X.eta (j2ToJ1 q2)

/-- Second prolongation coefficient `φ^{xt} = D_t φ^x - u_{xx} D_t ξ - u_{xt} D_t η`. -/
noncomputable def prolongXT (X : PointVectorField2D) (q2 : Jet2Pt2D) : ℝ :=
  totalDerivJ1T X.prolongX q2 - q2.2.2.1 * totalDerivBaseT X.xi (j2ToJ1 q2) -
    q2.2.2.2.1 * totalDerivBaseT X.eta (j2ToJ1 q2)

/-- Second prolongation coefficient `φ^{tt} = D_t φ^t - u_{xt} D_t ξ - u_{tt} D_t η`. -/
noncomputable def prolongTT (X : PointVectorField2D) (q2 : Jet2Pt2D) : ℝ :=
  totalDerivJ1T X.prolongT q2 - q2.2.2.2.1 * totalDerivBaseT X.xi (j2ToJ1 q2) -
    q2.2.2.2.2 * totalDerivBaseT X.eta (j2ToJ1 q2)

section ProlongDefs
variable (X : PointVectorField2D) (q1 : Jet1Pt2D) (q2 : Jet2Pt2D)
lemma characteristic_def :
    X.characteristic q1 = X.phi q1.1 - X.xi q1.1 * q1.2.1 - X.eta q1.1 * q1.2.2 := by rfl

lemma prolongX_def : X.prolongX q1 = totalDerivBaseX X.phi q1 -
    q1.2.1 * totalDerivBaseX X.xi q1 - q1.2.2 * totalDerivBaseX X.eta q1 := by rfl

lemma prolongT_def : X.prolongT q1 = totalDerivBaseT X.phi q1 -
    q1.2.1 * totalDerivBaseT X.xi q1 - q1.2.2 * totalDerivBaseT X.eta q1 := by rfl

lemma prolongXX_def : X.prolongXX q2 = totalDerivJ1X X.prolongX q2 -
    q2.2.2.1 * totalDerivBaseX X.xi (j2ToJ1 q2) -
    q2.2.2.2.1 * totalDerivBaseX X.eta (j2ToJ1 q2) := by rfl

lemma prolongXT_def : X.prolongXT q2 = totalDerivJ1T X.prolongX q2 -
    q2.2.2.1 * totalDerivBaseT X.xi (j2ToJ1 q2) -
    q2.2.2.2.1 * totalDerivBaseT X.eta (j2ToJ1 q2) := by rfl

lemma prolongTT_def : X.prolongTT q2 = totalDerivJ1T X.prolongT q2 -
    q2.2.2.2.1 * totalDerivBaseT X.xi (j2ToJ1 q2) -
    q2.2.2.2.2 * totalDerivBaseT X.eta (j2ToJ1 q2) := by rfl

private lemma cd : X.characteristic q1 = X.phi q1.1 - X.xi q1.1 * q1.2.1 - X.eta q1.1 * q1.2.2 :=
  rfl

private lemma px : X.prolongX q1 = totalDerivBaseX X.phi q1 -
    q1.2.1 * totalDerivBaseX X.xi q1 - q1.2.2 * totalDerivBaseX X.eta q1 := rfl

private lemma pt : X.prolongT q1 = totalDerivBaseT X.phi q1 -
    q1.2.1 * totalDerivBaseT X.xi q1 - q1.2.2 * totalDerivBaseT X.eta q1 := rfl

private lemma pxx : X.prolongXX q2 = totalDerivJ1X X.prolongX q2 -
    q2.2.2.1 * totalDerivBaseX X.xi (j2ToJ1 q2) -
    q2.2.2.2.1 * totalDerivBaseX X.eta (j2ToJ1 q2) := rfl

private lemma pxt : X.prolongXT q2 = totalDerivJ1T X.prolongX q2 -
    q2.2.2.1 * totalDerivBaseT X.xi (j2ToJ1 q2) -
    q2.2.2.2.1 * totalDerivBaseT X.eta (j2ToJ1 q2) := rfl

private lemma ptt : X.prolongTT q2 = totalDerivJ1T X.prolongT q2 -
    q2.2.2.2.1 * totalDerivBaseT X.xi (j2ToJ1 q2) -
    q2.2.2.2.2 * totalDerivBaseT X.eta (j2ToJ1 q2) := rfl
end ProlongDefs

section ProlongSimp
private lemma hgen : (0 : PointVectorField2D).xi = 0 ∧ (0 : PointVectorField2D).eta = 0 ∧
    (0 : PointVectorField2D).phi = 0 ∧
    transX.xi = (fun _ ↦ 1) ∧ transX.eta = (fun _ ↦ 0) ∧ transX.phi = (fun _ ↦ 0) ∧
    transT.xi = (fun _ ↦ 0) ∧ transT.eta = (fun _ ↦ 1) ∧ transT.phi = (fun _ ↦ 0) ∧
    transU.xi = (fun _ ↦ 0) ∧ transU.eta = (fun _ ↦ 0) ∧ transU.phi = (fun _ ↦ 1) ∧
    scaleX.xi = (fun p ↦ p.1) ∧ scaleX.eta = (fun _ ↦ 0) ∧ scaleX.phi = (fun _ ↦ 0) ∧
    scaleT.xi = (fun _ ↦ 0) ∧ scaleT.eta = (fun p ↦ p.2.1) ∧ scaleT.phi = (fun _ ↦ 0) ∧
    scaleU.xi = (fun _ ↦ 0) ∧ scaleU.eta = (fun _ ↦ 0) ∧ scaleU.phi = (fun p ↦ p.2.2) :=
  ⟨funext zero_xi, funext zero_eta, funext zero_phi, funext transX_xi, funext transX_eta,
    funext transX_phi, funext transT_xi, funext transT_eta, funext transT_phi, funext transU_xi,
    funext transU_eta, funext transU_phi, funext scaleX_xi, funext scaleX_eta, funext scaleX_phi,
    funext scaleT_xi, funext scaleT_eta, funext scaleT_phi, funext scaleU_xi, funext scaleU_eta,
    funext scaleU_phi⟩

private lemma hsmul (c : ℝ) (X : PointVectorField2D) : (c • X).xi = (fun q ↦ c * X.xi q) ∧
    (c • X).eta = (fun q ↦ c * X.eta q) ∧ (c • X).phi = (fun q ↦ c * X.phi q) :=
  ⟨funext (smul_xi c X), funext (smul_eta c X), funext (smul_phi c X)⟩

private lemma hadd (X Y : PointVectorField2D) : (X + Y).xi = (fun q ↦ X.xi q + Y.xi q) ∧
    (X + Y).eta = (fun q ↦ X.eta q + Y.eta q) ∧ (X + Y).phi = (fun q ↦ X.phi q + Y.phi q) :=
  ⟨funext (add_xi X Y), funext (add_eta X Y), funext (add_phi X Y)⟩

variable (c : ℝ) (X Y : PointVectorField2D) (q1 : Jet1Pt2D) (q2 : Jet2Pt2D)
@[simp] lemma characteristic_zero : (0 : PointVectorField2D).characteristic q1 = 0 := by simp [cd]

@[simp] lemma characteristic_smul : (c • X).characteristic q1 = c * X.characteristic q1 := by
  simp [cd]; ring

@[simp] lemma characteristic_transX : transX.characteristic q1 = -q1.2.1 := by simp [cd]

@[simp] lemma characteristic_transT : transT.characteristic q1 = -q1.2.2 := by simp [cd]

@[simp] lemma characteristic_transU : transU.characteristic q1 = 1 := by simp [cd]

@[simp] lemma characteristic_scaleX : scaleX.characteristic q1 = -q1.1.1 * q1.2.1 := by simp [cd]

@[simp] lemma characteristic_scaleT : scaleT.characteristic q1 = -q1.1.2.1 * q1.2.2 := by simp [cd]

@[simp] lemma characteristic_scaleU : scaleU.characteristic q1 = q1.1.2.2 := by simp [cd]

@[simp] lemma prolongX_zero : (0 : PointVectorField2D).prolongX q1 = 0 := by simp [px, hgen]

@[simp] lemma prolongT_zero : (0 : PointVectorField2D).prolongT q1 = 0 := by simp [pt, hgen]

@[simp] lemma prolongX_smul : (c • X).prolongX q1 = c * X.prolongX q1 := by simp [px, hsmul]; ring

@[simp] lemma prolongT_smul : (c • X).prolongT q1 = c * X.prolongT q1 := by simp [pt, hsmul]; ring

@[simp] lemma prolongX_transX : transX.prolongX q1 = 0 := by simp [px, hgen]

@[simp] lemma prolongT_transX : transX.prolongT q1 = 0 := by simp [pt, hgen]

@[simp] lemma prolongX_transT : transT.prolongX q1 = 0 := by simp [px, hgen]

@[simp] lemma prolongT_transT : transT.prolongT q1 = 0 := by simp [pt, hgen]

@[simp] lemma prolongX_transU : transU.prolongX q1 = 0 := by simp [px, hgen]

@[simp] lemma prolongT_transU : transU.prolongT q1 = 0 := by simp [pt, hgen]

@[simp] lemma prolongX_scaleX : scaleX.prolongX q1 = -q1.2.1 := by simp [px, hgen]

@[simp] lemma prolongT_scaleX : scaleX.prolongT q1 = 0 := by simp [pt, hgen]

@[simp] lemma prolongX_scaleT : scaleT.prolongX q1 = 0 := by simp [px, hgen]

@[simp] lemma prolongT_scaleT : scaleT.prolongT q1 = -q1.2.2 := by simp [pt, hgen]

@[simp] lemma prolongX_scaleU : scaleU.prolongX q1 = q1.2.1 := by simp [px, hgen]

@[simp] lemma prolongT_scaleU : scaleU.prolongT q1 = q1.2.2 := by simp [pt, hgen]

private lemma hpx : (0 : PointVectorField2D).prolongX = 0 ∧ transX.prolongX = 0 ∧
    transT.prolongX = 0 ∧ transU.prolongX = 0 ∧ scaleX.prolongX = (fun q ↦ -q.2.1) ∧
    scaleT.prolongX = 0 ∧ scaleU.prolongX = (fun q ↦ q.2.1) ∧
    (0 : PointVectorField2D).prolongT = 0 ∧ transX.prolongT = 0 ∧ transT.prolongT = 0 ∧
    transU.prolongT = 0 ∧ scaleX.prolongT = 0 ∧ scaleT.prolongT = (fun q ↦ -q.2.2) ∧
    scaleU.prolongT = (fun q ↦ q.2.2) :=
  ⟨funext prolongX_zero, funext prolongX_transX, funext prolongX_transT, funext prolongX_transU,
    funext prolongX_scaleX, funext prolongX_scaleT, funext prolongX_scaleU, funext prolongT_zero,
    funext prolongT_transX, funext prolongT_transT, funext prolongT_transU, funext prolongT_scaleX,
    funext prolongT_scaleT, funext prolongT_scaleU⟩

@[simp] lemma prolongXX_zero : (0 : PointVectorField2D).prolongXX q2 = 0 := by simp [pxx, hgen, hpx]

@[simp] lemma prolongXT_zero : (0 : PointVectorField2D).prolongXT q2 = 0 := by simp [pxt, hgen, hpx]

@[simp] lemma prolongTT_zero : (0 : PointVectorField2D).prolongTT q2 = 0 := by simp [ptt, hgen, hpx]

@[simp] lemma prolongXX_smul : (c • X).prolongXX q2 = c * X.prolongXX q2 := by
  simp [pxx, hsmul, funext (prolongX_smul c X)]; ring

@[simp] lemma prolongXT_smul : (c • X).prolongXT q2 = c * X.prolongXT q2 := by
  simp [pxt, hsmul, funext (prolongX_smul c X)]; ring

@[simp] lemma prolongTT_smul : (c • X).prolongTT q2 = c * X.prolongTT q2 := by
  simp [ptt, hsmul, funext (prolongT_smul c X)]; ring

@[simp] lemma prolongXX_transX : transX.prolongXX q2 = 0 := by simp [pxx, hgen, hpx]

@[simp] lemma prolongXT_transX : transX.prolongXT q2 = 0 := by simp [pxt, hgen, hpx]

@[simp] lemma prolongTT_transX : transX.prolongTT q2 = 0 := by simp [ptt, hgen, hpx]

@[simp] lemma prolongXX_transT : transT.prolongXX q2 = 0 := by simp [pxx, hgen, hpx]

@[simp] lemma prolongXT_transT : transT.prolongXT q2 = 0 := by simp [pxt, hgen, hpx]

@[simp] lemma prolongTT_transT : transT.prolongTT q2 = 0 := by simp [ptt, hgen, hpx]

@[simp] lemma prolongXX_transU : transU.prolongXX q2 = 0 := by simp [pxx, hgen, hpx]

@[simp] lemma prolongXT_transU : transU.prolongXT q2 = 0 := by simp [pxt, hgen, hpx]

@[simp] lemma prolongTT_transU : transU.prolongTT q2 = 0 := by simp [ptt, hgen, hpx]

@[simp] lemma prolongXX_scaleX : scaleX.prolongXX q2 = -2 * q2.2.2.1 := by
  simp [pxx, hgen, hpx]; ring

@[simp] lemma prolongXT_scaleX : scaleX.prolongXT q2 = -q2.2.2.2.1 := by simp [pxt, hgen, hpx]

@[simp] lemma prolongTT_scaleX : scaleX.prolongTT q2 = 0 := by simp [ptt, hgen, hpx]

@[simp] lemma prolongXX_scaleT : scaleT.prolongXX q2 = 0 := by simp [pxx, hgen, hpx]

@[simp] lemma prolongXT_scaleT : scaleT.prolongXT q2 = -q2.2.2.2.1 := by simp [pxt, hgen, hpx]

@[simp] lemma prolongTT_scaleT : scaleT.prolongTT q2 = -2 * q2.2.2.2.2 := by
  simp [ptt, hgen, hpx]; ring

@[simp] lemma prolongXX_scaleU : scaleU.prolongXX q2 = q2.2.2.1 := by simp [pxx, hgen, hpx]

@[simp] lemma prolongXT_scaleU : scaleU.prolongXT q2 = q2.2.2.2.1 := by simp [pxt, hgen, hpx]

@[simp] lemma prolongTT_scaleU : scaleU.prolongTT q2 = q2.2.2.2.2 := by simp [ptt, hgen, hpx]
end ProlongSimp

section ProlongTheorems
variable {X Y : PointVectorField2D} {q1 : Jet1Pt2D} {q2 : Jet2Pt2D} {q3 : Jet3Pt2D}

lemma prolongX_add (hXxi : DifferentiableAt ℝ X.xi q1.1) (hYxi : DifferentiableAt ℝ Y.xi q1.1)
    (hXeta : DifferentiableAt ℝ X.eta q1.1) (hYeta : DifferentiableAt ℝ Y.eta q1.1)
    (hXphi : DifferentiableAt ℝ X.phi q1.1) (hYphi : DifferentiableAt ℝ Y.phi q1.1) :
    (X + Y).prolongX q1 = X.prolongX q1 + Y.prolongX q1 := by
  rw [px, (hadd X Y).1, (hadd X Y).2.1, (hadd X Y).2.2, totalDerivBaseX_add hXphi hYphi,
    totalDerivBaseX_add hXxi hYxi, totalDerivBaseX_add hXeta hYeta, px, px]; ring

lemma prolongT_add (hXxi : DifferentiableAt ℝ X.xi q1.1) (hYxi : DifferentiableAt ℝ Y.xi q1.1)
    (hXeta : DifferentiableAt ℝ X.eta q1.1) (hYeta : DifferentiableAt ℝ Y.eta q1.1)
    (hXphi : DifferentiableAt ℝ X.phi q1.1) (hYphi : DifferentiableAt ℝ Y.phi q1.1) :
    (X + Y).prolongT q1 = X.prolongT q1 + Y.prolongT q1 := by
  rw [pt, (hadd X Y).1, (hadd X Y).2.1, (hadd X Y).2.2, totalDerivBaseT_add hXphi hYphi,
    totalDerivBaseT_add hXxi hYxi, totalDerivBaseT_add hXeta hYeta, pt, pt]; ring

private lemma diffAt_dbX {F : ℝ × ℝ × ℝ → ℝ} {q1 : Jet1Pt2D} (hF : ContDiffAt ℝ 2 F q1.1) :
    DifferentiableAt ℝ (totalDerivBaseX F) q1 :=
  differentiableAt_totalDerivBaseX (q2 := (q1.1, q1.2, 0, 0, 0)) hF

private lemma diffAt_dbT {F : ℝ × ℝ × ℝ → ℝ} {q1 : Jet1Pt2D} (hF : ContDiffAt ℝ 2 F q1.1) :
    DifferentiableAt ℝ (totalDerivBaseT F) q1 :=
  differentiableAt_totalDerivBaseT (q2 := (q1.1, q1.2, 0, 0, 0)) hF

private lemma dAt2 {f : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ} (h : ContDiffAt ℝ 2 f p) :
    DifferentiableAt ℝ f p := h.differentiableAt (by norm_num)

lemma differentiableAt_prolongX (hxi : ContDiffAt ℝ 2 X.xi q1.1)
    (heta : ContDiffAt ℝ 2 X.eta q1.1) (hphi : ContDiffAt ℝ 2 X.phi q1.1) :
    DifferentiableAt ℝ X.prolongX q1 :=
  ((diffAt_dbX hphi).fun_sub (differentiableAt_snd.fst.fun_mul (diffAt_dbX hxi))).fun_sub
    (differentiableAt_snd.snd.fun_mul (diffAt_dbX heta))

lemma differentiableAt_prolongT (hxi : ContDiffAt ℝ 2 X.xi q1.1)
    (heta : ContDiffAt ℝ 2 X.eta q1.1) (hphi : ContDiffAt ℝ 2 X.phi q1.1) :
    DifferentiableAt ℝ X.prolongT q1 :=
  ((diffAt_dbT hphi).fun_sub (differentiableAt_snd.fst.fun_mul (diffAt_dbT hxi))).fun_sub
    (differentiableAt_snd.snd.fun_mul (diffAt_dbT heta))

private lemma prolong_add_nhds {X Y : PointVectorField2D} {p : Jet1Pt2D}
    (h1 : ContDiffAt ℝ 2 X.xi p.1) (h2 : ContDiffAt ℝ 2 Y.xi p.1)
    (h3 : ContDiffAt ℝ 2 X.eta p.1) (h4 : ContDiffAt ℝ 2 Y.eta p.1)
    (h5 : ContDiffAt ℝ 2 X.phi p.1) (h6 : ContDiffAt ℝ 2 Y.phi p.1) :
    ((X + Y).prolongX =ᶠ[𝓝 p] fun q ↦ X.prolongX q + Y.prolongX q) ∧
      ((X + Y).prolongT =ᶠ[𝓝 p] fun q ↦ X.prolongT q + Y.prolongT q) := by
  have hev := (continuousAt_fst (p := p)).eventually ((ev_diff_two h1).and ((ev_diff_two h2).and
    ((ev_diff_two h3).and ((ev_diff_two h4).and ((ev_diff_two h5).and (ev_diff_two h6))))))
  exact ⟨hev.mono fun _ ⟨a, b, c, d, e, f⟩ ↦ prolongX_add a b c d e f,
    hev.mono fun _ ⟨a, b, c, d, e, f⟩ ↦ prolongT_add a b c d e f⟩

lemma prolongXX_add (hXxi : ContDiffAt ℝ 2 X.xi q2.1) (hYxi : ContDiffAt ℝ 2 Y.xi q2.1)
    (hXeta : ContDiffAt ℝ 2 X.eta q2.1) (hYeta : ContDiffAt ℝ 2 Y.eta q2.1)
    (hXphi : ContDiffAt ℝ 2 X.phi q2.1) (hYphi : ContDiffAt ℝ 2 Y.phi q2.1) :
    (X + Y).prolongXX q2 = X.prolongXX q2 + Y.prolongXX q2 := by
  rw [pxx, totalDerivJ1X_congr_nhds (prolong_add_nhds hXxi hYxi hXeta hYeta hXphi hYphi).1,
    totalDerivJ1X_add (differentiableAt_prolongX hXxi hXeta hXphi) (differentiableAt_prolongX hYxi
      hYeta hYphi), (hadd X Y).1, (hadd X Y).2.1, totalDerivBaseX_add (dAt2 hXxi) (dAt2 hYxi),
    totalDerivBaseX_add (dAt2 hXeta) (dAt2 hYeta), pxx, pxx]; ring

lemma prolongXT_add (hXxi : ContDiffAt ℝ 2 X.xi q2.1) (hYxi : ContDiffAt ℝ 2 Y.xi q2.1)
    (hXeta : ContDiffAt ℝ 2 X.eta q2.1) (hYeta : ContDiffAt ℝ 2 Y.eta q2.1)
    (hXphi : ContDiffAt ℝ 2 X.phi q2.1) (hYphi : ContDiffAt ℝ 2 Y.phi q2.1) :
    (X + Y).prolongXT q2 = X.prolongXT q2 + Y.prolongXT q2 := by
  rw [pxt, totalDerivJ1T_congr_nhds (prolong_add_nhds hXxi hYxi hXeta hYeta hXphi hYphi).1,
    totalDerivJ1T_add (differentiableAt_prolongX hXxi hXeta hXphi) (differentiableAt_prolongX hYxi
      hYeta hYphi), (hadd X Y).1, (hadd X Y).2.1, totalDerivBaseT_add (dAt2 hXxi) (dAt2 hYxi),
    totalDerivBaseT_add (dAt2 hXeta) (dAt2 hYeta), pxt, pxt]; ring

lemma prolongTT_add (hXxi : ContDiffAt ℝ 2 X.xi q2.1) (hYxi : ContDiffAt ℝ 2 Y.xi q2.1)
    (hXeta : ContDiffAt ℝ 2 X.eta q2.1) (hYeta : ContDiffAt ℝ 2 Y.eta q2.1)
    (hXphi : ContDiffAt ℝ 2 X.phi q2.1) (hYphi : ContDiffAt ℝ 2 Y.phi q2.1) :
    (X + Y).prolongTT q2 = X.prolongTT q2 + Y.prolongTT q2 := by
  rw [ptt, totalDerivJ1T_congr_nhds (prolong_add_nhds hXxi hYxi hXeta hYeta hXphi hYphi).2,
    totalDerivJ1T_add (differentiableAt_prolongT hXxi hXeta hXphi) (differentiableAt_prolongT hYxi
      hYeta hYphi), (hadd X Y).1, (hadd X Y).2.1, totalDerivBaseT_add (dAt2 hXxi) (dAt2 hYxi),
    totalDerivBaseT_add (dAt2 hXeta) (dAt2 hYeta), ptt, ptt]; ring

private lemma totalDerivJ1X_lin3 {A B C : Jet1Pt2D → ℝ} {q2 : Jet2Pt2D}
    (hA : DifferentiableAt ℝ A (j2ToJ1 q2)) (hB : DifferentiableAt ℝ B (j2ToJ1 q2))
    (hC : DifferentiableAt ℝ C (j2ToJ1 q2)) :
    totalDerivJ1X (fun q1 ↦ A q1 - q1.2.1 * B q1 - q1.2.2 * C q1) q2 = totalDerivJ1X A q2 -
      q2.2.2.1 * B (j2ToJ1 q2) - q2.2.1.1 * totalDerivJ1X B q2 -
        q2.2.2.2.1 * C (j2ToJ1 q2) - q2.2.1.2 * totalDerivJ1X C q2 := by
  rw [totalDerivJ1X_sub (hA.fun_sub (differentiableAt_snd.fst.fun_mul hB))
      (differentiableAt_snd.snd.fun_mul hC), totalDerivJ1X_sub hA (differentiableAt_snd.fst.fun_mul
      hB), totalDerivJ1X_mul differentiableAt_snd.fst hB, totalDerivJ1X_mul differentiableAt_snd.snd
      hC, totalDerivJ1X_u_x, totalDerivJ1X_u_t]; simp only [j2ToJ1_snd]; ring

private lemma totalDerivJ1T_lin3 {A B C : Jet1Pt2D → ℝ} {q2 : Jet2Pt2D}
    (hA : DifferentiableAt ℝ A (j2ToJ1 q2)) (hB : DifferentiableAt ℝ B (j2ToJ1 q2))
    (hC : DifferentiableAt ℝ C (j2ToJ1 q2)) :
    totalDerivJ1T (fun q1 ↦ A q1 - q1.2.1 * B q1 - q1.2.2 * C q1) q2 = totalDerivJ1T A q2 -
      q2.2.2.2.1 * B (j2ToJ1 q2) - q2.2.1.1 * totalDerivJ1T B q2 -
        q2.2.2.2.2 * C (j2ToJ1 q2) - q2.2.1.2 * totalDerivJ1T C q2 := by
  rw [totalDerivJ1T_sub (hA.fun_sub (differentiableAt_snd.fst.fun_mul hB))
      (differentiableAt_snd.snd.fun_mul hC), totalDerivJ1T_sub hA (differentiableAt_snd.fst.fun_mul
      hB), totalDerivJ1T_mul differentiableAt_snd.fst hB, totalDerivJ1T_mul differentiableAt_snd.snd
      hC, totalDerivJ1T_u_x, totalDerivJ1T_u_t]; simp only [j2ToJ1_snd]; ring

private lemma char_eq_lin3 (X : PointVectorField2D) :
    X.characteristic = fun q1 ↦ X.phi q1.1 - q1.2.1 * X.xi q1.1 - q1.2.2 * X.eta q1.1 :=
  funext fun q1 ↦ by rw [cd]; ring

private lemma diffAt_fst_comp {f : ℝ × ℝ × ℝ → ℝ} {q1 : Jet1Pt2D}
    (hf : DifferentiableAt ℝ f q1.1) : DifferentiableAt ℝ (fun q : Jet1Pt2D ↦ f q.1) q1 :=
  hf.comp q1 differentiableAt_fst

/-- First spatial prolongation formula in terms of the characteristic `Q`:
`φ^x = D_x Q + ξ u_{xx} + η u_{xt}`. -/
theorem prolongX_eq_characteristic (hxi : DifferentiableAt ℝ X.xi q2.1)
    (heta : DifferentiableAt ℝ X.eta q2.1) (hphi : DifferentiableAt ℝ X.phi q2.1) :
    X.prolongX (j2ToJ1 q2) =
      totalDerivJ1X X.characteristic q2 + X.xi q2.1 * q2.2.2.1 + X.eta q2.1 * q2.2.2.2.1 := by
  rw [char_eq_lin3, totalDerivJ1X_lin3 (diffAt_fst_comp hphi) (diffAt_fst_comp hxi)
      (diffAt_fst_comp heta), totalDerivJ1X_comp_base, totalDerivJ1X_comp_base,
    totalDerivJ1X_comp_base, px]; simp only [j2ToJ1_fst, j2ToJ1_snd]; ring

/-- First temporal prolongation formula in terms of the characteristic `Q`:
`φ^t = D_t Q + ξ u_{xt} + η u_{tt}`. -/
theorem prolongT_eq_characteristic (hxi : DifferentiableAt ℝ X.xi q2.1)
    (heta : DifferentiableAt ℝ X.eta q2.1) (hphi : DifferentiableAt ℝ X.phi q2.1) :
    X.prolongT (j2ToJ1 q2) =
      totalDerivJ1T X.characteristic q2 + X.xi q2.1 * q2.2.2.2.1 + X.eta q2.1 * q2.2.2.2.2 := by
  rw [char_eq_lin3, totalDerivJ1T_lin3 (diffAt_fst_comp hphi) (diffAt_fst_comp hxi)
      (diffAt_fst_comp heta), totalDerivJ1T_comp_base, totalDerivJ1T_comp_base,
    totalDerivJ1T_comp_base, pt]; simp only [j2ToJ1_fst, j2ToJ1_snd]; ring

/-- Symmetry of the mixed second prolongation coefficient:
`φ^{xt} = D_x φ^t - u_{xt} D_x ξ - u_{tt} D_x η` for `C²` vector fields. -/
theorem prolongXT_eq_totalDerivJ1X_prolongT (hxi : ContDiffAt ℝ 2 X.xi q2.1)
    (heta : ContDiffAt ℝ 2 X.eta q2.1) (hphi : ContDiffAt ℝ 2 X.phi q2.1) :
    X.prolongXT q2 = totalDerivJ1X X.prolongT q2 - q2.2.2.2.1 * totalDerivBaseX X.xi (j2ToJ1 q2) -
      q2.2.2.2.2 * totalDerivBaseX X.eta (j2ToJ1 q2) := by
  rw [pxt, show totalDerivJ1T X.prolongX q2 = totalDerivJ1T (fun q1 ↦ totalDerivBaseX X.phi q1 -
      q1.2.1 * totalDerivBaseX X.xi q1 - q1.2.2 * totalDerivBaseX X.eta q1) q2 from rfl,
    show totalDerivJ1X X.prolongT q2 = totalDerivJ1X (fun q1 ↦ totalDerivBaseT X.phi q1 -
      q1.2.1 * totalDerivBaseT X.xi q1 - q1.2.2 * totalDerivBaseT X.eta q1) q2 from rfl,
    totalDerivJ1T_lin3 (differentiableAt_totalDerivBaseX hphi)
      (differentiableAt_totalDerivBaseX hxi) (differentiableAt_totalDerivBaseX heta),
    totalDerivJ1X_lin3 (differentiableAt_totalDerivBaseT hphi)
      (differentiableAt_totalDerivBaseT hxi) (differentiableAt_totalDerivBaseT heta),
    totalDerivJ1T_totalDerivBaseX_eq hphi, totalDerivJ1T_totalDerivBaseX_eq hxi,
    totalDerivJ1T_totalDerivBaseX_eq heta]; ring

private lemma prolong_char_nhds {X : PointVectorField2D} {p : Jet2Pt2D}
    (h1 : ContDiffAt ℝ 2 X.xi p.1) (h2 : ContDiffAt ℝ 2 X.eta p.1)
    (h3 : ContDiffAt ℝ 2 X.phi p.1) :
    ((fun q2 ↦ totalDerivJ1X X.characteristic q2) =ᶠ[𝓝 p]
      fun q2 ↦ X.prolongX (j2ToJ1 q2) - X.xi q2.1 * q2.2.2.1 - X.eta q2.1 * q2.2.2.2.1) ∧
    ((fun q2 ↦ totalDerivJ1T X.characteristic q2) =ᶠ[𝓝 p]
      fun q2 ↦ X.prolongT (j2ToJ1 q2) - X.xi q2.1 * q2.2.2.2.1 - X.eta q2.1 * q2.2.2.2.2) := by
  have hev := (continuousAt_fst (p := p)).eventually
    ((ev_diff_two h1).and ((ev_diff_two h2).and (ev_diff_two h3)))
  exact ⟨hev.mono fun _ ⟨a, b, c⟩ ↦ by dsimp only; rw [prolongX_eq_characteristic a b c]; ring,
    hev.mono fun _ ⟨a, b, c⟩ ↦ by dsimp only; rw [prolongT_eq_characteristic a b c]; ring⟩

private lemma totalDerivJ2X_sub_j1_coord {P : Jet1Pt2D → ℝ} {B C : ℝ × ℝ × ℝ → ℝ}
    {a b : Jet2Pt2D → ℝ} {q3 : Jet3Pt2D} (hP : DifferentiableAt ℝ P (j2ToJ1 q3.1))
    (hB : DifferentiableAt ℝ B q3.1.1) (hC : DifferentiableAt ℝ C q3.1.1)
    (ha : DifferentiableAt ℝ a q3.1) (hb : DifferentiableAt ℝ b q3.1) :
    totalDerivJ2X (fun q2 ↦ P (j2ToJ1 q2) - B q2.1 * a q2 - C q2.1 * b q2) q3 =
      totalDerivJ1X P q3.1 - totalDerivBaseX B (j2ToJ1 q3.1) * a q3.1 -
        B q3.1.1 * totalDerivJ2X a q3 -
        totalDerivBaseX C (j2ToJ1 q3.1) * b q3.1 - C q3.1.1 * totalDerivJ2X b q3 := by
  have hPj : DifferentiableAt ℝ (fun q2 : Jet2Pt2D ↦ P (j2ToJ1 q2)) q3.1 :=
    hP.comp q3.1 j2ToJ1CLM.hasFDerivAt.differentiableAt
  have hBj : DifferentiableAt ℝ (fun q2 : Jet2Pt2D ↦ B q2.1) q3.1 := hB.comp _ differentiableAt_fst
  have hCj : DifferentiableAt ℝ (fun q2 : Jet2Pt2D ↦ C q2.1) q3.1 := hC.comp _ differentiableAt_fst
  rw [totalDerivJ2X_sub (hPj.fun_sub (hBj.fun_mul ha)) (hCj.fun_mul hb),
    totalDerivJ2X_sub hPj (hBj.fun_mul ha), totalDerivJ2X_mul hBj ha, totalDerivJ2X_mul hCj hb,
    totalDerivJ2X_comp_j1, totalDerivJ2X_comp_base, totalDerivJ2X_comp_base]; ring

private lemma totalDerivJ2T_sub_j1_coord {P : Jet1Pt2D → ℝ} {B C : ℝ × ℝ × ℝ → ℝ}
    {a b : Jet2Pt2D → ℝ} {q3 : Jet3Pt2D} (hP : DifferentiableAt ℝ P (j2ToJ1 q3.1))
    (hB : DifferentiableAt ℝ B q3.1.1) (hC : DifferentiableAt ℝ C q3.1.1)
    (ha : DifferentiableAt ℝ a q3.1) (hb : DifferentiableAt ℝ b q3.1) :
    totalDerivJ2T (fun q2 ↦ P (j2ToJ1 q2) - B q2.1 * a q2 - C q2.1 * b q2) q3 =
      totalDerivJ1T P q3.1 - totalDerivBaseT B (j2ToJ1 q3.1) * a q3.1 -
        B q3.1.1 * totalDerivJ2T a q3 -
        totalDerivBaseT C (j2ToJ1 q3.1) * b q3.1 - C q3.1.1 * totalDerivJ2T b q3 := by
  have hPj : DifferentiableAt ℝ (fun q2 : Jet2Pt2D ↦ P (j2ToJ1 q2)) q3.1 :=
    hP.comp q3.1 j2ToJ1CLM.hasFDerivAt.differentiableAt
  have hBj : DifferentiableAt ℝ (fun q2 : Jet2Pt2D ↦ B q2.1) q3.1 := hB.comp _ differentiableAt_fst
  have hCj : DifferentiableAt ℝ (fun q2 : Jet2Pt2D ↦ C q2.1) q3.1 := hC.comp _ differentiableAt_fst
  rw [totalDerivJ2T_sub (hPj.fun_sub (hBj.fun_mul ha)) (hCj.fun_mul hb),
    totalDerivJ2T_sub hPj (hBj.fun_mul ha), totalDerivJ2T_mul hBj ha, totalDerivJ2T_mul hCj hb,
    totalDerivJ2T_comp_j1, totalDerivJ2T_comp_base, totalDerivJ2T_comp_base]; ring

/-- Third-derivative cancellation for `φ^{xx}`: `D_x(D_x Q) + ξ u_{xxx} + η u_{xxt} = φ^{xx}`. -/
theorem prolongXX_eq_characteristic (hxi : ContDiffAt ℝ 2 X.xi q3.1.1)
    (heta : ContDiffAt ℝ 2 X.eta q3.1.1) (hphi : ContDiffAt ℝ 2 X.phi q3.1.1) :
    totalDerivJ2X (fun q2 ↦ totalDerivJ1X X.characteristic q2) q3 +
        X.xi q3.1.1 * q3.2.1 + X.eta q3.1.1 * q3.2.2.1 = X.prolongXX q3.1 := by
  rw [totalDerivJ2X_congr_nhds (prolong_char_nhds hxi heta hphi).1, totalDerivJ2X_sub_j1_coord
      (differentiableAt_prolongX hxi heta hphi) (dAt2 hxi) (dAt2 heta) differentiableAt_snd.snd.fst
      differentiableAt_snd.snd.snd.fst, totalDerivJ2X_u_xx, totalDerivJ2X_u_xt, pxx]; ring

/-- Third-derivative cancellation for `φ^{xt}`: `D_x(D_t Q) + ξ u_{xxt} + η u_{xtt} = φ^{xt}`. -/
theorem prolongXT_eq_characteristic (hxi : ContDiffAt ℝ 2 X.xi q3.1.1)
    (heta : ContDiffAt ℝ 2 X.eta q3.1.1) (hphi : ContDiffAt ℝ 2 X.phi q3.1.1) :
    totalDerivJ2X (fun q2 ↦ totalDerivJ1T X.characteristic q2) q3 +
        X.xi q3.1.1 * q3.2.2.1 + X.eta q3.1.1 * q3.2.2.2.1 = X.prolongXT q3.1 := by
  rw [totalDerivJ2X_congr_nhds (prolong_char_nhds hxi heta hphi).2, totalDerivJ2X_sub_j1_coord
      (differentiableAt_prolongT hxi heta hphi) (dAt2 hxi) (dAt2 heta)
      differentiableAt_snd.snd.snd.fst differentiableAt_snd.snd.snd.snd, totalDerivJ2X_u_xt,
    totalDerivJ2X_u_tt, prolongXT_eq_totalDerivJ1X_prolongT hxi heta hphi]; ring

/-- Third-derivative cancellation for `φ^{tt}`: `D_t(D_t Q) + ξ u_{xtt} + η u_{ttt} = φ^{tt}`. -/
theorem prolongTT_eq_characteristic (hxi : ContDiffAt ℝ 2 X.xi q3.1.1)
    (heta : ContDiffAt ℝ 2 X.eta q3.1.1) (hphi : ContDiffAt ℝ 2 X.phi q3.1.1) :
    totalDerivJ2T (fun q2 ↦ totalDerivJ1T X.characteristic q2) q3 +
        X.xi q3.1.1 * q3.2.2.2.1 + X.eta q3.1.1 * q3.2.2.2.2 = X.prolongTT q3.1 := by
  rw [totalDerivJ2T_congr_nhds (prolong_char_nhds hxi heta hphi).2, totalDerivJ2T_sub_j1_coord
      (differentiableAt_prolongT hxi heta hphi) (dAt2 hxi) (dAt2 heta)
      differentiableAt_snd.snd.snd.fst differentiableAt_snd.snd.snd.snd, totalDerivJ2T_u_xt,
    totalDerivJ2T_u_tt, ptt]; ring

/-- Explicit coordinate expansion of `φ^x`. -/
theorem prolongX_eq_coord_sum (hxi : DifferentiableAt ℝ X.xi q1.1)
    (heta : DifferentiableAt ℝ X.eta q1.1) (hphi : DifferentiableAt ℝ X.phi q1.1) :
    X.prolongX q1 = partialX X.phi q1.1 + q1.2.1 * (partialU X.phi q1.1 - partialX X.xi q1.1) -
      q1.2.2 * partialX X.eta q1.1 - q1.2.1 ^ 2 * partialU X.xi q1.1 -
      q1.2.1 * q1.2.2 * partialU X.eta q1.1 := by
  rw [px, totalDerivBaseX_eq_coord_sum hphi, totalDerivBaseX_eq_coord_sum hxi,
    totalDerivBaseX_eq_coord_sum heta]; ring

/-- Explicit coordinate expansion of `φ^t`. -/
theorem prolongT_eq_coord_sum (hxi : DifferentiableAt ℝ X.xi q1.1)
    (heta : DifferentiableAt ℝ X.eta q1.1) (hphi : DifferentiableAt ℝ X.phi q1.1) :
    X.prolongT q1 = partialT X.phi q1.1 - q1.2.1 * partialT X.xi q1.1 +
      q1.2.2 * (partialU X.phi q1.1 - partialT X.eta q1.1) -
      q1.2.1 * q1.2.2 * partialU X.xi q1.1 - q1.2.2 ^ 2 * partialU X.eta q1.1 := by
  rw [pt, totalDerivBaseT_eq_coord_sum hphi, totalDerivBaseT_eq_coord_sum hxi,
    totalDerivBaseT_eq_coord_sum heta]; ring

/-- Explicit `C²` coordinate polynomial expansion of `φ^{xx}`. -/
theorem prolongXX_eq_coord_sum (hxi : ContDiffAt ℝ 2 X.xi q2.1)
    (heta : ContDiffAt ℝ 2 X.eta q2.1) (hphi : ContDiffAt ℝ 2 X.phi q2.1) :
    X.prolongXX q2 = partialX (partialX X.phi) q2.1 +
      q2.2.1.1 * (2 * partialX (partialU X.phi) q2.1 - partialX (partialX X.xi) q2.1) -
      q2.2.1.2 * partialX (partialX X.eta) q2.1 +
      q2.2.1.1 ^ 2 * (partialU (partialU X.phi) q2.1 - 2 * partialX (partialU X.xi) q2.1) -
      2 * q2.2.1.1 * q2.2.1.2 * partialX (partialU X.eta) q2.1 -
      q2.2.1.1 ^ 3 * partialU (partialU X.xi) q2.1 -
      q2.2.1.1 ^ 2 * q2.2.1.2 * partialU (partialU X.eta) q2.1 +
      q2.2.2.1 * (partialU X.phi q2.1 - 2 * partialX X.xi q2.1 -
        3 * q2.2.1.1 * partialU X.xi q2.1 - q2.2.1.2 * partialU X.eta q2.1) -
      2 * q2.2.2.2.1 * (partialX X.eta q2.1 + q2.2.1.1 * partialU X.eta q2.1) := by
  rw [pxx, show totalDerivJ1X X.prolongX q2 = totalDerivJ1X (fun q1 ↦ totalDerivBaseX X.phi q1 -
      q1.2.1 * totalDerivBaseX X.xi q1 - q1.2.2 * totalDerivBaseX X.eta q1) q2 from rfl,
    totalDerivJ1X_lin3 (differentiableAt_totalDerivBaseX hphi)
      (differentiableAt_totalDerivBaseX hxi) (differentiableAt_totalDerivBaseX heta),
    totalDerivJ1X_totalDerivBaseX_eq_coord_sum hphi, totalDerivJ1X_totalDerivBaseX_eq_coord_sum hxi,
    totalDerivJ1X_totalDerivBaseX_eq_coord_sum heta, totalDerivBaseX_eq_coord_sum (dAt2 hxi),
    totalDerivBaseX_eq_coord_sum (dAt2 heta)]; simp only [j2ToJ1_fst, j2ToJ1_snd]; ring

/-- Explicit `C²` coordinate polynomial expansion of `φ^{xt}`. -/
theorem prolongXT_eq_coord_sum (hxi : ContDiffAt ℝ 2 X.xi q2.1)
    (heta : ContDiffAt ℝ 2 X.eta q2.1) (hphi : ContDiffAt ℝ 2 X.phi q2.1) :
    X.prolongXT q2 = partialX (partialT X.phi) q2.1 +
      q2.2.1.1 * (partialT (partialU X.phi) q2.1 - partialX (partialT X.xi) q2.1) +
      q2.2.1.2 * (partialX (partialU X.phi) q2.1 - partialX (partialT X.eta) q2.1) -
      q2.2.1.1 ^ 2 * partialT (partialU X.xi) q2.1 +
      q2.2.1.1 * q2.2.1.2 * (partialU (partialU X.phi) q2.1 -
        partialX (partialU X.xi) q2.1 - partialT (partialU X.eta) q2.1) -
      q2.2.1.2 ^ 2 * partialX (partialU X.eta) q2.1 -
      q2.2.1.1 ^ 2 * q2.2.1.2 * partialU (partialU X.xi) q2.1 -
      q2.2.1.1 * q2.2.1.2 ^ 2 * partialU (partialU X.eta) q2.1 -
      q2.2.2.1 * partialT X.xi q2.1 +
      q2.2.2.2.1 * (partialU X.phi q2.1 - partialX X.xi q2.1 - partialT X.eta q2.1) -
      q2.2.2.2.2 * partialX X.eta q2.1 -
      q2.2.2.1 * q2.2.1.2 * partialU X.xi q2.1 -
      (2 * q2.2.1.1 * partialU X.xi q2.1 + 2 * q2.2.1.2 * partialU X.eta q2.1) * q2.2.2.2.1 -
      q2.2.1.1 * q2.2.2.2.2 * partialU X.eta q2.1 := by
  rw [prolongXT_eq_totalDerivJ1X_prolongT hxi heta hphi,
    show totalDerivJ1X X.prolongT q2 = totalDerivJ1X (fun q1 ↦ totalDerivBaseT X.phi q1 -
      q1.2.1 * totalDerivBaseT X.xi q1 - q1.2.2 * totalDerivBaseT X.eta q1) q2 from rfl,
    totalDerivJ1X_lin3 (differentiableAt_totalDerivBaseT hphi)
      (differentiableAt_totalDerivBaseT hxi) (differentiableAt_totalDerivBaseT heta),
    totalDerivJ1X_totalDerivBaseT_eq_coord_sum hphi,
    totalDerivJ1X_totalDerivBaseT_eq_coord_sum hxi,
    totalDerivJ1X_totalDerivBaseT_eq_coord_sum heta,
    totalDerivBaseX_eq_coord_sum (dAt2 hxi), totalDerivBaseX_eq_coord_sum (dAt2 heta),
    totalDerivBaseT_eq_coord_sum (dAt2 hxi), totalDerivBaseT_eq_coord_sum (dAt2 heta)]
  simp only [j2ToJ1_fst, j2ToJ1_snd]; ring

/-- Explicit `C²` coordinate polynomial expansion of `φ^{tt}`. -/
theorem prolongTT_eq_coord_sum (hxi : ContDiffAt ℝ 2 X.xi q2.1)
    (heta : ContDiffAt ℝ 2 X.eta q2.1) (hphi : ContDiffAt ℝ 2 X.phi q2.1) :
    X.prolongTT q2 = partialT (partialT X.phi) q2.1 - q2.2.1.1 * partialT (partialT X.xi) q2.1 +
      q2.2.1.2 * (2 * partialT (partialU X.phi) q2.1 - partialT (partialT X.eta) q2.1) -
      2 * q2.2.1.1 * q2.2.1.2 * partialT (partialU X.xi) q2.1 +
      q2.2.1.2 ^ 2 * (partialU (partialU X.phi) q2.1 - 2 * partialT (partialU X.eta) q2.1) -
      q2.2.1.1 * q2.2.1.2 ^ 2 * partialU (partialU X.xi) q2.1 -
      q2.2.1.2 ^ 3 * partialU (partialU X.eta) q2.1 -
      2 * q2.2.2.2.1 * partialT X.xi q2.1 +
      q2.2.2.2.2 * (partialU X.phi q2.1 - 2 * partialT X.eta q2.1) -
      2 * q2.2.1.2 * q2.2.2.2.1 * partialU X.xi q2.1 -
      q2.2.1.1 * q2.2.2.2.2 * partialU X.xi q2.1 -
      3 * q2.2.1.2 * q2.2.2.2.2 * partialU X.eta q2.1 := by
  rw [ptt, show totalDerivJ1T X.prolongT q2 = totalDerivJ1T (fun q1 ↦ totalDerivBaseT X.phi q1 -
      q1.2.1 * totalDerivBaseT X.xi q1 - q1.2.2 * totalDerivBaseT X.eta q1) q2 from rfl,
    totalDerivJ1T_lin3 (differentiableAt_totalDerivBaseT hphi)
      (differentiableAt_totalDerivBaseT hxi) (differentiableAt_totalDerivBaseT heta),
    totalDerivJ1T_totalDerivBaseT_eq_coord_sum hphi,
    totalDerivJ1T_totalDerivBaseT_eq_coord_sum hxi,
    totalDerivJ1T_totalDerivBaseT_eq_coord_sum heta,
    totalDerivBaseT_eq_coord_sum (dAt2 hxi), totalDerivBaseT_eq_coord_sum (dAt2 heta)]
  simp only [j2ToJ1_fst, j2ToJ1_snd]; ring
end ProlongTheorems

/-! ### 4. Second prolongation action and on-shell PDE symmetry -/

/-- Directional action of the second prolongation `X^{(2)}` on a 2-jet differential function `Δ`. -/
noncomputable def prolong2Action (X : PointVectorField2D) (Δ : Jet2Pt2D → ℝ) (q2 : Jet2Pt2D) : ℝ :=
  fderiv ℝ Δ q2 ((X.xi q2.1, X.eta q2.1, X.phi q2.1),
    (X.prolongX (j2ToJ1 q2), X.prolongT (j2ToJ1 q2)),
    (X.prolongXX q2, X.prolongXT q2, X.prolongTT q2))

section Action2
variable (c : ℝ) (X Y : PointVectorField2D) (Δ Δ₁ Δ₂ : Jet2Pt2D → ℝ) (q2 : Jet2Pt2D)

lemma prolong2Action_def :
    X.prolong2Action Δ q2 = fderiv ℝ Δ q2 ((X.xi q2.1, X.eta q2.1, X.phi q2.1),
      (X.prolongX (j2ToJ1 q2), X.prolongT (j2ToJ1 q2)),
      (X.prolongXX q2, X.prolongXT q2, X.prolongTT q2)) := by rfl

private lemma p2a : X.prolong2Action Δ q2 = fderiv ℝ Δ q2 ((X.xi q2.1, X.eta q2.1, X.phi q2.1),
    (X.prolongX (j2ToJ1 q2), X.prolongT (j2ToJ1 q2)),
    (X.prolongXX q2, X.prolongXT q2, X.prolongTT q2)) := rfl

@[simp] lemma prolong2Action_zero_left : (0 : PointVectorField2D).prolong2Action Δ q2 = 0 := by
  have h0 : (((0 : ℝ), (0 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ), (0 : ℝ))) =
      (0 : Jet2Pt2D) := rfl; simp [p2a, h0]

@[simp] lemma prolong2Action_smul_left :
    (c • X).prolong2Action Δ q2 = c * X.prolong2Action Δ q2 := by
  simp only [p2a, smul_xi, smul_eta, smul_phi, prolongX_smul, prolongT_smul,
    prolongXX_smul, prolongXT_smul, prolongTT_smul, ← smul_eq_mul, ← Prod.smul_mk, map_smul]

@[simp] lemma prolong2Action_transX :
    transX.prolong2Action Δ q2 = fderiv ℝ Δ q2 ((1, 0, 0), (0, 0), (0, 0, 0)) := by simp [p2a]

@[simp] lemma prolong2Action_transT :
    transT.prolong2Action Δ q2 = fderiv ℝ Δ q2 ((0, 1, 0), (0, 0), (0, 0, 0)) := by simp [p2a]

@[simp] lemma prolong2Action_transU :
    transU.prolong2Action Δ q2 = fderiv ℝ Δ q2 ((0, 0, 1), (0, 0), (0, 0, 0)) := by simp [p2a]

@[simp] lemma prolong2Action_scaleX : scaleX.prolong2Action Δ q2 =
    fderiv ℝ Δ q2 ((q2.1.1, 0, 0), (-q2.2.1.1, 0), (-2 * q2.2.2.1, -q2.2.2.2.1, 0)) := by simp [p2a]

@[simp] lemma prolong2Action_scaleT : scaleT.prolong2Action Δ q2 =
    fderiv ℝ Δ q2 ((0, q2.1.2.1, 0), (0, -q2.2.1.2), (0, -q2.2.2.2.1, -2 * q2.2.2.2.2)) := by
  simp [p2a]

@[simp] lemma prolong2Action_scaleU : scaleU.prolong2Action Δ q2 = fderiv ℝ Δ q2
    ((0, 0, q2.1.2.2), (q2.2.1.1, q2.2.1.2), (q2.2.2.1, q2.2.2.2.1, q2.2.2.2.2)) := by simp [p2a]

lemma prolong2Action_congr_nhds {X : PointVectorField2D} {Δ₁ Δ₂ : Jet2Pt2D → ℝ}
    {q2 : Jet2Pt2D} (h : Δ₁ =ᶠ[𝓝 q2] Δ₂) :
    X.prolong2Action Δ₁ q2 = X.prolong2Action Δ₂ q2 := by simp only [p2a, h.fderiv_eq]

lemma prolong2Action_add_left {X Y : PointVectorField2D} {Δ : Jet2Pt2D → ℝ} {q2 : Jet2Pt2D}
    (hXxi : ContDiffAt ℝ 2 X.xi q2.1) (hYxi : ContDiffAt ℝ 2 Y.xi q2.1)
    (hXeta : ContDiffAt ℝ 2 X.eta q2.1) (hYeta : ContDiffAt ℝ 2 Y.eta q2.1)
    (hXphi : ContDiffAt ℝ 2 X.phi q2.1) (hYphi : ContDiffAt ℝ 2 Y.phi q2.1) :
    (X + Y).prolong2Action Δ q2 = X.prolong2Action Δ q2 + Y.prolong2Action Δ q2 := by
  rw [p2a, p2a, p2a, add_xi, add_eta, add_phi,
    prolongX_add (dAt2 hXxi) (dAt2 hYxi) (dAt2 hXeta) (dAt2 hYeta) (dAt2 hXphi) (dAt2 hYphi),
    prolongT_add (dAt2 hXxi) (dAt2 hYxi) (dAt2 hXeta) (dAt2 hYeta) (dAt2 hXphi) (dAt2 hYphi),
    prolongXX_add hXxi hYxi hXeta hYeta hXphi hYphi,
    prolongXT_add hXxi hYxi hXeta hYeta hXphi hYphi,
    prolongTT_add hXxi hYxi hXeta hYeta hXphi hYphi]; simp only [← Prod.mk_add_mk, map_add]
end Action2
end PointVectorField2D

/-- `X` is an infinitesimal symmetry of the second-order PDE `Δ(q_2) = 0` over `U ⊆ ℝ × ℝ × ℝ`
if `X^{(2)}(Δ) = 0` on the solution locus `{q_2 | q_2.1 ∈ U ∧ Δ q_2 = 0}`. -/
def IsSecondOrderPdeSymmetryOn (U : Set (ℝ × ℝ × ℝ)) (X : PointVectorField2D)
    (Δ : Jet2Pt2D → ℝ) : Prop := ∀ q2 : Jet2Pt2D, q2.1 ∈ U → Δ q2 = 0 → X.prolong2Action Δ q2 = 0

lemma isSecondOrderPdeSymmetryOn_def (U : Set (ℝ × ℝ × ℝ)) (X : PointVectorField2D)
    (Δ : Jet2Pt2D → ℝ) : IsSecondOrderPdeSymmetryOn U X Δ =
      (∀ q2 : Jet2Pt2D, q2.1 ∈ U → Δ q2 = 0 → X.prolong2Action Δ q2 = 0) := by rfl

@[simp, grind =] lemma isSecondOrderPdeSymmetryOn_iff (U : Set (ℝ × ℝ × ℝ))
    (X : PointVectorField2D) (Δ : Jet2Pt2D → ℝ) : IsSecondOrderPdeSymmetryOn U X Δ ↔
      ∀ q2 : Jet2Pt2D, q2.1 ∈ U → Δ q2 = 0 → X.prolong2Action Δ q2 = 0 := Iff.rfl

namespace IsSecondOrderPdeSymmetryOn
variable {U : Set (ℝ × ℝ × ℝ)} {X Y : PointVectorField2D} {Δ Δ₁ Δ₂ : Jet2Pt2D → ℝ}

lemma zero (U : Set (ℝ × ℝ × ℝ)) (Δ : Jet2Pt2D → ℝ) :
    IsSecondOrderPdeSymmetryOn U 0 Δ := fun _ _ _ ↦ by simp

lemma smul (hX : IsSecondOrderPdeSymmetryOn U X Δ) (c : ℝ) :
    IsSecondOrderPdeSymmetryOn U (c • X) Δ := fun q2 hU hΔ ↦ by simp [hX q2 hU hΔ]

lemma add (hX : IsSecondOrderPdeSymmetryOn U X Δ) (hY : IsSecondOrderPdeSymmetryOn U Y Δ)
    (hXxi : ∀ p ∈ U, ContDiffAt ℝ 2 X.xi p) (hYxi : ∀ p ∈ U, ContDiffAt ℝ 2 Y.xi p)
    (hXeta : ∀ p ∈ U, ContDiffAt ℝ 2 X.eta p) (hYeta : ∀ p ∈ U, ContDiffAt ℝ 2 Y.eta p)
    (hXphi : ∀ p ∈ U, ContDiffAt ℝ 2 X.phi p) (hYphi : ∀ p ∈ U, ContDiffAt ℝ 2 Y.phi p) :
    IsSecondOrderPdeSymmetryOn U (X + Y) Δ := fun q2 hU hΔ ↦ by
  rw [PointVectorField2D.prolong2Action_add_left (hXxi _ hU) (hYxi _ hU)
    (hXeta _ hU) (hYeta _ hU) (hXphi _ hU) (hYphi _ hU), hX q2 hU hΔ, hY q2 hU hΔ, add_zero]

lemma congr_open (hU : IsOpen U) (hX : IsSecondOrderPdeSymmetryOn U X Δ₁)
    (heq : ∀ q2 : Jet2Pt2D, q2.1 ∈ U → Δ₁ q2 = Δ₂ q2) :
    IsSecondOrderPdeSymmetryOn U X Δ₂ := fun q2 hq2 hΔ2 ↦ by
  rw [← PointVectorField2D.prolong2Action_congr_nhds
    (Filter.eventually_of_mem ((hU.preimage continuous_fst).mem_nhds hq2) fun r hr ↦ heq r hr)]
  exact hX q2 hq2 ((heq q2 hq2).trans hΔ2)
end IsSecondOrderPdeSymmetryOn

/-! ### 5. Concrete witnesses on the 1D heat equation -/

section HeatWitnesses
private lemma prolong2Action_heat (X : PointVectorField2D) (q2 : Jet2Pt2D) :
    X.prolong2Action (fun q : Jet2Pt2D ↦ q.2.1.2 - q.2.2.1) q2 =
      X.prolongT (j2ToJ1 q2) - X.prolongXX q2 := by
  have hd := (hasFDerivAt_snd (𝕜 := ℝ) (p := q2)).fst.snd.fun_sub
    (hasFDerivAt_snd (𝕜 := ℝ) (p := q2)).snd.fst
  rw [PointVectorField2D.prolong2Action_def, hd.fderiv]; simp

/-- `∂_x` is a symmetry of the 1D heat equation `u_t - u_{xx} = 0`. -/
theorem isSecondOrderPdeSymmetryOn_heat_transX :
    IsSecondOrderPdeSymmetryOn Set.univ PointVectorField2D.transX
      (fun q : Jet2Pt2D ↦ q.2.1.2 - q.2.2.1) := fun q2 _ _ ↦ by rw [prolong2Action_heat]; simp

/-- `∂_t` is a symmetry of the 1D heat equation `u_t - u_{xx} = 0`. -/
theorem isSecondOrderPdeSymmetryOn_heat_transT :
    IsSecondOrderPdeSymmetryOn Set.univ PointVectorField2D.transT
      (fun q : Jet2Pt2D ↦ q.2.1.2 - q.2.2.1) := fun q2 _ _ ↦ by rw [prolong2Action_heat]; simp

/-- `u ∂_u` is a symmetry of the 1D heat equation `u_t - u_{xx} = 0`. -/
theorem isSecondOrderPdeSymmetryOn_heat_scaleU :
    IsSecondOrderPdeSymmetryOn Set.univ PointVectorField2D.scaleU
      (fun q : Jet2Pt2D ↦ q.2.1.2 - q.2.2.1) := fun q2 _ hq ↦ by
  rw [prolong2Action_heat]; simpa using hq

/-- Scaling `x ∂_x + 2 t ∂_t` is a symmetry of the 1D heat equation `u_t - u_{xx} = 0`. -/
theorem isSecondOrderPdeSymmetryOn_heat_scaling : IsSecondOrderPdeSymmetryOn Set.univ
    (PointVectorField2D.scaleX + (2 : ℝ) • PointVectorField2D.scaleT)
    (fun q : Jet2Pt2D ↦ q.2.1.2 - q.2.2.1) := fun q2 _ hq ↦ by
  rw [PointVectorField2D.prolong2Action_add_left
      ((funext PointVectorField2D.scaleX_xi).symm ▸ contDiffAt_fst)
      ((funext fun _ ↦ by simp : ((2 : ℝ) • PointVectorField2D.scaleT).xi =
        fun _ ↦ 0).symm ▸ contDiffAt_const)
      ((funext PointVectorField2D.scaleX_eta).symm ▸ contDiffAt_const)
      ((funext fun _ ↦ by simp : ((2 : ℝ) • PointVectorField2D.scaleT).eta =
        fun q ↦ 2 * q.2.1).symm ▸ contDiffAt_const.mul contDiffAt_snd.fst)
      ((funext PointVectorField2D.scaleX_phi).symm ▸ contDiffAt_const)
      ((funext fun _ ↦ by simp : ((2 : ℝ) • PointVectorField2D.scaleT).phi =
        fun _ ↦ 0).symm ▸ contDiffAt_const),
    PointVectorField2D.prolong2Action_smul_left, prolong2Action_heat, prolong2Action_heat]
  simp; linear_combination -2 * hq

/-- Negative witness: `u² ∂_u` is not a symmetry of the 1D heat equation `u_t - u_{xx} = 0`. -/
theorem not_isSecondOrderPdeSymmetryOn_heat_sqU : ¬ IsSecondOrderPdeSymmetryOn Set.univ
    ⟨0, 0, fun p ↦ p.2.2 ^ 2⟩ (fun q : Jet2Pt2D ↦ q.2.1.2 - q.2.2.1) := by
  intro h; let X : PointVectorField2D := ⟨0, 0, fun p ↦ p.2.2 ^ 2⟩
  let q2 : Jet2Pt2D := ((0, 0, 0), (1, 0), (0, 0, 0))
  have h0 := h q2 (Set.mem_univ _) (by norm_num [q2])
  have hphi : ContDiffAt ℝ 2 X.phi q2.1 := contDiffAt_snd.snd.pow 2
  rw [prolong2Action_heat, PointVectorField2D.prolongT_eq_coord_sum (differentiableAt_const _)
      (differentiableAt_const _) (hphi.differentiableAt (by norm_num)),
    PointVectorField2D.prolongXX_eq_coord_sum contDiffAt_const contDiffAt_const hphi] at h0
  have h1 : ∀ p : ℝ × ℝ × ℝ, partialU X.phi p = 2 * p.2.2 := fun p ↦ by
    have hd : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (1 * p.2.2 + p.2.2 * 1) p.2.2 := by
      simp only [sq]; exact (hasDerivAt_id p.2.2).mul (hasDerivAt_id p.2.2)
    rw [partialU_def]; change deriv (fun τ ↦ τ ^ 2) p.2.2 = 2 * p.2.2; rw [hd.deriv]; ring
  rw [partialU_congr_nhds (Filter.Eventually.of_forall h1)] at h0
  simp [X, q2, partialT_def, partialX_def, partialU_def] at h0

end HeatWitnesses

end EvolutionSymmetry
