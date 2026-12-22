module

public import PaperLib.Analysis.PDE.EvolutionSymmetry.Prolongation
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Higher-Order Jet Prolongations, Fifth-Order PDE Symmetries, and Adjoint Action

Higher-order jet prolongation and Lie algebra adjoint infrastructure extending
`PaperLib.Analysis.PDE.EvolutionSymmetry.Prolongation` for `(1+1)`-dimensional scalar PDEs
over `ℝ × ℝ × ℝ` with coordinates `(x, t, u)`:

* Fourth- and fifth-order jet spaces `Jet4Pt2D` and `Jet5Pt2D`, projections `j3ToJ2`, `j4ToJ3`,
  `j5ToJ4`, `j5ToJ1`, mixed iterated partials `partialXT`, jet extensions `jet3Ext2D`,
  `jet4Ext2D`, `jet5Ext2D`, and total derivatives `totalDerivJ3X`, `totalDerivJ3T`,
  `totalDerivJ4X`, `totalDerivJ4T`.
* Arbitrary-order iterated spatial and mixed prolongations `prolongSpatialIter` and
  `prolongMixedEvolution` along sections `u : ℝ × ℝ → ℝ`, with recursive total-derivative and
  linearity laws.
* Explicit third- through fifth-order jet prolongations (`prolongXXX`, `prolongXXT`, `prolongXTT`,
  `prolongTTT`, `prolongXXXX`, `prolongXXXXX`), fifth-order action `prolong5EvolutionAction`, and
  `IsFifthOrderEvolutionSymmetryOn` with closure theorems.
* Adjoint operator `PointVectorField2D.ad`, exponential adjoint action
  `PointVectorField2D.adjointAction`, and concrete examples.

## References

* P. J. Olver, *Applications of Lie Groups to Differential Equations*, 2nd ed.,
  Graduate Texts in Mathematics 107, Springer, 1993 (Chapters 2–3).
* Sradharam Swain, Bikash Sahoo, Manjit Singh, *Group invariant solutions and Conservation laws
  of the nonlinear Gardner-Kawahara equation*, arXiv:2104.01427 (2021) (source licensed under CC
  BY 4.0).
-/

public section

open Filter Topology
open scoped ContDiff

namespace EvolutionSymmetry

/-! ### 1. Fourth- and fifth-order jet spaces, projections, and jet extensions -/

/-- Fourth-order jet point `(q_3, (u_{xxxx}, u_{xxxt}, u_{xxtt}, u_{xttt}, u_{tttt}))`. -/
abbrev Jet4Pt2D := Jet3Pt2D × (ℝ × ℝ × ℝ × ℝ × ℝ)

/-- Fifth-order jet point `(q_4, (u_{xxxxx}, u_{xxxxt}, u_{xxxtt}, u_{xxttt}, u_{xtttt},
u_{ttttt}))`. -/
abbrev Jet5Pt2D := Jet4Pt2D × (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)

/-- Canonical projection from third-order jet points to second-order jet points. -/
def j3ToJ2 (q : Jet3Pt2D) : Jet2Pt2D := q.1

/-- Canonical projection from fourth-order jet points to third-order jet points. -/
def j4ToJ3 (q : Jet4Pt2D) : Jet3Pt2D := q.1

/-- Canonical projection from fifth-order jet points to fourth-order jet points. -/
def j5ToJ4 (q : Jet5Pt2D) : Jet4Pt2D := q.1

/-- Canonical projection from fifth-order jet points to first-order jet points. -/
def j5ToJ1 (q : Jet5Pt2D) : Jet1Pt2D := j2ToJ1 q.1.1.1

section JetProj
lemma j3ToJ2_def (q : Jet3Pt2D) : j3ToJ2 q = q.1 := by rfl

lemma j4ToJ3_def (q : Jet4Pt2D) : j4ToJ3 q = q.1 := by rfl

lemma j5ToJ4_def (q : Jet5Pt2D) : j5ToJ4 q = q.1 := by rfl

lemma j5ToJ1_def (q : Jet5Pt2D) : j5ToJ1 q = j2ToJ1 q.1.1.1 := by rfl

@[simp] lemma j3ToJ2_mk (q2 : Jet2Pt2D) (d3 : ℝ × ℝ × ℝ × ℝ) : j3ToJ2 (q2, d3) = q2 := by rfl

@[simp] lemma j4ToJ3_mk (q3 : Jet3Pt2D) (d4 : ℝ × ℝ × ℝ × ℝ × ℝ) : j4ToJ3 (q3, d4) = q3 := by rfl

@[simp] lemma j5ToJ4_mk (q4 : Jet4Pt2D) (d5 : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :
    j5ToJ4 (q4, d5) = q4 := by rfl

@[simp] lemma j5ToJ1_mk (q4 : Jet4Pt2D) (d5 : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :
    j5ToJ1 (q4, d5) = j2ToJ1 q4.1.1 := by rfl

@[simp] lemma j5ToJ1_fst (q : Jet5Pt2D) : (j5ToJ1 q).1 = q.1.1.1.1 := j2ToJ1_fst q.1.1.1

@[simp] lemma j5ToJ1_snd (q : Jet5Pt2D) : (j5ToJ1 q).2 = q.1.1.1.2.1 := j2ToJ1_snd q.1.1.1

/-- Extensionality for fourth-order jet points. -/
lemma jet4Pt2D_ext {p q : Jet4Pt2D} (h1 : j4ToJ3 p = j4ToJ3 q) (h2 : p.2 = q.2) : p = q :=
  Prod.ext h1 h2

/-- Extensionality for fifth-order jet points. -/
lemma jet5Pt2D_ext {p q : Jet5Pt2D} (h1 : j5ToJ4 p = j5ToJ4 q) (h2 : p.2 = q.2) : p = q :=
  Prod.ext h1 h2
end JetProj

/-- Mixed iterated partial derivative `∂_x^i ∂_t^j u(x, t)` of `u : ℝ × ℝ → ℝ` at `(x, t)`. -/
noncomputable def partialXT (i j : ℕ) (u : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  iteratedDeriv i (fun y ↦ iteratedDeriv j (fun s ↦ u (y, s)) t) x

section PartialXTBasic
variable (i j : ℕ) (c : ℝ) (u : ℝ × ℝ → ℝ) (x t : ℝ)
lemma partialXT_def :
    partialXT i j u x t = iteratedDeriv i (fun y ↦ iteratedDeriv j (fun s ↦ u (y, s)) t) x := by
  rfl

@[simp] lemma partialXT_zero_zero : partialXT 0 0 u x t = u (x, t) := by simp [partialXT_def]

@[simp] lemma partialXT_one_zero : partialXT 1 0 u x t = deriv (fun y ↦ u (y, t)) x := by
  simp [partialXT_def]

@[simp] lemma partialXT_zero_one : partialXT 0 1 u x t = deriv (fun s ↦ u (x, s)) t := by
  simp [partialXT_def]

lemma partialXT_succ_left :
    partialXT (i + 1) j u x t = deriv (fun y ↦ partialXT i j u y t) x := by
  rw [partialXT_def, iteratedDeriv_succ]; rfl

@[simp] lemma partialXT_zero_fun : partialXT i j (fun _ ↦ 0) x t = 0 := by simp [partialXT_def]

@[simp] lemma partialXT_smul :
    partialXT i j (fun q ↦ c * u q) x t = c * partialXT i j u x t := by
  simp [partialXT_def, iteratedDeriv_const_mul_field]
end PartialXTBasic

/-- Third-order jet prolongation of `u : ℝ × ℝ → ℝ` at `(x, t)`. -/
noncomputable def jet3Ext2D (u : ℝ × ℝ → ℝ) (x t : ℝ) : Jet3Pt2D :=
  (jet2Ext2D u x t,
    (partialXT 3 0 u x t, partialXT 2 1 u x t, partialXT 1 2 u x t, partialXT 0 3 u x t))

/-- Fourth-order jet prolongation of `u : ℝ × ℝ → ℝ` at `(x, t)`. -/
noncomputable def jet4Ext2D (u : ℝ × ℝ → ℝ) (x t : ℝ) : Jet4Pt2D :=
  (jet3Ext2D u x t, (partialXT 4 0 u x t, partialXT 3 1 u x t, partialXT 2 2 u x t,
    partialXT 1 3 u x t, partialXT 0 4 u x t))

/-- Fifth-order jet prolongation of `u : ℝ × ℝ → ℝ` at `(x, t)`. -/
noncomputable def jet5Ext2D (u : ℝ × ℝ → ℝ) (x t : ℝ) : Jet5Pt2D :=
  (jet4Ext2D u x t, (partialXT 5 0 u x t, partialXT 4 1 u x t, partialXT 3 2 u x t,
    partialXT 2 3 u x t, partialXT 1 4 u x t, partialXT 0 5 u x t))

section JetExtHigher
variable (u : ℝ × ℝ → ℝ) (x t : ℝ)
lemma jet3Ext2D_def : jet3Ext2D u x t = (jet2Ext2D u x t, (partialXT 3 0 u x t,
    partialXT 2 1 u x t, partialXT 1 2 u x t, partialXT 0 3 u x t)) := by rfl

lemma jet4Ext2D_def : jet4Ext2D u x t = (jet3Ext2D u x t, (partialXT 4 0 u x t,
    partialXT 3 1 u x t, partialXT 2 2 u x t, partialXT 1 3 u x t, partialXT 0 4 u x t)) := by rfl

lemma jet5Ext2D_def : jet5Ext2D u x t = (jet4Ext2D u x t, (partialXT 5 0 u x t,
    partialXT 4 1 u x t, partialXT 3 2 u x t, partialXT 2 3 u x t, partialXT 1 4 u x t,
    partialXT 0 5 u x t)) := by rfl

@[simp] lemma j3ToJ2_jet3Ext2D : j3ToJ2 (jet3Ext2D u x t) = jet2Ext2D u x t := by rfl

@[simp] lemma j4ToJ3_jet4Ext2D : j4ToJ3 (jet4Ext2D u x t) = jet3Ext2D u x t := by rfl

@[simp] lemma j5ToJ4_jet5Ext2D : j5ToJ4 (jet5Ext2D u x t) = jet4Ext2D u x t := by rfl

@[simp] lemma j5ToJ1_jet5Ext2D : j5ToJ1 (jet5Ext2D u x t) = jet1Ext2D u x t :=
  j2ToJ1_jet2Ext2D u x t
end JetExtHigher

/-! ### 2. Higher-order total derivative operators -/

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

private lemma fderiv_comp_fst_uncond {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (f : E₁ → ℝ) (a : E₁)
    (b : E₂) (v : E₁ × E₂) : fderiv ℝ (fun p : E₁ × E₂ ↦ f p.1) (a, b) v = fderiv ℝ f a v.1 := by
  by_cases hf : DifferentiableAt ℝ f a
  · have h := (hf.hasFDerivAt.comp (a, b) (hasFDerivAt_fst (𝕜 := ℝ))).fderiv
    change fderiv ℝ (fun p : E₁ × E₂ ↦ f p.1) (a, b) =
      (fderiv ℝ f a).comp (ContinuousLinearMap.fst ℝ E₁ E₂) at h; rw [h]; rfl
  · have h : ¬ DifferentiableAt ℝ (fun p : E₁ × E₂ ↦ f p.1) (a, b) := fun hd ↦
      hf ((funext fun _ ↦ rfl : f = (fun p : E₁ × E₂ ↦ f p.1) ∘ fun e ↦ (e, b)) ▸
        hd.comp a (hasFDerivAt_prodMk_left (𝕜 := ℝ) a b).differentiableAt)
    rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt h]; simp

private lemma contDiffAt_fderiv_comp_apply {E E' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {n : ℕ∞ω}
    {H : E → ℝ} {proj v : E' → E} {q : E'} (hH : ContDiffAt ℝ (n + 1) H (proj q))
    (hproj : ContDiff ℝ ⊤ proj) (hv : ContDiff ℝ ⊤ v) :
    ContDiffAt ℝ n (fun x ↦ fderiv ℝ H (proj x) (v x)) q :=
  ((hH.fderiv_right le_rfl).comp q (hproj.contDiffAt.of_le le_top)).clm_apply
    (hv.contDiffAt.of_le le_top)

private lemma ev_cd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {f : E → ℝ} {p : E} (hf : ContDiffAt ℝ (k : ℕ) f p) :
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ (k : ℕ) f q := hf.eventually (by simp)

private def tdJ3XVec (q4 : Jet4Pt2D) : Jet3Pt2D :=
  (((1, 0, q4.1.1.2.1.1), (q4.1.1.2.2.1, q4.1.1.2.2.2.1), (q4.1.2.1, q4.1.2.2.1, q4.1.2.2.2.1)),
    (q4.2.1, q4.2.2.1, q4.2.2.2.1, q4.2.2.2.2.1))

private def tdJ3TVec (q4 : Jet4Pt2D) : Jet3Pt2D :=
  (((0, 1, q4.1.1.2.1.2), (q4.1.1.2.2.2.1, q4.1.1.2.2.2.2), (q4.1.2.2.1, q4.1.2.2.2.1,
    q4.1.2.2.2.2)),
    (q4.2.2.1, q4.2.2.2.1, q4.2.2.2.2.1, q4.2.2.2.2.2))

private def tdJ4XVec (q5 : Jet5Pt2D) : Jet4Pt2D :=
  (tdJ3XVec q5.1, (q5.2.1, q5.2.2.1, q5.2.2.2.1, q5.2.2.2.2.1, q5.2.2.2.2.2.1))

private def tdJ4TVec (q5 : Jet5Pt2D) : Jet4Pt2D :=
  (tdJ3TVec q5.1, (q5.2.2.1, q5.2.2.2.1, q5.2.2.2.2.1, q5.2.2.2.2.2.1, q5.2.2.2.2.2.2))
end Helpers

/-- Spatial total derivative `D_x H` on 3-jet functions `H : Jet3Pt2D → ℝ` at `q4 : Jet4Pt2D`. -/
noncomputable def totalDerivJ3X (H : Jet3Pt2D → ℝ) (q4 : Jet4Pt2D) : ℝ :=
  fderiv ℝ H q4.1 (tdJ3XVec q4)

/-- Temporal total derivative `D_t H` on 3-jet functions `H : Jet3Pt2D → ℝ` at `q4 : Jet4Pt2D`. -/
noncomputable def totalDerivJ3T (H : Jet3Pt2D → ℝ) (q4 : Jet4Pt2D) : ℝ :=
  fderiv ℝ H q4.1 (tdJ3TVec q4)

/-- Spatial total derivative `D_x K` on 4-jet functions `K : Jet4Pt2D → ℝ` at `q5 : Jet5Pt2D`. -/
noncomputable def totalDerivJ4X (K : Jet4Pt2D → ℝ) (q5 : Jet5Pt2D) : ℝ :=
  fderiv ℝ K q5.1 (tdJ4XVec q5)

/-- Temporal total derivative `D_t K` on 4-jet functions `K : Jet4Pt2D → ℝ` at `q5 : Jet5Pt2D`. -/
noncomputable def totalDerivJ4T (K : Jet4Pt2D → ℝ) (q5 : Jet5Pt2D) : ℝ :=
  fderiv ℝ K q5.1 (tdJ4TVec q5)

section TotalDerivJ3J4
variable (c : ℝ) (H₁ H₂ : Jet3Pt2D → ℝ) (K₁ K₂ : Jet4Pt2D → ℝ) (q4 : Jet4Pt2D) (q5 : Jet5Pt2D)

lemma totalDerivJ3X_def : totalDerivJ3X H₁ q4 = fderiv ℝ H₁ q4.1
    (((1, 0, q4.1.1.2.1.1), (q4.1.1.2.2.1, q4.1.1.2.2.2.1),
      (q4.1.2.1, q4.1.2.2.1, q4.1.2.2.2.1)),
      (q4.2.1, q4.2.2.1, q4.2.2.2.1, q4.2.2.2.2.1)) := by rfl

lemma totalDerivJ3T_def : totalDerivJ3T H₁ q4 = fderiv ℝ H₁ q4.1
    (((0, 1, q4.1.1.2.1.2), (q4.1.1.2.2.2.1, q4.1.1.2.2.2.2),
      (q4.1.2.2.1, q4.1.2.2.2.1, q4.1.2.2.2.2)),
      (q4.2.2.1, q4.2.2.2.1, q4.2.2.2.2.1, q4.2.2.2.2.2)) := by rfl

lemma totalDerivJ4X_def : totalDerivJ4X K₁ q5 = fderiv ℝ K₁ q5.1
    ((((1, 0, q5.1.1.1.2.1.1), (q5.1.1.1.2.2.1, q5.1.1.1.2.2.2.1),
        (q5.1.1.2.1, q5.1.1.2.2.1, q5.1.1.2.2.2.1)),
      (q5.1.2.1, q5.1.2.2.1, q5.1.2.2.2.1, q5.1.2.2.2.2.1)),
      (q5.2.1, q5.2.2.1, q5.2.2.2.1, q5.2.2.2.2.1, q5.2.2.2.2.2.1)) := by rfl

lemma totalDerivJ4T_def : totalDerivJ4T K₁ q5 = fderiv ℝ K₁ q5.1
    ((((0, 1, q5.1.1.1.2.1.2), (q5.1.1.1.2.2.2.1, q5.1.1.1.2.2.2.2),
        (q5.1.1.2.2.1, q5.1.1.2.2.2.1, q5.1.1.2.2.2.2)),
      (q5.1.2.2.1, q5.1.2.2.2.1, q5.1.2.2.2.2.1, q5.1.2.2.2.2.2)),
      (q5.2.2.1, q5.2.2.2.1, q5.2.2.2.2.1, q5.2.2.2.2.2.1, q5.2.2.2.2.2.2)) := by rfl

@[simp] lemma totalDerivJ3X_zero : totalDerivJ3X (0 : Jet3Pt2D → ℝ) q4 = 0 := by
  simp [totalDerivJ3X]

@[simp] lemma totalDerivJ3X_const : totalDerivJ3X (fun _ ↦ c) q4 = 0 := by simp [totalDerivJ3X]

@[simp] lemma totalDerivJ3X_neg : totalDerivJ3X (fun q ↦ -H₁ q) q4 = -totalDerivJ3X H₁ q4 := by
  rw [totalDerivJ3X, fderiv_fun_neg]; rfl

@[simp] lemma totalDerivJ3X_smul :
    totalDerivJ3X (fun q ↦ c * H₁ q) q4 = c * totalDerivJ3X H₁ q4 := by
  simp [totalDerivJ3X, fderiv_const_mul_uncond]

@[simp] lemma totalDerivJ3X_u_xxx : totalDerivJ3X (fun q : Jet3Pt2D ↦ q.2.1) q4 = q4.2.1 := by
  have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := q4.1)).fst; simp [totalDerivJ3X, tdJ3XVec, h.fderiv]

@[simp] lemma totalDerivJ3X_comp_j2 (G : Jet2Pt2D → ℝ) :
    totalDerivJ3X (fun q : Jet3Pt2D ↦ G (j3ToJ2 q)) q4 = totalDerivJ2X G q4.1 := by
  rw [totalDerivJ2X_def]; exact fderiv_comp_fst_uncond G q4.1.1 q4.1.2 (tdJ3XVec q4)

@[simp] lemma totalDerivJ3T_zero : totalDerivJ3T (0 : Jet3Pt2D → ℝ) q4 = 0 := by
  simp [totalDerivJ3T]

@[simp] lemma totalDerivJ3T_const : totalDerivJ3T (fun _ ↦ c) q4 = 0 := by simp [totalDerivJ3T]

@[simp] lemma totalDerivJ3T_neg : totalDerivJ3T (fun q ↦ -H₁ q) q4 = -totalDerivJ3T H₁ q4 := by
  rw [totalDerivJ3T, fderiv_fun_neg]; rfl

@[simp] lemma totalDerivJ3T_smul :
    totalDerivJ3T (fun q ↦ c * H₁ q) q4 = c * totalDerivJ3T H₁ q4 := by
  simp [totalDerivJ3T, fderiv_const_mul_uncond]

@[simp] lemma totalDerivJ3T_comp_j2 (G : Jet2Pt2D → ℝ) :
    totalDerivJ3T (fun q : Jet3Pt2D ↦ G (j3ToJ2 q)) q4 = totalDerivJ2T G q4.1 := by
  rw [totalDerivJ2T_def]; exact fderiv_comp_fst_uncond G q4.1.1 q4.1.2 (tdJ3TVec q4)

@[simp] lemma totalDerivJ4X_zero : totalDerivJ4X (0 : Jet4Pt2D → ℝ) q5 = 0 := by
  simp [totalDerivJ4X]

@[simp] lemma totalDerivJ4X_const : totalDerivJ4X (fun _ ↦ c) q5 = 0 := by simp [totalDerivJ4X]

@[simp] lemma totalDerivJ4X_neg : totalDerivJ4X (fun q ↦ -K₁ q) q5 = -totalDerivJ4X K₁ q5 := by
  rw [totalDerivJ4X, fderiv_fun_neg]; rfl

@[simp] lemma totalDerivJ4X_smul :
    totalDerivJ4X (fun q ↦ c * K₁ q) q5 = c * totalDerivJ4X K₁ q5 := by
  simp [totalDerivJ4X, fderiv_const_mul_uncond]

@[simp] lemma totalDerivJ4X_u_xxxx : totalDerivJ4X (fun q : Jet4Pt2D ↦ q.2.1) q5 = q5.2.1 := by
  have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := q5.1)).fst; simp [totalDerivJ4X, tdJ4XVec, h.fderiv]

@[simp] lemma totalDerivJ4X_comp_j3 (G : Jet3Pt2D → ℝ) :
    totalDerivJ4X (fun q : Jet4Pt2D ↦ G (j4ToJ3 q)) q5 = totalDerivJ3X G q5.1 :=
  fderiv_comp_fst_uncond G q5.1.1 q5.1.2 (tdJ4XVec q5)

@[simp] lemma totalDerivJ4T_zero : totalDerivJ4T (0 : Jet4Pt2D → ℝ) q5 = 0 := by
  simp [totalDerivJ4T]

@[simp] lemma totalDerivJ4T_const : totalDerivJ4T (fun _ ↦ c) q5 = 0 := by simp [totalDerivJ4T]

@[simp] lemma totalDerivJ4T_neg : totalDerivJ4T (fun q ↦ -K₁ q) q5 = -totalDerivJ4T K₁ q5 := by
  rw [totalDerivJ4T, fderiv_fun_neg]; rfl

@[simp] lemma totalDerivJ4T_smul :
    totalDerivJ4T (fun q ↦ c * K₁ q) q5 = c * totalDerivJ4T K₁ q5 := by
  simp [totalDerivJ4T, fderiv_const_mul_uncond]

@[simp] lemma totalDerivJ4T_comp_j3 (G : Jet3Pt2D → ℝ) :
    totalDerivJ4T (fun q : Jet4Pt2D ↦ G (j4ToJ3 q)) q5 = totalDerivJ3T G q5.1 :=
  fderiv_comp_fst_uncond G q5.1.1 q5.1.2 (tdJ4TVec q5)

variable {H₁ H₂ K₁ K₂ q4 q5}
lemma totalDerivJ3X_congr_nhds (h : H₁ =ᶠ[𝓝 q4.1] H₂) :
    totalDerivJ3X H₁ q4 = totalDerivJ3X H₂ q4 := by simp only [totalDerivJ3X, h.fderiv_eq]

lemma totalDerivJ3T_congr_nhds (h : H₁ =ᶠ[𝓝 q4.1] H₂) :
    totalDerivJ3T H₁ q4 = totalDerivJ3T H₂ q4 := by simp only [totalDerivJ3T, h.fderiv_eq]

lemma totalDerivJ4X_congr_nhds (h : K₁ =ᶠ[𝓝 q5.1] K₂) :
    totalDerivJ4X K₁ q5 = totalDerivJ4X K₂ q5 := by simp only [totalDerivJ4X, h.fderiv_eq]

lemma totalDerivJ4T_congr_nhds (h : K₁ =ᶠ[𝓝 q5.1] K₂) :
    totalDerivJ4T K₁ q5 = totalDerivJ4T K₂ q5 := by simp only [totalDerivJ4T, h.fderiv_eq]

lemma totalDerivJ3X_add (h1 : DifferentiableAt ℝ H₁ q4.1) (h2 : DifferentiableAt ℝ H₂ q4.1) :
    totalDerivJ3X (fun q ↦ H₁ q + H₂ q) q4 = totalDerivJ3X H₁ q4 + totalDerivJ3X H₂ q4 := by
  rw [totalDerivJ3X, fderiv_fun_add h1 h2]; rfl

lemma totalDerivJ3T_add (h1 : DifferentiableAt ℝ H₁ q4.1) (h2 : DifferentiableAt ℝ H₂ q4.1) :
    totalDerivJ3T (fun q ↦ H₁ q + H₂ q) q4 = totalDerivJ3T H₁ q4 + totalDerivJ3T H₂ q4 := by
  rw [totalDerivJ3T, fderiv_fun_add h1 h2]; rfl

lemma totalDerivJ4X_add (h1 : DifferentiableAt ℝ K₁ q5.1) (h2 : DifferentiableAt ℝ K₂ q5.1) :
    totalDerivJ4X (fun q ↦ K₁ q + K₂ q) q5 = totalDerivJ4X K₁ q5 + totalDerivJ4X K₂ q5 := by
  rw [totalDerivJ4X, fderiv_fun_add h1 h2]; rfl

lemma totalDerivJ4T_add (h1 : DifferentiableAt ℝ K₁ q5.1) (h2 : DifferentiableAt ℝ K₂ q5.1) :
    totalDerivJ4T (fun q ↦ K₁ q + K₂ q) q5 = totalDerivJ4T K₁ q5 + totalDerivJ4T K₂ q5 := by
  rw [totalDerivJ4T, fderiv_fun_add h1 h2]; rfl
end TotalDerivJ3J4

/-! ### 3. Arbitrary-order iterated spatial and mixed prolongations along sections -/

section SectionCalculus
private lemma contDiffAt_iterT {n j : ℕ} {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ (n + j : ℕ) u p) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ iteratedDeriv j (fun s ↦ u (q.1, s)) q.2) p := by
  induction j generalizing n p with
  | zero => simpa using hu
  | succ j ih =>
    have hv := ih (n := n + 1) (hu.of_le (by exact_mod_cast (by omega : n + 1 + j ≤ n + (j + 1))))
    have hev : (fun q : ℝ × ℝ ↦ iteratedDeriv (j + 1) (fun s ↦ u (q.1, s)) q.2) =ᶠ[𝓝 p]
        fun q ↦ fderiv ℝ (fun r : ℝ × ℝ ↦ iteratedDeriv j (fun s ↦ u (r.1, s)) r.2) q (0, 1) := by
      filter_upwards [hv.eventually (by simp)] with q hq
      rw [iteratedDeriv_succ]
      exact ((hq.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt q.2
        ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv
    exact ((hv.fderiv_right le_rfl).clm_apply contDiffAt_const).congr_of_eventuallyEq hev

private lemma contDiffAt_iterX {n i : ℕ} {v : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hv : ContDiffAt ℝ (n + i : ℕ) v p) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ iteratedDeriv i (fun y ↦ v (y, q.2)) q.1) p := by
  induction i generalizing n p with
  | zero => simpa using hv
  | succ i ih =>
    have hw := ih (n := n + 1) (hv.of_le (by exact_mod_cast (by omega : n + 1 + i ≤ n + (i + 1))))
    have hev : (fun q : ℝ × ℝ ↦ iteratedDeriv (i + 1) (fun y ↦ v (y, q.2)) q.1) =ᶠ[𝓝 p]
        fun q ↦ fderiv ℝ (fun r : ℝ × ℝ ↦ iteratedDeriv i (fun y ↦ v (y, r.2)) r.1) q (1, 0) := by
      filter_upwards [hw.eventually (by simp)] with q hq
      rw [iteratedDeriv_succ]
      exact ((hq.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt q.1
        ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv
    exact ((hw.fderiv_right le_rfl).clm_apply contDiffAt_const).congr_of_eventuallyEq hev

/-- Joint smoothness of `partialXT i j u` from `ContDiffAt ℝ (n + i + j) u (x, t)`. -/
theorem contDiffAt_partialXT {n i j : ℕ} {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ (n + i + j : ℕ) u p) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ partialXT i j u q.1 q.2) p :=
  contDiffAt_iterX (contDiffAt_iterT (n := n + i)
    (hu.of_le (by exact_mod_cast (by omega : n + i + j ≤ n + i + j))))

private lemma hasDerivAt_fderiv_apply_t {v : ℝ × ℝ → ℝ} {x t : ℝ}
    (hd : DifferentiableAt ℝ (fderiv ℝ v) (x, t)) (w : ℝ × ℝ) :
    HasDerivAt (fun s ↦ fderiv ℝ v (x, s) w) (fderiv ℝ (fderiv ℝ v) (x, t) (0, 1) w) t :=
  (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt t
    (hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t)))

private lemma hasDerivAt_fderiv_apply_x {v : ℝ × ℝ → ℝ} {x t : ℝ}
    (hd : DifferentiableAt ℝ (fderiv ℝ v) (x, t)) (w : ℝ × ℝ) :
    HasDerivAt (fun y ↦ fderiv ℝ v (y, t) w) (fderiv ℝ (fderiv ℝ v) (x, t) (1, 0) w) x :=
  (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt x
    (hd.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x t)))

private lemma deriv_t_deriv_x_eq {v : ℝ × ℝ → ℝ} {x t : ℝ} (hv : ContDiffAt ℝ 2 v (x, t)) :
    deriv (fun s ↦ deriv (fun y ↦ v (y, s)) x) t =
      deriv (fun y ↦ deriv (fun s ↦ v (y, s)) t) x := by
  have hev : ∀ᶠ p in 𝓝 (x, t), ContDiffAt ℝ 2 v p := hv.eventually (by decide)
  have hev1 : (fun s ↦ deriv (fun y ↦ v (y, s)) x) =ᶠ[𝓝 t] fun s ↦ fderiv ℝ v (x, s) (1, 0) := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).tendsto.eventually hev] with s hs
    exact ((hs.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x s))).deriv
  have hev2 : (fun y ↦ deriv (fun s ↦ v (y, s)) t) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ v (y, t) (0, 1) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).tendsto.eventually hev] with y hy
    exact ((hy.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t y).prodMk (hasDerivAt_id t))).deriv
  have hd : DifferentiableAt ℝ (fderiv ℝ v) (x, t) :=
    hv.fderiv_right_succ.differentiableAt one_ne_zero
  rw [hev1.deriv_eq, (hasDerivAt_fderiv_apply_t hd (1, 0)).deriv,
      hev2.deriv_eq, (hasDerivAt_fderiv_apply_x hd (0, 1)).deriv]
  exact hv.isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField, le_rfl])
    (0, 1) (1, 0)

private lemma deriv_t_iterX {i : ℕ} {v : ℝ × ℝ → ℝ} {x t : ℝ}
    (hv : ContDiffAt ℝ (i + 1 : ℕ) v (x, t)) :
    deriv (fun s ↦ iteratedDeriv i (fun y ↦ v (y, s)) x) t =
      iteratedDeriv i (fun y ↦ deriv (fun s ↦ v (y, s)) t) x := by
  induction i generalizing x t with
  | zero => simp
  | succ i ih =>
    have hw := contDiffAt_iterX (n := 2)
      (hv.of_le (by exact_mod_cast (by omega : 2 + i ≤ i + 1 + 1)))
    have hcomm : deriv (fun s ↦ iteratedDeriv (i + 1) (fun y ↦ v (y, s)) x) t =
        deriv (fun y ↦ deriv (fun s ↦ iteratedDeriv i (fun z ↦ v (z, s)) y) t) x := by
      simpa only [iteratedDeriv_succ] using deriv_t_deriv_x_eq hw
    have hev : (fun y ↦ deriv (fun s ↦ iteratedDeriv i (fun z ↦ v (z, s)) y) t) =ᶠ[𝓝 x]
        fun y ↦ iteratedDeriv i (fun z ↦ deriv (fun s ↦ v (z, s)) t) y := by
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).tendsto.eventually
        (ev_cd (hv.of_le (by exact_mod_cast (by omega : i + 1 ≤ i + 1 + 1))))] with y hy
      exact ih hy
    rw [hcomm, hev.deriv_eq, iteratedDeriv_succ]

/-- Schwarz commutation: `∂_t (partialXT i j u) = partialXT i (j + 1) u`. -/
theorem deriv_partialXT_t {i j : ℕ} {u : ℝ × ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ (i + j + 1 : ℕ) u (x, t)) :
    deriv (fun s ↦ partialXT i j u x s) t = partialXT i (j + 1) u x t := by
  have hv := contDiffAt_iterT (n := i + 1)
    (hu.of_le (by exact_mod_cast (by omega : (i + 1) + j ≤ i + j + 1)))
  simpa only [partialXT_def, iteratedDeriv_succ] using deriv_t_iterX hv
end SectionCalculus

namespace PointVectorField2D

/-- General `(k, m)`-order mixed prolongation coefficient along `u : ℝ × ℝ → ℝ`:
`φ^{(k, m)}[u] = ∂_x^k ∂_t^m (Q[u]) + ξ u_{(k+1, m)} + η u_{(k, m+1)}`. -/
noncomputable def prolongMixedEvolution (X : PointVectorField2D) (k m : ℕ)
    (u : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  partialXT k m (fun q ↦ X.characteristic (jet1Ext2D u q.1 q.2)) x t +
    X.xi (x, t, u (x, t)) * partialXT (k + 1) m u x t +
    X.eta (x, t, u (x, t)) * partialXT k (m + 1) u x t

/-- Pure spatial `k`-th prolongation coefficient `φ^{(k, 0)}[u]` along `u : ℝ × ℝ → ℝ`. -/
noncomputable def prolongSpatialIter (X : PointVectorField2D) (k : ℕ)
    (u : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  X.prolongMixedEvolution k 0 u x t

section IterProlongAPI
variable (c : ℝ) (X Y : PointVectorField2D) (k m : ℕ) (u : ℝ × ℝ → ℝ) (x t : ℝ)

lemma prolongMixedEvolution_def : X.prolongMixedEvolution k m u x t =
    partialXT k m (fun q ↦ X.characteristic (jet1Ext2D u q.1 q.2)) x t +
      X.xi (x, t, u (x, t)) * partialXT (k + 1) m u x t +
      X.eta (x, t, u (x, t)) * partialXT k (m + 1) u x t := by rfl

lemma prolongSpatialIter_def :
    X.prolongSpatialIter k u x t = X.prolongMixedEvolution k 0 u x t := by rfl

@[simp] lemma prolongMixedEvolution_zero_right :
    X.prolongMixedEvolution k 0 u x t = X.prolongSpatialIter k u x t := by rfl

@[simp] lemma prolongSpatialIter_zero :
    X.prolongSpatialIter 0 u x t = X.phi (x, t, u (x, t)) := by
  simp [prolongSpatialIter_def, prolongMixedEvolution_def, characteristic_def, jet1Ext2D_def]; ring

lemma prolongMixedEvolution_zero_zero :
    X.prolongMixedEvolution 0 0 u x t = X.phi (x, t, u (x, t)) := X.prolongSpatialIter_zero u x t

@[simp] lemma prolongMixedEvolution_zero_vf :
    (0 : PointVectorField2D).prolongMixedEvolution k m u x t = 0 := by
  simp [prolongMixedEvolution_def]

@[simp] lemma prolongSpatialIter_zero_vf :
    (0 : PointVectorField2D).prolongSpatialIter k u x t = 0 :=
  prolongMixedEvolution_zero_vf k 0 u x t

@[simp] lemma prolongMixedEvolution_smul :
    (c • X).prolongMixedEvolution k m u x t = c * X.prolongMixedEvolution k m u x t := by
  simp [prolongMixedEvolution_def]; ring

@[simp] lemma prolongSpatialIter_smul :
    (c • X).prolongSpatialIter k u x t = c * X.prolongSpatialIter k u x t :=
  prolongMixedEvolution_smul c X k 0 u x t

private lemma contDiffAt_charSection {X : PointVectorField2D} {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {n : ℕ}
    (hxi : ContDiffAt ℝ n X.xi (p.1, p.2, u p)) (heta : ContDiffAt ℝ n X.eta (p.1, p.2, u p))
    (hphi : ContDiffAt ℝ n X.phi (p.1, p.2, u p)) (hu : ContDiffAt ℝ (n + 1 : ℕ) u p) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ X.characteristic (jet1Ext2D u q.1 q.2)) p := by
  have hcomp : ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ (q.1, q.2, u q)) p :=
    contDiffAt_fst.prodMk (contDiffAt_snd.prodMk
      (hu.of_le (by exact_mod_cast (by omega : n ≤ n + 1))))
  have heq : (fun q : ℝ × ℝ ↦ X.characteristic (jet1Ext2D u q.1 q.2)) =
      fun q ↦ X.phi (q.1, q.2, u q) - X.xi (q.1, q.2, u q) * partialXT 1 0 u q.1 q.2 -
        X.eta (q.1, q.2, u q) * partialXT 0 1 u q.1 q.2 :=
    funext fun q ↦ by simp [characteristic_def, jet1Ext2D_def]
  rw [heq]
  exact ((hphi.fun_comp p hcomp).sub ((hxi.fun_comp p hcomp).mul
    (contDiffAt_partialXT (hu.of_le (by exact_mod_cast (by omega : n + 1 + 0 ≤ n + 1)))))).sub
    ((heta.fun_comp p hcomp).mul
      (contDiffAt_partialXT (hu.of_le (by exact_mod_cast (by omega : n + 0 + 1 ≤ n + 1)))))

/-- Recursive spatial total-derivative prolongation formula:
`φ^{(k+1, m)} = D_x(φ^{(k, m)}) - u_{(k+1, m)} D_x(ξ) - u_{(k, m+1)} D_x(η)`. -/
theorem prolongMixedEvolution_succ_left {X : PointVectorField2D} {k m : ℕ} {u : ℝ × ℝ → ℝ}
    {x t : ℝ} (hxi : ContDiffAt ℝ (k + m + 1 : ℕ) X.xi (x, t, u (x, t)))
    (heta : ContDiffAt ℝ (k + m + 1 : ℕ) X.eta (x, t, u (x, t)))
    (hphi : ContDiffAt ℝ (k + m + 1 : ℕ) X.phi (x, t, u (x, t)))
    (hu : ContDiffAt ℝ (k + m + 2 : ℕ) u (x, t)) :
    X.prolongMixedEvolution (k + 1) m u x t =
      deriv (fun y ↦ X.prolongMixedEvolution k m u y t) x -
        partialXT (k + 1) m u x t * deriv (fun y ↦ X.xi (y, t, u (y, t))) x -
        partialXT k (m + 1) u x t * deriv (fun y ↦ X.eta (y, t, u (y, t))) x := by
  have hQ := contDiffAt_charSection hxi heta hphi hu
  have hsl : ContDiffAt ℝ 1 (fun y : ℝ ↦ (y, t)) x := contDiffAt_id.prodMk contDiffAt_const
  have hu1 : ContDiffAt ℝ 1 (fun y ↦ (y, t, u (y, t))) x := contDiffAt_id.prodMk
    (contDiffAt_const.prodMk ((hu.of_le (by exact_mod_cast (by omega : 1 ≤ k + m + 2))).fun_comp x
      hsl))
  have h1 := ((contDiffAt_partialXT (n := 1) (hQ.of_le (by exact_mod_cast
    (by omega : 1 + k + m ≤ k + m + 1)))).fun_comp x hsl).differentiableAt one_ne_zero
  have hxi_d := ((hxi.of_le (by exact_mod_cast (by omega : 1 ≤ k + m + 1))).fun_comp x
    hu1).differentiableAt one_ne_zero
  have heta_d := ((heta.of_le (by exact_mod_cast (by omega : 1 ≤ k + m + 1))).fun_comp x
    hu1).differentiableAt one_ne_zero
  have hux := ((contDiffAt_partialXT (n := 1) (hu.of_le (by exact_mod_cast
    (by omega : 1 + (k + 1) + m ≤ k + m + 2)))).fun_comp x hsl).differentiableAt one_ne_zero
  have hut := ((contDiffAt_partialXT (n := 1) (hu.of_le (by exact_mod_cast
    (by omega : 1 + k + (m + 1) ≤ k + m + 2)))).fun_comp x hsl).differentiableAt one_ne_zero
  have htot := ((h1.hasDerivAt.add (hxi_d.hasDerivAt.mul hux.hasDerivAt)).add
    (heta_d.hasDerivAt.mul hut.hasDerivAt)).deriv
  change deriv (fun y ↦ X.prolongMixedEvolution k m u y t) x = _ at htot
  rw [htot, ← partialXT_succ_left, ← partialXT_succ_left, ← partialXT_succ_left,
    prolongMixedEvolution_def]; ring

/-- Recursive spatial prolongation formula:
`φ^{(k+1, 0)} = D_x(φ^{(k, 0)}) - u_{(k+1, 0)} D_x(ξ) - u_{(k, 1)} D_x(η)`. -/
theorem prolongSpatialIter_succ {X : PointVectorField2D} {k : ℕ} {u : ℝ × ℝ → ℝ} {x t : ℝ}
    (hxi : ContDiffAt ℝ (k + 1 : ℕ) X.xi (x, t, u (x, t)))
    (heta : ContDiffAt ℝ (k + 1 : ℕ) X.eta (x, t, u (x, t)))
    (hphi : ContDiffAt ℝ (k + 1 : ℕ) X.phi (x, t, u (x, t)))
    (hu : ContDiffAt ℝ (k + 2 : ℕ) u (x, t)) :
    X.prolongSpatialIter (k + 1) u x t =
      deriv (fun y ↦ X.prolongSpatialIter k u y t) x -
        partialXT (k + 1) 0 u x t * deriv (fun y ↦ X.xi (y, t, u (y, t))) x -
        partialXT k 1 u x t * deriv (fun y ↦ X.eta (y, t, u (y, t))) x :=
  prolongMixedEvolution_succ_left (m := 0) hxi heta hphi hu

/-- Agreement of `prolongSpatialIter 1` with the first jet prolongation `prolongX`. -/
theorem prolongSpatialIter_one {X : PointVectorField2D} {u : ℝ × ℝ → ℝ} {x t : ℝ}
    (hxi : ContDiffAt ℝ 1 X.xi (x, t, u (x, t))) (heta : ContDiffAt ℝ 1 X.eta (x, t, u (x, t)))
    (hphi : ContDiffAt ℝ 1 X.phi (x, t, u (x, t))) (hu : ContDiffAt ℝ 2 u (x, t)) :
    X.prolongSpatialIter 1 u x t = X.prolongX (jet1Ext2D u x t) := by
  have hdu := hu.differentiableAt two_ne_zero
  rw [prolongSpatialIter_succ (k := 0) hxi heta hphi hu,
    show (fun y ↦ X.prolongSpatialIter 0 u y t) = fun y ↦ X.phi (y, t, u (y, t)) from
      funext fun y ↦ X.prolongSpatialIter_zero u y t,
    (hasDerivAt_comp_jetBaseX hdu (hphi.differentiableAt one_ne_zero)).deriv,
    (hasDerivAt_comp_jetBaseX hdu (hxi.differentiableAt one_ne_zero)).deriv,
    (hasDerivAt_comp_jetBaseX hdu (heta.differentiableAt one_ne_zero)).deriv,
    prolongX_def]; simp

/-- Recursive temporal prolongation formula:
`φ^{(k, m+1)} = D_t(φ^{(k, m)}) - u_{(k+1, m)} D_t(ξ) - u_{(k, m+1)} D_t(η)`. -/
theorem prolongMixedEvolution_succ_right {X : PointVectorField2D} {k m : ℕ} {u : ℝ × ℝ → ℝ}
    {x t : ℝ} (hxi : ContDiffAt ℝ (k + m + 1 : ℕ) X.xi (x, t, u (x, t)))
    (heta : ContDiffAt ℝ (k + m + 1 : ℕ) X.eta (x, t, u (x, t)))
    (hphi : ContDiffAt ℝ (k + m + 1 : ℕ) X.phi (x, t, u (x, t)))
    (hu : ContDiffAt ℝ (k + m + 2 : ℕ) u (x, t)) :
    X.prolongMixedEvolution k (m + 1) u x t =
      deriv (fun s ↦ X.prolongMixedEvolution k m u x s) t -
        partialXT (k + 1) m u x t * deriv (fun s ↦ X.xi (x, s, u (x, s))) t -
        partialXT k (m + 1) u x t * deriv (fun s ↦ X.eta (x, s, u (x, s))) t := by
  have hQ := contDiffAt_charSection hxi heta hphi hu
  have hsl : ContDiffAt ℝ 1 (fun s : ℝ ↦ (x, s)) t := contDiffAt_const.prodMk contDiffAt_id
  have hu1 : ContDiffAt ℝ 1 (fun s ↦ (x, s, u (x, s))) t := contDiffAt_const.prodMk
    (contDiffAt_id.prodMk ((hu.of_le (by exact_mod_cast (by omega : 1 ≤ k + m + 2))).fun_comp t
      hsl))
  have h1 := ((contDiffAt_partialXT (n := 1) (hQ.of_le (by exact_mod_cast
    (by omega : 1 + k + m ≤ k + m + 1)))).fun_comp t hsl).differentiableAt one_ne_zero
  have hxi_d := ((hxi.of_le (by exact_mod_cast (by omega : 1 ≤ k + m + 1))).fun_comp t
    hu1).differentiableAt one_ne_zero
  have heta_d := ((heta.of_le (by exact_mod_cast (by omega : 1 ≤ k + m + 1))).fun_comp t
    hu1).differentiableAt one_ne_zero
  have hux := ((contDiffAt_partialXT (n := 1) (hu.of_le (by exact_mod_cast
    (by omega : 1 + (k + 1) + m ≤ k + m + 2)))).fun_comp t hsl).differentiableAt one_ne_zero
  have hut := ((contDiffAt_partialXT (n := 1) (hu.of_le (by exact_mod_cast
    (by omega : 1 + k + (m + 1) ≤ k + m + 2)))).fun_comp t hsl).differentiableAt one_ne_zero
  have htot := ((h1.hasDerivAt.add (hxi_d.hasDerivAt.mul hux.hasDerivAt)).add
    (heta_d.hasDerivAt.mul hut.hasDerivAt)).deriv
  change deriv (fun s ↦ X.prolongMixedEvolution k m u x s) t = _ at htot
  rw [htot, deriv_partialXT_t hQ,
    deriv_partialXT_t (hu.of_le (by exact_mod_cast (by omega : (k + 1) + m + 1 ≤ k + m + 2))),
    deriv_partialXT_t (hu.of_le (by exact_mod_cast (by omega : k + (m + 1) + 1 ≤ k + m + 2))),
    prolongMixedEvolution_def]; ring

/-- Additivity of `prolongMixedEvolution` on smooth vector fields. -/
theorem prolongMixedEvolution_add {X Y : PointVectorField2D} {k m : ℕ} {u : ℝ × ℝ → ℝ}
    {x t : ℝ} (hX1 : ContDiffAt ℝ (k + m : ℕ) X.xi (x, t, u (x, t)))
    (hX2 : ContDiffAt ℝ (k + m : ℕ) X.eta (x, t, u (x, t)))
    (hX3 : ContDiffAt ℝ (k + m : ℕ) X.phi (x, t, u (x, t)))
    (hY1 : ContDiffAt ℝ (k + m : ℕ) Y.xi (x, t, u (x, t)))
    (hY2 : ContDiffAt ℝ (k + m : ℕ) Y.eta (x, t, u (x, t)))
    (hY3 : ContDiffAt ℝ (k + m : ℕ) Y.phi (x, t, u (x, t)))
    (hu : ContDiffAt ℝ (k + m + 1 : ℕ) u (x, t)) :
    (X + Y).prolongMixedEvolution k m u x t =
      X.prolongMixedEvolution k m u x t + Y.prolongMixedEvolution k m u x t := by
  have hQX := contDiffAt_charSection hX1 hX2 hX3 hu
  have hQY := contDiffAt_charSection hY1 hY2 hY3 hu
  have haddQ : (fun q : ℝ × ℝ ↦ (X + Y).characteristic (jet1Ext2D u q.1 q.2)) =
      fun q ↦ X.characteristic (jet1Ext2D u q.1 q.2) + Y.characteristic (jet1Ext2D u q.1 q.2) :=
    funext fun q ↦ by simp [characteristic_def]; ring
  have hjt : (fun y ↦ iteratedDeriv m (fun s ↦ X.characteristic (jet1Ext2D u y s) +
      Y.characteristic (jet1Ext2D u y s)) t) =ᶠ[𝓝 x]
      fun y ↦ iteratedDeriv m (fun s ↦ X.characteristic (jet1Ext2D u y s)) t +
        iteratedDeriv m (fun s ↦ Y.characteristic (jet1Ext2D u y s)) t := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).tendsto.eventually
      ((ev_cd hQX).and (ev_cd hQY))] with y ⟨hyX, hyY⟩
    exact iteratedDeriv_fun_add
      ((hyX.of_le (by exact_mod_cast (by omega : m ≤ k + m))).fun_comp t
        (contDiffAt_const.prodMk contDiffAt_id))
      ((hyY.of_le (by exact_mod_cast (by omega : m ≤ k + m))).fun_comp t
        (contDiffAt_const.prodMk contDiffAt_id))
  have hsmX : ContDiffAt ℝ k (fun y ↦ iteratedDeriv m (fun s ↦
      X.characteristic (jet1Ext2D u y s)) t) x :=
    (contDiffAt_iterT (n := k) hQX).fun_comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hsmY : ContDiffAt ℝ k (fun y ↦ iteratedDeriv m (fun s ↦
      Y.characteristic (jet1Ext2D u y s)) t) x :=
    (contDiffAt_iterT (n := k) hQY).fun_comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hpt : partialXT k m (fun q ↦ X.characteristic (jet1Ext2D u q.1 q.2) +
      Y.characteristic (jet1Ext2D u q.1 q.2)) x t =
      partialXT k m (fun q ↦ X.characteristic (jet1Ext2D u q.1 q.2)) x t +
      partialXT k m (fun q ↦ Y.characteristic (jet1Ext2D u q.1 q.2)) x t := by
    rw [partialXT_def, partialXT_def, partialXT_def, hjt.iteratedDeriv_eq,
      iteratedDeriv_fun_add hsmX hsmY]
  rw [prolongMixedEvolution_def, prolongMixedEvolution_def, prolongMixedEvolution_def, haddQ, hpt,
    add_xi, add_eta]; ring

/-- Additivity of `prolongSpatialIter` on smooth vector fields. -/
theorem prolongSpatialIter_add {X Y : PointVectorField2D} {k : ℕ} {u : ℝ × ℝ → ℝ} {x t : ℝ}
    (hX1 : ContDiffAt ℝ k X.xi (x, t, u (x, t))) (hX2 : ContDiffAt ℝ k X.eta (x, t, u (x, t)))
    (hX3 : ContDiffAt ℝ k X.phi (x, t, u (x, t))) (hY1 : ContDiffAt ℝ k Y.xi (x, t, u (x, t)))
    (hY2 : ContDiffAt ℝ k Y.eta (x, t, u (x, t))) (hY3 : ContDiffAt ℝ k Y.phi (x, t, u (x, t)))
    (hu : ContDiffAt ℝ (k + 1 : ℕ) u (x, t)) :
    (X + Y).prolongSpatialIter k u x t =
      X.prolongSpatialIter k u x t + Y.prolongSpatialIter k u x t :=
  prolongMixedEvolution_add (m := 0) hX1 hX2 hX3 hY1 hY2 hY3 hu
end IterProlongAPI

/-! ### 4. Explicit 3rd–5th order jet prolongations and 5th-order symmetry -/

/-- Third prolongation coefficient `φ^{xxx}`. -/
noncomputable def prolongXXX (X : PointVectorField2D) (q3 : Jet3Pt2D) : ℝ :=
  totalDerivJ2X X.prolongXX q3 - q3.2.1 * totalDerivBaseX X.xi (j2ToJ1 q3.1) -
    q3.2.2.1 * totalDerivBaseX X.eta (j2ToJ1 q3.1)

/-- Third prolongation coefficient `φ^{xxt}`. -/
noncomputable def prolongXXT (X : PointVectorField2D) (q3 : Jet3Pt2D) : ℝ :=
  totalDerivJ2T X.prolongXX q3 - q3.2.1 * totalDerivBaseT X.xi (j2ToJ1 q3.1) -
    q3.2.2.1 * totalDerivBaseT X.eta (j2ToJ1 q3.1)

/-- Third prolongation coefficient `φ^{xtt}`. -/
noncomputable def prolongXTT (X : PointVectorField2D) (q3 : Jet3Pt2D) : ℝ :=
  totalDerivJ2T X.prolongXT q3 - q3.2.2.1 * totalDerivBaseT X.xi (j2ToJ1 q3.1) -
    q3.2.2.2.1 * totalDerivBaseT X.eta (j2ToJ1 q3.1)

/-- Third prolongation coefficient `φ^{ttt}`. -/
noncomputable def prolongTTT (X : PointVectorField2D) (q3 : Jet3Pt2D) : ℝ :=
  totalDerivJ2T X.prolongTT q3 - q3.2.2.2.1 * totalDerivBaseT X.xi (j2ToJ1 q3.1) -
    q3.2.2.2.2 * totalDerivBaseT X.eta (j2ToJ1 q3.1)

/-- Fourth prolongation coefficient `φ^{xxxx}`. -/
noncomputable def prolongXXXX (X : PointVectorField2D) (q4 : Jet4Pt2D) : ℝ :=
  totalDerivJ3X X.prolongXXX q4 - q4.2.1 * totalDerivBaseX X.xi (j2ToJ1 q4.1.1) -
    q4.2.2.1 * totalDerivBaseX X.eta (j2ToJ1 q4.1.1)

/-- Fourth prolongation coefficient `φ^{xxxt}`. -/
noncomputable def prolongXXXT (X : PointVectorField2D) (q4 : Jet4Pt2D) : ℝ :=
  totalDerivJ3T X.prolongXXX q4 - q4.2.1 * totalDerivBaseT X.xi (j2ToJ1 q4.1.1) -
    q4.2.2.1 * totalDerivBaseT X.eta (j2ToJ1 q4.1.1)

/-- Fourth prolongation coefficient `φ^{xxtt}`. -/
noncomputable def prolongXXTT (X : PointVectorField2D) (q4 : Jet4Pt2D) : ℝ :=
  totalDerivJ3T X.prolongXXT q4 - q4.2.2.1 * totalDerivBaseT X.xi (j2ToJ1 q4.1.1) -
    q4.2.2.2.1 * totalDerivBaseT X.eta (j2ToJ1 q4.1.1)

/-- Fourth prolongation coefficient `φ^{xttt}`. -/
noncomputable def prolongXTTT (X : PointVectorField2D) (q4 : Jet4Pt2D) : ℝ :=
  totalDerivJ3T X.prolongXTT q4 - q4.2.2.2.1 * totalDerivBaseT X.xi (j2ToJ1 q4.1.1) -
    q4.2.2.2.2.1 * totalDerivBaseT X.eta (j2ToJ1 q4.1.1)

/-- Fourth prolongation coefficient `φ^{tttt}`. -/
noncomputable def prolongTTTT (X : PointVectorField2D) (q4 : Jet4Pt2D) : ℝ :=
  totalDerivJ3T X.prolongTTT q4 - q4.2.2.2.2.1 * totalDerivBaseT X.xi (j2ToJ1 q4.1.1) -
    q4.2.2.2.2.2 * totalDerivBaseT X.eta (j2ToJ1 q4.1.1)

/-- Fifth prolongation coefficient `φ^{xxxxx}`. -/
noncomputable def prolongXXXXX (X : PointVectorField2D) (q5 : Jet5Pt2D) : ℝ :=
  totalDerivJ4X X.prolongXXXX q5 - q5.2.1 * totalDerivBaseX X.xi (j5ToJ1 q5) -
    q5.2.2.1 * totalDerivBaseX X.eta (j5ToJ1 q5)

/-- Fifth prolongation coefficient `φ^{xxxxt}`. -/
noncomputable def prolongXXXXT (X : PointVectorField2D) (q5 : Jet5Pt2D) : ℝ :=
  totalDerivJ4T X.prolongXXXX q5 - q5.2.1 * totalDerivBaseT X.xi (j5ToJ1 q5) -
    q5.2.2.1 * totalDerivBaseT X.eta (j5ToJ1 q5)

/-- Fifth prolongation coefficient `φ^{xxxtt}`. -/
noncomputable def prolongXXXTT (X : PointVectorField2D) (q5 : Jet5Pt2D) : ℝ :=
  totalDerivJ4T X.prolongXXXT q5 - q5.2.2.1 * totalDerivBaseT X.xi (j5ToJ1 q5) -
    q5.2.2.2.1 * totalDerivBaseT X.eta (j5ToJ1 q5)

/-- Fifth prolongation coefficient `φ^{xxttt}`. -/
noncomputable def prolongXXTTT (X : PointVectorField2D) (q5 : Jet5Pt2D) : ℝ :=
  totalDerivJ4T X.prolongXXTT q5 - q5.2.2.2.1 * totalDerivBaseT X.xi (j5ToJ1 q5) -
    q5.2.2.2.2.1 * totalDerivBaseT X.eta (j5ToJ1 q5)

/-- Fifth prolongation coefficient `φ^{xtttt}`. -/
noncomputable def prolongXTTTT (X : PointVectorField2D) (q5 : Jet5Pt2D) : ℝ :=
  totalDerivJ4T X.prolongXTTT q5 - q5.2.2.2.2.1 * totalDerivBaseT X.xi (j5ToJ1 q5) -
    q5.2.2.2.2.2.1 * totalDerivBaseT X.eta (j5ToJ1 q5)

/-- Fifth prolongation coefficient `φ^{ttttt}`. -/
noncomputable def prolongTTTTT (X : PointVectorField2D) (q5 : Jet5Pt2D) : ℝ :=
  totalDerivJ4T X.prolongTTTT q5 - q5.2.2.2.2.2.1 * totalDerivBaseT X.xi (j5ToJ1 q5) -
    q5.2.2.2.2.2.2 * totalDerivBaseT X.eta (j5ToJ1 q5)

/-- Directional action of the fifth prolongation `X^{(5)}` on `F : Jet5Pt2D → ℝ`. -/
noncomputable def prolong5EvolutionAction (X : PointVectorField2D) (F : Jet5Pt2D → ℝ)
    (q5 : Jet5Pt2D) : ℝ :=
  fderiv ℝ F q5
    (((((X.xi (j5ToJ1 q5).1, X.eta (j5ToJ1 q5).1, X.phi (j5ToJ1 q5).1),
        (X.prolongX (j5ToJ1 q5), X.prolongT (j5ToJ1 q5)),
        (X.prolongXX q5.1.1.1, X.prolongXT q5.1.1.1, X.prolongTT q5.1.1.1)),
      (X.prolongXXX q5.1.1, X.prolongXXT q5.1.1, X.prolongXTT q5.1.1, X.prolongTTT q5.1.1)),
      (X.prolongXXXX q5.1, X.prolongXXXT q5.1, X.prolongXXTT q5.1,
        X.prolongXTTT q5.1, X.prolongTTTT q5.1)),
      (X.prolongXXXXX q5, X.prolongXXXXT q5, X.prolongXXXTT q5,
        X.prolongXXTTT q5, X.prolongXTTTT q5, X.prolongTTTTT q5))

section HigherProlongAPI
variable (c : ℝ) (X Y : PointVectorField2D) (q3 : Jet3Pt2D) (q4 : Jet4Pt2D) (q5 : Jet5Pt2D)

lemma prolongXXX_def : X.prolongXXX q3 = totalDerivJ2X X.prolongXX q3 -
    q3.2.1 * totalDerivBaseX X.xi (j2ToJ1 q3.1) -
    q3.2.2.1 * totalDerivBaseX X.eta (j2ToJ1 q3.1) := by rfl

lemma prolongXXT_def : X.prolongXXT q3 = totalDerivJ2T X.prolongXX q3 -
    q3.2.1 * totalDerivBaseT X.xi (j2ToJ1 q3.1) -
    q3.2.2.1 * totalDerivBaseT X.eta (j2ToJ1 q3.1) := by rfl

lemma prolongXTT_def : X.prolongXTT q3 = totalDerivJ2T X.prolongXT q3 -
    q3.2.2.1 * totalDerivBaseT X.xi (j2ToJ1 q3.1) -
    q3.2.2.2.1 * totalDerivBaseT X.eta (j2ToJ1 q3.1) := by rfl

lemma prolongTTT_def : X.prolongTTT q3 = totalDerivJ2T X.prolongTT q3 -
    q3.2.2.2.1 * totalDerivBaseT X.xi (j2ToJ1 q3.1) -
    q3.2.2.2.2 * totalDerivBaseT X.eta (j2ToJ1 q3.1) := by rfl

lemma prolongXXXX_def : X.prolongXXXX q4 = totalDerivJ3X X.prolongXXX q4 -
    q4.2.1 * totalDerivBaseX X.xi (j2ToJ1 q4.1.1) -
    q4.2.2.1 * totalDerivBaseX X.eta (j2ToJ1 q4.1.1) := by rfl

lemma prolongXXXXX_def : X.prolongXXXXX q5 = totalDerivJ4X X.prolongXXXX q5 -
    q5.2.1 * totalDerivBaseX X.xi (j5ToJ1 q5) -
    q5.2.2.1 * totalDerivBaseX X.eta (j5ToJ1 q5) := by rfl

/-- Definitional expansion of `PointVectorField2D.prolong5EvolutionAction`. -/
lemma prolong5EvolutionAction_def (F : Jet5Pt2D → ℝ) :
    X.prolong5EvolutionAction F q5 =
      fderiv ℝ F q5
        (((((X.xi (j5ToJ1 q5).1, X.eta (j5ToJ1 q5).1, X.phi (j5ToJ1 q5).1),
            (X.prolongX (j5ToJ1 q5), X.prolongT (j5ToJ1 q5)),
            (X.prolongXX q5.1.1.1, X.prolongXT q5.1.1.1, X.prolongTT q5.1.1.1)),
          (X.prolongXXX q5.1.1, X.prolongXXT q5.1.1, X.prolongXTT q5.1.1, X.prolongTTT q5.1.1)),
          (X.prolongXXXX q5.1, X.prolongXXXT q5.1, X.prolongXXTT q5.1,
            X.prolongXTTT q5.1, X.prolongTTTT q5.1)),
          (X.prolongXXXXX q5, X.prolongXXXXT q5, X.prolongXXXTT q5,
            X.prolongXXTTT q5, X.prolongXTTTT q5, X.prolongTTTTT q5)) := by rfl

private lemma h0eq : (0 : PointVectorField2D).xi = 0 ∧ (0 : PointVectorField2D).eta = 0 ∧
    (0 : PointVectorField2D).prolongXX = 0 ∧ (0 : PointVectorField2D).prolongXT = 0 ∧
    (0 : PointVectorField2D).prolongTT = 0 :=
  ⟨funext zero_xi, funext zero_eta, funext prolongXX_zero, funext prolongXT_zero,
    funext prolongTT_zero⟩

private lemma hsmuleq (c : ℝ) (X : PointVectorField2D) :
    (c • X).xi = (fun q ↦ c * X.xi q) ∧ (c • X).eta = (fun q ↦ c * X.eta q) ∧
    (c • X).prolongXX = (fun q ↦ c * X.prolongXX q) ∧
    (c • X).prolongXT = (fun q ↦ c * X.prolongXT q) ∧
    (c • X).prolongTT = (fun q ↦ c * X.prolongTT q) :=
  ⟨funext (smul_xi c X), funext (smul_eta c X), funext (prolongXX_smul c X),
    funext (prolongXT_smul c X), funext (prolongTT_smul c X)⟩

@[simp] lemma prolongXXX_zero : (0 : PointVectorField2D).prolongXXX q3 = 0 := by
  simp [prolongXXX, h0eq]

@[simp] lemma prolongXXT_zero : (0 : PointVectorField2D).prolongXXT q3 = 0 := by
  simp [prolongXXT, h0eq]

@[simp] lemma prolongXTT_zero : (0 : PointVectorField2D).prolongXTT q3 = 0 := by
  simp [prolongXTT, h0eq]

@[simp] lemma prolongTTT_zero : (0 : PointVectorField2D).prolongTTT q3 = 0 := by
  simp [prolongTTT, h0eq]

@[simp] lemma prolongXXXX_zero : (0 : PointVectorField2D).prolongXXXX q4 = 0 := by
  simp [prolongXXXX, h0eq, funext prolongXXX_zero]

@[simp] lemma prolongXXXXX_zero : (0 : PointVectorField2D).prolongXXXXX q5 = 0 := by
  simp [prolongXXXXX, h0eq, funext prolongXXXX_zero]

@[simp] lemma prolongXXX_smul : (c • X).prolongXXX q3 = c * X.prolongXXX q3 := by
  simp [prolongXXX, hsmuleq]; ring

@[simp] lemma prolongXXT_smul : (c • X).prolongXXT q3 = c * X.prolongXXT q3 := by
  simp [prolongXXT, hsmuleq]; ring

@[simp] lemma prolongXTT_smul : (c • X).prolongXTT q3 = c * X.prolongXTT q3 := by
  simp [prolongXTT, hsmuleq]; ring

@[simp] lemma prolongTTT_smul : (c • X).prolongTTT q3 = c * X.prolongTTT q3 := by
  simp [prolongTTT, hsmuleq]; ring

@[simp] lemma prolongXXXX_smul : (c • X).prolongXXXX q4 = c * X.prolongXXXX q4 := by
  simp [prolongXXXX, hsmuleq, funext (prolongXXX_smul c X)]; ring

@[simp] lemma prolongXXXXX_smul : (c • X).prolongXXXXX q5 = c * X.prolongXXXXX q5 := by
  simp [prolongXXXXX, hsmuleq, funext (prolongXXXX_smul c X)]; ring

@[simp] lemma prolong5EvolutionAction_zero_left (F : Jet5Pt2D → ℝ) :
    (0 : PointVectorField2D).prolong5EvolutionAction F q5 = 0 := by
  have h0 : ((((((0 : ℝ), (0 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ), (0 : ℝ))),
      ((0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ))), ((0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ))),
      ((0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ))) = (0 : Jet5Pt2D) := rfl
  have h1 : (0 : PointVectorField2D).prolongXXXT = 0 :=
    funext fun _ ↦ by simp [prolongXXXT, h0eq, funext prolongXXX_zero]
  have h2 : (0 : PointVectorField2D).prolongXXTT = 0 :=
    funext fun _ ↦ by simp [prolongXXTT, h0eq, funext prolongXXT_zero]
  have h3 : (0 : PointVectorField2D).prolongXTTT = 0 :=
    funext fun _ ↦ by simp [prolongXTTT, h0eq, funext prolongXTT_zero]
  have h4 : (0 : PointVectorField2D).prolongTTTT = 0 :=
    funext fun _ ↦ by simp [prolongTTTT, h0eq, funext prolongTTT_zero]
  simp [prolong5EvolutionAction, prolongXXXXT, prolongXXXTT, prolongXXTTT, prolongXTTTT,
    prolongTTTTT, h0eq, h1, h2, h3, h4, funext prolongXXXX_zero, h0]

@[simp] lemma prolong5EvolutionAction_smul_left (F : Jet5Pt2D → ℝ) :
    (c • X).prolong5EvolutionAction F q5 = c * X.prolong5EvolutionAction F q5 := by
  have h1 : (c • X).prolongXXXT = fun q ↦ c * X.prolongXXXT q :=
    funext fun _ ↦ by simp [prolongXXXT, hsmuleq, funext (prolongXXX_smul c X)]; ring
  have h2 : (c • X).prolongXXTT = fun q ↦ c * X.prolongXXTT q :=
    funext fun _ ↦ by simp [prolongXXTT, hsmuleq, funext (prolongXXT_smul c X)]; ring
  have h3 : (c • X).prolongXTTT = fun q ↦ c * X.prolongXTTT q :=
    funext fun _ ↦ by simp [prolongXTTT, hsmuleq, funext (prolongXTT_smul c X)]; ring
  have h4 : (c • X).prolongTTTT = fun q ↦ c * X.prolongTTTT q :=
    funext fun _ ↦ by simp [prolongTTTT, hsmuleq, funext (prolongTTT_smul c X)]; ring
  have h5 : (c • X).prolongXXXXT q5 = c * X.prolongXXXXT q5 := by
    simp [prolongXXXXT, hsmuleq, funext (prolongXXXX_smul c X)]; ring
  have h6 : (c • X).prolongXXXTT q5 = c * X.prolongXXXTT q5 := by
    simp [prolongXXXTT, hsmuleq, h1]; ring
  have h7 : (c • X).prolongXXTTT q5 = c * X.prolongXXTTT q5 := by
    simp [prolongXXTTT, hsmuleq, h2]; ring
  have h8 : (c • X).prolongXTTTT q5 = c * X.prolongXTTTT q5 := by
    simp [prolongXTTTT, hsmuleq, h3]; ring
  have h9 : (c • X).prolongTTTTT q5 = c * X.prolongTTTTT q5 := by
    simp [prolongTTTTT, hsmuleq, h4]; ring
  simp only [prolong5EvolutionAction, smul_xi, smul_eta, smul_phi, prolongX_smul, prolongT_smul,
    prolongXX_smul, prolongXT_smul, prolongTT_smul, prolongXXX_smul, prolongXXT_smul,
    prolongXTT_smul, prolongTTT_smul, prolongXXXX_smul, prolongXXXXX_smul, h1, h2, h3, h4, h5, h6,
    h7, h8, h9, ← smul_eq_mul, ← Prod.smul_mk, map_smul]

@[simp] lemma prolongXXX_scaleX : scaleX.prolongXXX q3 = -3 * q3.2.1 := by
  simp [prolongXXX, funext scaleX_xi, funext scaleX_eta, funext prolongXX_scaleX]; ring

@[simp] lemma prolongXXXX_scaleX : scaleX.prolongXXXX q4 = -4 * q4.2.1 := by
  simp [prolongXXXX, funext scaleX_xi, funext scaleX_eta, funext prolongXXX_scaleX]; ring

@[simp] lemma prolongXXXXX_scaleX : scaleX.prolongXXXXX q5 = -5 * q5.2.1 := by
  simp [prolongXXXXX, funext scaleX_xi, funext scaleX_eta, funext prolongXXXX_scaleX]; ring

@[simp] lemma prolongXXX_scaleT : scaleT.prolongXXX q3 = 0 := by
  simp [prolongXXX, funext scaleT_xi, funext scaleT_eta, funext prolongXX_scaleT]

@[simp] lemma prolongXXXX_scaleT : scaleT.prolongXXXX q4 = 0 := by
  simp [prolongXXXX, funext scaleT_xi, funext scaleT_eta, funext prolongXXX_scaleT]

@[simp] lemma prolongXXXXX_scaleT : scaleT.prolongXXXXX q5 = 0 := by
  simp [prolongXXXXX, funext scaleT_xi, funext scaleT_eta, funext prolongXXXX_scaleT]

section Additivity5
private lemma cd_j2ToJ1 : ContDiff ℝ ⊤ j2ToJ1 := by
  rw [show j2ToJ1 = fun q : Jet2Pt2D ↦ (q.1, q.2.1) from funext j2ToJ1_def]; fun_prop

private lemma cd_dbX {n : ℕ∞ω} {f : ℝ × ℝ × ℝ → ℝ} {q1 : Jet1Pt2D}
    (hf : ContDiffAt ℝ (n + 1) f q1.1) : ContDiffAt ℝ n (totalDerivBaseX f) q1 := by
  rw [show totalDerivBaseX f = fun q : Jet1Pt2D ↦ fderiv ℝ f q.1 (1, 0, q.2.1) from
    funext (totalDerivBaseX_def f)]
  exact contDiffAt_fderiv_comp_apply hf contDiff_fst (by fun_prop)

private lemma cd_dbT {n : ℕ∞ω} {f : ℝ × ℝ × ℝ → ℝ} {q1 : Jet1Pt2D}
    (hf : ContDiffAt ℝ (n + 1) f q1.1) : ContDiffAt ℝ n (totalDerivBaseT f) q1 := by
  rw [show totalDerivBaseT f = fun q : Jet1Pt2D ↦ fderiv ℝ f q.1 (0, 1, q.2.2) from
    funext (totalDerivBaseT_def f)]
  exact contDiffAt_fderiv_comp_apply hf contDiff_fst (by fun_prop)

private lemma cd_j1X {n : ℕ∞ω} {G : Jet1Pt2D → ℝ} {q2 : Jet2Pt2D}
    (hG : ContDiffAt ℝ (n + 1) G (j2ToJ1 q2)) : ContDiffAt ℝ n (totalDerivJ1X G) q2 := by
  rw [show totalDerivJ1X G = fun q : Jet2Pt2D ↦ fderiv ℝ G (j2ToJ1 q) ((1, 0, q.2.1.1),
    (q.2.2.1, q.2.2.2.1)) from funext fun q ↦ by rw [totalDerivJ1X_def, j2ToJ1_def]]
  exact contDiffAt_fderiv_comp_apply hG cd_j2ToJ1 (by fun_prop)

private lemma cd_j1T {n : ℕ∞ω} {G : Jet1Pt2D → ℝ} {q2 : Jet2Pt2D}
    (hG : ContDiffAt ℝ (n + 1) G (j2ToJ1 q2)) : ContDiffAt ℝ n (totalDerivJ1T G) q2 := by
  rw [show totalDerivJ1T G = fun q : Jet2Pt2D ↦ fderiv ℝ G (j2ToJ1 q) ((0, 1, q.2.1.2),
    (q.2.2.2.1, q.2.2.2.2)) from funext fun q ↦ by rw [totalDerivJ1T_def, j2ToJ1_def]]
  exact contDiffAt_fderiv_comp_apply hG cd_j2ToJ1 (by fun_prop)

private lemma cd_j2X {n : ℕ∞ω} {H : Jet2Pt2D → ℝ} {q3 : Jet3Pt2D}
    (hH : ContDiffAt ℝ (n + 1) H q3.1) : ContDiffAt ℝ n (totalDerivJ2X H) q3 := by
  rw [show totalDerivJ2X H = fun q : Jet3Pt2D ↦ fderiv ℝ H q.1 ((1, 0, q.1.2.1.1),
    (q.1.2.2.1, q.1.2.2.2.1), (q.2.1, q.2.2.1, q.2.2.2.1)) from funext (totalDerivJ2X_def H)]
  exact contDiffAt_fderiv_comp_apply hH contDiff_fst (by fun_prop)

private lemma cd_j2T {n : ℕ∞ω} {H : Jet2Pt2D → ℝ} {q3 : Jet3Pt2D}
    (hH : ContDiffAt ℝ (n + 1) H q3.1) : ContDiffAt ℝ n (totalDerivJ2T H) q3 := by
  rw [show totalDerivJ2T H = fun q : Jet3Pt2D ↦ fderiv ℝ H q.1 ((0, 1, q.1.2.1.2),
    (q.1.2.2.2.1, q.1.2.2.2.2), (q.2.2.1, q.2.2.2.1, q.2.2.2.2)) from funext (totalDerivJ2T_def H)]
  exact contDiffAt_fderiv_comp_apply hH contDiff_fst (by fun_prop)

private lemma cd_j3X {n : ℕ∞ω} {H : Jet3Pt2D → ℝ} {q4 : Jet4Pt2D}
    (hH : ContDiffAt ℝ (n + 1) H q4.1) : ContDiffAt ℝ n (totalDerivJ3X H) q4 :=
  contDiffAt_fderiv_comp_apply hH contDiff_fst (by unfold tdJ3XVec; fun_prop)

private lemma cd_j3T {n : ℕ∞ω} {H : Jet3Pt2D → ℝ} {q4 : Jet4Pt2D}
    (hH : ContDiffAt ℝ (n + 1) H q4.1) : ContDiffAt ℝ n (totalDerivJ3T H) q4 :=
  contDiffAt_fderiv_comp_apply hH contDiff_fst (by unfold tdJ3TVec; fun_prop)

private lemma step_add {E E' : Type*} [TopologicalSpace E]
    {D : (E → ℝ) → E' → ℝ} {B : (ℝ × ℝ × ℝ → ℝ) → Jet1Pt2D → ℝ} {p : E} {q : E'} {q1 : Jet1Pt2D}
    {fXY fX fY : E → ℝ} {X Y : PointVectorField2D} {a b : ℝ}
    (hDc : fXY =ᶠ[𝓝 p] fun z ↦ fX z + fY z)
    (hD_congr : fXY =ᶠ[𝓝 p] (fun z ↦ fX z + fY z) → D fXY q = D (fun z ↦ fX z + fY z) q)
    (hD_add : D (fun z ↦ fX z + fY z) q = D fX q + D fY q)
    (hB_xi : B (fun z ↦ X.xi z + Y.xi z) q1 = B X.xi q1 + B Y.xi q1)
    (hB_eta : B (fun z ↦ X.eta z + Y.eta z) q1 = B X.eta q1 + B Y.eta q1) :
    D fXY q - a * B (X + Y).xi q1 - b * B (X + Y).eta q1 =
      (D fX q - a * B X.xi q1 - b * B X.eta q1) +
        (D fY q - a * B Y.xi q1 - b * B Y.eta q1) := by
  have h1 : (X + Y).xi = fun z ↦ X.xi z + Y.xi z := funext (add_xi X Y)
  have h2 : (X + Y).eta = fun z ↦ X.eta z + Y.eta z := funext (add_eta X Y)
  rw [hD_congr hDc, hD_add, h1, h2, hB_xi, hB_eta]; ring

private lemma cd_p2 {n : ℕ} {X : PointVectorField2D} {q2 : Jet2Pt2D}
    (h1 : ContDiffAt ℝ (n + 2 : ℕ) X.xi q2.1) (h2 : ContDiffAt ℝ (n + 2 : ℕ) X.eta q2.1)
    (h3 : ContDiffAt ℝ (n + 2 : ℕ) X.phi q2.1) :
    ContDiffAt ℝ n X.prolongXX q2 ∧ ContDiffAt ℝ n X.prolongXT q2 ∧
      ContDiffAt ℝ n X.prolongTT q2 := by
  have h1' : ContDiffAt ℝ ((n + 1 : ℕ) + 1 : ℕ∞ω) X.xi (j2ToJ1 q2).1 := by
    rw [j2ToJ1_fst]; exact_mod_cast h1
  have h2' : ContDiffAt ℝ ((n + 1 : ℕ) + 1 : ℕ∞ω) X.eta (j2ToJ1 q2).1 := by
    rw [j2ToJ1_fst]; exact_mod_cast h2
  have h3' : ContDiffAt ℝ ((n + 1 : ℕ) + 1 : ℕ∞ω) X.phi (j2ToJ1 q2).1 := by
    rw [j2ToJ1_fst]; exact_mod_cast h3
  have hpX : ContDiffAt ℝ (n + 1 : ℕ) X.prolongX (j2ToJ1 q2) := by
    rw [show X.prolongX = fun q1 ↦ totalDerivBaseX X.phi q1 - q1.2.1 * totalDerivBaseX X.xi q1 -
        q1.2.2 * totalDerivBaseX X.eta q1 from funext (prolongX_def X)]
    exact ((cd_dbX h3').sub (contDiffAt_snd.fst.mul (cd_dbX h1'))).sub
      (contDiffAt_snd.snd.mul (cd_dbX h2'))
  have hpT : ContDiffAt ℝ (n + 1 : ℕ) X.prolongT (j2ToJ1 q2) := by
    rw [show X.prolongT = fun q1 ↦ totalDerivBaseT X.phi q1 - q1.2.1 * totalDerivBaseT X.xi q1 -
        q1.2.2 * totalDerivBaseT X.eta q1 from funext (prolongT_def X)]
    exact ((cd_dbT h3').sub (contDiffAt_snd.fst.mul (cd_dbT h1'))).sub
      (contDiffAt_snd.snd.mul (cd_dbT h2'))
  have hj : ContDiffAt ℝ n j2ToJ1 q2 := cd_j2ToJ1.contDiffAt.of_le le_top
  have hle : ((n : ℕ∞ω) + 1) ≤ ((n + 1 : ℕ) + 1 : ℕ∞ω) := by
    exact_mod_cast (by omega : n + 1 ≤ n + 1 + 1)
  have hd1 := (cd_dbX (h1'.of_le hle)).fun_comp q2 hj
  have hd2 := (cd_dbX (h2'.of_le hle)).fun_comp q2 hj
  have ht1 := (cd_dbT (h1'.of_le hle)).fun_comp q2 hj
  have ht2 := (cd_dbT (h2'.of_le hle)).fun_comp q2 hj
  refine ⟨?_, ?_, ?_⟩
  · rw [show X.prolongXX = fun q ↦ totalDerivJ1X X.prolongX q - q.2.2.1 * totalDerivBaseX X.xi
        (j2ToJ1 q) - q.2.2.2.1 * totalDerivBaseX X.eta (j2ToJ1 q) from funext (prolongXX_def X)]
    exact ((cd_j1X (by exact_mod_cast hpX)).sub (contDiffAt_snd.snd.fst.mul hd1)).sub
      (contDiffAt_snd.snd.snd.fst.mul hd2)
  · rw [show X.prolongXT = fun q ↦ totalDerivJ1T X.prolongX q - q.2.2.1 * totalDerivBaseT X.xi
        (j2ToJ1 q) - q.2.2.2.1 * totalDerivBaseT X.eta (j2ToJ1 q) from funext (prolongXT_def X)]
    exact ((cd_j1T (by exact_mod_cast hpX)).sub (contDiffAt_snd.snd.fst.mul ht1)).sub
      (contDiffAt_snd.snd.snd.fst.mul ht2)
  · rw [show X.prolongTT = fun q ↦ totalDerivJ1T X.prolongT q - q.2.2.2.1 * totalDerivBaseT X.xi
        (j2ToJ1 q) - q.2.2.2.2 * totalDerivBaseT X.eta (j2ToJ1 q) from funext (prolongTT_def X)]
    exact ((cd_j1T (by exact_mod_cast hpT)).sub (contDiffAt_snd.snd.snd.fst.mul ht1)).sub
      (contDiffAt_snd.snd.snd.snd.mul ht2)

private lemma cd_p3 {n : ℕ} {X : PointVectorField2D} {q3 : Jet3Pt2D}
    (h1 : ContDiffAt ℝ (n + 3 : ℕ) X.xi q3.1.1) (h2 : ContDiffAt ℝ (n + 3 : ℕ) X.eta q3.1.1)
    (h3 : ContDiffAt ℝ (n + 3 : ℕ) X.phi q3.1.1) :
    ContDiffAt ℝ n X.prolongXXX q3 ∧ ContDiffAt ℝ n X.prolongXXT q3 ∧
      ContDiffAt ℝ n X.prolongXTT q3 ∧ ContDiffAt ℝ n X.prolongTTT q3 := by
  have hp2 := cd_p2 (n := n + 1) (q2 := q3.1) h1 h2 h3
  have hj : ContDiffAt ℝ n (fun q : Jet3Pt2D ↦ j2ToJ1 q.1) q3 :=
    (cd_j2ToJ1.comp contDiff_fst).contDiffAt.of_le le_top
  have h1' : ContDiffAt ℝ ((n : ℕ∞ω) + 1) X.xi (j2ToJ1 q3.1).1 := by
    rw [j2ToJ1_fst]; exact h1.of_le (by exact_mod_cast (by omega : n + 1 ≤ n + 3))
  have h2' : ContDiffAt ℝ ((n : ℕ∞ω) + 1) X.eta (j2ToJ1 q3.1).1 := by
    rw [j2ToJ1_fst]; exact h2.of_le (by exact_mod_cast (by omega : n + 1 ≤ n + 3))
  have hd1 := (cd_dbX h1').fun_comp q3 hj; have hd2 := (cd_dbX h2').fun_comp q3 hj
  have ht1 := (cd_dbT h1').fun_comp q3 hj; have ht2 := (cd_dbT h2').fun_comp q3 hj
  exact ⟨((cd_j2X (by exact_mod_cast hp2.1)).sub (contDiffAt_snd.fst.mul hd1)).sub
      (contDiffAt_snd.snd.fst.mul hd2),
    ((cd_j2T (by exact_mod_cast hp2.1)).sub (contDiffAt_snd.fst.mul ht1)).sub
      (contDiffAt_snd.snd.fst.mul ht2),
    ((cd_j2T (by exact_mod_cast hp2.2.1)).sub (contDiffAt_snd.snd.fst.mul ht1)).sub
      (contDiffAt_snd.snd.snd.fst.mul ht2),
    ((cd_j2T (by exact_mod_cast hp2.2.2)).sub (contDiffAt_snd.snd.snd.fst.mul ht1)).sub
      (contDiffAt_snd.snd.snd.snd.mul ht2)⟩

private lemma cd_p4 {X : PointVectorField2D} {q4 : Jet4Pt2D}
    (h1 : ContDiffAt ℝ 5 X.xi q4.1.1.1) (h2 : ContDiffAt ℝ 5 X.eta q4.1.1.1)
    (h3 : ContDiffAt ℝ 5 X.phi q4.1.1.1) :
    DifferentiableAt ℝ X.prolongXXXX q4 ∧ DifferentiableAt ℝ X.prolongXXXT q4 ∧
      DifferentiableAt ℝ X.prolongXXTT q4 ∧ DifferentiableAt ℝ X.prolongXTTT q4 ∧
      DifferentiableAt ℝ X.prolongTTTT q4 := by
  have hp3 := cd_p3 (n := 2) (q3 := q4.1) h1 h2 h3
  have hj : ContDiffAt ℝ 1 (fun q : Jet4Pt2D ↦ j2ToJ1 q.1.1) q4 :=
    (cd_j2ToJ1.comp (contDiff_fst.comp contDiff_fst)).contDiffAt.of_le le_top
  have h1' : ContDiffAt ℝ ((1 : ℕ∞ω) + 1) X.xi (j2ToJ1 q4.1.1).1 := by
    rw [j2ToJ1_fst]; exact h1.of_le (by norm_num)
  have h2' : ContDiffAt ℝ ((1 : ℕ∞ω) + 1) X.eta (j2ToJ1 q4.1.1).1 := by
    rw [j2ToJ1_fst]; exact h2.of_le (by norm_num)
  have hd1 := ((cd_dbX h1').fun_comp q4 hj).differentiableAt one_ne_zero
  have hd2 := ((cd_dbX h2').fun_comp q4 hj).differentiableAt one_ne_zero
  have ht1 := ((cd_dbT h1').fun_comp q4 hj).differentiableAt one_ne_zero
  have ht2 := ((cd_dbT h2').fun_comp q4 hj).differentiableAt one_ne_zero
  exact ⟨(((cd_j3X hp3.1).differentiableAt one_ne_zero).fun_sub
      (differentiableAt_snd.fst.fun_mul hd1)).fun_sub (differentiableAt_snd.snd.fst.fun_mul hd2),
    (((cd_j3T hp3.1).differentiableAt one_ne_zero).fun_sub
      (differentiableAt_snd.fst.fun_mul ht1)).fun_sub (differentiableAt_snd.snd.fst.fun_mul ht2),
    (((cd_j3T hp3.2.1).differentiableAt one_ne_zero).fun_sub
      (differentiableAt_snd.snd.fst.fun_mul ht1)).fun_sub
      (differentiableAt_snd.snd.snd.fst.fun_mul ht2),
    (((cd_j3T hp3.2.2.1).differentiableAt one_ne_zero).fun_sub
      (differentiableAt_snd.snd.snd.fst.fun_mul ht1)).fun_sub
      (differentiableAt_snd.snd.snd.snd.fst.fun_mul ht2),
    (((cd_j3T hp3.2.2.2).differentiableAt one_ne_zero).fun_sub
      (differentiableAt_snd.snd.snd.snd.fst.fun_mul ht1)).fun_sub
      (differentiableAt_snd.snd.snd.snd.snd.fun_mul ht2)⟩

private lemma add_p3_at {X Y : PointVectorField2D} {q3 : Jet3Pt2D}
    (hX1 : ContDiffAt ℝ 3 X.xi q3.1.1) (hX2 : ContDiffAt ℝ 3 X.eta q3.1.1)
    (hX3 : ContDiffAt ℝ 3 X.phi q3.1.1) (hY1 : ContDiffAt ℝ 3 Y.xi q3.1.1)
    (hY2 : ContDiffAt ℝ 3 Y.eta q3.1.1) (hY3 : ContDiffAt ℝ 3 Y.phi q3.1.1) :
    (X + Y).prolongXXX q3 = X.prolongXXX q3 + Y.prolongXXX q3 ∧
    (X + Y).prolongXXT q3 = X.prolongXXT q3 + Y.prolongXXT q3 ∧
    (X + Y).prolongXTT q3 = X.prolongXTT q3 + Y.prolongXTT q3 ∧
    (X + Y).prolongTTT q3 = X.prolongTTT q3 + Y.prolongTTT q3 := by
  have hev := (continuousAt_fst (p := q3.1)).eventually ((ev_cd (k :=
    2) (hX1.of_le (by norm_num))).and
    ((ev_cd (k := 2) (hY1.of_le (by norm_num))).and ((ev_cd (k := 2) (hX2.of_le (by norm_num))).and
    ((ev_cd (k := 2) (hY2.of_le (by norm_num))).and ((ev_cd (k := 2) (hX3.of_le (by norm_num))).and
      (ev_cd (k := 2) (hY3.of_le (by norm_num))))))))
  have hp2X := cd_p2 (n := 1) (q2 := q3.1) hX1 hX2 hX3
  have hp2Y := cd_p2 (n := 1) (q2 := q3.1) hY1 hY2 hY3
  have dX1 : DifferentiableAt ℝ X.xi (j2ToJ1 q3.1).1 := by
    rw [j2ToJ1_fst]; exact hX1.differentiableAt (by norm_num)
  have dY1 : DifferentiableAt ℝ Y.xi (j2ToJ1 q3.1).1 := by
    rw [j2ToJ1_fst]; exact hY1.differentiableAt (by norm_num)
  have dX2 : DifferentiableAt ℝ X.eta (j2ToJ1 q3.1).1 := by
    rw [j2ToJ1_fst]; exact hX2.differentiableAt (by norm_num)
  have dY2 : DifferentiableAt ℝ Y.eta (j2ToJ1 q3.1).1 := by
    rw [j2ToJ1_fst]; exact hY2.differentiableAt (by norm_num)
  exact ⟨step_add (hev.mono fun _ ⟨a,b,c,d,e,f⟩ ↦ prolongXX_add a b c d e f)
      totalDerivJ2X_congr_nhds
      (totalDerivJ2X_add (hp2X.1.differentiableAt one_ne_zero)
        (hp2Y.1.differentiableAt one_ne_zero))
      (totalDerivBaseX_add dX1 dY1) (totalDerivBaseX_add dX2 dY2),
    step_add (hev.mono fun _ ⟨a,b,c,d,e,f⟩ ↦ prolongXX_add a b c d e f) totalDerivJ2T_congr_nhds
      (totalDerivJ2T_add (hp2X.1.differentiableAt one_ne_zero)
        (hp2Y.1.differentiableAt one_ne_zero))
      (totalDerivBaseT_add dX1 dY1) (totalDerivBaseT_add dX2 dY2),
    step_add (hev.mono fun _ ⟨a,b,c,d,e,f⟩ ↦ prolongXT_add a b c d e f) totalDerivJ2T_congr_nhds
      (totalDerivJ2T_add (hp2X.2.1.differentiableAt one_ne_zero)
        (hp2Y.2.1.differentiableAt one_ne_zero))
      (totalDerivBaseT_add dX1 dY1) (totalDerivBaseT_add dX2 dY2),
    step_add (hev.mono fun _ ⟨a,b,c,d,e,f⟩ ↦ prolongTT_add a b c d e f) totalDerivJ2T_congr_nhds
      (totalDerivJ2T_add (hp2X.2.2.differentiableAt one_ne_zero)
        (hp2Y.2.2.differentiableAt one_ne_zero))
      (totalDerivBaseT_add dX1 dY1) (totalDerivBaseT_add dX2 dY2)⟩

private lemma add_p4_at {X Y : PointVectorField2D} {q4 : Jet4Pt2D}
    (hX1 : ContDiffAt ℝ 4 X.xi q4.1.1.1) (hX2 : ContDiffAt ℝ 4 X.eta q4.1.1.1)
    (hX3 : ContDiffAt ℝ 4 X.phi q4.1.1.1) (hY1 : ContDiffAt ℝ 4 Y.xi q4.1.1.1)
    (hY2 : ContDiffAt ℝ 4 Y.eta q4.1.1.1) (hY3 : ContDiffAt ℝ 4 Y.phi q4.1.1.1) :
    (X + Y).prolongXXXX q4 = X.prolongXXXX q4 + Y.prolongXXXX q4 ∧
    (X + Y).prolongXXXT q4 = X.prolongXXXT q4 + Y.prolongXXXT q4 ∧
    (X + Y).prolongXXTT q4 = X.prolongXXTT q4 + Y.prolongXXTT q4 ∧
    (X + Y).prolongXTTT q4 = X.prolongXTTT q4 + Y.prolongXTTT q4 ∧
    (X + Y).prolongTTTT q4 = X.prolongTTTT q4 + Y.prolongTTTT q4 := by
  have hev := (continuousAt_fst (p := q4.1)).fst.eventually ((ev_cd (k := 3)
    (hX1.of_le (by norm_num))).and ((ev_cd (k := 3) (hX2.of_le (by norm_num))).and
    ((ev_cd (k := 3) (hX3.of_le (by norm_num))).and ((ev_cd (k := 3) (hY1.of_le (by norm_num))).and
    ((ev_cd (k := 3) (hY2.of_le (by norm_num))).and (ev_cd (k := 3) (hY3.of_le (by norm_num))))))))
  have hp3X := cd_p3 (n := 1) (q3 := q4.1) hX1 hX2 hX3
  have hp3Y := cd_p3 (n := 1) (q3 := q4.1) hY1 hY2 hY3
  have dX1 : DifferentiableAt ℝ X.xi (j2ToJ1 q4.1.1).1 := by
    rw [j2ToJ1_fst]; exact hX1.differentiableAt (by norm_num)
  have dY1 : DifferentiableAt ℝ Y.xi (j2ToJ1 q4.1.1).1 := by
    rw [j2ToJ1_fst]; exact hY1.differentiableAt (by norm_num)
  have dX2 : DifferentiableAt ℝ X.eta (j2ToJ1 q4.1.1).1 := by
    rw [j2ToJ1_fst]; exact hX2.differentiableAt (by norm_num)
  have dY2 : DifferentiableAt ℝ Y.eta (j2ToJ1 q4.1.1).1 := by
    rw [j2ToJ1_fst]; exact hY2.differentiableAt (by norm_num)
  exact ⟨step_add (hev.mono fun _ ⟨a,b,c,d,e,f⟩ ↦ (add_p3_at a b c d e f).1)
      totalDerivJ3X_congr_nhds
      (totalDerivJ3X_add (hp3X.1.differentiableAt one_ne_zero)
        (hp3Y.1.differentiableAt one_ne_zero))
      (totalDerivBaseX_add dX1 dY1) (totalDerivBaseX_add dX2 dY2),
    step_add (hev.mono fun _ ⟨a,b,c,d,e,f⟩ ↦ (add_p3_at a b c d e f).1) totalDerivJ3T_congr_nhds
      (totalDerivJ3T_add (hp3X.1.differentiableAt one_ne_zero)
        (hp3Y.1.differentiableAt one_ne_zero))
      (totalDerivBaseT_add dX1 dY1) (totalDerivBaseT_add dX2 dY2),
    step_add (hev.mono fun _ ⟨a,b,c,d,e,f⟩ ↦ (add_p3_at a b c d e f).2.1) totalDerivJ3T_congr_nhds
      (totalDerivJ3T_add (hp3X.2.1.differentiableAt one_ne_zero)
        (hp3Y.2.1.differentiableAt one_ne_zero))
      (totalDerivBaseT_add dX1 dY1) (totalDerivBaseT_add dX2 dY2),
    step_add (hev.mono fun _ ⟨a,b,c,d,e,f⟩ ↦ (add_p3_at a b c d e f).2.2.1) totalDerivJ3T_congr_nhds
      (totalDerivJ3T_add (hp3X.2.2.1.differentiableAt one_ne_zero)
        (hp3Y.2.2.1.differentiableAt one_ne_zero))
      (totalDerivBaseT_add dX1 dY1) (totalDerivBaseT_add dX2 dY2),
    step_add (hev.mono fun _ ⟨a,b,c,d,e,f⟩ ↦ (add_p3_at a b c d e f).2.2.2) totalDerivJ3T_congr_nhds
      (totalDerivJ3T_add (hp3X.2.2.2.differentiableAt one_ne_zero)
        (hp3Y.2.2.2.differentiableAt one_ne_zero))
      (totalDerivBaseT_add dX1 dY1) (totalDerivBaseT_add dX2 dY2)⟩

/-- Left additivity of `prolong5EvolutionAction` on `C⁵` point vector fields. -/
theorem prolong5EvolutionAction_add_left {X Y : PointVectorField2D} {F : Jet5Pt2D → ℝ}
    {q5 : Jet5Pt2D} (hX1 : ContDiffAt ℝ 5 X.xi (j5ToJ1 q5).1)
    (hX2 : ContDiffAt ℝ 5 X.eta (j5ToJ1 q5).1) (hX3 : ContDiffAt ℝ 5 X.phi (j5ToJ1 q5).1)
    (hY1 : ContDiffAt ℝ 5 Y.xi (j5ToJ1 q5).1) (hY2 : ContDiffAt ℝ 5 Y.eta (j5ToJ1 q5).1)
    (hY3 : ContDiffAt ℝ 5 Y.phi (j5ToJ1 q5).1) :
    (X + Y).prolong5EvolutionAction F q5 =
      X.prolong5EvolutionAction F q5 + Y.prolong5EvolutionAction F q5 := by
  have hX1' : ContDiffAt ℝ 5 X.xi q5.1.1.1.1 := by rwa [j5ToJ1_fst] at hX1
  have hX2' : ContDiffAt ℝ 5 X.eta q5.1.1.1.1 := by rwa [j5ToJ1_fst] at hX2
  have hX3' : ContDiffAt ℝ 5 X.phi q5.1.1.1.1 := by rwa [j5ToJ1_fst] at hX3
  have hY1' : ContDiffAt ℝ 5 Y.xi q5.1.1.1.1 := by rwa [j5ToJ1_fst] at hY1
  have hY2' : ContDiffAt ℝ 5 Y.eta q5.1.1.1.1 := by rwa [j5ToJ1_fst] at hY2
  have hY3' : ContDiffAt ℝ 5 Y.phi q5.1.1.1.1 := by rwa [j5ToJ1_fst] at hY3
  have hev := (continuousAt_fst (p := q5.1)).fst.fst.eventually ((ev_cd (k := 4)
    (hX1'.of_le (by norm_num))).and ((ev_cd (k := 4) (hX2'.of_le (by norm_num))).and
    ((ev_cd (k := 4) (hX3'.of_le (by norm_num))).and ((ev_cd (k :=
      4) (hY1'.of_le (by norm_num))).and
    ((ev_cd (k := 4) (hY2'.of_le (by norm_num))).and (ev_cd (k :=
      4) (hY3'.of_le (by norm_num))))))))
  have hp4X := cd_p4 (q4 := q5.1) hX1' hX2' hX3'
  have hp4Y := cd_p4 (q4 := q5.1) hY1' hY2' hY3'
  have dX1 := hX1.differentiableAt (by norm_num); have dY1 := hY1.differentiableAt (by norm_num)
  have dX2 := hX2.differentiableAt (by norm_num); have dY2 := hY2.differentiableAt (by norm_num)
  have dX3 := hX3.differentiableAt (by norm_num); have dY3 := hY3.differentiableAt (by norm_num)
  have hp3 := add_p3_at (q3 := q5.1.1) (hX1'.of_le (by norm_num)) (hX2'.of_le (by norm_num))
    (hX3'.of_le (by norm_num)) (hY1'.of_le (by norm_num)) (hY2'.of_le (by norm_num))
    (hY3'.of_le (by norm_num))
  have hp4 := add_p4_at (q4 := q5.1) (hX1'.of_le (by norm_num)) (hX2'.of_le (by norm_num))
    (hX3'.of_le (by norm_num)) (hY1'.of_le (by norm_num)) (hY2'.of_le (by norm_num))
    (hY3'.of_le (by norm_num))
  have ha51 : (X + Y).prolongXXXXX q5 = X.prolongXXXXX q5 + Y.prolongXXXXX q5 :=
    step_add (hev.mono fun _ ⟨a,b,c,d,e,f⟩ ↦ (add_p4_at a b c d e f).1) totalDerivJ4X_congr_nhds
      (totalDerivJ4X_add hp4X.1 hp4Y.1) (totalDerivBaseX_add dX1 dY1) (totalDerivBaseX_add dX2 dY2)
  have ha52 : (X + Y).prolongXXXXT q5 = X.prolongXXXXT q5 + Y.prolongXXXXT q5 :=
    step_add (hev.mono fun _ ⟨a,b,c,d,e,f⟩ ↦ (add_p4_at a b c d e f).1) totalDerivJ4T_congr_nhds
      (totalDerivJ4T_add hp4X.1 hp4Y.1) (totalDerivBaseT_add dX1 dY1) (totalDerivBaseT_add dX2 dY2)
  have ha53 : (X + Y).prolongXXXTT q5 = X.prolongXXXTT q5 + Y.prolongXXXTT q5 :=
    step_add (hev.mono fun _ ⟨a,b,c,d,e,f⟩ ↦ (add_p4_at a b c d e f).2.1) totalDerivJ4T_congr_nhds
      (totalDerivJ4T_add hp4X.2.1 hp4Y.2.1) (totalDerivBaseT_add dX1 dY1)
      (totalDerivBaseT_add dX2 dY2)
  have ha54 : (X + Y).prolongXXTTT q5 = X.prolongXXTTT q5 + Y.prolongXXTTT q5 :=
    step_add (hev.mono fun _ ⟨a,b,c,d,e,f⟩ ↦ (add_p4_at a b c d e f).2.2.1) totalDerivJ4T_congr_nhds
      (totalDerivJ4T_add hp4X.2.2.1 hp4Y.2.2.1) (totalDerivBaseT_add dX1 dY1)
      (totalDerivBaseT_add dX2 dY2)
  have ha55 : (X + Y).prolongXTTTT q5 = X.prolongXTTTT q5 + Y.prolongXTTTT q5 :=
    step_add (hev.mono fun _ ⟨a,b,c,d,e,f⟩ ↦ (add_p4_at a b c d e f).2.2.2.1)
      totalDerivJ4T_congr_nhds (totalDerivJ4T_add hp4X.2.2.2.1 hp4Y.2.2.2.1)
      (totalDerivBaseT_add dX1 dY1) (totalDerivBaseT_add dX2 dY2)
  have ha56 : (X + Y).prolongTTTTT q5 = X.prolongTTTTT q5 + Y.prolongTTTTT q5 :=
    step_add (hev.mono fun _ ⟨a,b,c,d,e,f⟩ ↦ (add_p4_at a b c d e f).2.2.2.2)
      totalDerivJ4T_congr_nhds (totalDerivJ4T_add hp4X.2.2.2.2 hp4Y.2.2.2.2)
      (totalDerivBaseT_add dX1 dY1) (totalDerivBaseT_add dX2 dY2)
  rw [prolong5EvolutionAction_def, prolong5EvolutionAction_def, prolong5EvolutionAction_def,
    add_xi, add_eta, add_phi, prolongX_add dX1 dY1 dX2 dY2 dX3 dY3,
    prolongT_add dX1 dY1 dX2 dY2 dX3 dY3,
    prolongXX_add (hX1'.of_le (by norm_num)) (hY1'.of_le (by norm_num))
      (hX2'.of_le (by norm_num)) (hY2'.of_le (by norm_num))
      (hX3'.of_le (by norm_num)) (hY3'.of_le (by norm_num)),
    prolongXT_add (hX1'.of_le (by norm_num)) (hY1'.of_le (by norm_num))
      (hX2'.of_le (by norm_num)) (hY2'.of_le (by norm_num))
      (hX3'.of_le (by norm_num)) (hY3'.of_le (by norm_num)),
    prolongTT_add (hX1'.of_le (by norm_num)) (hY1'.of_le (by norm_num))
      (hX2'.of_le (by norm_num)) (hY2'.of_le (by norm_num))
      (hX3'.of_le (by norm_num)) (hY3'.of_le (by norm_num)),
    hp3.1, hp3.2.1, hp3.2.2.1, hp3.2.2.2, hp4.1, hp4.2.1, hp4.2.2.1, hp4.2.2.2.1, hp4.2.2.2.2,
    ha51, ha52, ha53, ha54, ha55, ha56]
  simp only [← Prod.mk_add_mk, map_add]
end Additivity5
end HigherProlongAPI
end PointVectorField2D

/-- Infinitesimal symmetry of a fifth-order PDE `F(j) = 0` on a jet locus `S ⊆ Jet5Pt2D`. -/
def IsFifthOrderEvolutionSymmetryOn (F : Jet5Pt2D → ℝ) (S : Set Jet5Pt2D)
    (V : PointVectorField2D) : Prop :=
  ∀ j ∈ S, F j = 0 → V.prolong5EvolutionAction F j = 0

lemma isFifthOrderEvolutionSymmetryOn_def (F : Jet5Pt2D → ℝ) (S : Set Jet5Pt2D)
    (V : PointVectorField2D) : IsFifthOrderEvolutionSymmetryOn F S V =
      (∀ j ∈ S, F j = 0 → V.prolong5EvolutionAction F j = 0) := by rfl

@[simp, grind =] lemma isFifthOrderEvolutionSymmetryOn_iff (F : Jet5Pt2D → ℝ) (S : Set Jet5Pt2D)
    (V : PointVectorField2D) : IsFifthOrderEvolutionSymmetryOn F S V ↔
      ∀ j ∈ S, F j = 0 → V.prolong5EvolutionAction F j = 0 := Iff.rfl

namespace IsFifthOrderEvolutionSymmetryOn
variable {F : Jet5Pt2D → ℝ} {S S' : Set Jet5Pt2D} {V W : PointVectorField2D}
lemma zero (F : Jet5Pt2D → ℝ) (S : Set Jet5Pt2D) :
    IsFifthOrderEvolutionSymmetryOn F S 0 := fun _ _ _ ↦ by simp

lemma smul (hV : IsFifthOrderEvolutionSymmetryOn F S V) (c : ℝ) :
    IsFifthOrderEvolutionSymmetryOn F S (c • V) := fun j hj hF ↦ by simp [hV j hj hF]

lemma neg (hV : IsFifthOrderEvolutionSymmetryOn F S V) :
    IsFifthOrderEvolutionSymmetryOn F S (-V) := by simpa only [neg_one_smul] using hV.smul (-1)

lemma mono (hV : IsFifthOrderEvolutionSymmetryOn F S V) (hS : S' ⊆ S) :
    IsFifthOrderEvolutionSymmetryOn F S' V := fun j hj hF ↦ hV j (hS hj) hF

lemma add (hV : IsFifthOrderEvolutionSymmetryOn F S V)
    (hW : IsFifthOrderEvolutionSymmetryOn F S W)
    (hV1 : ∀ j ∈ S, ContDiffAt ℝ 5 V.xi (j5ToJ1 j).1)
    (hV2 : ∀ j ∈ S, ContDiffAt ℝ 5 V.eta (j5ToJ1 j).1)
    (hV3 : ∀ j ∈ S, ContDiffAt ℝ 5 V.phi (j5ToJ1 j).1)
    (hW1 : ∀ j ∈ S, ContDiffAt ℝ 5 W.xi (j5ToJ1 j).1)
    (hW2 : ∀ j ∈ S, ContDiffAt ℝ 5 W.eta (j5ToJ1 j).1)
    (hW3 : ∀ j ∈ S, ContDiffAt ℝ 5 W.phi (j5ToJ1 j).1) :
    IsFifthOrderEvolutionSymmetryOn F S (V + W) := fun j hj hF ↦ by
  rw [PointVectorField2D.prolong5EvolutionAction_add_left (hV1 j hj) (hV2 j hj) (hV3 j hj)
    (hW1 j hj) (hW2 j hj) (hW3 j hj), hV j hj hF, hW j hj hF, add_zero]
end IsFifthOrderEvolutionSymmetryOn

/-! ### 5. Lie algebra adjoint operator and exponential adjoint action -/

namespace PointVectorField2D

/-- Lie algebra adjoint operator `ad_V(W) = [V, W]`. -/
noncomputable def ad (V W : PointVectorField2D) : PointVectorField2D := V.lieBracket W

/-- Exponential adjoint action `Ad(exp(ε V))(W) = ∑_{k=0}^∞ (ε^k / k!) ad_V^k(W)`. -/
noncomputable def adjointAction (ε : ℝ) (V W : PointVectorField2D) : PointVectorField2D where
  xi p := ∑' k : ℕ, (ε ^ k / (k.factorial : ℝ)) * (V.ad^[k] W).xi p
  eta p := ∑' k : ℕ, (ε ^ k / (k.factorial : ℝ)) * (V.ad^[k] W).eta p
  phi p := ∑' k : ℕ, (ε ^ k / (k.factorial : ℝ)) * (V.ad^[k] W).phi p

section AdjointAPI
variable (ε c : ℝ) (V W : PointVectorField2D)

lemma ad_def : V.ad W = V.lieBracket W := by rfl

@[simp] lemma ad_self : V.ad V = 0 := lieBracket_self V

@[simp] lemma ad_zero_left : (0 : PointVectorField2D).ad W = 0 := lieBracket_zero_left W

@[simp] lemma ad_zero_right : V.ad 0 = 0 := lieBracket_zero_right V

@[simp] lemma ad_smul_left : (c • V).ad W = c • V.ad W := lieBracket_smul_left c V W

@[simp] lemma ad_smul_right : V.ad (c • W) = c • V.ad W := lieBracket_smul_right c V W

lemma ad_skew : V.ad W = -(W.ad V) := lieBracket_skew V W

private lemma ad_iter_zero_right (V : PointVectorField2D) (k : ℕ) : V.ad^[k] 0 = 0 := by
  induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih, ad_zero_right]

private lemma adj_ext_single {ε : ℝ} {V W : PointVectorField2D}
    (h : ∀ k, k ≠ 0 → (ε ^ k / (k.factorial : ℝ)) • (V.ad^[k] W) = 0) :
    V.adjointAction ε W = W := by
  ext p
  · change (∑' k : ℕ, (ε ^ k / (k.factorial : ℝ)) * (V.ad^[k] W).xi p) = W.xi p
    rw [tsum_eq_single 0 fun k hk ↦ by
      have h0 := congrArg (fun Z : PointVectorField2D ↦ Z.xi p) (h k hk)
      simpa using h0]; simp
  · change (∑' k : ℕ, (ε ^ k / (k.factorial : ℝ)) * (V.ad^[k] W).eta p) = W.eta p
    rw [tsum_eq_single 0 fun k hk ↦ by
      have h0 := congrArg (fun Z : PointVectorField2D ↦ Z.eta p) (h k hk)
      simpa using h0]; simp
  · change (∑' k : ℕ, (ε ^ k / (k.factorial : ℝ)) * (V.ad^[k] W).phi p) = W.phi p
    rw [tsum_eq_single 0 fun k hk ↦ by
      have h0 := congrArg (fun Z : PointVectorField2D ↦ Z.phi p) (h k hk)
      simpa using h0]; simp

@[simp] lemma adjointAction_zero : V.adjointAction 0 W = W :=
  adj_ext_single fun k hk ↦ by simp [zero_pow hk]

/-- If `[V, W] = 0`, then `Ad(exp(ε V))(W) = W`. -/
theorem adjointAction_of_lieBracket_eq_zero {V W : PointVectorField2D}
    (h : V.lieBracket W = 0) : V.adjointAction ε W = W :=
  adj_ext_single fun k hk ↦ by
    obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
    rw [Function.iterate_succ_apply, ad_def, h, ad_iter_zero_right, smul_zero]

/-- If `[V, [V, W]] = 0`, then `Ad(exp(ε V))(W) = W + ε • [V, W]`. -/
theorem adjointAction_of_ad_sq_eq_zero {V W : PointVectorField2D}
    (h : V.lieBracket (V.lieBracket W) = 0) :
    V.adjointAction ε W = W + ε • V.lieBracket W := by
  have hk0 : ∀ k, k ∉ ({0, 1} : Finset ℕ) → V.ad^[k] W = 0 := fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ad_def, ad_def, h,
      ad_iter_zero_right]
  ext p
  · change (∑' k : ℕ, (ε ^ k / (k.factorial : ℝ)) * (V.ad^[k] W).xi p) =
      W.xi p + ε * (V.lieBracket W).xi p
    rw [tsum_eq_sum (s := {0, 1}) (fun k hk ↦ by rw [hk0 k hk]; simp)]; simp [ad_def]
  · change (∑' k : ℕ, (ε ^ k / (k.factorial : ℝ)) * (V.ad^[k] W).eta p) =
      W.eta p + ε * (V.lieBracket W).eta p
    rw [tsum_eq_sum (s := {0, 1}) (fun k hk ↦ by rw [hk0 k hk]; simp)]; simp [ad_def]
  · change (∑' k : ℕ, (ε ^ k / (k.factorial : ℝ)) * (V.ad^[k] W).phi p) =
      W.phi p + ε * (V.lieBracket W).phi p
    rw [tsum_eq_sum (s := {0, 1}) (fun k hk ↦ by rw [hk0 k hk]; simp)]; simp [ad_def]

/-- If `[V, W] = c • W`, then `Ad(exp(ε V))(W) = exp(ε c) • W`. -/
theorem adjointAction_of_ad_eq_smul {V W : PointVectorField2D} {c : ℝ}
    (h : V.lieBracket W = c • W) : V.adjointAction ε W = Real.exp (ε * c) • W := by
  have hiter : ∀ k : ℕ, V.ad^[k] W = c ^ k • W := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, ad_smul_right, ad_def, h, smul_smul, pow_succ]
  have hexp : ∀ a : ℝ, (∑' k : ℕ, (ε ^ k / (k.factorial : ℝ)) * (c ^ k * a)) =
      Real.exp (ε * c) * a := fun a ↦ by
    have hfun : (fun k : ℕ ↦ (ε ^ k / (k.factorial : ℝ)) * (c ^ k * a)) =
        fun k ↦ ((ε * c) ^ k / (k.factorial : ℝ)) * a := funext fun k ↦ by rw [mul_pow]; ring
    rw [hfun, tsum_mul_right, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  ext p
  · change (∑' k : ℕ, (ε ^ k / (k.factorial : ℝ)) * (V.ad^[k] W).xi p) = Real.exp (ε * c) * W.xi p
    simp_rw [hiter, smul_xi]; exact hexp (W.xi p)
  · change (∑' k : ℕ, (ε ^ k / (k.factorial : ℝ)) * (V.ad^[k] W).eta p) =
      Real.exp (ε * c) * W.eta p
    simp_rw [hiter, smul_eta]; exact hexp (W.eta p)
  · change (∑' k : ℕ, (ε ^ k / (k.factorial : ℝ)) * (V.ad^[k] W).phi p) =
      Real.exp (ε * c) * W.phi p
    simp_rw [hiter, smul_phi]; exact hexp (W.phi p)
end AdjointAPI
end PointVectorField2D

/-! ### 6. Concrete non-degenerate positive and negative witnesses -/

section Witnesses
private lemma prolong5_dispersive5 (X : PointVectorField2D) (q5 : Jet5Pt2D) :
    X.prolong5EvolutionAction (fun j : Jet5Pt2D ↦ (j5ToJ1 j).2.2 + j.2.1) q5 =
      X.prolongT (j5ToJ1 q5) + X.prolongXXXXX q5 := by
  have hfun : (fun j : Jet5Pt2D ↦ (j5ToJ1 j).2.2 + j.2.1) =
      fun j : Jet5Pt2D ↦ j.1.1.1.2.1.2 + j.2.1 := funext fun j ↦ by rw [j5ToJ1_snd]
  have hd := (((hasFDerivAt_fst (𝕜 := ℝ) (p := q5)).fst.fst).snd.fst.snd).fun_add
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := q5)).fst)
  rw [PointVectorField2D.prolong5EvolutionAction_def, hfun, hd.fderiv]; rfl

/-- Positive 5th-order symmetry witness: `x ∂_x + 5 t ∂_t` is a non-zero symmetry of the
fifth-order linear dispersive equation `u_t + u_{xxxxx} = 0`. -/
theorem isFifthOrderEvolutionSymmetryOn_dispersive5_scaling :
    PointVectorField2D.scaleX + (5 : ℝ) • PointVectorField2D.scaleT ≠ 0 ∧
    IsFifthOrderEvolutionSymmetryOn (fun j : Jet5Pt2D ↦ (j5ToJ1 j).2.2 + j.2.1) Set.univ
      (PointVectorField2D.scaleX + (5 : ℝ) • PointVectorField2D.scaleT) := by
  refine ⟨fun h ↦ ?_, fun j _ hj ↦ ?_⟩
  · have h0 := congrArg (fun X : PointVectorField2D ↦ X.xi (1, 0, 0)) h; simp at h0
  · rw [PointVectorField2D.prolong5EvolutionAction_add_left
        ((funext PointVectorField2D.scaleX_xi).symm ▸ contDiffAt_fst)
        ((funext PointVectorField2D.scaleX_eta).symm ▸ contDiffAt_const)
        ((funext PointVectorField2D.scaleX_phi).symm ▸ contDiffAt_const)
        ((funext fun _ ↦ by simp : ((5 : ℝ) • PointVectorField2D.scaleT).xi =
          fun _ ↦ 0).symm ▸ contDiffAt_const)
        ((funext fun _ ↦ by simp : ((5 : ℝ) • PointVectorField2D.scaleT).eta =
          fun q ↦ 5 * q.2.1).symm ▸ contDiffAt_const.mul contDiffAt_snd.fst)
        ((funext fun _ ↦ by simp : ((5 : ℝ) • PointVectorField2D.scaleT).phi =
          fun _ ↦ 0).symm ▸ contDiffAt_const),
      PointVectorField2D.prolong5EvolutionAction_smul_left, prolong5_dispersive5,
      prolong5_dispersive5]
    simp [j5ToJ1_snd] at hj ⊢; linear_combination -5 * hj

/-- Negative 5th-order symmetry witness: pure spatial scaling `x ∂_x` is not a symmetry of
`u_t + u_{xxxxx} = 0`. -/
theorem not_isFifthOrderEvolutionSymmetryOn_dispersive5_scaleX :
    ¬ IsFifthOrderEvolutionSymmetryOn (fun j : Jet5Pt2D ↦ (j5ToJ1 j).2.2 + j.2.1) Set.univ
      PointVectorField2D.scaleX := by
  intro h
  let j0 : Jet5Pt2D := ((((((0, 0, 0), (0, -1), (0, 0, 0)), (0, 0, 0, 0)),
    (0, 0, 0, 0, 0)), (1, 0, 0, 0, 0, 0)))
  have h0 := h j0 (Set.mem_univ _) (by simp [j0])
  rw [prolong5_dispersive5] at h0; simp [j0] at h0

/-- Non-trivial adjoint witness: `[x ∂_x, ∂_x] = -∂_x ≠ 0` and
`Ad(exp(ε x ∂_x))(∂_x) = exp(-ε) ∂_x ≠ ∂_x` for every `ε ≠ 0`. -/
theorem adjointAction_scaleX_transX_witness {ε : ℝ} (hε : ε ≠ 0) :
    PointVectorField2D.scaleX.lieBracket PointVectorField2D.transX ≠ 0 ∧
    PointVectorField2D.scaleX.adjointAction ε PointVectorField2D.transX =
      Real.exp (-ε) • PointVectorField2D.transX ∧
    PointVectorField2D.scaleX.adjointAction ε PointVectorField2D.transX ≠
      PointVectorField2D.transX := by
  have hbr : PointVectorField2D.scaleX.lieBracket PointVectorField2D.transX =
      (-1 : ℝ) • PointVectorField2D.transX := by
    rw [lieBracket_scaleX_transX, neg_one_smul]
  have hadj : PointVectorField2D.scaleX.adjointAction ε PointVectorField2D.transX =
      Real.exp (-ε) • PointVectorField2D.transX := by
    simpa [mul_neg_one] using PointVectorField2D.adjointAction_of_ad_eq_smul ε hbr
  refine ⟨fun h ↦ ?_, hadj, fun h ↦ ?_⟩
  · have h0 := congrArg (fun X : PointVectorField2D ↦ X.xi (0, 0, 0)) h
    rw [lieBracket_scaleX_transX] at h0; simp at h0
  · have h0 := congrArg (fun X : PointVectorField2D ↦ X.xi (0, 0, 0)) (hadj.symm.trans h)
    simp only [PointVectorField2D.smul_xi, PointVectorField2D.transX_xi, mul_one,
      Real.exp_eq_one_iff, neg_eq_zero] at h0
    exact hε h0

/-- Commutative adjoint witness: `[∂_x, ∂_t] = 0` and `Ad(exp(ε ∂_x))(∂_t) = ∂_t`. -/
theorem adjointAction_transX_transT_witness (ε : ℝ) :
    PointVectorField2D.transX.lieBracket PointVectorField2D.transT = 0 ∧
    PointVectorField2D.transX.adjointAction ε PointVectorField2D.transT =
      PointVectorField2D.transT :=
  ⟨lieBracket_transX_transT,
    PointVectorField2D.adjointAction_of_lieBracket_eq_zero ε lieBracket_transX_transT⟩
end Witnesses

end EvolutionSymmetry
