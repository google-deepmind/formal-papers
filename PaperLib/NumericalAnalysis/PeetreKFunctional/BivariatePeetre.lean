module

public import PaperLib.NumericalAnalysis.PeetreKFunctional.BivariateModulus
public import PaperLib.NumericalAnalysis.PeetreKFunctional.DeVoreLorentz
public import Mathlib.Analysis.Calculus.FDeriv.Prod

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bivariate $C^2([0, 1]^2)$ Norm, Peetre $K_2$-Functional, and Taylor Remainder Bounds

Bivariate $C^2([0, 1]^2)$ partial derivatives and norm, Peetre's second-order $K$-functional
$K_2(f, \delta)$ on `C(unitInterval × unitInterval, ℝ)`, and bivariate quadratic Taylor
remainder estimates (global $C^2$ and local Peano remainder):

- `ContinuousMap.unitSquare`, `ContinuousMap.restrictUnitSquare`: canonical unit square
  $I^2 = [0, 1] \times [0, 1] \subseteq \mathbb{R}^2$ and continuous restriction.
- `ContinuousMap.bivariatePartialX`, `ContinuousMap.bivariatePartialY`,
  `ContinuousMap.bivariatePartialXX`, `ContinuousMap.bivariatePartialXY`,
  `ContinuousMap.bivariatePartialYY`, `ContinuousMap.bivariateC2Norm`,
  `ContinuousMap.bivariatePeetreK2Functional`: partial derivatives within $I^2$, full $C^2(I^2)$
  norm, and Peetre $K_2$-functional.
- `ContinuousMap.abs_sub_bivariateTaylor_le`,
  `ContinuousMap.abs_sub_bivariateTaylor_peano_le`: bivariate quadratic Taylor remainder bounds
  on $I^2$.

## Main declarations

- `ContinuousMap.unitSquare`, `ContinuousMap.restrictUnitSquare`,
  `ContinuousMap.bivariatePartialX`, `ContinuousMap.bivariatePartialY`,
  `ContinuousMap.bivariatePartialXX`, `ContinuousMap.bivariatePartialXY`,
  `ContinuousMap.bivariatePartialYY`, `ContinuousMap.bivariateC2Norm`,
  `ContinuousMap.bivariatePeetreK2Functional`.
- `ContinuousMap.abs_sub_bivariateTaylor_le`,
  `ContinuousMap.abs_sub_bivariateTaylor_peano_le`.

## References

* Jaspreet Kaur, Meenu Goyal, Khursheed J. Ansari, *Fractional $\alpha$-Bernstein-Kantorovich
  operators of order $\beta$: A new construction and approximation results*, arXiv:2409.17594
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ContinuousMap

open Filter Topology

section BivariateC2AndPeetre

/-- The compact unit square $I^2 = [0, 1] \times [0, 1] \subseteq \mathbb{R} \times \mathbb{R}$. -/
def unitSquare : Set (ℝ × ℝ) :=
  (unitInterval : Set ℝ) ×ˢ (unitInterval : Set ℝ)

/-- Definitional unfolding of `ContinuousMap.unitSquare`. -/
lemma unitSquare_def :
    unitSquare = (unitInterval : Set ℝ) ×ˢ (unitInterval : Set ℝ) := rfl

/-- `ContinuousMap.unitSquare` has unique derivatives everywhere. -/
lemma uniqueDiffOn_unitSquare : UniqueDiffOn ℝ unitSquare :=
  uniqueDiffOn_convex ((convex_Icc 0 1).prod (convex_Icc 0 1))
    ⟨(1 / 2, 1 / 2), by
      rw [unitSquare_def, interior_prod_eq, interior_Icc]
      constructor <;> norm_num⟩

/-- Restriction of a continuous function on `unitSquare` to
`C(unitInterval × unitInterval, ℝ)`. -/
def restrictUnitSquare (g : ℝ × ℝ → ℝ) (hg : ContinuousOn g unitSquare) :
    C(unitInterval × unitInterval, ℝ) :=
  ⟨fun p ↦ g (p.1, p.2),
    hg.comp_continuous (continuous_subtypeVal.prodMap continuous_subtypeVal)
      fun p ↦ ⟨p.1.property, p.2.property⟩⟩

/-- Definitional unfolding of `ContinuousMap.restrictUnitSquare`. -/
lemma restrictUnitSquare_def (g : ℝ × ℝ → ℝ) (hg : ContinuousOn g unitSquare) :
    restrictUnitSquare g hg =
      ⟨fun p ↦ g (p.1, p.2),
        hg.comp_continuous (continuous_subtypeVal.prodMap continuous_subtypeVal)
          fun p ↦ ⟨p.1.property, p.2.property⟩⟩ := rfl

/-- Pointwise evaluation of `ContinuousMap.restrictUnitSquare`. -/
@[simp, grind =]
lemma restrictUnitSquare_apply (g : ℝ × ℝ → ℝ) (hg : ContinuousOn g unitSquare)
    (p : unitInterval × unitInterval) :
    restrictUnitSquare g hg p = g (p.1, p.2) := rfl

/-- First partial derivative $\partial_x g$ within `unitSquare`. -/
noncomputable def bivariatePartialX (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderivWithin ℝ g unitSquare p (1, 0)

/-- Definitional unfolding of `ContinuousMap.bivariatePartialX`. -/
lemma bivariatePartialX_def (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    bivariatePartialX g p = fderivWithin ℝ g unitSquare p (1, 0) := rfl

/-- First partial derivative $\partial_y g$ within `unitSquare`. -/
noncomputable def bivariatePartialY (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderivWithin ℝ g unitSquare p (0, 1)

/-- Definitional unfolding of `ContinuousMap.bivariatePartialY`. -/
lemma bivariatePartialY_def (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    bivariatePartialY g p = fderivWithin ℝ g unitSquare p (0, 1) := rfl

/-- Pure second partial derivative $\partial_{xx} g$ within `unitSquare`. -/
noncomputable def bivariatePartialXX (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderivWithin ℝ (bivariatePartialX g) unitSquare p (1, 0)

/-- Definitional unfolding of `ContinuousMap.bivariatePartialXX`. -/
lemma bivariatePartialXX_def (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    bivariatePartialXX g p = fderivWithin ℝ (bivariatePartialX g) unitSquare p (1, 0) := rfl

/-- Mixed second partial derivative $\partial_{xy} g$ within `unitSquare`. -/
noncomputable def bivariatePartialXY (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderivWithin ℝ (bivariatePartialX g) unitSquare p (0, 1)

/-- Definitional unfolding of `ContinuousMap.bivariatePartialXY`. -/
lemma bivariatePartialXY_def (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    bivariatePartialXY g p = fderivWithin ℝ (bivariatePartialX g) unitSquare p (0, 1) := rfl

/-- Pure second partial derivative $\partial_{yy} g$ within `unitSquare`. -/
noncomputable def bivariatePartialYY (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderivWithin ℝ (bivariatePartialY g) unitSquare p (0, 1)

/-- Definitional unfolding of `ContinuousMap.bivariatePartialYY`. -/
lemma bivariatePartialYY_def (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    bivariatePartialYY g p = fderivWithin ℝ (bivariatePartialY g) unitSquare p (0, 1) := rfl

/-- $C^1$ regularity of $\partial_x g$ on `unitSquare` when $g \in C^2(I^2)$. -/
lemma contDiffOn_bivariatePartialX {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 2 g unitSquare) :
    ContDiffOn ℝ 1 (bivariatePartialX g) unitSquare :=
  (hg.fderivWithin uniqueDiffOn_unitSquare (m := 1) le_rfl).clm_apply contDiffOn_const

/-- $C^1$ regularity of $\partial_y g$ on `unitSquare` when $g \in C^2(I^2)$. -/
lemma contDiffOn_bivariatePartialY {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 2 g unitSquare) :
    ContDiffOn ℝ 1 (bivariatePartialY g) unitSquare :=
  (hg.fderivWithin uniqueDiffOn_unitSquare (m := 1) le_rfl).clm_apply contDiffOn_const

/-- Continuity of $\partial_x g$ on `unitSquare` when $g \in C^2(I^2)$. -/
lemma continuousOn_bivariatePartialX {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 2 g unitSquare) :
    ContinuousOn (bivariatePartialX g) unitSquare :=
  (contDiffOn_bivariatePartialX hg).continuousOn

/-- Continuity of $\partial_y g$ on `unitSquare` when $g \in C^2(I^2)$. -/
lemma continuousOn_bivariatePartialY {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 2 g unitSquare) :
    ContinuousOn (bivariatePartialY g) unitSquare :=
  (contDiffOn_bivariatePartialY hg).continuousOn

/-- Continuity of $\partial_{xx} g$ on `unitSquare` when $g \in C^2(I^2)$. -/
lemma continuousOn_bivariatePartialXX {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 2 g unitSquare) :
    ContinuousOn (bivariatePartialXX g) unitSquare :=
  (((contDiffOn_bivariatePartialX hg).fderivWithin
    uniqueDiffOn_unitSquare (m := 0) le_rfl).clm_apply contDiffOn_const).continuousOn

/-- Continuity of $\partial_{xy} g$ on `unitSquare` when $g \in C^2(I^2)$. -/
lemma continuousOn_bivariatePartialXY {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 2 g unitSquare) :
    ContinuousOn (bivariatePartialXY g) unitSquare :=
  (((contDiffOn_bivariatePartialX hg).fderivWithin
    uniqueDiffOn_unitSquare (m := 0) le_rfl).clm_apply contDiffOn_const).continuousOn

/-- Continuity of $\partial_{yy} g$ on `unitSquare` when $g \in C^2(I^2)$. -/
lemma continuousOn_bivariatePartialYY {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 2 g unitSquare) :
    ContinuousOn (bivariatePartialYY g) unitSquare :=
  (((contDiffOn_bivariatePartialY hg).fderivWithin
    uniqueDiffOn_unitSquare (m := 0) le_rfl).clm_apply contDiffOn_const).continuousOn

/-- Bivariate $C^2(I^2)$ norm
$$\|g\|_{C^2(I^2)} = \|g\|_{C(I^2)} + \|\partial_x g\|_{C(I^2)} + \|\partial_y g\|_{C(I^2)} +
\|\partial_{xx} g\|_{C(I^2)} + \|\partial_{xy} g\|_{C(I^2)} + \|\partial_{yy} g\|_{C(I^2)}.$$ -/
noncomputable def bivariateC2Norm (g : ℝ × ℝ → ℝ) (hg : ContDiffOn ℝ 2 g unitSquare) : ℝ :=
  ‖restrictUnitSquare g hg.continuousOn‖ +
    ‖restrictUnitSquare (bivariatePartialX g) (continuousOn_bivariatePartialX hg)‖ +
    ‖restrictUnitSquare (bivariatePartialY g) (continuousOn_bivariatePartialY hg)‖ +
    ‖restrictUnitSquare (bivariatePartialXX g) (continuousOn_bivariatePartialXX hg)‖ +
    ‖restrictUnitSquare (bivariatePartialXY g) (continuousOn_bivariatePartialXY hg)‖ +
    ‖restrictUnitSquare (bivariatePartialYY g) (continuousOn_bivariatePartialYY hg)‖

/-- Definitional unfolding of `ContinuousMap.bivariateC2Norm`. -/
lemma bivariateC2Norm_def (g : ℝ × ℝ → ℝ) (hg : ContDiffOn ℝ 2 g unitSquare) :
    bivariateC2Norm g hg =
      ‖restrictUnitSquare g hg.continuousOn‖ +
        ‖restrictUnitSquare (bivariatePartialX g) (continuousOn_bivariatePartialX hg)‖ +
        ‖restrictUnitSquare (bivariatePartialY g) (continuousOn_bivariatePartialY hg)‖ +
        ‖restrictUnitSquare (bivariatePartialXX g) (continuousOn_bivariatePartialXX hg)‖ +
        ‖restrictUnitSquare (bivariatePartialXY g) (continuousOn_bivariatePartialXY hg)‖ +
        ‖restrictUnitSquare (bivariatePartialYY g) (continuousOn_bivariatePartialYY hg)‖ := rfl

/-- Nonnegativity $0 \le \|g\|_{C^2(I^2)}$. -/
theorem bivariateC2Norm_nonneg (g : ℝ × ℝ → ℝ) (hg : ContDiffOn ℝ 2 g unitSquare) :
    0 ≤ bivariateC2Norm g hg := by
  rw [bivariateC2Norm_def]
  positivity

/-- Vanishing of `bivariateC2Norm` on the zero function. -/
@[simp, grind =]
theorem bivariateC2Norm_zero :
    bivariateC2Norm (0 : ℝ × ℝ → ℝ) contDiffOn_const = 0 := by
  let hg0 : ContDiffOn ℝ 2 (0 : ℝ × ℝ → ℝ) unitSquare := contDiffOn_const
  change bivariateC2Norm (0 : ℝ × ℝ → ℝ) hg0 = 0
  rw [bivariateC2Norm_def]
  have hx : restrictUnitSquare (bivariatePartialX 0)
      (continuousOn_bivariatePartialX hg0) = 0 := by
    ext p; simp [bivariatePartialX]
  have hy : restrictUnitSquare (bivariatePartialY 0)
      (continuousOn_bivariatePartialY hg0) = 0 := by
    ext p; simp [bivariatePartialY]
  have hxx : restrictUnitSquare (bivariatePartialXX 0)
      (continuousOn_bivariatePartialXX hg0) = 0 := by
    ext p
    have hmap : bivariatePartialX 0 = 0 := by ext q; simp [bivariatePartialX]
    simp [bivariatePartialXX, hmap]
  have hxy : restrictUnitSquare (bivariatePartialXY 0)
      (continuousOn_bivariatePartialXY hg0) = 0 := by
    ext p
    have hmap : bivariatePartialX 0 = 0 := by ext q; simp [bivariatePartialX]
    simp [bivariatePartialXY, hmap]
  have hyy : restrictUnitSquare (bivariatePartialYY 0)
      (continuousOn_bivariatePartialYY hg0) = 0 := by
    ext p
    have hmap : bivariatePartialY 0 = 0 := by ext q; simp [bivariatePartialY]
    simp [bivariatePartialYY, hmap]
  have h0 : restrictUnitSquare (0 : ℝ × ℝ → ℝ) hg0.continuousOn = 0 := rfl
  rw [h0, hx, hy, hxx, hxy, hyy]
  simp

private lemma norm_restrict_le_bivariateC2Norm (g : ℝ × ℝ → ℝ) (hg : ContDiffOn ℝ 2 g unitSquare) :
    ‖restrictUnitSquare g hg.continuousOn‖ ≤ bivariateC2Norm g hg ∧
    ‖restrictUnitSquare (bivariatePartialX g) (continuousOn_bivariatePartialX hg)‖ ≤
      bivariateC2Norm g hg ∧
    ‖restrictUnitSquare (bivariatePartialY g) (continuousOn_bivariatePartialY hg)‖ ≤
      bivariateC2Norm g hg ∧
    ‖restrictUnitSquare (bivariatePartialXX g) (continuousOn_bivariatePartialXX hg)‖ ≤
      bivariateC2Norm g hg ∧
    ‖restrictUnitSquare (bivariatePartialXY g) (continuousOn_bivariatePartialXY hg)‖ ≤
      bivariateC2Norm g hg ∧
    ‖restrictUnitSquare (bivariatePartialYY g) (continuousOn_bivariatePartialYY hg)‖ ≤
      bivariateC2Norm g hg := by
  rw [bivariateC2Norm_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [
    norm_nonneg (restrictUnitSquare g hg.continuousOn),
    norm_nonneg (restrictUnitSquare (bivariatePartialX g) (continuousOn_bivariatePartialX hg)),
    norm_nonneg (restrictUnitSquare (bivariatePartialY g) (continuousOn_bivariatePartialY hg)),
    norm_nonneg (restrictUnitSquare (bivariatePartialXX g) (continuousOn_bivariatePartialXX hg)),
    norm_nonneg (restrictUnitSquare (bivariatePartialXY g) (continuousOn_bivariatePartialXY hg)),
    norm_nonneg (restrictUnitSquare (bivariatePartialYY g) (continuousOn_bivariatePartialYY hg))]

/-- Pointwise bound on $|g(p)|$ by $\|g\|_{C^2(I^2)}$ on $I^2$. -/
theorem abs_le_bivariateC2Norm {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 2 g unitSquare)
    {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    |g p| ≤ bivariateC2Norm g hg := by
  have h1 : |g p| ≤ ‖restrictUnitSquare g hg.continuousOn‖ := by
    simpa [Real.norm_eq_abs] using
      (restrictUnitSquare g hg.continuousOn).norm_coe_le_norm (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
  exact h1.trans (norm_restrict_le_bivariateC2Norm g hg).1

/-- Pointwise bound on $|\partial_x g(p)|$ by $\|g\|_{C^2(I^2)}$ on $I^2$. -/
theorem abs_bivariatePartialX_le_bivariateC2Norm {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g unitSquare) {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    |bivariatePartialX g p| ≤ bivariateC2Norm g hg := by
  have h1 : |bivariatePartialX g p| ≤
      ‖restrictUnitSquare (bivariatePartialX g) (continuousOn_bivariatePartialX hg)‖ := by
    simpa [Real.norm_eq_abs] using
      (restrictUnitSquare (bivariatePartialX g)
        (continuousOn_bivariatePartialX hg)).norm_coe_le_norm (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
  exact h1.trans (norm_restrict_le_bivariateC2Norm g hg).2.1

/-- Pointwise bound on $|\partial_y g(p)|$ by $\|g\|_{C^2(I^2)}$ on $I^2$. -/
theorem abs_bivariatePartialY_le_bivariateC2Norm {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g unitSquare) {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    |bivariatePartialY g p| ≤ bivariateC2Norm g hg := by
  have h1 : |bivariatePartialY g p| ≤
      ‖restrictUnitSquare (bivariatePartialY g) (continuousOn_bivariatePartialY hg)‖ := by
    simpa [Real.norm_eq_abs] using
      (restrictUnitSquare (bivariatePartialY g)
        (continuousOn_bivariatePartialY hg)).norm_coe_le_norm (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
  exact h1.trans (norm_restrict_le_bivariateC2Norm g hg).2.2.1

/-- Pointwise bound on $|\partial_{xx} g(p)|$ by $\|g\|_{C^2(I^2)}$ on $I^2$. -/
theorem abs_bivariatePartialXX_le_bivariateC2Norm {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g unitSquare) {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    |bivariatePartialXX g p| ≤ bivariateC2Norm g hg := by
  have h1 : |bivariatePartialXX g p| ≤
      ‖restrictUnitSquare (bivariatePartialXX g) (continuousOn_bivariatePartialXX hg)‖ := by
    simpa [Real.norm_eq_abs] using
      (restrictUnitSquare (bivariatePartialXX g)
        (continuousOn_bivariatePartialXX hg)).norm_coe_le_norm (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
  exact h1.trans (norm_restrict_le_bivariateC2Norm g hg).2.2.2.1

/-- Pointwise bound on $|\partial_{xy} g(p)|$ by $\|g\|_{C^2(I^2)}$ on $I^2$. -/
theorem abs_bivariatePartialXY_le_bivariateC2Norm {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g unitSquare) {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    |bivariatePartialXY g p| ≤ bivariateC2Norm g hg := by
  have h1 : |bivariatePartialXY g p| ≤
      ‖restrictUnitSquare (bivariatePartialXY g) (continuousOn_bivariatePartialXY hg)‖ := by
    simpa [Real.norm_eq_abs] using
      (restrictUnitSquare (bivariatePartialXY g)
        (continuousOn_bivariatePartialXY hg)).norm_coe_le_norm (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
  exact h1.trans (norm_restrict_le_bivariateC2Norm g hg).2.2.2.2.1

/-- Pointwise bound on $|\partial_{yy} g(p)|$ by $\|g\|_{C^2(I^2)}$ on $I^2$. -/
theorem abs_bivariatePartialYY_le_bivariateC2Norm {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g unitSquare) {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    |bivariatePartialYY g p| ≤ bivariateC2Norm g hg := by
  have h1 : |bivariatePartialYY g p| ≤
      ‖restrictUnitSquare (bivariatePartialYY g) (continuousOn_bivariatePartialYY hg)‖ := by
    simpa [Real.norm_eq_abs] using
      (restrictUnitSquare (bivariatePartialYY g)
        (continuousOn_bivariatePartialYY hg)).norm_coe_le_norm (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
  exact h1.trans (norm_restrict_le_bivariateC2Norm g hg).2.2.2.2.2

/-- Peetre's second-order $K$-functional on `C(unitInterval × unitInterval, ℝ)`:
$$K_2(f, \delta) = \inf \left\{ \|f - g\|_{C(I^2)} + \delta \|g\|_{C^2(I^2)} :
g \in C^2(I^2) \right\}.$$ -/
noncomputable def bivariatePeetreK2Functional
    (f : C(unitInterval × unitInterval, ℝ)) (δ : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ (g : ℝ × ℝ → ℝ) (hg : ContDiffOn ℝ 2 g unitSquare),
    r = ‖f - restrictUnitSquare g hg.continuousOn‖ + δ * bivariateC2Norm g hg}

/-- Definitional unfolding of `ContinuousMap.bivariatePeetreK2Functional`. -/
lemma bivariatePeetreK2Functional_def
    (f : C(unitInterval × unitInterval, ℝ)) (δ : ℝ) :
    f.bivariatePeetreK2Functional δ =
      sInf {r : ℝ | ∃ (g : ℝ × ℝ → ℝ) (hg : ContDiffOn ℝ 2 g unitSquare),
        r = ‖f - restrictUnitSquare g hg.continuousOn‖ + δ * bivariateC2Norm g hg} := rfl

private lemma nonempty_bivariatePeetreSet
    (f : C(unitInterval × unitInterval, ℝ)) (δ : ℝ) :
    {r : ℝ | ∃ (g : ℝ × ℝ → ℝ) (hg : ContDiffOn ℝ 2 g unitSquare),
      r = ‖f - restrictUnitSquare g hg.continuousOn‖ + δ * bivariateC2Norm g hg}.Nonempty :=
  ⟨_, 0, contDiffOn_const, rfl⟩

private lemma bddBelow_bivariatePeetreSet
    (f : C(unitInterval × unitInterval, ℝ)) {δ : ℝ} (hδ : 0 ≤ δ) :
    BddBelow {r : ℝ | ∃ (g : ℝ × ℝ → ℝ) (hg : ContDiffOn ℝ 2 g unitSquare),
      r = ‖f - restrictUnitSquare g hg.continuousOn‖ + δ * bivariateC2Norm g hg} := by
  refine ⟨0, ?_⟩
  rintro r ⟨g, hg, rfl⟩
  exact add_nonneg (norm_nonneg _) (mul_nonneg hδ (bivariateC2Norm_nonneg g hg))

/-- Nonnegativity $0 \le K_2(f, \delta)$ for $\delta \ge 0$. -/
theorem bivariatePeetreK2Functional_nonneg
    (f : C(unitInterval × unitInterval, ℝ)) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ f.bivariatePeetreK2Functional δ :=
  le_csInf (nonempty_bivariatePeetreSet f δ) fun _ ⟨g, hg, hr⟩ ↦
    hr ▸ add_nonneg (norm_nonneg _) (mul_nonneg hδ (bivariateC2Norm_nonneg g hg))

/-- Monotonicity of $K_2(f, \cdot)$ on $[0, \infty)$. -/
theorem bivariatePeetreK2Functional_mono
    (f : C(unitInterval × unitInterval, ℝ)) {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (h : δ₁ ≤ δ₂) :
    f.bivariatePeetreK2Functional δ₁ ≤ f.bivariatePeetreK2Functional δ₂ := by
  refine le_csInf (nonempty_bivariatePeetreSet f δ₂) ?_
  rintro r ⟨g, hg, rfl⟩
  refine (csInf_le (bddBelow_bivariatePeetreSet f hδ₁) ⟨g, hg, rfl⟩).trans ?_
  gcongr
  exact bivariateC2Norm_nonneg g hg

/-- On `unitSquare`, `fderivWithin` of a globally differentiable map agrees with `fderiv`. -/
lemma fderivWithin_unitSquare_eq_fderiv {G : ℝ × ℝ → ℝ}
    (hG : Differentiable ℝ G) {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    fderivWithin ℝ G unitSquare p = fderiv ℝ G p :=
  (hG p).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_unitSquare p hp)

/-- For globally $C^2$ maps, `bivariatePartial*` on `unitSquare` agree with global `fderiv`
partials. -/
lemma partial_eq_of_contDiff_two {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 2 G)
    {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    bivariatePartialX G p = fderiv ℝ G p (1, 0) ∧
    bivariatePartialY G p = fderiv ℝ G p (0, 1) ∧
    bivariatePartialXX G p = fderiv ℝ (fun q ↦ fderiv ℝ G q (1, 0)) p (1, 0) ∧
    bivariatePartialXY G p = fderiv ℝ (fun q ↦ fderiv ℝ G q (1, 0)) p (0, 1) ∧
    bivariatePartialYY G p = fderiv ℝ (fun q ↦ fderiv ℝ G q (0, 1)) p (0, 1) := by
  have h1 : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hfd : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right (m := 1) le_rfl
  have hdx_diff : Differentiable ℝ (fun q ↦ fderiv ℝ G q (1, 0)) :=
    (hfd.clm_apply contDiff_const).differentiable (by norm_num)
  have hdy_diff : Differentiable ℝ (fun q ↦ fderiv ℝ G q (0, 1)) :=
    (hfd.clm_apply contDiff_const).differentiable (by norm_num)
  have hx_eq : ∀ {q : ℝ × ℝ}, q ∈ unitSquare →
      bivariatePartialX G q = fderiv ℝ G q (1, 0) := fun hq ↦ by
    rw [bivariatePartialX_def, fderivWithin_unitSquare_eq_fderiv h1 hq]
  have hy_eq : ∀ {q : ℝ × ℝ}, q ∈ unitSquare →
      bivariatePartialY G q = fderiv ℝ G q (0, 1) := fun hq ↦ by
    rw [bivariatePartialY_def, fderivWithin_unitSquare_eq_fderiv h1 hq]
  refine ⟨hx_eq hp, hy_eq hp, ?_, ?_, ?_⟩
  · rw [bivariatePartialXX_def,
      fderivWithin_congr (fun q hq ↦ hx_eq hq) (hx_eq hp),
      fderivWithin_unitSquare_eq_fderiv hdx_diff hp]
  · rw [bivariatePartialXY_def,
      fderivWithin_congr (fun q hq ↦ hx_eq hq) (hx_eq hp),
      fderivWithin_unitSquare_eq_fderiv hdx_diff hp]
  · rw [bivariatePartialYY_def,
      fderivWithin_congr (fun q hq ↦ hy_eq hq) (hy_eq hp),
      fderivWithin_unitSquare_eq_fderiv hdy_diff hp]

/-- Upper bound for `bivariatePeetreK2Functional` from a globally $C^2$ test function
$G : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$. -/
theorem bivariatePeetreK2Functional_le_of_contDiff
    (f : C(unitInterval × unitInterval, ℝ)) {δ A B₀ B₁ B₂ : ℝ}
    (hδ : 0 ≤ δ) (hA : 0 ≤ A) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 2 G)
    (hfG : ∀ p : unitInterval × unitInterval, |f p - G (p.1, p.2)| ≤ A)
    (hG₀ : ∀ p : ℝ × ℝ, p ∈ unitSquare → |G p| ≤ B₀)
    (hG₁ : ∀ p : ℝ × ℝ, p ∈ unitSquare →
      |fderiv ℝ G p (1, 0)| ≤ B₁ ∧ |fderiv ℝ G p (0, 1)| ≤ B₁)
    (hG₂ : ∀ p : ℝ × ℝ, p ∈ unitSquare →
      |fderiv ℝ (fun q ↦ fderiv ℝ G q (1, 0)) p (1, 0)| ≤ B₂ ∧
      |fderiv ℝ (fun q ↦ fderiv ℝ G q (1, 0)) p (0, 1)| ≤ B₂ ∧
      |fderiv ℝ (fun q ↦ fderiv ℝ G q (0, 1)) p (0, 1)| ≤ B₂) :
    f.bivariatePeetreK2Functional δ ≤ A + δ * (B₀ + 2 * B₁ + 3 * B₂) := by
  refine (csInf_le (bddBelow_bivariatePeetreSet f hδ) ⟨G, hG.contDiffOn, rfl⟩).trans ?_
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ hδ)
  · rw [ContinuousMap.norm_le _ hA]
    intro p
    simpa [Real.norm_eq_abs] using hfG p
  · rw [bivariateC2Norm_def]
    have n0 : ‖restrictUnitSquare G hG.contDiffOn.continuousOn‖ ≤ B₀ := by
      rw [ContinuousMap.norm_le _ hB₀]
      intro p
      simpa [Real.norm_eq_abs] using hG₀ (p.1, p.2) ⟨p.1.property, p.2.property⟩
    have nx : ‖restrictUnitSquare (bivariatePartialX G)
        (continuousOn_bivariatePartialX hG.contDiffOn)‖ ≤ B₁ := by
      rw [ContinuousMap.norm_le _ hB₁]
      intro p
      rw [restrictUnitSquare_apply, Real.norm_eq_abs,
        (partial_eq_of_contDiff_two hG ⟨p.1.property, p.2.property⟩).1]
      exact (hG₁ (p.1, p.2) ⟨p.1.property, p.2.property⟩).1
    have ny : ‖restrictUnitSquare (bivariatePartialY G)
        (continuousOn_bivariatePartialY hG.contDiffOn)‖ ≤ B₁ := by
      rw [ContinuousMap.norm_le _ hB₁]
      intro p
      rw [restrictUnitSquare_apply, Real.norm_eq_abs,
        (partial_eq_of_contDiff_two hG ⟨p.1.property, p.2.property⟩).2.1]
      exact (hG₁ (p.1, p.2) ⟨p.1.property, p.2.property⟩).2
    have nxx : ‖restrictUnitSquare (bivariatePartialXX G)
        (continuousOn_bivariatePartialXX hG.contDiffOn)‖ ≤ B₂ := by
      rw [ContinuousMap.norm_le _ hB₂]
      intro p
      rw [restrictUnitSquare_apply, Real.norm_eq_abs,
        (partial_eq_of_contDiff_two hG ⟨p.1.property, p.2.property⟩).2.2.1]
      exact (hG₂ (p.1, p.2) ⟨p.1.property, p.2.property⟩).1
    have nxy : ‖restrictUnitSquare (bivariatePartialXY G)
        (continuousOn_bivariatePartialXY hG.contDiffOn)‖ ≤ B₂ := by
      rw [ContinuousMap.norm_le _ hB₂]
      intro p
      rw [restrictUnitSquare_apply, Real.norm_eq_abs,
        (partial_eq_of_contDiff_two hG ⟨p.1.property, p.2.property⟩).2.2.2.1]
      exact (hG₂ (p.1, p.2) ⟨p.1.property, p.2.property⟩).2.1
    have nyy : ‖restrictUnitSquare (bivariatePartialYY G)
        (continuousOn_bivariatePartialYY hG.contDiffOn)‖ ≤ B₂ := by
      rw [ContinuousMap.norm_le _ hB₂]
      intro p
      rw [restrictUnitSquare_apply, Real.norm_eq_abs,
        (partial_eq_of_contDiff_two hG ⟨p.1.property, p.2.property⟩).2.2.2.2]
      exact (hG₂ (p.1, p.2) ⟨p.1.property, p.2.property⟩).2.2
    linarith

private lemma fderivWithin_unitSquare_pair (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (dx dy : ℝ) :
    fderivWithin ℝ g unitSquare p (dx, dy) =
      dx * bivariatePartialX g p + dy * bivariatePartialY g p := by
  have hdecomp : (dx, dy) = dx • ((1 : ℝ), (0 : ℝ)) + dy • ((0 : ℝ), (1 : ℝ)) :=
    Prod.ext (by simp) (by simp)
  rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rfl

private lemma bivariatePartialYX_eq_XY {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 2 g unitSquare)
    {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    fderivWithin ℝ (bivariatePartialY g) unitSquare p (1, 0) = bivariatePartialXY g p := by
  have hclos : p ∈ closure (interior unitSquare) := by
    rw [unitSquare_def, interior_prod_eq, closure_prod_eq, interior_Icc, closure_Ioo zero_ne_one]
    exact hp
  have hsymm : IsSymmSndFDerivWithinAt ℝ g unitSquare p :=
    (hg p hp).isSymmSndFDerivWithinAt (n := 2) (by simp) uniqueDiffOn_unitSquare hclos hp
  have hfd_diff : DifferentiableWithinAt ℝ (fderivWithin ℝ g unitSquare) unitSquare p :=
    (hg.fderivWithin uniqueDiffOn_unitSquare (m := 1) le_rfl).differentiableOn
      one_ne_zero p hp
  have h1 : fderivWithin ℝ (bivariatePartialY g) unitSquare p (1, 0) =
      fderivWithin ℝ (fderivWithin ℝ g unitSquare) unitSquare p (1, 0) (0, 1) := by
    have hclm := fderivWithin_clm_apply (uniqueDiffOn_unitSquare p hp) hfd_diff
      (differentiableWithinAt_const ((0 : ℝ), (1 : ℝ)))
    have hmap : (fun q ↦ fderivWithin ℝ g unitSquare q (0, 1)) = bivariatePartialY g := rfl
    rw [← hmap, hclm]
    simp
  have h2 : bivariatePartialXY g p =
      fderivWithin ℝ (fderivWithin ℝ g unitSquare) unitSquare p (0, 1) (1, 0) := by
    have hclm := fderivWithin_clm_apply (uniqueDiffOn_unitSquare p hp) hfd_diff
      (differentiableWithinAt_const ((1 : ℝ), (0 : ℝ)))
    have hmap : (fun q ↦ fderivWithin ℝ g unitSquare q (1, 0)) = bivariatePartialX g := rfl
    rw [bivariatePartialXY_def, ← hmap, hclm]
    simp
  rw [h1, h2]
  exact hsymm (1, 0) (0, 1)

private lemma abs_sub_bivariateTaylor_of_bounds {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g unitSquare) (p q : unitInterval × unitInterval)
    {Bxx Bxy Byy : ℝ} (hBxx_nn : 0 ≤ Bxx) (hBxy_nn : 0 ≤ Bxy) (hByy_nn : 0 ≤ Byy)
    (hB : ∀ θ ∈ unitInterval,
      let r : ℝ × ℝ := ((1 - θ) * (q.1 : ℝ) + θ * (p.1 : ℝ),
        (1 - θ) * (q.2 : ℝ) + θ * (p.2 : ℝ))
      |bivariatePartialXX g r| ≤ Bxx ∧
      |bivariatePartialXY g r| ≤ Bxy ∧
      |bivariatePartialYY g r| ≤ Byy) :
    |g (p.1, p.2) - g (q.1, q.2) -
        bivariatePartialX g (q.1, q.2) * ((p.1 : ℝ) - (q.1 : ℝ)) -
        bivariatePartialY g (q.1, q.2) * ((p.2 : ℝ) - (q.2 : ℝ))| ≤
      (Bxx + Bxy + Byy) *
        (((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 + ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2) := by
  let dx : ℝ := (p.1 : ℝ) - (q.1 : ℝ)
  let dy : ℝ := (p.2 : ℝ) - (q.2 : ℝ)
  let γ : ℝ → ℝ × ℝ := fun θ ↦ ((1 - θ) * (q.1 : ℝ) + θ * (p.1 : ℝ),
    (1 - θ) * (q.2 : ℝ) + θ * (p.2 : ℝ))
  have hγ_mem : ∀ θ ∈ unitInterval, γ θ ∈ unitSquare := fun θ hθ ↦
    ⟨convex_Icc (0 : ℝ) 1 q.1.property p.1.property (sub_nonneg.mpr hθ.2) hθ.1 (by ring),
     convex_Icc (0 : ℝ) 1 q.2.property p.2.property (sub_nonneg.mpr hθ.2) hθ.1 (by ring)⟩
  have hγ_cont : ContDiff ℝ 2 γ := by fun_prop
  let φ : ℝ → ℝ := g ∘ γ
  have hφ : ContDiffOn ℝ 2 φ unitInterval := hg.comp hγ_cont.contDiffOn hγ_mem
  have hγ_deriv : ∀ θ : ℝ, HasDerivAt γ (dx, dy) θ := by
    intro θ
    have hx : HasDerivAt (fun θ : ℝ ↦ (1 - θ) * (q.1 : ℝ) + θ * (p.1 : ℝ)) dx θ := by
      have hd := (((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id θ)).mul_const
        (q.1 : ℝ) |>.add ((hasDerivAt_id θ).mul_const (p.1 : ℝ))).congr_deriv
        (show (0 - 1) * (q.1 : ℝ) + 1 * (p.1 : ℝ) = dx by dsimp [dx]; ring)
      exact hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp)
    have hy : HasDerivAt (fun θ : ℝ ↦ (1 - θ) * (q.2 : ℝ) + θ * (p.2 : ℝ)) dy θ := by
      have hd := (((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id θ)).mul_const
        (q.2 : ℝ) |>.add ((hasDerivAt_id θ).mul_const (p.2 : ℝ))).congr_deriv
        (show (0 - 1) * (q.2 : ℝ) + 1 * (p.2 : ℝ) = dy by dsimp [dy]; ring)
      exact hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp)
    exact hx.prodMk hy
  have hg_diff : DifferentiableOn ℝ g unitSquare := hg.differentiableOn (by norm_num)
  have hgx_diff : DifferentiableOn ℝ (bivariatePartialX g) unitSquare :=
    (contDiffOn_bivariatePartialX hg).differentiableOn one_ne_zero
  have hgy_diff : DifferentiableOn ℝ (bivariatePartialY g) unitSquare :=
    (contDiffOn_bivariatePartialY hg).differentiableOn one_ne_zero
  have hφ_deriv : ∀ θ ∈ unitInterval,
      HasDerivWithinAt φ (dx * bivariatePartialX g (γ θ) + dy * bivariatePartialY g (γ θ))
        unitInterval θ := by
    intro θ hθ
    have hcomp := (hg_diff (γ θ) (hγ_mem θ hθ)).hasFDerivWithinAt.comp_hasDerivWithinAt θ
      (hγ_deriv θ).hasDerivWithinAt hγ_mem
    rwa [fderivWithin_unitSquare_pair g (γ θ) dx dy] at hcomp
  have huI : UniqueDiffOn ℝ unitInterval := uniqueDiffOn_Icc zero_lt_one
  have hφ_derivWithin : ∀ θ ∈ unitInterval,
      derivWithin φ unitInterval θ =
        dx * bivariatePartialX g (γ θ) + dy * bivariatePartialY g (γ θ) :=
    fun θ hθ ↦ (hφ_deriv θ hθ).derivWithin (huI θ hθ)
  have htay := abs_sub_taylor_one_le_secondDeriv_norm hφ 0 1
  change |φ 1 - φ 0 - derivWithin φ unitInterval 0 * ((1 : ℝ) - 0)| ≤
    ‖restrictUnitInterval (iteratedDerivWithin 2 φ unitInterval)
      (hφ.continuousOn_iteratedDerivWithin le_rfl huI)‖ * ((1 : ℝ) - 0) ^ 2 at htay
  have hγ0 : γ 0 = ((q.1 : ℝ), (q.2 : ℝ)) := by simp [γ]
  have hγ1 : γ 1 = ((p.1 : ℝ), (p.2 : ℝ)) := by simp [γ]
  have hφ0 : φ 0 = g (q.1, q.2) := by simp [φ, hγ0]
  have hφ1 : φ 1 = g (p.1, p.2) := by simp [φ, hγ1]
  have hd0 : derivWithin φ unitInterval 0 =
      bivariatePartialX g (q.1, q.2) * dx + bivariatePartialY g (q.1, q.2) * dy := by
    rw [hφ_derivWithin 0 (Set.left_mem_Icc.mpr zero_le_one), hγ0]
    ring
  rw [hφ1, hφ0, hd0] at htay
  have hφ2_bound : ‖restrictUnitInterval (iteratedDerivWithin 2 φ unitInterval)
      (hφ.continuousOn_iteratedDerivWithin le_rfl huI)‖ ≤
      (Bxx + Bxy + Byy) * (dx ^ 2 + dy ^ 2) := by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro θ
    simp only [restrictUnitInterval_apply, Real.norm_eq_abs]
    have hid : iteratedDerivWithin 2 φ unitInterval θ =
        derivWithin (derivWithin φ unitInterval) unitInterval θ := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
    have hdx_comp : HasDerivWithinAt (fun t ↦ dx * bivariatePartialX g (γ t))
        (dx * (dx * bivariatePartialXX g (γ θ) + dy * bivariatePartialXY g (γ θ)))
        unitInterval θ := by
      have hc := ((hgx_diff (γ θ) (hγ_mem θ θ.property)).hasFDerivWithinAt.comp_hasDerivWithinAt
        (θ : ℝ) (hγ_deriv θ).hasDerivWithinAt hγ_mem).const_mul dx
      rwa [fderivWithin_unitSquare_pair (bivariatePartialX g) (γ θ) dx dy] at hc
    have hdy_comp : HasDerivWithinAt (fun t ↦ dy * bivariatePartialY g (γ t))
        (dy * (dx * bivariatePartialXY g (γ θ) + dy * bivariatePartialYY g (γ θ)))
        unitInterval θ := by
      have hc := ((hgy_diff (γ θ) (hγ_mem θ θ.property)).hasFDerivWithinAt.comp_hasDerivWithinAt
        (θ : ℝ) (hγ_deriv θ).hasDerivWithinAt hγ_mem).const_mul dy
      rw [fderivWithin_unitSquare_pair (bivariatePartialY g) (γ θ) dx dy,
        bivariatePartialX_def, bivariatePartialYX_eq_XY hg (hγ_mem θ θ.property)] at hc
      exact hc
    have hsum : HasDerivWithinAt (derivWithin φ unitInterval)
        (dx ^ 2 * bivariatePartialXX g (γ θ) + 2 * dx * dy * bivariatePartialXY g (γ θ) +
          dy ^ 2 * bivariatePartialYY g (γ θ)) unitInterval θ := by
      refine (hdx_comp.add hdy_comp).congr_of_eventuallyEq_of_mem ?_ θ.property |>.congr_deriv
          (by ring)
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hφ_derivWithin t ht
    rw [hid, hsum.derivWithin (huI (θ : ℝ) θ.property)]
    obtain ⟨bxx, bxy, byy⟩ := hB θ θ.property
    have t1 := abs_add_le
      (dx ^ 2 * bivariatePartialXX g (γ θ) + 2 * dx * dy * bivariatePartialXY g (γ θ))
      (dy ^ 2 * bivariatePartialYY g (γ θ))
    have t2 := abs_add_le
      (dx ^ 2 * bivariatePartialXX g (γ θ)) (2 * dx * dy * bivariatePartialXY g (γ θ))
    rw [abs_mul, abs_sq] at t2
    rw [abs_mul, abs_sq] at t1
    have tmid : |2 * dx * dy * bivariatePartialXY g (γ θ)| ≤ (dx ^ 2 + dy ^ 2) * Bxy := by
      have h2xy : |2 * dx * dy| = 2 * (|dx| * |dy|) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
      rw [abs_mul, h2xy]
      have hsq : 2 * (|dx| * |dy|) ≤ dx ^ 2 + dy ^ 2 := by
        nlinarith [sq_nonneg (|dx| - |dy|), sq_abs dx, sq_abs dy]
      exact (mul_le_mul hsq bxy (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have bxx' : dx ^ 2 * |bivariatePartialXX g (γ θ)| ≤ dx ^ 2 * Bxx :=
      mul_le_mul_of_nonneg_left bxx (sq_nonneg dx)
    have byy' : dy ^ 2 * |bivariatePartialYY g (γ θ)| ≤ dy ^ 2 * Byy :=
      mul_le_mul_of_nonneg_left byy (sq_nonneg dy)
    have hid_sum : dx ^ 2 * Bxx + (dx ^ 2 + dy ^ 2) * Bxy + dy ^ 2 * Byy ≤
        (Bxx + Bxy + Byy) * (dx ^ 2 + dy ^ 2) := by
      nlinarith [sq_nonneg dx, sq_nonneg dy]
    linarith
  calc |g (p.1, p.2) - g (q.1, q.2) -
          bivariatePartialX g (q.1, q.2) * dx -
          bivariatePartialY g (q.1, q.2) * dy|
      = |g (p.1, p.2) - g (q.1, q.2) -
          (bivariatePartialX g (q.1, q.2) * dx +
            bivariatePartialY g (q.1, q.2) * dy) * ((1 : ℝ) - 0)| := by
          congr 1; ring
    _ ≤ ‖restrictUnitInterval (iteratedDerivWithin 2 φ unitInterval)
          (hφ.continuousOn_iteratedDerivWithin le_rfl huI)‖ * ((1 : ℝ) - 0) ^ 2 := htay
    _ = ‖restrictUnitInterval (iteratedDerivWithin 2 φ unitInterval)
          (hφ.continuousOn_iteratedDerivWithin le_rfl huI)‖ := by ring
    _ ≤ (Bxx + Bxy + Byy) * (dx ^ 2 + dy ^ 2) := hφ2_bound

/-- Bivariate quadratic Taylor remainder bound on $C^2(I^2)$: for every $g$ with
`ContDiffOn ℝ 2 g unitSquare` and all $p = (t, s), q = (x, y) \in I^2$,
$$|g(t, s) - g(x, y) - \partial_x g(x, y)(t - x) - \partial_y g(x, y)(s - y)| \le
\|g\|_{C^2(I^2)} \bigl((t - x)^2 + (s - y)^2\bigr).$$ -/
theorem abs_sub_bivariateTaylor_le {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 2 g unitSquare)
    (p q : unitInterval × unitInterval) :
    |g (p.1, p.2) - g (q.1, q.2) -
        bivariatePartialX g (q.1, q.2) * ((p.1 : ℝ) - (q.1 : ℝ)) -
        bivariatePartialY g (q.1, q.2) * ((p.2 : ℝ) - (q.2 : ℝ))| ≤
      bivariateC2Norm g hg *
        (((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 + ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2) := by
  set Bxx := ‖restrictUnitSquare (bivariatePartialXX g) (continuousOn_bivariatePartialXX hg)‖
  set Bxy := ‖restrictUnitSquare (bivariatePartialXY g) (continuousOn_bivariatePartialXY hg)‖
  set Byy := ‖restrictUnitSquare (bivariatePartialYY g) (continuousOn_bivariatePartialYY hg)‖
  have hγ_mem : ∀ θ ∈ unitInterval,
      (((1 - θ) * (q.1 : ℝ) + θ * (p.1 : ℝ),
        (1 - θ) * (q.2 : ℝ) + θ * (p.2 : ℝ)) : ℝ × ℝ) ∈ unitSquare := fun θ hθ ↦
    ⟨convex_Icc (0 : ℝ) 1 q.1.property p.1.property (sub_nonneg.mpr hθ.2) hθ.1 (by ring),
     convex_Icc (0 : ℝ) 1 q.2.property p.2.property (sub_nonneg.mpr hθ.2) hθ.1 (by ring)⟩
  have hb := abs_sub_bivariateTaylor_of_bounds hg p q
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) fun θ hθ ↦ by
      have hr := hγ_mem θ hθ
      refine ⟨?_, ?_, ?_⟩
      · simpa [Bxx, Real.norm_eq_abs] using
          (restrictUnitSquare (bivariatePartialXX g)
            (continuousOn_bivariatePartialXX hg)).norm_coe_le_norm (⟨_, hr.1⟩, ⟨_, hr.2⟩)
      · simpa [Bxy, Real.norm_eq_abs] using
          (restrictUnitSquare (bivariatePartialXY g)
            (continuousOn_bivariatePartialXY hg)).norm_coe_le_norm (⟨_, hr.1⟩, ⟨_, hr.2⟩)
      · simpa [Byy, Real.norm_eq_abs] using
          (restrictUnitSquare (bivariatePartialYY g)
            (continuousOn_bivariatePartialYY hg)).norm_coe_le_norm (⟨_, hr.1⟩, ⟨_, hr.2⟩)
  have hsum : Bxx + Bxy + Byy ≤ bivariateC2Norm g hg := by
    rw [bivariateC2Norm_def]
    linarith [
      norm_nonneg (restrictUnitSquare g hg.continuousOn),
      norm_nonneg (restrictUnitSquare (bivariatePartialX g) (continuousOn_bivariatePartialX hg)),
      norm_nonneg (restrictUnitSquare (bivariatePartialY g) (continuousOn_bivariatePartialY hg))]
  exact hb.trans (mul_le_mul_of_nonneg_right hsum (by positivity))

/-- Global second-order Taylor remainder domination on $I^2$ with Peano control:
for every $g \in C^2(I^2)$, $q = (x, y) \in I^2$, and $\varepsilon > 0$, there exists $M \ge 0$
such that for all $p = (t, s) \in I^2$,
$$\bigl|g(t, s) - T_2 g(x, y; t, s)\bigr| \le
\varepsilon \bigl((t - x)^2 + (s - y)^2\bigr) + M \bigl((t - x)^4 + (s - y)^4\bigr),$$
where $T_2 g(x, y; t, s)$ is the second-degree Taylor polynomial of $g$ at $(x, y)$. -/
theorem abs_sub_bivariateTaylor_peano_le {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 2 g unitSquare)
    (q : unitInterval × unitInterval) {ε : ℝ} (hε : 0 < ε) :
    ∃ M ≥ 0, ∀ p : unitInterval × unitInterval,
      |g (p.1, p.2) - g (q.1, q.2) -
          bivariatePartialX g (q.1, q.2) * ((p.1 : ℝ) - (q.1 : ℝ)) -
          bivariatePartialY g (q.1, q.2) * ((p.2 : ℝ) - (q.2 : ℝ)) -
          (1 / 2 : ℝ) * (bivariatePartialXX g (q.1, q.2) * ((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 +
            2 * bivariatePartialXY g (q.1, q.2) *
              ((p.1 : ℝ) - (q.1 : ℝ)) * ((p.2 : ℝ) - (q.2 : ℝ)) +
            bivariatePartialYY g (q.1, q.2) * ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2)| ≤
        ε * (((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 + ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2) +
          M * (((p.1 : ℝ) - (q.1 : ℝ)) ^ 4 + ((p.2 : ℝ) - (q.2 : ℝ)) ^ 4) := by
  let x₀ : ℝ := q.1
  let y₀ : ℝ := q.2
  let gx₀ := bivariatePartialX g (x₀, y₀)
  let gy₀ := bivariatePartialY g (x₀, y₀)
  let gxx₀ := bivariatePartialXX g (x₀, y₀)
  let gxy₀ := bivariatePartialXY g (x₀, y₀)
  let gyy₀ := bivariatePartialYY g (x₀, y₀)
  let Q : ℝ × ℝ → ℝ := fun r ↦
    g (x₀, y₀) + gx₀ * (r.1 - x₀) + gy₀ * (r.2 - y₀) +
      (1 / 2 : ℝ) * (gxx₀ * (r.1 - x₀) ^ 2 + 2 * gxy₀ * (r.1 - x₀) * (r.2 - y₀) +
        gyy₀ * (r.2 - y₀) ^ 2)
  have hQ_cont : ContDiff ℝ 2 Q := by dsimp [Q]; fun_prop
  let Qx : ℝ × ℝ → ℝ := fun r ↦ gx₀ + gxx₀ * (r.1 - x₀) + gxy₀ * (r.2 - y₀)
  let Qy : ℝ × ℝ → ℝ := fun r ↦ gy₀ + gxy₀ * (r.1 - x₀) + gyy₀ * (r.2 - y₀)
  have hQ_fderiv : ∀ r : ℝ × ℝ, HasFDerivAt Q
      (Qx r • ContinuousLinearMap.fst ℝ ℝ ℝ + Qy r • ContinuousLinearMap.snd ℝ ℝ ℝ) r := by
    intro r
    have hdx : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 - x₀) (ContinuousLinearMap.fst ℝ ℝ ℝ) r :=
      hasFDerivAt_fst.sub_const x₀
    have hdy : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2 - y₀) (ContinuousLinearMap.snd ℝ ℝ ℝ) r :=
      hasFDerivAt_snd.sub_const y₀
    have hQ_eq : Q = fun z : ℝ × ℝ ↦
        g (x₀, y₀) + gx₀ * (z.1 - x₀) + gy₀ * (z.2 - y₀) +
          (1 / 2 : ℝ) * (gxx₀ * ((z.1 - x₀) * (z.1 - x₀)) +
            2 * gxy₀ * ((z.1 - x₀) * (z.2 - y₀)) +
            gyy₀ * ((z.2 - y₀) * (z.2 - y₀))) := by
      ext z; dsimp [Q]; ring
    rw [hQ_eq]
    have hquad := (((hdx.mul hdx).const_mul gxx₀).add
      ((hdx.mul hdy).const_mul (2 * gxy₀))).add
      ((hdy.mul hdy).const_mul gyy₀)
    have hd := (((hasFDerivAt_const (g (x₀, y₀)) r).add (hdx.const_mul gx₀)).add
      (hdy.const_mul gy₀)).add (hquad.const_mul (1 / 2 : ℝ))
    refine hd.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨u, v⟩
    simp [Qx, Qy, smul_eq_mul]
    ring
  have hQx_eq : ∀ {r : ℝ × ℝ}, r ∈ unitSquare → bivariatePartialX Q r = Qx r := fun {r} hr ↦ by
    rw [bivariatePartialX_def,
      fderivWithin_unitSquare_eq_fderiv (hQ_cont.differentiable (by norm_num)) hr,
      (hQ_fderiv r).fderiv]
    simp
  have hQy_eq : ∀ {r : ℝ × ℝ}, r ∈ unitSquare → bivariatePartialY Q r = Qy r := fun {r} hr ↦ by
    rw [bivariatePartialY_def,
      fderivWithin_unitSquare_eq_fderiv (hQ_cont.differentiable (by norm_num)) hr,
      (hQ_fderiv r).fderiv]
    simp
  have hQx_fderiv : ∀ r : ℝ × ℝ, HasFDerivAt Qx
      (gxx₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + gxy₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) r := by
    intro r
    have hdx : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 - x₀) (ContinuousLinearMap.fst ℝ ℝ ℝ) r :=
      hasFDerivAt_fst.sub_const x₀
    have hdy : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2 - y₀) (ContinuousLinearMap.snd ℝ ℝ ℝ) r :=
      hasFDerivAt_snd.sub_const y₀
    have hd := ((hasFDerivAt_const gx₀ r).add (hdx.const_mul gxx₀)).add (hdy.const_mul gxy₀)
    refine hd.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨u, v⟩
    simp [smul_eq_mul]
  have hQy_fderiv : ∀ r : ℝ × ℝ, HasFDerivAt Qy
      (gxy₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + gyy₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) r := by
    intro r
    have hdx : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 - x₀) (ContinuousLinearMap.fst ℝ ℝ ℝ) r :=
      hasFDerivAt_fst.sub_const x₀
    have hdy : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2 - y₀) (ContinuousLinearMap.snd ℝ ℝ ℝ) r :=
      hasFDerivAt_snd.sub_const y₀
    have hd := ((hasFDerivAt_const gy₀ r).add (hdx.const_mul gxy₀)).add (hdy.const_mul gyy₀)
    refine hd.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨u, v⟩
    simp [smul_eq_mul]
  have hQxx_eq : ∀ {r : ℝ × ℝ}, r ∈ unitSquare → bivariatePartialXX Q r = gxx₀ := fun {r} hr ↦ by
    rw [bivariatePartialXX_def, fderivWithin_congr (fun _ h ↦ hQx_eq h) (hQx_eq hr),
      fderivWithin_unitSquare_eq_fderiv (by dsimp [Qx]; fun_prop) hr, (hQx_fderiv r).fderiv]
    simp
  have hQxy_eq : ∀ {r : ℝ × ℝ}, r ∈ unitSquare → bivariatePartialXY Q r = gxy₀ := fun {r} hr ↦ by
    rw [bivariatePartialXY_def, fderivWithin_congr (fun _ h ↦ hQx_eq h) (hQx_eq hr),
      fderivWithin_unitSquare_eq_fderiv (by dsimp [Qx]; fun_prop) hr, (hQx_fderiv r).fderiv]
    simp
  have hQyy_eq : ∀ {r : ℝ × ℝ}, r ∈ unitSquare → bivariatePartialYY Q r = gyy₀ := fun {r} hr ↦ by
    rw [bivariatePartialYY_def, fderivWithin_congr (fun _ h ↦ hQy_eq h) (hQy_eq hr),
      fderivWithin_unitSquare_eq_fderiv (by dsimp [Qy]; fun_prop) hr, (hQy_fderiv r).fderiv]
    simp
  let R : ℝ × ℝ → ℝ := g - Q
  have hR : ContDiffOn ℝ 2 R unitSquare := hg.sub hQ_cont.contDiffOn
  have hg_diff : DifferentiableOn ℝ g unitSquare := hg.differentiableOn (by norm_num)
  have hQ_diff : DifferentiableOn ℝ Q unitSquare :=
    hQ_cont.contDiffOn.differentiableOn (by norm_num)
  have hgx_diff : DifferentiableOn ℝ (bivariatePartialX g) unitSquare :=
    (contDiffOn_bivariatePartialX hg).differentiableOn one_ne_zero
  have hQx_diff : DifferentiableOn ℝ (bivariatePartialX Q) unitSquare :=
    (contDiffOn_bivariatePartialX hQ_cont.contDiffOn).differentiableOn one_ne_zero
  have hgy_diff : DifferentiableOn ℝ (bivariatePartialY g) unitSquare :=
    (contDiffOn_bivariatePartialY hg).differentiableOn one_ne_zero
  have hQy_diff : DifferentiableOn ℝ (bivariatePartialY Q) unitSquare :=
    (contDiffOn_bivariatePartialY hQ_cont.contDiffOn).differentiableOn one_ne_zero
  have hRx_eq : ∀ {r : ℝ × ℝ}, r ∈ unitSquare →
      bivariatePartialX R r = bivariatePartialX g r - bivariatePartialX Q r := fun {r} hr ↦ by
    rw [bivariatePartialX_def, fderivWithin_sub (uniqueDiffOn_unitSquare r hr)
      (hg_diff r hr) (hQ_diff r hr)]
    rfl
  have hRy_eq : ∀ {r : ℝ × ℝ}, r ∈ unitSquare →
      bivariatePartialY R r = bivariatePartialY g r - bivariatePartialY Q r := fun {r} hr ↦ by
    rw [bivariatePartialY_def, fderivWithin_sub (uniqueDiffOn_unitSquare r hr)
      (hg_diff r hr) (hQ_diff r hr)]
    rfl
  have hRxx_eq : ∀ {r : ℝ × ℝ}, r ∈ unitSquare →
      bivariatePartialXX R r = bivariatePartialXX g r - gxx₀ := fun {r} hr ↦ by
    rw [bivariatePartialXX_def, fderivWithin_congr (fun _ h ↦ hRx_eq h) (hRx_eq hr)]
    erw [fderivWithin_sub (uniqueDiffOn_unitSquare r hr) (hgx_diff r hr) (hQx_diff r hr)]
    simp [← bivariatePartialXX_def, hQxx_eq hr]
  have hRxy_eq : ∀ {r : ℝ × ℝ}, r ∈ unitSquare →
      bivariatePartialXY R r = bivariatePartialXY g r - gxy₀ := fun {r} hr ↦ by
    rw [bivariatePartialXY_def, fderivWithin_congr (fun _ h ↦ hRx_eq h) (hRx_eq hr)]
    erw [fderivWithin_sub (uniqueDiffOn_unitSquare r hr) (hgx_diff r hr) (hQx_diff r hr)]
    simp [← bivariatePartialXY_def, hQxy_eq hr]
  have hRyy_eq : ∀ {r : ℝ × ℝ}, r ∈ unitSquare →
      bivariatePartialYY R r = bivariatePartialYY g r - gyy₀ := fun {r} hr ↦ by
    rw [bivariatePartialYY_def, fderivWithin_congr (fun _ h ↦ hRy_eq h) (hRy_eq hr)]
    erw [fderivWithin_sub (uniqueDiffOn_unitSquare r hr) (hgy_diff r hr) (hQy_diff r hr)]
    simp [← bivariatePartialYY_def, hQyy_eq hr]
  have hq_mem : (x₀, y₀) ∈ unitSquare := ⟨q.1.property, q.2.property⟩
  have hR0 : R (x₀, y₀) = 0 := by simp [R, Q, x₀, y₀]
  have hRx0 : bivariatePartialX R (x₀, y₀) = 0 := by
    rw [hRx_eq hq_mem, hQx_eq hq_mem]; simp [Qx, gx₀]
  have hRy0 : bivariatePartialY R (x₀, y₀) = 0 := by
    rw [hRy_eq hq_mem, hQy_eq hq_mem]; simp [Qy, gy₀]
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousWithinAt_iff.mp
    (continuousOn_bivariatePartialXX hg (x₀, y₀) hq_mem) (ε / 3) (by positivity)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousWithinAt_iff.mp
    (continuousOn_bivariatePartialXY hg (x₀, y₀) hq_mem) (ε / 3) (by positivity)
  obtain ⟨δ₃, hδ₃, h3⟩ := Metric.continuousWithinAt_iff.mp
    (continuousOn_bivariatePartialYY hg (x₀, y₀) hq_mem) (ε / 3) (by positivity)
  let δ : ℝ := min δ₁ (min δ₂ δ₃)
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
  let C : ℝ := ‖restrictUnitSquare R hR.continuousOn‖
  refine ⟨C / δ ^ 4, by positivity, fun p ↦ ?_⟩
  have hR_val : R (p.1, p.2) =
      g (p.1, p.2) - g (q.1, q.2) -
        bivariatePartialX g (q.1, q.2) * ((p.1 : ℝ) - (q.1 : ℝ)) -
        bivariatePartialY g (q.1, q.2) * ((p.2 : ℝ) - (q.2 : ℝ)) -
        (1 / 2 : ℝ) * (bivariatePartialXX g (q.1, q.2) * ((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 +
          2 * bivariatePartialXY g (q.1, q.2) *
            ((p.1 : ℝ) - (q.1 : ℝ)) * ((p.2 : ℝ) - (q.2 : ℝ)) +
          bivariatePartialYY g (q.1, q.2) * ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2) := by
    dsimp [R, Q, x₀, y₀, gx₀, gy₀, gxx₀, gxy₀, gyy₀]
    ring
  rw [← hR_val]
  by_cases hdist : dist ((p.1 : ℝ), (p.2 : ℝ)) (x₀, y₀) < δ
  · have hb := abs_sub_bivariateTaylor_of_bounds hR p q
      (by positivity : 0 ≤ ε / 3) (by positivity : 0 ≤ ε / 3) (by positivity : 0 ≤ ε / 3)
      fun θ hθ ↦ by
        let r : ℝ × ℝ := ((1 - θ) * (q.1 : ℝ) + θ * (p.1 : ℝ),
          (1 - θ) * (q.2 : ℝ) + θ * (p.2 : ℝ))
        have hr_mem : r ∈ unitSquare :=
          ⟨convex_Icc (0 : ℝ) 1 q.1.property p.1.property (sub_nonneg.mpr hθ.2) hθ.1 (by ring),
           convex_Icc (0 : ℝ) 1 q.2.property p.2.property (sub_nonneg.mpr hθ.2) hθ.1 (by ring)⟩
        have hr_dist : dist r (x₀, y₀) < δ := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hdist ⊢
          have h1_le : |r.1 - x₀| ≤ |(p.1 : ℝ) - x₀| := by
            have heq : r.1 - x₀ = θ * ((p.1 : ℝ) - x₀) := by dsimp [r, x₀]; ring
            rw [heq, abs_mul, abs_of_nonneg hθ.1]
            exact mul_le_of_le_one_left (abs_nonneg _) hθ.2
          have h2_le : |r.2 - y₀| ≤ |(p.2 : ℝ) - y₀| := by
            have heq : r.2 - y₀ = θ * ((p.2 : ℝ) - y₀) := by dsimp [r, y₀]; ring
            rw [heq, abs_mul, abs_of_nonneg hθ.1]
            exact mul_le_of_le_one_left (abs_nonneg _) hθ.2
          exact (max_le_max h1_le h2_le).trans_lt hdist
        refine ⟨?_, ?_, ?_⟩
        · rw [hRxx_eq hr_mem, ← Real.dist_eq]
          exact (h1 hr_mem (hr_dist.trans_le (min_le_left _ _))).le
        · rw [hRxy_eq hr_mem, ← Real.dist_eq]
          exact (h2 hr_mem (hr_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).le
        · rw [hRyy_eq hr_mem, ← Real.dist_eq]
          exact (h3 hr_mem (hr_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).le
    rw [hR0, hRx0, hRy0] at hb
    simp only [sub_zero, zero_mul] at hb
    have hcoeff : (ε / 3 + ε / 3 + ε / 3) *
        (((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 + ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2) =
        ε * (((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 + ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2) := by ring
    have hnonneg : 0 ≤ (C / δ ^ 4) * (((p.1 : ℝ) - (q.1 : ℝ)) ^ 4 + ((p.2 : ℝ) - (q.2 : ℝ)) ^ 4) :=
      by positivity
    linarith
  · have hge : δ ≤ dist ((p.1 : ℝ), (p.2 : ℝ)) (x₀, y₀) := not_lt.mp hdist
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hge
    let dx : ℝ := (p.1 : ℝ) - (q.1 : ℝ)
    let dy : ℝ := (p.2 : ℝ) - (q.2 : ℝ)
    have hpow4 : δ ^ 4 ≤ dx ^ 4 + dy ^ 4 := by
      have hmax : δ ^ 4 ≤ (max |dx| |dy|) ^ 4 := pow_le_pow_left₀ hδ.le hge 4
      rcases le_total |dx| |dy| with hxy | hxy
      · rw [max_eq_right hxy, ← abs_pow, abs_of_nonneg (by positivity : 0 ≤ dy ^ 4)] at hmax
        linarith [show (0 : ℝ) ≤ dx ^ 4 by positivity]
      · rw [max_eq_left hxy, ← abs_pow, abs_of_nonneg (by positivity : 0 ≤ dx ^ 4)] at hmax
        linarith [show (0 : ℝ) ≤ dy ^ 4 by positivity]
    have hC : |R (p.1, p.2)| ≤ C := by
      simpa [C, Real.norm_eq_abs] using (restrictUnitSquare R hR.continuousOn).norm_coe_le_norm p
    have hC_le : C ≤ (C / δ ^ 4) * (dx ^ 4 + dy ^ 4) := by
      calc C = (C / δ ^ 4) * δ ^ 4 := by field_simp [hδ.ne']
        _ ≤ (C / δ ^ 4) * (dx ^ 4 + dy ^ 4) :=
          mul_le_mul_of_nonneg_left hpow4 (div_nonneg (norm_nonneg _) (by positivity))
    have hnonneg : 0 ≤ ε * (dx ^ 2 + dy ^ 2) := by positivity
    change |R (p.1, p.2)| ≤ ε * (dx ^ 2 + dy ^ 2) + (C / δ ^ 4) * (dx ^ 4 + dy ^ 4)
    linarith

end BivariateC2AndPeetre

end ContinuousMap
