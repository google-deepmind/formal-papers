/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Vector
public import PaperLib.Analysis.VariableLebesgue.Space
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Variable Exponent Sobolev Spaces, Hilbert Embeddings, and Modular Energy Calculus

First-order variable exponent Sobolev spaces $W^{1,p(\cdot)}(\Omega)$ and
$W_0^{1,p(\cdot)}(\Omega)$ on finite-measure open domains $\Omega \subset \mathbb{R}^n$, continuous
Hilbert-space embeddings for $p_- \ge 2$, and variable-exponent modular energy / $p(\cdot)$-Laplace
flux calculus, proved under standard Lean axioms:

- **Spaces `W1px` and `W1px0`**: `w1pxSubmodule` as a real submodule of `TauCeti.W1p volume Ω 1`,
  `W1px` with Luxemburg Sobolev norm $\|u\|_{W^{1,p(\cdot)}} = \|u\|_{L^{p(\cdot)}} +
  \|\nabla u\|_{L^{p(\cdot)}}$, diamond-free `Dist`/`EDist`, projections `W1px.valueL`,
  `W1px.gradientL`, `W1px.toW1p1L`, test-function embeddings `W1px.ofTestFunctionₗ` and
  `W1px0.ofTestFunctionₗ`, closure `w1px0Submodule` / `W1px0`, and dense range
  `W1px0.denseRange_ofTestFunctionₗ`.
- **Hilbert embeddings**: `W1px.toH1L` into $H^1(\Omega)$ and `W1px0.toH10L` into $H_0^1(\Omega)$
  when $2 \le p_-$ and $\mathrm{vol}(\Omega) < \infty$, preserving value and weak gradient a.e.
- **Modular energy & $p(\cdot)$-Laplace flux**: integrability of $\|f\|^{p(\cdot)}$ and
  $\|f\|^{p(\cdot)}/p(\cdot)$, conjugate membership of $J_{p(\cdot)}(f)$, Young pairing
  integrability, convexity `varEnergy_convex_ineq`, and Gateaux first variation
  `hasDerivAt_varEnergy_line` of $\mathcal{E}_{p(\cdot),\Omega}(\nu) =
  \int_\Omega \frac{\|\nu(x)\|^{p(x)}}{p(x)}\,dx$.
- **Non-vacuity witness**: smooth bump test function on the unit ball in $\mathbb{R}^2$ with
  `witnessExp` yielding strictly positive $W_0^{1,p(\cdot)}$ and $H_0^1$ norms.

## Main declarations

- `MeasureTheory.VariableLebesgue.w1pxSubmodule`, `MeasureTheory.VariableLebesgue.W1px`,
  `MeasureTheory.VariableLebesgue.W1px.valueL`, `MeasureTheory.VariableLebesgue.W1px.gradientL`,
  `MeasureTheory.VariableLebesgue.W1px.toW1p1L`,
  `MeasureTheory.VariableLebesgue.W1px.ofTestFunctionₗ`.
- `MeasureTheory.VariableLebesgue.w1px0Submodule`, `MeasureTheory.VariableLebesgue.W1px0`,
  `MeasureTheory.VariableLebesgue.W1px0.coeL`,
  `MeasureTheory.VariableLebesgue.W1px0.ofTestFunctionₗ`,
  `MeasureTheory.VariableLebesgue.W1px0.denseRange_ofTestFunctionₗ`,
  `MeasureTheory.VariableLebesgue.W1px0.value`, `MeasureTheory.VariableLebesgue.W1px0.gradient`.
- `MeasureTheory.VariableLebesgue.W1px.toH1L`, `MeasureTheory.VariableLebesgue.W1px0.toH10L`,
  `MeasureTheory.VariableLebesgue.W1px0.value_toH10L_ae`,
  `MeasureTheory.VariableLebesgue.W1px0.gradient_toH10L_ae`.
- `MeasureTheory.VariableLebesgue.integrable_norm_rpow_of_memVarLpVec`,
  `MeasureTheory.VariableLebesgue.integrable_norm_rpow_div_of_memVarLpVec`,
  `MeasureTheory.VariableLebesgue.memVarLpVec_conjExponent_pLaplaceVec`,
  `MeasureTheory.VariableLebesgue.integrable_inner_pLaplaceVec_of_memVarLpVec`,
  `MeasureTheory.VariableLebesgue.varEnergy`,
  `MeasureTheory.VariableLebesgue.varEnergy_convex_ineq`,
  `MeasureTheory.VariableLebesgue.hasDerivAt_varEnergy_line`,
  `MeasureTheory.VariableLebesgue.tendsto_varEnergy_sub_div_pos`,
  `MeasureTheory.VariableLebesgue.witness_w1px0_nonvacuous`.

## References

* Adriana Aragon, Julian Fernandez Bonder, Diana Rubio, *Effective numerical computation of
  $p(x)-$Laplace equations in 2D*, arXiv:2204.08054 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MeasureTheory.VariableLebesgue

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Topology

/-! ### Closure helpers for `MemVarLpVec` -/

section MemVarLpVecHelpers

variable {n : ℕ} {q : EuclideanSpace ℝ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma memVarLpVec_zero_fun (hq : MemP0 q) :
    MemVarLpVec q Ω (0 : EuclideanSpace ℝ (Fin n) → F) :=
  ⟨aestronglyMeasurable_zero, 1, one_pos,
    by simp [varVecModular_def, ENNReal.zero_rpow_of_pos (hq.pos _)]⟩

private lemma MemVarLpVec.add_fun (hq : MemP1 q) {f₁ f₂ : EuclideanSpace ℝ (Fin n) → F}
    (hf₁ : MemVarLpVec q Ω f₁) (hf₂ : MemVarLpVec q Ω f₂) : MemVarLpVec q Ω (f₁ + f₂) := by
  rw [← varVecLpNorm_lt_top_iff hq.memP0 (hf₁.1.add hf₂.1)]
  exact (varVecLpNorm_add_le hq hf₁.1).trans_lt (ENNReal.add_lt_top.mpr
    ⟨(varVecLpNorm_lt_top_iff hq.memP0 hf₁.1).mpr hf₁,
     (varVecLpNorm_lt_top_iff hq.memP0 hf₂.1).mpr hf₂⟩)

private lemma MemVarLpVec.smul_fun (hq : MemP0 q) (c : ℝ) {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : MemVarLpVec q Ω f) : MemVarLpVec q Ω (c • f) := by
  rw [← varVecLpNorm_lt_top_iff hq (hf.1.const_smul c), varVecLpNorm_smul hq.pos]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((varVecLpNorm_lt_top_iff hq hf.1).mpr hf)

private lemma MemVarLpVec.neg_fun (hq : MemP0 q) {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : MemVarLpVec q Ω f) : MemVarLpVec q Ω (-f) := by simpa using hf.smul_fun hq (-1)

private lemma MemVarLpVec.sub_fun (hq : MemP1 q) {f₁ f₂ : EuclideanSpace ℝ (Fin n) → F}
    (hf₁ : MemVarLpVec q Ω f₁) (hf₂ : MemVarLpVec q Ω f₂) : MemVarLpVec q Ω (f₁ - f₂) := by
  rw [sub_eq_add_neg]; exact hf₁.add_fun hq (hf₂.neg_fun hq.memP0)

private lemma MemVarLpVec.norm_fun {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : MemVarLpVec q Ω f) : MemVarLpVec q Ω (fun x ↦ ‖f x‖) := by
  rw [memVarLpVec_real_iff_memVarLp]; exact (memVarLpVec_iff_memVarLp_norm.mp hf).2

private lemma MemVarLpVec.varVecLpNorm_lt_top (hq : MemP0 q) {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : MemVarLpVec q Ω f) : varVecLpNorm q Ω f < ⊤ := (varVecLpNorm_lt_top_iff hq hf.1).mpr hf

end MemVarLpVecHelpers

/-! ### Variable exponent Sobolev space `W1px` -/

section W1pxSpace

variable {n : ℕ}

private lemma w1p_value_zero_ae (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) :
    (TauCeti.W1p.value (0 : TauCeti.W1p volume Ω 1) : _ → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] 0 := by
  rw [map_zero]
  exact Lp.coeFn_zero ℝ 1 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))

private lemma w1p_gradient_zero_ae (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) :
    (TauCeti.W1p.gradient (0 : TauCeti.W1p volume Ω 1) : _ → EuclideanSpace ℝ (Fin n)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] 0 := by
  rw [map_zero]
  exact Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) 1
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))

private lemma w1p_gradient_neg_ae {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {q : ENNReal} [Fact (1 ≤ q)] (u : TauCeti.W1p volume Ω q) :
    (TauCeti.W1p.gradient (-u) : _ → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict Ω]
      -(TauCeti.W1p.gradient u : _ → EuclideanSpace ℝ (Fin n)) := by
  rw [map_neg]; exact Lp.coeFn_neg _

private lemma w1p_gradient_add_ae {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {q : ENNReal} [Fact (1 ≤ q)] (u v : TauCeti.W1p volume Ω q) :
    (TauCeti.W1p.gradient (u + v) : _ → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict Ω]
      (TauCeti.W1p.gradient u : _ → _) + (TauCeti.W1p.gradient v : _ → _) := by
  rw [map_add]; exact Lp.coeFn_add _ _

private lemma w1p_gradient_smul_ae {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {q : ENNReal} [Fact (1 ≤ q)] (c : ℝ) (u : TauCeti.W1p volume Ω q) :
    (TauCeti.W1p.gradient (c • u) : _ → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict Ω]
      c • (TauCeti.W1p.gradient u : _ → EuclideanSpace ℝ (Fin n)) := by
  rw [map_smul]
  exact Lp.coeFn_smul c (TauCeti.W1p.gradient u)

/-- The `ℝ`-submodule of `TauCeti.W1p volume Ω 1` consisting of functions whose value and weak
gradient both lie in $L^{p(\cdot)}(\Omega)$. -/
noncomputable def w1pxSubmodule (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) [hq : Fact (MemP1 p)] :
    Submodule ℝ (TauCeti.W1p volume Ω 1) where
  carrier := {u | MemVarLpVec p ↑Ω (TauCeti.W1p.value u) ∧
    MemVarLpVec p ↑Ω (TauCeti.W1p.gradient u)}
  zero_mem' := by
    exact ⟨(memVarLpVec_zero_fun hq.out.memP0).congr_ae (w1p_value_zero_ae Ω).symm,
      (memVarLpVec_zero_fun hq.out.memP0).congr_ae (w1p_gradient_zero_ae Ω).symm⟩
  add_mem' {u v} hu hv := by
    exact ⟨(hu.1.add_fun hq.out hv.1).congr_ae (TauCeti.W1p.value_add_ae u v).symm,
      (hu.2.add_fun hq.out hv.2).congr_ae (w1p_gradient_add_ae u v).symm⟩
  smul_mem' c {u} hu := by
    exact ⟨(hu.1.smul_fun hq.out.memP0 c).congr_ae (TauCeti.W1p.value_smul_ae c u).symm,
      (hu.2.smul_fun hq.out.memP0 c).congr_ae (w1p_gradient_smul_ae c u).symm⟩

/-- Definitional unfolding of `w1pxSubmodule`. -/
lemma w1pxSubmodule_def (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) [Fact (MemP1 p)] :
    (w1pxSubmodule p Ω : Set (TauCeti.W1p volume Ω 1)) =
      {u | MemVarLpVec p ↑Ω (TauCeti.W1p.value u) ∧
        MemVarLpVec p ↑Ω (TauCeti.W1p.gradient u)} := rfl

/-- Membership characterization for `w1pxSubmodule`. -/
@[simp, grind =] lemma mem_w1pxSubmodule_iff {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} [Fact (MemP1 p)]
    {u : TauCeti.W1p volume Ω 1} :
    u ∈ w1pxSubmodule p Ω ↔
      MemVarLpVec p ↑Ω (TauCeti.W1p.value u) ∧ MemVarLpVec p ↑Ω (TauCeti.W1p.gradient u) :=
  Iff.rfl

/-- The first-order variable exponent Sobolev space $W^{1,p(\cdot)}(\Omega)$, consisting of
elements of $W^{1,1}(\Omega)$ whose value and weak gradient lie in $L^{p(\cdot)}(\Omega)$. -/
def W1px (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Type _ :=
  {u : TauCeti.W1p volume Ω 1 //
    MemVarLpVec p ↑Ω (TauCeti.W1p.value u) ∧ MemVarLpVec p ↑Ω (TauCeti.W1p.gradient u)}

namespace W1px

variable {p : EuclideanSpace ℝ (Fin n) → ℝ}
  {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}

/-- Extensionality for `W1px p Ω` via the underlying `TauCeti.W1p volume Ω 1` element. -/
@[ext] theorem ext {u v : W1px p Ω} (h : u.val = v.val) : u = v := Subtype.ext h

/-- Extensionality for `W1px p Ω` via the `L¹` value component. -/
theorem ext_value {u v : W1px p Ω}
    (h : TauCeti.W1p.value u.val = TauCeti.W1p.value v.val) : u = v :=
  Subtype.ext (TauCeti.W1p.ext_value h)

/-- The representative value function of `u : W1px p Ω`. -/
noncomputable def value (u : W1px p Ω) : EuclideanSpace ℝ (Fin n) → ℝ := TauCeti.W1p.value u.val

/-- Definitional unfolding of `W1px.value`. -/
lemma value_def (u : W1px p Ω) :
    W1px.value u = (TauCeti.W1p.value u.val : EuclideanSpace ℝ (Fin n) → ℝ) := rfl

/-- The representative weak-gradient function of `u : W1px p Ω`. -/
noncomputable def gradient (u : W1px p Ω) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  TauCeti.W1p.gradient u.val

/-- Definitional unfolding of `W1px.gradient`. -/
lemma gradient_def (u : W1px p Ω) :
    W1px.gradient u = (TauCeti.W1p.gradient u.val : EuclideanSpace ℝ (Fin n) → _) := rfl

/-- The value component of `u : W1px p Ω` belongs to $L^{p(\cdot)}(\Omega)$. -/
lemma memVarLpVec_value (u : W1px p Ω) : MemVarLpVec p ↑Ω (W1px.value u) := u.property.1

/-- The weak-gradient component of `u : W1px p Ω` belongs to
$L^{p(\cdot)}(\Omega; \mathbb{R}^n)$. -/
lemma memVarLpVec_gradient (u : W1px p Ω) : MemVarLpVec p ↑Ω (W1px.gradient u) := u.property.2

/-- Additive commutative group structure on `W1px p Ω`. -/
noncomputable instance instAddCommGroup [Fact (MemP1 p)] : AddCommGroup (W1px p Ω) :=
  fast_instance% (w1pxSubmodule p Ω).addCommGroup

/-- Real scalar-module structure on `W1px p Ω`. -/
noncomputable instance instModule [Fact (MemP1 p)] : Module ℝ (W1px p Ω) :=
  fast_instance% (w1pxSubmodule p Ω).module

@[simp] lemma coe_zero [Fact (MemP1 p)] : ((0 : W1px p Ω).val : TauCeti.W1p volume Ω 1) = 0 := rfl

@[simp] lemma coe_neg [Fact (MemP1 p)] (u : W1px p Ω) : (-u).val = -u.val := rfl

@[simp] lemma coe_add [Fact (MemP1 p)] (u v : W1px p Ω) : (u + v).val = u.val + v.val := rfl

@[simp] lemma coe_sub [Fact (MemP1 p)] (u v : W1px p Ω) : (u - v).val = u.val - v.val := rfl

@[simp] lemma coe_smul [Fact (MemP1 p)] (c : ℝ) (u : W1px p Ω) : (c • u).val = c • u.val := rfl

/-- Luxemburg Sobolev norm instance on `W1px p Ω`. -/
noncomputable instance instNorm : Norm (W1px p Ω) where
  norm u := (varVecLpNorm p ↑Ω (TauCeti.W1p.value u.val)).toReal +
    (varVecLpNorm p ↑Ω (TauCeti.W1p.gradient u.val)).toReal

/-- Distance instance on `W1px p Ω`. -/
noncomputable instance instDist [Fact (MemP1 p)] : Dist (W1px p Ω) where dist u v := ‖-u + v‖

/-- Extended distance instance on `W1px p Ω`. -/
noncomputable instance instEDist [Fact (MemP1 p)] : EDist (W1px p Ω) where
  edist u v := varVecLpNorm p ↑Ω (TauCeti.W1p.value (-u + v).val) +
    varVecLpNorm p ↑Ω (TauCeti.W1p.gradient (-u + v).val)

/-- Definitional unfolding of the Luxemburg Sobolev norm on `W1px p Ω`. -/
lemma norm_def (u : W1px p Ω) :
    ‖u‖ = (varVecLpNorm p ↑Ω (TauCeti.W1p.value u.val)).toReal +
      (varVecLpNorm p ↑Ω (TauCeti.W1p.gradient u.val)).toReal := rfl

private lemma value_varVecLpNorm_lt_top [hq : Fact (MemP1 p)] (u : W1px p Ω) :
    varVecLpNorm p ↑Ω (TauCeti.W1p.value u.val) < ⊤ :=
  u.property.1.varVecLpNorm_lt_top hq.out.memP0

private lemma gradient_varVecLpNorm_lt_top [hq : Fact (MemP1 p)] (u : W1px p Ω) :
    varVecLpNorm p ↑Ω (TauCeti.W1p.gradient u.val) < ⊤ :=
  u.property.2.varVecLpNorm_lt_top hq.out.memP0

private lemma norm_add_le_aux [hq : Fact (MemP1 p)] (u v : W1px p Ω) :
    ‖u + v‖ ≤ ‖u‖ + ‖v‖ := by
  rw [norm_def, norm_def, norm_def, coe_add]
  have hv_le : (varVecLpNorm p ↑Ω (TauCeti.W1p.value (u.val + v.val))).toReal ≤
      (varVecLpNorm p ↑Ω (TauCeti.W1p.value u.val)).toReal +
        (varVecLpNorm p ↑Ω (TauCeti.W1p.value v.val)).toReal := by
    rw [varVecLpNorm_congr_ae (TauCeti.W1p.value_add_ae u.val v.val), ← ENNReal.toReal_add
      (value_varVecLpNorm_lt_top u).ne (value_varVecLpNorm_lt_top v).ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨(value_varVecLpNorm_lt_top u).ne, (value_varVecLpNorm_lt_top v).ne⟩)
      (varVecLpNorm_add_le hq.out u.property.1.1)
  have hg_le : (varVecLpNorm p ↑Ω (TauCeti.W1p.gradient (u.val + v.val))).toReal ≤
      (varVecLpNorm p ↑Ω (TauCeti.W1p.gradient u.val)).toReal +
        (varVecLpNorm p ↑Ω (TauCeti.W1p.gradient v.val)).toReal := by
    rw [varVecLpNorm_congr_ae (w1p_gradient_add_ae u.val v.val), ← ENNReal.toReal_add
      (gradient_varVecLpNorm_lt_top u).ne (gradient_varVecLpNorm_lt_top v).ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨(gradient_varVecLpNorm_lt_top u).ne, (gradient_varVecLpNorm_lt_top v).ne⟩)
      (varVecLpNorm_add_le hq.out u.property.2.1)
  linarith

private lemma eq_zero_of_norm_eq_zero_aux [hq : Fact (MemP1 p)] (u : W1px p Ω) (hu : ‖u‖ = 0) :
    u = 0 := by
  rw [norm_def] at hu
  have hvn : 0 ≤ (varVecLpNorm p ↑Ω (TauCeti.W1p.value u.val)).toReal := ENNReal.toReal_nonneg
  have hgn : 0 ≤ (varVecLpNorm p ↑Ω (TauCeti.W1p.gradient u.val)).toReal := ENNReal.toReal_nonneg
  have hv0 : (varVecLpNorm p ↑Ω (TauCeti.W1p.value u.val)).toReal = 0 := by linarith
  rw [ENNReal.toReal_eq_zero_iff] at hv0
  have hv_ae : (TauCeti.W1p.value u.val : _ → ℝ) =ᵐ[volume.restrict Ω] 0 := by
    rcases hv0 with h0 | htop
    · exact (varVecLpNorm_eq_zero_iff_ae_eq_zero hq.out.memP0 u.property.1.1).mp h0
    · exact absurd htop (value_varVecLpNorm_lt_top u).ne
  apply ext_value; apply Lp.ext
  exact hv_ae.trans (w1p_value_zero_ae Ω).symm

/-- Normed additive commutative group structure on `W1px p Ω`. -/
noncomputable instance instNormedAddCommGroup [hq : Fact (MemP1 p)] :
    NormedAddCommGroup (W1px p Ω) :=
  fast_instance%
  { AddGroupNorm.toNormedAddCommGroup
      { toFun := (norm : W1px p Ω → ℝ)
        map_zero' := by
          rw [norm_def, coe_zero, varVecLpNorm_congr_ae (w1p_value_zero_ae Ω),
            varVecLpNorm_zero hq.out.memP0.pos, varVecLpNorm_congr_ae (w1p_gradient_zero_ae Ω),
            varVecLpNorm_zero hq.out.memP0.pos, ENNReal.toReal_zero, add_zero]
        neg' := fun u ↦ by
          rw [norm_def, norm_def, coe_neg,
            varVecLpNorm_congr_ae (TauCeti.W1p.value_neg_ae u.val), varVecLpNorm_neg,
            varVecLpNorm_congr_ae (w1p_gradient_neg_ae u.val), varVecLpNorm_neg]
        add_le' := fun u v ↦ by exact norm_add_le_aux u v
        eq_zero_of_map_eq_zero' := fun u hu ↦ by exact eq_zero_of_norm_eq_zero_aux u hu } with
    edist := edist
    edist_dist := fun u v ↦ by
      change varVecLpNorm p ↑Ω (TauCeti.W1p.value (-u + v).val) +
          varVecLpNorm p ↑Ω (TauCeti.W1p.gradient (-u + v).val) =
        ENNReal.ofReal ((varVecLpNorm p ↑Ω (TauCeti.W1p.value (-u + v).val)).toReal +
          (varVecLpNorm p ↑Ω (TauCeti.W1p.gradient (-u + v).val)).toReal)
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (value_varVecLpNorm_lt_top (-u + v)).ne,
        ENNReal.ofReal_toReal (gradient_varVecLpNorm_lt_top (-u + v)).ne] }

/-- Real normed space structure on `W1px p Ω`. -/
noncomputable instance instNormedSpace [hq : Fact (MemP1 p)] :
    NormedSpace ℝ (W1px p Ω) where
  norm_smul_le c u := by
    rw [norm_def, norm_def, coe_smul,
      varVecLpNorm_congr_ae (TauCeti.W1p.value_smul_ae c u.val),
      varVecLpNorm_congr_ae (w1p_gradient_smul_ae c u.val),
      varVecLpNorm_smul hq.out.memP0.pos, varVecLpNorm_smul hq.out.memP0.pos,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg c),
      Real.norm_eq_abs, ← mul_add]

example [Fact (MemP1 p)] :
    PseudoEMetricSpace.toEDist = (instEDist : EDist (W1px p Ω)) := by
  with_reducible_and_instances rfl

example [Fact (MemP1 p)] :
    PseudoMetricSpace.toDist = (instDist : Dist (W1px p Ω)) := by
  with_reducible_and_instances rfl

/-- Continuous linear map projecting `u : W1px p Ω` to its variable-exponent Lebesgue value in
`VarLpVec p Ω ℝ`. -/
noncomputable def valueL [Fact (MemP1 p)] : W1px p Ω →L[ℝ] VarLpVec p ↑Ω ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ VarLpVec.mk (TauCeti.W1p.value u.val) u.property.1
      map_add' := fun u v ↦ by
        ext1
        exact (VarLpVec.coeFn_mk _ _).trans ((TauCeti.W1p.value_add_ae u.val v.val).trans
          ((VarLpVec.coeFn_add _ _).trans
            ((VarLpVec.coeFn_mk _ _).add (VarLpVec.coeFn_mk _ _))).symm)
      map_smul' := fun c u ↦ by
        ext1
        exact (VarLpVec.coeFn_mk _ _).trans ((TauCeti.W1p.value_smul_ae c u.val).trans
          ((VarLpVec.coeFn_smul c _).trans ((VarLpVec.coeFn_mk _ _).const_smul c)).symm) }
    1 fun u ↦ by
      dsimp; rw [VarLpVec.norm_mk, one_mul, norm_def]
      exact le_add_of_nonneg_right ENNReal.toReal_nonneg

/-- Almost-everywhere representative identity for `W1px.valueL`. -/
lemma coeFn_valueL [Fact (MemP1 p)] (u : W1px p Ω) :
    (valueL u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] W1px.value u := by
  dsimp [valueL]; exact VarLpVec.coeFn_mk _ _

/-- Norm bound for `W1px.valueL`. -/
lemma norm_valueL_le [Fact (MemP1 p)] (u : W1px p Ω) : ‖valueL u‖ ≤ ‖u‖ := by
  refine (valueL.le_opNorm u).trans ?_
  have h : ‖(valueL : W1px p Ω →L[ℝ] VarLpVec p ↑Ω ℝ)‖ ≤ 1 := by
    dsimp only [valueL]
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  exact (mul_le_mul_of_nonneg_right h (norm_nonneg u)).trans_eq (one_mul _)

/-- Continuous linear map projecting `u : W1px p Ω` to its weak gradient in
`VarLpVec p Ω (EuclideanSpace ℝ (Fin n))`. -/
noncomputable def gradientL [Fact (MemP1 p)] :
    W1px p Ω →L[ℝ] VarLpVec p ↑Ω (EuclideanSpace ℝ (Fin n)) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ VarLpVec.mk (TauCeti.W1p.gradient u.val) u.property.2
      map_add' := fun u v ↦ by
        ext1
        exact (VarLpVec.coeFn_mk _ _).trans ((w1p_gradient_add_ae u.val v.val).trans
          ((VarLpVec.coeFn_add _ _).trans
            ((VarLpVec.coeFn_mk _ _).add (VarLpVec.coeFn_mk _ _))).symm)
      map_smul' := fun c u ↦ by
        ext1
        exact (VarLpVec.coeFn_mk _ _).trans ((w1p_gradient_smul_ae c u.val).trans
          ((VarLpVec.coeFn_smul c _).trans ((VarLpVec.coeFn_mk _ _).const_smul c)).symm) }
    1 fun u ↦ by
      dsimp; rw [VarLpVec.norm_mk, one_mul, norm_def]
      exact le_add_of_nonneg_left ENNReal.toReal_nonneg

/-- Almost-everywhere representative identity for `W1px.gradientL`. -/
lemma coeFn_gradientL [Fact (MemP1 p)] (u : W1px p Ω) :
    (gradientL u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
      volume.restrict Ω] W1px.gradient u := by
  dsimp [gradientL]; exact VarLpVec.coeFn_mk _ _

/-- Norm bound for `W1px.gradientL`. -/
lemma norm_gradientL_le [Fact (MemP1 p)] (u : W1px p Ω) : ‖gradientL u‖ ≤ ‖u‖ := by
  refine (gradientL.le_opNorm u).trans ?_
  have h : ‖(gradientL : W1px p Ω →L[ℝ] VarLpVec p ↑Ω (EuclideanSpace ℝ (Fin n)))‖ ≤ 1 := by
    dsimp only [gradientL]
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  exact (mul_le_mul_of_nonneg_right h (norm_nonneg u)).trans_eq (one_mul _)

/-- Continuous canonical inclusion $W^{1,p(\cdot)}(\Omega) \hookrightarrow W^{1,1}(\Omega)$ on
a finite-measure open set $\Omega$. -/
noncomputable def toW1p1L [hq : Fact (MemP1 p)]
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤) :
    W1px p Ω →L[ℝ] TauCeti.W1p volume Ω 1 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ((volume (Ω : Set (EuclideanSpace ℝ (Fin n)))).toReal + 1) fun u ↦ by
      have hΩ1 : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) + 1 ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨hΩ.ne, ENNReal.one_ne_top⟩
      have hv_le : ‖TauCeti.W1p.value u.val‖ ≤
          ((volume (Ω : Set (EuclideanSpace ℝ (Fin n)))).toReal + 1) *
            (varVecLpNorm p ↑Ω (TauCeti.W1p.value u.val)).toReal := by
        rw [Lp.norm_def]
        refine (ENNReal.toReal_mono (ENNReal.mul_ne_top hΩ1 (value_varVecLpNorm_lt_top u).ne)
          (eLpNorm_one_le_varVecLpNorm hq.out hΩ u.property.1.1)).trans_eq ?_
        rw [ENNReal.toReal_mul, ENNReal.toReal_add hΩ.ne ENNReal.one_ne_top, ENNReal.toReal_one]
      have hg_le : ‖TauCeti.W1p.gradient u.val‖ ≤
          ((volume (Ω : Set (EuclideanSpace ℝ (Fin n)))).toReal + 1) *
            (varVecLpNorm p ↑Ω (TauCeti.W1p.gradient u.val)).toReal := by
        rw [Lp.norm_def]
        refine (ENNReal.toReal_mono (ENNReal.mul_ne_top hΩ1 (gradient_varVecLpNorm_lt_top u).ne)
          (eLpNorm_one_le_varVecLpNorm hq.out hΩ u.property.2.1)).trans_eq ?_
        rw [ENNReal.toReal_mul, ENNReal.toReal_add hΩ.ne ENNReal.one_ne_top, ENNReal.toReal_one]
      dsimp
      calc ‖u.val‖ ≤ ‖TauCeti.W1p.value u.val‖ + ‖TauCeti.W1p.gradient u.val‖ :=
            TauCeti.W1p.norm_le_norm_value_add_norm_gradient u.val
        _ ≤ _ := (add_le_add hv_le hg_le).trans_eq (by rw [norm_def, mul_add])

@[simp] lemma toW1p1L_apply [Fact (MemP1 p)]
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤) (u : W1px p Ω) :
    toW1p1L hΩ u = u.val := by
  dsimp only [toW1p1L]; rw [LinearMap.mkContinuous_apply]; rfl

/-- Linear embedding of smooth compactly supported test functions $\mathscr{D}(\Omega)$ into
$W^{1,p(\cdot)}(\Omega)$ when $\mathrm{vol}(\Omega) < \infty$. -/
noncomputable def ofTestFunctionₗ (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) [hq : Fact (MemP1 p)]
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤) : 𝓓(Ω, ℝ) →ₗ[ℝ] W1px p Ω where
  toFun φ := ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 1 φ,
    memVarLpVec_of_memLp_top hq.out.memP0 hΩ
      ((TauCeti.memLp_testFunction (mu := volume) (Omega := Ω) ⊤ φ).ae_eq
        (TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 1) φ).symm),
    memVarLpVec_of_memLp_top hq.out.memP0 hΩ
      ((TauCeti.memLp_gradient_testFunction (mu := volume) (Omega := Ω) ⊤ φ).ae_eq (by
        rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
        exact (TauCeti.gradientTestFunctionLp_apply_ae
          (mu := volume) (Omega := Ω) 1 φ).mono fun x hx ↦ hx.symm))⟩
  map_add' φ ψ := by exact Subtype.ext (map_add (TauCeti.W1p.ofTestFunctionₗ volume Ω 1) φ ψ)
  map_smul' c φ := by exact Subtype.ext (map_smul (TauCeti.W1p.ofTestFunctionₗ volume Ω 1) c φ)

/-- Compatibility of `W1px.toW1p1L` with test-function embeddings into $W^{1,p(\cdot)}$ and
$W^{1,1}$. -/
lemma toW1p1L_ofTestFunctionₗ [Fact (MemP1 p)]
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤) (φ : 𝓓(Ω, ℝ)) :
    toW1p1L hΩ (ofTestFunctionₗ p Ω hΩ φ) = TauCeti.W1p.ofTestFunctionₗ volume Ω 1 φ := by
  rw [toW1p1L_apply]; rfl

/-- The value of an embedded test function in `W1px` agrees almost everywhere on $\Omega$ with
the test function itself. -/
theorem value_ofTestFunctionₗ_ae [Fact (MemP1 p)]
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤) (φ : 𝓓(Ω, ℝ)) :
    W1px.value (ofTestFunctionₗ p Ω hΩ φ) =ᵐ[volume.restrict Ω] (φ : _ → ℝ) := by
  dsimp [W1px.value, ofTestFunctionₗ]
  exact TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 1) φ

/-- The weak gradient of an embedded test function in `W1px` agrees almost everywhere on $\Omega$
with the classical gradient of the test function. -/
theorem gradient_ofTestFunctionₗ_ae [Fact (MemP1 p)]
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤) (φ : 𝓓(Ω, ℝ)) :
    W1px.gradient (ofTestFunctionₗ p Ω hΩ φ) =ᵐ[volume.restrict Ω]
      ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) := by
  change (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 1 φ) : _ → _) =ᵐ[
    volume.restrict Ω] _
  rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
  exact TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 1 φ

end W1px

end W1pxSpace

/-! ### Zero-boundary variable exponent Sobolev space `W1px0` -/

section W1px0Space

variable {n : ℕ}

/-- The closed submodule $W_0^{1,p(\cdot)}(\Omega)$ of $W^{1,p(\cdot)}(\Omega)$, defined as the
topological closure of the range of smooth compactly supported test functions. -/
noncomputable def w1px0Submodule (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) [Fact (MemP1 p)]
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤) : Submodule ℝ (W1px p Ω) :=
  Submodule.topologicalClosure (LinearMap.range (W1px.ofTestFunctionₗ p Ω hΩ))

/-- The zero-boundary variable exponent Sobolev space $W_0^{1,p(\cdot)}(\Omega)$, inheriting its
`NormedAddCommGroup` and `NormedSpace ℝ` structure from `w1px0Submodule`. -/
noncomputable abbrev W1px0 (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) [Fact (MemP1 p)]
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤) :=
  w1px0Submodule p Ω hΩ

section Checks
variable {p : EuclideanSpace ℝ (Fin n) → ℝ}
  {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} [Fact (MemP1 p)]
  {hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤}
noncomputable example : NormedAddCommGroup (W1px0 p Ω hΩ) := inferInstance

noncomputable example : NormedSpace ℝ (W1px0 p Ω hΩ) := inferInstance
end Checks

/-- Minimality of closure: every closed set in $W^{1,p(\cdot)}(\Omega)$ containing all test
functions contains $W_0^{1,p(\cdot)}(\Omega)$. -/
theorem w1px0Submodule_subset_of_isClosed {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} [Fact (MemP1 p)]
    {hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤} {s : Set (W1px p Ω)}
    (hs : IsClosed s) (h : ∀ φ : 𝓓(Ω, ℝ), W1px.ofTestFunctionₗ p Ω hΩ φ ∈ s) :
    (w1px0Submodule p Ω hΩ : Set (W1px p Ω)) ⊆ s := by
  rw [w1px0Submodule, Submodule.topologicalClosure_coe, LinearMap.coe_range]
  exact closure_minimal (by rintro _ ⟨φ, rfl⟩; exact h φ) hs

namespace W1px0

/-- Linear embedding of test functions $\mathscr{D}(\Omega)$ into
$W_0^{1,p(\cdot)}(\Omega)$. -/
noncomputable def ofTestFunctionₗ (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) [Fact (MemP1 p)]
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤) : 𝓓(Ω, ℝ) →ₗ[ℝ] W1px0 p Ω hΩ where
  toFun φ := ⟨W1px.ofTestFunctionₗ p Ω hΩ φ,
    Submodule.le_topologicalClosure _ ⟨φ, rfl⟩⟩
  map_add' φ ψ := by exact Subtype.ext (map_add (W1px.ofTestFunctionₗ p Ω hΩ) φ ψ)
  map_smul' c φ := by exact Subtype.ext (map_smul (W1px.ofTestFunctionₗ p Ω hΩ) c φ)

variable {p : EuclideanSpace ℝ (Fin n) → ℝ}
  {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} [Fact (MemP1 p)]
  {hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤}

/-- Extensionality for `W1px0 p Ω hΩ`. -/
@[ext] theorem ext {u v : W1px0 p Ω hΩ} (h : u.val = v.val) : u = v := Subtype.ext h

/-- Canonical isometric inclusion $W_0^{1,p(\cdot)}(\Omega) \hookrightarrow
W^{1,p(\cdot)}(\Omega)$. -/
noncomputable def coeL : W1px0 p Ω hΩ →L[ℝ] W1px p Ω :=
  (w1px0Submodule p Ω hΩ).subtypeL

@[simp] lemma coeL_apply (u : W1px0 p Ω hΩ) : coeL u = u.val := rfl

/-- The inclusion `W1px0 p Ω hΩ → W1px p Ω` preserves norms. -/
lemma norm_coe (u : W1px0 p Ω hΩ) : ‖u.val‖ = ‖u‖ := rfl

/-- Compatibility of `W1px0.coeL` with test-function embeddings into $W_0^{1,p(\cdot)}$ and
$W^{1,p(\cdot)}$. -/
lemma coeL_ofTestFunctionₗ (φ : 𝓓(Ω, ℝ)) :
    coeL (ofTestFunctionₗ p Ω hΩ φ) = W1px.ofTestFunctionₗ p Ω hΩ φ := rfl

/-- Test functions have dense range in $W_0^{1,p(\cdot)}(\Omega)$. -/
theorem denseRange_ofTestFunctionₗ : DenseRange (ofTestFunctionₗ p Ω hΩ) := by
  rw [Metric.denseRange_iff]
  intro u ε hε
  have hu : u.val ∈ closure (Set.range (W1px.ofTestFunctionₗ p Ω hΩ)) := by
    have hmem : u.val ∈ (w1px0Submodule p Ω hΩ : Set (W1px p Ω)) := u.property
    rwa [w1px0Submodule, Submodule.topologicalClosure_coe, LinearMap.coe_range] at hmem
  obtain ⟨_, ⟨φ, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hu ε hε
  exact ⟨φ, by change dist u.val (W1px.ofTestFunctionₗ p Ω hΩ φ) < ε; exact hdist⟩

/-- Representative value function of `u : W1px0 p Ω hΩ`. -/
noncomputable def value (u : W1px0 p Ω hΩ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  TauCeti.W1p.value u.val.val

/-- Definitional unfolding of `W1px0.value`. -/
lemma value_def (u : W1px0 p Ω hΩ) :
    W1px0.value u = (TauCeti.W1p.value u.val.val : EuclideanSpace ℝ (Fin n) → ℝ) := rfl

/-- Representative weak-gradient function of `u : W1px0 p Ω hΩ`. -/
noncomputable def gradient (u : W1px0 p Ω hΩ) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := TauCeti.W1p.gradient u.val.val

/-- Definitional unfolding of `W1px0.gradient`. -/
lemma gradient_def (u : W1px0 p Ω hΩ) :
    W1px0.gradient u = (TauCeti.W1p.gradient u.val.val : EuclideanSpace ℝ (Fin n) → _) := rfl

/-- The value of `u : W1px0 p Ω hΩ` belongs to $L^{p(\cdot)}(\Omega)$. -/
theorem memVarLpVec_value (u : W1px0 p Ω hΩ) : MemVarLpVec p ↑Ω (W1px0.value u) :=
  u.val.property.1

/-- The weak gradient of `u : W1px0 p Ω hΩ` belongs to $L^{p(\cdot)}(\Omega; \mathbb{R}^n)$. -/
theorem memVarLpVec_gradient (u : W1px0 p Ω hΩ) : MemVarLpVec p ↑Ω (W1px0.gradient u) :=
  u.val.property.2

/-- Continuous linear map projecting `u : W1px0 p Ω hΩ` to `VarLpVec p Ω ℝ`. -/
noncomputable def valueL : W1px0 p Ω hΩ →L[ℝ] VarLpVec p ↑Ω ℝ := W1px.valueL.comp coeL

/-- Continuous linear map projecting `u : W1px0 p Ω hΩ` to
`VarLpVec p Ω (EuclideanSpace ℝ (Fin n))`. -/
noncomputable def gradientL :
    W1px0 p Ω hΩ →L[ℝ] VarLpVec p ↑Ω (EuclideanSpace ℝ (Fin n)) := W1px.gradientL.comp coeL

/-- The value of an embedded test function in `W1px0` agrees almost everywhere on $\Omega$ with
the test function itself. -/
theorem value_ofTestFunctionₗ_ae (φ : 𝓓(Ω, ℝ)) :
    W1px0.value (ofTestFunctionₗ p Ω hΩ φ) =ᵐ[volume.restrict Ω] (φ : _ → ℝ) :=
  W1px.value_ofTestFunctionₗ_ae hΩ φ

/-- The weak gradient of an embedded test function in `W1px0` agrees almost everywhere on $\Omega$
with the classical gradient of the test function. -/
theorem gradient_ofTestFunctionₗ_ae (φ : 𝓓(Ω, ℝ)) :
    W1px0.gradient (ofTestFunctionₗ p Ω hΩ φ) =ᵐ[volume.restrict Ω]
      ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) := W1px.gradient_ofTestFunctionₗ_ae hΩ φ

end W1px0

end W1px0Space

/-! ### Continuous embeddings into `H^1(Ω)` and `H_0^1(Ω)` -/

section HilbertEmbeddings

variable {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
  {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}

/-- Continuous linear embedding $W^{1,p(\cdot)}(\Omega) \hookrightarrow H^1(\Omega)$ on a
finite-measure open set $\Omega$ when $2 \le p_-$. -/
noncomputable def W1px.toH1L [hp1 : Fact (MemP1 p)] (hp2 : 2 ≤ expInfUniv p)
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤) :
    W1px p Ω →L[ℝ] TauCeti.W1p volume Ω 2 :=
  have hp : MemP p := ⟨hp1.out.1, by linarith, hp1.out.2.2⟩
  let toFun : W1px p Ω → TauCeti.W1p volume Ω 2 := fun u ↦
    have hu2 : MemLp (TauCeti.W1p.value u.val) 2 (volume.restrict Ω) :=
      memLp_two_of_memVarLpVec hp hp2 hΩ u.property.1
    have hg2 : MemLp (TauCeti.W1p.gradient u.val) 2 (volume.restrict Ω) :=
      memLp_two_of_memVarLpVec hp hp2 hΩ u.property.2
    TauCeti.W1p.mk (hu2.toLp _) (hg2.toLp _)
      (((TauCeti.W1p.hasWeakFDerivOn u.val).congr_ae hu2.coeFn_toLp.symm).congr_ae_deriv (by
        filter_upwards [hg2.coeFn_toLp] with x hx; rw [hx]))
  have val_eq : ∀ u : W1px p Ω, TauCeti.W1p.value (toFun u) =
      (memLp_two_of_memVarLpVec hp hp2 hΩ u.property.1).toLp (TauCeti.W1p.value u.val) :=
    fun _ ↦ TauCeti.W1p.value_mk _ _ _
  have grad_eq : ∀ u : W1px p Ω, TauCeti.W1p.gradient (toFun u) =
      (memLp_two_of_memVarLpVec hp hp2 hΩ u.property.2).toLp (TauCeti.W1p.gradient u.val) :=
    fun _ ↦ TauCeti.W1p.gradient_mk _ _ _
  LinearMap.mkContinuous
    { toFun := toFun
      map_add' := fun u v ↦ by
        apply TauCeti.W1p.ext
        · rw [val_eq]; apply Lp.ext
          refine ((MemLp.coeFn_toLp _).trans (TauCeti.W1p.value_add_ae u.val v.val)).trans
            (Filter.EventuallyEq.trans ?_ (TauCeti.W1p.value_add_ae (toFun u) (toFun v)).symm)
          rw [val_eq, val_eq]
          exact (MemLp.coeFn_toLp _).symm.add (MemLp.coeFn_toLp _).symm
        · rw [grad_eq]; apply Lp.ext
          refine ((MemLp.coeFn_toLp _).trans (w1p_gradient_add_ae u.val v.val)).trans
            (Filter.EventuallyEq.trans ?_ (w1p_gradient_add_ae (toFun u) (toFun v)).symm)
          rw [grad_eq, grad_eq]
          exact (MemLp.coeFn_toLp _).symm.add (MemLp.coeFn_toLp _).symm
      map_smul' := fun c u ↦ by
        change toFun (c • u) = c • toFun u
        apply TauCeti.W1p.ext
        · rw [val_eq]; apply Lp.ext
          refine ((MemLp.coeFn_toLp _).trans (TauCeti.W1p.value_smul_ae c u.val)).trans
            (Filter.EventuallyEq.trans ?_ (TauCeti.W1p.value_smul_ae c (toFun u)).symm)
          rw [val_eq]
          exact (MemLp.coeFn_toLp _).symm.const_smul c
        · rw [grad_eq]; apply Lp.ext
          refine ((MemLp.coeFn_toLp _).trans (w1p_gradient_smul_ae c u.val)).trans
            (Filter.EventuallyEq.trans ?_ (w1p_gradient_smul_ae c (toFun u)).symm)
          rw [grad_eq]
          exact (MemLp.coeFn_toLp _).symm.const_smul c }
    (Real.sqrt ((volume (Ω : Set (EuclideanSpace ℝ (Fin n)))).toReal + 1)) fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine (TauCeti.W1p.norm_le_norm_value_add_norm_gradient (toFun u)).trans ?_
      rw [val_eq, grad_eq]
      have h1 := norm_toLp_two_le_varVecLpNorm hp hp2 hΩ u.property.1
      have h2 := norm_toLp_two_le_varVecLpNorm hp hp2 hΩ u.property.2
      exact (add_le_add h1 h2).trans_eq (by rw [W1px.norm_def, mul_add])

/-- Operator norm bound for `W1px.toH1L`. -/
lemma W1px.norm_toH1L_le [Fact (MemP1 p)] (hp2 : 2 ≤ expInfUniv p)
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤) :
    ‖W1px.toH1L (p := p) (Ω := Ω) hp2 hΩ‖ ≤
      Real.sqrt ((volume (Ω : Set (EuclideanSpace ℝ (Fin n)))).toReal + 1) := by
  dsimp only [W1px.toH1L]
  exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-- Almost-everywhere value identity for `W1px.toH1L`. -/
theorem W1px.value_toH1L_ae [Fact (MemP1 p)] (hp2 : 2 ≤ expInfUniv p)
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤) (u : W1px p Ω) :
    (TauCeti.W1p.value (W1px.toH1L hp2 hΩ u) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict Ω] W1px.value u := by
  dsimp [W1px.toH1L]; rw [TauCeti.W1p.value_mk]; exact MemLp.coeFn_toLp _

/-- Almost-everywhere weak-gradient identity for `W1px.toH1L`. -/
theorem W1px.gradient_toH1L_ae [Fact (MemP1 p)] (hp2 : 2 ≤ expInfUniv p)
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤) (u : W1px p Ω) :
    (TauCeti.W1p.gradient (W1px.toH1L hp2 hΩ u) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
      volume.restrict Ω] W1px.gradient u := by
  dsimp [W1px.toH1L]; rw [TauCeti.W1p.gradient_mk]; exact MemLp.coeFn_toLp _

/-- `W1px.toH1L` maps embedded test functions in `W1px` to their canonical counterparts in
`TauCeti.W1p volume Ω 2`. -/
@[simp] theorem W1px.toH1L_ofTestFunctionₗ [Fact (MemP1 p)] (hp2 : 2 ≤ expInfUniv p)
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤) (φ : 𝓓(Ω, ℝ)) :
    W1px.toH1L hp2 hΩ (W1px.ofTestFunctionₗ p Ω hΩ φ) =
      TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ := by
  apply TauCeti.W1p.ext
  · apply Lp.ext
    exact (W1px.value_toH1L_ae hp2 hΩ (W1px.ofTestFunctionₗ p Ω hΩ φ)).trans
      ((W1px.value_ofTestFunctionₗ_ae hΩ φ).trans
        (TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ).symm)
  · apply Lp.ext
    refine (W1px.gradient_toH1L_ae hp2 hΩ (W1px.ofTestFunctionₗ p Ω hΩ φ)).trans
      ((W1px.gradient_ofTestFunctionₗ_ae hΩ φ).trans ?_)
    rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
    exact (TauCeti.gradientTestFunctionLp_apply_ae
      (mu := volume) (Omega := Ω) 2 φ).mono fun x hx ↦ hx.symm

/-- Every element of $W_0^{1,p(\cdot)}(\Omega)$ maps under `W1px.toH1L` into
`TauCeti.w1p0Submodule volume Ω 2`. -/
theorem W1px0.toH1L_mem_w1p0Submodule [Fact (MemP1 p)] (hp2 : 2 ≤ expInfUniv p)
    {hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤} (u : W1px0 p Ω hΩ) :
    W1px.toH1L hp2 hΩ u.val ∈ TauCeti.w1p0Submodule volume Ω 2 := by
  have hs : IsClosed ((W1px.toH1L hp2 hΩ) ⁻¹'
      (TauCeti.w1p0Submodule volume Ω 2 : Set (TauCeti.W1p volume Ω 2))) :=
    (TauCeti.w1p0Submodule volume Ω 2).isClosed.preimage (W1px.toH1L hp2 hΩ).continuous
  have hsub := w1px0Submodule_subset_of_isClosed (hΩ := hΩ) hs fun φ ↦ by
    change W1px.toH1L hp2 hΩ (W1px.ofTestFunctionₗ p Ω hΩ φ) ∈ TauCeti.w1p0Submodule volume Ω 2
    rw [W1px.toH1L_ofTestFunctionₗ]
    exact TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ
  exact hsub u.property

/-- Continuous linear embedding $W_0^{1,p(\cdot)}(\Omega) \hookrightarrow H_0^1(\Omega)$ on a
finite-measure open set $\Omega$ when $2 \le p_-$. -/
noncomputable def W1px0.toH10L [Fact (MemP1 p)]
    {hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤}
    (hp2 : 2 ≤ expInfUniv p) : W1px0 p Ω hΩ →L[ℝ] TauCeti.W1p0 volume Ω 2 :=
  ((W1px.toH1L hp2 hΩ).comp W1px0.coeL).codRestrict (TauCeti.w1p0Submodule volume Ω 2).toSubmodule
    fun u ↦ W1px0.toH1L_mem_w1p0Submodule hp2 u

/-- Operator norm bound for `W1px0.toH10L`. -/
lemma W1px0.norm_toH10L_le [Fact (MemP1 p)]
    {hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤} (hp2 : 2 ≤ expInfUniv p) :
    ‖W1px0.toH10L (p := p) (Ω := Ω) (hΩ := hΩ) hp2‖ ≤
      Real.sqrt ((volume (Ω : Set (EuclideanSpace ℝ (Fin n)))).toReal + 1) := by
  rw [ContinuousLinearMap.opNorm_le_iff (Real.sqrt_nonneg _)]
  intro u
  change ‖W1px.toH1L hp2 hΩ u.val‖ ≤
    Real.sqrt ((volume (Ω : Set (EuclideanSpace ℝ (Fin n)))).toReal + 1) * ‖u‖
  exact (W1px.toH1L hp2 hΩ).le_opNorm u.val |>.trans
    (mul_le_mul_of_nonneg_right (W1px.norm_toH1L_le hp2 hΩ) (norm_nonneg u))

/-- `W1px0.toH10L` maps embedded test functions in `W1px0` to their canonical counterparts in
`TauCeti.W1p0 volume Ω 2`. -/
@[simp] lemma W1px0.toH10L_ofTestFunctionₗ [Fact (MemP1 p)]
    {hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤}
    (hp2 : 2 ≤ expInfUniv p) (φ : 𝓓(Ω, ℝ)) :
    (W1px0.toH10L hp2 (W1px0.ofTestFunctionₗ p Ω hΩ φ) : TauCeti.W1p volume Ω 2) =
      TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ :=
  W1px.toH1L_ofTestFunctionₗ hp2 hΩ φ

/-- Almost-everywhere value identity for `W1px0.toH10L`. -/
theorem W1px0.value_toH10L_ae [Fact (MemP1 p)]
    {hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤}
    (hp2 : 2 ≤ expInfUniv p) (u : W1px0 p Ω hΩ) :
    (TauCeti.W1p.value ((W1px0.toH10L hp2 u : TauCeti.W1p0 volume Ω 2) :
      TauCeti.W1p volume Ω 2) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict Ω] W1px0.value u :=
  W1px.value_toH1L_ae hp2 hΩ u.val

/-- Almost-everywhere weak-gradient identity for `W1px0.toH10L`. -/
theorem W1px0.gradient_toH10L_ae [Fact (MemP1 p)]
    {hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤}
    (hp2 : 2 ≤ expInfUniv p) (u : W1px0 p Ω hΩ) :
    (TauCeti.W1p.gradient ((W1px0.toH10L hp2 u : TauCeti.W1p0 volume Ω 2) :
      TauCeti.W1p volume Ω 2) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
      volume.restrict Ω] W1px0.gradient u :=
  W1px.gradient_toH1L_ae hp2 hΩ u.val

end HilbertEmbeddings

/-! ### Variable-exponent modular energy and `p(·)`-Laplace flux lemmas -/

section ModularEnergy

variable {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {F : Type*}

private lemma varVecModular_lt_top_of_memVarLpVec [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hp : MemP p) {f : EuclideanSpace ℝ (Fin n) → F} (hf : MemVarLpVec p Ω f) :
    varVecModular p Ω f < ⊤ := by
  obtain ⟨_, η, hη, hmod⟩ := hf
  set M := max (1 : ℝ) η
  have hM1 : 1 ≤ M := le_max_left _ _
  have hηM : η ≤ M := le_max_right _ _
  have hpt : ∀ x, ENNReal.ofReal ‖f x‖ ^ p x ≤
      ENNReal.ofReal (M ^ expSupUniv p) * ENNReal.ofReal ‖η⁻¹ • f x‖ ^ p x := fun x ↦ by
    have hpx0 : 0 ≤ p x := (hp.memP1.memP0.pos x).le
    have hpx_le : p x ≤ expSupUniv p := hp.memP1.memP0.le_expSupUniv x
    have hnorm : ‖f x‖ = η * ‖η⁻¹ • f x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hη.le), ← mul_assoc,
        mul_inv_cancel₀ hη.ne', one_mul]
    have hη_pow : ENNReal.ofReal η ^ p x ≤ ENNReal.ofReal (M ^ expSupUniv p) := by
      rw [ENNReal.ofReal_rpow_of_nonneg hη.le hpx0]
      refine ENNReal.ofReal_le_ofReal ?_
      calc η ^ p x ≤ M ^ p x := Real.rpow_le_rpow hη.le hηM hpx0
        _ ≤ M ^ expSupUniv p := Real.rpow_le_rpow_of_exponent_le hM1 hpx_le
    calc ENNReal.ofReal ‖f x‖ ^ p x
        = (ENNReal.ofReal η * ENNReal.ofReal ‖η⁻¹ • f x‖) ^ p x := by
          rw [hnorm, ENNReal.ofReal_mul hη.le]
      _ = ENNReal.ofReal η ^ p x * ENNReal.ofReal ‖η⁻¹ • f x‖ ^ p x :=
          ENNReal.mul_rpow_of_nonneg _ _ hpx0
      _ ≤ ENNReal.ofReal (M ^ expSupUniv p) * ENNReal.ofReal ‖η⁻¹ • f x‖ ^ p x := by gcongr
  calc varVecModular p Ω f
      ≤ ∫⁻ x in Ω, ENNReal.ofReal (M ^ expSupUniv p) *
          ENNReal.ofReal ‖η⁻¹ • f x‖ ^ p x := lintegral_mono hpt
    _ = ENNReal.ofReal (M ^ expSupUniv p) * varVecModular p Ω (fun x ↦ η⁻¹ • f x) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, varVecModular_def]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmod

/-- Integrability of `‖f x‖ ^ p x` on $\Omega$ for $f \in L^{p(\cdot)}(\Omega; F)$ when
$p \in \mathscr{P}(\mathbb{R}^n)$. -/
theorem integrable_norm_rpow_of_memVarLpVec [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hp : MemP p) {f : EuclideanSpace ℝ (Fin n) → F} (hf : MemVarLpVec p Ω f) :
    Integrable (fun x ↦ ‖f x‖ ^ p x) (volume.restrict Ω) := by
  refine ⟨(hf.1.norm.aemeasurable.pow hp.1.aemeasurable).aestronglyMeasurable, ?_⟩
  have h_eq : ∀ x, ‖‖f x‖ ^ p x‖ₑ = ENNReal.ofReal ‖f x‖ ^ p x := fun x ↦ by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (hp.memP1.memP0.pos x).le]
  simpa [HasFiniteIntegral, h_eq, varVecModular_def] using varVecModular_lt_top_of_memVarLpVec hp hf

/-- Integrability of `‖f x‖ ^ p x / p x` on $\Omega$ for $f \in L^{p(\cdot)}(\Omega; F)$ when
$p \in \mathscr{P}(\mathbb{R}^n)$. -/
theorem integrable_norm_rpow_div_of_memVarLpVec [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hp : MemP p) {f : EuclideanSpace ℝ (Fin n) → F} (hf : MemVarLpVec p Ω f) :
    Integrable (fun x ↦ ‖f x‖ ^ p x / p x) (volume.restrict Ω) := by
  have hInt := integrable_norm_rpow_of_memVarLpVec hp hf
  refine hInt.mono' ((hInt.aestronglyMeasurable.aemeasurable.div hp.1.aemeasurable)
    |>.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
  have hp1 : 1 < p x := hp.one_lt x
  rw [Real.norm_of_nonneg
    (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (zero_lt_one.trans hp1).le)]
  exact div_le_self (Real.rpow_nonneg (norm_nonneg _) _) hp1.le

/-- Conjugate-space membership of the $p(\cdot)$-Laplace flux: if
$f \in L^{p(\cdot)}(\Omega; F)$ for $p \in \mathscr{P}(\mathbb{R}^n)$, then
$x \mapsto J_{p(x)}(f(x))$ lies in $L^{p'(\cdot)}(\Omega; F)$. -/
theorem memVarLpVec_conjExponent_pLaplaceVec [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (hp : MemP p) {f : EuclideanSpace ℝ (Fin n) → F} (hf : MemVarLpVec p Ω f) :
    MemVarLpVec (conjExponent p) Ω (fun x ↦ TauCeti.PDE.pLaplaceVec (p x) (f x)) := by
  have hscal : AEStronglyMeasurable (fun x ↦ ‖f x‖ ^ (p x - 2)) (volume.restrict Ω) :=
    (hf.1.norm.aemeasurable.pow (hp.1.sub measurable_const).aemeasurable).aestronglyMeasurable
  have heq : (fun x ↦ TauCeti.PDE.pLaplaceVec (p x) (f x)) = (fun x ↦ ‖f x‖ ^ (p x - 2)) • f :=
    funext fun x ↦ TauCeti.PDE.pLaplaceVec_def (p x) (f x)
  have hmeas : AEStronglyMeasurable (fun x ↦ TauCeti.PDE.pLaplaceVec (p x) (f x))
      (volume.restrict Ω) := by rw [heq]; exact hscal.smul hf.1
  refine ⟨hmeas, 1, one_pos, ?_⟩
  have hmod_eq : varVecModular (conjExponent p) Ω
      (fun x ↦ (1 : ℝ)⁻¹ • TauCeti.PDE.pLaplaceVec (p x) (f x)) = varVecModular p Ω f := by
    rw [varVecModular_def, varVecModular_def]
    refine lintegral_congr fun x ↦ ?_
    have hp1 : 1 < p x := hp.one_lt x
    have hp'0 : 0 ≤ conjExponent p x := (zero_lt_one.trans (hp.conjExponent.one_lt x)).le
    have hp0 : 0 ≤ p x := (zero_lt_one.trans hp1).le
    rw [inv_one, one_smul, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp'0,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0, TauCeti.PDE.norm_pLaplaceVec hp1]
    congr 1
    rcases eq_or_ne (f x) 0 with h0 | hne
    · rw [h0, norm_zero, Real.zero_rpow (sub_pos.mpr hp1).ne',
        Real.zero_rpow (zero_lt_one.trans (hp.conjExponent.one_lt x)).ne',
        Real.zero_rpow (zero_lt_one.trans hp1).ne']
    · rw [← Real.rpow_mul (norm_nonneg _), conjExponent_apply]
      congr 1; field_simp [(sub_pos.mpr hp1).ne']
  rw [hmod_eq]; exact varVecModular_lt_top_of_memVarLpVec hp hf

/-- Young pairing integrability of $\langle J_{p(x)}(u(x)), v(x) \rangle$ on $\Omega$ for
$u, v \in L^{p(\cdot)}(\Omega; F)$ when $p \in \mathscr{P}(\mathbb{R}^n)$. -/
theorem integrable_inner_pLaplaceVec_of_memVarLpVec [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (hp : MemP p) {u v : EuclideanSpace ℝ (Fin n) → F}
    (hu : MemVarLpVec p Ω u) (hv : MemVarLpVec p Ω v) :
    Integrable (fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (p x) (u x), v x⟫_ℝ) (volume.restrict Ω) :=
  integrable_inner_of_memVarLpVec hp (memVarLpVec_conjExponent_pLaplaceVec hp hu) hv

/-- Variable-exponent modular energy
$\mathcal{E}_{p(\cdot),\Omega}(\nu) = \int_\Omega \frac{\|\nu(x)\|^{p(x)}}{p(x)}\,dx$. -/
noncomputable def varEnergy [NormedAddCommGroup F] (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (ν : EuclideanSpace ℝ (Fin n) → F) : ℝ :=
  ∫ x in Ω, ‖ν x‖ ^ p x / p x

/-- Definitional unfolding of `varEnergy`. -/
lemma varEnergy_def [NormedAddCommGroup F] (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (ν : EuclideanSpace ℝ (Fin n) → F) :
    varEnergy p Ω ν = ∫ x in Ω, ‖ν x‖ ^ p x / p x := rfl

/-- Nonnegativity of `varEnergy` when $p \ge 0$ everywhere. -/
lemma varEnergy_nonneg [NormedAddCommGroup F] (hp : ∀ x, 0 ≤ p x)
    (ν : EuclideanSpace ℝ (Fin n) → F) : 0 ≤ varEnergy p Ω ν :=
  integral_nonneg fun x ↦ div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hp x)

/-- Subgradient convexity inequality for the variable-exponent modular energy `varEnergy`. -/
theorem varEnergy_convex_ineq [NormedAddCommGroup F] [InnerProductSpace ℝ F] (hp : MemP p)
    {ν μ : EuclideanSpace ℝ (Fin n) → F} (hν : MemVarLpVec p Ω ν) (hμ : MemVarLpVec p Ω μ) :
    varEnergy p Ω ν + ∫ x in Ω, ⟪TauCeti.PDE.pLaplaceVec (p x) (ν x), μ x - ν x⟫_ℝ ≤
      varEnergy p Ω μ := by
  have hIntν := integrable_norm_rpow_div_of_memVarLpVec hp hν
  have hIntμ := integrable_norm_rpow_div_of_memVarLpVec hp hμ
  have hIntPair : Integrable (fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (p x) (ν x), μ x - ν x⟫_ℝ)
      (volume.restrict Ω) := integrable_inner_pLaplaceVec_of_memVarLpVec hp hν
    (hμ.sub_fun hp.memP1 hν)
  rw [varEnergy_def, varEnergy_def, ← integral_add hIntν hIntPair]
  exact integral_mono (hIntν.add hIntPair) hIntμ fun x ↦
    TauCeti.PDE.rpow_div_add_inner_pLaplaceVec_le (hp.one_lt x) (ν x) (μ x)

private lemma real_inner_pLaplaceVec_nonneg {q a b : ℝ} (hq : 1 < q) (ha : 0 ≤ a) :
    ⟪TauCeti.PDE.pLaplaceVec q a, b⟫_ℝ = a ^ (q - 1) * b := by
  rw [RCLike.inner_apply, conj_trivial, mul_comm]; congr 1
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [Real.zero_rpow (sub_pos.mpr hq).ne']
  · rw [TauCeti.PDE.pLaplaceVec_def, smul_eq_mul, Real.norm_of_nonneg ha_pos.le,
      ← Real.rpow_add_one ha_pos.ne' (q - 2)]
    congr 1; ring

private lemma diff_quotient_between [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {q : ℝ} (hq : 1 < q) (u w : F) {t : ℝ} (ht : t ≠ 0) :
    let d := (‖u + t • w‖ ^ q / q - ‖u‖ ^ q / q) / t
    let a := ⟪TauCeti.PDE.pLaplaceVec q u, w⟫_ℝ
    let b := ⟪TauCeti.PDE.pLaplaceVec q (u + t • w), w⟫_ℝ
    (a ≤ d ∧ d ≤ b) ∨ (b ≤ d ∧ d ≤ a) := by
  have hlo := TauCeti.PDE.rpow_div_add_inner_pLaplaceVec_le hq u (u + t • w)
  have hhi := TauCeti.PDE.rpow_div_add_inner_pLaplaceVec_le hq (u + t • w) u
  rw [add_sub_cancel_left, inner_smul_right] at hlo
  rw [sub_add_cancel_left, inner_neg_right, inner_smul_right] at hhi
  rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
  · exact Or.inr ⟨(le_div_iff_of_neg ht_neg).mpr (by linarith),
      (div_le_iff_of_neg ht_neg).mpr (by linarith)⟩
  · exact Or.inl ⟨(le_div_iff₀ ht_pos).mpr (by linarith),
      (div_le_iff₀ ht_pos).mpr (by linarith)⟩

private lemma abs_diff_quotient_sub_le [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {q : ℝ} (hq : 1 < q) (u w : F) {t : ℝ} (ht : t ≠ 0) :
    |((‖u + t • w‖ ^ q / q - ‖u‖ ^ q / q) / t) - ⟪TauCeti.PDE.pLaplaceVec q u, w⟫_ℝ| ≤
      |⟪TauCeti.PDE.pLaplaceVec q (u + t • w), w⟫_ℝ - ⟪TauCeti.PDE.pLaplaceVec q u, w⟫_ℝ| := by
  rcases diff_quotient_between hq u w ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]; linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]; linarith

private lemma abs_diff_quotient_le [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {q : ℝ} (hq : 1 < q) (u w : F) {t : ℝ} (ht : t ≠ 0) (ht1 : |t| ≤ 1) :
    |(‖u + t • w‖ ^ q / q - ‖u‖ ^ q / q) / t| ≤ (‖u‖ + ‖w‖) ^ (q - 1) * ‖w‖ := by
  have htri : ‖u + t • w‖ ≤ ‖u‖ + ‖w‖ := (norm_add_le u (t • w)).trans (by
    rw [norm_smul, Real.norm_eq_abs]; gcongr; exact mul_le_of_le_one_left (norm_nonneg w) ht1)
  have hb1 : |⟪TauCeti.PDE.pLaplaceVec q u, w⟫_ℝ| ≤ (‖u‖ + ‖w‖) ^ (q - 1) * ‖w‖ :=
    (TauCeti.PDE.abs_inner_pLaplaceVec_le hq u w).trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (norm_nonneg u) (le_add_of_nonneg_right (norm_nonneg w))
        (sub_pos.mpr hq).le) (norm_nonneg w))
  have hb2 : |⟪TauCeti.PDE.pLaplaceVec q (u + t • w), w⟫_ℝ| ≤ (‖u‖ + ‖w‖) ^ (q - 1) * ‖w‖ :=
    (TauCeti.PDE.abs_inner_pLaplaceVec_le hq (u + t • w) w).trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (norm_nonneg _) htri (sub_pos.mpr hq).le) (norm_nonneg w))
  have ⟨h1, h2⟩ := abs_le.mp hb1
  have ⟨h3, h4⟩ := abs_le.mp hb2
  rcases diff_quotient_between hq u w ht with ⟨hle, hge⟩ | ⟨hle, hge⟩ <;>
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Gateaux directional derivative of `varEnergy p Ω` along `t ↦ ν + t • h` at `t = 0`, proved
via Dominated Convergence for $p \in \mathscr{P}(\mathbb{R}^n)$ and
$\nu, h \in L^{p(\cdot)}(\Omega; F)$. -/
theorem hasDerivAt_varEnergy_line [NormedAddCommGroup F] [InnerProductSpace ℝ F] (hp : MemP p)
    {ν h : EuclideanSpace ℝ (Fin n) → F} (hν : MemVarLpVec p Ω ν) (hh : MemVarLpVec p Ω h) :
    HasDerivAt (fun t : ℝ ↦ varEnergy p Ω (fun x ↦ ν x + t • h x))
      (∫ x in Ω, ⟪TauCeti.PDE.pLaplaceVec (p x) (ν x), h x⟫_ℝ) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  let D : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦
    (‖ν x + t • h x‖ ^ p x / p x - ‖ν x‖ ^ p x / p x) / t
  let bound : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (‖ν x‖ + ‖h x‖) ^ (p x - 1) * ‖h x‖
  have hD_int : ∀ t : ℝ, Integrable (D t) (volume.restrict Ω) := fun t ↦
    ((integrable_norm_rpow_div_of_memVarLpVec hp
      (hν.add_fun hp.memP1 (hh.smul_fun hp.memP1.memP0 t))).sub
      (integrable_norm_rpow_div_of_memVarLpVec hp hν)).div_const t
  have hslope_eq : ∀ t : ℝ, t ≠ 0 →
      slope (fun s : ℝ ↦ varEnergy p Ω (fun x ↦ ν x + s • h x)) 0 t =
        ∫ x in Ω, D t x := fun t _ ↦ by
    have hInt1 : Integrable (fun x ↦ ‖ν x + t • h x‖ ^ p x / p x) (volume.restrict Ω) :=
      integrable_norm_rpow_div_of_memVarLpVec hp
        (hν.add_fun hp.memP1 (hh.smul_fun hp.memP1.memP0 t))
    have hInt0 := integrable_norm_rpow_div_of_memVarLpVec hp hν
    rw [slope_def_field, sub_zero]
    simp only [varEnergy_def, zero_smul, add_zero, D]
    rw [← integral_sub hInt1 hInt0, ← integral_div]
  have hbound_int : Integrable bound (volume.restrict Ω) := by
    refine (integrable_inner_pLaplaceVec_of_memVarLpVec hp
      (hν.norm_fun.add_fun hp.memP1 hh.norm_fun) hh.norm_fun).congr
      (Eventually.of_forall fun x ↦ ?_)
    exact real_inner_pLaplaceVec_nonneg (hp.one_lt x) (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hD_meas : ∀ᶠ t in 𝓝[≠] (0 : ℝ), AEStronglyMeasurable (D t) (volume.restrict Ω) :=
    Eventually.of_forall fun t ↦ (hD_int t).aestronglyMeasurable
  have hD_bound : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ᵐ x ∂volume.restrict Ω, ‖D t x‖ ≤ bound x := by
    have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ∈ Ioo (-1 : ℝ) 1 := mem_nhdsWithin_of_mem_nhds
      (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
    refine (h1.and self_mem_nhdsWithin).mono fun t ⟨ht_oo, ht_ne⟩ ↦ Eventually.of_forall fun x ↦
      abs_diff_quotient_le (hp.one_lt x) (ν x) (h x) ht_ne (abs_le.mpr ⟨ht_oo.1.le, ht_oo.2.le⟩)
  have hD_lim : ∀ᵐ x ∂volume.restrict Ω,
      Tendsto (fun t ↦ D t x) (𝓝[≠] (0 : ℝ))
        (𝓝 ⟪TauCeti.PDE.pLaplaceVec (p x) (ν x), h x⟫_ℝ) := by
    refine Eventually.of_forall fun x ↦ ?_
    have hcont : Continuous (fun t : ℝ ↦ ⟪TauCeti.PDE.pLaplaceVec (p x) (ν x + t • h x), h x⟫_ℝ) :=
      ((TauCeti.PDE.continuous_pLaplaceVec (hp.one_lt x)).comp
        (continuous_const.add (continuous_id.smul continuous_const))).inner continuous_const
    have hlim0 : Tendsto (fun t : ℝ ↦ |⟪TauCeti.PDE.pLaplaceVec (p x) (ν x + t • h x), h x⟫_ℝ -
        ⟪TauCeti.PDE.pLaplaceVec (p x) (ν x), h x⟫_ℝ|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have htend := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
      simpa using
        (htend.sub (tendsto_const_nhds (x := ⟪TauCeti.PDE.pLaplaceVec (p x) (ν x), h x⟫_ℝ))).abs
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [self_mem_nhdsWithin, (Metric.tendsto_nhds.mp hlim0 ε hε)] with t ht hlt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at hlt
    exact lt_of_le_of_lt (abs_diff_quotient_sub_le (hp.one_lt x) (ν x) (h x) ht) hlt
  exact (tendsto_integral_filter_of_dominated_convergence bound hD_meas hD_bound hbound_int
    hD_lim).congr' (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ (hslope_eq t ht).symm)

/-- Difference-quotient convergence over punctured neighborhoods of `0` for `varEnergy`. -/
theorem tendsto_varEnergy_sub_div [NormedAddCommGroup F] [InnerProductSpace ℝ F] (hp : MemP p)
    {ν h : EuclideanSpace ℝ (Fin n) → F} (hν : MemVarLpVec p Ω ν) (hh : MemVarLpVec p Ω h) :
    Tendsto (fun t : ℝ ↦ (varEnergy p Ω (fun x ↦ ν x + t • h x) - varEnergy p Ω ν) / t)
      (𝓝[≠] 0) (𝓝 (∫ x in Ω, ⟪TauCeti.PDE.pLaplaceVec (p x) (ν x), h x⟫_ℝ)) := by
  simpa [slope_def_field, div_eq_inv_mul, mul_comm] using
    (hasDerivAt_varEnergy_line hp hν hh).tendsto_slope_zero

/-- One-sided Gateaux first variation `t → 0⁺` for `varEnergy`. -/
theorem tendsto_varEnergy_sub_div_pos [NormedAddCommGroup F] [InnerProductSpace ℝ F] (hp : MemP p)
    {ν h : EuclideanSpace ℝ (Fin n) → F} (hν : MemVarLpVec p Ω ν) (hh : MemVarLpVec p Ω h) :
    Tendsto (fun t : ℝ ↦ (varEnergy p Ω (fun x ↦ ν x + t • h x) - varEnergy p Ω ν) / t)
      (𝓝[>] 0) (𝓝 (∫ x in Ω, ⟪TauCeti.PDE.pLaplaceVec (p x) (ν x), h x⟫_ℝ)) :=
  (tendsto_varEnergy_sub_div hp hν hh).mono_left (nhdsWithin_mono (0 : ℝ) fun _ hx ↦ ne_of_gt hx)

end ModularEnergy

/-! ### Non-vacuity witness on the unit ball in `ℝ²` -/

section NonVacuityWitness

/-- Open unit ball in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def witnessBall : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- Explicit smooth compactly supported test function on `witnessBall` built from `ContDiffBump`. -/
noncomputable def witnessTestFunction : 𝓓(witnessBall, ℝ) :=
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
    ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  ⟨b, b.contDiff, b.hasCompactSupport, by
    rw [b.tsupport_eq]
    exact Metric.closedBall_subset_ball (by norm_num)⟩

/-- Concrete non-vacuity witness: embedding `witnessTestFunction` into `W1px0 witnessExp
witnessBall` yields a strictly positive $W_0^{1,p(\cdot)}$-norm and strictly positive
$H_0^1$-norm. -/
theorem witness_w1px0_nonvacuous :
    ∃ hΩ : volume (witnessBall : Set (EuclideanSpace ℝ (Fin 2))) < ⊤,
      ∃ _ : Fact (MemP1 witnessExp),
        let u := W1px0.ofTestFunctionₗ witnessExp witnessBall hΩ witnessTestFunction
        0 < ‖u‖ ∧
          0 < ‖W1px0.toH10L (p := witnessExp) (Ω := witnessBall) (hΩ := hΩ)
            witnessExp_memP.2 u‖ := by
  have hΩ : volume (witnessBall : Set (EuclideanSpace ℝ (Fin 2))) < ⊤ := by
    simpa [witnessBall] using
      (measure_ball_lt_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) < ⊤)
  have hfact : Fact (MemP1 witnessExp) := ⟨witnessExp_memP.1.memP1⟩
  refine ⟨hΩ, hfact, ?_⟩
  dsimp only
  set u := W1px0.ofTestFunctionₗ witnessExp witnessBall hΩ witnessTestFunction
  have hφ0 : witnessTestFunction 0 = 1 := by
    dsimp [witnessTestFunction]
    exact ContDiffBump.one_of_mem_closedBall _ (Metric.mem_closedBall_self (by norm_num))
  have hφ_ne : witnessTestFunction ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun φ : 𝓓(witnessBall, ℝ) ↦ φ 0) h0
    simp [hφ0] at hval
  have hu_ne : u ≠ 0 := fun h0 ↦ hφ_ne <|
    TauCeti.W1p.ofTestFunctionₗ_injective (mu := volume) (Omega := witnessBall) (p := 1) <| by
      rw [map_zero]
      exact congrArg (fun w : W1px0 witnessExp witnessBall hΩ ↦ w.val.val) h0
  have hH_ne :
      W1px0.toH10L (p := witnessExp) (Ω := witnessBall) (hΩ := hΩ) witnessExp_memP.2 u ≠ 0 :=
    fun h0 ↦ hφ_ne <|
      TauCeti.W1p.ofTestFunctionₗ_injective (mu := volume) (Omega := witnessBall) (p := 2) <| by
        rw [map_zero, ← W1px0.toH10L_ofTestFunctionₗ (p := witnessExp) (hΩ := hΩ)
          witnessExp_memP.2 witnessTestFunction]
        exact congrArg (fun w : TauCeti.W1p0 volume witnessBall 2 ↦
          (w : TauCeti.W1p volume witnessBall 2)) h0
  exact ⟨norm_pos_iff.mpr hu_ne, norm_pos_iff.mpr hH_ne⟩

end NonVacuityWitness

end MeasureTheory.VariableLebesgue
