/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.MetricMeasure.QuasiMetric
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The Galilean Homogeneous Group and Kolmogorov Semidirect Products

standard Lean axioms for the non-commutative Galilean phase-space group $\mathbb{G}(E)$ over an
arbitrary real vector space $E$, its anisotropic kinetic dilations $D_\lambda^{(\theta)}$,
left-invariant velocity and free-transport flows and their four-step Hörmander commutator loop,
the $\theta$-homogeneous norm and left-invariant quasi-distance, the symmetric Imbert–Silvestre
quasi-metric $d_{\mathrm{IS},\theta}$ (with sharp factor-$5$ comparison and proper-space /
finite-dimensional attainment), and the general Kolmogorov drift semidirect product
$\mathbb{K}_B(W)$ associated with a bounded linear operator $B \in \mathcal{B}(W)$ on a real
Banach space $W$.

## Main declarations

* **Galilean group & topology**: `KineticTransport.GalileanGroup`,
  `KineticTransport.GalileanGroup.equivProd`, `KineticTransport.GalileanGroup.inv_mul_eq`,
  `KineticTransport.GalileanGroup.homeomorphProd`,
  `KineticTransport.GalileanGroup.instIsTopologicalGroup`.
* **Anisotropic dilations & integral curves**: `KineticTransport.GalileanGroup.dilation`,
  `KineticTransport.GalileanGroup.dilation_mul_scale`,
  `KineticTransport.GalileanGroup.dilation_mul`, `KineticTransport.GalileanGroup.dilationMulAut`,
  `KineticTransport.GalileanGroup.expZ`, `KineticTransport.GalileanGroup.expY`,
  `KineticTransport.GalileanGroup.expY_neg_expZ_neg_expY_expZ`,
  `KineticTransport.GalileanGroup.exp_commutator_loop`.
* **Homogeneous norm, quasi-distance & Imbert–Silvestre quasi-metric**:
  `KineticTransport.GalileanGroup.homNorm`, `KineticTransport.GalileanGroup.quasiDist`,
  `KineticTransport.GalileanGroup.quasiTriangleConst`,
  `KineticTransport.GalileanGroup.homNorm_inv_le`, `KineticTransport.GalileanGroup.homNorm_mul_le`,
  `KineticTransport.GalileanGroup.quasiDist_symm_le`,
  `KineticTransport.GalileanGroup.quasiDist_triangle`,
  `KineticTransport.GalileanGroup.imbertSilvestreDist`,
  `KineticTransport.GalileanGroup.imbertSilvestreDist_mul_left`,
  `KineticTransport.GalileanGroup.imbertSilvestreDist_dilation`,
  `KineticTransport.GalileanGroup.imbertSilvestreDist_le_quasiDist`,
  `KineticTransport.GalileanGroup.quasiDist_le_five_mul_imbertSilvestreDist`,
  `KineticTransport.GalileanGroup.isQuasiMetric_imbertSilvestreDist`,
  `KineticTransport.GalileanGroup.exists_eq_imbertSilvestreDist_of_properSpace`,
  `KineticTransport.GalileanGroup.exists_eq_imbertSilvestreDist`,
  `KineticTransport.GalileanGroup.exists_mul_ne_comm_real`,
  `KineticTransport.GalileanGroup.exists_quasiDist_ne_symm_real`.
* **Kolmogorov semidirect products**: `KineticTransport.KolmogorovGroup`,
  `KineticTransport.KolmogorovGroup.inv_mul_eq`, `KineticTransport.KolmogorovGroup.expYB`,
  `KineticTransport.KolmogorovGroup.inv_expYB_sub_mul_t`,
  `KineticTransport.KolmogorovGroup.inv_expYB_sub_mul_ξ`,
  `KineticTransport.galileanShearCLM`,
  `KineticTransport.GalileanGroup.mulEquivKolmogorovGroup`.

## References

* Maria Manfredini, Stefano Pagliarani, Sergio Polidoro, *Intrinsic H\"older spaces for
  fractional kinetic operators*, arXiv:2309.16350 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology
open scoped NNReal

namespace KineticTransport

/-! ### 1. The Galilean Group: Carrier, Algebraic Group Law, and Topological Group Structure
(`def:kt-galilean-group`, `prop:kt-galilean-dilations`) -/

/-- The Galilean phase-space group $\mathbb{G}(E) = \mathbb{R} \times E \times E$ over a type `E`,
with temporal coordinate `t : ℝ`, spatial coordinate `x : E`, and velocity coordinate `v : E`. -/
@[ext]
structure GalileanGroup (E : Type*) where
  /-- Temporal coordinate $t \in \mathbb{R}$. -/
  t : ℝ
  /-- Spatial coordinate $x \in E$. -/
  x : E
  /-- Velocity coordinate $v \in E$. -/
  v : E

namespace GalileanGroup

section Carrier

variable {E : Type*}

/-- Canonical bijection between `GalileanGroup E` and the Cartesian product `ℝ × E × E`. -/
def equivProd : GalileanGroup E ≃ ℝ × E × E where
  toFun z := (z.t, z.x, z.v)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv z := by cases z; rfl
  right_inv p := by rcases p with ⟨_, _, _⟩; rfl

theorem equivProd_def (z : GalileanGroup E) : equivProd z = (z.t, z.x, z.v) := rfl

@[simp, grind =]
theorem equivProd_apply (z : GalileanGroup E) : equivProd z = (z.t, z.x, z.v) := rfl

@[simp, grind =]
theorem equivProd_symm_apply (p : ℝ × E × E) : equivProd.symm p = ⟨p.1, p.2.1, p.2.2⟩ := rfl

end Carrier

section OneStructure

variable {E : Type*} [Zero E]

/-- Identity element `⟨0, 0, 0⟩` of `GalileanGroup E`. -/
instance instOne : One (GalileanGroup E) := ⟨⟨0, 0, 0⟩⟩

/-- Default inhabitant `1` of `GalileanGroup E`. -/
instance instInhabited : Inhabited (GalileanGroup E) := ⟨1⟩

theorem one_def : (1 : GalileanGroup E) = ⟨0, 0, 0⟩ := rfl

@[simp, grind =] theorem one_t : (1 : GalileanGroup E).t = 0 := rfl

@[simp, grind =] theorem one_x : (1 : GalileanGroup E).x = 0 := rfl

@[simp, grind =] theorem one_v : (1 : GalileanGroup E).v = 0 := rfl

end OneStructure

section GroupStructure

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Galilean group multiplication `z₁ * z₂ = ⟨z₁.t + z₂.t, z₁.x + z₂.x + z₂.t • z₁.v, z₁.v + z₂.v⟩`.
-/
instance instMul : Mul (GalileanGroup E) :=
  ⟨fun z₁ z₂ ↦ ⟨z₁.t + z₂.t, z₁.x + z₂.x + z₂.t • z₁.v, z₁.v + z₂.v⟩⟩

/-- Galilean group inversion `z⁻¹ = ⟨-z.t, z.t • z.v - z.x, -z.v⟩`. -/
instance instInv : Inv (GalileanGroup E) :=
  ⟨fun z ↦ ⟨-z.t, z.t • z.v - z.x, -z.v⟩⟩

theorem mul_def (z₁ z₂ : GalileanGroup E) :
    z₁ * z₂ = ⟨z₁.t + z₂.t, z₁.x + z₂.x + z₂.t • z₁.v, z₁.v + z₂.v⟩ := rfl

theorem inv_def (z : GalileanGroup E) : z⁻¹ = ⟨-z.t, z.t • z.v - z.x, -z.v⟩ := rfl

@[simp, grind =] theorem mul_t (z₁ z₂ : GalileanGroup E) : (z₁ * z₂).t = z₁.t + z₂.t := rfl

@[simp, grind =]
theorem mul_x (z₁ z₂ : GalileanGroup E) : (z₁ * z₂).x = z₁.x + z₂.x + z₂.t • z₁.v := rfl

@[simp, grind =] theorem mul_v (z₁ z₂ : GalileanGroup E) : (z₁ * z₂).v = z₁.v + z₂.v := rfl

@[simp, grind =] theorem inv_t (z : GalileanGroup E) : z⁻¹.t = -z.t := rfl

@[simp, grind =] theorem inv_x (z : GalileanGroup E) : z⁻¹.x = z.t • z.v - z.x := rfl

@[simp, grind =] theorem inv_v (z : GalileanGroup E) : z⁻¹.v = -z.v := rfl

/-- Non-abelian Galilean group structure on `GalileanGroup E`. -/
instance instGroup : Group (GalileanGroup E) where
  mul_assoc z₁ z₂ z₃ := by
    ext
    · exact add_assoc z₁.t z₂.t z₃.t
    · simp only [mul_x, mul_t, mul_v, smul_add, add_smul]; abel
    · exact add_assoc z₁.v z₂.v z₃.v
  one_mul z := by ext <;> simp
  mul_one z := by ext <;> simp
  inv_mul_cancel z := by
    ext
    · simp
    · simp only [mul_x, inv_x, inv_v, one_x, smul_neg]; abel
    · simp

/-- Explicit coordinate formula for the left-translated relative position `z₀⁻¹ * z`. -/
theorem inv_mul_eq (z₀ z : GalileanGroup E) :
    z₀⁻¹ * z = ⟨z.t - z₀.t, z.x - z₀.x - (z.t - z₀.t) • z₀.v, z.v - z₀.v⟩ := by
  ext
  · simp [sub_eq_add_neg, add_comm]
  · simp only [mul_x, inv_x, inv_v, smul_neg, sub_smul]; abel
  · simp [sub_eq_add_neg, add_comm]

theorem inv_mul_t (z₀ z : GalileanGroup E) : (z₀⁻¹ * z).t = z.t - z₀.t := by rw [inv_mul_eq]

theorem inv_mul_x (z₀ z : GalileanGroup E) :
    (z₀⁻¹ * z).x = z.x - z₀.x - (z.t - z₀.t) • z₀.v := by rw [inv_mul_eq]

theorem inv_mul_v (z₀ z : GalileanGroup E) : (z₀⁻¹ * z).v = z.v - z₀.v := by rw [inv_mul_eq]

end GroupStructure

section Topology

variable {E : Type*} [TopologicalSpace E]

/-- Product topology on `GalileanGroup E` induced from `ℝ × E × E` via `equivProd`. -/
instance instTopologicalSpace : TopologicalSpace (GalileanGroup E) :=
  TopologicalSpace.induced equivProd inferInstance

/-- Canonical homeomorphism between `GalileanGroup E` and `ℝ × E × E`. -/
def homeomorphProd : GalileanGroup E ≃ₜ ℝ × E × E where
  toEquiv := equivProd
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

theorem homeomorphProd_def (z : GalileanGroup E) : homeomorphProd z = (z.t, z.x, z.v) := rfl

@[simp, grind =]
theorem homeomorphProd_apply (z : GalileanGroup E) : homeomorphProd z = (z.t, z.x, z.v) := rfl

@[simp, grind =]
theorem homeomorphProd_symm_apply (p : ℝ × E × E) :
    homeomorphProd.symm p = ⟨p.1, p.2.1, p.2.2⟩ := rfl

@[simp]
theorem homeomorphProd_toEquiv : (homeomorphProd (E := E)).toEquiv = equivProd := rfl

/-- Continuity of the temporal projection `GalileanGroup.t`. -/
@[continuity, fun_prop]
theorem continuous_t : Continuous (t : GalileanGroup E → ℝ) :=
  continuous_fst.comp homeomorphProd.continuous

/-- Continuity of the spatial projection `GalileanGroup.x`. -/
@[continuity, fun_prop]
theorem continuous_x : Continuous (x : GalileanGroup E → E) :=
  (continuous_fst.comp continuous_snd).comp homeomorphProd.continuous

/-- Continuity of the velocity projection `GalileanGroup.v`. -/
@[continuity, fun_prop]
theorem continuous_v : Continuous (v : GalileanGroup E → E) :=
  (continuous_snd.comp continuous_snd).comp homeomorphProd.continuous

/-- Continuity of the constructor `(t, x, v) ↦ ⟨t, x, v⟩` from `ℝ × E × E`. -/
theorem continuous_mk : Continuous (fun p : ℝ × E × E ↦ (⟨p.1, p.2.1, p.2.2⟩ : GalileanGroup E)) :=
  homeomorphProd.symm.continuous

/-- Continuity of a map into `GalileanGroup E` from continuity of its three coordinate components.
-/
@[fun_prop]
theorem continuous_mk_of_continuous {X : Type*} [TopologicalSpace X] {ft : X → ℝ} {fx fv : X → E}
    (ht : Continuous ft) (hx : Continuous fx) (hv : Continuous fv) :
    Continuous (fun a ↦ (⟨ft a, fx a, fv a⟩ : GalileanGroup E)) :=
  continuous_mk.comp (ht.prodMk (hx.prodMk hv))

end Topology

section TopologicalGroup

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
  [Module ℝ E] [ContinuousSMul ℝ E]

/-- Over a topological real vector space `E`, `GalileanGroup E` is a topological group. -/
instance instIsTopologicalGroup : IsTopologicalGroup (GalileanGroup E) where
  continuous_mul :=
    continuous_mk_of_continuous
      ((continuous_t.comp continuous_fst).add (continuous_t.comp continuous_snd))
      (((continuous_x.comp continuous_fst).add (continuous_x.comp continuous_snd)).add
        ((continuous_t.comp continuous_snd).smul (continuous_v.comp continuous_fst)))
      ((continuous_v.comp continuous_fst).add (continuous_v.comp continuous_snd))
  continuous_inv :=
    continuous_mk_of_continuous continuous_t.neg
      ((continuous_t.smul continuous_v).sub continuous_x) continuous_v.neg

end TopologicalGroup

/-! ### 2. Anisotropic Kinetic Dilations and Integral Curves
(`def:kt-galilean-group`, `prop:kt-galilean-dilations`) -/

section DilationsAndFlows

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Anisotropic kinetic dilation $D_\lambda^{(\theta)}(t, x, v) = (\lambda^\theta t,
\lambda^{\theta + 1} x, \lambda v)$ on `GalileanGroup E`. -/
def dilation (θ lam : ℝ) (z : GalileanGroup E) : GalileanGroup E :=
  ⟨lam ^ θ * z.t, (lam ^ (θ + 1)) • z.x, lam • z.v⟩

theorem dilation_def (θ lam : ℝ) (z : GalileanGroup E) :
    dilation θ lam z = ⟨lam ^ θ * z.t, (lam ^ (θ + 1)) • z.x, lam • z.v⟩ := rfl

@[simp, grind =]
theorem dilation_t (θ lam : ℝ) (z : GalileanGroup E) : (dilation θ lam z).t = lam ^ θ * z.t := rfl

@[simp, grind =]
theorem dilation_x (θ lam : ℝ) (z : GalileanGroup E) :
    (dilation θ lam z).x = (lam ^ (θ + 1)) • z.x := rfl

@[simp, grind =]
theorem dilation_v (θ lam : ℝ) (z : GalileanGroup E) : (dilation θ lam z).v = lam • z.v := rfl

/-- Every anisotropic dilation fixes the group identity `1`. -/
@[simp, grind =]
theorem dilation_one (θ lam : ℝ) : dilation θ lam (1 : GalileanGroup E) = 1 := by ext <;> simp

/-- Dilation at unit scale `lam = 1` is the identity map. -/
@[simp, grind =]
theorem dilation_scale_one (θ : ℝ) (z : GalileanGroup E) : dilation θ 1 z = z := by ext <;> simp

/-- Multiplicative one-parameter action
`dilation θ (lam₁ * lam₂) z = dilation θ lam₁ (dilation θ lam₂ z)` for positive scales. -/
theorem dilation_mul_scale (θ : ℝ) {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (z : GalileanGroup E) :
    dilation θ (lam₁ * lam₂) z = dilation θ lam₁ (dilation θ lam₂ z) := by
  ext
  · simp [Real.mul_rpow hlam₁.le hlam₂.le, mul_assoc]
  · simp [Real.mul_rpow hlam₁.le hlam₂.le, mul_smul]
  · simp [mul_smul]

/-- For `0 < lam`, `dilation θ lam` is a group endomorphism of `GalileanGroup E`. -/
theorem dilation_mul (θ : ℝ) {lam : ℝ} (hlam : 0 < lam) (z₁ z₂ : GalileanGroup E) :
    dilation θ lam (z₁ * z₂) = dilation θ lam z₁ * dilation θ lam z₂ := by
  ext
  · simp [mul_add]
  · simp only [dilation_x, mul_x, dilation_t, dilation_v, smul_add, smul_smul]
    rw [Real.rpow_add hlam θ 1, Real.rpow_one]
    have hsc : lam ^ θ * lam * z₂.t = lam ^ θ * z₂.t * lam := by ring
    rw [hsc]
  · simp [smul_add]

/-- For `0 < lam`, `dilation θ lam` commutes with group inversion. -/
theorem dilation_inv (θ : ℝ) {lam : ℝ} (hlam : 0 < lam) (z : GalileanGroup E) :
    dilation θ lam z⁻¹ = (dilation θ lam z)⁻¹ := by
  apply mul_left_cancel (a := dilation θ lam z)
  rw [← dilation_mul θ hlam, mul_inv_cancel, dilation_one, mul_inv_cancel]

/-- Bundled multiplicative automorphism `MulAut (GalileanGroup E)` induced by `dilation θ lam` for
`0 < lam`, with inverse `dilation θ lam⁻¹`. -/
def dilationMulAut (θ : ℝ) {lam : ℝ} (hlam : 0 < lam) : MulAut (GalileanGroup E) where
  toFun := dilation θ lam
  invFun := dilation θ lam⁻¹
  left_inv z := by
    rw [← dilation_mul_scale θ (inv_pos.mpr hlam) hlam, inv_mul_cancel₀ hlam.ne',
      dilation_scale_one]
  right_inv z := by
    rw [← dilation_mul_scale θ hlam (inv_pos.mpr hlam), mul_inv_cancel₀ hlam.ne',
      dilation_scale_one]
  map_mul' := dilation_mul θ hlam

@[simp, grind =]
theorem dilationMulAut_apply (θ : ℝ) {lam : ℝ} (hlam : 0 < lam) (z : GalileanGroup E) :
    dilationMulAut θ hlam z = dilation θ lam z := rfl

@[simp, grind =]
theorem dilationMulAut_symm_apply (θ : ℝ) {lam : ℝ} (hlam : 0 < lam) (z : GalileanGroup E) :
    (dilationMulAut θ hlam).symm z = dilation θ lam⁻¹ z := rfl

/-- Integral curve $\Phi_{Z_h}^\tau(t, x, v) = (t, x, v + \tau h)$ of the left-invariant velocity
directional derivative $Z_h = h \cdot \nabla_v$. -/
def expZ (h : E) (τ : ℝ) (z : GalileanGroup E) : GalileanGroup E :=
  ⟨z.t, z.x, z.v + τ • h⟩

theorem expZ_def (h : E) (τ : ℝ) (z : GalileanGroup E) :
    expZ h τ z = ⟨z.t, z.x, z.v + τ • h⟩ := rfl

@[simp, grind =] theorem expZ_t (h : E) (τ : ℝ) (z : GalileanGroup E) : (expZ h τ z).t = z.t := rfl

@[simp, grind =] theorem expZ_x (h : E) (τ : ℝ) (z : GalileanGroup E) : (expZ h τ z).x = z.x := rfl

@[simp, grind =]
theorem expZ_v (h : E) (τ : ℝ) (z : GalileanGroup E) : (expZ h τ z).v = z.v + τ • h := rfl

/-- Integral curve $\Phi_Y^\tau(t, x, v) = (t + \tau, x + \tau v, v)$ of the left-invariant
free-transport vector field $Y = \partial_t + v \cdot \nabla_x$. -/
def expY (τ : ℝ) (z : GalileanGroup E) : GalileanGroup E :=
  ⟨z.t + τ, z.x + τ • z.v, z.v⟩

theorem expY_def (τ : ℝ) (z : GalileanGroup E) :
    expY τ z = ⟨z.t + τ, z.x + τ • z.v, z.v⟩ := rfl

@[simp, grind =] theorem expY_t (τ : ℝ) (z : GalileanGroup E) : (expY τ z).t = z.t + τ := rfl

@[simp, grind =]
theorem expY_x (τ : ℝ) (z : GalileanGroup E) : (expY τ z).x = z.x + τ • z.v := rfl

@[simp, grind =] theorem expY_v (τ : ℝ) (z : GalileanGroup E) : (expY τ z).v = z.v := rfl

/-- Right-translation representation `expZ h τ z = z * ⟨0, 0, τ • h⟩`. -/
theorem expZ_eq_mul (h : E) (τ : ℝ) (z : GalileanGroup E) :
    expZ h τ z = z * ⟨0, 0, τ • h⟩ := by ext <;> simp

/-- Right-translation representation `expY τ z = z * ⟨τ, 0, 0⟩`. -/
theorem expY_eq_mul (τ : ℝ) (z : GalileanGroup E) :
    expY τ z = z * ⟨τ, 0, 0⟩ := by ext <;> simp

@[simp, grind =]
theorem expZ_zero (h : E) (z : GalileanGroup E) : expZ h 0 z = z := by ext <;> simp

/-- Additive flow property of `expZ`. -/
theorem expZ_add (h : E) (σ τ : ℝ) (z : GalileanGroup E) :
    expZ h (σ + τ) z = expZ h σ (expZ h τ z) := by
  ext
  · rfl
  · rfl
  · simp only [expZ_v, add_smul]; abel

@[simp, grind =]
theorem expY_zero (z : GalileanGroup E) : expY 0 z = z := by ext <;> simp

/-- Additive flow property of `expY`. -/
theorem expY_add (σ τ : ℝ) (z : GalileanGroup E) :
    expY (σ + τ) z = expY σ (expY τ z) := by
  ext
  · simp [add_assoc, add_comm σ τ]
  · simp only [expY_x, expY_v, add_smul]; abel
  · rfl

/-- Left-translation equivariance of `expZ`. -/
theorem mul_expZ (h : E) (τ : ℝ) (z₀ z : GalileanGroup E) :
    z₀ * expZ h τ z = expZ h τ (z₀ * z) := by
  rw [expZ_eq_mul, expZ_eq_mul, mul_assoc]

/-- Left-translation equivariance of `expY`. -/
theorem mul_expY (τ : ℝ) (z₀ z : GalileanGroup E) :
    z₀ * expY τ z = expY τ (z₀ * z) := by
  rw [expY_eq_mul, expY_eq_mul, mul_assoc]

/-- Exact four-step Hörmander commutator loop identity generating pure spatial translations along
$[Z_w, Y] = w \cdot \nabla_x$. -/
theorem expY_neg_expZ_neg_expY_expZ (σ τ : ℝ) (w : E) (z : GalileanGroup E) :
    expY (-σ) (expZ (-w) τ (expY σ (expZ w τ z))) = ⟨z.t, z.x + (σ * τ) • w, z.v⟩ := by
  ext
  · simp
  · simp only [expY_x, expZ_x, expZ_v, expY_v, smul_add, smul_neg, neg_smul, smul_smul]; abel
  · simp [smul_neg]

/-- Anisotropic $\theta$-scaled commutator loop (`0 < θ`, `0 ≤ τ`) generating displacement
`(τ ^ (θ + 1)) • w` in the spatial variable. -/
theorem exp_commutator_loop {θ τ : ℝ} (hθ : 0 < θ) (hτ : 0 ≤ τ) (w : E) (z : GalileanGroup E) :
    expY (-(τ ^ θ)) (expZ (-w) τ (expY (τ ^ θ) (expZ w τ z))) =
      ⟨z.t, z.x + (τ ^ (θ + 1)) • w, z.v⟩ := by
  rw [expY_neg_expZ_neg_expY_expZ]
  have hpow : τ ^ θ * τ = τ ^ (θ + 1) := by
    rw [Real.rpow_add' hτ (by linarith : θ + 1 ≠ 0), Real.rpow_one]
  rw [hpow]

end DilationsAndFlows

/-! ### 3. Homogeneous Norm, Left-Invariant Quasi-Distance, and Imbert–Silvestre Distance
(`def:kt-galilean-distances`, `thm:kt-imbert-silvestre-quasimetric`) -/

section HomNormBasic

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The $\theta$-homogeneous norm $\|z\|_\theta = |t|^{1/\theta} + \|x\|^{1/(\theta+1)} + \|v\|$ on
`GalileanGroup E`. -/
def homNorm (θ : ℝ) (z : GalileanGroup E) : ℝ :=
  |z.t| ^ (1 / θ) + ‖z.x‖ ^ (1 / (θ + 1)) + ‖z.v‖

theorem homNorm_def (θ : ℝ) (z : GalileanGroup E) :
    homNorm θ z = |z.t| ^ (1 / θ) + ‖z.x‖ ^ (1 / (θ + 1)) + ‖z.v‖ := rfl

/-- Explicit quasi-triangle constant `max 1 (2 ^ (1 / θ - 1)) + 1` for `homNorm θ` and
`quasiDist θ`. -/
def quasiTriangleConst (θ : ℝ) : ℝ :=
  max 1 ((2 : ℝ) ^ (1 / θ - 1)) + 1

theorem quasiTriangleConst_def (θ : ℝ) :
    quasiTriangleConst θ = max 1 ((2 : ℝ) ^ (1 / θ - 1)) + 1 := rfl

/-- `quasiTriangleConst θ` is always at least `2`. -/
theorem two_le_quasiTriangleConst (θ : ℝ) : 2 ≤ quasiTriangleConst θ := by
  linarith [le_max_left 1 ((2 : ℝ) ^ (1 / θ - 1)), quasiTriangleConst_def θ]

/-- `quasiTriangleConst θ` is always at least `1`. -/
theorem one_le_quasiTriangleConst (θ : ℝ) : 1 ≤ quasiTriangleConst θ := by
  linarith [two_le_quasiTriangleConst θ]

/-- Nonnegativity of `homNorm θ z`. -/
theorem homNorm_nonneg (θ : ℝ) (z : GalileanGroup E) : 0 ≤ homNorm θ z := by
  rw [homNorm_def]; positivity

/-- For `0 < θ`, `homNorm θ 1 = 0`. -/
theorem homNorm_one {θ : ℝ} (hθ : 0 < θ) : homNorm θ (1 : GalileanGroup E) = 0 := by
  rw [homNorm_def, one_t, one_x, one_v, abs_zero, norm_zero,
    Real.zero_rpow (one_div_ne_zero hθ.ne'),
    Real.zero_rpow (one_div_ne_zero (by linarith : θ + 1 ≠ 0))]
  ring

end HomNormBasic

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left-invariant $\theta$-homogeneous quasi-distance `quasiDist θ z₁ z₂ = homNorm θ (z₂⁻¹ * z₁)`.
-/
def quasiDist (θ : ℝ) (z₁ z₂ : GalileanGroup E) : ℝ :=
  homNorm θ (z₂⁻¹ * z₁)

theorem quasiDist_def (θ : ℝ) (z₁ z₂ : GalileanGroup E) :
    quasiDist θ z₁ z₂ = homNorm θ (z₂⁻¹ * z₁) := rfl

/-- Explicit coordinate formula for `quasiDist θ z₁ z₂`. -/
theorem quasiDist_eq_add (θ : ℝ) (z₁ z₂ : GalileanGroup E) :
    quasiDist θ z₁ z₂ =
      |z₁.t - z₂.t| ^ (1 / θ) +
        ‖z₁.x - z₂.x - (z₁.t - z₂.t) • z₂.v‖ ^ (1 / (θ + 1)) + ‖z₁.v - z₂.v‖ := by
  rw [quasiDist_def, inv_mul_eq, homNorm_def]

/-- Degree-`1` homogeneity `homNorm θ (dilation θ lam z) = lam * homNorm θ z` (`0 < θ`, `0 < lam`).
-/
theorem homNorm_dilation {θ lam : ℝ} (hθ : 0 < θ) (hlam : 0 < lam) (z : GalileanGroup E) :
    homNorm θ (dilation θ lam z) = lam * homNorm θ z := by
  have hθ1 : 0 < θ + 1 := by linarith
  have hlamθ : 0 ≤ lam ^ θ := Real.rpow_nonneg hlam.le θ
  have hlamθ1 : 0 ≤ lam ^ (θ + 1) := Real.rpow_nonneg hlam.le (θ + 1)
  rw [homNorm_def, homNorm_def, dilation_t, dilation_x, dilation_v, abs_mul, abs_of_nonneg hlamθ,
    norm_smul, Real.norm_of_nonneg hlamθ1, norm_smul, Real.norm_of_nonneg hlam.le,
    Real.mul_rpow hlamθ (abs_nonneg _), Real.mul_rpow hlamθ1 (norm_nonneg _),
    ← Real.rpow_mul hlam.le, ← Real.rpow_mul hlam.le, mul_one_div_cancel hθ.ne',
    mul_one_div_cancel hθ1.ne', Real.rpow_one]
  ring

private lemma rpow_abs_mul_le_weighted {θ : ℝ} (hθ : 0 < θ) (s : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (|s| * a) ^ (1 / (θ + 1)) ≤
      (θ / (θ + 1)) * |s| ^ (1 / θ) + (1 / (θ + 1)) * a := by
  have hθ1 : 0 < θ + 1 := by linarith
  have hw_sum : θ / (θ + 1) + 1 / (θ + 1) = 1 := by rw [← add_div, div_self hθ1.ne']
  have hrewrite : (|s| * a) ^ (1 / (θ + 1)) =
      (|s| ^ (1 / θ)) ^ (θ / (θ + 1)) * a ^ (1 / (θ + 1)) := by
    rw [Real.mul_rpow (abs_nonneg s) ha, ← Real.rpow_mul (abs_nonneg s)]
    have hexp : 1 / θ * (θ / (θ + 1)) = 1 / (θ + 1) := by field_simp [hθ.ne', hθ1.ne']
    rw [hexp]
  rw [hrewrite]
  exact Real.geom_mean_le_arith_mean2_weighted (by positivity) (by positivity)
    (Real.rpow_nonneg (abs_nonneg s) _) ha hw_sum

private lemma rpow_abs_mul_le_add {θ : ℝ} (hθ : 0 < θ) (s : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (|s| * a) ^ (1 / (θ + 1)) ≤ |s| ^ (1 / θ) + a := by
  have hθ1 : 0 < θ + 1 := by linarith
  have hw₁ : θ / (θ + 1) ≤ 1 := (div_le_one hθ1).mpr (by linarith)
  have hw₂ : 1 / (θ + 1) ≤ 1 := (div_le_one hθ1).mpr (by linarith)
  calc (|s| * a) ^ (1 / (θ + 1))
    _ ≤ (θ / (θ + 1)) * |s| ^ (1 / θ) + (1 / (θ + 1)) * a := rpow_abs_mul_le_weighted hθ s ha
    _ ≤ 1 * |s| ^ (1 / θ) + 1 * a :=
      add_le_add (mul_le_mul_of_nonneg_right hw₁ (by positivity))
        (mul_le_mul_of_nonneg_right hw₂ ha)
    _ = |s| ^ (1 / θ) + a := by ring

private lemma rpow_add_le_max_const {θ : ℝ} (hθ : 0 < θ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (1 / θ) ≤ max 1 ((2 : ℝ) ^ (1 / θ - 1)) * (a ^ (1 / θ) + b ^ (1 / θ)) := by
  rcases le_or_gt (1 / θ) 1 with hle | hgt
  · calc (a + b) ^ (1 / θ)
      _ ≤ a ^ (1 / θ) + b ^ (1 / θ) := Real.rpow_add_le_add_rpow ha hb (by positivity) hle
      _ = 1 * (a ^ (1 / θ) + b ^ (1 / θ)) := (one_mul _).symm
      _ ≤ max 1 ((2 : ℝ) ^ (1 / θ - 1)) * (a ^ (1 / θ) + b ^ (1 / θ)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · lift a to ℝ≥0 using ha
    lift b to ℝ≥0 using hb
    have hnn := NNReal.rpow_add_le_mul_rpow_add_rpow a b hgt.le
    have hreal : ((a : ℝ) + b) ^ (1 / θ) ≤
        (2 : ℝ) ^ (1 / θ - 1) * ((a : ℝ) ^ (1 / θ) + (b : ℝ) ^ (1 / θ)) := by exact_mod_cast hnn
    exact hreal.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- Inversion bound `homNorm θ z⁻¹ ≤ 2 * homNorm θ z` for `0 < θ`. -/
theorem homNorm_inv_le {θ : ℝ} (hθ : 0 < θ) (z : GalileanGroup E) :
    homNorm θ z⁻¹ ≤ 2 * homNorm θ z := by
  have hp0 : 0 ≤ 1 / (θ + 1) := by positivity
  have hp1 : 1 / (θ + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hx : ‖z.t • z.v - z.x‖ ^ (1 / (θ + 1)) ≤
      |z.t| ^ (1 / θ) + ‖z.x‖ ^ (1 / (θ + 1)) + ‖z.v‖ := by
    calc ‖z.t • z.v - z.x‖ ^ (1 / (θ + 1))
      _ ≤ (‖z.t • z.v‖ + ‖z.x‖) ^ (1 / (θ + 1)) :=
        Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hp0
      _ ≤ ‖z.t • z.v‖ ^ (1 / (θ + 1)) + ‖z.x‖ ^ (1 / (θ + 1)) :=
        Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hp0 hp1
      _ = (|z.t| * ‖z.v‖) ^ (1 / (θ + 1)) + ‖z.x‖ ^ (1 / (θ + 1)) := by
        rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (|z.t| ^ (1 / θ) + ‖z.v‖) + ‖z.x‖ ^ (1 / (θ + 1)) :=
        add_le_add (rpow_abs_mul_le_add hθ z.t (norm_nonneg _)) le_rfl
      _ = |z.t| ^ (1 / θ) + ‖z.x‖ ^ (1 / (θ + 1)) + ‖z.v‖ := by ring
  rw [homNorm_def, homNorm_def, inv_t, inv_x, inv_v, abs_neg, norm_neg]
  have ht0 : 0 ≤ |z.t| ^ (1 / θ) := by positivity
  have hx0 : 0 ≤ ‖z.x‖ ^ (1 / (θ + 1)) := by positivity
  have hv0 : 0 ≤ ‖z.v‖ := norm_nonneg _
  linarith

/-- Quasi-subadditivity `homNorm θ (z₁ * z₂) ≤ quasiTriangleConst θ * (homNorm θ z₁ + homNorm θ z₂)`
for `0 < θ`. -/
theorem homNorm_mul_le {θ : ℝ} (hθ : 0 < θ) (z₁ z₂ : GalileanGroup E) :
    homNorm θ (z₁ * z₂) ≤ quasiTriangleConst θ * (homNorm θ z₁ + homNorm θ z₂) := by
  let K : ℝ := max 1 ((2 : ℝ) ^ (1 / θ - 1))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hp0 : 0 ≤ 1 / (θ + 1) := by positivity
  have hp1 : 1 / (θ + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have ht : |z₁.t + z₂.t| ^ (1 / θ) ≤ K * (|z₁.t| ^ (1 / θ) + |z₂.t| ^ (1 / θ)) := by
    calc |z₁.t + z₂.t| ^ (1 / θ)
      _ ≤ (|z₁.t| + |z₂.t|) ^ (1 / θ) :=
        Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) (by positivity)
      _ ≤ K * (|z₁.t| ^ (1 / θ) + |z₂.t| ^ (1 / θ)) :=
        rpow_add_le_max_const hθ (abs_nonneg _) (abs_nonneg _)
  have hx : ‖z₁.x + z₂.x + z₂.t • z₁.v‖ ^ (1 / (θ + 1)) ≤
      ‖z₁.x‖ ^ (1 / (θ + 1)) + ‖z₂.x‖ ^ (1 / (θ + 1)) + |z₂.t| ^ (1 / θ) + ‖z₁.v‖ := by
    calc ‖z₁.x + z₂.x + z₂.t • z₁.v‖ ^ (1 / (θ + 1))
      _ ≤ (‖z₁.x + z₂.x‖ + ‖z₂.t • z₁.v‖) ^ (1 / (θ + 1)) :=
        Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hp0
      _ ≤ ‖z₁.x + z₂.x‖ ^ (1 / (θ + 1)) + ‖z₂.t • z₁.v‖ ^ (1 / (θ + 1)) :=
        Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hp0 hp1
      _ ≤ (‖z₁.x‖ + ‖z₂.x‖) ^ (1 / (θ + 1)) + (|z₂.t| * ‖z₁.v‖) ^ (1 / (θ + 1)) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hp0) le_rfl
      _ ≤ (‖z₁.x‖ ^ (1 / (θ + 1)) + ‖z₂.x‖ ^ (1 / (θ + 1))) + (|z₂.t| ^ (1 / θ) + ‖z₁.v‖) :=
        add_le_add (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hp0 hp1)
          (rpow_abs_mul_le_add hθ z₂.t (norm_nonneg _))
      _ = ‖z₁.x‖ ^ (1 / (θ + 1)) + ‖z₂.x‖ ^ (1 / (θ + 1)) + |z₂.t| ^ (1 / θ) + ‖z₁.v‖ := by ring
  have hv : ‖z₁.v + z₂.v‖ ≤ ‖z₁.v‖ + ‖z₂.v‖ := norm_add_le _ _
  have ht1 : 0 ≤ |z₁.t| ^ (1 / θ) := by positivity
  have ht2 : 0 ≤ |z₂.t| ^ (1 / θ) := by positivity
  have hx1 : 0 ≤ ‖z₁.x‖ ^ (1 / (θ + 1)) := by positivity
  have hx2 : 0 ≤ ‖z₂.x‖ ^ (1 / (θ + 1)) := by positivity
  have hv1 : 0 ≤ ‖z₁.v‖ := norm_nonneg _
  have hv2 : 0 ≤ ‖z₂.v‖ := norm_nonneg _
  rw [homNorm_def, homNorm_def, homNorm_def, mul_t, mul_x, mul_v, quasiTriangleConst_def]
  change |z₁.t + z₂.t| ^ (1 / θ) + ‖z₁.x + z₂.x + z₂.t • z₁.v‖ ^ (1 / (θ + 1)) + ‖z₁.v + z₂.v‖ ≤
    (K + 1) * ((|z₁.t| ^ (1 / θ) + ‖z₁.x‖ ^ (1 / (θ + 1)) + ‖z₁.v‖) +
      (|z₂.t| ^ (1 / θ) + ‖z₂.x‖ ^ (1 / (θ + 1)) + ‖z₂.v‖))
  nlinarith

/-- Nonnegativity of `quasiDist θ z₁ z₂`. -/
theorem quasiDist_nonneg (θ : ℝ) (z₁ z₂ : GalileanGroup E) : 0 ≤ quasiDist θ z₁ z₂ :=
  homNorm_nonneg θ _

/-- For `0 < θ`, `quasiDist θ z z = 0`. -/
theorem quasiDist_self {θ : ℝ} (hθ : 0 < θ) (z : GalileanGroup E) : quasiDist θ z z = 0 := by
  rw [quasiDist_def, inv_mul_cancel, homNorm_one hθ]

/-- Left-translation invariance of `quasiDist θ`. -/
@[simp, grind =]
theorem quasiDist_mul_left (θ : ℝ) (g z₁ z₂ : GalileanGroup E) :
    quasiDist θ (g * z₁) (g * z₂) = quasiDist θ z₁ z₂ := by
  rw [quasiDist_def, mul_inv_rev, mul_assoc, inv_mul_cancel_left, ← quasiDist_def]

/-- Degree-`1` dilation homogeneity of `quasiDist θ` (`0 < θ`, `0 < lam`). -/
theorem quasiDist_dilation {θ lam : ℝ} (hθ : 0 < θ) (hlam : 0 < lam)
    (z₁ z₂ : GalileanGroup E) :
    quasiDist θ (dilation θ lam z₁) (dilation θ lam z₂) = lam * quasiDist θ z₁ z₂ := by
  rw [quasiDist_def, ← dilation_inv θ hlam, ← dilation_mul θ hlam, homNorm_dilation hθ hlam,
    ← quasiDist_def]

/-- Quasi-symmetry bound `quasiDist θ z₂ z₁ ≤ 2 * quasiDist θ z₁ z₂` for `0 < θ`. -/
theorem quasiDist_symm_le {θ : ℝ} (hθ : 0 < θ) (z₁ z₂ : GalileanGroup E) :
    quasiDist θ z₂ z₁ ≤ 2 * quasiDist θ z₁ z₂ := by
  have hinv : z₁⁻¹ * z₂ = (z₂⁻¹ * z₁)⁻¹ := by simp [mul_inv_rev]
  rw [quasiDist_def, hinv, quasiDist_def]
  exact homNorm_inv_le hθ (z₂⁻¹ * z₁)

/-- Quasi-triangle inequality for `quasiDist θ` (`0 < θ`). -/
theorem quasiDist_triangle {θ : ℝ} (hθ : 0 < θ) (z₁ z₂ z₃ : GalileanGroup E) :
    quasiDist θ z₁ z₃ ≤ quasiTriangleConst θ * (quasiDist θ z₁ z₂ + quasiDist θ z₂ z₃) := by
  have hmul : z₃⁻¹ * z₁ = (z₃⁻¹ * z₂) * (z₂⁻¹ * z₁) := by simp [mul_assoc]
  rw [quasiDist_def, hmul, quasiDist_def, quasiDist_def, add_comm (homNorm θ (z₂⁻¹ * z₁))]
  exact homNorm_mul_le hθ (z₃⁻¹ * z₂) (z₂⁻¹ * z₁)

/-- The symmetric Imbert–Silvestre distance on `GalileanGroup E`:
`⨅ w : E, max (max (|z₁.t - z₂.t| ^ (1 / θ)) (‖z₁.x - z₂.x - (z₁.t - z₂.t) • w‖ ^ (1 / (1 + θ))))
  (max ‖z₁.v - w‖ ‖z₂.v - w‖)`. -/
def imbertSilvestreDist (θ : ℝ) (z₁ z₂ : GalileanGroup E) : ℝ :=
  ⨅ w : E,
    max (max (|z₁.t - z₂.t| ^ (1 / θ)) (‖z₁.x - z₂.x - (z₁.t - z₂.t) • w‖ ^ (1 / (1 + θ))))
      (max ‖z₁.v - w‖ ‖z₂.v - w‖)

theorem imbertSilvestreDist_def (θ : ℝ) (z₁ z₂ : GalileanGroup E) :
    imbertSilvestreDist θ z₁ z₂ =
      ⨅ w : E,
        max (max (|z₁.t - z₂.t| ^ (1 / θ)) (‖z₁.x - z₂.x - (z₁.t - z₂.t) • w‖ ^ (1 / (1 + θ))))
          (max ‖z₁.v - w‖ ‖z₂.v - w‖) := rfl

private def imbertSilvestreObj (θ : ℝ) (z₁ z₂ : GalileanGroup E) (w : E) : ℝ :=
  max (max (|z₁.t - z₂.t| ^ (1 / θ)) (‖z₁.x - z₂.x - (z₁.t - z₂.t) • w‖ ^ (1 / (1 + θ))))
    (max ‖z₁.v - w‖ ‖z₂.v - w‖)

private lemma norm_sub_le_imbertSilvestreObj_left (θ : ℝ) (z₁ z₂ : GalileanGroup E) (w : E) :
    ‖z₁.v - w‖ ≤ imbertSilvestreObj θ z₁ z₂ w :=
  (le_max_left _ _).trans (le_max_right _ _)

private lemma norm_sub_le_imbertSilvestreObj_right (θ : ℝ) (z₁ z₂ : GalileanGroup E) (w : E) :
    ‖z₂.v - w‖ ≤ imbertSilvestreObj θ z₁ z₂ w :=
  (le_max_right _ _).trans (le_max_right _ _)

private lemma imbertSilvestreObj_nonneg (θ : ℝ) (z₁ z₂ : GalileanGroup E) (w : E) :
    0 ≤ imbertSilvestreObj θ z₁ z₂ w :=
  (norm_nonneg _).trans (norm_sub_le_imbertSilvestreObj_left θ z₁ z₂ w)

/-- The range of the objective defining `imbertSilvestreDist θ z₁ z₂` is bounded below by `0`. -/
theorem bddBelow_imbertSilvestreDist (θ : ℝ) (z₁ z₂ : GalileanGroup E) :
    BddBelow (Set.range fun w : E ↦
      max (max (|z₁.t - z₂.t| ^ (1 / θ)) (‖z₁.x - z₂.x - (z₁.t - z₂.t) • w‖ ^ (1 / (1 + θ))))
        (max ‖z₁.v - w‖ ‖z₂.v - w‖)) :=
  ⟨0, by rintro _ ⟨w, rfl⟩; exact imbertSilvestreObj_nonneg θ z₁ z₂ w⟩

/-- Nonnegativity of `imbertSilvestreDist θ z₁ z₂`. -/
theorem imbertSilvestreDist_nonneg (θ : ℝ) (z₁ z₂ : GalileanGroup E) :
    0 ≤ imbertSilvestreDist θ z₁ z₂ :=
  le_ciInf fun w ↦ imbertSilvestreObj_nonneg θ z₁ z₂ w

/-- Exact symmetry `imbertSilvestreDist θ z₁ z₂ = imbertSilvestreDist θ z₂ z₁`. -/
theorem imbertSilvestreDist_symm (θ : ℝ) (z₁ z₂ : GalileanGroup E) :
    imbertSilvestreDist θ z₁ z₂ = imbertSilvestreDist θ z₂ z₁ := by
  rw [imbertSilvestreDist_def, imbertSilvestreDist_def]
  refine iInf_congr fun w ↦ ?_
  have ht : |z₁.t - z₂.t| = |z₂.t - z₁.t| := abs_sub_comm _ _
  have hx : z₂.x - z₁.x - (z₂.t - z₁.t) • w = -(z₁.x - z₂.x - (z₁.t - z₂.t) • w) := by
    simp only [sub_smul]; abel
  rw [ht, hx, norm_neg, max_comm ‖z₁.v - w‖ ‖z₂.v - w‖]

/-- Left-translation invariance of `imbertSilvestreDist θ`. -/
@[simp, grind =]
theorem imbertSilvestreDist_mul_left (θ : ℝ) (g z₁ z₂ : GalileanGroup E) :
    imbertSilvestreDist θ (g * z₁) (g * z₂) = imbertSilvestreDist θ z₁ z₂ := by
  rw [imbertSilvestreDist_def, imbertSilvestreDist_def]
  let e : E ≃ E :=
    { toFun := fun w ↦ g.v + w
      invFun := fun w ↦ -g.v + w
      left_inv := neg_add_cancel_left g.v
      right_inv := add_neg_cancel_left g.v }
  refine (e.iInf_congr fun w ↦ ?_).symm
  dsimp [e]
  simp only [add_sub_add_left_eq_sub]
  have hx : g.x + z₁.x + z₁.t • g.v - (g.x + z₂.x + z₂.t • g.v) - (z₁.t - z₂.t) • (g.v + w) =
      z₁.x - z₂.x - (z₁.t - z₂.t) • w := by
    simp only [smul_add, sub_smul]; abel
  rw [hx]

/-- Degree-`1` dilation homogeneity of `imbertSilvestreDist θ` (`0 < θ`, `0 < lam`). -/
theorem imbertSilvestreDist_dilation {θ lam : ℝ} (hθ : 0 < θ) (hlam : 0 < lam)
    (z₁ z₂ : GalileanGroup E) :
    imbertSilvestreDist θ (dilation θ lam z₁) (dilation θ lam z₂) =
      lam * imbertSilvestreDist θ z₁ z₂ := by
  have hθ1 : 0 < 1 + θ := by linarith
  have hlamθ : 0 ≤ lam ^ θ := Real.rpow_nonneg hlam.le θ
  have hlamθ1 : 0 ≤ lam ^ (1 + θ) := Real.rpow_nonneg hlam.le (1 + θ)
  let e : E ≃ E :=
    { toFun := fun w ↦ lam • w
      invFun := fun w ↦ lam⁻¹ • w
      left_inv := fun w ↦ by dsimp; rw [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
      right_inv := fun w ↦ by dsimp; rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul] }
  rw [imbertSilvestreDist_def, imbertSilvestreDist_def,
    ← (e.iInf_congr fun _ ↦ rfl), Real.mul_iInf_of_nonneg hlam.le]
  refine iInf_congr fun w ↦ ?_
  dsimp [e]
  have ht : |lam ^ θ * z₁.t - lam ^ θ * z₂.t| ^ (1 / θ) = lam * |z₁.t - z₂.t| ^ (1 / θ) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hlamθ, Real.mul_rpow hlamθ (abs_nonneg _),
      ← Real.rpow_mul hlam.le, mul_one_div_cancel hθ.ne', Real.rpow_one]
  have hx_vec : (lam ^ (θ + 1)) • z₁.x - (lam ^ (θ + 1)) • z₂.x -
      (lam ^ θ * z₁.t - lam ^ θ * z₂.t) • (lam • w) =
      (lam ^ (1 + θ)) • (z₁.x - z₂.x - (z₁.t - z₂.t) • w) := by
    have hpow : lam ^ θ * lam = lam ^ (1 + θ) := by
      rw [add_comm 1 θ, Real.rpow_add hlam θ 1, Real.rpow_one]
    have hsc : (lam ^ θ * z₁.t - lam ^ θ * z₂.t) • (lam • w) =
        (lam ^ (1 + θ)) • ((z₁.t - z₂.t) • w) := by
      rw [← mul_sub, smul_smul, smul_smul, ← hpow]; ring_nf
    rw [add_comm θ 1, hsc, ← smul_sub, ← smul_sub]
  have hx : ‖(lam ^ (θ + 1)) • z₁.x - (lam ^ (θ + 1)) • z₂.x -
      (lam ^ θ * z₁.t - lam ^ θ * z₂.t) • (lam • w)‖ ^ (1 / (1 + θ)) =
      lam * ‖z₁.x - z₂.x - (z₁.t - z₂.t) • w‖ ^ (1 / (1 + θ)) := by
    rw [hx_vec, norm_smul, Real.norm_of_nonneg hlamθ1, Real.mul_rpow hlamθ1 (norm_nonneg _),
      ← Real.rpow_mul hlam.le, mul_one_div_cancel hθ1.ne', Real.rpow_one]
  have hv1 : ‖lam • z₁.v - lam • w‖ = lam * ‖z₁.v - w‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hlam.le]
  have hv2 : ‖lam • z₂.v - lam • w‖ = lam * ‖z₂.v - w‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hlam.le]
  rw [ht, hx, hv1, hv2, ← mul_max_of_nonneg _ _ hlam.le, ← mul_max_of_nonneg _ _ hlam.le,
    ← mul_max_of_nonneg _ _ hlam.le]

/-- Upper comparison `imbertSilvestreDist θ z₁ z₂ ≤ quasiDist θ z₁ z₂` obtained at `w = z₂.v`. -/
theorem imbertSilvestreDist_le_quasiDist (θ : ℝ) (z₁ z₂ : GalileanGroup E) :
    imbertSilvestreDist θ z₁ z₂ ≤ quasiDist θ z₁ z₂ := by
  refine (ciInf_le (bddBelow_imbertSilvestreDist θ z₁ z₂) z₂.v).trans ?_
  rw [quasiDist_eq_add, add_comm 1 θ, sub_self, norm_zero]
  have ht0 : 0 ≤ |z₁.t - z₂.t| ^ (1 / θ) := by positivity
  have hx0 : 0 ≤ ‖z₁.x - z₂.x - (z₁.t - z₂.t) • z₂.v‖ ^ (1 / (θ + 1)) := by positivity
  have hv0 : 0 ≤ ‖z₁.v - z₂.v‖ := norm_nonneg _
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> linarith

/-- For `0 < θ`, `imbertSilvestreDist θ z z = 0`. -/
theorem imbertSilvestreDist_self {θ : ℝ} (hθ : 0 < θ) (z : GalileanGroup E) :
    imbertSilvestreDist θ z z = 0 :=
  le_antisymm ((imbertSilvestreDist_le_quasiDist θ z z).trans_eq (quasiDist_self hθ z))
    (imbertSilvestreDist_nonneg θ z z)

/-- Sharp lower comparison `quasiDist θ z₁ z₂ ≤ 5 * imbertSilvestreDist θ z₁ z₂` for `0 < θ`. -/
theorem quasiDist_le_five_mul_imbertSilvestreDist {θ : ℝ} (hθ : 0 < θ)
    (z₁ z₂ : GalileanGroup E) :
    quasiDist θ z₁ z₂ ≤ 5 * imbertSilvestreDist θ z₁ z₂ := by
  have hpoint : ∀ w : E, quasiDist θ z₁ z₂ / 5 ≤ imbertSilvestreObj θ z₁ z₂ w := fun w ↦ by
    let M : ℝ := imbertSilvestreObj θ z₁ z₂ w
    have hθ1 : 0 < θ + 1 := by linarith
    have hp0 : 0 ≤ 1 / (θ + 1) := by positivity
    have hp1 : 1 / (θ + 1) ≤ 1 := (div_le_one hθ1).mpr (by linarith)
    have hT1 : |z₁.t - z₂.t| ^ (1 / θ) ≤ M := (le_max_left _ _).trans (le_max_left _ _)
    have hT2 : ‖z₁.x - z₂.x - (z₁.t - z₂.t) • w‖ ^ (1 / (θ + 1)) ≤ M := by
      rw [add_comm θ 1]; exact (le_max_right _ _).trans (le_max_left _ _)
    have hT3 : ‖z₁.v - w‖ ≤ M := norm_sub_le_imbertSilvestreObj_left θ z₁ z₂ w
    have hT4 : ‖z₂.v - w‖ ≤ M := norm_sub_le_imbertSilvestreObj_right θ z₁ z₂ w
    have hv_bound : ‖z₁.v - z₂.v‖ ≤ 2 * M := by
      have hv_split : z₁.v - z₂.v = (z₁.v - w) - (z₂.v - w) := by abel
      calc ‖z₁.v - z₂.v‖ = ‖(z₁.v - w) - (z₂.v - w)‖ := by rw [hv_split]
        _ ≤ ‖z₁.v - w‖ + ‖z₂.v - w‖ := norm_sub_le _ _
        _ ≤ 2 * M := by linarith
    have hx_bound : ‖z₁.x - z₂.x - (z₁.t - z₂.t) • z₂.v‖ ^ (1 / (θ + 1)) ≤ 2 * M := by
      have hx_split : z₁.x - z₂.x - (z₁.t - z₂.t) • z₂.v =
          (z₁.x - z₂.x - (z₁.t - z₂.t) • w) + (z₁.t - z₂.t) • (w - z₂.v) := by
        rw [smul_sub]; abel
      have hcross : (|z₁.t - z₂.t| * ‖w - z₂.v‖) ^ (1 / (θ + 1)) ≤ M := by
        have hw_sum : θ / (θ + 1) + 1 / (θ + 1) = 1 := by rw [← add_div, div_self hθ1.ne']
        calc (|z₁.t - z₂.t| * ‖w - z₂.v‖) ^ (1 / (θ + 1))
          _ ≤ (θ / (θ + 1)) * |z₁.t - z₂.t| ^ (1 / θ) + (1 / (θ + 1)) * ‖w - z₂.v‖ :=
            rpow_abs_mul_le_weighted hθ (z₁.t - z₂.t) (norm_nonneg _)
          _ = (θ / (θ + 1)) * |z₁.t - z₂.t| ^ (1 / θ) + (1 / (θ + 1)) * ‖z₂.v - w‖ := by
            rw [norm_sub_rev]
          _ ≤ (θ / (θ + 1)) * M + (1 / (θ + 1)) * M :=
            add_le_add (mul_le_mul_of_nonneg_left hT1 (by positivity))
              (mul_le_mul_of_nonneg_left hT4 (by positivity))
          _ = M := by rw [← add_mul, hw_sum, one_mul]
      calc ‖z₁.x - z₂.x - (z₁.t - z₂.t) • z₂.v‖ ^ (1 / (θ + 1))
        _ = ‖(z₁.x - z₂.x - (z₁.t - z₂.t) • w) + (z₁.t - z₂.t) • (w - z₂.v)‖ ^ (1 / (θ + 1)) := by
          rw [hx_split]
        _ ≤ (‖z₁.x - z₂.x - (z₁.t - z₂.t) • w‖ + ‖(z₁.t - z₂.t) • (w - z₂.v)‖) ^ (1 / (θ + 1)) :=
          Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hp0
        _ ≤ ‖z₁.x - z₂.x - (z₁.t - z₂.t) • w‖ ^ (1 / (θ + 1)) +
              ‖(z₁.t - z₂.t) • (w - z₂.v)‖ ^ (1 / (θ + 1)) :=
          Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hp0 hp1
        _ = ‖z₁.x - z₂.x - (z₁.t - z₂.t) • w‖ ^ (1 / (θ + 1)) +
              (|z₁.t - z₂.t| * ‖w - z₂.v‖) ^ (1 / (θ + 1)) := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ M + M := add_le_add hT2 hcross
        _ = 2 * M := by ring
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 5), quasiDist_eq_add]
    linarith
  have hinf : quasiDist θ z₁ z₂ / 5 ≤ imbertSilvestreDist θ z₁ z₂ := le_ciInf hpoint
  linarith

/-- Quasi-triangle inequality for `imbertSilvestreDist θ` with constant
`5 * quasiTriangleConst θ`. -/
theorem imbertSilvestreDist_triangle {θ : ℝ} (hθ : 0 < θ) (z₁ z₂ z₃ : GalileanGroup E) :
    imbertSilvestreDist θ z₁ z₃ ≤
      (5 * quasiTriangleConst θ) * (imbertSilvestreDist θ z₁ z₂ + imbertSilvestreDist θ z₂ z₃) := by
  have hC : 0 ≤ quasiTriangleConst θ := zero_le_one.trans (one_le_quasiTriangleConst θ)
  calc imbertSilvestreDist θ z₁ z₃
    _ ≤ quasiDist θ z₁ z₃ := imbertSilvestreDist_le_quasiDist θ z₁ z₃
    _ ≤ quasiTriangleConst θ * (quasiDist θ z₁ z₂ + quasiDist θ z₂ z₃) :=
      quasiDist_triangle hθ z₁ z₂ z₃
    _ ≤ quasiTriangleConst θ *
          (5 * imbertSilvestreDist θ z₁ z₂ + 5 * imbertSilvestreDist θ z₂ z₃) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (quasiDist_le_five_mul_imbertSilvestreDist hθ z₁ z₂)
          (quasiDist_le_five_mul_imbertSilvestreDist hθ z₂ z₃))
        hC
    _ = (5 * quasiTriangleConst θ) *
          (imbertSilvestreDist θ z₁ z₂ + imbertSilvestreDist θ z₂ z₃) := by ring

end Seminormed

section HomNormNormed

variable {E : Type*} [NormedAddCommGroup E]

/-- Point separation `homNorm θ z = 0 ↔ z = 1` over a normed group (`0 < θ`). -/
theorem homNorm_eq_zero_iff {θ : ℝ} (hθ : 0 < θ) {z : GalileanGroup E} :
    homNorm θ z = 0 ↔ z = 1 := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ homNorm_one hθ⟩
  rw [homNorm_def] at hz
  have ht0 : 0 ≤ |z.t| ^ (1 / θ) := by positivity
  have hx0 : 0 ≤ ‖z.x‖ ^ (1 / (θ + 1)) := by positivity
  have hv0 : 0 ≤ ‖z.v‖ := norm_nonneg _
  have hzt : z.t = 0 := abs_eq_zero.mp <|
    (Real.rpow_eq_zero (abs_nonneg _) (one_div_ne_zero hθ.ne')).mp (by linarith)
  have hzx : z.x = 0 := norm_eq_zero.mp <|
    (Real.rpow_eq_zero (norm_nonneg _) (one_div_ne_zero (by linarith : θ + 1 ≠ 0))).mp (by linarith)
  have hzv : z.v = 0 := norm_eq_zero.mp (by linarith)
  ext <;> simp [hzt, hzx, hzv]

end HomNormNormed

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Point separation `quasiDist θ z₁ z₂ = 0 ↔ z₁ = z₂` over a normed space (`0 < θ`). -/
theorem quasiDist_eq_zero_iff {θ : ℝ} (hθ : 0 < θ) {z₁ z₂ : GalileanGroup E} :
    quasiDist θ z₁ z₂ = 0 ↔ z₁ = z₂ := by
  rw [quasiDist_def, homNorm_eq_zero_iff hθ, inv_mul_eq_one, eq_comm]

/-- Point separation `imbertSilvestreDist θ z₁ z₂ = 0 ↔ z₁ = z₂` over a normed space (`0 < θ`). -/
theorem imbertSilvestreDist_eq_zero_iff {θ : ℝ} (hθ : 0 < θ) {z₁ z₂ : GalileanGroup E} :
    imbertSilvestreDist θ z₁ z₂ = 0 ↔ z₁ = z₂ := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ imbertSilvestreDist_self hθ z₁⟩
  have hq0 : quasiDist θ z₁ z₂ = 0 := le_antisymm
    ((quasiDist_le_five_mul_imbertSilvestreDist hθ z₁ z₂).trans_eq (by rw [h0, mul_zero]))
    (quasiDist_nonneg θ z₁ z₂)
  exact (quasiDist_eq_zero_iff hθ).mp hq0

/-- Over any normed real vector space `E` and `0 < θ`, `imbertSilvestreDist θ` is a symmetric
`(5 * quasiTriangleConst θ)`-quasi-metric on `GalileanGroup E`. -/
theorem isQuasiMetric_imbertSilvestreDist {θ : ℝ} (hθ : 0 < θ) :
    MeasureTheory.QuasiMetric.IsQuasiMetric (imbertSilvestreDist (E := E) θ)
      (5 * quasiTriangleConst θ) :=
  ⟨by linarith [one_le_quasiTriangleConst θ], imbertSilvestreDist_nonneg θ,
    fun _ _ ↦ imbertSilvestreDist_eq_zero_iff hθ, imbertSilvestreDist_symm θ,
    imbertSilvestreDist_triangle hθ⟩

/-- Over any proper normed real vector space `E` and `0 < θ`, the infimum defining
`imbertSilvestreDist θ z₁ z₂` is attained at some velocity `w₀ : E`. -/
theorem exists_eq_imbertSilvestreDist_of_properSpace [ProperSpace E] {θ : ℝ} (hθ : 0 < θ)
    (z₁ z₂ : GalileanGroup E) :
    ∃ w₀ : E,
      max (max (|z₁.t - z₂.t| ^ (1 / θ)) (‖z₁.x - z₂.x - (z₁.t - z₂.t) • w₀‖ ^ (1 / (1 + θ))))
        (max ‖z₁.v - w₀‖ ‖z₂.v - w₀‖) = imbertSilvestreDist θ z₁ z₂ := by
  let f : E → ℝ := imbertSilvestreObj θ z₁ z₂
  have hf_cont : Continuous f := by
    have hp : 0 ≤ 1 / (1 + θ) := by positivity
    have h_aff : Continuous (fun w : E ↦ ‖z₁.x - z₂.x - (z₁.t - z₂.t) • w‖) :=
      (continuous_const.sub (continuous_const.smul continuous_id)).norm
    have h_rpow : Continuous (fun w : E ↦ ‖z₁.x - z₂.x - (z₁.t - z₂.t) • w‖ ^ (1 / (1 + θ))) :=
      h_aff.rpow_const fun _ ↦ Or.inr hp
    exact (continuous_const.max h_rpow).max
      (((continuous_const.sub continuous_id).norm).max ((continuous_const.sub continuous_id).norm))
  let R : ℝ := f z₁.v
  have hmem_center : z₁.v ∈ closedBall z₁.v R :=
    mem_closedBall_self (imbertSilvestreObj_nonneg θ z₁ z₂ z₁.v)
  obtain ⟨w₀, _, hw₀_min⟩ :=
    (isCompact_closedBall z₁.v R).exists_isMinOn ⟨z₁.v, hmem_center⟩ hf_cont.continuousOn
  have hw₀_le_R : f w₀ ≤ R := hw₀_min hmem_center
  have hw₀_global : ∀ w : E, f w₀ ≤ f w := fun w ↦ by
    by_cases hw : w ∈ closedBall z₁.v R
    · exact hw₀_min hw
    · rw [mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hw
      exact hw₀_le_R.trans (hw.le.trans (norm_sub_le_imbertSilvestreObj_left θ z₁ z₂ w))
  exact ⟨w₀, le_antisymm (le_ciInf hw₀_global) (ciInf_le (bddBelow_imbertSilvestreDist θ z₁ z₂) w₀)⟩

/-- Over a finite-dimensional normed real vector space `E` and `0 < θ`, the infimum defining
`imbertSilvestreDist θ z₁ z₂` is attained at some velocity `w₀ : E`. -/
theorem exists_eq_imbertSilvestreDist [FiniteDimensional ℝ E] {θ : ℝ} (hθ : 0 < θ)
    (z₁ z₂ : GalileanGroup E) :
    ∃ w₀ : E,
      max (max (|z₁.t - z₂.t| ^ (1 / θ)) (‖z₁.x - z₂.x - (z₁.t - z₂.t) • w₀‖ ^ (1 / (1 + θ))))
        (max ‖z₁.v - w₀‖ ‖z₂.v - w₀‖) = imbertSilvestreDist θ z₁ z₂ :=
  exists_eq_imbertSilvestreDist_of_properSpace hθ z₁ z₂

end Normed

/-! ### 4. Concrete Non-Commutativity and Asymmetry Witnesses on `GalileanGroup ℝ`
(`prop:kt-galilean-dilations`, `thm:kt-imbert-silvestre-quasimetric`) -/

/-- Concrete separation witness proving that multiplication on `GalileanGroup ℝ` is
non-commutative: `⟨0, 0, 1⟩ * ⟨1, 0, 0⟩ ≠ ⟨1, 0, 0⟩ * ⟨0, 0, 1⟩`. -/
theorem exists_mul_ne_comm_real : ∃ z₁ z₂ : GalileanGroup ℝ, z₁ * z₂ ≠ z₂ * z₁ := by
  refine ⟨⟨0, 0, 1⟩, ⟨1, 0, 0⟩, fun h ↦ ?_⟩
  have hx := congrArg GalileanGroup.x h
  norm_num at hx

/-- Concrete separation witness proving that `quasiDist 1` on `GalileanGroup ℝ` is asymmetric:
`quasiDist 1 ⟨1, 0, 0⟩ ⟨0, 0, 1⟩ = 3` while `quasiDist 1 ⟨0, 0, 1⟩ ⟨1, 0, 0⟩ = 2`. -/
theorem exists_quasiDist_ne_symm_real :
    ∃ z₁ z₂ : GalileanGroup ℝ, quasiDist 1 z₁ z₂ ≠ quasiDist 1 z₂ z₁ := by
  refine ⟨⟨1, 0, 0⟩, ⟨0, 0, 1⟩, ?_⟩
  rw [quasiDist_eq_add, quasiDist_eq_add]
  norm_num

end GalileanGroup

/-! ### 5. Kolmogorov Semidirect Products over Banach Spaces
(`prop:kt-kolmogorov-group`) -/

/-- The Kolmogorov drift semidirect product group $\mathbb{K}_B(W) = \mathbb{R} \times W$ associated
with a continuous linear drift operator `B : W →L[ℝ] W` on a real Banach space `W`. -/
@[ext]
structure KolmogorovGroup {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (B : W →L[ℝ] W) where
  /-- Temporal coordinate $t \in \mathbb{R}$. -/
  t : ℝ
  /-- Phase-space coordinate $\xi \in W$. -/
  ξ : W

namespace KolmogorovGroup

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  {B : W →L[ℝ] W}

/-- Canonical bijection between `KolmogorovGroup B` and `ℝ × W`. -/
def equivProd (B : W →L[ℝ] W) : KolmogorovGroup B ≃ ℝ × W where
  toFun z := (z.t, z.ξ)
  invFun p := ⟨p.1, p.2⟩
  left_inv z := by cases z; rfl
  right_inv p := by rcases p with ⟨_, _⟩; rfl

@[simp, grind =]
theorem equivProd_apply (z : KolmogorovGroup B) : equivProd B z = (z.t, z.ξ) := rfl

@[simp, grind =]
theorem equivProd_symm_apply (p : ℝ × W) : (equivProd B).symm p = ⟨p.1, p.2⟩ := rfl

private lemma exp_add_smul (s t : ℝ) (B : W →L[ℝ] W) :
    NormedSpace.exp ((s + t) • B) = NormedSpace.exp (s • B) * NormedSpace.exp (t • B) := by
  let : NormedAlgebra ℚ (W →L[ℝ] W) := NormedAlgebra.restrictScalars ℚ ℝ _
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl B).smul_left s).smul_right t)

/-- Identity element `⟨0, 0⟩` of `KolmogorovGroup B`. -/
instance instOne : One (KolmogorovGroup B) := ⟨⟨0, 0⟩⟩

/-- Default inhabitant `1` of `KolmogorovGroup B`. -/
instance instInhabited : Inhabited (KolmogorovGroup B) := ⟨1⟩

/-- Semidirect multiplication `z₁ * z₂ = ⟨z₁.t + z₂.t, z₂.ξ + (NormedSpace.exp (z₂.t • B)) z₁.ξ⟩`.
-/
instance instMul : Mul (KolmogorovGroup B) :=
  ⟨fun z₁ z₂ ↦ ⟨z₁.t + z₂.t, z₂.ξ + (NormedSpace.exp (z₂.t • B)) z₁.ξ⟩⟩

/-- Semidirect inversion `z⁻¹ = ⟨-z.t, -((NormedSpace.exp ((-z.t) • B)) z.ξ)⟩`. -/
instance instInv : Inv (KolmogorovGroup B) :=
  ⟨fun z ↦ ⟨-z.t, -((NormedSpace.exp ((-z.t) • B)) z.ξ)⟩⟩

theorem one_def : (1 : KolmogorovGroup B) = ⟨0, 0⟩ := rfl

theorem mul_def (z₁ z₂ : KolmogorovGroup B) :
    z₁ * z₂ = ⟨z₁.t + z₂.t, z₂.ξ + (NormedSpace.exp (z₂.t • B)) z₁.ξ⟩ := rfl

theorem inv_def (z : KolmogorovGroup B) :
    z⁻¹ = ⟨-z.t, -((NormedSpace.exp ((-z.t) • B)) z.ξ)⟩ := rfl

@[simp, grind =] theorem one_t : (1 : KolmogorovGroup B).t = 0 := rfl

@[simp, grind =] theorem one_ξ : (1 : KolmogorovGroup B).ξ = 0 := rfl

@[simp, grind =] theorem mul_t (z₁ z₂ : KolmogorovGroup B) : (z₁ * z₂).t = z₁.t + z₂.t := rfl

@[simp, grind =]
theorem mul_ξ (z₁ z₂ : KolmogorovGroup B) :
    (z₁ * z₂).ξ = z₂.ξ + (NormedSpace.exp (z₂.t • B)) z₁.ξ := rfl

@[simp, grind =] theorem inv_t (z : KolmogorovGroup B) : z⁻¹.t = -z.t := rfl

@[simp, grind =]
theorem inv_ξ (z : KolmogorovGroup B) :
    z⁻¹.ξ = -((NormedSpace.exp ((-z.t) • B)) z.ξ) := rfl

/-- Group structure on `KolmogorovGroup B` induced by the operator semigroup
`NormedSpace.exp (t • B)`. -/
instance instGroup : Group (KolmogorovGroup B) where
  mul_assoc z₁ z₂ z₃ := by
    ext
    · exact add_assoc z₁.t z₂.t z₃.t
    · simp only [mul_ξ, mul_t, map_add]
      rw [add_comm z₂.t z₃.t, exp_add_smul z₃.t z₂.t B, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, add_assoc]
  one_mul z := by ext <;> simp
  mul_one z := by ext <;> simp
  inv_mul_cancel z := by
    ext
    · simp
    · simp only [mul_ξ, inv_ξ, one_ξ, map_neg, ← ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.mul_def, ← exp_add_smul z.t (-z.t) B, add_neg_cancel, zero_smul,
        NormedSpace.exp_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]

/-- Explicit relative-coordinate formula for `z₀⁻¹ * z` in `KolmogorovGroup B`. -/
theorem inv_mul_eq (z₀ z : KolmogorovGroup B) :
    z₀⁻¹ * z = ⟨z.t - z₀.t, z.ξ - (NormedSpace.exp ((z.t - z₀.t) • B)) z₀.ξ⟩ := by
  ext
  · simp [sub_eq_add_neg, add_comm]
  · simp only [mul_ξ, inv_ξ, map_neg, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.mul_def, ← exp_add_smul z.t (-z₀.t) B, ← sub_eq_add_neg]

theorem inv_mul_t (z₀ z : KolmogorovGroup B) : (z₀⁻¹ * z).t = z.t - z₀.t := by rw [inv_mul_eq]

theorem inv_mul_ξ (z₀ z : KolmogorovGroup B) :
    (z₀⁻¹ * z).ξ = z.ξ - (NormedSpace.exp ((z.t - z₀.t) • B)) z₀.ξ := by rw [inv_mul_eq]

/-- Integral curve `expYB τ z = ⟨z.t + τ, (NormedSpace.exp (τ • B)) z.ξ⟩` of the Kolmogorov drift
vector field $Y_B = \partial_t + B\xi \cdot \nabla_\xi$. -/
def expYB (τ : ℝ) (z : KolmogorovGroup B) : KolmogorovGroup B :=
  ⟨z.t + τ, (NormedSpace.exp (τ • B)) z.ξ⟩

theorem expYB_def (τ : ℝ) (z : KolmogorovGroup B) :
    expYB τ z = ⟨z.t + τ, (NormedSpace.exp (τ • B)) z.ξ⟩ := rfl

@[simp, grind =] theorem expYB_t (τ : ℝ) (z : KolmogorovGroup B) : (expYB τ z).t = z.t + τ := rfl

@[simp, grind =]
theorem expYB_ξ (τ : ℝ) (z : KolmogorovGroup B) :
    (expYB τ z).ξ = (NormedSpace.exp (τ • B)) z.ξ := rfl

/-- Right-translation representation `expYB τ z = z * ⟨τ, 0⟩`. -/
theorem expYB_eq_mul (τ : ℝ) (z : KolmogorovGroup B) : expYB τ z = z * ⟨τ, 0⟩ := by ext <;> simp

@[simp, grind =]
theorem expYB_zero (z : KolmogorovGroup B) : expYB 0 z = z := by ext <;> simp

/-- Additive flow property `expYB (σ + τ) z = expYB τ (expYB σ z)`. -/
theorem expYB_add (σ τ : ℝ) (z : KolmogorovGroup B) :
    expYB (σ + τ) z = expYB τ (expYB σ z) := by
  ext
  · simp [add_assoc]
  · simp only [expYB_ξ]
    rw [add_comm σ τ, exp_add_smul τ σ B, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply]

/-- Left-translation equivariance of `expYB`. -/
theorem mul_expYB (τ : ℝ) (z₀ z : KolmogorovGroup B) :
    z₀ * expYB τ z = expYB τ (z₀ * z) := by
  rw [expYB_eq_mul, expYB_eq_mul, mul_assoc]

/-- Flowing `z₀` along `expYB (z.t - z₀.t)` synchronizes its temporal coordinate with `z`. -/
theorem inv_expYB_sub_mul_t (z₀ z : KolmogorovGroup B) :
    ((expYB (z.t - z₀.t) z₀)⁻¹ * z).t = 0 := by
  rw [inv_mul_t, expYB_t]; ring

/-- Drift-straightening identity: flowing `z₀` along `expYB (z.t - z₀.t)` preserves the relative
phase-space displacement `(z₀⁻¹ * z).ξ`. -/
theorem inv_expYB_sub_mul_ξ (z₀ z : KolmogorovGroup B) :
    ((expYB (z.t - z₀.t) z₀)⁻¹ * z).ξ = (z₀⁻¹ * z).ξ := by
  rw [inv_mul_ξ, inv_mul_ξ, expYB_t, expYB_ξ]
  have ht : z.t - (z₀.t + (z.t - z₀.t)) = 0 := by ring
  rw [ht, zero_smul, NormedSpace.exp_zero, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_apply]

end KolmogorovGroup

section GalileanKolmogorovBridge

/-- The nilpotent Galilean shear generator `(x, v) ↦ (v, 0)` on `E × E`. -/
def galileanShearCLM (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    (E × E) →L[ℝ] (E × E) :=
  (ContinuousLinearMap.snd ℝ E E).prod 0

@[simp, grind =]
theorem galileanShearCLM_apply {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (p : E × E) : galileanShearCLM E p = (p.2, 0) := rfl

/-- Square-zero nilpotency `(galileanShearCLM E) ^ 2 = 0`. -/
theorem galileanShearCLM_sq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    (galileanShearCLM E) ^ 2 = 0 := by
  ext p <;> simp [sq, ContinuousLinearMap.mul_def]

/-- Explicit exponential `NormedSpace.exp (t • galileanShearCLM E) (x, v) = (x + t • v, v)` on a
real normed vector space `E`. -/
theorem exp_smul_galileanShearCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (p : E × E) :
    (NormedSpace.exp (t • galileanShearCLM E)) p = (p.1 + t • p.2, p.2) := by
  have hpow : ∀ n : ℕ, 2 ≤ n → (t • galileanShearCLM E) ^ n = 0 := fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, smul_pow, galileanShearCLM_sq, smul_zero, zero_mul]
  have hexp : NormedSpace.exp (t • galileanShearCLM E) = 1 + t • galileanShearCLM E := by
    rw [congrFun (NormedSpace.exp_eq_tsum ℝ) (t • galileanShearCLM E),
      tsum_eq_sum (s := Finset.range 2)]
    · simp [Finset.sum_range_succ]
    · intro n hn
      rw [Finset.mem_range, not_lt] at hn
      rw [hpow n hn, smul_zero]
  rw [hexp]
  ext <;> simp [ContinuousLinearMap.one_def]

/-- Canonical group isomorphism `GalileanGroup E ≃* KolmogorovGroup (galileanShearCLM E)` over any
real Banach space `E`. -/
def GalileanGroup.mulEquivKolmogorovGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] : GalileanGroup E ≃* KolmogorovGroup (galileanShearCLM E) where
  toFun z := ⟨z.t, (z.x, z.v)⟩
  invFun w := ⟨w.t, w.ξ.1, w.ξ.2⟩
  left_inv z := by cases z; rfl
  right_inv w := by rcases w with ⟨_, ⟨_, _⟩⟩; rfl
  map_mul' z₁ z₂ := by
    ext
    · rfl
    · simp only [KolmogorovGroup.mul_ξ, exp_smul_galileanShearCLM_apply, GalileanGroup.mul_x,
        Prod.fst_add]
      abel
    · simp only [KolmogorovGroup.mul_ξ, exp_smul_galileanShearCLM_apply, GalileanGroup.mul_v,
        Prod.snd_add]
      abel

@[simp, grind =]
theorem GalileanGroup.mulEquivKolmogorovGroup_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (z : GalileanGroup E) :
    GalileanGroup.mulEquivKolmogorovGroup E z = ⟨z.t, (z.x, z.v)⟩ := rfl

@[simp, grind =]
theorem GalileanGroup.mulEquivKolmogorovGroup_symm_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (w : KolmogorovGroup (galileanShearCLM E)) :
    (GalileanGroup.mulEquivKolmogorovGroup E).symm w = ⟨w.t, w.ξ.1, w.ξ.2⟩ := rfl

end GalileanKolmogorovBridge

end KineticTransport
