/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.CurveBitension
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible
public import TauCeti.Geometry.Lie.Adjoint.Basic
public import TauCeti.Geometry.Lie.Exponential.OneParameter

/-!
# Solvable semidirect-product Lie groups `E ⋊_A ℝ`

Given a real normed space `E` and `A : E →L[ℝ] E`, the semidirect product `E ⋊_A ℝ`
(`TauCeti.SemidirectProdR A`) is the simply connected real-analytic Lie group on `E × ℝ` with
multiplication `(v, t) * (w, s) = (v + exp(t A) w, t + s)`.

Working directly on `E × ℝ` provides the canonical carrier for solvable semidirect-product Lie
groups over arbitrary real Banach spaces `E` (including `EuclideanSpace ℝ (Fin d)` for any
dimension `d`, onto which `TauCeti.SemidirectR2R` is factored). The module provides the
real-analytic Lie group structure, explicit differential of left translation, left-invariant vector
fields, exact Lie bracket `⁅(u₁, τ₁), (u₂, τ₂)⁆ = (τ₁ • A u₂ - τ₂ • A u₁, 0)`, explicit
conjugation and adjoint representation, left-invariant nondegenerate (pseudo-Riemannian) metrics,
block-diagonal and signed-diagonal bilinear form builders, and the algebraic Milnor–Koszul
determination of Levi-Civita covariant derivatives on finite-dimensional fibers.

## Main declarations

* `TauCeti.SemidirectProdR`: carrier `E × ℝ`, `toProd`, `mk`, `horiz`, `vert`, `ext`, topological
  and manifold instances, `toProdDiffeomorph`, `contMDiff_toProd`, and `contMDiff_toProd_symm`.
* `TauCeti.SemidirectProdR.expOp`: real-analytic one-parameter operator group `t ↦ exp (t • A)`
  with homomorphism laws, `hasDerivAt_expOp`, `hasDerivAt_expOp_apply`, `contDiff_expOp`,
  `contDiff_expOp_apply`, `expOp_apply_of_eigen`, and `expOp_intertwine`.
* `TauCeti.SemidirectProdR.instGroup`, `TauCeti.SemidirectProdR.instLieGroup`,
  `TauCeti.SemidirectProdR.mulLeftLinearPart`, `TauCeti.SemidirectProdR.mfderiv_mul_left_apply`.
* `TauCeti.SemidirectProdR.ofProd`, `TauCeti.SemidirectProdR.horizLie`,
  `TauCeti.SemidirectProdR.vertLie`, `TauCeti.SemidirectProdR.reebLie`,
  `TauCeti.SemidirectProdR.tangentSpaceCastModel_mulInvariantVectorField`,
  `TauCeti.SemidirectProdR.bracket_apply`, `TauCeti.SemidirectProdR.bracket_horizLie_horizLie`,
  `TauCeti.SemidirectProdR.bracket_reebLie_horizLie`,
  `TauCeti.SemidirectProdR.bracket_horizLie_reebLie`,
  `TauCeti.SemidirectProdR.bracket_reebLie_reebLie`, `TauCeti.SemidirectProdR.bracket_zero_eq_zero`.
* `TauCeti.SemidirectProdR.conj_eq`,
  `TauCeti.SemidirectProdR.tangentSpaceCastModel_adjointContinuousLinearMap`,
  `TauCeti.SemidirectProdR.tangentAd_apply`, `TauCeti.SemidirectProdR.ofProd_symm_tangentAd`,
  `TauCeti.SemidirectProdR.tangentAd_horiz_reebLie`,
  `TauCeti.SemidirectProdR.tangentAd_horiz_horizLie`,
  `TauCeti.SemidirectProdR.tangentAd_eigen_horizLie`.
* `TauCeti.SemidirectProdR.blockBilin`, `TauCeti.SemidirectProdR.diagSignBilin`,
  `TauCeti.SemidirectProdR.pullbackForm`, `TauCeti.SemidirectProdR.leftInvariantMetric`,
  `TauCeti.SemidirectProdR.two_apply_mulInvariantVectorField`,
  `TauCeti.SemidirectProdR.apply_mulInvariantVectorField_eq`.
-/

public section

open Bundle Manifold
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

/-- The simply connected solvable semidirect-product Lie group `E ⋊_A ℝ` associated to a
continuous linear endomorphism `A : E →L[ℝ] E` of a real normed space `E`, defined as a type
synonym for `E × ℝ` so that it carries its own group, Lie group, and left-invariant metric
instances. -/
def SemidirectProdR {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (_A : E →L[ℝ] E) : Type _ :=
  E × ℝ

namespace SemidirectProdR

attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-! ### 1. Carrier and manifold instances -/

section Carrier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Global coordinate equivalence `SemidirectProdR A ≃ E × ℝ`. -/
def toProd (A : E →L[ℝ] E) : SemidirectProdR A ≃ E × ℝ := Equiv.refl _

variable {A : E →L[ℝ] E}

/-- Construct a point of `SemidirectProdR A` from horizontal `v : E` and vertical `t : ℝ`. -/
def mk (v : E) (t : ℝ) : SemidirectProdR A := (toProd A).symm (v, t)

/-- Horizontal projection `SemidirectProdR A → E`. -/
def horiz (p : SemidirectProdR A) : E := (toProd A p).1

/-- Vertical projection `SemidirectProdR A → ℝ`. -/
def vert (p : SemidirectProdR A) : ℝ := (toProd A p).2

theorem mk_def (v : E) (t : ℝ) : mk (A := A) v t = (toProd A).symm (v, t) := (rfl)

theorem horiz_def (p : SemidirectProdR A) : p.horiz = (toProd A p).1 := (rfl)

theorem vert_def (p : SemidirectProdR A) : p.vert = (toProd A p).2 := (rfl)

theorem toProd_symm_apply (v : E) (t : ℝ) : (toProd A).symm (v, t) = mk (A := A) v t := (rfl)

@[simp, grind =] theorem horiz_mk (v : E) (t : ℝ) : (mk (A := A) v t).horiz = v := (rfl)

@[simp, grind =] theorem vert_mk (v : E) (t : ℝ) : (mk (A := A) v t).vert = t := (rfl)

@[simp, grind =] theorem toProd_mk (v : E) (t : ℝ) : toProd A (mk (A := A) v t) = (v, t) := (rfl)

@[simp, grind =] theorem horiz_toProd_symm (x : E × ℝ) : ((toProd A).symm x).horiz = x.1 := (rfl)

@[simp, grind =] theorem vert_toProd_symm (x : E × ℝ) : ((toProd A).symm x).vert = x.2 := (rfl)

/-- Two points of `SemidirectProdR A` are equal iff their horizontal and vertical parts coincide. -/
@[ext] theorem ext {p q : SemidirectProdR A} (hh : p.horiz = q.horiz) (hv : p.vert = q.vert) :
    p = q := (toProd A).injective (Prod.ext hh hv)

@[simp, grind =] theorem mk_horiz_vert (p : SemidirectProdR A) : mk p.horiz p.vert = p :=
  ext rfl rfl

@[simp] theorem mk_inj {v₁ v₂ : E} {t₁ t₂ : ℝ} :
    mk (A := A) v₁ t₁ = mk (A := A) v₂ t₂ ↔ v₁ = v₂ ∧ t₁ = t₂ :=
  ⟨fun h ↦ ⟨congrArg horiz h, congrArg vert h⟩, fun ⟨hv, ht⟩ ↦ by rw [hv, ht]⟩

/-- Topology on `SemidirectProdR A` inherited from `E × ℝ`. -/
instance instTopologicalSpace : TopologicalSpace (SemidirectProdR A) :=
  inferInstanceAs (TopologicalSpace (E × ℝ))

/-- `SemidirectProdR A` is Hausdorff. -/
instance instT2Space : T2Space (SemidirectProdR A) := inferInstanceAs (T2Space (E × ℝ))

/-- `SemidirectProdR A` is contractible, being homeomorphic to the real normed space `E × ℝ`. -/
instance instContractibleSpace : ContractibleSpace (SemidirectProdR A) :=
  inferInstanceAs (ContractibleSpace (E × ℝ))

/-- `SemidirectProdR A` is simply connected, as a contractible space. -/
instance instSimplyConnectedSpace : SimplyConnectedSpace (SemidirectProdR A) :=
  SimplyConnectedSpace.ofContractible (SemidirectProdR A)

/-- `SemidirectProdR A` is always nontrivial (even when `E` is trivial) because `ℝ` is. -/
instance instNontrivial : Nontrivial (SemidirectProdR A) :=
  ⟨⟨mk 0 0, mk 0 1, fun h ↦ zero_ne_one (congrArg vert h)⟩⟩

/-- Global chart of `SemidirectProdR A` modelled on `E × ℝ`. -/
instance instChartedSpace : ChartedSpace (E × ℝ) (SemidirectProdR A) :=
  inferInstanceAs (ChartedSpace (E × ℝ) (E × ℝ))

/-- `SemidirectProdR A` is a real-analytic (and hence `C^∞`) manifold modelled on `E × ℝ`. -/
instance instIsManifold : IsManifold 𝓘(ℝ, E × ℝ) ω (SemidirectProdR A) :=
  inferInstanceAs (IsManifold 𝓘(ℝ, E × ℝ) ω (E × ℝ))

/-- Global coordinate diffeomorphism `SemidirectProdR A ≃ₘ (E × ℝ)`. -/
def toProdDiffeomorph (A : E →L[ℝ] E) :
    SemidirectProdR A ≃ₘ⟮𝓘(ℝ, E × ℝ), 𝓘(ℝ, E × ℝ)⟯ (E × ℝ) where
  toEquiv := toProd A
  contMDiff_toFun := contMDiff_id
  contMDiff_invFun := contMDiff_id

@[simp] theorem coe_toProdDiffeomorph (A : E →L[ℝ] E) : ⇑(toProdDiffeomorph A) = toProd A := (rfl)

@[simp] theorem coe_toProdDiffeomorph_symm (A : E →L[ℝ] E) :
    ⇑(toProdDiffeomorph A).symm = (toProd A).symm := (rfl)

@[simp] theorem mfderiv_toProdDiffeomorph (p : SemidirectProdR A)
    (v : TangentSpace 𝓘(ℝ, E × ℝ) p) :
    mfderiv 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E × ℝ) (toProdDiffeomorph A) p v =
      tangentSpaceCastModel 𝓘(ℝ, E × ℝ) p v := by
  have h : mfderiv 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E × ℝ) (id : E × ℝ → E × ℝ) (toProd A p)
      (tangentSpaceCastModel 𝓘(ℝ, E × ℝ) p v) = tangentSpaceCastModel 𝓘(ℝ, E × ℝ) p v := by
    rw [mfderiv_id]; rfl
  exact h

@[simp] theorem tangentSpaceCastModel_mfderiv_toProdDiffeomorph_symm (x v : E × ℝ) :
    tangentSpaceCastModel 𝓘(ℝ, E × ℝ) ((toProdDiffeomorph A).symm x)
      (mfderiv 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E × ℝ) (toProdDiffeomorph A).symm x v) = v := by
  have h : mfderiv 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E × ℝ) (id : E × ℝ → E × ℝ) x v = v := by
    rw [mfderiv_id]; rfl
  exact h

/-- The global coordinate chart `toProd A : SemidirectProdR A → E × ℝ` is real-analytic. -/
theorem contMDiff_toProd (A : E →L[ℝ] E) :
    ContMDiff 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E × ℝ) ω (toProd A) :=
  contMDiff_id

/-- The inverse global coordinate chart `(toProd A).symm : E × ℝ → SemidirectProdR A` is
real-analytic. -/
theorem contMDiff_toProd_symm (A : E →L[ℝ] E) :
    ContMDiff 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E × ℝ) ω (toProd A).symm :=
  contMDiff_id

end Carrier

/-! ### 2. One-parameter exponential operator `expOp` -/

section ExponentialDef
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : E →L[ℝ] E)

/-- Real-analytic one-parameter operator group `t ↦ NormedSpace.exp (t • A)` on `E`. -/
def expOp (t : ℝ) : E →L[ℝ] E := NormedSpace.exp (t • A)

theorem expOp_def (t : ℝ) : expOp A t = NormedSpace.exp (t • A) := (rfl)

@[simp] theorem expOp_zero : expOp A 0 = 1 := by simp [expOp]

@[simp] theorem expOp_zero_op (t : ℝ) : expOp (0 : E →L[ℝ] E) t = 1 := by simp [expOp]
end ExponentialDef

section Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (A : E →L[ℝ] E)

/-- Group homomorphism law `exp((s + t) A) = exp(s A) ∘ exp(t A)`. -/
theorem expOp_add (s t : ℝ) : expOp A (s + t) = expOp A s * expOp A t := by
  rw [expOp_def, expOp_def, expOp_def, add_smul]
  exact NormedSpace.exp_add_of_commute ((Commute.refl A).smul_left s |>.smul_right t)

/-- Pointwise homomorphism law `exp((s + t) A) u = exp(s A) (exp(t A) u)`. -/
theorem expOp_apply_add (s t : ℝ) (u : E) : expOp A (s + t) u = expOp A s (expOp A t u) := by
  rw [expOp_add]; rfl

@[simp] theorem expOp_neg_mul (t : ℝ) : expOp A (-t) * expOp A t = 1 := by
  rw [← expOp_add, neg_add_cancel, expOp_zero]

@[simp] theorem expOp_mul_neg (t : ℝ) : expOp A t * expOp A (-t) = 1 := by
  rw [← expOp_add, add_neg_cancel, expOp_zero]

@[simp] theorem expOp_neg_apply (t : ℝ) (u : E) : expOp A (-t) (expOp A t u) = u := by
  change (expOp A (-t) * expOp A t) u = u; rw [expOp_neg_mul]; rfl

@[simp] theorem expOp_apply_neg (t : ℝ) (u : E) : expOp A t (expOp A (-t) u) = u := by
  change (expOp A t * expOp A (-t)) u = u; rw [expOp_mul_neg]; rfl

/-- The operator exponential curve `t ↦ expOp A t` is real-analytic (`ContDiff ℝ ω`). -/
theorem contDiff_expOp : ContDiff ℝ ω (expOp A) := TauCeti.contDiff_exp_smul A

/-- For every `u : E`, the vector-valued orbit `t ↦ expOp A t u` is real-analytic. -/
theorem contDiff_expOp_apply (u : E) : ContDiff ℝ ω (fun t : ℝ ↦ expOp A t u) :=
  (contDiff_expOp A).clm_apply contDiff_const

/-- The derivative of `t ↦ expOp A t` at `t` is `expOp A t * A`. -/
theorem hasDerivAt_expOp (t : ℝ) : HasDerivAt (expOp A) (expOp A t * A) t :=
  hasDerivAt_exp_smul_const A t

/-- At `t = 0`, the derivative of `t ↦ expOp A t` is `A`. -/
theorem hasDerivAt_expOp_zero : HasDerivAt (expOp A) A 0 := by simpa using hasDerivAt_expOp A 0

/-- For any `u : E`, the derivative of `t ↦ expOp A t u` at `t` is `expOp A t (A u)`. -/
theorem hasDerivAt_expOp_apply (u : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ expOp A s u) (expOp A t (A u)) t :=
  (ContinuousLinearMap.apply ℝ E u).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_expOp A t)

/-- If `u` is an eigenvector of `A` with eigenvalue `c`, then `expOp A t u = exp (t * c) • u`
for every `t : ℝ`. -/
theorem expOp_apply_of_eigen {A : E →L[ℝ] E} {u : E} {c : ℝ}
    (hu : A u = c • u) (t : ℝ) : expOp A t u = Real.exp (t * c) • u := by
  let f : ℝ → E := fun s ↦ Real.exp (-(s * c)) • expOp A s u
  have hf_deriv : ∀ s : ℝ, HasDerivAt f 0 s := fun s ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ -(r * c)) (-c) s := by
      have h := ((hasDerivAt_id s).mul_const c).neg; rw [one_mul] at h; exact h
    have h2 : HasDerivAt (fun r : ℝ ↦ expOp A r u) (c • expOp A s u) s := by
      have h := hasDerivAt_expOp_apply A u s; rwa [hu, map_smul] at h
    convert hlin.exp.smul h2 using 1
    simp [smul_smul, mul_comm]
  have hconst : f t = f 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hf_deriv s).differentiableAt)
      (fun s ↦ (hf_deriv s).deriv) t 0
  have h0 : f 0 = u := by simp [f]
  rw [h0] at hconst
  calc
    expOp A t u = Real.exp (t * c) • f t := by simp [f, smul_smul, ← Real.exp_add]
    _ = Real.exp (t * c) • u := by rw [hconst]

/-- If a continuous linear equivalence `Q` on `E` intertwines `A` with `ε • A`, then `Q`
intertwines `expOp A t` with `expOp A (ε * t)` for all `t : ℝ`. -/
theorem expOp_intertwine (Q : E ≃L[ℝ] E) (ε : ℝ) (hQ : ∀ u, Q (A u) = ε • A (Q u))
    (t : ℝ) (u : E) : Q (expOp A t u) = expOp A (ε * t) (Q u) := by
  let qU : (E →L[ℝ] E)ˣ :=
    { val := Q.toContinuousLinearMap, inv := Q.symm.toContinuousLinearMap
      val_inv := by ext v; simp, inv_val := by ext v; simp }
  have hconj : (qU : E →L[ℝ] E) * (t • A) * ↑qU⁻¹ = (ε * t) • A := by
    ext v
    change Q (t • A (Q.symm v)) = ((ε * t) • A) v
    rw [map_smul, hQ, ContinuousLinearEquiv.apply_symm_apply, smul_smul, mul_comm t ε]; rfl
  have hexp := NormedSpace.exp_units_conj qU (t • A)
  rw [hconj] at hexp
  simpa [expOp, qU, mul_apply_eq_comp] using (congrArg (fun L : E →L[ℝ] E ↦ L (Q u)) hexp).symm
end Exponential

/-! ### 3. Group and real-analytic Lie group structure -/

section GroupOps
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E →L[ℝ] E}

/-- Semidirect-product multiplication `(v, t) * (w, s) = (v + exp(t A) w, t + s)`. -/
instance instMul : Mul (SemidirectProdR A) :=
  ⟨fun p q ↦ mk (p.horiz + expOp A p.vert q.horiz) (p.vert + q.vert)⟩

/-- Identity element `(0, 0)` of `SemidirectProdR A`. -/
instance instOne : One (SemidirectProdR A) := ⟨mk 0 0⟩

/-- Inversion `(v, t)⁻¹ = (-exp(-t A) v, -t)` in `SemidirectProdR A`. -/
instance instInv : Inv (SemidirectProdR A) :=
  ⟨fun p ↦ mk (-(expOp A (-p.vert) p.horiz)) (-p.vert)⟩

theorem one_def : (1 : SemidirectProdR A) = mk 0 0 := (rfl)

@[simp, grind =] theorem horiz_mul (p q : SemidirectProdR A) :
    (p * q).horiz = p.horiz + expOp A p.vert q.horiz := (rfl)

@[simp, grind =] theorem vert_mul (p q : SemidirectProdR A) : (p * q).vert = p.vert + q.vert :=
  (rfl)

@[simp, grind =] theorem horiz_one : (1 : SemidirectProdR A).horiz = 0 := (rfl)

@[simp, grind =] theorem vert_one : (1 : SemidirectProdR A).vert = 0 := (rfl)

@[simp, grind =] theorem toProd_one : toProd A (1 : SemidirectProdR A) = 0 := (rfl)

@[simp, grind =] theorem horiz_inv (p : SemidirectProdR A) :
    p⁻¹.horiz = -(expOp A (-p.vert) p.horiz) := (rfl)

@[simp, grind =] theorem vert_inv (p : SemidirectProdR A) : p⁻¹.vert = -p.vert := (rfl)

theorem mk_mul_mk (v w : E) (t s : ℝ) :
    mk (A := A) v t * mk w s = mk (v + expOp A t w) (t + s) := (rfl)

theorem inv_mk (v : E) (t : ℝ) : (mk (A := A) v t)⁻¹ = mk (-(expOp A (-t) v)) (-t) := (rfl)

/-- Linear part `(u, τ) ↦ (exp(t A) u, τ)` of left multiplication at height `t`. -/
def mulLeftLinearPart (A : E →L[ℝ] E) (t : ℝ) : (E × ℝ) →L[ℝ] (E × ℝ) :=
  (expOp A t).prodMap (ContinuousLinearMap.id ℝ ℝ)

theorem mulLeftLinearPart_def (A : E →L[ℝ] E) (t : ℝ) :
    mulLeftLinearPart A t = (expOp A t).prodMap (ContinuousLinearMap.id ℝ ℝ) := (rfl)

@[simp, grind =] theorem mulLeftLinearPart_apply (A : E →L[ℝ] E) (t : ℝ) (v : E × ℝ) :
    mulLeftLinearPart A t v = (expOp A t v.1, v.2) := (rfl)

private theorem mul_left_eq_affine (p : SemidirectProdR A) :
    (p * ·) =
      (toProd A).symm ∘ (fun r ↦ mulLeftLinearPart A p.vert r + toProd A p) ∘ toProd A := by
  funext q; ext
  · rw [horiz_mul]; exact add_comm _ _
  · rw [vert_mul]; exact add_comm _ _

/-- Left multiplication by `p` has manifold derivative `mulLeftLinearPart A p.vert` at every `q`. -/
theorem hasMFDerivAt_mul_left (p q : SemidirectProdR A) :
    HasMFDerivAt 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E × ℝ) (p * ·) q (mulLeftLinearPart A p.vert) := by
  rw [mul_left_eq_affine]
  exact ((mulLeftLinearPart A p.vert).hasFDerivAt.add_const (toProd A p)).hasMFDerivAt

/-- Explicit differential of left multiplication by `p` at `q`, read in model coordinates `E × ℝ`:
`(u, τ) ↦ (exp(p.vert • A) u, τ)`. -/
theorem mfderiv_mul_left_apply (p q : SemidirectProdR A) (v : TangentSpace 𝓘(ℝ, E × ℝ) q) :
    tangentSpaceCastModel 𝓘(ℝ, E × ℝ) (p * q)
        (mfderiv 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E × ℝ) (p * ·) q v) =
      (expOp A p.vert (tangentSpaceCastModel 𝓘(ℝ, E × ℝ) q v).1,
        (tangentSpaceCastModel 𝓘(ℝ, E × ℝ) q v).2) :=
  congrArg (fun L : TangentSpace 𝓘(ℝ, E × ℝ) q →L[ℝ] TangentSpace 𝓘(ℝ, E × ℝ) (p * q) ↦
    tangentSpaceCastModel 𝓘(ℝ, E × ℝ) (p * q) (L v)) (hasMFDerivAt_mul_left p q).mfderiv
end GroupOps

section GroupStructure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {A : E →L[ℝ] E}

/-- `SemidirectProdR A` is a group under the semidirect-product law. -/
instance instGroup : Group (SemidirectProdR A) where
  mul_assoc p q r := by
    ext
    · simp only [horiz_mul, vert_mul, map_add, expOp_apply_add]; abel
    · simp only [vert_mul]; ring
  one_mul p := by ext <;> simp
  mul_one p := by ext <;> simp
  inv_mul_cancel p := by ext <;> simp

private theorem contDiff_mul_model (A : E →L[ℝ] E) :
    ContDiff ℝ ω (fun pq : (E × ℝ) × (E × ℝ) ↦
      toProd A ((toProd A).symm pq.1 * (toProd A).symm pq.2)) := by
  have h : (fun pq : (E × ℝ) × (E × ℝ) ↦
      toProd A ((toProd A).symm pq.1 * (toProd A).symm pq.2)) =
      fun pq ↦ (pq.1.1 + expOp A pq.1.2 pq.2.1, pq.1.2 + pq.2.2) := funext fun _ ↦ rfl
  rw [h]
  have hact : ContDiff ℝ ω (fun pq : (E × ℝ) × (E × ℝ) ↦ expOp A pq.1.2 pq.2.1) :=
    ((contDiff_expOp A).comp (contDiff_snd.comp contDiff_fst)).clm_apply
      (contDiff_fst.comp contDiff_snd)
  exact ((contDiff_fst.comp contDiff_fst).add hact).prodMk
    ((contDiff_snd.comp contDiff_fst).add (contDiff_snd.comp contDiff_snd))

private theorem contDiff_inv_model (A : E →L[ℝ] E) :
    ContDiff ℝ ω (fun p : E × ℝ ↦ toProd A ((toProd A).symm p)⁻¹) := by
  have h : (fun p : E × ℝ ↦ toProd A ((toProd A).symm p)⁻¹) =
      fun p ↦ (-(expOp A (-p.2) p.1), -p.2) := funext fun _ ↦ rfl
  rw [h]
  exact (((contDiff_expOp A).comp contDiff_snd.neg).clm_apply contDiff_fst).neg.prodMk
    contDiff_snd.neg

/-- `SemidirectProdR A` is a real-analytic (and hence `C^∞`) Lie group modelled on `E × ℝ`. -/
instance instLieGroup : LieGroup 𝓘(ℝ, E × ℝ) ω (SemidirectProdR A) where
  contMDiff_mul := by
    change ContMDiff (ModelWithCorners.prod 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E × ℝ)) 𝓘(ℝ, E × ℝ) ω
      (fun pq : (E × ℝ) × (E × ℝ) ↦ toProd A ((toProd A).symm pq.1 * (toProd A).symm pq.2))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_mul_model A).contMDiff
  contMDiff_inv := (contDiff_inv_model A).contMDiff
end GroupStructure

/-! ### 4. Left-invariant vector fields and explicit Lie bracket -/

section LieAlgebra
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Canonical continuous linear equivalence identifying the model space `E × ℝ` with the tangent
Lie algebra `GroupLieAlgebra 𝓘(ℝ, E × ℝ) (SemidirectProdR A)` at `1`. -/
def ofProd (A : E →L[ℝ] E) : (E × ℝ) ≃L[ℝ] GroupLieAlgebra 𝓘(ℝ, E × ℝ) (SemidirectProdR A) :=
  (tangentSpaceCastModel 𝓘(ℝ, E × ℝ) (1 : SemidirectProdR A)).symm

/-- Embed a horizontal vector `u : E` into `GroupLieAlgebra 𝓘(ℝ, E × ℝ) (SemidirectProdR A)`. -/
def horizLie (A : E →L[ℝ] E) (u : E) : GroupLieAlgebra 𝓘(ℝ, E × ℝ) (SemidirectProdR A) :=
  ofProd A (u, 0)

/-- Embed a vertical scalar `τ : ℝ` into `GroupLieAlgebra 𝓘(ℝ, E × ℝ) (SemidirectProdR A)`. -/
def vertLie (A : E →L[ℝ] E) (τ : ℝ) : GroupLieAlgebra 𝓘(ℝ, E × ℝ) (SemidirectProdR A) :=
  ofProd A (0, τ)

/-- Canonical vertical generator `(0, 1)` of `GroupLieAlgebra 𝓘(ℝ, E × ℝ) (SemidirectProdR A)`. -/
def reebLie (A : E →L[ℝ] E) : GroupLieAlgebra 𝓘(ℝ, E × ℝ) (SemidirectProdR A) := ofProd A (0, 1)

section LieAlgebraAPI
variable (A : E →L[ℝ] E)
theorem ofProd_def :
    ofProd A = (tangentSpaceCastModel 𝓘(ℝ, E × ℝ) (1 : SemidirectProdR A)).symm := (rfl)

theorem ofProd_symm_eq :
    (ofProd A).symm = tangentSpaceCastModel 𝓘(ℝ, E × ℝ) (1 : SemidirectProdR A) := (rfl)

theorem horizLie_def (u : E) : horizLie A u = ofProd A (u, 0) := (rfl)

theorem vertLie_def (τ : ℝ) : vertLie A τ = ofProd A (0, τ) := (rfl)

theorem reebLie_def : reebLie A = ofProd A (0, 1) := (rfl)

@[simp, grind =] theorem tangentSpaceCastModel_ofProd (v : E × ℝ) :
    tangentSpaceCastModel 𝓘(ℝ, E × ℝ) (1 : SemidirectProdR A) (ofProd A v) = v := (rfl)

@[simp] theorem vertLie_one : vertLie A 1 = reebLie A := (rfl)

@[simp] theorem horizLie_zero : horizLie A 0 = 0 := map_zero (ofProd A)

@[simp] theorem vertLie_zero : vertLie A 0 = 0 := map_zero (ofProd A)

@[simp] theorem horizLie_add (u v : E) : horizLie A (u + v) = horizLie A u + horizLie A v := by
  rw [horizLie_def, horizLie_def, horizLie_def, ← map_add, Prod.mk_add_mk, add_zero]

@[simp] theorem horizLie_sub (u v : E) : horizLie A (u - v) = horizLie A u - horizLie A v := by
  rw [horizLie_def, horizLie_def, horizLie_def, ← map_sub, Prod.mk_sub_mk, sub_zero]

@[simp] theorem horizLie_neg (u : E) : horizLie A (-u) = -horizLie A u := by
  rw [horizLie_def, horizLie_def, ← map_neg, Prod.neg_mk, neg_zero]

@[simp] theorem horizLie_smul (c : ℝ) (u : E) : horizLie A (c • u) = c • horizLie A u := by
  rw [horizLie_def, horizLie_def, ← map_smul, Prod.smul_mk, smul_zero]

theorem vertLie_eq_smul_reebLie (τ : ℝ) : vertLie A τ = τ • reebLie A := by
  rw [vertLie_def, reebLie_def, ← map_smul, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]

theorem ofProd_eq_horizLie_add_vertLie (u : E) (τ : ℝ) :
    ofProd A (u, τ) = horizLie A u + vertLie A τ := by
  rw [horizLie_def, vertLie_def, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

@[simp, grind =] theorem tangentSpaceCastModel_horizLie (u : E) :
    tangentSpaceCastModel 𝓘(ℝ, E × ℝ) (1 : SemidirectProdR A) (horizLie A u) = (u, 0) := (rfl)

@[simp, grind =] theorem tangentSpaceCastModel_vertLie (τ : ℝ) :
    tangentSpaceCastModel 𝓘(ℝ, E × ℝ) (1 : SemidirectProdR A) (vertLie A τ) = (0, τ) := (rfl)

@[simp, grind =] theorem tangentSpaceCastModel_reebLie :
    tangentSpaceCastModel 𝓘(ℝ, E × ℝ) (1 : SemidirectProdR A) (reebLie A) = (0, 1) := (rfl)

@[simp] theorem ofProd_symm_horizLie (u : E) : (ofProd A).symm (horizLie A u) = (u, 0) := (rfl)

@[simp] theorem ofProd_symm_vertLie (τ : ℝ) : (ofProd A).symm (vertLie A τ) = (0, τ) := (rfl)

@[simp] theorem ofProd_symm_reebLie : (ofProd A).symm (reebLie A) = (0, 1) := (rfl)

theorem horizLie_injective : Function.Injective (horizLie A) :=
  fun _ _ h ↦ (Prod.mk.inj (congrArg (ofProd A).symm h)).1

@[simp] theorem horizLie_inj {u v : E} : horizLie A u = horizLie A v ↔ u = v :=
  (horizLie_injective A).eq_iff

@[simp] theorem horizLie_eq_zero_iff {u : E} : horizLie A u = 0 ↔ u = 0 := by
  rw [← horizLie_zero A, horizLie_inj]

theorem reebLie_ne_zero : reebLie A ≠ 0 :=
  fun h ↦ one_ne_zero (congrArg (fun x ↦ ((ofProd A).symm x).2) h)
end LieAlgebraAPI

variable {A : E →L[ℝ] E}

/-- The left-invariant vector field generated by `v ∈ T₁(SemidirectProdR A)` evaluates at `p`, in
model coordinates, to `(exp(p.vert • A) v.1, v.2)`. -/
theorem tangentSpaceCastModel_mulInvariantVectorField
    (v : GroupLieAlgebra 𝓘(ℝ, E × ℝ) (SemidirectProdR A)) (p : SemidirectProdR A) :
    tangentSpaceCastModel 𝓘(ℝ, E × ℝ) p (mulInvariantVectorField v p) =
      (expOp A p.vert (tangentSpaceCastModel 𝓘(ℝ, E × ℝ) (1 : SemidirectProdR A) v).1,
        (tangentSpaceCastModel 𝓘(ℝ, E × ℝ) (1 : SemidirectProdR A) v).2) :=
  mfderiv_mul_left_apply p 1 v

@[simp] theorem tangentSpaceCastModel_mulInvariantVectorField_ofProd
    (u : E) (τ : ℝ) (p : SemidirectProdR A) :
    tangentSpaceCastModel 𝓘(ℝ, E × ℝ) p (mulInvariantVectorField (ofProd A (u, τ)) p) =
      (expOp A p.vert u, τ) :=
  tangentSpaceCastModel_mulInvariantVectorField (ofProd A (u, τ)) p

private theorem hasFDerivAt_mulInvariantVectorField_zero
    (v : GroupLieAlgebra 𝓘(ℝ, E × ℝ) (SemidirectProdR A)) :
    HasFDerivAt
      (fun p : E × ℝ ↦ tangentSpaceCastModel 𝓘(ℝ, E × ℝ) ((toProd A).symm p)
        (mulInvariantVectorField v ((toProd A).symm p)))
      ((ContinuousLinearMap.inl ℝ E ℝ).comp
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
            (A (tangentSpaceCastModel 𝓘(ℝ, E × ℝ) (1 : SemidirectProdR A) v).1)).comp
          (ContinuousLinearMap.snd ℝ E ℝ))) 0 := by
  set v0 : E × ℝ := tangentSpaceCastModel 𝓘(ℝ, E × ℝ) (1 : SemidirectProdR A) v
  rw [show (fun p : E × ℝ ↦ tangentSpaceCastModel 𝓘(ℝ, E × ℝ) ((toProd A).symm p)
      (mulInvariantVectorField v ((toProd A).symm p))) = fun p ↦ (expOp A p.2 v0.1, v0.2) from
    funext fun p ↦ tangentSpaceCastModel_mulInvariantVectorField v ((toProd A).symm p)]
  have h1 : HasDerivAt (fun s : ℝ ↦ expOp A s v0.1) (A v0.1) 0 := by
    simpa using hasDerivAt_expOp_apply A v0.1 0
  have h2 := h1.hasFDerivAt
  rw [← show ContinuousLinearMap.snd ℝ E ℝ (0 : E × ℝ) = 0 from rfl] at h2
  have hpair := (h2.comp (0 : E × ℝ) (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt).prodMk
    (hasFDerivAt_const v0.2 (0 : E × ℝ))
  have heq : ((ContinuousLinearMap.toSpanSingleton ℝ (A v0.1)).comp
        (ContinuousLinearMap.snd ℝ E ℝ)).prod (0 : (E × ℝ) →L[ℝ] ℝ) =
      (ContinuousLinearMap.inl ℝ E ℝ).comp ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (A v0.1)).comp (ContinuousLinearMap.snd ℝ E ℝ)) := by ext x <;> simp
  rwa [heq] at hpair

/-- Explicit formula for the Lie bracket on `GroupLieAlgebra 𝓘(ℝ, E × ℝ) (SemidirectProdR A)`:
`⁅ofProd A (u₁, τ₁), ofProd A (u₂, τ₂)⁆ = horizLie A (τ₁ • A u₂ - τ₂ • A u₁)`. -/
theorem bracket_apply (u₁ u₂ : E) (τ₁ τ₂ : ℝ) :
    ⁅ofProd A (u₁, τ₁), ofProd A (u₂, τ₂)⁆ = horizLie A (τ₁ • A u₂ - τ₂ • A u₁) := by
  let I := 𝓘(ℝ, E × ℝ); let f := (toProdDiffeomorph A).symm
  let v : GroupLieAlgebra I (SemidirectProdR A) := ofProd A (u₁, τ₁)
  let w : GroupLieAlgebra I (SemidirectProdR A) := ofProd A (u₂, τ₂)
  apply (tangentSpaceCastModel I (1 : SemidirectProdR A)).injective
  rw [tangentSpaceCastModel_horizLie]
  let V : (E × ℝ) → (E × ℝ) := fun p ↦
    tangentSpaceCastModel I ((toProd A).symm p) (mulInvariantVectorField v ((toProd A).symm p))
  let W : (E × ℝ) → (E × ℝ) := fun p ↦
    tangentSpaceCastModel I ((toProd A).symm p) (mulInvariantVectorField w ((toProd A).symm p))
  have hbr : tangentSpaceCastModel I (1 : SemidirectProdR A) ⁅v, w⁆ =
      VectorField.lieBracket ℝ V W 0 := by
    have hpull := VectorField.mpullback_mlieBracket (I := I) (I' := I) (n := ∞) (f := f)
      (V := mulInvariantVectorField v) (W := mulInvariantVectorField w) (x₀ := (0 : E × ℝ))
      (mdifferentiableAt_mulInvariantVectorField v) (mdifferentiableAt_mulInvariantVectorField w)
      f.contMDiff.contMDiffAt (by simp)
    have hmf_inv : ∀ (x : E × ℝ) (u : TangentSpace I (f x)),
        (mfderiv I I f x).inverse u = tangentSpaceCastModel I (f x) u := fun x u ↦ by
      have hleft : (mfderiv I I (toProdDiffeomorph A) (f x)).comp (mfderiv I I f x) =
          ContinuousLinearMap.id ℝ _ := by
        ext u'; exact f.mfderiv_symm_apply_mfderiv_apply (by simp) x u'
      have hright : (mfderiv I I f x).comp (mfderiv I I (toProdDiffeomorph A) (f x)) =
          ContinuousLinearMap.id ℝ _ := by
        ext u'; exact f.mfderiv_apply_mfderiv_symm_apply (by simp) x u'
      rw [ContinuousLinearMap.inverse_eq hright hleft]
      exact congrArg (fun L ↦ L u) (ContinuousLinearMap.id ℝ (E × ℝ)).mfderiv_eq
    have hV : VectorField.mpullback I I f (mulInvariantVectorField v) = V :=
      funext fun x ↦ hmf_inv x _
    have hW : VectorField.mpullback I I f (mulInvariantVectorField w) = W :=
      funext fun x ↦ hmf_inv x _
    have hL : VectorField.mpullback I I f (VectorField.mlieBracket I (mulInvariantVectorField v)
        (mulInvariantVectorField w)) 0 = tangentSpaceCastModel I (1 : SemidirectProdR A) ⁅v, w⁆ :=
      hmf_inv 0 _
    rw [hL, hV, hW] at hpull
    have hE : VectorField.mlieBracket I V W (0 : E × ℝ) =
        VectorField.lieBracket ℝ V W (0 : E × ℝ) := by
      let V' : Π x : E × ℝ, TangentSpace I x := V
      let W' : Π x : E × ℝ, TangentSpace I x := W
      have h := VectorField.mlieBracketWithin_eq_lieBracketWithin
        (𝕜 := ℝ) (E := E × ℝ) (s := Set.univ) (V := V') (W := W')
      rw [VectorField.mlieBracketWithin_univ, VectorField.lieBracketWithin_univ] at h
      exact congrFun h (0 : E × ℝ)
    exact hpull.trans hE
  rw [hbr, VectorField.lieBracket, (hasFDerivAt_mulInvariantVectorField_zero v).fderiv,
    (hasFDerivAt_mulInvariantVectorField_zero w).fderiv]
  have hV0 : V 0 = (u₁, τ₁) := by
    change tangentSpaceCastModel I (1 : SemidirectProdR A) (mulInvariantVectorField v 1) = _
    rw [mulInvariantVectorField_one]; rfl
  have hW0 : W 0 = (u₂, τ₂) := by
    change tangentSpaceCastModel I (1 : SemidirectProdR A) (mulInvariantVectorField w 1) = _
    rw [mulInvariantVectorField_one]; rfl
  rw [hV0, hW0]; simp [v, w]

/-- Convenience form of `bracket_apply` for uncurried pairs `v₁ v₂ : E × ℝ`. -/
theorem bracket_ofProd_eq (v₁ v₂ : E × ℝ) :
    ⁅ofProd A v₁, ofProd A v₂⁆ = ofProd A (v₁.2 • A v₂.1 - v₂.2 • A v₁.1, 0) :=
  bracket_apply v₁.1 v₂.1 v₁.2 v₂.2

/-- Coordinates of a Lie bracket under `(ofProd A).symm`. -/
theorem ofProd_symm_bracket (v w : GroupLieAlgebra 𝓘(ℝ, E × ℝ) (SemidirectProdR A)) :
    (ofProd A).symm ⁅v, w⁆ =
      (((ofProd A).symm v).2 • A ((ofProd A).symm w).1 -
        ((ofProd A).symm w).2 • A ((ofProd A).symm v).1, 0) := by
  conv_lhs => rw [← (ofProd A).apply_symm_apply v, ← (ofProd A).apply_symm_apply w,
    bracket_ofProd_eq]
  rfl

@[simp] theorem bracket_horizLie_horizLie (u v : E) : ⁅horizLie A u, horizLie A v⁆ = 0 := by
  change ⁅ofProd A (u, 0), ofProd A (v, 0)⁆ = 0; rw [bracket_apply]; simp

@[simp] theorem bracket_reebLie_horizLie (u : E) :
    ⁅reebLie A, horizLie A u⁆ = horizLie A (A u) := by
  change ⁅ofProd A (0, 1), ofProd A (u, 0)⁆ = horizLie A (A u); rw [bracket_apply]; simp

@[simp] theorem bracket_horizLie_reebLie (u : E) :
    ⁅horizLie A u, reebLie A⁆ = -horizLie A (A u) := by
  rw [← lie_skew, bracket_reebLie_horizLie]

/-- The vertical generator `reebLie A` commutes with itself: `⁅reebLie A, reebLie A⁆ = 0`. -/
theorem bracket_reebLie_reebLie : ⁅reebLie A, reebLie A⁆ = 0 := lie_self (reebLie A)

/-- When `A = 0`, `SemidirectProdR 0` is an abelian Lie group (its Lie bracket vanishes). -/
theorem bracket_zero_eq_zero (v w : GroupLieAlgebra 𝓘(ℝ, E × ℝ) (SemidirectProdR (0 : E →L[ℝ] E))) :
    ⁅v, w⁆ = 0 := by
  apply (ofProd (0 : E →L[ℝ] E)).symm.injective
  rw [ofProd_symm_bracket, map_zero]; simp
end LieAlgebra

/-! ### 5. Explicit conjugation and adjoint representation -/

section AdjointAction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {A : E →L[ℝ] E}

/-- Explicit conjugation formula in `SemidirectProdR A`:
`(v, t) * (w, s) * (v, t)⁻¹ = (v + exp(t A) w - exp(s A) v, s)`. -/
theorem conj_eq (p q : SemidirectProdR A) :
    p * q * p⁻¹ = mk (p.horiz + expOp A p.vert q.horiz - expOp A q.vert p.horiz) q.vert := by
  ext
  · simp only [horiz_mul, vert_mul, horiz_inv, horiz_mk, map_neg]
    have hmul : expOp A (p.vert + q.vert) (expOp A (-p.vert) p.horiz) = expOp A q.vert p.horiz := by
      change (expOp A (p.vert + q.vert) * expOp A (-p.vert)) p.horiz = _
      rw [← expOp_add]; congr 2; ring
    rw [hmul, sub_eq_add_neg]
  · simp

private theorem hasMFDerivAt_conj (p : SemidirectProdR A) :
    HasMFDerivAt 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E × ℝ)
      (TauCeti.Lie.conjDiffeomorph (I := 𝓘(ℝ, E × ℝ)) (n := 1) p) 1
      (((expOp A p.vert).comp (ContinuousLinearMap.fst ℝ E ℝ) -
          (ContinuousLinearMap.toSpanSingleton ℝ (A p.horiz)).comp
            (ContinuousLinearMap.snd ℝ E ℝ)).prod
        (ContinuousLinearMap.snd ℝ E ℝ)) := by
  have hfun : (TauCeti.Lie.conjDiffeomorph (I := 𝓘(ℝ, E × ℝ)) (n := 1) p :
      SemidirectProdR A → SemidirectProdR A) =
      (toProd A).symm ∘
        (fun q : E × ℝ ↦ (p.horiz + expOp A p.vert q.1 - expOp A q.2 p.horiz, q.2)) ∘
        toProd A := by
    funext q; rw [TauCeti.Lie.conjDiffeomorph_apply, conj_eq]; rfl
  rw [hfun]
  have h1 : HasFDerivAt (fun q : E × ℝ ↦ p.horiz + expOp A p.vert q.1)
      ((expOp A p.vert).comp (ContinuousLinearMap.fst ℝ E ℝ)) 0 :=
    ((expOp A p.vert).comp (ContinuousLinearMap.fst ℝ E ℝ)).hasFDerivAt.const_add p.horiz
  have h2_deriv : HasDerivAt (fun s : ℝ ↦ expOp A s p.horiz) (A p.horiz) 0 := by
    simpa using hasDerivAt_expOp_apply A p.horiz 0
  have h2 : HasFDerivAt (fun q : E × ℝ ↦ expOp A q.2 p.horiz)
      ((ContinuousLinearMap.toSpanSingleton ℝ (A p.horiz)).comp
        (ContinuousLinearMap.snd ℝ E ℝ)) 0 := by
    have h2' := h2_deriv.hasFDerivAt
    rw [← show ContinuousLinearMap.snd ℝ E ℝ (0 : E × ℝ) = 0 from rfl] at h2'
    exact h2'.comp (0 : E × ℝ) (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt
  exact ((h1.sub h2).prodMk (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt).hasMFDerivAt

/-- Explicit formula for `Ad_p` on `T₁(SemidirectProdR A)` in model coordinates `E × ℝ`:
`Ad_{(v, t)} (u, τ) = (exp(t A) u - τ • A v, τ)`. -/
theorem tangentSpaceCastModel_adjointContinuousLinearMap (p : SemidirectProdR A)
    (v : GroupLieAlgebra 𝓘(ℝ, E × ℝ) (SemidirectProdR A)) :
    tangentSpaceCastModel 𝓘(ℝ, E × ℝ) (1 : SemidirectProdR A)
        (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, E × ℝ)) p v) =
      (expOp A p.vert (tangentSpaceCastModel 𝓘(ℝ, E × ℝ) (1 : SemidirectProdR A) v).1 -
          (tangentSpaceCastModel 𝓘(ℝ, E × ℝ) (1 : SemidirectProdR A) v).2 • A p.horiz,
        (tangentSpaceCastModel 𝓘(ℝ, E × ℝ) (1 : SemidirectProdR A) v).2) := by
  rw [TauCeti.Lie.adjointContinuousLinearMap_apply, (hasMFDerivAt_conj p).mfderiv]
  change (((expOp A p.vert).comp (ContinuousLinearMap.fst ℝ E ℝ) -
      (ContinuousLinearMap.toSpanSingleton ℝ (A p.horiz)).comp
        (ContinuousLinearMap.snd ℝ E ℝ)).prod
    (ContinuousLinearMap.snd ℝ E ℝ))
    (tangentSpaceCastModel 𝓘(ℝ, E × ℝ) (1 : SemidirectProdR A) v) = _
  simp

/-- Explicit formula for `tangentAd p` on `SemidirectProdR A` in model coordinates `E × ℝ`. -/
theorem tangentAd_apply (p : SemidirectProdR A)
    (v : GroupLieAlgebra 𝓘(ℝ, E × ℝ) (SemidirectProdR A)) :
    tangentSpaceCastModel 𝓘(ℝ, E × ℝ) (1 : SemidirectProdR A)
        (TauCeti.Lie.tangentAd (I := 𝓘(ℝ, E × ℝ)) p v) =
      (expOp A p.vert (tangentSpaceCastModel 𝓘(ℝ, E × ℝ) (1 : SemidirectProdR A) v).1 -
          (tangentSpaceCastModel 𝓘(ℝ, E × ℝ) (1 : SemidirectProdR A) v).2 • A p.horiz,
        (tangentSpaceCastModel 𝓘(ℝ, E × ℝ) (1 : SemidirectProdR A) v).2) := by
  rw [TauCeti.Lie.tangentAd_apply]
  exact tangentSpaceCastModel_adjointContinuousLinearMap p v

/-- Coordinates of `tangentAd p v` under `(ofProd A).symm`. -/
theorem ofProd_symm_tangentAd (p : SemidirectProdR A)
    (v : GroupLieAlgebra 𝓘(ℝ, E × ℝ) (SemidirectProdR A)) :
    (ofProd A).symm (TauCeti.Lie.tangentAd (I := 𝓘(ℝ, E × ℝ)) p v) =
      (expOp A p.vert ((ofProd A).symm v).1 - ((ofProd A).symm v).2 • A p.horiz,
        ((ofProd A).symm v).2) :=
  tangentAd_apply p v

/-- For a horizontal element `g = (v, 0)`, `Ad_g Z = Z - (A v, 0)`. -/
theorem tangentAd_horiz_reebLie (A : E →L[ℝ] E) (v : E) :
    TauCeti.Lie.tangentAd (I := 𝓘(ℝ, E × ℝ)) (mk (A := A) v 0) (reebLie A) =
      reebLie A - horizLie A (A v) := by
  apply (ofProd A).symm.injective
  rw [ofProd_symm_tangentAd, map_sub]
  simp

/-- Horizontal elements act trivially by `Ad` on the horizontal subalgebra `E × {0}`. -/
theorem tangentAd_horiz_horizLie (A : E →L[ℝ] E) (v u : E) :
    TauCeti.Lie.tangentAd (I := 𝓘(ℝ, E × ℝ)) (mk (A := A) v 0) (horizLie A u) = horizLie A u := by
  apply (ofProd A).symm.injective
  rw [ofProd_symm_tangentAd]
  simp

/-- Eigenvector invariance under the full adjoint action: if `A u = c • u`, then every element
`g ∈ SemidirectProdR A` scales `(u, 0)` by `exp (g.vert * c)`. -/
theorem tangentAd_eigen_horizLie {A : E →L[ℝ] E} {u : E} {c : ℝ}
    (hu : A u = c • u) (g : SemidirectProdR A) :
    TauCeti.Lie.tangentAd (I := 𝓘(ℝ, E × ℝ)) g (horizLie A u) =
      Real.exp (g.vert * c) • horizLie A u := by
  apply (ofProd A).symm.injective
  rw [ofProd_symm_tangentAd, map_smul]
  simp [expOp_apply_of_eigen hu]

end AdjointAction

/-! ### 6. Left-invariant nondegenerate metrics, bilinear builders, and Koszul formula -/

section BilinearBuilders
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Block-diagonal continuous bilinear form on `E × ℝ` sending
`((u₁, τ₁), (u₂, τ₂)) ↦ bE u₁ u₂ + ε * τ₁ * τ₂`. -/
def blockBilin (bE : E →L[ℝ] E →L[ℝ] ℝ) (ε : ℝ) : (E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ (E × ℝ) E ℝ).flip (ContinuousLinearMap.fst ℝ E ℝ)).comp
      (bE.comp (ContinuousLinearMap.fst ℝ E ℝ)) +
    ContinuousLinearMap.smulRight (ε • ContinuousLinearMap.snd ℝ E ℝ)
      (ContinuousLinearMap.snd ℝ E ℝ)

theorem blockBilin_def (bE : E →L[ℝ] E →L[ℝ] ℝ) (ε : ℝ) :
    blockBilin bE ε =
      ((ContinuousLinearMap.compL ℝ (E × ℝ) E ℝ).flip (ContinuousLinearMap.fst ℝ E ℝ)).comp
          (bE.comp (ContinuousLinearMap.fst ℝ E ℝ)) +
        ContinuousLinearMap.smulRight (ε • ContinuousLinearMap.snd ℝ E ℝ)
          (ContinuousLinearMap.snd ℝ E ℝ) := (rfl)

@[simp, grind =] theorem blockBilin_apply (bE : E →L[ℝ] E →L[ℝ] ℝ) (ε : ℝ) (x y : E × ℝ) :
    blockBilin bE ε x y = bE x.1 y.1 + ε * x.2 * y.2 := by simp [blockBilin, mul_assoc]

/-- `blockBilin bE ε` is symmetric whenever `bE` is symmetric. -/
theorem isSymm_blockBilin {bE : E →L[ℝ] E →L[ℝ] ℝ} (hsymm : bE.toBilinForm.IsSymm) (ε : ℝ) :
    (blockBilin bE ε).toBilinForm.IsSymm := ⟨fun x y ↦ by
  simp only [ContinuousLinearMap.toBilinForm_apply, blockBilin_apply]
  rw [show bE y.1 x.1 = bE x.1 y.1 from hsymm.eq y.1 x.1]; ring⟩

/-- `blockBilin bE ε` is nondegenerate whenever `bE` is nondegenerate and `ε ≠ 0`. -/
theorem nondegenerate_blockBilin {bE : E →L[ℝ] E →L[ℝ] ℝ}
    (hnd : bE.toBilinForm.Nondegenerate) {ε : ℝ} (hε : ε ≠ 0) :
    (blockBilin bE ε).toBilinForm.Nondegenerate := by
  refine ⟨fun x hx ↦ Prod.ext (hnd.1 x.1 fun w ↦ ?_) ?_,
    fun y hy ↦ Prod.ext (hnd.2 y.1 fun w ↦ ?_) ?_⟩
  · simpa only [ContinuousLinearMap.toBilinForm_apply, blockBilin_apply, mul_zero,
      add_zero] using hx (w, 0)
  · have h := hx (0, 1)
    simp only [ContinuousLinearMap.toBilinForm_apply, blockBilin_apply, map_zero, zero_add,
      mul_one] at h
    exact (mul_eq_zero.mp h).resolve_left hε
  · simpa only [ContinuousLinearMap.toBilinForm_apply, blockBilin_apply, mul_zero, zero_mul,
      add_zero] using hy (w, 0)
  · have h := hy (0, 1)
    simp only [ContinuousLinearMap.toBilinForm_apply, blockBilin_apply, map_zero, zero_apply,
      zero_add, mul_one] at h
    exact (mul_eq_zero.mp h).resolve_left hε

/-- Signed-diagonal continuous bilinear form on `EuclideanSpace ℝ (Fin d)`:
`(u, v) ↦ ∑ i, ε i * u i * v i`. -/
def diagSignBilin {d : ℕ} (ε : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  ∑ i : Fin d, ContinuousLinearMap.smulRight (ε i • EuclideanSpace.proj i) (EuclideanSpace.proj i)

theorem diagSignBilin_def {d : ℕ} (ε : Fin d → ℝ) :
    diagSignBilin ε = ∑ i : Fin d,
      ContinuousLinearMap.smulRight (ε i • EuclideanSpace.proj i) (EuclideanSpace.proj i) := (rfl)

@[simp, grind =] theorem diagSignBilin_apply {d : ℕ} (ε : Fin d → ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) : diagSignBilin ε u v = ∑ i : Fin d, ε i * u i * v i := by
  simp [diagSignBilin, mul_assoc]

/-- Every diagonal bilinear form `diagSignBilin ε` is symmetric. -/
theorem isSymm_diagSignBilin {d : ℕ} (ε : Fin d → ℝ) : (diagSignBilin ε).toBilinForm.IsSymm :=
  ⟨fun u v ↦ by
    simp only [ContinuousLinearMap.toBilinForm_apply, diagSignBilin_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by ring⟩

/-- `diagSignBilin ε` is nondegenerate whenever every diagonal weight `ε i` is nonzero. -/
theorem nondegenerate_diagSignBilin {d : ℕ} {ε : Fin d → ℝ} (hε : ∀ i, ε i ≠ 0) :
    (diagSignBilin ε).toBilinForm.Nondegenerate := by
  have hleft : (diagSignBilin ε).toBilinForm.SeparatingLeft := fun u hu ↦ by
    ext i
    have hi := hu (EuclideanSpace.single i (1 : ℝ))
    simp only [ContinuousLinearMap.toBilinForm_apply, diagSignBilin_apply] at hi
    rw [Finset.sum_eq_single i] at hi
    · exact (mul_eq_zero.mp (by simpa [EuclideanSpace.single] using hi)).resolve_left (hε i)
    · intro j _ hji
      rw [show (EuclideanSpace.single i (1 : ℝ)) j = 0 by simp [EuclideanSpace.single, hji],
        mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ i)).elim
  exact ⟨hleft, fun v hv ↦ hleft v fun w ↦ (isSymm_diagSignBilin ε).eq v w ▸ hv w⟩
end BilinearBuilders

section LeftInvariantMetric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable (A : E →L[ℝ] E) (b : (E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ)

/-- Pull back a continuous bilinear form `b` on `E × ℝ` to the tangent space at the identity of
`SemidirectProdR A` via `(ofProd A).symm`. -/
def pullbackForm :
    TangentSpace 𝓘(ℝ, E × ℝ) (1 : SemidirectProdR A) →L[ℝ]
      TangentSpace 𝓘(ℝ, E × ℝ) (1 : SemidirectProdR A) →L[ℝ] ℝ :=
  (ofProd A).arrowCongr ((ofProd A).arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) b

theorem pullbackForm_def : pullbackForm A b =
    (ofProd A).arrowCongr ((ofProd A).arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) b := (rfl)

@[simp, grind =] theorem pullbackForm_apply
    (v w : TangentSpace 𝓘(ℝ, E × ℝ) (1 : SemidirectProdR A)) :
    pullbackForm A b v w = b ((ofProd A).symm v) ((ofProd A).symm w) := (rfl)

theorem pullbackForm_ofProd (u v : E × ℝ) :
    pullbackForm A b (ofProd A u) (ofProd A v) = b u v := (rfl)

/-- Symmetry of `pullbackForm A b` from symmetry of `b`. -/
theorem isSymm_pullbackForm {b : (E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ} (hsymm : b.toBilinForm.IsSymm) :
    (pullbackForm A b).toBilinForm.IsSymm := ⟨fun _ _ ↦ hsymm.eq _ _⟩

/-- Nondegeneracy of `pullbackForm A b` from nondegeneracy of `b`. -/
theorem nondegenerate_pullbackForm {b : (E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ}
    (hnd : b.toBilinForm.Nondegenerate) : (pullbackForm A b).toBilinForm.Nondegenerate := by
  have hcongr : (pullbackForm A b).toBilinForm =
      LinearMap.BilinForm.congr (ofProd A).toLinearEquiv b.toBilinForm := by ext _ _; rfl
  rw [hcongr]; exact hnd.congr (ofProd A).toLinearEquiv

variable (hsymm : b.toBilinForm.IsSymm) (hnd : b.toBilinForm.Nondegenerate)

/-- The left-invariant smooth nondegenerate metric on `SemidirectProdR A` determined by a
symmetric nondegenerate continuous bilinear form `b` on `E × ℝ`. -/
def leftInvariantMetric :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E × ℝ)) (M := SemidirectProdR A) :=
  TauCeti.Manifold.leftInvariantNondegenerateMetric (pullbackForm A b)
    (isSymm_pullbackForm A hsymm) (nondegenerate_pullbackForm A hnd)

theorem leftInvariantMetric_def : leftInvariantMetric A b hsymm hnd =
    TauCeti.Manifold.leftInvariantNondegenerateMetric (pullbackForm A b)
      (isSymm_pullbackForm A hsymm) (nondegenerate_pullbackForm A hnd) := (rfl)

@[simp] theorem leftInvariantMetric_one : leftInvariantMetric A b hsymm hnd 1 = pullbackForm A b :=
  TauCeti.Manifold.leftInvariantNondegenerateMetric_one _ _ _

theorem leftInvariantMetric_one_ofProd (u v : E × ℝ) :
    leftInvariantMetric A b hsymm hnd 1 (ofProd A u) (ofProd A v) = b u v := by
  rw [leftInvariantMetric_one]; rfl

@[simp] theorem leftInvariantMetric_mulInvariantVectorField
    (x : SemidirectProdR A) (v w : GroupLieAlgebra 𝓘(ℝ, E × ℝ) (SemidirectProdR A)) :
    leftInvariantMetric A b hsymm hnd x
        (mulInvariantVectorField v x) (mulInvariantVectorField w x) =
      b ((ofProd A).symm v) ((ofProd A).symm w) :=
  TauCeti.Manifold.leftInvariantNondegenerateMetric_mulInvariantVectorField
    (pullbackForm A b) (isSymm_pullbackForm A hsymm) (nondegenerate_pullbackForm A hnd) x v w

theorem leftInvariantMetric_mulInvariantVectorField_ofProd (x : SemidirectProdR A) (u v : E × ℝ) :
    leftInvariantMetric A b hsymm hnd x
        (mulInvariantVectorField (ofProd A u) x) (mulInvariantVectorField (ofProd A v) x) =
      b u v := by rw [leftInvariantMetric_mulInvariantVectorField]; rfl

/-- Explicit pointwise formula for `leftInvariantMetric A b hsymm hnd` at any point `p` in model
coordinates `E × ℝ`. -/
theorem leftInvariantMetric_apply (p : SemidirectProdR A) (v w : TangentSpace 𝓘(ℝ, E × ℝ) p) :
    leftInvariantMetric A b hsymm hnd p v w =
      b (expOp A (-p.vert) (tangentSpaceCastModel 𝓘(ℝ, E × ℝ) p v).1,
          (tangentSpaceCastModel 𝓘(ℝ, E × ℝ) p v).2)
        (expOp A (-p.vert) (tangentSpaceCastModel 𝓘(ℝ, E × ℝ) p w).1,
          (tangentSpaceCastModel 𝓘(ℝ, E × ℝ) p w).2) := by
  have hrec : ∀ z : TangentSpace 𝓘(ℝ, E × ℝ) p,
      mulInvariantVectorField (ofProd A
        (expOp A (-p.vert) (tangentSpaceCastModel 𝓘(ℝ, E × ℝ) p z).1,
          (tangentSpaceCastModel 𝓘(ℝ, E × ℝ) p z).2)) p = z := fun z ↦ by
    apply (tangentSpaceCastModel 𝓘(ℝ, E × ℝ) p).injective
    rw [tangentSpaceCastModel_mulInvariantVectorField_ofProd]
    exact Prod.ext (expOp_apply_neg A p.vert _) rfl
  conv_lhs => rw [← hrec v, ← hrec w]
  exact leftInvariantMetric_mulInvariantVectorField_ofProd A b hsymm hnd p _ _
end LeftInvariantMetric

section Koszul
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable (A : E →L[ℝ] E) (b : (E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ)
variable (hsymm : b.toBilinForm.IsSymm) (hnd : b.toBilinForm.Nondegenerate)
variable {cov : CovariantDerivative 𝓘(ℝ, E × ℝ) (E × ℝ)
  (fun x : SemidirectProdR A ↦ TangentSpace 𝓘(ℝ, E × ℝ) x)}

private theorem leftInvariantMetric_const_on_invariant (y : SemidirectProdR A)
    (a c : GroupLieAlgebra 𝓘(ℝ, E × ℝ) (SemidirectProdR A)) :
    leftInvariantMetric A b hsymm hnd y
        (mulInvariantVectorField a y) (mulInvariantVectorField c y) =
      leftInvariantMetric A b hsymm hnd 1 a c := by
  rw [leftInvariantMetric_mulInvariantVectorField, leftInvariantMetric_one, pullbackForm_apply]

/-- **Milnor–Koszul formula** on `SemidirectProdR A` in model coordinates `E × ℝ`: for any
Levi-Civita connection `cov` of `leftInvariantMetric A b hsymm hnd`, evaluating
`2 g(∇_{X_{v₁}} X_{v₂}, X_d)` reduces to the algebraic bracket combination under `b`. -/
theorem two_apply_mulInvariantVectorField
    (hcov : (leftInvariantMetric A b hsymm hnd).IsLeviCivitaConnection cov)
    (v₁ v₂ d : E × ℝ) (x : SemidirectProdR A) :
    2 * (leftInvariantMetric A b hsymm hnd) x
          (cov (mulInvariantVectorField (ofProd A v₂)) x
            (mulInvariantVectorField (ofProd A v₁) x))
          (mulInvariantVectorField (ofProd A d) x) =
      b (v₁.2 • A v₂.1 - v₂.2 • A v₁.1, 0) d -
        b (v₂.2 • A d.1 - d.2 • A v₂.1, 0) v₁ +
        b (d.2 • A v₁.1 - v₁.2 • A d.1, 0) v₂ := by
  have hmk := hcov.two_apply_mulInvariantVectorField
    (leftInvariantMetric_const_on_invariant A b hsymm hnd) (ofProd A v₁) (ofProd A v₂)
    (ofProd A d) x
  simpa only [bracket_ofProd_eq, leftInvariantMetric_one_ofProd] using hmk

/-- **Algebraic Koszul determination** of the Levi-Civita connection on `SemidirectProdR A`:
if `c : E × ℝ` satisfies the algebraic Koszul identity against every `d : E × ℝ`, then
`∇_{X_{v₁}} X_{v₂} = X_c` everywhere on `SemidirectProdR A`. -/
theorem apply_mulInvariantVectorField_eq
    (hcov : (leftInvariantMetric A b hsymm hnd).IsLeviCivitaConnection cov)
    {v₁ v₂ c : E × ℝ}
    (hc : ∀ d : E × ℝ,
      2 * b c d = b (v₁.2 • A v₂.1 - v₂.2 • A v₁.1, 0) d -
        b (v₂.2 • A d.1 - d.2 • A v₂.1, 0) v₁ + b (d.2 • A v₁.1 - v₁.2 • A d.1, 0) v₂)
    (x : SemidirectProdR A) :
    cov (mulInvariantVectorField (ofProd A v₂)) x (mulInvariantVectorField (ofProd A v₁) x) =
      mulInvariantVectorField (ofProd A c) x := by
  refine hcov.apply_mulInvariantVectorField_eq
    (leftInvariantMetric_const_on_invariant A b hsymm hnd)
    (a := ofProd A v₁) (b := ofProd A v₂) (c := ofProd A c) (fun d ↦ ?_) x
  obtain ⟨d₀, rfl⟩ : ∃ d₀ : E × ℝ, ofProd A d₀ = d :=
    ⟨(ofProd A).symm d, (ofProd A).apply_symm_apply d⟩
  simpa only [bracket_ofProd_eq, leftInvariantMetric_one_ofProd] using hc d₀
end Koszul

/-! ### 7. Nontrivial witnesses in dimensions `2 + 1` and `4 + 1` -/

section Witnesses

private theorem exists_witness_fin2_signature_2_1 :
    let E := EuclideanSpace ℝ (Fin 2)
    let A : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
    let e0 : E := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let e1 : E := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    ∃ (g : TauCeti.Manifold.ContMDiffNondegenerateMetric
        (I := 𝓘(ℝ, E × ℝ)) (M := SemidirectProdR A)),
      LieGroup 𝓘(ℝ, E × ℝ) ω (SemidirectProdR A) ∧
      SimplyConnectedSpace (SemidirectProdR A) ∧
      ⁅reebLie A, horizLie A e0⁆ = horizLie A e0 ∧ ⁅reebLie A, horizLie A e0⁆ ≠ 0 ∧
      g 1 (horizLie A e0) (horizLie A e0) = 1 ∧ g 1 (horizLie A e1) (horizLie A e1) = -1 ∧
      g 1 (reebLie A) (reebLie A) = 1 ∧
      g 1 (horizLie A (e0 + e1)) (horizLie A (e0 + e1)) = 0 := by
  dsimp only
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearMap.id ℝ _
  let ε : Fin 2 → ℝ := ![1, -1]
  have hε : ∀ i : Fin 2, ε i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [ε]
  let b := blockBilin (diagSignBilin ε) 1
  have hsymm := isSymm_blockBilin (isSymm_diagSignBilin ε) 1
  have hnd := nondegenerate_blockBilin (nondegenerate_diagSignBilin hε) one_ne_zero
  refine ⟨leftInvariantMetric A b hsymm hnd, inferInstance, inferInstance, by simp, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [bracket_reebLie_horizLie]; intro h
    have hv := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) ((horizLie_eq_zero_iff A).mp h)
    simp [EuclideanSpace.single] at hv
  · rw [horizLie_def, leftInvariantMetric_one_ofProd]; simp [b, ε, EuclideanSpace.single]
  · rw [horizLie_def, leftInvariantMetric_one_ofProd]; simp [b, ε, EuclideanSpace.single]
  · rw [reebLie_def, leftInvariantMetric_one_ofProd]; simp [b, ε]
  · rw [horizLie_def, leftInvariantMetric_one_ofProd]; simp [b, ε, EuclideanSpace.single]

private def skewContactOp4 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (LinearMap.mk (AddHom.mk
      (fun u : EuclideanSpace ℝ (Fin 4) ↦ WithLp.toLp 2 ![-u 1, u 0, -u 3, u 2])
      (fun _ _ ↦ by ext i; fin_cases i <;> simp [add_comm]))
    (fun _ _ ↦ by ext i; fin_cases i <;> simp)).toContinuousLinearMap

private theorem skewContactOp4_apply (u : EuclideanSpace ℝ (Fin 4)) :
    skewContactOp4 u = WithLp.toLp 2 ![-u 1, u 0, -u 3, u 2] := (rfl)

private theorem exists_witness_fin4_signature_3_2 :
    let E := EuclideanSpace ℝ (Fin 4)
    let e0 : E := EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
    let e1 : E := EuclideanSpace.single (1 : Fin 4) (1 : ℝ)
    let e2 : E := EuclideanSpace.single (2 : Fin 4) (1 : ℝ)
    let e3 : E := EuclideanSpace.single (3 : Fin 4) (1 : ℝ)
    ∃ (A : E →L[ℝ] E)
      (g : TauCeti.Manifold.ContMDiffNondegenerateMetric
        (I := 𝓘(ℝ, E × ℝ)) (M := SemidirectProdR A)),
      (∀ u v : E, inner ℝ (A u) v = -inner ℝ u (A v)) ∧ A.comp A = -1 ∧
      LieGroup 𝓘(ℝ, E × ℝ) ω (SemidirectProdR A) ∧ SimplyConnectedSpace (SemidirectProdR A) ∧
      ⁅reebLie A, horizLie A e0⁆ = horizLie A e1 ∧ ⁅reebLie A, horizLie A e0⁆ ≠ 0 ∧
      g 1 (horizLie A e0) (horizLie A e0) = 1 ∧ g 1 (horizLie A e1) (horizLie A e1) = 1 ∧
      g 1 (horizLie A e2) (horizLie A e2) = -1 ∧ g 1 (horizLie A e3) (horizLie A e3) = -1 ∧
      g 1 (reebLie A) (reebLie A) = 1 ∧
      g 1 (horizLie A (e0 + e2)) (horizLie A (e0 + e2)) = 0 := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 4)
  let A : E →L[ℝ] E := skewContactOp4
  let ε : Fin 4 → ℝ := ![1, 1, -1, -1]
  have hε : ∀ i : Fin 4, ε i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [ε]
  let b := blockBilin (diagSignBilin ε) 1
  have hsymm := isSymm_blockBilin (isSymm_diagSignBilin ε) 1
  have hnd := nondegenerate_blockBilin (nondegenerate_diagSignBilin hε) one_ne_zero
  have hAe0 : A (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) =
      EuclideanSpace.single (1 : Fin 4) (1 : ℝ) := by
    ext i; rw [show A _ = _ from skewContactOp4_apply _]
    fin_cases i <;> simp [EuclideanSpace.single]
  refine ⟨A, leftInvariantMetric A b hsymm hnd, ?_, ?_, inferInstance, inferInstance,
    by rw [bracket_reebLie_horizLie, hAe0], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    simp only [PiLp.inner_apply, Fin.sum_univ_four, RCLike.inner_apply, conj_trivial]
    rw [show A u = _ from skewContactOp4_apply u, show A v = _ from skewContactOp4_apply v]
    simp; ring
  · ext u i; change (A (A u)) i = (-u) i
    rw [show A u = _ from skewContactOp4_apply u, show A _ =
      WithLp.toLp 2 ![-(u 0), -u 1, -(u 2), -u 3] by
        ext j; rw [skewContactOp4_apply]; fin_cases j <;> simp]
    fin_cases i <;> simp
  · rw [bracket_reebLie_horizLie, hAe0]; intro h
    have hv := congrArg (fun u : E ↦ u 1) ((horizLie_eq_zero_iff A).mp h)
    simp [EuclideanSpace.single] at hv
  · rw [horizLie_def, leftInvariantMetric_one_ofProd]; simp [b, ε, EuclideanSpace.single]
  · rw [horizLie_def, leftInvariantMetric_one_ofProd]; simp [b, ε, EuclideanSpace.single]
  · rw [horizLie_def, leftInvariantMetric_one_ofProd]; simp [b, ε, EuclideanSpace.single]
  · rw [horizLie_def, leftInvariantMetric_one_ofProd]; simp [b, ε, EuclideanSpace.single]
  · rw [reebLie_def, leftInvariantMetric_one_ofProd]; simp [b, ε]
  · rw [horizLie_def, leftInvariantMetric_one_ofProd]; simp [b, ε, EuclideanSpace.single]

end Witnesses

end SemidirectProdR

end TauCeti

end
