/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.HodgeStar
public import PaperLib.Geometry.Lorentzian.NullTetrad
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.CechClass
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.CechDeRham
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.ModPresheaf
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.ShortExact

import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.DifferentialForm.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Exterior Calculus of Maxwell and Force-Free Electromagnetic Fields on Lorentzian Manifolds

This module develops, under standard Lean axioms, the coordinate-free exterior-calculus theory of
electromagnetic 2-forms and Force-Free Electrodynamics (FFE) on smooth pseudo-Riemannian and
four-dimensional Lorentzian manifolds: the quadratic electromagnetic invariant
$F_{\mu\nu}F^{\mu\nu}$, magnetically dominated / electrically dominated / null regime predicates,
Cartan involutivity of $\ker F$ for closed 2-forms, the Maxwell current density 1-form
$j = \star d \star F$ and sharp vector field $j^\sharp$, force-free and vacuum field predicates,
and explicit exterior-derivative, current, and Lorentz-force contractions along four-dimensional
Lorentzian null tetrads $(s, l, \alpha, n)$.

## Main declarations

* `Lorentzian.emInvariantSq`, `Lorentzian.emInvariantSq_wedge_flat`,
  `Lorentzian.emInvariantSq_eq_zero_of_null_orth`:
  quadratic invariant $F_{\mu\nu}F^{\mu\nu}$ and its evaluation on decomposable and null 2-forms.
* `Lorentzian.IsMagneticallyDominatedAt`, `Lorentzian.IsElectricallyDominatedAt`,
  `Lorentzian.IsNullEMFieldAt`, `Lorentzian.isNullEMFieldAt_of_smul_wedge_flat`:
  electromagnetic algebraic regime predicates ($F^2 > 0$, $F^2 < 0$, and $F^2 = 0$ with
  $F \wedge F = 0$) and nullity of simple orthogonal wedges $\psi (\alpha^\flat \wedge l^\flat)$.
* `Lorentzian.mlieBracket_mem_ker_of_isClosed`:
  Cartan involutivity $[U, V] \in \ker F$ for smooth vector fields in the kernel of a closed 2-form.
* `Lorentzian.emCurrentForm`, `Lorentzian.emCurrentVec`, `Lorentzian.emCurrentSection`,
  `Lorentzian.g_emCurrentVec_eq`, `Lorentzian.IsForceFreeEMFieldAt`,
  `Lorentzian.IsForceFreeEMField`, `Lorentzian.IsVacuumEMField`:
  Maxwell current density $j = \star d \star F$, smooth current vector field $j^\sharp$, and
  force-free / vacuum field conditions.
* `Lorentzian.mextDeriv_flatForm_apply`, `Lorentzian.mextDeriv_wedge_flat_tetrad`,
  `Lorentzian.emCurrentForm_wedge_flat_tetrad`, `Lorentzian.emCurrentForm_wedge_flat_tetrad_two`,
  `Lorentzian.f_emCurrentVec_eq_of_isClosed`, `Lorentzian.isForceFreeEMFieldAt_wedge_flat_iff`:
  Levi-Civita formula for $d(V^\flat)$, exterior derivative and Maxwell current expansions on null
  tetrads, and pointwise characterization of force-free simple null fields by diagonal expansion
  equality $g(\nabla_s l, s) = g(\nabla_\alpha l, \alpha)$.

## References

* Govind Menon, Rakshak Adhikari, *Further Results on Null and Force-free Electromagnetic
  Fields*, arXiv:2603.14046 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Lorentzian

open Bundle Filter Module Set TauCeti TauCeti.Manifold VectorField
open scoped BigOperators ContDiff Manifold Matrix Topology

noncomputable section

/-! ### 1. Electromagnetic Invariants, Regime Predicates, and Cartan Involutivity -/

section InvariantsAndKernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- Quadratic electromagnetic scalar invariant $F_{\mu\nu} F^{\mu\nu}$ of a smooth 2-form $F$ at
$x \in M$, defined as twice the induced metric bilinear pairing on $\Lambda^2 T_x M$. -/
def emInvariantSq (F : SmoothForm I M ℝ 2) (x : M) : ℝ :=
  2 * (g x).toBilinForm.exteriorPower 2
    ((bilinFormExteriorEquiv (g x).toBilinForm (bijective_toBilinForm g x) 2).symm (F.val x))
    ((bilinFormExteriorEquiv (g x).toBilinForm (bijective_toBilinForm g x) 2).symm (F.val x))

theorem emInvariantSq_def (F : SmoothForm I M ℝ 2) (x : M) :
    emInvariantSq g F x =
      2 * (g x).toBilinForm.exteriorPower 2
        ((bilinFormExteriorEquiv (g x).toBilinForm (bijective_toBilinForm g x) 2).symm (F.val x))
        ((bilinFormExteriorEquiv (g x).toBilinForm (bijective_toBilinForm g x) 2).symm (F.val x))
          :=
  by rfl

/-- Evaluation of the quadratic invariant on a decomposable flat wedge $U^\flat \wedge V^\flat$:
$F_{\mu\nu} F^{\mu\nu} = 2\bigl(g(U, U) g(V, V) - g(U, V)^2\bigr)$. -/
theorem emInvariantSq_wedge_flat
    (U V : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) (x : M) :
    emInvariantSq g (SmoothForm.wedge (flatForm g U) (flatForm g V)) x =
      2 * (g x (U x) (U x) * g x (V x) (V x) - g x (U x) (V x) ^ 2) := by
  have hw : (SmoothForm.wedge (flatForm g U) (flatForm g V)).val x =
      bilinFormExteriorEquiv (g x).toBilinForm (bijective_toBilinForm g x) 2
        (exteriorPower.ιMulti ℝ 2 ![U x, V x]) := by
    rw [wedge_flat_eq_pairedWedge, flatOneFormAt_eq_oneFormOfLinear,
      flatOneFormAt_eq_oneFormOfLinear, ← bilinFormExteriorEquiv_ιMulti_two]
  rw [emInvariantSq, hw, LinearEquiv.symm_apply_apply,
    LinearMap.BilinForm.exteriorPower_ιMulti_ιMulti]
  simp only [ContinuousLinearMap.toBilinForm_apply, Matrix.det_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, g.apply_comm x (V x) (U x)]
  ring

/-- For any simple 2-form $F = \psi (\alpha^\flat \wedge l^\flat)$ with $g(l, l) = 0$ and
$g(\alpha, l) = 0$ at $x$, the quadratic invariant $F_{\mu\nu} F^{\mu\nu}$ vanishes at $x$. -/
theorem emInvariantSq_eq_zero_of_null_orth
    (α l : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) (F : SmoothForm I M ℝ 2) (ψ : M → ℝ)
    (hF : ∀ x, F.val x = ψ x • (SmoothForm.wedge (flatForm g α) (flatForm g l)).val x)
    {x : M} (hll : g x (l x) (l x) = 0) (hαl : g x (α x) (l x) = 0) :
    emInvariantSq g F x = 0 := by
  have hw : F.val x = bilinFormExteriorEquiv (g x).toBilinForm (bijective_toBilinForm g x) 2
      (ψ x • exteriorPower.ιMulti ℝ 2 ![α x, l x]) := by
    rw [map_smul, bilinFormExteriorEquiv_ιMulti_two, ← flatOneFormAt_eq_oneFormOfLinear,
      ← flatOneFormAt_eq_oneFormOfLinear, ← wedge_flat_eq_pairedWedge]
    exact hF x
  rw [emInvariantSq, hw, LinearEquiv.symm_apply_apply]
  simp only [smul_eq_mul, map_smul, LinearMap.smul_apply,
    LinearMap.BilinForm.exteriorPower_ιMulti_ιMulti, ContinuousLinearMap.toBilinForm_apply,
    Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    g.apply_comm x (l x) (α x), hll, hαl]
  ring

/-- A smooth 2-form $F$ is magnetically dominated at $x \in M$ if $F_{\mu\nu}F^{\mu\nu}(x) > 0$. -/
def IsMagneticallyDominatedAt (F : SmoothForm I M ℝ 2) (x : M) : Prop :=
  0 < emInvariantSq g F x

@[simp, grind =]
theorem isMagneticallyDominatedAt_iff (F : SmoothForm I M ℝ 2) (x : M) :
    IsMagneticallyDominatedAt g F x ↔ 0 < emInvariantSq g F x := by
  rfl

/-- A smooth 2-form $F$ is electrically dominated at $x \in M$ if $F_{\mu\nu}F^{\mu\nu}(x) < 0$. -/
def IsElectricallyDominatedAt (F : SmoothForm I M ℝ 2) (x : M) : Prop :=
  emInvariantSq g F x < 0

@[simp, grind =]
theorem isElectricallyDominatedAt_iff (F : SmoothForm I M ℝ 2) (x : M) :
    IsElectricallyDominatedAt g F x ↔ emInvariantSq g F x < 0 := by
  rfl

/-- A smooth 2-form $F$ is algebraically null at $x \in M$ if both $F_{\mu\nu}F^{\mu\nu}(x) = 0$
and $(F \wedge F)_x = 0$. -/
def IsNullEMFieldAt (F : SmoothForm I M ℝ 2) (x : M) : Prop :=
  emInvariantSq g F x = 0 ∧ (F.wedge F).val x = 0

@[simp, grind =]
theorem isNullEMFieldAt_iff (F : SmoothForm I M ℝ 2) (x : M) :
    IsNullEMFieldAt g F x ↔ emInvariantSq g F x = 0 ∧ (F.wedge F).val x = 0 := by
  rfl

omit [FiniteDimensional ℝ E] g in
private theorem sum_perm_four_pair {i j : Fin 4} (hij : i ≠ j)
    (F : Equiv.Perm (Fin 4) → ℝ) (hF : ∀ σ, F (σ * Equiv.swap i j) = F σ) :
    (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) * F σ) = 0 := by
  have hneg : (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) * F σ) =
      -(∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) * F σ) := by
    conv_lhs => rw [← Fintype.sum_bijective _ (Equiv.mulRight (Equiv.swap i j)).bijective
      _ _ fun σ ↦ by
      rw [Equiv.coe_mulRight, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij, Units.val_mul,
        Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_neg, Int.cast_one,
        mul_neg_one, neg_mul, hF σ]]
    rw [Finset.sum_neg_distrib]
  linarith

omit [FiniteDimensional ℝ E] g in
private theorem sum_perm_four_alt_wedge_self (a b : Fin 4 → ℝ) :
    (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
      ((a (σ 0) * b (σ 1) - b (σ 0) * a (σ 1)) *
        (a (σ 2) * b (σ 3) - b (σ 2) * a (σ 3)))) = 0 := by
  have h02 := sum_perm_four_pair (by decide : (0 : Fin 4) ≠ 2)
    (fun σ ↦ a (σ 0) * a (σ 2) * (b (σ 1) * b (σ 3)))
    fun σ ↦ by change a (σ 2) * a (σ 0) * (b (σ 1) * b (σ 3)) = _; ring
  have h03 := sum_perm_four_pair (by decide : (0 : Fin 4) ≠ 3)
    (fun σ ↦ a (σ 0) * a (σ 3) * (b (σ 1) * b (σ 2)))
    fun σ ↦ by change a (σ 3) * a (σ 0) * (b (σ 1) * b (σ 2)) = _; ring
  have h12 := sum_perm_four_pair (by decide : (1 : Fin 4) ≠ 2)
    (fun σ ↦ a (σ 1) * a (σ 2) * (b (σ 0) * b (σ 3)))
    fun σ ↦ by change a (σ 2) * a (σ 1) * (b (σ 0) * b (σ 3)) = _; ring
  have h13 := sum_perm_four_pair (by decide : (1 : Fin 4) ≠ 3)
    (fun σ ↦ a (σ 1) * a (σ 3) * (b (σ 0) * b (σ 2)))
    fun σ ↦ by change a (σ 3) * a (σ 1) * (b (σ 0) * b (σ 2)) = _; ring
  have hexp : ∀ σ : Equiv.Perm (Fin 4),
      (Equiv.Perm.sign σ : ℝ) * ((a (σ 0) * b (σ 1) - b (σ 0) * a (σ 1)) *
        (a (σ 2) * b (σ 3) - b (σ 2) * a (σ 3))) =
      (Equiv.Perm.sign σ : ℝ) * (a (σ 0) * a (σ 2) * (b (σ 1) * b (σ 3))) -
      (Equiv.Perm.sign σ : ℝ) * (a (σ 0) * a (σ 3) * (b (σ 1) * b (σ 2))) -
      (Equiv.Perm.sign σ : ℝ) * (a (σ 1) * a (σ 2) * (b (σ 0) * b (σ 3))) +
      (Equiv.Perm.sign σ : ℝ) * (a (σ 1) * a (σ 3) * (b (σ 0) * b (σ 2))) := fun σ ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, h02, h03, h12, h13]
  norm_num

/-- Any simple 2-form $F = \psi (\alpha^\flat \wedge l^\flat)$ with $g(l, l) = 0$ and
$g(\alpha, l) = 0$ at $x$ satisfies both $F_{\mu\nu}F^{\mu\nu}(x) = 0$ and $(F \wedge F)_x = 0$. -/
theorem isNullEMFieldAt_of_smul_wedge_flat
    (α l : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) (F : SmoothForm I M ℝ 2) (ψ : M → ℝ)
    (hF : ∀ x, F.val x = ψ x • (SmoothForm.wedge (flatForm g α) (flatForm g l)).val x)
    {x : M} (hll : g x (l x) (l x) = 0) (hαl : g x (α x) (l x) = 0) :
    IsNullEMFieldAt g F x := by
  refine ⟨emInvariantSq_eq_zero_of_null_orth g α l F ψ hF hll hαl, ?_⟩
  ext w
  rw [SmoothForm.wedge_apply]
  simp only [FunLike.coe_zero, Pi.zero_apply, Units.smul_def, zsmul_eq_mul,
    smul_eq_mul, mul_eq_zero]
  right
  have hterm : ∀ σ : Equiv.Perm (Fin 4),
      (Equiv.Perm.sign σ : ℝ) *
        (F.val x (fun i ↦ w (σ (Fin.castAdd 2 i))) *
          F.val x (fun j ↦ w (σ (Fin.natAdd 2 j)))) =
      (ψ x) ^ 2 * ((Equiv.Perm.sign σ : ℝ) *
        ((g x (α x) (w (σ 0)) * g x (l x) (w (σ 1)) -
            g x (l x) (w (σ 0)) * g x (α x) (w (σ 1))) *
          (g x (α x) (w (σ 2)) * g x (l x) (w (σ 3)) -
            g x (l x) (w (σ 2)) * g x (α x) (w (σ 3))))) := by
    intro σ
    rw [show (fun i : Fin 2 ↦ w (σ (Fin.castAdd 2 i))) = ![w (σ 0), w (σ 1)] from
        funext fun i ↦ by fin_cases i <;> rfl,
      show (fun j : Fin 2 ↦ w (σ (Fin.natAdd 2 j))) = ![w (σ 2), w (σ 3)] from
        funext fun j ↦ by fin_cases j <;> rfl, hF x]
    simp only [smul_apply, SmoothForm.wedge_apply_one_one,
      flatForm_apply, Matrix.cons_val_zero, smul_eq_mul]
    ring
  simp_rw [hterm, ← Finset.mul_sum,
    sum_perm_four_alt_wedge_self (fun i ↦ g x (α x) (w i)) (fun i ↦ g x (l x) (w i)), mul_zero]

omit [FiniteDimensional ℝ E] g in
private theorem continuousAlternatingMap_swap_eq_zero {W : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] (η : W [⋀^Fin 2]→L[ℝ] ℝ) {u v : W} (h : η ![v, u] = 0) :
    η ![u, v] = 0 := by
  have hswap := η.map_swap ![u, v] Fin.zero_ne_one
  have hs : (![u, v] ∘ Equiv.swap (0 : Fin 2) 1 : Fin 2 → W) = ![v, u] := by
    ext i; fin_cases i <;> rfl
  change η (![u, v] ∘ Equiv.swap (0 : Fin 2) 1) = -η ![u, v] at hswap
  rw [hs, h] at hswap
  linarith

omit [FiniteDimensional ℝ E] g in
/-- Cartan involutivity of $\ker F$: for any closed smooth 2-form $F$, smooth vector fields $U, V$
lying pointwise in $\ker F$ have Lie bracket $[U, V]$ pointwise in $\ker F$. -/
theorem mlieBracket_mem_ker_of_isClosed (F : SmoothForm I M ℝ 2) (hclosed : F.IsClosed)
    (U V : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯)
    (hU : ∀ y w, F.val y ![U y, w] = 0) (hV : ∀ y w, F.val y ![V y, w] = 0)
    (x : M) (w : TangentSpace I x) :
    F.val x ![VectorField.mlieBracket I U V x, w] = 0 := by
  let W : (y : M) → TangentSpace I y := FiberBundle.extend E w
  have hd : mextDeriv F.val x ![U x, V x, W x] = 0 := by
    rw [(SmoothForm.isClosed_def F).mp hclosed]; simp
  have hform := SmoothForm.mextDeriv_apply_two (φ := F) (U := U) (V := V) (W := W)
    (U.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
    (V.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
    (FiberBundle.mdifferentiableAt_extend I E w)
  have h1 : (fun y ↦ F.val y ![V y, W y]) = fun _ ↦ (0 : ℝ) := funext fun y ↦ hV y (W y)
  have h2 : (fun y ↦ F.val y ![U y, W y]) = fun _ ↦ (0 : ℝ) := funext fun y ↦ hU y (W y)
  have h3 : (fun y ↦ F.val y ![U y, V y]) = fun _ ↦ (0 : ℝ) := funext fun y ↦ hU y (V y)
  have h4 :=
    continuousAlternatingMap_swap_eq_zero (F.val x) (hV x (VectorField.mlieBracket I U W x))
  have h5 :=
    continuousAlternatingMap_swap_eq_zero (F.val x) (hU x (VectorField.mlieBracket I V W x))
  rw [hd, h1, h2, h3, h4, h5] at hform
  dsimp only [W] at hform
  rw [FiberBundle.extend_apply_self E w] at hform
  simp only [mvfderiv_const, zero_apply, sub_self, add_zero, sub_zero] at hform
  linarith

end InvariantsAndKernel

/-! ### 2. Maxwell Current Density, Force-Free Electrodynamics, and Vacuum Fields -/

section MaxwellAndForceFree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- Maxwell current density 1-form $j = \star d \star F$ of a smooth 2-form $F$ on an oriented
four-dimensional manifold $(M, g, o)$. -/
def emCurrentForm (o : Orientation I M (Fin 4)) (h4 : Module.finrank ℝ E = 4)
    (F : SmoothForm I M ℝ 2) : SmoothForm I M ℝ 1 :=
  hodgeStarForm g o h4 (show 3 + 1 = 4 by rfl)
    (mextDerivₗ I 2 (hodgeStarForm g o h4 (show 2 + 2 = 4 by rfl) F))

theorem emCurrentForm_def (o : Orientation I M (Fin 4)) (h4 : Module.finrank ℝ E = 4)
    (F : SmoothForm I M ℝ 2) :
    emCurrentForm g o h4 F = hodgeStarForm g o h4 (show 3 + 1 = 4 by rfl)
      (mextDerivₗ I 2 (hodgeStarForm g o h4 (show 2 + 2 = 4 by rfl) F)) := by
  rfl

/-- Pointwise Maxwell current density vector $j^\sharp_x \in T_x M$ characterized by
$g_x(j^\sharp_x, v) = j_x(v)$. -/
def emCurrentVec (o : Orientation I M (Fin 4)) (h4 : Module.finrank ℝ E = 4)
    (F : SmoothForm I M ℝ 2) (x : M) : TangentSpace I x :=
  g.sharp x ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)).symm
    ((emCurrentForm g o h4 F).val x))

theorem emCurrentVec_def (o : Orientation I M (Fin 4)) (h4 : Module.finrank ℝ E = 4)
    (F : SmoothForm I M ℝ 2) (x : M) :
    emCurrentVec g o h4 F x =
      g.sharp x ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)).symm
        ((emCurrentForm g o h4 F).val x)) := by
  rfl

/-- Smoothness of the Maxwell current vector field $x \mapsto j^\sharp_x$ as a section of $TM$. -/
theorem contMDiff_emCurrentVec (o : Orientation I M (Fin 4)) (h4 : Module.finrank ℝ E = 4)
    (F : SmoothForm I M ℝ 2) :
    ContMDiff I I.tangent ∞ (fun x ↦ TotalSpace.mk' E x (emCurrentVec g o h4 F x)) := by
  refine g.contMDiff_sharp le_rfl ?_
  rw [← isSmoothForm_ofSubsingleton_iff]
  convert (emCurrentForm g o h4 F).isSmoothForm using 1
  funext x; ext v; simp

/-- Bundled smooth Maxwell current vector field $j^\sharp \in \Gamma^\infty(TM)$. -/
def emCurrentSection (o : Orientation I M (Fin 4)) (h4 : Module.finrank ℝ E = 4)
    (F : SmoothForm I M ℝ 2) : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯ :=
  ⟨emCurrentVec g o h4 F, contMDiff_emCurrentVec g o h4 F⟩

@[simp, grind =]
theorem emCurrentSection_apply (o : Orientation I M (Fin 4)) (h4 : Module.finrank ℝ E = 4)
    (F : SmoothForm I M ℝ 2) (x : M) :
    emCurrentSection g o h4 F x = emCurrentVec g o h4 F x := by
  rfl

@[simp, grind =]
theorem g_emCurrentVec_eq (o : Orientation I M (Fin 4)) (h4 : Module.finrank ℝ E = 4)
    (F : SmoothForm I M ℝ 2) (x : M) (v : TangentSpace I x) :
    g x (emCurrentVec g o h4 F x) v = (emCurrentForm g o h4 F).val x ![v] := by
  rw [emCurrentVec, g.apply_sharp_apply]
  simp [Matrix.vec_single_eq_const]

/-- Pointwise force-free condition $F_x(j^\sharp_x, \cdot) = 0$ at $x \in M$. -/
def IsForceFreeEMFieldAt (o : Orientation I M (Fin 4)) (h4 : Module.finrank ℝ E = 4)
    (F : SmoothForm I M ℝ 2) (x : M) : Prop :=
  ∀ v : TangentSpace I x, F.val x ![emCurrentVec g o h4 F x, v] = 0

@[simp, grind =]
theorem isForceFreeEMFieldAt_iff (o : Orientation I M (Fin 4)) (h4 : Module.finrank ℝ E = 4)
    (F : SmoothForm I M ℝ 2) (x : M) :
    IsForceFreeEMFieldAt g o h4 F x ↔
      ∀ v : TangentSpace I x, F.val x ![emCurrentVec g o h4 F x, v] = 0 := by
  rfl

/-- Global force-free condition $F(j^\sharp, \cdot) = 0$ everywhere on $M$. -/
def IsForceFreeEMField (o : Orientation I M (Fin 4)) (h4 : Module.finrank ℝ E = 4)
    (F : SmoothForm I M ℝ 2) : Prop :=
  ∀ x : M, IsForceFreeEMFieldAt g o h4 F x

@[simp, grind =]
theorem isForceFreeEMField_iff (o : Orientation I M (Fin 4)) (h4 : Module.finrank ℝ E = 4)
    (F : SmoothForm I M ℝ 2) :
    IsForceFreeEMField g o h4 F ↔ ∀ x : M, IsForceFreeEMFieldAt g o h4 F x := by
  rfl

/-- Vacuum Maxwell condition $dF = 0$ and $j = \star d \star F = 0$ on $(M, g, o)$. -/
def IsVacuumEMField (o : Orientation I M (Fin 4)) (h4 : Module.finrank ℝ E = 4)
    (F : SmoothForm I M ℝ 2) : Prop :=
  F.IsClosed ∧ emCurrentForm g o h4 F = 0

@[simp, grind =]
theorem isVacuumEMField_iff (o : Orientation I M (Fin 4)) (h4 : Module.finrank ℝ E = 4)
    (F : SmoothForm I M ℝ 2) :
    IsVacuumEMField g o h4 F ↔ F.IsClosed ∧ emCurrentForm g o h4 F = 0 := by
  rfl

end MaxwellAndForceFree

/-! ### 3. Exterior Derivative and Maxwell Current on Four-Dimensional Null Tetrads -/

section NullTetradMaxwell

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- Exterior derivative of a smooth flat 1-form $V^\flat$ evaluated on smooth vector fields $(X, Y)$
in terms of the Levi-Civita connection: $d(V^\flat)(X, Y) = g(\nabla_X V, Y) - g(\nabla_Y V, X)$. -/
theorem mextDeriv_flatForm_apply
    (V X Y : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) (x : M) :
    mextDeriv (flatForm g V).val x ![X x, Y x] =
      g x (g.leviCivitaConnection V x (X x)) (Y x) -
        g x (g.leviCivitaConnection V x (Y x)) (X x) := by
  have h1 := SmoothForm.mextDeriv_apply_one (φ := flatForm g V) (V := X) (W := Y)
    (x := x) ((X.contMDiff.mdifferentiable (by simp)).mdifferentiableAt)
    ((Y.contMDiff.mdifferentiable (by simp)).mdifferentiableAt)
  have hXY : (fun y ↦ (flatForm g V).val y ![Y y]) = fun y ↦ g y (V y) (Y y) := by
    funext y; simp
  have hYX : (fun y ↦ (flatForm g V).val y ![X y]) = fun y ↦ g y (V y) (X y) := by
    funext y; simp
  rw [hXY, hYX, flatForm_apply] at h1
  rw [h1, mvfderiv_g_eq g V Y x (X x), mvfderiv_g_eq g V X x (Y x),
    ← leviCivita_torsionFree g X Y x]
  simp only [Matrix.cons_val_zero, map_sub]
  ring

private theorem mextDeriv_smul_wedge_flat_three
    (u v l n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (huu : ∀ x, g x (u x) (u x) = 1) (hul : ∀ x, g x (u x) (l x) = 0)
    (hun : ∀ x, g x (u x) (n x) = 0) (huv : ∀ x, g x (u x) (v x) = 0)
    (hvl : ∀ x, g x (v x) (l x) = 0)
    (hll : ∀ x, g x (l x) (l x) = 0) (hnl : ∀ x, g x (n x) (l x) = -1)
    (hgeod : ∀ x, g.leviCivitaConnection l x (l x) = 0)
    (F : SmoothForm I M ℝ 2)
    (hF : ∀ x, F.val x = φ x • (SmoothForm.wedge (flatForm g u) (flatForm g l)).val x)
    (x : M) :
    mextDeriv F.val x ![v x, l x, n x] =
      φ x * (g x (g.leviCivitaConnection u x (l x)) (v x) +
        g x (g.leviCivitaConnection l x (v x)) (u x)) ∧
    mextDeriv F.val x ![l x, u x, n x] =
      -mvfderiv I φ x (l x) - φ x * g x (g.leviCivitaConnection l x (u x)) (u x) ∧
    mextDeriv F.val x ![v x, l x, u x] = 0 := by
  let η : SmoothForm I M ℝ 2 := SmoothForm.wedge (flatForm g u) (flatForm g l)
  have hF_eq : F.val = fun y ↦ φ y • η.val y := funext hF
  have hη_eval : ∀ (y : M) (a b : TangentSpace I y),
      η.val y ![a, b] = g y (u y) a * g y (l y) b - g y (l y) a * g y (u y) b := by
    intro y a b
    simp only [η, SmoothForm.wedge_apply_one_one, flatForm_apply, Matrix.cons_val_zero]
    ring
  have hln : g x (l x) (n x) = -1 := (g.apply_comm x (l x) (n x)).trans (hnl x)
  have hlu : g x (l x) (u x) = 0 := (g.apply_comm x (l x) (u x)).trans (hul x)
  have hlv : g x (l x) (v x) = 0 := (g.apply_comm x (l x) (v x)).trans (hvl x)
  have hη_vln : η.val x ![v x, l x] = 0 ∧ η.val x ![v x, n x] = 0 ∧
      η.val x ![l x, n x] = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [hη_eval, huv x, hlv, hll x, hul x, hln, hun x] <;> norm_num
  have hη_lun : η.val x ![l x, u x] = 0 ∧ η.val x ![l x, n x] = 0 ∧
      η.val x ![u x, n x] = -1 := by
    refine ⟨?_, hη_vln.2.2, ?_⟩
    · simp only [hη_eval, hul x, hlu, hll x, huu x]; norm_num
    · simp only [hη_eval, huu x, hln, hun x, hlu]; norm_num
  have hη_vlu : η.val x ![v x, l x] = 0 ∧ η.val x ![v x, u x] = 0 ∧
      η.val x ![l x, u x] = 0 :=
    ⟨hη_vln.1, by simp only [hη_eval, huv x, hlv, hlu]; norm_num, hη_lun.1⟩
  have hdη : ∀ a b c : Cₛ^∞⟮I; E, fun y : M ↦ TangentSpace I y⟯,
      mextDeriv η.val x ![a x, b x, c x] =
        (mextDeriv (flatForm g u).val x ![a x, b x] * g x (l x) (c x) -
          mextDeriv (flatForm g u).val x ![a x, c x] * g x (l x) (b x) +
          mextDeriv (flatForm g u).val x ![b x, c x] * g x (l x) (a x)) -
        (g x (u x) (a x) * mextDeriv (flatForm g l).val x ![b x, c x] -
          g x (u x) (b x) * mextDeriv (flatForm g l).val x ![a x, c x] +
          g x (u x) (c x) * mextDeriv (flatForm g l).val x ![a x, b x]) := by
    intro a b c
    have hw := SmoothForm.mextDeriv_wedge_apply (flatForm g u) (flatForm g l) x ![a x, b x, c x]
    have hcast : (![a x, b x, c x] ∘ Fin.cast (show 1 + 1 + 1 = 1 + 1 + 1 by rfl) :
        Fin 3 → TangentSpace I x) = ![a x, b x, c x] := funext fun i ↦ by fin_cases i <;> rfl
    change mextDeriv (SmoothForm.wedge (flatForm g u) (flatForm g l)).val x ![a x, b x, c x] = _
    rw [SmoothForm.coe_wedge, hw, hcast]
    simp only [pow_one, neg_smul, one_smul]
    let duForm : SmoothForm I M ℝ 2 := ⟨mextDeriv (flatForm g u).val,
      mextDeriv_mem_smoothBundleForms (flatForm g u).isSmoothForm.mem_smoothBundleForms⟩
    let dlForm : SmoothForm I M ℝ 2 := ⟨mextDeriv (flatForm g l).val,
      mextDeriv_mem_smoothBundleForms (flatForm g l).isSmoothForm.mem_smoothBundleForms⟩
    change (RoughForm.wedge duForm.val (flatForm g l).val) x ![a x, b x, c x] -
        (RoughForm.wedge (flatForm g u).val dlForm.val) x ![a x, b x, c x] = _
    rw [← SmoothForm.coe_wedge duForm (flatForm g l), ← SmoothForm.coe_wedge (flatForm g u) dlForm,
      wedge_two_one_apply duForm (flatForm g l) x (a x) (b x) (c x),
      wedge_one_two_apply (flatForm g u) dlForm x (a x) (b x) (c x)]
    simp only [duForm, dlForm, flatForm_apply, Matrix.cons_val_zero]
  have hdF_apply : ∀ a b c : TangentSpace I x,
      mextDeriv F.val x ![a, b, c] =
        (mvfderiv I φ x a * η.val x ![b, c] - mvfderiv I φ x b * η.val x ![a, c] +
          mvfderiv I φ x c * η.val x ![a, b]) +
        φ x * mextDeriv η.val x ![a, b, c] := by
    intro a b c
    rw [hF_eq, mextDeriv_fun_smul ((hφ.mdifferentiable (by simp)).mdifferentiableAt)
      (η.mdifferentiableAt x) ![a, b, c]]
    have hcast : (![a, b, c] ∘ Fin.cast (show 0 + 1 + 2 = 2 + 1 by rfl) :
        Fin 3 → TangentSpace I x) = ![a, b, c] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hcast]
    let dφForm : SmoothForm I M ℝ 1 := ⟨mextDeriv (RoughForm.ofFunction I φ),
      mextDeriv_mem_smoothBundleForms (isSmoothForm_ofFunction_iff.mpr hφ).mem_smoothBundleForms⟩
    change (RoughForm.wedge dφForm.val η.val) x ![a, b, c] +
        φ x • mextDeriv η.val x ![a, b, c] = _
    rw [← SmoothForm.coe_wedge dφForm η, wedge_one_two_apply dφForm η x a b c]
    simp only [dφForm, mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
      Matrix.cons_val_zero, smul_eq_mul]
  have hdu_lv : mextDeriv (flatForm g u).val x ![v x, l x] =
      -(g x (g.leviCivitaConnection u x (l x)) (v x) +
        g x (g.leviCivitaConnection l x (v x)) (u x)) := by
    rw [mextDeriv_flatForm_apply g u v l x]
    have h1 := g_leviCivita_add_symm_eq_zero_of_ortho g u l hul x (v x)
    rw [g.apply_comm x (u x) (g.leviCivitaConnection l x (v x))] at h1
    linarith
  have hdu_lu : mextDeriv (flatForm g u).val x ![l x, u x] =
      g x (g.leviCivitaConnection l x (u x)) (u x) := by
    rw [mextDeriv_flatForm_apply g u l u x,
      g_leviCivita_self_eq_zero_of_const g u huu x (l x), zero_sub]
    have h1 := g_leviCivita_add_symm_eq_zero_of_ortho g u l hul x (u x)
    rw [g.apply_comm x (u x) (g.leviCivitaConnection l x (u x))] at h1
    linarith
  have hdl_ln : mextDeriv (flatForm g l).val x ![l x, n x] = 0 := by
    rw [mextDeriv_flatForm_apply g l l n x, hgeod x, (g x).map_zero, zero_apply,
      g_leviCivita_self_eq_zero_of_const g l hll x (n x), sub_zero]
  have hdl_vl : mextDeriv (flatForm g l).val x ![v x, l x] = 0 := by
    rw [mextDeriv_flatForm_apply g l v l x, hgeod x, (g x).map_zero, zero_apply,
      g_leviCivita_self_eq_zero_of_const g l hll x (v x), sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [hdF_apply, hη_vln.1, hη_vln.2.1, hη_vln.2.2, hdη v l n]
    simp only [hll x, hln, huv x, hul x, hlv, hdu_lv, hdl_vl]
    ring
  · rw [hdF_apply, hη_lun.1, hη_lun.2.1, hη_lun.2.2, hdη l u n]
    simp only [hll x, hln, huu x, hun x, hul x, hlu, hdu_lu, hdl_ln]
    ring
  · rw [hdF_apply, hη_vlu.1, hη_vlu.2.1, hη_vlu.2.2, hdη v l u]
    simp only [hll x, huu x, huv x, hul x, hlv, hlu, hdl_vl]
    ring

/-- Exterior derivative $dF$ of $F = \psi (\alpha^\flat \wedge l^\flat)$ evaluated on the triples
$(s, l, n)$, $(l, \alpha, n)$, and $(s, l, \alpha)$ of a smooth null tetrad $(s, l, \alpha, n)$
with affinely parameterized null geodesic vector field $l$. -/
theorem mextDeriv_wedge_flat_tetrad
    {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (htet : IsNullTetrad g s l α n) (hgeod : IsNullGeodesicField g l)
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (F : SmoothForm I M ℝ 2)
    (hF : ∀ x, F.val x = ψ x • (SmoothForm.wedge (flatForm g α) (flatForm g l)).val x)
    (x : M) :
    mextDeriv F.val x ![s x, l x, n x] =
      ψ x * (g x (g.leviCivitaConnection α x (l x)) (s x) +
        g x (g.leviCivitaConnection l x (s x)) (α x)) ∧
    mextDeriv F.val x ![l x, α x, n x] =
      -mvfderiv I ψ x (l x) - ψ x * g x (g.leviCivitaConnection l x (α x)) (α x) ∧
    mextDeriv F.val x ![s x, l x, α x] = 0 :=
  mextDeriv_smul_wedge_flat_three g α s l n ψ hψ
    (fun y ↦ ((isNullTetrad_iff g s l α n).mp htet y).2.1)
    (fun y ↦ (g.apply_comm y (α y) (l y)).trans
      ((isNullTetrad_iff g s l α n).mp htet y).2.2.2.2.2.2.2.2.1)
    (fun y ↦ ((isNullTetrad_iff g s l α n).mp htet y).2.2.2.2.2.2.2.2.2)
    (fun y ↦ (g.apply_comm y (α y) (s y)).trans
      ((isNullTetrad_iff g s l α n).mp htet y).2.2.2.2.2.2.1)
    (fun y ↦ ((isNullTetrad_iff g s l α n).mp htet y).2.2.2.2.2.1)
    (fun y ↦ ((isNullTetrad_iff g s l α n).mp htet y).2.2.2.1)
    (fun y ↦ ((isNullTetrad_iff g s l α n).mp htet y).2.2.1)
    (fun y ↦ ((isNullGeodesicField_iff g l).mp hgeod y).2.2) F hF x

/-- Maxwell current 1-form $j = \star d \star F$ evaluated on $(l, \alpha, s)$ for a simple null
2-form $F = \psi (\alpha^\flat \wedge l^\flat)$ along a four-dimensional null tetrad
$(s, l, \alpha, n)$ with null geodesic vector field $l$:
- $j(l) = 0$,
- $j(\alpha) = l(\psi) + \psi\, g(\nabla_s l, s)$,
- $j(s) = -\psi \bigl(g(\nabla_l s, \alpha) + g(\nabla_\alpha l, s)\bigr)$. -/
theorem emCurrentForm_wedge_flat_tetrad (o : Orientation I M (Fin 4))
    (h4 : Module.finrank ℝ E = 4)
    {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (htet : IsNullTetrad g s l α n) (hgeod : IsNullGeodesicField g l)
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (F : SmoothForm I M ℝ 2)
    (hF : ∀ x, F.val x = ψ x • (SmoothForm.wedge (flatForm g α) (flatForm g l)).val x)
    (x : M) :
    (emCurrentForm g o h4 F).val x ![l x] = 0 ∧
    (emCurrentForm g o h4 F).val x ![α x] =
      mvfderiv I ψ x (l x) + ψ x * g x (g.leviCivitaConnection l x (s x)) (s x) ∧
    (emCurrentForm g o h4 F).val x ![s x] =
      -ψ x * (g x (g.leviCivitaConnection s x (l x)) (α x) +
        g x (g.leviCivitaConnection l x (α x)) (s x)) := by
  have htet' := (isNullTetrad_iff g s l α n).mp htet
  have hgeod' := (isNullGeodesicField_iff g l).mp hgeod
  let ε : M → ℝ := fun y ↦ (metricVolumeForm g o h4).val y ![s y, l y, α y, n y]
  have hε_sq : ∀ y, (ε y) ^ 2 = 1 := fun y ↦ by
    obtain ⟨hss, hαα, hnl, hll, hnn, hsl, hsα, hsn, hlα, hαn⟩ := htet' y
    exact metricVolumeForm_tetrad_sq g o h4 (s y) (l y) (α y) (n y)
      hss hαα hnl hll hnn hsl hsα hsn hlα hαn
  have hε_cont : Continuous ε := continuous_iff_continuousAt.mpr fun x₀ ↦
    ((metricVolumeForm g o h4).isSmoothForm.of_le (by simp)).tendsto_apply
      continuous_id.continuousAt fun j ↦ by
      fin_cases j <;> [exact s.contMDiff.continuous.continuousAt;
        exact l.contMDiff.continuous.continuousAt;
        exact α.contMDiff.continuous.continuousAt;
        exact n.contMDiff.continuous.continuousAt]
  have hε_ev : ∀ y, ε =ᶠ[𝓝 y] fun _ ↦ ε y := fun y ↦ by
    filter_upwards [hε_cont.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (ε y) zero_lt_one)] with z hz
    rcases sq_eq_one_iff.mp (hε_sq z) with h | h <;>
      rcases sq_eq_one_iff.mp (hε_sq y) with hy | hy <;>
      simp only [mem_preimage, Metric.mem_ball, Real.dist_eq, h, hy] at hz ⊢ <;>
      exact absurd hz (by norm_num)
  have hε_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ ε := fun y ↦
    contMDiffAt_const.congr_of_eventuallyEq (hε_ev y)
  let starF : SmoothForm I M ℝ 2 := hodgeStarForm g o h4 (show 2 + 2 = 4 by rfl) F
  have hstarF : ∀ y,
      starF.val y = (ψ y * ε y) • (SmoothForm.wedge (flatForm g s) (flatForm g l)).val y := by
    intro y
    have hstar_al := congrFun (hodgeStarForm_two_tetrad_wedge g o h4 s l α n htet') y
    rw [hodgeStarForm_apply] at hstar_al
    dsimp only [starF]
    rw [hodgeStarForm_apply, hF y, map_smul, hstar_al, smul_smul, mul_comm (ψ y) (ε y)]
  obtain ⟨hss, hαα, hnl, hll, hnn, hsl, hsα, hsn, hlα, hαn⟩ := htet' x
  have h3 := mextDeriv_smul_wedge_flat_three g s α l n (fun y ↦ ψ y * ε y) (hψ.mul hε_smooth)
    (fun y ↦ (htet' y).1) (fun y ↦ (htet' y).2.2.2.2.2.1) (fun y ↦ (htet' y).2.2.2.2.2.2.2.1)
    (fun y ↦ (htet' y).2.2.2.2.2.2.1)
    (fun y ↦ (g.apply_comm y (α y) (l y)).trans (htet' y).2.2.2.2.2.2.2.2.1)
    (fun y ↦ (htet' y).2.2.2.1) (fun y ↦ (htet' y).2.2.1)
    (fun y ↦ (hgeod' y).2.2) starF hstarF x
  have hswap01 : ∀ (η3 : RoughForm I M ℝ 3) (a b c : TangentSpace I x),
      η3 x ![b, a, c] = -η3 x ![a, b, c] := fun η3 a b c ↦ by
    simpa [Matrix.cons_swap] using (η3 x).map_swap ![a, b, c] (show (0 : Fin 3) ≠ 1 by decide)
  have hd_lan : mextDeriv starF.val x ![l x, α x, n x] =
      -(ψ x * ε x) * (g x (g.leviCivitaConnection s x (l x)) (α x) +
        g x (g.leviCivitaConnection l x (α x)) (s x)) := by
    have hs := hswap01 (mextDeriv starF.val) (l x) (α x) (n x)
    rw [h3.1] at hs
    linarith
  have hd_sln : mextDeriv starF.val x ![s x, l x, n x] =
      ε x * (mvfderiv I ψ x (l x) + ψ x * g x (g.leviCivitaConnection l x (s x)) (s x)) := by
    have hs := hswap01 (mextDeriv starF.val) (s x) (l x) (n x)
    rw [h3.2.1] at hs
    have hderiv_mul : mvfderiv I (fun y ↦ ψ y * ε y) x (l x) = ε x * mvfderiv I ψ x (l x) := by
      have heq_ev : (fun y ↦ ψ y * ε y) =ᶠ[𝓝 x] fun y ↦ ε x • ψ y := by
        filter_upwards [hε_ev x] with y hy; simp [hy, mul_comm]
      rw [heq_ev.mvfderiv_eq, mvfderiv_fun_const_smul (ε x)]
      rfl
    rw [hderiv_mul] at hs
    linarith
  have hd_sla : mextDeriv starF.val x ![s x, l x, α x] = 0 := by
    have hs := (mextDeriv starF.val x).map_swap ![s x, l x, α x] (show (0 : Fin 3) ≠ 2 by decide)
    rw [show (![s x, l x, α x] ∘ Equiv.swap (0 : Fin 3) 2 : Fin 3 → TangentSpace I x) =
        ![α x, l x, s x] from funext fun i ↦ by fin_cases i <;> rfl] at hs
    change mextDeriv starF.val x ![α x, l x, s x] = -mextDeriv starF.val x ![s x, l x, α x] at hs
    linarith [h3.2.2, hs]
  have hhod := hodgeStarForm_three_tetrad g o h4 (s x) (l x) (α x) (n x)
    hss hαα hnl hll hnn hsl hsα hsn hlα hαn (mextDerivₗ I 2 starF)
  dsimp only at hhod
  rw [emCurrentForm_def]
  change (hodgeStarForm g o h4 (show 3 + 1 = 4 by rfl) (mextDerivₗ I 2 starF)).val x ![l x] = 0 ∧
    (hodgeStarForm g o h4 (show 3 + 1 = 4 by rfl) (mextDerivₗ I 2 starF)).val x ![α x] = _ ∧
    (hodgeStarForm g o h4 (show 3 + 1 = 4 by rfl) (mextDerivₗ I 2 starF)).val x ![s x] = _
  rw [hhod.2.1, hhod.2.2.1, hhod.1, mextDerivₗ_apply, hd_sla, hd_sln, hd_lan]
  have hsq : ε x * ε x = 1 := by simpa [sq] using hε_sq x
  refine ⟨mul_zero _, ?_, ?_⟩
  · linear_combination
      (mvfderiv I ψ x (l x) + ψ x * g x (g.leviCivitaConnection l x (s x)) (s x)) * hsq
  · linear_combination
      (-ψ x * (g x (g.leviCivitaConnection s x (l x)) (α x) +
        g x (g.leviCivitaConnection l x (α x)) (s x))) * hsq

omit [FiniteDimensional ℝ E] in
private theorem isNullTetrad_swap_neg {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (htet : IsNullTetrad g s l α n) :
    IsNullTetrad g α l (-s) n := by
  rw [isNullTetrad_iff] at htet ⊢
  intro x
  obtain ⟨hss, hαα, hnl, hll, hnn, hsl, hsα, hsn, hlα, hαn⟩ := htet x
  refine ⟨hαα, ?_, hnl, hll, hnn, (g.apply_comm x (α x) (l x)).trans hlα, ?_, hαn, ?_, ?_⟩ <;>
    simp [g.apply_comm x (α x) (s x), g.apply_comm x (l x) (s x), hsα, hsl, hsn, hss]

/-- Maxwell current 1-form $j = \star d \star F$ evaluated on $(l, \alpha, s)$ for a two-component
null 2-form $F = \psi_1 (\alpha^\flat \wedge l^\flat) + \psi_2 (s^\flat \wedge l^\flat)$ along a
four-dimensional null tetrad $(s, l, \alpha, n)$ with null geodesic vector field $l$:
- $j(l) = 0$,
- $j(\alpha) = l(\psi_1) + \psi_1 g(\nabla_s l, s) - \psi_2\bigl(g(\nabla_l \alpha, s) +
  g(\nabla_s l, \alpha)\bigr)$,
- $j(s) = l(\psi_2) + \psi_2 g(\nabla_\alpha l, \alpha) - \psi_1\bigl(g(\nabla_l s, \alpha) +
  g(\nabla_\alpha l, s)\bigr)$. -/
theorem emCurrentForm_wedge_flat_tetrad_two (o : Orientation I M (Fin 4))
    (h4 : Module.finrank ℝ E = 4)
    {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (htet : IsNullTetrad g s l α n) (hgeod : IsNullGeodesicField g l)
    (ψ₁ ψ₂ : M → ℝ) (hψ₁ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ₁)
    (hψ₂ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ₂)
    (F₁ F₂ F : SmoothForm I M ℝ 2)
    (hF₁ : ∀ x, F₁.val x = ψ₁ x • (SmoothForm.wedge (flatForm g α) (flatForm g l)).val x)
    (hF₂ : ∀ x, F₂.val x = ψ₂ x • (SmoothForm.wedge (flatForm g s) (flatForm g l)).val x)
    (hF : F = F₁ + F₂)
    (x : M) :
    (emCurrentForm g o h4 F).val x ![l x] = 0 ∧
    (emCurrentForm g o h4 F).val x ![α x] =
      mvfderiv I ψ₁ x (l x) + ψ₁ x * g x (g.leviCivitaConnection l x (s x)) (s x) -
        ψ₂ x * (g x (g.leviCivitaConnection α x (l x)) (s x) +
          g x (g.leviCivitaConnection l x (s x)) (α x)) ∧
    (emCurrentForm g o h4 F).val x ![s x] =
      mvfderiv I ψ₂ x (l x) + ψ₂ x * g x (g.leviCivitaConnection l x (α x)) (α x) -
        ψ₁ x * (g x (g.leviCivitaConnection s x (l x)) (α x) +
          g x (g.leviCivitaConnection l x (α x)) (s x)) := by
  have hj₁ := emCurrentForm_wedge_flat_tetrad g o h4 htet hgeod ψ₁ hψ₁ F₁ hF₁ x
  have htet' := isNullTetrad_swap_neg g htet
  have hneg_fn : ∀ y : M, ((-s : Cₛ^∞⟮I; E, fun z : M ↦ TangentSpace I z⟯) y) = -(s y) :=
    fun _ ↦ rfl
  have hF₂' : ∀ y, F₂.val y =
      (-ψ₂ y) • (SmoothForm.wedge (flatForm g (-s)) (flatForm g l)).val y := by
    intro y
    ext w
    have hw : w = ![w 0, w 1] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hF₂ y, hw]
    simp only [smul_apply, SmoothForm.wedge_apply_one_one,
      flatForm_apply, Matrix.cons_val_zero, smul_eq_mul, hneg_fn y, map_neg, neg_apply]
    ring
  have hj₂ := emCurrentForm_wedge_flat_tetrad g o h4 htet' hgeod (fun y ↦ -ψ₂ y) hψ₂.neg
    F₂ hF₂' x
  have hlin : emCurrentForm g o h4 F = emCurrentForm g o h4 F₁ + emCurrentForm g o h4 F₂ := by
    rw [hF, emCurrentForm_def, emCurrentForm_def, emCurrentForm_def, map_add, map_add, map_add]
  have hderiv_neg : mvfderiv I (fun y ↦ -ψ₂ y) x (l x) = -mvfderiv I ψ₂ x (l x) := by
    change mvfderiv I (-ψ₂) x (l x) = _
    rw [mvfderiv_neg]
    simp
  rw [hlin]
  simp only [SmoothForm.add_toRoughForm, Pi.add_apply, add_apply]
  have hj₂_s : (emCurrentForm g o h4 F₂).val x ![s x] =
      mvfderiv I ψ₂ x (l x) + ψ₂ x * g x (g.leviCivitaConnection l x (α x)) (α x) := by
    have hneg_eval : (emCurrentForm g o h4 F₂).val x ![-s x] =
        -(emCurrentForm g o h4 F₂).val x ![s x] := by
      rw [← g_emCurrentVec_eq, ← g_emCurrentVec_eq, map_neg]
    have hj2_1 := hj₂.2.1
    rw [hneg_fn x, hneg_eval, hderiv_neg] at hj2_1
    linarith
  have hj₂_α : (emCurrentForm g o h4 F₂).val x ![α x] =
      -ψ₂ x * (g x (g.leviCivitaConnection α x (l x)) (s x) +
        g x (g.leviCivitaConnection l x (s x)) (α x)) := by
    have hj2_2 := hj₂.2.2
    rw [hneg_fn x] at hj2_2
    simp only [map_neg, neg_apply] at hj2_2
    rw [hj2_2]; ring
  refine ⟨by rw [hj₁.1, hj₂.1, add_zero], ?_, ?_⟩
  · rw [hj₁.2.1, hj₂_α]; ring
  · rw [hj₁.2.2, hj₂_s]; ring

/-- Lorentz force contraction $F(j^\sharp, v) = \psi^2 \bigl(g(\nabla_s l, s) -
g(\nabla_\alpha l, \alpha)\bigr) g(l, v)$ for a closed simple null 2-form
$F = \psi (\alpha^\flat \wedge l^\flat)$. -/
theorem f_emCurrentVec_eq_of_isClosed (o : Orientation I M (Fin 4))
    (h4 : Module.finrank ℝ E = 4)
    {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (htet : IsNullTetrad g s l α n) (hgeod : IsNullGeodesicField g l)
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (F : SmoothForm I M ℝ 2)
    (hF : ∀ x, F.val x = ψ x • (SmoothForm.wedge (flatForm g α) (flatForm g l)).val x)
    (hclosed : F.IsClosed) (x : M) (v : TangentSpace I x) :
    F.val x ![emCurrentVec g o h4 F x, v] =
      (ψ x) ^ 2 *
        (g x (g.leviCivitaConnection l x (s x)) (s x) -
          g x (g.leviCivitaConnection l x (α x)) (α x)) *
        g x (l x) v := by
  have hd0 : mextDeriv F.val x ![l x, α x, n x] = 0 := by
    rw [(SmoothForm.isClosed_def F).mp hclosed]; simp
  have hd_exp := (mextDeriv_wedge_flat_tetrad g htet hgeod ψ hψ F hF x).2.1
  have hlψ : mvfderiv I ψ x (l x) = -ψ x * g x (g.leviCivitaConnection l x (α x)) (α x) := by
    linarith
  have hj := emCurrentForm_wedge_flat_tetrad g o h4 htet hgeod ψ hψ F hF x
  rw [hF x, smul_apply, SmoothForm.wedge_apply_one_one]
  simp only [flatForm_apply, Matrix.cons_val_zero]
  rw [g.apply_comm x (α x) (emCurrentVec g o h4 F x),
    g.apply_comm x (l x) (emCurrentVec g o h4 F x),
    g_emCurrentVec_eq g o h4 F x (α x), g_emCurrentVec_eq g o h4 F x (l x),
    hj.1, hj.2.1, hlψ]
  simp only [smul_eq_mul]
  ring

/-- Pointwise characterization of force-free electrodynamics for a closed simple null 2-form
$F = \psi (\alpha^\flat \wedge l^\flat)$ at any point $x$ where $\psi(x) \ne 0$: $F$ is force-free
at $x$ if and only if $g_x(\nabla_s l, s) = g_x(\nabla_\alpha l, \alpha)$. -/
theorem isForceFreeEMFieldAt_wedge_flat_iff (o : Orientation I M (Fin 4))
    (h4 : Module.finrank ℝ E = 4)
    {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (htet : IsNullTetrad g s l α n) (hgeod : IsNullGeodesicField g l)
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (F : SmoothForm I M ℝ 2)
    (hF : ∀ x, F.val x = ψ x • (SmoothForm.wedge (flatForm g α) (flatForm g l)).val x)
    (hclosed : F.IsClosed) {x : M} (hψx : ψ x ≠ 0) :
    IsForceFreeEMFieldAt g o h4 F x ↔
      g x (g.leviCivitaConnection l x (s x)) (s x) =
        g x (g.leviCivitaConnection l x (α x)) (α x) := by
  rw [isForceFreeEMFieldAt_iff]
  constructor
  · intro hff
    have hn := hff (n x)
    rw [f_emCurrentVec_eq_of_isClosed g o h4 htet hgeod ψ hψ F hF hclosed x (n x),
      (g.apply_comm x (l x) (n x)).trans (((isNullTetrad_iff g s l α n).mp htet x).2.2.1)] at hn
    have hsq : (ψ x) ^ 2 ≠ 0 := pow_ne_zero 2 hψx
    have hdiff : g x (g.leviCivitaConnection l x (s x)) (s x) -
        g x (g.leviCivitaConnection l x (α x)) (α x) = 0 := by
      rcases mul_eq_zero.mp hn with h1 | h1
      · rcases mul_eq_zero.mp h1 with h2 | h2
        · exact False.elim (hsq h2)
        · exact h2
      · norm_num at h1
    exact sub_eq_zero.mp hdiff
  · intro heq v
    rw [f_emCurrentVec_eq_of_isClosed g o h4 htet hgeod ψ hψ F hF hclosed x v, heq,
      sub_self, mul_zero, zero_mul]

end NullTetradMaxwell

end

end Lorentzian

end
