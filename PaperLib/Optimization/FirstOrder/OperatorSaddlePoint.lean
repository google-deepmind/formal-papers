module

public import PaperLib.Analysis.Variational.InfimalConvolution
public import PaperLib.Optimization.BoxProjection.ExtendedBox
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import PaperLib.Analysis.Convex.FenchelRockafellar
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Operator-Coupled Primal–Dual Saddle Points and Tilted Indicator Proximal Maps

Foundations of operator-coupled primal–dual saddle-point systems for composite convex optimization
problems $\min_{x \in X} G(x) + F(K x)$ coupled through a continuous linear operator
$K : X \to Y$ between real Hilbert spaces:

- **Saddle-point definitions and Lagrangian**: `PrimalDualSplitting.IsSaddlePoint`,
  `PrimalDualSplitting.operatorLagrangian`, `PrimalDualSplitting.saddleGap`, and
  `PrimalDualSplitting.tiltedIndicator` with basic regularity and subdifferential characterizations.
- **Duality, minimax, and fixed-point equivalences**: unconditional weak duality
  (`PrimalDualSplitting.weak_duality`), saddle-inequality equivalence and gap nonnegativity
  (`PrimalDualSplitting.isSaddlePoint_iff_saddle_inequality`,
  `PrimalDualSplitting.saddleGap_nonneg_of_isSaddlePoint`), Fenchel–Moreau subdifferential
  reciprocity and zero-gap optimality
  (`PrimalDualSplitting.isSaddlePoint_iff_mem_subdifferential_apply`,
  `PrimalDualSplitting.isSaddlePoint_iff_zero_duality_gap`,
  `PrimalDualSplitting.IsSaddlePoint.isMinOn_primal`,
  `PrimalDualSplitting.IsSaddlePoint.isMinOn_dual`,
  `PrimalDualSplitting.IsSaddlePoint.zero_mem_subdifferential_add_comp`), and the proximal
  fixed-point reformulation (`PrimalDualSplitting.isSaddlePoint_iff_proximalOp`).
- **Canonical proximal maps and conjugates**: Hilbert metric projection identification for
  linearly tilted indicators (`PrimalDualSplitting.proximalOp_tiltedIndicator`) and extended
  hyperrectangle specialization (`PrimalDualSplitting.proximalOp_tiltedIndicator_extendedBox`),
  quadratic self-conjugacy (`PrimalDualSplitting.fenchelConjugate_half_norm_sq`), and the scalar
  $\ell_1$ subdifferential (`PrimalDualSplitting.mem_subdifferential_abs_iff`).
- **Concrete witnesses**: nontrivial positive and negative saddle-point, tilted-indicator, and
  $\ell_1$-subdifferential witnesses on `EuclideanSpace ℝ (Fin 2)` and `ℝ`.

## Main declarations

- `PrimalDualSplitting.IsSaddlePoint`, `PrimalDualSplitting.operatorLagrangian`,
  `PrimalDualSplitting.saddleGap`, `PrimalDualSplitting.tiltedIndicator`,
  `PrimalDualSplitting.isProperPotential_tiltedIndicator_iff`,
  `PrimalDualSplitting.convex_epigraph_tiltedIndicator`,
  `PrimalDualSplitting.lowerSemicontinuous_tiltedIndicator`,
  `PrimalDualSplitting.mem_subdifferential_tiltedIndicator_iff`.
- `PrimalDualSplitting.weak_duality`, `PrimalDualSplitting.isSaddlePoint_iff_saddle_inequality`,
  `PrimalDualSplitting.saddleGap_nonneg_of_isSaddlePoint`,
  `PrimalDualSplitting.isSaddlePoint_iff_mem_subdifferential_apply`,
  `PrimalDualSplitting.isSaddlePoint_iff_zero_duality_gap`,
  `PrimalDualSplitting.IsSaddlePoint.isMinOn_primal`,
  `PrimalDualSplitting.IsSaddlePoint.isMinOn_dual`,
  `PrimalDualSplitting.IsSaddlePoint.zero_mem_subdifferential_add_comp`,
  `PrimalDualSplitting.isSaddlePoint_iff_proximalOp`.
- `PrimalDualSplitting.proximalOp_tiltedIndicator`,
  `PrimalDualSplitting.proximalOp_tiltedIndicator_extendedBox`,
  `PrimalDualSplitting.fenchelConjugate_half_norm_sq`,
  `PrimalDualSplitting.mem_subdifferential_abs_iff`.
- `PrimalDualSplitting.exists_isSaddlePoint_and_not_fin2`,
  `PrimalDualSplitting.proximalOp_tiltedIndicator_extendedBox_fin2_witness`,
  `PrimalDualSplitting.exists_isSaddlePoint_abs_sq_real`,
  `PrimalDualSplitting.exists_not_isProperPotential_tiltedIndicator`,
  `PrimalDualSplitting.exists_not_mem_subdifferential_abs`.

## References

* Xiyan Hu, Titus Parker, Connor Phillips, Yifa Yu, *Accelerating a Linear Programming Algorithm
  on AMD GPUs*, arXiv:2508.16806 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped ENNReal NNReal InnerProductSpace

namespace PrimalDualSplitting

/-! ### Operator-coupled saddle points, Lagrangian, and saddle-point gap -/

section SaddlePointDefs

section InnerProduct

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Real-valued *operator Lagrangian*
$\mathcal{L}_{K, F, G}(x, y) := \langle K x, y \rangle_Y + G(x) - F^*(y)$ evaluated via real
representatives on `X × Y`. -/
noncomputable def operatorLagrangian (K : X →L[ℝ] Y) (F : Y → EReal) (G : X → EReal)
    (x : X) (y : Y) : ℝ :=
  ⟪K x, y⟫_ℝ + (G x).toReal - (TauCeti.fenchelConjugate (innerₗ Y) F y).toReal

/-- Definitional unfolding of `PrimalDualSplitting.operatorLagrangian`. -/
theorem operatorLagrangian_def (K : X →L[ℝ] Y) (F : Y → EReal) (G : X → EReal) :
    operatorLagrangian K F G = fun x y ↦
      ⟪K x, y⟫_ℝ + (G x).toReal - (TauCeti.fenchelConjugate (innerₗ Y) F y).toReal := rfl

/-- Pointwise evaluation formula for `PrimalDualSplitting.operatorLagrangian`. -/
@[simp, grind =]
theorem operatorLagrangian_apply (K : X →L[ℝ] Y) (F : Y → EReal) (G : X → EReal)
    (x : X) (y : Y) :
    operatorLagrangian K F G x y =
      ⟪K x, y⟫_ℝ + (G x).toReal - (TauCeti.fenchelConjugate (innerₗ Y) F y).toReal := rfl

/-- *Saddle-point gap* $\Delta_{K, F, G}(x, y; x', y') := \mathcal{L}_{K, F, G}(x, y') -
\mathcal{L}_{K, F, G}(x', y)$ on `X × Y`. -/
noncomputable def saddleGap (K : X →L[ℝ] Y) (F : Y → EReal) (G : X → EReal)
    (x : X) (y : Y) (x' : X) (y' : Y) : ℝ :=
  operatorLagrangian K F G x y' - operatorLagrangian K F G x' y

/-- Definitional unfolding of `PrimalDualSplitting.saddleGap`. -/
theorem saddleGap_def (K : X →L[ℝ] Y) (F : Y → EReal) (G : X → EReal) :
    saddleGap K F G = fun x y x' y' ↦
      operatorLagrangian K F G x y' - operatorLagrangian K F G x' y := rfl

/-- Pointwise evaluation formula for `PrimalDualSplitting.saddleGap`. -/
@[simp, grind =]
theorem saddleGap_apply (K : X →L[ℝ] Y) (F : Y → EReal) (G : X → EReal)
    (x : X) (y : Y) (x' : X) (y' : Y) :
    saddleGap K F G x y x' y' =
      operatorLagrangian K F G x y' - operatorLagrangian K F G x' y := rfl

end InnerProduct

section Hilbert

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- A pair `(x, y) : X × Y` is an *operator-coupled saddle point* of `(K, F, G)` if
$-K^* y \in \partial G(x)$ and $K x \in \partial F^*(y)$. -/
def IsSaddlePoint (K : X →L[ℝ] Y) (F : Y → EReal) (G : X → EReal) (x : X) (y : Y) : Prop :=
  (-K.adjoint y) ∈ TauCeti.subdifferential (innerₗ X) G x ∧
    K x ∈ TauCeti.subdifferential (innerₗ Y) (TauCeti.fenchelConjugate (innerₗ Y) F) y

/-- Definitional unfolding of `PrimalDualSplitting.IsSaddlePoint`. -/
theorem isSaddlePoint_def (K : X →L[ℝ] Y) (F : Y → EReal) (G : X → EReal) (x : X) (y : Y) :
    IsSaddlePoint K F G x y =
      ((-K.adjoint y) ∈ TauCeti.subdifferential (innerₗ X) G x ∧
        K x ∈ TauCeti.subdifferential (innerₗ Y) (TauCeti.fenchelConjugate (innerₗ Y) F) y) :=
  rfl

/-- Logical equivalence unfolding `PrimalDualSplitting.IsSaddlePoint`. -/
@[simp, grind =]
theorem isSaddlePoint_iff {K : X →L[ℝ] Y} {F : Y → EReal} {G : X → EReal} {x : X} {y : Y} :
    IsSaddlePoint K F G x y ↔
      (-K.adjoint y) ∈ TauCeti.subdifferential (innerₗ X) G x ∧
        K x ∈ TauCeti.subdifferential (innerₗ Y) (TauCeti.fenchelConjugate (innerₗ Y) F) y :=
  Iff.rfl

/-- First subdifferential inclusion `-K.adjoint y ∈ ∂G(x)` of an operator-coupled saddle point. -/
theorem IsSaddlePoint.neg_adjoint_mem {K : X →L[ℝ] Y} {F : Y → EReal} {G : X → EReal}
    {x : X} {y : Y} (h : IsSaddlePoint K F G x y) :
    (-K.adjoint y) ∈ TauCeti.subdifferential (innerₗ X) G x := h.1

/-- Second subdifferential inclusion `K x ∈ ∂F^*(y)` of an operator-coupled saddle point. -/
theorem IsSaddlePoint.apply_mem {K : X →L[ℝ] Y} {F : Y → EReal} {G : X → EReal}
    {x : X} {y : Y} (h : IsSaddlePoint K F G x y) :
    K x ∈ TauCeti.subdifferential (innerₗ Y) (TauCeti.fenchelConjugate (innerₗ Y) F) y := h.2

end Hilbert

end SaddlePointDefs

/-! ### Linearly tilted indicator functionals -/

section TiltedIndicator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- *Linearly tilted indicator functional* $G_{C, c}(x) := \langle c, x \rangle_H + \iota_C(x)$
on a real inner product space `H`. -/
noncomputable def tiltedIndicator (C : Set H) (c : H) (x : H) : EReal :=
  ((⟪c, x⟫_ℝ : ℝ) : EReal) + TauCeti.erealIndicator C x

/-- Definitional unfolding of `PrimalDualSplitting.tiltedIndicator`. -/
theorem tiltedIndicator_def (C : Set H) (c x : H) :
    tiltedIndicator C c x = ((⟪c, x⟫_ℝ : ℝ) : EReal) + TauCeti.erealIndicator C x := rfl

/-- On `C`, `tiltedIndicator C c x` equals the real inner product `(⟪c, x⟫_ℝ : EReal)`. -/
@[simp, grind =]
theorem tiltedIndicator_of_mem {C : Set H} (c : H) {x : H} (hx : x ∈ C) :
    tiltedIndicator C c x = ((⟪c, x⟫_ℝ : ℝ) : EReal) := by
  rw [tiltedIndicator_def, TauCeti.erealIndicator_of_mem hx, add_zero]

/-- Outside `C`, `tiltedIndicator C c x` equals `⊤`. -/
@[simp, grind =]
theorem tiltedIndicator_of_notMem {C : Set H} (c : H) {x : H} (hx : x ∉ C) :
    tiltedIndicator C c x = ⊤ := by
  rw [tiltedIndicator_def, TauCeti.erealIndicator_of_notMem hx,
    EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]

/-- A linearly tilted indicator never takes the value `⊥`. -/
@[simp]
theorem tiltedIndicator_ne_bot (C : Set H) (c x : H) : tiltedIndicator C c x ≠ ⊥ := by
  by_cases hx : x ∈ C
  · simp [hx]
  · simp [hx]

/-- `tiltedIndicator C c` is a proper potential if and only if `C` is nonempty. -/
theorem isProperPotential_tiltedIndicator_iff (C : Set H) (c : H) :
    VariationalAnalysis.IsProperPotential (tiltedIndicator C c) ↔ C.Nonempty := by
  rw [VariationalAnalysis.isProperPotential_iff]
  refine ⟨fun ⟨_, x₀, hx₀⟩ ↦ ⟨x₀, ?_⟩, fun ⟨x₀, hx₀⟩ ↦ ⟨tiltedIndicator_ne_bot C c, x₀, ?_⟩⟩
  · by_contra hnot
    exact hx₀ (tiltedIndicator_of_notMem c hnot)
  · simp [hx₀]

/-- If `C` is convex, then `tiltedIndicator C c` has a convex real epigraph. -/
theorem convex_epigraph_tiltedIndicator {C : Set H} (hC : Convex ℝ C) (c : H) :
    Convex ℝ {q : H × ℝ | tiltedIndicator C c q.1 ≤ q.2} := by
  have heq : {q : H × ℝ | tiltedIndicator C c q.1 ≤ q.2} =
      {q : H × ℝ | TauCeti.erealIndicator C q.1 + ((innerₗ H q.1 c + 0 : ℝ) : EReal) ≤ q.2} := by
    ext ⟨z, r⟩
    simp only [Set.mem_ofPred_eq, innerₗ_apply_apply, add_zero, real_inner_comm z c,
      add_comm (TauCeti.erealIndicator C z), tiltedIndicator_def]
  rw [heq, TauCeti.convex_epigraph_add_affine_iff]
  exact TauCeti.convex_epigraph_erealIndicator_iff.2 hC

/-- If `C` is closed, then `tiltedIndicator C c` is lower semicontinuous on `H`. -/
theorem lowerSemicontinuous_tiltedIndicator {C : Set H} (hC : IsClosed C) (c : H) :
    LowerSemicontinuous (tiltedIndicator C c) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  rcases eq_or_ne y ⊤ with rfl | hy_top
  · simp [isClosed_univ]
  rcases eq_or_ne y ⊥ with rfl | hy_bot
  · have hemp : tiltedIndicator C c ⁻¹' Iic ⊥ = ∅ := by
      ext x
      simp [tiltedIndicator_ne_bot]
    exact hemp ▸ isClosed_empty
  lift y to ℝ using ⟨hy_top, hy_bot⟩
  have hpre : tiltedIndicator C c ⁻¹' Iic (y : EReal) = C ∩ {x : H | ⟪c, x⟫_ℝ ≤ y} := by
    ext x
    simp only [mem_preimage, mem_Iic, mem_inter_iff, mem_ofPred_eq]
    by_cases hx : x ∈ C
    · rw [tiltedIndicator_of_mem c hx, EReal.coe_le_coe_iff]
      exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩
    · simp [hx]
  exact hpre ▸ hC.inter (isClosed_le (continuous_const.inner continuous_id) continuous_const)

/-- Subdifferential characterization of `tiltedIndicator C c`: `w ∈ ∂(G_{C, c})(p)` if and only
if `p ∈ C` and `⟪w - c, z - p⟫_ℝ ≤ 0` for every `z ∈ C`. -/
theorem mem_subdifferential_tiltedIndicator_iff {C : Set H} {c p w : H} :
    w ∈ TauCeti.subdifferential (innerₗ H) (tiltedIndicator C c) p ↔
      p ∈ C ∧ ∀ z ∈ C, ⟪w - c, z - p⟫_ℝ ≤ 0 := by
  rw [TauCeti.mem_subdifferential_iff]
  by_cases hp : p ∈ C
  · rw [tiltedIndicator_of_mem c hp]
    refine ⟨fun ⟨_, _, hsub⟩ ↦ ⟨hp, fun z hz ↦ ?_⟩,
      fun ⟨_, hvi⟩ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun z ↦ ?_⟩⟩
    · have hz' := hsub z
      rw [tiltedIndicator_of_mem c hz, innerₗ_apply_apply, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hz'
      have hcomm : ⟪c, z⟫_ℝ - ⟪c, p⟫_ℝ = ⟪c, z - p⟫_ℝ := by rw [inner_sub_right]
      have hsub_in : ⟪w - c, z - p⟫_ℝ = ⟪z - p, w⟫_ℝ - ⟪c, z - p⟫_ℝ := by
        rw [inner_sub_left, real_inner_comm w (z - p)]
      linarith
    · by_cases hz : z ∈ C
      · rw [tiltedIndicator_of_mem c hz, innerₗ_apply_apply, ← EReal.coe_add,
          EReal.coe_le_coe_iff]
        have hvi_z := hvi z hz
        rw [inner_sub_left, real_inner_comm (z - p) w, inner_sub_right] at hvi_z
        linarith
      · rw [tiltedIndicator_of_notMem c hz]
        exact le_top
  · simp [hp]

end TiltedIndicator

/-! ### Saddle-point duality, minimax inequality, and proximal characterization -/

section SaddlePointEquivalences

section PrimalDualHilbert

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Weak duality** for operator-coupled composite minimization: whenever `F` and `G` never take
`⊥`, `-(G^*(-K^* y) + F^*(y)) ≤ G(x) + F(K x)` for all `x ∈ X` and `y ∈ Y`. -/
theorem weak_duality (K : X →L[ℝ] Y) {F : Y → EReal} {G : X → EReal}
    (hF_bot : ∀ y, F y ≠ ⊥) (hG_bot : ∀ x, G x ≠ ⊥) (x : X) (y : Y) :
    -(TauCeti.fenchelConjugate (innerₗ X) G (-K.adjoint y) +
        TauCeti.fenchelConjugate (innerₗ Y) F y) ≤ G x + F (K x) := by
  rcases eq_or_ne (G x) ⊤ with hGx | hGx
  · rw [hGx, EReal.top_add_of_ne_bot (hF_bot (K x))]; exact le_top
  rcases eq_or_ne (F (K x)) ⊤ with hFKx | hFKx
  · rw [hFKx, EReal.add_top_of_ne_bot (hG_bot x)]; exact le_top
  have hGb := TauCeti.fenchelConjugate_ne_bot (innerₗ X) hGx (-K.adjoint y)
  have hFb := TauCeti.fenchelConjugate_ne_bot (innerₗ Y) hFKx y
  rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ X) G (-K.adjoint y)) ⊤ with hGt | hGt
  · rw [hGt, EReal.top_add_of_ne_bot hFb, EReal.neg_top]; exact bot_le
  rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ Y) F y) ⊤ with hFt | hFt
  · rw [hFt, EReal.add_top_of_ne_bot hGb, EReal.neg_top]; exact bot_le
  have hadj : ∀ u v, innerₗ X u (K.adjoint.toLinearMap v) = innerₗ Y (K.toLinearMap u) v :=
    fun u v ↦ by simpa [innerₗ_apply_apply] using K.adjoint_inner_right u v
  have hGt' : TauCeti.fenchelConjugate (innerₗ X) G (K.adjoint.toLinearMap (-y)) ≠ ⊤ := by
    simpa only [ContinuousLinearMap.coe_coe, map_neg] using hGt
  have hFt' : TauCeti.fenchelConjugate (innerₗ Y) F (-(-y)) ≠ ⊤ := by
    simpa only [neg_neg] using hFt
  have hpt := TauCeti.weak_fenchel_duality_pointwise (innerₗ X) (innerₗ Y)
    K.toLinearMap K.adjoint.toLinearMap hadj hG_bot hF_bot x hGt' hFt'
  simp only [ContinuousLinearMap.coe_coe, map_neg, neg_neg] at hpt
  rw [← EReal.coe_toReal hGt hGb, ← EReal.coe_toReal hFt hFb, ← EReal.coe_add, ← EReal.coe_neg]
  rw [← EReal.coe_toReal hGt hGb, ← EReal.coe_toReal hFt hFb, ← EReal.coe_neg,
    ← EReal.coe_sub] at hpt
  have hneg : ((-((TauCeti.fenchelConjugate (innerₗ X) G (-K.adjoint y)).toReal +
      (TauCeti.fenchelConjugate (innerₗ Y) F y).toReal) : ℝ) : EReal) =
      ((-(TauCeti.fenchelConjugate (innerₗ X) G (-K.adjoint y)).toReal -
      (TauCeti.fenchelConjugate (innerₗ Y) F y).toReal : ℝ) : EReal) := by
    congr 1; ring
  exact hneg ▸ hpt

/-- **Saddle-inequality equivalence**: when `G` and `F^*` never attain `⊥`, `(x, y)` is an
operator-coupled saddle point if and only if `G(x) < +∞`, `F^*(y) < +∞`, and
`L(x, y') ≤ L(x, y) ≤ L(x', y)` for all `x'` with `G(x') < +∞` and all `y'` with
`F^*(y') < +∞`. -/
theorem isSaddlePoint_iff_saddle_inequality {K : X →L[ℝ] Y} {F : Y → EReal} {G : X → EReal}
    (hG_bot : ∀ z, G z ≠ ⊥) (hFs_bot : ∀ w, TauCeti.fenchelConjugate (innerₗ Y) F w ≠ ⊥)
    {x : X} {y : Y} :
    IsSaddlePoint K F G x y ↔
      G x ≠ ⊤ ∧ TauCeti.fenchelConjugate (innerₗ Y) F y ≠ ⊤ ∧
        ∀ x', G x' ≠ ⊤ → ∀ y', TauCeti.fenchelConjugate (innerₗ Y) F y' ≠ ⊤ →
          operatorLagrangian K F G x y' ≤ operatorLagrangian K F G x y ∧
            operatorLagrangian K F G x y ≤ operatorLagrangian K F G x' y := by
  let Fs := TauCeti.fenchelConjugate (innerₗ Y) F
  have hinner_x (x' : X) (y₀ : Y) :
      innerₗ X (x' - x) (-K.adjoint y₀) = ⟪K x, y₀⟫_ℝ - ⟪K x', y₀⟫_ℝ := by
    rw [innerₗ_apply_apply, inner_neg_right, K.adjoint_inner_right, map_sub, inner_sub_left]
    ring
  have hinner_y (y' : Y) (x₀ : X) :
      innerₗ Y (y' - y) (K x₀) = ⟪K x₀, y'⟫_ℝ - ⟪K x₀, y⟫_ℝ := by
    rw [innerₗ_apply_apply, real_inner_comm (K x₀) (y' - y), inner_sub_right]
  rw [isSaddlePoint_iff]
  constructor
  · rintro ⟨hGx_sub, hFy_sub⟩
    have hx_top : G x ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ X) hGx_sub
    have hy_top : Fs y ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ Y) hFy_sub
    refine ⟨hx_top, hy_top, fun x' hx' y' hy' ↦ ⟨?_, ?_⟩⟩
    · have h2 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ Y) hFy_sub hy'
      rw [hinner_y y' x] at h2
      simp only [operatorLagrangian_apply]
      linarith
    · have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ X) hGx_sub hx'
      rw [hinner_x x' y] at h1
      simp only [operatorLagrangian_apply]
      linarith
  · rintro ⟨hx_top, hy_top, hineq⟩
    refine ⟨(TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ X) hG_bot hx_top).2
        fun x' hx' ↦ ?_,
      (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ Y) hFs_bot hy_top).2
        fun y' hy' ↦ ?_⟩
    · have hle := (hineq x' hx' y hy_top).2
      simp only [operatorLagrangian_apply] at hle
      rw [hinner_x x' y]
      linarith
    · have hle := (hineq x hx_top y' hy').1
      simp only [operatorLagrangian_apply] at hle
      rw [hinner_y y' x]
      linarith

/-- For any operator-coupled saddle point `(xStar, yStar)` and any `(x, y)` with `G x ≠ ⊤` and
`F^*(y) ≠ ⊤`, the saddle-point gap `saddleGap K F G x y xStar yStar` is nonnegative. -/
theorem saddleGap_nonneg_of_isSaddlePoint {K : X →L[ℝ] Y} {F : Y → EReal} {G : X → EReal}
    {xStar : X} {yStar : Y} (hsad : IsSaddlePoint K F G xStar yStar) {x : X} {y : Y}
    (hx : G x ≠ ⊤) (hy : TauCeti.fenchelConjugate (innerₗ Y) F y ≠ ⊤) :
    0 ≤ saddleGap K F G x y xStar yStar := by
  have hG_bot := TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ X) hsad.neg_adjoint_mem
  have hFs_bot := TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ Y) hsad.apply_mem
  obtain ⟨-, -, hle⟩ := (isSaddlePoint_iff_saddle_inequality hG_bot hFs_bot).1 hsad
  obtain ⟨h1, h2⟩ := hle x hx y hy
  rw [saddleGap_apply]
  linarith

/-- **Fenchel–Moreau subdifferential reciprocity** for operator-coupled saddle points: when `F` is
proper, convex, and lower semicontinuous, `(x, y)` is a saddle point if and only if
`-K^* y ∈ ∂G(x)` and `y ∈ ∂F(K x)`. -/
theorem isSaddlePoint_iff_mem_subdifferential_apply {K : X →L[ℝ] Y} {F : Y → EReal}
    (hF : VariationalAnalysis.IsProperPotential F)
    (hF_conv : Convex ℝ {q : Y × ℝ | F q.1 ≤ q.2}) (hF_lsc : LowerSemicontinuous F)
    {G : X → EReal} {x : X} {y : Y} :
    IsSaddlePoint K F G x y ↔
      (-K.adjoint y) ∈ TauCeti.subdifferential (innerₗ X) G x ∧
        y ∈ TauCeti.subdifferential (innerₗ Y) F (K x) := by
  have hbiconj : TauCeti.fenchelConjugate (innerₗ Y).flip
      (TauCeti.fenchelConjugate (innerₗ Y) F) (K x) = F (K x) := by
    rw [flip_innerₗ]
    exact congrFun
      (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hF_conv hF_lsc hF.ne_bot) (K x)
  have hrec := TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ Y) (y := y) hbiconj
  rw [flip_innerₗ] at hrec
  rw [isSaddlePoint_iff, hrec]

/-- **Zero-duality-gap characterization** of operator-coupled saddle points: for proper, convex,
lower semicontinuous `F` and proper `G`, `IsSaddlePoint K F G x y` holds if and only if `G(x)`,
`F(K x)`, `G^*(-K^* y)`, and `F^*(y)` are all finite and
`G(x) + F(K x) = -(G^*(-K^* y) + F^*(y))`. -/
theorem isSaddlePoint_iff_zero_duality_gap {K : X →L[ℝ] Y} {F : Y → EReal}
    (hF : VariationalAnalysis.IsProperPotential F)
    (hF_conv : Convex ℝ {q : Y × ℝ | F q.1 ≤ q.2}) (hF_lsc : LowerSemicontinuous F)
    {G : X → EReal} (hG : VariationalAnalysis.IsProperPotential G) {x : X} {y : Y} :
    IsSaddlePoint K F G x y ↔
      G x ≠ ⊤ ∧ F (K x) ≠ ⊤ ∧
        TauCeti.fenchelConjugate (innerₗ X) G (-K.adjoint y) ≠ ⊤ ∧
        TauCeti.fenchelConjugate (innerₗ Y) F y ≠ ⊤ ∧
        G x + F (K x) =
          -(TauCeti.fenchelConjugate (innerₗ X) G (-K.adjoint y) +
            TauCeti.fenchelConjugate (innerₗ Y) F y) := by
  rw [isSaddlePoint_iff_mem_subdifferential_apply hF hF_conv hF_lsc]
  have hadj : ∀ u v, innerₗ X u (K.adjoint.toLinearMap v) = innerₗ Y (K.toLinearMap u) v :=
    fun u v ↦ by simpa [innerₗ_apply_apply] using K.adjoint_inner_right u v
  have hkt := TauCeti.kuhn_tucker_fenchel_iff (innerₗ X) (innerₗ Y)
    K.toLinearMap K.adjoint.toLinearMap hadj hG.ne_bot hF.ne_bot x (-y)
  simp only [ContinuousLinearMap.coe_coe, map_neg, neg_neg] at hkt
  rw [← hkt]
  refine ⟨fun ⟨h1, h2, h3, h4, hgap⟩ ↦ ⟨h1, h2, h3, h4, ?_⟩,
    fun ⟨h1, h2, h3, h4, hgap⟩ ↦ ⟨h1, h2, h3, h4, ?_⟩⟩ <;>
  · have hGb := TauCeti.fenchelConjugate_ne_bot (innerₗ X) h1 (-K.adjoint y)
    have hFb := TauCeti.fenchelConjugate_ne_bot (innerₗ Y) h2 y
    rw [hgap, ← EReal.coe_toReal h3 hGb, ← EReal.coe_toReal h4 hFb, ← EReal.coe_neg,
      ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_neg, EReal.coe_eq_coe_iff]
    ring

/-- Every operator-coupled saddle point `(x, y)` globally minimizes the primal objective
`z ↦ G z + F (K z)`. -/
theorem IsSaddlePoint.isMinOn_primal {K : X →L[ℝ] Y} {F : Y → EReal} {G : X → EReal}
    {x : X} {y : Y} (hF : VariationalAnalysis.IsProperPotential F)
    (hF_conv : Convex ℝ {q : Y × ℝ | F q.1 ≤ q.2}) (hF_lsc : LowerSemicontinuous F)
    (hG : VariationalAnalysis.IsProperPotential G) (hsad : IsSaddlePoint K F G x y) :
    IsMinOn (fun z ↦ G z + F (K z)) Set.univ x := by
  obtain ⟨_, _, _, _, hgap⟩ :=
    (isSaddlePoint_iff_zero_duality_gap hF hF_conv hF_lsc hG).1 hsad
  exact isMinOn_univ_iff.2 fun z ↦ hgap ▸ weak_duality K hF.ne_bot hG.ne_bot z y

/-- Every operator-coupled saddle point `(x, y)` globally minimizes the dual objective
`w ↦ G^*(-K^* w) + F^*(w)`. -/
theorem IsSaddlePoint.isMinOn_dual {K : X →L[ℝ] Y} {F : Y → EReal} {G : X → EReal}
    {x : X} {y : Y} (hF : VariationalAnalysis.IsProperPotential F)
    (hF_conv : Convex ℝ {q : Y × ℝ | F q.1 ≤ q.2}) (hF_lsc : LowerSemicontinuous F)
    (hG : VariationalAnalysis.IsProperPotential G) (hsad : IsSaddlePoint K F G x y) :
    IsMinOn (fun w ↦ TauCeti.fenchelConjugate (innerₗ X) G (-K.adjoint w) +
      TauCeti.fenchelConjugate (innerₗ Y) F w) Set.univ y := by
  obtain ⟨_, _, _, _, hgap⟩ :=
    (isSaddlePoint_iff_zero_duality_gap hF hF_conv hF_lsc hG).1 hsad
  exact isMinOn_univ_iff.2 fun w ↦
    EReal.neg_le_neg_iff.1 (hgap ▸ weak_duality K hF.ne_bot hG.ne_bot x w)

/-- Every operator-coupled saddle point `(x, y)` satisfies Fermat's inclusion
`0 ∈ ∂(G + F ∘ K)(x)`. -/
theorem IsSaddlePoint.zero_mem_subdifferential_add_comp {K : X →L[ℝ] Y} {F : Y → EReal}
    {G : X → EReal} {x : X} {y : Y} (hF : VariationalAnalysis.IsProperPotential F)
    (hF_conv : Convex ℝ {q : Y × ℝ | F q.1 ≤ q.2}) (hF_lsc : LowerSemicontinuous F)
    (hG : VariationalAnalysis.IsProperPotential G) (hsad : IsSaddlePoint K F G x y) :
    (0 : X) ∈ TauCeti.subdifferential (innerₗ X) (fun z ↦ G z + F (K z)) x := by
  obtain ⟨hGx, hFKx, _, _, _⟩ :=
    (isSaddlePoint_iff_zero_duality_gap hF hF_conv hF_lsc hG).1 hsad
  have hcomp_prop : VariationalAnalysis.IsProperPotential (fun z ↦ G z + F (K z)) :=
    ⟨fun z ↦ EReal.add_ne_bot_iff.2 ⟨hG.ne_bot z, hF.ne_bot (K z)⟩,
      x, EReal.add_ne_top hGx hFKx⟩
  exact (VariationalAnalysis.zero_mem_subdifferential_iff_isMinOn (innerₗ X) hcomp_prop).2
    (hsad.isMinOn_primal hF hF_conv hF_lsc hG)

/-- **Proximal fixed-point characterization** of operator-coupled saddle points: for proper, convex,
lower semicontinuous `F` and `G` and step sizes `τ, σ > 0`, `(x, y)` is a saddle point if and
only if `prox_{τ G}(x - τ K^* y) = x` and `prox_{σ F^*}(y + σ K x) = y`. -/
theorem isSaddlePoint_iff_proximalOp {K : X →L[ℝ] Y} {F : Y → EReal}
    (hF : VariationalAnalysis.IsProperPotential F)
    (hF_conv : Convex ℝ {q : Y × ℝ | F q.1 ≤ q.2}) (hF_lsc : LowerSemicontinuous F)
    {G : X → EReal} (hG : VariationalAnalysis.IsProperPotential G)
    (hG_conv : Convex ℝ {q : X × ℝ | G q.1 ≤ q.2}) (hG_lsc : LowerSemicontinuous G)
    {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ) {x : X} {y : Y} :
    IsSaddlePoint K F G x y ↔
      VariationalAnalysis.proximalOp G τ (x - (τ : ℝ) • K.adjoint y) = x ∧
        VariationalAnalysis.proximalOp (TauCeti.fenchelConjugate (innerₗ Y) F) σ
          (y + (σ : ℝ) • K x) = y := by
  have hτ_ne : (τ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hτ).ne'
  have hσ_ne : (σ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hσ).ne'
  have hFs_reg := VariationalAnalysis.fenchelConjugate_innerₗ_regularity hF hF_conv hF_lsc
  have hprimal :
      VariationalAnalysis.proximalOp G τ (x - (τ : ℝ) • K.adjoint y) = x ↔
        (-K.adjoint y) ∈ TauCeti.subdifferential (innerₗ X) G x := by
    rw [eq_comm, VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hG hG_conv hG_lsc hτ]
    have hsmul : (τ : ℝ)⁻¹ • ((x - (τ : ℝ) • K.adjoint y) - x) = -K.adjoint y := by
      rw [sub_sub_cancel_left, smul_neg, smul_smul, inv_mul_cancel₀ hτ_ne, one_smul]
    rw [hsmul]
  have hdual :
      VariationalAnalysis.proximalOp (TauCeti.fenchelConjugate (innerₗ Y) F) σ
          (y + (σ : ℝ) • K x) = y ↔
        K x ∈ TauCeti.subdifferential (innerₗ Y) (TauCeti.fenchelConjugate (innerₗ Y) F) y := by
    rw [eq_comm, VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
      hFs_reg.1 hFs_reg.2.1 hFs_reg.2.2 hσ]
    have hsmul : (σ : ℝ)⁻¹ • ((y + (σ : ℝ) • K x) - y) = K x := by
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hσ_ne, one_smul]
    rw [hsmul]
  rw [isSaddlePoint_iff, hprimal, hdual]

end PrimalDualHilbert

/-! ### Canonical proximal maps, quadratic self-conjugacy, and scalar $\ell_1$ subdifferential -/

section CanonicalProxAndConjugate

/-- **Proximal operator of a linearly tilted indicator**: on a real Hilbert space `H`, for a
nonempty, complete, convex subset `C ⊆ H`, `c, v ∈ H`, and `τ > 0`,
`prox_{τ G_{C, c}}(v) = Π_C(v - τ c)`. -/
theorem proximalOp_tiltedIndicator {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {C : Set H} (hne : C.Nonempty) (hcomp : IsComplete C)
    (hconv : Convex ℝ C) (c v : H) {τ : ℝ≥0} (hτ : 0 < τ) :
    VariationalAnalysis.proximalOp (tiltedIndicator C c) τ v =
      GameTheory.hilbertProjection C hne hcomp hconv (v - (τ : ℝ) • c) := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hprop : VariationalAnalysis.IsProperPotential (tiltedIndicator C c) :=
    (isProperPotential_tiltedIndicator_iff C c).2 hne
  have hepi := convex_epigraph_tiltedIndicator hconv c
  have hlsc := lowerSemicontinuous_tiltedIndicator hcomp.isClosed c
  set p := GameTheory.hilbertProjection C hne hcomp hconv (v - (τ : ℝ) • c)
  symm
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hprop hepi hlsc hτ,
    mem_subdifferential_tiltedIndicator_iff]
  have hp_spec := (GameTheory.eq_hilbertProjection_iff hne hcomp hconv).mp (rfl : p = p)
  refine ⟨hp_spec.1, fun z hz ↦ ?_⟩
  have hstep : (τ : ℝ)⁻¹ • (v - p) - c = (τ : ℝ)⁻¹ • ((v - (τ : ℝ) • c) - p) := by
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ hτ_pos.ne', one_smul]
    abel
  rw [hstep, real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hτ_pos.le) (hp_spec.2 z hz)

/-- **Extended-box specialization** of the tilted-indicator proximal map in `EuclideanSpace ℝ ι`:
for any extended box `extendedBox l u`, `prox_{τ G_{C, c}}(v) = extendedEuclideanBoxProj l u
(v - τ c)`. -/
theorem proximalOp_tiltedIndicator_extendedBox {ι : Type*} [Fintype ι] {l u : ι → EReal}
    (h : BoxProjection.IsExtendedBox l u) (c v : EuclideanSpace ℝ ι) {τ : ℝ≥0} (hτ : 0 < τ) :
    VariationalAnalysis.proximalOp (tiltedIndicator (BoxProjection.extendedBox l u) c) τ v =
      BoxProjection.extendedEuclideanBoxProj l u (v - (τ : ℝ) • c) := by
  rw [proximalOp_tiltedIndicator (BoxProjection.nonempty_extendedBox_iff.mpr h)
    (BoxProjection.isComplete_extendedBox l u) (BoxProjection.convex_extendedBox l u) c v hτ,
    ← BoxProjection.extendedEuclideanBoxProj_eq_hilbertProjection h]

/-- **Quadratic self-conjugacy**: on any real inner product space `H`, the Legendre–Fenchel
conjugate of `x ↦ ‖x‖ ^ 2 / 2` equals `y ↦ ‖y‖ ^ 2 / 2`. -/
theorem fenchelConjugate_half_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (y : H) :
    TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) y =
      ((‖y‖ ^ 2 / 2 : ℝ) : EReal) := by
  refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ H) fun x ↦ ?_) ?_
  · rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hsq : 0 ≤ ‖x - y‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real] at hsq
    linarith
  · have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ H)
      (fun x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) y y
    rw [innerₗ_apply_apply, real_inner_self_eq_norm_sq, ← EReal.coe_sub] at hsub
    simpa only [show ‖y‖ ^ 2 - ‖y‖ ^ 2 / 2 = ‖y‖ ^ 2 / 2 by ring] using hsub

/-- **Scalar $\ell_1$ subdifferential characterization** on `ℝ`: `w ∈ ∂|·|(t)` if and only if
`w = 1` when `t > 0`, `w = -1` when `t < 0`, and `w ∈ [-1, 1]` when `t = 0`. -/
theorem mem_subdifferential_abs_iff (t w : ℝ) :
    w ∈ TauCeti.subdifferential (innerₗ ℝ) (fun z : ℝ ↦ ((|z| : ℝ) : EReal)) t ↔
      (0 < t → w = 1) ∧ (t < 0 → w = -1) ∧ (t = 0 → w ∈ Set.Icc (-1 : ℝ) 1) := by
  rw [TauCeti.mem_subdifferential_coe_iff (innerₗ ℝ) abs]
  simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
  constructor
  · intro h
    refine ⟨fun ht ↦ ?_, fun ht ↦ ?_, fun ht ↦ ?_⟩
    · have h0 := h 0
      have h2 := h (2 * t)
      rw [abs_zero, abs_of_pos ht] at h0
      rw [abs_of_pos ht, abs_of_pos (by linarith)] at h2
      have h1 : 1 ≤ w := by nlinarith
      have h3 : w ≤ 1 := by nlinarith
      linarith
    · have h0 := h 0
      have h2 := h (2 * t)
      rw [abs_zero, abs_of_neg ht] at h0
      rw [abs_of_neg ht, abs_of_neg (by linarith)] at h2
      have h1 : w ≤ -1 := by nlinarith
      have h3 : -1 ≤ w := by nlinarith
      linarith
    · subst ht
      have hpos := h 1
      have hneg := h (-1)
      simp only [abs_zero, zero_add, sub_zero, mul_one, abs_one, abs_neg] at hpos hneg
      exact ⟨by linarith, hpos⟩
  · rintro ⟨hpos, hneg, hzero⟩ z
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [hneg ht, abs_of_neg ht]
      have hle : -z ≤ |z| := neg_le_abs z
      linarith
    · obtain ⟨hw1, hw2⟩ := hzero rfl
      have hmul : w * (z - 0) ≤ |z| := by
        calc w * (z - 0) = w * z := by ring
          _ ≤ |w * z| := le_abs_self _
          _ = |w| * |z| := abs_mul w z
          _ ≤ 1 * |z| := mul_le_mul_of_nonneg_right (abs_le.2 ⟨hw1, hw2⟩) (abs_nonneg z)
          _ = |z| := one_mul _
      simpa only [abs_zero, zero_add] using hmul
    · rw [hpos ht, abs_of_pos ht]
      have hle : z ≤ |z| := le_abs_self z
      linarith

end CanonicalProxAndConjugate

end SaddlePointEquivalences

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

private noncomputable def fin2NegSumCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  -(EuclideanSpace.proj (𝕜 := ℝ) 0 + EuclideanSpace.proj (𝕜 := ℝ) 1)

private lemma fin2NegSumCLM_apply (x : EuclideanSpace ℝ (Fin 2)) :
    fin2NegSumCLM x = -(x 0 + x 1) := rfl

private lemma fin2NegSumCLM_adjoint (y : ℝ) :
    fin2NegSumCLM.adjoint y = !₂[-y, -y] := by
  refine ext_inner_right ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [fin2NegSumCLM_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.inner_apply, conj_trivial]
  ring

private lemma isExtendedBox_nonneg_fin2 :
    BoxProjection.IsExtendedBox (0 : Fin 2 → EReal) (fun _ ↦ ⊤) := fun _ ↦
  ⟨le_top, EReal.coe_ne_top 0, top_ne_bot⟩

/-- **Nontrivial operator-coupled saddle-point witness** on `EuclideanSpace ℝ (Fin 2)` and `ℝ`:
with non-identity coupling `K x = -(x 0 + x 1)`, `G(x) = x 0 + 2 x 1 + ι_{[0, ∞)²}(x)`, and
`F(y) = ι_{(-∞, -1]}(y)`, both `F` and `G` are proper, convex, and lower semicontinuous;
`(!₂[1, 0], 1)` is a saddle point while `(0, 0)` and the in-domain pair `(!₂[0, 1], 2)` are not,
and `0 < saddleGap K F G !₂[0, 1] 2 !₂[1, 0] 1`. -/
theorem exists_isSaddlePoint_and_not_fin2 :
    ∃ (K : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (F : ℝ → EReal)
      (G : EuclideanSpace ℝ (Fin 2) → EReal),
      VariationalAnalysis.IsProperPotential F ∧
      Convex ℝ {q : ℝ × ℝ | F q.1 ≤ q.2} ∧ LowerSemicontinuous F ∧
      VariationalAnalysis.IsProperPotential G ∧
      Convex ℝ {q : EuclideanSpace ℝ (Fin 2) × ℝ | G q.1 ≤ q.2} ∧
      LowerSemicontinuous G ∧
      IsSaddlePoint K F G !₂[1, 0] 1 ∧
      ¬ IsSaddlePoint K F G 0 0 ∧
      ¬ IsSaddlePoint K F G !₂[0, 1] 2 ∧
      0 < saddleGap K F G !₂[0, 1] 2 !₂[1, 0] 1 := by
  let K := fin2NegSumCLM
  let C : Set (EuclideanSpace ℝ (Fin 2)) := BoxProjection.extendedBox 0 (fun _ ↦ ⊤)
  let c : EuclideanSpace ℝ (Fin 2) := !₂[1, 2]
  let G := tiltedIndicator C c
  let F : ℝ → EReal := TauCeti.erealIndicator (Set.Iic (-1 : ℝ))
  have hF_prop : VariationalAnalysis.IsProperPotential F :=
    ⟨TauCeti.erealIndicator_ne_bot _, -1, by simp [F]⟩
  have hF_conv : Convex ℝ {q : ℝ × ℝ | F q.1 ≤ q.2} :=
    TauCeti.convex_epigraph_erealIndicator_iff.2 (convex_Iic (-1))
  have hF_lsc : LowerSemicontinuous F :=
    TauCeti.lowerSemicontinuous_erealIndicator_iff.2 isClosed_Iic
  have hC_ne : C.Nonempty := BoxProjection.nonempty_extendedBox_iff.mpr isExtendedBox_nonneg_fin2
  have hG_prop : VariationalAnalysis.IsProperPotential G :=
    (isProperPotential_tiltedIndicator_iff C c).2 hC_ne
  have hG_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin 2) × ℝ | G q.1 ≤ q.2} :=
    convex_epigraph_tiltedIndicator (BoxProjection.convex_extendedBox _ _) c
  have hG_lsc : LowerSemicontinuous G :=
    lowerSemicontinuous_tiltedIndicator (BoxProjection.isClosed_extendedBox _ _) c
  have hxstar_mem : !₂[(1 : ℝ), 0] ∈ C := fun i ↦ by
    fin_cases i <;> simp [BoxProjection.mem_extendedScalarInterval_iff]
  have hx01_mem : !₂[(0 : ℝ), 1] ∈ C := fun i ↦ by
    fin_cases i <;> simp [BoxProjection.mem_extendedScalarInterval_iff]
  have hsad : IsSaddlePoint K F G !₂[1, 0] 1 := by
    rw [isSaddlePoint_iff_mem_subdifferential_apply hF_prop hF_conv hF_lsc]
    refine ⟨?_, ?_⟩
    · rw [mem_subdifferential_tiltedIndicator_iff]
      refine ⟨hxstar_mem, fun z hz ↦ ?_⟩
      have hz1 : 0 ≤ z 1 := by
        simpa [BoxProjection.mem_extendedScalarInterval_iff] using hz 1
      rw [fin2NegSumCLM_adjoint]
      simp only [c, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_two, Fin.isValue, PiLp.sub_apply, PiLp.neg_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
    · rw [TauCeti.mem_subdifferential_iff]
      refine ⟨TauCeti.erealIndicator_ne_bot _ _, by simp [F, K, fin2NegSumCLM_apply], fun z ↦ ?_⟩
      dsimp only [F]
      by_cases hz : z ≤ -1
      · rw [TauCeti.erealIndicator_of_mem (Set.mem_Iic.2 hz),
          TauCeti.erealIndicator_of_mem
            (Set.mem_Iic.2 (by simp [K, fin2NegSumCLM_apply] : K !₂[1, 0] ≤ -1)),
          zero_add, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial,
          ← EReal.coe_zero, EReal.coe_le_coe_iff]
        simp only [K, fin2NegSumCLM_apply, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        linarith
      · simp [hz]
  have hnot0 : ¬ IsSaddlePoint K F G 0 0 := by
    intro h
    rw [isSaddlePoint_iff_mem_subdifferential_apply hF_prop hF_conv hF_lsc] at h
    have hK0 : K 0 = 0 := map_zero K
    have htop : F (K 0) = ⊤ := by simp [F, hK0]
    have hemp := TauCeti.subdifferential_eq_empty_of_eq_top (innerₗ ℝ) htop
    rw [hemp] at h
    exact Set.notMem_empty 0 h.2
  have hnot01 : ¬ IsSaddlePoint K F G !₂[0, 1] 2 := by
    intro h
    rw [isSaddlePoint_iff_mem_subdifferential_apply hF_prop hF_conv hF_lsc] at h
    have hsub := (mem_subdifferential_tiltedIndicator_iff.1 h.1).2 !₂[1, 1] (fun i ↦ by
      fin_cases i <;> simp [BoxProjection.mem_extendedScalarInterval_iff])
    rw [fin2NegSumCLM_adjoint] at hsub
    simp only [c, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, Fin.isValue, PiLp.sub_apply, PiLp.neg_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hsub
    norm_num at hsub
  have hFconj (y : ℝ) (hy : 0 ≤ y) :
      TauCeti.fenchelConjugate (innerₗ ℝ) F y = ((-y : ℝ) : EReal) := by
    refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ ℝ) fun v ↦ ?_) ?_
    · by_cases hv : v ≤ -1
      · dsimp only [F]
        rw [TauCeti.erealIndicator_of_mem (Set.mem_Iic.2 hv), sub_zero, innerₗ_apply_apply,
          RCLike.inner_apply, conj_trivial, EReal.coe_le_coe_iff]
        nlinarith
      · simp [F, hv]
    · have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) F (-1) y
      simpa [F, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial] using hsub
  have hgap : 0 < saddleGap K F G !₂[0, 1] 2 !₂[1, 0] 1 := by
    rw [saddleGap_apply, operatorLagrangian_apply, operatorLagrangian_apply,
      hFconj 1 (by norm_num), hFconj 2 (by norm_num)]
    have hG01 : G !₂[0, 1] = ((2 : ℝ) : EReal) := by
      dsimp only [G]
      rw [tiltedIndicator_of_mem c hx01_mem]
      simp [c, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    have hG10 : G !₂[1, 0] = ((1 : ℝ) : EReal) := by
      dsimp only [G]
      rw [tiltedIndicator_of_mem c hxstar_mem]
      simp [c, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    rw [hG01, hG10]
    simp only [K, fin2NegSumCLM_apply, RCLike.inner_apply, conj_trivial, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, EReal.toReal_coe]
    norm_num
  exact ⟨K, F, G, hF_prop, hF_conv, hF_lsc, hG_prop, hG_conv, hG_lsc, hsad, hnot0, hnot01, hgap⟩

/-- Concrete mixed extended-box tilted-indicator proximal witness on `EuclideanSpace ℝ (Fin 2)`
for bounds `[0, 4] × (-∞, 2]`, cost `c = (1, -1)`, step size `τ = 2`, and input `(-1, 3)`. -/
theorem proximalOp_tiltedIndicator_extendedBox_fin2_witness :
    VariationalAnalysis.proximalOp
      (tiltedIndicator (BoxProjection.extendedBox ![(0 : EReal), ⊥] ![(4 : EReal), (2 : EReal)])
        !₂[1, -1])
      (2 : ℝ≥0) !₂[-1, 3] = !₂[0, 2] := by
  have hbox : BoxProjection.IsExtendedBox ![(0 : EReal), ⊥] ![(4 : EReal), (2 : EReal)] := by
    intro i
    fin_cases i
    · exact ⟨by norm_cast; norm_num, EReal.coe_ne_top 0, EReal.coe_ne_bot 4⟩
    · exact ⟨bot_le, bot_ne_top, EReal.coe_ne_bot 2⟩
  rw [proximalOp_tiltedIndicator_extendedBox hbox !₂[1, -1] !₂[-1, 3] (by norm_num : (0 : ℝ≥0) < 2)]
  ext i
  fin_cases i
  · change BoxProjection.extendedScalarBoxProj ((0 : ℝ) : EReal) ((4 : ℝ) : EReal)
      (-1 - 2 * 1) = 0
    rw [BoxProjection.extendedScalarBoxProj_coe_coe]
    norm_num
  · change BoxProjection.extendedScalarBoxProj ⊥ ((2 : ℝ) : EReal) (3 - 2 * -1) = 2
    rw [BoxProjection.extendedScalarBoxProj_bot_coe]
    norm_num

/-- **Nontrivial scalar saddle-point witness** combining `|·|` and `x ↦ x ^ 2 / 2 - 2 * x` on
`ℝ`: `(1, 1)` is a saddle point while `(0, 0)` is not. -/
theorem exists_isSaddlePoint_abs_sq_real :
    ∃ (F G : ℝ → EReal),
      IsSaddlePoint (ContinuousLinearMap.id ℝ ℝ) F G 1 1 ∧
        ¬ IsSaddlePoint (ContinuousLinearMap.id ℝ ℝ) F G 0 0 := by
  let F : ℝ → EReal := fun y ↦ ((|y| : ℝ) : EReal)
  let G : ℝ → EReal := fun x ↦ ((x ^ 2 / 2 - 2 * x : ℝ) : EReal)
  have hF_prop : VariationalAnalysis.IsProperPotential F :=
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hF_conv : Convex ℝ {q : ℝ × ℝ | F q.1 ≤ q.2} := by
    have hc : ConvexOn ℝ Set.univ (fun y : ℝ ↦ |y|) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
      simp only [smul_eq_mul]
      exact (abs_add_le _ _).trans_eq (by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    convert hc.convex_epigraph using 1
    ext ⟨y, r⟩
    simp [F]
  have hF_lsc : LowerSemicontinuous F :=
    (continuous_coe_real_ereal.comp continuous_abs).lowerSemicontinuous
  refine ⟨F, G, ?_, ?_⟩
  · rw [isSaddlePoint_iff_mem_subdifferential_apply hF_prop hF_conv hF_lsc]
    refine ⟨?_, ?_⟩
    · rw [TauCeti.mem_subdifferential_coe_iff]
      intro x'
      simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, innerₗ_apply_apply,
        RCLike.inner_apply, conj_trivial]
      nlinarith [sq_nonneg (x' - 1)]
    · simp only [ContinuousLinearMap.id_apply]
      exact (mem_subdifferential_abs_iff 1 1).2
        ⟨fun _ ↦ rfl, fun h ↦ by linarith, fun h ↦ by linarith⟩
  · intro h
    rw [isSaddlePoint_iff_mem_subdifferential_apply hF_prop hF_conv hF_lsc] at h
    have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ ℝ)
      (fun x : ℝ ↦ x ^ 2 / 2 - 2 * x)).1 h.1 1
    simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, neg_zero,
      innerₗ_apply_apply, RCLike.inner_apply, conj_trivial] at hsub
    norm_num at hsub

/-- Negative witness showing that `tiltedIndicator` on the empty set fails to be proper. -/
theorem exists_not_isProperPotential_tiltedIndicator :
    ¬ VariationalAnalysis.IsProperPotential (tiltedIndicator (∅ : Set ℝ) 1) := by
  rw [isProperPotential_tiltedIndicator_iff]
  exact Set.not_nonempty_empty

/-- Negative witness separating subgradient membership for `|·|` on `ℝ`: `2 ∉ ∂|·|(0)` and
`0 ∉ ∂|·|(1)`. -/
theorem exists_not_mem_subdifferential_abs :
    (2 : ℝ) ∉ TauCeti.subdifferential (innerₗ ℝ) (fun z : ℝ ↦ ((|z| : ℝ) : EReal)) 0 ∧
      (0 : ℝ) ∉ TauCeti.subdifferential (innerₗ ℝ) (fun z : ℝ ↦ ((|z| : ℝ) : EReal)) 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hcc := ((mem_subdifferential_abs_iff 0 2).1 h).2.2 rfl
    norm_num at hcc
  · have heq := ((mem_subdifferential_abs_iff 1 0).1 h).1 zero_lt_one
    norm_num at heq

end Witnesses

end PrimalDualSplitting

end
