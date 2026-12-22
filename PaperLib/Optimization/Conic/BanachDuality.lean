module

public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Optimization.Conic.ReflexiveCone
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Geometry.Convex.Cone.Dual

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Banach-Space Inequality-Form Conic Linear Programming and Reflexive Slater Duality

This module develops inequality-form conic linear programming first over general real dual pairings
and then over real normed and reflexive Banach spaces:

1. **General dual-pair inequality-form conic LP**: for bilinear pairings `p₁ : X →ₗ[ℝ] W →ₗ[ℝ] ℝ`,
   `p₂ : Z →ₗ[ℝ] Y →ₗ[ℝ] ℝ`, adjoint maps `A : X →ₗ[ℝ] Z` and `A_adj : Y →ₗ[ℝ] W`
   (`∀ x y, p₂ (A x) y = p₁ x (A_adj y)`), and sets `C : Set X`, `K : Set Y`, we define
   `ProperCone.ineqPrimalFeasible`, `ProperCone.ineqDualFeasible`, `ProperCone.ineqPrimalOptVal`,
   `ProperCone.ineqDualOptVal`, `ProperCone.IsIneqPrimalOptimal`, and
   `ProperCone.IsIneqDualOptimal` via Mathlib's `PointedCone.dual`, plus convexity, `EReal`
   bounds, the duality gap identity, weak duality, and complementary slackness.
2. **Normed/Banach specialization and reflexive Slater strong duality**: specializing to
   `C : ProperCone ℝ X`, `K : ProperCone ℝ Y`, `A : X →L[ℝ] StrongDual ℝ Y`, and
   `A.flip` (`ContinuousLinearMap.flip`), we define `ProperCone.HasBanachPrimalSlater` and
   `ProperCone.HasBanachDualSlater`. When `Y` is reflexive, `C.HasBanachPrimalSlater K A b` and
   dual feasibility yield zero duality gap (`val(D) = val(P) ∈ ℝ`) and a nonempty, convex,
   closed, norm-bounded dual optimal set; symmetrically, when `X` is reflexive,
   `C.HasBanachDualSlater K A c` and primal feasibility yield zero duality gap and a nonempty,
   convex, closed, norm-bounded primal optimal set.
3. **Non-vacuity and sharpness witnesses**: concrete `EuclideanSpace ℝ (Fin 2)` witnesses for
   simultaneous primal/dual Slater duality and failure of Slater on a boundary-feasible program.

## Main declarations

- `ProperCone.ineqPrimalFeasible`, `ProperCone.ineqDualFeasible`, `ProperCone.ineqPrimalOptVal`,
  `ProperCone.ineqDualOptVal`, `ProperCone.IsIneqPrimalOptimal`, `ProperCone.IsIneqDualOptimal`.
- `ProperCone.ineq_duality_gap_eq`, `ProperCone.ineq_weak_duality_of_mem`,
  `ProperCone.ineqDualOptVal_le_ineqPrimalOptVal`,
  `ProperCone.isIneqPrimalOptimal_and_isIneqDualOptimal_and_eq_iff`.
- `ProperCone.HasBanachPrimalSlater`, `ProperCone.HasBanachDualSlater`.
- `ProperCone.HasBanachPrimalSlater.ineqDualOptVal_eq_ineqPrimalOptVal_and_exists_optimal`,
  `ProperCone.HasBanachDualSlater.ineqDualOptVal_eq_ineqPrimalOptVal_and_exists_optimal`.
- `ProperCone.hasBanachPrimalSlater_and_hasBanachDualSlater_nonnegOrthant`,
  `ProperCone.not_hasBanachPrimalSlater_rankOne_nonnegOrthant`.

## References

* Nikos Dimou, *On the Equivalence of Zero-Sum Games and Conic Programs*, arXiv:2302.03066
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace ProperCone

/-! ### General dual-pair inequality-form conic linear programs -/

section DualPairLP

variable {X W Z Y : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup Z] [Module ℝ Z] [AddCommGroup Y] [Module ℝ Y]

/-- Primal feasible set `{x ∈ C | A x - b ∈ PointedCone.dual p₂.flip K}` for an
inequality-form conic linear program over dual pairings. -/
def ineqPrimalFeasible (C : Set X) (K : Set Y) (p₂ : Z →ₗ[ℝ] Y →ₗ[ℝ] ℝ)
    (A : X →ₗ[ℝ] Z) (b : Z) : Set X :=
  {x : X | x ∈ C ∧ A x - b ∈ PointedCone.dual p₂.flip K}

lemma ineqPrimalFeasible_def (C : Set X) (K : Set Y) (p₂ : Z →ₗ[ℝ] Y →ₗ[ℝ] ℝ)
    (A : X →ₗ[ℝ] Z) (b : Z) :
    ineqPrimalFeasible C K p₂ A b =
      {x | x ∈ C ∧ A x - b ∈ PointedCone.dual p₂.flip K} := rfl

@[simp, grind =] lemma mem_ineqPrimalFeasible {C : Set X} {K : Set Y}
    {p₂ : Z →ₗ[ℝ] Y →ₗ[ℝ] ℝ} {A : X →ₗ[ℝ] Z} {b : Z} {x : X} :
    x ∈ ineqPrimalFeasible C K p₂ A b ↔
      x ∈ C ∧ A x - b ∈ PointedCone.dual p₂.flip K := .rfl

/-- Convexity of the inequality-form primal feasible set whenever `C` is convex. -/
theorem convex_ineqPrimalFeasible {C : Set X} (hC : Convex ℝ C) (K : Set Y)
    (p₂ : Z →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (A : X →ₗ[ℝ] Z) (b : Z) :
    Convex ℝ (ineqPrimalFeasible C K p₂ A b) := by
  rintro x₁ ⟨hx₁, hAx₁⟩ x₂ ⟨hx₂, hAx₂⟩ u v hu hv huv
  refine ⟨hC hx₁ hx₂ hu hv huv, ?_⟩
  have hcomb : A (u • x₁ + v • x₂) - b = u • (A x₁ - b) + v • (A x₂ - b) := by
    rw [map_add, map_smul, map_smul]
    conv_lhs => rw [← show (u + v) • b = b by rw [huv, one_smul]]
    module
  rw [hcomb]; exact (PointedCone.dual p₂.flip K).convex hAx₁ hAx₂ hu hv huv

/-- Dual feasible set `{y ∈ K | c - A_adj y ∈ PointedCone.dual p₁ C}` for an inequality-form
conic linear program over dual pairings. -/
def ineqDualFeasible (C : Set X) (K : Set Y) (p₁ : X →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (A_adj : Y →ₗ[ℝ] W) (c : W) : Set Y :=
  {y : Y | y ∈ K ∧ c - A_adj y ∈ PointedCone.dual p₁ C}

lemma ineqDualFeasible_def (C : Set X) (K : Set Y) (p₁ : X →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (A_adj : Y →ₗ[ℝ] W) (c : W) :
    ineqDualFeasible C K p₁ A_adj c =
      {y | y ∈ K ∧ c - A_adj y ∈ PointedCone.dual p₁ C} := rfl

@[simp, grind =] lemma mem_ineqDualFeasible {C : Set X} {K : Set Y}
    {p₁ : X →ₗ[ℝ] W →ₗ[ℝ] ℝ} {A_adj : Y →ₗ[ℝ] W} {c : W} {y : Y} :
    y ∈ ineqDualFeasible C K p₁ A_adj c ↔
      y ∈ K ∧ c - A_adj y ∈ PointedCone.dual p₁ C := .rfl

/-- Convexity of the inequality-form dual feasible set whenever `K` is convex. -/
theorem convex_ineqDualFeasible (C : Set X) {K : Set Y} (hK : Convex ℝ K)
    (p₁ : X →ₗ[ℝ] W →ₗ[ℝ] ℝ) (A_adj : Y →ₗ[ℝ] W) (c : W) :
    Convex ℝ (ineqDualFeasible C K p₁ A_adj c) := by
  rintro y₁ ⟨hy₁, hAy₁⟩ y₂ ⟨hy₂, hAy₂⟩ u v hu hv huv
  refine ⟨hK hy₁ hy₂ hu hv huv, ?_⟩
  have hcomb : c - A_adj (u • y₁ + v • y₂) = u • (c - A_adj y₁) + v • (c - A_adj y₂) := by
    rw [map_add, map_smul, map_smul]
    conv_lhs => rw [← show (u + v) • c = c by rw [huv, one_smul]]
    module
  rw [hcomb]; exact (PointedCone.dual p₁ C).convex hAy₁ hAy₂ hu hv huv

/-- Primal optimal value `inf_{x ∈ F(P)} p₁ x c` in `EReal` (`⊤` when `F(P)` is empty). -/
noncomputable def ineqPrimalOptVal (C : Set X) (K : Set Y) (p₁ : X →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (p₂ : Z →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (A : X →ₗ[ℝ] Z) (b : Z) (c : W) : EReal :=
  sInf ((fun x : X ↦ (p₁ x c : EReal)) '' ineqPrimalFeasible C K p₂ A b)

lemma ineqPrimalOptVal_def (C : Set X) (K : Set Y) (p₁ : X →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (p₂ : Z →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (A : X →ₗ[ℝ] Z) (b : Z) (c : W) :
    ineqPrimalOptVal C K p₁ p₂ A b c =
      sInf ((fun x : X ↦ (p₁ x c : EReal)) '' ineqPrimalFeasible C K p₂ A b) := rfl

/-- When the inequality-form primal feasible set is empty, its optimal value is `⊤`. -/
theorem ineqPrimalOptVal_eq_top_of_empty {C : Set X} {K : Set Y}
    {p₁ : X →ₗ[ℝ] W →ₗ[ℝ] ℝ} {p₂ : Z →ₗ[ℝ] Y →ₗ[ℝ] ℝ} {A : X →ₗ[ℝ] Z} {b : Z} {c : W}
    (h : ineqPrimalFeasible C K p₂ A b = ∅) :
    ineqPrimalOptVal C K p₁ p₂ A b c = ⊤ := by simp [ineqPrimalOptVal_def, h]

/-- Universal lower-bound characterization of `ProperCone.ineqPrimalOptVal` in `EReal`. -/
theorem le_ineqPrimalOptVal_iff {C : Set X} {K : Set Y} {p₁ : X →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    {p₂ : Z →ₗ[ℝ] Y →ₗ[ℝ] ℝ} {A : X →ₗ[ℝ] Z} {b : Z} {c : W} {v : EReal} :
    v ≤ ineqPrimalOptVal C K p₁ p₂ A b c ↔
      ∀ x ∈ ineqPrimalFeasible C K p₂ A b, v ≤ (p₁ x c : EReal) := by
  rw [ineqPrimalOptVal_def, le_sInf_iff, Set.forall_mem_image]

/-- Every primal feasible point upper-bounds `ProperCone.ineqPrimalOptVal`. -/
theorem ineqPrimalOptVal_le_of_mem {C : Set X} {K : Set Y} {p₁ : X →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    {p₂ : Z →ₗ[ℝ] Y →ₗ[ℝ] ℝ} {A : X →ₗ[ℝ] Z} {b : Z} {c : W} {x : X}
    (hx : x ∈ ineqPrimalFeasible C K p₂ A b) :
    ineqPrimalOptVal C K p₁ p₂ A b c ≤ (p₁ x c : EReal) := sInf_le ⟨x, hx, rfl⟩

/-- Nonemptiness of the inequality-form primal feasible set implies `ineqPrimalOptVal < ⊤`. -/
theorem ineqPrimalOptVal_lt_top_of_nonempty {C : Set X} {K : Set Y}
    {p₁ : X →ₗ[ℝ] W →ₗ[ℝ] ℝ} {p₂ : Z →ₗ[ℝ] Y →ₗ[ℝ] ℝ} {A : X →ₗ[ℝ] Z} {b : Z} {c : W}
    (hP : (ineqPrimalFeasible C K p₂ A b).Nonempty) :
    ineqPrimalOptVal C K p₁ p₂ A b c < ⊤ :=
  let ⟨x, hx⟩ := hP; (ineqPrimalOptVal_le_of_mem hx).trans_lt (EReal.coe_lt_top (p₁ x c))

/-- Dual optimal value `sup_{y ∈ F(D)} p₂ b y` in `EReal` (`⊥` when `F(D)` is empty). -/
noncomputable def ineqDualOptVal (C : Set X) (K : Set Y) (p₁ : X →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (p₂ : Z →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (A_adj : Y →ₗ[ℝ] W) (b : Z) (c : W) : EReal :=
  sSup ((fun y : Y ↦ (p₂ b y : EReal)) '' ineqDualFeasible C K p₁ A_adj c)

lemma ineqDualOptVal_def (C : Set X) (K : Set Y) (p₁ : X →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (p₂ : Z →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (A_adj : Y →ₗ[ℝ] W) (b : Z) (c : W) :
    ineqDualOptVal C K p₁ p₂ A_adj b c =
      sSup ((fun y : Y ↦ (p₂ b y : EReal)) '' ineqDualFeasible C K p₁ A_adj c) := rfl

/-- When the inequality-form dual feasible set is empty, its optimal value is `⊥`. -/
theorem ineqDualOptVal_eq_bot_of_empty {C : Set X} {K : Set Y}
    {p₁ : X →ₗ[ℝ] W →ₗ[ℝ] ℝ} {p₂ : Z →ₗ[ℝ] Y →ₗ[ℝ] ℝ} {A_adj : Y →ₗ[ℝ] W} {b : Z} {c : W}
    (h : ineqDualFeasible C K p₁ A_adj c = ∅) :
    ineqDualOptVal C K p₁ p₂ A_adj b c = ⊥ := by simp [ineqDualOptVal_def, h]

/-- Universal upper-bound characterization of `ProperCone.ineqDualOptVal` in `EReal`. -/
theorem ineqDualOptVal_le_iff {C : Set X} {K : Set Y} {p₁ : X →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    {p₂ : Z →ₗ[ℝ] Y →ₗ[ℝ] ℝ} {A_adj : Y →ₗ[ℝ] W} {b : Z} {c : W} {v : EReal} :
    ineqDualOptVal C K p₁ p₂ A_adj b c ≤ v ↔
      ∀ y ∈ ineqDualFeasible C K p₁ A_adj c, (p₂ b y : EReal) ≤ v := by
  rw [ineqDualOptVal_def, sSup_le_iff, Set.forall_mem_image]

/-- Every dual feasible point lower-bounds `ProperCone.ineqDualOptVal`. -/
theorem le_ineqDualOptVal_of_mem {C : Set X} {K : Set Y} {p₁ : X →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    {p₂ : Z →ₗ[ℝ] Y →ₗ[ℝ] ℝ} {A_adj : Y →ₗ[ℝ] W} {b : Z} {c : W} {y : Y}
    (hy : y ∈ ineqDualFeasible C K p₁ A_adj c) :
    (p₂ b y : EReal) ≤ ineqDualOptVal C K p₁ p₂ A_adj b c := le_sSup ⟨y, hy, rfl⟩

/-- Nonemptiness of the inequality-form dual feasible set implies `⊥ < ineqDualOptVal`. -/
theorem bot_lt_ineqDualOptVal_of_nonempty {C : Set X} {K : Set Y}
    {p₁ : X →ₗ[ℝ] W →ₗ[ℝ] ℝ} {p₂ : Z →ₗ[ℝ] Y →ₗ[ℝ] ℝ} {A_adj : Y →ₗ[ℝ] W} {b : Z} {c : W}
    (hD : (ineqDualFeasible C K p₁ A_adj c).Nonempty) :
    ⊥ < ineqDualOptVal C K p₁ p₂ A_adj b c :=
  let ⟨y, hy⟩ := hD; (EReal.bot_lt_coe (p₂ b y)).trans_le (le_ineqDualOptVal_of_mem hy)

/-- Primal optimality predicate for inequality-form dual-pair conic LP: `x` is primal feasible
and minimizes `p₁ · c` over `ineqPrimalFeasible C K p₂ A b`. -/
def IsIneqPrimalOptimal (C : Set X) (K : Set Y) (p₁ : X →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (p₂ : Z →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (A : X →ₗ[ℝ] Z) (b : Z) (c : W) (x : X) : Prop :=
  x ∈ ineqPrimalFeasible C K p₂ A b ∧
    ∀ x' ∈ ineqPrimalFeasible C K p₂ A b, p₁ x c ≤ p₁ x' c

lemma isIneqPrimalOptimal_def (C : Set X) (K : Set Y) (p₁ : X →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (p₂ : Z →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (A : X →ₗ[ℝ] Z) (b : Z) (c : W) (x : X) :
    IsIneqPrimalOptimal C K p₁ p₂ A b c x =
      (x ∈ ineqPrimalFeasible C K p₂ A b ∧
        ∀ x' ∈ ineqPrimalFeasible C K p₂ A b, p₁ x c ≤ p₁ x' c) := rfl

@[simp, grind =] lemma isIneqPrimalOptimal_iff {C : Set X} {K : Set Y}
    {p₁ : X →ₗ[ℝ] W →ₗ[ℝ] ℝ} {p₂ : Z →ₗ[ℝ] Y →ₗ[ℝ] ℝ}
    {A : X →ₗ[ℝ] Z} {b : Z} {c : W} {x : X} :
    IsIneqPrimalOptimal C K p₁ p₂ A b c x ↔
      x ∈ ineqPrimalFeasible C K p₂ A b ∧
        ∀ x' ∈ ineqPrimalFeasible C K p₂ A b, p₁ x c ≤ p₁ x' c := .rfl

/-- Characterization of inequality-form primal optimality by attainment of `ineqPrimalOptVal`. -/
theorem isIneqPrimalOptimal_iff_ineqPrimalOptVal_eq {C : Set X} {K : Set Y}
    {p₁ : X →ₗ[ℝ] W →ₗ[ℝ] ℝ} {p₂ : Z →ₗ[ℝ] Y →ₗ[ℝ] ℝ}
    {A : X →ₗ[ℝ] Z} {b : Z} {c : W} {x : X} :
    IsIneqPrimalOptimal C K p₁ p₂ A b c x ↔
      x ∈ ineqPrimalFeasible C K p₂ A b ∧
        ineqPrimalOptVal C K p₁ p₂ A b c = (p₁ x c : EReal) := by
  rw [isIneqPrimalOptimal_iff]
  refine ⟨fun ⟨hx, hle⟩ ↦ ⟨hx, le_antisymm (ineqPrimalOptVal_le_of_mem hx)
    (le_ineqPrimalOptVal_iff.mpr fun x' hx' ↦ EReal.coe_le_coe_iff.mpr (hle x' hx'))⟩,
    fun ⟨hx, heq⟩ ↦ ⟨hx, fun x' hx' ↦
      EReal.coe_le_coe_iff.mp (heq ▸ ineqPrimalOptVal_le_of_mem hx')⟩⟩

/-- Convexity of the inequality-form primal optimal set whenever `C` is convex. -/
theorem convex_isIneqPrimalOptimal {C : Set X} (hC : Convex ℝ C) (K : Set Y)
    (p₁ : X →ₗ[ℝ] W →ₗ[ℝ] ℝ) (p₂ : Z →ₗ[ℝ] Y →ₗ[ℝ] ℝ)
    (A : X →ₗ[ℝ] Z) (b : Z) (c : W) :
    Convex ℝ {x : X | IsIneqPrimalOptimal C K p₁ p₂ A b c x} := by
  rintro x₁ hx₁ x₂ hx₂ u v hu hv huv
  refine ⟨convex_ineqPrimalFeasible hC K p₂ A b hx₁.1 hx₂.1 hu hv huv, fun x' hx' ↦ ?_⟩
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  calc u * p₁ x₁ c + v * p₁ x₂ c
      ≤ u * p₁ x' c + v * p₁ x' c := add_le_add
        (mul_le_mul_of_nonneg_left (hx₁.2 x' hx') hu)
        (mul_le_mul_of_nonneg_left (hx₂.2 x' hx') hv)
    _ = p₁ x' c := by rw [← add_mul, huv, one_mul]

/-- Dual optimality predicate for inequality-form dual-pair conic LP: `y` is dual feasible
and maximizes `p₂ b ·` over `ineqDualFeasible C K p₁ A_adj c`. -/
def IsIneqDualOptimal (C : Set X) (K : Set Y) (p₁ : X →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (p₂ : Z →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (A_adj : Y →ₗ[ℝ] W) (b : Z) (c : W) (y : Y) : Prop :=
  y ∈ ineqDualFeasible C K p₁ A_adj c ∧
    ∀ y' ∈ ineqDualFeasible C K p₁ A_adj c, p₂ b y' ≤ p₂ b y

lemma isIneqDualOptimal_def (C : Set X) (K : Set Y) (p₁ : X →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (p₂ : Z →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (A_adj : Y →ₗ[ℝ] W) (b : Z) (c : W) (y : Y) :
    IsIneqDualOptimal C K p₁ p₂ A_adj b c y =
      (y ∈ ineqDualFeasible C K p₁ A_adj c ∧
        ∀ y' ∈ ineqDualFeasible C K p₁ A_adj c, p₂ b y' ≤ p₂ b y) := rfl

@[simp, grind =] lemma isIneqDualOptimal_iff {C : Set X} {K : Set Y}
    {p₁ : X →ₗ[ℝ] W →ₗ[ℝ] ℝ} {p₂ : Z →ₗ[ℝ] Y →ₗ[ℝ] ℝ}
    {A_adj : Y →ₗ[ℝ] W} {b : Z} {c : W} {y : Y} :
    IsIneqDualOptimal C K p₁ p₂ A_adj b c y ↔
      y ∈ ineqDualFeasible C K p₁ A_adj c ∧
        ∀ y' ∈ ineqDualFeasible C K p₁ A_adj c, p₂ b y' ≤ p₂ b y := .rfl

/-- Characterization of inequality-form dual optimality by attainment of `ineqDualOptVal`. -/
theorem isIneqDualOptimal_iff_ineqDualOptVal_eq {C : Set X} {K : Set Y}
    {p₁ : X →ₗ[ℝ] W →ₗ[ℝ] ℝ} {p₂ : Z →ₗ[ℝ] Y →ₗ[ℝ] ℝ}
    {A_adj : Y →ₗ[ℝ] W} {b : Z} {c : W} {y : Y} :
    IsIneqDualOptimal C K p₁ p₂ A_adj b c y ↔
      y ∈ ineqDualFeasible C K p₁ A_adj c ∧
        ineqDualOptVal C K p₁ p₂ A_adj b c = (p₂ b y : EReal) := by
  rw [isIneqDualOptimal_iff]
  refine ⟨fun ⟨hy, hle⟩ ↦ ⟨hy, le_antisymm
    (ineqDualOptVal_le_iff.mpr fun y' hy' ↦ EReal.coe_le_coe_iff.mpr (hle y' hy'))
    (le_ineqDualOptVal_of_mem hy)⟩,
    fun ⟨hy, heq⟩ ↦ ⟨hy, fun y' hy' ↦
      EReal.coe_le_coe_iff.mp (heq ▸ le_ineqDualOptVal_of_mem hy')⟩⟩

/-- Convexity of the inequality-form dual optimal set whenever `K` is convex. -/
theorem convex_isIneqDualOptimal (C : Set X) {K : Set Y} (hK : Convex ℝ K)
    (p₁ : X →ₗ[ℝ] W →ₗ[ℝ] ℝ) (p₂ : Z →ₗ[ℝ] Y →ₗ[ℝ] ℝ)
    (A_adj : Y →ₗ[ℝ] W) (b : Z) (c : W) :
    Convex ℝ {y : Y | IsIneqDualOptimal C K p₁ p₂ A_adj b c y} := by
  rintro y₁ hy₁ y₂ hy₂ u v hu hv huv
  refine ⟨convex_ineqDualFeasible C hK p₁ A_adj c hy₁.1 hy₂.1 hu hv huv, fun y' hy' ↦ ?_⟩
  simp only [map_add, map_smul, smul_eq_mul]
  calc p₂ b y' = u * p₂ b y' + v * p₂ b y' := by rw [← add_mul, huv, one_mul]
    _ ≤ u * p₂ b y₁ + v * p₂ b y₂ := add_le_add
        (mul_le_mul_of_nonneg_left (hy₁.2 y' hy') hu)
        (mul_le_mul_of_nonneg_left (hy₂.2 y' hy') hv)

/-- Exact inequality-form duality gap identity: for any `x : X` and `y : Y`,
`p₁ x c - p₂ b y = p₂ (A x - b) y + p₁ x (c - A_adj y)`. -/
theorem ineq_duality_gap_eq {p₁ : X →ₗ[ℝ] W →ₗ[ℝ] ℝ} {p₂ : Z →ₗ[ℝ] Y →ₗ[ℝ] ℝ}
    {A : X →ₗ[ℝ] Z} {A_adj : Y →ₗ[ℝ] W}
    (hadj : ∀ x y, p₂ (A x) y = p₁ x (A_adj y)) (b : Z) (c : W) (x : X) (y : Y) :
    p₁ x c - p₂ b y = p₂ (A x - b) y + p₁ x (c - A_adj y) := by
  rw [map_sub, LinearMap.sub_apply, (p₁ x).map_sub, hadj x y]; ring

/-- Pointwise weak duality for inequality-form conic LP: `p₂ b y ≤ p₁ x c` for all primal
feasible `x` and dual feasible `y`. -/
theorem ineq_weak_duality_of_mem {C : Set X} {K : Set Y} {p₁ : X →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    {p₂ : Z →ₗ[ℝ] Y →ₗ[ℝ] ℝ} {A : X →ₗ[ℝ] Z} {A_adj : Y →ₗ[ℝ] W}
    (hadj : ∀ x y, p₂ (A x) y = p₁ x (A_adj y)) {b : Z} {c : W} {x : X} {y : Y}
    (hx : x ∈ ineqPrimalFeasible C K p₂ A b) (hy : y ∈ ineqDualFeasible C K p₁ A_adj c) :
    p₂ b y ≤ p₁ x c := by
  have hp : 0 ≤ p₂ (A x - b) y := hx.2 hy.1
  have hd : 0 ≤ p₁ x (c - A_adj y) := hy.2 hx.1
  linarith [ineq_duality_gap_eq hadj b c x y]

/-- Unconditional weak duality in `EReal`: `ineqDualOptVal ≤ ineqPrimalOptVal`. -/
theorem ineqDualOptVal_le_ineqPrimalOptVal (C : Set X) (K : Set Y)
    {p₁ : X →ₗ[ℝ] W →ₗ[ℝ] ℝ} {p₂ : Z →ₗ[ℝ] Y →ₗ[ℝ] ℝ}
    {A : X →ₗ[ℝ] Z} {A_adj : Y →ₗ[ℝ] W}
    (hadj : ∀ x y, p₂ (A x) y = p₁ x (A_adj y)) (b : Z) (c : W) :
    ineqDualOptVal C K p₁ p₂ A_adj b c ≤ ineqPrimalOptVal C K p₁ p₂ A b c :=
  ineqDualOptVal_le_iff.mpr fun _ hy ↦ le_ineqPrimalOptVal_iff.mpr fun _ hx ↦
    EReal.coe_le_coe_iff.mpr (ineq_weak_duality_of_mem hadj hx hy)

/-- Primal feasibility upper-bounds `ineqDualOptVal` away from `⊤`. -/
theorem ineqDualOptVal_lt_top_of_ineqPrimalFeasible_nonempty {C : Set X} {K : Set Y}
    {p₁ : X →ₗ[ℝ] W →ₗ[ℝ] ℝ} {p₂ : Z →ₗ[ℝ] Y →ₗ[ℝ] ℝ}
    {A : X →ₗ[ℝ] Z} {A_adj : Y →ₗ[ℝ] W}
    (hadj : ∀ x y, p₂ (A x) y = p₁ x (A_adj y)) {b : Z} {c : W}
    (hP : (ineqPrimalFeasible C K p₂ A b).Nonempty) :
    ineqDualOptVal C K p₁ p₂ A_adj b c < ⊤ :=
  (ineqDualOptVal_le_ineqPrimalOptVal C K hadj b c).trans_lt
    (ineqPrimalOptVal_lt_top_of_nonempty hP)

/-- Dual feasibility lower-bounds `ineqPrimalOptVal` away from `⊥`. -/
theorem bot_lt_ineqPrimalOptVal_of_ineqDualFeasible_nonempty {C : Set X} {K : Set Y}
    {p₁ : X →ₗ[ℝ] W →ₗ[ℝ] ℝ} {p₂ : Z →ₗ[ℝ] Y →ₗ[ℝ] ℝ}
    {A : X →ₗ[ℝ] Z} {A_adj : Y →ₗ[ℝ] W}
    (hadj : ∀ x y, p₂ (A x) y = p₁ x (A_adj y)) {b : Z} {c : W}
    (hD : (ineqDualFeasible C K p₁ A_adj c).Nonempty) :
    ⊥ < ineqPrimalOptVal C K p₁ p₂ A b c :=
  (bot_lt_ineqDualOptVal_of_nonempty hD).trans_le
    (ineqDualOptVal_le_ineqPrimalOptVal C K hadj b c)

/-- **Complementary slackness for inequality-form conic LP**: `x` is primal optimal, `y` is
dual optimal, and zero duality gap holds if and only if `x` is primal feasible, `y` is dual
feasible, and both complementary slackness pairings vanish. -/
theorem isIneqPrimalOptimal_and_isIneqDualOptimal_and_eq_iff {C : Set X} {K : Set Y}
    {p₁ : X →ₗ[ℝ] W →ₗ[ℝ] ℝ} {p₂ : Z →ₗ[ℝ] Y →ₗ[ℝ] ℝ}
    {A : X →ₗ[ℝ] Z} {A_adj : Y →ₗ[ℝ] W}
    (hadj : ∀ x y, p₂ (A x) y = p₁ x (A_adj y)) {b : Z} {c : W} {x : X} {y : Y} :
    (IsIneqPrimalOptimal C K p₁ p₂ A b c x ∧ IsIneqDualOptimal C K p₁ p₂ A_adj b c y ∧
        ineqPrimalOptVal C K p₁ p₂ A b c = ineqDualOptVal C K p₁ p₂ A_adj b c) ↔
      (x ∈ ineqPrimalFeasible C K p₂ A b ∧ y ∈ ineqDualFeasible C K p₁ A_adj c ∧
        p₂ (A x - b) y = 0 ∧ p₁ x (c - A_adj y) = 0) := by
  refine ⟨fun ⟨hxOpt, hyOpt, heq⟩ ↦ ?_, fun ⟨hx, hy, hcs₁, hcs₂⟩ ↦ ?_⟩
  · obtain ⟨hx, hp⟩ := isIneqPrimalOptimal_iff_ineqPrimalOptVal_eq.mp hxOpt
    obtain ⟨hy, hd⟩ := isIneqDualOptimal_iff_ineqDualOptVal_eq.mp hyOpt
    have hval : p₁ x c = p₂ b y := EReal.coe_eq_coe_iff.mp (hp.symm.trans (heq.trans hd))
    have hgap : p₂ (A x - b) y + p₁ x (c - A_adj y) = 0 := by
      rw [← ineq_duality_gap_eq hadj b c x y, hval, sub_self]
    have h1 : 0 ≤ p₂ (A x - b) y := hx.2 hy.1
    have h2 : 0 ≤ p₁ x (c - A_adj y) := hy.2 hx.1
    exact ⟨hx, hy, by linarith, by linarith⟩
  · have hval : p₁ x c = p₂ b y := by
      have hgap := ineq_duality_gap_eq hadj b c x y
      rw [hcs₁, hcs₂, add_zero] at hgap; exact sub_eq_zero.mp hgap
    have hxOpt : IsIneqPrimalOptimal C K p₁ p₂ A b c x :=
      ⟨hx, fun x' hx' ↦ hval ▸ ineq_weak_duality_of_mem hadj hx' hy⟩
    have hyOpt : IsIneqDualOptimal C K p₁ p₂ A_adj b c y :=
      ⟨hy, fun y' hy' ↦ hval.symm ▸ ineq_weak_duality_of_mem hadj hx hy'⟩
    exact ⟨hxOpt, hyOpt, (isIneqPrimalOptimal_iff_ineqPrimalOptVal_eq.mp hxOpt).2.trans
      ((congrArg (fun r : ℝ ↦ (r : EReal)) hval).trans
        (isIneqDualOptimal_iff_ineqDualOptVal_eq.mp hyOpt).2.symm)⟩

end DualPairLP

/-! ### Banach-space adjoint, dual bridges, and Slater strong duality -/

section BanachBridge

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

theorem mem_pointedCone_dual_topDualPairing_flip_iff {K : ProperCone ℝ E}
    {f : StrongDual ℝ E} :
    f ∈ PointedCone.dual (topDualPairing ℝ E).flip (K : Set E) ↔ f ∈ K.strongDual := .rfl

end BanachBridge

section BanachSlaterDefs

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Closedness of the inequality-form primal feasible set in normed spaces. -/
theorem isClosed_ineqPrimalFeasible (C : ProperCone ℝ X) (K : ProperCone ℝ Y)
    (A : X →L[ℝ] StrongDual ℝ Y) (b : StrongDual ℝ Y) :
    IsClosed (ineqPrimalFeasible (C : Set X) (K : Set Y)
      (topDualPairing ℝ Y) A.toLinearMap b) :=
  C.isClosed.inter (K.strongDual.isClosed.preimage (A.continuous.sub continuous_const))

/-- Closedness of the inequality-form dual feasible set in normed spaces. -/
theorem isClosed_ineqDualFeasible (C : ProperCone ℝ X) (K : ProperCone ℝ Y)
    (A : X →L[ℝ] StrongDual ℝ Y) (c : StrongDual ℝ X) :
    IsClosed (ineqDualFeasible (C : Set X) (K : Set Y)
      (topDualPairing ℝ X).flip A.flip.toLinearMap c) :=
  K.isClosed.inter
    (C.strongDual.isClosed.preimage (continuous_const.sub A.flip.continuous))

/-- Closedness of the inequality-form primal optimal set in normed spaces. -/
theorem isClosed_isIneqPrimalOptimal (C : ProperCone ℝ X) (K : ProperCone ℝ Y)
    (A : X →L[ℝ] StrongDual ℝ Y) (b : StrongDual ℝ Y) (c : StrongDual ℝ X) :
    IsClosed {x : X | IsIneqPrimalOptimal (C : Set X) (K : Set Y)
      (topDualPairing ℝ X).flip (topDualPairing ℝ Y) A.toLinearMap b c x} := by
  set S := {x : X | IsIneqPrimalOptimal (C : Set X) (K : Set Y)
    (topDualPairing ℝ X).flip (topDualPairing ℝ Y) A.toLinearMap b c x}
  rcases S.eq_empty_or_nonempty with hS | ⟨x₀, hx₀⟩
  · simp [S, hS]
  · have hEq : S = ineqPrimalFeasible (C : Set X) (K : Set Y)
        (topDualPairing ℝ Y) A.toLinearMap b ∩ {x : X | c x = c x₀} := by
      ext x; simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff,
        isIneqPrimalOptimal_iff_ineqPrimalOptVal_eq,
        (isIneqPrimalOptimal_iff_ineqPrimalOptVal_eq.mp hx₀).2]
      exact and_congr_right fun _ ↦
        ⟨fun h ↦ EReal.coe_eq_coe_iff.mp h.symm, fun h ↦ by simp [h]⟩
    rw [hEq]
    exact (isClosed_ineqPrimalFeasible C K A b).inter (isClosed_eq c.continuous continuous_const)

/-- Closedness of the inequality-form dual optimal set in normed spaces. -/
theorem isClosed_isIneqDualOptimal (C : ProperCone ℝ X) (K : ProperCone ℝ Y)
    (A : X →L[ℝ] StrongDual ℝ Y) (b : StrongDual ℝ Y) (c : StrongDual ℝ X) :
    IsClosed {y : Y | IsIneqDualOptimal (C : Set X) (K : Set Y)
      (topDualPairing ℝ X).flip (topDualPairing ℝ Y) A.flip.toLinearMap b c y} := by
  set S := {y : Y | IsIneqDualOptimal (C : Set X) (K : Set Y)
    (topDualPairing ℝ X).flip (topDualPairing ℝ Y) A.flip.toLinearMap b c y}
  rcases S.eq_empty_or_nonempty with hS | ⟨y₀, hy₀⟩
  · simp [S, hS]
  · have hEq : S = ineqDualFeasible (C : Set X) (K : Set Y)
        (topDualPairing ℝ X).flip A.flip.toLinearMap c ∩ {y : Y | b y = b y₀} := by
      ext y; simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff,
        isIneqDualOptimal_iff_ineqDualOptVal_eq,
        (isIneqDualOptimal_iff_ineqDualOptVal_eq.mp hy₀).2]
      exact and_congr_right fun _ ↦
        ⟨fun h ↦ EReal.coe_eq_coe_iff.mp h.symm, fun h ↦ by simp [h]⟩
    rw [hEq]
    exact (isClosed_ineqDualFeasible C K A c).inter (isClosed_eq b.continuous continuous_const)

/-- The *Banach primal Slater condition* holds for `(C, K, A, b)` if there exists `x₀ ∈ C` such
that `A x₀ - b` lies in the norm interior of `K.strongDual`. -/
def HasBanachPrimalSlater (C : ProperCone ℝ X) (K : ProperCone ℝ Y)
    (A : X →L[ℝ] StrongDual ℝ Y) (b : StrongDual ℝ Y) : Prop :=
  ∃ x₀ ∈ C, A x₀ - b ∈ interior (K.strongDual : Set (StrongDual ℝ Y))

lemma hasBanachPrimalSlater_def (C : ProperCone ℝ X) (K : ProperCone ℝ Y)
    (A : X →L[ℝ] StrongDual ℝ Y) (b : StrongDual ℝ Y) :
    C.HasBanachPrimalSlater K A b =
      (∃ x₀ ∈ C, A x₀ - b ∈ interior (K.strongDual : Set (StrongDual ℝ Y))) := rfl

@[simp, grind =] lemma hasBanachPrimalSlater_iff {C : ProperCone ℝ X} {K : ProperCone ℝ Y}
    {A : X →L[ℝ] StrongDual ℝ Y} {b : StrongDual ℝ Y} :
    C.HasBanachPrimalSlater K A b ↔
      ∃ x₀ ∈ C, A x₀ - b ∈ interior (K.strongDual : Set (StrongDual ℝ Y)) := .rfl

/-- Banach primal Slater strict feasibility implies nonemptiness of the primal feasible set. -/
theorem HasBanachPrimalSlater.ineqPrimalFeasible_nonempty {C : ProperCone ℝ X}
    {K : ProperCone ℝ Y} {A : X →L[ℝ] StrongDual ℝ Y} {b : StrongDual ℝ Y}
    (h : C.HasBanachPrimalSlater K A b) :
    (ineqPrimalFeasible (C : Set X) (K : Set Y)
      (topDualPairing ℝ Y) A.toLinearMap b).Nonempty :=
  let ⟨x₀, hx₀, hx₀_int⟩ := h
  ⟨x₀, hx₀, mem_pointedCone_dual_topDualPairing_flip_iff.mpr (interior_subset hx₀_int)⟩

/-- The *Banach dual Slater condition* holds for `(C, K, A, c)` if there exists `y₀ ∈ K` such
that `c - A.flip y₀` lies in the norm interior of `C.strongDual`. -/
def HasBanachDualSlater (C : ProperCone ℝ X) (K : ProperCone ℝ Y)
    (A : X →L[ℝ] StrongDual ℝ Y) (c : StrongDual ℝ X) : Prop :=
  ∃ y₀ ∈ K, c - A.flip y₀ ∈ interior (C.strongDual : Set (StrongDual ℝ X))

lemma hasBanachDualSlater_def (C : ProperCone ℝ X) (K : ProperCone ℝ Y)
    (A : X →L[ℝ] StrongDual ℝ Y) (c : StrongDual ℝ X) :
    C.HasBanachDualSlater K A c =
      (∃ y₀ ∈ K,
        c - A.flip y₀ ∈ interior (C.strongDual : Set (StrongDual ℝ X))) := rfl

@[simp, grind =] lemma hasBanachDualSlater_iff {C : ProperCone ℝ X} {K : ProperCone ℝ Y}
    {A : X →L[ℝ] StrongDual ℝ Y} {c : StrongDual ℝ X} :
    C.HasBanachDualSlater K A c ↔
      ∃ y₀ ∈ K,
        c - A.flip y₀ ∈ interior (C.strongDual : Set (StrongDual ℝ X)) := .rfl

/-- Banach dual Slater strict feasibility implies nonemptiness of the dual feasible set. -/
theorem HasBanachDualSlater.ineqDualFeasible_nonempty {C : ProperCone ℝ X}
    {K : ProperCone ℝ Y} {A : X →L[ℝ] StrongDual ℝ Y} {c : StrongDual ℝ X}
    (h : C.HasBanachDualSlater K A c) :
    (ineqDualFeasible (C : Set X) (K : Set Y)
      (topDualPairing ℝ X).flip A.flip.toLinearMap c).Nonempty :=
  let ⟨y₀, hy₀, hy₀_int⟩ := h
  ⟨y₀, hy₀, mem_pointedCone_dual_topDualPairing_flip_iff.mpr (interior_subset hy₀_int)⟩

end BanachSlaterDefs

/-! ### Reflexive Banach Slater strong duality theorems -/

section ReflexiveSlater

private lemma nonneg_of_forall_pos_mul_add_pos {a B : ℝ}
    (h : ∀ m : ℝ, 0 < m → 0 < m * a + B) : 0 ≤ a := by
  by_contra ha; push Not at ha
  have hlt := h ((|B| + 1) / (-a)) (div_pos (by positivity) (neg_pos.mpr ha))
  rw [show (|B| + 1) / (-a) * a = -(|B| + 1) by have := ha.ne; field_simp] at hlt
  linarith [le_abs_self B]

private lemma nonneg_of_forall_pos_add_mul_nonneg {a B : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → 0 ≤ a + ε * B) : 0 ≤ a := by
  by_contra ha; push Not at ha
  have hε : 0 < (-a / 2) / (|B| + 1) := div_pos (by linarith) (by positivity)
  have hle0 := h _ hε
  have hle : ((-a / 2) / (|B| + 1)) * B ≤ ((-a / 2) / (|B| + 1)) * |B| :=
    mul_le_mul_of_nonneg_left (le_abs_self B) hε.le
  have hcancel : ((-a / 2) / (|B| + 1)) * (|B| + 1) = -a / 2 := div_mul_cancel₀ _ (by positivity)
  nlinarith [abs_nonneg B]

private lemma neg_sInf_image_neg_ereal {S : Set EReal} : -sInf (Neg.neg '' S) = sSup S := by
  refine le_antisymm ?_ (sSup_le fun x hx ↦
    by rw [← EReal.neg_le_neg_iff, neg_neg]; exact sInf_le ⟨x, hx, rfl⟩)
  rw [← EReal.neg_le_neg_iff, neg_neg]
  exact le_sInf fun _ ⟨x, hx, hx'⟩ ↦ hx' ▸ EReal.neg_le_neg_iff.mpr (le_sSup hx)

private lemma neg_sSup_image_neg_ereal {S : Set EReal} : -sSup (Neg.neg '' S) = sInf S := by
  refine le_antisymm (le_sInf fun x hx ↦
    by rw [← EReal.neg_le_neg_iff, neg_neg]; exact le_sSup ⟨x, hx, rfl⟩) ?_
  rw [← EReal.neg_le_neg_iff, neg_neg]
  exact sSup_le fun _ ⟨x, hx, hx'⟩ ↦ hx' ▸ EReal.neg_le_neg_iff.mpr (sInf_le hx)

private lemma banachPrimalSlater_sep_dualFeasible {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : ProperCone ℝ X} {K : ProperCone ℝ Y} {A : X →L[ℝ] StrongDual ℝ Y}
    {b : StrongDual ℝ Y} {c : StrongDual ℝ X}
    (hrefl : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ Y)) {x₀ : X}
    (hx₀C : x₀ ∈ C) (hx₀_int : A x₀ - b ∈ interior (K.strongDual : Set (StrongDual ℝ Y)))
    {v : ℝ} (hv_le : ∀ x ∈ ineqPrimalFeasible (C : Set X) (K : Set Y)
      (topDualPairing ℝ Y) A.toLinearMap b, v ≤ c x) :
    ∃ ystar ∈ ineqDualFeasible (C : Set X) (K : Set Y)
      (topDualPairing ℝ X).flip A.flip.toLinearMap c, v ≤ b ystar := by
  let Ω : Set (StrongDual ℝ Y × ℝ) :=
    {p | ∃ x ∈ C, ∃ k ∈ interior (K.strongDual : Set (StrongDual ℝ Y)),
      ∃ t : ℝ, 0 < t ∧ p = (A x - b - k, c x + t - v)}
  have hΩ_open : IsOpen Ω := by
    have hEq : Ω = ⋃ x ∈ (C : Set X),
        ((fun u : StrongDual ℝ Y ↦ A x - b - u) ⁻¹'
          interior (K.strongDual : Set (StrongDual ℝ Y))) ×ˢ Set.Ioi (c x - v) := by
      ext p; simp only [Ω, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod,
        Set.mem_preimage, Set.mem_Ioi]
      exact ⟨fun ⟨x, hxC, k, hk, t, ht, hp⟩ ↦ ⟨x, hxC, by simpa [hp] using hk,
          by have := congrArg Prod.snd hp; dsimp at this; linarith⟩,
        fun ⟨x, hxC, hk, ht⟩ ↦ ⟨x, hxC, A x - b - p.1, hk, p.2 - (c x - v), sub_pos.mpr ht,
          Prod.ext (by simp) (by ring)⟩⟩
    rw [hEq]
    exact isOpen_biUnion fun x _ ↦
      (isOpen_interior.preimage (continuous_const.sub continuous_id)).prod isOpen_Ioi
  have hΩ_conv : Convex ℝ Ω := by
    rintro _ ⟨x₁, hx₁, k₁, hk₁, t₁, ht₁, rfl⟩
      _ ⟨x₂, hx₂, k₂, hk₂, t₂, ht₂, rfl⟩ α β hα hβ hαβ
    have ht : 0 < α * t₁ + β * t₂ := by
      rcases eq_or_lt_of_le hα with rfl | hα'
      · rw [zero_add] at hαβ; subst hαβ; linarith
      · exact add_pos_of_pos_of_nonneg (mul_pos hα' ht₁) (mul_nonneg hβ ht₂.le)
    refine ⟨α • x₁ + β • x₂, C.convex hx₁ hx₂ hα hβ hαβ,
      α • k₁ + β • k₂, K.strongDual.convex.interior hk₁ hk₂ hα hβ hαβ,
      α * t₁ + β * t₂, ht, Prod.ext ?_ ?_⟩
    · change α • (A x₁ - b - k₁) + β • (A x₂ - b - k₂) = _
      ext z
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, map_add, map_smul]
      have hb : (α + β) * b z = b z := by rw [hαβ, one_mul]
      linarith
    · change α * (c x₁ + t₁ - v) + β * (c x₂ + t₂ - v) =
        c (α • x₁ + β • x₂) + (α * t₁ + β * t₂) - v
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hv : (α + β) * v = v := by rw [hαβ, one_mul]
      linarith
  have h0_notMem : (0 : StrongDual ℝ Y × ℝ) ∉ Ω := by
    rintro ⟨x, hxC, k, hk, t, ht, heq⟩
    have hsub : A x - b = k := sub_eq_zero.mp (congrArg Prod.fst heq).symm
    have hsnd : c x + t - v = 0 := (congrArg Prod.snd heq).symm
    linarith [hv_le x ⟨hxC, mem_pointedCone_dual_topDualPairing_flip_iff.mpr
      (by change A x - b ∈ K.strongDual; rw [hsub]; exact interior_subset hk)⟩]
  obtain ⟨Ψ, hΨ⟩ := geometric_hahn_banach_point_open hΩ_conv hΩ_open h0_notMem
  obtain ⟨y₁, hy₁⟩ :=
    hrefl.surjective (Ψ.comp (ContinuousLinearMap.inl ℝ (StrongDual ℝ Y) ℝ))
  let μ : ℝ := Ψ (0, 1); let y : Y := -y₁
  have hsep : ∀ x ∈ C, ∀ k ∈ interior (K.strongDual : Set (StrongDual ℝ Y)),
      ∀ t : ℝ, 0 < t → 0 < -((A x) y) + b y + k y + μ * (c x + t - v) := by
    intro x hxC k hk t ht
    have hlt := hΨ (A x - b - k, c x + t - v) ⟨x, hxC, k, hk, t, ht, rfl⟩
    have hdecomp : (A x - b - k, c x + t - v) =
        ContinuousLinearMap.inl ℝ (StrongDual ℝ Y) ℝ (A x - b - k) +
          (c x + t - v) • ((0 : StrongDual ℝ Y), (1 : ℝ)) := by ext <;> simp
    have hΦ : Ψ (ContinuousLinearMap.inl ℝ (StrongDual ℝ Y) ℝ (A x - b - k)) =
        -((A x) y) + b y + k y := by
      have h1 : Ψ (ContinuousLinearMap.inl ℝ (StrongDual ℝ Y) ℝ (A x - b - k)) =
          (A x - b - k) y₁ := by
        simpa [NormedSpace.dual_def] using
          (congrFun (congrArg DFunLike.coe hy₁) (A x - b - k)).symm
      rw [h1, show y₁ = -y from by simp [y], map_neg, sub_apply, sub_apply]; ring
    rw [map_zero, hdecomp, map_add, map_smul, smul_eq_mul, hΦ] at hlt; linarith
  set k₀ : StrongDual ℝ Y := A x₀ - b
  have hk_nonneg_int : ∀ k ∈ interior (K.strongDual : Set (StrongDual ℝ Y)), 0 ≤ k y := by
    intro k hk; refine nonneg_of_forall_pos_mul_add_pos (B := b y + μ * (1 - v)) fun m hm ↦ ?_
    have hlt := hsep 0 C.zero_mem (m • k) (smul_mem_interior_strongDual hm hk) 1 zero_lt_one
    simp only [map_zero, zero_apply, neg_zero, zero_add, smul_apply, smul_eq_mul] at hlt; linarith
  have hyK : y ∈ K := by
    rw [← K.predual_strongDual_eq, mem_predual]; intro k hk
    refine nonneg_of_forall_pos_add_mul_nonneg (B := k₀ y) fun ε hε ↦ ?_
    have hkε := hk_nonneg_int (ε • k₀ + k)
      (add_mem_interior_strongDual_of_strongDual (smul_mem_interior_strongDual hε hx₀_int) hk)
    simpa [add_comm] using hkε
  have hμ_pos : 0 < μ := by
    have hlt := hsep x₀ hx₀C k₀ hx₀_int 1 zero_lt_one
    have hcancel : -((A x₀) y) + b y + k₀ y = 0 := by simp only [k₀, sub_apply]; ring
    rw [hcancel, zero_add] at hlt
    have hμ_nonneg : 0 ≤ μ := nonneg_of_forall_pos_mul_add_pos (B := b y + k₀ y - μ * v)
      fun t ht ↦ by
        have ht' := hsep 0 C.zero_mem k₀ hx₀_int t ht
        simp only [map_zero, zero_apply, neg_zero, zero_add] at ht'; linarith
    refine lt_of_le_of_ne hμ_nonneg fun hμ0 ↦ ?_
    rw [← hμ0, zero_mul] at hlt; exact lt_irrefl 0 hlt
  refine ⟨μ⁻¹ • y, ⟨K.smul_mem hyK (inv_nonneg.mpr hμ_pos.le),
      mem_pointedCone_dual_topDualPairing_flip_iff.mpr ?_⟩, ?_⟩
  · rw [mem_strongDual]; intro x hxC
    have hmul : 0 ≤ μ * c x - (A x) y :=
      nonneg_of_forall_pos_mul_add_pos (B := b y + k₀ y + μ * (1 - v)) fun m hm ↦ by
        have hlt := hsep (m • x) (C.smul_mem hxC hm.le) k₀ hx₀_int 1 zero_lt_one
        simp only [map_smul, smul_apply, smul_eq_mul] at hlt; linarith
    have hdiv : 0 ≤ μ⁻¹ * (μ * c x - (A x) y) := mul_nonneg (inv_nonneg.mpr hμ_pos.le) hmul
    rw [show μ⁻¹ * (μ * c x - (A x) y) = (c - A.flip (μ⁻¹ • y)) x by
      rw [sub_apply, ContinuousLinearMap.flip_apply, map_smul, smul_eq_mul]
      field_simp [hμ_pos.ne']] at hdiv
    exact hdiv
  · have hby : 0 ≤ b y - μ * v :=
      nonneg_of_forall_pos_add_mul_nonneg (B := k₀ y + μ) fun ε hε ↦ by
        have hlt := hsep 0 C.zero_mem (ε • k₀) (smul_mem_interior_strongDual hε hx₀_int) ε hε
        simp only [map_zero, zero_apply, neg_zero, zero_add, smul_apply, smul_eq_mul] at hlt
        linarith
    have hdiv : 0 ≤ μ⁻¹ * (b y - μ * v) := mul_nonneg (inv_nonneg.mpr hμ_pos.le) hby
    rw [show μ⁻¹ * (b y - μ * v) = b (μ⁻¹ • y) - v by
      rw [map_smul, smul_eq_mul]; field_simp [hμ_pos.ne']] at hdiv
    linarith

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Reflexive Primal Slater Strong Duality**: let `Y` be a reflexive real normed space,
`C : ProperCone ℝ X`, `K : ProperCone ℝ Y`, `A : X →L[ℝ] StrongDual ℝ Y`,
`b : StrongDual ℝ Y`, and `c : StrongDual ℝ X`. If the dual feasible set is nonempty and
`C.HasBanachPrimalSlater K A b` holds, then:
1. the primal and dual optimal values coincide and are finite; and
2. the dual optimal set is nonempty, convex, closed, and norm-bounded. -/
theorem HasBanachPrimalSlater.ineqDualOptVal_eq_ineqPrimalOptVal_and_exists_optimal
    {C : ProperCone ℝ X} {K : ProperCone ℝ Y} {A : X →L[ℝ] StrongDual ℝ Y}
    {b : StrongDual ℝ Y} {c : StrongDual ℝ X}
    (hrefl : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ Y))
    (hF_D : (ineqDualFeasible (C : Set X) (K : Set Y)
      (topDualPairing ℝ X).flip A.flip.toLinearMap c).Nonempty)
    (hslater : C.HasBanachPrimalSlater K A b) :
    ineqDualOptVal (C : Set X) (K : Set Y)
        (topDualPairing ℝ X).flip (topDualPairing ℝ Y) A.flip.toLinearMap b c =
      ineqPrimalOptVal (C : Set X) (K : Set Y)
        (topDualPairing ℝ X).flip (topDualPairing ℝ Y) A.toLinearMap b c ∧
    ⊥ < ineqPrimalOptVal (C : Set X) (K : Set Y)
        (topDualPairing ℝ X).flip (topDualPairing ℝ Y) A.toLinearMap b c ∧
    ineqPrimalOptVal (C : Set X) (K : Set Y)
        (topDualPairing ℝ X).flip (topDualPairing ℝ Y) A.toLinearMap b c < ⊤ ∧
    {y : Y | IsIneqDualOptimal (C : Set X) (K : Set Y)
      (topDualPairing ℝ X).flip (topDualPairing ℝ Y)
      A.flip.toLinearMap b c y}.Nonempty ∧
    Convex ℝ {y : Y | IsIneqDualOptimal (C : Set X) (K : Set Y)
      (topDualPairing ℝ X).flip (topDualPairing ℝ Y)
      A.flip.toLinearMap b c y} ∧
    IsClosed {y : Y | IsIneqDualOptimal (C : Set X) (K : Set Y)
      (topDualPairing ℝ X).flip (topDualPairing ℝ Y)
      A.flip.toLinearMap b c y} ∧
    Bornology.IsBounded {y : Y | IsIneqDualOptimal (C : Set X) (K : Set Y)
      (topDualPairing ℝ X).flip (topDualPairing ℝ Y)
      A.flip.toLinearMap b c y} := by
  obtain ⟨x₀, hx₀C, hx₀_int⟩ := hslater
  have hF_P : (ineqPrimalFeasible (C : Set X) (K : Set Y)
      (topDualPairing ℝ Y) A.toLinearMap b).Nonempty :=
    ⟨x₀, hx₀C, mem_pointedCone_dual_topDualPairing_flip_iff.mpr (interior_subset hx₀_int)⟩
  have hadj : ∀ x y, topDualPairing ℝ Y (A.toLinearMap x) y =
      (topDualPairing ℝ X).flip x (A.flip.toLinearMap y) := fun _ _ ↦ rfl
  have hbot : ⊥ < ineqPrimalOptVal (C : Set X) (K : Set Y)
      (topDualPairing ℝ X).flip (topDualPairing ℝ Y) A.toLinearMap b c :=
    bot_lt_ineqPrimalOptVal_of_ineqDualFeasible_nonempty hadj hF_D
  have htop : ineqPrimalOptVal (C : Set X) (K : Set Y)
      (topDualPairing ℝ X).flip (topDualPairing ℝ Y) A.toLinearMap b c < ⊤ :=
    ineqPrimalOptVal_lt_top_of_nonempty hF_P
  let v : ℝ := (ineqPrimalOptVal (C : Set X) (K : Set Y)
    (topDualPairing ℝ X).flip (topDualPairing ℝ Y) A.toLinearMap b c).toReal
  have hv : ineqPrimalOptVal (C : Set X) (K : Set Y)
      (topDualPairing ℝ X).flip (topDualPairing ℝ Y) A.toLinearMap b c = (v : EReal) :=
    (EReal.coe_toReal htop.ne hbot.ne').symm
  have hv_le : ∀ x ∈ ineqPrimalFeasible (C : Set X) (K : Set Y)
      (topDualPairing ℝ Y) A.toLinearMap b, v ≤ c x := fun x hx ↦
    EReal.coe_le_coe_iff.mp (hv ▸ ineqPrimalOptVal_le_of_mem hx)
  obtain ⟨ystar, hystar_feas, hge_v⟩ :=
    banachPrimalSlater_sep_dualFeasible hrefl hx₀C hx₀_int hv_le
  have hle_v : ∀ y' ∈ ineqDualFeasible (C : Set X) (K : Set Y)
      (topDualPairing ℝ X).flip A.flip.toLinearMap c, b y' ≤ v := fun y' hy' ↦
    EReal.coe_le_coe_iff.mp (hv ▸ (le_ineqDualOptVal_of_mem (p₂ := topDualPairing ℝ Y)
      (b := b) hy').trans (ineqDualOptVal_le_ineqPrimalOptVal (C : Set X) (K : Set Y) hadj b c))
  have hb_ystar : b ystar = v := le_antisymm (hle_v ystar hystar_feas) hge_v
  have heq_opt : ineqDualOptVal (C : Set X) (K : Set Y)
      (topDualPairing ℝ X).flip (topDualPairing ℝ Y) A.flip.toLinearMap b c =
      ineqPrimalOptVal (C : Set X) (K : Set Y)
      (topDualPairing ℝ X).flip (topDualPairing ℝ Y) A.toLinearMap b c :=
    le_antisymm (ineqDualOptVal_le_ineqPrimalOptVal (C : Set X) (K : Set Y) hadj b c)
      (hv ▸ hb_ystar ▸ le_ineqDualOptVal_of_mem (p₂ := topDualPairing ℝ Y) (b := b) hystar_feas)
  have hbdd : Bornology.IsBounded {y : Y | IsIneqDualOptimal (C : Set X) (K : Set Y)
      (topDualPairing ℝ X).flip (topDualPairing ℝ Y) A.flip.toLinearMap b c y} := by
    obtain ⟨r, hr, hcoerc⟩ := exists_pos_mul_norm_le_of_mem_interior_strongDual hx₀_int
    refine (Metric.isBounded_iff_subset_closedBall (0 : Y)).mpr ⟨(c x₀ - v) / r, fun y' hy' ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hy'_val : b y' = v := EReal.coe_eq_coe_iff.mp
      ((isIneqDualOptimal_iff_ineqDualOptVal_eq.mp hy').2.symm.trans (heq_opt.trans hv))
    have h2 : (A.flip y') x₀ ≤ c x₀ :=
      sub_nonneg.mp ((mem_pointedCone_dual_topDualPairing_flip_iff.mp hy'.1.2) hx₀C)
    have h3 : (A x₀ - b) y' ≤ c x₀ - v := by
      rw [sub_apply, ← A.flip_apply x₀ y', hy'_val]; linarith
    exact (le_div_iff₀ hr).mpr (by rw [mul_comm]; exact (hcoerc y' hy'.1.1).trans h3)
  exact ⟨heq_opt, hbot, htop, ⟨ystar, hystar_feas, fun y' hy' ↦ (hle_v y' hy').trans_eq
    hb_ystar.symm⟩, convex_isIneqDualOptimal (C : Set X) K.convex _ _ _ _ _,
    isClosed_isIneqDualOptimal C K A b c, hbdd⟩

/-- **Reflexive Dual Slater Strong Duality**: let `X` be a reflexive real normed space,
`C : ProperCone ℝ X`, `K : ProperCone ℝ Y`, `A : X →L[ℝ] StrongDual ℝ Y`,
`b : StrongDual ℝ Y`, and `c : StrongDual ℝ X`. If the primal feasible set is nonempty and
`C.HasBanachDualSlater K A c` holds, then:
1. the primal and dual optimal values coincide and are finite; and
2. the primal optimal set is nonempty, convex, closed, and norm-bounded. -/
theorem HasBanachDualSlater.ineqDualOptVal_eq_ineqPrimalOptVal_and_exists_optimal
    {C : ProperCone ℝ X} {K : ProperCone ℝ Y} {A : X →L[ℝ] StrongDual ℝ Y}
    {b : StrongDual ℝ Y} {c : StrongDual ℝ X}
    (hrefl : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hF_P : (ineqPrimalFeasible (C : Set X) (K : Set Y)
      (topDualPairing ℝ Y) A.toLinearMap b).Nonempty)
    (hslater : C.HasBanachDualSlater K A c) :
    ineqDualOptVal (C : Set X) (K : Set Y)
        (topDualPairing ℝ X).flip (topDualPairing ℝ Y) A.flip.toLinearMap b c =
      ineqPrimalOptVal (C : Set X) (K : Set Y)
        (topDualPairing ℝ X).flip (topDualPairing ℝ Y) A.toLinearMap b c ∧
    ⊥ < ineqPrimalOptVal (C : Set X) (K : Set Y)
        (topDualPairing ℝ X).flip (topDualPairing ℝ Y) A.toLinearMap b c ∧
    ineqPrimalOptVal (C : Set X) (K : Set Y)
        (topDualPairing ℝ X).flip (topDualPairing ℝ Y) A.toLinearMap b c < ⊤ ∧
    {x : X | IsIneqPrimalOptimal (C : Set X) (K : Set Y)
      (topDualPairing ℝ X).flip (topDualPairing ℝ Y) A.toLinearMap b c x}.Nonempty ∧
    Convex ℝ {x : X | IsIneqPrimalOptimal (C : Set X) (K : Set Y)
      (topDualPairing ℝ X).flip (topDualPairing ℝ Y) A.toLinearMap b c x} ∧
    IsClosed {x : X | IsIneqPrimalOptimal (C : Set X) (K : Set Y)
      (topDualPairing ℝ X).flip (topDualPairing ℝ Y) A.toLinearMap b c x} ∧
    Bornology.IsBounded {x : X | IsIneqPrimalOptimal (C : Set X) (K : Set Y)
      (topDualPairing ℝ X).flip (topDualPairing ℝ Y) A.toLinearMap b c x} := by
  let A' : Y →L[ℝ] StrongDual ℝ X := -A.flip
  have hA'flip : A'.flip = -A := by ext x y; simp [A']
  have hslater' : K.HasBanachPrimalSlater C A' (-c) :=
    let ⟨y₀, hy₀, hy₀_int⟩ := hslater
    ⟨y₀, hy₀, by simpa [A', sub_neg_eq_add, add_comm, sub_eq_add_neg] using hy₀_int⟩
  have hFP_eq : ineqPrimalFeasible (K : Set Y) (C : Set X) (topDualPairing ℝ X)
      A'.toLinearMap (-c) = ineqDualFeasible (C : Set X) (K : Set Y)
        (topDualPairing ℝ X).flip A.flip.toLinearMap c := by
    ext y; simp only [mem_ineqPrimalFeasible, mem_ineqDualFeasible, A']
    exact and_congr_right fun _ ↦ by
      change (-A.flip) y - -c ∈ _ ↔ c - A.flip y ∈ _
      rw [neg_apply, sub_neg_eq_add, add_comm, sub_eq_add_neg]
  have hFD_eq : ineqDualFeasible (K : Set Y) (C : Set X) (topDualPairing ℝ Y).flip
      A'.flip.toLinearMap (-b) = ineqPrimalFeasible (C : Set X) (K : Set Y)
        (topDualPairing ℝ Y) A.toLinearMap b := by
    ext x; simp only [mem_ineqDualFeasible, mem_ineqPrimalFeasible, hA'flip]
    exact and_congr_right fun _ ↦ by
      change -b - (-A) x ∈ _ ↔ A x - b ∈ _
      rw [neg_apply, sub_neg_eq_add, add_comm, sub_eq_add_neg]
  obtain ⟨heq', hbot', htop', ⟨x₀, hx₀'⟩, _, _, hbdd'⟩ :=
    hslater'.ineqDualOptVal_eq_ineqPrimalOptVal_and_exists_optimal hrefl (by rwa [hFD_eq])
  have hvalP' : ineqPrimalOptVal (K : Set Y) (C : Set X) (topDualPairing ℝ Y).flip
      (topDualPairing ℝ X) A'.toLinearMap (-c) (-b) = -ineqDualOptVal (C : Set X) (K : Set Y)
        (topDualPairing ℝ X).flip (topDualPairing ℝ Y) A.flip.toLinearMap b c := by
    rw [ineqPrimalOptVal_def, ineqDualOptVal_def, hFP_eq, ← neg_sInf_image_neg_ereal, neg_neg]
    congr 1; ext z; simp only [Set.mem_image]
    exact ⟨fun ⟨y, hy, hz⟩ ↦ ⟨(b y : EReal), ⟨y, hy, rfl⟩,
        by simpa [topDualPairing_apply] using hz⟩,
      fun ⟨_, ⟨y, hy, rfl⟩, hz⟩ ↦ ⟨y, hy, by simpa [topDualPairing_apply] using hz⟩⟩
  have hvalD' : ineqDualOptVal (K : Set Y) (C : Set X) (topDualPairing ℝ Y).flip
      (topDualPairing ℝ X) A'.flip.toLinearMap (-c) (-b) =
      -ineqPrimalOptVal (C : Set X) (K : Set Y)
        (topDualPairing ℝ X).flip (topDualPairing ℝ Y) A.toLinearMap b c := by
    rw [ineqDualOptVal_def, ineqPrimalOptVal_def, hFD_eq, ← neg_sSup_image_neg_ereal, neg_neg]
    congr 1; ext z; simp only [Set.mem_image]
    exact ⟨fun ⟨x, hx, hz⟩ ↦ ⟨(c x : EReal), ⟨x, hx, rfl⟩,
        by simpa [topDualPairing_apply] using hz⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, hz⟩ ↦ ⟨x, hx, by simpa [topDualPairing_apply] using hz⟩⟩
  have heq : ineqDualOptVal (C : Set X) (K : Set Y) (topDualPairing ℝ X).flip
      (topDualPairing ℝ Y) A.flip.toLinearMap b c = ineqPrimalOptVal (C : Set X)
      (K : Set Y) (topDualPairing ℝ X).flip (topDualPairing ℝ Y) A.toLinearMap b c := by
    rw [hvalD', hvalP'] at heq'; exact neg_inj.mp heq'.symm
  have hopt_eq : {x : X | IsIneqDualOptimal (K : Set Y) (C : Set X)
      (topDualPairing ℝ Y).flip (topDualPairing ℝ X) A'.flip.toLinearMap (-c) (-b) x} =
      {x : X | IsIneqPrimalOptimal (C : Set X) (K : Set Y)
      (topDualPairing ℝ X).flip (topDualPairing ℝ Y) A.toLinearMap b c x} := by
    ext x; simp only [Set.mem_ofPred_eq, isIneqDualOptimal_iff, isIneqPrimalOptimal_iff, hFD_eq]
    exact ⟨fun ⟨hx, hmax⟩ ↦ ⟨hx, fun x' hx' ↦ by
        have h := hmax x' hx'; change (-c) x' ≤ (-c) x at h; simpa using h⟩,
      fun ⟨hx, hmin⟩ ↦
        ⟨hx, fun x' hx' ↦ by change (-c) x' ≤ (-c) x; simpa using hmin x' hx'⟩⟩
  rw [hopt_eq] at hx₀' hbdd'
  exact ⟨heq, by rw [← heq, ← EReal.neg_lt_neg_iff, EReal.neg_bot, ← hvalP']; exact htop',
    by rw [← heq, ← EReal.neg_lt_neg_iff, EReal.neg_top, ← hvalP']; exact hbot',
    ⟨x₀, hx₀'⟩, convex_isIneqPrimalOptimal C.convex (K : Set Y) _ _ _ _ _,
    isClosed_isIneqPrimalOptimal C K A b c, hbdd'⟩

end ReflexiveSlater

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma toDual_ones_mem_interior_strongDual :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) !₂[1, 1] ∈
      interior ((ProperCone.nonnegOrthant (Fin 2)).strongDual :
        Set (StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))) := by
  let b := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) !₂[1, 1]
  refine mem_interior_iff_mem_nhds.mpr
    (Metric.mem_nhds_iff.mpr ⟨1, zero_lt_one, fun g hg x hx ↦ ?_⟩)
  rw [mem_nonnegOrthant_iff] at hx
  have hbx : b x = x.ofLp 0 + x.ofLp 1 := by
    change ⟪(!₂[1, 1] : EuclideanSpace ℝ (Fin 2)), x⟫ = x.ofLp 0 + x.ofLp 1
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
  have hsq : ‖x‖ ^ 2 ≤ (b x) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hbx]
    simp only [Real.norm_eq_abs, sq_abs]; nlinarith [hx 0, hx 1]
  have hb_nonneg : 0 ≤ b x := by rw [hbx]; exact add_nonneg (hx 0) (hx 1)
  have hnorm_le : ‖x‖ ≤ b x := by
    rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_sq hb_nonneg]; exact Real.sqrt_le_sqrt hsq
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hg
  have hdiff : (b - g) x ≤ ‖b - g‖ * ‖x‖ := (le_abs_self _).trans ((b - g).le_opNorm x)
  have hle1 : ‖b - g‖ * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hg.le (norm_nonneg x)
  rw [sub_apply] at hdiff; linarith

/-- Concrete `EuclideanSpace ℝ (Fin 2)` witness satisfying both `HasBanachPrimalSlater` and
`HasBanachDualSlater`, attaining zero duality gap `val(D) = val(P) = 5` at `(x*, y*) =
((1, 1), (2, 3))`, together with non-optimal feasible points. -/
theorem hasBanachPrimalSlater_and_hasBanachDualSlater_nonnegOrthant :
    let C := ProperCone.nonnegOrthant (Fin 2)
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
      (InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin 2))).toContinuousLinearEquiv.toContinuousLinearMap
    let b : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) !₂[1, 1]
    let c : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) !₂[2, 3]
    C.HasBanachPrimalSlater C A b ∧ C.HasBanachDualSlater C A c ∧
      IsIneqPrimalOptimal (C : Set (EuclideanSpace ℝ (Fin 2)))
        (C : Set (EuclideanSpace ℝ (Fin 2)))
        (topDualPairing ℝ (EuclideanSpace ℝ (Fin 2))).flip
        (topDualPairing ℝ (EuclideanSpace ℝ (Fin 2))) A.toLinearMap b c !₂[1, 1] ∧
      IsIneqDualOptimal (C : Set (EuclideanSpace ℝ (Fin 2)))
        (C : Set (EuclideanSpace ℝ (Fin 2)))
        (topDualPairing ℝ (EuclideanSpace ℝ (Fin 2))).flip
        (topDualPairing ℝ (EuclideanSpace ℝ (Fin 2)))
        A.flip.toLinearMap b c !₂[2, 3] ∧
      ¬ IsIneqPrimalOptimal (C : Set (EuclideanSpace ℝ (Fin 2)))
        (C : Set (EuclideanSpace ℝ (Fin 2)))
        (topDualPairing ℝ (EuclideanSpace ℝ (Fin 2))).flip
        (topDualPairing ℝ (EuclideanSpace ℝ (Fin 2))) A.toLinearMap b c !₂[2, 2] ∧
      ¬ IsIneqDualOptimal (C : Set (EuclideanSpace ℝ (Fin 2)))
        (C : Set (EuclideanSpace ℝ (Fin 2)))
        (topDualPairing ℝ (EuclideanSpace ℝ (Fin 2))).flip
        (topDualPairing ℝ (EuclideanSpace ℝ (Fin 2)))
        A.flip.toLinearMap b c 0 := by
  intro C A b c
  have hmemC : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → (!₂[u, v] : EuclideanSpace ℝ (Fin 2)) ∈ C :=
    fun u v hu hv ↦ by
      change (!₂[u, v] : EuclideanSpace ℝ (Fin 2)) ∈ ProperCone.nonnegOrthant (Fin 2)
      rw [mem_nonnegOrthant_iff, Fin.forall_fin_two]; exact ⟨hu, hv⟩
  have hP : C.HasBanachPrimalSlater C A b := ⟨!₂[2, 2], hmemC 2 2 (by norm_num) (by norm_num), by
    rw [show A !₂[2, 2] - b = b by
      ext x; change InnerProductSpace.toDual ℝ _ !₂[2, 2] x - b x = b x
      simp [b, PiLp.inner_apply, Fin.sum_univ_two]; ring]
    exact toDual_ones_mem_interior_strongDual⟩
  have hD : C.HasBanachDualSlater C A c := ⟨0, C.zero_mem, by
    rw [map_zero, sub_zero, show c = b + InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
      !₂[1, 2] by ext x; simp [c, b, PiLp.inner_apply, Fin.sum_univ_two]; ring]
    refine add_mem_interior_strongDual_of_strongDual toDual_ones_mem_interior_strongDual
      fun x hx ↦ ?_
    change 0 ≤ ⟪(!₂[1, 2] : EuclideanSpace ℝ (Fin 2)), x⟫
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
    nlinarith [(mem_nonnegOrthant_iff.mp hx) 0, (mem_nonnegOrthant_iff.mp hx) 1]⟩
  have hAb0 : A !₂[1, 1] - b = 0 := sub_self b
  have hcA0 : c - A.flip !₂[2, 3] = 0 := by
    ext x; rw [sub_apply, ContinuousLinearMap.flip_apply, zero_apply]
    change c x - (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x) !₂[2, 3] = 0
    simp [c, PiLp.inner_apply, Fin.sum_univ_two]; ring
  have hx_feas : (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) ∈
      ineqPrimalFeasible (C : Set (EuclideanSpace ℝ (Fin 2))) (C : Set (EuclideanSpace ℝ (Fin 2)))
        (topDualPairing ℝ (EuclideanSpace ℝ (Fin 2))) A.toLinearMap b :=
    ⟨hmemC 1 1 (by norm_num) (by norm_num), mem_pointedCone_dual_topDualPairing_flip_iff.mpr
      (by change A !₂[1, 1] - b ∈ C.strongDual; rw [hAb0]; exact C.strongDual.zero_mem)⟩
  have hy_feas : (!₂[2, 3] : EuclideanSpace ℝ (Fin 2)) ∈
      ineqDualFeasible (C : Set (EuclideanSpace ℝ (Fin 2))) (C : Set (EuclideanSpace ℝ (Fin 2)))
        (topDualPairing ℝ (EuclideanSpace ℝ (Fin 2))).flip A.flip.toLinearMap c :=
    ⟨hmemC 2 3 (by norm_num) (by norm_num), mem_pointedCone_dual_topDualPairing_flip_iff.mpr
      (by change c - A.flip !₂[2, 3] ∈ C.strongDual; rw [hcA0]; exact C.strongDual.zero_mem)⟩
  obtain ⟨hxOpt, hyOpt, -⟩ :=
    (isIneqPrimalOptimal_and_isIneqDualOptimal_and_eq_iff (fun _ _ ↦ rfl)).mpr ⟨hx_feas, hy_feas,
      by change (A !₂[1, 1] - b) !₂[2, 3] = 0; rw [hAb0, zero_apply],
      by change (c - A.flip !₂[2, 3]) !₂[1, 1] = 0; rw [hcA0, zero_apply]⟩
  refine ⟨hP, hD, hxOpt, hyOpt, fun hopt ↦ ?_, fun hopt ↦ ?_⟩
  · have hle := hopt.2 !₂[1, 1] hx_feas; change c !₂[2, 2] ≤ c !₂[1, 1] at hle
    simp only [c, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, conj_trivial] at hle; norm_num at hle
  · have hle := hopt.2 !₂[2, 3] hy_feas; change b !₂[2, 3] ≤ b 0 at hle
    simp only [b, map_zero, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
      Fin.sum_univ_two, RCLike.inner_apply, conj_trivial] at hle; norm_num at hle

/-- Negative witness for `HasBanachPrimalSlater`: on `EuclideanSpace ℝ (Fin 2)` with the
rank-one operator `x ↦ toDual (x₀ • (1, 0))` and `b = toDual (1, 0)`, the primal feasible set
is nonempty (containing `(1, 0)`), yet `HasBanachPrimalSlater` fails because every `A x - b`
vanishes on the second coordinate vector `(0, 1)`. -/
theorem not_hasBanachPrimalSlater_rankOne_nonnegOrthant :
    let C := ProperCone.nonnegOrthant (Fin 2)
    let P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
        (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
      (InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin 2))).toContinuousLinearEquiv.toContinuousLinearMap.comp P
    let b : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) !₂[1, 0]
    (ineqPrimalFeasible (C : Set (EuclideanSpace ℝ (Fin 2)))
      (C : Set (EuclideanSpace ℝ (Fin 2)))
      (topDualPairing ℝ (EuclideanSpace ℝ (Fin 2))) A.toLinearMap b).Nonempty ∧
      ¬ C.HasBanachPrimalSlater C A b := by
  intro C P A b
  have hA_apply : ∀ x y : EuclideanSpace ℝ (Fin 2), A x y = x.ofLp 0 * y.ofLp 0 := fun x y ↦ by
    change InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (P x) y = _
    simp [P, PiLp.inner_apply, Fin.sum_univ_two]
  have h0 : A !₂[1, 0] - b = 0 := by
    ext x; rw [sub_apply, hA_apply, zero_apply]; simp [b, PiLp.inner_apply, Fin.sum_univ_two]
  refine ⟨⟨!₂[1, 0], ?_, mem_pointedCone_dual_topDualPairing_flip_iff.mpr ?_⟩, ?_⟩
  · change (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ ProperCone.nonnegOrthant (Fin 2)
    rw [mem_nonnegOrthant_iff, Fin.forall_fin_two]; norm_num
  · change A !₂[1, 0] - b ∈ C.strongDual; rw [h0]; exact C.strongDual.zero_mem
  · rintro ⟨x, -, hx_int⟩
    obtain ⟨r, hr, hle⟩ := exists_pos_mul_norm_le_of_mem_interior_strongDual hx_int
    have he1 : (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) ∈ C := by
      change (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) ∈ ProperCone.nonnegOrthant (Fin 2)
      rw [mem_nonnegOrthant_iff, Fin.forall_fin_two]; norm_num
    have hnorm : ‖(!₂[0, 1] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      have hsq : ‖(!₂[0, 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
      nlinarith [norm_nonneg (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))]
    have hpos := hle !₂[0, 1] he1; rw [hnorm, mul_one] at hpos
    have hzero : (A x - b) !₂[0, 1] = 0 := by
      rw [sub_apply, hA_apply]; simp [b, PiLp.inner_apply, Fin.sum_univ_two]
    linarith

end Witnesses

end ProperCone
