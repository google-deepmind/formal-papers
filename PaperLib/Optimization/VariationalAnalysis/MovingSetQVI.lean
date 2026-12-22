module

public import PaperLib.Optimization.VariationalAnalysis.ProjectionComplement

/-!
# Nesterov–Scrimali Moving-Set Quasi-Variational Inequalities

This module develops the theory of moving-set quasi-variational inequalities
`K x = c x + C` in real inner product and Hilbert spaces in `namespace Optimization`,
following Nesterov and Scrimali (2011):

1. **Moving-set constraint multifunctions**: defines
   `Optimization.movingSet c C x := (c x + ·) '' C` together with additive-group membership
   (`y ∈ movingSet c C x ↔ y - c x ∈ C`), zero-center reduction (`movingSet (fun _ ↦ 0) C x = C`),
   preservation of nonemptiness, closedness, completeness, and convexity, and the moving-set
   quasi-variational inequality characterization
   `IsQuasiVariationalInequalitySol (movingSet c C) A xStar ↔
     xStar - c xStar ∈ C ∧ ∀ u ∈ C, 0 ≤ ⟪A xStar, c xStar + u - xStar⟫_ℝ`.
2. **Translation equivariance and Nesterov–Scrimali projection stability**: proves translation
   equivariance `Metric.nearestPointProj ((v + ·) '' C) z = v + Metric.nearestPointProj C (z - v)`,
   collapses `Metric.nearestPointProj (movingSet c C x) z -
     Metric.nearestPointProj (movingSet c C y) z` into a difference of values of the firmly
   nonexpansive complement `id - Metric.nearestPointProj C`, and deduces the sharp `1`-Lipschitz
   center sensitivity bound `‖P_{c(x)+C}(z) - P_{c(y)+C}(z)‖ ≤ ‖c x - c y‖` without an extra
   factor of `2`.
3. **Unique solvability and the step-size squaring-trap converse**: proves the Nesterov–Scrimali
   unique-solvability theorem `Optimization.existsUnique_isQuasiVariationalInequalitySol_movingSet`
   under `lam + √(1 - μ ^ 2 / L ^ 2) < 1`, together with the converse step-window implication
   `Optimization.add_sqrt_lt_one_of_qviStepWindow_of_lt_one` showing that `lam < 1` makes the
   squared step-size inequality reversible.
4. **Closed-ball projection formulas and planar moving-ball witnesses**: computes the explicit
   radial projection formula `Metric.nearestPointProj (Metric.closedBall 0 r) z = (r / ‖z‖) • z`
   for `0 < r ≤ ‖z‖`, constructs positive contraction witnesses on `EuclideanSpace ℝ (Fin 2)` with
   `C = Metric.closedBall 0 1`, and proves that at `c x = (2 : ℝ) • x` (`lam = 2`, `μ = L = 1`)
   the quadratic discriminant `(1 : ℝ) ^ 2 - 1 ^ 2 * 2 * (2 - 2) = 1` is strictly positive and
   `|1 - 1 / 1 ^ 2| < √(1 ^ 2 - 1 ^ 2 * 2 * (2 - 2)) / 1 ^ 2` holds, yet the solution set equals
   `{0} ∪ Metric.sphere 0 1` and is non-singleton and non-convex.

## Main declarations

- `Optimization.movingSet`, `Optimization.movingSet_def`, `Optimization.mem_movingSet_iff_exists`,
  `Optimization.add_mem_movingSet`, `Optimization.movingSet_nonempty`,
  `Optimization.movingSet_zero`, `Optimization.mem_movingSet_iff`,
  `Optimization.isClosed_movingSet`, `Optimization.isComplete_movingSet`,
  `Optimization.convex_movingSet`, `Optimization.isQuasiVariationalInequalitySol_movingSet_iff`.
- `Optimization.nearestPointProj_image_add_of_isComplete_convex`,
  `Optimization.nearestPointProj_movingSet_of_isComplete_convex`,
  `Optimization.nearestPointProj_image_add_of_isClosed_convex`,
  `Optimization.nearestPointProj_movingSet_of_isClosed_convex`,
  `Optimization.nearestPointProj_movingSet_sub_eq_id_sub`,
  `Optimization.norm_nearestPointProj_movingSet_sub_le_norm_sub`,
  `Optimization.norm_nearestPointProj_movingSet_sub_le`.
- `Optimization.qviForwardBackward_movingSet_of_isClosed_convex`,
  `Optimization.contractingWith_qviForwardBackward_movingSet`,
  `Optimization.existsUnique_isQuasiVariationalInequalitySol_movingSet`,
  `Optimization.le_of_isStronglyMonotoneOperator_of_lipschitz`,
  `Optimization.add_sqrt_lt_one_of_qviStepWindow_of_lt_one`,
  `Optimization.qviStepWindow_and_lt_one_iff`,
  `Optimization.existsUnique_isQuasiVariationalInequalitySol_movingSet_of_qviStepWindow`.
- `Optimization.nearestPointProj_closedBall_zero_of_norm_le`,
  `Optimization.nearestPointProj_closedBall_zero_of_le_norm`,
  `Optimization.nearestPointProj_closedBall_zero`,
  `Optimization.nearestPointProj_movingSet_closedBall_zero_of_le_norm`,
  `Optimization.isQuasiVariationalInequalitySol_movingSet_two_smul_closedBall_iff`,
  `Optimization.qviSolSet_movingSet_two_smul_closedBall`,
  `Optimization.planarMovingBallCenter`, `Optimization.planarMovingBallCenter_def`,
  `Optimization.planarMovingBallCenter_apply`, `Optimization.norm_planarMovingBallCenter_sub`,
  `Optimization.existsUnique_isQuasiVariationalInequalitySol_planarMovingBallCenter`,
  `Optimization.isQuasiVariationalInequalitySol_planarMovingBallCenter_iff`,
  `Optimization.qviSolSet_planarMovingBallCenter`,
  `Optimization.sub_planarMovingBallCenter_two_single`,
  `Optimization.norm_sub_planarMovingBallCenter_two_single`,
  `Optimization.existsUnique_isQuasiVariationalInequalitySol_movingSet_half_add_single`,
  `Optimization.isQuasiVariationalInequalitySol_movingSet_half_add_single_iff`,
  `Optimization.planarMovingBallTwoSmul_discriminant_pos`,
  `Optimization.planarMovingBallTwoSmul_stepWindow`,
  `Optimization.isQuasiVariationalInequalitySol_planarMovingBall_two_smul_zero`,
  `Optimization.isQuasiVariationalInequalitySol_planarMovingBall_two_smul_of_norm_eq_one`,
  `Optimization.isQuasiVariationalInequalitySol_planarMovingBall_two_smul_single`,
  `Optimization.isQuasiVariationalInequalitySol_planarMovingBall_two_smul_neg_single`,
  `Optimization.not_isQuasiVariationalInequalitySol_planarMovingBall_two_smul_half_single`,
  `Optimization.not_convex_qviSolSet_planarMovingBall_two_smul`,
  `Optimization.exists_multiple_isQuasiVariationalInequalitySol_movingSet_at_lam_two`.

## References

* Yonghong Yao, Lateef O. Jolaoso, Yekini Shehu, *Linear Convergence Results for Inertial Type
  Projection Algorithm for Quasi-Variational Inequalities*, arXiv:2404.13912 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped InnerProductSpace NNReal

namespace Optimization

/-! ### 1. Moving-set constraint multifunction -/

section Add

variable {E : Type*} [Add E]

/-- The moving-set constraint multifunction `x ↦ c x + C := (c x + ·) '' C` generated by a center
map `c : E → E` and a base constraint set `C : Set E`. -/
def movingSet (c : E → E) (C : Set E) (x : E) : Set E :=
  (c x + ·) '' C

/-- Definitional unfolding of `Optimization.movingSet` as `(c x + ·) '' C`. -/
theorem movingSet_def (c : E → E) (C : Set E) (x : E) :
    movingSet c C x = (c x + ·) '' C :=
  rfl

/-- Existential membership characterization for `Optimization.movingSet`:
`y ∈ movingSet c C x ↔ ∃ u ∈ C, c x + u = y`. -/
theorem mem_movingSet_iff_exists {c : E → E} {C : Set E} {x y : E} :
    y ∈ movingSet c C x ↔ ∃ u ∈ C, c x + u = y :=
  Iff.rfl

/-- Translating any element `u ∈ C` by `c x` produces an element of `movingSet c C x`. -/
theorem add_mem_movingSet (c : E → E) {C : Set E} (x : E) {u : E} (hu : u ∈ C) :
    c x + u ∈ movingSet c C x :=
  ⟨u, hu, rfl⟩

/-- If the base set `C` is nonempty, then every fiber `movingSet c C x` is nonempty. -/
theorem movingSet_nonempty (c : E → E) {C : Set E} (hC : C.Nonempty) (x : E) :
    (movingSet c C x).Nonempty :=
  hC.image (c x + ·)

end Add

section AddZeroClass

variable {E : Type*} [AddZeroClass E]

/-- With identically zero center `fun _ ↦ 0`, `movingSet` reduces to the fixed base set `C`. -/
@[simp]
theorem movingSet_zero (C : Set E) (x : E) :
    movingSet (fun _ ↦ 0) C x = C :=
  (congrArg (· '' C) (funext zero_add)).trans (image_id C)

end AddZeroClass

section AddCommGroup

variable {E : Type*} [AddCommGroup E]

/-- In an additive commutative group, `y ∈ movingSet c C x` holds if and only if `y - c x ∈ C`. -/
@[simp, grind =]
theorem mem_movingSet_iff {c : E → E} {C : Set E} {x y : E} :
    y ∈ movingSet c C x ↔ y - c x ∈ C := by
  rw [mem_movingSet_iff_exists]
  refine ⟨?_, fun hy ↦ ⟨y - c x, hy, by abel⟩⟩
  rintro ⟨u, hu, rfl⟩
  rwa [add_sub_cancel_left]

end AddCommGroup

section TopologicalAddGroup

variable {E : Type*} [TopologicalSpace E] [AddGroup E] [ContinuousAdd E]

/-- Left translation by `c x` preserves closedness: if `C` is closed, then `movingSet c C x` is
closed. -/
theorem isClosed_movingSet (c : E → E) {C : Set E} (hC : IsClosed C) (x : E) :
    IsClosed (movingSet c C x) :=
  (Homeomorph.addLeft (c x)).isClosed_image.mpr hC

end TopologicalAddGroup

section UniformAddGroup

variable {E : Type*} [UniformSpace E] [AddGroup E] [IsUniformAddGroup E]

/-- Left translation by `c x` preserves completeness: if `C` is complete, then `movingSet c C x`
is complete. -/
theorem isComplete_movingSet (c : E → E) {C : Set E} (hC : IsComplete C) (x : E) :
    IsComplete (movingSet c C x) := by
  let e : E ≃ᵤ E :=
    { toEquiv := Equiv.addLeft (c x)
      uniformContinuous_toFun := uniformContinuous_const.add uniformContinuous_id
      uniformContinuous_invFun := uniformContinuous_const.add uniformContinuous_id }
  exact (e.isUniformInducing.isComplete_iff (s := C)).mpr hC

end UniformAddGroup

section Convex

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Translating a convex subset `C` of a real module by `c x` yields a convex subset
`movingSet c C x`. -/
theorem convex_movingSet (c : E → E) {C : Set E} (hC : Convex ℝ C) (x : E) :
    Convex ℝ (movingSet c C x) := by
  rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ a b ha hb hab
  refine ⟨a • u₁ + b • u₂, hC hu₁ hu₂ ha hb hab, ?_⟩
  calc c x + (a • u₁ + b • u₂)
      = (a + b) • c x + (a • u₁ + b • u₂) := by rw [hab, one_smul]
    _ = a • (c x + u₁) + b • (c x + u₂) := by
          rw [add_smul, smul_add, smul_add]
          abel

end Convex

section MovingSetQVI

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Characterization of moving-set quasi-variational inequality solutions: `xStar` solves
$\mathrm{QVI}(K_{c, C}, A)$ if and only if `xStar - c xStar ∈ C` and
`0 ≤ ⟪A xStar, c xStar + u - xStar⟫_ℝ` for all `u ∈ C`. -/
theorem isQuasiVariationalInequalitySol_movingSet_iff {c : H → H} {C : Set H} {A : H → H}
    {xStar : H} :
    IsQuasiVariationalInequalitySol (movingSet c C) A xStar ↔
      xStar - c xStar ∈ C ∧ ∀ u ∈ C, 0 ≤ ⟪A xStar, c xStar + u - xStar⟫_ℝ := by
  rw [isQuasiVariationalInequalitySol_iff, mem_movingSet_iff]
  exact and_congr_right fun _ ↦
    ⟨fun h u hu ↦ h _ ⟨u, hu, rfl⟩, by rintro h _ ⟨u, hu, rfl⟩; exact h u hu⟩

end MovingSetQVI

/-! ### 2. Translation equivariance and Nesterov–Scrimali projection stability -/

section NesterovScrimaliProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Translation equivariance of `Metric.nearestPointProj` onto a nonempty complete convex subset
`C` of a real inner product space:
`Metric.nearestPointProj ((v + ·) '' C) z = v + Metric.nearestPointProj C (z - v)`. -/
theorem nearestPointProj_image_add_of_isComplete_convex {C : Set H} (hC_ne : C.Nonempty)
    (hC_comp : IsComplete C) (hC_conv : Convex ℝ C) (v z : H) :
    Metric.nearestPointProj ((v + ·) '' C) z = v + Metric.nearestPointProj C (z - v) := by
  have hv_ne : ((v + ·) '' C).Nonempty := movingSet_nonempty (fun _ ↦ v) hC_ne z
  have hv_comp : IsComplete ((v + ·) '' C) := isComplete_movingSet (fun _ ↦ v) hC_comp z
  have hv_conv : Convex ℝ ((v + ·) '' C) := convex_movingSet (fun _ ↦ v) hC_conv z
  obtain ⟨hq_mem, hq_inner⟩ :=
    (eq_nearestPointProj_iff_inner_ge_zero_of_isComplete_convex hC_ne hC_comp hC_conv).mp
      (rfl : Metric.nearestPointProj C (z - v) = Metric.nearestPointProj C (z - v))
  refine ((eq_nearestPointProj_iff_inner_ge_zero_of_isComplete_convex
    hv_ne hv_comp hv_conv).mpr ⟨⟨_, hq_mem, rfl⟩, ?_⟩).symm
  rintro _ ⟨w, hw, rfl⟩
  have h1 : z - (v + Metric.nearestPointProj C (z - v)) =
      (z - v) - Metric.nearestPointProj C (z - v) := by abel
  have h2 : (v + Metric.nearestPointProj C (z - v)) - (v + w) =
      Metric.nearestPointProj C (z - v) - w := by abel
  rw [h1, h2]
  exact hq_inner w hw

/-- Translation equivariance of `Metric.nearestPointProj` on `movingSet c C x` for a nonempty
complete convex base set `C` in a real inner product space. -/
theorem nearestPointProj_movingSet_of_isComplete_convex (c : H → H) {C : Set H}
    (hC_ne : C.Nonempty) (hC_comp : IsComplete C) (hC_conv : Convex ℝ C) (x z : H) :
    Metric.nearestPointProj (movingSet c C x) z =
      c x + Metric.nearestPointProj C (z - c x) :=
  nearestPointProj_image_add_of_isComplete_convex hC_ne hC_comp hC_conv (c x) z

section CompleteSpace

variable [CompleteSpace H]

/-- Translation equivariance of `Metric.nearestPointProj` onto a translated nonempty closed convex
subset `(v + ·) '' C` of a real Hilbert space. -/
theorem nearestPointProj_image_add_of_isClosed_convex {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (v z : H) :
    Metric.nearestPointProj ((v + ·) '' C) z = v + Metric.nearestPointProj C (z - v) :=
  nearestPointProj_image_add_of_isComplete_convex hC_ne hC_closed.isComplete hC_conv v z

/-- Translation equivariance of `Metric.nearestPointProj` on `movingSet c C x` for a nonempty
closed convex base set `C` in a real Hilbert space:
`Metric.nearestPointProj (movingSet c C x) z = c x + Metric.nearestPointProj C (z - c x)`. -/
theorem nearestPointProj_movingSet_of_isClosed_convex (c : H → H) {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x z : H) :
    Metric.nearestPointProj (movingSet c C x) z =
      c x + Metric.nearestPointProj C (z - c x) :=
  nearestPointProj_movingSet_of_isComplete_convex c hC_ne hC_closed.isComplete hC_conv x z

/-- **Nesterov–Scrimali complement-projection difference identity**: in a real Hilbert space with
nonempty closed convex base set `C`, the difference of projections onto `movingSet c C x` and
`movingSet c C y` equals the difference of the complement projection `id - P_C` evaluated at
`z - c y` and `z - c x`. -/
theorem nearestPointProj_movingSet_sub_eq_id_sub (c : H → H) {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x y z : H) :
    Metric.nearestPointProj (movingSet c C x) z -
        Metric.nearestPointProj (movingSet c C y) z =
      ((z - c y) - Metric.nearestPointProj C (z - c y)) -
        ((z - c x) - Metric.nearestPointProj C (z - c x)) := by
  rw [nearestPointProj_movingSet_of_isClosed_convex c hC_ne hC_closed hC_conv x z,
    nearestPointProj_movingSet_of_isClosed_convex c hC_ne hC_closed hC_conv y z]
  abel

/-- **Nesterov–Scrimali sharp `1`-contraction in the center**: in a real Hilbert space, for any
nonempty closed convex base set `C` and any center map `c : H → H`,
`‖P_{c(x)+C}(z) - P_{c(y)+C}(z)‖ ≤ ‖c x - c y‖`. -/
theorem norm_nearestPointProj_movingSet_sub_le_norm_sub (c : H → H) {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x y z : H) :
    ‖Metric.nearestPointProj (movingSet c C x) z -
        Metric.nearestPointProj (movingSet c C y) z‖ ≤ ‖c x - c y‖ := by
  rw [nearestPointProj_movingSet_sub_eq_id_sub c hC_ne hC_closed hC_conv x y z]
  refine (norm_id_sub_nearestPointProj_sub_le_of_isClosed_convex hC_ne hC_closed hC_conv
    (z - c y) (z - c x)).trans_eq ?_
  congr 1
  abel

/-- Parametric Lipschitz stability of `Metric.nearestPointProj (movingSet c C ·) z`: if `C` is
nonempty, closed, and convex in a real Hilbert space and `‖c x - c y‖ ≤ lam * ‖x - y‖` for all
`x, y`, then `‖P_{c(x)+C}(z) - P_{c(y)+C}(z)‖ ≤ lam * ‖x - y‖` uniformly in `z`. -/
theorem norm_nearestPointProj_movingSet_sub_le {c : H → H} {C : Set H} {lam : ℝ}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hc : ∀ x y, ‖c x - c y‖ ≤ lam * ‖x - y‖) (x y z : H) :
    ‖Metric.nearestPointProj (movingSet c C x) z -
        Metric.nearestPointProj (movingSet c C y) z‖ ≤ lam * ‖x - y‖ :=
  (norm_nearestPointProj_movingSet_sub_le_norm_sub c hC_ne hC_closed hC_conv x y z).trans (hc x y)

end CompleteSpace

end NesterovScrimaliProjection

/-! ### 3. Moving-set Noor–Oettli unique solvability and step-window converse -/

section MovingSetUniqueSolvability

section StepWindowConverse

/-- In any nontrivial real inner product space, if `A` is `μ`-strongly monotone and `L`-Lipschitz
in norm, then `μ ≤ L`. -/
theorem le_of_isStronglyMonotoneOperator_of_lipschitz {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] {A : H → H} {μ L : ℝ}
    (hStrong : IsStronglyMonotoneOperator μ A) (hLip : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖) :
    μ ≤ L := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne H
  have hpos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)
  have hle : μ * ‖x - y‖ ^ 2 ≤ L * ‖x - y‖ ^ 2 :=
    calc μ * ‖x - y‖ ^ 2
        ≤ ⟪A x - A y, x - y⟫_ℝ := hStrong x y
      _ ≤ ‖A x - A y‖ * ‖x - y‖ := real_inner_le_norm _ _
      _ ≤ (L * ‖x - y‖) * ‖x - y‖ := mul_le_mul_of_nonneg_right (hLip x y) (norm_nonneg _)
      _ = L * ‖x - y‖ ^ 2 := by ring
  exact le_of_mul_le_mul_right hle hpos

/-- Reversibility of the squared Noor–Oettli step-size inequality under `lam < 1`: if
`0 < μ ≤ L`, `lam < 1`, and `|γ - μ / L ^ 2| < Real.sqrt (μ ^ 2 - L ^ 2 * lam * (2 - lam)) / L ^ 2`,
then `lam + Real.sqrt (1 - μ ^ 2 / L ^ 2) < 1`. -/
theorem add_sqrt_lt_one_of_qviStepWindow_of_lt_one {μ L lam γ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hlam : lam < 1)
    (hγ : |γ - μ / L ^ 2| < Real.sqrt (μ ^ 2 - L ^ 2 * lam * (2 - lam)) / L ^ 2) :
    lam + Real.sqrt (1 - μ ^ 2 / L ^ 2) < 1 := by
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
  set Δ : ℝ := μ ^ 2 - L ^ 2 * lam * (2 - lam)
  have hdiv_pos : 0 < Real.sqrt Δ / L ^ 2 := lt_of_le_of_lt (abs_nonneg _) hγ
  have hsqrt_pos : 0 < Real.sqrt Δ := by
    have hmul : 0 < Real.sqrt Δ / L ^ 2 * L ^ 2 := mul_pos hdiv_pos hL2
    rwa [div_mul_cancel₀ _ hL2.ne'] at hmul
  have hΔ : 0 < Δ := Real.sqrt_pos.mp hsqrt_pos
  have hrad : 0 ≤ 1 - μ ^ 2 / L ^ 2 := one_sub_sq_div_sq_nonneg hμ.le hμL
  have hid : L ^ 2 * ((1 - lam) ^ 2 - (1 - μ ^ 2 / L ^ 2)) = Δ := by
    have hne : L ^ 2 ≠ 0 := hL2.ne'
    dsimp only [Δ]
    field_simp
    ring
  have hsq : 1 - μ ^ 2 / L ^ 2 < (1 - lam) ^ 2 := by
    have hpos : 0 < (1 - lam) ^ 2 - (1 - μ ^ 2 / L ^ 2) :=
      pos_of_mul_pos_right (hid.symm ▸ hΔ) hL2.le
    linarith
  have h1mlam : 0 < 1 - lam := sub_pos.mpr hlam
  have hsqrt_lt : Real.sqrt (1 - μ ^ 2 / L ^ 2) < 1 - lam := by
    calc Real.sqrt (1 - μ ^ 2 / L ^ 2)
        < Real.sqrt ((1 - lam) ^ 2) := Real.sqrt_lt_sqrt hrad hsq
      _ = 1 - lam := Real.sqrt_sq h1mlam.le
  linarith

/-- Unconditional equivalence between `(lam < 1 ∧ |γ - μ / L ^ 2| < √Δ / L ^ 2)` and strict
forward-backward contraction `lam + √(1 - 2 * μ * γ + γ ^ 2 * L ^ 2) < 1` under `0 < μ ≤ L`,
without assuming `lam + √(1 - μ ^ 2 / L ^ 2) < 1` in advance. -/
theorem qviStepWindow_and_lt_one_iff {μ L lam γ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    lam < 1 ∧ |γ - μ / L ^ 2| < Real.sqrt (μ ^ 2 - L ^ 2 * lam * (2 - lam)) / L ^ 2 ↔
      lam + Real.sqrt (1 - 2 * μ * γ + γ ^ 2 * L ^ 2) < 1 := by
  constructor
  · rintro ⟨hlam, hγ⟩
    have hSmall := add_sqrt_lt_one_of_qviStepWindow_of_lt_one hμ hμL hlam hγ
    exact (qviStepWindow_iff hμ hμL hSmall).mp hγ
  · intro hcon
    have hlam : lam < 1 := lt_one_of_add_sqrt_lt_one hcon
    have hL : 0 < L := lt_of_lt_of_le hμ hμL
    have hle_quad : 1 - μ ^ 2 / L ^ 2 ≤ 1 - 2 * μ * γ + γ ^ 2 * L ^ 2 := by
      have hdiff : (1 - 2 * μ * γ + γ ^ 2 * L ^ 2) - (1 - μ ^ 2 / L ^ 2) =
          (γ * L - μ / L) ^ 2 := by
        have hne : L ≠ 0 := hL.ne'
        field_simp
        ring
      linarith [sq_nonneg (γ * L - μ / L)]
    have hSmall : lam + Real.sqrt (1 - μ ^ 2 / L ^ 2) < 1 := by
      have hsqrt_le : Real.sqrt (1 - μ ^ 2 / L ^ 2) ≤
          Real.sqrt (1 - 2 * μ * γ + γ ^ 2 * L ^ 2) := Real.sqrt_le_sqrt hle_quad
      linarith
    exact ⟨hlam, (qviStepWindow_iff hμ hμL hSmall).mpr hcon⟩

end StepWindowConverse

section HilbertMovingSet

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Explicit reduction of `qviForwardBackward (movingSet c C) A γ` to a single base-set projection
`c x + Metric.nearestPointProj C (x - γ • A x - c x)` in a real Hilbert space. -/
theorem qviForwardBackward_movingSet_of_isClosed_convex (c A : H → H) {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (γ : ℝ) (x : H) :
    qviForwardBackward (movingSet c C) A γ x =
      c x + Metric.nearestPointProj C (x - γ • A x - c x) := by
  rw [qviForwardBackward_apply,
    nearestPointProj_movingSet_of_isClosed_convex c hC_ne hC_closed hC_conv]

/-- Strict contraction of `qviForwardBackward (movingSet c C) A γ` on a real Hilbert space under
`0 ≤ lam`, `0 ≤ γ`, `‖c x - c y‖ ≤ lam * ‖x - y‖`, and
`lam + Real.sqrt (1 - 2 * μ * γ + γ ^ 2 * L ^ 2) < 1`. -/
theorem contractingWith_qviForwardBackward_movingSet {C : Set H} {c A : H → H} {μ L lam γ : ℝ}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hStrong : IsStronglyMonotoneOperator μ A)
    (hLip : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hlam : 0 ≤ lam) (hγ : 0 ≤ γ)
    (hc : ∀ x y, ‖c x - c y‖ ≤ lam * ‖x - y‖)
    (hSmallγ : lam + Real.sqrt (1 - 2 * μ * γ + γ ^ 2 * L ^ 2) < 1) :
    ContractingWith (Real.toNNReal (lam + Real.sqrt (1 - 2 * μ * γ + γ ^ 2 * L ^ 2)))
      (qviForwardBackward (movingSet c C) A γ) :=
  contractingWith_qviForwardBackward
    (fun x ↦ movingSet_nonempty c hC_ne x)
    (fun x ↦ isClosed_movingSet c hC_closed x)
    (fun x ↦ convex_movingSet c hC_conv x)
    hStrong hLip hlam hγ
    (fun x y z ↦ norm_nearestPointProj_movingSet_sub_le hC_ne hC_closed hC_conv hc x y z)
    hSmallγ

/-- **Nesterov–Scrimali unique-solvability theorem for moving-set QVIs**: in a real Hilbert space
`H`, if `A : H → H` is `μ`-strongly monotone (`0 < μ`) and `L`-Lipschitz (`0 < L`), `C ⊆ H` is
nonempty, closed, and convex, `c : H → H` is `lam`-Lipschitz (`0 ≤ lam`), and
`lam + Real.sqrt (1 - μ ^ 2 / L ^ 2) < 1`, then $\mathrm{QVI}(K_{c, C}, A)$ admits a unique
solution `xStar : H`. -/
theorem existsUnique_isQuasiVariationalInequalitySol_movingSet
    {C : Set H} {c A : H → H} {μ L lam : ℝ}
    (hμ : 0 < μ) (hL : 0 < L)
    (hStrong : IsStronglyMonotoneOperator μ A)
    (hLip : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C)
    (hlam : 0 ≤ lam)
    (hc : ∀ x y, ‖c x - c y‖ ≤ lam * ‖x - y‖)
    (hSmall : lam + Real.sqrt (1 - μ ^ 2 / L ^ 2) < 1) :
    ∃! xStar, IsQuasiVariationalInequalitySol (movingSet c C) A xStar :=
  existsUnique_isQuasiVariationalInequalitySol_of_add_sqrt_lt_one hμ hL hStrong hLip
    (fun x ↦ movingSet_nonempty c hC_ne x)
    (fun x ↦ isClosed_movingSet c hC_closed x)
    (fun x ↦ convex_movingSet c hC_conv x)
    hlam
    (fun x y z ↦ norm_nearestPointProj_movingSet_sub_le hC_ne hC_closed hC_conv hc x y z)
    hSmall

/-- Unique solvability of $\mathrm{QVI}(K_{c, C}, A)$ from the step-size window inequality when
paired explicitly with `lam < 1`. -/
theorem existsUnique_isQuasiVariationalInequalitySol_movingSet_of_qviStepWindow
    {C : Set H} {c A : H → H} {μ L lam γ : ℝ}
    (hμ : 0 < μ) (hL : 0 < L)
    (hStrong : IsStronglyMonotoneOperator μ A)
    (hLip : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hc : ∀ x y, ‖c x - c y‖ ≤ lam * ‖x - y‖)
    (hγ : |γ - μ / L ^ 2| < Real.sqrt (μ ^ 2 - L ^ 2 * lam * (2 - lam)) / L ^ 2) :
    ∃! xStar, IsQuasiVariationalInequalitySol (movingSet c C) A xStar := by
  rcases subsingleton_or_nontrivial H with hSub | hNontriv
  · obtain ⟨u₀, hu₀⟩ := hC_ne
    refine ⟨0, ?_, fun y _ ↦ Subsingleton.elim y 0⟩
    dsimp only
    rw [isQuasiVariationalInequalitySol_movingSet_iff]
    refine ⟨?_, fun u _ ↦ ?_⟩
    · rwa [Subsingleton.elim (0 - c 0) u₀]
    · rw [Subsingleton.elim (c 0 + u - 0) 0, inner_zero_right]
  · have hμL : μ ≤ L := le_of_isStronglyMonotoneOperator_of_lipschitz hStrong hLip
    exact existsUnique_isQuasiVariationalInequalitySol_movingSet hμ hL hStrong hLip
      hC_ne hC_closed hC_conv hlam0 hc
      (add_sqrt_lt_one_of_qviStepWindow_of_lt_one hμ hμL hlam1 hγ)

end HilbertMovingSet

end MovingSetUniqueSolvability

/-! ### 4. Closed-ball projection formulas and planar moving-ball witnesses -/

section NormedClosedBall

variable {E : Type*} [NormedAddCommGroup E]

/-- Inside the closed ball `Metric.closedBall (0 : E) r` (`‖z‖ ≤ r`), `Metric.nearestPointProj`
fixes `z`. -/
theorem nearestPointProj_closedBall_zero_of_norm_le {r : ℝ} {z : E} (hz : ‖z‖ ≤ r) :
    Metric.nearestPointProj (Metric.closedBall (0 : E) r) z = z :=
  Metric.nearestPointProj_of_mem (mem_closedBall_zero_iff.mpr hz)

end NormedClosedBall

section ClosedBallProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Explicit radial nearest-point projection onto `Metric.closedBall (0 : H) r` outside the ball:
in any real inner product space, if `0 < r` and `r ≤ ‖z‖`, then
`Metric.nearestPointProj (Metric.closedBall (0 : H) r) z = (r / ‖z‖) • z`. -/
theorem nearestPointProj_closedBall_zero_of_le_norm {r : ℝ} (hr : 0 < r) {z : H}
    (hz : r ≤ ‖z‖) :
    Metric.nearestPointProj (Metric.closedBall (0 : H) r) z = (r / ‖z‖) • z := by
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hr hz
  have hz_ne : ‖z‖ ≠ 0 := hz_pos.ne'
  set p : H := (r / ‖z‖) • z
  have hC_conv : Convex ℝ (Metric.closedBall (0 : H) r) := convex_closedBall 0 r
  have hp_mem_ball : p ∈ Metric.closedBall (0 : H) r := by
    rw [mem_closedBall_zero_iff]
    dsimp only [p]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hz_pos.le), div_mul_cancel₀ _ hz_ne]
  have hp_proj : p ∈ Metric.metricProjSet (Metric.closedBall (0 : H) r) z := by
    rw [Metric.mem_metricProjSet_iff_inner_le_zero hC_conv]
    refine ⟨hp_mem_ball, fun q hq ↦ ?_⟩
    have hq_norm : ‖q‖ ≤ r := mem_closedBall_zero_iff.mp hq
    have hzp : z - p = (1 - r / ‖z‖) • z := by
      dsimp only [p]
      rw [sub_smul, one_smul]
    have h1_nonneg : 0 ≤ 1 - r / ‖z‖ :=
      sub_nonneg.mpr ((div_le_one hz_pos).mpr hz)
    have hinner_nonpos : ⟪z, q - p⟫_ℝ ≤ 0 := by
      dsimp only [p]
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hdiv_sq : r / ‖z‖ * ‖z‖ ^ 2 = r * ‖z‖ := by
        field_simp
      have hcs : ⟪z, q⟫_ℝ ≤ r * ‖z‖ :=
        (real_inner_le_norm z q).trans
          ((mul_le_mul_of_nonneg_left hq_norm hz_pos.le).trans_eq (mul_comm _ _))
      linarith
    rw [hzp, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos h1_nonneg hinner_nonpos
  have hunp : z ∈ Metric.unpSet (Metric.closedBall (0 : H) r) := by
    rw [Metric.mem_unpSet_iff, Metric.hasUniqueNearestPoint_iff]
    exact ⟨p, hp_proj, fun q hq ↦
      (Metric.subsingleton_metricProjSet_of_convex hC_conv z) hq hp_proj⟩
  exact (Metric.eq_nearestPointProj_of_mem_unpSet hunp hp_proj).symm

/-- Complete piecewise formula for `Metric.nearestPointProj` onto `Metric.closedBall (0 : H) r`
(`0 < r`) in any real inner product space. -/
theorem nearestPointProj_closedBall_zero {r : ℝ} (hr : 0 < r) (z : H) :
    Metric.nearestPointProj (Metric.closedBall (0 : H) r) z =
      if ‖z‖ ≤ r then z else (r / ‖z‖) • z := by
  split_ifs with hle
  · exact nearestPointProj_closedBall_zero_of_norm_le hle
  · exact nearestPointProj_closedBall_zero_of_le_norm hr (le_of_not_ge hle)

/-- Explicit formula for `Metric.nearestPointProj` onto a moving ball
`movingSet c (Metric.closedBall 0 r) x` in a real Hilbert space when `0 < r` and
`r ≤ ‖z - c x‖`. -/
theorem nearestPointProj_movingSet_closedBall_zero_of_le_norm [CompleteSpace H] (c : H → H)
    {r : ℝ} (hr : 0 < r) (x : H) {z : H} (hz : r ≤ ‖z - c x‖) :
    Metric.nearestPointProj (movingSet c (Metric.closedBall (0 : H) r) x) z =
      c x + (r / ‖z - c x‖) • (z - c x) := by
  rw [nearestPointProj_movingSet_of_isClosed_convex c
    (Metric.nonempty_closedBall.mpr hr.le) Metric.isClosed_closedBall (convex_closedBall 0 r),
    nearestPointProj_closedBall_zero_of_le_norm hr hz]

/-- Exact characterization of solutions to the moving unit-ball QVI with center `x ↦ (2 : ℝ) • x`
and operator `id` in any real inner product space: `x` is a solution if and only if `x = 0` or
`‖x‖ = 1`. -/
theorem isQuasiVariationalInequalitySol_movingSet_two_smul_closedBall_iff {x : H} :
    IsQuasiVariationalInequalitySol
        (movingSet (fun y : H ↦ (2 : ℝ) • y) (Metric.closedBall 0 1)) id x ↔
      x = 0 ∨ ‖x‖ = 1 := by
  rw [isQuasiVariationalInequalitySol_movingSet_iff]
  have hsub1 : x - (2 : ℝ) • x = -x := by
    rw [two_smul]
    abel
  constructor
  · rintro ⟨hmem, hvi⟩
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · refine Or.inr ?_
      rw [hsub1, mem_closedBall_zero_iff, norm_neg] at hmem
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hx_ne : ‖x‖ ≠ 0 := hx_pos.ne'
      set w : H := -(‖x‖⁻¹ • x)
      have hw_mem : w ∈ Metric.closedBall (0 : H) 1 := by
        rw [mem_closedBall_zero_iff]
        dsimp only [w]
        rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
          inv_mul_cancel₀ hx_ne]
      have htest := hvi w hw_mem
      have hvec : (2 : ℝ) • x + w - x = x + w := by
        rw [two_smul]
        abel
      rw [id_eq, hvec, inner_add_right, real_inner_self_eq_norm_sq] at htest
      have hinner_w : ⟪x, w⟫_ℝ = -‖x‖ := by
        dsimp only [w]
        rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp
      rw [hinner_w] at htest
      have hge : 1 ≤ ‖x‖ := by nlinarith
      exact le_antisymm hmem hge
  · rintro (rfl | hnorm)
    · refine ⟨by simp, fun u _ ↦ by simp⟩
    · refine ⟨?_, fun u hu ↦ ?_⟩
      · rw [hsub1, mem_closedBall_zero_iff, norm_neg, hnorm]
      · have hu_norm : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
        have hvec : (2 : ℝ) • x + u - x = x + u := by
          rw [two_smul]
          abel
        rw [id_eq, hvec, inner_add_right, real_inner_self_eq_norm_sq, hnorm]
        have hcs : -⟪x, u⟫_ℝ ≤ 1 := by
          calc -⟪x, u⟫_ℝ
              ≤ |⟪x, u⟫_ℝ| := neg_le_abs _
            _ ≤ ‖x‖ * ‖u‖ := abs_real_inner_le_norm x u
            _ = ‖u‖ := by rw [hnorm, one_mul]
            _ ≤ 1 := hu_norm
        linarith

/-- In any real inner product space `H`, the solution set of
$\mathrm{QVI}(K_{2\cdot, \overline{B}(0, 1)}, \mathrm{id})$ equals `{0} ∪ Metric.sphere 0 1`. -/
theorem qviSolSet_movingSet_two_smul_closedBall :
    qviSolSet (movingSet (fun y : H ↦ (2 : ℝ) • y) (Metric.closedBall 0 1)) id =
      {0} ∪ Metric.sphere (0 : H) 1 := by
  ext x
  rw [mem_qviSolSet_iff, isQuasiVariationalInequalitySol_movingSet_two_smul_closedBall_iff,
    mem_union, mem_singleton_iff, mem_sphere_zero_iff_norm]

end ClosedBallProjection

section PlanarMovingBallWitnesses

/-- Planar affine contraction center `x ↦ (1 / 2) • x + 2 • e₀` on `EuclideanSpace ℝ (Fin 2)` for
the moving-ball boundary witness. -/
noncomputable def planarMovingBallCenter (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) • x + (2 : ℝ) • EuclideanSpace.single 0 1

/-- Function-level definitional unfolding of `Optimization.planarMovingBallCenter`. -/
theorem planarMovingBallCenter_def :
    planarMovingBallCenter =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) • x + (2 : ℝ) • EuclideanSpace.single 0 1 :=
  rfl

/-- Pointwise evaluation of `Optimization.planarMovingBallCenter`. -/
@[simp, grind =]
theorem planarMovingBallCenter_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarMovingBallCenter x = (1 / 2 : ℝ) • x + (2 : ℝ) • EuclideanSpace.single 0 1 :=
  rfl

/-- Exact `(1 / 2)`-Lipschitz difference norm of `Optimization.planarMovingBallCenter`. -/
theorem norm_planarMovingBallCenter_sub (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖planarMovingBallCenter x - planarMovingBallCenter y‖ = (1 / 2 : ℝ) * ‖x - y‖ := by
  rw [planarMovingBallCenter_apply, planarMovingBallCenter_apply,
    add_sub_add_right_eq_sub, ← smul_sub, norm_smul]
  norm_num

/-- Unique solvability of the moving-ball QVI on `EuclideanSpace ℝ (Fin 2)` with center
`planarMovingBallCenter` (`lam = 1 / 2 < 1`), base set `Metric.closedBall 0 1`, and `A = id`. -/
theorem existsUnique_isQuasiVariationalInequalitySol_planarMovingBallCenter :
    ∃! xStar : EuclideanSpace ℝ (Fin 2),
      IsQuasiVariationalInequalitySol
        (movingSet planarMovingBallCenter (Metric.closedBall 0 1)) id xStar :=
  existsUnique_isQuasiVariationalInequalitySol_movingSet
    (μ := 1) (L := 1) (lam := 1 / 2)
    one_pos one_pos isStronglyMonotoneOperator_one_id
    (fun _ _ ↦ by simp)
    (Metric.nonempty_closedBall.mpr zero_le_one)
    Metric.isClosed_closedBall
    (convex_closedBall 0 1)
    (by norm_num)
    (fun x y ↦ (norm_planarMovingBallCenter_sub x y).le)
    (by norm_num)

/-- At `xStar = 2 • e₀`, the relative position `xStar - planarMovingBallCenter xStar` equals
`-e₀`. -/
theorem sub_planarMovingBallCenter_two_single :
    (2 : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) -
        planarMovingBallCenter ((2 : ℝ) • EuclideanSpace.single 0 1) =
      -EuclideanSpace.single 0 1 := by
  rw [planarMovingBallCenter_apply, smul_smul]
  norm_num

/-- Boundary contact witness: at `xStar = 2 • e₀`, `‖xStar - planarMovingBallCenter xStar‖ = 1`. -/
theorem norm_sub_planarMovingBallCenter_two_single :
    ‖(2 : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) -
        planarMovingBallCenter ((2 : ℝ) • EuclideanSpace.single 0 1)‖ = 1 := by
  rw [sub_planarMovingBallCenter_two_single, norm_neg, PiLp.norm_single]
  norm_num

/-- Exact solution characterization for the planar moving-ball boundary witness: `xStar` solves
$\mathrm{QVI}(K_{\text{planarMovingBallCenter}, \overline{B}(0, 1)}, \mathrm{id})$ if and only if
`xStar = 2 • e₀`. -/
theorem isQuasiVariationalInequalitySol_planarMovingBallCenter_iff
    {xStar : EuclideanSpace ℝ (Fin 2)} :
    IsQuasiVariationalInequalitySol
        (movingSet planarMovingBallCenter (Metric.closedBall 0 1)) id xStar ↔
      xStar = (2 : ℝ) • EuclideanSpace.single 0 1 := by
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hSol : IsQuasiVariationalInequalitySol
      (movingSet planarMovingBallCenter (Metric.closedBall 0 1)) id ((2 : ℝ) • e₀) := by
    rw [isQuasiVariationalInequalitySol_movingSet_iff]
    refine ⟨?_, fun u hu ↦ ?_⟩
    · rw [mem_closedBall_zero_iff, norm_sub_planarMovingBallCenter_two_single]
    · have hu_norm : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
      have he₀_norm : ‖e₀‖ = 1 := by
        dsimp only [e₀]
        rw [PiLp.norm_single]
        norm_num
      have hvec : planarMovingBallCenter ((2 : ℝ) • e₀) + u - (2 : ℝ) • e₀ = e₀ + u := by
        rw [planarMovingBallCenter_apply, smul_smul]
        norm_num
        abel
      rw [id_eq, hvec, real_inner_smul_left, inner_add_right, real_inner_self_eq_norm_sq, he₀_norm]
      have hcs : -⟪e₀, u⟫_ℝ ≤ 1 := by
        calc -⟪e₀, u⟫_ℝ
            ≤ |⟪e₀, u⟫_ℝ| := neg_le_abs _
          _ ≤ ‖e₀‖ * ‖u‖ := abs_real_inner_le_norm e₀ u
          _ = ‖u‖ := by rw [he₀_norm, one_mul]
          _ ≤ 1 := hu_norm
      linarith
  exact ⟨fun hx ↦
      existsUnique_isQuasiVariationalInequalitySol_planarMovingBallCenter.unique hx hSol,
    fun h ↦ h ▸ hSol⟩

/-- The solution set of
$\mathrm{QVI}(K_{\text{planarMovingBallCenter}, \overline{B}(0, 1)}, \mathrm{id})$ is
`{2 • e₀}`. -/
theorem qviSolSet_planarMovingBallCenter :
    qviSolSet (movingSet planarMovingBallCenter (Metric.closedBall 0 1)) id =
      {(2 : ℝ) • EuclideanSpace.single 0 1} := by
  ext xStar
  rw [mem_qviSolSet_iff, isQuasiVariationalInequalitySol_planarMovingBallCenter_iff,
    mem_singleton_iff]

/-- Positive moving-ball contraction witness for center `x ↦ (1 / 2) • x + e₀` on
`EuclideanSpace ℝ (Fin 2)` with base set `Metric.closedBall 0 1` and operator `id`. -/
theorem existsUnique_isQuasiVariationalInequalitySol_movingSet_half_add_single :
    ∃! xStar : EuclideanSpace ℝ (Fin 2),
      IsQuasiVariationalInequalitySol
        (movingSet (fun x : EuclideanSpace ℝ (Fin 2) ↦
            (1 / 2 : ℝ) • x + EuclideanSpace.single 0 1)
          (Metric.closedBall 0 1)) id xStar :=
  existsUnique_isQuasiVariationalInequalitySol_movingSet
    (μ := 1) (L := 1) (lam := 1 / 2)
    one_pos one_pos isStronglyMonotoneOperator_one_id
    (fun _ _ ↦ by simp)
    (Metric.nonempty_closedBall.mpr zero_le_one)
    Metric.isClosed_closedBall
    (convex_closedBall 0 1)
    (by norm_num)
    (fun x y ↦ by
      rw [add_sub_add_right_eq_sub, ← smul_sub, norm_smul]
      norm_num)
    (by norm_num)

/-- Solution characterization for the planar moving unit ball with center
`x ↦ (1 / 2) • x + e₀` and operator `id`: `xStar` is a solution if and only if `xStar = 0`. -/
theorem isQuasiVariationalInequalitySol_movingSet_half_add_single_iff
    {xStar : EuclideanSpace ℝ (Fin 2)} :
    IsQuasiVariationalInequalitySol
        (movingSet (fun x : EuclideanSpace ℝ (Fin 2) ↦
            (1 / 2 : ℝ) • x + EuclideanSpace.single 0 1)
          (Metric.closedBall 0 1)) id xStar ↔
      xStar = 0 := by
  have hSol0 : IsQuasiVariationalInequalitySol
      (movingSet (fun x : EuclideanSpace ℝ (Fin 2) ↦
          (1 / 2 : ℝ) • x + EuclideanSpace.single 0 1)
        (Metric.closedBall 0 1)) id 0 := by
    rw [isQuasiVariationalInequalitySol_movingSet_iff]
    refine ⟨?_, fun _ _ ↦ by simp⟩
    rw [mem_closedBall_zero_iff, smul_zero, zero_add, zero_sub, norm_neg,
      PiLp.norm_single]
    norm_num
  exact ⟨fun hx ↦
      existsUnique_isQuasiVariationalInequalitySol_movingSet_half_add_single.unique hx hSol0,
    fun h ↦ h ▸ hSol0⟩

/-- Strict positivity of the quadratic step-size discriminant `(1 : ℝ) ^ 2 - 1 ^ 2 * 2 * (2 - 2)`
at `μ = 1`, `L = 1`, and `lam = 2`. -/
theorem planarMovingBallTwoSmul_discriminant_pos :
    0 < (1 : ℝ) ^ 2 - 1 ^ 2 * 2 * (2 - 2) := by
  norm_num

/-- At `μ = 1`, `L = 1`, `lam = 2`, and `γ = 1`, the squared step-size window inequality
`|(1 : ℝ) - 1 / 1 ^ 2| < √(1 ^ 2 - 1 ^ 2 * 2 * (2 - 2)) / 1 ^ 2` holds strictly. -/
theorem planarMovingBallTwoSmul_stepWindow :
    |(1 : ℝ) - 1 / 1 ^ 2| < Real.sqrt (1 ^ 2 - 1 ^ 2 * 2 * (2 - 2)) / 1 ^ 2 := by
  norm_num

/-- The origin `0` solves the planar moving-ball QVI with center `x ↦ (2 : ℝ) • x`, base set
`Metric.closedBall 0 1`, and operator `id`. -/
theorem isQuasiVariationalInequalitySol_planarMovingBall_two_smul_zero :
    IsQuasiVariationalInequalitySol
      (movingSet (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • x) (Metric.closedBall 0 1))
      id 0 :=
  isQuasiVariationalInequalitySol_movingSet_two_smul_closedBall_iff.mpr (Or.inl rfl)

/-- Every unit vector `u` (`‖u‖ = 1`) in `EuclideanSpace ℝ (Fin 2)` solves the moving-ball QVI
with center `x ↦ (2 : ℝ) • x`, base set `Metric.closedBall 0 1`, and operator `id`. -/
theorem isQuasiVariationalInequalitySol_planarMovingBall_two_smul_of_norm_eq_one
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    IsQuasiVariationalInequalitySol
      (movingSet (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • x) (Metric.closedBall 0 1))
      id u :=
  isQuasiVariationalInequalitySol_movingSet_two_smul_closedBall_iff.mpr (Or.inr hu)

/-- Both standard basis vectors `EuclideanSpace.single i 1` (`i : Fin 2`) solve the planar
moving-ball QVI with center `x ↦ (2 : ℝ) • x`. -/
theorem isQuasiVariationalInequalitySol_planarMovingBall_two_smul_single (i : Fin 2) :
    IsQuasiVariationalInequalitySol
      (movingSet (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • x) (Metric.closedBall 0 1))
      id (EuclideanSpace.single i 1) := by
  apply isQuasiVariationalInequalitySol_planarMovingBall_two_smul_of_norm_eq_one
  rw [PiLp.norm_single]
  norm_num

/-- Both negated standard basis vectors `-EuclideanSpace.single i 1` (`i : Fin 2`) solve the planar
moving-ball QVI with center `x ↦ (2 : ℝ) • x`. -/
theorem isQuasiVariationalInequalitySol_planarMovingBall_two_smul_neg_single (i : Fin 2) :
    IsQuasiVariationalInequalitySol
      (movingSet (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • x) (Metric.closedBall 0 1))
      id (-EuclideanSpace.single i 1) := by
  apply isQuasiVariationalInequalitySol_planarMovingBall_two_smul_of_norm_eq_one
  rw [norm_neg, PiLp.norm_single]
  norm_num

/-- The midpoint `(1 / 2) • e₀` of the two solutions `0` and `e₀` does not solve the planar
moving-ball QVI with center `x ↦ (2 : ℝ) • x`. -/
theorem not_isQuasiVariationalInequalitySol_planarMovingBall_two_smul_half_single :
    ¬ IsQuasiVariationalInequalitySol
        (movingSet (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • x) (Metric.closedBall 0 1))
        id ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) := by
  rw [isQuasiVariationalInequalitySol_movingSet_two_smul_closedBall_iff]
  have hnorm : ‖(1 / 2 : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))‖ = 1 / 2 := by
    rw [norm_smul, PiLp.norm_single]
    norm_num
  rintro (hzero | hone)
  · rw [hzero, norm_zero] at hnorm
    norm_num at hnorm
  · rw [hnorm] at hone
    norm_num at hone

/-- Non-convexity of the moving-ball QVI solution set at `lam = 2`: on `EuclideanSpace ℝ (Fin 2)`
with `C = Metric.closedBall 0 1` and `c x = (2 : ℝ) • x`, `qviSolSet` is not convex. -/
theorem not_convex_qviSolSet_planarMovingBall_two_smul :
    ¬ Convex ℝ
        (qviSolSet
          (movingSet (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • x) (Metric.closedBall 0 1))
          id) := by
  intro hConv
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ qviSolSet
      (movingSet (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • x) (Metric.closedBall 0 1)) id :=
    isQuasiVariationalInequalitySol_planarMovingBall_two_smul_zero
  have he₀ : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) ∈ qviSolSet
      (movingSet (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • x) (Metric.closedBall 0 1)) id :=
    isQuasiVariationalInequalitySol_planarMovingBall_two_smul_single 0
  have hmid := hConv h0 he₀ (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  rw [smul_zero, zero_add, mem_qviSolSet_iff] at hmid
  exact not_isQuasiVariationalInequalitySol_planarMovingBall_two_smul_half_single hmid

/-- Sharpness of `lam < 1` in the squared step-size criterion: on `EuclideanSpace ℝ (Fin 2)` with
`C = Metric.closedBall 0 1`, `A = id` (`μ = L = 1`), `c x = (2 : ℝ) • x` (`lam = 2`), and `γ = 1`,
both the step-size discriminant `(1 : ℝ) ^ 2 - 1 ^ 2 * 2 * (2 - 2) > 0` and the step-size window
`|1 - 1 / 1 ^ 2| < √(1 ^ 2 - 1 ^ 2 * 2 * (2 - 2)) / 1 ^ 2` hold, yet `0` and
`EuclideanSpace.single 0 1 ≠ 0` are distinct solutions of $\mathrm{QVI}(K_{c, C}, \mathrm{id})$. -/
theorem exists_multiple_isQuasiVariationalInequalitySol_movingSet_at_lam_two :
    IsStronglyMonotoneOperator 1 (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ∧
      (∀ x y : EuclideanSpace ℝ (Fin 2), ‖id x - id y‖ ≤ 1 * ‖x - y‖) ∧
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty ∧
      IsClosed (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      Convex ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      (∀ x y : EuclideanSpace ℝ (Fin 2), ‖(2 : ℝ) • x - (2 : ℝ) • y‖ ≤ 2 * ‖x - y‖) ∧
      0 < (1 : ℝ) ^ 2 - 1 ^ 2 * 2 * (2 - 2) ∧
      |(1 : ℝ) - 1 / 1 ^ 2| < Real.sqrt (1 ^ 2 - 1 ^ 2 * 2 * (2 - 2)) / 1 ^ 2 ∧
      IsQuasiVariationalInequalitySol
        (movingSet (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • x) (Metric.closedBall 0 1))
        id 0 ∧
      IsQuasiVariationalInequalitySol
        (movingSet (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • x) (Metric.closedBall 0 1))
        id (EuclideanSpace.single 0 1) ∧
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
  refine ⟨isStronglyMonotoneOperator_one_id,
    fun _ _ ↦ by simp,
    Metric.nonempty_closedBall.mpr zero_le_one,
    Metric.isClosed_closedBall,
    convex_closedBall 0 1,
    fun x y ↦ ?_,
    planarMovingBallTwoSmul_discriminant_pos,
    planarMovingBallTwoSmul_stepWindow,
    isQuasiVariationalInequalitySol_planarMovingBall_two_smul_zero,
    isQuasiVariationalInequalitySol_planarMovingBall_two_smul_single 0,
    ?_⟩
  · rw [← smul_sub, norm_smul]
    norm_num
  · intro h
    have hnorm : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))‖ = 0 := by
      rw [h, norm_zero]
    rw [PiLp.norm_single] at hnorm
    norm_num at hnorm

end PlanarMovingBallWitnesses

end Optimization
