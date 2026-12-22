module

public import PaperLib.Analysis.PorousMedium.CrandallLiggett
public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Accretive and `m`-Accretive Set-Valued Operators in Normed Spaces

Banach- and normed-space theory of accretive and $m$-accretive set-valued operators
$A : X \to \mathcal{P}(X)$ following Kato (1967) and Browder (1967):

1. **Set-valued & selected resolvent identities**: domain and range characterizations for
   `setResolvent A γ = (Id + γ A)⁻¹` and general algebraic membership, inclusion, zero-set, and
   affine-combination identities for `resolvent A γ` on
   `operatorRange (opAdd (ofFun id) (opSmul γ A))`.
2. **Accretive and $m$-accretive predicates**: `IsAccretive` and `IsMAccretive` on real seminormed
   spaces, together with restricted single-valuedness, $1$-Lipschitz bounds, fixed-point / zero-set
   equivalences, the resolvent identity, and stepsize perturbation estimates on real normed spaces.
3. **Unrestricted $m$-accretive resolvent calculus & Crandall–Liggett bridge**: global resolvent
   membership, graph/domain parametrizations, closedness of `zeroSet A`, `graph A`, and `A x`,
   maximal accretivity, `PorousMedium.IsAccretiveResolvent (resolvent A)`, and inclusion of
   `effectiveDomain A` in `PorousMedium.accretiveDomain (resolvent A)`.
4. **Algebraic closure, Kato–Browder stepsize propagation, Hilbert equivalence & contractions**:
   closure under `opSmul`, `shiftValOp`, and `shiftArgOp`; equivalence of surjectivity of
   `Id + γ₀ A` at a single `γ₀ > 0` with full $m$-accretivity on Banach spaces; equivalences
   `IsAccretive A ↔ IsSetMonotone A` on inner product spaces and
   `IsMAccretive A ↔ IsMaximalMonotone A` on Hilbert spaces; and accretivity / $m$-accretivity of
   nonexpansive displacements `ofFun (fun x ↦ x - T x)` via Banach's contraction theorem.
5. **Non-Hilbert Banach witnesses & sharpness counterexamples**: nonlinear $m$-accretive operators
   on `ℝ × ℝ` (whose $\ell^\infty$ product norm violates the parallelogram law) and on the
   infinite-dimensional non-reflexive sequence space `lp (fun _ : ℕ ↦ ℝ) 1`, plus separation
   witnesses for `IsAccretive` vs `IsMAccretive`, non-accretive operators, and negative stepsizes.

## Main declarations

- **Set-valued & selected resolvent identities**: `MonotoneOperator.effectiveDomain_setResolvent`,
  `MonotoneOperator.operatorRange_setResolvent`,
  `MonotoneOperator.mem_operatorRange_id_add_opSmul_iff`,
  `MonotoneOperator.resolvent_mem_setResolvent_of_mem_operatorRange`,
  `MonotoneOperator.resolvent_spec_of_mem_operatorRange`,
  `MonotoneOperator.sub_resolvent_mem_of_mem_operatorRange`,
  `MonotoneOperator.resolvent_mem_effectiveDomain_of_mem_operatorRange`,
  `MonotoneOperator.mem_operatorRange_id_add_opSmul_of_mem_zeroSet`,
  `MonotoneOperator.resolvent_mem_setResolvent_combo_of_mem_operatorRange`,
  `MonotoneOperator.combo_mem_operatorRange_of_mem_operatorRange`.
- **Accretive & $m$-accretive predicates**: `MonotoneOperator.IsAccretive`,
  `MonotoneOperator.isAccretive_def`, `MonotoneOperator.isAccretive_iff`,
  `MonotoneOperator.isAccretive_iff_nonneg`, `MonotoneOperator.IsMAccretive`,
  `MonotoneOperator.isMAccretive_def`, `MonotoneOperator.isMAccretive_iff`,
  `MonotoneOperator.IsMAccretive.isAccretive`,
  `MonotoneOperator.IsMAccretive.operatorRange_eq_univ`,
  `MonotoneOperator.IsMAccretive.mem_operatorRange`,
  `MonotoneOperator.IsMAccretive.exists_mem_add_smul_eq`.
- **Accretive resolvent theory**: `MonotoneOperator.IsAccretive.norm_sub_le_of_mem_setResolvent`,
  `MonotoneOperator.IsAccretive.norm_resolvent_sub_le`,
  `MonotoneOperator.IsAccretive.lipschitzOnWith_one_resolvent`,
  `MonotoneOperator.IsAccretive.subsingleton_setResolvent`,
  `MonotoneOperator.IsAccretive.isAtMostSingleValued_setResolvent`,
  `MonotoneOperator.IsAccretive.existsUnique_mem_setResolvent`,
  `MonotoneOperator.IsAccretive.eq_resolvent_iff_mem_setResolvent`,
  `MonotoneOperator.IsAccretive.setResolvent_eq_singleton_resolvent`,
  `MonotoneOperator.IsAccretive.resolvent_eq_self_of_mem_zeroSet`,
  `MonotoneOperator.IsAccretive.resolvent_eq_self_iff_mem_zeroSet`,
  `MonotoneOperator.IsAccretive.fixedPoints_inter_operatorRange_eq_zeroSet`,
  `MonotoneOperator.IsAccretive.resolvent_eq_resolvent_combo`,
  `MonotoneOperator.IsAccretive.norm_resolvent_sub_resolvent_le`.
- **Unrestricted $m$-accretive resolvent API & Crandall–Liggett bridge**:
  `MonotoneOperator.IsMAccretive.resolvent_mem_setResolvent`,
  `MonotoneOperator.IsMAccretive.resolvent_spec`, `MonotoneOperator.IsMAccretive.sub_resolvent_mem`,
  `MonotoneOperator.IsMAccretive.resolvent_mem_effectiveDomain`,
  `MonotoneOperator.IsMAccretive.norm_resolvent_sub_le`,
  `MonotoneOperator.IsMAccretive.lipschitzWith_one_resolvent`,
  `MonotoneOperator.IsMAccretive.eq_resolvent_iff_mem_setResolvent`,
  `MonotoneOperator.IsMAccretive.setResolvent_eq_singleton_resolvent`,
  `MonotoneOperator.IsMAccretive.setResolvent_eq_ofFun_resolvent`,
  `MonotoneOperator.IsMAccretive.eq_of_resolvent_eq`,
  `MonotoneOperator.IsMAccretive.effectiveDomain_eq_range_resolvent`,
  `MonotoneOperator.IsMAccretive.graph_eq_range_resolvent`,
  `MonotoneOperator.IsMAccretive.isFixedPt_resolvent_iff`,
  `MonotoneOperator.IsMAccretive.fixedPoints_resolvent`,
  `MonotoneOperator.IsMAccretive.isClosed_zeroSet`, `MonotoneOperator.IsMAccretive.isClosed_graph`,
  `MonotoneOperator.IsMAccretive.isClosed_apply`, `MonotoneOperator.IsMAccretive.mem_of_accretive`,
  `MonotoneOperator.IsMAccretive.resolvent_eq_resolvent_combo`,
  `MonotoneOperator.IsMAccretive.norm_resolvent_sub_resolvent_le`,
  `MonotoneOperator.IsMAccretive.isAccretiveResolvent`,
  `MonotoneOperator.IsMAccretive.hasBoundedGeneratorAt_of_mem`,
  `MonotoneOperator.IsMAccretive.effectiveDomain_subset_accretiveDomain`.
- **Closure, Kato–Browder propagation, Hilbert equivalence & contractions**:
  `MonotoneOperator.IsAccretive.opSmul`, `MonotoneOperator.IsAccretive.shiftValOp`,
  `MonotoneOperator.IsAccretive.shiftArgOp`, `MonotoneOperator.IsMAccretive.opSmul`,
  `MonotoneOperator.IsMAccretive.shiftValOp`, `MonotoneOperator.IsMAccretive.shiftArgOp`,
  `MonotoneOperator.IsMAccretive.resolvent_opSmul`,
  `MonotoneOperator.IsMAccretive.resolvent_shiftValOp`,
  `MonotoneOperator.IsMAccretive.resolvent_shiftArgOp`,
  `MonotoneOperator.IsAccretive.isMAccretive_of_operatorRange_eq_univ`,
  `MonotoneOperator.IsAccretive.isMAccretive_iff_exists_pos_operatorRange_eq_univ`,
  `MonotoneOperator.IsAccretive.isMAccretive_iff_operatorRange_one_eq_univ`,
  `MonotoneOperator.isAccretive_iff_isSetMonotone`, `MonotoneOperator.IsSetMonotone.isAccretive`,
  `MonotoneOperator.IsAccretive.isSetMonotone`,
  `MonotoneOperator.isMAccretive_iff_isMaximalMonotone`,
  `MonotoneOperator.IsMaximalMonotone.isMAccretive`,
  `MonotoneOperator.IsMAccretive.isMaximalMonotone`,
  `MonotoneOperator.zeroSet_ofFun_sub_eq_fixedPoints`,
  `MonotoneOperator.isAccretive_ofFun_sub_of_lipschitzWith_one`,
  `MonotoneOperator.isMAccretive_ofFun_sub_of_lipschitzWith_one`,
  `MonotoneOperator.isAccretive_ofFun_id`, `MonotoneOperator.isMAccretive_ofFun_id`.
- **Witnesses & counterexamples**: `MonotoneOperator.prodMaxNormMap`,
  `MonotoneOperator.prodMaxNormMap_def`, `MonotoneOperator.prodMaxNormMap_apply`,
  `MonotoneOperator.lipschitzWith_one_prodMaxNormMap`,
  `MonotoneOperator.isMAccretive_ofFun_sub_prodMaxNormMap`,
  `MonotoneOperator.zeroSet_ofFun_sub_prodMaxNormMap`,
  `MonotoneOperator.not_parallelogram_law_prod_real`,
  `MonotoneOperator.exists_nonHilbert_banach_isMAccretive_prod`,
  `MonotoneOperator.not_finiteDimensional_lp_one_nat`,
  `MonotoneOperator.not_parallelogram_law_lp_one_nat`,
  `MonotoneOperator.exists_infiniteDimensional_nonHilbert_isMAccretive_lp_one`,
  `MonotoneOperator.exists_isAccretive_not_isMAccretive`,
  `MonotoneOperator.not_isAccretive_ofFun_neg_id`,
  `MonotoneOperator.exists_not_isAccretive_not_subsingleton_setResolvent`,
  `MonotoneOperator.setResolvent_ofFun_id_neg_one_zero_eq_univ`,
  `MonotoneOperator.exists_isMAccretive_not_subsingleton_setResolvent_neg`.

## References

* Paulo Firmino, Laurentiu Leustean, *Quantitative asymptotic regularity of the VAM iteration
  with error terms for m-accretive operators in Banach spaces*, arXiv:2402.17947 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace MonotoneOperator

/-! ### 1. Domain, Range, and Algebraic Selection Identities for Set-Valued Resolvents -/

section SetResolventDomRan

section Monoid

variable {X : Type*} [AddCommMonoid X] [Module ℝ X]

/-- Membership in the range $\mathrm{ran}(\mathrm{Id} + \gamma A)$ is equivalent to the existence
of $y \in X$ and $u \in A(y)$ satisfying $y + \gamma u = x$. -/
@[grind =]
theorem mem_operatorRange_id_add_opSmul_iff {A : X → Set X} {γ : ℝ} {x : X} :
    x ∈ operatorRange (opAdd (ofFun id) (opSmul γ A)) ↔ ∃ y : X, ∃ u ∈ A y, y + γ • u = x := by
  simp only [mem_operatorRange_iff, mem_opAdd_iff, mem_ofFun_iff, id_eq, mem_opSmul_iff]
  exact ⟨fun ⟨y, _, rfl, _, ⟨u, hu, rfl⟩, h⟩ ↦ ⟨y, u, hu, h⟩,
    fun ⟨y, u, hu, h⟩ ↦ ⟨y, y, rfl, γ • u, ⟨u, hu, rfl⟩, h⟩⟩

/-- The effective domain of the set-valued resolvent $J_{\gamma A} = (\mathrm{Id} + \gamma A)^{-1}$
equals the operator range $\mathrm{ran}(\mathrm{Id} + \gamma A)$. -/
@[simp]
theorem effectiveDomain_setResolvent (A : X → Set X) (γ : ℝ) :
    effectiveDomain (setResolvent A γ) = operatorRange (opAdd (ofFun id) (opSmul γ A)) :=
  rfl

/-- The operator range of the set-valued resolvent $J_{\gamma A} = (\mathrm{Id} + \gamma A)^{-1}$
equals the effective domain $\mathrm{dom}(A)$. -/
@[simp]
theorem operatorRange_setResolvent (A : X → Set X) (γ : ℝ) :
    operatorRange (setResolvent A γ) = effectiveDomain A := by
  ext y
  simp only [mem_operatorRange_iff, mem_setResolvent_iff, mem_effectiveDomain_iff, Set.Nonempty]
  exact ⟨fun ⟨_, u, hu, _⟩ ↦ ⟨u, hu⟩, fun ⟨u, hu⟩ ↦ ⟨y + γ • u, u, hu, rfl⟩⟩

/-- Whenever $x \in \mathrm{ran}(\mathrm{Id} + \gamma A)$, the selected resolvent `resolvent A γ x`
satisfies the resolvent equation $\exists u \in A(\mathcal{J}_{\gamma A}(x)),\,
\mathcal{J}_{\gamma A}(x) + \gamma u = x$. -/
theorem resolvent_spec_of_mem_operatorRange {A : X → Set X} {γ : ℝ} {x : X}
    (hx : x ∈ operatorRange (opAdd (ofFun id) (opSmul γ A))) :
    ∃ u ∈ A (resolvent A γ x), resolvent A γ x + γ • u = x :=
  resolvent_spec_of_exists (mem_operatorRange_id_add_opSmul_iff.mp hx)

/-- Whenever $x \in \mathrm{ran}(\mathrm{Id} + \gamma A)$, `resolvent A γ x` belongs to
`setResolvent A γ x`. -/
theorem resolvent_mem_setResolvent_of_mem_operatorRange {A : X → Set X} {γ : ℝ} {x : X}
    (hx : x ∈ operatorRange (opAdd (ofFun id) (opSmul γ A))) :
    resolvent A γ x ∈ setResolvent A γ x :=
  mem_setResolvent_iff.mpr (resolvent_spec_of_mem_operatorRange hx)

/-- Whenever $x \in \mathrm{ran}(\mathrm{Id} + \gamma A)$, `resolvent A γ x` belongs to
`effectiveDomain A`. -/
theorem resolvent_mem_effectiveDomain_of_mem_operatorRange {A : X → Set X} {γ : ℝ} {x : X}
    (hx : x ∈ operatorRange (opAdd (ofFun id) (opSmul γ A))) :
    resolvent A γ x ∈ effectiveDomain A := by
  obtain ⟨u, hu, _⟩ := resolvent_spec_of_mem_operatorRange hx
  exact ⟨u, hu⟩

/-- Every zero $z \in \mathrm{zer}(A)$ belongs to $\mathrm{ran}(\mathrm{Id} + \gamma A)$ for every
stepsize $\gamma \in \mathbb{R}$. -/
theorem mem_operatorRange_id_add_opSmul_of_mem_zeroSet {A : X → Set X} (γ : ℝ) {z : X}
    (hz : z ∈ zeroSet A) :
    z ∈ operatorRange (opAdd (ofFun id) (opSmul γ A)) :=
  mem_operatorRange_id_add_opSmul_iff.mpr ⟨z, 0, mem_zeroSet_iff.mp hz, by simp⟩

end Monoid

section Group

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- For $\gamma \ne 0$ and $x \in \mathrm{ran}(\mathrm{Id} + \gamma A)$, the Yosida residual
$\gamma^{-1}(x - \mathcal{J}_{\gamma A}(x))$ belongs to $A(\mathcal{J}_{\gamma A}(x))$. -/
theorem sub_resolvent_mem_of_mem_operatorRange {A : X → Set X} {γ : ℝ} (hγ : γ ≠ 0) {x : X}
    (hx : x ∈ operatorRange (opAdd (ofFun id) (opSmul γ A))) :
    γ⁻¹ • (x - resolvent A γ x) ∈ A (resolvent A γ x) :=
  (mem_setResolvent_iff_mem hγ).mp (resolvent_mem_setResolvent_of_mem_operatorRange hx)

/-- Algebraic resolvent-combination inclusion: if $\lambda \ne 0$, $\gamma \in \mathbb{R}$, and
$x \in \mathrm{ran}(\mathrm{Id} + \lambda A)$, then `resolvent A lam x` belongs to
`setResolvent A γ ((γ / lam) • x + (1 - γ / lam) • resolvent A lam x)`. -/
theorem resolvent_mem_setResolvent_combo_of_mem_operatorRange {A : X → Set X} {lam : ℝ}
    (hlam : lam ≠ 0) (γ : ℝ) {x : X}
    (hx : x ∈ operatorRange (opAdd (ofFun id) (opSmul lam A))) :
    resolvent A lam x ∈
      setResolvent A γ ((γ / lam) • x + (1 - γ / lam) • resolvent A lam x) := by
  refine mem_setResolvent_iff.mpr ⟨lam⁻¹ • (x - resolvent A lam x),
    sub_resolvent_mem_of_mem_operatorRange hlam hx, ?_⟩
  rw [smul_smul, ← div_eq_mul_inv, smul_sub, sub_smul, one_smul]
  abel

/-- If $\lambda \ne 0$, $\gamma \in \mathbb{R}$, and $x \in \mathrm{ran}(\mathrm{Id} + \lambda A)$,
then $(\gamma / \lambda) x + (1 - \gamma / \lambda) \mathcal{J}_{\lambda A}(x)$ belongs to
$\mathrm{ran}(\mathrm{Id} + \gamma A)$. -/
theorem combo_mem_operatorRange_of_mem_operatorRange {A : X → Set X} {lam : ℝ}
    (hlam : lam ≠ 0) (γ : ℝ) {x : X}
    (hx : x ∈ operatorRange (opAdd (ofFun id) (opSmul lam A))) :
    (γ / lam) • x + (1 - γ / lam) • resolvent A lam x ∈
      operatorRange (opAdd (ofFun id) (opSmul γ A)) := by
  rw [← effectiveDomain_setResolvent]
  exact ⟨resolvent A lam x, resolvent_mem_setResolvent_combo_of_mem_operatorRange hlam γ hx⟩

end Group

end SetResolventDomRan

/-! ### 2. Accretive and $m$-Accretive Predicates -/

section AccretiveDefs

variable {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X]

/-- A set-valued operator $A : X \to \mathcal{P}(X)$ on a real seminormed space is *accretive*
(Kato 1967, Browder 1967) if $\|x - y\| \le \|(x - y) + \gamma (u - v)\|$ for all
$(x, u), (y, v) \in \mathrm{gra}(A)$ and all $\gamma > 0$. -/
def IsAccretive (A : X → Set X) : Prop :=
  ∀ ⦃x y u v : X⦄, u ∈ A x → v ∈ A y → ∀ ⦃γ : ℝ⦄, 0 < γ → ‖x - y‖ ≤ ‖x - y + γ • (u - v)‖

/-- Definitional unfolding of `MonotoneOperator.IsAccretive`. -/
theorem isAccretive_def (A : X → Set X) :
    IsAccretive A =
      (∀ ⦃x y u v : X⦄, u ∈ A x → v ∈ A y →
        ∀ ⦃γ : ℝ⦄, 0 < γ → ‖x - y‖ ≤ ‖x - y + γ • (u - v)‖) :=
  rfl

/-- Logical equivalence characterizing `MonotoneOperator.IsAccretive`. -/
@[simp, grind =]
theorem isAccretive_iff {A : X → Set X} :
    IsAccretive A ↔
      ∀ ⦃x y u v : X⦄, u ∈ A x → v ∈ A y →
        ∀ ⦃γ : ℝ⦄, 0 < γ → ‖x - y‖ ≤ ‖x - y + γ • (u - v)‖ :=
  Iff.rfl

/-- Accretivity tested over $\gamma > 0$ is equivalent to testing over all $\gamma \ge 0$. -/
theorem isAccretive_iff_nonneg {A : X → Set X} :
    IsAccretive A ↔
      ∀ ⦃x y u v : X⦄, u ∈ A x → v ∈ A y →
        ∀ ⦃γ : ℝ⦄, 0 ≤ γ → ‖x - y‖ ≤ ‖x - y + γ • (u - v)‖ := by
  refine ⟨fun hA x y u v hu hv γ hγ ↦ ?_, fun h x y u v hu hv γ hγ ↦ h hu hv hγ.le⟩
  rcases hγ.eq_or_lt with rfl | hγ_pos
  · simp
  · exact hA hu hv hγ_pos

/-- A set-valued operator $A : X \to \mathcal{P}(X)$ on a real seminormed space is *$m$-accretive*
if it is accretive and $\mathrm{ran}(\mathrm{Id} + \gamma A) = X$ for every $\gamma > 0$. -/
def IsMAccretive (A : X → Set X) : Prop :=
  IsAccretive A ∧ ∀ ⦃γ : ℝ⦄, 0 < γ → operatorRange (opAdd (ofFun id) (opSmul γ A)) = Set.univ

/-- Definitional unfolding of `MonotoneOperator.IsMAccretive`. -/
theorem isMAccretive_def (A : X → Set X) :
    IsMAccretive A =
      (IsAccretive A ∧
        ∀ ⦃γ : ℝ⦄, 0 < γ → operatorRange (opAdd (ofFun id) (opSmul γ A)) = Set.univ) :=
  rfl

/-- Logical equivalence characterizing `MonotoneOperator.IsMAccretive`. -/
@[simp, grind =]
theorem isMAccretive_iff {A : X → Set X} :
    IsMAccretive A ↔
      IsAccretive A ∧
        ∀ ⦃γ : ℝ⦄, 0 < γ → operatorRange (opAdd (ofFun id) (opSmul γ A)) = Set.univ :=
  Iff.rfl

/-- Every $m$-accretive operator is accretive. -/
theorem IsMAccretive.isAccretive {A : X → Set X} (hA : IsMAccretive A) : IsAccretive A :=
  hA.1

/-- For an $m$-accretive operator $A$ and $\gamma > 0$, $\mathrm{ran}(\mathrm{Id} + \gamma A) = X$.
-/
theorem IsMAccretive.operatorRange_eq_univ {A : X → Set X} (hA : IsMAccretive A) {γ : ℝ}
    (hγ : 0 < γ) :
    operatorRange (opAdd (ofFun id) (opSmul γ A)) = Set.univ :=
  hA.2 hγ

/-- For an $m$-accretive operator $A$ and $\gamma > 0$, every $x \in X$ belongs to
$\mathrm{ran}(\mathrm{Id} + \gamma A)$. -/
theorem IsMAccretive.mem_operatorRange {A : X → Set X} (hA : IsMAccretive A) {γ : ℝ} (hγ : 0 < γ)
    (x : X) :
    x ∈ operatorRange (opAdd (ofFun id) (opSmul γ A)) := by
  rw [hA.operatorRange_eq_univ hγ]
  exact Set.mem_univ x

/-- Surjectivity witness for an $m$-accretive operator $A$ at $\gamma > 0$: for every $x \in X$,
there exist $y \in X$ and $u \in A(y)$ with $y + \gamma u = x$. -/
theorem IsMAccretive.exists_mem_add_smul_eq {A : X → Set X} (hA : IsMAccretive A) {γ : ℝ}
    (hγ : 0 < γ) (x : X) :
    ∃ y : X, ∃ u ∈ A y, y + γ • u = x :=
  mem_operatorRange_id_add_opSmul_iff.mp (hA.mem_operatorRange hγ x)

end AccretiveDefs

/-! ### 3. Resolvent Theory for Accretive Operators -/

section AccretiveResolventTheory

section Seminormed

variable {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X]

/-- Nonexpansiveness of the set-valued resolvent of an accretive operator: if $\gamma > 0$,
$y_1 \in J_{\gamma A}(x_1)$, and $y_2 \in J_{\gamma A}(x_2)$, then
$\|y_1 - y_2\| \le \|x_1 - x_2\|$. -/
theorem IsAccretive.norm_sub_le_of_mem_setResolvent {A : X → Set X} (hA : IsAccretive A)
    {γ : ℝ} (hγ : 0 < γ) {x₁ x₂ y₁ y₂ : X}
    (hy₁ : y₁ ∈ setResolvent A γ x₁) (hy₂ : y₂ ∈ setResolvent A γ x₂) :
    ‖y₁ - y₂‖ ≤ ‖x₁ - x₂‖ := by
  obtain ⟨u₁, hu₁, rfl⟩ := mem_setResolvent_iff.mp hy₁
  obtain ⟨u₂, hu₂, rfl⟩ := mem_setResolvent_iff.mp hy₂
  calc
    ‖y₁ - y₂‖ ≤ ‖y₁ - y₂ + γ • (u₁ - u₂)‖ := hA hu₁ hu₂ hγ
    _ = ‖(y₁ + γ • u₁) - (y₂ + γ • u₂)‖ := by rw [smul_sub]; abel_nf

/-- On $\mathrm{ran}(\mathrm{Id} + \gamma A)$ ($\gamma > 0$), the selected resolvent of an
accretive operator satisfies $\|\mathcal{J}_{\gamma A}(x_1) - \mathcal{J}_{\gamma A}(x_2)\| \le
\|x_1 - x_2\|$. -/
theorem IsAccretive.norm_resolvent_sub_le {A : X → Set X} (hA : IsAccretive A)
    {γ : ℝ} (hγ : 0 < γ) {x₁ x₂ : X}
    (hx₁ : x₁ ∈ operatorRange (opAdd (ofFun id) (opSmul γ A)))
    (hx₂ : x₂ ∈ operatorRange (opAdd (ofFun id) (opSmul γ A))) :
    ‖resolvent A γ x₁ - resolvent A γ x₂‖ ≤ ‖x₁ - x₂‖ :=
  hA.norm_sub_le_of_mem_setResolvent hγ
    (resolvent_mem_setResolvent_of_mem_operatorRange hx₁)
    (resolvent_mem_setResolvent_of_mem_operatorRange hx₂)

/-- For an accretive operator $A$ and $\gamma > 0$, `resolvent A γ` is $1$-Lipschitz on
$\mathrm{ran}(\mathrm{Id} + \gamma A)$. -/
theorem IsAccretive.lipschitzOnWith_one_resolvent {A : X → Set X} (hA : IsAccretive A)
    {γ : ℝ} (hγ : 0 < γ) :
    LipschitzOnWith 1 (resolvent A γ) (operatorRange (opAdd (ofFun id) (opSmul γ A))) :=
  LipschitzOnWith.of_dist_le_mul fun _ hx₁ _ hx₂ ↦ by
    simpa [dist_eq_norm] using hA.norm_resolvent_sub_le hγ hx₁ hx₂

end Seminormed

section NormedModule

variable {X : Type*} [NormedAddCommGroup X] [Module ℝ X]

/-- For an accretive operator $A$ on a real normed group and $\gamma > 0$, each fiber
`setResolvent A γ x` contains at most one element. -/
theorem IsAccretive.subsingleton_setResolvent {A : X → Set X} (hA : IsAccretive A)
    {γ : ℝ} (hγ : 0 < γ) (x : X) :
    (setResolvent A γ x).Subsingleton := fun y₁ hy₁ y₂ hy₂ ↦ by
  have hle := hA.norm_sub_le_of_mem_setResolvent hγ hy₁ hy₂
  rw [sub_self, norm_zero] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- For an accretive operator $A$ on a real normed group and $\gamma > 0$, `setResolvent A γ` is
at most single-valued. -/
theorem IsAccretive.isAtMostSingleValued_setResolvent {A : X → Set X} (hA : IsAccretive A)
    {γ : ℝ} (hγ : 0 < γ) :
    IsAtMostSingleValued (setResolvent A γ) := fun x ↦
  hA.subsingleton_setResolvent hγ x

/-- Unique resolvent solvability on $\mathrm{ran}(\mathrm{Id} + \gamma A)$: if $A$ is accretive,
$\gamma > 0$, and $x \in \mathrm{ran}(\mathrm{Id} + \gamma A)$, there exists a unique $y \in X$
such that $y \in J_{\gamma A}(x)$. -/
theorem IsAccretive.existsUnique_mem_setResolvent {A : X → Set X} (hA : IsAccretive A)
    {γ : ℝ} (hγ : 0 < γ) {x : X}
    (hx : x ∈ operatorRange (opAdd (ofFun id) (opSmul γ A))) :
    ∃! y : X, y ∈ setResolvent A γ x :=
  ⟨resolvent A γ x, resolvent_mem_setResolvent_of_mem_operatorRange hx,
    fun _ hy ↦ hA.subsingleton_setResolvent hγ x hy
      (resolvent_mem_setResolvent_of_mem_operatorRange hx)⟩

/-- Uniqueness characterization of `resolvent A γ x` on $\mathrm{ran}(\mathrm{Id} + \gamma A)$ for
accretive $A$ and $\gamma > 0$: $y = \mathcal{J}_{\gamma A}(x) \iff y \in J_{\gamma A}(x)$. -/
theorem IsAccretive.eq_resolvent_iff_mem_setResolvent {A : X → Set X} (hA : IsAccretive A)
    {γ : ℝ} (hγ : 0 < γ) {x y : X}
    (hx : x ∈ operatorRange (opAdd (ofFun id) (opSmul γ A))) :
    y = resolvent A γ x ↔ y ∈ setResolvent A γ x :=
  ⟨fun h ↦ h ▸ resolvent_mem_setResolvent_of_mem_operatorRange hx,
    fun hy ↦ hA.subsingleton_setResolvent hγ x hy
      (resolvent_mem_setResolvent_of_mem_operatorRange hx)⟩

/-- On $\mathrm{ran}(\mathrm{Id} + \gamma A)$ ($\gamma > 0$), `setResolvent A γ x` is the singleton
`{resolvent A γ x}`. -/
theorem IsAccretive.setResolvent_eq_singleton_resolvent {A : X → Set X} (hA : IsAccretive A)
    {γ : ℝ} (hγ : 0 < γ) {x : X}
    (hx : x ∈ operatorRange (opAdd (ofFun id) (opSmul γ A))) :
    setResolvent A γ x = {resolvent A γ x} := by
  ext y
  rw [Set.mem_singleton_iff, hA.eq_resolvent_iff_mem_setResolvent hγ hx]

/-- Every zero $z \in \mathrm{zer}(A)$ is fixed by `resolvent A γ` for $\gamma > 0$. -/
theorem IsAccretive.resolvent_eq_self_of_mem_zeroSet {A : X → Set X} (hA : IsAccretive A)
    {γ : ℝ} (hγ : 0 < γ) {z : X} (hz : z ∈ zeroSet A) :
    resolvent A γ z = z := by
  symm
  rw [hA.eq_resolvent_iff_mem_setResolvent hγ (mem_operatorRange_id_add_opSmul_of_mem_zeroSet γ hz)]
  exact mem_setResolvent_iff.mpr ⟨0, mem_zeroSet_iff.mp hz, by simp⟩

/-- For $x \in \mathrm{ran}(\mathrm{Id} + \gamma A)$ and $\gamma > 0$, `resolvent A γ x = x` holds
if and only if $x \in \mathrm{zer}(A)$. -/
theorem IsAccretive.resolvent_eq_self_iff_mem_zeroSet {A : X → Set X} (hA : IsAccretive A)
    {γ : ℝ} (hγ : 0 < γ) {x : X}
    (hx : x ∈ operatorRange (opAdd (ofFun id) (opSmul γ A))) :
    resolvent A γ x = x ↔ x ∈ zeroSet A := by
  rw [eq_comm, hA.eq_resolvent_iff_mem_setResolvent hγ hx, mem_setResolvent_iff_mem hγ.ne',
    sub_self, smul_zero, mem_zeroSet_iff]

/-- The fixed points of `resolvent A γ` ($\gamma > 0$) inside $\mathrm{ran}(\mathrm{Id} + \gamma A)$
are precisely $\mathrm{zer}(A)$. -/
theorem IsAccretive.fixedPoints_inter_operatorRange_eq_zeroSet {A : X → Set X} (hA : IsAccretive A)
    {γ : ℝ} (hγ : 0 < γ) :
    {x ∈ operatorRange (opAdd (ofFun id) (opSmul γ A)) | resolvent A γ x = x} = zeroSet A := by
  ext x
  exact ⟨fun ⟨hx, hfix⟩ ↦ (hA.resolvent_eq_self_iff_mem_zeroSet hγ hx).mp hfix,
    fun hz ↦ ⟨mem_operatorRange_id_add_opSmul_of_mem_zeroSet γ hz,
      hA.resolvent_eq_self_of_mem_zeroSet hγ hz⟩⟩

/-- **Resolvent identity** for an accretive operator $A$: if $\lambda, \gamma > 0$ and
$x \in \mathrm{ran}(\mathrm{Id} + \lambda A)$, then
$\mathcal{J}_{\lambda A}(x) = \mathcal{J}_{\gamma A}((\gamma / \lambda) x +
(1 - \gamma / \lambda) \mathcal{J}_{\lambda A}(x))$. -/
theorem IsAccretive.resolvent_eq_resolvent_combo {A : X → Set X} (hA : IsAccretive A)
    {lam γ : ℝ} (hlam : 0 < lam) (hγ : 0 < γ) {x : X}
    (hx : x ∈ operatorRange (opAdd (ofFun id) (opSmul lam A))) :
    resolvent A lam x =
      resolvent A γ ((γ / lam) • x + (1 - γ / lam) • resolvent A lam x) :=
  (hA.eq_resolvent_iff_mem_setResolvent hγ
    (combo_mem_operatorRange_of_mem_operatorRange hlam.ne' γ hx)).mpr
      (resolvent_mem_setResolvent_combo_of_mem_operatorRange hlam.ne' γ hx)

end NormedModule

section NormedSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Stepsize perturbation bound** for an accretive operator $A$: if $\lambda, \gamma > 0$,
$x \in \mathrm{ran}(\mathrm{Id} + \lambda A)$, and $x \in \mathrm{ran}(\mathrm{Id} + \gamma A)$,
then $\|\mathcal{J}_{\gamma A}(x) - \mathcal{J}_{\lambda A}(x)\| \le
|1 - \gamma / \lambda|\,\|\mathcal{J}_{\lambda A}(x) - x\|$. -/
theorem IsAccretive.norm_resolvent_sub_resolvent_le {A : X → Set X} (hA : IsAccretive A)
    {lam γ : ℝ} (hlam : 0 < lam) (hγ : 0 < γ) {x : X}
    (hx_lam : x ∈ operatorRange (opAdd (ofFun id) (opSmul lam A)))
    (hx_gam : x ∈ operatorRange (opAdd (ofFun id) (opSmul γ A))) :
    ‖resolvent A γ x - resolvent A lam x‖ ≤ |1 - γ / lam| * ‖resolvent A lam x - x‖ := by
  let w : X := (γ / lam) • x + (1 - γ / lam) • resolvent A lam x
  have hw : w ∈ operatorRange (opAdd (ofFun id) (opSmul γ A)) :=
    combo_mem_operatorRange_of_mem_operatorRange hlam.ne' γ hx_lam
  calc
    ‖resolvent A γ x - resolvent A lam x‖
        = ‖resolvent A γ x - resolvent A γ w‖ := by
          rw [← hA.resolvent_eq_resolvent_combo hlam hγ hx_lam]
    _ ≤ ‖x - w‖ := hA.norm_resolvent_sub_le hγ hx_gam hw
    _ = ‖(1 - γ / lam) • (x - resolvent A lam x)‖ := by
          congr 1
          dsimp only [w]
          simp only [smul_sub, sub_smul, one_smul]
          abel
    _ = |1 - γ / lam| * ‖resolvent A lam x - x‖ := by
          rw [norm_smul, Real.norm_eq_abs, norm_sub_rev]

end NormedSpace

end AccretiveResolventTheory

/-! ### 4. Unrestricted $m$-Accretive Resolvent API and Crandall–Liggett Bridge -/

section MAccretiveResolventTheory

section Seminormed

variable {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X]

/-- For $m$-accretive $A$ and $\gamma > 0$, `resolvent A γ x ∈ setResolvent A γ x` for all $x$. -/
theorem IsMAccretive.resolvent_mem_setResolvent {A : X → Set X} (hA : IsMAccretive A)
    {γ : ℝ} (hγ : 0 < γ) (x : X) :
    resolvent A γ x ∈ setResolvent A γ x :=
  resolvent_mem_setResolvent_of_mem_operatorRange (hA.mem_operatorRange hγ x)

/-- For $m$-accretive $A$ and $\gamma > 0$, every $x \in X$ satisfies
$\exists u \in A(\mathcal{J}_{\gamma A}(x)),\, \mathcal{J}_{\gamma A}(x) + \gamma u = x$. -/
theorem IsMAccretive.resolvent_spec {A : X → Set X} (hA : IsMAccretive A)
    {γ : ℝ} (hγ : 0 < γ) (x : X) :
    ∃ u ∈ A (resolvent A γ x), resolvent A γ x + γ • u = x :=
  resolvent_spec_of_mem_operatorRange (hA.mem_operatorRange hγ x)

/-- For $m$-accretive $A$ and $\gamma > 0$,
$\gamma^{-1}(x - \mathcal{J}_{\gamma A}(x)) \in A(\mathcal{J}_{\gamma A}(x))$ for all $x \in X$. -/
theorem IsMAccretive.sub_resolvent_mem {A : X → Set X} (hA : IsMAccretive A)
    {γ : ℝ} (hγ : 0 < γ) (x : X) :
    γ⁻¹ • (x - resolvent A γ x) ∈ A (resolvent A γ x) :=
  sub_resolvent_mem_of_mem_operatorRange hγ.ne' (hA.mem_operatorRange hγ x)

/-- For $m$-accretive $A$ and $\gamma > 0$, `resolvent A γ x ∈ effectiveDomain A` for all $x$. -/
theorem IsMAccretive.resolvent_mem_effectiveDomain {A : X → Set X} (hA : IsMAccretive A)
    {γ : ℝ} (hγ : 0 < γ) (x : X) :
    resolvent A γ x ∈ effectiveDomain A :=
  resolvent_mem_effectiveDomain_of_mem_operatorRange (hA.mem_operatorRange hγ x)

/-- Global nonexpansiveness of `resolvent A γ` ($\gamma > 0$) for an $m$-accretive operator $A$. -/
theorem IsMAccretive.norm_resolvent_sub_le {A : X → Set X} (hA : IsMAccretive A)
    {γ : ℝ} (hγ : 0 < γ) (x y : X) :
    ‖resolvent A γ x - resolvent A γ y‖ ≤ ‖x - y‖ :=
  hA.isAccretive.norm_resolvent_sub_le hγ (hA.mem_operatorRange hγ x) (hA.mem_operatorRange hγ y)

/-- For an $m$-accretive operator $A$ and $\gamma > 0$, `resolvent A γ` is globally $1$-Lipschitz.
-/
theorem IsMAccretive.lipschitzWith_one_resolvent {A : X → Set X} (hA : IsMAccretive A)
    {γ : ℝ} (hγ : 0 < γ) :
    LipschitzWith 1 (resolvent A γ) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [dist_eq_norm] using hA.norm_resolvent_sub_le hγ x y

end Seminormed

section NormedModule

variable {X : Type*} [NormedAddCommGroup X] [Module ℝ X]

/-- Unrestricted characterization of `resolvent A γ x` ($\gamma > 0$) for $m$-accretive $A$:
$y = \mathcal{J}_{\gamma A}(x) \iff y \in J_{\gamma A}(x)$. -/
theorem IsMAccretive.eq_resolvent_iff_mem_setResolvent {A : X → Set X} (hA : IsMAccretive A)
    {γ : ℝ} (hγ : 0 < γ) {x y : X} :
    y = resolvent A γ x ↔ y ∈ setResolvent A γ x :=
  hA.isAccretive.eq_resolvent_iff_mem_setResolvent hγ (hA.mem_operatorRange hγ x)

/-- For $m$-accretive $A$ and $\gamma > 0$, `setResolvent A γ x = {resolvent A γ x}` for all $x$. -/
theorem IsMAccretive.setResolvent_eq_singleton_resolvent {A : X → Set X} (hA : IsMAccretive A)
    {γ : ℝ} (hγ : 0 < γ) (x : X) :
    setResolvent A γ x = {resolvent A γ x} :=
  hA.isAccretive.setResolvent_eq_singleton_resolvent hγ (hA.mem_operatorRange hγ x)

/-- For $m$-accretive $A$ and $\gamma > 0$, `setResolvent A γ = ofFun (resolvent A γ)`. -/
theorem IsMAccretive.setResolvent_eq_ofFun_resolvent {A : X → Set X} (hA : IsMAccretive A)
    {γ : ℝ} (hγ : 0 < γ) :
    setResolvent A γ = ofFun (resolvent A γ) :=
  funext fun x ↦ hA.setResolvent_eq_singleton_resolvent hγ x

/-- Two $m$-accretive operators sharing the same single-valued resolvent at some $\gamma > 0$ are
equal. -/
theorem IsMAccretive.eq_of_resolvent_eq {A B : X → Set X} (hA : IsMAccretive A)
    (hB : IsMAccretive B) {γ : ℝ} (hγ : 0 < γ) (h : resolvent A γ = resolvent B γ) :
    A = B :=
  eq_of_setResolvent_eq hγ.ne' <| by
    rw [hA.setResolvent_eq_ofFun_resolvent hγ, hB.setResolvent_eq_ofFun_resolvent hγ, h]

/-- For $m$-accretive $A$ and $\gamma > 0$,
$\mathrm{dom}(A) = \mathrm{ran}(\mathcal{J}_{\gamma A})$. -/
theorem IsMAccretive.effectiveDomain_eq_range_resolvent {A : X → Set X} (hA : IsMAccretive A)
    {γ : ℝ} (hγ : 0 < γ) :
    effectiveDomain A = Set.range (resolvent A γ) := by
  rw [← operatorRange_setResolvent A γ, hA.setResolvent_eq_ofFun_resolvent hγ, operatorRange_ofFun]

/-- Graph parametrization for an $m$-accretive operator $A$ ($\gamma > 0$):
$\mathrm{gra}(A) = \{(\mathcal{J}_{\gamma A}(z),\, \gamma^{-1}(z - \mathcal{J}_{\gamma A}(z))) \mid
z \in X\}$. -/
theorem IsMAccretive.graph_eq_range_resolvent {A : X → Set X} (hA : IsMAccretive A)
    {γ : ℝ} (hγ : 0 < γ) :
    graph A = Set.range (fun z : X ↦ (resolvent A γ z, γ⁻¹ • (z - resolvent A γ z))) := by
  ext ⟨x, u⟩
  simp only [mem_graph_iff, Set.mem_range, Prod.mk.injEq]
  refine ⟨fun hu ↦ ?_, fun ⟨z, hx, hu⟩ ↦ by subst hx; subst hu; exact hA.sub_resolvent_mem hγ z⟩
  have hres : resolvent A γ (x + γ • u) = x :=
    ((hA.eq_resolvent_iff_mem_setResolvent hγ).mpr (mem_setResolvent_iff.mpr ⟨u, hu, rfl⟩)).symm
  exact ⟨x + γ • u, hres, by rw [hres, add_sub_cancel_left, inv_smul_smul₀ hγ.ne']⟩

/-- Fixed-point characterization for $m$-accretive $A$ ($\gamma > 0$):
`resolvent A γ x = x ↔ x ∈ zeroSet A`. -/
theorem IsMAccretive.isFixedPt_resolvent_iff {A : X → Set X} (hA : IsMAccretive A)
    {γ : ℝ} (hγ : 0 < γ) {x : X} :
    resolvent A γ x = x ↔ x ∈ zeroSet A :=
  hA.isAccretive.resolvent_eq_self_iff_mem_zeroSet hγ (hA.mem_operatorRange hγ x)

/-- For $m$-accretive $A$ and $\gamma > 0$, `Function.fixedPoints (resolvent A γ) = zeroSet A`. -/
theorem IsMAccretive.fixedPoints_resolvent {A : X → Set X} (hA : IsMAccretive A)
    {γ : ℝ} (hγ : 0 < γ) :
    Function.fixedPoints (resolvent A γ) = zeroSet A :=
  Set.ext fun _ ↦ hA.isFixedPt_resolvent_iff hγ

/-- The zero set $\mathrm{zer}(A)$ of an $m$-accretive operator $A$ on a real normed space is
closed. -/
theorem IsMAccretive.isClosed_zeroSet {A : X → Set X} (hA : IsMAccretive A) :
    IsClosed (zeroSet A) := by
  rw [← hA.fixedPoints_resolvent zero_lt_one]
  exact isClosed_fixedPoints (hA.lipschitzWith_one_resolvent zero_lt_one).continuous

/-- The graph $\mathrm{gra}(A)$ of an $m$-accretive operator $A$ is closed in $X \times X$. -/
theorem IsMAccretive.isClosed_graph {A : X → Set X} (hA : IsMAccretive A) :
    IsClosed (graph A) := by
  have hchar : graph A = {p : X × X | p.1 = resolvent A 1 (p.1 + p.2)} := by
    ext ⟨x, u⟩
    change (x, u) ∈ graph A ↔ x = resolvent A 1 (x + u)
    rw [mem_graph_iff, hA.eq_resolvent_iff_mem_setResolvent zero_lt_one,
      mem_setResolvent_one_iff, add_sub_cancel_left]
  rw [hchar]
  exact isClosed_eq continuous_fst
    ((hA.lipschitzWith_one_resolvent zero_lt_one).continuous.comp
      (continuous_fst.add continuous_snd))

/-- Every value $A(x)$ of an $m$-accretive operator $A$ is closed in $X$. -/
theorem IsMAccretive.isClosed_apply {A : X → Set X} (hA : IsMAccretive A) (x : X) :
    IsClosed (A x) :=
  hA.isClosed_graph.preimage (continuous_const.prodMk continuous_id)

/-- **Maximality of $m$-accretive operators**: if $A$ is $m$-accretive and $(x, u) \in X \times X$
satisfies $\|x - y\| \le \|(x - y) + \eta (u - v)\|$ for all $(y, v) \in \mathrm{gra}(A)$ and all
$\eta > 0$, then $u \in A(x)$. -/
theorem IsMAccretive.mem_of_accretive {A : X → Set X} (hA : IsMAccretive A) {x u : X}
    (h : ∀ ⦃y v : X⦄, v ∈ A y → ∀ ⦃η : ℝ⦄, 0 < η → ‖x - y‖ ≤ ‖x - y + η • (u - v)‖) :
    u ∈ A x := by
  let y : X := resolvent A 1 (x + u)
  have hv : (x + u) - y ∈ A y := by simpa [y] using hA.sub_resolvent_mem zero_lt_one (x + u)
  have hle := h hv zero_lt_one
  rw [one_smul, show x - y + (u - (x + u - y)) = 0 by abel, norm_zero] at hle
  have hxy : x = y := sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  rw [← hxy] at hv
  simpa using hv

/-- Global resolvent identity for an $m$-accretive operator $A$: for all $\lambda, \gamma > 0$ and
$x \in X$,
$\mathcal{J}_{\lambda A}(x) = \mathcal{J}_{\gamma A}((\gamma / \lambda) x +
(1 - \gamma / \lambda) \mathcal{J}_{\lambda A}(x))$. -/
theorem IsMAccretive.resolvent_eq_resolvent_combo {A : X → Set X} (hA : IsMAccretive A)
    {lam γ : ℝ} (hlam : 0 < lam) (hγ : 0 < γ) (x : X) :
    resolvent A lam x =
      resolvent A γ ((γ / lam) • x + (1 - γ / lam) • resolvent A lam x) :=
  hA.isAccretive.resolvent_eq_resolvent_combo hlam hγ (hA.mem_operatorRange hlam x)

end NormedModule

section NormedSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Global stepsize perturbation bound for an $m$-accretive operator $A$: for $\lambda, \gamma > 0$
and $x \in X$,
$\|\mathcal{J}_{\gamma A}(x) - \mathcal{J}_{\lambda A}(x)\| \le
|1 - \gamma / \lambda|\,\|\mathcal{J}_{\lambda A}(x) - x\|$. -/
theorem IsMAccretive.norm_resolvent_sub_resolvent_le {A : X → Set X} (hA : IsMAccretive A)
    {lam γ : ℝ} (hlam : 0 < lam) (hγ : 0 < γ) (x : X) :
    ‖resolvent A γ x - resolvent A lam x‖ ≤ |1 - γ / lam| * ‖resolvent A lam x - x‖ :=
  hA.isAccretive.norm_resolvent_sub_resolvent_le hlam hγ
    (hA.mem_operatorRange hlam x) (hA.mem_operatorRange hγ x)

/-- **Crandall–Liggett bridge**: the resolvent family `resolvent A` of any $m$-accretive operator
$A$ on a real normed vector space satisfies `PorousMedium.IsAccretiveResolvent (resolvent A)`. -/
theorem IsMAccretive.isAccretiveResolvent {A : X → Set X} (hA : IsMAccretive A) :
    PorousMedium.IsAccretiveResolvent (resolvent A) :=
  ⟨fun _ hlam x y ↦ hA.norm_resolvent_sub_le hlam x y,
    fun _ _ hlam hmu x ↦ hA.resolvent_eq_resolvent_combo hmu hlam x⟩

/-- Every pair $(x, u) \in \mathrm{gra}(A)$ of an $m$-accretive operator $A$ gives the linear
resolvent drift bound `PorousMedium.HasBoundedGeneratorAt (resolvent A) x ‖u‖`. -/
theorem IsMAccretive.hasBoundedGeneratorAt_of_mem {A : X → Set X} (hA : IsMAccretive A)
    {x u : X} (hu : u ∈ A x) :
    PorousMedium.HasBoundedGeneratorAt (resolvent A) x ‖u‖ := by
  intro lam hlam
  have hx : x = resolvent A lam (x + lam • u) :=
    (hA.eq_resolvent_iff_mem_setResolvent hlam).mpr (mem_setResolvent_iff.mpr ⟨u, hu, rfl⟩)
  calc
    ‖resolvent A lam x - x‖
        = ‖resolvent A lam x - resolvent A lam (x + lam • u)‖ := by rw [← hx]
    _ ≤ ‖x - (x + lam • u)‖ := hA.norm_resolvent_sub_le hlam x (x + lam • u)
    _ = ‖-(lam • u)‖ := by congr 1; abel
    _ = lam * ‖u‖ := by rw [norm_neg, norm_smul, Real.norm_of_nonneg hlam.le]

/-- For any $m$-accretive operator $A$, $\mathrm{dom}(A)$ is contained in the Crandall–Liggett
generalized domain `PorousMedium.accretiveDomain (resolvent A)`. -/
theorem IsMAccretive.effectiveDomain_subset_accretiveDomain {A : X → Set X} (hA : IsMAccretive A) :
    effectiveDomain A ⊆ PorousMedium.accretiveDomain (resolvent A) :=
  fun _ ⟨u, hu⟩ ↦ ⟨‖u‖, hA.hasBoundedGeneratorAt_of_mem hu⟩

end NormedSpace

end MAccretiveResolventTheory

/-! ### 5. Algebraic Closure, Stepsize Propagation, Hilbert Equivalence, and Contractions -/

section Closure

section Seminormed

variable {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X]

/-- Nonnegative scalar multiplication preserves accretivity of set-valued operators. -/
theorem IsAccretive.opSmul {A : X → Set X} (hA : IsAccretive A) {c : ℝ} (hc : 0 ≤ c) :
    IsAccretive (MonotoneOperator.opSmul c A) := by
  rintro x y _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ γ hγ
  rw [← smul_sub, smul_smul]
  exact isAccretive_iff_nonneg.mp hA hu hv (mul_nonneg hγ.le hc)

/-- Value shifting $(A + u_0)(x) = \{v + u_0 \mid v \in A(x)\}$ preserves accretivity. -/
theorem IsAccretive.shiftValOp {A : X → Set X} (hA : IsAccretive A) (u₀ : X) :
    IsAccretive (MonotoneOperator.shiftValOp A u₀) := by
  rintro x y _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ γ hγ
  rw [show (u + u₀) - (v + u₀) = u - v by abel]
  exact hA hu hv hγ

/-- Argument shifting $x \mapsto A(x + z_0)$ preserves accretivity. -/
theorem IsAccretive.shiftArgOp {A : X → Set X} (hA : IsAccretive A) (z₀ : X) :
    IsAccretive (MonotoneOperator.shiftArgOp A z₀) := by
  intro x y u v hu hv γ hγ
  have h := hA (mem_shiftArgOp_iff.mp hu) (mem_shiftArgOp_iff.mp hv) hγ
  rwa [show (x + z₀) - (y + z₀) = x - y by abel] at h

/-- Positive scalar multiplication ($c > 0$) preserves $m$-accretivity. -/
theorem IsMAccretive.opSmul {A : X → Set X} (hA : IsMAccretive A) {c : ℝ} (hc : 0 < c) :
    IsMAccretive (MonotoneOperator.opSmul c A) := by
  refine ⟨hA.isAccretive.opSmul hc.le, fun γ hγ ↦ Set.eq_univ_of_forall fun w ↦ ?_⟩
  obtain ⟨y, u, hu, heq⟩ := hA.exists_mem_add_smul_eq (mul_pos hγ hc) w
  exact mem_operatorRange_id_add_opSmul_iff.mpr ⟨y, c • u, ⟨u, hu, rfl⟩, by rwa [smul_smul]⟩

/-- Value shifting preserves $m$-accretivity. -/
theorem IsMAccretive.shiftValOp {A : X → Set X} (hA : IsMAccretive A) (u₀ : X) :
    IsMAccretive (MonotoneOperator.shiftValOp A u₀) := by
  refine ⟨hA.isAccretive.shiftValOp u₀, fun γ hγ ↦ Set.eq_univ_of_forall fun w ↦ ?_⟩
  obtain ⟨y, v, hv, heq⟩ := hA.exists_mem_add_smul_eq hγ (w - γ • u₀)
  refine mem_operatorRange_id_add_opSmul_iff.mpr ⟨y, v + u₀, ⟨v, hv, rfl⟩, ?_⟩
  rw [smul_add, ← add_assoc, heq, sub_add_cancel]

/-- Argument shifting preserves $m$-accretivity. -/
theorem IsMAccretive.shiftArgOp {A : X → Set X} (hA : IsMAccretive A) (z₀ : X) :
    IsMAccretive (MonotoneOperator.shiftArgOp A z₀) := by
  refine ⟨hA.isAccretive.shiftArgOp z₀, fun γ hγ ↦ Set.eq_univ_of_forall fun w ↦ ?_⟩
  obtain ⟨y, v, hv, heq⟩ := hA.exists_mem_add_smul_eq hγ (w + z₀)
  refine mem_operatorRange_id_add_opSmul_iff.mpr ⟨y - z₀, v, ?_, ?_⟩
  · rwa [mem_shiftArgOp_iff, sub_add_cancel]
  · calc (y - z₀) + γ • v = (y + γ • v) - z₀ := by abel
      _ = w := by rw [heq, add_sub_cancel_right]

end Seminormed

section NormedModule

variable {X : Type*} [NormedAddCommGroup X] [Module ℝ X]

/-- Single-valued resolvent scaling rule for $m$-accretive $A$: for $c > 0$ and $\gamma > 0$,
$\mathcal{J}_{\gamma (c A)}(x) = \mathcal{J}_{(\gamma c) A}(x)$. -/
theorem IsMAccretive.resolvent_opSmul {A : X → Set X} (hA : IsMAccretive A)
    {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) (x : X) :
    resolvent (MonotoneOperator.opSmul c A) γ x = resolvent A (γ * c) x := by
  symm
  rw [(hA.opSmul hc).eq_resolvent_iff_mem_setResolvent hγ, setResolvent_opSmul]
  exact hA.resolvent_mem_setResolvent (mul_pos hγ hc) x

/-- Single-valued resolvent value-shift rule for $m$-accretive $A$ ($\gamma > 0$):
$\mathcal{J}_{\gamma (A + u_0)}(x) = \mathcal{J}_{\gamma A}(x - \gamma u_0)$. -/
theorem IsMAccretive.resolvent_shiftValOp {A : X → Set X} (hA : IsMAccretive A)
    (u₀ : X) {γ : ℝ} (hγ : 0 < γ) (x : X) :
    resolvent (MonotoneOperator.shiftValOp A u₀) γ x = resolvent A γ (x - γ • u₀) := by
  symm
  rw [(hA.shiftValOp u₀).eq_resolvent_iff_mem_setResolvent hγ, setResolvent_shiftValOp,
    mem_shiftArgOp_iff, ← sub_eq_add_neg]
  exact hA.resolvent_mem_setResolvent hγ (x - γ • u₀)

/-- Single-valued resolvent argument-shift rule for $m$-accretive $A$ ($\gamma > 0$):
$\mathcal{J}_{\gamma A((\cdot) + z_0)}(x) = \mathcal{J}_{\gamma A}(x + z_0) - z_0$. -/
theorem IsMAccretive.resolvent_shiftArgOp {A : X → Set X} (hA : IsMAccretive A)
    (z₀ : X) {γ : ℝ} (hγ : 0 < γ) (x : X) :
    resolvent (MonotoneOperator.shiftArgOp A z₀) γ x = resolvent A γ (x + z₀) - z₀ := by
  symm
  rw [(hA.shiftArgOp z₀).eq_resolvent_iff_mem_setResolvent hγ, setResolvent_shiftArgOp,
    mem_shiftValOp_iff_sub, sub_neg_eq_add, sub_add_cancel, mem_shiftArgOp_iff]
  exact hA.resolvent_mem_setResolvent hγ (x + z₀)

end NormedModule

end Closure

section KatoRangePropagation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma operatorRange_eq_univ_of_half_lt {A : X → Set X} (hA : IsAccretive A)
    {lam γ : ℝ} (hlam : 0 < lam)
    (hsurj : operatorRange (opAdd (ofFun id) (opSmul lam A)) = Set.univ)
    (hγ_half : lam / 2 < γ) :
    operatorRange (opAdd (ofFun id) (opSmul γ A)) = Set.univ := by
  have hγ : 0 < γ := by linarith
  have hmem_lam : ∀ w : X, w ∈ operatorRange (opAdd (ofFun id) (opSmul lam A)) := fun w ↦ by
    rw [hsurj]; exact Set.mem_univ w
  set α : ℝ := lam / γ
  have hα_pos : 0 < α := div_pos hlam hγ
  have hα_lt_two : α < 2 := (div_lt_iff₀ hγ).mpr (by linarith)
  have hk_lt : |1 - α| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  let K : ℝ≥0 := ⟨|1 - α|, abs_nonneg _⟩
  refine Set.eq_univ_of_forall fun z ↦ ?_
  let Φ : X → X := fun w ↦ α • z + (1 - α) • resolvent A lam w
  have hΦ_lip : LipschitzWith K Φ := by
    refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
    simp only [Φ, dist_eq_norm]
    calc
      ‖(α • z + (1 - α) • resolvent A lam w₁) - (α • z + (1 - α) • resolvent A lam w₂)‖
          = ‖(1 - α) • (resolvent A lam w₁ - resolvent A lam w₂)‖ := by
            congr 1; rw [smul_sub]; abel
      _ = |1 - α| * ‖resolvent A lam w₁ - resolvent A lam w₂‖ := by
            rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |1 - α| * ‖w₁ - w₂‖ :=
            mul_le_mul_of_nonneg_left
              (hA.norm_resolvent_sub_le hlam (hmem_lam w₁) (hmem_lam w₂)) (abs_nonneg _)
  have hΦ_contr : ContractingWith K Φ := ⟨by exact_mod_cast hk_lt, hΦ_lip⟩
  obtain ⟨w, hw_fix, -, -⟩ := hΦ_contr.exists_fixedPoint 0 (edist_ne_top _ _)
  let y : X := resolvent A lam w
  have hu : lam⁻¹ • (w - y) ∈ A y :=
    sub_resolvent_mem_of_mem_operatorRange hlam.ne' (hmem_lam w)
  have hwy : w - y = α • (z - y) := by
    have hfix_eq : α • z + (1 - α) • y = w := hw_fix
    calc
      w - y = (α • z + (1 - α) • y) - y := by rw [hfix_eq]
      _ = α • (z - y) := by rw [sub_smul, one_smul, smul_sub]; abel
  refine mem_operatorRange_id_add_opSmul_iff.mpr ⟨y, lam⁻¹ • (w - y), hu, ?_⟩
  have hscale : γ * lam⁻¹ * α = 1 := by
    dsimp only [α]
    field_simp [hlam.ne', hγ.ne']
  rw [hwy, smul_smul, smul_smul, hscale, one_smul, add_sub_cancel]

/-- **Kato–Browder stepsize propagation**: on a real Banach space $X$, if $A$ is accretive and
$\mathrm{ran}(\mathrm{Id} + \gamma_0 A) = X$ at a single stepsize $\gamma_0 > 0$, then $A$ is
$m$-accretive ($\mathrm{ran}(\mathrm{Id} + \gamma A) = X$ for all $\gamma > 0$). -/
theorem IsAccretive.isMAccretive_of_operatorRange_eq_univ {A : X → Set X} (hA : IsAccretive A)
    {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (hsurj : operatorRange (opAdd (ofFun id) (MonotoneOperator.opSmul γ₀ A)) = Set.univ) :
    IsMAccretive A := by
  have hgeom : ∀ n : ℕ,
      operatorRange (opAdd (ofFun id)
        (MonotoneOperator.opSmul ((2 / 3 : ℝ) ^ n * γ₀) A)) = Set.univ := by
    intro n
    induction n with
    | zero => simpa using hsurj
    | succ n ih =>
        have hpos_n : 0 < (2 / 3 : ℝ) ^ n * γ₀ := mul_pos (by positivity) hγ₀
        refine operatorRange_eq_univ_of_half_lt hA hpos_n ih ?_
        rw [pow_succ']
        linarith
  refine ⟨hA, fun γ hγ ↦ ?_⟩
  have htend : Tendsto (fun n : ℕ ↦ (2 / 3 : ℝ) ^ n * γ₀) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const γ₀
  obtain ⟨n, hn⟩ := ((tendsto_order.mp htend).2 (2 * γ) (by positivity)).exists
  have hpos_n : 0 < (2 / 3 : ℝ) ^ n * γ₀ := mul_pos (by positivity) hγ₀
  exact operatorRange_eq_univ_of_half_lt hA hpos_n (hgeom n) (by linarith)

/-- On a real Banach space, an accretive operator $A$ is $m$-accretive if and only if
$\mathrm{ran}(\mathrm{Id} + \gamma_0 A) = X$ for some $\gamma_0 > 0$. -/
theorem IsAccretive.isMAccretive_iff_exists_pos_operatorRange_eq_univ {A : X → Set X}
    (hA : IsAccretive A) :
    IsMAccretive A ↔
      ∃ γ₀ : ℝ, 0 < γ₀ ∧
        operatorRange (opAdd (ofFun id) (MonotoneOperator.opSmul γ₀ A)) = Set.univ :=
  ⟨fun h ↦ ⟨1, zero_lt_one, h.operatorRange_eq_univ zero_lt_one⟩,
    fun ⟨_, hγ₀, hsurj⟩ ↦ hA.isMAccretive_of_operatorRange_eq_univ hγ₀ hsurj⟩

/-- On a real Banach space, an accretive operator $A$ is $m$-accretive if and only if
$\mathrm{ran}(\mathrm{Id} + A) = X$. -/
theorem IsAccretive.isMAccretive_iff_operatorRange_one_eq_univ {A : X → Set X}
    (hA : IsAccretive A) :
    IsMAccretive A ↔ operatorRange (opAdd (ofFun id) A) = Set.univ := by
  refine ⟨fun h ↦ by simpa using h.operatorRange_eq_univ zero_lt_one, fun hsurj ↦ ?_⟩
  refine hA.isMAccretive_of_operatorRange_eq_univ zero_lt_one ?_
  simpa using hsurj

end KatoRangePropagation

section HilbertEquivalence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every monotone set-valued operator on a real inner product space is accretive. -/
theorem IsSetMonotone.isAccretive {A : H → Set H} (hA : IsSetMonotone A) : IsAccretive A := by
  intro x y u v hu hv γ hγ
  have hmono := hA hu hv
  have hsq : ‖x - y‖ ^ 2 ≤ ‖x - y + γ • (u - v)‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hγ.le, real_inner_smul_right]
    nlinarith [sq_nonneg (γ * ‖u - v‖)]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _)
    (by simpa only [sq] using hsq)

/-- Every accretive set-valued operator on a real inner product space is monotone. -/
theorem IsAccretive.isSetMonotone {A : H → Set H} (hA : IsAccretive A) : IsSetMonotone A := by
  intro x y u v hu hv
  by_contra hneg
  push Not at hneg
  set γ : ℝ := -⟪x - y, u - v⟫_ℝ / (‖u - v‖ ^ 2 + 1)
  have hdenom : 0 < ‖u - v‖ ^ 2 + 1 := by positivity
  have hγ : 0 < γ := div_pos (neg_pos.mpr hneg) hdenom
  have hle := hA hu hv hγ
  have hsq : ‖x - y‖ ^ 2 ≤ ‖x - y + γ • (u - v)‖ ^ 2 := by
    nlinarith [norm_nonneg (x - y), norm_nonneg (x - y + γ • (u - v))]
  rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hγ.le, real_inner_smul_right] at hsq
  have hquad : 0 ≤ 2 * ⟪x - y, u - v⟫_ℝ + γ * ‖u - v‖ ^ 2 := by
    have hmul : 0 ≤ γ * (2 * ⟪x - y, u - v⟫_ℝ + γ * ‖u - v‖ ^ 2) := by nlinarith
    exact nonneg_of_mul_nonneg_right hmul hγ
  have hbound : γ * ‖u - v‖ ^ 2 ≤ -⟪x - y, u - v⟫_ℝ := by
    dsimp only [γ]
    rw [div_mul_eq_mul_div, div_le_iff₀ hdenom]
    nlinarith [neg_pos.mpr hneg]
  linarith

/-- **Hilbert-space equivalence for accretivity**: on any real inner product space $H$, a
set-valued operator $A : H \to \mathcal{P}(H)$ is accretive if and only if it is monotone. -/
theorem isAccretive_iff_isSetMonotone {A : H → Set H} :
    IsAccretive A ↔ IsSetMonotone A :=
  ⟨IsAccretive.isSetMonotone, IsSetMonotone.isAccretive⟩

/-- Every maximally monotone operator on a real Hilbert space is $m$-accretive. -/
theorem IsMaximalMonotone.isMAccretive [CompleteSpace H] {A : H → Set H}
    (hA : IsMaximalMonotone A) :
    IsMAccretive A := by
  refine ⟨hA.isSetMonotone.isAccretive, fun γ hγ ↦ Set.eq_univ_of_forall fun w ↦ ?_⟩
  obtain ⟨y, ⟨u, hu, heq⟩, -⟩ := hA.existsUnique_resolvent_eq hγ w
  exact mem_operatorRange_id_add_opSmul_iff.mpr ⟨y, u, hu, heq⟩

/-- Every $m$-accretive operator on a real inner product space is maximally monotone. -/
theorem IsMAccretive.isMaximalMonotone {A : H → Set H} (hA : IsMAccretive A) :
    IsMaximalMonotone A := by
  refine hA.isAccretive.isSetMonotone.isMaximalMonotone_of_surjective_id_add fun w ↦ ?_
  obtain ⟨x, u, hu, heq⟩ := hA.exists_mem_add_smul_eq zero_lt_one w
  rw [one_smul] at heq
  exact ⟨x, by rwa [← heq, add_sub_cancel_left]⟩

/-- **Hilbert-space equivalence for $m$-accretivity**: on a real Hilbert space $H$, a set-valued
operator $A : H \to \mathcal{P}(H)$ is $m$-accretive if and only if it is maximally monotone. -/
theorem isMAccretive_iff_isMaximalMonotone [CompleteSpace H] {A : H → Set H} :
    IsMAccretive A ↔ IsMaximalMonotone A :=
  ⟨IsMAccretive.isMaximalMonotone, IsMaximalMonotone.isMAccretive⟩

end HilbertEquivalence

section NonexpansiveDisplacement

/-- For any self-map $T : X \to X$ on an additive group, the zero set of the displacement
operator `ofFun (fun x ↦ x - T x)` coincides with `Function.fixedPoints T`. -/
theorem zeroSet_ofFun_sub_eq_fixedPoints {X : Type*} [AddGroup X] (T : X → X) :
    zeroSet (ofFun (fun x ↦ x - T x)) = Function.fixedPoints T := by
  ext x
  simp [Function.IsFixedPt, sub_eq_zero, eq_comm]

section Normed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- If $T : X \to X$ is $1$-Lipschitz on a real normed vector space, then the displacement
operator `ofFun (fun x ↦ x - T x)` is accretive. -/
theorem isAccretive_ofFun_sub_of_lipschitzWith_one {T : X → X} (hT : LipschitzWith 1 T) :
    IsAccretive (ofFun (fun x ↦ x - T x)) := by
  rintro x y _ _ rfl rfl γ hγ
  have hlip : ‖T x - T y‖ ≤ ‖x - y‖ := by simpa [dist_eq_norm] using hT.dist_le_mul x y
  have hdecomp : (1 + γ) • (x - y) =
      (x - y + γ • ((x - T x) - (y - T y))) + γ • (T x - T y) := by
    simp only [add_smul, one_smul, smul_sub]
    abel
  have htri : (1 + γ) * ‖x - y‖ ≤
      ‖x - y + γ • ((x - T x) - (y - T y))‖ + γ * ‖x - y‖ := by
    calc
      (1 + γ) * ‖x - y‖
          = ‖(1 + γ) • (x - y)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + γ)]
      _ ≤ ‖x - y + γ • ((x - T x) - (y - T y))‖ + ‖γ • (T x - T y)‖ := by
            rw [hdecomp]; exact norm_add_le _ _
      _ = ‖x - y + γ • ((x - T x) - (y - T y))‖ + γ * ‖T x - T y‖ := by
            rw [norm_smul, Real.norm_of_nonneg hγ.le]
      _ ≤ ‖x - y + γ • ((x - T x) - (y - T y))‖ + γ * ‖x - y‖ :=
            add_le_add_right (mul_le_mul_of_nonneg_left hlip hγ.le) _
  linarith

/-- **Banach contraction generation of $m$-accretive displacements**: if $T : X \to X$ is
$1$-Lipschitz on a real Banach space $X$, then `ofFun (fun x ↦ x - T x)` is $m$-accretive. -/
theorem isMAccretive_ofFun_sub_of_lipschitzWith_one [CompleteSpace X] {T : X → X}
    (hT : LipschitzWith 1 T) :
    IsMAccretive (ofFun (fun x ↦ x - T x)) := by
  refine ⟨isAccretive_ofFun_sub_of_lipschitzWith_one hT,
    fun γ hγ ↦ Set.eq_univ_of_forall fun w ↦ ?_⟩
  have h1γ : 0 < 1 + γ := by positivity
  have hratio_nonneg : 0 ≤ γ / (1 + γ) := div_nonneg hγ.le h1γ.le
  have hratio_lt : γ / (1 + γ) < 1 := (div_lt_one h1γ).mpr (by linarith)
  let K : ℝ≥0 := ⟨γ / (1 + γ), hratio_nonneg⟩
  let Φ : X → X := fun x ↦ (1 / (1 + γ)) • w + (γ / (1 + γ)) • T x
  have hΦ_lip : LipschitzWith K Φ := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [Φ, dist_eq_norm]
    calc
      ‖((1 / (1 + γ)) • w + (γ / (1 + γ)) • T x) -
          ((1 / (1 + γ)) • w + (γ / (1 + γ)) • T y)‖
          = ‖(γ / (1 + γ)) • (T x - T y)‖ := by congr 1; rw [smul_sub]; abel
      _ = (γ / (1 + γ)) * ‖T x - T y‖ := by rw [norm_smul, Real.norm_of_nonneg hratio_nonneg]
      _ ≤ (γ / (1 + γ)) * ‖x - y‖ :=
            mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hT.dist_le_mul x y)
              hratio_nonneg
  have hΦ_contr : ContractingWith K Φ := ⟨by exact_mod_cast hratio_lt, hΦ_lip⟩
  obtain ⟨x, hx_fix, -, -⟩ := hΦ_contr.exists_fixedPoint 0 (edist_ne_top _ _)
  refine mem_operatorRange_id_add_opSmul_iff.mpr ⟨x, x - T x, rfl, ?_⟩
  have hmul : (1 + γ) • Φ x = (1 + γ) • x := congrArg ((1 + γ) • ·) hx_fix
  have hlhs : (1 + γ) • Φ x = w + γ • T x := by
    dsimp only [Φ]
    rw [smul_add, smul_smul, smul_smul]
    have h1 : (1 + γ) * (1 / (1 + γ)) = 1 := by field_simp [h1γ.ne']
    have h2 : (1 + γ) * (γ / (1 + γ)) = γ := by field_simp [h1γ.ne']
    rw [h1, h2, one_smul]
  rw [hlhs, add_smul, one_smul] at hmul
  calc
    x + γ • (x - T x) = (x + γ • x) - γ • T x := by rw [smul_sub]; abel
    _ = (w + γ • T x) - γ • T x := by rw [← hmul]
    _ = w := add_sub_cancel_right w (γ • T x)

/-- The identity operator `ofFun id` is accretive on every real normed vector space. -/
theorem isAccretive_ofFun_id : IsAccretive (ofFun (id : X → X)) := by
  simpa using isAccretive_ofFun_sub_of_lipschitzWith_one
    ((LipschitzWith.const (0 : X)).weaken zero_le_one)

/-- The identity operator `ofFun id` is $m$-accretive on every real normed vector space (without
requiring completeness). -/
theorem isMAccretive_ofFun_id : IsMAccretive (ofFun (id : X → X)) := by
  refine ⟨isAccretive_ofFun_id, fun γ hγ ↦ Set.eq_univ_of_forall fun w ↦ ?_⟩
  have h1γ : 1 + γ ≠ 0 := by positivity
  refine mem_operatorRange_id_add_opSmul_iff.mpr ⟨(1 + γ)⁻¹ • w, (1 + γ)⁻¹ • w, rfl, ?_⟩
  calc
    (1 + γ)⁻¹ • w + γ • ((1 + γ)⁻¹ • w)
        = (1 + γ) • ((1 + γ)⁻¹ • w) := by rw [add_smul, one_smul]
    _ = ((1 + γ) * (1 + γ)⁻¹) • w := smul_smul _ _ _
    _ = w := by rw [mul_inv_cancel₀ h1γ, one_smul]

end Normed

end NonexpansiveDisplacement

/-! ### 6. Concrete Non-Hilbert Banach Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Nonlinear norm-projection map $S(x) = (\|x\|, 0)$ on $\mathbb{R} \times \mathbb{R}$ equipped
with the $\ell^\infty$ product norm. -/
def prodMaxNormMap (x : ℝ × ℝ) : ℝ × ℝ :=
  (‖x‖, 0)

/-- Definitional unfolding of `MonotoneOperator.prodMaxNormMap`. -/
theorem prodMaxNormMap_def (x : ℝ × ℝ) : prodMaxNormMap x = (‖x‖, 0) :=
  rfl

/-- Evaluation rule for `MonotoneOperator.prodMaxNormMap`. -/
@[simp, grind =]
theorem prodMaxNormMap_apply (x : ℝ × ℝ) : prodMaxNormMap x = (‖x‖, 0) :=
  rfl

/-- `prodMaxNormMap` is $1$-Lipschitz on $\mathbb{R} \times \mathbb{R}$ with respect to the
$\ell^\infty$ product norm. -/
theorem lipschitzWith_one_prodMaxNormMap : LipschitzWith 1 prodMaxNormMap := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, prodMaxNormMap_apply]
  rw [Prod.norm_def]
  simp [abs_norm_sub_norm_le]

/-- The nonlinear displacement `ofFun (fun x ↦ x - prodMaxNormMap x)` is $m$-accretive on the
non-Hilbert Banach space $\mathbb{R} \times \mathbb{R}$. -/
theorem isMAccretive_ofFun_sub_prodMaxNormMap :
    IsMAccretive (ofFun (fun x : ℝ × ℝ ↦ x - prodMaxNormMap x)) :=
  isMAccretive_ofFun_sub_of_lipschitzWith_one lipschitzWith_one_prodMaxNormMap

/-- The zero set of `ofFun (fun x ↦ x - prodMaxNormMap x)` is the closed nonnegative horizontal
ray $\{(t, 0) \mid t \ge 0\}$. -/
theorem zeroSet_ofFun_sub_prodMaxNormMap :
    zeroSet (ofFun (fun x : ℝ × ℝ ↦ x - prodMaxNormMap x)) =
      {x : ℝ × ℝ | 0 ≤ x.1 ∧ x.2 = 0} := by
  ext ⟨x₁, x₂⟩
  simp only [zeroSet_ofFun_sub_eq_fixedPoints, Function.mem_fixedPoints_iff,
    prodMaxNormMap_apply, Prod.mk.injEq, Set.mem_ofPred_eq, Prod.norm_def, Real.norm_eq_abs]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · subst h₂
    rw [abs_zero, max_eq_left (abs_nonneg x₁)] at h₁
    exact ⟨by rw [← h₁]; exact abs_nonneg x₁, rfl⟩
  · subst h₂
    exact ⟨by rw [abs_zero, max_eq_left (abs_nonneg x₁), abs_of_nonneg h₁], rfl⟩

/-- The $\ell^\infty$ product norm on $\mathbb{R} \times \mathbb{R}$ violates the Jordan–von
Neumann parallelogram law, so it cannot be induced by any real inner product. -/
theorem not_parallelogram_law_prod_real :
    ∃ e₁ e₂ : ℝ × ℝ,
      ‖e₁ + e₂‖ ^ 2 + ‖e₁ - e₂‖ ^ 2 ≠ 2 * (‖e₁‖ ^ 2 + ‖e₂‖ ^ 2) := by
  refine ⟨(1, 0), (0, 1), ?_⟩
  simp [Prod.norm_def]

/-- Non-Hilbert Banach witness on $\mathbb{R} \times \mathbb{R}$: the $\ell^\infty$ norm violates
the parallelogram law, while the nonlinear operator $x \mapsto \{x - (\|x\|, 0)\}$ is $m$-accretive,
non-additive, and has a nontrivial ray of zeros. -/
theorem exists_nonHilbert_banach_isMAccretive_prod :
    (∃ e₁ e₂ : ℝ × ℝ, ‖e₁ + e₂‖ ^ 2 + ‖e₁ - e₂‖ ^ 2 ≠ 2 * (‖e₁‖ ^ 2 + ‖e₂‖ ^ 2)) ∧
      ∃ S : ℝ × ℝ → ℝ × ℝ,
        S ((1, 0) + (0, 1)) ≠ S (1, 0) + S (0, 1) ∧
          IsMAccretive (ofFun (fun x ↦ x - S x)) ∧
          (0 : ℝ × ℝ) ∈ zeroSet (ofFun (fun x ↦ x - S x)) ∧
          ((1 : ℝ), (0 : ℝ)) ∈ zeroSet (ofFun (fun x ↦ x - S x)) ∧
          ((-1 : ℝ), (0 : ℝ)) ∉ zeroSet (ofFun (fun x ↦ x - S x)) := by
  refine ⟨not_parallelogram_law_prod_real, prodMaxNormMap, ?_,
    isMAccretive_ofFun_sub_prodMaxNormMap, ?_, ?_, ?_⟩
  · intro hadd
    have hfst := congrArg Prod.fst hadd
    simp [prodMaxNormMap_apply, Prod.norm_def] at hfst
  · rw [zeroSet_ofFun_sub_prodMaxNormMap]; simp
  · rw [zeroSet_ofFun_sub_prodMaxNormMap]; norm_num
  · rw [zeroSet_ofFun_sub_prodMaxNormMap]; norm_num

/-- The Banach sequence space $\ell^1(\mathbb{N})$ over $\mathbb{R}$ is infinite-dimensional. -/
theorem not_finiteDimensional_lp_one_nat :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := by
  intro hfin
  have hli : LinearIndependent ℝ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ)) := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    have hcoord : (∑ j ∈ s, g j • lp.single (E := fun _ : ℕ ↦ ℝ) 1 j (1 : ℝ)) i = 0 := by
      rw [hsum]; rfl
    rw [FunLike.coe_sum, Finset.sum_apply] at hcoord
    have hsimp : (∑ j ∈ s, (g j • lp.single (E := fun _ : ℕ ↦ ℝ) 1 j (1 : ℝ)) i) = g i := by
      rw [Finset.sum_eq_single i]
      · simp [lp.single_apply]
      · intro j _ hji
        simp [lp.single_apply, hji.symm]
      · intro hi_not
        exact absurd hi hi_not
    linarith
  have hcard : Cardinal.aleph0 ≤ Module.rank ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := by
    simpa [Cardinal.mk_nat] using hli.cardinal_le_rank
  exact (not_lt_of_ge hcard) (Module.rank_lt_aleph0 ℝ (lp (fun _ : ℕ ↦ ℝ) 1))

/-- The $\ell^1(\mathbb{N})$ norm violates the Jordan–von Neumann parallelogram law at the first two
standard basis vectors $e_0, e_1$. -/
theorem not_parallelogram_law_lp_one_nat :
    ∃ e₀ e₁ : lp (fun _ : ℕ ↦ ℝ) 1,
      ‖e₀ + e₁‖ ^ 2 + ‖e₀ - e₁‖ ^ 2 ≠ 2 * (‖e₀‖ ^ 2 + ‖e₁‖ ^ 2) := by
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single (E := fun _ : ℕ ↦ ℝ) 1 0 (1 : ℝ)
  let e₁ : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single (E := fun _ : ℕ ↦ ℝ) 1 1 (1 : ℝ)
  refine ⟨e₀, e₁, ?_⟩
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, lp.norm_single zero_lt_one]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁, lp.norm_single zero_lt_one]
  have hadd_eq : e₀ + e₁ =
      ∑ i ∈ ({0, 1} : Finset ℕ),
        lp.single (E := fun _ : ℕ ↦ ℝ) 1 i (if i = 0 then (1 : ℝ) else 1) := by
    rw [Finset.sum_pair zero_ne_one]
    simp [e₀, e₁]
  have hsub_eq : e₀ - e₁ =
      ∑ i ∈ ({0, 1} : Finset ℕ),
        lp.single (E := fun _ : ℕ ↦ ℝ) 1 i (if i = 0 then (1 : ℝ) else -1) := by
    rw [Finset.sum_pair zero_ne_one]
    simp [e₀, e₁, lp.single_neg, sub_eq_add_neg]
  have hadd_norm : ‖e₀ + e₁‖ = 2 := by
    have h := lp.norm_sum_single (E := fun _ : ℕ ↦ ℝ) (p := 1) (by simp)
      (fun i : ℕ ↦ if i = 0 then (1 : ℝ) else 1) ({0, 1} : Finset ℕ)
    rw [← hadd_eq, ENNReal.toReal_one, Finset.sum_pair zero_ne_one] at h
    simp only [Real.rpow_one] at h
    norm_num at h
    exact h
  have hsub_norm : ‖e₀ - e₁‖ = 2 := by
    have h := lp.norm_sum_single (E := fun _ : ℕ ↦ ℝ) (p := 1) (by simp)
      (fun i : ℕ ↦ if i = 0 then (1 : ℝ) else -1) ({0, 1} : Finset ℕ)
    rw [← hsub_eq, ENNReal.toReal_one, Finset.sum_pair zero_ne_one] at h
    simp only [Real.rpow_one] at h
    norm_num at h
    exact h
  rw [hadd_norm, hsub_norm, he₀, he₁]
  norm_num

/-- Infinite-dimensional non-Hilbert Banach witness on $\ell^1(\mathbb{N})$: $\ell^1(\mathbb{N})$ is
infinite-dimensional and violates the parallelogram law, and the nonlinear operator
$x \mapsto \{x - \|x\|_{\ell^1} e_0\}$ is $m$-accretive with multiple distinct zeros. -/
theorem exists_infiniteDimensional_nonHilbert_isMAccretive_lp_one :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 1) ∧
      (∃ u v : lp (fun _ : ℕ ↦ ℝ) 1, ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 ≠ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)) ∧
      ∃ A : lp (fun _ : ℕ ↦ ℝ) 1 → Set (lp (fun _ : ℕ ↦ ℝ) 1),
        IsMAccretive A ∧
          ∃ z₁ z₂ : lp (fun _ : ℕ ↦ ℝ) 1, z₁ ≠ z₂ ∧ z₁ ∈ zeroSet A ∧ z₂ ∈ zeroSet A := by
  let L₁ := lp (fun _ : ℕ ↦ ℝ) 1
  let e₀ : L₁ := lp.single (E := fun _ : ℕ ↦ ℝ) 1 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, lp.norm_single zero_lt_one]
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have hnorm : ‖e₀‖ = 0 := by rw [h0, norm_zero]
    linarith
  let S : L₁ → L₁ := fun x ↦ ‖x‖ • e₀
  have hS_lip : LipschitzWith 1 S := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [S, NNReal.coe_one, one_mul, dist_eq_norm]
    rw [← sub_smul, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]
    exact abs_norm_sub_norm_le x y
  refine ⟨not_finiteDimensional_lp_one_nat, not_parallelogram_law_lp_one_nat,
    ofFun (fun x ↦ x - S x), isMAccretive_ofFun_sub_of_lipschitzWith_one hS_lip,
    0, e₀, he₀_ne.symm, ?_, ?_⟩
  · rw [zeroSet_ofFun_sub_eq_fixedPoints, Function.mem_fixedPoints_iff]
    simp [S]
  · rw [zeroSet_ofFun_sub_eq_fixedPoints, Function.mem_fixedPoints_iff]
    simp [S, he₀_norm]

/-- Separation of `IsAccretive` and `IsMAccretive`: on any nontrivial real normed vector space $X$,
the origin-supported zero operator $A_0(x) = \{u \mid x = 0 \wedge u = 0\}$ has nonempty graph and
is accretive, but is not $m$-accretive. -/
theorem exists_isAccretive_not_isMAccretive (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Nontrivial X] :
    ∃ A : X → Set X, (graph A).Nonempty ∧ IsAccretive A ∧ ¬ IsMAccretive A := by
  let A₀ : X → Set X := fun x ↦ {u | x = 0 ∧ u = 0}
  refine ⟨A₀, ⟨(0, 0), mem_graph_iff.mpr ⟨rfl, rfl⟩⟩, ?_, ?_⟩
  · rintro _ _ _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ _ _
    simp
  · intro hm
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
    obtain ⟨y, u, ⟨hy0, hu0⟩, heq⟩ := hm.exists_mem_add_smul_eq zero_lt_one x₀
    subst hy0; subst hu0
    simp at heq
    exact hx₀ heq.symm

/-- On any nontrivial real normed vector space $X$, the negated identity `ofFun (fun x ↦ -x)` is
not accretive. -/
theorem not_isAccretive_ofFun_neg_id (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Nontrivial X] :
    ¬ IsAccretive (ofFun (fun x : X ↦ -x)) := by
  intro hA
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  have hle := hA (x := x₀) (y := 0) (u := -x₀) (v := 0) rfl (by simp) zero_lt_one
  rw [sub_zero, sub_zero, one_smul, add_neg_cancel, norm_zero] at hle
  exact hx₀ (norm_le_zero_iff.mp hle)

/-- Sharpness of `IsAccretive` in `IsAccretive.subsingleton_setResolvent`: for the non-accretive
operator `ofFun (fun x ↦ -x)` on a nontrivial space $X$, the unit-step resolvent at `0` equals
`Set.univ` and is not a subsingleton. -/
theorem exists_not_isAccretive_not_subsingleton_setResolvent (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Nontrivial X] :
    ∃ A : X → Set X, ¬ IsAccretive A ∧ ¬ (setResolvent A 1 0).Subsingleton := by
  refine ⟨ofFun (fun x : X ↦ -x), not_isAccretive_ofFun_neg_id X, fun hsub ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  have hx₀_mem : x₀ ∈ setResolvent (ofFun (fun x : X ↦ -x)) 1 0 :=
    mem_setResolvent_iff.mpr ⟨-x₀, rfl, by simp⟩
  have h0_mem : (0 : X) ∈ setResolvent (ofFun (fun x : X ↦ -x)) 1 0 :=
    mem_setResolvent_iff.mpr ⟨0, by simp, by simp⟩
  exact hx₀ (hsub hx₀_mem h0_mem)

/-- At the negative stepsize $\gamma = -1 < 0$, the set-valued resolvent of `ofFun id` at `0` is
`Set.univ`. -/
theorem setResolvent_ofFun_id_neg_one_zero_eq_univ {X : Type*} [AddCommGroup X] [Module ℝ X] :
    setResolvent (ofFun (id : X → X)) (-1) 0 = Set.univ := by
  ext y
  simp [mem_setResolvent_iff]

/-- Sharpness of the positivity guard $0 < \gamma$ in `IsAccretive.subsingleton_setResolvent`: on
any nontrivial real normed vector space $X$, `ofFun id` is $m$-accretive, yet at $\gamma = -1 < 0$
its set-valued resolvent `setResolvent (ofFun id) (-1) 0` is not a subsingleton. -/
theorem exists_isMAccretive_not_subsingleton_setResolvent_neg (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Nontrivial X] :
    ∃ A : X → Set X, IsMAccretive A ∧ ¬ (setResolvent A (-1) 0).Subsingleton := by
  refine ⟨ofFun (id : X → X), isMAccretive_ofFun_id, ?_⟩
  rw [setResolvent_ofFun_id_neg_one_zero_eq_univ]
  intro hsub
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  exact hx₀ (hsub (Set.mem_univ x₀) (Set.mem_univ 0))

end Witnesses

end MonotoneOperator
