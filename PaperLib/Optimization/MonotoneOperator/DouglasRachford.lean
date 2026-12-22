module

public import PaperLib.Optimization.MonotoneOperator.Halpern
public import PaperLib.Optimization.ScaledRelativeGraph.Classes

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Dynamics.FixedPoints.Topology
import PaperLib.Optimization.MonotoneOperator.PreconditionedForwardBackward
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Douglas–Rachford Splitting, Cocoercive Sums, and Sublinear/Linear Rates

Reusable Hilbert-space and inner-product-space theory for Douglas–Rachford and Peaceman–Rachford
operator splitting:

1. **Peaceman–Rachford and Douglas–Rachford operators**: `peacemanRachfordOp`, `drOperator`,
   `drOperator_eq_add_smul_sub`, $1$-Lipschitzness of `peacemanRachfordOp`,
   $(\lambda/2)$-averagedness ($\lambda \in (0, 2)$) and $1$-Lipschitzness ($\lambda \in [0, 2]$)
   of `drOperator`, closedness and convexity of fixed-point sets, `infDist_drOperator_le`, and
   zero-set correspondence (`mem_zeroSet_opAdd_iff_exists_fixedPoint_drOperator`).
2. **Cocoercive maximal monotone operators and `zer(A + B)` geometry**: Minty-compactness proof
   that every set-valued $\beta$-cocoercive ($\beta > 0$) maximally monotone operator on a Hilbert
   space is everywhere single-valued (`IsMaximalMonotone.exists_unique_mem_of_isSetCocoercive`,
   `IsMaximalMonotone.eq_ofFun_of_isSetCocoercive`), maximal monotonicity of `opAdd A B`
   (`IsMaximalMonotone.opAdd_of_isSetCocoercive`), and closedness and convexity of
   `zeroSet (opAdd A B)`.
3. **Exact $O(1/N)$ residual rate for $(1/2)$-averaged KM and $\lambda = 1$ DR**:
   sharp PEP telescoping proof of
   $\|\tfrac{1}{2} S(w_N) - \tfrac{1}{2} w_N\|^2 \le \frac{(N-1)^{N-1}}{N^N}\|w_1 - w^\star\|^2$
   (`norm_half_sub_kmHalf_sq_le`) and specialization `norm_drOperator_one_sub_sq_le`.
4. **Error-bound linear convergence and restricted strong monotonicity**:
   `HasErrorBoundOn`, `SatisfiesErrorBoundOn`, linear contraction with rate
   $\sqrt{1 - \mu^{-2}(2/\lambda - 1)}$ (`infDist_fixedPoints_drSeq_succ_le_of_hasErrorBoundOn`,
   `pos_and_sq_ge_of_hasErrorBoundOn_notMem`), converse
   (`hasErrorBoundOn_of_infDist_drOperator_le`), `IsRestrictedStronglyMonotone`, and explicit error
   bound via an exact three-square SOS identity (`hasErrorBoundOn_of_isRestrictedStronglyMonotone`).
5. **Nontrivial `[Nontrivial H]` witnesses and sharpness counterexamples**.

## Main declarations

- `resolvent_ofFun_zero`, `peacemanRachfordOp`, `peacemanRachfordOp_def`,
  `peacemanRachfordOp_apply`, `drOperator`, `drOperator_def`, `drOperator_apply`,
  `drOperator_eq_add_smul_sub`, `lipschitzWith_one_peacemanRachfordOp`, `isAveraged_drOperator`,
  `lipschitzWith_one_drOperator`, `isClosed_fixedPoints_drOperator`,
  `convex_fixedPoints_drOperator`, `infDist_drOperator_le`, `mem_fixedPoints_drOperator_iff`,
  `mem_zeroSet_opAdd_iff_exists_fixedPoint_drOperator`.
- `IsMaximalMonotone.exists_unique_mem_of_isSetCocoercive`,
  `IsMaximalMonotone.eq_ofFun_of_isSetCocoercive`,
  `IsMaximalMonotone.opAdd_of_isSetCocoercive`, `isClosed_zeroSet_opAdd_of_isSetCocoercive`,
  `convex_zeroSet_opAdd_of_isSetCocoercive`.
- `norm_half_sub_kmHalf_sq_le`, `norm_drOperator_one_sub_sq_le`.
- `HasErrorBoundOn`, `SatisfiesErrorBoundOn`, `pos_and_sq_ge_of_hasErrorBoundOn_notMem`,
  `infDist_fixedPoints_drSeq_succ_le_of_hasErrorBoundOn`,
  `infDist_fixedPoints_drSeq_succ_le_of_hasErrorBoundOn_notMem`,
  `hasErrorBoundOn_of_infDist_drOperator_le`, `IsRestrictedStronglyMonotone`,
  `hasErrorBoundOn_of_isRestrictedStronglyMonotone`.
- `fixedPoints_drOperator_zero_eq_univ`,
  `exists_nontrivial_drOperator_zero_fixedPoints_not_zeroSet`,
  `exists_nontrivial_errorBound_lt_two_div_sub_one`.

## References

* Hadi Abbaszadehpeivasti, Moslem Zamani, *On the convergence rate of the Douglas-Rachford
  splitting algorithm*, arXiv:2509.06676 (2025) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal

namespace MonotoneOperator

/-! ### Peaceman–Rachford and Douglas–Rachford Splitting Operators -/

section DROperatorsAlgebra

/-- The resolvent of the constant zero operator `ofFun 0` is the identity map. -/
@[simp]
theorem resolvent_ofFun_zero {H : Type*} [AddCommMonoid H] [Module ℝ H] (γ : ℝ) (y : H) :
    resolvent (ofFun (0 : H → H)) γ y = y := by
  obtain ⟨u, hu, heq⟩ := resolvent_spec_of_exists (A := ofFun (0 : H → H)) (γ := γ) (y := y)
    ⟨y, 0, rfl, by simp⟩
  rw [mem_ofFun_iff] at hu
  simpa [hu] using heq

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Peaceman–Rachford operator $R_{\gamma A} \circ R_{\gamma B} = (2 J_{\gamma A} - I) \circ
(2 J_{\gamma B} - I)$. -/
@[expose] noncomputable def peacemanRachfordOp (A B : H → Set H) (γ : ℝ) (w : H) : H :=
  reflectedOp (resolvent A γ) (reflectedOp (resolvent B γ) w)

theorem peacemanRachfordOp_def (A B : H → Set H) (γ : ℝ) :
    peacemanRachfordOp A B γ =
      fun w ↦ reflectedOp (resolvent A γ) (reflectedOp (resolvent B γ) w) := rfl

@[simp, grind =] theorem peacemanRachfordOp_apply (A B : H → Set H) (γ : ℝ) (w : H) :
    peacemanRachfordOp A B γ w =
      reflectedOp (resolvent A γ) (reflectedOp (resolvent B γ) w) := rfl

/-- Douglas–Rachford splitting operator $T_{\mathrm{DR}} = (1 - \lambda/2) I +
(\lambda/2) R_{\gamma A} \circ R_{\gamma B}$. -/
@[expose] noncomputable def drOperator (A B : H → Set H) (γ lam : ℝ) (w : H) : H :=
  (1 - lam / 2) • w + (lam / 2) • peacemanRachfordOp A B γ w

theorem drOperator_def (A B : H → Set H) (γ lam : ℝ) :
    drOperator A B γ lam =
      fun w ↦ (1 - lam / 2) • w + (lam / 2) • peacemanRachfordOp A B γ w := rfl

@[simp, grind =] theorem drOperator_apply (A B : H → Set H) (γ lam : ℝ) (w : H) :
    drOperator A B γ lam w = (1 - lam / 2) • w + (lam / 2) • peacemanRachfordOp A B γ w := rfl

/-- Residual form: $T_{\mathrm{DR}}(w) = w + \lambda (J_{\gamma A}(2 J_{\gamma B}(w) - w) -
J_{\gamma B}(w))$. -/
theorem drOperator_eq_add_smul_sub (A B : H → Set H) (γ lam : ℝ) (w : H) :
    drOperator A B γ lam w =
      w + lam • (resolvent A γ ((2 : ℝ) • resolvent B γ w - w) - resolvent B γ w) := by
  rw [drOperator_apply, peacemanRachfordOp_apply, reflectedOp_apply, reflectedOp_apply]
  have hpr : (2 : ℝ) • resolvent A γ ((2 : ℝ) • resolvent B γ w - w) -
      ((2 : ℝ) • resolvent B γ w - w) =
      w + (2 : ℝ) • (resolvent A γ ((2 : ℝ) • resolvent B γ w - w) - resolvent B γ w) := by
    rw [smul_sub]; abel
  rw [hpr, smul_add, smul_smul, sub_smul, one_smul, show (lam / 2) * 2 = lam by ring]; abel

/-- At $\lambda = 0$, the Douglas–Rachford operator reduces to the identity. -/
theorem drOperator_zero_right (A B : H → Set H) (γ : ℝ) (w : H) :
    drOperator A B γ 0 w = w := by simp

/-- For $\lambda \neq 0$, `w ∈ Fix (drOperator A B γ lam)` iff `peacemanRachfordOp A B γ w = w`. -/
theorem mem_fixedPoints_drOperator_iff (A B : H → Set H) (γ : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    {w : H} :
    w ∈ Function.fixedPoints (drOperator A B γ lam) ↔ peacemanRachfordOp A B γ w = w := by
  rw [Function.mem_fixedPoints_iff, drOperator_apply]
  refine ⟨fun h ↦ smul_right_injective H (div_ne_zero hlam two_ne_zero) ?_,
    fun h ↦ by rw [h, ← add_smul, sub_add_cancel, one_smul]⟩
  have hsub := congrArg (fun z : H ↦ z - (1 - lam / 2) • w) h
  rw [add_sub_cancel_left] at hsub
  exact hsub.trans (by rw [sub_smul, one_smul]; abel)

/-- Fixed-point characterization of `peacemanRachfordOp` in terms of resolvents. -/
theorem mem_fixedPoints_peacemanRachfordOp_iff (A B : H → Set H) (γ : ℝ) (w : H) :
    w ∈ Function.fixedPoints (peacemanRachfordOp A B γ) ↔
      resolvent A γ ((2 : ℝ) • resolvent B γ w - w) = resolvent B γ w := by
  rw [Function.mem_fixedPoints_iff, peacemanRachfordOp_apply, reflectedOp_apply, reflectedOp_apply]
  refine ⟨fun h ↦ smul_right_injective H (by norm_num : (2 : ℝ) ≠ 0) ?_, fun h ↦ by rw [h]; abel⟩
  have hsub := congrArg (fun z : H ↦ z + ((2 : ℝ) • resolvent B γ w - w)) h
  rw [sub_add_cancel] at hsub
  dsimp only
  rw [hsub]; abel
end DROperatorsAlgebra

section DROperatorsHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For maximally monotone $A, B$ and $\gamma > 0$, `peacemanRachfordOp A B γ` is $1$-Lipschitz. -/
theorem lipschitzWith_one_peacemanRachfordOp {A B : H → Set H} (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) {γ : ℝ} (hγ : 0 < γ) :
    LipschitzWith 1 (peacemanRachfordOp A B γ) := by
  have hRA := isFirmlyNonexpansive_iff_lipschitzWith_one_reflectedOp.mp
    (hA.isFirmlyNonexpansive_resolvent hγ)
  have hRB := isFirmlyNonexpansive_iff_lipschitzWith_one_reflectedOp.mp
    (hB.isFirmlyNonexpansive_resolvent hγ)
  change LipschitzWith 1 (reflectedOp (resolvent A γ) ∘ reflectedOp (resolvent B γ))
  simpa only [mul_one] using hRA.comp hRB

/-- For maximally monotone $A, B$, $\gamma > 0$, and $\lambda \in (0, 2)$, `drOperator A B γ lam`
is $(\lambda / 2)$-averaged. -/
theorem isAveraged_drOperator {A B : H → Set H} (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) {γ lam : ℝ} (hγ : 0 < γ) (hlam : lam ∈ Set.Ioo (0 : ℝ) 2) :
    IsAveraged (lam / 2) (drOperator A B γ lam) :=
  isAveraged_iff.mpr ⟨⟨by linarith [hlam.1], by linarith [hlam.2]⟩, peacemanRachfordOp A B γ,
    lipschitzWith_one_peacemanRachfordOp hA hB hγ, fun w ↦ drOperator_apply A B γ lam w⟩

/-- For maximally monotone $A, B$, $\gamma > 0$, and $\lambda \in [0, 2]$, `drOperator A B γ lam`
is $1$-Lipschitz. -/
theorem lipschitzWith_one_drOperator {A B : H → Set H} (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) {γ lam : ℝ} (hγ : 0 < γ) (hlam : lam ∈ Set.Icc (0 : ℝ) 2) :
    LipschitzWith 1 (drOperator A B γ lam) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, drOperator_apply, drOperator_apply]
  have h1 : 0 ≤ 1 - lam / 2 := by linarith [hlam.2]
  have h2 : 0 ≤ lam / 2 := by linarith [hlam.1]
  have hpr : ‖peacemanRachfordOp A B γ x - peacemanRachfordOp A B γ y‖ ≤ ‖x - y‖ := by
    simpa [dist_eq_norm] using (lipschitzWith_one_peacemanRachfordOp hA hB hγ).dist_le_mul x y
  have hdiff : ((1 - lam / 2) • x + (lam / 2) • peacemanRachfordOp A B γ x) -
      ((1 - lam / 2) • y + (lam / 2) • peacemanRachfordOp A B γ y) =
      (1 - lam / 2) • (x - y) +
        (lam / 2) • (peacemanRachfordOp A B γ x - peacemanRachfordOp A B γ y) := by
    rw [smul_sub, smul_sub]; abel
  calc ‖((1 - lam / 2) • x + (lam / 2) • peacemanRachfordOp A B γ x) -
          ((1 - lam / 2) • y + (lam / 2) • peacemanRachfordOp A B γ y)‖
      ≤ ‖(1 - lam / 2) • (x - y)‖ +
          ‖(lam / 2) • (peacemanRachfordOp A B γ x - peacemanRachfordOp A B γ y)‖ := by
        rw [hdiff]; exact norm_add_le _ _
    _ ≤ (1 - lam / 2) * ‖x - y‖ + (lam / 2) * ‖x - y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]; gcongr
    _ = ‖x - y‖ := by ring

private lemma convex_fixedPoints_of_lip1 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : E → E} (hT : LipschitzWith 1 T) :
    Convex ℝ (Function.fixedPoints T) := by
  intro x hx y hy a b ha hb hab
  change T (a • x + b • y) = a • x + b • y
  set z : E := a • x + b • y
  have hzx : z - x = b • (y - x) := by
    dsimp only [z]; rw [show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]; abel
  have hzy : z - y = -(a • (y - x)) := by
    dsimp only [z]; rw [show b = 1 - a by linarith, sub_smul, one_smul, smul_sub]; abel
  have hTx : ‖T z - x‖ ≤ ‖z - x‖ := by
    simpa [dist_eq_norm, Function.mem_fixedPoints_iff.mp hx] using hT.dist_le_mul z x
  have hTy : ‖T z - y‖ ≤ ‖z - y‖ := by
    simpa [dist_eq_norm, Function.mem_fixedPoints_iff.mp hy] using hT.dist_le_mul z y
  have hcomb : T z - z = a • (T z - x) + b • (T z - y) := by
    calc T z - z = (a + b) • T z - (a • x + b • y) := by rw [hab, one_smul]
      _ = _ := by rw [add_smul, smul_sub, smul_sub]; abel
  have haff := norm_one_sub_smul_add_smul_sq b (T z - x) (T z - y)
  rw [show 1 - b = a by linarith, ← hcomb, show (T z - x) - (T z - y) = y - x by abel] at haff
  have h1 : ‖T z - x‖ ^ 2 ≤ b ^ 2 * ‖y - x‖ ^ 2 := by
    rw [show b ^ 2 * ‖y - x‖ ^ 2 = ‖z - x‖ ^ 2 by
      rw [hzx, norm_smul, Real.norm_of_nonneg hb, mul_pow]]
    exact pow_le_pow_left₀ (norm_nonneg _) hTx 2
  have h2 : ‖T z - y‖ ^ 2 ≤ a ^ 2 * ‖y - x‖ ^ 2 := by
    rw [show a ^ 2 * ‖y - x‖ ^ 2 = ‖z - y‖ ^ 2 by
      rw [hzy, norm_neg, norm_smul, Real.norm_of_nonneg ha, mul_pow]]
    exact pow_le_pow_left₀ (norm_nonneg _) hTy 2
  have hcoef : a * b ^ 2 + b * a ^ 2 - b * a = 0 := by
    rw [show a * b ^ 2 + b * a ^ 2 - b * a = a * b * (a + b - 1) by ring, hab, sub_self, mul_zero]
  have hle : ‖T z - z‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (T z - z)]))

/-- For $\lambda \in [0, 2]$ and $\gamma > 0$, `Function.fixedPoints (drOperator A B γ lam)` is
closed. -/
theorem isClosed_fixedPoints_drOperator {A B : H → Set H} (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) {γ lam : ℝ} (hγ : 0 < γ) (hlam : lam ∈ Set.Icc (0 : ℝ) 2) :
    IsClosed (Function.fixedPoints (drOperator A B γ lam)) :=
  isClosed_fixedPoints (lipschitzWith_one_drOperator hA hB hγ hlam).continuous

/-- For $\lambda \in [0, 2]$ and $\gamma > 0$, `Function.fixedPoints (drOperator A B γ lam)` is
convex. -/
theorem convex_fixedPoints_drOperator {A B : H → Set H} (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) {γ lam : ℝ} (hγ : 0 < γ) (hlam : lam ∈ Set.Icc (0 : ℝ) 2) :
    Convex ℝ (Function.fixedPoints (drOperator A B γ lam)) :=
  convex_fixedPoints_of_lip1 (lipschitzWith_one_drOperator hA hB hγ hlam)

/-- Single-step infimal-distance contraction toward fixed points for any $1$-Lipschitz map. -/
theorem infDist_apply_le_of_lipschitzWith_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : E → E} (hT : LipschitzWith 1 T)
    (hfix : (Function.fixedPoints T).Nonempty) (w : E) :
    Metric.infDist (T w) (Function.fixedPoints T) ≤ Metric.infDist w (Function.fixedPoints T) := by
  simpa only [metricInfDist_id] using
    metricInfDist_apply_le (isMetricNonexpansive_id_iff.mpr hT) hfix w

/-- For $\lambda \in [0, 2]$ and $\gamma > 0$, applying `drOperator A B γ lam` does not increase
the distance to its fixed-point set. -/
theorem infDist_drOperator_le {A B : H → Set H} (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) {γ lam : ℝ} (hγ : 0 < γ) (hlam : lam ∈ Set.Icc (0 : ℝ) 2)
    (hfix : (Function.fixedPoints (drOperator A B γ lam)).Nonempty) (w : H) :
    Metric.infDist (drOperator A B γ lam w) (Function.fixedPoints (drOperator A B γ lam)) ≤
      Metric.infDist w (Function.fixedPoints (drOperator A B γ lam)) :=
  infDist_apply_le_of_lipschitzWith_one (lipschitzWith_one_drOperator hA hB hγ hlam) hfix w

/-- Every fixed point $w^\star$ of `drOperator A B γ lam` ($\lambda \neq 0$, $\gamma > 0$) projects
via $J_{\gamma B}$ into $\mathrm{zer}(A + B)$. -/
theorem resolvent_mem_zeroSet_opAdd_of_mem_fixedPoints_drOperator {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {γ lam : ℝ} (hγ : 0 < γ)
    (hlam : lam ≠ 0) {wStar : H} (hw : wStar ∈ Function.fixedPoints (drOperator A B γ lam)) :
    resolvent B γ wStar ∈ zeroSet (opAdd A B) := by
  have hres : resolvent A γ ((2 : ℝ) • resolvent B γ wStar - wStar) = resolvent B γ wStar :=
    (mem_fixedPoints_peacemanRachfordOp_iff A B γ wStar).mp
      ((mem_fixedPoints_drOperator_iff A B γ hlam).mp hw)
  have huA : γ⁻¹ • (((2 : ℝ) • resolvent B γ wStar - wStar) - resolvent B γ wStar) ∈
      A (resolvent B γ wStar) := by
    have hmem := hA.sub_resolvent_mem hγ ((2 : ℝ) • resolvent B γ wStar - wStar)
    rwa [hres] at hmem
  rw [mem_zeroSet_iff, mem_opAdd_iff]
  refine ⟨_, huA, γ⁻¹ • (wStar - resolvent B γ wStar), hB.sub_resolvent_mem hγ wStar, ?_⟩
  rw [show ((2 : ℝ) • resolvent B γ wStar - wStar) - resolvent B γ wStar =
    -(wStar - resolvent B γ wStar) by rw [two_smul]; abel, smul_neg, neg_add_cancel]

/-- Exact zero-set correspondence for Douglas–Rachford splitting: for maximally monotone $A, B$,
$\gamma > 0$, and $\lambda \neq 0$, $x^\star \in \mathrm{zer}(A + B)$ iff
$x^\star = J_{\gamma B}(w^\star)$ for some $w^\star \in \mathrm{Fix}(T_{\mathrm{DR}})$. -/
theorem mem_zeroSet_opAdd_iff_exists_fixedPoint_drOperator {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {γ lam : ℝ} (hγ : 0 < γ)
    (hlam : lam ≠ 0) {xStar : H} :
    xStar ∈ zeroSet (opAdd A B) ↔
      ∃ wStar ∈ Function.fixedPoints (drOperator A B γ lam), xStar = resolvent B γ wStar := by
  refine ⟨fun hx ↦ ?_, fun ⟨wStar, hwStar, hx⟩ ↦
    hx ▸ resolvent_mem_zeroSet_opAdd_of_mem_fixedPoints_drOperator hA hB hγ hlam hwStar⟩
  rw [mem_zeroSet_iff, mem_opAdd_iff] at hx
  obtain ⟨u, hu, v, hv, huv⟩ := hx
  let wStar : H := xStar + γ • v
  have hBw : xStar = resolvent B γ wStar := (hB.eq_resolvent_iff hγ).mpr ⟨v, hv, rfl⟩
  have hAw : xStar = resolvent A γ ((2 : ℝ) • resolvent B γ wStar - wStar) := by
    rw [← hBw, show (2 : ℝ) • xStar - wStar = xStar + γ • (-v) by
      dsimp only [wStar]; rw [two_smul, smul_neg]; abel]
    exact (hA.eq_resolvent_iff hγ).mpr ⟨-v, (eq_neg_of_add_eq_zero_left huv) ▸ hu, rfl⟩
  refine ⟨wStar, ?_, hBw⟩
  rw [Function.mem_fixedPoints_iff, drOperator_eq_add_smul_sub, ← hAw, ← hBw, sub_self,
    smul_zero, add_zero]
end DROperatorsHilbert

/-! ### Cocoercive Maximal Monotone Operators and `zer(A + B)` Geometry -/

section CocoerciveMaximalSum
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every maximally monotone, set-valued $\beta$-cocoercive ($\beta > 0$) operator on a real
Hilbert space is everywhere single-valued: `∀ x, ∃! u, u ∈ B x`. -/
theorem IsMaximalMonotone.exists_unique_mem_of_isSetCocoercive {B : H → Set H}
    (hB : IsMaximalMonotone B) {β : ℝ} (hcoc : IsSetCocoercive β B) (hβ : 0 < β) (y : H) :
    ∃! u : H, u ∈ B y := by
  let C : H → Set H := MonotoneOperator.opInv B
  have hC : IsMaximalMonotone C := hB.opInv
  have hC_strong : IsSetStronglyMonotone β C :=
    isSetCocoercive_iff_isSetStronglyMonotone_opInv.mp hcoc
  have hstep : ∀ k : ℕ, ∃ x : H, y - ((k : ℝ) + 1)⁻¹ • x ∈ C x := fun k ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    obtain ⟨x, u, hu, hgu⟩ := (hC.opSmul hk_pos).surjective_id_add (((k : ℝ) + 1) • y)
    have h2 := congrArg (fun z : H ↦ ((k : ℝ) + 1)⁻¹ • z) hgu
    dsimp only at h2
    rw [inv_smul_smul₀ hk_pos.ne', smul_sub, inv_smul_smul₀ hk_pos.ne'] at h2
    exact ⟨x, h2 ▸ hu⟩
  choose x hx using hstep
  obtain ⟨⟨x₀, u₀⟩, hx₀⟩ := hC.graph_nonempty
  rw [mem_graph_iff] at hx₀
  let R : ℝ := ‖x₀‖ + (‖y - u₀‖ + ‖x₀‖) / β
  have hx_bd : ∀ k : ℕ, ‖x k‖ ≤ R := fun k ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk_inv_le : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hsm := hC_strong (hx k) hx₀
    rw [show (y - ((k : ℝ) + 1)⁻¹ • x k) - u₀ =
        (y - u₀ - ((k : ℝ) + 1)⁻¹ • x₀) - ((k : ℝ) + 1)⁻¹ • (x k - x₀) by rw [smul_sub]; abel,
      inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hsm
    have hdrop : 0 ≤ ((k : ℝ) + 1)⁻¹ * ‖x k - x₀‖ ^ 2 := by positivity
    have hcs := real_inner_le_norm (x k - x₀) (y - u₀ - ((k : ℝ) + 1)⁻¹ • x₀)
    have hrhs : ‖y - u₀ - ((k : ℝ) + 1)⁻¹ • x₀‖ ≤ ‖y - u₀‖ + ‖x₀‖ := by
      have hmul : ((k : ℝ) + 1)⁻¹ * ‖x₀‖ ≤ ‖x₀‖ :=
        mul_le_of_le_one_left (norm_nonneg x₀) hk_inv_le
      have htri : ‖y - u₀ - ((k : ℝ) + 1)⁻¹ • x₀‖ ≤
          ‖y - u₀‖ + ‖((k : ℝ) + 1)⁻¹ • x₀‖ := norm_sub_le _ _
      rw [norm_smul, Real.norm_of_nonneg (by positivity)] at htri
      linarith
    have hsq : β * ‖x k - x₀‖ ^ 2 ≤ ‖x k - x₀‖ * (‖y - u₀‖ + ‖x₀‖) :=
      (by linarith : β * ‖x k - x₀‖ ^ 2 ≤ _).trans (mul_le_mul_of_nonneg_left hrhs (norm_nonneg _))
    have hsub_le : ‖x k - x₀‖ ≤ (‖y - u₀‖ + ‖x₀‖) / β := by
      rcases eq_or_lt_of_le (norm_nonneg (x k - x₀)) with h0 | hpos
      · rw [← h0]; positivity
      · rw [le_div_iff₀ hβ]; nlinarith
    calc ‖x k‖ = ‖(x k - x₀) + x₀‖ := by abel_nf
      _ ≤ ‖x k - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ ≤ R := by dsimp only [R]; linarith
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' Set.range x)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
      (isBounded_iff_forall_norm_le.mpr ⟨R, by rintro _ ⟨k, rfl⟩; exact hx_bd k⟩)
  obtain ⟨xStar, φ, hφ, hx_weak⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun k ↦ mem_range_self k
  have hu_lim : Tendsto (fun k : ℕ ↦ y - ((k : ℝ) + 1)⁻¹ • x k) atTop (𝓝 y) := by
    have hsm_zero : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • x k) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * max 0 R) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const (max 0 R)
      exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left ((hx_bd k).trans (le_max_right 0 R)) (by positivity)) h0
    simpa using tendsto_const_nhds.sub hsm_zero
  have hy_mem_C : y ∈ C xStar :=
    hC.mem_of_tendsto_toWeakSpace_of_tendsto hx_weak (hu_lim.comp hφ.tendsto_atTop) fun k ↦
      hx (φ k)
  exact ⟨xStar, by simpa [C, mem_opInv_iff] using hy_mem_C,
    fun u' hu' ↦ (hcoc.isAtMostSingleValued hβ) y hu' (by simpa [C, mem_opInv_iff] using hy_mem_C)⟩

/-- Every maximally monotone, set-valued $\beta$-cocoercive ($\beta > 0$) operator on a real
Hilbert space is `ofFun b` for some $\beta$-cocoercive `b : H → H`. -/
theorem IsMaximalMonotone.eq_ofFun_of_isSetCocoercive {B : H → Set H}
    (hB : IsMaximalMonotone B) {β : ℝ} (hcoc : IsSetCocoercive β B) (hβ : 0 < β) :
    ∃ b : H → H, IsCocoercive β b ∧ B = ofFun b := by
  classical
  have hex : ∀ x : H, ∃! u : H, u ∈ B x := hB.exists_unique_mem_of_isSetCocoercive hcoc hβ
  let b : H → H := fun x ↦ Classical.choose (hex x).exists
  have hb_mem : ∀ x : H, b x ∈ B x := fun x ↦ Classical.choose_spec (hex x).exists
  have hB_eq : B = ofFun b := by
    funext x; ext u; rw [mem_ofFun_iff]
    exact ⟨fun hu ↦ (hex x).unique hu (hb_mem x), fun hu ↦ hu ▸ hb_mem x⟩
  exact ⟨b, isSetCocoercive_ofFun_iff.mp (hB_eq ▸ hcoc), hB_eq⟩

/-- If $A, B$ are maximally monotone on a real Hilbert space and $B$ is set-valued
$\beta$-cocoercive with $\beta > 0$, then $A + B$ is maximally monotone. -/
theorem IsMaximalMonotone.opAdd_of_isSetCocoercive {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {β : ℝ} (hcoc : IsSetCocoercive β B)
    (hβ : 0 < β) :
    IsMaximalMonotone (opAdd A B) := by
  obtain ⟨b, hb_coc, hB_eq⟩ := hB.eq_ofFun_of_isSetCocoercive hcoc hβ
  rw [hB_eq]
  exact hA.opAdd_ofFun_of_lipschitzWith (hb_coc.isMonotoneOperator hβ.le) (hb_coc.lipschitzWith hβ)

/-- Under the hypotheses of `IsMaximalMonotone.opAdd_of_isSetCocoercive`, `zeroSet (opAdd A B)`
is closed. -/
theorem isClosed_zeroSet_opAdd_of_isSetCocoercive {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {β : ℝ} (hcoc : IsSetCocoercive β B)
    (hβ : 0 < β) :
    IsClosed (zeroSet (opAdd A B)) :=
  (hA.opAdd_of_isSetCocoercive hB hcoc hβ).isClosed_zeroSet

/-- Under the hypotheses of `IsMaximalMonotone.opAdd_of_isSetCocoercive`, `zeroSet (opAdd A B)`
is convex. -/
theorem convex_zeroSet_opAdd_of_isSetCocoercive {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {β : ℝ} (hcoc : IsSetCocoercive β B)
    (hβ : 0 < β) :
    Convex ℝ (zeroSet (opAdd A B)) :=
  (hA.opAdd_of_isSetCocoercive hB hcoc hβ).convex_zeroSet
end CocoerciveMaximalSum

/-! ### Exact $O(1/N)$ Residual Rate for $(1/2)$-Averaged KM and $\lambda = 1$ DR -/

section SublinearRate

private lemma norm_linComb3_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c : ℝ) (x y w : E) :
    ‖a • x + b • y + c • w‖ ^ 2 =
      a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2 + c ^ 2 * ‖w‖ ^ 2 +
        2 * a * b * ⟪x, y⟫_ℝ + 2 * a * c * ⟪x, w⟫_ℝ + 2 * b * c * ⟪y, w⟫_ℝ := by
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, norm_smul, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, mul_pow, sq_abs,
    sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
  ring

private lemma sum_Ico_sub_eq {f : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f k - f (k + 1)) = f a - f b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ih]; ring

private lemma pep_km_half_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z : ℕ → E) {N : ℕ} (hN : 2 ≤ N) :
    let θ : ℝ := ((N : ℝ) - 1) / (N : ℝ)
    let u : ℕ → ℝ := fun k ↦ ((N : ℝ) - 1)⁻¹ * θ ^ (N - 1 - k)
    let α : ℕ → ℝ := fun k ↦ (k : ℝ) * u k
    let d : ℕ → ℝ := fun k ↦ (θ / 2) * α k
    let c : ℕ → ℝ := fun k ↦
      if k = N then 1 / (2 * (N : ℝ))
      else (((N : ℝ) - 1 - (k : ℝ)) / (2 * (N : ℝ) ^ 2)) * ((N : ℝ) - 1) * u k
    let A : ℕ → ℝ := fun k ↦ ‖z k‖ ^ 2 - ‖(2 : ℝ) • z (k + 1) - z k‖ ^ 2
    let B : ℕ → ℝ := fun k ↦
      ‖z (k + 1) - z k‖ ^ 2 - ‖(2 : ℝ) • z (k + 2) - (3 : ℝ) • z (k + 1) + z k‖ ^ 2
    ((N : ℝ) - 1) ^ (N - 1) / (N : ℝ) ^ N * ‖z 1‖ ^ 2 - ‖z (N + 1) - z N‖ ^ 2 =
      c 1 * A 1 + ∑ k ∈ Finset.Ico 1 N,
        (c (k + 1) * A (k + 1) + d k * B k +
          α k * ‖z (k + 2) - (2 * θ) • z (k + 1) + θ • z k‖ ^ 2) := by
  intro θ u α d c A B
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  let P : ℕ → ℝ := fun k ↦
    if k = N then ‖z (N + 1) - z N‖ ^ 2
    else ((N : ℝ) - 1) / (N : ℝ) ^ 2 * ((N : ℝ) * ((k : ℝ) + 1) - 4 * (k : ℝ)) * u k *
        ‖z (k + 1)‖ ^ 2 -
      2 * θ * (2 * θ - 1) * α k * ⟪z (k + 1), z k⟫_ℝ + θ ^ 2 * α k * ‖z k‖ ^ 2
  have hA_exp : ∀ k : ℕ, A k = -4 * ‖z (k + 1)‖ ^ 2 + 4 * ⟪z (k + 1), z k⟫_ℝ := fun k ↦ by
    dsimp only [A]; rw [norm_sub_sq_real, norm_smul, Real.norm_ofNat, real_inner_smul_left]; ring
  have hB_exp : ∀ k : ℕ, B k =
      -4 * ‖z (k + 2)‖ ^ 2 + 12 * ⟪z (k + 2), z (k + 1)⟫_ℝ - 4 * ⟪z (k + 2), z k⟫_ℝ -
        8 * ‖z (k + 1)‖ ^ 2 + 4 * ⟪z (k + 1), z k⟫_ℝ := fun k ↦ by
    have h2 := norm_linComb3_sq 2 (-3) 1 (z (k + 2)) (z (k + 1)) (z k)
    rw [neg_smul, one_smul, ← sub_eq_add_neg] at h2
    dsimp only [B]; rw [norm_sub_sq_real]; linarith
  have hsq_exp : ∀ k : ℕ,
      ‖z (k + 2) - (2 * θ) • z (k + 1) + θ • z k‖ ^ 2 =
        ‖z (k + 2)‖ ^ 2 + 4 * θ ^ 2 * ‖z (k + 1)‖ ^ 2 + θ ^ 2 * ‖z k‖ ^ 2 -
          4 * θ * ⟪z (k + 2), z (k + 1)⟫_ℝ + 2 * θ * ⟪z (k + 2), z k⟫_ℝ -
          4 * θ ^ 2 * ⟪z (k + 1), z k⟫_ℝ := fun k ↦ by
    have h2 := norm_linComb3_sq 1 (-(2 * θ)) θ (z (k + 2)) (z (k + 1)) (z k)
    rw [one_smul, neg_smul, ← sub_eq_add_neg] at h2; linarith
  have hstep : ∀ k ∈ Finset.Ico 1 N,
      c (k + 1) * A (k + 1) + d k * B k +
          α k * ‖z (k + 2) - (2 * θ) • z (k + 1) + θ • z k‖ ^ 2 = P k - P (k + 1) := fun k hk ↦ by
    have hk_lt : k < N := (Finset.mem_Ico.mp hk).2
    have hPk : P k = ((N : ℝ) - 1) / (N : ℝ) ^ 2 * ((N : ℝ) * ((k : ℝ) + 1) - 4 * (k : ℝ)) *
        u k * ‖z (k + 1)‖ ^ 2 - 2 * θ * (2 * θ - 1) * α k * ⟪z (k + 1), z k⟫_ℝ +
        θ ^ 2 * α k * ‖z k‖ ^ 2 := by simp [P, hk_lt.ne]
    rcases eq_or_lt_of_le (Nat.add_one_le_iff.mpr hk_lt) with hk1_eq | hk1_lt
    · have hk_eq : k = N - 1 := by omega
      have huN1 : u k = ((N : ℝ) - 1)⁻¹ := by
        dsimp only [u]; rw [hk_eq, Nat.sub_self, pow_zero, mul_one]
      have hPN_exp : P (k + 1) = ‖z (k + 2)‖ ^ 2 - 2 * ⟪z (k + 2), z (k + 1)⟫_ℝ +
          ‖z (k + 1)‖ ^ 2 := by
        simp only [P, hk1_eq, ↓reduceIte, norm_sub_sq_real]
        rw [show k + 2 = (k + 1) + 1 from rfl, hk1_eq]
      have hcN : c (k + 1) = 1 / (2 * (N : ℝ)) := by simp [c, hk1_eq]
      rw [hA_exp (k + 1), hB_exp k, hsq_exp k, hcN, hPk, hPN_exp]
      dsimp only [d, α]; rw [huN1, show (k : ℝ) = (N : ℝ) - 1 by
        rw [hk_eq, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]]
      dsimp only [θ]; field_simp [hN_pos.ne', hN1_pos.ne']; ring
    · have hu_rel : u k = θ * u (k + 1) := by
        dsimp only [u]; rw [show N - 1 - k = (N - 1 - (k + 1)) + 1 by omega, pow_succ']; ring
      have hPk1 : P (k + 1) = ((N : ℝ) - 1) / (N : ℝ) ^ 2 *
          ((N : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) - 4 * ((k + 1 : ℕ) : ℝ)) * u (k + 1) *
          ‖z (k + 2)‖ ^ 2 - 2 * θ * (2 * θ - 1) * α (k + 1) * ⟪z (k + 2), z (k + 1)⟫_ℝ +
          θ ^ 2 * α (k + 1) * ‖z (k + 1)‖ ^ 2 := by simp [P, hk1_lt.ne]
      have hc_k1 : c (k + 1) = (((N : ℝ) - 1 - ((k + 1 : ℕ) : ℝ)) / (2 * (N : ℝ) ^ 2)) *
          ((N : ℝ) - 1) * u (k + 1) := by simp [c, hk1_lt.ne]
      rw [hA_exp (k + 1), hB_exp k, hsq_exp k, hc_k1, hPk, hPk1]
      dsimp only [d, α]; rw [hu_rel]; dsimp only [θ]; push_cast
      field_simp [hN_pos.ne', hN1_pos.ne']; ring
  have hsum_eq : ∑ k ∈ Finset.Ico 1 N, (c (k + 1) * A (k + 1) + d k * B k +
      α k * ‖z (k + 2) - (2 * θ) • z (k + 1) + θ • z k‖ ^ 2) = P 1 - P N := by
    rw [Finset.sum_congr rfl hstep, sum_Ico_sub_eq (by omega : 1 ≤ N)]
  have h1ne : (1 : ℕ) ≠ N := by omega
  have hP1c1 : P 1 + c 1 * A 1 = ((N : ℝ) - 1) ^ (N - 1) / (N : ℝ) ^ N * ‖z 1‖ ^ 2 := by
    have hP1 : P 1 = ((N : ℝ) - 1) / (N : ℝ) ^ 2 * ((N : ℝ) * ((1 : ℕ) + 1 : ℝ) -
        4 * (1 : ℕ)) * u 1 * ‖z 2‖ ^ 2 -
        2 * θ * (2 * θ - 1) * α 1 * ⟪z 2, z 1⟫_ℝ + θ ^ 2 * α 1 * ‖z 1‖ ^ 2 := by simp [P, h1ne]
    have hc1 : c 1 = (((N : ℝ) - 1 - (1 : ℕ)) / (2 * (N : ℝ) ^ 2)) * ((N : ℝ) - 1) * u 1 := by
      simp [c, h1ne]
    rw [hP1, hc1, hA_exp 1, show (1 + 1 : ℕ) = 2 by rfl]
    dsimp only [α, u]; rw [show N - 1 - 1 = N - 2 by omega]
    have hpow : θ ^ (N - 2) * θ ^ 2 = θ ^ N := by rw [← pow_add, show N - 2 + 2 = N by omega]
    have hcoef_z1 : θ ^ 2 * ((1 : ℕ) * (((N : ℝ) - 1)⁻¹ * θ ^ (N - 2))) =
        ((N : ℝ) - 1) ^ (N - 1) / (N : ℝ) ^ N := by
      have h1 : θ ^ 2 * ((1 : ℕ) * (((N : ℝ) - 1)⁻¹ * θ ^ (N - 2))) =
          ((N : ℝ) - 1)⁻¹ * θ ^ N := by push_cast; rw [← hpow]; ring
      rw [h1]; dsimp only [θ]; rw [div_pow]
      have hnum : ((N : ℝ) - 1) ^ N = ((N : ℝ) - 1) ^ (N - 1) * ((N : ℝ) - 1) := by
        conv_lhs => rhs; rw [show N = (N - 1) + 1 by omega]
        rw [pow_succ]
      rw [hnum]
      field_simp [hN_pos.ne', hN1_pos.ne']
    have hrest : ((N : ℝ) - 1) / (N : ℝ) ^ 2 * ((N : ℝ) * ((1 : ℕ) + 1 : ℝ) - 4 * (1 : ℕ)) *
          (((N : ℝ) - 1)⁻¹ * θ ^ (N - 2)) * ‖z 2‖ ^ 2 -
        2 * θ * (2 * θ - 1) * ((1 : ℕ) * (((N : ℝ) - 1)⁻¹ * θ ^ (N - 2))) * ⟪z 2, z 1⟫_ℝ +
        (((N : ℝ) - 1 - (1 : ℕ)) / (2 * (N : ℝ) ^ 2)) * ((N : ℝ) - 1) *
          (((N : ℝ) - 1)⁻¹ * θ ^ (N - 2)) * (-4 * ‖z 2‖ ^ 2 + 4 * ⟪z 2, z 1⟫_ℝ) = 0 := by
      dsimp only [θ]; push_cast; field_simp [hN_pos.ne', hN1_pos.ne']; ring
    push_cast at hcoef_z1 hrest ⊢
    have hcoef_z1' : θ ^ 2 * (1 * ((N : ℝ) - 1)⁻¹ * θ ^ (N - 2)) * ‖z 1‖ ^ 2 =
        ((N : ℝ) - 1) ^ (N - 1) / (N : ℝ) ^ N * ‖z 1‖ ^ 2 := by
      have hh : θ ^ 2 * (1 * ((N : ℝ) - 1)⁻¹ * θ ^ (N - 2)) =
          ((N : ℝ) - 1) ^ (N - 1) / (N : ℝ) ^ N := by simpa [mul_assoc] using hcoef_z1
      rw [hh]
    linarith [hcoef_z1']
  rw [hsum_eq, show P N = ‖z (N + 1) - z N‖ ^ 2 by simp [P]]; linarith

/-- **Exact $O(1/N)$ convergence rate for $(1/2)$-averaged Krasnosel'skii–Mann iteration**:
if $S : E \to E$ is $1$-Lipschitz on a real inner product space with $S(w^\star) = w^\star$ and
$w_{k+1} = \frac{1}{2} w_k + \frac{1}{2} S(w_k)$ ($k \ge 1$), then for all $N \ge 1$,
$\|\frac{1}{2} S(w_N) - \frac{1}{2} w_N\|^2 \le \frac{(N-1)^{N-1}}{N^N} \|w_1 - w^\star\|^2$. -/
theorem norm_half_sub_kmHalf_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : E → E} (hS : LipschitzWith 1 S) {wStar : E} (hwStar : S wStar = wStar)
    {w : ℕ → E} (hw : ∀ k, 1 ≤ k → w (k + 1) = (1 / 2 : ℝ) • w k + (1 / 2 : ℝ) • S (w k))
    {N : ℕ} (hN : 1 ≤ N) :
    ‖(1 / 2 : ℝ) • S (w N) - (1 / 2 : ℝ) • w N‖ ^ 2 ≤
      ((N - 1 : ℝ) ^ (N - 1) / (N : ℝ) ^ N) * ‖w 1 - wStar‖ ^ 2 := by
  rcases eq_or_lt_of_le hN with rfl | hN2
  · simp only [Nat.cast_one, sub_self, Nat.sub_self, pow_zero, pow_one, div_one, one_mul]
    have hsplit : (1 / 2 : ℝ) • S (w 1) - (1 / 2 : ℝ) • w 1 =
        (1 / 2 : ℝ) • ((S (w 1) - S wStar) - (w 1 - wStar)) := by
      rw [hwStar, smul_sub, smul_sub, smul_sub]; abel
    have hlip : ‖S (w 1) - S wStar‖ ≤ ‖w 1 - wStar‖ := by
      simpa [dist_eq_norm] using hS.dist_le_mul (w 1) wStar
    have htri : ‖(1 / 2 : ℝ) • S (w 1) - (1 / 2 : ℝ) • w 1‖ ≤ ‖w 1 - wStar‖ := by
      rw [hsplit, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (1 / 2 : ℝ) * ‖(S (w 1) - S wStar) - (w 1 - wStar)‖
          ≤ (1 / 2 : ℝ) * (‖S (w 1) - S wStar‖ + ‖w 1 - wStar‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
        _ ≤ (1 / 2 : ℝ) * (‖w 1 - wStar‖ + ‖w 1 - wStar‖) := by gcongr
        _ = ‖w 1 - wStar‖ := by ring
    exact pow_le_pow_left₀ (norm_nonneg _) htri 2
  · let z : ℕ → E := fun k ↦ w k - wStar
    have hSw : ∀ k, 1 ≤ k → S (w k) - wStar = (2 : ℝ) • z (k + 1) - z k := fun k hk ↦ by
      have hzk : z (k + 1) = (1 / 2 : ℝ) • z k + (1 / 2 : ℝ) • (S (w k) - wStar) := by
        dsimp only [z]; rw [hw k hk]; module
      have h2 := congrArg (fun v : E ↦ (2 : ℝ) • v) hzk
      rw [smul_add, smul_smul, smul_smul] at h2; norm_num at h2
      exact eq_sub_of_add_eq' h2.symm
    have hA_nn : ∀ k, 1 ≤ k → 0 ≤ ‖z k‖ ^ 2 - ‖(2 : ℝ) • z (k + 1) - z k‖ ^ 2 := fun k hk ↦ by
      rw [← hSw k hk, ← hwStar, sub_nonneg]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (by simpa [dist_eq_norm, z] using hS.dist_le_mul (w k) wStar) 2
    have hB_nn : ∀ k, 1 ≤ k →
        0 ≤ ‖z (k + 1) - z k‖ ^ 2 - ‖(2 : ℝ) • z (k + 2) - (3 : ℝ) • z (k + 1) + z k‖ ^ 2 :=
      fun k hk ↦ by
        have h2 : (2 : ℝ) • z (k + 2) - (3 : ℝ) • z (k + 1) + z k = S (w (k + 1)) - S (w k) := by
          rw [show (2 : ℝ) • z (k + 2) - (3 : ℝ) • z (k + 1) + z k =
              ((2 : ℝ) • z (k + 2) - z (k + 1)) - ((2 : ℝ) • z (k + 1) - z k) by module,
            ← hSw (k + 1) (by omega), ← hSw k hk]; abel
        rw [show z (k + 1) - z k = w (k + 1) - w k by dsimp only [z]; abel, h2, sub_nonneg]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (by simpa [dist_eq_norm] using hS.dist_le_mul (w (k + 1)) (w k)) 2
    have hN1_nn : 0 ≤ (N : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      linarith
    have hθ_nn : 0 ≤ ((N : ℝ) - 1) / (N : ℝ) := div_nonneg hN1_nn (Nat.cast_nonneg N)
    have hu_nn : ∀ k, 0 ≤ ((N : ℝ) - 1)⁻¹ * (((N : ℝ) - 1) / (N : ℝ)) ^ (N - 1 - k) :=
      fun _ ↦ mul_nonneg (inv_nonneg.mpr hN1_nn) (pow_nonneg hθ_nn _)
    have hc_nn : ∀ k ≤ N, 0 ≤ (if k = N then 1 / (2 * (N : ℝ))
        else (((N : ℝ) - 1 - (k : ℝ)) / (2 * (N : ℝ) ^ 2)) * ((N : ℝ) - 1) *
          (((N : ℝ) - 1)⁻¹ * (((N : ℝ) - 1) / (N : ℝ)) ^ (N - 1 - k))) := fun k hk ↦ by
      by_cases hkn : k = N
      · simp [hkn]
      · simp only [hkn, ↓reduceIte]
        have hk_le : (k : ℝ) ≤ (N : ℝ) - 1 := by
          exact_mod_cast Nat.le_pred_of_lt (lt_of_le_of_ne hk hkn)
        exact mul_nonneg (mul_nonneg (div_nonneg (by linarith) (by positivity)) hN1_nn) (hu_nn k)
    have hnonneg : 0 ≤ ((N : ℝ) - 1) ^ (N - 1) / (N : ℝ) ^ N * ‖z 1‖ ^ 2 -
        ‖z (N + 1) - z N‖ ^ 2 := by
      rw [pep_km_half_identity z hN2]
      refine add_nonneg (mul_nonneg (hc_nn 1 (by omega)) (hA_nn 1 le_rfl))
        (Finset.sum_nonneg fun k hk ↦ ?_)
      have hkm := Finset.mem_Ico.mp hk
      exact add_nonneg (add_nonneg (mul_nonneg (hc_nn (k + 1) hkm.2) (hA_nn (k + 1) (by omega)))
        (mul_nonneg (mul_nonneg (div_nonneg hθ_nn zero_le_two)
          (mul_nonneg (Nat.cast_nonneg k) (hu_nn k))) (hB_nn k hkm.1)))
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (hu_nn k)) (sq_nonneg _))
    have hres_eq : z (N + 1) - z N = (1 / 2 : ℝ) • S (w N) - (1 / 2 : ℝ) • w N := by
      dsimp only [z]; rw [sub_sub_sub_cancel_right, hw N hN]; module
    rw [hres_eq] at hnonneg; dsimp only [z] at hnonneg; linarith

/-- **Exact $O(1/N)$ convergence rate for Douglas–Rachford splitting at $\lambda = 1$**:
$\|T_{\mathrm{DR}}(w_N) - w_N\|^2 \le \frac{(N-1)^{N-1}}{N^N} \|w_1 - w^\star\|^2$. -/
theorem norm_drOperator_one_sub_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {A B : H → Set H} (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    {γ : ℝ} (hγ : 0 < γ) {wStar : H}
    (hwStar : wStar ∈ Function.fixedPoints (drOperator A B γ 1))
    {w : ℕ → H} (hw : ∀ k, 1 ≤ k → w (k + 1) = drOperator A B γ 1 (w k))
    {N : ℕ} (hN : 1 ≤ N) :
    ‖drOperator A B γ 1 (w N) - w N‖ ^ 2 ≤
      ((N - 1 : ℝ) ^ (N - 1) / (N : ℝ) ^ N) * ‖w 1 - wStar‖ ^ 2 := by
  have hrate := norm_half_sub_kmHalf_sq_le (lipschitzWith_one_peacemanRachfordOp hA hB hγ)
    ((mem_fixedPoints_drOperator_iff A B γ one_ne_zero).mp hwStar) (w := w)
    (fun k hk ↦ by rw [hw k hk, drOperator_apply]; norm_num) hN
  have hres : drOperator A B γ 1 (w N) - w N =
      (1 / 2 : ℝ) • peacemanRachfordOp A B γ (w N) - (1 / 2 : ℝ) • w N := by
    rw [drOperator_apply]; module
  rwa [hres]
end SublinearRate

/-! ### Error Bounds, Linear Convergence Equivalence, and Restricted Strong Monotonicity -/

section ErrorBoundAndLinearRate

/-- Fixed-point error bound with modulus $\mu \ge 0$ on $W \subseteq E$:
$\mathrm{dist}(w, \mathrm{Fix}(T)) \le \mu \|w - T(w)\|$ for all $w \in W$. -/
@[expose] def HasErrorBoundOn {E : Type*} [SeminormedAddCommGroup E] (T : E → E) (W : Set E)
    (μ : ℝ) : Prop :=
  0 ≤ μ ∧ ∀ w ∈ W, Metric.infDist w (Function.fixedPoints T) ≤ μ * ‖w - T w‖

theorem hasErrorBoundOn_def {E : Type*} [SeminormedAddCommGroup E] (T : E → E) (W : Set E)
    (μ : ℝ) :
    HasErrorBoundOn T W μ =
      (0 ≤ μ ∧ ∀ w ∈ W, Metric.infDist w (Function.fixedPoints T) ≤ μ * ‖w - T w‖) := rfl

@[simp, grind =] theorem hasErrorBoundOn_iff {E : Type*} [SeminormedAddCommGroup E]
    {T : E → E} {W : Set E} {μ : ℝ} :
    HasErrorBoundOn T W μ ↔
      0 ≤ μ ∧ ∀ w ∈ W, Metric.infDist w (Function.fixedPoints T) ≤ μ * ‖w - T w‖ := Iff.rfl

/-- Existence of a fixed-point error bound modulus $\mu \ge 0$ on $W \subseteq E$. -/
@[expose] def SatisfiesErrorBoundOn {E : Type*} [SeminormedAddCommGroup E] (T : E → E)
    (W : Set E) : Prop :=
  ∃ μ : ℝ, HasErrorBoundOn T W μ

theorem satisfiesErrorBoundOn_def {E : Type*} [SeminormedAddCommGroup E] (T : E → E) (W : Set E) :
    SatisfiesErrorBoundOn T W = (∃ μ : ℝ, HasErrorBoundOn T W μ) := rfl

@[simp, grind =] theorem satisfiesErrorBoundOn_iff {E : Type*} [SeminormedAddCommGroup E]
    {T : E → E} {W : Set E} :
    SatisfiesErrorBoundOn T W ↔ ∃ μ : ℝ, HasErrorBoundOn T W μ := Iff.rfl

private lemma drOperator_one_step_infDist_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A B : H → Set H} (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) {γ lam : ℝ} (hγ : 0 < γ) (hlam : lam ∈ Set.Ioo (0 : ℝ) 2)
    (hfix : (Function.fixedPoints (drOperator A B γ lam)).Nonempty) (w : H) :
    Metric.infDist (drOperator A B γ lam w) (Function.fixedPoints (drOperator A B γ lam)) ^ 2 +
        (2 / lam - 1) * ‖w - drOperator A B γ lam w‖ ^ 2 ≤
      Metric.infDist w (Function.fixedPoints (drOperator A B γ lam)) ^ 2 := by
  let T := drOperator A B γ lam
  have hunp : w ∈ Metric.unpSet (Function.fixedPoints T) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hfix
      (isClosed_fixedPoints_drOperator hA hB hγ ⟨hlam.1.le, hlam.2.le⟩)
      (convex_fixedPoints_drOperator hA hB hγ ⟨hlam.1.le, hlam.2.le⟩)]; trivial
  let p : H := Metric.nearestPointProj (Function.fixedPoints T) w
  have hp_mem : p ∈ Function.fixedPoints T := Metric.nearestPointProj_mem_of_mem_unpSet hunp
  have hw_dist : ‖w - p‖ = Metric.infDist w (Function.fixedPoints T) := by
    rw [← dist_eq_norm]; exact Metric.dist_nearestPointProj_of_mem_unpSet hunp
  have hTw_sq : Metric.infDist (T w) (Function.fixedPoints T) ^ 2 ≤ ‖T w - p‖ ^ 2 :=
    pow_le_pow_left₀ Metric.infDist_nonneg
      (by rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hp_mem) 2
  have havg_ineq := (isAveraged_drOperator hA hB hγ hlam).norm_sub_sq_add_div_le w p
  change ‖T w - T p‖ ^ 2 + (1 - lam / 2) / (lam / 2) * ‖w - T w - (p - T p)‖ ^ 2 ≤ ‖w - p‖ ^ 2
    at havg_ineq
  rw [Function.mem_fixedPoints_iff.mp hp_mem, sub_self, sub_zero,
    show (1 - lam / 2) / (lam / 2) = 2 / lam - 1 by field_simp [hlam.1.ne'], hw_dist]
    at havg_ineq
  linarith

/-- If $w_1 \notin \mathrm{Fix}(T_{\mathrm{DR}})$ and $T_{\mathrm{DR}}$ satisfies an error bound
with modulus $\mu$ on the initial distance sublevel set around $w_1$, then $\mu > 0$ and
$2 / \lambda - 1 \le \mu^2$. -/
theorem pos_and_sq_ge_of_hasErrorBoundOn_notMem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A B : H → Set H} (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) {γ lam μ : ℝ} (hγ : 0 < γ) (hlam : lam ∈ Set.Ioo (0 : ℝ) 2)
    (hfix : (Function.fixedPoints (drOperator A B γ lam)).Nonempty) {w₁ : H}
    (hw₁ : w₁ ∉ Function.fixedPoints (drOperator A B γ lam))
    (heb : HasErrorBoundOn (drOperator A B γ lam)
      {w | Metric.infDist w (Function.fixedPoints (drOperator A B γ lam)) ≤
        Metric.infDist w₁ (Function.fixedPoints (drOperator A B γ lam))} μ) :
    0 < μ ∧ 2 / lam - 1 ≤ μ ^ 2 := by
  let T := drOperator A B γ lam
  change w₁ ∉ Function.fixedPoints T at hw₁
  have hcl := isClosed_fixedPoints_drOperator hA hB hγ ⟨hlam.1.le, hlam.2.le⟩
  have hdist_pos : 0 < Metric.infDist w₁ (Function.fixedPoints T) :=
    lt_of_le_of_ne Metric.infDist_nonneg
      (Ne.symm fun h0 ↦ hw₁ ((hcl.mem_iff_infDist_zero hfix).mpr h0))
  have hres_pos : 0 < ‖w₁ - T w₁‖ := norm_sub_pos_iff.mpr fun h0 ↦ hw₁ h0.symm
  have heb1 : Metric.infDist w₁ (Function.fixedPoints T) ≤ μ * ‖w₁ - T w₁‖ :=
    heb.2 w₁ (by change _ ≤ _; exact le_rfl)
  have hμ_pos : 0 < μ := by
    by_contra hle; push Not at hle
    rw [le_antisymm hle heb.1, zero_mul] at heb1; linarith
  have hstep := drOperator_one_step_infDist_sq hA hB hγ hlam hfix w₁
  have hdist_sq_le := pow_le_pow_left₀ Metric.infDist_nonneg heb1 2
  rw [mul_pow] at hdist_sq_le
  have hmul : (2 / lam - 1) * ‖w₁ - T w₁‖ ^ 2 ≤ μ ^ 2 * ‖w₁ - T w₁‖ ^ 2 := by
    linarith [sq_nonneg (Metric.infDist (T w₁) (Function.fixedPoints T))]
  exact ⟨hμ_pos, le_of_mul_le_mul_right hmul (sq_pos_of_pos hres_pos)⟩

/-- **Linear convergence of Douglas–Rachford splitting under an error bound**:
for $\gamma > 0$, $\lambda \in (0, 2)$, and modulus $\mu$ with $2/\lambda - 1 \le \mu^2$ on the
initial sublevel set, $\mathrm{dist}(w_{k+1}, \mathrm{Fix}(T_{\mathrm{DR}})) \le
\sqrt{1 - \mu^{-2}(2/\lambda - 1)}\,\mathrm{dist}(w_k, \mathrm{Fix}(T_{\mathrm{DR}}))$ ($k \ge 1$).
-/
theorem infDist_fixedPoints_drSeq_succ_le_of_hasErrorBoundOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A B : H → Set H} (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) {γ lam μ : ℝ} (hγ : 0 < γ) (hlam : lam ∈ Set.Ioo (0 : ℝ) 2)
    (hfix : (Function.fixedPoints (drOperator A B γ lam)).Nonempty) {w : ℕ → H}
    (hw : ∀ k, 1 ≤ k → w (k + 1) = drOperator A B γ lam (w k))
    (heb : HasErrorBoundOn (drOperator A B γ lam)
      {z | Metric.infDist z (Function.fixedPoints (drOperator A B γ lam)) ≤
        Metric.infDist (w 1) (Function.fixedPoints (drOperator A B γ lam))} μ)
    (hμ_sq : 2 / lam - 1 ≤ μ ^ 2) {k : ℕ} (hk : 1 ≤ k) :
    Metric.infDist (w (k + 1)) (Function.fixedPoints (drOperator A B γ lam)) ≤
      Real.sqrt (1 - (1 / μ ^ 2) * (2 / lam - 1)) *
        Metric.infDist (w k) (Function.fixedPoints (drOperator A B γ lam)) := by
  let T := drOperator A B γ lam
  have h2lam : 0 < 2 / lam - 1 := by rw [sub_pos, one_lt_div hlam.1]; exact hlam.2
  have hμ_pos : 0 < μ := by
    have hμ2 : 0 < μ ^ 2 := lt_of_lt_of_le h2lam hμ_sq
    by_contra hle; push Not at hle
    rw [le_antisymm hle heb.1] at hμ2; norm_num at hμ2
  have hsublevel : ∀ m, 1 ≤ m →
      Metric.infDist (w m) (Function.fixedPoints T) ≤
        Metric.infDist (w 1) (Function.fixedPoints T) := fun m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ r hr ih =>
      rw [hw r hr]
      exact (infDist_drOperator_le hA hB hγ ⟨hlam.1.le, hlam.2.le⟩ hfix (w r)).trans ih
  have hres_sq : (1 / μ ^ 2) * Metric.infDist (w k) (Function.fixedPoints T) ^ 2 ≤
      ‖w k - T (w k)‖ ^ 2 := by
    have hpow := pow_le_pow_left₀ Metric.infDist_nonneg (heb.2 (w k) (hsublevel k hk)) 2
    rw [mul_pow] at hpow; rw [one_div, inv_mul_le_iff₀ (sq_pos_of_pos hμ_pos)]; linarith
  have hstep := drOperator_one_step_infDist_sq hA hB hγ hlam hfix (w k)
  have hdescent : Metric.infDist (w (k + 1)) (Function.fixedPoints T) ^ 2 ≤
      (1 - (1 / μ ^ 2) * (2 / lam - 1)) * Metric.infDist (w k) (Function.fixedPoints T) ^ 2 := by
    rw [hw k hk]; have hmul := mul_le_mul_of_nonneg_left hres_sq h2lam.le; linarith
  have hr_nn : 0 ≤ 1 - (1 / μ ^ 2) * (2 / lam - 1) := by
    have hle1 : (1 / μ ^ 2) * (2 / lam - 1) ≤ 1 := by
      rw [one_div, inv_mul_le_iff₀ (sq_pos_of_pos hμ_pos)]; linarith
    linarith
  have hsqrt := Real.sqrt_le_sqrt hdescent
  rwa [Real.sqrt_sq Metric.infDist_nonneg, Real.sqrt_mul hr_nn,
    Real.sqrt_sq Metric.infDist_nonneg] at hsqrt

/-- Linear convergence of Douglas–Rachford splitting from $w_1 \notin \mathrm{Fix}(T_{\mathrm{DR}})$
without assuming $2/\lambda - 1 \le \mu^2$ separately. -/
theorem infDist_fixedPoints_drSeq_succ_le_of_hasErrorBoundOn_notMem {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {γ lam μ : ℝ} (hγ : 0 < γ)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 2)
    (hfix : (Function.fixedPoints (drOperator A B γ lam)).Nonempty) {w : ℕ → H}
    (hw : ∀ k, 1 ≤ k → w (k + 1) = drOperator A B γ lam (w k))
    (hw₁ : w 1 ∉ Function.fixedPoints (drOperator A B γ lam))
    (heb : HasErrorBoundOn (drOperator A B γ lam)
      {z | Metric.infDist z (Function.fixedPoints (drOperator A B γ lam)) ≤
        Metric.infDist (w 1) (Function.fixedPoints (drOperator A B γ lam))} μ)
    {k : ℕ} (hk : 1 ≤ k) :
    Metric.infDist (w (k + 1)) (Function.fixedPoints (drOperator A B γ lam)) ≤
      Real.sqrt (1 - (1 / μ ^ 2) * (2 / lam - 1)) *
        Metric.infDist (w k) (Function.fixedPoints (drOperator A B γ lam)) :=
  infDist_fixedPoints_drSeq_succ_le_of_hasErrorBoundOn hA hB hγ hlam hfix hw heb
    (pos_and_sq_ge_of_hasErrorBoundOn_notMem hA hB hγ hlam hfix hw₁ heb).2 hk

/-- **Converse linear-rate to error-bound theorem**: if $T : E \to E$ has nonempty closed
fixed-point set and contracts `Metric.infDist · (Fix T)` on $W$ by $r \in (0, 1)$, then
`HasErrorBoundOn T W (1 / (1 - r))`. -/
theorem hasErrorBoundOn_of_infDist_drOperator_le {E : Type*} [SeminormedAddCommGroup E]
    {T : E → E} {W : Set E} {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hfix : (Function.fixedPoints T).Nonempty) (hclosed : IsClosed (Function.fixedPoints T))
    (hcontract : ∀ w ∈ W,
      Metric.infDist (T w) (Function.fixedPoints T) ≤
        r * Metric.infDist w (Function.fixedPoints T)) :
    HasErrorBoundOn T W (1 / (1 - r)) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  refine ⟨div_nonneg zero_le_one h1r.le, fun w hw ↦ ?_⟩
  by_cases hw_mem : w ∈ Function.fixedPoints T
  · rw [Metric.infDist_zero_of_mem hw_mem]
    exact mul_nonneg (div_nonneg zero_le_one h1r.le) (norm_nonneg _)
  · have hpos : 0 < Metric.infDist w (Function.fixedPoints T) :=
      lt_of_le_of_ne Metric.infDist_nonneg
        (Ne.symm fun h0 ↦ hw_mem ((hclosed.mem_iff_infDist_zero hfix).mpr h0))
    have htri : Metric.infDist w (Function.fixedPoints T) ≤
        Metric.infDist (T w) (Function.fixedPoints T) + ‖w - T w‖ := by
      rw [← dist_eq_norm]
      exact Metric.infDist_le_infDist_add_dist (x := w) (y := T w) (s := Function.fixedPoints T)
    have hle : (1 - r) * Metric.infDist w (Function.fixedPoints T) ≤ ‖w - T w‖ := by
      linarith [hcontract w hw, hpos]
    rw [one_div_mul_eq_div, le_div_iff₀' h1r]; exact hle

/-- Restricted $\mu_f$-strong monotonicity ($\mu_f > 0$) of $(A, B)$: for all $(x, u) \in
\mathrm{gra}(A)$ and $(x, v) \in \mathrm{gra}(B)$,
$\mu_f \|x - \pi_{\mathrm{zer}(A + B)}(x)\|^2 \le
\langle u + v, x - \pi_{\mathrm{zer}(A + B)}(x) \rangle$. -/
@[expose] def IsRestrictedStronglyMonotone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (A B : H → Set H) (μ_f : ℝ) : Prop :=
  0 < μ_f ∧ ∀ ⦃x u v : H⦄, u ∈ A x → v ∈ B x →
    μ_f * ‖x - Metric.nearestPointProj (zeroSet (opAdd A B)) x‖ ^ 2 ≤
      ⟪u + v, x - Metric.nearestPointProj (zeroSet (opAdd A B)) x⟫_ℝ

theorem isRestrictedStronglyMonotone_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (A B : H → Set H) (μ_f : ℝ) :
    IsRestrictedStronglyMonotone A B μ_f =
      (0 < μ_f ∧ ∀ ⦃x u v : H⦄, u ∈ A x → v ∈ B x →
        μ_f * ‖x - Metric.nearestPointProj (zeroSet (opAdd A B)) x‖ ^ 2 ≤
          ⟪u + v, x - Metric.nearestPointProj (zeroSet (opAdd A B)) x⟫_ℝ) := rfl

@[simp, grind =] theorem isRestrictedStronglyMonotone_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A B : H → Set H} {μ_f : ℝ} :
    IsRestrictedStronglyMonotone A B μ_f ↔
      0 < μ_f ∧ ∀ ⦃x u v : H⦄, u ∈ A x → v ∈ B x →
        μ_f * ‖x - Metric.nearestPointProj (zeroSet (opAdd A B)) x‖ ^ 2 ≤
          ⟪u + v, x - Metric.nearestPointProj (zeroSet (opAdd A B)) x⟫_ℝ := Iff.rfl

private lemma norm_linComb4_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b c d : ℝ) (x y z w : H) :
    ‖a • x + b • y + c • z + d • w‖ ^ 2 =
      a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2 + c ^ 2 * ‖z‖ ^ 2 + d ^ 2 * ‖w‖ ^ 2 +
        2 * a * b * ⟪x, y⟫_ℝ + 2 * a * c * ⟪x, z⟫_ℝ + 2 * a * d * ⟪x, w⟫_ℝ +
        2 * b * c * ⟪y, z⟫_ℝ + 2 * b * d * ⟪y, w⟫_ℝ + 2 * c * d * ⟪z, w⟫_ℝ := by
  rw [norm_add_sq_real, norm_linComb3_sq, inner_add_left, inner_add_left, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  simp only [real_inner_smul_left, real_inner_smul_right]; ring

private lemma cholesky3_identity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b c d e f : ℝ) (x₁ x₂ x₃ : H) :
    a * (a * b - d ^ 2) *
        (a * ‖x₁‖ ^ 2 + b * ‖x₂‖ ^ 2 + c * ‖x₃‖ ^ 2 +
          2 * d * ⟪x₁, x₂⟫_ℝ + 2 * e * ⟪x₁, x₃⟫_ℝ + 2 * f * ⟪x₂, x₃⟫_ℝ) =
      (a * b - d ^ 2) * ‖a • x₁ + d • x₂ + e • x₃‖ ^ 2 +
        ‖(a * b - d ^ 2) • x₂ + (a * f - d * e) • x₃‖ ^ 2 +
        ((a * b - d ^ 2) * (a * c - e ^ 2) - (a * f - d * e) ^ 2) * ‖x₃‖ ^ 2 := by
  rw [norm_linComb3_sq, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  simp only [real_inner_smul_left, real_inner_smul_right]; ring

private lemma sos_dr_error_bound_ineq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {g m : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1) (hm0 : 0 < m) (hm1 : m ≤ 1) {e₁ e₂ e₃ y : H}
    (hI1 : 0 ≤ g * ⟪e₁, e₁ + e₃⟫_ℝ - ‖e₁‖ ^ 2) (hI2 : 0 ≤ ⟪e₂, y⟫_ℝ - ‖e₂‖ ^ 2)
    (hI3 : 0 ≤ ⟪e₃, y⟫_ℝ - m * ‖y‖ ^ 2) :
    ‖y + g • ((2 : ℝ) • e₁ + e₂ + e₃)‖ ≤ ((g + g * m + 1) / m) * ‖e₁ + e₃‖ := by
  set C : ℝ := (g + g * m + 1) / m
  set s : ℝ := (1 + g) / m
  have hC_eq : C = g + s := by dsimp only [C, s]; field_simp [hm0.ne']; ring
  have hs_ge : 1 + g ≤ s := by dsimp only [s]; exact le_div_self (by positivity) hm0 hm1
  have h2g_le_s : 2 * g ≤ s := by linarith
  have hC2g : 2 * g < C := by linarith
  have hC_pos : 0 < C := by positivity
  let c₁ : ℝ := 2 * C * (C - 2 * g) / g
  let c₂ : ℝ := 2 * g * m * C
  let c₃ : ℝ := 2 * m * C * (C - g)
  have hCg : 0 ≤ C - g := by linarith
  have hc₁ : 0 ≤ c₁ := by dsimp only [c₁]; positivity
  have hc₂ : 0 ≤ c₂ := by dsimp only [c₂]; positivity
  have hc₃ : 0 ≤ c₃ := by dsimp only [c₃]; positivity
  let a : ℝ := g * (2 + g + 2 * g * m); let b : ℝ := C ^ 2 - g ^ 2
  let c : ℝ := C ^ 2 - 4 * g ^ 2 + c₁ * (1 - g)
  let d : ℝ := -g ^ 2; let e : ℝ := -2 * g ^ 2; let f : ℝ := 2 * g * (C - g)
  let x₁ : H := e₂ - y; let x₂ : H := e₃ - m • y; let x₃ : H := e₁
  have h4to3 : C ^ 2 * ‖e₁ + e₃‖ ^ 2 - ‖y + g • ((2 : ℝ) • e₁ + e₂ + e₃)‖ ^ 2 -
      c₁ * (g * ⟪e₁, e₁ + e₃⟫_ℝ - ‖e₁‖ ^ 2) - c₂ * (⟪e₂, y⟫_ℝ - ‖e₂‖ ^ 2) -
      c₃ * (⟪e₃, y⟫_ℝ - m * ‖y‖ ^ 2) =
      a * ‖x₁‖ ^ 2 + b * ‖x₂‖ ^ 2 + c * ‖x₃‖ ^ 2 +
        2 * d * ⟪x₁, x₂⟫_ℝ + 2 * e * ⟪x₁, x₃⟫_ℝ + 2 * f * ⟪x₂, x₃⟫_ℝ := by
    have hLHS : y + g • ((2 : ℝ) • e₁ + e₂ + e₃) =
        (2 * g) • e₁ + g • e₂ + g • e₃ + (1 : ℝ) • y := by module
    have hx₁_sq : ‖x₁‖ ^ 2 = ‖e₂‖ ^ 2 - 2 * ⟪e₂, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real e₂ y
    have hx₂_sq : ‖x₂‖ ^ 2 = ‖e₃‖ ^ 2 - 2 * m * ⟪e₃, y⟫_ℝ + m ^ 2 * ‖y‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hm0.le, mul_pow]; ring
    have hx₁₂ : ⟪x₁, x₂⟫_ℝ = ⟪e₂, e₃⟫_ℝ - m * ⟪e₂, y⟫_ℝ - ⟪e₃, y⟫_ℝ + m * ‖y‖ ^ 2 := by
      dsimp only [x₁, x₂]; rw [inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_comm y e₃]; ring
    have hx₁₃ : ⟪x₁, x₃⟫_ℝ = ⟪e₁, e₂⟫_ℝ - ⟪e₁, y⟫_ℝ := by
      dsimp only [x₁, x₃]; rw [inner_sub_left, real_inner_comm e₂ e₁, real_inner_comm y e₁]
    have hx₂₃ : ⟪x₂, x₃⟫_ℝ = ⟪e₁, e₃⟫_ℝ - m * ⟪e₁, y⟫_ℝ := by
      dsimp only [x₂, x₃]; rw [inner_sub_left, real_inner_smul_left, real_inner_comm e₃ e₁,
        real_inner_comm y e₁]
    rw [hLHS, norm_linComb4_sq, norm_add_sq_real, inner_add_right, real_inner_self_eq_norm_sq]
    dsimp only [x₃]; rw [hx₁_sq, hx₂_sq, hx₁₂, hx₁₃, hx₂₃]
    dsimp only [a, b, c, d, e, f, c₁, c₂, c₃, C]; field_simp [hg0.ne', hm0.ne']; ring
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have hab_d2_pos : 0 < a * b - d ^ 2 := by
    have hgm : g * m * s = g * (1 + g) := by dsimp only [s]; field_simp [hm0.ne']
    have hval : a * b - d ^ 2 =
        g * ((2 + g) * s ^ 2 + 2 * g * (3 + 2 * g) * s + 4 * g ^ 2 + 3 * g ^ 3) := by
      dsimp only [a, b, d]; rw [hC_eq]
      calc g * (2 + g + 2 * g * m) * ((g + s) ^ 2 - g ^ 2) - (-g ^ 2) ^ 2
          = g * (2 + g) * (s ^ 2 + 2 * g * s) + 2 * (g * m * s) * (g * (s + 2 * g)) - g ^ 4 := by
            ring
        _ = g * (2 + g) * (s ^ 2 + 2 * g * s) + 2 * (g * (1 + g)) * (g * (s + 2 * g)) - g ^ 4 := by
            rw [hgm]
        _ = _ := by ring
    rw [hval]; positivity
  have hdet_nonneg : 0 ≤ (a * b - d ^ 2) * (a * c - e ^ 2) - (a * f - d * e) ^ 2 := by
    have hdet_eq : a * b * c + 2 * d * e * f - a * f ^ 2 - b * e ^ 2 - c * d ^ 2 =
        (4 - g ^ 2) * s ^ 4 + (12 * g + 6 * g ^ 2 - 2 * g ^ 3) * s ^ 3 +
          (4 * g ^ 2 + 2 * g ^ 3 - 4 * g ^ 4) * s ^ 2 -
          (12 * g ^ 3 + 14 * g ^ 4 + 6 * g ^ 5) * s -
          (8 * g ^ 4 + 10 * g ^ 5 + 3 * g ^ 6) := by
      have hgm : m = (1 + g) / s := by dsimp only [s]; field_simp [hm0.ne']
      dsimp only [a, b, c, d, e, f, c₁]; rw [hC_eq, hgm]
      have hs_ne : s ≠ 0 := by positivity
      field_simp [hg0.ne', hs_ne]; ring
    have hs_pos : 0 < s := by positivity
    have hgs2 : 4 * g ^ 2 ≤ s ^ 2 := by
      have := mul_le_mul h2g_le_s h2g_le_s (by positivity) hs_pos.le; linarith
    have hgs4 : 16 * g ^ 4 ≤ s ^ 4 := by
      have := mul_le_mul hgs2 hgs2 (by positivity) (sq_nonneg s); linarith
    have hgs_mul : ∀ r : ℝ, 0 ≤ r → r * (4 * g ^ 2) ≤ r * s ^ 2 :=
      fun r hr ↦ mul_le_mul_of_nonneg_left hgs2 hr
    have h1 : 12 * g ^ 3 * s ≤ 3 * g * s ^ 3 := by
      have hm := hgs_mul (3 * g * s) (by positivity); linarith
    have h2 : 14 * g ^ 4 * s ≤ (7 / 2 : ℝ) * g ^ 2 * s ^ 3 := by
      have hm := hgs_mul (7 / 2 * g ^ 2 * s) (by positivity); linarith
    have h3 : 6 * g ^ 5 * s ≤ (3 / 2 : ℝ) * g ^ 3 * s ^ 3 := by
      have hm := hgs_mul (3 / 2 * g ^ 3 * s) (by positivity); linarith
    have hgn : ∀ n : ℕ, g ^ (n + 1) ≤ g ^ n := fun n ↦ by
      simpa [pow_succ] using mul_le_mul_of_nonneg_left hg1 (pow_nonneg hg0.le n)
    have hg2 : g ^ 2 ≤ g := by simpa using hgn 1
    have hg21 : g ^ 2 ≤ 1 := hg2.trans hg1
    have hg3 : g ^ 3 ≤ g := (by simpa using hgn 2 : g ^ 3 ≤ g ^ 2).trans hg2
    have hg4 : g ^ 4 ≤ g ^ 2 :=
      (by simpa using hgn 3 : g ^ 4 ≤ g ^ 3).trans (by simpa using hgn 2 : g ^ 3 ≤ g ^ 2)
    have hg54 : g ^ 5 ≤ g ^ 4 := by simpa using hgn 4
    have hg64 : g ^ 6 ≤ g ^ 4 := (by simpa using hgn 5 : g ^ 6 ≤ g ^ 5).trans hg54
    have h4 : 8 * g ^ 4 + 10 * g ^ 5 + 3 * g ^ 6 ≤ (21 / 16 : ℝ) * s ^ 4 := by
      have hm := mul_le_mul_of_nonneg_left hgs4 (show (0 : ℝ) ≤ 21 / 16 by norm_num)
      linarith
    have hs4_rem : (21 / 16 : ℝ) * s ^ 4 ≤ (4 - g ^ 2) * s ^ 4 :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hs_pos.le 4)
    have hs3_rem : (3 * g + (7 / 2 : ℝ) * g ^ 2 + (3 / 2 : ℝ) * g ^ 3) * s ^ 3 ≤
        (12 * g + 6 * g ^ 2 - 2 * g ^ 3) * s ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith [sq_nonneg g]) (pow_nonneg hs_pos.le 3)
    have hs2_rem : 0 ≤ (4 * g ^ 2 + 2 * g ^ 3 - 4 * g ^ 4) * s ^ 2 :=
      mul_nonneg (by linarith [pow_pos hg0 3]) (sq_nonneg s)
    rw [show (a * b - d ^ 2) * (a * c - e ^ 2) - (a * f - d * e) ^ 2 =
        a * (a * b * c + 2 * d * e * f - a * f ^ 2 - b * e ^ 2 - c * d ^ 2) by ring]
    exact mul_nonneg ha_pos.le (by rw [hdet_eq]; linarith)
  have hquad_nn : 0 ≤ a * ‖x₁‖ ^ 2 + b * ‖x₂‖ ^ 2 + c * ‖x₃‖ ^ 2 +
      2 * d * ⟪x₁, x₂⟫_ℝ + 2 * e * ⟪x₁, x₃⟫_ℝ + 2 * f * ⟪x₂, x₃⟫_ℝ := by
    have hrhs_nn : 0 ≤ (a * b - d ^ 2) * ‖a • x₁ + d • x₂ + e • x₃‖ ^ 2 +
        ‖(a * b - d ^ 2) • x₂ + (a * f - d * e) • x₃‖ ^ 2 +
        ((a * b - d ^ 2) * (a * c - e ^ 2) - (a * f - d * e) ^ 2) * ‖x₃‖ ^ 2 :=
      add_nonneg (add_nonneg (mul_nonneg hab_d2_pos.le (sq_nonneg _)) (sq_nonneg _))
        (mul_nonneg hdet_nonneg (sq_nonneg _))
    rw [← cholesky3_identity a b c d e f x₁ x₂ x₃] at hrhs_nn
    exact nonneg_of_mul_nonneg_right hrhs_nn (mul_pos ha_pos hab_d2_pos)
  rw [← h4to3] at hquad_nn
  have hdiff_sq : ‖y + g • ((2 : ℝ) • e₁ + e₂ + e₃)‖ ^ 2 ≤ C ^ 2 * ‖e₁ + e₃‖ ^ 2 := by
    nlinarith [mul_nonneg hc₁ hI1, mul_nonneg hc₂ hI2, mul_nonneg hc₃ hI3]
  have hsqrt := Real.sqrt_le_sqrt hdiff_sq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hC_pos.le, Real.sqrt_sq (norm_nonneg _)] at hsqrt

/-- **Explicit error bound under restricted strong monotonicity**: if $A, B$ are maximally
monotone on a real Hilbert space, $B$ is set-valued $\beta$-cocoercive ($\beta > 0$),
$\mathrm{Fix}(T_{\mathrm{DR}}) \neq \emptyset$, $(A, B)$ is restricted $\mu_f$-strongly monotone,
$\lambda \in (0, 2)$, and $0 < \gamma \le \beta$, then `HasErrorBoundOn` holds globally on
`Set.univ` with modulus
$\frac{\gamma + \gamma \min(\mu_f \beta, 1) + \beta}{\lambda \gamma \min(\mu_f \beta, 1)}$. -/
theorem hasErrorBoundOn_of_isRestrictedStronglyMonotone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A B : H → Set H} (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) {β : ℝ} (hcoc : IsSetCocoercive β B) (hβ : 0 < β)
    {γ lam μ_f : ℝ} (hfix : (Function.fixedPoints (drOperator A B γ lam)).Nonempty)
    (hrsm : IsRestrictedStronglyMonotone A B μ_f) (hlam : lam ∈ Set.Ioo (0 : ℝ) 2)
    (hγ : 0 < γ) (hγβ : γ ≤ β) :
    HasErrorBoundOn (drOperator A B γ lam) Set.univ
      ((γ + γ * min (μ_f * β) 1 + β) / (lam * γ * min (μ_f * β) 1)) := by
  have hm_pos : 0 < min (μ_f * β) 1 := lt_min (mul_pos hrsm.1 hβ) zero_lt_one
  refine ⟨div_nonneg (by positivity) (mul_nonneg (mul_nonneg hlam.1.le hγ.le) hm_pos.le),
    fun w _ ↦ ?_⟩
  obtain ⟨b, hb_coc, hB_eq⟩ := hB.eq_ofFun_of_isSetCocoercive hcoc hβ
  have hB_mem : ∀ z : H, b z ∈ B z := fun z ↦ by rw [hB_eq, mem_ofFun_iff]
  have hzer_ne : (zeroSet (opAdd A B)).Nonempty :=
    ⟨resolvent B γ hfix.some,
      resolvent_mem_zeroSet_opAdd_of_mem_fixedPoints_drOperator hA hB hγ hlam.1.ne' hfix.some_mem⟩
  let xk : H := resolvent B γ w
  let yk : H := resolvent A γ ((2 : ℝ) • xk - w)
  have hux_eq : γ⁻¹ • (w - xk) = b xk := by
    have hmem := hB.sub_resolvent_mem hγ w
    change γ⁻¹ • (w - xk) ∈ B xk at hmem; rwa [hB_eq, mem_ofFun_iff] at hmem
  have hw_eq : w = xk + γ • b xk := by
    have h1 := congrArg (fun z : H ↦ γ • z) hux_eq
    rw [smul_inv_smul₀ hγ.ne'] at h1; exact eq_add_of_sub_eq' h1
  let vy : H := γ⁻¹ • ((2 : ℝ) • xk - w - yk)
  have hvy_mem : vy ∈ A yk := hA.sub_resolvent_mem hγ ((2 : ℝ) • xk - w)
  have hvy_eq : vy = γ⁻¹ • (xk - yk) - b xk := by
    dsimp only [vy]; rw [hw_eq, show (2 : ℝ) • xk - (xk + γ • b xk) - yk = (xk - yk) - γ • b xk
      by rw [two_smul]; abel, smul_sub, inv_smul_smul₀ hγ.ne']
  let xStar : H := Metric.nearestPointProj (zeroSet (opAdd A B)) yk
  have hxStar_mem : xStar ∈ zeroSet (opAdd A B) :=
    Metric.nearestPointProj_mem_of_mem_unpSet (by
      rw [Metric.unpSet_eq_univ_of_isClosed_convex hzer_ne
        (isClosed_zeroSet_opAdd_of_isSetCocoercive hA hB hcoc hβ)
        (convex_zeroSet_opAdd_of_isSetCocoercive hA hB hcoc hβ)]; trivial)
  have hneg_bxStar : -b xStar ∈ A xStar := by
    rw [mem_zeroSet_iff, mem_opAdd_iff] at hxStar_mem
    obtain ⟨u₀, hu₀, v₀, hv₀, huv₀⟩ := hxStar_mem
    rw [hB_eq, mem_ofFun_iff] at hv₀; subst hv₀; rwa [← eq_neg_of_add_eq_zero_left huv₀]
  let wStar : H := xStar + γ • b xStar
  have hwStar_mem : wStar ∈ Function.fixedPoints (drOperator A B γ lam) := by
    have hBx : xStar = resolvent B γ wStar :=
      (hB.eq_resolvent_iff hγ).mpr ⟨b xStar, hB_mem xStar, rfl⟩
    have hAx : xStar = resolvent A γ ((2 : ℝ) • resolvent B γ wStar - wStar) := by
      rw [← hBx, show (2 : ℝ) • xStar - wStar = xStar + γ • (-b xStar) by
        dsimp only [wStar]; rw [two_smul, smul_neg]; abel]
      exact (hA.eq_resolvent_iff hγ).mpr ⟨-b xStar, hneg_bxStar, rfl⟩
    rw [Function.mem_fixedPoints_iff, drOperator_eq_add_smul_sub,
      ← hAx, ← hBx, sub_self, smul_zero, add_zero]
  let d₁ : H := b xk - b yk; let d₂ : H := b yk - b xStar
  let d₃ : H := b yk + vy; let y : H := yk - xStar
  have hxk_yk : xk - yk = γ • (d₁ + d₃) := by
    have h1 : γ • vy = (xk - yk) - γ • b xk := by rw [hvy_eq, smul_sub, smul_inv_smul₀ hγ.ne']
    dsimp only [d₁, d₃]; rw [show d₁ + d₃ = (b xk - b yk) + (b yk + vy) from rfl,
      show b xk - b yk + (b yk + vy) = b xk + vy by abel, smul_add, h1]; abel
  let g : ℝ := γ / β; let m : ℝ := min (μ_f * β) 1
  have hg0 : 0 < g := div_pos hγ hβ; have hg1 : g ≤ 1 := (div_le_one hβ).mpr hγβ
  let e₁ : H := β • d₁; let e₂ : H := β • d₂; let e₃ : H := β • d₃
  have hI1 : 0 ≤ g * ⟪e₁, e₁ + e₃⟫_ℝ - ‖e₁‖ ^ 2 := by
    have hcoc1 := hb_coc xk yk
    change β * ‖d₁‖ ^ 2 ≤ ⟪d₁, xk - yk⟫_ℝ at hcoc1
    rw [hxk_yk, real_inner_smul_right] at hcoc1
    have hmul := mul_le_mul_of_nonneg_left hcoc1 hβ.le
    dsimp only [e₁, e₃, g]; rw [← smul_add, norm_smul, Real.norm_of_nonneg hβ.le, mul_pow,
      real_inner_smul_left, real_inner_smul_right]
    have hsc : (γ / β) * (β * (β * ⟪d₁, d₁ + d₃⟫_ℝ)) = β * (γ * ⟪d₁, d₁ + d₃⟫_ℝ) := by
      field_simp [hβ.ne']
    linarith
  have hI2 : 0 ≤ ⟪e₂, y⟫_ℝ - ‖e₂‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (hb_coc yk xStar) hβ.le
    dsimp only [e₂, d₂, y]; rw [norm_smul, Real.norm_of_nonneg hβ.le, mul_pow, real_inner_smul_left]
    linarith
  have hI3 : 0 ≤ ⟪e₃, y⟫_ℝ - m * ‖y‖ ^ 2 := by
    have hrsm_yk := hrsm.2 hvy_mem (hB_mem yk)
    rw [add_comm vy (b yk)] at hrsm_yk
    have hmul := mul_le_mul_of_nonneg_left hrsm_yk hβ.le
    have hm_le : m ≤ μ_f * β := min_le_left _ _
    dsimp only [e₃, d₃, y, xStar]; rw [real_inner_smul_left]; nlinarith [sq_nonneg ‖y‖]
  have hsos := sos_dr_error_bound_ineq hg0 hg1 hm_pos (min_le_right _ _) hI1 hI2 hI3
  have hw_diff : w - wStar = y + g • ((2 : ℝ) • e₁ + e₂ + e₃) := by
    have h1 : w - wStar = (xk - yk) + (yk - xStar) + γ • (b xk - b xStar) := by
      rw [hw_eq]; dsimp only [wStar]; rw [smul_sub]; abel
    have h2 : g • ((2 : ℝ) • e₁ + e₂ + e₃) = γ • ((2 : ℝ) • d₁ + d₂ + d₃) := by
      dsimp only [e₁, e₂, e₃, g]
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
        show (γ / β) * 2 * β = γ * 2 by field_simp [hβ.ne'],
        show (γ / β) * β = γ by field_simp [hβ.ne'], ← smul_smul, ← smul_add, ← smul_add]
    rw [h1, hxk_yk, h2]; dsimp only [y, d₁, d₂, d₃]; module
  have hres_norm : ‖w - drOperator A B γ lam w‖ = lam * g * ‖e₁ + e₃‖ := by
    rw [drOperator_eq_add_smul_sub]; change ‖w - (w + lam • (yk - xk))‖ = _
    rw [show w - (w + lam • (yk - xk)) = lam • (xk - yk) by module, hxk_yk, smul_smul,
      show (lam * γ) • (d₁ + d₃) = (lam * g) • (e₁ + e₃) by
        dsimp only [e₁, e₃, g]; rw [← smul_add, smul_smul]; congr 1; field_simp [hβ.ne'],
      norm_smul, Real.norm_of_nonneg (mul_nonneg hlam.1.le hg0.le)]
  have hdist_le : Metric.infDist w (Function.fixedPoints (drOperator A B γ lam)) ≤ ‖w - wStar‖ := by
    rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hwStar_mem
  have hcoef : ((γ + γ * m + β) / (lam * γ * m)) * (lam * g) = (g + g * m + 1) / m := by
    dsimp only [g]; field_simp [hβ.ne', hlam.1.ne', hγ.ne', hm_pos.ne']
  calc Metric.infDist w (Function.fixedPoints (drOperator A B γ lam))
      ≤ ‖w - wStar‖ := hdist_le
    _ = ‖y + g • ((2 : ℝ) • e₁ + e₂ + e₃)‖ := by rw [hw_diff]
    _ ≤ ((g + g * m + 1) / m) * ‖e₁ + e₃‖ := hsos
    _ = ((γ + γ * m + β) / (lam * γ * m)) * ‖w - drOperator A B γ lam w‖ := by
        rw [hres_norm, ← mul_assoc, hcoef]
end ErrorBoundAndLinearRate

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma resolvent_ofFun_id {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {γ : ℝ} (hγ : 0 < γ) (w : H) :
    resolvent (ofFun (id : H → H)) γ w = (1 + γ)⁻¹ • w := by
  symm; rw [isMaximalMonotone_ofFun_id.eq_resolvent_iff hγ]
  refine ⟨(1 + γ)⁻¹ • w, rfl, ?_⟩
  rw [smul_smul, ← add_smul, show (1 + γ)⁻¹ + γ * (1 + γ)⁻¹ = (1 + γ) * (1 + γ)⁻¹ by ring,
    mul_inv_cancel₀ (by linarith), one_smul]

private lemma fixedPoints_half_smul {H : Type*} [AddCommGroup H] [Module ℝ H] {T : H → H}
    (hT : ∀ w : H, T w = (1 / 2 : ℝ) • w) : Function.fixedPoints T = {(0 : H)} := by
  ext w; rw [Function.mem_fixedPoints_iff, hT, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun hw ↦ by rw [hw, smul_zero]⟩
  have h0 : ((1 / 2 : ℝ) - 1) • w = 0 := by rw [sub_smul, one_smul, h, sub_self]
  exact (smul_eq_zero.mp h0).resolve_left (by norm_num)

private lemma infDist_singleton_zero {H : Type*} [NormedAddCommGroup H] (x : H) :
    Metric.infDist x {(0 : H)} = ‖x‖ :=
  le_antisymm (by simp [dist_eq_norm])
    ((Metric.le_infDist (Set.singleton_nonempty 0)).mpr fun q hq ↦ by
      rw [Set.mem_singleton_iff.mp hq, dist_zero_right])

/-- Positive `[Nontrivial H]` witness for Douglas–Rachford splitting with $\lambda = 1$,
$A = \mathrm{Id}$, $B = 0$: `drOperator (ofFun id) (ofFun 0) 1 1 w = (1/2) • w`. -/
private theorem exists_nontrivial_drOperator_witness (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (A B : H → Set H) (w₁ : H),
      IsMaximalMonotone A ∧ IsMaximalMonotone B ∧ w₁ ≠ 0 ∧
        drOperator A B 1 1 w₁ = (1 / 2 : ℝ) • w₁ ∧
        (0 : H) ∈ Function.fixedPoints (drOperator A B 1 1) ∧
        (0 : H) ∈ zeroSet (opAdd A B) ∧
        ‖drOperator A B 1 1 w₁ - w₁‖ ^ 2 ≤ ((1 - 1 : ℝ) ^ (1 - 1) / (1 : ℝ) ^ 1) * ‖w₁ - 0‖ ^ 2 ∧
        Metric.infDist (drOperator A B 1 1 w₁) (Function.fixedPoints (drOperator A B 1 1)) <
          Metric.infDist w₁ (Function.fixedPoints (drOperator A B 1 1)) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let A : H → Set H := ofFun id; let B : H → Set H := ofFun 0
  have hA : IsMaximalMonotone A := isMaximalMonotone_ofFun_id
  have hB : IsMaximalMonotone B := isMaximalMonotone_zero
  have hT_eq : ∀ w : H, drOperator A B 1 1 w = (1 / 2 : ℝ) • w := fun w ↦ by
    rw [drOperator_eq_add_smul_sub, resolvent_ofFun_zero, two_smul, add_sub_cancel_right,
      resolvent_ofFun_id zero_lt_one, one_smul, show (1 + (1 : ℝ))⁻¹ = 1 / 2 by norm_num]; module
  have hfix := fixedPoints_half_smul hT_eq
  have h0_fix : (0 : H) ∈ Function.fixedPoints (drOperator A B 1 1) := by simp [hfix]
  have h0_zer : (0 : H) ∈ zeroSet (opAdd A B) := by
    rw [mem_zeroSet_iff, mem_opAdd_iff]; exact ⟨0, rfl, 0, rfl, add_zero 0⟩
  let w : ℕ → H := fun k ↦ (drOperator A B 1 1)^[k - 1] v
  have hrate := norm_drOperator_one_sub_sq_le hA hB zero_lt_one h0_fix (w := w) (fun k hk ↦ by
    dsimp only [w]
    rw [Nat.add_sub_cancel]
    have hk1 : k = (k - 1).succ := by omega
    nth_rw 1 [hk1]
    rw [Function.iterate_succ_apply']) (N := 1) le_rfl
  dsimp only [w] at hrate; simp only [Nat.sub_self, Function.iterate_zero, id_eq] at hrate
  refine ⟨A, B, v, hA, hB, hv, hT_eq v, h0_fix, h0_zer, by simpa using hrate, ?_⟩
  rw [hfix, hT_eq, infDist_singleton_zero, infDist_singleton_zero, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  linarith [norm_pos_iff.mpr hv]

/-- At relaxation $\lambda = 0$, the fixed-point set of `drOperator A B γ 0` is `Set.univ`. -/
theorem fixedPoints_drOperator_zero_eq_univ {H : Type*} [AddCommGroup H] [Module ℝ H]
    (A B : H → Set H) (γ : ℝ) : Function.fixedPoints (drOperator A B γ 0) = Set.univ := by
  ext w; simp [Function.IsFixedPt]

/-- Sharpness counterexample for $\lambda \neq 0$: when $\lambda = 0$, every point is a fixed
point of `drOperator (ofFun id) (ofFun 0) 1 0`, breaking the zero-set correspondence. -/
theorem exists_nontrivial_drOperator_zero_fixedPoints_not_zeroSet (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (A B : H → Set H) (w : H),
      IsMaximalMonotone A ∧ IsMaximalMonotone B ∧
        Function.fixedPoints (drOperator A B 1 0) = Set.univ ∧
        w ∈ Function.fixedPoints (drOperator A B 1 0) ∧
        resolvent B 1 w ∉ zeroSet (opAdd A B) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨ofFun id, ofFun 0, v, isMaximalMonotone_ofFun_id, isMaximalMonotone_zero,
    fixedPoints_drOperator_zero_eq_univ _ _ 1, by simp [Function.IsFixedPt], fun hmem ↦ ?_⟩
  rw [resolvent_ofFun_zero, mem_zeroSet_iff, mem_opAdd_iff] at hmem
  obtain ⟨u, hu, z, hz, huz⟩ := hmem
  rw [mem_ofFun_iff, id_eq] at hu
  have hz0 : z = 0 := by simpa [mem_ofFun_iff] using hz
  rw [hu, hz0, add_zero] at huz; exact hv huz

/-- Sharpness counterexample for $\mu \ge \sqrt{2/\lambda - 1}$ versus $2/\lambda - 1$:
for $A = N_{\{0\}}$, $B = 0$, $\gamma = 1$, $\lambda = 1/2$, $T_{\mathrm{DR}}(w) = \frac{1}{2} w$
satisfies `HasErrorBoundOn` with $\mu = 2 < 3 = 2/\lambda - 1$ (while $2/\lambda - 1 = 3 \le 4 =
\mu^2$) and attains the exact contraction rate $\sqrt{1 - \mu^{-2}(2/\lambda - 1)} = \frac{1}{2}$.
-/
theorem exists_nontrivial_errorBound_lt_two_div_sub_one (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (A B : H → Set H) (w₁ : H),
      IsMaximalMonotone A ∧ IsMaximalMonotone B ∧ w₁ ≠ 0 ∧
        HasErrorBoundOn (drOperator A B 1 (1 / 2)) Set.univ 2 ∧
        (2 : ℝ) < 2 / (1 / 2 : ℝ) - 1 ∧
        2 / (1 / 2 : ℝ) - 1 ≤ (2 : ℝ) ^ 2 ∧
        Metric.infDist (drOperator A B 1 (1 / 2) w₁)
            (Function.fixedPoints (drOperator A B 1 (1 / 2))) =
          Real.sqrt (1 - (1 / (2 : ℝ) ^ 2) * (2 / (1 / 2 : ℝ) - 1)) *
            Metric.infDist w₁ (Function.fixedPoints (drOperator A B 1 (1 / 2))) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let A : H → Set H := VariationalAnalysis.convexNormalCone {(0 : H)}
  let B : H → Set H := ofFun 0
  have hA : IsMaximalMonotone A :=
    isMaximalMonotone_convexNormalCone (Set.singleton_nonempty 0) isClosed_singleton
      (convex_singleton 0)
  have hresA : ∀ y : H, resolvent A 1 y = 0 := fun y ↦ by
    rw [resolvent_convexNormalCone_eq_nearestPointProj (Set.singleton_nonempty 0)
      isClosed_singleton (convex_singleton 0) zero_lt_one]
    have hunp : y ∈ Metric.unpSet {(0 : H)} := by
      rw [Metric.unpSet_eq_univ_of_isClosed_convex (Set.singleton_nonempty 0) isClosed_singleton
        (convex_singleton 0)]; trivial
    exact (Metric.eq_nearestPointProj_of_mem_unpSet hunp (by simp)).symm
  have hT_eq : ∀ w : H, drOperator A B 1 (1 / 2) w = (1 / 2 : ℝ) • w := fun w ↦ by
    rw [drOperator_eq_add_smul_sub, resolvent_ofFun_zero, hresA, zero_sub, smul_neg]; module
  have hfix := fixedPoints_half_smul hT_eq
  refine ⟨A, B, v, hA, isMaximalMonotone_zero, hv, ⟨by norm_num, fun w _ ↦ ?_⟩,
    by norm_num, by norm_num, ?_⟩
  · rw [hfix, infDist_singleton_zero, hT_eq, show w - (1 / 2 : ℝ) • w = (1 / 2 : ℝ) • w by module,
      norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith
  · rw [hfix, infDist_singleton_zero, hT_eq, infDist_singleton_zero, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    have hval : (1 : ℝ) - (1 / (2 : ℝ) ^ 2) * (2 / (1 / 2 : ℝ) - 1) = (1 / 2 : ℝ) ^ 2 := by
      norm_num
    rw [hval, Real.sqrt_sq (by positivity)]

end Witnesses

end MonotoneOperator
