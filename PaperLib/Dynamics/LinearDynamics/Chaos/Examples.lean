module

public import PaperLib.Dynamics.LinearDynamics.Chaos.GodefroyShapiro
public import PaperLib.Dynamics.LinearDynamics.Chaos.Universality
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Basic

import PaperLib.Dynamics.LinearDynamics.Chaos.Devaney
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecificLimits.FloorPow
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Canonical Hypercyclic Operators: Rolewicz, MacLane, and Birkhoff

The three foundational hypercyclic operators of linear dynamics: Rolewicz's scaled backward shift on
$\ell^p(\mathbb{N}, \mathbb{K})$ ($1 \le p < \infty$, with sharp necessity via the contraction
obstruction in `PaperLib.Dynamics.LinearDynamics.Chaos.Devaney`), MacLane's differentiation
operator on the Fréchet algebra of entire functions `TauCeti.holomorphicFunctions (⊤ : Opens ℂ)`,
and Birkhoff's translation operator on entire functions.

## Main declarations

- `Dynamics.rolewiczOp`, `Dynamics.norm_rolewiczOp`,
  `Dynamics.satisfiesGethnerShapiroCriterion_rolewiczOp`,
  `Dynamics.satisfiesHypercyclicityCriterion_rolewiczOp`, `Dynamics.isHypercyclic_rolewiczOp`,
  `Dynamics.isHypercyclic_rolewiczOp_two`, `Dynamics.isHypercyclic_rolewiczOp_iff`.
- `Dynamics.entireDiskSeminorm`, `Dynamics.withSeminorms_entireDiskSeminorm`,
  `Dynamics.instSecondCountableTopologyHolomorphicFunctions`,
  `Dynamics.instBaireSpaceHolomorphicFunctions`.
- `Dynamics.macLaneOp`, `Dynamics.satisfiesGethnerShapiroCriterion_macLaneOp`,
  `Dynamics.satisfiesHypercyclicityCriterion_macLaneOp`, `Dynamics.isHypercyclic_macLaneOp`.
- `Dynamics.birkhoffTranslationOp`,
  `Dynamics.satisfiesGethnerShapiroCriterion_birkhoffTranslationOp`,
  `Dynamics.satisfiesHypercyclicityCriterion_birkhoffTranslationOp`,
  `Dynamics.isHypercyclic_birkhoffTranslationOp`,
  `Dynamics.isHypercyclic_birkhoffTranslationOp_iff`.

## References

* Vincent Béhani, *A study of Bishop operators from the point of view of linear dynamics*,
  arXiv:2207.11419 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology TopologicalSpace
open scoped ENNReal

namespace Dynamics

section RolewiczOperator

/-- Rolewicz's scaled backward shift operator $c B$ on $\ell^p(\mathbb{N}, \mathbb{K})$. -/
@[expose] noncomputable def rolewiczOp {𝕜 : Type*} [NontriviallyNormedField 𝕜] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (c : 𝕜) : lp (fun _ : ℕ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p :=
  c • lpBackwardShift 𝕜 p

lemma rolewiczOp_def {𝕜 : Type*} [NontriviallyNormedField 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : 𝕜) :
    rolewiczOp p c = c • lpBackwardShift 𝕜 p := rfl

@[simp, grind =]
lemma rolewiczOp_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : 𝕜)
    (x : lp (fun _ : ℕ ↦ 𝕜) p) (n : ℕ) : rolewiczOp p c x n = c * x (n + 1) := by
  simp [rolewiczOp_def]

/-- Coordinate evaluation of iterates of `Dynamics.rolewiczOp`. -/
lemma rolewiczOp_pow_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (c : 𝕜) (k : ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) p) (n : ℕ) :
    ((rolewiczOp p c ^ k) x) n = c ^ k * x (n + k) := by
  induction k generalizing x n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, rolewiczOp_apply, ih, ← mul_assoc, ← pow_succ',
      Nat.add_right_comm, Nat.add_assoc]

/-- The operator norm of `Dynamics.rolewiczOp p c` equals $\|c\|$. -/
@[simp]
theorem norm_rolewiczOp {𝕜 : Type*} [NontriviallyNormedField 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : 𝕜) :
    ‖rolewiczOp p c‖ = ‖c‖ := by rw [rolewiczOp_def, norm_smul, norm_lpBackwardShift, mul_one]

section Hypercyclicity
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma memℓp_unshift_and_norm_le (hp : p ≠ ⊤) (x : lp (fun _ : ℕ ↦ 𝕜) p) :
    Memℓp (fun n : ℕ ↦ if n = 0 then 0 else x (n - 1)) p ∧
      ∀ hx : Memℓp (fun n : ℕ ↦ if n = 0 then 0 else x (n - 1)) p,
        ‖(⟨fun n ↦ if n = 0 then 0 else x (n - 1), hx⟩ : lp (fun _ : ℕ ↦ 𝕜) p)‖ ≤ ‖x‖ := by
  let g : ℕ → 𝕜 := fun n ↦ if n = 0 then 0 else x (n - 1)
  have hpr : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hsum : ∀ s : Finset ℕ, ∑ n ∈ s, ‖g n‖ ^ p.toReal ≤ ‖x‖ ^ p.toReal := fun s ↦ by
    classical
    let t : Finset ℕ := (s.erase 0).image (· - 1)
    have hs : ∑ n ∈ s, ‖g n‖ ^ p.toReal = ∑ n ∈ s.erase 0, ‖g n‖ ^ p.toReal := by
      by_cases h0 : 0 ∈ s
      · rw [← Finset.add_sum_erase s _ h0]; simp [g, Real.zero_rpow hpr.ne']
      · rw [Finset.erase_eq_of_notMem h0]
    have himg : ∑ n ∈ s.erase 0, ‖g n‖ ^ p.toReal = ∑ m ∈ t, ‖x m‖ ^ p.toReal := by
      rw [Finset.sum_image (by
        intro a ha b hb hab; dsimp only at hab
        have := Finset.ne_of_mem_erase ha; have := Finset.ne_of_mem_erase hb; omega)]
      exact Finset.sum_congr rfl fun n hn ↦ by simp [g, Finset.ne_of_mem_erase hn]
    rw [hs, himg]; exact lp.sum_rpow_le_norm_rpow hpr x t
  exact ⟨memℓp_gen' hsum, fun _ ↦ lp.norm_le_of_forall_sum_le hpr (norm_nonneg x) hsum⟩

private noncomputable def lpRightShift (hp : p ≠ ⊤) :
    lp (fun _ : ℕ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ if n = 0 then 0 else x (n - 1),
        (memℓp_unshift_and_norm_le hp x).1⟩
      map_add' := fun x y ↦ by
        ext n; change (if n = 0 then 0 else (x + y) (n - 1)) =
          (if n = 0 then 0 else x (n - 1)) + (if n = 0 then 0 else y (n - 1))
        by_cases hn : n = 0 <;> simp [hn]
      map_smul' := fun c x ↦ by
        ext n; change (if n = 0 then 0 else (c • x) (n - 1)) = c * (if n = 0 then 0 else x (n - 1))
        by_cases hn : n = 0 <;> simp [hn] }
    1 (fun x ↦ by rw [one_mul]; exact (memℓp_unshift_and_norm_le hp x).2 _)

omit [Fact (1 ≤ p)] in
private lemma lp_sum_apply {α : Type*} (s : Finset α) (f : α → lp (fun _ : ℕ ↦ 𝕜) p) (n : ℕ) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih]

/-- For $1 \le p < \infty$ and $\|c\| > 1$, `Dynamics.rolewiczOp p c` satisfies
`Dynamics.SatisfiesGethnerShapiroCriterion`. -/
theorem satisfiesGethnerShapiroCriterion_rolewiczOp (hp : p ≠ ⊤) {c : 𝕜} (hc : 1 < ‖c‖) :
    SatisfiesGethnerShapiroCriterion (rolewiczOp p c) := by
  have hc0 : c ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hc; linarith
  let X₀ : Set (lp (fun _ : ℕ ↦ 𝕜) p) := {x | ∃ N : ℕ, ∀ n ≥ N, x n = 0}
  have hX₀ : Dense X₀ := fun x ↦
    mem_closure_of_tendsto (lp.hasSum_single hp x) (Eventually.of_forall fun s ↦ by
      refine ⟨s.sup id + 1, fun n hn ↦ ?_⟩; rw [lp_sum_apply]
      refine Finset.sum_eq_zero fun i hi ↦ lp.single_apply_ne (E := fun _ : ℕ ↦ 𝕜) p i (x i) ?_
      have hi_le : i ≤ s.sup id := Finset.le_sup (f := id) hi; omega)
  let Y₀ : Set (lp (fun _ : ℕ ↦ 𝕜) p) := univ
  let R : lp (fun _ : ℕ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p := c⁻¹ • lpRightShift hp
  have hR_norm : ‖R‖ < 1 := by
    rw [norm_smul, norm_inv]
    exact (mul_le_mul_of_nonneg_left (LinearMap.mkContinuous_norm_le _ zero_le_one _)
      (by positivity)).trans_lt ((mul_one _).trans_lt (inv_lt_one_of_one_lt₀ hc))
  let S : Y₀ → Y₀ := fun y ↦ ⟨R y.val, mem_univ _⟩
  have hS_iter : ∀ (k : ℕ) (y : Y₀), (S^[k] y).val = (R ^ k) y.val := fun k ↦ by
    induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y; rw [Function.iterate_succ_apply', pow_succ', mul_apply_eq_comp]
      exact congrArg R (ih y)
  refine satisfiesGethnerShapiroCriterion_iff.mpr
    ⟨X₀, Y₀, id, S, hX₀, dense_univ, strictMono_id, ?_, ?_, ?_⟩
  · rintro x ⟨N, hN⟩
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
    ext n; simp only [id_eq, FunLike.coe_zero, Pi.zero_apply, rolewiczOp_pow_apply]
    rw [hN (n + k) (by omega), mul_zero]
  · intro y
    have hpow_le : ∀ k : ℕ, ‖(S^[id k] y).val‖ ≤ ‖R‖ ^ k * ‖y.val‖ := fun k ↦ by
      rw [id_eq, hS_iter]
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc]
        exact (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg R))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) hpow_le ?_)
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg R) hR_norm).mul_const ‖y.val‖
  · intro y
    change (c • lpBackwardShift 𝕜 p) ((c⁻¹ • lpRightShift hp) y.val) = y.val
    have hBR : lpBackwardShift 𝕜 p (lpRightShift hp y.val) = y.val := by ext n; simp [lpRightShift]
    rw [smul_apply, smul_apply, map_smul, hBR, smul_inv_smul₀ hc0]

/-- For $1 \le p < \infty$ and $\|c\| > 1$, `Dynamics.rolewiczOp p c` satisfies
`Dynamics.SatisfiesHypercyclicityCriterion`. -/
theorem satisfiesHypercyclicityCriterion_rolewiczOp (hp : p ≠ ⊤) {c : 𝕜} (hc : 1 < ‖c‖) :
    SatisfiesHypercyclicityCriterion (rolewiczOp p c) :=
  (satisfiesGethnerShapiroCriterion_rolewiczOp hp hc).satisfiesHypercyclicityCriterion

/-- Rolewicz's theorem: over any complete second-countable nontrivially normed field $\mathbb{K}$,
for $1 \le p < \infty$ and $\|c\| > 1$, `Dynamics.rolewiczOp p c` is hypercyclic. -/
theorem isHypercyclic_rolewiczOp [CompleteSpace 𝕜] [SecondCountableTopology 𝕜] (hp : p ≠ ⊤)
    {c : 𝕜} (hc : 1 < ‖c‖) : IsHypercyclic (rolewiczOp p c) := by
  have : SeparableSpace (lp (fun _ : ℕ ↦ 𝕜) p) := lp.separableSpace hp
  have : SecondCountableTopology (lp (fun _ : ℕ ↦ 𝕜) p) :=
    UniformSpace.secondCountable_of_separable (lp (fun _ : ℕ ↦ 𝕜) p)
  exact (satisfiesGethnerShapiroCriterion_rolewiczOp hp hc).isHypercyclic

/-- Rolewicz's operator $c B$ on $\ell^2(\mathbb{N}, \mathbb{C})$ is hypercyclic for $1 < \|c\|$. -/
theorem isHypercyclic_rolewiczOp_two {c : ℂ} (hc : 1 < ‖c‖) :
    IsHypercyclic (rolewiczOp (2 : ℝ≥0∞) c) :=
  isHypercyclic_rolewiczOp ENNReal.ofNat_ne_top hc

/-- Sharp characterization: on $\ell^p(\mathbb{N}, \mathbb{K})$ ($1 \le p < \infty$) over a complete
second-countable nontrivially normed field, `Dynamics.rolewiczOp p c` is hypercyclic iff
$1 < \|c\|$. -/
theorem isHypercyclic_rolewiczOp_iff [CompleteSpace 𝕜] [SecondCountableTopology 𝕜] (hp : p ≠ ⊤)
    (c : 𝕜) : IsHypercyclic (rolewiczOp p c) ↔ 1 < ‖c‖ := by
  refine ⟨fun h ↦ ?_, isHypercyclic_rolewiczOp hp⟩
  by_contra hle; push Not at hle
  have : Nontrivial (lp (fun _ : ℕ ↦ 𝕜) p) :=
    ⟨⟨0, lp.single p 0 (1 : 𝕜), fun h0 ↦ (one_ne_zero (α := 𝕜))
      (by simpa using (congrArg (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ x 0) h0).symm)⟩⟩
  rw [← norm_rolewiczOp p c] at hle; exact not_isHypercyclic_of_opNorm_le_one hle h
end Hypercyclicity
end RolewiczOperator

section EntireFunctions
open TauCeti TauCeti.HolomorphicFunctions

/-- Holomorphic function spaces `TauCeti.holomorphicFunctions U` carry a second-countable
compact-open topology. -/
scoped instance instSecondCountableTopologyHolomorphicFunctions (U : Opens ℂ) :
    SecondCountableTopology (holomorphicFunctions U) := by
  have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  have : SecondCountableTopology C(U, ℂ) := inferInstance
  exact TopologicalSpace.Subtype.secondCountableTopology _

/-- Holomorphic function spaces `TauCeti.holomorphicFunctions U` are Baire spaces for the
compact-open topology. -/
scoped instance instBaireSpaceHolomorphicFunctions (U : Opens ℂ) :
    BaireSpace (holomorphicFunctions U) := by
  have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  have : PseudoMetrizableSpace C(U, ℂ) := UniformSpace.pseudoMetrizableSpace
  have : IsCompletelyPseudoMetrizableSpace (holomorphicFunctions U) :=
    (isClosed_holomorphicFunctions U).isCompletelyPseudoMetrizableSpace
  exact BaireSpace.of_completelyPseudoMetrizable

private lemma extend_top_eq_coe (f : holomorphicFunctions (⊤ : Opens ℂ)) (z : ℂ) :
    extend f z = f.val ⟨z, trivial⟩ := extend_apply f ⟨z, trivial⟩

private lemma differentiable_extend_top (f : holomorphicFunctions (⊤ : Opens ℂ)) :
    Differentiable ℂ (extend f) := differentiableOn_univ.mp (differentiableOn_extend f)

private lemma bddAbove_norm_extend_closedBall (n : ℕ) (f : holomorphicFunctions (⊤ : Opens ℂ)) :
    BddAbove ((fun z : ℂ ↦ ‖extend f z‖) '' Metric.closedBall 0 (n : ℝ)) :=
  ((isCompact_closedBall (0 : ℂ) (n : ℝ)).image
    (continuous_norm.comp (differentiable_extend_top f).continuous)).bddAbove

/-- The supremum seminorm $p_n(f) = \sup_{|z| \le n} |f(z)|$ on entire functions. -/
@[expose] noncomputable def entireDiskSeminorm (n : ℕ) :
    Seminorm ℂ (holomorphicFunctions (⊤ : Opens ℂ)) where
  toFun f := sSup ((fun z : ℂ ↦ ‖extend f z‖) '' Metric.closedBall 0 (n : ℝ))
  map_zero' := by
    have h0 : ((fun z : ℂ ↦ ‖extend (0 : holomorphicFunctions (⊤ : Opens ℂ)) z‖) ''
        Metric.closedBall 0 (n : ℝ)) = {0} := by
      ext r; simp only [mem_image, mem_singleton_iff, extend_top_eq_coe, ZeroMemClass.coe_zero,
        zero_apply, norm_zero]
      exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm,
        fun hr ↦ ⟨0, Metric.mem_closedBall_self (Nat.cast_nonneg n), hr.symm⟩⟩
    rw [h0, csSup_singleton]
  add_le' f g := by
    refine csSup_le ((Metric.nonempty_closedBall.mpr (Nat.cast_nonneg n)).image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    have hadd : extend (f + g) z = extend f z + extend g z := by simp [extend_top_eq_coe]
    dsimp only; rw [hadd]
    exact (norm_add_le _ _).trans (add_le_add
      (le_csSup (bddAbove_norm_extend_closedBall n f) (mem_image_of_mem _ hz))
      (le_csSup (bddAbove_norm_extend_closedBall n g) (mem_image_of_mem _ hz)))
  neg' f := by congr 1; ext r; simp [extend_top_eq_coe]
  smul' c f := by
    let S : Set ℝ := (fun z : ℂ ↦ ‖extend f z‖) '' Metric.closedBall 0 (n : ℝ)
    have hne : S.Nonempty := (Metric.nonempty_closedBall.mpr (Nat.cast_nonneg n)).image _
    have himg : ((fun z : ℂ ↦ ‖extend (c • f) z‖) '' Metric.closedBall 0 (n : ℝ)) =
        (‖c‖ * ·) '' S := by ext r; simp [S, image_image, extend_top_eq_coe]
    rw [himg]
    rcases eq_or_lt_of_le (norm_nonneg c) with hc0 | hc_pos
    · rw [← hc0, zero_mul]
      have h0 : ((0 : ℝ) * ·) '' S = {0} := by
        ext r; simp only [zero_mul, mem_image, mem_singleton_iff]
        exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ let ⟨x, hx⟩ := hne; ⟨x, hx, hr.symm⟩⟩
      rw [h0, csSup_singleton]
    · have hbdd_c : BddAbove ((‖c‖ * ·) '' S) := ⟨‖c‖ * sSup S, by
        rintro _ ⟨x, hx, rfl⟩
        exact mul_le_mul_of_nonneg_left (le_csSup (bddAbove_norm_extend_closedBall n f) hx)
          hc_pos.le⟩
      refine le_antisymm (csSup_le (hne.image _) ?_) ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact mul_le_mul_of_nonneg_left (le_csSup (bddAbove_norm_extend_closedBall n f) hx)
          hc_pos.le
      · rw [← le_div_iff₀' hc_pos]
        exact csSup_le hne fun x hx ↦
          (le_div_iff₀' hc_pos).mpr (le_csSup hbdd_c (mem_image_of_mem _ hx))

lemma entireDiskSeminorm_def (n : ℕ) (f : holomorphicFunctions (⊤ : Opens ℂ)) :
    entireDiskSeminorm n f =
      sSup ((fun z : ℂ ↦ ‖extend f z‖) '' Metric.closedBall 0 (n : ℝ)) := rfl

@[simp, grind =]
lemma entireDiskSeminorm_apply (n : ℕ) (f : holomorphicFunctions (⊤ : Opens ℂ)) :
    entireDiskSeminorm n f =
      sSup ((fun z : ℂ ↦ ‖extend f z‖) '' Metric.closedBall 0 (n : ℝ)) := rfl

private lemma norm_extend_le_entireDiskSeminorm (f : holomorphicFunctions (⊤ : Opens ℂ))
    {n : ℕ} {z : ℂ} (hz : z ∈ Metric.closedBall 0 (n : ℝ)) :
    ‖extend f z‖ ≤ entireDiskSeminorm n f :=
  le_csSup (bddAbove_norm_extend_closedBall n f) (mem_image_of_mem _ hz)

private lemma entireDiskSeminorm_le_iff {n : ℕ} {f : holomorphicFunctions (⊤ : Opens ℂ)} {C : ℝ} :
    entireDiskSeminorm n f ≤ C ↔ ∀ z ∈ Metric.closedBall 0 (n : ℝ), ‖extend f z‖ ≤ C :=
  ⟨fun h _ hz ↦ (norm_extend_le_entireDiskSeminorm f hz).trans h, fun h ↦
    csSup_le ((Metric.nonempty_closedBall.mpr (Nat.cast_nonneg n)).image _)
      (by rintro _ ⟨z, hz, rfl⟩; exact h z hz)⟩

private lemma monotone_entireDiskSeminorm : Monotone entireDiskSeminorm := fun _ _ hmn f ↦
  entireDiskSeminorm_le_iff.mpr fun _ hz ↦ norm_extend_le_entireDiskSeminorm f
    (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn) hz)

/-- The compact-open topology on `TauCeti.holomorphicFunctions (⊤ : Opens ℂ)` is induced by the
countable family of disk supremum seminorms `Dynamics.entireDiskSeminorm`. -/
theorem withSeminorms_entireDiskSeminorm : WithSeminorms entireDiskSeminorm := by
  let p : SeminormFamily ℂ (holomorphicFunctions (⊤ : Opens ℂ)) ℕ := entireDiskSeminorm
  have hbasis_H : (𝓝 (0 : holomorphicFunctions (⊤ : Opens ℂ))).HasBasis
      (fun Kr : Set (⊤ : Opens ℂ) × ℝ ↦ IsCompact Kr.1 ∧ 0 < Kr.2)
      (fun Kr ↦ Subtype.val ⁻¹'
        {g : C((⊤ : Opens ℂ), ℂ) | MapsTo g Kr.1 (Metric.ball 0 Kr.2)}) := by
    rw [nhds_subtype_eq_comap]
    exact Metric.nhds_basis_ball.nhds_continuousMapConst.comap Subtype.val
  refine p.withSeminorms_of_hasBasis (Filter.HasBasis.to_hasBasis hbasis_H ?_ ?_)
  · rintro ⟨K, r⟩ ⟨hK, hr⟩
    obtain ⟨R, hR⟩ := (hK.image continuous_subtypeVal).isBounded.subset_closedBall (0 : ℂ)
    obtain ⟨n, hn⟩ := exists_nat_ge R
    refine ⟨(p n).ball 0 r, p.basisSets_singleton_mem n hr, fun f hf x hxK ↦ ?_⟩
    dsimp only [id_eq] at hf; rw [Seminorm.mem_ball_zero] at hf
    rw [Metric.mem_ball, dist_zero_right, ← extend_top_eq_coe]
    exact (norm_extend_le_entireDiskSeminorm f
      (Metric.closedBall_subset_closedBall hn (hR (mem_image_of_mem Subtype.val hxK)))).trans_lt hf
  · intro U hU
    obtain ⟨s, r, hr, rfl⟩ := p.basisSets_iff.mp hU
    let N : ℕ := s.sup id
    let K : Set (⊤ : Opens ℂ) :=
      (fun z : ℂ ↦ (⟨z, trivial⟩ : (⊤ : Opens ℂ))) '' Metric.closedBall 0 (N : ℝ)
    refine ⟨(K, r / 2), ⟨(isCompact_closedBall (0 : ℂ) (N : ℝ)).image (continuous_id.subtype_mk _),
      half_pos hr⟩, fun f hf ↦ ?_⟩
    dsimp only [id_eq]; rw [Seminorm.mem_ball_zero]
    have hle_sup : (s.sup p) f ≤ entireDiskSeminorm N f :=
      (Finset.sup_le fun i hi ↦ monotone_entireDiskSeminorm (Finset.le_sup (f := id) hi)) f
    have hN_le : entireDiskSeminorm N f ≤ r / 2 := entireDiskSeminorm_le_iff.mpr fun z hz ↦ by
      rw [extend_top_eq_coe]; exact (mem_ball_zero_iff.mp (hf ⟨z, hz, rfl⟩)).le
    linarith

/-- MacLane's differentiation operator $D : f \mapsto f'$ on entire functions. -/
@[expose] noncomputable def macLaneOp :
    holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ) where
  toFun f := of (⊤ : Opens ℂ) (deriv (extend f))
    ((differentiableOn_extend f).deriv (⊤ : Opens ℂ).isOpen)
  map_add' f g := by
    apply Subtype.ext; ext z
    have heq : extend (f + g) = extend f + extend g := by ext w; simp [extend_top_eq_coe]
    simp only [of_apply, Subalgebra.coe_add, add_apply, heq]
    exact deriv_add (differentiable_extend_top f z) (differentiable_extend_top g z)
  map_smul' c f := by
    apply Subtype.ext; ext z
    have heq : extend (c • f) = c • extend f := by ext w; simp [extend_top_eq_coe]
    simp only [of_apply, RingHom.id_apply, SetLike.val_smul, smul_apply, heq]
    exact deriv_const_smul c (differentiable_extend_top f z)
  cont := by
    rw [continuous_iff_continuousAt]; intro f₀
    rw [ContinuousAt, tendsto_iff_tendstoLocallyUniformlyOn]
    have hderiv := (tendsto_iff_tendstoLocallyUniformlyOn.mp (tendsto_id (x := 𝓝 f₀))).deriv
      (Eventually.of_forall differentiableOn_extend) (⊤ : Opens ℂ).isOpen
    refine (hderiv.congr_right fun z _ ↦ ?_).congr fun f z _ ↦ ?_
    · rw [extend_top_eq_coe]; exact (of_apply _ _ ⟨z, trivial⟩).symm
    · dsimp only [Function.comp_apply]; rw [extend_top_eq_coe]
      exact (of_apply _ _ ⟨z, trivial⟩).symm

lemma macLaneOp_def (f : holomorphicFunctions (⊤ : Opens ℂ)) :
    macLaneOp f = of (⊤ : Opens ℂ) (deriv (extend f))
      ((differentiableOn_extend f).deriv (⊤ : Opens ℂ).isOpen) := rfl

@[simp]
private lemma coe_macLaneOp_apply (f : holomorphicFunctions (⊤ : Opens ℂ)) (z : (⊤ : Opens ℂ)) :
    (macLaneOp f).val z = deriv (extend f) z := of_apply _ _ z

@[simp, grind =]
lemma extend_macLaneOp (f : holomorphicFunctions (⊤ : Opens ℂ)) (z : ℂ) :
    extend (macLaneOp f) z = deriv (extend f) z := by rw [extend_top_eq_coe, coe_macLaneOp_apply]

/-- Iterates of `Dynamics.macLaneOp` compute iterated complex derivatives `iteratedDeriv`. -/
lemma extend_macLaneOp_pow (n : ℕ) (f : holomorphicFunctions (⊤ : Opens ℂ)) (z : ℂ) :
    extend ((macLaneOp ^ n) f) z = iteratedDeriv n (extend f) z := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, extend_macLaneOp,
      (funext ih : extend ((macLaneOp ^ n) f) = _), iteratedDeriv_succ]

private noncomputable def polyToEntire : Polynomial ℂ →ₗ[ℂ] holomorphicFunctions (⊤ : Opens ℂ) where
  toFun P := of (⊤ : Opens ℂ) (fun z ↦ P.eval z) P.differentiable.differentiableOn
  map_add' _ _ := by apply Subtype.ext; ext; simp
  map_smul' _ _ := by apply Subtype.ext; ext; simp [Polynomial.smul_eq_C_mul]

private lemma extend_polyToEntire (P : Polynomial ℂ) (z : ℂ) :
    extend (polyToEntire P) z = P.eval z := by
  rw [extend_top_eq_coe]; exact of_apply _ _ ⟨z, trivial⟩

private lemma polyToEntire_injective : Function.Injective polyToEntire := fun _ _ hPQ ↦
  Polynomial.funext fun z ↦ by
    simpa only [extend_polyToEntire] using congrArg (fun f ↦ extend f z) hPQ

private lemma dense_range_polyToEntire : Dense (range polyToEntire) := by
  have : LocallyCompactSpace (⊤ : Opens ℂ) := (⊤ : Opens ℂ).isOpen.locallyCompactSpace
  intro f
  have hg : Differentiable ℂ (extend f) := differentiable_extend_top f
  let a : ℕ → ℂ := fun m ↦ (m.factorial : ℂ)⁻¹ * iteratedDeriv m (extend f) 0
  let F : ℕ → C((⊤ : Opens ℂ), ℂ) := fun m ↦
    ⟨fun z ↦ a m * (z : ℂ) ^ m, continuous_const.mul (continuous_subtypeVal.pow m)⟩
  have hF_summable : Summable F := ContinuousMap.summable_of_locally_summable_norm fun K ↦ by
    obtain ⟨R, hR⟩ := (K.isCompact.image continuous_subtypeVal).isBounded.subset_closedBall (0 : ℂ)
    let R' : ℝ := max R 0
    have hR'_nonneg : 0 ≤ R' := le_max_right R 0
    have hR'_pos : 0 < R' + 1 := by positivity
    have hsum_R1 := Complex.hasSum_taylorSeries_of_entire hg 0 ((R' + 1 : ℝ) : ℂ)
    have hlim0 : Tendsto (fun m : ℕ ↦ ‖a m‖ * (R' + 1) ^ m) atTop (𝓝 0) := by
      have hterm : ∀ m : ℕ, ‖(m.factorial : ℂ)⁻¹ • (((R' + 1 : ℝ) : ℂ) - 0) ^ m •
          iteratedDeriv m (extend f) 0‖ = ‖a m‖ * (R' + 1) ^ m := fun m ↦ by
        simp only [a, sub_zero, smul_eq_mul, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hR'_pos.le]; ring
      simpa only [norm_zero, hterm] using hsum_R1.summable.tendsto_atTop_zero.norm
    have hev_le : ∀ᶠ m : ℕ in atTop, ‖a m‖ * R' ^ m ≤ (R' / (R' + 1)) ^ m := by
      filter_upwards [hlim0.eventually (gt_mem_nhds zero_lt_one)] with m hm
      have h1 : ‖a m‖ * R' ^ m = (‖a m‖ * (R' + 1) ^ m) * (R' / (R' + 1)) ^ m := by
        rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero m hR'_pos.ne')]
      rw [h1]; exact mul_le_of_le_one_left (pow_nonneg (div_nonneg hR'_nonneg hR'_pos.le) m) hm.le
    have hgeom : Summable (fun m : ℕ ↦ (R' / (R' + 1)) ^ m) :=
      summable_geometric_of_lt_one (div_nonneg hR'_nonneg hR'_pos.le)
        ((div_lt_one hR'_pos).mpr (by linarith))
    refine Summable.of_norm_bounded_eventually (g := fun m ↦ (R' / (R' + 1)) ^ m) hgeom ?_
    rw [Nat.cofinite_eq_atTop]; filter_upwards [hev_le] with m hm
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    refine ((ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_).trans hm
    have hxR : ‖(x.val : ℂ)‖ ≤ R' :=
      (mem_closedBall_zero_iff.mp (hR (mem_image_of_mem Subtype.val x.property))).trans
        (le_max_left R 0)
    change ‖a m * (x.val : ℂ) ^ m‖ ≤ ‖a m‖ * R' ^ m; rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hxR m) (norm_nonneg _)
  have htsum_eq : ∑' m : ℕ, F m = f.val := by
    ext z; rw [tsum_apply hF_summable z, ← extend_apply]
    simpa only [F, ContinuousMap.coe_mk, a, sub_zero] using
      Complex.taylorSeries_eq_of_entire' 0 (z : ℂ) hg
  let P_seq : ℕ → Polynomial ℂ := fun N ↦
    ∑ m ∈ Finset.range N, Polynomial.C (a m) * Polynomial.X ^ m
  have hlim_sub : Tendsto (fun N ↦ polyToEntire (P_seq N)) atTop (𝓝 f) := by
    refine tendsto_subtype_rng.mpr
      ((htsum_eq ▸ hF_summable.hasSum).tendsto_sum_nat.congr fun N ↦ ?_)
    ext z; change (∑ m ∈ Finset.range N, F m) z = (polyToEntire (P_seq N)).val z
    rw [FunLike.coe_sum, Finset.sum_apply, ← extend_apply, extend_polyToEntire]
    simp [P_seq, F, Polynomial.eval_finsetSum]
  exact mem_closure_of_tendsto hlim_sub (Eventually.of_forall fun N ↦ ⟨P_seq N, rfl⟩)

private lemma macLaneOp_polyToEntire (P : Polynomial ℂ) :
    macLaneOp (polyToEntire P) = polyToEntire (Polynomial.derivative P) := by
  apply Subtype.ext; ext z; rw [coe_macLaneOp_apply]
  rw [(funext (extend_polyToEntire P) : extend (polyToEntire P) = _),
    (P.hasDerivAt z).deriv, ← extend_polyToEntire, extend_top_eq_coe]

private lemma macLaneOp_pow_polyToEntire (k : ℕ) (P : Polynomial ℂ) :
    (macLaneOp ^ k) (polyToEntire P) = polyToEntire (Polynomial.derivative^[k] P) := by
  induction k generalizing P with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, macLaneOp_polyToEntire, Function.iterate_succ_apply']

private noncomputable def polyAntideriv : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ :=
  Polynomial.lsum fun m : ℕ ↦
    LinearMap.toSpanSingleton ℂ (Polynomial ℂ) (Polynomial.monomial (m + 1) (((m : ℂ) + 1)⁻¹))

private lemma polyAntideriv_monomial (m : ℕ) (c : ℂ) :
    polyAntideriv (Polynomial.monomial m c) =
      Polynomial.monomial (m + 1) (c * ((m : ℂ) + 1)⁻¹) := by
  simp [polyAntideriv, Polynomial.smul_monomial]

private lemma derivative_polyAntideriv (P : Polynomial ℂ) :
    Polynomial.derivative (polyAntideriv P) = P := by
  refine Polynomial.induction_on' P
    (fun p q hp hq ↦ by rw [map_add, map_add, hp, hq]) fun m c ↦ ?_
  rw [polyAntideriv_monomial, Polynomial.derivative_monomial, Nat.add_sub_cancel, Nat.cast_add,
    Nat.cast_one, mul_assoc, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero m), mul_one]

private lemma polyAntideriv_iterate_monomial (k m : ℕ) (c : ℂ) :
    polyAntideriv^[k] (Polynomial.monomial m c) =
      Polynomial.monomial (m + k) (c * (m.factorial : ℂ) * ((m + k).factorial : ℂ)⁻¹) := by
  induction k with
  | zero =>
    simp [mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m) : _ ≠ (0 : ℂ))]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, polyAntideriv_monomial, ← Nat.add_assoc]; congr 1
    have hcast : (((m + k + 1).factorial : ℂ)) =
        (((m + k : ℕ) : ℂ) + 1) * ((m + k).factorial : ℂ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [hcast, mul_inv]; ring

private lemma tendsto_polyToEntire_polyAntideriv_iterate (P : Polynomial ℂ) :
    Tendsto (fun k : ℕ ↦ polyToEntire (polyAntideriv^[k] P)) atTop (𝓝 0) := by
  have hiter_add : ∀ (k : ℕ) (p q : Polynomial ℂ),
      polyAntideriv^[k] (p + q) = polyAntideriv^[k] p + polyAntideriv^[k] q := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => intro p q; simp [Function.iterate_succ_apply', ih]
  refine Polynomial.induction_on' P
    (fun p q hp hq ↦ by simpa only [add_zero, hiter_add, map_add] using hp.add hq) fun m c ↦ ?_
  rw [withSeminorms_entireDiskSeminorm.tendsto_nhds]; intro n ε hε
  have hbnd : ∀ k : ℕ,
      entireDiskSeminorm n (polyToEntire (polyAntideriv^[k] (Polynomial.monomial m c)) - 0) ≤
        (‖c‖ * (m.factorial : ℝ) * (n : ℝ) ^ m) * ((n : ℝ) ^ k / (k.factorial : ℝ)) := fun k ↦ by
    rw [sub_zero, polyAntideriv_iterate_monomial]
    refine entireDiskSeminorm_le_iff.mpr fun z hz ↦ ?_
    rw [extend_polyToEntire, Polynomial.eval_monomial, norm_mul, norm_mul, norm_mul, norm_inv,
      norm_pow, Complex.norm_natCast, Complex.norm_natCast]
    have hzn : ‖z‖ ≤ (n : ℝ) := mem_closedBall_zero_iff.mp hz
    have hpow : ‖z‖ ^ (m + k) ≤ (n : ℝ) ^ m * (n : ℝ) ^ k := by
      rw [← pow_add]; exact pow_le_pow_left₀ (norm_nonneg z) hzn (m + k)
    have hfac_le : (k.factorial : ℝ) ≤ ((m + k).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_left k m))
    have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    calc ‖c‖ * (m.factorial : ℝ) * ((m + k).factorial : ℝ)⁻¹ * ‖z‖ ^ (m + k)
      _ ≤ ‖c‖ * (m.factorial : ℝ) * (k.factorial : ℝ)⁻¹ * ((n : ℝ) ^ m * (n : ℝ) ^ k) := by gcongr
      _ = (‖c‖ * (m.factorial : ℝ) * (n : ℝ) ^ m) * ((n : ℝ) ^ k / (k.factorial : ℝ)) := by
        rw [div_eq_mul_inv]; ring
  have hlim0 : Tendsto
      (fun k : ℕ ↦ (‖c‖ * (m.factorial : ℝ) * (n : ℝ) ^ m) * ((n : ℝ) ^ k / (k.factorial : ℝ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (FloorSemiring.tendsto_pow_div_factorial_atTop (n : ℝ)).const_mul
      (‖c‖ * (m.factorial : ℝ) * (n : ℝ) ^ m)
  filter_upwards [hlim0.eventually (gt_mem_nhds hε)] with k hk using (hbnd k).trans_lt hk

/-- MacLane's differentiation operator `Dynamics.macLaneOp` satisfies
`Dynamics.SatisfiesGethnerShapiroCriterion`. -/
theorem satisfiesGethnerShapiroCriterion_macLaneOp :
    SatisfiesGethnerShapiroCriterion macLaneOp := by
  let P₀ : Set (holomorphicFunctions (⊤ : Opens ℂ)) := range polyToEntire
  let e : Polynomial ℂ ≃ P₀ := Equiv.ofInjective polyToEntire polyToEntire_injective
  let S : P₀ → P₀ := fun y ↦ e (polyAntideriv (e.symm y))
  have hS_iter : ∀ (k : ℕ) (P : Polynomial ℂ), S^[k] (e P) = e (polyAntideriv^[k] P) := fun k ↦ by
    induction k with
    | zero => intro P; simp
    | succ k ih => intro P; simp [Function.iterate_succ_apply', ih, S]
  refine satisfiesGethnerShapiroCriterion_iff.mpr
    ⟨P₀, P₀, id, S, dense_range_polyToEntire, dense_range_polyToEntire, strictMono_id, ?_, ?_, ?_⟩
  · rintro _ ⟨P, rfl⟩
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨P.natDegree + 1, fun k hk ↦ ?_⟩)
    simp only [id_eq, macLaneOp_pow_polyToEntire, Polynomial.iterate_derivative_eq_zero hk,
      map_zero]
  · intro y
    exact (tendsto_polyToEntire_polyAntideriv_iterate (e.symm y)).congr fun k ↦ by
      conv_rhs => rw [← e.apply_symm_apply y, hS_iter]
      rfl
  · intro y
    change macLaneOp (polyToEntire (polyAntideriv (e.symm y))) = y.val
    rw [macLaneOp_polyToEntire, derivative_polyAntideriv]
    exact congrArg Subtype.val (e.apply_symm_apply y)

/-- MacLane's differentiation operator `Dynamics.macLaneOp` satisfies
`Dynamics.SatisfiesHypercyclicityCriterion`. -/
theorem satisfiesHypercyclicityCriterion_macLaneOp :
    SatisfiesHypercyclicityCriterion macLaneOp :=
  satisfiesGethnerShapiroCriterion_macLaneOp.satisfiesHypercyclicityCriterion

/-- MacLane's theorem: `Dynamics.macLaneOp` is hypercyclic on entire functions. -/
theorem isHypercyclic_macLaneOp : IsHypercyclic macLaneOp :=
  satisfiesGethnerShapiroCriterion_macLaneOp.isHypercyclic

private def entireTranslateMap (a : ℂ) : C((⊤ : Opens ℂ), (⊤ : Opens ℂ)) :=
  ⟨fun z ↦ ⟨(z : ℂ) + a, trivial⟩, (continuous_subtypeVal.add continuous_const).subtype_mk _⟩

/-- Birkhoff's translation operator $T_a(f)(z) = f(z + a)$ on entire functions. -/
@[expose] noncomputable def birkhoffTranslationOp (a : ℂ) :
    holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ) where
  toFun f := of (⊤ : Opens ℂ) (fun z ↦ extend f (z + a))
    (((differentiableOn_univ.mp (differentiableOn_extend f)).comp
      (differentiable_id.add (differentiable_const a))).differentiableOn)
  map_add' _ _ := by apply Subtype.ext; ext; simp [extend_top_eq_coe]
  map_smul' _ _ := by apply Subtype.ext; ext; simp [extend_top_eq_coe]
  cont := by
    have hcont := (ContinuousMap.compRightAlgHom_continuous ℂ ℂ (entireTranslateMap a)).comp
      (continuous_subtypeVal (p := (· ∈ holomorphicFunctions (⊤ : Opens ℂ))))
    refine Continuous.subtype_mk (hcont.congr fun f ↦ ?_) _
    ext z; simp [entireTranslateMap, extend_top_eq_coe]

lemma birkhoffTranslationOp_def (a : ℂ) (f : holomorphicFunctions (⊤ : Opens ℂ)) :
    birkhoffTranslationOp a f = of (⊤ : Opens ℂ) (fun z ↦ extend f (z + a))
      (((differentiableOn_univ.mp (differentiableOn_extend f)).comp
        (differentiable_id.add (differentiable_const a))).differentiableOn) := rfl

@[simp]
private lemma coe_birkhoffTranslationOp_apply (a : ℂ) (f : holomorphicFunctions (⊤ : Opens ℂ))
    (z : (⊤ : Opens ℂ)) : (birkhoffTranslationOp a f).val z = extend f ((z : ℂ) + a) :=
  of_apply _ _ z

@[simp, grind =]
lemma extend_birkhoffTranslationOp (a : ℂ) (f : holomorphicFunctions (⊤ : Opens ℂ)) (z : ℂ) :
    extend (birkhoffTranslationOp a f) z = extend f (z + a) := by
  rw [extend_top_eq_coe, coe_birkhoffTranslationOp_apply]

/-- Translation by $0$ is the identity operator on entire functions. -/
@[simp]
lemma birkhoffTranslationOp_zero :
    birkhoffTranslationOp 0 = ContinuousLinearMap.id ℂ (holomorphicFunctions (⊤ : Opens ℂ)) := by
  ext f z; simp [extend_top_eq_coe]

/-- Birkhoff translation operators compose additively in the shift parameter. -/
lemma birkhoffTranslationOp_add (a b : ℂ) :
    birkhoffTranslationOp (a + b) = (birkhoffTranslationOp a).comp (birkhoffTranslationOp b) := by
  ext f z; simp [add_assoc]

/-- The $n$-th iterate power of `Dynamics.birkhoffTranslationOp a` is translation by $n a$. -/
lemma birkhoffTranslationOp_pow (a : ℂ) (n : ℕ) :
    birkhoffTranslationOp a ^ n = birkhoffTranslationOp ((n : ℂ) * a) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, birkhoffTranslationOp_zero]; rfl
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul, birkhoffTranslationOp_add]; rfl

private noncomputable def entireMonomialExp (m : ℕ) (w : ℂ) : holomorphicFunctions (⊤ : Opens ℂ) :=
  of (⊤ : Opens ℂ) (fun z ↦ z ^ m * Complex.exp (w * z))
    (((differentiable_id.pow m).mul
      (Complex.differentiable_exp.comp ((differentiable_const w).mul differentiable_id)))
        |>.differentiableOn)

private lemma extend_entireMonomialExp (m : ℕ) (w z : ℂ) :
    extend (entireMonomialExp m w) z = z ^ m * Complex.exp (w * z) := by
  rw [extend_top_eq_coe]; exact of_apply _ _ ⟨z, trivial⟩

private noncomputable def entireExp (w : ℂ) : holomorphicFunctions (⊤ : Opens ℂ) :=
  entireMonomialExp 0 w

private lemma birkhoffTranslationOp_entireExp (a w : ℂ) :
    birkhoffTranslationOp a (entireExp w) = Complex.exp (w * a) • entireExp w := by
  apply Subtype.ext; ext z
  have h1 : (birkhoffTranslationOp a (entireExp w)).val z = Complex.exp (w * ((z : ℂ) + a)) := by
    rw [coe_birkhoffTranslationOp_apply, entireExp, extend_entireMonomialExp, pow_zero, one_mul]
  have h2 : (Complex.exp (w * a) • entireExp w).val z =
      Complex.exp (w * a) * Complex.exp (w * (z : ℂ)) := by
    simp only [SetLike.val_smul, smul_apply, smul_eq_mul, ← extend_apply, entireExp,
      extend_entireMonomialExp, pow_zero, one_mul]
  rw [h1, h2, mul_add, Complex.exp_add, mul_comm (Complex.exp (w * (z : ℂ)))]

private lemma hasDerivAt_dual_entireMonomialExp
    (φ : StrongDual ℂ (holomorphicFunctions (⊤ : Opens ℂ))) (m : ℕ) (w₀ : ℂ) :
    HasDerivAt (fun w : ℂ ↦ φ (entireMonomialExp m w))
      (φ (entireMonomialExp (m + 1) w₀)) w₀ := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hlim : Tendsto
      (fun h : ℂ ↦ h⁻¹ • (entireMonomialExp m (w₀ + h) - entireMonomialExp m w₀))
      (𝓝[≠] 0) (𝓝 (entireMonomialExp (m + 1) w₀)) := by
    rw [withSeminorms_entireDiskSeminorm.tendsto_nhds]; intro n ε hε
    let M : ℝ := entireDiskSeminorm n (entireMonomialExp m w₀)
    let C : ℝ := M * (n : ℝ) ^ 2 + 1
    have hC_pos : 0 < C := by have : 0 ≤ M := apply_nonneg _ _; positivity
    let δ : ℝ := min (1 / ((n : ℝ) + 1)) (ε / C)
    have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos hε hC_pos)
    filter_upwards [sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds 0 hδ_pos) {0}]
      with h ⟨hh_ball, hh_ne⟩
    have hh_lt : ‖h‖ < δ := mem_ball_zero_iff.mp hh_ball
    have hh0 : h ≠ 0 := mem_singleton_iff.not.mp hh_ne
    refine (entireDiskSeminorm_le_iff.mpr fun z hz ↦ ?_).trans_lt
      ((mul_lt_mul_of_pos_left (hh_lt.trans_le (min_le_right _ _)) hC_pos).trans_eq
        (mul_div_cancel₀ ε hC_pos.ne'))
    have hzn : ‖z‖ ≤ (n : ℝ) := mem_closedBall_zero_iff.mp hz
    have hhz_le : ‖h * z‖ ≤ 1 := by
      rw [norm_mul]
      exact (mul_le_mul (hh_lt.le.trans (min_le_left _ _)) hzn (norm_nonneg z)
        (by positivity)).trans (by
          rw [one_div_mul_eq_div]; exact (div_le_one (by positivity)).mpr (by linarith))
    have hval : extend (h⁻¹ • (entireMonomialExp m (w₀ + h) - entireMonomialExp m w₀) -
          entireMonomialExp (m + 1) w₀) z =
        extend (entireMonomialExp m w₀) z * (h⁻¹ * (Complex.exp (h * z) - 1 - h * z)) := by
      have hlhs : extend (h⁻¹ • (entireMonomialExp m (w₀ + h) - entireMonomialExp m w₀) -
            entireMonomialExp (m + 1) w₀) z =
          h⁻¹ * (z ^ m * Complex.exp ((w₀ + h) * z) - z ^ m * Complex.exp (w₀ * z)) -
            z ^ (m + 1) * Complex.exp (w₀ * z) := by
        rw [extend_top_eq_coe]
        simp only [Subalgebra.coe_sub, SetLike.val_smul, sub_apply,
          smul_apply, smul_eq_mul, ← extend_top_eq_coe, extend_entireMonomialExp]
      rw [hlhs, extend_entireMonomialExp, pow_succ, add_mul, Complex.exp_add]; field_simp [hh0]
    rw [hval, norm_mul, norm_mul, norm_inv]
    have hexp_est : ‖h‖⁻¹ * ‖Complex.exp (h * z) - 1 - h * z‖ ≤ (n : ℝ) ^ 2 * ‖h‖ := by
      calc ‖h‖⁻¹ * ‖Complex.exp (h * z) - 1 - h * z‖
        _ ≤ ‖h‖⁻¹ * ‖h * z‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_sub_id_le hhz_le) (by positivity)
        _ = ‖z‖ ^ 2 * ‖h‖ := by
          have hh_norm : ‖h‖ ≠ 0 := norm_ne_zero_iff.mpr hh0; rw [norm_mul]; field_simp [hh_norm]
        _ ≤ (n : ℝ) ^ 2 * ‖h‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hzn 2) (norm_nonneg h)
    exact (mul_le_mul (norm_extend_le_entireDiskSeminorm _ hz) hexp_est (by positivity)
      (apply_nonneg _ _)).trans (by dsimp only [C]; nlinarith [norm_nonneg h])
  exact ((φ.continuous.tendsto _).comp hlim).congr fun h ↦ by
    simp only [Function.comp_apply, map_smul, map_sub]

private lemma dense_span_entireExp_of_isOpen {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) :
    Dense (Submodule.span ℂ (entireExp '' Ω) : Set (holomorphicFunctions (⊤ : Opens ℂ))) := by
  have : ContinuousSMul ℂ (holomorphicFunctions (⊤ : Opens ℂ)) :=
    withSeminorms_entireDiskSeminorm.continuousSMul
  have : LocallyConvexSpace ℝ (holomorphicFunctions (⊤ : Opens ℂ)) :=
    withSeminorms_entireDiskSeminorm.toLocallyConvexSpace
  rw [dense_iff_closure_eq]; refine eq_univ_of_forall fun f₀ ↦ ?_
  by_contra hf₀
  let W : Submodule ℂ (holomorphicFunctions (⊤ : Opens ℂ)) := Submodule.span ℂ (entireExp '' Ω)
  obtain ⟨φ, u, hφS, huf₀⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
    (W.restrictScalars ℝ).convex.closure isClosed_closure hf₀
  have hφ_zero_W : ∀ g ∈ W, φ g = 0 := fun g hg ↦ by
    by_contra hne
    let c : ℂ := RCLike.ofReal u / φ g
    have hlt := hφS (c • g) (subset_closure (W.smul_mem c hg))
    rw [map_smul, smul_eq_mul] at hlt; dsimp only [c] at hlt
    rw [div_mul_cancel₀ _ hne, RCLike.ofReal_re] at hlt; exact lt_irrefl u hlt
  let F : ℂ → ℂ := fun w ↦ φ (entireMonomialExp 0 w)
  have hF_iter : ∀ (m : ℕ) (w : ℂ), iteratedDeriv m F w = φ (entireMonomialExp m w) := fun m ↦ by
    induction m with
    | zero => intro w; simp [F]
    | succ m ih =>
      intro w; rw [iteratedDeriv_succ, (funext ih : iteratedDeriv m F = _),
        (hasDerivAt_dual_entireMonomialExp φ m w).deriv]
  have hF_ana : AnalyticOnNhd ℂ F univ :=
    (differentiableOn_univ.mpr fun w ↦
      (hasDerivAt_dual_entireMonomialExp φ 0 w).differentiableAt).analyticOnNhd isOpen_univ
  obtain ⟨w₁, hw₁⟩ := hΩ_ne
  have hF_ev0 : F =ᶠ[𝓝 w₁] 0 := eventually_of_mem (hΩ_open.mem_nhds hw₁) fun w hw ↦
    hφ_zero_W (entireExp w) (Submodule.subset_span ⟨w, hw, rfl⟩)
  have hF_eq0 : F = 0 := funext fun _ ↦
    hF_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ trivial hF_ev0 trivial
  have hφ_poly : ∀ P : Polynomial ℂ, φ (polyToEntire P) = 0 := fun P ↦ by
    refine Polynomial.induction_on' P
      (fun p q hp hq ↦ by rw [map_add, map_add, hp, hq, add_zero]) fun m c ↦ ?_
    have hmon : polyToEntire (Polynomial.monomial m c) = c • entireMonomialExp m 0 := by
      apply Subtype.ext; ext z
      have h1 : (polyToEntire (Polynomial.monomial m c)).val z = c * (z : ℂ) ^ m := by
        rw [← extend_apply, extend_polyToEntire, Polynomial.eval_monomial]
      have h2 : (c • entireMonomialExp m 0).val z = c * (z : ℂ) ^ m := by
        simp only [SetLike.val_smul, smul_apply, smul_eq_mul, ← extend_apply,
          extend_entireMonomialExp, zero_mul, Complex.exp_zero, mul_one]
      rw [h1, h2]
    rw [hmon, map_smul, ← hF_iter m 0, hF_eq0, iteratedDeriv_const_zero, smul_zero]
  have hφ_f₀ : φ f₀ = 0 := closure_minimal (by rintro _ ⟨P, rfl⟩; exact hφ_poly P)
    (isClosed_eq φ.continuous continuous_const) (dense_range_polyToEntire f₀)
  have hu0 : 0 < u := by simpa using hφS 0 (subset_closure W.zero_mem)
  rw [hφ_f₀, map_zero] at huf₀; linarith

private lemma tendsto_birkhoffTranslationOp_pow_zero_on_span (b : ℂ) {Ω : Set ℂ}
    (hre : ∀ w ∈ Ω, (w * b).re < 0) {f : holomorphicFunctions (⊤ : Opens ℂ)}
    (hf : f ∈ Submodule.span ℂ (entireExp '' Ω)) :
    Tendsto (fun k : ℕ ↦ (birkhoffTranslationOp b ^ k) f) atTop (𝓝 0) := by
  have : ContinuousSMul ℂ (holomorphicFunctions (⊤ : Opens ℂ)) :=
    withSeminorms_entireDiskSeminorm.continuousSMul
  let M : Submodule ℂ (holomorphicFunctions (⊤ : Opens ℂ)) :=
    { carrier := {g | Tendsto (fun k : ℕ ↦ (birkhoffTranslationOp b ^ k) g) atTop (𝓝 0)}
      zero_mem' := by simp
      add_mem' := fun hg hh ↦ by simpa only [mem_ofPred_eq, map_add, add_zero] using hg.add hh
      smul_mem' := fun c _ hg ↦ by
        simpa only [mem_ofPred_eq, map_smul, smul_zero] using hg.const_smul c }
  have hle : Submodule.span ℂ (entireExp '' Ω) ≤ M := Submodule.span_le.mpr (by
    rintro _ ⟨w, hw, rfl⟩
    change Tendsto (fun k : ℕ ↦ (birkhoffTranslationOp b ^ k) (entireExp w)) atTop (𝓝 0)
    have hpow : ∀ k : ℕ,
        (birkhoffTranslationOp b ^ k) (entireExp w) = (Complex.exp (w * b) ^ k) • entireExp w :=
      fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', mul_apply_eq_comp, ih, map_smul, birkhoffTranslationOp_entireExp,
            smul_smul, ← pow_succ]
    have hlt1 : ‖Complex.exp (w * b)‖ < 1 := by
      rw [Complex.norm_exp]; exact Real.exp_lt_one_iff.mpr (hre w hw)
    have hlim_smul : Tendsto (fun k : ℕ ↦ (Complex.exp (w * b) ^ k) • entireExp w) atTop (𝓝 0) := by
      simpa only [zero_smul] using
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt1).smul_const (entireExp w)
    exact hlim_smul.congr fun k ↦ (hpow k).symm)
  exact hle hf

/-- For every nonzero $a \in \mathbb{C} \setminus \{0\}$, `Dynamics.birkhoffTranslationOp a`
satisfies `Dynamics.SatisfiesGethnerShapiroCriterion`. -/
theorem satisfiesGethnerShapiroCriterion_birkhoffTranslationOp {a : ℂ} (ha : a ≠ 0) :
    SatisfiesGethnerShapiroCriterion (birkhoffTranslationOp a) := by
  let U_neg : Set ℂ := {w : ℂ | (w * a).re < 0}
  let U_pos : Set ℂ := {w : ℂ | 0 < (w * a).re}
  have hU_neg_open : IsOpen U_neg :=
    isOpen_lt (Complex.continuous_re.comp (continuous_id.mul continuous_const)) continuous_const
  have hU_pos_open : IsOpen U_pos :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.mul continuous_const))
  have hU_neg_ne : U_neg.Nonempty := ⟨-a⁻¹, by
    change (-a⁻¹ * a).re < 0; rw [neg_mul, inv_mul_cancel₀ ha, Complex.neg_re, Complex.one_re]
    norm_num⟩
  have hU_pos_ne : U_pos.Nonempty := ⟨a⁻¹, by
    change 0 < (a⁻¹ * a).re; rw [inv_mul_cancel₀ ha, Complex.one_re]; norm_num⟩
  let W_neg : Submodule ℂ (holomorphicFunctions (⊤ : Opens ℂ)) :=
    Submodule.span ℂ (entireExp '' U_neg)
  let W_pos : Submodule ℂ (holomorphicFunctions (⊤ : Opens ℂ)) :=
    Submodule.span ℂ (entireExp '' U_pos)
  let Y₀ : Set (holomorphicFunctions (⊤ : Opens ℂ)) := W_pos
  have hmap_pos : ∀ y ∈ W_pos, birkhoffTranslationOp (-a) y ∈ W_pos := by
    have hle : W_pos ≤ W_pos.comap (birkhoffTranslationOp (-a)).toLinearMap :=
      Submodule.span_le.mpr (by
        rintro _ ⟨w, hw, rfl⟩; change birkhoffTranslationOp (-a) (entireExp w) ∈ W_pos
        rw [birkhoffTranslationOp_entireExp]
        exact W_pos.smul_mem _ (Submodule.subset_span ⟨w, hw, rfl⟩))
    exact fun y hy ↦ hle hy
  let S : Y₀ → Y₀ := fun y ↦ ⟨birkhoffTranslationOp (-a) y.val, hmap_pos y.val y.property⟩
  have hS_iter : ∀ (k : ℕ) (y : Y₀),
      (S^[k] y).val = (birkhoffTranslationOp (-a) ^ k) y.val := fun k ↦ by
    induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y; rw [Function.iterate_succ_apply', pow_succ', mul_apply_eq_comp]
      exact congrArg (birkhoffTranslationOp (-a)) (ih y)
  refine satisfiesGethnerShapiroCriterion_iff.mpr
    ⟨W_neg, Y₀, id, S, dense_span_entireExp_of_isOpen hU_neg_open hU_neg_ne,
      dense_span_entireExp_of_isOpen hU_pos_open hU_pos_ne, strictMono_id,
      fun x hx ↦ tendsto_birkhoffTranslationOp_pow_zero_on_span a (fun _ hw ↦ hw) hx, ?_, ?_⟩
  · intro y
    exact (tendsto_birkhoffTranslationOp_pow_zero_on_span (-a)
      (fun w hw ↦ by have : 0 < (w * a).re := hw; rw [mul_neg, Complex.neg_re]; linarith)
      y.property).congr fun k ↦ (hS_iter k y).symm
  · intro y
    change ((birkhoffTranslationOp a).comp (birkhoffTranslationOp (-a))) y.val = y.val
    rw [← birkhoffTranslationOp_add, add_neg_cancel, birkhoffTranslationOp_zero,
      ContinuousLinearMap.id_apply]

/-- For every nonzero $a \in \mathbb{C} \setminus \{0\}$, `Dynamics.birkhoffTranslationOp a`
satisfies `Dynamics.SatisfiesHypercyclicityCriterion`. -/
theorem satisfiesHypercyclicityCriterion_birkhoffTranslationOp {a : ℂ} (ha : a ≠ 0) :
    SatisfiesHypercyclicityCriterion (birkhoffTranslationOp a) :=
  (satisfiesGethnerShapiroCriterion_birkhoffTranslationOp ha).satisfiesHypercyclicityCriterion

/-- Birkhoff's theorem: for every nonzero $a \in \mathbb{C} \setminus \{0\}$,
`Dynamics.birkhoffTranslationOp a` is hypercyclic on entire functions. -/
theorem isHypercyclic_birkhoffTranslationOp {a : ℂ} (ha : a ≠ 0) :
    IsHypercyclic (birkhoffTranslationOp a) :=
  (satisfiesGethnerShapiroCriterion_birkhoffTranslationOp ha).isHypercyclic

/-- Sharp characterization: `Dynamics.birkhoffTranslationOp a` is hypercyclic iff $a \ne 0$. -/
theorem isHypercyclic_birkhoffTranslationOp_iff {a : ℂ} :
    IsHypercyclic (birkhoffTranslationOp a) ↔ a ≠ 0 := by
  refine ⟨?_, isHypercyclic_birkhoffTranslationOp⟩
  rintro ⟨f, hf⟩ rfl
  have hpow : ∀ n : ℕ, (birkhoffTranslationOp 0 ^ n) f = f := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, birkhoffTranslationOp_zero]; rfl
  have hne_f : ∃ g : holomorphicFunctions (⊤ : Opens ℂ), g ≠ f := by
    by_cases hf0 : f = 0
    · refine ⟨1, ?_⟩; rw [hf0]; intro h10
      have := congrArg (fun h : holomorphicFunctions (⊤ : Opens ℂ) ↦ extend h 0) h10
      simp [extend_top_eq_coe] at this
    · exact ⟨0, Ne.symm hf0⟩
  obtain ⟨g, hgf⟩ := hne_f
  obtain ⟨_, hmem_compl, n, rfl⟩ := (isHypercyclicVector_iff.mp hf).inter_open_nonempty ({f}ᶜ)
    isClosed_singleton.isOpen_compl ⟨g, hgf⟩
  exact hmem_compl (hpow n)

end EntireFunctions

end Dynamics
