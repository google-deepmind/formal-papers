module

public import PaperLib.Analysis.Variational.Quasivariational.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Convex

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Penalty Approximation and Benchmarks for Elliptic Quasivariational Inequalities

This module develops external penalty approximations and concrete sharpness benchmarks for elliptic
quasivariational inequalities in real Hilbert spaces, building on
`PaperLib.Analysis.Variational.Quasivariational.Basic`:

1. **Penalty operators and penalized solvability
   (`PaperLib.Variational.Quasivariational.penalizedOp`,
   `PaperLib.Variational.Quasivariational.IsPenaltyOperatorFor`,
   `PaperLib.Variational.Quasivariational.existsUnique_isQuasivariationalSol_penalized`)**:
   definition of the penalized operator `A + (1 / λ) • G`, the four monotonicity, Lipschitz,
   normal-cone, and exact-nullity axioms for a penalty operator `G` on a pair `(K, KStar)`, and
   unique solvability of the penalized quasivariational inequality for any `λ > 0`.
2. **Double-projection penalty realization
   (`PaperLib.Variational.Quasivariational.doubleProjPenalty`,
   `PaperLib.Variational.Quasivariational.isPenaltyOperatorFor_doubleProjPenalty`)**:
   verification of all four penalty-operator axioms (with global Lipschitz constant `L_G = 2`)
   for the double-projection operator `x ↦ 2 • x - P_{K*} x - P_K x`.
3. **Sofonea–Tarzia strong convergence theorem
   (`PaperLib.Variational.Quasivariational.tendsto_isQuasivariationalSol_penalized` and
   `PaperLib.Variational.Quasivariational.existsUnique_and_tendsto_isQuasivariationalSol_penalized`,
   with constant-force specialization
   `existsUnique_and_tendsto_isQuasivariationalSol_penalized_const`)**:
   strong norm convergence `u_n → u*` as `λ_n → 0⁺` and `f_n → f` via uniform a priori bounds,
   Hilbert weak sequential compactness, Mazur weak closedness, Minty's radial monotonicity trick,
   and strong coercive passage to the limit.
4. **Sharpness counterexamples and planar Coulomb-type benchmark**:
   * `not_existsUnique_isQuasivariationalSol_critical_threshold`:
     loss of uniqueness at the critical threshold `α = m = 1` on `[0, 1] ⊆ ℝ`;
   * `not_tendsto_penalized_of_const_force_offset`: necessity
     of `f_n → f` for penalty convergence;
   * `isQuasivariationalSol_planarCoulombSol` and
     `existsUnique_and_tendsto_planarCoulomb_doubleProjPenalty`:
     closed-form solution `(6 / 25, 8 / 25)` and double-projection penalty convergence for a
     coupled planar Coulomb-type friction quasivariational inequality on `EuclideanSpace ℝ (Fin 2)`.

## Main definitions

* `PaperLib.Variational.Quasivariational.penalizedOp`: penalized operator `A + (1 / lam) • G`.
* `PaperLib.Variational.Quasivariational.IsPenaltyOperatorFor`: monotone Lipschitz penalty-operator
  predicate for a constraint pair `(K, KStar)`.
* `PaperLib.Variational.Quasivariational.doubleProjPenalty`: double-projection penalty operator
  `x ↦ 2 • x - P_{K*} x - P_K x`.
* `PaperLib.Variational.Quasivariational.planarCoulombFunctional`,
  `PaperLib.Variational.Quasivariational.planarCoulombForce`,
  `PaperLib.Variational.Quasivariational.planarCoulombSol`: planar Coulomb friction benchmark data.

## Main results

* `PaperLib.Variational.Quasivariational.existsUnique_isQuasivariationalSol_penalized`,
  `PaperLib.Variational.Quasivariational.norm_doubleProjPenalty_sub_le`,
  `PaperLib.Variational.Quasivariational.lipschitzWith_two_doubleProjPenalty`,
  `PaperLib.Variational.Quasivariational.isPenaltyOperatorFor_doubleProjPenalty`: penalized
  solvability, explicit `2`-Lipschitz continuity, and double-projection realization.
* `PaperLib.Variational.Quasivariational.tendsto_isQuasivariationalSol_penalized`,
  `PaperLib.Variational.Quasivariational.existsUnique_and_tendsto_isQuasivariationalSol_penalized`:
  Sofonea–Tarzia strong convergence theorem under standard Lean axioms (together with its
  constant-force specialization `existsUnique_and_tendsto_isQuasivariationalSol_penalized_const`).
* `PaperLib.Variational.Quasivariational.not_existsUnique_isQuasivariationalSol_critical_threshold`,
  `PaperLib.Variational.Quasivariational.not_tendsto_penalized_of_const_force_offset`: sharpness
  counterexamples for `α < m` and `fSeq → f`.
* `PaperLib.Variational.Quasivariational.isQuasivariationalSol_planarCoulombSol`,
  `PaperLib.Variational.Quasivariational.existsUnique_and_tendsto_planarCoulomb_doubleProjPenalty`:
  closed-form planar Coulomb witness and double-projection penalty convergence.

## References

* G. Duvaut and J.-L. Lions, *Inequalities in Mechanics and Physics*, Grundlehren der
  mathematischen Wissenschaften **219**, Springer, Berlin, 1976,
  DOI `10.1007/978-3-642-66165-5`.
* D. Kinderlehrer and G. Stampacchia, *An Introduction to Variational Inequalities and Their
  Applications*, Classics in Applied Mathematics **31**, SIAM, 2000,
  DOI `10.1137/1.9780898719451`.
* Y.-b. Xiao and M. Sofonea, *Generalized penalty method for elliptic variational-hemivariational
  inequalities*, Appl. Math. Optim. **83** (2021), 789–812,
  DOI `10.1007/s00245-019-09563-4`.
* Z. Liu, D. Motreanu, and S. Zeng, *Generalized penalty and regularization method for differential
  variational-hemivariational inequalities*, SIAM J. Optim. **31** (2021), 1158–1183,
  DOI `10.1137/20m1330221`.
* R. I. Boţ and E. R. Csetnek, *Approaching the solving of constrained variational inequalities via
  penalty term-based dynamical systems*, J. Math. Anal. Appl. **435** (2016), 1688–1700,
  DOI `10.1016/j.jmaa.2015.11.032`.
* J. C. De Los Reyes, *Optimal control of a class of variational inequalities of the second kind*,
  SIAM J. Control Optim. **49** (2011), 1629–1658, DOI `10.1137/090764438`.
* Anna Ochal, Wiktor Prządka, Mircea Sofonea, Domingo A. Tarzia, *Modelling, Analysis and
  Numerical Simulation of a Spring-Rods System with Unilateral Constraints*, arXiv:2309.04365
  (2023) (source licensed under CC BY 4.0).

## Tags

quasivariational inequality, penalty method, double projection, Sofonea-Tarzia, Coulomb friction
-/

public section

open Filter Set Topology
open scoped NNReal

namespace PaperLib.Variational.Quasivariational

/-! ### 1. Penalty operators and weak-to-strong convergence helpers -/

section PenaltyDefs

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The **penalized operator** `penalizedOp A G lam u = A u + (1 / lam) • G u`. -/
noncomputable def penalizedOp (A G : X → X) (lam : ℝ) (u : X) : X :=
  A u + (1 / lam) • G u

/-- Definitional equality for `PaperLib.Variational.Quasivariational.penalizedOp`. -/
theorem penalizedOp_def (A G : X → X) (lam : ℝ) :
    penalizedOp A G lam = fun u ↦ A u + (1 / lam) • G u := by rfl

/-- Pointwise evaluation of `PaperLib.Variational.Quasivariational.penalizedOp`. -/
@[grind =]
theorem penalizedOp_apply (A G : X → X) (lam : ℝ) (u : X) :
    penalizedOp A G lam u = A u + (1 / lam) • G u := by rfl

/-- `IsPenaltyOperatorFor K KStar G` states that `G : X → X` is a monotone globally Lipschitz
penalty operator for the constraint pair `(K, KStar)`:
1. `G` is monotone on `X`;
2. `G` is globally `L_G`-Lipschitz on `X` for some `0 < L_G`;
3. `inner ℝ (G u) (v - u) ≤ 0` for all `u ∈ K` and `v ∈ KStar`;
4. any `u ∈ K` satisfying `∀ v ∈ KStar, inner ℝ (G u) (v - u) = 0` belongs to `KStar`. -/
def IsPenaltyOperatorFor (K KStar : Set X) (G : X → X) : Prop :=
  (∀ u v : X, 0 ≤ inner ℝ (G u - G v) (u - v)) ∧
    (∃ L_G : ℝ, 0 < L_G ∧ ∀ u v : X, ‖G u - G v‖ ≤ L_G * ‖u - v‖) ∧
    (∀ u ∈ K, ∀ v ∈ KStar, inner ℝ (G u) (v - u) ≤ 0) ∧
    (∀ u ∈ K, (∀ v ∈ KStar, inner ℝ (G u) (v - u) = 0) → u ∈ KStar)

/-- Definitional equality for `PaperLib.Variational.Quasivariational.IsPenaltyOperatorFor`. -/
theorem isPenaltyOperatorFor_def (K KStar : Set X) (G : X → X) :
    IsPenaltyOperatorFor K KStar G =
      ((∀ u v : X, 0 ≤ inner ℝ (G u - G v) (u - v)) ∧
        (∃ L_G : ℝ, 0 < L_G ∧ ∀ u v : X, ‖G u - G v‖ ≤ L_G * ‖u - v‖) ∧
        (∀ u ∈ K, ∀ v ∈ KStar, inner ℝ (G u) (v - u) ≤ 0) ∧
        (∀ u ∈ K, (∀ v ∈ KStar, inner ℝ (G u) (v - u) = 0) → u ∈ KStar)) := by rfl

/-- Equivalence characterization of `PaperLib.Variational.Quasivariational.IsPenaltyOperatorFor`. -/
theorem isPenaltyOperatorFor_iff {K KStar : Set X} {G : X → X} :
    IsPenaltyOperatorFor K KStar G ↔
      (∀ u v : X, 0 ≤ inner ℝ (G u - G v) (u - v)) ∧
        (∃ L_G : ℝ, 0 < L_G ∧ ∀ u v : X, ‖G u - G v‖ ≤ L_G * ‖u - v‖) ∧
        (∀ u ∈ K, ∀ v ∈ KStar, inner ℝ (G u) (v - u) ≤ 0) ∧
        (∀ u ∈ K, (∀ v ∈ KStar, inner ℝ (G u) (v - u) = 0) → u ∈ KStar) := by rfl

end PenaltyDefs

section PenaltyHelpers

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private lemma tendsto_apply_of_tendsto_weak {w : ℕ → X} {x : X}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ X (w k)) atTop (𝓝 (toWeakSpace ℝ X x)))
    (ℓ : X →L[ℝ] ℝ) : Tendsto (fun k ↦ ℓ (w k)) atTop (𝓝 (ℓ x)) := by
  have hcont : Continuous (fun z : WeakSpace ℝ X ↦ ℓ ((toWeakSpace ℝ X).symm z)) :=
    LinearMap.IsWeak.continuous_eval (WeakBilin.pairing (topDualPairing ℝ X).flip) ℓ
  simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using
    (hcont.tendsto (toWeakSpace ℝ X x)).comp hw

private lemma tendsto_inner_of_tendsto_weak {w : ℕ → X} {x : X}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ X (w k)) atTop (𝓝 (toWeakSpace ℝ X x))) (y : X) :
    Tendsto (fun k ↦ inner ℝ y (w k)) atTop (𝓝 (inner ℝ y x)) := by
  simpa only [innerSL_apply_apply] using tendsto_apply_of_tendsto_weak hw (innerSL ℝ y)

omit [InnerProductSpace ℝ X] in
private lemma exists_norm_bound_of_tendsto {fSeq : ℕ → X} {f : X}
    (hf : Tendsto fSeq atTop (𝓝 f)) : ∃ Fmax : ℝ, 0 ≤ Fmax ∧ ∀ n : ℕ, ‖fSeq n‖ ≤ Fmax := by
  obtain ⟨Nf, hNf⟩ := Metric.tendsto_atTop.mp hf 1 zero_lt_one
  refine ⟨‖f‖ + 1 + ∑ i ∈ Finset.range Nf, ‖fSeq i‖, ?_, fun n ↦ ?_⟩
  · have hsum : 0 ≤ ∑ i ∈ Finset.range Nf, ‖fSeq i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith [norm_nonneg f]
  · have hsum : 0 ≤ ∑ i ∈ Finset.range Nf, ‖fSeq i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    by_cases hn : Nf ≤ n
    · have h1 : ‖fSeq n - f‖ < 1 := by simpa [dist_eq_norm] using hNf n hn
      have h2 : ‖fSeq n‖ ≤ ‖f‖ + ‖fSeq n - f‖ := by
        simpa [sub_add_cancel] using norm_add_le f (fSeq n - f)
      linarith
    · have hle_sum : ‖fSeq n‖ ≤ ∑ i ∈ Finset.range Nf, ‖fSeq i‖ :=
        Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_of_not_ge hn))
      linarith [norm_nonneg f]

private lemma penalized_uSeq_norm_bound {K KStar : Set X} (hsub : KStar ⊆ K) {A G : X → X}
    {m α Fmax : ℝ} (hA_mono : ∀ u v : X, m * ‖u - v‖ ^ 2 ≤ inner ℝ (A u - A v) (u - v))
    {j : X → X → ℝ} (hj_conv : ∀ η : X, ConvexOn ℝ Set.univ (j η))
    (hj_lsc : ∀ η : X, LowerSemicontinuous (j η))
    (hj_lip : ∀ η₁ η₂ v₁ v₂ : X,
      j η₁ v₂ - j η₁ v₁ + j η₂ v₁ - j η₂ v₂ ≤ α * ‖η₁ - η₂‖ * ‖v₁ - v₂‖)
    (hsmall : α < m) (hG_nonpos : ∀ u ∈ K, ∀ v ∈ KStar, inner ℝ (G u) (v - u) ≤ 0)
    {lam : ℕ → ℝ} (hlam_pos : ∀ n : ℕ, 0 < lam n)
    {fSeq : ℕ → X} (hf_le : ∀ n : ℕ, ‖fSeq n‖ ≤ Fmax) {f uStar : X}
    (huStar : IsQuasivariationalSol KStar A j f uStar) {uSeq : ℕ → X}
    (huSeq : ∀ n : ℕ, IsQuasivariationalSol K (penalizedOp A G (lam n)) j (fSeq n) (uSeq n)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n : ℕ, ‖uSeq n‖ ≤ R := by
  obtain ⟨ℓ₀, c₀, hℓ₀_le, hℓ₀_eq⟩ :=
    exists_affine_minorant_of_convexOn (hj_conv uStar) (hj_lsc uStar) uStar
      (sub_one_lt (j uStar uStar))
  set δ := m - α
  have hδ : 0 < δ := sub_pos.mpr hsmall
  set B := ‖A uStar‖ + Fmax + ‖ℓ₀‖
  have hB_nonneg : 0 ≤ B := add_nonneg (add_nonneg (norm_nonneg _)
    ((norm_nonneg (fSeq 0)).trans (hf_le 0))) (norm_nonneg _)
  refine ⟨‖uStar‖ + (B + 1) / δ + 1,
    add_nonneg (add_nonneg (norm_nonneg _) (div_nonneg (by linarith) hδ.le)) zero_le_one,
    fun n ↦ ?_⟩
  have htest := (huSeq n).inner_le (hsub huStar.mem)
  rw [penalizedOp_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real] at htest
  have hpen_le : (1 / lam n) * inner ℝ (G (uSeq n)) (uStar - uSeq n) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr (hlam_pos n).le)
      (hG_nonpos (uSeq n) (huSeq n).mem uStar huStar.mem)
  have hA_id :
      inner ℝ (A (uSeq n)) (uStar - uSeq n) - inner ℝ (fSeq n) (uStar - uSeq n) =
        inner ℝ (A uStar - fSeq n) (uStar - uSeq n) -
          inner ℝ (A (uSeq n) - A uStar) (uSeq n - uStar) := by
    rw [show uStar - uSeq n = -(uSeq n - uStar) from (neg_sub _ _).symm]
    simp only [inner_neg_right, inner_sub_left]; ring
  have hlip : j (uSeq n) uStar - j (uSeq n) (uSeq n) + j uStar (uSeq n) - j uStar uStar ≤
      α * ‖uSeq n - uStar‖ ^ 2 := by
    simpa only [sq, mul_assoc] using hj_lip (uSeq n) uStar (uSeq n) uStar
  have hminor : j uStar uStar - j uStar (uSeq n) ≤ 1 + ‖ℓ₀‖ * ‖uSeq n - uStar‖ := by
    have h2 : ℓ₀ uStar - ℓ₀ (uSeq n) ≤ ‖ℓ₀‖ * ‖uSeq n - uStar‖ := by
      rw [← map_sub, norm_sub_rev (uSeq n) uStar]
      exact (le_abs_self _).trans (ℓ₀.le_opNorm _)
    linarith [hℓ₀_le (uSeq n)]
  have hcs : inner ℝ (A uStar - fSeq n) (uStar - uSeq n) ≤
      (‖A uStar‖ + Fmax) * ‖uSeq n - uStar‖ :=
    (real_inner_le_norm _ _).trans <| by
      rw [norm_sub_rev uStar (uSeq n)]
      exact mul_le_mul_of_nonneg_right
        ((norm_sub_le _ _).trans (add_le_add le_rfl (hf_le n))) (norm_nonneg _)
  have hquad : δ * ‖uSeq n - uStar‖ ^ 2 ≤ B * ‖uSeq n - uStar‖ + 1 := by
    change (m - α) * ‖uSeq n - uStar‖ ^ 2 ≤ (‖A uStar‖ + Fmax + ‖ℓ₀‖) * ‖uSeq n - uStar‖ + 1
    linarith [hA_mono (uSeq n) uStar]
  have hdiff_le : ‖uSeq n - uStar‖ ≤ (B + 1) / δ + 1 := by
    by_cases hle1 : ‖uSeq n - uStar‖ ≤ 1
    · linarith [div_nonneg (by linarith : 0 ≤ B + 1) hδ.le]
    · replace hle1 : 1 < ‖uSeq n - uStar‖ := lt_of_not_ge hle1
      have hlin : δ * ‖uSeq n - uStar‖ ^ 2 ≤ (B + 1) * ‖uSeq n - uStar‖ := by linarith
      linarith [(le_div_iff₀' hδ).mpr (by nlinarith [hlin] : δ * ‖uSeq n - uStar‖ ≤ B + 1)]
  have htri : ‖uSeq n‖ ≤ ‖uStar‖ + ‖uSeq n - uStar‖ := by
    simpa [add_sub_cancel] using norm_add_le uStar (uSeq n - uStar)
  linarith

private lemma penalized_inner_G_eventually_lt {K : Set X} {A G : X → X} {M α Fmax R : ℝ}
    (hA_lip : ∀ u v : X, ‖A u - A v‖ ≤ M * ‖u - v‖)
    {j : X → X → ℝ} (hj_conv : ∀ η : X, ConvexOn ℝ Set.univ (j η))
    (hj_lsc : ∀ η : X, LowerSemicontinuous (j η))
    (hj_lip : ∀ η₁ η₂ v₁ v₂ : X,
      j η₁ v₂ - j η₁ v₁ + j η₂ v₁ - j η₂ v₂ ≤ α * ‖η₁ - η₂‖ * ‖v₁ - v₂‖)
    {lam : ℕ → ℝ} (hlam_pos : ∀ n : ℕ, 0 < lam n) (hlam_zero : Tendsto lam atTop (𝓝 0))
    {fSeq : ℕ → X} (hf_le : ∀ n : ℕ, ‖fSeq n‖ ≤ Fmax) (uStar : X)
    {uSeq : ℕ → X} (huSeq_norm : ∀ n : ℕ, ‖uSeq n‖ ≤ R)
    (huSeq : ∀ n : ℕ, IsQuasivariationalSol K (penalizedOp A G (lam n)) j (fSeq n) (uSeq n))
    {v : X} (hv : v ∈ K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, inner ℝ (G (uSeq n)) (uSeq n - v) < ε := by
  have hR_nonneg : 0 ≤ R := (norm_nonneg (uSeq 0)).trans (huSeq_norm 0)
  have hF_nonneg : 0 ≤ Fmax := (norm_nonneg (fSeq 0)).trans (hf_le 0)
  obtain ⟨ℓ₀, c₀, hℓ₀_le, -⟩ :=
    exists_affine_minorant_of_convexOn (hj_conv uStar) (hj_lsc uStar) uStar
      (sub_one_lt (j uStar uStar))
  set Cv := (‖A 0‖ + |M| * R + Fmax) * (‖v‖ + R) + |j uStar v| + ‖ℓ₀‖ * R + |c₀| +
    |α| * (R + ‖uStar‖) * (R + ‖v‖) + 1
  have hbound_n (n : ℕ) : inner ℝ (G (uSeq n)) (uSeq n - v) ≤ lam n * Cv := by
    have htest := (huSeq n).inner_le hv
    rw [penalizedOp_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      show inner ℝ (G (uSeq n)) (v - uSeq n) = -inner ℝ (G (uSeq n)) (uSeq n - v) by
        rw [← inner_neg_right, neg_sub]] at htest
    have hdiv_le : (1 / lam n) * inner ℝ (G (uSeq n)) (uSeq n - v) ≤
        inner ℝ (A (uSeq n) - fSeq n) (v - uSeq n) + (j (uSeq n) v - j (uSeq n) (uSeq n)) := by
      rw [inner_sub_left]; linarith
    have hAn : ‖A (uSeq n)‖ ≤ ‖A 0‖ + |M| * R := by
      have h1 : ‖A (uSeq n)‖ ≤ ‖A 0‖ + ‖A (uSeq n) - A 0‖ := by
        simpa [add_sub_cancel] using norm_add_le (A 0) (A (uSeq n) - A 0)
      have h2 : ‖A (uSeq n) - A 0‖ ≤ |M| * R := (hA_lip (uSeq n) 0).trans <| by
        rw [sub_zero]
        exact (mul_le_mul_of_nonneg_right (le_abs_self M) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (huSeq_norm n) (abs_nonneg M))
      linarith
    have hterm1 : inner ℝ (A (uSeq n) - fSeq n) (v - uSeq n) ≤
        (‖A 0‖ + |M| * R + Fmax) * (‖v‖ + R) :=
      (real_inner_le_norm _ _).trans <|
        mul_le_mul ((norm_sub_le _ _).trans (add_le_add hAn (hf_le n)))
          ((norm_sub_le _ _).trans (add_le_add le_rfl (huSeq_norm n)))
          (norm_nonneg _) (by positivity)
    have hterm2 : j (uSeq n) v - j (uSeq n) (uSeq n) ≤
        |j uStar v| + ‖ℓ₀‖ * R + |c₀| + |α| * (R + ‖uStar‖) * (R + ‖v‖) := by
      have hℓ_bound : -ℓ₀ (uSeq n) - c₀ ≤ ‖ℓ₀‖ * R + |c₀| := by
        have h1 : -ℓ₀ (uSeq n) ≤ ‖ℓ₀‖ * R := (neg_le_abs _).trans ((ℓ₀.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (huSeq_norm n) (norm_nonneg _)))
        linarith [neg_le_abs c₀]
      have hα_bound : α * ‖uSeq n - uStar‖ * ‖uSeq n - v‖ ≤
          |α| * (R + ‖uStar‖) * (R + ‖v‖) := by
        calc α * ‖uSeq n - uStar‖ * ‖uSeq n - v‖
            ≤ |α| * ‖uSeq n - uStar‖ * ‖uSeq n - v‖ := by
              rw [mul_assoc, mul_assoc]
              exact mul_le_mul_of_nonneg_right (le_abs_self α) (by positivity)
          _ ≤ |α| * (R + ‖uStar‖) * (R + ‖v‖) := by
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul
              ((norm_sub_le _ _).trans (add_le_add (huSeq_norm n) le_rfl))
              ((norm_sub_le _ _).trans (add_le_add (huSeq_norm n) le_rfl))
              (norm_nonneg _) (by positivity)) (abs_nonneg α)
      linarith [hj_lip (uSeq n) uStar (uSeq n) v, hℓ₀_le (uSeq n), le_abs_self (j uStar v)]
    have hsum_le : (1 / lam n) * inner ℝ (G (uSeq n)) (uSeq n - v) ≤ Cv := by
      change (1 / lam n) * inner ℝ (G (uSeq n)) (uSeq n - v) ≤
        (‖A 0‖ + |M| * R + Fmax) * (‖v‖ + R) + |j uStar v| + ‖ℓ₀‖ * R + |c₀| +
          |α| * (R + ‖uStar‖) * (R + ‖v‖) + 1
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_le (hlam_pos n).le
    rwa [← mul_assoc, mul_one_div_cancel (hlam_pos n).ne', one_mul] at hmul
  filter_upwards [(by simpa using hlam_zero.mul_const Cv :
    Tendsto (fun n ↦ lam n * Cv) atTop (𝓝 0)).eventually (gt_mem_nhds hε)] with n hn
  exact (hbound_n n).trans_lt hn

private lemma penalized_weak_limit_mem_KStar {K KStar : Set X} (hK_conv : Convex ℝ K)
    (hsub : KStar ⊆ K) {G : X → X} (hG_mono : ∀ u v : X, 0 ≤ inner ℝ (G u - G v) (u - v))
    {L_G : ℝ} (hL_G : 0 < L_G) (hG_lip : ∀ u v : X, ‖G u - G v‖ ≤ L_G * ‖u - v‖)
    (hG_nonpos : ∀ u ∈ K, ∀ v ∈ KStar, inner ℝ (G u) (v - u) ≤ 0)
    (hG_mem : ∀ u ∈ K, (∀ v ∈ KStar, inner ℝ (G u) (v - u) = 0) → u ∈ KStar)
    {uSeq : ℕ → X} {ψ : ℕ → ℕ} (hψ_strict : StrictMono ψ) {uTilde : X}
    (huTilde_K : uTilde ∈ K)
    (hw_weak : Tendsto (fun k ↦ toWeakSpace ℝ X (uSeq (ψ k))) atTop (𝓝 (toWeakSpace ℝ X uTilde)))
    (hpen_upper : ∀ v ∈ K, ∀ {ε : ℝ}, 0 < ε →
      ∀ᶠ n in atTop, inner ℝ (G (uSeq n)) (uSeq n - v) < ε) :
    uTilde ∈ KStar := by
  refine hG_mem uTilde huTilde_K fun v hv ↦ ?_
  have hstep_t (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
      inner ℝ (G ((1 - t) • uTilde + t • v)) (uTilde - v) ≤ 0 := by
    set zt := (1 - t) • uTilde + t • v
    have hzt_K : zt ∈ K :=
      hK_conv huTilde_K (hsub hv) (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    have hzt_lim : Tendsto (fun k ↦ inner ℝ (G zt) (uSeq (ψ k) - zt)) atTop
        (𝓝 (inner ℝ (G zt) (uTilde - zt))) := by
      simpa only [inner_sub_right] using
        (tendsto_inner_of_tendsto_weak hw_weak (G zt)).sub_const (inner ℝ (G zt) zt)
    have hzt_nonpos : inner ℝ (G zt) (uTilde - zt) ≤ 0 := by
      by_contra hpos
      replace hpos : 0 < inner ℝ (G zt) (uTilde - zt) := lt_of_not_ge hpos
      obtain ⟨k, hk1, hk2⟩ := ((hzt_lim.eventually (lt_mem_nhds (half_lt_self hpos))).and
        (hψ_strict.tendsto_atTop.eventually (hpen_upper zt hzt_K (half_pos hpos)))).exists
      have hm0 := hG_mono (uSeq (ψ k)) zt
      rw [inner_sub_left] at hm0; linarith
    rw [show uTilde - zt = t • (uTilde - v) by dsimp [zt]; module, inner_smul_right] at hzt_nonpos
    exact nonpos_of_mul_nonpos_right hzt_nonpos ht0
  let tSeq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  have ht_zero : Tendsto tSeq atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
      change (1 : ℝ) / ((↑(k + 1) : ℝ) + 1) = 1 / ((k : ℝ) + 2); push_cast; ring
  have hz_lim : Tendsto (fun k ↦ (1 - tSeq k) • uTilde + tSeq k • v) atTop (𝓝 uTilde) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub ht_zero).smul_const uTilde).add
      (ht_zero.smul_const v)
  have hG_cont : Continuous G :=
    (LipschitzWith.of_dist_le_mul (K := ⟨L_G, hL_G.le⟩) fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact hG_lip x y).continuous
  have hinner_lim :
      Tendsto (fun k ↦ inner ℝ (G ((1 - tSeq k) • uTilde + tSeq k • v)) (uTilde - v))
        atTop (𝓝 (inner ℝ (G uTilde) (uTilde - v))) :=
    ((Continuous.inner (hG_cont.comp continuous_id) continuous_const).tendsto uTilde).comp hz_lim
  have hlim_nonpos : inner ℝ (G uTilde) (uTilde - v) ≤ 0 :=
    le_of_tendsto hinner_lim <| Eventually.of_forall fun k ↦ by
      have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      exact hstep_t (tSeq k) (one_div_pos.mpr hk_pos) ((div_lt_one hk_pos).mpr (by linarith))
  have hrev : inner ℝ (G uTilde) (uTilde - v) = -inner ℝ (G uTilde) (v - uTilde) := by
    rw [← inner_neg_right, neg_sub]
  linarith [hG_nonpos uTilde huTilde_K v hv]

private lemma penalized_subseq_tendsto_norm {K KStar : Set X} (hsub : KStar ⊆ K) {A G : X → X}
    {m α R : ℝ} (hA_mono : ∀ u v : X, m * ‖u - v‖ ^ 2 ≤ inner ℝ (A u - A v) (u - v))
    {j : X → X → ℝ} (hj_conv : ∀ η : X, ConvexOn ℝ Set.univ (j η))
    (hj_lsc : ∀ η : X, LowerSemicontinuous (j η))
    (hj_lip : ∀ η₁ η₂ v₁ v₂ : X,
      j η₁ v₂ - j η₁ v₁ + j η₂ v₁ - j η₂ v₂ ≤ α * ‖η₁ - η₂‖ * ‖v₁ - v₂‖)
    (hsmall : α < m) (hG_nonpos : ∀ u ∈ K, ∀ v ∈ KStar, inner ℝ (G u) (v - u) ≤ 0)
    {lam : ℕ → ℝ} (hlam_pos : ∀ n : ℕ, 0 < lam n) {fSeq : ℕ → X} {f : X}
    (hf : Tendsto fSeq atTop (𝓝 f)) {uSeq : ℕ → X} (huSeq_norm : ∀ n : ℕ, ‖uSeq n‖ ≤ R)
    (huSeq : ∀ n : ℕ, IsQuasivariationalSol K (penalizedOp A G (lam n)) j (fSeq n) (uSeq n))
    {ψ : ℕ → ℕ} (hψ_strict : StrictMono ψ) {uTilde : X} (huTilde_KS : uTilde ∈ KStar)
    (hw_weak : Tendsto (fun k ↦ toWeakSpace ℝ X (uSeq (ψ k))) atTop (𝓝 (toWeakSpace ℝ X uTilde))) :
    Tendsto (fun k ↦ uSeq (ψ k)) atTop (𝓝 uTilde) := by
  set δ := m - α
  have hδ : 0 < δ := sub_pos.mpr hsmall
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  simp only [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
  obtain ⟨ℓ₁, c₁, hℓ₁_le, hℓ₁_eq⟩ :=
    exists_affine_minorant_of_convexOn (hj_conv uTilde) (hj_lsc uTilde) uTilde
      (sub_lt_self (j uTilde uTilde) (by positivity : 0 < δ * ε ^ 2 / 4))
  have h1_lim : Tendsto (fun k ↦ inner ℝ (A uTilde - f) (uTilde - uSeq (ψ k))) atTop (𝓝 0) := by
    simpa only [sub_self, inner_sub_right] using
      (tendsto_const_nhds (x := inner ℝ (A uTilde - f) uTilde)).sub
        (tendsto_inner_of_tendsto_weak hw_weak (A uTilde - f))
  have h2_lim : Tendsto (fun k ↦ ‖f - fSeq (ψ k)‖ * (‖uTilde‖ + R)) atTop (𝓝 0) := by
    have hf_sub : Tendsto (fun k ↦ ‖f - fSeq (ψ k)‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, norm_sub_rev] using
        (tendsto_iff_norm_sub_tendsto_zero.mp hf).comp hψ_strict.tendsto_atTop
    simpa using hf_sub.mul_const (‖uTilde‖ + R)
  have h3_lim : Tendsto (fun k ↦ ℓ₁ (uTilde - uSeq (ψ k))) atTop (𝓝 0) := by
    simpa only [sub_self, map_sub] using
      (tendsto_const_nhds (x := ℓ₁ uTilde)).sub (tendsto_apply_of_tendsto_weak hw_weak ℓ₁)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    (((h1_lim.eventually (gt_mem_nhds (by positivity : 0 < δ * ε ^ 2 / 4))).and
      (h2_lim.eventually (gt_mem_nhds (by positivity : 0 < δ * ε ^ 2 / 4)))).and
      (h3_lim.eventually (gt_mem_nhds (by positivity : 0 < δ * ε ^ 2 / 4))))
  refine ⟨K₀, fun k hk ↦ ?_⟩
  obtain ⟨⟨hk1, hk2⟩, hk3⟩ := hK₀ k hk
  have htest := (huSeq (ψ k)).inner_le (hsub huTilde_KS)
  rw [penalizedOp_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real] at htest
  have hpen_le : (1 / lam (ψ k)) * inner ℝ (G (uSeq (ψ k))) (uTilde - uSeq (ψ k)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr (hlam_pos (ψ k)).le)
      (hG_nonpos (uSeq (ψ k)) (huSeq (ψ k)).mem uTilde huTilde_KS)
  have hA_id :
      inner ℝ (A (uSeq (ψ k))) (uTilde - uSeq (ψ k)) -
          inner ℝ (fSeq (ψ k)) (uTilde - uSeq (ψ k)) =
        inner ℝ (A uTilde - f) (uTilde - uSeq (ψ k)) +
          inner ℝ (f - fSeq (ψ k)) (uTilde - uSeq (ψ k)) -
          inner ℝ (A (uSeq (ψ k)) - A uTilde) (uSeq (ψ k) - uTilde) := by
    rw [show uTilde - uSeq (ψ k) = -(uSeq (ψ k) - uTilde) from (neg_sub _ _).symm]
    simp only [inner_neg_right, inner_sub_left]; ring
  have hcs_f : inner ℝ (f - fSeq (ψ k)) (uTilde - uSeq (ψ k)) ≤ ‖f - fSeq (ψ k)‖ * (‖uTilde‖ + R) :=
    (real_inner_le_norm _ _).trans <| mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add le_rfl (huSeq_norm (ψ k)))) (norm_nonneg _)
  have hlip :
      j (uSeq (ψ k)) uTilde - j (uSeq (ψ k)) (uSeq (ψ k)) + j uTilde (uSeq (ψ k)) -
          j uTilde uTilde ≤ α * ‖uSeq (ψ k) - uTilde‖ ^ 2 := by
    simpa only [sq, mul_assoc] using hj_lip (uSeq (ψ k)) uTilde (uSeq (ψ k)) uTilde
  have hminor :
      j uTilde uTilde - j uTilde (uSeq (ψ k)) ≤ ℓ₁ (uTilde - uSeq (ψ k)) + δ * ε ^ 2 / 4 := by
    rw [map_sub]; linarith [hℓ₁_le (uSeq (ψ k))]
  have hprod_lt : δ * ‖uSeq (ψ k) - uTilde‖ ^ 2 < δ * ε ^ 2 := by
    change (m - α) * ‖uSeq (ψ k) - uTilde‖ ^ 2 < δ * ε ^ 2
    linarith [hA_mono (uSeq (ψ k)) uTilde]
  have hnorm_sq_lt : ‖uSeq (ψ k) - uTilde‖ ^ 2 < ε ^ 2 := lt_of_mul_lt_mul_left hprod_lt hδ.le
  nlinarith [norm_nonneg (uSeq (ψ k) - uTilde)]

private lemma penalized_limit_isQuasivariationalSol {K KStar : Set X} (hsub : KStar ⊆ K)
    {A G : X → X} {M α : ℝ} (hA_lip : ∀ u v : X, ‖A u - A v‖ ≤ M * ‖u - v‖)
    {j : X → X → ℝ} (hj_lsc : ∀ η : X, LowerSemicontinuous (j η))
    (hj_lip : ∀ η₁ η₂ v₁ v₂ : X,
      j η₁ v₂ - j η₁ v₁ + j η₂ v₁ - j η₂ v₂ ≤ α * ‖η₁ - η₂‖ * ‖v₁ - v₂‖)
    (hG_nonpos : ∀ u ∈ K, ∀ v ∈ KStar, inner ℝ (G u) (v - u) ≤ 0)
    {lam : ℕ → ℝ} (hlam_pos : ∀ n : ℕ, 0 < lam n) {fSeq : ℕ → X} {f : X}
    (hf : Tendsto fSeq atTop (𝓝 f)) {uSeq : ℕ → X}
    (huSeq : ∀ n : ℕ, IsQuasivariationalSol K (penalizedOp A G (lam n)) j (fSeq n) (uSeq n))
    {ψ : ℕ → ℕ} (hψ_strict : StrictMono ψ) {uTilde : X} (huTilde_KS : uTilde ∈ KStar)
    (hw_norm : Tendsto (fun k ↦ uSeq (ψ k)) atTop (𝓝 uTilde)) :
    IsQuasivariationalSol KStar A j f uTilde := by
  refine ⟨huTilde_KS, fun v hv ↦ ?_⟩
  have hAw_lim : Tendsto (fun k ↦ A (uSeq (ψ k))) atTop (𝓝 (A uTilde)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm0 : Tendsto (fun k ↦ |M| * ‖uSeq (ψ k) - uTilde‖) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hw_norm).const_mul |M|
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hA_lip (uSeq (ψ k)) uTilde).trans
      (mul_le_mul_of_nonneg_right (le_abs_self M) (norm_nonneg _))) hnorm0
  let b : ℕ → ℝ := fun k ↦
    inner ℝ (A (uSeq (ψ k)) - fSeq (ψ k)) (v - uSeq (ψ k)) + j uTilde v +
      |α| * ‖uSeq (ψ k) - uTilde‖ * ‖uSeq (ψ k) - v‖
  have hb_lim : Tendsto b atTop (𝓝 (inner ℝ (A uTilde - f) (v - uTilde) + j uTilde v)) := by
    have h1 : Tendsto (fun k ↦ inner ℝ (A (uSeq (ψ k)) - fSeq (ψ k)) (v - uSeq (ψ k))) atTop
        (𝓝 (inner ℝ (A uTilde - f) (v - uTilde))) :=
      (hAw_lim.sub (hf.comp hψ_strict.tendsto_atTop)).inner (tendsto_const_nhds.sub hw_norm)
    have h2 : Tendsto (fun k ↦ |α| * ‖uSeq (ψ k) - uTilde‖ * ‖uSeq (ψ k) - v‖) atTop (𝓝 0) := by
      simpa using (((tendsto_iff_norm_sub_tendsto_zero.mp hw_norm).const_mul |α|).mul
        (hw_norm.sub_const v).norm)
    simpa [b] using (h1.add_const (j uTilde v)).add h2
  have hle_b (k : ℕ) : j uTilde (uSeq (ψ k)) ≤ b k := by
    have htest := (huSeq (ψ k)).inner_le (hsub hv)
    rw [penalizedOp_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real] at htest
    have hpen_le : (1 / lam (ψ k)) * inner ℝ (G (uSeq (ψ k))) (v - uSeq (ψ k)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr (hlam_pos (ψ k)).le)
        (hG_nonpos (uSeq (ψ k)) (huSeq (ψ k)).mem v hv)
    have hα_abs :
        α * ‖uSeq (ψ k) - uTilde‖ * ‖uSeq (ψ k) - v‖ ≤
          |α| * ‖uSeq (ψ k) - uTilde‖ * ‖uSeq (ψ k) - v‖ := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self α) (by positivity)
    dsimp [b]; rw [inner_sub_left]
    linarith [hj_lip (uSeq (ψ k)) uTilde (uSeq (ψ k)) v]
  have hlim_le := le_of_tendsto_of_lowerSemicontinuous (hj_lsc uTilde) hw_norm hb_lim hle_b
  rw [inner_sub_left] at hlim_le; linarith

end PenaltyHelpers

/-! ### 2. Sofonea–Tarzia convergence and double-projection penalty operator -/

section PenaltyConvergence

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

private lemma exists_tendsto_subseq_weak_of_norm_le {u : ℕ → X} {R : ℝ}
    (hR : ∀ n : ℕ, ‖u n‖ ≤ R) :
    ∃ x : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ X (u (φ n))) atTop (𝓝 (toWeakSpace ℝ X x)) := by
  have hbdd : Bornology.IsBounded (Set.range u) :=
    isBounded_iff_forall_norm_le.mpr ⟨R, by rintro _ ⟨n, rfl⟩; exact hR n⟩
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace (𝕜 := ℝ) (E := X)
  exact TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
    (TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hbdd) fun n ↦ mem_range_self n

/-- Unique solvability of the penalized elliptic quasivariational inequality for any penalty
parameter `0 < lam` when `G` is monotone and globally Lipschitz. -/
theorem existsUnique_isQuasivariationalSol_penalized (K : Set X) (hne : K.Nonempty)
    (hcl : IsClosed K) (hconv : Convex ℝ K) {A G : X → X} {m M L_G : ℝ} (hm : 0 < m)
    (hA_mono : ∀ u v : X, m * ‖u - v‖ ^ 2 ≤ inner ℝ (A u - A v) (u - v))
    (hM : 0 < M) (hA_lip : ∀ u v : X, ‖A u - A v‖ ≤ M * ‖u - v‖)
    (hG_mono : ∀ u v : X, 0 ≤ inner ℝ (G u - G v) (u - v))
    (hL_G : 0 < L_G) (hG_lip : ∀ u v : X, ‖G u - G v‖ ≤ L_G * ‖u - v‖)
    {j : X → X → ℝ} (hj_conv : ∀ η : X, ConvexOn ℝ Set.univ (j η))
    (hj_lsc : ∀ η : X, LowerSemicontinuous (j η)) {α : ℝ} (hα : 0 ≤ α)
    (hj_lip : ∀ η₁ η₂ v₁ v₂ : X,
      j η₁ v₂ - j η₁ v₁ + j η₂ v₁ - j η₂ v₂ ≤ α * ‖η₁ - η₂‖ * ‖v₁ - v₂‖)
    (hsmall : α < m) {lam : ℝ} (hlam : 0 < lam) (fn : X) :
    ∃! u : X, IsQuasivariationalSol K (penalizedOp A G lam) j fn u := by
  have hinv_pos : 0 < 1 / lam := one_div_pos.mpr hlam
  have hsub (u v : X) : penalizedOp A G lam u - penalizedOp A G lam v =
      (A u - A v) + (1 / lam) • (G u - G v) := by simp only [penalizedOp_apply, smul_sub]; abel
  refine existsUnique_isQuasivariationalSol K hne hcl hconv hm (fun u v ↦ ?_)
    (add_pos hM (mul_pos hinv_pos hL_G)) (fun u v ↦ ?_) hj_conv hj_lsc hα hj_lip hsmall fn
  · rw [hsub, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    linarith [hA_mono u v, mul_nonneg hinv_pos.le (hG_mono u v)]
  · calc ‖penalizedOp A G lam u - penalizedOp A G lam v‖
        ≤ ‖A u - A v‖ + ‖(1 / lam) • (G u - G v)‖ := by rw [hsub]; exact norm_add_le _ _
      _ = ‖A u - A v‖ + (1 / lam) * ‖G u - G v‖ := by
        rw [norm_smul, Real.norm_of_nonneg hinv_pos.le]
      _ ≤ (M + (1 / lam) * L_G) * ‖u - v‖ := by
        linarith [hA_lip u v, mul_le_mul_of_nonneg_left (hG_lip u v) hinv_pos.le]

/-- **Sofonea–Tarzia penalty convergence theorem**: as `lam n → 0⁺` and `fSeq n → f` in norm,
solutions `uSeq n` of the penalized quasivariational inequality on `K` converge strongly in `X`
to the solution `uStar` of the target quasivariational inequality on `KStar ⊆ K`. -/
theorem tendsto_isQuasivariationalSol_penalized {K KStar : Set X} (hK_cl : IsClosed K)
    (hK_conv : Convex ℝ K) (hsub : KStar ⊆ K) {A G : X → X} {m M : ℝ}
    (hA_mono : ∀ u v : X, m * ‖u - v‖ ^ 2 ≤ inner ℝ (A u - A v) (u - v))
    (hA_lip : ∀ u v : X, ‖A u - A v‖ ≤ M * ‖u - v‖)
    {j : X → X → ℝ} (hj_conv : ∀ η : X, ConvexOn ℝ Set.univ (j η))
    (hj_lsc : ∀ η : X, LowerSemicontinuous (j η)) {α : ℝ}
    (hj_lip : ∀ η₁ η₂ v₁ v₂ : X,
      j η₁ v₂ - j η₁ v₁ + j η₂ v₁ - j η₂ v₂ ≤ α * ‖η₁ - η₂‖ * ‖v₁ - v₂‖)
    (hsmall : α < m) (hG : IsPenaltyOperatorFor K KStar G)
    {lam : ℕ → ℝ} (hlam_pos : ∀ n : ℕ, 0 < lam n) (hlam_zero : Tendsto lam atTop (𝓝 0))
    {fSeq : ℕ → X} {f uStar : X} (hf : Tendsto fSeq atTop (𝓝 f))
    (huStar : IsQuasivariationalSol KStar A j f uStar) {uSeq : ℕ → X}
    (huSeq : ∀ n : ℕ, IsQuasivariationalSol K (penalizedOp A G (lam n)) j (fSeq n) (uSeq n)) :
    Tendsto uSeq atTop (𝓝 uStar) := by
  obtain ⟨hG_mono, ⟨L_G, hL_G, hG_lip⟩, hG_nonpos, hG_mem⟩ := hG
  obtain ⟨Fmax, -, hf_le⟩ := exists_norm_bound_of_tendsto hf
  obtain ⟨R, -, huSeq_norm⟩ := penalized_uSeq_norm_bound hsub hA_mono hj_conv hj_lsc hj_lip
    hsmall hG_nonpos hlam_pos hf_le huStar huSeq
  have hpen_upper (v : X) (hv : v ∈ K) {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ n in atTop, inner ℝ (G (uSeq n)) (uSeq n - v) < ε :=
    penalized_inner_G_eventually_lt hA_lip hj_conv hj_lsc hj_lip hlam_pos hlam_zero hf_le uStar
      huSeq_norm huSeq hv hε
  by_contra hnot_tendsto
  rw [Metric.tendsto_atTop] at hnot_tendsto
  push Not at hnot_tendsto
  obtain ⟨ε₀, hε₀, hbad⟩ := hnot_tendsto
  let φ : ℕ → ℕ := fun k ↦ Nat.recOn k (Classical.choose (hbad 0))
    fun _ prev ↦ Classical.choose (hbad (prev + 1))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hbad (φ k + 1))).1
  have hφ_dist (k : ℕ) : ε₀ ≤ dist (uSeq (φ k)) uStar := by
    cases k with
    | zero => exact (Classical.choose_spec (hbad 0)).2
    | succ k => exact (Classical.choose_spec (hbad (φ k + 1))).2
  obtain ⟨uTilde, τ, hτ_strict, hw_weak⟩ :=
    exists_tendsto_subseq_weak_of_norm_le (u := fun k ↦ uSeq (φ k)) (fun k ↦ huSeq_norm (φ k))
  set ψ := φ ∘ τ
  have hψ_strict : StrictMono ψ := hφ_strict.comp hτ_strict
  have hw_weak' :
      Tendsto (fun k ↦ toWeakSpace ℝ X (uSeq (ψ k))) atTop (𝓝 (toWeakSpace ℝ X uTilde)) := hw_weak
  have huTilde_K : uTilde ∈ K :=
    hK_conv.mem_of_tendsto_weak hK_cl (fun k ↦ (huSeq (ψ k)).mem) hw_weak'
  have huTilde_KS : uTilde ∈ KStar := penalized_weak_limit_mem_KStar hK_conv hsub hG_mono hL_G
    hG_lip hG_nonpos hG_mem hψ_strict huTilde_K hw_weak' hpen_upper
  have hw_norm : Tendsto (fun k ↦ uSeq (ψ k)) atTop (𝓝 uTilde) :=
    penalized_subseq_tendsto_norm hsub hA_mono hj_conv hj_lsc hj_lip hsmall hG_nonpos hlam_pos hf
      huSeq_norm huSeq hψ_strict huTilde_KS hw_weak'
  have huTilde_sol : IsQuasivariationalSol KStar A j f uTilde :=
    penalized_limit_isQuasivariationalSol hsub hA_lip hj_lsc hj_lip hG_nonpos hlam_pos hf huSeq
      hψ_strict huTilde_KS hw_norm
  have heq : uTilde = uStar :=
    huTilde_sol.eq_of_isQuasivariationalSol hA_mono hj_lip hsmall huStar
  obtain ⟨k, hk⟩ := (eventually_atTop.mpr (Metric.tendsto_atTop.mp (heq ▸ hw_norm) ε₀ hε₀)).exists
  have hge : ε₀ ≤ dist (uSeq (ψ k)) uStar := hφ_dist (τ k)
  linarith

/-- Bundled **Sofonea–Tarzia existence, uniqueness, and penalty convergence theorem**: under the
Sofonea–Matei hypotheses on `(K, KStar, A, j)` with `KStar ⊆ K`, a penalty operator `G` for
`(K, KStar)`, `0 < lam n → 0`, and `fSeq → f`, both the target solution `uStar ∈ KStar` and the
penalized solutions `uSeq n ∈ K` exist uniquely and `uSeq → uStar` strongly in `X`. -/
theorem existsUnique_and_tendsto_isQuasivariationalSol_penalized
    (K : Set X) (hK_ne : K.Nonempty) (hK_cl : IsClosed K) (hK_conv : Convex ℝ K)
    (KStar : Set X) (hKS_ne : KStar.Nonempty) (hKS_cl : IsClosed KStar) (hKS_conv : Convex ℝ KStar)
    (hsub : KStar ⊆ K) {A G : X → X} {m M : ℝ} (hm : 0 < m)
    (hA_mono : ∀ u v : X, m * ‖u - v‖ ^ 2 ≤ inner ℝ (A u - A v) (u - v))
    (hM : 0 < M) (hA_lip : ∀ u v : X, ‖A u - A v‖ ≤ M * ‖u - v‖)
    {j : X → X → ℝ} (hj_conv : ∀ η : X, ConvexOn ℝ Set.univ (j η))
    (hj_lsc : ∀ η : X, LowerSemicontinuous (j η)) {α : ℝ} (hα : 0 ≤ α)
    (hj_lip : ∀ η₁ η₂ v₁ v₂ : X,
      j η₁ v₂ - j η₁ v₁ + j η₂ v₁ - j η₂ v₂ ≤ α * ‖η₁ - η₂‖ * ‖v₁ - v₂‖)
    (hsmall : α < m) (hG : IsPenaltyOperatorFor K KStar G)
    {lam : ℕ → ℝ} (hlam_pos : ∀ n : ℕ, 0 < lam n) (hlam_zero : Tendsto lam atTop (𝓝 0))
    {fSeq : ℕ → X} {f : X} (hf : Tendsto fSeq atTop (𝓝 f)) :
    (∃! uStar : X, IsQuasivariationalSol KStar A j f uStar) ∧
      (∀ n : ℕ, ∃! u : X, IsQuasivariationalSol K (penalizedOp A G (lam n)) j (fSeq n) u) ∧
      (∀ (uStar : X) (uSeq : ℕ → X), IsQuasivariationalSol KStar A j f uStar →
        (∀ n : ℕ, IsQuasivariationalSol K (penalizedOp A G (lam n)) j (fSeq n) (uSeq n)) →
        Tendsto uSeq atTop (𝓝 uStar)) := by
  obtain ⟨L_G, hL_G, hG_lip⟩ := hG.2.1
  exact ⟨existsUnique_isQuasivariationalSol KStar hKS_ne hKS_cl hKS_conv hm hA_mono hM hA_lip
      hj_conv hj_lsc hα hj_lip hsmall f,
    fun n ↦ existsUnique_isQuasivariationalSol_penalized K hK_ne hK_cl hK_conv hm hA_mono hM
      hA_lip hG.1 hL_G hG_lip hj_conv hj_lsc hα hj_lip hsmall (hlam_pos n) (fSeq n),
    fun uStar uSeq huStar huSeq ↦
      tendsto_isQuasivariationalSol_penalized hK_cl hK_conv hsub hA_mono hA_lip hj_conv hj_lsc
        hj_lip hsmall hG hlam_pos hlam_zero hf huStar huSeq⟩

/-- Specialization of
`PaperLib.Variational.Quasivariational.existsUnique_and_tendsto_isQuasivariationalSol_penalized`
to a constant right-hand side `fSeq = fun _ ↦ f`. -/
theorem existsUnique_and_tendsto_isQuasivariationalSol_penalized_const
    (K : Set X) (hK_ne : K.Nonempty) (hK_cl : IsClosed K) (hK_conv : Convex ℝ K)
    (KStar : Set X) (hKS_ne : KStar.Nonempty) (hKS_cl : IsClosed KStar) (hKS_conv : Convex ℝ KStar)
    (hsub : KStar ⊆ K) {A G : X → X} {m M : ℝ} (hm : 0 < m)
    (hA_mono : ∀ u v : X, m * ‖u - v‖ ^ 2 ≤ inner ℝ (A u - A v) (u - v))
    (hM : 0 < M) (hA_lip : ∀ u v : X, ‖A u - A v‖ ≤ M * ‖u - v‖)
    {j : X → X → ℝ} (hj_conv : ∀ η : X, ConvexOn ℝ Set.univ (j η))
    (hj_lsc : ∀ η : X, LowerSemicontinuous (j η)) {α : ℝ} (hα : 0 ≤ α)
    (hj_lip : ∀ η₁ η₂ v₁ v₂ : X,
      j η₁ v₂ - j η₁ v₁ + j η₂ v₁ - j η₂ v₂ ≤ α * ‖η₁ - η₂‖ * ‖v₁ - v₂‖)
    (hsmall : α < m) (hG : IsPenaltyOperatorFor K KStar G)
    {lam : ℕ → ℝ} (hlam_pos : ∀ n : ℕ, 0 < lam n) (hlam_zero : Tendsto lam atTop (𝓝 0))
    (f : X) :
    (∃! uStar : X, IsQuasivariationalSol KStar A j f uStar) ∧
      (∀ n : ℕ, ∃! u : X, IsQuasivariationalSol K (penalizedOp A G (lam n)) j f u) ∧
      (∀ (uStar : X) (uSeq : ℕ → X), IsQuasivariationalSol KStar A j f uStar →
        (∀ n : ℕ, IsQuasivariationalSol K (penalizedOp A G (lam n)) j f (uSeq n)) →
        Tendsto uSeq atTop (𝓝 uStar)) :=
  existsUnique_and_tendsto_isQuasivariationalSol_penalized K hK_ne hK_cl hK_conv KStar hKS_ne
    hKS_cl hKS_conv hsub hm hA_mono hM hA_lip hj_conv hj_lsc hα hj_lip hsmall hG hlam_pos
    hlam_zero (fSeq := fun _ ↦ f) tendsto_const_nhds

/-- The **double-projection penalty operator**
`doubleProjPenalty ... x = (2 : ℝ) • x - hilbertProj KStar ... x - hilbertProj K ... x` associated
with nonempty closed convex subsets `K, KStar ⊆ X` of a real Hilbert space. -/
noncomputable def doubleProjPenalty (K : Set X) (hK_ne : K.Nonempty) (hK_cl : IsClosed K)
    (hK_conv : Convex ℝ K) (KStar : Set X) (hKS_ne : KStar.Nonempty) (hKS_cl : IsClosed KStar)
    (hKS_conv : Convex ℝ KStar) (x : X) : X :=
  (2 : ℝ) • x - hilbertProj KStar hKS_ne hKS_cl hKS_conv x - hilbertProj K hK_ne hK_cl hK_conv x

/-- Definitional equality for `PaperLib.Variational.Quasivariational.doubleProjPenalty`. -/
theorem doubleProjPenalty_def (K : Set X) (hK_ne : K.Nonempty) (hK_cl : IsClosed K)
    (hK_conv : Convex ℝ K) (KStar : Set X) (hKS_ne : KStar.Nonempty) (hKS_cl : IsClosed KStar)
    (hKS_conv : Convex ℝ KStar) :
    doubleProjPenalty K hK_ne hK_cl hK_conv KStar hKS_ne hKS_cl hKS_conv =
      fun x ↦ (2 : ℝ) • x - hilbertProj KStar hKS_ne hKS_cl hKS_conv x -
        hilbertProj K hK_ne hK_cl hK_conv x := by rfl

/-- Pointwise evaluation of `PaperLib.Variational.Quasivariational.doubleProjPenalty`. -/
@[grind =]
theorem doubleProjPenalty_apply (K : Set X) (hK_ne : K.Nonempty) (hK_cl : IsClosed K)
    (hK_conv : Convex ℝ K) (KStar : Set X) (hKS_ne : KStar.Nonempty) (hKS_cl : IsClosed KStar)
    (hKS_conv : Convex ℝ KStar) (x : X) :
    doubleProjPenalty K hK_ne hK_cl hK_conv KStar hKS_ne hKS_cl hKS_conv x =
      (2 : ℝ) • x - hilbertProj KStar hKS_ne hKS_cl hKS_conv x -
        hilbertProj K hK_ne hK_cl hK_conv x := by rfl

/-- Explicit global `2`-Lipschitz norm bound for
`PaperLib.Variational.Quasivariational.doubleProjPenalty`. -/
theorem norm_doubleProjPenalty_sub_le (K : Set X) (hK_ne : K.Nonempty) (hK_cl : IsClosed K)
    (hK_conv : Convex ℝ K) (KStar : Set X) (hKS_ne : KStar.Nonempty) (hKS_cl : IsClosed KStar)
    (hKS_conv : Convex ℝ KStar) (u v : X) :
    ‖doubleProjPenalty K hK_ne hK_cl hK_conv KStar hKS_ne hKS_cl hKS_conv u -
        doubleProjPenalty K hK_ne hK_cl hK_conv KStar hKS_ne hKS_cl hKS_conv v‖ ≤
      2 * ‖u - v‖ := by
  let PK := hilbertProj K hK_ne hK_cl hK_conv
  let PKS := hilbertProj KStar hKS_ne hKS_cl hKS_conv
  have hlip1 : ‖(u - PKS u) - (v - PKS v)‖ ≤ ‖u - v‖ :=
    le_of_sq_le_mul_of_nonneg (norm_nonneg _) (norm_nonneg _) <|
      (norm_sub_hilbertProj_sub_sq_le_inner KStar hKS_ne hKS_cl hKS_conv u v).trans
        ((real_inner_le_norm _ _).trans_eq (mul_comm _ _))
  have hlip2 : ‖(u - PK u) - (v - PK v)‖ ≤ ‖u - v‖ :=
    le_of_sq_le_mul_of_nonneg (norm_nonneg _) (norm_nonneg _) <|
      (norm_sub_hilbertProj_sub_sq_le_inner K hK_ne hK_cl hK_conv u v).trans
        ((real_inner_le_norm _ _).trans_eq (mul_comm _ _))
  have hsplit :
      doubleProjPenalty K hK_ne hK_cl hK_conv KStar hKS_ne hKS_cl hKS_conv u -
          doubleProjPenalty K hK_ne hK_cl hK_conv KStar hKS_ne hKS_cl hKS_conv v =
        ((u - PKS u) - (v - PKS v)) + ((u - PK u) - (v - PK v)) := by
    simp only [doubleProjPenalty_apply]
    change ((2 : ℝ) • u - PKS u - PK u) - ((2 : ℝ) • v - PKS v - PK v) =
      ((u - PKS u) - (v - PKS v)) + ((u - PK u) - (v - PK v))
    module
  calc ‖doubleProjPenalty K hK_ne hK_cl hK_conv KStar hKS_ne hKS_cl hKS_conv u -
          doubleProjPenalty K hK_ne hK_cl hK_conv KStar hKS_ne hKS_cl hKS_conv v‖
      ≤ ‖(u - PKS u) - (v - PKS v)‖ + ‖(u - PK u) - (v - PK v)‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ ≤ 2 * ‖u - v‖ := by linarith

/-- Global `2`-Lipschitz continuity of
`PaperLib.Variational.Quasivariational.doubleProjPenalty`. -/
theorem lipschitzWith_two_doubleProjPenalty (K : Set X) (hK_ne : K.Nonempty) (hK_cl : IsClosed K)
    (hK_conv : Convex ℝ K) (KStar : Set X) (hKS_ne : KStar.Nonempty) (hKS_cl : IsClosed KStar)
    (hKS_conv : Convex ℝ KStar) :
    LipschitzWith 2
      (doubleProjPenalty K hK_ne hK_cl hK_conv KStar hKS_ne hKS_cl hKS_conv) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    simpa only [dist_eq_norm, NNReal.coe_ofNat] using
      norm_doubleProjPenalty_sub_le K hK_ne hK_cl hK_conv KStar hKS_ne hKS_cl hKS_conv u v

/-- The double-projection operator `PaperLib.Variational.Quasivariational.doubleProjPenalty`
satisfies all four axioms of `PaperLib.Variational.Quasivariational.IsPenaltyOperatorFor K KStar`
(with Lipschitz constant `L_G = 2`). -/
theorem isPenaltyOperatorFor_doubleProjPenalty (K : Set X) (hK_ne : K.Nonempty)
    (hK_cl : IsClosed K) (hK_conv : Convex ℝ K) (KStar : Set X) (hKS_ne : KStar.Nonempty)
    (hKS_cl : IsClosed KStar) (hKS_conv : Convex ℝ KStar) :
    IsPenaltyOperatorFor K KStar
      (doubleProjPenalty K hK_ne hK_cl hK_conv KStar hKS_ne hKS_cl hKS_conv) := by
  let PK := hilbertProj K hK_ne hK_cl hK_conv
  let PKS := hilbertProj KStar hKS_ne hKS_cl hKS_conv
  let G := doubleProjPenalty K hK_ne hK_cl hK_conv KStar hKS_ne hKS_cl hKS_conv
  have hG_split (x : X) : G x = (x - PKS x) + (x - PK x) := by
    change doubleProjPenalty K hK_ne hK_cl hK_conv KStar hKS_ne hKS_cl hKS_conv x =
      (x - hilbertProj KStar hKS_ne hKS_cl hKS_conv x) + (x - hilbertProj K hK_ne hK_cl hK_conv x)
    rw [doubleProjPenalty_apply]; module
  refine ⟨fun u v ↦ ?_,
    ⟨2, zero_lt_two,
      norm_doubleProjPenalty_sub_le K hK_ne hK_cl hK_conv KStar hKS_ne hKS_cl hKS_conv⟩,
    fun u hu v hv ↦ ?_, fun u hu hzero ↦ ?_⟩
  · rw [show G u - G v = ((u - PKS u) - (v - PKS v)) + ((u - PK u) - (v - PK v)) by
      rw [hG_split u, hG_split v]; abel, inner_add_left]
    linarith [(sq_nonneg _).trans
        (norm_sub_hilbertProj_sub_sq_le_inner KStar hKS_ne hKS_cl hKS_conv u v),
      (sq_nonneg _).trans (norm_sub_hilbertProj_sub_sq_le_inner K hK_ne hK_cl hK_conv u v)]
  · have hGu : doubleProjPenalty K hK_ne hK_cl hK_conv KStar hKS_ne hKS_cl hKS_conv u =
        u - PKS u := by
      have h1 := hG_split u
      have h2 : PK u = u := hilbertProj_eq_self K hK_ne hK_cl hK_conv hu
      change doubleProjPenalty K hK_ne hK_cl hK_conv KStar hKS_ne hKS_cl hKS_conv u =
        (u - PKS u) + (u - PK u) at h1
      rw [h1, h2, sub_self, add_zero]
    rw [hGu, show v - u = (v - PKS u) - (u - PKS u) by abel, inner_sub_right,
      real_inner_self_eq_norm_sq]
    linarith [inner_sub_hilbertProj_le_zero KStar hKS_ne hKS_cl hKS_conv u hv,
      sq_nonneg ‖u - PKS u‖]
  · have hGu : doubleProjPenalty K hK_ne hK_cl hK_conv KStar hKS_ne hKS_cl hKS_conv u =
        u - PKS u := by
      have h1 := hG_split u
      have h2 : PK u = u := hilbertProj_eq_self K hK_ne hK_cl hK_conv hu
      change doubleProjPenalty K hK_ne hK_cl hK_conv KStar hKS_ne hKS_cl hKS_conv u =
        (u - PKS u) + (u - PK u) at h1
      rw [h1, h2, sub_self, add_zero]
    have hmem : PKS u ∈ KStar := hilbertProj_mem KStar hKS_ne hKS_cl hKS_conv u
    have h0 := hzero (PKS u) hmem
    rw [hGu, show PKS u - u = -(u - PKS u) from (neg_sub u (PKS u)).symm, inner_neg_right,
      real_inner_self_eq_norm_sq] at h0
    exact (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (u - PKS u)]))) ▸ hmem

end PenaltyConvergence

/-! ### 3. Sharpness counterexamples and planar Coulomb-type benchmark -/

section Benchmarks

/-- At the critical threshold `α = m = 1` on `Set.Icc (0 : ℝ) 1` with `A = id` and
`j η v = -η * v`, `u = 0` solves the quasivariational inequality for `f = 0`. -/
theorem isQuasivariationalSol_critical_threshold_zero :
    IsQuasivariationalSol (Set.Icc (0 : ℝ) 1) id (fun η v : ℝ ↦ -η * v) 0 0 :=
  ⟨⟨le_rfl, zero_le_one⟩, fun _ _ ↦ by simp⟩

/-- At the critical threshold `α = m = 1` on `Set.Icc (0 : ℝ) 1` with `A = id` and
`j η v = -η * v`, `u = 1` also solves the quasivariational inequality for `f = 0`. -/
theorem isQuasivariationalSol_critical_threshold_one :
    IsQuasivariationalSol (Set.Icc (0 : ℝ) 1) id (fun η v : ℝ ↦ -η * v) 0 1 := by
  refine ⟨⟨zero_le_one, le_rfl⟩, fun v _ ↦ ?_⟩
  simp only [id_eq, RCLike.inner_apply, conj_trivial]; linarith

/-- **Sharpness of `α < m` in the Sofonea–Matei theorem**: on `K = Set.Icc (0 : ℝ) 1` with
`A = id` (`m = M = 1`) and `j η v = -η * v` (`α = 1 = m`), all hypotheses of
`PaperLib.Variational.Quasivariational.existsUnique_isQuasivariationalSol` except `α < m` hold,
yet uniqueness fails because both `0` and `1` are solutions. -/
theorem not_existsUnique_isQuasivariationalSol_critical_threshold :
    ((Set.Icc (0 : ℝ) 1).Nonempty ∧ IsClosed (Set.Icc (0 : ℝ) 1) ∧ Convex ℝ (Set.Icc (0 : ℝ) 1)) ∧
      (∀ u v : ℝ, 1 * ‖u - v‖ ^ 2 ≤ inner ℝ (id u - id v) (u - v)) ∧
      (∀ u v : ℝ, ‖id u - id v‖ ≤ 1 * ‖u - v‖) ∧
      (∀ η : ℝ, ConvexOn ℝ Set.univ (fun v : ℝ ↦ -η * v)) ∧
      (∀ η : ℝ, LowerSemicontinuous (fun v : ℝ ↦ -η * v)) ∧
      (∀ η₁ η₂ v₁ v₂ : ℝ,
        (-η₁ * v₂) - (-η₁ * v₁) + (-η₂ * v₁) - (-η₂ * v₂) ≤ 1 * ‖η₁ - η₂‖ * ‖v₁ - v₂‖) ∧
      ¬ ∃! u : ℝ, IsQuasivariationalSol (Set.Icc (0 : ℝ) 1) id (fun η v : ℝ ↦ -η * v) 0 u := by
  refine ⟨⟨⟨0, le_rfl, zero_le_one⟩, isClosed_Icc, convex_Icc 0 1⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v; rw [id_eq, id_eq, real_inner_self_eq_norm_sq, one_mul]
  · intro u v; simp
  · intro η; refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩; simp only [smul_eq_mul]; linarith
  · intro η; exact (continuous_const.mul continuous_id).lowerSemicontinuous
  · intro η₁ η₂ v₁ v₂
    rw [show (-η₁ * v₂) - (-η₁ * v₁) + (-η₂ * v₁) - (-η₂ * v₂) = (η₁ - η₂) * (v₁ - v₂) by ring,
      one_mul, Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul]
    exact le_abs_self _
  · rintro ⟨u, -, hu_uniq⟩
    linarith [hu_uniq 0 isQuasivariationalSol_critical_threshold_zero,
      hu_uniq 1 isQuasivariationalSol_critical_threshold_one]

/-- On `KStar = (Set.univ : Set ℝ)` with `A = id`, `j = 0`, and `f = 0`, `uStar = 0` solves the
target quasivariational inequality. -/
theorem isQuasivariationalSol_const_force_offset_limit :
    IsQuasivariationalSol (Set.univ : Set ℝ) id (fun _ _ ↦ 0) 0 0 :=
  ⟨mem_univ 0, fun _ _ ↦ by simp⟩

/-- On `K = KStar = (Set.univ : Set ℝ)` with `G = doubleProjPenalty ...`, `lam n = 1 / (n + 1)`,
and constant perturbed force `fSeq n = 1`, `uSeq n = 1` solves every penalized problem. -/
theorem isQuasivariationalSol_const_force_offset_penalized (n : ℕ) :
    IsQuasivariationalSol (Set.univ : Set ℝ)
      (penalizedOp id
        (doubleProjPenalty (Set.univ : Set ℝ) univ_nonempty isClosed_univ convex_univ
          (Set.univ : Set ℝ) univ_nonempty isClosed_univ convex_univ)
        (1 / ((n : ℝ) + 1)))
      (fun _ _ ↦ 0) 1 1 := by
  refine ⟨mem_univ 1, fun v _ ↦ ?_⟩
  simp only [penalizedOp_apply, id_eq, doubleProjPenalty_apply,
    hilbertProj_eq_self _ _ _ _ (mem_univ (1 : ℝ)), sub_zero, add_zero, RCLike.inner_apply,
    conj_trivial]
  ring_nf; linarith

/-- **Sharpness of `fSeq → f` in the Sofonea–Tarzia convergence theorem**: with
`K = KStar = (Set.univ : Set ℝ)`, `A = id`, `j = 0`, `G = doubleProjPenalty ...`,
`lam n = 1 / (n + 1) → 0`, `f = 0`, and non-convergent force sequence `fSeq _ = 1`, the penalized
solutions `uSeq _ = 1` fail to converge to `uStar = 0`. -/
theorem not_tendsto_penalized_of_const_force_offset :
    IsPenaltyOperatorFor (Set.univ : Set ℝ) (Set.univ : Set ℝ)
        (doubleProjPenalty (Set.univ : Set ℝ) univ_nonempty isClosed_univ convex_univ
          (Set.univ : Set ℝ) univ_nonempty isClosed_univ convex_univ) ∧
      (∀ n : ℕ, 0 < (1 : ℝ) / ((n : ℝ) + 1)) ∧
      Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) ∧
      IsQuasivariationalSol (Set.univ : Set ℝ) id (fun _ _ ↦ 0) 0 (0 : ℝ) ∧
      (∀ n : ℕ, IsQuasivariationalSol (Set.univ : Set ℝ)
        (penalizedOp id
          (doubleProjPenalty (Set.univ : Set ℝ) univ_nonempty isClosed_univ convex_univ
            (Set.univ : Set ℝ) univ_nonempty isClosed_univ convex_univ)
          (1 / ((n : ℝ) + 1)))
        (fun _ _ ↦ 0) 1 (1 : ℝ)) ∧
      ¬ Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 (0 : ℝ)) :=
  ⟨isPenaltyOperatorFor_doubleProjPenalty _ _ _ _ _ _ _ _, fun _ ↦ by positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat, isQuasivariationalSol_const_force_offset_limit,
    isQuasivariationalSol_const_force_offset_penalized,
    fun h ↦ zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h).symm⟩

/-- State-dependent planar Coulomb-type friction functional
`planarCoulombFunctional η v = (1 / 2) * ‖η‖ * ‖v‖` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarCoulombFunctional (η v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ‖η‖ * ‖v‖

/-- Definitional equality for `PaperLib.Variational.Quasivariational.planarCoulombFunctional`. -/
theorem planarCoulombFunctional_def :
    planarCoulombFunctional =
      fun η v : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖η‖ * ‖v‖ := by rfl

/-- Pointwise evaluation of `PaperLib.Variational.Quasivariational.planarCoulombFunctional`. -/
@[grind =]
theorem planarCoulombFunctional_apply (η v : EuclideanSpace ℝ (Fin 2)) :
    planarCoulombFunctional η v = (1 / 2 : ℝ) * ‖η‖ * ‖v‖ := by rfl

/-- Convexity of `PaperLib.Variational.Quasivariational.planarCoulombFunctional η` for every
state `η`. -/
theorem convexOn_planarCoulombFunctional (η : EuclideanSpace ℝ (Fin 2)) :
    ConvexOn ℝ Set.univ (planarCoulombFunctional η) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [planarCoulombFunctional_apply, smul_eq_mul]
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
    (norm_add_le _ _).trans_eq <| by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  calc (1 / 2 : ℝ) * ‖η‖ * ‖a • x + b • y‖
      ≤ (1 / 2 : ℝ) * ‖η‖ * (a * ‖x‖ + b * ‖y‖) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = a * ((1 / 2 : ℝ) * ‖η‖ * ‖x‖) + b * ((1 / 2 : ℝ) * ‖η‖ * ‖y‖) := by ring

/-- Lower semicontinuity of `PaperLib.Variational.Quasivariational.planarCoulombFunctional η` for
every state `η`. -/
theorem lowerSemicontinuous_planarCoulombFunctional (η : EuclideanSpace ℝ (Fin 2)) :
    LowerSemicontinuous (planarCoulombFunctional η) :=
  (show Continuous (planarCoulombFunctional η) by rw [planarCoulombFunctional_def]; fun_prop
    ).lowerSemicontinuous

/-- Four-point cross-difference bound for
`PaperLib.Variational.Quasivariational.planarCoulombFunctional` with constant `α = 1 / 2`. -/
theorem planarCoulombFunctional_four_point_le (η₁ η₂ v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    planarCoulombFunctional η₁ v₂ - planarCoulombFunctional η₁ v₁ +
        planarCoulombFunctional η₂ v₁ - planarCoulombFunctional η₂ v₂ ≤
      (1 / 2 : ℝ) * ‖η₁ - η₂‖ * ‖v₁ - v₂‖ := by
  simp only [planarCoulombFunctional_apply]
  have h1 : (‖η₁‖ - ‖η₂‖) * (‖v₂‖ - ‖v₁‖) ≤ |‖η₁‖ - ‖η₂‖| * |‖v₂‖ - ‖v₁‖| :=
    abs_mul (‖η₁‖ - ‖η₂‖) (‖v₂‖ - ‖v₁‖) ▸ le_abs_self _
  have h2 : |‖η₁‖ - ‖η₂‖| * |‖v₂‖ - ‖v₁‖| ≤ ‖η₁ - η₂‖ * ‖v₁ - v₂‖ :=
    mul_le_mul (abs_norm_sub_norm_le η₁ η₂) (abs_sub_comm ‖v₂‖ ‖v₁‖ ▸ abs_norm_sub_norm_le v₁ v₂)
      (abs_nonneg _) (norm_nonneg _)
  linarith

/-- Reference unit planar force `(3 / 5, 4 / 5)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarCoulombForce : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (3 / 5 : ℝ) else (4 / 5 : ℝ)

/-- Definitional equality for `PaperLib.Variational.Quasivariational.planarCoulombForce`. -/
theorem planarCoulombForce_def :
    planarCoulombForce =
      WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (3 / 5 : ℝ) else (4 / 5 : ℝ) := by rfl

/-- Coordinate evaluation of `PaperLib.Variational.Quasivariational.planarCoulombForce`. -/
@[simp, grind =]
theorem planarCoulombForce_apply (i : Fin 2) :
    planarCoulombForce i = if i = 0 then (3 / 5 : ℝ) else (4 / 5 : ℝ) := by rfl

/-- Explicit solution `(6 / 25, 8 / 25) = (2 / 5) • planarCoulombForce` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarCoulombSol : EuclideanSpace ℝ (Fin 2) :=
  (2 / 5 : ℝ) • planarCoulombForce

/-- Definitional equality for `PaperLib.Variational.Quasivariational.planarCoulombSol`. -/
theorem planarCoulombSol_def : planarCoulombSol = (2 / 5 : ℝ) • planarCoulombForce := by rfl

/-- Coordinate evaluation of `PaperLib.Variational.Quasivariational.planarCoulombSol`. -/
@[simp, grind =]
theorem planarCoulombSol_apply (i : Fin 2) :
    planarCoulombSol i = (2 / 5 : ℝ) * planarCoulombForce i := by rfl

private lemma norm_planarCoulombForce : ‖planarCoulombForce‖ = 1 := by
  have h10 : ((1 : Fin 2) = 0) = False := eq_false (by decide)
  have hsq : ‖planarCoulombForce‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [planarCoulombForce_apply, ↓reduceIte, h10, Real.norm_eq_abs, sq_abs]
    norm_num
  nlinarith [norm_nonneg planarCoulombForce]

/-- Closed-form verification that `planarCoulombSol = (6 / 25, 8 / 25)` solves the planar
Coulomb-type quasivariational inequality on the closed unit disk
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1`. -/
theorem isQuasivariationalSol_planarCoulombSol :
    IsQuasivariationalSol (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (fun u ↦ (2 : ℝ) • u) planarCoulombFunctional planarCoulombForce planarCoulombSol := by
  have hnorm_u : ‖planarCoulombSol‖ = 2 / 5 := by
    rw [planarCoulombSol_def, norm_smul, Real.norm_of_nonneg (by positivity),
      norm_planarCoulombForce, mul_one]
  refine ⟨by rw [Metric.mem_closedBall, dist_zero_right, hnorm_u]; norm_num, fun v _ ↦ ?_⟩
  change inner ℝ planarCoulombForce (v - planarCoulombSol) ≤
    inner ℝ ((2 : ℝ) • planarCoulombSol) (v - planarCoulombSol) +
      planarCoulombFunctional planarCoulombSol v -
      planarCoulombFunctional planarCoulombSol planarCoulombSol
  rw [planarCoulombFunctional_apply, planarCoulombFunctional_apply, hnorm_u,
    show (2 : ℝ) • planarCoulombSol = (4 / 5 : ℝ) • planarCoulombForce by
      rw [planarCoulombSol_def, smul_smul]; norm_num]
  have hdiff :
      inner ℝ planarCoulombForce (v - planarCoulombSol) -
          inner ℝ ((4 / 5 : ℝ) • planarCoulombForce) (v - planarCoulombSol) =
        (1 / 5 : ℝ) * (inner ℝ planarCoulombForce v - 2 / 5) := by
    rw [inner_smul_left, RCLike.conj_to_real, planarCoulombSol_def, inner_sub_right,
      inner_smul_right, real_inner_self_eq_norm_sq, norm_planarCoulombForce]; ring
  have hcs : inner ℝ planarCoulombForce v ≤ ‖v‖ :=
    (real_inner_le_norm _ _).trans_eq (by rw [norm_planarCoulombForce, one_mul])
  linarith

/-- Concrete planar benchmark combining unique solvability and strong penalty convergence on
nested disks `Metric.closedBall 0 1 ⊆ Metric.closedBall 0 2` in `EuclideanSpace ℝ (Fin 2)` using
`PaperLib.Variational.Quasivariational.doubleProjPenalty`: every sequence of penalized solutions
for `lam n = 1 / (n + 1)` converges in Euclidean norm to `planarCoulombSol = (6 / 25, 8 / 25)`. -/
theorem existsUnique_and_tendsto_planarCoulomb_doubleProjPenalty :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
    let KStar : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let G := doubleProjPenalty K ⟨0, by simp [K]⟩ Metric.isClosed_closedBall (convex_closedBall 0 2)
      KStar ⟨0, by simp [KStar]⟩ Metric.isClosed_closedBall (convex_closedBall 0 1)
    (∃! uStar, IsQuasivariationalSol KStar (fun u ↦ (2 : ℝ) • u) planarCoulombFunctional
        planarCoulombForce uStar) ∧
      (∀ n : ℕ, ∃! u, IsQuasivariationalSol K
        (penalizedOp (fun u ↦ (2 : ℝ) • u) G (1 / ((n : ℝ) + 1)))
        planarCoulombFunctional planarCoulombForce u) ∧
      (∀ uSeq : ℕ → EuclideanSpace ℝ (Fin 2),
        (∀ n : ℕ, IsQuasivariationalSol K
          (penalizedOp (fun u ↦ (2 : ℝ) • u) G (1 / ((n : ℝ) + 1)))
          planarCoulombFunctional planarCoulombForce (uSeq n)) →
        Tendsto uSeq atTop (𝓝 planarCoulombSol)) := by
  dsimp only
  set K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
  set KStar : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  have hK_ne : K.Nonempty := ⟨0, by simp [K]⟩
  have hKS_ne : KStar.Nonempty := ⟨0, by simp [KStar]⟩
  have hsub : KStar ⊆ K := Metric.closedBall_subset_closedBall (by norm_num)
  have hA_mono (u v : EuclideanSpace ℝ (Fin 2)) :
      2 * ‖u - v‖ ^ 2 ≤ inner ℝ ((2 : ℝ) • u - (2 : ℝ) • v) (u - v) := by
    rw [← smul_sub, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  have hA_lip (u v : EuclideanSpace ℝ (Fin 2)) : ‖(2 : ℝ) • u - (2 : ℝ) • v‖ ≤ 2 * ‖u - v‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg zero_le_two]
  have hG : IsPenaltyOperatorFor K KStar
      (doubleProjPenalty K hK_ne Metric.isClosed_closedBall (convex_closedBall 0 2)
        KStar hKS_ne Metric.isClosed_closedBall (convex_closedBall 0 1)) :=
    isPenaltyOperatorFor_doubleProjPenalty K hK_ne Metric.isClosed_closedBall
      (convex_closedBall 0 2) KStar hKS_ne Metric.isClosed_closedBall (convex_closedBall 0 1)
  have hbundle := existsUnique_and_tendsto_isQuasivariationalSol_penalized_const
    K hK_ne Metric.isClosed_closedBall (convex_closedBall 0 2)
    KStar hKS_ne Metric.isClosed_closedBall (convex_closedBall 0 1) hsub
    (A := fun u ↦ (2 : ℝ) • u) (m := 2) (M := 2) zero_lt_two hA_mono zero_lt_two hA_lip
    convexOn_planarCoulombFunctional lowerSemicontinuous_planarCoulombFunctional
    (α := 1 / 2) (by positivity) planarCoulombFunctional_four_point_le (by norm_num) hG
    (lam := fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) (fun _ ↦ by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat planarCoulombForce
  exact ⟨hbundle.1, hbundle.2.1, fun uSeq huSeq ↦
    hbundle.2.2 planarCoulombSol uSeq isQuasivariationalSol_planarCoulombSol huSeq⟩

end Benchmarks

end PaperLib.Variational.Quasivariational
