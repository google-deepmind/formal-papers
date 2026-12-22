/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.FixedPoint.PresicSequence
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Prešić's Fixed-Point Theorem, Invariant Subsets, and Two-Step Witnesses

This module establishes the $k = 1$ equivalence between Prešić contractions and Banach contractions,
Prešić's fixed-point and multi-step iterative convergence theorem with diagonal and characteristic-
root geometric error bounds on nonempty complete metric spaces, Prešić contractions on complete
invariant subsets, and concrete $k = 2$ affine, critical-boundary, and off-diagonal discontinuous
witnesses on $\mathbb{R}$. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.IsPresicContraction.fixedPoint`: unique Prešić fixed point of a Prešić contraction on
  a nonempty complete metric space.
- `PaperLib.IsPresicInvariant`, `PaperLib.IsPresicInvariant.restrictMap`,
  `PaperLib.IsPresicContractionOn`: Prešić-invariant subsets, induced subtype operators, and
  Prešić contractions on subsets.
- `PaperLib.PresicWitnesses.affinePresicWeights`, `PaperLib.PresicWitnesses.affinePresicMap`,
  `PaperLib.PresicWitnesses.shiftAvgPresicWeights`, `PaperLib.PresicWitnesses.shiftAvgPresicMap`,
  `PaperLib.PresicWitnesses.offDiagJumpPresicMap`: concrete $k = 2$ affine, critical-boundary,
  and off-diagonal discontinuous operators on $\mathbb{R}$.

## Main results

- `PaperLib.IsPresicContraction.contractingWith_presicDiag`,
  `PaperLib.contractingWith_iff_isPresicContraction_one`,
  `PaperLib.isSomePresicContraction_one_iff_exists_contractingWith`,
  `PaperLib.isSomePresicContraction_comp_eval_zero_iff`: Banach contraction bridge and exact
  equivalence for $k = 1$.
- `PaperLib.IsPresicContraction.eq_of_isPresicFixedPoint`,
  `PaperLib.IsPresicContraction.apply_eq_of_sum_eq_zero`: uniqueness of Prešić fixed points and
  constancy when $\sum_{i=0}^{k-1} \alpha_i = 0$.
- `PaperLib.IsPresicContraction.isPresicFixedPoint_fixedPoint`,
  `PaperLib.IsPresicContraction.fixedPoint_unique`,
  `PaperLib.IsPresicContraction.existsUnique_isPresicFixedPoint`,
  `PaperLib.IsSomePresicContraction.existsUnique_isPresicFixedPoint`,
  `PaperLib.IsPresicContraction.tendsto_iterate_presicDiag`,
  `PaperLib.IsPresicContraction.dist_fixedPoint_le`,
  `PaperLib.IsPresicContraction.apriori_dist_iterate_presicDiag_le`,
  `PaperLib.IsPresicContraction.aposteriori_dist_iterate_presicDiag_le`,
  `PaperLib.IsPresicContraction.tendsto_presicSeq`,
  `PaperLib.IsSomePresicContraction.tendsto_presicSeq`,
  `PaperLib.IsPresicContraction.dist_presicSeq_fixedPoint_le_of_char_le`,
  `PaperLib.IsPresicContraction.dist_presicSeq_fixedPoint_le`,
  `PaperLib.IsPresicContraction.exists_dist_presicSeq_fixedPoint_le`,
  `PaperLib.IsPresicContraction.presicSeq_add_eq_fixedPoint_of_sum_eq_zero`: Prešić's fixed-point
  theorem, diagonal Picard convergence, multi-step convergence, and geometric error bounds.
- `PaperLib.IsPresicInvariant.iterate_presicDiag_mem`,
  `PaperLib.IsPresicInvariant.presicSeq_mem`,
  `PaperLib.isPresicContraction_restrictMap_iff`,
  `PaperLib.isPresicContractionOn_univ_iff`,
  `PaperLib.IsPresicContraction.isPresicContractionOn`,
  `PaperLib.IsPresicContractionOn.existsUnique_isPresicFixedPoint`,
  `PaperLib.IsPresicContractionOn.tendsto_iterate_presicDiag`,
  `PaperLib.IsPresicContractionOn.tendsto_presicSeq`: invariance and Prešić's fixed-point theorem
  on complete invariant subsets.
- `PaperLib.PresicWitnesses.isPresicContraction_affinePresicMap`,
  `PaperLib.PresicWitnesses.fixedPoint_affinePresicMap`,
  `PaperLib.PresicWitnesses.tendsto_presicSeq_affinePresicMap`,
  `PaperLib.PresicWitnesses.isPresicContractionOn_affinePresicMap_Icc`,
  `PaperLib.PresicWitnesses.not_isPresicContractionOn_affinePresicMap_unitIcc`,
  `PaperLib.PresicWitnesses.not_isSomePresicContraction_shiftAvgPresicMap`,
  `PaperLib.PresicWitnesses.isPresicContraction_offDiagJumpPresicMap`,
  `PaperLib.PresicWitnesses.not_continuousAt_offDiagJumpPresicMap`,
  `PaperLib.PresicWitnesses.not_continuous_offDiagJumpPresicMap`: concrete $2$-step affine,
  critical-boundary fixed-point-free, and off-diagonal discontinuous witnesses on $\mathbb{R}$.

## References

- S. Banach, *Sur les opérations dans les ensembles abstraits et leur application aux équations
  intégrales*, Fund. Math. **3** (1922), 133–181, `doi:10.4064/fm-3-1-133-181`.
- S. B. Prešić, *Sur une classe d'inéquations aux différences finies et sur la convergence de
  certaines suites*, Publ. Inst. Math. (Beograd) (N.S.) **5 (19)** (1965), 75–78, Zbl 0134.04205.
- K. Goebel and W. A. Kirk, *Topics in Metric Fixed Point Theory*, Cambridge University Press, 1990,
  ISBN 978-0-521-38289-2, `doi:10.1017/cbo9780511526152`.
- Lj. B. Ćirić and S. B. Prešić, *On Prešić type generalization of the Banach contraction mapping
  principle*, Acta Math. Univ. Comenian. (2007).
- V. Berinde, *Iterative Approximation of Fixed Points*, Springer, 2007, ISBN 978-3-540-72233-5,
  `doi:10.1007/978-3-540-72234-2`.
* Vasile Berinde, Mădălina Păcurar, *Recent developments in the fixed point theory of enriched
  contractive mappings. A survey*, arXiv:2404.04928 (2024) (source licensed under CC BY 4.0).

## Tags

Prešić contraction, Banach fixed-point theorem, multi-step iteration, invariant subset
-/

public section

namespace PaperLib

section PresicFixedPointMetric

open Set Filter Function
open scoped Topology NNReal

variable {X : Type*} [MetricSpace X] {k : ℕ}

/-- The diagonal map `presicDiag` of a Prešić contraction on a metric space is a Banach contraction
with factor $\sum_{i=0}^{k-1} \alpha_i < 1$. -/
theorem IsPresicContraction.contractingWith_presicDiag {α : Fin k → ℝ} {T : (Fin k → X) → X}
    (hT : IsPresicContraction α T) :
    ContractingWith hT.diagContractionFactor (presicDiag T) :=
  ⟨by exact_mod_cast hT.sum_lt_one, hT.lipschitzWith_presicDiag⟩

/-- **Equivalence with Banach Contractions ($k = 1$)**: on a metric space, a self-map $f : X \to X$
satisfies `ContractingWith` with factor $K$ if and only if
$(u \mapsto f(u_0)) : (\mathrm{Fin}\,1 \to X) \to X$ is a $1$-step Prešić contraction with weight
$K$. -/
theorem contractingWith_iff_isPresicContraction_one {K : ℝ≥0} {f : X → X} :
    ContractingWith K f ↔ IsPresicContraction (fun _ : Fin 1 ↦ (K : ℝ)) (fun u ↦ f (u 0)) := by
  rw [isPresicContraction_one_iff]
  constructor
  · intro hf
    exact ⟨K.coe_nonneg, by exact_mod_cast hf.1, fun x y ↦ by
      simpa only [presicDiag_apply] using hf.dist_le_mul x y⟩
  · rintro ⟨_, hlt, hlip⟩
    exact ⟨by exact_mod_cast hlt, LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa only [presicDiag_apply] using hlip x y⟩

/-- For $k = 1$, `IsSomePresicContraction` holds if and only if `presicDiag` satisfies
`ContractingWith` for some $K \in \mathbb{R}_{\ge 0}$. -/
theorem isSomePresicContraction_one_iff_exists_contractingWith {T : (Fin 1 → X) → X} :
    IsSomePresicContraction T ↔ ∃ K : ℝ≥0, ContractingWith K (presicDiag T) := by
  rw [isSomePresicContraction_iff]
  constructor
  · rintro ⟨α, hT⟩
    exact ⟨hT.diagContractionFactor, IsPresicContraction.contractingWith_presicDiag hT⟩
  · rintro ⟨K, hK⟩
    refine ⟨fun _ ↦ (K : ℝ), ?_⟩
    rw [isPresicContraction_one_iff]
    exact ⟨K.coe_nonneg, by exact_mod_cast hK.1, fun x y ↦ hK.dist_le_mul x y⟩

/-- A self-map $f : X \to X$ lifts to a $1$-step Prešić contraction $u \mapsto f(u_0)$ if and only
if $f$ is a Banach contraction. -/
theorem isSomePresicContraction_comp_eval_zero_iff {f : X → X} :
    IsSomePresicContraction (fun u : Fin 1 → X ↦ f (u 0)) ↔ ∃ K : ℝ≥0, ContractingWith K f := by
  rw [isSomePresicContraction_one_iff_exists_contractingWith]
  have hdiag : presicDiag (fun u : Fin 1 → X ↦ f (u 0)) = f := funext fun _ ↦ presicDiag_apply _ _
  rw [hdiag]

/-- **Uniqueness of Prešić Fixed Points**: on any metric space, a Prešić contraction admits at most
one Prešić fixed point. -/
theorem IsPresicContraction.eq_of_isPresicFixedPoint {α : Fin k → ℝ} {T : (Fin k → X) → X}
    (hT : IsPresicContraction α T) {x y : X} (hx : IsPresicFixedPoint T x)
    (hy : IsPresicFixedPoint T y) : x = y :=
  (IsPresicContraction.contractingWith_presicDiag hT).fixedPoint_unique'
    (isPresicFixedPoint_iff_isFixedPt_presicDiag.mp hx)
    (isPresicFixedPoint_iff_isFixedPt_presicDiag.mp hy)

/-- When $\sum_{i=0}^{k-1} \alpha_i = 0$, a Prešić contraction $T : (\mathrm{Fin}\,k \to X) \to X$
on a metric space is a constant operator. -/
theorem IsPresicContraction.apply_eq_of_sum_eq_zero {α : Fin k → ℝ} {T : (Fin k → X) → X}
    (hT : IsPresicContraction α T) (hsum : ∑ i, α i = 0) (u v : Fin k → X) : T u = T v := by
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne
    have hu : dist (presicDiag T x₀) (T u) ≤ 0 := by
      simpa [hsum] using hT.dist_presicDiag_apply_le x₀ u
    have hv : dist (presicDiag T x₀) (T v) ≤ 0 := by
      simpa [hsum] using hT.dist_presicDiag_apply_le x₀ v
    exact (dist_le_zero.mp hu).symm.trans (dist_le_zero.mp hv)
  · rw [not_nonempty_iff] at hne
    exact isEmptyElim (T u)

end PresicFixedPointMetric

section PresicCompleteMetric

open Set Filter Function
open scoped Topology NNReal

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] {k : ℕ}

/-- The unique Prešić fixed point $x^* \in X$ of a Prešić contraction $T$ on a nonempty complete
metric space. -/
noncomputable def IsPresicContraction.fixedPoint {α : Fin k → ℝ} {T : (Fin k → X) → X}
    (hT : IsPresicContraction α T) : X :=
  (IsPresicContraction.contractingWith_presicDiag hT).fixedPoint (presicDiag T)

/-- **Prešić's Fixed-Point Theorem (Fixed-Point Property)**:
`PaperLib.IsPresicContraction.fixedPoint` is a Prešić fixed point of $T$. -/
theorem IsPresicContraction.isPresicFixedPoint_fixedPoint {α : Fin k → ℝ} {T : (Fin k → X) → X}
    (hT : IsPresicContraction α T) :
    IsPresicFixedPoint T (IsPresicContraction.fixedPoint hT) :=
  isPresicFixedPoint_iff_isFixedPt_presicDiag.mpr
    (IsPresicContraction.contractingWith_presicDiag hT).fixedPoint_isFixedPt

/-- Every Prešić fixed point of $T$ equals `PaperLib.IsPresicContraction.fixedPoint`. -/
theorem IsPresicContraction.fixedPoint_unique {α : Fin k → ℝ} {T : (Fin k → X) → X}
    (hT : IsPresicContraction α T) {x : X} (hx : IsPresicFixedPoint T x) :
    x = IsPresicContraction.fixedPoint hT :=
  (IsPresicContraction.contractingWith_presicDiag hT).fixedPoint_unique
    (isPresicFixedPoint_iff_isFixedPt_presicDiag.mp hx)

/-- **Prešić's Fixed-Point Theorem (Existence and Uniqueness)**: on a nonempty complete metric
space, every Prešić contraction $T : (\mathrm{Fin}\,k \to X) \to X$ admits a unique Prešić fixed
point. -/
theorem IsPresicContraction.existsUnique_isPresicFixedPoint {α : Fin k → ℝ} {T : (Fin k → X) → X}
    (hT : IsPresicContraction α T) : ∃! x : X, IsPresicFixedPoint T x :=
  ⟨IsPresicContraction.fixedPoint hT, IsPresicContraction.isPresicFixedPoint_fixedPoint hT,
    fun _ hx ↦ IsPresicContraction.fixedPoint_unique hT hx⟩

/-- Every operator satisfying `IsSomePresicContraction` on a nonempty complete metric space admits a
unique Prešić fixed point. -/
theorem IsSomePresicContraction.existsUnique_isPresicFixedPoint {T : (Fin k → X) → X}
    (hT : IsSomePresicContraction T) : ∃! x : X, IsPresicFixedPoint T x := by
  obtain ⟨_, hT'⟩ := isSomePresicContraction_iff.mp hT
  exact IsPresicContraction.existsUnique_isPresicFixedPoint hT'

/-- **Prešić's Fixed-Point Theorem (Diagonal Picard Convergence)**: for every initial point
$x_0 \in X$, the Picard iterates of `presicDiag` converge to
`PaperLib.IsPresicContraction.fixedPoint`. -/
theorem IsPresicContraction.tendsto_iterate_presicDiag {α : Fin k → ℝ} {T : (Fin k → X) → X}
    (hT : IsPresicContraction α T) (x₀ : X) :
    Tendsto (fun n ↦ (presicDiag T)^[n] x₀) atTop (𝓝 (IsPresicContraction.fixedPoint hT)) :=
  (IsPresicContraction.contractingWith_presicDiag hT).tendsto_iterate_fixedPoint x₀

/-- Displacement bound to `PaperLib.IsPresicContraction.fixedPoint` in terms of the diagonal
contraction sum $\sum_{i=0}^{k-1} \alpha_i$. -/
theorem IsPresicContraction.dist_fixedPoint_le {α : Fin k → ℝ} {T : (Fin k → X) → X}
    (hT : IsPresicContraction α T) (x : X) :
    dist x (IsPresicContraction.fixedPoint hT) ≤ dist x (presicDiag T x) / (1 - ∑ i, α i) :=
  (IsPresicContraction.contractingWith_presicDiag hT).dist_fixedPoint_le x

/-- Banach a priori error bound for the Picard iterates of `presicDiag`. -/
theorem IsPresicContraction.apriori_dist_iterate_presicDiag_le {α : Fin k → ℝ}
    {T : (Fin k → X) → X} (hT : IsPresicContraction α T) (x₀ : X) (n : ℕ) :
    dist ((presicDiag T)^[n] x₀) (IsPresicContraction.fixedPoint hT) ≤
      dist x₀ (presicDiag T x₀) * (∑ i, α i) ^ n / (1 - ∑ i, α i) :=
  (IsPresicContraction.contractingWith_presicDiag hT).apriori_dist_iterate_fixedPoint_le x₀ n

/-- Banach a posteriori error bound for the Picard iterates of `presicDiag`. -/
theorem IsPresicContraction.aposteriori_dist_iterate_presicDiag_le {α : Fin k → ℝ}
    {T : (Fin k → X) → X} (hT : IsPresicContraction α T) (x₀ : X) (n : ℕ) :
    dist ((presicDiag T)^[n] x₀) (IsPresicContraction.fixedPoint hT) ≤
      dist ((presicDiag T)^[n] x₀) ((presicDiag T)^[n + 1] x₀) / (1 - ∑ i, α i) :=
  (IsPresicContraction.contractingWith_presicDiag hT).aposteriori_dist_iterate_fixedPoint_le x₀ n

/-- **Prešić's Fixed-Point Theorem (Multi-Step Iterative Convergence)**: on a nonempty complete
metric space, for every $k \ge 1$ and every initial tuple $\mathrm{init} : \mathrm{Fin}\,k \to X$,
the multi-step sequence `presicSeq` converges to `PaperLib.IsPresicContraction.fixedPoint`. -/
theorem IsPresicContraction.tendsto_presicSeq [NeZero k] {α : Fin k → ℝ} {T : (Fin k → X) → X}
    (hT : IsPresicContraction α T) (init : Fin k → X) :
    Tendsto (presicSeq T init) atTop (𝓝 (IsPresicContraction.fixedPoint hT)) := by
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete (hT.cauchySeq_presicSeq init)
  have htuple : Tendsto (fun n ↦ fun i : Fin k ↦ presicSeq T init (n + i.val))
      atTop (𝓝 (fun _ : Fin k ↦ p)) :=
    tendsto_pi_nhds.mpr fun i ↦ (tendsto_add_atTop_iff_nat i.val).mpr hp
  have hTp : Tendsto (fun n ↦ T (fun i : Fin k ↦ presicSeq T init (n + i.val)))
      atTop (𝓝 (T (fun _ ↦ p))) :=
    (hT.continuousAt_const p).tendsto.comp htuple
  have hshift : Tendsto (fun n ↦ presicSeq T init (n + k)) atTop (𝓝 p) :=
    (tendsto_add_atTop_iff_nat k).mpr hp
  have hEq : (fun n ↦ T (fun i : Fin k ↦ presicSeq T init (n + i.val))) =
      fun n ↦ presicSeq T init (n + k) :=
    funext fun n ↦ (presicSeq_add_right T init n).symm
  rw [hEq] at hTp
  have hp_fp : IsPresicFixedPoint T p := isPresicFixedPoint_iff.mpr (tendsto_nhds_unique hTp hshift)
  rwa [IsPresicContraction.fixedPoint_unique hT hp_fp] at hp

/-- Multi-step convergence to any Prešić fixed point for `IsSomePresicContraction`. -/
theorem IsSomePresicContraction.tendsto_presicSeq [NeZero k] {T : (Fin k → X) → X}
    (hT : IsSomePresicContraction T) {x : X} (hx : IsPresicFixedPoint T x) (init : Fin k → X) :
    Tendsto (presicSeq T init) atTop (𝓝 x) := by
  obtain ⟨_, hT'⟩ := isSomePresicContraction_iff.mp hT
  rw [IsPresicContraction.fixedPoint_unique hT' hx]
  exact IsPresicContraction.tendsto_presicSeq hT' init

/-- **Parametric Prešić Error Bound**: for every $\theta \in (0, 1)$ satisfying
$\sum_{i=0}^{k-1} \alpha_i \theta^i \le \theta^k$, the multi-step sequence satisfies
$d(x_n, x^*) \le M(\theta) \theta^n / (1 - \theta)$ for all $n \in \mathbb{N}$. -/
theorem IsPresicContraction.dist_presicSeq_fixedPoint_le_of_char_le [NeZero k] {α : Fin k → ℝ}
    {T : (Fin k → X) → X} (hT : IsPresicContraction α T) (init : Fin k → X) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hchar : ∑ i : Fin k, α i * θ ^ i.val ≤ θ ^ k) (n : ℕ) :
    dist (presicSeq T init n) (IsPresicContraction.fixedPoint hT) ≤
      presicInitBound T init θ * θ ^ n / (1 - θ) :=
  dist_le_of_le_geometric_of_tendsto θ (presicInitBound T init θ) hθ1
    (hT.dist_presicSeq_succ_le_of_char_le init hθ0 hchar)
    (IsPresicContraction.tendsto_presicSeq hT init) n

/-- Unconditional geometric error estimate for `presicSeq` to
`PaperLib.IsPresicContraction.fixedPoint` in terms of `IsPresicContraction.charFactor`. -/
theorem IsPresicContraction.dist_presicSeq_fixedPoint_le [NeZero k] {α : Fin k → ℝ}
    {T : (Fin k → X) → X} (hT : IsPresicContraction α T) (init : Fin k → X) (n : ℕ) :
    dist (presicSeq T init n) (IsPresicContraction.fixedPoint hT) ≤
      presicInitBound T init hT.charFactor * hT.charFactor ^ n / (1 - hT.charFactor) :=
  IsPresicContraction.dist_presicSeq_fixedPoint_le_of_char_le hT init hT.charFactor_pos
    hT.charFactor_lt_one hT.sum_mul_charFactor_pow_le n

/-- Existence of a geometric rate $\theta \in [0, 1)$ and nonnegative constant $M \ge 0$ bounding
the error $d(x_n, x^*) \le M \theta^n / (1 - \theta)$ for all $n \in \mathbb{N}$. -/
theorem IsPresicContraction.exists_dist_presicSeq_fixedPoint_le [NeZero k] {α : Fin k → ℝ}
    {T : (Fin k → X) → X} (hT : IsPresicContraction α T) (init : Fin k → X) :
    ∃ θ ∈ Set.Ico (0 : ℝ) 1, ∃ M ≥ 0, ∀ n : ℕ,
      dist (presicSeq T init n) (IsPresicContraction.fixedPoint hT) ≤ M * θ ^ n / (1 - θ) :=
  ⟨hT.charFactor, hT.charFactor_mem_Ico, presicInitBound T init hT.charFactor,
    presicInitBound_nonneg T init hT.charFactor_pos,
    IsPresicContraction.dist_presicSeq_fixedPoint_le hT init⟩

/-- In the degenerate case $\sum_{i=0}^{k-1} \alpha_i = 0$, the multi-step sequence reaches
`PaperLib.IsPresicContraction.fixedPoint` identically after $k$ steps. -/
theorem IsPresicContraction.presicSeq_add_eq_fixedPoint_of_sum_eq_zero [NeZero k] {α : Fin k → ℝ}
    {T : (Fin k → X) → X} (hT : IsPresicContraction α T) (hsum : ∑ i, α i = 0)
    (init : Fin k → X) (n : ℕ) :
    presicSeq T init (n + k) = IsPresicContraction.fixedPoint hT := by
  rw [presicSeq_add_right,
    IsPresicContraction.apply_eq_of_sum_eq_zero hT hsum _
      (fun _ ↦ IsPresicContraction.fixedPoint hT),
    isPresicFixedPoint_iff.mp (IsPresicContraction.isPresicFixedPoint_fixedPoint hT)]

end PresicCompleteMetric

section PresicInvariantSets

open Set Function

variable {X : Type*} {k : ℕ}

/-- A subset $s \subseteq X$ is *Prešić-invariant* under $T : (\mathrm{Fin}\,k \to X) \to X$ if
$T(u_0, \dots, u_{k-1}) \in s$ whenever $u_i \in s$ for all $i \in \mathrm{Fin}\,k$. -/
@[expose] def IsPresicInvariant (s : Set X) (T : (Fin k → X) → X) : Prop :=
  ∀ u : Fin k → X, (∀ i, u i ∈ s) → T u ∈ s

/-- Unfolding characterization of `PaperLib.IsPresicInvariant s T`. -/
@[grind =]
lemma isPresicInvariant_iff {s : Set X} {T : (Fin k → X) → X} :
    IsPresicInvariant s T ↔ ∀ u : Fin k → X, (∀ i, u i ∈ s) → T u ∈ s := Iff.rfl

/-- Every Prešić-invariant subset $s$ is mapped into itself by `presicDiag T`. -/
lemma IsPresicInvariant.mapsTo_presicDiag {s : Set X} {T : (Fin k → X) → X}
    (hs : IsPresicInvariant s T) : MapsTo (presicDiag T) s s :=
  fun _ hx ↦ hs _ fun _ ↦ hx

/-- Every Prešić-invariant subset $s$ is forward-invariant under iterates of `presicDiag`. -/
theorem IsPresicInvariant.iterate_presicDiag_mem {s : Set X} {T : (Fin k → X) → X}
    (hs : IsPresicInvariant s T) {x₀ : X} (hx₀ : x₀ ∈ s) (n : ℕ) :
    (presicDiag T)^[n] x₀ ∈ s :=
  hs.mapsTo_presicDiag.iterate n hx₀

/-- One application of `presicStep T` preserves membership of every coordinate in a
Prešić-invariant subset $s$. -/
lemma IsPresicInvariant.presicStep_mem {s : Set X} {T : (Fin k → X) → X}
    (hs : IsPresicInvariant s T) {u : Fin k → X} (hu : ∀ i, u i ∈ s) (i : Fin k) :
    presicStep T u i ∈ s := by
  by_cases hi : i.val + 1 < k
  · rw [presicStep_apply_of_lt _ _ hi]
    exact hu ⟨i.val + 1, hi⟩
  · rw [presicStep_apply_of_not_lt _ _ hi]
    exact hs u hu

/-- Every `presicSeq` initialized inside a Prešić-invariant subset $s$ remains in $s$. -/
theorem IsPresicInvariant.presicSeq_mem [NeZero k] {s : Set X} {T : (Fin k → X) → X}
    (hs : IsPresicInvariant s T) {init : Fin k → X} (hinit : ∀ i, init i ∈ s) (n : ℕ) :
    presicSeq T init n ∈ s := by
  rw [presicSeq_eq_iterate_presicStep]
  have hiter : ∀ m : ℕ, ∀ i : Fin k, ((presicStep T)^[m] init) i ∈ s := fun m ↦ by
    induction m with
    | zero => exact hinit
    | succ r ih =>
      intro i
      rw [Function.iterate_succ_apply']
      exact hs.presicStep_mem ih i
  exact hiter n 0

/-- Restriction of $T : (\mathrm{Fin}\,k \to X) \to X$ to a Prešić-invariant subset $s \subseteq X$,
viewed as an operator $(\mathrm{Fin}\,k \to s) \to s$. -/
@[expose] def IsPresicInvariant.restrictMap {s : Set X} {T : (Fin k → X) → X}
    (hs : IsPresicInvariant s T) (u : Fin k → s) : s :=
  ⟨T (fun i ↦ (u i).val), hs _ fun i ↦ (u i).prop⟩

/-- Coercion of `hs.restrictMap u` back to the ambient space $X$. -/
@[simp, grind =]
lemma IsPresicInvariant.coe_restrictMap_apply {s : Set X} {T : (Fin k → X) → X}
    (hs : IsPresicInvariant s T) (u : Fin k → s) :
    (hs.restrictMap u : X) = T (fun i ↦ (u i).val) := rfl

/-- A point $x \in s$ is a Prešić fixed point of `hs.restrictMap` if and only if its coercion is a
Prešić fixed point of $T$. -/
lemma IsPresicInvariant.isPresicFixedPoint_restrictMap_iff {s : Set X} {T : (Fin k → X) → X}
    (hs : IsPresicInvariant s T) {x : s} :
    IsPresicFixedPoint hs.restrictMap x ↔ IsPresicFixedPoint T x.val := by
  simp [isPresicFixedPoint_iff, Subtype.ext_iff]

/-- Diagonal iterates of `hs.restrictMap` coerce to diagonal iterates of $T$. -/
lemma IsPresicInvariant.coe_iterate_presicDiag_restrictMap {s : Set X} {T : (Fin k → X) → X}
    (hs : IsPresicInvariant s T) (x₀ : s) (n : ℕ) :
    ((presicDiag hs.restrictMap)^[n] x₀ : X) = (presicDiag T)^[n] x₀.val := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', presicDiag_apply,
      coe_restrictMap_apply, presicDiag_apply]
    simp only [ih]

/-- The multi-step sequence of `hs.restrictMap` coerces termwise to `presicSeq T`. -/
lemma IsPresicInvariant.coe_presicSeq_restrictMap [NeZero k] {s : Set X} {T : (Fin k → X) → X}
    (hs : IsPresicInvariant s T) (init : Fin k → s) (n : ℕ) :
    (presicSeq hs.restrictMap init n).val = presicSeq T (fun i ↦ (init i).val) n := by
  rw [presicSeq_eq_iterate_presicStep, presicSeq_eq_iterate_presicStep]
  have hiter : ∀ m : ℕ, ∀ i : Fin k,
      (((presicStep hs.restrictMap)^[m] init) i : X) =
        ((presicStep T)^[m] (fun j ↦ (init j).val)) i := fun m ↦ by
    induction m with
    | zero => intro _; rfl
    | succ r ih =>
      intro i
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      by_cases hi : i.val + 1 < k
      · rw [presicStep_apply_of_lt _ _ hi, presicStep_apply_of_lt _ _ hi, ih]
      · rw [presicStep_apply_of_not_lt _ _ hi, presicStep_apply_of_not_lt _ _ hi,
          coe_restrictMap_apply]
        congr 1
        ext j
        exact ih j
  exact hiter n 0

end PresicInvariantSets

section PresicContractionSubsets

open Set Filter Function
open scoped Topology

variable {X : Type*} {k : ℕ}

/-- An operator $T : (\mathrm{Fin}\,k \to X) \to X$ on a pseudometric space is a *Prešić contraction
on $s \subseteq X$* with weights $\alpha : \mathrm{Fin}\,k \to \mathbb{R}$ if $s$ is
Prešić-invariant under $T$, $\alpha_i \ge 0$, $\sum_{i=0}^{k-1} \alpha_i < 1$, and the Prešić
contraction inequality holds for all $(k + 1)$-tuples in $s$. -/
@[expose] def IsPresicContractionOn [PseudoMetricSpace X] (α : Fin k → ℝ) (s : Set X)
    (T : (Fin k → X) → X) : Prop :=
  IsPresicInvariant s T ∧ (∀ i, 0 ≤ α i) ∧ (∑ i, α i < 1) ∧
    ∀ x : Fin (k + 1) → X, (∀ j, x j ∈ s) →
      dist (T (fun i ↦ x i.castSucc)) (T (fun i ↦ x i.succ)) ≤
        ∑ i : Fin k, α i * dist (x i.castSucc) (x i.succ)

/-- Unfolding characterization of `PaperLib.IsPresicContractionOn α s T`. -/
@[grind =]
lemma isPresicContractionOn_iff [PseudoMetricSpace X] {α : Fin k → ℝ} {s : Set X}
    {T : (Fin k → X) → X} :
    IsPresicContractionOn α s T ↔
      IsPresicInvariant s T ∧ (∀ i, 0 ≤ α i) ∧ (∑ i, α i < 1) ∧
        ∀ x : Fin (k + 1) → X, (∀ j, x j ∈ s) →
          dist (T (fun i ↦ x i.castSucc)) (T (fun i ↦ x i.succ)) ≤
            ∑ i : Fin k, α i * dist (x i.castSucc) (x i.succ) := Iff.rfl

/-- An invariant restriction `IsPresicInvariant.restrictMap` satisfies `IsPresicContraction` on the
subtype $s$ if and only if $T$ satisfies `IsPresicContractionOn` on $s$. -/
theorem isPresicContraction_restrictMap_iff [PseudoMetricSpace X] {α : Fin k → ℝ} {s : Set X}
    {T : (Fin k → X) → X} (hs : IsPresicInvariant s T) :
    IsPresicContraction α hs.restrictMap ↔ IsPresicContractionOn α s T := by
  rw [isPresicContraction_iff, isPresicContractionOn_iff]
  constructor
  · rintro ⟨h0, h1, hdist⟩
    refine ⟨hs, h0, h1, fun x hx ↦ ?_⟩
    simpa [Subtype.dist_eq] using hdist (fun j ↦ ⟨x j, hx j⟩)
  · rintro ⟨_, h0, h1, hdist⟩
    refine ⟨h0, h1, fun x ↦ ?_⟩
    simpa [Subtype.dist_eq] using hdist (fun j ↦ (x j).val) (fun j ↦ (x j).prop)

/-- `IsPresicContractionOn` on `Set.univ` is equivalent to `IsPresicContraction`. -/
theorem isPresicContractionOn_univ_iff [PseudoMetricSpace X] {α : Fin k → ℝ}
    {T : (Fin k → X) → X} :
    IsPresicContractionOn α Set.univ T ↔ IsPresicContraction α T := by
  simp [isPresicContractionOn_iff, isPresicInvariant_iff, isPresicContraction_iff]

/-- Every global Prešić contraction restricts to a Prešić contraction on any Prešić-invariant subset
$s \subseteq X$. -/
theorem IsPresicContraction.isPresicContractionOn [PseudoMetricSpace X] {α : Fin k → ℝ}
    {T : (Fin k → X) → X} (hT : IsPresicContraction α T) {s : Set X}
    (hs : IsPresicInvariant s T) : IsPresicContractionOn α s T :=
  ⟨hs, hT.nonneg, hT.sum_lt_one, fun x _ ↦ hT.dist_apply_le x⟩

/-- **Prešić Fixed-Point Theorem on Complete Invariant Subsets (Existence and Uniqueness)**: if
$s \subseteq X$ is a nonempty complete Prešić-invariant subset for $T$ and `IsPresicContractionOn`
holds on $s$, then $T$ admits a unique Prešić fixed point in $s$. -/
theorem IsPresicContractionOn.existsUnique_isPresicFixedPoint [MetricSpace X] {α : Fin k → ℝ}
    {s : Set X} {T : (Fin k → X) → X} (hT : IsPresicContractionOn α s T) (hsc : IsComplete s)
    (hsne : s.Nonempty) : ∃! x : X, x ∈ s ∧ IsPresicFixedPoint T x := by
  have : CompleteSpace s := hsc.completeSpace_coe
  have : Nonempty s := hsne.to_subtype
  have hsub : IsPresicContraction α (IsPresicInvariant.restrictMap hT.1) :=
    (isPresicContraction_restrictMap_iff hT.1).mpr hT
  obtain ⟨x, hx_fp, hx_uniq⟩ := IsPresicContraction.existsUnique_isPresicFixedPoint hsub
  have hx_val : IsPresicFixedPoint T x.val :=
    (IsPresicInvariant.isPresicFixedPoint_restrictMap_iff hT.1).mp hx_fp
  refine ⟨x.val, ⟨x.prop, hx_val⟩, fun y ⟨hys, hy_fp⟩ ↦ ?_⟩
  have hy_sub : IsPresicFixedPoint (IsPresicInvariant.restrictMap hT.1) ⟨y, hys⟩ :=
    (IsPresicInvariant.isPresicFixedPoint_restrictMap_iff hT.1).mpr hy_fp
  exact congrArg Subtype.val (hx_uniq ⟨y, hys⟩ hy_sub)

/-- Diagonal Picard convergence on a nonempty complete Prešić-invariant subset $s \subseteq X$. -/
theorem IsPresicContractionOn.tendsto_iterate_presicDiag [MetricSpace X] {α : Fin k → ℝ}
    {s : Set X} {T : (Fin k → X) → X} (hT : IsPresicContractionOn α s T) (hsc : IsComplete s)
    {p : X} (hps : p ∈ s) (hp : IsPresicFixedPoint T p) {x₀ : X} (hx₀ : x₀ ∈ s) :
    Tendsto (fun n ↦ (presicDiag T)^[n] x₀) atTop (𝓝 p) := by
  have : CompleteSpace s := hsc.completeSpace_coe
  have : Nonempty s := ⟨⟨p, hps⟩⟩
  have hsub : IsPresicContraction α (IsPresicInvariant.restrictMap hT.1) :=
    (isPresicContraction_restrictMap_iff hT.1).mpr hT
  have hp_sub : (⟨p, hps⟩ : s) = IsPresicContraction.fixedPoint hsub :=
    IsPresicContraction.fixedPoint_unique hsub
      ((IsPresicInvariant.isPresicFixedPoint_restrictMap_iff hT.1).mpr hp)
  have ht := (continuous_subtypeVal.tendsto (IsPresicContraction.fixedPoint hsub)).comp
    (IsPresicContraction.tendsto_iterate_presicDiag hsub ⟨x₀, hx₀⟩)
  rw [← hp_sub] at ht
  refine ht.congr fun n ↦ ?_
  exact IsPresicInvariant.coe_iterate_presicDiag_restrictMap hT.1 ⟨x₀, hx₀⟩ n

/-- Multi-step iterative convergence on a nonempty complete Prešić-invariant subset $s \subseteq X$.
-/
theorem IsPresicContractionOn.tendsto_presicSeq [MetricSpace X] [NeZero k] {α : Fin k → ℝ}
    {s : Set X} {T : (Fin k → X) → X} (hT : IsPresicContractionOn α s T) (hsc : IsComplete s)
    {p : X} (hps : p ∈ s) (hp : IsPresicFixedPoint T p) {init : Fin k → X}
    (hinit : ∀ i, init i ∈ s) :
    Tendsto (presicSeq T init) atTop (𝓝 p) := by
  have : CompleteSpace s := hsc.completeSpace_coe
  have : Nonempty s := ⟨⟨p, hps⟩⟩
  have hsub : IsPresicContraction α (IsPresicInvariant.restrictMap hT.1) :=
    (isPresicContraction_restrictMap_iff hT.1).mpr hT
  have hp_sub : (⟨p, hps⟩ : s) = IsPresicContraction.fixedPoint hsub :=
    IsPresicContraction.fixedPoint_unique hsub
      ((IsPresicInvariant.isPresicFixedPoint_restrictMap_iff hT.1).mpr hp)
  let initSub : Fin k → s := fun i ↦ ⟨init i, hinit i⟩
  have ht := (continuous_subtypeVal.tendsto (IsPresicContraction.fixedPoint hsub)).comp
    (IsPresicContraction.tendsto_presicSeq hsub initSub)
  rw [← hp_sub] at ht
  refine ht.congr fun n ↦ ?_
  exact IsPresicInvariant.coe_presicSeq_restrictMap hT.1 initSub n

end PresicContractionSubsets

/-! ### Concrete Two-Step Witnesses and Counterexamples -/

namespace PresicWitnesses

open Set Filter Function
open scoped Topology

/-- Asymmetric $2$-step Prešić weight vector $\alpha^{(1)} = (1/6, 1/3)$ with sum $1/2 < 1$. -/
@[expose] noncomputable def affinePresicWeights : Fin 2 → ℝ := ![1 / 6, 1 / 3]

/-- Zeroth weight of `affinePresicWeights`, equal to $1/6$. -/
@[simp, grind =]
lemma affinePresicWeights_zero : affinePresicWeights 0 = 1 / 6 := rfl

/-- First weight of `affinePresicWeights`, equal to $1/3$. -/
@[simp, grind =]
lemma affinePresicWeights_one : affinePresicWeights 1 = 1 / 3 := rfl

/-- Concrete $2$-step affine Prešić contraction $T_1(u_0, u_1) = \frac{1}{6} u_0 + \frac{1}{3} u_1
+ 1$ on $\mathbb{R}$, whose unique Prešić fixed point is $2$. -/
@[expose] noncomputable def affinePresicMap (u : Fin 2 → ℝ) : ℝ :=
  (1 / 6) * u 0 + (1 / 3) * u 1 + 1

/-- Evaluation formula for `affinePresicMap u`. -/
@[simp, grind =]
lemma affinePresicMap_apply (u : Fin 2 → ℝ) :
    affinePresicMap u = (1 / 6) * u 0 + (1 / 3) * u 1 + 1 := rfl

/-- `affinePresicMap` is a $2$-step Prešić contraction on $\mathbb{R}$ with weights $(1/6, 1/3)$. -/
theorem isPresicContraction_affinePresicMap :
    IsPresicContraction affinePresicWeights affinePresicMap := by
  rw [isPresicContraction_iff]
  refine ⟨fun i ↦ ?_, ?_, fun x ↦ ?_⟩
  · fin_cases i <;> simp
  · rw [Fin.sum_univ_two]
    norm_num
  · rw [Fin.sum_univ_two]
    simp only [affinePresicMap_apply, affinePresicWeights_zero, affinePresicWeights_one,
      Real.dist_eq, Fin.castSucc_zero, Fin.succ_zero_eq_one]
    have h1 : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
    have h2 : (1 : Fin 2).succ = (2 : Fin 3) := rfl
    rw [h1, h2]
    calc
      |1 / 6 * x 0 + 1 / 3 * x 1 + 1 - (1 / 6 * x 1 + 1 / 3 * x 2 + 1)|
        = |(1 / 6) * (x 0 - x 1) + (1 / 3) * (x 1 - x 2)| := by ring_nf
      _ ≤ |(1 / 6) * (x 0 - x 1)| + |(1 / 3) * (x 1 - x 2)| := abs_add_le _ _
      _ = 1 / 6 * |x 0 - x 1| + 1 / 3 * |x 1 - x 2| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6),
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]

/-- `affinePresicMap` witnesses `IsSomePresicContraction` on $\mathbb{R}$ for $k = 2$. -/
theorem isSomePresicContraction_affinePresicMap :
    IsSomePresicContraction affinePresicMap :=
  isPresicContraction_affinePresicMap.isSomePresicContraction

private lemma isPresicFixedPoint_affinePresicMap_two : IsPresicFixedPoint affinePresicMap 2 := by
  rw [isPresicFixedPoint_iff, affinePresicMap_apply]
  norm_num

example : ¬ IsPresicFixedPoint affinePresicMap 0 := by
  rw [isPresicFixedPoint_iff, affinePresicMap_apply]
  norm_num

/-- The unique Prešić fixed point of `affinePresicMap` equals $2$. -/
theorem fixedPoint_affinePresicMap :
    IsPresicContraction.fixedPoint isPresicContraction_affinePresicMap = 2 :=
  (IsPresicContraction.fixedPoint_unique isPresicContraction_affinePresicMap
    isPresicFixedPoint_affinePresicMap_two).symm

/-- For every initial pair in $\mathbb{R}^2$, the $2$-step sequence `presicSeq` of
`affinePresicMap` converges to $2$. -/
theorem tendsto_presicSeq_affinePresicMap (init : Fin 2 → ℝ) :
    Tendsto (presicSeq affinePresicMap init) atTop (𝓝 2) := by
  rw [← fixedPoint_affinePresicMap]
  exact IsPresicContraction.tendsto_presicSeq isPresicContraction_affinePresicMap init

/-- The closed interval $[0, 4]$ is Prešić-invariant under `affinePresicMap` and carries a
subset-restricted Prešić contraction. -/
theorem isPresicContractionOn_affinePresicMap_Icc :
    IsPresicContractionOn affinePresicWeights (Icc 0 4) affinePresicMap := by
  refine IsPresicContraction.isPresicContractionOn isPresicContraction_affinePresicMap
    fun u hu ↦ ?_
  have h0 := hu 0
  have h1 := hu 1
  rw [mem_Icc] at h0 h1 ⊢
  rw [affinePresicMap_apply]
  constructor <;> linarith

/-- The unit interval $[0, 1]$ is not Prešić-invariant under `affinePresicMap`. -/
theorem not_isPresicInvariant_affinePresicMap_unitIcc :
    ¬ IsPresicInvariant (Icc 0 1) affinePresicMap := by
  intro hs
  have hmem := hs (fun _ ↦ 1) (fun _ ↦ ⟨by norm_num, by norm_num⟩)
  rw [mem_Icc, affinePresicMap_apply] at hmem
  linarith

/-- `affinePresicMap` does not satisfy `IsPresicContractionOn` on $[0, 1]$. -/
theorem not_isPresicContractionOn_affinePresicMap_unitIcc :
    ¬ IsPresicContractionOn affinePresicWeights (Icc 0 1) affinePresicMap :=
  fun h ↦ not_isPresicInvariant_affinePresicMap_unitIcc h.1

/-- Boundary weight vector $\alpha^{(2)} = (1/2, 1/2)$ with critical sum $\sum_{i=0}^1 \alpha_i =
1$. -/
@[expose] noncomputable def shiftAvgPresicWeights : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- Zeroth weight of `shiftAvgPresicWeights`, equal to $1/2$. -/
@[simp, grind =]
lemma shiftAvgPresicWeights_zero : shiftAvgPresicWeights 0 = 1 / 2 := rfl

/-- First weight of `shiftAvgPresicWeights`, equal to $1/2$. -/
@[simp, grind =]
lemma shiftAvgPresicWeights_one : shiftAvgPresicWeights 1 = 1 / 2 := rfl

/-- The critical boundary weight vector $\alpha^{(2)} = (1/2, 1/2)$ sums to $1$. -/
theorem sum_shiftAvgPresicWeights : ∑ i : Fin 2, shiftAvgPresicWeights i = 1 := by
  rw [Fin.sum_univ_two]
  norm_num

/-- Boundary $2$-step operator $T_2(u_0, u_1) = (u_0 + u_1)/2 + 1$ with $\sum \alpha_i = 1$ and no
Prešić fixed point. -/
@[expose] noncomputable def shiftAvgPresicMap (u : Fin 2 → ℝ) : ℝ := (u 0 + u 1) / 2 + 1

/-- Evaluation formula for `shiftAvgPresicMap u`. -/
@[simp, grind =]
lemma shiftAvgPresicMap_apply (u : Fin 2 → ℝ) :
    shiftAvgPresicMap u = (u 0 + u 1) / 2 + 1 := rfl

/-- `shiftAvgPresicMap` satisfies the $2$-step Lipschitz inequality with critical weights
$(1/2, 1/2)$ summing to $1$. -/
theorem dist_shiftAvgPresicMap_le (x : Fin 3 → ℝ) :
    dist (shiftAvgPresicMap (fun i ↦ x i.castSucc)) (shiftAvgPresicMap (fun i ↦ x i.succ)) ≤
      ∑ i : Fin 2, shiftAvgPresicWeights i * dist (x i.castSucc) (x i.succ) := by
  rw [Fin.sum_univ_two]
  simp only [shiftAvgPresicMap_apply, shiftAvgPresicWeights_zero, shiftAvgPresicWeights_one,
    Real.dist_eq, Fin.castSucc_zero, Fin.succ_zero_eq_one]
  have h1 : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
  have h2 : (1 : Fin 2).succ = (2 : Fin 3) := rfl
  rw [h1, h2]
  calc
    |(x 0 + x 1) / 2 + 1 - ((x 1 + x 2) / 2 + 1)|
      = |(1 / 2) * (x 0 - x 1) + (1 / 2) * (x 1 - x 2)| := by ring_nf
    _ ≤ |(1 / 2) * (x 0 - x 1)| + |(1 / 2) * (x 1 - x 2)| := abs_add_le _ _
    _ = 1 / 2 * |x 0 - x 1| + 1 / 2 * |x 1 - x 2| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- `shiftAvgPresicMap` admits no Prešić fixed points on $\mathbb{R}$. -/
theorem not_isPresicFixedPoint_shiftAvgPresicMap (x : ℝ) :
    ¬ IsPresicFixedPoint shiftAvgPresicMap x := by
  rw [isPresicFixedPoint_iff, shiftAvgPresicMap_apply]
  linarith

/-- `shiftAvgPresicMap` is not a Prešić contraction with weights $(1/2, 1/2)$ because the weights
sum to $1$. -/
theorem not_isPresicContraction_shiftAvgPresicMap :
    ¬ IsPresicContraction shiftAvgPresicWeights shiftAvgPresicMap :=
  fun h ↦ not_isPresicFixedPoint_shiftAvgPresicMap
    (IsPresicContraction.fixedPoint h) (IsPresicContraction.isPresicFixedPoint_fixedPoint h)

/-- `shiftAvgPresicMap` is not a Prešić contraction for any weight vector
$\alpha : \mathrm{Fin}\,2 \to \mathbb{R}$. -/
theorem not_isSomePresicContraction_shiftAvgPresicMap :
    ¬ IsSomePresicContraction shiftAvgPresicMap := by
  intro hsome
  obtain ⟨_, h⟩ := isSomePresicContraction_iff.mp hsome
  exact not_isPresicFixedPoint_shiftAvgPresicMap
    (IsPresicContraction.fixedPoint h) (IsPresicContraction.isPresicFixedPoint_fixedPoint h)

/-- Off-diagonal jump $2$-step Prešić contraction $T_3(u_0, u_1) = 0$ for $|u_0 - u_1| \le 1$ and
$\frac{1}{4}|u_0 - u_1|$ for $|u_0 - u_1| > 1$. -/
@[expose] noncomputable def offDiagJumpPresicMap (u : Fin 2 → ℝ) : ℝ :=
  if |u 0 - u 1| ≤ 1 then 0 else (1 / 4) * |u 0 - u 1|

/-- Evaluation formula for `offDiagJumpPresicMap u`. -/
lemma offDiagJumpPresicMap_apply (u : Fin 2 → ℝ) :
    offDiagJumpPresicMap u = if |u 0 - u 1| ≤ 1 then 0 else (1 / 4) * |u 0 - u 1| := rfl

private lemma abs_offDiagJumpPresicMap_le (u : Fin 2 → ℝ) :
    |offDiagJumpPresicMap u| ≤ (1 / 4) * |u 0 - u 1| := by
  rw [offDiagJumpPresicMap_apply]
  split_ifs with h
  · rw [abs_zero]
    positivity
  · rw [abs_mul, abs_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]

/-- `offDiagJumpPresicMap` is a Prešić $2$-step contraction on $\mathbb{R}$ with weights
$(1/4, 1/4)$. -/
theorem isPresicContraction_offDiagJumpPresicMap :
    IsPresicContraction ![1 / 4, 1 / 4] offDiagJumpPresicMap := by
  rw [isPresicContraction_iff]
  refine ⟨fun i ↦ ?_, ?_, fun x ↦ ?_⟩
  · fin_cases i <;> simp
  · rw [Fin.sum_univ_two]
    norm_num
  · rw [Fin.sum_univ_two, Real.dist_eq]
    simp only [Real.dist_eq, Fin.castSucc_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have h1 : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
    have h2 : (1 : Fin 2).succ = (2 : Fin 3) := rfl
    rw [h1, h2]
    calc
      |offDiagJumpPresicMap (fun i ↦ x i.castSucc) - offDiagJumpPresicMap (fun i ↦ x i.succ)|
        ≤ |offDiagJumpPresicMap (fun i ↦ x i.castSucc)| +
            |offDiagJumpPresicMap (fun i ↦ x i.succ)| := abs_sub _ _
      _ ≤ (1 / 4) * |x 0 - x 1| + (1 / 4) * |x 1 - x 2| :=
        add_le_add (abs_offDiagJumpPresicMap_le _) (abs_offDiagJumpPresicMap_le _)

/-- Although continuous at every diagonal tuple $(x, x)$, `offDiagJumpPresicMap` is discontinuous
at the off-diagonal tuple $(1, 0)$. -/
theorem not_continuousAt_offDiagJumpPresicMap :
    ¬ ContinuousAt offDiagJumpPresicMap ![1, 0] := by
  intro hcont
  let seq : ℕ → Fin 2 → ℝ := fun n ↦ ![1 + 1 / ((n : ℝ) + 1), 0]
  have hseq : Tendsto seq atTop (𝓝 ![1, 0]) := by
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    fin_cases i
    · simpa [seq] using
        (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
    · simp [seq]
  have hval : (fun n : ℕ ↦ offDiagJumpPresicMap (seq n)) =
      fun n : ℕ ↦ (1 / 4 : ℝ) * (1 + 1 / ((n : ℝ) + 1)) := by
    ext n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hgt : ¬ (1 : ℝ) + 1 / ((n : ℝ) + 1) ≤ 1 := by linarith
    simp only [offDiagJumpPresicMap_apply, seq, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
      abs_of_pos (by linarith : 0 < (1 : ℝ) + 1 / ((n : ℝ) + 1)), hgt, ↓reduceIte]
  have hlim1 : Tendsto (fun n ↦ offDiagJumpPresicMap (seq n)) atTop
      (𝓝 (offDiagJumpPresicMap ![1, 0])) := hcont.tendsto.comp hseq
  have h0 : offDiagJumpPresicMap ![1, 0] = 0 := by
    simp [offDiagJumpPresicMap_apply]
  rw [h0, hval] at hlim1
  have hlim2 : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) * (1 + 1 / ((n : ℝ) + 1))) atTop (𝓝 (1 / 4)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (1 / 4 : ℝ)
  have heq : (0 : ℝ) = 1 / 4 := tendsto_nhds_unique hlim1 hlim2
  norm_num at heq

/-- For $k \ge 2$, a Prešić contraction on $\mathbb{R}^2$ need not be globally continuous on
$\mathbb{R}^2$. -/
theorem not_continuous_offDiagJumpPresicMap : ¬ Continuous offDiagJumpPresicMap :=
  fun h ↦ not_continuousAt_offDiagJumpPresicMap h.continuousAt

end PresicWitnesses

end PaperLib
