module

public import PaperLib.Topology.MetricSpace.NegativeType.Basic

import PaperLib.Topology.MetricSpace.NegativeType.Schoenberg
import PaperLib.Topology.MetricSpace.NegativeType.Supremal
import PaperLib.Topology.MetricSpace.NegativeType.Ultrametric

/-!
# Generalized Roundness, Strict Invertibility, Sánchez's Minimum, and Negative-Type Gap

This module develops Enflo's generalized roundness, the Lennard–Tonge–Weston equivalence between
generalized roundness and $p$-negative type, invertibility and quadratic positivity of $p$-distance
operators under strict $p$-negative type, Sánchez's minimum characterization of the supremal
exponent $\wp(X)$, and the Doust–Weston $p$-negative type gap:

1. **Generalized roundness and maximal generalized roundness
   (`Metric.HasGeneralizedRoundness`, `Metric.maximalGeneralizedRoundness`)**:
   the double-simplex distance-power inequality of Enflo (1969) and Lennard–Tonge–Weston (1997),
   equivalent `rpow` formulation for $p > 0$, isometric pullback and equivalence invariance,
   $0$-generalized roundness, subsingleton spaces, and the maximal generalized roundness invariant
   in $[0, \infty]$.
2. **Lennard–Tonge–Weston equivalence and interval structure
   (`Metric.isPNegativeType_iff_hasGeneralizedRoundness`,
   `Metric.maximalGeneralizedRoundness_eq_supremalPNegativeType`,
   `Metric.hasGeneralizedRoundness_supremal`,
   `Metric.setOf_hasGeneralizedRoundness_eq_Icc`,
   `Metric.setOf_hasGeneralizedRoundness_eq_Ici`)**:
   equivalence of $p$-negative type and generalized roundness $p$ for $p \ge 0$ via integer
   multiplicity decompositions and rational zero-sum hyperplane approximation, equality of maximal
   generalized roundness with $\wp(X)$, attainment at finite $\wp(X)$, and the closed/ray interval
   characterizations $[0, \wp(X)]$ and $[0, \infty)$.
3. **Strict $p$-negative type invertibility, Li–Weston interval, and Sánchez's minimum formula
   (`Metric.IsStrictPNegativeType.ker_pDistLin_eq_bot`,
   `Metric.IsStrictPNegativeType.bijective_pDistLin`,
   `Metric.IsStrictPNegativeType.isUnit_det_pDistMatrix`,
   `Metric.IsStrictPNegativeType.inner_inv_pDistMatrix_allOnes_pos`,
   `Metric.isStrictPNegativeType_iff_lt_supremalPNegativeType`,
   `Metric.setOf_isStrictPNegativeType_eq_Ico`,
   `Metric.isLeast_sanchez_supremalPNegativeType`)**:
   nonsingularity of $D_p$ and strict positivity of $\langle D_p^{-1}\mathbf{1}, \mathbf{1}\rangle$
   on nontrivial finite metric spaces of strict $p$-negative type, the half-open strict interval
   $[0, \wp(X))$, and Sánchez's characterization of $\wp(X)$ as the least $p \ge 0$ where
   $\det(D_p) = 0$ or $\langle D_p^{-1}\mathbf{1}, \mathbf{1}\rangle = 0$.
4. **Doust–Weston $p$-negative type gap (`Metric.pNegativeTypeGap`,
   `Metric.isLeast_pNegativeTypeGap`,
   `Metric.pNegativeTypeGap_pos_iff_isStrictPNegativeType`)**:
   compactness attainment of $\Gamma_p(X)$ on the $\ell^1$-normalized zero-sum sphere and
   characterization of strict $p$-negative type by $\Gamma_p(X) > 0$.
5. **Concrete benchmarks**: exact evaluations of generalized roundness, Sánchez's minimum set,
   and the $p$-negative type gap on $\{0, 1\} \subset \mathbb{R}$ and $\{0, 1, 2\} \subset
   \mathbb{R}$ under standard Lean axioms.

## Main declarations

* `Metric.HasGeneralizedRoundness`, `Metric.hasGeneralizedRoundness_iff_rpow`,
  `Metric.hasGeneralizedRoundness_zero`, `Isometry.hasGeneralizedRoundness`,
  `IsometryEquiv.hasGeneralizedRoundness_iff`, `Metric.maximalGeneralizedRoundness`,
  `Isometry.maximalGeneralizedRoundness_le`, `IsometryEquiv.maximalGeneralizedRoundness_eq`.
* `Metric.isPNegativeType_iff_hasGeneralizedRoundness`,
  `Metric.maximalGeneralizedRoundness_eq_supremalPNegativeType`,
  `Metric.hasGeneralizedRoundness_supremal`,
  `Metric.setOf_hasGeneralizedRoundness_eq_Icc`,
  `Metric.setOf_hasGeneralizedRoundness_eq_Ici`.
* `Metric.IsStrictPNegativeType.ker_pDistLin_eq_bot`,
  `Metric.IsStrictPNegativeType.bijective_pDistLin`,
  `Metric.IsStrictPNegativeType.isUnit_det_pDistMatrix`,
  `Metric.IsStrictPNegativeType.inner_inv_pDistMatrix_allOnes_pos`,
  `Metric.isStrictPNegativeType_iff_lt_supremalPNegativeType`,
  `Metric.setOf_isStrictPNegativeType_eq_Ico`,
  `Metric.isLeast_sanchez_supremalPNegativeType`.
* `Metric.pNegativeTypeGap`, `IsometryEquiv.pNegativeTypeGap_eq`,
  `Metric.pNegativeTypeGap_nonneg`, `Metric.pNegativeTypeGap_mul_sum_abs_sq_add_le_zero`,
  `Metric.le_pNegativeTypeGap_of_forall`, `Metric.isLeast_pNegativeTypeGap`,
  `Metric.pNegativeTypeGap_pos_iff_isStrictPNegativeType`.
* `Metric.hasGeneralizedRoundness_pair_zero_one`,
  `Metric.maximalGeneralizedRoundness_pair_zero_one`,
  `Metric.pNegativeTypeGap_pair_zero_one`,
  `Metric.maximalGeneralizedRoundness_collinear_three`,
  `Metric.hasGeneralizedRoundness_collinear_three_iff`,
  `Metric.pNegativeTypeGap_one_collinear_three`,
  `Metric.pNegativeTypeGap_two_collinear_three`,
  `Metric.isLeast_sanchez_collinear_three`.

## References

* Ian Doust, Anthony Weston, *Beyond trees: the metric geometry of subsets of weighted Hamming
  cubes*, arXiv:2404.06684 (2024) (source licensed under CC BY 4.0).
-/

public section

open Matrix Set
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Generalized Roundness and Maximal Generalized Roundness -/

namespace Metric

/-- **Generalized roundness** (Enflo 1969; Lennard–Tonge–Weston 1997): a pseudometric space $X$
has generalized roundness $p \in \mathbb{R}$ if for every $N \in \mathbb{N}$ and all $N$-tuples
$a, b : \mathrm{Fin}\,N \to X$,
$$\sum_{0 \le i < j < N} d(a_i, a_j)^p + \sum_{0 \le i < j < N} d(b_i, b_j)^p
  \le \sum_{i=0}^{N-1} \sum_{j=0}^{N-1} d(a_i, b_j)^p,$$
with $d(u, v)^p$ interpreted via `Metric.distPow` ($0^0 = 0$). -/
def HasGeneralizedRoundness (p : ℝ) (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ (N : ℕ) (a b : Fin N → X),
    (∑ i : Fin N, ∑ j ∈ Finset.Ioi i, distPow p (a i) (a j)) +
      (∑ i : Fin N, ∑ j ∈ Finset.Ioi i, distPow p (b i) (b j)) ≤
      ∑ i : Fin N, ∑ j : Fin N, distPow p (a i) (b j)

/-- Definitional unfolding of `Metric.HasGeneralizedRoundness`. -/
theorem hasGeneralizedRoundness_def (p : ℝ) (X : Type*) [PseudoMetricSpace X] :
    HasGeneralizedRoundness p X =
      ∀ (N : ℕ) (a b : Fin N → X),
        (∑ i : Fin N, ∑ j ∈ Finset.Ioi i, distPow p (a i) (a j)) +
          (∑ i : Fin N, ∑ j ∈ Finset.Ioi i, distPow p (b i) (b j)) ≤
          ∑ i : Fin N, ∑ j : Fin N, distPow p (a i) (b j) := by rfl

/-- Characterization of `Metric.HasGeneralizedRoundness` via double-simplex configurations. -/
@[simp, grind =]
theorem hasGeneralizedRoundness_iff {p : ℝ} {X : Type*} [PseudoMetricSpace X] :
    HasGeneralizedRoundness p X ↔
      ∀ (N : ℕ) (a b : Fin N → X),
        (∑ i : Fin N, ∑ j ∈ Finset.Ioi i, distPow p (a i) (a j)) +
          (∑ i : Fin N, ∑ j ∈ Finset.Ioi i, distPow p (b i) (b j)) ≤
          ∑ i : Fin N, ∑ j : Fin N, distPow p (a i) (b j) := by rfl

/-- For strictly positive exponents $p > 0$, `Metric.HasGeneralizedRoundness p X` is equivalent to
the double-simplex inequality written directly with real powers $\mathrm{dist}(u, v)^p$. -/
theorem hasGeneralizedRoundness_iff_rpow {p : ℝ} {X : Type*} [PseudoMetricSpace X] (hp : 0 < p) :
    HasGeneralizedRoundness p X ↔
      ∀ (N : ℕ) (a b : Fin N → X),
        (∑ i : Fin N, ∑ j ∈ Finset.Ioi i, dist (a i) (a j) ^ p) +
          (∑ i : Fin N, ∑ j ∈ Finset.Ioi i, dist (b i) (b j) ^ p) ≤
          ∑ i : Fin N, ∑ j : Fin N, dist (a i) (b j) ^ p := by
  simp_rw [hasGeneralizedRoundness_iff, distPow_of_pos hp]

/-- Every subsingleton pseudometric space has generalized roundness $p$ for all
$p \in \mathbb{R}$. -/
theorem hasGeneralizedRoundness_of_subsingleton {X : Type*} [PseudoMetricSpace X] [Subsingleton X]
    (p : ℝ) : HasGeneralizedRoundness p X := fun _ a b ↦ by
  have h1 : ∀ u v : X, distPow p u v = 0 := fun u v ↦ by
    rw [Subsingleton.elim u v, distPow_self]
  simp [h1]

/-- **Maximal generalized roundness** of a pseudometric space $X$: the supremum in
$\mathbb{R}_{\ge 0}^\infty$ of all nonnegative exponents $p \ge 0$ for which $X$ has generalized
roundness $p$. -/
noncomputable def maximalGeneralizedRoundness (X : Type*) [PseudoMetricSpace X] : ℝ≥0∞ :=
  sSup {q : ℝ≥0∞ | ∃ p : ℝ, 0 ≤ p ∧ HasGeneralizedRoundness p X ∧ q = ENNReal.ofReal p}

/-- Definitional unfolding of `Metric.maximalGeneralizedRoundness`. -/
theorem maximalGeneralizedRoundness_def (X : Type*) [PseudoMetricSpace X] :
    maximalGeneralizedRoundness X =
      sSup {q : ℝ≥0∞ | ∃ p : ℝ, 0 ≤ p ∧ HasGeneralizedRoundness p X ∧ q = ENNReal.ofReal p} := by
  rfl

end Metric

namespace Isometry

/-- Pullback of generalized roundness along an isometric embedding between pseudometric spaces. -/
theorem hasGeneralizedRoundness {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) {p : ℝ} (hY : Metric.HasGeneralizedRoundness p Y) :
    Metric.HasGeneralizedRoundness p X := fun N a b ↦ by
  simpa only [Function.comp_apply, hf.distPow_comp] using hY N (f ∘ a) (f ∘ b)

/-- Contravariant monotonicity of maximal generalized roundness along isometric embeddings. -/
theorem maximalGeneralizedRoundness_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) :
    Metric.maximalGeneralizedRoundness Y ≤ Metric.maximalGeneralizedRoundness X := by
  rw [Metric.maximalGeneralizedRoundness_def, Metric.maximalGeneralizedRoundness_def]
  refine sSup_le ?_
  rintro _ ⟨p, hp, hY, rfl⟩
  exact le_sSup ⟨p, hp, hf.hasGeneralizedRoundness hY, rfl⟩

end Isometry

namespace IsometryEquiv

/-- Isometric equivalences preserve generalized roundness. -/
theorem hasGeneralizedRoundness_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) {p : ℝ} :
    Metric.HasGeneralizedRoundness p X ↔ Metric.HasGeneralizedRoundness p Y :=
  ⟨e.symm.isometry.hasGeneralizedRoundness, e.isometry.hasGeneralizedRoundness⟩

/-- Isometric equivalences preserve maximal generalized roundness. -/
theorem maximalGeneralizedRoundness_eq {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) :
    Metric.maximalGeneralizedRoundness X = Metric.maximalGeneralizedRoundness Y :=
  le_antisymm e.symm.isometry.maximalGeneralizedRoundness_le
    e.isometry.maximalGeneralizedRoundness_le

end IsometryEquiv

/-! ### Lennard–Tonge–Weston Equivalence and Interval Structure -/

namespace Metric

section LennardTongeWeston

private noncomputable def basisVec {ι : Type*} (w : ι) : EuclideanSpace ℝ ι := by
  classical
  exact WithLp.toLp 2 fun z ↦ if z = w then (1 : ℝ) else 0

private lemma ofLp_basisVec_self {ι : Type*} (w : ι) : (basisVec w).ofLp w = 1 := by
  unfold basisVec; classical simp

private lemma ofLp_basisVec_of_ne {ι : Type*} {z w : ι} (h : z ≠ w) :
    (basisVec w).ofLp z = 0 := by
  unfold basisVec; classical simp [h]

private lemma sum_ofLp_basisVec {ι : Type*} [Fintype ι] (w : ι) :
    ∑ z : ι, (basisVec w).ofLp z = 1 := by
  unfold basisVec; classical simp

private lemma inner_basisVec_allOnes {ι : Type*} [Fintype ι] (w : ι) :
    ⟪basisVec w, EuclideanSpace.allOnes ι⟫_ℝ = 1 := by
  rw [EuclideanSpace.inner_allOnes_right, sum_ofLp_basisVec]

private lemma inner_pDistLin_basisVec {X : Type*} [PseudoMetricSpace X] [Fintype X] (p : ℝ)
    (u v : X) : ⟪pDistLin p X (basisVec u), basisVec v⟫_ℝ = distPow p v u := by
  unfold basisVec
  classical
  rw [inner_pDistLin_eq_sum]
  have h1 : ∀ x : X, (∑ y : X, distPow p x y * (if y = u then (1 : ℝ) else 0) *
      (if x = v then (1 : ℝ) else 0)) = if x = v then distPow p x u else 0 := fun x ↦ by
    by_cases hx : x = v <;> simp [hx]
  simp_rw [h1]
  simp

private lemma sum_univ_sum_univ_eq_two_mul_sum_Ioi {α : Type*} [Fintype α] [LinearOrder α]
    [LocallyFiniteOrderTop α]
    (f : α → α → ℝ) (hdiag : ∀ i, f i i = 0) (hsymm : ∀ i j, f i j = f j i) :
    (∑ i : α, ∑ j : α, f i j) = 2 * ∑ i : α, ∑ j ∈ Finset.Ioi i, f i j := by
  have hsplit : ∀ i j : α,
      f i j = (if i < j then f i j else 0) + (if j < i then f j i else 0) := fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, lt_asymm hij]
    · simp [hdiag i]
    · simp [hji, lt_asymm hji, hsymm i j]
  have hIoi : ∀ i : α, (∑ j : α, if i < j then f i j else 0) = ∑ j ∈ Finset.Ioi i, f i j :=
    fun i ↦ by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j; simp [Finset.mem_Ioi]
  calc
    (∑ i : α, ∑ j : α, f i j)
      = ∑ i : α, ∑ j : α, ((if i < j then f i j else 0) + (if j < i then f j i else 0)) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j
    _ = (∑ i : α, ∑ j : α, if i < j then f i j else 0) +
          ∑ i : α, ∑ j : α, if j < i then f j i else 0 := by
        simp_rw [Finset.sum_add_distrib]
    _ = (∑ i : α, ∑ j : α, if i < j then f i j else 0) +
          ∑ j : α, ∑ i : α, if j < i then f j i else 0 := by
        congr 1; exact Finset.sum_comm
    _ = 2 * ∑ i : α, ∑ j ∈ Finset.Ioi i, f i j := by
        simp_rw [hIoi]; ring

private lemma inner_pDistLin_sum_basisVec_sub {X : Type*} [PseudoMetricSpace X] [Fintype X]
    (p : ℝ) {N : ℕ} (a b : Fin N → X) :
    let ξ : EuclideanSpace ℝ X := (∑ i : Fin N, basisVec (a i)) - ∑ j : Fin N, basisVec (b j)
    ξ ∈ EuclideanSpace.zeroSumSubmodule X ∧
      ⟪pDistLin p X ξ, ξ⟫_ℝ =
        2 * ((∑ i : Fin N, ∑ j ∈ Finset.Ioi i, distPow p (a i) (a j)) +
          (∑ i : Fin N, ∑ j ∈ Finset.Ioi i, distPow p (b i) (b j)) -
          ∑ i : Fin N, ∑ j : Fin N, distPow p (a i) (b j)) := by
  intro ξ
  set A : EuclideanSpace ℝ X := ∑ i : Fin N, basisVec (a i)
  set B : EuclideanSpace ℝ X := ∑ j : Fin N, basisVec (b j)
  have hξ_eq : ξ = A - B := rfl
  refine ⟨?_, ?_⟩
  · rw [EuclideanSpace.mem_zeroSumSubmodule_iff_inner_allOnes, hξ_eq]
    simp only [A, B, inner_sub_left, sum_inner, inner_basisVec_allOnes, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sub_self]
  · have hAA : ⟪pDistLin p X A, A⟫_ℝ = ∑ i : Fin N, ∑ j : Fin N, distPow p (a i) (a j) := by
      simp only [A, map_sum, sum_inner, inner_sum, inner_pDistLin_basisVec]
    have hBB : ⟪pDistLin p X B, B⟫_ℝ = ∑ i : Fin N, ∑ j : Fin N, distPow p (b i) (b j) := by
      simp only [B, map_sum, sum_inner, inner_sum, inner_pDistLin_basisVec]
    have hAB : ⟪pDistLin p X A, B⟫_ℝ = ∑ i : Fin N, ∑ j : Fin N, distPow p (a i) (b j) := by
      simp only [A, B, map_sum, sum_inner, inner_sum, inner_pDistLin_basisVec]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ distPow_comm p (b j) (a i)
    have hBA : ⟪pDistLin p X B, A⟫_ℝ = ⟪pDistLin p X A, B⟫_ℝ := by
      rw [inner_pDistLin_left_eq_right, real_inner_comm]
    have hquad : ⟪pDistLin p X ξ, ξ⟫_ℝ =
        ⟪pDistLin p X A, A⟫_ℝ + ⟪pDistLin p X B, B⟫_ℝ - 2 * ⟪pDistLin p X A, B⟫_ℝ := by
      rw [hξ_eq]
      simp only [map_sub, inner_sub_left, inner_sub_right]
      rw [hBA]
      ring
    rw [hquad, hAA, hBB, hAB,
      sum_univ_sum_univ_eq_two_mul_sum_Ioi (fun i j ↦ distPow p (a i) (a j))
        (fun i ↦ distPow_self p (a i)) (fun i j ↦ distPow_comm p (a i) (a j)),
      sum_univ_sum_univ_eq_two_mul_sum_Ioi (fun i j ↦ distPow p (b i) (b j))
        (fun i ↦ distPow_self p (b i)) (fun i j ↦ distPow_comm p (b i) (b j))]
    ring

private lemma hasGeneralizedRoundness_of_isPNegativeType {X : Type*} [PseudoMetricSpace X]
    {p : ℝ} (h : IsPNegativeType p X) : HasGeneralizedRoundness p X := fun N a b ↦ by
  classical
  let s : Finset X := Finset.univ.image a ∪ Finset.univ.image b
  let a' : Fin N → s := fun i ↦ ⟨a i, Finset.mem_union_left _ (Finset.mem_image_of_mem a (by simp))⟩
  let b' : Fin N → s := fun j ↦
    ⟨b j, Finset.mem_union_right _ (Finset.mem_image_of_mem b (by simp))⟩
  obtain ⟨hmem, hquad⟩ := inner_pDistLin_sum_basisVec_sub (X := s) p a' b'
  have hle : ⟪pDistLin p s ((∑ i, basisVec (a' i)) - ∑ j, basisVec (b' j)),
      (∑ i, basisVec (a' i)) - ∑ j, basisVec (b' j)⟫_ℝ ≤ 0 :=
    isPNegativeType_iff.mp h s _ hmem
  have hdist : ∀ u v : s, distPow p u v = distPow p u.val v.val := fun u v ↦ by
    simp only [distPow_def, Subtype.dist_eq]
  simp_rw [hdist] at hquad
  rw [hquad] at hle
  linarith

/-- Every pseudometric space has generalized roundness $0$. -/
theorem hasGeneralizedRoundness_zero (X : Type*) [PseudoMetricSpace X] :
    HasGeneralizedRoundness 0 X :=
  hasGeneralizedRoundness_of_isPNegativeType (isPNegativeType_zero X)

private lemma exists_fin_tuples_of_int_zeroSum {ι : Type*} [Fintype ι] :
    ∀ (n : ℕ) (v : ι → ℤ), (∑ z : ι, v z = 0) →
      (∑ z : ι, (max (v z) 0).toNat = n) →
      ∃ a b : Fin n → ι,
        WithLp.toLp 2 (fun z : ι ↦ (v z : ℝ)) =
          (∑ i : Fin n, basisVec (a i)) - ∑ j : Fin n, basisVec (b j)
  | 0, v, hv, hn => by
    have hnonpos : ∀ z : ι, v z ≤ 0 := fun z ↦ by
      have hz0 : (max (v z) 0).toNat = 0 :=
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ z)).trans hn.le)
      omega
    have hv0 : ∀ z : ι, v z = 0 := fun z ↦
      (Finset.sum_eq_zero_iff_of_nonpos fun w _ ↦ hnonpos w).mp hv z (Finset.mem_univ z)
    refine ⟨Fin.elim0, Fin.elim0, ?_⟩
    ext z
    simp [hv0 z]
  | n + 1, v, hv, hn => by
    classical
    have hex_pos : ∃ zPos : ι, 0 < v zPos := by
      by_contra! hle
      have h0 : ∑ z : ι, (max (v z) 0).toNat = 0 :=
        Finset.sum_eq_zero fun z _ ↦ by have := hle z; omega
      omega
    obtain ⟨zPos, hzPos⟩ := hex_pos
    have hex_neg : ∃ zNeg : ι, v zNeg < 0 := by
      by_contra! hge
      have hpos : 0 < ∑ z : ι, v z :=
        Finset.sum_pos' (fun z _ ↦ hge z) ⟨zPos, Finset.mem_univ zPos, hzPos⟩
      omega
    obtain ⟨zNeg, hzNeg⟩ := hex_neg
    have hne : zPos ≠ zNeg := fun heq ↦ by subst heq; omega
    let v' : ι → ℤ := fun z ↦ v z - (if z = zPos then 1 else 0) + (if z = zNeg then 1 else 0)
    have hv'_sum : ∑ z : ι, v' z = 0 := by
      simp only [v', sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, hv,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hv'_pos : ∑ z : ι, (max (v' z) 0).toNat = n := by
      have hterm : ∀ z : ι,
          (max (v' z) 0).toNat + (if z = zPos then 1 else 0) = (max (v z) 0).toNat := fun z ↦ by
        by_cases h1 : z = zPos
        · subst h1; simp only [v', ↓reduceIte, hne]; omega
        · by_cases h2 : z = zNeg
          · subst h2; simp only [v', h1, ↓reduceIte]; omega
          · simp only [v', h1, h2, ↓reduceIte]; omega
      have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun z _ ↦ hterm z
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ zPos) h), hn] at hsum
      omega
    obtain ⟨a₀, b₀, hab₀⟩ := exists_fin_tuples_of_int_zeroSum n v' hv'_sum hv'_pos
    refine ⟨Fin.cons zPos a₀, Fin.cons zNeg b₀, ?_⟩
    ext z
    have hcoord := congr_fun (congr_arg WithLp.ofLp hab₀) z
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, WithLp.ofLp_sub, WithLp.ofLp_add, Pi.sub_apply,
      Pi.add_apply] at hcoord ⊢
    have hvz : (v z : ℝ) = (v' z : ℝ) + (basisVec zPos).ofLp z - (basisVec zNeg).ofLp z := by
      unfold basisVec
      simp only [v', Int.cast_add, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]
      ring
    linarith

private lemma inner_pDistLin_int_zeroSum_nonpos {X : Type*} [PseudoMetricSpace X] [Fintype X]
    {p : ℝ} (hgr : HasGeneralizedRoundness p X) (v : X → ℤ) (hv : ∑ z : X, v z = 0) :
    let η : EuclideanSpace ℝ X := WithLp.toLp 2 fun z ↦ (v z : ℝ)
    ⟪pDistLin p X η, η⟫_ℝ ≤ 0 := by
  intro η
  obtain ⟨a, b, hab⟩ := exists_fin_tuples_of_int_zeroSum (∑ z : X, (max (v z) 0).toNat) v hv rfl
  have hquad := (inner_pDistLin_sum_basisVec_sub p a b).2
  have hineq := hgr (∑ z : X, (max (v z) 0).toNat) a b
  dsimp only [η]
  rw [hab, hquad]
  linarith

private lemma isPNegativeType_of_hasGeneralizedRoundness {X : Type*} [PseudoMetricSpace X]
    {p : ℝ} (hgr : HasGeneralizedRoundness p X) : IsPNegativeType p X := by
  rw [isPNegativeType_iff]
  intro s ξ hξ
  rcases isEmpty_or_nonempty s with hemp | hne_s
  · have h0 : ξ = 0 := Subsingleton.elim _ _
    simp [h0]
  · classical
    obtain ⟨z₀⟩ := hne_s
    have : Nonempty s := ⟨z₀⟩
    have hgr_s : HasGeneralizedRoundness p s := isometry_subtypeVal.hasGeneralizedRoundness hgr
    have hcont : Continuous (fun η : EuclideanSpace ℝ s ↦ ⟪pDistLin p s η, η⟫_ℝ) :=
      (continuous_pDistQuad s).comp (Continuous.prodMk_right p)
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    rw [zero_add]
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt ε hε
    let K : ℝ := (Fintype.card s : ℝ) ^ 2 + 1
    have hK_pos : 0 < K := by positivity
    obtain ⟨M, hM_gt⟩ := exists_nat_gt (K / δ)
    have hM_pos_real : (0 : ℝ) < (M : ℝ) :=
      lt_of_le_of_lt (div_nonneg hK_pos.le hδ_pos.le) hM_gt
    let v : s → ℤ := fun z ↦
      if z = z₀ then -∑ w ∈ Finset.univ.erase z₀, ⌊(M : ℝ) * ξ.ofLp w⌋
      else ⌊(M : ℝ) * ξ.ofLp z⌋
    have hv_sum : ∑ z : s, v z = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₀)]
      have herase : ∑ w ∈ Finset.univ.erase z₀, v w =
          ∑ w ∈ Finset.univ.erase z₀, ⌊(M : ℝ) * ξ.ofLp w⌋ :=
        Finset.sum_congr rfl fun w hw ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hw)
      simp only [v, ↓reduceIte, herase, neg_add_cancel]
    let ζ : EuclideanSpace ℝ s := WithLp.toLp 2 fun z ↦ (v z : ℝ)
    let η : EuclideanSpace ℝ s := (M : ℝ)⁻¹ • ζ
    have hη_nonpos : ⟪pDistLin p s η, η⟫_ℝ ≤ 0 := by
      have hζ := inner_pDistLin_int_zeroSum_nonpos hgr_s v hv_sum
      have hscale : ⟪pDistLin p s η, η⟫_ℝ = ((M : ℝ)⁻¹) ^ 2 * ⟪pDistLin p s ζ, ζ⟫_ℝ := by
        simp only [η, map_smul, inner_smul_left, inner_smul_right, conj_trivial]; ring
      rw [hscale]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hζ
    have herr_other : ∀ w ∈ Finset.univ.erase z₀, |η.ofLp w - ξ.ofLp w| ≤ (1 : ℝ) / M := by
      intro w hw
      have hw_ne : w ≠ z₀ := Finset.ne_of_mem_erase hw
      have hvw : η.ofLp w = (⌊(M : ℝ) * ξ.ofLp w⌋ : ℝ) / M := by
        simp [η, ζ, v, hw_ne, div_eq_inv_mul]
      rw [hvw, abs_le]
      have hfl_le : (⌊(M : ℝ) * ξ.ofLp w⌋ : ℝ) ≤ (M : ℝ) * ξ.ofLp w := Int.floor_le _
      have hfl_gt : (M : ℝ) * ξ.ofLp w - 1 < (⌊(M : ℝ) * ξ.ofLp w⌋ : ℝ) := by
        linarith [Int.lt_floor_add_one ((M : ℝ) * ξ.ofLp w)]
      constructor
      · calc -(1 / (M : ℝ)) = (-1 : ℝ) / M := by ring
          _ ≤ ((⌊(M : ℝ) * ξ.ofLp w⌋ : ℝ) - (M : ℝ) * ξ.ofLp w) / M :=
              div_le_div_of_nonneg_right (by linarith) hM_pos_real.le
          _ = (⌊(M : ℝ) * ξ.ofLp w⌋ : ℝ) / M - ξ.ofLp w := by
              field_simp [hM_pos_real.ne']
      · rw [sub_le_iff_le_add, div_le_iff₀ hM_pos_real]
        rw [add_mul, one_div_mul_cancel hM_pos_real.ne']
        linarith
    have herr_z0 : |η.ofLp z₀ - ξ.ofLp z₀| ≤ (Fintype.card s : ℝ) / M := by
      have hξ_sum := EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₀)] at hξ_sum
      have hξ_z0 : ξ.ofLp z₀ = -∑ w ∈ Finset.univ.erase z₀, ξ.ofLp w :=
        eq_neg_of_add_eq_zero_left hξ_sum
      have hη_sum : ∑ z : s, η.ofLp z = 0 := by
        simp only [η, ζ, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        have hv_cast : (∑ z : s, (v z : ℝ)) = ((∑ z : s, v z : ℤ) : ℝ) :=
          (Int.cast_sum Finset.univ v).symm
        rw [hv_cast, hv_sum, Int.cast_zero, mul_zero]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₀)] at hη_sum
      have hη_z0 : η.ofLp z₀ = -∑ w ∈ Finset.univ.erase z₀, η.ofLp w :=
        eq_neg_of_add_eq_zero_left hη_sum
      have hdiff : η.ofLp z₀ - ξ.ofLp z₀ = -∑ w ∈ Finset.univ.erase z₀, (η.ofLp w - ξ.ofLp w) := by
        rw [hη_z0, hξ_z0, neg_sub_neg, Finset.sum_sub_distrib, neg_sub]
      rw [hdiff, abs_neg]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum herr_other).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      refine div_le_div_of_nonneg_right ?_ hM_pos_real.le
      exact_mod_cast (Finset.card_erase_le (s := Finset.univ) (a := z₀)).trans (by simp)
    have hnorm_lt : dist η ξ < δ := by
      rw [dist_eq_norm]
      have hle_l1 : ‖η - ξ‖ ≤ ∑ z : s, |(η - ξ).ofLp z| := by
        refine (sq_le_sq₀ (norm_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp ?_
        rw [EuclideanSpace.real_norm_sq_eq]
        have hsq_sum : (∑ z : s, |(η - ξ).ofLp z|) ^ 2 =
            ∑ z : s, ∑ w : s, |(η - ξ).ofLp z| * |(η - ξ).ofLp w| := by
          rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
        rw [hsq_sum]
        refine Finset.sum_le_sum fun z _ ↦ ?_
        have hsingle := Finset.single_le_sum
          (f := fun w : s ↦ |(η - ξ).ofLp z| * |(η - ξ).ofLp w|)
          (fun w _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ z)
        simpa [sq_abs, sq] using hsingle
      have hl1_le : (∑ z : s, |(η - ξ).ofLp z|) ≤ K / M := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₀)]
        have hcard_ge : (1 : ℝ) ≤ Fintype.card s := by
          exact_mod_cast Fintype.card_pos (α := s)
        have herase_le : (∑ w ∈ Finset.univ.erase z₀, |(η - ξ).ofLp w|) ≤
            (Fintype.card s : ℝ) / M := by
          refine (Finset.sum_le_sum fun w hw ↦ herr_other w hw).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
          refine div_le_div_of_nonneg_right ?_ hM_pos_real.le
          exact_mod_cast (Finset.card_erase_le (s := Finset.univ) (a := z₀)).trans (by simp)
        have hz0_le : |(η - ξ).ofLp z₀| ≤ (Fintype.card s : ℝ) / M := herr_z0
        have htwo : (Fintype.card s : ℝ) / M + (Fintype.card s : ℝ) / M =
            2 * (Fintype.card s : ℝ) / M := by ring
        have hsum_le : |(η - ξ).ofLp z₀| + (∑ w ∈ Finset.univ.erase z₀, |(η - ξ).ofLp w|) ≤
            2 * (Fintype.card s : ℝ) / M := by
          linarith
        refine hsum_le.trans (div_le_div_of_nonneg_right ?_ hM_pos_real.le)
        dsimp [K]
        nlinarith
      have hKM_lt : K / (M : ℝ) < δ :=
        (div_lt_iff₀ hM_pos_real).mpr ((div_lt_iff₀ hδ_pos).mp hM_gt |>.trans_eq (mul_comm _ _))
      exact (hle_l1.trans hl1_le).trans_lt hKM_lt
    have hclose := Real.dist_eq _ _ ▸ hball hnorm_lt
    linarith [abs_lt.mp hclose]

/-- **Lennard–Tonge–Weston equivalence** (1997): for every nonnegative exponent $p \ge 0$, a
pseudometric space $X$ has $p$-negative type if and only if $X$ has generalized roundness $p$. -/
theorem isPNegativeType_iff_hasGeneralizedRoundness {X : Type*} [PseudoMetricSpace X] {p : ℝ}
    (hp : 0 ≤ p) : IsPNegativeType p X ↔ HasGeneralizedRoundness p X := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · exact iff_of_true (isPNegativeType_zero X) (hasGeneralizedRoundness_zero X)
  · rw [hasGeneralizedRoundness_iff_rpow hp_pos]
    simpa only [← hasGeneralizedRoundness_iff_rpow hp_pos] using
      ⟨hasGeneralizedRoundness_of_isPNegativeType (X := X) (p := p),
        isPNegativeType_of_hasGeneralizedRoundness (X := X) (p := p)⟩

/-- Maximal generalized roundness coincides with supremal $p$-negative type $\wp(X)$ on every
pseudometric space $X$. -/
theorem maximalGeneralizedRoundness_eq_supremalPNegativeType (X : Type*) [PseudoMetricSpace X] :
    maximalGeneralizedRoundness X = supremalPNegativeType X := by
  rw [maximalGeneralizedRoundness_def, supremalPNegativeType_def]
  congr 1
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  refine ⟨fun ⟨p, hp, hgr, hq⟩ ↦
    ⟨p, ⟨hp, (isPNegativeType_iff_hasGeneralizedRoundness hp).mpr hgr⟩, hq.symm⟩,
    fun ⟨p, ⟨hp, hnt⟩, hq⟩ ↦
      ⟨p, hp, (isPNegativeType_iff_hasGeneralizedRoundness hp).mp hnt, hq.symm⟩⟩

/-- When the maximal generalized roundness of $X$ is finite, $X$ attains generalized roundness at
`(maximalGeneralizedRoundness X).toReal`. -/
theorem hasGeneralizedRoundness_supremal {X : Type*} [PseudoMetricSpace X]
    (h : maximalGeneralizedRoundness X ≠ ⊤) :
    HasGeneralizedRoundness (maximalGeneralizedRoundness X).toReal X := by
  rw [maximalGeneralizedRoundness_eq_supremalPNegativeType] at h ⊢
  exact (isPNegativeType_iff_hasGeneralizedRoundness ENNReal.toReal_nonneg).mp
    (isPNegativeType_supremalPNegativeType h)

/-- When the maximal generalized roundness of $X$ is finite, the set of nonnegative generalized
roundness exponents of $X$ is the closed interval $[0, \wp(X)]$. -/
theorem setOf_hasGeneralizedRoundness_eq_Icc {X : Type*} [PseudoMetricSpace X]
    (h : maximalGeneralizedRoundness X ≠ ⊤) :
    {p : ℝ | 0 ≤ p ∧ HasGeneralizedRoundness p X} =
      Set.Icc 0 (maximalGeneralizedRoundness X).toReal := by
  have hset : {p : ℝ | 0 ≤ p ∧ HasGeneralizedRoundness p X} =
      {p : ℝ | 0 ≤ p ∧ IsPNegativeType p X} := by
    ext p
    simp only [Set.mem_ofPred_eq]
    exact and_congr_right fun hp ↦ (isPNegativeType_iff_hasGeneralizedRoundness hp).symm
  rw [maximalGeneralizedRoundness_eq_supremalPNegativeType] at h ⊢
  rw [hset, setOf_isPNegativeType_eq_Icc h]

/-- When the maximal generalized roundness of $X$ is $\infty$, the set of nonnegative generalized
roundness exponents of $X$ is the closed ray $[0, \infty)$. -/
theorem setOf_hasGeneralizedRoundness_eq_Ici {X : Type*} [PseudoMetricSpace X]
    (h : maximalGeneralizedRoundness X = ⊤) :
    {p : ℝ | 0 ≤ p ∧ HasGeneralizedRoundness p X} = Set.Ici 0 := by
  have hset : {p : ℝ | 0 ≤ p ∧ HasGeneralizedRoundness p X} =
      {p : ℝ | 0 ≤ p ∧ IsPNegativeType p X} := by
    ext p
    simp only [Set.mem_ofPred_eq]
    exact and_congr_right fun hp ↦ (isPNegativeType_iff_hasGeneralizedRoundness hp).symm
  rw [maximalGeneralizedRoundness_eq_supremalPNegativeType] at h
  rw [hset, setOf_isPNegativeType_eq_Ici h]

end LennardTongeWeston

/-! ### Strict $p$-Negative Type Invertibility, Li–Weston Interval, and Sánchez's Minimum -/

section StrictInvertibilityAndSanchez

private noncomputable def midpointVec {X : Type*} (x₀ x₁ : X) : EuclideanSpace ℝ X :=
  (2⁻¹ : ℝ) • (basisVec x₀ + basisVec x₁)

private lemma midpointVec_props {X : Type*} [MetricSpace X] [Fintype X] (p : ℝ) (x₀ x₁ : X) :
    ⟪midpointVec x₀ x₁, EuclideanSpace.allOnes X⟫_ℝ = 1 ∧
      ⟪pDistLin p X (midpointVec x₀ x₁), midpointVec x₀ x₁⟫_ℝ = (1 / 2 : ℝ) * distPow p x₀ x₁ := by
  refine ⟨?_, ?_⟩
  · simp only [midpointVec, inner_smul_left, inner_add_left, inner_basisVec_allOnes, conj_trivial]
    norm_num
  · simp only [midpointVec, map_smul, map_add, inner_smul_left, inner_smul_right, inner_add_left,
      inner_add_right, inner_pDistLin_basisVec, conj_trivial, distPow_self, distPow_comm p x₁ x₀]
    ring

/-- On a nontrivial finite metric space $X$ of strict $p$-negative type, the Euclidean $p$-distance
operator $D_p$ has trivial kernel. -/
theorem IsStrictPNegativeType.ker_pDistLin_eq_bot {X : Type*} [MetricSpace X] [Fintype X]
    [Nontrivial X] {p : ℝ} (h : IsStrictPNegativeType p X) :
    LinearMap.ker (pDistLin p X) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro ξ hker
  by_contra hξ_ne
  rw [LinearMap.mem_ker] at hker
  have hnot_mem : ξ ∉ EuclideanSpace.zeroSumSubmodule X := fun hmem ↦ by
    have hlt := (isStrictPNegativeType_fintype_iff.mp h) ξ hmem hξ_ne
    rw [hker, inner_zero_left] at hlt
    exact lt_irrefl 0 hlt
  have hs_ne : ⟪ξ, EuclideanSpace.allOnes X⟫_ℝ ≠ 0 := by
    rwa [EuclideanSpace.mem_zeroSumSubmodule_iff_inner_allOnes] at hnot_mem
  set s : ℝ := ⟪ξ, EuclideanSpace.allOnes X⟫_ℝ
  let ξ' : EuclideanSpace ℝ X := s⁻¹ • ξ
  have hξ'_ker : pDistLin p X ξ' = 0 := by simp [ξ', hker]
  have hξ'_one : ⟪ξ', EuclideanSpace.allOnes X⟫_ℝ = 1 := by
    simp [ξ', inner_smul_left, s, inv_mul_cancel₀ hs_ne]
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  obtain ⟨hu_one, hu_quad⟩ := midpointVec_props p x₀ x₁
  have hmem : ξ' - midpointVec x₀ x₁ ∈ EuclideanSpace.zeroSumSubmodule X := by
    rw [EuclideanSpace.mem_zeroSumSubmodule_iff_inner_allOnes, inner_sub_left, hξ'_one, hu_one,
      sub_self]
  have hle : ⟪pDistLin p X (ξ' - midpointVec x₀ x₁), ξ' - midpointVec x₀ x₁⟫_ℝ ≤ 0 :=
    (isPNegativeType_fintype_iff.mp h.isPNegativeType) (ξ' - midpointVec x₀ x₁) hmem
  have huξ' : ⟪pDistLin p X (midpointVec x₀ x₁), ξ'⟫_ℝ = 0 := by
    rw [inner_pDistLin_left_eq_right, hξ'_ker, inner_zero_right]
  have hquad : ⟪pDistLin p X (ξ' - midpointVec x₀ x₁), ξ' - midpointVec x₀ x₁⟫_ℝ =
      (1 / 2 : ℝ) * distPow p x₀ x₁ := by
    simp only [map_sub, inner_sub_left, inner_sub_right, hξ'_ker, inner_zero_left, huξ', hu_quad]
    ring
  have hd_pos : 0 < distPow p x₀ x₁ := distPow_pos_of_ne p hne
  linarith

/-- On a nontrivial finite metric space $X$ of strict $p$-negative type, the Euclidean $p$-distance
operator $D_p$ is bijective. -/
theorem IsStrictPNegativeType.bijective_pDistLin {X : Type*} [MetricSpace X] [Fintype X]
    [Nontrivial X] {p : ℝ} (h : IsStrictPNegativeType p X) :
    Function.Bijective (pDistLin p X) := by
  have hinj : Function.Injective (pDistLin p X) := LinearMap.ker_eq_bot.mp h.ker_pDistLin_eq_bot
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- On a nontrivial finite metric space $X$ of strict $p$-negative type, the determinant
$\det(D_p)$ is a unit in $\mathbb{R}$. -/
theorem IsStrictPNegativeType.isUnit_det_pDistMatrix {X : Type*} [MetricSpace X] [Fintype X]
    [DecidableEq X] [Nontrivial X] {p : ℝ} (h : IsStrictPNegativeType p X) :
    IsUnit (pDistMatrix p X).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet0
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let ξ : EuclideanSpace ℝ X := WithLp.toLp 2 v
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ hv_ne (congr_arg WithLp.ofLp h0)
  have hξ_ker : ξ ∈ LinearMap.ker (pDistLin p X) := by
    rw [LinearMap.mem_ker, pDistLin_eq_toEuclideanLin]
    ext x
    exact congr_fun hv_mul x
  rw [h.ker_pDistLin_eq_bot, Submodule.mem_bot] at hξ_ker
  exact hξ_ne hξ_ker

/-- On a nontrivial finite metric space $X$ of strict $p$-negative type, the inverse $p$-distance
quadratic value $\langle D_p^{-1}\mathbf{1}, \mathbf{1}\rangle$ is strictly positive. -/
theorem IsStrictPNegativeType.inner_inv_pDistMatrix_allOnes_pos {X : Type*} [MetricSpace X]
    [Fintype X] [DecidableEq X] [Nontrivial X] {p : ℝ} (h : IsStrictPNegativeType p X) :
    0 < ⟪Matrix.toEuclideanLin (pDistMatrix p X)⁻¹ (EuclideanSpace.allOnes X),
      EuclideanSpace.allOnes X⟫_ℝ := by
  set M : Matrix X X ℝ := pDistMatrix p X
  have hdet : IsUnit M.det := h.isUnit_det_pDistMatrix
  set b : EuclideanSpace ℝ X := Matrix.toEuclideanLin M⁻¹ (EuclideanSpace.allOnes X)
  have hb_eq : pDistLin p X b = EuclideanSpace.allOnes X := by
    rw [pDistLin_eq_toEuclideanLin]
    ext x
    change (M.mulVec (M⁻¹.mulVec (EuclideanSpace.allOnes X).ofLp)) x =
      (EuclideanSpace.allOnes X).ofLp x
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  have hb_ne : b ≠ 0 := fun hb0 ↦ by
    have h1 : (pDistLin p X b).ofLp x₀ = 1 := by rw [hb_eq]; simp
    rw [hb0, map_zero, WithLp.ofLp_zero, Pi.zero_apply] at h1
    norm_num at h1
  set s : ℝ := ⟪b, EuclideanSpace.allOnes X⟫_ℝ
  have hs_ne : s ≠ 0 := fun hs0 ↦ by
    have hb_mem : b ∈ EuclideanSpace.zeroSumSubmodule X :=
      EuclideanSpace.mem_zeroSumSubmodule_iff_inner_allOnes.mpr hs0
    have hlt := (isStrictPNegativeType_fintype_iff.mp h) b hb_mem hb_ne
    rw [hb_eq, real_inner_comm] at hlt
    exact hlt.ne hs0
  let b' : EuclideanSpace ℝ X := s⁻¹ • b
  have hb'_eq : pDistLin p X b' = s⁻¹ • EuclideanSpace.allOnes X := by
    simp [b', hb_eq]
  have hb'_one : ⟪b', EuclideanSpace.allOnes X⟫_ℝ = 1 := by
    simp [b', inner_smul_left, s, inv_mul_cancel₀ hs_ne]
  obtain ⟨hu_one, hu_quad⟩ := midpointVec_props p x₀ x₁
  have hmem : b' - midpointVec x₀ x₁ ∈ EuclideanSpace.zeroSumSubmodule X := by
    rw [EuclideanSpace.mem_zeroSumSubmodule_iff_inner_allOnes, inner_sub_left, hb'_one, hu_one,
      sub_self]
  have hle : ⟪pDistLin p X (b' - midpointVec x₀ x₁), b' - midpointVec x₀ x₁⟫_ℝ ≤ 0 :=
    (isPNegativeType_fintype_iff.mp h.isPNegativeType) (b' - midpointVec x₀ x₁) hmem
  have hb'b' : ⟪pDistLin p X b', b'⟫_ℝ = s⁻¹ := by
    rw [hb'_eq, inner_smul_left, real_inner_comm, hb'_one]; simp
  have hb'u : ⟪pDistLin p X b', midpointVec x₀ x₁⟫_ℝ = s⁻¹ := by
    rw [hb'_eq, inner_smul_left, real_inner_comm, hu_one]; simp
  have hub' : ⟪pDistLin p X (midpointVec x₀ x₁), b'⟫_ℝ = s⁻¹ := by
    rw [inner_pDistLin_left_eq_right, real_inner_comm, hb'u]
  have hquad : ⟪pDistLin p X (b' - midpointVec x₀ x₁), b' - midpointVec x₀ x₁⟫_ℝ =
      -s⁻¹ + (1 / 2 : ℝ) * distPow p x₀ x₁ := by
    simp only [map_sub, inner_sub_left, inner_sub_right, hb'b', hb'u, hub', hu_quad]
    ring
  have hd_pos : 0 < distPow p x₀ x₁ := distPow_pos_of_ne p hne
  have hsinv_pos : 0 < s⁻¹ := by linarith
  exact inv_pos.mp hsinv_pos

/-- **Li–Weston strict interval equivalence**: on a finite metric space $X$, for every $p \ge 0$,
$X$ has strict $p$-negative type if and only if $\mathrm{ofReal}(p) < \wp(X)$. -/
theorem isStrictPNegativeType_iff_lt_supremalPNegativeType {X : Type*} [MetricSpace X] [Finite X]
    {p : ℝ} (hp : 0 ≤ p) :
    IsStrictPNegativeType p X ↔ ENNReal.ofReal p < supremalPNegativeType X := by
  refine ⟨fun hstrict ↦ ?_, isStrictPNegativeType_of_lt_supremalPNegativeType hp⟩
  have hle : ENNReal.ofReal p ≤ supremalPNegativeType X :=
    le_supremalPNegativeType_of_isPNegativeType hstrict.isPNegativeType
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have htop : supremalPNegativeType X ≠ ⊤ := by
    rw [← heq]
    exact ENNReal.ofReal_ne_top
  have htoReal : (supremalPNegativeType X).toReal = p := by
    rw [← heq, ENNReal.toReal_ofReal hp]
  exact not_isStrictPNegativeType_supremalPNegativeType htop (htoReal ▸ hstrict)

/-- On a finite metric space $X$ with $\wp(X) < \infty$, the set of nonnegative strict
$p$-negative-type exponents is the half-open interval $[0, \wp(X))$. -/
theorem setOf_isStrictPNegativeType_eq_Ico {X : Type*} [MetricSpace X] [Finite X]
    (h : supremalPNegativeType X ≠ ⊤) :
    {p : ℝ | 0 ≤ p ∧ IsStrictPNegativeType p X} =
      Set.Ico 0 (supremalPNegativeType X).toReal := by
  set wp : ℝ := (supremalPNegativeType X).toReal
  have hwp : ENNReal.ofReal wp = supremalPNegativeType X := ofReal_toReal_supremalPNegativeType h
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_Ico]
  refine and_congr_right fun hp ↦ ?_
  rw [isStrictPNegativeType_iff_lt_supremalPNegativeType hp, ← hwp]
  refine ⟨fun hlt ↦ ?_, fun hlt ↦
    (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hp hlt)).mpr hlt⟩
  by_contra! hge
  exact hlt.not_ge (ENNReal.ofReal_le_ofReal hge)

/-- **Sánchez's minimum formula for $\wp(X)$** (2013): on a finite metric space $X$ with
$\wp(X) < \infty$, the supremal exponent $\wp(X)$ is the least $p \ge 0$ such that either
$\det(D_p) = 0$ or $\langle D_p^{-1}\mathbf{1}, \mathbf{1}\rangle = 0$. -/
theorem isLeast_sanchez_supremalPNegativeType {X : Type*} [MetricSpace X] [Fintype X]
    [DecidableEq X] (h : supremalPNegativeType X ≠ ⊤) :
    IsLeast {p : ℝ | 0 ≤ p ∧ ((pDistMatrix p X).det = 0 ∨
      ⟪Matrix.toEuclideanLin (pDistMatrix p X)⁻¹ (EuclideanSpace.allOnes X),
        EuclideanSpace.allOnes X⟫_ℝ = 0)}
      (supremalPNegativeType X).toReal := by
  have : Nontrivial X := nontrivial_of_supremalPNegativeType_ne_top h
  set w : ℝ := (supremalPNegativeType X).toReal
  refine ⟨⟨ENNReal.toReal_nonneg, ?_⟩, fun p ⟨hp, hor⟩ ↦ ?_⟩
  · by_cases hdet : (pDistMatrix w X).det = 0
    · exact Or.inl hdet
    · refine Or.inr ?_
      have hunit : IsUnit (pDistMatrix w X).det := isUnit_iff_ne_zero.mpr hdet
      exact EuclideanSpace.mem_zeroSumSubmodule_iff_inner_allOnes.mp
        (sanchez_matrix_inv_at_supremal h hunit).1
  · by_contra! hlt
    have hofReal_lt : ENNReal.ofReal p < supremalPNegativeType X := by
      rw [← ofReal_toReal_supremalPNegativeType h]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hp hlt)).mpr hlt
    have hstrict : IsStrictPNegativeType p X :=
      isStrictPNegativeType_of_lt_supremalPNegativeType hp hofReal_lt
    rcases hor with hdet0 | hinner0
    · exact (isUnit_iff_ne_zero.mp hstrict.isUnit_det_pDistMatrix) hdet0
    · exact hstrict.inner_inv_pDistMatrix_allOnes_pos.ne' hinner0

end StrictInvertibilityAndSanchez

/-! ### Doust–Weston $p$-Negative Type Gap -/

/-- **Doust–Weston $p$-negative type gap** (2008) of a finite pseudometric space $X$: the supremum
of all $\Gamma \ge 0$ such that
$$\Gamma \Bigl(\sum_{x \in X} |\xi_x|\Bigr)^2 + 2 \langle D_p \xi, \xi \rangle \le 0$$
for every zero-sum vector $\xi \in F_0(X)$. -/
noncomputable def pNegativeTypeGap (p : ℝ) (X : Type*) [PseudoMetricSpace X] [Fintype X] : ℝ :=
  sSup {Γ : ℝ | 0 ≤ Γ ∧ ∀ ξ ∈ EuclideanSpace.zeroSumSubmodule X,
    Γ * (∑ x : X, |ξ.ofLp x|) ^ 2 + 2 * ⟪pDistLin p X ξ, ξ⟫_ℝ ≤ 0}

/-- Definitional unfolding of `Metric.pNegativeTypeGap`. -/
theorem pNegativeTypeGap_def (p : ℝ) (X : Type*) [PseudoMetricSpace X] [Fintype X] :
    pNegativeTypeGap p X =
      sSup {Γ : ℝ | 0 ≤ Γ ∧ ∀ ξ ∈ EuclideanSpace.zeroSumSubmodule X,
        Γ * (∑ x : X, |ξ.ofLp x|) ^ 2 + 2 * ⟪pDistLin p X ξ, ξ⟫_ℝ ≤ 0} := by rfl

private lemma pNegativeTypeGap_forall_transfer {A B : Type*} [PseudoMetricSpace A]
    [PseudoMetricSpace B] [Fintype A] [Fintype B] (f : A ≃ᵢ B) (p Γ : ℝ)
    (hA : ∀ ξ ∈ EuclideanSpace.zeroSumSubmodule A,
      Γ * (∑ x : A, |ξ.ofLp x|) ^ 2 + 2 * ⟪pDistLin p A ξ, ξ⟫_ℝ ≤ 0) :
    ∀ η ∈ EuclideanSpace.zeroSumSubmodule B,
      Γ * (∑ y : B, |η.ofLp y|) ^ 2 + 2 * ⟪pDistLin p B η, η⟫_ℝ ≤ 0 := by
  intro η hη
  let ξ : EuclideanSpace ℝ A := WithLp.toLp 2 (η.ofLp ∘ f)
  have hξ_mem : ξ ∈ EuclideanSpace.zeroSumSubmodule A := by
    rw [EuclideanSpace.mem_zeroSumSubmodule_iff]
    exact (f.toEquiv.sum_comp η.ofLp).trans (EuclideanSpace.mem_zeroSumSubmodule_iff.mp hη)
  have hl1 : (∑ x : A, |ξ.ofLp x|) = ∑ y : B, |η.ofLp y| :=
    f.toEquiv.sum_comp fun y ↦ |η.ofLp y|
  have hquad : ⟪pDistLin p A ξ, ξ⟫_ℝ = ⟪pDistLin p B η, η⟫_ℝ := by
    rw [inner_pDistLin_self, inner_pDistLin_self]
    refine Fintype.sum_equiv f.toEquiv
      (fun x₁ ↦ ∑ x₂ : A, distPow p x₁ x₂ * ξ.ofLp x₁ * ξ.ofLp x₂)
      (fun y₁ ↦ ∑ y₂ : B, distPow p y₁ y₂ * η.ofLp y₁ * η.ofLp y₂) fun x₁ ↦ ?_
    refine Fintype.sum_equiv f.toEquiv
      (fun x₂ ↦ distPow p x₁ x₂ * ξ.ofLp x₁ * ξ.ofLp x₂)
      (fun y₂ ↦ distPow p (f x₁) y₂ * η.ofLp (f x₁) * η.ofLp y₂) fun x₂ ↦ ?_
    simp [ξ, f.isometry.distPow_comp]
  simpa only [hl1, hquad] using hA ξ hξ_mem

end Metric

namespace IsometryEquiv

/-- Isometric equivalences between finite pseudometric spaces preserve the $p$-negative type
gap. -/
theorem pNegativeTypeGap_eq {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [Fintype X] [Fintype Y] (e : X ≃ᵢ Y) (p : ℝ) :
    Metric.pNegativeTypeGap p X = Metric.pNegativeTypeGap p Y := by
  rw [Metric.pNegativeTypeGap_def, Metric.pNegativeTypeGap_def]
  congr 1
  ext Γ
  exact ⟨fun ⟨h0, hX⟩ ↦ ⟨h0, Metric.pNegativeTypeGap_forall_transfer e p Γ hX⟩,
    fun ⟨h0, hY⟩ ↦ ⟨h0, Metric.pNegativeTypeGap_forall_transfer e.symm p Γ hY⟩⟩

end IsometryEquiv

namespace Metric

section PNegativeTypeGap

/-- The $p$-negative type gap $\Gamma_p(X)$ is always nonnegative. -/
theorem pNegativeTypeGap_nonneg (p : ℝ) (X : Type*) [PseudoMetricSpace X] [Fintype X] :
    0 ≤ pNegativeTypeGap p X :=
  Real.sSup_nonneg fun _ h ↦ h.1

/-- On a finite pseudometric space $X$ of $p$-negative type, the gap $\Gamma_p(X)$ satisfies the
defining inequality on every zero-sum vector $\xi \in F_0(X)$. -/
theorem pNegativeTypeGap_mul_sum_abs_sq_add_le_zero {X : Type*} [PseudoMetricSpace X] [Fintype X]
    {p : ℝ} (hp : IsPNegativeType p X) {ξ : EuclideanSpace ℝ X}
    (hξ : ξ ∈ EuclideanSpace.zeroSumSubmodule X) :
    pNegativeTypeGap p X * (∑ x : X, |ξ.ofLp x|) ^ 2 + 2 * ⟪pDistLin p X ξ, ξ⟫_ℝ ≤ 0 := by
  set L : ℝ := ∑ x : X, |ξ.ofLp x|
  have hL_nonneg : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rcases eq_or_lt_of_le hL_nonneg with hL0 | hL_pos
  · have hquad_le : ⟪pDistLin p X ξ, ξ⟫_ℝ ≤ 0 := (isPNegativeType_fintype_iff.mp hp) ξ hξ
    rw [← hL0]
    linarith
  · have hL2_pos : 0 < L ^ 2 := sq_pos_of_pos hL_pos
    set A : Set ℝ := {Γ : ℝ | 0 ≤ Γ ∧ ∀ η ∈ EuclideanSpace.zeroSumSubmodule X,
      Γ * (∑ x : X, |η.ofLp x|) ^ 2 + 2 * ⟪pDistLin p X η, η⟫_ℝ ≤ 0}
    have h0A : (0 : ℝ) ∈ A := ⟨le_rfl, fun η hη ↦ by
      have := (isPNegativeType_fintype_iff.mp hp) η hη; linarith⟩
    have hle_ub : ∀ Γ ∈ A, Γ ≤ (-2 * ⟪pDistLin p X ξ, ξ⟫_ℝ) / L ^ 2 := fun Γ hΓ ↦ by
      rw [le_div_iff₀ hL2_pos]
      linarith [hΓ.2 ξ hξ]
    have hsup : pNegativeTypeGap p X ≤ (-2 * ⟪pDistLin p X ξ, ξ⟫_ℝ) / L ^ 2 :=
      csSup_le ⟨0, h0A⟩ hle_ub
    rw [le_div_iff₀ hL2_pos] at hsup
    linarith

/-- On a nontrivial finite pseudometric space $X$, any real constant $\Gamma$ satisfying
$\Gamma (\sum_x |\xi_x|)^2 + 2 \langle D_p \xi, \xi \rangle \le 0$ on $F_0(X)$ is bounded above
by $\Gamma_p(X)$. -/
theorem le_pNegativeTypeGap_of_forall {X : Type*} [PseudoMetricSpace X] [Fintype X] [Nontrivial X]
    {p Γ : ℝ}
    (hΓ : ∀ ξ ∈ EuclideanSpace.zeroSumSubmodule X,
      Γ * (∑ x : X, |ξ.ofLp x|) ^ 2 + 2 * ⟪pDistLin p X ξ, ξ⟫_ℝ ≤ 0) :
    Γ ≤ pNegativeTypeGap p X := by
  rcases lt_or_ge Γ 0 with hneg | hnonneg
  · exact hneg.le.trans (pNegativeTypeGap_nonneg p X)
  · obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
    let η₀ : EuclideanSpace ℝ X := pairZeroSumVec x₀ x₁
    have hη₀_mem : η₀ ∈ EuclideanSpace.zeroSumSubmodule X :=
      pairZeroSumVec_mem_zeroSumSubmodule x₀ x₁
    have hL₀_pos : 0 < ∑ x : X, |η₀.ofLp x| := by
      refine lt_of_lt_of_le (zero_lt_one) ?_
      have h1 : |η₀.ofLp x₀| = 1 := by simp [η₀, ofLp_pairZeroSumVec_left hne]
      rw [← h1]
      exact Finset.single_le_sum (f := fun x : X ↦ |η₀.ofLp x|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x₀)
    have hL₀_sq_pos : 0 < (∑ x : X, |η₀.ofLp x|) ^ 2 := sq_pos_of_pos hL₀_pos
    have hbdd : BddAbove {c : ℝ | 0 ≤ c ∧ ∀ ξ ∈ EuclideanSpace.zeroSumSubmodule X,
        c * (∑ x : X, |ξ.ofLp x|) ^ 2 + 2 * ⟪pDistLin p X ξ, ξ⟫_ℝ ≤ 0} :=
      ⟨(-2 * ⟪pDistLin p X η₀, η₀⟫_ℝ) / (∑ x : X, |η₀.ofLp x|) ^ 2, fun c hc ↦ by
        rw [le_div_iff₀ hL₀_sq_pos]
        linarith [hc.2 η₀ hη₀_mem]⟩
    exact le_csSup hbdd ⟨hnonneg, hΓ⟩

private lemma continuous_sum_local {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    rw [show (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a from
      funext fun _ ↦ Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Compactness attainment of the $p$-negative type gap** (Doust–Weston 2008): on a nontrivial
finite pseudometric space $X$ of $p$-negative type, $\Gamma_p(X)$ is the minimum of
$-2 \langle D_p \xi, \xi \rangle$ over the compact $\ell^1$-normalized zero-sum set
$S_1 = \{\xi \in F_0(X) \mid \sum_{x \in X} |\xi_x| = 1\}$. -/
theorem isLeast_pNegativeTypeGap {X : Type*} [PseudoMetricSpace X] [Fintype X] [Nontrivial X]
    {p : ℝ} (hp : IsPNegativeType p X) :
    IsLeast ((fun ξ : EuclideanSpace ℝ X ↦ -2 * ⟪pDistLin p X ξ, ξ⟫_ℝ) ''
      {ξ : EuclideanSpace ℝ X |
        ξ ∈ EuclideanSpace.zeroSumSubmodule X ∧ ∑ x : X, |ξ.ofLp x| = 1})
      (pNegativeTypeGap p X) := by
  set S₁ : Set (EuclideanSpace ℝ X) :=
    {ξ : EuclideanSpace ℝ X |
      ξ ∈ EuclideanSpace.zeroSumSubmodule X ∧ ∑ x : X, |ξ.ofLp x| = 1}
  set f : EuclideanSpace ℝ X → ℝ := fun ξ ↦ -2 * ⟪pDistLin p X ξ, ξ⟫_ℝ
  have hcont_sum : Continuous (fun ξ : EuclideanSpace ℝ X ↦ ∑ x : X, ξ.ofLp x) :=
    continuous_sum_local _ fun x _ ↦ (PiLp.continuous_apply 2 (fun _ : X ↦ ℝ) x)
  have hcont_l1 : Continuous (fun ξ : EuclideanSpace ℝ X ↦ ∑ x : X, |ξ.ofLp x|) :=
    continuous_sum_local _ fun x _ ↦ (PiLp.continuous_apply 2 (fun _ : X ↦ ℝ) x).abs
  have hS₁_closed : IsClosed S₁ := by
    have hS₁_eq : S₁ =
        ((fun ξ : EuclideanSpace ℝ X ↦ ∑ x : X, ξ.ofLp x) ⁻¹' {0}) ∩
          ((fun ξ : EuclideanSpace ℝ X ↦ ∑ x : X, |ξ.ofLp x|) ⁻¹' {1}) := by
      ext ξ; simp [S₁, EuclideanSpace.mem_zeroSumSubmodule_iff]
    rw [hS₁_eq]
    exact (isClosed_singleton.preimage hcont_sum).inter (isClosed_singleton.preimage hcont_l1)
  have hS₁_sub : S₁ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ X) 1 := by
    intro ξ ⟨_, hl1⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, one_pow, ← hl1]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hx_le : |ξ.ofLp x| ≤ 1 := by
      rw [← hl1]
      exact Finset.single_le_sum (f := fun y : X ↦ |ξ.ofLp y|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x)
    have hsq : (ξ.ofLp x) ^ 2 = |ξ.ofLp x| * |ξ.ofLp x| := by rw [← sq, sq_abs]
    rw [hsq]
    nlinarith [abs_nonneg (ξ.ofLp x)]
  have hS₁_compact : IsCompact S₁ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall 0 1) hS₁_closed hS₁_sub
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  have hS₁_ne : S₁.Nonempty := by
    classical
    let ξ₀ : EuclideanSpace ℝ X := (2⁻¹ : ℝ) • pairZeroSumVec x₀ x₁
    refine ⟨ξ₀, Submodule.smul_mem _ _ (pairZeroSumVec_mem_zeroSumSubmodule x₀ x₁), ?_⟩
    have hsub : (∑ x ∈ ({x₀, x₁} : Finset X), |ξ₀.ofLp x|) = ∑ x : X, |ξ₀.ofLp x| :=
      Finset.sum_subset ({x₀, x₁} : Finset X).subset_univ fun x _ hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        simp [ξ₀, ofLp_pairZeroSumVec_of_ne hx.1 hx.2]
    rw [← hsub, Finset.sum_pair hne]
    simp only [ξ₀, PiLp.smul_apply, smul_eq_mul, ofLp_pairZeroSumVec_left hne,
      ofLp_pairZeroSumVec_right hne]
    norm_num
  have hf_cont : Continuous f :=
    continuous_const.mul ((continuous_pDistQuad X).comp (Continuous.prodMk_right p))
  obtain ⟨Γ₀, hleast⟩ := (hS₁_compact.image hf_cont).exists_isLeast (hS₁_ne.image f)
  obtain ⟨ξ_min, hξ_min, rfl⟩ := hleast.1
  have hgap_eq : pNegativeTypeGap p X = f ξ_min := by
    refine le_antisymm ?_ ?_
    · have h := pNegativeTypeGap_mul_sum_abs_sq_add_le_zero hp hξ_min.1
      rw [hξ_min.2, one_pow, mul_one] at h
      dsimp [f]
      linarith
    · refine le_pNegativeTypeGap_of_forall fun ξ hξ ↦ ?_
      set L : ℝ := ∑ x : X, |ξ.ofLp x|
      have hL_nonneg : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      rcases eq_or_lt_of_le hL_nonneg with hL0 | hL_pos
      · have hquad_le : ⟪pDistLin p X ξ, ξ⟫_ℝ ≤ 0 := (isPNegativeType_fintype_iff.mp hp) ξ hξ
        rw [← hL0]
        linarith
      · let u : EuclideanSpace ℝ X := L⁻¹ • ξ
        have hu_mem : u ∈ S₁ := by
          refine ⟨Submodule.smul_mem _ _ hξ, ?_⟩
          simp only [u, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hL_pos),
            ← Finset.mul_sum]
          exact inv_mul_cancel₀ hL_pos.ne'
        have hmin_le : f ξ_min ≤ f u := hleast.2 ⟨u, hu_mem, rfl⟩
        have hfu : f u = (L⁻¹) ^ 2 * f ξ := by
          simp only [f, u, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
          ring
        rw [hfu] at hmin_le
        have hL2_pos : 0 < L ^ 2 := sq_pos_of_pos hL_pos
        have hmul := mul_le_mul_of_nonneg_right hmin_le hL2_pos.le
        have hcancel : (L⁻¹) ^ 2 * f ξ * L ^ 2 = f ξ := by
          field_simp [hL_pos.ne']
        rw [hcancel] at hmul
        dsimp [f] at hmul
        linarith
  rwa [hgap_eq]

/-- **Doust–Weston strictness criterion**: a nontrivial finite pseudometric space $X$ of
$p$-negative type has strict $p$-negative type if and only if its $p$-negative type gap satisfies
$\Gamma_p(X) > 0$. -/
theorem pNegativeTypeGap_pos_iff_isStrictPNegativeType {X : Type*} [PseudoMetricSpace X]
    [Fintype X] [Nontrivial X] {p : ℝ} (hp : IsPNegativeType p X) :
    0 < pNegativeTypeGap p X ↔ IsStrictPNegativeType p X := by
  refine ⟨fun hpos ↦ ?_, fun hstrict ↦ ?_⟩
  · rw [isStrictPNegativeType_fintype_iff]
    intro ξ hξ hne
    have hL_pos : 0 < ∑ x : X, |ξ.ofLp x| := by
      by_contra! hle
      have hall : ∀ x : X, |ξ.ofLp x| = 0 := fun x ↦
        le_antisymm ((Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x)).trans hle)
          (abs_nonneg _)
      exact hne (by ext x; exact abs_eq_zero.mp (hall x))
    have hprod_pos : 0 < pNegativeTypeGap p X * (∑ x : X, |ξ.ofLp x|) ^ 2 :=
      mul_pos hpos (sq_pos_of_pos hL_pos)
    have hbound := pNegativeTypeGap_mul_sum_abs_sq_add_le_zero hp hξ
    linarith
  · obtain ⟨⟨ξ₀, ⟨hξ₀_mem, hξ₀_l1⟩, hξ₀_eq⟩, _⟩ := isLeast_pNegativeTypeGap hp
    have hξ₀_ne : ξ₀ ≠ 0 := fun h0 ↦ by simp [h0] at hξ₀_l1
    have hlt := (isStrictPNegativeType_fintype_iff.mp hstrict) ξ₀ hξ₀_mem hξ₀_ne
    linarith

end PNegativeTypeGap

/-! ### Concrete Benchmarks on $\{0, 1\} \subset \mathbb{R}$ and $\{0, 1, 2\} \subset \mathbb{R}$ -/

section Benchmarks

private noncomputable def equivFinTwoPairZeroOne : Fin 2 ≃ ({0, 1} : Set ℝ) where
  toFun i := if i = 0 then ⟨0, by simp⟩ else ⟨1, by simp⟩
  invFun x := by
    classical
    exact if (x : ℝ) = 0 then 0 else 1
  left_inv i := by fin_cases i <;> classical simp
  right_inv x := by
    rcases x with ⟨v, hv⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl <;> classical simp

private noncomputable def equivFinThreeCollinear : Fin 3 ≃ ({0, 1, 2} : Set ℝ) where
  toFun
    | ⟨0, _⟩ => ⟨0, by simp⟩
    | ⟨1, _⟩ => ⟨1, by simp⟩
    | ⟨2, _⟩ => ⟨2, by simp⟩
  invFun x := by
    classical
    exact if (x : ℝ) = 0 then 0 else if (x : ℝ) = 1 then 1 else 2
  left_inv i := by fin_cases i <;> classical simp
  right_inv x := by
    rcases x with ⟨v, hv⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl <;> classical simp

/-- The two-point metric subspace $\{0, 1\} \subset \mathbb{R}$ has generalized roundness $p$ for
every $p \in \mathbb{R}$. -/
theorem hasGeneralizedRoundness_pair_zero_one (p : ℝ) :
    HasGeneralizedRoundness p ({0, 1} : Set ℝ) := by
  let _ : Fintype ({0, 1} : Set ℝ) := Fintype.ofEquiv (Fin 2) equivFinTwoPairZeroOne
  have hcard : Fintype.card ({0, 1} : Set ℝ) ≤ 2 := by
    rw [Fintype.card_congr equivFinTwoPairZeroOne.symm, Fintype.card_fin]
  exact hasGeneralizedRoundness_of_isPNegativeType
    (isStrictPNegativeType_of_card_le_two hcard p).isPNegativeType

/-- The two-point metric subspace $\{0, 1\} \subset \mathbb{R}$ has maximal generalized roundness
$\infty$. -/
theorem maximalGeneralizedRoundness_pair_zero_one :
    maximalGeneralizedRoundness ({0, 1} : Set ℝ) = ⊤ := by
  let _ : Fintype ({0, 1} : Set ℝ) := Fintype.ofEquiv (Fin 2) equivFinTwoPairZeroOne
  have hcard : Fintype.card ({0, 1} : Set ℝ) ≤ 2 := by
    rw [Fintype.card_congr equivFinTwoPairZeroOne.symm, Fintype.card_fin]
  rw [maximalGeneralizedRoundness_eq_supremalPNegativeType]
  exact supremalPNegativeType_of_card_le_two hcard

/-- On the two-point subspace $\{0, 1\} \subset \mathbb{R}$, the $p$-negative type gap equals $1$
for every exponent $p \in \mathbb{R}$ and every `Fintype` structure on $\{0, 1\}$. -/
theorem pNegativeTypeGap_pair_zero_one (p : ℝ) (instF : Fintype ({0, 1} : Set ℝ)) :
    pNegativeTypeGap p ({0, 1} : Set ℝ) = 1 := by
  let e := equivFinTwoPairZeroOne
  have he01 : e 0 ≠ e 1 := e.injective.ne (by decide)
  have hd : dist (e 0) (e 1) = 1 := by
    simp [e, equivFinTwoPairZeroOne, Subtype.dist_eq, Real.dist_eq]
  have hdp : distPow p (e 0) (e 1) = 1 := by
    rw [distPow_of_dist_ne_zero (by rw [hd]; exact one_ne_zero), hd, Real.one_rpow]
  have : Nontrivial ({0, 1} : Set ℝ) := ⟨⟨e 0, e 1, he01⟩⟩
  have hcard : Fintype.card ({0, 1} : Set ℝ) ≤ 2 := by
    rw [← Fintype.card_fin 2]
    exact Fintype.card_le_of_surjective e e.surjective
  have hp_nt : IsPNegativeType p ({0, 1} : Set ℝ) :=
    (isStrictPNegativeType_of_card_le_two hcard p).isPNegativeType
  have hident : ∀ ξ ∈ EuclideanSpace.zeroSumSubmodule ({0, 1} : Set ℝ),
      (∑ x : ({0, 1} : Set ℝ), |ξ.ofLp x|) ^ 2 + 2 * ⟪pDistLin p ({0, 1} : Set ℝ) ξ, ξ⟫_ℝ = 0 := by
    intro ξ hξ
    have hsum : ξ.ofLp (e 0) + ξ.ofLp (e 1) = 0 := by
      have h0 := EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ
      rwa [← e.sum_comp (fun x ↦ ξ.ofLp x), Fin.sum_univ_two] at h0
    have h1 : ξ.ofLp (e 1) = -ξ.ofLp (e 0) := eq_neg_of_add_eq_zero_right hsum
    have hl1 : (∑ x : ({0, 1} : Set ℝ), |ξ.ofLp x|) = 2 * |ξ.ofLp (e 0)| := by
      rw [← e.sum_comp (fun x ↦ |ξ.ofLp x|), Fin.sum_univ_two, h1, abs_neg]
      ring
    have hquad : ⟪pDistLin p ({0, 1} : Set ℝ) ξ, ξ⟫_ℝ = -2 * (ξ.ofLp (e 0)) ^ 2 := by
      rw [inner_pDistLin_self, ← e.sum_comp (fun x ↦ ∑ y, distPow p x y * ξ.ofLp x * ξ.ofLp y),
        Fin.sum_univ_two]
      simp_rw [← e.sum_comp (fun y ↦ distPow p _ y * _ * ξ.ofLp y), Fin.sum_univ_two]
      simp only [distPow_self, distPow_comm p (e 1) (e 0), hdp, h1]
      ring
    rw [hl1, hquad]
    have hsq : (2 * |ξ.ofLp (e 0)|) ^ 2 = 4 * (ξ.ofLp (e 0)) ^ 2 := by
      calc (2 * |ξ.ofLp (e 0)|) ^ 2 = 4 * |ξ.ofLp (e 0)| ^ 2 := by ring
        _ = 4 * (ξ.ofLp (e 0)) ^ 2 := by rw [sq_abs]
    linarith
  refine le_antisymm ?_ ?_
  · obtain ⟨⟨ξ₀, ⟨hξ₀_mem, hξ₀_l1⟩, hξ₀_eq⟩, _⟩ := isLeast_pNegativeTypeGap hp_nt
    have hid₀ := hident ξ₀ hξ₀_mem
    rw [hξ₀_l1, one_pow] at hid₀
    linarith
  · refine le_pNegativeTypeGap_of_forall fun ξ hξ ↦ ?_
    linarith [hident ξ hξ]

/-- The collinear three-point subspace $\{0, 1, 2\} \subset \mathbb{R}$ has maximal generalized
roundness $2$. -/
theorem maximalGeneralizedRoundness_collinear_three :
    maximalGeneralizedRoundness ({0, 1, 2} : Set ℝ) = 2 := by
  rw [maximalGeneralizedRoundness_eq_supremalPNegativeType, supremalPNegativeType_collinear_three]

/-- For $p \ge 0$, the collinear three-point subspace $\{0, 1, 2\} \subset \mathbb{R}$ has
generalized roundness $p$ if and only if $p \le 2$. -/
theorem hasGeneralizedRoundness_collinear_three_iff {p : ℝ} (hp : 0 ≤ p) :
    HasGeneralizedRoundness p ({0, 1, 2} : Set ℝ) ↔ p ≤ 2 := by
  have hne_top : maximalGeneralizedRoundness ({0, 1, 2} : Set ℝ) ≠ ⊤ := by
    rw [maximalGeneralizedRoundness_collinear_three]; simp
  have hset := setOf_hasGeneralizedRoundness_eq_Icc hne_top
  rw [maximalGeneralizedRoundness_collinear_three] at hset
  have hmem := Set.ext_iff.mp hset p
  simpa [Set.mem_Icc, hp] using hmem

/-- At $p = 1$, the collinear three-point subspace $\{0, 1, 2\} \subset \mathbb{R}$ has exact
$1$-negative type gap $\Gamma_1(\{0, 1, 2\}) = 1 / 2$. -/
theorem pNegativeTypeGap_one_collinear_three (instF : Fintype ({0, 1, 2} : Set ℝ)) :
    pNegativeTypeGap 1 ({0, 1, 2} : Set ℝ) = 1 / 2 := by
  let e := equivFinThreeCollinear
  have : Nontrivial ({0, 1, 2} : Set ℝ) := ⟨⟨e 0, e 1, e.injective.ne (by decide)⟩⟩
  have hp1 : IsPNegativeType 1 ({0, 1, 2} : Set ℝ) :=
    (isPNegativeType_iff_hasGeneralizedRoundness zero_le_one).mpr
      ((hasGeneralizedRoundness_collinear_three_iff zero_le_one).mpr (by norm_num))
  have hd01 : dist (e 0) (e 1) = 1 := by
    simp [e, equivFinThreeCollinear, Subtype.dist_eq, Real.dist_eq]
  have hd12 : dist (e 1) (e 2) = 1 := by
    simp [e, equivFinThreeCollinear, Subtype.dist_eq, Real.dist_eq]; norm_num
  have hd02 : dist (e 0) (e 2) = 2 := by
    simp [e, equivFinThreeCollinear, Subtype.dist_eq, Real.dist_eq]
  have hquad_form : ∀ ξ ∈ EuclideanSpace.zeroSumSubmodule ({0, 1, 2} : Set ℝ),
      ⟪pDistLin 1 ({0, 1, 2} : Set ℝ) ξ, ξ⟫_ℝ =
        -2 * ((ξ.ofLp (e 0)) ^ 2 + (ξ.ofLp (e 2)) ^ 2) := by
    intro ξ hξ
    have hsum : ξ.ofLp (e 0) + ξ.ofLp (e 1) + ξ.ofLp (e 2) = 0 := by
      have h0 := EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ
      rwa [← e.sum_comp (fun x ↦ ξ.ofLp x), Fin.sum_univ_three] at h0
    have h1 : ξ.ofLp (e 1) = -ξ.ofLp (e 0) - ξ.ofLp (e 2) := by linarith
    rw [inner_pDistLin_self, ← e.sum_comp (fun x ↦ ∑ y, distPow 1 x y * ξ.ofLp x * ξ.ofLp y),
      Fin.sum_univ_three]
    simp_rw [← e.sum_comp (fun y ↦ distPow 1 _ y * _ * ξ.ofLp y), Fin.sum_univ_three]
    simp only [distPow_one, dist_self, dist_comm (e 1) (e 0), dist_comm (e 2) (e 0),
      dist_comm (e 2) (e 1), hd01, hd12, hd02, h1]
    ring
  refine le_antisymm ?_ ?_
  · let ξ₀ : EuclideanSpace ℝ ({0, 1, 2} : Set ℝ) :=
      WithLp.toLp 2 (fun x ↦ match e.symm x with
        | ⟨0, _⟩ => (1 / 4 : ℝ)
        | ⟨1, _⟩ => (-1 / 2 : ℝ)
        | ⟨2, _⟩ => (1 / 4 : ℝ))
    have hξ₀_e0 : ξ₀.ofLp (e 0) = 1 / 4 := by simp [ξ₀]
    have hξ₀_e1 : ξ₀.ofLp (e 1) = -1 / 2 := by simp [ξ₀]
    have hξ₀_e2 : ξ₀.ofLp (e 2) = 1 / 4 := by simp [ξ₀]
    have hξ₀_mem : ξ₀ ∈ EuclideanSpace.zeroSumSubmodule ({0, 1, 2} : Set ℝ) := by
      rw [EuclideanSpace.mem_zeroSumSubmodule_iff, ← e.sum_comp (fun x ↦ ξ₀.ofLp x),
        Fin.sum_univ_three, hξ₀_e0, hξ₀_e1, hξ₀_e2]
      norm_num
    have hξ₀_l1 : (∑ x : ({0, 1, 2} : Set ℝ), |ξ₀.ofLp x|) = 1 := by
      rw [← e.sum_comp (fun x ↦ |ξ₀.ofLp x|), Fin.sum_univ_three, hξ₀_e0, hξ₀_e1, hξ₀_e2]
      norm_num
    have hbound := pNegativeTypeGap_mul_sum_abs_sq_add_le_zero hp1 hξ₀_mem
    rw [hξ₀_l1, hquad_form ξ₀ hξ₀_mem, hξ₀_e0, hξ₀_e2] at hbound
    linarith
  · refine le_pNegativeTypeGap_of_forall fun ξ hξ ↦ ?_
    have hsum : ξ.ofLp (e 0) + ξ.ofLp (e 1) + ξ.ofLp (e 2) = 0 := by
      have h0 := EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ
      rwa [← e.sum_comp (fun x ↦ ξ.ofLp x), Fin.sum_univ_three] at h0
    have hl1 : (∑ x : ({0, 1, 2} : Set ℝ), |ξ.ofLp x|) ≤
        2 * (|ξ.ofLp (e 0)| + |ξ.ofLp (e 2)|) := by
      rw [← e.sum_comp (fun x ↦ |ξ.ofLp x|), Fin.sum_univ_three]
      have he1 : ξ.ofLp (e 1) = -(ξ.ofLp (e 0) + ξ.ofLp (e 2)) := by linarith
      rw [he1, abs_neg]
      linarith [abs_add_le (ξ.ofLp (e 0)) (ξ.ofLp (e 2))]
    have hl1_sq : (∑ x : ({0, 1, 2} : Set ℝ), |ξ.ofLp x|) ^ 2 ≤
        8 * ((ξ.ofLp (e 0)) ^ 2 + (ξ.ofLp (e 2)) ^ 2) := by
      have h1 : (∑ x : ({0, 1, 2} : Set ℝ), |ξ.ofLp x|) ^ 2 ≤
          (2 * (|ξ.ofLp (e 0)| + |ξ.ofLp (e 2)|)) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hl1 2
      have h2 : (2 * (|ξ.ofLp (e 0)| + |ξ.ofLp (e 2)|)) ^ 2 ≤
          8 * (|ξ.ofLp (e 0)| ^ 2 + |ξ.ofLp (e 2)| ^ 2) := by
        nlinarith [sq_nonneg (|ξ.ofLp (e 0)| - |ξ.ofLp (e 2)|)]
      simpa only [sq_abs] using h1.trans h2
    rw [hquad_form ξ hξ]
    linarith

/-- At the critical exponent $p = 2$, the collinear three-point subspace $\{0, 1, 2\} \subset
\mathbb{R}$ has vanishing $2$-negative type gap $\Gamma_2(\{0, 1, 2\}) = 0$. -/
theorem pNegativeTypeGap_two_collinear_three (instF : Fintype ({0, 1, 2} : Set ℝ)) :
    pNegativeTypeGap 2 ({0, 1, 2} : Set ℝ) = 0 := by
  let e := equivFinThreeCollinear
  have : Nontrivial ({0, 1, 2} : Set ℝ) := ⟨⟨e 0, e 1, e.injective.ne (by decide)⟩⟩
  have hp2 : IsPNegativeType 2 ({0, 1, 2} : Set ℝ) :=
    isometry_subtypeVal.isPNegativeType (isPNegativeType_two_of_innerProductSpace ℝ)
  have hne_top : supremalPNegativeType ({0, 1, 2} : Set ℝ) ≠ ⊤ := by
    rw [supremalPNegativeType_collinear_three]; simp
  have hnot_strict : ¬ IsStrictPNegativeType 2 ({0, 1, 2} : Set ℝ) := by
    have h := not_isStrictPNegativeType_supremalPNegativeType hne_top
    rwa [supremalPNegativeType_collinear_three] at h
  have hnot_pos : ¬ 0 < pNegativeTypeGap 2 ({0, 1, 2} : Set ℝ) :=
    mt (pNegativeTypeGap_pos_iff_isStrictPNegativeType hp2).mp hnot_strict
  exact le_antisymm (not_lt.mp hnot_pos) (pNegativeTypeGap_nonneg 2 ({0, 1, 2} : Set ℝ))

/-- Sánchez's minimum characterization specialized to the collinear three-point subspace
$\{0, 1, 2\} \subset \mathbb{R}$: the critical exponent $2$ is the least $p \ge 0$ where
$\det(D_p) = 0$ or $\langle D_p^{-1}\mathbf{1}, \mathbf{1}\rangle = 0$. -/
theorem isLeast_sanchez_collinear_three (instF : Fintype ({0, 1, 2} : Set ℝ))
    (instD : DecidableEq ({0, 1, 2} : Set ℝ)) :
    IsLeast {p : ℝ | 0 ≤ p ∧ ((pDistMatrix p ({0, 1, 2} : Set ℝ)).det = 0 ∨
      ⟪Matrix.toEuclideanLin (pDistMatrix p ({0, 1, 2} : Set ℝ))⁻¹
        (EuclideanSpace.allOnes ({0, 1, 2} : Set ℝ)),
        EuclideanSpace.allOnes ({0, 1, 2} : Set ℝ)⟫_ℝ = 0)} 2 := by
  have hne_top : supremalPNegativeType ({0, 1, 2} : Set ℝ) ≠ ⊤ := by
    rw [supremalPNegativeType_collinear_three]; simp
  have hleast := isLeast_sanchez_supremalPNegativeType hne_top
  rwa [supremalPNegativeType_collinear_three, ENNReal.toReal_ofNat] at hleast

end Benchmarks

end Metric
