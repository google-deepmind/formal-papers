module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Topology.MetricSpace.Defs

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# C*-Algebra-Valued Metric Spaces

This module develops the theory of $C^*$-algebra-valued metric spaces introduced by Ma, Jiang,
and Sun (*Fixed Point Theory and Applications* 2014, 206). Given a unital $C^*$-algebra $A$
equipped with its positive cone partial order (`[CStarAlgebra A] [PartialOrder A]
[StarOrderedRing A]`), a $C^*$-algebra-valued metric on a type $U$ is a function
$d : U \to U \to A$ taking values in $\{a \in A : 0 \le a\}$ and satisfying definiteness
($d(x, y) = 0 \iff x = y$), symmetry ($d(x, y) = d(y, x)$), and the operator-valued triangle
inequality ($d(x, z) \le d(x, y) + d(y, z)$).

Taking the $C^*$-norm $(x, y) \mapsto \|d(x, y)\|$ induces a canonical real-valued `MetricSpace`
structure (`CStarMetricSpace.toMetricSpace`) whose sequential convergence, Cauchy sequences, and
completeness coincide with convergence, Cauchyness, and completeness in the norm topology of $A$.
Conversely, every ordinary metric space embeds into any nontrivial unital $C^*$-algebra via the
scalar unit map (`CStarMetricSpace.ofMetricSpace`), and any nonzero positive element $c \in A_+$
defines a discrete $C^*$-algebra-valued metric (`CStarMetricSpace.discreteMetric`). We also
establish the geometric contraction Cauchy criterion for sequences satisfying
$d(x_{n+1}, x_{n+2}) \le \delta \cdot d(x_n, x_{n+1})$ with $\delta \in [0, 1)$, as well as
operator-valued circles (`CStarMetricSpace.circle`) and fixed circles
(`CStarMetricSpace.IsFixedCircle`). All results are proved under standard Lean axioms.

## Main declarations

- `CStarAlgebra.CStarMetricSpace`: structure bundling a $C^*$-algebra-valued metric
  $d : U \to U \to A$.
- `CStarAlgebra.CStarMetricSpace.dist_self`, `CStarAlgebra.CStarMetricSpace.dist_eq_zero_iff`,
  `CStarAlgebra.CStarMetricSpace.dist_comm`, `CStarAlgebra.CStarMetricSpace.isSelfAdjoint_dist`,
  `CStarAlgebra.CStarMetricSpace.norm_dist_nonneg`,
  `CStarAlgebra.CStarMetricSpace.norm_dist_eq_zero_iff`,
  `CStarAlgebra.CStarMetricSpace.norm_dist_comm`,
  `CStarAlgebra.CStarMetricSpace.norm_dist_triangle`,
  `CStarAlgebra.CStarMetricSpace.norm_dist_sub_dist_le`,
  `CStarAlgebra.CStarMetricSpace.norm_dist_le_of_dist_le`,
  `CStarAlgebra.CStarMetricSpace.norm_dist_le_one_of_dist_le_one`: basic order, self-adjointness,
  and norm API.
- `CStarAlgebra.CStarMetricSpace.toMetricSpace`, `CStarAlgebra.CStarMetricSpace.ofMetricSpace`,
  `CStarAlgebra.CStarMetricSpace.discreteMetric`: induced real-valued `MetricSpace`, canonical
  embedding of ordinary metric spaces, and discrete positive-element $C^*$-metric.
- `CStarAlgebra.CStarMetricSpace.Tendsto`, `CStarAlgebra.CStarMetricSpace.CauchySeq`,
  `CStarAlgebra.CStarMetricSpace.IsComplete`,
  `CStarAlgebra.CStarMetricSpace.tendsto_iff_norm_tendsto`,
  `CStarAlgebra.CStarMetricSpace.tendsto_iff_tendsto_toMetricSpace`,
  `CStarAlgebra.CStarMetricSpace.tendsto_unique`,
  `CStarAlgebra.CStarMetricSpace.cauchySeq_iff_cauchySeq_toMetricSpace`,
  `CStarAlgebra.CStarMetricSpace.isComplete_iff_completeSpace_toMetricSpace`,
  `CStarAlgebra.CStarMetricSpace.isComplete_ofMetricSpace`,
  `CStarAlgebra.CStarMetricSpace.isComplete_of_finite`: sequential convergence, Cauchy sequences,
  and completeness equivalences.
- `CStarAlgebra.CStarMetricSpace.dist_iterate_le_smul`,
  `CStarAlgebra.CStarMetricSpace.cauchySeq_of_dist_succ_le_smul`: geometric-rate sequential Cauchy
  criterion in $C^*$-algebra-valued metric spaces.
- `CStarAlgebra.CStarMetricSpace.circle`, `CStarAlgebra.CStarMetricSpace.isClosed_circle`,
  `CStarAlgebra.CStarMetricSpace.IsFixedCircle`, `CStarAlgebra.CStarMetricSpace.isFixedCircle_id`,
  `CStarAlgebra.CStarMetricSpace.isFixedCircle_zero`: operator-valued circles and fixed circles.

## References

- Z. Ma, L. Jiang, and H. Sun, *$C^*$-algebra-valued metric spaces and related fixed point
  theorems*, Fixed Point Theory Appl. **2014**, 206, `doi:10.1186/1687-1812-2014-206`.
- Z. Kadelburg and S. Radenović, *Fixed point results in $C^*$-algebra-valued metric spaces are
  direct consequences of their standard metric counterparts*, Fixed Point Theory Appl. **2016**,
  53, `doi:10.1186/s13663-016-0544-1`.
- P. Banerjee and P. Paul (2018), discrete $C^*$-algebra valued metric spaces and fixed circles.
* Hafida Massit, Mohamed Rossafi, Choonkil Park, *Some Fixed Point Results for Interpolative
  Contractive Mappings in $C^{\ast}$-algebra valued metric spaces*, arXiv:2410.03990 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Topology

namespace CStarAlgebra

universe u v

/-! ### Definition and Basic Order/Norm API -/

/-- A $C^*$-algebra-valued metric space structure on a type $U$ taking values in the positive
cone of a unital $C^*$-algebra $A$. -/
@[ext]
structure CStarMetricSpace (U : Type u) (A : Type v) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] where
  /-- The $A$-valued distance between two points of $U$. -/
  dist : U → U → A
  /-- Every distance lies in the positive cone of $A$. -/
  dist_nonneg : ∀ x y : U, 0 ≤ dist x y
  /-- Two points have zero $A$-valued distance if and only if they are equal. -/
  dist_eq_zero : ∀ {x y : U}, dist x y = 0 ↔ x = y
  /-- Symmetry of the $A$-valued distance. -/
  dist_symm : ∀ x y : U, dist x y = dist y x
  /-- Triangle inequality in the positive cone partial order of $A$. -/
  dist_triangle : ∀ x y z : U, dist x z ≤ dist x y + dist y z

namespace CStarMetricSpace

section Basic

variable {U : Type u} {A : Type v} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (d : CStarMetricSpace U A)

/-- The $A$-valued distance from a point to itself is zero. -/
@[simp]
lemma dist_self (x : U) : d.dist x x = 0 :=
  d.dist_eq_zero.mpr rfl

/-- Unfolding equivalence for vanishing of $A$-valued distance. -/
@[simp, grind =]
lemma dist_eq_zero_iff {x y : U} : d.dist x y = 0 ↔ x = y :=
  d.dist_eq_zero

/-- Commutativity of $A$-valued distance. -/
lemma dist_comm (x y : U) : d.dist x y = d.dist y x :=
  d.dist_symm x y

/-- Every $A$-valued distance `d.dist x y` is self-adjoint in $A$. -/
lemma isSelfAdjoint_dist (x y : U) : IsSelfAdjoint (d.dist x y) :=
  (d.dist_nonneg x y).isSelfAdjoint

/-- The $C^*$-norm of an $A$-valued distance is nonnegative. -/
lemma norm_dist_nonneg (x y : U) : 0 ≤ ‖d.dist x y‖ :=
  norm_nonneg _

/-- The $C^*$-norm of `d.dist x y` vanishes if and only if `x = y`. -/
lemma norm_dist_eq_zero_iff {x y : U} : ‖d.dist x y‖ = 0 ↔ x = y := by
  rw [norm_eq_zero, d.dist_eq_zero_iff]

/-- Symmetry of the norm of $A$-valued distance. -/
lemma norm_dist_comm (x y : U) : ‖d.dist x y‖ = ‖d.dist y x‖ := by
  rw [d.dist_comm]

/-- Scalar triangle inequality for the norm of $A$-valued distance, deduced from positivity and
order monotonicity of the $C^*$-norm. -/
lemma norm_dist_triangle (x y z : U) : ‖d.dist x z‖ ≤ ‖d.dist x y‖ + ‖d.dist y z‖ := by
  have h1 : ‖d.dist x z‖ ≤ ‖d.dist x y + d.dist y z‖ :=
    CStarAlgebra.norm_le_norm_of_le_of_nonneg (d.dist_triangle x y z) (d.dist_nonneg x z)
  exact h1.trans (norm_add_le _ _)

/-- Reverse-triangle operator-norm bound: `‖d.dist x y₁ - d.dist x y₂‖ ≤ ‖d.dist y₁ y₂‖`. -/
lemma norm_dist_sub_dist_le (x y₁ y₂ : U) :
    ‖d.dist x y₁ - d.dist x y₂‖ ≤ ‖d.dist y₁ y₂‖ := by
  have h₁ : d.dist x y₁ - d.dist x y₂ ≤ d.dist y₁ y₂ := by
    have htri := d.dist_triangle x y₂ y₁
    rw [d.dist_comm y₂ y₁] at htri
    exact sub_le_iff_le_add'.mpr htri
  have h₂ : -(d.dist y₁ y₂) ≤ d.dist x y₁ - d.dist x y₂ := by
    have htri := d.dist_triangle x y₁ y₂
    have hsub : d.dist x y₂ - d.dist x y₁ ≤ d.dist y₁ y₂ := sub_le_iff_le_add'.mpr htri
    simpa [neg_sub] using neg_le_neg hsub
  have hsa : IsSelfAdjoint (d.dist x y₁ - d.dist x y₂) :=
    (d.isSelfAdjoint_dist x y₁).sub (d.isSelfAdjoint_dist x y₂)
  exact hsa.norm_le_max_of_le_of_le h₂ h₁ |>.trans (by simp)

/-- Monotonicity bound: if `d.dist x y ≤ b`, then `‖d.dist x y‖ ≤ ‖b‖`. -/
lemma norm_dist_le_of_dist_le {x y : U} {b : A} (hb : d.dist x y ≤ b) :
    ‖d.dist x y‖ ≤ ‖b‖ :=
  CStarAlgebra.norm_le_norm_of_le_of_nonneg hb (d.dist_nonneg x y)

/-- Unit bound: if `d.dist x y ≤ 1`, then `‖d.dist x y‖ ≤ 1`. -/
lemma norm_dist_le_one_of_dist_le_one {x y : U} (h1 : d.dist x y ≤ 1) :
    ‖d.dist x y‖ ≤ 1 :=
  (CStarAlgebra.norm_le_one_iff_of_nonneg (d.dist x y) (d.dist_nonneg x y)).mpr h1

/-! ### Induced Scalar Metric Space and Scalar Embedding -/

/-- The canonical real-valued `MetricSpace` on $U$ with distance $(x, y) \mapsto \|d(x, y)\|$. -/
@[expose, instance_reducible]
noncomputable def toMetricSpace : MetricSpace U where
  dist x y := ‖d.dist x y‖
  dist_self x := by simp
  dist_comm x y := d.norm_dist_comm x y
  dist_triangle x y z := d.norm_dist_triangle x y z
  eq_of_dist_eq_zero h := d.norm_dist_eq_zero_iff.mp h

/-- Formula for the induced scalar metric distance. -/
@[simp]
lemma toMetricSpace_dist (x y : U) : @Dist.dist U d.toMetricSpace.toDist x y = ‖d.dist x y‖ :=
  rfl

end Basic

section OfMetricSpace

variable (U : Type u) (A : Type v) [MetricSpace U] [CStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A] [Nontrivial A]

/-- Every ordinary metric space $U$ carries a canonical $C^*$-algebra-valued metric taking
values in the scalar multiples $\mathbb{R} \cdot 1_A \subseteq A$. -/
@[expose]
noncomputable def ofMetricSpace : CStarMetricSpace U A where
  dist x y := algebraMap ℝ A (Dist.dist x y)
  dist_nonneg x y := algebraMap_nonneg A _root_.dist_nonneg
  dist_eq_zero {x y} := by
    rw [← map_zero (algebraMap ℝ A), (algebraMap ℝ A).injective.eq_iff, _root_.dist_eq_zero]
  dist_symm x y := by rw [_root_.dist_comm]
  dist_triangle x y z := by
    rw [← map_add]
    exact algebraMap_mono A (_root_.dist_triangle x y z)

/-- Formula for `ofMetricSpace`. -/
@[simp]
lemma ofMetricSpace_dist (x y : U) :
    (ofMetricSpace U A).dist x y = algebraMap ℝ A (Dist.dist x y) :=
  rfl

/-- Norm of the embedded distance in `ofMetricSpace`. -/
lemma norm_ofMetricSpace_dist (x y : U) :
    ‖(ofMetricSpace U A).dist x y‖ = Dist.dist x y := by
  rw [ofMetricSpace_dist, norm_algebraMap', Real.norm_eq_abs, abs_of_nonneg _root_.dist_nonneg]

end OfMetricSpace

/-! ### Convergence, Cauchy Sequences, and Completeness -/

section Convergence

variable {U : Type u} {A : Type v} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (d : CStarMetricSpace U A)

/-- A sequence $(x_n)$ in $(U, A, d)$ converges to $z \in U$ with respect to $A$ if
$d(x_n, z) \to 0$ in the norm topology of $A$. -/
@[expose]
def Tendsto (x : ℕ → U) (z : U) : Prop :=
  Filter.Tendsto (fun n ↦ d.dist (x n) z) atTop (nhds 0)

/-- Convergence in $(U, A, d)$ is equivalent to `‖d.dist (x n) z‖ → 0` in `ℝ`. -/
@[simp]
lemma tendsto_iff_norm_tendsto {x : ℕ → U} {z : U} :
    d.Tendsto x z ↔ Filter.Tendsto (fun n ↦ ‖d.dist (x n) z‖) atTop (nhds 0) := by
  rw [Tendsto, tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]

/-- Convergence in $(U, A, d)$ coincides with convergence in the induced scalar metric space
`d.toMetricSpace`. -/
lemma tendsto_iff_tendsto_toMetricSpace {x : ℕ → U} {z : U} :
    d.Tendsto x z ↔
      @Filter.Tendsto ℕ U x atTop
        (@nhds U d.toMetricSpace.toUniformSpace.toTopologicalSpace z) := by
  let _ := d.toMetricSpace
  rw [d.tendsto_iff_norm_tendsto, Metric.tendsto_atTop, Metric.tendsto_atTop]
  simp

/-- Limits in a $C^*$-algebra-valued metric space are unique. -/
lemma tendsto_unique {x : ℕ → U} {z₁ z₂ : U} (h₁ : d.Tendsto x z₁) (h₂ : d.Tendsto x z₂) :
    z₁ = z₂ := by
  let _ := d.toMetricSpace
  rw [d.tendsto_iff_tendsto_toMetricSpace] at h₁ h₂
  exact tendsto_nhds_unique h₁ h₂

/-- A sequence $(x_n)$ in $(U, A, d)$ is Cauchy with respect to $A$ if
$\lim_{m, n \to \infty} \|d(x_m, x_n)\| = 0$. -/
@[expose]
def CauchySeq (x : ℕ → U) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ‖d.dist (x m) (x n)‖ < ε

/-- Cauchy sequences in $(U, A, d)$ coincide with Cauchy sequences in `d.toMetricSpace`. -/
lemma cauchySeq_iff_cauchySeq_toMetricSpace {x : ℕ → U} :
    d.CauchySeq x ↔ @_root_.CauchySeq U ℕ d.toMetricSpace.toUniformSpace _ x := by
  let _ := d.toMetricSpace
  rw [Metric.cauchySeq_iff]
  rfl

/-- A $C^*$-algebra-valued metric space $(U, A, d)$ is complete if every Cauchy sequence in
$(U, A, d)$ converges to a point of $U$. -/
@[expose]
def IsComplete : Prop :=
  ∀ x : ℕ → U, d.CauchySeq x → ∃ z : U, d.Tendsto x z

/-- Completeness of $(U, A, d)$ is equivalent to `CompleteSpace` of the induced scalar metric
space `d.toMetricSpace`. -/
lemma isComplete_iff_completeSpace_toMetricSpace :
    d.IsComplete ↔ @CompleteSpace U d.toMetricSpace.toUniformSpace := by
  let _ := d.toMetricSpace
  constructor
  · intro h
    refine Metric.complete_of_cauchySeq_tendsto fun x hx ↦ ?_
    obtain ⟨z, hz⟩ := h x (d.cauchySeq_iff_cauchySeq_toMetricSpace.mpr hx)
    exact ⟨z, d.tendsto_iff_tendsto_toMetricSpace.mp hz⟩
  · intro h x hx
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (d.cauchySeq_iff_cauchySeq_toMetricSpace.mp hx)
    exact ⟨z, d.tendsto_iff_tendsto_toMetricSpace.mpr hz⟩

/-- Every $C^*$-algebra-valued metric space on a finite type is complete. -/
lemma isComplete_of_finite [Finite U] : d.IsComplete := by
  intro x hx
  obtain ⟨z, hz⟩ := Finite.exists_infinite_fiber x
  have hinf : (x ⁻¹' {z}).Infinite := Set.infinite_coe_iff.mp hz
  refine ⟨z, d.tendsto_iff_norm_tendsto.mpr (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)⟩
  obtain ⟨N, hN⟩ := hx ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨m, hm2, hm1⟩ := hinf.exists_gt N
  have h1 := hN n hn m hm1.le
  rw [hm2] at h1
  simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using h1

end Convergence

section CompleteOfMetricSpace

/-- If $U$ is a complete metric space, then `ofMetricSpace U A` is complete. -/
lemma isComplete_ofMetricSpace (U : Type u) (A : Type v) [MetricSpace U] [CompleteSpace U]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A] :
    (ofMetricSpace U A).IsComplete := by
  intro x hx
  have hx' : _root_.CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hx ε hε
    exact ⟨N, fun m hm n hn ↦ by simpa using hN m hm n hn⟩
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hx'
  refine ⟨z, ?_⟩
  rw [tendsto_iff_norm_tendsto, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  simpa [Real.dist_eq, abs_of_nonneg _root_.dist_nonneg] using hN n hn

end CompleteOfMetricSpace

/-! ### Geometric Contraction Cauchy Criterion -/

section GeometricCauchy

variable {U : Type u} {A : Type v} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (d : CStarMetricSpace U A)

/-- Inductively iterate the one-step scalar contraction bound
`d.dist (x (n + 1)) (x (n + 2)) ≤ δ • d.dist (x n) (x (n + 1))`. -/
lemma dist_iterate_le_smul {x : ℕ → U} {δ : ℝ} (hδ : 0 ≤ δ)
    (hstep : ∀ n : ℕ, d.dist (x (n + 1)) (x (n + 2)) ≤ δ • d.dist (x n) (x (n + 1))) :
    ∀ n : ℕ, d.dist (x n) (x (n + 1)) ≤ δ ^ n • d.dist (x 0) (x 1)
  | 0 => by simp
  | n + 1 => by
    calc
      d.dist (x (n + 1)) (x (n + 2)) ≤ δ • d.dist (x n) (x (n + 1)) := hstep n
      _ ≤ δ • (δ ^ n • d.dist (x 0) (x 1)) :=
        smul_le_smul_of_nonneg_left (dist_iterate_le_smul hδ hstep n) hδ
      _ = δ ^ (n + 1) • d.dist (x 0) (x 1) := by
        rw [pow_succ', mul_smul]

/-- **Geometric Cauchy criterion**: any sequence $(x_n)$ in a $C^*$-algebra-valued metric space
satisfying $d(x_{n+1}, x_{n+2}) \le \delta \cdot d(x_n, x_{n+1})$ for some $\delta \in [0, 1)$ is
a Cauchy sequence. -/
theorem cauchySeq_of_dist_succ_le_smul {x : ℕ → U} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hstep : ∀ n : ℕ, d.dist (x (n + 1)) (x (n + 2)) ≤ δ • d.dist (x n) (x (n + 1))) :
    d.CauchySeq x := by
  have h_seg : ∀ m k : ℕ, ‖d.dist (x m) (x (m + k))‖ ≤
      (∑ i ∈ Finset.range k, δ ^ (m + i)) * ‖d.dist (x 0) (x 1)‖ := by
    intro m k
    induction k with
    | zero => simp
    | succ k ih =>
      have htri := d.norm_dist_triangle (x m) (x (m + k)) (x (m + k + 1))
      have h_it : ‖d.dist (x (m + k)) (x (m + k + 1))‖ ≤ δ ^ (m + k) * ‖d.dist (x 0) (x 1)‖ := by
        have hle := d.norm_dist_le_of_dist_le (d.dist_iterate_le_smul hδ0 hstep (m + k))
        have hp : 0 ≤ δ ^ (m + k) := by positivity
        rwa [norm_smul, Real.norm_of_nonneg hp] at hle
      calc
        ‖d.dist (x m) (x (m + (k + 1)))‖
            ≤ ‖d.dist (x m) (x (m + k))‖ + ‖d.dist (x (m + k)) (x (m + k + 1))‖ := htri
        _ ≤ (∑ i ∈ Finset.range k, δ ^ (m + i)) * ‖d.dist (x 0) (x 1)‖ +
              δ ^ (m + k) * ‖d.dist (x 0) (x 1)‖ := add_le_add ih h_it
        _ = (∑ i ∈ Finset.range (k + 1), δ ^ (m + i)) * ‖d.dist (x 0) (x 1)‖ := by
          rw [Finset.sum_range_succ, add_mul]
  have h_geom : ∀ m k : ℕ, ‖d.dist (x m) (x (m + k))‖ ≤
      δ ^ m / (1 - δ) * ‖d.dist (x 0) (x 1)‖ := by
    intro m k
    have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
    have hsum : ∑ i ∈ Finset.range k, δ ^ (m + i) ≤ δ ^ m / (1 - δ) := by
      have hpow : ∀ i : ℕ, δ ^ (m + i) = δ ^ m * δ ^ i := fun i ↦ pow_add δ m i
      have hm_nonneg : 0 ≤ δ ^ m := by positivity
      have hk_nonneg : 0 ≤ δ ^ k := by positivity
      simp_rw [hpow, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hm_nonneg
      rw [geom_sum_eq hδ1.ne, div_le_iff_of_neg (sub_neg.mpr hδ1)]
      have hinv : (1 - δ)⁻¹ * (δ - 1) = -1 := by
        have hne : 1 - δ ≠ 0 := h1δ.ne'
        field_simp
        ring
      linarith
    exact (h_seg m k).trans (mul_le_mul_of_nonneg_right hsum (norm_nonneg _))
  intro ε hε
  let C : ℝ := ‖d.dist (x 0) (x 1)‖ / (1 - δ)
  have hC : 0 ≤ C := div_nonneg (norm_nonneg _) (sub_pos.mpr hδ1).le
  have htend : Filter.Tendsto (fun m : ℕ ↦ δ ^ m * C) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hδ0 hδ1).mul_const C
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have h_half : ∀ r : ℕ, r ≥ N → δ ^ r / (1 - δ) * ‖d.dist (x 0) (x 1)‖ < ε / 2 := by
    intro r hr
    have h1 := hN r hr
    have hnonneg : 0 ≤ δ ^ r * C := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at h1
    have heq : δ ^ r / (1 - δ) * ‖d.dist (x 0) (x 1)‖ = δ ^ r * C := by
      simp only [C]
      ring
    rwa [heq]
  obtain hmn | hnm := le_total m n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    exact (h_geom m k).trans_lt ((h_half m hm).trans (half_lt_self hε))
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [d.norm_dist_comm]
    exact (h_geom n k).trans_lt ((h_half n hn).trans (half_lt_self hε))

end GeometricCauchy

/-! ### Operator-Valued Circles and Fixed Circles -/

section Circles

variable {U : Type u} {A : Type v} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (d : CStarMetricSpace U A)

/-- The $A$-valued circle $\{x \in U \mid d(x, x_0) = r\}$ centered at $x_0$ of radius $r$. -/
@[expose]
def circle (x₀ : U) (r : A) : Set U :=
  {x : U | d.dist x x₀ = r}

/-- Definitional unfolding of `CStarMetricSpace.circle`. -/
lemma circle_def (x₀ : U) (r : A) :
    d.circle x₀ r = {x : U | d.dist x x₀ = r} := rfl

/-- Membership characterization for an $A$-valued circle. -/
@[simp, grind =]
lemma mem_circle_iff {x₀ x : U} {r : A} :
    x ∈ d.circle x₀ r ↔ d.dist x x₀ = r := Iff.rfl

/-- The circle of zero radius around $x_0$ reduces to the singleton $\{x_0\}$. -/
@[simp]
lemma circle_zero (x₀ : U) : d.circle x₀ 0 = {x₀} := by
  ext x
  simp

/-- Every $A$-valued circle is closed in the topology induced by `d.toMetricSpace`. -/
lemma isClosed_circle (x₀ : U) (r : A) :
    @IsClosed U d.toMetricSpace.toUniformSpace.toTopologicalSpace (d.circle x₀ r) := by
  let _ : MetricSpace U := d.toMetricSpace
  have hcont : Continuous fun x : U ↦ d.dist x x₀ := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    rw [dist_eq_norm]
    calc
      ‖d.dist y x₀ - d.dist x x₀‖ = ‖d.dist x₀ y - d.dist x₀ x‖ := by
        rw [d.dist_comm y x₀, d.dist_comm x x₀]
      _ ≤ ‖d.dist y x‖ := d.norm_dist_sub_dist_le x₀ y x
      _ = @Dist.dist U d.toMetricSpace.toDist y x := rfl
      _ < ε := hy
  exact isClosed_singleton.preimage hcont

/-- A circle `d.circle x₀ r` is a *fixed circle* of a self-mapping `T : U → U` if `T x = x`
for every `x ∈ d.circle x₀ r`. -/
@[expose]
def IsFixedCircle (T : U → U) (x₀ : U) (r : A) : Prop :=
  ∀ x ∈ d.circle x₀ r, T x = x

/-- Definitional unfolding of `CStarMetricSpace.IsFixedCircle`. -/
lemma isFixedCircle_def (T : U → U) (x₀ : U) (r : A) :
    d.IsFixedCircle T x₀ r = (∀ x ∈ d.circle x₀ r, T x = x) := rfl

/-- Characterization of `CStarMetricSpace.IsFixedCircle` in terms of pointwise equality on
the circle. -/
@[simp, grind =]
lemma isFixedCircle_iff {T : U → U} {x₀ : U} {r : A} :
    d.IsFixedCircle T x₀ r ↔ ∀ x ∈ d.circle x₀ r, T x = x := Iff.rfl

/-- The identity mapping fixes every circle in `(U, A, d)`. -/
lemma isFixedCircle_id (x₀ : U) (r : A) :
    d.IsFixedCircle id x₀ r := fun _ _ ↦ rfl

/-- Fixing the zero-radius circle around $x_0$ is equivalent to `T x₀ = x₀`. -/
lemma isFixedCircle_zero (T : U → U) (x₀ : U) :
    d.IsFixedCircle T x₀ 0 ↔ T x₀ = x₀ := by
  simp [IsFixedCircle]

end Circles

/-! ### Discrete Positive-Element C*-Metric -/

section Discrete

variable (U : Type u) {A : Type v} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The discrete $A$-valued metric on `U` associated to any nonzero positive element
`c : A` with `0 ≤ c` and `c ≠ 0`, taking value `0` on the diagonal and `c` off the diagonal. -/
@[expose]
def discreteMetric [DecidableEq U] (c : A) (hc₀ : 0 ≤ c) (hc : c ≠ 0) :
    CStarMetricSpace U A where
  dist x y := if x = y then 0 else c
  dist_nonneg x y := by
    split_ifs
    · exact le_rfl
    · exact hc₀
  dist_eq_zero {x y} := by
    constructor
    · intro h
      by_contra hne
      simp [hne, hc] at h
    · rintro rfl
      simp
  dist_symm x y := by
    by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h]
  dist_triangle x y z := by
    by_cases hxz : x = z
    · subst hxz
      simp only [↓reduceIte]
      split_ifs <;> simp [hc₀, add_nonneg]
    · simp only [hxz, ↓reduceIte]
      by_cases hxy : x = y
      · subst hxy
        simp [hxz]
      · simp only [hxy, ↓reduceIte]
        split_ifs
        · simp
        · exact le_add_of_nonneg_right hc₀

/-- Evaluation formula for `CStarMetricSpace.discreteMetric`. -/
@[simp]
lemma discreteMetric_dist [DecidableEq U] (c : A) (hc₀ : 0 ≤ c) (hc : c ≠ 0) (x y : U) :
    (discreteMetric U c hc₀ hc).dist x y = if x = y then 0 else c := rfl

end Discrete

/-! ### Noncommutative and Commutative Witnesses -/

section Witnesses

open scoped Matrix.Norms.L2Operator ComplexOrder

/- Noncommutative $C^*$-algebra-valued metric space witness on $\mathbb{R}$ taking values in
$M_2(\mathbb{C})$ equipped with its operator norm and spectral order. -/
example :
    Nonempty (@CStarMetricSpace ℝ (Matrix (Fin 2) (Fin 2) ℂ)
      (@Matrix.instCStarAlgebra (Fin 2) _ _)
      (@CStarAlgebra.spectralOrder (Matrix (Fin 2) (Fin 2) ℂ)
        (@Matrix.instCStarAlgebra (Fin 2) _ _).toNonUnitalCStarAlgebra)
      (@CStarAlgebra.spectralOrderedRing (Matrix (Fin 2) (Fin 2) ℂ)
        (@Matrix.instCStarAlgebra (Fin 2) _ _).toNonUnitalCStarAlgebra)) :=
  let _ := @Matrix.instCStarAlgebra (Fin 2) _ _
  let _ := @CStarAlgebra.spectralOrder (Matrix (Fin 2) (Fin 2) ℂ)
    (@Matrix.instCStarAlgebra (Fin 2) _ _).toNonUnitalCStarAlgebra
  have _ := @CStarAlgebra.spectralOrderedRing (Matrix (Fin 2) (Fin 2) ℂ)
    (@Matrix.instCStarAlgebra (Fin 2) _ _).toNonUnitalCStarAlgebra
  ⟨ofMetricSpace ℝ (Matrix (Fin 2) (Fin 2) ℂ)⟩

/- Commutative $C^*$-algebra-valued metric space witness on $\mathbb{R}$ taking values in
$\mathbb{C} \times \mathbb{C}$. -/
example : Nonempty (CStarMetricSpace ℝ (ℂ × ℂ)) :=
  ⟨ofMetricSpace ℝ (ℂ × ℂ)⟩

end Witnesses

end CStarMetricSpace

end CStarAlgebra
