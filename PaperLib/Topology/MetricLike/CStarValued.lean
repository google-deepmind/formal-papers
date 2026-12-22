module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# C⋆-Algebra Valued Metric and Partial Metric Spaces

This module develops C⋆-algebra valued metric spaces (Ma, Jiang, and Sun) and C⋆-algebra valued
partial metric spaces (Chandok, Kumar, and Park, extending Matthews' partial metric spaces) over
arbitrary carriers `X : Type*` and unital C⋆-algebras `A : Type*` equipped with their spectral
partial order `[PartialOrder A] [StarOrderedRing A]`:

1. **Order-norm unit characterization and monotonicity**: `le_one_iff_norm_le_one`,
   `norm_le_norm_of_nonneg_of_le`, and `mul_star_self_le_algebraMap_sq_iff`.
2. **C⋆-algebra valued metric spaces**: `IsCStarMetric`, `ConvergesTo`, `IsCauchySeq`,
   `IsComplete`, uniqueness of limits, Cauchyness of convergent sequences, joint distance
   continuity, geometric Cauchy criterion, and scalar embedding of `MetricSpace`.
3. **C⋆-algebra valued partial metric spaces and symmetrization**: `IsCStarPartialMetric`,
   `symmMetric`, `PartialConvergesTo`, `IsPartialCauchySeq`, `IsPartialComplete`, equivalence of
   partial Cauchyness and completeness with `symmMetric`, and difference-limit continuity.
4. **Canonical positive-rank partial metric**: `maxOneAddMulStar` on `Set.Icc (0 : ℝ) 1`.

Proofs rely solely on standard Lean axioms.

## Main declarations

- `CStarValuedMetric.le_one_iff_norm_le_one`, `CStarValuedMetric.norm_le_norm_of_nonneg_of_le`,
  `CStarValuedMetric.mul_star_self_le_algebraMap_sq_iff`.
- `CStarValuedMetric.IsCStarMetric`, `CStarValuedMetric.ConvergesTo`,
  `CStarValuedMetric.IsCauchySeq`, `CStarValuedMetric.IsComplete`,
  `CStarValuedMetric.IsCStarMetric.convergesTo_unique`,
  `CStarValuedMetric.IsCStarMetric.isCauchySeq_of_convergesTo`,
  `CStarValuedMetric.IsCStarMetric.tendsto_dist_of_convergesTo`,
  `CStarValuedMetric.IsCStarMetric.isCauchySeq_of_geometric_le`.
- `CStarValuedMetric.IsCStarPartialMetric`, `CStarValuedMetric.symmMetric`,
  `CStarValuedMetric.PartialConvergesTo`, `CStarValuedMetric.IsPartialCauchySeq`,
  `CStarValuedMetric.IsPartialComplete`,
  `CStarValuedMetric.IsCStarPartialMetric.isCStarMetric_symmMetric`,
  `CStarValuedMetric.isPartialCauchySeq_iff_isCauchySeq_symmMetric`,
  `CStarValuedMetric.IsCStarPartialMetric.convergesTo_symmMetric_iff`,
  `CStarValuedMetric.IsCStarPartialMetric.isPartialComplete_iff_isComplete_symmMetric`,
  `CStarValuedMetric.IsCStarPartialMetric.tendsto_sub_self_left_of_convergesTo_symmMetric`,
  `CStarValuedMetric.IsCStarPartialMetric.tendsto_sub_self_right_of_convergesTo_symmMetric`.
- `CStarValuedMetric.isCStarMetric_algebraMap_dist`, `CStarValuedMetric.maxOneAddMulStar`,
  `CStarValuedMetric.isCStarPartialMetric_maxOneAddMulStar`.

## References

* Hafida Massit, Mohamed Rossafi, *$\varphi-$fixed point theorems in $C^{\ast}-$algebra valued
  partial metric spaces*, arXiv:2204.08934 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace CStarValuedMetric

/-! ### 1. Order-Norm Unit Characterization and Monotonicity -/

section OrderNorm

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- In a unital C⋆-algebra, a positive element $a \ge 0$ satisfies $a \le 1$ if and only if
$\|a\| \le 1$. -/
theorem le_one_iff_norm_le_one {a : A} (ha : 0 ≤ a) :
    a ≤ 1 ↔ ‖a‖ ≤ 1 :=
  (CStarAlgebra.norm_le_one_iff_of_nonneg a ha).symm

/-- Monotonicity of the C⋆-norm on the positive cone: if $0 \le a \le b$, then $\|a\| \le \|b\|$. -/
theorem norm_le_norm_of_nonneg_of_le {a b : A} (ha : 0 ≤ a) (hab : a ≤ b) :
    ‖a‖ ≤ ‖b‖ :=
  CStarAlgebra.norm_le_norm_of_le_of_nonneg hab ha

/-- If $0 \le a \le r \cdot a$ in a C⋆-algebra for a real scalar $r < 1$, then $a = 0$. -/
theorem eq_zero_of_nonneg_of_le_smul {a : A} {r : ℝ} (ha : 0 ≤ a) (hr : r < 1)
    (hle : a ≤ r • a) : a = 0 := by
  rcases le_or_gt r 0 with hr0 | hr0
  · have hle0 : r • a ≤ 0 := smul_nonpos_of_nonpos_of_nonneg hr0 ha
    exact le_antisymm (hle.trans hle0) ha
  · have hnorm : ‖a‖ ≤ ‖r • a‖ := norm_le_norm_of_nonneg_of_le ha hle
    rw [norm_smul, Real.norm_of_nonneg hr0.le] at hnorm
    by_contra hne
    have hpos : 0 < ‖a‖ := norm_pos_iff.mpr hne
    have hlt : r * ‖a‖ < 1 * ‖a‖ := mul_lt_mul_of_pos_right hr hpos
    linarith

/-- For any element $a$ in a unital C⋆-algebra and $\varepsilon \ge 0$,
$a a^\ast \le \varepsilon^2 \cdot 1$ holds if and only if $\|a\| \le \varepsilon$. -/
theorem mul_star_self_le_algebraMap_sq_iff {a : A} {ε : ℝ} (hε : 0 ≤ ε) :
    a * star a ≤ algebraMap ℝ A (ε ^ 2) ↔ ‖a‖ ≤ ε := by
  have hpos : 0 ≤ a * star a := mul_star_self_nonneg a
  rw [← CStarAlgebra.norm_le_iff_le_algebraMap (a * star a) (sq_nonneg ε) hpos,
    CStarRing.norm_self_mul_star, ← sq]
  exact sq_le_sq₀ (norm_nonneg a) hε

end OrderNorm

/-! ### 2. C⋆-Algebra Valued Metric Spaces -/

section CStarMetricDefs

variable {X A : Type*} [CStarAlgebra A] [PartialOrder A]

/-- A mapping $d : X \times X \to A$ into a unital C⋆-algebra $A$ is a *C⋆-algebra valued metric*
on $X$ if it takes values in the positive cone, separates points ($d(x, y) = 0 \iff x = y$), is
symmetric, and satisfies the triangle inequality $d(x, y) \le d(x, z) + d(z, y)$. -/
def IsCStarMetric (d : X → X → A) : Prop :=
  (∀ x y, 0 ≤ d x y) ∧
    (∀ x y, d x y = 0 ↔ x = y) ∧
    (∀ x y, d x y = d y x) ∧
    ∀ x y z, d x y ≤ d x z + d z y

lemma isCStarMetric_def (d : X → X → A) :
    IsCStarMetric d =
      ((∀ x y, 0 ≤ d x y) ∧
        (∀ x y, d x y = 0 ↔ x = y) ∧
        (∀ x y, d x y = d y x) ∧
        ∀ x y z, d x y ≤ d x z + d z y) := by
  rfl

lemma isCStarMetric_iff {d : X → X → A} :
    IsCStarMetric d ↔
      (∀ x y, 0 ≤ d x y) ∧
        (∀ x y, d x y = 0 ↔ x = y) ∧
        (∀ x y, d x y = d y x) ∧
        ∀ x y z, d x y ≤ d x z + d z y := Iff.rfl

/-- Nonnegativity $0 \le d(x, y)$ of a C⋆-algebra valued metric. -/
lemma IsCStarMetric.nonneg {d : X → X → A} (hd : IsCStarMetric d) (x y : X) :
    0 ≤ d x y := hd.1 x y

/-- Point separation $d(x, y) = 0 \iff x = y$. -/
lemma IsCStarMetric.eq_zero_iff {d : X → X → A} (hd : IsCStarMetric d) {x y : X} :
    d x y = 0 ↔ x = y := hd.2.1 x y

/-- Zero self-distance $d(x, x) = 0$. -/
lemma IsCStarMetric.self {d : X → X → A} (hd : IsCStarMetric d) (x : X) :
    d x x = 0 := (hd.eq_zero_iff).mpr rfl

/-- Equality from zero distance $d(x, y) = 0 \implies x = y$. -/
lemma IsCStarMetric.eq_of_eq_zero {d : X → X → A} (hd : IsCStarMetric d) {x y : X}
    (h : d x y = 0) : x = y := (hd.eq_zero_iff).mp h

/-- Symmetry $d(x, y) = d(y, x)$ of a C⋆-algebra valued metric. -/
lemma IsCStarMetric.symm {d : X → X → A} (hd : IsCStarMetric d) (x y : X) :
    d x y = d y x := hd.2.2.1 x y

/-- Triangle inequality $d(x, y) \le d(x, z) + d(z, y)$ of a C⋆-algebra valued metric. -/
lemma IsCStarMetric.triangle {d : X → X → A} (hd : IsCStarMetric d) (x y z : X) :
    d x y ≤ d x z + d z y := hd.2.2.2 x y z

end CStarMetricDefs

section CStarMetricSeq

variable {X A : Type*} [CStarAlgebra A]

/-- A sequence $u : \mathbb{N} \to X$ *converges* to $x \in X$ with respect to $d$ if
$\lim_{n \to \infty} d(u_n, x) = 0$ in the norm topology of $A$. -/
def ConvergesTo (d : X → X → A) (u : ℕ → X) (x : X) : Prop :=
  Tendsto (fun n ↦ d (u n) x) atTop (𝓝 0)

lemma convergesTo_def (d : X → X → A) (u : ℕ → X) (x : X) :
    ConvergesTo d u x = Tendsto (fun n ↦ d (u n) x) atTop (𝓝 0) := by
  rfl

lemma convergesTo_iff {d : X → X → A} {u : ℕ → X} {x : X} :
    ConvergesTo d u x ↔ Tendsto (fun n ↦ d (u n) x) atTop (𝓝 0) := Iff.rfl

/-- Norm characterization of convergence with respect to $d$. -/
lemma convergesTo_iff_norm {d : X → X → A} {u : ℕ → X} {x : X} :
    ConvergesTo d u x ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ‖d (u n) x‖ ≤ ε := by
  rw [convergesTo_iff, Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n hn ↦ by simpa [dist_zero_right] using (hN n hn).le⟩
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_zero_right]
    exact (hN n hn).trans_lt (half_lt_self hε)

/-- Shift invariance of convergence: $(u_{n+k})$ converges to $x$ iff $(u_n)$ converges to $x$. -/
lemma convergesTo_add_iff {d : X → X → A} {u : ℕ → X} {x : X} (k : ℕ) :
    ConvergesTo d (fun n ↦ u (n + k)) x ↔ ConvergesTo d u x := by
  simpa only [convergesTo_iff] using
    (tendsto_add_atTop_iff_nat (f := fun n ↦ d (u n) x) k)

/-- A sequence $u : \mathbb{N} \to X$ is a *Cauchy sequence* with respect to $d$ if for every
$\varepsilon > 0$ there exists $N \in \mathbb{N}$ such that $\|d(u_n, u_m)\| \le \varepsilon$ for
all $n, m \ge N$. -/
def IsCauchySeq (d : X → X → A) (u : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ‖d (u n) (u m)‖ ≤ ε

lemma isCauchySeq_def (d : X → X → A) (u : ℕ → X) :
    IsCauchySeq d u = (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ‖d (u n) (u m)‖ ≤ ε) := by
  rfl

lemma isCauchySeq_iff {d : X → X → A} {u : ℕ → X} :
    IsCauchySeq d u ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ‖d (u n) (u m)‖ ≤ ε := Iff.rfl

/-- A C⋆-algebra valued metric space $(X, A, d)$ is *complete* if every Cauchy sequence with
respect to $d$ converges with respect to $d$ to some point in $X$. -/
def IsComplete (d : X → X → A) : Prop :=
  ∀ u : ℕ → X, IsCauchySeq d u → ∃ x : X, ConvergesTo d u x

lemma isComplete_def (d : X → X → A) :
    IsComplete d = (∀ u : ℕ → X, IsCauchySeq d u → ∃ x : X, ConvergesTo d u x) := by
  rfl

lemma isComplete_iff {d : X → X → A} :
    IsComplete d ↔ ∀ u : ℕ → X, IsCauchySeq d u → ∃ x : X, ConvergesTo d u x := Iff.rfl

end CStarMetricSeq

section CStarMetricProps

variable {X A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Self-adjointness of values $d(x, y)$ of a C⋆-algebra valued metric. -/
lemma IsCStarMetric.isSelfAdjoint {d : X → X → A} (hd : IsCStarMetric d) (x y : X) :
    IsSelfAdjoint (d x y) :=
  IsSelfAdjoint.of_nonneg (hd.nonneg x y)

/-- Norm triangle inequality $\|d(x, y)\| \le \|d(x, z)\| + \|d(z, y)\|$. -/
lemma IsCStarMetric.norm_triangle {d : X → X → A} (hd : IsCStarMetric d) (x y z : X) :
    ‖d x y‖ ≤ ‖d x z‖ + ‖d z y‖ :=
  (norm_le_norm_of_nonneg_of_le (hd.nonneg x y) (hd.triangle x y z)).trans (norm_add_le _ _)

omit [StarOrderedRing A] in
/-- Constant sequences converge in any C⋆-algebra valued metric space. -/
lemma IsCStarMetric.convergesTo_const {d : X → X → A} (hd : IsCStarMetric d) (x : X) :
    ConvergesTo d (fun _ ↦ x) x := by
  simp [convergesTo_iff, hd.self x]

/-- Uniqueness of limits in a C⋆-algebra valued metric space. -/
theorem IsCStarMetric.convergesTo_unique {d : X → X → A} (hd : IsCStarMetric d) {u : ℕ → X}
    {x y : X} (hx : ConvergesTo d u x) (hy : ConvergesTo d u y) : x = y := by
  apply hd.eq_of_eq_zero
  rw [← norm_eq_zero]
  have hsum : Tendsto (fun n ↦ ‖d (u n) x‖ + ‖d (u n) y‖) atTop (𝓝 0) := by
    simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hx).add
      (tendsto_zero_iff_norm_tendsto_zero.mp hy)
  apply le_antisymm _ (norm_nonneg _)
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hsum fun n ↦ by
    simpa [hd.symm x (u n)] using hd.norm_triangle x y (u n)

/-- Every convergent sequence in a C⋆-algebra valued metric space is Cauchy. -/
theorem IsCStarMetric.isCauchySeq_of_convergesTo {d : X → X → A} (hd : IsCStarMetric d)
    {u : ℕ → X} {x : X} (hu : ConvergesTo d u x) : IsCauchySeq d u := by
  intro ε hε
  obtain ⟨N, hN⟩ := convergesTo_iff_norm.mp hu (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn m hm ↦ ?_⟩
  calc
    ‖d (u n) (u m)‖ ≤ ‖d (u n) x‖ + ‖d x (u m)‖ := hd.norm_triangle (u n) (u m) x
    _ = ‖d (u n) x‖ + ‖d (u m) x‖ := by rw [hd.symm x (u m)]
    _ ≤ ε / 2 + ε / 2 := add_le_add (hN n hn) (hN m hm)
    _ = ε := add_halves ε

/-- Joint sequential continuity of a C⋆-algebra valued metric $d$. -/
theorem IsCStarMetric.tendsto_dist_of_convergesTo {d : X → X → A} (hd : IsCStarMetric d)
    {u v : ℕ → X} {x y : X} (hu : ConvergesTo d u x) (hv : ConvergesTo d v y) :
    Tendsto (fun n ↦ d (u n) (v n)) atTop (𝓝 (d x y)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hdom : Tendsto (fun n ↦ ‖d (u n) x‖ + ‖d (v n) y‖) atTop (𝓝 0) := by
    simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hu).add
      (tendsto_zero_iff_norm_tendsto_zero.mp hv)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdom
  have h1 : d (u n) (v n) - d x y ≤ d (u n) x + d (v n) y := by
    have htri : d (u n) (v n) ≤ d (u n) x + (d x y + d y (v n)) :=
      (hd.triangle (u n) (v n) x).trans (add_le_add_right (hd.triangle x (v n) y) _)
    rw [hd.symm y (v n)] at htri
    exact sub_le_iff_le_add.mpr (by simpa [add_assoc, add_comm, add_left_comm] using htri)
  have h2 : -(d (u n) x + d (v n) y) ≤ d (u n) (v n) - d x y := by
    have htri : d x y ≤ d x (u n) + (d (u n) (v n) + d (v n) y) :=
      (hd.triangle x y (u n)).trans (add_le_add_right (hd.triangle (u n) y (v n)) _)
    rw [hd.symm x (u n)] at htri
    rw [neg_le_sub_iff_le_add]
    simpa [add_assoc, add_comm, add_left_comm] using htri
  have hsa : IsSelfAdjoint (d (u n) (v n) - d x y) :=
    (hd.isSelfAdjoint (u n) (v n)).sub (hd.isSelfAdjoint x y)
  calc
    ‖d (u n) (v n) - d x y‖
      ≤ max ‖-(d (u n) x + d (v n) y)‖ ‖d (u n) x + d (v n) y‖ :=
        IsSelfAdjoint.norm_le_max_of_le_of_le h2 h1 hsa
    _ = ‖d (u n) x + d (v n) y‖ := by rw [norm_neg, max_self]
    _ ≤ ‖d (u n) x‖ + ‖d (v n) y‖ := norm_add_le _ _

/-- Telescoping geometric estimate: if $d(u_{n+1}, u_n) \le k^n b$ for all $n$, with $b \ge 0$ and
$k \in [0, 1)$, then $d(u_n, u_{n+m}) \le \frac{k^n(1 - k^m)}{1 - k} b$. -/
theorem IsCStarMetric.dist_le_geometric_sum {d : X → X → A} (hd : IsCStarMetric d) {u : ℕ → X}
    {b : A} {k : ℝ} (hk1 : k < 1)
    (hstep : ∀ n : ℕ, d (u (n + 1)) (u n) ≤ (k ^ n) • b) (n m : ℕ) :
    d (u n) (u (n + m)) ≤ (k ^ n * (1 - k ^ m) / (1 - k)) • b := by
  have h1k : (1 : ℝ) - k ≠ 0 := sub_ne_zero.mpr hk1.ne'
  induction m with
  | zero =>
    simp [hd.self (u n)]
  | succ m ih =>
    calc
      d (u n) (u (n + (m + 1)))
        ≤ d (u n) (u (n + m)) + d (u (n + m)) (u (n + m + 1)) :=
          hd.triangle (u n) (u (n + m + 1)) (u (n + m))
      _ = d (u n) (u (n + m)) + d (u (n + m + 1)) (u (n + m)) := by
          rw [hd.symm (u (n + m)) (u (n + m + 1))]
      _ ≤ (k ^ n * (1 - k ^ m) / (1 - k)) • b + (k ^ (n + m)) • b :=
          add_le_add ih (hstep (n + m))
      _ = (k ^ n * (1 - k ^ m) / (1 - k) + k ^ (n + m)) • b := (add_smul _ _ b).symm
      _ = (k ^ n * (1 - k ^ (m + 1)) / (1 - k)) • b := by
          congr 1
          field_simp [h1k]
          ring

/-- Geometric Cauchy criterion: if $d(u_{n+1}, u_n) \le k^n b$ for all $n$, where $b \ge 0$ and
$k \in [0, 1)$, then $(u_n)$ is a Cauchy sequence with respect to $d$. -/
theorem IsCStarMetric.isCauchySeq_of_geometric_le {d : X → X → A} (hd : IsCStarMetric d)
    {u : ℕ → X} {b : A} {k : ℝ} (hb : 0 ≤ b) (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hstep : ∀ n : ℕ, d (u (n + 1)) (u n) ≤ (k ^ n) • b) :
    IsCauchySeq d u := by
  have h1k : 0 < 1 - k := sub_pos.mpr hk1
  have htend : Tendsto (fun N : ℕ ↦ (k ^ N / (1 - k)) * ‖b‖) atTop (𝓝 0) := by
    simpa [zero_div, zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hk0 hk1).div_const (1 - k)).mul_const ‖b‖
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
  refine ⟨N, fun p hp q hq ↦ ?_⟩
  have hbound : ∀ i j : ℕ, N ≤ i → i ≤ j → ‖d (u i) (u j)‖ ≤ ε := by
    intro i j hi hij
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
    have hcoef_le : k ^ i * (1 - k ^ m) / (1 - k) ≤ k ^ i / (1 - k) := by
      apply div_le_div_of_nonneg_right _ h1k.le
      have hkm : 0 ≤ k ^ m := pow_nonneg hk0 m
      nlinarith [pow_nonneg hk0 i]
    have hsmul : d (u i) (u (i + m)) ≤ (k ^ i / (1 - k)) • b :=
      (hd.dist_le_geometric_sum hk1 hstep i m).trans
        (smul_le_smul_of_nonneg_right hcoef_le hb)
    have hki_nonneg : 0 ≤ k ^ i / (1 - k) := div_nonneg (pow_nonneg hk0 i) h1k.le
    calc
      ‖d (u i) (u (i + m))‖
        ≤ ‖(k ^ i / (1 - k)) • b‖ := norm_le_norm_of_nonneg_of_le (hd.nonneg _ _) hsmul
      _ = (k ^ i / (1 - k)) * ‖b‖ := by rw [norm_smul, Real.norm_of_nonneg hki_nonneg]
      _ ≤ ε := by
        have hNi := hN i hi
        rw [Real.dist_0_eq_abs, abs_of_nonneg (mul_nonneg hki_nonneg (norm_nonneg b))] at hNi
        exact hNi.le
  rcases le_total p q with hpq | hqp
  · exact hbound p q hp hpq
  · rw [hd.symm (u p) (u q)]
    exact hbound q p hq hqp

/-- A priori error bound for limits under a geometric step estimate: if $d(u_{n+1}, u_n) \le k^n b$
with $k \in [0, 1)$, and $(u_n)$ converges to $z$, then $d(u_n, z) \le \frac{k^n}{1 - k} b$ for
every $n \in \mathbb{N}$. -/
theorem IsCStarMetric.dist_limit_le_geometric {d : X → X → A} (hd : IsCStarMetric d) {u : ℕ → X}
    {z : X} {b : A} {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hstep : ∀ n : ℕ, d (u (n + 1)) (u n) ≤ (k ^ n) • b)
    (hlim : ConvergesTo d u z) (n : ℕ) :
    d (u n) z ≤ (k ^ n / (1 - k)) • b := by
  have hshift : ConvergesTo d (fun m ↦ u (m + n)) z := (convergesTo_add_iff n).mpr hlim
  have hdist : Tendsto (fun m ↦ d (u n) (u (n + m))) atTop (𝓝 (d (u n) z)) := by
    have h := hd.tendsto_dist_of_convergesTo (hd.convergesTo_const (u n)) hshift
    simpa [Nat.add_comm] using h
  have hrhs : Tendsto (fun m : ℕ ↦ (k ^ n * (1 - k ^ m) / (1 - k)) • b) atTop
      (𝓝 ((k ^ n / (1 - k)) • b)) := by
    have hpow : Tendsto (fun m : ℕ ↦ k ^ n * (1 - k ^ m) / (1 - k)) atTop
        (𝓝 (k ^ n * (1 - 0) / (1 - k))) :=
      ((tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hk0 hk1)).const_mul
        (k ^ n)).div_const (1 - k)
    simpa using hpow.smul_const b
  exact le_of_tendsto_of_tendsto hdist hrhs (Filter.Eventually.of_forall fun m ↦
    hd.dist_le_geometric_sum hk1 hstep n m)

end CStarMetricProps

/-! ### 3. C⋆-Algebra Valued Partial Metric Spaces and Symmetrization -/

section CStarPartialMetricDefs

variable {X A : Type*} [CStarAlgebra A] [PartialOrder A]

/-- A mapping $p : X \times X \to A$ into a unital C⋆-algebra $A$ is a *C⋆-algebra valued partial
metric* on $X$ if:
(i) $0 \le p(x, y)$ and $(p(x, x) = p(y, y) \land p(y, y) = p(x, y)) \iff x = y$;
(ii) $p(x, y) = p(y, x)$;
(iii) $p(x, x) \le p(x, y)$;
(iv) $p(x, y) \le p(x, z) + p(z, y) - p(z, z)$. -/
def IsCStarPartialMetric (p : X → X → A) : Prop :=
  (∀ x y, 0 ≤ p x y) ∧
    (∀ x y, p x x = p y y ∧ p y y = p x y ↔ x = y) ∧
    (∀ x y, p x y = p y x) ∧
    (∀ x y, p x x ≤ p x y) ∧
    ∀ x y z, p x y ≤ p x z + p z y - p z z

lemma isCStarPartialMetric_def (p : X → X → A) :
    IsCStarPartialMetric p =
      ((∀ x y, 0 ≤ p x y) ∧
        (∀ x y, p x x = p y y ∧ p y y = p x y ↔ x = y) ∧
        (∀ x y, p x y = p y x) ∧
        (∀ x y, p x x ≤ p x y) ∧
        ∀ x y z, p x y ≤ p x z + p z y - p z z) := by
  rfl

lemma isCStarPartialMetric_iff {p : X → X → A} :
    IsCStarPartialMetric p ↔
      (∀ x y, 0 ≤ p x y) ∧
        (∀ x y, p x x = p y y ∧ p y y = p x y ↔ x = y) ∧
        (∀ x y, p x y = p y x) ∧
        (∀ x y, p x x ≤ p x y) ∧
        ∀ x y z, p x y ≤ p x z + p z y - p z z := Iff.rfl

/-- Nonnegativity $0 \le p(x, y)$ of a C⋆-algebra valued partial metric. -/
lemma IsCStarPartialMetric.nonneg {p : X → X → A} (hp : IsCStarPartialMetric p) (x y : X) :
    0 ≤ p x y := hp.1 x y

/-- Point separation characterization $p(x, x) = p(y, y) = p(x, y) \iff x = y$. -/
lemma IsCStarPartialMetric.self_eq_iff {p : X → X → A} (hp : IsCStarPartialMetric p) (x y : X) :
    p x x = p y y ∧ p y y = p x y ↔ x = y := hp.2.1 x y

/-- Symmetry $p(x, y) = p(y, x)$ of a C⋆-algebra valued partial metric. -/
lemma IsCStarPartialMetric.symm {p : X → X → A} (hp : IsCStarPartialMetric p) (x y : X) :
    p x y = p y x := hp.2.2.1 x y

/-- Small self-distance $p(x, x) \le p(x, y)$ on the first argument. -/
lemma IsCStarPartialMetric.self_le_left {p : X → X → A} (hp : IsCStarPartialMetric p) (x y : X) :
    p x x ≤ p x y := hp.2.2.2.1 x y

/-- Small self-distance $p(y, y) \le p(x, y)$ on the second argument. -/
lemma IsCStarPartialMetric.self_le_right {p : X → X → A} (hp : IsCStarPartialMetric p) (x y : X) :
    p y y ≤ p x y := by
  rw [hp.symm x y]
  exact hp.self_le_left y x

/-- Modified triangle inequality $p(x, y) \le p(x, z) + p(z, y) - p(z, z)$. -/
lemma IsCStarPartialMetric.triangle {p : X → X → A} (hp : IsCStarPartialMetric p) (x y z : X) :
    p x y ≤ p x z + p z y - p z z := hp.2.2.2.2 x y z

/-- If $p(x, y) = 0$ in a C⋆-algebra valued partial metric space, then $x = y$. -/
theorem IsCStarPartialMetric.eq_of_eq_zero {p : X → X → A} (hp : IsCStarPartialMetric p) {x y : X}
    (hxy : p x y = 0) : x = y := by
  have hx : p x x = 0 := le_antisymm ((hp.self_le_left x y).trans_eq hxy) (hp.nonneg x x)
  have hy : p y y = 0 := le_antisymm ((hp.self_le_right x y).trans_eq hxy) (hp.nonneg y y)
  exact (hp.self_eq_iff x y).mp ⟨hx.trans hy.symm, hy.trans hxy.symm⟩

/-- Every C⋆-algebra valued metric is a C⋆-algebra valued partial metric with zero self-distance. -/
theorem IsCStarMetric.isCStarPartialMetric {d : X → X → A} (hd : IsCStarMetric d) :
    IsCStarPartialMetric d := by
  refine ⟨hd.nonneg, fun x y ↦ ?_, hd.symm, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · simp [hd.self x, hd.self y, eq_comm, hd.eq_zero_iff]
  · simpa [hd.self x] using hd.nonneg x y
  · simpa [hd.self z] using hd.triangle x y z

/-- A sequence $u : \mathbb{N} \to X$ is a *partial Cauchy sequence* in $(X, A, p)$ if for every
$\varepsilon > 0$ there exists $N \in \mathbb{N}$ such that for all $n, m > N$,
$(p(u_n, u_m) - \frac{1}{2}p(u_n, u_n) - \frac{1}{2}p(u_m, u_m))
(p(u_n, u_m) - \frac{1}{2}p(u_n, u_n) - \frac{1}{2}p(u_m, u_m))^\ast \le \varepsilon^2 \cdot 1$. -/
def IsPartialCauchySeq (p : X → X → A) (u : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n > N, ∀ m > N,
    (p (u n) (u m) - (1 / 2 : ℝ) • p (u n) (u n) - (1 / 2 : ℝ) • p (u m) (u m)) *
      star (p (u n) (u m) - (1 / 2 : ℝ) • p (u n) (u n) - (1 / 2 : ℝ) • p (u m) (u m)) ≤
        algebraMap ℝ A (ε ^ 2)

lemma isPartialCauchySeq_def (p : X → X → A) (u : ℕ → X) :
    IsPartialCauchySeq p u =
      (∀ ε > 0, ∃ N : ℕ, ∀ n > N, ∀ m > N,
        (p (u n) (u m) - (1 / 2 : ℝ) • p (u n) (u n) - (1 / 2 : ℝ) • p (u m) (u m)) *
          star (p (u n) (u m) - (1 / 2 : ℝ) • p (u n) (u n) - (1 / 2 : ℝ) • p (u m) (u m)) ≤
            algebraMap ℝ A (ε ^ 2)) := by
  rfl

lemma isPartialCauchySeq_iff {p : X → X → A} {u : ℕ → X} :
    IsPartialCauchySeq p u ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ n > N, ∀ m > N,
        (p (u n) (u m) - (1 / 2 : ℝ) • p (u n) (u n) - (1 / 2 : ℝ) • p (u m) (u m)) *
          star (p (u n) (u m) - (1 / 2 : ℝ) • p (u n) (u n) - (1 / 2 : ℝ) • p (u m) (u m)) ≤
            algebraMap ℝ A (ε ^ 2) := Iff.rfl

end CStarPartialMetricDefs

section CStarPartialMetricSeq

variable {X A : Type*} [CStarAlgebra A]

/-- The *symmetrized C⋆-algebra valued metric* $p^s(x, y) = 2 p(x, y) - p(x, x) - p(y, y)$
associated to a C⋆-algebra valued partial metric $p$. -/
noncomputable def symmMetric (p : X → X → A) (x y : X) : A :=
  (2 : ℝ) • p x y - p x x - p y y

lemma symmMetric_def (p : X → X → A) :
    symmMetric p = fun x y ↦ (2 : ℝ) • p x y - p x x - p y y := by
  rfl

@[simp, grind =]
lemma symmMetric_apply (p : X → X → A) (x y : X) :
    symmMetric p x y = (2 : ℝ) • p x y - p x x - p y y := by
  rfl

/-- Decomposition $p^s(x, y) = (p(x, y) - p(x, x)) + (p(x, y) - p(y, y))$. -/
lemma symmMetric_eq_add_sub (p : X → X → A) (x y : X) :
    symmMetric p x y = (p x y - p x x) + (p x y - p y y) := by
  rw [symmMetric_apply, two_smul]
  abel

/-- Half-symmetrized identity $p(x, y) - \frac{1}{2}p(x, x) - \frac{1}{2}p(y, y) =
\frac{1}{2} p^s(x, y)$. -/
lemma half_symmMetric_eq (p : X → X → A) (x y : X) :
    p x y - (1 / 2 : ℝ) • p x x - (1 / 2 : ℝ) • p y y = (1 / 2 : ℝ) • symmMetric p x y := by
  rw [symmMetric_apply, smul_sub, smul_sub, smul_smul]
  norm_num

/-- Sequential convergence in a C⋆-algebra valued partial metric space $(X, A, p)$:
$\lim_{n \to \infty} (p(u_n, x) - p(x, x)) = 0$. -/
def PartialConvergesTo (p : X → X → A) (u : ℕ → X) (x : X) : Prop :=
  Tendsto (fun n ↦ p (u n) x - p x x) atTop (𝓝 0)

lemma partialConvergesTo_def (p : X → X → A) (u : ℕ → X) (x : X) :
    PartialConvergesTo p u x = Tendsto (fun n ↦ p (u n) x - p x x) atTop (𝓝 0) := by
  rfl

lemma partialConvergesTo_iff {p : X → X → A} {u : ℕ → X} {x : X} :
    PartialConvergesTo p u x ↔ Tendsto (fun n ↦ p (u n) x - p x x) atTop (𝓝 0) := Iff.rfl

end CStarPartialMetricSeq

section CStarPartialComplete

variable {X A : Type*} [CStarAlgebra A] [PartialOrder A]

/-- Completeness of a C⋆-algebra valued partial metric space $(X, A, p)$: every partial Cauchy
sequence converges to some $x \in X$ satisfying
$\lim_{n \to \infty} (p(u_n, x) - \frac{1}{2}p(u_n, u_n) - \frac{1}{2}p(x, x)) = 0$. -/
def IsPartialComplete (p : X → X → A) : Prop :=
  ∀ u : ℕ → X, IsPartialCauchySeq p u →
    ∃ x : X, PartialConvergesTo p u x ∧
      Tendsto (fun n ↦ p (u n) x - (1 / 2 : ℝ) • p (u n) (u n) - (1 / 2 : ℝ) • p x x) atTop (𝓝 0)

lemma isPartialComplete_def (p : X → X → A) :
    IsPartialComplete p =
      (∀ u : ℕ → X, IsPartialCauchySeq p u →
        ∃ x : X, PartialConvergesTo p u x ∧
          Tendsto (fun n ↦ p (u n) x - (1 / 2 : ℝ) • p (u n) (u n) - (1 / 2 : ℝ) • p x x)
            atTop (𝓝 0)) := by
  rfl

lemma isPartialComplete_iff {p : X → X → A} :
    IsPartialComplete p ↔
      ∀ u : ℕ → X, IsPartialCauchySeq p u →
        ∃ x : X, PartialConvergesTo p u x ∧
          Tendsto (fun n ↦ p (u n) x - (1 / 2 : ℝ) • p (u n) (u n) - (1 / 2 : ℝ) • p x x)
            atTop (𝓝 0) := Iff.rfl

end CStarPartialComplete

section CStarPartialMetricProps

variable {X A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Self-adjointness of values $p(x, y)$ of a C⋆-algebra valued partial metric. -/
lemma IsCStarPartialMetric.isSelfAdjoint {p : X → X → A} (hp : IsCStarPartialMetric p) (x y : X) :
    IsSelfAdjoint (p x y) :=
  IsSelfAdjoint.of_nonneg (hp.nonneg x y)

/-- Nonnegativity of $p(x, y) - p(x, x)$. -/
lemma IsCStarPartialMetric.sub_self_left_nonneg {p : X → X → A} (hp : IsCStarPartialMetric p)
    (x y : X) : 0 ≤ p x y - p x x :=
  sub_nonneg.mpr (hp.self_le_left x y)

/-- Nonnegativity of $p(x, y) - p(y, y)$. -/
lemma IsCStarPartialMetric.sub_self_right_nonneg {p : X → X → A} (hp : IsCStarPartialMetric p)
    (x y : X) : 0 ≤ p x y - p y y :=
  sub_nonneg.mpr (hp.self_le_right x y)

/-- For any C⋆-algebra valued partial metric $p$, its symmetrization $p^s$ is a C⋆-algebra valued
metric on $X$. -/
theorem IsCStarPartialMetric.isCStarMetric_symmMetric {p : X → X → A}
    (hp : IsCStarPartialMetric p) : IsCStarMetric (symmMetric p) := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · rw [symmMetric_eq_add_sub]
    exact add_nonneg (hp.sub_self_left_nonneg x y) (hp.sub_self_right_nonneg x y)
  · constructor
    · intro h0
      have hsum : (p x y - p x x) + (p x y - p y y) = 0 := by
        rwa [← symmMetric_eq_add_sub]
      have h1 : p x y - p x x = 0 := by
        apply le_antisymm _ (hp.sub_self_left_nonneg x y)
        calc
          p x y - p x x ≤ (p x y - p x x) + (p x y - p y y) :=
            le_add_of_nonneg_right (hp.sub_self_right_nonneg x y)
          _ = 0 := hsum
      have h2 : p x y - p y y = 0 := by
        apply le_antisymm _ (hp.sub_self_right_nonneg x y)
        calc
          p x y - p y y ≤ (p x y - p x x) + (p x y - p y y) :=
            le_add_of_nonneg_left (hp.sub_self_left_nonneg x y)
          _ = 0 := hsum
      have hxy_xx : p x y = p x x := sub_eq_zero.mp h1
      have hxy_yy : p x y = p y y := sub_eq_zero.mp h2
      exact (hp.self_eq_iff x y).mp ⟨hxy_xx.symm.trans hxy_yy, hxy_yy.symm⟩
    · rintro rfl
      rw [symmMetric_eq_add_sub]
      simp
  · simp only [symmMetric_apply, hp.symm x y]
    abel
  · have htri := smul_le_smul_of_nonneg_left (hp.triangle x y z) (by positivity : (0 : ℝ) ≤ 2)
    rw [smul_sub, smul_add] at htri
    have hsub := sub_le_sub_right (sub_le_sub_right htri (p x x)) (p y y)
    calc
      symmMetric p x y = (2 : ℝ) • p x y - p x x - p y y := symmMetric_apply p x y
      _ ≤ ((2 : ℝ) • p x z + (2 : ℝ) • p z y - (2 : ℝ) • p z z) - p x x - p y y := hsub
      _ = symmMetric p x z + symmMetric p z y := by
          simp only [symmMetric_apply, two_smul]
          abel

/-- A sequence is a partial Cauchy sequence with respect to $p$ if and only if it is a Cauchy
sequence with respect to the symmetrized function $p^s$. -/
theorem isPartialCauchySeq_iff_isCauchySeq_symmMetric
    {p : X → X → A} {u : ℕ → X} :
    IsPartialCauchySeq p u ↔ IsCauchySeq (symmMetric p) u := by
  constructor
  · intro hc ε hε
    obtain ⟨N, hN⟩ := hc (ε / 2) (half_pos hε)
    refine ⟨N + 1, fun n hn m hm ↦ ?_⟩
    have hn' : n > N := Nat.lt_of_succ_le hn
    have hm' : m > N := Nat.lt_of_succ_le hm
    have hle := hN n hn' m hm'
    rw [half_symmMetric_eq] at hle
    have hnorm := (mul_star_self_le_algebraMap_sq_iff (half_pos hε).le).mp hle
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)] at hnorm
    linarith
  · intro hc ε hε
    obtain ⟨N, hN⟩ := hc (2 * ε) (by positivity)
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    have hnm := hN n hn.le m hm.le
    rw [half_symmMetric_eq]
    rw [mul_star_self_le_algebraMap_sq_iff hε.le, norm_smul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    linarith

/-- Characterization of convergence in $p^s$: $\lim_{n \to \infty} p^s(u_n, x) = 0$ holds if and
only if both $\lim_{n \to \infty} (p(u_n, x) - p(u_n, u_n)) = 0$ and
$\lim_{n \to \infty} (p(u_n, x) - p(x, x)) = 0$. -/
theorem IsCStarPartialMetric.convergesTo_symmMetric_iff {p : X → X → A}
    (hp : IsCStarPartialMetric p) {u : ℕ → X} {x : X} :
    ConvergesTo (symmMetric p) u x ↔
      Tendsto (fun n ↦ p (u n) x - p (u n) (u n)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ p (u n) x - p x x) atTop (𝓝 0) := by
  constructor
  · intro h
    have hnorm : Tendsto (fun n ↦ ‖symmMetric p (u n) x‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp h
    refine ⟨tendsto_zero_iff_norm_tendsto_zero.mpr ?_,
      tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
    · refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hnorm
      refine norm_le_norm_of_nonneg_of_le (hp.sub_self_left_nonneg (u n) x) ?_
      rw [symmMetric_eq_add_sub]
      exact le_add_of_nonneg_right (hp.sub_self_right_nonneg (u n) x)
    · refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hnorm
      refine norm_le_norm_of_nonneg_of_le (hp.sub_self_right_nonneg (u n) x) ?_
      rw [symmMetric_eq_add_sub]
      exact le_add_of_nonneg_left (hp.sub_self_left_nonneg (u n) x)
  · rintro ⟨h1, h2⟩
    rw [convergesTo_iff]
    have hsum : Tendsto (fun n ↦ (p (u n) x - p (u n) (u n)) + (p (u n) x - p x x))
        atTop (𝓝 0) := by
      simpa using h1.add h2
    exact hsum.congr fun n ↦ (symmMetric_eq_add_sub p (u n) x).symm

/-- A C⋆-algebra valued partial metric space $(X, A, p)$ is complete if and only if the
symmetrized C⋆-algebra valued metric space $(X, A, p^s)$ is complete. -/
theorem IsCStarPartialMetric.isPartialComplete_iff_isComplete_symmMetric
    {p : X → X → A} (hp : IsCStarPartialMetric p) :
    IsPartialComplete p ↔ IsComplete (symmMetric p) := by
  constructor
  · intro hcomp u hu
    obtain ⟨x, _, hhalf⟩ := hcomp u (isPartialCauchySeq_iff_isCauchySeq_symmMetric.mpr hu)
    refine ⟨x, ?_⟩
    rw [convergesTo_iff]
    have htwo : Tendsto (fun n ↦ (2 : ℝ) •
        (p (u n) x - (1 / 2 : ℝ) • p (u n) (u n) - (1 / 2 : ℝ) • p x x)) atTop (𝓝 0) := by
      simpa using hhalf.const_smul (2 : ℝ)
    refine htwo.congr fun n ↦ ?_
    rw [half_symmMetric_eq, smul_smul]
    norm_num
  · intro hcomp u hu
    obtain ⟨x, hx⟩ := hcomp u (isPartialCauchySeq_iff_isCauchySeq_symmMetric.mp hu)
    refine ⟨x, (hp.convergesTo_symmMetric_iff.mp hx).2, ?_⟩
    have hhalf : Tendsto (fun n ↦ (1 / 2 : ℝ) • symmMetric p (u n) x) atTop (𝓝 0) := by
      simpa using hx.const_smul (1 / 2 : ℝ)
    exact hhalf.congr fun n ↦ (half_symmMetric_eq p (u n) x).symm

/-- First difference-limit continuity lemma: if $p^s(u_n, x) \to 0$ and $p^s(v_n, y) \to 0$, then
$\lim_{n \to \infty} (p(u_n, v_n) - p(u_n, u_n)) = p(x, y) - p(x, x)$. -/
theorem IsCStarPartialMetric.tendsto_sub_self_left_of_convergesTo_symmMetric
    {p : X → X → A} (hp : IsCStarPartialMetric p) {u v : ℕ → X} {x y : X}
    (hu : ConvergesTo (symmMetric p) u x) (hv : ConvergesTo (symmMetric p) v y) :
    Tendsto (fun n ↦ p (u n) (v n) - p (u n) (u n)) atTop (𝓝 (p x y - p x x)) := by
  obtain ⟨hu_left, hu_right⟩ := hp.convergesTo_symmMetric_iff.mp hu
  obtain ⟨hv_left, hv_right⟩ := hp.convergesTo_symmMetric_iff.mp hv
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hdom : Tendsto (fun n ↦
      (‖p (u n) x - p x x‖ + ‖p (v n) y - p (v n) (v n)‖) +
        (‖p (u n) x - p (u n) (u n)‖ + ‖p (v n) y - p y y‖)) atTop (𝓝 0) := by
    have h1 := (tendsto_zero_iff_norm_tendsto_zero.mp hu_right).add
      (tendsto_zero_iff_norm_tendsto_zero.mp hv_left)
    have h2 := (tendsto_zero_iff_norm_tendsto_zero.mp hu_left).add
      (tendsto_zero_iff_norm_tendsto_zero.mp hv_right)
    simpa using h1.add h2
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdom
  set a := (p (u n) x - p (u n) (u n)) + (p (v n) y - p y y)
  set b := (p (u n) x - p x x) + (p (v n) y - p (v n) (v n))
  have hupper : (p (u n) (v n) - p (u n) (u n)) - (p x y - p x x) ≤ a := by
    have h1 : p (u n) (v n) ≤ p (u n) x + p x (v n) - p x x := hp.triangle (u n) (v n) x
    have h2 : p x (v n) ≤ p x y + p y (v n) - p y y := hp.triangle x (v n) y
    rw [hp.symm y (v n)] at h2
    have h3 : p (u n) (v n) ≤ p (u n) x + (p x y + p (v n) y - p y y) - p x x :=
      h1.trans (sub_le_sub_right (add_le_add_right h2 _) _)
    have h4 := sub_le_sub_right (sub_le_sub_right h3 (p (u n) (u n))) (p x y - p x x)
    calc
      (p (u n) (v n) - p (u n) (u n)) - (p x y - p x x)
        ≤ (p (u n) x + (p x y + p (v n) y - p y y) - p x x) - p (u n) (u n) - (p x y - p x x) :=
          h4
      _ = a := by simp only [a]; abel
  have hlower : -b ≤ (p (u n) (v n) - p (u n) (u n)) - (p x y - p x x) := by
    have h1 : p x y ≤ p x (u n) + p (u n) y - p (u n) (u n) := hp.triangle x y (u n)
    have h2 : p (u n) y ≤ p (u n) (v n) + p (v n) y - p (v n) (v n) :=
      hp.triangle (u n) y (v n)
    rw [hp.symm x (u n)] at h1
    have h3 : p x y ≤ p (u n) x + (p (u n) (v n) + p (v n) y - p (v n) (v n)) - p (u n) (u n) :=
      h1.trans (sub_le_sub_right (add_le_add_right h2 _) _)
    rw [neg_le_iff_add_nonneg]
    have h4 := sub_nonneg.mpr h3
    calc
      0 ≤ p (u n) x + (p (u n) (v n) + p (v n) y - p (v n) (v n)) - p (u n) (u n) - p x y := h4
      _ = ((p (u n) (v n) - p (u n) (u n)) - (p x y - p x x)) + b := by simp only [b]; abel
  have hsa : IsSelfAdjoint ((p (u n) (v n) - p (u n) (u n)) - (p x y - p x x)) :=
    ((hp.isSelfAdjoint (u n) (v n)).sub (hp.isSelfAdjoint (u n) (u n))).sub
      ((hp.isSelfAdjoint x y).sub (hp.isSelfAdjoint x x))
  calc
    ‖(p (u n) (v n) - p (u n) (u n)) - (p x y - p x x)‖
      ≤ max ‖-b‖ ‖a‖ := IsSelfAdjoint.norm_le_max_of_le_of_le hlower hupper hsa
    _ = max ‖b‖ ‖a‖ := by rw [norm_neg]
    _ ≤ ‖b‖ + ‖a‖ := max_le_add_of_nonneg (norm_nonneg b) (norm_nonneg a)
    _ ≤ (‖p (u n) x - p x x‖ + ‖p (v n) y - p (v n) (v n)‖) +
          (‖p (u n) x - p (u n) (u n)‖ + ‖p (v n) y - p y y‖) :=
        add_le_add (norm_add_le _ _) (norm_add_le _ _)

/-- Second difference-limit continuity lemma: if $p^s(u_n, x) \to 0$ and $p^s(v_n, y) \to 0$, then
$\lim_{n \to \infty} (p(u_n, v_n) - p(v_n, v_n)) = p(x, y) - p(y, y)$. -/
theorem IsCStarPartialMetric.tendsto_sub_self_right_of_convergesTo_symmMetric
    {p : X → X → A} (hp : IsCStarPartialMetric p) {u v : ℕ → X} {x y : X}
    (hu : ConvergesTo (symmMetric p) u x) (hv : ConvergesTo (symmMetric p) v y) :
    Tendsto (fun n ↦ p (u n) (v n) - p (v n) (v n)) atTop (𝓝 (p x y - p y y)) := by
  have h := hp.tendsto_sub_self_left_of_convergesTo_symmMetric hv hu
  simpa only [hp.symm (v _) (u _), hp.symm y x] using h

end CStarPartialMetricProps

/-! ### 4. Standard Metric Bridge and Positive-Rank Partial Metric -/

section Witnesses

/-- For $a \in A$, the rank-one map $p(s, t) = \max(1 + s, 1 + t)\, a a^\ast$ on $[0, 1]$. -/
noncomputable def maxOneAddMulStar {A : Type*} [CStarAlgebra A] (a : A)
    (s t : Set.Icc (0 : ℝ) 1) : A :=
  max (1 + (s : ℝ)) (1 + (t : ℝ)) • (a * star a)

lemma maxOneAddMulStar_def {A : Type*} [CStarAlgebra A] (a : A) :
    maxOneAddMulStar a = fun s t : Set.Icc (0 : ℝ) 1 ↦
      max (1 + (s : ℝ)) (1 + (t : ℝ)) • (a * star a) := by
  rfl

@[simp, grind =]
lemma maxOneAddMulStar_apply {A : Type*} [CStarAlgebra A] (a : A)
    (s t : Set.Icc (0 : ℝ) 1) :
    maxOneAddMulStar a s t = max (1 + (s : ℝ)) (1 + (t : ℝ)) • (a * star a) := by
  rfl

variable {X A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Embedding any classical metric space $(X, \mathrm{dist})$ into a nontrivial unital C⋆-algebra
$A$ via $d(x, y) = \mathrm{dist}(x, y) \cdot 1_A$ yields a C⋆-algebra valued metric. -/
theorem isCStarMetric_algebraMap_dist [MetricSpace X] [Nontrivial A] :
    IsCStarMetric (fun x y : X ↦ algebraMap ℝ A (dist x y)) := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · dsimp only
    rw [Algebra.algebraMap_eq_smul_one]
    exact smul_nonneg dist_nonneg zero_le_one
  · dsimp only
    rw [Algebra.algebraMap_eq_smul_one, smul_eq_zero]
    simp [dist_eq_zero]
  · dsimp only
    rw [dist_comm]
  · dsimp only
    simp only [Algebra.algebraMap_eq_smul_one, ← add_smul]
    exact smul_le_smul_of_nonneg_right (dist_triangle x z y) zero_le_one

/-- For every nonzero element $a \in A$, $p(s, t) = \max(1 + s, 1 + t)\, a a^\ast$ is a C⋆-algebra
valued partial metric on $[0, 1]$ with nonzero self-distances. -/
theorem isCStarPartialMetric_maxOneAddMulStar {a : A} (ha : a ≠ 0) :
    IsCStarPartialMetric (maxOneAddMulStar a) := by
  have hpos : 0 ≤ a * star a := mul_star_self_nonneg a
  have hne : a * star a ≠ 0 := by
    intro h0
    have hn : ‖a‖ * ‖a‖ = 0 := by
      rw [← CStarRing.norm_self_mul_star, h0, norm_zero]
    exact ha (norm_eq_zero.mp (mul_self_eq_zero.mp hn))
  refine ⟨fun s t ↦ ?_, fun s t ↦ ?_, fun s t ↦ ?_, fun s t ↦ ?_, fun s t u ↦ ?_⟩
  · rw [maxOneAddMulStar_apply]
    have hs : 0 ≤ max (1 + (s : ℝ)) (1 + (t : ℝ)) :=
      le_trans (by linarith [s.property.1]) (le_max_left _ _)
    exact smul_nonneg hs hpos
  · simp only [maxOneAddMulStar_apply, max_self]
    constructor
    · rintro ⟨hst, _⟩
      have hsub : ((1 + (s : ℝ)) - (1 + (t : ℝ))) • (a * star a) = 0 := by
        rw [sub_smul, hst, sub_self]
      rcases smul_eq_zero.mp hsub with hscalar | hzero
      · ext
        linarith
      · exact False.elim (hne hzero)
    · rintro rfl
      simp
  · simp only [maxOneAddMulStar_apply, max_comm]
  · simp only [maxOneAddMulStar_apply, max_self]
    exact smul_le_smul_of_nonneg_right (le_max_left _ _) hpos
  · simp only [maxOneAddMulStar_apply, max_self, ← add_smul, ← sub_smul]
    refine smul_le_smul_of_nonneg_right ?_ hpos
    have hle : max (1 + (s : ℝ)) (1 + (t : ℝ)) ≤
        max (1 + (s : ℝ)) (1 + (u : ℝ)) + max (1 + (u : ℝ)) (1 + (t : ℝ)) - (1 + (u : ℝ)) := by
      rcases le_total (1 + (s : ℝ)) (1 + (t : ℝ)) with hst | hts
      · rw [max_eq_right hst]
        linarith [le_max_right (1 + (s : ℝ)) (1 + (u : ℝ)),
          le_max_right (1 + (u : ℝ)) (1 + (t : ℝ))]
      · rw [max_eq_left hts]
        linarith [le_max_left (1 + (s : ℝ)) (1 + (u : ℝ)),
          le_max_left (1 + (u : ℝ)) (1 + (t : ℝ))]
    exact hle

end Witnesses

end CStarValuedMetric
