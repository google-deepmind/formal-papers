/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.BMetricSpace.Lipschitz
public import PaperLib.Topology.FixedPoint.AdmissibleContraction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Dynamics.FixedPoints.Topology

/-!
# Polynomial, Path-Averaged, and Path-Averaged Polynomial Contractions

Polynomial contraction energies, polynomial contractions, path-averaged contractions,
path-averaged polynomial contractions, hierarchy and Banach specialization bridges, shifted-tail
summability and geometric iterate decay, unique fixed-point and global Picard convergence
theorems on nonempty complete metric spaces, comparison and two-way separation against Dass–Gupta
rational contractions (`PaperLib.Topology.FixedPoint.AdmissibleContraction`), and discrete/real
separating and sharpness witnesses. All results are proved unconditionally under standard Lean
axioms.

## Main declarations

- `PaperLib.polyContractionEnergy`, `PaperLib.IsWeakPAPolynomialContractionWith`,
  `PaperLib.IsPolynomialContractionWith`, `PaperLib.IsPolynomialContraction`:
  pointwise degree-$r$ polynomial distance energy $\sum_{i=0}^r a_i(x, y) d(x, y)^i$, raw
  weak path-averaged polynomial contractions without a uniform positive lower bound, and
  non-degenerate polynomial contractions on pseudometric spaces.
- `PaperLib.IsPathAveragedContractionWith`, `PaperLib.IsPathAveragedContraction`: path-averaged
  contractions with factor $\alpha \in [0, 1)$ controlling Cesàro path sums
  $\sum_{k=0}^{n-1} d(T^{[k+1]} x, T^{[k+1]} y)$ for $n \ge N$.
- `PaperLib.IsPAPolynomialContractionWith`, `PaperLib.IsPAPolynomialContraction`: non-degenerate
  path-averaged polynomial contractions unifying polynomial contractions ($N = 1$), path-averaged
  contractions ($r = 1$), and Banach contractions (`ContractingWith`).
- `PaperLib.IsPAPolynomialContractionWith.sum_range_energy_le`,
  `PaperLib.IsPAPolynomialContractionWith.summable_energy`,
  `PaperLib.IsPAPolynomialContractionWith.tsum_shift_le`,
  `PaperLib.IsPAPolynomialContractionWith.energy_iterate_le`,
  `PaperLib.IsPAPolynomialContractionWith.dist_iterate_le_of_lowerBound`,
  `PaperLib.IsPAPolynomialContractionWith.cauchySeq_iterate`: shifted-tail summability, exponential
  tail decay, and Cauchy property of all Picard orbits.
- `PaperLib.IsPAPolynomialContractionWith.existsUnique_fixedPt`,
  `PaperLib.IsPAPolynomialContractionWith.paPolynomialFixedPoint`,
  `PaperLib.IsPAPolynomialContractionWith.tendsto_iterate_paPolynomialFixedPoint`: existence,
  uniqueness, and global Picard convergence for continuous path-averaged polynomial contractions,
  together with corollaries (`PaperLib.IsPolynomialContractionWith.polynomialFixedPoint`,
  `PaperLib.IsPathAveragedContractionWith.pathAveragedWithFixedPoint`,
  `PaperLib.IsPathAveragedContraction.pathAveragedFixedPoint`, and existential versions) for
  polynomial and path-averaged contractions.
- `PaperLib.IsPAPolynomialContractionWith.paPolynomialFixedPoint_eq_dassGupta_fixedPoint`,
  `PaperLib.ContractingWith.paPolynomialFixedPoint_eq_dassGupta_fixedPoint`,
  `PaperLib.not_isDassGuptaContraction_paPolyThreePointMap`,
  `PaperLib.exists_isPAPolynomialContraction_not_isDassGuptaContraction`,
  `PaperLib.exists_isDassGuptaContraction_not_continuous`: agreement bridge on common contractions
  (in particular Banach contractions) and two-way separation between continuous path-averaged
  polynomial contractions and Dass–Gupta rational contractions (`IsDassGuptaContraction`).
- `PaperLib.paPolyThreePointMap`, `PaperLib.exists_isPAPolynomialContraction_not_contractingWith`,
  `PaperLib.exists_continuous_isWeakPAPolynomialContractionWith_no_fixedPt`: three-point discrete
  separating witness and fixed-point-free sharpness counterexample on $\mathbb{R}$ with strictly
  positive coefficient $a_1(x, y) = \exp(-(x + y))$.

## References

- C. B. Ampadu and N. Fabiano, *Path Averaged Polynomial Contractions: A New Generalization of
  Polynomial Contractions, Path-Averaged Contractions, and Banach Contractions*, Earthline J. Math.
  Sci. **16** (2026), 531–536, `doi:10.34198/ejms.16326.36.531536`.
- B. K. Dass and S. Gupta, *An extension of Banach contraction principle through rational
  expression*, Indian J. Pure Appl. Math. **6** (1975), 1455–1458.
- N. Fabiano, *Fixed Point Theorem for Path-Averaged Contractions in Complete b-Metric Spaces*,
  2025, `doi:10.48550/arxiv.2510.03820`.
- M. Jleli, C. M. Păcurar, and B. Samet, *Fixed point results for contractions of polynomial type*,
  Demonstr. Math. **58** (2025), `doi:10.1515/dema-2025-0098`.
-/

public section

open Filter Function Set
open scoped Topology NNReal

namespace PaperLib

/-! ### Polynomial Contraction Energy -/

section PolynomialEnergy

variable {X : Type*} [PseudoMetricSpace X]

/-- Degree-$r$ polynomial distance energy $\sum_{i=0}^{r} a_i(x, y) \, d(x, y)^i$ between
points $x, y \in X$ with respect to coefficient family $a : \mathbb{N} \to X \to X \to \mathbb{R}$.
-/
@[expose] def polyContractionEnergy (r : ℕ) (a : ℕ → X → X → ℝ) (x y : X) : ℝ :=
  ∑ i ∈ Finset.range (r + 1), a i x y * dist x y ^ i

/-- Evaluation formula for `PaperLib.polyContractionEnergy`. -/
@[simp, grind =]
lemma polyContractionEnergy_apply (r : ℕ) (a : ℕ → X → X → ℝ) (x y : X) :
    polyContractionEnergy r a x y = ∑ i ∈ Finset.range (r + 1), a i x y * dist x y ^ i :=
  rfl

/-- Nonnegativity of `PaperLib.polyContractionEnergy` when all coefficients up to degree $r$ are
nonnegative. -/
theorem polyContractionEnergy_nonneg {r : ℕ} {a : ℕ → X → X → ℝ} {x y : X}
    (ha : ∀ i ≤ r, 0 ≤ a i x y) : 0 ≤ polyContractionEnergy r a x y := by
  rw [polyContractionEnergy_apply]
  exact Finset.sum_nonneg fun i hi ↦
    mul_nonneg (ha i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (pow_nonneg dist_nonneg i)

/-- Single-term lower bound $a_j(x, y) \, d(x, y)^j \le \mathrm{polyContractionEnergy}\, r\, a\, x\,
y$ for any $j \le r$ when all coefficients up to degree $r$ are nonnegative. -/
theorem mul_pow_le_polyContractionEnergy {r : ℕ} {a : ℕ → X → X → ℝ} {x y : X}
    (ha : ∀ i ≤ r, 0 ≤ a i x y) {j : ℕ} (hj : j ≤ r) :
    a j x y * dist x y ^ j ≤ polyContractionEnergy r a x y := by
  rw [polyContractionEnergy_apply]
  exact Finset.single_le_sum
    (fun i hi ↦ mul_nonneg (ha i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      (pow_nonneg dist_nonneg i))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

/-- Congruence of `PaperLib.polyContractionEnergy` under agreement of coefficients up to degree
$r$. -/
theorem polyContractionEnergy_congr {r : ℕ} {a₁ a₂ : ℕ → X → X → ℝ} {x y : X}
    (ha : ∀ i ≤ r, a₁ i x y = a₂ i x y) :
    polyContractionEnergy r a₁ x y = polyContractionEnergy r a₂ x y := by
  simp only [polyContractionEnergy_apply]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [ha i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

/-- Linear specialization of `PaperLib.polyContractionEnergy`: degree $1$ with unit weight on
$i = 1$ recovers $d(x, y)$. -/
lemma polyContractionEnergy_linear (x y : X) :
    polyContractionEnergy 1 (fun i _ _ ↦ if i = 1 then (1 : ℝ) else 0) x y = dist x y := by
  simp

/-- Quadratic specialization of `PaperLib.polyContractionEnergy`: degree $2$ with weights
$(0, 1, 1)$ recovers $d(x, y) + d(x, y)^2$. -/
lemma polyContractionEnergy_quadratic (x y : X) :
    polyContractionEnergy 2 (fun i _ _ ↦ if i = 0 then (0 : ℝ) else 1) x y =
      dist x y + dist x y ^ 2 := by
  rw [polyContractionEnergy_apply, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp

end PolynomialEnergy

/-! ### Contraction Predicates and Accessors -/

section ContractionDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- Raw (possibly degenerate) path-averaged polynomial contraction condition with factor
$\alpha \in [0, 1)$, horizon $N \in \mathbb{N}$, degree $r \ge 1$, and nonnegative coefficients
$a_i(x, y) \ge 0$ ($i \le r$), without requiring a uniform positive lower bound on any
positive-degree coefficient. -/
@[expose] def IsWeakPAPolynomialContractionWith (α : ℝ) (N r : ℕ) (a : ℕ → X → X → ℝ)
    (T : X → X) : Prop :=
  0 ≤ α ∧ α < 1 ∧ 1 ≤ r ∧ (∀ i ≤ r, ∀ x y, 0 ≤ a i x y) ∧
    ∀ x y : X, ∀ n : ℕ, N ≤ n →
      ∑ k ∈ Finset.range n, polyContractionEnergy r a (T^[k + 1] x) (T^[k + 1] y) ≤
        α * ∑ k ∈ Finset.range n, polyContractionEnergy r a (T^[k] x) (T^[k] y)

/-- Unfolding characterization of `PaperLib.IsWeakPAPolynomialContractionWith`. -/
@[grind =]
lemma isWeakPAPolynomialContractionWith_iff {α : ℝ} {N r : ℕ} {a : ℕ → X → X → ℝ}
    {T : X → X} :
    IsWeakPAPolynomialContractionWith α N r a T ↔
      0 ≤ α ∧ α < 1 ∧ 1 ≤ r ∧ (∀ i ≤ r, ∀ x y, 0 ≤ a i x y) ∧
        ∀ x y : X, ∀ n : ℕ, N ≤ n →
          ∑ k ∈ Finset.range n, polyContractionEnergy r a (T^[k + 1] x) (T^[k + 1] y) ≤
            α * ∑ k ∈ Finset.range n, polyContractionEnergy r a (T^[k] x) (T^[k] y) :=
  Iff.rfl

namespace IsWeakPAPolynomialContractionWith

/-- Nonnegativity of the averaging factor $\alpha$ in
`PaperLib.IsWeakPAPolynomialContractionWith`. -/
lemma alpha_nonneg {α : ℝ} {N r : ℕ} {a : ℕ → X → X → ℝ} {T : X → X}
    (h : IsWeakPAPolynomialContractionWith α N r a T) : 0 ≤ α :=
  h.1

/-- Strict sub-unit bound $\alpha < 1$ in `PaperLib.IsWeakPAPolynomialContractionWith`. -/
lemma alpha_lt_one {α : ℝ} {N r : ℕ} {a : ℕ → X → X → ℝ} {T : X → X}
    (h : IsWeakPAPolynomialContractionWith α N r a T) : α < 1 :=
  h.2.1

/-- Positive degree bound $1 \le r$ in `PaperLib.IsWeakPAPolynomialContractionWith`. -/
lemma one_le_degree {α : ℝ} {N r : ℕ} {a : ℕ → X → X → ℝ} {T : X → X}
    (h : IsWeakPAPolynomialContractionWith α N r a T) : 1 ≤ r :=
  h.2.2.1

/-- Nonnegativity of coefficients $a_i(x, y) \ge 0$ for $i \le r$. -/
lemma coeff_nonneg {α : ℝ} {N r : ℕ} {a : ℕ → X → X → ℝ} {T : X → X}
    (h : IsWeakPAPolynomialContractionWith α N r a T) (i : ℕ) (hi : i ≤ r) (x y : X) :
    0 ≤ a i x y :=
  h.2.2.2.1 i hi x y

/-- Path-averaged polynomial energy contraction inequality for $n \ge N$. -/
lemma sum_energy_le {α : ℝ} {N r : ℕ} {a : ℕ → X → X → ℝ} {T : X → X}
    (h : IsWeakPAPolynomialContractionWith α N r a T) (x y : X) {n : ℕ} (hn : N ≤ n) :
    ∑ k ∈ Finset.range n, polyContractionEnergy r a (T^[k + 1] x) (T^[k + 1] y) ≤
      α * ∑ k ∈ Finset.range n, polyContractionEnergy r a (T^[k] x) (T^[k] y) :=
  h.2.2.2.2 x y n hn

end IsWeakPAPolynomialContractionWith

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *polynomial contraction* with
contraction factor $\lambda \in [0, 1)$, degree $r \ge 1$, nonnegative coefficients
$a_i(x, y) \ge 0$ ($i \le r$), and a uniform positive lower bound $a_j(x, y) \ge A > 0$ for some
$1 \le j \le r$ if $\mathrm{polyContractionEnergy}\, r\, a\, (Tx)\, (Ty) \le \lambda \,
\mathrm{polyContractionEnergy}\, r\, a\, x\, y$ for all $x, y \in X$. -/
@[expose] def IsPolynomialContractionWith (lam : ℝ) (r : ℕ) (a : ℕ → X → X → ℝ) (T : X → X) :
    Prop :=
  0 ≤ lam ∧ lam < 1 ∧ 1 ≤ r ∧ (∀ i ≤ r, ∀ x y, 0 ≤ a i x y) ∧
    (∃ j, 1 ≤ j ∧ j ≤ r ∧ ∃ A > 0, ∀ x y, A ≤ a j x y) ∧
    ∀ x y, polyContractionEnergy r a (T x) (T y) ≤ lam * polyContractionEnergy r a x y

/-- Unfolding characterization of `PaperLib.IsPolynomialContractionWith`. -/
@[grind =]
lemma isPolynomialContractionWith_iff {lam : ℝ} {r : ℕ} {a : ℕ → X → X → ℝ} {T : X → X} :
    IsPolynomialContractionWith lam r a T ↔
      0 ≤ lam ∧ lam < 1 ∧ 1 ≤ r ∧ (∀ i ≤ r, ∀ x y, 0 ≤ a i x y) ∧
        (∃ j, 1 ≤ j ∧ j ≤ r ∧ ∃ A > 0, ∀ x y, A ≤ a j x y) ∧
        ∀ x y, polyContractionEnergy r a (T x) (T y) ≤ lam * polyContractionEnergy r a x y :=
  Iff.rfl

/-- A self-mapping $T : X \to X$ is a *polynomial contraction* if it satisfies
`PaperLib.IsPolynomialContractionWith lam r a T` for some $\lambda, r, a$. -/
@[expose] def IsPolynomialContraction (T : X → X) : Prop :=
  ∃ lam r a, IsPolynomialContractionWith lam r a T

/-- Unfolding characterization of `PaperLib.IsPolynomialContraction`. -/
@[grind =]
lemma isPolynomialContraction_iff {T : X → X} :
    IsPolynomialContraction T ↔ ∃ lam r a, IsPolynomialContractionWith lam r a T :=
  Iff.rfl

namespace IsPolynomialContractionWith

/-- Nonnegativity of the contraction factor $\lambda$ in
`PaperLib.IsPolynomialContractionWith`. -/
lemma nonneg_lam {lam : ℝ} {r : ℕ} {a : ℕ → X → X → ℝ} {T : X → X}
    (h : IsPolynomialContractionWith lam r a T) : 0 ≤ lam :=
  h.1

/-- Strict sub-unit bound $\lambda < 1$ in `PaperLib.IsPolynomialContractionWith`. -/
lemma lam_lt_one {lam : ℝ} {r : ℕ} {a : ℕ → X → X → ℝ} {T : X → X}
    (h : IsPolynomialContractionWith lam r a T) : lam < 1 :=
  h.2.1

/-- Positive degree bound $1 \le r$ in `PaperLib.IsPolynomialContractionWith`. -/
lemma one_le_degree {lam : ℝ} {r : ℕ} {a : ℕ → X → X → ℝ} {T : X → X}
    (h : IsPolynomialContractionWith lam r a T) : 1 ≤ r :=
  h.2.2.1

/-- Nonnegativity of coefficients $a_i(x, y) \ge 0$ for $i \le r$. -/
lemma coeff_nonneg {lam : ℝ} {r : ℕ} {a : ℕ → X → X → ℝ} {T : X → X}
    (h : IsPolynomialContractionWith lam r a T) (i : ℕ) (hi : i ≤ r) (x y : X) :
    0 ≤ a i x y :=
  h.2.2.2.1 i hi x y

/-- Uniform positive lower bound on at least one positive-degree coefficient in
`PaperLib.IsPolynomialContractionWith`. -/
lemma exists_lowerBound {lam : ℝ} {r : ℕ} {a : ℕ → X → X → ℝ} {T : X → X}
    (h : IsPolynomialContractionWith lam r a T) :
    ∃ j, 1 ≤ j ∧ j ≤ r ∧ ∃ A > 0, ∀ x y, A ≤ a j x y :=
  h.2.2.2.2.1

/-- Pointwise polynomial energy contraction inequality for
`PaperLib.IsPolynomialContractionWith`. -/
lemma energy_le {lam : ℝ} {r : ℕ} {a : ℕ → X → X → ℝ} {T : X → X}
    (h : IsPolynomialContractionWith lam r a T) (x y : X) :
    polyContractionEnergy r a (T x) (T y) ≤ lam * polyContractionEnergy r a x y :=
  h.2.2.2.2.2 x y

/-- Every `PaperLib.IsPolynomialContractionWith` witnesses `PaperLib.IsPolynomialContraction`. -/
theorem isPolynomialContraction {lam : ℝ} {r : ℕ} {a : ℕ → X → X → ℝ} {T : X → X}
    (h : IsPolynomialContractionWith lam r a T) : IsPolynomialContraction T :=
  ⟨lam, r, a, h⟩

end IsPolynomialContractionWith

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *path-averaged contraction* with
factor $\alpha \in [0, 1)$ and horizon $N \in \mathbb{N}$ if for all $x, y \in X$ and $n \ge N$,
$\sum_{k=0}^{n-1} d(T^{[k+1]} x, T^{[k+1]} y) \le \alpha \sum_{k=0}^{n-1} d(T^{[k]} x, T^{[k]}
y)$. -/
@[expose] def IsPathAveragedContractionWith (α : ℝ) (N : ℕ) (T : X → X) : Prop :=
  0 ≤ α ∧ α < 1 ∧ ∀ x y : X, ∀ n : ℕ, N ≤ n →
    ∑ k ∈ Finset.range n, dist (T^[k + 1] x) (T^[k + 1] y) ≤
      α * ∑ k ∈ Finset.range n, dist (T^[k] x) (T^[k] y)

/-- Unfolding characterization of `PaperLib.IsPathAveragedContractionWith`. -/
@[grind =]
lemma isPathAveragedContractionWith_iff {α : ℝ} {N : ℕ} {T : X → X} :
    IsPathAveragedContractionWith α N T ↔
      0 ≤ α ∧ α < 1 ∧ ∀ x y : X, ∀ n : ℕ, N ≤ n →
        ∑ k ∈ Finset.range n, dist (T^[k + 1] x) (T^[k + 1] y) ≤
          α * ∑ k ∈ Finset.range n, dist (T^[k] x) (T^[k] y) :=
  Iff.rfl

/-- A self-mapping $T : X \to X$ is a *path-averaged contraction* if it satisfies
`PaperLib.IsPathAveragedContractionWith α N T` for some $\alpha \in [0, 1)$ and $N \in \mathbb{N}$.
-/
@[expose] def IsPathAveragedContraction (T : X → X) : Prop :=
  ∃ α N, IsPathAveragedContractionWith α N T

/-- Unfolding characterization of `PaperLib.IsPathAveragedContraction`. -/
@[grind =]
lemma isPathAveragedContraction_iff {T : X → X} :
    IsPathAveragedContraction T ↔ ∃ α N, IsPathAveragedContractionWith α N T :=
  Iff.rfl

namespace IsPathAveragedContractionWith

/-- Nonnegativity of the averaging factor $\alpha$ in
`PaperLib.IsPathAveragedContractionWith`. -/
lemma alpha_nonneg {α : ℝ} {N : ℕ} {T : X → X} (h : IsPathAveragedContractionWith α N T) :
    0 ≤ α :=
  h.1

/-- Strict sub-unit bound $\alpha < 1$ in `PaperLib.IsPathAveragedContractionWith`. -/
lemma alpha_lt_one {α : ℝ} {N : ℕ} {T : X → X} (h : IsPathAveragedContractionWith α N T) :
    α < 1 :=
  h.2.1

/-- Path-averaged distance contraction inequality for $n \ge N$. -/
lemma sum_dist_le {α : ℝ} {N : ℕ} {T : X → X} (h : IsPathAveragedContractionWith α N T)
    (x y : X) {n : ℕ} (hn : N ≤ n) :
    ∑ k ∈ Finset.range n, dist (T^[k + 1] x) (T^[k + 1] y) ≤
      α * ∑ k ∈ Finset.range n, dist (T^[k] x) (T^[k] y) :=
  h.2.2 x y n hn

/-- Every `PaperLib.IsPathAveragedContractionWith` witnesses `PaperLib.IsPathAveragedContraction`.
-/
theorem isPathAveragedContraction {α : ℝ} {N : ℕ} {T : X → X}
    (h : IsPathAveragedContractionWith α N T) : IsPathAveragedContraction T :=
  ⟨α, N, h⟩

end IsPathAveragedContractionWith

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *path-averaged polynomial
contraction* with factor $\alpha \in [0, 1)$, horizon $N \in \mathbb{N}$, degree $r \ge 1$,
nonnegative coefficients $a_i(x, y) \ge 0$ ($i \le r$), and a uniform positive lower bound
$a_j(x, y) \ge A > 0$ for some $1 \le j \le r$ if for all $x, y \in X$ and $n \ge N$,
$\sum_{k=0}^{n-1} \mathrm{polyContractionEnergy}\, r\, a\, (T^{[k+1]} x)\, (T^{[k+1]} y) \le
\alpha \sum_{k=0}^{n-1} \mathrm{polyContractionEnergy}\, r\, a\, (T^{[k]} x)\, (T^{[k]} y)$. -/
@[expose] def IsPAPolynomialContractionWith (α : ℝ) (N r : ℕ) (a : ℕ → X → X → ℝ) (T : X → X) :
    Prop :=
  0 ≤ α ∧ α < 1 ∧ 1 ≤ r ∧ (∀ i ≤ r, ∀ x y, 0 ≤ a i x y) ∧
    (∃ j, 1 ≤ j ∧ j ≤ r ∧ ∃ A > 0, ∀ x y, A ≤ a j x y) ∧
    ∀ x y : X, ∀ n : ℕ, N ≤ n →
      ∑ k ∈ Finset.range n, polyContractionEnergy r a (T^[k + 1] x) (T^[k + 1] y) ≤
        α * ∑ k ∈ Finset.range n, polyContractionEnergy r a (T^[k] x) (T^[k] y)

/-- Unfolding characterization of `PaperLib.IsPAPolynomialContractionWith`. -/
@[grind =]
lemma isPAPolynomialContractionWith_iff {α : ℝ} {N r : ℕ} {a : ℕ → X → X → ℝ} {T : X → X} :
    IsPAPolynomialContractionWith α N r a T ↔
      0 ≤ α ∧ α < 1 ∧ 1 ≤ r ∧ (∀ i ≤ r, ∀ x y, 0 ≤ a i x y) ∧
        (∃ j, 1 ≤ j ∧ j ≤ r ∧ ∃ A > 0, ∀ x y, A ≤ a j x y) ∧
        ∀ x y : X, ∀ n : ℕ, N ≤ n →
          ∑ k ∈ Finset.range n, polyContractionEnergy r a (T^[k + 1] x) (T^[k + 1] y) ≤
            α * ∑ k ∈ Finset.range n, polyContractionEnergy r a (T^[k] x) (T^[k] y) :=
  Iff.rfl

/-- A self-mapping $T : X \to X$ is a *path-averaged polynomial contraction* if it satisfies
`PaperLib.IsPAPolynomialContractionWith α N r a T` for some $\alpha, N, r, a$. -/
@[expose] def IsPAPolynomialContraction (T : X → X) : Prop :=
  ∃ α N r a, IsPAPolynomialContractionWith α N r a T

/-- Unfolding characterization of `PaperLib.IsPAPolynomialContraction`. -/
@[grind =]
lemma isPAPolynomialContraction_iff {T : X → X} :
    IsPAPolynomialContraction T ↔ ∃ α N r a, IsPAPolynomialContractionWith α N r a T :=
  Iff.rfl

namespace IsPAPolynomialContractionWith

/-- Nonnegativity of the averaging factor $\alpha$ in
`PaperLib.IsPAPolynomialContractionWith`. -/
lemma alpha_nonneg {α : ℝ} {N r : ℕ} {a : ℕ → X → X → ℝ} {T : X → X}
    (h : IsPAPolynomialContractionWith α N r a T) : 0 ≤ α :=
  h.1

/-- Strict sub-unit bound $\alpha < 1$ in `PaperLib.IsPAPolynomialContractionWith`. -/
lemma alpha_lt_one {α : ℝ} {N r : ℕ} {a : ℕ → X → X → ℝ} {T : X → X}
    (h : IsPAPolynomialContractionWith α N r a T) : α < 1 :=
  h.2.1

/-- Positive degree bound $1 \le r$ in `PaperLib.IsPAPolynomialContractionWith`. -/
lemma one_le_degree {α : ℝ} {N r : ℕ} {a : ℕ → X → X → ℝ} {T : X → X}
    (h : IsPAPolynomialContractionWith α N r a T) : 1 ≤ r :=
  h.2.2.1

/-- Nonnegativity of coefficients $a_i(x, y) \ge 0$ for $i \le r$. -/
lemma coeff_nonneg {α : ℝ} {N r : ℕ} {a : ℕ → X → X → ℝ} {T : X → X}
    (h : IsPAPolynomialContractionWith α N r a T) (i : ℕ) (hi : i ≤ r) (x y : X) :
    0 ≤ a i x y :=
  h.2.2.2.1 i hi x y

/-- Uniform positive lower bound on at least one positive-degree coefficient in
`PaperLib.IsPAPolynomialContractionWith`. -/
lemma exists_lowerBound {α : ℝ} {N r : ℕ} {a : ℕ → X → X → ℝ} {T : X → X}
    (h : IsPAPolynomialContractionWith α N r a T) :
    ∃ j, 1 ≤ j ∧ j ≤ r ∧ ∃ A > 0, ∀ x y, A ≤ a j x y :=
  h.2.2.2.2.1

/-- Path-averaged polynomial energy contraction inequality for $n \ge N$. -/
lemma sum_energy_le {α : ℝ} {N r : ℕ} {a : ℕ → X → X → ℝ} {T : X → X}
    (h : IsPAPolynomialContractionWith α N r a T) (x y : X) {n : ℕ} (hn : N ≤ n) :
    ∑ k ∈ Finset.range n, polyContractionEnergy r a (T^[k + 1] x) (T^[k + 1] y) ≤
      α * ∑ k ∈ Finset.range n, polyContractionEnergy r a (T^[k] x) (T^[k] y) :=
  h.2.2.2.2.2 x y n hn

/-- Every `PaperLib.IsPAPolynomialContractionWith` satisfies the raw predicate
`PaperLib.IsWeakPAPolynomialContractionWith`. -/
lemma isWeakPAPolynomialContractionWith {α : ℝ} {N r : ℕ} {a : ℕ → X → X → ℝ} {T : X → X}
    (h : IsPAPolynomialContractionWith α N r a T) :
    IsWeakPAPolynomialContractionWith α N r a T :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

/-- Every `PaperLib.IsPAPolynomialContractionWith` witnesses
`PaperLib.IsPAPolynomialContraction`. -/
theorem isPAPolynomialContraction {α : ℝ} {N r : ℕ} {a : ℕ → X → X → ℝ} {T : X → X}
    (h : IsPAPolynomialContractionWith α N r a T) : IsPAPolynomialContraction T :=
  ⟨α, N, r, a, h⟩

end IsPAPolynomialContractionWith

end ContractionDefs

/-! ### Hierarchy and Banach Specialization Bridges -/

section HierarchyBridges

/-- For $\alpha \in [0, 1)$ and $r \ge 1$, a horizon-$1$ path-averaged polynomial contraction is
equivalent to a polynomial contraction with the same factor $\alpha$, degree $r$, and coefficients
$a$. -/
theorem isPAPolynomialContractionWith_one_iff {X : Type*} [PseudoMetricSpace X] {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {r : ℕ} (hr : 1 ≤ r) {a : ℕ → X → X → ℝ} {T : X → X} :
    IsPAPolynomialContractionWith α 1 r a T ↔ IsPolynomialContractionWith α r a T := by
  rw [isPAPolynomialContractionWith_iff, isPolynomialContractionWith_iff]
  constructor
  · rintro ⟨_, _, _, ha, hlb, hsum⟩
    refine ⟨hα₀, hα₁, hr, ha, hlb, fun x y ↦ ?_⟩
    simpa using hsum x y 1 le_rfl
  · rintro ⟨_, _, _, ha, hlb, hle⟩
    refine ⟨hα₀, hα₁, hr, ha, hlb, fun x y n _ ↦ ?_⟩
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simpa only [iterate_succ_apply'] using hle (T^[k] x) (T^[k] y)

/-- For $\alpha \in [0, 1)$, a linear horizon-$1$ path-averaged polynomial contraction coincides
with a global $\alpha$-Lipschitz distance contraction $d(Tx, Ty) \le \alpha \, d(x, y)$. -/
theorem isPAPolynomialContractionWith_linear_one_iff {X : Type*} [PseudoMetricSpace X] {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {T : X → X} :
    IsPAPolynomialContractionWith α 1 1 (fun i _ _ ↦ if i = 1 then (1 : ℝ) else 0) T ↔
      ∀ x y, dist (T x) (T y) ≤ α * dist x y := by
  rw [isPAPolynomialContractionWith_one_iff hα₀ hα₁ le_rfl, isPolynomialContractionWith_iff]
  simp only [polyContractionEnergy_linear]
  refine ⟨fun h ↦ h.2.2.2.2.2, fun h ↦ ⟨hα₀, hα₁, le_rfl, fun i _ _ _ ↦ ?_, ?_, h⟩⟩
  · split_ifs <;> norm_num
  · exact ⟨1, le_rfl, le_rfl, 1, zero_lt_one, fun _ _ ↦ by simp⟩

/-- Linear specialization: a path-averaged polynomial contraction of degree $1$ with unit weight
on $i = 1$ coincides with a path-averaged contraction. -/
theorem isPAPolynomialContractionWith_linear_iff {X : Type*} [PseudoMetricSpace X] {α : ℝ}
    {N : ℕ} {T : X → X} :
    IsPAPolynomialContractionWith α N 1 (fun i _ _ ↦ if i = 1 then (1 : ℝ) else 0) T ↔
      IsPathAveragedContractionWith α N T := by
  simp_rw [isPAPolynomialContractionWith_iff, isPathAveragedContractionWith_iff,
    polyContractionEnergy_linear]
  refine ⟨fun ⟨h1, h2, _, _, _, h6⟩ ↦ ⟨h1, h2, h6⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, le_rfl, fun i _ _ _ ↦ ?_, ?_, h3⟩⟩
  · split_ifs <;> norm_num
  · exact ⟨1, le_rfl, le_rfl, 1, zero_lt_one, fun _ _ ↦ by simp⟩

/-- Every constant self-map is a path-averaged contraction with factor $\alpha = 0$ and horizon
$N = 1$. -/
theorem isPathAveragedContractionWith_const {X : Type*} [PseudoMetricSpace X] (c : X) :
    IsPathAveragedContractionWith 0 1 (fun _ : X ↦ c) := by
  refine ⟨le_rfl, zero_lt_one, fun x y n _ ↦ ?_⟩
  simp only [iterate_succ_apply', dist_self, Finset.sum_const_zero, zero_mul, le_refl]

/-- Every polynomial contraction with factor $\lambda \in [0, 1)$ is a horizon-$1$ path-averaged
polynomial contraction with the same factor $\lambda$. -/
theorem IsPolynomialContractionWith.isPAPolynomialContractionWith {X : Type*} [PseudoMetricSpace X]
    {lam : ℝ} {r : ℕ} {a : ℕ → X → X → ℝ} {T : X → X}
    (h : IsPolynomialContractionWith lam r a T) :
    IsPAPolynomialContractionWith lam 1 r a T :=
  (isPAPolynomialContractionWith_one_iff h.nonneg_lam h.lam_lt_one h.one_le_degree).mpr h

/-- Every polynomial contraction is a path-averaged polynomial contraction. -/
theorem IsPolynomialContraction.isPAPolynomialContraction {X : Type*} [PseudoMetricSpace X]
    {T : X → X} (h : IsPolynomialContraction T) : IsPAPolynomialContraction T := by
  obtain ⟨lam, r, a, hT⟩ := h
  exact hT.isPAPolynomialContractionWith.isPAPolynomialContraction

/-- Every `PaperLib.IsPathAveragedContractionWith α N T` is a degree-$1$ path-averaged polynomial
contraction with unit weight on $i = 1$. -/
theorem IsPathAveragedContractionWith.isPAPolynomialContractionWith {X : Type*}
    [PseudoMetricSpace X] {α : ℝ} {N : ℕ} {T : X → X}
    (h : IsPathAveragedContractionWith α N T) :
    IsPAPolynomialContractionWith α N 1 (fun i _ _ ↦ if i = 1 then (1 : ℝ) else 0) T :=
  isPAPolynomialContractionWith_linear_iff.mpr h

/-- Every path-averaged contraction is a path-averaged polynomial contraction. -/
theorem IsPathAveragedContraction.isPAPolynomialContraction {X : Type*} [PseudoMetricSpace X]
    {T : X → X} (h : IsPathAveragedContraction T) : IsPAPolynomialContraction T := by
  obtain ⟨α, N, hT⟩ := h
  exact hT.isPAPolynomialContractionWith.isPAPolynomialContraction

/-- Every Banach `ContractingWith K T` map is a degree-$1$ polynomial contraction with factor
$K$. -/
theorem ContractingWith.isPolynomialContractionWith {X : Type*} [MetricSpace X] {K : ℝ≥0}
    {T : X → X} (hT : ContractingWith K T) :
    IsPolynomialContractionWith K 1 (fun i _ _ ↦ if i = 1 then (1 : ℝ) else 0) T := by
  refine ⟨K.coe_nonneg, NNReal.coe_lt_one.mpr hT.1, le_rfl, fun i _ _ _ ↦ ?_, ?_, fun x y ↦ ?_⟩
  · dsimp only; split_ifs <;> norm_num
  · exact ⟨1, le_rfl, le_rfl, 1, zero_lt_one, fun _ _ ↦ by simp⟩
  · simpa only [polyContractionEnergy_linear] using hT.dist_le_mul x y

/-- Every Banach `ContractingWith` map is a polynomial contraction. -/
theorem ContractingWith.isPolynomialContraction {X : Type*} [MetricSpace X] {K : ℝ≥0}
    {T : X → X} (hT : ContractingWith K T) : IsPolynomialContraction T :=
  (ContractingWith.isPolynomialContractionWith hT).isPolynomialContraction

/-- Every Banach `ContractingWith K T` map is a horizon-$1$ path-averaged contraction with factor
$(K : \mathbb{R}) \in [0, 1)$. -/
theorem ContractingWith.isPathAveragedContractionWith {X : Type*} [MetricSpace X] {K : ℝ≥0}
    {T : X → X} (hT : ContractingWith K T) :
    IsPathAveragedContractionWith (K : ℝ) 1 T :=
  isPAPolynomialContractionWith_linear_iff.mp
    (ContractingWith.isPolynomialContractionWith hT).isPAPolynomialContractionWith

/-- Every Banach `ContractingWith` map is a path-averaged contraction. -/
theorem ContractingWith.isPathAveragedContraction {X : Type*} [MetricSpace X] {K : ℝ≥0}
    {T : X → X} (hT : ContractingWith K T) : IsPathAveragedContraction T :=
  (ContractingWith.isPathAveragedContractionWith hT).isPathAveragedContraction

/-- Every Banach `ContractingWith K T` map is a degree-$1$, horizon-$1$ path-averaged polynomial
contraction with factor $(K : \mathbb{R}) \in [0, 1)$. -/
theorem ContractingWith.isPAPolynomialContractionWith {X : Type*} [MetricSpace X] {K : ℝ≥0}
    {T : X → X} (hT : ContractingWith K T) :
    IsPAPolynomialContractionWith (K : ℝ) 1 1 (fun i _ _ ↦ if i = 1 then (1 : ℝ) else 0) T :=
  (ContractingWith.isPolynomialContractionWith hT).isPAPolynomialContractionWith

/-- Every Banach `ContractingWith` map is a path-averaged polynomial contraction. -/
theorem ContractingWith.isPAPolynomialContraction {X : Type*} [MetricSpace X] {K : ℝ≥0}
    {T : X → X} (hT : ContractingWith K T) : IsPAPolynomialContraction T :=
  (ContractingWith.isPAPolynomialContractionWith hT).isPAPolynomialContraction

end HierarchyBridges

/-! ### Shifted-Tail Decay and Orbit Summability -/

section TailDecay

namespace IsWeakPAPolynomialContractionWith

variable {X : Type*} [PseudoMetricSpace X] {α : ℝ} {N r : ℕ} {a : ℕ → X → X → ℝ} {T : X → X}

/-- Uniform partial-sum bound along Picard orbits for
`PaperLib.IsWeakPAPolynomialContractionWith`: for $M = \max(N, 1)$ and all $n \in \mathbb{N}$,
$\sum_{k=0}^{n-1} E(T^{[k]} x, T^{[k]} y) \le \sum_{k=0}^{M-1} E(T^{[k]} x, T^{[k]} y) +
\frac{E(x, y)}{1 - \alpha}$. -/
theorem sum_range_energy_le (h : IsWeakPAPolynomialContractionWith α N r a T) (x y : X)
    (n : ℕ) :
    ∑ k ∈ Finset.range n, polyContractionEnergy r a (T^[k] x) (T^[k] y) ≤
      (∑ k ∈ Finset.range (max N 1), polyContractionEnergy r a (T^[k] x) (T^[k] y)) +
        polyContractionEnergy r a x y / (1 - α) := by
  let f : ℕ → ℝ := fun k ↦ polyContractionEnergy r a (T^[k] x) (T^[k] y)
  have hf_nonneg : ∀ k, 0 ≤ f k :=
    fun k ↦ polyContractionEnergy_nonneg fun i hi ↦ h.coeff_nonneg i hi _ _
  let M : ℕ := max N 1
  let S0 : ℝ := ∑ k ∈ Finset.range M, f k
  let C : ℝ := S0 + f 0 / (1 - α)
  have h1α : 0 < 1 - α := sub_pos.mpr h.alpha_lt_one
  have hdiv_nonneg : 0 ≤ f 0 / (1 - α) := div_nonneg (hf_nonneg 0) h1α.le
  have hS0_nonneg : 0 ≤ S0 := Finset.sum_nonneg fun _ _ ↦ hf_nonneg _
  have hC_step : f 0 + α * C ≤ C := by
    have hdiv_eq : f 0 + α * (f 0 / (1 - α)) = f 0 / (1 - α) := by
      field_simp [h1α.ne']
      ring
    have hα_mul : α * S0 ≤ S0 := by
      simpa using mul_le_mul_of_nonneg_right h.alpha_lt_one.le hS0_nonneg
    calc f 0 + α * C
        = α * S0 + (f 0 + α * (f 0 / (1 - α))) := by dsimp only [C]; ring
      _ ≤ S0 + f 0 / (1 - α) := by rw [hdiv_eq]; gcongr
  have hadd : ∀ t : ℕ, ∑ k ∈ Finset.range (M + t), f k ≤ C := by
    intro t
    induction t with
    | zero =>
      calc ∑ k ∈ Finset.range (M + 0), f k
          = S0 := by simp [S0]
        _ ≤ S0 + f 0 / (1 - α) := le_add_of_nonneg_right hdiv_nonneg
    | succ t ih =>
      calc ∑ k ∈ Finset.range (M + (t + 1)), f k
          = f 0 + ∑ k ∈ Finset.range (M + t), f (k + 1) := by
              rw [← Nat.add_assoc, Finset.sum_range_succ', add_comm]
        _ ≤ f 0 + α * ∑ k ∈ Finset.range (M + t), f k := by
              gcongr
              exact h.sum_energy_le x y ((le_max_left N 1).trans (Nat.le_add_right M t))
        _ ≤ f 0 + α * C := by gcongr; exact h.alpha_nonneg
        _ ≤ C := hC_step
  rcases le_total n M with hnM | hMn
  · calc ∑ k ∈ Finset.range n, f k
        ≤ S0 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnM)
            fun _ _ _ ↦ hf_nonneg _
      _ ≤ S0 + f 0 / (1 - α) := le_add_of_nonneg_right hdiv_nonneg
  · rw [← Nat.add_sub_cancel' hMn]
    exact hadd (n - M)

/-- Summability of polynomial contraction energies along any pair of Picard orbits. -/
theorem summable_energy (h : IsWeakPAPolynomialContractionWith α N r a T) (x y : X) :
    Summable (fun k ↦ polyContractionEnergy r a (T^[k] x) (T^[k] y)) :=
  summable_of_sum_range_le
    (fun _ ↦ polyContractionEnergy_nonneg fun i hi ↦ h.coeff_nonneg i hi _ _)
    (h.sum_range_energy_le x y)

/-- Shifted infinite-sum contraction inequality: for every shift $m \in \mathbb{N}$,
$\sum_{k=0}^\infty E(T^{[m+1+k]} x, T^{[m+1+k]} y) \le \alpha \sum_{k=0}^\infty E(T^{[m+k]} x,
T^{[m+k]} y)$. -/
theorem tsum_shift_le (h : IsWeakPAPolynomialContractionWith α N r a T) (x y : X) (m : ℕ) :
    ∑' k, polyContractionEnergy r a (T^[m + 1 + k] x) (T^[m + 1 + k] y) ≤
      α * ∑' k, polyContractionEnergy r a (T^[m + k] x) (T^[m + k] y) := by
  have h1 : (fun k ↦ polyContractionEnergy r a (T^[m + 1 + k] x) (T^[m + 1 + k] y)) =
      fun k ↦ polyContractionEnergy r a (T^[k] (T (T^[m] x))) (T^[k] (T (T^[m] y))) := by
    ext k
    rw [show m + 1 + k = k + (m + 1) by omega, iterate_add_apply T k (m + 1) x,
      iterate_add_apply T k (m + 1) y, iterate_succ_apply' T m x, iterate_succ_apply' T m y]
  have h0 : (fun k ↦ polyContractionEnergy r a (T^[m + k] x) (T^[m + k] y)) =
      fun k ↦ polyContractionEnergy r a (T^[k] (T^[m] x)) (T^[k] (T^[m] y)) := by
    ext k
    simp_rw [Nat.add_comm m k, iterate_add_apply]
  rw [h1, h0]
  have hs1 := (h.summable_energy (T (T^[m] x)) (T (T^[m] y))).hasSum.tendsto_sum_nat
  have hs0 := ((h.summable_energy (T^[m] x) (T^[m] y)).hasSum.tendsto_sum_nat).const_mul α
  refine le_of_tendsto_of_tendsto hs1 hs0 (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
  simpa only [← iterate_succ_apply] using h.sum_energy_le (T^[m] x) (T^[m] y) hn

/-- Exponential tail decay of polynomial contraction energies along Picard orbits: for every
$m \in \mathbb{N}$, $E(T^{[m]} x, T^{[m]} y) \le \alpha^m \sum_{k=0}^\infty E(T^{[k]} x,
T^{[k]} y)$. -/
theorem energy_iterate_le (h : IsWeakPAPolynomialContractionWith α N r a T) (x y : X) (m : ℕ) :
    polyContractionEnergy r a (T^[m] x) (T^[m] y) ≤
      α ^ m * ∑' k, polyContractionEnergy r a (T^[k] x) (T^[k] y) := by
  have htsum : ∀ m : ℕ,
      ∑' k, polyContractionEnergy r a (T^[m + k] x) (T^[m + k] y) ≤
        α ^ m * ∑' k, polyContractionEnergy r a (T^[k] x) (T^[k] y) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc ∑' k, polyContractionEnergy r a (T^[m + 1 + k] x) (T^[m + 1 + k] y)
          ≤ α * ∑' k, polyContractionEnergy r a (T^[m + k] x) (T^[m + k] y) :=
            h.tsum_shift_le x y m
        _ ≤ α * (α ^ m * ∑' k, polyContractionEnergy r a (T^[k] x) (T^[k] y)) :=
            mul_le_mul_of_nonneg_left ih h.alpha_nonneg
        _ = α ^ (m + 1) * ∑' k, polyContractionEnergy r a (T^[k] x) (T^[k] y) := by
            rw [pow_succ', mul_assoc]
  have h0 : polyContractionEnergy r a (T^[m] x) (T^[m] y) ≤
      ∑' k, polyContractionEnergy r a (T^[m + k] x) (T^[m + k] y) := by
    have hrew : (fun k ↦ polyContractionEnergy r a (T^[m + k] x) (T^[m + k] y)) =
        fun k ↦ polyContractionEnergy r a (T^[k] (T^[m] x)) (T^[k] (T^[m] y)) := by
      ext k
      simp_rw [Nat.add_comm m k, iterate_add_apply]
    rw [hrew]
    exact (h.summable_energy (T^[m] x) (T^[m] y)).le_tsum 0
      (fun _ _ ↦ polyContractionEnergy_nonneg fun i hi ↦ h.coeff_nonneg i hi _ _)
  exact h0.trans (htsum m)

/-- Quantitative geometric distance decay along Picard orbits when some positive-degree coefficient
$a_j$ ($1 \le j \le r$) has a uniform strictly positive lower bound $A > 0$. -/
theorem dist_iterate_le_of_lowerBound (h : IsWeakPAPolynomialContractionWith α N r a T)
    {j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ r) {A : ℝ} (hA : 0 < A)
    (hA_le : ∀ u v, A ≤ a j u v) (x y : X) (m : ℕ) :
    dist (T^[m] x) (T^[m] y) ≤
      ((∑' k, polyContractionEnergy r a (T^[k] x) (T^[k] y)) / A) ^ ((j : ℝ)⁻¹) *
        (α ^ ((j : ℝ)⁻¹)) ^ m := by
  let S : ℝ := ∑' k, polyContractionEnergy r a (T^[k] x) (T^[k] y)
  have hS_nonneg : 0 ≤ S :=
    tsum_nonneg fun _ ↦ polyContractionEnergy_nonneg fun i hi ↦ h.coeff_nonneg i hi _ _
  have hj_ne : j ≠ 0 := by omega
  have hrhs_nonneg : 0 ≤ (S / A) ^ ((j : ℝ)⁻¹) * (α ^ ((j : ℝ)⁻¹)) ^ m :=
    mul_nonneg (Real.rpow_nonneg (div_nonneg hS_nonneg hA.le) _)
      (pow_nonneg (Real.rpow_nonneg h.alpha_nonneg _) m)
  refine le_of_pow_le_pow_left₀ hj_ne hrhs_nonneg ?_
  have hpow_rhs : ((S / A) ^ ((j : ℝ)⁻¹) * (α ^ ((j : ℝ)⁻¹)) ^ m) ^ j = α ^ m * S / A := by
    rw [mul_pow, ← pow_mul, mul_comm m j, pow_mul,
      Real.rpow_inv_natCast_pow (div_nonneg hS_nonneg hA.le) hj_ne,
      Real.rpow_inv_natCast_pow h.alpha_nonneg hj_ne]
    ring
  rw [hpow_rhs, le_div_iff₀ hA, mul_comm _ A]
  calc A * dist (T^[m] x) (T^[m] y) ^ j
      ≤ a j (T^[m] x) (T^[m] y) * dist (T^[m] x) (T^[m] y) ^ j :=
        mul_le_mul_of_nonneg_right (hA_le _ _) (pow_nonneg dist_nonneg j)
    _ ≤ polyContractionEnergy r a (T^[m] x) (T^[m] y) :=
        mul_pow_le_polyContractionEnergy (fun i hi ↦ h.coeff_nonneg i hi _ _) hjr
    _ ≤ α ^ m * S := h.energy_iterate_le x y m

/-- Every Picard orbit of `PaperLib.IsWeakPAPolynomialContractionWith` is Cauchy whenever some
positive-degree coefficient $a_j$ ($1 \le j \le r$) is uniformly bounded below by $A > 0$. -/
theorem cauchySeq_iterate (h : IsWeakPAPolynomialContractionWith α N r a T)
    {j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ r) {A : ℝ} (hA : 0 < A)
    (hA_le : ∀ u v, A ≤ a j u v) (z₀ : X) :
    CauchySeq (fun n ↦ T^[n] z₀) := by
  have hj_pos : (0 : ℝ) < (j : ℝ)⁻¹ := by positivity
  have hq : α ^ ((j : ℝ)⁻¹) < 1 := Real.rpow_lt_one h.alpha_nonneg h.alpha_lt_one hj_pos
  refine cauchySeq_of_le_geometric (α ^ ((j : ℝ)⁻¹))
    (((∑' k, polyContractionEnergy r a (T^[k] z₀) (T^[k] (T z₀))) / A) ^ ((j : ℝ)⁻¹)) hq
    fun n ↦ ?_
  simpa only [iterate_succ_apply] using
    h.dist_iterate_le_of_lowerBound hj1 hjr hA hA_le z₀ (T z₀) n

end IsWeakPAPolynomialContractionWith

namespace IsPAPolynomialContractionWith

variable {X : Type*} [PseudoMetricSpace X] {α : ℝ} {N r : ℕ} {a : ℕ → X → X → ℝ} {T : X → X}

/-- Uniform partial-sum bound along Picard orbits: for $M = \max(N, 1)$ and all $n \in
\mathbb{N}$, $\sum_{k=0}^{n-1} E(T^{[k]} x, T^{[k]} y) \le \sum_{k=0}^{M-1} E(T^{[k]} x,
T^{[k]} y) + \frac{E(x, y)}{1 - \alpha}$. -/
theorem sum_range_energy_le (h : IsPAPolynomialContractionWith α N r a T) (x y : X) (n : ℕ) :
    ∑ k ∈ Finset.range n, polyContractionEnergy r a (T^[k] x) (T^[k] y) ≤
      (∑ k ∈ Finset.range (max N 1), polyContractionEnergy r a (T^[k] x) (T^[k] y)) +
        polyContractionEnergy r a x y / (1 - α) :=
  h.isWeakPAPolynomialContractionWith.sum_range_energy_le x y n

/-- Summability of polynomial contraction energies along any pair of Picard orbits. -/
theorem summable_energy (h : IsPAPolynomialContractionWith α N r a T) (x y : X) :
    Summable (fun k ↦ polyContractionEnergy r a (T^[k] x) (T^[k] y)) :=
  h.isWeakPAPolynomialContractionWith.summable_energy x y

/-- Shifted infinite-sum contraction inequality: for every shift $m \in \mathbb{N}$,
$\sum_{k=0}^\infty E(T^{[m+1+k]} x, T^{[m+1+k]} y) \le \alpha \sum_{k=0}^\infty E(T^{[m+k]} x,
T^{[m+k]} y)$. -/
theorem tsum_shift_le (h : IsPAPolynomialContractionWith α N r a T) (x y : X) (m : ℕ) :
    ∑' k, polyContractionEnergy r a (T^[m + 1 + k] x) (T^[m + 1 + k] y) ≤
      α * ∑' k, polyContractionEnergy r a (T^[m + k] x) (T^[m + k] y) :=
  h.isWeakPAPolynomialContractionWith.tsum_shift_le x y m

/-- Exponential tail decay of polynomial contraction energies along Picard orbits: for every
$m \in \mathbb{N}$, $E(T^{[m]} x, T^{[m]} y) \le \alpha^m \sum_{k=0}^\infty E(T^{[k]} x,
T^{[k]} y)$. -/
theorem energy_iterate_le (h : IsPAPolynomialContractionWith α N r a T) (x y : X) (m : ℕ) :
    polyContractionEnergy r a (T^[m] x) (T^[m] y) ≤
      α ^ m * ∑' k, polyContractionEnergy r a (T^[k] x) (T^[k] y) :=
  h.isWeakPAPolynomialContractionWith.energy_iterate_le x y m

/-- Quantitative geometric distance decay along Picard orbits when some positive-degree coefficient
$a_j$ ($1 \le j \le r$) has a uniform strictly positive lower bound $A > 0$. -/
theorem dist_iterate_le_of_lowerBound (h : IsPAPolynomialContractionWith α N r a T)
    {j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ r) {A : ℝ} (hA : 0 < A)
    (hA_le : ∀ u v, A ≤ a j u v) (x y : X) (m : ℕ) :
    dist (T^[m] x) (T^[m] y) ≤
      ((∑' k, polyContractionEnergy r a (T^[k] x) (T^[k] y)) / A) ^ ((j : ℝ)⁻¹) *
        (α ^ ((j : ℝ)⁻¹)) ^ m :=
  h.isWeakPAPolynomialContractionWith.dist_iterate_le_of_lowerBound hj1 hjr hA hA_le x y m

/-- Every Picard orbit of a path-averaged polynomial contraction is Cauchy. -/
theorem cauchySeq_iterate (h : IsPAPolynomialContractionWith α N r a T) (z₀ : X) :
    CauchySeq (fun n ↦ T^[n] z₀) := by
  obtain ⟨j, hj1, hjr, A, hA, hA_le⟩ := h.exists_lowerBound
  exact h.isWeakPAPolynomialContractionWith.cauchySeq_iterate hj1 hjr hA hA_le z₀

end IsPAPolynomialContractionWith

end TailDecay

/-! ### Fixed-Point Existence, Uniqueness, and Global Picard Convergence -/

section FixedPointTheorem

namespace IsPAPolynomialContractionWith

variable {X : Type*} [MetricSpace X] {α : ℝ} {N r : ℕ} {a : ℕ → X → X → ℝ} {T : X → X}

/-- At most one fixed point exists for a path-averaged polynomial contraction on a metric space. -/
theorem eq_of_isFixedPt (h : IsPAPolynomialContractionWith α N r a T)
    {z₁ z₂ : X} (hz₁ : IsFixedPt T z₁) (hz₂ : IsFixedPt T z₂) :
    z₁ = z₂ := by
  obtain ⟨j, hj1, hjr, A, hA, hA_le⟩ := h.exists_lowerBound
  let M : ℕ := max N 1
  have hsum := h.sum_energy_le z₁ z₂ (le_max_left N 1)
  have hconst1 : (∑ k ∈ Finset.range M,
      polyContractionEnergy r a (T^[k + 1] z₁) (T^[k + 1] z₂)) =
      (M : ℝ) * polyContractionEnergy r a z₁ z₂ := by
    simp [fun k ↦ (hz₁.iterate (k + 1)).eq, fun k ↦ (hz₂.iterate (k + 1)).eq]
  have hconst0 : (∑ k ∈ Finset.range M,
      polyContractionEnergy r a (T^[k] z₁) (T^[k] z₂)) =
      (M : ℝ) * polyContractionEnergy r a z₁ z₂ := by
    simp [fun k ↦ (hz₁.iterate k).eq, fun k ↦ (hz₂.iterate k).eq]
  rw [hconst1, hconst0] at hsum
  have hE_nonneg : 0 ≤ polyContractionEnergy r a z₁ z₂ :=
    polyContractionEnergy_nonneg fun i hi ↦ h.coeff_nonneg i hi z₁ z₂
  have hM_pos : (0 : ℝ) < M := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)
  have hE_zero : polyContractionEnergy r a z₁ z₂ = 0 := by
    by_contra hne
    have hpos : 0 < polyContractionEnergy r a z₁ z₂ := lt_of_le_of_ne hE_nonneg (Ne.symm hne)
    have hlt : α * ((M : ℝ) * polyContractionEnergy r a z₁ z₂) <
        1 * ((M : ℝ) * polyContractionEnergy r a z₁ z₂) :=
      mul_lt_mul_of_pos_right h.alpha_lt_one (mul_pos hM_pos hpos)
    linarith
  have hmul_le : A * dist z₁ z₂ ^ j ≤ polyContractionEnergy r a z₁ z₂ :=
    (mul_le_mul_of_nonneg_right (hA_le z₁ z₂) (pow_nonneg dist_nonneg j)).trans
      (mul_pow_le_polyContractionEnergy (fun i hi ↦ h.coeff_nonneg i hi z₁ z₂) hjr)
  have hpow_zero : dist z₁ z₂ ^ j = 0 := by
    by_contra hne
    have hpos : 0 < dist z₁ z₂ ^ j :=
      lt_of_le_of_ne (pow_nonneg dist_nonneg j) (Ne.symm hne)
    have hlt : 0 < A * dist z₁ z₂ ^ j := mul_pos hA hpos
    linarith
  exact eq_of_dist_eq_zero ((pow_eq_zero_iff (by omega : j ≠ 0)).mp hpow_zero)

variable [CompleteSpace X]

/-- Every Picard orbit of a continuous path-averaged polynomial contraction converges to any fixed
point of $T$. -/
theorem tendsto_iterate_of_isFixedPt (h : IsPAPolynomialContractionWith α N r a T)
    (hcont : Continuous T) {zStar : X} (hz : IsFixedPt T zStar) (z₀ : X) :
    Tendsto (fun n ↦ T^[n] z₀) atTop (𝓝 zStar) := by
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete (h.cauchySeq_iterate z₀)
  have hw_fp : IsFixedPt T w := isFixedPt_of_tendsto_iterate hw hcont.continuousAt
  have hw_eq : w = zStar := h.eq_of_isFixedPt hw_fp hz
  rwa [hw_eq] at hw

variable [Nonempty X]

/-- Fixed-point theorem for path-averaged polynomial contractions: every continuous
path-averaged polynomial contraction on a nonempty complete metric space admits a unique fixed
point. -/
theorem existsUnique_fixedPt (h : IsPAPolynomialContractionWith α N r a T)
    (hcont : Continuous T) :
    ∃! zStar : X, IsFixedPt T zStar := by
  obtain ⟨z₀⟩ := ‹Nonempty X›
  obtain ⟨zStar, hzStar⟩ := cauchySeq_tendsto_of_complete (h.cauchySeq_iterate z₀)
  have hfp : IsFixedPt T zStar := isFixedPt_of_tendsto_iterate hzStar hcont.continuousAt
  exact ⟨zStar, hfp, fun z hz ↦ h.eq_of_isFixedPt hz hfp⟩

/-- Distinguished unique fixed point of a continuous path-averaged polynomial contraction on a
nonempty complete metric space. -/
@[expose] noncomputable def paPolynomialFixedPoint (T : X → X)
    (h : IsPAPolynomialContractionWith α N r a T) (hcont : Continuous T) : X :=
  (h.existsUnique_fixedPt hcont).choose

/-- Explicit definition of `PaperLib.IsPAPolynomialContractionWith.paPolynomialFixedPoint`. -/
lemma paPolynomialFixedPoint_def (T : X → X) (h : IsPAPolynomialContractionWith α N r a T)
    (hcont : Continuous T) :
    h.paPolynomialFixedPoint T hcont = (h.existsUnique_fixedPt hcont).choose :=
  rfl

/-- `PaperLib.IsPAPolynomialContractionWith.paPolynomialFixedPoint` is a fixed point of $T$. -/
theorem isFixedPt_paPolynomialFixedPoint (T : X → X)
    (h : IsPAPolynomialContractionWith α N r a T) (hcont : Continuous T) :
    IsFixedPt T (h.paPolynomialFixedPoint T hcont) :=
  (h.existsUnique_fixedPt hcont).choose_spec.1

/-- Uniqueness characterization of
`PaperLib.IsPAPolynomialContractionWith.paPolynomialFixedPoint`. -/
theorem eq_paPolynomialFixedPoint_of_isFixedPt (T : X → X)
    (h : IsPAPolynomialContractionWith α N r a T) (hcont : Continuous T)
    {z : X} (hz : IsFixedPt T z) :
    z = h.paPolynomialFixedPoint T hcont :=
  (h.existsUnique_fixedPt hcont).choose_spec.2 z hz

/-- The fixed-point set of a continuous path-averaged polynomial contraction is a singleton. -/
theorem fixedPoints_eq_singleton (T : X → X) (h : IsPAPolynomialContractionWith α N r a T)
    (hcont : Continuous T) :
    fixedPoints T = {h.paPolynomialFixedPoint T hcont} :=
  Set.ext fun _ ↦
    ⟨fun hz ↦ h.eq_paPolynomialFixedPoint_of_isFixedPt T hcont hz,
      fun hz ↦ hz.symm ▸ h.isFixedPt_paPolynomialFixedPoint T hcont⟩

/-- Global Picard convergence: for every initial point $z_0 \in X$, the orbit $T^{[n]}(z_0)$
converges to `PaperLib.IsPAPolynomialContractionWith.paPolynomialFixedPoint`. -/
theorem tendsto_iterate_paPolynomialFixedPoint (T : X → X)
    (h : IsPAPolynomialContractionWith α N r a T) (hcont : Continuous T) (z₀ : X) :
    Tendsto (fun n ↦ T^[n] z₀) atTop (𝓝 (h.paPolynomialFixedPoint T hcont)) :=
  h.tendsto_iterate_of_isFixedPt hcont (h.isFixedPt_paPolynomialFixedPoint T hcont) z₀

/-- Agreement bridge: whenever a continuous path-averaged polynomial contraction is also a
Dass–Gupta rational contraction (`IsDassGuptaContraction`), their distinguished unique fixed points
coincide. -/
theorem paPolynomialFixedPoint_eq_dassGupta_fixedPoint (T : X → X)
    (h : IsPAPolynomialContractionWith α N r a T) (hcont : Continuous T) {c d : ℝ}
    (hdg : IsDassGuptaContraction c d T) :
    h.paPolynomialFixedPoint T hcont = hdg.fixedPoint :=
  hdg.eq_fixedPoint_of_isFixedPt (h.isFixedPt_paPolynomialFixedPoint T hcont)

end IsPAPolynomialContractionWith

/-- Common Banach specialization bridge: for every Banach contraction `ContractingWith K T` on a
nonempty complete metric space, the path-averaged polynomial contraction fixed point coincides
with `IsDassGuptaContraction.fixedPoint`. -/
theorem ContractingWith.paPolynomialFixedPoint_eq_dassGupta_fixedPoint {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {K : ℝ≥0} {T : X → X} (hK : ContractingWith K T) :
    (ContractingWith.isPAPolynomialContractionWith hK).paPolynomialFixedPoint T
        hK.2.continuous =
      hK.isDassGuptaContraction.fixedPoint :=
  (ContractingWith.isPAPolynomialContractionWith hK).paPolynomialFixedPoint_eq_dassGupta_fixedPoint
    T hK.2.continuous hK.isDassGuptaContraction

end FixedPointTheorem

/-! ### Corollaries for Polynomial and Path-Averaged Contractions -/

section FixedPointCorollaries

namespace IsPAPolynomialContraction

/-- Every Picard orbit of a path-averaged polynomial contraction on a pseudometric space is
Cauchy. -/
theorem cauchySeq_iterate {X : Type*} [PseudoMetricSpace X] {T : X → X}
    (h : IsPAPolynomialContraction T) (z₀ : X) :
    CauchySeq (fun n ↦ T^[n] z₀) := by
  obtain ⟨α, N, r, a, hT⟩ := h
  exact hT.cauchySeq_iterate z₀

/-- A path-averaged polynomial contraction on a metric space admits at most one fixed point. -/
theorem eq_of_isFixedPt {X : Type*} [MetricSpace X] {T : X → X}
    (h : IsPAPolynomialContraction T) {z₁ z₂ : X} (hz₁ : IsFixedPt T z₁)
    (hz₂ : IsFixedPt T z₂) : z₁ = z₂ := by
  obtain ⟨α, N, r, a, hT⟩ := h
  exact hT.eq_of_isFixedPt hz₁ hz₂

/-- Fixed-point theorem for `PaperLib.IsPAPolynomialContraction`: every continuous path-averaged
polynomial contraction on a nonempty complete metric space admits a unique fixed point. -/
theorem existsUnique_fixedPt {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {T : X → X} (h : IsPAPolynomialContraction T) (hcont : Continuous T) :
    ∃! zStar : X, IsFixedPt T zStar := by
  obtain ⟨α, N, r, a, hT⟩ := h
  exact hT.existsUnique_fixedPt hcont

end IsPAPolynomialContraction

namespace IsPolynomialContractionWith

/-- Every Picard orbit of a polynomial contraction is Cauchy. -/
theorem cauchySeq_iterate {X : Type*} [PseudoMetricSpace X] {lam : ℝ} {r : ℕ}
    {a : ℕ → X → X → ℝ} {T : X → X} (h : IsPolynomialContractionWith lam r a T) (z₀ : X) :
    CauchySeq (fun n ↦ T^[n] z₀) :=
  h.isPAPolynomialContractionWith.cauchySeq_iterate z₀

variable {X : Type*} [MetricSpace X] {lam : ℝ} {r : ℕ} {a : ℕ → X → X → ℝ} {T : X → X}

/-- At most one fixed point exists for a polynomial contraction on a metric space. -/
theorem eq_of_isFixedPt (h : IsPolynomialContractionWith lam r a T)
    {z₁ z₂ : X} (hz₁ : IsFixedPt T z₁) (hz₂ : IsFixedPt T z₂) :
    z₁ = z₂ :=
  h.isPAPolynomialContractionWith.eq_of_isFixedPt hz₁ hz₂

variable [CompleteSpace X] [Nonempty X]

/-- Fixed-point theorem for polynomial contractions: every continuous polynomial contraction on a
nonempty complete metric space admits a unique fixed point. -/
theorem existsUnique_fixedPt (h : IsPolynomialContractionWith lam r a T) (hcont : Continuous T) :
    ∃! zStar : X, IsFixedPt T zStar :=
  h.isPAPolynomialContractionWith.existsUnique_fixedPt hcont

/-- Distinguished unique fixed point of a continuous polynomial contraction on a nonempty complete
metric space. -/
@[expose] noncomputable def polynomialFixedPoint (T : X → X)
    (h : IsPolynomialContractionWith lam r a T) (hcont : Continuous T) : X :=
  (h.existsUnique_fixedPt hcont).choose

/-- Explicit definition of `PaperLib.IsPolynomialContractionWith.polynomialFixedPoint`. -/
lemma polynomialFixedPoint_def (T : X → X) (h : IsPolynomialContractionWith lam r a T)
    (hcont : Continuous T) :
    h.polynomialFixedPoint T hcont = (h.existsUnique_fixedPt hcont).choose :=
  rfl

/-- `PaperLib.IsPolynomialContractionWith.polynomialFixedPoint` is a fixed point of $T$. -/
theorem isFixedPt_polynomialFixedPoint (T : X → X) (h : IsPolynomialContractionWith lam r a T)
    (hcont : Continuous T) :
    IsFixedPt T (h.polynomialFixedPoint T hcont) :=
  (h.existsUnique_fixedPt hcont).choose_spec.1

/-- Uniqueness characterization of
`PaperLib.IsPolynomialContractionWith.polynomialFixedPoint`. -/
theorem eq_polynomialFixedPoint_of_isFixedPt (T : X → X)
    (h : IsPolynomialContractionWith lam r a T) (hcont : Continuous T)
    {z : X} (hz : IsFixedPt T z) :
    z = h.polynomialFixedPoint T hcont :=
  (h.existsUnique_fixedPt hcont).choose_spec.2 z hz

/-- The fixed-point set of a continuous polynomial contraction is a singleton. -/
theorem fixedPoints_eq_singleton (T : X → X) (h : IsPolynomialContractionWith lam r a T)
    (hcont : Continuous T) :
    fixedPoints T = {h.polynomialFixedPoint T hcont} :=
  Set.ext fun _ ↦
    ⟨fun hz ↦ h.eq_polynomialFixedPoint_of_isFixedPt T hcont hz,
      fun hz ↦ hz.symm ▸ h.isFixedPt_polynomialFixedPoint T hcont⟩

/-- Global Picard convergence: for every $z_0 \in X$, the orbit $T^{[n]}(z_0)$ of a continuous
polynomial contraction converges to
`PaperLib.IsPolynomialContractionWith.polynomialFixedPoint`. -/
theorem tendsto_iterate_polynomialFixedPoint (T : X → X)
    (h : IsPolynomialContractionWith lam r a T) (hcont : Continuous T) (z₀ : X) :
    Tendsto (fun n ↦ T^[n] z₀) atTop (𝓝 (h.polynomialFixedPoint T hcont)) :=
  h.isPAPolynomialContractionWith.tendsto_iterate_of_isFixedPt hcont
    (h.isFixedPt_polynomialFixedPoint T hcont) z₀

end IsPolynomialContractionWith

namespace IsPolynomialContraction

/-- Every Picard orbit of a polynomial contraction on a pseudometric space is Cauchy. -/
theorem cauchySeq_iterate {X : Type*} [PseudoMetricSpace X] {T : X → X}
    (h : IsPolynomialContraction T) (z₀ : X) :
    CauchySeq (fun n ↦ T^[n] z₀) := by
  obtain ⟨lam, r, a, hT⟩ := h
  exact hT.cauchySeq_iterate z₀

/-- A polynomial contraction on a metric space admits at most one fixed point. -/
theorem eq_of_isFixedPt {X : Type*} [MetricSpace X] {T : X → X}
    (h : IsPolynomialContraction T) {z₁ z₂ : X} (hz₁ : IsFixedPt T z₁)
    (hz₂ : IsFixedPt T z₂) : z₁ = z₂ := by
  obtain ⟨lam, r, a, hT⟩ := h
  exact hT.eq_of_isFixedPt hz₁ hz₂

/-- Fixed-point theorem for `PaperLib.IsPolynomialContraction`: every continuous polynomial
contraction on a nonempty complete metric space admits a unique fixed point. -/
theorem existsUnique_fixedPt {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {T : X → X} (h : IsPolynomialContraction T) (hcont : Continuous T) :
    ∃! zStar : X, IsFixedPt T zStar := by
  obtain ⟨lam, r, a, hT⟩ := h
  exact hT.existsUnique_fixedPt hcont

end IsPolynomialContraction

namespace IsPathAveragedContractionWith

/-- Every Picard orbit of a path-averaged contraction on a pseudometric space is Cauchy. -/
theorem cauchySeq_iterate {X : Type*} [PseudoMetricSpace X] {α : ℝ} {N : ℕ} {T : X → X}
    (h : IsPathAveragedContractionWith α N T) (z₀ : X) :
    CauchySeq (fun n ↦ T^[n] z₀) :=
  h.isPAPolynomialContractionWith.cauchySeq_iterate z₀

variable {X : Type*} [MetricSpace X] {α : ℝ} {N : ℕ} {T : X → X}

/-- A path-averaged contraction on a metric space admits at most one fixed point. -/
theorem eq_of_isFixedPt (h : IsPathAveragedContractionWith α N T) {z₁ z₂ : X}
    (hz₁ : IsFixedPt T z₁) (hz₂ : IsFixedPt T z₂) : z₁ = z₂ :=
  h.isPAPolynomialContractionWith.eq_of_isFixedPt hz₁ hz₂

variable [CompleteSpace X] [Nonempty X]

/-- Fixed-point theorem for `PaperLib.IsPathAveragedContractionWith`: every continuous
path-averaged contraction on a nonempty complete metric space admits a unique fixed point. -/
theorem existsUnique_fixedPt (h : IsPathAveragedContractionWith α N T) (hcont : Continuous T) :
    ∃! zStar : X, IsFixedPt T zStar :=
  h.isPAPolynomialContractionWith.existsUnique_fixedPt hcont

/-- Distinguished unique fixed point of a continuous `PaperLib.IsPathAveragedContractionWith` on a
nonempty complete metric space. -/
@[expose] noncomputable def pathAveragedWithFixedPoint (T : X → X)
    (h : IsPathAveragedContractionWith α N T) (hcont : Continuous T) : X :=
  (h.existsUnique_fixedPt hcont).choose

/-- Explicit definition of
`PaperLib.IsPathAveragedContractionWith.pathAveragedWithFixedPoint`. -/
lemma pathAveragedWithFixedPoint_def (T : X → X) (h : IsPathAveragedContractionWith α N T)
    (hcont : Continuous T) :
    h.pathAveragedWithFixedPoint T hcont = (h.existsUnique_fixedPt hcont).choose :=
  rfl

/-- `PaperLib.IsPathAveragedContractionWith.pathAveragedWithFixedPoint` is a fixed point of $T$.
-/
theorem isFixedPt_pathAveragedWithFixedPoint (T : X → X)
    (h : IsPathAveragedContractionWith α N T) (hcont : Continuous T) :
    IsFixedPt T (h.pathAveragedWithFixedPoint T hcont) :=
  (h.existsUnique_fixedPt hcont).choose_spec.1

/-- Uniqueness characterization of
`PaperLib.IsPathAveragedContractionWith.pathAveragedWithFixedPoint`. -/
theorem eq_pathAveragedWithFixedPoint_of_isFixedPt (T : X → X)
    (h : IsPathAveragedContractionWith α N T) (hcont : Continuous T) {z : X}
    (hz : IsFixedPt T z) :
    z = h.pathAveragedWithFixedPoint T hcont :=
  (h.existsUnique_fixedPt hcont).choose_spec.2 z hz

/-- The fixed-point set of a continuous `PaperLib.IsPathAveragedContractionWith` is a singleton.
-/
theorem fixedPoints_eq_singleton (T : X → X) (h : IsPathAveragedContractionWith α N T)
    (hcont : Continuous T) :
    fixedPoints T = {h.pathAveragedWithFixedPoint T hcont} :=
  Set.ext fun _ ↦
    ⟨fun hz ↦ h.eq_pathAveragedWithFixedPoint_of_isFixedPt T hcont hz,
      fun hz ↦ hz.symm ▸ h.isFixedPt_pathAveragedWithFixedPoint T hcont⟩

/-- Global Picard convergence: for every $z_0 \in X$, the orbit $T^{[n]}(z_0)$ of a continuous
`PaperLib.IsPathAveragedContractionWith` converges to
`PaperLib.IsPathAveragedContractionWith.pathAveragedWithFixedPoint`. -/
theorem tendsto_iterate_pathAveragedWithFixedPoint (T : X → X)
    (h : IsPathAveragedContractionWith α N T) (hcont : Continuous T) (z₀ : X) :
    Tendsto (fun n ↦ T^[n] z₀) atTop (𝓝 (h.pathAveragedWithFixedPoint T hcont)) :=
  h.isPAPolynomialContractionWith.tendsto_iterate_of_isFixedPt hcont
    (h.isFixedPt_pathAveragedWithFixedPoint T hcont) z₀

end IsPathAveragedContractionWith

namespace IsPathAveragedContraction

/-- Every Picard orbit of a path-averaged contraction on a pseudometric space is Cauchy. -/
theorem cauchySeq_iterate {X : Type*} [PseudoMetricSpace X] {T : X → X}
    (h : IsPathAveragedContraction T) (z₀ : X) :
    CauchySeq (fun n ↦ T^[n] z₀) := by
  obtain ⟨α, N, hT⟩ := h
  exact hT.cauchySeq_iterate z₀

variable {X : Type*} [MetricSpace X] {T : X → X}

/-- A path-averaged contraction on a metric space admits at most one fixed point. -/
theorem eq_of_isFixedPt (h : IsPathAveragedContraction T) {z₁ z₂ : X}
    (hz₁ : IsFixedPt T z₁) (hz₂ : IsFixedPt T z₂) : z₁ = z₂ := by
  obtain ⟨α, N, hT⟩ := h
  exact hT.eq_of_isFixedPt hz₁ hz₂

variable [CompleteSpace X] [Nonempty X]

/-- Fixed-point theorem for `PaperLib.IsPathAveragedContraction`: every continuous path-averaged
contraction on a nonempty complete metric space admits a unique fixed point. -/
theorem existsUnique_fixedPt (h : IsPathAveragedContraction T) (hcont : Continuous T) :
    ∃! zStar : X, IsFixedPt T zStar := by
  obtain ⟨α, N, hT⟩ := h
  exact hT.existsUnique_fixedPt hcont

/-- Distinguished unique fixed point of a continuous `PaperLib.IsPathAveragedContraction` on a
nonempty complete metric space. -/
@[expose] noncomputable def pathAveragedFixedPoint (T : X → X) (h : IsPathAveragedContraction T)
    (hcont : Continuous T) : X :=
  (h.existsUnique_fixedPt hcont).choose

/-- Explicit definition of `PaperLib.IsPathAveragedContraction.pathAveragedFixedPoint`. -/
lemma pathAveragedFixedPoint_def (T : X → X) (h : IsPathAveragedContraction T)
    (hcont : Continuous T) :
    h.pathAveragedFixedPoint T hcont = (h.existsUnique_fixedPt hcont).choose :=
  rfl

/-- `PaperLib.IsPathAveragedContraction.pathAveragedFixedPoint` is a fixed point of $T$. -/
theorem isFixedPt_pathAveragedFixedPoint (T : X → X) (h : IsPathAveragedContraction T)
    (hcont : Continuous T) :
    IsFixedPt T (h.pathAveragedFixedPoint T hcont) :=
  (h.existsUnique_fixedPt hcont).choose_spec.1

/-- Uniqueness characterization of
`PaperLib.IsPathAveragedContraction.pathAveragedFixedPoint`. -/
theorem eq_pathAveragedFixedPoint_of_isFixedPt (T : X → X) (h : IsPathAveragedContraction T)
    (hcont : Continuous T) {z : X} (hz : IsFixedPt T z) :
    z = h.pathAveragedFixedPoint T hcont :=
  (h.existsUnique_fixedPt hcont).choose_spec.2 z hz

/-- The fixed-point set of a continuous `PaperLib.IsPathAveragedContraction` is a singleton. -/
theorem fixedPoints_eq_singleton (T : X → X) (h : IsPathAveragedContraction T)
    (hcont : Continuous T) :
    fixedPoints T = {h.pathAveragedFixedPoint T hcont} :=
  Set.ext fun _ ↦
    ⟨fun hz ↦ h.eq_pathAveragedFixedPoint_of_isFixedPt T hcont hz,
      fun hz ↦ hz.symm ▸ h.isFixedPt_pathAveragedFixedPoint T hcont⟩

/-- Global Picard convergence: for every $z_0 \in X$, the orbit $T^{[n]}(z_0)$ of a continuous
`PaperLib.IsPathAveragedContraction` converges to
`PaperLib.IsPathAveragedContraction.pathAveragedFixedPoint`. -/
theorem tendsto_iterate_pathAveragedFixedPoint (T : X → X) (h : IsPathAveragedContraction T)
    (hcont : Continuous T) (z₀ : X) :
    Tendsto (fun n ↦ T^[n] z₀) atTop (𝓝 (h.pathAveragedFixedPoint T hcont)) := by
  have hfp : IsFixedPt T (h.pathAveragedFixedPoint T hcont) :=
    h.isFixedPt_pathAveragedFixedPoint T hcont
  obtain ⟨α, N, hT⟩ := h
  exact hT.isPAPolynomialContractionWith.tendsto_iterate_of_isFixedPt hcont hfp z₀

end IsPathAveragedContraction

end FixedPointCorollaries

/-! ### Separating Witnesses and Sharpness Counterexample -/

section Witnesses

/-- Three-point discrete map $T : \mathrm{DiscreteMetric}(\mathrm{Fin}\,3) \to
\mathrm{DiscreteMetric}(\mathrm{Fin}\,3)$ sending $0 \mapsto 0$, $1 \mapsto 2$, and $2 \mapsto 0$,
separating path-averaged contractions from Banach contractions. -/
@[expose] def paPolyThreePointMap (x : BMetric.DiscreteMetric (Fin 3)) :
    BMetric.DiscreteMetric (Fin 3) :=
  BMetric.DiscreteMetric.toDiscrete
    (if BMetric.DiscreteMetric.toDiscrete.symm x = 1 then (2 : Fin 3) else 0)

/-- Evaluation formula for `PaperLib.paPolyThreePointMap`. -/
@[simp, grind =]
lemma paPolyThreePointMap_apply (x : BMetric.DiscreteMetric (Fin 3)) :
    paPolyThreePointMap x =
      BMetric.DiscreteMetric.toDiscrete
        (if BMetric.DiscreteMetric.toDiscrete.symm x = 1 then (2 : Fin 3) else 0) :=
  rfl

private lemma paPolyThreePointMap_iterate_two (x : BMetric.DiscreteMetric (Fin 3)) :
    paPolyThreePointMap (paPolyThreePointMap x) = BMetric.DiscreteMetric.toDiscrete 0 := by
  obtain ⟨v, hv⟩ := BMetric.DiscreteMetric.toDiscrete.surjective x
  subst hv
  fin_cases v <;> rfl

private lemma paPolyThreePointMap_iterate_add_two (x : BMetric.DiscreteMetric (Fin 3)) (k : ℕ) :
    paPolyThreePointMap^[k + 2] x = BMetric.DiscreteMetric.toDiscrete 0 := by
  induction k generalizing x with
  | zero => exact paPolyThreePointMap_iterate_two x
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, iterate_succ_apply]
    exact ih (paPolyThreePointMap x)

/-- `PaperLib.paPolyThreePointMap` is a path-averaged contraction with $(\alpha, N) = (1/2, 2)$. -/
theorem isPathAveragedContractionWith_paPolyThreePointMap :
    IsPathAveragedContractionWith (1 / 2) 2 paPolyThreePointMap := by
  refine ⟨by norm_num, by norm_num, fun x y n hn ↦ ?_⟩
  let g : ℕ → ℝ := fun k ↦ dist (paPolyThreePointMap^[k] x) (paPolyThreePointMap^[k] y)
  have hg_tail : ∀ k : ℕ, g (k + 2) = 0 := fun k ↦ by
    simp only [g, paPolyThreePointMap_iterate_add_two, dist_self]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
  have hsum0 : ∑ k ∈ Finset.range (m + 2), g k = g 0 + g 1 := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hrest : ∑ k ∈ Finset.range m, g (k + 1 + 1) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hg_tail k
    rw [hrest]
    ring
  have hsum1 : ∑ k ∈ Finset.range (m + 2), g (k + 1) = g 1 := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have h2 : g (0 + 1 + 1) = 0 := hg_tail 0
    have hrest : ∑ k ∈ Finset.range m, g (k + 1 + 1 + 1) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hg_tail (k + 1)
    rw [h2, hrest]
    ring
  have hg1_le : g 1 ≤ g 0 := by
    dsimp only [g]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hxyd : BMetric.DiscreteMetric.toDiscrete.symm x ≠
          BMetric.DiscreteMetric.toDiscrete.symm y :=
        BMetric.DiscreteMetric.toDiscrete.symm.injective.ne hxy
      have hg0 : dist x y = 1 := by
        rw [BMetric.dist_discreteMetric, BMetric.discreteDist_of_ne hxyd]
      have hg1 : dist (paPolyThreePointMap x) (paPolyThreePointMap y) ≤ 1 := by
        rw [BMetric.dist_discreteMetric]
        by_cases hT : BMetric.DiscreteMetric.toDiscrete.symm (paPolyThreePointMap x) =
            BMetric.DiscreteMetric.toDiscrete.symm (paPolyThreePointMap y)
        · rw [hT, BMetric.discreteDist_self]; norm_num
        · rw [BMetric.discreteDist_of_ne hT]
      simpa [hg0] using hg1
  change ∑ k ∈ Finset.range (m + 2), g (k + 1) ≤ (1 / 2) * ∑ k ∈ Finset.range (m + 2), g k
  rw [hsum1, hsum0]
  linarith

/-- `PaperLib.paPolyThreePointMap` is a path-averaged polynomial contraction. -/
theorem isPAPolynomialContraction_paPolyThreePointMap :
    IsPAPolynomialContraction paPolyThreePointMap :=
  isPathAveragedContractionWith_paPolyThreePointMap.isPathAveragedContraction
    |>.isPAPolynomialContraction

/-- `PaperLib.paPolyThreePointMap` is not a Banach `ContractingWith K` map for any $K \in
\mathbb{R}_{\ge 0}$, since $d(T(0), T(1)) = d(0, 2) = 1 = d(0, 1)$. -/
theorem not_contractingWith_paPolyThreePointMap (K : ℝ≥0) :
    ¬ ContractingWith K paPolyThreePointMap := by
  intro hK
  let x₀ : BMetric.DiscreteMetric (Fin 3) := BMetric.DiscreteMetric.toDiscrete 0
  let x₁ : BMetric.DiscreteMetric (Fin 3) := BMetric.DiscreteMetric.toDiscrete 1
  have h01 : dist x₀ x₁ = 1 := by
    rw [BMetric.dist_discreteMetric, BMetric.discreteDist_of_ne (by decide)]
  have hT01 : dist (paPolyThreePointMap x₀) (paPolyThreePointMap x₁) = 1 := by
    rw [BMetric.dist_discreteMetric, BMetric.discreteDist_of_ne]
    simp [x₀, x₁]
  have hle := hK.dist_le_mul x₀ x₁
  rw [h01, hT01, mul_one] at hle
  linarith [NNReal.coe_lt_one.mpr hK.1]

/-- Separating witness: there exists a `Nontrivial` complete metric space and a path-averaged
polynomial contraction on it that fails `ContractingWith K` for every $K \in \mathbb{R}_{\ge 0}$.
-/
theorem exists_isPAPolynomialContraction_not_contractingWith :
    ∃ (X : Type) (m : MetricSpace X) (T : X → X),
      Nontrivial X ∧ @CompleteSpace X m.toUniformSpace ∧
        @IsPAPolynomialContraction X m.toPseudoMetricSpace T ∧
        ∀ K : ℝ≥0, ¬ @ContractingWith X m.toEMetricSpace K T :=
  ⟨BMetric.DiscreteMetric (Fin 3), inferInstance, paPolyThreePointMap, inferInstance,
    inferInstance, isPAPolynomialContraction_paPolyThreePointMap,
    not_contractingWith_paPolyThreePointMap⟩

/-- Sharpness counterexample on $\mathbb{R}$: without a uniformly positive lower bound on at least
one positive-degree coefficient, the translation $T(x) = x + 1$ is continuous and satisfies
`PaperLib.IsWeakPAPolynomialContractionWith` with a strictly positive degree-$1$ coefficient
$a_1(x, y) = \exp(-(x + y)) > 0$, yet admits no fixed point in $\mathbb{R}$. -/
theorem exists_continuous_isWeakPAPolynomialContractionWith_no_fixedPt :
    ∃ (T : ℝ → ℝ) (α : ℝ) (N r : ℕ) (a : ℕ → ℝ → ℝ → ℝ),
      Continuous T ∧ IsWeakPAPolynomialContractionWith α N r a T ∧
        (∃ j, 1 ≤ j ∧ j ≤ r ∧ ∀ x y, 0 < a j x y) ∧ ∀ z : ℝ, ¬ IsFixedPt T z := by
  let a : ℕ → ℝ → ℝ → ℝ := fun i x y ↦ if i = 1 then Real.exp (-(x + y)) else 0
  have hexp : Real.exp (-2 : ℝ) ≤ 1 / 2 := by
    have h1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp one_ne_zero]
    have h2 : (4 : ℝ) < Real.exp 2 := by
      have hmul : (2 : ℝ) * 2 < Real.exp 1 * Real.exp 1 :=
        mul_lt_mul' h1.le h1 (by norm_num) (by positivity)
      rw [← Real.exp_add] at hmul
      norm_num at hmul
      exact hmul
    rw [Real.exp_neg]
    have hinv : (Real.exp 2)⁻¹ < (4 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) h2
    linarith
  have hstep : ∀ u v : ℝ,
      polyContractionEnergy 1 a (u + 1) (v + 1) ≤
        (1 / 2 : ℝ) * polyContractionEnergy 1 a u v := by
    intro u v
    have hE : ∀ p q : ℝ, polyContractionEnergy 1 a p q = Real.exp (-(p + q)) * dist p q := by
      intro p q
      rw [polyContractionEnergy_apply, Finset.sum_range_succ, Finset.sum_range_one]
      simp [a]
    rw [hE, hE, dist_add_right]
    have hadd : -((u + 1) + (v + 1)) = -2 + -(u + v) := by ring
    rw [hadd, Real.exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_right hexp (mul_nonneg (Real.exp_pos _).le dist_nonneg)
  refine ⟨fun x ↦ x + 1, 1 / 2, 1, 1, a, continuous_id.add continuous_const,
    ⟨by norm_num, by norm_num, le_rfl, fun i _ x y ↦ ?_, fun x y n _ ↦ ?_⟩,
    ⟨1, le_rfl, le_rfl, fun x y ↦ by simp [a, Real.exp_pos]⟩, fun z hz ↦ ?_⟩
  · dsimp only [a]; split_ifs <;> positivity
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simpa only [iterate_succ_apply'] using
      hstep ((fun x : ℝ ↦ x + 1)^[k] x) ((fun x : ℝ ↦ x + 1)^[k] y)
  · linarith [hz.eq]

/-- `PaperLib.paPolyThreePointMap` is not a Dass–Gupta rational contraction for any parameters
$a, b \in \mathbb{R}$, since evaluating at $(1, 0)$ yields $d(T(1), T(0)) = 1$, $d(0, T(0)) = 0$,
and $d(1, 0) = 1$. -/
theorem not_isDassGuptaContraction_paPolyThreePointMap (a b : ℝ) :
    ¬ IsDassGuptaContraction a b paPolyThreePointMap := by
  rintro ⟨ha0, _, hab, hdist⟩
  let x₀ : BMetric.DiscreteMetric (Fin 3) := BMetric.DiscreteMetric.toDiscrete 0
  let x₁ : BMetric.DiscreteMetric (Fin 3) := BMetric.DiscreteMetric.toDiscrete 1
  have h10 : dist x₁ x₀ = 1 := by
    rw [BMetric.dist_discreteMetric, BMetric.discreteDist_of_ne (by decide)]
  have hT0 : paPolyThreePointMap x₀ = x₀ := by simp [x₀]
  have hT10 : dist (paPolyThreePointMap x₁) (paPolyThreePointMap x₀) = 1 := by
    rw [BMetric.dist_discreteMetric, BMetric.discreteDist_of_ne]
    simp [x₀, x₁]
  have hle := hdist x₁ x₀
  rw [hT10, hT0, dist_self, h10, mul_zero, zero_mul, zero_div, zero_add, mul_one] at hle
  linarith

/-- Separating witness: there exists a `Nontrivial` complete metric space and a continuous
path-averaged polynomial contraction on it that is not a Dass–Gupta rational contraction for any
parameters $a, b \in \mathbb{R}$. -/
theorem exists_isPAPolynomialContraction_not_isDassGuptaContraction :
    ∃ (X : Type) (m : MetricSpace X) (T : X → X),
      Nontrivial X ∧ @CompleteSpace X m.toUniformSpace ∧
        @Continuous X X m.toUniformSpace.toTopologicalSpace m.toUniformSpace.toTopologicalSpace T ∧
        @IsPAPolynomialContraction X m.toPseudoMetricSpace T ∧
        ∀ a b : ℝ, ¬ @IsDassGuptaContraction X m.toPseudoMetricSpace a b T :=
  ⟨BMetric.DiscreteMetric (Fin 3), inferInstance, paPolyThreePointMap, inferInstance,
    inferInstance, continuous_of_discreteTopology, isPAPolynomialContraction_paPolyThreePointMap,
    not_isDassGuptaContraction_paPolyThreePointMap⟩

/-- Reverse separating witness: there exists a `Nontrivial` complete metric space and a Dass–Gupta
rational contraction on it that is discontinuous, hence outside the continuous hypotheses of
`PaperLib.IsPAPolynomialContractionWith.paPolynomialFixedPoint`. -/
theorem exists_isDassGuptaContraction_not_continuous :
    ∃ (X : Type) (m : MetricSpace X) (T : X → X) (a b : ℝ),
      Nontrivial X ∧ @CompleteSpace X m.toUniformSpace ∧
        @IsDassGuptaContraction X m.toPseudoMetricSpace a b T ∧
        ¬ @Continuous X X m.toUniformSpace.toTopologicalSpace
            m.toUniformSpace.toTopologicalSpace T :=
  ⟨ℝ, inferInstance, dassGuptaDiscontinuousMap, 1 / 3, 1 / 2, inferInstance, inferInstance,
    isDassGuptaContraction_dassGuptaDiscontinuousMap, not_continuous_dassGuptaDiscontinuousMap⟩

end Witnesses

end PaperLib
