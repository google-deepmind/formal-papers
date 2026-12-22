module

public import PaperLib.Topology.BMetricSpace.Basic
public import PaperLib.Topology.MetricSpace.WeakMetric
public import PaperLib.Topology.UniformSpace.Premetric

import Mathlib.Tactic

/-!
# Quasi-Pseudometric Type Spaces, Metric Types, and Symmetrization

This module develops the foundational theory of quasi-pseudometric type spaces $(X, D)$ with a
uniform chain-sum constant $K > 0$, $T_0$-quasi-pseudometric type spaces, symmetric metric type
spaces, symmetrization bridges to $b$-metric spaces, and concrete separating witnesses:

1. **Chain sums (`PaperLib.QuasiUniformity.chainSum`)**: finite chain sums along intermediate
   lists $z_1, \dots, z_m$, concatenation splitting, nonnegativity, reversal duality under
   `QuasiUniformity.dualPremetric`, and upper bounds by `Metric.symmetrizeDist`.
2. **Quasi-pseudometric types (`PaperLib.QuasiUniformity.IsQuasiPseudometricType`)**: uniform
   chain-sum inequality $D(x, y) \le K \cdot \mathrm{chainSum}\;D\;x\;zs\;y$, one-step triangle
   inequality, monotonicity in $K$, vanishing collapse when $K < 1$, equivalence with
   `QuasiUniformity.IsQuasiPseudometric` at $K = 1$, duality invariance, and symmetrization.
3. **$T_0$-quasi-pseudometric types (`PaperLib.QuasiUniformity.IsT0QuasiPseudometricType`)**:
   $T_0$-separation ($D(x, y) = 0$ and $D(y, x) = 0 \implies x = y$), monotonicity in $K$, duality
   invariance, and embeddings from `Metric.IsWeakMetric` and `dist`.
4. **Metric types (`PaperLib.Metric.IsMetricType`) and symmetrization**: symmetric
   $T_0$-quasi-pseudometric types, axiom characterization, bridges to `BMetric.IsBMetric` (for
   $1 \le K$ and $\max K\;1$), equivalence with `QuasiUniformity.IsMetricDist` at $K = 1$, and
   symmetrization of `PaperLib.QuasiUniformity.IsT0QuasiPseudometricType`.
5. **Witnesses**: `Metric.asymmetricLinearWeakMetric` as an asymmetric $K = 1$
   $T_0$-quasi-pseudometric type, the three-point asymmetric $K = 2$ space
   `PaperLib.QuasiUniformity.threePointAsymDist` failing $K = 1$ and symmetry, and the
   zero-distance non-$T_0$ obstruction on nontrivial carriers.

## Main definitions

- `PaperLib.QuasiUniformity.chainSum`: finite chain sum along intermediate vertices.
- `PaperLib.QuasiUniformity.IsQuasiPseudometricType`: quasi-pseudometric type spaces with uniform
  chain-sum constant $K > 0$.
- `PaperLib.QuasiUniformity.IsT0QuasiPseudometricType`: $T_0$-separating quasi-pseudometric type
  spaces.
- `PaperLib.Metric.IsMetricType`: symmetric $T_0$-quasi-pseudometric type spaces.
- `PaperLib.QuasiUniformity.threePointAsymDist`: three-point $K = 2$ asymmetric witness failing
  $K = 1$ and symmetry.

## Main results

- `PaperLib.QuasiUniformity.chainSum_append`, `PaperLib.QuasiUniformity.chainSum_nonneg`,
  `PaperLib.QuasiUniformity.chainSum_dualPremetric_reverse`,
  `PaperLib.QuasiUniformity.chainSum_le_symmetrizeDist`,
  `PaperLib.QuasiUniformity.chainSum_dualPremetric_le_symmetrizeDist`.
- `PaperLib.QuasiUniformity.isQuasiPseudometricType_one_iff`,
  `PaperLib.QuasiUniformity.isQuasiPseudometricType_dualPremetric_iff`,
  `PaperLib.QuasiUniformity.IsQuasiPseudometricType.symmetrizeDist`.
- `PaperLib.QuasiUniformity.isT0QuasiPseudometricType_dualPremetric_iff`,
  `PaperLib.Metric.IsWeakMetric.isT0QuasiPseudometricType`,
  `PaperLib.QuasiUniformity.isT0QuasiPseudometricType_dist`.
- `PaperLib.Metric.isMetricType_iff_axioms`, `PaperLib.Metric.IsMetricType.isBMetric`,
  `PaperLib.Metric.IsMetricType.isBMetric_max_one`,
  `PaperLib.Metric.isMetricType_one_iff_isMetricDist`, `PaperLib.Metric.isMetricType_dist`,
  `PaperLib.QuasiUniformity.IsT0QuasiPseudometricType.isMetricType_symmetrizeDist`,
  `PaperLib.QuasiUniformity.IsT0QuasiPseudometricType.isBMetric_symmetrizeDist`,
  `PaperLib.QuasiUniformity.IsT0QuasiPseudometricType.isBMetric_max_one_symmetrizeDist`.
- `PaperLib.QuasiUniformity.isT0QuasiPseudometricType_one_asymmetricLinearWeakMetric`,
  `PaperLib.QuasiUniformity.isT0QuasiPseudometricType_two_threePointAsymDist`,
  `PaperLib.QuasiUniformity.not_isQuasiPseudometricType_one_threePointAsymDist`,
  `PaperLib.QuasiUniformity.not_symm_threePointAsymDist`,
  `PaperLib.QuasiUniformity.isQuasiPseudometricType_zero`,
  `PaperLib.QuasiUniformity.not_isT0QuasiPseudometricType_zero`.

## References

- M. A. Khamsi, *Remarks on Cone Metric Spaces and Fixed Point Theorems of Contractive Mappings*,
  Fixed Point Theory Appl. (2010), `doi:10.1155/2010/315398`.
- M. Jovanović, Z. Kadelburg, and S. Radenović, *Common Fixed Point Results in Metric-Type
  Spaces*, Fixed Point Theory Appl. (2010), `doi:10.1155/2010/978121`.
- E. F. Kazeem, C. A. Agyingi, and Y. U. Gaba, *On Quasi-Pseudometric Type Spaces*, Chinese J.
  Math. (2014), `doi:10.1155/2014/198685`.
- S. Czerwik, *Contraction mappings in b-metric spaces*, Acta Math. Inform. Univ. Ostraviensis
  (1993), `zbmath:0849.54036`.
- P. Fletcher and W. F. Lindgren, *Quasi-Uniform Spaces*, Marcel Dekker, New York, 1982,
  `ISBN:978-0-8247-1839-8`.
- W. Kirk and N. Shahzad, *Fixed Point Theory in Distance Spaces*, Springer International
  Publishing, 2014, `doi:10.1007/978-3-319-10927-5`, `ISBN:978-3-319-10926-8`.
* Yaé Ulrich Gaba, *$(C_\alpha,C_\beta)$-admissible functions in quasi-pseudometric type
  spaces*, arXiv:1505.04050 (2015) (source licensed under CC BY 3.0).
-/

public section

open _root_.QuasiUniformity

namespace PaperLib

namespace QuasiUniformity

/-! ### Finite Chain Sums -/

section ChainSum

variable {X : Type*}

/-- Finite chain sum $D(x, z_1) + D(z_1, z_2) + \dots + D(z_m, y)$ along intermediate points
$z_1, \dots, z_m \in X$, equal to $D(x, y)$ when the intermediate list is empty. -/
@[expose]
def chainSum (D : X → X → ℝ) (x : X) : List X → X → ℝ
  | [], y => D x y
  | z :: zs, y => D x z + chainSum D z zs y

/-- Definitional unfolding of `PaperLib.QuasiUniformity.chainSum`. -/
lemma chainSum_def (D : X → X → ℝ) (x : X) (zs : List X) (y : X) :
    chainSum D x zs y =
      match zs with
      | [] => D x y
      | z :: zs' => D x z + chainSum D z zs' y := by
  cases zs <;> rfl

/-- Chain sum over an empty intermediate list reduces to the direct value $D(x, y)$. -/
@[simp, grind =]
lemma chainSum_nil (D : X → X → ℝ) (x y : X) : chainSum D x [] y = D x y := rfl

/-- Recursive step for `PaperLib.QuasiUniformity.chainSum` on a cons list. -/
@[simp, grind =]
lemma chainSum_cons (D : X → X → ℝ) (x z : X) (zs : List X) (y : X) :
    chainSum D x (z :: zs) y = D x z + chainSum D z zs y := rfl

/-- Chain sum over a single intermediate vertex $z$ equals $D(x, z) + D(z, y)$. -/
lemma chainSum_singleton (D : X → X → ℝ) (x z y : X) :
    chainSum D x [z] y = D x z + D z y := rfl

/-- Splitting identity for `PaperLib.QuasiUniformity.chainSum` at a junction vertex $z$:
`chainSum D x (zs₁ ++ z :: zs₂) y = chainSum D x zs₁ z + chainSum D z zs₂ y`. -/
theorem chainSum_append (D : X → X → ℝ) (x : X) (zs₁ : List X) (z : X) (zs₂ : List X) (y : X) :
    chainSum D x (zs₁ ++ z :: zs₂) y = chainSum D x zs₁ z + chainSum D z zs₂ y := by
  induction zs₁ generalizing x with
  | nil => simp
  | cons w ws ih =>
    simp only [List.cons_append, chainSum_cons, ih w]
    ring

/-- Every chain sum of a nonnegative binary function is nonnegative. -/
theorem chainSum_nonneg {D : X → X → ℝ} (hD : ∀ a b : X, 0 ≤ D a b) (x : X) (zs : List X)
    (y : X) : 0 ≤ chainSum D x zs y := by
  induction zs generalizing x with
  | nil => exact hD x y
  | cons z zs ih => exact add_nonneg (hD x z) (ih z)

/-- Pointwise dominance $D_1 \le D_2$ lifts to chain sums. -/
theorem chainSum_le_of_le {D₁ D₂ : X → X → ℝ} (hD : ∀ a b : X, D₁ a b ≤ D₂ a b) (x : X)
    (zs : List X) (y : X) : chainSum D₁ x zs y ≤ chainSum D₂ x zs y := by
  induction zs generalizing x with
  | nil => exact hD x y
  | cons z zs ih => exact add_le_add (hD x z) (ih z)

/-- Reversing endpoints and the intermediate list swaps a chain sum with that of
`QuasiUniformity.dualPremetric`. -/
theorem chainSum_dualPremetric_reverse (D : X → X → ℝ) (x : X) (zs : List X) (y : X) :
    chainSum (dualPremetric D) x zs y = chainSum D y zs.reverse x := by
  induction zs generalizing x with
  | nil => simp [dualPremetric_apply]
  | cons z zs ih =>
    rw [chainSum_cons, dualPremetric_apply, ih z, List.reverse_cons, chainSum_append,
      chainSum_nil]
    ring

/-- Chain sums of $D$ are bounded above by chain sums of `Metric.symmetrizeDist D`. -/
theorem chainSum_le_symmetrizeDist (D : X → X → ℝ) (x : X) (zs : List X) (y : X) :
    chainSum D x zs y ≤ chainSum (_root_.Metric.symmetrizeDist D) x zs y :=
  chainSum_le_of_le (_root_.Metric.le_symmetrizeDist_left D) x zs y

/-- Chain sums of `QuasiUniformity.dualPremetric D` are bounded above by chain sums of
`Metric.symmetrizeDist D`. -/
theorem chainSum_dualPremetric_le_symmetrizeDist (D : X → X → ℝ) (x : X) (zs : List X) (y : X) :
    chainSum (dualPremetric D) x zs y ≤ chainSum (_root_.Metric.symmetrizeDist D) x zs y :=
  chainSum_le_of_le (fun a b ↦ by
    rw [dualPremetric_apply]
    exact _root_.Metric.le_symmetrizeDist_right D a b) x zs y

end ChainSum

/-! ### Quasi-Pseudometric Type Spaces -/

section QuasiPseudometricType

variable {X : Type*}

/-- A binary function $D : X \to X \to \mathbb{R}$ is a *quasi-pseudometric type* with constant
$K$ if $K > 0$, $D$ is a premetric, and $D(x, y) \le K \cdot \mathrm{chainSum}\;D\;x\;zs\;y$ for
all $x, y \in X$ and every finite list $zs$ in $X$. -/
@[expose]
def IsQuasiPseudometricType (K : ℝ) (D : X → X → ℝ) : Prop :=
  0 < K ∧ IsPremetric D ∧ ∀ x y : X, ∀ zs : List X, D x y ≤ K * chainSum D x zs y

/-- Definitional unfolding of `PaperLib.QuasiUniformity.IsQuasiPseudometricType`. -/
lemma isQuasiPseudometricType_def (K : ℝ) (D : X → X → ℝ) :
    IsQuasiPseudometricType K D =
      (0 < K ∧ IsPremetric D ∧ ∀ x y : X, ∀ zs : List X, D x y ≤ K * chainSum D x zs y) := rfl

/-- Unfolding characterization of `PaperLib.QuasiUniformity.IsQuasiPseudometricType`. -/
@[grind =]
lemma isQuasiPseudometricType_iff {K : ℝ} {D : X → X → ℝ} :
    IsQuasiPseudometricType K D ↔
      0 < K ∧ IsPremetric D ∧ ∀ x y : X, ∀ zs : List X, D x y ≤ K * chainSum D x zs y := Iff.rfl

/-- The multiplicative constant $K$ of a quasi-pseudometric type is strictly positive. -/
lemma IsQuasiPseudometricType.pos {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) : 0 < K := hD.1

/-- Every quasi-pseudometric type is a premetric. -/
lemma IsQuasiPseudometricType.isPremetric {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) : IsPremetric D := hD.2.1

/-- Every quasi-pseudometric type takes nonnegative values. -/
lemma IsQuasiPseudometricType.nonneg {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) (x y : X) : 0 ≤ D x y := hD.isPremetric.nonneg x y

/-- Self-distance vanishes in any quasi-pseudometric type space. -/
lemma IsQuasiPseudometricType.self {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) (x : X) : D x x = 0 := hD.isPremetric.self x

/-- Uniform chain-sum bound $D(x, y) \le K \cdot \mathrm{chainSum}\;D\;x\;zs\;y$. -/
lemma IsQuasiPseudometricType.chain_le {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) (x y : X) (zs : List X) :
    D x y ≤ K * chainSum D x zs y := hD.2.2 x y zs

/-- One-step relaxed triangle inequality $D(x, y) \le K (D(x, z) + D(z, y))$ with intermediate
vertex $z$. -/
lemma IsQuasiPseudometricType.triangle {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) (x y z : X) : D x y ≤ K * (D x z + D z y) := by
  simpa only [chainSum_cons, chainSum_nil] using hD.chain_le x y [z]

/-- Monotonicity in the constant: if $D$ is a quasi-pseudometric type with constant $K$ and
$K \le K'$, then $D$ is also a quasi-pseudometric type with constant $K'$. -/
theorem IsQuasiPseudometricType.mono_const {K K' : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) (hKK' : K ≤ K') : IsQuasiPseudometricType K' D := by
  refine ⟨hD.pos.trans_le hKK', hD.isPremetric, fun x y zs ↦ ?_⟩
  exact (hD.chain_le x y zs).trans
    (mul_le_mul_of_nonneg_right hKK' (chainSum_nonneg hD.nonneg x zs y))

/-- If a quasi-pseudometric type has constant $K < 1$, then it vanishes identically. -/
theorem IsQuasiPseudometricType.eq_zero_of_lt_one {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) (hK : K < 1) (x y : X) : D x y = 0 := by
  have hle : D x y ≤ K * D x y := by simpa only [chainSum_nil] using hD.chain_le x y []
  have hnonneg : 0 ≤ D x y := hD.nonneg x y
  by_contra hne
  have hpos : 0 < D x y := lt_of_le_of_ne hnonneg (Ne.symm hne)
  have hlt : K * D x y < 1 * D x y := mul_lt_mul_of_pos_right hK hpos
  linarith

/-- Any quasi-pseudometric type attaining at least one strictly positive value satisfies
$1 \le K$. -/
theorem IsQuasiPseudometricType.one_le_of_exists_pos {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) (hpos : ∃ x y : X, 0 < D x y) : 1 ≤ K := by
  by_contra hlt
  push Not at hlt
  rcases hpos with ⟨x, y, hxy⟩
  linarith [hD.eq_zero_of_lt_one hlt x y]

/-- Every quasi-pseudometric type with constant $K = 1$ is a `QuasiUniformity.IsQuasiPseudometric`.
-/
theorem IsQuasiPseudometricType.isQuasiPseudometric {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType 1 D) : IsQuasiPseudometric D :=
  isQuasiPseudometric_iff.mpr ⟨hD.isPremetric, fun x y z ↦ by
    simpa only [one_mul] using hD.triangle x z y⟩

/-- A function $D$ is a quasi-pseudometric type with constant $K = 1$ if and only if it is a
`QuasiUniformity.IsQuasiPseudometric`. -/
theorem isQuasiPseudometricType_one_iff {D : X → X → ℝ} :
    IsQuasiPseudometricType 1 D ↔ IsQuasiPseudometric D := by
  refine ⟨IsQuasiPseudometricType.isQuasiPseudometric, fun hD ↦ ⟨zero_lt_one, hD.isPremetric, ?_⟩⟩
  intro x y zs
  rw [one_mul]
  induction zs generalizing x with
  | nil => simp
  | cons z zs ih =>
    rw [chainSum_cons]
    exact (hD.triangle x z y).trans (add_le_add le_rfl (ih z))

/-- On any pseudometric space $X$, `dist` is a quasi-pseudometric type with constant $1$. -/
theorem isQuasiPseudometricType_dist [PseudoMetricSpace X] :
    IsQuasiPseudometricType 1 (dist : X → X → ℝ) :=
  isQuasiPseudometricType_one_iff.mpr (isQuasiPseudometric_dist X)

/-- The dual premetric `QuasiUniformity.dualPremetric D` of a quasi-pseudometric type with
constant $K$ is again a quasi-pseudometric type with constant $K$. -/
theorem IsQuasiPseudometricType.dualPremetric {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) : IsQuasiPseudometricType K (dualPremetric D) := by
  refine ⟨hD.pos, isPremetric_dualPremetric_iff.mpr hD.isPremetric, fun x y zs ↦ ?_⟩
  rw [dualPremetric_apply, chainSum_dualPremetric_reverse]
  exact hD.chain_le y x zs.reverse

/-- `QuasiUniformity.dualPremetric D` is a quasi-pseudometric type with constant $K$ if and only if
$D$ is. -/
theorem isQuasiPseudometricType_dualPremetric_iff {K : ℝ} {D : X → X → ℝ} :
    IsQuasiPseudometricType K (dualPremetric D) ↔ IsQuasiPseudometricType K D :=
  ⟨fun h ↦ by simpa only [dualPremetric_dualPremetric] using h.dualPremetric,
    IsQuasiPseudometricType.dualPremetric⟩

/-- Symmetrization `Metric.symmetrizeDist D` of a quasi-pseudometric type with constant $K$ is
again a quasi-pseudometric type with constant $K$. -/
theorem IsQuasiPseudometricType.symmetrizeDist {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) :
    IsQuasiPseudometricType K (_root_.Metric.symmetrizeDist D) := by
  refine ⟨hD.pos, isPremetric_iff.mpr ⟨fun x y ↦ ?_, fun x ↦ ?_⟩, fun x y zs ↦ ?_⟩
  · exact (hD.nonneg x y).trans (_root_.Metric.le_symmetrizeDist_left D x y)
  · simp [_root_.Metric.symmetrizeDist_apply, hD.self x]
  · rw [_root_.Metric.symmetrizeDist_apply]
    refine max_le ?_ ?_
    · exact (hD.chain_le x y zs).trans
        (mul_le_mul_of_nonneg_left (chainSum_le_symmetrizeDist D x zs y) hD.pos.le)
    · calc
        D y x ≤ K * chainSum D y zs.reverse x := hD.chain_le y x zs.reverse
        _ = K * chainSum (_root_.QuasiUniformity.dualPremetric D) x zs y := by
          rw [chainSum_dualPremetric_reverse]
        _ ≤ K * chainSum (_root_.Metric.symmetrizeDist D) x zs y :=
          mul_le_mul_of_nonneg_left (chainSum_dualPremetric_le_symmetrizeDist D x zs y) hD.pos.le

end QuasiPseudometricType

/-! ### $T_0$-Quasi-Pseudometric Type Spaces -/

section T0QuasiPseudometricType

variable {X : Type*}

/-- A binary function $D : X \to X \to \mathbb{R}$ is a *$T_0$-quasi-pseudometric type* with
constant $K$ if it is a quasi-pseudometric type with constant $K$ satisfying $T_0$-separation:
$D(x, y) = 0$ and $D(y, x) = 0$ imply $x = y$. -/
@[expose]
def IsT0QuasiPseudometricType (K : ℝ) (D : X → X → ℝ) : Prop :=
  IsQuasiPseudometricType K D ∧ ∀ ⦃x y : X⦄, D x y = 0 → D y x = 0 → x = y

/-- Definitional unfolding of `PaperLib.QuasiUniformity.IsT0QuasiPseudometricType`. -/
lemma isT0QuasiPseudometricType_def (K : ℝ) (D : X → X → ℝ) :
    IsT0QuasiPseudometricType K D =
      (IsQuasiPseudometricType K D ∧ ∀ ⦃x y : X⦄, D x y = 0 → D y x = 0 → x = y) := rfl

/-- Unfolding characterization of `PaperLib.QuasiUniformity.IsT0QuasiPseudometricType`. -/
@[grind =]
lemma isT0QuasiPseudometricType_iff {K : ℝ} {D : X → X → ℝ} :
    IsT0QuasiPseudometricType K D ↔
      IsQuasiPseudometricType K D ∧ ∀ ⦃x y : X⦄, D x y = 0 → D y x = 0 → x = y := Iff.rfl

/-- Every $T_0$-quasi-pseudometric type is a quasi-pseudometric type. -/
lemma IsT0QuasiPseudometricType.isQuasiPseudometricType {K : ℝ} {D : X → X → ℝ}
    (hD : IsT0QuasiPseudometricType K D) : IsQuasiPseudometricType K D := hD.1

/-- The multiplicative constant $K$ of a $T_0$-quasi-pseudometric type is strictly positive. -/
lemma IsT0QuasiPseudometricType.pos {K : ℝ} {D : X → X → ℝ}
    (hD : IsT0QuasiPseudometricType K D) : 0 < K := hD.isQuasiPseudometricType.pos

/-- Every $T_0$-quasi-pseudometric type is a premetric. -/
lemma IsT0QuasiPseudometricType.isPremetric {K : ℝ} {D : X → X → ℝ}
    (hD : IsT0QuasiPseudometricType K D) : IsPremetric D := hD.isQuasiPseudometricType.isPremetric

/-- Every $T_0$-quasi-pseudometric type takes nonnegative values. -/
lemma IsT0QuasiPseudometricType.nonneg {K : ℝ} {D : X → X → ℝ}
    (hD : IsT0QuasiPseudometricType K D) (x y : X) : 0 ≤ D x y :=
  hD.isQuasiPseudometricType.nonneg x y

/-- Self-distance vanishes in any $T_0$-quasi-pseudometric type space. -/
lemma IsT0QuasiPseudometricType.self {K : ℝ} {D : X → X → ℝ}
    (hD : IsT0QuasiPseudometricType K D) (x : X) : D x x = 0 := hD.isQuasiPseudometricType.self x

/-- Uniform chain-sum bound for a $T_0$-quasi-pseudometric type. -/
lemma IsT0QuasiPseudometricType.chain_le {K : ℝ} {D : X → X → ℝ}
    (hD : IsT0QuasiPseudometricType K D) (x y : X) (zs : List X) :
    D x y ≤ K * chainSum D x zs y := hD.isQuasiPseudometricType.chain_le x y zs

/-- One-step relaxed triangle inequality for a $T_0$-quasi-pseudometric type with intermediate
vertex $z$. -/
lemma IsT0QuasiPseudometricType.triangle {K : ℝ} {D : X → X → ℝ}
    (hD : IsT0QuasiPseudometricType K D) (x y z : X) : D x y ≤ K * (D x z + D z y) :=
  hD.isQuasiPseudometricType.triangle x y z

/-- $T_0$-separation: $D(x, y) = 0$ and $D(y, x) = 0$ imply $x = y$. -/
lemma IsT0QuasiPseudometricType.eq_of_eq_zero {K : ℝ} {D : X → X → ℝ}
    (hD : IsT0QuasiPseudometricType K D) {x y : X} (hxy : D x y = 0) (hyx : D y x = 0) :
    x = y := hD.2 hxy hyx

/-- Bidirectional zero-distance equivalence in a $T_0$-quasi-pseudometric type space. -/
lemma IsT0QuasiPseudometricType.eq_zero_and_eq_zero_iff {K : ℝ} {D : X → X → ℝ}
    (hD : IsT0QuasiPseudometricType K D) {x y : X} : D x y = 0 ∧ D y x = 0 ↔ x = y :=
  ⟨fun ⟨hxy, hyx⟩ ↦ hD.eq_of_eq_zero hxy hyx, fun h ↦ h ▸ ⟨hD.self x, hD.self x⟩⟩

/-- On any nontrivial carrier, a $T_0$-quasi-pseudometric type has constant $1 \le K$. -/
theorem IsT0QuasiPseudometricType.one_le [Nontrivial X] {K : ℝ} {D : X → X → ℝ}
    (hD : IsT0QuasiPseudometricType K D) : 1 ≤ K := by
  rcases exists_pair_ne X with ⟨x, y, hxy⟩
  refine hD.isQuasiPseudometricType.one_le_of_exists_pos ?_
  by_contra hno
  push Not at hno
  have h1 : D x y = 0 := le_antisymm (hno x y) (hD.nonneg x y)
  have h2 : D y x = 0 := le_antisymm (hno y x) (hD.nonneg y x)
  exact hxy (hD.eq_of_eq_zero h1 h2)

/-- A quasi-pseudometric type satisfying the biconditional point-separation property
$D(x, y) = 0 \iff x = y$ is a $T_0$-quasi-pseudometric type. -/
theorem IsT0QuasiPseudometricType.of_eq_zero_iff {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) (hzero : ∀ x y : X, D x y = 0 ↔ x = y) :
    IsT0QuasiPseudometricType K D :=
  ⟨hD, fun _ _ h _ ↦ (hzero _ _).mp h⟩

/-- Monotonicity in the constant for `PaperLib.QuasiUniformity.IsT0QuasiPseudometricType`. -/
theorem IsT0QuasiPseudometricType.mono_const {K K' : ℝ} {D : X → X → ℝ}
    (hD : IsT0QuasiPseudometricType K D) (hKK' : K ≤ K') : IsT0QuasiPseudometricType K' D :=
  ⟨hD.isQuasiPseudometricType.mono_const hKK', fun _ _ ↦ hD.eq_of_eq_zero⟩

/-- Duality preserves `PaperLib.QuasiUniformity.IsT0QuasiPseudometricType`. -/
theorem IsT0QuasiPseudometricType.dualPremetric {K : ℝ} {D : X → X → ℝ}
    (hD : IsT0QuasiPseudometricType K D) : IsT0QuasiPseudometricType K (dualPremetric D) :=
  ⟨hD.isQuasiPseudometricType.dualPremetric, fun _ _ hxy hyx ↦ by
    rw [dualPremetric_apply] at hxy hyx
    exact hD.eq_of_eq_zero hyx hxy⟩

/-- `QuasiUniformity.dualPremetric D` is a $T_0$-quasi-pseudometric type with constant $K$ if and
only if $D$ is. -/
theorem isT0QuasiPseudometricType_dualPremetric_iff {K : ℝ} {D : X → X → ℝ} :
    IsT0QuasiPseudometricType K (dualPremetric D) ↔ IsT0QuasiPseudometricType K D :=
  ⟨fun h ↦ by simpa only [dualPremetric_dualPremetric] using h.dualPremetric,
    IsT0QuasiPseudometricType.dualPremetric⟩

end T0QuasiPseudometricType

end QuasiUniformity

namespace Metric

section WeakMetricBridge

variable {X : Type*}

/-- Every weak metric is a $T_0$-quasi-pseudometric type with constant $K = 1$. -/
theorem IsWeakMetric.isT0QuasiPseudometricType {δ : X → X → ℝ}
    (hδ : _root_.Metric.IsWeakMetric δ) :
    QuasiUniformity.IsT0QuasiPseudometricType 1 δ :=
  QuasiUniformity.IsT0QuasiPseudometricType.of_eq_zero_iff
    (QuasiUniformity.isQuasiPseudometricType_one_iff.mpr hδ.isQuasiPseudometric)
    (fun _ _ ↦ hδ.eq_zero_iff)

/-- Every weak metric is a $T_0$-quasi-pseudometric type for any constant $K \ge 1$. -/
theorem IsWeakMetric.isT0QuasiPseudometricType_of_one_le {K : ℝ} {δ : X → X → ℝ}
    (hδ : _root_.Metric.IsWeakMetric δ) (hK : 1 ≤ K) :
    QuasiUniformity.IsT0QuasiPseudometricType K δ :=
  (IsWeakMetric.isT0QuasiPseudometricType hδ).mono_const hK

end WeakMetricBridge

end Metric

namespace QuasiUniformity

open _root_.QuasiUniformity

section T0QuasiPseudometricTypeDist

variable {X : Type*}

/-- On any metric space $X$, `dist` is a $T_0$-quasi-pseudometric type with constant $1$. -/
theorem isT0QuasiPseudometricType_dist [MetricSpace X] :
    IsT0QuasiPseudometricType 1 (dist : X → X → ℝ) :=
  PaperLib.Metric.IsWeakMetric.isT0QuasiPseudometricType (_root_.Metric.isWeakMetric_dist X)

end T0QuasiPseudometricTypeDist

end QuasiUniformity

/-! ### Metric Types and Symmetrization -/

namespace Metric

section MetricType

variable {X : Type*}

/-- A binary function $d : X \to X \to \mathbb{R}$ is a *metric type* with constant $K$ if it is
a symmetric $T_0$-quasi-pseudometric type with constant $K$. -/
@[expose]
def IsMetricType (K : ℝ) (d : X → X → ℝ) : Prop :=
  QuasiUniformity.IsT0QuasiPseudometricType K d ∧ ∀ x y : X, d x y = d y x

/-- Definitional unfolding of `PaperLib.Metric.IsMetricType`. -/
lemma isMetricType_def (K : ℝ) (d : X → X → ℝ) :
    IsMetricType K d =
      (QuasiUniformity.IsT0QuasiPseudometricType K d ∧ ∀ x y : X, d x y = d y x) := rfl

/-- Unfolding characterization of `PaperLib.Metric.IsMetricType`. -/
@[grind =]
lemma isMetricType_iff {K : ℝ} {d : X → X → ℝ} :
    IsMetricType K d ↔
      QuasiUniformity.IsT0QuasiPseudometricType K d ∧ ∀ x y : X, d x y = d y x := Iff.rfl

/-- Every metric type is a $T_0$-quasi-pseudometric type. -/
lemma IsMetricType.isT0QuasiPseudometricType {K : ℝ} {d : X → X → ℝ} (hd : IsMetricType K d) :
    QuasiUniformity.IsT0QuasiPseudometricType K d := hd.1

/-- Every metric type is a quasi-pseudometric type. -/
lemma IsMetricType.isQuasiPseudometricType {K : ℝ} {d : X → X → ℝ} (hd : IsMetricType K d) :
    QuasiUniformity.IsQuasiPseudometricType K d :=
  hd.isT0QuasiPseudometricType.isQuasiPseudometricType

/-- The multiplicative constant $K$ of a metric type is strictly positive. -/
lemma IsMetricType.pos {K : ℝ} {d : X → X → ℝ} (hd : IsMetricType K d) : 0 < K :=
  hd.isT0QuasiPseudometricType.pos

/-- Every metric type takes nonnegative values. -/
lemma IsMetricType.nonneg {K : ℝ} {d : X → X → ℝ} (hd : IsMetricType K d) (x y : X) : 0 ≤ d x y :=
  hd.isT0QuasiPseudometricType.nonneg x y

/-- Self-distance vanishes in any metric type space. -/
lemma IsMetricType.self {K : ℝ} {d : X → X → ℝ} (hd : IsMetricType K d) (x : X) : d x x = 0 :=
  hd.isT0QuasiPseudometricType.self x

/-- Symmetry of a metric type. -/
lemma IsMetricType.symm {K : ℝ} {d : X → X → ℝ} (hd : IsMetricType K d) (x y : X) :
    d x y = d y x := hd.2 x y

/-- Uniform chain-sum bound for a metric type. -/
lemma IsMetricType.chain_le {K : ℝ} {d : X → X → ℝ} (hd : IsMetricType K d) (x y : X)
    (zs : List X) : d x y ≤ K * QuasiUniformity.chainSum d x zs y :=
  hd.isT0QuasiPseudometricType.chain_le x y zs

/-- One-step relaxed triangle inequality for a metric type with intermediate vertex $z$. -/
lemma IsMetricType.triangle {K : ℝ} {d : X → X → ℝ} (hd : IsMetricType K d) (x y z : X) :
    d x y ≤ K * (d x z + d z y) := hd.isT0QuasiPseudometricType.triangle x y z

/-- Point separation $d(x, y) = 0 \implies x = y$ in a metric type space. -/
lemma IsMetricType.eq_of_eq_zero {K : ℝ} {d : X → X → ℝ} (hd : IsMetricType K d) {x y : X}
    (hxy : d x y = 0) : x = y :=
  hd.isT0QuasiPseudometricType.eq_of_eq_zero hxy ((hd.symm y x).trans hxy)

/-- A metric type vanishes if and only if its arguments coincide. -/
lemma IsMetricType.eq_zero_iff {K : ℝ} {d : X → X → ℝ} (hd : IsMetricType K d) {x y : X} :
    d x y = 0 ↔ x = y :=
  ⟨hd.eq_of_eq_zero, fun h ↦ h ▸ hd.self x⟩

/-- Distinct points in a metric type space have strictly positive distance. -/
lemma IsMetricType.pos_of_ne {K : ℝ} {d : X → X → ℝ} (hd : IsMetricType K d) {x y : X}
    (hxy : x ≠ y) : 0 < d x y :=
  lt_of_le_of_ne (hd.nonneg x y) (Ne.symm (mt hd.eq_zero_iff.mp hxy))

/-- On any nontrivial carrier, a metric type has constant $1 \le K$. -/
theorem IsMetricType.one_le [Nontrivial X] {K : ℝ} {d : X → X → ℝ} (hd : IsMetricType K d) :
    1 ≤ K := hd.isT0QuasiPseudometricType.one_le

/-- Expanded axiom characterization of `PaperLib.Metric.IsMetricType`. -/
theorem isMetricType_iff_axioms {K : ℝ} {d : X → X → ℝ} :
    IsMetricType K d ↔
      0 < K ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
        (∀ x y, d x y = d y x) ∧
        ∀ x y : X, ∀ zs : List X, d x y ≤ K * QuasiUniformity.chainSum d x zs y := by
  refine ⟨fun hd ↦ ⟨hd.pos, hd.nonneg, fun _ _ ↦ hd.eq_zero_iff, hd.symm, hd.chain_le⟩,
    fun ⟨hK, hnonneg, hzero, hsymm, hchain⟩ ↦ ?_⟩
  refine ⟨QuasiUniformity.IsT0QuasiPseudometricType.of_eq_zero_iff
    ⟨hK, _root_.QuasiUniformity.isPremetric_iff.mpr ⟨hnonneg, fun x ↦ (hzero x x).mpr rfl⟩,
      hchain⟩ hzero, hsymm⟩

/-- Monotonicity in the constant for `PaperLib.Metric.IsMetricType`. -/
theorem IsMetricType.mono_const {K K' : ℝ} {d : X → X → ℝ} (hd : IsMetricType K d)
    (hKK' : K ≤ K') : IsMetricType K' d :=
  ⟨hd.isT0QuasiPseudometricType.mono_const hKK', hd.symm⟩

/-- Every metric type with constant $K \ge 1$ is a `BMetric.IsBMetric` with constant $K$. -/
theorem IsMetricType.isBMetric {K : ℝ} {d : X → X → ℝ} (hd : IsMetricType K d) (hK : 1 ≤ K) :
    BMetric.IsBMetric K d :=
  BMetric.isBMetric_iff.mpr ⟨hK, hd.nonneg, fun _ _ ↦ hd.eq_zero_iff, hd.symm, hd.triangle⟩

/-- Every metric type with constant $K > 0$ is a `BMetric.IsBMetric` with constant $\max(K, 1)$.
-/
theorem IsMetricType.isBMetric_max_one {K : ℝ} {d : X → X → ℝ} (hd : IsMetricType K d) :
    BMetric.IsBMetric (max K 1) d :=
  (hd.mono_const (le_max_left K 1)).isBMetric (le_max_right K 1)

/-- A binary function is a metric type with constant $1$ if and only if it is a
`QuasiUniformity.IsMetricDist`. -/
theorem isMetricType_one_iff_isMetricDist {d : X → X → ℝ} :
    IsMetricType 1 d ↔ _root_.QuasiUniformity.IsMetricDist d := by
  rw [isMetricType_iff, QuasiUniformity.isT0QuasiPseudometricType_iff,
    QuasiUniformity.isQuasiPseudometricType_one_iff,
    _root_.QuasiUniformity.isMetricDist_iff_isWeakMetric_and_symm,
    _root_.Metric.isWeakMetric_iff]
  refine ⟨fun ⟨⟨hq, hsep⟩, hsymm⟩ ↦ ⟨⟨hq, fun x y h ↦ hsep h ((hsymm y x).trans h)⟩, hsymm⟩,
    fun ⟨⟨hq, hsep⟩, hsymm⟩ ↦ ⟨⟨hq, fun x y h _ ↦ hsep h⟩, hsymm⟩⟩

/-- On any metric space $X$, `dist` is a metric type with constant $1$. -/
theorem isMetricType_dist [MetricSpace X] : IsMetricType 1 (dist : X → X → ℝ) :=
  isMetricType_one_iff_isMetricDist.mpr (_root_.QuasiUniformity.isMetricDist_dist X)

end MetricType

end Metric

namespace QuasiUniformity

open _root_.QuasiUniformity

section SymmetrizationBridges

variable {X : Type*}

/-- Symmetrization of a $T_0$-quasi-pseudometric type with constant $K$ is a
`PaperLib.Metric.IsMetricType` with the same constant $K$. -/
theorem IsT0QuasiPseudometricType.isMetricType_symmetrizeDist {K : ℝ} {D : X → X → ℝ}
    (hD : IsT0QuasiPseudometricType K D) :
    PaperLib.Metric.IsMetricType K (_root_.Metric.symmetrizeDist D) := by
  refine ⟨⟨hD.isQuasiPseudometricType.symmetrizeDist, fun x y hxy _ ↦ ?_⟩,
    _root_.Metric.symmetrizeDist_comm D⟩
  have h1 : D x y = 0 :=
    le_antisymm ((_root_.Metric.le_symmetrizeDist_left D x y).trans_eq hxy) (hD.nonneg x y)
  have h2 : D y x = 0 :=
    le_antisymm ((_root_.Metric.le_symmetrizeDist_right D x y).trans_eq hxy) (hD.nonneg y x)
  exact hD.eq_of_eq_zero h1 h2

/-- Symmetrization of a $T_0$-quasi-pseudometric type with constant $K \ge 1$ is a
`BMetric.IsBMetric` with constant $K$. -/
theorem IsT0QuasiPseudometricType.isBMetric_symmetrizeDist {K : ℝ} {D : X → X → ℝ}
    (hD : IsT0QuasiPseudometricType K D) (hK : 1 ≤ K) :
    BMetric.IsBMetric K (_root_.Metric.symmetrizeDist D) :=
  hD.isMetricType_symmetrizeDist.isBMetric hK

/-- Symmetrization of any $T_0$-quasi-pseudometric type with constant $K > 0$ is a
`BMetric.IsBMetric` with constant $\max(K, 1)$. -/
theorem IsT0QuasiPseudometricType.isBMetric_max_one_symmetrizeDist {K : ℝ} {D : X → X → ℝ}
    (hD : IsT0QuasiPseudometricType K D) :
    BMetric.IsBMetric (max K 1) (_root_.Metric.symmetrizeDist D) :=
  hD.isMetricType_symmetrizeDist.isBMetric_max_one

end SymmetrizationBridges

/-! ### Concrete Positive and Separating Witnesses -/

section Witnesses

/-- Positive asymmetric $K = 1$ witness: `Metric.asymmetricLinearWeakMetric` on $\mathbb{R}$ is
a $T_0$-quasi-pseudometric type with constant $1$. -/
theorem isT0QuasiPseudometricType_one_asymmetricLinearWeakMetric :
    IsT0QuasiPseudometricType 1 _root_.Metric.asymmetricLinearWeakMetric :=
  PaperLib.Metric.IsWeakMetric.isT0QuasiPseudometricType
    _root_.Metric.isWeakMetric_asymmetricLinearWeakMetric

/-- Three-point asymmetric distance on `Fin 3` with diagonal $0$, $(0,1) \mapsto 1$,
$(1,2) \mapsto 1$, $(0,2) \mapsto 3$, and $(1,0), (2,1), (2,0) \mapsto 2$. -/
@[expose]
def threePointAsymDist (x y : Fin 3) : ℝ :=
  match x.val, y.val with
  | 0, 1 => 1
  | 1, 2 => 1
  | 0, 2 => 3
  | 1, 0 => 2
  | 2, 1 => 2
  | 2, 0 => 2
  | _, _ => 0

/-- Definitional unfolding of `PaperLib.QuasiUniformity.threePointAsymDist`. -/
lemma threePointAsymDist_def (x y : Fin 3) :
    threePointAsymDist x y =
      match x.val, y.val with
      | 0, 1 => 1
      | 1, 2 => 1
      | 0, 2 => 3
      | 1, 0 => 2
      | 2, 1 => 2
      | 2, 0 => 2
      | _, _ => 0 := rfl

/-- Evaluation formula for `PaperLib.QuasiUniformity.threePointAsymDist`. -/
@[grind =]
lemma threePointAsymDist_apply (x y : Fin 3) :
    threePointAsymDist x y =
      match x.val, y.val with
      | 0, 1 => 1
      | 1, 2 => 1
      | 0, 2 => 3
      | 1, 0 => 2
      | 2, 1 => 2
      | 2, 0 => 2
      | _, _ => 0 := rfl

private lemma threePointAsymDist_nonneg (x y : Fin 3) : 0 ≤ threePointAsymDist x y := by
  fin_cases x <;> fin_cases y <;> norm_num [threePointAsymDist_apply]

private lemma threePointAsymDist_self (x : Fin 3) : threePointAsymDist x x = 0 := by
  fin_cases x <;> norm_num [threePointAsymDist_apply]

private lemma one_le_threePointAsymDist_of_ne {x y : Fin 3} (hxy : x ≠ y) :
    1 ≤ threePointAsymDist x y := by
  fin_cases x <;> fin_cases y <;> simp_all [threePointAsymDist_apply]

private lemma threePointAsymDist_le_two_of_ne {x y : Fin 3} (h : (x, y) ≠ (0, 2)) :
    threePointAsymDist x y ≤ 2 := by
  fin_cases x <;> fin_cases y <;> simp_all [threePointAsymDist_apply]

private lemma one_le_chainSum_threePointAsymDist {x y : Fin 3} (hxy : x ≠ y) :
    ∀ zs : List (Fin 3), 1 ≤ chainSum threePointAsymDist x zs y := by
  intro zs
  induction zs generalizing x with
  | nil => simpa only [chainSum_nil] using one_le_threePointAsymDist_of_ne hxy
  | cons z zs ih =>
    rw [chainSum_cons]
    by_cases hxz : x = z
    · subst hxz
      linarith [threePointAsymDist_nonneg x x, ih hxy]
    · linarith [one_le_threePointAsymDist_of_ne hxz,
        chainSum_nonneg threePointAsymDist_nonneg z zs y]

private lemma two_le_chainSum_threePointAsymDist_zero_two :
    ∀ zs : List (Fin 3), 2 ≤ chainSum threePointAsymDist 0 zs 2 := by
  intro zs
  induction zs with
  | nil => norm_num [chainSum_nil, threePointAsymDist_apply]
  | cons z zs ih =>
    rw [chainSum_cons]
    have hz : z = 0 ∨ z = 1 ∨ z = 2 := by fin_cases z <;> simp
    rcases hz with rfl | rfl | rfl
    · have h00 : threePointAsymDist 0 0 = 0 := threePointAsymDist_self 0
      linarith
    · have h01 : threePointAsymDist 0 1 = 1 := by norm_num [threePointAsymDist_apply]
      have h12 : (1 : Fin 3) ≠ 2 := by decide
      linarith [one_le_chainSum_threePointAsymDist h12 zs]
    · have h02 : threePointAsymDist 0 2 = 3 := by norm_num [threePointAsymDist_apply]
      linarith [chainSum_nonneg threePointAsymDist_nonneg 2 zs 2]

/-- Positive witness: `PaperLib.QuasiUniformity.threePointAsymDist` is a $T_0$-quasi-pseudometric
type on `Fin 3` with constant $K = 2$. -/
theorem isT0QuasiPseudometricType_two_threePointAsymDist :
    IsT0QuasiPseudometricType 2 threePointAsymDist := by
  refine ⟨⟨by norm_num, isPremetric_iff.mpr ⟨threePointAsymDist_nonneg, threePointAsymDist_self⟩,
    fun x y zs ↦ ?_⟩, fun x y hxy _ ↦ ?_⟩
  · by_cases hxy : x = y
    · subst hxy
      rw [threePointAsymDist_self]
      exact mul_nonneg (by norm_num) (chainSum_nonneg threePointAsymDist_nonneg x zs x)
    · by_cases h02 : (x, y) = (0, 2)
      · rcases Prod.mk.inj h02 with ⟨rfl, rfl⟩
        have hval : threePointAsymDist 0 2 = 3 := by norm_num [threePointAsymDist_apply]
        linarith [two_le_chainSum_threePointAsymDist_zero_two zs]
      · linarith [threePointAsymDist_le_two_of_ne h02,
          one_le_chainSum_threePointAsymDist hxy zs]
  · by_contra hne
    linarith [one_le_threePointAsymDist_of_ne hne]

/-- Separating witness: `PaperLib.QuasiUniformity.threePointAsymDist` is not a quasi-pseudometric
type with constant $K = 1$, witnessed by the chain $0 \to 1 \to 2$. -/
theorem not_isQuasiPseudometricType_one_threePointAsymDist :
    ¬ IsQuasiPseudometricType 1 threePointAsymDist := by
  intro h
  have htri := h.triangle 0 2 1
  norm_num [threePointAsymDist_apply] at htri

/-- Asymmetry witness: `PaperLib.QuasiUniformity.threePointAsymDist` fails symmetry. -/
theorem not_symm_threePointAsymDist :
    ¬ ∀ x y : Fin 3, threePointAsymDist x y = threePointAsymDist y x := by
  intro hsymm
  have h01 := hsymm 0 1
  norm_num [threePointAsymDist_apply] at h01

/-- `PaperLib.QuasiUniformity.threePointAsymDist` is not a `PaperLib.Metric.IsMetricType` for any
constant $K$. -/
theorem not_isMetricType_threePointAsymDist (K : ℝ) :
    ¬ PaperLib.Metric.IsMetricType K threePointAsymDist :=
  fun h ↦ not_symm_threePointAsymDist h.symm

/-- Positive degeneracy witness: the identically zero function on any type $X$ is a
quasi-pseudometric type for every constant $K > 0$. -/
theorem isQuasiPseudometricType_zero {X : Type*} {K : ℝ} (hK : 0 < K) :
    IsQuasiPseudometricType K (fun _ _ : X ↦ (0 : ℝ)) := by
  refine ⟨hK, isPremetric_iff.mpr ⟨fun _ _ ↦ le_rfl, fun _ ↦ rfl⟩, fun x y zs ↦ ?_⟩
  have hsum : chainSum (fun _ _ : X ↦ (0 : ℝ)) x zs y = 0 := by
    induction zs generalizing x with
    | nil => simp
    | cons z zs ih => simp [ih z]
  simp [hsum]

/-- Non-$T_0$ obstruction: on any nontrivial type $X$, the identically zero function is not a
$T_0$-quasi-pseudometric type for any constant $K \in \mathbb{R}$. -/
theorem not_isT0QuasiPseudometricType_zero {X : Type*} [Nontrivial X] (K : ℝ) :
    ¬ IsT0QuasiPseudometricType K (fun _ _ : X ↦ (0 : ℝ)) := by
  intro h
  rcases exists_pair_ne X with ⟨x, y, hxy⟩
  exact hxy (h.eq_of_eq_zero rfl rfl)

end Witnesses

end QuasiUniformity

end PaperLib
