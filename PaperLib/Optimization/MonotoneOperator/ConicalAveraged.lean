/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Optimization.MonotoneOperator.KroneckerProduct
public import PaperLib.Optimization.MonotoneOperator.QuasiNonexpansive
public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import Mathlib.Algebra.Order.Star.Real

import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Conically Averaged Operators, Resolvent Continuity, Opial Sequences, and Parametric Demiclosedness

This module develops Hilbert-space and inner-product-space theory for conically $\eta$-averaged
operators, resolvent continuity, Opial sequences, and parametric demiclosedness, all proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Conically $\eta$-averaged operators** (`MonotoneOperator.IsConicallyAveraged`):
   equivalence with affine combinations $(1 - \eta)\mathrm{Id} + \eta N$ for $1$-Lipschitz maps $N$
   with arbitrary $\eta > 0$, bridges from $\alpha$-averaged, firmly nonexpansive, and
   nonexpansive operators, strong quasi-nonexpansiveness with parameter $(1 - \eta)/\eta$, weak
   demiclosedness at zero, Lipschitz modulus $\max\{1, 2\eta - 1\}$, and the relaxed one-step
   descent inequality for $(1 - \lambda) z + \lambda T(z)$.
2. **Resolvent relocation, joint continuity, and Kronecker pseudoinverse projections**:
   the resolvent scaling-relocation identity $J_{\delta A}((\delta/\gamma) x +
   (1 - \delta/\gamma) J_{\gamma A}(x)) = J_{\gamma A}(x)$, joint continuity of
   $(x, \gamma) \mapsto J_{\gamma A}(x)$ on $H \times (0, \infty)$, spectral operator-norm bounds
   for `kroneckerActCLM`, and the orthogonal range-projection identity
   $(M \otimes \mathrm{Id}_H)(M^\dagger \otimes \mathrm{Id}_H)\mathbf{y} =
   (\mathbf{y}_i - \frac{1}{n}\sum_j \mathbf{y}_j)_{i}$ when $\ker(M^\top) = \mathbb{R}\mathbf{1}$.
3. **Opial sequences** (`MonotoneOperator.IsOpialSeq`):
   boundedness, uniqueness of weak cluster points in $C$, weak convergence to a point in $C$ iff
   all weak cluster points lie in $C$, and the approximate-anchor Opial criterion.
4. **Parametric demiclosedness** (`MonotoneOperator.IsParametricallyDemiclosed`):
   Browder's parametric demiclosedness principle for continuous families of $1$-Lipschitz maps on
   weakly sequentially closed sets, its extension to conically $\eta(p)$-averaged families, and a
   sequential cluster-point variant without continuity of $\eta$.
5. **Non-vacuity and sharpness witnesses**: separation examples distinguishing conically averaged
   operators ($\eta > 1$) from nonexpansive and $\alpha$-averaged operators, and Opial sequences
   from Fejér monotone sequences.

## Main definitions

- `MonotoneOperator.IsConicallyAveraged`: conical $\eta$-averagedness predicate for $\eta > 0$ on
  seminormed additive commutative groups.
- `MonotoneOperator.IsOpialSeq`: Opial sequence predicate asserting convergence of
  $\|z_k - c\|$ for every $c \in C$.
- `MonotoneOperator.IsParametricallyDemiclosed`: parametric demiclosedness of an operator family
  $G : E \to P \to E$ on $D \times \mathcal{P}$.

## Main results

- `MonotoneOperator.isConicallyAveraged_def`, `MonotoneOperator.isConicallyAveraged_iff`,
  `LipschitzWith.isConicallyAveraged_one`, `MonotoneOperator.IsConicallyAveraged.mono`,
  `MonotoneOperator.IsConicallyAveraged.isStronglyQuasiNonexpansive`,
  `MonotoneOperator.isConicallyAveraged_iff_exists_nonexpansive`,
  `MonotoneOperator.IsConicallyAveraged.lipschitzWith`,
  `MonotoneOperator.IsConicallyAveraged.isWeaklyDemiclosedAtZero`,
  `MonotoneOperator.IsConicallyAveraged.norm_one_sub_smul_add_smul_sub_sq_le`,
  `IsAveraged.isConicallyAveraged`, `IsFirmlyNonexpansive.isConicallyAveraged_half`: algebraic,
  Lipschitz, demiclosedness, and relaxed-descent API for conically averaged operators.
- `MonotoneOperator.IsMaximalMonotone.resolvent_relocate`,
  `MonotoneOperator.IsMaximalMonotone.continuousOn_resolvent`: resolvent relocation and joint
  continuity on $H \times (0, \infty)$.
- `MonotoneOperator.opNorm_kroneckerActCLM_le_spectral`,
  `MonotoneOperator.mul_pinv_eq_one_sub_mean_of_ker_transpose_eq_span`,
  `MonotoneOperator.kroneckerActLp_mul_pinv_eq_sub_mean`: spectral norm lifting and Kronecker
  Moore–Penrose mean-subtraction identities.
- `MonotoneOperator.isOpialSeq_def`, `MonotoneOperator.isOpialSeq_iff`,
  `MonotoneOperator.IsOpialSeq.isBounded_range`, `MonotoneOperator.isOpialSeq_of_tendsto_approx`,
  `Metric.IsFejerMonotone.isOpialSeq`,
  `MonotoneOperator.IsOpialSeq.eq_of_tendsto_subseq_toWeakSpace`,
  `MonotoneOperator.IsOpialSeq.tendsto_toWeakSpace_iff_cluster`: boundedness, cluster-point
  uniqueness, weak convergence, and approximate-anchor Opial characterizations.
- `MonotoneOperator.isParametricallyDemiclosed_def`,
  `MonotoneOperator.isParametricallyDemiclosed_iff`,
  `MonotoneOperator.isParametricallyDemiclosed_id_sub_of_lipschitzWith_one`,
  `MonotoneOperator.isParametricallyDemiclosed_id_sub_of_isConicallyAveraged`,
  `MonotoneOperator.isFixedPt_of_tendsto_toWeakSpace_of_isConicallyAveraged`: parametric Browder
  demiclosedness principles and fixed-point limit extraction.
- `MonotoneOperator.isConicallyAveraged_neg_id`,
  `MonotoneOperator.isConicallyAveraged_neg_two_smul_id`,
  `MonotoneOperator.not_lipschitzWith_one_neg_two_smul_id`,
  `MonotoneOperator.not_isConicallyAveraged_two_smul_id`,
  `MonotoneOperator.exists_isConicallyAveraged_witness`,
  `MonotoneOperator.exists_nontrivial_isOpialSeq_and_not_isFejerMonotone`: separation witnesses.

## References

- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, Cham, 2017, `doi:10.1007/978-3-319-48311-5`.
- H. H. Bauschke, W. M. Moursi, and X. Wang, *Generalized monotone operators and their averaged
  resolvents*, Math. Program. **189** (2021), 55–74, `doi:10.1007/s10107-020-01500-6`.
- A. Cegielski, *Iterative Methods for Fixed Point Problems in Hilbert Spaces*, Springer-Verlag,
  Berlin, 2012, `doi:10.1007/978-3-642-30901-4`.
- Z. Opial, *Weak convergence of the sequence of successive approximations for nonexpansive
  mappings*, Bull. Amer. Math. Soc. **73** (1967), 591–597, `doi:10.1090/s0002-9904-1967-11761-0`.
- F. E. Browder, *Nonlinear operators and nonlinear equations of evolution in Banach spaces*,
  Proc. Sympos. Pure Math. **18** (1976), Part 2, Amer. Math. Soc., Providence, RI.
* Felipe Atenas, Minh N. Dao, Matthew K. Tam, *Variable Stepsize Distributed Forward-Backward
  Splitting Methods as Relocated Fixed-Point Iterations*, arXiv:2601.15531 (2026) (source
  licensed under CC BY 4.0).

## Tags

monotone operator, conically averaged operator, resolvent continuity, Kronecker product,
Opial sequence, parametric demiclosedness
-/

public section

open Bornology Filter Set Topology
open scoped InnerProductSpace Matrix NNReal

namespace MonotoneOperator

/-! ### Conically Averaged Operators -/

section ConicalDef

variable {E : Type*} [SeminormedAddCommGroup E]

/-- An operator $T : E \to E$ on a real seminormed additive commutative group is
*conically $\eta$-averaged* for $\eta > 0$ if
$\|T(x) - T(y)\|^2 + \frac{1 - \eta}{\eta} \|(x - T(x)) - (y - T(y))\|^2 \le \|x - y\|^2$
for all $x, y \in E$. Unlike `IsAveraged`, $\eta$ may exceed $1$. -/
@[expose]
def IsConicallyAveraged (η : ℝ) (T : E → E) : Prop :=
  0 < η ∧
    ∀ x y : E, ‖T x - T y‖ ^ 2 + ((1 - η) / η) * ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2

/-- Definitional equality for `MonotoneOperator.IsConicallyAveraged`. -/
theorem isConicallyAveraged_def (η : ℝ) (T : E → E) :
    IsConicallyAveraged η T =
      (0 < η ∧ ∀ x y : E,
        ‖T x - T y‖ ^ 2 + ((1 - η) / η) * ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2) :=
  rfl

/-- Characterization of `MonotoneOperator.IsConicallyAveraged`. -/
@[simp, grind =]
theorem isConicallyAveraged_iff {η : ℝ} {T : E → E} :
    IsConicallyAveraged η T ↔
      0 < η ∧ ∀ x y : E,
        ‖T x - T y‖ ^ 2 + ((1 - η) / η) * ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 :=
  Iff.rfl

end ConicalDef

end MonotoneOperator

namespace LipschitzWith

open MonotoneOperator

/-- Every $1$-Lipschitz operator is conically $1$-averaged. -/
theorem isConicallyAveraged_one {E : Type*} [SeminormedAddCommGroup E] {T : E → E}
    (hT : LipschitzWith 1 T) : IsConicallyAveraged 1 T := by
  refine ⟨zero_lt_one, fun x y ↦ ?_⟩
  rw [sub_self, zero_div, zero_mul, add_zero, ← dist_eq_norm, ← dist_eq_norm]
  have hd : dist (T x) (T y) ≤ dist x y := by simpa using hT.dist_le_mul x y
  exact pow_le_pow_left₀ dist_nonneg hd 2

end LipschitzWith

namespace MonotoneOperator

section ConicalDef

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Monotonicity of conical averagedness in the parameter $\eta > 0$: if $0 < \eta \le \eta'$ and
$T$ is conically $\eta$-averaged, then $T$ is conically $\eta'$-averaged. -/
theorem IsConicallyAveraged.mono {η η' : ℝ} {T : E → E}
    (hT : IsConicallyAveraged η T) (hη : η ≤ η') :
    IsConicallyAveraged η' T := by
  have hη' : 0 < η' := lt_of_lt_of_le hT.1 hη
  refine ⟨hη', fun x y ↦ ?_⟩
  have hcoef : (1 - η') / η' ≤ (1 - η) / η := by
    rw [sub_div, div_self hη'.ne', sub_div, div_self hT.1.ne']
    linarith [one_div_le_one_div_of_le hT.1 hη]
  have hmul : ((1 - η') / η') * ‖(x - T x) - (y - T y)‖ ^ 2 ≤
      ((1 - η) / η) * ‖(x - T x) - (y - T y)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
  linarith [hT.2 x y]

/-- Every conically $\eta$-averaged operator is $\frac{1 - \eta}{\eta}$-strongly
quasi-nonexpansive. -/
theorem IsConicallyAveraged.isStronglyQuasiNonexpansive {η : ℝ} {T : E → E}
    (hT : IsConicallyAveraged η T) :
    IsStronglyQuasiNonexpansive ((1 - η) / η) T := by
  intro x y hy
  have h := hT.2 x y
  rwa [Function.mem_fixedPoints_iff.mp hy, sub_self, sub_zero] at h

end ConicalDef

section ConicalInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma conicallyAveraged_quad_identity {η : ℝ} (hη : η ≠ 0) (x y u v : E) :
    ‖((1 - η) • x + η • u) - ((1 - η) • y + η • v)‖ ^ 2 +
        ((1 - η) / η) * ‖(x - ((1 - η) • x + η • u)) - (y - ((1 - η) • y + η • v))‖ ^ 2 -
        ‖x - y‖ ^ 2 =
      η * (‖u - v‖ ^ 2 - ‖x - y‖ ^ 2) := by
  have h1 : ((1 - η) • x + η • u) - ((1 - η) • y + η • v) =
      (1 - η) • (x - y) + η • (u - v) := by
    module
  have h2 : (x - ((1 - η) • x + η • u)) - (y - ((1 - η) • y + η • v)) =
      η • ((x - y) - (u - v)) := by
    module
  rw [h1, h2, norm_one_sub_smul_add_smul_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hterm : ((1 - η) / η) * (η ^ 2 * ‖x - y - (u - v)‖ ^ 2) =
      (1 - η) * η * ‖x - y - (u - v)‖ ^ 2 := by
    rw [← mul_assoc, div_eq_mul_inv, sq, mul_assoc (1 - η), ← mul_assoc η⁻¹,
      inv_mul_cancel₀ hη, one_mul]
  rw [hterm]
  ring

private lemma norm_conicalRescale_sub_le {η : ℝ} {T : E → E}
    (hT : IsConicallyAveraged η T) (x y : E) :
    ‖η⁻¹ • (T x - (1 - η) • x) - η⁻¹ • (T y - (1 - η) • y)‖ ≤ ‖x - y‖ := by
  have hη : 0 < η := hT.1
  let N : E → E := fun z ↦ η⁻¹ • (T z - (1 - η) • z)
  have hTN : ∀ z : E, T z = (1 - η) • z + η • N z := fun z ↦ by
    dsimp only [N]
    rw [smul_inv_smul₀ hη.ne', add_sub_cancel]
  have hid := conicallyAveraged_quad_identity hη.ne' x y (N x) (N y)
  simp_rw [← hTN] at hid
  have hle : η * (‖N x - N y‖ ^ 2 - ‖x - y‖ ^ 2) ≤ 0 := by linarith [hT.2 x y]
  have hsq : ‖N x - N y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by nlinarith
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs

/-- **Representation theorem for conically averaged operators**: $T$ is conically $\eta$-averaged
if and only if $\eta > 0$ and $T = (1 - \eta)\mathrm{Id} + \eta N$ for a $1$-Lipschitz operator
$N : E \to E$. -/
theorem isConicallyAveraged_iff_exists_nonexpansive {η : ℝ} {T : E → E} :
    IsConicallyAveraged η T ↔
      0 < η ∧ ∃ N : E → E, LipschitzWith 1 N ∧ ∀ x : E, T x = (1 - η) • x + η • N x := by
  refine ⟨fun hT ↦ ?_, ?_⟩
  · refine ⟨hT.1, fun x ↦ η⁻¹ • (T x - (1 - η) • x),
      LipschitzWith.of_dist_le_mul fun x y ↦ ?_, fun x ↦ ?_⟩
    · simp only [NNReal.coe_one, one_mul, dist_eq_norm]
      exact norm_conicalRescale_sub_le hT x y
    · rw [smul_inv_smul₀ hT.1.ne', add_sub_cancel]
  · rintro ⟨hη, N, hN, hTN⟩
    refine ⟨hη, fun x y ↦ ?_⟩
    have hid := conicallyAveraged_quad_identity hη.ne' x y (N x) (N y)
    simp_rw [← hTN] at hid
    have hN_le : ‖N x - N y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      have hd : ‖N x - N y‖ ≤ ‖x - y‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm]
        simpa only [NNReal.coe_one, one_mul] using hN.dist_le_mul x y
      exact pow_le_pow_left₀ (norm_nonneg _) hd 2
    nlinarith

/-- Every conically $\eta$-averaged operator is Lipschitz continuous with constant
$\max\{1, 2\eta - 1\}$. -/
theorem IsConicallyAveraged.lipschitzWith {η : ℝ} {T : E → E}
    (hT : IsConicallyAveraged η T) :
    LipschitzWith (Real.toNNReal (max 1 (2 * η - 1))) T := by
  obtain ⟨hη, N, hN, hTN⟩ := isConicallyAveraged_iff_exists_nonexpansive.mp hT
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hmax_nn : 0 ≤ max 1 (2 * η - 1) := le_max_of_le_left zero_le_one
  rw [Real.coe_toNNReal _ hmax_nn, dist_eq_norm, dist_eq_norm, hTN x, hTN y]
  have hsub : ((1 - η) • x + η • N x) - ((1 - η) • y + η • N y) =
      (1 - η) • (x - y) + η • (N x - N y) := by
    module
  have hN_le : ‖N x - N y‖ ≤ ‖x - y‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    simpa only [NNReal.coe_one, one_mul] using hN.dist_le_mul x y
  have hcoef : |1 - η| + η = max 1 (2 * η - 1) := by
    rcases le_or_gt η 1 with h1 | h1
    · rw [abs_of_nonneg (sub_nonneg.mpr h1), max_eq_left (by linarith)]
      ring
    · rw [abs_of_neg (sub_neg.mpr h1), max_eq_right (by linarith)]
      ring
  calc ‖((1 - η) • x + η • N x) - ((1 - η) • y + η • N y)‖
      = ‖(1 - η) • (x - y) + η • (N x - N y)‖ := by rw [hsub]
    _ ≤ ‖(1 - η) • (x - y)‖ + ‖η • (N x - N y)‖ := norm_add_le _ _
    _ = |1 - η| * ‖x - y‖ + η * ‖N x - N y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hη.le]
    _ ≤ |1 - η| * ‖x - y‖ + η * ‖x - y‖ :=
        add_le_add_right (mul_le_mul_of_nonneg_left hN_le hη.le) _
    _ = (|1 - η| + η) * ‖x - y‖ := by ring
    _ = max 1 (2 * η - 1) * ‖x - y‖ := by rw [hcoef]

/-- Every conically $\eta$-averaged operator on a real inner product space is weakly demiclosed at
zero. -/
theorem IsConicallyAveraged.isWeaklyDemiclosedAtZero {η : ℝ} {T : E → E}
    (hT : IsConicallyAveraged η T) :
    IsWeaklyDemiclosedAtZero T := by
  obtain ⟨hη, N, hN, hTN⟩ := isConicallyAveraged_iff_exists_nonexpansive.mp hT
  intro x xStar hx hres
  have hresN : Tendsto (fun k ↦ x k - N (x k)) atTop (𝓝 0) := by
    have hrew : (fun k ↦ x k - N (x k)) = fun k ↦ η⁻¹ • (x k - T (x k)) := by
      ext k
      rw [hTN (x k), show x k - ((1 - η) • x k + η • N (x k)) = η • (x k - N (x k)) by module,
        inv_smul_smul₀ hη.ne']
    rw [hrew]
    simpa only [smul_zero] using hres.const_smul η⁻¹
  have hfixN : xStar - N xStar = 0 := browder_demiclosed hN hx hresN
  rw [Function.mem_fixedPoints_iff, hTN xStar]
  have hN_eq : N xStar = xStar := (sub_eq_zero.mp hfixN).symm
  rw [hN_eq, ← add_smul, sub_add_cancel, one_smul]

/-- **One-step relaxed descent inequality for conically averaged operators**: if $T$ is conically
$\eta$-averaged, $c \in \mathrm{Fix}(T)$, and $\lambda \ge 0$, then
$\|(1 - \lambda) z + \lambda T(z) - c\|^2 \le
\|z - c\|^2 - \lambda \frac{1 - \eta \lambda}{\eta} \|z - T(z)\|^2$. -/
theorem IsConicallyAveraged.norm_one_sub_smul_add_smul_sub_sq_le {η : ℝ} {T : E → E}
    (hT : IsConicallyAveraged η T) (z : E) {c : E} (hc : c ∈ Function.fixedPoints T)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ‖((1 - lam) • z + lam • T z) - c‖ ^ 2 ≤
      ‖z - c‖ ^ 2 - lam * ((1 - η * lam) / η) * ‖z - T z‖ ^ 2 := by
  have hsub : ((1 - lam) • z + lam • T z) - c = (1 - lam) • (z - c) + lam • (T z - c) := by
    module
  have hdiff : (z - c) - (T z - c) = z - T z := by abel
  have hsqne := hT.isStronglyQuasiNonexpansive z c hc
  have hmul : lam * (‖T z - c‖ ^ 2 + ((1 - η) / η) * ‖z - T z‖ ^ 2) ≤ lam * ‖z - c‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hsqne hlam
  rw [hsub, norm_one_sub_smul_add_smul_sq, hdiff]
  have hcoef : lam * ((1 - η) / η) + lam * (1 - lam) = lam * ((1 - η * lam) / η) := by
    field_simp [hT.1.ne']
    ring
  nlinarith [hcoef]

end ConicalInnerProduct

end MonotoneOperator

section AveragedConicalBridges

open MonotoneOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace IsAveraged

/-- Every $\alpha$-averaged operator ($\alpha \in (0, 1)$) is conically $\alpha$-averaged. -/
theorem isConicallyAveraged {α : ℝ} {T : E → E} (hT : IsAveraged α T) :
    IsConicallyAveraged α T :=
  ⟨hT.1.1, hT.norm_sub_sq_add_div_le⟩

end IsAveraged

namespace IsFirmlyNonexpansive

/-- Every firmly nonexpansive operator is conically $(1/2)$-averaged. -/
theorem isConicallyAveraged_half {T : E → E} (hT : IsFirmlyNonexpansive T) :
    IsConicallyAveraged (1 / 2 : ℝ) T :=
  (isFirmlyNonexpansive_iff_isAveraged_one_half.mp hT).isConicallyAveraged

end IsFirmlyNonexpansive

end AveragedConicalBridges

namespace MonotoneOperator

/-! ### Resolvent Relocation, Joint Continuity, and Kronecker Pseudoinverse Projections -/

section ResolventAndKronecker

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Resolvent relocation identity**: for a maximally monotone operator $A$ on a real Hilbert
space and $\delta, \gamma > 0$,
$J_{\delta A}\bigl(\frac{\delta}{\gamma} x + (1 - \frac{\delta}{\gamma}) J_{\gamma A}(x)\bigr) =
J_{\gamma A}(x)$. -/
theorem IsMaximalMonotone.resolvent_relocate {A : H → Set H} (hA : IsMaximalMonotone A)
    {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (x : H) :
    resolvent A δ ((δ / γ) • x + (1 - δ / γ) • resolvent A γ x) = resolvent A γ x := by
  symm
  rw [hA.eq_resolvent_iff_mem hδ]
  have hmem := hA.sub_resolvent_mem hγ x
  have heq : δ⁻¹ • (((δ / γ) • x + (1 - δ / γ) • resolvent A γ x) - resolvent A γ x) =
      γ⁻¹ • (x - resolvent A γ x) := by
    have hinner : ((δ / γ) • x + (1 - δ / γ) • resolvent A γ x) - resolvent A γ x =
        (δ / γ) • (x - resolvent A γ x) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [hinner, smul_smul]
    congr 1
    field_simp [hδ.ne', hγ.ne']
  rwa [heq]

/-- **Joint continuity of the resolvent** $(x, \gamma) \mapsto J_{\gamma A}(x)$ on
$H \times (0, \infty)$ for any maximally monotone operator $A$ on a real Hilbert space. -/
theorem IsMaximalMonotone.continuousOn_resolvent {A : H → Set H} (hA : IsMaximalMonotone A) :
    ContinuousOn (fun p : H × ℝ ↦ resolvent A p.2 p.1) (Set.univ ×ˢ Set.Ioi 0) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨x₀, γ₀⟩ ⟨-, hγ₀ : 0 < γ₀⟩ ε hε
  -- Step 1: Choose `δ < min(δ₁, δ₂)` controlling spatial displacement and `|γ - γ₀|`.
  let M : ℝ := ‖x₀ - resolvent A γ₀ x₀‖
  have hM : 0 ≤ M := norm_nonneg _
  let δ₁ : ℝ := min (γ₀ / 2) (ε / 2)
  let δ₂ : ℝ := min (γ₀ / 2) (ε * γ₀ / (2 * (M + 1)))
  have hδ₁ : 0 < δ₁ := lt_min (half_pos hγ₀) (half_pos hε)
  have hδ₂ : 0 < δ₂ := lt_min (half_pos hγ₀) (div_pos (mul_pos hε hγ₀) (by positivity))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  rintro ⟨x, γ⟩ ⟨-, hγ : 0 < γ⟩ hdist
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have hx_lt : ‖x - x₀‖ < ε / 2 := by
    rw [← dist_eq_norm]
    exact lt_of_lt_of_le (lt_of_lt_of_le hdist.1 (min_le_left _ _)) (min_le_right _ _)
  have hγ_lt : |γ - γ₀| < ε * γ₀ / (2 * (M + 1)) := by
    rw [← Real.dist_eq]
    exact lt_of_lt_of_le (lt_of_lt_of_le hdist.2 (min_le_right _ _)) (min_le_right _ _)
  -- Step 2: Bound `‖J_{γ A}(x) - J_{γ A}(x₀)‖` by nonexpansiveness and relocate `J_{γ₀ A}(x₀)`.
  have hlip := (hA.isFirmlyNonexpansive_resolvent hγ).lipschitzWith_one
  have h1 : ‖resolvent A γ x - resolvent A γ x₀‖ ≤ ‖x - x₀‖ := by
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using hlip.dist_le_mul x x₀
  have hreloc : resolvent A γ₀ x₀ =
      resolvent A γ ((γ / γ₀) • x₀ + (1 - γ / γ₀) • resolvent A γ₀ x₀) :=
    (hA.resolvent_relocate hγ hγ₀ x₀).symm
  have h2 : ‖resolvent A γ x₀ - resolvent A γ₀ x₀‖ ≤ |1 - γ / γ₀| * M := by
    rw [hreloc]
    have hd : ‖resolvent A γ x₀ -
        resolvent A γ ((γ / γ₀) • x₀ + (1 - γ / γ₀) • resolvent A γ₀ x₀)‖ ≤
        ‖x₀ - ((γ / γ₀) • x₀ + (1 - γ / γ₀) • resolvent A γ₀ x₀)‖ := by
      simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using hlip.dist_le_mul x₀ _
    refine hd.trans_eq ?_
    have hvec : x₀ - ((γ / γ₀) • x₀ + (1 - γ / γ₀) • resolvent A γ₀ x₀) =
        (1 - γ / γ₀) • (x₀ - resolvent A γ₀ x₀) := by
      module
    rw [hvec, norm_smul, Real.norm_eq_abs]
  -- Step 3: Combine both resolvent error bounds via the triangle inequality.
  have h2_lt : |1 - γ / γ₀| * M < ε / 2 := by
    have heq_abs : |1 - γ / γ₀| = |γ - γ₀| / γ₀ := by
      rw [show (1 : ℝ) - γ / γ₀ = -(γ - γ₀) / γ₀ by field_simp [hγ₀.ne']; ring,
        abs_div, abs_neg, abs_of_pos hγ₀]
    rw [heq_abs]
    calc (|γ - γ₀| / γ₀) * M
        ≤ (|γ - γ₀| / γ₀) * (M + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (abs_nonneg _) hγ₀.le)
      _ < ((ε * γ₀ / (2 * (M + 1))) / γ₀) * (M + 1) :=
          mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hγ_lt hγ₀) (by positivity)
      _ = ε / 2 := by field_simp [hγ₀.ne', (show (0 : ℝ) < M + 1 by positivity).ne']
  rw [dist_eq_norm]
  calc ‖resolvent A γ x - resolvent A γ₀ x₀‖
      ≤ ‖resolvent A γ x - resolvent A γ x₀‖ + ‖resolvent A γ x₀ - resolvent A γ₀ x₀‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖x - x₀‖ + |1 - γ / γ₀| * M := add_le_add h1 h2
    _ < ε / 2 + ε / 2 := add_lt_add hx_lt h2_lt
    _ = ε := add_halves ε

end ResolventAndKronecker

section KroneckerSpectralAndPinv

variable {ι κ H : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma posSemidef_opNorm_sq_smul_one_sub_transpose_mul [DecidableEq κ] (A : Matrix ι κ ℝ) :
    ((‖kroneckerActCLM (H := ℝ) A‖ ^ 2) • (1 : Matrix κ κ ℝ) - Aᵀ * A).PosSemidef := by
  have hsymm : ((‖kroneckerActCLM (H := ℝ) A‖ ^ 2) • (1 : Matrix κ κ ℝ) - Aᵀ * A).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul, star_trivial, eq_comm, mul_comm]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hsymm, fun x ↦ ?_⟩
  let xLp : PiLp 2 (fun _ : κ ↦ ℝ) := WithLp.toLp 2 x
  have hnorm := (kroneckerActCLM (H := ℝ) A).le_opNorm xLp
  have hsq : ‖kroneckerActCLM (H := ℝ) A xLp‖ ^ 2 ≤
      (‖kroneckerActCLM (H := ℝ) A‖ * ‖xLp‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hL : ‖kroneckerActCLM (H := ℝ) A xLp‖ ^ 2 = x ⬝ᵥ ((Aᵀ * A) *ᵥ x) := by
    rw [kroneckerActCLM_apply, PiLp.norm_sq_eq_of_L2]
    have hgram := kroneckerQuadForm_transpose_mul_self (H := ℝ) A x
    rw [kroneckerQuadForm_eq_sum_sum] at hgram
    calc ∑ i : ι, ‖kroneckerActLp A xLp i‖ ^ 2
        = ∑ i : ι, ‖kroneckerAct A x i‖ ^ 2 := rfl
      _ = ∑ i : κ, ∑ j : κ, (Aᵀ * A) i j * ⟪x j, x i⟫_ℝ := hgram.symm
      _ = x ⬝ᵥ ((Aᵀ * A) *ᵥ x) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, RCLike.inner_apply, conj_trivial]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hR : (‖kroneckerActCLM (H := ℝ) A‖ * ‖xLp‖) ^ 2 =
      x ⬝ᵥ (((‖kroneckerActCLM (H := ℝ) A‖ ^ 2) • (1 : Matrix κ κ ℝ)) *ᵥ x) := by
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul, dotProduct]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp only [Real.norm_eq_abs, sq, abs_mul_abs_self]
    rfl
  have hstar : star x = x := funext fun _ ↦ rfl
  rw [hstar, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
  linarith

/-- The operator norm of `kroneckerActCLM (H := H) A` on any real inner product space $H$ is
bounded above by the spectral norm `‖kroneckerActCLM (H := ℝ) A‖` of the matrix $A$. -/
theorem opNorm_kroneckerActCLM_le_spectral (A : Matrix ι κ ℝ) :
    ‖kroneckerActCLM (H := H) A‖ ≤ ‖kroneckerActCLM (H := ℝ) A‖ := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  have hpsd := kroneckerQuadForm_nonneg_of_posSemidef (H := H)
    (posSemidef_opNorm_sq_smul_one_sub_transpose_mul A) (WithLp.ofLp x)
  rw [kroneckerQuadForm_sub_matrix, kroneckerQuadForm_smul_matrix, kroneckerQuadForm_one,
    kroneckerQuadForm_transpose_mul_self, sub_nonneg] at hpsd
  have hL : ‖kroneckerActCLM (H := H) A x‖ ^ 2 =
      ∑ k : ι, ‖kroneckerAct A (WithLp.ofLp x) k‖ ^ 2 := by
    rw [kroneckerActCLM_apply, PiLp.norm_sq_eq_of_L2]
    rfl
  have hR : (‖kroneckerActCLM (H := ℝ) A‖ * ‖x‖) ^ 2 =
      ‖kroneckerActCLM (H := ℝ) A‖ ^ 2 * ∑ j : κ, ‖WithLp.ofLp x j‖ ^ 2 := by
    rw [mul_pow, PiLp.norm_sq_eq_of_L2]
  have hsq : ‖kroneckerActCLM (H := H) A x‖ ^ 2 ≤ (‖kroneckerActCLM (H := ℝ) A‖ * ‖x‖) ^ 2 := by
    linarith
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private lemma col_sum_eq_zero_of_ker_transpose_eq_span {n m : ℕ}
    {M : Matrix (Fin n) (Fin m) ℝ}
    (hker : LinearMap.ker Mᵀ.mulVecLin = Submodule.span ℝ {fun _ : Fin n ↦ (1 : ℝ)}) :
    ∀ j : Fin m, ∑ k : Fin n, M k j = 0 := by
  have hcol : Mᵀ *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = 0 := by
    have hmem : (fun _ : Fin n ↦ (1 : ℝ)) ∈ LinearMap.ker Mᵀ.mulVecLin := by
      rw [hker]
      exact Submodule.subset_span (Set.mem_singleton _)
    exact (Matrix.mulVecLin_apply Mᵀ _).symm.trans (LinearMap.mem_ker.mp hmem)
  intro j
  have hj := congr_fun hcol j
  simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one, Pi.zero_apply] using hj

private lemma range_mulVecLin_eq_ker_sumMap {n m : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin m) ℝ}
    (hker : LinearMap.ker Mᵀ.mulVecLin = Submodule.span ℝ {fun _ : Fin n ↦ (1 : ℝ)})
    (hsum : ∀ j : Fin m, ∑ k : Fin n, M k j = 0)
    (sumMap : (Fin n → ℝ) →ₗ[ℝ] ℝ) (happly : ∀ v, sumMap v = ∑ i, v i) :
    LinearMap.range M.mulVecLin = LinearMap.ker sumMap := by
  have hle : LinearMap.range M.mulVecLin ≤ LinearMap.ker sumMap := by
    rintro _ ⟨u, rfl⟩
    rw [LinearMap.mem_ker, happly]
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hsum, zero_mul, Finset.sum_const_zero]
  have hsumMap_surj : LinearMap.range sumMap = ⊤ := by
    rw [eq_top_iff]
    intro r _
    refine ⟨r • Pi.single 0 (1 : ℝ), ?_⟩
    rw [happly]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hker_sum : Module.finrank ℝ (LinearMap.ker sumMap) + 1 = n := by
    have h := LinearMap.finrank_range_add_finrank_ker sumMap
    rw [hsumMap_surj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
    linarith
  have hker_Mt : Module.finrank ℝ (LinearMap.ker Mᵀ.mulVecLin) = 1 := by
    rw [hker]
    refine finrank_span_singleton fun h0 ↦ ?_
    have h1 := congr_fun h0 0
    simp only [Pi.zero_apply, one_ne_zero] at h1
  have hrange_M : Module.finrank ℝ (LinearMap.range M.mulVecLin) + 1 = n := by
    have h := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
    rw [hker_Mt, Module.finrank_fin_fun] at h
    have hrank : Module.finrank ℝ (LinearMap.range M.mulVecLin) =
        Module.finrank ℝ (LinearMap.range Mᵀ.mulVecLin) := by
      rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin, Matrix.rank_transpose]
    linarith
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)

/-- If $\ker(M^\top) = \mathbb{R} \mathbf{1}$ for $M \in \mathbb{R}^{n \times m}$ ($n \ge 1$), then
$M M^\dagger = I_n - \frac{1}{n} \mathbf{1} \mathbf{1}^\top$. -/
theorem mul_pinv_eq_one_sub_mean_of_ker_transpose_eq_span {n m : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin m) ℝ}
    (hker : LinearMap.ker Mᵀ.mulVecLin = Submodule.span ℝ {fun _ : Fin n ↦ (1 : ℝ)}) :
    M * M.pinv =
      (1 : Matrix (Fin n) (Fin n) ℝ) - ((n : ℝ)⁻¹) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  classical
  -- Step 1: Set `P = I - n⁻¹ J` and verify symmetry and left-absorption `P * M = M`.
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let P : Matrix (Fin n) (Fin n) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ) - ((n : ℝ)⁻¹) • J
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hP_symm : P.IsHermitian := by
    ext i j
    simp only [P, J, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one, star_trivial, eq_comm]
  have hsum := col_sum_eq_zero_of_ker_transpose_eq_span hker
  have hJM : J * M = 0 := by
    ext i j
    simp only [J, Matrix.mul_apply, Matrix.of_apply, one_mul, Matrix.zero_apply, hsum j]
  have hPM : P * M = M := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hJM, smul_zero, sub_zero]
  -- Step 2: Deduce `(M * M.pinv) * P = M * M.pinv` from Hermitian symmetry of `M * M.pinv`.
  have hMp_self : (M * M.pinv) * P = M * M.pinv := by
    have h3 : P * (M * M.pinv) = M * M.pinv := by
      rw [← Matrix.mul_assoc, hPM]
    have h4 : (M * M.pinv) * P = (P * (M * M.pinv))ᴴ := by
      rw [Matrix.conjTranspose_mul, hP_symm.eq, (Matrix.isHermitian_mul_pinv M).eq]
    rwa [h3, (Matrix.isHermitian_mul_pinv M).eq] at h4
  -- Step 3: Show every column of `P` lies in `range(M)` so `(M * M.pinv) * P = P`.
  have hMP_comm : (M * M.pinv) * P = P := by
    let sumMap : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ ∑ i, v i
        map_add' := fun u v ↦ Finset.sum_add_distrib
        map_smul' := fun c v ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum] }
    have hrange_eq :=
      range_mulVecLin_eq_ker_sumMap hker hsum sumMap (fun _ ↦ rfl)
    ext i j
    have hsumP : sumMap (fun k ↦ P k j) = 0 := by
      simp only [sumMap, LinearMap.coe_mk, AddHom.coe_mk, P, J, Matrix.sub_apply,
        Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one,
        Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_ne]
      ring
    have hmem_range : (fun k ↦ P k j) ∈ LinearMap.range M.mulVecLin := by
      rw [hrange_eq, LinearMap.mem_ker]
      exact hsumP
    obtain ⟨u, hu⟩ := hmem_range
    have hu' : M *ᵥ u = fun k ↦ P k j := by simpa only [Matrix.mulVecLin_apply] using hu
    have hPj' : P *ᵥ Pi.single j (1 : ℝ) = fun k ↦ P k j := by
      ext k
      rw [Matrix.mulVec_single]
      simp only [Pi.smul_apply, op_smul_eq_mul, mul_one, Matrix.col_apply]
    have hcol : (M * M.pinv * P) *ᵥ Pi.single j (1 : ℝ) = P *ᵥ Pi.single j (1 : ℝ) := by
      calc (M * M.pinv * P) *ᵥ Pi.single j (1 : ℝ)
          = (M * M.pinv) *ᵥ (P *ᵥ Pi.single j (1 : ℝ)) := by rw [← Matrix.mulVec_mulVec]
        _ = (M * M.pinv) *ᵥ (M *ᵥ u) := by rw [hPj', hu']
        _ = (M * M.pinv * M) *ᵥ u := by rw [Matrix.mulVec_mulVec]
        _ = M *ᵥ u := by rw [Matrix.mul_pinv_mul_self]
        _ = P *ᵥ Pi.single j (1 : ℝ) := hu'.trans hPj'.symm
    have hcoli := congr_fun hcol i
    rw [Matrix.mulVec_single, Matrix.mulVec_single] at hcoli
    simpa only [Pi.smul_apply, op_smul_eq_mul, mul_one, Matrix.col_apply] using hcoli
  exact hMp_self.symm.trans hMP_comm

/-- Coordinate formula for `(M ⊗ Id_H)(M† ⊗ Id_H) y` when `ker(Mᵀ) = ℝ • 1`: each coordinate
equals `y i - (n : ℝ)⁻¹ • ∑ j, y j`. -/
theorem kroneckerActLp_mul_pinv_eq_sub_mean {n m : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin m) ℝ}
    (hker : LinearMap.ker Mᵀ.mulVecLin = Submodule.span ℝ {fun _ : Fin n ↦ (1 : ℝ)})
    (y : PiLp 2 (fun _ : Fin n ↦ H)) (i : Fin n) :
    kroneckerActLp M (kroneckerActLp M.pinv y) i = y i - ((n : ℝ)⁻¹) • ∑ j : Fin n, y j := by
  rw [← kroneckerActLp_mul, mul_pinv_eq_one_sub_mean_of_ker_transpose_eq_span hker]
  simp only [kroneckerActLp_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, mul_one, sub_smul, ite_smul, one_smul, zero_smul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.smul_sum]

end KroneckerSpectralAndPinv

/-! ### Opial Sequences -/

section OpialDef

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A sequence $z : \mathbb{N} \to E$ is an *Opial sequence* with respect to a set $C \subseteq E$
if $\lim_{k \to \infty} \|z_k - c\|$ exists in $\mathbb{R}$ for every $c \in C$. -/
@[expose]
def IsOpialSeq (C : Set E) (z : ℕ → E) : Prop :=
  ∀ c ∈ C, ∃ l : ℝ, Tendsto (fun k ↦ ‖z k - c‖) atTop (𝓝 l)

/-- Definitional equality for `MonotoneOperator.IsOpialSeq`. -/
theorem isOpialSeq_def (C : Set E) (z : ℕ → E) :
    IsOpialSeq C z = ∀ c ∈ C, ∃ l : ℝ, Tendsto (fun k ↦ ‖z k - c‖) atTop (𝓝 l) :=
  rfl

/-- Characterization of `MonotoneOperator.IsOpialSeq`. -/
@[simp, grind =]
theorem isOpialSeq_iff {C : Set E} {z : ℕ → E} :
    IsOpialSeq C z ↔ ∀ c ∈ C, ∃ l : ℝ, Tendsto (fun k ↦ ‖z k - c‖) atTop (𝓝 l) :=
  Iff.rfl

/-- Any Opial sequence with respect to a nonempty set $C \subseteq E$ is norm bounded. -/
theorem IsOpialSeq.isBounded_range {C : Set E} {z : ℕ → E}
    (hz : IsOpialSeq C z) (hC : C.Nonempty) :
    Bornology.IsBounded (Set.range z) := by
  obtain ⟨c, hc⟩ := hC
  obtain ⟨l, hl⟩ := hz c hc
  have hbd : ∃ R : ℝ, ∀ k, ‖z k - c‖ ≤ R := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hl 1 zero_lt_one
    let M : ℝ :=
      (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
        (fun k ↦ ‖z k - c‖)
    refine ⟨max M (l + 1), fun k ↦ ?_⟩
    rcases le_or_gt k N with hk | hk
    · exact le_max_of_le_left
        (Finset.le_sup' (fun j ↦ ‖z j - c‖) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
    · have hk1 : |‖z k - c‖ - l| < 1 := Real.dist_eq (‖z k - c‖) l ▸ hN k hk.le
      exact le_max_of_le_right (by linarith [(abs_lt.mp hk1).2])
  obtain ⟨R, hR⟩ := hbd
  refine isBounded_iff_forall_norm_le.mpr ⟨R + ‖c‖, ?_⟩
  rintro _ ⟨k, rfl⟩
  calc ‖z k‖ = ‖(z k - c) + c‖ := by abel_nf
    _ ≤ ‖z k - c‖ + ‖c‖ := norm_add_le _ _
    _ ≤ R + ‖c‖ := by gcongr; exact hR k

/-- **Approximate-anchor Opial criterion**: if for every $c \in C$ there exists a sequence
$c_k \to c$ strongly such that $\lim_{k \to \infty} \|z_k - c_k\|$ exists, then $(z_k)$ is an
Opial sequence with respect to $C$. -/
theorem isOpialSeq_of_tendsto_approx {C : Set E} {z : ℕ → E}
    (h : ∀ c ∈ C, ∃ cSeq : ℕ → E, Tendsto cSeq atTop (𝓝 c) ∧
      ∃ l : ℝ, Tendsto (fun k ↦ ‖z k - cSeq k‖) atTop (𝓝 l)) :
    IsOpialSeq C z := by
  intro c hc
  obtain ⟨cSeq, hcSeq, l, hl⟩ := h c hc
  refine ⟨l, ?_⟩
  have hc_norm : Tendsto (fun k ↦ ‖cSeq k - c‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp
      (by simpa only [sub_self] using hcSeq.sub (tendsto_const_nhds (x := c)))
  have hlo : Tendsto (fun k ↦ ‖z k - cSeq k‖ - ‖cSeq k - c‖) atTop (𝓝 l) := by
    simpa only [sub_zero] using hl.sub hc_norm
  have hhi : Tendsto (fun k ↦ ‖z k - cSeq k‖ + ‖cSeq k - c‖) atTop (𝓝 l) := by
    simpa only [add_zero] using hl.add hc_norm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun k ↦ ?_) (fun k ↦ ?_)
  · have h1 : ‖z k - cSeq k‖ ≤ ‖z k - c‖ + ‖cSeq k - c‖ := by
      calc ‖z k - cSeq k‖ = ‖(z k - c) - (cSeq k - c)‖ := by abel_nf
        _ ≤ ‖z k - c‖ + ‖cSeq k - c‖ := norm_sub_le _ _
    linarith
  · calc ‖z k - c‖ = ‖(z k - cSeq k) + (cSeq k - c)‖ := by abel_nf
      _ ≤ ‖z k - cSeq k‖ + ‖cSeq k - c‖ := norm_add_le _ _

end OpialDef

end MonotoneOperator

namespace Metric

open MonotoneOperator

/-- Every Fejér monotone sequence is an Opial sequence with respect to the same target set. -/
theorem IsFejerMonotone.isOpialSeq {E : Type*} [SeminormedAddCommGroup E] {C : Set E} {z : ℕ → E}
    (hz : IsFejerMonotone C z) : IsOpialSeq C z := fun c hc ↦ by
  obtain ⟨l, -, hl⟩ := hz.exists_tendsto_dist hc
  exact ⟨l, by simpa only [dist_eq_norm] using hl⟩

end Metric

namespace MonotoneOperator

section OpialInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Uniqueness of weak subsequential limits in $C$ for any Opial sequence with respect to $C$. -/
theorem IsOpialSeq.eq_of_tendsto_subseq_toWeakSpace {C : Set E} {z : ℕ → E}
    (hz : IsOpialSeq C z) {φ ψ : ℕ → ℕ} (hφ : StrictMono φ) (hψ : StrictMono ψ)
    {z₁ z₂ : E} (hz₁ : z₁ ∈ C) (hz₂ : z₂ ∈ C)
    (hlim₁ : Tendsto (fun k ↦ toWeakSpace ℝ E (z (φ k))) atTop (𝓝 (toWeakSpace ℝ E z₁)))
    (hlim₂ : Tendsto (fun k ↦ toWeakSpace ℝ E (z (ψ k))) atTop (𝓝 (toWeakSpace ℝ E z₂))) :
    z₁ = z₂ := by
  obtain ⟨l₁, hl₁⟩ := hz z₁ hz₁
  obtain ⟨l₂, hl₂⟩ := hz z₂ hz₂
  have hdiff : Tendsto (fun n ↦ ‖z n - z₁‖ ^ 2 - ‖z n - z₂‖ ^ 2) atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
    (hl₁.pow 2).sub (hl₂.pow 2)
  have hid (w : E) : ‖w - z₁‖ ^ 2 - ‖w - z₂‖ ^ 2 =
      ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, w⟫_ℝ := by
    rw [norm_sub_sq_real w z₁, norm_sub_sq_real w z₂]
    have hinner : ⟪w, z₁⟫_ℝ - ⟪w, z₂⟫_ℝ = ⟪z₁ - z₂, w⟫_ℝ := by
      rw [← inner_sub_right, real_inner_comm]
    linarith
  have hφ_in : Tendsto (fun k ↦ ⟪z₁ - z₂, z (φ k)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₁⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₁) (innerSL ℝ (z₁ - z₂))
  have hψ_in : Tendsto (fun k ↦ ⟪z₁ - z₂, z (ψ k)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₂⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₂) (innerSL ℝ (z₁ - z₂))
  have heq₁ : l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₁⟫_ℝ :=
    tendsto_nhds_unique (hdiff.comp hφ.tendsto_atTop)
      ((tendsto_const_nhds.sub (hφ_in.const_mul 2)).congr fun k ↦ (hid (z (φ k))).symm)
  have heq₂ : l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₂⟫_ℝ :=
    tendsto_nhds_unique (hdiff.comp hψ.tendsto_atTop)
      ((tendsto_const_nhds.sub (hψ_in.const_mul 2)).congr fun k ↦ (hid (z (ψ k))).symm)
  have hzero : ⟪z₁ - z₂, z₁ - z₂⟫_ℝ = 0 := by rw [inner_sub_right]; linarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-- **Opial weak convergence characterization**: in a real Hilbert space, an Opial sequence $z$
with respect to a nonempty set $C$ converges weakly to a point of $C$ if and only if every weak
subsequential cluster point of $z$ belongs to $C$. -/
theorem IsOpialSeq.tendsto_toWeakSpace_iff_cluster [CompleteSpace E] {C : Set E} {z : ℕ → E}
    (hC : C.Nonempty) (hz : IsOpialSeq C z) :
    (∃ zStar ∈ C, Tendsto (fun n ↦ toWeakSpace ℝ E (z n)) atTop (𝓝 (toWeakSpace ℝ E zStar))) ↔
      ∀ φ : ℕ → ℕ, StrictMono φ → ∀ w : E,
        Tendsto (fun k ↦ toWeakSpace ℝ E (z (φ k))) atTop (𝓝 (toWeakSpace ℝ E w)) → w ∈ C := by
  constructor
  · rintro ⟨zStar, hzStar, hfull⟩ φ hφ w hw
    have heq : toWeakSpace ℝ E w = toWeakSpace ℝ E zStar :=
      tendsto_nhds_unique hw (hfull.comp hφ.tendsto_atTop)
    rwa [(toWeakSpace ℝ E).injective heq]
  · intro hcluster
    have hbdd : Bornology.IsBounded (Set.range z) := hz.isBounded_range hC
    have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) :=
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
    have hcomp : IsCompact (closure (toWeakSpace ℝ E '' Set.range z)) :=
      TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hbdd
    obtain ⟨zStar, φ₀, hφ₀, hlim₀⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun n ↦ Set.mem_range_self n
    have hzStar_mem : zStar ∈ C := hcluster φ₀ hφ₀ zStar hlim₀
    refine ⟨zStar, hzStar_mem, tendsto_of_subseq_tendsto fun ν hν ↦ ?_⟩
    obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨w, τ, hτ, hlim_w⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
        (u := fun k ↦ z (ν (σ k))) fun k ↦ Set.mem_range_self _
    have hψ : StrictMono (fun k ↦ ν (σ (τ k))) := hνσ.comp hτ
    have hw_mem : w ∈ C := hcluster (fun k ↦ ν (σ (τ k))) hψ w hlim_w
    have hw_eq : w = zStar :=
      hz.eq_of_tendsto_subseq_toWeakSpace hψ hφ₀ hw_mem hzStar_mem hlim_w hlim₀
    exact ⟨fun k ↦ σ (τ k), hw_eq ▸ hlim_w⟩

end OpialInnerProduct

/-! ### Parametric Demiclosedness Principle -/

section ParametricDemiclosedness

variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace P]

/-- An operator family $G : E \to P \to E$ is *parametrically demiclosed* on $D \times \mathcal{P}$
if whenever $x_k \in D$, $p_k \in \mathcal{P}$, $x_k \rightharpoonup \bar{x}$ weakly in $E$,
$p_k \to \bar{p}$ in $P$, and $G(x_k, p_k) \to u$ strongly in $E$, one has $\bar{x} \in D$,
$\bar{p} \in \mathcal{P}$, and $G(\bar{x}, \bar{p}) = u$. -/
@[expose]
def IsParametricallyDemiclosed (D : Set E) (S : Set P) (G : E → P → E) : Prop :=
  ∀ (x : ℕ → E) (p : ℕ → P) (xBar u : E) (pBar : P),
    (∀ k, x k ∈ D) → (∀ k, p k ∈ S) →
    Tendsto (fun k ↦ toWeakSpace ℝ E (x k)) atTop (𝓝 (toWeakSpace ℝ E xBar)) →
    Tendsto p atTop (𝓝 pBar) →
    Tendsto (fun k ↦ G (x k) (p k)) atTop (𝓝 u) →
    xBar ∈ D ∧ pBar ∈ S ∧ G xBar pBar = u

/-- Definitional equality for `MonotoneOperator.IsParametricallyDemiclosed`. -/
theorem isParametricallyDemiclosed_def (D : Set E) (S : Set P) (G : E → P → E) :
    IsParametricallyDemiclosed D S G =
      (∀ (x : ℕ → E) (p : ℕ → P) (xBar u : E) (pBar : P),
        (∀ k, x k ∈ D) → (∀ k, p k ∈ S) →
        Tendsto (fun k ↦ toWeakSpace ℝ E (x k)) atTop (𝓝 (toWeakSpace ℝ E xBar)) →
        Tendsto p atTop (𝓝 pBar) →
        Tendsto (fun k ↦ G (x k) (p k)) atTop (𝓝 u) →
        xBar ∈ D ∧ pBar ∈ S ∧ G xBar pBar = u) :=
  rfl

/-- Characterization of `MonotoneOperator.IsParametricallyDemiclosed`. -/
@[simp, grind =]
theorem isParametricallyDemiclosed_iff {D : Set E} {S : Set P} {G : E → P → E} :
    IsParametricallyDemiclosed D S G ↔
      ∀ (x : ℕ → E) (p : ℕ → P) (xBar u : E) (pBar : P),
        (∀ k, x k ∈ D) → (∀ k, p k ∈ S) →
        Tendsto (fun k ↦ toWeakSpace ℝ E (x k)) atTop (𝓝 (toWeakSpace ℝ E xBar)) →
        Tendsto p atTop (𝓝 pBar) →
        Tendsto (fun k ↦ G (x k) (p k)) atTop (𝓝 u) →
        xBar ∈ D ∧ pBar ∈ S ∧ G xBar pBar = u :=
  Iff.rfl

private lemma browder_seq_limit
    {T : ℕ → E → E} {TBar : E → E} {x : ℕ → E} {xBar u : E}
    (hx_weak : Tendsto (fun k ↦ toWeakSpace ℝ E (x k)) atTop (𝓝 (toWeakSpace ℝ E xBar)))
    (hT_lip : ∀ k, ‖T k (x k) - T k xBar‖ ≤ ‖x k - xBar‖)
    (hr_lim : Tendsto (fun k ↦ (x k - T k (x k)) - u) atTop (𝓝 0))
    (hq_lim : Tendsto (fun k ↦ T k xBar - TBar xBar) atTop (𝓝 0)) :
    xBar - TBar xBar = u := by
  -- Step 1: Bound `‖x k - xBar‖` uniformly using weak-convergence boundedness.
  let r : ℕ → E := fun k ↦ (x k - T k (x k)) - u
  let q : ℕ → E := fun k ↦ T k xBar - TBar xBar
  have hr_norm : Tendsto (fun k ↦ ‖r k‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hr_lim
  have hq_norm : Tendsto (fun k ↦ ‖q k‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hq_lim
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hx_weak.isBounded_range_of_toWeakSpace
  let M : ℝ := max 0 C + ‖xBar‖
  have hx_bd : ∀ k, ‖x k - xBar‖ ≤ M := fun k ↦ by
    calc ‖x k - xBar‖ ≤ ‖x k‖ + ‖xBar‖ := norm_sub_le _ _
      _ ≤ C + ‖xBar‖ := by gcongr; exact hC (x k) (Set.mem_range_self k)
      _ ≤ M := by dsimp only [M]; gcongr; exact le_max_right 0 C
  -- Step 2: Establish Browder's quadratic residual estimate at every index `k`.
  have hstep : ∀ k : ℕ,
      ‖xBar - (TBar xBar + u)‖ ^ 2 ≤
        ‖r k + q k‖ ^ 2 + 2 * ‖r k + q k‖ * ‖x k - xBar‖ -
          2 * ⟪x k - xBar, xBar - (TBar xBar + u)⟫_ℝ := fun k ↦ by
    have hid1 : x k - (TBar xBar + u) = (r k + q k) + (T k (x k) - T k xBar) := by
      dsimp only [r, q]
      abel
    have hlip_k : ‖T k (x k) - T k xBar‖ ≤ ‖x k - xBar‖ := hT_lip k
    have hup : ‖x k - (TBar xBar + u)‖ ^ 2 ≤
        ‖r k + q k‖ ^ 2 + 2 * ‖r k + q k‖ * ‖x k - xBar‖ + ‖x k - xBar‖ ^ 2 := by
      rw [hid1, norm_add_sq_real]
      have hcs : ⟪r k + q k, T k (x k) - T k xBar⟫_ℝ ≤ ‖r k + q k‖ * ‖x k - xBar‖ :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hlip_k (norm_nonneg _))
      have hsq : ‖T k (x k) - T k xBar‖ ^ 2 ≤ ‖x k - xBar‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hlip_k 2
      linarith
    have hid2 : x k - (TBar xBar + u) = (x k - xBar) + (xBar - (TBar xBar + u)) := by abel
    have hlo : ‖x k - (TBar xBar + u)‖ ^ 2 =
        ‖x k - xBar‖ ^ 2 + 2 * ⟪x k - xBar, xBar - (TBar xBar + u)⟫_ℝ +
          ‖xBar - (TBar xBar + u)‖ ^ 2 := by
      rw [hid2, norm_add_sq_real]
    linarith
  -- Step 3: Pass to the limit using strong convergence of `r + q` and weak convergence of `x`.
  have hrq_lim : Tendsto (fun k ↦ ‖r k + q k‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ norm_add_le (r k) (q k))
      (by simpa only [add_zero] using hr_norm.add hq_norm)
  have hinner : Tendsto (fun k ↦ ⟪x k - xBar, xBar - (TBar xBar + u)⟫_ℝ) atTop (𝓝 0) := by
    let f : StrongDual ℝ E := innerSL ℝ (xBar - (TBar xBar + u))
    have hf := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx_weak) f
    have hf0 : Tendsto (fun k ↦ f (x k) - f xBar) atTop (𝓝 0) := by
      simpa only [sub_self] using hf.sub_const (f xBar)
    refine hf0.congr' (Eventually.of_forall fun k ↦ ?_)
    change ⟪xBar - (TBar xBar + u), x k⟫_ℝ - ⟪xBar - (TBar xBar + u), xBar⟫_ℝ =
      ⟪x k - xBar, xBar - (TBar xBar + u)⟫_ℝ
    rw [← inner_sub_right, real_inner_comm]
  have hprod : Tendsto (fun k ↦ 2 * ‖r k + q k‖ * ‖x k - xBar‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ by positivity)
      (fun k ↦ mul_le_mul_of_nonneg_left (hx_bd k) (by positivity))
      (by simpa only [mul_zero, zero_mul] using (hrq_lim.const_mul 2).mul_const M)
  have hrhs : Tendsto (fun k ↦ ‖r k + q k‖ ^ 2 + 2 * ‖r k + q k‖ * ‖x k - xBar‖ -
      2 * ⟪x k - xBar, xBar - (TBar xBar + u)⟫_ℝ) atTop (𝓝 0) := by
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero,
      sub_zero] using ((hrq_lim.pow 2).add hprod).sub (hinner.const_mul 2)
  have hsq0 : ‖xBar - (TBar xBar + u)‖ ^ 2 ≤ 0 :=
    ge_of_tendsto hrhs (Eventually.of_forall hstep)
  have hzero : xBar - (TBar xBar + u) = 0 :=
    norm_le_zero_iff.mp (by nlinarith [norm_nonneg (xBar - (TBar xBar + u))])
  exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact sub_eq_zero.mp hzero)

private lemma sub_inv_smul_sub_one_sub_smul
    {a : ℝ} (ha : a ≠ 0) (u v : E) :
    u - a⁻¹ • (v - (1 - a) • u) = a⁻¹ • (u - v) := by
  calc u - a⁻¹ • (v - (1 - a) • u)
      = a⁻¹ • (a • u) - a⁻¹ • (v - (u - a • u)) := by
          rw [inv_smul_smul₀ ha, sub_smul, one_smul]
    _ = a⁻¹ • (a • u - (v - (u - a • u))) := by rw [← smul_sub]
    _ = a⁻¹ • (u - v) := by congr 1; abel

/-- **Parametric demiclosedness principle for nonexpansive operator families**: if $D \subseteq E$
is weakly sequentially closed, $\mathcal{P} \subseteq P$ is closed, each $T_p$ ($p \in \mathcal{P}$)
is $1$-Lipschitz on $D$, and $p \mapsto T_p(x)$ is continuous on $\mathcal{P}$ for each $x \in D$,
then $(x, p) \mapsto x - T_p(x)$ is parametrically demiclosed on $D \times \mathcal{P}$. -/
theorem isParametricallyDemiclosed_id_sub_of_lipschitzWith_one
    {D : Set E} (hD : ∀ (x : ℕ → E) (xBar : E), (∀ k, x k ∈ D) →
      Tendsto (fun k ↦ toWeakSpace ℝ E (x k)) atTop (𝓝 (toWeakSpace ℝ E xBar)) → xBar ∈ D)
    {S : Set P} (hS_closed : IsClosed S)
    {T : P → E → E}
    (hT_lip : ∀ p ∈ S, ∀ x ∈ D, ∀ y ∈ D, ‖T p x - T p y‖ ≤ ‖x - y‖)
    (hT_cont : ∀ x ∈ D, ContinuousOn (fun p ↦ T p x) S) :
    IsParametricallyDemiclosed D S (fun x p ↦ x - T p x) := by
  intro x p xBar u pBar hx_mem hp_mem hx_weak hp_lim hu_lim
  have hxBar : xBar ∈ D := hD x xBar hx_mem hx_weak
  have hpBar : pBar ∈ S :=
    hS_closed.mem_of_tendsto hp_lim (Eventually.of_forall hp_mem)
  refine ⟨hxBar, hpBar, ?_⟩
  have hq_lim : Tendsto (fun k ↦ T (p k) xBar - T pBar xBar) atTop (𝓝 0) := by
    have ht : Tendsto (fun k ↦ T (p k) xBar) atTop (𝓝 (T pBar xBar)) :=
      (hT_cont xBar hxBar pBar hpBar).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hp_lim, Eventually.of_forall hp_mem⟩)
    simpa only [sub_self] using ht.sub_const (T pBar xBar)
  have hr_lim : Tendsto (fun k ↦ (x k - T (p k) (x k)) - u) atTop (𝓝 0) := by
    simpa only [sub_self] using hu_lim.sub_const u
  exact browder_seq_limit (T := fun k ↦ T (p k)) (TBar := T pBar) hx_weak
    (fun k ↦ hT_lip (p k) (hp_mem k) (x k) (hx_mem k) xBar hxBar) hr_lim hq_lim

/-- **Parametric demiclosedness principle for conically averaged operator families**: if
$D \subseteq E$ is weakly sequentially closed, $\mathcal{P} \subseteq P$ is closed,
$\eta : P \to \mathbb{R}$ is continuous and positive on $\mathcal{P}$, each $T_p$
($p \in \mathcal{P}$) is conically $\eta(p)$-averaged, and $p \mapsto T_p(z)$ is continuous on
$\mathcal{P}$ for all $z \in E$, then $(x, p) \mapsto x - T_p(x)$ is parametrically demiclosed on
$D \times \mathcal{P}$. -/
theorem isParametricallyDemiclosed_id_sub_of_isConicallyAveraged
    {D : Set E} (hD : ∀ (x : ℕ → E) (xBar : E), (∀ k, x k ∈ D) →
      Tendsto (fun k ↦ toWeakSpace ℝ E (x k)) atTop (𝓝 (toWeakSpace ℝ E xBar)) → xBar ∈ D)
    {S : Set P} (hS_closed : IsClosed S)
    {η : P → ℝ} (hη_cont : ContinuousOn η S)
    {T : P → E → E} (hT_ca : ∀ p ∈ S, IsConicallyAveraged (η p) (T p))
    (hT_cont : ∀ z : E, ContinuousOn (fun p ↦ T p z) S) :
    IsParametricallyDemiclosed D S (fun x p ↦ x - T p x) := by
  intro x p xBar u pBar hx_mem hp_mem hx_weak hp_lim hu_lim
  -- Step 1: Verify limit membership and rescale `T q` to the `1`-Lipschitz family `N q`.
  have hxBar : xBar ∈ D := hD x xBar hx_mem hx_weak
  have hpBar : pBar ∈ S :=
    hS_closed.mem_of_tendsto hp_lim (Eventually.of_forall hp_mem)
  have hη_pos : 0 < η pBar := (hT_ca pBar hpBar).1
  let N : P → E → E := fun q z ↦ (η q)⁻¹ • (T q z - (1 - η q) • z)
  have hN_lip : ∀ q ∈ S, ∀ z₁ ∈ D, ∀ z₂ ∈ D, ‖N q z₁ - N q z₂‖ ≤ ‖z₁ - z₂‖ :=
    fun q hq z₁ _ z₂ _ ↦ norm_conicalRescale_sub_le (hT_ca q hq) z₁ z₂
  have hN_cont : ∀ z ∈ D, ContinuousOn (fun q ↦ N q z) S := fun z _ q hq ↦ by
    have hq_pos := (hT_ca q hq).1
    exact ((hη_cont q hq).inv₀ hq_pos.ne').smul
      ((hT_cont z q hq).sub ((continuousOn_const.sub hη_cont q hq).smul continuousWithinAt_const))
  -- Step 2: Apply nonexpansive parametric demiclosedness to `N` and convert `u` back.
  have hdemiN := isParametricallyDemiclosed_id_sub_of_lipschitzWith_one hD hS_closed hN_lip hN_cont
  have hη_lim : Tendsto (fun k ↦ η (p k)) atTop (𝓝 (η pBar)) :=
    (hη_cont pBar hpBar).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hp_lim, Eventually.of_forall hp_mem⟩)
  have huN : Tendsto (fun k ↦ x k - N (p k) (x k)) atTop (𝓝 ((η pBar)⁻¹ • u)) := by
    have hrew : (fun k ↦ x k - N (p k) (x k)) =
        fun k ↦ (η (p k))⁻¹ • (x k - T (p k) (x k)) := by
      ext k
      exact sub_inv_smul_sub_one_sub_smul (hT_ca (p k) (hp_mem k)).1.ne' (x k) (T (p k) (x k))
    rw [hrew]
    exact (hη_lim.inv₀ hη_pos.ne').smul hu_lim
  obtain ⟨-, -, heqN⟩ := hdemiN x p xBar ((η pBar)⁻¹ • u) pBar hx_mem hp_mem hx_weak hp_lim huN
  refine ⟨hxBar, hpBar, ?_⟩
  have hscale : η pBar • (xBar - N pBar xBar) = u := by
    change xBar - N pBar xBar = (η pBar)⁻¹ • u at heqN
    rw [heqN, smul_inv_smul₀ hη_pos.ne']
  rw [smul_sub] at hscale
  have hTN : T pBar xBar = (1 - η pBar) • xBar + η pBar • N pBar xBar := by
    dsimp only [N]
    rw [smul_inv_smul₀ hη_pos.ne', add_sub_cancel]
  change xBar - T pBar xBar = u
  rw [hTN]
  calc xBar - ((1 - η pBar) • xBar + η pBar • N pBar xBar)
      = η pBar • xBar - η pBar • N pBar xBar := by module
    _ = u := hscale

/-- **Sequential cluster-point demiclosedness for conically averaged families without continuity of
$\eta$**: if $p_k \in S$ converges to $\bar{p}$, $x_k \rightharpoonup \bar{x}$ weakly,
$x_k - T_{p_k}(x_k) \to 0$ strongly, each $T_{p_k}$ is conically $\eta_k$-averaged with
$\eta_k \in [c_1, c_2] \subset (0, \infty)$, and $q \mapsto T_q(z)$ is continuous within $S$ at
$\bar{p}$, then $\bar{x} \in \mathrm{Fix}(T_{\bar{p}})$. -/
theorem isFixedPt_of_tendsto_toWeakSpace_of_isConicallyAveraged
    {S : Set P} {T : P → E → E} {x : ℕ → E} {p : ℕ → P} {η : ℕ → ℝ} {xBar : E} {pBar : P}
    (hp_lim : Tendsto p atTop (𝓝 pBar))
    (hx_weak : Tendsto (fun k ↦ toWeakSpace ℝ E (x k)) atTop (𝓝 (toWeakSpace ℝ E xBar)))
    (hres : Tendsto (fun k ↦ x k - T (p k) (x k)) atTop (𝓝 0))
    (hT_ca : ∀ k, IsConicallyAveraged (η k) (T (p k)))
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hη_bd : ∀ k, c₁ ≤ η k ∧ η k ≤ c₂)
    (hp_mem : ∀ k, p k ∈ S)
    (hT_cont : ∀ z : E, ContinuousWithinAt (fun q ↦ T q z) S pBar) :
    Function.IsFixedPt (T pBar) xBar := by
  -- Step 1: Extract a convergent subsequence `η (φ k) → ηBar ∈ [c₁, c₂]`.
  have hcomp : IsCompact (Icc c₁ c₂) := isCompact_Icc
  obtain ⟨ηBar, hηBar_mem, φ, hφ, hη_lim⟩ :=
    hcomp.isSeqCompact (fun k ↦ hη_bd k)
  have hηBar_pos : 0 < ηBar := lt_of_lt_of_le hc₁ hηBar_mem.1
  -- Step 2: Rescale `T (p k)` to `1`-Lipschitz operators `N k` and check residual convergence.
  let N : ℕ → E → E := fun k z ↦ (η k)⁻¹ • (T (p k) z - (1 - η k) • z)
  let NBar : E → E := fun z ↦ ηBar⁻¹ • (T pBar z - (1 - ηBar) • z)
  have hN_lip : ∀ k z₁ z₂, ‖N k z₁ - N k z₂‖ ≤ ‖z₁ - z₂‖ :=
    fun k z₁ z₂ ↦ norm_conicalRescale_sub_le (hT_ca k) z₁ z₂
  have hr_lim : Tendsto (fun k ↦ (x (φ k) - N (φ k) (x (φ k))) - 0) atTop (𝓝 0) := by
    have hrew : (fun k ↦ (x (φ k) - N (φ k) (x (φ k))) - (0 : E)) =
        fun k ↦ (η (φ k))⁻¹ • (x (φ k) - T (p (φ k)) (x (φ k))) := by
      ext k
      rw [sub_zero]
      exact sub_inv_smul_sub_one_sub_smul (hT_ca (φ k)).1.ne' (x (φ k)) (T (p (φ k)) (x (φ k)))
    rw [hrew]
    have hlim : Tendsto (fun k ↦ (η (φ k))⁻¹ • (x (φ k) - T (p (φ k)) (x (φ k))))
        atTop (𝓝 (ηBar⁻¹ • (0 : E))) :=
      (hη_lim.inv₀ hηBar_pos.ne').smul (hres.comp hφ.tendsto_atTop)
    simpa only [smul_zero] using hlim
  have hq_lim : Tendsto (fun k ↦ N (φ k) xBar - NBar xBar) atTop (𝓝 0) := by
    have hTp := (hT_cont xBar).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr
        ⟨hp_lim.comp hφ.tendsto_atTop, Eventually.of_forall fun k ↦ hp_mem (φ k)⟩)
    have ht : Tendsto (fun k ↦ N (φ k) xBar) atTop (𝓝 (NBar xBar)) :=
      (hη_lim.inv₀ hηBar_pos.ne').smul
        (hTp.sub ((tendsto_const_nhds.sub hη_lim).smul tendsto_const_nhds))
    simpa only [sub_self] using ht.sub_const (NBar xBar)
  -- Step 3: Apply `browder_seq_limit` along the subsequence and unwrap `T pBar xBar = xBar`.
  have hNBar_fix : NBar xBar = xBar :=
    (sub_eq_zero.mp (browder_seq_limit (hx_weak.comp hφ.tendsto_atTop)
      (fun k ↦ hN_lip (φ k) _ _) hr_lim hq_lim)).symm
  have hTBar : T pBar xBar = (1 - ηBar) • xBar + ηBar • NBar xBar := by
    dsimp only [NBar]
    rw [smul_inv_smul₀ hηBar_pos.ne', add_sub_cancel]
  change T pBar xBar = xBar
  rw [hTBar, hNBar_fix, ← add_smul, sub_add_cancel, one_smul]

end ParametricDemiclosedness

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

section

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The reflection $x \mapsto -x$ is conically $1$-averaged on any real seminormed additive
commutative group, yet fails to be $\alpha$-averaged for every $\alpha \in (0, 1)$ on any nontrivial
real inner product space. -/
theorem isConicallyAveraged_neg_id :
    IsConicallyAveraged 1 (fun x : E ↦ -x) :=
  lipschitzWith_one_neg_id.isConicallyAveraged_one

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On any nontrivial real inner product space, the map $x \mapsto (-2) x$ is conically
$(3/2)$-averaged yet fails to be $1$-Lipschitz. -/
theorem isConicallyAveraged_neg_two_smul_id :
    IsConicallyAveraged (3 / 2 : ℝ) (fun x : E ↦ (-2 : ℝ) • x) := by
  rw [isConicallyAveraged_iff_exists_nonexpansive]
  refine ⟨by norm_num, fun x ↦ -x, lipschitzWith_one_neg_id, fun x ↦ ?_⟩
  rw [show (-2 : ℝ) • x = ((1 : ℝ) - 3 / 2) • x + (3 / 2 : ℝ) • (-x) by
    rw [smul_neg, ← sub_eq_add_neg, ← sub_smul]; norm_num]

/-- On any nontrivial real inner product space, $x \mapsto (-2) x$ is not $1$-Lipschitz. -/
theorem not_lipschitzWith_one_neg_two_smul_id [Nontrivial E] :
    ¬ LipschitzWith 1 (fun x : E ↦ (-2 : ℝ) • x) := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hd := h.dist_le_mul v 0
  simp only [NNReal.coe_one, one_mul, dist_zero_right, smul_zero, norm_smul, Real.norm_eq_abs] at hd
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  norm_num at hd
  linarith

/-- On any nontrivial real inner product space, the expansion $x \mapsto 2 x$ is not conically
$\eta$-averaged for any $\eta > 0$. -/
theorem not_isConicallyAveraged_two_smul_id [Nontrivial E] {η : ℝ} :
    ¬ IsConicallyAveraged η (fun x : E ↦ (2 : ℝ) • x) := by
  rintro ⟨hη, hquad⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have h := hquad v 0
  have hsub : v - (2 : ℝ) • v = -v := by
    rw [two_smul]
    abel
  simp only [smul_zero, sub_zero, hsub, norm_smul, norm_neg, Real.norm_ofNat, mul_pow] at h
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hcoef : ((4 : ℝ) + (1 - η) / η) * ‖v‖ ^ 2 ≤ 1 * ‖v‖ ^ 2 := by linarith
  have hle : (4 : ℝ) + (1 - η) / η ≤ 1 := le_of_mul_le_mul_right hcoef hv_pos
  have heq : (4 : ℝ) + (1 - η) / η = 3 + η⁻¹ := by
    field_simp [hη.ne']
    ring
  linarith [inv_pos.mpr hη]

end

/-- Nontrivial witnesses separating conically averaged operators ($\eta > 1$) from nonexpansive
operators and non-averaged expansions on any nontrivial real inner product space. -/
theorem exists_isConicallyAveraged_witness (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    (∃ T : E → E, IsConicallyAveraged (3 / 2) T ∧ ¬ LipschitzWith 1 T) ∧
      (∃ S : E → E, ∀ η : ℝ, ¬ IsConicallyAveraged η S) :=
  ⟨⟨fun x ↦ (-2 : ℝ) • x, isConicallyAveraged_neg_two_smul_id,
      not_lipschitzWith_one_neg_two_smul_id⟩,
    ⟨fun x ↦ (2 : ℝ) • x, fun _ ↦ not_isConicallyAveraged_two_smul_id⟩⟩

/-- On any nontrivial real inner product space, there exists an Opial sequence with respect to
$\{0\}$ that is not Fejér monotone with respect to $\{0\}$. -/
theorem exists_nontrivial_isOpialSeq_and_not_isFejerMonotone (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ z : ℕ → E, IsOpialSeq ({0} : Set E) z ∧ ¬ Metric.IsFejerMonotone ({0} : Set E) z := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let z : ℕ → E := fun k ↦ match k with | 0 => v | 1 => (2 : ℝ) • v | _ + 2 => 0
  refine ⟨z, fun c hc ↦ ?_, fun hfejer ↦ ?_⟩
  · rcases Set.mem_singleton_iff.mp hc with rfl
    refine ⟨0, tendsto_atTop_of_eventually_const (i₀ := 2) fun k hk ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp only [z, zero_sub, norm_neg, norm_zero]
  · have hstep := hfejer 0 (Set.mem_singleton 0) 0
    simp only [z, dist_zero_right, norm_smul, Real.norm_ofNat] at hstep
    linarith [norm_pos_iff.mpr hv]

end Witnesses

end MonotoneOperator
