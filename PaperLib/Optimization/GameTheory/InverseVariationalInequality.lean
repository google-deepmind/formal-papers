module

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Zarantonello Bijectivity, Inverse Variational Inequalities, and Weak Sequential Continuity

This module extends `PaperLib.Optimization.GameTheory.VariationalInequality` and
`PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive` with Hilbert-space monotone operator
invertibility, inverse variational inequalities, projection firm non-expansiveness, and sequential
weak-to-weak continuity bridges on `WeakSpace ℝ E`:

1. **Zarantonello bijectivity and inverse moduli**: for an $m$-strongly monotone ($m > 0$) and
   $L$-Lipschitz operator $A : E \to E$ on a complete real inner product space $E$, the damped
   iteration $x \mapsto x - \gamma (A x - y)$ is a strict contraction whenever
   $0 < \gamma$ and $\gamma L^2 < 2 m$. Banach's contraction theorem yields bijectivity of $A$
   (`IsStronglyMonotoneOperator.bijective_of_lipschitzWith`,
   `IsStronglyMonotoneOperator.bijective_of_norm_sub_le`), an induced equivalence
   `IsStronglyMonotoneOperator.toEquiv : E ≃ E`, $m^{-1}$-Lipschitz continuity of $A^{-1}$
   (`IsStronglyMonotoneOperator.lipschitzWith_symm`), and $(m / L^2)$-strong monotonicity of
   $A^{-1}$ when $L > 0$ (`IsStronglyMonotoneOperator.isStronglyMonotoneOperator_symm`).
2. **Inverse variational inequalities and the He–Dong theorem**: a point $x \in E$ solves the
   inverse variational inequality `GameTheory.IsInverseVariationalInequalitySol K B x` if
   $B x \in K$ and $\langle x, y - B x \rangle \ge 0$ for all $y \in K$. This is equivalent to the
   projected fixed-point equation $P_K(B x - \gamma x) = B x$ for any $\gamma > 0$, reduces via any
   bijection $e : E \simeq E$ to the Stampacchia variational inequality `VI(K, e.symm)` at $e x$,
   and admits a unique solution on every nonempty closed convex subset of a Hilbert space when $B$
   is strongly monotone and Lipschitz
   (`GameTheory.existsUnique_isInverseVariationalInequalitySol_of_stronglyMonotone`).
3. **Hilbert projection firm non-expansiveness and weak sequential continuity**: bridges
   `GameTheory.hilbertProjection` to `IsFirmlyNonexpansive`, defines sequential weak-to-weak
   continuity `IsWeakSeqContinuous` directly on canonical `WeakSpace ℝ E` with algebraic closure
   and automatic satisfaction by every continuous linear map
   (`ContinuousLinearMap.isWeakSeqContinuous`), and establishes the Riesz inner-product
   characterization of weak convergence (`tendsto_toWeakSpace_iff_forall_inner_tendsto`),
   Hilbert-space weak sequential compactness of bounded sequences
   (`exists_subseq_tendsto_toWeakSpace_of_isBounded`), and the Urysohn subsequence principle for
   weak convergence (`tendsto_toWeakSpace_of_isBounded_of_subseq_eq`).
4. **Nontrivial separation and sharpness witnesses**: concrete positive and negative witnesses on
   `ℝ` for `GameTheory.IsInverseVariationalInequalitySol` (including a nonzero boundary solution
   and non-uniqueness when strong monotonicity drops to $0$) and for `IsWeakSeqContinuous`.

## Main declarations

- `IsStronglyMonotoneOperator.le_of_norm_sub_le`,
  `IsStronglyMonotoneOperator.le_of_lipschitzWith`,
  `IsStronglyMonotoneOperator.norm_sub_smul_sub_sq_le`,
  `IsStronglyMonotoneOperator.contractingWith_sub_smul_sub`,
  `IsStronglyMonotoneOperator.bijective_of_norm_sub_le`,
  `IsStronglyMonotoneOperator.bijective_of_lipschitzWith`,
  `IsStronglyMonotoneOperator.toEquiv`, `IsStronglyMonotoneOperator.toEquiv_def`,
  `IsStronglyMonotoneOperator.toEquiv_apply`, `IsStronglyMonotoneOperator.apply_toEquiv_symm`,
  `IsStronglyMonotoneOperator.toEquiv_symm_apply`,
  `IsStronglyMonotoneOperator.norm_toEquiv_symm_sub_le`,
  `IsStronglyMonotoneOperator.lipschitzWith_symm`,
  `IsStronglyMonotoneOperator.isStronglyMonotoneOperator_symm`: Zarantonello contraction,
  bijectivity, equivalence, and inverse Lipschitz / strong-monotonicity moduli.
- `GameTheory.IsInverseVariationalInequalitySol`,
  `GameTheory.isInverseVariationalInequalitySol_def`,
  `GameTheory.isInverseVariationalInequalitySol_iff`,
  `GameTheory.IsInverseVariationalInequalitySol.apply_mem`,
  `GameTheory.IsInverseVariationalInequalitySol.inner_nonneg`,
  `GameTheory.isInverseVariationalInequalitySol_iff_hilbertProjection_eq`,
  `GameTheory.isInverseVariationalInequalitySol_iff_isVariationalInequalitySol`,
  `GameTheory.eq_of_isInverseVariationalInequalitySol_of_isStronglyMonotoneOperator`,
  `GameTheory.existsUnique_isInverseVariationalInequalitySol_of_stronglyMonotone`,
  `GameTheory.existsUnique_isInverseVariationalInequalitySol_of_norm_sub_le`:
  inverse variational inequalities, projected fixed-point and VI equivalence, uniqueness, and
  He–Dong unique existence.
- `GameTheory.isFirmlyNonexpansive_hilbertProjection`: firm non-expansiveness of the Hilbert metric
  projection.
- `IsWeakSeqContinuous`, `isWeakSeqContinuous_def`, `isWeakSeqContinuous_iff`,
  `isWeakSeqContinuous_id`, `isWeakSeqContinuous_const`, `IsWeakSeqContinuous.add`,
  `IsWeakSeqContinuous.neg`, `IsWeakSeqContinuous.sub`, `IsWeakSeqContinuous.const_smul`,
  `IsWeakSeqContinuous.comp`, `ContinuousLinearMap.isWeakSeqContinuous`,
  `tendsto_inner_of_tendsto_toWeakSpace`, `tendsto_toWeakSpace_iff_forall_inner_tendsto`,
  `exists_subseq_tendsto_toWeakSpace_of_isBounded`,
  `tendsto_toWeakSpace_of_isBounded_of_subseq_eq`: weak sequential continuity and Hilbert-space
  weak convergence bridges.
- `GameTheory.isInverseVariationalInequalitySol_Ici_id_iff`,
  `GameTheory.isInverseVariationalInequalitySol_Ici_id_zero`,
  `GameTheory.not_isInverseVariationalInequalitySol_Ici_id_one`,
  `GameTheory.isInverseVariationalInequalitySol_Ici_sub_one_one`,
  `GameTheory.not_isInverseVariationalInequalitySol_Ici_sub_one_two`,
  `GameTheory.isInverseVariationalInequalitySol_Ici_zero_iff`,
  `not_isWeakSeqContinuous_indicator_ne_zero`: nontrivial positive, negative, and sharpness
  witnesses on `ℝ`.
-/

@[expose] public section

open Filter Topology Bornology
open scoped InnerProductSpace NNReal

/-! ### Zarantonello Theorem for Strongly Monotone Lipschitz Operators -/

section Zarantonello

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On a nontrivial real inner product space, the strong monotonicity modulus of an operator is
bounded above by any global Lipschitz constant. -/
theorem IsStronglyMonotoneOperator.le_of_norm_sub_le [Nontrivial E] {lam L : ℝ} {A : E → E}
    (hA : IsStronglyMonotoneOperator lam A) (hLip : ∀ x y : E, ‖A x - A y‖ ≤ L * ‖x - y‖) :
    lam ≤ L := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne E
  have hpos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
  exact le_of_mul_le_mul_right ((hA.mul_norm_sub_le x y).trans (hLip x y)) hpos

/-- On a nontrivial real inner product space, the strong monotonicity modulus of a `K`-Lipschitz
operator is bounded above by `(K : ℝ)`. -/
theorem IsStronglyMonotoneOperator.le_of_lipschitzWith [Nontrivial E] {lam : ℝ} {K : ℝ≥0}
    {A : E → E} (hA : IsStronglyMonotoneOperator lam A) (hLip : LipschitzWith K A) :
    lam ≤ (K : ℝ) :=
  hA.le_of_norm_sub_le fun x y ↦ by
    simpa only [dist_eq_norm] using hLip.dist_le_mul x y

/-- Squared-norm contraction estimate for the damped residual step
`x ↦ x - γ • (A x - y)` of a `lam`-strongly monotone and `L`-Lipschitz operator `A` with step size
`γ ≥ 0`. -/
theorem IsStronglyMonotoneOperator.norm_sub_smul_sub_sq_le {lam L γ : ℝ} {A : E → E}
    (hA : IsStronglyMonotoneOperator lam A) (hLip : ∀ x y : E, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hγ : 0 ≤ γ) (y x₁ x₂ : E) :
    ‖(x₁ - γ • (A x₁ - y)) - (x₂ - γ • (A x₂ - y))‖ ^ 2 ≤
      (1 - 2 * γ * lam + γ ^ 2 * L ^ 2) * ‖x₁ - x₂‖ ^ 2 := by
  have hdiff : (x₁ - γ • (A x₁ - y)) - (x₂ - γ • (A x₂ - y)) =
      (x₁ - x₂) - γ • (A x₁ - A x₂) := by
    rw [smul_sub, smul_sub, smul_sub]
    abel
  have hexp : ‖(x₁ - x₂) - γ • (A x₁ - A x₂)‖ ^ 2 =
      ‖x₁ - x₂‖ ^ 2 - 2 * (γ * ⟪A x₁ - A x₂, x₁ - x₂⟫_ℝ) + γ ^ 2 * ‖A x₁ - A x₂‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (x₁ - x₂), norm_smul,
      Real.norm_of_nonneg hγ, mul_pow]
  have hsq : ‖A x₁ - A x₂‖ ^ 2 ≤ L ^ 2 * ‖x₁ - x₂‖ ^ 2 := by
    have h0 := norm_nonneg (A x₁ - A x₂)
    have h1 := hLip x₁ x₂
    nlinarith
  have hstr := hA x₁ x₂
  rw [hdiff, hexp]
  nlinarith [sq_nonneg γ]

/-- For a `lam`-strongly monotone and `L`-Lipschitz operator `A` and step size `γ > 0` satisfying
`γ * L ^ 2 < 2 * lam`, the damped residual map `x ↦ x - γ • (A x - y)` is a strict contraction
with constant `Real.toNNReal (Real.sqrt (1 - 2 * γ * lam + γ ^ 2 * L ^ 2))`. -/
theorem IsStronglyMonotoneOperator.contractingWith_sub_smul_sub {lam L γ : ℝ} {A : E → E}
    (hA : IsStronglyMonotoneOperator lam A) (hLip : ∀ x y : E, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hγ : 0 < γ) (hγL : γ * L ^ 2 < 2 * lam) (y : E) :
    ContractingWith (Real.toNNReal (Real.sqrt (1 - 2 * γ * lam + γ ^ 2 * L ^ 2)))
      (fun x ↦ x - γ • (A x - y)) := by
  set r : ℝ := 1 - 2 * γ * lam + γ ^ 2 * L ^ 2
  have hr_lt : r < 1 := by
    dsimp only [r]
    nlinarith
  have hsqrt_lt : Real.sqrt r < 1 := by
    rcases le_or_gt r 0 with hr0 | hrpos
    · rw [Real.sqrt_eq_zero_of_nonpos hr0]
      exact zero_lt_one
    · calc Real.sqrt r < Real.sqrt 1 := Real.sqrt_lt_sqrt hrpos.le hr_lt
        _ = 1 := Real.sqrt_one
  refine ⟨?_, ?_⟩
  · change ((Real.toNNReal (Real.sqrt r) : ℝ≥0) : ℝ) < 1
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    exact hsqrt_lt
  · refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), dist_eq_norm, dist_eq_norm]
    rcases eq_or_ne x₁ x₂ with rfl | hne
    · simp
    · have hsq : ‖(x₁ - γ • (A x₁ - y)) - (x₂ - γ • (A x₂ - y))‖ ^ 2 ≤ r * ‖x₁ - x₂‖ ^ 2 :=
        hA.norm_sub_smul_sub_sq_le hLip hγ.le y x₁ x₂
      have hxpos : 0 < ‖x₁ - x₂‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
      have hr_nonneg : 0 ≤ r := by
        by_contra hneg
        push Not at hneg
        have hlt : r * ‖x₁ - x₂‖ ^ 2 < 0 := mul_neg_of_neg_of_pos hneg hxpos
        linarith [sq_nonneg ‖(x₁ - γ • (A x₁ - y)) - (x₂ - γ • (A x₂ - y))‖]
      have hrhs_sq : (Real.sqrt r * ‖x₁ - x₂‖) ^ 2 = r * ‖x₁ - x₂‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hr_nonneg]
      have hrhs_nonneg : 0 ≤ Real.sqrt r * ‖x₁ - x₂‖ :=
        mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
      nlinarith [norm_nonneg ((x₁ - γ • (A x₁ - y)) - (x₂ - γ • (A x₂ - y)))]

/-- **Zarantonello bijectivity theorem** (raw Lipschitz constant form): every `lam`-strongly
monotone (`0 < lam`) and globally `L`-Lipschitz operator on a complete real inner product space is
bijective. -/
theorem IsStronglyMonotoneOperator.bijective_of_norm_sub_le [CompleteSpace E] {lam L : ℝ}
    {A : E → E} (hA : IsStronglyMonotoneOperator lam A) (hlam : 0 < lam)
    (hLip : ∀ x y : E, ‖A x - A y‖ ≤ L * ‖x - y‖) :
    Function.Bijective A := by
  refine ⟨hA.injective hlam, fun y ↦ ?_⟩
  set γ : ℝ := lam / (L ^ 2 + 1)
  have hden : 0 < L ^ 2 + 1 := by positivity
  have hγ : 0 < γ := div_pos hlam hden
  have hγL : γ * L ^ 2 < 2 * lam := by
    dsimp only [γ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith [sq_nonneg L]
  have hcontract := hA.contractingWith_sub_smul_sub hLip hγ hγL y
  obtain ⟨x, hx, -⟩ := hcontract.exists_fixedPoint 0 (edist_ne_top 0 _)
  refine ⟨x, ?_⟩
  have hfix : x - γ • (A x - y) = x := hx
  have hsmul : γ • (A x - y) = 0 := sub_eq_self.mp hfix
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_left hγ.ne')

/-- **Zarantonello bijectivity theorem**: every `lam`-strongly monotone (`0 < lam`) and
`K`-Lipschitz operator on a complete real inner product space is bijective. -/
theorem IsStronglyMonotoneOperator.bijective_of_lipschitzWith [CompleteSpace E] {lam : ℝ}
    {K : ℝ≥0} {A : E → E} (hA : IsStronglyMonotoneOperator lam A) (hlam : 0 < lam)
    (hLip : LipschitzWith K A) :
    Function.Bijective A :=
  hA.bijective_of_norm_sub_le hlam fun x y ↦ by
    simpa only [dist_eq_norm] using hLip.dist_le_mul x y

/-- The bijection `E ≃ E` induced by a `lam`-strongly monotone (`0 < lam`) and `K`-Lipschitz
operator on a complete real inner product space via the Zarantonello theorem. -/
noncomputable def IsStronglyMonotoneOperator.toEquiv [CompleteSpace E] {lam : ℝ} {K : ℝ≥0}
    {A : E → E} (hA : IsStronglyMonotoneOperator lam A) (hlam : 0 < lam)
    (hLip : LipschitzWith K A) : E ≃ E :=
  Equiv.ofBijective A (hA.bijective_of_lipschitzWith hlam hLip)

/-- Definitional unfolding of `IsStronglyMonotoneOperator.toEquiv`. -/
theorem IsStronglyMonotoneOperator.toEquiv_def [CompleteSpace E] {lam : ℝ} {K : ℝ≥0} {A : E → E}
    (hA : IsStronglyMonotoneOperator lam A) (hlam : 0 < lam) (hLip : LipschitzWith K A) :
    hA.toEquiv hlam hLip = Equiv.ofBijective A (hA.bijective_of_lipschitzWith hlam hLip) :=
  rfl

/-- Evaluation of `IsStronglyMonotoneOperator.toEquiv` coincides with `A`. -/
@[simp]
theorem IsStronglyMonotoneOperator.toEquiv_apply [CompleteSpace E] {lam : ℝ} {K : ℝ≥0} {A : E → E}
    (hA : IsStronglyMonotoneOperator lam A) (hlam : 0 < lam) (hLip : LipschitzWith K A) (x : E) :
    hA.toEquiv hlam hLip x = A x :=
  rfl

/-- Right-inverse identity for `IsStronglyMonotoneOperator.toEquiv`. -/
theorem IsStronglyMonotoneOperator.apply_toEquiv_symm [CompleteSpace E] {lam : ℝ} {K : ℝ≥0}
    {A : E → E} (hA : IsStronglyMonotoneOperator lam A) (hlam : 0 < lam) (hLip : LipschitzWith K A)
    (y : E) :
    A ((hA.toEquiv hlam hLip).symm y) = y :=
  (hA.toEquiv hlam hLip).apply_symm_apply y

/-- Left-inverse identity for `IsStronglyMonotoneOperator.toEquiv`. -/
@[simp]
theorem IsStronglyMonotoneOperator.toEquiv_symm_apply [CompleteSpace E] {lam : ℝ} {K : ℝ≥0}
    {A : E → E} (hA : IsStronglyMonotoneOperator lam A) (hlam : 0 < lam) (hLip : LipschitzWith K A)
    (x : E) :
    (hA.toEquiv hlam hLip).symm (A x) = x :=
  (hA.toEquiv hlam hLip).symm_apply_apply x

/-- Quantitative `lam⁻¹`-Lipschitz norm bound for the inverse of a `lam`-strongly monotone
(`0 < lam`) and `K`-Lipschitz operator on a complete real inner product space. -/
theorem IsStronglyMonotoneOperator.norm_toEquiv_symm_sub_le [CompleteSpace E] {lam : ℝ} {K : ℝ≥0}
    {A : E → E} (hA : IsStronglyMonotoneOperator lam A) (hlam : 0 < lam) (hLip : LipschitzWith K A)
    (u v : E) :
    ‖(hA.toEquiv hlam hLip).symm u - (hA.toEquiv hlam hLip).symm v‖ ≤ lam⁻¹ * ‖u - v‖ := by
  have h := hA.mul_norm_sub_le ((hA.toEquiv hlam hLip).symm u) ((hA.toEquiv hlam hLip).symm v)
  rw [hA.apply_toEquiv_symm hlam hLip u, hA.apply_toEquiv_symm hlam hLip v] at h
  exact (le_inv_mul_iff₀ hlam).mpr h

/-- The inverse of a `lam`-strongly monotone (`0 < lam`) and `K`-Lipschitz operator on a complete
real inner product space is `Real.toNNReal lam⁻¹`-Lipschitz. -/
theorem IsStronglyMonotoneOperator.lipschitzWith_symm [CompleteSpace E] {lam : ℝ} {K : ℝ≥0}
    {A : E → E} (hA : IsStronglyMonotoneOperator lam A) (hlam : 0 < lam)
    (hLip : LipschitzWith K A) :
    LipschitzWith (Real.toNNReal lam⁻¹) (hA.toEquiv hlam hLip).symm := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [Real.coe_toNNReal lam⁻¹ (inv_nonneg.mpr hlam.le), dist_eq_norm, dist_eq_norm]
  exact hA.norm_toEquiv_symm_sub_le hlam hLip u v

/-- The inverse of a `lam`-strongly monotone (`0 < lam`) and `K`-Lipschitz (`0 < K`) operator on a
complete real inner product space is `(lam / (K : ℝ) ^ 2)`-strongly monotone. -/
theorem IsStronglyMonotoneOperator.isStronglyMonotoneOperator_symm [CompleteSpace E] {lam : ℝ}
    {K : ℝ≥0} {A : E → E} (hA : IsStronglyMonotoneOperator lam A) (hlam : 0 < lam)
    (hLip : LipschitzWith K A) (hK : 0 < K) :
    IsStronglyMonotoneOperator (lam / (K : ℝ) ^ 2) (hA.toEquiv hlam hLip).symm := by
  intro u v
  set x := (hA.toEquiv hlam hLip).symm u
  set y := (hA.toEquiv hlam hLip).symm v
  have hx : A x = u := hA.apply_toEquiv_symm hlam hLip u
  have hy : A y = v := hA.apply_toEquiv_symm hlam hLip v
  have hdist : ‖u - v‖ ≤ (K : ℝ) * ‖x - y‖ := by
    have h := hLip.dist_le_mul x y
    simpa only [dist_eq_norm, hx, hy] using h
  have hK_pos : 0 < (K : ℝ) := NNReal.coe_pos.mpr hK
  have hsq : ‖u - v‖ ^ 2 ≤ (K : ℝ) ^ 2 * ‖x - y‖ ^ 2 := by
    have h0 := norm_nonneg (u - v)
    nlinarith
  have hdiv : ‖u - v‖ ^ 2 / (K : ℝ) ^ 2 ≤ ‖x - y‖ ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos hK_pos)).mpr (by linarith)
  have hmono : lam * ‖x - y‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ := by
    have h := hA x y
    rwa [hx, hy, real_inner_comm] at h
  calc lam / (K : ℝ) ^ 2 * ‖u - v‖ ^ 2
      = lam * (‖u - v‖ ^ 2 / (K : ℝ) ^ 2) := by ring
    _ ≤ lam * ‖x - y‖ ^ 2 := mul_le_mul_of_nonneg_left hdiv hlam.le
    _ ≤ ⟪x - y, u - v⟫_ℝ := hmono

end Zarantonello

/-! ### Inverse Variational Inequalities, Projection Firm Non-Expansiveness, and He–Dong Theorem -/

namespace GameTheory

section InverseVariationalInequality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Hilbert metric projection onto any nonempty complete convex subset `K` of a real inner
product space is firmly nonexpansive. -/
theorem isFirmlyNonexpansive_hilbertProjection (K : Set E) (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) :
    IsFirmlyNonexpansive (hilbertProjection K hne hcomp hconv) := by
  rw [isFirmlyNonexpansive_iff_isCocoercive_one, isCocoercive_iff]
  intro z₁ z₂
  simpa only [one_mul, real_inner_comm (z₁ - z₂)] using
    norm_hilbertProjection_sub_sq_le_inner hne hcomp hconv z₁ z₂

/-- A point `x : E` solves the inverse variational inequality `IVI(K, B)` on `K : Set E` for an
operator `B : E → E` if `B x ∈ K` and `0 ≤ inner ℝ x (y - B x)` for all `y ∈ K`. -/
def IsInverseVariationalInequalitySol (K : Set E) (B : E → E) (x : E) : Prop :=
  B x ∈ K ∧ ∀ y ∈ K, 0 ≤ inner ℝ x (y - B x)

/-- Definitional equality for `GameTheory.IsInverseVariationalInequalitySol`. -/
lemma isInverseVariationalInequalitySol_def (K : Set E) (B : E → E) (x : E) :
    IsInverseVariationalInequalitySol K B x = (B x ∈ K ∧ ∀ y ∈ K, 0 ≤ inner ℝ x (y - B x)) :=
  rfl

/-- Logical equivalence unfolding `GameTheory.IsInverseVariationalInequalitySol`. -/
@[simp, grind =]
lemma isInverseVariationalInequalitySol_iff {K : Set E} {B : E → E} {x : E} :
    IsInverseVariationalInequalitySol K B x ↔ B x ∈ K ∧ ∀ y ∈ K, 0 ≤ inner ℝ x (y - B x) :=
  Iff.rfl

/-- For any solution `x` of `IVI(K, B)`, the image `B x` lies in `K`. -/
lemma IsInverseVariationalInequalitySol.apply_mem {K : Set E} {B : E → E} {x : E}
    (h : IsInverseVariationalInequalitySol K B x) : B x ∈ K :=
  h.1

/-- Any solution `x` of `IVI(K, B)` satisfies `0 ≤ inner ℝ x (y - B x)` for every `y ∈ K`. -/
lemma IsInverseVariationalInequalitySol.inner_nonneg {K : Set E} {B : E → E} {x y : E}
    (h : IsInverseVariationalInequalitySol K B x) (hy : y ∈ K) : 0 ≤ inner ℝ x (y - B x) :=
  h.2 y hy

/-- Projected fixed-point characterization of inverse variational inequalities: for any step size
`0 < γ`, `x` solves `IVI(K, B)` on a nonempty complete convex set `K` if and only if
`hilbertProjection K hne hcomp hconv (B x - γ • x) = B x`. -/
theorem isInverseVariationalInequalitySol_iff_hilbertProjection_eq {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {B : E → E} {γ : ℝ} (hγ : 0 < γ) {x : E} :
    IsInverseVariationalInequalitySol K B x ↔
      hilbertProjection K hne hcomp hconv (B x - γ • x) = B x := by
  rw [isInverseVariationalInequalitySol_iff, eq_comm, eq_hilbertProjection_iff hne hcomp hconv]
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left, neg_nonpos]
  exact (mul_nonneg_iff_of_pos_left hγ).symm

/-- Equivalence between an inverse variational inequality for a bijection `e : E ≃ E` and the
Stampacchia variational inequality for `e.symm` evaluated at `e x`. -/
theorem isInverseVariationalInequalitySol_iff_isVariationalInequalitySol {K : Set E}
    (e : E ≃ E) {x : E} :
    IsInverseVariationalInequalitySol K e x ↔ IsVariationalInequalitySol K e.symm (e x) := by
  simp [isInverseVariationalInequalitySol_iff, isVariationalInequalitySol_iff]

/-- Uniqueness of inverse variational inequality solutions for strongly monotone operators: if `B`
is `lam`-strongly monotone with `0 < lam`, any two solutions of `IVI(K, B)` are equal. -/
theorem eq_of_isInverseVariationalInequalitySol_of_isStronglyMonotoneOperator {K : Set E}
    {B : E → E} {lam : ℝ} (hlam : 0 < lam) (hstrong : IsStronglyMonotoneOperator lam B)
    {x₁ x₂ : E} (hx₁ : IsInverseVariationalInequalitySol K B x₁)
    (hx₂ : IsInverseVariationalInequalitySol K B x₂) :
    x₁ = x₂ := by
  have h₁ := hx₁.inner_nonneg hx₂.apply_mem
  have h₂ := hx₂.inner_nonneg hx₁.apply_mem
  have hneg : B x₂ - B x₁ = -(B x₁ - B x₂) := by abel
  rw [hneg, inner_neg_right] at h₁
  have hsum : ⟪B x₁ - B x₂, x₁ - x₂⟫_ℝ ≤ 0 := by
    rw [real_inner_comm, inner_sub_left]
    linarith
  have hsq : lam * ‖x₁ - x₂‖ ^ 2 ≤ 0 := (hstrong x₁ x₂).trans hsum
  have hnorm_sq : ‖x₁ - x₂‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hsq hlam
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (x₁ - x₂)]))

/-- **He–Dong existence and uniqueness theorem** for inverse variational inequalities: if `K` is a
nonempty closed convex subset of a complete real inner product space `E` and `B : E → E` is
`lam`-strongly monotone (`0 < lam`) and `L`-Lipschitz, then `IVI(K, B)` admits a unique solution. -/
theorem existsUnique_isInverseVariationalInequalitySol_of_stronglyMonotone [CompleteSpace E]
    {K : Set E} (hne : K.Nonempty) (hclosed : IsClosed K) (hconv : Convex ℝ K)
    {B : E → E} {lam : ℝ} {L : ℝ≥0} (hlam : 0 < lam)
    (hstrong : IsStronglyMonotoneOperator lam B) (hlip : LipschitzWith L B) :
    ∃! x, IsInverseVariationalInequalitySol K B x := by
  by_cases hsub : Subsingleton E
  · obtain ⟨x₀, hx₀⟩ := hne
    refine ⟨x₀, ⟨?_, fun y _ ↦ ?_⟩, fun y _ ↦ Subsingleton.elim y x₀⟩
    · rwa [Subsingleton.elim (B x₀) x₀]
    · rw [Subsingleton.elim y (B x₀), sub_self, inner_zero_right]
  · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
    have hlam_le_L : lam ≤ (L : ℝ) := hstrong.le_of_lipschitzWith hlip
    have hL_pos_real : 0 < (L : ℝ) := lt_of_lt_of_le hlam hlam_le_L
    have hL_pos : 0 < L := NNReal.coe_pos.mp hL_pos_real
    let e : E ≃ E := hstrong.toEquiv hlam hlip
    have hinv_strong : IsStronglyMonotoneOperator (lam / (L : ℝ) ^ 2) e.symm :=
      hstrong.isStronglyMonotoneOperator_symm hlam hlip hL_pos
    have hα_pos : 0 < lam / (L : ℝ) ^ 2 := div_pos hlam (sq_pos_of_pos hL_pos_real)
    have hα_le : lam / (L : ℝ) ^ 2 ≤ lam⁻¹ := by
      rw [div_le_iff₀ (sq_pos_of_pos hL_pos_real), inv_mul_eq_div, le_div_iff₀ hlam]
      nlinarith
    have hvi_strong : IsStronglyMonotoneOperatorOn K (lam / (L : ℝ) ^ 2) e.symm :=
      fun u _ v _ ↦ hinv_strong u v
    have hvi_lip : ∀ u ∈ K, ∀ v ∈ K, ‖e.symm u - e.symm v‖ ≤ lam⁻¹ * ‖u - v‖ :=
      fun u _ v _ ↦ hstrong.norm_toEquiv_symm_sub_le hlam hlip u v
    obtain ⟨u_star, hu_vi, hu_uniq⟩ :=
      existsUnique_isVariationalInequalitySol_of_stronglyMonotone hne hclosed.isComplete hconv
        hα_pos hα_le hvi_strong hvi_lip
    refine ⟨e.symm u_star, ?_, fun x hx ↦ ?_⟩
    · have hiff := isInverseVariationalInequalitySol_iff_isVariationalInequalitySol
        (K := K) e (x := e.symm u_star)
      exact hiff.mpr (by simpa only [Equiv.apply_symm_apply] using hu_vi)
    · have hx_vi : IsVariationalInequalitySol K e.symm (e x) :=
        (isInverseVariationalInequalitySol_iff_isVariationalInequalitySol (K := K) e).mp hx
      have heq : e x = u_star := hu_uniq (e x) hx_vi
      simp only [← heq, Equiv.symm_apply_apply]

/-- **He–Dong existence and uniqueness theorem** (raw Lipschitz constant form): if `K` is a nonempty
closed convex subset of a complete real inner product space `E` and `B : E → E` is `lam`-strongly
monotone (`0 < lam`) and satisfies `‖B x - B y‖ ≤ L * ‖x - y‖` for all `x, y`, then `IVI(K, B)`
admits a unique solution. -/
theorem existsUnique_isInverseVariationalInequalitySol_of_norm_sub_le [CompleteSpace E]
    {K : Set E} (hne : K.Nonempty) (hclosed : IsClosed K) (hconv : Convex ℝ K)
    {B : E → E} {lam L : ℝ} (hlam : 0 < lam)
    (hstrong : IsStronglyMonotoneOperator lam B) (hlip : ∀ x y : E, ‖B x - B y‖ ≤ L * ‖x - y‖) :
    ∃! x, IsInverseVariationalInequalitySol K B x := by
  by_cases hsub : Subsingleton E
  · obtain ⟨x₀, hx₀⟩ := hne
    refine ⟨x₀, ⟨?_, fun y _ ↦ ?_⟩, fun y _ ↦ Subsingleton.elim y x₀⟩
    · rwa [Subsingleton.elim (B x₀) x₀]
    · rw [Subsingleton.elim y (B x₀), sub_self, inner_zero_right]
  · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
    have hL_nonneg : 0 ≤ L := le_trans hlam.le (hstrong.le_of_norm_sub_le hlip)
    have hLipWith : LipschitzWith (Real.toNNReal L) B := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [Real.coe_toNNReal L hL_nonneg, dist_eq_norm, dist_eq_norm]
      exact hlip x y
    exact existsUnique_isInverseVariationalInequalitySol_of_stronglyMonotone hne hclosed hconv
      hlam hstrong hLipWith

end InverseVariationalInequality

end GameTheory

/-! ### Sequential Weak Continuity and Hilbert-Space Weak Convergence Bridges -/

section WeakSeqContinuous

section Additive

variable {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]

/-- A map `T : E → E` is *sequentially weakly continuous* (weak-to-weak sequentially continuous)
if `toWeakSpace ℝ E (T (u n)) → toWeakSpace ℝ E (T x)` whenever
`toWeakSpace ℝ E (u n) → toWeakSpace ℝ E x`. -/
def IsWeakSeqContinuous (T : E → E) : Prop :=
  ∀ (u : ℕ → E) (x : E),
    Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) →
      Tendsto (fun n ↦ toWeakSpace ℝ E (T (u n))) atTop (𝓝 (toWeakSpace ℝ E (T x)))

/-- Definitional equality for `IsWeakSeqContinuous`. -/
theorem isWeakSeqContinuous_def (T : E → E) :
    IsWeakSeqContinuous T =
      (∀ (u : ℕ → E) (x : E),
        Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) →
          Tendsto (fun n ↦ toWeakSpace ℝ E (T (u n))) atTop (𝓝 (toWeakSpace ℝ E (T x)))) :=
  rfl

/-- Logical equivalence unfolding `IsWeakSeqContinuous`. -/
@[simp, grind =]
theorem isWeakSeqContinuous_iff {T : E → E} :
    IsWeakSeqContinuous T ↔
      ∀ (u : ℕ → E) (x : E),
        Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) →
          Tendsto (fun n ↦ toWeakSpace ℝ E (T (u n))) atTop (𝓝 (toWeakSpace ℝ E (T x))) :=
  Iff.rfl

/-- The identity map is sequentially weakly continuous. -/
theorem isWeakSeqContinuous_id : IsWeakSeqContinuous (id : E → E) :=
  fun _ _ h ↦ h

/-- Every constant map is sequentially weakly continuous. -/
theorem isWeakSeqContinuous_const (c : E) : IsWeakSeqContinuous (fun _ : E ↦ c) :=
  fun _ _ _ ↦ tendsto_const_nhds

/-- Pointwise sums of sequentially weakly continuous maps are sequentially weakly continuous. -/
theorem IsWeakSeqContinuous.add {S T : E → E} (hS : IsWeakSeqContinuous S)
    (hT : IsWeakSeqContinuous T) : IsWeakSeqContinuous (fun x ↦ S x + T x) := by
  intro u x hu
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro f
  have hSf := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (hS u x hu)) f
  have hTf := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (hT u x hu)) f
  simpa only [map_add] using hSf.add hTf

/-- Constant scalar multiples of sequentially weakly continuous maps are sequentially weakly
continuous. -/
theorem IsWeakSeqContinuous.const_smul {T : E → E} (hT : IsWeakSeqContinuous T) (c : ℝ) :
    IsWeakSeqContinuous (fun x ↦ c • T x) := by
  intro u x hu
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro f
  have hTf := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (hT u x hu)) f
  simpa only [map_smul, smul_eq_mul] using hTf.const_mul c

/-- Compositions of sequentially weakly continuous maps are sequentially weakly continuous. -/
theorem IsWeakSeqContinuous.comp {S T : E → E} (hS : IsWeakSeqContinuous S)
    (hT : IsWeakSeqContinuous T) : IsWeakSeqContinuous (S ∘ T) :=
  fun u x hu ↦ hS (fun n ↦ T (u n)) (T x) (hT u x hu)

/-- Every continuous linear operator `A : E →L[ℝ] E` is sequentially weakly continuous. -/
theorem ContinuousLinearMap.isWeakSeqContinuous (A : E →L[ℝ] E) :
    IsWeakSeqContinuous A := by
  intro u x hu
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro f
  exact (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu) (f.comp A)

end Additive

section Group

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Negations of sequentially weakly continuous maps are sequentially weakly continuous. -/
theorem IsWeakSeqContinuous.neg {T : E → E} (hT : IsWeakSeqContinuous T) :
    IsWeakSeqContinuous (fun x ↦ -T x) := by
  intro u x hu
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro f
  have hTf := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (hT u x hu)) f
  simpa only [map_neg] using hTf.neg

/-- Pointwise differences of sequentially weakly continuous maps are sequentially weakly
continuous. -/
theorem IsWeakSeqContinuous.sub {S T : E → E} (hS : IsWeakSeqContinuous S)
    (hT : IsWeakSeqContinuous T) : IsWeakSeqContinuous (fun x ↦ S x - T x) := by
  simpa only [sub_eq_add_neg] using hS.add hT.neg

end Group

section HilbertWeakBridges

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Weak convergence in a real inner product space implies convergence of inner products against
every fixed vector `y : E`. -/
theorem tendsto_inner_of_tendsto_toWeakSpace {α : Type*} {l : Filter α} {u : α → E} {x : E}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) l (𝓝 (toWeakSpace ℝ E x))) (y : E) :
    Tendsto (fun n ↦ ⟪y, u n⟫_ℝ) l (𝓝 ⟪y, x⟫_ℝ) :=
  (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu) (innerSL ℝ y)

/-- **Riesz inner-product characterization of weak convergence**: in a complete real inner product
space `E`, a family converges weakly to `x` if and only if `⟪y, u n⟫_ℝ` converges to `⟪y, x⟫_ℝ`
for every `y : E`. -/
theorem tendsto_toWeakSpace_iff_forall_inner_tendsto [CompleteSpace E] {α : Type*} {l : Filter α}
    {u : α → E} {x : E} :
    Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) l (𝓝 (toWeakSpace ℝ E x)) ↔
      ∀ y : E, Tendsto (fun n ↦ ⟪y, u n⟫_ℝ) l (𝓝 ⟪y, x⟫_ℝ) := by
  refine ⟨fun hu y ↦ tendsto_inner_of_tendsto_toWeakSpace hu y, fun h ↦ ?_⟩
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro f
  simpa only [InnerProductSpace.toDual_symm_apply] using
    h ((InnerProductSpace.toDual ℝ E).symm f)

/-- **Hilbert-space weak sequential compactness**: every norm-bounded sequence in a complete real
inner product space admits a weakly convergent subsequence. -/
theorem exists_subseq_tendsto_toWeakSpace_of_isBounded [CompleteSpace E] {u : ℕ → E}
    (hu : Bornology.IsBounded (Set.range u)) :
    ∃ x : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ E (u (φ k))) atTop (𝓝 (toWeakSpace ℝ E x)) := by
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcomp : IsCompact (closure (toWeakSpace ℝ E '' Set.range u)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hu
  exact TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun n ↦ Set.mem_range_self n

/-- **Urysohn weak convergence criterion**: in a complete real inner product space, a norm-bounded
sequence whose weakly convergent subsequences all have the same limit `x` converges weakly to
`x`. -/
theorem tendsto_toWeakSpace_of_isBounded_of_subseq_eq [CompleteSpace E] {u : ℕ → E} {x : E}
    (hu : Bornology.IsBounded (Set.range u))
    (hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ z : E,
      Tendsto (fun k ↦ toWeakSpace ℝ E (u (φ k))) atTop (𝓝 (toWeakSpace ℝ E z)) → z = x) :
    Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) := by
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcomp : IsCompact (closure (toWeakSpace ℝ E '' Set.range u)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hu
  refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
  obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
  obtain ⟨z, τ, hτ, hlim_z⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
      (u := fun k ↦ u (ν (σ k))) fun k ↦ Set.mem_range_self _
  have hz_eq : z = x := hcluster (fun k ↦ ν (σ (τ k))) (hνσ.comp hτ) z hlim_z
  exact ⟨fun k ↦ σ (τ k), hz_eq ▸ hlim_z⟩

end HilbertWeakBridges

end WeakSeqContinuous

/-! ### Nontrivial Positive, Negative, and Sharpness Witnesses -/

section Witnesses

namespace GameTheory

/-- Exact characterization of `IVI([0, ∞), id)` on `ℝ`: `0` is the unique solution. -/
theorem isInverseVariationalInequalitySol_Ici_id_iff {x : ℝ} :
    IsInverseVariationalInequalitySol (Set.Ici (0 : ℝ)) id x ↔ x = 0 := by
  rw [isInverseVariationalInequalitySol_iff]
  refine ⟨fun ⟨hx, hvi⟩ ↦ ?_, ?_⟩
  · have h0 : 0 ≤ (0 - x) * x := by
      simpa [RCLike.inner_apply] using hvi 0 (le_refl (0 : ℝ))
    have hx_nonneg : 0 ≤ x := hx
    nlinarith
  · rintro rfl
    exact ⟨le_refl (0 : ℝ), fun y _ ↦ by simp⟩

/-- Active positive witness for `GameTheory.IsInverseVariationalInequalitySol`: `0` solves
`IVI([0, ∞), id)` on `ℝ`. -/
theorem isInverseVariationalInequalitySol_Ici_id_zero :
    IsInverseVariationalInequalitySol (Set.Ici (0 : ℝ)) id 0 :=
  isInverseVariationalInequalitySol_Ici_id_iff.mpr rfl

/-- Negative witness for `GameTheory.IsInverseVariationalInequalitySol`: `1` does not solve
`IVI([0, ∞), id)` on `ℝ`. -/
theorem not_isInverseVariationalInequalitySol_Ici_id_one :
    ¬ IsInverseVariationalInequalitySol (Set.Ici (0 : ℝ)) id 1 := by
  rw [isInverseVariationalInequalitySol_Ici_id_iff]
  norm_num

/-- Nonzero boundary positive witness for `GameTheory.IsInverseVariationalInequalitySol`: `1` solves
`IVI([0, ∞), fun x ↦ x - 1)` on `ℝ`. -/
theorem isInverseVariationalInequalitySol_Ici_sub_one_one :
    IsInverseVariationalInequalitySol (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x - 1) 1 := by
  rw [isInverseVariationalInequalitySol_iff]
  refine ⟨by norm_num, fun y hy ↦ ?_⟩
  have hy0 : 0 ≤ y := hy
  simp only [sub_self, sub_zero, RCLike.inner_apply, conj_trivial, mul_one]
  exact hy0

/-- Negative witness for `IVI([0, ∞), fun x ↦ x - 1)` on `ℝ`: `2` fails the variational
inequality despite satisfying `2 - 1 ∈ [0, ∞)`. -/
theorem not_isInverseVariationalInequalitySol_Ici_sub_one_two :
    ¬ IsInverseVariationalInequalitySol (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x - 1) 2 := by
  intro h
  have h0 := h.inner_nonneg (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) by norm_num)
  simp only [RCLike.inner_apply, conj_trivial] at h0
  norm_num at h0

/-- Sharpness witness for strong monotonicity in uniqueness of inverse variational inequalities:
for the monotone `0`-Lipschitz zero operator on `ℝ`, every nonnegative real solves
`IVI([0, ∞), 0)`, so uniqueness fails without `0 < lam`. -/
theorem isInverseVariationalInequalitySol_Ici_zero_iff {x : ℝ} :
    IsInverseVariationalInequalitySol (Set.Ici (0 : ℝ)) (fun _ : ℝ ↦ (0 : ℝ)) x ↔ 0 ≤ x := by
  rw [isInverseVariationalInequalitySol_iff]
  refine ⟨fun ⟨_, hvi⟩ ↦ ?_, fun hx ↦ ⟨le_refl (0 : ℝ), fun y hy ↦ ?_⟩⟩
  · have h1 := hvi 1 (by norm_num)
    simpa [RCLike.inner_apply] using h1
  · have hy0 : 0 ≤ y := hy
    simpa [RCLike.inner_apply] using mul_nonneg hy0 hx

end GameTheory

/-- Negative witness for `IsWeakSeqContinuous`: the indicator `fun x : ℝ ↦ if x = 0 then 0 else 1`
is not sequentially weakly continuous on `ℝ`. -/
theorem not_isWeakSeqContinuous_indicator_ne_zero :
    ¬ IsWeakSeqContinuous (fun x : ℝ ↦ if x = 0 then (0 : ℝ) else 1) := by
  intro hcont
  let u : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hu_norm : Tendsto u atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ ℝ (u n)) atTop (𝓝 (toWeakSpace ℝ ℝ 0)) :=
    ((toWeakSpaceCLM ℝ ℝ).continuous.tendsto 0).comp hu_norm
  have hT_weak := hcont u 0 hu_weak
  have hT_id := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hT_weak)
    (ContinuousLinearMap.id ℝ ℝ)
  have hconst : Tendsto (fun n : ℕ ↦ if u n = 0 then (0 : ℝ) else 1) atTop (𝓝 (1 : ℝ)) := by
    have heq : (fun n : ℕ ↦ if u n = 0 then (0 : ℝ) else 1) = fun _ ↦ (1 : ℝ) := by
      funext n
      have hpos : 0 < u n := Nat.one_div_pos_of_nat
      simp [hpos.ne']
    rw [heq]
    exact tendsto_const_nhds
  have hzero : Tendsto (fun n : ℕ ↦ if u n = 0 then (0 : ℝ) else 1) atTop (𝓝 (0 : ℝ)) := by
    simpa using hT_id
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique hconst hzero
  norm_num at h10

end Witnesses
