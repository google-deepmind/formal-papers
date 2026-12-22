module

public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Order.SaddlePoint

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Cocoercive Finite-Sum Operators, Variational Inequalities, and Bilinear Saddle Points

General theory for finite-sum cocoercive operators, unconstrained variational inequality
equivalences, convex-concave saddle-point gradient equivalences, and strongly monotone cocoercive
bilinear saddle-point operators in real Hilbert spaces:

1. **Inverse-modulus cocoercivity and finite-sum averaging**: equivalence `isCocoercive_inv_iff`
   relating `IsCocoercive (1 / ℓ) T` to the squared-norm bound `‖T x - T y‖ ^ 2 ≤ ℓ * ⟪T x - T y,
   x - y⟫_ℝ`, Jensen-type norm-averaging bound `norm_finset_avg_sq_le`, preservation of
   cocoercivity under `Finset` and `Fintype` averaging (`norm_avg_sub_sq_le_of_cocoercive`,
   `IsCocoercive.finset_avg`, `IsCocoercive.fintype_avg`), and positivity and modulus comparison
   `μ ≤ ℓ` against `μ`-strong monotonicity (`pos_and_le_of_isStronglyMonotone_of_cocoercive` and
   its `Finset`/`Fintype` average forms).
2. **Unconstrained variational inequalities and convex-concave saddle-point operators**:
   equivalence `GameTheory.isVariationalInequalitySol_univ_iff_eq_zero` between unconstrained
   variational inequality solutions and zeros of the operator, the product saddle-point gradient
   operator `Optimization.saddleGradOp`, and the characterization
   `Optimization.isSaddlePointOn_univ_iff_saddleGradOp_eq_zero` equating global saddle points of
   convex-concave functions with zeros of `saddleGradOp`.
3. **Strongly monotone cocoercive bilinear saddle-point operators**: the regularized bilinear
   saddle-point objective `Optimization.bilinearSaddleObj` and operator
   `Optimization.bilinearSaddleOp` on `WithLp 2 (H₁ × H₂)` for a bounded linear coupling
   `A : H₂ →L[ℝ] H₁`, partial gradient formulas, convexity/concavity, exact inner-product and
   squared-norm identities, `lam`-strong monotonicity
   (`Optimization.isStronglyMonotoneOperator_bilinearSaddleOp`),
   `(lam + ‖A‖ ^ 2 / lam)`-cocoercivity (`Optimization.isCocoercive_bilinearSaddleOp`), and
   finite-dimensional matrix specializations `Optimization.matrixBilinearSaddleObj` and
   `Optimization.matrixBilinearSaddleOp`.
4. **Nontrivial positive and sharpness witnesses**: concrete nonzero coupled Hilbert-space and
   `2 × 2` matrix saddle-point witnesses, failure of cocoercivity and strong monotonicity at
   `lam = 0`, and non-cocoercivity of the monotone `1`-Lipschitz rotation `GameTheory.planarSkew`
   (`not_isCocoercive_planarSkew`).

## Main declarations

- `isCocoercive_inv_iff`, `norm_finset_avg_sq_le`, `norm_avg_sub_sq_le_of_cocoercive`,
  `IsCocoercive.finset_avg`, `IsCocoercive.fintype_avg`, `isCocoercive_inv_finset_avg`,
  `isCocoercive_inv_fintype_avg`, `nonempty_of_isStronglyMonotoneOperator_finset_avg`,
  `pos_and_le_of_isStronglyMonotone_of_cocoercive`,
  `pos_and_le_of_isStronglyMonotone_of_cocoercive_avg`,
  `pos_and_le_of_isStronglyMonotone_of_cocoercive_fintype_avg`.
- `GameTheory.isVariationalInequalitySol_univ_iff_eq_zero`, `isSaddlePointOn_univ_iff`.
- `Optimization.saddleGradOp`, `Optimization.saddleGradOp_def`, `Optimization.saddleGradOp_apply`,
  `Optimization.saddleGradOp_fst`, `Optimization.saddleGradOp_snd`,
  `Optimization.saddleGradOp_eq_zero_iff`,
  `Optimization.isSaddlePointOn_univ_iff_saddleGradOp_eq_zero`,
  `Optimization.isVariationalInequalitySol_univ_saddleGradOp_iff_isSaddlePointOn`.
- `Optimization.bilinearSaddleObj`, `Optimization.bilinearSaddleObj_def`,
  `Optimization.bilinearSaddleObj_zero`, `Optimization.bilinearSaddleOp`,
  `Optimization.bilinearSaddleOp_def`, `Optimization.bilinearSaddleOp_apply`,
  `Optimization.bilinearSaddleOp_fst`, `Optimization.bilinearSaddleOp_snd`,
  `Optimization.bilinearSaddleOp_sub`, `Optimization.hasGradientAt_bilinearSaddleObj_fst`,
  `Optimization.hasGradientAt_bilinearSaddleObj_snd`,
  `Optimization.strongConvexOn_bilinearSaddleObj_fst`,
  `Optimization.convexOn_bilinearSaddleObj_fst`,
  `Optimization.strongConvexOn_neg_bilinearSaddleObj_snd`,
  `Optimization.concaveOn_bilinearSaddleObj_snd`, `Optimization.bilinearSaddleOp_eq_saddleGradOp`,
  `Optimization.isSaddlePointOn_univ_iff_bilinearSaddleOp_eq_zero`,
  `Optimization.isVariationalInequalitySol_univ_bilinearSaddleOp_iff_isSaddlePointOn`,
  `Optimization.inner_bilinearSaddleOp_sub`,
  `Optimization.isStronglyMonotoneOperator_bilinearSaddleOp`,
  `Optimization.norm_bilinearSaddleOp_sub_sq_eq`,
  `Optimization.norm_bilinearSaddleOp_sub_sq_le`, `Optimization.lipschitzWith_bilinearSaddleOp`,
  `Optimization.isCocoercive_bilinearSaddleOp`.
- `Optimization.matrixBilinearSaddleObj`, `Optimization.matrixBilinearSaddleObj_def`,
  `Optimization.matrixBilinearSaddleOp`, `Optimization.matrixBilinearSaddleOp_def`,
  `Optimization.matrixBilinearSaddleOp_apply`, `Optimization.matrixBilinearSaddleOp_fst`,
  `Optimization.matrixBilinearSaddleOp_snd`,
  `Optimization.matrixBilinearSaddleObj_eq_bilinearSaddleObj`,
  `Optimization.matrixBilinearSaddleOp_eq_bilinearSaddleOp`,
  `Optimization.isStronglyMonotoneOperator_matrixBilinearSaddleOp`,
  `Optimization.isCocoercive_matrixBilinearSaddleOp`,
  `Optimization.isSaddlePointOn_univ_iff_matrixBilinearSaddleOp_eq_zero`.
- `Optimization.exists_nontrivial_bilinearSaddleOp_witness`,
  `Optimization.not_isCocoercive_bilinearSaddleOp_zero`,
  `Optimization.not_isStronglyMonotoneOperator_bilinearSaddleOp_zero`,
  `isMonotoneOperator_planarSkew`, `not_isCocoercive_planarSkew`,
  `not_isStronglyMonotoneOperator_planarSkew`,
  `Optimization.matrixBilinearSaddleOp_fin_two_witness`.

## References

* Daniil Medyakov, Gleb Molodtsov, Aleksandr Beznosikov, *Effective Method with Compression for
  Distributed and Federated Cocoercive Variational Inequalities*, arXiv:2412.14935 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace Matrix NNReal RealInnerProductSpace

/-! ### Inverse-Modulus Cocoercivity and Finite-Sum Averaging -/

section CocoerciveAveraging

/-- For `0 < ℓ`, `(1 / ℓ)`-cocoercivity of `T : E → E` is equivalent to the inequality
`‖T x - T y‖ ^ 2 ≤ ℓ * ⟪T x - T y, x - y⟫_ℝ` for all `x, y : E`. -/
theorem isCocoercive_inv_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ℓ : ℝ} (hℓ : 0 < ℓ) {T : E → E} :
    IsCocoercive (1 / ℓ) T ↔ ∀ x y : E, ‖T x - T y‖ ^ 2 ≤ ℓ * ⟪T x - T y, x - y⟫_ℝ := by
  rw [isCocoercive_iff]
  refine forall₂_congr fun x y ↦ ?_
  rw [one_div, inv_mul_le_iff₀ hℓ]

/-- Squared-norm Jensen inequality for finite `Finset` averages in any real seminormed space:
`‖(s.card : ℝ)⁻¹ • ∑ i ∈ s, v i‖ ^ 2 ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, ‖v i‖ ^ 2`. -/
theorem norm_finset_avg_sq_le {ι G : Type*} [SeminormedAddCommGroup G] [NormedSpace ℝ G]
    (s : Finset ι) (v : ι → G) :
    ‖(s.card : ℝ)⁻¹ • ∑ i ∈ s, v i‖ ^ 2 ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, ‖v i‖ ^ 2 := by
  by_cases hs : s.Nonempty
  · have hcard : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
    have hsum_sq : ‖∑ i ∈ s, v i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖v i‖ ^ 2 := by
      have htri : ‖∑ i ∈ s, v i‖ ^ 2 ≤ (∑ i ∈ s, ‖v i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s v) 2
      exact htri.trans sq_sum_le_card_mul_sum_sq
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    calc (s.card : ℝ)⁻¹ ^ 2 * ‖∑ i ∈ s, v i‖ ^ 2
        ≤ (s.card : ℝ)⁻¹ ^ 2 * ((s.card : ℝ) * ∑ i ∈ s, ‖v i‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_sq (by positivity)
      _ = (s.card : ℝ)⁻¹ * ∑ i ∈ s, ‖v i‖ ^ 2 := by field_simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp

section InnerProductAvg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A uniform `Finset` average of operators satisfying `‖F i x - F i y‖ ^ 2 ≤ ℓ * ⟪F i x - F i y,
x - y⟫_ℝ` satisfies the same `ℓ`-cocoercivity bound. -/
theorem norm_avg_sub_sq_le_of_cocoercive {ι : Type*} (s : Finset ι) {ℓ : ℝ} {F : ι → E → E}
    (hF : ∀ i ∈ s, ∀ x y : E, ‖F i x - F i y‖ ^ 2 ≤ ℓ * ⟪F i x - F i y, x - y⟫_ℝ)
    (x y : E) :
    ‖((s.card : ℝ)⁻¹ • ∑ i ∈ s, F i x) - ((s.card : ℝ)⁻¹ • ∑ i ∈ s, F i y)‖ ^ 2 ≤
      ℓ * ⟪((s.card : ℝ)⁻¹ • ∑ i ∈ s, F i x) - ((s.card : ℝ)⁻¹ • ∑ i ∈ s, F i y), x - y⟫_ℝ := by
  have hsub : ((s.card : ℝ)⁻¹ • ∑ i ∈ s, F i x) - ((s.card : ℝ)⁻¹ • ∑ i ∈ s, F i y) =
      (s.card : ℝ)⁻¹ • ∑ i ∈ s, (F i x - F i y) := by
    rw [← smul_sub, ← Finset.sum_sub_distrib]
  rw [hsub]
  calc ‖(s.card : ℝ)⁻¹ • ∑ i ∈ s, (F i x - F i y)‖ ^ 2
      ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, ‖F i x - F i y‖ ^ 2 :=
          norm_finset_avg_sq_le s (fun i ↦ F i x - F i y)
    _ ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, ℓ * ⟪F i x - F i y, x - y⟫_ℝ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ hF i hi x y) (by positivity)
    _ = ℓ * ⟪(s.card : ℝ)⁻¹ • ∑ i ∈ s, (F i x - F i y), x - y⟫_ℝ := by
          rw [real_inner_smul_left, sum_inner, ← Finset.mul_sum]
          ring

/-- `Finset` averaging preserves `β`-cocoercivity whenever `0 ≤ β`. -/
theorem IsCocoercive.finset_avg {ι : Type*} (s : Finset ι) {β : ℝ} (hβ : 0 ≤ β)
    {F : ι → E → E} (hF : ∀ i ∈ s, IsCocoercive β (F i)) :
    IsCocoercive β (fun x ↦ (s.card : ℝ)⁻¹ • ∑ i ∈ s, F i x) := by
  rw [isCocoercive_iff]
  intro x y
  have hsub : ((s.card : ℝ)⁻¹ • ∑ i ∈ s, F i x) - ((s.card : ℝ)⁻¹ • ∑ i ∈ s, F i y) =
      (s.card : ℝ)⁻¹ • ∑ i ∈ s, (F i x - F i y) := by
    rw [← smul_sub, ← Finset.sum_sub_distrib]
  rw [hsub]
  calc β * ‖(s.card : ℝ)⁻¹ • ∑ i ∈ s, (F i x - F i y)‖ ^ 2
      ≤ β * ((s.card : ℝ)⁻¹ * ∑ i ∈ s, ‖F i x - F i y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (norm_finset_avg_sq_le s (fun i ↦ F i x - F i y)) hβ
    _ = (s.card : ℝ)⁻¹ * ∑ i ∈ s, β * ‖F i x - F i y‖ ^ 2 := by
          rw [← mul_assoc, mul_comm β (s.card : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
    _ ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, ⟪F i x - F i y, x - y⟫_ℝ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) (by positivity)
          exact (isCocoercive_iff.mp (hF i hi)) x y
    _ = ⟪(s.card : ℝ)⁻¹ • ∑ i ∈ s, (F i x - F i y), x - y⟫_ℝ := by
          rw [real_inner_smul_left, sum_inner]

/-- `Fintype` averaging preserves `β`-cocoercivity whenever `0 ≤ β`. -/
theorem IsCocoercive.fintype_avg {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 ≤ β)
    {F : ι → E → E} (hF : ∀ i : ι, IsCocoercive β (F i)) :
    IsCocoercive β (fun x ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, F i x) := by
  simpa only [Finset.card_univ] using IsCocoercive.finset_avg Finset.univ hβ fun i _ ↦ hF i

/-- Inverse-modulus form of `IsCocoercive.finset_avg` for `0 < ℓ`: the `Finset` average of
operators satisfying `‖F i x - F i y‖ ^ 2 ≤ ℓ * ⟪F i x - F i y, x - y⟫_ℝ` is
`(1 / ℓ)`-cocoercive. -/
theorem isCocoercive_inv_finset_avg {ι : Type*} (s : Finset ι) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {F : ι → E → E}
    (hF : ∀ i ∈ s, ∀ x y : E, ‖F i x - F i y‖ ^ 2 ≤ ℓ * ⟪F i x - F i y, x - y⟫_ℝ) :
    IsCocoercive (1 / ℓ) (fun x ↦ (s.card : ℝ)⁻¹ • ∑ i ∈ s, F i x) :=
  (isCocoercive_inv_iff hℓ).mpr (norm_avg_sub_sq_le_of_cocoercive s hF)

/-- Inverse-modulus form of `IsCocoercive.fintype_avg` for `0 < ℓ`. -/
theorem isCocoercive_inv_fintype_avg {ι : Type*} [Fintype ι] {ℓ : ℝ} (hℓ : 0 < ℓ)
    {F : ι → E → E}
    (hF : ∀ i : ι, ∀ x y : E, ‖F i x - F i y‖ ^ 2 ≤ ℓ * ⟪F i x - F i y, x - y⟫_ℝ) :
    IsCocoercive (1 / ℓ) (fun x ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, F i x) := by
  simpa only [Finset.card_univ] using isCocoercive_inv_finset_avg Finset.univ hℓ fun i _ ↦ hF i

/-- On a nontrivial real inner product space, strong monotonicity of a `Finset` average with
`0 < μ` implies that `s` is nonempty. -/
theorem nonempty_of_isStronglyMonotoneOperator_finset_avg [Nontrivial E] {ι : Type*}
    (s : Finset ι) {μ : ℝ} {F : ι → E → E} (hμ : 0 < μ)
    (hstrong : IsStronglyMonotoneOperator μ (fun x ↦ (s.card : ℝ)⁻¹ • ∑ i ∈ s, F i x)) :
    s.Nonempty := by
  by_contra hs
  rw [Finset.not_nonempty_iff_eq_empty] at hs
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hsm := (isStronglyMonotoneOperator_iff.mp hstrong) v 0
  rw [hs] at hsm
  simp only [Finset.card_empty, Nat.cast_zero, inv_zero, zero_smul, sub_zero, inner_zero_left]
    at hsm
  have hpos : 0 < μ * ‖v‖ ^ 2 := mul_pos hμ (sq_pos_of_pos (norm_pos_iff.mpr hv))
  exact not_lt_of_ge hsm hpos

/-- On a nontrivial real inner product space, if `T` is `μ`-strongly monotone (`0 < μ`) and
satisfies `‖T x - T y‖ ^ 2 ≤ ℓ * ⟪T x - T y, x - y⟫_ℝ` everywhere, then `0 < ℓ` and `μ ≤ ℓ`. -/
theorem pos_and_le_of_isStronglyMonotone_of_cocoercive [Nontrivial E] {μ ℓ : ℝ} {T : E → E}
    (hμ : 0 < μ) (hstrong : IsStronglyMonotoneOperator μ T)
    (hcoco : ∀ x y : E, ‖T x - T y‖ ^ 2 ≤ ℓ * ⟪T x - T y, x - y⟫_ℝ) :
    0 < ℓ ∧ μ ≤ ℓ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hmul : μ * ‖v‖ ≤ ‖T v - T 0‖ := by
    simpa only [sub_zero] using hstrong.mul_norm_sub_le v 0
  have hT_pos : 0 < ‖T v - T 0‖ := lt_of_lt_of_le (mul_pos hμ hv_pos) hmul
  have hinner_pos : 0 < ⟪T v - T 0, v - 0⟫_ℝ := by
    have hsm := (isStronglyMonotoneOperator_iff.mp hstrong) v 0
    have hpos : 0 < μ * ‖v - 0‖ ^ 2 := by
      simpa only [sub_zero] using mul_pos hμ (sq_pos_of_pos hv_pos)
    exact lt_of_lt_of_le hpos hsm
  have hℓ : 0 < ℓ := by
    have hc := hcoco v 0
    have hsq_pos : 0 < ‖T v - T 0‖ ^ 2 := sq_pos_of_pos hT_pos
    exact pos_of_mul_pos_left (lt_of_lt_of_le hsq_pos hc) hinner_pos.le
  have hlip : ‖T v - T 0‖ ≤ ℓ * ‖v‖ := by
    have hcoc : IsCocoercive (1 / ℓ) T := (isCocoercive_inv_iff hℓ).mpr hcoco
    simpa only [one_div, inv_inv, sub_zero] using hcoc.norm_sub_le (div_pos one_pos hℓ) v 0
  exact ⟨hℓ, le_of_mul_le_mul_right (hmul.trans hlip) hv_pos⟩

/-- On a nontrivial real inner product space, if the `Finset` average of `ℓ`-cocoercive operators
`F i` (`i ∈ s`) is `μ`-strongly monotone with `0 < μ`, then `0 < ℓ` and `μ ≤ ℓ`. Note that
nonemptiness of `s` is automatic from `[Nontrivial E]` and `0 < μ`. -/
theorem pos_and_le_of_isStronglyMonotone_of_cocoercive_avg [Nontrivial E] {ι : Type*}
    (s : Finset ι) {μ ℓ : ℝ} {F : ι → E → E} (hμ : 0 < μ)
    (hstrong : IsStronglyMonotoneOperator μ (fun x ↦ (s.card : ℝ)⁻¹ • ∑ i ∈ s, F i x))
    (hF : ∀ i ∈ s, ∀ x y : E, ‖F i x - F i y‖ ^ 2 ≤ ℓ * ⟪F i x - F i y, x - y⟫_ℝ) :
    0 < ℓ ∧ μ ≤ ℓ :=
  pos_and_le_of_isStronglyMonotone_of_cocoercive hμ hstrong
    (norm_avg_sub_sq_le_of_cocoercive s hF)

/-- `Fintype` average version of `pos_and_le_of_isStronglyMonotone_of_cocoercive_avg`. -/
theorem pos_and_le_of_isStronglyMonotone_of_cocoercive_fintype_avg [Nontrivial E] {ι : Type*}
    [Fintype ι] {μ ℓ : ℝ} {F : ι → E → E} (hμ : 0 < μ)
    (hstrong : IsStronglyMonotoneOperator μ (fun x ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, F i x))
    (hF : ∀ i : ι, ∀ x y : E, ‖F i x - F i y‖ ^ 2 ≤ ℓ * ⟪F i x - F i y, x - y⟫_ℝ) :
    0 < ℓ ∧ μ ≤ ℓ :=
  pos_and_le_of_isStronglyMonotone_of_cocoercive_avg Finset.univ hμ
    (by simpa only [Finset.card_univ] using hstrong) fun i _ ↦ hF i

end InnerProductAvg

end CocoerciveAveraging

/-! ### Unconstrained Variational Inequalities and Saddle-Point Equivalences -/

namespace GameTheory

/-- An unconstrained variational inequality `VI(Set.univ, F)` on a real inner product space is
equivalent to the operator equation `F z = 0`. -/
theorem isVariationalInequalitySol_univ_iff_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F : E → E} {z : E} :
    IsVariationalInequalitySol Set.univ F z ↔ F z = 0 := by
  rw [isVariationalInequalitySol_iff]
  constructor
  · rintro ⟨-, hvi⟩
    have h := hvi (z - F z) (Set.mem_univ _)
    have hsub : (z - F z) - z = -F z := by abel
    rw [hsub, inner_neg_right, real_inner_self_eq_norm_sq, neg_nonneg] at h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))
  · intro hz
    refine ⟨Set.mem_univ z, fun y _ ↦ ?_⟩
    simp [hz]

end GameTheory

section SaddlePointChar

/-- A global saddle point on `Set.univ × Set.univ` is a simultaneous global minimizer in the first
variable and global maximizer in the second variable. -/
theorem isSaddlePointOn_univ_iff {E F β : Type*} [Preorder β] {g : E → F → β}
    {xStar : E} {yStar : F} :
    IsSaddlePointOn Set.univ Set.univ g xStar yStar ↔
      IsMinOn (fun x ↦ g x yStar) Set.univ xStar ∧ IsMaxOn (fun y ↦ g xStar y) Set.univ yStar := by
  refine ⟨fun hs ↦ ⟨fun x _ ↦ hs x (Set.mem_univ _) yStar (Set.mem_univ _),
      fun y _ ↦ hs xStar (Set.mem_univ _) y (Set.mem_univ _)⟩,
    fun ⟨hmin, hmax⟩ x hx y hy ↦ (hmax hy).trans (hmin hx)⟩

end SaddlePointChar

namespace Optimization

section SaddleGradOp

/-- The saddle-point gradient operator `(x, y) ↦ (gx x y, -gy x y)` on `WithLp 2 (H₁ × H₂)`
associated with partial gradients `gx` and `gy`. -/
def saddleGradOp {H₁ H₂ : Type*} [Neg H₂] (gx : H₁ → H₂ → H₁) (gy : H₁ → H₂ → H₂)
    (z : WithLp 2 (H₁ × H₂)) : WithLp 2 (H₁ × H₂) :=
  WithLp.toLp 2 (gx z.fst z.snd, -gy z.fst z.snd)

/-- Definitional equality for `Optimization.saddleGradOp`. -/
theorem saddleGradOp_def {H₁ H₂ : Type*} [Neg H₂] (gx : H₁ → H₂ → H₁) (gy : H₁ → H₂ → H₂)
    (z : WithLp 2 (H₁ × H₂)) :
    saddleGradOp gx gy z = WithLp.toLp 2 (gx z.fst z.snd, -gy z.fst z.snd) :=
  rfl

/-- Evaluation of `Optimization.saddleGradOp` on `WithLp.toLp 2 (x, y)`. -/
@[simp, grind =]
theorem saddleGradOp_apply {H₁ H₂ : Type*} [Neg H₂] (gx : H₁ → H₂ → H₁) (gy : H₁ → H₂ → H₂)
    (x : H₁) (y : H₂) :
    saddleGradOp gx gy (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (gx x y, -gy x y) :=
  rfl

/-- First coordinate of `Optimization.saddleGradOp`. -/
@[simp, grind =]
theorem saddleGradOp_fst {H₁ H₂ : Type*} [Neg H₂] (gx : H₁ → H₂ → H₁) (gy : H₁ → H₂ → H₂)
    (z : WithLp 2 (H₁ × H₂)) :
    (saddleGradOp gx gy z).fst = gx z.fst z.snd :=
  rfl

/-- Second coordinate of `Optimization.saddleGradOp`. -/
@[simp, grind =]
theorem saddleGradOp_snd {H₁ H₂ : Type*} [Neg H₂] (gx : H₁ → H₂ → H₁) (gy : H₁ → H₂ → H₂)
    (z : WithLp 2 (H₁ × H₂)) :
    (saddleGradOp gx gy z).snd = -gy z.fst z.snd :=
  rfl

/-- Zero characterization for `Optimization.saddleGradOp`. -/
theorem saddleGradOp_eq_zero_iff {H₁ H₂ : Type*} [AddCommGroup H₁] [AddCommGroup H₂]
    (gx : H₁ → H₂ → H₁) (gy : H₁ → H₂ → H₂) (z : WithLp 2 (H₁ × H₂)) :
    saddleGradOp gx gy z = 0 ↔ gx z.fst z.snd = 0 ∧ gy z.fst z.snd = 0 := by
  rw [saddleGradOp_def, WithLp.toLp_eq_zero, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
    neg_eq_zero]

/-- **Saddle-point first-order optimality equivalence**: for a convex-concave function
`g : H₁ → H₂ → ℝ` on real Hilbert spaces with partial gradients `gx, gy`, `(xStar, yStar)` is a
global saddle point of `g` on `Set.univ × Set.univ` if and only if
`saddleGradOp gx gy (WithLp.toLp 2 (xStar, yStar)) = 0`. -/
theorem isSaddlePointOn_univ_iff_saddleGradOp_eq_zero {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {g : H₁ → H₂ → ℝ} {gx : H₁ → H₂ → H₁} {gy : H₁ → H₂ → H₂}
    (hconv : ∀ y, ConvexOn ℝ Set.univ (fun x ↦ g x y))
    (hconc : ∀ x, ConcaveOn ℝ Set.univ (fun y ↦ g x y))
    (hgx : ∀ x y, HasGradientAt (fun x' ↦ g x' y) (gx x y) x)
    (hgy : ∀ x y, HasGradientAt (fun y' ↦ g x y') (gy x y) y)
    (xStar : H₁) (yStar : H₂) :
    IsSaddlePointOn Set.univ Set.univ g xStar yStar ↔
      saddleGradOp gx gy (WithLp.toLp 2 (xStar, yStar)) = 0 := by
  rw [isSaddlePointOn_univ_iff, saddleGradOp_eq_zero_iff, WithLp.toLp_fst, WithLp.toLp_snd]
  refine and_congr ?_ ?_
  · exact isMinOn_iff_gradient_eq_zero_of_convexOn (hconv yStar) (fun x ↦ hgx x yStar) xStar
  · have hmax_min : IsMaxOn (fun y ↦ g xStar y) Set.univ yStar ↔
        IsMinOn (-(fun y ↦ g xStar y)) Set.univ yStar := by
      simp only [isMaxOn_iff, isMinOn_iff, Pi.neg_apply, neg_le_neg_iff]
    have hgrad_neg : ∀ y : H₂, HasGradientAt (-(fun y' ↦ g xStar y')) (-gy xStar y) y :=
      fun y ↦ by
        rw [hasGradientAt_iff_hasFDerivAt_innerSL, map_neg]
        exact (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hgy xStar y)).neg
    rw [hmax_min, isMinOn_iff_gradient_eq_zero_of_convexOn (hconc xStar).neg hgrad_neg yStar,
      neg_eq_zero]

/-- Variational inequality equivalence for `Optimization.saddleGradOp`: `WithLp.toLp 2 (xStar,
yStar)` solves `VI(Set.univ, saddleGradOp gx gy)` if and only if `(xStar, yStar)` is a global
saddle point of `g`. -/
theorem isVariationalInequalitySol_univ_saddleGradOp_iff_isSaddlePointOn {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {g : H₁ → H₂ → ℝ} {gx : H₁ → H₂ → H₁} {gy : H₁ → H₂ → H₂}
    (hconv : ∀ y, ConvexOn ℝ Set.univ (fun x ↦ g x y))
    (hconc : ∀ x, ConcaveOn ℝ Set.univ (fun y ↦ g x y))
    (hgx : ∀ x y, HasGradientAt (fun x' ↦ g x' y) (gx x y) x)
    (hgy : ∀ x y, HasGradientAt (fun y' ↦ g x y') (gy x y) y)
    (xStar : H₁) (yStar : H₂) :
    GameTheory.IsVariationalInequalitySol Set.univ (saddleGradOp gx gy)
        (WithLp.toLp 2 (xStar, yStar)) ↔
      IsSaddlePointOn Set.univ Set.univ g xStar yStar :=
  GameTheory.isVariationalInequalitySol_univ_iff_eq_zero.trans
    (isSaddlePointOn_univ_iff_saddleGradOp_eq_zero hconv hconc hgx hgy xStar yStar).symm

end SaddleGradOp

/-! ### Bilinear Saddle-Point Objectives and Operators -/

section BilinearSaddleObj

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Regularized bilinear saddle-point objective
`g(x, y) = ⟪x, A y⟫_ℝ + ⟪a, x⟫_ℝ + ⟪b, y⟫_ℝ + (lam / 2) * ‖x‖ ^ 2 - (lam / 2) * ‖y‖ ^ 2`. -/
noncomputable def bilinearSaddleObj (A : H₂ →L[ℝ] H₁) (a : H₁) (b : H₂) (lam : ℝ)
    (x : H₁) (y : H₂) : ℝ :=
  ⟪x, A y⟫_ℝ + ⟪a, x⟫_ℝ + ⟪b, y⟫_ℝ + (lam / 2) * ‖x‖ ^ 2 - (lam / 2) * ‖y‖ ^ 2

/-- Definitional formula for `Optimization.bilinearSaddleObj`. -/
theorem bilinearSaddleObj_def (A : H₂ →L[ℝ] H₁) (a : H₁) (b : H₂) (lam : ℝ) (x : H₁) (y : H₂) :
    bilinearSaddleObj A a b lam x y =
      ⟪x, A y⟫_ℝ + ⟪a, x⟫_ℝ + ⟪b, y⟫_ℝ + (lam / 2) * ‖x‖ ^ 2 - (lam / 2) * ‖y‖ ^ 2 :=
  rfl

/-- Evaluating `Optimization.bilinearSaddleObj` at `(0, 0)` gives `0`. -/
@[simp]
theorem bilinearSaddleObj_zero (A : H₂ →L[ℝ] H₁) (a : H₁) (b : H₂) (lam : ℝ) :
    bilinearSaddleObj A a b lam 0 0 = 0 := by
  simp [bilinearSaddleObj_def]

end BilinearSaddleObj

section BilinearSaddlePrimal

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Partial gradient of `Optimization.bilinearSaddleObj` with respect to the primal variable `x`. -/
theorem hasGradientAt_bilinearSaddleObj_fst (A : H₂ →L[ℝ] H₁) (a : H₁) (b : H₂) (lam : ℝ)
    (x : H₁) (y : H₂) :
    HasGradientAt (fun x' ↦ bilinearSaddleObj A a b lam x' y) (A y + a + lam • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have h1 : HasFDerivAt (fun x' : H₁ ↦ ⟪x', A y⟫_ℝ) (innerSL ℝ (A y)) x := by
    convert (innerSL ℝ (A y)).hasFDerivAt using 1
    ext x'
    rw [innerSL_apply_apply, real_inner_comm]
  have h2 : HasFDerivAt (fun x' : H₁ ↦ ⟪a, x'⟫_ℝ) (innerSL ℝ a) x := (innerSL ℝ a).hasFDerivAt
  have h3 : HasFDerivAt (fun x' : H₁ ↦ (lam / 2) * ‖x'‖ ^ 2) (innerSL ℝ (lam • x)) x := by
    have hns := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_smul (lam / 2)
    convert hns using 1
    ext v
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left]
    ring
  have htot := ((h1.add h2).add_const ⟪b, y⟫_ℝ).add h3 |>.sub_const ((lam / 2) * ‖y‖ ^ 2)
  convert htot using 1
  · ext x'
    simp only [bilinearSaddleObj_def, Pi.add_apply]
  · ext v
    simp

/-- For every `lam : ℝ` and `y : H₂`, `x ↦ bilinearSaddleObj A a b lam x y` is `lam`-strongly
convex on `Set.univ`. -/
theorem strongConvexOn_bilinearSaddleObj_fst (A : H₂ →L[ℝ] H₁) (a : H₁) (b : H₂) (lam : ℝ)
    (y : H₂) :
    StrongConvexOn Set.univ lam (fun x ↦ bilinearSaddleObj A a b lam x y) := by
  rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun x _ ↦ hasGradientAt_bilinearSaddleObj_fst A a b lam x y)]
  intro x₁ _ x₂ _
  have hdiff : (A y + a + lam • x₂) - (A y + a + lam • x₁) = lam • (x₂ - x₁) := by
    rw [smul_sub]
    abel
  rw [hdiff, real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- For `0 ≤ lam` and every `y : H₂`, `x ↦ bilinearSaddleObj A a b lam x y` is convex on
`Set.univ`. -/
theorem convexOn_bilinearSaddleObj_fst (A : H₂ →L[ℝ] H₁) (a : H₁) (b : H₂) {lam : ℝ}
    (hlam : 0 ≤ lam) (y : H₂) :
    ConvexOn ℝ Set.univ (fun x ↦ bilinearSaddleObj A a b lam x y) := by
  rw [convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
    (fun x _ ↦ hasGradientAt_bilinearSaddleObj_fst A a b lam x y)]
  intro x₁ _ x₂ _
  have hdiff : (A y + a + lam • x₂) - (A y + a + lam • x₁) = lam • (x₂ - x₁) := by
    rw [smul_sub]
    abel
  rw [hdiff, real_inner_smul_left, real_inner_self_eq_norm_sq]
  exact mul_nonneg hlam (sq_nonneg _)

end BilinearSaddlePrimal

section BilinearSaddle

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Saddle-point gradient operator associated with `Optimization.bilinearSaddleObj`:
`z ↦ (A z.snd + a + lam • z.fst, -(A.adjoint z.fst) - b + lam • z.snd)` on
`WithLp 2 (H₁ × H₂)`. -/
noncomputable def bilinearSaddleOp (A : H₂ →L[ℝ] H₁) (a : H₁) (b : H₂) (lam : ℝ)
    (z : WithLp 2 (H₁ × H₂)) : WithLp 2 (H₁ × H₂) :=
  WithLp.toLp 2 (A z.snd + a + lam • z.fst, -(A.adjoint z.fst) - b + lam • z.snd)

/-- Definitional formula for `Optimization.bilinearSaddleOp`. -/
theorem bilinearSaddleOp_def (A : H₂ →L[ℝ] H₁) (a : H₁) (b : H₂) (lam : ℝ)
    (z : WithLp 2 (H₁ × H₂)) :
    bilinearSaddleOp A a b lam z =
      WithLp.toLp 2 (A z.snd + a + lam • z.fst, -(A.adjoint z.fst) - b + lam • z.snd) :=
  rfl

/-- Evaluation of `Optimization.bilinearSaddleOp` on `WithLp.toLp 2 (x, y)`. -/
@[simp, grind =]
theorem bilinearSaddleOp_apply (A : H₂ →L[ℝ] H₁) (a : H₁) (b : H₂) (lam : ℝ)
    (x : H₁) (y : H₂) :
    bilinearSaddleOp A a b lam (WithLp.toLp 2 (x, y)) =
      WithLp.toLp 2 (A y + a + lam • x, -(A.adjoint x) - b + lam • y) :=
  rfl

/-- First coordinate of `Optimization.bilinearSaddleOp`. -/
@[simp, grind =]
theorem bilinearSaddleOp_fst (A : H₂ →L[ℝ] H₁) (a : H₁) (b : H₂) (lam : ℝ)
    (z : WithLp 2 (H₁ × H₂)) :
    (bilinearSaddleOp A a b lam z).fst = A z.snd + a + lam • z.fst :=
  rfl

/-- Second coordinate of `Optimization.bilinearSaddleOp`. -/
@[simp, grind =]
theorem bilinearSaddleOp_snd (A : H₂ →L[ℝ] H₁) (a : H₁) (b : H₂) (lam : ℝ)
    (z : WithLp 2 (H₁ × H₂)) :
    (bilinearSaddleOp A a b lam z).snd = -(A.adjoint z.fst) - b + lam • z.snd :=
  rfl

/-- Difference of two evaluations of `Optimization.bilinearSaddleOp` (eliminating `a` and `b`). -/
theorem bilinearSaddleOp_sub (A : H₂ →L[ℝ] H₁) (a : H₁) (b : H₂) (lam : ℝ)
    (z₁ z₂ : WithLp 2 (H₁ × H₂)) :
    bilinearSaddleOp A a b lam z₁ - bilinearSaddleOp A a b lam z₂ =
      WithLp.toLp 2
        (A (z₁.snd - z₂.snd) + lam • (z₁.fst - z₂.fst),
         -(A.adjoint (z₁.fst - z₂.fst)) + lam • (z₁.snd - z₂.snd)) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change (bilinearSaddleOp A a b lam z₁).fst - (bilinearSaddleOp A a b lam z₂).fst =
      A (z₁.snd - z₂.snd) + lam • (z₁.fst - z₂.fst)
    simp only [bilinearSaddleOp_fst, map_sub, smul_sub]
    abel
  · change (bilinearSaddleOp A a b lam z₁).snd - (bilinearSaddleOp A a b lam z₂).snd =
      -(A.adjoint (z₁.fst - z₂.fst)) + lam • (z₁.snd - z₂.snd)
    simp only [bilinearSaddleOp_snd, map_sub, smul_sub]
    abel

/-- Partial gradient of `Optimization.bilinearSaddleObj` with respect to the dual variable `y`. -/
theorem hasGradientAt_bilinearSaddleObj_snd (A : H₂ →L[ℝ] H₁) (a : H₁) (b : H₂) (lam : ℝ)
    (x : H₁) (y : H₂) :
    HasGradientAt (fun y' ↦ bilinearSaddleObj A a b lam x y') (A.adjoint x + b - lam • y) y := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have h1 : HasFDerivAt (fun y' : H₂ ↦ ⟪x, A y'⟫_ℝ) (innerSL ℝ (A.adjoint x)) y := by
    convert (innerSL ℝ (A.adjoint x)).hasFDerivAt using 1
    ext y'
    rw [innerSL_apply_apply, A.adjoint_inner_left]
  have h2 : HasFDerivAt (fun y' : H₂ ↦ ⟪b, y'⟫_ℝ) (innerSL ℝ b) y := (innerSL ℝ b).hasFDerivAt
  have h3 : HasFDerivAt (fun y' : H₂ ↦ (lam / 2) * ‖y'‖ ^ 2) (innerSL ℝ (lam • y)) y := by
    have hns := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_smul (lam / 2)
    convert hns using 1
    ext v
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left]
    ring
  have htot := (((h1.add_const ⟪a, x⟫_ℝ).add h2).add_const ((lam / 2) * ‖x‖ ^ 2)).sub h3
  convert htot using 1
  · ext y'
    simp only [bilinearSaddleObj_def, Pi.add_apply, Pi.sub_apply]
  · ext v
    simp

/-- For every `lam : ℝ` and `x : H₁`, `y ↦ -bilinearSaddleObj A a b lam x y` is `lam`-strongly
convex on `Set.univ`. -/
theorem strongConvexOn_neg_bilinearSaddleObj_snd (A : H₂ →L[ℝ] H₁) (a : H₁) (b : H₂) (lam : ℝ)
    (x : H₁) :
    StrongConvexOn Set.univ lam (fun y ↦ -bilinearSaddleObj A a b lam x y) := by
  have hgrad : ∀ y : H₂,
      HasGradientAt (fun y' ↦ -bilinearSaddleObj A a b lam x y')
        (-(A.adjoint x + b - lam • y)) y := fun y ↦ by
    rw [hasGradientAt_iff_hasFDerivAt_innerSL, map_neg]
    exact (hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hasGradientAt_bilinearSaddleObj_snd A a b lam x y)).neg
  rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ (fun y _ ↦ hgrad y)]
  intro y₁ _ y₂ _
  have hdiff : -(A.adjoint x + b - lam • y₂) - -(A.adjoint x + b - lam • y₁) =
      lam • (y₂ - y₁) := by
    rw [smul_sub]
    abel
  rw [hdiff, real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- For `0 ≤ lam` and every `x : H₁`, `y ↦ bilinearSaddleObj A a b lam x y` is concave on
`Set.univ`. -/
theorem concaveOn_bilinearSaddleObj_snd (A : H₂ →L[ℝ] H₁) (a : H₁) (b : H₂) {lam : ℝ}
    (hlam : 0 ≤ lam) (x : H₁) :
    ConcaveOn ℝ Set.univ (fun y ↦ bilinearSaddleObj A a b lam x y) := by
  have hgrad : ∀ y : H₂,
      HasGradientAt (fun y' ↦ -bilinearSaddleObj A a b lam x y')
        (-(A.adjoint x + b - lam • y)) y := fun y ↦ by
    rw [hasGradientAt_iff_hasFDerivAt_innerSL, map_neg]
    exact (hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hasGradientAt_bilinearSaddleObj_snd A a b lam x y)).neg
  have hconv : ConvexOn ℝ Set.univ (fun y ↦ -bilinearSaddleObj A a b lam x y) := by
    rw [convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ (fun y _ ↦ hgrad y)]
    intro y₁ _ y₂ _
    have hdiff : -(A.adjoint x + b - lam • y₂) - -(A.adjoint x + b - lam • y₁) =
        lam • (y₂ - y₁) := by
      rw [smul_sub]
      abel
    rw [hdiff, real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact mul_nonneg hlam (sq_nonneg _)
  have heq : (fun y ↦ bilinearSaddleObj A a b lam x y) =
      -(fun y ↦ -bilinearSaddleObj A a b lam x y) := by
    ext y
    simp
  rw [heq]
  exact hconv.neg

/-- `Optimization.bilinearSaddleOp` coincides with `Optimization.saddleGradOp` applied to the
partial gradients of `Optimization.bilinearSaddleObj`. -/
theorem bilinearSaddleOp_eq_saddleGradOp (A : H₂ →L[ℝ] H₁) (a : H₁) (b : H₂) (lam : ℝ) :
    bilinearSaddleOp A a b lam =
      saddleGradOp (fun x y ↦ A y + a + lam • x) (fun x y ↦ A.adjoint x + b - lam • y) := by
  funext z
  refine WithLp.ofLp_injective 2 (Prod.ext rfl ?_)
  change (bilinearSaddleOp A a b lam z).snd =
    (saddleGradOp (fun x y ↦ A y + a + lam • x) (fun x y ↦ A.adjoint x + b - lam • y) z).snd
  simp only [bilinearSaddleOp_snd, saddleGradOp_snd]
  abel

/-- For `0 ≤ lam`, `(xStar, yStar)` is a global saddle point of `Optimization.bilinearSaddleObj`
if and only if `Optimization.bilinearSaddleOp A a b lam (WithLp.toLp 2 (xStar, yStar)) = 0`. -/
theorem isSaddlePointOn_univ_iff_bilinearSaddleOp_eq_zero
    (A : H₂ →L[ℝ] H₁) (a : H₁) (b : H₂) {lam : ℝ} (hlam : 0 ≤ lam) (xStar : H₁) (yStar : H₂) :
    IsSaddlePointOn Set.univ Set.univ (bilinearSaddleObj A a b lam) xStar yStar ↔
      bilinearSaddleOp A a b lam (WithLp.toLp 2 (xStar, yStar)) = 0 := by
  rw [bilinearSaddleOp_eq_saddleGradOp]
  exact isSaddlePointOn_univ_iff_saddleGradOp_eq_zero
    (convexOn_bilinearSaddleObj_fst A a b hlam)
    (concaveOn_bilinearSaddleObj_snd A a b hlam)
    (hasGradientAt_bilinearSaddleObj_fst A a b lam)
    (hasGradientAt_bilinearSaddleObj_snd A a b lam)
    xStar yStar

/-- Variational inequality equivalence for `Optimization.bilinearSaddleOp` when `0 ≤ lam`. -/
theorem isVariationalInequalitySol_univ_bilinearSaddleOp_iff_isSaddlePointOn
    (A : H₂ →L[ℝ] H₁) (a : H₁) (b : H₂) {lam : ℝ} (hlam : 0 ≤ lam)
    (xStar : H₁) (yStar : H₂) :
    GameTheory.IsVariationalInequalitySol Set.univ (bilinearSaddleOp A a b lam)
        (WithLp.toLp 2 (xStar, yStar)) ↔
      IsSaddlePointOn Set.univ Set.univ (bilinearSaddleObj A a b lam) xStar yStar :=
  GameTheory.isVariationalInequalitySol_univ_iff_eq_zero.trans
    (isSaddlePointOn_univ_iff_bilinearSaddleOp_eq_zero A a b hlam xStar yStar).symm

/-- Exact inner-product identity for `Optimization.bilinearSaddleOp`: the skew-symmetric coupling
terms cancel identically, leaving `⟪F z₁ - F z₂, z₁ - z₂⟫_ℝ = lam * ‖z₁ - z₂‖ ^ 2`. -/
theorem inner_bilinearSaddleOp_sub (A : H₂ →L[ℝ] H₁) (a : H₁) (b : H₂) (lam : ℝ)
    (z₁ z₂ : WithLp 2 (H₁ × H₂)) :
    ⟪bilinearSaddleOp A a b lam z₁ - bilinearSaddleOp A a b lam z₂, z₁ - z₂⟫_ℝ =
      lam * ‖z₁ - z₂‖ ^ 2 := by
  rw [bilinearSaddleOp_sub, WithLp.prod_inner_apply, WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.sub_fst, WithLp.sub_snd]
  have hadj : ⟪A.adjoint (z₁.fst - z₂.fst), z₁.snd - z₂.snd⟫_ℝ =
      ⟪A (z₁.snd - z₂.snd), z₁.fst - z₂.fst⟫_ℝ := by
    rw [A.adjoint_inner_left, real_inner_comm]
  rw [inner_add_left, inner_add_left, inner_neg_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hadj]
  ring

/-- `Optimization.bilinearSaddleOp A a b lam` is `lam`-strongly monotone for every `lam : ℝ`. -/
theorem isStronglyMonotoneOperator_bilinearSaddleOp (A : H₂ →L[ℝ] H₁) (a : H₁) (b : H₂)
    (lam : ℝ) :
    IsStronglyMonotoneOperator lam (bilinearSaddleOp A a b lam) := by
  rw [isStronglyMonotoneOperator_iff]
  intro z₁ z₂
  rw [inner_bilinearSaddleOp_sub]

/-- Exact squared-norm identity for `Optimization.bilinearSaddleOp`: the cross inner products
between `A` and `A.adjoint` cancel identically. -/
theorem norm_bilinearSaddleOp_sub_sq_eq (A : H₂ →L[ℝ] H₁) (a : H₁) (b : H₂) (lam : ℝ)
    (z₁ z₂ : WithLp 2 (H₁ × H₂)) :
    ‖bilinearSaddleOp A a b lam z₁ - bilinearSaddleOp A a b lam z₂‖ ^ 2 =
      lam ^ 2 * ‖z₁ - z₂‖ ^ 2 + ‖A (z₁.snd - z₂.snd)‖ ^ 2 +
        ‖A.adjoint (z₁.fst - z₂.fst)‖ ^ 2 := by
  rw [bilinearSaddleOp_sub, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, WithLp.sub_fst, WithLp.sub_snd]
  rw [norm_add_sq_real (A (z₁.snd - z₂.snd)) (lam • (z₁.fst - z₂.fst)),
    norm_add_sq_real (-(A.adjoint (z₁.fst - z₂.fst))) (lam • (z₁.snd - z₂.snd))]
  have hadj : ⟪A.adjoint (z₁.fst - z₂.fst), z₁.snd - z₂.snd⟫_ℝ =
      ⟪A (z₁.snd - z₂.snd), z₁.fst - z₂.fst⟫_ℝ := by
    rw [A.adjoint_inner_left, real_inner_comm]
  simp only [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_neg_left,
    real_inner_smul_right, hadj]
  ring

/-- Global squared-Lipschitz bound for `Optimization.bilinearSaddleOp`:
`‖F z₁ - F z₂‖ ^ 2 ≤ (lam ^ 2 + ‖A‖ ^ 2) * ‖z₁ - z₂‖ ^ 2`. -/
theorem norm_bilinearSaddleOp_sub_sq_le (A : H₂ →L[ℝ] H₁) (a : H₁) (b : H₂) (lam : ℝ)
    (z₁ z₂ : WithLp 2 (H₁ × H₂)) :
    ‖bilinearSaddleOp A a b lam z₁ - bilinearSaddleOp A a b lam z₂‖ ^ 2 ≤
      (lam ^ 2 + ‖A‖ ^ 2) * ‖z₁ - z₂‖ ^ 2 := by
  rw [norm_bilinearSaddleOp_sub_sq_eq]
  have h1 : ‖A (z₁.snd - z₂.snd)‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖z₁.snd - z₂.snd‖ ^ 2 := by
    calc ‖A (z₁.snd - z₂.snd)‖ ^ 2
        ≤ (‖A‖ * ‖z₁.snd - z₂.snd‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2
      _ = ‖A‖ ^ 2 * ‖z₁.snd - z₂.snd‖ ^ 2 := mul_pow _ _ _
  have h2 : ‖A.adjoint (z₁.fst - z₂.fst)‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖z₁.fst - z₂.fst‖ ^ 2 := by
    have hnorm : ‖A.adjoint‖ = ‖A‖ := ContinuousLinearMap.adjoint.norm_map A
    calc ‖A.adjoint (z₁.fst - z₂.fst)‖ ^ 2
        ≤ (‖A.adjoint‖ * ‖z₁.fst - z₂.fst‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (A.adjoint.le_opNorm _) 2
      _ = ‖A‖ ^ 2 * ‖z₁.fst - z₂.fst‖ ^ 2 := by rw [hnorm, mul_pow]
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd]
  linarith

/-- `Optimization.bilinearSaddleOp A a b lam` is globally `√(lam ^ 2 + ‖A‖ ^ 2)`-Lipschitz. -/
theorem lipschitzWith_bilinearSaddleOp (A : H₂ →L[ℝ] H₁) (a : H₁) (b : H₂) (lam : ℝ) :
    LipschitzWith (Real.toNNReal √(lam ^ 2 + ‖A‖ ^ 2)) (bilinearSaddleOp A a b lam) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), dist_eq_norm, dist_eq_norm]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact norm_bilinearSaddleOp_sub_sq_le A a b lam z₁ z₂

/-- For `0 < lam`, `Optimization.bilinearSaddleOp A a b lam` is `(lam + ‖A‖ ^ 2 / lam)`-cocoercive
(`IsCocoercive (1 / (lam + ‖A‖ ^ 2 / lam))`). -/
theorem isCocoercive_bilinearSaddleOp (A : H₂ →L[ℝ] H₁) (a : H₁) (b : H₂) {lam : ℝ}
    (hlam : 0 < lam) :
    IsCocoercive (1 / (lam + ‖A‖ ^ 2 / lam)) (bilinearSaddleOp A a b lam) := by
  have hℓ : 0 < lam + ‖A‖ ^ 2 / lam := add_pos_of_pos_of_nonneg hlam (by positivity)
  rw [isCocoercive_inv_iff hℓ]
  intro z₁ z₂
  rw [inner_bilinearSaddleOp_sub]
  have hid : (lam + ‖A‖ ^ 2 / lam) * (lam * ‖z₁ - z₂‖ ^ 2) =
      (lam ^ 2 + ‖A‖ ^ 2) * ‖z₁ - z₂‖ ^ 2 := by
    field_simp [hlam.ne']
  rw [hid]
  exact norm_bilinearSaddleOp_sub_sq_le A a b lam z₁ z₂

end BilinearSaddle

/-! ### Finite-Dimensional Matrix Bilinear Saddle-Point Specialization -/

section MatrixBilinearSaddle

/-- Matrix bilinear saddle-point objective
`g(x, y) = x ⬝ᵥ (M *ᵥ y) + ⟪a, x⟫_ℝ + ⟪b, y⟫_ℝ + (lam / 2) * ‖x‖ ^ 2 - (lam / 2) * ‖y‖ ^ 2`
on `EuclideanSpace ℝ m × EuclideanSpace ℝ n`. -/
noncomputable def matrixBilinearSaddleObj {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ)
    (a : EuclideanSpace ℝ m) (b : EuclideanSpace ℝ n) (lam : ℝ)
    (x : EuclideanSpace ℝ m) (y : EuclideanSpace ℝ n) : ℝ :=
  x.ofLp ⬝ᵥ (M *ᵥ y.ofLp) + ⟪a, x⟫_ℝ + ⟪b, y⟫_ℝ + (lam / 2) * ‖x‖ ^ 2 - (lam / 2) * ‖y‖ ^ 2

/-- Definitional formula for `Optimization.matrixBilinearSaddleObj`. -/
theorem matrixBilinearSaddleObj_def {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ)
    (a : EuclideanSpace ℝ m) (b : EuclideanSpace ℝ n) (lam : ℝ)
    (x : EuclideanSpace ℝ m) (y : EuclideanSpace ℝ n) :
    matrixBilinearSaddleObj M a b lam x y =
      x.ofLp ⬝ᵥ (M *ᵥ y.ofLp) + ⟪a, x⟫_ℝ + ⟪b, y⟫_ℝ + (lam / 2) * ‖x‖ ^ 2 -
        (lam / 2) * ‖y‖ ^ 2 :=
  rfl

/-- Matrix bilinear saddle-point operator
`z ↦ (M *ᵥ z.snd + a + lam • z.fst, -(Mᵀ *ᵥ z.fst) - b + lam • z.snd)` on
`WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n)`. -/
noncomputable def matrixBilinearSaddleOp {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ)
    (a : EuclideanSpace ℝ m) (b : EuclideanSpace ℝ n) (lam : ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n)) :
    WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n) :=
  WithLp.toLp 2
    (WithLp.toLp 2 (M *ᵥ z.snd.ofLp) + a + lam • z.fst,
     -(WithLp.toLp 2 (Mᵀ *ᵥ z.fst.ofLp)) - b + lam • z.snd)

/-- Definitional formula for `Optimization.matrixBilinearSaddleOp`. -/
theorem matrixBilinearSaddleOp_def {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ)
    (a : EuclideanSpace ℝ m) (b : EuclideanSpace ℝ n) (lam : ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n)) :
    matrixBilinearSaddleOp M a b lam z =
      WithLp.toLp 2
        (WithLp.toLp 2 (M *ᵥ z.snd.ofLp) + a + lam • z.fst,
         -(WithLp.toLp 2 (Mᵀ *ᵥ z.fst.ofLp)) - b + lam • z.snd) :=
  rfl

/-- Evaluation of `Optimization.matrixBilinearSaddleOp` on `WithLp.toLp 2 (x, y)`. -/
@[simp, grind =]
theorem matrixBilinearSaddleOp_apply {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ)
    (a : EuclideanSpace ℝ m) (b : EuclideanSpace ℝ n) (lam : ℝ)
    (x : EuclideanSpace ℝ m) (y : EuclideanSpace ℝ n) :
    matrixBilinearSaddleOp M a b lam (WithLp.toLp 2 (x, y)) =
      WithLp.toLp 2
        (WithLp.toLp 2 (M *ᵥ y.ofLp) + a + lam • x,
         -(WithLp.toLp 2 (Mᵀ *ᵥ x.ofLp)) - b + lam • y) :=
  rfl

/-- First coordinate of `Optimization.matrixBilinearSaddleOp`. -/
@[simp, grind =]
theorem matrixBilinearSaddleOp_fst {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ)
    (a : EuclideanSpace ℝ m) (b : EuclideanSpace ℝ n) (lam : ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n)) :
    (matrixBilinearSaddleOp M a b lam z).fst =
      WithLp.toLp 2 (M *ᵥ z.snd.ofLp) + a + lam • z.fst :=
  rfl

/-- Second coordinate of `Optimization.matrixBilinearSaddleOp`. -/
@[simp, grind =]
theorem matrixBilinearSaddleOp_snd {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ)
    (a : EuclideanSpace ℝ m) (b : EuclideanSpace ℝ n) (lam : ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n)) :
    (matrixBilinearSaddleOp M a b lam z).snd =
      -(WithLp.toLp 2 (Mᵀ *ᵥ z.fst.ofLp)) - b + lam • z.snd :=
  rfl

private lemma inner_toEuclideanLin_eq_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℝ) (x : EuclideanSpace ℝ m) (y : EuclideanSpace ℝ n) :
    ⟪x, M.toEuclideanLin.toContinuousLinearMap y⟫_ℝ = x.ofLp ⬝ᵥ (M *ᵥ y.ofLp) := by
  change ⟪x, WithLp.toLp 2 (M *ᵥ y.ofLp)⟫_ℝ = x.ofLp ⬝ᵥ (M *ᵥ y.ofLp)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma toEuclideanLin_clm_adjoint_apply {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℝ) (x : EuclideanSpace ℝ m) :
    (M.toEuclideanLin.toContinuousLinearMap).adjoint x = WithLp.toLp 2 (Mᵀ *ᵥ x.ofLp) := by
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_toEuclideanLin_eq_dotProduct,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- `Optimization.matrixBilinearSaddleObj` equals `Optimization.bilinearSaddleObj` for the
continuous linear operator `M.toEuclideanLin.toContinuousLinearMap`. -/
theorem matrixBilinearSaddleObj_eq_bilinearSaddleObj {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℝ) (a : EuclideanSpace ℝ m) (b : EuclideanSpace ℝ n)
    (lam : ℝ) :
    matrixBilinearSaddleObj M a b lam =
      bilinearSaddleObj M.toEuclideanLin.toContinuousLinearMap a b lam := by
  ext x y
  rw [matrixBilinearSaddleObj_def, bilinearSaddleObj_def, inner_toEuclideanLin_eq_dotProduct]

/-- `Optimization.matrixBilinearSaddleOp` equals `Optimization.bilinearSaddleOp` for the
continuous linear operator `M.toEuclideanLin.toContinuousLinearMap`. -/
theorem matrixBilinearSaddleOp_eq_bilinearSaddleOp {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℝ) (a : EuclideanSpace ℝ m) (b : EuclideanSpace ℝ n)
    (lam : ℝ) :
    matrixBilinearSaddleOp M a b lam =
      bilinearSaddleOp M.toEuclideanLin.toContinuousLinearMap a b lam := by
  funext z
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change (matrixBilinearSaddleOp M a b lam z).fst =
      (bilinearSaddleOp M.toEuclideanLin.toContinuousLinearMap a b lam z).fst
    rw [matrixBilinearSaddleOp_fst, bilinearSaddleOp_fst]
    rfl
  · change (matrixBilinearSaddleOp M a b lam z).snd =
      (bilinearSaddleOp M.toEuclideanLin.toContinuousLinearMap a b lam z).snd
    rw [matrixBilinearSaddleOp_snd, bilinearSaddleOp_snd, toEuclideanLin_clm_adjoint_apply]

/-- `Optimization.matrixBilinearSaddleOp M a b lam` is `lam`-strongly monotone for every
`lam : ℝ`. -/
theorem isStronglyMonotoneOperator_matrixBilinearSaddleOp {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (a : EuclideanSpace ℝ m) (b : EuclideanSpace ℝ n) (lam : ℝ) :
    IsStronglyMonotoneOperator lam (matrixBilinearSaddleOp M a b lam) := by
  classical
  rw [matrixBilinearSaddleOp_eq_bilinearSaddleOp]
  exact isStronglyMonotoneOperator_bilinearSaddleOp _ a b lam

/-- For `0 < lam`, `Optimization.matrixBilinearSaddleOp M a b lam` is
`(lam + ‖M.toEuclideanLin.toContinuousLinearMap‖ ^ 2 / lam)`-cocoercive. -/
theorem isCocoercive_matrixBilinearSaddleOp {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℝ) (a : EuclideanSpace ℝ m) (b : EuclideanSpace ℝ n)
    {lam : ℝ} (hlam : 0 < lam) :
    IsCocoercive (1 / (lam + ‖M.toEuclideanLin.toContinuousLinearMap‖ ^ 2 / lam))
      (matrixBilinearSaddleOp M a b lam) := by
  rw [matrixBilinearSaddleOp_eq_bilinearSaddleOp]
  exact isCocoercive_bilinearSaddleOp _ a b hlam

/-- Saddle-point equivalence for `Optimization.matrixBilinearSaddleObj` and
`Optimization.matrixBilinearSaddleOp` when `0 ≤ lam`. -/
theorem isSaddlePointOn_univ_iff_matrixBilinearSaddleOp_eq_zero
    {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) (a : EuclideanSpace ℝ m)
    (b : EuclideanSpace ℝ n) {lam : ℝ} (hlam : 0 ≤ lam)
    (xStar : EuclideanSpace ℝ m) (yStar : EuclideanSpace ℝ n) :
    IsSaddlePointOn Set.univ Set.univ (matrixBilinearSaddleObj M a b lam) xStar yStar ↔
      matrixBilinearSaddleOp M a b lam (WithLp.toLp 2 (xStar, yStar)) = 0 := by
  classical
  rw [matrixBilinearSaddleObj_eq_bilinearSaddleObj, matrixBilinearSaddleOp_eq_bilinearSaddleOp]
  exact isSaddlePointOn_univ_iff_bilinearSaddleOp_eq_zero _ a b hlam xStar yStar

end MatrixBilinearSaddle

end Optimization

/-! ### Nontrivial Positive and Sharpness Witnesses -/

section PlanarSkewWitnesses

/-- `GameTheory.planarSkew` is globally monotone on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isMonotoneOperator_planarSkew : IsMonotoneOperator GameTheory.planarSkew := by
  rw [isMonotoneOperator_iff]
  intro x y
  exact (GameTheory.isMonotoneOperatorOn_planarSkew Set.univ) x (Set.mem_univ _) y (Set.mem_univ _)

/-- **Cocoercivity sharpness witness**: for every `β > 0`, the globally monotone and `1`-Lipschitz
planar rotation `GameTheory.planarSkew` is not `β`-cocoercive. -/
theorem not_isCocoercive_planarSkew {β : ℝ} (hβ : 0 < β) :
    ¬ IsCocoercive β GameTheory.planarSkew := by
  rw [isCocoercive_iff]
  push Not
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  refine ⟨e₀, 0, ?_⟩
  have hzero : GameTheory.planarSkew 0 = 0 := by
    ext i
    fin_cases i
    · simp [GameTheory.planarSkew_apply_zero]
    · simp [GameTheory.planarSkew_apply_one]
  have he0_skew : GameTheory.planarSkew e₀ = EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i
    · simp [e₀, GameTheory.planarSkew_apply_zero]
    · simp [e₀, GameTheory.planarSkew_apply_one]
  have hinner : ⟪GameTheory.planarSkew e₀ - GameTheory.planarSkew 0, e₀ - 0⟫_ℝ = 0 := by
    rw [hzero, sub_zero, sub_zero, he0_skew]
    simp [e₀, PiLp.inner_apply]
  have hnorm : ‖GameTheory.planarSkew e₀ - GameTheory.planarSkew 0‖ = 1 := by
    rw [hzero, sub_zero, he0_skew]
    simp
  rw [hinner, hnorm, one_pow, mul_one]
  exact hβ

/-- For every `μ > 0`, `GameTheory.planarSkew` is not `μ`-strongly monotone. -/
theorem not_isStronglyMonotoneOperator_planarSkew {μ : ℝ} (hμ : 0 < μ) :
    ¬ IsStronglyMonotoneOperator μ GameTheory.planarSkew := by
  intro hstrong
  refine GameTheory.not_isStronglyMonotoneOperatorOn_closedBall_planarSkew hμ ?_
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff]
  intro x _ y _
  exact (isStronglyMonotoneOperator_iff.mp hstrong) x y

end PlanarSkewWitnesses

namespace Optimization

section BilinearWitnesses

/-- **Positive Hilbert-space bilinear saddle-point witness**: on any nontrivial real Hilbert spaces
`H₁, H₂`, there exist a nonzero coupling `A : H₂ →L[ℝ] H₁`, vectors `a : H₁`, `b : H₂`, `lam > 0`,
and a nonzero primal-dual pair `(xStar, yStar)` such that `bilinearSaddleOp A a b lam` is
`lam`-strongly monotone and `(lam + ‖A‖ ^ 2 / lam)`-cocoercive, and `(xStar, yStar)` is a global
saddle point and unconstrained variational inequality solution. -/
theorem exists_nontrivial_bilinearSaddleOp_witness (H₁ H₂ : Type*)
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [Nontrivial H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [Nontrivial H₂] :
    ∃ (A : H₂ →L[ℝ] H₁) (a : H₁) (b : H₂) (lam : ℝ) (xStar : H₁) (yStar : H₂),
      A ≠ 0 ∧ 0 < lam ∧ xStar ≠ 0 ∧ yStar ≠ 0 ∧
      IsStronglyMonotoneOperator lam (bilinearSaddleOp A a b lam) ∧
      IsCocoercive (1 / (lam + ‖A‖ ^ 2 / lam)) (bilinearSaddleOp A a b lam) ∧
      IsSaddlePointOn Set.univ Set.univ (bilinearSaddleObj A a b lam) xStar yStar ∧
      GameTheory.IsVariationalInequalitySol Set.univ (bilinearSaddleOp A a b lam)
        (WithLp.toLp 2 (xStar, yStar)) := by
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : H₁)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H₂)
  let u : H₁ := ‖u₀‖⁻¹ • u₀
  let v : H₂ := ‖v₀‖⁻¹ • v₀
  have hu_norm : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀)]
  have hv_norm : ‖v‖ = 1 := by
    simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  have hu_ne : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu_norm
    norm_num at hu_norm
  have hv_ne : v ≠ 0 := by
    intro h
    rw [h, norm_zero] at hv_norm
    norm_num at hv_norm
  let A : H₂ →L[ℝ] H₁ := (innerSL ℝ v).smulRight u
  have hAv : A v = u := by
    simp [A, hv_norm]
  have hA_ne : A ≠ 0 := by
    intro hA
    have h0 : A v = 0 := by rw [hA]; rfl
    exact hu_ne (hAv.symm.trans h0)
  have hAdj_u : A.adjoint u = v := by
    refine ext_inner_right ℝ fun y ↦ ?_
    rw [A.adjoint_inner_left]
    simp only [A, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm]
    ring
  let a : H₁ := -((2 : ℝ) • u)
  let zStar : WithLp 2 (H₁ × H₂) := WithLp.toLp 2 (u, v)
  have hop_zero : bilinearSaddleOp A a 0 1 zStar = 0 := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · simp only [zStar, bilinearSaddleOp_apply, WithLp.ofLp_toLp, hAv, one_smul, WithLp.ofLp_zero,
        Prod.fst_zero, a]
      rw [two_smul]
      abel
    · simp only [zStar, bilinearSaddleOp_apply, WithLp.ofLp_toLp, hAdj_u, sub_zero, one_smul,
        neg_add_cancel, WithLp.ofLp_zero, Prod.snd_zero]
  have hsaddle : IsSaddlePointOn Set.univ Set.univ (bilinearSaddleObj A a 0 1) u v :=
    (isSaddlePointOn_univ_iff_bilinearSaddleOp_eq_zero A a 0 zero_le_one u v).mpr
      hop_zero
  have hvi : GameTheory.IsVariationalInequalitySol Set.univ (bilinearSaddleOp A a 0 1) zStar :=
    (isVariationalInequalitySol_univ_bilinearSaddleOp_iff_isSaddlePointOn A a 0 zero_le_one u v).mpr
      hsaddle
  exact ⟨A, a, 0, 1, u, v, hA_ne, one_pos, hu_ne, hv_ne,
    isStronglyMonotoneOperator_bilinearSaddleOp A a 0 1,
    isCocoercive_bilinearSaddleOp A a 0 one_pos, hsaddle, hvi⟩

/-- **Regularization sharpness for cocoercivity**: when `lam = 0` and `A ≠ 0`,
`Optimization.bilinearSaddleOp A a b 0` is not `β`-cocoercive for any `β > 0`. -/
theorem not_isCocoercive_bilinearSaddleOp_zero {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {A : H₂ →L[ℝ] H₁} (hA : A ≠ 0) (a : H₁) (b : H₂) {β : ℝ} (hβ : 0 < β) :
    ¬ IsCocoercive β (bilinearSaddleOp A a b 0) := by
  have hAy_ne : ∃ y : H₂, A y ≠ 0 := by
    by_contra h
    push Not at h
    exact hA (ContinuousLinearMap.ext h)
  obtain ⟨y, hy⟩ := hAy_ne
  rw [isCocoercive_iff]
  push Not
  let z : WithLp 2 (H₁ × H₂) := WithLp.toLp 2 (0, y)
  refine ⟨z, 0, ?_⟩
  have hinner :
      ⟪bilinearSaddleOp A a b 0 z - bilinearSaddleOp A a b 0 0, z - 0⟫_ℝ = 0 := by
    rw [inner_bilinearSaddleOp_sub, zero_mul]
  have hdiff : bilinearSaddleOp A a b 0 z - bilinearSaddleOp A a b 0 0 =
      WithLp.toLp 2 (A y, (0 : H₂)) := by
    rw [bilinearSaddleOp_sub]
    simp [z]
  have hnorm_pos : 0 < ‖bilinearSaddleOp A a b 0 z - bilinearSaddleOp A a b 0 0‖ ^ 2 := by
    rw [hdiff, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
      norm_zero, zero_pow (by decide), add_zero]
    exact sq_pos_of_pos (norm_pos_iff.mpr hy)
  rw [hinner]
  exact mul_pos hβ hnorm_pos

/-- **Regularization sharpness for strong monotonicity**: when `lam = 0` on nontrivial Hilbert
spaces, `Optimization.bilinearSaddleOp A a b 0` is not `μ`-strongly monotone for any `μ > 0`. -/
theorem not_isStronglyMonotoneOperator_bilinearSaddleOp_zero {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [Nontrivial H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (A : H₂ →L[ℝ] H₁) (a : H₁) (b : H₂) {μ : ℝ} (hμ : 0 < μ) :
    ¬ IsStronglyMonotoneOperator μ (bilinearSaddleOp A a b 0) := by
  rw [isStronglyMonotoneOperator_iff]
  push Not
  obtain ⟨u, hu⟩ := exists_ne (0 : H₁)
  let z : WithLp 2 (H₁ × H₂) := WithLp.toLp 2 (u, 0)
  refine ⟨z, 0, ?_⟩
  rw [inner_bilinearSaddleOp_sub, zero_mul]
  have hnorm_pos : 0 < ‖z - 0‖ ^ 2 := by
    rw [sub_zero, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
      norm_zero, zero_pow (by decide), add_zero]
    exact sq_pos_of_pos (norm_pos_iff.mpr hu)
  exact mul_pos hμ hnorm_pos

/-- Concrete `2 × 2` matrix bilinear saddle-point witness on
`WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))`: with the rotation-like coupling
`M = [[0, 1], [-1, 0]]`, linear terms `a, b`, and `lam = 2`, `matrixBilinearSaddleOp M a b 2` is
`2`-strongly monotone, `(2 + ‖M.toEuclideanLin.toContinuousLinearMap‖ ^ 2 / 2)`-cocoercive, and
admits `((1, 0), (0, 1))` as a global saddle point. -/
theorem matrixBilinearSaddleOp_fin_two_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
    let xStar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let yStar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let a : EuclideanSpace ℝ (Fin 2) := -(3 : ℝ) • xStar
    let b : EuclideanSpace ℝ (Fin 2) := yStar
    IsStronglyMonotoneOperator 2 (matrixBilinearSaddleOp M a b 2) ∧
      IsCocoercive (1 / (2 + ‖M.toEuclideanLin.toContinuousLinearMap‖ ^ 2 / 2))
        (matrixBilinearSaddleOp M a b 2) ∧
      IsSaddlePointOn Set.univ Set.univ (matrixBilinearSaddleObj M a b 2) xStar yStar := by
  dsimp only
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  let xStar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let yStar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let a : EuclideanSpace ℝ (Fin 2) := -(3 : ℝ) • xStar
  let b : EuclideanSpace ℝ (Fin 2) := yStar
  have hop_zero : matrixBilinearSaddleOp M a b 2 (WithLp.toLp 2 (xStar, yStar)) = 0 := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · refine WithLp.ofLp_injective 2 (funext fun i ↦ ?_)
      fin_cases i
      · simp [matrixBilinearSaddleOp_apply, M, xStar, yStar, a, Function.swap]
        norm_num
      · simp [matrixBilinearSaddleOp_apply, M, xStar, yStar, a, Function.swap]
    · refine WithLp.ofLp_injective 2 (funext fun j ↦ ?_)
      fin_cases j
      · simp [matrixBilinearSaddleOp_apply, M, xStar, yStar, b, Function.swap]
      · simp [matrixBilinearSaddleOp_apply, M, xStar, yStar, b, Function.swap]
        norm_num
  exact ⟨isStronglyMonotoneOperator_matrixBilinearSaddleOp M a b 2,
    isCocoercive_matrixBilinearSaddleOp M a b two_pos,
    (isSaddlePointOn_univ_iff_matrixBilinearSaddleOp_eq_zero
      M a b (by norm_num) xStar yStar).mpr hop_zero⟩

end BilinearWitnesses

end Optimization
