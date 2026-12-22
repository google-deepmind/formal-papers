module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix

/-!
# Yager's Maximum-Entropy Probability Negation, Contraction Dynamics, and Convexity Bridges

This module formalizes Yager's maximum-entropy negation of finite probability distributions,
introduced by R. R. Yager (2014), *On the maximum entropy negation of a probability distribution*,
IEEE Transactions on Fuzzy Systems 23(5), 1899–1902. Given a finite outcome type `X` of cardinality
$n = |X| \ge 2$ and a real distribution $p : X \to \mathbb{R}$, Yager's negation redistributes each
complementary mass $1 - p(x)$ uniformly across $X \setminus \{x\}$:
\[
  \mathcal{N}(p)(x) = \frac{\bigl(\sum_{y \in X} p(y)\bigr) - p(x)}{|X| - 1}.
\]

We establish the hollow doubly stochastic matrix representation
`PaperLib.ProbabilityTheory.yagerNegMatrix`, simplex closure and sharp coordinate bounds on
`ProbabilityTheory.IsProbDist`, the unique fixed point
`PaperLib.ProbabilityTheory.uniformFintypeDist`, the binary coordinate swap and involution when
$|X| = 2$, closed-form $k$-fold iterates and exact $\ell^1$ contraction identities with exponential
convergence to uniformity when $|X| \ge 3$, the lift `PaperLib.PMF.yagerNeg` to probability mass
functions, monotonicity and $|X| \ge 3$ uniformity rigidity of discrete Shannon entropy
(`InformationTheory.pmfShannonEntropyReal` and `InformationTheory.pmfEntropyBase`), general convex
and concave Jensen inequalities pairing $p$ with $\mathcal{N}(p)$, and concrete ternary and binary
witnesses demonstrating strict entropy increase for $|X| = 3$ and sharpness of $|X| \ge 3$ at
$|X| = 2$.

## Main declarations

- `PaperLib.ProbabilityTheory.yagerNegMatrix`,
  `PaperLib.ProbabilityTheory.isSymm_yagerNegMatrix`,
  `PaperLib.ProbabilityTheory.yagerNegMatrix_mem_doublyStochastic`: hollow uniform off-diagonal
  matrix and its membership in `doublyStochastic ℝ X`.
- `PaperLib.ProbabilityTheory.uniformFintypeDist`,
  `PaperLib.ProbabilityTheory.isProbDist_uniformFintypeDist`,
  `PaperLib.ProbabilityTheory.yagerNeg`,
  `PaperLib.ProbabilityTheory.yagerNeg_eq_sum_erase`,
  `PaperLib.ProbabilityTheory.yagerNegMatrix_mulVec`,
  `PaperLib.ProbabilityTheory.IsProbDist.yagerNeg`: uniform real distribution on finite types,
  Yager negation without `DecidableEq`, matrix-vector action, and simplex closure with sharp bounds.
- `PaperLib.ProbabilityTheory.yagerNeg_uniformFintypeDist`,
  `PaperLib.ProbabilityTheory.IsProbDist.yagerNeg_eq_self_iff`,
  `PaperLib.ProbabilityTheory.yagerNeg_yagerNeg_of_card_eq_two`,
  `PaperLib.ProbabilityTheory.yagerNeg_yagerNeg_of_sum_eq_one`,
  `PaperLib.ProbabilityTheory.iterate_yagerNeg_sub_inv_card`,
  `PaperLib.ProbabilityTheory.sum_abs_iterate_yagerNeg_sub_uniformFintypeDist`,
  `PaperLib.ProbabilityTheory.sum_abs_sub_iterate_yagerNeg`,
  `PaperLib.ProbabilityTheory.tendsto_iterate_yagerNeg`: fixed-point characterization, binary
  involution, closed-form iterates, exact $\ell^1$ contraction formulas, and asymptotic convergence.
- `PaperLib.PMF.yagerNeg`, `PaperLib.PMF.yagerNeg_uniformFintype`,
  `PaperLib.PMF.yagerNeg_eq_self_iff`,
  `PaperLib.InformationTheory.sum_negMulLog_le_yagerNeg`,
  `PaperLib.InformationTheory.sum_negMulLog_eq_yagerNeg_iff`,
  `PaperLib.InformationTheory.pmfShannonEntropyReal_le_yagerNeg`,
  `PaperLib.InformationTheory.pmfShannonEntropyReal_eq_yagerNeg_iff`,
  `PaperLib.InformationTheory.pmfEntropyBase_le_yagerNeg`,
  `PaperLib.InformationTheory.pmfEntropyBase_eq_yagerNeg_iff`: `PMF` lift and discrete Shannon
  entropy monotonicity with $|X| \ge 3$ uniformity rigidity.
- `PaperLib.ProbabilityTheory.inv_card_mul_add_yagerNeg`,
  `PaperLib.ProbabilityTheory.convexOn_map_yagerNeg_le`,
  `PaperLib.ProbabilityTheory.concaveOn_le_map_yagerNeg`,
  `PaperLib.ProbabilityTheory.IsProbDist.map_inv_card_le_yagerNeg`,
  `PaperLib.ProbabilityTheory.IsProbDist.map_inv_card_le_sum_yagerNeg`,
  `PaperLib.InformationTheory.exists_fin_three_pmfShannonEntropyReal_lt_yagerNeg`,
  `PaperLib.InformationTheory.exists_fin_two_ne_uniformFintype_pmfShannonEntropyReal_eq_yagerNeg`:
  barycentric convex/concave Jensen bridges and non-vacuity / sharpness witnesses.

## References

* Amit Srivastava, *Interplay between Negation of a Probability Distribution and Jensen
  Inequality*, arXiv:2403.20027 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ENNReal Matrix

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-! ### 1. Hollow uniform off-diagonal matrix -/

section HollowMatrix

private lemma card_pos_real (X : Type*) [Fintype X] [Nonempty X] :
    0 < (Fintype.card X : ℝ) :=
  Nat.cast_pos.mpr Fintype.card_pos

private lemma card_sub_one_pos (X : Type*) [Fintype X] [Nontrivial X] :
    0 < (Fintype.card X : ℝ) - 1 :=
  sub_pos.mpr (by exact_mod_cast Fintype.one_lt_card)

/-- The hollow uniform off-diagonal matrix on a finite type `X` over a division ring `R`, with
diagonal entries `0` and off-diagonal entries `((Fintype.card X : R) - 1)⁻¹`. -/
def yagerNegMatrix (R X : Type*) [Fintype X] [DecidableEq X] [DivisionRing R] : Matrix X X R :=
  Matrix.of fun x y ↦ if x = y then 0 else ((Fintype.card X : R) - 1)⁻¹

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.yagerNegMatrix`. -/
lemma yagerNegMatrix_def (R X : Type*) [Fintype X] [DecidableEq X] [DivisionRing R] :
    yagerNegMatrix R X = Matrix.of fun x y ↦ if x = y then 0 else ((Fintype.card X : R) - 1)⁻¹ := by
  rfl

/-- Entrywise evaluation of `PaperLib.ProbabilityTheory.yagerNegMatrix`. -/
@[simp, grind =] lemma yagerNegMatrix_apply {R X : Type*} [Fintype X] [DecidableEq X]
    [DivisionRing R] (x y : X) :
    yagerNegMatrix R X x y = if x = y then 0 else ((Fintype.card X : R) - 1)⁻¹ := by rfl

/-- The diagonal vector of `PaperLib.ProbabilityTheory.yagerNegMatrix` vanishes identically. -/
@[simp] lemma yagerNegMatrix_diag (R X : Type*) [Fintype X] [DecidableEq X] [DivisionRing R] :
    Matrix.diag (yagerNegMatrix R X) = 0 := by ext x; simp

/-- Every diagonal entry `yagerNegMatrix R X x x` vanishes. -/
lemma yagerNegMatrix_apply_self {R X : Type*} [Fintype X] [DecidableEq X] [DivisionRing R]
    (x : X) : yagerNegMatrix R X x x = 0 := by simp

/-- Every off-diagonal entry `yagerNegMatrix R X x y` (`x ≠ y`) equals
`((Fintype.card X : R) - 1)⁻¹`. -/
lemma yagerNegMatrix_offDiag {R X : Type*} [Fintype X] [DecidableEq X] [DivisionRing R] {x y : X}
    (hxy : x ≠ y) : yagerNegMatrix R X x y = ((Fintype.card X : R) - 1)⁻¹ := by simp [hxy]

/-- The hollow uniform off-diagonal matrix `PaperLib.ProbabilityTheory.yagerNegMatrix` is
symmetric. -/
@[simp] lemma isSymm_yagerNegMatrix (R X : Type*) [Fintype X] [DecidableEq X] [DivisionRing R] :
    (yagerNegMatrix R X).IsSymm := by ext x y; simp [eq_comm]

/-- On any finite nontrivial type `X`, the real Yager negation matrix `yagerNegMatrix ℝ X` is
doubly stochastic. -/
theorem yagerNegMatrix_mem_doublyStochastic (X : Type*) [Fintype X] [DecidableEq X]
    [Nontrivial X] : yagerNegMatrix ℝ X ∈ doublyStochastic ℝ X := by
  rw [mem_doublyStochastic_iff_sum]
  have hpos := card_sub_one_pos X
  have hrow : ∀ x : X, ∑ y, yagerNegMatrix ℝ X x y = 1 := fun x ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), yagerNegMatrix_apply_self, zero_add]
    have hcongr : ∑ y ∈ Finset.univ.erase x, yagerNegMatrix ℝ X x y =
        ∑ _y ∈ Finset.univ.erase x, ((Fintype.card X : ℝ) - 1)⁻¹ :=
      Finset.sum_congr rfl fun y hy ↦ yagerNegMatrix_offDiag (Finset.ne_of_mem_erase hy).symm
    have hcard : ((Finset.univ.erase x).card : ℝ) = (Fintype.card X : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
        Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard, mul_inv_cancel₀ hpos.ne']
  refine ⟨fun x y ↦ ?_, hrow, fun y ↦ ?_⟩
  · rw [yagerNegMatrix_apply]
    split_ifs
    · exact le_rfl
    · exact inv_nonneg.mpr hpos.le
  · exact (Finset.sum_congr rfl fun x _ ↦ (isSymm_yagerNegMatrix ℝ X).apply x y).symm.trans (hrow y)

end HollowMatrix

/-! ### 2. Uniform finite real distribution and real-valued Yager negation -/

section RealNegation

/-- The uniform real-valued distribution vector `x ↦ (Fintype.card X : ℝ)⁻¹` on a finite type
`X`. -/
noncomputable def uniformFintypeDist (X : Type*) [Fintype X] : X → ℝ :=
  fun _ ↦ (Fintype.card X : ℝ)⁻¹

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.uniformFintypeDist`. -/
lemma uniformFintypeDist_def (X : Type*) [Fintype X] :
    uniformFintypeDist X = fun _ ↦ (Fintype.card X : ℝ)⁻¹ := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.uniformFintypeDist`. -/
@[simp, grind =] lemma uniformFintypeDist_apply (X : Type*) [Fintype X] (x : X) :
    uniformFintypeDist X x = (Fintype.card X : ℝ)⁻¹ := by rfl

/-- On a nonempty finite type `X`, every coordinate of `uniformFintypeDist X` is strictly
positive. -/
lemma uniformFintypeDist_pos {X : Type*} [Fintype X] [Nonempty X] (x : X) :
    0 < uniformFintypeDist X x := inv_pos.mpr (card_pos_real X)

/-- On any nonempty finite type `X`, `uniformFintypeDist X` satisfies `IsProbDist`. -/
theorem isProbDist_uniformFintypeDist (X : Type*) [Fintype X] [Nonempty X] :
    IsProbDist (uniformFintypeDist X) := by
  rw [isProbDist_iff]
  refine ⟨fun x ↦ (uniformFintypeDist_pos x).le, ?_⟩
  simp only [uniformFintypeDist_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (card_pos_real X).ne'

/-- Converting `PMF.uniformFintype X` to a real distribution yields `uniformFintypeDist X`. -/
@[simp] lemma toProbDist_uniformFintype (X : Type*) [Fintype X] [Nonempty X] :
    (PMF.uniformFintype X).toProbDist = uniformFintypeDist X := by ext x; simp

/-- Lifting `isProbDist_uniformFintypeDist X` to `PMF X` recovers `PMF.uniformFintype X`. -/
@[simp] lemma toPMF_uniformFintypeDist (X : Type*) [Fintype X] [Nonempty X] :
    (isProbDist_uniformFintypeDist X).toPMF = PMF.uniformFintype X := by
  ext x
  rw [IsProbDist.toPMF_apply, uniformFintypeDist_apply, PMF.uniformFintype_apply,
    ENNReal.ofReal_inv_of_pos (card_pos_real X), ENNReal.ofReal_natCast]

/-- Yager's negation of a real-valued function `p : X → ℝ` on a finite type `X`, defined without
requiring decidable equality as `((∑ y, p y) - p x) / ((Fintype.card X : ℝ) - 1)`. -/
noncomputable def yagerNeg {X : Type*} [Fintype X] (p : X → ℝ) (x : X) : ℝ :=
  ((∑ y, p y) - p x) / ((Fintype.card X : ℝ) - 1)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.yagerNeg`. -/
lemma yagerNeg_def {X : Type*} [Fintype X] (p : X → ℝ) :
    yagerNeg p = fun x ↦ ((∑ y, p y) - p x) / ((Fintype.card X : ℝ) - 1) := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.yagerNeg`. -/
@[simp, grind =] lemma yagerNeg_apply {X : Type*} [Fintype X] (p : X → ℝ) (x : X) :
    yagerNeg p x = ((∑ y, p y) - p x) / ((Fintype.card X : ℝ) - 1) := by rfl

/-- Off-diagonal sum representation of `yagerNeg p x` as the uniform average of `p` over
`Finset.univ.erase x`. -/
theorem yagerNeg_eq_sum_erase {X : Type*} [Fintype X] [DecidableEq X] (p : X → ℝ) (x : X) :
    yagerNeg p x = (∑ y ∈ Finset.univ.erase x, p y) / ((Fintype.card X : ℝ) - 1) := by
  rw [yagerNeg_apply, Finset.sum_erase_eq_sub (Finset.mem_univ x)]

/-- Whenever `∑ y, p y = 1`, `yagerNeg p x` simplifies to
`(1 - p x) / ((Fintype.card X : ℝ) - 1)`. -/
theorem yagerNeg_of_sum_eq_one {X : Type*} [Fintype X] {p : X → ℝ} (hp : ∑ y, p y = 1) (x : X) :
    yagerNeg p x = (1 - p x) / ((Fintype.card X : ℝ) - 1) := by
  rw [yagerNeg_apply, hp]

/-- For a probability distribution `p`, `yagerNeg p x = (1 - p x) / ((Fintype.card X : ℝ) - 1)`. -/
theorem IsProbDist.yagerNeg_apply {X : Type*} [Fintype X] {p : X → ℝ} (hp : IsProbDist p)
    (x : X) : PaperLib.ProbabilityTheory.yagerNeg p x = (1 - p x) / ((Fintype.card X : ℝ) - 1) :=
  yagerNeg_of_sum_eq_one hp.sum_eq_one x

/-- Left-multiplying `p : X → ℝ` by `yagerNegMatrix ℝ X` produces `yagerNeg p`. -/
theorem yagerNegMatrix_mulVec {X : Type*} [Fintype X] [DecidableEq X] (p : X → ℝ) :
    yagerNegMatrix ℝ X *ᵥ p = yagerNeg p := by
  ext x
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ x),
    yagerNegMatrix_apply_self, zero_mul, zero_add]
  have hcongr : ∑ y ∈ Finset.univ.erase x, yagerNegMatrix ℝ X x y * p y =
      ∑ y ∈ Finset.univ.erase x, ((Fintype.card X : ℝ) - 1)⁻¹ * p y :=
    Finset.sum_congr rfl fun y hy ↦ by
      rw [yagerNegMatrix_offDiag (Finset.ne_of_mem_erase hy).symm]
  rw [hcongr, ← Finset.mul_sum, yagerNeg_eq_sum_erase, div_eq_inv_mul]

/-- Yager negation is equivariant under any equivalence `e : X ≃ Y` between finite types. -/
theorem yagerNeg_comp_equiv {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y) (p : Y → ℝ) :
    yagerNeg (p ∘ e) = yagerNeg p ∘ e := by
  ext x
  simp only [Function.comp_apply, yagerNeg_apply, Equiv.sum_comp e, Fintype.card_congr e]

/-- Yager negation preserves invariance under any permutation `σ : Equiv.Perm X`. -/
theorem yagerNeg_comp_perm_of_eq {X : Type*} [Fintype X] {p : X → ℝ} {σ : Equiv.Perm X}
    (hσ : p ∘ σ = p) : yagerNeg p ∘ σ = yagerNeg p := by
  rw [← yagerNeg_comp_equiv σ p, hσ]

/-- On a finite nontrivial type `X`, Yager negation preserves the total coordinate sum
`∑ x, p x`. -/
theorem sum_yagerNeg {X : Type*} [Fintype X] [Nontrivial X] (p : X → ℝ) :
    ∑ x, yagerNeg p x = ∑ x, p x := by
  have hpos := card_sub_one_pos X
  simp only [yagerNeg_apply, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hring : (Fintype.card X : ℝ) * ∑ y, p y - ∑ x, p x =
      ((Fintype.card X : ℝ) - 1) * ∑ x, p x := by ring
  rw [hring, mul_div_cancel_left₀ _ hpos.ne']

/-- On a finite nontrivial type `X`, Yager negation maps every probability distribution to a
probability distribution. -/
theorem IsProbDist.yagerNeg {X : Type*} [Fintype X] [Nontrivial X] {p : X → ℝ}
    (hp : IsProbDist p) : IsProbDist (PaperLib.ProbabilityTheory.yagerNeg p) := by
  rw [isProbDist_iff]
  refine ⟨fun x ↦ ?_, (sum_yagerNeg p).trans hp.sum_eq_one⟩
  rw [IsProbDist.yagerNeg_apply hp]
  exact div_nonneg (sub_nonneg.mpr (hp.le_one x)) (card_sub_one_pos X).le

/-- Every coordinate of `yagerNeg p` is nonnegative when `p` is a probability distribution on a
finite nontrivial type `X`. -/
theorem IsProbDist.yagerNeg_nonneg {X : Type*} [Fintype X] [Nontrivial X] {p : X → ℝ}
    (hp : IsProbDist p) (x : X) : 0 ≤ PaperLib.ProbabilityTheory.yagerNeg p x :=
  (IsProbDist.yagerNeg hp).nonneg x

/-- Every coordinate of `yagerNeg p` is bounded above by `1 / ((Fintype.card X : ℝ) - 1)` when `p`
is a probability distribution on a finite nontrivial type `X`. -/
theorem IsProbDist.yagerNeg_le_inv_card_sub_one {X : Type*} [Fintype X] [Nontrivial X] {p : X → ℝ}
    (hp : IsProbDist p) (x : X) :
    PaperLib.ProbabilityTheory.yagerNeg p x ≤ 1 / ((Fintype.card X : ℝ) - 1) := by
  rw [IsProbDist.yagerNeg_apply hp]
  exact div_le_div_of_nonneg_right (sub_le_self 1 (hp.nonneg x)) (card_sub_one_pos X).le

/-- Every coordinate of `yagerNeg p` is at most `1` when `p` is a probability distribution on a
finite nontrivial type `X`. -/
theorem IsProbDist.yagerNeg_le_one {X : Type*} [Fintype X] [Nontrivial X] {p : X → ℝ}
    (hp : IsProbDist p) (x : X) : PaperLib.ProbabilityTheory.yagerNeg p x ≤ 1 :=
  (IsProbDist.yagerNeg hp).le_one x

/-- Every coordinate of `yagerNeg p` belongs to `[0, 1]` when `p` is a probability distribution on
a finite nontrivial type `X`. -/
theorem IsProbDist.yagerNeg_mem_Icc {X : Type*} [Fintype X] [Nontrivial X] {p : X → ℝ}
    (hp : IsProbDist p) (x : X) : PaperLib.ProbabilityTheory.yagerNeg p x ∈ Set.Icc 0 1 :=
  (IsProbDist.yagerNeg hp).mem_Icc x

/-- For a probability distribution `p` on a finite nontrivial type `X`, `yagerNeg p x > 0` holds if
and only if `p x < 1`. -/
theorem IsProbDist.yagerNeg_pos_iff {X : Type*} [Fintype X] [Nontrivial X] {p : X → ℝ}
    (hp : IsProbDist p) (x : X) : 0 < PaperLib.ProbabilityTheory.yagerNeg p x ↔ p x < 1 := by
  rw [IsProbDist.yagerNeg_apply hp, div_pos_iff_of_pos_right (card_sub_one_pos X), sub_pos]

/-- If every coordinate of a probability distribution `p` on a finite nontrivial type `X` is
strictly positive, then every coordinate of `yagerNeg p` is strictly positive. -/
theorem IsProbDist.yagerNeg_pos_of_pos {X : Type*} [Fintype X] [Nontrivial X] {p : X → ℝ}
    (hp : IsProbDist p) (hpos : ∀ y, 0 < p y) (x : X) :
    0 < PaperLib.ProbabilityTheory.yagerNeg p x := by
  classical
  obtain ⟨y, hyx⟩ := exists_ne x
  have hpair : p x + p y ≤ ∑ z, p z := by
    rw [← Finset.sum_pair hyx.symm]
    exact Finset.sum_le_univ_sum_of_nonneg fun z ↦ hp.nonneg z
  exact (IsProbDist.yagerNeg_pos_iff hp x).mpr (by linarith [hp.sum_eq_one, hpos y])

end RealNegation

/-! ### 3. Fixed-point characterization, binary involution, iterates, and $\ell^1$ contraction -/

section Dynamics

/-- On a finite nontrivial type `X`, the uniform distribution `uniformFintypeDist X` is fixed by
Yager negation. -/
@[simp]
theorem yagerNeg_uniformFintypeDist (X : Type*) [Fintype X] [Nontrivial X] :
    yagerNeg (uniformFintypeDist X) = uniformFintypeDist X := by
  ext x
  have hpos := card_sub_one_pos X
  have hn : (Fintype.card X : ℝ) ≠ 0 := (card_pos_real X).ne'
  rw [IsProbDist.yagerNeg_apply (isProbDist_uniformFintypeDist X), uniformFintypeDist_apply]
  field_simp [hpos.ne', hn]

/-- On the unit-sum hyperplane `∑ y, p y = 1` over a finite nontrivial type `X`, `yagerNeg p = p`
holds if and only if `p x = (Fintype.card X : ℝ)⁻¹` for every `x : X`. -/
theorem yagerNeg_eq_self_iff_forall_eq_of_sum_eq_one {X : Type*} [Fintype X] [Nontrivial X]
    {p : X → ℝ} (hp : ∑ y, p y = 1) :
    yagerNeg p = p ↔ ∀ x, p x = (Fintype.card X : ℝ)⁻¹ := by
  have hpos := card_sub_one_pos X
  have hn : (Fintype.card X : ℝ) ≠ 0 := (card_pos_real X).ne'
  refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · have hx : yagerNeg p x = p x := congr_fun h x
    rw [yagerNeg_of_sum_eq_one hp, div_eq_iff hpos.ne'] at hx
    have hmul : (Fintype.card X : ℝ) * p x = 1 := by linarith
    exact eq_inv_of_mul_eq_one_right hmul
  · have hp_unif : p = uniformFintypeDist X := funext h
    rw [hp_unif, yagerNeg_uniformFintypeDist]

/-- On the unit-sum hyperplane `∑ y, p y = 1` over a finite nontrivial type `X`, `yagerNeg p = p`
holds if and only if `p = uniformFintypeDist X`. -/
theorem yagerNeg_eq_self_iff_of_sum_eq_one {X : Type*} [Fintype X] [Nontrivial X] {p : X → ℝ}
    (hp : ∑ y, p y = 1) : yagerNeg p = p ↔ p = uniformFintypeDist X := by
  rw [yagerNeg_eq_self_iff_forall_eq_of_sum_eq_one hp, funext_iff]
  rfl

/-- For a probability distribution `p` on a finite nontrivial type `X`, `yagerNeg p = p` holds if
and only if `p x = (Fintype.card X : ℝ)⁻¹` for every `x : X`. -/
theorem IsProbDist.yagerNeg_eq_self_iff_forall_eq {X : Type*} [Fintype X] [Nontrivial X]
    {p : X → ℝ} (hp : IsProbDist p) :
    PaperLib.ProbabilityTheory.yagerNeg p = p ↔ ∀ x, p x = (Fintype.card X : ℝ)⁻¹ :=
  yagerNeg_eq_self_iff_forall_eq_of_sum_eq_one hp.sum_eq_one

/-- For a probability distribution `p` on a finite nontrivial type `X`, `yagerNeg p = p` holds if
and only if `p = uniformFintypeDist X`. -/
theorem IsProbDist.yagerNeg_eq_self_iff {X : Type*} [Fintype X] [Nontrivial X] {p : X → ℝ}
    (hp : IsProbDist p) :
    PaperLib.ProbabilityTheory.yagerNeg p = p ↔ p = uniformFintypeDist X :=
  yagerNeg_eq_self_iff_of_sum_eq_one hp.sum_eq_one

/-- On `Fin 2`, Yager negation maps coordinate `0` to `p 1`. -/
theorem yagerNeg_fin_two_zero (p : Fin 2 → ℝ) : yagerNeg p 0 = p 1 := by
  rw [yagerNeg_apply, Fin.sum_univ_two, Fintype.card_fin]
  ring

/-- On `Fin 2`, Yager negation maps coordinate `1` to `p 0`. -/
theorem yagerNeg_fin_two_one (p : Fin 2 → ℝ) : yagerNeg p 1 = p 0 := by
  rw [yagerNeg_apply, Fin.sum_univ_two, Fintype.card_fin]
  ring

/-- On any two-element type (`Fintype.card X = 2`), Yager negation is an involution:
`yagerNeg (yagerNeg p) = p`. -/
theorem yagerNeg_yagerNeg_of_card_eq_two {X : Type*} [Fintype X] (hcard : Fintype.card X = 2)
    (p : X → ℝ) : yagerNeg (yagerNeg p) = p := by
  let e : Fin 2 ≃ X := (Fintype.equivFinOfCardEq hcard).symm
  have hcomp : yagerNeg (yagerNeg p) ∘ e = p ∘ e := by
    rw [← yagerNeg_comp_equiv e (yagerNeg p), ← yagerNeg_comp_equiv e p]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Function.comp_apply, yagerNeg_fin_two_zero, yagerNeg_fin_two_one]
    · simp only [Fin.mk_one, Function.comp_apply, yagerNeg_fin_two_one, yagerNeg_fin_two_zero]
  ext x
  simpa [Function.comp_apply] using congr_fun hcomp (e.symm x)

/-- Closed-form double Yager negation on the unit-sum hyperplane `∑ y, p y = 1`:
`yagerNeg (yagerNeg p) x = (p x + |X| - 2) / (|X| - 1) ^ 2`. -/
theorem yagerNeg_yagerNeg_of_sum_eq_one {X : Type*} [Fintype X] [Nontrivial X] {p : X → ℝ}
    (hp : ∑ y, p y = 1) (x : X) :
    yagerNeg (yagerNeg p) x =
      (p x + (Fintype.card X : ℝ) - 2) / ((Fintype.card X : ℝ) - 1) ^ 2 := by
  have hpos := card_sub_one_pos X
  have hsum : ∑ y, yagerNeg p y = 1 := (sum_yagerNeg p).trans hp
  rw [yagerNeg_of_sum_eq_one hsum, yagerNeg_of_sum_eq_one hp]
  field_simp [hpos.ne']
  ring

/-- On a finite nontrivial type `X`, every iterate `yagerNeg^[k] p` preserves the total coordinate
sum `∑ x, p x`. -/
theorem sum_iterate_yagerNeg {X : Type*} [Fintype X] [Nontrivial X] (p : X → ℝ) (k : ℕ) :
    ∑ x, (yagerNeg^[k] p) x = ∑ x, p x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', sum_yagerNeg, ih]

/-- Exact single-step affine contraction of Yager negation around `(|X|)⁻¹` for `∑ y, p y = 1`:
`yagerNeg p x - |X|⁻¹ = -(|X| - 1)⁻¹ * (p x - |X|⁻¹)`. -/
theorem yagerNeg_sub_inv_card {X : Type*} [Fintype X] [Nontrivial X] {p : X → ℝ}
    (hp : ∑ y, p y = 1) (x : X) :
    yagerNeg p x - (Fintype.card X : ℝ)⁻¹ =
      -((Fintype.card X : ℝ) - 1)⁻¹ * (p x - (Fintype.card X : ℝ)⁻¹) := by
  have hpos := card_sub_one_pos X
  have hn : (Fintype.card X : ℝ) ≠ 0 := (card_pos_real X).ne'
  rw [yagerNeg_of_sum_eq_one hp]
  field_simp [hpos.ne', hn]
  ring

/-- Closed-form $k$-fold iterate of Yager negation around `(|X|)⁻¹` for `∑ y, p y = 1`:
`(yagerNeg^[k] p) x - |X|⁻¹ = (-(|X| - 1)⁻¹) ^ k * (p x - |X|⁻¹)`. -/
theorem iterate_yagerNeg_sub_inv_card {X : Type*} [Fintype X] [Nontrivial X] {p : X → ℝ}
    (hp : ∑ y, p y = 1) (k : ℕ) (x : X) :
    (yagerNeg^[k] p) x - (Fintype.card X : ℝ)⁻¹ =
      (-((Fintype.card X : ℝ) - 1)⁻¹) ^ k * (p x - (Fintype.card X : ℝ)⁻¹) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsum : ∑ y, (yagerNeg^[k] p) y = 1 := (sum_iterate_yagerNeg p k).trans hp
    rw [Function.iterate_succ_apply', yagerNeg_sub_inv_card hsum, ih, pow_succ']
    ring

/-- On a finite nontrivial type `X`, every iterate `yagerNeg^[k] p` of a probability distribution
`p` is a probability distribution. -/
theorem IsProbDist.iterate_yagerNeg {X : Type*} [Fintype X] [Nontrivial X] {p : X → ℝ}
    (hp : IsProbDist p) (k : ℕ) : IsProbDist (PaperLib.ProbabilityTheory.yagerNeg^[k] p) := by
  induction k with
  | zero => exact hp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact IsProbDist.yagerNeg ih

private lemma one_sub_neg_inv_card_sub_one_pow_nonneg (X : Type*) [Fintype X] [Nontrivial X]
    (k : ℕ) : 0 ≤ 1 - (-((Fintype.card X : ℝ) - 1)⁻¹) ^ k := by
  have hge1 : (1 : ℝ) ≤ (Fintype.card X : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ Fintype.card X := by exact_mod_cast Fintype.one_lt_card
    linarith
  have hinv_le : ((Fintype.card X : ℝ) - 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
  have hinv_pos : 0 ≤ ((Fintype.card X : ℝ) - 1)⁻¹ := inv_nonneg.mpr (by linarith)
  have habs : |(-((Fintype.card X : ℝ) - 1)⁻¹) ^ k| ≤ 1 := by
    rw [abs_pow, abs_neg, abs_of_nonneg hinv_pos]
    exact pow_le_one₀ hinv_pos hinv_le
  linarith [le_abs_self ((-((Fintype.card X : ℝ) - 1)⁻¹) ^ k)]

/-- Exact $\ell^1$ distance between the $k$-th Yager negation iterate `yagerNeg^[k] p` and the
uniform distribution `uniformFintypeDist X` for `∑ y, p y = 1`. -/
theorem sum_abs_iterate_yagerNeg_sub_uniformFintypeDist {X : Type*} [Fintype X] [Nontrivial X]
    {p : X → ℝ} (hp : ∑ y, p y = 1) (k : ℕ) :
    ∑ x, |(yagerNeg^[k] p) x - uniformFintypeDist X x| =
      (((Fintype.card X : ℝ) - 1)⁻¹) ^ k * ∑ x, |p x - uniformFintypeDist X x| := by
  have hpos : 0 < ((Fintype.card X : ℝ) - 1)⁻¹ := inv_pos.mpr (card_sub_one_pos X)
  have hterm : ∀ x, |(yagerNeg^[k] p) x - uniformFintypeDist X x| =
      (((Fintype.card X : ℝ) - 1)⁻¹) ^ k * |p x - uniformFintypeDist X x| := fun x ↦ by
    rw [uniformFintypeDist_apply, iterate_yagerNeg_sub_inv_card hp k x, abs_mul, abs_pow, abs_neg,
      abs_of_pos hpos]
  simp_rw [hterm, ← Finset.mul_sum]

/-- Exact $\ell^1$ displacement between `p` and its $k$-th Yager negation iterate `yagerNeg^[k] p`
expressed with `|1 - (-(|X| - 1)⁻¹) ^ k|` for `∑ y, p y = 1`. -/
theorem sum_abs_sub_iterate_yagerNeg_eq_abs {X : Type*} [Fintype X] [Nontrivial X] {p : X → ℝ}
    (hp : ∑ y, p y = 1) (k : ℕ) :
    ∑ x, |p x - (yagerNeg^[k] p) x| =
      |1 - (-((Fintype.card X : ℝ) - 1)⁻¹) ^ k| * ∑ x, |p x - uniformFintypeDist X x| := by
  have hterm : ∀ x, |p x - (yagerNeg^[k] p) x| =
      |1 - (-((Fintype.card X : ℝ) - 1)⁻¹) ^ k| * |p x - uniformFintypeDist X x| := fun x ↦ by
    have hsub : p x - (yagerNeg^[k] p) x =
        (1 - (-((Fintype.card X : ℝ) - 1)⁻¹) ^ k) * (p x - uniformFintypeDist X x) := by
      have hit := iterate_yagerNeg_sub_inv_card hp k x
      rw [uniformFintypeDist_apply]
      linarith
    rw [hsub, abs_mul]
  simp_rw [hterm, ← Finset.mul_sum]

/-- Exact $\ell^1$ displacement between `p` and its $k$-th Yager negation iterate `yagerNeg^[k] p`
for `∑ y, p y = 1`, with the outer absolute value simplified via
`1 - (-(|X| - 1)⁻¹) ^ k ≥ 0`. -/
theorem sum_abs_sub_iterate_yagerNeg {X : Type*} [Fintype X] [Nontrivial X] {p : X → ℝ}
    (hp : ∑ y, p y = 1) (k : ℕ) :
    ∑ x, |p x - (yagerNeg^[k] p) x| =
      (1 - (-((Fintype.card X : ℝ) - 1)⁻¹) ^ k) * ∑ x, |p x - uniformFintypeDist X x| := by
  rw [sum_abs_sub_iterate_yagerNeg_eq_abs hp k,
    abs_of_nonneg (one_sub_neg_inv_card_sub_one_pow_nonneg X k)]

/-- When `3 ≤ Fintype.card X` and `∑ y, p y = 1`, the iterates `(yagerNeg^[k] p) x` converge to
`uniformFintypeDist X x` as `k → ∞`. -/
theorem tendsto_iterate_yagerNeg {X : Type*} [Fintype X] (hcard : 3 ≤ Fintype.card X) {p : X → ℝ}
    (hp : ∑ y, p y = 1) (x : X) :
    Filter.Tendsto (fun k ↦ (yagerNeg^[k] p) x) Filter.atTop
      (nhds (uniformFintypeDist X x)) := by
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hgt1 : (1 : ℝ) < (Fintype.card X : ℝ) - 1 := by
    have h3 : (3 : ℝ) ≤ Fintype.card X := by exact_mod_cast hcard
    linarith
  have habs : |-((Fintype.card X : ℝ) - 1)⁻¹| < 1 := by
    rw [abs_neg, abs_of_pos (inv_pos.mpr (zero_lt_one.trans hgt1))]
    exact inv_lt_one_of_one_lt₀ hgt1
  have hpow : Filter.Tendsto (fun k : ℕ ↦ (-((Fintype.card X : ℝ) - 1)⁻¹) ^ k)
      Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs
  have hform : (fun k ↦ (yagerNeg^[k] p) x) = fun k ↦
      uniformFintypeDist X x +
        (-((Fintype.card X : ℝ) - 1)⁻¹) ^ k * (p x - (Fintype.card X : ℝ)⁻¹) := by
    ext k
    linarith [iterate_yagerNeg_sub_inv_card hp k x, uniformFintypeDist_apply X x]
  rw [hform]
  simpa using tendsto_const_nhds.add (hpow.mul_const (p x - (Fintype.card X : ℝ)⁻¹))

end Dynamics

end PaperLib.ProbabilityTheory

/-! ### 4. Lift of Yager negation to `PMF` -/

namespace PaperLib.PMF

/-- Yager's maximum-entropy negation lifted to probability mass functions on a finite nontrivial
type `X`. -/
noncomputable def yagerNeg {X : Type*} [Fintype X] [Nontrivial X] (p : _root_.PMF X) :
    _root_.PMF X :=
  (PaperLib.ProbabilityTheory.IsProbDist.yagerNeg p.isProbDist_toProbDist).toPMF

/-- Definitional unfolding of `PaperLib.PMF.yagerNeg`. -/
lemma yagerNeg_def {X : Type*} [Fintype X] [Nontrivial X] (p : _root_.PMF X) :
    yagerNeg p =
      (PaperLib.ProbabilityTheory.IsProbDist.yagerNeg p.isProbDist_toProbDist).toPMF := by rfl

/-- Extended-nonnegative-real evaluation of `PaperLib.PMF.yagerNeg p` at `x : X`. -/
lemma yagerNeg_apply {X : Type*} [Fintype X] [Nontrivial X] (p : _root_.PMF X) (x : X) :
    yagerNeg p x = ENNReal.ofReal (PaperLib.ProbabilityTheory.yagerNeg p.toProbDist x) := by rfl

/-- Real point-mass evaluation `(PaperLib.PMF.yagerNeg p x).toReal` equals
`PaperLib.ProbabilityTheory.yagerNeg p.toProbDist x`. -/
@[simp, grind =] lemma toReal_yagerNeg_apply {X : Type*} [Fintype X] [Nontrivial X]
    (p : _root_.PMF X) (x : X) :
    (yagerNeg p x).toReal = PaperLib.ProbabilityTheory.yagerNeg p.toProbDist x :=
  (PaperLib.ProbabilityTheory.IsProbDist.yagerNeg p.isProbDist_toProbDist).toReal_toPMF_apply x

/-- Converting `PaperLib.PMF.yagerNeg p` to a real distribution commutes with
`PaperLib.ProbabilityTheory.yagerNeg`. -/
@[simp] lemma toProbDist_yagerNeg {X : Type*} [Fintype X] [Nontrivial X] (p : _root_.PMF X) :
    (yagerNeg p).toProbDist = PaperLib.ProbabilityTheory.yagerNeg p.toProbDist :=
  (PaperLib.ProbabilityTheory.IsProbDist.yagerNeg p.isProbDist_toProbDist).toProbDist_toPMF

/-- The uniform probability mass function `PMF.uniformFintype X` is fixed by
`PaperLib.PMF.yagerNeg`. -/
@[simp] theorem yagerNeg_uniformFintype (X : Type*) [Fintype X] [Nontrivial X] :
    yagerNeg (_root_.PMF.uniformFintype X) = _root_.PMF.uniformFintype X := by
  ext x
  rw [yagerNeg_apply, PaperLib.ProbabilityTheory.toProbDist_uniformFintype,
    PaperLib.ProbabilityTheory.yagerNeg_uniformFintypeDist,
    ← _root_.ProbabilityTheory.IsProbDist.toPMF_apply
      (PaperLib.ProbabilityTheory.isProbDist_uniformFintypeDist X),
    PaperLib.ProbabilityTheory.toPMF_uniformFintypeDist]

/-- On a finite nontrivial type `X`, `yagerNeg p = p` holds if and only if
`p = PMF.uniformFintype X`. -/
theorem yagerNeg_eq_self_iff {X : Type*} [Fintype X] [Nontrivial X] (p : _root_.PMF X) :
    yagerNeg p = p ↔ p = _root_.PMF.uniformFintype X := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ yagerNeg_uniformFintype X⟩
  have hprob : PaperLib.ProbabilityTheory.yagerNeg p.toProbDist = p.toProbDist := by
    rw [← toProbDist_yagerNeg p, h]
  have hunif : p.toProbDist = PaperLib.ProbabilityTheory.uniformFintypeDist X :=
    (PaperLib.ProbabilityTheory.IsProbDist.yagerNeg_eq_self_iff p.isProbDist_toProbDist).mp hprob
  rw [← p.toPMF_toProbDist, ← PaperLib.ProbabilityTheory.toPMF_uniformFintypeDist X]
  ext x; simp [hunif]

end PaperLib.PMF

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-- Lifting `IsProbDist.yagerNeg hp` via `IsProbDist.toPMF` commutes with
`PaperLib.PMF.yagerNeg`. -/
@[grind =] lemma IsProbDist.toPMF_yagerNeg {X : Type*} [Fintype X] [Nontrivial X] {p : X → ℝ}
    (hp : IsProbDist p) : (IsProbDist.yagerNeg hp).toPMF = PaperLib.PMF.yagerNeg hp.toPMF := by
  ext x; simp [PaperLib.PMF.yagerNeg_apply]

end PaperLib.ProbabilityTheory

/-! ### 5. Discrete Shannon entropy monotonicity and $|X| \ge 3$ uniformity rigidity -/

namespace PaperLib.InformationTheory

section EntropyMonotonicity

open _root_.InformationTheory _root_.ProbabilityTheory PaperLib.ProbabilityTheory

private lemma pointwise_negMulLog_yagerNeg_ge {X : Type*} [Fintype X] [DecidableEq X]
    [Nontrivial X] {p : X → ℝ} (hp : IsProbDist p) (x : X) :
    ((Fintype.card X : ℝ) - 1)⁻¹ * ∑ y ∈ Finset.univ.erase x, Real.negMulLog (p y) ≤
      Real.negMulLog (yagerNeg p x) := by
  have hpos : 0 < ((Fintype.card X : ℝ) - 1)⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (by exact_mod_cast Fintype.one_lt_card))
  have hw0 : ∀ y ∈ Finset.univ.erase x, (0 : ℝ) ≤ ((Fintype.card X : ℝ) - 1)⁻¹ :=
    fun _ _ ↦ hpos.le
  have hw1 : ∑ _y ∈ Finset.univ.erase x, ((Fintype.card X : ℝ) - 1)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ, Nat.cast_sub Fintype.card_pos, Nat.cast_one, mul_inv_cancel₀
        (sub_pos.mpr (by exact_mod_cast Fintype.one_lt_card : (1 : ℝ) < Fintype.card X)).ne']
  have hmem : ∀ y ∈ Finset.univ.erase x, p y ∈ Set.Ici (0 : ℝ) := fun y _ ↦ hp.nonneg y
  have hjensen := Real.strictConcaveOn_negMulLog.concaveOn.le_map_sum hw0 hw1 hmem
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  rwa [← div_eq_inv_mul (∑ y ∈ Finset.univ.erase x, p y), ← yagerNeg_eq_sum_erase] at hjensen

private lemma sum_inv_mul_sum_erase_eq {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
    (g : X → ℝ) :
    ∑ x : X, ((Fintype.card X : ℝ) - 1)⁻¹ * ∑ y ∈ Finset.univ.erase x, g y = ∑ x : X, g x := by
  have hpos : 0 < (Fintype.card X : ℝ) - 1 :=
    sub_pos.mpr (by exact_mod_cast Fintype.one_lt_card)
  simp_rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hring : (Fintype.card X : ℝ) * ∑ y, g y - ∑ x, g x =
      ((Fintype.card X : ℝ) - 1) * ∑ x, g x := by ring
  rw [hring, inv_mul_cancel_left₀ hpos.ne']

/-- **Shannon entropy monotonicity under Yager negation (real distributions)**: for every
probability distribution `p` on a finite nontrivial type `X`,
`∑ x, Real.negMulLog (p x) ≤ ∑ x, Real.negMulLog (yagerNeg p x)`. -/
theorem sum_negMulLog_le_yagerNeg {X : Type*} [Fintype X] [Nontrivial X] {p : X → ℝ}
    (hp : IsProbDist p) :
    ∑ x, Real.negMulLog (p x) ≤ ∑ x, Real.negMulLog (yagerNeg p x) := by
  classical
  rw [← sum_inv_mul_sum_erase_eq (fun x ↦ Real.negMulLog (p x))]
  exact Finset.sum_le_sum fun x _ ↦ pointwise_negMulLog_yagerNeg_ge hp x

/-- **Uniformity rigidity of Shannon entropy under Yager negation (`|X| ≥ 3`)**: when
`3 ≤ Fintype.card X`, a probability distribution `p : X → ℝ` satisfies
`∑ x, Real.negMulLog (p x) = ∑ x, Real.negMulLog (yagerNeg p x)` if and only if
`p = uniformFintypeDist X`. -/
theorem sum_negMulLog_eq_yagerNeg_iff {X : Type*} [Fintype X] (hcard : 3 ≤ Fintype.card X)
    {p : X → ℝ} (hp : IsProbDist p) :
    ∑ x, Real.negMulLog (p x) = ∑ x, Real.negMulLog (yagerNeg p x) ↔
      p = uniformFintypeDist X := by
  classical
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h, yagerNeg_uniformFintypeDist]⟩
  have hsum_eq :
      ∑ z : X, ((Fintype.card X : ℝ) - 1)⁻¹ * ∑ y ∈ Finset.univ.erase z, Real.negMulLog (p y) =
        ∑ z : X, Real.negMulLog (yagerNeg p z) := by
    rwa [sum_inv_mul_sum_erase_eq]
  have hpt : ∀ z : X, Real.negMulLog (yagerNeg p z) =
      ((Fintype.card X : ℝ) - 1)⁻¹ * ∑ y ∈ Finset.univ.erase z, Real.negMulLog (p y) := fun z ↦
    ((Finset.sum_eq_sum_iff_of_le fun x _ ↦ pointwise_negMulLog_yagerNeg_ge hp x).mp
      hsum_eq z (Finset.mem_univ z)).symm
  have hpos : 0 < ((Fintype.card X : ℝ) - 1)⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (by exact_mod_cast Fintype.one_lt_card))
  have hconst_erase : ∀ z : X, ∀ ⦃j⦄, j ∈ Finset.univ.erase z →
      ∀ ⦃k⦄, k ∈ Finset.univ.erase z → p j = p k := fun z ↦ by
    have hw1 : ∑ _y ∈ Finset.univ.erase z, ((Fintype.card X : ℝ) - 1)⁻¹ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ z),
        Finset.card_univ, Nat.cast_sub Fintype.card_pos, Nat.cast_one, mul_inv_cancel₀
          (sub_pos.mpr (by exact_mod_cast Fintype.one_lt_card : (1 : ℝ) < Fintype.card X)).ne']
    have hz := hpt z
    rw [yagerNeg_eq_sum_erase, div_eq_inv_mul, Finset.mul_sum, Finset.mul_sum] at hz
    exact (Real.strictConcaveOn_negMulLog.map_sum_eq_iff_of_pos (fun _ _ ↦ hpos) hw1
      (fun y _ ↦ hp.nonneg y)).mp hz
  have hconst : ∀ x y : X, p x = p y := fun x y ↦ by
    rcases eq_or_ne x y with rfl | hxy
    · rfl
    · have hsub : ({x, y} : Finset X) ⊆ Finset.univ := Finset.subset_univ _
      have hcard_sdiff : 0 < (Finset.univ \ ({x, y} : Finset X)).card := by
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Finset.card_pair hxy]
        omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hcard_sdiff
      have hzx : x ≠ z := fun hxz ↦ (Finset.mem_sdiff.mp hz).2 (by simp [hxz])
      have hzy : y ≠ z := fun hyz ↦ (Finset.mem_sdiff.mp hz).2 (by simp [hyz])
      exact hconst_erase z (Finset.mem_erase.mpr ⟨hzx, Finset.mem_univ x⟩)
        (Finset.mem_erase.mpr ⟨hzy, Finset.mem_univ y⟩)
  ext x
  have hsum1 : (Fintype.card X : ℝ) * p x = 1 := by
    have hc : ∑ y : X, p y = ∑ _y : X, p x := Finset.sum_congr rfl fun y _ ↦ hconst y x
    rw [hp.sum_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hc
    exact hc.symm
  rw [uniformFintypeDist_apply]
  exact eq_inv_of_mul_eq_one_right hsum1

/-- Strict Shannon entropy increase on `[Fintype X]` with `3 ≤ Fintype.card X` for every
non-uniform probability distribution `p ≠ uniformFintypeDist X`. -/
theorem sum_negMulLog_lt_yagerNeg_of_ne {X : Type*} [Fintype X] (hcard : 3 ≤ Fintype.card X)
    {p : X → ℝ} (hp : IsProbDist p) (hne : p ≠ uniformFintypeDist X) :
    ∑ x, Real.negMulLog (p x) < ∑ x, Real.negMulLog (yagerNeg p x) := by
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact lt_of_le_of_ne (sum_negMulLog_le_yagerNeg hp)
    (mt (sum_negMulLog_eq_yagerNeg_iff hcard hp).mp hne)

/-- **Shannon entropy monotonicity under Yager negation (`PMF`)**: for every `p : PMF X` on a
finite nontrivial type `X`,
`pmfShannonEntropyReal p ≤ pmfShannonEntropyReal (PaperLib.PMF.yagerNeg p)`. -/
theorem pmfShannonEntropyReal_le_yagerNeg {X : Type*} [Fintype X] [Nontrivial X] (p : PMF X) :
    pmfShannonEntropyReal p ≤ pmfShannonEntropyReal (PaperLib.PMF.yagerNeg p) := by
  simp only [pmfShannonEntropyReal_def, PaperLib.PMF.toReal_yagerNeg_apply]
  exact sum_negMulLog_le_yagerNeg p.isProbDist_toProbDist

/-- **Uniformity rigidity of `pmfShannonEntropyReal` under Yager negation (`|X| ≥ 3`)**: when
`3 ≤ Fintype.card X`, `pmfShannonEntropyReal p = pmfShannonEntropyReal (PaperLib.PMF.yagerNeg p)`
holds if and only if `p = PMF.uniformFintype X`. -/
theorem pmfShannonEntropyReal_eq_yagerNeg_iff {X : Type*} [Fintype X] [Nontrivial X]
    (hcard : 3 ≤ Fintype.card X) (p : PMF X) :
    pmfShannonEntropyReal p = pmfShannonEntropyReal (PaperLib.PMF.yagerNeg p) ↔
      p = PMF.uniformFintype X := by
  simp only [pmfShannonEntropyReal_def, PaperLib.PMF.toReal_yagerNeg_apply]
  change (∑ x, Real.negMulLog (p.toProbDist x) =
      ∑ x, Real.negMulLog (yagerNeg p.toProbDist x)) ↔ p = PMF.uniformFintype X
  rw [sum_negMulLog_eq_yagerNeg_iff hcard p.isProbDist_toProbDist]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, toProbDist_uniformFintype]⟩
  rw [← p.toPMF_toProbDist, ← toPMF_uniformFintypeDist X]
  ext x
  simp [h]

/-- Strict increase of `pmfShannonEntropyReal` under Yager negation when `3 ≤ Fintype.card X` and
`p ≠ PMF.uniformFintype X`. -/
theorem pmfShannonEntropyReal_lt_yagerNeg_of_ne {X : Type*} [Fintype X] [Nontrivial X]
    (hcard : 3 ≤ Fintype.card X) {p : PMF X} (hne : p ≠ PMF.uniformFintype X) :
    pmfShannonEntropyReal p < pmfShannonEntropyReal (PaperLib.PMF.yagerNeg p) :=
  lt_of_le_of_ne (pmfShannonEntropyReal_le_yagerNeg p)
    (mt (pmfShannonEntropyReal_eq_yagerNeg_iff hcard p).mp hne)

/-- **Base-$D$ Shannon entropy monotonicity under Yager negation**: for every natural base `D` and
`p : PMF X` on a finite nontrivial type `X`,
`pmfEntropyBase D p ≤ pmfEntropyBase D (PaperLib.PMF.yagerNeg p)`. -/
theorem pmfEntropyBase_le_yagerNeg {X : Type*} [Fintype X] [Nontrivial X] (D : ℕ) (p : PMF X) :
    pmfEntropyBase D p ≤ pmfEntropyBase D (PaperLib.PMF.yagerNeg p) := by
  rw [pmfEntropyBase_def, pmfEntropyBase_def, ← pmfShannonEntropyReal_def,
    ← pmfShannonEntropyReal_def]
  rcases eq_or_ne D 0 with rfl | _
  · simp
  · exact div_le_div_of_nonneg_right (pmfShannonEntropyReal_le_yagerNeg p)
      (Real.log_natCast_nonneg D)

/-- **Uniformity rigidity of base-$D$ Shannon entropy under Yager negation (`|X| ≥ 3`, `D ≥ 2`)**:
`pmfEntropyBase D p = pmfEntropyBase D (PaperLib.PMF.yagerNeg p)` holds if and only if
`p = PMF.uniformFintype X`. -/
theorem pmfEntropyBase_eq_yagerNeg_iff {X : Type*} [Fintype X] [Nontrivial X]
    (hcard : 3 ≤ Fintype.card X) {D : ℕ} (hD : 2 ≤ D) (p : PMF X) :
    pmfEntropyBase D p = pmfEntropyBase D (PaperLib.PMF.yagerNeg p) ↔
      p = PMF.uniformFintype X := by
  have hlog : Real.log (D : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < D))).ne'
  rw [pmfEntropyBase_def, pmfEntropyBase_def, ← pmfShannonEntropyReal_def,
    ← pmfShannonEntropyReal_def, div_left_inj₀ hlog]
  exact pmfShannonEntropyReal_eq_yagerNeg_iff hcard p

end EntropyMonotonicity

end PaperLib.InformationTheory

/-! ### 6. General convex and concave Jensen bridges for `(p, yagerNeg p)` -/

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

section JensenBridges

/-- Pointwise convex combination identity pairing `p x` and `yagerNeg p x` with weights `|X|⁻¹` and
`(|X| - 1) / |X|` whenever `∑ y, p y = 1`. -/
theorem inv_card_mul_add_yagerNeg {X : Type*} [Fintype X] [Nontrivial X] {p : X → ℝ}
    (hp : ∑ y, p y = 1) (x : X) :
    (Fintype.card X : ℝ)⁻¹ * p x +
        (((Fintype.card X : ℝ) - 1) / (Fintype.card X : ℝ)) * yagerNeg p x =
      (Fintype.card X : ℝ)⁻¹ := by
  have hpos := card_sub_one_pos X
  have hn : (Fintype.card X : ℝ) ≠ 0 := (card_pos_real X).ne'
  rw [yagerNeg_of_sum_eq_one hp]
  field_simp [hpos.ne', hn]
  ring

/-- Off-diagonal convex Jensen inequality for `yagerNeg p x`: if `f` is convex on `I` and
`p y ∈ I` for all `y ≠ x`, then `f (yagerNeg p x) ≤ (|X| - 1)⁻¹ * ∑ y ∈ univ.erase x, f (p y)`
(without requiring `IsProbDist p` or unit sum). -/
theorem convexOn_map_yagerNeg_le {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
    {I : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ I f) {p : X → ℝ} {x : X}
    (hpI : ∀ y ≠ x, p y ∈ I) :
    f (yagerNeg p x) ≤
      ((Fintype.card X : ℝ) - 1)⁻¹ * ∑ y ∈ Finset.univ.erase x, f (p y) := by
  have hpos : 0 < (Fintype.card X : ℝ) - 1 := card_sub_one_pos X
  have hw0 : ∀ y ∈ Finset.univ.erase x, (0 : ℝ) ≤ ((Fintype.card X : ℝ) - 1)⁻¹ :=
    fun _ _ ↦ inv_nonneg.mpr hpos.le
  have hw1 : ∑ _y ∈ Finset.univ.erase x, ((Fintype.card X : ℝ) - 1)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ, Nat.cast_sub Fintype.card_pos, Nat.cast_one, mul_inv_cancel₀ hpos.ne']
  have hjensen := hf.map_sum_le hw0 hw1 (fun y hy ↦ hpI y (Finset.ne_of_mem_erase hy))
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  rwa [← div_eq_inv_mul (∑ y ∈ Finset.univ.erase x, p y), ← yagerNeg_eq_sum_erase] at hjensen

/-- Off-diagonal concave Jensen inequality for `yagerNeg p x`: if `f` is concave on `I` and
`p y ∈ I` for all `y ≠ x`, then `(|X| - 1)⁻¹ * ∑ y ∈ univ.erase x, f (p y) ≤ f (yagerNeg p x)`. -/
theorem concaveOn_le_map_yagerNeg {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
    {I : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ I f) {p : X → ℝ} {x : X}
    (hpI : ∀ y ≠ x, p y ∈ I) :
    ((Fintype.card X : ℝ) - 1)⁻¹ * ∑ y ∈ Finset.univ.erase x, f (p y) ≤ f (yagerNeg p x) := by
  have h := convexOn_map_yagerNeg_le hf.neg hpI
  simp only [Pi.neg_apply, Finset.sum_neg_distrib, mul_neg, neg_le_neg_iff] at h
  exact h

/-- Pointwise paired convex Jensen bound for `(p x, yagerNeg p x)` when `∑ y, p y = 1`. -/
theorem convexOn_map_inv_card_le_yagerNeg_of_sum_eq_one {X : Type*} [Fintype X] [Nontrivial X]
    {I : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ I f) {p : X → ℝ} (hp : ∑ y, p y = 1) {x : X}
    (hpx : p x ∈ I) (hnegx : yagerNeg p x ∈ I) :
    f ((Fintype.card X : ℝ)⁻¹) ≤
      (Fintype.card X : ℝ)⁻¹ * f (p x) +
        (((Fintype.card X : ℝ) - 1) / (Fintype.card X : ℝ)) * f (yagerNeg p x) := by
  have hn : 0 < (Fintype.card X : ℝ) := card_pos_real X
  have ha : 0 ≤ (Fintype.card X : ℝ)⁻¹ := inv_nonneg.mpr hn.le
  have hb : 0 ≤ ((Fintype.card X : ℝ) - 1) / (Fintype.card X : ℝ) :=
    div_nonneg (card_sub_one_pos X).le hn.le
  have hab : (Fintype.card X : ℝ)⁻¹ + ((Fintype.card X : ℝ) - 1) / (Fintype.card X : ℝ) = 1 := by
    field_simp [hn.ne']
    ring
  have hconv := hf.2 hpx hnegx ha hb hab
  simp only [smul_eq_mul] at hconv
  rwa [inv_card_mul_add_yagerNeg hp x] at hconv

/-- Pointwise paired concave Jensen bound for `(p x, yagerNeg p x)` when `∑ y, p y = 1`. -/
theorem concaveOn_yagerNeg_le_map_inv_card_of_sum_eq_one {X : Type*} [Fintype X] [Nontrivial X]
    {I : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ I f) {p : X → ℝ} (hp : ∑ y, p y = 1) {x : X}
    (hpx : p x ∈ I) (hnegx : yagerNeg p x ∈ I) :
    (Fintype.card X : ℝ)⁻¹ * f (p x) +
        (((Fintype.card X : ℝ) - 1) / (Fintype.card X : ℝ)) * f (yagerNeg p x) ≤
      f ((Fintype.card X : ℝ)⁻¹) := by
  have h := convexOn_map_inv_card_le_yagerNeg_of_sum_eq_one hf.neg hp hpx hnegx
  simp only [Pi.neg_apply, mul_neg] at h
  linarith

/-- Pointwise paired convex Jensen bound for a probability distribution `p` and `yagerNeg p`. -/
theorem IsProbDist.map_inv_card_le_yagerNeg {X : Type*} [Fintype X] [Nontrivial X] {I : Set ℝ}
    {f : ℝ → ℝ} (hf : ConvexOn ℝ I f) {p : X → ℝ} (hp : IsProbDist p)
    (hpI : ∀ x, p x ∈ I) (hnegI : ∀ x, PaperLib.ProbabilityTheory.yagerNeg p x ∈ I) (x : X) :
    f ((Fintype.card X : ℝ)⁻¹) ≤
      (Fintype.card X : ℝ)⁻¹ * f (p x) +
        (((Fintype.card X : ℝ) - 1) / (Fintype.card X : ℝ)) *
          f (PaperLib.ProbabilityTheory.yagerNeg p x) :=
  convexOn_map_inv_card_le_yagerNeg_of_sum_eq_one hf hp.sum_eq_one (hpI x) (hnegI x)

/-- Averaged paired convex Jensen bound summing over all `x : X` for a probability distribution `p`
and `yagerNeg p`. -/
theorem IsProbDist.map_inv_card_le_sum_yagerNeg {X : Type*} [Fintype X] [Nontrivial X] {I : Set ℝ}
    {f : ℝ → ℝ} (hf : ConvexOn ℝ I f) {p : X → ℝ} (hp : IsProbDist p)
    (hpI : ∀ x, p x ∈ I) (hnegI : ∀ x, PaperLib.ProbabilityTheory.yagerNeg p x ∈ I) :
    f ((Fintype.card X : ℝ)⁻¹) ≤
      ((Fintype.card X : ℝ) ^ 2)⁻¹ * ∑ x, f (p x) +
        (((Fintype.card X : ℝ) - 1) / (Fintype.card X : ℝ) ^ 2) *
          ∑ x, f (PaperLib.ProbabilityTheory.yagerNeg p x) := by
  have hn : 0 < (Fintype.card X : ℝ) := card_pos_real X
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦
    IsProbDist.map_inv_card_le_yagerNeg hf hp hpI hnegI x
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum] at hsum
  have hdiv := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn.le)
  have hlhs : (Fintype.card X : ℝ)⁻¹ * ((Fintype.card X : ℝ) * f ((Fintype.card X : ℝ)⁻¹)) =
      f ((Fintype.card X : ℝ)⁻¹) := inv_mul_cancel_left₀ hn.ne' _
  have hrhs : (Fintype.card X : ℝ)⁻¹ *
        ((Fintype.card X : ℝ)⁻¹ * ∑ x, f (p x) +
          ((Fintype.card X : ℝ) - 1) / (Fintype.card X : ℝ) *
            ∑ x, f (PaperLib.ProbabilityTheory.yagerNeg p x)) =
      ((Fintype.card X : ℝ) ^ 2)⁻¹ * ∑ x, f (p x) +
        (((Fintype.card X : ℝ) - 1) / (Fintype.card X : ℝ) ^ 2) *
          ∑ x, f (PaperLib.ProbabilityTheory.yagerNeg p x) := by
    field_simp [hn.ne']
  rwa [hlhs, hrhs] at hdiv

/-- Pointwise paired concave Jensen bound for a probability distribution `p` and `yagerNeg p`. -/
theorem IsProbDist.yagerNeg_le_map_inv_card {X : Type*} [Fintype X] [Nontrivial X] {I : Set ℝ}
    {f : ℝ → ℝ} (hf : ConcaveOn ℝ I f) {p : X → ℝ} (hp : IsProbDist p)
    (hpI : ∀ x, p x ∈ I) (hnegI : ∀ x, PaperLib.ProbabilityTheory.yagerNeg p x ∈ I) (x : X) :
    (Fintype.card X : ℝ)⁻¹ * f (p x) +
        (((Fintype.card X : ℝ) - 1) / (Fintype.card X : ℝ)) *
          f (PaperLib.ProbabilityTheory.yagerNeg p x) ≤
      f ((Fintype.card X : ℝ)⁻¹) :=
  concaveOn_yagerNeg_le_map_inv_card_of_sum_eq_one hf hp.sum_eq_one (hpI x) (hnegI x)

/-- Averaged paired concave Jensen bound summing over all `x : X` for a probability distribution
`p` and `yagerNeg p`. -/
theorem IsProbDist.sum_yagerNeg_le_map_inv_card {X : Type*} [Fintype X] [Nontrivial X] {I : Set ℝ}
    {f : ℝ → ℝ} (hf : ConcaveOn ℝ I f) {p : X → ℝ} (hp : IsProbDist p)
    (hpI : ∀ x, p x ∈ I) (hnegI : ∀ x, PaperLib.ProbabilityTheory.yagerNeg p x ∈ I) :
    ((Fintype.card X : ℝ) ^ 2)⁻¹ * ∑ x, f (p x) +
        (((Fintype.card X : ℝ) - 1) / (Fintype.card X : ℝ) ^ 2) *
          ∑ x, f (PaperLib.ProbabilityTheory.yagerNeg p x) ≤
      f ((Fintype.card X : ℝ)⁻¹) := by
  have h := IsProbDist.map_inv_card_le_sum_yagerNeg hf.neg hp hpI hnegI
  simp only [Pi.neg_apply, Finset.sum_neg_distrib, mul_neg] at h
  linarith

end JensenBridges

end PaperLib.ProbabilityTheory

/-! ### 7. Non-vacuity and sharpness witnesses -/

namespace PaperLib.InformationTheory

section Witnesses

open _root_.InformationTheory _root_.ProbabilityTheory PaperLib.ProbabilityTheory

/-- On `Fin 2`, every probability mass function `p` satisfies
`pmfShannonEntropyReal (PaperLib.PMF.yagerNeg p) = pmfShannonEntropyReal p`. -/
theorem pmfShannonEntropyReal_yagerNeg_fin_two (p : PMF (Fin 2)) :
    pmfShannonEntropyReal (PaperLib.PMF.yagerNeg p) = pmfShannonEntropyReal p := by
  simp only [pmfShannonEntropyReal_def, Fin.sum_univ_two, PaperLib.PMF.toReal_yagerNeg_apply,
    yagerNeg_fin_two_zero, yagerNeg_fin_two_one, PMF.toProbDist_apply]
  ring

/-- Concrete non-vacuity witness on `Fin 3`: the full-support non-uniform distribution
`(1/2, 1/4, 1/4)` satisfies
`pmfShannonEntropyReal p < pmfShannonEntropyReal (PaperLib.PMF.yagerNeg p)`. -/
theorem exists_fin_three_pmfShannonEntropyReal_lt_yagerNeg :
    ∃ p : PMF (Fin 3), (∀ i, p i ≠ 0) ∧ p ≠ PMF.uniformFintype (Fin 3) ∧
      pmfShannonEntropyReal p < pmfShannonEntropyReal (PaperLib.PMF.yagerNeg p) := by
  let w : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
  have hw : IsProbDist w := by
    rw [isProbDist_iff, Fin.sum_univ_three]
    refine ⟨fun i ↦ ?_, by norm_num [w]⟩
    fin_cases i <;> norm_num [w]
  refine ⟨hw.toPMF, fun i ↦ ?_, fun heq ↦ ?_, ?_⟩
  · rw [hw.toPMF_apply]
    fin_cases i <;> norm_num [w]
  · have h0 : (hw.toPMF 0).toReal = (PMF.uniformFintype (Fin 3) 0).toReal :=
      congr_arg ENNReal.toReal (congr_arg (fun q : PMF (Fin 3) ↦ q 0) heq)
    rw [hw.toReal_toPMF_apply, PMF.uniformFintype_apply, Fintype.card_fin] at h0
    norm_num [w] at h0
  · refine pmfShannonEntropyReal_lt_yagerNeg_of_ne (by decide) fun heq ↦ ?_
    have h0 : (hw.toPMF 0).toReal = (PMF.uniformFintype (Fin 3) 0).toReal :=
      congr_arg ENNReal.toReal (congr_arg (fun q : PMF (Fin 3) ↦ q 0) heq)
    rw [hw.toReal_toPMF_apply, PMF.uniformFintype_apply, Fintype.card_fin] at h0
    norm_num [w] at h0

/-- Sharpness of `3 ≤ Fintype.card X` on `Fin 2`: there exists a full-support non-uniform
distribution `p : PMF (Fin 2)` (`(3/4, 1/4)`) with `p ≠ PMF.uniformFintype (Fin 2)` and yet
`pmfShannonEntropyReal p = pmfShannonEntropyReal (PaperLib.PMF.yagerNeg p)`. -/
theorem exists_fin_two_ne_uniformFintype_pmfShannonEntropyReal_eq_yagerNeg :
    ∃ p : PMF (Fin 2), (∀ i, p i ≠ 0) ∧ p ≠ PMF.uniformFintype (Fin 2) ∧
      pmfShannonEntropyReal p = pmfShannonEntropyReal (PaperLib.PMF.yagerNeg p) := by
  have hb : IsProbDist (binaryPrior (3 / 4)) := isProbDist_binaryPrior (by norm_num) (by norm_num)
  refine ⟨hb.toPMF, fun i ↦ ?_, fun heq ↦ ?_, (pmfShannonEntropyReal_yagerNeg_fin_two _).symm⟩
  · rw [hb.toPMF_apply]
    fin_cases i <;> norm_num [binaryPrior_zero, binaryPrior_one]
  · have h0 : (hb.toPMF 0).toReal = (PMF.uniformFintype (Fin 2) 0).toReal :=
      congr_arg ENNReal.toReal (congr_arg (fun q : PMF (Fin 2) ↦ q 0) heq)
    rw [hb.toReal_toPMF_apply, binaryPrior_zero, PMF.uniformFintype_apply, Fintype.card_fin] at h0
    norm_num at h0

end Witnesses

end PaperLib.InformationTheory
