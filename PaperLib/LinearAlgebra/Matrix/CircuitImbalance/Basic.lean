module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Elementary Vectors, Circuit Imbalance Measures, and Conformal Decompositions

Foundational theory of elementary vectors (circuits), fractional and integral circuit imbalance
measures, conformal circuit decompositions, and rank-one row augmentation for linear subspaces of
`n → ℝ` and real matrices `A : Matrix m n ℝ`, proved entirely under standard Lean axioms.

## Main definitions

* `PaperLib.CircuitImbalance.ConformsTo`: sign-conformity relation `0 < x i * y i` whenever
  `y i ≠ 0`.
* `PaperLib.CircuitImbalance.IsElementaryVector`: support-minimal nonzero vectors (circuits) of a
  submodule `W ≤ (n → M)`.
* `PaperLib.CircuitImbalance.circuitImbalance`: fractional circuit imbalance measure `κ(W)` of a
  subspace `W ≤ (n → ℝ)`.
* `PaperLib.CircuitImbalance.IsPrimitiveIntElementary`: primitive integer elementary vectors of
  `W ≤ (n → ℝ)`.
* `PaperLib.CircuitImbalance.maxCircuitImbalance`: integral max circuit imbalance measure `κ̄(W)`
  of a subspace `W ≤ (n → ℝ)`.
* `PaperLib.CircuitImbalance.matrixCircuitImbalance`,
  `PaperLib.CircuitImbalance.matrixMaxCircuitImbalance`: kernel circuit imbalances `κ(ker A)` and
  `κ̄(ker A)` of a real matrix `A`.
* `PaperLib.CircuitImbalance.extendedSubspace`: the extended kernel subspace `ker (A | -Iₘ)`.

## Main results

* `PaperLib.CircuitImbalance.ConformsTo.trans`, `PaperLib.CircuitImbalance.ConformsTo.abs_eq`,
  `PaperLib.CircuitImbalance.ConformsTo.abs_sum_eq`: transitivity and coordinatewise
  absolute-value additivity of conformal sums.
* `PaperLib.CircuitImbalance.IsElementaryVector.exists_smul_eq_of_support_eq`,
  `PaperLib.CircuitImbalance.IsElementaryVector.linearIndepOn_col_sdiff`,
  `PaperLib.CircuitImbalance.IsElementaryVector.card_support_le_succ`: scalar uniqueness on equal
  supports, linear independence of columns indexed by `support g \ {i₀}`, and the support-size
  bound `(Function.support g).ncard ≤ Fintype.card m + 1`.
* `PaperLib.CircuitImbalance.circuitImbalance_bddAbove`,
  `PaperLib.CircuitImbalance.one_le_circuitImbalance`,
  `PaperLib.CircuitImbalance.circuitImbalance_bot`,
  `PaperLib.CircuitImbalance.circuitImbalance_top`,
  `PaperLib.CircuitImbalance.IsElementaryVector.abs_div_le_circuitImbalance`,
  `PaperLib.CircuitImbalance.circuitImbalance_le_maxCircuitImbalance`: finiteness, trivial-subspace
  values, entry-ratio bounds, and `κ(W) ≤ κ̄(W)` for rational subspaces.
* `PaperLib.CircuitImbalance.matrixCircuitImbalance_rowScale`,
  `PaperLib.CircuitImbalance.matrixCircuitImbalance_duplicateCol`,
  `PaperLib.CircuitImbalance.matrixCircuitImbalance_mul_diagonal_le`,
  `PaperLib.CircuitImbalance.matrixCircuitImbalance_scaleCol_le`: row-scaling and
  column-duplication invariances and diagonal column-scaling bounds.
* `PaperLib.CircuitImbalance.exists_conformal_elementaryVector_sum`: conformal circuit
  decomposition of length at most `Fintype.card n` with strictly decreasing trailing supports.
* `PaperLib.CircuitImbalance.exists_elementaryVector_eq_or_add_two_of_fromRows`,
  `PaperLib.CircuitImbalance.matrixCircuitImbalance_fromRows_le`: two-circuit structure under
  rank-one row augmentation and the bound `κ(fromRows A d) ≤ 2 (m + 1) ‖d‖_∞ κ̄(A)²`.

## References

* J. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011.
  doi:10.1093/acprof:oso/9780198566946.001.0001
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013.
  doi:10.1017/cbo9781139020411
* S. Müller and G. Regensburger, *Elementary vectors and conformal sums in polyhedral geometry and
  their relevance for metabolic pathway analysis*, Frontiers in Genetics 7 (2016), 90.
  doi:10.3389/fgene.2016.00090
* F. Ekbatani, B. Natura, and L. A. Végh, *Circuit imbalance measures and linear programming*, in
  *Surveys in Combinatorics 2022*, London Math. Soc. Lecture Note Ser. 481, Cambridge University
  Press, 2022, pp. 64–114. doi:10.1017/9781009093927.004
* A. J. Hoffman, *On approximate solutions of systems of linear inequalities*, J. Res. Nat. Bur.
  Standards 49 (1952), 263–265. doi:10.6028/jres.049.027
* Naghmeh Akhavan, James A. Yorke, *Extinction of multiple populations and a team of Die-out
  Lyapunov functions*, arXiv:2203.01432 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Matrix

namespace PaperLib.CircuitImbalance

/-! ### Conformal sign consistency -/

section ConformsTo

/-- A vector `y : n → R` *conforms to* `x : n → R` if `0 < x i * y i` whenever `y i ≠ 0`. -/
def ConformsTo {n R : Type*} [Zero R] [Mul R] [LT R] (y x : n → R) : Prop :=
  ∀ i, y i ≠ 0 → 0 < x i * y i

theorem conformsTo_def {n R : Type*} [Zero R] [Mul R] [LT R] (y x : n → R) :
    ConformsTo y x ↔ ∀ i, y i ≠ 0 → 0 < x i * y i := Iff.rfl

@[grind =]
theorem conformsTo_iff {n R : Type*} [Zero R] [Mul R] [LT R] {y x : n → R} :
    ConformsTo y x ↔ ∀ i, y i ≠ 0 → 0 < x i * y i := Iff.rfl

/-- If `y` conforms to `x` and `y i ≠ 0`, then `x i * y i` is strictly positive. -/
theorem ConformsTo.mul_pos {n R : Type*} [Zero R] [Mul R] [LT R] {y x : n → R}
    (h : ConformsTo y x) {i : n} (hy : y i ≠ 0) : 0 < x i * y i := h i hy

/-- If `y` conforms to `x`, then `x i * y i` is nonnegative at every coordinate `i`. -/
theorem ConformsTo.mul_nonneg {n R : Type*} [MulZeroClass R] [Preorder R] {y x : n → R}
    (h : ConformsTo y x) (i : n) : 0 ≤ x i * y i := by
  by_cases hy : y i = 0
  · simp [hy]
  · exact le_of_lt (h i hy)

/-- If `y` conforms to `x`, then the support of `y` is contained in the support of `x`. -/
theorem ConformsTo.support_subset {n R : Type*} [MulZeroClass R] [Preorder R] {y x : n → R}
    (h : ConformsTo y x) : Function.support y ⊆ Function.support x := fun i hi hx ↦
  lt_irrefl (0 : R) (by simpa [hx] using h i hi)

/-- If `y` conforms to `x` and `x i = 0`, then `y i = 0`. -/
theorem ConformsTo.eq_zero_of_eq_zero {n R : Type*} [MulZeroClass R] [Preorder R] {y x : n → R}
    (h : ConformsTo y x) {i : n} (hx : x i = 0) : y i = 0 :=
  by_contra fun hy ↦ h.support_subset hy hx

/-- Every vector conforms to itself over a strict ordered ring. -/
theorem ConformsTo.refl {n R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    (x : n → R) : ConformsTo x x := fun _ hi ↦ mul_self_pos.mpr hi

/-- The conformal relation is transitive over a strict ordered commutative ring. -/
theorem ConformsTo.trans {n R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {a b c : n → R} (hab : ConformsTo a b) (hbc : ConformsTo b c) : ConformsTo a c := fun i ha ↦
  pos_of_mul_pos_left
    (calc 0 < (c i * b i) * (b i * a i) := _root_.mul_pos (hbc i (hab.support_subset ha)) (hab i ha)
      _ = (c i * a i) * (b i * b i) := by ring)
    (mul_self_nonneg (b i))

/-- Scaling the left argument by a positive scalar preserves conformity. -/
theorem ConformsTo.smul_left {n R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {y x : n → R} (h : ConformsTo y x) {c : R} (hc : 0 < c) : ConformsTo (c • y) x := fun i hi ↦ by
  calc 0 < (x i * y i) * c := _root_.mul_pos (h i fun h0 ↦ hi (by simp [h0])) hc
    _ = x i * (c * y i) := by ring

/-- Scaling the right argument by a positive scalar preserves conformity. -/
theorem ConformsTo.smul_right {n R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {y x : n → R} (h : ConformsTo y x) {c : R} (hc : 0 < c) : ConformsTo y (c • x) := fun i hy ↦ by
  calc 0 < c * (x i * y i) := _root_.mul_pos hc (h i hy)
    _ = (c * x i) * y i := by ring

/-- If `y` conforms to `x`, then `|x i + y i| = |x i| + |y i|` at every coordinate `i`. -/
theorem ConformsTo.abs_eq {n R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    {y x : n → R} (h : ConformsTo y x) (i : n) : |x i + y i| = |x i| + |y i| := by
  by_cases hy : y i = 0
  · simp [hy]
  · have hpos := h i hy
    rcases lt_trichotomy (x i) 0 with hx | hx | hx
    · have hyneg := neg_of_mul_pos_right hpos hx.le
      rw [abs_of_neg (add_neg hx hyneg), abs_of_neg hx, abs_of_neg hyneg, neg_add]
    · simp [hx] at hpos
    · have hypos := pos_of_mul_pos_right hpos hx.le
      rw [abs_of_pos (add_pos hx hypos), abs_of_pos hx, abs_of_pos hypos]

/-- If `z = ∑ k ∈ s, g k` with each `g k` conforming to `z`, then `|z i| = ∑ k ∈ s, |g k i|`. -/
theorem ConformsTo.abs_sum_eq {ι n R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    {s : Finset ι} {g : ι → n → R} {z : n → R}
    (hz : z = ∑ k ∈ s, g k) (hc : ∀ k ∈ s, ConformsTo (g k) z) (i : n) :
    |z i| = ∑ k ∈ s, |g k i| := by
  have hz_eval : z i = ∑ k ∈ s, g k i := by simpa using congrFun hz i
  rcases lt_trichotomy (z i) 0 with hlt | heq | hgt
  · rw [abs_of_neg hlt, hz_eval, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ (abs_of_nonpos ?_).symm
    by_cases h0 : g k i = 0
    · simp [h0]
    · exact (neg_of_mul_pos_right ((hc k hk).mul_pos h0) hlt.le).le
  · rw [heq, abs_zero]
    exact (Finset.sum_eq_zero fun k hk ↦ by simp [(hc k hk).eq_zero_of_eq_zero heq]).symm
  · rw [abs_of_pos hgt, hz_eval]
    refine Finset.sum_congr rfl fun k hk ↦ (abs_of_nonneg ?_).symm
    by_cases h0 : g k i = 0
    · simp [h0]
    · exact (pos_of_mul_pos_right ((hc k hk).mul_pos h0) hgt.le).le

end ConformsTo

/-! ### Elementary vectors -/

section ElementaryVector

/-- An *elementary vector* (or *circuit vector*) of a submodule `W ≤ (n → M)` is a nonzero
support-minimal vector in `W`. -/
def IsElementaryVector {R M n : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (W : Submodule R (n → M)) (g : n → M) : Prop :=
  g ∈ W ∧ g ≠ 0 ∧ ∀ h ∈ W, h ≠ 0 → Function.support h ⊆ Function.support g →
    Function.support h = Function.support g

theorem isElementaryVector_def {R M n : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (W : Submodule R (n → M)) (g : n → M) :
    IsElementaryVector W g ↔
      g ∈ W ∧ g ≠ 0 ∧ ∀ h ∈ W, h ≠ 0 → Function.support h ⊆ Function.support g →
        Function.support h = Function.support g := Iff.rfl

@[grind =]
theorem isElementaryVector_iff {R M n : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {W : Submodule R (n → M)} {g : n → M} :
    IsElementaryVector W g ↔
      g ∈ W ∧ g ≠ 0 ∧ ∀ h ∈ W, h ≠ 0 → Function.support h ⊆ Function.support g →
        Function.support h = Function.support g := Iff.rfl

/-- An elementary vector of `W` belongs to `W`. -/
theorem IsElementaryVector.mem {R M n : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {W : Submodule R (n → M)} {g : n → M} (hg : IsElementaryVector W g) : g ∈ W := hg.1

/-- An elementary vector of `W` is nonzero. -/
theorem IsElementaryVector.ne_zero {R M n : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {W : Submodule R (n → M)} {g : n → M} (hg : IsElementaryVector W g) : g ≠ 0 := hg.2.1

/-- Support minimality of an elementary vector `g` of `W`. -/
theorem IsElementaryVector.support_minimal {R M n : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {W : Submodule R (n → M)} {g : n → M} (hg : IsElementaryVector W g)
    {h : n → M} (hhW : h ∈ W) (hh0 : h ≠ 0) (hsub : Function.support h ⊆ Function.support g) :
    Function.support h = Function.support g := hg.2.2 h hhW hh0 hsub

/-- Every elementary vector has nonempty support. -/
theorem IsElementaryVector.support_nonempty {R M n : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {W : Submodule R (n → M)} {g : n → M} (hg : IsElementaryVector W g) :
    (Function.support g).Nonempty := Function.support_nonempty_iff.mpr hg.ne_zero

/-- Negating an elementary vector of `W` yields an elementary vector of `W`. -/
theorem IsElementaryVector.neg {R M n : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {W : Submodule R (n → M)} {g : n → M} (hg : IsElementaryVector W g) :
    IsElementaryVector W (-g) := by
  refine ⟨W.neg_mem hg.mem, neg_ne_zero.mpr hg.ne_zero, fun h hhW hh0 hsub ↦ ?_⟩
  rw [Function.support_neg] at hsub ⊢
  exact hg.support_minimal hhW hh0 hsub

/-- Scaling an elementary vector by a nonzero scalar preserves elementarity over a torsion-free
module. -/
theorem IsElementaryVector.smul {R M n : Type*} [Semiring R] [IsDomain R] [AddCommMonoid M]
    [Module R M] [Module.IsTorsionFree R M] {W : Submodule R (n → M)} {g : n → M}
    (hg : IsElementaryVector W g) {c : R} (hc : c ≠ 0) : IsElementaryVector W (c • g) := by
  have hsupp : Function.support (c • g) = Function.support g := by
    ext i; simp [Function.mem_support, hc]
  have hne : c • g ≠ 0 := fun h0 ↦
    let ⟨i, hi⟩ := hg.support_nonempty
    hi ((smul_eq_zero.mp (congrFun h0 i)).resolve_left hc)
  refine ⟨W.smul_mem c hg.mem, hne, fun h hhW hh0 hsub ↦ ?_⟩
  rw [hsupp] at hsub ⊢
  exact hg.support_minimal hhW hh0 hsub

/-- Two elementary vectors of `W ≤ (n → R)` over a field with equal support are nonzero scalar
multiples of each other. -/
theorem IsElementaryVector.exists_smul_eq_of_support_eq {R n : Type*} [Field R]
    {W : Submodule R (n → R)} {g₁ g₂ : n → R}
    (hg₁ : IsElementaryVector W g₁) (hg₂ : IsElementaryVector W g₂)
    (hsupp : Function.support g₁ = Function.support g₂) :
    ∃ c : R, c ≠ 0 ∧ g₂ = c • g₁ := by
  obtain ⟨i₀, hi₀⟩ := hg₁.support_nonempty
  have hi₀₂ : g₂ i₀ ≠ 0 := by rwa [← Function.mem_support, ← hsupp]
  refine ⟨g₂ i₀ / g₁ i₀, div_ne_zero hi₀₂ hi₀, sub_eq_zero.mp ?_⟩
  set h : n → R := g₂ - (g₂ i₀ / g₁ i₀) • g₁
  have hhW : h ∈ W := W.sub_mem hg₂.mem (W.smul_mem _ hg₁.mem)
  have hsub : Function.support h ⊆ Function.support g₁ := fun j hj ↦
    by_contra fun hj₁ ↦ hj (by
      simp [h, Function.notMem_support.mp hj₁, Function.notMem_support.mp (hsupp ▸ hj₁)])
  by_contra hhne
  exact (hg₁.support_minimal hhW hhne hsub ▸ hi₀ : i₀ ∈ Function.support h)
    (by simp [h, div_mul_cancel₀ _ hi₀])

/-- Removing any element `i₀ ∈ Function.support g` of an elementary vector `g` of `ker A` yields
linearly independent columns of `A`. -/
theorem IsElementaryVector.linearIndepOn_col_sdiff {R m n : Type*} [Field R] [Fintype n]
    {A : Matrix m n R} {g : n → R}
    (hg : IsElementaryVector (LinearMap.ker A.mulVecLin) g) {i₀ : n}
    (hi₀ : i₀ ∈ Function.support g) :
    LinearIndepOn R A.col (Function.support g \ {i₀}) := by
  classical
  rw [linearIndepOn_iff]
  intro c hc hsum
  let h : n → R := fun j ↦ if j ∈ Function.support g \ {i₀} then c j else 0
  have hh_pos : ∀ {j}, j ∈ Function.support g \ {i₀} → h j = c j := fun hj ↦ ite_eq_left hj
  have hh_neg : ∀ {j}, j ∉ Function.support g \ {i₀} → h j = 0 := fun hj ↦ ite_eq_right hj
  have hsub : Function.support h ⊆ Function.support g := fun j hj ↦
    by_contra fun hjg ↦ hj (hh_neg fun hm ↦ hjg hm.1)
  have hhker : h ∈ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have hmul : Matrix.mulVec A h = ∑ j ∈ Finset.univ, h j • A.col j := by
      ext r; simp [Matrix.mulVec, dotProduct, mul_comm]
    have hfin : (∑ j ∈ Finset.univ, h j • A.col j) = ∑ j ∈ c.support, c j • A.col j := by
      rw [← Finset.sum_subset (Finset.subset_univ c.support)]
      · exact Finset.sum_congr rfl fun j hj ↦ by rw [hh_pos (hc (Finset.mem_coe.mp hj))]
      · intro j _ hjc
        by_cases hj' : j ∈ Function.support g \ {i₀}
        · simp [hh_pos hj', Finsupp.notMem_support_iff.mp hjc]
        · simp [hh_neg hj']
    rw [hmul, hfin]
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hsum
  have hh0 : h = 0 := by_contra fun hhne ↦
    (hg.support_minimal hhker hhne hsub ▸ hi₀ : i₀ ∈ Function.support h) (hh_neg fun hm ↦ hm.2 rfl)
  ext j
  by_cases hj : j ∈ (c.support : Set n)
  · exact (hh_pos (hc hj)).symm.trans (congrFun hh0 j)
  · exact Finsupp.notMem_support_iff.mp hj

/-- Every elementary vector `g` of `ker A` for `A : Matrix m n R` has support cardinality at most
`Fintype.card m + 1`. -/
theorem IsElementaryVector.card_support_le_succ {R m n : Type*} [Field R] [Fintype m] [Fintype n]
    {A : Matrix m n R} {g : n → R}
    (hg : IsElementaryVector (LinearMap.ker A.mulVecLin) g) :
    (Function.support g).ncard ≤ Fintype.card m + 1 := by
  classical
  obtain ⟨i₀, hi₀⟩ := hg.support_nonempty
  have hcard : Fintype.card (↥(Function.support g \ {i₀})) ≤ Module.finrank R (m → R) :=
    (hg.linearIndepOn_col_sdiff hi₀).linearIndependent.fintype_card_le_finrank
  rw [Module.finrank_pi] at hcard
  have hncard : (Function.support g \ {i₀}).ncard ≤ Fintype.card m := by
    simpa [Set.ncard_eq_toFinset_card'] using hcard
  have hadd := Set.ncard_sdiff_singleton_add_one hi₀ (Set.toFinite _)
  omega

end ElementaryVector

/-! ### Fractional and integral circuit imbalance measures -/

section CircuitImbalance

/-- The *fractional circuit imbalance measure* `κ(W)` of a subspace `W ≤ (n → ℝ)`. -/
noncomputable def circuitImbalance {n : Type*} (W : Submodule ℝ (n → ℝ)) : ℝ :=
  sSup ({(1 : ℝ)} ∪ {r : ℝ | ∃ g, IsElementaryVector W g ∧
    ∃ i ∈ Function.support g, ∃ j ∈ Function.support g, r = |g j / g i|})

theorem circuitImbalance_def {n : Type*} (W : Submodule ℝ (n → ℝ)) :
    circuitImbalance W =
      sSup ({(1 : ℝ)} ∪ {r : ℝ | ∃ g, IsElementaryVector W g ∧
        ∃ i ∈ Function.support g, ∃ j ∈ Function.support g, r = |g j / g i|}) := by
  rw [circuitImbalance]

private def circuitImbalanceSet {n : Type*} (W : Submodule ℝ (n → ℝ)) : Set ℝ :=
  {(1 : ℝ)} ∪ {r : ℝ | ∃ g, IsElementaryVector W g ∧
    ∃ i ∈ Function.support g, ∃ j ∈ Function.support g, r = |g j / g i|}

private lemma circuitImbalanceSet_finite {n : Type*} [Finite n]
    (W : Submodule ℝ (n → ℝ)) : (circuitImbalanceSet W).Finite := by
  classical
  let f : Set n × n × n → ℝ := fun ⟨S, i, j⟩ ↦
    if h : ∃ g, IsElementaryVector W g ∧ Function.support g = S then
      |h.choose j / h.choose i|
    else 1
  refine ((Set.finite_singleton 1).union (Set.finite_range f)).subset ?_
  rintro r (rfl | ⟨g, hg, i, -, j, -, rfl⟩)
  · exact Or.inl rfl
  · refine Or.inr ⟨(Function.support g, i, j), ?_⟩
    have hex : ∃ g', IsElementaryVector W g' ∧ Function.support g' = Function.support g :=
      ⟨g, hg, rfl⟩
    obtain ⟨c, hc, hcg⟩ := hex.choose_spec.1.exists_smul_eq_of_support_eq hg hex.choose_spec.2
    rw [show f (Function.support g, i, j) = |hex.choose j / hex.choose i| from dite_eq_left hex,
      show g j = c * hex.choose j from congrFun hcg j,
      show g i = c * hex.choose i from congrFun hcg i, mul_div_mul_left _ _ hc]

/-- For finite `n`, the set of elementary-vector entry ratios defining `circuitImbalance W` is
bounded above. -/
theorem circuitImbalance_bddAbove {n : Type*} [Finite n] (W : Submodule ℝ (n → ℝ)) :
    BddAbove ({(1 : ℝ)} ∪ {r : ℝ | ∃ g, IsElementaryVector W g ∧
      ∃ i ∈ Function.support g, ∃ j ∈ Function.support g, r = |g j / g i|}) :=
  (circuitImbalanceSet_finite W).bddAbove

/-- For finite `n`, the fractional circuit imbalance of any subspace `W ≤ (n → ℝ)` is at least `1`.
-/
theorem one_le_circuitImbalance {n : Type*} [Finite n] (W : Submodule ℝ (n → ℝ)) :
    1 ≤ circuitImbalance W :=
  le_csSup (circuitImbalance_bddAbove W) (Set.mem_union_left _ (Set.mem_singleton 1))

/-- For finite `n`, the fractional circuit imbalance of any subspace `W ≤ (n → ℝ)` is strictly
positive. -/
theorem circuitImbalance_pos {n : Type*} [Finite n] (W : Submodule ℝ (n → ℝ)) :
    0 < circuitImbalance W := zero_lt_one.trans_le (one_le_circuitImbalance W)

/-- The fractional circuit imbalance of the zero subspace `⊥` is `1`. -/
@[simp]
theorem circuitImbalance_bot {n : Type*} :
    circuitImbalance (⊥ : Submodule ℝ (n → ℝ)) = 1 := by
  have hset : circuitImbalanceSet (⊥ : Submodule ℝ (n → ℝ)) = {(1 : ℝ)} := by
    ext r
    simp only [circuitImbalanceSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      or_iff_left_iff_imp]
    rintro ⟨g, hg, -⟩
    exact False.elim (hg.ne_zero ((Submodule.mem_bot ℝ).mp hg.mem))
  change sSup (circuitImbalanceSet (⊥ : Submodule ℝ (n → ℝ))) = 1
  rw [hset, csSup_singleton]

/-- The fractional circuit imbalance of the full ambient space `⊤` is `1`. -/
@[simp]
theorem circuitImbalance_top {n : Type*} :
    circuitImbalance (⊤ : Submodule ℝ (n → ℝ)) = 1 := by
  classical
  have hset : circuitImbalanceSet (⊤ : Submodule ℝ (n → ℝ)) = {(1 : ℝ)} := by
    ext r
    simp only [circuitImbalanceSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    refine ⟨?_, Or.inl⟩
    rintro (rfl | ⟨g, hg, i, hi, j, hj, rfl⟩)
    · rfl
    · let e : n → ℝ := Pi.single i (1 : ℝ)
      have hpne : e ≠ 0 := fun h0 ↦
        one_ne_zero (by simpa [e] using congrFun h0 i : (1 : ℝ) = 0)
      have hpsub : Function.support e ⊆ Function.support g := fun k hk ↦
        (by_contra fun hne ↦ hk (by simp [e, hne]) : k = i) ▸ hi
      have hpeq := hg.support_minimal trivial hpne hpsub
      have hji : j = i := by_contra fun hne ↦ (hpeq.symm ▸ hj : j ∈ Function.support e)
        (by simp [e, hne])
      subst hji
      rw [div_self hi, abs_one]
  change sSup (circuitImbalanceSet (⊤ : Submodule ℝ (n → ℝ))) = 1
  rw [hset, csSup_singleton]

/-- Any ratio `|g j / g i|` of nonzero entries of an elementary vector `g` of `W` is at most
`circuitImbalance W`. -/
theorem IsElementaryVector.abs_div_le_circuitImbalance {n : Type*} [Finite n]
    {W : Submodule ℝ (n → ℝ)} {g : n → ℝ} (hg : IsElementaryVector W g)
    {i j : n} (hi : i ∈ Function.support g) (hj : j ∈ Function.support g) :
    |g j / g i| ≤ circuitImbalance W :=
  le_csSup (circuitImbalance_bddAbove W) (Set.mem_union_right _ ⟨g, hg, i, hi, j, hj, rfl⟩)

/-- For any elementary vector `g` of `W` and `i ∈ Function.support g`, every coordinate satisfies
`|g j| ≤ circuitImbalance W * |g i|`. -/
theorem IsElementaryVector.abs_le_circuitImbalance_mul {n : Type*} [Finite n]
    {W : Submodule ℝ (n → ℝ)} {g : n → ℝ} (hg : IsElementaryVector W g)
    {i : n} (hi : i ∈ Function.support g) (j : n) :
    |g j| ≤ circuitImbalance W * |g i| := by
  by_cases hj : j ∈ Function.support g
  · exact (div_le_iff₀ (abs_pos.mpr hi)).mp
      (by simpa [abs_div] using hg.abs_div_le_circuitImbalance hi hj)
  · rw [Function.notMem_support.mp hj, abs_zero]
    exact mul_nonneg (zero_le_one.trans (one_le_circuitImbalance W)) (abs_nonneg _)

/-- Upper-bound criterion for `circuitImbalance W`: if `1 ≤ c` and every ratio of nonzero entries
of every elementary vector of `W` is at most `c`, then `circuitImbalance W ≤ c`. -/
theorem circuitImbalance_le_of_forall {n : Type*} {W : Submodule ℝ (n → ℝ)} {c : ℝ}
    (hc : 1 ≤ c)
    (h : ∀ g, IsElementaryVector W g → ∀ i ∈ Function.support g, ∀ j ∈ Function.support g,
      |g j / g i| ≤ c) :
    circuitImbalance W ≤ c := by
  refine csSup_le ⟨1, Set.mem_union_left _ (Set.mem_singleton 1)⟩ ?_
  rintro r (rfl | ⟨g, hg, i, hi, j, hj, rfl⟩)
  · exact hc
  · exact h g hg i hi j hj

/-- An integer vector `g : n → ℤ` is a *primitive integer elementary vector* of `W ≤ (n → ℝ)` if
its real cast is an elementary vector of `W` and the gcd of its entry magnitudes is `1`. -/
def IsPrimitiveIntElementary {n : Type*} [Fintype n]
    (W : Submodule ℝ (n → ℝ)) (g : n → ℤ) : Prop :=
  IsElementaryVector W (fun i ↦ (g i : ℝ)) ∧ Finset.univ.gcd (fun i ↦ (g i).natAbs) = 1

theorem isPrimitiveIntElementary_def {n : Type*} [Fintype n]
    (W : Submodule ℝ (n → ℝ)) (g : n → ℤ) :
    IsPrimitiveIntElementary W g ↔
      IsElementaryVector W (fun i ↦ (g i : ℝ)) ∧
        Finset.univ.gcd (fun i ↦ (g i).natAbs) = 1 := Iff.rfl

@[grind =]
theorem isPrimitiveIntElementary_iff {n : Type*} [Fintype n]
    {W : Submodule ℝ (n → ℝ)} {g : n → ℤ} :
    IsPrimitiveIntElementary W g ↔
      IsElementaryVector W (fun i ↦ (g i : ℝ)) ∧
        Finset.univ.gcd (fun i ↦ (g i).natAbs) = 1 := Iff.rfl

/-- The real cast of a primitive integer elementary vector of `W` is an elementary vector of `W`. -/
theorem IsPrimitiveIntElementary.isElementaryVector {n : Type*} [Fintype n]
    {W : Submodule ℝ (n → ℝ)} {g : n → ℤ} (hg : IsPrimitiveIntElementary W g) :
    IsElementaryVector W (fun i ↦ (g i : ℝ)) := hg.1

/-- The greatest common divisor of the absolute coordinates of a primitive integer elementary
vector is `1`. -/
theorem IsPrimitiveIntElementary.gcd_eq_one {n : Type*} [Fintype n]
    {W : Submodule ℝ (n → ℝ)} {g : n → ℤ} (hg : IsPrimitiveIntElementary W g) :
    Finset.univ.gcd (fun i ↦ (g i).natAbs) = 1 := hg.2

/-- Negating a primitive integer elementary vector preserves primitivity and elementarity. -/
theorem IsPrimitiveIntElementary.neg {n : Type*} [Fintype n]
    {W : Submodule ℝ (n → ℝ)} {g : n → ℤ} (hg : IsPrimitiveIntElementary W g) :
    IsPrimitiveIntElementary W (-g) := by
  refine ⟨?_, by simpa [Int.natAbs_neg] using hg.2⟩
  have hcast : (fun i ↦ ((-g) i : ℝ)) = -(fun i ↦ (g i : ℝ)) := by ext i; simp
  rw [hcast]
  exact hg.1.neg

/-- Two primitive integer elementary vectors of `W` with the same real support have identical
coordinate magnitudes. -/
theorem IsPrimitiveIntElementary.natAbs_eq_of_support_eq {n : Type*} [Fintype n]
    {W : Submodule ℝ (n → ℝ)} {g₁ g₂ : n → ℤ}
    (hg₁ : IsPrimitiveIntElementary W g₁) (hg₂ : IsPrimitiveIntElementary W g₂)
    (hsupp : Function.support (fun i ↦ (g₁ i : ℝ)) = Function.support (fun i ↦ (g₂ i : ℝ)))
    (i : n) :
    (g₂ i).natAbs = (g₁ i).natAbs := by
  obtain ⟨i₀, hi₀⟩ := hg₁.1.support_nonempty
  have hi₀₁ : g₁ i₀ ≠ 0 := by simpa [Function.mem_support] using hi₀
  obtain ⟨c, -, hcg⟩ := hg₁.1.exists_smul_eq_of_support_eq hg₂.1 hsupp
  have hmulN : ∀ k, (g₁ i₀).natAbs * (g₂ k).natAbs = (g₂ i₀).natAbs * (g₁ k).natAbs := fun k ↦ by
    have hmulR : (g₁ i₀ : ℝ) * (g₂ k : ℝ) = (g₂ i₀ : ℝ) * (g₁ k : ℝ) := by
      rw [show (g₂ k : ℝ) = c * (g₁ k : ℝ) from congrFun hcg k,
        show (g₂ i₀ : ℝ) = c * (g₁ i₀ : ℝ) from congrFun hcg i₀]; ring
    have hmulZ : g₁ i₀ * g₂ k = g₂ i₀ * g₁ k := Int.cast_injective (α := ℝ) (by simpa using hmulR)
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hmulZ
  set d := Nat.gcd (g₁ i₀).natAbs (g₂ i₀).natAbs
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hi₀₁)
  set u := (g₁ i₀).natAbs / d
  set v := (g₂ i₀).natAbs / d
  have hcop : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hd
  have hred : ∀ k, u * (g₂ k).natAbs = v * (g₁ k).natAbs := fun k ↦ by
    have hu : u * d = (g₁ i₀).natAbs := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have hv : v * d = (g₂ i₀).natAbs := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    have hmul' := hmulN k; rw [← hu, ← hv] at hmul'
    exact Nat.eq_of_mul_eq_mul_right hd (by linarith)
  have hu1 : u = 1 := Nat.dvd_one.mp <| hg₁.2 ▸ Finset.dvd_gcd fun k _ ↦
    hcop.dvd_of_dvd_mul_left ⟨(g₂ k).natAbs, (hred k).symm⟩
  have hv1 : v = 1 := Nat.dvd_one.mp <| hg₂.2 ▸ Finset.dvd_gcd fun k _ ↦
    hcop.symm.dvd_of_dvd_mul_left ⟨(g₁ k).natAbs, hred k⟩
  simpa [hu1, hv1] using hred i

/-- Every elementary vector of `W` that is a real scalar multiple of an integer vector is a nonzero
real scalar multiple of a primitive integer elementary vector of `W`. -/
theorem IsElementaryVector.exists_isPrimitiveIntElementary {n : Type*} [Fintype n]
    {W : Submodule ℝ (n → ℝ)} {g : n → ℝ} (hg : IsElementaryVector W g)
    (hint : ∃ (c : ℝ) (g₀ : n → ℤ), g = c • fun i ↦ (g₀ i : ℝ)) :
    ∃ (c : ℝ) (g₁ : n → ℤ), c ≠ 0 ∧ IsPrimitiveIntElementary W g₁ ∧
      g = c • fun i ↦ (g₁ i : ℝ) := by
  obtain ⟨c, g₀, rfl⟩ := hint
  have hc0 : c ≠ 0 := fun h0 ↦ hg.ne_zero (by simp [h0])
  have hg₀0 : ∃ i, g₀ i ≠ 0 := by
    by_contra h; push Not at h; exact hg.ne_zero (by ext i; simp [h i])
  set d : ℕ := Finset.univ.gcd (fun i ↦ (g₀ i).natAbs)
  have hd0 : d ≠ 0 := Finset.gcd_ne_zero_iff.mpr <|
    let ⟨i, hi⟩ := hg₀0; ⟨i, Finset.mem_univ i, Int.natAbs_ne_zero.mpr hi⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
  let g₁ : n → ℤ := fun i ↦ g₀ i / (d : ℤ)
  have hdvd : ∀ i, (d : ℤ) ∣ g₀ i := fun i ↦
    Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i))
  have hg₀_eq : ∀ i, (g₀ i : ℝ) = (d : ℝ) * (g₁ i : ℝ) := fun i ↦ by
    exact_mod_cast (Int.mul_ediv_cancel' (hdvd i)).symm
  have hg_eq : (c • fun i ↦ (g₀ i : ℝ)) = (c * (d : ℝ)) • fun i ↦ (g₁ i : ℝ) := by
    ext i; simp [hg₀_eq i, mul_assoc]
  have hgcd1 : Finset.univ.gcd (fun i ↦ (g₁ i).natAbs) = 1 := by
    set e := Finset.univ.gcd (fun i ↦ (g₁ i).natAbs)
    have hde : d * e ∣ d := Finset.dvd_gcd fun i _ ↦ by
      have hdiv : (g₀ i).natAbs = d * (g₁ i).natAbs := by
        simpa [Int.natAbs_mul] using congrArg Int.natAbs (Int.mul_ediv_cancel' (hdvd i)).symm
      rw [hdiv]; exact Nat.mul_dvd_mul_left d (Finset.gcd_dvd (Finset.mem_univ i))
    exact Nat.dvd_one.mp ((Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hd0)).mp (by simpa))
  have hg₁_elem : IsElementaryVector W (fun i ↦ (g₁ i : ℝ)) := by
    rw [show (fun i ↦ (g₁ i : ℝ)) = (c * (d : ℝ))⁻¹ • (c • fun i ↦ (g₀ i : ℝ)) by
      rw [hg_eq, smul_smul, inv_mul_cancel₀ (mul_ne_zero hc0 hd_pos.ne'), one_smul]]
    exact hg.smul (inv_ne_zero (mul_ne_zero hc0 hd_pos.ne'))
  exact ⟨c * (d : ℝ), g₁, mul_ne_zero hc0 hd_pos.ne', ⟨hg₁_elem, hgcd1⟩, hg_eq⟩

/-- The *max circuit imbalance measure* `κ̄(W)` of a subspace `W ≤ (n → ℝ)`. -/
noncomputable def maxCircuitImbalance {n : Type*} [Fintype n]
    (W : Submodule ℝ (n → ℝ)) : ℕ :=
  sSup ({1} ∪ {k : ℕ | ∃ g : n → ℤ, IsPrimitiveIntElementary W g ∧ ∃ i, k = (g i).natAbs})

theorem maxCircuitImbalance_def {n : Type*} [Fintype n] (W : Submodule ℝ (n → ℝ)) :
    maxCircuitImbalance W =
      sSup ({1} ∪ {k : ℕ | ∃ g : n → ℤ, IsPrimitiveIntElementary W g ∧ ∃ i, k = (g i).natAbs}) := by
  rw [maxCircuitImbalance]

private def maxCircuitImbalanceSet {n : Type*} [Fintype n] (W : Submodule ℝ (n → ℝ)) : Set ℕ :=
  {1} ∪ {k : ℕ | ∃ g : n → ℤ, IsPrimitiveIntElementary W g ∧ ∃ i, k = (g i).natAbs}

private lemma maxCircuitImbalanceSet_finite {n : Type*} [Fintype n]
    (W : Submodule ℝ (n → ℝ)) : (maxCircuitImbalanceSet W).Finite := by
  classical
  let f : Set n × n → ℕ := fun ⟨S, i⟩ ↦
    if h : ∃ g : n → ℤ, IsPrimitiveIntElementary W g ∧
        Function.support (fun j ↦ (g j : ℝ)) = S then
      (h.choose i).natAbs
    else 1
  refine ((Set.finite_singleton 1).union (Set.finite_range f)).subset ?_
  rintro k (rfl | ⟨g, hg, i, rfl⟩)
  · exact Or.inl rfl
  · refine Or.inr ⟨(Function.support (fun j ↦ (g j : ℝ)), i), ?_⟩
    have hex : ∃ g' : n → ℤ, IsPrimitiveIntElementary W g' ∧
        Function.support (fun j ↦ (g' j : ℝ)) = Function.support (fun j ↦ (g j : ℝ)) :=
      ⟨g, hg, rfl⟩
    rw [show f (Function.support (fun j ↦ (g j : ℝ)), i) = (hex.choose i).natAbs from
      dite_eq_left hex]
    exact hg.natAbs_eq_of_support_eq hex.choose_spec.1 hex.choose_spec.2.symm i

/-- The set of primitive integer elementary-vector coordinate magnitudes defining
`maxCircuitImbalance W` is bounded above. -/
theorem maxCircuitImbalance_bddAbove {n : Type*} [Fintype n] (W : Submodule ℝ (n → ℝ)) :
    BddAbove ({1} ∪ {k : ℕ | ∃ g : n → ℤ, IsPrimitiveIntElementary W g ∧ ∃ i, k = (g i).natAbs}) :=
  (maxCircuitImbalanceSet_finite W).bddAbove

/-- The max circuit imbalance `maxCircuitImbalance W` is at least `1`. -/
theorem one_le_maxCircuitImbalance {n : Type*} [Fintype n] (W : Submodule ℝ (n → ℝ)) :
    1 ≤ maxCircuitImbalance W :=
  le_csSup (maxCircuitImbalance_bddAbove W) (Set.mem_union_left _ (Set.mem_singleton 1))

/-- Every coordinate magnitude `(g i).natAbs` of a primitive integer elementary vector `g` of `W`
is at most `maxCircuitImbalance W`. -/
theorem IsPrimitiveIntElementary.natAbs_le_maxCircuitImbalance {n : Type*} [Fintype n]
    {W : Submodule ℝ (n → ℝ)} {g : n → ℤ} (hg : IsPrimitiveIntElementary W g) (i : n) :
    (g i).natAbs ≤ maxCircuitImbalance W :=
  le_csSup (maxCircuitImbalance_bddAbove W) (Set.mem_union_right _ ⟨g, hg, i, rfl⟩)

private lemma abs_intCast_eq_natAbs (z : ℤ) : |(z : ℝ)| = ((z.natAbs : ℕ) : ℝ) := by
  rw [← Int.cast_abs, ← Int.cast_natCast, Int.abs_eq_natAbs]

/-- If every elementary vector of `W` is a real scalar multiple of an integer vector, then
`circuitImbalance W ≤ maxCircuitImbalance W`. -/
theorem circuitImbalance_le_maxCircuitImbalance {n : Type*} [Fintype n]
    (W : Submodule ℝ (n → ℝ))
    (hW : ∀ g, IsElementaryVector W g → ∃ (c : ℝ) (g₀ : n → ℤ), g = c • fun i ↦ (g₀ i : ℝ)) :
    circuitImbalance W ≤ (maxCircuitImbalance W : ℝ) := by
  refine circuitImbalance_le_of_forall (by exact_mod_cast one_le_maxCircuitImbalance W) ?_
  intro g hg i hi j _
  obtain ⟨c, g₁, hc, hg₁, hgeq⟩ := hg.exists_isPrimitiveIntElementary (hW g hg)
  have hi' : g₁ i ≠ 0 := fun h0 ↦ hi (by simp [hgeq, h0])
  have hi1 : (1 : ℝ) ≤ |(g₁ i : ℝ)| := by
    rw [abs_intCast_eq_natAbs]; exact_mod_cast Nat.succ_le_of_lt (Int.natAbs_pos.mpr hi')
  have hj_le : |(g₁ j : ℝ)| ≤ (maxCircuitImbalance W : ℝ) := by
    rw [abs_intCast_eq_natAbs]; exact_mod_cast hg₁.natAbs_le_maxCircuitImbalance j
  rw [show |g j / g i| = |(g₁ j : ℝ) / (g₁ i : ℝ)| by
    rw [hgeq]; simp [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc], abs_div]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hi1).trans
    ((div_one _).trans_le hj_le)

end CircuitImbalance

/-! ### Matrix circuit imbalances and invariances -/

section MatrixBasics

/-- The fractional circuit imbalance `κ(A) := κ(ker A)` of a matrix `A : Matrix m n ℝ`. -/
noncomputable abbrev matrixCircuitImbalance {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) : ℝ :=
  circuitImbalance (LinearMap.ker A.mulVecLin)

/-- The max circuit imbalance `κ̄(A) := κ̄(ker A)` of a matrix `A : Matrix m n ℝ`. -/
noncomputable abbrev matrixMaxCircuitImbalance {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) : ℕ :=
  maxCircuitImbalance (LinearMap.ker A.mulVecLin)

/-- The extended subspace `ker (A | -Iₘ) ≤ (n ⊕ m → ℝ)` associated with `A : Matrix m n ℝ`. -/
noncomputable def extendedSubspace {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n ℝ) : Submodule ℝ (n ⊕ m → ℝ) :=
  LinearMap.ker (Matrix.fromCols A (-1 : Matrix m m ℝ)).mulVecLin

theorem extendedSubspace_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n ℝ) :
    extendedSubspace A = LinearMap.ker (Matrix.fromCols A (-1 : Matrix m m ℝ)).mulVecLin := by
  rw [extendedSubspace]

@[simp, grind =]
theorem mem_extendedSubspace_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {A : Matrix m n ℝ} {x : n ⊕ m → ℝ} :
    x ∈ extendedSubspace A ↔ A *ᵥ (x ∘ Sum.inl) = x ∘ Sum.inr := by
  rw [extendedSubspace_def, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  have heval : ∀ i, ((Matrix.fromCols A (-1 : Matrix m m ℝ)) *ᵥ x) i =
      (A *ᵥ (x ∘ Sum.inl)) i - x (Sum.inr i) := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr, Matrix.neg_apply, Matrix.one_apply, neg_mul, one_mul, ite_mul,
      zero_mul, Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Function.comp_apply]
    ring
  exact ⟨fun hx ↦ funext fun i ↦ sub_eq_zero.mp (heval i ▸ congrFun hx i),
    fun hx ↦ funext fun i ↦ (heval i).trans (sub_eq_zero.mpr (congrFun hx i))⟩

/-- Scaling the rows of `A` by nonzero scalars `r : m → ℝ` preserves `matrixCircuitImbalance`. -/
theorem matrixCircuitImbalance_rowScale {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n ℝ) {r : m → ℝ} (hr : ∀ i, r i ≠ 0) :
    matrixCircuitImbalance (Matrix.diagonal r * A) = matrixCircuitImbalance A := by
  have hker : LinearMap.ker (Matrix.diagonal r * A).mulVecLin = LinearMap.ker A.mulVecLin := by
    ext x
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
    refine ⟨fun hx ↦ funext fun i ↦ (mul_eq_zero.mp ?_).resolve_left (hr i),
      fun hx ↦ by rw [hx, Matrix.mulVec_zero]⟩
    simpa [Matrix.mulVec_diagonal] using congrFun hx i
  rw [matrixCircuitImbalance, matrixCircuitImbalance, hker]

private lemma mulVec_submatrix_id {m n n' : Type*} [Fintype n] [Fintype n'] [DecidableEq n]
    (A : Matrix m n ℝ) (f : n' → n) (h' : n' → ℝ) :
    (A.submatrix id f) *ᵥ h' =
      A *ᵥ (fun j ↦ ∑ k ∈ Finset.univ.filter (fun k ↦ f k = j), h' k) := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset n'))
    (t := (Finset.univ : Finset n)) (g := f) (fun _ _ ↦ Finset.mem_univ _)
    (fun k ↦ A r (f k) * h' k)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]

private lemma matrixCircuitImbalance_submatrix_le {m n n' : Type*} [Fintype n] [Fintype n']
    (A : Matrix m n ℝ) {f : n' → n} :
    matrixCircuitImbalance (A.submatrix id f) ≤ matrixCircuitImbalance A := by
  classical
  refine circuitImbalance_le_of_forall (one_le_circuitImbalance _) ?_
  intro g' hg' i' hi' j' hj'
  by_cases hinj : Set.InjOn f (Function.support g')
  · let g : n → ℝ := fun j ↦ ∑ k ∈ Finset.univ.filter (fun k ↦ f k = j), g' k
    have hg_eq : ∀ k ∈ Function.support g', g (f k) = g' k := fun k₀ hk₀ ↦
      Finset.sum_eq_single k₀ (fun k hk hne ↦ by_contra fun hk0 ↦
        hne (hinj hk0 hk₀ (Finset.mem_filter.mp hk).2)) (by simp)
    have hg_supp : Function.support g = f '' Function.support g' := by
      ext j; simp only [Function.mem_support, Set.mem_image]
      refine ⟨fun hj ↦ ?_, fun ⟨k, hk, hfk⟩ ↦ hfk ▸ (hg_eq k hk).symm ▸ hk⟩
      obtain ⟨k, hk, hgk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
      exact ⟨k, hgk, (Finset.mem_filter.mp hk).2⟩
    have hgker : g ∈ LinearMap.ker A.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← mulVec_submatrix_id A f g']
      simpa [LinearMap.mem_ker] using hg'.mem
    have hg_elem : IsElementaryVector (LinearMap.ker A.mulVecLin) g := by
      refine ⟨hgker, fun h0 ↦ hi' (hg_eq i' hi' ▸ congrFun h0 (f i')), fun h hhW hh0 hsub ↦ ?_⟩
      let h' : n' → ℝ := fun k ↦ if k ∈ Function.support g' then h (f k) else 0
      have hh'_pos : ∀ {k}, k ∈ Function.support g' → h' k = h (f k) := fun hk ↦ ite_eq_left hk
      have hh'_neg : ∀ {k}, k ∉ Function.support g' → h' k = 0 := fun hk ↦ ite_eq_right hk
      have hh'sub : Function.support h' ⊆ Function.support g' := fun k hk ↦
        by_contra fun hkg ↦ hk (hh'_neg hkg)
      have hh'sum : (fun j ↦ ∑ k ∈ Finset.univ.filter (fun k ↦ f k = j), h' k) = h := by
        ext j
        by_cases hj : j ∈ Function.support h
        · obtain ⟨k₀, hk₀, rfl⟩ : j ∈ f '' Function.support g' := hg_supp ▸ hsub hj
          refine (Finset.sum_eq_single k₀ (fun k hk hne ↦ ?_) (by simp)).trans (hh'_pos hk₀)
          by_cases hkg : k ∈ Function.support g'
          · exact False.elim (hne (hinj hkg hk₀ (Finset.mem_filter.mp hk).2))
          · exact hh'_neg hkg
        · rw [Function.notMem_support.mp hj]
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          by_cases hkg : k ∈ Function.support g'
          · rw [hh'_pos hkg, (Finset.mem_filter.mp hk).2, Function.notMem_support.mp hj]
          · exact hh'_neg hkg
      have hh'ker : h' ∈ LinearMap.ker (A.submatrix id f).mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, mulVec_submatrix_id A f h', hh'sum]
        simpa [LinearMap.mem_ker] using hhW
      have hh'0 : h' ≠ 0 := by
        obtain ⟨j, hj⟩ := Function.support_nonempty_iff.mpr hh0
        obtain ⟨k, hk, rfl⟩ : j ∈ f '' Function.support g' := hg_supp ▸ hsub hj
        exact fun h0 ↦ hj ((hh'_pos hk).symm.trans (congrFun h0 k))
      have hh'eq := hg'.support_minimal hh'ker hh'0 hh'sub
      ext j
      refine ⟨fun hj ↦ hsub hj, fun hj ↦ ?_⟩
      obtain ⟨k, hk, rfl⟩ : j ∈ f '' Function.support g' := hg_supp ▸ hj
      have hk' : k ∈ Function.support h' := by rwa [hh'eq]
      have hk'' : h' k ≠ 0 := hk'
      rwa [hh'_pos hk] at hk''
    rw [← hg_eq i' hi', ← hg_eq j' hj']
    exact hg_elem.abs_div_le_circuitImbalance (hg_supp ▸ ⟨i', hi', rfl⟩) (hg_supp ▸ ⟨j', hj', rfl⟩)
  · simp only [Set.InjOn, not_forall] at hinj
    obtain ⟨k₁, hk₁, k₂, hk₂, hfeq, hne⟩ := hinj
    let h' : n' → ℝ := Pi.single k₁ (1 : ℝ) - Pi.single k₂ (1 : ℝ)
    have hh'ker : h' ∈ LinearMap.ker (A.submatrix id f).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext r
      simp only [h', Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Pi.sub_apply,
        mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hfeq, sub_self, Pi.zero_apply]
    have hh'0 : h' ≠ 0 := fun h0 ↦
      (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [h', hne] using congrFun h0 k₁)
    have hh'sub : Function.support h' ⊆ Function.support g' := fun k hk ↦ by
      by_cases hk1 : k = k₁; · exact hk1 ▸ hk₁
      by_cases hk2 : k = k₂; · exact hk2 ▸ hk₂
      exact False.elim (hk (by simp [h', hk1, hk2]))
    have hh'eq := hg'.support_minimal hh'ker hh'0 hh'sub
    have hh'elem : IsElementaryVector (LinearMap.ker (A.submatrix id f).mulVecLin) h' :=
      ⟨hh'ker, hh'0, fun u huW hu0 usub ↦ hh'eq ▸ hg'.support_minimal huW hu0 (hh'eq ▸ usub)⟩
    obtain ⟨c, -, hcg⟩ := hh'elem.exists_smul_eq_of_support_eq hg' hh'eq
    have habs : ∀ k ∈ Function.support g', |g' k| = |c| := fun k hk ↦ by
      have hk_mem : k ∈ Function.support h' := hh'eq.symm ▸ hk
      have hk_cases : k = k₁ ∨ k = k₂ := by
        by_contra hnot; push Not at hnot; exact hk_mem (by simp [h', hnot.1, hnot.2])
      rcases hk_cases with rfl | rfl <;>
        simp [show g' _ = c * h' _ from congrFun hcg _, h', hne, Ne.symm hne]
    have hc0 : |c| ≠ 0 := by rw [← habs i' hi']; exact (abs_pos.mpr hi').ne'
    rw [abs_div, habs i' hi', habs j' hj', div_self hc0]
    exact one_le_circuitImbalance _

private lemma matrixCircuitImbalance_le_submatrix {m n n' : Type*} [Fintype n] [Fintype n']
    (A : Matrix m n ℝ) {f : n' → n} (hf : Function.Surjective f) :
    matrixCircuitImbalance A ≤ matrixCircuitImbalance (A.submatrix id f) := by
  classical
  refine circuitImbalance_le_of_forall (one_le_circuitImbalance _) ?_
  intro g hg i hi j hj
  let s : n → n' := fun k ↦ (hf k).choose
  have hfs : ∀ k, f (s k) = k := fun k ↦ (hf k).choose_spec
  have hs_inj : Function.Injective s := fun a b hab ↦ by simpa [hfs a, hfs b] using congrArg f hab
  let g' : n' → ℝ := fun k' ↦ if h : ∃ k, s k = k' then g h.choose else 0
  have hg'_eq : ∀ k, g' (s k) = g k := fun k ↦ by
    have hex : ∃ k₀, s k₀ = s k := ⟨k, rfl⟩
    exact (dite_eq_left hex).trans (congrArg g (hs_inj hex.choose_spec))
  have hg'_neg : ∀ k', ¬ (∃ k, s k = k') → g' k' = 0 := fun k' hk' ↦ dite_eq_right hk'
  have hmul_sec : ∀ h' : n' → ℝ, (∀ k', ¬ (∃ k, s k = k') → h' k' = 0) →
      (A.submatrix id f) *ᵥ h' = A *ᵥ (fun k ↦ h' (s k)) := fun h' hzero ↦ by
    rw [mulVec_submatrix_id A f h']; congr 1; ext k
    refine Finset.sum_eq_single (s k) (fun k' hk' hne ↦ ?_) (by simp [hfs k])
    by_cases hex : ∃ k₀, s k₀ = k'
    · obtain ⟨k₀, rfl⟩ := hex
      exact False.elim (hne (congrArg s (by simpa [hfs k₀] using (Finset.mem_filter.mp hk').2)))
    · exact hzero k' hex
  have hg'ker : g' ∈ LinearMap.ker (A.submatrix id f).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hmul_sec g' hg'_neg]
    simpa [hg'_eq, LinearMap.mem_ker] using hg.mem
  have hg'_elem : IsElementaryVector (LinearMap.ker (A.submatrix id f).mulVecLin) g' := by
    refine ⟨hg'ker, fun h0 ↦ hi (hg'_eq i ▸ congrFun h0 (s i)), fun h' hh'W hh'0 hsub ↦ ?_⟩
    have hh'_zero : ∀ k', ¬ (∃ k, s k = k') → h' k' = 0 := fun k' hk' ↦
      by_contra fun hh'k ↦ (hsub hh'k) (hg'_neg k' hk')
    let h : n → ℝ := fun k ↦ h' (s k)
    have hhker : h ∈ LinearMap.ker A.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← hmul_sec h' hh'_zero]
      simpa [LinearMap.mem_ker] using hh'W
    have hh0 : h ≠ 0 := fun h0 ↦ hh'0 <| funext fun k' ↦
      if hex : ∃ k, s k = k' then hex.choose_spec ▸ congrFun h0 hex.choose else hh'_zero k' hex
    have heq_g := hg.support_minimal hhker hh0 fun k hk ↦ by
      rw [Function.mem_support, ← hg'_eq k]; exact hsub hk
    ext k'
    refine ⟨fun hk' ↦ hsub hk', fun hk' ↦ ?_⟩
    by_cases hex : ∃ k, s k = k'
    · obtain ⟨k, rfl⟩ := hex
      have hk : k ∈ Function.support g := by rwa [Function.mem_support, ← hg'_eq k]
      have hk_h : k ∈ Function.support h := by rwa [heq_g]
      exact hk_h
    · exact False.elim (hk' (hg'_neg k' hex))
  rw [← hg'_eq i, ← hg'_eq j]
  exact hg'_elem.abs_div_le_circuitImbalance (by rwa [Function.mem_support, hg'_eq])
    (by rwa [Function.mem_support, hg'_eq])

/-- Column-duplication invariance: reindexing columns along any surjection `f : n' → n`
preserves `matrixCircuitImbalance`. -/
theorem matrixCircuitImbalance_duplicateCol {m n n' : Type*} [Fintype n] [Fintype n']
    (A : Matrix m n ℝ) {f : n' → n} (hf : Function.Surjective f) :
    matrixCircuitImbalance (A.submatrix id f) = matrixCircuitImbalance A :=
  le_antisymm (matrixCircuitImbalance_submatrix_le A) (matrixCircuitImbalance_le_submatrix A hf)

/-- Nonzero diagonal column-scaling bound: scaling columns of `A` by `c : n → ℝ`
(`∀ j, c j ≠ 0`) multiplies `matrixCircuitImbalance` by at most `M` whenever
`∀ i j, |c i / c j| ≤ M`. -/
theorem matrixCircuitImbalance_mul_diagonal_le {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {c : n → ℝ} (hc : ∀ j, c j ≠ 0) {M : ℝ} (hM1 : 1 ≤ M)
    (hM : ∀ i j, |c i / c j| ≤ M) :
    matrixCircuitImbalance (A * Matrix.diagonal c) ≤ M * matrixCircuitImbalance A := by
  have h1 : 1 ≤ M * matrixCircuitImbalance A := by
    have hk := one_le_circuitImbalance (LinearMap.ker A.mulVecLin); nlinarith
  refine circuitImbalance_le_of_forall h1 ?_
  intro g hg i hi j hj
  let g' : n → ℝ := fun k ↦ c k * g k
  have hker : ∀ u : n → ℝ, u ∈ LinearMap.ker (A * Matrix.diagonal c).mulVecLin ↔
      (fun k ↦ c k * u k) ∈ LinearMap.ker A.mulVecLin := fun u ↦ by
    rw [LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      ← Matrix.mulVec_mulVec, funext (Matrix.mulVec_diagonal c u)]
  have hsupp : Function.support g' = Function.support g := by
    ext k; simp [g', Function.mem_support, hc k]
  have hg'elem : IsElementaryVector (LinearMap.ker A.mulVecLin) g' := by
    refine ⟨(hker g).mp hg.mem, fun h0 ↦ hg.ne_zero (funext fun k ↦
      (mul_eq_zero.mp (congrFun h0 k)).resolve_left (hc k)), fun h hhW hh0 hsub ↦ ?_⟩
    let u : n → ℝ := fun k ↦ (c k)⁻¹ * h k
    have hu_eq : (fun k ↦ c k * u k) = h := funext fun k ↦ mul_inv_cancel_left₀ (hc k) (h k)
    have hu0 : u ≠ 0 := fun h0 ↦ hh0 (hu_eq ▸ funext fun k ↦ by simp [congrFun h0 k])
    have hueq := hg.support_minimal ((hker u).mpr (hu_eq.symm ▸ hhW)) hu0 fun k hk ↦
      hsupp ▸ hsub fun h0 ↦ hk (by simp [u, h0])
    ext k
    refine ⟨fun hk ↦ hsub hk, fun hk ↦ ?_⟩
    have huk : k ∈ Function.support u := hueq.symm ▸ (hsupp ▸ hk)
    exact fun h0 ↦ huk (by simp [u, h0])
  rw [show |g j / g i| = |c i / c j| * |g' j / g' i| by
    rw [← abs_mul]; congr 1; simp only [g']; field_simp [hc i, hc j]]
  exact mul_le_mul (hM i j)
    (hg'elem.abs_div_le_circuitImbalance (hsupp.symm ▸ hi) (hsupp.symm ▸ hj))
    (abs_nonneg _) (zero_le_one.trans hM1)

/-- Scaling a single column `j₀` of `A` by `α ≠ 0` increases `matrixCircuitImbalance` by at most a
factor `max |α| |α|⁻¹`. -/
theorem matrixCircuitImbalance_scaleCol_le {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (j₀ : n) {α : ℝ} (hα : α ≠ 0) :
    matrixCircuitImbalance (A * Matrix.diagonal (Function.update 1 j₀ α)) ≤
      max |α| |α|⁻¹ * matrixCircuitImbalance A := by
  have h1 : 1 ≤ max |α| |α|⁻¹ := by
    rcases le_or_gt 1 |α| with h | h
    · exact h.trans (le_max_left _ _)
    · exact ((one_le_inv₀ (abs_pos.mpr hα)).mpr h.le).trans (le_max_right _ _)
  refine matrixCircuitImbalance_mul_diagonal_le A (c := Function.update 1 j₀ α)
    (fun j ↦ by by_cases hj : j = j₀ <;> simp [hj, hα]) h1 fun i j ↦ ?_
  by_cases hi : i = j₀ <;> by_cases hj : j = j₀
  · subst hi hj; simp [hα, h1]
  · subst hi; simp [hj]
  · subst hj; simp [hi, abs_inv]
  · simp [hi, hj, h1]

end MatrixBasics

/-! ### Conformal circuit decomposition and rank-one row augmentation -/

section ConformalDecomposition

private lemma exists_elementaryVector_conformsTo_of_ne_zero {n : Type*} [Finite n]
    (W : Submodule ℝ (n → ℝ)) {z : n → ℝ} (hz : z ∈ W) (hz0 : z ≠ 0) :
    ∃ g : n → ℝ, IsElementaryVector W g ∧ Function.support g ⊆ Function.support z ∧
      ConformsTo g z := by
  classical
  let _ : Fintype n := Fintype.ofFinite n
  let S : Set ℕ := {k : ℕ | ∃ y ∈ W, y ≠ 0 ∧ Function.support y ⊆ Function.support z ∧
    ConformsTo y z ∧ (Function.support y).ncard = k}
  have hS : S.Nonempty := ⟨(Function.support z).ncard, z, hz, hz0, subset_rfl,
    ConformsTo.refl z, rfl⟩
  obtain ⟨y, hyW, hy0, hysub, hyconf, hycard⟩ := Nat.find_spec hS
  refine ⟨y, ⟨hyW, hy0, fun u huW hu0 husub ↦ ?_⟩, hysub, hyconf⟩
  by_contra husupp
  have hustrict : Function.support u ⊂ Function.support y := ssubset_of_subset_of_ne husub husupp
  obtain ⟨i₀, hi₀⟩ := Function.support_nonempty_iff.mpr hu0
  have hzi₀ : z i₀ ≠ 0 := hysub (husub hi₀)
  let u₀ : n → ℝ := if 0 < z i₀ * u i₀ then u else -u
  have hu₀W : u₀ ∈ W := by dsimp [u₀]; split_ifs; exacts [huW, W.neg_mem huW]
  have hu₀sub : Function.support u₀ ⊂ Function.support y := by
    dsimp [u₀]; split_ifs; exacts [hustrict, by simpa [Function.support_neg] using hustrict]
  have hu₀i₀ : u₀ i₀ ≠ 0 := by dsimp [u₀]; split_ifs; exacts [hi₀, neg_ne_zero.mpr hi₀]
  have hzu₀ : 0 < z i₀ * u₀ i₀ := by
    dsimp [u₀]; split_ifs with hpos
    · exact hpos
    · simpa [mul_neg] using neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) (mul_ne_zero hzi₀ hi₀))
  let T : Finset n := Finset.univ.filter (fun i ↦ u₀ i ≠ 0 ∧ 0 < y i / u₀ i)
  have hi₀T : i₀ ∈ T := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hu₀i₀, ?_⟩
    have hprod : 0 < (y i₀ / u₀ i₀) * (z i₀ * u₀ i₀) ^ 2 := by
      calc 0 < (z i₀ * y i₀) * (z i₀ * u₀ i₀) := mul_pos (hyconf i₀ (husub hi₀)) hzu₀
        _ = (y i₀ / u₀ i₀) * (z i₀ * u₀ i₀) ^ 2 := by field_simp [hu₀i₀]
    exact pos_of_mul_pos_left hprod (sq_nonneg _)
  obtain ⟨i₁, hi₁T, hi₁min⟩ := Finset.exists_min_image T (fun i ↦ y i / u₀ i) ⟨i₀, hi₀T⟩
  have hi₁_mem := (Finset.mem_filter.mp hi₁T).2
  set t : ℝ := y i₁ / u₀ i₁
  let y' : n → ℝ := y - t • u₀
  have hy'0 : y' ≠ 0 := fun h0 ↦ hu₀sub.ne <| by
    rw [sub_eq_zero.mp h0]; ext i; simp [Function.mem_support, hi₁_mem.2.ne']
  have hy'sub_y : Function.support y' ⊆ Function.support y := fun i hi ↦
    by_contra fun hiy ↦ hi (by simp [y', Function.notMem_support.mp hiy,
      Function.notMem_support.mp fun hu ↦ hiy (hu₀sub.1 hu)])
  have hy'conf : ConformsTo y' z := fun i hi ↦ by
    have hyi : y i ≠ 0 := hy'sub_y hi
    have hzy : 0 < z i * y i := hyconf i hyi
    by_cases hu₀i : u₀ i = 0
    · simpa [y', hu₀i] using hzy
    · by_cases hpos : 0 < y i / u₀ i
      · have htle : t ≤ y i / u₀ i :=
          hi₁min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hu₀i, hpos⟩)
        have hy'eq : y' i = u₀ i * (y i / u₀ i - t) := by simp [y']; field_simp [hu₀i]
        have hdiff_pos : 0 < y i / u₀ i - t := lt_of_le_of_ne (sub_nonneg.mpr htle) fun h0 ↦
          hi (by rw [hy'eq, ← h0, mul_zero])
        have hzu_pos : 0 < z i * u₀ i := pos_of_mul_pos_left
          (by calc 0 < z i * y i := hzy
                _ = (z i * u₀ i) * (y i / u₀ i) := by field_simp [hu₀i]) hpos.le
        rw [hy'eq]
        calc 0 < (z i * u₀ i) * (y i / u₀ i - t) := mul_pos hzu_pos hdiff_pos
          _ = z i * (u₀ i * (y i / u₀ i - t)) := by ring
      · have hneg : y i / u₀ i < 0 := lt_of_le_of_ne (not_lt.mp hpos) (div_ne_zero hyi hu₀i)
        have hzu_neg : z i * u₀ i < 0 := neg_of_mul_pos_left
          (by calc 0 < z i * y i := hzy
                _ = (z i * u₀ i) * (y i / u₀ i) := by field_simp [hu₀i]) hneg.le
        have hy'mul : z i * y' i = z i * y i - t * (z i * u₀ i) := by simp [y']; ring
        have htneg : t * (z i * u₀ i) < 0 := mul_neg_of_pos_of_neg hi₁_mem.2 hzu_neg
        linarith
  have hy'strict : Function.support y' ⊂ Function.support y :=
    ssubset_of_subset_of_ne hy'sub_y fun heq ↦
      (heq.symm ▸ hu₀sub.1 hi₁_mem.1 : i₁ ∈ Function.support y')
        (by simp [y', t, div_mul_cancel₀ _ hi₁_mem.1])
  exact Nat.find_min hS (hycard ▸ Set.ncard_lt_ncard hy'strict (Set.toFinite _))
    ⟨y', W.sub_mem hyW (W.smul_mem t hu₀W), hy'0, hy'sub_y.trans hysub, hy'conf, rfl⟩

private lemma exists_conformal_peel_of_ne_zero {n : Type*} [Finite n]
    (W : Submodule ℝ (n → ℝ)) {z : n → ℝ} (hz : z ∈ W) (hz0 : z ≠ 0) :
    ∃ g z' : n → ℝ, IsElementaryVector W g ∧ ConformsTo g z ∧ z' ∈ W ∧ ConformsTo z' z ∧
      z = g + z' ∧ (Function.support z').ncard < (Function.support z).ncard ∧
      ∃ i₀ ∈ Function.support g, i₀ ∉ Function.support z' := by
  classical
  let _ : Fintype n := Fintype.ofFinite n
  obtain ⟨g₀, hg₀, hg₀sub, hg₀conf⟩ := exists_elementaryVector_conformsTo_of_ne_zero W hz hz0
  obtain ⟨i, hi⟩ := hg₀.support_nonempty
  obtain ⟨i₀, hi₀S, hi₀min⟩ := Finset.exists_min_image (Finset.univ.filter (fun i ↦ g₀ i ≠ 0))
    (fun i ↦ z i / g₀ i) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hi₀g₀ : g₀ i₀ ≠ 0 := (Finset.mem_filter.mp hi₀S).2
  set α : ℝ := z i₀ / g₀ i₀
  have hα : 0 < α := pos_of_mul_pos_left
    (by calc 0 < z i₀ * g₀ i₀ := hg₀conf i₀ hi₀g₀
          _ = α * (g₀ i₀) ^ 2 := by dsimp [α]; field_simp [hi₀g₀]) (sq_nonneg _)
  let g : n → ℝ := α • g₀
  let z' : n → ℝ := z - g
  have hg_elem : IsElementaryVector W g := hg₀.smul hα.ne'
  have hg_conf : ConformsTo g z := hg₀conf.smul_left hα
  have hz'_sub : Function.support z' ⊆ Function.support z := fun j hj ↦
    by_contra fun hjz ↦ hj (by simp [z', Function.notMem_support.mp hjz,
      hg_conf.eq_zero_of_eq_zero (Function.notMem_support.mp hjz)])
  have hz'i₀ : z' i₀ = 0 := by simp [z', g, α, div_mul_cancel₀ _ hi₀g₀]
  have hz'_conf : ConformsTo z' z := fun j hj ↦ by
    have hzj : z j ≠ 0 := hz'_sub hj
    by_cases hg₀j : g₀ j = 0
    · simpa [z', g, hg₀j] using mul_self_pos.mpr hzj
    · have hαle : α ≤ z j / g₀ j := hi₀min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hg₀j⟩)
      have hz'eq : z' j = g₀ j * (z j / g₀ j - α) := by simp [z', g]; field_simp [hg₀j]
      have hdiff_pos : 0 < z j / g₀ j - α := lt_of_le_of_ne (sub_nonneg.mpr hαle) fun h0 ↦
        hj (by rw [hz'eq, ← h0, mul_zero])
      rw [hz'eq]
      calc 0 < (z j * g₀ j) * (z j / g₀ j - α) := mul_pos (hg₀conf j hg₀j) hdiff_pos
        _ = z j * (g₀ j * (z j / g₀ j - α)) := by ring
  have hz'_strict : Function.support z' ⊂ Function.support z :=
    ssubset_of_subset_of_ne hz'_sub fun heq ↦
      (heq.symm ▸ hg₀sub hi₀g₀ : i₀ ∈ Function.support z') hz'i₀
  exact ⟨g, z', hg_elem, hg_conf, W.sub_mem hz hg_elem.mem, hz'_conf, (add_sub_cancel g z).symm,
    Set.ncard_lt_ncard hz'_strict (Set.toFinite _), i₀,
    by simp [Function.mem_support, g, hα.ne', hi₀g₀], by simp [Function.mem_support, hz'i₀]⟩

/-- **Conformal circuit decomposition**: every vector `z` in a subspace `W ≤ (n → ℝ)` admits a
decomposition `z = ∑ k, g k` into `h ≤ Fintype.card n` elementary vectors of `W` conforming to `z`,
with strictly decreasing trailing supports. -/
theorem exists_conformal_elementaryVector_sum {n : Type*} [Fintype n]
    (W : Submodule ℝ (n → ℝ)) {z : n → ℝ} (hz : z ∈ W) :
    ∃ (h : ℕ) (g : Fin h → (n → ℝ)), h ≤ Fintype.card n ∧ z = ∑ k, g k ∧
      (∀ k, IsElementaryVector W (g k)) ∧ (∀ k, ConformsTo (g k) z) ∧
      (∀ k : Fin h, ∃ i ∈ Function.support (g k),
        ∀ j : Fin h, k < j → i ∉ Function.support (g j)) := by
  classical
  have hstrong : ∀ m : ℕ, ∀ z ∈ W, (Function.support z).ncard = m →
      ∃ (h : ℕ) (g : Fin h → (n → ℝ)), h ≤ m ∧ z = ∑ k, g k ∧
        (∀ k, IsElementaryVector W (g k)) ∧ (∀ k, ConformsTo (g k) z) ∧
        (∀ k : Fin h, ∃ i ∈ Function.support (g k),
          ∀ j : Fin h, k < j → i ∉ Function.support (g j)) := fun m ↦ by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro z hzW hcard
      by_cases hz0 : z = 0
      · exact ⟨0, Fin.elim0, Nat.zero_le m, by simp [hz0], fun k ↦ Fin.elim0 k,
          fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩
      · obtain ⟨g₀, z', hg₀, hg₀conf, hz'W, hz'conf, hsum, hlt, i₀, hi₀g₀, hi₀z'⟩ :=
          exists_conformal_peel_of_ne_zero W hzW hz0
        obtain ⟨h', g', hh', hz'sum, hg'elem, hg'conf, hg'supp⟩ :=
          ih (Function.support z').ncard (hcard ▸ hlt) z' hz'W rfl
        refine ⟨h' + 1, Fin.cons g₀ g', by omega, ?_,
          fun k ↦ Fin.cases hg₀ hg'elem k,
          fun k ↦ Fin.cases hg₀conf (fun k' ↦ (hg'conf k').trans hz'conf) k,
          fun k ↦ Fin.cases ?_ (fun k' ↦ ?_) k⟩
        · rw [Fin.sum_univ_succ, Fin.cons_zero]
          simp only [Fin.cons_succ]; rw [← hz'sum, hsum]
        · refine ⟨i₀, hi₀g₀, fun j hj ↦ ?_⟩
          obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj.ne'
          exact fun hi₀_mem ↦ hi₀z' ((hg'conf j').support_subset hi₀_mem)
        · obtain ⟨i, hi_mem, hi_after⟩ := hg'supp k'
          refine ⟨i, hi_mem, fun j hj ↦ ?_⟩
          have hj0 : j ≠ 0 := fun h0 ↦ Fin.not_lt_zero _ (by rwa [h0] at hj)
          obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj0
          exact hi_after j' (Fin.succ_lt_succ_iff.mp hj)
  obtain ⟨h, g, hh, hrest⟩ := hstrong (Function.support z).ncard z hz rfl
  have hle : (Function.support z).ncard ≤ Fintype.card n := by
    simpa [Set.ncard_eq_toFinset_card'] using Finset.card_le_univ (Function.support z).toFinset
  exact ⟨h, g, hh.trans hle, hrest⟩

end ConformalDecomposition

section RowAugmentation

/-- Every elementary vector of `fromRows A (replicateRow (Fin 1) d)` is either an elementary
vector of `ker A` or the sum of two conformal elementary vectors of `ker A`. -/
theorem exists_elementaryVector_eq_or_add_two_of_fromRows {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (d : n → ℝ) {z : n → ℝ}
    (hz : IsElementaryVector (LinearMap.ker (Matrix.fromRows A
      (Matrix.replicateRow (Fin 1) d)).mulVecLin) z) :
    IsElementaryVector (LinearMap.ker A.mulVecLin) z ∨
      ∃ g₁ g₂ : n → ℝ,
        IsElementaryVector (LinearMap.ker A.mulVecLin) g₁ ∧
        IsElementaryVector (LinearMap.ker A.mulVecLin) g₂ ∧
        ConformsTo g₁ z ∧ ConformsTo g₂ z ∧ z = g₁ + g₂ := by
  have hmem_iff : ∀ v : n → ℝ,
      v ∈ LinearMap.ker (Matrix.fromRows A (Matrix.replicateRow (Fin 1) d)).mulVecLin ↔
      v ∈ LinearMap.ker A.mulVecLin ∧ dotProduct d v = 0 := fun v ↦ by
    rw [LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
    refine ⟨fun hv ↦ ⟨funext fun i ↦ by simpa [Matrix.mulVec] using congrFun hv (Sum.inl i),
      by simpa [Matrix.mulVec] using congrFun hv (Sum.inr 0)⟩, fun ⟨hvA, hvd⟩ ↦ ?_⟩
    ext (i | j)
    · simpa [Matrix.mulVec] using congrFun hvA i
    · simpa [Matrix.mulVec] using hvd
  obtain ⟨h, g, -, hsum, hg_elem, hg_conf, hg_supp⟩ :=
    exists_conformal_elementaryVector_sum (LinearMap.ker A.mulVecLin)
      ((hmem_iff z).mp hz.mem).1
  have hge1 : 1 ≤ h := by
    by_contra h0; obtain rfl : h = 0 := by omega
    exact hz.ne_zero (by simpa using hsum)
  have hle2 : h ≤ 2 := by
    by_contra hgt
    let k₀ : Fin h := ⟨0, by omega⟩
    let k₁ : Fin h := ⟨1, by omega⟩
    let k₂ : Fin h := ⟨2, by omega⟩
    have hk₀₁ : k₀ < k₁ := by change (0 : ℕ) < 1; omega
    have hk₀₂ : k₀ < k₂ := by change (0 : ℕ) < 2; omega
    have hk₁₂ : k₁ < k₂ := by change (1 : ℕ) < 2; omega
    obtain ⟨i₀, hi₀g₀, hi₀_after⟩ := hg_supp k₀
    have hdot_ne : ∀ k : Fin h, k₀ < k → dotProduct d (g k) ≠ 0 := fun k hk hdot0 ↦
      hi₀_after k hk ((hz.support_minimal ((hmem_iff (g k)).mpr ⟨(hg_elem k).mem, hdot0⟩)
        (hg_elem k).ne_zero (hg_conf k).support_subset).symm ▸
        (hg_conf k₀).support_subset hi₀g₀)
    let w : n → ℝ := dotProduct d (g k₁) • g k₂ - dotProduct d (g k₂) • g k₁
    have hw_ker : w ∈ LinearMap.ker
        (Matrix.fromRows A (Matrix.replicateRow (Fin 1) d)).mulVecLin :=
      (hmem_iff w).mpr ⟨(LinearMap.ker A.mulVecLin).sub_mem
        ((LinearMap.ker A.mulVecLin).smul_mem _ (hg_elem k₂).mem)
        ((LinearMap.ker A.mulVecLin).smul_mem _ (hg_elem k₁).mem),
        by simp [w, dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring⟩
    have hw_sub : Function.support w ⊆ Function.support z := fun i hi ↦
      by_contra fun hiz ↦ hi (by simp [w,
        Function.notMem_support.mp fun hm ↦ hiz ((hg_conf k₁).support_subset hm),
        Function.notMem_support.mp fun hm ↦ hiz ((hg_conf k₂).support_subset hm)])
    obtain ⟨i₁, hi₁g₁, hi₁_after⟩ := hg_supp k₁
    have hw0 : w ≠ 0 := fun h0 ↦ by
      have hwi₁ := congrFun h0 i₁
      simp [w, Function.notMem_support.mp (hi₁_after k₂ hk₁₂)] at hwi₁
      exact hwi₁.elim (hdot_ne k₂ hk₀₂) hi₁g₁
    exact (hz.support_minimal hw_ker hw0 hw_sub ▸ (hg_conf k₀).support_subset hi₀g₀ :
      i₀ ∈ Function.support w)
      (by simp [w, Function.notMem_support.mp (hi₀_after k₁ hk₀₁),
        Function.notMem_support.mp (hi₀_after k₂ hk₀₂)])
  rcases Nat.lt_or_eq_of_le hle2 with h1 | rfl
  · obtain rfl : h = 1 := by omega
    exact Or.inl (by simpa [show z = g 0 by simpa using hsum] using hg_elem 0)
  · exact Or.inr ⟨g 0, g 1, hg_elem 0, hg_elem 1, hg_conf 0, hg_conf 1,
      by simpa [Fin.sum_univ_two] using hsum⟩

/-- Rank-one integer row-augmentation bound: if `d : n → ℤ` is nonzero and every elementary vector
of `ker A` is a scalar multiple of an integer vector, then
`κ(fromRows A (replicateRow (Fin 1) d)) ≤ 2 * (m + 1) * ‖d‖_∞ * κ̄(A)²`. -/
theorem matrixCircuitImbalance_fromRows_le {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (d : n → ℤ) (hd : d ≠ 0)
    (hA : ∀ g, IsElementaryVector (LinearMap.ker A.mulVecLin) g →
      ∃ (c : ℝ) (g₀ : n → ℤ), g = c • fun j ↦ (g₀ j : ℝ)) :
    matrixCircuitImbalance (Matrix.fromRows A (Matrix.replicateRow (Fin 1) (fun j ↦ (d j : ℝ)))) ≤
      2 * ((Fintype.card m : ℝ) + 1) * (⨆ j, |(d j : ℝ)|) *
        (matrixMaxCircuitImbalance A : ℝ) ^ 2 := by
  classical
  let dR : n → ℝ := fun j ↦ (d j : ℝ)
  let K := Matrix.fromRows A (Matrix.replicateRow (Fin 1) dR)
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hd
  have hd_bdd : BddAbove (Set.range fun j ↦ |dR j|) := (Set.finite_range _).bddAbove
  have hd_le : ∀ j, |dR j| ≤ ⨆ k, |dR k| := fun j ↦ le_ciSup hd_bdd j
  have hd_ge_one : 1 ≤ ⨆ k, |dR k| :=
    (show (1 : ℝ) ≤ |(d j₀ : ℝ)| by
      rw [abs_intCast_eq_natAbs]
      exact_mod_cast Nat.succ_le_of_lt (Int.natAbs_pos.mpr hj₀)).trans (hd_le j₀)
  have hk_ge_one : (1 : ℝ) ≤ (matrixMaxCircuitImbalance A : ℝ) := by
    exact_mod_cast one_le_maxCircuitImbalance (LinearMap.ker A.mulVecLin)
  have hRHS_ge : (2 : ℝ) ≤ 2 * ((Fintype.card m : ℝ) + 1) * (⨆ j, |dR j|) *
      (matrixMaxCircuitImbalance A : ℝ) ^ 2 := by
    have hcoef : (2 : ℝ) ≤ 2 * ((Fintype.card m : ℝ) + 1) * (⨆ j, |dR j|) := by nlinarith
    have hsq : (1 : ℝ) ≤ (matrixMaxCircuitImbalance A : ℝ) ^ 2 := by nlinarith
    nlinarith
  refine circuitImbalance_le_of_forall (by linarith) ?_
  intro z hz i hi j hj
  by_cases hzA : IsElementaryVector (LinearMap.ker A.mulVecLin) z
  · refine (hzA.abs_div_le_circuitImbalance hi hj).trans
      ((circuitImbalance_le_maxCircuitImbalance _ hA).trans ?_)
    have hcoef : (2 : ℝ) ≤ 2 * ((Fintype.card m : ℝ) + 1) * (⨆ k, |dR k|) := by nlinarith
    have hsq : (matrixMaxCircuitImbalance A : ℝ) ≤ (matrixMaxCircuitImbalance A : ℝ) ^ 2 := by
      nlinarith
    nlinarith
  · rcases exists_elementaryVector_eq_or_add_two_of_fromRows A dR hz with
      hzA' | ⟨g₁₀, g₂₀, hg₁₀, hg₂₀, -, hg₂conf, hsum⟩
    · exact False.elim (hzA hzA')
    · obtain ⟨c₁, g₁, hc₁, hg₁, hg₁eq⟩ := hg₁₀.exists_isPrimitiveIntElementary (hA g₁₀ hg₁₀)
      obtain ⟨c₂, g₂, -, hg₂, hg₂eq⟩ := hg₂₀.exists_isPrimitiveIntElementary (hA g₂₀ hg₂₀)
      have hz_dot : dotProduct dR z = 0 := by
        have hmem := hz.mem; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hmem
        simpa [K, Matrix.mulVec] using congrFun hmem (Sum.inr 0)
      set p₁ : ℤ := ∑ k, d k * g₁ k
      set p₂ : ℤ := ∑ k, d k * g₂ k
      have hp₁R : (p₁ : ℝ) = dotProduct dR (fun k ↦ (g₁ k : ℝ)) := by simp [p₁, dR, dotProduct]
      have hp₂R : (p₂ : ℝ) = dotProduct dR (fun k ↦ (g₂ k : ℝ)) := by simp [p₂, dR, dotProduct]
      have hp₂0 : (p₂ : ℝ) ≠ 0 := by
        rw [hp₂R]; intro h0
        have hdot0 : dotProduct dR g₂₀ = 0 := by rw [hg₂eq]; simp [dotProduct_smul, h0]
        have hg₂_ker : g₂₀ ∈ LinearMap.ker K.mulVecLin := by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
          have hg₂A : A *ᵥ g₂₀ = 0 := by simpa [LinearMap.mem_ker] using hg₂₀.mem
          ext (r | _)
          · simpa [K, Matrix.mulVec] using congrFun hg₂A r
          · simpa [K, Matrix.mulVec] using hdot0
        have hsup_eq := hz.support_minimal hg₂_ker hg₂₀.ne_zero hg₂conf.support_subset
        have hg₂_elemK : IsElementaryVector (LinearMap.ker K.mulVecLin) g₂₀ :=
          ⟨hg₂_ker, hg₂₀.ne_zero, fun u huK hu0 usub ↦
            hsup_eq ▸ hz.support_minimal huK hu0 (hsup_eq ▸ usub)⟩
        obtain ⟨c, hc, hcz⟩ := hg₂_elemK.exists_smul_eq_of_support_eq hz hsup_eq
        exact hzA (hcz ▸ hg₂₀.smul hc)
      have hcomb_dot : c₁ * (p₁ : ℝ) + c₂ * (p₂ : ℝ) = 0 := by
        have hdot_sum : dotProduct dR z = c₁ * dotProduct dR (fun k ↦ (g₁ k : ℝ)) +
            c₂ * dotProduct dR (fun k ↦ (g₂ k : ℝ)) := by
          rw [hsum, hg₁eq, hg₂eq]; simp [dotProduct_add, dotProduct_smul, smul_eq_mul]
        rw [← hp₁R, ← hp₂R, hz_dot] at hdot_sum; exact hdot_sum.symm
      have hc₂_eq : c₂ = -(c₁ * (p₁ : ℝ) / (p₂ : ℝ)) := by field_simp [hp₂0]; linarith
      let w : n → ℤ := fun k ↦ p₂ * g₁ k - p₁ * g₂ k
      set μ : ℝ := c₁ / (p₂ : ℝ)
      have hμ0 : μ ≠ 0 := div_ne_zero hc₁ hp₂0
      have hz_eq : ∀ k, z k = μ * (w k : ℝ) := fun k ↦ by
        have hzk : z k = c₁ * (g₁ k : ℝ) + c₂ * (g₂ k : ℝ) := by
          rw [hsum, hg₁eq, hg₂eq]; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hzk, hc₂_eq]; simp only [w, μ, Int.cast_sub, Int.cast_mul]; field_simp [hp₂0]; ring
      have hwi_ge : (1 : ℝ) ≤ |(w i : ℝ)| := by
        rw [abs_intCast_eq_natAbs]
        exact_mod_cast Nat.succ_le_of_lt (Int.natAbs_pos.mpr fun h0 ↦
          hi (by rw [hz_eq i, h0, Int.cast_zero, mul_zero]))
      have hp_bound : ∀ g : n → ℤ,
          IsPrimitiveIntElementary (LinearMap.ker A.mulVecLin) g →
          |((∑ k, d k * g k : ℤ) : ℝ)| ≤
            ((Fintype.card m : ℝ) + 1) * (⨆ l, |dR l|) * (matrixMaxCircuitImbalance A : ℝ) := by
        intro g hg
        let S : Finset n := Finset.univ.filter (fun k ↦ g k ≠ 0)
        have hcast : ((∑ k, d k * g k : ℤ) : ℝ) = ∑ k ∈ S, (d k : ℝ) * (g k : ℝ) := by
          push_cast
          exact (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
            simp [hk]).symm
        have hS_card : (S.card : ℝ) ≤ (Fintype.card m : ℝ) + 1 := by
          rw [show S = (Function.support (fun k ↦ (g k : ℝ))).toFinset by
            ext k; simp [S, Function.mem_support], ← Set.ncard_eq_toFinset_card']
          exact_mod_cast hg.isElementaryVector.card_support_le_succ
        have hterm : ∀ k ∈ S, |(d k : ℝ) * (g k : ℝ)| ≤
            (⨆ l, |dR l|) * (matrixMaxCircuitImbalance A : ℝ) := fun k _ ↦ by
          rw [abs_mul]
          refine mul_le_mul (hd_le k) ?_ (abs_nonneg _) (zero_le_one.trans hd_ge_one)
          rw [abs_intCast_eq_natAbs]
          exact_mod_cast hg.natAbs_le_maxCircuitImbalance k
        rw [hcast]
        calc |∑ k ∈ S, (d k : ℝ) * (g k : ℝ)|
            ≤ ∑ k ∈ S, |(d k : ℝ) * (g k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ S, (⨆ l, |dR l|) * (matrixMaxCircuitImbalance A : ℝ) :=
            Finset.sum_le_sum hterm
          _ = (S.card : ℝ) * ((⨆ l, |dR l|) * (matrixMaxCircuitImbalance A : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((Fintype.card m : ℝ) + 1) * ((⨆ l, |dR l|) * (matrixMaxCircuitImbalance A : ℝ)) :=
            mul_le_mul_of_nonneg_right hS_card
              (mul_nonneg (zero_le_one.trans hd_ge_one) (Nat.cast_nonneg _))
          _ = ((Fintype.card m : ℝ) + 1) * (⨆ l, |dR l|) * (matrixMaxCircuitImbalance A : ℝ) := by
            ring
      have hg₁j : |(g₁ j : ℝ)| ≤ (matrixMaxCircuitImbalance A : ℝ) := by
        rw [abs_intCast_eq_natAbs]; exact_mod_cast hg₁.natAbs_le_maxCircuitImbalance j
      have hg₂j : |(g₂ j : ℝ)| ≤ (matrixMaxCircuitImbalance A : ℝ) := by
        rw [abs_intCast_eq_natAbs]; exact_mod_cast hg₂.natAbs_le_maxCircuitImbalance j
      have hwj_le : |(w j : ℝ)| ≤
          2 * ((Fintype.card m : ℝ) + 1) * (⨆ l, |dR l|) *
            (matrixMaxCircuitImbalance A : ℝ) ^ 2 := by
        have htri : |(w j : ℝ)| ≤ |(p₂ : ℝ)| * |(g₁ j : ℝ)| + |(p₁ : ℝ)| * |(g₂ j : ℝ)| := by
          simp only [w, Int.cast_sub, Int.cast_mul, ← abs_mul]; exact abs_sub _ _
        have hnn : 0 ≤ ((Fintype.card m : ℝ) + 1) * (⨆ l, |dR l|) *
            (matrixMaxCircuitImbalance A : ℝ) :=
          mul_nonneg (mul_nonneg (by linarith) (zero_le_one.trans hd_ge_one)) (Nat.cast_nonneg _)
        have h1 := mul_le_mul (hp_bound g₂ hg₂) hg₁j (abs_nonneg _) hnn
        have h2 := mul_le_mul (hp_bound g₁ hg₁) hg₂j (abs_nonneg _) hnn
        nlinarith
      rw [hz_eq j, hz_eq i, mul_div_mul_left _ _ hμ0, abs_div]
      exact (div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hwi_ge).trans
        ((div_one _).trans_le hwj_le)

end RowAugmentation

/-! ### Nontrivial witnesses -/

section Witnesses

private theorem conformsTo_fin_two_witness : ConformsTo (![1, 0] : Fin 2 → ℝ) ![2, -3] := by
  intro i hi; fin_cases i
  · norm_num
  · contradiction

private theorem not_conformsTo_fin_two_witness :
    ¬ ConformsTo (![1, -1] : Fin 2 → ℝ) ![2, 3] := fun h ↦ by
  have h1 := h 1 (by norm_num); norm_num at h1

private theorem isElementaryVector_four_seven_eight :
    IsElementaryVector (Submodule.span ℝ {![(4 : ℝ), 7, 8]}) ![4, 7, 8] := by
  refine ⟨Submodule.subset_span (Set.mem_singleton _),
    fun h0 ↦ by have := congrFun h0 0; norm_num at this, fun h hhW hh0 _ ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hhW
  have hc : c ≠ 0 := fun h0 ↦ hh0 (by simp [h0])
  ext i
  rw [Function.mem_support, Function.mem_support, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff]
  exact and_iff_right hc

private theorem circuitImbalance_span_four_seven_eight :
    circuitImbalance (Submodule.span ℝ {![(4 : ℝ), 7, 8]}) = 2 := by
  set W : Submodule ℝ (Fin 3 → ℝ) := Submodule.span ℝ {![(4 : ℝ), 7, 8]}
  set g₀ : Fin 3 → ℝ := ![4, 7, 8]
  have hle : circuitImbalance W ≤ 2 := by
    refine circuitImbalance_le_of_forall (by norm_num) fun g hg i _ j _ ↦ ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hg.mem
    have hc : c ≠ 0 := fun h0 ↦ hg.ne_zero (by simp [h0])
    rw [show |(c • g₀) j / (c • g₀) i| = |g₀ j / g₀ i| by
      simp [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]]
    fin_cases i <;> fin_cases j <;> norm_num [g₀]
  have hge : 2 ≤ circuitImbalance W := by
    have hdiv := isElementaryVector_four_seven_eight.abs_div_le_circuitImbalance
      (i := (0 : Fin 3)) (j := (2 : Fin 3))
      (by simp [Function.mem_support]) (by simp [Function.mem_support])
    have hval : |g₀ 2 / g₀ 0| = 2 := by norm_num [g₀]
    linarith
  exact le_antisymm hle hge

private theorem maxCircuitImbalance_span_four_seven_eight :
    maxCircuitImbalance (Submodule.span ℝ {![(4 : ℝ), 7, 8]}) = 8 := by
  set W : Submodule ℝ (Fin 3 → ℝ) := Submodule.span ℝ {![(4 : ℝ), 7, 8]}
  set g₀ : Fin 3 → ℤ := ![4, 7, 8]
  have hg₀_elem : IsElementaryVector W (fun i ↦ (g₀ i : ℝ)) := by
    convert isElementaryVector_four_seven_eight using 1
    ext i; fin_cases i <;> norm_num [g₀]
  have hg₀ : IsPrimitiveIntElementary W g₀ := ⟨hg₀_elem, by decide⟩
  have hle : maxCircuitImbalance W ≤ 8 := by
    refine csSup_le ⟨1, Set.mem_union_left _ (Set.mem_singleton 1)⟩ ?_
    rintro k (rfl | ⟨g, hg, i, rfl⟩)
    · omega
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hg.isElementaryVector.mem
      have hc0 : c ≠ 0 := fun h0 ↦ hg.isElementaryVector.ne_zero (by rw [← hc, h0, zero_smul])
      have hsupp : Function.support (fun j ↦ (g₀ j : ℝ)) =
          Function.support (fun j ↦ (g j : ℝ)) := by
        ext j
        have hcj := congrFun hc j
        simp only [Function.mem_support]
        exact ⟨fun _ ↦ hcj ▸ mul_ne_zero hc0 (by fin_cases j <;> norm_num),
          fun _ ↦ by fin_cases j <;> norm_num [g₀]⟩
      rw [hg₀.natAbs_eq_of_support_eq hg hsupp i]
      fin_cases i <;> decide
  exact le_antisymm hle (by simpa [g₀] using hg₀.natAbs_le_maxCircuitImbalance (2 : Fin 3))

private theorem not_isElementaryVector_fin_three_witness :
    ¬ IsElementaryVector
        (LinearMap.ker (Matrix.replicateRow (Fin 1) ![(1 : ℝ), 1, -1]).mulVecLin)
        ![1, 1, 2] := fun h ↦ by
  have hhW : (![(1 : ℝ), 0, 1]) ∈
      LinearMap.ker (Matrix.replicateRow (Fin 1) ![(1 : ℝ), 1, -1]).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext i; fin_cases i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hh0 : (![(1 : ℝ), 0, 1]) ≠ 0 := fun h0 ↦ by have := congrFun h0 0; norm_num at this
  have hsub : Function.support (![(1 : ℝ), 0, 1]) ⊆ Function.support (![(1 : ℝ), 1, 2]) := by
    intro i hi; fin_cases i <;> simp_all [Function.mem_support]
  have heq := h.support_minimal hhW hh0 hsub
  have h1 : (1 : Fin 3) ∈ Function.support (![(1 : ℝ), 1, 2]) := by simp [Function.mem_support]
  rw [← heq] at h1
  simp [Function.mem_support] at h1

end Witnesses

end PaperLib.CircuitImbalance
