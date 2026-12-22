module

public import PaperLib.Optimization.Combinatorial.Submodular
public import PaperLib.Probability.Independence.Tuplewise
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import PaperLib.Combinatorics.Hall.CriticalSet

/-!
# Set Distributions, Concave Closure, Pairwise Independent Extension, and Coverage Functions

This module develops the set-distribution polyhedra, continuous set-function extensions, and
weighted coverage functions underlying correlation gap theory on finite ground sets:

* **Expectations and moments**: linear expectation `setExpectation`, unary marginals
  `marginalProb`, and binary co-occurrence weights `pairProb` defined on `Finset E → ℝ` without
  requiring `[DecidableEq E]`, with continuity, monotonicity, and `[DecidableEq E]` sum rewrites.
* **Distribution polytopes**: `marginalDistSet` and `pairwiseIndepDistSet`, linear-order symmetry
  reduction `mem_pairwiseIndepDistSet_iff_lt`, and measure-theoretic characterizations via
  `Pairwise` `ProbabilityTheory.IndepFun` and `ProbabilityTheory.IsTuplewiseIndepFun 2` of
  `memIndicator` under `hθ.toPMF.toMeasure`.
* **Product Bernoulli distribution and geometry**: `indepProdDist`, unconditional normalization and
  marginal identities, nonemptiness criteria `∀ i, x i ∈ Set.Icc 0 1`, convexity, and compactness.
* **Continuous extensions**: `multilinearExt`, `pairwiseIndepExt`, and `concaveClosure`, compact
  attainment (`IsGreatest`), sandwich inequalities, concavity of `concaveClosure f` on $[0, 1]^E$,
  $\{0, 1\}$-indicator agreement, invariance under equivalences and zero-padded embeddings, and
  zero/positivity equivalence for nonnegative monotone submodular set functions.
* **Coverage functions**: `weightedCoverageFn` and `coverageFn`, monotonicity, submodularity, and
  polymatroid rank structure (`IsPolymatroidFn`).

## Main declarations

* `PaperLib.Optimization.setExpectation`, `PaperLib.Optimization.marginalProb`,
  `PaperLib.Optimization.pairProb`
* `PaperLib.Optimization.marginalDistSet`, `PaperLib.Optimization.pairwiseIndepDistSet`,
  `PaperLib.Optimization.memIndicator`,
  `PaperLib.Optimization.mem_pairwiseIndepDistSet_iff_pairwise_indepFun`,
  `PaperLib.Optimization.mem_pairwiseIndepDistSet_iff_isTuplewiseIndepFun_two`
* `PaperLib.Optimization.indepProdDist`, `PaperLib.Optimization.marginalDistSet_nonempty_iff`,
  `PaperLib.Optimization.pairwiseIndepDistSet_nonempty_iff`,
  `PaperLib.Optimization.convex_marginalDistSet`,
  `PaperLib.Optimization.convex_pairwiseIndepDistSet`,
  `PaperLib.Optimization.isCompact_marginalDistSet`,
  `PaperLib.Optimization.isCompact_pairwiseIndepDistSet`
* `PaperLib.Optimization.multilinearExt`, `PaperLib.Optimization.concaveClosure`,
  `PaperLib.Optimization.pairwiseIndepExt`,
  `PaperLib.Optimization.exists_mem_marginalDistSet_isGreatest`,
  `PaperLib.Optimization.exists_mem_pairwiseIndepDistSet_isGreatest`,
  `PaperLib.Optimization.concaveOn_concaveClosure`,
  `PaperLib.Optimization.concaveClosure_comp_equiv`,
  `PaperLib.Optimization.pairwiseIndepExt_comp_equiv`,
  `PaperLib.Optimization.concaveClosure_extend_zero`,
  `PaperLib.Optimization.pairwiseIndepExt_extend_zero`,
  `PaperLib.Optimization.concaveClosure_eq_zero_iff_pairwiseIndepExt_eq_zero`
* `PaperLib.Optimization.weightedCoverageFn`, `PaperLib.Optimization.coverageFn`,
  `PaperLib.Optimization.isPolymatroidFn_weightedCoverageFn`,
  `PaperLib.Optimization.isPolymatroidFn_coverageFn`

## References

* Arjun Ramachandra, Karthik Natarajan, *Counterexample to a conjecture on the pairwise
  independent correlation gap using AI*, arXiv:2606.19663 (2026) (source licensed under CC BY
  4.0).
-/

public section

open scoped BigOperators ENNReal

namespace PaperLib.Optimization

/-! ### Set-distribution expectation and first/second moments -/

section Moments
variable {E : Type*} [Fintype E]

/-- Expectation $\sum_{S \subseteq E} \theta(S) f(S)$ of $f$ against a set weight vector $\theta$.
-/
def setExpectation (f : Finset E → ℝ) (θ : Finset E → ℝ) : ℝ := ∑ S : Finset E, θ S * f S

/-- Definitional formula for `PaperLib.Optimization.setExpectation`. -/
theorem setExpectation_def (f : Finset E → ℝ) (θ : Finset E → ℝ) :
    setExpectation f θ = ∑ S : Finset E, θ S * f S := by rfl

/-- Evaluating `PaperLib.Optimization.setExpectation` on the zero set function yields $0$. -/
@[simp, grind =] theorem setExpectation_zero_left (θ : Finset E → ℝ) : setExpectation 0 θ = 0 := by
  simp [setExpectation_def]

/-- Evaluating `PaperLib.Optimization.setExpectation` against the zero weight vector yields $0$.
-/
@[simp, grind =] theorem setExpectation_zero_right (f : Finset E → ℝ) : setExpectation f 0 = 0 := by
  simp [setExpectation_def]

/-- Expectation of a constant function $S \mapsto c$ against $\theta$ is $(\sum_S \theta(S)) c$. -/
theorem setExpectation_const_left (c : ℝ) (θ : Finset E → ℝ) :
    setExpectation (fun _ ↦ c) θ = (∑ S : Finset E, θ S) * c := by
  rw [setExpectation_def, ← Finset.sum_mul]

/-- Under any probability distribution $\theta$, the expectation of $S \mapsto c$ equals $c$. -/
theorem setExpectation_const_of_isProbDist (c : ℝ) {θ : Finset E → ℝ}
    (hθ : ProbabilityTheory.IsProbDist θ) : setExpectation (fun _ ↦ c) θ = c := by
  rw [setExpectation_const_left, hθ.sum_eq_one, one_mul]

/-- Additivity of `PaperLib.Optimization.setExpectation` in the set-function argument. -/
theorem setExpectation_add_left (f g : Finset E → ℝ) (θ : Finset E → ℝ) :
    setExpectation (fun S ↦ f S + g S) θ = setExpectation f θ + setExpectation g θ := by
  simp only [setExpectation_def, mul_add, Finset.sum_add_distrib]

private lemma setExpectation_add_right (f : Finset E → ℝ) (θ₁ θ₂ : Finset E → ℝ) :
    setExpectation f (θ₁ + θ₂) = setExpectation f θ₁ + setExpectation f θ₂ := by
  simp only [setExpectation_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `PaperLib.Optimization.setExpectation` in the set-function argument.
-/
theorem setExpectation_smul_left (c : ℝ) (f : Finset E → ℝ) (θ : Finset E → ℝ) :
    setExpectation (c • f) θ = c * setExpectation f θ := by
  simp only [setExpectation_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma setExpectation_smul_right (f : Finset E → ℝ) (c : ℝ) (θ : Finset E → ℝ) :
    setExpectation f (c • θ) = c * setExpectation f θ := by
  simp only [setExpectation_def, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Monotonicity of `PaperLib.Optimization.setExpectation` under nonnegative weights
$\theta \ge 0$. -/
theorem setExpectation_mono {f g : Finset E → ℝ} {θ : Finset E → ℝ}
    (hθ : ∀ S, 0 ≤ θ S) (hfg : ∀ S, f S ≤ g S) : setExpectation f θ ≤ setExpectation g θ := by
  exact Finset.sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_left (hfg S) (hθ S)

/-- Nonnegativity of `PaperLib.Optimization.setExpectation` for pointwise nonnegative $\theta$ and
$f$. -/
theorem setExpectation_nonneg {f : Finset E → ℝ} {θ : Finset E → ℝ}
    (hθ : ∀ S, 0 ≤ θ S) (hf : ∀ S, 0 ≤ f S) : 0 ≤ setExpectation f θ := by
  exact Finset.sum_nonneg fun S _ ↦ mul_nonneg (hθ S) (hf S)

/-- Under a probability distribution $\theta$, $f \le M$ pointwise implies `setExpectation f θ ≤ M`.
-/
theorem setExpectation_le_of_forall_le {f : Finset E → ℝ} {θ : Finset E → ℝ} {M : ℝ}
    (hθ : ProbabilityTheory.IsProbDist θ) (hf : ∀ S, f S ≤ M) : setExpectation f θ ≤ M :=
  (setExpectation_mono hθ.nonneg hf).trans_eq (setExpectation_const_of_isProbDist M hθ)

/-- Continuity of the linear functional $\theta \mapsto \mathrm{setExpectation}\,f\,\theta$. -/
theorem continuous_setExpectation (f : Finset E → ℝ) : Continuous (setExpectation f) := by
  rw [show setExpectation f = fun θ ↦ ∑ S : Finset E, θ S * f S from rfl]; fun_prop

/-- Unary marginal weight $\sum_{S : i \in S} \theta(S)$ assigned to $i \in E$ by $\theta$. -/
noncomputable def marginalProb (θ : Finset E → ℝ) (i : E) : ℝ := by
  classical exact ∑ S ∈ Finset.univ.filter (i ∈ ·), θ S

/-- Definitional formula for `PaperLib.Optimization.marginalProb`. -/
theorem marginalProb_def (θ : Finset E → ℝ) (i : E) :
    marginalProb θ i = (by classical exact ∑ S ∈ Finset.univ.filter (i ∈ ·), θ S) := by rfl

/-- Under `[DecidableEq E]`, `marginalProb θ i` equals `∑ S ∈ Finset.univ.filter (i ∈ ·), θ S`. -/
theorem marginalProb_eq_sum_filter [DecidableEq E] (θ : Finset E → ℝ) (i : E) :
    marginalProb θ i = ∑ S ∈ Finset.univ.filter (i ∈ ·), θ S := by
  rw [marginalProb_def]; congr 1; exact Finset.filter_congr_decidable _ _ _

/-- Under `[DecidableEq E]`, `marginalProb θ i` equals `∑ S, if i ∈ S then θ S else 0`. -/
theorem marginalProb_eq_sum_ite [DecidableEq E] (θ : Finset E → ℝ) (i : E) :
    marginalProb θ i = ∑ S : Finset E, if i ∈ S then θ S else 0 := by
  rw [marginalProb_eq_sum_filter, Finset.sum_filter]

private lemma marginalProb_add (θ₁ θ₂ : Finset E → ℝ) (i : E) :
    marginalProb (θ₁ + θ₂) i = marginalProb θ₁ i + marginalProb θ₂ i := by
  classical simp only [marginalProb_eq_sum_filter, Pi.add_apply, Finset.sum_add_distrib]

private lemma marginalProb_smul (c : ℝ) (θ : Finset E → ℝ) (i : E) :
    marginalProb (c • θ) i = c * marginalProb θ i := by
  classical simp only [marginalProb_eq_sum_filter, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- Continuity of $\theta \mapsto \mathrm{marginalProb}\,\theta\,i$ for each $i \in E$. -/
theorem continuous_marginalProb (i : E) : Continuous (fun θ : Finset E → ℝ ↦ marginalProb θ i) := by
  classical simp only [marginalProb_eq_sum_filter]; fun_prop

/-- Pairwise co-occurrence weight $\sum_{S : i \in S \wedge j \in S} \theta(S)$ for $i, j \in E$. -/
noncomputable def pairProb (θ : Finset E → ℝ) (i j : E) : ℝ := by
  classical exact ∑ S ∈ Finset.univ.filter (fun S ↦ i ∈ S ∧ j ∈ S), θ S

/-- Definitional formula for `PaperLib.Optimization.pairProb`. -/
theorem pairProb_def (θ : Finset E → ℝ) (i j : E) :
    pairProb θ i j = (by classical exact ∑ S ∈ Finset.univ.filter (fun S ↦ i ∈ S ∧ j ∈ S), θ S) :=
  by rfl

/-- Under `[DecidableEq E]`, `pairProb θ i j` equals the filtered sum over `{S | i ∈ S ∧ j ∈ S}`. -/
theorem pairProb_eq_sum_filter [DecidableEq E] (θ : Finset E → ℝ) (i j : E) :
    pairProb θ i j = ∑ S ∈ Finset.univ.filter (fun S ↦ i ∈ S ∧ j ∈ S), θ S := by
  rw [pairProb_def]; congr 1; exact Finset.filter_congr_decidable _ _ _

/-- Under `[DecidableEq E]`, `pairProb θ i j` equals `∑ S, if i ∈ S ∧ j ∈ S then θ S else 0`. -/
theorem pairProb_eq_sum_ite [DecidableEq E] (θ : Finset E → ℝ) (i j : E) :
    pairProb θ i j = ∑ S : Finset E, if i ∈ S ∧ j ∈ S then θ S else 0 := by
  rw [pairProb_eq_sum_filter, Finset.sum_filter]

/-- Symmetry of `PaperLib.Optimization.pairProb` in its two element arguments. -/
theorem pairProb_comm (θ : Finset E → ℝ) (i j : E) : pairProb θ i j = pairProb θ j i := by
  classical simp only [pairProb_eq_sum_filter]; congr 1; ext S; simp [and_comm]

/-- Co-occurrence probability of $i \in E$ with itself reduces to `marginalProb θ i`. -/
@[simp, grind =] theorem pairProb_self (θ : Finset E → ℝ) (i : E) :
    pairProb θ i i = marginalProb θ i := by
  classical simp [pairProb_eq_sum_filter, marginalProb_eq_sum_filter]

private lemma pairProb_add (θ₁ θ₂ : Finset E → ℝ) (i j : E) :
    pairProb (θ₁ + θ₂) i j = pairProb θ₁ i j + pairProb θ₂ i j := by
  classical simp only [pairProb_eq_sum_filter, Pi.add_apply, Finset.sum_add_distrib]

private lemma pairProb_smul (c : ℝ) (θ : Finset E → ℝ) (i j : E) :
    pairProb (c • θ) i j = c * pairProb θ i j := by
  classical simp only [pairProb_eq_sum_filter, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- Continuity of $\theta \mapsto \mathrm{pairProb}\,\theta\,i\,j$ for each pair $i, j \in E$. -/
theorem continuous_pairProb (i j : E) : Continuous (fun θ : Finset E → ℝ ↦ pairProb θ i j) := by
  classical simp only [pairProb_eq_sum_filter]; fun_prop

end Moments

/-! ### Marginal and pairwise independent distribution polytopes -/

section DistributionPolytopes

/-- Boolean membership indicator $S \mapsto \mathrm{decide}(i \in S)$ of coordinate $i \in E$. -/
noncomputable def memIndicator {E : Type*} (i : E) (S : Finset E) : Bool := by
  classical exact decide (i ∈ S)

/-- Definitional formula for `PaperLib.Optimization.memIndicator`. -/
theorem memIndicator_def {E : Type*} (i : E) (S : Finset E) :
    memIndicator i S = (by classical exact decide (i ∈ S)) := by rfl

/-- `PaperLib.Optimization.memIndicator i S` evaluates to `true` if and only if $i \in S$. -/
@[simp, grind =] theorem memIndicator_eq_true_iff {E : Type*} {i : E} {S : Finset E} :
    memIndicator i S = true ↔ i ∈ S := by
  rw [memIndicator_def]; classical exact decide_eq_true_iff

@[simp, grind =] theorem memIndicator_eq_false_iff {E : Type*} {i : E} {S : Finset E} :
    memIndicator i S = false ↔ i ∉ S := by
  rw [Bool.eq_false_iff, ne_eq, memIndicator_eq_true_iff]

section FiniteGround
variable {E : Type*} [Fintype E]

/-- Polytope $\mathcal{D}(x)$ of probability distributions on $\mathrm{Finset}\,E$ with unary
marginals $x$. -/
def marginalDistSet (x : E → ℝ) : Set (Finset E → ℝ) :=
  {θ | ProbabilityTheory.IsProbDist θ ∧ ∀ i, marginalProb θ i = x i}

/-- Definitional formula for `PaperLib.Optimization.marginalDistSet`. -/
theorem marginalDistSet_def (x : E → ℝ) :
    marginalDistSet x = {θ | ProbabilityTheory.IsProbDist θ ∧ ∀ i, marginalProb θ i = x i} := by
  rfl

/-- Membership characterization for `PaperLib.Optimization.marginalDistSet`. -/
@[grind =] theorem mem_marginalDistSet_iff {x : E → ℝ} {θ : Finset E → ℝ} :
    θ ∈ marginalDistSet x ↔ ProbabilityTheory.IsProbDist θ ∧ ∀ i, marginalProb θ i = x i := by
  rfl

/-- Polytope $\mathcal{D}_{\mathrm{pw}}(x)$ of distributions in $\mathcal{D}(x)$ with
`pairProb θ i j = x i * x j` for all $i \ne j$. -/
def pairwiseIndepDistSet (x : E → ℝ) : Set (Finset E → ℝ) :=
  {θ | θ ∈ marginalDistSet x ∧ ∀ i j, i ≠ j → pairProb θ i j = x i * x j}

/-- Definitional formula for `PaperLib.Optimization.pairwiseIndepDistSet`. -/
theorem pairwiseIndepDistSet_def (x : E → ℝ) :
    pairwiseIndepDistSet x =
      {θ | θ ∈ marginalDistSet x ∧ ∀ i j, i ≠ j → pairProb θ i j = x i * x j} := by rfl

/-- Membership characterization for `PaperLib.Optimization.pairwiseIndepDistSet`. -/
@[grind =] theorem mem_pairwiseIndepDistSet_iff {x : E → ℝ} {θ : Finset E → ℝ} :
    θ ∈ pairwiseIndepDistSet x ↔
      θ ∈ marginalDistSet x ∧ ∀ i j, i ≠ j → pairProb θ i j = x i * x j := by rfl

/-- Every distribution in `pairwiseIndepDistSet x` belongs to `marginalDistSet x`. -/
theorem pairwiseIndepDistSet_subset_marginalDistSet (x : E → ℝ) :
    pairwiseIndepDistSet x ⊆ marginalDistSet x := by exact fun _ hθ ↦ hθ.1

/-- On a linearly ordered ground set $E$, pairwise factorization reduces to pairs $i < j$. -/
theorem mem_pairwiseIndepDistSet_iff_lt [LinearOrder E] {x : E → ℝ} {θ : Finset E → ℝ} :
    θ ∈ pairwiseIndepDistSet x ↔
      θ ∈ marginalDistSet x ∧ ∀ i j, i < j → pairProb θ i j = x i * x j := by
  rw [mem_pairwiseIndepDistSet_iff]
  refine and_congr_right fun _ ↦ ⟨fun h i j hij ↦ h i j hij.ne, fun h i j hij ↦ ?_⟩
  rcases hij.lt_or_gt with hlt | hgt
  · exact h i j hlt
  · rw [pairProb_comm, h j i hgt, mul_comm]

private lemma marginalProb_mem_Icc_of_isProbDist {θ : Finset E → ℝ}
    (hθ : ProbabilityTheory.IsProbDist θ) (i : E) : marginalProb θ i ∈ Set.Icc 0 1 := by
  classical rw [marginalProb_eq_sum_filter]
  exact ⟨Finset.sum_nonneg fun S _ ↦ hθ.nonneg S,
    (Finset.sum_le_univ_sum_of_nonneg hθ.nonneg).trans_eq hθ.sum_eq_one⟩

private lemma pairProb_nonneg_of_isProbDist {θ : Finset E → ℝ}
    (hθ : ProbabilityTheory.IsProbDist θ) (i j : E) : 0 ≤ pairProb θ i j := by
  classical rw [pairProb_eq_sum_filter]; exact Finset.sum_nonneg fun S _ ↦ hθ.nonneg S

private lemma toMeasure_toPMF_eq_ofReal {θ : Finset E → ℝ}
    (hθ : ProbabilityTheory.IsProbDist θ) (p : Finset E → Prop) [DecidablePred p] :
    hθ.toPMF.toMeasure {S : Finset E | p S} = ENNReal.ofReal (∑ S ∈ Finset.univ.filter p, θ S) := by
  rw [show {S : Finset E | p S} = ↑(Finset.univ.filter p) by ext S; simp,
    PMF.toMeasure_apply_finset]
  simp only [ProbabilityTheory.IsProbDist.toPMF_apply]
  rw [ENNReal.ofReal_sum_of_nonneg fun S _ ↦ hθ.nonneg S]

private lemma toMeasure_memIndicator_singleton {θ : Finset E → ℝ}
    (hθ : ProbabilityTheory.IsProbDist θ) (i : E) (b : Bool) :
    hθ.toPMF.toMeasure (memIndicator i ⁻¹' {b}) =
      ENNReal.ofReal (if b then marginalProb θ i else 1 - marginalProb θ i) := by
  classical
  cases b
  · have htot := Finset.sum_filter_add_sum_filter_not Finset.univ (i ∈ ·) θ
    rw [← marginalProb_eq_sum_filter, hθ.sum_eq_one] at htot
    rw [show memIndicator i ⁻¹' {false} = {S : Finset E | i ∉ S} by ext S; simp,
      toMeasure_toPMF_eq_ofReal hθ, show ∑ S ∈ Finset.univ.filter (i ∉ ·), θ S =
        1 - marginalProb θ i by linarith]; simp
  · rw [show memIndicator i ⁻¹' {true} = {S : Finset E | i ∈ S} by ext S; simp,
      toMeasure_toPMF_eq_ofReal hθ, ← marginalProb_eq_sum_filter]; simp

private lemma toMeasure_memIndicator_inter_singleton {θ : Finset E → ℝ}
    (hθ : ProbabilityTheory.IsProbDist θ) (i j : E) (b₁ b₂ : Bool) :
    hθ.toPMF.toMeasure (memIndicator i ⁻¹' {b₁} ∩ memIndicator j ⁻¹' {b₂}) =
      ENNReal.ofReal (match b₁, b₂ with
        | true, true => pairProb θ i j
        | true, false => marginalProb θ i - pairProb θ i j
        | false, true => marginalProb θ j - pairProb θ i j
        | false, false => 1 - marginalProb θ i - marginalProb θ j + pairProb θ i j) := by
  classical
  have htf : ∑ S ∈ Finset.univ.filter (fun S ↦ i ∈ S ∧ j ∉ S), θ S =
      marginalProb θ i - pairProb θ i j := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (i ∈ ·)) (j ∈ ·) θ
    simp only [Finset.filter_filter] at h
    rw [← pairProb_eq_sum_filter, ← marginalProb_eq_sum_filter] at h; linarith
  have hft : ∑ S ∈ Finset.univ.filter (fun S ↦ i ∉ S ∧ j ∈ S), θ S =
      marginalProb θ j - pairProb θ i j := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (j ∈ ·)) (i ∈ ·) θ
    simp only [Finset.filter_filter] at h
    have hc1 : Finset.univ.filter (fun S : Finset E ↦ j ∈ S ∧ i ∈ S) =
        Finset.univ.filter (fun S ↦ i ∈ S ∧ j ∈ S) := by ext S; simp [and_comm]
    have hc2 : Finset.univ.filter (fun S : Finset E ↦ j ∈ S ∧ i ∉ S) =
        Finset.univ.filter (fun S ↦ i ∉ S ∧ j ∈ S) := by ext S; simp [and_comm]
    rw [hc1, hc2, ← pairProb_eq_sum_filter, ← marginalProb_eq_sum_filter] at h; linarith
  have hff : ∑ S ∈ Finset.univ.filter (fun S ↦ i ∉ S ∧ j ∉ S), θ S =
      1 - marginalProb θ i - marginalProb θ j + pairProb θ i j := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (i ∉ ·)) (j ∈ ·) θ
    have hnot := Finset.sum_filter_add_sum_filter_not Finset.univ (i ∈ ·) θ
    simp only [Finset.filter_filter] at h
    rw [← marginalProb_eq_sum_filter, hθ.sum_eq_one] at hnot; linarith
  cases b₁ <;> cases b₂
  · rw [show memIndicator i ⁻¹' {false} ∩ memIndicator j ⁻¹' {false} =
      {S : Finset E | i ∉ S ∧ j ∉ S} by ext S; simp, toMeasure_toPMF_eq_ofReal hθ, hff]
  · rw [show memIndicator i ⁻¹' {false} ∩ memIndicator j ⁻¹' {true} =
      {S : Finset E | i ∉ S ∧ j ∈ S} by ext S; simp, toMeasure_toPMF_eq_ofReal hθ, hft]
  · rw [show memIndicator i ⁻¹' {true} ∩ memIndicator j ⁻¹' {false} =
      {S : Finset E | i ∈ S ∧ j ∉ S} by ext S; simp, toMeasure_toPMF_eq_ofReal hθ, htf]
  · rw [show memIndicator i ⁻¹' {true} ∩ memIndicator j ⁻¹' {true} =
      {S : Finset E | i ∈ S ∧ j ∈ S} by ext S; simp, toMeasure_toPMF_eq_ofReal hθ,
      ← pairProb_eq_sum_filter]

/-- A probability distribution $\theta$ belongs to `pairwiseIndepDistSet x` iff its marginals match
$x$ and `memIndicator` is pairwise independent under `hθ.toPMF.toMeasure`. -/
theorem mem_pairwiseIndepDistSet_iff_pairwise_indepFun {x : E → ℝ} {θ : Finset E → ℝ}
    (hθ : ProbabilityTheory.IsProbDist θ) :
    θ ∈ pairwiseIndepDistSet x ↔ (∀ i, marginalProb θ i = x i) ∧
      Pairwise (fun i j ↦
        ProbabilityTheory.IndepFun (memIndicator i) (memIndicator j) hθ.toPMF.toMeasure) := by
  simp only [mem_pairwiseIndepDistSet_iff, mem_marginalDistSet_iff, hθ, true_and]
  refine and_congr_right fun hmarg ↦ forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ ?_
  dsimp only; rw [ProbabilityTheory.indepFun_bool_iff_singleton]
  have hmi := marginalProb_mem_Icc_of_isProbDist hθ i
  have hmj := marginalProb_mem_Icc_of_isProbDist hθ j
  refine ⟨fun hp b₁ b₂ ↦ ?_, fun hind ↦ ?_⟩
  · rw [toMeasure_memIndicator_inter_singleton hθ, toMeasure_memIndicator_singleton hθ i,
      toMeasure_memIndicator_singleton hθ j]
    have hnn₁ : 0 ≤ (if b₁ then marginalProb θ i else 1 - marginalProb θ i) := by
      cases b₁ <;> simp <;> linarith [hmi.1, hmi.2]
    rw [← ENNReal.ofReal_mul hnn₁, hp, ← hmarg i, ← hmarg j]
    cases b₁ <;> cases b₂ <;> simp <;> ring_nf
  · have htt := hind true true
    rw [toMeasure_memIndicator_inter_singleton hθ, toMeasure_memIndicator_singleton hθ i,
      toMeasure_memIndicator_singleton hθ j] at htt
    simp only [↓reduceIte] at htt; rw [← ENNReal.ofReal_mul hmi.1] at htt
    have hreal := congrArg ENNReal.toReal htt
    rwa [ENNReal.toReal_ofReal (pairProb_nonneg_of_isProbDist hθ i j),
      ENNReal.toReal_ofReal (mul_nonneg hmi.1 hmj.1), hmarg i, hmarg j] at hreal

/-- A probability distribution $\theta$ belongs to `pairwiseIndepDistSet x` iff its marginals match
$x$ and `memIndicator` satisfies `ProbabilityTheory.IsTuplewiseIndepFun 2` under
`hθ.toPMF.toMeasure`. -/
theorem mem_pairwiseIndepDistSet_iff_isTuplewiseIndepFun_two {x : E → ℝ} {θ : Finset E → ℝ}
    (hθ : ProbabilityTheory.IsProbDist θ) :
    θ ∈ pairwiseIndepDistSet x ↔ (∀ i, marginalProb θ i = x i) ∧
      ProbabilityTheory.IsTuplewiseIndepFun 2 memIndicator hθ.toPMF.toMeasure := by
  rw [mem_pairwiseIndepDistSet_iff_pairwise_indepFun hθ,
    ProbabilityTheory.isTuplewiseIndepFun_two_iff]

end FiniteGround
end DistributionPolytopes

/-! ### Product Bernoulli distribution, nonemptiness, convexity, and compactness -/

section ProductAndGeometry
variable {E : Type*} [Fintype E]

/-- Product Bernoulli distribution $\theta^{\mathrm{ind}}_x(S) = (\prod_{i \in S} x_i)
(\prod_{i \in S^c} (1 - x_i))$ on $\mathrm{Finset}\,E$. -/
noncomputable def indepProdDist (x : E → ℝ) (S : Finset E) : ℝ := by
  classical exact (∏ i ∈ S, x i) * ∏ i ∈ Sᶜ, (1 - x i)

/-- Definitional formula for `PaperLib.Optimization.indepProdDist`. -/
theorem indepProdDist_def (x : E → ℝ) (S : Finset E) :
    indepProdDist x S = (by classical exact (∏ i ∈ S, x i) * ∏ i ∈ Sᶜ, (1 - x i)) := by rfl

private lemma indepProdDist_eq_mul_compl [DecidableEq E] (x : E → ℝ) (S : Finset E) :
    indepProdDist x S = (∏ i ∈ S, x i) * ∏ i ∈ Sᶜ, (1 - x i) := by
  dsimp only [indepProdDist]
  obtain rfl : Classical.decEq E = ‹DecidableEq E› := Subsingleton.elim _ _; rfl

/-- Under `[DecidableEq E]`, `indepProdDist x S` factors as
$\prod_{i \in E} (\text{if } i \in S \text{ then } x_i \text{ else } 1 - x_i)$. -/
theorem indepProdDist_eq_prod [DecidableEq E] (x : E → ℝ) (S : Finset E) :
    indepProdDist x S = ∏ i : E, if i ∈ S then x i else 1 - x i := by
  rw [indepProdDist_eq_mul_compl, Finset.prod_ite,
    show Finset.univ.filter (· ∈ S) = S by ext i; simp,
    show Finset.univ.filter (· ∉ S) = Sᶜ by ext i; simp]

private lemma sum_indepProdDist_filter_subset [DecidableEq E] (x : E → ℝ) (A : Finset E) :
    ∑ S ∈ Finset.univ.filter (A ⊆ ·), indepProdDist x S = ∏ i ∈ A, x i := by
  have hprod : ∏ i ∈ Aᶜ, (x i + (1 - x i)) = 1 := Finset.prod_eq_one fun _ _ ↦ by ring
  rw [Finset.prod_add] at hprod
  calc
    ∑ S ∈ Finset.univ.filter (A ⊆ ·), indepProdDist x S
        = ∑ T ∈ Aᶜ.powerset, (∏ i ∈ A, x i) * ((∏ i ∈ T, x i) * ∏ i ∈ Aᶜ \ T, (1 - x i)) := by
          refine Finset.sum_bij' (fun S _ ↦ S \ A) (fun T _ ↦ A ∪ T) ?_ (fun _ _ ↦ by simp) ?_ ?_ ?_
          · intro S _; rw [Finset.mem_powerset]; intro i hi
            exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
          · exact fun S hS ↦ Finset.union_sdiff_of_subset (Finset.mem_filter.mp hS).2
          · exact fun T hT ↦ Finset.union_sdiff_cancel_left (Finset.disjoint_left.mpr
              fun i hiA hiT ↦ Finset.mem_compl.mp (Finset.mem_powerset.mp hT hiT) hiA)
          · intro S hS
            have hAS : A ⊆ S := (Finset.mem_filter.mp hS).2
            have hcompl : Aᶜ \ (S \ A) = Sᶜ := by
              ext i; by_cases hiA : i ∈ A
              · simp [hiA, hAS hiA]
              · simp [hiA]
            rw [indepProdDist_eq_mul_compl, ← mul_assoc,
              ← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hAS, hcompl]
    _ = (∏ i ∈ A, x i) * ∑ T ∈ Aᶜ.powerset, (∏ i ∈ T, x i) * ∏ i ∈ Aᶜ \ T, (1 - x i) := by
          rw [Finset.mul_sum]
    _ = ∏ i ∈ A, x i := by rw [hprod, mul_one]

/-- For every $x : E \to \mathbb{R}$, `indepProdDist x` sums to $1$ over `Finset E`. -/
theorem sum_indepProdDist_eq_one (x : E → ℝ) : ∑ S : Finset E, indepProdDist x S = 1 := by
  classical simpa using sum_indepProdDist_filter_subset x ∅

/-- When $x \in [0, 1]^E$, `indepProdDist x` is a probability distribution on `Finset E`. -/
theorem isProbDist_indepProdDist {x : E → ℝ} (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    ProbabilityTheory.IsProbDist (indepProdDist x) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun S ↦ ?_, sum_indepProdDist_eq_one x⟩
  classical rw [indepProdDist_eq_mul_compl]
  exact mul_nonneg (Finset.prod_nonneg fun i _ ↦ (hx i).1)
    (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hx i).2)

/-- For every $x : E \to \mathbb{R}$ and $i \in E$, `marginalProb (indepProdDist x) i = x i`. -/
theorem marginalProb_indepProdDist (x : E → ℝ) (i : E) :
    marginalProb (indepProdDist x) i = x i := by
  classical rw [marginalProb_eq_sum_filter,
    show Finset.univ.filter (i ∈ ·) = Finset.univ.filter (({i} : Finset E) ⊆ ·) by ext S; simp,
    sum_indepProdDist_filter_subset, Finset.prod_singleton]

/-- For every $x : E \to \mathbb{R}$ and $i \ne j$, `pairProb (indepProdDist x) i j = x i * x j`. -/
theorem pairProb_indepProdDist_of_ne (x : E → ℝ) {i j : E} (hij : i ≠ j) :
    pairProb (indepProdDist x) i j = x i * x j := by
  classical rw [pairProb_eq_sum_filter, show Finset.univ.filter (fun S ↦ i ∈ S ∧ j ∈ S) =
    Finset.univ.filter (({i, j} : Finset E) ⊆ ·) by ext S; simp [Finset.insert_subset_iff],
    sum_indepProdDist_filter_subset, Finset.prod_pair hij]

/-- When $x \in [0, 1]^E$, `indepProdDist x` belongs to `marginalDistSet x`. -/
theorem indepProdDist_mem_marginalDistSet {x : E → ℝ} (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    indepProdDist x ∈ marginalDistSet x := by
  exact ⟨isProbDist_indepProdDist hx, marginalProb_indepProdDist x⟩

/-- When $x \in [0, 1]^E$, `indepProdDist x` belongs to `pairwiseIndepDistSet x`. -/
theorem indepProdDist_mem_pairwiseIndepDistSet {x : E → ℝ} (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    indepProdDist x ∈ pairwiseIndepDistSet x := by
  exact ⟨indepProdDist_mem_marginalDistSet hx, fun _ _ hij ↦ pairProb_indepProdDist_of_ne x hij⟩

/-- `marginalDistSet x` is nonempty if and only if $x \in [0, 1]^E$. -/
theorem marginalDistSet_nonempty_iff {x : E → ℝ} :
    (marginalDistSet x).Nonempty ↔ ∀ i, x i ∈ Set.Icc 0 1 := by
  exact ⟨fun ⟨_, hθ, hmarg⟩ i ↦ hmarg i ▸ marginalProb_mem_Icc_of_isProbDist hθ i,
    fun hx ↦ ⟨indepProdDist x, indepProdDist_mem_marginalDistSet hx⟩⟩

/-- `pairwiseIndepDistSet x` is nonempty if and only if $x \in [0, 1]^E$. -/
theorem pairwiseIndepDistSet_nonempty_iff {x : E → ℝ} :
    (pairwiseIndepDistSet x).Nonempty ↔ ∀ i, x i ∈ Set.Icc 0 1 := by
  exact ⟨fun h ↦ marginalDistSet_nonempty_iff.mp
      (h.mono (pairwiseIndepDistSet_subset_marginalDistSet x)),
    fun hx ↦ ⟨indepProdDist x, indepProdDist_mem_pairwiseIndepDistSet hx⟩⟩

private lemma convex_setOf_isProbDist {X : Type*} [Fintype X] :
    Convex ℝ {p : X → ℝ | ProbabilityTheory.IsProbDist p} := by
  rw [show {p : X → ℝ | ProbabilityTheory.IsProbDist p} =
    Set.range (fun t : Convexity.StdSimplex ℝ X ↦ (t.weights : X → ℝ)) from
      Set.ext fun _ ↦ ProbabilityTheory.isProbDist_iff_mem_stdSimplex]
  exact Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ X

private lemma isCompact_setOf_isProbDist {X : Type*} [Fintype X] :
    IsCompact {p : X → ℝ | ProbabilityTheory.IsProbDist p} := by
  rw [show {p : X → ℝ | ProbabilityTheory.IsProbDist p} =
    Set.range (fun t : Convexity.StdSimplex ℝ X ↦ (t.weights : X → ℝ)) from
      Set.ext fun _ ↦ ProbabilityTheory.isProbDist_iff_mem_stdSimplex]
  exact isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ X).continuous

/-- For every $x : E \to \mathbb{R}$, `marginalDistSet x` is convex. -/
theorem convex_marginalDistSet (x : E → ℝ) : Convex ℝ (marginalDistSet x) := by
  intro θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab
  refine ⟨convex_setOf_isProbDist hθ₁.1 hθ₂.1 ha hb hab, fun i ↦ ?_⟩
  rw [marginalProb_add, marginalProb_smul, marginalProb_smul, hθ₁.2 i, hθ₂.2 i]
  linear_combination x i * hab

/-- For every $x : E \to \mathbb{R}$, `pairwiseIndepDistSet x` is convex. -/
theorem convex_pairwiseIndepDistSet (x : E → ℝ) : Convex ℝ (pairwiseIndepDistSet x) := by
  intro θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab
  refine ⟨convex_marginalDistSet x hθ₁.1 hθ₂.1 ha hb hab, fun i j hij ↦ ?_⟩
  rw [pairProb_add, pairProb_smul, pairProb_smul, hθ₁.2 i j hij, hθ₂.2 i j hij]
  linear_combination x i * x j * hab

/-- For every $x : E \to \mathbb{R}$, `marginalDistSet x` is compact. -/
theorem isCompact_marginalDistSet (x : E → ℝ) : IsCompact (marginalDistSet x) := by
  have hclosed : IsClosed {θ : Finset E → ℝ | ∀ i, marginalProb θ i = x i} := by
    rw [show {θ : Finset E → ℝ | ∀ i, marginalProb θ i = x i} =
      ⋂ i : E, {θ : Finset E → ℝ | marginalProb θ i = x i} by ext; simp]
    exact isClosed_iInter fun i ↦ isClosed_eq (continuous_marginalProb i) continuous_const
  exact isCompact_setOf_isProbDist.of_isClosed_subset
    (isCompact_setOf_isProbDist.isClosed.inter hclosed) fun _ hθ ↦ hθ.1

/-- For every $x : E \to \mathbb{R}$, `pairwiseIndepDistSet x` is compact. -/
theorem isCompact_pairwiseIndepDistSet (x : E → ℝ) : IsCompact (pairwiseIndepDistSet x) := by
  have hclosed : IsClosed {θ : Finset E → ℝ | ∀ i j, i ≠ j → pairProb θ i j = x i * x j} := by
    rw [show {θ : Finset E → ℝ | ∀ i j, i ≠ j → pairProb θ i j = x i * x j} =
      ⋂ (i : E) (j : E), {θ : Finset E → ℝ | i ≠ j → pairProb θ i j = x i * x j} by ext; simp]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
    by_cases hij : i = j
    · simp [hij]
    · simpa [hij] using isClosed_eq (continuous_pairProb i j) continuous_const
  exact (isCompact_marginalDistSet x).of_isClosed_subset
    ((isCompact_marginalDistSet x).isClosed.inter hclosed) fun _ hθ ↦ hθ.1

end ProductAndGeometry

/-! ### Multilinear, pairwise independent, and concave-closure extensions -/

section Extensions

section FixedGround
private lemma indicator_mem_Icc {E : Type*} [DecidableEq E] (S : Finset E) (i : E) :
    (if i ∈ S then (1 : ℝ) else 0) ∈ Set.Icc 0 1 := by split_ifs <;> simp

variable {E : Type*} [Fintype E]

/-- The **multilinear extension** $F(x) = \mathbb{E}_{S \sim \theta^{\mathrm{ind}}_x}[f(S)]$. -/
noncomputable def multilinearExt (f : Finset E → ℝ) (x : E → ℝ) : ℝ :=
  setExpectation f (indepProdDist x)

/-- Definitional formula for `PaperLib.Optimization.multilinearExt`. -/
theorem multilinearExt_def (f : Finset E → ℝ) (x : E → ℝ) :
    multilinearExt f x = setExpectation f (indepProdDist x) := by rfl

/-- The **concave closure** $f^+(x) = \sup_{\theta \in \mathcal{D}(x)} \mathbb{E}_\theta[f(S)]$. -/
noncomputable def concaveClosure (f : Finset E → ℝ) (x : E → ℝ) : ℝ :=
  sSup (setExpectation f '' marginalDistSet x)

/-- Definitional formula for `PaperLib.Optimization.concaveClosure`. -/
theorem concaveClosure_def (f : Finset E → ℝ) (x : E → ℝ) :
    concaveClosure f x = sSup (setExpectation f '' marginalDistSet x) := by rfl

/-- The **pairwise independent extension** $f^{\mathrm{pw}}(x) =
\sup_{\theta \in \mathcal{D}_{\mathrm{pw}}(x)} \mathbb{E}_\theta[f(S)]$. -/
noncomputable def pairwiseIndepExt (f : Finset E → ℝ) (x : E → ℝ) : ℝ :=
  sSup (setExpectation f '' pairwiseIndepDistSet x)

/-- Definitional formula for `PaperLib.Optimization.pairwiseIndepExt`. -/
theorem pairwiseIndepExt_def (f : Finset E → ℝ) (x : E → ℝ) :
    pairwiseIndepExt f x = sSup (setExpectation f '' pairwiseIndepDistSet x) := by rfl

private lemma exists_mem_isGreatest_sSup_image {S : Set (Finset E → ℝ)} (hK : IsCompact S)
    (hne : S.Nonempty) (f : Finset E → ℝ) :
    ∃ θ ∈ S, IsGreatest (setExpectation f '' S) (setExpectation f θ) ∧
      setExpectation f θ = sSup (setExpectation f '' S) := by
  have himg : IsCompact (setExpectation f '' S) := hK.image (continuous_setExpectation f)
  obtain ⟨θ, hθ, heq⟩ := himg.sSup_mem (hne.image (setExpectation f))
  exact ⟨θ, hθ, ⟨Set.mem_image_of_mem _ hθ, heq ▸ fun _ hy ↦ le_csSup himg.bddAbove hy⟩, heq⟩

/-- For $x \in [0, 1]^E$, `concaveClosure f x` is attained on `marginalDistSet x`. -/
theorem exists_mem_marginalDistSet_isGreatest (f : Finset E → ℝ) {x : E → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    ∃ θ ∈ marginalDistSet x,
      IsGreatest (setExpectation f '' marginalDistSet x) (setExpectation f θ) ∧
        setExpectation f θ = concaveClosure f x :=
  exists_mem_isGreatest_sSup_image (isCompact_marginalDistSet x)
    (marginalDistSet_nonempty_iff.mpr hx) f

/-- For $x \in [0, 1]^E$, `pairwiseIndepExt f x` is attained on `pairwiseIndepDistSet x`. -/
theorem exists_mem_pairwiseIndepDistSet_isGreatest (f : Finset E → ℝ) {x : E → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    ∃ θ ∈ pairwiseIndepDistSet x,
      IsGreatest (setExpectation f '' pairwiseIndepDistSet x) (setExpectation f θ) ∧
        setExpectation f θ = pairwiseIndepExt f x :=
  exists_mem_isGreatest_sSup_image (isCompact_pairwiseIndepDistSet x)
    (pairwiseIndepDistSet_nonempty_iff.mpr hx) f

/-- Every $\theta \in \mathrm{marginalDistSet}\,x$ satisfies
`setExpectation f θ ≤ concaveClosure f x`. -/
theorem le_concaveClosure_of_mem_marginalDistSet (f : Finset E → ℝ) {x : E → ℝ}
    {θ : Finset E → ℝ} (hθ : θ ∈ marginalDistSet x) : setExpectation f θ ≤ concaveClosure f x :=
  le_csSup ((isCompact_marginalDistSet x).image (continuous_setExpectation f)).bddAbove
    (Set.mem_image_of_mem _ hθ)

/-- For $x \in [0, 1]^E$, `concaveClosure f x ≤ c` iff `setExpectation f θ ≤ c` for all
$\theta \in \mathrm{marginalDistSet}\,x$. -/
theorem concaveClosure_le_iff {f : Finset E → ℝ} {x : E → ℝ} {c : ℝ} (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    concaveClosure f x ≤ c ↔ ∀ θ ∈ marginalDistSet x, setExpectation f θ ≤ c := by
  rw [concaveClosure_def,
    csSup_le_iff ((isCompact_marginalDistSet x).image (continuous_setExpectation f)).bddAbove
      ((marginalDistSet_nonempty_iff.mpr hx).image _), Set.forall_mem_image]

/-- Optimality criterion for `concaveClosure f x` at $\theta \in \mathrm{marginalDistSet}\,x$. -/
theorem concaveClosure_eq_of_mem_of_forall_le {f : Finset E → ℝ} {x : E → ℝ} {θ : Finset E → ℝ}
    (hθ : θ ∈ marginalDistSet x)
    (hle : ∀ θ' ∈ marginalDistSet x, setExpectation f θ' ≤ setExpectation f θ) :
    concaveClosure f x = setExpectation f θ :=
  le_antisymm ((concaveClosure_le_iff (marginalDistSet_nonempty_iff.mp ⟨θ, hθ⟩)).mpr hle)
    (le_concaveClosure_of_mem_marginalDistSet f hθ)

/-- Every $\theta \in \mathrm{pairwiseIndepDistSet}\,x$ satisfies
`setExpectation f θ ≤ pairwiseIndepExt f x`. -/
theorem le_pairwiseIndepExt_of_mem_pairwiseIndepDistSet (f : Finset E → ℝ) {x : E → ℝ}
    {θ : Finset E → ℝ} (hθ : θ ∈ pairwiseIndepDistSet x) :
    setExpectation f θ ≤ pairwiseIndepExt f x :=
  le_csSup ((isCompact_pairwiseIndepDistSet x).image (continuous_setExpectation f)).bddAbove
    (Set.mem_image_of_mem _ hθ)

/-- For $x \in [0, 1]^E$, `pairwiseIndepExt f x ≤ c` iff `setExpectation f θ ≤ c` for all
$\theta \in \mathrm{pairwiseIndepDistSet}\,x$. -/
theorem pairwiseIndepExt_le_iff {f : Finset E → ℝ} {x : E → ℝ} {c : ℝ}
    (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    pairwiseIndepExt f x ≤ c ↔ ∀ θ ∈ pairwiseIndepDistSet x, setExpectation f θ ≤ c := by
  rw [pairwiseIndepExt_def,
    csSup_le_iff ((isCompact_pairwiseIndepDistSet x).image (continuous_setExpectation f)).bddAbove
      ((pairwiseIndepDistSet_nonempty_iff.mpr hx).image _), Set.forall_mem_image]

/-- Optimality criterion for `pairwiseIndepExt f x` at $\theta \in
\mathrm{pairwiseIndepDistSet}\,x$. -/
theorem pairwiseIndepExt_eq_of_mem_of_forall_le {f : Finset E → ℝ} {x : E → ℝ}
    {θ : Finset E → ℝ} (hθ : θ ∈ pairwiseIndepDistSet x)
    (hle : ∀ θ' ∈ pairwiseIndepDistSet x, setExpectation f θ' ≤ setExpectation f θ) :
    pairwiseIndepExt f x = setExpectation f θ :=
  le_antisymm ((pairwiseIndepExt_le_iff (pairwiseIndepDistSet_nonempty_iff.mp ⟨θ, hθ⟩)).mpr hle)
    (le_pairwiseIndepExt_of_mem_pairwiseIndepDistSet f hθ)

/-- For $x \in [0, 1]^E$, `multilinearExt f x ≤ pairwiseIndepExt f x`. -/
theorem multilinearExt_le_pairwiseIndepExt (f : Finset E → ℝ) {x : E → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc 0 1) : multilinearExt f x ≤ pairwiseIndepExt f x :=
  le_pairwiseIndepExt_of_mem_pairwiseIndepDistSet f (indepProdDist_mem_pairwiseIndepDistSet hx)

/-- For $x \in [0, 1]^E$, `pairwiseIndepExt f x ≤ concaveClosure f x`. -/
theorem pairwiseIndepExt_le_concaveClosure (f : Finset E → ℝ) {x : E → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc 0 1) : pairwiseIndepExt f x ≤ concaveClosure f x :=
  (pairwiseIndepExt_le_iff hx).mpr fun _ hθ ↦
    le_concaveClosure_of_mem_marginalDistSet f (pairwiseIndepDistSet_subset_marginalDistSet x hθ)

/-- Nonnegativity of `multilinearExt f x` for nonnegative $f$ and $x \in [0, 1]^E$. -/
theorem multilinearExt_nonneg {f : Finset E → ℝ} {x : E → ℝ} (hf : ∀ S, 0 ≤ f S)
    (hx : ∀ i, x i ∈ Set.Icc 0 1) : 0 ≤ multilinearExt f x :=
  setExpectation_nonneg (isProbDist_indepProdDist hx).nonneg hf

/-- Nonnegativity of `pairwiseIndepExt f x` for nonnegative $f$ and $x \in [0, 1]^E$. -/
theorem pairwiseIndepExt_nonneg {f : Finset E → ℝ} {x : E → ℝ} (hf : ∀ S, 0 ≤ f S)
    (hx : ∀ i, x i ∈ Set.Icc 0 1) : 0 ≤ pairwiseIndepExt f x :=
  (multilinearExt_nonneg hf hx).trans (multilinearExt_le_pairwiseIndepExt f hx)

/-- Nonnegativity of `concaveClosure f x` for nonnegative $f$ and $x \in [0, 1]^E$. -/
theorem concaveClosure_nonneg {f : Finset E → ℝ} {x : E → ℝ} (hf : ∀ S, 0 ≤ f S)
    (hx : ∀ i, x i ∈ Set.Icc 0 1) : 0 ≤ concaveClosure f x :=
  (pairwiseIndepExt_nonneg hf hx).trans (pairwiseIndepExt_le_concaveClosure f hx)

/-- `multilinearExt` of a constant function $S \mapsto c$ equals $c$ for every $x : E \to
\mathbb{R}$. -/
theorem multilinearExt_const (c : ℝ) (x : E → ℝ) : multilinearExt (fun _ ↦ c) x = c := by
  rw [multilinearExt_def, setExpectation_const_left, sum_indepProdDist_eq_one, one_mul]

/-- For $x \in [0, 1]^E$, `concaveClosure` of $S \mapsto c$ equals $c$. -/
theorem concaveClosure_const (c : ℝ) {x : E → ℝ} (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    concaveClosure (fun _ ↦ c) x = c := by
  rw [concaveClosure_eq_of_mem_of_forall_le (indepProdDist_mem_marginalDistSet hx)]
  · exact setExpectation_const_of_isProbDist c (isProbDist_indepProdDist hx)
  · intro _ hθ'; rw [setExpectation_const_of_isProbDist c hθ'.1,
      setExpectation_const_of_isProbDist c (isProbDist_indepProdDist hx)]

/-- For $x \in [0, 1]^E$, `pairwiseIndepExt` of $S \mapsto c$ equals $c$. -/
theorem pairwiseIndepExt_const (c : ℝ) {x : E → ℝ} (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    pairwiseIndepExt (fun _ ↦ c) x = c := by
  rw [pairwiseIndepExt_eq_of_mem_of_forall_le (indepProdDist_mem_pairwiseIndepDistSet hx)]
  · exact setExpectation_const_of_isProbDist c (isProbDist_indepProdDist hx)
  · intro _ hθ'; rw [setExpectation_const_of_isProbDist c hθ'.1.1,
      setExpectation_const_of_isProbDist c (isProbDist_indepProdDist hx)]

/-- Positive homogeneity of `concaveClosure` in $f$ for $0 \le c$ and $x \in [0, 1]^E$. -/
theorem concaveClosure_smul_nonneg {c : ℝ} (hc : 0 ≤ c) (f : Finset E → ℝ) {x : E → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc 0 1) : concaveClosure (c • f) x = c * concaveClosure f x := by
  obtain ⟨θ, hθ, hmax, heq⟩ := exists_mem_marginalDistSet_isGreatest f hx
  rw [concaveClosure_eq_of_mem_of_forall_le hθ, setExpectation_smul_left, heq]
  intro θ' hθ'; rw [setExpectation_smul_left, setExpectation_smul_left]
  exact mul_le_mul_of_nonneg_left (hmax.2 (Set.mem_image_of_mem _ hθ')) hc

/-- Positive homogeneity of `pairwiseIndepExt` in $f$ for $0 \le c$ and $x \in [0, 1]^E$. -/
theorem pairwiseIndepExt_smul_nonneg {c : ℝ} (hc : 0 ≤ c) (f : Finset E → ℝ) {x : E → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc 0 1) : pairwiseIndepExt (c • f) x = c * pairwiseIndepExt f x := by
  obtain ⟨θ, hθ, hmax, heq⟩ := exists_mem_pairwiseIndepDistSet_isGreatest f hx
  rw [pairwiseIndepExt_eq_of_mem_of_forall_le hθ, setExpectation_smul_left, heq]
  intro θ' hθ'; rw [setExpectation_smul_left, setExpectation_smul_left]
  exact mul_le_mul_of_nonneg_left (hmax.2 (Set.mem_image_of_mem _ hθ')) hc

/-- Subadditivity of `concaveClosure` in the set function on $[0, 1]^E$. -/
theorem concaveClosure_add_le (f g : Finset E → ℝ) {x : E → ℝ} (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    concaveClosure (fun S ↦ f S + g S) x ≤ concaveClosure f x + concaveClosure g x := by
  rw [concaveClosure_le_iff hx]; intro θ hθ; rw [setExpectation_add_left]
  exact add_le_add (le_concaveClosure_of_mem_marginalDistSet f hθ)
    (le_concaveClosure_of_mem_marginalDistSet g hθ)

/-- For every $f : \mathrm{Finset}\,E \to \mathbb{R}$, `concaveClosure f` is concave on
$[0, 1]^E$. -/
theorem concaveOn_concaveClosure (f : Finset E → ℝ) :
    ConcaveOn ℝ {x : E → ℝ | ∀ i, x i ∈ Set.Icc 0 1} (concaveClosure f) := by
  refine ⟨fun x hx y hy a b ha hb hab i ↦ (convex_Icc (0 : ℝ) 1) (hx i) (hy i) ha hb hab,
    fun x hx y hy a b ha hb hab ↦ ?_⟩
  obtain ⟨θ₁, hθ₁, _, heq₁⟩ := exists_mem_marginalDistSet_isGreatest f hx
  obtain ⟨θ₂, hθ₂, _, heq₂⟩ := exists_mem_marginalDistSet_isGreatest f hy
  have hθ_mem : a • θ₁ + b • θ₂ ∈ marginalDistSet (a • x + b • y) := by
    refine ⟨convex_setOf_isProbDist hθ₁.1 hθ₂.1 ha hb hab, fun i ↦ ?_⟩
    rw [marginalProb_add, marginalProb_smul, marginalProb_smul, hθ₁.2 i, hθ₂.2 i]; rfl
  calc
    a • concaveClosure f x + b • concaveClosure f y
        = setExpectation f (a • θ₁ + b • θ₂) := by
          rw [setExpectation_add_right, setExpectation_smul_right, setExpectation_smul_right,
            heq₁, heq₂, smul_eq_mul, smul_eq_mul]
    _ ≤ concaveClosure f (a • x + b • y) := le_concaveClosure_of_mem_marginalDistSet f hθ_mem

private lemma apply_eq_zero_of_mem_marginalDistSet_indicator [DecidableEq E] {S T : Finset E}
    {θ : Finset E → ℝ} (hθ : θ ∈ marginalDistSet (fun i ↦ if i ∈ S then (1 : ℝ) else 0))
    (hTS : T ≠ S) : θ T = 0 := by
  have hdiff : (∃ i ∈ T, i ∉ S) ∨ (∃ i ∈ S, i ∉ T) := by
    by_contra! h; exact hTS (Finset.Subset.antisymm h.1 h.2)
  rcases hdiff with ⟨i, hiT, hiS⟩ | ⟨i, hiS, hiT⟩
  · have hmarg := hθ.2 i; simp only [hiS, ↓reduceIte, marginalProb_eq_sum_filter] at hmarg
    exact le_antisymm ((Finset.single_le_sum (fun U _ ↦ hθ.1.nonneg U)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hiT⟩)).trans_eq hmarg) (hθ.1.nonneg T)
  · have hmarg := hθ.2 i; simp only [hiS, ↓reduceIte, marginalProb_eq_sum_filter] at hmarg
    have htot := Finset.sum_filter_add_sum_filter_not Finset.univ (i ∈ ·) θ
    rw [hmarg, hθ.1.sum_eq_one] at htot
    exact le_antisymm ((Finset.single_le_sum (fun U _ ↦ hθ.1.nonneg U)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hiT⟩)).trans_eq (by linarith)) (hθ.1.nonneg T)

private lemma setExpectation_eq_of_mem_marginalDistSet_indicator [DecidableEq E]
    (f : Finset E → ℝ) {S : Finset E} {θ : Finset E → ℝ}
    (hθ : θ ∈ marginalDistSet (fun i ↦ if i ∈ S then (1 : ℝ) else 0)) :
    setExpectation f θ = f S := by
  have hθS : θ S = 1 := by
    have hsum := hθ.1.sum_eq_one
    rwa [← Finset.add_sum_erase Finset.univ θ (Finset.mem_univ S),
      Finset.sum_eq_zero fun T hT ↦ apply_eq_zero_of_mem_marginalDistSet_indicator hθ
        (Finset.ne_of_mem_erase hT), add_zero] at hsum
  rw [setExpectation_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ S),
    Finset.sum_eq_zero fun T hT ↦ by
      rw [apply_eq_zero_of_mem_marginalDistSet_indicator hθ (Finset.ne_of_mem_erase hT), zero_mul],
    add_zero, hθS, one_mul]

/-- Evaluating `multilinearExt f` at the $\{0, 1\}$-indicator of $S \subseteq E$ yields $f(S)$. -/
theorem multilinearExt_indicator [DecidableEq E] (f : Finset E → ℝ) (S : Finset E) :
    multilinearExt f (fun i ↦ if i ∈ S then (1 : ℝ) else 0) = f S :=
  setExpectation_eq_of_mem_marginalDistSet_indicator f
    (indepProdDist_mem_marginalDistSet (indicator_mem_Icc S))

/-- Evaluating `concaveClosure f` at the $\{0, 1\}$-indicator of $S \subseteq E$ yields $f(S)$. -/
theorem concaveClosure_indicator [DecidableEq E] (f : Finset E → ℝ) (S : Finset E) :
    concaveClosure f (fun i ↦ if i ∈ S then (1 : ℝ) else 0) = f S :=
  le_antisymm ((concaveClosure_le_iff (indicator_mem_Icc S)).mpr fun _ hθ ↦
    (setExpectation_eq_of_mem_marginalDistSet_indicator f hθ).le)
    ((multilinearExt_indicator f S).symm.trans_le
      ((multilinearExt_le_pairwiseIndepExt f (indicator_mem_Icc S)).trans
        (pairwiseIndepExt_le_concaveClosure f (indicator_mem_Icc S))))

/-- Evaluating `pairwiseIndepExt f` at the $\{0, 1\}$-indicator of $S \subseteq E$ yields $f(S)$. -/
theorem pairwiseIndepExt_indicator [DecidableEq E] (f : Finset E → ℝ) (S : Finset E) :
    pairwiseIndepExt f (fun i ↦ if i ∈ S then (1 : ℝ) else 0) = f S :=
  le_antisymm ((pairwiseIndepExt_le_concaveClosure f (indicator_mem_Icc S)).trans_eq
    (concaveClosure_indicator f S))
    ((multilinearExt_indicator f S).symm.trans_le
      (multilinearExt_le_pairwiseIndepExt f (indicator_mem_Icc S)))

/-- For nonnegative monotone submodular $f$ and $x \in [0, 1]^E$,
`concaveClosure f x = 0 ↔ pairwiseIndepExt f x = 0`. -/
theorem concaveClosure_eq_zero_iff_pairwiseIndepExt_eq_zero [DecidableEq E] {f : Finset E → ℝ}
    {x : E → ℝ} (hf_nn : ∀ S, 0 ≤ f S) (hf_mono : Monotone f) (hf_sub : TauCeti.IsSubmodular f)
    (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    concaveClosure f x = 0 ↔ pairwiseIndepExt f x = 0 := by
  refine ⟨fun h0 ↦ le_antisymm
      ((pairwiseIndepExt_le_concaveClosure f hx).trans_eq h0) (pairwiseIndepExt_nonneg hf_nn hx),
    fun h0 ↦ le_antisymm ((concaveClosure_le_iff hx).mpr fun θ hθ ↦ ?_)
      (concaveClosure_nonneg hf_nn hx)⟩
  have hmult0 : multilinearExt f x = 0 :=
    le_antisymm ((multilinearExt_le_pairwiseIndepExt f hx).trans_eq h0)
      (multilinearExt_nonneg hf_nn hx)
  have hf_empty : f ∅ = 0 := le_antisymm
    ((setExpectation_const_of_isProbDist (f ∅) (isProbDist_indepProdDist hx)).symm.trans_le
      ((setExpectation_mono (isProbDist_indepProdDist hx).nonneg
        fun S ↦ hf_mono (Finset.empty_subset S)).trans_eq hmult0)) (hf_nn ∅)
  have hpoly : IsPolymatroidFn f := isPolymatroidFn_iff.mpr ⟨hf_empty, hf_mono, hf_sub⟩
  have hsingle : ∀ i : E, x i * f {i} = 0 := fun i ↦ by
    refine le_antisymm ?_ (mul_nonneg (hx i).1 (hf_nn {i}))
    calc
      x i * f {i} = (∑ S : Finset E, if i ∈ S then indepProdDist x S else 0) * f {i} := by
            rw [← marginalProb_eq_sum_ite, marginalProb_indepProdDist]
      _ = ∑ S : Finset E, (if i ∈ S then indepProdDist x S * f {i} else 0) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
      _ ≤ ∑ S : Finset E, indepProdDist x S * f S := Finset.sum_le_sum fun S _ ↦ by
            split_ifs with hiS
            · exact mul_le_mul_of_nonneg_left (hf_mono (Finset.singleton_subset_iff.mpr hiS))
                ((isProbDist_indepProdDist hx).nonneg S)
            · exact mul_nonneg ((isProbDist_indepProdDist hx).nonneg S) (hf_nn S)
      _ = 0 := hmult0
  calc
    setExpectation f θ ≤ ∑ S : Finset E, θ S * ∑ i ∈ S, f {i} :=
          setExpectation_mono hθ.1.nonneg hpoly.le_sum_singleton
    _ = ∑ S : Finset E, ∑ i : E, (if i ∈ S then θ S else 0) * f {i} :=
          Finset.sum_congr rfl fun S _ ↦ by
            have hflt : S = Finset.univ.filter (· ∈ S) := by ext i; simp
            nth_rw 1 [Finset.mul_sum, hflt, Finset.sum_filter]
            exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    _ = ∑ i : E, (∑ S : Finset E, if i ∈ S then θ S else 0) * f {i} := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ i : E, x i * f {i} := Finset.sum_congr rfl fun i _ ↦ by
          rw [← marginalProb_eq_sum_ite, hθ.2 i]
    _ = 0 := Finset.sum_eq_zero fun i _ ↦ hsingle i

/-- For nonnegative monotone submodular $f$ and $x \in [0, 1]^E$,
`0 < concaveClosure f x ↔ 0 < pairwiseIndepExt f x`. -/
theorem concaveClosure_pos_iff_pairwiseIndepExt_pos [DecidableEq E] {f : Finset E → ℝ} {x : E → ℝ}
    (hf_nn : ∀ S, 0 ≤ f S) (hf_mono : Monotone f) (hf_sub : TauCeti.IsSubmodular f)
    (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    0 < concaveClosure f x ↔ 0 < pairwiseIndepExt f x := by
  have h1 : 0 < concaveClosure f x ↔ concaveClosure f x ≠ 0 :=
    ⟨ne_of_gt, fun hne ↦ lt_of_le_of_ne (concaveClosure_nonneg hf_nn hx) hne.symm⟩
  have h2 : 0 < pairwiseIndepExt f x ↔ pairwiseIndepExt f x ≠ 0 :=
    ⟨ne_of_gt, fun hne ↦ lt_of_le_of_ne (pairwiseIndepExt_nonneg hf_nn hx) hne.symm⟩
  rw [h1, h2]
  exact (concaveClosure_eq_zero_iff_pairwiseIndepExt_eq_zero hf_nn hf_mono hf_sub hx).not

end FixedGround

/-! ### Equivalence transport and zero-padding extension across ground sets -/

section GroundEquiv
variable {E E' : Type*} [Fintype E] [Fintype E'] (e : E ≃ E')

private lemma marginalProb_comp_finsetCongr (θ : Finset E' → ℝ) (i : E) :
    marginalProb (θ ∘ Equiv.finsetCongr e) i = marginalProb θ (e i) := by
  classical rw [marginalProb_eq_sum_filter, marginalProb_eq_sum_filter]
  refine Finset.sum_bij (fun S _ ↦ Equiv.finsetCongr e S) ?_
    (fun _ _ _ _ h ↦ (Equiv.finsetCongr e).injective h) ?_ (fun _ _ ↦ rfl)
  · intro S hS; simpa [Equiv.finsetCongr_apply, Finset.mem_map_equiv] using hS
  · intro S' hS'
    refine ⟨(Equiv.finsetCongr e).symm S', ?_, (Equiv.finsetCongr e).apply_symm_apply S'⟩
    simpa [Equiv.finsetCongr_symm, Equiv.finsetCongr_apply, Finset.mem_map_equiv] using hS'

private lemma pairProb_comp_finsetCongr (θ : Finset E' → ℝ) (i j : E) :
    pairProb (θ ∘ Equiv.finsetCongr e) i j = pairProb θ (e i) (e j) := by
  classical rw [pairProb_eq_sum_filter, pairProb_eq_sum_filter]
  refine Finset.sum_bij (fun S _ ↦ Equiv.finsetCongr e S) ?_
    (fun _ _ _ _ h ↦ (Equiv.finsetCongr e).injective h) ?_ (fun _ _ ↦ rfl)
  · intro S hS; simpa [Equiv.finsetCongr_apply, Finset.mem_map_equiv] using hS
  · intro S' hS'
    refine ⟨(Equiv.finsetCongr e).symm S', ?_, (Equiv.finsetCongr e).apply_symm_apply S'⟩
    simpa [Equiv.finsetCongr_symm, Equiv.finsetCongr_apply, Finset.mem_map_equiv] using hS'

private lemma setExpectation_comp_finsetCongr (f : Finset E' → ℝ) (θ : Finset E' → ℝ) :
    setExpectation (fun S ↦ f (S.map e.toEmbedding)) (θ ∘ Equiv.finsetCongr e) =
      setExpectation f θ := by
  simp only [setExpectation_def, Function.comp_apply, ← Equiv.finsetCongr_apply]
  exact Equiv.sum_comp (Equiv.finsetCongr e) fun S' ↦ θ S' * f S'

private lemma comp_finsetCongr_mem_marginalDistSet_iff {x : E' → ℝ} {θ : Finset E' → ℝ} :
    θ ∘ Equiv.finsetCongr e ∈ marginalDistSet (x ∘ e) ↔ θ ∈ marginalDistSet x := by
  simp only [mem_marginalDistSet_iff, ProbabilityTheory.isProbDist_comp_equiv_iff,
    marginalProb_comp_finsetCongr, Function.comp_apply]
  exact and_congr_right fun _ ↦ ⟨fun h i' ↦ by simpa using h (e.symm i'), fun h i ↦ h (e i)⟩

private lemma comp_finsetCongr_mem_pairwiseIndepDistSet_iff {x : E' → ℝ} {θ : Finset E' → ℝ} :
    θ ∘ Equiv.finsetCongr e ∈ pairwiseIndepDistSet (x ∘ e) ↔ θ ∈ pairwiseIndepDistSet x := by
  simp only [mem_pairwiseIndepDistSet_iff, comp_finsetCongr_mem_marginalDistSet_iff,
    pairProb_comp_finsetCongr, Function.comp_apply]
  refine and_congr_right fun _ ↦ ⟨fun h i' j' hij' ↦ ?_,
    fun h i j hij ↦ h (e i) (e j) (e.injective.ne hij)⟩
  simpa [e.apply_symm_apply] using h (e.symm i') (e.symm j') (e.symm.injective.ne hij')

private lemma image_setExpectation_comp_finsetCongr {P : Set (Finset E → ℝ)}
    {P' : Set (Finset E' → ℝ)} (hP : ∀ θ : Finset E' → ℝ, θ ∘ Equiv.finsetCongr e ∈ P ↔ θ ∈ P')
    (f : Finset E' → ℝ) :
    setExpectation (fun S ↦ f (S.map e.toEmbedding)) '' P = setExpectation f '' P' := by
  ext v; simp only [Set.mem_image]
  refine ⟨fun ⟨θ₀, hθ₀, hv⟩ ↦ ?_, fun ⟨θ, hθ, hv⟩ ↦
    ⟨θ ∘ Equiv.finsetCongr e, (hP θ).mpr hθ, (setExpectation_comp_finsetCongr e f θ).trans hv⟩⟩
  let θ : Finset E' → ℝ := θ₀ ∘ (Equiv.finsetCongr e).symm
  have hθ₀_eq : θ ∘ Equiv.finsetCongr e = θ₀ :=
    funext fun S ↦ congrArg θ₀ ((Equiv.finsetCongr e).symm_apply_apply S)
  rw [← hθ₀_eq] at hθ₀ hv
  exact ⟨θ, (hP θ).mp hθ₀, (setExpectation_comp_finsetCongr e f θ).symm.trans hv⟩

/-- Invariance of `concaveClosure` under reindexing along an equivalence $e : E \simeq E'$. -/
theorem concaveClosure_comp_equiv (f : Finset E' → ℝ) (x : E' → ℝ) :
    concaveClosure (fun S ↦ f (S.map e.toEmbedding)) (x ∘ e) = concaveClosure f x :=
  congrArg sSup
    (image_setExpectation_comp_finsetCongr e (fun _ ↦ comp_finsetCongr_mem_marginalDistSet_iff e) f)

/-- Invariance of `pairwiseIndepExt` under reindexing along an equivalence $e : E \simeq E'$. -/
theorem pairwiseIndepExt_comp_equiv (f : Finset E' → ℝ) (x : E' → ℝ) :
    pairwiseIndepExt (fun S ↦ f (S.map e.toEmbedding)) (x ∘ e) = pairwiseIndepExt f x :=
  congrArg sSup (image_setExpectation_comp_finsetCongr e
    (fun _ ↦ comp_finsetCongr_mem_pairwiseIndepDistSet_iff e) f)

end GroundEquiv

section GroundEmbed

private noncomputable def pushDist {E E' : Type*} (e : E ↪ E') (θ : Finset E → ℝ) :
    Finset E' → ℝ := Function.extend (Finset.map e) θ 0

private lemma pushDist_map {E E' : Type*} (e : E ↪ E') (θ : Finset E → ℝ) (S : Finset E) :
    pushDist e θ (S.map e) = θ S := (Finset.map_injective e).extend_apply θ 0 S

private lemma pushDist_of_notMem_range {E E' : Type*} (e : E ↪ E') (θ : Finset E → ℝ)
    {S' : Finset E'} (hS' : S' ∉ Set.range (Finset.map e)) : pushDist e θ S' = 0 :=
  Function.extend_apply' θ (0 : Finset E' → ℝ) S' hS'

private lemma mem_range_finsetMap_iff {E E' : Type*} (e : E ↪ E') (S' : Finset E') :
    S' ∈ Set.range (Finset.map e) ↔ (S' : Set E') ⊆ Set.range e := by
  refine ⟨?_, fun hsub ↦ ⟨S'.preimage e e.injective.injOn, ?_⟩⟩
  · rintro ⟨S, rfl⟩ y hy; rw [Finset.coe_map] at hy; exact Set.image_subset_range e S hy
  · ext y; simp only [Finset.mem_map, Finset.mem_preimage]
    exact ⟨fun ⟨_, hi, hiy⟩ ↦ hiy ▸ hi, fun hy ↦ let ⟨i, hi⟩ := hsub hy; ⟨i, hi ▸ hy, hi⟩⟩

private lemma extend_zero_mem_Icc {E E' : Type*} (e : E ↪ E') {x : E → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc 0 1) (j : E') : Function.extend e x 0 j ∈ Set.Icc 0 1 := by
  classical
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hj; rw [e.injective.extend_apply]; exact hx i
  · rw [Function.extend_apply' _ _ _ hj, Pi.zero_apply]; exact ⟨le_rfl, zero_le_one⟩

private lemma marginalProb_pushDist_of_notMem_range {E E' : Type*} [Fintype E']
    (e : E ↪ E') (θ : Finset E → ℝ) {j : E'} (hj : j ∉ Set.range e) :
    marginalProb (pushDist e θ) j = 0 := by
  classical
  rw [marginalProb_eq_sum_filter]
  exact Finset.sum_eq_zero fun S' hS' ↦ pushDist_of_notMem_range e θ fun hmem ↦
    hj ((mem_range_finsetMap_iff e S').mp hmem (Finset.mem_filter.mp hS').2)

private lemma pairProb_pushDist_of_notMem_range_left {E E' : Type*} [Fintype E']
    (e : E ↪ E') (θ : Finset E → ℝ) {j₁ : E'} (hj₁ : j₁ ∉ Set.range e) (j₂ : E') :
    pairProb (pushDist e θ) j₁ j₂ = 0 := by
  classical
  rw [pairProb_eq_sum_filter]
  exact Finset.sum_eq_zero fun S' hS' ↦ pushDist_of_notMem_range e θ fun hmem ↦
    hj₁ ((mem_range_finsetMap_iff e S').mp hmem (Finset.mem_filter.mp hS').2.1)

private lemma eq_pushDist_of_mem_marginalDistSet_extend {E E' : Type*} [Fintype E']
    (e : E ↪ E') {x : E → ℝ} {θ' : Finset E' → ℝ}
    (hθ' : θ' ∈ marginalDistSet (Function.extend e x 0)) :
    θ' = pushDist e (fun S ↦ θ' (S.map e)) := by
  ext S'; classical
  by_cases hmem : S' ∈ Set.range (Finset.map e)
  · obtain ⟨S, rfl⟩ := hmem; rw [pushDist_map]
  · rw [pushDist_of_notMem_range e _ hmem]
    have hnot_sub : ¬ ((S' : Set E') ⊆ Set.range e) := mt (mem_range_finsetMap_iff e S').mpr hmem
    rw [Set.not_subset] at hnot_sub; obtain ⟨j, hjS', hjr⟩ := hnot_sub
    have hmarg := hθ'.2 j
    rw [Function.extend_apply' _ _ _ hjr, Pi.zero_apply, marginalProb_eq_sum_filter] at hmarg
    exact le_antisymm ((Finset.single_le_sum (fun T' _ ↦ hθ'.1.nonneg T')
      (Finset.mem_filter.mpr ⟨Finset.mem_univ S', hjS'⟩)).trans_eq hmarg) (hθ'.1.nonneg S')

variable {E E' : Type*} [Fintype E] [Fintype E'] (e : E ↪ E')

private lemma sum_comp_pushDist (θ : Finset E → ℝ) (g : Finset E' → ℝ) :
    ∑ S' : Finset E', pushDist e θ S' * g S' = ∑ S : Finset E, θ S * g (S.map e) := by
  classical
  have hsub : ∑ S' : Finset E', pushDist e θ S' * g S' =
      ∑ S' ∈ Finset.univ.image (Finset.map e), pushDist e θ S' * g S' := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun S' _ hnot ↦ ?_).symm
    rw [pushDist_of_notMem_range e θ (fun ⟨S, hS⟩ ↦
      hnot (Finset.mem_image.mpr ⟨S, Finset.mem_univ S, hS⟩)), zero_mul]
  rw [hsub, Finset.sum_image (Finset.map_injective e).injOn]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [pushDist_map]

private lemma marginalProb_pushDist_apply (θ : Finset E → ℝ) (i : E) :
    marginalProb (pushDist e θ) (e i) = marginalProb θ i := by
  classical
  rw [marginalProb_eq_sum_ite, marginalProb_eq_sum_ite,
    show (∑ S' : Finset E', if e i ∈ S' then pushDist e θ S' else 0) =
      ∑ S' : Finset E', pushDist e θ S' * (if e i ∈ S' then 1 else 0) from
        Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring,
    sum_comp_pushDist]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

private lemma pairProb_pushDist_apply (θ : Finset E → ℝ) (i j : E) :
    pairProb (pushDist e θ) (e i) (e j) = pairProb θ i j := by
  classical
  rw [pairProb_eq_sum_ite, pairProb_eq_sum_ite,
    show (∑ S' : Finset E', if e i ∈ S' ∧ e j ∈ S' then pushDist e θ S' else 0) =
      ∑ S' : Finset E', pushDist e θ S' * (if e i ∈ S' ∧ e j ∈ S' then 1 else 0) from
        Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring,
    sum_comp_pushDist]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

private lemma pushDist_mem_marginalDistSet {x : E → ℝ} {θ : Finset E → ℝ}
    (hθ : θ ∈ marginalDistSet x) : pushDist e θ ∈ marginalDistSet (Function.extend e x 0) := by
  refine ⟨ProbabilityTheory.isProbDist_iff.mpr ⟨fun S' ↦ ?_, ?_⟩, fun j ↦ ?_⟩
  · classical
    by_cases hmem : S' ∈ Set.range (Finset.map e)
    · obtain ⟨S, rfl⟩ := hmem; rw [pushDist_map]; exact hθ.1.nonneg S
    · rw [pushDist_of_notMem_range e θ hmem]
  · simpa [hθ.1.sum_eq_one] using sum_comp_pushDist e θ (fun _ ↦ 1)
  · classical
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj; rw [marginalProb_pushDist_apply, e.injective.extend_apply, hθ.2 i]
    · rw [marginalProb_pushDist_of_notMem_range e θ hj, Function.extend_apply' _ _ _ hj,
        Pi.zero_apply]

private lemma pushDist_mem_pairwiseIndepDistSet {x : E → ℝ} {θ : Finset E → ℝ}
    (hθ : θ ∈ pairwiseIndepDistSet x) :
    pushDist e θ ∈ pairwiseIndepDistSet (Function.extend e x 0) := by
  refine ⟨pushDist_mem_marginalDistSet e hθ.1, fun j₁ j₂ hj12 ↦ ?_⟩
  classical
  by_cases hj₁ : j₁ ∈ Set.range e
  · by_cases hj₂ : j₂ ∈ Set.range e
    · obtain ⟨i₁, rfl⟩ := hj₁; obtain ⟨i₂, rfl⟩ := hj₂
      rw [pairProb_pushDist_apply, e.injective.extend_apply, e.injective.extend_apply,
        hθ.2 i₁ i₂ fun h ↦ hj12 (congrArg e h)]
    · rw [pairProb_comm, pairProb_pushDist_of_notMem_range_left e θ hj₂,
        Function.extend_apply' _ _ _ hj₂, Pi.zero_apply, mul_zero]
  · rw [pairProb_pushDist_of_notMem_range_left e θ hj₁, Function.extend_apply' _ _ _ hj₁,
      Pi.zero_apply, zero_mul]

private lemma pullDist_mem_marginalDistSet {x : E → ℝ} {θ' : Finset E' → ℝ}
    (hθ' : θ' ∈ marginalDistSet (Function.extend e x 0)) :
    (fun S ↦ θ' (S.map e)) ∈ marginalDistSet x := by
  have heq := eq_pushDist_of_mem_marginalDistSet_extend e hθ'
  refine ⟨ProbabilityTheory.isProbDist_iff.mpr ⟨fun S ↦ hθ'.1.nonneg (S.map e), ?_⟩, fun i ↦ ?_⟩
  · have hsum := sum_comp_pushDist e (fun S ↦ θ' (S.map e)) (fun _ ↦ 1)
    rw [← heq] at hsum; simp only [mul_one] at hsum
    exact hsum.symm.trans hθ'.1.sum_eq_one
  · have hm := hθ'.2 (e i)
    rwa [heq, marginalProb_pushDist_apply, e.injective.extend_apply] at hm

private lemma pullDist_mem_pairwiseIndepDistSet {x : E → ℝ} {θ' : Finset E' → ℝ}
    (hθ' : θ' ∈ pairwiseIndepDistSet (Function.extend e x 0)) :
    (fun S ↦ θ' (S.map e)) ∈ pairwiseIndepDistSet x := by
  have heq := eq_pushDist_of_mem_marginalDistSet_extend e hθ'.1
  refine ⟨pullDist_mem_marginalDistSet e hθ'.1, fun i₁ i₂ hi12 ↦ ?_⟩
  have hp := hθ'.2 (e i₁) (e i₂) (e.injective.ne hi12)
  rwa [heq, pairProb_pushDist_apply, e.injective.extend_apply, e.injective.extend_apply] at hp

private lemma setExpectation_preimage_pushDist (f : Finset E → ℝ) (θ : Finset E → ℝ) :
    setExpectation (fun S' ↦ f (S'.preimage e e.injective.injOn)) (pushDist e θ) =
      setExpectation f θ := by
  rw [setExpectation_def, sum_comp_pushDist, setExpectation_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hpre : (S.map e).preimage e e.injective.injOn = S := by ext i; simp
  rw [hpre]

/-- Zero-padding $x \in [0, 1]^E$ along $e : E \hookrightarrow E'$ via `Function.extend e x 0` and
pulling $f$ back via `Finset.preimage` preserves `concaveClosure`. -/
theorem concaveClosure_extend_zero (f : Finset E → ℝ) {x : E → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    concaveClosure (fun S' ↦ f (S'.preimage e e.injective.injOn)) (Function.extend e x 0) =
      concaveClosure f x := by
  refine le_antisymm ((concaveClosure_le_iff (extend_zero_mem_Icc e hx)).mpr fun θ' hθ' ↦ ?_)
    ((concaveClosure_le_iff hx).mpr fun θ hθ ↦ ?_)
  · rw [eq_pushDist_of_mem_marginalDistSet_extend e hθ', setExpectation_preimage_pushDist]
    exact le_concaveClosure_of_mem_marginalDistSet f (pullDist_mem_marginalDistSet e hθ')
  · rw [← setExpectation_preimage_pushDist e f θ]
    exact le_concaveClosure_of_mem_marginalDistSet _ (pushDist_mem_marginalDistSet e hθ)

/-- Zero-padding $x \in [0, 1]^E$ along $e : E \hookrightarrow E'$ via `Function.extend e x 0` and
pulling $f$ back via `Finset.preimage` preserves `pairwiseIndepExt`. -/
theorem pairwiseIndepExt_extend_zero (f : Finset E → ℝ) {x : E → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    pairwiseIndepExt (fun S' ↦ f (S'.preimage e e.injective.injOn)) (Function.extend e x 0) =
      pairwiseIndepExt f x := by
  refine le_antisymm ((pairwiseIndepExt_le_iff (extend_zero_mem_Icc e hx)).mpr fun θ' hθ' ↦ ?_)
    ((pairwiseIndepExt_le_iff hx).mpr fun θ hθ ↦ ?_)
  · rw [eq_pushDist_of_mem_marginalDistSet_extend e hθ'.1, setExpectation_preimage_pushDist]
    exact le_pairwiseIndepExt_of_mem_pairwiseIndepDistSet f
      (pullDist_mem_pairwiseIndepDistSet e hθ')
  · rw [← setExpectation_preimage_pushDist e f θ]
    exact le_pairwiseIndepExt_of_mem_pairwiseIndepDistSet _
      (pushDist_mem_pairwiseIndepDistSet e hθ)

end GroundEmbed
end Extensions

/-! ### Weighted and unweighted coverage functions -/

section Coverage
variable {E U : Type*} [DecidableEq U]

/-- Weighted coverage function $f(S) = \sum_{u \in \bigcup_{i \in S} C_i} w(u)$. -/
def weightedCoverageFn (w : U → ℝ) (cover : E → Finset U) (S : Finset E) : ℝ :=
  ∑ u ∈ S.biUnion cover, w u

/-- Definitional formula for `PaperLib.Optimization.weightedCoverageFn`. -/
theorem weightedCoverageFn_def (w : U → ℝ) (cover : E → Finset U) (S : Finset E) :
    weightedCoverageFn w cover S = ∑ u ∈ S.biUnion cover, w u := by rfl

/-- Unweighted coverage function $f(S) = |\bigcup_{i \in S} C_i|$ cast to $\mathbb{R}$. -/
def coverageFn (cover : E → Finset U) (S : Finset E) : ℝ := ((S.biUnion cover).card : ℝ)

/-- Definitional formula for `PaperLib.Optimization.coverageFn`. -/
theorem coverageFn_def (cover : E → Finset U) (S : Finset E) :
    coverageFn cover S = ((S.biUnion cover).card : ℝ) := by rfl

/-- Evaluating `PaperLib.Optimization.weightedCoverageFn` at the empty set yields $0$. -/
@[simp, grind =] theorem weightedCoverageFn_empty (w : U → ℝ) (cover : E → Finset U) :
    weightedCoverageFn w cover ∅ = 0 := by simp [weightedCoverageFn_def]

/-- Evaluating `PaperLib.Optimization.coverageFn` at the empty set yields $0$. -/
@[simp, grind =] theorem coverageFn_empty (cover : E → Finset U) :
    coverageFn cover ∅ = 0 := by simp [coverageFn_def]

/-- `coverageFn cover` coincides with `weightedCoverageFn 1 cover` for unit weights. -/
theorem coverageFn_eq_weightedCoverageFn_one (cover : E → Finset U) :
    coverageFn cover = weightedCoverageFn 1 cover := by
  ext S; simp [coverageFn_def, weightedCoverageFn_def]

/-- Nonnegativity of `weightedCoverageFn w cover S` for nonnegative universe weights $w \ge 0$. -/
theorem weightedCoverageFn_nonneg {w : U → ℝ} (hw : ∀ u, 0 ≤ w u) (cover : E → Finset U)
    (S : Finset E) : 0 ≤ weightedCoverageFn w cover S :=
  Finset.sum_nonneg fun u _ ↦ hw u

/-- Nonnegativity of `coverageFn cover S` for every $S \subseteq E$. -/
theorem coverageFn_nonneg (cover : E → Finset U) (S : Finset E) : 0 ≤ coverageFn cover S :=
  Nat.cast_nonneg _

/-- Monotonicity of `weightedCoverageFn w cover` under nonnegative universe weights $w \ge 0$. -/
theorem monotone_weightedCoverageFn {w : U → ℝ} (hw : ∀ u, 0 ≤ w u) (cover : E → Finset U) :
    Monotone (weightedCoverageFn w cover) :=
  fun _ _ hST ↦ Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.biUnion_subset_biUnion_of_subset_left cover hST) fun u _ _ ↦ hw u

/-- Monotonicity of `coverageFn cover` with respect to subset inclusion. -/
theorem monotone_coverageFn (cover : E → Finset U) : Monotone (coverageFn cover) := by
  rw [coverageFn_eq_weightedCoverageFn_one]
  exact monotone_weightedCoverageFn (fun _ ↦ zero_le_one) cover

/-- Submodularity of `weightedCoverageFn w cover` under nonnegative universe weights $w \ge 0$. -/
theorem isSubmodular_weightedCoverageFn [DecidableEq E] {w : U → ℝ} (hw : ∀ u, 0 ≤ w u)
    (cover : E → Finset U) : TauCeti.IsSubmodular (weightedCoverageFn w cover) := by
  rw [TauCeti.isSubmodular_def]; intro A B
  calc
    weightedCoverageFn w cover (A ⊔ B) + weightedCoverageFn w cover (A ⊓ B)
        = ∑ u ∈ A.biUnion cover ∪ B.biUnion cover, w u + ∑ u ∈ (A ∩ B).biUnion cover, w u := by
          simp only [weightedCoverageFn_def, Finset.union_biUnion]
    _ ≤ ∑ u ∈ A.biUnion cover ∪ B.biUnion cover, w u +
          ∑ u ∈ A.biUnion cover ∩ B.biUnion cover, w u :=
          add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.biUnion_inter_subset cover A B) fun u _ _ ↦ hw u)
    _ = weightedCoverageFn w cover A + weightedCoverageFn w cover B := by
          rw [Finset.sum_union_inter, weightedCoverageFn_def, weightedCoverageFn_def]

/-- Submodularity of `coverageFn cover` on `Finset E`. -/
theorem isSubmodular_coverageFn [DecidableEq E] (cover : E → Finset U) :
    TauCeti.IsSubmodular (coverageFn cover) := by
  rw [coverageFn_eq_weightedCoverageFn_one]
  exact isSubmodular_weightedCoverageFn (fun _ ↦ zero_le_one) cover

/-- For nonnegative weights $w \ge 0$, `weightedCoverageFn w cover` satisfies `IsPolymatroidFn`. -/
theorem isPolymatroidFn_weightedCoverageFn [DecidableEq E] {w : U → ℝ} (hw : ∀ u, 0 ≤ w u)
    (cover : E → Finset U) : IsPolymatroidFn (weightedCoverageFn w cover) :=
  isPolymatroidFn_iff.mpr ⟨weightedCoverageFn_empty w cover,
    monotone_weightedCoverageFn hw cover, isSubmodular_weightedCoverageFn hw cover⟩

/-- For any family `cover : E → Finset U`, `coverageFn cover` satisfies `IsPolymatroidFn`. -/
theorem isPolymatroidFn_coverageFn [DecidableEq E] (cover : E → Finset U) :
    IsPolymatroidFn (coverageFn cover) :=
  isPolymatroidFn_iff.mpr ⟨coverageFn_empty cover, monotone_coverageFn cover,
    isSubmodular_coverageFn cover⟩

/-- On a finite universe `[Fintype U]`, `coverageFn cover S ≤ Fintype.card U`. -/
theorem coverageFn_le_card_univ [Fintype U] (cover : E → Finset U) (S : Finset E) :
    coverageFn cover S ≤ Fintype.card U :=
  Nat.cast_le.mpr (Finset.card_le_univ (S.biUnion cover))

end Coverage

end PaperLib.Optimization

end
