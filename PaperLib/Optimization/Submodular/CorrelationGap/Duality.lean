module

public import PaperLib.Optimization.Submodular.CorrelationGap.Basic

import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Modular and Quadratic Upper-Envelope Linear-Programming Duality

This module establishes unconditional strong linear-programming duality (valid across all of
$[0, 1]^E$, including boundary marginals lacking strict interior Slater points) for
`PaperLib.Optimization.concaveClosure` and `PaperLib.Optimization.pairwiseIndepExt`:

* **Modular upper envelopes and concave-closure duality**: `modularEnvelope`,
  `IsConcaveClosureDualFeasible`, `concaveClosureDualObj`, Fubini identity
  `setExpectation_modularEnvelope`, complementary slackness, weak and zero-gap LP duality, and
  strong LP duality (`exists_isConcaveClosureDualFeasible_eq`, `isLeast_concaveClosure`,
  `sInf_concaveClosureDualObj_eq`).
* **Quadratic upper envelopes and pairwise-independent duality**: `quadEnvelope`,
  `IsPairwiseIndepDualFeasible`, `pairwiseIndepDualObj`, Fubini moment identity
  `setExpectation_quadEnvelope`, complementary slackness, weak and zero-gap LP duality, and strong
  LP duality (`exists_isPairwiseIndepDualFeasible_eq`, `isLeast_pairwiseIndepExt`,
  `sInf_pairwiseIndepDualObj_eq`).
* **Two-element OR benchmark and witnesses**: positive and negative `Fin 2` witnesses for both dual
  feasibility predicates and primal–dual certification that $f(S) = \min(1, |S|)$ at
  $x = (1/2, 1/2)$ satisfies `concaveClosure f x = 1` and `pairwiseIndepExt f x = 3 / 4`.

## Main declarations

* `PaperLib.Optimization.modularEnvelope`, `PaperLib.Optimization.IsConcaveClosureDualFeasible`,
  `PaperLib.Optimization.concaveClosureDualObj`,
  `PaperLib.Optimization.setExpectation_modularEnvelope`,
  `PaperLib.Optimization.setExpectation_le_concaveClosureDualObj`,
  `PaperLib.Optimization.concaveClosure_le_of_isConcaveClosureDualFeasible`,
  `PaperLib.Optimization.concaveClosure_eq_of_mem_of_isConcaveClosureDualFeasible`,
  `PaperLib.Optimization.exists_isConcaveClosureDualFeasible_eq`,
  `PaperLib.Optimization.isLeast_concaveClosure`,
  `PaperLib.Optimization.sInf_concaveClosureDualObj_eq`
* `PaperLib.Optimization.quadEnvelope`, `PaperLib.Optimization.IsPairwiseIndepDualFeasible`,
  `PaperLib.Optimization.pairwiseIndepDualObj`,
  `PaperLib.Optimization.setExpectation_quadEnvelope`,
  `PaperLib.Optimization.setExpectation_le_pairwiseIndepDualObj`,
  `PaperLib.Optimization.pairwiseIndepExt_le_of_isPairwiseIndepDualFeasible`,
  `PaperLib.Optimization.pairwiseIndepExt_eq_of_mem_of_isPairwiseIndepDualFeasible`,
  `PaperLib.Optimization.exists_isPairwiseIndepDualFeasible_eq`,
  `PaperLib.Optimization.isLeast_pairwiseIndepExt`,
  `PaperLib.Optimization.sInf_pairwiseIndepDualObj_eq`
* `PaperLib.Optimization.exists_isConcaveClosureDualFeasible_fin2`,
  `PaperLib.Optimization.exists_not_isConcaveClosureDualFeasible_fin2`,
  `PaperLib.Optimization.exists_isPairwiseIndepDualFeasible_fin2`,
  `PaperLib.Optimization.exists_not_isPairwiseIndepDualFeasible_fin2`,
  `PaperLib.Optimization.concaveClosure_and_pairwiseIndepExt_or_fin2`

## References

* Arjun Ramachandra, Karthik Natarajan, *Counterexample to a conjecture on the pairwise
  independent correlation gap using AI*, arXiv:2606.19663 (2026) (source licensed under CC BY
  4.0).
-/

public section

open scoped BigOperators Matrix

namespace PaperLib.Optimization

/-! ### Modular upper envelopes and concave-closure LP duality -/

section ModularEnvelope

section AnyGround
variable {E : Type*}

/-- Affine-modular set function $M_{\lambda_0, \lambda_1}(S) = \lambda_0 + \sum_{i \in S}
\lambda_1(i)$ on `Finset E`. -/
def modularEnvelope (lam0 : ℝ) (lam1 : E → ℝ) (S : Finset E) : ℝ :=
  lam0 + ∑ i ∈ S, lam1 i

/-- Definitional formula for `PaperLib.Optimization.modularEnvelope`. -/
theorem modularEnvelope_def (lam0 : ℝ) (lam1 : E → ℝ) (S : Finset E) :
    modularEnvelope lam0 lam1 S = lam0 + ∑ i ∈ S, lam1 i := by rfl

/-- Evaluating `PaperLib.Optimization.modularEnvelope` at the empty set yields `lam0`. -/
@[simp, grind =] theorem modularEnvelope_empty (lam0 : ℝ) (lam1 : E → ℝ) :
    modularEnvelope lam0 lam1 ∅ = lam0 := by
  simp [modularEnvelope_def]

/-- Evaluating `PaperLib.Optimization.modularEnvelope` at a singleton `{i}` yields
`lam0 + lam1 i`. -/
@[simp, grind =] theorem modularEnvelope_singleton (lam0 : ℝ) (lam1 : E → ℝ) (i : E) :
    modularEnvelope lam0 lam1 {i} = lam0 + lam1 i := by
  simp [modularEnvelope_def]

/-- Dual feasibility predicate for `PaperLib.Optimization.concaveClosure`: the affine-modular
envelope `modularEnvelope lam0 lam1` pointwise majorizes `f` on `Finset E`. -/
def IsConcaveClosureDualFeasible (f : Finset E → ℝ) (lam0 : ℝ) (lam1 : E → ℝ) : Prop :=
  ∀ S : Finset E, f S ≤ modularEnvelope lam0 lam1 S

/-- Definitional formula for `PaperLib.Optimization.IsConcaveClosureDualFeasible`. -/
theorem isConcaveClosureDualFeasible_def (f : Finset E → ℝ) (lam0 : ℝ) (lam1 : E → ℝ) :
    IsConcaveClosureDualFeasible f lam0 lam1 =
      ∀ S : Finset E, f S ≤ modularEnvelope lam0 lam1 S := by rfl

/-- Pointwise characterization of `PaperLib.Optimization.IsConcaveClosureDualFeasible`. -/
@[grind =] theorem isConcaveClosureDualFeasible_iff {f : Finset E → ℝ} {lam0 : ℝ}
    {lam1 : E → ℝ} :
    IsConcaveClosureDualFeasible f lam0 lam1 ↔
      ∀ S : Finset E, f S ≤ modularEnvelope lam0 lam1 S := by rfl

/-- Pointwise upper-envelope bound extracted from
`PaperLib.Optimization.IsConcaveClosureDualFeasible`. -/
theorem IsConcaveClosureDualFeasible.le {f : Finset E → ℝ} {lam0 : ℝ} {lam1 : E → ℝ}
    (h : IsConcaveClosureDualFeasible f lam0 lam1) (S : Finset E) :
    f S ≤ modularEnvelope lam0 lam1 S := by exact h S

/-- Pairwise addition of modular upper-envelope dual certificates preserves dual feasibility. -/
theorem IsConcaveClosureDualFeasible.add {f g : Finset E → ℝ} {a₀ b₀ : ℝ} {a₁ b₁ : E → ℝ}
    (hf : IsConcaveClosureDualFeasible f a₀ a₁) (hg : IsConcaveClosureDualFeasible g b₀ b₁) :
    IsConcaveClosureDualFeasible (fun S ↦ f S + g S) (a₀ + b₀) (a₁ + b₁) := by
  intro S
  have hsum : modularEnvelope (a₀ + b₀) (a₁ + b₁) S =
      modularEnvelope a₀ a₁ S + modularEnvelope b₀ b₁ S := by
    simp only [modularEnvelope_def, Pi.add_apply, Finset.sum_add_distrib]; ring
  rw [hsum]
  exact add_le_add (hf S) (hg S)

/-- Nonnegative scalar multiplication preserves
`PaperLib.Optimization.IsConcaveClosureDualFeasible`. -/
theorem IsConcaveClosureDualFeasible.smul_nonneg {f : Finset E → ℝ} {lam0 : ℝ} {lam1 : E → ℝ}
    {c : ℝ} (hf : IsConcaveClosureDualFeasible f lam0 lam1) (hc : 0 ≤ c) :
    IsConcaveClosureDualFeasible (c • f) (c * lam0) (c • lam1) := by
  intro S
  have hmul : modularEnvelope (c * lam0) (c • lam1) S = c * modularEnvelope lam0 lam1 S := by
    simp only [modularEnvelope_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_add]
  rw [Pi.smul_apply, smul_eq_mul, hmul]
  exact mul_le_mul_of_nonneg_left (hf S) hc

end AnyGround

section DecidableGround
variable {E : Type*} [DecidableEq E]

/-- Inserting an element $i \notin S$ increments `modularEnvelope lam0 lam1 S` by `lam1 i`. -/
theorem modularEnvelope_insert_of_notMem (lam0 : ℝ) (lam1 : E → ℝ) {i : E} {S : Finset E}
    (hi : i ∉ S) :
    modularEnvelope lam0 lam1 (insert i S) = modularEnvelope lam0 lam1 S + lam1 i := by
  rw [modularEnvelope_def, modularEnvelope_def, Finset.sum_insert hi]
  ring

/-- Evaluating `modularEnvelope` on a two-element set `{i, j}` ($i \ne j$) yields
`lam0 + lam1 i + lam1 j`. -/
theorem modularEnvelope_pair_of_ne (lam0 : ℝ) (lam1 : E → ℝ) {i j : E} (hij : i ≠ j) :
    modularEnvelope lam0 lam1 {i, j} = lam0 + lam1 i + lam1 j := by
  rw [modularEnvelope_def, Finset.sum_pair hij, add_assoc]

/-- Exact modular valuation identity on unions and intersections for `modularEnvelope`. -/
theorem modularEnvelope_union_add_inter (lam0 : ℝ) (lam1 : E → ℝ) (A B : Finset E) :
    modularEnvelope lam0 lam1 (A ∪ B) + modularEnvelope lam0 lam1 (A ∩ B) =
      modularEnvelope lam0 lam1 A + modularEnvelope lam0 lam1 B := by
  simp only [modularEnvelope_def]
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := lam1)
  linarith

/-- Every `modularEnvelope` is submodular on `Finset E`. -/
theorem isSubmodular_modularEnvelope (lam0 : ℝ) (lam1 : E → ℝ) :
    TauCeti.IsSubmodular (modularEnvelope lam0 lam1) := by
  exact (TauCeti.isSubmodular_const lam0).add (TauCeti.isSubmodular_finsetSum lam1)

end DecidableGround

section FiniteGround
variable {E : Type*} [Fintype E]

/-- Dual objective $\mathcal{D}^+_x(\lambda_0, \lambda_1) = \lambda_0 + \sum_{i \in E}
\lambda_1(i) x(i)$ for the concave-closure LP at marginal vector `x`. -/
def concaveClosureDualObj (x : E → ℝ) (lam0 : ℝ) (lam1 : E → ℝ) : ℝ :=
  lam0 + ∑ i : E, lam1 i * x i

/-- Definitional formula for `PaperLib.Optimization.concaveClosureDualObj`. -/
theorem concaveClosureDualObj_def (x : E → ℝ) (lam0 : ℝ) (lam1 : E → ℝ) :
    concaveClosureDualObj x lam0 lam1 = lam0 + ∑ i : E, lam1 i * x i := by rfl

private lemma sum_univ_ite_mem_eq_sum [DecidableEq E] (g : E → ℝ) (S : Finset E) :
    (∑ i : E, if i ∈ S then g i else 0) = ∑ i ∈ S, g i := by
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp

/-- Evaluating `concaveClosureDualObj` at the $\{0, 1\}$-indicator of $S \subseteq E$ recovers
`modularEnvelope lam0 lam1 S`. -/
theorem concaveClosureDualObj_indicator [DecidableEq E] (lam0 : ℝ) (lam1 : E → ℝ)
    (S : Finset E) :
    concaveClosureDualObj (fun i ↦ if i ∈ S then (1 : ℝ) else 0) lam0 lam1 =
      modularEnvelope lam0 lam1 S := by
  rw [concaveClosureDualObj_def, modularEnvelope_def]
  congr 1
  rw [← sum_univ_ite_mem_eq_sum lam1 S]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- **Modular expectation identity**: for every $\theta \in \mathrm{marginalDistSet}\,x$, the set
expectation of `modularEnvelope lam0 lam1` under $\theta$ equals
`concaveClosureDualObj x lam0 lam1`. -/
theorem setExpectation_modularEnvelope (lam0 : ℝ) (lam1 : E → ℝ) {x : E → ℝ}
    {θ : Finset E → ℝ} (hθ : θ ∈ marginalDistSet x) :
    setExpectation (modularEnvelope lam0 lam1) θ = concaveClosureDualObj x lam0 lam1 := by
  classical
  rcases mem_marginalDistSet_iff.mp hθ with ⟨hprob, hmarg⟩
  calc
    setExpectation (modularEnvelope lam0 lam1) θ
        = (∑ S : Finset E, θ S) * lam0 + ∑ S : Finset E, θ S * ∑ i ∈ S, lam1 i := by
          simp only [setExpectation_def, modularEnvelope_def, mul_add, Finset.sum_add_distrib,
            ← Finset.sum_mul]
    _ = lam0 + ∑ S : Finset E, ∑ i : E, (if i ∈ S then θ S else 0) * lam1 i := by
          rw [hprob.sum_eq_one, one_mul]
          congr 1
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [Finset.mul_sum, ← sum_univ_ite_mem_eq_sum (fun i ↦ θ S * lam1 i) S]
          exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    _ = lam0 + ∑ i : E, lam1 i * (∑ S : Finset E, if i ∈ S then θ S else 0) := by
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_mul, mul_comm]
    _ = concaveClosureDualObj x lam0 lam1 := by
          rw [concaveClosureDualObj_def]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← marginalProb_eq_sum_ite, hmarg i]

/-- Exact primal–dual duality-gap decomposition for `concaveClosure`: for every
$\theta \in \mathrm{marginalDistSet}\,x$, `concaveClosureDualObj x lam0 lam1 - setExpectation f θ`
equals $\sum_S \theta(S) (M_{\lambda_0, \lambda_1}(S) - f(S))$. -/
theorem concaveClosureDualObj_sub_setExpectation_eq (f : Finset E → ℝ) (lam0 : ℝ) (lam1 : E → ℝ)
    {x : E → ℝ} {θ : Finset E → ℝ} (hθ : θ ∈ marginalDistSet x) :
    concaveClosureDualObj x lam0 lam1 - setExpectation f θ =
      ∑ S : Finset E, θ S * (modularEnvelope lam0 lam1 S - f S) := by
  rw [← setExpectation_modularEnvelope lam0 lam1 hθ, setExpectation_def, setExpectation_def,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ (mul_sub _ _ _).symm

/-- For every $\theta \in \mathrm{marginalDistSet}\,x$ and modular upper envelope
`IsConcaveClosureDualFeasible f lam0 lam1`,
`setExpectation f θ ≤ concaveClosureDualObj x lam0 lam1`. -/
theorem setExpectation_le_concaveClosureDualObj {f : Finset E → ℝ} {x : E → ℝ}
    {θ : Finset E → ℝ} {lam0 : ℝ} {lam1 : E → ℝ} (hθ : θ ∈ marginalDistSet x)
    (hfeas : IsConcaveClosureDualFeasible f lam0 lam1) :
    setExpectation f θ ≤ concaveClosureDualObj x lam0 lam1 := by
  exact (setExpectation_mono (mem_marginalDistSet_iff.mp hθ).1.nonneg hfeas.le).trans_eq
    (setExpectation_modularEnvelope lam0 lam1 hθ)

/-- Complementary slackness characterization for `concaveClosure`: for $\theta \in
\mathrm{marginalDistSet}\,x$ and `IsConcaveClosureDualFeasible f lam0 lam1`, equality
`setExpectation f θ = concaveClosureDualObj x lam0 lam1` holds iff
$\theta(S)(M_{\lambda_0, \lambda_1}(S) - f(S)) = 0$ for every $S \subseteq E$. -/
theorem setExpectation_eq_concaveClosureDualObj_iff {f : Finset E → ℝ} {x : E → ℝ}
    {θ : Finset E → ℝ} {lam0 : ℝ} {lam1 : E → ℝ} (hθ : θ ∈ marginalDistSet x)
    (hfeas : IsConcaveClosureDualFeasible f lam0 lam1) :
    setExpectation f θ = concaveClosureDualObj x lam0 lam1 ↔
      ∀ S : Finset E, θ S * (modularEnvelope lam0 lam1 S - f S) = 0 := by
  have hprob := (mem_marginalDistSet_iff.mp hθ).1
  rw [eq_comm, ← sub_eq_zero, concaveClosureDualObj_sub_setExpectation_eq f lam0 lam1 hθ,
    Finset.sum_eq_zero_iff_of_nonneg fun S _ ↦
      mul_nonneg (hprob.nonneg S) (sub_nonneg.mpr (hfeas S))]
  simp

/-- **Weak LP duality for `concaveClosure`**: for $x \in [0, 1]^E$ and any modular upper envelope
`IsConcaveClosureDualFeasible f lam0 lam1`,
`concaveClosure f x ≤ concaveClosureDualObj x lam0 lam1`. -/
theorem concaveClosure_le_of_isConcaveClosureDualFeasible {f : Finset E → ℝ} {x : E → ℝ}
    {lam0 : ℝ} {lam1 : E → ℝ} (hx : ∀ i, x i ∈ Set.Icc 0 1)
    (hfeas : IsConcaveClosureDualFeasible f lam0 lam1) :
    concaveClosure f x ≤ concaveClosureDualObj x lam0 lam1 :=
  (concaveClosure_le_iff hx).mpr fun _ hθ ↦ setExpectation_le_concaveClosureDualObj hθ hfeas

/-- Zero-duality-gap optimality certificate for `concaveClosure`: if $\theta \in
\mathrm{marginalDistSet}\,x$ and `IsConcaveClosureDualFeasible f lam0 lam1` attain equal objective
values, then `concaveClosure f x = setExpectation f θ`. -/
theorem concaveClosure_eq_of_mem_of_isConcaveClosureDualFeasible {f : Finset E → ℝ} {x : E → ℝ}
    {θ : Finset E → ℝ} {lam0 : ℝ} {lam1 : E → ℝ} (hθ : θ ∈ marginalDistSet x)
    (hfeas : IsConcaveClosureDualFeasible f lam0 lam1)
    (heq : setExpectation f θ = concaveClosureDualObj x lam0 lam1) :
    concaveClosure f x = setExpectation f θ :=
  le_antisymm
    ((concaveClosure_le_of_isConcaveClosureDualFeasible
      (marginalDistSet_nonempty_iff.mp ⟨θ, hθ⟩) hfeas).trans_eq heq.symm)
    (le_concaveClosure_of_mem_marginalDistSet f hθ)

private lemma le_sum_abs_apply (f : Finset E → ℝ) (S : Finset E) :
    f S ≤ ∑ T : Finset E, |f T| :=
  (le_abs_self (f S)).trans (Finset.single_le_sum (fun T _ ↦ abs_nonneg (f T)) (Finset.mem_univ S))

private lemma neg_dotProduct_eq_neg_setExpectation (f θ : Finset E → ℝ) :
    (fun S ↦ -f S) ⬝ᵥ θ = -setExpectation f θ := by
  simp only [setExpectation_def, dotProduct, neg_mul, Finset.sum_neg_distrib]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

/-- **Strong LP duality for `concaveClosure` (dual attainment)**: for every $f : \mathrm{Finset}\,E
\to \mathbb{R}$ and $x \in [0, 1]^E$, there exists a dual-feasible modular upper envelope
`(lam0, lam1)` attaining `concaveClosureDualObj x lam0 lam1 = concaveClosure f x`. -/
theorem exists_isConcaveClosureDualFeasible_eq (f : Finset E → ℝ) {x : E → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    ∃ (lam0 : ℝ) (lam1 : E → ℝ),
      IsConcaveClosureDualFeasible f lam0 lam1 ∧
        concaveClosureDualObj x lam0 lam1 = concaveClosure f x := by
  classical
  let A : Matrix (Unit ⊕ E) (Finset E) ℝ := Matrix.of fun r S ↦
    match r with | .inl () => 1 | .inr i => if i ∈ S then 1 else 0
  let b : Unit ⊕ E → ℝ := Sum.elim (fun _ ↦ 1) x
  let c : Finset E → ℝ := fun S ↦ -f S
  have hPrimal_iff : ∀ θ : Finset E → ℝ,
      LinearProgramming.IsPrimalFeasible A b θ ↔ θ ∈ marginalDistSet x := fun θ ↦ by
    rw [LinearProgramming.isPrimalFeasible_iff, mem_marginalDistSet_iff,
      ProbabilityTheory.isProbDist_iff]
    refine ⟨fun ⟨hEq, hnn⟩ ↦ ⟨⟨hnn, ?_⟩, fun i ↦ ?_⟩,
      fun ⟨⟨hnn, hsum⟩, hmarg⟩ ↦ ⟨funext fun r ↦ ?_, hnn⟩⟩
    · simpa [A, b, Matrix.mulVec, dotProduct] using congrFun hEq (.inl ())
    · have hi := congrFun hEq (.inr i)
      simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inr, ite_mul,
        one_mul, zero_mul] at hi
      rwa [marginalProb_eq_sum_ite]
    · rcases r with ⟨⟩ | i
      · simpa [A, b, Matrix.mulVec, dotProduct] using hsum
      · simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inr, ite_mul,
          one_mul, zero_mul]
        rw [← marginalProb_eq_sum_ite, hmarg i]
  have hP : ∃ θ, LinearProgramming.IsPrimalFeasible A b θ :=
    ⟨indepProdDist x, (hPrimal_iff _).mpr (indepProdDist_mem_marginalDistSet hx)⟩
  have hD : ∃ y, LinearProgramming.IsDualFeasible A c y := by
    refine ⟨Sum.elim (fun _ ↦ -∑ T : Finset E, |f T|) 0,
      LinearProgramming.isDualFeasible_iff.mpr fun S ↦ ?_⟩
    simp only [A, c, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      one_mul, mul_zero, Finset.sum_const_zero, add_zero, neg_le_neg_iff]
    exact le_sum_abs_apply f S
  obtain ⟨θ, y, hθ_opt, hy_opt, hEq⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_of_feasible hP hD
  have hθ_mem : θ ∈ marginalDistSet x := (hPrimal_iff θ).mp hθ_opt.isPrimalFeasible
  let lam0 : ℝ := -y (.inl ())
  let lam1 : E → ℝ := fun i ↦ -y (.inr i)
  have hfeas : IsConcaveClosureDualFeasible f lam0 lam1 := fun S ↦ by
    have hS := hy_opt.isDualFeasible.le S
    simp only [A, c, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Fintype.sum_sum_type, Fintype.sum_unique, one_mul, ite_mul, zero_mul] at hS
    rw [sum_univ_ite_mem_eq_sum (fun i ↦ y (.inr i)) S] at hS
    have hneg : ∑ i ∈ S, y (.inr i) = -∑ i ∈ S, lam1 i := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by simp [lam1]
    rw [hneg] at hS; rw [modularEnvelope_def]; dsimp only [lam0]; linarith
  have hby : b ⬝ᵥ y = -concaveClosureDualObj x lam0 lam1 := by
    have hby1 : (∑ i : E, x i * y (.inr i)) = -∑ i : E, lam1 i * x i := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [lam1]; ring
    simp only [b, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl,
      Sum.elim_inr, one_mul]
    rw [hby1, concaveClosureDualObj_def]; dsimp only [lam0]; linarith
  have hval : setExpectation f θ = concaveClosureDualObj x lam0 lam1 := by
    linarith [hEq, neg_dotProduct_eq_neg_setExpectation f θ, hby]
  exact ⟨lam0, lam1, hfeas, hval.symm.trans
    (concaveClosure_eq_of_mem_of_isConcaveClosureDualFeasible hθ_mem hfeas hval).symm⟩

/-- Simultaneous primal–dual attainment for `concaveClosure` on $[0, 1]^E$. -/
theorem exists_mem_marginalDistSet_and_isConcaveClosureDualFeasible_eq (f : Finset E → ℝ)
    {x : E → ℝ} (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    ∃ (θ : Finset E → ℝ) (lam0 : ℝ) (lam1 : E → ℝ),
      θ ∈ marginalDistSet x ∧ IsConcaveClosureDualFeasible f lam0 lam1 ∧
        setExpectation f θ = concaveClosure f x ∧
        concaveClosureDualObj x lam0 lam1 = concaveClosure f x := by
  obtain ⟨θ, hθ, _, hθ_eq⟩ := exists_mem_marginalDistSet_isGreatest f hx
  obtain ⟨lam0, lam1, hfeas, hlam_eq⟩ := exists_isConcaveClosureDualFeasible_eq f hx
  exact ⟨θ, lam0, lam1, hθ, hfeas, hθ_eq, hlam_eq⟩

/-- **Strong LP duality for `concaveClosure` (`IsLeast` form)**: for $x \in [0, 1]^E$,
`concaveClosure f x` is the least dual objective value over all modular upper envelopes of `f`. -/
theorem isLeast_concaveClosure (f : Finset E → ℝ) {x : E → ℝ} (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    IsLeast {v : ℝ | ∃ lam0 lam1,
      IsConcaveClosureDualFeasible f lam0 lam1 ∧ concaveClosureDualObj x lam0 lam1 = v}
      (concaveClosure f x) :=
  ⟨exists_isConcaveClosureDualFeasible_eq f hx,
    by rintro _ ⟨lam0, lam1, hfeas, rfl⟩
       exact concaveClosure_le_of_isConcaveClosureDualFeasible hx hfeas⟩

/-- **Strong LP duality for `concaveClosure` (`sInf` form)**: for $x \in [0, 1]^E$, the infimum of
`concaveClosureDualObj x lam0 lam1` over `IsConcaveClosureDualFeasible f lam0 lam1` equals
`concaveClosure f x`. -/
theorem sInf_concaveClosureDualObj_eq (f : Finset E → ℝ) {x : E → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    sInf {v : ℝ | ∃ lam0 lam1,
      IsConcaveClosureDualFeasible f lam0 lam1 ∧ concaveClosureDualObj x lam0 lam1 = v} =
      concaveClosure f x :=
  (isLeast_concaveClosure f hx).csInf_eq

end FiniteGround
end ModularEnvelope

/-! ### Quadratic upper envelopes and pairwise-independent LP duality -/

section QuadEnvelope

section OrderedGround
variable {E : Type*} [LinearOrder E]

/-- Quadratic set function $Q_{\lambda_0, \lambda_1, \lambda_2}(S) = \lambda_0 +
\sum_{i \in S} \lambda_1(i) + \sum_{(i, j) \in S \times S,\, i < j} \lambda_2(i, j)$ on
`Finset E`. -/
def quadEnvelope (lam0 : ℝ) (lam1 : E → ℝ) (lam2 : E → E → ℝ) (S : Finset E) : ℝ :=
  lam0 + (∑ i ∈ S, lam1 i) + ∑ p ∈ S.offDiag.filter (fun p ↦ p.1 < p.2), lam2 p.1 p.2

/-- Definitional formula for `PaperLib.Optimization.quadEnvelope`. -/
theorem quadEnvelope_def (lam0 : ℝ) (lam1 : E → ℝ) (lam2 : E → E → ℝ) (S : Finset E) :
    quadEnvelope lam0 lam1 lam2 S =
      lam0 + (∑ i ∈ S, lam1 i) + ∑ p ∈ S.offDiag.filter (fun p ↦ p.1 < p.2), lam2 p.1 p.2 := by
  rfl

/-- Decomposition of `quadEnvelope` into `modularEnvelope` plus the strictly ordered pair sum. -/
theorem quadEnvelope_eq_modularEnvelope_add (lam0 : ℝ) (lam1 : E → ℝ) (lam2 : E → E → ℝ)
    (S : Finset E) :
    quadEnvelope lam0 lam1 lam2 S =
      modularEnvelope lam0 lam1 S + ∑ p ∈ S.offDiag.filter (fun p ↦ p.1 < p.2), lam2 p.1 p.2 := by
  rfl

/-- With zero quadratic weights, `quadEnvelope` reduces to `modularEnvelope`. -/
@[simp, grind =] theorem quadEnvelope_zero_right (lam0 : ℝ) (lam1 : E → ℝ) (S : Finset E) :
    quadEnvelope lam0 lam1 0 S = modularEnvelope lam0 lam1 S := by
  simp [quadEnvelope_eq_modularEnvelope_add]

/-- Evaluating `PaperLib.Optimization.quadEnvelope` at the empty set yields `lam0`. -/
@[simp, grind =] theorem quadEnvelope_empty (lam0 : ℝ) (lam1 : E → ℝ) (lam2 : E → E → ℝ) :
    quadEnvelope lam0 lam1 lam2 ∅ = lam0 := by
  simp [quadEnvelope_def]

/-- Evaluating `PaperLib.Optimization.quadEnvelope` at a singleton `{i}` yields
`lam0 + lam1 i`. -/
@[simp, grind =] theorem quadEnvelope_singleton (lam0 : ℝ) (lam1 : E → ℝ) (lam2 : E → E → ℝ)
    (i : E) :
    quadEnvelope lam0 lam1 lam2 {i} = lam0 + lam1 i := by
  simp [quadEnvelope_def]

/-- Evaluating `PaperLib.Optimization.quadEnvelope` on `{i, j}` with `i < j` yields
`lam0 + lam1 i + lam1 j + lam2 i j`. -/
theorem quadEnvelope_pair_of_lt (lam0 : ℝ) (lam1 : E → ℝ) (lam2 : E → E → ℝ) {i j : E}
    (hij : i < j) :
    quadEnvelope lam0 lam1 lam2 {i, j} = lam0 + lam1 i + lam1 j + lam2 i j := by
  have hoff : ({i, j} : Finset E).offDiag.filter (fun p ↦ p.1 < p.2) = {(i, j)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    refine ⟨?_, fun ⟨ha, hb⟩ ↦ ⟨⟨Or.inl ha, Or.inr hb, ha ▸ hb ▸ hij.ne⟩, ha ▸ hb ▸ hij⟩⟩
    rintro ⟨⟨rfl | rfl, rfl | rfl, hne⟩, hab⟩
    · exact False.elim (hne rfl)
    · exact ⟨rfl, rfl⟩
    · exact False.elim (lt_asymm hij hab)
    · exact False.elim (hne rfl)
  rw [quadEnvelope_def, Finset.sum_pair hij.ne, hoff, Finset.sum_singleton]
  dsimp only
  ring

/-- Whenever `lam2 i j ≤ 0` for all `i < j`, `quadEnvelope lam0 lam1 lam2` is submodular on
`Finset E`. -/
theorem isSubmodular_quadEnvelope_of_nonpos (lam0 : ℝ) (lam1 : E → ℝ) {lam2 : E → E → ℝ}
    (hlam2 : ∀ i j, i < j → lam2 i j ≤ 0) :
    TauCeti.IsSubmodular (quadEnvelope lam0 lam1 lam2) := by
  refine (isSubmodular_modularEnvelope lam0 lam1).add
    ((TauCeti.isSubmodular_def _).mpr fun A B ↦ ?_)
  let P : Finset E → Finset (E × E) := fun S ↦ S.offDiag.filter (fun p ↦ p.1 < p.2)
  have hinter : P (A ⊓ B) = P A ∩ P B := by
    ext ⟨i, j⟩; simp only [P, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_inter]; tauto
  have hunion_sub : P A ∪ P B ⊆ P (A ⊔ B) := by
    intro ⟨i, j⟩; simp only [P, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag]; tauto
  have hle : ∑ p ∈ P (A ⊔ B), lam2 p.1 p.2 ≤ ∑ p ∈ P A ∪ P B, lam2 p.1 p.2 := by
    rw [← Finset.sum_sdiff hunion_sub]
    have hnonpos : ∑ p ∈ P (A ⊔ B) \ (P A ∪ P B), lam2 p.1 p.2 ≤ 0 :=
      Finset.sum_nonpos fun p hp ↦
        hlam2 p.1 p.2 (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
    linarith
  calc
    (∑ p ∈ P (A ⊔ B), lam2 p.1 p.2) + ∑ p ∈ P (A ⊓ B), lam2 p.1 p.2
        ≤ (∑ p ∈ P A ∪ P B, lam2 p.1 p.2) + ∑ p ∈ P A ∩ P B, lam2 p.1 p.2 := by
          rw [hinter]; exact add_le_add_left hle _
    _ = (∑ p ∈ P A, lam2 p.1 p.2) + ∑ p ∈ P B, lam2 p.1 p.2 := Finset.sum_union_inter

/-- Dual feasibility predicate for `PaperLib.Optimization.pairwiseIndepExt`: the quadratic envelope
`quadEnvelope lam0 lam1 lam2` pointwise majorizes `f` on `Finset E`. -/
def IsPairwiseIndepDualFeasible (f : Finset E → ℝ) (lam0 : ℝ) (lam1 : E → ℝ)
    (lam2 : E → E → ℝ) : Prop :=
  ∀ S : Finset E, f S ≤ quadEnvelope lam0 lam1 lam2 S

/-- Definitional formula for `PaperLib.Optimization.IsPairwiseIndepDualFeasible`. -/
theorem isPairwiseIndepDualFeasible_def (f : Finset E → ℝ) (lam0 : ℝ) (lam1 : E → ℝ)
    (lam2 : E → E → ℝ) :
    IsPairwiseIndepDualFeasible f lam0 lam1 lam2 =
      ∀ S : Finset E, f S ≤ quadEnvelope lam0 lam1 lam2 S := by rfl

/-- Pointwise characterization of `PaperLib.Optimization.IsPairwiseIndepDualFeasible`. -/
@[grind =] theorem isPairwiseIndepDualFeasible_iff {f : Finset E → ℝ} {lam0 : ℝ}
    {lam1 : E → ℝ} {lam2 : E → E → ℝ} :
    IsPairwiseIndepDualFeasible f lam0 lam1 lam2 ↔
      ∀ S : Finset E, f S ≤ quadEnvelope lam0 lam1 lam2 S := by rfl

/-- Pointwise upper-envelope bound extracted from
`PaperLib.Optimization.IsPairwiseIndepDualFeasible`. -/
theorem IsPairwiseIndepDualFeasible.le {f : Finset E → ℝ} {lam0 : ℝ} {lam1 : E → ℝ}
    {lam2 : E → E → ℝ} (h : IsPairwiseIndepDualFeasible f lam0 lam1 lam2) (S : Finset E) :
    f S ≤ quadEnvelope lam0 lam1 lam2 S := by exact h S

/-- Every modular upper envelope of `f` embeds as a quadratic upper envelope with `lam2 = 0`. -/
theorem IsConcaveClosureDualFeasible.to_isPairwiseIndepDualFeasible {f : Finset E → ℝ}
    {lam0 : ℝ} {lam1 : E → ℝ} (h : IsConcaveClosureDualFeasible f lam0 lam1) :
    IsPairwiseIndepDualFeasible f lam0 lam1 0 := by
  intro S
  rw [quadEnvelope_zero_right]
  exact h S

/-- Pairwise addition of quadratic upper-envelope dual certificates preserves dual feasibility. -/
theorem IsPairwiseIndepDualFeasible.add {f g : Finset E → ℝ} {a₀ b₀ : ℝ} {a₁ b₁ : E → ℝ}
    {a₂ b₂ : E → E → ℝ} (hf : IsPairwiseIndepDualFeasible f a₀ a₁ a₂)
    (hg : IsPairwiseIndepDualFeasible g b₀ b₁ b₂) :
    IsPairwiseIndepDualFeasible (fun S ↦ f S + g S) (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) := by
  intro S
  have hsum : quadEnvelope (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) S =
      quadEnvelope a₀ a₁ a₂ S + quadEnvelope b₀ b₁ b₂ S := by
    simp only [quadEnvelope_def, Pi.add_apply, Finset.sum_add_distrib]; ring
  rw [hsum]
  exact add_le_add (hf S) (hg S)

/-- Nonnegative scalar multiplication preserves
`PaperLib.Optimization.IsPairwiseIndepDualFeasible`. -/
theorem IsPairwiseIndepDualFeasible.smul_nonneg {f : Finset E → ℝ} {lam0 : ℝ} {lam1 : E → ℝ}
    {lam2 : E → E → ℝ} {c : ℝ} (hf : IsPairwiseIndepDualFeasible f lam0 lam1 lam2)
    (hc : 0 ≤ c) :
    IsPairwiseIndepDualFeasible (c • f) (c * lam0) (c • lam1) (c • lam2) := by
  intro S
  have hmul : quadEnvelope (c * lam0) (c • lam1) (c • lam2) S =
      c * quadEnvelope lam0 lam1 lam2 S := by
    simp only [quadEnvelope_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_add]
  rw [Pi.smul_apply, smul_eq_mul, hmul]
  exact mul_le_mul_of_nonneg_left (hf S) hc

end OrderedGround

section FiniteOrderedGround
variable {E : Type*} [Fintype E] [LinearOrder E]

/-- Dual objective $\mathcal{D}^{++}_x(\lambda_0, \lambda_1, \lambda_2) = \lambda_0 +
\sum_{i \in E} \lambda_1(i) x(i) + \sum_{i < j} \lambda_2(i, j) x(i) x(j)$ for the
pairwise-independent extension LP at marginal vector `x`. -/
def pairwiseIndepDualObj (x : E → ℝ) (lam0 : ℝ) (lam1 : E → ℝ) (lam2 : E → E → ℝ) : ℝ :=
  lam0 + (∑ i : E, lam1 i * x i) +
    ∑ p ∈ (Finset.univ : Finset (E × E)).filter (fun p ↦ p.1 < p.2), lam2 p.1 p.2 * (x p.1 * x p.2)

/-- Definitional formula for `PaperLib.Optimization.pairwiseIndepDualObj`. -/
theorem pairwiseIndepDualObj_def (x : E → ℝ) (lam0 : ℝ) (lam1 : E → ℝ) (lam2 : E → E → ℝ) :
    pairwiseIndepDualObj x lam0 lam1 lam2 =
      lam0 + (∑ i : E, lam1 i * x i) +
        ∑ p ∈ (Finset.univ : Finset (E × E)).filter (fun p ↦ p.1 < p.2),
          lam2 p.1 p.2 * (x p.1 * x p.2) := by rfl

/-- With zero quadratic weights, `pairwiseIndepDualObj` reduces to `concaveClosureDualObj`. -/
@[simp, grind =] theorem pairwiseIndepDualObj_zero_right (x : E → ℝ) (lam0 : ℝ) (lam1 : E → ℝ) :
    pairwiseIndepDualObj x lam0 lam1 0 = concaveClosureDualObj x lam0 lam1 := by
  simp [pairwiseIndepDualObj_def, concaveClosureDualObj_def]

private lemma filter_offDiag_lt_eq_filter_univ (S : Finset E) :
    S.offDiag.filter (fun p ↦ p.1 < p.2) =
      ((Finset.univ : Finset (E × E)).filter (fun p ↦ p.1 < p.2)).filter
        (fun p ↦ p.1 ∈ S ∧ p.2 ∈ S) := by
  ext ⟨i, j⟩
  simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
  exact ⟨fun ⟨⟨hi, hj, _⟩, hij⟩ ↦ ⟨hij, hi, hj⟩,
    fun ⟨hij, hi, hj⟩ ↦ ⟨⟨hi, hj, hij.ne⟩, hij⟩⟩

private lemma sum_filter_lt_ite_mem_eq (g : E × E → ℝ) (S : Finset E) :
    (∑ q ∈ (Finset.univ : Finset (E × E)).filter (fun q ↦ q.1 < q.2),
      if q.1 ∈ S ∧ q.2 ∈ S then g q else 0) =
      ∑ q ∈ S.offDiag.filter (fun q ↦ q.1 < q.2), g q := by
  rw [← Finset.sum_filter, filter_offDiag_lt_eq_filter_univ S]

/-- Evaluating `pairwiseIndepDualObj` at the $\{0, 1\}$-indicator of $S \subseteq E$ recovers
`quadEnvelope lam0 lam1 lam2 S`. -/
theorem pairwiseIndepDualObj_indicator (lam0 : ℝ) (lam1 : E → ℝ) (lam2 : E → E → ℝ)
    (S : Finset E) :
    pairwiseIndepDualObj (fun i ↦ if i ∈ S then (1 : ℝ) else 0) lam0 lam1 lam2 =
      quadEnvelope lam0 lam1 lam2 S := by
  rw [pairwiseIndepDualObj_def, ← concaveClosureDualObj_def,
    concaveClosureDualObj_indicator lam0 lam1 S, quadEnvelope_eq_modularEnvelope_add]
  congr 1
  rw [← sum_filter_lt_ite_mem_eq (fun p ↦ lam2 p.1 p.2) S]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp1 : p.1 ∈ S <;> by_cases hp2 : p.2 ∈ S <;> simp [hp1, hp2]

/-- **Quadratic expectation identity**: for every $\theta \in \mathrm{pairwiseIndepDistSet}\,x$,
the set expectation of `quadEnvelope lam0 lam1 lam2` under $\theta$ equals
`pairwiseIndepDualObj x lam0 lam1 lam2`. -/
theorem setExpectation_quadEnvelope (lam0 : ℝ) (lam1 : E → ℝ) (lam2 : E → E → ℝ)
    {x : E → ℝ} {θ : Finset E → ℝ} (hθ : θ ∈ pairwiseIndepDistSet x) :
    setExpectation (quadEnvelope lam0 lam1 lam2) θ = pairwiseIndepDualObj x lam0 lam1 lam2 := by
  rcases mem_pairwiseIndepDistSet_iff_lt.mp hθ with ⟨hmarg, hpair⟩
  let P : Finset (E × E) := (Finset.univ : Finset (E × E)).filter (fun p ↦ p.1 < p.2)
  have hquad : setExpectation
      (fun S : Finset E ↦ ∑ p ∈ S.offDiag.filter (fun p ↦ p.1 < p.2), lam2 p.1 p.2) θ =
      ∑ p ∈ P, lam2 p.1 p.2 * (x p.1 * x p.2) := by
    calc
      setExpectation
          (fun S : Finset E ↦ ∑ p ∈ S.offDiag.filter (fun p ↦ p.1 < p.2), lam2 p.1 p.2) θ
          = ∑ S : Finset E,
              ∑ p ∈ P, (if p.1 ∈ S ∧ p.2 ∈ S then θ S else 0) * lam2 p.1 p.2 := by
            rw [setExpectation_def]
            refine Finset.sum_congr rfl fun S _ ↦ ?_
            rw [filter_offDiag_lt_eq_filter_univ S, Finset.mul_sum, Finset.sum_filter]
            exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
      _ = ∑ p ∈ P, lam2 p.1 p.2 * (∑ S : Finset E, if p.1 ∈ S ∧ p.2 ∈ S then θ S else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [← Finset.sum_mul, mul_comm]
      _ = ∑ p ∈ P, lam2 p.1 p.2 * (x p.1 * x p.2) := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            rw [← pairProb_eq_sum_ite, hpair p.1 p.2 (Finset.mem_filter.mp hp).2]
  have hsplit : quadEnvelope lam0 lam1 lam2 = fun S : Finset E ↦
      modularEnvelope lam0 lam1 S +
        ∑ p ∈ S.offDiag.filter (fun p ↦ p.1 < p.2), lam2 p.1 p.2 := rfl
  rw [hsplit, setExpectation_add_left, setExpectation_modularEnvelope lam0 lam1 hmarg, hquad,
    concaveClosureDualObj_def, pairwiseIndepDualObj_def]

/-- Exact primal–dual duality-gap decomposition for `pairwiseIndepExt`: for every
$\theta \in \mathrm{pairwiseIndepDistSet}\,x$,
`pairwiseIndepDualObj x lam0 lam1 lam2 - setExpectation f θ` equals
$\sum_S \theta(S) (Q_{\lambda_0, \lambda_1, \lambda_2}(S) - f(S))$. -/
theorem pairwiseIndepDualObj_sub_setExpectation_eq (f : Finset E → ℝ) (lam0 : ℝ) (lam1 : E → ℝ)
    (lam2 : E → E → ℝ) {x : E → ℝ} {θ : Finset E → ℝ} (hθ : θ ∈ pairwiseIndepDistSet x) :
    pairwiseIndepDualObj x lam0 lam1 lam2 - setExpectation f θ =
      ∑ S : Finset E, θ S * (quadEnvelope lam0 lam1 lam2 S - f S) := by
  rw [← setExpectation_quadEnvelope lam0 lam1 lam2 hθ, setExpectation_def, setExpectation_def,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ (mul_sub _ _ _).symm

/-- For every $\theta \in \mathrm{pairwiseIndepDistSet}\,x$ and quadratic upper envelope
`IsPairwiseIndepDualFeasible f lam0 lam1 lam2`,
`setExpectation f θ ≤ pairwiseIndepDualObj x lam0 lam1 lam2`. -/
theorem setExpectation_le_pairwiseIndepDualObj {f : Finset E → ℝ} {x : E → ℝ}
    {θ : Finset E → ℝ} {lam0 : ℝ} {lam1 : E → ℝ} {lam2 : E → E → ℝ}
    (hθ : θ ∈ pairwiseIndepDistSet x) (hfeas : IsPairwiseIndepDualFeasible f lam0 lam1 lam2) :
    setExpectation f θ ≤ pairwiseIndepDualObj x lam0 lam1 lam2 := by
  exact (setExpectation_mono
    (mem_marginalDistSet_iff.mp (pairwiseIndepDistSet_subset_marginalDistSet x hθ)).1.nonneg
    hfeas.le).trans_eq (setExpectation_quadEnvelope lam0 lam1 lam2 hθ)

/-- Complementary slackness characterization for `pairwiseIndepExt`: for
$\theta \in \mathrm{pairwiseIndepDistSet}\,x$ and `IsPairwiseIndepDualFeasible f lam0 lam1 lam2`,
equality `setExpectation f θ = pairwiseIndepDualObj x lam0 lam1 lam2` holds iff
$\theta(S)(Q_{\lambda_0, \lambda_1, \lambda_2}(S) - f(S)) = 0$ for every $S \subseteq E$. -/
theorem setExpectation_eq_pairwiseIndepDualObj_iff {f : Finset E → ℝ} {x : E → ℝ}
    {θ : Finset E → ℝ} {lam0 : ℝ} {lam1 : E → ℝ} {lam2 : E → E → ℝ}
    (hθ : θ ∈ pairwiseIndepDistSet x) (hfeas : IsPairwiseIndepDualFeasible f lam0 lam1 lam2) :
    setExpectation f θ = pairwiseIndepDualObj x lam0 lam1 lam2 ↔
      ∀ S : Finset E, θ S * (quadEnvelope lam0 lam1 lam2 S - f S) = 0 := by
  have hprob := (mem_marginalDistSet_iff.mp (pairwiseIndepDistSet_subset_marginalDistSet x hθ)).1
  rw [eq_comm, ← sub_eq_zero, pairwiseIndepDualObj_sub_setExpectation_eq f lam0 lam1 lam2 hθ,
    Finset.sum_eq_zero_iff_of_nonneg fun S _ ↦
      mul_nonneg (hprob.nonneg S) (sub_nonneg.mpr (hfeas S))]
  simp

/-- **Weak LP duality for `pairwiseIndepExt`**: for $x \in [0, 1]^E$ and any quadratic upper
envelope `IsPairwiseIndepDualFeasible f lam0 lam1 lam2`,
`pairwiseIndepExt f x ≤ pairwiseIndepDualObj x lam0 lam1 lam2`. -/
theorem pairwiseIndepExt_le_of_isPairwiseIndepDualFeasible {f : Finset E → ℝ} {x : E → ℝ}
    {lam0 : ℝ} {lam1 : E → ℝ} {lam2 : E → E → ℝ} (hx : ∀ i, x i ∈ Set.Icc 0 1)
    (hfeas : IsPairwiseIndepDualFeasible f lam0 lam1 lam2) :
    pairwiseIndepExt f x ≤ pairwiseIndepDualObj x lam0 lam1 lam2 :=
  (pairwiseIndepExt_le_iff hx).mpr fun _ hθ ↦ setExpectation_le_pairwiseIndepDualObj hθ hfeas

/-- Zero-duality-gap optimality certificate for `pairwiseIndepExt`: if
$\theta \in \mathrm{pairwiseIndepDistSet}\,x$ and `IsPairwiseIndepDualFeasible f lam0 lam1 lam2`
attain equal objective values, then `pairwiseIndepExt f x = setExpectation f θ`. -/
theorem pairwiseIndepExt_eq_of_mem_of_isPairwiseIndepDualFeasible {f : Finset E → ℝ}
    {x : E → ℝ} {θ : Finset E → ℝ} {lam0 : ℝ} {lam1 : E → ℝ} {lam2 : E → E → ℝ}
    (hθ : θ ∈ pairwiseIndepDistSet x) (hfeas : IsPairwiseIndepDualFeasible f lam0 lam1 lam2)
    (heq : setExpectation f θ = pairwiseIndepDualObj x lam0 lam1 lam2) :
    pairwiseIndepExt f x = setExpectation f θ :=
  le_antisymm
    ((pairwiseIndepExt_le_of_isPairwiseIndepDualFeasible
      (pairwiseIndepDistSet_nonempty_iff.mp ⟨θ, hθ⟩) hfeas).trans_eq heq.symm)
    (le_pairwiseIndepExt_of_mem_pairwiseIndepDistSet f hθ)

/-- **Strong LP duality for `pairwiseIndepExt` (dual attainment)**: for every
$f : \mathrm{Finset}\,E \to \mathbb{R}$ and $x \in [0, 1]^E$, there exists a dual-feasible
quadratic upper envelope `(lam0, lam1, lam2)` attaining
`pairwiseIndepDualObj x lam0 lam1 lam2 = pairwiseIndepExt f x`. -/
theorem exists_isPairwiseIndepDualFeasible_eq (f : Finset E → ℝ) {x : E → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    ∃ (lam0 : ℝ) (lam1 : E → ℝ) (lam2 : E → E → ℝ),
      IsPairwiseIndepDualFeasible f lam0 lam1 lam2 ∧
        pairwiseIndepDualObj x lam0 lam1 lam2 = pairwiseIndepExt f x := by
  let A : Matrix ((Unit ⊕ E) ⊕ {p : E × E // p.1 < p.2}) (Finset E) ℝ := Matrix.of fun r S ↦
    match r with
    | .inl (.inl ()) => 1
    | .inl (.inr i) => if i ∈ S then 1 else 0
    | .inr p => if p.val.1 ∈ S ∧ p.val.2 ∈ S then 1 else 0
  let b : (Unit ⊕ E) ⊕ {p : E × E // p.1 < p.2} → ℝ :=
    Sum.elim (Sum.elim (fun _ ↦ 1) x) (fun p ↦ x p.val.1 * x p.val.2)
  let c : Finset E → ℝ := fun S ↦ -f S
  have hPrimal_iff : ∀ θ : Finset E → ℝ,
      LinearProgramming.IsPrimalFeasible A b θ ↔ θ ∈ pairwiseIndepDistSet x := fun θ ↦ by
    rw [LinearProgramming.isPrimalFeasible_iff, mem_pairwiseIndepDistSet_iff_lt,
      mem_marginalDistSet_iff, ProbabilityTheory.isProbDist_iff]
    refine ⟨fun ⟨hEq, hnn⟩ ↦ ⟨⟨⟨hnn, ?_⟩, fun i ↦ ?_⟩, fun i j hij ↦ ?_⟩,
      fun ⟨⟨⟨hnn, hsum⟩, hmarg⟩, hpair⟩ ↦ ⟨funext fun r ↦ ?_, hnn⟩⟩
    · simpa [A, b, Matrix.mulVec, dotProduct] using congrFun hEq (.inl (.inl ()))
    · have hi := congrFun hEq (.inl (.inr i))
      simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
        ite_mul, one_mul, zero_mul] at hi
      rwa [marginalProb_eq_sum_ite]
    · have hp := congrFun hEq (.inr ⟨(i, j), hij⟩)
      simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inr, ite_mul,
        one_mul, zero_mul] at hp
      rwa [pairProb_eq_sum_ite]
    · rcases r with (⟨⟩ | i) | p
      · simpa [A, b, Matrix.mulVec, dotProduct] using hsum
      · simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
          ite_mul, one_mul, zero_mul]
        rw [← marginalProb_eq_sum_ite, hmarg i]
      · simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inr, ite_mul,
          one_mul, zero_mul]
        rw [← pairProb_eq_sum_ite, hpair p.val.1 p.val.2 p.property]
  have hP : ∃ θ, LinearProgramming.IsPrimalFeasible A b θ :=
    ⟨indepProdDist x, (hPrimal_iff _).mpr (indepProdDist_mem_pairwiseIndepDistSet hx)⟩
  have hD : ∃ y, LinearProgramming.IsDualFeasible A c y := by
    refine ⟨Sum.elim (Sum.elim (fun _ ↦ -∑ T : Finset E, |f T|) 0) 0,
      LinearProgramming.isDualFeasible_iff.mpr fun S ↦ ?_⟩
    simp only [A, c, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      one_mul, mul_zero, Finset.sum_const_zero, add_zero, neg_le_neg_iff]
    exact le_sum_abs_apply f S
  obtain ⟨θ, y, hθ_opt, hy_opt, hEq⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_of_feasible hP hD
  have hθ_mem : θ ∈ pairwiseIndepDistSet x := (hPrimal_iff θ).mp hθ_opt.isPrimalFeasible
  let lam0 : ℝ := -y (.inl (.inl ()))
  let lam1 : E → ℝ := fun i ↦ -y (.inl (.inr i))
  let lam2 : E → E → ℝ := fun i j ↦ if h : i < j then -y (.inr ⟨(i, j), h⟩) else 0
  let P : Finset (E × E) := (Finset.univ : Finset (E × E)).filter (fun q ↦ q.1 < q.2)
  have hP_mem : ∀ q : E × E, q ∈ P ↔ q.1 < q.2 := fun q ↦ by simp [P]
  have hy_pair : ∀ p : {q : E × E // q.1 < q.2}, y (.inr p) = -lam2 p.val.1 p.val.2 := fun p ↦ by
    rcases p with ⟨⟨i, j⟩, hij⟩; simp [lam2, hij]
  have hfeas : IsPairwiseIndepDualFeasible f lam0 lam1 lam2 := fun S ↦ by
    have hS := hy_opt.isDualFeasible.le S
    simp only [A, c, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Fintype.sum_sum_type, Fintype.sum_unique, one_mul, ite_mul, zero_mul] at hS
    rw [sum_univ_ite_mem_eq_sum (fun i ↦ y (.inl (.inr i))) S] at hS
    have hsum1 : ∑ i ∈ S, y (.inl (.inr i)) = -∑ i ∈ S, lam1 i := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by simp [lam1]
    have hsum2 : (∑ p : {q : E × E // q.1 < q.2},
        if p.val.1 ∈ S ∧ p.val.2 ∈ S then y (.inr p) else 0) =
        -∑ q ∈ S.offDiag.filter (fun q ↦ q.1 < q.2), lam2 q.1 q.2 := by
      calc
        (∑ p : {q : E × E // q.1 < q.2}, if p.val.1 ∈ S ∧ p.val.2 ∈ S then y (.inr p) else 0)
            = ∑ p : {q : E × E // q.1 < q.2},
                if p.val.1 ∈ S ∧ p.val.2 ∈ S then -lam2 p.val.1 p.val.2 else 0 :=
              Finset.sum_congr rfl fun p _ ↦ by rw [hy_pair p]
        _ = ∑ q ∈ P, if q.1 ∈ S ∧ q.2 ∈ S then -lam2 q.1 q.2 else 0 :=
              (Finset.sum_subtype P hP_mem fun q : E × E ↦
                if q.1 ∈ S ∧ q.2 ∈ S then -lam2 q.1 q.2 else 0).symm
        _ = -∑ q ∈ P, if q.1 ∈ S ∧ q.2 ∈ S then lam2 q.1 q.2 else 0 := by
              rw [← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
        _ = -∑ q ∈ S.offDiag.filter (fun q ↦ q.1 < q.2), lam2 q.1 q.2 :=
              congrArg Neg.neg (sum_filter_lt_ite_mem_eq (fun q ↦ lam2 q.1 q.2) S)
    rw [hsum1, hsum2] at hS; rw [quadEnvelope_def]; dsimp only [lam0]; linarith
  have hby : b ⬝ᵥ y = -pairwiseIndepDualObj x lam0 lam1 lam2 := by
    have hby2 : (∑ p : {q : E × E // q.1 < q.2}, (x p.val.1 * x p.val.2) * y (.inr p)) =
        -∑ q ∈ P, lam2 q.1 q.2 * (x q.1 * x q.2) := by
      calc
        (∑ p : {q : E × E // q.1 < q.2}, (x p.val.1 * x p.val.2) * y (.inr p))
            = ∑ p : {q : E × E // q.1 < q.2}, -(lam2 p.val.1 p.val.2 * (x p.val.1 * x p.val.2)) :=
              Finset.sum_congr rfl fun p _ ↦ by rw [hy_pair p]; ring
        _ = ∑ q ∈ P, -(lam2 q.1 q.2 * (x q.1 * x q.2)) :=
              (Finset.sum_subtype P hP_mem fun q : E × E ↦
                -(lam2 q.1 q.2 * (x q.1 * x q.2))).symm
        _ = -∑ q ∈ P, lam2 q.1 q.2 * (x q.1 * x q.2) := by rw [Finset.sum_neg_distrib]
    have hby1 : (∑ i : E, x i * y (.inl (.inr i))) = -∑ i : E, lam1 i * x i := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [lam1]; ring
    simp only [b, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl,
      Sum.elim_inr, one_mul]
    rw [hby1, hby2, pairwiseIndepDualObj_def]; dsimp only [lam0, P]; linarith
  have hval : setExpectation f θ = pairwiseIndepDualObj x lam0 lam1 lam2 := by
    linarith [hEq, neg_dotProduct_eq_neg_setExpectation f θ, hby]
  exact ⟨lam0, lam1, lam2, hfeas, hval.symm.trans
    (pairwiseIndepExt_eq_of_mem_of_isPairwiseIndepDualFeasible hθ_mem hfeas hval).symm⟩

/-- Simultaneous primal–dual attainment for `pairwiseIndepExt` on $[0, 1]^E$. -/
theorem exists_mem_pairwiseIndepDistSet_and_isPairwiseIndepDualFeasible_eq (f : Finset E → ℝ)
    {x : E → ℝ} (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    ∃ (θ : Finset E → ℝ) (lam0 : ℝ) (lam1 : E → ℝ) (lam2 : E → E → ℝ),
      θ ∈ pairwiseIndepDistSet x ∧ IsPairwiseIndepDualFeasible f lam0 lam1 lam2 ∧
        setExpectation f θ = pairwiseIndepExt f x ∧
        pairwiseIndepDualObj x lam0 lam1 lam2 = pairwiseIndepExt f x := by
  obtain ⟨θ, hθ, _, hθ_eq⟩ := exists_mem_pairwiseIndepDistSet_isGreatest f hx
  obtain ⟨lam0, lam1, lam2, hfeas, hlam_eq⟩ := exists_isPairwiseIndepDualFeasible_eq f hx
  exact ⟨θ, lam0, lam1, lam2, hθ, hfeas, hθ_eq, hlam_eq⟩

/-- **Strong LP duality for `pairwiseIndepExt` (`IsLeast` form)**: for $x \in [0, 1]^E$,
`pairwiseIndepExt f x` is the least dual objective value over all quadratic upper envelopes of `f`.
-/
theorem isLeast_pairwiseIndepExt (f : Finset E → ℝ) {x : E → ℝ} (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    IsLeast {v : ℝ | ∃ lam0 lam1 lam2,
      IsPairwiseIndepDualFeasible f lam0 lam1 lam2 ∧ pairwiseIndepDualObj x lam0 lam1 lam2 = v}
      (pairwiseIndepExt f x) :=
  ⟨exists_isPairwiseIndepDualFeasible_eq f hx,
    by rintro _ ⟨lam0, lam1, lam2, hfeas, rfl⟩
       exact pairwiseIndepExt_le_of_isPairwiseIndepDualFeasible hx hfeas⟩

/-- **Strong LP duality for `pairwiseIndepExt` (`sInf` form)**: for $x \in [0, 1]^E$, the infimum
of `pairwiseIndepDualObj x lam0 lam1 lam2` over `IsPairwiseIndepDualFeasible f lam0 lam1 lam2`
equals `pairwiseIndepExt f x`. -/
theorem sInf_pairwiseIndepDualObj_eq (f : Finset E → ℝ) {x : E → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    sInf {v : ℝ | ∃ lam0 lam1 lam2,
      IsPairwiseIndepDualFeasible f lam0 lam1 lam2 ∧ pairwiseIndepDualObj x lam0 lam1 lam2 = v} =
      pairwiseIndepExt f x :=
  (isLeast_pairwiseIndepExt f hx).csInf_eq

end FiniteOrderedGround
end QuadEnvelope

/-! ### Two-element OR benchmark and dual-feasibility witnesses on `Fin 2` -/

section Fin2Benchmark

private lemma finset_fin2_cases (S : Finset (Fin 2)) :
    S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1} := by
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · exact Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> simp [h0, h1])))
  · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1]))
  · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1])))
  · exact Or.inl (by ext i; fin_cases i <;> simp [h0, h1])

private lemma quadEnvelope_or_fin2_eq (S : Finset (Fin 2)) :
    quadEnvelope 0 (fun _ ↦ 1) (fun _ _ ↦ -1) S = min 1 (S.card : ℝ) := by
  rcases finset_fin2_cases S with rfl | rfl | rfl | rfl
  · simp
  · simp
  · simp
  · rw [quadEnvelope_pair_of_lt 0 (fun _ ↦ 1) (fun _ _ ↦ -1) (by decide : (0 : Fin 2) < 1),
      Finset.card_pair (by decide : (0 : Fin 2) ≠ 1)]
    norm_num

/-- Positive `Fin 2` witness for `PaperLib.Optimization.IsConcaveClosureDualFeasible` on the
two-element OR function $S \mapsto \min(1, |S|)$, attaining dual objective $1$ at
$x = (1/2, 1/2)$. -/
theorem exists_isConcaveClosureDualFeasible_fin2 :
    ∃ (lam0 : ℝ) (lam1 : Fin 2 → ℝ),
      IsConcaveClosureDualFeasible (fun S : Finset (Fin 2) ↦ min 1 (S.card : ℝ)) lam0 lam1 ∧
        concaveClosureDualObj (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) lam0 lam1 = 1 := by
  exact ⟨1, 0, fun S ↦ by simp [modularEnvelope_def],
    by simp [concaveClosureDualObj_def]⟩

/-- Negative `Fin 2` witness for `PaperLib.Optimization.IsConcaveClosureDualFeasible`: the modular
weights $\lambda_0 = 0$, $\lambda_1 = (3/4, 3/4)$ (which have dual objective $3/4 < 1$ at
$(1/2, 1/2)$) fail to majorize $S \mapsto \min(1, |S|)$ at singletons. -/
theorem exists_not_isConcaveClosureDualFeasible_fin2 :
    ∃ (lam0 : ℝ) (lam1 : Fin 2 → ℝ),
      ¬ IsConcaveClosureDualFeasible (fun S : Finset (Fin 2) ↦ min 1 (S.card : ℝ)) lam0 lam1 := by
  refine ⟨0, fun _ ↦ 3 / 4, fun h ↦ ?_⟩
  have h0 := h.le {0}
  rw [modularEnvelope_singleton] at h0
  norm_num at h0

/-- Positive `Fin 2` witness for `PaperLib.Optimization.IsPairwiseIndepDualFeasible` on the
two-element OR function $S \mapsto \min(1, |S|)$: the quadratic envelope $\lambda_0 = 0$,
$\lambda_1 = (1, 1)$, $\lambda_2 = -1$ matches $\min(1, |S|)$ identically and achieves dual
objective $3/4$ at $x = (1/2, 1/2)$. -/
theorem exists_isPairwiseIndepDualFeasible_fin2 :
    ∃ (lam0 : ℝ) (lam1 : Fin 2 → ℝ) (lam2 : Fin 2 → Fin 2 → ℝ),
      IsPairwiseIndepDualFeasible (fun S : Finset (Fin 2) ↦ min 1 (S.card : ℝ)) lam0 lam1 lam2 ∧
        pairwiseIndepDualObj (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) lam0 lam1 lam2 = 3 / 4 := by
  refine ⟨0, fun _ ↦ 1, fun _ _ ↦ -1, fun S ↦ (quadEnvelope_or_fin2_eq S).symm.le, ?_⟩
  have hP : ((Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun p ↦ p.1 < p.2)) = {(0, 1)} := by
    decide
  rw [pairwiseIndepDualObj_def, Fin.sum_univ_two, hP, Finset.sum_singleton]
  norm_num

/-- Negative `Fin 2` witness for `PaperLib.Optimization.IsPairwiseIndepDualFeasible`: the quadratic
weights $\lambda_0 = 0$, $\lambda_1 = (1, 1)$, $\lambda_2 = -2$ violate majorization of
$S \mapsto \min(1, |S|)$ on $\{0, 1\}$. -/
theorem exists_not_isPairwiseIndepDualFeasible_fin2 :
    ∃ (lam0 : ℝ) (lam1 : Fin 2 → ℝ) (lam2 : Fin 2 → Fin 2 → ℝ),
      ¬ IsPairwiseIndepDualFeasible
        (fun S : Finset (Fin 2) ↦ min 1 (S.card : ℝ)) lam0 lam1 lam2 := by
  refine ⟨0, fun _ ↦ 1, fun _ _ ↦ -2, fun h ↦ ?_⟩
  have h01 := h.le {0, 1}
  rw [quadEnvelope_pair_of_lt 0 (fun _ ↦ 1) (fun _ _ ↦ -2) (by decide : (0 : Fin 2) < 1),
    Finset.card_pair (by decide : (0 : Fin 2) ≠ 1)] at h01
  norm_num at h01

/-- Primal–dual benchmark on `Fin 2`: for the two-element OR function $f(S) = \min(1, |S|)$ at
$x = (1/2, 1/2)$, modular and quadratic upper-envelope duality certify `concaveClosure f x = 1`
and `pairwiseIndepExt f x = 3 / 4` (giving pairwise-independent correlation gap $4/3$). -/
theorem concaveClosure_and_pairwiseIndepExt_or_fin2 :
    concaveClosure (fun S : Finset (Fin 2) ↦ min 1 (S.card : ℝ)) (fun _ ↦ 1 / 2) = 1 ∧
      pairwiseIndepExt (fun S : Finset (Fin 2) ↦ min 1 (S.card : ℝ)) (fun _ ↦ 1 / 2) = 3 / 4 := by
  let f : Finset (Fin 2) → ℝ := fun S ↦ min 1 (S.card : ℝ)
  let x : Fin 2 → ℝ := fun _ ↦ 1 / 2
  change concaveClosure f x = 1 ∧ pairwiseIndepExt f x = 3 / 4
  have hx : ∀ i : Fin 2, x i ∈ Set.Icc 0 1 := fun _ ↦ ⟨by norm_num [x], by norm_num [x]⟩
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by
    ext S; simp [finset_fin2_cases S]
  have hcard01 : ({0, 1} : Finset (Fin 2)).card = 2 := Finset.card_pair (by decide)
  let θ : Finset (Fin 2) → ℝ := fun S ↦ if S.card = 1 then 1 / 2 else 0
  have hsum_pair : ∀ g : Finset (Fin 2) → ℝ,
      ∑ S : Finset (Fin 2), g S = g ∅ + g {0} + g {1} + g {0, 1} := fun g ↦ by
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have hθ_mem : θ ∈ marginalDistSet x := by
    rw [mem_marginalDistSet_iff, ProbabilityTheory.isProbDist_iff]
    refine ⟨⟨fun S ↦ by dsimp only [θ]; split_ifs <;> norm_num, ?_⟩, fun i ↦ ?_⟩
    · rw [hsum_pair]; norm_num [θ, hcard01]
    · rw [marginalProb_eq_sum_ite, hsum_pair]
      have h0_mem : (0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) := by decide
      have h1_mem : (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) := by decide
      have h0_nmem : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
      have h1_nmem : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
      fin_cases i
      · simp only [Fin.zero_eta, Finset.notMem_empty, ↓reduceIte, Finset.mem_singleton,
          h0_nmem, h0_mem]
        norm_num [θ, x, hcard01]
      · simp only [Fin.mk_one, Finset.notMem_empty, ↓reduceIte, Finset.mem_singleton,
          h1_nmem, h1_mem]
        norm_num [θ, x, hcard01]
  have hθ_exp : setExpectation f θ = 1 := by
    rw [setExpectation_def, hsum_pair]
    norm_num [θ, f, hcard01]
  have hcc : concaveClosure f x = 1 := by
    have hfeas1 : IsConcaveClosureDualFeasible f 1 0 := fun S ↦ by
      simp [f, modularEnvelope_def]
    have hobj1 : concaveClosureDualObj x 1 0 = 1 := by simp [concaveClosureDualObj_def]
    exact (concaveClosure_eq_of_mem_of_isConcaveClosureDualFeasible hθ_mem hfeas1
      (hθ_exp.trans hobj1.symm)).trans hθ_exp
  have hpw : pairwiseIndepExt f x = 3 / 4 := by
    have hf_eq : f = quadEnvelope 0 (fun _ ↦ 1) (fun _ _ ↦ -1) :=
      funext fun S ↦ (quadEnvelope_or_fin2_eq S).symm
    have hfeas2 : IsPairwiseIndepDualFeasible f 0 (fun _ ↦ 1) (fun _ _ ↦ -1) :=
      fun S ↦ (quadEnvelope_or_fin2_eq S).symm.le
    have hθ_ind : indepProdDist x ∈ pairwiseIndepDistSet x :=
      indepProdDist_mem_pairwiseIndepDistSet hx
    have hobj2 : pairwiseIndepDualObj x 0 (fun _ ↦ 1) (fun _ _ ↦ -1) = 3 / 4 := by
      have hP :
          ((Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun p ↦ p.1 < p.2)) = {(0, 1)} := by
        decide
      rw [pairwiseIndepDualObj_def, Fin.sum_univ_two, hP, Finset.sum_singleton]
      norm_num [x]
    have hexp2 : setExpectation f (indepProdDist x) =
        pairwiseIndepDualObj x 0 (fun _ ↦ 1) (fun _ _ ↦ -1) := by
      rw [hf_eq, setExpectation_quadEnvelope 0 (fun _ ↦ 1) (fun _ _ ↦ -1) hθ_ind]
    exact (pairwiseIndepExt_eq_of_mem_of_isPairwiseIndepDualFeasible hθ_ind hfeas2 hexp2).trans
      (hexp2.trans hobj2)
  exact ⟨hcc, hpw⟩

end Fin2Benchmark

end PaperLib.Optimization

end
