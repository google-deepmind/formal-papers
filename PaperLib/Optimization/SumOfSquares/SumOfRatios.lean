module

public import PaperLib.Optimization.SumOfSquares.PMILocalizing
public import Mathlib.Data.EReal.Operations

import Mathlib.Data.Finsupp.Encodable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Moment–SOS Hierarchy for Sum-of-Ratios Optimization over PMI Loci

This module develops the measure linear program (LP) reformulation and the
Bugarin–Henrion–Lasserre moment–SOS semidefinite programming (SDP) relaxation hierarchy for
minimizing $\sum_{\ell \in \iota} p_\ell(x) / q_\ell(x)$ over $K = \mathrm{basicClosedSet}(G)
\cap \mathrm{pmiSet}(Q)$: measure LP equivalence via Stone–Weierstrass, PMI localizing
monotonicity and uniform Archimedean bounds, asymptotic convergence, flat-extension atom
extraction and global optimality, and concrete optimality and sharpness witnesses.

## Main declarations

`sumOfRatiosEval`, `sumOfRatiosOpt`, `sumOfRatiosOptEReal`, `IsSumOfRatiosMeasFeasible`,
`sumOfRatiosMeasLP`, `sumOfRatiosMeasLPEReal`, `pmiHalfDegree`, `IsSumOfRatiosSDPFeasible`,
`sumOfRatiosSDP`, `sumOfRatiosSDPEReal`, `IsFlatSumOfRatios`,
`sumOfRatiosMeasLPEReal_eq_optEReal`, `tendsto_sumOfRatiosSDPEReal`,
`exists_global_optimal_atoms_of_isFlatSumOfRatios`.

## References

* Mohamed Abdalmoaty, Jared Miller, Mingzhou Yin, Roy S. Smith, *Frequency-Domain Identification
  of Discrete-Time Systems using Sum-of-Rational Optimization*, arXiv:2312.15722 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open MvPolynomial MeasureTheory
open scoped Matrix

namespace Optimization.SumOfSquares

/-! ### Core definitions: sum-of-ratios optimization, measure LP, and SDP hierarchy -/

section CoreDefs

variable {σ τ ι : Type*}

private lemma iInf₂_coe_eq_coe_sInf {α β : Type*} {P : α → β → Prop} (f : β → ℝ)
    (hne : ∃ a b, P a b) (hbdd : BddBelow {v : ℝ | ∃ a b, P a b ∧ v = f b}) :
    (⨅ (a) (b) (_ : P a b), (f b : EReal)) =
      ((sInf {v : ℝ | ∃ a b, P a b ∧ v = f b} : ℝ) : EReal) := by
  refine le_antisymm ?_ (le_iInf fun a ↦ le_iInf₂ fun b hab ↦
    EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨a, b, hab, rfl⟩))
  obtain ⟨a₀, b₀, hab₀⟩ := hne
  have hle {a b} (hab : P a b) :=
    (iInf_le (fun x ↦ ⨅ (y) (_ : P x y), (f y : EReal)) a).trans (iInf₂_le b hab)
  cases hval : (⨅ (a) (b) (_ : P a b), (f b : EReal)) with
  | bot => exact bot_le
  | top => exact absurd (hval ▸ hle hab₀) (not_le_of_gt (EReal.coe_lt_top _))
  | coe r => exact EReal.coe_le_coe_iff.mpr (le_csInf ⟨f b₀, a₀, b₀, hab₀, rfl⟩
      fun _ ⟨_, _, hab, hv⟩ ↦ EReal.coe_le_coe_iff.mp (hv ▸ hval ▸ hle hab))

/-- The sum-of-ratios objective `∑ ℓ : ι, eval x (p ℓ) / eval x (q ℓ)` evaluated at `x`. -/
noncomputable def sumOfRatiosEval [Fintype ι] (p q : ι → MvPolynomial σ ℝ) (x : σ → ℝ) : ℝ :=
  ∑ ℓ : ι, eval x (p ℓ) / eval x (q ℓ)

/-- Definitional formula for `Optimization.SumOfSquares.sumOfRatiosEval`. -/
theorem sumOfRatiosEval_def [Fintype ι] (p q : ι → MvPolynomial σ ℝ) :
    sumOfRatiosEval p q = fun x ↦ ∑ ℓ : ι, eval x (p ℓ) / eval x (q ℓ) := by rfl

/-- Evaluation formula for `Optimization.SumOfSquares.sumOfRatiosEval`. -/
@[simp, grind =] theorem sumOfRatiosEval_apply [Fintype ι] (p q : ι → MvPolynomial σ ℝ)
    (x : σ → ℝ) : sumOfRatiosEval p q x = ∑ ℓ : ι, eval x (p ℓ) / eval x (q ℓ) := by rfl

/-- The real-valued infimum `sInf (sumOfRatiosEval p q '' K)` over `K : Set (σ → ℝ)`. -/
noncomputable def sumOfRatiosOpt [Fintype ι] (p q : ι → MvPolynomial σ ℝ) (K : Set (σ → ℝ)) :
    ℝ := sInf (sumOfRatiosEval p q '' K)

/-- Definitional formula for `Optimization.SumOfSquares.sumOfRatiosOpt`. -/
theorem sumOfRatiosOpt_def [Fintype ι] (p q : ι → MvPolynomial σ ℝ) (K : Set (σ → ℝ)) :
    sumOfRatiosOpt p q K = sInf (sumOfRatiosEval p q '' K) := by rfl

/-- Any point `x ∈ K` gives an upper bound on `sumOfRatiosOpt p q K` when bounded below. -/
theorem sumOfRatiosOpt_le_eval [Fintype ι] {p q : ι → MvPolynomial σ ℝ} {K : Set (σ → ℝ)}
    (hbdd : BddBelow (sumOfRatiosEval p q '' K)) {x : σ → ℝ} (hx : x ∈ K) :
    sumOfRatiosOpt p q K ≤ sumOfRatiosEval p q x :=
  sumOfRatiosOpt_def p q K ▸ csInf_le hbdd ⟨x, hx, rfl⟩

/-- The extended-real infimum `⨅ x ∈ K, (sumOfRatiosEval p q x : EReal)` (`⊤` when `K = ∅`). -/
noncomputable def sumOfRatiosOptEReal [Fintype ι] (p q : ι → MvPolynomial σ ℝ) (K : Set (σ → ℝ)) :
    EReal := ⨅ x ∈ K, (sumOfRatiosEval p q x : EReal)

/-- Definitional formula for `Optimization.SumOfSquares.sumOfRatiosOptEReal`. -/
theorem sumOfRatiosOptEReal_def [Fintype ι] (p q : ι → MvPolynomial σ ℝ) (K : Set (σ → ℝ)) :
    sumOfRatiosOptEReal p q K = ⨅ x ∈ K, (sumOfRatiosEval p q x : EReal) := by rfl

/-- On an empty feasible set, `sumOfRatiosOptEReal` equals `⊤`. -/
@[simp] theorem sumOfRatiosOptEReal_empty [Fintype ι] (p q : ι → MvPolynomial σ ℝ) :
    sumOfRatiosOptEReal p q ∅ = ⊤ := by simp [sumOfRatiosOptEReal_def]

/-- Unconditional upper bound `sumOfRatiosOptEReal p q K ≤ (sumOfRatiosEval p q x : EReal)`. -/
theorem sumOfRatiosOptEReal_le_eval [Fintype ι] {p q : ι → MvPolynomial σ ℝ} {K : Set (σ → ℝ)}
    {x : σ → ℝ} (hx : x ∈ K) : sumOfRatiosOptEReal p q K ≤ (sumOfRatiosEval p q x : EReal) :=
  sumOfRatiosOptEReal_def p q K ▸ iInf₂_le x hx

/-- When `K.Nonempty` and `sumOfRatiosEval p q '' K` is bounded below, `sumOfRatiosOptEReal`
equals `(sumOfRatiosOpt p q K : EReal)`. -/
theorem sumOfRatiosOptEReal_eq_coe_sumOfRatiosOpt [Fintype ι] {p q : ι → MvPolynomial σ ℝ}
    {K : Set (σ → ℝ)} (hne : K.Nonempty) (hbdd : BddBelow (sumOfRatiosEval p q '' K)) :
    sumOfRatiosOptEReal p q K = (sumOfRatiosOpt p q K : EReal) := by
  have heq : {v : ℝ | ∃ (_ : Unit) (x : σ → ℝ), x ∈ K ∧ v = sumOfRatiosEval p q x} =
      sumOfRatiosEval p q '' K := by ext v; simp [eq_comm]
  rw [sumOfRatiosOptEReal_def, sumOfRatiosOpt_def, ← heq, show (⨅ x ∈ K, (sumOfRatiosEval p q x :
    EReal)) = ⨅ (_ : Unit) (x) (_ : x ∈ K), (sumOfRatiosEval p q x : EReal) from iInf_const.symm]
  exact iInf₂_coe_eq_coe_sInf (P := fun (_ : Unit) x ↦ x ∈ K) _ (let ⟨x, hx⟩ := hne; ⟨(), x, hx⟩)
    (heq ▸ hbdd)

/-- Measure LP feasibility on `(K, q)`: `μ` is a probability measure on `K`, each `ν ℓ` is a
finite measure on `K`, polynomials are integrable, and `∫ X^α * q ℓ d(ν ℓ) = ∫ X^α dμ`. -/
def IsSumOfRatiosMeasFeasible (K : Set (σ → ℝ)) (q : ι → MvPolynomial σ ℝ)
    (μ : Measure (σ → ℝ)) (ν : ι → Measure (σ → ℝ)) : Prop :=
  IsFiniteMeasure μ ∧ μ Kᶜ = 0 ∧ μ Set.univ = 1 ∧ (∀ r, Integrable (fun x ↦ eval x r) μ) ∧
  (∀ ℓ, IsFiniteMeasure (ν ℓ) ∧ (ν ℓ) Kᶜ = 0 ∧ ∀ r, Integrable (fun x ↦ eval x r) (ν ℓ)) ∧
  ∀ α ℓ, (∫ x, eval x (monomial α 1 * q ℓ) ∂(ν ℓ)) = ∫ x, eval x (monomial α 1) ∂μ

/-- Definitional formula for `Optimization.SumOfSquares.IsSumOfRatiosMeasFeasible`. -/
theorem isSumOfRatiosMeasFeasible_def (K : Set (σ → ℝ)) (q : ι → MvPolynomial σ ℝ)
    (μ : Measure (σ → ℝ)) (ν : ι → Measure (σ → ℝ)) : IsSumOfRatiosMeasFeasible K q μ ν =
    (IsFiniteMeasure μ ∧ μ Kᶜ = 0 ∧ μ Set.univ = 1 ∧ (∀ r, Integrable (fun x ↦ eval x r) μ) ∧
      (∀ ℓ, IsFiniteMeasure (ν ℓ) ∧ (ν ℓ) Kᶜ = 0 ∧ ∀ r, Integrable (fun x ↦ eval x r) (ν ℓ)) ∧
      ∀ α ℓ, (∫ x, eval x (monomial α 1 * q ℓ) ∂(ν ℓ)) = ∫ x, eval x (monomial α 1) ∂μ) := by rfl

/-- Characterization of `Optimization.SumOfSquares.IsSumOfRatiosMeasFeasible`. -/
@[simp, grind =] theorem isSumOfRatiosMeasFeasible_iff {K q μ ν} :
    IsSumOfRatiosMeasFeasible (σ := σ) (ι := ι) K q μ ν ↔ IsFiniteMeasure μ ∧ μ Kᶜ = 0 ∧
      μ Set.univ = 1 ∧ (∀ r, Integrable (fun x ↦ eval x r) μ) ∧ (∀ ℓ, IsFiniteMeasure (ν ℓ) ∧
      (ν ℓ) Kᶜ = 0 ∧ ∀ r, Integrable (fun x ↦ eval x r) (ν ℓ)) ∧
      ∀ α ℓ, (∫ x, eval x (monomial α 1 * q ℓ) ∂(ν ℓ)) = ∫ x, eval x (monomial α 1) ∂μ := by rfl

private lemma poly_eq_sum_smul_monomial {σ : Type*} (f : MvPolynomial σ ℝ) :
    f = ∑ α ∈ f.support, f.coeff α • monomial α (1 : ℝ) :=
  (f.as_sum).trans (Finset.sum_congr rfl fun _ _ ↦ by rw [smul_monomial, smul_eq_mul, mul_one])

/-- By linearity, moment-matching in `IsSumOfRatiosMeasFeasible` extends to all polynomials. -/
theorem IsSumOfRatiosMeasFeasible.integral_mul {K : Set (σ → ℝ)} {q : ι → MvPolynomial σ ℝ}
    {μ : Measure (σ → ℝ)} {ν : ι → Measure (σ → ℝ)}
    (hfeas : IsSumOfRatiosMeasFeasible K q μ ν) (r : MvPolynomial σ ℝ) (ℓ : ι) :
    (∫ x, eval x (r * q ℓ) ∂(ν ℓ)) = ∫ x, eval x r ∂μ := by
  rcases isSumOfRatiosMeasFeasible_iff.mp hfeas with ⟨_, _, _, hIntμ, hν, hmom⟩
  induction r using MvPolynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => simp only [add_mul, map_add]; rw [integral_add ((hν ℓ).2.2 _)
      ((hν ℓ).2.2 _), integral_add (hIntμ _) (hIntμ _), hp₁, hp₂]
  | monomial α c =>
      rw [show monomial α c = C c * monomial α 1 by rw [C_mul_monomial, mul_one], mul_assoc]
      simp only [map_mul, eval_C, integral_const_mul]; simp only [← eval_mul]; rw [hmom]

/-- The measure LP objective `∑ ℓ : ι, ∫ x, eval x (p ℓ) ∂(ν ℓ)`. -/
noncomputable def sumOfRatiosMeasObj [Fintype ι] (p : ι → MvPolynomial σ ℝ)
    (ν : ι → Measure (σ → ℝ)) : ℝ := ∑ ℓ : ι, ∫ x, eval x (p ℓ) ∂(ν ℓ)

/-- Definitional formula for `Optimization.SumOfSquares.sumOfRatiosMeasObj`. -/
theorem sumOfRatiosMeasObj_def [Fintype ι] (p : ι → MvPolynomial σ ℝ) :
    sumOfRatiosMeasObj p = fun ν ↦ ∑ ℓ : ι, ∫ x, eval x (p ℓ) ∂(ν ℓ) := by rfl

/-- Evaluation formula for `Optimization.SumOfSquares.sumOfRatiosMeasObj`. -/
@[simp, grind =] theorem sumOfRatiosMeasObj_apply [Fintype ι] (p : ι → MvPolynomial σ ℝ)
    (ν : ι → Measure (σ → ℝ)) :
    sumOfRatiosMeasObj p ν = ∑ ℓ : ι, ∫ x, eval x (p ℓ) ∂(ν ℓ) := by rfl

/-- The real-valued optimal value `p^*` of the measure LP over `K`. -/
noncomputable def sumOfRatiosMeasLP [Fintype ι] (p q : ι → MvPolynomial σ ℝ) (K : Set (σ → ℝ)) :
    ℝ := sInf {v | ∃ μ ν, IsSumOfRatiosMeasFeasible K q μ ν ∧ v = sumOfRatiosMeasObj p ν}

/-- Definitional formula for `Optimization.SumOfSquares.sumOfRatiosMeasLP`. -/
theorem sumOfRatiosMeasLP_def [Fintype ι] (p q : ι → MvPolynomial σ ℝ) (K : Set (σ → ℝ)) :
    sumOfRatiosMeasLP p q K =
      sInf {v | ∃ μ ν, IsSumOfRatiosMeasFeasible K q μ ν ∧ v = sumOfRatiosMeasObj p ν} := by rfl

/-- The extended-real optimal value of the measure LP over `K`. -/
noncomputable def sumOfRatiosMeasLPEReal [Fintype ι] (p q : ι → MvPolynomial σ ℝ)
    (K : Set (σ → ℝ)) : EReal :=
  ⨅ (μ) (ν) (_ : IsSumOfRatiosMeasFeasible K q μ ν), (sumOfRatiosMeasObj p ν : EReal)

/-- Definitional formula for `Optimization.SumOfSquares.sumOfRatiosMeasLPEReal`. -/
theorem sumOfRatiosMeasLPEReal_def [Fintype ι] (p q : ι → MvPolynomial σ ℝ) (K : Set (σ → ℝ)) :
    sumOfRatiosMeasLPEReal p q K = ⨅ (μ) (ν) (_ : IsSumOfRatiosMeasFeasible K q μ ν),
      (sumOfRatiosMeasObj p ν : EReal) := by rfl

/-- On `∅`, no measure LP tuple is feasible, so `sumOfRatiosMeasLPEReal` equals `⊤`. -/
@[simp] theorem sumOfRatiosMeasLPEReal_empty [Fintype ι] (p q : ι → MvPolynomial σ ℝ) :
    sumOfRatiosMeasLPEReal p q ∅ = ⊤ := sumOfRatiosMeasLPEReal_def p q ∅ ▸ iInf_eq_top.mpr fun μ ↦
  iInf_eq_top.mpr fun _ ↦ iInf_eq_top.mpr fun hf ↦ let hf' := isSumOfRatiosMeasFeasible_iff.mp hf
    absurd ((by simpa using hf'.2.1 : μ Set.univ = 0).symm.trans hf'.2.2.1) zero_ne_one

/-- Any measure-LP feasible `(μ, ν)` yields an upper bound on `sumOfRatiosMeasLPEReal`. -/
theorem sumOfRatiosMeasLPEReal_le_measObj [Fintype ι] {p q : ι → MvPolynomial σ ℝ}
    {K : Set (σ → ℝ)} {μ : Measure (σ → ℝ)} {ν : ι → Measure (σ → ℝ)}
    (hfeas : IsSumOfRatiosMeasFeasible K q μ ν) :
    sumOfRatiosMeasLPEReal p q K ≤ (sumOfRatiosMeasObj p ν : EReal) :=
  sumOfRatiosMeasLPEReal_def p q K ▸ iInf_le_of_le μ (iInf₂_le ν hfeas)

/-- When feasible and bounded below, `sumOfRatiosMeasLPEReal = (sumOfRatiosMeasLP : EReal)`. -/
theorem sumOfRatiosMeasLPEReal_eq_coe_sumOfRatiosMeasLP [Fintype ι]
    {p q : ι → MvPolynomial σ ℝ} {K : Set (σ → ℝ)}
    (hne : ∃ μ ν, IsSumOfRatiosMeasFeasible K q μ ν) (hbdd : BddBelow
      {v | ∃ μ ν, IsSumOfRatiosMeasFeasible K q μ ν ∧ v = sumOfRatiosMeasObj p ν}) :
    sumOfRatiosMeasLPEReal p q K = (sumOfRatiosMeasLP p q K : EReal) :=
  sumOfRatiosMeasLPEReal_def p q K ▸ sumOfRatiosMeasLP_def p q K ▸
    iInf₂_coe_eq_coe_sInf (sumOfRatiosMeasObj p) hne hbdd

/-- The maximum entry half-degree ceiling `max_{i, j} ⌈deg(Q i j) / 2⌉` of `Q`. -/
noncomputable def pmiHalfDegree [Fintype τ] (Q : Matrix τ τ (MvPolynomial σ ℝ)) : ℕ :=
  Finset.univ.sup fun p : τ × τ ↦ polyHalfDegree (Q p.1 p.2)

/-- Definitional formula for `Optimization.SumOfSquares.pmiHalfDegree`. -/
theorem pmiHalfDegree_def [Fintype τ] (Q : Matrix τ τ (MvPolynomial σ ℝ)) :
    pmiHalfDegree Q = Finset.univ.sup fun p : τ × τ ↦ polyHalfDegree (Q p.1 p.2) := by rfl

/-- The zero polynomial matrix has `pmiHalfDegree 0 = 0`. -/
@[simp] theorem pmiHalfDegree_zero [Fintype τ] :
    pmiHalfDegree (0 : Matrix τ τ (MvPolynomial σ ℝ)) = 0 := by simp [pmiHalfDegree_def]

/-- Over an empty index type `[IsEmpty τ]`, `pmiHalfDegree Q = 0`. -/
@[simp] theorem pmiHalfDegree_empty [Fintype τ] [IsEmpty τ]
    (Q : Matrix τ τ (MvPolynomial σ ℝ)) : pmiHalfDegree Q = 0 := by simp [pmiHalfDegree_def]

/-- Characterization of `pmiHalfDegree Q ≤ d` in terms of all matrix entries. -/
theorem pmiHalfDegree_le_iff [Fintype τ] {Q : Matrix τ τ (MvPolynomial σ ℝ)} {d : ℕ} :
    pmiHalfDegree Q ≤ d ↔ ∀ i j : τ, polyHalfDegree (Q i j) ≤ d :=
  (pmiHalfDegree_def Q ▸ Finset.sup_le_iff).trans ⟨fun h i j ↦ h (i, j) (Finset.mem_univ _),
    fun h ⟨i, j⟩ _ ↦ h i j⟩

/-- Every scalarization `pmiScalarPoly Q w` has half-degree at most `pmiHalfDegree Q`. -/
theorem pmiScalarPoly_halfDegree_le_pmiHalfDegree [Fintype τ]
    (Q : Matrix τ τ (MvPolynomial σ ℝ)) (w : τ → ℝ) :
    polyHalfDegree (pmiScalarPoly Q w) ≤ pmiHalfDegree Q := pmiScalarPoly_halfDegree_le Q w

/-- Feasibility of the order-`d` sum-of-ratios SDP relaxation for `(s, G, Q, q)`. -/
def IsSumOfRatiosSDPFeasible [Fintype τ] (d : ℕ) (s : ι → ℕ) (G : Set (MvPolynomial σ ℝ))
    (Q : Matrix τ τ (MvPolynomial σ ℝ)) (q : ι → MvPolynomial σ ℝ)
    (L_μ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (L_ν : ι → MvPolynomial σ ℝ →ₗ[ℝ] ℝ) : Prop :=
  L_μ 1 = 1 ∧ (momentMatrix d L_μ).PosSemidef ∧
  (∀ g ∈ G, polyHalfDegree g ≤ d → (localizingMatrix (d - polyHalfDegree g) g L_μ).PosSemidef) ∧
  (pmiHalfDegree Q ≤ d → (pmiLocalizingMatrix (d - pmiHalfDegree Q) Q L_μ).PosSemidef) ∧
  (∀ ℓ, (momentMatrix (d + s ℓ) (L_ν ℓ)).PosSemidef ∧ (∀ g ∈ G, polyHalfDegree g ≤ d + s ℓ →
    (localizingMatrix (d + s ℓ - polyHalfDegree g) g (L_ν ℓ)).PosSemidef) ∧ (pmiHalfDegree Q ≤
    d + s ℓ → (pmiLocalizingMatrix (d + s ℓ - pmiHalfDegree Q) Q (L_ν ℓ)).PosSemidef)) ∧
  ∀ ℓ (α : BoundedDegreeIndex σ (2 * d)), L_ν ℓ (monomial α.val 1 * q ℓ) = L_μ (monomial α.val 1)

/-- Definitional formula for `Optimization.SumOfSquares.IsSumOfRatiosSDPFeasible`. -/
theorem isSumOfRatiosSDPFeasible_def [Fintype τ] (d : ℕ) (s : ι → ℕ) (G : Set (MvPolynomial σ ℝ))
    (Q : Matrix τ τ (MvPolynomial σ ℝ)) (q : ι → MvPolynomial σ ℝ)
    (L_μ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (L_ν : ι → MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    IsSumOfRatiosSDPFeasible d s G Q q L_μ L_ν = (L_μ 1 = 1 ∧ (momentMatrix d L_μ).PosSemidef ∧
      (∀ g ∈ G, polyHalfDegree g ≤ d → (localizingMatrix (d - polyHalfDegree g) g L_μ).PosSemidef)
      ∧ (pmiHalfDegree Q ≤ d → (pmiLocalizingMatrix (d - pmiHalfDegree Q) Q L_μ).PosSemidef) ∧
      (∀ ℓ, (momentMatrix (d + s ℓ) (L_ν ℓ)).PosSemidef ∧ (∀ g ∈ G, polyHalfDegree g ≤ d + s ℓ →
        (localizingMatrix (d + s ℓ - polyHalfDegree g) g (L_ν ℓ)).PosSemidef) ∧ (pmiHalfDegree Q ≤
        d + s ℓ → (pmiLocalizingMatrix (d + s ℓ - pmiHalfDegree Q) Q (L_ν ℓ)).PosSemidef)) ∧
      ∀ ℓ (α : BoundedDegreeIndex σ (2 * d)),
        L_ν ℓ (monomial α.val 1 * q ℓ) = L_μ (monomial α.val 1)) := by rfl

/-- Characterization of `Optimization.SumOfSquares.IsSumOfRatiosSDPFeasible`. -/
@[simp, grind =] theorem isSumOfRatiosSDPFeasible_iff [Fintype τ] {d s G Q q L_μ L_ν} :
    IsSumOfRatiosSDPFeasible (σ := σ) (τ := τ) (ι := ι) d s G Q q L_μ L_ν ↔ L_μ 1 = 1 ∧
      (momentMatrix d L_μ).PosSemidef ∧ (∀ g ∈ G, polyHalfDegree g ≤ d →
        (localizingMatrix (d - polyHalfDegree g) g L_μ).PosSemidef) ∧ (pmiHalfDegree Q ≤ d →
        (pmiLocalizingMatrix (d - pmiHalfDegree Q) Q L_μ).PosSemidef) ∧ (∀ ℓ,
        (momentMatrix (d + s ℓ) (L_ν ℓ)).PosSemidef ∧ (∀ g ∈ G, polyHalfDegree g ≤ d + s ℓ →
          (localizingMatrix (d + s ℓ - polyHalfDegree g) g (L_ν ℓ)).PosSemidef) ∧
          (pmiHalfDegree Q ≤ d + s ℓ → (pmiLocalizingMatrix (d + s ℓ - pmiHalfDegree Q) Q
            (L_ν ℓ)).PosSemidef)) ∧ ∀ ℓ (α : BoundedDegreeIndex σ (2 * d)),
        L_ν ℓ (monomial α.val 1 * q ℓ) = L_μ (monomial α.val 1) := by rfl

/-- The SDP relaxation objective `∑ ℓ : ι, L_ν ℓ (p ℓ)`. -/
noncomputable def sumOfRatiosSDPObj [Fintype ι] (p : ι → MvPolynomial σ ℝ)
    (L_ν : ι → MvPolynomial σ ℝ →ₗ[ℝ] ℝ) : ℝ := ∑ ℓ : ι, L_ν ℓ (p ℓ)

/-- Definitional formula for `Optimization.SumOfSquares.sumOfRatiosSDPObj`. -/
theorem sumOfRatiosSDPObj_def [Fintype ι] (p : ι → MvPolynomial σ ℝ) :
    sumOfRatiosSDPObj p = fun L_ν ↦ ∑ ℓ : ι, L_ν ℓ (p ℓ) := by rfl

/-- Evaluation formula for `Optimization.SumOfSquares.sumOfRatiosSDPObj`. -/
@[simp, grind =] theorem sumOfRatiosSDPObj_apply [Fintype ι] (p : ι → MvPolynomial σ ℝ)
    (L_ν : ι → MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    sumOfRatiosSDPObj p L_ν = ∑ ℓ : ι, L_ν ℓ (p ℓ) := by rfl

/-- The real-valued order-`d` SDP lower bound `p^*_d`. -/
noncomputable def sumOfRatiosSDP [Fintype τ] [Fintype ι] (p q : ι → MvPolynomial σ ℝ)
    (G : Set (MvPolynomial σ ℝ)) (Q : Matrix τ τ (MvPolynomial σ ℝ)) (d : ℕ) (s : ι → ℕ) : ℝ :=
  sInf {v | ∃ L_μ L_ν, IsSumOfRatiosSDPFeasible d s G Q q L_μ L_ν ∧ v = sumOfRatiosSDPObj p L_ν}

/-- Definitional formula for `Optimization.SumOfSquares.sumOfRatiosSDP`. -/
theorem sumOfRatiosSDP_def [Fintype τ] [Fintype ι] (p q : ι → MvPolynomial σ ℝ)
    (G : Set (MvPolynomial σ ℝ)) (Q : Matrix τ τ (MvPolynomial σ ℝ)) (d : ℕ) (s : ι → ℕ) :
    sumOfRatiosSDP p q G Q d s = sInf {v | ∃ L_μ L_ν,
      IsSumOfRatiosSDPFeasible d s G Q q L_μ L_ν ∧ v = sumOfRatiosSDPObj p L_ν} := by rfl

/-- The extended-real order-`d` SDP lower bound (`⊤` when infeasible). -/
noncomputable def sumOfRatiosSDPEReal [Fintype τ] [Fintype ι] (p q : ι → MvPolynomial σ ℝ)
    (G : Set (MvPolynomial σ ℝ)) (Q : Matrix τ τ (MvPolynomial σ ℝ)) (d : ℕ) (s : ι → ℕ) :
    EReal := ⨅ L_μ, ⨅ L_ν, ⨅ (_ : IsSumOfRatiosSDPFeasible d s G Q q L_μ L_ν),
  (sumOfRatiosSDPObj p L_ν : EReal)

/-- Definitional formula for `Optimization.SumOfSquares.sumOfRatiosSDPEReal`. -/
theorem sumOfRatiosSDPEReal_def [Fintype τ] [Fintype ι] (p q : ι → MvPolynomial σ ℝ)
    (G : Set (MvPolynomial σ ℝ)) (Q : Matrix τ τ (MvPolynomial σ ℝ)) (d : ℕ) (s : ι → ℕ) :
    sumOfRatiosSDPEReal p q G Q d s = ⨅ L_μ, ⨅ L_ν, ⨅ (_ : IsSumOfRatiosSDPFeasible d s G Q q
      L_μ L_ν), (sumOfRatiosSDPObj p L_ν : EReal) := by rfl

/-- Any order-`d` SDP-feasible pair `(L_μ, L_ν)` gives an upper bound on `sumOfRatiosSDPEReal`. -/
theorem sumOfRatiosSDPEReal_le_sdpObj [Fintype τ] [Fintype ι] {p q : ι → MvPolynomial σ ℝ}
    {G : Set (MvPolynomial σ ℝ)} {Q : Matrix τ τ (MvPolynomial σ ℝ)} {d : ℕ} {s : ι → ℕ}
    {L_μ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {L_ν : ι → MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hfeas : IsSumOfRatiosSDPFeasible d s G Q q L_μ L_ν) :
    sumOfRatiosSDPEReal p q G Q d s ≤ (sumOfRatiosSDPObj p L_ν : EReal) :=
  sumOfRatiosSDPEReal_def p q G Q d s ▸ iInf_le_of_le L_μ (iInf₂_le L_ν hfeas)

/-- When SDP is feasible and bounded below, `sumOfRatiosSDPEReal = (sumOfRatiosSDP : EReal)`. -/
theorem sumOfRatiosSDPEReal_eq_coe_sumOfRatiosSDP [Fintype τ] [Fintype ι]
    {p q : ι → MvPolynomial σ ℝ} {G : Set (MvPolynomial σ ℝ)} {Q : Matrix τ τ (MvPolynomial σ ℝ)}
    {d : ℕ} {s : ι → ℕ} (hne : ∃ L_μ L_ν, IsSumOfRatiosSDPFeasible d s G Q q L_μ L_ν)
    (hbdd : BddBelow {v | ∃ L_μ L_ν, IsSumOfRatiosSDPFeasible d s G Q q L_μ L_ν ∧
      v = sumOfRatiosSDPObj p L_ν}) :
    sumOfRatiosSDPEReal p q G Q d s = (sumOfRatiosSDP p q G Q d s : EReal) :=
  sumOfRatiosSDPEReal_def p q G Q d s ▸ sumOfRatiosSDP_def p q G Q d s ▸
    iInf₂_coe_eq_coe_sInf (sumOfRatiosSDPObj p) hne hbdd

/-- Joint flatness condition `IsFlatSumOfRatios d k s L_μ L_ν`. -/
def IsFlatSumOfRatios [Fintype σ] (d k : ℕ) (s : ι → ℕ)
    (L_μ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (L_ν : ι → MvPolynomial σ ℝ →ₗ[ℝ] ℝ) : Prop :=
  IsFlatMomentMatrix d k L_μ ∧ ∀ ℓ, IsFlatMomentMatrix (d + s ℓ) k (L_ν ℓ) ∧
    (momentMatrix (d + s ℓ) (L_ν ℓ)).rank = (momentMatrix d L_μ).rank

/-- Definitional formula for `Optimization.SumOfSquares.IsFlatSumOfRatios`. -/
theorem isFlatSumOfRatios_def [Fintype σ] (d k : ℕ) (s : ι → ℕ) (L_μ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (L_ν : ι → MvPolynomial σ ℝ →ₗ[ℝ] ℝ) : IsFlatSumOfRatios d k s L_μ L_ν =
    (IsFlatMomentMatrix d k L_μ ∧ ∀ ℓ, IsFlatMomentMatrix (d + s ℓ) k (L_ν ℓ) ∧
      (momentMatrix (d + s ℓ) (L_ν ℓ)).rank = (momentMatrix d L_μ).rank) := by rfl

/-- Characterization of `Optimization.SumOfSquares.IsFlatSumOfRatios`. -/
@[simp, grind =] theorem isFlatSumOfRatios_iff [Fintype σ] {d k s L_μ L_ν} :
    IsFlatSumOfRatios (σ := σ) (ι := ι) d k s L_μ L_ν ↔ IsFlatMomentMatrix d k L_μ ∧ ∀ ℓ,
      IsFlatMomentMatrix (d + s ℓ) k (L_ν ℓ) ∧
        (momentMatrix (d + s ℓ) (L_ν ℓ)).rank = (momentMatrix d L_μ).rank := by rfl

end CoreDefs

/-! ### Dirac feasibility and measure LP equivalence -/

section MeasureLP

variable {σ ι : Type*}

/-- At `x ∈ K` with `0 < eval x (q ℓ)`, `(dirac x, fun ℓ ↦ (eval x (q ℓ))⁻¹ • dirac x)` is
measure-LP feasible with objective `sumOfRatiosEval p q x`. -/
theorem isSumOfRatiosMeasFeasible_dirac [MeasurableSingletonClass (σ → ℝ)] [Fintype ι]
    {p q : ι → MvPolynomial σ ℝ} {K : Set (σ → ℝ)} {x : σ → ℝ} (hx : x ∈ K)
    (hq : ∀ ℓ : ι, 0 < eval x (q ℓ)) :
    let μ : Measure (σ → ℝ) := Measure.dirac x
    let ν : ι → Measure (σ → ℝ) := fun ℓ ↦ ENNReal.ofReal (eval x (q ℓ))⁻¹ • Measure.dirac x
    IsSumOfRatiosMeasFeasible K q μ ν ∧ sumOfRatiosMeasObj p ν = sumOfRatiosEval p q x :=
  have hinv (ℓ : ι) : 0 ≤ (eval x (q ℓ))⁻¹ := (inv_pos.mpr (hq ℓ)).le
  ⟨⟨inferInstance, by simp [Measure.dirac_apply, hx], Measure.dirac_apply_of_mem (Set.mem_univ x),
    fun _ ↦ integrable_dirac (by simp), fun ℓ ↦ ⟨⟨by simp [ENNReal.ofReal_lt_top]⟩,
      by simp [Measure.dirac_apply, hx], fun _ ↦ (integrable_dirac (by simp)).smul_measure
      ENNReal.ofReal_ne_top⟩, fun α ℓ ↦ by simp only [integral_smul_measure,
        ENNReal.toReal_ofReal (hinv ℓ), smul_eq_mul, integral_dirac, map_mul]; field_simp
        [(hq ℓ).ne']⟩, by simp [sumOfRatiosMeasObj_apply, sumOfRatiosEval_apply,
          ENNReal.toReal_ofReal (hinv _), div_eq_mul_inv, mul_comm]⟩

/-- Upper bound `sumOfRatiosMeasLPEReal p q K ≤ (sumOfRatiosEval p q x : EReal)` for any
`x ∈ K` with positive denominators, without global positivity on `K`. -/
theorem sumOfRatiosMeasLPEReal_le_eval [MeasurableSingletonClass (σ → ℝ)] [Fintype ι]
    {p q : ι → MvPolynomial σ ℝ} {K : Set (σ → ℝ)} {x : σ → ℝ} (hx : x ∈ K)
    (hq : ∀ ℓ : ι, 0 < eval x (q ℓ)) :
    sumOfRatiosMeasLPEReal p q K ≤ (sumOfRatiosEval p q x : EReal) :=
  let ⟨hf, hobj⟩ := isSumOfRatiosMeasFeasible_dirac (p := p) hx hq
  hobj ▸ sumOfRatiosMeasLPEReal_le_measObj (p := p) hf

/-- Under `BddBelow`, `sumOfRatiosMeasLP p q K ≤ sumOfRatiosEval p q x` for any `x ∈ K` with
positive denominators, without global positivity on `K`. -/
theorem sumOfRatiosMeasLP_le_eval [MeasurableSingletonClass (σ → ℝ)] [Fintype ι]
    {p q : ι → MvPolynomial σ ℝ} {K : Set (σ → ℝ)}
    (hbdd : BddBelow {v | ∃ μ ν, IsSumOfRatiosMeasFeasible K q μ ν ∧ v = sumOfRatiosMeasObj p ν})
    {x : σ → ℝ} (hx : x ∈ K) (hq : ∀ ℓ : ι, 0 < eval x (q ℓ)) :
    sumOfRatiosMeasLP p q K ≤ sumOfRatiosEval p q x :=
  let ⟨hf, hobj⟩ := isSumOfRatiosMeasFeasible_dirac (p := p) hx hq
  sumOfRatiosMeasLP_def p q K ▸ hobj ▸ csInf_le hbdd ⟨_, _, hf, rfl⟩

/-- Without global positivity on `K`, `sumOfRatiosMeasLPEReal` lies below `sumOfRatiosOptEReal`
over `{x ∈ K | ∀ ℓ, 0 < eval x (q ℓ)}`. -/
theorem sumOfRatiosMeasLPEReal_le_of_pos_point [MeasurableSingletonClass (σ → ℝ)] [Fintype ι]
    (p q : ι → MvPolynomial σ ℝ) (K : Set (σ → ℝ)) :
    sumOfRatiosMeasLPEReal p q K ≤ sumOfRatiosOptEReal p q {x ∈ K | ∀ ℓ : ι, 0 < eval x (q ℓ)} :=
  sumOfRatiosOptEReal_def p q _ ▸ le_iInf₂ fun _ hx ↦ sumOfRatiosMeasLPEReal_le_eval hx.1 hx.2

/-- Without global positivity on `K`, when bounded below and `{x ∈ K | ∀ ℓ, 0 < eval x (q ℓ)}`
is nonempty, `sumOfRatiosMeasLP p q K ≤ sumOfRatiosOpt p q {x ∈ K | ∀ ℓ, 0 < eval x (q ℓ)}`. -/
theorem sumOfRatiosMeasLP_le_of_pos_point [MeasurableSingletonClass (σ → ℝ)] [Fintype ι]
    {p q : ι → MvPolynomial σ ℝ} {K : Set (σ → ℝ)}
    (hne : ({x ∈ K | ∀ ℓ : ι, 0 < eval x (q ℓ)}).Nonempty)
    (hbdd : BddBelow {v | ∃ μ ν, IsSumOfRatiosMeasFeasible K q μ ν ∧
      v = sumOfRatiosMeasObj p ν}) :
    sumOfRatiosMeasLP p q K ≤ sumOfRatiosOpt p q {x ∈ K | ∀ ℓ : ι, 0 < eval x (q ℓ)} :=
  sumOfRatiosOpt_def p q _ ▸ le_csInf (hne.image _) fun _ ⟨_, hx, hv⟩ ↦
    hv ▸ sumOfRatiosMeasLP_le_eval hbdd hx.1 hx.2

private lemma exists_poly_approx_continuousOn_compact {σ : Type*} {K : Set (σ → ℝ)}
    (hK : IsCompact K) (f : C(σ → ℝ, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : MvPolynomial σ ℝ, ∀ x ∈ K, |eval x r - f x| < ε :=
  let φ : MvPolynomial σ ℝ →ₐ[ℝ] C(σ → ℝ, ℝ) :=
    { toFun := fun p ↦ ⟨fun x ↦ eval x p, p.continuous_eval⟩
      map_one' := by ext; simp, map_mul' := fun _ _ ↦ by ext; simp, map_zero' := by ext; simp,
      map_add' := fun _ _ ↦ by ext; simp, commutes' := fun _ ↦ by ext; simp }
  let ⟨_, ⟨r, rfl⟩, hrg⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      (A := φ.range) (fun _ _ hxy ↦ let ⟨i, hi⟩ := Function.ne_iff.mp hxy
        ⟨φ (X i), ⟨_, ⟨X i, rfl⟩, rfl⟩, by simpa [φ] using hi⟩) f hK hε
  ⟨r, fun x hx ↦ by simpa [Real.norm_eq_abs, φ] using hrg x hx⟩

private lemma continuousMap_div_of_isCompact_of_pos {σ : Type*} {K : Set (σ → ℝ)}
    (hKne : K.Nonempty) (hK : IsCompact K) (p q : MvPolynomial σ ℝ) (hq : ∀ x ∈ K, 0 < eval x q) :
    ∃ f : C(σ → ℝ, ℝ), ∀ x ∈ K, f x = eval x p / eval x q :=
  let ⟨x₀, hx₀, hx₀_min⟩ := hK.exists_isMinOn hKne q.continuous_eval.continuousOn
  ⟨⟨fun x ↦ eval x p / max (eval x q) (eval x₀ q), p.continuous_eval.div
      (q.continuous_eval.max continuous_const)
      fun _ ↦ (lt_of_lt_of_le (hq x₀ hx₀) (le_max_right _ _)).ne'⟩,
    fun _ hx ↦ by dsimp; rw [max_eq_left (hx₀_min hx)]⟩

private lemma integrable_continuousMap_of_isCompact {σ : Type*} [Finite σ] {K : Set (σ → ℝ)}
    (hK : IsCompact K) {μ : Measure (σ → ℝ)} [IsFiniteMeasure μ] (hμKc : μ Kᶜ = 0)
    (f : C(σ → ℝ, ℝ)) : Integrable f μ := by
  rcases K.eq_empty_or_nonempty with rfl | _
  · simp [Measure.measure_univ_eq_zero.mp (by simpa using hμKc)]
  · obtain ⟨Mf, hMf⟩ := (hK.image f.continuous.abs).bddAbove
    exact (integrable_const Mf).mono' f.continuous.aestronglyMeasurable
      ((ae_iff.mpr hμKc).mono fun x hx ↦ (Real.norm_eq_abs _).trans_le (hMf ⟨x, hx, rfl⟩))

private lemma nonempty_of_meas_prob {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {K : Set α} (hKc : μ Kᶜ = 0) (h1 : μ Set.univ = 1) : K.Nonempty :=
  Set.ne_empty_iff_nonempty.mp fun h ↦
    absurd ((by simpa [h] using hKc : μ Set.univ = 0).symm.trans h1) zero_ne_one

/-- On a compact set `K` in finitely many variables with `0 < eval x (q ℓ)`, any measure-LP
feasible `(μ, ν)` satisfies `∫ eval x (p ℓ) ∂(ν ℓ) = ∫ eval x (p ℓ) / eval x (q ℓ) ∂μ`. -/
theorem integral_eq_integral_div_of_isSumOfRatiosMeasFeasible [Finite σ]
    {p q : ι → MvPolynomial σ ℝ} {K : Set (σ → ℝ)} (hK : IsCompact K)
    (hq : ∀ x ∈ K, ∀ ℓ : ι, 0 < eval x (q ℓ)) {μ : Measure (σ → ℝ)} {ν : ι → Measure (σ → ℝ)}
    (hfeas : IsSumOfRatiosMeasFeasible K q μ ν) (ℓ : ι) :
    ∫ x, eval x (p ℓ) ∂(ν ℓ) = ∫ x, eval x (p ℓ) / eval x (q ℓ) ∂μ := by
  rcases isSumOfRatiosMeasFeasible_iff.mp hfeas with ⟨_, hμKc, hμ1, hIntμ, hν, _⟩
  rcases hν ℓ with ⟨_, hνKc, hIntν⟩
  obtain ⟨f, hf_eq⟩ := continuousMap_div_of_isCompact_of_pos (nonempty_of_meas_prob hμKc hμ1)
    hK (p ℓ) (q ℓ) (hq · · ℓ)
  obtain ⟨Mq, hMq⟩ := (hK.image (q ℓ).continuous_eval.abs).bddAbove
  have haeμ : ∀ᵐ x ∂μ, x ∈ K := ae_iff.mpr hμKc
  have hf_int := integrable_continuousMap_of_isCompact hK hμKc f
  rw [integral_congr_ae (haeμ.mono fun x hx ↦ (hf_eq x hx).symm)]
  refine sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (abs_nonneg _)))
  set C := max Mq 0 * (ν ℓ).real Set.univ + 1; have hC : 0 < C := by positivity
  obtain ⟨r, hr⟩ := exists_poly_approx_continuousOn_compact hK f (div_pos hε hC)
  have hint1 : |∫ x, (eval x (p ℓ) - eval x (r * q ℓ)) ∂(ν ℓ)| ≤ (ε / C) * max Mq 0 *
      (ν ℓ).real Set.univ := abs_integral_le_integral_abs.trans <| (integral_mono_ae
    ((hIntν _).sub (hIntν _)).abs (integrable_const _) <| (ae_iff.mpr hνKc).mono fun x hx ↦ by
      simp only [Pi.sub_apply, map_mul]
      rw [show eval x (p ℓ) = f x * eval x (q ℓ) from by
        rw [hf_eq x hx, div_mul_cancel₀ _ (hq x hx ℓ).ne'], ← sub_mul, abs_mul, abs_sub_comm]
      exact mul_le_mul (hr x hx).le ((hMq ⟨x, hx, rfl⟩).trans (le_max_left Mq 0))
        (abs_nonneg _) (div_pos hε hC).le).trans_eq (by rw [integral_const, smul_eq_mul]; ring)
  have hint2 : |∫ x, (eval x r - f x) ∂μ| ≤ ε / C := abs_integral_le_integral_abs.trans <|
    (integral_mono_ae ((hIntμ _).sub hf_int).abs (integrable_const _) (haeμ.mono fun x hx ↦
      (hr x hx).le)).trans_eq (by simp [hμ1, measureReal_def])
  rw [zero_add, show ∫ x, eval x (p ℓ) ∂(ν ℓ) - ∫ x, f x ∂μ = (∫ x, (eval x (p ℓ) -
      eval x (r * q ℓ)) ∂(ν ℓ)) + ∫ x, (eval x r - f x) ∂μ from by
    rw [integral_sub (hIntν _) (hIntν _), integral_sub (hIntμ _) hf_int,
      hfeas.integral_mul r ℓ]; ring]
  exact ((abs_add_le _ _).trans (add_le_add hint1 hint2)).trans_eq (by dsimp [C]; field_simp)

/-- On a compact set `K` where `0 < eval x (q ℓ)`, `sumOfRatiosEval p q '' K` is bounded below. -/
theorem bddBelow_sumOfRatiosEval_image [Fintype ι] {p q : ι → MvPolynomial σ ℝ}
    {K : Set (σ → ℝ)} (hK : IsCompact K) (hq : ∀ x ∈ K, ∀ ℓ : ι, 0 < eval x (q ℓ)) :
    BddBelow (sumOfRatiosEval p q '' K) :=
  (hK.image_of_continuousOn (continuousOn_finsetSum Finset.univ fun ℓ _ ↦
    (p ℓ).continuous_eval.continuousOn.div (q ℓ).continuous_eval.continuousOn
      fun x hx ↦ (hq x hx ℓ).ne')).bddBelow

private lemma sumOfRatiosOpt_le_sumOfRatiosMeasObj [Finite σ] [Fintype ι]
    {p q : ι → MvPolynomial σ ℝ} {K : Set (σ → ℝ)} (hK : IsCompact K)
    (hq : ∀ x ∈ K, ∀ ℓ : ι, 0 < eval x (q ℓ)) {μ : Measure (σ → ℝ)} {ν : ι → Measure (σ → ℝ)}
    (hfeas : IsSumOfRatiosMeasFeasible K q μ ν) :
    sumOfRatiosOpt p q K ≤ sumOfRatiosMeasObj p ν := by
  rcases isSumOfRatiosMeasFeasible_iff.mp hfeas with ⟨_, hμKc, hμ1, _, _, _⟩
  have hdiv ℓ : Integrable (fun x ↦ eval x (p ℓ) / eval x (q ℓ)) μ :=
    let ⟨f, hf⟩ := continuousMap_div_of_isCompact_of_pos (nonempty_of_meas_prob hμKc hμ1)
      hK (p ℓ) (q ℓ) (hq · · ℓ)
    (integrable_continuousMap_of_isCompact hK hμKc f).congr ((ae_iff.mpr hμKc).mono fun _ ↦ hf _)
  rw [← one_mul (sumOfRatiosOpt p q K), ← ENNReal.toReal_one, ← hμ1, ← measureReal_def,
    ← smul_eq_mul, ← integral_const (sumOfRatiosOpt p q K)]
  refine (integral_mono_ae (integrable_const _) (integrable_finsetSum Finset.univ fun ℓ _ ↦
    hdiv ℓ) ((ae_iff.mpr hμKc).mono fun _ hx ↦
      sumOfRatiosOpt_le_eval (bddBelow_sumOfRatiosEval_image hK hq) hx)).trans_eq ?_
  rw [sumOfRatiosMeasObj_apply, integral_finsetSum Finset.univ fun ℓ _ ↦ hdiv ℓ]
  exact Finset.sum_congr rfl fun ℓ _ ↦
    (integral_eq_integral_div_of_isSumOfRatiosMeasFeasible hK hq hfeas ℓ).symm

/-- On a compact set `K` in finitely many variables where `0 < eval x (q ℓ)`, the measure LP
objectives are bounded below. -/
theorem bddBelow_sumOfRatiosMeasObj [Finite σ] [Fintype ι] {p q : ι → MvPolynomial σ ℝ}
    {K : Set (σ → ℝ)} (hK : IsCompact K) (hq : ∀ x ∈ K, ∀ ℓ : ι, 0 < eval x (q ℓ)) :
    BddBelow {v | ∃ μ ν, IsSumOfRatiosMeasFeasible K q μ ν ∧ v = sumOfRatiosMeasObj p ν} :=
  ⟨_, fun _ ⟨_, _, hf, hv⟩ ↦ hv ▸ sumOfRatiosOpt_le_sumOfRatiosMeasObj hK hq hf⟩

/-- **Measure LP Equivalence (Real-Valued)**: on nonempty compact `K` with `0 < eval x (q ℓ)`,
`sumOfRatiosMeasLP p q K = sumOfRatiosOpt p q K`. -/
theorem sumOfRatiosMeasLP_eq_opt [Finite σ] [Fintype ι] {p q : ι → MvPolynomial σ ℝ}
    {K : Set (σ → ℝ)} (hKne : K.Nonempty) (hK : IsCompact K)
    (hq : ∀ x ∈ K, ∀ ℓ : ι, 0 < eval x (q ℓ)) :
    sumOfRatiosMeasLP p q K = sumOfRatiosOpt p q K :=
  let ⟨x₀, hx₀⟩ := hKne
  le_antisymm (sumOfRatiosOpt_def p q K ▸ le_csInf (hKne.image _) fun _ ⟨_, hx, hv⟩ ↦
    hv ▸ sumOfRatiosMeasLP_le_eval (bddBelow_sumOfRatiosMeasObj hK hq) hx (hq _ hx))
    (sumOfRatiosMeasLP_def p q K ▸ le_csInf ⟨_, _, _, (isSumOfRatiosMeasFeasible_dirac (p := p)
      hx₀ (hq x₀ hx₀)).1, rfl⟩ fun _ ⟨_, _, hf, hv⟩ ↦
      hv ▸ sumOfRatiosOpt_le_sumOfRatiosMeasObj hK hq hf)

/-- **Measure LP Equivalence (Extended-Real, Unconditional)**: on compact `K` with
`0 < eval x (q ℓ)`, `sumOfRatiosMeasLPEReal p q K = sumOfRatiosOptEReal p q K`. -/
theorem sumOfRatiosMeasLPEReal_eq_optEReal [Finite σ] [Fintype ι]
    {p q : ι → MvPolynomial σ ℝ} {K : Set (σ → ℝ)} (hK : IsCompact K)
    (hq : ∀ x ∈ K, ∀ ℓ : ι, 0 < eval x (q ℓ)) :
    sumOfRatiosMeasLPEReal p q K = sumOfRatiosOptEReal p q K := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · rw [sumOfRatiosMeasLPEReal_empty, sumOfRatiosOptEReal_empty]
  rw [sumOfRatiosOptEReal_eq_coe_sumOfRatiosOpt ⟨x₀, hx₀⟩ (bddBelow_sumOfRatiosEval_image hK hq),
    sumOfRatiosMeasLPEReal_eq_coe_sumOfRatiosMeasLP ⟨_, _, (isSumOfRatiosMeasFeasible_dirac
      (p := p) hx₀ (hq x₀ hx₀)).1⟩ (bddBelow_sumOfRatiosMeasObj hK hq),
    sumOfRatiosMeasLP_eq_opt ⟨x₀, hx₀⟩ hK hq]

end MeasureLP

/-! ### PMI localizing monotonicity, SDP hierarchy monotonicity, and truncated moments -/

section SDPHierarchy

variable {σ τ ι : Type*}

private lemma isCompact_inter_pmi {σ τ : Type*} [Finite τ] {G : Set (MvPolynomial σ ℝ)}
    (hArch : (AddSubmonoid.quadraticModuleClosure G).IsArchimedeanQuadraticModule)
    (Q : Matrix τ τ (MvPolynomial σ ℝ)) : IsCompact (basicClosedSet G ∩ pmiSet Q) :=
  isCompact_basicClosedSet_inter_pmiSet
    (by rw [← basicClosedSet_quadraticModuleClosure G]; exact hArch.isCompact_basicClosedSet) Q

/-- Principal-submatrix monotonicity of `pmiLocalizingMatrix` for `m₁ ≤ m₂`. -/
theorem posSemidef_pmiLocalizingMatrix_mono {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    {Q : Matrix τ τ (MvPolynomial σ ℝ)} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hQ : (pmiLocalizingMatrix m₂ Q L).PosSemidef) : (pmiLocalizingMatrix m₁ Q L).PosSemidef :=
  let c : τ × BoundedDegreeIndex σ m₁ → τ × BoundedDegreeIndex σ m₂ :=
    fun p ↦ (p.1, ⟨p.2.val, p.2.property.trans hm⟩)
  (by ext; simp only [Matrix.submatrix_apply, pmiLocalizingMatrix_apply]; rfl :
    pmiLocalizingMatrix m₁ Q L = (pmiLocalizingMatrix m₂ Q L).submatrix c c) ▸ hQ.submatrix c

private lemma posSemidef_momentMatrix_mono {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hM : (momentMatrix m₂ L).PosSemidef) :
    (momentMatrix m₁ L).PosSemidef :=
  let c : BoundedDegreeIndex σ m₁ → BoundedDegreeIndex σ m₂ := fun α ↦ ⟨α.val, α.property.trans hm⟩
  (by ext; simp only [Matrix.submatrix_apply, momentMatrix_apply]; rfl :
    momentMatrix m₁ L = (momentMatrix m₂ L).submatrix c c) ▸ hM.submatrix c

private lemma posSemidef_localizingMatrix_mono {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    {g : MvPolynomial σ ℝ} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hM : (localizingMatrix m₂ g L).PosSemidef) : (localizingMatrix m₁ g L).PosSemidef :=
  let c : BoundedDegreeIndex σ m₁ → BoundedDegreeIndex σ m₂ := fun α ↦ ⟨α.val, α.property.trans hm⟩
  (by ext; simp only [Matrix.submatrix_apply, localizingMatrix_apply]; rfl :
    localizingMatrix m₁ g L = (localizingMatrix m₂ g L).submatrix c c) ▸ hM.submatrix c

/-- Order monotonicity of sum-of-ratios SDP feasibility for `d₁ ≤ d₂`. -/
theorem IsSumOfRatiosSDPFeasible.mono [Fintype τ] {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {s : ι → ℕ}
    {G : Set (MvPolynomial σ ℝ)} {Q : Matrix τ τ (MvPolynomial σ ℝ)} {q : ι → MvPolynomial σ ℝ}
    {L_μ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {L_ν : ι → MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hfeas : IsSumOfRatiosSDPFeasible d₂ s G Q q L_μ L_ν) :
    IsSumOfRatiosSDPFeasible d₁ s G Q q L_μ L_ν :=
  let ⟨h1, hmom, hG, hQ, hν, hmatch⟩ := isSumOfRatiosSDPFeasible_iff.mp hfeas
  let hadd ℓ := Nat.add_le_add_right hd (s ℓ)
  isSumOfRatiosSDPFeasible_iff.mpr ⟨h1, posSemidef_momentMatrix_mono hd hmom,
    fun g hg hgd ↦ posSemidef_localizingMatrix_mono (Nat.sub_le_sub_right hd _)
      (hG g hg (hgd.trans hd)),
    fun hQd ↦ posSemidef_pmiLocalizingMatrix_mono (Nat.sub_le_sub_right hd _) (hQ (hQd.trans hd)),
    fun ℓ ↦ ⟨posSemidef_momentMatrix_mono (hadd ℓ) (hν ℓ).1, fun g hg hgd ↦
      posSemidef_localizingMatrix_mono (Nat.sub_le_sub_right (hadd ℓ) _)
        ((hν ℓ).2.1 g hg (hgd.trans (hadd ℓ))), fun hQd ↦ posSemidef_pmiLocalizingMatrix_mono
          (Nat.sub_le_sub_right (hadd ℓ) _) ((hν ℓ).2.2 (hQd.trans (hadd ℓ)))⟩,
    fun ℓ α ↦ hmatch ℓ ⟨α.val, α.property.trans (Nat.mul_le_mul_left 2 hd)⟩⟩

/-- If every `p ℓ` is a bounded-degree SOS of half-degree at most `d + s ℓ`, the order-`d` SDP
objective is nonnegative on all feasible pairs, hence bounded below. -/
theorem bddBelow_sumOfRatiosSDP_of_isBoundedDegreeSOS [Finite σ] [Fintype τ] [Fintype ι]
    {p q : ι → MvPolynomial σ ℝ} {G : Set (MvPolynomial σ ℝ)}
    {Q : Matrix τ τ (MvPolynomial σ ℝ)} {d : ℕ} {s : ι → ℕ}
    (hp : ∀ ℓ : ι, IsBoundedDegreeSOS (d + s ℓ) (p ℓ)) :
    BddBelow {v | ∃ L_μ L_ν, IsSumOfRatiosSDPFeasible d s G Q q L_μ L_ν ∧
      v = sumOfRatiosSDPObj p L_ν} :=
  ⟨0, fun _ ⟨_, _, hf, hv⟩ ↦ hv ▸ sumOfRatiosSDPObj_apply p _ ▸ Finset.sum_nonneg fun ℓ _ ↦
    posSemidef_momentMatrix_iff.mp ((isSumOfRatiosSDPFeasible_iff.mp hf).2.2.2.2.1 ℓ).1
      (p ℓ) (hp ℓ)⟩

private lemma exists_not_isSumOfRatiosSDPFeasible_of_empty [Finite σ] [Fintype τ]
    {G : Set (MvPolynomial σ ℝ)}
    (hArch : (AddSubmonoid.quadraticModuleClosure G).IsArchimedeanQuadraticModule)
    {Q : Matrix τ τ (MvPolynomial σ ℝ)} (hQ_symm : Qᵀ = Q)
    (hempty : basicClosedSet G ∩ pmiSet Q = ∅) (s : ι → ℕ) (q : ι → MvPolynomial σ ℝ) :
    ∃ D : ℕ, pmiHalfDegree Q ≤ D ∧ ∀ d ≥ D, ∀ (L_μ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
      (L_ν : ι → MvPolynomial σ ℝ →ₗ[ℝ] ℝ), ¬ IsSumOfRatiosSDPFeasible d s G Q q L_μ L_ν :=
  let ⟨D, hDQ, hD⟩ := exists_degree_bound_mul_map_one_le_of_pmi hArch hQ_symm
    (q := (-1 : MvPolynomial σ ℝ)) (c := (0 : ℝ)) (by simp [hempty])
  have hDQ' : pmiHalfDegree Q ≤ D := by simpa [pmiHalfDegree_def] using hDQ
  ⟨D, hDQ', fun d hd L_μ _ hf ↦
    have h := isSumOfRatiosSDPFeasible_iff.mp hf
    by linarith [show (0 : ℝ) * L_μ 1 ≤ L_μ (-1) from
      hD d hd L_μ h.2.1 h.2.2.1 (h.2.2.2.1 (hDQ'.trans hd)), map_neg L_μ 1, h.1]⟩

/-- Uniform Archimedean bounds for SDP-feasible functionals: when `M(G)` is Archimedean, `Qᵀ = Q`,
and `0 < eval x (q ℓ)` on nonempty `K`, `L_ν ℓ 1` and `|sumOfRatiosSDPObj p L_ν|` are uniformly
bounded for all `d ≥ D`. -/
theorem exists_uniform_bound_of_isSumOfRatiosSDPFeasible [Finite σ] [Fintype τ] [Fintype ι]
    {p q : ι → MvPolynomial σ ℝ} {G : Set (MvPolynomial σ ℝ)}
    (hArch : (AddSubmonoid.quadraticModuleClosure G).IsArchimedeanQuadraticModule)
    {Q : Matrix τ τ (MvPolynomial σ ℝ)} (hQ_symm : Qᵀ = Q) (s : ι → ℕ)
    (hKne : (basicClosedSet G ∩ pmiSet Q).Nonempty)
    (hq : ∀ x ∈ basicClosedSet G ∩ pmiSet Q, ∀ ℓ : ι, 0 < eval x (q ℓ)) :
    ∃ (D : ℕ) (B_ν : ι → ℝ) (M : ℝ), (∀ ℓ, 0 ≤ B_ν ℓ) ∧ 0 ≤ M ∧
      ∀ d ≥ D, ∀ (L_μ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (L_ν : ι → MvPolynomial σ ℝ →ₗ[ℝ] ℝ),
        IsSumOfRatiosSDPFeasible d s G Q q L_μ L_ν →
          (∀ ℓ, 0 ≤ L_ν ℓ 1 ∧ L_ν ℓ 1 ≤ B_ν ℓ) ∧ |sumOfRatiosSDPObj p L_ν| ≤ M := by
  have hbound_ℓ ℓ : ∃ D_ℓ B_ℓ C_ℓ, 0 ≤ B_ℓ ∧ 0 ≤ C_ℓ ∧ ∀ d ≥ D_ℓ, ∀ L_μ L_ν,
      IsSumOfRatiosSDPFeasible d s G Q q L_μ L_ν →
        0 ≤ L_ν ℓ 1 ∧ L_ν ℓ 1 ≤ B_ℓ ∧ |L_ν ℓ (p ℓ)| ≤ C_ℓ * B_ℓ := by
    obtain ⟨x₀, hx₀, hx₀_min⟩ :=
      (isCompact_inter_pmi hArch Q).exists_isMinOn hKne (q ℓ).continuous_eval.continuousOn
    set δ := eval x₀ (q ℓ)
    obtain ⟨Dq, hDq_le, hDq⟩ := exists_degree_bound_mul_map_one_le_of_pmi hArch hQ_symm
      (q := q ℓ) (c := δ / 2) fun x hx ↦ by
        have hmin : δ ≤ eval x (q ℓ) := hx₀_min hx; linarith [hq x₀ hx₀ ℓ]
    obtain ⟨Dp, Cp, hCp_nn, hDp⟩ := exists_bound_of_isArchimedeanQuadraticModule hArch (p ℓ)
    refine ⟨max Dq Dp, 2 / δ, Cp, div_nonneg zero_le_two (hq x₀ hx₀ ℓ).le, hCp_nn,
      fun d hd _ L_ν hf ↦ ?_⟩
    have h := isSumOfRatiosSDPFeasible_iff.mp hf; have hν := h.2.2.2.2.1 ℓ
    have hds : Dq ≤ d + s ℓ := (le_max_left _ _).trans (hd.trans (Nat.le_add_right d _))
    have h1_ub : L_ν ℓ 1 ≤ 2 / δ := (le_div_iff₀ (hq x₀ hx₀ ℓ)).mpr <| by
      have hq_lb := hDq (d + s ℓ) hds (L_ν ℓ) hν.1 hν.2.1
        (hν.2.2 ((by simpa [pmiHalfDegree_def] using hDq_le : pmiHalfDegree Q ≤ Dq).trans hds))
      linarith [show L_ν ℓ (q ℓ) = 1 from by simpa [h.1] using h.2.2.2.2.2 ℓ ⟨0, by simp⟩]
    exact ⟨posSemidef_momentMatrix_iff.mp hν.1 1 (isBoundedDegreeSOS_one _), h1_ub,
      (hDp (d + s ℓ) ((le_max_right _ _).trans (hd.trans (Nat.le_add_right d _))) (L_ν ℓ)
        hν.1 hν.2.1).trans (mul_le_mul_of_nonneg_left h1_ub hCp_nn)⟩
  choose D_ℓ B_ℓ C_ℓ hB_nn hC_nn hbd_ℓ using hbound_ℓ
  refine ⟨Finset.univ.sup D_ℓ, B_ℓ, ∑ ℓ : ι, C_ℓ ℓ * B_ℓ ℓ, hB_nn,
    Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (hC_nn ℓ) (hB_nn ℓ), fun d hd L_μ L_ν hf ↦
    let hℓ ℓ := hbd_ℓ ℓ d ((Finset.le_sup (Finset.mem_univ ℓ)).trans hd) L_μ L_ν hf
    ⟨fun ℓ ↦ ⟨(hℓ ℓ).1, (hℓ ℓ).2.1⟩, sumOfRatiosSDPObj_apply p L_ν ▸
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ (hℓ ℓ).2.2)⟩⟩

/-- Uniform boundedness below of the SDP hierarchy from an Archimedean quadratic module for all
sufficiently large orders `d ≥ D`. -/
theorem exists_bddBelow_sumOfRatiosSDP [Finite σ] [Fintype τ] [Fintype ι]
    {p q : ι → MvPolynomial σ ℝ} {G : Set (MvPolynomial σ ℝ)}
    (hArch : (AddSubmonoid.quadraticModuleClosure G).IsArchimedeanQuadraticModule)
    {Q : Matrix τ τ (MvPolynomial σ ℝ)} (hQ_symm : Qᵀ = Q) (s : ι → ℕ)
    (hq : ∀ x ∈ basicClosedSet G ∩ pmiSet Q, ∀ ℓ : ι, 0 < eval x (q ℓ)) :
    ∃ D : ℕ, ∀ d ≥ D, BddBelow {v | ∃ L_μ L_ν,
      IsSumOfRatiosSDPFeasible d s G Q q L_μ L_ν ∧ v = sumOfRatiosSDPObj p L_ν} := by
  rcases (basicClosedSet G ∩ pmiSet Q).eq_empty_or_nonempty with hempty | hKne
  · obtain ⟨D, _, hD⟩ := exists_not_isSumOfRatiosSDPFeasible_of_empty hArch hQ_symm hempty s q
    exact ⟨D, fun d hd ↦ ⟨0, fun _ ⟨_, _, hf, _⟩ ↦ absurd hf (hD d hd _ _)⟩⟩
  · obtain ⟨D, _, M, _, _, hbd⟩ :=
      exists_uniform_bound_of_isSumOfRatiosSDPFeasible (p := p) hArch hQ_symm s hKne hq
    exact ⟨D, fun d hd ↦ ⟨-M, fun _ ⟨_, _, hf, hv⟩ ↦ hv ▸ (abs_le.mp (hbd d hd _ _ hf).2).1⟩⟩

/-- Extended-real monotonicity of the sum-of-ratios SDP lower bounds with respect to `d₁ ≤ d₂`. -/
theorem sumOfRatiosSDPEReal_mono [Fintype τ] [Fintype ι] {p q : ι → MvPolynomial σ ℝ}
    {G : Set (MvPolynomial σ ℝ)} {Q : Matrix τ τ (MvPolynomial σ ℝ)}
    {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (s : ι → ℕ) :
    sumOfRatiosSDPEReal p q G Q d₁ s ≤ sumOfRatiosSDPEReal p q G Q d₂ s :=
  sumOfRatiosSDPEReal_def p q G Q d₁ s ▸ sumOfRatiosSDPEReal_def p q G Q d₂ s ▸
    le_iInf fun _ ↦ le_iInf₂ fun _ hf ↦ sumOfRatiosSDPEReal_le_sdpObj (p := p) (hf.mono hd)

/-- Real-valued monotonicity of the sum-of-ratios SDP lower bounds when `d₂` is feasible and `d₁`
is bounded below. -/
theorem sumOfRatiosSDP_mono [Fintype τ] [Fintype ι] {p q : ι → MvPolynomial σ ℝ}
    {G : Set (MvPolynomial σ ℝ)} {Q : Matrix τ τ (MvPolynomial σ ℝ)}
    {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {s : ι → ℕ}
    (hne₂ : ∃ L_μ L_ν, IsSumOfRatiosSDPFeasible d₂ s G Q q L_μ L_ν)
    (hbdd₁ : BddBelow {v | ∃ L_μ L_ν, IsSumOfRatiosSDPFeasible d₁ s G Q q L_μ L_ν ∧
      v = sumOfRatiosSDPObj p L_ν}) :
    sumOfRatiosSDP p q G Q d₁ s ≤ sumOfRatiosSDP p q G Q d₂ s :=
  sumOfRatiosSDP_def p q G Q d₁ s ▸ sumOfRatiosSDP_def p q G Q d₂ s ▸
    le_csInf (let ⟨L_μ, L_ν, hf⟩ := hne₂; ⟨_, L_μ, L_ν, hf, rfl⟩)
      fun _ ⟨L_μ, L_ν, hf, hv⟩ ↦ hv ▸ csInf_le hbdd₁ ⟨L_μ, L_ν, hf.mono hd, rfl⟩

private noncomputable def measRieszMap {σ : Type*} (μ : Measure (σ → ℝ))
    (hInt : ∀ r : MvPolynomial σ ℝ, Integrable (fun x ↦ eval x r) μ) :
    MvPolynomial σ ℝ →ₗ[ℝ] ℝ where
  toFun r := ∫ x, eval x r ∂μ
  map_add' r₁ r₂ := by simp only [map_add]; exact integral_add (hInt r₁) (hInt r₂)
  map_smul' c r := by simp [smul_eq_C_mul, integral_const_mul]

private lemma posSemidef_moment_and_loc_of_meas [Finite σ] [Fintype τ]
    {G : Set (MvPolynomial σ ℝ)} {Q : Matrix τ τ (MvPolynomial σ ℝ)}
    {μ : Measure (σ → ℝ)} (hKc : μ (basicClosedSet G ∩ pmiSet Q)ᶜ = 0)
    (hInt : ∀ r : MvPolynomial σ ℝ, Integrable (fun x ↦ eval x r) μ) (m : ℕ) :
    (momentMatrix m (measRieszMap μ hInt)).PosSemidef ∧
    (∀ g ∈ G, polyHalfDegree g ≤ m →
      (localizingMatrix (m - polyHalfDegree g) g (measRieszMap μ hInt)).PosSemidef) ∧
    (pmiHalfDegree Q ≤ m →
      (pmiLocalizingMatrix (m - pmiHalfDegree Q) Q (measRieszMap μ hInt)).PosSemidef) := by
  cases nonempty_fintype σ; have haeK : ∀ᵐ x ∂μ, x ∈ basicClosedSet G ∩ pmiSet Q := ae_iff.mpr hKc
  refine ⟨posSemidef_momentMatrix_iff.mpr fun p hp ↦
      integral_nonneg_of_ae (Filter.Eventually.of_forall fun x ↦ hp.eval_nonneg x),
    fun g hg _ ↦ posSemidef_localizingMatrix_iff.mpr fun p hp ↦ integral_nonneg_of_ae <|
      haeK.mono fun x hx ↦ by
        dsimp only; rw [map_mul]; exact mul_nonneg (hx.1 g hg) (hp.eval_nonneg x),
    fun _ ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by
      rw [Matrix.isHermitian_iff_isSymm]; ext a b; simp only [Matrix.transpose_apply,
        pmiLocalizingMatrix_apply, measRieszMap, LinearMap.coe_mk, AddHom.coe_mk]
      refine integral_congr_ae (haeK.mono fun x hx ↦ ?_)
      have hji : eval x (Q b.1 a.1) = eval x (Q a.1 b.1) := by
        simpa [Matrix.conjTranspose_apply, star_trivial, Matrix.map_apply] using
          congrFun (congrFun (mem_pmiSet_iff.mp hx.2).isHermitian a.1) b.1
      simp only [map_mul, hji, add_comm b.2.val a.2.val]) fun v ↦ ?_⟩
  have hInt_t a b : Integrable (fun x ↦ v a * (eval x (Q a.1 b.1 * monomial (a.2.val + b.2.val) 1)
      * v b)) μ := ((hInt _).mul_const _).const_mul _
  refine (integral_nonneg_of_ae (haeK.mono fun x hx ↦ by
    simpa only [Pi.zero_apply, star_trivial] using
      (posSemidef_pmiLocalizingMatrix_eval _ hx.2).dotProduct_mulVec_nonneg v)).trans_eq ?_
  simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, pmiLocalizingMatrix_apply,
    measRieszMap, LinearMap.coe_mk, AddHom.coe_mk, AlgHom.toLinearMap_apply, aeval_eq_eval]
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hInt_t a b]
  refine Finset.sum_congr rfl fun a _ ↦ (integral_finsetSum _ fun b _ ↦ hInt_t a b).trans ?_
  simp [integral_mul_const, integral_const_mul]

/-- Any measure-LP feasible `(μ, ν)` on `basicClosedSet G ∩ pmiSet Q` induces an order-`d`
SDP-feasible pair with the same objective value. -/
theorem isSumOfRatiosSDPFeasible_of_isSumOfRatiosMeasFeasible [Finite σ] [Fintype τ] [Fintype ι]
    (d : ℕ) (s : ι → ℕ) {G : Set (MvPolynomial σ ℝ)} {Q : Matrix τ τ (MvPolynomial σ ℝ)}
    {p q : ι → MvPolynomial σ ℝ} {μ : Measure (σ → ℝ)} {ν : ι → Measure (σ → ℝ)}
    (hfeas : IsSumOfRatiosMeasFeasible (basicClosedSet G ∩ pmiSet Q) q μ ν) :
    ∃ (L_μ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (L_ν : ι → MvPolynomial σ ℝ →ₗ[ℝ] ℝ),
      IsSumOfRatiosSDPFeasible d s G Q q L_μ L_ν ∧
        sumOfRatiosSDPObj p L_ν = sumOfRatiosMeasObj p ν :=
  let ⟨_, hμKc, hμ1, hIntμ, hν, hmom⟩ := isSumOfRatiosMeasFeasible_iff.mp hfeas
  let hμ := posSemidef_moment_and_loc_of_meas hμKc hIntμ d
  ⟨measRieszMap μ hIntμ, fun ℓ ↦ measRieszMap (ν ℓ) (hν ℓ).2.2,
    isSumOfRatiosSDPFeasible_iff.mpr ⟨by simp [measRieszMap, measureReal_def, hμ1], hμ.1, hμ.2.1,
      hμ.2.2, fun ℓ ↦ posSemidef_moment_and_loc_of_meas (hν ℓ).2.1 (hν ℓ).2.2 (d + s ℓ),
      fun ℓ α ↦ hmom α.val ℓ⟩, rfl⟩

/-- Extended-real weak duality against the measure LP on `basicClosedSet G ∩ pmiSet Q`. -/
theorem sumOfRatiosSDPEReal_le_measLPEReal [Finite σ] [Fintype τ] [Fintype ι]
    (p q : ι → MvPolynomial σ ℝ) (G : Set (MvPolynomial σ ℝ))
    (Q : Matrix τ τ (MvPolynomial σ ℝ)) (d : ℕ) (s : ι → ℕ) :
    sumOfRatiosSDPEReal p q G Q d s ≤ sumOfRatiosMeasLPEReal p q (basicClosedSet G ∩ pmiSet Q) :=
  sumOfRatiosMeasLPEReal_def p q _ ▸ le_iInf fun _ ↦ le_iInf₂ fun _ hf ↦
    let ⟨_, _, hSDP, hobj⟩ :=
      isSumOfRatiosSDPFeasible_of_isSumOfRatiosMeasFeasible d s (p := p) hf
    hobj ▸ sumOfRatiosSDPEReal_le_sdpObj (p := p) hSDP

/-- Real-valued weak duality against `sumOfRatiosMeasLP` when the measure LP is feasible and the
order-`d` SDP is bounded below. -/
theorem sumOfRatiosSDP_le_measLP [Finite σ] [Fintype τ] [Fintype ι]
    {p q : ι → MvPolynomial σ ℝ} {G : Set (MvPolynomial σ ℝ)}
    {Q : Matrix τ τ (MvPolynomial σ ℝ)} {d : ℕ} {s : ι → ℕ}
    (hbdd : BddBelow {v | ∃ L_μ L_ν, IsSumOfRatiosSDPFeasible d s G Q q L_μ L_ν ∧
      v = sumOfRatiosSDPObj p L_ν})
    (hne : ∃ μ ν, IsSumOfRatiosMeasFeasible (basicClosedSet G ∩ pmiSet Q) q μ ν) :
    sumOfRatiosSDP p q G Q d s ≤ sumOfRatiosMeasLP p q (basicClosedSet G ∩ pmiSet Q) :=
  sumOfRatiosMeasLP_def p q _ ▸ le_csInf (let ⟨μ, ν, h⟩ := hne; ⟨_, μ, ν, h, rfl⟩)
    fun _ ⟨_, _, hf, hv⟩ ↦ hv ▸ let ⟨L_μ, L_ν, hSDP, hobj⟩ :=
      isSumOfRatiosSDPFeasible_of_isSumOfRatiosMeasFeasible d s (p := p) hf
    sumOfRatiosSDP_def p q G Q d s ▸ hobj ▸ csInf_le hbdd ⟨L_μ, L_ν, hSDP, rfl⟩

/-- Extended-real weak duality against any positive-denominator feasible point `x ∈ K`. -/
theorem sumOfRatiosSDPEReal_le_eval [Finite σ] [Fintype τ] [Fintype ι]
    {p q : ι → MvPolynomial σ ℝ} {G : Set (MvPolynomial σ ℝ)}
    {Q : Matrix τ τ (MvPolynomial σ ℝ)} (d : ℕ) (s : ι → ℕ) {x : σ → ℝ}
    (hx : x ∈ basicClosedSet G ∩ pmiSet Q) (hq : ∀ ℓ : ι, 0 < eval x (q ℓ)) :
    sumOfRatiosSDPEReal p q G Q d s ≤ (sumOfRatiosEval p q x : EReal) :=
  (sumOfRatiosSDPEReal_le_measLPEReal p q G Q d s).trans (sumOfRatiosMeasLPEReal_le_eval hx hq)

/-- Real-valued weak duality against any positive-denominator feasible point `x ∈ K` when bounded
below. -/
theorem sumOfRatiosSDP_le_eval [Finite σ] [Fintype τ] [Fintype ι]
    {p q : ι → MvPolynomial σ ℝ} {G : Set (MvPolynomial σ ℝ)}
    {Q : Matrix τ τ (MvPolynomial σ ℝ)} {d : ℕ} {s : ι → ℕ}
    (hbdd : BddBelow {v | ∃ L_μ L_ν, IsSumOfRatiosSDPFeasible d s G Q q L_μ L_ν ∧
      v = sumOfRatiosSDPObj p L_ν})
    {x : σ → ℝ} (hx : x ∈ basicClosedSet G ∩ pmiSet Q) (hq : ∀ ℓ : ι, 0 < eval x (q ℓ)) :
    sumOfRatiosSDP p q G Q d s ≤ sumOfRatiosEval p q x :=
  let ⟨hmeas, hobj⟩ := isSumOfRatiosMeasFeasible_dirac (p := p) hx hq
  let ⟨L_μ, L_ν, hSDP, hobj2⟩ := isSumOfRatiosSDPFeasible_of_isSumOfRatiosMeasFeasible d s hmeas
  sumOfRatiosSDP_def p q G Q d s ▸ hobj ▸ hobj2 ▸ csInf_le hbdd ⟨L_μ, L_ν, hSDP, rfl⟩

private lemma truncatedRieszMap_eq_of_totalDegree_le [Fintype σ] {m : ℕ}
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) {f : MvPolynomial σ ℝ} (hf : f.totalDegree ≤ 2 * m) :
    truncatedRieszMap m (fun α ↦ L (monomial α.val 1)) f = L f := by
  classical
  rw [truncatedRieszMap_apply]
  conv_rhs => rw [poly_eq_sum_smul_monomial f, map_sum]; simp [smul_eq_mul]
  exact (Finset.sum_map Finset.univ ⟨Subtype.val, Subtype.val_injective⟩
      (fun α ↦ f.coeff α * L (monomial α 1))).symm.trans <| (Finset.sum_subset (fun α hα ↦
    Finset.mem_map.mpr ⟨⟨α, (MvPolynomial.le_totalDegree hα).trans hf⟩, Finset.mem_univ _,
      rfl⟩) fun α _ hα ↦ by rw [notMem_support_iff.mp hα, zero_mul]).symm

/-- Finite-dimensional truncated pseudo-moment equivalence when `∀ ℓ, polyHalfDegree (q ℓ) ≤ s ℓ`
for `truncatedRieszMap d y_μ` and `fun ℓ ↦ truncatedRieszMap (d + s ℓ) (y_ν ℓ)`. -/
theorem isSumOfRatiosSDPFeasible_truncatedRieszMap_iff [Fintype σ] [Fintype τ]
    {d : ℕ} {s : ι → ℕ} {G : Set (MvPolynomial σ ℝ)} {Q : Matrix τ τ (MvPolynomial σ ℝ)}
    {q : ι → MvPolynomial σ ℝ} (hq_deg : ∀ ℓ : ι, polyHalfDegree (q ℓ) ≤ s ℓ)
    (L_μ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (L_ν : ι → MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    let y_μ : BoundedDegreeIndex σ (2 * d) → ℝ := fun α ↦ L_μ (monomial α.val 1)
    let y_ν : ∀ ℓ : ι, BoundedDegreeIndex σ (2 * (d + s ℓ)) → ℝ :=
      fun ℓ α ↦ L_ν ℓ (monomial α.val 1)
    IsSumOfRatiosSDPFeasible d s G Q q L_μ L_ν ↔
      IsSumOfRatiosSDPFeasible d s G Q q (truncatedRieszMap d y_μ)
        (fun ℓ ↦ truncatedRieszMap (d + s ℓ) (y_ν ℓ)) := by
  intro y_μ y_ν
  let T m (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) := truncatedRieszMap m fun γ ↦ L (monomial γ.val 1)
  have heq {m k : ℕ} L h (hh : h.totalDegree ≤ 2 * k) (hkm : k ≤ m)
      (α β : BoundedDegreeIndex σ (m - k)) :
      T m L (h * monomial (α.val + β.val) 1) = L (h * monomial (α.val + β.val) 1) :=
    truncatedRieszMap_eq_of_totalDegree_le L ((totalDegree_mul _ _).trans <| by
      have := totalDegree_monomial_le (α.val + β.val) (1 : ℝ); change _ ≤
          (α.val + β.val).degree at this
      rw [map_add] at this; have := α.property; have := β.property; omega)
  have hmom m L : momentMatrix m (T m L) = momentMatrix m L := by
    ext α β; simp only [momentMatrix_apply]; simpa using heq L 1 (by simp) (Nat.zero_le m) α β
  have hloc m g (hg : polyHalfDegree g ≤ m) L : localizingMatrix (m - polyHalfDegree g) g (T m L)
      = localizingMatrix (m - polyHalfDegree g) g L := by
    ext α β; simp only [localizingMatrix_apply]
    exact heq L g (totalDegree_le_two_mul_polyHalfDegree g) hg α β
  have hpmi m (hm : pmiHalfDegree Q ≤ m) L : pmiLocalizingMatrix (m - pmiHalfDegree Q) Q (T m L)
      = pmiLocalizingMatrix (m - pmiHalfDegree Q) Q L := by
    ext a b; simp only [pmiLocalizingMatrix_apply]; exact heq L (Q a.1 b.1)
      (polyHalfDegree_le_iff.mp (pmiHalfDegree_le_iff.mp le_rfl a.1 b.1)) hm a.2 b.2
  have hq_eq ℓ (α : BoundedDegreeIndex σ (2 * d)) :
      T (d + s ℓ) (L_ν ℓ) (monomial α.val 1 * q ℓ) = L_ν ℓ (monomial α.val 1 * q ℓ) :=
    truncatedRieszMap_eq_of_totalDegree_le (L_ν ℓ) ((totalDegree_mul _ _).trans <| by
      have := (totalDegree_monomial_le α.val (1 : ℝ)).trans α.property
      have := (totalDegree_le_two_mul_polyHalfDegree (q ℓ)).trans
        (Nat.mul_le_mul_left 2 (hq_deg ℓ)); omega)
  rw [isSumOfRatiosSDPFeasible_iff, isSumOfRatiosSDPFeasible_iff]
  refine and_congr (by rw [truncatedRieszMap_one]; simp [y_μ]) (and_congr (by rw [hmom])
    (and_congr (forall₂_congr fun g _ ↦ imp_congr_right fun hgd ↦ by rw [hloc d g hgd])
      (and_congr (imp_congr_right fun hQd ↦ by rw [hpmi d hQd]) (and_congr (forall_congr' fun ℓ
        ↦ and_congr (by rw [hmom]) (and_congr (forall₂_congr fun g _ ↦ imp_congr_right fun hgd
        ↦ by rw [hloc _ g hgd]) (imp_congr_right fun hQd ↦ by rw [hpmi _ hQd])))
        (forall₂_congr fun ℓ α ↦ by rw [hq_eq ℓ α, truncatedRieszMap_monomial])))))

/-- Finite-dimensional pseudo-moment formulation of `sumOfRatiosSDP` over truncated sequences
`(y_μ, y_ν)`. -/
theorem sumOfRatiosSDP_eq_sInf_truncatedRieszMap [Fintype σ] [Fintype τ] [Fintype ι]
    {p q : ι → MvPolynomial σ ℝ} {G : Set (MvPolynomial σ ℝ)}
    {Q : Matrix τ τ (MvPolynomial σ ℝ)} {d : ℕ} {s : ι → ℕ}
    (hq_deg : ∀ ℓ : ι, polyHalfDegree (q ℓ) ≤ s ℓ)
    (hp_deg : ∀ ℓ : ι, (p ℓ).totalDegree ≤ 2 * (d + s ℓ)) :
    sumOfRatiosSDP p q G Q d s =
      sInf {v | ∃ (y_μ : BoundedDegreeIndex σ (2 * d) → ℝ)
        (y_ν : ∀ ℓ : ι, BoundedDegreeIndex σ (2 * (d + s ℓ)) → ℝ),
        IsSumOfRatiosSDPFeasible d s G Q q (truncatedRieszMap d y_μ)
          (fun ℓ ↦ truncatedRieszMap (d + s ℓ) (y_ν ℓ)) ∧
        v = sumOfRatiosSDPObj p (fun ℓ ↦ truncatedRieszMap (d + s ℓ) (y_ν ℓ))} := by
  rw [sumOfRatiosSDP_def]; congr 1; ext v
  exact ⟨fun ⟨L_μ, L_ν, hf, hv⟩ ↦ ⟨_, _, (isSumOfRatiosSDPFeasible_truncatedRieszMap_iff hq_deg
      L_μ L_ν).mp hf, hv.trans (Finset.sum_congr rfl fun ℓ _ ↦
        (truncatedRieszMap_eq_of_totalDegree_le (L_ν ℓ) (hp_deg ℓ)).symm)⟩,
    fun ⟨y_μ, y_ν, hf, hv⟩ ↦ ⟨_, _, hf, hv⟩⟩

end SDPHierarchy

/-! ### Asymptotic convergence of the SDP hierarchy -/

section Convergence

variable {σ τ ι : Type*}

private noncomputable def rieszOfMoments {σ : Type*} (y : (σ →₀ ℕ) → ℝ) :
    MvPolynomial σ ℝ →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ y ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

private lemma tendsto_rieszOfMoments {σ : Type*} (L : ℕ → MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (y : (σ →₀ ℕ) → ℝ)
    (hy : ∀ α, Filter.Tendsto (fun n ↦ L n (monomial α 1)) Filter.atTop (nhds (y α)))
    (f : MvPolynomial σ ℝ) :
    Filter.Tendsto (fun n ↦ L n f) Filter.atTop (nhds (rieszOfMoments y f)) := by
  classical
  have hm α : rieszOfMoments y (monomial α 1) = y α := by
    have hcoeff : (monomial α (1 : ℝ)).coeff = Finsupp.single α 1 := by
      ext; simp [coeff_monomial, Finsupp.single_apply]
    simp [rieszOfMoments, hcoeff]
  simp_rw [show ∀ n, L n f = ∑ α ∈ f.support, f.coeff α * L n (monomial α 1) from fun n ↦ by
    conv_lhs => rw [poly_eq_sum_smul_monomial f, map_sum]; simp [smul_eq_mul]]
  rw [show rieszOfMoments y f = ∑ α ∈ f.support, f.coeff α * y α from by
    conv_lhs => rw [poly_eq_sum_smul_monomial f, map_sum]; simp [smul_eq_mul, hm]]
  exact tendsto_finsetSum f.support fun α _ ↦ (hy α).const_mul (f.coeff α)

private lemma exists_isMvMomentMeasure_of_tendsto {σ τ : Type*} [Finite σ] [Fintype τ]
    {G : Set (MvPolynomial σ ℝ)}
    (hArch : (AddSubmonoid.quadraticModuleClosure G).IsArchimedeanQuadraticModule)
    {Q : Matrix τ τ (MvPolynomial σ ℝ)} (hQ_symm : Qᵀ = Q)
    (L_n : ℕ → MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (L_inf : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (htend : ∀ f, Filter.Tendsto (fun n ↦ L_n n f) Filter.atTop (nhds (L_inf f)))
    (m_n : ℕ → ℕ) (hm_ge : ∀ n : ℕ, n ≤ m_n n)
    (hmom : ∀ n : ℕ, (momentMatrix (m_n n) (L_n n)).PosSemidef)
    (hlocG : ∀ n : ℕ, ∀ g ∈ G, polyHalfDegree g ≤ m_n n →
      (localizingMatrix (m_n n - polyHalfDegree g) g (L_n n)).PosSemidef)
    (hlocQ : ∀ n : ℕ, pmiHalfDegree Q ≤ m_n n →
      (pmiLocalizingMatrix (m_n n - pmiHalfDegree Q) Q (L_n n)).PosSemidef) :
    ∃ μ : Measure (σ → ℝ),
      ProbabilityTheory.IsMvMomentMeasure L_inf (basicClosedSet G ∩ pmiSet Q) μ :=
  have hlim {f} k (hk : ∀ n ≥ k, 0 ≤ L_n n f) :=
    ge_of_tendsto (htend f) (Filter.Eventually.mono (Filter.eventually_ge_atTop k) hk)
  exists_isMvMomentMeasure_inter_pmiSet hArch hQ_symm L_inf (fun f hf ↦
      let ⟨m, hm⟩ := isSumSq_iff_exists_isBoundedDegreeSOS.mp hf; hlim m fun n hn ↦
        posSemidef_momentMatrix_iff.mp (posSemidef_momentMatrix_mono (hn.trans (hm_ge n))
          (hmom n)) f hm)
    (fun g hg f hf ↦ let ⟨m, hm⟩ := isSumSq_iff_exists_isBoundedDegreeSOS.mp hf
      hlim (m + polyHalfDegree g) fun n hn ↦ posSemidef_localizingMatrix_iff.mp
        (posSemidef_localizingMatrix_mono (Nat.le_sub_of_add_le (hn.trans (hm_ge n)))
          (hlocG n g hg ((Nat.le_add_left _ _).trans (hn.trans (hm_ge n))))) f hm)
    (fun w f hf ↦ let ⟨m, hm⟩ := isSumSq_iff_exists_isBoundedDegreeSOS.mp hf
      hlim (m + pmiHalfDegree Q) fun n hn ↦ posSemidef_localizingMatrix_iff.mp
        (posSemidef_localizingMatrix_pmiScalarPoly_of_posSemidef_pmiLocalizingMatrix
          (posSemidef_pmiLocalizingMatrix_mono (Nat.le_sub_of_add_le (hn.trans (hm_ge n)))
            (hlocQ n ((Nat.le_add_left _ _).trans (hn.trans (hm_ge n))))) w) f hm)

/-- **Asymptotic Convergence (Extended-Real, Unconditional)**: if `σ`, `τ`, `ι` are finite,
`M(G)` is Archimedean, `Qᵀ = Q`, and `0 < eval x (q ℓ)` on `K := basicClosedSet G ∩ pmiSet Q`,
then `sumOfRatiosSDPEReal p q G Q d s` tends upward to `sumOfRatiosOptEReal p q K`. -/
theorem tendsto_sumOfRatiosSDPEReal [Finite σ] [Fintype τ] [Fintype ι]
    (p q : ι → MvPolynomial σ ℝ) (G : Set (MvPolynomial σ ℝ))
    (hArch : (AddSubmonoid.quadraticModuleClosure G).IsArchimedeanQuadraticModule)
    {Q : Matrix τ τ (MvPolynomial σ ℝ)} (hQ_symm : Qᵀ = Q) (s : ι → ℕ)
    (hq : ∀ x ∈ basicClosedSet G ∩ pmiSet Q, ∀ ℓ : ι, 0 < eval x (q ℓ)) :
    Filter.Tendsto (fun d ↦ sumOfRatiosSDPEReal p q G Q d s) Filter.atTop
      (nhds (sumOfRatiosOptEReal p q (basicClosedSet G ∩ pmiSet Q))) := by
  let K := basicClosedSet G ∩ pmiSet Q
  rcases K.eq_empty_or_nonempty with hempty | hKne
  · obtain ⟨D, _, hD⟩ := exists_not_isSumOfRatiosSDPFeasible_of_empty hArch hQ_symm hempty s q
    rw [show sumOfRatiosOptEReal p q K = ⊤ by simp [K, hempty]]
    exact tendsto_atTop_of_eventually_const (i₀ := D) fun d hd ↦
      sumOfRatiosSDPEReal_def p q G Q d s ▸
        iInf_eq_top.mpr fun _ ↦ iInf_eq_top.mpr fun _ ↦ iInf_eq_top.mpr (absurd · (hD d hd _ _))
  have hK := isCompact_inter_pmi hArch Q
  have hopt_coe := sumOfRatiosOptEReal_eq_coe_sumOfRatiosOpt (p := p) (q := q) hKne
    (bddBelow_sumOfRatiosEval_image hK hq)
  rw [hopt_coe]
  have hsup_le : (⨆ d, sumOfRatiosSDPEReal p q G Q d s) ≤ (sumOfRatiosOpt p q K : EReal) :=
    iSup_le fun d ↦ (sumOfRatiosSDPEReal_le_measLPEReal p q G Q d s).trans <| by
      rw [sumOfRatiosMeasLPEReal_eq_optEReal hK hq, hopt_coe]
  rcases lt_or_eq_of_le hsup_le with hlt | heq
  · exfalso; obtain ⟨r, hr_sup, hr_opt⟩ := EReal.exists_between_coe_real hlt
    have hr_real : r < sumOfRatiosOpt p q K := EReal.coe_lt_coe_iff.mp hr_opt
    have hlt_d (d : ℕ) : ∃ L_μ L_ν, IsSumOfRatiosSDPFeasible d s G Q q L_μ L_ν ∧
        sumOfRatiosSDPObj p L_ν < r := by
      simpa only [sumOfRatiosSDPEReal_def, iInf_lt_iff, EReal.coe_lt_coe_iff, exists_prop]
        using (le_iSup (fun m ↦ sumOfRatiosSDPEReal p q G Q m s) d).trans_lt hr_sup
    choose L_μ_d L_ν_d hfeas_d hobj_d using hlt_d
    obtain ⟨D_ν, B_ν, _, hB_nn, _, hbd_ν⟩ :=
      exists_uniform_bound_of_isSumOfRatiosSDPFeasible (p := p) hArch hQ_symm s hKne hq
    choose D_α C_α hC_nn hC_bd using fun α : σ →₀ ℕ ↦
      exists_bound_monomial_of_isArchimedeanQuadraticModule hArch α
    let B0 : ℝ := 1 + ∑ ℓ : ι, B_ν ℓ
    let M (d : ℕ) (j : (Unit ⊕ ι) × (σ →₀ ℕ)) : ℝ := match j.1 with
      | Sum.inl () => L_μ_d d (monomial j.2 1) | Sum.inr ℓ => L_ν_d d ℓ (monomial j.2 1)
    let B (j : (Unit ⊕ ι) × (σ →₀ ℕ)) : ℝ :=
      max (C_α j.2 * B0) (∑ d ∈ Finset.range (max D_ν (D_α j.2)), |M d j|)
    have hmem : ∀ d : ℕ, M d ∈ Set.univ.pi fun j ↦ Set.Icc (-B j) (B j) := fun d j _ ↦ by
      refine abs_le.mp ?_
      by_cases hd : max D_ν (D_α j.2) ≤ d
      · have hB0_ge1 : 1 ≤ B0 := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ hB_nn _)
        rcases j with ⟨⟨⟩ | ℓ, α⟩
        · have hf := isSumOfRatiosSDPFeasible_iff.mp (hfeas_d d)
          have hbd1 : |M d (Sum.inl (), α)| ≤ C_α α := by
            simpa [M, hf.1] using hC_bd α d ((le_max_right _ _).trans hd) _ hf.2.1 hf.2.2.1
          exact (hbd1.trans (le_mul_of_one_le_right (hC_nn α) hB0_ge1)).trans (le_max_left _ _)
        · have hν := (isSumOfRatiosSDPFeasible_iff.mp (hfeas_d d)).2.2.2.2.1 ℓ
          exact (((hC_bd α (d + s ℓ) (((le_max_right _ _).trans hd).trans (Nat.le_add_right d _))
            _ hν.1 hν.2.1).trans (mul_le_mul_of_nonneg_left ((hbd_ν d ((le_max_left _ _).trans hd)
            _ _ (hfeas_d d)).1 ℓ).2 (hC_nn α))).trans (mul_le_mul_of_nonneg_left
            ((Finset.single_le_sum (fun x _ ↦ hB_nn x) (Finset.mem_univ ℓ)).trans
              (le_add_of_nonneg_left zero_le_one)) (hC_nn α))).trans (le_max_left _ _)
      · exact (Finset.single_le_sum (f := fun n ↦ |M n j|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_range.mpr (not_le.mp hd))).trans (le_max_right _ _)
    obtain ⟨y_lim, _, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).isSeqCompact hmem
    have hφ_pt := tendsto_pi_nhds.mp hφ_lim
    let L_mu_inf := rieszOfMoments fun α ↦ y_lim (Sum.inl (), α)
    let L_nu_inf ℓ := rieszOfMoments fun α ↦ y_lim (Sum.inr ℓ, α)
    have htend_mu := tendsto_rieszOfMoments (fun n ↦ L_μ_d (φ n)) _ fun α ↦ hφ_pt (Sum.inl (), α)
    have htend_nu ℓ :=
      tendsto_rieszOfMoments (fun n ↦ L_ν_d (φ n) ℓ) _ fun α ↦ hφ_pt (Sum.inr ℓ, α)
    have hf_d (n : ℕ) := isSumOfRatiosSDPFeasible_iff.mp (hfeas_d (φ n))
    obtain ⟨mu_inf, hmu_inf⟩ := exists_isMvMomentMeasure_of_tendsto hArch hQ_symm
      (fun n ↦ L_μ_d (φ n)) L_mu_inf htend_mu φ hφ_mono.id_le
      (fun n ↦ (hf_d n).2.1) (fun n ↦ (hf_d n).2.2.1) (fun n ↦ (hf_d n).2.2.2.1)
    choose nu_inf hnu_inf using fun ℓ : ι ↦
      exists_isMvMomentMeasure_of_tendsto hArch hQ_symm (fun n ↦ L_ν_d (φ n) ℓ) (L_nu_inf ℓ)
        (htend_nu ℓ) (fun n ↦ φ n + s ℓ) (fun n ↦ (hφ_mono.id_le n).trans (Nat.le_add_right _ _))
        (fun n ↦ ((hf_d n).2.2.2.2.1 ℓ).1) (fun n ↦ ((hf_d n).2.2.2.2.1 ℓ).2.1)
        (fun n ↦ ((hf_d n).2.2.2.2.1 ℓ).2.2)
    have hL_mu1 : L_mu_inf 1 = 1 :=
      tendsto_nhds_unique (htend_mu 1) (by simp [fun n ↦ (hf_d n).1])
    have hfeas_inf : IsSumOfRatiosMeasFeasible K q mu_inf nu_inf :=
      ⟨hmu_inf.2.2.1, hmu_inf.2.2.2.1, (ENNReal.toReal_eq_one_iff (mu_inf Set.univ)).mp
          (by simpa [measureReal_def, hL_mu1] using (hmu_inf.2.2.2.2 1).2.symm),
        fun f ↦ (hmu_inf.2.2.2.2 f).1, fun ℓ ↦ ⟨(hnu_inf ℓ).2.2.1, (hnu_inf ℓ).2.2.2.1,
          fun f ↦ ((hnu_inf ℓ).2.2.2.2 f).1⟩, fun α ℓ ↦ by
          rw [← ((hnu_inf ℓ).2.2.2.2 _).2, ← (hmu_inf.2.2.2.2 _).2]
          exact tendsto_nhds_unique (htend_nu ℓ (monomial α 1 * q ℓ)) ((htend_mu _).congr'
            (Filter.Eventually.mono (Filter.eventually_ge_atTop α.degree) fun n hn ↦
              ((hf_d n).2.2.2.2.2 ℓ ⟨α, (hn.trans (hφ_mono.id_le n)).trans (by omega)⟩).symm))⟩
    have hobj_le : sumOfRatiosMeasObj p nu_inf ≤ r := by
      rw [show sumOfRatiosMeasObj p nu_inf = ∑ ℓ : ι, L_nu_inf ℓ (p ℓ) from
        Finset.sum_congr rfl fun ℓ _ ↦ ((hnu_inf ℓ).2.2.2.2 (p ℓ)).2.symm]
      exact le_of_tendsto (tendsto_finsetSum _ fun ℓ _ ↦ htend_nu ℓ (p ℓ))
        (Filter.Eventually.of_forall fun n ↦ (hobj_d (φ n)).le)
    linarith [sumOfRatiosOpt_le_sumOfRatiosMeasObj (p := p) hK hq hfeas_inf]
  · exact heq ▸ tendsto_atTop_iSup fun _ _ hd ↦ sumOfRatiosSDPEReal_mono hd s

/-- **Asymptotic Convergence (Real-Valued)**: when `K := basicClosedSet G ∩ pmiSet Q` is nonempty,
`sumOfRatiosSDP p q G Q d s` converges to `sumOfRatiosOpt p q K` in `ℝ` as `d → ∞`. -/
theorem tendsto_sumOfRatiosSDP [Finite σ] [Fintype τ] [Fintype ι]
    (p q : ι → MvPolynomial σ ℝ) (G : Set (MvPolynomial σ ℝ))
    (hArch : (AddSubmonoid.quadraticModuleClosure G).IsArchimedeanQuadraticModule)
    {Q : Matrix τ τ (MvPolynomial σ ℝ)} (hQ_symm : Qᵀ = Q) (s : ι → ℕ)
    (hKne : (basicClosedSet G ∩ pmiSet Q).Nonempty)
    (hq : ∀ x ∈ basicClosedSet G ∩ pmiSet Q, ∀ ℓ : ι, 0 < eval x (q ℓ)) :
    Filter.Tendsto (fun d ↦ sumOfRatiosSDP p q G Q d s) Filter.atTop
      (nhds (sumOfRatiosOpt p q (basicClosedSet G ∩ pmiSet Q))) := by
  have htend := tendsto_sumOfRatiosSDPEReal p q G hArch hQ_symm s hq
  rw [sumOfRatiosOptEReal_eq_coe_sumOfRatiosOpt hKne
    (bddBelow_sumOfRatiosEval_image (isCompact_inter_pmi hArch Q) hq)] at htend
  obtain ⟨D, hbdd⟩ := exists_bddBelow_sumOfRatiosSDP (p := p) hArch hQ_symm s hq
  let ⟨x₀, hx₀⟩ := hKne; exact EReal.tendsto_coe.mp (htend.congr' (Filter.Eventually.mono
    (Filter.eventually_ge_atTop D) fun d hd ↦ sumOfRatiosSDPEReal_eq_coe_sumOfRatiosSDP
      (let ⟨L_μ, L_ν, h, _⟩ := isSumOfRatiosSDPFeasible_of_isSumOfRatiosMeasFeasible d s (p := p)
        (isSumOfRatiosMeasFeasible_dirac (p := p) hx₀ (hq x₀ hx₀)).1; ⟨L_μ, L_ν, h⟩) (hbdd d hd)))

end Convergence

/-! ### Flat-extension atom extraction and global optimality -/

section FlatTruncation

variable {σ τ ι : Type*}

private lemma totalDegree_sub_le {σ : Type*} {p q : MvPolynomial σ ℝ} :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree :=
  (sub_eq_add_neg p q ▸ totalDegree_add p (-q)).trans (max_le_max_left _ <| by
    rw [show -q = C (-1 : ℝ) * q by simp]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]))

private lemma exists_atomic_rep_in_set_of_isFlatMomentMatrix [Finite σ] [Fintype τ]
    {m k : ℕ} {G : Set (MvPolynomial σ ℝ)} {Q : Matrix τ τ (MvPolynomial σ ℝ)}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hQ_symm : Qᵀ = Q)
    (hG_deg : ∀ g ∈ G, polyHalfDegree g ≤ k) (hQ_deg : pmiHalfDegree Q ≤ k)
    (hPSD : (momentMatrix m L).PosSemidef) (hflat : IsFlatMomentMatrix m k L)
    (hG_psd : ∀ g ∈ G, polyHalfDegree g ≤ m →
      (localizingMatrix (m - polyHalfDegree g) g L).PosSemidef)
    (hQ_psd : pmiHalfDegree Q ≤ m → (pmiLocalizingMatrix (m - pmiHalfDegree Q) Q L).PosSemidef) :
    let r := (momentMatrix m L).rank
    ∃ (pts : Fin r → σ → ℝ) (w : Fin r → ℝ) (interp : Fin r → MvPolynomial σ ℝ),
      Function.Injective pts ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = L 1 ∧
      (∀ i, pts i ∈ basicClosedSet G ∩ pmiSet Q) ∧
      (∀ f : MvPolynomial σ ℝ, f.totalDegree ≤ 2 * m → L f = ∑ i, w i * eval (pts i) f) ∧
      (∀ i, (interp i).totalDegree ≤ m - k) ∧
      (∀ i j, eval (pts j) (interp i) = if j = i then 1 else 0) :=
  letI : Fintype σ := Fintype.ofFinite σ
  let ⟨pts, w, interp, hinj, hw_pos, hw_sum, _, hrep, hdeg, heval⟩ :=
    exists_atomic_rep_of_isFlatMomentMatrix hPSD hflat
  have hmk : k ≤ m := (isFlatMomentMatrix_iff.mp hflat).2.1
  ⟨pts, w, interp, hinj, hw_pos, hw_sum, fun i ↦ ⟨fun g hg ↦
    eval_nonneg_of_posSemidef_localizingMatrix hmk (hG_deg g hg)
      (totalDegree_le_two_mul_polyHalfDegree g) hw_pos hrep hdeg heval
      (hG_psd g hg ((hG_deg g hg).trans hmk)) i, mem_pmiSet_iff.mpr <|
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by
      rw [Matrix.isHermitian_iff_isSymm]; ext a b
      simp [Matrix.transpose_apply, show Q b a = Q a b from congrFun (congrFun hQ_symm a) b])
      fun v ↦ by
        simpa only [star_trivial, ← eval_pmiScalarPoly] using
          eval_nonneg_of_posSemidef_localizingMatrix hmk hQ_deg
            ((totalDegree_le_two_mul_polyHalfDegree _).trans
              (Nat.mul_le_mul_left 2 (pmiScalarPoly_halfDegree_le_pmiHalfDegree Q v))) hw_pos
            hrep hdeg heval
            (posSemidef_localizingMatrix_pmiScalarPoly_of_posSemidef_pmiLocalizingMatrix
              (hQ_psd (hQ_deg.trans hmk)) v) i⟩, hrep, hdeg, heval⟩

/-- **Flatness of `L_μ` Alone**: `k`-flatness of `L_μ` extracts `r ≥ 1` atoms `pts i ∈ K`
satisfying `sumOfRatiosOptEReal p q K ≤ (sumOfRatiosEval p q (pts i) : EReal)`. -/
theorem exists_optimal_atoms_of_isFlatMomentMatrix_only [Finite σ] [Fintype τ] [Fintype ι]
    {p q : ι → MvPolynomial σ ℝ} {G : Set (MvPolynomial σ ℝ)}
    {Q : Matrix τ τ (MvPolynomial σ ℝ)} (hQ_symm : Qᵀ = Q) {d k : ℕ} {s : ι → ℕ}
    {L_μ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {L_ν : ι → MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hG_deg : ∀ g ∈ G, polyHalfDegree g ≤ k) (hQ_deg : pmiHalfDegree Q ≤ k)
    (hfeas : IsSumOfRatiosSDPFeasible d s G Q q L_μ L_ν) (hflat : IsFlatMomentMatrix d k L_μ) :
    let K := basicClosedSet G ∩ pmiSet Q; let r := (momentMatrix d L_μ).rank
    1 ≤ r ∧ ∃ (pts : Fin r → σ → ℝ) (w : Fin r → ℝ) (interp : Fin r → MvPolynomial σ ℝ),
      Function.Injective pts ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ (∀ i, pts i ∈ K) ∧
      (∀ f : MvPolynomial σ ℝ, f.totalDegree ≤ 2 * d → L_μ f = ∑ i, w i * eval (pts i) f) ∧
      (∀ i, (interp i).totalDegree ≤ d - k) ∧
      (∀ i j, eval (pts j) (interp i) = if j = i then 1 else 0) ∧
      (∀ i, sumOfRatiosOptEReal p q K ≤ (sumOfRatiosEval p q (pts i) : EReal)) ∧
      (BddBelow (sumOfRatiosEval p q '' K) →
        ∀ i, sumOfRatiosOpt p q K ≤ sumOfRatiosEval p q (pts i)) :=
  let hf := isSumOfRatiosSDPFeasible_iff.mp hfeas
  let ⟨pts, w, interp, hinj, hw_pos, hw_sum, hpts_K, hrep, hdeg, heval⟩ :=
    exists_atomic_rep_in_set_of_isFlatMomentMatrix hQ_symm hG_deg hQ_deg hf.2.1 hflat
      hf.2.2.1 hf.2.2.2.1
  ⟨one_le_rank_momentMatrix_of_map_one hf.1, pts, w, interp, hinj, hw_pos, hf.1 ▸ hw_sum,
    hpts_K, hrep, hdeg, heval, fun i ↦ sumOfRatiosOptEReal_le_eval (hpts_K i),
    fun hbdd i ↦ sumOfRatiosOpt_le_eval hbdd (hpts_K i)⟩

/-- A weighted sum bound `∑ i, w i * sumOfRatiosEval p q (pts i) ≤ sumOfRatiosOpt p q K + ε`
with positive weights summing to `1` yields an `ε`-optimal atom. -/
theorem exists_eps_optimal_atom_of_weighted_sum_le [Fintype ι] {p q : ι → MvPolynomial σ ℝ}
    {K : Set (σ → ℝ)} {r : ℕ} {pts : Fin r → σ → ℝ} {w : Fin r → ℝ} (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) (hpts : ∀ i, pts i ∈ K) {ε : ℝ}
    (hsum : ∑ i, w i * sumOfRatiosEval p q (pts i) ≤ sumOfRatiosOpt p q K + ε) :
    ∃ i : Fin r, pts i ∈ K ∧ sumOfRatiosEval p q (pts i) ≤ sumOfRatiosOpt p q K + ε := by
  rcases Nat.eq_zero_or_pos r with rfl | hr; · simp at hw_sum
  by_contra h; push Not at h
  have hlt := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hr⟩, Finset.mem_univ _⟩ fun i _ ↦
    mul_lt_mul_of_pos_left (h i (hpts i)) (hw_pos i)
  rw [← Finset.sum_mul, hw_sum, one_mul] at hlt; linarith

/-- **Joint Flat-Extension Representation**: under `IsFlatSumOfRatios d k s L_μ L_ν`, every
`L_ν ℓ` shares the same `r ≥ 1` atoms `pts i ∈ K` with weights `w i / eval (pts i) (q ℓ)` and
`sumOfRatiosSDPObj p L_ν = ∑ i, w i * sumOfRatiosEval p q (pts i)`. -/
theorem exists_atomic_rep_of_isFlatSumOfRatios [Fintype σ] [Fintype τ] [Fintype ι]
    {p q : ι → MvPolynomial σ ℝ} {G : Set (MvPolynomial σ ℝ)}
    {Q : Matrix τ τ (MvPolynomial σ ℝ)} (hQ_symm : Qᵀ = Q) {d k : ℕ} {s : ι → ℕ}
    {L_μ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {L_ν : ι → MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hG_deg : ∀ g ∈ G, polyHalfDegree g ≤ k) (hQ_deg : pmiHalfDegree Q ≤ k)
    (hq_deg : ∀ ℓ : ι, polyHalfDegree (q ℓ) ≤ s ℓ)
    (hp_deg : ∀ ℓ : ι, (p ℓ).totalDegree ≤ 2 * (d + s ℓ))
    (hq_pos : ∀ x ∈ basicClosedSet G ∩ pmiSet Q, ∀ ℓ : ι, 0 < eval x (q ℓ))
    (hfeas : IsSumOfRatiosSDPFeasible d s G Q q L_μ L_ν)
    (hflat : IsFlatSumOfRatios d k s L_μ L_ν) :
    let K := basicClosedSet G ∩ pmiSet Q; let r := (momentMatrix d L_μ).rank
    1 ≤ r ∧ ∃ (pts : Fin r → σ → ℝ) (w : Fin r → ℝ),
      Function.Injective pts ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ (∀ i, pts i ∈ K) ∧
      (∀ f : MvPolynomial σ ℝ, f.totalDegree ≤ 2 * d → L_μ f = ∑ i, w i * eval (pts i) f) ∧
      (∀ ℓ : ι, ∀ f : MvPolynomial σ ℝ, f.totalDegree ≤ 2 * (d + s ℓ) →
        L_ν ℓ f = ∑ i, (w i / eval (pts i) (q ℓ)) * eval (pts i) f) ∧
      sumOfRatiosSDPObj p L_ν = ∑ i, w i * sumOfRatiosEval p q (pts i) := by
  classical
  intro K r
  have hf := isSumOfRatiosSDPFeasible_iff.mp hfeas; have hfl := isFlatSumOfRatios_iff.mp hflat
  have hflat_μ := isFlatMomentMatrix_iff.mp hfl.1
  obtain ⟨hr, pts, w, interp, hinj, hw_pos, hw_sum, hpts_K, hrep_μ, hdeg, heval, -, -⟩ :=
    exists_optimal_atoms_of_isFlatMomentMatrix_only (p := p) hQ_symm hG_deg hQ_deg hfeas hfl.1
  have hmatch (ℓ : ι) {f : MvPolynomial σ ℝ} (hf_deg : f.totalDegree ≤ 2 * d) :
      L_ν ℓ (f * q ℓ) = L_μ f := by
    rw [poly_eq_sum_smul_monomial f, Finset.sum_mul, map_sum, map_sum]
    exact Finset.sum_congr rfl fun α hα ↦ by simp only [smul_mul_assoc, map_smul, smul_eq_mul,
      hf.2.2.2.2.2 ℓ ⟨α, (MvPolynomial.le_totalDegree hα).trans hf_deg⟩]
  have hrep_ν_all (ℓ : ι) : ∀ f : MvPolynomial σ ℝ, f.totalDegree ≤ 2 * (d + s ℓ) →
      L_ν ℓ f = ∑ i, (w i / eval (pts i) (q ℓ)) * eval (pts i) f := by
    obtain ⟨pts₀, w₀, _, _, hw₀_pos, _, hpts₀_K, hrep₀, _, _⟩ :=
      exists_atomic_rep_in_set_of_isFlatMomentMatrix hQ_symm hG_deg hQ_deg
        (hf.2.2.2.2.1 ℓ).1 (hfl.2 ℓ).1 (hf.2.2.2.2.1 ℓ).2.1 (hf.2.2.2.2.1 ℓ).2.2
    let er := finCongr (hfl.2 ℓ).2; let pts_ν := pts₀ ∘ er.symm; let w_ν := w₀ ∘ er.symm
    have hrep_ν {f : MvPolynomial σ ℝ} (hf_deg : f.totalDegree ≤ 2 * (d + s ℓ)) :
        L_ν ℓ f = ∑ j, w_ν j * eval (pts_ν j) f :=
      (hrep₀ f hf_deg).trans (Fintype.sum_equiv er.symm _ _ fun _ ↦ rfl).symm
    have hq_deg2 := (totalDegree_le_two_mul_polyHalfDegree (q ℓ)).trans
      (Nat.mul_le_mul_left 2 (hq_deg ℓ))
    have hdeg_mul {g : MvPolynomial σ ℝ} (hg : g.totalDegree ≤ 2 * d) :
        (g * q ℓ).totalDegree ≤ 2 * (d + s ℓ) := (totalDegree_mul _ _).trans (by omega)
    have hisq (i : Fin r) : (interp i ^ 2).totalDegree ≤ 2 * d :=
      (totalDegree_pow _ 2).trans (Nat.mul_le_mul_left 2 ((hdeg i).trans (by omega)))
    have hL_isq (i : Fin r) : L_ν ℓ (interp i ^ 2 * q ℓ) = w i := by
      rw [hmatch ℓ (hisq i), hrep_μ _ (hisq i), Finset.sum_eq_single i (fun a _ hai ↦ by simp
        [heval i a, hai]) (fun h ↦ absurd (Finset.mem_univ i) h)]; simp [heval i i]
    have hatom (i : Fin r) : ∃ j₀ : Fin r, pts_ν j₀ = pts i := by
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by
        rw [← hrep_ν (hdeg_mul (hisq i)), hL_isq i]; exact (hw_pos i).ne' :
        ∑ j, w_ν j * eval (pts_ν j) (interp i ^ 2 * q ℓ) ≠ 0)
      have hinterp_ne : eval (pts_ν j₀) (interp i) ≠ 0 := fun h0 ↦ by simp [h0] at hj₀
      refine ⟨j₀, funext fun t ↦ by_contra fun hne ↦ ?_⟩
      let u : MvPolynomial σ ℝ := (X t - C (pts i t)) * interp i
      have husq : (u ^ 2).totalDegree ≤ 2 * d := (totalDegree_pow _ 2).trans
        (Nat.mul_le_mul_left 2 ((totalDegree_mul _ _).trans <| by
          have := (totalDegree_sub_le (p := X t) (q := C (pts i t))).trans
            (max_le (totalDegree_X t).le (by simp))
          have := hdeg i; have := hflat_μ.1; have := hflat_μ.2.1; omega))
      have hsum0 : ∑ j, w_ν j * eval (pts_ν j) (u ^ 2 * q ℓ) = 0 := by
        rw [← hrep_ν (hdeg_mul husq), hmatch ℓ husq, hrep_μ _ husq]
        exact Finset.sum_eq_zero fun a _ ↦ by by_cases hai : a = i <;> simp [u, hai, heval]
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by
        simp only [map_mul, map_pow]; exact mul_nonneg (hw₀_pos _).le (mul_nonneg (sq_nonneg _)
          (hq_pos _ (hpts₀_K _) ℓ).le)).mp hsum0 j₀ (Finset.mem_univ _)
      simp only [u, map_mul, map_pow, map_sub, eval_X, eval_C] at hterm0
      exact absurd hterm0 (mul_ne_zero (hw₀_pos _).ne' (mul_ne_zero (pow_ne_zero 2
        (mul_ne_zero (sub_ne_zero.mpr hne) hinterp_ne)) (hq_pos _ (hpts₀_K _) ℓ).ne'))
    choose idx hidx using hatom
    let e : Fin r ≃ Fin r := Equiv.ofBijective idx
      (Finite.injective_iff_bijective.mp fun i₁ i₂ h ↦ hinj (by rw [← hidx i₁, ← hidx i₂, h]))
    have hpe (i : Fin r) : pts_ν (e i) = pts i := hidx i
    have hw_eq (i : Fin r) : w_ν (e i) = w i / eval (pts i) (q ℓ) :=
      (eq_div_iff (hq_pos _ (hpts_K i) ℓ).ne').mpr <| by
        rw [← hL_isq i, hrep_ν (hdeg_mul (hisq i)), ← Fintype.sum_equiv e _ _ fun _ ↦ rfl,
          Finset.sum_eq_single i (fun a _ hai ↦ by simp [hpe a, heval i a, hai])
            (fun h ↦ absurd (Finset.mem_univ i) h)]; simp [hpe i, heval i i]
    exact fun f hf_deg ↦ (hrep_ν hf_deg).trans
      (Fintype.sum_equiv e (fun i ↦ (w i / eval (pts i) (q ℓ)) * eval (pts i) f)
        (fun j ↦ w_ν j * eval (pts_ν j) f) fun i ↦ by rw [hpe i, hw_eq i]).symm
  refine ⟨hr, pts, w, hinj, hw_pos, hw_sum, hpts_K, hrep_μ, hrep_ν_all, ?_⟩
  rw [sumOfRatiosSDPObj_apply]; simp_rw [fun ℓ ↦ hrep_ν_all ℓ (p ℓ) (hp_deg ℓ),
    sumOfRatiosEval_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Global Optimality from Joint Flatness (`sumOfRatiosOpt` bound)**: when
`sumOfRatiosSDPObj p L_ν ≤ sumOfRatiosOpt p q K`, every extracted atom minimizes `sumOfRatiosEval`
on `K` and `sumOfRatiosSDPObj p L_ν = sumOfRatiosOpt p q K`. -/
theorem exists_global_optimal_atoms_of_isFlatSumOfRatios_of_le_opt [Fintype σ] [Fintype τ]
    [Fintype ι] {p q : ι → MvPolynomial σ ℝ} {G : Set (MvPolynomial σ ℝ)}
    {Q : Matrix τ τ (MvPolynomial σ ℝ)} (hQ_symm : Qᵀ = Q) {d k : ℕ} {s : ι → ℕ}
    {L_μ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {L_ν : ι → MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hG_deg : ∀ g ∈ G, polyHalfDegree g ≤ k) (hQ_deg : pmiHalfDegree Q ≤ k)
    (hq_deg : ∀ ℓ : ι, polyHalfDegree (q ℓ) ≤ s ℓ)
    (hp_deg : ∀ ℓ : ι, (p ℓ).totalDegree ≤ 2 * (d + s ℓ))
    (hq_pos : ∀ x ∈ basicClosedSet G ∩ pmiSet Q, ∀ ℓ : ι, 0 < eval x (q ℓ))
    (hfeas : IsSumOfRatiosSDPFeasible d s G Q q L_μ L_ν) (hflat : IsFlatSumOfRatios d k s L_μ L_ν)
    (hbdd : BddBelow (sumOfRatiosEval p q '' (basicClosedSet G ∩ pmiSet Q)))
    (hle : sumOfRatiosSDPObj p L_ν ≤ sumOfRatiosOpt p q (basicClosedSet G ∩ pmiSet Q)) :
    let K := basicClosedSet G ∩ pmiSet Q; let r := (momentMatrix d L_μ).rank
    1 ≤ r ∧ sumOfRatiosSDPObj p L_ν = sumOfRatiosOpt p q K ∧
    ∃ (pts : Fin r → σ → ℝ) (w : Fin r → ℝ),
      Function.Injective pts ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ (∀ i, pts i ∈ K) ∧
      (∀ f : MvPolynomial σ ℝ, f.totalDegree ≤ 2 * d → L_μ f = ∑ i, w i * eval (pts i) f) ∧
      (∀ ℓ : ι, ∀ f : MvPolynomial σ ℝ, f.totalDegree ≤ 2 * (d + s ℓ) →
        L_ν ℓ f = ∑ i, (w i / eval (pts i) (q ℓ)) * eval (pts i) f) ∧
      (∀ i, IsMinOn (sumOfRatiosEval p q) K (pts i)) ∧
      (∀ i, sumOfRatiosEval p q (pts i) = sumOfRatiosOpt p q K) := by
  intro K r
  obtain ⟨hr, pts, w, hinj, hw_pos, hw_sum, hpts_K, hrep_μ, hrep_ν, hobj⟩ :=
    exists_atomic_rep_of_isFlatSumOfRatios hQ_symm hG_deg hQ_deg hq_deg hp_deg hq_pos hfeas hflat
  have hnn i := mul_nonneg (hw_pos i).le (sub_nonneg.mpr (sumOfRatiosOpt_le_eval hbdd (hpts_K i)))
  have hsum0 : ∑ i, w i * (sumOfRatiosEval p q (pts i) - sumOfRatiosOpt p q K) = 0 :=
    le_antisymm (by simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum,
      one_mul, ← hobj]; linarith) (Finset.sum_nonneg fun i _ ↦ hnn i)
  have hi_eq (i) : sumOfRatiosEval p q (pts i) = sumOfRatiosOpt p q K := by
    linarith [(mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn j).mp
      hsum0 i (Finset.mem_univ i))).resolve_left (hw_pos i).ne']
  exact ⟨hr, by rw [hobj]; simp_rw [hi_eq, ← Finset.sum_mul, hw_sum, one_mul], pts, w, hinj,
    hw_pos, hw_sum, hpts_K, hrep_μ, hrep_ν,
    fun i _ hy ↦ (hi_eq i).symm ▸ sumOfRatiosOpt_le_eval hbdd hy, hi_eq⟩

/-- **Global Optimality from Joint Flatness at SDP Optimum**: if a jointly `k`-flat order-`d`
feasible pair attains `sumOfRatiosSDPEReal`, there is zero relaxation gap and every extracted atom
is a global minimizer on `K`. -/
theorem exists_global_optimal_atoms_of_isFlatSumOfRatios [Fintype σ] [Fintype τ] [Fintype ι]
    {p q : ι → MvPolynomial σ ℝ} {G : Set (MvPolynomial σ ℝ)}
    {Q : Matrix τ τ (MvPolynomial σ ℝ)} (hQ_symm : Qᵀ = Q) {d k : ℕ} {s : ι → ℕ}
    {L_μ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {L_ν : ι → MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hG_deg : ∀ g ∈ G, polyHalfDegree g ≤ k) (hQ_deg : pmiHalfDegree Q ≤ k)
    (hq_deg : ∀ ℓ : ι, polyHalfDegree (q ℓ) ≤ s ℓ)
    (hp_deg : ∀ ℓ : ι, (p ℓ).totalDegree ≤ 2 * (d + s ℓ))
    (hq_pos : ∀ x ∈ basicClosedSet G ∩ pmiSet Q, ∀ ℓ : ι, 0 < eval x (q ℓ))
    (hfeas : IsSumOfRatiosSDPFeasible d s G Q q L_μ L_ν) (hflat : IsFlatSumOfRatios d k s L_μ L_ν)
    (hopt : (sumOfRatiosSDPObj p L_ν : EReal) ≤ sumOfRatiosSDPEReal p q G Q d s) :
    let K := basicClosedSet G ∩ pmiSet Q; let r := (momentMatrix d L_μ).rank
    1 ≤ r ∧ sumOfRatiosSDP p q G Q d s = sumOfRatiosOpt p q K ∧
    ∃ (pts : Fin r → σ → ℝ) (w : Fin r → ℝ),
      Function.Injective pts ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ (∀ i, pts i ∈ K) ∧
      (∀ f : MvPolynomial σ ℝ, f.totalDegree ≤ 2 * d → L_μ f = ∑ i, w i * eval (pts i) f) ∧
      (∀ ℓ : ι, ∀ f : MvPolynomial σ ℝ, f.totalDegree ≤ 2 * (d + s ℓ) →
        L_ν ℓ f = ∑ i, (w i / eval (pts i) (q ℓ)) * eval (pts i) f) ∧
      (∀ i, IsMinOn (sumOfRatiosEval p q) K (pts i)) ∧
      (∀ i, sumOfRatiosEval p q (pts i) = sumOfRatiosOpt p q K) := by
  intro K r
  obtain ⟨hr0, pts0, _, _, _, _, _, hpts0_K, _⟩ := exists_optimal_atoms_of_isFlatMomentMatrix_only
    (p := p) (q := q) hQ_symm hG_deg hQ_deg hfeas (isFlatSumOfRatios_iff.mp hflat).1
  have hle_pt x (hx : x ∈ K) :=
    EReal.coe_le_coe_iff.mp (hopt.trans (sumOfRatiosSDPEReal_le_eval d s hx (hq_pos x hx)))
  obtain ⟨hr, hobj_eq, pts, w, hinj, hw_pos, hw_sum, hpts_K, hrep_μ, hrep_ν, hmin, heval⟩ :=
    exists_global_optimal_atoms_of_isFlatSumOfRatios_of_le_opt hQ_symm hG_deg hQ_deg hq_deg hp_deg
      hq_pos hfeas hflat ⟨_, fun _ ⟨x, hx, hv⟩ ↦ hv ▸ hle_pt x hx⟩
      (le_csInf ⟨_, pts0 ⟨0, hr0⟩, hpts0_K _, rfl⟩ fun _ ⟨x, hx, hv⟩ ↦ hv ▸ hle_pt x hx)
  have hsdp_lb {L_μ' L_ν'} (hf' : IsSumOfRatiosSDPFeasible d s G Q q L_μ' L_ν') :=
    EReal.coe_le_coe_iff.mp (hopt.trans (sumOfRatiosSDPEReal_le_sdpObj hf'))
  have hsdp_eq : sumOfRatiosSDP p q G Q d s = sumOfRatiosSDPObj p L_ν :=
    sumOfRatiosSDP_def p q G Q d s ▸ le_antisymm
      (csInf_le ⟨_, fun _ ⟨_, _, hf', hv⟩ ↦ hv ▸ hsdp_lb hf'⟩ ⟨L_μ, L_ν, hfeas, rfl⟩)
      (le_csInf ⟨_, L_μ, L_ν, hfeas, rfl⟩ fun _ ⟨_, _, hf', hv⟩ ↦ hv ▸ hsdp_lb hf')
  exact ⟨hr, hsdp_eq.trans hobj_eq, pts, w, hinj, hw_pos, hw_sum, hpts_K, hrep_μ, hrep_ν, hmin,
    heval⟩

end FlatTruncation

/-! ### Concrete optimality and sharpness witnesses -/

section Witnesses

private lemma rank_momentMatrix_aeval_zero {σ : Type*} [Finite σ] (m : ℕ) :
    (momentMatrix m (aeval (0 : σ → ℝ)).toLinearMap).rank = 1 := by
  have : Fintype σ := Fintype.ofFinite σ
  exact le_antisymm (by rw [momentMatrix_eval_eq_vecMulVec m 0]; exact Matrix.rank_vecMulVec_le _ _)
    (one_le_rank_momentMatrix_of_map_one (by simp))

private lemma rank_momentMatrix_half_smul {σ : Type*} [Finite σ] (m : ℕ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    (momentMatrix m ((1 / 2 : ℝ) • L)).rank = (momentMatrix m L).rank := by
  have : Fintype σ := Fintype.ofFinite σ
  rw [momentMatrix_smul]
  exact Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num))

/-- Concrete two-ratio optimality witness on `Fin 1` with `τ = Empty` (`G = {1 - X 0 ^ 2}`,
`Q = 0`, `p _ = 1`, `q = ![2 - X 0, 2 + X 0]`, `s _ = 1`), attaining `p^*_1 = p^* = P^* = 1`. -/
theorem sumOfRatios_fin1_fin2_empty_pmi_witness :
    let G : Set (MvPolynomial (Fin 1) ℝ) := {1 - X 0 ^ 2}
    let Q : Matrix Empty Empty (MvPolynomial (Fin 1) ℝ) := 0
    let p : Fin 2 → MvPolynomial (Fin 1) ℝ := fun _ ↦ 1
    let q : Fin 2 → MvPolynomial (Fin 1) ℝ := ![2 - X 0, 2 + X 0]
    let s : Fin 2 → ℕ := fun _ ↦ 1
    let L_μ : MvPolynomial (Fin 1) ℝ →ₗ[ℝ] ℝ := (aeval (0 : Fin 1 → ℝ)).toLinearMap
    let L_ν : Fin 2 → MvPolynomial (Fin 1) ℝ →ₗ[ℝ] ℝ := fun _ ↦ (1 / 2 : ℝ) • L_μ
    (AddSubmonoid.quadraticModuleClosure G).IsArchimedeanQuadraticModule ∧
    (0 : Fin 1 → ℝ) ∈ basicClosedSet G ∩ pmiSet Q ∧
    (∀ x ∈ basicClosedSet G ∩ pmiSet Q, ∀ ℓ : Fin 2, 0 < eval x (q ℓ)) ∧
    sumOfRatiosOpt p q (basicClosedSet G ∩ pmiSet Q) = 1 ∧
    sumOfRatiosMeasLP p q (basicClosedSet G ∩ pmiSet Q) = 1 ∧
    IsSumOfRatiosSDPFeasible 1 s G Q q L_μ L_ν ∧ IsFlatSumOfRatios 1 1 s L_μ L_ν ∧
    (momentMatrix 1 L_μ).rank = 1 ∧ sumOfRatiosSDPObj p L_ν = 1 ∧
    sumOfRatiosSDP p q G Q 1 s = 1 := by
  intro G Q p q s L_μ L_ν
  have hArch := AddSubmonoid.isArchimedeanQuadraticModule_quadraticModuleClosure_one_sub_sq.1
  have h0_K : (0 : Fin 1 → ℝ) ∈ basicClosedSet G ∩ pmiSet Q :=
    ⟨fun _ hg ↦ hg.symm ▸ by simp, by rw [pmiSet_empty]; trivial⟩
  have hq_pos : ∀ x ∈ basicClosedSet G ∩ pmiSet Q, ∀ ℓ : Fin 2, 0 < eval x (q ℓ) := fun x hx ℓ ↦
    have h0 : 0 ≤ 1 - x 0 ^ 2 := by simpa using hx.1 _ rfl
    by fin_cases ℓ <;> simp [q] <;> nlinarith [sq_nonneg (x 0 + 1), sq_nonneg (x 0 - 1)]
  have h1_le {x : Fin 1 → ℝ} (hx : x ∈ basicClosedSet G ∩ pmiSet Q) :
      1 ≤ sumOfRatiosEval p q x := by
    have h0p := hq_pos x hx 0; have h1p := hq_pos x hx 1
    simp only [sumOfRatiosEval_apply, Fin.sum_univ_two, Fin.isValue, p, q, map_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_add, map_ofNat, eval_X] at h0p h1p ⊢
    rw [div_add_div _ _ h0p.ne' h1p.ne', le_div_iff₀ (mul_pos h0p h1p)]
    nlinarith [sq_nonneg (x 0)]
  have hopt1 : sumOfRatiosOpt p q (basicClosedSet G ∩ pmiSet Q) = 1 := le_antisymm
    ((sumOfRatiosOpt_le_eval ⟨1, fun _ ⟨_, hx, hv⟩ ↦ hv ▸ h1_le hx⟩ h0_K).trans_eq
      (by simp [sumOfRatiosEval_apply, p, q, map_ofNat]; norm_num))
    (le_csInf ⟨_, _, h0_K, rfl⟩ fun _ ⟨_, hx, hv⟩ ↦ hv ▸ h1_le hx)
  have hfeas : IsSumOfRatiosSDPFeasible 1 s G Q q L_μ L_ν := isSumOfRatiosSDPFeasible_iff.mpr
    ⟨by simp [L_μ], posSemidef_momentMatrix_eval 1 0,
      fun _ hg _ ↦ hg.symm ▸ posSemidef_localizingMatrix_eval_of_nonneg _ (by simp),
      fun _ ↦ pmiLocalizingMatrix_zero_mat _ _ ▸ Matrix.PosSemidef.zero, fun _ ↦
        ⟨(momentMatrix_smul _ _ _).symm ▸ (posSemidef_momentMatrix_eval _ 0).smul (by norm_num),
        fun _ hg _ ↦ hg.symm ▸ (localizingMatrix_smul_map _ _ _ _).symm ▸
          (posSemidef_localizingMatrix_eval_of_nonneg _ (by simp)).smul (by norm_num),
        fun _ ↦ pmiLocalizingMatrix_zero_mat _ _ ▸ Matrix.PosSemidef.zero⟩,
      fun ℓ α ↦ by fin_cases ℓ <;> simp [L_ν, L_μ, q, map_ofNat] <;> ring⟩
  have hobj1 : sumOfRatiosSDPObj p L_ν = 1 := by simp [sumOfRatiosSDPObj_apply, p, L_ν, L_μ]
  have hsdp_lb : ∀ L_μ' L_ν', IsSumOfRatiosSDPFeasible 1 s G Q q L_μ' L_ν' →
      1 ≤ sumOfRatiosSDPObj p L_ν' := fun L_μ' L_ν' hf' ↦ by
    rcases isSumOfRatiosSDPFeasible_iff.mp hf' with ⟨h1', hmom', hG', _, hν', hmatch'⟩
    set m₁ := L_μ' (X 0)
    have hX2 : m₁ ^ 2 ≤ L_μ' (X 0 ^ 2) := by
      have h0 := posSemidef_momentMatrix_iff.mp hmom' ((X 0 - C m₁) ^ 2)
        (isBoundedDegreeSOS_sq (totalDegree_sub_le.trans (by simp)))
      rw [show (X (0 : Fin 1) - C m₁) ^ 2 = X 0 ^ 2 - (2 * m₁) • X 0 + (m₁ ^ 2) • 1 by
        simp only [sub_sq, smul_eq_C_mul, map_mul, map_pow, map_ofNat]; ring] at h0
      simp only [map_add, map_sub, map_smul, h1', smul_eq_mul] at h0; linarith
    have hloc1 : L_μ' (X 0 ^ 2) ≤ 1 := by
      have h0 := posSemidef_localizingMatrix_iff.mp (hG' _ rfl (polyHalfDegree_le_iff.mpr
        (totalDegree_sub_le.trans (by simp)))) 1 (isBoundedDegreeSOS_one _)
      rw [mul_one, map_sub, h1'] at h0; linarith
    have h2m : 0 < 2 - m₁ := by nlinarith [sq_nonneg (m₁ - 1)]
    have h2p : 0 < 2 + m₁ := by nlinarith [sq_nonneg (m₁ + 1)]
    have hm0 (ℓ : Fin 2) : L_ν' ℓ (q ℓ) = 1 := by simpa [h1'] using hmatch' ℓ ⟨0, by simp⟩
    have hmX (ℓ : Fin 2) : L_ν' ℓ (X 0 * q ℓ) = m₁ := hmatch' ℓ ⟨Finsupp.single 0 1, by simp⟩
    have hqdeg (ℓ : Fin 2) : (q ℓ).totalDegree ≤ 1 := by
      fin_cases ℓ <;> dsimp [q] <;> [exact totalDegree_sub_le.trans (by simp [← map_ofNat C 2]);
        exact (totalDegree_add _ _).trans (by simp [← map_ofNat C 2])]
    have hlb_ℓ ℓ {a : ℝ} (ha : 0 < a) (hqa : L_ν' ℓ (q ℓ ^ 2) = a⁻¹) : a ≤ L_ν' ℓ 1 := by
      have h0 := posSemidef_momentMatrix_iff.mp (hν' ℓ).1 ((C a * q ℓ - 1) ^ 2)
        (isBoundedDegreeSOS_sq (totalDegree_sub_le.trans (max_le ((totalDegree_mul _ _).trans
          (by rw [totalDegree_C, zero_add]; exact (hqdeg ℓ).trans (by simp [s]))) (by simp))))
      rw [show (C a * q ℓ - 1) ^ 2 = (a ^ 2) • (q ℓ ^ 2) - (2 * a) • q ℓ + 1 by
        simp only [sub_sq, smul_eq_C_mul, map_pow, map_mul, map_ofNat]; ring] at h0
      simp only [map_add, map_sub, map_smul, smul_eq_mul, hqa, hm0 ℓ] at h0
      linarith [show a ^ 2 * a⁻¹ = a by field_simp [ha.ne']]
    have hν0 := hlb_ℓ 0 (inv_pos.mpr h2m) (by rw [show q 0 ^ 2 = (2 : ℝ) • q 0 - X 0 * q 0 by
      simp [q, smul_eq_C_mul, map_ofNat]; ring]; simp [hm0 0, hmX 0])
    have hν1 := hlb_ℓ 1 (inv_pos.mpr h2p) (by rw [show q 1 ^ 2 = (2 : ℝ) • q 1 + X 0 * q 1 by
      simp [q, smul_eq_C_mul, map_ofNat]; ring]; simp [hm0 1, hmX 1])
    have : 1 ≤ (2 - m₁)⁻¹ + (2 + m₁)⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div, div_add_div _ _ h2m.ne' h2p.ne',
        le_div_iff₀ (mul_pos h2m h2p)]; nlinarith
    simp only [sumOfRatiosSDPObj_apply, Fin.sum_univ_two, Fin.isValue, p]; linarith
  have hrk (ℓ : Fin 2) (m : ℕ) : (momentMatrix m (L_ν ℓ)).rank = 1 := by
    simp only [L_ν, L_μ, rank_momentMatrix_half_smul, rank_momentMatrix_aeval_zero]
  exact ⟨hArch, h0_K, hq_pos, hopt1,
    sumOfRatiosMeasLP_eq_opt ⟨0, h0_K⟩ (isCompact_inter_pmi hArch Q) hq_pos ▸ hopt1, hfeas,
    isFlatSumOfRatios_iff.mpr ⟨⟨le_rfl, le_rfl, by simp only [L_μ, rank_momentMatrix_aeval_zero]⟩,
      fun ℓ ↦ ⟨⟨le_rfl, by simp [s], (hrk ℓ _).trans (hrk ℓ 1).symm⟩,
        (hrk ℓ _).trans (rank_momentMatrix_aeval_zero 1).symm⟩⟩,
    rank_momentMatrix_aeval_zero 1, hobj1, sumOfRatiosSDP_def p q G Q 1 s ▸ le_antisymm
      (csInf_le ⟨1, fun _ ⟨_, _, hf', hv⟩ ↦ hv ▸ hsdp_lb _ _ hf'⟩ ⟨L_μ, L_ν, hfeas, hobj1.symm⟩)
      (le_csInf ⟨1, L_μ, L_ν, hfeas, hobj1.symm⟩ fun _ ⟨_, _, hf', hv⟩ ↦ hv ▸ hsdp_lb _ _ hf')⟩

/-- Sharpness witness for strict denominator positivity on `K = [0, 1]` with `q _ = X 0`, where
`sumOfRatiosOptEReal = sumOfRatiosMeasLPEReal = sumOfRatiosSDPEReal = ⊥` at every order `d`. -/
theorem sumOfRatios_denominator_vanishing_sharpness :
    let G : Set (MvPolynomial (Fin 1) ℝ) := {X 0, 1 - X 0}
    let Q : Matrix Empty Empty (MvPolynomial (Fin 1) ℝ) := 0
    let p : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ -1
    let q : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ X 0
    let s : Fin 1 → ℕ := fun _ ↦ 1
    (AddSubmonoid.quadraticModuleClosure G).IsArchimedeanQuadraticModule ∧
    IsCompact (basicClosedSet G ∩ pmiSet Q) ∧ (0 : Fin 1 → ℝ) ∈ basicClosedSet G ∩ pmiSet Q ∧
    eval (0 : Fin 1 → ℝ) (q 0) = 0 ∧
    (∀ x ∈ basicClosedSet G ∩ pmiSet Q, x 0 ≠ 0 → 0 < eval x (q 0)) ∧
    sumOfRatiosOptEReal p q (basicClosedSet G ∩ pmiSet Q) = ⊥ ∧
    sumOfRatiosMeasLPEReal p q (basicClosedSet G ∩ pmiSet Q) = ⊥ ∧
    (∀ d : ℕ, sumOfRatiosSDPEReal p q G Q d s = ⊥) := by
  intro G Q p q s
  have hArch := isArchimedeanQuadraticModule_of_box_bounds (G := G) (a := fun _ ↦ 0)
    (b := fun _ ↦ 1) (fun i ↦ by fin_cases i; simp [G]) (fun i ↦ by fin_cases i; simp [G])
  have heq_bot {z : EReal} (hz : ∀ n : ℕ, z ≤ (-(n + 1 : ℝ) : EReal)) : z = ⊥ := by
    cases z with
    | bot => rfl | top => exact absurd (hz 0) (not_le_of_gt (EReal.coe_lt_top _))
    | coe a => obtain ⟨n, _⟩ := exists_nat_gt (-a); linarith [EReal.coe_le_coe_iff.mp (hz n)]
  have hpt (n : ℕ) : let x : Fin 1 → ℝ := fun _ ↦ 1 / ((n : ℝ) + 1)
      x ∈ basicClosedSet G ∩ pmiSet Q ∧ (∀ ℓ : Fin 1, 0 < eval x (q ℓ)) ∧
        sumOfRatiosEval p q x = -((n : ℝ) + 1) :=
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    ⟨⟨fun _ hg ↦ by rcases hg with rfl | rfl <;>
        simp [hpos.le, inv_le_one_of_one_le₀ (by linarith : 1 ≤ (n : ℝ) + 1)],
      by rw [pmiSet_empty]; trivial⟩, fun _ ↦ by simp [q, hpos], by simp [p, q]⟩
  refine ⟨hArch, isCompact_inter_pmi hArch Q, ⟨fun _ hg ↦ by rcases hg with rfl | rfl <;> simp,
      by rw [pmiSet_empty]; trivial⟩, by simp [q], fun x hx hne ↦ by
      simp only [q, eval_X]; exact lt_of_le_of_ne (by simpa using hx.1 _ (Set.mem_insert _ _))
        hne.symm,
    heq_bot fun n ↦ (sumOfRatiosOptEReal_le_eval (hpt n).1).trans_eq (congrArg _ (hpt n).2.2),
    heq_bot fun n ↦ (sumOfRatiosMeasLPEReal_le_eval (hpt n).1 (hpt n).2.1).trans_eq
      (congrArg _ (hpt n).2.2), fun d ↦ heq_bot fun n ↦
      (sumOfRatiosSDPEReal_le_eval d s (hpt n).1 (hpt n).2.1).trans_eq (congrArg _ (hpt n).2.2)⟩

/-- Sharpness witness for the Archimedean hypothesis over `MvPolynomial.hyperbolaSectorSet`. -/
theorem sumOfRatios_nonArchimedean_sharpness :
    let G := MvPolynomial.hyperbolaSectorSet
    let Q : Matrix Empty Empty (MvPolynomial (Fin 2) ℝ) := 0
    (basicClosedSet G ∩ pmiSet Q).Nonempty ∧ IsCompact (basicClosedSet G ∩ pmiSet Q) ∧
    ¬ (AddSubmonoid.quadraticModuleClosure G).IsArchimedeanQuadraticModule ∧
    (∀ x ∈ basicClosedSet G ∩ pmiSet Q, 0 < eval x (3 - X 0)) ∧
    (3 - X 0 : MvPolynomial (Fin 2) ℝ) ∉ AddSubmonoid.quadraticModuleClosure G := by
  intro G Q; obtain ⟨hne, hK, hnotArch, hpos, hnotMem, _⟩ :=
    MvPolynomial.isCompact_and_not_isArchimedeanQuadraticModule_hyperbolaSectorSet
  rw [pmiSet_empty, Set.inter_univ]; exact ⟨hne, hK, hnotArch, hpos, hnotMem⟩

end Witnesses

end Optimization.SumOfSquares
