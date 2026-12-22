module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Combinatorics.SimpleGraph.Measurable.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable.Realize

/-!
# Exponential Random Graph Models and Independent-Edge Graph PMFs

This module develops a paper-independent, universe-polymorphic foundation for finite exponential
random graph models (ERGMs) and canonical independent-edge random graph probability mass functions
on `SimpleGraph V`. All proofs use standard Lean axioms.

1. **Logit and sigmoid algebra**: `Real.logit` as the inverse of `Real.sigmoid` on `(0, 1)`,
   together with the exponential-tilt shift identity `Real.sigmoid_logit_add`.
2. **Exponential random graph models**: unnormalized ERGM weights `SimpleGraph.ergmWeight`,
   partition function `SimpleGraph.ergmPartition`, log-partition function
   `SimpleGraph.ergmLogPartition`, normalized probability mass function `SimpleGraph.ergmPMF`,
   and entropic tilting weights `SimpleGraph.entropicTiltWeight`.
3. **Independent-edge random graphs and canonical specializations**: `SimpleGraph.indepEdgeWeight`
   and `SimpleGraph.indepEdgePMF`, the Erdős–Rényi PMF `SimpleGraph.erdosRenyiPMF` and its
   measure-level equivalence with `SimpleGraph.binomialRandom`, block edge counts
   `SimpleGraph.blockEdgeCount`, stochastic block models `SimpleGraph.sbmPMF`, and logistic
   random dot product graphs `SimpleGraph.logisticRdpgPMF`.
4. **Non-degenerate concrete witnesses**: explicit non-trivial realizations on `Fin 3` for
   `erdosRenyiPMF`, `sbmPMF`, `logisticRdpgPMF`, and `ergmPMF`.

## Main declarations

- `Real.logit`, `Real.logit_def`, `Real.logit_sigmoid`, `Real.sigmoid_logit`,
  `Real.sigmoid_logit_add`.
- `SimpleGraph.ergmWeight`, `SimpleGraph.ergmWeight_def`, `SimpleGraph.ergmWeight_nonneg`,
  `SimpleGraph.ergmWeight_pos`, `SimpleGraph.ergmPartition`, `SimpleGraph.ergmPartition_def`,
  `SimpleGraph.ergmPartition_pos`, `SimpleGraph.ergmLogPartition`,
  `SimpleGraph.ergmLogPartition_def`, `SimpleGraph.exp_ergmLogPartition`,
  `SimpleGraph.ergmPMF`, `SimpleGraph.ergmPMF_apply`, `SimpleGraph.ergmPMF_toReal_apply`,
  `SimpleGraph.ergmPMF_apply_eq_div`, `SimpleGraph.ergmPMF_toReal_eq_div`,
  `SimpleGraph.ergmPMF_ne_zero_iff`, `SimpleGraph.entropicTiltWeight`,
  `SimpleGraph.entropicTiltWeight_def`, `SimpleGraph.entropicTiltWeight_pos`,
  `SimpleGraph.entropicTiltWeight_nonneg`.
- `SimpleGraph.indepEdgeWeight`, `SimpleGraph.indepEdgeWeight_def`,
  `SimpleGraph.indepEdgeWeight_nonneg`, `SimpleGraph.indepEdgeWeight_pos_of_mem_Ioo`,
  `SimpleGraph.sum_indepEdgeWeight_eq_one`, `SimpleGraph.indepEdgeWeight_const`,
  `SimpleGraph.indepEdgePMF`, `SimpleGraph.indepEdgePMF_apply`,
  `SimpleGraph.indepEdgePMF_toReal_apply`, `SimpleGraph.indepEdgePMF_pos_of_mem_Ioo`.
- `SimpleGraph.erdosRenyiPMF`, `SimpleGraph.erdosRenyiPMF_def`,
  `SimpleGraph.erdosRenyiPMF_toReal_apply`,
  `SimpleGraph.erdosRenyiPMF_toMeasure_eq_binomialRandom`.
- `SimpleGraph.blockEdgeCount`, `SimpleGraph.blockEdgeCount_def`,
  `SimpleGraph.blockEdgeCount_symm`, `SimpleGraph.sum_blockEdgeCount_eq_edgeFinset_card`,
  `SimpleGraph.sbmPMF`, `SimpleGraph.sbmPMF_def`, `SimpleGraph.sbmPMF_toReal_apply`,
  `SimpleGraph.logisticRdpgPMF`, `SimpleGraph.logisticRdpgPMF_def`,
  `SimpleGraph.logisticRdpgPMF_toReal_apply`, `SimpleGraph.logisticRdpgPMF_pos`.
- `SimpleGraph.erdosRenyiPMF_fin3_bot_toReal`, `SimpleGraph.sbmPMF_fin3_nonuniform`,
  `SimpleGraph.logisticRdpgPMF_fin3_nonuniform`, `SimpleGraph.ergmPMF_fin3_nonuniform`.
-/

public section

/-! ### 1. Logit and sigmoid algebra -/

namespace Real

/-- The log-odds (logit) function `p ↦ log (p / (1 - p))`. -/
noncomputable def logit (p : ℝ) : ℝ :=
  Real.log (p / (1 - p))

/-- Definitional unfolding of `Real.logit`. -/
theorem logit_def (p : ℝ) : logit p = Real.log (p / (1 - p)) := by rfl

/-- The logit function is a left inverse to `Real.sigmoid` on all of `ℝ`. -/
@[simp]
theorem logit_sigmoid (x : ℝ) : logit (sigmoid x) = x := by
  rw [logit_def]
  have hpos : 0 < sigmoid x := sigmoid_pos x
  have hsub : 1 - sigmoid x = sigmoid x * Real.exp (-x) := by
    rw [← sigmoid_neg, sigmoid_mul_rexp_neg]
  rw [hsub, div_mul_eq_div_div, div_self hpos.ne', one_div, ← Real.exp_neg, neg_neg,
    Real.log_exp]

/-- The logistic sigmoid is a left inverse to `Real.logit` on `(0, 1)`. -/
@[simp]
theorem sigmoid_logit {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    sigmoid (logit p) = p := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  rw [sigmoid_def, logit_def, Real.exp_neg, Real.exp_log (div_pos hp0 h1p), inv_div]
  have hne : p ≠ 0 := hp0.ne'
  field_simp [hne]
  ring

/-- Additive shift of log-odds under the logistic sigmoid. -/
theorem sigmoid_logit_add {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (t : ℝ) :
    sigmoid (logit p + t) = Real.exp t * p / (Real.exp t * p + (1 - p)) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have het : 0 < Real.exp t := Real.exp_pos t
  have hden : 0 < Real.exp t * p + (1 - p) := by positivity
  rw [sigmoid_def, logit_def, neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
    Real.exp_log (div_pos hp0 h1p), inv_div]
  field_simp [hp0.ne', het.ne', hden.ne']

end Real

/-! ### 2. Exponential random graph models (ERGMs) -/

namespace SimpleGraph

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

section ERGM

/-- Unnormalized exponential random graph weight `exp (∑ i, θ i * T G i) * μ G`. -/
noncomputable def ergmWeight {V : Type*} {d : ℕ}
    (μ : SimpleGraph V → ℝ) (T : SimpleGraph V → Fin d → ℝ)
    (θ : Fin d → ℝ) (G : SimpleGraph V) : ℝ :=
  Real.exp (∑ i : Fin d, θ i * T G i) * μ G

/-- Definitional unfolding of `SimpleGraph.ergmWeight`. -/
theorem ergmWeight_def {V : Type*} {d : ℕ}
    (μ : SimpleGraph V → ℝ) (T : SimpleGraph V → Fin d → ℝ)
    (θ : Fin d → ℝ) (G : SimpleGraph V) :
    ergmWeight μ T θ G = Real.exp (∑ i : Fin d, θ i * T G i) * μ G := by rfl

/-- `SimpleGraph.ergmWeight` is nonnegative whenever the base weight `μ G` is nonnegative. -/
theorem ergmWeight_nonneg {V : Type*} {d : ℕ}
    {μ : SimpleGraph V → ℝ} {T : SimpleGraph V → Fin d → ℝ}
    {θ : Fin d → ℝ} {G : SimpleGraph V} (hμ : 0 ≤ μ G) :
    0 ≤ ergmWeight μ T θ G := by
  rw [ergmWeight_def]
  exact mul_nonneg (Real.exp_nonneg _) hμ

/-- `SimpleGraph.ergmWeight` is strictly positive whenever the base weight `μ G` is positive. -/
theorem ergmWeight_pos {V : Type*} {d : ℕ}
    {μ : SimpleGraph V → ℝ} {T : SimpleGraph V → Fin d → ℝ}
    {θ : Fin d → ℝ} {G : SimpleGraph V} (hμ : 0 < μ G) :
    0 < ergmWeight μ T θ G := by
  rw [ergmWeight_def]
  exact mul_pos (Real.exp_pos _) hμ

/-- Partition function (normalizing constant) of a finite exponential random graph model. -/
noncomputable def ergmPartition {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (μ : SimpleGraph V → ℝ) (T : SimpleGraph V → Fin d → ℝ) (θ : Fin d → ℝ) : ℝ :=
  ∑ G : SimpleGraph V, ergmWeight μ T θ G

/-- Definitional unfolding of `SimpleGraph.ergmPartition`. -/
theorem ergmPartition_def {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (μ : SimpleGraph V → ℝ) (T : SimpleGraph V → Fin d → ℝ) (θ : Fin d → ℝ) :
    ergmPartition μ T θ = ∑ G : SimpleGraph V, ergmWeight μ T θ G := by rfl

/-- The ERGM partition function is strictly positive whenever `μ` is nonnegative and strictly
positive on at least one graph. -/
theorem ergmPartition_pos {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {μ : SimpleGraph V → ℝ} {T : SimpleGraph V → Fin d → ℝ} {θ : Fin d → ℝ}
    (hμ_nn : ∀ G, 0 ≤ μ G) (hμ_pos : ∃ G, 0 < μ G) :
    0 < ergmPartition μ T θ := by
  rcases hμ_pos with ⟨G₀, hG₀⟩
  rw [ergmPartition_def]
  exact Finset.sum_pos' (fun G _ ↦ ergmWeight_nonneg (hμ_nn G))
    ⟨G₀, Finset.mem_univ G₀, ergmWeight_pos hG₀⟩

/-- Log-partition function (cumulant generating function) of a finite ERGM. -/
noncomputable def ergmLogPartition {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (μ : SimpleGraph V → ℝ) (T : SimpleGraph V → Fin d → ℝ) (θ : Fin d → ℝ) : ℝ :=
  Real.log (ergmPartition μ T θ)

/-- Definitional unfolding of `SimpleGraph.ergmLogPartition`. -/
theorem ergmLogPartition_def {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (μ : SimpleGraph V → ℝ) (T : SimpleGraph V → Fin d → ℝ) (θ : Fin d → ℝ) :
    ergmLogPartition μ T θ = Real.log (ergmPartition μ T θ) := by rfl

/-- Exponentiating the ERGM log-partition function recovers `SimpleGraph.ergmPartition`. -/
theorem exp_ergmLogPartition {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {μ : SimpleGraph V → ℝ} {T : SimpleGraph V → Fin d → ℝ} {θ : Fin d → ℝ}
    (hμ_nn : ∀ G, 0 ≤ μ G) (hμ_pos : ∃ G, 0 < μ G) :
    Real.exp (ergmLogPartition μ T θ) = ergmPartition μ T θ := by
  rw [ergmLogPartition_def, Real.exp_log (ergmPartition_pos hμ_nn hμ_pos)]

private theorem ergm_real_mass_eq_div {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {μ : SimpleGraph V → ℝ} {T : SimpleGraph V → Fin d → ℝ} {θ : Fin d → ℝ}
    (hμ_nn : ∀ G, 0 ≤ μ G) (hμ_pos : ∃ G, 0 < μ G) (G : SimpleGraph V) :
    Real.exp (∑ i : Fin d, θ i * T G i - ergmLogPartition μ T θ) * μ G =
      ergmWeight μ T θ G / ergmPartition μ T θ := by
  rw [Real.exp_sub, exp_ergmLogPartition hμ_nn hμ_pos, ergmWeight_def, div_mul_eq_mul_div]

/-- The probability mass function of a finite exponential random graph model with base measure
`μ`, sufficient statistic `T`, and natural parameter `θ`. -/
noncomputable def ergmPMF {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (μ : SimpleGraph V → ℝ) (T : SimpleGraph V → Fin d → ℝ) (θ : Fin d → ℝ)
    (hμ_nn : ∀ G, 0 ≤ μ G) (hμ_pos : ∃ G, 0 < μ G) : PMF (SimpleGraph V) :=
  PMF.ofFintype
    (fun G ↦ ENNReal.ofReal
      (Real.exp (∑ i : Fin d, θ i * T G i - ergmLogPartition μ T θ) * μ G)) <| by
    have hnn : ∀ G : SimpleGraph V,
        0 ≤ Real.exp (∑ i : Fin d, θ i * T G i - ergmLogPartition μ T θ) * μ G :=
      fun G ↦ mul_nonneg (Real.exp_nonneg _) (hμ_nn G)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun G _ ↦ hnn G)]
    have hsum : (∑ G : SimpleGraph V,
        Real.exp (∑ i : Fin d, θ i * T G i - ergmLogPartition μ T θ) * μ G) = 1 := by
      simp_rw [ergm_real_mass_eq_div hμ_nn hμ_pos, ← Finset.sum_div, ← ergmPartition_def]
      exact div_self (ergmPartition_pos hμ_nn hμ_pos).ne'
    rw [hsum, ENNReal.ofReal_one]

/-- Pointwise evaluation of `SimpleGraph.ergmPMF` in `ℝ≥0∞`. -/
@[simp]
theorem ergmPMF_apply {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (μ : SimpleGraph V → ℝ) (T : SimpleGraph V → Fin d → ℝ) (θ : Fin d → ℝ)
    (hμ_nn : ∀ G, 0 ≤ μ G) (hμ_pos : ∃ G, 0 < μ G) (G : SimpleGraph V) :
    ergmPMF μ T θ hμ_nn hμ_pos G =
      ENNReal.ofReal
        (Real.exp (∑ i : Fin d, θ i * T G i - ergmLogPartition μ T θ) * μ G) := by
  simp [ergmPMF]

/-- Pointwise real-valued probability mass of `SimpleGraph.ergmPMF`. -/
theorem ergmPMF_toReal_apply {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (μ : SimpleGraph V → ℝ) (T : SimpleGraph V → Fin d → ℝ) (θ : Fin d → ℝ)
    (hμ_nn : ∀ G, 0 ≤ μ G) (hμ_pos : ∃ G, 0 < μ G) (G : SimpleGraph V) :
    (ergmPMF μ T θ hμ_nn hμ_pos G).toReal =
      Real.exp (∑ i : Fin d, θ i * T G i - ergmLogPartition μ T θ) * μ G := by
  rw [ergmPMF_apply, ENNReal.toReal_ofReal (mul_nonneg (Real.exp_nonneg _) (hμ_nn G))]

/-- Ratio representation of `SimpleGraph.ergmPMF` in `ℝ≥0∞`. -/
theorem ergmPMF_apply_eq_div {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (μ : SimpleGraph V → ℝ) (T : SimpleGraph V → Fin d → ℝ) (θ : Fin d → ℝ)
    (hμ_nn : ∀ G, 0 ≤ μ G) (hμ_pos : ∃ G, 0 < μ G) (G : SimpleGraph V) :
    ergmPMF μ T θ hμ_nn hμ_pos G =
      ENNReal.ofReal (ergmWeight μ T θ G / ergmPartition μ T θ) := by
  rw [ergmPMF_apply, ergm_real_mass_eq_div hμ_nn hμ_pos]

/-- Ratio representation of `(SimpleGraph.ergmPMF ... G).toReal`. -/
theorem ergmPMF_toReal_eq_div {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (μ : SimpleGraph V → ℝ) (T : SimpleGraph V → Fin d → ℝ) (θ : Fin d → ℝ)
    (hμ_nn : ∀ G, 0 ≤ μ G) (hμ_pos : ∃ G, 0 < μ G) (G : SimpleGraph V) :
    (ergmPMF μ T θ hμ_nn hμ_pos G).toReal = ergmWeight μ T θ G / ergmPartition μ T θ := by
  rw [ergmPMF_toReal_apply, ergm_real_mass_eq_div hμ_nn hμ_pos]

/-- A graph lies in the support of `SimpleGraph.ergmPMF` if and only if `0 < μ G`. -/
theorem ergmPMF_ne_zero_iff {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (μ : SimpleGraph V → ℝ) (T : SimpleGraph V → Fin d → ℝ) (θ : Fin d → ℝ)
    (hμ_nn : ∀ G, 0 ≤ μ G) (hμ_pos : ∃ G, 0 < μ G) (G : SimpleGraph V) :
    ergmPMF μ T θ hμ_nn hμ_pos G ≠ 0 ↔ 0 < μ G := by
  rw [ergmPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact mul_pos_iff_of_pos_left (Real.exp_pos _)

/-- Entropic (exponential) tilt factor `exp (∑ i, τ i * T G i)` on simple graphs. -/
noncomputable def entropicTiltWeight {V : Type*} {d : ℕ}
    (T : SimpleGraph V → Fin d → ℝ) (τ : Fin d → ℝ) (G : SimpleGraph V) : ℝ :=
  Real.exp (∑ i : Fin d, τ i * T G i)

/-- Definitional unfolding of `SimpleGraph.entropicTiltWeight`. -/
theorem entropicTiltWeight_def {V : Type*} {d : ℕ}
    (T : SimpleGraph V → Fin d → ℝ) (τ : Fin d → ℝ) (G : SimpleGraph V) :
    entropicTiltWeight T τ G = Real.exp (∑ i : Fin d, τ i * T G i) := by rfl

/-- Every entropic tilt weight is strictly positive. -/
theorem entropicTiltWeight_pos {V : Type*} {d : ℕ}
    (T : SimpleGraph V → Fin d → ℝ) (τ : Fin d → ℝ) (G : SimpleGraph V) :
    0 < entropicTiltWeight T τ G := by
  rw [entropicTiltWeight_def]
  exact Real.exp_pos _

/-- Every entropic tilt weight is nonnegative. -/
theorem entropicTiltWeight_nonneg {V : Type*} {d : ℕ}
    (T : SimpleGraph V → Fin d → ℝ) (τ : Fin d → ℝ) (G : SimpleGraph V) :
    0 ≤ entropicTiltWeight T τ G :=
  (entropicTiltWeight_pos T τ G).le

end ERGM

/-! ### 3. Independent-edge random graphs -/

section IndependentEdge

/-- Product weight of a simple graph `G` under independent edge probabilities given by a
symmetric matrix `P : V → V → ℝ`. -/
noncomputable def indepEdgeWeight {V : Type*} [Fintype V] [DecidableEq V]
    (P : V → V → ℝ) (hsymm : ∀ u v, P u v = P v u)
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  ∏ e ∈ (⊤ : SimpleGraph V).edgeFinset,
    if e ∈ G.edgeFinset then Sym2.lift ⟨P, hsymm⟩ e else 1 - Sym2.lift ⟨P, hsymm⟩ e

/-- Definitional product formula for `SimpleGraph.indepEdgeWeight`. -/
theorem indepEdgeWeight_def {V : Type*} [Fintype V] [DecidableEq V]
    (P : V → V → ℝ) (hsymm : ∀ u v, P u v = P v u)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    indepEdgeWeight P hsymm G =
      ∏ e ∈ (⊤ : SimpleGraph V).edgeFinset,
        if e ∈ G.edgeFinset then Sym2.lift ⟨P, hsymm⟩ e else 1 - Sym2.lift ⟨P, hsymm⟩ e := by rfl

private theorem indepEdgeWeight_congr_decidable {V : Type*} [Fintype V] [DecidableEq V]
    (P : V → V → ℝ) (hsymm : ∀ u v, P u v = P v u) (G : SimpleGraph V)
    (h₁ h₂ : DecidableRel G.Adj) :
    @indepEdgeWeight V _ _ P hsymm G h₁ = @indepEdgeWeight V _ _ P hsymm G h₂ := by
  rw [indepEdgeWeight_def, indepEdgeWeight_def]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  by_cases he : e ∈ G.edgeSet <;> simp [mem_edgeFinset, he]

/-- `SimpleGraph.indepEdgeWeight` is nonnegative when every entry of `P` lies in `[0, 1]`. -/
theorem indepEdgeWeight_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {P : V → V → ℝ} (hsymm : ∀ u v, P u v = P v u)
    (hP : ∀ u v, P u v ∈ Set.Icc (0 : ℝ) 1)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ indepEdgeWeight P hsymm G := by
  rw [indepEdgeWeight_def]
  refine Finset.prod_nonneg fun e _ ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  simp only [Sym2.lift_mk]
  split_ifs
  · exact (hP u v).1
  · exact sub_nonneg.mpr (hP u v).2

/-- `SimpleGraph.indepEdgeWeight` is strictly positive when every entry of `P` lies in `(0, 1)`. -/
theorem indepEdgeWeight_pos_of_mem_Ioo {V : Type*} [Fintype V] [DecidableEq V]
    {P : V → V → ℝ} (hsymm : ∀ u v, P u v = P v u)
    (hP : ∀ u v, P u v ∈ Set.Ioo (0 : ℝ) 1)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 < indepEdgeWeight P hsymm G := by
  rw [indepEdgeWeight_def]
  refine Finset.prod_pos fun e _ ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  simp only [Sym2.lift_mk]
  split_ifs
  · exact (hP u v).1
  · exact sub_pos.mpr (hP u v).2

private noncomputable def simpleGraphEquivTopPowerset (V : Type*) [Fintype V] [DecidableEq V] :
    SimpleGraph V ≃ (⊤ : SimpleGraph V).edgeFinset.powerset where
  toFun G :=
    let _ := Classical.decRel G.Adj
    ⟨G.edgeFinset, Finset.mem_powerset.mpr (edgeFinset_subset_edgeFinset.mpr le_top)⟩
  invFun E := fromEdgeSet (E.val : Set (Sym2 V))
  left_inv G := by
    classical
    simp
  right_inv E := Subtype.ext <| by
    classical
    ext e
    simp only [mem_edgeFinset]
    induction e using Sym2.ind with | _ u v =>
    simp only [mem_edgeSet, fromEdgeSet_adj, Finset.mem_coe]
    refine ⟨fun h ↦ h.1, fun he ↦ ⟨he, ?_⟩⟩
    have htop := Finset.mem_powerset.mp E.property he
    simpa [mem_edgeFinset] using htop

private theorem sum_indepEdgeWeight_eq_one_classical {V : Type*} [Fintype V] [DecidableEq V]
    (P : V → V → ℝ) (hsymm : ∀ u v, P u v = P v u) :
    ∑ G : SimpleGraph V, @indepEdgeWeight V _ _ P hsymm G (Classical.decRel G.Adj) = 1 := by
  let f : Sym2 V → ℝ := Sym2.lift ⟨P, hsymm⟩
  let g : Sym2 V → ℝ := fun e ↦ 1 - f e
  have hprod : ∏ e ∈ (⊤ : SimpleGraph V).edgeFinset, (f e + g e) = 1 := by
    simp [g]
  rw [← hprod, Finset.prod_add]
  refine (Fintype.sum_equiv (simpleGraphEquivTopPowerset V) _
    (fun E : (⊤ : SimpleGraph V).edgeFinset.powerset ↦
      (∏ e ∈ E.val, f e) * ∏ e ∈ (⊤ : SimpleGraph V).edgeFinset \ E.val, g e)
    fun G ↦ ?_).trans ?_
  · rw [indepEdgeWeight_def, Finset.prod_ite]
    have h1 : (⊤ : SimpleGraph V).edgeFinset.filter
        (· ∈ @edgeFinset V G (@fintypeEdgeSet V G _ (Classical.decRel G.Adj))) =
        (simpleGraphEquivTopPowerset V G).val := by
      ext e
      simp only [Finset.mem_filter, mem_edgeFinset, simpleGraphEquivTopPowerset,
        Equiv.coe_fn_mk]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by simpa using G.not_isDiag_of_mem_edgeSet h, h⟩⟩
    have h2 : (⊤ : SimpleGraph V).edgeFinset.filter
        (· ∉ @edgeFinset V G (@fintypeEdgeSet V G _ (Classical.decRel G.Adj))) =
        (⊤ : SimpleGraph V).edgeFinset \ (simpleGraphEquivTopPowerset V G).val := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_sdiff, mem_edgeFinset,
        simpleGraphEquivTopPowerset, Equiv.coe_fn_mk]
    rw [h1, h2]
  · exact Finset.sum_coe_sort (⊤ : SimpleGraph V).edgeFinset.powerset
      (fun t ↦ (∏ e ∈ t, f e) * ∏ e ∈ (⊤ : SimpleGraph V).edgeFinset \ t, g e)

/-- The independent-edge weights sum to `1` over all simple graphs on `V`. -/
theorem sum_indepEdgeWeight_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {hdec : ∀ G : SimpleGraph V, DecidableRel G.Adj}
    (P : V → V → ℝ) (hsymm : ∀ u v, P u v = P v u) :
    ∑ G : SimpleGraph V, @indepEdgeWeight V _ _ P hsymm G (hdec G) = 1 := by
  rw [← sum_indepEdgeWeight_eq_one_classical P hsymm]
  exact Finset.sum_congr rfl fun G _ ↦ indepEdgeWeight_congr_decidable P hsymm G _ _

/-- For a constant edge probability `p`, `SimpleGraph.indepEdgeWeight` reduces to the binomial
Erdős–Rényi weight `p ^ |E(G)| * (1 - p) ^ (C(|V|, 2) - |E(G)|)`. -/
theorem indepEdgeWeight_const {V : Type*} [Fintype V] [DecidableEq V]
    (p : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] :
    indepEdgeWeight (fun _ _ : V ↦ p) (fun _ _ ↦ rfl) G =
      p ^ G.edgeFinset.card * (1 - p) ^ ((Fintype.card V).choose 2 - G.edgeFinset.card) := by
  rw [indepEdgeWeight_def]
  have hlift : ∀ e : Sym2 V, Sym2.lift ⟨fun _ _ : V ↦ p, fun _ _ ↦ rfl⟩ e = p := fun e ↦ by
    induction e using Sym2.ind with | _ u v => rfl
  simp_rw [hlift]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hsub : G.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset :=
    edgeFinset_subset_edgeFinset.mpr le_top
  have h1 : (⊤ : SimpleGraph V).edgeFinset.filter (· ∈ G.edgeFinset) = G.edgeFinset :=
    Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hsub)
  have h2 : (⊤ : SimpleGraph V).edgeFinset.filter (· ∉ G.edgeFinset) =
      (⊤ : SimpleGraph V).edgeFinset \ G.edgeFinset := by
    ext e
    simp
  rw [h1, h2, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
    card_edgeFinset_top_eq_card_choose_two]

/-- The independent-edge random graph probability mass function on `SimpleGraph V`. -/
noncomputable def indepEdgePMF {V : Type*} [Fintype V] [DecidableEq V]
    (P : V → V → ℝ) (hsymm : ∀ u v, P u v = P v u)
    (hP : ∀ u v, P u v ∈ Set.Icc (0 : ℝ) 1) : PMF (SimpleGraph V) := by
  classical
  refine PMF.ofFintype (fun G ↦ ENNReal.ofReal (indepEdgeWeight P hsymm G)) ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun G _ ↦ indepEdgeWeight_nonneg hsymm hP G),
    sum_indepEdgeWeight_eq_one P hsymm, ENNReal.ofReal_one]

/-- Pointwise evaluation of `SimpleGraph.indepEdgePMF` in `ℝ≥0∞`. -/
@[simp]
theorem indepEdgePMF_apply {V : Type*} [Fintype V] [DecidableEq V]
    (P : V → V → ℝ) (hsymm : ∀ u v, P u v = P v u)
    (hP : ∀ u v, P u v ∈ Set.Icc (0 : ℝ) 1)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    indepEdgePMF P hsymm hP G = ENNReal.ofReal (indepEdgeWeight P hsymm G) := by
  simp only [indepEdgePMF, PMF.ofFintype_apply]
  congr 1
  exact indepEdgeWeight_congr_decidable P hsymm G _ _

/-- Pointwise real-valued probability mass of `SimpleGraph.indepEdgePMF`. -/
theorem indepEdgePMF_toReal_apply {V : Type*} [Fintype V] [DecidableEq V]
    (P : V → V → ℝ) (hsymm : ∀ u v, P u v = P v u)
    (hP : ∀ u v, P u v ∈ Set.Icc (0 : ℝ) 1)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (indepEdgePMF P hsymm hP G).toReal = indepEdgeWeight P hsymm G := by
  rw [indepEdgePMF_apply, ENNReal.toReal_ofReal (indepEdgeWeight_nonneg hsymm hP G)]

/-- `SimpleGraph.indepEdgePMF` assigns strictly positive probability to every graph when all edge
probabilities lie in `(0, 1)`. -/
theorem indepEdgePMF_pos_of_mem_Ioo {V : Type*} [Fintype V] [DecidableEq V]
    {P : V → V → ℝ} (hsymm : ∀ u v, P u v = P v u)
    (hP : ∀ u v, P u v ∈ Set.Icc (0 : ℝ) 1)
    (hP_ioo : ∀ u v, P u v ∈ Set.Ioo (0 : ℝ) 1) (G : SimpleGraph V) :
    0 < indepEdgePMF P hsymm hP G := by
  classical
  rw [indepEdgePMF_apply, ENNReal.ofReal_pos]
  exact indepEdgeWeight_pos_of_mem_Ioo hsymm hP_ioo G

end IndependentEdge

/-! ### 4. Erdős–Rényi PMF and equivalence with `SimpleGraph.binomialRandom` -/

section ErdosRenyi

/-- The homogeneous Erdős–Rényi random graph probability mass function on `SimpleGraph V` with
edge probability `p ∈ [0, 1]`. -/
noncomputable def erdosRenyiPMF (V : Type*) [Fintype V] [DecidableEq V]
    (p : unitInterval) : PMF (SimpleGraph V) :=
  indepEdgePMF (fun _ _ : V ↦ (p : ℝ)) (fun _ _ ↦ rfl) (fun _ _ ↦ p.property)

/-- Definitional unfolding of `SimpleGraph.erdosRenyiPMF`. -/
theorem erdosRenyiPMF_def (V : Type*) [Fintype V] [DecidableEq V] (p : unitInterval) :
    erdosRenyiPMF V p =
      indepEdgePMF (fun _ _ : V ↦ (p : ℝ)) (fun _ _ ↦ rfl) (fun _ _ ↦ p.property) := by rfl

/-- Real-valued probability mass of a graph `G` under `SimpleGraph.erdosRenyiPMF`. -/
theorem erdosRenyiPMF_toReal_apply {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) (G : SimpleGraph V) [DecidableRel G.Adj] :
    (erdosRenyiPMF V p G).toReal =
      (p : ℝ) ^ G.edgeFinset.card *
        (1 - (p : ℝ)) ^ ((Fintype.card V).choose 2 - G.edgeFinset.card) := by
  rw [erdosRenyiPMF_def, indepEdgePMF_toReal_apply, indepEdgeWeight_const]

/-- The measure induced by `SimpleGraph.erdosRenyiPMF` coincides with Mathlib's canonical
binomial random graph measure `SimpleGraph.binomialRandom`. -/
theorem erdosRenyiPMF_toMeasure_eq_binomialRandom (V : Type*) [Fintype V] [DecidableEq V]
    (p : unitInterval) :
    (erdosRenyiPMF V p).toMeasure = SimpleGraph.binomialRandom V p := by
  classical
  rw [PMF.toMeasure_eq_iff_eq_toPMF]
  ext G
  rw [Measure.toPMF_apply, SimpleGraph.binomialRandom_singleton, erdosRenyiPMF_def,
    indepEdgePMF_apply, indepEdgeWeight_const]
  have hcard : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
  have hp0 : (0 : ℝ) ≤ p := p.property.1
  have h1p0 : (0 : ℝ) ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.property.2
  rw [ENNReal.ofReal_mul (pow_nonneg hp0 _), ENNReal.ofReal_pow hp0, ENNReal.ofReal_pow h1p0,
    hcard, Nat.card_eq_fintype_card]
  congr 1
  · congr 1
    rw [ENNReal.ofReal_eq_coe_nnreal hp0]
    rfl
  · congr 1
    rw [ENNReal.ofReal_eq_coe_nnreal h1p0]
    rfl

end ErdosRenyi

/-! ### 5. Block edge counts, stochastic block models, and logistic RDPGs -/

section CanonicalModels

/-- Number of edges of `G` whose endpoints lie in communities `a` and `b` (in either order)
under community assignment `c : V → Fin K`. -/
def blockEdgeCount {V : Type*} [Fintype V] {K : ℕ}
    (c : V → Fin K) (a b : Fin K) (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (G.edgeFinset.filter fun e ↦
    e.lift ⟨fun u v ↦ decide ((c u = a ∧ c v = b) ∨ (c u = b ∧ c v = a)),
      fun _ _ ↦ by simp only [decide_eq_decide]; tauto⟩ = true).card

/-- Definitional unfolding of `SimpleGraph.blockEdgeCount`. -/
theorem blockEdgeCount_def {V : Type*} [Fintype V] {K : ℕ}
    (c : V → Fin K) (a b : Fin K) (G : SimpleGraph V) [DecidableRel G.Adj] :
    blockEdgeCount c a b G =
      (G.edgeFinset.filter fun e ↦
        e.lift ⟨fun u v ↦ decide ((c u = a ∧ c v = b) ∨ (c u = b ∧ c v = a)),
          fun _ _ ↦ by simp only [decide_eq_decide]; tauto⟩ = true).card := by rfl

/-- `SimpleGraph.blockEdgeCount` is symmetric in the two community labels `a` and `b`. -/
theorem blockEdgeCount_symm {V : Type*} [Fintype V] {K : ℕ}
    (c : V → Fin K) (a b : Fin K) (G : SimpleGraph V) [DecidableRel G.Adj] :
    blockEdgeCount c a b G = blockEdgeCount c b a G := by
  rw [blockEdgeCount_def, blockEdgeCount_def]
  congr 1
  ext e
  induction e using Sym2.ind with | _ u v =>
  simp [or_comm]

/-- Summing `SimpleGraph.blockEdgeCount` over all unordered community pairs `a ≤ b` recovers the
total edge count `G.edgeFinset.card`. -/
theorem sum_blockEdgeCount_eq_edgeFinset_card {V : Type*} [Fintype V] {K : ℕ}
    (c : V → Fin K) (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ a : Fin K, ∑ b ∈ Finset.Ici a, blockEdgeCount c a b G = G.edgeFinset.card := by
  let f : Sym2 V → Fin K × Fin K :=
    Sym2.lift ⟨fun u v ↦ (min (c u) (c v), max (c u) (c v)),
      fun u v ↦ by simp [min_comm, max_comm]⟩
  let T : Finset (Fin K × Fin K) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  have hmaps : ∀ e ∈ G.edgeFinset, f e ∈ T := fun e _ ↦ by
    induction e using Sym2.ind with | _ u v =>
    simp [T, f]
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  have hcongr : ∑ p ∈ T, (G.edgeFinset.filter (fun e ↦ f e = p)).card =
      ∑ p ∈ T, blockEdgeCount c p.1 p.2 G := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hle : p.1 ≤ p.2 := (Finset.mem_filter.mp hp).2
    rw [blockEdgeCount_def]
    congr 1
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [Finset.mem_filter, Sym2.lift_mk, decide_eq_true_eq, Prod.ext_iff, f]
    refine and_congr_right fun _ ↦ ⟨fun ⟨hmin, hmax⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases le_total (c u) (c v) with hcv | hcv
      · left; exact ⟨by rwa [min_eq_left hcv] at hmin, by rwa [max_eq_right hcv] at hmax⟩
      · right; exact ⟨by rwa [max_eq_left hcv] at hmax, by rwa [min_eq_right hcv] at hmin⟩
    · rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact ⟨by rw [hu, hv, min_eq_left hle], by rw [hu, hv, max_eq_right hle]⟩
      · exact ⟨by rw [hu, hv, min_eq_right hle], by rw [hu, hv, max_eq_left hle]⟩
  have hsum_eq : ∑ p ∈ T, blockEdgeCount c p.1 p.2 G =
      ∑ a : Fin K, ∑ b ∈ Finset.Ici a, blockEdgeCount c a b G := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_filter]
    congr 1
    ext b
    simp [Finset.mem_Ici]
  linarith

/-- The stochastic block model (SBM) probability mass function on `SimpleGraph V` with community
assignment `c : V → Fin K` and symmetric block-probability matrix `B`. -/
noncomputable def sbmPMF {V : Type*} [Fintype V] [DecidableEq V] {K : ℕ}
    (c : V → Fin K) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB_symm : ∀ a b, B a b = B b a)
    (hB : ∀ a b, B a b ∈ Set.Icc (0 : ℝ) 1) : PMF (SimpleGraph V) :=
  indepEdgePMF (fun u v ↦ B (c u) (c v))
    (fun u v ↦ hB_symm (c u) (c v))
    (fun u v ↦ hB (c u) (c v))

/-- Definitional unfolding of `SimpleGraph.sbmPMF`. -/
theorem sbmPMF_def {V : Type*} [Fintype V] [DecidableEq V] {K : ℕ}
    (c : V → Fin K) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB_symm : ∀ a b, B a b = B b a)
    (hB : ∀ a b, B a b ∈ Set.Icc (0 : ℝ) 1) :
    sbmPMF c B hB_symm hB =
      indepEdgePMF (fun u v ↦ B (c u) (c v))
        (fun u v ↦ hB_symm (c u) (c v))
        (fun u v ↦ hB (c u) (c v)) := by rfl

/-- Real-valued probability mass of a graph `G` under `SimpleGraph.sbmPMF`. -/
theorem sbmPMF_toReal_apply {V : Type*} [Fintype V] [DecidableEq V] {K : ℕ}
    (c : V → Fin K) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB_symm : ∀ a b, B a b = B b a)
    (hB : ∀ a b, B a b ∈ Set.Icc (0 : ℝ) 1)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (sbmPMF c B hB_symm hB G).toReal =
      indepEdgeWeight (fun u v ↦ B (c u) (c v)) (fun u v ↦ hB_symm (c u) (c v)) G := by
  rw [sbmPMF_def, indepEdgePMF_toReal_apply]

/-- The logistic random dot product graph (RDPG) probability mass function on `SimpleGraph V`
induced by latent positions `z : V → Fin d → ℝ`. -/
noncomputable def logisticRdpgPMF {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (z : V → Fin d → ℝ) : PMF (SimpleGraph V) :=
  indepEdgePMF (fun u v ↦ Real.sigmoid (∑ r : Fin d, z u r * z v r))
    (fun u v ↦ by congr 1; exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _)
    (fun u v ↦ Set.mem_Icc.mpr ⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩)

/-- Definitional unfolding of `SimpleGraph.logisticRdpgPMF`. -/
theorem logisticRdpgPMF_def {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (z : V → Fin d → ℝ) :
    logisticRdpgPMF z =
      indepEdgePMF (fun u v ↦ Real.sigmoid (∑ r : Fin d, z u r * z v r))
        (fun u v ↦ by congr 1; exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _)
        (fun u v ↦ Set.mem_Icc.mpr ⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩) := by rfl

/-- Real-valued probability mass of a graph `G` under `SimpleGraph.logisticRdpgPMF`. -/
theorem logisticRdpgPMF_toReal_apply {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (z : V → Fin d → ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] :
    (logisticRdpgPMF z G).toReal =
      indepEdgeWeight (fun u v ↦ Real.sigmoid (∑ r : Fin d, z u r * z v r))
        (fun u v ↦ by congr 1; exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _) G := by
  rw [logisticRdpgPMF_def]
  exact indepEdgePMF_toReal_apply _ _ _ G

/-- `SimpleGraph.logisticRdpgPMF` assigns strictly positive probability to every simple graph. -/
theorem logisticRdpgPMF_pos {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (z : V → Fin d → ℝ) (G : SimpleGraph V) :
    0 < logisticRdpgPMF z G := by
  rw [logisticRdpgPMF_def]
  exact indepEdgePMF_pos_of_mem_Ioo _ _ (fun _ _ ↦ ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩) G

end CanonicalModels

/-! ### 6. Non-degenerate concrete witnesses on `Fin 3` -/

section ConcreteWitnesses

private theorem edgeFinset_top_fin3 :
    (⊤ : SimpleGraph (Fin 3)).edgeFinset = {s(0, 1), s(0, 2), s(1, 2)} := by
  decide

/-- Concrete Erdős–Rényi witness on `Fin 3` at `p = 1/2`: the empty graph has mass `1 / 8`. -/
theorem erdosRenyiPMF_fin3_bot_toReal :
    (erdosRenyiPMF (Fin 3) ⟨1 / 2, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩ ⊥).toReal =
      1 / 8 := by
  rw [erdosRenyiPMF_toReal_apply, ← Set.ncard_coe_finset, coe_edgeFinset]
  simp only [edgeSet_bot, Set.ncard_empty, Fintype.card_fin]
  norm_num

/-- Concrete non-uniform two-community stochastic block model witness on `Fin 3`: the empty and
complete graphs both have strictly positive, distinct probabilities. -/
theorem sbmPMF_fin3_nonuniform :
    ∃ (c : Fin 3 → Fin 2) (B : Matrix (Fin 2) (Fin 2) ℝ)
      (hB_symm : ∀ a b, B a b = B b a) (hB : ∀ a b, B a b ∈ Set.Icc (0 : ℝ) 1),
      0 < sbmPMF c B hB_symm hB ⊥ ∧
      sbmPMF c B hB_symm hB ⊥ ≠ sbmPMF c B hB_symm hB ⊤ := by
  let c : Fin 3 → Fin 2 := fun i ↦ if i.val < 2 then 0 else 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b ↦
    if a = 0 ∧ b = 0 then 3 / 4 else if a = 1 ∧ b = 1 then 1 / 2 else 1 / 4
  have hB_symm : ∀ a b, B a b = B b a := by
    intro a b; fin_cases a <;> fin_cases b <;> norm_num [B]
  have hB : ∀ a b, B a b ∈ Set.Icc (0 : ℝ) 1 := by
    intro a b; fin_cases a <;> fin_cases b <;> norm_num [B]
  have hB_ioo : ∀ a b, B a b ∈ Set.Ioo (0 : ℝ) 1 := by
    intro a b; fin_cases a <;> fin_cases b <;> norm_num [B]
  refine ⟨c, B, hB_symm, hB, ?_, ?_⟩
  · rw [sbmPMF_def]
    exact indepEdgePMF_pos_of_mem_Ioo _ _ (fun u v ↦ hB_ioo (c u) (c v)) ⊥
  · intro heq
    have hreal : (sbmPMF c B hB_symm hB ⊥).toReal = (sbmPMF c B hB_symm hB ⊤).toReal :=
      congrArg ENNReal.toReal heq
    rw [sbmPMF_toReal_apply, sbmPMF_toReal_apply, indepEdgeWeight_def, indepEdgeWeight_def,
      edgeFinset_top_fin3] at hreal
    have h01 : s((0 : Fin 3), 1) ≠ s(0, 2) := by decide
    have h02 : s((0 : Fin 3), 1) ≠ s(1, 2) := by decide
    have h12 : s((0 : Fin 3), 2) ≠ s(1, 2) := by decide
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, h01, h02, h12,
      or_self, not_false_eq_true, Finset.prod_singleton, Sym2.lift_mk, c, B] at hreal
    norm_num at hreal

/-- Concrete non-uniform logistic RDPG witness on `Fin 3`: every graph has strictly positive
probability and the empty and complete graphs carry distinct masses. -/
theorem logisticRdpgPMF_fin3_nonuniform :
    ∃ z : Fin 3 → Fin 1 → ℝ,
      0 < logisticRdpgPMF z ⊥ ∧
      logisticRdpgPMF z ⊥ ≠ logisticRdpgPMF z ⊤ := by
  let z : Fin 3 → Fin 1 → ℝ := fun i _ ↦ if i = 0 then 1 else -1
  refine ⟨z, logisticRdpgPMF_pos z ⊥, ?_⟩
  intro heq
  have hreal : (logisticRdpgPMF z ⊥).toReal = (logisticRdpgPMF z ⊤).toReal :=
    congrArg ENNReal.toReal heq
  rw [logisticRdpgPMF_toReal_apply, logisticRdpgPMF_toReal_apply, indepEdgeWeight_def,
    indepEdgeWeight_def, edgeFinset_top_fin3] at hreal
  have h01 : s((0 : Fin 3), 1) ≠ s(0, 2) := by decide
  have h02 : s((0 : Fin 3), 1) ≠ s(1, 2) := by decide
  have h12 : s((0 : Fin 3), 2) ≠ s(1, 2) := by decide
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, h01, h02, h12,
    or_self, not_false_eq_true, Finset.prod_singleton, ↓reduceIte, Sym2.lift_mk,
    Fin.sum_univ_one, z] at hreal
  norm_num [← Real.sigmoid_neg] at hreal
  have hpos : 0 < Real.sigmoid 1 * Real.sigmoid (-1) :=
    mul_pos (Real.sigmoid_pos 1) (Real.sigmoid_pos (-1))
  have hlt : Real.sigmoid (-1) < Real.sigmoid 1 := Real.sigmoid_lt (by norm_num)
  nlinarith

/-- Concrete non-uniform edge-count ERGM witness on `Fin 3` with nonzero natural parameter:
all graphs lie in the support and the empty and complete graphs have distinct probabilities. -/
theorem ergmPMF_fin3_nonuniform :
    ∃ (μ : SimpleGraph (Fin 3) → ℝ) (T : SimpleGraph (Fin 3) → Fin 1 → ℝ) (θ : Fin 1 → ℝ)
      (hμ_nn : ∀ G, 0 ≤ μ G) (hμ_pos : ∃ G, 0 < μ G),
      0 < ergmPMF μ T θ hμ_nn hμ_pos ⊤ ∧
      ergmPMF μ T θ hμ_nn hμ_pos ⊥ ≠ ergmPMF μ T θ hμ_nn hμ_pos ⊤ := by
  let μ : SimpleGraph (Fin 3) → ℝ := fun _ ↦ 1
  let T : SimpleGraph (Fin 3) → Fin 1 → ℝ := fun G _ ↦ (G.edgeSet.ncard : ℝ)
  let θ : Fin 1 → ℝ := fun _ ↦ 1
  have hμ_nn : ∀ G, 0 ≤ μ G := fun _ ↦ zero_le_one
  have hμ_pos : ∃ G, 0 < μ G := ⟨⊥, zero_lt_one⟩
  refine ⟨μ, T, θ, hμ_nn, hμ_pos, ?_, ?_⟩
  · exact pos_iff_ne_zero.mpr ((ergmPMF_ne_zero_iff μ T θ hμ_nn hμ_pos ⊤).mpr zero_lt_one)
  · intro heq
    have hreal : (ergmPMF μ T θ hμ_nn hμ_pos ⊥).toReal =
        (ergmPMF μ T θ hμ_nn hμ_pos ⊤).toReal := congrArg ENNReal.toReal heq
    rw [ergmPMF_toReal_eq_div, ergmPMF_toReal_eq_div] at hreal
    have hZ : 0 < ergmPartition μ T θ := ergmPartition_pos hμ_nn hμ_pos
    have hw : ergmWeight μ T θ ⊥ = ergmWeight μ T θ ⊤ :=
      (div_left_inj₀ hZ.ne').mp hreal
    rw [ergmWeight_def, ergmWeight_def] at hw
    simp only [Fin.sum_univ_one, μ, T, θ, one_mul, mul_one, Real.exp_eq_exp,
      Nat.cast_inj] at hw
    have hbot : (⊥ : SimpleGraph (Fin 3)).edgeSet.ncard = 0 := by simp
    have htop : (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard = 3 := by
      rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two,
        Fintype.card_fin]
      norm_num
    omega

end ConcreteWitnesses

end SimpleGraph
