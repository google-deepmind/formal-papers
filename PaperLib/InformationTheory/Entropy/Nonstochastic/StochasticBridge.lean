module

public import PaperLib.InformationTheory.Entropy.Nonstochastic.MaximalLeakage
public import PaperLib.InformationTheory.Renyi.MutualInformation
public import Mathlib.Algebra.Order.Floor.Ring
public import TauCeti.Probability.Kernel.PMF

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Stochastic Maximal Leakage, Sibson Order-Infinity Bridge, and Uniform Quantization

Stochastic maximal leakage $\widetilde{\mathcal{L}}_\star(X \to Y)$ of Issa, Wagner, and Kamath,
its closed-form variational evaluation, its bridge to Sibson $\alpha$-mutual information
$I_\infty(\mu_X, \kappa)$ at order $\alpha = \infty$, the stochastic channel supremum over finite
alphabets, and the distortion and maximal-leakage monotonicity properties of the uniform scalar
quantizer:

- Discrete stochastic Markov chains $U - X - Y$ (`PaperLib.InformationTheory.IsStochasticMarkov`),
  guessing ratio (`PaperLib.InformationTheory.stochasticGuessingRatio`), and base-$b$ and
  natural-logarithm stochastic maximal leakage
  (`PaperLib.InformationTheory.stochasticMaximalLeakageBase`,
  `PaperLib.InformationTheory.stochasticMaximalLeakage`).
- Closed-form Issa–Wagner–Kamath evaluation
  $\widetilde{\mathcal{L}}_{\star, b}(P_{XY}) =
  \log_b\bigl(\sum_{y} \max_{x \in \mathrm{supp}(P_X)} P_{Y \mid X}(y \mid x)\bigr)$ and
  nonnegativity (`PaperLib.InformationTheory.stochasticMaximalLeakageBase_eq`,
  `PaperLib.InformationTheory.stochasticMaximalLeakage_eq`,
  `PaperLib.InformationTheory.stochasticMaximalLeakageBase_nonneg`,
  `PaperLib.InformationTheory.stochasticMaximalLeakage_nonneg`).
- Canonical conditional Markov kernel `PaperLib.InformationTheory.condKernel` and exact bridge
  $I_\infty(\mu_X, \kappa) = \widetilde{\mathcal{L}}_\star(P_{XY})$ to Sibson mutual information
  at order $\alpha = \infty$
  (`PaperLib.InformationTheory.sibsonMutualInfo_top_eq_stochasticMaximalLeakage`,
  `PaperLib.InformationTheory.sibsonMutualInfo_top_eq_stochasticMaximalLeakage_of_agree`).
- Stochastic channel supremum
  $\sup_{P_{XY}} \widetilde{\mathcal{L}}_{\star, b}(P_{XY}) =
  \min\{\log_b |\mathcal{X}|, \log_b |\mathcal{Y}|\}$ over all joint distributions and over
  full-input-support distributions
  (`PaperLib.InformationTheory.sup_stochasticMaximalLeakageBase_eq`,
  `PaperLib.InformationTheory.sup_stochasticMaximalLeakage_eq`,
  `PaperLib.InformationTheory.sup_stochasticMaximalLeakageBase_fullSupport_eq`,
  `PaperLib.InformationTheory.sup_stochasticMaximalLeakage_fullSupport_eq`).
- Uniform scalar quantizer $\hat{c}_\delta(y) = \delta(\lfloor y / \delta \rfloor + 1/2)$:
  $\delta/2$ worst-case distortion bound, uncertain Markov chain
  $X - Y - (\hat{c}_\delta \circ Y)$, monotonicity
  $\mathcal{L}_{\star, b}(X \to \hat{c}_\delta \circ Y) \le \mathcal{L}_{\star, b}(X \to Y)$,
  and nested step-size monotonicity for $\delta' = m \delta$
  (`PaperLib.InformationTheory.uniformQuantizer`,
  `PaperLib.InformationTheory.abs_sub_uniformQuantizer_le`,
  `PaperLib.InformationTheory.sup_abs_sub_uniformQuantizer_le`,
  `PaperLib.InformationTheory.uncertainMarkov_uniformQuantizer`,
  `PaperLib.InformationTheory.maximalGuessingLeakageBase_uniformQuantizer_le`,
  `PaperLib.InformationTheory.maximalGuessingLeakage_uniformQuantizer_le`,
  `PaperLib.InformationTheory.uniformQuantizer_mul_nat_eq_comp`,
  `PaperLib.InformationTheory.maximalGuessingLeakageBase_uniformQuantizer_mul_le`,
  `PaperLib.InformationTheory.maximalGuessingLeakage_uniformQuantizer_mul_le`).

## Main declarations

- `PaperLib.InformationTheory.IsStochasticMarkov`,
  `PaperLib.InformationTheory.isStochasticMarkov_def`,
  `PaperLib.InformationTheory.isStochasticMarkov_symm`.
- `PaperLib.InformationTheory.stochasticGuessingRatio`,
  `PaperLib.InformationTheory.stochasticGuessingRatio_def`,
  `PaperLib.InformationTheory.one_le_stochasticGuessingRatio`,
  `PaperLib.InformationTheory.stochasticGuessingRatio_pos`,
  `PaperLib.InformationTheory.stochasticGuessingRatio_prod`.
- `PaperLib.InformationTheory.stochasticMaximalLeakageBase`,
  `PaperLib.InformationTheory.stochasticMaximalLeakageBase_def`,
  `PaperLib.InformationTheory.stochasticMaximalLeakage`,
  `PaperLib.InformationTheory.stochasticMaximalLeakage_def`,
  `PaperLib.InformationTheory.stochasticMaximalLeakageBase_exp_one`.
- `PaperLib.InformationTheory.stochasticMaximalLeakageBase_eq`,
  `PaperLib.InformationTheory.stochasticMaximalLeakage_eq`,
  `PaperLib.InformationTheory.stochasticMaximalLeakageBase_nonneg`,
  `PaperLib.InformationTheory.stochasticMaximalLeakage_nonneg`.
- `PaperLib.InformationTheory.condKernel`,
  `PaperLib.InformationTheory.condKernel_def`,
  `PaperLib.InformationTheory.isMarkovKernel_condKernel`,
  `PaperLib.InformationTheory.condKernel_apply_singleton`,
  `PaperLib.InformationTheory.sibsonMutualInfo_top_eq_stochasticMaximalLeakage`,
  `PaperLib.InformationTheory.sibsonMutualInfo_top_eq_stochasticMaximalLeakage_of_agree`.
- `PaperLib.InformationTheory.sup_stochasticMaximalLeakageBase_eq`,
  `PaperLib.InformationTheory.sup_stochasticMaximalLeakage_eq`,
  `PaperLib.InformationTheory.sup_stochasticMaximalLeakageBase_fullSupport_eq`,
  `PaperLib.InformationTheory.sup_stochasticMaximalLeakage_fullSupport_eq`.
- `PaperLib.InformationTheory.uniformQuantizer`,
  `PaperLib.InformationTheory.uniformQuantizer_def`,
  `PaperLib.InformationTheory.abs_sub_uniformQuantizer_le`,
  `PaperLib.InformationTheory.sup_abs_sub_uniformQuantizer_le`,
  `PaperLib.InformationTheory.uncertainMarkov_uniformQuantizer`,
  `PaperLib.InformationTheory.maximalGuessingLeakageBase_uniformQuantizer_le`,
  `PaperLib.InformationTheory.maximalGuessingLeakage_uniformQuantizer_le`,
  `PaperLib.InformationTheory.uniformQuantizer_mul_nat_eq_comp`,
  `PaperLib.InformationTheory.maximalGuessingLeakageBase_uniformQuantizer_mul_le`,
  `PaperLib.InformationTheory.maximalGuessingLeakage_uniformQuantizer_mul_le`.
- `PaperLib.InformationTheory.exists_zChannel_stochasticMaximalLeakage_and_sibson`.

## References

* Ni Ding, Farhad Farokhi, *Measuring Information Leakage in Non-stochastic Brute-Force
  Guessing*, arXiv:2107.01113 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory
open InformationTheory

namespace PaperLib.InformationTheory

section StochasticMaximalLeakageDefs

/-- Discrete stochastic Markov chain condition $U - X - Y$ for a joint probability mass function
$P_{UXY}$ on $\gamma \times \alpha \times \beta$: for all $(u, x, y)$,
$P_{UXY}(u, x, y) P_X(x) = P_{UX}(u, x) P_{XY}(x, y)$. -/
def IsStochasticMarkov {γ α β : Type*} [Fintype γ] [Fintype α] [Fintype β]
    (PUXY : PMF (γ × α × β)) : Prop :=
  let _ := ‹Fintype α›
  ∀ (u : γ) (x : α) (y : β),
    PUXY (u, x, y) * (∑ u' : γ, ∑ y' : β, PUXY (u', x, y')) =
      (∑ y' : β, PUXY (u, x, y')) * (∑ u' : γ, PUXY (u', x, y))

/-- Definitional unfolding of `IsStochasticMarkov`. -/
lemma isStochasticMarkov_def {γ α β : Type*} [Fintype γ] [Fintype α] [Fintype β]
    (PUXY : PMF (γ × α × β)) :
    IsStochasticMarkov PUXY ↔
      ∀ (u : γ) (x : α) (y : β),
        PUXY (u, x, y) * (∑ u' : γ, ∑ y' : β, PUXY (u', x, y')) =
          (∑ y' : β, PUXY (u, x, y')) * (∑ u' : γ, PUXY (u', x, y)) :=
  Iff.rfl

/-- Symmetry of the discrete stochastic Markov chain property: $U - X - Y \iff Y - X - U$. -/
theorem isStochasticMarkov_symm {γ α β : Type*} [Fintype γ] [Fintype α] [Fintype β]
    (PUXY : PMF (γ × α × β)) :
    IsStochasticMarkov PUXY ↔ IsStochasticMarkov (PUXY.map fun t ↦ (t.2.2, t.2.1, t.1)) := by
  classical
  let e : γ × α × β ≃ β × α × γ :=
    { toFun := fun t ↦ (t.2.2, t.2.1, t.1)
      invFun := fun s ↦ (s.2.2, s.2.1, s.1)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have happ : ∀ (y : β) (x : α) (u : γ),
      (PUXY.map fun t ↦ (t.2.2, t.2.1, t.1)) (y, x, u) = PUXY (u, x, y) := by
    intro y x u
    rw [PMF.map_apply, tsum_fintype]
    have hiff : ∀ t : γ × α × β,
        ((y, x, u) = (t.2.2, t.2.1, t.1) ↔ t = (u, x, y)) := fun t ↦ by
      change (y, x, u) = e t ↔ t = (u, x, y)
      rw [eq_comm, ← e.eq_symm_apply]
      rfl
    simp_rw [hiff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [isStochasticMarkov_def, isStochasticMarkov_def]
  simp_rw [happ]
  constructor
  · intro h y x u
    rw [Finset.sum_comm]
    simpa [mul_comm] using h u x y
  · intro h u x y
    rw [Finset.sum_comm]
    simpa [mul_comm] using h y x u

private lemma nonempty_fst_of_pmf {γ α β : Type*} (PUXY : PMF (γ × α × β)) : Nonempty γ :=
  ⟨PUXY.support_nonempty.choose.1⟩

private lemma nonempty_snd_fst_of_pmf {α β : Type*} (P : PMF (α × β)) : Nonempty α :=
  ⟨P.support_nonempty.choose.1⟩

private lemma sum_toReal_eq_one_prod3 {γ α β : Type*} [Fintype γ] [Fintype α] [Fintype β]
    (PUXY : PMF (γ × α × β)) :
    ∑ u : γ, ∑ x : α, ∑ y : β, (PUXY (u, x, y)).toReal = 1 := by
  have h1 : ∑ t : γ × α × β, (PUXY t).toReal = 1 := PMF.sum_toReal_eq_one PUXY
  simpa only [Fintype.sum_prod_type] using h1

private lemma sum_toReal_eq_one_prod2 {α β : Type*} [Fintype α] [Fintype β] (P : PMF (α × β)) :
    ∑ x : α, ∑ y : β, (P (x, y)).toReal = 1 := by
  have h1 : ∑ t : α × β, (P t).toReal = 1 := PMF.sum_toReal_eq_one P
  rw [Fintype.sum_prod_type] at h1
  exact h1

/-- Expected brute-force guessing gain ratio
$\bigl(\sum_{y} \max_{u} \mathbb{P}(U = u, Y = y)\bigr) / \max_{u} \mathbb{P}(U = u)$
for a joint probability mass function $P_{UXY}$ on $\gamma \times \alpha \times \beta$. -/
def stochasticGuessingRatio {γ α β : Type*} [Fintype γ] [Fintype α] [Fintype β]
    (PUXY : PMF (γ × α × β)) : ℝ :=
  let _ := ‹Fintype γ›
  (∑ y : β, ⨆ u : γ, ∑ x : α, (PUXY (u, x, y)).toReal) /
    (⨆ u : γ, ∑ x : α, ∑ y : β, (PUXY (u, x, y)).toReal)

/-- Definitional unfolding of `stochasticGuessingRatio`. -/
lemma stochasticGuessingRatio_def {γ α β : Type*} [Fintype γ] [Fintype α] [Fintype β]
    (PUXY : PMF (γ × α × β)) :
    stochasticGuessingRatio PUXY =
      (∑ y : β, ⨆ u : γ, ∑ x : α, (PUXY (u, x, y)).toReal) /
        (⨆ u : γ, ∑ x : α, ∑ y : β, (PUXY (u, x, y)).toReal) :=
  (rfl)

private lemma max_marginal_fst_pos {γ α β : Type*} [Finite γ] [Fintype α] [Fintype β]
    (PUXY : PMF (γ × α × β)) :
    0 < ⨆ u : γ, ∑ x : α, ∑ y : β, (PUXY (u, x, y)).toReal := by
  let _ := Fintype.ofFinite γ
  have : Nonempty γ := nonempty_fst_of_pmf PUXY
  let f : γ → ℝ := fun u ↦ ∑ x : α, ∑ y : β, (PUXY (u, x, y)).toReal
  change 0 < ⨆ u : γ, f u
  by_contra! hle
  have h0 : ∑ u : γ, f u = 0 := Finset.sum_eq_zero fun u _ ↦
    le_antisymm ((le_ciSup (Set.Finite.bddAbove (Set.finite_range f)) u).trans hle)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
  linarith [sum_toReal_eq_one_prod3 PUXY]

/-- The stochastic guessing ratio is at least $1$. -/
theorem one_le_stochasticGuessingRatio {γ α β : Type*} [Fintype γ] [Fintype α] [Fintype β]
    (PUXY : PMF (γ × α × β)) :
    1 ≤ stochasticGuessingRatio PUXY := by
  have : Nonempty γ := nonempty_fst_of_pmf PUXY
  rw [stochasticGuessingRatio_def]
  have hden_pos : 0 < ⨆ u : γ, ∑ x : α, ∑ y : β, (PUXY (u, x, y)).toReal :=
    max_marginal_fst_pos PUXY
  rw [one_le_div hden_pos]
  refine ciSup_le fun u ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  exact le_ciSup (Set.Finite.bddAbove (Set.finite_range
    fun u' : γ ↦ ∑ x : α, (PUXY (u', x, y)).toReal)) u

/-- Strict positivity of the stochastic guessing ratio. -/
theorem stochasticGuessingRatio_pos {γ α β : Type*} [Fintype γ] [Fintype α] [Fintype β]
    (PUXY : PMF (γ × α × β)) :
    0 < stochasticGuessingRatio PUXY :=
  zero_lt_one.trans_le (one_le_stochasticGuessingRatio PUXY)

/-- When $U$ is independent of $(X, Y)$, the stochastic guessing ratio equals $1$. -/
@[simp]
theorem stochasticGuessingRatio_prod {γ α β : Type*} [Fintype γ] [Fintype α] [Fintype β]
    (PU : PMF γ) (P : PMF (α × β)) :
    stochasticGuessingRatio (PMF.ofFintype (fun t : γ × α × β ↦ PU t.1 * P t.2) (by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, (tsum_fintype P).symm.trans P.tsum_coe, mul_one]
      exact (tsum_fintype PU).symm.trans PU.tsum_coe)) = 1 := by
  have : Nonempty γ := ⟨PU.support_nonempty.choose⟩
  rw [stochasticGuessingRatio_def]
  simp only [PMF.ofFintype_apply]
  have hnum : (∑ y : β, ⨆ u : γ, ∑ x : α, (PU u * P (x, y)).toReal) =
      ⨆ u : γ, (PU u).toReal := by
    have hterm : ∀ y : β, (⨆ u : γ, ∑ x : α, (PU u * P (x, y)).toReal) =
        (⨆ u : γ, (PU u).toReal) * ∑ x : α, (P (x, y)).toReal := by
      intro y
      have h1 : ∀ u : γ, (∑ x : α, (PU u * P (x, y)).toReal) =
          (PU u).toReal * ∑ x : α, (P (x, y)).toReal := fun u ↦ by
        simp_rw [ENNReal.toReal_mul, ← Finset.mul_sum]
      simp_rw [h1]
      exact (Real.iSup_mul_of_nonneg
        (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) _).symm
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Finset.sum_comm, sum_toReal_eq_one_prod2 P, mul_one]
  have hden : (⨆ u : γ, ∑ x : α, ∑ y : β, (PU u * P (x, y)).toReal) =
      ⨆ u : γ, (PU u).toReal := by
    refine iSup_congr fun u ↦ ?_
    simp_rw [ENNReal.toReal_mul, ← Finset.mul_sum]
    rw [sum_toReal_eq_one_prod2 P, mul_one]
  rw [hnum, hden]
  have hpos : 0 < ⨆ u : γ, (PU u).toReal := by
    obtain ⟨u₀, hu₀⟩ := PU.support_nonempty
    exact (ENNReal.toReal_pos ((PU.mem_support_iff u₀).mp hu₀) (PU.apply_ne_top u₀)).trans_le
      (le_ciSup (Set.Finite.bddAbove (Set.finite_range fun u : γ ↦ (PU u).toReal)) u₀)
  exact div_self hpos.ne'

/-- Base-$b$ **stochastic maximal leakage** $\widetilde{\mathcal{L}}_{\star, b}(P_{XY})$ of a
joint probability mass function $P_{XY}$ on $\alpha \times \beta$, defined as the supremum of
$\log_b$ of the stochastic guessing ratio over all finite-alphabet random variables $U$ forming a
stochastic Markov chain $U - X - Y$ with $(X, Y)$-marginal $P_{XY}$. -/
def stochasticMaximalLeakageBase {α β : Type*} [Fintype α] [Fintype β]
    (b : ℝ) (P : PMF (α × β)) : ℝ :=
  sSup { r : ℝ | ∃ (n : ℕ) (PUXY : PMF (Fin n × α × β)),
    PUXY.map Prod.snd = P ∧ IsStochasticMarkov PUXY ∧
      r = Real.logb b (stochasticGuessingRatio PUXY) }

/-- Definitional unfolding of `stochasticMaximalLeakageBase`. -/
lemma stochasticMaximalLeakageBase_def {α β : Type*} [Fintype α] [Fintype β]
    (b : ℝ) (P : PMF (α × β)) :
    stochasticMaximalLeakageBase b P =
      sSup { r : ℝ | ∃ (n : ℕ) (PUXY : PMF (Fin n × α × β)),
        PUXY.map Prod.snd = P ∧ IsStochasticMarkov PUXY ∧
          r = Real.logb b (stochasticGuessingRatio PUXY) } :=
  (rfl)

/-- Natural-logarithm **stochastic maximal leakage** $\widetilde{\mathcal{L}}_\star(P_{XY})$
of a joint probability mass function $P_{XY}$ on $\alpha \times \beta$. -/
def stochasticMaximalLeakage {α β : Type*} [Fintype α] [Fintype β]
    (P : PMF (α × β)) : ℝ :=
  stochasticMaximalLeakageBase (Real.exp 1) P

/-- Definitional unfolding of `stochasticMaximalLeakage`. -/
lemma stochasticMaximalLeakage_def {α β : Type*} [Fintype α] [Fintype β]
    (P : PMF (α × β)) :
    stochasticMaximalLeakage P = stochasticMaximalLeakageBase (Real.exp 1) P :=
  (rfl)

/-- Base-$e$ stochastic maximal leakage coincides with natural-logarithm stochastic maximal
leakage. -/
@[simp]
lemma stochasticMaximalLeakageBase_exp_one {α β : Type*} [Fintype α] [Fintype β]
    (P : PMF (α × β)) :
    stochasticMaximalLeakageBase (Real.exp 1) P = stochasticMaximalLeakage P :=
  (rfl)

end StochasticMaximalLeakageDefs

section VariationalEvaluation

private def condProbReal {α β : Type*} (P : PMF (α × β)) (x : α) (y : β) : ℝ :=
  if P.map Prod.fst x = 0 then 0 else (P (x, y)).toReal / (P.map Prod.fst x).toReal

private lemma condProbReal_nonneg {α β : Type*} (P : PMF (α × β)) (x : α) (y : β) :
    0 ≤ condProbReal P x y := by
  dsimp [condProbReal]
  split_ifs
  · exact le_rfl
  · exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private lemma apply_le_map_fst {α β : Type*} [Finite β] (P : PMF (α × β)) (x : α) (y : β) :
    P (x, y) ≤ P.map Prod.fst x := by
  let _ := Fintype.ofFinite β
  rw [PMF.map_fst_apply_fintype]
  exact Finset.single_le_sum (f := fun y' ↦ P (x, y')) (fun _ _ ↦ by positivity)
    (Finset.mem_univ y)

private lemma apply_eq_zero_of_map_fst_eq_zero {α β : Type*} [Finite β]
    (P : PMF (α × β)) {x : α} (hx : P.map Prod.fst x = 0) (y : β) :
    P (x, y) = 0 :=
  le_antisymm ((apply_le_map_fst P x y).trans_eq hx) (by positivity)

private lemma condProbReal_le_one {α β : Type*} [Finite β] (P : PMF (α × β)) (x : α) (y : β) :
    condProbReal P x y ≤ 1 := by
  dsimp [condProbReal]
  split_ifs with hx
  · exact zero_le_one
  · have hpos : 0 < (P.map Prod.fst x).toReal :=
      ENNReal.toReal_pos hx (PMF.apply_ne_top _ _)
    rw [div_le_one hpos]
    exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (apply_le_map_fst P x y)

private lemma sum_condProbReal_eq_of_ne_zero {α β : Type*} [Fintype β] (P : PMF (α × β)) {x : α}
    (hx : P.map Prod.fst x ≠ 0) :
    ∑ y : β, condProbReal P x y = 1 := by
  have hpos : 0 < (P.map Prod.fst x).toReal := ENNReal.toReal_pos hx (PMF.apply_ne_top _ _)
  have hsum : ∑ y : β, (P (x, y)).toReal = (P.map Prod.fst x).toReal := by
    rw [PMF.map_fst_apply_fintype, ENNReal.toReal_sum fun y _ ↦ P.apply_ne_top (x, y)]
  simp only [condProbReal, hx, ↓reduceIte, ← Finset.sum_div, hsum, div_self hpos.ne']

private lemma one_le_sum_iSup_condProbReal {α β : Type*} [Finite α] [Fintype β]
    (P : PMF (α × β)) :
    1 ≤ ∑ y : β, ⨆ x : α, condProbReal P x y := by
  let _ := Fintype.ofFinite α
  obtain ⟨x₀, hx₀⟩ := (P.map Prod.fst).support_nonempty
  have hx₀' : P.map Prod.fst x₀ ≠ 0 := (PMF.mem_support_iff _ x₀).mp hx₀
  calc
    (1 : ℝ) = ∑ y : β, condProbReal P x₀ y := (sum_condProbReal_eq_of_ne_zero P hx₀').symm
    _ ≤ ∑ y : β, ⨆ x : α, condProbReal P x y :=
      Finset.sum_le_sum fun y _ ↦
        le_ciSup (Set.Finite.bddAbove (Set.finite_range fun x : α ↦ condProbReal P x y)) x₀

private lemma sum_fst_eq_of_map_snd {γ α β : Type*} [Fintype γ]
    {P : PMF (α × β)} (PUXY : PMF (γ × α × β)) (hmarg : PUXY.map Prod.snd = P)
    (x : α) (y : β) :
    ∑ u : γ, PUXY (u, x, y) = P (x, y) := by
  rw [← PMF.map_snd_apply_fintype PUXY (x, y), hmarg]

private lemma sum_fst_snd_eq_map_fst {γ α β : Type*} [Fintype γ] [Fintype β]
    {P : PMF (α × β)} (PUXY : PMF (γ × α × β)) (hmarg : PUXY.map Prod.snd = P) (x : α) :
    ∑ u : γ, ∑ y : β, PUXY (u, x, y) = P.map Prod.fst x := by
  rw [Finset.sum_comm]
  simp_rw [sum_fst_eq_of_map_snd PUXY hmarg x]
  rw [PMF.map_fst_apply_fintype]

private lemma entry_toReal_le_of_isStochasticMarkov {γ α β : Type*} [Fintype γ] [Fintype α]
    [Fintype β] {P : PMF (α × β)} (PUXY : PMF (γ × α × β)) (hmarg : PUXY.map Prod.snd = P)
    (hmk : IsStochasticMarkov PUXY) (u : γ) (x : α) (y : β) :
    (PUXY (u, x, y)).toReal ≤
      (∑ y' : β, (PUXY (u, x, y')).toReal) * condProbReal P x y := by
  by_cases hx : P.map Prod.fst x = 0
  · have hle : PUXY (u, x, y) ≤ P.map Prod.fst x := by
      rw [← sum_fst_snd_eq_map_fst PUXY hmarg x]
      exact (Finset.single_le_sum (f := fun y' ↦ PUXY (u, x, y'))
        (fun _ _ ↦ by positivity) (Finset.mem_univ y)).trans
        (Finset.single_le_sum (f := fun u' ↦ ∑ y' : β, PUXY (u', x, y'))
          (fun _ _ ↦ by positivity) (Finset.mem_univ u))
    have h0 : PUXY (u, x, y) = 0 := le_antisymm (hle.trans_eq hx) (by positivity)
    simp [h0, condProbReal, hx]
  · have hpos : 0 < (P.map Prod.fst x).toReal := ENNReal.toReal_pos hx (PMF.apply_ne_top _ _)
    have hmk_uxy := hmk u x y
    rw [sum_fst_snd_eq_map_fst PUXY hmarg x, sum_fst_eq_of_map_snd PUXY hmarg x y] at hmk_uxy
    have hreal : (PUXY (u, x, y)).toReal * (P.map Prod.fst x).toReal =
        (∑ y' : β, (PUXY (u, x, y')).toReal) * (P (x, y)).toReal := by
      have h1 := congrArg ENNReal.toReal hmk_uxy
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_sum fun y' _ ↦ PUXY.apply_ne_top (u, x, y')] at h1
      exact h1
    simp only [condProbReal, hx, ↓reduceIte]
    rw [← mul_div_assoc, le_div_iff₀ hpos, hreal]

private lemma stochasticGuessingRatio_le_sum_iSup {γ α β : Type*}
    [Fintype γ] [Fintype α] [Fintype β] {P : PMF (α × β)}
    (PUXY : PMF (γ × α × β)) (hmarg : PUXY.map Prod.snd = P) (hmk : IsStochasticMarkov PUXY) :
    stochasticGuessingRatio PUXY ≤ ∑ y : β, ⨆ x : α, condProbReal P x y := by
  have hγ : Nonempty γ := nonempty_fst_of_pmf PUXY
  have hα : Nonempty α := nonempty_snd_fst_of_pmf P
  rw [stochasticGuessingRatio_def]
  set M : ℝ := ⨆ u : γ, ∑ x : α, ∑ y : β, (PUXY (u, x, y)).toReal
  have hM_pos : 0 < M := max_marginal_fst_pos PUXY
  rw [div_le_iff₀ hM_pos, Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  set my : ℝ := ⨆ x : α, condProbReal P x y
  have hmy_nn : 0 ≤ my :=
    (condProbReal_nonneg P hα.some y).trans
      (le_ciSup (Set.Finite.bddAbove (Set.finite_range fun x : α ↦ condProbReal P x y)) hα.some)
  refine ciSup_le fun u ↦ ?_
  calc
    ∑ x : α, (PUXY (u, x, y)).toReal
        ≤ ∑ x : α, (∑ y' : β, (PUXY (u, x, y')).toReal) * condProbReal P x y :=
          Finset.sum_le_sum fun x _ ↦ entry_toReal_le_of_isStochasticMarkov PUXY hmarg hmk u x y
    _ ≤ ∑ x : α, (∑ y' : β, (PUXY (u, x, y')).toReal) * my :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
            (le_ciSup (Set.Finite.bddAbove (Set.finite_range fun x' : α ↦ condProbReal P x' y)) x)
            (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    _ = (∑ x : α, ∑ y' : β, (PUXY (u, x, y')).toReal) * my := (Finset.sum_mul _ _ _).symm
    _ ≤ M * my := mul_le_mul_of_nonneg_right
          (le_ciSup (Set.Finite.bddAbove (Set.finite_range
            fun u' : γ ↦ ∑ x : α, ∑ y' : β, (PUXY (u', x, y')).toReal)) u) hmy_nn
    _ = my * M := mul_comm _ _

private lemma ciSup_equiv_symm {γ δ : Type*} [Finite γ] [Finite δ] [Nonempty γ]
    (e : γ ≃ δ) (f : γ → ℝ) :
    (⨆ i : δ, f (e.symm i)) = ⨆ u : γ, f u := by
  let _ := Fintype.ofFinite γ
  let _ := Fintype.ofFinite δ
  have hδ : Nonempty δ := ⟨e Classical.ofNonempty⟩
  refine le_antisymm
    (ciSup_le fun i ↦ le_ciSup (Set.Finite.bddAbove (Set.finite_range f)) (e.symm i))
    (ciSup_le fun u ↦ ?_)
  have h := le_ciSup (Set.Finite.bddAbove (Set.finite_range fun i : δ ↦ f (e.symm i))) (e u)
  simpa using h

private lemma exists_fin_pmf_of_pmf {γ α β : Type*} [Fintype γ] [Fintype α] [Fintype β]
    {P : PMF (α × β)} (PUXY : PMF (γ × α × β)) (hmarg : PUXY.map Prod.snd = P)
    (hmk : IsStochasticMarkov PUXY) :
    ∃ (n : ℕ) (PUXY' : PMF (Fin n × α × β)),
      PUXY'.map Prod.snd = P ∧ IsStochasticMarkov PUXY' ∧
        stochasticGuessingRatio PUXY' = stochasticGuessingRatio PUXY := by
  classical
  have hγ : Nonempty γ := nonempty_fst_of_pmf PUXY
  let e : γ ≃ Fin (Fintype.card γ) := Fintype.equivFin γ
  let φ : γ × α × β ≃ Fin (Fintype.card γ) × α × β :=
    Equiv.prodCongr e (Equiv.refl (α × β))
  let PUXY' : PMF (Fin (Fintype.card γ) × α × β) := PUXY.map φ
  have happ : ∀ (i : Fin (Fintype.card γ)) (x : α) (y : β),
      PUXY' (i, x, y) = PUXY (e.symm i, x, y) := by
    intro i x y
    rw [PMF.map_apply, tsum_fintype]
    have hiff : ∀ t : γ × α × β, ((i, x, y) = φ t ↔ t = (e.symm i, x, y)) := fun t ↦ by
      rw [eq_comm, ← φ.eq_symm_apply]
      rfl
    simp_rw [hiff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hmarg' : PUXY'.map Prod.snd = P := by
    rw [PMF.map_comp]
    exact hmarg
  have hmk' : IsStochasticMarkov PUXY' := by
    rw [isStochasticMarkov_def]
    intro i x y
    simp_rw [happ]
    rw [Fintype.sum_equiv e.symm _ (fun u' ↦ ∑ y' : β, PUXY (u', x, y')) fun _ ↦ rfl,
      Fintype.sum_equiv e.symm _ (fun u' ↦ PUXY (u', x, y)) fun _ ↦ rfl]
    exact hmk (e.symm i) x y
  have hratio' : stochasticGuessingRatio PUXY' = stochasticGuessingRatio PUXY := by
    rw [stochasticGuessingRatio_def, stochasticGuessingRatio_def]
    simp_rw [happ]
    congr 1
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      exact ciSup_equiv_symm e (fun u ↦ ∑ x : α, (PUXY (u, x, y)).toReal)
    · exact ciSup_equiv_symm e (fun u ↦ ∑ x : α, ∑ y : β, (PUXY (u, x, y)).toReal)
  exact ⟨Fintype.card γ, PUXY', hmarg', hmk', hratio'⟩

/-- For any finite-alphabet stochastic Markov chain $U - X - Y$ extending $P_{XY}$, $\log_b$ of
its stochastic guessing ratio is at most $\widetilde{\mathcal{L}}_{\star, b}(P_{XY})$. -/
theorem logb_stochasticGuessingRatio_le_stochasticMaximalLeakageBase {γ α β : Type*}
    [Fintype γ] [Fintype α] [Fintype β] {b : ℝ} (hb : 1 < b) {P : PMF (α × β)}
    (PUXY : PMF (γ × α × β)) (hmarg : PUXY.map Prod.snd = P)
    (hmk : IsStochasticMarkov PUXY) :
    Real.logb b (stochasticGuessingRatio PUXY) ≤ stochasticMaximalLeakageBase b P := by
  obtain ⟨n, PUXY', hmarg', hmk', hratio'⟩ := exists_fin_pmf_of_pmf PUXY hmarg hmk
  have hbdd : BddAbove { r : ℝ | ∃ (m : ℕ) (Q : PMF (Fin m × α × β)),
      Q.map Prod.snd = P ∧ IsStochasticMarkov Q ∧
        r = Real.logb b (stochasticGuessingRatio Q) } := by
    refine ⟨Real.logb b (∑ y : β, ⨆ x : α, condProbReal P x y), ?_⟩
    rintro r ⟨m, Q, hm, hk, rfl⟩
    exact (Real.logb_le_logb hb (stochasticGuessingRatio_pos Q)
      (zero_lt_one.trans_le (one_le_sum_iSup_condProbReal P))).mpr
      (stochasticGuessingRatio_le_sum_iSup Q hm hk)
  rw [stochasticMaximalLeakageBase_def, ← hratio']
  exact le_csSup hbdd ⟨n, PUXY', hmarg', hmk', rfl⟩

/-- Natural-logarithm upper bound for any finite-alphabet stochastic Markov chain $U - X - Y$
extending $P_{XY}$. -/
theorem log_stochasticGuessingRatio_le_stochasticMaximalLeakage {γ α β : Type*}
    [Fintype γ] [Fintype α] [Fintype β] {P : PMF (α × β)}
    (PUXY : PMF (γ × α × β)) (hmarg : PUXY.map Prod.snd = P)
    (hmk : IsStochasticMarkov PUXY) :
    Real.log (stochasticGuessingRatio PUXY) ≤ stochasticMaximalLeakage P := by
  have h := logb_stochasticGuessingRatio_le_stochasticMaximalLeakageBase
    (Real.one_lt_exp_iff.mpr zero_lt_one) PUXY hmarg hmk
  rw [stochasticMaximalLeakage_def]
  simpa [Real.logb, Real.log_exp] using h

private lemma exists_approx_stochasticMaximalLeakageBase {α β : Type*} [Fintype α] [Fintype β]
    {b : ℝ} (hb : 1 < b) (P : PMF (α × β)) {M : ℕ} (hM : 1 ≤ M) :
    Real.logb b (((M : ℝ) / ((M : ℝ) + 1)) * (∑ y : β, ⨆ x : α, condProbReal P x y)) ≤
      stochasticMaximalLeakageBase b P := by
  classical
  let S : Finset α := Finset.univ.filter fun x : α ↦ P.map Prod.fst x ≠ 0
  have hS_ne : S.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := (P.map Prod.fst).support_nonempty
    exact ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, (PMF.mem_support_iff _ x₀).mp hx₀⟩⟩
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
    Finset.exists_min_image S (fun x : α ↦ (P.map Prod.fst x).toReal) hS_ne
  have hx₀_ne : P.map Prod.fst x₀ ≠ 0 := (Finset.mem_filter.mp hx₀_mem).2
  set p₀ : ℝ := (P.map Prod.fst x₀).toReal
  have hp₀_pos : 0 < p₀ := ENNReal.toReal_pos hx₀_ne (PMF.apply_ne_top _ _)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let k : α → ℕ := fun x ↦ Nat.ceil ((M : ℝ) * (P.map Prod.fst x).toReal / p₀)
  have hk_pos : ∀ x ∈ S, 1 ≤ k x := by
    intro x hx
    have hle : p₀ ≤ (P.map Prod.fst x).toReal := hx₀_min x hx
    have hdiv : 1 ≤ (P.map Prod.fst x).toReal / p₀ := (one_le_div hp₀_pos).mpr hle
    have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
    have hge1 : (1 : ℝ) ≤ (M : ℝ) * (P.map Prod.fst x).toReal / p₀ := by
      rw [mul_div_assoc]
      exact one_le_mul_of_one_le_of_one_le hM1 hdiv
    exact Nat.one_le_cast.mp (hge1.trans (Nat.le_ceil _))
  have hnot_mem : ∀ x ∉ S, P.map Prod.fst x = 0 := fun x hx ↦ by
    by_contra hne
    exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩)
  have hk_upper : ∀ x : α, (P.map Prod.fst x).toReal / k x ≤ p₀ / M := fun x ↦ by
    by_cases hx : x ∈ S
    · have hkx_pos : (0 : ℝ) < k x := Nat.cast_pos.mpr (hk_pos x hx)
      have hceil := (div_le_iff₀ hp₀_pos).mp
        (Nat.le_ceil ((M : ℝ) * (P.map Prod.fst x).toReal / p₀))
      rw [div_le_div_iff₀ hkx_pos hM_pos]
      linarith
    · simp only [hnot_mem x hx, ENNReal.toReal_zero, zero_div]
      exact div_nonneg hp₀_pos.le hM_pos.le
  have hk_lower : ∀ x ∈ S,
      ((M : ℝ) / ((M : ℝ) + 1)) * (p₀ / M) ≤ (P.map Prod.fst x).toReal / k x := fun x hx ↦ by
    have hkx_pos : (0 : ℝ) < k x := Nat.cast_pos.mpr (hk_pos x hx)
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (M : ℝ) * (P.map Prod.fst x).toReal / p₀)
    have h1 : (1 : ℝ) ≤ (P.map Prod.fst x).toReal / p₀ := (one_le_div hp₀_pos).mpr (hx₀_min x hx)
    have hring : ((M : ℝ) + 1) * (P.map Prod.fst x).toReal / p₀ =
        (M : ℝ) * (P.map Prod.fst x).toReal / p₀ + (P.map Prod.fst x).toReal / p₀ := by ring
    have hmul := (lt_div_iff₀ hp₀_pos).mp (by linarith :
      (k x : ℝ) < ((M : ℝ) + 1) * (P.map Prod.fst x).toReal / p₀)
    have hdiv_lt : p₀ / ((M : ℝ) + 1) < (P.map Prod.fst x).toReal / k x := by
      rw [div_lt_div_iff₀ (by positivity) hkx_pos]
      linarith
    have hsimp : ((M : ℝ) / ((M : ℝ) + 1)) * (p₀ / M) = p₀ / ((M : ℝ) + 1) := by
      field_simp [hM_pos.ne']
    exact hsimp ▸ hdiv_lt.le
  let Γ := Σ x : {x : α // x ∈ S}, Fin (k x.val)
  have hΓ : Nonempty Γ := ⟨⟨⟨x₀, hx₀_mem⟩, ⟨0, hk_pos x₀ hx₀_mem⟩⟩⟩
  let raw : Γ × α × β → ℝ≥0∞ := fun t ↦
    if t.1.1.val = t.2.1 then P (t.2.1, t.2.2) / (k t.2.1 : ℝ≥0∞) else 0
  have hsum_x : ∀ (x : {x : α // x ∈ S}) (j : Fin (k x.val)) (y : β),
      (∑ x' : α, raw (⟨x, j⟩, x', y)) = P (x.val, y) / (k x.val : ℝ≥0∞) := fun x j y ↦ by
    dsimp [raw]
    rw [Finset.sum_eq_single x.val
      (fun x' _ hx' ↦ ite_eq_right fun h ↦ hx' h.symm)
      (fun hx ↦ absurd (Finset.mem_univ _) hx), ite_eq_left rfl]
  have hsum_x_real : ∀ (x : {x : α // x ∈ S}) (j : Fin (k x.val)) (y : β),
      (∑ x' : α, (raw (⟨x, j⟩, x', y)).toReal) = (P (x.val, y)).toReal / k x.val := fun x j y ↦ by
    have hne : ∀ x' ∈ Finset.univ, raw (⟨x, j⟩, x', y) ≠ ⊤ := fun x' _ ↦ by
      dsimp [raw]
      split_ifs with h
      · rw [← h]
        exact ENNReal.div_ne_top (P.apply_ne_top _)
          (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hk_pos x.val x.property)))
      · exact ENNReal.zero_ne_top
    rw [← ENNReal.toReal_sum hne, hsum_x x j y, ENNReal.toReal_div, ENNReal.toReal_natCast]
  have hraw_sum : ∑ t : Γ × α × β, raw t = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Fintype.sum_sigma]
    have hinner : ∀ (x : {x : α // x ∈ S}) (j : Fin (k x.val)),
        (∑ x' : α, ∑ y : β, raw (⟨x, j⟩, x', y)) = P.map Prod.fst x.val / (k x.val : ℝ≥0∞) := by
      intro x j
      rw [Finset.sum_comm]
      simp_rw [hsum_x x j, ← ENNReal.sum_div, ← PMF.map_fst_apply_fintype]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcancel : ∀ x : {x : α // x ∈ S},
        (k x.val : ℝ≥0∞) * (P.map Prod.fst x.val / (k x.val : ℝ≥0∞)) = P.map Prod.fst x.val := by
      intro x
      have hk0 : (k x.val : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hk_pos x.val x.property))
      exact ENNReal.mul_div_cancel' (fun h ↦ absurd h hk0)
        (fun h ↦ absurd h (ENNReal.natCast_ne_top _))
    simp_rw [hcancel]
    have hsub : (∑ x : {x : α // x ∈ S}, P.map Prod.fst x.val) = ∑ x : α, P.map Prod.fst x := by
      refine (Finset.sum_coe_sort S fun x ↦ P.map Prod.fst x).trans ?_
      exact Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ hnot_mem x hx
    rw [hsub]
    exact (tsum_fintype (P.map Prod.fst)).symm.trans (P.map Prod.fst).tsum_coe
  let PUXY : PMF (Γ × α × β) := PMF.ofFintype raw hraw_sum
  have hmarg : PUXY.map Prod.snd = P := by
    rw [PMF.map_snd_eq_iff_fintype]
    rintro ⟨x', y⟩
    change (∑ u : Γ, raw (u, x', y)) = P (x', y)
    rw [Fintype.sum_sigma]
    dsimp [raw]
    by_cases hx' : x' ∈ S
    · rw [Finset.sum_eq_single ⟨x', hx'⟩
        (fun x _ hx ↦ Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ hx (Subtype.ext h))
        (fun hmem ↦ absurd (Finset.mem_attach S ⟨x', hx'⟩) hmem)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hk0 : (k x' : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hk_pos x' hx'))
      exact ENNReal.mul_div_cancel' (fun h ↦ absurd h hk0)
        (fun h ↦ absurd h (ENNReal.natCast_ne_top _))
    · rw [apply_eq_zero_of_map_fst_eq_zero P (hnot_mem x' hx') y]
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      exact ite_eq_right fun h ↦ hx' (by rw [← h]; exact x.property)
  have hmk : IsStochasticMarkov PUXY := by
    rw [isStochasticMarkov_def]
    rintro ⟨⟨x, hx⟩, j⟩ x' y
    change raw (⟨⟨x, hx⟩, j⟩, x', y) * (∑ u' : Γ, ∑ y' : β, raw (u', x', y')) =
      (∑ y' : β, raw (⟨⟨x, hx⟩, j⟩, x', y')) * (∑ u' : Γ, raw (u', x', y))
    by_cases heq : x = x'
    · subst heq
      have h3 : ∀ y' : β, ∑ u' : Γ, raw (u', x, y') = P (x, y') := fun y' ↦ by
        have h := congrArg (fun q : PMF (α × β) ↦ q (x, y')) hmarg
        rw [PMF.map_snd_apply_fintype] at h
        exact h
      have h1 : ∑ u' : Γ, ∑ y' : β, raw (u', x, y') = P.map Prod.fst x := by
        rw [Finset.sum_comm]
        simp_rw [h3, ← PMF.map_fst_apply_fintype]
      have h2 : ∑ y' : β, raw (⟨⟨x, hx⟩, j⟩, x, y') = P.map Prod.fst x / (k x : ℝ≥0∞) := by
        dsimp [raw]
        simp only [ite_true, ← ENNReal.sum_div, ← PMF.map_fst_apply_fintype]
      rw [h1, h2, h3 y]
      dsimp [raw]
      rw [ite_eq_left rfl, div_eq_mul_inv, div_eq_mul_inv]
      ring
    · have h0a : raw (⟨⟨x, hx⟩, j⟩, x', y) = 0 := ite_eq_right fun h ↦ heq h
      have h0b : ∑ y' : β, raw (⟨⟨x, hx⟩, j⟩, x', y') = 0 :=
        Finset.sum_eq_zero fun y' _ ↦ ite_eq_right fun h ↦ heq h
      rw [h0a, h0b, zero_mul, zero_mul]
  have hden_le : (⨆ u : Γ, ∑ x' : α, ∑ y : β, (PUXY (u, x', y)).toReal) ≤ p₀ / M := by
    refine ciSup_le fun ⟨⟨x, hx⟩, j⟩ ↦ ?_
    change (∑ x' : α, ∑ y : β, (raw (⟨⟨x, hx⟩, j⟩, x', y)).toReal) ≤ p₀ / M
    rw [Finset.sum_comm]
    simp_rw [hsum_x_real ⟨x, hx⟩ j, ← Finset.sum_div,
      ← ENNReal.toReal_sum fun y _ ↦ P.apply_ne_top (x, y), ← PMF.map_fst_apply_fintype]
    exact hk_upper x
  have hnum_ge : ((M : ℝ) / ((M : ℝ) + 1)) * (p₀ / M) *
      (∑ y : β, ⨆ x : α, condProbReal P x y) ≤
      ∑ y : β, ⨆ u : Γ, ∑ x' : α, (PUXY (u, x', y)).toReal := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    have hα : Nonempty α := nonempty_snd_fst_of_pmf P
    have hfac_nn : 0 ≤ ((M : ℝ) / ((M : ℝ) + 1)) * (p₀ / M) := by positivity
    rw [Real.mul_iSup_of_nonneg hfac_nn]
    refine ciSup_le fun x ↦ ?_
    by_cases hx : x ∈ S
    · let u : Γ := ⟨⟨x, hx⟩, ⟨0, hk_pos x hx⟩⟩
      have hpx_pos : 0 < (P.map Prod.fst x).toReal :=
        ENNReal.toReal_pos (Finset.mem_filter.mp hx).2 (PMF.apply_ne_top _ _)
      have hkx_pos : (0 : ℝ) < k x := Nat.cast_pos.mpr (hk_pos x hx)
      have huxy : ∑ x' : α, (PUXY (u, x', y)).toReal =
          ((P.map Prod.fst x).toReal / k x) * condProbReal P x y := by
        change (∑ x' : α, (raw (⟨⟨x, hx⟩, ⟨0, hk_pos x hx⟩⟩, x', y)).toReal) = _
        rw [hsum_x_real ⟨x, hx⟩ ⟨0, hk_pos x hx⟩ y]
        have hx_ne : P.map Prod.fst x ≠ 0 := (Finset.mem_filter.mp hx).2
        simp only [condProbReal, hx_ne, ↓reduceIte]
        field_simp [hpx_pos.ne', hkx_pos.ne']
      calc
        ((M : ℝ) / ((M : ℝ) + 1)) * (p₀ / M) * condProbReal P x y
            ≤ ((P.map Prod.fst x).toReal / k x) * condProbReal P x y :=
              mul_le_mul_of_nonneg_right (hk_lower x hx) (condProbReal_nonneg P x y)
        _ = ∑ x' : α, (PUXY (u, x', y)).toReal := huxy.symm
        _ ≤ ⨆ u' : Γ, ∑ x' : α, (PUXY (u', x', y)).toReal :=
              le_ciSup (Set.Finite.bddAbove (Set.finite_range
                fun u' : Γ ↦ ∑ x' : α, (PUXY (u', x', y)).toReal)) u
    · simp only [condProbReal, hnot_mem x hx, ↓reduceIte, mul_zero]
      let u₀ : Γ := ⟨⟨x₀, hx₀_mem⟩, ⟨0, hk_pos x₀ hx₀_mem⟩⟩
      exact (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).trans
        (le_ciSup (Set.Finite.bddAbove (Set.finite_range
          fun u' : Γ ↦ ∑ x' : α, (PUXY (u', x', y)).toReal)) u₀)
  have hden_pos : 0 < ⨆ u : Γ, ∑ x' : α, ∑ y : β, (PUXY (u, x', y)).toReal :=
    max_marginal_fst_pos PUXY
  have hratio_ge : ((M : ℝ) / ((M : ℝ) + 1)) * (∑ y : β, ⨆ x : α, condProbReal P x y) ≤
      stochasticGuessingRatio PUXY := by
    rw [stochasticGuessingRatio_def, le_div_iff₀ hden_pos]
    have hsum_nn : 0 ≤ ∑ y : β, ⨆ x : α, condProbReal P x y :=
      zero_le_one.trans (one_le_sum_iSup_condProbReal P)
    calc
      ((M : ℝ) / ((M : ℝ) + 1)) * (∑ y : β, ⨆ x : α, condProbReal P x y) *
          (⨆ u : Γ, ∑ x' : α, ∑ y : β, (PUXY (u, x', y)).toReal)
          ≤ ((M : ℝ) / ((M : ℝ) + 1)) * (∑ y : β, ⨆ x : α, condProbReal P x y) * (p₀ / M) :=
            mul_le_mul_of_nonneg_left hden_le (by positivity)
      _ = ((M : ℝ) / ((M : ℝ) + 1)) * (p₀ / M) * (∑ y : β, ⨆ x : α, condProbReal P x y) := by ring
      _ ≤ ∑ y : β, ⨆ u : Γ, ∑ x' : α, (PUXY (u, x', y)).toReal := hnum_ge
  have hS_pos : 0 < ((M : ℝ) / ((M : ℝ) + 1)) * (∑ y : β, ⨆ x : α, condProbReal P x y) :=
    mul_pos (div_pos hM_pos (by linarith)) (zero_lt_one.trans_le (one_le_sum_iSup_condProbReal P))
  exact ((Real.logb_le_logb hb hS_pos (stochasticGuessingRatio_pos PUXY)).mpr hratio_ge).trans
    (logb_stochasticGuessingRatio_le_stochasticMaximalLeakageBase hb PUXY hmarg hmk)

/-- **Closed-form Issa–Wagner–Kamath evaluation of base-$b$ stochastic maximal leakage** ($b > 1$):
$\widetilde{\mathcal{L}}_{\star, b}(P_{XY}) =
\log_b\Bigl(\sum_{y \in \mathcal{Y}} \max_{x \in \mathrm{supp}(P_X)} P_{Y \mid X}(y \mid x)\Bigr)$.
-/
theorem stochasticMaximalLeakageBase_eq {α β : Type*} [Fintype α] [Fintype β]
    {b : ℝ} (hb : 1 < b) (P : PMF (α × β)) :
    stochasticMaximalLeakageBase b P =
      Real.logb b (∑ y : β, ⨆ x : α,
        if P.map Prod.fst x = 0 then 0 else (P (x, y)).toReal / (P.map Prod.fst x).toReal) := by
  change stochasticMaximalLeakageBase b P = Real.logb b (∑ y : β, ⨆ x : α, condProbReal P x y)
  set S : ℝ := ∑ y : β, ⨆ x : α, condProbReal P x y
  have hS_pos : 0 < S := zero_lt_one.trans_le (one_le_sum_iSup_condProbReal P)
  refine le_antisymm ?_ ?_
  · rw [stochasticMaximalLeakageBase_def]
    let P₀ : PMF (Fin 1 × α × β) :=
      PMF.ofFintype (fun t : Fin 1 × α × β ↦ P t.2) (by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
        exact (tsum_fintype P).symm.trans P.tsum_coe)
    have hm₀ : P₀.map Prod.snd = P := by
      rw [PMF.map_snd_eq_iff_fintype]
      intro xy
      simp [P₀]
    have hk₀ : IsStochasticMarkov P₀ := by
      rw [isStochasticMarkov_def]
      intro u x y
      simp [P₀, mul_comm]
    refine csSup_le ⟨Real.logb b (stochasticGuessingRatio P₀), ⟨1, P₀, hm₀, hk₀, rfl⟩⟩ ?_
    rintro r ⟨n, Q, hm, hk, rfl⟩
    exact (Real.logb_le_logb hb (stochasticGuessingRatio_pos Q) hS_pos).mpr
      (stochasticGuessingRatio_le_sum_iSup Q hm hk)
  · by_contra! hlt
    set L : ℝ := stochasticMaximalLeakageBase b P
    have hb_pos : 0 < b := zero_lt_one.trans hb
    have hS_gt : b ^ L < S := (Real.lt_logb_iff_rpow_lt hb hS_pos).mp hlt
    obtain ⟨M, hM_gt⟩ := exists_nat_gt (b ^ L / (S - b ^ L))
    have hM1 : 1 ≤ M := by
      by_contra! hlt1
      have hM0 : M = 0 := by omega
      have hnn : 0 ≤ b ^ L / (S - b ^ L) :=
        div_nonneg (Real.rpow_nonneg hb_pos.le L) (by linarith)
      linarith [show (M : ℝ) = 0 by simp [hM0]]
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
    have hmul : b ^ L < (M : ℝ) * (S - b ^ L) := (div_lt_iff₀ (by linarith)).mp hM_gt
    have happrox_gt : b ^ L < ((M : ℝ) / ((M : ℝ) + 1)) * S := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ (by linarith)]
      linarith
    have hlog_gt : L < Real.logb b (((M : ℝ) / ((M : ℝ) + 1)) * S) :=
      (Real.lt_logb_iff_rpow_lt hb (mul_pos (div_pos hM_pos (by linarith)) hS_pos)).mpr happrox_gt
    exact hlog_gt.not_ge (exists_approx_stochasticMaximalLeakageBase hb P hM1)

/-- **Closed-form Issa–Wagner–Kamath evaluation of stochastic maximal leakage**:
$\widetilde{\mathcal{L}}_\star(P_{XY}) =
\log\Bigl(\sum_{y \in \mathcal{Y}} \max_{x \in \mathrm{supp}(P_X)} P_{Y \mid X}(y \mid x)\Bigr)$.
-/
theorem stochasticMaximalLeakage_eq {α β : Type*} [Fintype α] [Fintype β] (P : PMF (α × β)) :
    stochasticMaximalLeakage P =
      Real.log (∑ y : β, ⨆ x : α,
        if P.map Prod.fst x = 0 then 0 else (P (x, y)).toReal / (P.map Prod.fst x).toReal) := by
  have h := stochasticMaximalLeakageBase_eq (Real.one_lt_exp_iff.mpr zero_lt_one) P
  rw [stochasticMaximalLeakage_def]
  simpa [Real.logb, Real.log_exp] using h

/-- Nonnegativity of base-$b$ stochastic maximal leakage ($b > 1$):
$0 \le \widetilde{\mathcal{L}}_{\star, b}(P_{XY})$. -/
theorem stochasticMaximalLeakageBase_nonneg {α β : Type*} [Fintype α] [Fintype β]
    {b : ℝ} (hb : 1 < b) (P : PMF (α × β)) :
    0 ≤ stochasticMaximalLeakageBase b P := by
  rw [stochasticMaximalLeakageBase_eq hb P]
  exact Real.logb_nonneg hb (one_le_sum_iSup_condProbReal P)

/-- Nonnegativity of stochastic maximal leakage:
$0 \le \widetilde{\mathcal{L}}_\star(P_{XY})$. -/
theorem stochasticMaximalLeakage_nonneg {α β : Type*} [Fintype α] [Fintype β]
    (P : PMF (α × β)) :
    0 ≤ stochasticMaximalLeakage P := by
  rw [stochasticMaximalLeakage_def]
  exact stochasticMaximalLeakageBase_nonneg (Real.one_lt_exp_iff.mpr zero_lt_one) P

/-- Base-$b$ stochastic maximal leakage vanishes on independent product distributions ($b > 1$). -/
@[simp]
theorem stochasticMaximalLeakageBase_prod {α β : Type*} [Fintype α] [Fintype β]
    {b : ℝ} (hb : 1 < b) (PX : PMF α) (PY : PMF β) :
    stochasticMaximalLeakageBase b (PMF.ofFintype (fun xy : α × β ↦ PX xy.1 * PY xy.2) (by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, (tsum_fintype PY).symm.trans PY.tsum_coe, mul_one]
      exact (tsum_fintype PX).symm.trans PX.tsum_coe)) = 0 := by
  let P : PMF (α × β) := PMF.ofFintype (fun xy : α × β ↦ PX xy.1 * PY xy.2) (by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, (tsum_fintype PY).symm.trans PY.tsum_coe, mul_one]
    exact (tsum_fintype PX).symm.trans PX.tsum_coe)
  change stochasticMaximalLeakageBase b P = 0
  rw [stochasticMaximalLeakageBase_eq hb P]
  have hα : Nonempty α := ⟨PX.support_nonempty.choose⟩
  have hfst : ∀ x : α, P.map Prod.fst x = PX x := fun x ↦ by
    rw [PMF.map_fst_apply_fintype]
    simp_rw [P, PMF.ofFintype_apply, ← Finset.mul_sum, (tsum_fintype PY).symm.trans PY.tsum_coe,
      mul_one]
  have hterm : ∀ y : β, (⨆ x : α, condProbReal P x y) = (PY y).toReal := fun y ↦ by
    refine le_antisymm (ciSup_le fun x ↦ ?_) ?_
    · dsimp [condProbReal]
      split_ifs with hx
      · exact ENNReal.toReal_nonneg
      · rw [hfst x] at hx ⊢
        have hpos : 0 < (PX x).toReal := ENNReal.toReal_pos hx (PMF.apply_ne_top _ _)
        simp only [P, PMF.ofFintype_apply, ENNReal.toReal_mul]
        rw [mul_div_cancel_left₀ _ hpos.ne']
    · obtain ⟨x₀, hx₀⟩ := PX.support_nonempty
      have hx₀' : PX x₀ ≠ 0 := (PMF.mem_support_iff _ x₀).mp hx₀
      have hpos : 0 < (PX x₀).toReal := ENNReal.toReal_pos hx₀' (PMF.apply_ne_top _ _)
      have heq : condProbReal P x₀ y = (PY y).toReal := by
        dsimp [condProbReal]
        rw [hfst x₀, ite_eq_right hx₀']
        simp only [P, PMF.ofFintype_apply, ENNReal.toReal_mul]
        rw [mul_div_cancel_left₀ _ hpos.ne']
      exact heq ▸ le_ciSup (Set.Finite.bddAbove (Set.finite_range
        fun x : α ↦ condProbReal P x y)) x₀
  change Real.logb b (∑ y : β, ⨆ x : α, condProbReal P x y) = 0
  simp_rw [hterm, PMF.sum_toReal_eq_one PY, Real.logb_one]

/-- Natural-logarithm stochastic maximal leakage vanishes on independent product distributions. -/
@[simp]
theorem stochasticMaximalLeakage_prod {α β : Type*} [Fintype α] [Fintype β]
    (PX : PMF α) (PY : PMF β) :
    stochasticMaximalLeakage (PMF.ofFintype (fun xy : α × β ↦ PX xy.1 * PY xy.2) (by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, (tsum_fintype PY).symm.trans PY.tsum_coe, mul_one]
      exact (tsum_fintype PX).symm.trans PX.tsum_coe)) = 0 := by
  rw [stochasticMaximalLeakage_def]
  exact stochasticMaximalLeakageBase_prod (Real.one_lt_exp_iff.mpr zero_lt_one) PX PY

end VariationalEvaluation

section SibsonTopBridge

/-- Canonical conditional Markov kernel $\kappa_{Y \mid X}$ associated with a joint probability
mass function $P_{XY}$ on finite measurable singleton spaces: on $\mathrm{supp}(P_X)$,
$\kappa(x, \{y\}) = P_{XY}(x, y) / P_X(x)$, and outside $\mathrm{supp}(P_X)$ it defaults to the
output marginal $P_Y$. -/
def condKernel {α β : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] (P : PMF (α × β)) :
    ProbabilityTheory.Kernel α β :=
  let _ := ‹Fintype α›
  ProbabilityTheory.Kernel.ofPMF fun x ↦
    if hx : P.map Prod.fst x = 0 then P.map Prod.snd
    else PMF.ofFintype (fun y ↦ P (x, y) / P.map Prod.fst x) (by
      rw [← ENNReal.sum_div, ← PMF.map_fst_apply_fintype P x]
      exact ENNReal.div_self hx (PMF.apply_ne_top (P.map Prod.fst) x))

/-- Definitional unfolding of `condKernel`. -/
lemma condKernel_def {α β : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] (P : PMF (α × β)) :
    condKernel P = ProbabilityTheory.Kernel.ofPMF (fun x ↦
      if hx : P.map Prod.fst x = 0 then P.map Prod.snd
      else PMF.ofFintype (fun y ↦ P (x, y) / P.map Prod.fst x) (by
        rw [← ENNReal.sum_div, ← PMF.map_fst_apply_fintype P x]
        exact ENNReal.div_self hx (PMF.apply_ne_top (P.map Prod.fst) x))) :=
  (rfl)

/-- The canonical conditional kernel `condKernel P` is a Markov kernel. -/
instance isMarkovKernel_condKernel {α β : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype β] [MeasurableSpace β] (P : PMF (α × β)) :
    ProbabilityTheory.IsMarkovKernel (condKernel P) := by
  rw [condKernel_def]
  infer_instance

/-- Singleton evaluation of `condKernel P` on $\mathrm{supp}(P_X)$. -/
theorem condKernel_apply_singleton {α β : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (P : PMF (α × β)) {x : α} (hx : x ∈ (P.map Prod.fst).support) (y : β) :
    condKernel P x {y} = P (x, y) / P.map Prod.fst x := by
  rw [condKernel_def, ProbabilityTheory.Kernel.ofPMF_apply_singleton,
    dite_eq_right ((PMF.mem_support_iff _ x).mp hx), PMF.ofFintype_apply]

private lemma compProd_singleton_of_agree {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (P : PMF (α × β)) (κ : ProbabilityTheory.Kernel α β) [ProbabilityTheory.IsMarkovKernel κ]
    (hκ : ∀ x ∈ (P.map Prod.fst).support, ∀ y : β, κ x {y} = P (x, y) / P.map Prod.fst x)
    (x : α) (y : β) :
    ((P.map Prod.fst).toMeasure ⊗ₘ κ) {(x, y)} = P (x, y) := by
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  have hcomp : ((P.map Prod.fst).toMeasure ⊗ₘ κ) {(x, y)} =
      (P.map Prod.fst).toMeasure {x} * κ x {y} := by
    rw [← Set.singleton_prod_singleton,
      Measure.compProd_apply_prod (measurableSet_singleton x) (measurableSet_singleton y),
      ← lintegral_indicator (measurableSet_singleton x), lintegral_fintype,
      Finset.sum_eq_single x (fun z _ hzx ↦ by simp [hzx])
        (fun hx ↦ absurd (Finset.mem_univ x) hx)]
    simp [mul_comm]
  rw [hcomp, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]
  by_cases hx : P.map Prod.fst x = 0
  · rw [hx, zero_mul, apply_eq_zero_of_map_fst_eq_zero P hx y]
  · rw [hκ x ((PMF.mem_support_iff _ x).mpr hx) y]
    exact ENNReal.mul_div_cancel' (fun h ↦ absurd h hx)
      (fun h ↦ absurd h (PMF.apply_ne_top (P.map Prod.fst) x))

/-- **Bridge between Sibson mutual information at order $\alpha = \infty$ and stochastic maximal
leakage** for any Markov kernel agreeing with $P_{XY}$ on $\mathrm{supp}(P_X)$:
$I_\infty(\mu_X, \kappa) = \widetilde{\mathcal{L}}_\star(P_{XY})$. -/
theorem sibsonMutualInfo_top_eq_stochasticMaximalLeakage_of_agree {α β : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (P : PMF (α × β)) (κ : ProbabilityTheory.Kernel α β) [ProbabilityTheory.IsMarkovKernel κ]
    (hκ : ∀ x ∈ (P.map Prod.fst).support, ∀ y : β, κ x {y} = P (x, y) / P.map Prod.fst x) :
    sibsonMutualInfo ⊤ (P.map Prod.fst).toMeasure κ =
      ENNReal.ofReal (stochasticMaximalLeakage P) := by
  let μ : Measure α := (P.map Prod.fst).toMeasure
  set S : ℝ := ∑ y : β, ⨆ x : α, condProbReal P x y
  have hS_ge1 : 1 ≤ S := one_le_sum_iSup_condProbReal P
  have hS_pos : 0 < S := zero_lt_one.trans_le hS_ge1
  have hc_eq : stochasticMaximalLeakage P = Real.log S := by
    rw [stochasticMaximalLeakage_eq]
    rfl
  have hc_nn : 0 ≤ Real.log S := Real.log_nonneg hS_ge1
  rw [hc_eq]
  have hα : Nonempty α := nonempty_snd_fst_of_pmf P
  have hm_nn : ∀ y : β, 0 ≤ ⨆ x : α, condProbReal P x y := fun y ↦
    (condProbReal_nonneg P hα.some y).trans
      (le_ciSup (Set.Finite.bddAbove (Set.finite_range fun x : α ↦ condProbReal P x y)) hα.some)
  refine le_antisymm ?_ ?_
  · let qStar : PMF β :=
      PMF.ofFintype (fun y : β ↦ ENNReal.ofReal ((⨆ x : α, condProbReal P x y) / S)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ div_nonneg (hm_nn y) hS_pos.le,
          ← Finset.sum_div, div_self hS_pos.ne', ENNReal.ofReal_one])
    refine (sibsonMutualInfo_le_of_isProbabilityMeasure ⊤ μ κ qStar.toMeasure).trans ?_
    rw [renyiDiv_top, maxDiv_le_ofReal_iff hc_nn, Real.exp_log hS_pos, Measure.le_iff]
    intro A _
    classical
    rw [← (Set.toFinite A).coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
    refine Finset.sum_le_sum fun ⟨x, y⟩ _ ↦ ?_
    rw [_root_.smul_apply, smul_eq_mul, ← Set.singleton_prod_singleton, Measure.prod_prod,
      Set.singleton_prod_singleton, compProd_singleton_of_agree P κ hκ x y,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]
    simp only [qStar, PMF.ofFintype_apply]
    by_cases hx : P.map Prod.fst x = 0
    · rw [apply_eq_zero_of_map_fst_eq_zero P hx y]
      positivity
    · have hpx_pos : 0 < (P.map Prod.fst x).toReal := ENNReal.toReal_pos hx (PMF.apply_ne_top _ _)
      have hP_eq : P (x, y) = ENNReal.ofReal ((P (x, y)).toReal) :=
        (ENNReal.ofReal_toReal (P.apply_ne_top (x, y))).symm
      have hPx_eq : P.map Prod.fst x = ENNReal.ofReal ((P.map Prod.fst x).toReal) :=
        (ENNReal.ofReal_toReal (PMF.apply_ne_top _ x)).symm
      rw [hP_eq, hPx_eq, ← ENNReal.ofReal_mul hpx_pos.le, ← ENNReal.ofReal_mul hS_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle_sup : (P (x, y)).toReal / (P.map Prod.fst x).toReal ≤
          ⨆ x' : α, condProbReal P x' y := by
        have heq : (P (x, y)).toReal / (P.map Prod.fst x).toReal = condProbReal P x y := by
          dsimp [condProbReal]
          rw [ite_eq_right hx]
        exact heq ▸ le_ciSup (Set.Finite.bddAbove (Set.finite_range
          fun x' : α ↦ condProbReal P x' y)) x
      calc
        (P (x, y)).toReal
            = (P.map Prod.fst x).toReal * ((P (x, y)).toReal / (P.map Prod.fst x).toReal) := by
              field_simp [hpx_pos.ne']
        _ ≤ (P.map Prod.fst x).toReal * (⨆ x' : α, condProbReal P x' y) :=
              mul_le_mul_of_nonneg_left hle_sup hpx_pos.le
        _ = S * ((P.map Prod.fst x).toReal * ((⨆ x' : α, condProbReal P x' y) / S)) := by
              field_simp [hS_pos.ne']
  · rw [sibsonMutualInfo_def]
    refine le_sInf ?_
    rintro _ ⟨Q, hQ, rfl⟩
    have : IsProbabilityMeasure Q := hQ
    dsimp only
    rw [renyiDiv_top]
    by_contra! hlt
    have hne_top : maxDiv (μ ⊗ₘ κ) (μ.prod Q) ≠ ∞ :=
      (hlt.trans ENNReal.ofReal_lt_top).ne
    set r : ℝ := (maxDiv (μ ⊗ₘ κ) (μ.prod Q)).toReal
    have hr_nn : 0 ≤ r := ENNReal.toReal_nonneg
    have hr_ofReal : ENNReal.ofReal r = maxDiv (μ ⊗ₘ κ) (μ.prod Q) :=
      ENNReal.ofReal_toReal hne_top
    have hc_pos : 0 < Real.log S := by
      by_contra! hle
      have h0 : Real.log S = 0 := le_antisymm hle hc_nn
      rw [h0, ENNReal.ofReal_zero] at hlt
      exact not_lt_of_ge (by positivity) hlt
    have hr_lt : r < Real.log S := (ENNReal.ofReal_lt_ofReal_iff hc_pos).1 (hr_ofReal.symm ▸ hlt)
    have hdom : μ ⊗ₘ κ ≤ ENNReal.ofReal (Real.exp r) • (μ.prod Q) :=
      (maxDiv_le_ofReal_iff hr_nn).1 hr_ofReal.ge
    have hbound : ∀ y : β, (⨆ x : α, condProbReal P x y) ≤ Real.exp r * (Q {y}).toReal := by
      intro y
      refine ciSup_le fun x ↦ ?_
      dsimp [condProbReal]
      split_ifs with hx
      · exact mul_nonneg (Real.exp_pos r).le ENNReal.toReal_nonneg
      · have hsing : P (x, y) ≤ ENNReal.ofReal (Real.exp r) * (P.map Prod.fst x * Q {y}) := by
          have h := hdom {(x, y)}
          rw [_root_.smul_apply, smul_eq_mul, ← Set.singleton_prod_singleton, Measure.prod_prod,
            Set.singleton_prod_singleton, compProd_singleton_of_agree P κ hκ x y,
            PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)] at h
          exact h
        have hreal := ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (ENNReal.mul_ne_top (PMF.apply_ne_top _ x) (measure_ne_top Q {y}))) hsing
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos r).le]
          at hreal
        have hpx_pos : 0 < (P.map Prod.fst x).toReal := ENNReal.toReal_pos hx (PMF.apply_ne_top _ _)
        rw [div_le_iff₀ hpx_pos]
        linarith
    have hsum_Q : ∑ y : β, (Q {y}).toReal = 1 := by
      have h1 : ∑ y : β, Q {y} = 1 := by
        rw [sum_measure_singleton]
        simp
      rw [← ENNReal.toReal_sum fun y _ ↦ measure_ne_top Q {y}, h1, ENNReal.toReal_one]
    have hS_le : S ≤ Real.exp r := by
      calc
        S = ∑ y : β, ⨆ x : α, condProbReal P x y := rfl
        _ ≤ ∑ y : β, Real.exp r * (Q {y}).toReal := Finset.sum_le_sum fun y _ ↦ hbound y
        _ = Real.exp r * ∑ y : β, (Q {y}).toReal := (Finset.mul_sum _ _ _).symm
        _ = Real.exp r := by rw [hsum_Q, mul_one]
    have hlog_le : Real.log S ≤ r := by
      have := Real.log_le_log hS_pos hS_le
      rwa [Real.log_exp] at this
    linarith

/-- **Bridge between Sibson mutual information at order $\alpha = \infty$ and stochastic maximal
leakage** for the canonical conditional Markov kernel `condKernel P`:
$I_\infty(\mu_X, \kappa_{Y \mid X}) = \widetilde{\mathcal{L}}_\star(P_{XY})$. -/
theorem sibsonMutualInfo_top_eq_stochasticMaximalLeakage {α β : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (P : PMF (α × β)) :
    sibsonMutualInfo ⊤ (P.map Prod.fst).toMeasure (condKernel P) =
      ENNReal.ofReal (stochasticMaximalLeakage P) :=
  sibsonMutualInfo_top_eq_stochasticMaximalLeakage_of_agree P (condKernel P)
    fun _ hx y ↦ condKernel_apply_singleton P hx y

end SibsonTopBridge

section ChannelSupremum

/-- Upper bound $\widetilde{\mathcal{L}}_{\star, b}(P_{XY}) \le
\min\{\log_b |\mathcal{X}|, \log_b |\mathcal{Y}|\}$ for any joint probability mass function on
finite nonempty alphabets ($b > 1$). -/
theorem stochasticMaximalLeakageBase_le_min_logb_card {α β : Type*}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] {b : ℝ} (hb : 1 < b) (P : PMF (α × β)) :
    stochasticMaximalLeakageBase b P ≤
      min (Real.logb b (Fintype.card α)) (Real.logb b (Fintype.card β)) := by
  rw [stochasticMaximalLeakageBase_eq hb P]
  change Real.logb b (∑ y : β, ⨆ x : α, condProbReal P x y) ≤
    min (Real.logb b (Fintype.card α)) (Real.logb b (Fintype.card β))
  set S : ℝ := ∑ y : β, ⨆ x : α, condProbReal P x y
  have hS_pos : 0 < S := zero_lt_one.trans_le (one_le_sum_iSup_condProbReal P)
  have hS_le_beta : S ≤ Fintype.card β := by
    calc
      S ≤ ∑ _y : β, (1 : ℝ) := Finset.sum_le_sum fun y _ ↦
        ciSup_le fun x ↦ condProbReal_le_one P x y
      _ = Fintype.card β := by simp
  have hS_le_alpha : S ≤ Fintype.card α := by
    have h1 : ∀ y : β, (⨆ x : α, condProbReal P x y) ≤ ∑ x : α, condProbReal P x y := fun y ↦
      ciSup_le fun x ↦ Finset.single_le_sum (fun x' _ ↦ condProbReal_nonneg P x' y)
        (Finset.mem_univ x)
    calc
      S ≤ ∑ y : β, ∑ x : α, condProbReal P x y := Finset.sum_le_sum fun y _ ↦ h1 y
      _ = ∑ x : α, ∑ y : β, condProbReal P x y := Finset.sum_comm
      _ ≤ ∑ _x : α, (1 : ℝ) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          by_cases hx : P.map Prod.fst x = 0
          · simp [condProbReal, hx]
          · exact (sum_condProbReal_eq_of_ne_zero P hx).le
      _ = Fintype.card α := by simp
  refine le_min ?_ ?_
  · exact (Real.logb_le_logb hb hS_pos (Nat.cast_pos.mpr Fintype.card_pos)).mpr hS_le_alpha
  · exact (Real.logb_le_logb hb hS_pos (Nat.cast_pos.mpr Fintype.card_pos)).mpr hS_le_beta

/-- Existence of a map attaining $\min\{|\alpha|, |\beta|\}$ distinct image values. -/
lemma exists_map_card_image_eq_min {α β : Type*}
    [Fintype α] [Fintype β] [Nonempty β] [DecidableEq β] :
    ∃ f : α → β, (Finset.univ.image f).card = min (Fintype.card α) (Fintype.card β) := by
  let eA : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let eB : β ≃ Fin (Fintype.card β) := Fintype.equivFin β
  rcases le_total (Fintype.card α) (Fintype.card β) with hle | hle
  · let f : α → β := fun a ↦ eB.symm (Fin.castLE hle (eA a))
    have hf : Function.Injective f :=
      eB.symm.injective.comp ((Fin.castLE_injective hle).comp eA.injective)
    exact ⟨f, by rw [Finset.card_image_of_injective Finset.univ hf, Finset.card_univ,
      min_eq_left hle]⟩
  · let b₀ : β := Classical.arbitrary β
    let f : α → β := fun a ↦ if h : (eA a : ℕ) < Fintype.card β then eB.symm ⟨eA a, h⟩ else b₀
    have hf : Function.Surjective f := by
      intro y
      let i : Fin (Fintype.card β) := eB y
      have hi : (i : ℕ) < Fintype.card α := lt_of_lt_of_le i.isLt hle
      refine ⟨eA.symm ⟨i, hi⟩, ?_⟩
      dsimp [f]
      simp [i]
    have himg : Finset.univ.image f = Finset.univ := by
      ext y
      simp [hf y]
    exact ⟨f, by rw [himg, Finset.card_univ, min_eq_right hle]⟩

/-- Attainment of the channel capacity $\min\{\log_b |\mathcal{X}|, \log_b |\mathcal{Y}|\}$ by a
deterministic channel with uniform full-support input distribution. -/
theorem exists_fullSupport_stochasticMaximalLeakageBase_eq {α β : Type*}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] {b : ℝ} (hb : 1 < b) :
    ∃ P : PMF (α × β), (P.map Prod.fst).support = Set.univ ∧
      stochasticMaximalLeakageBase b P =
        min (Real.logb b (Fintype.card α)) (Real.logb b (Fintype.card β)) := by
  classical
  obtain ⟨f, hf_card⟩ := exists_map_card_image_eq_min (α := α) (β := β)
  let μ : PMF α := PMF.ofFintype (fun _ : α ↦ (Fintype.card α : ℝ≥0∞)⁻¹) (by
    simp [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)])
  let P : PMF (α × β) := μ.map fun x ↦ (x, f x)
  have hfst : P.map Prod.fst = μ := by
    rw [PMF.map_comp]
    exact PMF.map_id μ
  have hsupp : (P.map Prod.fst).support = Set.univ := by
    rw [hfst]
    exact Set.ext fun x ↦ by simp [μ, ENNReal.natCast_ne_top]
  have hP_val : ∀ (x : α) (y : β),
      P (x, y) = if y = f x then (Fintype.card α : ℝ≥0∞)⁻¹ else 0 := by
    intro x y
    rw [PMF.map_apply, tsum_fintype]
    refine (Finset.sum_congr rfl fun b _ ↦ ?_).trans
      (by rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ x)])
    by_cases hbx : b = x
    · subst hbx
      rw [ite_eq_left rfl]
      simp [μ]
    · have hne : (x, y) ≠ (b, f b) := fun h ↦ hbx (congrArg Prod.fst h).symm
      rw [ite_eq_right hne, ite_eq_right hbx]
  have hcond : ∀ (x : α) (y : β), condProbReal P x y = if y = f x then 1 else 0 := by
    intro x y
    have hPx_eq : P.map Prod.fst x = (Fintype.card α : ℝ≥0∞)⁻¹ := by
      rw [hfst]
      simp [μ]
    simp only [condProbReal, hP_val, hPx_eq]
    by_cases hy : y = f x
    · subst hy
      rw [ite_eq_left rfl, ite_eq_left rfl]
      simp
    · rw [ite_eq_right hy, ite_eq_right hy]
      simp
  have hsup_y : ∀ y : β, (⨆ x : α, condProbReal P x y) =
      if y ∈ Finset.univ.image f then 1 else 0 := by
    intro y
    simp_rw [hcond]
    by_cases hy : y ∈ Finset.univ.image f
    · rw [ite_eq_left hy]
      rcases Finset.mem_image.mp hy with ⟨x₀, _, hx₀⟩
      refine le_antisymm (ciSup_le fun x ↦ by split_ifs <;> norm_num) ?_
      have h1 : (1 : ℝ) = if y = f x₀ then 1 else 0 := (ite_eq_left hx₀.symm).symm
      nth_rw 1 [h1]
      exact le_ciSup (Set.Finite.bddAbove (Set.finite_range
        fun x : α ↦ if y = f x then (1 : ℝ) else 0)) x₀
    · rw [ite_eq_right hy]
      have h0 : ∀ x : α, (if y = f x then (1 : ℝ) else 0) = 0 := fun x ↦
        ite_eq_right fun h ↦ hy (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, h.symm⟩)
      simp [h0]
  have hsum : (∑ y : β, ⨆ x : α, condProbReal P x y) =
      (min (Fintype.card α) (Fintype.card β) : ℝ) := by
    simp_rw [hsup_y, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hf_card]
    simp
  refine ⟨P, hsupp, ?_⟩
  rw [stochasticMaximalLeakageBase_eq hb P]
  change Real.logb b (∑ y : β, ⨆ x : α, condProbReal P x y) =
    min (Real.logb b (Fintype.card α)) (Real.logb b (Fintype.card β))
  rw [hsum]
  rcases le_total (Fintype.card α) (Fintype.card β) with hle | hle
  · have hleR : (Fintype.card α : ℝ) ≤ Fintype.card β := Nat.cast_le.mpr hle
    rw [min_eq_left hleR, min_eq_left ((Real.logb_le_logb hb
      (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)).mpr hleR)]
  · have hleR : (Fintype.card β : ℝ) ≤ Fintype.card α := Nat.cast_le.mpr hle
    rw [min_eq_right hleR, min_eq_right ((Real.logb_le_logb hb
      (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)).mpr hleR)]

/-- **Stochastic channel supremum for base-$b$ stochastic maximal leakage** ($b > 1$):
$\sup_{P_{XY}} \widetilde{\mathcal{L}}_{\star, b}(P_{XY}) =
\min\{\log_b |\mathcal{X}|, \log_b |\mathcal{Y}|\}$ over all joint probability mass functions on
finite nonempty alphabets. -/
theorem sup_stochasticMaximalLeakageBase_eq {α β : Type*}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] {b : ℝ} (hb : 1 < b) :
    sSup { r : ℝ | ∃ P : PMF (α × β), r = stochasticMaximalLeakageBase b P } =
      min (Real.logb b (Fintype.card α)) (Real.logb b (Fintype.card β)) := by
  obtain ⟨P₀, _, hP₀⟩ := exists_fullSupport_stochasticMaximalLeakageBase_eq (α := α) (β := β) hb
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨stochasticMaximalLeakageBase b P₀, ⟨P₀, rfl⟩⟩ ?_
    rintro r ⟨P, rfl⟩
    exact stochasticMaximalLeakageBase_le_min_logb_card hb P
  · exact hP₀ ▸ le_csSup
      ⟨min (Real.logb b (Fintype.card α)) (Real.logb b (Fintype.card β)),
        fun _ ⟨P, h⟩ ↦ h ▸ stochasticMaximalLeakageBase_le_min_logb_card hb P⟩
      ⟨P₀, rfl⟩

/-- **Stochastic channel supremum for natural-logarithm stochastic maximal leakage**:
$\sup_{P_{XY}} \widetilde{\mathcal{L}}_\star(P_{XY}) =
\min\{\log |\mathcal{X}|, \log |\mathcal{Y}|\}$. -/
theorem sup_stochasticMaximalLeakage_eq {α β : Type*}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    sSup { r : ℝ | ∃ P : PMF (α × β), r = stochasticMaximalLeakage P } =
      min (Real.log (Fintype.card α)) (Real.log (Fintype.card β)) := by
  have h := sup_stochasticMaximalLeakageBase_eq (α := α) (β := β)
    (Real.one_lt_exp_iff.mpr zero_lt_one)
  simp_rw [stochasticMaximalLeakage_def]
  simpa [Real.logb, Real.log_exp] using h

/-- **Stochastic channel supremum restricted to full-support input distributions** ($b > 1$):
$\sup_{P_{XY} : \mathrm{supp}(P_X) = \mathcal{X}} \widetilde{\mathcal{L}}_{\star, b}(P_{XY}) =
\min\{\log_b |\mathcal{X}|, \log_b |\mathcal{Y}|\}$. -/
theorem sup_stochasticMaximalLeakageBase_fullSupport_eq {α β : Type*}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] {b : ℝ} (hb : 1 < b) :
    sSup { r : ℝ | ∃ P : PMF (α × β),
        (P.map Prod.fst).support = Set.univ ∧ r = stochasticMaximalLeakageBase b P } =
      min (Real.logb b (Fintype.card α)) (Real.logb b (Fintype.card β)) := by
  obtain ⟨P₀, hsupp₀, hP₀⟩ :=
    exists_fullSupport_stochasticMaximalLeakageBase_eq (α := α) (β := β) hb
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨stochasticMaximalLeakageBase b P₀, ⟨P₀, hsupp₀, rfl⟩⟩ ?_
    rintro r ⟨P, _, rfl⟩
    exact stochasticMaximalLeakageBase_le_min_logb_card hb P
  · exact hP₀ ▸ le_csSup
      ⟨min (Real.logb b (Fintype.card α)) (Real.logb b (Fintype.card β)),
        fun _ ⟨P, _, h⟩ ↦ h ▸ stochasticMaximalLeakageBase_le_min_logb_card hb P⟩
      ⟨P₀, hsupp₀, rfl⟩

/-- **Stochastic channel supremum restricted to full-support input distributions** (natural
logarithm). -/
theorem sup_stochasticMaximalLeakage_fullSupport_eq {α β : Type*}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    sSup { r : ℝ | ∃ P : PMF (α × β),
        (P.map Prod.fst).support = Set.univ ∧ r = stochasticMaximalLeakage P } =
      min (Real.log (Fintype.card α)) (Real.log (Fintype.card β)) := by
  have h := sup_stochasticMaximalLeakageBase_fullSupport_eq (α := α) (β := β)
    (Real.one_lt_exp_iff.mpr zero_lt_one)
  simp_rw [stochasticMaximalLeakage_def]
  simpa [Real.logb, Real.log_exp] using h

end ChannelSupremum

section UniformQuantizer

/-- Uniform scalar quantizer with step size $\delta$:
$\hat{c}_\delta(y) = \delta(\lfloor y / \delta \rfloor + 1/2)$. -/
def uniformQuantizer (δ y : ℝ) : ℝ :=
  δ * ((⌊y / δ⌋ : ℝ) + 1 / 2)

/-- Definitional unfolding of `uniformQuantizer`. -/
lemma uniformQuantizer_def (δ y : ℝ) :
    uniformQuantizer δ y = δ * ((⌊y / δ⌋ : ℝ) + 1 / 2) :=
  (rfl)

/-- At step size $0$, the uniform scalar quantizer vanishes identically. -/
@[simp, grind =]
lemma uniformQuantizer_zero_step (y : ℝ) : uniformQuantizer 0 y = 0 := by
  simp [uniformQuantizer_def]

/-- At input $0$, the uniform scalar quantizer evaluates to $\delta / 2$. -/
@[simp]
lemma uniformQuantizer_zero (δ : ℝ) : uniformQuantizer δ 0 = δ / 2 := by
  rw [uniformQuantizer_def]
  simp
  ring

/-- **Pointwise distortion bound** for the uniform scalar quantizer ($\delta > 0$):
$|y - \hat{c}_\delta(y)| \le \delta / 2$ for every $y \in \mathbb{R}$. -/
theorem abs_sub_uniformQuantizer_le {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    |y - uniformQuantizer δ y| ≤ δ / 2 := by
  rw [uniformQuantizer_def]
  have h1 : (⌊y / δ⌋ : ℝ) ≤ y / δ := Int.floor_le (y / δ)
  have h2 : y / δ < (⌊y / δ⌋ : ℝ) + 1 := Int.lt_floor_add_one (y / δ)
  have hlo : -(δ / 2) ≤ y - δ * ((⌊y / δ⌋ : ℝ) + 1 / 2) := by
    have hmul : δ * (⌊y / δ⌋ : ℝ) ≤ δ * (y / δ) := mul_le_mul_of_nonneg_left h1 hδ.le
    rw [mul_div_cancel₀ y hδ.ne'] at hmul
    linarith
  have hhi : y - δ * ((⌊y / δ⌋ : ℝ) + 1 / 2) ≤ δ / 2 := by
    have hmul : δ * (y / δ) < δ * ((⌊y / δ⌋ : ℝ) + 1) := mul_lt_mul_of_pos_left h2 hδ
    rw [mul_div_cancel₀ y hδ.ne'] at hmul
    linarith
  exact abs_le.mpr ⟨hlo, hhi⟩

/-- **Worst-case distortion bound** over the finite nonempty range of a real-valued uncertain
variable $Y : \Omega \to \mathbb{R}$ ($\delta > 0$):
$\max_{y \in \llbracket Y \rrbracket} |y - \hat{c}_\delta(y)| \le \delta / 2$. -/
theorem sup_abs_sub_uniformQuantizer_le {Ω : Type*} [Nonempty Ω] {δ : ℝ} (hδ : 0 < δ)
    (Y : Ω → ℝ) (hY : (marginalRange Y).Finite) :
    (marginalFinset Y hY).sup' (marginalFinset_nonempty Y hY)
      (fun y ↦ |y - uniformQuantizer δ y|) ≤ δ / 2 :=
  Finset.sup'_le (marginalFinset_nonempty Y hY) _ fun y _ ↦
    abs_sub_uniformQuantizer_le hδ y

/-- For any uncertain variables $X : \Omega \to \alpha$ and $Y : \Omega \to \mathbb{R}$,
quantizing $Y$ produces an uncertain Markov chain $X - Y - (\hat{c}_\delta \circ Y)$. -/
theorem uncertainMarkov_uniformQuantizer {Ω α : Type*} (δ : ℝ) (X : Ω → α) (Y : Ω → ℝ) :
    UncertainMarkov X Y (uniformQuantizer δ ∘ Y) :=
  (uncertainMarkov_symm (uniformQuantizer δ ∘ Y) Y X).mp
    (uncertainMarkov_of_comp_left (uniformQuantizer δ) Y X)

/-- **Maximal-leakage monotonicity under uniform scalar quantization** ($b > 1$):
$\mathcal{L}_{\star, b}(X \to \hat{c}_\delta \circ Y) \le \mathcal{L}_{\star, b}(X \to Y)$. -/
theorem maximalGuessingLeakageBase_uniformQuantizer_le {Ω α : Type*} [Nonempty Ω]
    {b : ℝ} (hb : 1 < b) (δ : ℝ) (X : Ω → α) (Y : Ω → ℝ)
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    maximalGuessingLeakageBase b X (uniformQuantizer δ ∘ Y)
      hX (marginalRange_finite_comp (uniformQuantizer δ) hY) ≤
      maximalGuessingLeakageBase b X Y hX hY :=
  maximalGuessingLeakageBase_dpi hb X Y (uniformQuantizer δ ∘ Y)
    hX hY (marginalRange_finite_comp (uniformQuantizer δ) hY)
    (uncertainMarkov_uniformQuantizer δ X Y)

/-- **Maximal-leakage monotonicity under uniform scalar quantization** (natural logarithm):
$\mathcal{L}_\star(X \to \hat{c}_\delta \circ Y) \le \mathcal{L}_\star(X \to Y)$. -/
theorem maximalGuessingLeakage_uniformQuantizer_le {Ω α : Type*} [Nonempty Ω]
    (δ : ℝ) (X : Ω → α) (Y : Ω → ℝ)
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    maximalGuessingLeakage X (uniformQuantizer δ ∘ Y)
      hX (marginalRange_finite_comp (uniformQuantizer δ) hY) ≤
      maximalGuessingLeakage X Y hX hY :=
  maximalGuessingLeakage_dpi X Y (uniformQuantizer δ ∘ Y)
    hX hY (marginalRange_finite_comp (uniformQuantizer δ) hY)
    (uncertainMarkov_uniformQuantizer δ X Y)

/-- **Nested step-size factorization**: for any $m : \mathbb{N}$ and $\delta : \mathbb{R}$,
$\hat{c}_{m\delta} \circ \hat{c}_\delta = \hat{c}_{m\delta}$. -/
@[simp]
theorem uniformQuantizer_mul_nat_eq_comp (m : ℕ) (δ : ℝ) :
    uniformQuantizer ((m : ℝ) * δ) ∘ uniformQuantizer δ = uniformQuantizer ((m : ℝ) * δ) := by
  ext y
  dsimp [Function.comp_apply]
  by_cases hm : m = 0
  · subst hm
    simp
  by_cases hδ : δ = 0
  · subst hδ
    simp
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hm_int_pos : (0 : ℤ) < m := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hm)
  set k : ℤ := ⌊y / δ⌋
  set q : ℤ := k / (m : ℤ)
  set r : ℤ := k % (m : ℤ)
  have hk_eq : k = (m : ℤ) * q + r := (Int.mul_ediv_add_emod k m).symm
  have hr_nn : 0 ≤ r := Int.emod_nonneg k (Int.natCast_ne_zero.mpr hm)
  have hr_lt : r < m := Int.emod_lt_of_pos k hm_int_pos
  have hr_le : r ≤ (m : ℤ) - 1 := by omega
  have hk_real : (k : ℝ) = (q : ℝ) * m + r := by
    have h := congrArg (Int.cast (R := ℝ)) hk_eq
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at h
    linarith
  have hr_nnR : (0 : ℝ) ≤ r := by exact_mod_cast hr_nn
  have hr_leR : (r : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast hr_le
  have hfloor1 : ⌊uniformQuantizer δ y / ((m : ℝ) * δ)⌋ = q := by
    have hdiv : uniformQuantizer δ y / ((m : ℝ) * δ) = ((k : ℝ) + 1 / 2) / m := by
      rw [uniformQuantizer_def]
      dsimp [k]
      field_simp [hδ, hm_pos.ne']
    rw [hdiv, Int.floor_eq_iff]
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hm_pos, hk_real]
      linarith
    · rw [div_lt_iff₀ hm_pos, hk_real]
      linarith
  have hfloor2 : ⌊y / ((m : ℝ) * δ)⌋ = q := by
    have hdiv : y / ((m : ℝ) * δ) = (y / δ) / m := by
      field_simp [hδ, hm_pos.ne']
    rw [hdiv, Int.floor_eq_iff]
    have hk1 : (k : ℝ) ≤ y / δ := Int.floor_le (y / δ)
    have hk2 : y / δ < (k : ℝ) + 1 := Int.lt_floor_add_one (y / δ)
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hm_pos]
      nlinarith
    · rw [div_lt_iff₀ hm_pos]
      nlinarith
  change uniformQuantizer ((m : ℝ) * δ) (uniformQuantizer δ y) =
    uniformQuantizer ((m : ℝ) * δ) y
  nth_rw 1 [uniformQuantizer_def]
  nth_rw 2 [uniformQuantizer_def]
  rw [hfloor1, hfloor2]

/-- **Coarse-to-fine maximal-leakage monotonicity** ($b > 1$): for any integer multiple
$\delta' = m \delta$ ($m : \mathbb{N}$),
$\mathcal{L}_{\star, b}(X \to \hat{c}_{m\delta} \circ Y) \le
\mathcal{L}_{\star, b}(X \to \hat{c}_\delta \circ Y)$. -/
theorem maximalGuessingLeakageBase_uniformQuantizer_mul_le {Ω α : Type*} [Nonempty Ω]
    {b : ℝ} (hb : 1 < b) (m : ℕ) (δ : ℝ) (X : Ω → α) (Y : Ω → ℝ)
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    maximalGuessingLeakageBase b X (uniformQuantizer ((m : ℝ) * δ) ∘ Y)
      hX (marginalRange_finite_comp (uniformQuantizer ((m : ℝ) * δ)) hY) ≤
      maximalGuessingLeakageBase b X (uniformQuantizer δ ∘ Y)
        hX (marginalRange_finite_comp (uniformQuantizer δ) hY) := by
  have hcomp : uniformQuantizer ((m : ℝ) * δ) ∘ Y =
      uniformQuantizer ((m : ℝ) * δ) ∘ (uniformQuantizer δ ∘ Y) := by
    rw [← Function.comp_assoc, uniformQuantizer_mul_nat_eq_comp]
  have hle := maximalGuessingLeakageBase_uniformQuantizer_le hb ((m : ℝ) * δ) X
    (uniformQuantizer δ ∘ Y) hX (marginalRange_finite_comp (uniformQuantizer δ) hY)
  convert hle using 2

/-- **Coarse-to-fine maximal-leakage monotonicity** (natural logarithm): for any integer multiple
$\delta' = m \delta$ ($m : \mathbb{N}$),
$\mathcal{L}_\star(X \to \hat{c}_{m\delta} \circ Y) \le
\mathcal{L}_\star(X \to \hat{c}_\delta \circ Y)$. -/
theorem maximalGuessingLeakage_uniformQuantizer_mul_le {Ω α : Type*} [Nonempty Ω]
    (m : ℕ) (δ : ℝ) (X : Ω → α) (Y : Ω → ℝ)
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    maximalGuessingLeakage X (uniformQuantizer ((m : ℝ) * δ) ∘ Y)
      hX (marginalRange_finite_comp (uniformQuantizer ((m : ℝ) * δ)) hY) ≤
      maximalGuessingLeakage X (uniformQuantizer δ ∘ Y)
        hX (marginalRange_finite_comp (uniformQuantizer δ) hY) := by
  rw [maximalGuessingLeakage_def, maximalGuessingLeakage_def]
  exact maximalGuessingLeakageBase_uniformQuantizer_mul_le
    (Real.one_lt_exp_iff.mpr zero_lt_one) m δ X Y hX hY

end UniformQuantizer

section NonVacuityWitnesses

/-- Non-vacuity benchmark: the asymmetric binary Z-channel on `Bool × Bool` with $P(1, 1) = 1/2$,
$P(0, 1) = P(0, 0) = 1/4$, and $P(1, 0) = 0$ has stochastic maximal leakage $\log(3/2) > 0$,
matching Sibson mutual information $I_\infty(\mu_X, \kappa) = \log(3/2)$. -/
theorem exists_zChannel_stochasticMaximalLeakage_and_sibson :
    ∃ P : PMF (Bool × Bool), 0 < stochasticMaximalLeakage P ∧
      sibsonMutualInfo ⊤ (P.map Prod.fst).toMeasure (condKernel P) =
        ENNReal.ofReal (Real.log (3 / 2)) := by
  let raw : Bool × Bool → ℝ≥0
    | (true, true) => 1 / 2
    | (false, true) => 1 / 4
    | (false, false) => 1 / 4
    | (true, false) => 0
  have hsum : ∑ t : Bool × Bool, (raw t : ℝ≥0∞) = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ← ENNReal.coe_add]
    rw [← ENNReal.coe_one]
    congr 1
    simp only [raw]
    norm_num
  let P : PMF (Bool × Bool) := PMF.ofFintype (fun t ↦ (raw t : ℝ≥0∞)) hsum
  have ciSup_bool : ∀ f : Bool → ℝ, (⨆ x : Bool, f x) = max (f true) (f false) := fun f ↦
    le_antisymm (ciSup_le fun x ↦ by cases x <;> simp)
      (max_le (le_ciSup (Set.Finite.bddAbove (Set.finite_range f)) true)
        (le_ciSup (Set.Finite.bddAbove (Set.finite_range f)) false))
  have hfst : ∀ x : Bool, P.map Prod.fst x = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := fun x ↦ by
    rw [PMF.map_fst_apply_fintype, Fintype.sum_bool]
    simp only [P, PMF.ofFintype_apply, ← ENNReal.coe_add]
    congr 1
    cases x
    · simp [raw]
      norm_num
    · simp [raw]
  have hne : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simp
  have hL : stochasticMaximalLeakage P = Real.log (3 / 2) := by
    rw [stochasticMaximalLeakage_eq, Fintype.sum_bool, ciSup_bool, ciSup_bool,
      hfst true, hfst false]
    simp only [P, PMF.ofFintype_apply, hne, ↓reduceIte, ENNReal.coe_toReal, raw]
    norm_num
  refine ⟨P, hL ▸ Real.log_pos (by norm_num), ?_⟩
  rw [sibsonMutualInfo_top_eq_stochasticMaximalLeakage, hL]

end NonVacuityWitnesses

end PaperLib.InformationTheory
