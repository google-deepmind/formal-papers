module

public import PaperLib.InformationTheory.DifferentialPrivacy.GaussianDifferentialPrivacy.Defs
public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.InformationTheory.Renyi.DataProcessing

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PaperLib.InformationTheory.DifferentialPrivacy.RenyiMoments

/-!
# Rényi Differential Privacy, Composition, and the Moments Accountant

This module develops one-sided measure-theoretic $(\varepsilon, \delta)$-differential privacy for
general mechanisms $M : D \to \mathrm{Measure}\,X$, $(\alpha, \gamma)$-Rényi differential privacy
(RDP, factored onto `PaperLib.InformationTheory.IsRelRenyiDP`), sequential non-adaptive composition
across finite products, and the moments accountant conversion from RDP of order $\alpha > 1$ to
$(\varepsilon, \delta)$-differential privacy (delegated to
`InformationTheory.measureReal_le_exp_add_div_of_renyiDiv_le`).

## Main declarations

- `InformationTheory.IsMechanismApproxDP`, `InformationTheory.bestApproxDP`:
  one-sided $(\varepsilon, \delta)$-approximate differential privacy and optimal
  $\varepsilon_M(\delta)$ for measure-valued mechanisms $M : D \to \mathrm{Measure}\,X$ under an
  adjacency relation (bridged to `InformationTheory.IsRelApproxDP` under symmetric adjacency).
- `InformationTheory.IsMechanismRenyiDP`, `InformationTheory.bestRenyiDP`:
  $(\alpha, \gamma)$-Rényi differential privacy (factored onto
  `PaperLib.InformationTheory.IsRelRenyiDP`) and optimal RDP bound $\gamma_M(\alpha)$ via
  extended-order Rényi divergence `InformationTheory.renyiDiv`.
- `InformationTheory.IsMechanismRenyiDP.prod`, `InformationTheory.bestRenyiDP_prod_le`,
  `InformationTheory.IsMechanismRenyiDP.pi`, `InformationTheory.bestRenyiDP_pi_le`:
  additivity of RDP under two-mechanism and $N$-fold independent product composition.
- `InformationTheory.isApproxDP_measure_of_renyiDiv_le`,
  `InformationTheory.IsMechanismRenyiDP.isMechanismApproxDP`,
  `InformationTheory.IsMechanismRenyiDP.isApproxIndistinguishable`,
  `InformationTheory.bestApproxDP_le_renyiDP`, `InformationTheory.bestApproxDP_le_iInf_renyiDP`:
  the moments accountant translation $\varepsilon_M(\delta) \le \inf_{\alpha > 1}
  (\gamma_M(\alpha) + \frac{\log(1/\delta)}{\alpha - 1})$.
- `InformationTheory.exists_isMechanismRenyiDP_bool`,
  `InformationTheory.not_isMechanismRenyiDP_dirac_bool`:
  non-degenerate positive ($\log(7/3)$) and negative witnesses on `Bool`.

## References

* Atefeh Gilani, Juan Felipe Gomez, Shahab Asoodeh, Flavio P. Calmon, Oliver Kosut, et al.,
  *Optimizing Noise Distributions for Differential Privacy*, arXiv:2504.14730 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace InformationTheory

section Definitions

variable {D X : Type*} [MeasurableSpace X]

/-- A measure-valued mechanism $M : D \to \mathrm{Measure}\,X$ is $(\varepsilon, \delta)$-DP
with respect to an adjacency relation $\mathrm{Adj}$ on $D$ if for all $d, d' \in D$ with
$\mathrm{Adj}(d, d')$ and every measurable set $A \subseteq X$,
$M(d)(A) \le e^\varepsilon M(d')(A) + \delta$. -/
def IsMechanismApproxDP (Adj : D → D → Prop) (M : D → Measure X) (ε δ : ℝ) : Prop :=
  ∀ ⦃d d' : D⦄, Adj d d' → ∀ A : Set X, MeasurableSet A →
    (M d).real A ≤ Real.exp ε * (M d').real A + δ

/-- Unfolding formula for `InformationTheory.IsMechanismApproxDP`. -/
lemma isMechanismApproxDP_def (Adj : D → D → Prop) (M : D → Measure X) (ε δ : ℝ) :
    IsMechanismApproxDP Adj M ε δ =
      (∀ ⦃d d' : D⦄, Adj d d' → ∀ A : Set X, MeasurableSet A →
        (M d).real A ≤ Real.exp ε * (M d').real A + δ) := by
  rfl

/-- Characterization of `InformationTheory.IsMechanismApproxDP`. -/
@[simp, grind =]
lemma isMechanismApproxDP_iff {Adj : D → D → Prop} {M : D → Measure X} {ε δ : ℝ} :
    IsMechanismApproxDP Adj M ε δ ↔
      ∀ ⦃d d' : D⦄, Adj d d' → ∀ A : Set X, MeasurableSet A →
        (M d).real A ≤ Real.exp ε * (M d').real A + δ :=
  Iff.rfl

/-- Monotonicity of `InformationTheory.IsMechanismApproxDP` in $\varepsilon$ and $\delta$. -/
lemma IsMechanismApproxDP.mono {Adj : D → D → Prop} {M : D → Measure X} {ε₁ ε₂ δ₁ δ₂ : ℝ}
    (h : IsMechanismApproxDP Adj M ε₁ δ₁) (hε : ε₁ ≤ ε₂) (hδ : δ₁ ≤ δ₂) :
    IsMechanismApproxDP Adj M ε₂ δ₂ := by
  intro d d' hdd' A hA
  calc
    (M d).real A ≤ Real.exp ε₁ * (M d').real A + δ₁ := h hdd' A hA
    _ ≤ Real.exp ε₂ * (M d').real A + δ₂ := by gcongr

/-- For a symmetric adjacency relation and finite-measure outputs, `IsMechanismApproxDP` is
equivalent to pairwise `IsApproxIndistinguishable`. -/
lemma isMechanismApproxDP_iff_isApproxIndistinguishable {Adj : D → D → Prop}
    (hSymm : ∀ ⦃d d' : D⦄, Adj d d' → Adj d' d)
    {M : D → Measure X} [∀ d, IsFiniteMeasure (M d)] {ε δ : ℝ} :
    IsMechanismApproxDP Adj M ε δ ↔
      ∀ ⦃d d' : D⦄, Adj d d' → IsApproxIndistinguishable ε δ (M d) (M d') :=
  (isRelApproxDP_iff_forall_measurableSet hSymm M ε δ).symm

/-- The optimal privacy parameter $\varepsilon_M(\delta) = \inf\{\varepsilon \in \mathbb{R} \mid
M \text{ is } (\varepsilon, \delta)\text{-DP}\}$. -/
noncomputable def bestApproxDP (Adj : D → D → Prop) (M : D → Measure X) (δ : ℝ) : ℝ :=
  sInf {ε : ℝ | IsMechanismApproxDP Adj M ε δ}

/-- Unfolding formula for `InformationTheory.bestApproxDP`. -/
lemma bestApproxDP_def (Adj : D → D → Prop) (M : D → Measure X) (δ : ℝ) :
    bestApproxDP Adj M δ = sInf {ε : ℝ | IsMechanismApproxDP Adj M ε δ} := by
  rfl

/-- If `IsMechanismApproxDP Adj M ε δ` holds and the feasible $\varepsilon$-set is bounded below,
then `bestApproxDP Adj M δ ≤ ε`. -/
lemma bestApproxDP_le {Adj : D → D → Prop} {M : D → Measure X} {ε δ : ℝ}
    (hBdd : BddBelow {ε' : ℝ | IsMechanismApproxDP Adj M ε' δ})
    (h : IsMechanismApproxDP Adj M ε δ) :
    bestApproxDP Adj M δ ≤ ε :=
  csInf_le hBdd h

/-- For $\delta < 1$ and any adjacent pair of probability measures, the set of valid $\varepsilon$
parameters is bounded below by $\log(1 - \delta)$. -/
lemma bddBelow_isMechanismApproxDP {Adj : D → D → Prop} {M : D → Measure X}
    [∀ d, IsProbabilityMeasure (M d)] {d₀ d₁ : D} (hadj : Adj d₀ d₁) {δ : ℝ} (hδ : δ < 1) :
    BddBelow {ε : ℝ | IsMechanismApproxDP Adj M ε δ} := by
  refine ⟨Real.log (1 - δ), fun ε hε ↦ ?_⟩
  have h1 : (M d₀).real univ ≤ Real.exp ε * (M d₁).real univ + δ :=
    hε hadj univ MeasurableSet.univ
  simp only [probReal_univ, mul_one] at h1
  have hpos : 0 < 1 - δ := sub_pos.mpr hδ
  rw [Real.log_le_iff_le_exp hpos]
  linarith

/-- A mechanism $M : D \to \mathrm{Measure}\,X$ is $(\alpha, \gamma)$-Rényi differentially
private (RDP) with respect to $\mathrm{Adj}$ if $D_\alpha(M(d) \Vert M(d')) \le \gamma$ for all
$d, d' \in D$ with $\mathrm{Adj}(d, d')$. -/
@[expose] def IsMechanismRenyiDP (Adj : D → D → Prop) (M : D → Measure X) (α : ℝ) (γ : ℝ≥0∞) :
    Prop :=
  PaperLib.InformationTheory.IsRelRenyiDP Adj (ENNReal.ofReal α) γ M

/-- Unfolding formula for `InformationTheory.IsMechanismRenyiDP`. -/
lemma isMechanismRenyiDP_def (Adj : D → D → Prop) (M : D → Measure X) (α : ℝ) (γ : ℝ≥0∞) :
    IsMechanismRenyiDP Adj M α γ =
      (∀ ⦃d d' : D⦄, Adj d d' → renyiDiv (ENNReal.ofReal α) (M d) (M d') ≤ γ) := by
  rfl

/-- Characterization of `InformationTheory.IsMechanismRenyiDP`. -/
@[simp, grind =]
lemma isMechanismRenyiDP_iff {Adj : D → D → Prop} {M : D → Measure X} {α : ℝ} {γ : ℝ≥0∞} :
    IsMechanismRenyiDP Adj M α γ ↔
      ∀ ⦃d d' : D⦄, Adj d d' → renyiDiv (ENNReal.ofReal α) (M d) (M d') ≤ γ :=
  Iff.rfl

/-- Monotonicity of `InformationTheory.IsMechanismRenyiDP` in $\gamma$. -/
lemma IsMechanismRenyiDP.mono {Adj : D → D → Prop} {M : D → Measure X} {α : ℝ} {γ₁ γ₂ : ℝ≥0∞}
    (h : IsMechanismRenyiDP Adj M α γ₁) (hγ : γ₁ ≤ γ₂) : IsMechanismRenyiDP Adj M α γ₂ :=
  PaperLib.InformationTheory.IsRelRenyiDP.mono h hγ

/-- The optimal extended-real Rényi divergence bound
$\gamma_M(\alpha) = \sup_{d \sim d'} D_\alpha(M(d) \Vert M(d'))$ of $M$ at order $\alpha$. -/
noncomputable def bestRenyiDP (Adj : D → D → Prop) (M : D → Measure X) (α : ℝ) : ℝ≥0∞ :=
  ⨆ (d : D) (d' : D) (_ : Adj d d'), renyiDiv (ENNReal.ofReal α) (M d) (M d')

/-- Unfolding formula for `InformationTheory.bestRenyiDP`. -/
lemma bestRenyiDP_def (Adj : D → D → Prop) (M : D → Measure X) (α : ℝ) :
    bestRenyiDP Adj M α =
      ⨆ (d : D) (d' : D) (_ : Adj d d'), renyiDiv (ENNReal.ofReal α) (M d) (M d') := by
  rfl

/-- Characterization `bestRenyiDP Adj M α ≤ γ ↔ IsMechanismRenyiDP Adj M α γ`. -/
@[simp, grind =]
lemma bestRenyiDP_le_iff {Adj : D → D → Prop} {M : D → Measure X} {α : ℝ} {γ : ℝ≥0∞} :
    bestRenyiDP Adj M α ≤ γ ↔ IsMechanismRenyiDP Adj M α γ := by
  simp only [bestRenyiDP_def, iSup_le_iff, isMechanismRenyiDP_iff]

/-- Every mechanism satisfies $(\alpha, \gamma_M(\alpha))$-RDP. -/
lemma isMechanismRenyiDP_bestRenyiDP (Adj : D → D → Prop) (M : D → Measure X) (α : ℝ) :
    IsMechanismRenyiDP Adj M α (bestRenyiDP Adj M α) :=
  bestRenyiDP_le_iff.mp le_rfl

/-- Pointwise bound $D_\alpha(M(d) \Vert M(d')) \le \gamma_M(\alpha)$ for adjacent $d, d'$. -/
lemma renyiDiv_le_bestRenyiDP {Adj : D → D → Prop} (M : D → Measure X) (α : ℝ)
    {d d' : D} (hdd' : Adj d d') :
    renyiDiv (ENNReal.ofReal α) (M d) (M d') ≤ bestRenyiDP Adj M α :=
  isMechanismRenyiDP_bestRenyiDP Adj M α hdd'

end Definitions

section Composition

variable {D X₁ X₂ X : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace X]

/-- **Sequential (non-adaptive) composition of RDP**: if $M_1$ is $(\alpha, \gamma_1)$-RDP and
$M_2$ is $(\alpha, \gamma_2)$-RDP, then their independent product $d \mapsto M_1(d) \otimes M_2(d)$
is $(\alpha, \gamma_1 + \gamma_2)$-RDP. -/
theorem IsMechanismRenyiDP.prod {Adj : D → D → Prop} {M₁ : D → Measure X₁} {M₂ : D → Measure X₂}
    [∀ d, IsProbabilityMeasure (M₁ d)] [∀ d, IsProbabilityMeasure (M₂ d)]
    {α : ℝ} {γ₁ γ₂ : ℝ≥0∞} (h₁ : IsMechanismRenyiDP Adj M₁ α γ₁)
    (h₂ : IsMechanismRenyiDP Adj M₂ α γ₂) :
    IsMechanismRenyiDP Adj (fun d ↦ (M₁ d).prod (M₂ d)) α (γ₁ + γ₂) := by
  intro d d' hdd'
  rw [renyiDiv_prod]
  exact add_le_add (h₁ hdd') (h₂ hdd')

/-- **Subadditivity of optimal RDP under product composition**:
$\gamma_{M_1 \otimes M_2}(\alpha) \le \gamma_{M_1}(\alpha) + \gamma_{M_2}(\alpha)$. -/
theorem bestRenyiDP_prod_le (Adj : D → D → Prop) (M₁ : D → Measure X₁) (M₂ : D → Measure X₂)
    [∀ d, IsProbabilityMeasure (M₁ d)] [∀ d, IsProbabilityMeasure (M₂ d)] (α : ℝ) :
    bestRenyiDP Adj (fun d ↦ (M₁ d).prod (M₂ d)) α ≤
      bestRenyiDP Adj M₁ α + bestRenyiDP Adj M₂ α :=
  bestRenyiDP_le_iff.mpr
    ((isMechanismRenyiDP_bestRenyiDP Adj M₁ α).prod (isMechanismRenyiDP_bestRenyiDP Adj M₂ α))

/-- **$n$-fold independent composition of RDP**: if $M$ is $(\alpha, \gamma)$-RDP, then its
$n$-fold independent product $d \mapsto M(d)^{\otimes n}$ is $(\alpha, n \gamma)$-RDP. -/
theorem IsMechanismRenyiDP.pi {Adj : D → D → Prop} {M : D → Measure X}
    [∀ d, IsProbabilityMeasure (M d)]
    {α : ℝ} {γ : ℝ≥0∞} (h : IsMechanismRenyiDP Adj M α γ) (n : ℕ) :
    IsMechanismRenyiDP Adj (fun d ↦ Measure.pi fun _ : Fin n ↦ M d) α ((n : ℝ≥0∞) * γ) := by
  induction n with
  | zero =>
    intro d d' _
    dsimp only
    rw [Nat.cast_zero, zero_mul, nonpos_iff_eq_zero,
      Subsingleton.elim (fun _ : Fin 0 ↦ M d') (fun _ : Fin 0 ↦ M d)]
    exact renyiDiv_self (ENNReal.ofReal α) (Measure.pi fun _ : Fin 0 ↦ M d)
  | succ k ih =>
    intro d d' hdd'
    have hmap : ∀ d₀ : D,
        (Measure.pi fun _ : Fin (k + 1) ↦ M d₀) =
          ((M d₀).prod (Measure.pi fun _ : Fin k ↦ M d₀)).map
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ X) 0).symm :=
      fun d₀ ↦ (MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (k + 1) ↦ M d₀) 0).symm.map_eq.symm
    change renyiDiv (ENNReal.ofReal α) (Measure.pi fun _ : Fin (k + 1) ↦ M d)
        (Measure.pi fun _ : Fin (k + 1) ↦ M d') ≤ ((k + 1 : ℕ) : ℝ≥0∞) * γ
    rw [hmap d, hmap d', renyiDiv_map_measurableEquiv, renyiDiv_prod]
    push_cast
    rw [add_mul, one_mul, add_comm ((k : ℝ≥0∞) * γ) γ]
    have h1 : renyiDiv (ENNReal.ofReal α) (M d) (M d') ≤ γ := h hdd'
    have h2 : renyiDiv (ENNReal.ofReal α) (Measure.pi fun _ : Fin k ↦ M d)
        (Measure.pi fun _ : Fin k ↦ M d') ≤ (k : ℝ≥0∞) * γ := ih hdd'
    exact add_le_add h1 h2

/-- **Submultiplicativity of optimal RDP under $n$-fold composition**:
$\gamma_{M^{\otimes n}}(\alpha) \le n \, \gamma_M(\alpha)$. -/
theorem bestRenyiDP_pi_le (Adj : D → D → Prop) (M : D → Measure X)
    [∀ d, IsProbabilityMeasure (M d)] (α : ℝ) (n : ℕ) :
    bestRenyiDP Adj (fun d ↦ Measure.pi fun _ : Fin n ↦ M d) α ≤
      (n : ℝ≥0∞) * bestRenyiDP Adj M α :=
  bestRenyiDP_le_iff.mpr ((isMechanismRenyiDP_bestRenyiDP Adj M α).pi n)

end Composition

section MomentsAccountant

variable {D X : Type*} [MeasurableSpace X]

/-- **Measure-level moments accountant conversion**: if probability measures $P, Q$ satisfy
$D_\alpha(P \Vert Q) \le \gamma$ for some $\alpha > 1$ and $\gamma \ge 0$, then for any
$\delta > 0$ and set $A$,
$P(A) \le \exp\bigl(\gamma + \frac{\log(1/\delta)}{\alpha - 1}\bigr) Q(A) + \delta$. -/
theorem isApproxDP_measure_of_renyiDiv_le {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {α γ δ : ℝ}
    (hα : 1 < α) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hdiv : renyiDiv (ENNReal.ofReal α) P Q ≤ ENNReal.ofReal γ)
    (A : Set X) :
    P.real A ≤ Real.exp (γ + Real.log (1 / δ) / (α - 1)) * Q.real A + δ :=
  measureReal_le_exp_add_div_of_renyiDiv_le hα hγ hδ hdiv A

/-- **Moments accountant conversion for $(\alpha, \gamma)$-RDP mechanisms**: if $M$ is
$(\alpha, \gamma)$-RDP for some $\alpha > 1$ and $\gamma \ge 0$, then for any $\delta > 0$, $M$ is
$\bigl(\gamma + \frac{\log(1/\delta)}{\alpha - 1}, \delta\bigr)$-DP. -/
theorem IsMechanismRenyiDP.isMechanismApproxDP {Adj : D → D → Prop} {M : D → Measure X}
    [∀ d, IsProbabilityMeasure (M d)] {α γ δ : ℝ} (hα : 1 < α) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (h : IsMechanismRenyiDP Adj M α (ENNReal.ofReal γ)) :
    IsMechanismApproxDP Adj M (γ + Real.log (1 / δ) / (α - 1)) δ :=
  fun _ _ hdd' A _ ↦ isApproxDP_measure_of_renyiDiv_le hα hγ hδ (h hdd') A

/-- **Moments accountant conversion to pairwise `IsApproxIndistinguishable`**: under symmetric
adjacency, $(\alpha, \gamma)$-RDP with $\gamma \ge 0$ implies pairwise
$\bigl(\gamma + \frac{\log(1/\delta)}{\alpha - 1}, \delta\bigr)$-indistinguishability. -/
theorem IsMechanismRenyiDP.isApproxIndistinguishable {Adj : D → D → Prop}
    (hSymm : ∀ ⦃d d' : D⦄, Adj d d' → Adj d' d)
    {M : D → Measure X} [∀ d, IsProbabilityMeasure (M d)] {α γ δ : ℝ}
    (hα : 1 < α) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (h : IsMechanismRenyiDP Adj M α (ENNReal.ofReal γ)) :
    ∀ ⦃d d' : D⦄, Adj d d' →
      IsApproxIndistinguishable (γ + Real.log (1 / δ) / (α - 1)) δ (M d) (M d') :=
  (isMechanismApproxDP_iff_isApproxIndistinguishable hSymm).mp
    (h.isMechanismApproxDP hα hγ hδ)

/-- **Moments accountant upper bound at a fixed order $\alpha > 1$**: when
$\gamma_M(\alpha) < \infty$ and $\delta \in (0, 1)$,
$\varepsilon_M(\delta) \le \gamma_M(\alpha) + \frac{\log(1/\delta)}{\alpha - 1}$. -/
theorem bestApproxDP_le_renyiDP {Adj : D → D → Prop} {M : D → Measure X}
    [∀ d, IsProbabilityMeasure (M d)] {d₀ d₁ : D} (hadj : Adj d₀ d₁)
    {α δ : ℝ} (hα : 1 < α) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hfin : bestRenyiDP Adj M α ≠ ∞) :
    bestApproxDP Adj M δ ≤ (bestRenyiDP Adj M α).toReal + Real.log (1 / δ) / (α - 1) := by
  have hR : IsMechanismRenyiDP Adj M α (ENNReal.ofReal (bestRenyiDP Adj M α).toReal) := by
    rw [ENNReal.ofReal_toReal hfin]
    exact isMechanismRenyiDP_bestRenyiDP Adj M α
  exact bestApproxDP_le (bddBelow_isMechanismApproxDP hadj hδ1)
    (hR.isMechanismApproxDP hα ENNReal.toReal_nonneg hδ0)

/-- **Moments accountant infimum bound over $\alpha > 1$**: for a mechanism with finite RDP across
orders $\alpha > 1$ and $\delta \in (0, 1)$,
$\varepsilon_M(\delta) \le \inf_{\alpha > 1} \bigl(\gamma_M(\alpha) +
\frac{\log(1/\delta)}{\alpha - 1}\bigr)$. -/
theorem bestApproxDP_le_iInf_renyiDP {Adj : D → D → Prop} {M : D → Measure X}
    [∀ d, IsProbabilityMeasure (M d)] {d₀ d₁ : D} (hadj : Adj d₀ d₁)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hfin : ∀ α : {a : ℝ // 1 < a}, bestRenyiDP Adj M α.val ≠ ∞) :
    bestApproxDP Adj M δ ≤
      ⨅ α : {a : ℝ // 1 < a},
        ((bestRenyiDP Adj M α.val).toReal + Real.log (1 / δ) / (α.val - 1)) :=
  le_ciInf fun α ↦ bestApproxDP_le_renyiDP hadj α.property hδ0 hδ1 (hfin α)

end MomentsAccountant

section Witnesses

/-- Positive non-tautology witness: on `Bool`, the symmetric randomized response mechanism with
bias $3/4$ satisfies $(2, \log(7/3))$-RDP. -/
lemma exists_isMechanismRenyiDP_bool :
    ∃ M : Bool → Measure Bool, (∀ b, IsProbabilityMeasure (M b)) ∧
      IsMechanismRenyiDP (· ≠ ·) M 2 (ENNReal.ofReal (Real.log (7 / 3))) := by
  let pTrue : Measure Bool :=
    ENNReal.ofReal (3 / 4) • Measure.dirac true + ENNReal.ofReal (1 / 4) • Measure.dirac false
  let pFalse : Measure Bool :=
    ENNReal.ofReal (1 / 4) • Measure.dirac true + ENNReal.ofReal (3 / 4) • Measure.dirac false
  let M : Bool → Measure Bool := fun b ↦ if b then pTrue else pFalse
  have hpT : IsProbabilityMeasure pTrue := ⟨by
    simp only [pTrue, add_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hpF : IsProbabilityMeasure pFalse := ⟨by
    simp only [pFalse, add_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hpt1 : pTrue {true} = ENNReal.ofReal (3 / 4) := by simp [pTrue]
  have hpt2 : pTrue {false} = ENNReal.ofReal (1 / 4) := by simp [pTrue]
  have hpf1 : pFalse {true} = ENNReal.ofReal (1 / 4) := by simp [pFalse]
  have hpf2 : pFalse {false} = ENNReal.ofReal (3 / 4) := by simp [pFalse]
  have hH : ∀ P Q : Measure Bool, IsProbabilityMeasure P → IsProbabilityMeasure Q →
      Q {false} ≠ 0 → Q {true} ≠ 0 →
      (P {true}).toReal ^ 2 / (Q {true}).toReal +
          (P {false}).toReal ^ 2 / (Q {false}).toReal = 7 / 3 →
      renyiDiv (ENNReal.ofReal 2) P Q ≤ ENNReal.ofReal (Real.log (7 / 3)) := by
    intro P Q _ _ hQf hQt hval
    have hac : P ≪ Q := Measure.AbsolutelyContinuous.mk fun s _ hQs ↦ by
      have hsf : false ∉ s := fun hf ↦ hQf (measure_mono_null (singleton_subset_iff.2 hf) hQs)
      have hst : true ∉ s := fun ht ↦ hQt (measure_mono_null (singleton_subset_iff.2 ht) hQs)
      have hs : s = ∅ := eq_empty_iff_forall_notMem.2 fun b : Bool ↦ by cases b <;> assumption
      rw [hs, measure_empty]
    have hterm : ∀ b : Bool, Q {b} ≠ 0 → P.rnDeriv Q b ^ (2 : ℝ) * Q {b} =
        ENNReal.ofReal ((P {b}).toReal ^ 2 / (Q {b}).toReal) :=
      fun b hQb ↦ by
        have hQb_top : Q {b} ≠ ∞ := measure_ne_top Q {b}
        have hQb_pos : 0 < (Q {b}).toReal := ENNReal.toReal_pos hQb hQb_top
        have hdiv : P.rnDeriv Q b = ENNReal.ofReal ((P {b}).toReal / (Q {b}).toReal) := by
          rw [Measure.rnDeriv_eq_measure_singleton_div hQb hQb_top,
            ENNReal.ofReal_div_of_pos hQb_pos,
            ENNReal.ofReal_toReal (measure_ne_top P {b}), ENNReal.ofReal_toReal hQb_top]
        rw [hdiv, ENNReal.ofReal_rpow_of_nonneg (div_nonneg ENNReal.toReal_nonneg hQb_pos.le)
          zero_le_two, Real.rpow_two]
        conv_lhs => rhs; rw [← ENNReal.ofReal_toReal hQb_top]
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1
        field_simp [hQb_pos.ne']
    have hH2 : hellingerIntegral 2 P Q = ENNReal.ofReal (7 / 3) := by
      rw [hellingerIntegral_of_one_lt_of_ac one_lt_two hac, lintegral_fintype, Fintype.sum_bool,
        hterm true hQt, hterm false hQf,
        ← ENNReal.ofReal_add (div_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)
          (div_nonneg (sq_nonneg _) ENNReal.toReal_nonneg), hval]
    rw [renyiDiv_ofReal (by norm_num) (by norm_num), hH2,
      ENNReal.log_ofReal_of_pos (by norm_num)]
    norm_num [EReal.real_coe_toENNReal]
  refine ⟨M, fun b ↦ by cases b <;> simp [M, hpT, hpF], fun b b' hne ↦ ?_⟩
  cases b <;> cases b'
  · exact absurd rfl hne
  · dsimp only [M]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine hH pFalse pTrue hpF hpT (by simp [hpt2]) (by simp [hpt1]) ?_
    simp [hpt1, hpt2, hpf1, hpf2]
    norm_num
  · dsimp only [M]
    simp only [↓reduceIte, Bool.false_eq_true]
    refine hH pTrue pFalse hpT hpF (by simp [hpf2]) (by simp [hpf1]) ?_
    simp [hpt1, hpt2, hpf1, hpf2]
    norm_num
  · exact absurd rfl hne

/-- Negative non-tautology witness: on `Bool`, the deterministic identity mechanism
`b ↦ Measure.dirac b` is not $(2, \gamma)$-RDP for any finite $\gamma$. -/
lemma not_isMechanismRenyiDP_dirac_bool (γ : ℝ) :
    ¬ IsMechanismRenyiDP (· ≠ ·) (fun b : Bool ↦ Measure.dirac b) 2 (ENNReal.ofReal γ) := by
  intro h
  have hdiv := h (show (true : Bool) ≠ false by decide)
  have hnac : ¬ (Measure.dirac (true : Bool) ≪ Measure.dirac false) := by
    intro hac
    have hzero : Measure.dirac (true : Bool) {true} = 0 := hac (by simp)
    simp at hzero
  have hHtop : hellingerIntegral 2 (Measure.dirac (true : Bool)) (Measure.dirac false) = ∞ :=
    hellingerIntegral_of_one_lt_of_not_ac one_lt_two hnac
  rw [renyiDiv_ofReal (by norm_num) (by norm_num), hHtop, ENNReal.log_top,
    EReal.mul_top_of_pos (by norm_num), EReal.toENNReal_top] at hdiv
  exact absurd hdiv (not_le_of_gt ENNReal.ofReal_lt_top)

end Witnesses

end InformationTheory
