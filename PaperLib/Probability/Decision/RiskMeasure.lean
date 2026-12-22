module

public import PaperLib.Probability.ConvexOrder.CallOption
public import TauCeti.InformationTheory.KullbackLeibler.Variational
public import TauCeti.Probability.Distributions.Uniform.Quantile

/-!
# Monetary, Convex, and Coherent Risk Measures, Expected Shortfall, and Entropic Duality

This module develops monetary, convex, and coherent risk measures in the Artzner–Delbaen–Eber–Heath
and Föllmer–Schied loss convention, connects quantile tail risks to stop-loss call-option prices via
Rockafellar and Uryasev's variational formula, proves coherence of Expected Shortfall
($\mathrm{CVaR}$) without atomless assumptions, and establishes the convexity, non-coherence, and
Donsker–Varadhan relative-entropy duality of entropic risk.

## Main declarations

* `ProbabilityTheory.IsMonetaryRiskMeasure`, `ProbabilityTheory.IsConvexRiskMeasure`,
  `ProbabilityTheory.IsCoherentRiskMeasure`: monetary, convex, and coherent risk predicates.
* `ProbabilityTheory.valueAtRisk`, `ProbabilityTheory.expectedShortfall`,
  `ProbabilityTheory.rockafellarUryasevObj`, `ProbabilityTheory.rvValueAtRisk`,
  `ProbabilityTheory.rvExpectedShortfall`, `ProbabilityTheory.entropicRisk`: quantile tail risks,
  Rockafellar–Uryasev excess-loss objective, and entropic risk.
* `ProbabilityTheory.l1ExpectedShortfall`, `ProbabilityTheory.bcfEntropicRisk`: bundled risk
  functionals on `Lp ℝ 1 P` and `Ω →ᵇ ℝ`.
* `ProbabilityTheory.expectedShortfall_le_rockafellarUryasevObj`,
  `ProbabilityTheory.rockafellarUryasevObj_valueAtRisk`,
  `ProbabilityTheory.isCoherentRiskMeasure_l1ExpectedShortfall`,
  `ProbabilityTheory.entropicRisk_convex_le`, `ProbabilityTheory.entropicRisk_duality_le`,
  `ProbabilityTheory.entropicRisk_duality_tilted_eq`: Rockafellar–Uryasev formula, Expected
  Shortfall coherence, and Donsker–Varadhan Gibbs duality.

## References

* Henryk Zähle, *A definition of qualitative robustness for general point estimators, and
  examples*, arXiv:1406.7711 (2014) (source licensed under CC BY 3.0).
-/

public section

open Filter MeasureTheory Set InformationTheory
open scoped ENNReal NNReal BoundedContinuousFunction

namespace ProbabilityTheory

/-! ### Axiomatic risk measures, quantile tail risks, and entropic risk -/

section RiskMeasureDefs
variable {E : Type*} [AddCommMonoid E] [Module ℝ E] [Preorder E]

/-- Monotone and cash-translation equivariant functional relative to cash-loss unit `u : E`. -/
def IsMonetaryRiskMeasure (u : E) (ρ : E → ℝ) : Prop :=
  Monotone ρ ∧ ∀ (x : E) (c : ℝ), ρ (x + c • u) = ρ x + c

/-- Definitional equality for `ProbabilityTheory.IsMonetaryRiskMeasure`. -/
lemma isMonetaryRiskMeasure_def (u : E) (ρ : E → ℝ) :
    IsMonetaryRiskMeasure u ρ = (Monotone ρ ∧ ∀ (x : E) (c : ℝ), ρ (x + c • u) = ρ x + c) := by rfl

/-- Equivalence characterization of `ProbabilityTheory.IsMonetaryRiskMeasure`. -/
@[simp, grind =] lemma isMonetaryRiskMeasure_iff {u : E} {ρ : E → ℝ} :
    IsMonetaryRiskMeasure u ρ ↔ Monotone ρ ∧ ∀ (x : E) (c : ℝ), ρ (x + c • u) = ρ x + c := by rfl

/-- A monetary risk measure is monotone. -/
lemma IsMonetaryRiskMeasure.monotone {u : E} {ρ : E → ℝ} (h : IsMonetaryRiskMeasure u ρ) :
    Monotone ρ := h.1

/-- Cash-translation equivariance of a monetary risk measure. -/
lemma IsMonetaryRiskMeasure.map_add_smul {u : E} {ρ : E → ℝ} (h : IsMonetaryRiskMeasure u ρ)
    (x : E) (c : ℝ) : ρ (x + c • u) = ρ x + c := h.2 x c

/-- Monetary risk measure relative to `u : E` that is convex on `Set.univ`. -/
def IsConvexRiskMeasure (u : E) (ρ : E → ℝ) : Prop :=
  IsMonetaryRiskMeasure u ρ ∧ ConvexOn ℝ Set.univ ρ

/-- Definitional equality for `ProbabilityTheory.IsConvexRiskMeasure`. -/
lemma isConvexRiskMeasure_def (u : E) (ρ : E → ℝ) :
    IsConvexRiskMeasure u ρ = (IsMonetaryRiskMeasure u ρ ∧ ConvexOn ℝ Set.univ ρ) := by rfl

/-- Equivalence characterization of `ProbabilityTheory.IsConvexRiskMeasure`. -/
@[simp, grind =] lemma isConvexRiskMeasure_iff {u : E} {ρ : E → ℝ} :
    IsConvexRiskMeasure u ρ ↔ IsMonetaryRiskMeasure u ρ ∧ ConvexOn ℝ Set.univ ρ := by rfl

/-- Every convex risk measure is a monetary risk measure. -/
lemma IsConvexRiskMeasure.isMonetaryRiskMeasure {u : E} {ρ : E → ℝ}
    (h : IsConvexRiskMeasure u ρ) : IsMonetaryRiskMeasure u ρ := h.1

/-- A convex risk measure is monotone. -/
lemma IsConvexRiskMeasure.monotone {u : E} {ρ : E → ℝ} (h : IsConvexRiskMeasure u ρ) :
    Monotone ρ := h.1.1

/-- Cash-translation equivariance of a convex risk measure. -/
lemma IsConvexRiskMeasure.map_add_smul {u : E} {ρ : E → ℝ} (h : IsConvexRiskMeasure u ρ)
    (x : E) (c : ℝ) : ρ (x + c • u) = ρ x + c := h.1.2 x c

/-- Global convexity of a convex risk measure. -/
lemma IsConvexRiskMeasure.convexOn {u : E} {ρ : E → ℝ} (h : IsConvexRiskMeasure u ρ) :
    ConvexOn ℝ Set.univ ρ := h.2

/-- Monetary risk measure relative to `u : E` that is positively homogeneous and subadditive. -/
def IsCoherentRiskMeasure (u : E) (ρ : E → ℝ) : Prop :=
  IsMonetaryRiskMeasure u ρ ∧ (∀ (c : ℝ), 0 ≤ c → ∀ x : E, ρ (c • x) = c * ρ x) ∧
    (∀ x y : E, ρ (x + y) ≤ ρ x + ρ y)

/-- Definitional equality for `ProbabilityTheory.IsCoherentRiskMeasure`. -/
lemma isCoherentRiskMeasure_def (u : E) (ρ : E → ℝ) :
    IsCoherentRiskMeasure u ρ = (IsMonetaryRiskMeasure u ρ ∧
      (∀ (c : ℝ), 0 ≤ c → ∀ x : E, ρ (c • x) = c * ρ x) ∧ ∀ x y : E, ρ (x + y) ≤ ρ x + ρ y) := by
  rfl

/-- Equivalence characterization of `ProbabilityTheory.IsCoherentRiskMeasure`. -/
@[simp, grind =] lemma isCoherentRiskMeasure_iff {u : E} {ρ : E → ℝ} :
    IsCoherentRiskMeasure u ρ ↔ IsMonetaryRiskMeasure u ρ ∧
      (∀ (c : ℝ), 0 ≤ c → ∀ x : E, ρ (c • x) = c * ρ x) ∧ ∀ x y : E, ρ (x + y) ≤ ρ x + ρ y := by rfl

/-- Every coherent risk measure is a monetary risk measure. -/
lemma IsCoherentRiskMeasure.isMonetaryRiskMeasure {u : E} {ρ : E → ℝ}
    (h : IsCoherentRiskMeasure u ρ) : IsMonetaryRiskMeasure u ρ := h.1

/-- A coherent risk measure is monotone. -/
lemma IsCoherentRiskMeasure.monotone {u : E} {ρ : E → ℝ} (h : IsCoherentRiskMeasure u ρ) :
    Monotone ρ := h.1.1

/-- Cash-translation equivariance of a coherent risk measure. -/
lemma IsCoherentRiskMeasure.map_add_smul {u : E} {ρ : E → ℝ} (h : IsCoherentRiskMeasure u ρ)
    (x : E) (c : ℝ) : ρ (x + c • u) = ρ x + c := h.1.2 x c

/-- Positive homogeneity of a coherent risk measure. -/
lemma IsCoherentRiskMeasure.map_smul_of_nonneg {u : E} {ρ : E → ℝ}
    (h : IsCoherentRiskMeasure u ρ) {c : ℝ} (hc : 0 ≤ c) (x : E) : ρ (c • x) = c * ρ x :=
  h.2.1 c hc x

/-- Subadditivity of a coherent risk measure. -/
lemma IsCoherentRiskMeasure.map_add_le {u : E} {ρ : E → ℝ} (h : IsCoherentRiskMeasure u ρ)
    (x y : E) : ρ (x + y) ≤ ρ x + ρ y := h.2.2 x y

end RiskMeasureDefs

section TailAndEntropicDefs

/-- **Value-at-Risk** `VaR_β(μ)` of a Borel measure `μ` on `ℝ` at level `β`, `μ.quantile β`. -/
noncomputable def valueAtRisk (μ : Measure ℝ) (β : ℝ) : ℝ := μ.quantile β

/-- Definitional equality for `ProbabilityTheory.valueAtRisk`. -/
lemma valueAtRisk_def (μ : Measure ℝ) : valueAtRisk μ = μ.quantile := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.valueAtRisk`. -/
@[simp, grind =] lemma valueAtRisk_apply (μ : Measure ℝ) (β : ℝ) :
    valueAtRisk μ β = μ.quantile β := by rfl

/-- **Expected Shortfall** (`CVaR`) `ES_β(μ) = (1 - β)⁻¹ * ∫ u in Ioo β 1, μ.quantile u`. -/
noncomputable def expectedShortfall (μ : Measure ℝ) (β : ℝ) : ℝ :=
  (1 - β)⁻¹ * ∫ u in Set.Ioo β 1, μ.quantile u

/-- Definitional equality for `ProbabilityTheory.expectedShortfall`. -/
lemma expectedShortfall_def (μ : Measure ℝ) :
    expectedShortfall μ = fun β ↦ (1 - β)⁻¹ * ∫ u in Set.Ioo β 1, μ.quantile u := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.expectedShortfall`. -/
@[simp, grind =] lemma expectedShortfall_apply (μ : Measure ℝ) (β : ℝ) :
    expectedShortfall μ β = (1 - β)⁻¹ * ∫ u in Set.Ioo β 1, μ.quantile u := by rfl

/-- **Rockafellar–Uryasev excess-loss objective** `F_{μ, β}(t)` of `μ` at level `β` and `t`. -/
noncomputable def rockafellarUryasevObj (μ : Measure ℝ) (β t : ℝ) : ℝ :=
  t + (1 - β)⁻¹ * ∫ x, max (x - t) 0 ∂μ

/-- Definitional equality for `ProbabilityTheory.rockafellarUryasevObj`. -/
lemma rockafellarUryasevObj_def (μ : Measure ℝ) (β : ℝ) :
    rockafellarUryasevObj μ β = fun t ↦ t + (1 - β)⁻¹ * ∫ x, max (x - t) 0 ∂μ := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.rockafellarUryasevObj`. -/
@[simp, grind =] lemma rockafellarUryasevObj_apply (μ : Measure ℝ) (β t : ℝ) :
    rockafellarUryasevObj μ β t = t + (1 - β)⁻¹ * ∫ x, max (x - t) 0 ∂μ := by rfl

/-- Bridge expressing `rockafellarUryasevObj` via `ProbabilityTheory.callPriceMeasure`. -/
theorem rockafellarUryasevObj_eq_add_callPriceMeasure (μ : Measure ℝ) (β t : ℝ) :
    rockafellarUryasevObj μ β t = t + (1 - β)⁻¹ * callPriceMeasure μ t := by
  simp only [rockafellarUryasevObj_apply, callPriceMeasure_apply, callPayoff_apply]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Random-variable Value-at-Risk** `VaR_β(X) = VaR_β(P.map X)`. -/
noncomputable def rvValueAtRisk (P : Measure Ω) (β : ℝ) (X : Ω → ℝ) : ℝ := valueAtRisk (P.map X) β

/-- Definitional equality for `ProbabilityTheory.rvValueAtRisk`. -/
lemma rvValueAtRisk_def (P : Measure Ω) (β : ℝ) :
    rvValueAtRisk P β = fun X ↦ valueAtRisk (P.map X) β := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.rvValueAtRisk`. -/
@[simp, grind =] lemma rvValueAtRisk_apply (P : Measure Ω) (β : ℝ) (X : Ω → ℝ) :
    rvValueAtRisk P β X = valueAtRisk (P.map X) β := by rfl

/-- **Random-variable Expected Shortfall** `ES_β(X) = ES_β(P.map X)`. -/
noncomputable def rvExpectedShortfall (P : Measure Ω) (β : ℝ) (X : Ω → ℝ) : ℝ :=
  expectedShortfall (P.map X) β

/-- Definitional equality for `ProbabilityTheory.rvExpectedShortfall`. -/
lemma rvExpectedShortfall_def (P : Measure Ω) (β : ℝ) :
    rvExpectedShortfall P β = fun X ↦ expectedShortfall (P.map X) β := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.rvExpectedShortfall`. -/
@[simp, grind =] lemma rvExpectedShortfall_apply (P : Measure Ω) (β : ℝ) (X : Ω → ℝ) :
    rvExpectedShortfall P β X = expectedShortfall (P.map X) β := by rfl

/-- **Entropic risk** `ρ^{ent}_γ(X) = γ⁻¹ * Real.log (∫ ω, Real.exp (γ * X ω) ∂P)`. -/
noncomputable def entropicRisk (P : Measure Ω) (γ : ℝ) (X : Ω → ℝ) : ℝ :=
  γ⁻¹ * Real.log (∫ ω, Real.exp (γ * X ω) ∂P)

/-- Definitional equality for `ProbabilityTheory.entropicRisk`. -/
lemma entropicRisk_def (P : Measure Ω) (γ : ℝ) :
    entropicRisk P γ = fun X ↦ γ⁻¹ * Real.log (∫ ω, Real.exp (γ * X ω) ∂P) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.entropicRisk`. -/
@[simp, grind =] lemma entropicRisk_apply (P : Measure Ω) (γ : ℝ) (X : Ω → ℝ) :
    entropicRisk P γ X = γ⁻¹ * Real.log (∫ ω, Real.exp (γ * X ω) ∂P) := by rfl

end TailAndEntropicDefs

/-! ### Algebraic calculus of risk axioms, witnesses, and Value-at-Risk counterexample -/

section PosHomModule
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Any positively homogeneous functional `ρ : E → ℝ` vanishes at `0`. -/
theorem map_zero_of_posHom {ρ : E → ℝ}
    (hpos : ∀ (c : ℝ), 0 ≤ c → ∀ x : E, ρ (c • x) = c * ρ x) : ρ 0 = 0 := by
  simpa using hpos 0 le_rfl 0

/-- Under nonnegative positive homogeneity, subadditivity is equivalent to convexity on `univ`. -/
theorem subadditive_iff_convexOn_of_posHom {ρ : E → ℝ}
    (hpos : ∀ (c : ℝ), 0 ≤ c → ∀ x : E, ρ (c • x) = c * ρ x) :
    (∀ x y : E, ρ (x + y) ≤ ρ x + ρ y) ↔ ConvexOn ℝ Set.univ ρ := by
  refine ⟨fun hsub ↦ ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩, fun hconv x y ↦ ?_⟩
  · exact (hsub _ _).trans_eq (by rw [hpos a ha x, hpos b hb y, smul_eq_mul, smul_eq_mul])
  · have h := hconv.2 (mem_univ x) (mem_univ y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [← smul_add, hpos (1 / 2) (by norm_num) (x + y), smul_eq_mul, smul_eq_mul] at h; linarith

end PosHomModule

private lemma finset_sup'_prop {E ι : Type*} {P : (E → ℝ) → Prop}
    (hsup : ∀ {f g}, P f → P g → P (f ⊔ g)) {s : Finset ι} (hs : s.Nonempty)
    {ρ : ι → E → ℝ} (hρ : ∀ i ∈ s, P (ρ i)) : P (s.sup' hs ρ) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hρ i (Finset.mem_singleton_self i)
  | cons i t _ hne ih =>
    rw [Finset.sup'_cons hne ρ]
    exact hsup (hρ i (Finset.mem_cons_self i t))
      (ih fun j hj ↦ hρ j (Finset.mem_cons_of_mem hj))


section PreorderModule
variable {E : Type*} [AddCommMonoid E] [Module ℝ E] [Preorder E]

/-- Every monetary risk measure `ρ` satisfies `ρ (c • u) = ρ 0 + c` for all `c : ℝ`. -/
theorem IsMonetaryRiskMeasure.map_smul_unit {u : E} {ρ : E → ℝ} (hρ : IsMonetaryRiskMeasure u ρ)
    (c : ℝ) : ρ (c • u) = ρ 0 + c := by simpa only [zero_add] using hρ.map_add_smul 0 c

/-- Uniform Lipschitz bound: if `x ≤ y + c • u` and `y ≤ x + c • u`, then `|ρ x - ρ y| ≤ c`. -/
theorem IsMonetaryRiskMeasure.abs_sub_le_of_le_add {u : E} {ρ : E → ℝ}
    (hρ : IsMonetaryRiskMeasure u ρ) {x y : E} {c : ℝ} (hxy : x ≤ y + c • u) (hyx : y ≤ x + c • u) :
    |ρ x - ρ y| ≤ c :=
  abs_sub_le_iff.mpr ⟨by linarith [(hρ.monotone hxy).trans_eq (hρ.map_add_smul y c)],
    by linarith [(hρ.monotone hyx).trans_eq (hρ.map_add_smul x c)]⟩

/-- A positively homogeneous monetary risk measure satisfies `ρ (c • u) = c` for all `c : ℝ`. -/
theorem IsMonetaryRiskMeasure.map_smul_unit_of_posHom {u : E} {ρ : E → ℝ}
    (hρ : IsMonetaryRiskMeasure u ρ) (hpos : ∀ (c : ℝ), 0 ≤ c → ∀ x : E, ρ (c • x) = c * ρ x)
    (c : ℝ) : ρ (c • u) = c := by rw [hρ.map_smul_unit c, map_zero_of_posHom hpos, zero_add]

/-- Every coherent risk measure vanishes at `0`. -/
theorem IsCoherentRiskMeasure.map_zero {u : E} {ρ : E → ℝ} (hρ : IsCoherentRiskMeasure u ρ) :
    ρ 0 = 0 := map_zero_of_posHom hρ.2.1

/-- Every coherent risk measure satisfies `ρ (c • u) = c` for all `c : ℝ`. -/
theorem IsCoherentRiskMeasure.map_smul_unit {u : E} {ρ : E → ℝ} (hρ : IsCoherentRiskMeasure u ρ)
    (c : ℝ) : ρ (c • u) = c := hρ.isMonetaryRiskMeasure.map_smul_unit_of_posHom hρ.2.1 c

/-- Under positive homogeneity, `IsCoherentRiskMeasure u ρ` iff `IsConvexRiskMeasure u ρ`. -/
theorem isCoherentRiskMeasure_iff_isConvexRiskMeasure_of_posHom {u : E} {ρ : E → ℝ}
    (hpos : ∀ (c : ℝ), 0 ≤ c → ∀ x : E, ρ (c • x) = c * ρ x) :
    IsCoherentRiskMeasure u ρ ↔ IsConvexRiskMeasure u ρ := by
  rw [isCoherentRiskMeasure_iff, isConvexRiskMeasure_iff, ← subadditive_iff_convexOn_of_posHom hpos]
  exact ⟨fun ⟨hm, _, hsub⟩ ↦ ⟨hm, hsub⟩, fun ⟨hm, hsub⟩ ↦ ⟨hm, hpos, hsub⟩⟩

/-- Every coherent risk measure is a convex risk measure. -/
theorem IsCoherentRiskMeasure.isConvexRiskMeasure {u : E} {ρ : E → ℝ}
    (hρ : IsCoherentRiskMeasure u ρ) : IsConvexRiskMeasure u ρ :=
  (isCoherentRiskMeasure_iff_isConvexRiskMeasure_of_posHom hρ.2.1).mp hρ

/-- Monetary risk measures are closed under convex combinations `(1 - t) • ρ₁ + t • ρ₂`. -/
theorem IsMonetaryRiskMeasure.convex_comb {u : E} {ρ₁ ρ₂ : E → ℝ}
    (h₁ : IsMonetaryRiskMeasure u ρ₁) (h₂ : IsMonetaryRiskMeasure u ρ₂)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) : IsMonetaryRiskMeasure u ((1 - t) • ρ₁ + t • ρ₂) :=
  ⟨fun _ _ hxy ↦ add_le_add (mul_le_mul_of_nonneg_left (h₁.monotone hxy) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (h₂.monotone hxy) ht.1),
   fun x c ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h₁.map_add_smul x c, h₂.map_add_smul x c]
    ring⟩

/-- Convex risk measures are closed under convex combinations `(1 - t) • ρ₁ + t • ρ₂`. -/
theorem IsConvexRiskMeasure.convex_comb {u : E} {ρ₁ ρ₂ : E → ℝ}
    (h₁ : IsConvexRiskMeasure u ρ₁) (h₂ : IsConvexRiskMeasure u ρ₂)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) : IsConvexRiskMeasure u ((1 - t) • ρ₁ + t • ρ₂) :=
  ⟨h₁.isMonetaryRiskMeasure.convex_comb h₂.isMonetaryRiskMeasure ht,
    (h₁.convexOn.smul (sub_nonneg.mpr ht.2)).add (h₂.convexOn.smul ht.1)⟩

/-- Coherent risk measures are closed under convex combinations `(1 - t) • ρ₁ + t • ρ₂`. -/
theorem IsCoherentRiskMeasure.convex_comb {u : E} {ρ₁ ρ₂ : E → ℝ}
    (h₁ : IsCoherentRiskMeasure u ρ₁) (h₂ : IsCoherentRiskMeasure u ρ₂)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) : IsCoherentRiskMeasure u ((1 - t) • ρ₁ + t • ρ₂) :=
  ⟨h₁.isMonetaryRiskMeasure.convex_comb h₂.isMonetaryRiskMeasure ht,
   fun c hc x ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h₁.map_smul_of_nonneg hc x,
      h₂.map_smul_of_nonneg hc x]; ring,
   fun x y ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (h₁.map_add_le x y) (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left (h₂.map_add_le x y) ht.1]⟩

/-- Monetary risk measures are closed under binary pointwise maxima `ρ₁ ⊔ ρ₂`. -/
theorem IsMonetaryRiskMeasure.sup {u : E} {ρ₁ ρ₂ : E → ℝ}
    (h₁ : IsMonetaryRiskMeasure u ρ₁) (h₂ : IsMonetaryRiskMeasure u ρ₂) :
    IsMonetaryRiskMeasure u (ρ₁ ⊔ ρ₂) :=
  ⟨h₁.monotone.sup h₂.monotone, fun x c ↦ by
    simp only [Pi.sup_apply, h₁.map_add_smul x c, h₂.map_add_smul x c, max_add_add_right]⟩

/-- Convex risk measures are closed under binary pointwise maxima `ρ₁ ⊔ ρ₂`. -/
theorem IsConvexRiskMeasure.sup {u : E} {ρ₁ ρ₂ : E → ℝ}
    (h₁ : IsConvexRiskMeasure u ρ₁) (h₂ : IsConvexRiskMeasure u ρ₂) :
    IsConvexRiskMeasure u (ρ₁ ⊔ ρ₂) :=
  ⟨h₁.isMonetaryRiskMeasure.sup h₂.isMonetaryRiskMeasure, h₁.convexOn.sup h₂.convexOn⟩

/-- Coherent risk measures are closed under binary pointwise maxima `ρ₁ ⊔ ρ₂`. -/
theorem IsCoherentRiskMeasure.sup {u : E} {ρ₁ ρ₂ : E → ℝ}
    (h₁ : IsCoherentRiskMeasure u ρ₁) (h₂ : IsCoherentRiskMeasure u ρ₂) :
    IsCoherentRiskMeasure u (ρ₁ ⊔ ρ₂) :=
  ⟨h₁.isMonetaryRiskMeasure.sup h₂.isMonetaryRiskMeasure,
   fun c hc x ↦ by simp only [Pi.sup_apply, h₁.map_smul_of_nonneg hc x, h₂.map_smul_of_nonneg hc x,
    mul_max_of_nonneg _ _ hc],
   fun x y ↦ max_le ((h₁.map_add_le x y).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((h₂.map_add_le x y).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))⟩

/-- Monetary risk measures are closed under nonempty finite pointwise maxima `Finset.sup'`. -/
theorem IsMonetaryRiskMeasure.finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {u : E} {ρ : ι → E → ℝ} (hρ : ∀ i ∈ s, IsMonetaryRiskMeasure u (ρ i)) :
    IsMonetaryRiskMeasure u (s.sup' hs ρ) :=
  finset_sup'_prop IsMonetaryRiskMeasure.sup hs hρ

/-- Convex risk measures are closed under nonempty finite pointwise maxima `Finset.sup'`. -/
theorem IsConvexRiskMeasure.finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {u : E} {ρ : ι → E → ℝ} (hρ : ∀ i ∈ s, IsConvexRiskMeasure u (ρ i)) :
    IsConvexRiskMeasure u (s.sup' hs ρ) :=
  finset_sup'_prop IsConvexRiskMeasure.sup hs hρ

/-- Coherent risk measures are closed under nonempty finite pointwise maxima `Finset.sup'`. -/
theorem IsCoherentRiskMeasure.finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {u : E} {ρ : ι → E → ℝ} (hρ : ∀ i ∈ s, IsCoherentRiskMeasure u (ρ i)) :
    IsCoherentRiskMeasure u (s.sup' hs ρ) :=
  finset_sup'_prop IsCoherentRiskMeasure.sup hs hρ

end PreorderModule

section OrderedGroup
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [PartialOrder E] [IsOrderedAddMonoid E]

/-- Difference-form Lipschitz bound: if `x - y ≤ c • u` and `y - x ≤ c • u`, `|ρ x - ρ y| ≤ c`. -/
theorem IsMonetaryRiskMeasure.abs_sub_le_of_sub_le {u : E} {ρ : E → ℝ}
    (hρ : IsMonetaryRiskMeasure u ρ) {x y : E} {c : ℝ}
    (hxy : x - y ≤ c • u) (hyx : y - x ≤ c • u) : |ρ x - ρ y| ≤ c :=
  hρ.abs_sub_le_of_le_add (sub_le_iff_le_add'.mp hxy) (sub_le_iff_le_add'.mp hyx)

end OrderedGroup

section WitnessesAndVaRCounterexample

private lemma isCoherentRiskMeasure_max_fin2 :
    IsCoherentRiskMeasure (1 : Fin 2 → ℝ) (fun x ↦ max (x 0) (x 1)) := by
  have hc : ∀ i : Fin 2, IsCoherentRiskMeasure (1 : Fin 2 → ℝ) (fun x ↦ x i) := fun i ↦
    ⟨⟨fun _ _ h ↦ h i, fun x c ↦ by simp⟩, fun c _ x ↦ by simp, fun x y ↦ le_rfl⟩
  exact (hc 0).sup (hc 1)

/-- Positive witness for `ProbabilityTheory.IsCoherentRiskMeasure` on `Fin 2 → ℝ`. -/
theorem exists_isCoherentRiskMeasure_fin2 :
    ∃ ρ : (Fin 2 → ℝ) → ℝ, IsCoherentRiskMeasure 1 ρ := ⟨_, isCoherentRiskMeasure_max_fin2⟩

/-- Positive witness for `ProbabilityTheory.IsConvexRiskMeasure` on `Fin 2 → ℝ`. -/
theorem exists_isConvexRiskMeasure_fin2 : ∃ ρ : (Fin 2 → ℝ) → ℝ, IsConvexRiskMeasure 1 ρ :=
  ⟨_, isCoherentRiskMeasure_max_fin2.isConvexRiskMeasure⟩

/-- Positive witness for `ProbabilityTheory.IsMonetaryRiskMeasure` on `Fin 2 → ℝ`. -/
theorem exists_isMonetaryRiskMeasure_fin2 : ∃ ρ : (Fin 2 → ℝ) → ℝ, IsMonetaryRiskMeasure 1 ρ :=
  ⟨_, isCoherentRiskMeasure_max_fin2.isMonetaryRiskMeasure⟩

/-- Separating witness on `Fin 2 → ℝ`: `x ↦ x 0 + 1` is convex relative to `1` but not coherent. -/
theorem exists_not_isCoherentRiskMeasure_fin2 :
    ∃ ρ : (Fin 2 → ℝ) → ℝ, IsConvexRiskMeasure (1 : Fin 2 → ℝ) ρ ∧
      ¬ IsCoherentRiskMeasure (1 : Fin 2 → ℝ) ρ :=
  ⟨fun x ↦ x 0 + 1, ⟨⟨fun _ _ h ↦ add_le_add_left (h 0) 1, fun x c ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]; ring⟩,
    convex_univ, fun x _ y _ a b _ _ hab ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith⟩,
   fun hcoh ↦ by have h0 := hcoh.map_zero; norm_num at h0⟩

/-- Separating witness on `Fin 2 → ℝ`: `x ↦ min (x 0) (x 1)` is monetary but not convex. -/
theorem exists_not_isConvexRiskMeasure_fin2 :
    ∃ ρ : (Fin 2 → ℝ) → ℝ, IsMonetaryRiskMeasure (1 : Fin 2 → ℝ) ρ ∧
      ¬ IsConvexRiskMeasure (1 : Fin 2 → ℝ) ρ := by
  refine ⟨fun x ↦ min (x 0) (x 1), ⟨fun _ _ h ↦ min_le_min (h 0) (h 1), fun x c ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, min_add_add_right]⟩,
    fun hconv ↦ ?_⟩
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let y : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  have h := hconv.convexOn.2 (mem_univ x) (mem_univ y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [x, y, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h; norm_num at h

/-- Negative witness for `ProbabilityTheory.IsMonetaryRiskMeasure` on `Fin 2 → ℝ`. -/
theorem exists_not_isMonetaryRiskMeasure_fin2 :
    ∃ ρ : (Fin 2 → ℝ) → ℝ, ¬ IsMonetaryRiskMeasure (1 : Fin 2 → ℝ) ρ :=
  ⟨fun x ↦ -x 0, fun hmon ↦ by have h := hmon.map_smul_unit 1; simp at h; linarith⟩

private lemma rvValueAtRisk_uniformOn_fin3_eq {X : Fin 3 → ℝ} {v : ℝ} {s₁ s₂ : Finset (Fin 3)}
    (h₁ : (Finset.univ.filter fun i : Fin 3 ↦ X i < v) = s₁)
    (h₂ : (Finset.univ.filter fun i : Fin 3 ↦ X i ≤ v) = s₂)
    (hb₁ : (s₁.card : ℝ) / 3 < 1 / 2) (hb₂ : 1 / 2 ≤ (s₂.card : ℝ) / 3) :
    rvValueAtRisk (uniformOn (Set.univ : Set (Fin 3))) (1 / 2) X = v := by
  rw [rvValueAtRisk_apply, valueAtRisk_apply,
    TauCeti.Probability.quantile_map_uniformOn_univ_eq_iff _ (by constructor <;> norm_num),
    h₁, h₂, Fintype.card_fin]
  exact ⟨hb₁, hb₂⟩

/-- On `Fin 3` with `uniformOn Set.univ`, `1_{0}` has Value-at-Risk `0` at level `1 / 2`. -/
theorem rvValueAtRisk_uniformOn_fin3_zero :
    rvValueAtRisk (uniformOn (Set.univ : Set (Fin 3))) (1 / 2) (Set.indicator {0} 1) = 0 :=
  rvValueAtRisk_uniformOn_fin3_eq (s₁ := ∅) (s₂ := {1, 2})
    (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp) (by norm_num) (by norm_num)

/-- On `Fin 3` with `uniformOn Set.univ`, `1_{1}` has Value-at-Risk `0` at level `1 / 2`. -/
theorem rvValueAtRisk_uniformOn_fin3_one :
    rvValueAtRisk (uniformOn (Set.univ : Set (Fin 3))) (1 / 2) (Set.indicator {1} 1) = 0 :=
  rvValueAtRisk_uniformOn_fin3_eq (s₁ := ∅) (s₂ := {0, 2})
    (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp) (by norm_num) (by norm_num)

/-- On `Fin 3` with `uniformOn Set.univ`, `1_{0} + 1_{1}` has Value-at-Risk `1` at level `1 / 2`. -/
theorem rvValueAtRisk_uniformOn_fin3_add :
    rvValueAtRisk (uniformOn (Set.univ : Set (Fin 3))) (1 / 2)
      (Set.indicator {0} 1 + Set.indicator {1} 1) = 1 :=
  rvValueAtRisk_uniformOn_fin3_eq (s₁ := {2}) (s₂ := Finset.univ)
    (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp) (by norm_num) (by norm_num)

/-- **Failure of subadditivity for Value-at-Risk** on `Fin 3` at confidence level `1 / 2`. -/
theorem rvValueAtRisk_add_gt_uniformOn_fin3 :
    let P := uniformOn (Set.univ : Set (Fin 3))
    rvValueAtRisk P (1 / 2) (Set.indicator {0} 1) + rvValueAtRisk P (1 / 2) (Set.indicator {1} 1) <
      rvValueAtRisk P (1 / 2) (Set.indicator {0} 1 + Set.indicator {1} 1) := by
  dsimp only
  rw [rvValueAtRisk_uniformOn_fin3_zero, rvValueAtRisk_uniformOn_fin3_one,
    rvValueAtRisk_uniformOn_fin3_add]; norm_num

end WitnessesAndVaRCounterexample

/-! ### Rockafellar–Uryasev variational formula and coherence of Expected Shortfall -/

section RockafellarUryasev

private lemma integral_quantile_sub_const {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) (t : ℝ) :
    ∫ u in Ioo β 1, (μ.quantile u - t) = (∫ u in Ioo β 1, μ.quantile u) - (1 - β) * t := by
  have hq_β := ((Measure.integrableOn_quantile_iff μ).mpr hμ).mono_set
    (Ioo_subset_Ioo hβ.1.le le_rfl)
  rw [integral_sub hq_β (integrableOn_const (by simp)), setIntegral_const, Measure.real,
    Real.volume_Ioo, ENNReal.toReal_ofReal (sub_pos.mpr hβ.2).le, smul_eq_mul]

private lemma integral_max_eq_setIntegral_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (t : ℝ) : ∫ x, max (x - t) 0 ∂μ = ∫ u in Ioo 0 1, max (μ.quantile u - t) 0 := by
  conv_lhs => rw [← Measure.map_quantile_volume_Ioo μ]
  exact integral_map (Measure.measurable_quantile μ).aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))

/-- `rockafellarUryasevObj μ β` is convex on `Set.univ` when `β ∈ Set.Ioo 0 1`. -/
theorem convexOn_rockafellarUryasevObj {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    ConvexOn ℝ Set.univ (rockafellarUryasevObj μ β) := by
  have heq : rockafellarUryasevObj μ β = fun t ↦ t + (1 - β)⁻¹ • callPriceMeasure μ t := by
    ext t; rw [rockafellarUryasevObj_eq_add_callPriceMeasure, smul_eq_mul]
  exact heq ▸ (convexOn_id convex_univ).add
    ((convexOn_callPriceMeasure hμ).smul (inv_nonneg.mpr (sub_pos.mpr hβ.2).le))

/-- **Rockafellar–Uryasev lower bound**: `expectedShortfall μ β ≤ rockafellarUryasevObj μ β t`. -/
theorem expectedShortfall_le_rockafellarUryasevObj {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) (t : ℝ) :
    expectedShortfall μ β ≤ rockafellarUryasevObj μ β t := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  have hq_β := ((Measure.integrableOn_quantile_iff μ).mpr hμ).mono_set
    (Ioo_subset_Ioo hβ.1.le le_rfl)
  have hcall_int : Integrable (fun x ↦ max (x - t) 0) μ := by
    simpa only [callPayoff_def] using integrable_callPayoff_of_integrable_id hμ t
  have hmax_int : IntegrableOn (fun u ↦ max (μ.quantile u - t) 0) (Ioo 0 1) :=
    (Measure.measurePreserving_quantile μ).integrable_comp_of_integrable hcall_int
  have hsub_le : ∫ u in Ioo β 1, (μ.quantile u - t) ≤ ∫ u in Ioo 0 1, max (μ.quantile u - t) 0 :=
    (setIntegral_mono_on (hq_β.sub (integrableOn_const (by simp)))
      (hmax_int.mono_set (Ioo_subset_Ioo hβ.1.le le_rfl)) measurableSet_Ioo
      fun _ _ ↦ le_max_left _ _).trans
      (setIntegral_mono_set hmax_int (ae_of_all _ fun _ ↦ le_max_right _ _)
        (ae_of_all _ (Ioo_subset_Ioo hβ.1.le le_rfl)))
  rw [expectedShortfall_apply, rockafellarUryasevObj_apply, integral_max_eq_setIntegral_quantile]
  have hmul := mul_le_mul_of_nonneg_left
    ((integral_quantile_sub_const hμ hβ t) ▸ hsub_le) (inv_nonneg.mpr h1β.le)
  rw [mul_sub, inv_mul_cancel_left₀ h1β.ne'] at hmul; linarith

/-- **Rockafellar–Uryasev attainment**: `rockafellarUryasevObj μ β (valueAtRisk μ β)` equals
`expectedShortfall μ β`. -/
theorem rockafellarUryasevObj_valueAtRisk {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    rockafellarUryasevObj μ β (valueAtRisk μ β) = expectedShortfall μ β := by
  set t := valueAtRisk μ β
  have h_sdiff : ∫ u in Ioo 0 1, max (μ.quantile u - t) 0 =
      ∫ u in Ioo β 1, max (μ.quantile u - t) 0 :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
      (Ioo_subset_Ioo hβ.1.le le_rfl) fun u hu ↦
        max_eq_right (sub_nonpos.mpr (Measure.monotoneOn_quantile μ hu.1 hβ
          (not_lt.mp fun hlt ↦ hu.2 ⟨hlt, hu.1.2⟩)))
  have h_congr : ∫ u in Ioo β 1, max (μ.quantile u - t) 0 = ∫ u in Ioo β 1, (μ.quantile u - t) :=
    setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ max_eq_left (sub_nonneg.mpr
      (Measure.monotoneOn_quantile μ hβ ⟨hβ.1.trans hu.1, hu.2⟩ hu.1.le))
  rw [rockafellarUryasevObj_apply, expectedShortfall_apply, integral_max_eq_setIntegral_quantile,
    h_sdiff, h_congr, integral_quantile_sub_const hμ hβ t, mul_sub,
    inv_mul_cancel_left₀ (sub_pos.mpr hβ.2).ne', add_sub_cancel]

/-- **Rockafellar–Uryasev variational formula**: `expectedShortfall μ β` is the least element of
`Set.range (rockafellarUryasevObj μ β)`. -/
theorem isLeast_range_rockafellarUryasevObj {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    IsLeast (Set.range (rockafellarUryasevObj μ β)) (expectedShortfall μ β) :=
  ⟨⟨valueAtRisk μ β, rockafellarUryasevObj_valueAtRisk hμ hβ⟩,
    by rintro _ ⟨t, rfl⟩; exact expectedShortfall_le_rockafellarUryasevObj hμ hβ t⟩

/-- `valueAtRisk μ β` is a global minimizer of `rockafellarUryasevObj μ β` on `Set.univ`. -/
theorem isMinOn_rockafellarUryasevObj_valueAtRisk {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    IsMinOn (rockafellarUryasevObj μ β) Set.univ (valueAtRisk μ β) := fun t _ ↦
  (rockafellarUryasevObj_valueAtRisk hμ hβ).trans_le
    (expectedShortfall_le_rockafellarUryasevObj hμ hβ t)

/-- At confidence level `0`, Expected Shortfall equals the mean `∫ x, x ∂μ`. -/
theorem expectedShortfall_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    expectedShortfall μ 0 = ∫ x, x ∂μ := by
  rw [expectedShortfall_apply, sub_zero, inv_one, one_mul, Measure.setIntegral_quantile_eq_integral]

/-- `β ↦ expectedShortfall μ β` is nondecreasing on `Set.Ico 0 1`. -/
theorem monotoneOn_expectedShortfall {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) : MonotoneOn (expectedShortfall μ) (Set.Ico 0 1) := by
  intro β₁ hβ₁ β₂ hβ₂ hle
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  have h1β₁ : 0 < 1 - β₁ := sub_pos.mpr hβ₁.2
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂.2
  have hdiff : 0 < β₂ - β₁ := sub_pos.mpr hlt
  have hβ₂_Ioo : β₂ ∈ Ioo 0 1 := ⟨lt_of_le_of_lt hβ₁.1 hlt, hβ₂.2⟩
  have hq := (Measure.integrableOn_quantile_iff μ).mpr hμ
  have hq₁ := hq.mono_set (Ioo_subset_Ioo hβ₁.1 hβ₂.2.le)
  have hq₂ := hq.mono_set (Ioo_subset_Ioo hβ₂_Ioo.1.le le_rfl)
  have hunion : ∫ u in Ioo β₁ 1, μ.quantile u =
      (∫ u in Ioo β₁ β₂, μ.quantile u) + ∫ u in Ioo β₂ 1, μ.quantile u := by
    rw [← Ioc_union_Ioo_eq_Ioo hlt.le hβ₂.2, setIntegral_union
      (Set.disjoint_left.mpr fun _ (hx₁ : _ ∈ Ioc β₁ β₂) (hx₂ : _ ∈ Ioo β₂ 1) ↦ hx₁.2.not_gt hx₂.1)
      measurableSet_Ioo ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hq₁) hq₂,
      integral_Ioc_eq_integral_Ioo]
  have hb₁ : ∫ u in Ioo β₁ β₂, μ.quantile u ≤ (β₂ - β₁) * μ.quantile β₂ :=
    (setIntegral_mono_on hq₁ (integrableOn_const (by simp)) measurableSet_Ioo fun _ hu ↦
      Measure.monotoneOn_quantile μ ⟨lt_of_le_of_lt hβ₁.1 hu.1, hu.2.trans hβ₂.2⟩ hβ₂_Ioo
        hu.2.le).trans_eq (by rw [setIntegral_const, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal hdiff.le, smul_eq_mul])
  have hq_es : μ.quantile β₂ ≤ expectedShortfall μ β₂ :=
    valueAtRisk_apply μ β₂ ▸ rockafellarUryasevObj_valueAtRisk hμ hβ₂_Ioo ▸
      rockafellarUryasevObj_eq_add_callPriceMeasure μ β₂ _ ▸ le_add_of_nonneg_right
        (mul_nonneg (inv_nonneg.mpr h1β₂.le) (callPriceMeasure_nonneg μ _))
  rw [expectedShortfall_apply, hunion, inv_mul_le_iff₀ h1β₁]
  have h1 : ∫ u in Ioo β₂ 1, μ.quantile u = (1 - β₂) * expectedShortfall μ β₂ := by
    rw [expectedShortfall_apply, mul_inv_cancel_left₀ h1β₂.ne']
  linarith [mul_le_mul_of_nonneg_left hq_es hdiff.le]

/-- Mean lower bound for Expected Shortfall: `∫ x, x ∂μ ≤ expectedShortfall μ β` on `Ico 0 1`. -/
theorem integral_le_expectedShortfall {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {β : ℝ} (hβ : β ∈ Set.Ico 0 1) :
    ∫ x, x ∂μ ≤ expectedShortfall μ β :=
  expectedShortfall_zero μ ▸ monotoneOn_expectedShortfall hμ ⟨le_rfl, zero_lt_one⟩ hβ hβ.1

/-- Quantile lower bound: `valueAtRisk μ β ≤ expectedShortfall μ β` for `β ∈ Set.Ioo 0 1`. -/
theorem valueAtRisk_le_expectedShortfall {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    valueAtRisk μ β ≤ expectedShortfall μ β := by
  rw [← rockafellarUryasevObj_valueAtRisk hμ hβ, rockafellarUryasevObj_eq_add_callPriceMeasure]
  exact le_add_of_nonneg_right
    (mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hβ.2).le) (callPriceMeasure_nonneg μ _))

end RockafellarUryasev

section ExpectedShortfallCoherence
variable {Ω : Type*} [MeasurableSpace Ω]

/-- `rvExpectedShortfall` is invariant under `P`-almost-everywhere equality. -/
theorem rvExpectedShortfall_congr_ae {P : Measure Ω} {β : ℝ} {X Y : Ω → ℝ}
    (hXY : X =ᵐ[P] Y) : rvExpectedShortfall P β X = rvExpectedShortfall P β Y := by
  rw [rvExpectedShortfall_apply, rvExpectedShortfall_apply, Measure.map_congr hXY]

private lemma isProbabilityMeasure_map_of_integrable {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) : IsProbabilityMeasure (P.map X) :=
  (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›

private lemma integrable_id_map_of_integrable {P : Measure Ω} {X : Ω → ℝ}
    (hX : Integrable X P) : Integrable id (P.map X) :=
  (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hX

private lemma rockafellarUryasevObj_map_eq {P : Measure Ω} {X : Ω → ℝ}
    (hX : Integrable X P) (β t : ℝ) :
    rockafellarUryasevObj (P.map X) β t = t + (1 - β)⁻¹ * ∫ ω, max (X ω - t) 0 ∂P := by
  rw [rockafellarUryasevObj_apply,
    integral_map hX.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]

private lemma rvExpectedShortfall_le_excess_loss {P : Measure Ω} [IsProbabilityMeasure P]
    {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) {X : Ω → ℝ} (hX : Integrable X P) (t : ℝ) :
    rvExpectedShortfall P β X ≤ t + (1 - β)⁻¹ * ∫ ω, max (X ω - t) 0 ∂P := by
  let _ := isProbabilityMeasure_map_of_integrable hX
  exact (expectedShortfall_le_rockafellarUryasevObj (integrable_id_map_of_integrable hX) hβ
    t).trans_eq (rockafellarUryasevObj_map_eq hX β t)

private lemma excess_loss_at_vaR_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) {X : Ω → ℝ} (hX : Integrable X P) :
    valueAtRisk (P.map X) β + (1 - β)⁻¹ * ∫ ω, max (X ω - valueAtRisk (P.map X) β) 0 ∂P =
      rvExpectedShortfall P β X := by
  let _ := isProbabilityMeasure_map_of_integrable hX
  exact (rockafellarUryasevObj_map_eq hX β _).symm.trans
    (rockafellarUryasevObj_valueAtRisk (integrable_id_map_of_integrable hX) hβ)

private lemma integrable_excess_loss {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) (t : ℝ) : Integrable (fun ω ↦ max (X ω - t) 0) P := by
  have hcall : Integrable (fun y : ℝ ↦ max (y - t) 0) (P.map X) := by
    simpa only [callPayoff_def] using
      integrable_callPayoff_of_integrable_id (integrable_id_map_of_integrable hX) t
  exact (integrable_map_measure
    (Continuous.aestronglyMeasurable (by fun_prop)) hX.aemeasurable).mp hcall

/-- **Almost-everywhere monotonicity of Expected Shortfall** on `L¹(P)` for `β ∈ Set.Ioo 0 1`. -/
theorem rvExpectedShortfall_mono_ae {P : Measure Ω} [IsProbabilityMeasure P]
    {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    (hXY : X ≤ᵐ[P] Y) : rvExpectedShortfall P β X ≤ rvExpectedShortfall P β Y := by
  set t := valueAtRisk (P.map Y) β
  exact (rvExpectedShortfall_le_excess_loss hβ hX t).trans
    ((add_le_add_right (mul_le_mul_of_nonneg_left
      (integral_mono_ae (integrable_excess_loss hX t) (integrable_excess_loss hY t)
        (hXY.mono fun _ hω ↦ max_le_max_right 0 (sub_le_sub_right hω t)))
      (inv_nonneg.mpr (sub_pos.mpr hβ.2).le)) t).trans_eq (excess_loss_at_vaR_eq hβ hY))

/-- **Cash-translation equivariance of Expected Shortfall** for `β ∈ Set.Ioo 0 1`. -/
theorem rvExpectedShortfall_add_const {P : Measure Ω} [IsProbabilityMeasure P]
    {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) {X : Ω → ℝ} (hX : Integrable X P) (c : ℝ) :
    rvExpectedShortfall P β (fun ω ↦ X ω + c) = rvExpectedShortfall P β X + c := by
  have hXc : Integrable (fun ω ↦ X ω + c) P := hX.add (integrable_const c)
  have hsub : ∀ t : ℝ, (fun ω ↦ max (X ω + c - (t + c)) 0) = fun ω ↦ max (X ω - t) 0 :=
    fun _ ↦ by ext ω; congr 1; ring
  refine le_antisymm
    ((rvExpectedShortfall_le_excess_loss hβ hXc (valueAtRisk (P.map X) β + c)).trans_eq
      (by rw [hsub, ← excess_loss_at_vaR_eq hβ hX]; ring)) ?_
  set t' := valueAtRisk (P.map (fun ω ↦ X ω + c)) β
  exact (add_le_add_left (rvExpectedShortfall_le_excess_loss hβ hX (t' - c)) c).trans_eq
    (by rw [← hsub (t' - c), sub_add_cancel t' c, ← excess_loss_at_vaR_eq hβ hXc]; ring)

/-- On a probability space, Expected Shortfall of `0` vanishes for every `β ∈ Set.Ioo 0 1`. -/
theorem rvExpectedShortfall_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) : rvExpectedShortfall P β 0 = 0 := by
  have h0 : Integrable (0 : Ω → ℝ) P := integrable_zero Ω ℝ P
  let _ := isProbabilityMeasure_map_of_integrable h0
  exact le_antisymm ((rvExpectedShortfall_le_excess_loss hβ h0 0).trans_eq (by simp))
    (((integral_map h0.aemeasurable (f := fun x : ℝ ↦ x)
      aestronglyMeasurable_id).trans (by simp)).symm.trans_le
      (integral_le_expectedShortfall (integrable_id_map_of_integrable h0) ⟨hβ.1.le, hβ.2⟩))

/-- Expected Shortfall of a deterministic constant `c` equals `c` for `β ∈ Set.Ioo 0 1`. -/
theorem rvExpectedShortfall_const {P : Measure Ω} [IsProbabilityMeasure P]
    {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) (c : ℝ) : rvExpectedShortfall P β (fun _ ↦ c) = c := by
  have h := rvExpectedShortfall_add_const (P := P) hβ (integrable_zero Ω ℝ P) c
  rw [rvExpectedShortfall_zero hβ, zero_add] at h; simpa using h

/-- **Positive homogeneity of Expected Shortfall** for `0 ≤ c` and `β ∈ Set.Ioo 0 1`. -/
theorem rvExpectedShortfall_const_smul_of_nonneg {P : Measure Ω} [IsProbabilityMeasure P]
    {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) {X : Ω → ℝ} (hX : Integrable X P) {c : ℝ} (hc : 0 ≤ c) :
    rvExpectedShortfall P β (c • X) = c * rvExpectedShortfall P β X := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · rw [zero_smul, zero_mul, rvExpectedShortfall_zero hβ]
  have hcX : Integrable (c • X) P := hX.smul c
  have hmax : ∀ t : ℝ, (fun ω ↦ max ((c • X) ω - c * t) 0) = fun ω ↦ c * max (X ω - t) 0 :=
    fun _ ↦ by ext ω; simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub,
      mul_max_of_nonneg _ _ hc_pos.le, mul_zero]
  refine le_antisymm
    ((rvExpectedShortfall_le_excess_loss hβ hcX (c * valueAtRisk (P.map X) β)).trans_eq
      (by rw [hmax, integral_const_mul, ← excess_loss_at_vaR_eq hβ hX]; ring)) ?_
  set t' := valueAtRisk (P.map (c • X)) β
  have hid : c * (c⁻¹ * t' + (1 - β)⁻¹ * ∫ ω, max (X ω - c⁻¹ * t') 0 ∂P) =
      t' + (1 - β)⁻¹ * ∫ ω, c * max (X ω - c⁻¹ * t') 0 ∂P := by
    rw [integral_const_mul, mul_add, mul_inv_cancel_left₀ hc_pos.ne']; ring
  exact (mul_le_mul_of_nonneg_left
    (rvExpectedShortfall_le_excess_loss hβ hX (c⁻¹ * t')) hc_pos.le).trans_eq (hid.trans
      (by rw [← hmax (c⁻¹ * t'), mul_inv_cancel_left₀ hc_pos.ne', excess_loss_at_vaR_eq hβ hcX]))

/-- Pointwise multiplication form of positive homogeneity for `rvExpectedShortfall`. -/
theorem rvExpectedShortfall_const_mul_of_nonneg {P : Measure Ω} [IsProbabilityMeasure P]
    {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) {X : Ω → ℝ} (hX : Integrable X P) {c : ℝ} (hc : 0 ≤ c) :
    rvExpectedShortfall P β (fun ω ↦ c * X ω) = c * rvExpectedShortfall P β X :=
  rvExpectedShortfall_const_smul_of_nonneg hβ hX hc

/-- **Subadditivity of Expected Shortfall** on `L¹(P)` for `β ∈ Set.Ioo 0 1`. -/
theorem rvExpectedShortfall_add_le {P : Measure Ω} [IsProbabilityMeasure P]
    {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P) :
    rvExpectedShortfall P β (X + Y) ≤ rvExpectedShortfall P β X + rvExpectedShortfall P β Y := by
  set tX := valueAtRisk (P.map X) β; set tY := valueAtRisk (P.map Y) β
  have hpt : ∀ ω, max ((X + Y) ω - (tX + tY)) 0 ≤ max (X ω - tX) 0 + max (Y ω - tY) 0 := fun ω ↦
    max_le ((by ring : X ω + Y ω - (tX + tY) = (X ω - tX) + (Y ω - tY)).trans_le
      (add_le_add (le_max_left _ _) (le_max_left _ _)))
      (add_nonneg (le_max_right _ _) (le_max_right _ _))
  have hint : ∫ ω, max ((X + Y) ω - (tX + tY)) 0 ∂P ≤
      (∫ ω, max (X ω - tX) 0 ∂P) + ∫ ω, max (Y ω - tY) 0 ∂P := by
    rw [← integral_add (integrable_excess_loss hX tX) (integrable_excess_loss hY tY)]
    exact integral_mono (integrable_excess_loss (hX.add hY) (tX + tY))
      ((integrable_excess_loss hX tX).add (integrable_excess_loss hY tY)) hpt
  exact (rvExpectedShortfall_le_excess_loss hβ (hX.add hY) (tX + tY)).trans
    ((add_le_add_right (mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr (sub_pos.mpr hβ.2).le))
      _).trans_eq (by rw [← excess_loss_at_vaR_eq hβ hX, ← excess_loss_at_vaR_eq hβ hY]; ring))

/-- **Expected Shortfall on `L¹(P)`** (`Lp ℝ 1 P`), well-defined on `P`-equivalence classes. -/
noncomputable def l1ExpectedShortfall (P : Measure Ω) (β : ℝ) (f : Lp ℝ 1 P) : ℝ :=
  rvExpectedShortfall P β f

/-- Definitional equality for `ProbabilityTheory.l1ExpectedShortfall`. -/
lemma l1ExpectedShortfall_def (P : Measure Ω) (β : ℝ) :
    l1ExpectedShortfall P β = fun f : Lp ℝ 1 P ↦ rvExpectedShortfall P β f := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.l1ExpectedShortfall`. -/
@[simp, grind =] lemma l1ExpectedShortfall_apply (P : Measure Ω) (β : ℝ) (f : Lp ℝ 1 P) :
    l1ExpectedShortfall P β f = rvExpectedShortfall P β f := by rfl

/-- **Bundled coherence of Expected Shortfall on `Lp ℝ 1 P`** relative to `Lp.const 1 P (1 : ℝ)`. -/
theorem isCoherentRiskMeasure_l1ExpectedShortfall {P : Measure Ω} [IsProbabilityMeasure P]
    {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    IsCoherentRiskMeasure (Lp.const 1 P (1 : ℝ)) (l1ExpectedShortfall P β) := by
  refine ⟨⟨fun f g hfg ↦ rvExpectedShortfall_mono_ae hβ (L1.integrable_coeFn f)
      (L1.integrable_coeFn g) ((Lp.coeFn_le f g).mpr hfg), fun f c ↦ ?_⟩,
    fun c hc f ↦ ?_, fun f g ↦ ?_⟩
  · have hae : ((f + c • Lp.const 1 P (1 : ℝ) : Lp ℝ 1 P) : Ω → ℝ) =ᵐ[P] fun ω ↦ f ω + c := by
      filter_upwards [Lp.coeFn_add f (c • Lp.const 1 P (1 : ℝ)),
        Lp.coeFn_smul c (Lp.const 1 P (1 : ℝ)), Lp.coeFn_const 1 P (1 : ℝ)] with ω hadd hsmul hconst
      simp only [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hconst, Function.const_apply,
        smul_eq_mul, mul_one]
    rw [l1ExpectedShortfall_apply, l1ExpectedShortfall_apply, rvExpectedShortfall_congr_ae hae,
      rvExpectedShortfall_add_const hβ (L1.integrable_coeFn f) c]
  · rw [l1ExpectedShortfall_apply, l1ExpectedShortfall_apply,
      rvExpectedShortfall_congr_ae (Lp.coeFn_smul c f),
      rvExpectedShortfall_const_smul_of_nonneg hβ (L1.integrable_coeFn f) hc]
  · rw [l1ExpectedShortfall_apply, l1ExpectedShortfall_apply, l1ExpectedShortfall_apply,
      rvExpectedShortfall_congr_ae (Lp.coeFn_add f g)]
    exact rvExpectedShortfall_add_le hβ (L1.integrable_coeFn f) (L1.integrable_coeFn g)

/-- Expected Shortfall on `Lp ℝ 1 P` is a convex risk measure relative to `Lp.const 1 P (1 : ℝ)`. -/
theorem isConvexRiskMeasure_l1ExpectedShortfall {P : Measure Ω} [IsProbabilityMeasure P]
    {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    IsConvexRiskMeasure (Lp.const 1 P (1 : ℝ)) (l1ExpectedShortfall P β) :=
  (isCoherentRiskMeasure_l1ExpectedShortfall hβ).isConvexRiskMeasure

end ExpectedShortfallCoherence

section BoundedLossRockafellarUryasev

/-- For a measurable loss `L : Ω → ℝ` taking values in `Set.Icc 0 Lmax` under a probability
measure `P` and confidence level `α ∈ Set.Ioo 0 1`, `rvValueAtRisk P α L` lies in
`Set.Icc 0 Lmax`. -/
theorem rvValueAtRisk_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Ω → ℝ} (hL : Measurable L)
    {Lmax : ℝ} (hL_mem : ∀ ω, L ω ∈ Set.Icc 0 Lmax)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    rvValueAtRisk P α L ∈ Set.Icc 0 Lmax := by
  have hP_map : IsProbabilityMeasure (P.map L) :=
    ⟨by rw [Measure.map_apply hL MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hae : ∀ᵐ x ∂(P.map L), x ∈ Set.Icc 0 Lmax :=
    (ae_map_iff hL.aemeasurable measurableSet_Icc).mpr (ae_of_all P hL_mem)
  rw [rvValueAtRisk_apply, valueAtRisk_apply]
  exact ordConnected_Icc.quantile_mem hae hα.1 hα.2

/-- For a measurable loss `L : Ω → ℝ` taking values in `Set.Icc 0 Lmax` under a probability
measure `P` and confidence level `α ∈ Set.Ioo 0 1`, `rvExpectedShortfall P α L` equals the
infimum of the Rockafellar–Uryasev objective over `Set.Icc 0 Lmax`. -/
theorem rvExpectedShortfall_eq_sInf_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Ω → ℝ} (hL : Measurable L)
    {Lmax : ℝ} (hL_mem : ∀ ω, L ω ∈ Set.Icc 0 Lmax)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    rvExpectedShortfall P α L =
      sInf ((fun t : ℝ ↦ t + (1 - α)⁻¹ * ∫ ω, max (L ω - t) 0 ∂P) '' Set.Icc 0 Lmax) := by
  have hP_map : IsProbabilityMeasure (P.map L) :=
    ⟨by rw [Measure.map_apply hL MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hL_int : Integrable L P := by
    refine Integrable.of_bound hL.aestronglyMeasurable Lmax (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hL_mem ω).1]
    exact (hL_mem ω).2
  have hid_int : Integrable id (P.map L) :=
    (integrable_map_measure aestronglyMeasurable_id hL.aemeasurable).mpr hL_int
  have hobj_eq : ∀ t : ℝ,
      t + (1 - α)⁻¹ * ∫ ω, max (L ω - t) 0 ∂P = rockafellarUryasevObj (P.map L) α t := fun t ↦ by
    rw [rockafellarUryasevObj_apply,
      integral_map hL.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  have hleast : IsLeast
      ((fun t : ℝ ↦ t + (1 - α)⁻¹ * ∫ ω, max (L ω - t) 0 ∂P) '' Set.Icc 0 Lmax)
      (rvExpectedShortfall P α L) := by
    refine ⟨⟨rvValueAtRisk P α L, rvValueAtRisk_mem_Icc hL hL_mem hα, ?_⟩, ?_⟩
    · dsimp only
      rw [hobj_eq, rvValueAtRisk_apply, rockafellarUryasevObj_valueAtRisk hid_int hα,
        rvExpectedShortfall_apply]
    · rintro y ⟨t, _, rfl⟩
      dsimp only
      rw [hobj_eq, rvExpectedShortfall_apply]
      exact expectedShortfall_le_rockafellarUryasevObj hid_int hα t
  exact hleast.csInf_eq.symm

end BoundedLossRockafellarUryasev

/-! ### Convexity, non-coherence, and Donsker–Varadhan duality of entropic risk -/

section EntropicRiskDuality
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Every bounded measurable real function `X : Ω → ℝ` on a finite measure space is integrable and
has integrable scaled exponential `ω ↦ Real.exp (γ * X ω)`. -/
theorem integrable_exp_mul_of_measurable_of_bdd (P : Measure Ω) [IsFiniteMeasure P] (γ : ℝ)
    {X : Ω → ℝ} (hX_meas : Measurable X) (hX_bdd : ∃ M, ∀ ω, |X ω| ≤ M) :
    Integrable X P ∧ Integrable (fun ω ↦ Real.exp (γ * X ω)) P := by
  rcases hX_bdd with ⟨M, hXM⟩
  refine ⟨.of_bound hX_meas.aestronglyMeasurable M (ae_of_all _ hXM),
    .of_bound (hX_meas.const_mul γ).exp.aestronglyMeasurable (Real.exp (|γ| * max M 0))
      (ae_of_all _ fun ω ↦ ?_)⟩
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_mul γ (X ω)).trans_le
    (mul_le_mul_of_nonneg_left ((hXM ω).trans (le_max_left M 0)) (abs_nonneg γ))))

/-- `entropicRisk` is invariant under `P`-almost-everywhere equality. -/
theorem entropicRisk_congr_ae {P : Measure Ω} {γ : ℝ} {X Y : Ω → ℝ} (hXY : X =ᵐ[P] Y) :
    entropicRisk P γ X = entropicRisk P γ Y := by
  rw [entropicRisk_apply, entropicRisk_apply]
  congr 2; exact integral_congr_ae (hXY.mono fun ω hω ↦ by dsimp only; rw [hω])

/-- On any probability space, `entropicRisk P γ 0 = 0`. -/
theorem entropicRisk_zero (P : Measure Ω) [IsProbabilityMeasure P] (γ : ℝ) :
    entropicRisk P γ 0 = 0 := by simp [entropicRisk_apply]

/-- On any probability space, for `γ ≠ 0`, the entropic risk of a constant `c` equals `c`. -/
theorem entropicRisk_const (P : Measure Ω) [IsProbabilityMeasure P] {γ : ℝ} (hγ : γ ≠ 0) (c : ℝ) :
    entropicRisk P γ (fun _ ↦ c) = c := by
  rw [entropicRisk_apply]
  simp only [integral_const, probReal_univ, one_smul, Real.log_exp, inv_mul_cancel_left₀ hγ]

/-- **Jensen lower bound for entropic risk**: `∫ ω, X ω ∂P ≤ entropicRisk P γ X`. -/
theorem integral_le_entropicRisk {P : Measure Ω} [IsProbabilityMeasure P] {γ : ℝ} (hγ : 0 < γ)
    {X : Ω → ℝ} (hX_meas : Measurable X) (hX_bdd : ∃ M, ∀ ω, |X ω| ≤ M) :
    ∫ ω, X ω ∂P ≤ entropicRisk P γ X := by
  obtain ⟨hX_int, hexp_int⟩ := integrable_exp_mul_of_measurable_of_bdd P γ hX_meas hX_bdd
  have hlog := Real.log_le_log (Real.exp_pos _) (convexOn_exp.map_integral_le
    Real.continuous_exp.continuousOn isClosed_univ (ae_of_all _ fun _ ↦ mem_univ _)
    (hX_int.const_mul γ) hexp_int)
  rw [Real.log_exp, integral_const_mul] at hlog; rw [entropicRisk_apply]
  have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hγ.le)
  rwa [inv_mul_cancel_left₀ hγ.ne'] at hmul

/-- **Almost-everywhere monotonicity of entropic risk** on bounded measurable functions. -/
theorem entropicRisk_mono_ae {P : Measure Ω} [IsProbabilityMeasure P] {γ : ℝ} (hγ : 0 < γ)
    {X Y : Ω → ℝ} (hX_meas : Measurable X) (hX_bdd : ∃ M, ∀ ω, |X ω| ≤ M)
    (hY_meas : Measurable Y) (hY_bdd : ∃ M, ∀ ω, |Y ω| ≤ M) (hXY : X ≤ᵐ[P] Y) :
    entropicRisk P γ X ≤ entropicRisk P γ Y := by
  have hX_exp := (integrable_exp_mul_of_measurable_of_bdd P γ hX_meas hX_bdd).2
  have hY_exp := (integrable_exp_mul_of_measurable_of_bdd P γ hY_meas hY_bdd).2
  rw [entropicRisk_apply, entropicRisk_apply]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (integral_exp_pos hX_exp)
    (integral_mono_ae hX_exp hY_exp
      (hXY.mono fun _ hω ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hγ.le))))
    (inv_nonneg.mpr hγ.le)

/-- Pointwise monotonicity of `ProbabilityTheory.entropicRisk` on bounded measurable losses. -/
theorem entropicRisk_mono {P : Measure Ω} [IsProbabilityMeasure P] {γ : ℝ} (hγ : 0 < γ)
    {X Y : Ω → ℝ} (hX_meas : Measurable X) (hX_bdd : ∃ M, ∀ ω, |X ω| ≤ M)
    (hY_meas : Measurable Y) (hY_bdd : ∃ M, ∀ ω, |Y ω| ≤ M) (hXY : X ≤ Y) :
    entropicRisk P γ X ≤ entropicRisk P γ Y :=
  entropicRisk_mono_ae hγ hX_meas hX_bdd hY_meas hY_bdd (ae_of_all _ hXY)

/-- **Cash-translation equivariance of entropic risk** when `ω ↦ Real.exp (γ * X ω)` is
`P`-integrable and `γ ≠ 0`. -/
theorem entropicRisk_add_const_of_integrable_exp {P : Measure Ω} [IsProbabilityMeasure P]
    {γ : ℝ} (hγ : γ ≠ 0) {X : Ω → ℝ} (hexp : Integrable (fun ω ↦ Real.exp (γ * X ω)) P) (c : ℝ) :
    entropicRisk P γ (fun ω ↦ X ω + c) = entropicRisk P γ X + c := by
  have hrewrite : (fun ω ↦ Real.exp (γ * (X ω + c))) =
      fun ω ↦ Real.exp (γ * c) * Real.exp (γ * X ω) := by
    ext ω; rw [mul_add, Real.exp_add, mul_comm]
  rw [entropicRisk_apply, entropicRisk_apply, hrewrite, integral_const_mul,
    Real.log_mul (Real.exp_pos _).ne' (integral_exp_pos hexp).ne', Real.log_exp,
    mul_add, inv_mul_cancel_left₀ hγ, add_comm]

/-- **Cash-translation equivariance of entropic risk** for bounded measurable `X : Ω → ℝ`. -/
theorem entropicRisk_add_const {P : Measure Ω} [IsProbabilityMeasure P] {γ : ℝ} (hγ : 0 < γ)
    {X : Ω → ℝ} (hX_meas : Measurable X) (hX_bdd : ∃ M, ∀ ω, |X ω| ≤ M) (c : ℝ) :
    entropicRisk P γ (fun ω ↦ X ω + c) = entropicRisk P γ X + c :=
  entropicRisk_add_const_of_integrable_exp hγ.ne'
    (integrable_exp_mul_of_measurable_of_bdd P γ hX_meas hX_bdd).2 c

private lemma memLp_exp_scale_mul (P : Measure Ω) [IsFiniteMeasure P] (γ : ℝ) {X : Ω → ℝ}
    (hX_meas : Measurable X) {M s : ℝ} (hXM : ∀ ω, |X ω| ≤ M) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (p : ℝ) : MemLp (fun ω ↦ Real.exp (s * (γ * X ω))) (ENNReal.ofReal p) P := by
  refine memLp_of_bounded (a := 0) (b := Real.exp (|γ| * max M 0))
    (ae_of_all _ fun ω ↦ ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)⟩)
    ((hX_meas.const_mul γ).const_mul s).exp.aestronglyMeasurable (ENNReal.ofReal p)
  rw [abs_mul, abs_mul, abs_of_pos hs0]
  exact (mul_le_mul hs1 (mul_le_mul_of_nonneg_left
    ((hXM ω).trans (le_max_left M 0)) (abs_nonneg γ)) (by positivity) zero_le_one).trans_eq
    (one_mul _)

/-- **Convexity of entropic risk** on bounded measurable functions via Hölder's inequality. -/
theorem entropicRisk_convex_le {P : Measure Ω} [IsProbabilityMeasure P] {γ : ℝ} (hγ : 0 < γ)
    {X Y : Ω → ℝ} (hX_meas : Measurable X) (hX_bdd : ∃ M, ∀ ω, |X ω| ≤ M)
    (hY_meas : Measurable Y) (hY_bdd : ∃ M, ∀ ω, |Y ω| ≤ M)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    entropicRisk P γ ((1 - t) • X + t • Y) ≤
      (1 - t) * entropicRisk P γ X + t * entropicRisk P γ Y := by
  rcases ht0.eq_or_lt with rfl | ht0_pos
  · simp
  rcases ht1.eq_or_lt with rfl | ht1_lt
  · simp
  rcases hX_bdd with ⟨MX, hXM⟩; rcases hY_bdd with ⟨MY, hYM⟩
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1_lt
  set p := (1 - t)⁻¹; set q := t⁻¹
  have hpq : p.HolderConjugate q :=
    Real.holderConjugate_iff.mpr ⟨(one_lt_inv₀ h1t_pos).mpr (by linarith), by simp [p, q]⟩
  set f : Ω → ℝ := fun ω ↦ Real.exp ((1 - t) * (γ * X ω))
  set g : Ω → ℝ := fun ω ↦ Real.exp (t * (γ * Y ω))
  have hf_pow : (fun ω ↦ f ω ^ p) = fun ω ↦ Real.exp (γ * X ω) := by
    ext ω; simp only [f, p, ← Real.exp_mul]; congr 1; field_simp [h1t_pos.ne']
  have hg_pow : (fun ω ↦ g ω ^ q) = fun ω ↦ Real.exp (γ * Y ω) := by
    ext ω; simp only [g, q, ← Real.exp_mul]; congr 1; field_simp [ht0_pos.ne']
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    (memLp_exp_scale_mul P γ hX_meas hXM h1t_pos (by linarith) p)
    (memLp_exp_scale_mul P γ hY_meas hYM ht0_pos ht1_lt.le q)
  set Z : Ω → ℝ := (1 - t) • X + t • Y
  have hprod : (fun ω ↦ Real.exp (γ * Z ω)) = fun ω ↦ f ω * g ω := by
    ext ω; simp only [Z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, f, g, ← Real.exp_add]; ring_nf
  have hX_pos := integral_exp_pos (integrable_exp_mul_of_measurable_of_bdd P γ hX_meas ⟨MX, hXM⟩).2
  have hY_pos := integral_exp_pos (integrable_exp_mul_of_measurable_of_bdd P γ hY_meas ⟨MY, hYM⟩).2
  have hZ_bdd : ∀ ω, |Z ω| ≤ max MX 0 + max MY 0 := fun ω ↦ by
    simp only [Z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul, abs_of_pos h1t_pos, abs_of_pos ht0_pos]
      exact (add_le_add
        (mul_le_mul (by linarith) ((hXM ω).trans (le_max_left MX 0)) (abs_nonneg _) zero_le_one)
        (mul_le_mul ht1_lt.le ((hYM ω).trans (le_max_left MY 0)) (abs_nonneg _)
          zero_le_one)).trans_eq (by ring))
  have hZ_pos : 0 < ∫ ω, Real.exp (γ * Z ω) ∂P := integral_exp_pos
    (integrable_exp_mul_of_measurable_of_bdd P γ
      ((hX_meas.const_mul (1 - t)).add (hY_meas.const_mul t)) ⟨_, hZ_bdd⟩).2
  rw [hf_pow, hg_pow, (by simp [p] : 1 / p = 1 - t), (by simp [q] : 1 / q = t), ← hprod] at hholder
  have hlog := Real.log_le_log hZ_pos hholder
  rw [Real.log_mul (Real.rpow_pos_of_pos hX_pos _).ne' (Real.rpow_pos_of_pos hY_pos _).ne',
    Real.log_rpow hX_pos, Real.log_rpow hY_pos] at hlog
  rw [entropicRisk_apply, entropicRisk_apply, entropicRisk_apply]
  linarith [mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hγ.le)]

/-- **Entropic risk on bounded continuous functions** (`Ω →ᵇ ℝ`). -/
noncomputable def bcfEntropicRisk [TopologicalSpace Ω]
    (P : Measure Ω) (γ : ℝ) (f : Ω →ᵇ ℝ) : ℝ := entropicRisk P γ f

/-- Definitional equality for `ProbabilityTheory.bcfEntropicRisk`. -/
lemma bcfEntropicRisk_def [TopologicalSpace Ω] (P : Measure Ω) (γ : ℝ) :
    bcfEntropicRisk P γ = fun f : Ω →ᵇ ℝ ↦ entropicRisk P γ f := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.bcfEntropicRisk`. -/
@[simp, grind =] lemma bcfEntropicRisk_apply [TopologicalSpace Ω]
    (P : Measure Ω) (γ : ℝ) (f : Ω →ᵇ ℝ) : bcfEntropicRisk P γ f = entropicRisk P γ f := by rfl

/-- `bcfEntropicRisk P γ` (`0 < γ`) is a convex risk measure on `Ω →ᵇ ℝ`. -/
theorem isConvexRiskMeasure_bcfEntropicRisk [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {γ : ℝ} (hγ : 0 < γ) :
    IsConvexRiskMeasure (BoundedContinuousFunction.const Ω (1 : ℝ)) (bcfEntropicRisk P γ) := by
  have hbdd : ∀ f : Ω →ᵇ ℝ, ∃ M, ∀ ω, |f ω| ≤ M := fun f ↦
    ⟨‖f‖, fun ω ↦ by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm ω⟩
  refine ⟨⟨fun f g hfg ↦ entropicRisk_mono hγ f.continuous.measurable (hbdd f)
      g.continuous.measurable (hbdd g) hfg, fun f c ↦ ?_⟩,
    convex_univ, fun f _ g _ a b _ hb hab ↦ ?_⟩
  · have hcoe : (⇑(f + c • BoundedContinuousFunction.const Ω (1 : ℝ))) = fun ω ↦ f ω + c := by
      ext ω; simp
    rw [bcfEntropicRisk_apply, bcfEntropicRisk_apply, hcoe]
    exact entropicRisk_add_const hγ f.continuous.measurable (hbdd f) c
  · have ha1 : a = 1 - b := by linarith
    have hcoe : (⇑(a • f + b • g)) = (1 - b) • (f : Ω → ℝ) + b • (g : Ω → ℝ) := by
      ext ω; simp [ha1]
    rw [bcfEntropicRisk_apply, bcfEntropicRisk_apply, bcfEntropicRisk_apply, hcoe, ha1]
    simpa only [smul_eq_mul] using entropicRisk_convex_le hγ f.continuous.measurable (hbdd f)
      g.continuous.measurable (hbdd g) hb (by linarith)

/-- **Failure of positive homogeneity for entropic risk** on `Fin 2` at `γ = 1`. -/
theorem two_mul_entropicRisk_lt_entropicRisk_two_smul :
    let P := uniformOn (Set.univ : Set (Fin 2))
    let X : Fin 2 → ℝ := fun i ↦ (i.val : ℝ)
    2 * entropicRisk P 1 X < entropicRisk P 1 ((2 : ℝ) • X) := by
  intro P X
  have h1 : ∫ ω, Real.exp (1 * X ω) ∂P = (1 + Real.exp 1) / 2 := by
    rw [TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, Fin.sum_univ_two]
    simp [X]; ring
  have h2 : ∫ ω, Real.exp (1 * (((2 : ℝ) • X) ω)) ∂P = (1 + Real.exp 2) / 2 := by
    rw [TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, Fin.sum_univ_two]
    simp [X]; ring
  rw [entropicRisk_apply, entropicRisk_apply, h1, h2, inv_one, one_mul, one_mul]
  rw [(by rw [Real.log_pow, Nat.cast_ofNat] :
    2 * Real.log ((1 + Real.exp 1) / 2) = Real.log (((1 + Real.exp 1) / 2) ^ 2))]
  refine Real.log_lt_log (pow_pos (by positivity) 2) ?_
  have hexp2 : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_one]
  linarith [hexp2, sq_pos_of_ne_zero (sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr one_pos).ne')]

/-- Entropic risk at `γ = 1` on `Fin 2 →ᵇ ℝ` under `uniformOn Set.univ` is not coherent. -/
theorem not_isCoherentRiskMeasure_bcfEntropicRisk_fin2 :
    ¬ IsCoherentRiskMeasure (BoundedContinuousFunction.const (Fin 2) (1 : ℝ))
        (bcfEntropicRisk (uniformOn (Set.univ : Set (Fin 2))) 1) := by
  intro hcoh
  let X : Fin 2 →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun i : Fin 2 ↦ (i.val : ℝ), continuous_of_discreteTopology⟩
  have hhom := hcoh.map_smul_of_nonneg (c := (2 : ℝ)) (by norm_num) X
  rw [bcfEntropicRisk_apply, bcfEntropicRisk_apply] at hhom
  have hcoe1 : (X : Fin 2 → ℝ) = fun i : Fin 2 ↦ (i.val : ℝ) := rfl
  have hcoe2 : (((2 : ℝ) • X : Fin 2 →ᵇ ℝ) : Fin 2 → ℝ) =
      (2 : ℝ) • fun i : Fin 2 ↦ (i.val : ℝ) := by ext i; simp [X]
  rw [hcoe1, hcoe2] at hhom
  exact two_mul_entropicRisk_lt_entropicRisk_two_smul.ne hhom.symm

/-- **Donsker–Varadhan variational upper bound** for `ProbabilityTheory.entropicRisk`. -/
theorem entropicRisk_duality_le {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {γ : ℝ} (hγ : 0 < γ) {X : Ω → ℝ} (hX_meas : Measurable X) (hX_bdd : ∃ M, ∀ ω, |X ω| ≤ M)
    (hkl : klDiv Q P ≠ ∞) :
    (∫ ω, X ω ∂Q) - γ⁻¹ * (klDiv Q P).toReal ≤ entropicRisk P γ X := by
  have hQ := (integrable_exp_mul_of_measurable_of_bdd Q γ hX_meas hX_bdd).1
  have hP := (integrable_exp_mul_of_measurable_of_bdd P γ hX_meas hX_bdd).2
  have hle : (∫ ω, γ * X ω ∂Q) - Real.log (∫ ω, Real.exp (γ * X ω) ∂P) ≤ (klDiv Q P).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hkl).mp
      (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (μ := Q) (ν := P)
        (f := fun ω ↦ γ * X ω) (hQ.const_mul γ) hP)
  rw [integral_const_mul] at hle; rw [entropicRisk_apply]
  have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hγ.le)
  rw [mul_sub, inv_mul_cancel_left₀ hγ.ne'] at hmul; linarith

/-- For bounded measurable `X`, `P.tilted (fun ω ↦ γ * X ω)` is a probability measure. -/
theorem isProbabilityMeasure_tilted_mul {P : Measure Ω} [IsProbabilityMeasure P] (γ : ℝ)
    {X : Ω → ℝ} (hX_meas : Measurable X) (hX_bdd : ∃ M, ∀ ω, |X ω| ≤ M) :
    IsProbabilityMeasure (P.tilted (fun ω ↦ γ * X ω)) :=
  isProbabilityMeasure_tilted (integrable_exp_mul_of_measurable_of_bdd P γ hX_meas hX_bdd).2

/-- For bounded measurable `X`, `klDiv (P.tilted (fun ω ↦ γ * X ω)) P ≠ ∞`. -/
theorem klDiv_tilted_mul_ne_top {P : Measure Ω} [IsProbabilityMeasure P] (γ : ℝ)
    {X : Ω → ℝ} (hX_meas : Measurable X) (hX_bdd : ∃ M, ∀ ω, |X ω| ≤ M) :
    klDiv (P.tilted (fun ω ↦ γ * X ω)) P ≠ ∞ := by
  set f : Ω → ℝ := fun ω ↦ γ * X ω
  have hfP := (integrable_exp_mul_of_measurable_of_bdd P γ hX_meas hX_bdd).2
  let _ : IsProbabilityMeasure (P.tilted f) := isProbabilityMeasure_tilted hfP
  have hf_tilt :=
    (integrable_exp_mul_of_measurable_of_bdd (P.tilted f) γ hX_meas hX_bdd).1.const_mul γ
  have h_ac : P.tilted f ≪ P := tilted_absolutelyContinuous P f
  have h_llr_ae : llr (P.tilted f) P =ᵐ[P.tilted f]
      fun ω ↦ f ω - Real.log (∫ z, Real.exp (f z) ∂P) := by
    filter_upwards [h_ac.ae_le (llr_tilted_left Measure.AbsolutelyContinuous.rfl hfP
      (hX_meas.const_mul γ).aemeasurable), h_ac.ae_le (llr_self P)] with ω h1 h2
    rw [h1, h2, Pi.zero_apply, add_zero]
  exact klDiv_ne_top h_ac ((integrable_congr h_llr_ae).mpr (hf_tilt.sub (integrable_const _)))

/-- **Bregman–Gibbs variational gap identity** for `ProbabilityTheory.entropicRisk`. -/
theorem entropicRisk_sub_duality_eq_inv_mul_klDiv {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {γ : ℝ} (hγ : 0 < γ)
    {X : Ω → ℝ} (hX_meas : Measurable X) (hX_bdd : ∃ M, ∀ ω, |X ω| ≤ M) (hkl : klDiv Q P ≠ ∞) :
    entropicRisk P γ X - ((∫ ω, X ω ∂Q) - γ⁻¹ * (klDiv Q P).toReal) =
      γ⁻¹ * (klDiv Q (P.tilted (fun ω ↦ γ * X ω))).toReal := by
  obtain ⟨hQP, hllr_QP⟩ := klDiv_ne_top_iff.mp hkl
  set f : Ω → ℝ := fun ω ↦ γ * X ω
  have hfP := (integrable_exp_mul_of_measurable_of_bdd P γ hX_meas hX_bdd).2
  let _ : IsProbabilityMeasure (P.tilted f) := isProbabilityMeasure_tilted hfP
  have hfQ := (integrable_exp_mul_of_measurable_of_bdd Q γ hX_meas hX_bdd).1.const_mul γ
  have hQ_tilt : Q ≪ P.tilted f := hQP.trans (absolutelyContinuous_tilted hfP)
  have hkl_tilt : (klDiv Q (P.tilted f)).toReal =
      (klDiv Q P).toReal - γ * (∫ ω, X ω ∂Q) + Real.log (∫ z, Real.exp (f z) ∂P) := by
    rw [toReal_klDiv_of_measure_eq hQ_tilt (by simp), toReal_klDiv_of_measure_eq hQP (by simp),
      integral_llr_tilted_right hQP hfQ hfP hllr_QP]
    simp only [f, integral_const_mul]
  rw [hkl_tilt, entropicRisk_apply, mul_add, mul_sub, inv_mul_cancel_left₀ hγ.ne']; ring

/-- **Donsker–Varadhan Gibbs attainment** at `Q* = P.tilted (fun ω ↦ γ * X ω)`. -/
theorem entropicRisk_duality_tilted_eq {P : Measure Ω} [IsProbabilityMeasure P] {γ : ℝ}
    (hγ : 0 < γ) {X : Ω → ℝ} (hX_meas : Measurable X) (hX_bdd : ∃ M, ∀ ω, |X ω| ≤ M) :
    (∫ ω, X ω ∂(P.tilted (fun ω ↦ γ * X ω))) -
      γ⁻¹ * (klDiv (P.tilted (fun ω ↦ γ * X ω)) P).toReal = entropicRisk P γ X := by
  let _ : IsProbabilityMeasure (P.tilted (fun ω ↦ γ * X ω)) :=
    isProbabilityMeasure_tilted_mul (P := P) γ hX_meas hX_bdd
  have hgap := entropicRisk_sub_duality_eq_inv_mul_klDiv (P := P)
    (Q := P.tilted (fun ω ↦ γ * X ω)) hγ hX_meas hX_bdd (klDiv_tilted_mul_ne_top γ hX_meas hX_bdd)
  rw [klDiv_self, ENNReal.toReal_zero, mul_zero, sub_eq_zero] at hgap; exact hgap.symm

/-- **Uniqueness of the Gibbs optimizer** `Q = P.tilted (fun ω ↦ γ * X ω)`. -/
theorem entropicRisk_duality_eq_iff {P Q : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {γ : ℝ} (hγ : 0 < γ)
    {X : Ω → ℝ} (hX_meas : Measurable X) (hX_bdd : ∃ M, ∀ ω, |X ω| ≤ M) (hkl : klDiv Q P ≠ ∞) :
    (∫ ω, X ω ∂Q) - γ⁻¹ * (klDiv Q P).toReal = entropicRisk P γ X ↔
      Q = P.tilted (fun ω ↦ γ * X ω) := by
  refine ⟨fun heq ↦ ?_, fun hQ ↦ hQ ▸ entropicRisk_duality_tilted_eq hγ hX_meas hX_bdd⟩
  let _ : IsProbabilityMeasure (P.tilted (fun ω ↦ γ * X ω)) :=
    isProbabilityMeasure_tilted_mul (P := P) γ hX_meas hX_bdd
  obtain ⟨hQP, hllr_QP⟩ := klDiv_ne_top_iff.mp hkl
  have hfP := (integrable_exp_mul_of_measurable_of_bdd P γ hX_meas hX_bdd).2
  have hfQ := (integrable_exp_mul_of_measurable_of_bdd Q γ hX_meas hX_bdd).1.const_mul γ
  have hkl_tilt_ne : klDiv Q (P.tilted (fun ω ↦ γ * X ω)) ≠ ∞ :=
    klDiv_ne_top (hQP.trans (absolutelyContinuous_tilted hfP))
      (integrable_llr_tilted_right hQP hfQ hllr_QP hfP)
  have hgap := entropicRisk_sub_duality_eq_inv_mul_klDiv hγ hX_meas hX_bdd hkl
  rw [heq, sub_self, eq_comm, mul_eq_zero, inv_eq_zero] at hgap
  exact klDiv_eq_zero_iff.mp (((ENNReal.toReal_eq_zero_iff _).mp
    (hgap.resolve_left hγ.ne')).resolve_right hkl_tilt_ne)

end EntropicRiskDuality

end ProbabilityTheory
