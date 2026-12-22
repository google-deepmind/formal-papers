/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Probability.Decision.RiskMeasure
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import TauCeti.Analysis.Convex.EffectiveDomain.Basic

/-!
# Risk-Envelope Generators, Ambiguity Sets, and Induced Coherent Risk Measures

This module develops finite-state convex risk-envelope generators `g : (ι → ℝ) → EReal`,
ambiguity sets `PaperLib.ProbabilityTheory.RiskEnvelope.ambiguitySet`, induced real and
extended-real risk measures `PaperLib.ProbabilityTheory.RiskEnvelope.riskMeasure` and
`PaperLib.ProbabilityTheory.RiskEnvelope.erealRiskMeasure`, and parametric monotone families
`PaperLib.ProbabilityTheory.RiskEnvelope.IsParametricGenerator`.

## Main declarations

* `PaperLib.ProbabilityTheory.RiskEnvelope.ambiguitySet`: ambiguity set
  $\{q \in \Delta_\iota \mid g(q) \le 0\}$ over `ProbabilityTheory.IsProbDist`.
* `PaperLib.ProbabilityTheory.RiskEnvelope.erealRiskMeasure`,
  `PaperLib.ProbabilityTheory.RiskEnvelope.riskMeasure`: extended-real and real worst-case
  expectation functionals over `ambiguitySet g`.
* `PaperLib.ProbabilityTheory.RiskEnvelope.IsGenerator`: risk-envelope generator predicate
  requiring `TauCeti.IsProper g`, convex real epigraph, lower semicontinuity, and a simplex
  Slater point.
* `PaperLib.ProbabilityTheory.RiskEnvelope.IsParametricGenerator`: parametric family on $(0, 1)$
  of generators satisfying strict monotonicity on `IsProbDist`, forcing finiteness on the simplex.
* `PaperLib.ProbabilityTheory.RiskEnvelope.convex_ambiguitySet`,
  `PaperLib.ProbabilityTheory.RiskEnvelope.isClosed_ambiguitySet`,
  `PaperLib.ProbabilityTheory.RiskEnvelope.isCompact_ambiguitySet`,
  `PaperLib.ProbabilityTheory.RiskEnvelope.nonempty_ambiguitySet`: convexity, closedness,
  compactness, and nonemptiness of the ambiguity set.
* `PaperLib.ProbabilityTheory.RiskEnvelope.exists_mem_ambiguitySet_isGreatest`,
  `PaperLib.ProbabilityTheory.RiskEnvelope.coe_riskMeasure_eq_erealRiskMeasure`,
  `PaperLib.ProbabilityTheory.RiskEnvelope.isCoherentRiskMeasure_of_nonempty_compact_probDist`,
  `PaperLib.ProbabilityTheory.RiskEnvelope.isCoherentRiskMeasure_riskMeasure`: worst-case
  attainment, real/extended-real bridge, and coherence
  (`ProbabilityTheory.IsCoherentRiskMeasure 1`).
* `PaperLib.ProbabilityTheory.RiskEnvelope.ambiguitySet_mono`,
  `PaperLib.ProbabilityTheory.RiskEnvelope.riskMeasure_mono_param`,
  `PaperLib.ProbabilityTheory.RiskEnvelope.erealRiskMeasure_mono_param`: monotonicity in the risk
  parameter $\delta \in (0, 1)$.
* `PaperLib.ProbabilityTheory.RiskEnvelope.riskMeasure_eq_sum_of_ambiguitySet_eq_singleton`,
  `PaperLib.ProbabilityTheory.RiskEnvelope.riskMeasure_eq_sup'_of_ambiguitySet_eq_isProbDist`,
  `PaperLib.ProbabilityTheory.RiskEnvelope.riskMeasure_le_iff_of_ambiguitySet_eq_isProbDist`:
  risk-neutral and worst-case specializations.
* `PaperLib.ProbabilityTheory.RiskEnvelope.exists_pos_mem_ambiguitySet`,
  `PaperLib.ProbabilityTheory.RiskEnvelope.erealRiskMeasure_eq_top_iff`,
  `PaperLib.ProbabilityTheory.RiskEnvelope.erealRiskMeasure_eq_coe_riskMeasure_of_ne_top`:
  strictly positive ambiguity member when $\Delta_\iota \subseteq \mathrm{dom}\, g$ and exact
  finiteness characterization for nonnegative extended-real loss vectors.
* `PaperLib.ProbabilityTheory.RiskEnvelope.exists_isGenerator_fin2`,
  `PaperLib.ProbabilityTheory.RiskEnvelope.exists_not_isGenerator_fin2`,
  `PaperLib.ProbabilityTheory.RiskEnvelope.exists_isParametricGenerator_fin2`,
  `PaperLib.ProbabilityTheory.RiskEnvelope.exists_not_isParametricGenerator_fin2`: `Fin 2`
  witnesses.

## References

* F. Delbaen, *Coherent risk measures*, Blätter der DGVFM **24** (2000), no. 4, 733–739,
  doi:10.1007/bf02809088.
* R. T. Rockafellar, S. Uryasev, and M. Zabarankin, *Optimality conditions in portfolio analysis
  with general deviation measures*, Mathematical Programming **108** (2006), no. 2–3, 515–540,
  doi:10.1007/s10107-006-0721-9.
* R. T. Rockafellar and R. J. B. Wets, *Variational Analysis*, Springer, 1998,
  doi:10.1007/978-3-642-02431-3.
* A. Ruszczyński and A. Shapiro, *Optimization of convex risk functions*, Mathematics of
  Operations Research **31** (2006), no. 3, 433–452, doi:10.1287/moor.1050.0186.
* A. Shapiro, D. Dentcheva, and A. Ruszczyński, *Lectures on Stochastic Programming*, SIAM, 2009,
  doi:10.1137/1.9780898718751.
* Yue Yu, Zhenyu Gao, Sarah H. Q. Li, Qinshuang Wei, John-Paul Clarke, et al., *Alpha-Fair
  Routing in Urban Air Mobility with Risk-Aware Constraints*, arXiv:2310.00135 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set
open scoped BigOperators

namespace PaperLib.ProbabilityTheory.RiskEnvelope

open _root_.ProbabilityTheory

section CoreDefs

variable {ι : Type*} [Fintype ι]

/-- Ambiguity set $Q(g) = \{q \in \Delta_\iota \mid g(q) \le 0\}$ generated by
`g : (ι → ℝ) → EReal` over finite probability distributions `ProbabilityTheory.IsProbDist`. -/
@[expose]
def ambiguitySet (g : (ι → ℝ) → EReal) : Set (ι → ℝ) :=
  {q | IsProbDist q ∧ g q ≤ (0 : EReal)}

/-- Definitional equality for `PaperLib.ProbabilityTheory.RiskEnvelope.ambiguitySet`. -/
lemma ambiguitySet_def (g : (ι → ℝ) → EReal) :
    ambiguitySet g = {q | IsProbDist q ∧ g q ≤ (0 : EReal)} :=
  rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.RiskEnvelope.ambiguitySet`. -/
@[grind =]
lemma mem_ambiguitySet_iff {g : (ι → ℝ) → EReal} {q : ι → ℝ} :
    q ∈ ambiguitySet g ↔ IsProbDist q ∧ g q ≤ (0 : EReal) :=
  Iff.rfl

/-- Extended-real worst-case risk functional
$\tilde{\rho}_g(\eta) = \sup_{q \in Q(g)} \sum_{i \in \iota} q_i \eta_i$ on `ι → EReal`. -/
@[expose]
def erealRiskMeasure (g : (ι → ℝ) → EReal) (η : ι → EReal) : EReal :=
  sSup ((fun q : ι → ℝ ↦ ∑ i, (q i : EReal) * η i) '' ambiguitySet g)

/-- Definitional equality for `PaperLib.ProbabilityTheory.RiskEnvelope.erealRiskMeasure`. -/
lemma erealRiskMeasure_def (g : (ι → ℝ) → EReal) :
    erealRiskMeasure g =
      fun η ↦ sSup ((fun q : ι → ℝ ↦ ∑ i, (q i : EReal) * η i) '' ambiguitySet g) :=
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.RiskEnvelope.erealRiskMeasure`. -/
@[grind =]
lemma erealRiskMeasure_apply (g : (ι → ℝ) → EReal) (η : ι → EReal) :
    erealRiskMeasure g η =
      sSup ((fun q : ι → ℝ ↦ ∑ i, (q i : EReal) * η i) '' ambiguitySet g) :=
  rfl

/-- Real worst-case risk functional
$\rho_g(\eta) = \sup_{q \in Q(g)} \sum_{i \in \iota} q_i \eta_i$ on `ι → ℝ`. -/
@[expose]
def riskMeasure (g : (ι → ℝ) → EReal) (η : ι → ℝ) : ℝ :=
  sSup ((fun q : ι → ℝ ↦ ∑ i, q i * η i) '' ambiguitySet g)

/-- Definitional equality for `PaperLib.ProbabilityTheory.RiskEnvelope.riskMeasure`. -/
lemma riskMeasure_def (g : (ι → ℝ) → EReal) :
    riskMeasure g = fun η ↦ sSup ((fun q : ι → ℝ ↦ ∑ i, q i * η i) '' ambiguitySet g) :=
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.RiskEnvelope.riskMeasure`. -/
@[grind =]
lemma riskMeasure_apply (g : (ι → ℝ) → EReal) (η : ι → ℝ) :
    riskMeasure g η = sSup ((fun q : ι → ℝ ↦ ∑ i, q i * η i) '' ambiguitySet g) :=
  rfl

/-- Convex risk-envelope generator predicate on `(ι → ℝ) → EReal`: properness, convex real
epigraph, lower semicontinuity, and existence of a Slater probability distribution with
`g p < 0`. -/
@[expose]
def IsGenerator (g : (ι → ℝ) → EReal) : Prop :=
  TauCeti.IsProper g ∧ Convex ℝ {p : (ι → ℝ) × ℝ | g p.1 ≤ (p.2 : EReal)} ∧
    LowerSemicontinuous g ∧ ∃ p : ι → ℝ, IsProbDist p ∧ g p < (0 : EReal)

/-- Definitional equality for `PaperLib.ProbabilityTheory.RiskEnvelope.IsGenerator`. -/
lemma isGenerator_def (g : (ι → ℝ) → EReal) :
    IsGenerator g = (TauCeti.IsProper g ∧ Convex ℝ {p : (ι → ℝ) × ℝ | g p.1 ≤ (p.2 : EReal)} ∧
      LowerSemicontinuous g ∧ ∃ p : ι → ℝ, IsProbDist p ∧ g p < (0 : EReal)) :=
  rfl

/-- Equivalence characterization of `PaperLib.ProbabilityTheory.RiskEnvelope.IsGenerator`. -/
@[grind =]
lemma isGenerator_iff {g : (ι → ℝ) → EReal} :
    IsGenerator g ↔ TauCeti.IsProper g ∧ Convex ℝ {p : (ι → ℝ) × ℝ | g p.1 ≤ (p.2 : EReal)} ∧
      LowerSemicontinuous g ∧ ∃ p : ι → ℝ, IsProbDist p ∧ g p < (0 : EReal) :=
  Iff.rfl

/-- Every risk-envelope generator is proper (`TauCeti.IsProper`). -/
lemma IsGenerator.isProper {g : (ι → ℝ) → EReal} (hg : IsGenerator g) : TauCeti.IsProper g :=
  hg.1

/-- A risk-envelope generator never takes the value `⊥`. -/
lemma IsGenerator.ne_bot {g : (ι → ℝ) → EReal} (hg : IsGenerator g) (q : ι → ℝ) : g q ≠ ⊥ :=
  hg.1.ne_bot q

/-- A risk-envelope generator has convex real epigraph. -/
lemma IsGenerator.convex_epigraph {g : (ι → ℝ) → EReal} (hg : IsGenerator g) :
    Convex ℝ {p : (ι → ℝ) × ℝ | g p.1 ≤ (p.2 : EReal)} :=
  hg.2.1

/-- A risk-envelope generator is lower semicontinuous. -/
lemma IsGenerator.lowerSemicontinuous {g : (ι → ℝ) → EReal} (hg : IsGenerator g) :
    LowerSemicontinuous g :=
  hg.2.2.1

/-- A risk-envelope generator admits a Slater probability distribution with `g p < 0`. -/
lemma IsGenerator.exists_slater {g : (ι → ℝ) → EReal} (hg : IsGenerator g) :
    ∃ p : ι → ℝ, IsProbDist p ∧ g p < (0 : EReal) :=
  hg.2.2.2

/-- Any finite index type admitting a risk-envelope generator is nonempty. -/
lemma IsGenerator.nonempty_type {g : (ι → ℝ) → EReal} (hg : IsGenerator g) : Nonempty ι :=
  let ⟨_, hp, _⟩ := hg.exists_slater
  hp.nonempty

/-- Parametric risk-envelope generator family on $(0, 1)$: each slice `g δ` for
`δ ∈ Set.Ioo 0 1` satisfies `IsGenerator`, and `δ ↦ g δ q` is strictly antitone on `(0, 1)` for
every probability distribution `q`. -/
@[expose]
def IsParametricGenerator (g : ℝ → (ι → ℝ) → EReal) : Prop :=
  (∀ δ ∈ Set.Ioo (0 : ℝ) 1, IsGenerator (g δ)) ∧
    ∀ ⦃δ₁ δ₂ : ℝ⦄, 0 < δ₁ → δ₁ < δ₂ → δ₂ < 1 → ∀ q, IsProbDist q → g δ₂ q < g δ₁ q

/-- Definitional equality for
`PaperLib.ProbabilityTheory.RiskEnvelope.IsParametricGenerator`. -/
lemma isParametricGenerator_def (g : ℝ → (ι → ℝ) → EReal) :
    IsParametricGenerator g = ((∀ δ ∈ Set.Ioo (0 : ℝ) 1, IsGenerator (g δ)) ∧
      ∀ ⦃δ₁ δ₂ : ℝ⦄, 0 < δ₁ → δ₁ < δ₂ → δ₂ < 1 → ∀ q, IsProbDist q → g δ₂ q < g δ₁ q) :=
  rfl

/-- Equivalence characterization of
`PaperLib.ProbabilityTheory.RiskEnvelope.IsParametricGenerator`. -/
@[grind =]
lemma isParametricGenerator_iff {g : ℝ → (ι → ℝ) → EReal} :
    IsParametricGenerator g ↔ (∀ δ ∈ Set.Ioo (0 : ℝ) 1, IsGenerator (g δ)) ∧
      ∀ ⦃δ₁ δ₂ : ℝ⦄, 0 < δ₁ → δ₁ < δ₂ → δ₂ < 1 → ∀ q, IsProbDist q → g δ₂ q < g δ₁ q :=
  Iff.rfl

/-- Every slice of a parametric risk-envelope generator at `δ ∈ Set.Ioo 0 1` is a generator. -/
lemma IsParametricGenerator.isGenerator {g : ℝ → (ι → ℝ) → EReal}
    (hg : IsParametricGenerator g) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    IsGenerator (g δ) :=
  hg.1 δ hδ

/-- Strict antitonicity of a parametric generator on probability distributions over `(0, 1)`. -/
lemma IsParametricGenerator.strictAnti {g : ℝ → (ι → ℝ) → EReal}
    (hg : IsParametricGenerator g) {δ₁ δ₂ : ℝ} (h1 : 0 < δ₁) (h12 : δ₁ < δ₂) (h2 : δ₂ < 1)
    {q : ι → ℝ} (hq : IsProbDist q) :
    g δ₂ q < g δ₁ q :=
  hg.2 h1 h12 h2 q hq

/-- Weak antitonicity of a parametric generator on probability distributions over `(0, 1)`. -/
lemma IsParametricGenerator.anti_of_le {g : ℝ → (ι → ℝ) → EReal}
    (hg : IsParametricGenerator g) {δ₁ δ₂ : ℝ} (h1 : 0 < δ₁) (h12 : δ₁ ≤ δ₂) (h2 : δ₂ < 1)
    {q : ι → ℝ} (hq : IsProbDist q) :
    g δ₂ q ≤ g δ₁ q := by
  rcases h12.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (hg.strictAnti h1 hlt h2 hq).le

/-- Strict parametric monotonicity forces every slice `g δ` (`δ ∈ Set.Ioo 0 1`) of a parametric
generator to be finite (`≠ ⊤`) on every probability distribution `q`. -/
theorem IsParametricGenerator.ne_top_of_isProbDist {g : ℝ → (ι → ℝ) → EReal}
    (hg : IsParametricGenerator g) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {q : ι → ℝ}
    (hq : IsProbDist q) :
    g δ q ≠ ⊤ := by
  have hlt := hg.strictAnti (by linarith [hδ.1] : 0 < δ / 2) (by linarith [hδ.1]) hδ.2 hq
  exact (hlt.trans_le le_top).ne

/-- Every slice of a parametric generator at `δ ∈ Set.Ioo 0 1` never takes the value `⊥`. -/
lemma IsParametricGenerator.ne_bot {g : ℝ → (ι → ℝ) → EReal} (hg : IsParametricGenerator g)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (q : ι → ℝ) :
    g δ q ≠ ⊥ :=
  (hg.isGenerator hδ).ne_bot q

end CoreDefs

section AmbiguityGeometry

variable {ι : Type*} [Fintype ι]

/-- If `g₁ ≤ g₂` on probability distributions, then `ambiguitySet g₂ ⊆ ambiguitySet g₁`. -/
lemma ambiguitySet_mono_of_le {g₁ g₂ : (ι → ℝ) → EReal}
    (hle : ∀ q, IsProbDist q → g₁ q ≤ g₂ q) :
    ambiguitySet g₂ ⊆ ambiguitySet g₁ :=
  fun q hq ↦ ⟨hq.1, (hle q hq.1).trans hq.2⟩

/-- The ambiguity set `ambiguitySet g` is convex whenever the real epigraph of `g` is convex. -/
theorem convex_ambiguitySet_of_convex_epigraph {g : (ι → ℝ) → EReal}
    (hconv : Convex ℝ {p : (ι → ℝ) × ℝ | g p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ (ambiguitySet g) := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  refine ⟨⟨fun i ↦ add_nonneg (mul_nonneg ha (hq₁.1.nonneg i)) (mul_nonneg hb (hq₂.1.nonneg i)),
      ?_⟩, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hq₁.1.sum_eq_one, hq₂.1.sum_eq_one, mul_one]
    exact hab
  · have hmem := hconv (x := (q₁, (0 : ℝ))) (y := (q₂, (0 : ℝ))) hq₁.2 hq₂.2 ha hb hab
    simpa only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, mul_zero, add_zero, EReal.coe_zero] using hmem

/-- The ambiguity set `ambiguitySet g` of any risk-envelope generator `g` is convex. -/
theorem convex_ambiguitySet {g : (ι → ℝ) → EReal} (hg : IsGenerator g) :
    Convex ℝ (ambiguitySet g) :=
  convex_ambiguitySet_of_convex_epigraph hg.convex_epigraph

/-- The ambiguity set `ambiguitySet g` is closed whenever `g` is lower semicontinuous. -/
theorem isClosed_ambiguitySet_of_lowerSemicontinuous {g : (ι → ℝ) → EReal}
    (hlsc : LowerSemicontinuous g) :
    IsClosed (ambiguitySet g) := by
  have heq : ambiguitySet g =
      (⋂ i : ι, {q : ι → ℝ | 0 ≤ q i}) ∩ {q : ι → ℝ | ∑ i : ι, q i = 1} ∩
        (g ⁻¹' Set.Iic (0 : EReal)) := by
    ext q
    simp [ambiguitySet_def, isProbDist_iff, and_assoc]
  rw [heq]
  exact ((isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_eq (by fun_prop) continuous_const)).inter
    (hlsc.isClosed_preimage (0 : EReal))

/-- The ambiguity set `ambiguitySet g` of any risk-envelope generator `g` is closed. -/
theorem isClosed_ambiguitySet {g : (ι → ℝ) → EReal} (hg : IsGenerator g) :
    IsClosed (ambiguitySet g) :=
  isClosed_ambiguitySet_of_lowerSemicontinuous hg.lowerSemicontinuous

/-- The ambiguity set `ambiguitySet g` is compact whenever `g` is lower semicontinuous. -/
theorem isCompact_ambiguitySet_of_lowerSemicontinuous {g : (ι → ℝ) → EReal}
    (hlsc : LowerSemicontinuous g) :
    IsCompact (ambiguitySet g) :=
  (isCompact_univ_pi fun _ : ι ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_ambiguitySet_of_lowerSemicontinuous hlsc) fun _ hq i _ ↦ hq.1.mem_Icc i

/-- The ambiguity set `ambiguitySet g` of any risk-envelope generator `g` is compact. -/
theorem isCompact_ambiguitySet {g : (ι → ℝ) → EReal} (hg : IsGenerator g) :
    IsCompact (ambiguitySet g) :=
  isCompact_ambiguitySet_of_lowerSemicontinuous hg.lowerSemicontinuous

/-- The ambiguity set `ambiguitySet g` of any risk-envelope generator `g` is nonempty. -/
theorem nonempty_ambiguitySet {g : (ι → ℝ) → EReal} (hg : IsGenerator g) :
    (ambiguitySet g).Nonempty :=
  let ⟨p, hp, hlt⟩ := hg.exists_slater
  ⟨p, hp, hlt.le⟩

end AmbiguityGeometry

section RiskMeasureProperties

variable {ι : Type*} [Fintype ι]

private lemma bddAbove_image_sum_mul_probDist {Q : Set (ι → ℝ)}
    (hQ_prob : ∀ q ∈ Q, IsProbDist q) (η : ι → ℝ) :
    BddAbove ((fun q : ι → ℝ ↦ ∑ i, q i * η i) '' Q) := by
  by_cases hne : Q.Nonempty
  · obtain ⟨q₀, hq₀⟩ := hne
    have : Nonempty ι := (hQ_prob q₀ hq₀).nonempty
    refine ⟨Finset.univ.sup' Finset.univ_nonempty η, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    calc ∑ i, q i * η i
        ≤ ∑ i, q i * Finset.univ.sup' Finset.univ_nonempty η :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (Finset.le_sup' η (Finset.mem_univ i))
              ((hQ_prob q hq).nonneg i)
      _ = Finset.univ.sup' Finset.univ_nonempty η := by
          rw [← Finset.sum_mul, (hQ_prob q hq).sum_eq_one, one_mul]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty]
    exact bddAbove_empty

private lemma exists_mem_isGreatest_of_nonempty_compact {Q : Set (ι → ℝ)}
    (hQ_ne : Q.Nonempty) (hQ_comp : IsCompact Q) (η : ι → ℝ) :
    ∃ q ∈ Q, IsGreatest ((fun p : ι → ℝ ↦ ∑ i, p i * η i) '' Q) (∑ i, q i * η i) := by
  have hcont : ContinuousOn (fun p : ι → ℝ ↦ ∑ i, p i * η i) Q := by fun_prop
  obtain ⟨q, hq, hmax⟩ := hQ_comp.exists_isMaxOn hQ_ne hcont
  exact ⟨q, hq, ⟨q, hq, rfl⟩, fun _ ⟨p, hp, hp_eq⟩ ↦ hp_eq ▸ hmax hp⟩

/-- Worst-case attainment for a risk-envelope generator `g`: there exists `q ∈ ambiguitySet g`
attaining `riskMeasure g η` as the greatest element of the expected-loss image. -/
theorem exists_mem_ambiguitySet_isGreatest {g : (ι → ℝ) → EReal} (hg : IsGenerator g)
    (η : ι → ℝ) :
    ∃ q ∈ ambiguitySet g,
      IsGreatest ((fun p : ι → ℝ ↦ ∑ i, p i * η i) '' ambiguitySet g) (∑ i, q i * η i) :=
  exists_mem_isGreatest_of_nonempty_compact (nonempty_ambiguitySet hg)
    (isCompact_ambiguitySet hg) η

/-- Greatest-element characterization of `riskMeasure g η` for a risk-envelope generator `g`. -/
theorem isGreatest_riskMeasure {g : (ι → ℝ) → EReal} (hg : IsGenerator g) (η : ι → ℝ) :
    IsGreatest ((fun p : ι → ℝ ↦ ∑ i, p i * η i) '' ambiguitySet g) (riskMeasure g η) := by
  obtain ⟨q, _, hmax⟩ := exists_mem_ambiguitySet_isGreatest hg η
  have hsup : riskMeasure g η = ∑ i, q i * η i := by rw [riskMeasure_apply, hmax.csSup_eq]
  exact hsup ▸ hmax

/-- Real-valued and extended-real risk measures agree on coerced real loss vectors
`i ↦ (η i : EReal)` whenever `g` is a risk-envelope generator. -/
theorem coe_riskMeasure_eq_erealRiskMeasure {g : (ι → ℝ) → EReal} (hg : IsGenerator g)
    (η : ι → ℝ) :
    ((riskMeasure g η : ℝ) : EReal) = erealRiskMeasure g (fun i ↦ (η i : EReal)) := by
  obtain ⟨q₀, hq₀, hmax⟩ := exists_mem_ambiguitySet_isGreatest hg η
  have hval : riskMeasure g η = ∑ i, q₀ i * η i := by
    rw [riskMeasure_apply, hmax.csSup_eq]
  have hsum_coe : ∀ q : ι → ℝ, ∑ i, (q i : EReal) * (η i : EReal) =
      ((∑ i, q i * η i : ℝ) : EReal) := fun q ↦ by
    classical
    simp only [← EReal.coe_mul]
    have hsum : ∀ s : Finset ι,
        (∑ i ∈ s, (q i * η i : EReal)) = ((∑ i ∈ s, q i * η i : ℝ) : EReal) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp [ha, ih, EReal.coe_add]
    exact hsum Finset.univ
  have hgreatest_e :
      IsGreatest ((fun q : ι → ℝ ↦ ∑ i, (q i : EReal) * (η i : EReal)) '' ambiguitySet g)
        ((∑ i, q₀ i * η i : ℝ) : EReal) := by
    refine ⟨⟨q₀, hq₀, hsum_coe q₀⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    dsimp only
    rw [hsum_coe q, EReal.coe_le_coe_iff]
    exact hmax.2 ⟨q, hq, rfl⟩
  rw [erealRiskMeasure_apply, hval, hgreatest_e.csSup_eq]

/-- Any nonempty compact subset `Q` of finite probability distributions induces a coherent risk
measure `η ↦ sSup ((fun q ↦ ∑ i, q i * η i) '' Q)` relative to `1`. -/
theorem isCoherentRiskMeasure_of_nonempty_compact_probDist {Q : Set (ι → ℝ)}
    (hQ_ne : Q.Nonempty) (hQ_comp : IsCompact Q) (hQ_prob : ∀ q ∈ Q, IsProbDist q) :
    IsCoherentRiskMeasure (1 : ι → ℝ) (fun η ↦ sSup ((fun q : ι → ℝ ↦ ∑ i, q i * η i) '' Q)) := by
  have hmax : ∀ η : ι → ℝ,
      IsGreatest ((fun q : ι → ℝ ↦ ∑ i, q i * η i) '' Q)
        (sSup ((fun q : ι → ℝ ↦ ∑ i, q i * η i) '' Q)) := fun η ↦ by
    obtain ⟨q, _, hq_max⟩ := exists_mem_isGreatest_of_nonempty_compact hQ_ne hQ_comp η
    exact hq_max.csSup_eq ▸ hq_max
  rw [isCoherentRiskMeasure_iff, isMonetaryRiskMeasure_iff]
  refine ⟨⟨fun η₁ η₂ hη ↦ ?_, fun η c ↦ ?_⟩, fun c hc η ↦ ?_, fun η₁ η₂ ↦ ?_⟩
  · obtain ⟨q₁, hq₁, hsum₁⟩ := (hmax η₁).1
    dsimp only at hsum₁ ⊢
    rw [← hsum₁]
    exact (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (hη i) ((hQ_prob q₁ hq₁).nonneg i)).trans
      ((hmax η₂).2 ⟨q₁, hq₁, rfl⟩)
  · have hshift : ∀ q ∈ Q, ∑ i, q i * (η + c • (1 : ι → ℝ)) i = (∑ i, q i * η i) + c :=
      fun q hq ↦ by
        simp_rw [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, mul_add,
          Finset.sum_add_distrib, ← Finset.sum_mul, (hQ_prob q hq).sum_eq_one, one_mul]
    refine le_antisymm ?_ ?_
    · obtain ⟨q, hq, hsum⟩ := (hmax (η + c • 1)).1
      dsimp only at hsum
      rw [← hsum, hshift q hq]
      exact add_le_add_left ((hmax η).2 ⟨q, hq, rfl⟩) c
    · obtain ⟨q, hq, hsum⟩ := (hmax η).1
      dsimp only at hsum
      rw [← hsum, ← hshift q hq]
      exact (hmax (η + c • 1)).2 ⟨q, hq, rfl⟩
  · have hmul : ∀ q ∈ Q, ∑ i, q i * (c • η) i = c * ∑ i, q i * η i := fun q _ ↦ by
      simp_rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    refine le_antisymm ?_ ?_
    · obtain ⟨q, hq, hsum⟩ := (hmax (c • η)).1
      dsimp only at hsum
      rw [← hsum, hmul q hq]
      exact mul_le_mul_of_nonneg_left ((hmax η).2 ⟨q, hq, rfl⟩) hc
    · obtain ⟨q, hq, hsum⟩ := (hmax η).1
      dsimp only at hsum
      rw [← hsum, ← hmul q hq]
      exact (hmax (c • η)).2 ⟨q, hq, rfl⟩
  · obtain ⟨q, hq, hsum⟩ := (hmax (η₁ + η₂)).1
    dsimp only at hsum
    rw [← hsum]
    have hsplit : ∑ i, q i * (η₁ + η₂) i = (∑ i, q i * η₁ i) + ∑ i, q i * η₂ i := by
      simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [hsplit]
    exact add_le_add ((hmax η₁).2 ⟨q, hq, rfl⟩) ((hmax η₂).2 ⟨q, hq, rfl⟩)

/-- For any risk-envelope generator `g`, `riskMeasure g` is a coherent risk measure on `ι → ℝ`
relative to `1`. -/
theorem isCoherentRiskMeasure_riskMeasure {g : (ι → ℝ) → EReal} (hg : IsGenerator g) :
    IsCoherentRiskMeasure (1 : ι → ℝ) (riskMeasure g) := by
  have heq : riskMeasure g = fun η ↦ sSup ((fun q : ι → ℝ ↦ ∑ i, q i * η i) '' ambiguitySet g) :=
    rfl
  rw [heq]
  exact isCoherentRiskMeasure_of_nonempty_compact_probDist (nonempty_ambiguitySet hg)
    (isCompact_ambiguitySet hg) fun _ hq ↦ hq.1

end RiskMeasureProperties

section ParametricMonotonicity

variable {ι : Type*} [Fintype ι]

/-- Monotonicity of ambiguity sets for a parametric risk-envelope generator on `(0, 1)`. -/
theorem ambiguitySet_mono {g : ℝ → (ι → ℝ) → EReal} (hg : IsParametricGenerator g)
    {δ₁ δ₂ : ℝ} (h1 : 0 < δ₁) (h12 : δ₁ ≤ δ₂) (h2 : δ₂ < 1) :
    ambiguitySet (g δ₁) ⊆ ambiguitySet (g δ₂) :=
  ambiguitySet_mono_of_le fun _ hq ↦ hg.anti_of_le h1 h12 h2 hq

/-- Monotonicity of `riskMeasure (g δ) η` in `δ ∈ Set.Ioo 0 1` for a parametric generator. -/
theorem riskMeasure_mono_param {g : ℝ → (ι → ℝ) → EReal} (hg : IsParametricGenerator g)
    {δ₁ δ₂ : ℝ} (h1 : 0 < δ₁) (h12 : δ₁ ≤ δ₂) (h2 : δ₂ < 1) (η : ι → ℝ) :
    riskMeasure (g δ₁) η ≤ riskMeasure (g δ₂) η := by
  have hδ₁ : δ₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨h1, h12.trans_lt h2⟩
  rw [riskMeasure_apply, riskMeasure_apply]
  exact csSup_le_csSup
    (bddAbove_image_sum_mul_probDist (fun _ hq ↦ (mem_ambiguitySet_iff.mp hq).1) η)
    ((nonempty_ambiguitySet (hg.isGenerator hδ₁)).image _)
    (Set.image_mono (ambiguitySet_mono hg h1 h12 h2))

/-- Monotonicity of `erealRiskMeasure (g δ) η` in `δ ∈ Set.Ioo 0 1` for a parametric
generator. -/
theorem erealRiskMeasure_mono_param {g : ℝ → (ι → ℝ) → EReal} (hg : IsParametricGenerator g)
    {δ₁ δ₂ : ℝ} (h1 : 0 < δ₁) (h12 : δ₁ ≤ δ₂) (h2 : δ₂ < 1) (η : ι → EReal) :
    erealRiskMeasure (g δ₁) η ≤ erealRiskMeasure (g δ₂) η := by
  rw [erealRiskMeasure_apply, erealRiskMeasure_apply]
  exact sSup_le_sSup (Set.image_mono (ambiguitySet_mono hg h1 h12 h2))

end ParametricMonotonicity

section SpecializationsAndStrictPositivity

variable {ι : Type*} [Fintype ι]

/-- Risk-neutral specialization: when `ambiguitySet g = {q₀}`, `riskMeasure g η` reduces to
the linear expectation `∑ i, q₀ i * η i`. -/
theorem riskMeasure_eq_sum_of_ambiguitySet_eq_singleton {g : (ι → ℝ) → EReal} {q₀ : ι → ℝ}
    (h : ambiguitySet g = {q₀}) (η : ι → ℝ) :
    riskMeasure g η = ∑ i, q₀ i * η i := by
  rw [riskMeasure_apply, h, Set.image_singleton, csSup_singleton]

/-- Worst-case specialization: when `ambiguitySet g = {q | IsProbDist q}` on a nonempty finite
type `ι`, `riskMeasure g η` equals the coordinate maximum `Finset.univ.sup' _ η`. -/
theorem riskMeasure_eq_sup'_of_ambiguitySet_eq_isProbDist [Nonempty ι] {g : (ι → ℝ) → EReal}
    (h : ambiguitySet g = {q | IsProbDist q}) (η : ι → ℝ) :
    riskMeasure g η = Finset.univ.sup' Finset.univ_nonempty η := by
  classical
  rw [riskMeasure_apply, h]
  refine le_antisymm ?_ ?_
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine csSup_le (Set.Nonempty.image _ ⟨_, isProbDist_ite_eq i₀⟩) ?_
    rintro _ ⟨q, hq, rfl⟩
    calc ∑ i, q i * η i
        ≤ ∑ i, q i * Finset.univ.sup' Finset.univ_nonempty η :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (Finset.le_sup' η (Finset.mem_univ i)) (hq.nonneg i)
      _ = Finset.univ.sup' Finset.univ_nonempty η := by
          rw [← Finset.sum_mul, hq.sum_eq_one, one_mul]
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty η
    refine le_csSup (bddAbove_image_sum_mul_probDist (fun _ hq ↦ hq) η) ?_
    refine ⟨fun i ↦ if i = i₀ then (1 : ℝ) else 0, isProbDist_ite_eq i₀, ?_⟩
    simp [hi₀]

/-- Worst-case threshold equivalence: when `ambiguitySet g = {q | IsProbDist q}` on a nonempty
finite type `ι`, `riskMeasure g η ≤ c` holds if and only if `η i ≤ c` for every `i`. -/
theorem riskMeasure_le_iff_of_ambiguitySet_eq_isProbDist [Nonempty ι] {g : (ι → ℝ) → EReal}
    (h : ambiguitySet g = {q | IsProbDist q}) (η : ι → ℝ) (c : ℝ) :
    riskMeasure g η ≤ c ↔ ∀ i, η i ≤ c := by
  rw [riskMeasure_eq_sup'_of_ambiguitySet_eq_isProbDist h η,
    Finset.sup'_le_iff]
  simp

/-- If `g` is a risk-envelope generator that is finite (`≠ ⊤`) on all probability distributions,
then `ambiguitySet g` contains a strictly positive probability distribution `∀ i, 0 < q i`. -/
theorem exists_pos_mem_ambiguitySet {g : (ι → ℝ) → EReal} (hg : IsGenerator g)
    (hdom : ∀ q, IsProbDist q → g q ≠ ⊤) :
    ∃ q ∈ ambiguitySet g, ∀ i, 0 < q i := by
  obtain ⟨p, hp, hgp⟩ := hg.exists_slater
  have : Nonempty ι := hp.nonempty
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let u : ι → ℝ := fun _ ↦ (Fintype.card ι : ℝ)⁻¹
  have hu : IsProbDist u := by
    refine ⟨fun _ ↦ inv_nonneg.mpr hcard.le, ?_⟩
    simp [u]
  have hgp_top : g p ≠ ⊤ := hdom p hp
  have hgu_top : g u ≠ ⊤ := hdom u hu
  have hgp_real : (g p).toReal < 0 := by
    rw [← EReal.coe_toReal hgp_top (hg.ne_bot p), ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hgp
    exact hgp
  set a : ℝ := (g p).toReal
  set M : ℝ := max ((g u).toReal) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMa_pos : 0 < M - a := sub_pos.mpr (hgp_real.trans hM_pos)
  set t : ℝ := (-a) / (2 * (M - a)) with ht_def
  have ht_pos : 0 < t := div_pos (neg_pos.mpr hgp_real) (by positivity)
  have ht_lt_half : t < 1 / 2 := by
    rw [ht_def, div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [hM_pos]
  have h1t_nonneg : 0 ≤ 1 - t := by linarith
  let q : ι → ℝ := (1 - t) • p + t • u
  have hq_prob : IsProbDist q := by
    refine ⟨fun i ↦ add_nonneg (mul_nonneg h1t_nonneg (hp.nonneg i))
        (mul_nonneg ht_pos.le (hu.nonneg i)), ?_⟩
    simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hp.sum_eq_one, hu.sum_eq_one, mul_one]
    ring
  have hq_pos : ∀ i, 0 < q i := fun i ↦ by
    have h1 : 0 ≤ (1 - t) * p i := mul_nonneg h1t_nonneg (hp.nonneg i)
    have h2 : 0 < t * u i := mul_pos ht_pos (inv_pos.mpr hcard)
    simpa [q] using add_pos_of_nonneg_of_pos h1 h2
  have hle_ep := TauCeti.le_coe_of_convex_epigraph hg.convex_epigraph hgp_top hgu_top
    h1t_nonneg ht_pos.le (sub_add_cancel 1 t)
  have hcomb_neg : (1 - t) * a + t * (g u).toReal < 0 := by
    have hle_M : (1 - t) * a + t * (g u).toReal ≤ (1 - t) * a + t * M :=
      add_le_add_right (mul_le_mul_of_nonneg_left (le_max_left _ _) ht_pos.le) _
    have htmul : t * (M - a) = (-a) / 2 := by
      change (-a) / (2 * (M - a)) * (M - a) = (-a) / 2
      field_simp [hMa_pos.ne']
    linarith
  have hgq : g q ≤ (0 : EReal) :=
    hle_ep.trans (EReal.coe_le_coe_iff.mpr hcomb_neg.le)
  exact ⟨q, ⟨hq_prob, hgq⟩, hq_pos⟩

/-- Every slice of a parametric generator at `δ ∈ Set.Ioo 0 1` admits a strictly positive
probability distribution in its ambiguity set. -/
theorem IsParametricGenerator.exists_pos_mem_ambiguitySet {g : ℝ → (ι → ℝ) → EReal}
    (hg : IsParametricGenerator g) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ q ∈ ambiguitySet (g δ), ∀ i, 0 < q i :=
  PaperLib.ProbabilityTheory.RiskEnvelope.exists_pos_mem_ambiguitySet (hg.isGenerator hδ)
    fun _ hq ↦ hg.ne_top_of_isProbDist hδ hq

omit [Fintype ι] in
private lemma finset_sum_ereal_ne_bot {s : Finset ι} {f : ι → EReal} (hf : ∀ i ∈ s, f i ≠ ⊥) :
    ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ne_eq, EReal.add_eq_bot_iff]
    push Not
    exact ⟨hf a (Finset.mem_insert_self a s),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)⟩

/-- For loss vectors `η : ι → EReal` never taking `⊥`, `erealRiskMeasure g η = ⊤` iff `η i = ⊤`
for some `i`, provided `g` is a generator finite on all probability distributions. -/
theorem erealRiskMeasure_eq_top_iff_of_ne_bot {g : (ι → ℝ) → EReal} (hg : IsGenerator g)
    (hdom : ∀ q, IsProbDist q → g q ≠ ⊤) {η : ι → EReal} (hη : ∀ i, η i ≠ ⊥) :
    erealRiskMeasure g η = ⊤ ↔ ∃ i, η i = ⊤ := by
  classical
  refine ⟨fun htop ↦ ?_, fun ⟨i₀, hi₀⟩ ↦ ?_⟩
  · by_contra hall
    push Not at hall
    let η' : ι → ℝ := fun i ↦ (η i).toReal
    have hη_eq : η = fun i ↦ (η' i : EReal) :=
      funext fun i ↦ (EReal.coe_toReal (hall i) (hη i)).symm
    rw [hη_eq, ← coe_riskMeasure_eq_erealRiskMeasure hg η'] at htop
    exact EReal.coe_ne_top _ htop
  · obtain ⟨q, hq, hq_pos⟩ := exists_pos_mem_ambiguitySet hg hdom
    have hterm_bot : ∀ i ∈ (Finset.univ : Finset ι), (q i : EReal) * η i ≠ ⊥ := fun i _ ↦
      (EReal.mul_ne_bot _ _).2 ⟨.inl (EReal.coe_ne_bot _), .inr (hη i),
        .inl (EReal.coe_ne_top _), .inl (EReal.coe_nonneg.2 (hq.1.nonneg i))⟩
    have hsum_top : ∑ i, (q i : EReal) * η i = ⊤ := by
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (q i : EReal) * η i) (Finset.mem_univ i₀),
        hi₀, EReal.coe_mul_top_of_pos (hq_pos i₀)]
      exact EReal.top_add_of_ne_bot
        (finset_sum_ereal_ne_bot fun i hi ↦ hterm_bot i (Finset.erase_subset _ _ hi))
    exact top_le_iff.mp (hsum_top ▸ erealRiskMeasure_apply g η ▸ le_sSup ⟨q, hq, rfl⟩)

/-- For nonnegative extended-real loss vectors `η : ι → EReal`, `erealRiskMeasure g η = ⊤` iff
`η i = ⊤` for some `i`, provided `g` is a generator finite on all probability distributions. -/
theorem erealRiskMeasure_eq_top_iff {g : (ι → ℝ) → EReal} (hg : IsGenerator g)
    (hdom : ∀ q, IsProbDist q → g q ≠ ⊤) {η : ι → EReal} (hη : ∀ i, 0 ≤ η i) :
    erealRiskMeasure g η = ⊤ ↔ ∃ i, η i = ⊤ :=
  erealRiskMeasure_eq_top_iff_of_ne_bot hg hdom fun i ↦ ne_bot_of_le_ne_bot EReal.zero_ne_bot (hη i)

/-- If `η : ι → EReal` never takes `⊥` and `erealRiskMeasure g η ≠ ⊤`, then `erealRiskMeasure g η`
equals the coerced real risk measure at `i ↦ (η i).toReal`. -/
theorem erealRiskMeasure_eq_coe_riskMeasure_of_ne_top_of_ne_bot {g : (ι → ℝ) → EReal}
    (hg : IsGenerator g) (hdom : ∀ q, IsProbDist q → g q ≠ ⊤) {η : ι → EReal}
    (hη : ∀ i, η i ≠ ⊥) (hne : erealRiskMeasure g η ≠ ⊤) :
    erealRiskMeasure g η = ((riskMeasure g (fun i ↦ (η i).toReal) : ℝ) : EReal) := by
  have hfin : ∀ i, η i ≠ ⊤ := fun i hi ↦
    hne ((erealRiskMeasure_eq_top_iff_of_ne_bot hg hdom hη).mpr ⟨i, hi⟩)
  have hη_eq : η = fun i ↦ ((η i).toReal : EReal) :=
    funext fun i ↦ (EReal.coe_toReal (hfin i) (hη i)).symm
  conv_lhs => rw [hη_eq]
  exact (coe_riskMeasure_eq_erealRiskMeasure hg fun i ↦ (η i).toReal).symm

/-- If `η : ι → EReal` is nonnegative (`∀ i, 0 ≤ η i`) and `erealRiskMeasure g η ≠ ⊤`, then
`erealRiskMeasure g η` equals the coerced real risk measure at `i ↦ (η i).toReal`. -/
theorem erealRiskMeasure_eq_coe_riskMeasure_of_ne_top {g : (ι → ℝ) → EReal} (hg : IsGenerator g)
    (hdom : ∀ q, IsProbDist q → g q ≠ ⊤) {η : ι → EReal} (hη : ∀ i, 0 ≤ η i)
    (hne : erealRiskMeasure g η ≠ ⊤) :
    erealRiskMeasure g η = ((riskMeasure g (fun i ↦ (η i).toReal) : ℝ) : EReal) :=
  erealRiskMeasure_eq_coe_riskMeasure_of_ne_top_of_ne_bot hg hdom
    (fun i ↦ ne_bot_of_le_ne_bot EReal.zero_ne_bot (hη i)) hne

end SpecializationsAndStrictPositivity

section Witnesses

private lemma convex_epigraph_norm_sub_const {c : ℝ} :
    Convex ℝ {p : (Fin 2 → ℝ) × ℝ |
      ((‖p.1 - (fun _ ↦ (1 / 2 : ℝ))‖ - c : ℝ) : EReal) ≤ (p.2 : EReal)} := by
  have hconv : ConvexOn ℝ Set.univ (fun q : Fin 2 → ℝ ↦ ‖q - (fun _ ↦ (1 / 2 : ℝ))‖ - c) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hsub : a • x + b • y - (fun _ ↦ (1 / 2 : ℝ)) =
        a • (x - (fun _ ↦ (1 / 2 : ℝ))) + b • (y - (fun _ ↦ (1 / 2 : ℝ))) := by
      ext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc a * x i + b * y i - 1 / 2
          = a * x i + b * y i - (a + b) * (1 / 2) := by rw [hab, one_mul]
        _ = a * (x i - 1 / 2) + b * (y i - 1 / 2) := by ring
    have hnorm := (norm_add_le (a • (x - fun _ ↦ (1 / 2 : ℝ)))
        (b • (y - fun _ ↦ (1 / 2 : ℝ)))).trans (add_le_add
      (by rw [norm_smul, Real.norm_of_nonneg ha]) (by rw [norm_smul, Real.norm_of_nonneg hb]))
    rw [← hsub] at hnorm
    have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith [hnorm, hc]
  simpa only [Set.mem_univ, ↓reduceIte] using TauCeti.convexOn_iff_convex_epigraph_ite.mp hconv

/-- Positive `Fin 2` witness for `PaperLib.ProbabilityTheory.RiskEnvelope.IsGenerator`: the
centered sup-norm generator `q ↦ ‖q - (1/2, 1/2)‖ - 1/2` satisfies every generator axiom. -/
theorem exists_isGenerator_fin2 :
    ∃ g : (Fin 2 → ℝ) → EReal, IsGenerator g := by
  let g : (Fin 2 → ℝ) → EReal := fun q ↦ ((‖q - (fun _ ↦ (1 / 2 : ℝ))‖ - (1 / 2 : ℝ) : ℝ) : EReal)
  refine ⟨g, TauCeti.isProper_coe _, convex_epigraph_norm_sub_const, ?_, ?_⟩
  · exact (continuous_coe_real_ereal.comp
      ((continuous_id.sub continuous_const).norm.sub continuous_const)).lowerSemicontinuous
  · refine ⟨fun _ ↦ (1 / 2 : ℝ), ⟨fun _ ↦ by norm_num, by simp⟩, ?_⟩
    simp [g]

/-- Negative `Fin 2` witness for `PaperLib.ProbabilityTheory.RiskEnvelope.IsGenerator`:
`q ↦ ‖q - (1/2, 1/2)‖` is proper, lower semicontinuous, has convex epigraph, and has nonempty
ambiguity set `{(1/2, 1/2)}`, yet violates the Slater condition. -/
theorem exists_not_isGenerator_fin2 :
    ∃ g : (Fin 2 → ℝ) → EReal, TauCeti.IsProper g ∧
      Convex ℝ {p : (Fin 2 → ℝ) × ℝ | g p.1 ≤ (p.2 : EReal)} ∧
      LowerSemicontinuous g ∧ (ambiguitySet g).Nonempty ∧ ¬ IsGenerator g := by
  let g : (Fin 2 → ℝ) → EReal := fun q ↦ ((‖q - (fun _ ↦ (1 / 2 : ℝ))‖ : ℝ) : EReal)
  refine ⟨g, TauCeti.isProper_coe _, ?_,
    (continuous_coe_real_ereal.comp (continuous_id.sub continuous_const).norm).lowerSemicontinuous,
    ⟨fun _ ↦ (1 / 2 : ℝ), ⟨fun _ ↦ by norm_num, by simp⟩, by simp [g]⟩,
    fun hgen ↦ ?_⟩
  · simpa only [sub_zero] using convex_epigraph_norm_sub_const (c := 0)
  obtain ⟨p, _, hp_lt⟩ := hgen.exists_slater
  rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hp_lt
  exact (norm_nonneg (p - (fun _ ↦ (1 / 2 : ℝ)))).not_gt hp_lt

/-- Positive `Fin 2` witness for `PaperLib.ProbabilityTheory.RiskEnvelope.IsParametricGenerator`:
`(δ, q) ↦ ‖q - (1/2, 1/2)‖ - δ`. -/
theorem exists_isParametricGenerator_fin2 :
    ∃ g : ℝ → (Fin 2 → ℝ) → EReal, IsParametricGenerator g := by
  let g : ℝ → (Fin 2 → ℝ) → EReal :=
    fun δ q ↦ ((‖q - (fun _ ↦ (1 / 2 : ℝ))‖ - δ : ℝ) : EReal)
  refine ⟨g, fun δ hδ ↦ ⟨TauCeti.isProper_coe _, convex_epigraph_norm_sub_const,
    (continuous_coe_real_ereal.comp
      ((continuous_id.sub continuous_const).norm.sub continuous_const)).lowerSemicontinuous,
    ⟨fun _ ↦ (1 / 2 : ℝ), ⟨fun _ ↦ by norm_num, by simp⟩, ?_⟩⟩,
    fun δ₁ δ₂ _ h12 _ q _ ↦ ?_⟩
  · simpa [g, EReal.coe_lt_coe_iff] using hδ.1
  · exact EReal.coe_lt_coe_iff.mpr (by linarith)

/-- Negative `Fin 2` witness for `PaperLib.ProbabilityTheory.RiskEnvelope.IsParametricGenerator`:
a constant-in-`δ` generator satisfies `IsGenerator` for every `δ ∈ (0, 1)` yet fails strict
parametric monotonicity. -/
theorem exists_not_isParametricGenerator_fin2 :
    ∃ g : ℝ → (Fin 2 → ℝ) → EReal,
      (∀ δ ∈ Set.Ioo (0 : ℝ) 1, IsGenerator (g δ)) ∧ ¬ IsParametricGenerator g := by
  let g0 : (Fin 2 → ℝ) → EReal := fun q ↦ ((‖q - (fun _ ↦ (1 / 2 : ℝ))‖ - (1 / 2 : ℝ) : ℝ) : EReal)
  have hg0 : IsGenerator g0 := by
    refine ⟨TauCeti.isProper_coe _, convex_epigraph_norm_sub_const,
      (continuous_coe_real_ereal.comp
        ((continuous_id.sub continuous_const).norm.sub continuous_const)).lowerSemicontinuous,
      ⟨fun _ ↦ (1 / 2 : ℝ), ⟨fun _ ↦ by norm_num, by simp⟩, by simp [g0]⟩⟩
  refine ⟨fun _ ↦ g0, fun _ _ ↦ hg0, fun hparam ↦ ?_⟩
  have hlt := hparam.strictAnti (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (isProbDist_pi_single (0 : Fin 2))
  exact (lt_irrefl _ hlt).elim

end Witnesses

end PaperLib.ProbabilityTheory.RiskEnvelope
