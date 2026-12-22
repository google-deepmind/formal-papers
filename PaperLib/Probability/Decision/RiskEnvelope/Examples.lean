/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Decision.TotalVariationAmbiguity
public import PaperLib.Probability.Decision.RiskEnvelope.Basic
public import PaperLib.Probability.Decision.RiskEnvelope.Duality

import TauCeti.Analysis.Convex.EffectiveDomain.Basic
/-!
# Canonical Risk-Envelope Generators: CVaR, EVaR, and Total Variation

This module develops the three canonical risk-envelope generator families in distributionally robust
optimization on a finite state space $\iota$: Conditional Value-at-Risk
(`PaperLib.ProbabilityTheory.RiskEnvelope.cvarGenerator`,
`PaperLib.ProbabilityTheory.RiskEnvelope.cvarNormGenerator`), Entropic Value-at-Risk
(`PaperLib.ProbabilityTheory.RiskEnvelope.evarGenerator`,
`PaperLib.ProbabilityTheory.RiskEnvelope.klTerm`), and normalized total-variation ambiguity balls
(`PaperLib.ProbabilityTheory.RiskEnvelope.tvGenerator`). For each family we prove the generator
axioms, strict parametric monotonicity on $(0, 1)$, ambiguity-set characterizations, exact
Legendre–Fenchel conjugates (`TauCeti.fenchelConjugate`), bridges to `ProbabilityTheory.finCVaR`
and `ProbabilityTheory.tvRisk`, and dual variational formulas (including Ahmadi–Javid EVaR
perspective attainment and infimum duality).

## Main declarations

* `PaperLib.ProbabilityTheory.RiskEnvelope.cvarGenerator`, `cvarNormGenerator`: CVaR generators
  and norm-symmetric variant, with `isGenerator_cvarGenerator`,
  `isParametricGenerator_cvarGenerator`, `ambiguitySet_cvarGenerator`,
  `fenchelConjugate_cvarGenerator`, `riskMeasure_cvarGenerator_eq_finCVaR`,
  `riskMeasure_cvarGenerator_eq_sInf_rockafellarUryasev`, `isGenerator_cvarNormGenerator`,
  `isParametricGenerator_cvarNormGenerator`, `ambiguitySet_cvarNormGenerator_eq`,
  `fenchelConjugate_cvarNormGenerator`, and `riskMeasure_cvarNormGenerator_eq_finCVaR`.
* `PaperLib.ProbabilityTheory.RiskEnvelope.klTerm`, `evarGenerator`: relative-entropy kernel and
  simplex-supported EVaR generator, with `isGenerator_evarGenerator`,
  `isParametricGenerator_evarGenerator`, `ambiguitySet_evarGenerator`,
  `fenchelConjugate_evarGenerator`, `recessionFun_fenchelConjugate_evarGenerator`,
  `exists_closedPerspective_attainment_evarGenerator`, and
  `coe_riskMeasure_evarGenerator_eq_iInf_pos`.
* `PaperLib.ProbabilityTheory.RiskEnvelope.tvGenerator`: total-variation generator, with
  `isGenerator_tvGenerator`, `isParametricGenerator_tvGenerator`,
  `ambiguitySet_tvGenerator_eq_tvAmbiguitySet`, `riskMeasure_tvGenerator_eq_tvRisk`,
  `riskMeasure_tvGenerator_eq_cvar_decomp`, `fenchelConjugate_tvGenerator`,
  `recessionFun_fenchelConjugate_tvGenerator`, and `riskMeasure_tvGenerator_eq_sInf_dual`.

## References

* A. Ahmadi-Javid, *Entropic Value-at-Risk: A New Coherent Risk Measure*, J. Optim. Theory Appl.
  **155** (2011), no. 3, 1105–1123, doi:10.1007/s10957-011-9968-2.
* A. Ahmadi-Javid and A. Pichler, *An analytical study of norms and Banach spaces induced by the
  entropic value-at-risk*, Math. Financ. Econ. **11** (2017), no. 4, 527–550,
  doi:10.1007/s11579-017-0197-9.
* F. Andersson, H. Mausser, D. Rosen, and S. Uryasev, *Credit risk optimization with Conditional
  Value-at-Risk criterion*, Math. Program. **89** (2001), no. 2, 273–291, doi:10.1007/pl00011399.
* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge Univ. Press, 2004,
  doi:10.1017/cbo9780511804441.
* R. J. A. Laeven and M. Stadje, *Entropy Coherent and Entropy Convex Measures of Risk*, Math.
  Oper. Res. **38** (2012), no. 2, 265–293, doi:10.1287/moor.1120.0559.
* A. Shapiro, D. Dentcheva, and A. Ruszczyński, *Lectures on Stochastic Programming*, SIAM, 2009,
  doi:10.1137/1.9780898718751.
* S. Zhu and M. Fukushima, *Worst-Case Conditional Value-at-Risk with Application to Robust
  Portfolio Management*, Oper. Res. **57** (2009), no. 5, 1155–1168, doi:10.1287/opre.1080.0684.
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

section Helpers

private lemma convexOn_finset_sup' {E κ : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) {t : Finset κ} (ht : t.Nonempty)
    {f : κ → E → ℝ} (hf : ∀ i ∈ t, ConvexOn ℝ s (f i)) :
    ConvexOn ℝ s (fun x ↦ t.sup' ht (fun i ↦ f i x)) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ Finset.sup'_le ht _ fun i hi ↦ ?_⟩
  calc f i (a • x + b • y)
      ≤ a • f i x + b • f i y := (hf i hi).2 hx hy ha hb hab
    _ ≤ a • t.sup' ht (fun j ↦ f j x) + b • t.sup' ht (fun j ↦ f j y) := by
        simp only [smul_eq_mul]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ f j x) hi) ha)
          (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ f j y) hi) hb)

private lemma isGenerator_coe_of_convexOn_continuous {ι : Type*} [Fintype ι]
    {u : (ι → ℝ) → ℝ} (hconv : ConvexOn ℝ Set.univ u) (hcont : Continuous u)
    {p : ι → ℝ} (hp : IsProbDist p) (hneg : u p < 0) :
    IsGenerator (fun q ↦ (u q : EReal)) := by
  refine ⟨TauCeti.isProper_coe u, ?_, (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous,
    ⟨p, hp, EReal.coe_lt_coe_iff.mpr hneg⟩⟩
  simpa only [Set.mem_univ, ↓reduceIte] using TauCeti.convexOn_iff_convex_epigraph_ite.mp hconv

private lemma convex_isProbDist {ι : Type*} [Fintype ι] : Convex ℝ {q : ι → ℝ | IsProbDist q} := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hq₁.nonneg i)) (mul_nonneg hb (hq₂.nonneg i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hq₁.sum_eq_one, hq₂.sum_eq_one, mul_one]
  exact hab

private lemma isClosed_isProbDist {ι : Type*} [Fintype ι] :
    IsClosed {q : ι → ℝ | IsProbDist q} := by
  have heq : {q : ι → ℝ | IsProbDist q} =
      (⋂ i : ι, {q : ι → ℝ | 0 ≤ q i}) ∩ {q : ι → ℝ | ∑ i : ι, q i = 1} := by
    ext q; simp [isProbDist_iff]
  rw [heq]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_eq (by fun_prop) continuous_const)

private lemma sum_mul_le_sup'_of_isProbDist {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ι → ℝ} (hq : IsProbDist q) (w : ι → ℝ) :
    ∑ i, q i * w i ≤ Finset.univ.sup' Finset.univ_nonempty w := by
  calc ∑ i, q i * w i
      ≤ ∑ i, q i * Finset.univ.sup' Finset.univ_nonempty w := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (Finset.le_sup' w (Finset.mem_univ i)) (hq.nonneg i)
    _ = Finset.univ.sup' Finset.univ_nonempty w := by
        rw [← Finset.sum_mul, hq.sum_eq_one, one_mul]

private lemma bddBelow_rockafellarUryasev_range {ι : Type*} [Fintype ι]
    {p : ι → ℝ} (hp : IsProbDist p) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (η : ι → ℝ) :
    BddBelow (Set.range fun t : ℝ ↦ t + (1 - α)⁻¹ * ∑ i, p i * max (η i - t) 0) := by
  have hinv : 1 ≤ (1 - α)⁻¹ := (one_le_inv₀ (sub_pos.mpr hα.2)).mpr (by linarith [hα.1])
  refine ⟨∑ i, p i * η i, ?_⟩
  rintro _ ⟨t, rfl⟩
  have h1 : ∑ i, p i * η i = t + ∑ i, p i * (η i - t) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.sum_eq_one, one_mul]; ring
  have h2 : ∑ i, p i * (η i - t) ≤ ∑ i, p i * max (η i - t) 0 :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (le_max_left _ _) (hp.nonneg i)
  have h3 : ∑ i, p i * max (η i - t) 0 ≤ (1 - α)⁻¹ * ∑ i, p i * max (η i - t) 0 :=
    le_mul_of_one_le_left
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp.nonneg i) (le_max_right _ _)) hinv
  linarith

private lemma fenchelConjugate_eq_coe_of_le_of_eq {ι : Type*}
    {B : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ} {g : (ι → ℝ) → EReal} {w : ι → ℝ} {c : ℝ}
    (hle : ∀ q : ι → ℝ, ((B q w : ℝ) : EReal) - g q ≤ (c : EReal))
    {q₀ : ι → ℝ} (heq : ((B q₀ w : ℝ) : EReal) - g q₀ = (c : EReal)) :
    TauCeti.fenchelConjugate B g w = (c : EReal) :=
  le_antisymm (TauCeti.fenchelConjugate_le B hle)
    (heq ▸ TauCeti.sub_le_fenchelConjugate B g q₀ w)

private lemma fenchelConjugate_eq_top_of_forall_lt_real {ι : Type*}
    {B : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ} {g : (ι → ℝ) → EReal} {w : ι → ℝ}
    (h : ∀ R : ℝ, ∃ q : ι → ℝ, (R : EReal) < ((B q w : ℝ) : EReal) - g q) :
    TauCeti.fenchelConjugate B g w = ⊤ :=
  (EReal.eq_top_iff_forall_lt _).mpr fun R ↦
    let ⟨q, hq⟩ := h R
    hq.trans_le (TauCeti.sub_le_fenchelConjugate B g q w)

end Helpers

section CVaRGenerator

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Conditional Value-at-Risk ($\mathrm{CVaR}$) risk-envelope generator
$g^{\mathrm{CVaR}}_\alpha(q) = (1 - \alpha) \max_{i \in \iota} (q_i / p_i) - 1$. -/
@[expose]
def cvarGenerator (p : ι → ℝ) (α : ℝ) (q : ι → ℝ) : EReal :=
  (((1 - α) * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ q i / p i) - 1 : ℝ) : EReal)

/-- Definitional equality for `PaperLib.ProbabilityTheory.RiskEnvelope.cvarGenerator`. -/
lemma cvarGenerator_def (p : ι → ℝ) (α : ℝ) :
    cvarGenerator p α = fun q ↦
      (((1 - α) * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ q i / p i) - 1 : ℝ) : EReal) :=
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.RiskEnvelope.cvarGenerator`. -/
@[grind =]
lemma cvarGenerator_apply (p : ι → ℝ) (α : ℝ) (q : ι → ℝ) :
    cvarGenerator p α q =
      (((1 - α) * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ q i / p i) - 1 : ℝ) : EReal) :=
  rfl

/-- `cvarGenerator p α` never takes the value `⊥`. -/
lemma cvarGenerator_ne_bot (p : ι → ℝ) (α : ℝ) (q : ι → ℝ) : cvarGenerator p α q ≠ ⊥ :=
  EReal.coe_ne_bot _

/-- `cvarGenerator p α` is finite (`≠ ⊤`) everywhere. -/
lemma cvarGenerator_ne_top (p : ι → ℝ) (α : ℝ) (q : ι → ℝ) : cvarGenerator p α q ≠ ⊤ :=
  EReal.coe_ne_top _

/-- Evaluation of `cvarGenerator p α` at `p` when `∀ i, 0 < p i`. -/
lemma cvarGenerator_self {p : ι → ℝ} (hp_pos : ∀ i, 0 < p i) (α : ℝ) :
    cvarGenerator p α p = ((-α : ℝ) : EReal) := by
  have hconst : (fun i ↦ p i / p i) = fun _ ↦ 1 := funext fun i ↦ div_self (hp_pos i).ne'
  rw [cvarGenerator_apply, hconst, Finset.sup'_const Finset.univ_nonempty]
  congr 1; ring

private lemma convexOn_cvarGenerator_real {p : ι → ℝ} {α : ℝ} (hα : α ≤ 1) :
    ConvexOn ℝ Set.univ (fun q : ι → ℝ ↦
      (1 - α) * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ q i / p i) - 1) := by
  have hsup : ConvexOn ℝ Set.univ (fun q : ι → ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ q i / p i)) :=
    convexOn_finset_sup' convex_univ Finset.univ_nonempty fun i _ ↦
      ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [add_div, mul_div_assoc, mul_div_assoc]⟩
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hs := hsup.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hs ⊢
  have h1α := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hα)
  linarith

private lemma continuous_cvarGenerator_real (p : ι → ℝ) (α : ℝ) :
    Continuous (fun q : ι → ℝ ↦
      (1 - α) * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ q i / p i) - 1) := by
  have hsup : Continuous (fun q : ι → ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ q i / p i)) :=
    Continuous.finset_sup'_apply (f := fun i (q : ι → ℝ) ↦ q i / p i) Finset.univ_nonempty
      fun i _ ↦ by fun_prop
  exact (continuous_const.mul hsup).sub continuous_const

/-- For a strictly positive probability distribution `p` and `α ∈ (0, 1)`, `cvarGenerator p α` is
a risk-envelope generator with Slater point `p`. -/
theorem isGenerator_cvarGenerator {p : ι → ℝ} (hp : IsProbDist p) (hp_pos : ∀ i, 0 < p i)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) : IsGenerator (cvarGenerator p α) := by
  have hself : (1 - α) * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ p i / p i) - 1 = -α := by
    have h := cvarGenerator_self hp_pos α
    rwa [cvarGenerator_apply, EReal.coe_eq_coe_iff] at h
  exact isGenerator_coe_of_convexOn_continuous (convexOn_cvarGenerator_real hα.2.le)
    (continuous_cvarGenerator_real p α) hp (by rw [hself]; linarith [hα.1])

/-- For a strictly positive probability distribution `p`, `α ↦ cvarGenerator p α` is a
parametric risk-envelope generator on `(0, 1)`. -/
theorem isParametricGenerator_cvarGenerator {p : ι → ℝ} (hp : IsProbDist p)
    (hp_pos : ∀ i, 0 < p i) : IsParametricGenerator (cvarGenerator p) := by
  refine ⟨fun _ hα ↦ isGenerator_cvarGenerator hp hp_pos hα, fun α₁ α₂ _ h12 _ q hq ↦ ?_⟩
  rw [cvarGenerator_apply, cvarGenerator_apply, EReal.coe_lt_coe_iff]
  set M := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ q i / p i)
  have h1_le : 1 ≤ M := by
    calc (1 : ℝ) = ∑ i, q i := hq.sum_eq_one.symm
      _ = ∑ i, p i * (q i / p i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [mul_div_cancel₀ _ (hp_pos i).ne']
      _ ≤ ∑ i, p i * M := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ q j / p j) (Finset.mem_univ i))
            (hp_pos i).le
      _ = M := by rw [← Finset.sum_mul, hp.sum_eq_one, one_mul]
  nlinarith

/-- Membership characterization of `ambiguitySet (cvarGenerator p α)`. -/
@[grind =]
theorem mem_ambiguitySet_cvarGenerator_iff {p : ι → ℝ} (hp_pos : ∀ i, 0 < p i)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {q : ι → ℝ} :
    q ∈ ambiguitySet (cvarGenerator p α) ↔ IsProbDist q ∧ ∀ i, q i ≤ p i / (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  simp only [mem_ambiguitySet_iff, cvarGenerator_apply, ← EReal.coe_zero, EReal.coe_le_coe_iff,
    sub_nonpos, and_congr_right_iff]
  intro _
  rw [← le_div_iff₀' h1α, Finset.sup'_le_iff]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := h i (Finset.mem_univ i)
    rwa [div_le_iff₀ (hp_pos i), one_div, mul_comm, ← div_eq_mul_inv] at hi
  · rw [div_le_iff₀ (hp_pos i), one_div, mul_comm, ← div_eq_mul_inv]
    exact h i

/-- Explicit set formula for the $\mathrm{CVaR}_\alpha$ ambiguity set. -/
theorem ambiguitySet_cvarGenerator {p : ι → ℝ} (hp_pos : ∀ i, 0 < p i)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ambiguitySet (cvarGenerator p α) = {q | IsProbDist q ∧ ∀ i, q i ≤ p i / (1 - α)} := by
  ext q; exact mem_ambiguitySet_cvarGenerator_iff hp_pos hα

/-- Finite case of the Fenchel conjugate of `cvarGenerator p α`. -/
theorem fenchelConjugate_cvarGenerator_of_nonneg_of_sum_eq {p : ι → ℝ} (hp_pos : ∀ i, 0 < p i)
    (α : ℝ) {B : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ} (hB : ∀ q w, B q w = ∑ i, q i * w i)
    {w : ι → ℝ} (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, p i * w i = 1 - α) :
    TauCeti.fenchelConjugate B (cvarGenerator p α) w = (1 : EReal) := by
  refine fenchelConjugate_eq_coe_of_le_of_eq (q₀ := 0) (fun q ↦ ?_) ?_
  · rw [hB, cvarGenerator_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    set M := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ q i / p i)
    have hsum : ∑ i, q i * w i ≤ (1 - α) * M := by
      calc ∑ i, q i * w i
          = ∑ i, (p i * w i) * (q i / p i) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [mul_right_comm, mul_div_cancel₀ _ (hp_pos i).ne']
        _ ≤ ∑ i, (p i * w i) * M := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ q j / p j) (Finset.mem_univ i))
              (mul_nonneg (hp_pos i).le (hw_nn i))
        _ = (1 - α) * M := by rw [← Finset.sum_mul, hw_sum]
    linarith
  · rw [hB, cvarGenerator_apply, ← EReal.coe_sub, EReal.coe_eq_coe_iff]; simp

/-- Infinite case of the Fenchel conjugate of `cvarGenerator p α`. -/
theorem fenchelConjugate_cvarGenerator_of_not {p : ι → ℝ} (hp_pos : ∀ i, 0 < p i)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {B : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ} (hB : ∀ q w, B q w = ∑ i, q i * w i)
    {w : ι → ℝ} (hw : ¬ ((∀ i, 0 ≤ w i) ∧ ∑ i, p i * w i = 1 - α)) :
    TauCeti.fenchelConjugate B (cvarGenerator p α) w = ⊤ := by
  classical
  refine fenchelConjugate_eq_top_of_forall_lt_real fun R ↦ ?_
  by_cases hnn : ∀ i, 0 ≤ w i
  · set d : ℝ := ∑ i, p i * w i - (1 - α)
    have hd : d ≠ 0 := sub_ne_zero.mpr fun hs ↦ hw ⟨hnn, hs⟩
    set s : ℝ := (max R 0 + 1) / d
    refine ⟨fun i ↦ s * p i, ?_⟩
    rw [hB, cvarGenerator_apply, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ s * p i / p i) = s := by
      have hc : (fun i ↦ s * p i / p i) = fun _ ↦ s :=
        funext fun i ↦ mul_div_cancel_right₀ s (hp_pos i).ne'
      rw [hc]; exact Finset.sup'_const Finset.univ_nonempty s
    have hdot : ∑ i, (s * p i) * w i = s * ∑ i, p i * w i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hsd : s * d = max R 0 + 1 := div_mul_cancel₀ _ hd
    have hid : s * ∑ i, p i * w i - ((1 - α) * s - 1) = s * d + 1 := by simp only [d]; ring
    rw [hsup, hdot, hid, hsd]; linarith [le_max_left R 0]
  · push Not at hnn
    obtain ⟨k, hwk⟩ := hnn
    have hpk_neg : 0 < p k * (-w k) := mul_pos (hp_pos k) (neg_pos.mpr hwk)
    set s : ℝ := (max R 0 + 1) / (p k * (-w k))
    have hs_pos : 0 < s := div_pos (by linarith [le_max_right R 0]) hpk_neg
    let q : ι → ℝ := fun i ↦ if i = k then -s * p k else 0
    refine ⟨q, ?_⟩
    rw [hB, cvarGenerator_apply, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
    have hsup_le : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ q i / p i) ≤ 0 := by
      refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      dsimp only [q]
      split_ifs with hik
      · rw [hik, mul_div_cancel_right₀ _ (hp_pos k).ne']; linarith
      · simp
    have h1α_sup : (1 - α) * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ q i / p i) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hα.2).le hsup_le
    have hdot : ∑ i, q i * w i = s * (p k * (-w k)) := by
      have hite : ∀ i : ι, q i * w i = if i = k then s * (p k * (-w k)) else 0 := fun i ↦ by
        dsimp only [q]
        split_ifs with hik
        · rw [hik]; ring
        · simp
      simp only [hite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hval : s * (p k * (-w k)) = max R 0 + 1 := div_mul_cancel₀ _ hpk_neg.ne'
    linarith [le_max_left R 0]

/-- Explicit Legendre–Fenchel conjugate of `cvarGenerator p α` for any bilinear dot pairing
`B` (`∀ q w, B q w = ∑ i, q i * w i`). -/
theorem fenchelConjugate_cvarGenerator {p : ι → ℝ} (hp_pos : ∀ i, 0 < p i)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {B : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ} (hB : ∀ q w, B q w = ∑ i, q i * w i)
    (w : ι → ℝ) :
    TauCeti.fenchelConjugate B (cvarGenerator p α) w =
      if (∀ i, 0 ≤ w i) ∧ ∑ i, p i * w i = 1 - α then (1 : EReal) else ⊤ := by
  split_ifs with hw
  · exact fenchelConjugate_cvarGenerator_of_nonneg_of_sum_eq hp_pos α hB hw.1 hw.2
  · exact fenchelConjugate_cvarGenerator_of_not hp_pos hα hB hw

/-- Norm-symmetric variant of the CVaR risk-envelope generator:
$g^{\mathrm{CVaR\text{-}norm}}_\alpha(q) = \max_{i \in \iota} (|q_i| / p_i) - (1 - \alpha)^{-1}$. -/
@[expose]
def cvarNormGenerator (p : ι → ℝ) (α : ℝ) (q : ι → ℝ) : EReal :=
  (((Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |q i| / p i) - (1 - α)⁻¹ : ℝ) : EReal))

/-- Definitional equality for `PaperLib.ProbabilityTheory.RiskEnvelope.cvarNormGenerator`. -/
lemma cvarNormGenerator_def (p : ι → ℝ) (α : ℝ) :
    cvarNormGenerator p α = fun q ↦
      (((Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |q i| / p i) - (1 - α)⁻¹ : ℝ) : EReal)) :=
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.RiskEnvelope.cvarNormGenerator`. -/
@[grind =]
lemma cvarNormGenerator_apply (p : ι → ℝ) (α : ℝ) (q : ι → ℝ) :
    cvarNormGenerator p α q =
      (((Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |q i| / p i) - (1 - α)⁻¹ : ℝ) : EReal)) :=
  rfl

/-- `cvarNormGenerator p α` never takes the value `⊥`. -/
lemma cvarNormGenerator_ne_bot (p : ι → ℝ) (α : ℝ) (q : ι → ℝ) :
    cvarNormGenerator p α q ≠ ⊥ :=
  EReal.coe_ne_bot _

/-- `cvarNormGenerator p α` is finite (`≠ ⊤`) everywhere. -/
lemma cvarNormGenerator_ne_top (p : ι → ℝ) (α : ℝ) (q : ι → ℝ) :
    cvarNormGenerator p α q ≠ ⊤ :=
  EReal.coe_ne_top _

/-- Evaluation of `cvarNormGenerator p α` at `p` when `∀ i, 0 < p i`. -/
lemma cvarNormGenerator_self {p : ι → ℝ} (hp_pos : ∀ i, 0 < p i) (α : ℝ) :
    cvarNormGenerator p α p = ((1 - (1 - α)⁻¹ : ℝ) : EReal) := by
  have hconst : (fun i ↦ |p i| / p i) = fun _ ↦ 1 := funext fun i ↦ by
    rw [abs_of_pos (hp_pos i), div_self (hp_pos i).ne']
  rw [cvarNormGenerator_apply, hconst, Finset.sup'_const Finset.univ_nonempty]

private lemma convexOn_cvarNormGenerator_real {p : ι → ℝ} (hp_pos : ∀ i, 0 < p i) (α : ℝ) :
    ConvexOn ℝ Set.univ (fun q : ι → ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |q i| / p i) - (1 - α)⁻¹) := by
  have hsup : ConvexOn ℝ Set.univ (fun q : ι → ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |q i| / p i)) :=
    convexOn_finset_sup' convex_univ Finset.univ_nonempty fun i _ ↦
      ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have htri : |a * x i + b * y i| ≤ a * |x i| + b * |y i| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
        calc |a * x i + b * y i| / p i
            ≤ (a * |x i| + b * |y i|) / p i := div_le_div_of_nonneg_right htri (hp_pos i).le
          _ = a * (|x i| / p i) + b * (|y i| / p i) := by ring⟩
  exact hsup.sub (concaveOn_const (1 - α)⁻¹ convex_univ)

private lemma continuous_cvarNormGenerator_real (p : ι → ℝ) (α : ℝ) :
    Continuous (fun q : ι → ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |q i| / p i) - (1 - α)⁻¹) := by
  have hsup : Continuous (fun q : ι → ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |q i| / p i)) :=
    Continuous.finset_sup'_apply (f := fun i (q : ι → ℝ) ↦ |q i| / p i) Finset.univ_nonempty
      fun i _ ↦ by fun_prop
  exact hsup.sub continuous_const

/-- For a strictly positive probability distribution `p` and `α ∈ (0, 1)`, `cvarNormGenerator p α`
is a risk-envelope generator with Slater point `p`. -/
theorem isGenerator_cvarNormGenerator {p : ι → ℝ} (hp : IsProbDist p) (hp_pos : ∀ i, 0 < p i)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) : IsGenerator (cvarNormGenerator p α) := by
  have hself : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |p i| / p i) - (1 - α)⁻¹ =
      1 - (1 - α)⁻¹ := by
    have h := cvarNormGenerator_self hp_pos α
    rwa [cvarNormGenerator_apply, EReal.coe_eq_coe_iff] at h
  have h1 : 1 < (1 - α)⁻¹ := (one_lt_inv₀ (sub_pos.mpr hα.2)).mpr (by linarith [hα.1])
  exact isGenerator_coe_of_convexOn_continuous (convexOn_cvarNormGenerator_real hp_pos α)
    (continuous_cvarNormGenerator_real p α) hp (by linarith)

/-- For a strictly positive probability distribution `p`, `α ↦ cvarNormGenerator p α` is a
parametric risk-envelope generator on `(0, 1)`. -/
theorem isParametricGenerator_cvarNormGenerator {p : ι → ℝ} (hp : IsProbDist p)
    (hp_pos : ∀ i, 0 < p i) : IsParametricGenerator (cvarNormGenerator p) := by
  refine ⟨fun _ hα ↦ isGenerator_cvarNormGenerator hp hp_pos hα, fun α₁ α₂ _ h12 h2 q _ ↦ ?_⟩
  rw [cvarNormGenerator_apply, cvarNormGenerator_apply, EReal.coe_lt_coe_iff]
  have hinv : (1 - α₁)⁻¹ < (1 - α₂)⁻¹ := inv_strictAnti₀ (sub_pos.mpr h2) (by linarith)
  linarith

/-- On `IsProbDist q`, `cvarNormGenerator p α` and `cvarGenerator p α` define the same
ambiguity set. -/
theorem ambiguitySet_cvarNormGenerator_eq {p : ι → ℝ} (hp_pos : ∀ i, 0 < p i)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ambiguitySet (cvarNormGenerator p α) = ambiguitySet (cvarGenerator p α) := by
  ext q
  rw [mem_ambiguitySet_cvarGenerator_iff hp_pos hα, mem_ambiguitySet_iff, cvarNormGenerator_apply,
    ← EReal.coe_zero, EReal.coe_le_coe_iff, sub_nonpos, Finset.sup'_le_iff]
  refine and_congr_right fun hq ↦ ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := h i (Finset.mem_univ i)
    rwa [abs_of_nonneg (hq.nonneg i), div_le_iff₀ (hp_pos i), mul_comm, ← div_eq_mul_inv] at hi
  · rw [abs_of_nonneg (hq.nonneg i), div_le_iff₀ (hp_pos i), mul_comm, ← div_eq_mul_inv]
    exact h i

/-- The real risk measure induced by `cvarNormGenerator p α` equals `riskMeasure
(cvarGenerator p α)`. -/
theorem riskMeasure_cvarNormGenerator_eq {p : ι → ℝ} (hp_pos : ∀ i, 0 < p i)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (η : ι → ℝ) :
    riskMeasure (cvarNormGenerator p α) η = riskMeasure (cvarGenerator p α) η := by
  rw [riskMeasure_apply, riskMeasure_apply, ambiguitySet_cvarNormGenerator_eq hp_pos hα]

/-- The extended-real risk measure induced by `cvarNormGenerator p α` equals
`erealRiskMeasure (cvarGenerator p α)`. -/
theorem erealRiskMeasure_cvarNormGenerator_eq {p : ι → ℝ} (hp_pos : ∀ i, 0 < p i)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (η : ι → EReal) :
    erealRiskMeasure (cvarNormGenerator p α) η = erealRiskMeasure (cvarGenerator p α) η := by
  rw [erealRiskMeasure_apply, erealRiskMeasure_apply, ambiguitySet_cvarNormGenerator_eq hp_pos hα]

/-- Finite case of the Fenchel conjugate of `cvarNormGenerator p α`. -/
theorem fenchelConjugate_cvarNormGenerator_of_sum_le {p : ι → ℝ} (hp_pos : ∀ i, 0 < p i)
    (α : ℝ) {B : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ} (hB : ∀ q w, B q w = ∑ i, q i * w i)
    {w : ι → ℝ} (hw : ∑ i, p i * |w i| ≤ 1) :
    TauCeti.fenchelConjugate B (cvarNormGenerator p α) w = (((1 - α)⁻¹ : ℝ) : EReal) := by
  refine fenchelConjugate_eq_coe_of_le_of_eq (q₀ := 0) (fun q ↦ ?_) ?_
  · rw [hB, cvarNormGenerator_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    set M := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |q i| / p i)
    have hM_nn : 0 ≤ M := by
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      exact (div_nonneg (abs_nonneg (q i₀)) (hp_pos i₀).le).trans
        (Finset.le_sup' (fun i ↦ |q i| / p i) (Finset.mem_univ i₀))
    have hdot : ∑ i, q i * w i ≤ M := by
      calc ∑ i, q i * w i
          ≤ ∑ i, |q i * w i| := Finset.sum_le_sum fun i _ ↦ le_abs_self _
        _ = ∑ i, (p i * |w i|) * (|q i| / p i) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [abs_mul, mul_right_comm, mul_div_cancel₀ _ (hp_pos i).ne']
        _ ≤ ∑ i, (p i * |w i|) * M := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ |q j| / p j) (Finset.mem_univ i))
              (mul_nonneg (hp_pos i).le (abs_nonneg (w i)))
        _ = (∑ i, p i * |w i|) * M := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * M := mul_le_mul_of_nonneg_right hw hM_nn
        _ = M := one_mul M
    linarith
  · rw [hB, cvarNormGenerator_apply, ← EReal.coe_sub, EReal.coe_eq_coe_iff]; simp

/-- Infinite case of the Fenchel conjugate of `cvarNormGenerator p α`. -/
theorem fenchelConjugate_cvarNormGenerator_of_lt_sum {p : ι → ℝ} (hp_pos : ∀ i, 0 < p i)
    (α : ℝ) {B : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ} (hB : ∀ q w, B q w = ∑ i, q i * w i)
    {w : ι → ℝ} (hw : 1 < ∑ i, p i * |w i|) :
    TauCeti.fenchelConjugate B (cvarNormGenerator p α) w = ⊤ := by
  refine fenchelConjugate_eq_top_of_forall_lt_real fun R ↦ ?_
  set d : ℝ := ∑ i, p i * |w i| - 1
  have hd : 0 < d := sub_pos.mpr hw
  set s : ℝ := (max R 0 + |(1 - α)⁻¹| + 1) / d
  have hs_pos : 0 < s := div_pos (by linarith [le_max_right R 0, abs_nonneg (1 - α)⁻¹]) hd
  let q : ι → ℝ := fun i ↦ p i * (if 0 ≤ w i then s else -s)
  refine ⟨q, ?_⟩
  rw [hB, cvarNormGenerator_apply, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |q i| / p i) = s := by
    have hc : (fun i ↦ |q i| / p i) = fun _ ↦ s := funext fun i ↦ by
      dsimp only [q]
      rw [abs_mul, abs_of_pos (hp_pos i), mul_div_cancel_left₀ _ (hp_pos i).ne']
      split_ifs <;> simp [abs_of_pos hs_pos]
    rw [hc]; exact Finset.sup'_const Finset.univ_nonempty s
  have hdot : ∑ i, q i * w i = s * ∑ i, p i * |w i| := by
    have hc : ∀ i : ι, q i * w i = s * (p i * |w i|) := fun i ↦ by
      dsimp only [q]
      split_ifs with hwi
      · rw [abs_of_nonneg hwi]; ring
      · rw [abs_of_neg (not_le.mp hwi)]; ring
    simp_rw [hc, Finset.mul_sum]
  have hsd : s * d = max R 0 + |(1 - α)⁻¹| + 1 := div_mul_cancel₀ _ hd.ne'
  have hid : s * ∑ i, p i * |w i| - (s - (1 - α)⁻¹) = s * d + (1 - α)⁻¹ := by
    simp only [d]; ring
  rw [hsup, hdot, hid, hsd]
  linarith [le_max_left R 0, neg_abs_le (1 - α)⁻¹]

/-- Explicit Legendre–Fenchel conjugate of `cvarNormGenerator p α` for any bilinear dot pairing
`B` (`∀ q w, B q w = ∑ i, q i * w i`). -/
theorem fenchelConjugate_cvarNormGenerator {p : ι → ℝ} (hp_pos : ∀ i, 0 < p i)
    (α : ℝ) {B : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ} (hB : ∀ q w, B q w = ∑ i, q i * w i)
    (w : ι → ℝ) :
    TauCeti.fenchelConjugate B (cvarNormGenerator p α) w =
      if ∑ i, p i * |w i| ≤ 1 then (((1 - α)⁻¹ : ℝ) : EReal) else ⊤ := by
  split_ifs with hw
  · exact fenchelConjugate_cvarNormGenerator_of_sum_le hp_pos α hB hw
  · exact fenchelConjugate_cvarNormGenerator_of_lt_sum hp_pos α hB (not_le.mp hw)

/-- Greatest-element characterization of `finCVaR p α η` over `ambiguitySet (cvarGenerator p α)`. -/
theorem isGreatest_sum_mul_ambiguitySet_cvarGenerator {p : ι → ℝ} (hp : IsProbDist p)
    (hp_pos : ∀ i, 0 < p i) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (η : ι → ℝ) :
    IsGreatest ((fun q : ι → ℝ ↦ ∑ i, q i * η i) '' ambiguitySet (cvarGenerator p α))
      (finCVaR p α η) := by
  classical
  set v : ℝ := finVaR p α η
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  refine ⟨?_, ?_⟩
  · let A : Set ι := {i | η i < v}
    let Bset : Set ι := {i | η i = v}
    let Cset : Set ι := {i | v < η i}
    set mA : ℝ := ∑ i, A.indicator p i
    set mB : ℝ := ∑ i, Bset.indicator p i
    set mC : ℝ := ∑ i, Cset.indicator p i
    have hcdf_eq : finCdf p η v = mA + mB := by
      rw [finCdf_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases lt_trichotomy (η i) v with h | h | h
      · simp [A, Bset, h, h.le, h.ne]
      · simp [A, Bset, h]
      · simp [A, Bset, h.not_ge, h.not_gt, h.ne']
    have htotal : mA + mB + mC = 1 := by
      have hsum : ∀ i : ι, A.indicator p i + Bset.indicator p i + Cset.indicator p i = p i :=
        fun i ↦ by
          rcases lt_trichotomy (η i) v with h | h | h
          · simp [A, Bset, Cset, h, h.ne, h.not_gt]
          · simp [A, Bset, Cset, h]
          · simp [A, Bset, Cset, h, h.ne', h.not_gt]
      calc mA + mB + mC = ∑ i, (A.indicator p i + Bset.indicator p i + Cset.indicator p i) := by
            simp only [mA, mB, mC, Finset.sum_add_distrib]
        _ = ∑ i, p i := Finset.sum_congr rfl fun i _ ↦ hsum i
        _ = 1 := hp.sum_eq_one
    have hmA_lt : mA < α := sum_lt_finVaR_lt hp ⟨hα.1, hα.2.le⟩ η
    have hmAB_ge : α ≤ mA + mB := hcdf_eq ▸ le_finCdf_finVaR hp ⟨hα.1, hα.2.le⟩ η
    have hmB_pos : 0 < mB := by linarith
    set θ : ℝ := (mA + mB - α) / mB
    have hθ_nn : 0 ≤ θ := div_nonneg (by linarith) hmB_pos.le
    have hθ_le : θ ≤ 1 := (div_le_one hmB_pos).mpr (by linarith)
    let q : ι → ℝ := fun i ↦
      if η i < v then 0 else if η i = v then (θ / (1 - α)) * p i else p i / (1 - α)
    have hq_nn : ∀ i, 0 ≤ q i := fun i ↦ by
      dsimp only [q]
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (div_nonneg hθ_nn h1α.le) (hp.nonneg i)
      · exact div_nonneg (hp.nonneg i) h1α.le
    have hq_le : ∀ i, q i ≤ p i / (1 - α) := fun i ↦ by
      dsimp only [q]
      split_ifs
      · exact div_nonneg (hp.nonneg i) h1α.le
      · rw [div_mul_eq_mul_div, mul_comm θ (p i)]
        exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (hp.nonneg i) hθ_le) h1α.le
      · exact le_rfl
    have hq_sum : ∑ i, q i = 1 := by
      have hterm : ∀ i : ι, q i =
          (θ / (1 - α)) * Bset.indicator p i + (1 - α)⁻¹ * Cset.indicator p i := fun i ↦ by
        dsimp only [q]
        rcases lt_trichotomy (η i) v with h | h | h
        · simp [Bset, Cset, h, h.ne, h.not_gt]
        · simp [Bset, Cset, h]
        · simp [Bset, Cset, h, h.ne', h.not_gt, div_eq_inv_mul]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      change (θ / (1 - α)) * mB + (1 - α)⁻¹ * mC = 1
      have hθmB : θ * mB = mA + mB - α := div_mul_cancel₀ _ hmB_pos.ne'
      calc (θ / (1 - α)) * mB + (1 - α)⁻¹ * mC
          = (1 - α)⁻¹ * (θ * mB + mC) := by ring
        _ = (1 - α)⁻¹ * (1 - α) := by rw [hθmB]; congr 1; linarith [htotal]
        _ = 1 := inv_mul_cancel₀ h1α.ne'
    have hq_obj : ∑ i, q i * η i = finCVaR p α η := by
      have hsub : ∑ i, q i * (η i - v) = (1 - α)⁻¹ * ∑ i, p i * max (η i - v) 0 := by
        have hterm : ∀ i : ι, q i * (η i - v) = (1 - α)⁻¹ * (p i * max (η i - v) 0) := fun i ↦ by
          dsimp only [q]
          rcases lt_trichotomy (η i) v with h | h | h
          · simp [h, max_eq_right (sub_nonpos.mpr h.le)]
          · simp [h]
          · simp [h.not_gt, h.ne', max_eq_left (sub_nonneg.mpr h.le)]; ring
        simp_rw [hterm, ← Finset.mul_sum]
      have hexp : ∑ i, q i * η i = v + ∑ i, q i * (η i - v) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq_sum, one_mul]; ring
      rw [hexp, hsub, finCVaR_of_mem_Ioo p hα η]
    exact ⟨q, (mem_ambiguitySet_cvarGenerator_iff hp_pos hα).mpr ⟨⟨hq_nn, hq_sum⟩, hq_le⟩, hq_obj⟩
  · rintro _ ⟨q, hq, rfl⟩
    rw [mem_ambiguitySet_cvarGenerator_iff hp_pos hα] at hq
    have hshift : ∑ i, q i * η i = v + ∑ i, q i * (η i - v) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq.1.sum_eq_one, one_mul]; ring
    have hterm : ∀ i : ι, q i * (η i - v) ≤ (1 - α)⁻¹ * (p i * max (η i - v) 0) := fun i ↦
      calc q i * (η i - v)
          ≤ q i * max (η i - v) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) (hq.1.nonneg i)
        _ ≤ (p i / (1 - α)) * max (η i - v) 0 :=
            mul_le_mul_of_nonneg_right (hq.2 i) (le_max_right _ _)
        _ = (1 - α)⁻¹ * (p i * max (η i - v) 0) := by ring
    rw [finCVaR_of_mem_Ioo p hα η]
    dsimp only
    rw [hshift]
    calc v + ∑ i, q i * (η i - v)
        ≤ v + ∑ i, (1 - α)⁻¹ * (p i * max (η i - v) 0) :=
          add_le_add_right (Finset.sum_le_sum fun i _ ↦ hterm i) v
      _ = v + (1 - α)⁻¹ * ∑ i, p i * max (η i - v) 0 := by rw [← Finset.mul_sum]

/-- For a strictly positive probability distribution `p` and `α ∈ (0, 1)`, the risk measure induced
by `cvarGenerator p α` equals `ProbabilityTheory.finCVaR p α`. -/
theorem riskMeasure_cvarGenerator_eq_finCVaR {p : ι → ℝ} (hp : IsProbDist p)
    (hp_pos : ∀ i, 0 < p i) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (η : ι → ℝ) :
    riskMeasure (cvarGenerator p α) η = finCVaR p α η := by
  rw [riskMeasure_apply, (isGreatest_sum_mul_ambiguitySet_cvarGenerator hp hp_pos hα η).csSup_eq]

/-- For a strictly positive probability distribution `p` and `α ∈ (0, 1)`, the risk measure induced
by `cvarNormGenerator p α` equals `ProbabilityTheory.finCVaR p α`. -/
theorem riskMeasure_cvarNormGenerator_eq_finCVaR {p : ι → ℝ} (hp : IsProbDist p)
    (hp_pos : ∀ i, 0 < p i) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (η : ι → ℝ) :
    riskMeasure (cvarNormGenerator p α) η = finCVaR p α η := by
  rw [riskMeasure_cvarNormGenerator_eq hp_pos hα, riskMeasure_cvarGenerator_eq_finCVaR hp hp_pos hα]

/-- Least-element Rockafellar–Uryasev variational characterization of `riskMeasure (cvarGenerator p
α) η`. -/
theorem isLeast_range_rockafellarUryasev_cvarGenerator {p : ι → ℝ} (hp : IsProbDist p)
    (hp_pos : ∀ i, 0 < p i) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (η : ι → ℝ) :
    IsLeast (Set.range fun t : ℝ ↦ t + (1 - α)⁻¹ * ∑ i, p i * max (η i - t) 0)
      (riskMeasure (cvarGenerator p α) η) := by
  rw [riskMeasure_cvarGenerator_eq_finCVaR hp hp_pos hα]
  refine ⟨⟨finVaR p α η, (finCVaR_of_mem_Ioo p hα η).symm⟩, ?_⟩
  rintro _ ⟨t, rfl⟩
  rw [finCVaR_eq_sInf_rockafellarUryasev hp hα η]
  exact csInf_le (bddBelow_rockafellarUryasev_range hp hα η) ⟨t, rfl⟩

/-- Rockafellar–Uryasev infimum formula for `riskMeasure (cvarGenerator p α) η`. -/
theorem riskMeasure_cvarGenerator_eq_sInf_rockafellarUryasev {p : ι → ℝ} (hp : IsProbDist p)
    (hp_pos : ∀ i, 0 < p i) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (η : ι → ℝ) :
    riskMeasure (cvarGenerator p α) η =
      sInf (Set.range fun t : ℝ ↦ t + (1 - α)⁻¹ * ∑ i, p i * max (η i - t) 0) :=
  (isLeast_range_rockafellarUryasev_cvarGenerator hp hp_pos hα η).csInf_eq.symm

end CVaRGenerator

section EVaRGenerator

/-- Coordinate relative-entropy kernel $\varphi(r, p) = r \log(r / p)$ for $r > 0$ and $0$ for
$r \le 0$. -/
@[expose]
def klTerm (r p : ℝ) : ℝ :=
  if 0 < r then r * Real.log (r / p) else 0

/-- Definitional equality for `PaperLib.ProbabilityTheory.RiskEnvelope.klTerm`. -/
lemma klTerm_def (r p : ℝ) :
    klTerm r p = if 0 < r then r * Real.log (r / p) else 0 :=
  rfl

/-- Evaluation of `klTerm r p` for `0 < r`. -/
@[simp, grind =]
lemma klTerm_of_pos {r : ℝ} (hr : 0 < r) (p : ℝ) : klTerm r p = r * Real.log (r / p) := by
  simp only [klTerm_def, hr, ↓reduceIte]

/-- Evaluation of `klTerm r p` for `r ≤ 0`. -/
@[simp, grind =]
lemma klTerm_of_nonpos {r : ℝ} (hr : r ≤ 0) (p : ℝ) : klTerm r p = 0 := by
  simp only [klTerm_def, not_lt.mpr hr, ↓reduceIte]

/-- `klTerm 0 p = 0`. -/
lemma klTerm_zero (p : ℝ) : klTerm 0 p = 0 :=
  klTerm_of_nonpos le_rfl p

/-- `klTerm p p = 0` when `0 < p`. -/
lemma klTerm_self {p : ℝ} (hp : 0 < p) : klTerm p p = 0 := by
  rw [klTerm_of_pos hp, div_self hp.ne', Real.log_one, mul_zero]

/-- Bridge expressing `klTerm r p` on `r ≥ 0` and `0 < p` via `InformationTheory.klFun`. -/
lemma klTerm_eq_mul_klFun {r p : ℝ} (hr : 0 ≤ r) (hp : 0 < p) :
    klTerm r p = p * InformationTheory.klFun (r / p) - p + r := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [InformationTheory.klFun_zero]
  · rw [klTerm_of_pos hr_pos, InformationTheory.klFun_apply]
    have hmul : p * (r / p) = r := mul_div_cancel₀ r hp.ne'
    calc r * Real.log (r / p)
        = (p * (r / p)) * Real.log (r / p) := by rw [hmul]
      _ = p * ((r / p) * Real.log (r / p) + 1 - r / p) - p + (p * (r / p)) := by ring
      _ = p * ((r / p) * Real.log (r / p) + 1 - r / p) - p + r := by rw [hmul]

variable {ι : Type*} [Fintype ι]

/-- Finite-sum relative entropy identity `∑ i, klTerm (q i) (p i) = ∑ i, p i * klFun (q i / p i)`
for probability distributions `q` and `p` with `∀ i, 0 < p i`. -/
lemma sum_klTerm_eq_sum_mul_klFun {q p : ι → ℝ} (hq : IsProbDist q) (hp : IsProbDist p)
    (hp_pos : ∀ i, 0 < p i) :
    ∑ i, klTerm (q i) (p i) = ∑ i, p i * InformationTheory.klFun (q i / p i) := by
  have hpt : ∀ i : ι, klTerm (q i) (p i) =
      p i * InformationTheory.klFun (q i / p i) - p i + q i := fun i ↦
    klTerm_eq_mul_klFun (hq.nonneg i) (hp_pos i)
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, hp.sum_eq_one, hq.sum_eq_one]
  ring

/-- Nonnegativity of discrete KL divergence `∑ i, klTerm (q i) (p i)` (Gibbs' inequality). -/
lemma sum_klTerm_nonneg {q p : ι → ℝ} (hq : IsProbDist q) (hp : IsProbDist p)
    (hp_pos : ∀ i, 0 < p i) : 0 ≤ ∑ i, klTerm (q i) (p i) := by
  rw [sum_klTerm_eq_sum_mul_klFun hq hp hp_pos]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp_pos i).le
    (InformationTheory.klFun_nonneg (div_nonneg (hq.nonneg i) (hp_pos i).le))

/-- Discrete KL divergence `∑ i, klTerm (q i) (p i)` vanishes iff `q = p`. -/
lemma sum_klTerm_eq_zero_iff {q p : ι → ℝ} (hq : IsProbDist q) (hp : IsProbDist p)
    (hp_pos : ∀ i, 0 < p i) : ∑ i, klTerm (q i) (p i) = 0 ↔ q = p := by
  rw [sum_klTerm_eq_sum_mul_klFun hq hp hp_pos, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (hp_pos i).le
      (InformationTheory.klFun_nonneg (div_nonneg (hq.nonneg i) (hp_pos i).le))]
  refine ⟨fun h ↦ funext fun i ↦ ?_, ?_⟩
  · have hi := (mul_eq_zero.mp (h i (Finset.mem_univ i))).resolve_left (hp_pos i).ne'
    rw [InformationTheory.klFun_eq_zero_iff (div_nonneg (hq.nonneg i) (hp_pos i).le),
      div_eq_one_iff_eq (hp_pos i).ne'] at hi
    exact hi
  · rintro rfl i _; rw [div_self (hp_pos i).ne', InformationTheory.klFun_one, mul_zero]

/-- Simplex-supported Entropic Value-at-Risk ($\mathrm{EVaR}$) generator
$g^{\mathrm{EVaR}}_\alpha(q) = \sum_i \mathrm{klTerm}(q_i, p_i) + \log(1 - \alpha)$ on
$\Delta_\iota$, and $\top$ off $\Delta_\iota$. -/
@[expose]
def evarGenerator (p : ι → ℝ) (α : ℝ) (q : ι → ℝ) : EReal := by
  classical exact if IsProbDist q then ((∑ i, klTerm (q i) (p i) + Real.log (1 - α) : ℝ) : EReal)
    else ⊤

/-- Definitional equality for `PaperLib.ProbabilityTheory.RiskEnvelope.evarGenerator`. -/
lemma evarGenerator_def (p : ι → ℝ) (α : ℝ) :
    evarGenerator p α = fun q ↦
      @ite EReal (IsProbDist q) (Classical.propDecidable _)
        ((∑ i, klTerm (q i) (p i) + Real.log (1 - α) : ℝ) : EReal) ⊤ :=
  rfl

/-- Evaluation of `evarGenerator p α` on a probability distribution `q`. -/
@[grind =]
lemma evarGenerator_of_isProbDist (p : ι → ℝ) (α : ℝ) {q : ι → ℝ} (hq : IsProbDist q) :
    evarGenerator p α q = ((∑ i, klTerm (q i) (p i) + Real.log (1 - α) : ℝ) : EReal) := by
  simp only [evarGenerator_def, hq, ↓reduceIte]

/-- Evaluation of `evarGenerator p α` outside the probability simplex. -/
@[grind =]
lemma evarGenerator_of_not_isProbDist (p : ι → ℝ) (α : ℝ) {q : ι → ℝ} (hq : ¬ IsProbDist q) :
    evarGenerator p α q = ⊤ := by
  simp only [evarGenerator_def, hq, ↓reduceIte]

/-- `evarGenerator p α` never takes the value `⊥`. -/
@[simp]
lemma evarGenerator_ne_bot (p : ι → ℝ) (α : ℝ) (q : ι → ℝ) : evarGenerator p α q ≠ ⊥ := by
  by_cases hq : IsProbDist q
  · simp [evarGenerator_of_isProbDist p α hq]
  · simp [evarGenerator_of_not_isProbDist p α hq]

/-- Effective-domain membership characterization for `evarGenerator p α`. -/
@[simp, grind =]
lemma evarGenerator_ne_top_iff (p : ι → ℝ) (α : ℝ) {q : ι → ℝ} :
    evarGenerator p α q ≠ ⊤ ↔ IsProbDist q := by
  by_cases hq : IsProbDist q
  · simp only [evarGenerator_of_isProbDist p α hq, ne_eq, EReal.coe_ne_top, not_false_eq_true, hq]
  · simp only [evarGenerator_of_not_isProbDist p α hq, ne_eq, not_true_eq_false, hq]

/-- Extended-top characterization for `evarGenerator p α`. -/
lemma evarGenerator_eq_top_iff (p : ι → ℝ) (α : ℝ) {q : ι → ℝ} :
    evarGenerator p α q = ⊤ ↔ ¬ IsProbDist q := by
  rw [← not_iff_not, not_not]; exact evarGenerator_ne_top_iff p α

/-- Effective domain `{q | evarGenerator p α q ≠ ⊤}` equals `{q | IsProbDist q}`. -/
theorem setOf_evarGenerator_ne_top_eq_isProbDist (p : ι → ℝ) (α : ℝ) :
    {q | evarGenerator p α q ≠ ⊤} = {q | IsProbDist q} := by
  ext q; exact evarGenerator_ne_top_iff p α

/-- Evaluation of `evarGenerator p α` at the nominal distribution `p`. -/
lemma evarGenerator_self {p : ι → ℝ} (hp : IsProbDist p) (hp_pos : ∀ i, 0 < p i) (α : ℝ) :
    evarGenerator p α p = ((Real.log (1 - α) : ℝ) : EReal) := by
  rw [evarGenerator_of_isProbDist p α hp]
  simp [klTerm_self (hp_pos _)]

/-- For a strictly positive probability distribution `p` and `α ∈ (0, 1)`, `evarGenerator p α` is
a risk-envelope generator with Slater point `p`. -/
theorem isGenerator_evarGenerator {p : ι → ℝ} (hp : IsProbDist p) (hp_pos : ∀ i, 0 < p i)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) : IsGenerator (evarGenerator p α) := by
  let F : (ι → ℝ) → ℝ := fun q ↦
    (∑ i, (p i * InformationTheory.klFun (q i / p i) - p i + q i)) + Real.log (1 - α)
  have hF_eq : ∀ q, IsProbDist q →
      ∑ i, klTerm (q i) (p i) + Real.log (1 - α) = F q := fun q hq ↦ by
    dsimp only [F]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ klTerm_eq_mul_klFun (hq.nonneg i) (hp_pos i)
  have hproper : TauCeti.IsProper (evarGenerator p α) :=
    TauCeti.isProper_iff.mpr ⟨evarGenerator_ne_bot p α, p, (evarGenerator_ne_top_iff p α).mpr hp⟩
  have hconv_on : ConvexOn ℝ {q : ι → ℝ | IsProbDist q}
      (fun q ↦ ∑ i, klTerm (q i) (p i) + Real.log (1 - α)) := by
    refine ⟨convex_isProbDist, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hxy : IsProbDist (a • x + b • y) := convex_isProbDist hx hy ha hb hab
    dsimp only
    rw [hF_eq x hx, hF_eq y hy, hF_eq _ hxy]
    have hterm : ∀ i : ι, p i * InformationTheory.klFun ((a * x i + b * y i) / p i) ≤
        a * (p i * InformationTheory.klFun (x i / p i)) +
          b * (p i * InformationTheory.klFun (y i / p i)) := fun i ↦ by
      have hkl := InformationTheory.convexOn_klFun.2
        (div_nonneg (hx.nonneg i) (hp_pos i).le)
        (div_nonneg (hy.nonneg i) (hp_pos i).le) ha hb hab
      simp only [smul_eq_mul] at hkl
      have hdiv : a * (x i / p i) + b * (y i / p i) = (a * x i + b * y i) / p i := by ring
      rw [hdiv] at hkl
      linarith [mul_le_mul_of_nonneg_left hkl (hp_pos i).le]
    have hsum : ∑ i, p i * InformationTheory.klFun ((a * x i + b * y i) / p i) ≤
        ∑ i, (a * (p i * InformationTheory.klFun (x i / p i)) +
          b * (p i * InformationTheory.klFun (y i / p i))) :=
      Finset.sum_le_sum fun i _ ↦ hterm i
    dsimp only [F]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hx.sum_eq_one, hy.sum_eq_one, hp.sum_eq_one]
      at hsum ⊢
    have hlog : a * Real.log (1 - α) + b * Real.log (1 - α) = Real.log (1 - α) := by
      rw [← add_mul, hab, one_mul]
    linarith
  have hconv : Convex ℝ {x : (ι → ℝ) × ℝ | evarGenerator p α x.1 ≤ (x.2 : EReal)} := by
    rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx₁ hx₂ ⊢
    by_cases h1 : IsProbDist x₁
    · by_cases h2 : IsProbDist x₂
      · have h12 : IsProbDist (a • x₁ + b • x₂) := convex_isProbDist h1 h2 ha hb hab
        rw [evarGenerator_of_isProbDist p α h1, EReal.coe_le_coe_iff] at hx₁
        rw [evarGenerator_of_isProbDist p α h2, EReal.coe_le_coe_iff] at hx₂
        simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
        rw [evarGenerator_of_isProbDist p α h12, EReal.coe_le_coe_iff]
        have hc := hconv_on.2 h1 h2 ha hb hab
        simp only [smul_eq_mul] at hc
        nlinarith [hc]
      · simp [evarGenerator_of_not_isProbDist p α h2] at hx₂
    · simp [evarGenerator_of_not_isProbDist p α h1] at hx₁
  have hlsc : LowerSemicontinuous (evarGenerator p α) := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro r
    induction r with
    | bot =>
      have hempty : evarGenerator p α ⁻¹' Set.Iic ⊥ = ∅ := by
        ext q; simp [evarGenerator_ne_bot]
      rw [hempty]; exact isClosed_empty
    | top => simp
    | coe c =>
      have hF_cont : Continuous F := by fun_prop
      have hset : evarGenerator p α ⁻¹' Set.Iic (c : EReal) =
          {q : ι → ℝ | IsProbDist q} ∩ {q : ι → ℝ | F q ≤ c} := by
        ext q
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff, Set.mem_ofPred_eq]
        by_cases hq : IsProbDist q
        · simp only [evarGenerator_of_isProbDist p α hq, EReal.coe_le_coe_iff, hF_eq q hq, hq,
            true_and]
        · simp only [evarGenerator_of_not_isProbDist p α hq, top_le_iff, EReal.coe_ne_top, hq,
            false_and]
      rw [hset]
      exact isClosed_isProbDist.inter (isClosed_le hF_cont continuous_const)
  have hlog_neg : Real.log (1 - α) < 0 := Real.log_neg (sub_pos.mpr hα.2) (by linarith [hα.1])
  refine ⟨hproper, hconv, hlsc, p, hp, ?_⟩
  rw [evarGenerator_self hp hp_pos α, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
  exact hlog_neg

/-- For a strictly positive probability distribution `p`, `α ↦ evarGenerator p α` is a
parametric risk-envelope generator on `(0, 1)`. -/
theorem isParametricGenerator_evarGenerator {p : ι → ℝ} (hp : IsProbDist p)
    (hp_pos : ∀ i, 0 < p i) : IsParametricGenerator (evarGenerator p) := by
  refine ⟨fun _ hα ↦ isGenerator_evarGenerator hp hp_pos hα, fun α₁ α₂ _ h12 h2 q hq ↦ ?_⟩
  rw [evarGenerator_of_isProbDist p α₂ hq, evarGenerator_of_isProbDist p α₁ hq,
    EReal.coe_lt_coe_iff]
  have hlog : Real.log (1 - α₂) < Real.log (1 - α₁) :=
    Real.log_lt_log (sub_pos.mpr h2) (by linarith)
  linarith

/-- Membership characterization of `ambiguitySet (evarGenerator p α)` as a KL divergence ball. -/
@[grind =]
theorem mem_ambiguitySet_evarGenerator_iff (p : ι → ℝ) (α : ℝ) {q : ι → ℝ} :
    q ∈ ambiguitySet (evarGenerator p α) ↔
      IsProbDist q ∧ ∑ i, klTerm (q i) (p i) ≤ -Real.log (1 - α) := by
  rw [mem_ambiguitySet_iff]
  refine ⟨fun ⟨hq, hle⟩ ↦ ⟨hq, ?_⟩, fun ⟨hq, hle⟩ ↦ ⟨hq, ?_⟩⟩
  · rw [evarGenerator_of_isProbDist p α hq, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hle
    linarith [hle]
  · rw [evarGenerator_of_isProbDist p α hq, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    linarith [hle]

/-- Explicit set formula for the $\mathrm{EVaR}_\alpha$ ambiguity ball. -/
theorem ambiguitySet_evarGenerator (p : ι → ℝ) (α : ℝ) :
    ambiguitySet (evarGenerator p α) =
      {q | IsProbDist q ∧ ∑ i, klTerm (q i) (p i) ≤ -Real.log (1 - α)} := by
  ext q; exact mem_ambiguitySet_evarGenerator_iff p α

/-- Explicit Gibbs Legendre–Fenchel conjugate of `evarGenerator p α` for any bilinear dot
pairing `B` (`∀ q w, B q w = ∑ i, q i * w i`). -/
theorem fenchelConjugate_evarGenerator {p : ι → ℝ} (hp : IsProbDist p) (hp_pos : ∀ i, 0 < p i)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {B : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ} (hB : ∀ q w, B q w = ∑ i, q i * w i)
    (w : ι → ℝ) :
    TauCeti.fenchelConjugate B (evarGenerator p α) w =
      ((Real.log ((1 - α)⁻¹ * ∑ i, p i * Real.exp (w i)) : ℝ) : EReal) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  set Z : ℝ := ∑ i, p i * Real.exp (w i)
  have hZ_pos : 0 < Z := by
    obtain ⟨i₀⟩ := hp.nonempty
    exact lt_of_lt_of_le (mul_pos (hp_pos i₀) (Real.exp_pos (w i₀)))
      (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hp_pos i).le (Real.exp_pos (w i)).le)
        (Finset.mem_univ i₀))
  have hlog_eq : Real.log ((1 - α)⁻¹ * Z) = Real.log Z - Real.log (1 - α) := by
    rw [Real.log_mul (inv_ne_zero h1α.ne') hZ_pos.ne', Real.log_inv]; ring
  let qW : ι → ℝ := fun i ↦ p i * Real.exp (w i) / Z
  have hqW : IsProbDist qW := by
    refine ⟨fun i ↦ div_nonneg (mul_nonneg (hp_pos i).le (Real.exp_pos (w i)).le) hZ_pos.le, ?_⟩
    simp only [qW, ← Finset.sum_div]; exact div_self hZ_pos.ne'
  refine fenchelConjugate_eq_coe_of_le_of_eq (q₀ := qW) (fun q ↦ ?_) ?_
  · by_cases hq : IsProbDist q
    · rw [hB, evarGenerator_of_isProbDist p α hq, ← EReal.coe_sub, EReal.coe_le_coe_iff, hlog_eq]
      have hfy : ∀ i : ι, q i * (w i - Real.log Z) - (p i * Real.exp (w i) / Z - p i) ≤
          p i * InformationTheory.klFun (q i / p i) := fun i ↦ by
        have hm := mul_le_mul_of_nonneg_left (TauCeti.mul_sub_exp_sub_one_le_klFun
          (div_nonneg (hq.nonneg i) (hp_pos i).le) (w i - Real.log Z)) (hp_pos i).le
        rw [Real.exp_sub, Real.exp_log hZ_pos] at hm
        have hid : p i * (q i / p i * (w i - Real.log Z) - (Real.exp (w i) / Z - 1)) =
            q i * (w i - Real.log Z) - (p i * Real.exp (w i) / Z - p i) := by
          field_simp [(hp_pos i).ne', hZ_pos.ne']
        exact hid ▸ hm
      have hsum : ∑ i, (q i * (w i - Real.log Z) - (p i * Real.exp (w i) / Z - p i)) ≤
          ∑ i, p i * InformationTheory.klFun (q i / p i) := Finset.sum_le_sum fun i _ ↦ hfy i
      rw [← sum_klTerm_eq_sum_mul_klFun hq hp hp_pos] at hsum
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq.sum_eq_one, one_mul,
        ← Finset.sum_div, hp.sum_eq_one] at hsum
      change (∑ i, q i * w i) - Real.log Z - (Z / Z - 1) ≤ ∑ i, klTerm (q i) (p i) at hsum
      rw [div_self hZ_pos.ne', sub_self, sub_zero] at hsum; linarith
    · rw [evarGenerator_of_not_isProbDist p α hq, EReal.sub_top]; exact bot_le
  · rw [hB, evarGenerator_of_isProbDist p α hqW, ← EReal.coe_sub, EReal.coe_eq_coe_iff, hlog_eq]
    have hklW : ∑ i, klTerm (qW i) (p i) = ∑ i, qW i * w i - Real.log Z := by
      have hpt : ∀ i : ι, klTerm (qW i) (p i) = qW i * w i - qW i * Real.log Z := fun i ↦ by
        have hpos : 0 < qW i := div_pos (mul_pos (hp_pos i) (Real.exp_pos (w i))) hZ_pos
        have hdiv : qW i / p i = Real.exp (w i) / Z := by
          dsimp only [qW]; field_simp [(hp_pos i).ne']
        rw [klTerm_of_pos hpos, hdiv, Real.log_div (Real.exp_pos (w i)).ne' hZ_pos.ne',
          Real.log_exp, mul_sub]
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_mul, hqW.sum_eq_one, one_mul]
    rw [hklW]; ring

/-- Support function of `dom (evarGenerator p α)` equals the coordinate maximum `Finset.univ.sup'
_ w` (representing the recession function `(g^{\mathrm{EVaR}}_\alpha)^{*,\infty}(w)`). -/
theorem sSup_sum_mul_dom_evarGenerator [Nonempty ι] (p : ι → ℝ) (α : ℝ) (w : ι → ℝ) :
    sSup ((fun q : ι → ℝ ↦ ∑ i, q i * w i) '' {q | evarGenerator p α q ≠ ⊤}) =
      Finset.univ.sup' Finset.univ_nonempty w := by
  classical
  rw [setOf_evarGenerator_ne_top_eq_isProbDist]
  have hbdd : BddAbove ((fun q : ι → ℝ ↦ ∑ i, q i * w i) '' {q | IsProbDist q}) :=
    ⟨Finset.univ.sup' Finset.univ_nonempty w,
      fun _ ⟨_, hq, h⟩ ↦ h ▸ sum_mul_le_sup'_of_isProbDist hq w⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine csSup_le (Set.Nonempty.image _ ⟨_, isProbDist_ite_eq i₀⟩) ?_
    rintro _ ⟨q, hq, rfl⟩; exact sum_mul_le_sup'_of_isProbDist hq w
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty w
    exact le_csSup hbdd ⟨fun i ↦ if i = i₀ then (1 : ℝ) else 0, isProbDist_ite_eq i₀, by simp [hi₀]⟩

/-- Weak duality upper bound for Entropic Value-at-Risk (`evarGenerator p α`) for `lam > 0`. -/
theorem riskMeasure_evarGenerator_le {p : ι → ℝ} (hp : IsProbDist p) (hp_pos : ∀ i, 0 < p i)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (η : ι → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    riskMeasure (evarGenerator p α) η ≤
      lam * Real.log ((1 - α)⁻¹ * ∑ i, p i * Real.exp (η i / lam)) := by
  obtain ⟨⟨q, hq, hmax⟩, _⟩ := isGreatest_riskMeasure (isGenerator_evarGenerator hp hp_pos hα) η
  dsimp only at hmax
  rw [← hmax]
  rw [mem_ambiguitySet_evarGenerator_iff] at hq
  have hfy := TauCeti.sub_le_fenchelConjugate (dotPairing ι) (evarGenerator p α) q
    (fun i ↦ η i / lam)
  rw [fenchelConjugate_evarGenerator hp hp_pos hα (dotPairing_apply ι) (fun i ↦ η i / lam),
    dotPairing_apply, evarGenerator_of_isProbDist p α hq.1, ← EReal.coe_sub,
    EReal.coe_le_coe_iff] at hfy
  have hdiv_le : ∑ i, q i * (η i / lam) ≤
      Real.log ((1 - α)⁻¹ * ∑ i, p i * Real.exp (η i / lam)) := by linarith [hq.2]
  have hmul : lam * ∑ i, q i * (η i / lam) = ∑ i, q i * η i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hlam.ne']
  rw [← hmul]; exact mul_le_mul_of_nonneg_left hdiv_le hlam.le

/-- Worst-case upper bound (`λ = 0` boundary) for `riskMeasure (evarGenerator p α) η`. -/
theorem riskMeasure_evarGenerator_le_sup' [Nonempty ι] {p : ι → ℝ} (hp : IsProbDist p)
    (hp_pos : ∀ i, 0 < p i) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (η : ι → ℝ) :
    riskMeasure (evarGenerator p α) η ≤ Finset.univ.sup' Finset.univ_nonempty η := by
  obtain ⟨⟨q, hq, hmax⟩, _⟩ := isGreatest_riskMeasure (isGenerator_evarGenerator hp hp_pos hα) η
  dsimp only at hmax
  exact hmax ▸ sum_mul_le_sup'_of_isProbDist hq.1 η

/-- Recession function of the EVaR conjugate `(g^{\mathrm{EVaR}}_\alpha)^*` equals the coordinate
maximum `Finset.univ.sup' _ w`. -/
theorem recessionFun_fenchelConjugate_evarGenerator [Nonempty ι] {p : ι → ℝ} (hp : IsProbDist p)
    (hp_pos : ∀ i, 0 < p i) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (w : ι → ℝ) :
    TauCeti.recessionFun (TauCeti.fenchelConjugate (dotPairing ι) (evarGenerator p α)) w =
      ((Finset.univ.sup' Finset.univ_nonempty w : ℝ) : EReal) := by
  classical
  rw [recessionFun_fenchelConjugate_eq_sSup (isGenerator_evarGenerator hp hp_pos hα) w,
    setOf_evarGenerator_ne_top_eq_isProbDist]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty w
  refine IsGreatest.csSup_eq ⟨⟨fun i ↦ if i = i₀ then (1 : ℝ) else 0, isProbDist_ite_eq i₀, ?_⟩, ?_⟩
  · dsimp only; rw [dotPairing_apply, EReal.coe_eq_coe_iff]; simp [hi₀]
  · rintro _ ⟨q, hq, rfl⟩
    dsimp only; rw [dotPairing_apply, EReal.coe_le_coe_iff]
    exact sum_mul_le_sup'_of_isProbDist hq w

/-- Exact Ahmadi–Javid dual attainment for EVaR via simplex-supported perspective duality. -/
theorem exists_closedPerspective_attainment_evarGenerator {p : ι → ℝ} (hp : IsProbDist p)
    (hp_pos : ∀ i, 0 < p i) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (η : ι → ℝ) :
    ∃ lam : ℝ, 0 ≤ lam ∧
      ((riskMeasure (evarGenerator p α) η : ℝ) : EReal) =
        closedPerspective (TauCeti.fenchelConjugate (dotPairing ι) (evarGenerator p α)) η lam :=
  exists_closedPerspective_attainment_of_dom_subset_isProbDist
    (isGenerator_evarGenerator hp hp_pos hα)
    (fun _ hq ↦ (evarGenerator_ne_top_iff p α).mp hq) η

/-- **Ahmadi–Javid positive-multiplier infimum formula for EVaR**:
`riskMeasure (evarGenerator p α) η = ⨅ lam > 0, lam * log ((1 - α)⁻¹ * ∑ i, p i * exp (η i / lam))`.
-/
theorem coe_riskMeasure_evarGenerator_eq_iInf_pos {p : ι → ℝ} (hp : IsProbDist p)
    (hp_pos : ∀ i, 0 < p i) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (η : ι → ℝ) :
    ((riskMeasure (evarGenerator p α) η : ℝ) : EReal) =
      ⨅ lam : {lam : ℝ // 0 < lam},
        ((lam.val * Real.log ((1 - α)⁻¹ * ∑ i, p i * Real.exp (η i / lam.val)) : ℝ) : EReal) := by
  have : Nonempty ι := hp.nonempty
  refine le_antisymm (le_iInf fun lam ↦ EReal.coe_le_coe_iff.mpr
    (riskMeasure_evarGenerator_le hp hp_pos hα η lam.property)) ?_
  obtain ⟨lam, hlam_nn, hatt⟩ := exists_closedPerspective_attainment_evarGenerator hp hp_pos hα η
  rcases hlam_nn.eq_or_lt with rfl | hlam_pos
  · rw [hatt, closedPerspective_zero, recessionFun_fenchelConjugate_evarGenerator hp hp_pos hα η]
    set M : ℝ := Finset.univ.sup' Finset.univ_nonempty η
    refine EReal.le_of_forall_lt_iff_le.1 fun r hr ↦ ?_
    rw [EReal.coe_lt_coe_iff] at hr
    have hlog_pos : 0 < Real.log (1 - α)⁻¹ :=
      Real.log_pos ((one_lt_inv₀ (sub_pos.mpr hα.2)).mpr (by linarith [hα.1]))
    set lam' : ℝ := (r - M) / (2 * Real.log (1 - α)⁻¹)
    have hlam' : 0 < lam' := div_pos (sub_pos.mpr hr) (by positivity)
    refine (iInf_le _ ⟨lam', hlam'⟩).trans (EReal.coe_le_coe_iff.mpr ?_)
    have hsum_le : ∑ i, p i * Real.exp (η i / lam') ≤ Real.exp (M / lam') := by
      calc ∑ i, p i * Real.exp (η i / lam')
          ≤ ∑ i, p i * Real.exp (M / lam') := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (div_le_div_of_nonneg_right (Finset.le_sup' η (Finset.mem_univ i)) hlam'.le))
              (hp_pos i).le
        _ = Real.exp (M / lam') := by rw [← Finset.sum_mul, hp.sum_eq_one, one_mul]
    have hlog_le : Real.log ((1 - α)⁻¹ * ∑ i, p i * Real.exp (η i / lam')) ≤
        Real.log (1 - α)⁻¹ + M / lam' := by
      have h1α : 0 < (1 - α)⁻¹ := inv_pos.mpr (sub_pos.mpr hα.2)
      have hpos : 0 < ∑ i, p i * Real.exp (η i / lam') := by
        obtain ⟨i₀⟩ := ‹Nonempty ι›
        exact lt_of_lt_of_le (mul_pos (hp_pos i₀) (Real.exp_pos _))
          (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hp_pos i).le (Real.exp_pos _).le)
            (Finset.mem_univ i₀))
      calc Real.log ((1 - α)⁻¹ * ∑ i, p i * Real.exp (η i / lam'))
          ≤ Real.log ((1 - α)⁻¹ * Real.exp (M / lam')) :=
            Real.log_le_log (mul_pos h1α hpos) (mul_le_mul_of_nonneg_left hsum_le h1α.le)
        _ = Real.log (1 - α)⁻¹ + M / lam' := by
            rw [Real.log_mul h1α.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hmul := mul_le_mul_of_nonneg_left hlog_le hlam'.le
    have hcancel : lam' * (Real.log (1 - α)⁻¹ + M / lam') = M + lam' * Real.log (1 - α)⁻¹ := by
      field_simp [hlam'.ne']; ring
    have hlam_eq : lam' * Real.log (1 - α)⁻¹ = (r - M) / 2 := by
      calc lam' * Real.log (1 - α)⁻¹
          = (r - M) / 2 * (Real.log (1 - α)⁻¹ / Real.log (1 - α)⁻¹) := by
            dsimp only [lam']; ring
        _ = (r - M) / 2 := by rw [div_self hlog_pos.ne', mul_one]
    linarith
  · rw [hatt, closedPerspective_of_pos _ η hlam_pos,
      fenchelConjugate_evarGenerator hp hp_pos hα (dotPairing_apply ι) (lam⁻¹ • η),
      ← EReal.coe_mul]
    simp_rw [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]
    exact iInf_le _ (⟨lam, hlam_pos⟩ : {lam : ℝ // 0 < lam})

end EVaRGenerator

section TVGenerator

variable {ι : Type*} [Fintype ι]

/-- Normalized total-variation risk-envelope generator around `p` at radius `δ`:
$g^{\mathrm{TV}}_\delta(q) = \frac{1}{2} \sum_{i \in \iota} |q_i - p_i| - \delta$. -/
@[expose]
def tvGenerator (p : ι → ℝ) (δ : ℝ) (q : ι → ℝ) : EReal :=
  (((1 / 2 : ℝ) * ∑ i, |q i - p i| - δ : ℝ) : EReal)

/-- Definitional equality for `PaperLib.ProbabilityTheory.RiskEnvelope.tvGenerator`. -/
lemma tvGenerator_def (p : ι → ℝ) (δ : ℝ) :
    tvGenerator p δ = fun q ↦ (((1 / 2 : ℝ) * ∑ i, |q i - p i| - δ : ℝ) : EReal) :=
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.RiskEnvelope.tvGenerator`. -/
@[grind =]
lemma tvGenerator_apply (p : ι → ℝ) (δ : ℝ) (q : ι → ℝ) :
    tvGenerator p δ q = (((1 / 2 : ℝ) * ∑ i, |q i - p i| - δ : ℝ) : EReal) :=
  rfl

/-- `tvGenerator p δ` never takes the value `⊥`. -/
lemma tvGenerator_ne_bot (p : ι → ℝ) (δ : ℝ) (q : ι → ℝ) : tvGenerator p δ q ≠ ⊥ :=
  EReal.coe_ne_bot _

/-- `tvGenerator p δ` is finite (`≠ ⊤`) everywhere. -/
lemma tvGenerator_ne_top (p : ι → ℝ) (δ : ℝ) (q : ι → ℝ) : tvGenerator p δ q ≠ ⊤ :=
  EReal.coe_ne_top _

/-- Bridge expressing `tvGenerator p δ q` via `ProbabilityTheory.finTvDist q p`. -/
lemma tvGenerator_eq_finTvDist (p : ι → ℝ) (δ : ℝ) (q : ι → ℝ) :
    tvGenerator p δ q = ((finTvDist q p - δ : ℝ) : EReal) := by
  rw [tvGenerator_apply, finTvDist_apply]

/-- Evaluation of `tvGenerator p δ` at the nominal distribution `p`. -/
lemma tvGenerator_self (p : ι → ℝ) (δ : ℝ) : tvGenerator p δ p = ((-δ : ℝ) : EReal) := by
  simp [tvGenerator_apply]

private lemma convexOn_tvGenerator_real (p : ι → ℝ) (δ : ℝ) :
    ConvexOn ℝ Set.univ (fun q : ι → ℝ ↦ (1 / 2 : ℝ) * ∑ i, |q i - p i| - δ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hpt : ∀ i : ι, |(a • x + b • y) i - p i| ≤ a * |x i - p i| + b * |y i - p i| := fun i ↦ by
    have hid : (a • x + b • y) i - p i = a * (x i - p i) + b * (y i - p i) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc a * x i + b * y i - p i = a * x i + b * y i - (a + b) * p i := by rw [hab, one_mul]
        _ = a * (x i - p i) + b * (y i - p i) := by ring
    rw [hid]
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  have hsum : ∑ i, |(a • x + b • y) i - p i| ≤ ∑ i, (a * |x i - p i| + b * |y i - p i|) :=
    Finset.sum_le_sum fun i _ ↦ hpt i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hδ : a * δ + b * δ = δ := by rw [← add_mul, hab, one_mul]
  linarith [mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- For any probability distribution `p` and `δ ∈ (0, 1)`, `tvGenerator p δ` is a risk-envelope
generator with Slater point `p`. -/
theorem isGenerator_tvGenerator {p : ι → ℝ} (hp : IsProbDist p)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) : IsGenerator (tvGenerator p δ) := by
  refine isGenerator_coe_of_convexOn_continuous (convexOn_tvGenerator_real p δ) (by fun_prop) hp ?_
  simp only [sub_self, abs_zero, Finset.sum_const_zero, mul_zero, zero_sub, neg_lt_zero]
  exact hδ.1

/-- For any probability distribution `p`, `δ ↦ tvGenerator p δ` is a parametric risk-envelope
generator on `(0, 1)`. -/
theorem isParametricGenerator_tvGenerator {p : ι → ℝ} (hp : IsProbDist p) :
    IsParametricGenerator (tvGenerator p) := by
  refine ⟨fun _ hδ ↦ isGenerator_tvGenerator hp hδ, fun δ₁ δ₂ _ h12 _ q _ ↦ ?_⟩
  rw [tvGenerator_apply, tvGenerator_apply, EReal.coe_lt_coe_iff]; linarith

/-- Membership characterization of `ambiguitySet (tvGenerator p δ)`. -/
@[grind =]
theorem mem_ambiguitySet_tvGenerator_iff (p : ι → ℝ) (δ : ℝ) (q : ι → ℝ) :
    q ∈ ambiguitySet (tvGenerator p δ) ↔ IsProbDist q ∧ finTvDist q p ≤ δ := by
  rw [mem_ambiguitySet_iff, tvGenerator_eq_finTvDist, ← EReal.coe_zero, EReal.coe_le_coe_iff,
    sub_nonpos]

/-- The ambiguity set generated by `tvGenerator p δ` coincides with
`ProbabilityTheory.tvAmbiguitySet p δ`. -/
theorem ambiguitySet_tvGenerator_eq_tvAmbiguitySet (p : ι → ℝ) (δ : ℝ) :
    ambiguitySet (tvGenerator p δ) = tvAmbiguitySet p δ := by
  ext q; rw [mem_ambiguitySet_tvGenerator_iff, mem_tvAmbiguitySet_iff]

/-- For a probability distribution `p` on a nonempty finite space `ι` and `δ ∈ [0, 1]`,
`riskMeasure (tvGenerator p δ) η = tvRisk p δ η`. -/
theorem riskMeasure_tvGenerator_eq_tvRisk [Nonempty ι] {p : ι → ℝ} (hp : IsProbDist p)
    {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (η : ι → ℝ) :
    riskMeasure (tvGenerator p δ) η = tvRisk p δ η := by
  rw [riskMeasure_apply, ambiguitySet_tvGenerator_eq_tvAmbiguitySet,
    sSup_sum_mul_tvAmbiguitySet_eq_tvRisk hp hδ η]

/-- Exact CVaR–worst-case convex combination decomposition of `riskMeasure (tvGenerator p δ) η`. -/
theorem riskMeasure_tvGenerator_eq_cvar_decomp [Nonempty ι] {p : ι → ℝ} (hp : IsProbDist p)
    {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (η : ι → ℝ) :
    riskMeasure (tvGenerator p δ) η =
      δ * Finset.univ.sup' Finset.univ_nonempty η + (1 - δ) * finCVaR p δ η := by
  rw [riskMeasure_tvGenerator_eq_tvRisk hp hδ η, tvRisk_def]

/-- Finite case of the Fenchel conjugate of `tvGenerator p δ`. -/
theorem fenchelConjugate_tvGenerator_of_abs_le (p : ι → ℝ) (δ : ℝ)
    {B : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ} (hB : ∀ q w, B q w = ∑ i, q i * w i)
    {w : ι → ℝ} (hw : ∀ i, |w i| ≤ 1 / 2) :
    TauCeti.fenchelConjugate B (tvGenerator p δ) w = ((∑ i, p i * w i + δ : ℝ) : EReal) := by
  refine fenchelConjugate_eq_coe_of_le_of_eq (q₀ := p) (fun q ↦ ?_) ?_
  · rw [hB, tvGenerator_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hdiff : ∑ i, q i * w i - ∑ i, p i * w i ≤ (1 / 2 : ℝ) * ∑ i, |q i - p i| := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      calc q i * w i - p i * w i = (q i - p i) * w i := by ring
        _ ≤ |(q i - p i) * w i| := le_abs_self _
        _ = |q i - p i| * |w i| := abs_mul _ _
        _ ≤ |q i - p i| * (1 / 2) := mul_le_mul_of_nonneg_left (hw i) (abs_nonneg _)
        _ = (1 / 2) * |q i - p i| := mul_comm _ _
    linarith
  · rw [hB, tvGenerator_apply, ← EReal.coe_sub, EReal.coe_eq_coe_iff]; simp

/-- Infinite case of the Fenchel conjugate of `tvGenerator p δ`. -/
theorem fenchelConjugate_tvGenerator_of_not_abs_le (p : ι → ℝ) (δ : ℝ)
    {B : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ} (hB : ∀ q w, B q w = ∑ i, q i * w i)
    {w : ι → ℝ} (hw : ∃ k, 1 / 2 < |w k|) :
    TauCeti.fenchelConjugate B (tvGenerator p δ) w = ⊤ := by
  classical
  refine fenchelConjugate_eq_top_of_forall_lt_real fun R ↦ ?_
  obtain ⟨k, hwk⟩ := hw
  set d : ℝ := |w k| - 1 / 2
  have hd : 0 < d := sub_pos.mpr hwk
  set s : ℝ := (max R 0 + |∑ i, p i * w i + δ| + 1) / d
  have hs_pos : 0 < s :=
    div_pos (by linarith [le_max_right R 0, abs_nonneg (∑ i, p i * w i + δ)]) hd
  let q : ι → ℝ := fun i ↦ p i + if i = k then (if 0 ≤ w k then s else -s) else 0
  refine ⟨q, ?_⟩
  rw [hB, tvGenerator_apply, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
  have habs_sum : ∑ i, |q i - p i| = s := by
    have hpt : ∀ i : ι, |q i - p i| = if i = k then s else 0 := fun i ↦ by
      dsimp only [q]; rw [add_sub_cancel_left]; split_ifs <;> simp [abs_of_pos hs_pos]
    simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hdot : ∑ i, q i * w i = ∑ i, p i * w i + s * |w k| := by
    have hpt : ∀ i : ι, q i * w i = p i * w i + if i = k then s * |w k| else 0 := fun i ↦ by
      dsimp only [q]
      split_ifs with hik hwk_nn
      · rw [hik, abs_of_nonneg hwk_nn]; ring
      · rw [hik, abs_of_neg (not_le.mp hwk_nn)]; ring
      · ring
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsd : s * d = max R 0 + |∑ i, p i * w i + δ| + 1 := div_mul_cancel₀ _ hd.ne'
  have hid : ∑ i, p i * w i + s * |w k| - ((1 / 2 : ℝ) * s - δ) =
      (∑ i, p i * w i + δ) + s * d := by simp only [d]; ring
  rw [habs_sum, hdot, hid, hsd]
  linarith [le_max_left R 0, neg_abs_le (∑ i, p i * w i + δ)]

/-- Explicit Legendre–Fenchel conjugate of `tvGenerator p δ` for any bilinear dot pairing
`B` (`∀ q w, B q w = ∑ i, q i * w i`). -/
theorem fenchelConjugate_tvGenerator (p : ι → ℝ) (δ : ℝ)
    {B : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ} (hB : ∀ q w, B q w = ∑ i, q i * w i)
    (w : ι → ℝ) :
    TauCeti.fenchelConjugate B (tvGenerator p δ) w =
      if ∀ i, |w i| ≤ 1 / 2 then ((∑ i, p i * w i + δ : ℝ) : EReal) else ⊤ := by
  split_ifs with hw
  · exact fenchelConjugate_tvGenerator_of_abs_le p δ hB hw
  · push Not at hw; exact fenchelConjugate_tvGenerator_of_not_abs_le p δ hB hw

/-- Recession function of the total-variation conjugate `(g^{\mathrm{TV}}_\delta)^*` equals
`0` at `w = 0` and `⊤` otherwise. -/
theorem recessionFun_fenchelConjugate_tvGenerator {p : ι → ℝ} (hp : IsProbDist p)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (w : ι → ℝ) :
    TauCeti.recessionFun (TauCeti.fenchelConjugate (dotPairing ι) (tvGenerator p δ)) w =
      if ∀ i, w i = 0 then (0 : EReal) else ⊤ := by
  classical
  split_ifs with hw
  · have hzero : w = 0 := funext hw
    subst hzero
    exact TauCeti.recessionFun_zero (isGenerator_tvGenerator hp hδ).isProper_fenchelConjugate
  · rw [recessionFun_fenchelConjugate_eq_sSup (isGenerator_tvGenerator hp hδ) w]
    push Not at hw
    obtain ⟨k, hwk⟩ := hw
    refine top_le_iff.1 (EReal.ge_of_forall_gt_iff_ge.1 fun z _ ↦ ?_)
    let qz : ι → ℝ := fun i ↦ if i = k then (z + 1) / w k else 0
    refine le_trans ?_ (le_sSup ⟨qz, tvGenerator_ne_top p δ qz, rfl⟩)
    dsimp only
    rw [EReal.coe_le_coe_iff, dotPairing_apply]
    have hsum_qz : ∑ i : ι, qz i * w i = z + 1 := by
      simp only [qz, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact div_mul_cancel₀ (z + 1) hwk
    linarith

/-- Least-element minimax representation of `riskMeasure (tvGenerator p δ) η` over
`{x : ℝ × ℝ | 0 ≤ x.2 ∧ sup' η - x.1 ≤ x.2}`. -/
theorem isLeast_tvGenerator_dual_obj [Nonempty ι] {p : ι → ℝ} (hp : IsProbDist p)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (η : ι → ℝ) :
    IsLeast
      ((fun x : ℝ × ℝ ↦ x.1 + 2 * δ * x.2 + ∑ i, p i * max (η i - x.1) (-x.2)) ''
        {x : ℝ × ℝ | 0 ≤ x.2 ∧ Finset.univ.sup' Finset.univ_nonempty η - x.1 ≤ x.2})
      (riskMeasure (tvGenerator p δ) η) := by
  rw [riskMeasure_tvGenerator_eq_tvRisk hp ⟨hδ.1.le, hδ.2.le⟩ η]
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty η
  set v : ℝ := finVaR p δ η
  have hvM : v ≤ M := finVaR_le_sup' hp ⟨hδ.1, hδ.2.le⟩ η
  refine ⟨⟨((M + v) / 2, (M - v) / 2), ⟨by linarith, by linarith⟩, ?_⟩, ?_⟩
  · dsimp only
    have hmax : ∀ i : ι, max (η i - (M + v) / 2) (-((M - v) / 2)) =
        max (η i - v) 0 - (M - v) / 2 := fun i ↦ by
      rcases le_total (η i) v with h | h
      · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
    simp_rw [hmax, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.sum_eq_one, one_mul]
    rw [tvRisk_of_mem_Ioo p hδ η]; ring
  · rintro _ ⟨⟨t, s⟩, ⟨_, hs_ge⟩, rfl⟩
    dsimp only
    set τ : ℝ := t - s
    have hmax : ∀ i : ι, max (η i - t) (-s) = max (η i - τ) 0 - s := fun i ↦ by
      rcases le_total (η i) τ with h | h
      · rw [max_eq_right (by simp only [τ] at h; linarith),
          max_eq_right (sub_nonpos.mpr h)]; ring
      · rw [max_eq_left (by simp only [τ] at h; linarith),
          max_eq_left (sub_nonneg.mpr h)]; simp only [τ]; ring
    simp_rw [hmax, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.sum_eq_one, one_mul]
    have h2s : M - τ ≤ 2 * s := by simp only [τ]; linarith
    have h1δ : 0 < 1 - δ := sub_pos.mpr hδ.2
    have hcvar_le : finCVaR p δ η ≤ τ + (1 - δ)⁻¹ * ∑ i, p i * max (η i - τ) 0 := by
      rw [finCVaR_eq_sInf_rockafellarUryasev hp hδ η]
      exact csInf_le (bddBelow_rockafellarUryasev_range hp hδ η) ⟨τ, rfl⟩
    have hmul : (1 - δ) * finCVaR p δ η ≤ (1 - δ) * τ + ∑ i, p i * max (η i - τ) 0 := by
      have hm := mul_le_mul_of_nonneg_left hcvar_le h1δ.le
      rwa [mul_add, ← mul_assoc, mul_inv_cancel₀ h1δ.ne', one_mul] at hm
    have htv_le : tvRisk p δ η ≤ δ * M + (1 - δ) * τ + ∑ i, p i * max (η i - τ) 0 := by
      rw [tvRisk_def]; linarith
    have hδ_mul : δ * (M - τ) ≤ 2 * δ * s := by
      have h := mul_le_mul_of_nonneg_left h2s hδ.1.le; linarith
    have hid : t + 2 * δ * s + (∑ i, p i * max (η i - τ) 0 - s) =
        τ + 2 * δ * s + ∑ i, p i * max (η i - τ) 0 := by simp only [τ]; ring
    rw [hid]; linarith

/-- Minimax infimum dual representation of `riskMeasure (tvGenerator p δ) η`. -/
theorem riskMeasure_tvGenerator_eq_sInf_dual [Nonempty ι] {p : ι → ℝ} (hp : IsProbDist p)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (η : ι → ℝ) :
    riskMeasure (tvGenerator p δ) η =
      sInf ((fun x : ℝ × ℝ ↦ x.1 + 2 * δ * x.2 + ∑ i, p i * max (η i - x.1) (-x.2)) ''
        {x : ℝ × ℝ | 0 ≤ x.2 ∧ Finset.univ.sup' Finset.univ_nonempty η - x.1 ≤ x.2}) :=
  (isLeast_tvGenerator_dual_obj hp hδ η).csInf_eq.symm

end TVGenerator

section Witnesses

private lemma isProbDist_uniformFin2 : IsProbDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) :=
  ⟨fun _ ↦ by norm_num, by simp⟩

private lemma pos_uniformFin2 (i : Fin 2) : (0 : ℝ) < (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) i := by
  norm_num

private lemma finVaR_uniformFin2_zero_two (γ : ℝ) (hγ1 : 0 < γ) (hγ2 : γ ≤ 1 / 2) :
    finVaR (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) γ (fun i : Fin 2 ↦ if i = 0 then 0 else 2) = 0 := by
  rw [finVaR_def]
  have hset : {t : ℝ | γ ≤ finCdf (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
      (fun i : Fin 2 ↦ if i = 0 then 0 else 2) t} = Set.Ici 0 := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, finCdf_apply, Fin.sum_univ_two]
    by_cases h0 : 0 ≤ t <;> by_cases h2 : 2 ≤ t <;> simp [h0, h2] <;> linarith
  rw [hset, csInf_Ici]

/-- Concrete `Fin 2` witness for `cvarGenerator` with uniform `p = (1/2, 1/2)` and `α = 1/2`:
generator axioms, Slater value `-1/2`, conjugate values `1` at `(1/2, 1/2)` and `⊤` at `0`, and
`riskMeasure = 2` on `(0, 2)`. -/
private theorem cvarGenerator_fin2_witness :
    let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let η : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 2
    IsGenerator (cvarGenerator p (1 / 2)) ∧
      cvarGenerator p (1 / 2) p = ((-(1 / 2 : ℝ) : ℝ) : EReal) ∧
      (∃ B : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ, (∀ q w, B q w = ∑ i, q i * w i) ∧
        TauCeti.fenchelConjugate B (cvarGenerator p (1 / 2)) (fun _ ↦ 1 / 2) = (1 : EReal) ∧
        TauCeti.fenchelConjugate B (cvarGenerator p (1 / 2)) (0 : Fin 2 → ℝ) = ⊤) ∧
      riskMeasure (cvarGenerator p (1 / 2)) η = 2 := by
  intro p η
  have hα : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨isGenerator_cvarGenerator isProbDist_uniformFin2 pos_uniformFin2 hα,
    cvarGenerator_self pos_uniformFin2 (1 / 2),
    ⟨dotPairing (Fin 2), dotPairing_apply (Fin 2), ?_, ?_⟩, ?_⟩
  · exact fenchelConjugate_cvarGenerator_of_nonneg_of_sum_eq pos_uniformFin2 (1 / 2)
      (dotPairing_apply (Fin 2)) (fun _ ↦ by norm_num) (by simp; norm_num)
  · exact fenchelConjugate_cvarGenerator_of_not pos_uniformFin2 hα (dotPairing_apply (Fin 2))
      (by simp; norm_num)
  · rw [riskMeasure_cvarGenerator_eq_finCVaR isProbDist_uniformFin2 pos_uniformFin2 hα η,
      finCVaR_of_mem_Ioo p hα η, finVaR_uniformFin2_zero_two (1 / 2) (by norm_num) le_rfl,
      Fin.sum_univ_two]
    simp [p, η]; norm_num

/-- Concrete `Fin 2` witness for `cvarNormGenerator` with uniform `p = (1/2, 1/2)` and `α = 1/2`:
generator axioms, conjugate value `2` at `(1, 1)`, and `riskMeasure = 2` on `(0, 2)`. -/
private theorem cvarNormGenerator_fin2_witness :
    let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let η : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 2
    IsGenerator (cvarNormGenerator p (1 / 2)) ∧
      (∃ B : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ, (∀ q w, B q w = ∑ i, q i * w i) ∧
        TauCeti.fenchelConjugate B (cvarNormGenerator p (1 / 2)) (1 : Fin 2 → ℝ) =
          (2 : EReal)) ∧
      riskMeasure (cvarNormGenerator p (1 / 2)) η = 2 := by
  intro p η
  have hα : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨isGenerator_cvarNormGenerator isProbDist_uniformFin2 pos_uniformFin2 hα,
    ⟨dotPairing (Fin 2), dotPairing_apply (Fin 2), ?_⟩, ?_⟩
  · have h := fenchelConjugate_cvarNormGenerator_of_sum_le pos_uniformFin2 (1 / 2)
      (dotPairing_apply (Fin 2)) (w := (1 : Fin 2 → ℝ)) (by simp)
    rw [h]
    congr 1
    norm_num
  · rw [riskMeasure_cvarNormGenerator_eq_finCVaR isProbDist_uniformFin2 pos_uniformFin2 hα η,
      finCVaR_of_mem_Ioo p hα η, finVaR_uniformFin2_zero_two (1 / 2) (by norm_num) le_rfl,
      Fin.sum_univ_two]
    simp [p, η]; norm_num

/-- Concrete `Fin 2` witness for `evarGenerator` with uniform `p = (1/2, 1/2)` and `α = 1/2`:
generator axioms, Slater value `log (1/2)`, Gibbs conjugate `log (1 + exp 2)` at `(0, 2)`,
exact risk value `2` on `(0, 2)`, and weak duality at `λ = 1`. -/
private theorem evarGenerator_fin2_witness :
    let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let η : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 2
    IsGenerator (evarGenerator p (1 / 2)) ∧
      evarGenerator p (1 / 2) p = ((Real.log (1 / 2) : ℝ) : EReal) ∧
      (∃ B : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ, (∀ q w, B q w = ∑ i, q i * w i) ∧
        TauCeti.fenchelConjugate B (evarGenerator p (1 / 2)) η =
          ((Real.log (1 + Real.exp 2) : ℝ) : EReal)) ∧
      riskMeasure (evarGenerator p (1 / 2)) η = 2 ∧
      riskMeasure (evarGenerator p (1 / 2)) η ≤
        Real.log ((1 - (1 / 2 : ℝ))⁻¹ * ∑ i, p i * Real.exp (η i)) := by
  intro p η
  have hα : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hgen := isGenerator_evarGenerator isProbDist_uniformFin2 pos_uniformFin2 hα
  have hrisk : riskMeasure (evarGenerator p (1 / 2)) η = 2 := by
    obtain ⟨⟨q₀, hq₀, hmax⟩, hub⟩ := isGreatest_riskMeasure hgen η
    refine le_antisymm ?_ ?_
    · rw [← hmax]
      calc ∑ i, q₀ i * η i
          ≤ ∑ i, q₀ i * 2 := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (by fin_cases i <;> norm_num [η]) (hq₀.1.nonneg i)
        _ = 2 := by rw [← Finset.sum_mul, hq₀.1.sum_eq_one, one_mul]
    · let e₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
      have he₁_prob : IsProbDist e₁ := ⟨fun i ↦ by fin_cases i <;> norm_num [e₁], by simp [e₁]⟩
      have he₁_kl : ∑ i, klTerm (e₁ i) (p i) ≤ -Real.log (1 - 1 / 2) := by
        rw [Fin.sum_univ_two, show (1 - (1 / 2 : ℝ)) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv,
          neg_neg]
        simp [e₁, p]
      have he₁_mem : e₁ ∈ ambiguitySet (evarGenerator p (1 / 2)) :=
        (mem_ambiguitySet_evarGenerator_iff p (1 / 2)).mpr ⟨he₁_prob, he₁_kl⟩
      have hle : ∑ i, e₁ i * η i ≤ riskMeasure (evarGenerator p (1 / 2)) η :=
        hub ⟨e₁, he₁_mem, rfl⟩
      simpa [e₁, η] using hle
  have hself : evarGenerator p (1 / 2) p = ((Real.log (1 / 2) : ℝ) : EReal) := by
    rw [evarGenerator_self isProbDist_uniformFin2 pos_uniformFin2 (1 / 2),
      show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num]
  refine ⟨hgen, hself, ⟨dotPairing (Fin 2), dotPairing_apply (Fin 2), ?_⟩, hrisk, ?_⟩
  · rw [fenchelConjugate_evarGenerator isProbDist_uniformFin2 pos_uniformFin2 hα
      (dotPairing_apply (Fin 2)) η]
    congr 2; rw [Fin.sum_univ_two]; simp [η]; ring
  · have hweak := riskMeasure_evarGenerator_le isProbDist_uniformFin2 pos_uniformFin2 hα η
      (lam := 1) one_pos
    simpa only [one_mul, div_one] using hweak

/-- Concrete `Fin 2` witness for `tvGenerator` with uniform `p = (1/2, 1/2)`:
generator axioms at `δ = 1/4`, Slater value `-1/4`, conjugate value `3/4` at `(1/2, 1/2)`,
and non-trivial risk value `3/2` on `(0, 2)` (matching `tvRisk p (1/4) (0, 2)`). -/
private theorem tvGenerator_fin2_witness :
    let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let η : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 2
    IsGenerator (tvGenerator p (1 / 4)) ∧
      tvGenerator p (1 / 4) p = ((-(1 / 4 : ℝ) : ℝ) : EReal) ∧
      (∃ B : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ, (∀ q w, B q w = ∑ i, q i * w i) ∧
        TauCeti.fenchelConjugate B (tvGenerator p (1 / 4)) (fun _ ↦ 1 / 2) =
          ((3 / 4 : ℝ) : EReal)) ∧
      riskMeasure (tvGenerator p (1 / 4)) η = 3 / 2 := by
  intro p η
  have hδ : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨isGenerator_tvGenerator isProbDist_uniformFin2 hδ, tvGenerator_self p (1 / 4),
    ⟨dotPairing (Fin 2), dotPairing_apply (Fin 2), ?_⟩, ?_⟩
  · have h := fenchelConjugate_tvGenerator_of_abs_le p (1 / 4) (dotPairing_apply (Fin 2))
      (w := fun _ ↦ 1 / 2) (fun _ ↦ by norm_num)
    rw [h, Fin.sum_univ_two]
    congr 1; norm_num
  · have hsup : Finset.univ.sup' Finset.univ_nonempty η = 2 := by
      refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
        (Finset.le_sup' η (Finset.mem_univ (1 : Fin 2)))
      fin_cases i <;> simp [η]
    rw [riskMeasure_tvGenerator_eq_tvRisk isProbDist_uniformFin2 ⟨hδ.1.le, hδ.2.le⟩ η,
      tvRisk_of_mem_Ioo p hδ η, hsup,
      finVaR_uniformFin2_zero_two (1 / 4) (by norm_num) (by norm_num), Fin.sum_univ_two]
    simp [p, η]; norm_num

end Witnesses

end PaperLib.ProbabilityTheory.RiskEnvelope

end
