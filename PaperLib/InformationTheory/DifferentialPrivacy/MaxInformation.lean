module

public import PaperLib.InformationTheory.DifferentialPrivacy.GroupPrivacy
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Composition.MeasureComp

import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic
import TauCeti.MeasureTheory.Measure.Decomposition.Prod

/-!
# Measure-Theoretic Approximate Max-Information and Differential Privacy Concentration

Measure-theoretic $\beta$-approximate max-information between an input law and a transition kernel
together with sub-Gaussian privacy-loss concentration for pure $\varepsilon$-differentially private
mechanisms on independent product distributions (Dwork, Feldman, Hardt, Pitassi, Reingold, and Roth,
2015; Dziugaite and Roy, 2018).

## Main declarations
- `InformationTheory.HasApproxMaxInfo`, `InformationTheory.approxMaxInfo`,
  `InformationTheory.hasApproxMaxInfo_approxMaxInfo`, `InformationTheory.HasApproxMaxInfo.map`,
  `InformationTheory.hasApproxMaxInfo_of_measureReal_llr_gt_le`.
- `InformationTheory.IsDifferentiallyPrivate.integral_exp_mul_llr_compProd_pi_le`,
  `InformationTheory.IsDifferentiallyPrivate.hasApproxMaxInfo_pi_sharp`,
  `InformationTheory.IsDifferentiallyPrivate.hasApproxMaxInfo_pi`,
  `InformationTheory.IsDifferentiallyPrivate.approxMaxInfo_pi_le`.
- `InformationTheory.boolRandomizedResponseKernel`,
  `InformationTheory.hasApproxMaxInfo_boolRandomizedResponseKernel`,
  `InformationTheory.not_hasApproxMaxInfo_boolRandomizedResponseKernel_zero_zero`,
  `InformationTheory.exists_boolRandomizedResponseKernel_maxInfo_witness`.

## References

* Milad Sefidgaran, Abdellatif Zaidi, Piotr Krasnowski, *Generalization Guarantees for
  Representation Learning via Data-Dependent Gaussian Mixture Priors*, arXiv:2502.15540 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace InformationTheory

private lemma measureReal_le_mul_of_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsFiniteMeasure μ₂] {c : ℝ} (hc : 0 ≤ c)
    {E₁ : Set Ω₁} {E₂ : Set Ω₂} (h : μ₁ E₁ ≤ ENNReal.ofReal c * μ₂ E₂) :
    μ₁.real E₁ ≤ c * μ₂.real E₂ := by
  rw [measureReal_def, measureReal_def, ← ENNReal.toReal_ofReal hc, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h

/-! ### Measure-theoretic $\beta$-approximate max-information and calculus -/

section ApproxMaxInfo
variable {X Y Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Y']

/-- Eventwise $\beta$-approximate max-information at level $k$ between $\mu$ and $\kappa$. -/
def HasApproxMaxInfo (μ : Measure X) (κ : Kernel X Y) (β k : ℝ) : Prop :=
  ∀ ⦃E : Set (X × Y)⦄, MeasurableSet E →
    (μ ⊗ₘ κ).real E ≤ Real.exp k * (μ.prod (κ ∘ₘ μ)).real E + β

/-- Unfolding formula for `InformationTheory.HasApproxMaxInfo`. -/
lemma hasApproxMaxInfo_def (μ : Measure X) (κ : Kernel X Y) (β k : ℝ) :
    HasApproxMaxInfo μ κ β k = ∀ ⦃E : Set (X × Y)⦄, MeasurableSet E →
      (μ ⊗ₘ κ).real E ≤ Real.exp k * (μ.prod (κ ∘ₘ μ)).real E + β := by rfl

/-- Eventwise characterization of `InformationTheory.HasApproxMaxInfo`. -/
@[simp, grind =] lemma hasApproxMaxInfo_iff {μ : Measure X} {κ : Kernel X Y} {β k : ℝ} :
    HasApproxMaxInfo μ κ β k ↔ ∀ ⦃E : Set (X × Y)⦄, MeasurableSet E →
      (μ ⊗ₘ κ).real E ≤ Real.exp k * (μ.prod (κ ∘ₘ μ)).real E + β := by rfl

/-- Infimal $\beta$-approximate max-information $I_\infty^\beta(\mu; \kappa)$. -/
noncomputable def approxMaxInfo (μ : Measure X) (κ : Kernel X Y) (β : ℝ) : ℝ :=
  sInf {k : ℝ | 0 ≤ k ∧ HasApproxMaxInfo μ κ β k}

/-- Unfolding formula for `InformationTheory.approxMaxInfo`. -/
lemma approxMaxInfo_def (μ : Measure X) (κ : Kernel X Y) (β : ℝ) :
    approxMaxInfo μ κ β = sInf {k : ℝ | 0 ≤ k ∧ HasApproxMaxInfo μ κ β k} := by rfl

/-- `approxMaxInfo μ κ β` is always nonnegative. -/
theorem approxMaxInfo_nonneg (μ : Measure X) (κ : Kernel X Y) (β : ℝ) :
    0 ≤ approxMaxInfo μ κ β := by exact Real.sInf_nonneg fun _ hk ↦ hk.1

variable {μ : Measure X} {κ : Kernel X Y}

/-- Monotonicity of `HasApproxMaxInfo` in both slack $\beta$ and threshold $k$. -/
theorem HasApproxMaxInfo.mono {β₁ β₂ k₁ k₂ : ℝ} (h : HasApproxMaxInfo μ κ β₁ k₁) (hβ : β₁ ≤ β₂)
    (hk : k₁ ≤ k₂) : HasApproxMaxInfo μ κ β₂ k₂ := by
  intro E hE; exact (h hE).trans (add_le_add
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hk) measureReal_nonneg) hβ)

/-- Predicate-event bound from `HasApproxMaxInfo` on any measurable subset $\{p \mid f(p)\}$. -/
theorem HasApproxMaxInfo.measureReal_setOf_le {β k : ℝ} (h : HasApproxMaxInfo μ κ β k)
    {f : X × Y → Prop} (hf : MeasurableSet {p | f p}) :
    (μ ⊗ₘ κ).real {p | f p} ≤ Real.exp k * (μ.prod (κ ∘ₘ μ)).real {p | f p} + β := by exact h hf

/-- Deterministic post-processing invariance along any measurable map $g : Y \to Y'$. -/
theorem HasApproxMaxInfo.map [SFinite μ] [IsSFiniteKernel κ] {β k : ℝ}
    (h : HasApproxMaxInfo μ κ β k) {g : Y → Y'} (hg : Measurable g) :
    HasApproxMaxInfo μ (κ.map g) β k := by
  intro E hE; have hfg : Measurable (Prod.map (id : X → X) g) := measurable_id.prodMap hg
  have hcompProd : μ ⊗ₘ κ.map g = (μ ⊗ₘ κ).map (Prod.map id g) := by
    ext A hA
    rw [Measure.compProd_apply hA, Measure.map_apply hfg hA, Measure.compProd_apply (hfg hA)]
    exact lintegral_congr fun x ↦ Kernel.map_apply' _ hg x (measurable_prodMk_left hA)
  have hprod : μ.prod (κ.map g ∘ₘ μ) = (μ.prod (κ ∘ₘ μ)).map (Prod.map id g) := by
    rw [← Measure.map_comp _ _ hg]; simpa using Measure.map_prod_map μ (κ ∘ₘ μ) measurable_id hg
  rw [hcompProd, hprod, map_measureReal_apply hfg hE, map_measureReal_apply hfg hE]
  exact h (hfg hE)

/-- Any nonnegative admissible threshold $k \ge 0$ upper-bounds `approxMaxInfo μ κ β`. -/
theorem approxMaxInfo_le_of_hasApproxMaxInfo {β k : ℝ} (hk : 0 ≤ k)
    (h : HasApproxMaxInfo μ κ β k) : approxMaxInfo μ κ β ≤ k := by
  exact csInf_le ⟨0, fun _ hk' ↦ hk'.1⟩ ⟨hk, h⟩

/-- Right-continuity attainment of `approxMaxInfo μ κ β` when the admissible set is nonempty. -/
theorem hasApproxMaxInfo_approxMaxInfo {β : ℝ}
    (hne : {k : ℝ | 0 ≤ k ∧ HasApproxMaxInfo μ κ β k}.Nonempty) :
    HasApproxMaxInfo μ κ β (approxMaxInfo μ κ β) := by
  intro E hE
  have hcl : IsClosed {k | (μ ⊗ₘ κ).real E ≤ Real.exp k * (μ.prod (κ ∘ₘ μ)).real E + β} :=
    isClosed_le continuous_const (by fun_prop)
  exact closure_minimal (s := {k | 0 ≤ k ∧ HasApproxMaxInfo μ κ β k}) (fun _ hk ↦ hk.2 hE) hcl
    (csInf_mem_closure hne ⟨0, fun _ hk ↦ hk.1⟩)

private lemma hasApproxMaxInfo_of_measureReal_univ_le [IsFiniteMeasure (μ ⊗ₘ κ)] {β : ℝ}
    (hβ : (μ ⊗ₘ κ).real Set.univ ≤ β) : HasApproxMaxInfo μ κ β 0 := by
  intro E _; linarith [(measureReal_mono (Set.subset_univ E)).trans hβ,
    mul_nonneg (Real.exp_pos 0).le (measureReal_nonneg (μ := μ.prod (κ ∘ₘ μ)) (s := E))]

/-- Nonemptiness of the admissible set when
$(\mu \otimes_{\mathrm{m}} \kappa)(\mathrm{univ}) \le \beta$. -/
theorem nonempty_hasApproxMaxInfo_of_measureReal_univ_le [IsFiniteMeasure (μ ⊗ₘ κ)] {β : ℝ}
    (hβ : (μ ⊗ₘ κ).real Set.univ ≤ β) : {k : ℝ | 0 ≤ k ∧ HasApproxMaxInfo μ κ β k}.Nonempty := by
  exact ⟨0, le_rfl, hasApproxMaxInfo_of_measureReal_univ_le hβ⟩

private lemma hasApproxMaxInfo_of_le_smul [IsFiniteMeasure μ] [IsFiniteKernel κ] {β k : ℝ}
    (hβ : 0 ≤ β) (hdom : μ ⊗ₘ κ ≤ ENNReal.ofReal (Real.exp k) • μ.prod (κ ∘ₘ μ)) :
    HasApproxMaxInfo μ κ β k := by
  intro E _; linarith [measureReal_le_mul_of_le (Real.exp_pos k).le
    (by simpa [smul_apply, smul_eq_mul] using hdom E)]

/-- Nonemptiness of the admissible set under pure $(\alpha, 0)$-indistinguishability. -/
theorem IsApproxIndistinguishable.nonempty_hasApproxMaxInfo [IsProbabilityMeasure μ]
    [IsMarkovKernel κ] {α β : ℝ}
    (h : IsApproxIndistinguishable α 0 (μ ⊗ₘ κ) (μ.prod (κ ∘ₘ μ))) (hβ : 0 ≤ β) :
    {k : ℝ | 0 ≤ k ∧ HasApproxMaxInfo μ κ β k}.Nonempty := by
  exact ⟨α, h.nonneg_of_zero, hasApproxMaxInfo_of_le_smul hβ h.le_smul⟩

/-- Exact $(0, 0)$-max-information holds iff joint and product laws coincide. -/
theorem hasApproxMaxInfo_zero_zero_iff [IsProbabilityMeasure μ] [IsMarkovKernel κ] :
    HasApproxMaxInfo μ κ 0 0 ↔ μ ⊗ₘ κ = μ.prod (κ ∘ₘ μ) := by
  refine ⟨fun h ↦ Measure.ext fun E hE ↦ ?_, fun hEq _ _ ↦ by simp [hEq]⟩
  have hsum (ν : Measure (X × Y)) [IsProbabilityMeasure ν] : ν.real E + ν.real Eᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hE.compl, Set.union_compl_self, probReal_univ]
  have hEqR : (μ ⊗ₘ κ).real E = (μ.prod (κ ∘ₘ μ)).real E := by
    linarith [show (μ ⊗ₘ κ).real E ≤ (μ.prod (κ ∘ₘ μ)).real E by simpa using h hE,
      show (μ ⊗ₘ κ).real Eᶜ ≤ (μ.prod (κ ∘ₘ μ)).real Eᶜ by simpa using h hE.compl,
      hsum (μ ⊗ₘ κ), hsum (μ.prod (κ ∘ₘ μ))]
  rw [← ofReal_measureReal, ← ofReal_measureReal, hEqR]

/-- Log-likelihood-ratio tail bridge to `HasApproxMaxInfo μ κ β k`. -/
theorem hasApproxMaxInfo_of_measureReal_llr_gt_le [IsFiniteMeasure μ] [IsFiniteKernel κ] {β k : ℝ}
    (hac : μ ⊗ₘ κ ≪ μ.prod (κ ∘ₘ μ))
    (htail : (μ ⊗ₘ κ).real {p | k < llr (μ ⊗ₘ κ) (μ.prod (κ ∘ₘ μ)) p} ≤ β) :
    HasApproxMaxInfo μ κ β k := by
  set P := μ ⊗ₘ κ; set Q := μ.prod (κ ∘ₘ μ); intro E hE; let A : Set (X × Y) := {p | k < llr P Q p}
  have hA : MeasurableSet A := measurableSet_Ioi.preimage (measurable_llr P Q)
  let E₁ : Set (X × Y) := E ∩ Aᶜ; let E₂ : Set (X × Y) := E ∩ A
  have hdisj : Disjoint E₁ E₂ := Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2 hx₂.2
  have hunion : E₁ ∪ E₂ = E := by ext p; simp only [E₁, E₂]; grind
  have hE₁_enn : P E₁ ≤ ENNReal.ofReal (Real.exp k) * Q E := by
    calc P E₁ = ∫⁻ p in E₁, P.rnDeriv Q p ∂Q := (Measure.setLIntegral_rnDeriv hac E₁).symm
      _ ≤ ∫⁻ _ in E₁, ENNReal.ofReal (Real.exp k) ∂Q := by
        refine setLIntegral_mono_ae (by fun_prop) ?_
        filter_upwards [Measure.rnDeriv_lt_top P Q] with p htop hpE₁
        by_cases hr0 : P.rnDeriv Q p = 0
        · simp [hr0]
        · rw [← ENNReal.ofReal_toReal htop.ne]
          exact ENNReal.ofReal_le_ofReal ((Real.exp_log (ENNReal.toReal_pos hr0 htop.ne)).symm ▸
            Real.exp_le_exp.mpr (not_lt.mp hpE₁.2))
      _ ≤ ENNReal.ofReal (Real.exp k) * Q E := by
        simpa using mul_le_mul_right (measure_mono (Set.inter_subset_left : E₁ ⊆ E)) _
  have hsplit : P.real E = P.real E₁ + P.real E₂ := by
    rw [← hunion, measureReal_union hdisj (hE.inter hA)]
  linarith [measureReal_le_mul_of_le (Real.exp_pos k).le hE₁_enn,
    (measureReal_mono (Set.inter_subset_right : E₂ ⊆ A)).trans htail]

/-- A constant Markov kernel `Kernel.const X ν` on $(X, \mu)$ has $(0, 0)$-max-information. -/
theorem hasApproxMaxInfo_const (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y)
    [IsProbabilityMeasure ν] : HasApproxMaxInfo μ (Kernel.const X ν) 0 0 := by
  intro E _; have hcomp : Kernel.const X ν ∘ₘ μ = ν := by ext B hB; simp
  rw [Measure.compProd_const, hcomp, Real.exp_zero, one_mul, add_zero]

/-- On a `Subsingleton` domain, every Markov kernel has $(\beta, 0)$-max-information
($\beta \ge 0$). -/
theorem hasApproxMaxInfo_subsingleton [Subsingleton X] (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X Y) [IsMarkovKernel κ] {β : ℝ} (hβ : 0 ≤ β) : HasApproxMaxInfo μ κ β 0 := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
  · have h := measure_univ (μ := μ); simp [Subsingleton.elim μ 0] at h
  · have hκ : κ = Kernel.const X (κ x₀) := by
      ext x B _; rw [Subsingleton.elim x x₀, Kernel.const_apply]
    exact hκ ▸ (hasApproxMaxInfo_const μ (κ x₀)).mono hβ le_rfl
end ApproxMaxInfo
/-! ### Sub-Gaussian privacy-loss MGF and max-information on product distributions -/
section ProductDP
section Helpers
variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]

private lemma tilted_hoeffding_one_coord {μ₀ : Measure α} [IsProbabilityMeasure μ₀]
    {u : α → ℝ≥0∞} (hu : Measurable u) (h_int1 : ∫⁻ z, u z ∂μ₀ = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hratio : ∀ᵐ p : α × α ∂(μ₀.prod μ₀), u p.1 ≤ ENNReal.ofReal (Real.exp ε) * u p.2)
    {t : ℝ} (ht : 0 ≤ t) : ∫ z, (u z).toReal * Real.exp (t * Real.log (u z).toReal) ∂μ₀ ≤
      Real.exp (t * ε ^ 2 / 8 + t ^ 2 * ε ^ 2 / 8) := by
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp ε); let M : ℝ≥0∞ := essSup u μ₀
  have hu_le_M : ∀ᵐ z ∂μ₀, u z ≤ M := ENNReal.ae_le_essSup u
  have h1_le_M : 1 ≤ M := h_int1.symm.trans_le ((lintegral_mono_ae hu_le_M).trans_eq (by simp))
  have hM_le_c : M ≤ c := essSup_le_of_ae_le c <| (Measure.ae_ae_of_ae_prod hratio).mono fun z₁ h ↦
    (by simp : u z₁ = ∫⁻ _, u z₁ ∂μ₀).trans_le
      ((lintegral_mono_ae h).trans_eq (by rw [lintegral_const_mul _ hu, h_int1, mul_one]))
  have hM_ne_top : M ≠ ∞ := (hM_le_c.trans_lt ENNReal.ofReal_lt_top).ne
  have hM_pos : 0 < M.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le h1_le_M).ne' hM_ne_top
  have hswap : ∀ᵐ p : α × α ∂(μ₀.prod μ₀), u p.2 ≤ c * u p.1 :=
    (ae_map_iff measurable_swap.aemeasurable (measurableSet_le (hu.comp measurable_fst)
      (measurable_const.mul (hu.comp measurable_snd)))).mp
        ((Measure.prod_swap (μ := μ₀) (ν := μ₀)).symm ▸ hratio)
  have hM_le_cu : ∀ᵐ z ∂μ₀, M ≤ c * u z :=
    (Measure.ae_ae_of_ae_prod hswap).mono fun z hz ↦ essSup_le_of_ae_le (c * u z) hz
  have hu_lt_top : ∀ᵐ z ∂μ₀, u z < ∞ := hu_le_M.mono fun _ hz ↦ hz.trans_lt hM_ne_top.lt_top
  have hu_pos : ∀ᵐ z ∂μ₀, 0 < (u z).toReal := by
    filter_upwards [hM_le_cu, hu_lt_top] with z hlo htop
    have h0 : u z ≠ 0 := fun h ↦ by simp [h, (zero_lt_one.trans_le h1_le_M).ne'] at hlo
    exact ENNReal.toReal_pos h0 htop.ne
  let X : α → ℝ := fun z ↦ Real.log (u z).toReal; let b : ℝ := Real.log M.toReal
  have hb_Icc : ∀ᵐ z ∂μ₀, X z ∈ Set.Icc (b - ε) b := by
    filter_upwards [hM_le_cu, hu_le_M, hu_lt_top, hu_pos] with z hlo hhi htop hpos
    have hlo_r : M.toReal ≤ Real.exp ε * (u z).toReal := by
      simpa [c, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos ε).le] using
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop.ne) hlo
    have hlog := Real.log_le_log hM_pos hlo_r
    rw [Real.log_mul (Real.exp_pos ε).ne' hpos.ne', Real.log_exp] at hlog
    exact ⟨by dsimp only [X, b]; linarith, Real.log_le_log hpos (ENNReal.toReal_mono hM_ne_top hhi)⟩
  let ν : Measure α := μ₀.withDensity u
  have : IsProbabilityMeasure ν :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, h_int1]⟩
  have hSub := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hu.ennreal_toReal.log.aemeasurable
    ((withDensity_absolutelyContinuous μ₀ u).ae_le hb_Icc)
  have hc_eq : (((‖b - (b - ε)‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = ε ^ 2 / 4 := by
    rw [show b - (b - ε) = ε by ring]; push_cast; rw [Real.norm_of_nonneg hε]; ring
  have hmgf_pull (r : ℝ) : mgf (fun z ↦ X z - ν[X]) ν r =
      Real.exp (-r * ν[X]) * ∫ z, Real.exp (r * X z) ∂ν := by
    rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      dsimp only; rw [← Real.exp_add]; congr 1; ring)
  have hmean_le : ν[X] ≤ ε ^ 2 / 8 := by
    have h1 := hSub.mgf_le (-1); have hint1 : ∫ z, Real.exp ((-1 : ℝ) * X z) ∂ν = 1 := by
      rw [integral_withDensity_eq_integral_toReal_smul hu hu_lt_top]
      have hae1 : (fun z ↦ (u z).toReal • Real.exp ((-1 : ℝ) * X z)) =ᵐ[μ₀] fun _ ↦ (1 : ℝ) := by
        filter_upwards [hu_pos] with z hpos
        simp [X, smul_eq_mul, Real.exp_neg, Real.exp_log hpos, mul_inv_cancel₀ hpos.ne']
      rw [integral_congr_ae hae1]; simp
    rw [hc_eq, hmgf_pull (-1), hint1, mul_one, neg_neg, one_mul] at h1
    exact Real.exp_le_exp.mp (h1.trans_eq (by congr 1; ring))
  have hmgf_t := hSub.mgf_le t; rw [hc_eq, hmgf_pull t] at hmgf_t
  have hint_le : ∫ z, Real.exp (t * X z) ∂ν ≤ Real.exp (t * ν[X] + t ^ 2 * ε ^ 2 / 8) :=
    le_of_mul_le_mul_left (hmgf_t.trans_eq <| by
      rw [← Real.exp_add]; congr 1; ring) (Real.exp_pos _)
  have hwd_eq : ∫ z, Real.exp (t * X z) ∂ν =
      ∫ z, (u z).toReal * Real.exp (t * Real.log (u z).toReal) ∂μ₀ := by
    simpa [X, smul_eq_mul] using
      integral_withDensity_eq_integral_toReal_smul hu hu_lt_top (fun z ↦ Real.exp (t * X z))
  exact hwd_eq ▸ hint_le.trans (Real.exp_le_exp.mpr (by nlinarith))

private lemma isApproxIndistinguishable_zero_of_forall_le {μ₁ μ₂ : Measure Ω} [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] {r : ℝ}
    (h₁ : ∀ ⦃B : Set Ω⦄, MeasurableSet B → μ₁ B ≤ ENNReal.ofReal (Real.exp r) * μ₂ B)
    (h₂ : ∀ ⦃B : Set Ω⦄, MeasurableSet B → μ₂ B ≤ ENNReal.ofReal (Real.exp r) * μ₁ B) :
    IsApproxIndistinguishable r 0 μ₁ μ₂ := by
  rw [isApproxIndistinguishable_iff_forall]; intro B hB
  rw [approxIndistinguishableReal_iff, add_zero, add_zero]
  exact ⟨measureReal_le_mul_of_le (Real.exp_pos r).le (h₁ hB),
    measureReal_le_mul_of_le (Real.exp_pos r).le (h₂ hB)⟩

private lemma isApproxIndistinguishable_compProd_of_forall (μ : Measure α) [IsProbabilityMeasure μ]
    {κ₁ κ₂ : Kernel α Ω} [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] {r : ℝ}
    (h : ∀ x : α, IsApproxIndistinguishable r 0 (κ₁ x) (κ₂ x)) :
    IsApproxIndistinguishable r 0 (μ ⊗ₘ κ₁) (μ ⊗ₘ κ₂) := by
  have hside {η₁ η₂ : Kernel α Ω} [IsMarkovKernel η₁] [IsMarkovKernel η₂]
      (hη : ∀ x, IsApproxIndistinguishable r 0 (η₁ x) (η₂ x)) ⦃E : Set (α × Ω)⦄
      (hE : MeasurableSet E) : (μ ⊗ₘ η₁) E ≤ ENNReal.ofReal (Real.exp r) * (μ ⊗ₘ η₂) E := by
    rw [Measure.compProd_apply hE, Measure.compProd_apply hE,
      ← lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left hE)]
    exact lintegral_mono fun x ↦ by
      simpa [smul_apply, smul_eq_mul] using (hη x).le_smul (Prod.mk x ⁻¹' E)
  exact isApproxIndistinguishable_zero_of_forall_le (hside h) (hside fun x ↦ (h x).symm)

private lemma isApproxIndistinguishable_comp_of_forall {μ : Measure α} [IsProbabilityMeasure μ]
    {κ : Kernel α Ω} [IsMarkovKernel κ] {r : ℝ}
    (h : ∀ x x' : α, IsApproxIndistinguishable r 0 (κ x) (κ x')) (x : α) :
    IsApproxIndistinguishable r 0 (κ x) (κ ∘ₘ μ) :=
  isApproxIndistinguishable_zero_of_forall_le
    (fun B hB ↦ (by simp : κ x B = ∫⁻ _, κ x B ∂μ).trans_le <|
      (lintegral_mono fun x' ↦ by simpa [smul_apply, smul_eq_mul] using (h x x').le_smul B).trans_eq
        (by rw [lintegral_const_mul _ (κ.measurable_coe hB), Measure.bind_apply hB κ.aemeasurable]))
    (fun B hB ↦ (Measure.bind_apply hB κ.aemeasurable).trans_le <|
      (lintegral_mono fun x' ↦ by simpa [smul_apply, smul_eq_mul] using (h x' x).le_smul B).trans_eq
        (by simp))

private lemma integrable_exp_mul_llr_of_isApproxIndistinguishable {P Q : Measure Ω}
    [IsProbabilityMeasure P] {r : ℝ}
    (h : IsApproxIndistinguishable r 0 P Q) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * llr P Q ω)) P := by
  refine (integrable_const (Real.exp (|t| * |r|))).mono'
    ((measurable_const.mul (measurable_llr P Q)).exp.aestronglyMeasurable) ?_
  filter_upwards [h.ae_abs_llr_le] with ω hω; rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans
    ((abs_mul t _).le.trans (mul_le_mul_of_nonneg_left (hω.trans (le_abs_self r)) (abs_nonneg t))))

private lemma absolutelyContinuous_prod_right (μ₀ : Measure α) {P Q : Measure Ω}
    [SFinite P] [SFinite Q] (hPQ : P ≪ Q) : μ₀.prod P ≪ μ₀.prod Q :=
  Measure.AbsolutelyContinuous.mk fun S hS h0 ↦ by
    rw [Measure.prod_apply hS, lintegral_eq_zero_iff (measurable_measure_prodMk_left hS)] at h0 ⊢
    exact h0.mono fun _ hz ↦ hPQ hz

private lemma rnDeriv_prod_right (μ₀ : Measure α) [IsFiniteMeasure μ₀] {P Q : Measure Ω}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (hPQ : P ≪ Q) :
    (μ₀.prod P).rnDeriv (μ₀.prod Q) =ᵐ[μ₀.prod Q] fun p ↦ P.rnDeriv Q p.2 := by
  have hac : μ₀.prod P ≪ μ₀.prod Q := absolutelyContinuous_prod_right μ₀ hPQ
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
    ((Measure.measurable_rnDeriv P Q).comp measurable_snd) fun S hS _ ↦ ?_
  let g : α × Ω → ℝ≥0∞ := S.indicator fun p ↦ P.rnDeriv Q p.2
  have hg : Measurable g := ((Measure.measurable_rnDeriv P Q).comp measurable_snd).indicator hS
  rw [Measure.setLIntegral_rnDeriv hac, Measure.prod_apply hS, ← lintegral_indicator hS]
  change ∫⁻ z, P (Prod.mk z ⁻¹' S) ∂μ₀ = ∫⁻ a, g a ∂(μ₀.prod Q)
  rw [MeasureTheory.lintegral_prod g hg.aemeasurable]; refine lintegral_congr fun z ↦ ?_
  have hind : (fun w ↦ g (z, w)) = (Prod.mk z ⁻¹' S).indicator (P.rnDeriv Q) := by
    ext w; by_cases hw : (z, w) ∈ S <;> simp [g, hw]
  rw [hind, lintegral_indicator (measurable_prodMk_left hS), Measure.setLIntegral_rnDeriv hPQ]

private lemma compProd_llr_mgf_step (μ₀ : Measure α) [IsProbabilityMeasure μ₀] (η : Kernel α Ω)
    [IsMarkovKernel η] (Q₀ : Measure Ω) [IsProbabilityMeasure Q₀] {ε α₀ t : ℝ} (hε : 0 ≤ ε)
    (ht : 0 ≤ t) (hη : ∀ (z₁ z₂ : α) ⦃B : Set Ω⦄, MeasurableSet B →
      η z₁ B ≤ ENNReal.ofReal (Real.exp ε) * η z₂ B)
    (hP₀Q₀ : IsApproxIndistinguishable α₀ 0 (η ∘ₘ μ₀) Q₀)
    (hInt : Integrable (fun q ↦ Real.exp (t * llr (μ₀ ⊗ₘ η) (μ₀.prod Q₀) q)) (μ₀ ⊗ₘ η)) :
    ∫ q, Real.exp (t * llr (μ₀ ⊗ₘ η) (μ₀.prod Q₀) q) ∂(μ₀ ⊗ₘ η) ≤
      (∫ w, Real.exp (t * llr (η ∘ₘ μ₀) Q₀ w) ∂(η ∘ₘ μ₀)) *
        Real.exp (t * ε ^ 2 / 8 + t ^ 2 * ε ^ 2 / 8) := by
  set Phat := μ₀ ⊗ₘ η; set P₀ := η ∘ₘ μ₀; set R := μ₀.prod P₀; set Qhat := μ₀.prod Q₀
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp ε)
  have hPhat_R_ac : Phat ≪ R := Measure.AbsolutelyContinuous.mk fun S hS hR0 ↦ by
    have hle : Phat S ≤ c * R S := by
      rw [Measure.compProd_apply hS, Measure.prod_apply hS,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun z₁ ↦ ?_
      have hB : MeasurableSet (Prod.mk z₁ ⁻¹' S) := measurable_prodMk_left hS
      exact (by simp : η z₁ (Prod.mk z₁ ⁻¹' S) = ∫⁻ _, η z₁ (Prod.mk z₁ ⁻¹' S) ∂μ₀).trans_le <|
        (lintegral_mono fun z₂ ↦ hη z₁ z₂ hB).trans_eq (by
          rw [lintegral_const_mul _ (η.measurable_coe hB), Measure.bind_apply hB η.aemeasurable])
    rw [hR0, mul_zero, nonpos_iff_eq_zero] at hle; exact hle
  have hPhat_Qhat_ac : Phat ≪ Qhat :=
    hPhat_R_ac.trans (absolutelyContinuous_prod_right μ₀ hP₀Q₀.absolutelyContinuous)
  have hllr_R_Qhat : llr R Qhat =ᵐ[Phat] fun q ↦ llr P₀ Q₀ q.2 := by
    filter_upwards [hPhat_Qhat_ac.ae_le (rnDeriv_prod_right μ₀ hP₀Q₀.absolutelyContinuous)] with q h
    simp [R, Qhat, llr_def, h]
  have hllr_chain : llr Phat Qhat =ᵐ[Phat] fun q ↦ llr Phat R q + llr P₀ Q₀ q.2 := by
    filter_upwards [(TauCeti.llr_add_llr hPhat_R_ac hPhat_Qhat_ac).symm, hllr_R_Qhat] with q h1 h2
    rw [h1, Pi.add_apply, h2]
  let u : α × Ω → ℝ≥0∞ := Phat.rnDeriv R
  have hu_meas : Measurable u := Measure.measurable_rnDeriv Phat R
  have hu_int1 : ∀ᵐ w ∂P₀, ∫⁻ z, u (z, w) ∂μ₀ = 1 :=
    Measure.ae_lintegral_rnDeriv_prod_left_eq_one (Measure.snd_compProd μ₀ η) hPhat_R_ac
  have h_eval ⦃T : Set (Ω × (α × α))⦄ (hT : MeasurableSet T) :
      ∫⁻ q in T, u (q.2.1, q.1) ∂(P₀.prod (μ₀.prod μ₀)) =
        ∫⁻ z₂, ∫⁻ z₁, η z₁ {w | (w, (z₁, z₂)) ∈ T} ∂μ₀ ∂μ₀ := by
    let f : Ω × (α × α) → ℝ≥0∞ := T.indicator fun q ↦ u (q.2.1, q.1)
    have hf : Measurable f :=
      (hu_meas.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).indicator hT
    rw [← lintegral_indicator hT, MeasureTheory.lintegral_prod_symm _ hf.aemeasurable,
      MeasureTheory.lintegral_prod_symm' (μ := μ₀) (ν := μ₀) _ hf.lintegral_prod_left']
    refine lintegral_congr fun z₂ ↦ ?_; let T₂ : Set (α × Ω) := {p | (p.2, (p.1, z₂)) ∈ T}
    have hT₂ : MeasurableSet T₂ :=
      hT.preimage (measurable_snd.prodMk (measurable_fst.prodMk measurable_const))
    have hm_s : Measurable fun p : α × Ω ↦ f (p.2, (p.1, z₂)) :=
      hf.comp (measurable_snd.prodMk (measurable_fst.prodMk measurable_const))
    have hind : (fun p : α × Ω ↦ f (p.2, (p.1, z₂))) = T₂.indicator u := by
      ext ⟨z₁, w⟩; by_cases hm : (w, (z₁, z₂)) ∈ T <;> simp [f, T₂, hm]
    rw [← MeasureTheory.lintegral_prod (μ := μ₀) (ν := P₀) _ hm_s.aemeasurable, hind,
      lintegral_indicator hT₂, Measure.setLIntegral_rnDeriv hPhat_R_ac, Measure.compProd_apply hT₂]
    rfl
  have hu_prod : ∀ᵐ q : Ω × (α × α) ∂(P₀.prod (μ₀.prod μ₀)),
      u (q.2.1, q.1) ≤ c * u (q.2.2, q.1) := by
    have hf1 : Measurable fun q : Ω × (α × α) ↦ u (q.2.1, q.1) :=
      hu_meas.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)
    have hf2 : Measurable fun q : Ω × (α × α) ↦ u (q.2.2, q.1) :=
      hu_meas.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst)
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hf1 fun S hS _ ↦ ?_
    let σ : Ω × (α × α) → Ω × (α × α) := Prod.map id Prod.swap
    have hσ : MeasurePreserving σ (P₀.prod (μ₀.prod μ₀)) (P₀.prod (μ₀.prod μ₀)) :=
      (MeasurePreserving.id P₀).prod Measure.measurePreserving_swap
    have h_rhs : ∫⁻ q in S, c * u (q.2.2, q.1) ∂(P₀.prod (μ₀.prod μ₀)) =
        c * ∫⁻ z₂, ∫⁻ z₁, η z₂ {w | (w, (z₁, z₂)) ∈ S} ∂μ₀ ∂μ₀ := by
      have hind : (fun q ↦ S.indicator (fun q ↦ u (q.2.2, q.1)) (σ q)) =
          (σ ⁻¹' S).indicator (fun q ↦ u (q.2.1, q.1)) := by
        ext ⟨w, z₁, z₂⟩; by_cases hm : (w, (z₂, z₁)) ∈ S <;> simp [σ, hm]
      rw [lintegral_const_mul _ hf2, ← lintegral_indicator hS,
        ← hσ.lintegral_comp (hf2.indicator hS), hind, lintegral_indicator (hS.preimage
          hσ.measurable), h_eval (hS.preimage hσ.measurable)]; congr 1
      have hm_η : Measurable fun zz : α × α ↦ η zz.2 {w | (w, zz) ∈ S} := by
        have heq : (fun zz : α × α ↦ (η.prodMkLeft α) zz (Prod.mk zz ⁻¹' (Prod.swap ⁻¹' S))) =
            fun zz ↦ η zz.2 {w | (w, zz) ∈ S} := by
          ext ⟨z₁, z₂⟩; exact Kernel.prodMkLeft_apply' η (z₁, z₂) _
        exact heq ▸ Kernel.measurable_kernel_prodMk_left (κ := η.prodMkLeft α)
          (hS.preimage measurable_swap)
      exact (MeasureTheory.lintegral_prod _ hm_η.aemeasurable).symm.trans
        (MeasureTheory.lintegral_prod_symm' _ hm_η)
    rw [h_eval hS, h_rhs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z₂ ↦ ?_; rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun z₁ ↦ hη z₁ z₂ (hS.preimage (measurable_id.prodMk measurable_const))
  let g : α × Ω → ℝ := fun q ↦ Real.exp (t * llr P₀ Q₀ q.2) * Real.exp (t * llr Phat R q)
  have hg_eq : (fun q ↦ Real.exp (t * llr Phat Qhat q)) =ᵐ[Phat] g := by
    filter_upwards [hllr_chain] with q hq; simp only [g, hq]; rw [mul_add, Real.exp_add, mul_comm]
  have hug_int_R : Integrable (fun q ↦ (u q).toReal • g q) R :=
    (integrable_rnDeriv_smul_iff hPhat_R_ac).mpr ((integrable_congr hg_eq).mp hInt)
  have hpull (z : α) (w : Ω) : (u (z, w)).toReal • g (z, w) = Real.exp (t * llr P₀ Q₀ w) *
      ((u (z, w)).toReal * Real.exp (t * Real.log (u (z, w)).toReal)) := by
    simp only [u, g, llr_def, smul_eq_mul]; ring
  have hstep_R : ∫ q, Real.exp (t * llr Phat Qhat q) ∂Phat = ∫ w, Real.exp (t * llr P₀ Q₀ w) *
      (∫ z, (u (z, w)).toReal * Real.exp (t * Real.log (u (z, w)).toReal) ∂μ₀) ∂P₀ := by
    rw [integral_congr_ae hg_eq, ← integral_rnDeriv_smul hPhat_R_ac,
      MeasureTheory.integral_prod_symm _ hug_int_R]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only; simp_rw [hpull]; exact integral_const_mul _ _
  have h_lhs_int : Integrable (fun w ↦ Real.exp (t * llr P₀ Q₀ w) *
      (∫ z, (u (z, w)).toReal * Real.exp (t * Real.log (u (z, w)).toReal) ∂μ₀)) P₀ := by
    have h_swap_int := (Measure.measurePreserving_swap.integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).mpr hug_int_R
    refine h_swap_int.integral_prod_left.congr (Filter.Eventually.of_forall fun w ↦ ?_)
    change (∫ z, (u (z, w)).toReal • g (z, w) ∂μ₀) = _
    simp_rw [hpull]; exact integral_const_mul _ _
  rw [hstep_R, ← integral_mul_const]; refine integral_mono_ae h_lhs_int
    ((integrable_exp_mul_llr_of_isApproxIndistinguishable hP₀Q₀ t).mul_const _) ?_
  filter_upwards [hu_int1, Measure.ae_ae_of_ae_prod hu_prod] with w hw1 hw2
  exact mul_le_mul_of_nonneg_left
    (tilted_hoeffding_one_coord (hu_meas.comp (measurable_id.prodMk measurable_const)) hw1 hε
      hw2 ht) (Real.exp_pos _).le
end Helpers

private lemma adjacentDatasets_cons_left {Z : Type*} {n : ℕ} (z₁ z₂ : Z) (s : Fin n → Z) :
    AdjacentDatasets (Fin.cons z₁ s) (Fin.cons z₂ s) :=
  (adjacentDatasets_iff _ _).mpr ⟨0, fun j hj ↦ by
    cases j using Fin.cases with | zero => exact (hj rfl).elim | succ i => simp⟩

private lemma adjacentDatasets_cons_right {Z : Type*} {n : ℕ} (z : Z) {s₁ s₂ : Fin n → Z}
    (hAdj : AdjacentDatasets s₁ s₂) : AdjacentDatasets (Fin.cons z s₁) (Fin.cons z s₂) := by
  obtain ⟨i₀, hEq⟩ := (adjacentDatasets_iff _ _).mp hAdj
  refine (adjacentDatasets_iff _ _).mpr ⟨i₀.succ, fun j hj ↦ ?_⟩
  cases j using Fin.cases with
  | zero => simp | succ i => simpa using hEq i fun h ↦ hj (congrArg Fin.succ h)

variable {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y] {n : ℕ}
private noncomputable def consKernel (κ : Kernel (Fin (n + 1) → Z) Y) :
    Kernel (Z × (Fin n → Z)) Y :=
  κ.comap (fun p ↦ Fin.cons p.1 p.2) measurable_id.comp_finCons

private instance instIsMarkovKernelConsKernel (κ : Kernel (Fin (n + 1) → Z) Y) [IsMarkovKernel κ] :
    IsMarkovKernel (consKernel κ) := by unfold consKernel; infer_instance

private noncomputable def headAvgKernel (μ₀ : Measure Z) (κ : Kernel (Fin (n + 1) → Z) Y) :
    Kernel (Fin n → Z) Y := consKernel κ ∘ₖ (Kernel.const (Fin n → Z) μ₀ ×ₖ Kernel.id)

private instance instIsMarkovKernelHeadAvgKernel (μ₀ : Measure Z) [IsProbabilityMeasure μ₀]
    (κ : Kernel (Fin (n + 1) → Z) Y) [IsMarkovKernel κ] :
    IsMarkovKernel (headAvgKernel μ₀ κ) := by unfold headAvgKernel; infer_instance

private lemma headAvgKernel_apply (μ₀ : Measure Z) [IsProbabilityMeasure μ₀]
    (κ : Kernel (Fin (n + 1) → Z) Y) (s : Fin n → Z) {B : Set Y}
    (hB : MeasurableSet B) : headAvgKernel μ₀ κ s B = ∫⁻ z, κ (Fin.cons z s) B ∂μ₀ := by
  rw [headAvgKernel, Kernel.comp_apply' _ _ _ hB,
    Kernel.lintegral_prod_id ((consKernel κ).measurable_coe hB) (Kernel.const _ μ₀) s]; rfl

private noncomputable def headSliceKernel (μ' : Fin n → Measure Z)
    (κ : Kernel (Fin (n + 1) → Z) Y) : Kernel Z ((Fin n → Z) × Y) :=
  Kernel.const Z (Measure.pi μ') ⊗ₖ consKernel κ

private instance instIsMarkovKernelHeadSliceKernel (μ' : Fin n → Measure Z)
    [∀ i, IsProbabilityMeasure (μ' i)] (κ : Kernel (Fin (n + 1) → Z) Y) [IsMarkovKernel κ] :
    IsMarkovKernel (headSliceKernel μ' κ) := by unfold headSliceKernel; infer_instance

/-- Pure $(\varepsilon, 0)$-DP of $\kappa$ on $Z^n$ implies pure $(n \varepsilon,
0)$-indistinguishability between joint and product laws on $\mathrm{Measure.pi}\,\mu$. -/
theorem IsDifferentiallyPrivate.isApproxIndistinguishable_compProd_pi
    (μ : Fin n → Measure Z) [∀ i, IsProbabilityMeasure (μ i)]
    {κ : Kernel (Fin n → Z) Y} [IsMarkovKernel κ] {ε : ℝ}
    (hDP : IsDifferentiallyPrivate (fun s ↦ κ s) ε 0) :
    IsApproxIndistinguishable (n * ε) 0 (Measure.pi μ ⊗ₘ κ)
      ((Measure.pi μ).prod (κ ∘ₘ Measure.pi μ)) := by
  have hall := fun s s' : Fin n → Z ↦ hDP.isApproxIndistinguishable_all_zero s s'
  have hconst (s : Fin n → Z) :
      IsApproxIndistinguishable (n * ε) 0 (κ s) (Kernel.const (Fin n → Z) (κ ∘ₘ Measure.pi μ) s) :=
    by rw [Kernel.const_apply]; exact isApproxIndistinguishable_comp_of_forall hall s
  simpa [Measure.compProd_const] using
    isApproxIndistinguishable_compProd_of_forall (Measure.pi μ) hconst

/-- Sub-Gaussian MGF bound for the privacy-loss log-likelihood ratio of a pure
$\varepsilon$-differentially private Markov kernel on $\mathrm{Measure.pi}\,\mu$. -/
theorem IsDifferentiallyPrivate.integral_exp_mul_llr_compProd_pi_le
    (μ : Fin n → Measure Z) [∀ i, IsProbabilityMeasure (μ i)]
    {κ : Kernel (Fin n → Z) Y} [IsMarkovKernel κ] {ε : ℝ} (hε : 0 ≤ ε)
    (hDP : IsDifferentiallyPrivate (fun s ↦ κ s) ε 0) {t : ℝ} (ht : 0 ≤ t) :
    ∫ p, Real.exp (t * llr (Measure.pi μ ⊗ₘ κ) ((Measure.pi μ).prod (κ ∘ₘ Measure.pi μ)) p)
      ∂(Measure.pi μ ⊗ₘ κ) ≤ Real.exp ((n : ℝ) * (t * ε ^ 2 / 8 + t ^ 2 * ε ^ 2 / 8)) := by
  induction n with
  | zero =>
    set Q := (Measure.pi μ).prod (κ ∘ₘ Measure.pi μ)
    rw [(hasApproxMaxInfo_zero_zero_iff (μ := Measure.pi μ) (κ := κ)).mp
      (hasApproxMaxInfo_subsingleton (Measure.pi μ) κ le_rfl)]
    have hae0 : (fun p ↦ Real.exp (t * llr Q Q p)) =ᵐ[Q] fun _ ↦ (1 : ℝ) := by
      filter_upwards [llr_self Q] with p hp using by simp [hp]
    rw [integral_congr_ae hae0]; simp
  | succ n ih =>
    let μ₀ : Measure Z := μ 0; let μ' : Fin n → Measure Z := fun i ↦ μ i.succ
    let e : (Fin (n + 1) → Z) ≃ᵐ Z × (Fin n → Z) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Z) 0
    have he : MeasurePreserving e (Measure.pi μ) (μ₀.prod (Measure.pi μ')) :=
      measurePreserving_piFinSuccAbove μ 0
    let eProd : ((Fin (n + 1) → Z) × Y) ≃ᵐ Z × ((Fin n → Z) × Y) :=
      (e.prodCongr (MeasurableEquiv.refl Y)).trans MeasurableEquiv.prodAssoc
    let κ' := headAvgKernel μ₀ κ; let η := headSliceKernel μ' κ
    have hDP' : IsDifferentiallyPrivate (fun s ↦ κ' s) ε 0 := by
      rw [isDifferentiallyPrivate_iff]; intro s₁ s₂ hAdj
      have hside {a₁ a₂ : Fin n → Z} (ha : AdjacentDatasets a₁ a₂) ⦃B : Set Y⦄
          (hB : MeasurableSet B) : (κ' a₁) B ≤ ENNReal.ofReal (Real.exp ε) * (κ' a₂) B := by
        have hmz : Measurable fun z : Z ↦ κ (Fin.cons z a₂) B :=
          ((consKernel κ).measurable_coe hB).comp (measurable_id.prodMk measurable_const)
        rw [headAvgKernel_apply μ₀ κ a₁ hB, headAvgKernel_apply μ₀ κ a₂ hB,
          ← lintegral_const_mul _ hmz]
        exact lintegral_mono fun z ↦ by
          simpa [smul_apply, smul_eq_mul] using ((isDifferentiallyPrivate_iff _ _ _).mp hDP _ _
            (adjacentDatasets_cons_right z ha)).le_smul B
      exact isApproxIndistinguishable_zero_of_forall_le (hside hAdj) (hside hAdj.symm)
    have hP₁_map : (Measure.pi μ ⊗ₘ κ).map eProd = μ₀ ⊗ₘ η := by
      ext S hS; have hpre := eProd.measurable hS
      have hm : Measurable fun p : Z × (Fin n → Z) ↦
          κ (e.symm p) (Prod.mk (e.symm p) ⁻¹' (eProd ⁻¹' S)) :=
        (Kernel.measurable_kernel_prodMk_left hpre).comp e.symm.measurable
      rw [Measure.map_apply eProd.measurable hS, Measure.compProd_apply hpre, ← he.symm.map_eq,
        lintegral_map (Kernel.measurable_kernel_prodMk_left hpre) e.symm.measurable,
        MeasureTheory.lintegral_prod _ hm.aemeasurable, Measure.compProd_apply hS]
      refine lintegral_congr fun z ↦ ?_; dsimp only [η]
      rw [headSliceKernel, Kernel.compProd_apply (measurable_prodMk_left hS), Kernel.const_apply]
      refine lintegral_congr fun s ↦ ?_
      have hpt (y : Y) : eProd (e.symm (z, s), y) = (z, s, y) := by
        change ((e (e.symm (z, s))).1, (e (e.symm (z, s))).2, y) = (z, s, y)
        rw [e.apply_symm_apply]
      have hset : Prod.mk (e.symm (z, s)) ⁻¹' (eProd ⁻¹' S) = Prod.mk s ⁻¹' (Prod.mk z ⁻¹' S) := by
        ext y; change eProd (e.symm (z, s), y) ∈ S ↔ (z, s, y) ∈ S; rw [hpt]
      rw [hset, MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]; rfl
    have hη_comp : η ∘ₘ μ₀ = Measure.pi μ' ⊗ₘ κ' := by
      ext E hE; rw [Measure.bind_apply hE η.aemeasurable, Measure.compProd_apply hE]
      simp_rw [η, headSliceKernel, Kernel.compProd_apply hE, Kernel.const_apply,
        κ', headAvgKernel_apply μ₀ κ _ (measurable_prodMk_left hE)]
      have hm : Measurable fun p : Z × (Fin n → Z) ↦ consKernel κ p (Prod.mk p.2 ⁻¹' E) :=
        Kernel.measurable_kernel_prodMk_left (κ := consKernel κ)
          (hE.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      rw [← MeasureTheory.lintegral_prod (μ := μ₀) (ν := Measure.pi μ') _ hm.aemeasurable,
        MeasureTheory.lintegral_prod_symm' (μ := μ₀) (ν := Measure.pi μ') _ hm]; rfl
    have hMarg : κ' ∘ₘ Measure.pi μ' = κ ∘ₘ Measure.pi μ := by
      rw [← Measure.snd_compProd (Measure.pi μ') κ', ← hη_comp, ← Measure.snd_compProd μ₀ η,
        ← hP₁_map, Measure.snd, Measure.snd, Measure.map_map measurable_snd measurable_snd,
        Measure.map_map (measurable_snd.comp measurable_snd) eProd.measurable]
      exact Measure.snd_compProd _ _
    set P₁ := Measure.pi μ ⊗ₘ κ; set Q₁ := (Measure.pi μ).prod (κ ∘ₘ Measure.pi μ)
    set Q₀ := (Measure.pi μ').prod (κ' ∘ₘ Measure.pi μ')
    have hQ₁_map : Q₁.map eProd = μ₀.prod Q₀ := by
      have hmp := (measurePreserving_prodAssoc μ₀ (Measure.pi μ') (κ ∘ₘ Measure.pi μ)).comp
        (he.prod (MeasurePreserving.id (κ ∘ₘ Measure.pi μ)))
      have hfun : (⇑MeasurableEquiv.prodAssoc ∘ Prod.map (⇑e) id) = ⇑eProd := rfl
      simpa [hfun, Q₁, Q₀, hMarg] using hmp.map_eq
    have hP₁_Q₁_ind := hDP.isApproxIndistinguishable_compProd_pi μ
    have hint_map : ∫ p, Real.exp (t * llr P₁ Q₁ p) ∂P₁ =
        ∫ q, Real.exp (t * llr (μ₀ ⊗ₘ η) (μ₀.prod Q₀) q) ∂(μ₀ ⊗ₘ η) := by
      symm; have hrn := eProd.measurableEmbedding.rnDeriv_map P₁ Q₁
      rw [← hP₁_map, ← hQ₁_map, integral_map eProd.measurable.aemeasurable
        ((measurable_llr _ _).const_mul t).exp.aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [hP₁_Q₁_ind.absolutelyContinuous.ae_le hrn] with p hp
      simp [llr_def, hp]
    have hη_dp (z₁ z₂ : Z) ⦃B : Set ((Fin n → Z) × Y)⦄ (hB : MeasurableSet B) :
        η z₁ B ≤ ENNReal.ofReal (Real.exp ε) * η z₂ B := by
      dsimp only [η]; rw [headSliceKernel, Kernel.compProd_apply hB, Kernel.compProd_apply hB,
        Kernel.const_apply, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono fun s ↦ by
        simpa [consKernel, smul_apply, smul_eq_mul] using ((isDifferentiallyPrivate_iff _ _ _).mp
          hDP _ _ (adjacentDatasets_cons_left z₁ z₂ s)).le_smul (Prod.mk s ⁻¹' B)
    have hP₀_Q₀_ind : IsApproxIndistinguishable (n * ε) 0 (η ∘ₘ μ₀) Q₀ := by
      rw [hη_comp]; exact hDP'.isApproxIndistinguishable_compProd_pi μ'
    have hInd_hat : IsApproxIndistinguishable ((n + 1 : ℕ) * ε) 0 (μ₀ ⊗ₘ η) (μ₀.prod Q₀) := by
      rw [← hP₁_map, ← hQ₁_map]; exact hP₁_Q₁_ind.map eProd.measurable
    rw [hint_map]; refine (compProd_llr_mgf_step μ₀ η Q₀ hε ht hη_dp hP₀_Q₀_ind
      (integrable_exp_mul_llr_of_isApproxIndistinguishable hInd_hat t)).trans ?_
    rw [hη_comp]; refine (mul_le_mul_of_nonneg_right (ih μ' hDP') (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]; congr 1; push_cast; ring

section Concentration
variable (μ : Fin n → Measure Z) [∀ i, IsProbabilityMeasure (μ i)]
  {κ : Kernel (Fin n → Z) Y} [IsMarkovKernel κ] {ε β : ℝ}

/-- Sharp Hoeffding approximate max-information bound for pure $\varepsilon$-DP ($0 < \beta \le
1$). -/
theorem IsDifferentiallyPrivate.hasApproxMaxInfo_pi_sharp (hε : 0 ≤ ε)
    (hDP : IsDifferentiallyPrivate (fun s ↦ κ s) ε 0) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    HasApproxMaxInfo (Measure.pi μ) κ β
      ((n : ℝ) / 8 * ε ^ 2 + ε * Real.sqrt ((n : ℝ) * Real.log (1 / β) / 2)) := by
  set k := (n : ℝ) / 8 * ε ^ 2 + ε * Real.sqrt ((n : ℝ) * Real.log (1 / β) / 2)
  have hlog_nonneg : 0 ≤ Real.log (1 / β) := Real.log_nonneg ((one_le_div hβ0).mpr hβ1)
  have hk_nonneg : 0 ≤ k := by positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact (hasApproxMaxInfo_subsingleton (Measure.pi μ) κ hβ0.le).mono le_rfl hk_nonneg
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · have hPQ_ind := hDP.isApproxIndistinguishable_compProd_pi μ; simp only [mul_zero] at hPQ_ind
    exact ((hasApproxMaxInfo_zero_zero_iff (μ := Measure.pi μ) (κ := κ)).mpr
      hPQ_ind.eq_of_zero_zero).mono hβ0.le hk_nonneg
  rcases eq_or_lt_of_le hβ1 with rfl | hβ_lt1
  · exact (hasApproxMaxInfo_of_measureReal_univ_le (μ := Measure.pi μ) (κ := κ) (β := 1)
      (by simp)).mono le_rfl hk_nonneg
  set P := Measure.pi μ ⊗ₘ κ; set Q := (Measure.pi μ).prod (κ ∘ₘ Measure.pi μ)
  have hPQ_ind := hDP.isApproxIndistinguishable_compProd_pi μ
  refine hasApproxMaxInfo_of_measureReal_llr_gt_le hPQ_ind.absolutelyContinuous ?_
  have hn_real : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hlog_pos : 0 < Real.log (1 / β) := Real.log_pos ((lt_div_iff₀ hβ0).mpr (by linarith))
  set s := Real.sqrt ((n : ℝ) * Real.log (1 / β) / 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = (n : ℝ) * Real.log (1 / β) / 2 := Real.sq_sqrt (by positivity)
  let lam : ℝ := 4 * (ε * s) / ((n : ℝ) * ε ^ 2); have hlam_pos : 0 < lam := by positivity
  have hsub : {p | k < llr P Q p} ⊆ {p | Real.exp (lam * k) ≤ Real.exp (lam * llr P Q p)} :=
    fun _ hp ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hp) hlam_pos.le)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    (integrable_exp_mul_llr_of_isApproxIndistinguishable hPQ_ind lam) (Real.exp (lam * k))
  have hprod_le : Real.exp (lam * k) * P.real {p | k < llr P Q p} ≤
      Real.exp ((n : ℝ) * (lam * ε ^ 2 / 8 + lam ^ 2 * ε ^ 2 / 8)) :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
      (hmarkov.trans (hDP.integral_exp_mul_llr_compProd_pi_le μ hε hlam_pos.le))
  have hexp_rhs : Real.exp ((n : ℝ) * (lam * ε ^ 2 / 8 + lam ^ 2 * ε ^ 2 / 8)) =
      Real.exp (lam * k) * β := by
    have hpoly : (n : ℝ) * (lam * ε ^ 2 / 8 + lam ^ 2 * ε ^ 2 / 8) - lam * k =
        -2 * s ^ 2 / (n : ℝ) := by dsimp only [lam, k]; field_simp [hn_real.ne', hε_pos.ne']; ring
    have h1 : -2 * s ^ 2 / (n : ℝ) = Real.log β := by
      rw [hs_sq, show -2 * ((n : ℝ) * Real.log (1 / β) / 2) / (n : ℝ) = -Real.log (1 / β) by
        field_simp [hn_real.ne'], one_div, Real.log_inv, neg_neg]
    rw [show (n : ℝ) * (lam * ε ^ 2 / 8 + lam ^ 2 * ε ^ 2 / 8) = lam * k + Real.log β by linarith,
      Real.exp_add, Real.exp_log hβ0]
  exact le_of_mul_le_mul_left (hprod_le.trans_eq hexp_rhs) (Real.exp_pos _)

/-- Sharp Hoeffding upper bound on `approxMaxInfo` for pure $\varepsilon$-DP ($0 < \beta \le 1$). -/
theorem IsDifferentiallyPrivate.approxMaxInfo_pi_le_sharp (hε : 0 ≤ ε)
    (hDP : IsDifferentiallyPrivate (fun s ↦ κ s) ε 0) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    approxMaxInfo (Measure.pi μ) κ β ≤
      (n : ℝ) / 8 * ε ^ 2 + ε * Real.sqrt ((n : ℝ) * Real.log (1 / β) / 2) := by
  have hlog : 0 ≤ Real.log (1 / β) := Real.log_nonneg ((one_le_div hβ0).mpr hβ1)
  exact approxMaxInfo_le_of_hasApproxMaxInfo (by positivity)
    (hDP.hasApproxMaxInfo_pi_sharp μ hε hβ0 hβ1)

/-- Dwork--Feldman--Hardt--Pitassi--Reingold--Roth (2015) bound ($0 < \beta \le 2$). -/
theorem IsDifferentiallyPrivate.hasApproxMaxInfo_pi (hε : 0 ≤ ε)
    (hDP : IsDifferentiallyPrivate (fun s ↦ κ s) ε 0) (hβ0 : 0 < β) (hβ2 : β ≤ 2) :
    HasApproxMaxInfo (Measure.pi μ) κ β
      ((n : ℝ) / 2 * ε ^ 2 + ε * Real.sqrt ((n : ℝ) * Real.log (2 / β) / 2)) := by
  by_cases hβ1 : β ≤ 1
  · refine (hDP.hasApproxMaxInfo_pi_sharp μ hε hβ0 hβ1).mono le_rfl ?_
    have h1 : (n : ℝ) / 8 * ε ^ 2 ≤ (n : ℝ) / 2 * ε ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg ε]
    have hlog : Real.log (1 / β) ≤ Real.log (2 / β) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) hβ0.le)
    exact add_le_add h1 (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt <|
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n))
        (by positivity)) hε)
  · push Not at hβ1; have hlog2 : 0 ≤ Real.log (2 / β) := Real.log_nonneg ((one_le_div hβ0).mpr hβ2)
    exact (hasApproxMaxInfo_of_measureReal_univ_le (μ := Measure.pi μ) (κ := κ) (β := 1)
      (by simp)).mono hβ1.le (by positivity)

/-- Classical upper bound on `approxMaxInfo` ($0 < \beta \le 2$). -/
theorem IsDifferentiallyPrivate.approxMaxInfo_pi_le (hε : 0 ≤ ε)
    (hDP : IsDifferentiallyPrivate (fun s ↦ κ s) ε 0) (hβ0 : 0 < β) (hβ2 : β ≤ 2) :
    approxMaxInfo (Measure.pi μ) κ β ≤
      (n : ℝ) / 2 * ε ^ 2 + ε * Real.sqrt ((n : ℝ) * Real.log (2 / β) / 2) := by
  have hlog2 : 0 ≤ Real.log (2 / β) := Real.log_nonneg ((one_le_div hβ0).mpr hβ2)
  exact approxMaxInfo_le_of_hasApproxMaxInfo (by positivity) (hDP.hasApproxMaxInfo_pi μ hε hβ0 hβ2)
end Concentration

section IID
variable (μ₀ : Measure Z) [IsProbabilityMeasure μ₀]
  {κ : Kernel (Fin n → Z) Y} [IsMarkovKernel κ] {ε β : ℝ}

/-- Specialization of `hasApproxMaxInfo_pi_sharp` to i.i.d. `Measure.pi (fun _ : Fin n ↦ μ₀)`. -/
theorem IsDifferentiallyPrivate.hasApproxMaxInfo_pi_const_sharp (hε : 0 ≤ ε)
    (hDP : IsDifferentiallyPrivate (fun s ↦ κ s) ε 0) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    HasApproxMaxInfo (Measure.pi fun _ : Fin n ↦ μ₀) κ β
      ((n : ℝ) / 8 * ε ^ 2 + ε * Real.sqrt ((n : ℝ) * Real.log (1 / β) / 2)) := by
  exact hDP.hasApproxMaxInfo_pi_sharp (fun _ ↦ μ₀) hε hβ0 hβ1

/-- Specialization of `hasApproxMaxInfo_pi` to i.i.d. `Measure.pi (fun _ : Fin n ↦ μ₀)`. -/
theorem IsDifferentiallyPrivate.hasApproxMaxInfo_pi_const (hε : 0 ≤ ε)
    (hDP : IsDifferentiallyPrivate (fun s ↦ κ s) ε 0) (hβ0 : 0 < β) (hβ2 : β ≤ 2) :
    HasApproxMaxInfo (Measure.pi fun _ : Fin n ↦ μ₀) κ β
      ((n : ℝ) / 2 * ε ^ 2 + ε * Real.sqrt ((n : ℝ) * Real.log (2 / β) / 2)) := by
  exact hDP.hasApproxMaxInfo_pi (fun _ ↦ μ₀) hε hβ0 hβ2

/-- Specialization of `approxMaxInfo_pi_le` to i.i.d. `Measure.pi (fun _ : Fin n ↦ μ₀)`. -/
theorem IsDifferentiallyPrivate.approxMaxInfo_pi_const_le (hε : 0 ≤ ε)
    (hDP : IsDifferentiallyPrivate (fun s ↦ κ s) ε 0) (hβ0 : 0 < β) (hβ2 : β ≤ 2) :
    approxMaxInfo (Measure.pi fun _ : Fin n ↦ μ₀) κ β ≤
      (n : ℝ) / 2 * ε ^ 2 + ε * Real.sqrt ((n : ℝ) * Real.log (2 / β) / 2) := by
  exact hDP.approxMaxInfo_pi_le (fun _ ↦ μ₀) hε hβ0 hβ2
end IID
end ProductDP

/-! ### Randomized-response Markov kernel witness and $(0, 0)$ sharpness -/

section Witnesses
variable (n : ℕ) [NeZero n]

/-- Measure-theoretic binary randomized-response Markov kernel on `Fin n → Bool` ($n \ge 1$). -/
noncomputable def boolRandomizedResponseKernel (ε : ℝ) : Kernel (Fin n → Bool) Bool where
  toFun := (isDiscreteMarkovKernel_bernoulliRandomizedResponse (n := n) true ε).toMeasure
  measurable' := measurable_of_finite _

/-- Unfolding formula for `InformationTheory.boolRandomizedResponseKernel`. -/
lemma boolRandomizedResponseKernel_def (ε : ℝ) :
    (boolRandomizedResponseKernel n ε : (Fin n → Bool) → Measure Bool) =
      (isDiscreteMarkovKernel_bernoulliRandomizedResponse (n := n) true ε).toMeasure := by rfl

/-- Evaluation formula for `InformationTheory.boolRandomizedResponseKernel`. -/
@[simp, grind =] lemma boolRandomizedResponseKernel_apply (ε : ℝ) (s : Fin n → Bool) :
    boolRandomizedResponseKernel n ε s =
      (isDiscreteMarkovKernel_bernoulliRandomizedResponse (n := n) true ε).toMeasure s := by rfl

/-- `boolRandomizedResponseKernel n ε` is a Markov kernel for every $\varepsilon \in \mathbb{R}$. -/
instance instIsMarkovKernelBoolRandomizedResponseKernel (ε : ℝ) :
    IsMarkovKernel (boolRandomizedResponseKernel n ε) := by
  refine ⟨fun s ↦ ?_⟩; rw [boolRandomizedResponseKernel_apply]; infer_instance

/-- Pure $(\varepsilon, 0)$-DP of `boolRandomizedResponseKernel n ε` for $\varepsilon \ge 0$. -/
theorem isDifferentiallyPrivate_boolRandomizedResponseKernel {ε : ℝ} (hε : 0 ≤ ε) :
    IsDifferentiallyPrivate (fun s ↦ boolRandomizedResponseKernel n ε s) ε 0 := by
  simpa [boolRandomizedResponseKernel_def] using
    (isPureDP_bernoulliRandomizedResponse (n := n) true hε).isDifferentiallyPrivate_toMeasure
      (isDiscreteMarkovKernel_bernoulliRandomizedResponse (n := n) true ε)

/-- Positive witness: `boolRandomizedResponseKernel n ε` satisfies the sharp Hoeffding bound. -/
theorem hasApproxMaxInfo_boolRandomizedResponseKernel (μ₀ : Measure Bool) [IsProbabilityMeasure μ₀]
    {ε β : ℝ} (hε : 0 ≤ ε) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    HasApproxMaxInfo (Measure.pi fun _ : Fin n ↦ μ₀) (boolRandomizedResponseKernel n ε) β
      ((n : ℝ) / 8 * ε ^ 2 + ε * Real.sqrt ((n : ℝ) * Real.log (1 / β) / 2)) := by
  exact (isDifferentiallyPrivate_boolRandomizedResponseKernel n hε).hasApproxMaxInfo_pi_const_sharp
    μ₀ hε hβ0 hβ1

/-- Sharpness counterexample: for $\varepsilon > 0$ and full-support $\mu_0$,
`boolRandomizedResponseKernel n ε` cannot satisfy $(0, 0)$-approximate max-information. -/
theorem not_hasApproxMaxInfo_boolRandomizedResponseKernel_zero_zero (μ₀ : Measure Bool)
    [IsProbabilityMeasure μ₀] (ht : 0 < μ₀.real {true}) (hf : 0 < μ₀.real {false}) {ε : ℝ}
    (hε : 0 < ε) :
    ¬ HasApproxMaxInfo (Measure.pi fun _ : Fin n ↦ μ₀) (boolRandomizedResponseKernel n ε) 0 0 := by
  intro hZero; set μ : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ μ₀
  set κ : Kernel (Fin n → Bool) Bool := boolRandomizedResponseKernel n ε
  have hEq := (hasApproxMaxInfo_zero_zero_iff (μ := μ) (κ := κ)).mp hZero
  have hcond (b : Bool) (hb : 0 < μ₀.real {b}) :
      (κ (fun _ ↦ b)).real {true} = (κ ∘ₘ μ).real {true} := by
    let s : Fin n → Bool := fun _ ↦ b; have hs : 0 < μ.real {s} := by
      dsimp only [μ]; rw [← sampleMeasure_def μ₀ n, sampleMeasure_real_singleton]
      exact Finset.prod_pos fun _ _ ↦ hb
    have hE := congrArg (fun M : Measure ((Fin n → Bool) × Bool) ↦ M.real ({s} ×ˢ {true})) hEq
    simp only [measureReal_def] at hE
    rw [Measure.compProd_apply_prod (MeasurableSet.singleton s) (MeasurableSet.singleton true),
      lintegral_singleton, Measure.prod_prod, ENNReal.toReal_mul, ENNReal.toReal_mul,
      mul_comm ((κ s) {true}).toReal] at hE; exact mul_left_cancel₀ hs.ne' hE
  have hM := isDiscreteMarkovKernel_bernoulliRandomizedResponse (n := n) true ε
  have h1 := hcond true ht; have h2 := hcond false hf
  rw [boolRandomizedResponseKernel_apply, hM.measureReal_toMeasure_singleton,
    bernoulliRandomizedResponse_const_true true ε] at h1
  rw [boolRandomizedResponseKernel_apply, hM.measureReal_toMeasure_singleton,
    bernoulliRandomizedResponse_of_not_iff ε (by simp)] at h2
  have hden : 0 < 1 + Real.exp ε := by linarith [Real.exp_pos ε]
  have hmul := congrArg (· * (1 + Real.exp ε)) (h1.trans h2.symm)
  rw [div_mul_cancel₀ _ hden.ne', div_mul_cancel₀ _ hden.ne'] at hmul
  linarith [Real.one_lt_exp_iff.mpr hε]

/-- Non-vacuity and sharpness witness on `Fin n → Bool` ($n \ge 1$, $\varepsilon > 0$). -/
theorem exists_boolRandomizedResponseKernel_maxInfo_witness {ε β : ℝ} (hε : 0 < ε) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) : ∃ μ₀ : Measure Bool, IsProbabilityMeasure μ₀ ∧
      HasApproxMaxInfo (Measure.pi fun _ : Fin n ↦ μ₀) (boolRandomizedResponseKernel n ε) β
        ((n : ℝ) / 8 * ε ^ 2 + ε * Real.sqrt ((n : ℝ) * Real.log (1 / β) / 2)) ∧
      ¬ HasApproxMaxInfo (Measure.pi fun _ : Fin n ↦ μ₀) (boolRandomizedResponseKernel n ε) 0 0 :=
  by
  have hprob : IsProbDist (fun _ : Bool ↦ (1 / 2 : ℝ)) :=
    isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp⟩
  let μ₀ : Measure Bool := hprob.toPMF.toMeasure
  have ht : 0 < μ₀.real {true} := by rw [hprob.measureReal_toMeasure_toPMF_singleton]; norm_num
  have hf : 0 < μ₀.real {false} := by rw [hprob.measureReal_toMeasure_toPMF_singleton]; norm_num
  exact ⟨μ₀, inferInstance, hasApproxMaxInfo_boolRandomizedResponseKernel n μ₀ hε.le hβ0 hβ1,
    not_hasApproxMaxInfo_boolRandomizedResponseKernel_zero_zero n μ₀ ht hf hε⟩
end Witnesses

end InformationTheory
