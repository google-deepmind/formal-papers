module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Analysis.FractionalSobolev.SmoothOpenSet
public import PaperLib.Analysis.FractionalSobolev.SchrodingerRunge
public import Mathlib.Analysis.Normed.Operator.NormedSpace

import PaperLib.Analysis.FractionalSobolev.SpectralLaplacian
import PaperLib.Analysis.FractionalSobolev.UniqueContinuation
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-!
# Quantitative Fractional Logarithmic Stability, Perturbed Dual Estimates, and Sharpness

For a nontrivial finite-dimensional real inner product space `E` and fractional order `0 < s < 1`,
this module formalizes the Rüland–Salo (2020) and Grubb (2015) quantitative logarithmic stability
estimate for the exterior fractional Dirichlet problem on smooth bounded open sets `Ω ⊆ E` from
exterior fractional Laplacian measurements on nonempty open sets `W ⊆ (closure Ω)ᶜ`, derives the
ergonomic unperturbed and bounded-`L²`-perturbed dual stability corollaries, and proves four
unconditional theorems under standard Lean axioms covering the qualitative UCP base case,
strict positivity of the exterior measurement norm, and sharpness counterexamples for `W = ∅` and
the `η < 1` / `E₀`-rescaling threshold.

## Main declarations

* `PaperLib.FractionalSobolev.rulandSalo_unperturbed_log_stability`:
  canonical missing-pillar `megatheorem` stating the Rüland–Salo (2020) & Grubb (2015) quantitative
  logarithmic stability estimate for weak solutions `w ∈ tildeSubmodule E s Ω` of `(-Δ)^s w = f` in
  `Ω` (`f ∈ L²(Ω)`).
* `PaperLib.FractionalSobolev.IsUnperturbedLogStabilityPair`,
  `PaperLib.FractionalSobolev.unperturbedLogConst`,
  `PaperLib.FractionalSobolev.unperturbedLogExp`,
  `PaperLib.FractionalSobolev.unperturbedLogConst_pos`,
  `PaperLib.FractionalSobolev.unperturbedLogExp_pos`,
  `PaperLib.FractionalSobolev.unperturbedLogExp_lt_one`:
  standard-Lean-axiom specification predicate and constant/exponent accessors with positivity and
  upper-bound lemmas.
* `PaperLib.FractionalSobolev.norm_le_unperturbed_log_stability`,
  `PaperLib.FractionalSobolev.norm_dual_le_perturbed_log_stability`:
  ergonomic `@[megatheorem_corollary]` unperturbed and perturbed logarithmic stability theorems
  (including the unscaled `|Real.log η| ^ (-σ)` bound when `η < 1`).
* `PaperLib.FractionalSobolev.eq_zero_of_fracDirichletForm_tilde_eq_zero`,
  `PaperLib.FractionalSobolev.fracDirichletForm_tilde_norm_pos_of_ne_zero`,
  `PaperLib.FractionalSobolev.not_exists_unperturbed_log_stability_empty`,
  `PaperLib.FractionalSobolev.exists_perturbed_solution_eta_eq_one`:
  unmarked theorems proved strictly under standard Lean axioms establishing the qualitative
  `η = 0` base case, strict positivity of `‖(-Δ)^s w‖_{(H̃^s(W))*}` for `w ≠ 0`, failure of
  logarithmic stability when `W = ∅`, and witnessing the `η = 1` (`Real.log η = 0`) singularity.

## References

* Giovanni Covi, *Uniqueness for the fractional Calderón problem with quasilocal perturbations*,
  arXiv:2110.11063 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TauCeti.RealFracSobolev TopologicalSpace
open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open scoped ENNReal InnerProductSpace NNReal Real Topology

namespace PaperLib.FractionalSobolev

section UnperturbedPillarAndCorollaries

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Rüland–Salo Quantitative Fractional Logarithmic Stability** (Rüland and Salo, *Nonlinear
Analysis* **193** (2020), 111529, Propositions 5.3–5.4, Theorem 5.5, and Lemmas 4.2, 4.4, 6.2;
combined with Vishik–Eskin `μ`-transmission domain regularity from Grubb, *Advances in Mathematics*
**268** (2015), 478–528): for `0 < s < 1`, a nonempty bounded smooth open domain `Ω ⊆ E`, and a
nonempty open exterior observation set `W ⊆ (closure Ω)ᶜ`, there exist geometric constants `C > 0`
and `0 < σ < 1` (depending only on `E, s, Ω, W`) such that every nonzero weak solution
`w ∈ tildeSubmodule E s Ω` of `(-Δ)^s w = f` in `Ω` (`f ∈ L²(Ω)`) with `‖f‖ ≤ E₀` and
`e * ‖(fracDirichletFormCLM E s w).comp (tildeSubmodule E s W).subtypeL‖ ≤ E₀` satisfies the bound
`‖w‖ ≤ C * E₀ * (log (E₀ / η)) ^ (-σ)` with
`η = ‖(fracDirichletFormCLM E s w).comp (tildeSubmodule E s W).subtypeL‖`.

Justification: published peer-reviewed theorem (`Nonlinear Analysis` **193** (2020), 111529;
`Adv. Math.` **268** (2015), 478–528) requiring `> 5,000` LOC of absent Caffarelli–Silvestre bulk
and boundary three-balls Carleman propagation-of-smallness machinery and Vishik–Eskin
`μ`-transmission pseudodifferential boundary regularity on smooth domains. -/
megatheorem rulandSalo_unperturbed_log_stability [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω W : Set E}
    (hΩ_smooth : IsSmoothOpenSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty)
    (hW_open : IsOpen W) (hW_ne : W.Nonempty) (hW_ext : W ⊆ (closure Ω)ᶜ) :
    ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧ σ < 1 ∧
      ∀ (w : RealFracSobolev E s) (f : Lp ℝ 2 (volume.restrict Ω)) (E₀ : ℝ),
        w ∈ tildeSubmodule E s Ω →
        (∀ φ ∈ tildeSubmodule E s Ω,
          w.fracDirichletForm φ = ∫ x in Ω, f x * φ.toLp x ∂volume) →
        w ≠ 0 →
        ‖f‖ ≤ E₀ →
        Real.exp 1 * ‖(fracDirichletFormCLM E s w).comp
          (tildeSubmodule E s W).subtypeL‖ ≤ E₀ →
        ‖w‖ ≤ C * E₀ *
          (Real.log (E₀ / ‖(fracDirichletFormCLM E s w).comp
            (tildeSubmodule E s W).subtypeL‖)) ^ (-σ)

variable (E) in
/-- Specification predicate stating that `(C, σ)` is a valid unperturbed logarithmic stability pair
for `(-Δ)^s` on `(Ω, W)`: `0 < C`, `0 < σ < 1`, and every nonzero weak solution
`w ∈ tildeSubmodule E s Ω` of `(-Δ)^s w = f` in `Ω` (`f ∈ L²(Ω)`) with `‖f‖ ≤ E₀` and
`e * ‖(fracDirichletFormCLM E s w).comp (tildeSubmodule E s W).subtypeL‖ ≤ E₀` obeys
`‖w‖ ≤ C * E₀ * (Real.log (E₀ / η)) ^ (-σ)`. -/
def IsUnperturbedLogStabilityPair (s : ℝ) (Ω W : Set E) (C σ : ℝ) : Prop :=
  0 < C ∧ 0 < σ ∧ σ < 1 ∧
    ∀ (w : RealFracSobolev E s) (f : Lp ℝ 2 (volume.restrict Ω)) (E₀ : ℝ),
      w ∈ tildeSubmodule E s Ω →
      (∀ φ ∈ tildeSubmodule E s Ω,
        w.fracDirichletForm φ = ∫ x in Ω, f x * φ.toLp x ∂volume) →
      w ≠ 0 →
      ‖f‖ ≤ E₀ →
      Real.exp 1 * ‖(fracDirichletFormCLM E s w).comp
        (tildeSubmodule E s W).subtypeL‖ ≤ E₀ →
      ‖w‖ ≤ C * E₀ *
        (Real.log (E₀ / ‖(fracDirichletFormCLM E s w).comp
          (tildeSubmodule E s W).subtypeL‖)) ^ (-σ)

variable (E) in
/-- Selected positive constant `C > 0` satisfying `IsUnperturbedLogStabilityPair E s Ω W C σ`
whenever such a pair exists (and `1` otherwise), defined purely in standard Lean axioms. -/
def unperturbedLogConst (s : ℝ) (Ω W : Set E) : ℝ := by
  classical
  exact if h : ∃ p : ℝ × ℝ, IsUnperturbedLogStabilityPair E s Ω W p.1 p.2 then h.choose.1 else 1

variable (E) in
/-- Selected logarithmic stability exponent `σ ∈ (0, 1)` satisfying
`IsUnperturbedLogStabilityPair E s Ω W C σ` whenever such a pair exists (and `1 / 2` otherwise),
defined purely in standard Lean axioms. -/
def unperturbedLogExp (s : ℝ) (Ω W : Set E) : ℝ := by
  classical
  exact if h : ∃ p : ℝ × ℝ, IsUnperturbedLogStabilityPair E s Ω W p.1 p.2 then h.choose.2 else 1 / 2

/-- Strict positivity `0 < unperturbedLogConst E s Ω W` for all parameters `s, Ω, W`. -/
theorem unperturbedLogConst_pos (s : ℝ) (Ω W : Set E) :
    0 < unperturbedLogConst E s Ω W := by
  classical
  unfold unperturbedLogConst
  split_ifs with h
  · exact h.choose_spec.1
  · exact zero_lt_one

/-- Strict positivity `0 < unperturbedLogExp E s Ω W` for all parameters `s, Ω, W`. -/
theorem unperturbedLogExp_pos (s : ℝ) (Ω W : Set E) :
    0 < unperturbedLogExp E s Ω W := by
  classical
  unfold unperturbedLogExp
  split_ifs with h
  · exact h.choose_spec.2.1
  · norm_num

/-- Upper bound `unperturbedLogExp E s Ω W < 1` for all parameters `s, Ω, W`. -/
theorem unperturbedLogExp_lt_one (s : ℝ) (Ω W : Set E) :
    unperturbedLogExp E s Ω W < 1 := by
  classical
  unfold unperturbedLogExp
  split_ifs with h
  · exact h.choose_spec.2.2.1
  · norm_num

/-- `unperturbedLogConst E s Ω W` is always nonzero. -/
@[simp]
theorem unperturbedLogConst_ne_zero (s : ℝ) (Ω W : Set E) :
    unperturbedLogConst E s Ω W ≠ 0 :=
  (unperturbedLogConst_pos s Ω W).ne'

/-- `unperturbedLogExp E s Ω W` is always nonzero. -/
@[simp]
theorem unperturbedLogExp_ne_zero (s : ℝ) (Ω W : Set E) :
    unperturbedLogExp E s Ω W ≠ 0 :=
  (unperturbedLogExp_pos s Ω W).ne'

/-- Zero constant cannot satisfy `IsUnperturbedLogStabilityPair`. -/
@[simp]
theorem not_isUnperturbedLogStabilityPair_zero_left (s : ℝ) (Ω W : Set E) (σ : ℝ) :
    ¬ IsUnperturbedLogStabilityPair E s Ω W 0 σ :=
  fun h ↦ lt_irrefl 0 h.1

/-- Zero exponent cannot satisfy `IsUnperturbedLogStabilityPair`. -/
@[simp]
theorem not_isUnperturbedLogStabilityPair_zero_right (s : ℝ) (Ω W : Set E) (C : ℝ) :
    ¬ IsUnperturbedLogStabilityPair E s Ω W C 0 :=
  fun h ↦ lt_irrefl 0 h.2.1

/-- Exponent `1` cannot satisfy `IsUnperturbedLogStabilityPair`. -/
@[simp]
theorem not_isUnperturbedLogStabilityPair_one_right (s : ℝ) (Ω W : Set E) (C : ℝ) :
    ¬ IsUnperturbedLogStabilityPair E s Ω W C 1 :=
  fun h ↦ lt_irrefl 1 h.2.2.1

/-- Ergonomic unperturbed logarithmic stability bound in terms of `unperturbedLogConst` and
`unperturbedLogExp`. -/
@[megatheorem_corollary]
theorem norm_le_unperturbed_log_stability [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω W : Set E}
    (hΩ_smooth : IsSmoothOpenSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty)
    (hW_open : IsOpen W) (hW_ne : W.Nonempty) (hW_ext : W ⊆ (closure Ω)ᶜ)
    {w : RealFracSobolev E s} {f : Lp ℝ 2 (volume.restrict Ω)} {E₀ : ℝ}
    (hw_mem : w ∈ tildeSubmodule E s Ω)
    (hw_eq : ∀ φ ∈ tildeSubmodule E s Ω,
      w.fracDirichletForm φ = ∫ x in Ω, f x * φ.toLp x ∂volume)
    (hw_ne : w ≠ 0) (hf_le : ‖f‖ ≤ E₀)
    (hη_le : Real.exp 1 * ‖(fracDirichletFormCLM E s w).comp
      (tildeSubmodule E s W).subtypeL‖ ≤ E₀) :
    ‖w‖ ≤ unperturbedLogConst E s Ω W * E₀ *
      (Real.log (E₀ / ‖(fracDirichletFormCLM E s w).comp
        (tildeSubmodule E s W).subtypeL‖)) ^ (-unperturbedLogExp E s Ω W) := by
  classical
  have hex : ∃ p : ℝ × ℝ, IsUnperturbedLogStabilityPair E s Ω W p.1 p.2 := by
    obtain ⟨C, σ, hC, hσ₀, hσ₁, hbd⟩ :=
      rulandSalo_unperturbed_log_stability hs₀ hs₁ hΩ_smooth hΩ_bdd hΩ_ne hW_open hW_ne hW_ext
    exact ⟨(C, σ), hC, hσ₀, hσ₁, hbd⟩
  have hC : unperturbedLogConst E s Ω W = hex.choose.1 := by
    unfold unperturbedLogConst
    split_ifs
    rfl
  have hσ : unperturbedLogExp E s Ω W = hex.choose.2 := by
    unfold unperturbedLogExp
    split_ifs
    rfl
  rw [hC, hσ]
  exact hex.choose_spec.2.2.2 w f E₀ hw_mem hw_eq hw_ne hf_le hη_le

end UnperturbedPillarAndCorollaries

/-! ### Pure Lean Base Cases: Qualitative UCP and Strict Positivity of Exterior Measurements -/

section StandardAxiomBaseCases

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem inner_restrictToDomainLp_eq' {Ω : Set E}
    (F : Lp ℝ 2 (volume.restrict Ω)) (f : Lp ℝ 2 (volume : Measure E)) :
    ⟪F, restrictToDomainLp Ω f⟫_ℝ = ∫ x in Ω, F x * f x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_restrictToDomainLp Ω f] with x hx
  change inner ℝ (F x) (restrictToDomainLp Ω f x) = F x * f x
  rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]

private theorem integrableOn_lp_restrict_mul' {Ω : Set E}
    (F : Lp ℝ 2 (volume.restrict Ω)) (f : Lp ℝ 2 (volume : Measure E)) :
    IntegrableOn (fun x : E ↦ F x * f x) Ω volume := by
  refine (L2.integrable_inner (𝕜 := ℝ) F (restrictToDomainLp Ω f)).congr ?_
  filter_upwards [coeFn_restrictToDomainLp Ω f] with x hx
  change inner ℝ (F x) (restrictToDomainLp Ω f x) = F x * f x
  rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]

private theorem locallyIntegrableOn_of_lp_restrict' {Ω : Set E} (hΩ_open : IsOpen Ω)
    (F : Lp ℝ 2 (volume.restrict Ω)) :
    LocallyIntegrableOn F Ω volume := by
  rw [locallyIntegrableOn_iff hΩ_open.isLocallyClosed]
  intro K hKΩ hK
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  have hK_lt : (volume.restrict Ω) K < ⊤ := by
    rw [Measure.restrict_apply hK_meas]
    exact lt_of_le_of_lt (measure_mono inter_subset_left) hK.measure_lt_top
  have hint_sub : Integrable F ((volume.restrict Ω).restrict K) :=
    integrableOn_Lp_of_measure_ne_top F one_le_two hK_lt.ne
  rwa [Measure.restrict_restrict_of_subset hKΩ] at hint_sub

private theorem lp_restrict_eq_zero_of_forall_tildeSubmodule {s : ℝ} {Ω : Set E}
    (hΩ_open : IsOpen Ω) {F : Lp ℝ 2 (volume.restrict Ω)}
    (hF : ∀ φ ∈ tildeSubmodule E s Ω, ∫ x in Ω, F x * φ.toLp x ∂volume = 0) :
    F = 0 := by
  have hF_test : ∀ (χ : E → ℝ), ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      tsupport χ ⊆ Ω → ∫ x : E, χ x • F x = 0 := by
    intro χ hχ hχc hsupp
    let χS : RealFracSobolev E s := ofCompactSupport hχ hχc
    have hχ_tilde : χS ∈ tildeSubmodule E s Ω :=
      ofCompactSupport_mem_tildeSubmodule hχ hχc hsupp
    have h1 := hF χS hχ_tilde
    have h2 : (∫ x in Ω, F x * χS.toLp x) = ∫ x in Ω, χ x * F x := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae (ofCompactSupport_toLp_ae (s := s) hχ hχc)] with x hx
      rw [hx, mul_comm]
    have h3 : (∫ x : E, χ x • F x) = ∫ x in Ω, χ x * F x := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxΩ ↦ by
        have h0 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hxΩ (hsupp hmem)
        simp [h0]]
      rfl
    linarith
  have hF_ae_Ω : ∀ᵐ x ∂volume, x ∈ Ω → F x = 0 :=
    hΩ_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (locallyIntegrableOn_of_lp_restrict' hΩ_open F) hF_test
  refine Lp.ext ?_
  filter_upwards [(ae_restrict_iff' hΩ_open.measurableSet).mpr hF_ae_Ω,
    Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx1 hx2
  rw [hx1, hx2, Pi.zero_apply]

/-- **Qualitative `η = 0` Base Case (standard Lean axioms)**: if `[Nontrivial E]`,
`0 < s < 1`, `W` is a nonempty open subset of `(closure Ω)ᶜ`, and `w ∈ tildeSubmodule E s Ω` has
vanishing exterior fractional Laplacian functional
`(fracDirichletFormCLM E s w).comp (tildeSubmodule E s W).subtypeL = 0`, then `w = 0`. -/
theorem eq_zero_of_fracDirichletForm_tilde_eq_zero [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω W : Set E}
    (hW_open : IsOpen W) (hW_ne : W.Nonempty) (hW_ext : W ⊆ (closure Ω)ᶜ)
    {w : RealFracSobolev E s} (hw_mem : w ∈ tildeSubmodule E s Ω)
    (hzero : (fracDirichletFormCLM E s w).comp (tildeSubmodule E s W).subtypeL = 0) :
    w = 0 := by
  have hΩW_disj : Disjoint Ω W :=
    Set.disjoint_left.mpr fun x hxΩ hxW ↦ hW_ext hxW (subset_closure hxΩ)
  have hw_W : ∀ᵐ x ∂volume, x ∈ W → w.toLp x = 0 := by
    have hzero_out := mem_zeroOutsideSubmodule_iff.mp
      (tildeSubmodule_le_zeroOutsideSubmodule s Ω hw_mem)
    exact hzero_out.mono fun x hx hxW ↦ hx (Set.disjoint_right.mp hΩW_disj hxW)
  refine eq_zero_of_ucp hs₀ hs₁ hW_open hW_ne hw_W fun φ hφ hc hsupp ↦ ?_
  have hφ_mem : ofCompactSupport (s := s) hφ hc ∈ tildeSubmodule E s W :=
    ofCompactSupport_mem_tildeSubmodule hφ hc hsupp
  have happ := DFunLike.congr_fun hzero ⟨ofCompactSupport hφ hc, hφ_mem⟩
  simpa only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
    fracDirichletFormCLM_apply, zero_apply] using happ

/-- **Strict Positivity of Exterior Fractional Laplacian Measurements (standard Lean axioms)**:
for `[Nontrivial E]`, `0 < s < 1`, nonempty open `W ⊆ (closure Ω)ᶜ`, and any nonzero
`w ∈ tildeSubmodule E s Ω`, the exterior measurement norm
`‖(fracDirichletFormCLM E s w).comp (tildeSubmodule E s W).subtypeL‖` is strictly positive. -/
theorem fracDirichletForm_tilde_norm_pos_of_ne_zero [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω W : Set E}
    (hW_open : IsOpen W) (hW_ne : W.Nonempty) (hW_ext : W ⊆ (closure Ω)ᶜ)
    {w : RealFracSobolev E s} (hw_mem : w ∈ tildeSubmodule E s Ω) (hw_ne : w ≠ 0) :
    0 < ‖(fracDirichletFormCLM E s w).comp (tildeSubmodule E s W).subtypeL‖ := by
  refine norm_pos_iff.mpr fun hzero ↦ hw_ne ?_
  exact eq_zero_of_fracDirichletForm_tilde_eq_zero hs₀ hs₁ hW_open hW_ne hW_ext hw_mem hzero

end StandardAxiomBaseCases

/-! ### Perturbed Logarithmic Dual Stability Corollary (`@[megatheorem_corollary]`) -/

section PerturbedDualStability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Perturbed Fractional Logarithmic Stability in Negative-Order Dual Norm**: for
`[Nontrivial E]`, `0 < s < 1`, a nonempty bounded smooth open set `Ω ⊆ E`, a nonempty open exterior
set `W ⊆ (closure Ω)ᶜ`, a bounded operator
`Ψ : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω)` with `‖Ψ‖ ≤ M` (`0 ≤ M`), a unit
source `v : Lp ℝ 2 (volume.restrict Ω)` (`‖v‖ = 1`), and a weak solution
`w ∈ tildeSubmodule E s Ω` of `(-Δ)^s w + Ψ (w|_Ω) = v` in `Ω` satisfying an a priori bound
`‖w‖ ≤ C_wp`, setting `E₀ := max 1 (max (Real.exp 1 * C_wp) (1 + M * C_wp))` yields:
1. the rescaled logarithmic dual bound
   `‖vDual‖ ≤ (1 + M) * unperturbedLogConst E s Ω W * E₀ * (Real.log (E₀ / η)) ^ (-σ)` for the
   `L²(Ω)` pairing functional `vDual` of `v` on `tildeSubmodule E s Ω`,
   `η = ‖(fracDirichletFormCLM E s w).comp (tildeSubmodule E s W).subtypeL‖`, and
   `σ = unperturbedLogExp E s Ω W`; and
2. whenever `η < 1`, `(Real.log (E₀ / η)) ^ (-σ) ≤ |Real.log η| ^ (-σ)` and hence the unscaled
   `|Real.log η| ^ (-σ)` bound also holds. -/
@[megatheorem_corollary]
theorem norm_dual_le_perturbed_log_stability [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω W : Set E}
    (hΩ_smooth : IsSmoothOpenSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty)
    (hW_open : IsOpen W) (hW_ne : W.Nonempty) (hW_ext : W ⊆ (closure Ω)ᶜ)
    {Ψ : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω)} {M : ℝ}
    (hM_nn : 0 ≤ M) (hΨ_le : ‖Ψ‖ ≤ M)
    {v : Lp ℝ 2 (volume.restrict Ω)} (hv_norm : ‖v‖ = 1)
    {w : RealFracSobolev E s} (hw_mem : w ∈ tildeSubmodule E s Ω)
    (hw_eq : ∀ φ ∈ tildeSubmodule E s Ω,
      w.fracDirichletForm φ +
        ∫ x in Ω, (Ψ (restrictToDomainLp Ω w.toLp)) x * φ.toLp x ∂volume =
          ∫ x in Ω, v x * φ.toLp x ∂volume)
    {C_wp : ℝ} (hw_le : ‖w‖ ≤ C_wp) :
    let E₀ : ℝ := max 1 (max (Real.exp 1 * C_wp) (1 + M * C_wp))
    let η : ℝ := ‖(fracDirichletFormCLM E s w).comp (tildeSubmodule E s W).subtypeL‖
    let σ : ℝ := unperturbedLogExp E s Ω W
    let vDual : tildeSubmodule E s Ω →L[ℝ] ℝ :=
      (innerSL ℝ v).comp
        ((restrictToDomainLp Ω).comp ((toLpCLM (E := E) (s := s)).comp
          (tildeSubmodule E s Ω).subtypeL))
    ‖vDual‖ ≤ (1 + M) * unperturbedLogConst E s Ω W * E₀ * (Real.log (E₀ / η)) ^ (-σ) ∧
      (η < 1 →
        (Real.log (E₀ / η)) ^ (-σ) ≤ |Real.log η| ^ (-σ) ∧
          ‖vDual‖ ≤ (1 + M) * unperturbedLogConst E s Ω W * E₀ * |Real.log η| ^ (-σ)) := by
  intro E₀ η σ vDual
  have hE₀_ge_one : 1 ≤ E₀ := le_max_left _ _
  have hE₀_pos : 0 < E₀ := lt_of_lt_of_le zero_lt_one hE₀_ge_one
  have hE₀_ge_exp : Real.exp 1 * C_wp ≤ E₀ :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hE₀_ge_rhs : 1 + M * C_wp ≤ E₀ :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hv_zero : v = 0 := by
      refine lp_restrict_eq_zero_of_forall_tildeSubmodule (s := s) hΩ_smooth.isOpen fun φ hφ ↦ ?_
      have h1 := hw_eq φ hφ
      rw [hw0, fracDirichletForm_zero_left, toLp_zero, map_zero, map_zero] at h1
      have hψ0 : ∫ x in Ω, (0 : Lp ℝ 2 (volume.restrict Ω)) x * φ.toLp x ∂volume = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx
        rw [hx, Pi.zero_apply, zero_mul]
      linarith
    rw [hv_zero, norm_zero] at hv_norm
    norm_num at hv_norm
  have hη_pos : 0 < η :=
    fracDirichletForm_tilde_norm_pos_of_ne_zero hs₀ hs₁ hW_open hW_ne hW_ext hw_mem hw_ne
  have hη_le_w : η ≤ ‖w‖ := by
    have hsub_norm : ‖(tildeSubmodule E s W).subtypeL‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
      rw [one_mul]
      exact le_rfl
    calc η = ‖(fracDirichletFormCLM E s w).comp (tildeSubmodule E s W).subtypeL‖ := rfl
      _ ≤ ‖fracDirichletFormCLM E s w‖ * ‖(tildeSubmodule E s W).subtypeL‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fracDirichletFormCLM E s w‖ * 1 :=
          mul_le_mul_of_nonneg_left hsub_norm (norm_nonneg _)
      _ = ‖fracDirichletFormCLM E s w‖ := mul_one _
      _ ≤ ‖fracDirichletFormCLM E s‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right (norm_fracDirichletFormCLM_le s) (norm_nonneg _)
      _ = ‖w‖ := one_mul _
  have hη_exp_le : Real.exp 1 * η ≤ E₀ :=
    (mul_le_mul_of_nonneg_left (hη_le_w.trans hw_le) (Real.exp_pos 1).le).trans hE₀_ge_exp
  set f : Lp ℝ 2 (volume.restrict Ω) := v - Ψ (restrictToDomainLp Ω w.toLp)
  have hf_le : ‖f‖ ≤ E₀ := by
    have hΨw_le : ‖Ψ (restrictToDomainLp Ω w.toLp)‖ ≤ M * C_wp := by
      calc ‖Ψ (restrictToDomainLp Ω w.toLp)‖
          ≤ ‖Ψ‖ * ‖restrictToDomainLp Ω w.toLp‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * ‖w‖ := mul_le_mul hΨ_le
            ((norm_restrictToDomainLp_le Ω w.toLp).trans (norm_toLp_le w))
            (norm_nonneg _) hM_nn
        _ ≤ M * C_wp := mul_le_mul_of_nonneg_left hw_le hM_nn
    calc ‖f‖ = ‖v - Ψ (restrictToDomainLp Ω w.toLp)‖ := rfl
      _ ≤ ‖v‖ + ‖Ψ (restrictToDomainLp Ω w.toLp)‖ := norm_sub_le _ _
      _ = 1 + ‖Ψ (restrictToDomainLp Ω w.toLp)‖ := by rw [hv_norm]
      _ ≤ 1 + M * C_wp := by linarith
      _ ≤ E₀ := hE₀_ge_rhs
  have hw_unpert : ∀ φ ∈ tildeSubmodule E s Ω,
      w.fracDirichletForm φ = ∫ x in Ω, f x * φ.toLp x ∂volume := by
    intro φ hφ
    have h1 := hw_eq φ hφ
    have hsub : ∫ x in Ω, f x * φ.toLp x ∂volume =
        (∫ x in Ω, v x * φ.toLp x ∂volume) -
          ∫ x in Ω, (Ψ (restrictToDomainLp Ω w.toLp)) x * φ.toLp x ∂volume := by
      rw [← integral_sub (integrableOn_lp_restrict_mul' v φ.toLp)
        (integrableOn_lp_restrict_mul' (Ψ (restrictToDomainLp Ω w.toLp)) φ.toLp)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub v (Ψ (restrictToDomainLp Ω w.toLp))] with x hx
      change f x * φ.toLp x = v x * φ.toLp x - (Ψ (restrictToDomainLp Ω w.toLp)) x * φ.toLp x
      rw [show f = v - Ψ (restrictToDomainLp Ω w.toLp) from rfl, hx, Pi.sub_apply, sub_mul]
    linarith
  have hw_stab : ‖w‖ ≤ unperturbedLogConst E s Ω W * E₀ * (Real.log (E₀ / η)) ^ (-σ) :=
    norm_le_unperturbed_log_stability hs₀ hs₁ hΩ_smooth hΩ_bdd hΩ_ne hW_open hW_ne hW_ext
      hw_mem hw_unpert hw_ne hf_le hη_exp_le
  have hvDual_le_w : ‖vDual‖ ≤ (1 + M) * ‖w‖ := by
    refine ContinuousLinearMap.opNorm_le_bound vDual
      (mul_nonneg (by linarith) (norm_nonneg w)) fun u ↦ ?_
    have hvDual_app : vDual u = ∫ x in Ω, v x * u.val.toLp x ∂volume := by
      simp only [vDual, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        toLpCLM_apply, Submodule.coe_subtypeL, Submodule.coe_subtype]
      exact inner_restrictToDomainLp_eq' v u.val.toLp
    rw [Real.norm_eq_abs, hvDual_app, ← hw_eq u.val u.property]
    have hnorm_u : ‖u.val‖ = ‖u‖ := rfl
    have hdir_le : |w.fracDirichletForm u.val| ≤ ‖w‖ * ‖u‖ := by
      have h := ContinuousLinearMap.le_opNorm₂ (fracDirichletFormCLM E s) w u.val
      rw [fracDirichletFormCLM_apply, Real.norm_eq_abs, hnorm_u] at h
      exact h.trans (by
        have h1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (norm_fracDirichletFormCLM_le (E := E) s) (norm_nonneg w))
          (norm_nonneg u)
        simpa only [one_mul] using h1)
    have hpot_le : |∫ x in Ω, (Ψ (restrictToDomainLp Ω w.toLp)) x * u.val.toLp x ∂volume| ≤
        M * ‖w‖ * ‖u‖ := by
      rw [← inner_restrictToDomainLp_eq']
      calc |⟪Ψ (restrictToDomainLp Ω w.toLp), restrictToDomainLp Ω u.val.toLp⟫_ℝ|
          ≤ ‖Ψ (restrictToDomainLp Ω w.toLp)‖ * ‖restrictToDomainLp Ω u.val.toLp‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (M * ‖w‖) * ‖u.val‖ := by
            refine mul_le_mul ?_
              ((norm_restrictToDomainLp_le Ω u.val.toLp).trans (norm_toLp_le u.val))
              (norm_nonneg _) (mul_nonneg hM_nn (norm_nonneg w))
            calc ‖Ψ (restrictToDomainLp Ω w.toLp)‖
                ≤ ‖Ψ‖ * ‖restrictToDomainLp Ω w.toLp‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ M * ‖w‖ := mul_le_mul hΨ_le
                  ((norm_restrictToDomainLp_le Ω w.toLp).trans (norm_toLp_le w))
                  (norm_nonneg _) hM_nn
        _ = M * ‖w‖ * ‖u‖ := by rw [hnorm_u]
    calc |w.fracDirichletForm u.val +
            ∫ x in Ω, (Ψ (restrictToDomainLp Ω w.toLp)) x * u.val.toLp x ∂volume|
        ≤ |w.fracDirichletForm u.val| +
            |∫ x in Ω, (Ψ (restrictToDomainLp Ω w.toLp)) x * u.val.toLp x ∂volume| :=
          abs_add_le _ _
      _ ≤ ‖w‖ * ‖u‖ + M * ‖w‖ * ‖u‖ := add_le_add hdir_le hpot_le
      _ = (1 + M) * ‖w‖ * ‖u‖ := by ring
  have hmain : ‖vDual‖ ≤ (1 + M) * unperturbedLogConst E s Ω W * E₀ *
      (Real.log (E₀ / η)) ^ (-σ) := by
    calc ‖vDual‖ ≤ (1 + M) * ‖w‖ := hvDual_le_w
      _ ≤ (1 + M) * (unperturbedLogConst E s Ω W * E₀ * (Real.log (E₀ / η)) ^ (-σ)) :=
          mul_le_mul_of_nonneg_left hw_stab (by linarith)
      _ = (1 + M) * unperturbedLogConst E s Ω W * E₀ * (Real.log (E₀ / η)) ^ (-σ) := by ring
  refine ⟨hmain, fun hη_lt_one ↦ ?_⟩
  have hlog_η_neg : Real.log η < 0 := Real.log_neg hη_pos hη_lt_one
  have habs_log_pos : 0 < |Real.log η| := abs_pos.mpr hlog_η_neg.ne
  have habs_le_ratio : |Real.log η| ≤ Real.log (E₀ / η) := by
    rw [abs_of_neg hlog_η_neg, ← Real.log_inv]
    refine Real.log_le_log (inv_pos.mpr hη_pos) ?_
    rw [div_eq_mul_inv]
    simpa [one_mul] using mul_le_mul_of_nonneg_right hE₀_ge_one (inv_nonneg.mpr hη_pos.le)
  have hσ_pos : 0 < σ := unperturbedLogExp_pos s Ω W
  have hrpow_le : (Real.log (E₀ / η)) ^ (-σ) ≤ |Real.log η| ^ (-σ) :=
    Real.rpow_le_rpow_of_nonpos habs_log_pos habs_le_ratio (neg_nonpos.mpr hσ_pos.le)
  refine ⟨hrpow_le, hmain.trans ?_⟩
  refine mul_le_mul_of_nonneg_left hrpow_le ?_
  have hC_pos : 0 < unperturbedLogConst E s Ω W := unperturbedLogConst_pos s Ω W
  positivity

end PerturbedDualStability

/-! ### Pure Lean Sharpness Counterexamples (`W = ∅` and `η = 1`) -/

section SharpnessCounterexamples

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem tildeSubmodule_empty_eq_bot (s : ℝ) :
    tildeSubmodule E s (∅ : Set E) = ⊥ := by
  have hsub : smoothCompactSubmodule E s (∅ : Set E) ≤ ⊥ := by
    intro u hu
    obtain ⟨f, hf, hc, hsupp, rfl⟩ := mem_smoothCompactSubmodule_iff.mp hu
    have hf0 : f = 0 := by
      ext x
      exact image_eq_zero_of_notMem_tsupport fun hx ↦ (Set.subset_empty_iff.mp hsupp).subset hx
    subst hf0
    rw [Submodule.mem_bot]
    refine RealFracSobolev.ext (Lp.ext ?_)
    filter_upwards [ofCompactSupport_toLp_ae (s := s) hf hc,
      Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x hx1 hx2
    rw [toLp_zero, hx1, hx2]
  rw [tildeSubmodule_def, eq_bot_iff]
  exact Submodule.topologicalClosure_minimal _ hsub isClosed_singleton

private theorem fracDirichletForm_ofCompactSupport_eq_integral_fracLapLp
    [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set E}
    {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hcf : HasCompactSupport f) :
    let w : RealFracSobolev E s := ofCompactSupport hf hcf
    let w₂ : RealFracSobolev E (2 * s) := ofCompactSupport hf hcf
    ∀ φ ∈ tildeSubmodule E s Ω,
      w.fracDirichletForm φ =
        ∫ x in Ω, (restrictToDomainLp Ω (fracLapLp hs₀.le w₂)) x * φ.toLp x ∂volume := by
  intro w w₂ φ hφ
  set g : Lp ℝ 2 (volume.restrict Ω) := restrictToDomainLp Ω (fracLapLp hs₀.le w₂)
  have hcont_lhs : Continuous (fun ψ : RealFracSobolev E s ↦ w.fracDirichletForm ψ) := by
    have heq : (fun ψ : RealFracSobolev E s ↦ w.fracDirichletForm ψ) =
        ⇑(fracDirichletFormCLM E s w) := by
      ext ψ
      exact (fracDirichletFormCLM_apply w ψ).symm
    rw [heq]
    exact (fracDirichletFormCLM E s w).continuous
  have hcont_rhs : Continuous (fun ψ : RealFracSobolev E s ↦
      ∫ x in Ω, g x * ψ.toLp x ∂volume) := by
    let GCLM : RealFracSobolev E s →L[ℝ] ℝ :=
      (innerSL ℝ g).comp ((restrictToDomainLp Ω).comp (toLpCLM (E := E) (s := s)))
    have heq : (fun ψ : RealFracSobolev E s ↦ ∫ x in Ω, g x * ψ.toLp x ∂volume) = ⇑GCLM := by
      ext ψ
      simp only [GCLM, ContinuousLinearMap.comp_apply, innerSL_apply_apply, toLpCLM_apply]
      exact (inner_restrictToDomainLp_eq' g ψ.toLp).symm
    rw [heq]
    exact GCLM.continuous
  have hclosed : IsClosed {ψ : RealFracSobolev E s |
      w.fracDirichletForm ψ = ∫ x in Ω, g x * ψ.toLp x ∂volume} :=
    isClosed_eq hcont_lhs hcont_rhs
  let eqSub : Set (RealFracSobolev E s) :=
    {ψ : RealFracSobolev E s | w.fracDirichletForm ψ = ∫ x in Ω, g x * ψ.toLp x ∂volume}
  have hbase : (smoothCompactSubmodule E s Ω : Set (RealFracSobolev E s)) ⊆ eqSub := by
    intro u hu
    obtain ⟨χ, hχ, hcχ, hsuppχ, rfl⟩ := mem_smoothCompactSubmodule_iff.mp hu
    change w.fracDirichletForm (ofCompactSupport hχ hcχ) =
      ∫ x in Ω, g x * (ofCompactSupport (s := s) hχ hcχ).toLp x ∂volume
    have hw_ae : w.toLp =ᵐ[volume] w₂.toLp :=
      (ofCompactSupport_toLp_ae (s := s) hf hcf).trans
        (ofCompactSupport_toLp_ae (s := 2 * s) hf hcf).symm
    have hpair1 : w.fracDirichletForm (ofCompactSupport hχ hcχ) =
        fracLaplacianPairing s w.toLp χ :=
      (fracLaplacianPairing_eq_fracDirichletForm hs₀ hs₁ w hχ hcχ).symm
    have hpair_congr : fracLaplacianPairing s w.toLp χ = fracLaplacianPairing s w₂.toLp χ := by
      rw [fracLaplacianPairing_def, fracLaplacianPairing_def]
      exact integral_congr_ae (hw_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    have hpair2 : fracLaplacianPairing s w₂.toLp χ =
        ∫ x : E, fracLapLp hs₀.le w₂ x * χ x :=
      fracLaplacianPairing_eq_integral_fracLapLp hs₀ hs₁ w₂ hχ hcχ
    have hint_Ω : (∫ x : E, fracLapLp hs₀.le w₂ x * χ x) =
        ∫ x in Ω, fracLapLp hs₀.le w₂ x * χ x := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxΩ ↦ ?_
      have h0 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hxΩ (hsuppχ hmem)
      simp [h0]
    have hint_g : (∫ x in Ω, fracLapLp hs₀.le w₂ x * χ x) =
        ∫ x in Ω, g x * (ofCompactSupport (s := s) hχ hcχ).toLp x ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_restrictToDomainLp Ω (fracLapLp hs₀.le w₂),
        ae_restrict_of_ae (ofCompactSupport_toLp_ae (s := s) hχ hcχ)] with x hxg hxχ
      exact congrArg₂ (· * ·) hxg.symm hxχ.symm
    linarith
  have hφ_cl : φ ∈ closure (smoothCompactSubmodule E s Ω : Set (RealFracSobolev E s)) := by
    rw [← Submodule.topologicalClosure_coe, ← tildeSubmodule_def]
    exact hφ
  exact closure_minimal hbase hclosed hφ_cl

/-- **Sharpness Counterexample 1 (`W = ∅`, standard Lean axioms)**: dropping `W.Nonempty`
makes `‖(fracDirichletFormCLM E s w).comp (tildeSubmodule E s ∅).subtypeL‖ = 0` for every `w`,
so on every nonempty open domain `Ω` there exists a nonzero weak solution `w ∈ tildeSubmodule E s Ω`
with `L²(Ω)` right-hand side `f` and vanishing exterior measurement `η = 0`, refuting every modulus
bound `‖w‖ ≤ ω η` with `ω 0 = 0` (in particular every logarithmic stability estimate). -/
theorem not_exists_unperturbed_log_stability_empty [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) :
    (∃ (w : RealFracSobolev E s) (f : Lp ℝ 2 (volume.restrict Ω)),
      w ∈ tildeSubmodule E s Ω ∧ w ≠ 0 ∧
      (∀ φ ∈ tildeSubmodule E s Ω,
        w.fracDirichletForm φ = ∫ x in Ω, f x * φ.toLp x ∂volume) ∧
      ‖(fracDirichletFormCLM E s w).comp (tildeSubmodule E s (∅ : Set E)).subtypeL‖ = 0) ∧
    ¬ ∃ ω : ℝ → ℝ, ω 0 = 0 ∧
      ∀ (w : RealFracSobolev E s) (f : Lp ℝ 2 (volume.restrict Ω)),
        w ∈ tildeSubmodule E s Ω →
        (∀ φ ∈ tildeSubmodule E s Ω,
          w.fracDirichletForm φ = ∫ x in Ω, f x * φ.toLp x ∂volume) →
        ‖w‖ ≤ ω ‖(fracDirichletFormCLM E s w).comp
          (tildeSubmodule E s (∅ : Set E)).subtypeL‖ := by
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ_open x₀ hx₀
  let b : ContDiffBump x₀ :=
    { rIn := r / 4, rOut := r / 2, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  have hsupp : tsupport (b : E → ℝ) ⊆ Ω := by
    rw [b.tsupport_eq]
    exact (closedBall_subset_ball (by dsimp [b]; linarith)).trans hball
  let w : RealFracSobolev E s := ofCompactSupport b.contDiff b.hasCompactSupport
  let w₂ : RealFracSobolev E (2 * s) := ofCompactSupport b.contDiff b.hasCompactSupport
  let f : Lp ℝ 2 (volume.restrict Ω) := restrictToDomainLp Ω (fracLapLp hs₀.le w₂)
  have hw_mem : w ∈ tildeSubmodule E s Ω :=
    ofCompactSupport_mem_tildeSubmodule b.contDiff b.hasCompactSupport hsupp
  have hw_ne : w ≠ 0 := by
    intro h0
    have hnull : ∀ᵐ x ∂volume, x ∉ ball x₀ (r / 4) := by
      filter_upwards [ofCompactSupport_toLp_ae (s := s) b.contDiff b.hasCompactSupport,
        Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x hbx hz hx_in
      have hb1 : b x = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hx_in)
      have hu0 : w.toLp x = 0 := by rw [h0, toLp_zero, hz, Pi.zero_apply]
      linarith
    have hmeas0 : volume (ball x₀ (r / 4)) = 0 := by
      simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hnull
    exact (measure_ball_pos volume x₀ (by positivity)).ne' hmeas0
  have hw_eq : ∀ φ ∈ tildeSubmodule E s Ω,
      w.fracDirichletForm φ = ∫ x in Ω, f x * φ.toLp x ∂volume :=
    fracDirichletForm_ofCompactSupport_eq_integral_fracLapLp hs₀ hs₁ b.contDiff
      b.hasCompactSupport
  have hη_zero :
      ‖(fracDirichletFormCLM E s w).comp (tildeSubmodule E s (∅ : Set E)).subtypeL‖ = 0 := by
    refine norm_eq_zero.mpr ?_
    ext u
    have hu_bot : u.val ∈ (⊥ : Submodule ℝ (RealFracSobolev E s)) :=
      tildeSubmodule_empty_eq_bot (E := E) s ▸ u.property
    have hu0 : u.val = 0 := (Submodule.mem_bot ℝ).mp hu_bot
    simp [hu0]
  refine ⟨⟨w, f, hw_mem, hw_ne, hw_eq, hη_zero⟩, ?_⟩
  rintro ⟨ω, hω0, hbound⟩
  have hw_le := hbound w f hw_mem hw_eq
  rw [hη_zero, hω0] at hw_le
  exact hw_ne (norm_le_zero_iff.mp hw_le)

/-- **Sharpness Counterexample 2 (`η = 1` on Smooth Disjoint Balls, standard Lean axioms)**:
for `0 < s < 1` and any unit vector `e : E` (`‖e‖ = 1`), on the smooth bounded ball
`Ω = Metric.ball 0 1` and exterior ball `W = Metric.ball ((3 : ℝ) • e) 1 ⊆ (closure Ω)ᶜ`, there
exist a nonzero `w ∈ tildeSubmodule E s Ω`, a bounded rank-1 operator
`Ψ : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω)` with trivial Dirichlet kernel on
`tildeSubmodule E s Ω`, and a unit source `v : Lp ℝ 2 (volume.restrict Ω)` (`‖v‖ = 1`) solving
`(-Δ)^s w + Ψ (w|_Ω) = v` weakly in `Ω` with
`‖(fracDirichletFormCLM E s w).comp (tildeSubmodule E s W).subtypeL‖ = 1` (so `Real.log η = 0`,
making the unrescaled modulus `|Real.log η| ^ (-σ)` singular at `η = 1`) while the `L²(Ω)` pairing
functional of `v` on `tildeSubmodule E s Ω` is nonzero, demonstrating that the `η < 1` guard (or
`E₀`-rescaling) in perturbed logarithmic stability is essential. -/
theorem exists_perturbed_solution_eta_eq_one {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {e : E} (he : ‖e‖ = 1) :
    let Ω : Set E := Metric.ball (0 : E) 1
    let W : Set E := Metric.ball ((3 : ℝ) • e) 1
    IsSmoothOpenSet Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
    IsOpen W ∧ W.Nonempty ∧ W ⊆ (closure Ω)ᶜ ∧
    ∃ (w : RealFracSobolev E s)
      (Ψ : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω))
      (v : Lp ℝ 2 (volume.restrict Ω)),
      w ∈ tildeSubmodule E s Ω ∧ w ≠ 0 ∧ ‖v‖ = 1 ∧
      (∀ u ∈ tildeSubmodule E s Ω,
        (∀ φ ∈ tildeSubmodule E s Ω,
          u.fracDirichletForm φ +
            ∫ x in Ω, (Ψ (restrictToDomainLp Ω u.toLp)) x * φ.toLp x ∂volume = 0) →
        u = 0) ∧
      (∀ φ ∈ tildeSubmodule E s Ω,
        w.fracDirichletForm φ +
          ∫ x in Ω, (Ψ (restrictToDomainLp Ω w.toLp)) x * φ.toLp x ∂volume =
            ∫ x in Ω, v x * φ.toLp x ∂volume) ∧
      ‖(fracDirichletFormCLM E s w).comp (tildeSubmodule E s W).subtypeL‖ = 1 ∧
      (innerSL ℝ v).comp
        ((restrictToDomainLp Ω).comp ((toLpCLM (E := E) (s := s)).comp
          (tildeSubmodule E s Ω).subtypeL)) ≠ 0 := by
  have : Nontrivial E := ⟨⟨e, 0, fun h ↦ by simp [h] at he⟩⟩
  intro Ω W
  have hΩ_smooth : IsSmoothOpenSet Ω := isSmoothOpenSet_ball 0 zero_lt_one
  have hΩ_bdd : Bornology.IsBounded Ω := Metric.isBounded_ball
  have hΩ_ne : Ω.Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hW_open : IsOpen W := Metric.isOpen_ball
  have hW_ne : W.Nonempty := ⟨(3 : ℝ) • e, Metric.mem_ball_self zero_lt_one⟩
  have hW_ext : W ⊆ (closure Ω)ᶜ := by
    intro y hy hy_cl
    have hy1 : dist y ((3 : ℝ) • e) < 1 := hy
    have hy0 : dist y 0 ≤ 1 := Metric.closure_ball_subset_closedBall hy_cl
    have h3 : dist ((3 : ℝ) • e) (0 : E) = 3 := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), he, mul_one]
    have htri := dist_triangle ((3 : ℝ) • e) y 0
    rw [dist_comm ((3 : ℝ) • e) y] at htri
    linarith
  let b : ContDiffBump (0 : E) :=
    { rIn := 1 / 4, rOut := 1 / 2, rIn_pos := by positivity, rIn_lt_rOut := by norm_num }
  have hsupp : tsupport (b : E → ℝ) ⊆ Ω := by
    rw [b.tsupport_eq]
    exact closedBall_subset_ball (by dsimp [b]; norm_num)
  let w₀ : RealFracSobolev E s := ofCompactSupport b.contDiff b.hasCompactSupport
  let w₀_2s : RealFracSobolev E (2 * s) := ofCompactSupport b.contDiff b.hasCompactSupport
  have hw₀_mem : w₀ ∈ tildeSubmodule E s Ω :=
    ofCompactSupport_mem_tildeSubmodule b.contDiff b.hasCompactSupport hsupp
  have hw₀_Lp_ne : restrictToDomainLp Ω w₀.toLp ≠ 0 := by
    intro h0
    have hsub_ball : ball (0 : E) (1 / 4) ⊆ Ω := ball_subset_ball (by norm_num)
    have hnull_res : ∀ᵐ x ∂(volume.restrict Ω), x ∉ ball (0 : E) (1 / 4) := by
      filter_upwards [coeFn_restrictToDomainLp Ω w₀.toLp,
        ae_restrict_of_ae (ofCompactSupport_toLp_ae (s := s) b.contDiff b.hasCompactSupport),
        Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hres hbx hz hx_in
      have hb1 : b x = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hx_in)
      have hw0_val : restrictToDomainLp Ω w₀.toLp x = 0 := by rw [h0, hz, Pi.zero_apply]
      linarith
    have hmeas0 : (volume.restrict Ω) (ball (0 : E) (1 / 4)) = 0 := by
      simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hnull_res
    rw [Measure.restrict_apply isOpen_ball.measurableSet, inter_eq_self_of_subset_left hsub_ball]
      at hmeas0
    exact (measure_ball_pos volume (0 : E) (by positivity)).ne' hmeas0
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ hw₀_Lp_ne (by rw [h0, toLp_zero, map_zero])
  set η₀ : ℝ := ‖(fracDirichletFormCLM E s w₀).comp (tildeSubmodule E s W).subtypeL‖
  have hη₀_pos : 0 < η₀ :=
    fracDirichletForm_tilde_norm_pos_of_ne_zero hs₀ hs₁ hW_open hW_ne hW_ext hw₀_mem hw₀_ne
  let w : RealFracSobolev E s := η₀⁻¹ • w₀
  let w₂ : RealFracSobolev E (2 * s) := η₀⁻¹ • w₀_2s
  have hw_mem : w ∈ tildeSubmodule E s Ω := (tildeSubmodule E s Ω).smul_mem η₀⁻¹ hw₀_mem
  have hw_ne : w ≠ 0 := smul_ne_zero (inv_ne_zero hη₀_pos.ne') hw₀_ne
  have hη_one : ‖(fracDirichletFormCLM E s w).comp (tildeSubmodule E s W).subtypeL‖ = 1 := by
    have hcomp_smul : (fracDirichletFormCLM E s w).comp (tildeSubmodule E s W).subtypeL =
        η₀⁻¹ • ((fracDirichletFormCLM E s w₀).comp (tildeSubmodule E s W).subtypeL) := by
      ext u
      simp [w]
    rw [hcomp_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hη₀_pos.le)]
    exact inv_mul_cancel₀ hη₀_pos.ne'
  set g₀ : Lp ℝ 2 (volume.restrict Ω) := restrictToDomainLp Ω (fracLapLp hs₀.le w₂)
  have hw_lap : ∀ φ ∈ tildeSubmodule E s Ω,
      w.fracDirichletForm φ = ∫ x in Ω, g₀ x * φ.toLp x ∂volume := by
    intro φ hφ
    have h0 := fracDirichletForm_ofCompactSupport_eq_integral_fracLapLp hs₀ hs₁
      b.contDiff b.hasCompactSupport φ hφ
    have hg₀_smul : g₀ = η₀⁻¹ • restrictToDomainLp Ω (fracLapLp hs₀.le w₀_2s) := by
      dsimp only [g₀, w₂]
      rw [map_smul, map_smul]
    calc w.fracDirichletForm φ = η₀⁻¹ * w₀.fracDirichletForm φ :=
          fracDirichletForm_smul_left η₀⁻¹ w₀ φ
      _ = η₀⁻¹ * ∫ x in Ω,
            (restrictToDomainLp Ω (fracLapLp hs₀.le w₀_2s)) x * φ.toLp x ∂volume := by
          rw [h0]
      _ = ∫ x in Ω, g₀ x * φ.toLp x ∂volume := by
          rw [← integral_const_mul, hg₀_smul]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul η₀⁻¹
            (restrictToDomainLp Ω (fracLapLp hs₀.le w₀_2s))] with x hx
          rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
  set w_Ω : Lp ℝ 2 (volume.restrict Ω) := restrictToDomainLp Ω w.toLp
  have hw_Ω_ne : w_Ω ≠ 0 := by
    dsimp only [w_Ω, w]
    rw [toLp_smul, map_smul]
    exact smul_ne_zero (inv_ne_zero hη₀_pos.ne') hw₀_Lp_ne
  have hw_Ω_norm_pos : 0 < ‖w_Ω‖ := norm_pos_iff.mpr hw_Ω_ne
  have hw_Ω_sq_pos : 0 < ‖w_Ω‖ ^ 2 := sq_pos_of_pos hw_Ω_norm_pos
  let v : Lp ℝ 2 (volume.restrict Ω) := ‖w_Ω‖⁻¹ • w_Ω
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_Ω_norm_pos.le)]
    exact inv_mul_cancel₀ hw_Ω_norm_pos.ne'
  let y : Lp ℝ 2 (volume.restrict Ω) := v - g₀
  let Ψ : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
    (‖w_Ω‖ ^ 2)⁻¹ • (innerSL ℝ w_Ω).smulRight y
  have hΨ_apply : ∀ z : Lp ℝ 2 (volume.restrict Ω),
      Ψ z = ((‖w_Ω‖ ^ 2)⁻¹ * ⟪w_Ω, z⟫_ℝ) • y := fun z ↦ by
    simp [Ψ, mul_smul]
  have hΨ_w : Ψ w_Ω = v - g₀ := by
    rw [hΨ_apply w_Ω, real_inner_self_eq_norm_sq, inv_mul_cancel₀ hw_Ω_sq_pos.ne', one_smul]
  have hw_eq : ∀ φ ∈ tildeSubmodule E s Ω,
      w.fracDirichletForm φ +
        ∫ x in Ω, (Ψ (restrictToDomainLp Ω w.toLp)) x * φ.toLp x ∂volume =
          ∫ x in Ω, v x * φ.toLp x ∂volume := by
    intro φ hφ
    have hlap := hw_lap φ hφ
    have hpot : ∫ x in Ω, (Ψ w_Ω) x * φ.toLp x ∂volume =
        (∫ x in Ω, v x * φ.toLp x ∂volume) - ∫ x in Ω, g₀ x * φ.toLp x ∂volume := by
      rw [hΨ_w, ← integral_sub (integrableOn_lp_restrict_mul' v φ.toLp)
        (integrableOn_lp_restrict_mul' g₀ φ.toLp)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub v g₀] with x hx
      rw [hx, Pi.sub_apply, sub_mul]
    linarith
  have hΨ_ker : ∀ u ∈ tildeSubmodule E s Ω,
      (∀ φ ∈ tildeSubmodule E s Ω,
        u.fracDirichletForm φ +
          ∫ x in Ω, (Ψ (restrictToDomainLp Ω u.toLp)) x * φ.toLp x ∂volume = 0) →
      u = 0 := by
    intro u hu htest
    set u_Ω : Lp ℝ 2 (volume.restrict Ω) := restrictToDomainLp Ω u.toLp
    set c_u : ℝ := (‖w_Ω‖ ^ 2)⁻¹ * ⟪w_Ω, u_Ω⟫_ℝ
    set u' : RealFracSobolev E s := u - c_u • w
    have hu'_mem : u' ∈ tildeSubmodule E s Ω :=
      (tildeSubmodule E s Ω).sub_mem hu ((tildeSubmodule E s Ω).smul_mem c_u hw_mem)
    have hu'_harm : u'.fracSeminormSq = 0 := by
      rw [fracSeminormSq_def]
      have h1 := htest u' hu'_mem
      have hlap_u' := hw_lap u' hu'_mem
      have hΨu_int : ∫ x in Ω, (Ψ u_Ω) x * u'.toLp x ∂volume =
          c_u * ∫ x in Ω, (v x - g₀ x) * u'.toLp x ∂volume := by
        have hΨu_eq : Ψ u_Ω = c_u • y := hΨ_apply u_Ω
        rw [hΨu_eq, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c_u y, Lp.coeFn_sub v g₀] with x hx1 hx2
        change (c_u • y : Lp ℝ 2 (volume.restrict Ω)) x * u'.toLp x =
          c_u * ((v x - g₀ x) * u'.toLp x)
        rw [hx1, Pi.smul_apply, show y = v - g₀ from rfl, hx2, Pi.sub_apply, smul_eq_mul, mul_assoc]
      have hsub_int : ∫ x in Ω, (v x - g₀ x) * u'.toLp x ∂volume =
          (∫ x in Ω, v x * u'.toLp x ∂volume) - ∫ x in Ω, g₀ x * u'.toLp x ∂volume := by
        rw [← integral_sub (integrableOn_lp_restrict_mul' v u'.toLp)
          (integrableOn_lp_restrict_mul' g₀ u'.toLp)]
        exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
      have hv_u'_zero : ∫ x in Ω, v x * u'.toLp x ∂volume = 0 := by
        rw [← inner_restrictToDomainLp_eq' v u'.toLp]
        have hu'_res : restrictToDomainLp Ω u'.toLp = u_Ω - c_u • w_Ω := by
          dsimp only [u', u_Ω, w_Ω]
          rw [toLp_sub, toLp_smul, map_sub, map_smul]
        rw [hu'_res, inner_sub_right, inner_smul_right,
          show ⟪v, u_Ω⟫_ℝ = ‖w_Ω‖⁻¹ * ⟪w_Ω, u_Ω⟫_ℝ by
            dsimp only [v]; rw [real_inner_smul_left],
          show ⟪v, w_Ω⟫_ℝ = ‖w_Ω‖ by
            dsimp only [v]
            rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
              inv_mul_cancel₀ hw_Ω_norm_pos.ne', one_mul]]
        dsimp only [c_u]
        field_simp [hw_Ω_norm_pos.ne']
        ring
      have hdir_u' : u'.fracDirichletForm u' =
          u.fracDirichletForm u' - c_u * ∫ x in Ω, g₀ x * u'.toLp x ∂volume := by
        have hexp : u' = u + (-c_u) • w := by
          dsimp only [u']
          rw [neg_smul, sub_eq_add_neg]
        calc u'.fracDirichletForm u'
            = (u + (-c_u) • w).fracDirichletForm u' := by rw [← hexp]
          _ = u.fracDirichletForm u' + (-c_u) * w.fracDirichletForm u' := by
                rw [fracDirichletForm_add_left, fracDirichletForm_smul_left]
          _ = u.fracDirichletForm u' - c_u * ∫ x in Ω, g₀ x * u'.toLp x ∂volume := by
                rw [hlap_u']; ring
      have hΨu_simp : ∫ x in Ω, (Ψ u_Ω) x * u'.toLp x ∂volume =
          -(c_u * ∫ x in Ω, g₀ x * u'.toLp x ∂volume) := by
        rw [hΨu_int, hsub_int, hv_u'_zero, zero_sub, mul_neg]
      calc u'.fracDirichletForm u'
          = u.fracDirichletForm u' - c_u * ∫ x in Ω, g₀ x * u'.toLp x ∂volume := hdir_u'
        _ = u.fracDirichletForm u' + ∫ x in Ω, (Ψ u_Ω) x * u'.toLp x ∂volume := by
              rw [hΨu_simp, sub_eq_add_neg]
        _ = 0 := h1
    obtain ⟨C_P, _, hP⟩ := exists_norm_sq_le_fracSeminormSq_on_tildeSubmodule hs₀ hs₁ hΩ_bdd
    have hu'_norm_sq : ‖u'‖ ^ 2 ≤ 0 := by
      have h := hP u' hu'_mem
      rw [hu'_harm, mul_zero] at h
      exact h
    have hu'_zero : u' = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg u'])
    have hu_eq : u = c_u • w := sub_eq_zero.mp hu'_zero
    have htest_w := htest w hw_mem
    have htest_w_eq : u.fracDirichletForm w +
        ∫ x in Ω, (Ψ u_Ω) x * w.toLp x ∂volume = c_u * ‖w_Ω‖ := by
      have hu_res : u_Ω = c_u • w_Ω := by
        dsimp only [u_Ω, w_Ω]
        rw [hu_eq, toLp_smul, map_smul]
      have hΨu_eq : Ψ u_Ω = c_u • (Ψ w_Ω) := by rw [hu_res, map_smul]
      have hint_smul : ∫ x in Ω, (Ψ u_Ω) x * w.toLp x ∂volume =
          c_u * ∫ x in Ω, (Ψ w_Ω) x * w.toLp x ∂volume := by
        rw [hΨu_eq, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c_u (Ψ w_Ω)] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
      have hw_w := hw_eq w hw_mem
      have hv_w : ∫ x in Ω, v x * w.toLp x ∂volume = ‖w_Ω‖ := by
        rw [← inner_restrictToDomainLp_eq' v w.toLp]
        change ⟪‖w_Ω‖⁻¹ • w_Ω, w_Ω⟫_ℝ = ‖w_Ω‖
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hw_Ω_norm_pos.ne', one_mul]
      calc u.fracDirichletForm w + ∫ x in Ω, (Ψ u_Ω) x * w.toLp x ∂volume
          = c_u * w.fracDirichletForm w + c_u * ∫ x in Ω, (Ψ w_Ω) x * w.toLp x ∂volume := by
              rw [hu_eq, fracDirichletForm_smul_left, hint_smul]
        _ = c_u * (w.fracDirichletForm w + ∫ x in Ω, (Ψ w_Ω) x * w.toLp x ∂volume) := by ring
        _ = c_u * ∫ x in Ω, v x * w.toLp x ∂volume := by rw [hw_w]
        _ = c_u * ‖w_Ω‖ := by rw [hv_w]
    have hcu_zero : c_u = 0 :=
      (mul_eq_zero.mp (htest_w_eq.symm.trans htest_w)).resolve_right hw_Ω_norm_pos.ne'
    rw [hu_eq, hcu_zero, zero_smul]
  have hvDual_ne : (innerSL ℝ v).comp
      ((restrictToDomainLp Ω).comp ((toLpCLM (E := E) (s := s)).comp
        (tildeSubmodule E s Ω).subtypeL)) ≠ 0 := by
    intro h0
    have happ := DFunLike.congr_fun h0 ⟨w, hw_mem⟩
    simp only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
      toLpCLM_apply, innerSL_apply_apply, zero_apply] at happ
    have hpos : ⟪v, restrictToDomainLp Ω w.toLp⟫_ℝ = ‖w_Ω‖ := by
      change ⟪‖w_Ω‖⁻¹ • w_Ω, w_Ω⟫_ℝ = ‖w_Ω‖
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hw_Ω_norm_pos.ne', one_mul]
    linarith [hw_Ω_norm_pos, hpos, happ]
  exact ⟨hΩ_smooth, hΩ_bdd, hΩ_ne, hW_open, hW_ne, hW_ext,
    ⟨w, Ψ, v, hw_mem, hw_ne, hv_norm, hΨ_ker, hw_eq, hη_one, hvDual_ne⟩⟩

end SharpnessCounterexamples

end PaperLib.FractionalSobolev
