module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs

import PaperLib.Probability.SingularSPDE.WholeLineSHE.MartingaleProblem
import PaperLib.Probability.SingularSPDE.WholeLineSHE.MildExistence
import PaperLib.Probability.SingularSPDE.WholeLineSHE.MildToMartingale
import PaperLib.Probability.SingularSPDE.WholeLineSHE.MildUniqueness
import PaperLib.Probability.SingularSPDE.WholeLineSHE.MuellerPositivity
import PaperLib.Probability.SingularSPDE.WholeLineSHE.NarrowWedgeExistence
import PaperLib.Probability.SingularSPDE.WholeLineSHE.NarrowWedgeMartingale
import PaperLib.Probability.SingularSPDE.WholeLineSHE.NarrowWedgePositivity
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WholeLineMartingale

/-!
# Whole-Line 1D Multiplicative Stochastic Heat Equation, Mueller Positivity, and Cole–Hopf Height

Formalizes the 1D whole-line multiplicative stochastic heat equation (SHE)
$\partial_t \mathcal{Z} = \frac{\alpha}{2}\partial_{xx}\mathcal{Z} + \lambda \mathcal{Z}\,\xi$,
Walsh's mild Duhamel equation, the Bertini–Giacomin (1997) martingale problem, Mueller's (1991)
strict positivity theorem, and the Cole–Hopf logarithmic KPZ height process for continuous
sub-exponential initial data on $[0, T]$ and narrow-wedge ($\delta_0$) initial data on $(0, T]$.

## Main declarations

* Heat kernel & propagator (under standard Lean axioms): `lineHeatKernel`, `lineHeatPropagator`,
  `lineHeatKernel_pos`, `integral_lineHeatKernel`, `lineHeatKernel_convolution`,
  `lineHeatPropagator_exp`, `HasSubexpGrowth`.
* White noise, Walsh integral, mild SHE, & martingale problem (under standard Lean axioms):
  `posHalfLineSpaceTimeMeasure`, `IsLineSpaceTimeWhiteNoise`, `IsLinePredictableWalshIntegrand`,
  `IsLineWalshIntegralFor`, `HasExpGrowthBound`, `IsStrictPositivePath`, `restrictContinuousToPos`,
  `IsWholeLineMildSheSolution`, `IsNarrowWedgeMildSheSolution`, `IsAeMartingaleOn`,
  `lineSpatialPairing`, `sheLinearMartingale`, `sheQuadMartingale`,
  `IsWholeLineSheMartingaleSolution`, `IsNarrowWedgeSheMartingaleSolution`.
* Base cases (under standard Lean axioms) & sharpness witnesses:
  `isWholeLineMildSheSolution_zero_coupling_exp`,
  `isWholeLineSheMartingaleSolution_zero_coupling_exp`,
  `isNarrowWedgeMildSheSolution_zero_coupling`, `isWholeLineMildSheSolution_zero_init`,
  `isWholeLineSheMartingaleSolution_zero_init`, `zero_init_she_not_strictPositivePath`,
  `zero_diffusivity_compactBump_not_strictPositivePath`.
* Proved theorem & consequences under standard Lean axioms:
  `bertiniGiacomin_mueller_wholeLine_she`, `wholeLine_she_martingale_law_uniqueness`,
  `narrowWedge_she_martingale_law_uniqueness`, `wholeLineSheLaw`, `narrowWedgeSheLaw`,
  `narrowWedge_she_strict_positivity`, `coleHopfLogPathMap`,
  `coleHopf_height_wellDefined_of_wholeLine_she`, `coleHopf_height_wellDefined_of_narrowWedge_she`,
  `coleHopf_height_bounded_on_compact`, `narrowWedge_coleHopf_height_bounded_on_compact`.

## References

* Fei Pu, *Lower bound on spatial asymptotic of parabolic Anderson model with narrow wedge
  initial condition*, arXiv:2311.14243 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ContDiff Convolution

namespace ProbabilityTheory


/-! ### Canonical Proved Megatheorem: Bertini–Giacomin & Mueller Whole-Line SHE -/

section Megatheorem

/-- **Bertini–Giacomin & Mueller Whole-Line Multiplicative SHE Theorem** (Walsh 1986; Mueller 1991,
*Stochastics* 37, 225–245; Bertini–Giacomin 1997, *Comm. Math. Phys.* 183, 571–607): for any
$\alpha > 0$, $\lambda \in \mathbb{R}$, and $T > 0$, both continuous sub-exponential initial data
on $[0, T]$ and narrow-wedge ($\delta_0$) initial data on $(0, T]$ admit pathwise-unique mild
Itô–Walsh SHE solutions solving the Bertini–Giacomin martingale problem, whose path laws are
uniquely determined and which satisfy Mueller's strict positivity whenever $z_0 \ge 0,
z_0 \not\equiv 0$ (or for $\delta_0$). -/
theorem bertiniGiacomin_mueller_wholeLine_she.{u} (α lam T : ℝ) (hα : 0 < α) (hT : 0 < T) :
    (∀ z₀ : C(ℝ, ℝ), HasSubexpGrowth z₀ →
      (∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (ℱ : Filtration ℝ mΩ)
        (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ)
        (Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))),
        IsLineWalshIntegralFor μ ℱ T W J ∧ IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z) ∧
      (∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (ℱ : Filtration ℝ mΩ)
        (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ),
        IsLineWalshIntegralFor μ ℱ T W J →
        (∀ Z₁ Z₂ : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)),
          IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z₁ →
          IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z₂ → Z₁ =ᵐ[μ] Z₂) ∧
        ∀ Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)),
          IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z →
          IsWholeLineSheMartingaleSolution μ ℱ T α lam z₀ Z) ∧
      (∀ {Ω₁ Ω₂ : Type u} [mΩ₁ : MeasurableSpace Ω₁] [mΩ₂ : MeasurableSpace Ω₂]
        (μ₁ : Measure Ω₁) (ℱ₁ : Filtration ℝ mΩ₁) (Z₁ : Ω₁ → C(Icc (0 : ℝ) T, C(ℝ, ℝ)))
        (μ₂ : Measure Ω₂) (ℱ₂ : Filtration ℝ mΩ₂) (Z₂ : Ω₂ → C(Icc (0 : ℝ) T, C(ℝ, ℝ))),
        IsWholeLineSheMartingaleSolution μ₁ ℱ₁ T α lam z₀ Z₁ →
        IsWholeLineSheMartingaleSolution μ₂ ℱ₂ T α lam z₀ Z₂ →
        μ₁.map Z₁ = μ₂.map Z₂) ∧
      ((∀ x : ℝ, 0 ≤ z₀ x) → (∃ x₀ : ℝ, 0 < z₀ x₀) →
        ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (ℱ : Filtration ℝ mΩ)
          (Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))),
          IsWholeLineSheMartingaleSolution μ ℱ T α lam z₀ Z →
          ∀ᵐ om ∂μ, IsStrictPositivePath (restrictContinuousToPos T (Z om)))) ∧
    (∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (ℱ : Filtration ℝ mΩ)
      (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ)
      (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))),
      IsLineWalshIntegralFor μ ℱ T W J ∧ IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z) ∧
    (∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (ℱ : Filtration ℝ mΩ)
      (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ),
      IsLineWalshIntegralFor μ ℱ T W J →
      (∀ Z₁ Z₂ : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)),
        IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z₁ →
        IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z₂ → Z₁ =ᵐ[μ] Z₂) ∧
      ∀ Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)),
        IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z →
        IsNarrowWedgeSheMartingaleSolution μ ℱ T α lam Z) ∧
    (∀ {Ω₁ Ω₂ : Type u} [mΩ₁ : MeasurableSpace Ω₁] [mΩ₂ : MeasurableSpace Ω₂]
      (μ₁ : Measure Ω₁) (ℱ₁ : Filtration ℝ mΩ₁) (Z₁ : Ω₁ → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)))
      (μ₂ : Measure Ω₂) (ℱ₂ : Filtration ℝ mΩ₂) (Z₂ : Ω₂ → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))),
      IsNarrowWedgeSheMartingaleSolution μ₁ ℱ₁ T α lam Z₁ →
      IsNarrowWedgeSheMartingaleSolution μ₂ ℱ₂ T α lam Z₂ →
      μ₁.map Z₁ = μ₂.map Z₂) ∧
    ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (ℱ : Filtration ℝ mΩ)
      (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))),
      IsNarrowWedgeSheMartingaleSolution μ ℱ T α lam Z →
      ∀ᵐ om ∂μ, IsStrictPositivePath (Z om) := by
  refine ⟨fun z₀ hz₀ ↦ ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨Ω, mΩ, μ, _, ℱ, W, J, Z, hJ, hZ⟩ := exists_wholeLineMildShe.{u} (lam := lam) hα hT hz₀
    exact ⟨Ω, mΩ, μ, ℱ, W, J, Z, hJ, hZ⟩
  · intro Ω mΩ μ ℱ W J hJ
    exact ⟨fun Z₁ Z₂ hZ₁ hZ₂ ↦ wholeLineMildShe_pathwise_unique hα hT hJ hZ₁ hZ₂,
      fun Z hZ ↦ hZ.toMartingaleSolution hα hT hJ hz₀⟩
  · intro Ω₁ Ω₂ mΩ₁ mΩ₂ μ₁ ℱ₁ Z₁ μ₂ ℱ₂ Z₂ hZ₁ hZ₂
    exact wholeLineSheMartingale_law_unique hα hT hz₀ hZ₁ hZ₂
  · intro hz₀_nn hz₀_pos Ω mΩ μ ℱ Z hZ
    exact wholeLineSheMartingale_strict_positivity.{u} hα hT hz₀ hz₀_nn hz₀_pos μ ℱ Z hZ
  · obtain ⟨Ω, mΩ, μ, _, ℱ, W, J, Z, hJ, hZ⟩ := exists_narrowWedgeMildShe.{u} (lam := lam) hα hT
    exact ⟨Ω, mΩ, μ, ℱ, W, J, Z, hJ, hZ⟩
  · intro Ω mΩ μ ℱ W J hJ
    exact ⟨fun Z₁ Z₂ hZ₁ hZ₂ ↦ narrowWedgeMildShe_pathwise_unique hα hT hJ hZ₁ hZ₂,
      fun Z hZ ↦ hZ.toMartingaleSolution hα hT hJ⟩
  · intro Ω₁ Ω₂ mΩ₁ mΩ₂ μ₁ ℱ₁ Z₁ μ₂ ℱ₂ Z₂ hZ₁ hZ₂
    exact narrowWedgeSheMartingale_law_unique hα hT hZ₁ hZ₂
  · intro Ω mΩ μ ℱ Z hZ
    exact narrowWedgeSheMartingale_strict_positivity.{u} hα hT μ ℱ Z hZ

end Megatheorem

/-! ### Cole–Hopf Logarithmic Height Map and `` Consequences -/

section ColeHopfMapStandardAxioms

/-- Subset of everywhere strictly positive paths $F \in C(X, C(\mathbb{R}))$. -/
def strictlyPosPathSet (X : Type*) [TopologicalSpace X] : Set C(X, C(ℝ, ℝ)) :=
  {F | ∀ (t : X) (x : ℝ), 0 < F t x}

/-- Membership characterization of `strictlyPosPathSet`. -/
@[simp, grind =] lemma mem_strictlyPosPathSet_iff {X : Type*} [TopologicalSpace X]
    (F : C(X, C(ℝ, ℝ))) : F ∈ strictlyPosPathSet X ↔ ∀ (t : X) (x : ℝ), 0 < F t x := Iff.rfl

/-- Cole–Hopf logarithmic height path map $F \mapsto ((t, x) \mapsto \lambda^{-1}\log F_t(x))$
on `ProbabilityTheory.strictlyPosPathSet`, extended by $0$ outside it. -/
noncomputable def coleHopfLogPathMap {X : Type*} [TopologicalSpace X] (lam : ℝ)
    (F : C(X, C(ℝ, ℝ))) : C(X, C(ℝ, ℝ)) := by
  classical
  exact if hF : F ∈ strictlyPosPathSet X then
    ContinuousMap.curry ⟨fun p : X × ℝ ↦ lam⁻¹ * Real.log (F.uncurry p),
      continuous_const.mul
        (Real.continuousOn_log.comp_continuous F.uncurry.continuous fun p ↦ (hF p.1 p.2).ne')⟩
  else 0

/-- Evaluation of `coleHopfLogPathMap` on strictly positive paths. -/
@[simp, grind =] lemma coleHopfLogPathMap_apply_of_pos {X : Type*} [TopologicalSpace X] (lam : ℝ)
    {F : C(X, C(ℝ, ℝ))} (hF : F ∈ strictlyPosPathSet X) (t : X) (x : ℝ) :
    coleHopfLogPathMap lam F t x = lam⁻¹ * Real.log (F t x) := by
  dsimp only [coleHopfLogPathMap]; rw [dite_eq_left hF, ContinuousMap.curry_apply]; rfl

/-- Evaluation of `coleHopfLogPathMap` outside `strictlyPosPathSet` (extended by $0$). -/
@[simp, grind =] lemma coleHopfLogPathMap_apply_of_notMem {X : Type*} [TopologicalSpace X]
    (lam : ℝ) {F : C(X, C(ℝ, ℝ))} (hF : F ∉ strictlyPosPathSet X) (t : X) (x : ℝ) :
    coleHopfLogPathMap lam F t x = 0 := by
  dsimp only [coleHopfLogPathMap]; rw [dite_eq_right hF]; rfl

private lemma measurableSet_strictlyPosPathSet {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X]
    (hexh : ∃ A : ℕ → Set X, (∀ k, IsCompact (A k)) ∧ ⋃ k, A k = univ) :
    MeasurableSet (strictlyPosPathSet X) := by
  rcases hexh with ⟨A, hA_cpt, hA_cov⟩
  let K : ℕ × ℕ → Set (X × ℝ) := fun kj ↦ A kj.1 ×ˢ Icc (-(kj.2 + 1 : ℝ)) (kj.2 + 1)
  have hK_meas : ∀ kj, MeasurableSet {F : C(X, C(ℝ, ℝ)) | ∀ p ∈ K kj, 0 < F p.1 p.2} := fun kj ↦ by
    rcases (K kj).eq_empty_or_nonempty with h_emp | h_ne
    · simp [h_emp]
    · obtain ⟨Q, hQ_cnt, hQ_dense⟩ := TopologicalSpace.exists_countable_dense (K kj)
      have heq : {F : C(X, C(ℝ, ℝ)) | ∀ p ∈ K kj, 0 < F p.1 p.2} =
          ⋃ m : ℕ, ⋂ q ∈ Q, {F : C(X, C(ℝ, ℝ)) | ((m : ℝ) + 1)⁻¹ ≤ F q.val.1 q.val.2} := by
        ext F; simp only [mem_ofPred, mem_iUnion, mem_iInter]; constructor
        · intro hF
          obtain ⟨p₀, hp₀, hmin⟩ := ((hA_cpt kj.1).prod isCompact_Icc).exists_isMinOn
            h_ne F.uncurry.continuous.continuousOn
          obtain ⟨m, hm⟩ := exists_nat_gt (F p₀.1 p₀.2)⁻¹
          exact ⟨m, fun q _ ↦ ((inv_le_comm₀ (by positivity) (hF p₀ hp₀)).mpr
            (hm.le.trans (by linarith))).trans (hmin q.property)⟩
        · rintro ⟨m, hm⟩ p hp
          have hcl : IsClosed {q : K kj | ((m : ℝ) + 1)⁻¹ ≤ F q.val.1 q.val.2} :=
            isClosed_le continuous_const (F.uncurry.continuous.comp continuous_subtypeVal)
          have hall : (⟨p, hp⟩ : K kj) ∈ closure Q := by rw [hQ_dense.closure_eq]; trivial
          exact (show 0 < ((m : ℝ) + 1)⁻¹ by positivity).trans_le
            (hcl.closure_subset_iff.mpr (fun q hq ↦ hm q hq) hall)
      rw [heq]; refine MeasurableSet.iUnion fun m ↦ MeasurableSet.biInter hQ_cnt fun q _ ↦ ?_
      exact (isClosed_le continuous_const
        ((continuous_eval_const q.val.2).comp (continuous_eval_const q.val.1))).measurableSet
  have hcov : strictlyPosPathSet X =
      ⋂ kj : ℕ × ℕ, {F : C(X, C(ℝ, ℝ)) | ∀ p ∈ K kj, 0 < F p.1 p.2} := by
    ext F; simp only [mem_strictlyPosPathSet_iff, mem_iInter, mem_ofPred]
    refine ⟨fun hF _ p _ ↦ hF p.1 p.2, fun hF t x ↦ ?_⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hA_cov ▸ mem_univ t)
    obtain ⟨j, hj⟩ := exists_nat_gt |x|
    exact hF (k, j) (t, x) ⟨hk, abs_le.mp (hj.le.trans (by linarith))⟩
  rw [hcov]; exact MeasurableSet.iInter hK_meas

private lemma measurable_coleHopfLogPathMap {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [LocallyCompactSpace X] (lam : ℝ)
    (hexh : ∃ A : ℕ → Set X, (∀ k, IsCompact (A k)) ∧ ⋃ k, A k = univ) :
    Measurable (coleHopfLogPathMap (X := X) lam) := by
  have hs := measurableSet_strictlyPosPathSet hexh
  rw [ContinuousMap.measurable_iff_eval]; intro t; rw [ContinuousMap.measurable_iff_eval]; intro x
  have heq : (fun F : C(X, C(ℝ, ℝ)) ↦ coleHopfLogPathMap lam F t x) =
      (strictlyPosPathSet X).indicator fun F ↦ lam⁻¹ * Real.log (F t x) := by
    ext F; by_cases hF : F ∈ strictlyPosPathSet X
    · rw [indicator_of_mem hF, coleHopfLogPathMap_apply_of_pos lam hF]
    · rw [indicator_of_notMem hF, coleHopfLogPathMap_apply_of_notMem lam hF]
  rw [heq]
  exact (measurable_const.mul (Real.measurable_log.comp
    ((continuous_eval_const x).comp (continuous_eval_const t)).measurable)).indicator hs

private lemma compactExhaustion_Ioc {T : ℝ} (hT : 0 < T) :
    ∃ A : ℕ → Set (Ioc (0 : ℝ) T), (∀ k, IsCompact (A k)) ∧ ⋃ k, A k = univ := by
  refine ⟨fun k ↦ Set.range (fun s : Icc (T / (k + 1 : ℝ)) T ↦
      (⟨s.val, ⟨(div_pos hT (by positivity)).trans_le s.property.1, s.property.2⟩⟩ : Ioc
          (0 : ℝ) T)),
    fun k ↦ isCompact_range (by fun_prop), eq_univ_iff_forall.mpr fun t ↦ mem_iUnion.mpr ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (T / t.val)
  exact ⟨k, ⟨t.val, (div_le_iff₀ (by positivity)).mpr
    (((div_lt_iff₀ t.property.1).mp (hk.trans (lt_add_one (k : ℝ)))).le.trans_eq (mul_comm _ _)),
    t.property.2⟩, Subtype.ext rfl⟩

private lemma coleHopf_wellDefined_of_ae_mem {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [SecondCountableTopology X] [LocallyCompactSpace X] {μ : Measure Ω} {lam : ℝ} (hlam : lam ≠ 0)
    (hexh : ∃ A : ℕ → Set X, (∀ k, IsCompact (A k)) ∧ ⋃ k, A k = univ)
    {Z : Ω → C(X, C(ℝ, ℝ))} (hZm : Measurable Z) (hpos : ∀ᵐ om ∂μ, Z om ∈ strictlyPosPathSet X) :
    ∃ h : Ω → C(X, C(ℝ, ℝ)), Measurable h ∧ ∀ᵐ om ∂μ, ∀ (t : X) (x : ℝ),
      h om t x = lam⁻¹ * Real.log (Z om t x) ∧ Real.exp (lam * h om t x) = Z om t x := by
  refine ⟨coleHopfLogPathMap lam ∘ Z, (measurable_coleHopfLogPathMap lam hexh).comp hZm, ?_⟩
  filter_upwards [hpos] with om hmem t x
  have hval := coleHopfLogPathMap_apply_of_pos lam hmem t x
  exact ⟨hval, by
    rw [Function.comp_apply, hval, ← mul_assoc, mul_inv_cancel₀ hlam, one_mul,
      Real.exp_log (hmem t x)]⟩

private lemma coleHopf_bounded_of_ae_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T lam : ℝ} (hlam : lam ≠ 0) {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hpos : ∀ᵐ om ∂μ, IsStrictPositivePath (Z om)) :
    ∀ᵐ om ∂μ, ∀ (δ M : ℝ), 0 < δ → δ ≤ T → 0 < M →
      ∃ B ≥ (0 : ℝ), ∀ (t : Ioc (0 : ℝ) T), δ ≤ t.val → ∀ x ∈ Icc (-M) M,
        |lam⁻¹ * Real.log (Z om t x)| ≤ B ∧
          Real.exp (lam * (lam⁻¹ * Real.log (Z om t x))) = Z om t x := by
  filter_upwards [hpos] with om hom δ M hδ _ _
  let ι : Icc δ T → Ioc (0 : ℝ) T := fun s ↦ ⟨s.val, hδ.trans_le s.property.1, s.property.2⟩
  let g : Icc δ T × Icc (-M) M → ℝ :=
      fun p ↦ (coleHopfLogPathMap lam (Z om)).uncurry (ι p.1, p.2.val)
  have hg : Continuous g := (coleHopfLogPathMap lam (Z om)).uncurry.continuous.comp (by fun_prop)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t ht x hx ↦ ?_⟩
  have hle := hC (⟨t.val, ht, t.property.2⟩, ⟨x, hx⟩) (mem_univ _)
  have hval := coleHopfLogPathMap_apply_of_pos lam hom.1 t x
  refine ⟨(by simpa [Real.norm_eq_abs, g, ι, hval] using hle :
    |lam⁻¹ * Real.log (Z om t x)| ≤ C).trans (le_max_left _ _), ?_⟩
  rw [← mul_assoc, mul_inv_cancel₀ hlam, one_mul, Real.exp_log (hom.1 t x)]

end ColeHopfMapStandardAxioms

section MegatheoremCorollaries

/-- Martingale-problem law uniqueness for the whole-line SHE on $C([0, T], C(\mathbb{R}))$. -/
theorem wholeLine_she_martingale_law_uniqueness.{u} {α lam T : ℝ}
    (hα : 0 < α) (hT : 0 < T) {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀)
    {Ω₁ Ω₂ : Type u} [mΩ₁ : MeasurableSpace Ω₁] [mΩ₂ : MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {ℱ₁ : Filtration ℝ mΩ₁} {Z₁ : Ω₁ → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    {μ₂ : Measure Ω₂} {ℱ₂ : Filtration ℝ mΩ₂} {Z₂ : Ω₂ → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ₁ : IsWholeLineSheMartingaleSolution μ₁ ℱ₁ T α lam z₀ Z₁)
    (hZ₂ : IsWholeLineSheMartingaleSolution μ₂ ℱ₂ T α lam z₀ Z₂) : μ₁.map Z₁ = μ₂.map Z₂ :=
  ((bertiniGiacomin_mueller_wholeLine_she.{u} α lam T hα hT).1 z₀ hz₀).2.2.1
    μ₁ ℱ₁ Z₁ μ₂ ℱ₂ Z₂ hZ₁ hZ₂

/-- Existence of a whole-line SHE martingale-problem solution for continuous sub-exponential
initial data. -/
theorem exists_wholeLineSheMartingaleSolution.{u} {α T : ℝ} (hα : 0 < α)
    (lam : ℝ) (hT : 0 < T) {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀) :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (ℱ : Filtration ℝ mΩ)
      (Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))), IsWholeLineSheMartingaleSolution μ ℱ T α lam z₀ Z := by
  obtain ⟨⟨Ω, mΩ, μ, ℱ, W, J, Z, hJ, hmild⟩, hmp, _⟩ :=
    (bertiniGiacomin_mueller_wholeLine_she.{u} α lam T hα hT).1 z₀ hz₀
  exact ⟨Ω, mΩ, μ, ℱ, Z, (hmp μ ℱ W J hJ).2 Z hmild⟩

/-- Unique Borel probability law on $C([0, T], C(\mathbb{R}))$ of the continuum whole-line SHE. -/
noncomputable def wholeLineSheLaw {α T : ℝ} (hα : 0 < α) (lam : ℝ)
    (hT : 0 < T) {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀) :
    ProbabilityMeasure C(Icc (0 : ℝ) T, C(ℝ, ℝ)) :=
  let hex := exists_wholeLineSheMartingaleSolution.{0} hα lam hT hz₀
  let mΩ := hex.choose_spec.choose; let μ := hex.choose_spec.choose_spec.choose
  let Z := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let hsol := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  ⟨@Measure.map _ _ mΩ _ Z μ, (Measure.isProbabilityMeasure_map_iff
    (@Measurable.aemeasurable _ _ mΩ _ Z μ hsol.measurable)).mpr hsol.isProbabilityMeasure⟩

/-- Every whole-line SHE martingale solution has path law equal to `wholeLineSheLaw`. -/
theorem wholeLineSheLaw_eq_map {α T : ℝ} (hα : 0 < α) (lam : ℝ)
    (hT : 0 < T) {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀) {Ω : Type} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsWholeLineSheMartingaleSolution μ ℱ T α lam z₀ Z) :
    (wholeLineSheLaw hα lam hT hz₀ : Measure C(Icc (0 : ℝ) T, C(ℝ, ℝ))) = μ.map Z := by
  let hex := exists_wholeLineSheMartingaleSolution.{0} hα lam hT hz₀
  exact @wholeLine_she_martingale_law_uniqueness.{0} α lam T hα hT z₀ hz₀
    hex.choose Ω hex.choose_spec.choose mΩ _ _ _ μ ℱ Z
    hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec hZ

/-- Martingale-problem law uniqueness for the narrow-wedge ($\delta_0$) SHE. -/
theorem narrowWedge_she_martingale_law_uniqueness.{u} {α lam T : ℝ}
    (hα : 0 < α) (hT : 0 < T)
    {Ω₁ Ω₂ : Type u} [mΩ₁ : MeasurableSpace Ω₁] [mΩ₂ : MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {ℱ₁ : Filtration ℝ mΩ₁} {Z₁ : Ω₁ → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    {μ₂ : Measure Ω₂} {ℱ₂ : Filtration ℝ mΩ₂} {Z₂ : Ω₂ → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ₁ : IsNarrowWedgeSheMartingaleSolution μ₁ ℱ₁ T α lam Z₁)
    (hZ₂ : IsNarrowWedgeSheMartingaleSolution μ₂ ℱ₂ T α lam Z₂) : μ₁.map Z₁ = μ₂.map Z₂ :=
  (bertiniGiacomin_mueller_wholeLine_she.{u} α lam T hα hT).2.2.2.1 μ₁ ℱ₁ Z₁ μ₂ ℱ₂ Z₂ hZ₁ hZ₂

/-- Existence of a narrow-wedge ($\delta_0$) SHE martingale-problem solution on $(0, T]$. -/
theorem exists_narrowWedgeSheMartingaleSolution.{u} {α T : ℝ} (hα : 0 < α)
    (lam : ℝ) (hT : 0 < T) :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (ℱ : Filtration ℝ mΩ)
      (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))), IsNarrowWedgeSheMartingaleSolution μ ℱ T α lam Z := by
  obtain ⟨⟨Ω, mΩ, μ, ℱ, W, J, Z, hJ, hmild⟩, hmp, _⟩ :=
    (bertiniGiacomin_mueller_wholeLine_she.{u} α lam T hα hT).2
  exact ⟨Ω, mΩ, μ, ℱ, Z, (hmp μ ℱ W J hJ).2 Z hmild⟩

/-- Unique Borel probability law on $C((0, T], C(\mathbb{R}))$ of the narrow-wedge SHE. -/
noncomputable def narrowWedgeSheLaw {α T : ℝ} (hα : 0 < α) (lam : ℝ)
    (hT : 0 < T) : ProbabilityMeasure C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) :=
  let hex := exists_narrowWedgeSheMartingaleSolution.{0} hα lam hT
  let mΩ := hex.choose_spec.choose; let μ := hex.choose_spec.choose_spec.choose
  let Z := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let hsol := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  ⟨@Measure.map _ _ mΩ _ Z μ, (Measure.isProbabilityMeasure_map_iff
    (@Measurable.aemeasurable _ _ mΩ _ Z μ hsol.measurable)).mpr hsol.isProbabilityMeasure⟩

/-- Every narrow-wedge SHE martingale solution has path law equal to `narrowWedgeSheLaw`. -/
theorem narrowWedgeSheLaw_eq_map {α T : ℝ} (hα : 0 < α) (lam : ℝ)
    (hT : 0 < T) {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZ : IsNarrowWedgeSheMartingaleSolution μ ℱ T α lam Z) :
    (narrowWedgeSheLaw hα lam hT : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) = μ.map Z := by
  let hex := exists_narrowWedgeSheMartingaleSolution.{0} hα lam hT
  exact @narrowWedge_she_martingale_law_uniqueness.{0} α lam T hα hT
    hex.choose Ω hex.choose_spec.choose mΩ _ _ _ μ ℱ Z
    hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec hZ

/-- Mueller strict positivity for narrow-wedge whole-line SHE martingale solutions. -/
theorem narrowWedge_she_strict_positivity.{u} {α lam T : ℝ} (hα : 0 < α)
    (hT : 0 < T) {Ω : Type u} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZ : IsNarrowWedgeSheMartingaleSolution μ ℱ T α lam Z) :
    ∀ᵐ om ∂μ, IsStrictPositivePath (Z om) :=
  (bertiniGiacomin_mueller_wholeLine_she.{u} α lam T hα hT).2.2.2.2 μ ℱ Z hZ

/-- **Cole–Hopf KPZ height on $[0, T]$** for strictly positive initial data $z_0 > 0$. -/
theorem coleHopf_height_wellDefined_of_wholeLine_she_pos.{u} {α lam T : ℝ}
    (hα : 0 < α) (hlam : lam ≠ 0) (hT : 0 < T) {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀)
    (hz₀_pos : ∀ x : ℝ, 0 < z₀ x) {Ω : Type u} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsWholeLineSheMartingaleSolution μ ℱ T α lam z₀ Z) :
    ∃ h : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)), Measurable h ∧ ∀ᵐ om ∂μ, ∀ (t : Icc (0 : ℝ) T) (x : ℝ),
      h om t x = lam⁻¹ * Real.log (Z om t x) ∧ Real.exp (lam * h om t x) = Z om t x := by
  refine coleHopf_wellDefined_of_ae_mem hlam
    ⟨fun _ ↦ univ, fun _ ↦ isCompact_univ, iUnion_const univ⟩ hZ.measurable ?_
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
  filter_upwards [((bertiniGiacomin_mueller_wholeLine_she.{u} α lam T hα hT).1 z₀ hz₀).2.2.2
    (fun x ↦ (hz₀_pos x).le) ⟨0, hz₀_pos 0⟩ μ ℱ Z hZ, hZ.init h0] with om hpos hinit s y
  rcases eq_or_lt_of_le s.property.1 with hs0 | hs_pos
  · rw [show s = ⟨0, h0⟩ from Subtype.ext hs0.symm, hinit]; exact hz₀_pos y
  · exact hpos.1 ⟨s.val, hs_pos, s.property.2⟩ y

/-- **Cole–Hopf KPZ height on $(0, T]$** for nonnegative nontrivial initial data $z_0$. -/
theorem coleHopf_height_wellDefined_of_wholeLine_she.{u} {α lam T : ℝ}
    (hα : 0 < α) (hlam : lam ≠ 0) (hT : 0 < T) {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀)
    (hz₀_nn : ∀ x : ℝ, 0 ≤ z₀ x) (hz₀_ne : ∃ x₀ : ℝ, 0 < z₀ x₀) {Ω : Type u}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))} (hZ : IsWholeLineSheMartingaleSolution μ ℱ T α lam z₀ Z) :
    ∃ h : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)), Measurable h ∧ ∀ᵐ om ∂μ, ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      h om t x = lam⁻¹ * Real.log (Z om ⟨t.val, ⟨t.property.1.le, t.property.2⟩⟩ x) ∧
        Real.exp (lam * h om t x) = Z om ⟨t.val, ⟨t.property.1.le, t.property.2⟩⟩ x :=
  coleHopf_wellDefined_of_ae_mem hlam (compactExhaustion_Ioc hT)
    ((measurable_restrictContinuousToPos T).comp hZ.measurable)
    ((((bertiniGiacomin_mueller_wholeLine_she.{u} α lam T hα hT).1 z₀ hz₀).2.2.2
      hz₀_nn hz₀_ne μ ℱ Z hZ).mono fun _ h ↦ h.1)

/-- **Cole–Hopf KPZ height** for narrow-wedge ($\delta_0$) SHE on $(0, T] \times \mathbb{R}$. -/
theorem coleHopf_height_wellDefined_of_narrowWedge_she.{u} {α lam T : ℝ}
    (hα : 0 < α) (hlam : lam ≠ 0) (hT : 0 < T) {Ω : Type u} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsNarrowWedgeSheMartingaleSolution μ ℱ T α lam Z) :
    ∃ h : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)), Measurable h ∧ ∀ᵐ om ∂μ, ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      h om t x = lam⁻¹ * Real.log (Z om t x) ∧ Real.exp (lam * h om t x) = Z om t x :=
  coleHopf_wellDefined_of_ae_mem hlam (compactExhaustion_Ioc hT) hZ.measurable
    ((narrowWedge_she_strict_positivity hα hT hZ).mono fun _ h ↦ h.1)

/-- Compact-rectangle boundedness of the whole-line Cole–Hopf KPZ height ($\lambda \ne 0$). -/
theorem coleHopf_height_bounded_on_compact.{u} {α lam T : ℝ} (hα : 0 < α)
    (hlam : lam ≠ 0) (hT : 0 < T) {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀)
    (hz₀_nn : ∀ x : ℝ, 0 ≤ z₀ x) (hz₀_ne : ∃ x₀ : ℝ, 0 < z₀ x₀) {Ω : Type u}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))} (hZ : IsWholeLineSheMartingaleSolution μ ℱ T α lam z₀ Z) :
    ∀ᵐ om ∂μ, ∀ (δ M : ℝ), 0 < δ → δ ≤ T → 0 < M → ∃ B ≥ (0 : ℝ),
      ∀ (t : Ioc (0 : ℝ) T), δ ≤ t.val → ∀ x ∈ Icc (-M) M,
        |lam⁻¹ * Real.log (Z om ⟨t.val, ⟨t.property.1.le, t.property.2⟩⟩ x)| ≤ B ∧
          Real.exp (lam * (lam⁻¹ * Real.log (Z om ⟨t.val, ⟨t.property.1.le, t.property.2⟩⟩ x))) =
            Z om ⟨t.val, ⟨t.property.1.le, t.property.2⟩⟩ x :=
  coleHopf_bounded_of_ae_pos hlam (((bertiniGiacomin_mueller_wholeLine_she.{u} α lam T hα hT).1
    z₀ hz₀).2.2.2 hz₀_nn hz₀_ne μ ℱ Z hZ)

/-- Compact-rectangle boundedness of the narrow-wedge Cole–Hopf KPZ height ($\lambda \ne 0$). -/
theorem narrowWedge_coleHopf_height_bounded_on_compact.{u} {α lam T : ℝ}
    (hα : 0 < α) (hlam : lam ≠ 0) (hT : 0 < T) {Ω : Type u} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsNarrowWedgeSheMartingaleSolution μ ℱ T α lam Z) :
    ∀ᵐ om ∂μ, ∀ (δ M : ℝ), 0 < δ → δ ≤ T → 0 < M → ∃ B ≥ (0 : ℝ),
      ∀ (t : Ioc (0 : ℝ) T), δ ≤ t.val → ∀ x ∈ Icc (-M) M,
        |lam⁻¹ * Real.log (Z om t x)| ≤ B ∧
          Real.exp (lam * (lam⁻¹ * Real.log (Z om t x))) = Z om t x :=
  coleHopf_bounded_of_ae_pos hlam (narrowWedge_she_strict_positivity hα hT hZ)

end MegatheoremCorollaries

end ProbabilityTheory
