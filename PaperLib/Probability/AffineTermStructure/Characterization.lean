module

public import PaperLib.Probability.AffineTermStructure.Riccati

import PaperLib.Probability.AffineTermStructure.RiccatiLevy.GeneratorRecovery
import PaperLib.Probability.AffineTermStructure.RiccatiLevy.PathRealization
import Mathlib.Topology.MetricSpace.Basic

/-!
# Characterization and Realization Theorems for Conservative CBI Processes

This module formalizes,
proving the characterization and realization theorems of Kawazu–Watanabe (1971),
Filipović (2001), Dawson–Li (2006, 2012), and Fu–Li (2010) on the canonical carriers of
`PaperLib.Probability.AffineTermStructure.Mechanisms`,
`PaperLib.Probability.AffineTermStructure.Basic`, and
`PaperLib.Probability.AffineTermStructure.Riccati`:

1. **Stochastic continuity and Feller regularity predicates**:
   `IsStochasticallyContinuousNonnegMarkov` and `IsFellerNonnegMarkov`, together with deterministic
   affine positive base-case witnesses (`isStochasticallyContinuousNonnegMarkov_detAffineRate`,
   `isFellerNonnegMarkov_detAffineRate`) and a Feller decay sharpness counterexample
   (`not_isFellerNonnegMarkov_const_zero`).
2. **Characterization and realization theorems**:
   * `filipovic_affine_bond_market_iff_cbi`: equivalence between affine bond markets (with true
     martingale discounted bonds) and conservative CBI families for stochastically continuous,
     Feller nonnegative càdlàg Markov families, with unique parameter recovery.
   * `dawson_li_conservative_cbi_realization`: existence of a stochastically continuous, Feller
     conservative CBI family generating an affine bond market for every conservative admissible
     `CBIParams`.
3. **Corollaries**:
   * `exists_conservativeCBIFamily_of_cbiParams` and
     `exists_martingale_discountedBondProcess_of_cbiParams`.

## Main declarations

* `ProbabilityTheory.IsStochasticallyContinuousNonnegMarkov`,
  `ProbabilityTheory.IsFellerNonnegMarkov`,
  `ProbabilityTheory.isStochasticallyContinuousNonnegMarkov_detAffineRate`,
  `ProbabilityTheory.isFellerNonnegMarkov_detAffineRate`,
  `ProbabilityTheory.not_isFellerNonnegMarkov_const_zero`.
* `ProbabilityTheory.filipovic_affine_bond_market_iff_cbi`,
  `ProbabilityTheory.dawson_li_conservative_cbi_realization`,
  `ProbabilityTheory.exists_conservativeCBIFamily_of_cbiParams`,
  `ProbabilityTheory.exists_martingale_discountedBondProcess_of_cbiParams`.

## References

* Michał Barski, Rafał Łochowski, *Affine term structure models driven by independent Lévy
  processes*, arXiv:2402.07503 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Stochastic Continuity, Feller Regularity, and Witnesses (under standard Lean axioms) -/

/-- Stochastic continuity at $t = 0^+$ for a nonnegative Markov family: for every $x \ge 0$ and
$\varepsilon > 0$, $\lim_{t \downarrow 0} P_x(|R_t - x| > \varepsilon) = 0$. -/
def IsStochasticallyContinuousNonnegMarkov {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : ℝ → Measure Ω) (R : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃ε : ℝ⦄, 0 < ε →
    Tendsto (fun t : ℝ≥0 ↦ (P x) {ω : Ω | ε < |R t ω - x|}) (𝓝[>] 0) (𝓝 0)

lemma isStochasticallyContinuousNonnegMarkov_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : ℝ → Measure Ω) (R : ℝ≥0 → Ω → ℝ) :
    IsStochasticallyContinuousNonnegMarkov P R =
      (∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃ε : ℝ⦄, 0 < ε →
        Tendsto (fun t : ℝ≥0 ↦ (P x) {ω : Ω | ε < |R t ω - x|}) (𝓝[>] 0) (𝓝 0)) := by
  rfl

@[simp, grind =]
lemma isStochasticallyContinuousNonnegMarkov_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ} :
    IsStochasticallyContinuousNonnegMarkov P R ↔
      ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃ε : ℝ⦄, 0 < ε →
        Tendsto (fun t : ℝ≥0 ↦ (P x) {ω : Ω | ε < |R t ω - x|}) (𝓝[>] 0) (𝓝 0) := Iff.rfl

/-- Kawazu–Watanabe and Filipović Feller regularity on $[0, \infty)$: for every $t \ge 0$ and
$g \in C_b(\mathbb{R})$, the transition semigroup $x \mapsto \mathbb{E}_{P_x}[g(R_t)]$ is
continuous on $[0, \infty)$ and maps decaying exponentials into functions vanishing at $+\infty$. -/
def IsFellerNonnegMarkov {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : ℝ → Measure Ω) (R : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ (t : ℝ≥0) (g : ℝ →ᵇ ℝ),
    ContinuousOn (fun x : ℝ ↦ ∫ ω, g (R t ω) ∂(P x)) (Ici 0)) ∧
  (∀ (t : ℝ≥0) ⦃lam : ℝ⦄, 0 < lam →
    Tendsto (fun x : ℝ ↦ ∫ ω, Real.exp (-lam * R t ω) ∂(P x)) atTop (𝓝 0))

lemma isFellerNonnegMarkov_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : ℝ → Measure Ω) (R : ℝ≥0 → Ω → ℝ) :
    IsFellerNonnegMarkov P R =
      ((∀ (t : ℝ≥0) (g : ℝ →ᵇ ℝ),
          ContinuousOn (fun x : ℝ ↦ ∫ ω, g (R t ω) ∂(P x)) (Ici 0)) ∧
        (∀ (t : ℝ≥0) ⦃lam : ℝ⦄, 0 < lam →
          Tendsto (fun x : ℝ ↦ ∫ ω, Real.exp (-lam * R t ω) ∂(P x)) atTop (𝓝 0))) := by
  rfl

@[simp, grind =]
lemma isFellerNonnegMarkov_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ} :
    IsFellerNonnegMarkov P R ↔
      (∀ (t : ℝ≥0) (g : ℝ →ᵇ ℝ),
        ContinuousOn (fun x : ℝ ↦ ∫ ω, g (R t ω) ∂(P x)) (Ici 0)) ∧
      (∀ (t : ℝ≥0) ⦃lam : ℝ⦄, 0 < lam →
        Tendsto (fun x : ℝ ↦ ∫ ω, Real.exp (-lam * R t ω) ∂(P x)) atTop (𝓝 0)) := Iff.rfl

/-- Base-case regularity witness: the deterministic affine short-rate family `detAffineRate a b`
under `Measure.dirac` is stochastically continuous at $t = 0^+$. -/
theorem isStochasticallyContinuousNonnegMarkov_detAffineRate (a b : ℝ) :
    IsStochasticallyContinuousNonnegMarkov Measure.dirac (detAffineRate a b) := by
  intro x _ ε hε
  have hcont : Continuous (fun t : ℝ≥0 ↦ detAffineRate a b t x) := by
    have heq : (fun t : ℝ≥0 ↦ detAffineRate a b t x) =
        fun t : ℝ≥0 ↦ Real.exp (a * (t : ℝ)) * x + b * expIntFactor a (t : ℝ) := by
      ext t; simp [detAffineTraj_def]
    rw [heq]
    exact ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
      continuous_const).add (continuous_const.mul
        ((continuous_expIntFactor a).comp NNReal.continuous_coe))
  have h0 : detAffineRate a b 0 x = x := by simp
  have hev : ∀ᶠ t : ℝ≥0 in 𝓝[>] 0,
      Measure.dirac x {ω : ℝ | ε < |detAffineRate a b t ω - x|} = 0 := by
    have hnear : ∀ᶠ t : ℝ≥0 in 𝓝[>] 0, |detAffineRate a b t x - x| < ε := by
      have ht0 : Tendsto (fun t : ℝ≥0 ↦ detAffineRate a b t x) (𝓝[>] 0) (𝓝 x) := by
        simpa [h0] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      exact (Metric.tendsto_nhds.mp ht0 ε hε).mono fun t ht ↦ by simpa [Real.dist_eq] using ht
    refine hnear.mono fun t ht ↦ ?_
    have hnot : x ∉ {ω : ℝ | ε < |detAffineRate a b t ω - x|} := not_lt.mpr ht.le
    have hms : MeasurableSet {ω : ℝ | ε < |detAffineRate a b t ω - x|} := by
      have hcont_ω : Continuous (fun ω : ℝ ↦ |detAffineRate a b t ω - x|) := by
        simp_rw [detAffineRate_apply, detAffineTraj_def]
        fun_prop
      exact measurableSet_lt measurable_const hcont_ω.measurable
    rw [Measure.dirac_apply' x hms, indicator_of_notMem hnot]
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- Base-case Feller witness: the deterministic affine short-rate family `detAffineRate a b` under
`Measure.dirac` satisfies `IsFellerNonnegMarkov` for all $a, b \in \mathbb{R}$. -/
theorem isFellerNonnegMarkov_detAffineRate (a b : ℝ) :
    IsFellerNonnegMarkov Measure.dirac (detAffineRate a b) := by
  refine ⟨fun t g ↦ ?_, fun t lam hlam ↦ ?_⟩
  · have hcont : Continuous (fun x : ℝ ↦ g (detAffineRate a b t x)) := by
      have heq : detAffineRate a b t =
          fun x : ℝ ↦ Real.exp (a * (t : ℝ)) * x + b * expIntFactor a (t : ℝ) :=
        funext fun x ↦ by simp [detAffineTraj_def]
      exact g.continuous.comp (heq ▸ ((continuous_const.mul continuous_id).add continuous_const))
    refine hcont.continuousOn.congr fun x _ ↦ ?_
    rw [integral_dirac]
  · have hc_pos : 0 < lam * Real.exp (a * (t : ℝ)) := mul_pos hlam (Real.exp_pos _)
    have hlin : Tendsto (fun x : ℝ ↦ -(lam * b * expIntFactor a (t : ℝ)) +
        (-(lam * Real.exp (a * (t : ℝ))) * x)) atTop atBot := by
      have hmul : Tendsto (fun x : ℝ ↦ -(lam * Real.exp (a * (t : ℝ))) * x) atTop atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc_pos) tendsto_id
      exact tendsto_const_nhds.add_atBot hmul
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-(lam * b * expIntFactor a (t : ℝ)) +
        (-(lam * Real.exp (a * (t : ℝ))) * x))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hlin
    refine hexp.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun x _ ↦ ?_)
    dsimp only
    rw [integral_dirac, detAffineRate_apply, detAffineTraj_def]
    congr 1; ring

/-- Hypothesis-sharpness counterexample for `IsFellerNonnegMarkov`: a state-independent constant
zero process $R_t(\omega) \equiv 0$ under `Measure.dirac` fails the Feller decay-at-infinity
condition because $\mathbb{E}_{\delta_x}[e^{-\lambda R_t}] = 1 \not\to 0$ as $x \to +\infty$. -/
theorem not_isFellerNonnegMarkov_const_zero :
    ¬ IsFellerNonnegMarkov Measure.dirac (fun (_ : ℝ≥0) (_ : ℝ) ↦ (0 : ℝ)) := by
  rintro ⟨_, hdecay⟩
  have hlim := hdecay 0 zero_lt_one
  have h1 : Tendsto (fun x : ℝ ↦ ∫ ω, Real.exp (-(1 : ℝ) * 0) ∂(Measure.dirac x))
      atTop (𝓝 1) := by
    simp
  exact one_ne_zero (tendsto_nhds_unique h1 hlim)

/-! ### 2. Characterization and Realization Theorems -/

/-- **Filipović and Kawazu–Watanabe Characterization of One-Factor Affine Bond Markets**
(D. Filipović, *A general characterization of one factor affine term structure models*, Finance
Stoch. 5 (2001), no. 3, 389–412; K. Kawazu and S. Watanabe, *Branching processes with immigration
and related limit theorems*, Theory Probab. Appl. 16 (1971), no. 1, 36–54):
let $((\mathcal{F}_t), P, R)$ be a stochastically continuous, Feller nonnegative càdlàg Markov
family. Then there exist $C^1$ functions $A, B$ on $[0, \infty)$ with $A(0) = B(0) = 0$ making
`discountedBondProcess R A B T` a true $(\mathcal{F}_t)$-martingale under every $P_x$ ($x \ge 0$,
$T \ge 0$) if and only if there exists an admissible parameter tuple `params : CBIParams` for
which `IsConservativeCBIFamily params ℱ P R` holds; moreover `params` is uniquely determined. -/
theorem filipovic_affine_bond_market_iff_cbi
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hmarkov : IsNonnegCadlagMarkovFamily ℱ P R)
    (hstoch : IsStochasticallyContinuousNonnegMarkov P R)
    (hfeller : IsFellerNonnegMarkov P R) :
    (∃ A B : ℝ → ℝ, ContDiffOn ℝ 1 A (Ici 0) ∧ ContDiffOn ℝ 1 B (Ici 0) ∧
      A 0 = 0 ∧ B 0 = 0 ∧
      ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0,
        Martingale (discountedBondProcess R A B T) ℱ (P x)) ↔
      ∃! params : CBIParams, IsConservativeCBIFamily params ℱ P R := by
  exact filipovic_affine_bond_market_iff_cbi_aux hmarkov hstoch hfeller.2

/-- **Dawson–Li and Fu–Li Realization of Conservative CBI Families**
(D. A. Dawson and Z. Li, *Skew convolution semigroups and affine Markov processes*, Ann. Probab.
34 (2006), no. 3, 1103–1142; Z. Fu and Z. Li, *Stochastic equations of non-negative processes
with jumps*, Stochastic Process. Appl. 120 (2010), no. 3, 306–330; D. A. Dawson and Z. Li,
*Stochastic equations, flows and measure-valued processes*, Ann. Probab. 40 (2012), no. 2,
813–857):
for every conservative admissible `params : CBIParams` (`params.IsConservative`), there exists a
filtered probability space and a stochastically continuous, Feller conservative CBI family
$((\mathcal{F}_t), P, R)$ with parameters `params` generating an affine bond market. -/
theorem dawson_li_conservative_cbi_realization.{u}
    {params : CBIParams} (hcons : params.IsConservative) :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
        (P : ℝ → Measure Ω) (R : ℝ≥0 → Ω → ℝ),
      IsConservativeCBIFamily params ℱ P R ∧
      IsStochasticallyContinuousNonnegMarkov P R ∧
      IsFellerNonnegMarkov P R ∧
      GeneratesAffineBondMarket ℱ P R := by
  exact dawson_li_conservative_cbi_realization_aux.{u} hcons

/-! ### 3. Realization Corollaries -/

/-- Every conservative admissible `params : CBIParams` is realized by a stochastically continuous,
Feller conservative CBI family. -/
theorem exists_conservativeCBIFamily_of_cbiParams.{u}
    {params : CBIParams} (hcons : params.IsConservative) :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
        (P : ℝ → Measure Ω) (R : ℝ≥0 → Ω → ℝ),
      IsConservativeCBIFamily params ℱ P R ∧
      IsStochasticallyContinuousNonnegMarkov P R ∧
      IsFellerNonnegMarkov P R := by
  obtain ⟨Ω, mΩ, ℱ, P, R, hCBI, hstoch, hfeller, _⟩ :=
    dawson_li_conservative_cbi_realization.{u} hcons
  exact ⟨Ω, mΩ, ℱ, P, R, hCBI, hstoch, hfeller⟩

/-- Every conservative admissible `params : CBIParams` admits a stochastically continuous, Feller
conservative CBI realization whose discounted bond processes along the canonical Riccati exponents
are true martingales under every $P_x$ ($x \ge 0$, $T \ge 0$). -/
theorem exists_martingale_discountedBondProcess_of_cbiParams.{u}
    {params : CBIParams} (hcons : params.IsConservative) :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
        (P : ℝ → Measure Ω) (R : ℝ≥0 → Ω → ℝ) (A B : ℝ → ℝ),
      IsConservativeCBIFamily params ℱ P R ∧
      IsStochasticallyContinuousNonnegMarkov P R ∧
      IsFellerNonnegMarkov P R ∧
      ContDiffOn ℝ 1 A (Ici 0) ∧ ContDiffOn ℝ 1 B (Ici 0) ∧
      A 0 = 0 ∧ B 0 = 0 ∧
      ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0,
        Martingale (discountedBondProcess R A B T) ℱ (P x) := by
  obtain ⟨Ω, mΩ, ℱ, P, R, hCBI, hstoch, hfeller, _⟩ :=
    dawson_li_conservative_cbi_realization.{u} hcons
  obtain ⟨A, B, hA_c1, hB_c1, hA0, hB0, hmart⟩ :=
    (filipovic_affine_bond_market_iff_cbi hCBI.markov hstoch hfeller).mpr
      ⟨params, hCBI, fun _ h' ↦ h'.params_unique hCBI⟩
  exact ⟨Ω, mΩ, ℱ, P, R, A, B, hCBI, hstoch, hfeller, hA_c1, hB_c1, hA0, hB0, hmart⟩

end ProbabilityTheory
