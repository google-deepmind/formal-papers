module

public import Mathlib.Probability.Kernel.Condexp

/-!
# Hilbert-Space Conditional Expectation Convergence and Regular Conditional Kernels

This module develops Hilbert-space and Banach-space conditional expectation orthogonality,
measure-preserving pullback equivariance, and monotone $L^2$ convergence of conditional
expectations along increasing sequences of sub-$\sigma$-algebras, together with regular conditional
probability disintegration on standard Borel spaces via `ProbabilityTheory.condExpKernel` and
concentration on countable families of sub-$\sigma$-algebra measurable sets.

## Main declarations

- `ProbabilityTheory.integral_condExp_inner_eq`,
  `ProbabilityTheory.integral_condExp_mul_eq`,
  `ProbabilityTheory.condExp_comp_measurePreserving`: $L^2$ self-adjointness and
  measure-preserving pullback equivariance of conditional expectations.
- `ProbabilityTheory.norm_condExpL2_sub_sq`,
  `ProbabilityTheory.eLpNorm_two_condExp_sub_condExp_eq_norm_condExpL2_sub`,
  `ProbabilityTheory.cauchySeq_condExpL2_monotone`,
  `ProbabilityTheory.tendsto_condExpL2_monotone`,
  `ProbabilityTheory.tendsto_eLpNorm_two_condExp_monotone`: Hilbert-space Pythagorean identity and
  monotone $L^2$ convergence of conditional expectations.
- `ProbabilityTheory.fiberIntegral_condExpKernel_ae_eq_self`,
  `ProbabilityTheory.condExpKernel_real_ae_eq_indicator`,
  `ProbabilityTheory.fiberIntegral_norm_sub_sq_condExpKernel_ae_eq_zero`,
  `ProbabilityTheory.fiberIntegral_sq_sub_condExpKernel_ae_eq_zero`,
  `ProbabilityTheory.ae_ae_eq_const_condExpKernel`,
  `ProbabilityTheory.ae_condExpKernel_atom_eq_one`,
  `ProbabilityTheory.tendsto_eLpNorm_two_fiberIntegral_condExpKernel_monotone`: fiberwise constancy,
  atom concentration, and monotone $L^2$ fiberwise convergence for regular conditional probability
  kernels.

## References

* Spyridon M. Tzaninis, Nikolaos D. Macheras, *A characterization of equivalent martingale
  probability measures in a mixed renewal risk model with applications in Risk Theory*,
  arXiv:2007.09051 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

section CondExpL2

open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace ProbabilityTheory

variable {X : Type*} [m₀ : MeasurableSpace X] {μ : Measure X}

/-- On a finite measure space $(X, \mathcal{M}_0, \mu)$ with a real Hilbert space $E$, for any
sub-$\sigma$-algebra $m \le \mathcal{M}_0$ and any $g, h \in \mathcal{L}^2(\mu; E)$ with $h$
$m$-almost everywhere strongly measurable,
$\int_X \langle \mu[g \mid m](x), h(x) \rangle\,\mathrm{d}\mu(x) =
\int_X \langle g(x), h(x) \rangle\,\mathrm{d}\mu(x)$. -/
theorem integral_condExp_inner_eq [IsFiniteMeasure μ] {m : MeasurableSpace X} (hm : m ≤ m₀)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {g h : X → E} (hg : MemLp g 2 μ) (hh : MemLp h 2 μ)
    (hh_meas : AEStronglyMeasurable[m] h μ) :
    ∫ x, ⟪μ[g | m] x, h x⟫ ∂μ = ∫ x, ⟪g x, h x⟫ ∂μ := by
  let u : X →₂[μ] E := hg.toLp g
  let v : X →₂[μ] E := hh.toLp h
  have hv_meas : AEStronglyMeasurable[m] (v : X → E) μ := hh_meas.congr hh.coeFn_toLp.symm
  have hinner : ⟪(condExpL2 E ℝ hm u : X →₂[μ] E), v⟫ = ⟪u, v⟫ :=
    inner_condExpL2_eq_inner_fun hm u v hv_meas
  rw [L2.inner_def, L2.inner_def] at hinner
  have hleft : ∫ x, ⟪(condExpL2 E ℝ hm u : X → E) x, (v : X → E) x⟫ ∂μ =
      ∫ x, ⟪μ[g | m] x, h x⟫ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hg.condExpL2_ae_eq_condExp (𝕜 := ℝ) hm, hh.coeFn_toLp] with x hxg hxh
    rw [hxg, hxh]
  have hright : ∫ x, ⟪(u : X → E) x, (v : X → E) x⟫ ∂μ = ∫ x, ⟪g x, h x⟫ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp, hh.coeFn_toLp] with x hxg hxh
    rw [hxg, hxh]
  rwa [hleft, hright] at hinner

/-- On a finite measure space $(X, \mathcal{M}_0, \mu)$, for any sub-$\sigma$-algebra
$m \le \mathcal{M}_0$ and any real-valued $g, h \in \mathcal{L}^2(\mu)$ with $h$ $m$-almost
everywhere strongly measurable,
$\int_X \mu[g \mid m](x)\, h(x)\,\mathrm{d}\mu(x) = \int_X g(x)\, h(x)\,\mathrm{d}\mu(x)$. -/
theorem integral_condExp_mul_eq [IsFiniteMeasure μ] {m : MeasurableSpace X} (hm : m ≤ m₀)
    {g h : X → ℝ} (hg : MemLp g 2 μ) (hh : MemLp h 2 μ)
    (hh_meas : AEStronglyMeasurable[m] h μ) :
    ∫ x, μ[g | m] x * h x ∂μ = ∫ x, g x * h x ∂μ := by
  have hpull : μ[g * h | m] =ᵐ[μ] μ[g | m] * h :=
    condExp_mul_of_aestronglyMeasurable_right hh_meas (hg.integrable_mul hh)
      (hg.integrable one_le_two)
  exact (integral_congr_ae hpull.symm).trans (integral_condExp hm)

/-- Pullback equivariance of Banach-space conditional expectation along a measure-preserving map
$T : X \to Y$ into a finite measure space $(Y, \mathcal{M}_Y, \nu)$: for any sub-$\sigma$-algebra
$m \le \mathcal{M}_Y$ and any Bochner integrable $f : Y \to E$,
$\nu[f \mid m] \circ T = \mu[f \circ T \mid T^{-1}(m)]$ $\mu$-almost everywhere. -/
theorem condExp_comp_measurePreserving {Y E : Type*} {m : MeasurableSpace Y}
    [mY : MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hm : m ≤ mY) {T : X → Y} (hT : MeasurePreserving T μ ν) {f : Y → E}
    (hf : Integrable f ν) :
    ν[f | m] ∘ T =ᵐ[μ] μ[f ∘ T | m.comap T] := by
  have : IsFiniteMeasure μ := ⟨by
    rw [← preimage_univ (f := T), hT.measure_preimage MeasurableSet.univ.nullMeasurableSet]
    exact measure_lt_top ν univ⟩
  have hmT : m.comap T ≤ m₀ := by
    rintro s ⟨t, ht, rfl⟩
    exact hT.measurable (hm t ht)
  have hmeas : StronglyMeasurable[m.comap T] (ν[f | m] ∘ T) :=
    stronglyMeasurable_condExp.comp_measurable (measurable_iff_comap_le.mpr le_rfl)
  refine ae_eq_condExp_of_forall_setIntegral_eq hmT (hT.integrable_comp_of_integrable hf)
    (fun _ _ _ ↦ (hT.integrable_comp_of_integrable integrable_condExp).integrableOn)
    (fun s hs _ ↦ ?_) hmeas.aestronglyMeasurable
  rcases hs with ⟨t, ht, rfl⟩
  have h1 : ∫ x in T ⁻¹' t, (ν[f | m] ∘ T) x ∂μ = ∫ y in t, ν[f | m] y ∂ν := by
    have hmap := setIntegral_map (hm t ht)
      (by rw [hT.map_eq]; exact (integrable_condExp (f := f) (m := m)).aestronglyMeasurable)
      hT.measurable.aemeasurable
    rwa [hT.map_eq, eq_comm] at hmap
  have h2 : ∫ x in T ⁻¹' t, (f ∘ T) x ∂μ = ∫ y in t, f y ∂ν := by
    have hmap := setIntegral_map (hm t ht) (by rw [hT.map_eq]; exact hf.aestronglyMeasurable)
      hT.measurable.aemeasurable
    rwa [hT.map_eq, eq_comm] at hmap
  rw [h1, h2, setIntegral_condExp hm hf ht]

/-- Pythagorean identity for nested $L^2(\mu; E)$ conditional expectation projections
$m_2 \le m_1 \le \mathcal{M}_0$ on a measure space $(X, \mathcal{M}_0, \mu)$ with a real Hilbert
space $E$: $\lVert P_1 z - P_2 z \rVert^2 = \lVert P_1 z \rVert^2 - \lVert P_2 z \rVert^2$. -/
theorem norm_condExpL2_sub_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {m₁ m₂ : MeasurableSpace X} (hm₁ : m₁ ≤ m₀) (hm₂ : m₂ ≤ m₀)
    (h₂₁ : m₂ ≤ m₁) (z : X →₂[μ] E) :
    ‖(condExpL2 E ℝ hm₁ z : X →₂[μ] E) - (condExpL2 E ℝ hm₂ z : X →₂[μ] E)‖ ^ 2 =
      ‖(condExpL2 E ℝ hm₁ z : X →₂[μ] E)‖ ^ 2 - ‖(condExpL2 E ℝ hm₂ z : X →₂[μ] E)‖ ^ 2 := by
  let y₁ : X →₂[μ] E := condExpL2 E ℝ hm₁ z
  let y₂ : X →₂[μ] E := condExpL2 E ℝ hm₂ z
  have hinner₁ : ⟪y₁, y₂⟫ = ⟪z, y₂⟫ :=
    inner_condExpL2_eq_inner_fun hm₁ z y₂ ((aestronglyMeasurable_condExpL2 hm₂ z).mono h₂₁)
  have hinner₂ : ⟪y₂, y₂⟫ = ⟪z, y₂⟫ :=
    inner_condExpL2_eq_inner_fun hm₂ z y₂ (aestronglyMeasurable_condExpL2 hm₂ z)
  rw [norm_sub_sq_real, hinner₁, ← hinner₂, real_inner_self_eq_norm_sq]
  ring

/-- On a finite measure space $(X, \mathcal{M}_0, \mu)$ with a real Hilbert space $E$, for any
sub-$\sigma$-algebras $m_1, m_2 \le \mathcal{M}_0$ and any $f \in \mathcal{L}^2(\mu; E)$, the
extended $L^2(\mu)$ norm of $\mu[f \mid m_1] - \mu[f \mid m_2]$ equals the $L^2(\mu; E)$ norm of
the difference of their $L^2$ conditional expectation projections. -/
theorem eLpNorm_two_condExp_sub_condExp_eq_norm_condExpL2_sub [IsFiniteMeasure μ]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {m₁ m₂ : MeasurableSpace X} (hm₁ : m₁ ≤ m₀) (hm₂ : m₂ ≤ m₀) {f : X → E}
    (hf : MemLp f 2 μ) :
    eLpNorm (μ[f | m₁] - μ[f | m₂]) 2 μ =
      ENNReal.ofReal ‖(condExpL2 E ℝ hm₁ (hf.toLp f) : X →₂[μ] E) -
        (condExpL2 E ℝ hm₂ (hf.toLp f) : X →₂[μ] E)‖ := by
  let z : X →₂[μ] E := hf.toLp f
  let u : X →₂[μ] E := (condExpL2 E ℝ hm₁ z : X →₂[μ] E) - (condExpL2 E ℝ hm₂ z : X →₂[μ] E)
  have hae : (u : X → E) =ᵐ[μ] μ[f | m₁] - μ[f | m₂] := by
    filter_upwards [Lp.coeFn_sub (condExpL2 E ℝ hm₁ z : X →₂[μ] E)
      (condExpL2 E ℝ hm₂ z : X →₂[μ] E), hf.condExpL2_ae_eq_condExp (𝕜 := ℝ) hm₁,
      hf.condExpL2_ae_eq_condExp (𝕜 := ℝ) hm₂] with x hx_sub hx1 hx2
    rw [hx_sub, Pi.sub_apply, Pi.sub_apply, hx1, hx2]
  rw [← eLpNorm_congr_ae hae, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u)]

/-- On a measure space $(X, \mathcal{M}_0, \mu)$ with a real Hilbert space $E$, for any monotone
nondecreasing sequence of sub-$\sigma$-algebras $\{A_n\}_{n \in \mathbb{N}}$ of $\mathcal{M}_0$ and
any $z \in L^2(\mu; E)$, the sequence $(P_{A_n} z)_{n \in \mathbb{N}}$ of $L^2$ conditional
expectations is Cauchy in $L^2(\mu; E)$. -/
theorem cauchySeq_condExpL2_monotone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {A : ℕ → MeasurableSpace X} (hA : ∀ n, A n ≤ m₀) (hmono : Monotone A)
    (z : X →₂[μ] E) :
    CauchySeq (fun n ↦ (condExpL2 E ℝ (hA n) z : X →₂[μ] E)) := by
  let y : ℕ → X →₂[μ] E := fun n ↦ condExpL2 E ℝ (hA n) z
  have hnorm_mono : Monotone (fun n ↦ ‖y n‖ ^ 2) := fun m n hmn ↦ by
    linarith [norm_condExpL2_sub_sq (hA n) (hA m) (hmono hmn) z, sq_nonneg ‖y n - y m‖]
  have hbdd : BddAbove (range (fun n ↦ ‖y n‖ ^ 2)) := by
    refine ⟨‖z‖ ^ 2, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg (y n)) (norm_condExpL2_coe_le (hA n) z) 2
  have hcauchy_sq := (tendsto_atTop_ciSup hnorm_mono hbdd).cauchySeq
  rw [Metric.cauchySeq_iff] at hcauchy_sq ⊢
  intro ε hε
  rcases hcauchy_sq (ε ^ 2) (sq_pos_of_pos hε) with ⟨N, hN⟩
  refine ⟨N, fun m hm n hn ↦ lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  have hdist : dist (y m) (y n) ^ 2 = |‖y m‖ ^ 2 - ‖y n‖ ^ 2| := by
    rw [dist_eq_norm]
    rcases le_total m n with hmn | hnm
    · rw [norm_sub_rev, norm_condExpL2_sub_sq (hA n) (hA m) (hmono hmn) z,
        abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hnorm_mono hmn))]
    · rw [norm_condExpL2_sub_sq (hA m) (hA n) (hmono hnm) z,
        abs_of_nonneg (sub_nonneg.2 (hnorm_mono hnm))]
  rw [hdist, ← Real.dist_eq]
  exact hN m hm n hn

/-- On a finite measure space $(X, \mathcal{M}_0, \mu)$ with a real Hilbert space $E$, for any
monotone nondecreasing sequence of sub-$\sigma$-algebras $\{A_n\}_{n \in \mathbb{N}}$ of
$\mathcal{M}_0$ and any $z \in L^2(\mu; E)$, the $L^2$ conditional expectations $P_{A_n} z$
converge in $L^2(\mu; E)$ to $P_{\bigvee_k A_k} z$. -/
theorem tendsto_condExpL2_monotone [IsFiniteMeasure μ] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {A : ℕ → MeasurableSpace X}
    (hA : ∀ n, A n ≤ m₀) (hmono : Monotone A) (z : X →₂[μ] E) :
    Tendsto (fun n ↦ (condExpL2 E ℝ (hA n) z : X →₂[μ] E)) atTop
      (𝓝 (condExpL2 E ℝ (iSup_le hA) z : X →₂[μ] E)) := by
  have hm_sup : ⨆ k, A k ≤ m₀ := iSup_le hA
  let y : ℕ → X →₂[μ] E := fun n ↦ condExpL2 E ℝ (hA n) z
  let y_proj : X →₂[μ] E := condExpL2 E ℝ hm_sup z
  rcases cauchySeq_tendsto_of_complete (cauchySeq_condExpL2_monotone hA hmono z) with
    ⟨y_sup, hy_sup⟩
  have hy_meas : AEStronglyMeasurable[⨆ k, A k] (y_sup : X → E) μ :=
    (isClosed_aestronglyMeasurable hm_sup).mem_of_tendsto hy_sup
      (Eventually.of_forall fun n ↦
        (aestronglyMeasurable_condExpL2 (hA n) z).mono (le_iSup A n))
  have hy_sup_int : Integrable (y_sup : X → E) μ := (Lp.memLp y_sup).integrable one_le_two
  have hy_proj_int : Integrable (y_proj : X → E) μ := (Lp.memLp y_proj).integrable one_le_two
  have hbasic : ∀ (n : ℕ) (s : Set X), MeasurableSet[A n] s →
      ∫ x in s, (y_sup : X → E) x ∂μ = ∫ x in s, (y_proj : X → E) x ∂μ := by
    intro n s hs
    have hs_m₀ : MeasurableSet s := hA n s hs
    have hμs : μ s ≠ ∞ := measure_ne_top μ s
    rw [← sub_eq_zero, ← integral_sub' hy_sup_int.integrableOn hy_proj_int.integrableOn]
    refine integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _
      (hy_sup_int.sub hy_proj_int).integrableOn fun c ↦ ?_
    simp_rw [Pi.sub_apply, inner_sub_right]
    rw [integral_sub (hy_sup_int.integrableOn.const_inner c)
        (hy_proj_int.integrableOn.const_inner c), sub_eq_zero,
      ← L2.inner_indicatorConstLp_eq_setIntegral_inner ℝ y_sup hs_m₀ c hμs,
      ← L2.inner_indicatorConstLp_eq_setIntegral_inner ℝ y_proj hs_m₀ c hμs]
    have htend : Tendsto (fun m ↦ ⟪indicatorConstLp 2 hs_m₀ hμs c, y m⟫) atTop
        (𝓝 ⟪indicatorConstLp 2 hs_m₀ hμs c, y_sup⟫) :=
      ((continuous_const.inner continuous_id).tendsto y_sup).comp hy_sup
    have hev : ∀ m ≥ n, ⟪indicatorConstLp 2 hs_m₀ hμs c, y m⟫ =
        ⟪indicatorConstLp 2 hs_m₀ hμs c, y_proj⟫ := by
      intro m hnm
      have hs_Am : MeasurableSet[A m] s := hmono hnm s hs
      have hs_sup : MeasurableSet[⨆ k, A k] s := le_iSup A n s hs
      rw [L2.inner_indicatorConstLp_eq_setIntegral_inner ℝ (y m) hs_m₀ c hμs,
        L2.inner_indicatorConstLp_eq_setIntegral_inner ℝ y_proj hs_m₀ c hμs,
        integral_inner (integrableOn_Lp_of_measure_ne_top (y m) fact_one_le_two_ennreal.elim hμs) c,
        integral_inner hy_proj_int.integrableOn c,
        integral_condExpL2_eq (hA m) z hs_Am hμs,
        integral_condExpL2_eq hm_sup z hs_sup hμs]
    exact tendsto_nhds_unique htend (tendsto_atTop_of_eventually_const hev)
  have hpi : IsPiSystem {s | ∃ n, MeasurableSet[A n] s} := by
    rw [Set.ofPred_exists]
    exact isPiSystem_iUnion_of_monotone _ (fun n ↦ (A n).isPiSystem_measurableSet)
      fun _ _ h ↦ hmono h
  have hset : ∀ (s : Set X), MeasurableSet[⨆ k, A k] s →
      ∫ x in s, (y_sup : X → E) x ∂μ = ∫ x in s, (y_proj : X → E) x ∂μ := by
    intro s hs
    induction s, hs using MeasurableSpace.induction_on_inter
        (MeasurableSpace.measurableSpace_iSup_eq A) hpi with
    | empty => simp only [Measure.restrict_empty, integral_zero_measure]
    | basic t ht => rcases ht with ⟨n, hn⟩; exact hbasic n t hn
    | compl t htm ih =>
      have ht_m₀ : MeasurableSet t := hm_sup t htm
      have huniv := hbasic 0 univ MeasurableSet.univ
      simp only [setIntegral_univ] at huniv
      rw [setIntegral_compl ht_m₀ hy_sup_int, setIntegral_compl ht_m₀ hy_proj_int, ih, huniv]
    | iUnion g hdisj hgm ih =>
      have hg_m₀ : ∀ i, MeasurableSet (g i) := fun i ↦ hm_sup (g i) (hgm i)
      rw [integral_iUnion hg_m₀ hdisj hy_sup_int.integrableOn,
        integral_iUnion hg_m₀ hdisj hy_proj_int.integrableOn]
      exact tsum_congr ih
  have heq : y_sup = y_proj := by
    ext1
    exact Lp.ae_eq_of_forall_setIntegral_eq' ℝ hm_sup y_sup y_proj ENNReal.ofNat_ne_top
      (fun _ _ _ ↦ hy_sup_int.integrableOn) (fun _ _ _ ↦ hy_proj_int.integrableOn)
      (fun s hs _ ↦ hset s hs) hy_meas (aestronglyMeasurable_condExpL2 hm_sup z)
  rwa [heq] at hy_sup

/-- Monotone $L^2$ conditional expectation convergence on a finite measure space
$(X, \mathcal{M}_0, \mu)$ with a real Hilbert space $E$: for $f \in \mathcal{L}^2(\mu; E)$ and any
monotone nondecreasing sequence of sub-$\sigma$-algebras $\{A_n\}_{n \in \mathbb{N}}$ of
$\mathcal{M}_0$, the extended $L^2(\mu)$ norm of $\mu[f \mid A_n] - \mu[f \mid \bigvee_k A_k]$
tends to $0$. -/
theorem tendsto_eLpNorm_two_condExp_monotone [IsFiniteMeasure μ] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {A : ℕ → MeasurableSpace X} (hA : ∀ n, A n ≤ m₀) (hmono : Monotone A) {f : X → E}
    (hf : MemLp f 2 μ) :
    Tendsto (fun n ↦ eLpNorm (μ[f | A n] - μ[f | ⨆ k, A k]) 2 μ) atTop (𝓝 0) := by
  let z : X →₂[μ] E := hf.toLp f
  let y : ℕ → X →₂[μ] E := fun n ↦ condExpL2 E ℝ (hA n) z
  let y_proj : X →₂[μ] E := condExpL2 E ℝ (iSup_le hA) z
  have hsub : Tendsto (fun n ↦ y n - y_proj) atTop (𝓝 0) := by
    rw [← sub_self y_proj]
    exact (tendsto_condExpL2_monotone hA hmono z).sub tendsto_const_nhds
  have h0 : Tendsto (fun n ↦ ‖y n - y_proj‖) atTop (𝓝 0) := by simpa using hsub.norm
  have hofReal : Tendsto (fun n ↦ ENNReal.ofReal ‖y n - y_proj‖) atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.tendsto 0
    rw [ENNReal.ofReal_zero] at h
    exact h.comp h0
  exact hofReal.congr fun n ↦
    (eLpNorm_two_condExp_sub_condExp_eq_norm_condExpL2_sub (hA n) (iSup_le hA) hf).symm

end ProbabilityTheory

end CondExpL2

section CondExpKernel

open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace ProbabilityTheory

private lemma norm_sub_sq_eq_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) : ‖a - b‖ ^ 2 = (‖a‖ ^ 2 - 2 * ⟪b, a⟫) + ‖b‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_comm]

variable {X : Type*} {m : MeasurableSpace X} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

/-- On a standard Borel finite measure space $(X, \mathcal{M}_0, \mu)$ with a real Banach space $E$,
for any sub-$\sigma$-algebra $m \le \mathcal{M}_0$ and any Bochner integrable $m$-almost everywhere
strongly measurable function $g : X \to E$, the fiberwise integral
$\int_X g(y)\,\mathrm{d}\kappa_m(x)(y)$ equals $g(x)$ for $\mu$-almost every $x \in X$. -/
theorem fiberIntegral_condExpKernel_ae_eq_self {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (hm : m ≤ m₀) {g : X → E} (hg_int : Integrable g μ)
    (hg_meas : AEStronglyMeasurable[m] g μ) :
    (fun x ↦ ∫ y, g y ∂(condExpKernel μ m x)) =ᵐ[μ] g :=
  (condExp_ae_eq_integral_condExpKernel hm hg_int).symm.trans
    (condExp_of_aestronglyMeasurable' hm hg_meas hg_int)

/-- On a standard Borel finite measure space $(X, \mathcal{M}_0, \mu)$, for any sub-$\sigma$-algebra
$m \le \mathcal{M}_0$ and any $m$-measurable set $A \subseteq X$, the real conditional kernel
evaluation $(\kappa_m(x)(A))_{\mathbb{R}}$ equals $\mathbf{1}_A(x)$ for $\mu$-almost every
$x \in X$. -/
theorem condExpKernel_real_ae_eq_indicator (hm : m ≤ m₀) {A : Set X} (hA : MeasurableSet[m] A) :
    (fun x ↦ (condExpKernel μ m x).real A) =ᵐ[μ] A.indicator (1 : X → ℝ) := by
  have hA_mX : MeasurableSet A := hm A hA
  refine (EventuallyEq.of_eq (funext fun x ↦ ?_)).trans
    (fiberIntegral_condExpKernel_ae_eq_self hm ((integrable_const (1 : ℝ)).indicator hA_mX)
      (stronglyMeasurable_const.indicator hA).aestronglyMeasurable)
  rw [integral_indicator_one hA_mX]

/-- On a standard Borel finite measure space $(X, \mathcal{M}_0, \mu)$ with a real Hilbert space
$E$, for any sub-$\sigma$-algebra $m \le \mathcal{M}_0$ and any $m$-almost everywhere strongly
measurable $g \in \mathcal{L}^2(\mu; E)$, the fiberwise norm variance
$\int_X \lVert g(y) - g(x) \rVert^2\,\mathrm{d}\kappa_m(x)(y)$ vanishes for $\mu$-almost every
$x \in X$. -/
theorem fiberIntegral_norm_sub_sq_condExpKernel_ae_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (hm : m ≤ m₀) {g : X → E} (hg : MemLp g 2 μ)
    (hg_meas : AEStronglyMeasurable[m] g μ) :
    ∀ᵐ x ∂μ, ∫ y, ‖g y - g x‖ ^ 2 ∂(condExpKernel μ m x) = 0 := by
  have hg_int : Integrable g μ := hg.integrable one_le_two
  have hg2_int : Integrable (fun x ↦ ‖g x‖ ^ 2) μ := hg.integrable_norm_pow two_ne_zero
  have hg2_meas : AEStronglyMeasurable[m] (fun x ↦ ‖g x‖ ^ 2) μ :=
    ⟨fun x ↦ ‖hg_meas.mk g x‖ ^ 2,
      ((continuous_pow 2).comp continuous_norm).comp_stronglyMeasurable
        hg_meas.stronglyMeasurable_mk,
      hg_meas.ae_eq_mk.mono fun _ hx ↦ congrArg (fun v : E ↦ ‖v‖ ^ 2) hx⟩
  filter_upwards [hg_int.condExpKernel_ae (m := m), hg2_int.condExpKernel_ae (m := m),
    fiberIntegral_condExpKernel_ae_eq_self hm hg_int hg_meas,
    fiberIntegral_condExpKernel_ae_eq_self hm hg2_int hg2_meas] with x hx_int hx2_int hx_eq hx2_eq
  have h_inner_int : Integrable (fun y ↦ ⟪g x, g y⟫) (condExpKernel μ m x) := hx_int.const_inner _
  have h_sub_int : Integrable (fun y ↦ ‖g y‖ ^ 2 - 2 * ⟪g x, g y⟫) (condExpKernel μ m x) :=
    hx2_int.sub (h_inner_int.const_mul 2)
  simp_rw [norm_sub_sq_eq_inner]
  rw [integral_add h_sub_int (integrable_const _),
    integral_sub hx2_int (h_inner_int.const_mul 2), integral_const_mul, integral_inner hx_int,
    integral_const, probReal_univ, one_smul, hx2_eq, hx_eq, real_inner_self_eq_norm_sq]
  ring

/-- On a standard Borel finite measure space $(X, \mathcal{M}_0, \mu)$, for any sub-$\sigma$-algebra
$m \le \mathcal{M}_0$ and any $m$-almost everywhere strongly measurable $g \in \mathcal{L}^2(\mu)$,
the scalar fiberwise variance $\int_X (g(y) - g(x))^2\,\mathrm{d}\kappa_m(x)(y)$ vanishes for
$\mu$-almost every $x \in X$. -/
theorem fiberIntegral_sq_sub_condExpKernel_ae_eq_zero (hm : m ≤ m₀) {g : X → ℝ}
    (hg : MemLp g 2 μ) (hg_meas : AEStronglyMeasurable[m] g μ) :
    ∀ᵐ x ∂μ, ∫ y, (g y - g x) ^ 2 ∂(condExpKernel μ m x) = 0 := by
  simpa only [Real.norm_eq_abs, sq_abs] using
    fiberIntegral_norm_sub_sq_condExpKernel_ae_eq_zero hm hg hg_meas

/-- On a standard Borel finite measure space $(X, \mathcal{M}_0, \mu)$ with a real Hilbert space
$E$, for any sub-$\sigma$-algebra $m \le \mathcal{M}_0$ and any $m$-almost everywhere strongly
measurable $g \in \mathcal{L}^2(\mu; E)$, for $\mu$-almost every $x \in X$, $g(y) = g(x)$ holds for
$\kappa_m(x)$-almost every $y \in X$. -/
theorem ae_ae_eq_const_condExpKernel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (hm : m ≤ m₀) {g : X → E} (hg : MemLp g 2 μ)
    (hg_meas : AEStronglyMeasurable[m] g μ) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂(condExpKernel μ m x), g y = g x := by
  have hg_int : Integrable g μ := hg.integrable one_le_two
  have hg2_int : Integrable (fun x ↦ ‖g x‖ ^ 2) μ := hg.integrable_norm_pow two_ne_zero
  filter_upwards [hg_int.condExpKernel_ae (m := m), hg2_int.condExpKernel_ae (m := m),
    fiberIntegral_norm_sub_sq_condExpKernel_ae_eq_zero hm hg hg_meas] with x hx_int hx2_int hx_zero
  have hsq_int : Integrable (fun y ↦ ‖g y - g x‖ ^ 2) (condExpKernel μ m x) := by
    simp_rw [norm_sub_sq_eq_inner]
    exact (hx2_int.sub ((hx_int.const_inner _).const_mul 2)).add (integrable_const _)
  have hae_zero : (fun y ↦ ‖g y - g x‖ ^ 2) =ᵐ[condExpKernel μ m x] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hsq_int).1 hx_zero
  filter_upwards [hae_zero] with y hy
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hy))

/-- Concentration of the regular conditional probability kernel on a countable family of
$m$-measurable sets $\{\alpha_i\}_{i \in \iota}$ on a standard Borel finite measure space
$(X, \mathcal{M}_0, \mu)$: for $\mu$-almost every $x \in X$ and all $i \in \iota$ with
$x \in \alpha_i$, $(\kappa_m(x)(\alpha_i))_{\mathbb{R}} = 1$. -/
theorem ae_condExpKernel_atom_eq_one (hm : m ≤ m₀) {ι : Type*} [Countable ι]
    {α : ι → Set X} (hα : ∀ i, MeasurableSet[m] (α i)) :
    ∀ᵐ x ∂μ, ∀ i, x ∈ α i → (condExpKernel μ m x).real (α i) = 1 := by
  rw [ae_all_iff]
  intro i
  filter_upwards [condExpKernel_real_ae_eq_indicator hm (hα i)] with x hx hxi
  rw [hx, indicator_of_mem hxi, Pi.one_apply]

end ProbabilityTheory

end CondExpKernel

section CondExpKernelMonotone

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {X : Type*} [m₀ : MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X}
  [IsFiniteMeasure μ]

/-- Monotone $L^2$ convergence of regular conditional probability kernel fiber integrals on a
standard Borel finite measure space $(X, \mathcal{M}_0, \mu)$ with a real Hilbert space $E$: for
any monotone nondecreasing sequence $\{A_n\}_{n \in \mathbb{N}}$ of sub-$\sigma$-algebras of
$\mathcal{M}_0$ and any $f \in \mathcal{L}^2(\mu; E)$, the extended $L^2(\mu)$ norm of
$x \mapsto \int_X f(y)\,\mathrm{d}\kappa_{A_n}(x)(y) -
\int_X f(y)\,\mathrm{d}\kappa_{\bigvee_k A_k}(x)(y)$ tends to $0$. -/
theorem tendsto_eLpNorm_two_fiberIntegral_condExpKernel_monotone
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {A : ℕ → MeasurableSpace X} (hA : ∀ n, A n ≤ m₀) (hmono : Monotone A)
    {f : X → E} (hf : MemLp f 2 μ) :
    Tendsto (fun n ↦ eLpNorm
      ((fun x ↦ ∫ y, f y ∂(condExpKernel μ (A n) x)) -
        (fun x ↦ ∫ y, f y ∂(condExpKernel μ (⨆ k, A k) x))) 2 μ) atTop (𝓝 0) := by
  have hf_int : Integrable f μ := hf.integrable one_le_two
  refine (tendsto_eLpNorm_two_condExp_monotone hA hmono hf).congr fun n ↦ eLpNorm_congr_ae ?_
  filter_upwards [condExp_ae_eq_integral_condExpKernel (hA n) hf_int,
    condExp_ae_eq_integral_condExpKernel (iSup_le hA) hf_int] with x hx_n hx_sup
  rw [Pi.sub_apply, Pi.sub_apply, hx_n, hx_sup]

end ProbabilityTheory

end CondExpKernelMonotone
