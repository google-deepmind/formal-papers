module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Topology.Bases

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Sum
import TauCeti.MeasureTheory.Function.ConditionalExpectation.WithDensity

/-!
# Sufficiency, Halmos–Savage Dominance, Fisher–Neyman Factorization, and Minimal Sufficiency
Measure-theoretic statistical sufficiency, ancillarity, Halmos–Savage dominance, Fisher–Neyman
factorization, and minimal sufficiency for dominated probability families
under standard Lean axioms.

## Main declarations
- **Core predicates**: `ProbabilityTheory.IsSufficientSigma`,
  `ProbabilityTheory.IsCondExpSufficient`, `ProbabilityTheory.IsAncillarySigma`,
  `ProbabilityTheory.IsMinimalSufficientSigma`,
  `ProbabilityTheory.IsMinimalCondExpSufficient`, `ProbabilityTheory.LikelihoodProportionalOn`,
  `ProbabilityTheory.LikelihoodProportional`.
- **Dominance & factorization**: `ProbabilityTheory.exists_countable_dominating_probMeasure`,
  `ProbabilityTheory.exists_countable_dominating_finiteMeasure`,
  `ProbabilityTheory.isSufficientSigma_of_withDensity_measurable`,
  `ProbabilityTheory.isSufficientSigma_iff_factorization`,
  `ProbabilityTheory.isCondExpSufficient_iff_factorization`,
  `ProbabilityTheory.exists_withDensity_factorization_ennreal_of_isCondExpSufficient`,
  `ProbabilityTheory.IsSufficientSigma.mono_of_dominated`,
  `ProbabilityTheory.IsCondExpSufficient.of_comp_dominated`.
- **Minimal sufficiency & witnesses**:
  `ProbabilityTheory.isMinimalCondExpSufficient_of_countable_likelihood_ratio`,
  `ProbabilityTheory.isMinimalCondExpSufficient_of_likelihood_ratio_countable`,
  `ProbabilityTheory.isMinimalCondExpSufficient_of_likelihood_ratio_separable`,
  `ProbabilityTheory.isMinimalCondExpSufficient_of_likelihood_ratio_count`,
  `ProbabilityTheory.isMinimalSufficientSigma_of_exists_measurable_factor`,
  `ProbabilityTheory.bernoulliTwo_sum_isCondExpSufficient`,
  `ProbabilityTheory.bernoulliTwo_sum_isMinimalCondExpSufficient`,
  `ProbabilityTheory.bernoulliTwo_const_not_isCondExpSufficient`.

## References

* Kennon Stewart, *Geometric Factorization of Sufficient Harmonic Representations*,
  arXiv:2606.07346 (2026) (source licensed under CC BY 4.0). -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

universe u

private lemma integrable_indicator_one {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {A : Set X} (hA : MeasurableSet A) :
    Integrable (A.indicator (1 : X → ℝ)) μ :=
  (integrable_const (1 : ℝ)).indicator hA

private lemma stronglyMeasurable_indicator_one {X : Type*} [MeasurableSpace X]
    {A : Set X} (hA : MeasurableSet A) : StronglyMeasurable (A.indicator (1 : X → ℝ)) :=
  stronglyMeasurable_const.indicator hA

private lemma integrable_one_real {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] : Integrable (1 : X → ℝ) μ := integrable_const (1 : ℝ)

/-! ### Core definitions and basic API -/

section CoreDefs

variable {Θ X S S' Y : Type*}

/-- A sub-$\sigma$-algebra $m \le m_0$ is sufficient for $P$ if every $m_0$-measurable event $A$
admits an $m$-strongly measurable version of $\mathbb{E}_\theta[\mathbf{1}_A \mid m]$ independent
of $\theta$. -/
@[expose] def IsSufficientSigma {m₀ : MeasurableSpace X}
    (P : Θ → Measure[m₀] X) (m : MeasurableSpace X) : Prop :=
  m ≤ m₀ ∧ ∀ A : Set X, MeasurableSet[m₀] A →
    ∃ ψ : X → ℝ, StronglyMeasurable[m] ψ ∧
      ∀ θ, (P θ)[A.indicator (1 : X → ℝ) | m] =ᵐ[P θ] ψ

/-- Definitional equality for `IsSufficientSigma`. -/
theorem isSufficientSigma_def {m₀ : MeasurableSpace X} :
    (@IsSufficientSigma Θ X m₀) =
      fun P m ↦ m ≤ m₀ ∧ ∀ A : Set X, MeasurableSet[m₀] A →
        ∃ ψ : X → ℝ, StronglyMeasurable[m] ψ ∧
          ∀ θ, (P θ)[A.indicator (1 : X → ℝ) | m] =ᵐ[P θ] ψ := by rfl

/-- Characterization of `IsSufficientSigma`. -/
theorem isSufficientSigma_iff {m m₀ : MeasurableSpace X} {P : Θ → Measure[m₀] X} :
    IsSufficientSigma P m ↔
      m ≤ m₀ ∧ ∀ A : Set X, MeasurableSet[m₀] A →
        ∃ ψ : X → ℝ, StronglyMeasurable[m] ψ ∧
          ∀ θ, (P θ)[A.indicator (1 : X → ℝ) | m] =ᵐ[P θ] ψ := Iff.rfl

/-- A sufficient $\sigma$-algebra is contained in the ambient $\sigma$-algebra. -/
theorem IsSufficientSigma.le {m m₀ : MeasurableSpace X} {P : Θ → Measure[m₀] X}
    (h : IsSufficientSigma P m) : m ≤ m₀ := h.1

/-- Extract a parameter-free conditional probability version for a measurable event. -/
theorem IsSufficientSigma.exists_condExp_indicator {m m₀ : MeasurableSpace X}
    {P : Θ → Measure[m₀] X} (h : IsSufficientSigma P m)
    {A : Set X} (hA : MeasurableSet[m₀] A) :
    ∃ ψ : X → ℝ, StronglyMeasurable[m] ψ ∧
      ∀ θ, (P θ)[A.indicator (1 : X → ℝ) | m] =ᵐ[P θ] ψ := h.2 A hA

/-- Sufficiency of a $\sigma$-algebra is invariant under equality of $\sigma$-algebras. -/
theorem isSufficientSigma_congr {m₁ m₂ m₀ : MeasurableSpace X} {P : Θ → Measure[m₀] X}
    (h : m₁ = m₂) : IsSufficientSigma P m₁ ↔ IsSufficientSigma P m₂ := by
  subst h; rfl

/-- The ambient $\sigma$-algebra is always sufficient for a family of finite measures. -/
theorem IsSufficientSigma.top [m₀ : MeasurableSpace X] (P : Θ → Measure X)
    [∀ θ, IsFiniteMeasure (P θ)] : IsSufficientSigma P m₀ :=
  ⟨le_rfl, fun A hA ↦
    ⟨A.indicator (1 : X → ℝ), stronglyMeasurable_indicator_one hA, fun θ ↦ by
      rw [condExp_of_stronglyMeasurable le_rfl (stronglyMeasurable_indicator_one hA)
        (integrable_indicator_one hA)]⟩⟩

private lemma condExp_simpleFunc_of_isSufficientSigma
    {m : MeasurableSpace X} [m₀ : MeasurableSpace X] {P : Θ → Measure X}
    [∀ θ, IsFiniteMeasure (P θ)] (hP : IsSufficientSigma P m) (s : SimpleFunc X ℝ) :
    ∃ ψ : X → ℝ, StronglyMeasurable[m] ψ ∧ ∀ θ, (P θ)[s | m] =ᵐ[P θ] ψ := by
  classical
  choose ψ_ind hψ_sm hψ_ae using fun y : ℝ ↦
    hP.exists_condExp_indicator (s.measurableSet_preimage {y})
  refine ⟨fun x ↦ ∑ y ∈ s.range, y * ψ_ind y x,
    (Finset.measurable_sum s.range fun y _ ↦
      measurable_const.mul (hψ_sm y).measurable).stronglyMeasurable, fun θ ↦ ?_⟩
  have hs_eq : (s : X → ℝ) =
      ∑ y ∈ s.range, y • (s ⁻¹' {y}).indicator (1 : X → ℝ) := by
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Set.indicator_apply,
      Set.mem_preimage, Set.mem_singleton_iff]
    rw [Finset.sum_eq_single (s x) (fun y _ hy ↦ by simp [hy.symm])
      (fun h ↦ absurd (s.mem_range_self x) h)]; simp
  have hint : ∀ y ∈ s.range,
      Integrable (y • (s ⁻¹' {y}).indicator (1 : X → ℝ)) (P θ) := fun y _ ↦
    (integrable_indicator_one (s.measurableSet_preimage {y})).smul y
  have hsum := condExp_finsetSum hint m
  have hterm : ∀ᵐ x ∂(P θ), ∀ y ∈ s.range,
      (P θ)[y • (s ⁻¹' {y}).indicator (1 : X → ℝ) | m] x = y * ψ_ind y x :=
    (ae_ball_iff s.range.countable_toSet).mpr fun y _ ↦ by
      filter_upwards [condExp_smul y ((s ⁻¹' {y}).indicator (1 : X → ℝ)) m,
        hψ_ae y θ] with x hsmul hae
      simp only [Pi.smul_apply, smul_eq_mul] at hsmul; rw [hsmul, hae]
  rw [hs_eq]
  filter_upwards [hsum, hterm] with x hx_sum hx_term
  rw [hx_sum, Finset.sum_apply]; exact Finset.sum_congr rfl fun y hy ↦ hx_term y hy

private lemma condExp_nonneg_integrable_of_isSufficientSigma
    {m : MeasurableSpace X} [m₀ : MeasurableSpace X] {P : Θ → Measure X}
    [∀ θ, IsFiniteMeasure (P θ)] (hP : IsSufficientSigma P m) {f : X → ℝ}
    (hf : Measurable f) (hnn : ∀ x, 0 ≤ f x) (hf_int : ∀ θ, Integrable f (P θ)) :
    ∃ ψ : X → ℝ, StronglyMeasurable[m] ψ ∧ ∀ θ, (P θ)[f | m] =ᵐ[P θ] ψ := by
  let u : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x)
  have hu : Measurable u := ENNReal.measurable_ofReal.comp hf
  let s : ℕ → SimpleFunc X ℝ := fun n ↦ (SimpleFunc.eapprox u n).map ENNReal.toReal
  have hs_le : ∀ n x, s n x ≤ f x := fun n x ↦ ENNReal.toReal_le_of_le_ofReal (hnn x)
    ((le_iSup (fun k ↦ (SimpleFunc.eapprox u k : X → ℝ≥0∞) x) n).trans_eq
      (SimpleFunc.iSup_eapprox_apply hu x))
  have hs_nn : ∀ n x, 0 ≤ s n x := fun _ _ ↦ ENNReal.toReal_nonneg
  have hs_mono : ∀ n x, s n x ≤ s (n + 1) x := fun n x ↦
    ENNReal.toReal_mono (SimpleFunc.eapprox_lt_top u (n + 1) x).ne
      (SimpleFunc.monotone_eapprox u (Nat.le_succ n) x)
  have hs_lim : ∀ x, Tendsto (fun n ↦ s n x) atTop (𝓝 (f x)) := fun x ↦ by
    have ht := (ENNReal.tendsto_toReal (ENNReal.ofReal_ne_top : ENNReal.ofReal (f x) ≠ ⊤)).comp
      (SimpleFunc.tendsto_eapprox hu x)
    rwa [ENNReal.toReal_ofReal (hnn x)] at ht
  choose ψ_seq hψ_sm hψ_ae using fun n ↦ condExp_simpleFunc_of_isSufficientSigma hP (s n)
  refine ⟨fun x ↦ limsup (fun n ↦ ψ_seq n x) atTop,
    (@Measurable.limsup _ _ _ _ _ m _ _ _ ψ_seq fun n ↦
      (hψ_sm n).measurable).stronglyMeasurable, fun θ ↦ ?_⟩
  have hm : m ≤ m₀ := hP.le
  have hs_int : ∀ n, Integrable (s n) (P θ) := fun n ↦
    (hf_int θ).mono' (s n).stronglyMeasurable.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hs_nn n x)]; exact hs_le n x)
  have hmono_ae : ∀ᵐ x ∂(P θ), Monotone (fun n ↦ ψ_seq n x) :=
    (ae_all_iff.mpr fun n ↦ (hψ_ae n θ).symm.trans_le
      ((condExp_mono (hs_int n) (hs_int (n + 1)) (ae_of_all _ (hs_mono n))).trans_eq
        (hψ_ae (n + 1) θ))).mono fun _ ↦ monotone_nat_of_le_succ
  have hL1 : Tendsto (fun n ↦ condExpL1 hm (P θ) (s n)) atTop (𝓝 (condExpL1 hm (P θ) f)) :=
    tendsto_condExpL1_of_dominated_convergence hm f (fun n ↦ (hs_int n).1) (hf_int θ)
      (fun n ↦ ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hs_nn n x)]; exact hs_le n x)
      (ae_of_all _ hs_lim)
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hL1).exists_seq_tendsto_ae
  have hψ_sub : ∀ᵐ x ∂(P θ), ∀ k, ψ_seq (φ k) x = (condExpL1 hm (P θ) (s (φ k))) x :=
    ae_all_iff.mpr fun k ↦ (hψ_ae (φ k) θ).symm.trans (condExp_ae_eq_condExpL1 hm (s (φ k)))
  filter_upwards [hmono_ae, hφ_ae, hψ_sub, (condExp_ae_eq_condExpL1 hm f).symm]
    with x hmono hx_φ hx_eq hx_f
  have h2 : Tendsto (fun k ↦ ψ_seq (φ k) x) atTop (𝓝 ((P θ)[f | m] x)) := by
    rw [show (fun k ↦ ψ_seq (φ k) x) = _ from funext hx_eq, ← hx_f]; exact hx_φ
  have h1 := tendsto_atTop_ciSup hmono ⟨(P θ)[f | m] x, Set.forall_mem_range.mpr fun n ↦
    ge_of_tendsto h2 (Filter.eventually_atTop.mpr ⟨n, fun k hk ↦
      hmono (hk.trans (hφ_mono.id_le k))⟩)⟩
  rw [h1.limsup_eq]; exact tendsto_nhds_unique h2 (h1.comp hφ_mono.tendsto_atTop)

/-- Conditional expectation of an integrable $m_0$-measurable function has a parameter-free
$m$-strongly measurable version under a sufficient $\sigma$-algebra $m$. -/
theorem IsSufficientSigma.condExp_integrable
    {m : MeasurableSpace X} [m₀ : MeasurableSpace X] {P : Θ → Measure X}
    [∀ θ, IsFiniteMeasure (P θ)] (hP : IsSufficientSigma P m) {f : X → ℝ}
    (hf : Measurable f) (hf_int : ∀ θ, Integrable f (P θ)) :
    ∃ ψ : X → ℝ, StronglyMeasurable[m] ψ ∧ ∀ θ, (P θ)[f | m] =ᵐ[P θ] ψ := by
  let fpos : X → ℝ := fun x ↦ max (f x) 0
  let fneg : X → ℝ := fun x ↦ max (-f x) 0
  have hfpos_int : ∀ θ, Integrable fpos (P θ) := fun θ ↦
    (hf_int θ).pos_part.congr (ae_of_all _ fun _ ↦ rfl)
  have hfneg_int : ∀ θ, Integrable fneg (P θ) := fun θ ↦
    (hf_int θ).neg_part.congr (ae_of_all _ fun _ ↦ rfl)
  obtain ⟨ψpos, hψpos_sm, hψpos_ae⟩ := condExp_nonneg_integrable_of_isSufficientSigma hP
    (hf.max measurable_const) (fun _ ↦ le_max_right _ _) hfpos_int
  obtain ⟨ψneg, hψneg_sm, hψneg_ae⟩ := condExp_nonneg_integrable_of_isSufficientSigma hP
    (hf.neg.max measurable_const) (fun _ ↦ le_max_right _ _) hfneg_int
  refine ⟨ψpos - ψneg, hψpos_sm.sub hψneg_sm, fun θ ↦ ?_⟩
  have hf_eq : f = fpos - fneg := by
    ext x; dsimp only [Pi.sub_apply, fpos, fneg]
    rcases le_total 0 (f x) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  rw [hf_eq]
  exact (condExp_sub (hfpos_int θ) (hfneg_int θ) m).trans ((hψpos_ae θ).sub (hψneg_ae θ))

/-- Conditional expectation of a bounded $m_0$-measurable real function has a parameter-free
$m$-strongly measurable version under a sufficient $\sigma$-algebra $m$. -/
theorem IsSufficientSigma.condExp_bounded
    {m : MeasurableSpace X} [m₀ : MeasurableSpace X] {P : Θ → Measure X}
    [∀ θ, IsFiniteMeasure (P θ)] (hP : IsSufficientSigma P m) {f : X → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    ∃ ψ : X → ℝ, StronglyMeasurable[m] ψ ∧ ∀ θ, (P θ)[f | m] =ᵐ[P θ] ψ :=
  hP.condExp_integrable hf fun _ ↦ Integrable.of_bound
    hf.stronglyMeasurable.aestronglyMeasurable C
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hC x)

/-- Sufficiency of $m \le m_0$ is equivalent to parameter-free conditional expectations for all
bounded $m_0$-measurable real functions. -/
theorem isSufficientSigma_iff_bounded
    {m : MeasurableSpace X} [m₀ : MeasurableSpace X] {P : Θ → Measure X}
    [∀ θ, IsFiniteMeasure (P θ)] :
    IsSufficientSigma P m ↔
      m ≤ m₀ ∧ ∀ f : X → ℝ, Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
        ∃ ψ : X → ℝ, StronglyMeasurable[m] ψ ∧ ∀ θ, (P θ)[f | m] =ᵐ[P θ] ψ := by
  refine ⟨fun hP ↦ ⟨hP.le, fun f hf ⟨C, hC⟩ ↦ hP.condExp_bounded hf hC⟩, ?_⟩
  rintro ⟨hm, hbdd⟩
  refine ⟨hm, fun A hA ↦ hbdd (A.indicator (1 : X → ℝ))
    (measurable_const.indicator hA) ⟨1, fun x ↦ ?_⟩⟩
  by_cases hx : x ∈ A <;> simp [hx]

/-- A statistic $T : X \to S$ is sufficient for $P$ if $T$ is measurable and $\sigma(T)$ is
sufficient for $P$. -/
@[expose] def IsCondExpSufficient {m₀ : MeasurableSpace X} [mS : MeasurableSpace S]
    (P : Θ → Measure[m₀] X) (T : X → S) : Prop :=
  @Measurable X S m₀ mS T ∧ IsSufficientSigma P (MeasurableSpace.comap T mS)

/-- Definitional equality for `IsCondExpSufficient`. -/
theorem isCondExpSufficient_def {m₀ : MeasurableSpace X} [mS : MeasurableSpace S] :
    (@IsCondExpSufficient Θ X S m₀ mS) = fun P T ↦
      @Measurable X S m₀ mS T ∧ IsSufficientSigma P (MeasurableSpace.comap T mS) := by rfl

/-- Characterization of `IsCondExpSufficient`. -/
theorem isCondExpSufficient_iff {m₀ : MeasurableSpace X} [mS : MeasurableSpace S]
    {P : Θ → Measure[m₀] X} {T : X → S} :
    IsCondExpSufficient P T ↔
      @Measurable X S m₀ mS T ∧ IsSufficientSigma P (MeasurableSpace.comap T mS) := Iff.rfl

/-- A sufficient statistic is measurable. -/
theorem IsCondExpSufficient.measurable {m₀ : MeasurableSpace X} [mS : MeasurableSpace S]
    {P : Θ → Measure[m₀] X} {T : X → S} (h : IsCondExpSufficient P T) :
    @Measurable X S m₀ mS T := h.1

/-- The pullback $\sigma$-algebra of a sufficient statistic is sufficient. -/
theorem IsCondExpSufficient.isSufficientSigma {m₀ : MeasurableSpace X} [mS : MeasurableSpace S]
    {P : Θ → Measure[m₀] X} {T : X → S} (h : IsCondExpSufficient P T) :
    IsSufficientSigma P (MeasurableSpace.comap T mS) := h.2

/-- Doob–Dynkin factorization of conditional probabilities for a sufficient statistic. -/
theorem IsCondExpSufficient.exists_measurable_condExp_indicator
    [m₀ : MeasurableSpace X] [mS : MeasurableSpace S] {P : Θ → Measure X} {T : X → S}
    (hT : IsCondExpSufficient P T) {A : Set X} (hA : MeasurableSet A) :
    ∃ g : S → ℝ, Measurable g ∧
      ∀ θ : Θ, (P θ)[A.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap T mS] =ᵐ[P θ]
        g ∘ T :=
  let ⟨_, hψ_sm, hψ_ae⟩ := hT.isSufficientSigma.exists_condExp_indicator hA
  let ⟨g, hg_sm, hg_eq⟩ := hψ_sm.exists_eq_measurable_comp
  ⟨g, hg_sm.measurable, fun θ ↦ hg_eq ▸ hψ_ae θ⟩

/-- Doob–Dynkin factorization of conditional expectations of bounded measurable functions. -/
theorem IsCondExpSufficient.exists_measurable_condExp_bounded
    [m₀ : MeasurableSpace X] [mS : MeasurableSpace S] {P : Θ → Measure X}
    [∀ θ, IsFiniteMeasure (P θ)] {T : X → S} (hT : IsCondExpSufficient P T) {f : X → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    ∃ g : S → ℝ, Measurable g ∧
      ∀ θ : Θ, (P θ)[f | MeasurableSpace.comap T mS] =ᵐ[P θ] g ∘ T :=
  let ⟨_, hψ_sm, hψ_ae⟩ := hT.isSufficientSigma.condExp_bounded hf hC
  let ⟨g, hg_sm, hg_eq⟩ := hψ_sm.exists_eq_measurable_comp
  ⟨g, hg_sm.measurable, fun θ ↦ hg_eq ▸ hψ_ae θ⟩

/-- Doob–Dynkin factorization of conditional expectations of measurable integrable functions. -/
theorem IsCondExpSufficient.exists_measurable_condExp_integrable
    [m₀ : MeasurableSpace X] [mS : MeasurableSpace S] {P : Θ → Measure X}
    [∀ θ, IsFiniteMeasure (P θ)] {T : X → S} (hT : IsCondExpSufficient P T) {f : X → ℝ}
    (hf : Measurable f) (hf_int : ∀ θ, Integrable f (P θ)) :
    ∃ g : S → ℝ, Measurable g ∧
      ∀ θ : Θ, (P θ)[f | MeasurableSpace.comap T mS] =ᵐ[P θ] g ∘ T :=
  let ⟨_, hψ_sm, hψ_ae⟩ := hT.isSufficientSigma.condExp_integrable hf hf_int
  let ⟨g, hg_sm, hg_eq⟩ := hψ_sm.exists_eq_measurable_comp
  ⟨g, hg_sm.measurable, fun θ ↦ hg_eq ▸ hψ_ae θ⟩

/-- Post-composition with measurable $f : S \to S'$ preserves sufficiency when
$\sigma(T) \le \sigma(f \circ T)$. -/
theorem IsCondExpSufficient.comp
    [MeasurableSpace X] [mS : MeasurableSpace S] [mS' : MeasurableSpace S'] {P : Θ → Measure X}
    {T : X → S} (hT : IsCondExpSufficient P T) {f : S → S'} (hf : Measurable f)
    (hle : MeasurableSpace.comap T mS ≤ MeasurableSpace.comap (f ∘ T) mS') :
    IsCondExpSufficient P (f ∘ T) :=
  ⟨hf.comp hT.measurable, (isSufficientSigma_congr (le_antisymm
    (by rw [← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono hf.comap_le)
    hle)).mpr hT.isSufficientSigma⟩

/-- Post-composition with a measurable map admitting a measurable left inverse preserves
sufficiency. -/
theorem IsCondExpSufficient.comp_of_leftInverse
    [MeasurableSpace X] [mS : MeasurableSpace S] [mS' : MeasurableSpace S'] {P : Θ → Measure X}
    {T : X → S} (hT : IsCondExpSufficient P T) {f : S → S'} (hf : Measurable f) {g : S' → S}
    (hg : Measurable g) (hgf : ∀ s, g (f s) = s) : IsCondExpSufficient P (f ∘ T) := by
  refine hT.comp hf ?_
  have hcomp : T = g ∘ (f ∘ T) := funext fun x ↦ (hgf (T x)).symm
  nth_rw 1 [hcomp]; rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hg.comap_le

/-- Post-composition with a measurable embedding preserves sufficiency of a statistic. -/
theorem IsCondExpSufficient.comp_measurableEmbedding
    [MeasurableSpace X] [mS : MeasurableSpace S] [mS' : MeasurableSpace S'] {P : Θ → Measure X}
    {T : X → S} (hT : IsCondExpSufficient P T) {f : S → S'} (hf : MeasurableEmbedding f) :
    IsCondExpSufficient P (f ∘ T) :=
  hT.comp hf.measurable (by rw [← MeasurableSpace.comap_comp, hf.comap_eq])

/-- Post-composing a sufficient statistic with a measurable equivalence preserves sufficiency. -/
theorem IsCondExpSufficient.comp_measurableEquiv [MeasurableSpace X] [mS : MeasurableSpace S]
    [mS' : MeasurableSpace S'] {P : Θ → Measure X} {T : X → S}
    (h : IsCondExpSufficient P T) (e : S ≃ᵐ S') : IsCondExpSufficient P (e ∘ T) :=
  h.comp_measurableEmbedding e.measurableEmbedding

/-- The identity map `id : X → X` is a sufficient statistic for any family of finite measures. -/
theorem isCondExpSufficient_id [m₀ : MeasurableSpace X] (P : Θ → Measure X)
    [∀ θ, IsFiniteMeasure (P θ)] : IsCondExpSufficient P id :=
  ⟨measurable_id, by rw [MeasurableSpace.comap_id]; exact IsSufficientSigma.top P⟩

/-- A sub-$\sigma$-algebra $m \le m_0$ is **ancillary** for $P$ if every $m$-measurable event is
assigned the same measure by all $P_\theta$. -/
@[expose] def IsAncillarySigma {m₀ : MeasurableSpace X}
    (P : Θ → Measure[m₀] X) (m : MeasurableSpace X) : Prop :=
  m ≤ m₀ ∧ ∀ θ₁ θ₂ : Θ, ∀ s : Set X, MeasurableSet[m] s → P θ₁ s = P θ₂ s

/-- Definitional equality for `IsAncillarySigma`. -/
theorem isAncillarySigma_def {m₀ : MeasurableSpace X} :
    (@IsAncillarySigma Θ X m₀) = fun P m ↦
      m ≤ m₀ ∧ ∀ θ₁ θ₂ : Θ, ∀ s : Set X, MeasurableSet[m] s →
        P θ₁ s = P θ₂ s := by rfl

/-- Characterization of `IsAncillarySigma`. -/
theorem isAncillarySigma_iff {m m₀ : MeasurableSpace X} {P : Θ → Measure[m₀] X} :
    IsAncillarySigma P m ↔ m ≤ m₀ ∧
      ∀ θ₁ θ₂ : Θ, ∀ s : Set X, MeasurableSet[m] s → P θ₁ s = P θ₂ s := Iff.rfl

/-- An ancillary $\sigma$-algebra is contained in the ambient $\sigma$-algebra. -/
theorem IsAncillarySigma.le {m m₀ : MeasurableSpace X} {P : Θ → Measure[m₀] X}
    (h : IsAncillarySigma P m) : m ≤ m₀ := h.1

/-- An ancillary $\sigma$-algebra assigns identical probabilities across $\Theta$. -/
theorem IsAncillarySigma.measure_eq {m m₀ : MeasurableSpace X} {P : Θ → Measure[m₀] X}
    (h : IsAncillarySigma P m) (θ₁ θ₂ : Θ) {s : Set X} (hs : MeasurableSet[m] s) :
    P θ₁ s = P θ₂ s := h.2 θ₁ θ₂ s hs

/-- The trivial $\sigma$-algebra $\bot$ is ancillary for any family of probability measures. -/
theorem isAncillarySigma_bot [m₀ : MeasurableSpace X] (P : Θ → Measure X)
    [∀ θ, IsProbabilityMeasure (P θ)] : IsAncillarySigma P ⊥ :=
  ⟨bot_le, fun _ _ s hs ↦ by
    rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl <;> simp⟩

/-- A sub-$\sigma$-algebra $m$ is minimal sufficient for $P$ if it is sufficient and every
$m$-measurable set agrees up to a common null symmetric difference with a set in any other
sufficient sub-$\sigma$-algebra $m'$. -/
@[expose] def IsMinimalSufficientSigma {m₀ : MeasurableSpace X}
    (P : Θ → Measure[m₀] X) (m : MeasurableSpace X) : Prop :=
  IsSufficientSigma P m ∧
    ∀ m' : MeasurableSpace X, IsSufficientSigma P m' →
      ∀ A : Set X, MeasurableSet[m] A →
        ∃ B : Set X, MeasurableSet[m'] B ∧ ∀ θ, P θ (symmDiff A B) = 0

/-- Definitional equality for `IsMinimalSufficientSigma`. -/
theorem isMinimalSufficientSigma_def {m₀ : MeasurableSpace X} :
    (@IsMinimalSufficientSigma Θ X m₀) =
      fun P m ↦ IsSufficientSigma P m ∧
        ∀ m' : MeasurableSpace X, IsSufficientSigma P m' → ∀ A : Set X, MeasurableSet[m] A →
          ∃ B : Set X, MeasurableSet[m'] B ∧ ∀ θ, P θ (symmDiff A B) = 0 := by rfl

/-- Characterization of `IsMinimalSufficientSigma`. -/
theorem isMinimalSufficientSigma_iff {m m₀ : MeasurableSpace X} {P : Θ → Measure[m₀] X} :
    IsMinimalSufficientSigma P m ↔ IsSufficientSigma P m ∧
      ∀ m' : MeasurableSpace X, IsSufficientSigma P m' → ∀ A : Set X, MeasurableSet[m] A →
        ∃ B : Set X, MeasurableSet[m'] B ∧ ∀ θ, P θ (symmDiff A B) = 0 := Iff.rfl

/-- A minimal sufficient $\sigma$-algebra is sufficient. -/
theorem IsMinimalSufficientSigma.isSufficientSigma {m m₀ : MeasurableSpace X}
    {P : Θ → Measure[m₀] X} (h : IsMinimalSufficientSigma P m) : IsSufficientSigma P m := h.1

/-- Every set in a minimal sufficient $\sigma$-algebra agrees up to a common null set with a set
in any other sufficient $\sigma$-algebra. -/
theorem IsMinimalSufficientSigma.exists_ae_eq {m m' m₀ : MeasurableSpace X}
    {P : Θ → Measure[m₀] X} (h : IsMinimalSufficientSigma P m) (hm' : IsSufficientSigma P m')
    {A : Set X} (hA : MeasurableSet[m] A) :
    ∃ B : Set X, MeasurableSet[m'] B ∧ ∀ θ, P θ (symmDiff A B) = 0 := h.2 m' hm' A hA

/-- A statistic $T : X \to S$ is minimal sufficient for $P$ if it is sufficient and factors
through every sufficient statistic $U : X \to Y$ (in the universe of $X$, equivalent to all
universes via `IsMinimalCondExpSufficient.exists_factor`) outside a common null set. -/
@[expose] def IsMinimalCondExpSufficient {X : Type u} {m₀ : MeasurableSpace X} [MeasurableSpace S]
    (P : Θ → Measure[m₀] X) (T : X → S) : Prop :=
  IsCondExpSufficient P T ∧
    ∀ (Y : Type u) [MeasurableSpace Y] (U : X → Y), IsCondExpSufficient P U →
      ∃ N : Set X, (∀ θ, P θ N = 0) ∧ ∃ φ : Y → S, ∀ x, x ∉ N → T x = φ (U x)

/-- Definitional equality for `IsMinimalCondExpSufficient`. -/
theorem isMinimalCondExpSufficient_def {X : Type u} {m₀ : MeasurableSpace X}
    [mS : MeasurableSpace S] :
    (@IsMinimalCondExpSufficient Θ S X m₀ mS) =
      fun P T ↦ IsCondExpSufficient P T ∧
        ∀ (Y : Type u) [MeasurableSpace Y] (U : X → Y), IsCondExpSufficient P U →
          ∃ N : Set X, (∀ θ, P θ N = 0) ∧
            ∃ φ : Y → S, ∀ x, x ∉ N → T x = φ (U x) := by rfl

/-- Characterization of `IsMinimalCondExpSufficient`. -/
theorem isMinimalCondExpSufficient_iff {X : Type u} {m₀ : MeasurableSpace X}
    [MeasurableSpace S] {P : Θ → Measure[m₀] X} {T : X → S} :
    IsMinimalCondExpSufficient P T ↔
      IsCondExpSufficient P T ∧
        ∀ (Y : Type u) [MeasurableSpace Y] (U : X → Y), IsCondExpSufficient P U →
          ∃ N : Set X, (∀ θ, P θ N = 0) ∧
            ∃ φ : Y → S, ∀ x, x ∉ N → T x = φ (U x) := Iff.rfl

/-- A minimal sufficient statistic is sufficient. -/
theorem IsMinimalCondExpSufficient.isCondExpSufficient {m₀ : MeasurableSpace X}
    [MeasurableSpace S] {P : Θ → Measure[m₀] X} {T : X → S}
    (h : IsMinimalCondExpSufficient P T) : IsCondExpSufficient P T := h.1

/-- Universe-polymorphic eliminator for minimal sufficient statistics: for any sufficient
statistic $U : X \to Y$ in any universe, $T$ factors through $U$ outside a common null set. -/
theorem IsMinimalCondExpSufficient.exists_factor [m₀ : MeasurableSpace X] [MeasurableSpace S]
    [mY : MeasurableSpace Y] {P : Θ → Measure X} {T : X → S}
    (hT : IsMinimalCondExpSufficient P T) {U : X → Y} (hU : IsCondExpSufficient P U) :
    ∃ N : Set X, (∀ θ, P θ N = 0) ∧
      ∃ φ : Y → S, ∀ x, x ∉ N → T x = φ (U x) := by
  classical
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    let Y' := Quotient (Setoid.ker U)
    let mY' : MeasurableSpace Y' := mY.comap (Quotient.lift U fun _ _ h ↦ h)
    let U' : X → Y' := Quotient.mk (Setoid.ker U)
    have hcomap : mY'.comap U' = mY.comap U := by
      change (mY.comap _).comap U' = mY.comap U; rw [MeasurableSpace.comap_comp]; rfl
    obtain ⟨N, hN, φ', hφ'⟩ := hT.2 Y' U'
      ⟨measurable_iff_comap_le.mpr (hcomap ▸ hU.measurable.comap_le),
        hcomap ▸ hU.isSufficientSigma⟩
    refine ⟨N, hN, fun y ↦ if hy : ∃ x : X, U x = y then φ' (U' hy.choose) else T x₀,
      fun x hx ↦ ?_⟩
    dsimp only; split_ifs with hy
    · rw [show U' hy.choose = U' x from Quotient.sound hy.choose_spec]; exact hφ' x hx
    · exact absurd ⟨x, rfl⟩ hy
  · have hEmpty : IsEmpty X := not_nonempty_iff.mp hX
    let _ : MeasurableSpace PUnit := ⊤
    obtain ⟨_, _, φ₀, _⟩ := hT.2 PUnit (fun _ : X ↦ PUnit.unit)
      ⟨measurable_const, measurable_const.comap_le, fun _ _ ↦ ⟨0, stronglyMeasurable_const,
        fun _ ↦ Filter.Eventually.of_forall fun x ↦ hEmpty.elim x⟩⟩
    exact ⟨∅, fun _ ↦ by simp, fun _ ↦ φ₀ PUnit.unit, fun x ↦ hEmpty.elim x⟩

/-- Likelihoods at $x, x' \in X$ are proportional on $\Theta_0 \subseteq \Theta$ if
$p_\theta(x) = c\,p_\theta(x')$ for some $c > 0$ and all $\theta \in \Theta_0$. -/
def LikelihoodProportionalOn (p : Θ → X → ℝ) (Θ₀ : Set Θ) (x x' : X) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ θ ∈ Θ₀, p θ x = c * p θ x'

/-- Definitional equality for `LikelihoodProportionalOn`. -/
theorem likelihoodProportionalOn_def : (LikelihoodProportionalOn (Θ := Θ) (X := X)) =
    fun p Θ₀ x x' ↦ ∃ c : ℝ, 0 < c ∧ ∀ θ ∈ Θ₀, p θ x = c * p θ x' := by rfl

/-- Characterization of `LikelihoodProportionalOn`. -/
theorem likelihoodProportionalOn_iff {p : Θ → X → ℝ} {Θ₀ : Set Θ} {x x' : X} :
    LikelihoodProportionalOn p Θ₀ x x' ↔
      ∃ c : ℝ, 0 < c ∧ ∀ θ ∈ Θ₀, p θ x = c * p θ x' := Iff.rfl

/-- Reflexivity of `LikelihoodProportionalOn`. -/
theorem LikelihoodProportionalOn.refl (p : Θ → X → ℝ) (Θ₀ : Set Θ) (x : X) :
    LikelihoodProportionalOn p Θ₀ x x := ⟨1, zero_lt_one, fun _ _ ↦ (one_mul _).symm⟩

/-- Symmetry of `LikelihoodProportionalOn`. -/
theorem LikelihoodProportionalOn.symm {p : Θ → X → ℝ} {Θ₀ : Set Θ} {x x' : X}
    (h : LikelihoodProportionalOn p Θ₀ x x') : LikelihoodProportionalOn p Θ₀ x' x :=
  let ⟨c, hc, hEq⟩ := h
  ⟨c⁻¹, inv_pos.mpr hc, fun θ hθ ↦ by rw [hEq θ hθ, inv_mul_cancel_left₀ hc.ne']⟩

/-- Transitivity of `LikelihoodProportionalOn`. -/
theorem LikelihoodProportionalOn.trans {p : Θ → X → ℝ} {Θ₀ : Set Θ} {x y z : X}
    (hxy : LikelihoodProportionalOn p Θ₀ x y) (hyz : LikelihoodProportionalOn p Θ₀ y z) :
    LikelihoodProportionalOn p Θ₀ x z :=
  let ⟨c₁, hc₁, h₁⟩ := hxy; let ⟨c₂, hc₂, h₂⟩ := hyz
  ⟨c₁ * c₂, mul_pos hc₁ hc₂, fun θ hθ ↦ by rw [h₁ θ hθ, h₂ θ hθ, mul_assoc]⟩

/-- Antitonicity of `LikelihoodProportionalOn` in the parameter subset. -/
theorem LikelihoodProportionalOn.mono {p : Θ → X → ℝ} {Θ₁ Θ₂ : Set Θ} {x x' : X}
    (hsub : Θ₁ ⊆ Θ₂) (h : LikelihoodProportionalOn p Θ₂ x x') :
    LikelihoodProportionalOn p Θ₁ x x' :=
  let ⟨c, hc, hEq⟩ := h; ⟨c, hc, fun θ hθ ↦ hEq θ (hsub hθ)⟩

/-- Quotient characterization of `LikelihoodProportionalOn` under positivity on $\Theta_0$. -/
theorem likelihoodProportionalOn_iff_div {p : Θ → X → ℝ} {Θ₀ : Set Θ} {x x' : X}
    (hpos : ∀ θ ∈ Θ₀, 0 < p θ x') : LikelihoodProportionalOn p Θ₀ x x' ↔
      ∃ c : ℝ, 0 < c ∧ ∀ θ ∈ Θ₀, p θ x / p θ x' = c :=
  ⟨fun ⟨c, hc, hEq⟩ ↦
      ⟨c, hc, fun θ hθ ↦ by rw [hEq θ hθ, mul_div_cancel_right₀ _ (hpos θ hθ).ne']⟩,
   fun ⟨c, hc, hd⟩ ↦
      ⟨c, hc, fun θ hθ ↦ by rw [← hd θ hθ, div_mul_cancel₀ _ (hpos θ hθ).ne']⟩⟩

/-- Likelihoods at $x, x' \in X$ are proportional across $\Theta$ if
$p_\theta(x) = c\,p_\theta(x')$ for some $c > 0$ and all $\theta \in \Theta$. -/
def LikelihoodProportional (p : Θ → X → ℝ) (x x' : X) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ θ, p θ x = c * p θ x'

/-- Definitional equality for `LikelihoodProportional`. -/
theorem likelihoodProportional_def : (LikelihoodProportional (Θ := Θ) (X := X)) =
    fun p x x' ↦ ∃ c : ℝ, 0 < c ∧ ∀ θ, p θ x = c * p θ x' := by rfl

/-- Characterization of `LikelihoodProportional`. -/
theorem likelihoodProportional_iff {p : Θ → X → ℝ} {x x' : X} :
    LikelihoodProportional p x x' ↔ ∃ c : ℝ, 0 < c ∧ ∀ θ, p θ x = c * p θ x' := Iff.rfl

/-- `LikelihoodProportional` is `LikelihoodProportionalOn` on `Set.univ`. -/
theorem likelihoodProportional_iff_on_univ {p : Θ → X → ℝ} {x x' : X} :
    LikelihoodProportional p x x' ↔ LikelihoodProportionalOn p Set.univ x x' := by
  simp [likelihoodProportional_iff, likelihoodProportionalOn_iff]

/-- Reflexivity of `LikelihoodProportional`. -/
theorem LikelihoodProportional.refl (p : Θ → X → ℝ) (x : X) :
    LikelihoodProportional p x x := ⟨1, zero_lt_one, fun _ ↦ (one_mul _).symm⟩

/-- Symmetry of `LikelihoodProportional`. -/
theorem LikelihoodProportional.symm {p : Θ → X → ℝ} {x x' : X}
    (h : LikelihoodProportional p x x') : LikelihoodProportional p x' x :=
  likelihoodProportional_iff_on_univ.mpr (likelihoodProportional_iff_on_univ.mp h).symm

/-- Transitivity of `LikelihoodProportional`. -/
theorem LikelihoodProportional.trans {p : Θ → X → ℝ} {x y z : X}
    (hxy : LikelihoodProportional p x y) (hyz : LikelihoodProportional p y z) :
    LikelihoodProportional p x z := likelihoodProportional_iff_on_univ.mpr
  ((likelihoodProportional_iff_on_univ.mp hxy).trans (likelihoodProportional_iff_on_univ.mp hyz))

/-- Quotient characterization of `LikelihoodProportional` under positivity of $p_\theta(x')$. -/
theorem likelihoodProportional_iff_div {p : Θ → X → ℝ} {x x' : X}
    (hpos : ∀ θ, 0 < p θ x') :
    LikelihoodProportional p x x' ↔ ∃ c : ℝ, 0 < c ∧ ∀ θ, p θ x / p θ x' = c := by
  simpa [likelihoodProportional_iff_on_univ] using
    likelihoodProportionalOn_iff_div (Θ₀ := Set.univ) (fun θ _ ↦ hpos θ)

end CoreDefs

/-! ### Halmos–Savage dominance lemma -/

section HalmosSavage

private lemma tsum_inv_two_pow_succ_ennreal :
    ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) = 1 := by
  have h : (fun n : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ (n + 1)) =
      fun n ↦ (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ n := funext (pow_succ' _)
  rw [h, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two,
    ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top]

private lemma exists_equiv_finiteMeasure_of_sigmaFinite {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] :
    ∃ ν : Measure X, IsFiniteMeasure ν ∧ ν ≪ μ ∧ μ ≪ ν := by
  let A := spanningSets μ
  let c : ℕ → ℝ≥0∞ := fun n ↦ (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * (1 + μ (A n))⁻¹
  have hc_pos : ∀ n, 0 < c n := fun n ↦ ENNReal.mul_pos (ENNReal.pow_ne_zero (by simp) _)
    (ENNReal.inv_ne_zero.mpr (ENNReal.add_ne_top.mpr
      ⟨by simp, (measure_spanningSets_lt_top μ n).ne⟩))
  let ν : Measure X := Measure.sum fun n ↦ c n • μ.restrict (A n)
  refine ⟨ν, ⟨lt_of_le_of_lt (b := ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1)) ?_
      (by rw [tsum_inv_two_pow_succ_ennreal]; exact ENNReal.one_lt_top)⟩, ?_, ?_⟩
  · rw [Measure.sum_apply _ MeasurableSet.univ]
    refine tsum_le_tsum fun n ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, mul_assoc]
    exact mul_le_of_le_one_right' ((mul_le_mul_right le_add_self _).trans_eq
      (ENNReal.inv_mul_cancel (by positivity)
        (ENNReal.add_ne_top.mpr ⟨by simp, (measure_spanningSets_lt_top μ n).ne⟩)))
  · exact Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ by
      rw [Measure.sum_apply _ hs]
      exact tsum_eq_zero_iff.mpr fun n ↦ by
        rw [smul_apply, smul_eq_mul, Measure.restrict_apply hs,
          measure_mono_null Set.inter_subset_left hμs, mul_zero]
  · exact Measure.AbsolutelyContinuous.mk fun s hs hνs ↦ by
      rw [Measure.sum_apply _ hs, tsum_eq_zero_iff] at hνs
      rw [show s = ⋃ n, s ∩ A n by
        rw [← Set.inter_iUnion, iUnion_spanningSets, Set.inter_univ]]
      exact measure_iUnion_null fun n ↦
        (mul_eq_zero.mp (by simpa [smul_apply, smul_eq_mul,
          Measure.restrict_apply hs] using hνs n)).resolve_left (hc_pos n).ne'

private lemma measure_inter_rnDeriv_pos_eq_zero {X : Type*} [MeasurableSpace X]
    {P μ : Measure X} [SigmaFinite P] [SigmaFinite μ] (hPμ : P ≪ μ)
    {s : Set X} (hs : P s = 0) : μ (s ∩ {x | 0 < P.rnDeriv μ x}) = 0 := by
  let t := toMeasurable P s
  have ht_meas : MeasurableSet t := measurableSet_toMeasurable P s
  have hlint : ∫⁻ x in t, P.rnDeriv μ x ∂μ = 0 := by
    rw [← withDensity_apply _ ht_meas, Measure.withDensity_rnDeriv_eq P μ hPμ,
      measure_toMeasurable, hs]
  have hae : P.rnDeriv μ =ᵐ[μ.restrict t] 0 :=
    (lintegral_eq_zero_iff (Measure.measurable_rnDeriv P μ)).mp hlint
  rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' ht_meas] at hae
  exact measure_mono_null (Set.inter_subset_inter_left _ (subset_toMeasurable P s))
    (measure_mono_null (fun x hx ↦ Set.mem_inter (ne_of_gt hx.2) hx.1) hae)

private lemma exists_countable_dominating_seq
    {Θ X : Type*} [MeasurableSpace X] [Nonempty Θ]
    {P : Θ → Measure X} [∀ θ, IsFiniteMeasure (P θ)]
    {μ : Measure X} [SigmaFinite μ] (hdom : ∀ θ, P θ ≪ μ) :
    ∃ θs : ℕ → Θ, ∀ w : ℕ → ℝ≥0∞, (∀ n, 0 < w n) →
      let Q : Measure X := Measure.sum fun n ↦ w n • P (θs n)
      (∀ θ, P θ ≪ Q) ∧ Q ≪ μ ∧ (∀ s : Set X, Q s = 0 ↔ ∀ θ, P θ s = 0) := by
  obtain ⟨ν, hν_fin, _, hμν⟩ := exists_equiv_finiteMeasure_of_sigmaFinite μ
  let S : Θ → Set X := fun θ ↦ {x | 0 < (P θ).rnDeriv μ x}
  have hS_meas : ∀ θ, MeasurableSet (S θ) := fun θ ↦
    measurableSet_lt measurable_const (Measure.measurable_rnDeriv (P θ) μ)
  have hS_compl : ∀ θ, P θ (S θ)ᶜ = 0 := fun θ ↦ ae_iff.mp (Measure.rnDeriv_pos (hdom θ))
  let f : (ℕ → Θ) → ℝ := fun seq ↦ (ν (⋃ n, S (seq n))).toReal
  have hf_bdd : BddAbove (Set.range f) := ⟨(ν Set.univ).toReal, by
    rintro _ ⟨seq, rfl⟩
    exact ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (Set.subset_univ _))⟩
  let M : ℝ := ⨆ seq : ℕ → Θ, f seq
  have hex : ∀ k : ℕ, ∃ seq : ℕ → Θ, M - 1 / ((k : ℝ) + 1) < f seq := fun k ↦
    exists_lt_of_lt_ciSup (sub_lt_self M (by positivity))
  choose seq hseq using hex
  let θs : ℕ → Θ := fun m ↦ seq (Nat.unpair m).1 (Nat.unpair m).2
  let U : Set X := ⋃ m, S (θs m)
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion fun m ↦ hS_meas (θs m)
  have hU_eq : (ν U).toReal = M := by
    refine le_antisymm (le_ciSup hf_bdd θs) ?_
    by_contra hlt; push Not at hlt
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    have hsub : (⋃ n, S (seq k n)) ⊆ U := Set.iUnion_subset fun n ↦ by
      rw [← show θs (Nat.pair k n) = seq k n by simp [θs, Nat.unpair_pair]]
      exact Set.subset_iUnion (fun m ↦ S (θs m)) (Nat.pair k n)
    linarith [hseq k, ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono hsub)]
  have hS_diff_zero : ∀ θ, ν (S θ \ U) = 0 := fun θ ↦ by
    let θs' : ℕ → Θ := fun n ↦ Nat.casesOn n θ θs
    have hunion : (⋃ n, S (θs' n)) = U ∪ (S θ \ U) := by
      ext x; simp only [Set.mem_iUnion, Set.mem_union, Set.mem_sdiff, U]
      exact ⟨fun ⟨n, hn⟩ ↦ match n with
        | 0 => (em (∃ m, x ∈ S (θs m))).elim Or.inl fun h ↦ Or.inr ⟨hn, h⟩
        | m + 1 => Or.inl ⟨m, hn⟩,
        fun h ↦ h.elim (fun ⟨m, hm⟩ ↦ ⟨m + 1, hm⟩) fun ⟨hx, _⟩ ↦ ⟨0, hx⟩⟩
    have hmeas_union : ν (⋃ n, S (θs' n)) = ν U + ν (S θ \ U) := by
      rw [hunion]; exact measure_union disjoint_sdiff_self_right ((hS_meas θ).diff hU_meas)
    have htoReal : (ν U).toReal + (ν (S θ \ U)).toReal = (ν (⋃ n, S (θs' n))).toReal := by
      rw [hmeas_union, ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _)]
    have hzero : (ν (S θ \ U)).toReal = 0 := by
      linarith [le_ciSup hf_bdd θs', ENNReal.toReal_nonneg (a := ν (S θ \ U))]
    exact ((ENNReal.toReal_eq_zero_iff _).mp hzero).resolve_right (measure_ne_top ν _)
  have hU_compl : ∀ θ, P θ Uᶜ = 0 := fun θ ↦
    measure_mono_null (fun x hx ↦ (em (x ∈ S θ)).elim (fun h ↦ Or.inr ⟨h, hx⟩) Or.inl)
      (measure_union_null (hS_compl θ) (hdom θ (hμν (hS_diff_zero θ))))
  refine ⟨θs, fun w hw_pos ↦ ?_⟩
  let Q : Measure X := Measure.sum fun n ↦ w n • P (θs n)
  have hQμ : Q ≪ μ := Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ by
    rw [Measure.sum_apply _ hs]
    exact tsum_eq_zero_iff.mpr fun n ↦ by
      rw [smul_apply, smul_eq_mul, hdom (θs n) hμs, mul_zero]
  have hPQ : ∀ θ, P θ ≪ Q := fun θ ↦ Measure.AbsolutelyContinuous.mk fun s hs hQs ↦ by
    rw [Measure.sum_apply _ hs, tsum_eq_zero_iff] at hQs
    have hPn : ∀ n, P (θs n) s = 0 := fun n ↦
      (mul_eq_zero.mp (by simpa [smul_apply, smul_eq_mul] using hQs n)).resolve_left
        (hw_pos n).ne'
    have hμU : μ (s ∩ U) = 0 := by
      rw [Set.inter_iUnion]
      exact measure_iUnion_null fun n ↦ measure_inter_rnDeriv_pos_eq_zero (hdom (θs n)) (hPn n)
    exact measure_mono_null (fun x hx ↦ (em (x ∈ U)).elim (fun h ↦ Or.inl ⟨hx, h⟩) Or.inr)
      (measure_union_null (hdom θ hμU) (hU_compl θ))
  refine ⟨hPQ, hQμ, fun s ↦ ⟨fun hQs θ ↦ hPQ θ hQs, fun hPs ↦ ?_⟩⟩
  let t : Set X := ⋂ n, toMeasurable (P (θs n)) s
  have ht_meas : MeasurableSet t :=
    MeasurableSet.iInter fun n ↦ measurableSet_toMeasurable (P (θs n)) s
  refine measure_mono_null (Set.subset_iInter fun n ↦ subset_toMeasurable (P (θs n)) s) ?_
  rw [Measure.sum_apply _ ht_meas]
  exact tsum_eq_zero_iff.mpr fun n ↦ by
    have hPn : P (θs n) t = 0 := measure_mono_null (Set.iInter_subset _ n)
      (by rw [measure_toMeasurable]; exact hPs (θs n))
    rw [smul_apply, smul_eq_mul, hPn, mul_zero]

/-- **Halmos–Savage dominance lemma**: every nonempty family of probability measures dominated by
a $\sigma$-finite measure $\mu$ is equivalent to a countable convex combination
$Q = \sum_{n=0}^{\infty} w_n P_{\theta_n}$ with $0 < w_n < \infty$ and $\sum_n w_n = 1$. -/
theorem exists_countable_dominating_probMeasure
    {Θ X : Type*} [MeasurableSpace X] [Nonempty Θ]
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {μ : Measure X} [SigmaFinite μ] (hdom : ∀ θ, P θ ≪ μ) :
    ∃ (θs : ℕ → Θ) (w : ℕ → ℝ≥0∞),
      (∀ n, 0 < w n) ∧ (∀ n, w n ≠ ∞) ∧ (∑' n, w n = 1) ∧
      let Q : Measure X := Measure.sum (fun n ↦ w n • P (θs n))
      IsProbabilityMeasure Q ∧
        (∀ θ, P θ ≪ Q) ∧ Q ≪ μ ∧ (∀ s : Set X, Q s = 0 ↔ ∀ θ, P θ s = 0) := by
  obtain ⟨θs, hseq⟩ := exists_countable_dominating_seq hdom
  let w : ℕ → ℝ≥0∞ := fun n ↦ (2 : ℝ≥0∞)⁻¹ ^ (n + 1)
  have hw_pos : ∀ n, 0 < w n := fun n ↦ ENNReal.pow_pos (by simp) _
  obtain ⟨hPQ, hQμ, hnull⟩ := hseq w hw_pos
  exact ⟨θs, w, hw_pos, fun _ ↦ ENNReal.pow_ne_top (by simp), tsum_inv_two_pow_succ_ennreal,
    ⟨by rw [Measure.sum_apply _ MeasurableSet.univ]
        simpa [smul_apply, smul_eq_mul] using tsum_inv_two_pow_succ_ennreal⟩,
    hPQ, hQμ, hnull⟩

/-- **Halmos–Savage dominance lemma (finite-measure form)**: every nonempty family of finite
measures dominated by a $\sigma$-finite measure $\mu$ is equivalent to a finite countable
combination $Q = \sum_{n=0}^{\infty} w_n P_{\theta_n}$ with $0 < w_n < \infty$. -/
theorem exists_countable_dominating_finiteMeasure
    {Θ X : Type*} [MeasurableSpace X] [Nonempty Θ]
    {P : Θ → Measure X} [∀ θ, IsFiniteMeasure (P θ)]
    {μ : Measure X} [SigmaFinite μ] (hdom : ∀ θ, P θ ≪ μ) :
    ∃ (θs : ℕ → Θ) (w : ℕ → ℝ≥0∞),
      (∀ n, 0 < w n) ∧ (∀ n, w n ≠ ∞) ∧
      let Q : Measure X := Measure.sum (fun n ↦ w n • P (θs n))
      IsFiniteMeasure Q ∧
        (∀ θ, P θ ≪ Q) ∧ Q ≪ μ ∧ (∀ s : Set X, Q s = 0 ↔ ∀ θ, P θ s = 0) := by
  obtain ⟨θs, hseq⟩ := exists_countable_dominating_seq hdom
  let w : ℕ → ℝ≥0∞ :=
    fun n ↦ (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * (1 + P (θs n) Set.univ)⁻¹
  have hw_pos : ∀ n, 0 < w n := fun n ↦ ENNReal.mul_pos (ENNReal.pow_ne_zero (by simp) _)
    (ENNReal.inv_ne_zero.mpr (ENNReal.add_ne_top.mpr ⟨by simp, measure_ne_top _ _⟩))
  obtain ⟨hPQ, hQμ, hnull⟩ := hseq w hw_pos
  refine ⟨θs, w, hw_pos, fun n ↦ ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp))
    (ENNReal.inv_ne_top.mpr (by positivity)), ⟨?_⟩, hPQ, hQμ, hnull⟩
  rw [Measure.sum_apply _ MeasurableSet.univ]
  refine lt_of_le_of_lt (tsum_le_tsum fun n ↦ ?_)
    (by rw [tsum_inv_two_pow_succ_ennreal]; exact ENNReal.one_lt_top)
  rw [smul_apply, smul_eq_mul, mul_assoc]
  exact mul_le_of_le_one_right' ((mul_le_mul_right le_add_self _).trans_eq
    (ENNReal.inv_mul_cancel (by positivity)
      (ENNReal.add_ne_top.mpr ⟨by simp, measure_ne_top _ _⟩)))

end HalmosSavage

/-! ### Halmos–Savage and Fisher–Neyman factorization theorems -/

section Factorization

variable {Θ X S Y : Type*}

/-- **Halmos–Savage sufficiency criterion (finite-measure density form)**: if $Q$ is a finite
measure and each finite measure $P_\theta = Q.\mathrm{withDensity}(g_\theta)$ has an $m$-measurable
density $g_\theta$ with respect to $m \le m_0$, then $m$ is sufficient for $\{P_\theta\}$. -/
theorem isSufficientSigma_of_withDensity_measurable_of_isFiniteMeasure
    {m : MeasurableSpace X} [m₀ : MeasurableSpace X]
    {Q : Measure X} [IsFiniteMeasure Q] {P : Θ → Measure X} [∀ θ, IsFiniteMeasure (P θ)]
    (hm : m ≤ m₀) {g : Θ → X → ℝ≥0∞} (hg_meas : ∀ θ, Measurable[m] (g θ))
    (hP : ∀ θ, P θ = Q.withDensity (g θ)) : IsSufficientSigma P m := by
  refine ⟨hm, fun A hA ↦
    ⟨Q[A.indicator (1 : X → ℝ) | m], stronglyMeasurable_condExp, fun θ ↦ ?_⟩⟩
  have : SigmaFinite (Q.trim hm) := (isFiniteMeasure_trim hm).toSigmaFinite
  rw [hP θ]
  have : IsFiniteMeasure (Q.withDensity (g θ)) := by rw [← hP θ]; infer_instance
  have hg_aem : AEMeasurable (g θ) Q := ((hg_meas θ).mono hm le_rfl).aemeasurable
  have hg_int : Integrable (fun y ↦ (g θ y).toReal) Q :=
    integrable_toReal_of_lintegral_ne_top hg_aem
      (isFiniteMeasure_withDensity_iff.mp (inferInstance : IsFiniteMeasure (Q.withDensity (g θ))))
  have hg_sm : StronglyMeasurable[m] (fun y ↦ (g θ y).toReal) :=
    (ENNReal.measurable_toReal.comp (hg_meas θ)).stronglyMeasurable
  have hA_int : Integrable (A.indicator (1 : X → ℝ)) Q := integrable_indicator_one hA
  have hmul_int : Integrable (fun y ↦ (g θ y).toReal * A.indicator (1 : X → ℝ) y) Q :=
    hg_int.mono' ((hg_sm.mono hm).aestronglyMeasurable.mul hA_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        by_cases hx : x ∈ A <;> simp [hx, ENNReal.toReal_nonneg])
  have hce_g : Q[fun y ↦ (g θ y).toReal | m] = fun y ↦ (g θ y).toReal :=
    condExp_of_stronglyMeasurable hm hg_sm hg_int
  have hpull_P := (withDensity_absolutelyContinuous Q (g θ)).ae_le
    (condExp_mul_of_stronglyMeasurable_left hg_sm hmul_int hA_int)
  filter_upwards [condExp_withDensity_eq_div hm hg_aem (integrable_indicator_one hA),
    condExp_toReal_pos_withDensity hm hg_aem, hpull_P] with x hdivx hposx hpullx
  rw [hce_g] at hdivx hposx
  change Q[fun y ↦ (g θ y).toReal * A.indicator (1 : X → ℝ) y | m] x =
    (g θ x).toReal * Q[A.indicator (1 : X → ℝ) | m] x at hpullx
  rw [hdivx, hpullx, mul_div_cancel_left₀ _ hposx.ne']

/-- **Halmos–Savage sufficiency criterion (density form)**: if $Q$ is a probability measure and
each $P_\theta = Q.\mathrm{withDensity}(g_\theta)$ has an $m$-measurable density $g_\theta$ with
respect to $m \le m_0$, then $m$ is sufficient for $\{P_\theta\}$. -/
theorem isSufficientSigma_of_withDensity_measurable
    {m : MeasurableSpace X} [m₀ : MeasurableSpace X]
    {Q : Measure X} [IsProbabilityMeasure Q]
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    (hm : m ≤ m₀) {g : Θ → X → ℝ≥0∞} (hg_meas : ∀ θ, Measurable[m] (g θ))
    (hP : ∀ θ, P θ = Q.withDensity (g θ)) : IsSufficientSigma P m :=
  isSufficientSigma_of_withDensity_measurable_of_isFiniteMeasure hm hg_meas hP

/-- **Forward Fisher–Neyman factorization ($\sigma$-algebra form, `ℝ≥0∞` densities)**:
if $P_\theta = \mu.\mathrm{withDensity}(p_\theta)$ with $p_\theta = g_\theta \cdot h$ $\mu$-a.e.
for $m$-measurable $g_\theta$ and measurable $h$, then $m$ is sufficient. -/
theorem isSufficientSigma_of_factorization_ennreal
    {m : MeasurableSpace X} [m₀ : MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    (hm : m ≤ m₀) {p : Θ → X → ℝ≥0∞} (hP : ∀ θ, P θ = μ.withDensity (p θ))
    {h : X → ℝ≥0∞} (hh : Measurable h)
    {g : Θ → X → ℝ≥0∞} (hg : ∀ θ, Measurable[m] (g θ))
    (hfac : ∀ θ, p θ =ᵐ[μ] fun x ↦ g θ x * h x) : IsSufficientSigma P m := by
  by_cases hΘ : Nonempty Θ
  · have hdom : ∀ θ, P θ ≪ μ := fun θ ↦ by
      rw [hP θ]; exact withDensity_absolutelyContinuous μ (p θ)
    obtain ⟨θs, w, _, _, hQ_fin, hPQ, _, _⟩ := exists_countable_dominating_finiteMeasure hdom
    let Q : Measure X := Measure.sum fun n ↦ w n • P (θs n)
    have : IsFiniteMeasure Q := hQ_fin
    let G₀ : X → ℝ≥0∞ := fun x ↦ ∑' n, w n * g (θs n) x
    have hG₀_meas : Measurable[m] G₀ := by
      let _ : MeasurableSpace X := m
      exact Measurable.tsum fun n ↦ measurable_const.mul (hg (θs n))
    have hG₀_m₀ : Measurable G₀ := hG₀_meas.mono hm le_rfl
    have hP_gh : ∀ θ, P θ = μ.withDensity (fun x ↦ g θ x * h x) := fun θ ↦ by
      rw [hP θ, withDensity_congr_ae (hfac θ)]
    have hQ_dens : Q = μ.withDensity (fun x ↦ G₀ x * h x) := by
      ext A hA
      rw [Measure.sum_apply _ hA, withDensity_apply _ hA]
      simp only [smul_apply, smul_eq_mul]
      have hterm (n) : w n * P (θs n) A = ∫⁻ x in A, w n * (g (θs n) x * h x) ∂μ := by
        rw [hP_gh (θs n), withDensity_apply _ hA, ← lintegral_const_mul (w n)
          (f := fun x ↦ g (θs n) x * h x) (((hg (θs n)).mono hm le_rfl).mul hh)]
      simp_rw [hterm]
      rw [← lintegral_tsum (f := fun n x ↦ w n * (g (θs n) x * h x)) fun n ↦
        (measurable_const.mul (((hg (θs n)).mono hm le_rfl).mul hh)).aemeasurable]
      exact setLIntegral_congr_fun hA fun _ _ ↦ by
        simp_rw [G₀, ← mul_assoc, ENNReal.tsum_mul_right]
    have hGh_lt_top : ∀ᵐ x ∂μ, G₀ x * h x < ∞ := ae_lt_top (hG₀_m₀.mul hh)
      ((isFiniteMeasure_withDensity_iff (μ := μ) (f := fun x ↦ G₀ x * h x)).mp
        (by rw [← hQ_dens]; infer_instance))
    let q : Θ → X → ℝ≥0∞ := fun θ x ↦ g θ x / G₀ x
    have hq_meas : ∀ θ, Measurable[m] (q θ) := fun θ ↦ (hg θ).div hG₀_meas
    refine isSufficientSigma_of_withDensity_measurable_of_isFiniteMeasure (Q := Q) hm hq_meas
      fun θ ↦ ?_
    rw [hQ_dens, ← withDensity_mul μ (f := fun x ↦ G₀ x * h x) (hG₀_m₀.mul hh)
      ((hq_meas θ).mono hm le_rfl), hP_gh θ]
    refine withDensity_congr_ae ?_
    let Z : Set X := {x | G₀ x * h x = 0}
    have hZ_meas : MeasurableSet Z := measurableSet_eq_fun (hG₀_m₀.mul hh) measurable_const
    have hQZ : Q Z = 0 := by
      rw [hQ_dens, withDensity_apply _ hZ_meas]; exact setLIntegral_eq_zero hZ_meas fun _ hx ↦ hx
    have hzero_on_Z : ∀ᵐ x ∂μ, x ∈ Z → g θ x * h x = 0 := (ae_restrict_iff' hZ_meas).mp
      ((lintegral_eq_zero_iff (((hg θ).mono hm le_rfl).mul hh)).mp (by
        rw [← withDensity_apply (g θ * h) hZ_meas]
        exact (hP_gh θ).symm ▸ hPQ θ hQZ))
    filter_upwards [hGh_lt_top, hzero_on_Z] with x hlt hZ
    change g θ x * h x = (G₀ x * h x) * (g θ x / G₀ x)
    by_cases hGh0 : G₀ x * h x = 0
    · rw [hGh0, zero_mul, hZ hGh0]
    · have hGtop : G₀ x ≠ ∞ := fun htop ↦ by
        rw [htop, ENNReal.top_mul (right_ne_zero_of_mul hGh0)] at hlt; exact lt_irrefl ∞ hlt
      calc g θ x * h x
          = (G₀ x * (g θ x / G₀ x)) * h x := by
            rw [ENNReal.mul_div_cancel (left_ne_zero_of_mul hGh0) hGtop]
        _ = (G₀ x * h x) * (g θ x / G₀ x) := by ring
  · exact ⟨hm, fun _ _ ↦
      ⟨0, stronglyMeasurable_const, fun θ ↦ (not_nonempty_iff.mp hΘ).elim θ⟩⟩

/-- **Forward Fisher–Neyman factorization (statistic form, `ℝ≥0∞`-valued densities)**:
if $P_\theta = \mu.\mathrm{withDensity}(p_\theta)$ with $p_\theta(x) = g_\theta(T(x)) h(x)$
$\mu$-a.e. for measurable $T$, $h$, and $g_\theta$, then $T$ is sufficient. -/
theorem isCondExpSufficient_of_factorization_ennreal
    [MeasurableSpace X] [mS : MeasurableSpace S]
    {μ : Measure X} [SigmaFinite μ] {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {p : Θ → X → ℝ≥0∞} (hP : ∀ θ, P θ = μ.withDensity (p θ))
    {T : X → S} (hT : Measurable T) {h : X → ℝ≥0∞} (hh : Measurable h)
    {g : Θ → S → ℝ≥0∞} (hg : ∀ θ, Measurable (g θ))
    (hfac : ∀ θ, p θ =ᵐ[μ] fun x ↦ g θ (T x) * h x) : IsCondExpSufficient P T :=
  ⟨hT, isSufficientSigma_of_factorization_ennreal hT.comap_le hP hh
    (fun θ ↦ (hg θ).comp (Measurable.of_comap_le le_rfl)) hfac⟩

/-- **Forward Fisher–Neyman factorization ($\sigma$-algebra form, real-valued densities)**:
if $P_\theta$ has density $p_\theta = g_\theta \cdot h$ $\mu$-a.e. with $m$-measurable
nonnegative $g_\theta$ and measurable $h$, then $m$ is sufficient. -/
theorem isSufficientSigma_of_factorization
    {m : MeasurableSpace X} [m₀ : MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    (hm : m ≤ m₀) {p : Θ → X → ℝ}
    (hP : ∀ θ, P θ = μ.withDensity (fun x ↦ ENNReal.ofReal (p θ x)))
    {h : X → ℝ} (hh : Measurable h)
    {g : Θ → X → ℝ} (hg : ∀ θ, Measurable[m] (g θ)) (hg_nn : ∀ θ x, 0 ≤ g θ x)
    (hfac : ∀ θ, p θ =ᵐ[μ] fun x ↦ g θ x * h x) : IsSufficientSigma P m := by
  refine isSufficientSigma_of_factorization_ennreal hm hP (ENNReal.measurable_ofReal.comp hh)
    (fun θ ↦ ENNReal.measurable_ofReal.comp (hg θ)) fun θ ↦ ?_
  filter_upwards [hfac θ] with x hx; rw [hx, ENNReal.ofReal_mul (hg_nn θ x)]; rfl

/-- **Forward Fisher–Neyman factorization (statistic form, real-valued densities)**:
if $P_\theta$ has density $p_\theta(x) = g_\theta(T(x)) h(x)$ $\mu$-a.e. for measurable $T$, $h$,
and nonnegative measurable $g_\theta$, then $T$ is sufficient. -/
theorem isCondExpSufficient_of_factorization [MeasurableSpace X] [mS : MeasurableSpace S]
    {μ : Measure X} [SigmaFinite μ] {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {p : Θ → X → ℝ} (hP : ∀ θ, P θ = μ.withDensity (fun x ↦ ENNReal.ofReal (p θ x)))
    {T : X → S} (hT : Measurable T) {h : X → ℝ} (hh : Measurable h)
    {g : Θ → S → ℝ} (hg : ∀ θ, Measurable (g θ)) (hg_nn : ∀ θ s, 0 ≤ g θ s)
    (hfac : ∀ θ, p θ =ᵐ[μ] fun x ↦ g θ (T x) * h x) : IsCondExpSufficient P T :=
  ⟨hT, isSufficientSigma_of_factorization hT.comap_le hP hh
    (fun θ ↦ (hg θ).comp (Measurable.of_comap_le le_rfl)) (fun θ x ↦ hg_nn θ (T x)) hfac⟩

private lemma condExp_indicator_ae_bdd {m : MeasurableSpace X} [m₀ : MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (hm : m ≤ m₀) {A : Set X} (hA : MeasurableSet A) :
    ∀ᵐ x ∂μ, ‖μ[A.indicator (1 : X → ℝ) | m] x‖ ≤ 1 := by
  have h0 : 0 ≤ᵐ[μ] μ[A.indicator (1 : X → ℝ) | m] :=
    condExp_nonneg (Filter.Eventually.of_forall fun x ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
  have h1 : μ[A.indicator (1 : X → ℝ) | m] ≤ᵐ[μ] (1 : X → ℝ) := by
    have hle : A.indicator (1 : X → ℝ) ≤ᵐ[μ] (1 : X → ℝ) :=
      Filter.Eventually.of_forall fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]
    have hce1 : μ[(1 : X → ℝ) | m] = (1 : X → ℝ) := condExp_const hm (1 : ℝ)
    simpa [hce1] using condExp_mono (m := m) (integrable_indicator_one hA) integrable_one_real hle
  filter_upwards [h0, h1] with x h0x h1x
  rw [Real.norm_eq_abs, abs_of_nonneg h0x]; exact h1x

private lemma condExp_indicator_ae_eq_of_sum {m : MeasurableSpace X} [m₀ : MeasurableSpace X]
    {P : Θ → Measure X} [∀ θ, IsFiniteMeasure (P θ)] (hm : m ≤ m₀)
    {θs : ℕ → Θ} {w : ℕ → ℝ≥0∞}
    (hQ_fin : IsFiniteMeasure (Measure.sum fun n ↦ w n • P (θs n)))
    {A : Set X} (hA : MeasurableSet A) {ψ : X → ℝ} (hψ_sm : StronglyMeasurable[m] ψ)
    (hψ_eq : ∀ θ, (P θ)[A.indicator (1 : X → ℝ) | m] =ᵐ[P θ] ψ) :
    (Measure.sum fun n ↦ w n • P (θs n))[A.indicator (1 : X → ℝ) | m] =ᵐ[
      Measure.sum fun n ↦ w n • P (θs n)] ψ := by
  let Q : Measure X := Measure.sum fun n ↦ w n • P (θs n)
  have : IsFiniteMeasure Q := hQ_fin
  have : SigmaFinite (Q.trim hm) := (isFiniteMeasure_trim hm).toSigmaFinite
  have hψ_bdd_Q : ∀ᵐ x ∂Q, ‖ψ x‖ ≤ 1 := by
    rw [Measure.ae_sum_iff]; refine fun n ↦ Measure.ae_smul_measure ?_ (w n)
    filter_upwards [hψ_eq (θs n), condExp_indicator_ae_bdd (μ := P (θs n)) hm hA] with x h1 h2
    rwa [← h1]
  have hψ_int : Integrable ψ Q :=
    (integrable_const (1 : ℝ)).mono' (hψ_sm.mono hm).aestronglyMeasurable hψ_bdd_Q
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm (integrable_indicator_one hA)
    (fun _ _ _ ↦ hψ_int.integrableOn) ?_ hψ_sm.aestronglyMeasurable).symm
  intro s hs _
  have hQ_res : Q.restrict s = Measure.sum fun n ↦ w n • (P (θs n)).restrict s := by
    rw [Measure.restrict_sum _ (hm s hs)]; congr 1; ext n; rw [Measure.restrict_smul]
  change ∫ x, ψ x ∂Q.restrict s = ∫ x, A.indicator (1 : X → ℝ) x ∂Q.restrict s
  rw [hQ_res, integral_sum_measure (hQ_res ▸ hψ_int.integrableOn),
    integral_sum_measure (hQ_res ▸ (integrable_indicator_one hA).integrableOn)]
  refine tsum_congr fun n ↦ ?_
  rw [integral_smul_measure, integral_smul_measure]; congr 1
  calc ∫ x in s, ψ x ∂P (θs n)
      = ∫ x in s, (P (θs n))[A.indicator (1 : X → ℝ) | m] x ∂P (θs n) :=
        setIntegral_congr_ae (hm s hs) ((hψ_eq (θs n)).symm.mono fun _ hx _ ↦ hx)
    _ = ∫ x in s, A.indicator (1 : X → ℝ) x ∂P (θs n) :=
        setIntegral_condExp hm (integrable_indicator_one hA) hs

/-- **Converse Halmos–Savage Radon–Nikodym characterization (finite-measure form)**: if
$Q = \sum_n w_n P_{\theta_n}$ is finite, dominates $\{P_\theta\}$, and $m$ is sufficient, then
$P_\theta$ has the $m$-measurable density $\mathbb{E}_Q[\frac{dP_\theta}{dQ} \mid m]$ with
respect to $Q$. -/
theorem rnDeriv_ae_eq_condExp_of_isSufficientSigma_of_isFiniteMeasure
    {m : MeasurableSpace X} [m₀ : MeasurableSpace X]
    {P : Θ → Measure X} [∀ θ, IsFiniteMeasure (P θ)] (hS : IsSufficientSigma P m)
    {θs : ℕ → Θ} {w : ℕ → ℝ≥0∞}
    (hQ_fin : IsFiniteMeasure (Measure.sum fun n ↦ w n • P (θs n)))
    (hPQ : ∀ θ, P θ ≪ Measure.sum fun n ↦ w n • P (θs n)) (θ : Θ) :
    let Q : Measure X := Measure.sum fun n ↦ w n • P (θs n)
    P θ = Q.withDensity
      (fun x ↦ ENNReal.ofReal (Q[fun y ↦ ((P θ).rnDeriv Q y).toReal | m] x)) := by
  intro Q
  have : IsFiniteMeasure Q := hQ_fin
  have : SigmaFinite (Q.trim hS.le) := (isFiniteMeasure_trim hS.le).toSigmaFinite
  let f : X → ℝ := fun y ↦ ((P θ).rnDeriv Q y).toReal
  let g : X → ℝ := Q[f | m]
  have hP_dens : P θ = Q.withDensity ((P θ).rnDeriv Q) :=
    (Measure.withDensity_rnDeriv_eq (P θ) Q (hPQ θ)).symm
  have hf_int : Integrable f Q := integrable_toReal_of_lintegral_ne_top
    (Measure.measurable_rnDeriv (P θ) Q).aemeasurable
    ((isFiniteMeasure_withDensity_iff (μ := Q) (f := (P θ).rnDeriv Q)).mp
      (by rw [← hP_dens]; infer_instance))
  have hg_int : Integrable g Q := integrable_condExp
  ext A hA
  obtain ⟨ψ, hψ_sm, hψ_eq⟩ := hS.exists_condExp_indicator hA
  have hψ_Q : Q[A.indicator (1 : X → ℝ) | m] =ᵐ[Q] ψ :=
    condExp_indicator_ae_eq_of_sum hS.le hQ_fin hA hψ_sm hψ_eq
  have hψ_bdd_Q : ∀ᵐ x ∂Q, ‖ψ x‖ ≤ 1 := by
    filter_upwards [hψ_Q, condExp_indicator_ae_bdd (μ := Q) hS.le hA] with x h1 h2; rwa [← h1]
  have hψf_int : Integrable (fun x ↦ ψ x * f x) Q :=
    hf_int.norm.mono' ((hψ_sm.mono hS.le).aestronglyMeasurable.mul hf_int.aestronglyMeasurable)
      (hψ_bdd_Q.mono fun x hx ↦ by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg (f x)) hx)
  have hgA_int : Integrable (fun x ↦ g x * A.indicator (1 : X → ℝ) x) Q :=
    hg_int.norm.mono'
      (hg_int.aestronglyMeasurable.mul (integrable_indicator_one hA).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ by by_cases hx : x ∈ A <;> simp [hx])
  have htoReal_eq : (P θ A).toReal = ∫ x in A, g x ∂Q := calc
    (P θ A).toReal = ∫ x, A.indicator (1 : X → ℝ) x ∂P θ := by
        rw [integral_indicator_one hA, Measure.real]
    _ = ∫ x, (P θ)[A.indicator (1 : X → ℝ) | m] x ∂P θ := (integral_condExp hS.le).symm
    _ = ∫ x, ψ x ∂P θ := integral_congr_ae (hψ_eq θ)
    _ = ∫ x, f x * ψ x ∂Q := by
        rw [hP_dens, integral_withDensity_eq_integral_toReal_smul
          (Measure.measurable_rnDeriv (P θ) Q) (Measure.rnDeriv_lt_top (P θ) Q)]
        simp only [smul_eq_mul, f]
    _ = ∫ x, ψ x * f x ∂Q :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
    _ = ∫ x, Q[fun y ↦ ψ y * f y | m] x ∂Q := (integral_condExp hS.le).symm
    _ = ∫ x, ψ x * g x ∂Q :=
        integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hψ_sm hψf_int hf_int)
    _ = ∫ x, g x * Q[A.indicator (1 : X → ℝ) | m] x ∂Q :=
        integral_congr_ae (hψ_Q.mono fun _ hx ↦ by dsimp only; rw [hx, mul_comm])
    _ = ∫ x, Q[fun y ↦ g y * A.indicator (1 : X → ℝ) y | m] x ∂Q :=
        integral_congr_ae (condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp
          hgA_int (integrable_indicator_one hA)).symm
    _ = ∫ x, g x * A.indicator (1 : X → ℝ) x ∂Q := integral_condExp hS.le
    _ = ∫ x in A, g x ∂Q := by
        rw [← integral_indicator hA]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ A <;> simp [hx])
  rw [withDensity_apply _ hA, ← ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn
      (ae_restrict_of_ae (condExp_nonneg (Filter.Eventually.of_forall
        fun _ ↦ ENNReal.toReal_nonneg))),
    ← htoReal_eq, ENNReal.ofReal_toReal (measure_ne_top (P θ) A)]

/-- **Converse Halmos–Savage Radon–Nikodym characterization**: if $Q = \sum_n w_n P_{\theta_n}$
dominates $\{P_\theta\}$ and $m$ is sufficient, then $P_\theta$ has the $m$-measurable density
$\mathbb{E}_Q[\frac{dP_\theta}{dQ} \mid m]$ with respect to $Q$. -/
theorem rnDeriv_ae_eq_condExp_of_isSufficientSigma
    {m : MeasurableSpace X} [m₀ : MeasurableSpace X]
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)] (hS : IsSufficientSigma P m)
    {θs : ℕ → Θ} {w : ℕ → ℝ≥0∞}
    (hQ_prob : IsProbabilityMeasure (Measure.sum fun n ↦ w n • P (θs n)))
    (hPQ : ∀ θ, P θ ≪ Measure.sum fun n ↦ w n • P (θs n)) (θ : Θ) :
    let Q : Measure X := Measure.sum fun n ↦ w n • P (θs n)
    P θ = Q.withDensity
      (fun x ↦ ENNReal.ofReal (Q[fun y ↦ ((P θ).rnDeriv Q y).toReal | m] x)) :=
  haveI := hQ_prob
  rnDeriv_ae_eq_condExp_of_isSufficientSigma_of_isFiniteMeasure hS inferInstance hPQ θ

private lemma exists_sigmaAlgebra_factorization_real_of_dominated
    {m : MeasurableSpace X} [m₀ : MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {P : Θ → Measure X} [∀ θ, IsFiniteMeasure (P θ)]
    (hdom : ∀ θ, P θ ≪ μ) (hS : IsSufficientSigma P m) :
    ∃ (h : X → ℝ) (g : Θ → X → ℝ),
      Measurable h ∧ (∀ x, 0 ≤ h x) ∧ (∀ θ, P θ {x | h x = 0} = 0) ∧
      (∀ θ, Measurable[m] (g θ)) ∧ (∀ θ x, 0 ≤ g θ x) ∧
      (∀ θ, P θ = μ.withDensity (fun x ↦ ENNReal.ofReal (g θ x * h x))) := by
  by_cases hΘ : Nonempty Θ
  · obtain ⟨θs, w, _, _, hQ_fin, hPQ, hQμ, _⟩ :=
      exists_countable_dominating_finiteMeasure hdom
    let Q : Measure X := Measure.sum fun n ↦ w n • P (θs n)
    have : IsFiniteMeasure Q := hQ_fin
    let h : X → ℝ := fun x ↦ (Q.rnDeriv μ x).toReal
    have hQ_rn_lt : ∀ᵐ x ∂μ, Q.rnDeriv μ x < ∞ := Measure.rnDeriv_lt_top Q μ
    let g : Θ → X → ℝ := fun θ x ↦ max (Q[fun y ↦ ((P θ).rnDeriv Q y).toReal | m] x) 0
    have hg_meas : ∀ θ, Measurable[m] (g θ) := fun θ ↦
      stronglyMeasurable_condExp.measurable.max measurable_const
    refine ⟨h, g, ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv Q μ),
      fun _ ↦ ENNReal.toReal_nonneg, fun θ ↦ hPQ θ (measure_mono_null
        (fun _ (hx : h _ = 0) ↦ not_not.mpr hx) (ae_iff.mp
          (((Measure.rnDeriv_pos hQμ).and (hQμ.ae_le hQ_rn_lt)).mono fun _ ⟨hp, hl⟩ ↦
            (ENNReal.toReal_pos hp.ne' hl.ne).ne'))),
      hg_meas, fun _ _ ↦ le_max_right _ _, fun θ ↦ ?_⟩
    have hP_Q : P θ = Q.withDensity (fun x ↦ ENNReal.ofReal (g θ x)) := by
      rw [rnDeriv_ae_eq_condExp_of_isSufficientSigma_of_isFiniteMeasure hS hQ_fin hPQ θ]
      refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [g]
      rcases le_total (Q[fun y ↦ ((P θ).rnDeriv Q y).toReal | m] x) 0 with hle | hge
      · rw [max_eq_right hle, ENNReal.ofReal_eq_zero.mpr hle, ENNReal.ofReal_zero]
      · rw [max_eq_left hge]
    have hmul := (withDensity_mul μ (Measure.measurable_rnDeriv Q μ)
      (ENNReal.measurable_ofReal.comp ((hg_meas θ).mono hS.le le_rfl))).symm
    dsimp only [Function.comp_def] at hmul
    rw [hP_Q, ← Measure.withDensity_rnDeriv_eq Q μ hQμ, hmul]
    refine withDensity_congr_ae (hQ_rn_lt.mono fun x hlt ↦ ?_)
    change Q.rnDeriv μ x * ENNReal.ofReal (g θ x) = ENNReal.ofReal (g θ x * h x)
    rw [mul_comm (g θ x) (h x), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hlt.ne]
  · have hE : IsEmpty Θ := not_nonempty_iff.mp hΘ
    exact ⟨fun _ ↦ 1, hE.elim, measurable_const, fun _ ↦ zero_le_one,
      hE.elim, hE.elim, hE.elim, hE.elim⟩

/-- **Converse Fisher–Neyman factorization (finite-measure `ℝ≥0∞`-density form)**: if
$T : X \to S$ is sufficient for a family of finite measures dominated by a $\sigma$-finite
measure $\mu$, then $P_\theta = \mu.\mathrm{withDensity}(x \mapsto g_\theta(T x) \cdot h(x))$
with measurable `g θ : S → ℝ≥0∞` and `h : X → ℝ≥0∞`. -/
theorem exists_withDensity_factorization_ennreal_of_isCondExpSufficient
    [m₀ : MeasurableSpace X] [mS : MeasurableSpace S]
    {P : Θ → Measure X} [∀ θ, IsFiniteMeasure (P θ)]
    {μ : Measure X} [SigmaFinite μ] (hμ : ∀ θ, P θ ≪ μ)
    {T : X → S} (hT : IsCondExpSufficient P T) :
    ∃ (g : Θ → S → ℝ≥0∞) (h : X → ℝ≥0∞),
      (∀ θ, Measurable (g θ)) ∧ Measurable h ∧
      ∀ θ, P θ = μ.withDensity (fun x ↦ g θ (T x) * h x) := by
  obtain ⟨h, g₀, hh_meas, hh_nn, _, hg₀_meas, hg₀_nn, hP⟩ :=
    exists_sigmaAlgebra_factorization_real_of_dominated hμ hT.isSufficientSigma
  choose g₁ hg₁_meas hg₁_eq using fun θ ↦ (hg₀_meas θ).exists_eq_measurable_comp
  refine ⟨fun θ s ↦ ENNReal.ofReal (max (g₁ θ s) 0), fun x ↦ ENNReal.ofReal (h x),
    fun θ ↦ ENNReal.measurable_ofReal.comp ((hg₁_meas θ).max measurable_const),
    ENNReal.measurable_ofReal.comp hh_meas, fun θ ↦ ?_⟩
  rw [hP θ]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have h1 : g₁ θ (T x) = g₀ θ x := (congrFun (hg₁_eq θ) x).symm
  dsimp only
  rw [h1, max_eq_left (hg₀_nn θ x), ENNReal.ofReal_mul (hg₀_nn θ x)]

/-- **Converse Fisher–Neyman factorization ($\sigma$-algebra form)**: if $m \le m_0$ is
sufficient for a dominated family $\{P_\theta\}$ with nonnegative measurable densities $p_\theta$,
then $p_\theta = g_\theta \cdot h$ $\mu$-a.e. for $m$-measurable nonnegative $g_\theta$ and
measurable nonnegative $h$ with $P_\theta(\{h = 0\}) = 0$. -/
theorem exists_factorization_of_isSufficientSigma
    {m : MeasurableSpace X} [m₀ : MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {p : Θ → X → ℝ} (hp_meas : ∀ θ, Measurable (p θ)) (hp_nn : ∀ θ x, 0 ≤ p θ x)
    (hP : ∀ θ, P θ = μ.withDensity (fun x ↦ ENNReal.ofReal (p θ x)))
    (hS : IsSufficientSigma P m) :
    ∃ (h : X → ℝ) (g : Θ → X → ℝ),
      Measurable h ∧ (∀ x, 0 ≤ h x) ∧ (∀ θ, P θ {x | h x = 0} = 0) ∧
      (∀ θ, Measurable[m] (g θ)) ∧ (∀ θ x, 0 ≤ g θ x) ∧
      (∀ θ, p θ =ᵐ[μ] fun x ↦ g θ x * h x) := by
  have hdom : ∀ θ, P θ ≪ μ := fun θ ↦ by
    rw [hP θ]; exact withDensity_absolutelyContinuous μ _
  obtain ⟨h, g, hh_meas, hh_nn, hh_pos, hg_meas, hg_nn, hP_gh⟩ :=
    exists_sigmaAlgebra_factorization_real_of_dominated hdom hS
  refine ⟨h, g, hh_meas, hh_nn, hh_pos, hg_meas, hg_nn, fun θ ↦ ?_⟩
  have hdens_eq : μ.withDensity (fun x ↦ ENNReal.ofReal (p θ x)) =
      μ.withDensity (fun x ↦ ENNReal.ofReal (g θ x * h x)) := (hP θ).symm.trans (hP_gh θ)
  have hae_enn := (withDensity_eq_iff_of_sigmaFinite
    (ENNReal.measurable_ofReal.comp (hp_meas θ)).aemeasurable
    (ENNReal.measurable_ofReal.comp
      (((hg_meas θ).mono hS.le le_rfl).mul hh_meas)).aemeasurable).mp hdens_eq
  filter_upwards [hae_enn] with x hx
  have htoReal := congrArg ENNReal.toReal hx
  dsimp only [Function.comp_apply] at htoReal
  rwa [ENNReal.toReal_ofReal (hp_nn θ x), Pi.mul_apply,
    ENNReal.toReal_ofReal (mul_nonneg (hg_nn θ x) (hh_nn x))] at htoReal

/-- **Converse Fisher–Neyman factorization (statistic form)**: if $T : X \to S$ is sufficient
for a dominated family $\{P_\theta\}$ with nonnegative measurable densities $p_\theta$, then
$p_\theta(x) = g_\theta(T(x)) h(x)$ $\mu$-a.e. for measurable nonnegative $g_\theta : S \to
\mathbb{R}$ and $h : X \to \mathbb{R}$ with $P_\theta(\{h = 0\}) = 0$. -/
theorem exists_factorization_of_isCondExpSufficient [MeasurableSpace X] [mS : MeasurableSpace S]
    {μ : Measure X} [SigmaFinite μ] {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {p : Θ → X → ℝ} (hp_meas : ∀ θ, Measurable (p θ)) (hp_nn : ∀ θ x, 0 ≤ p θ x)
    (hP : ∀ θ, P θ = μ.withDensity (fun x ↦ ENNReal.ofReal (p θ x)))
    {T : X → S} (hT : IsCondExpSufficient P T) :
    ∃ (h : X → ℝ) (g : Θ → S → ℝ),
      Measurable h ∧ (∀ x, 0 ≤ h x) ∧ (∀ θ, P θ {x | h x = 0} = 0) ∧
      (∀ θ, Measurable (g θ)) ∧ (∀ θ s, 0 ≤ g θ s) ∧
      (∀ θ, p θ =ᵐ[μ] fun x ↦ g θ (T x) * h x) := by
  obtain ⟨h, g₀, hh_meas, hh_nn, hh_pos, hg₀_meas, hg₀_nn, hfac⟩ :=
    exists_factorization_of_isSufficientSigma hp_meas hp_nn hP hT.isSufficientSigma
  choose g₁ hg₁_meas hg₁_eq using fun θ ↦ (hg₀_meas θ).exists_eq_measurable_comp
  refine ⟨h, fun θ s ↦ max (g₁ θ s) 0, hh_meas, hh_nn, hh_pos,
    fun θ ↦ (hg₁_meas θ).max measurable_const, fun _ _ ↦ le_max_right _ _, fun θ ↦ ?_⟩
  filter_upwards [hfac θ] with x hx
  have h1 : g₁ θ (T x) = g₀ θ x := (congrFun (hg₁_eq θ) x).symm
  rw [h1, max_eq_left (hg₀_nn θ x), hx]

/-- **Fisher–Neyman factorization theorem ($\sigma$-algebra form)**: a sub-$\sigma$-algebra
$m \le m_0$ is sufficient if and only if $p_\theta = g_\theta \cdot h$ $\mu$-a.e. for
$m$-measurable nonnegative $g_\theta$ and measurable nonnegative $h$. -/
theorem isSufficientSigma_iff_factorization
    {m : MeasurableSpace X} [m₀ : MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {p : Θ → X → ℝ} (hp_meas : ∀ θ, Measurable (p θ)) (hp_nn : ∀ θ x, 0 ≤ p θ x)
    (hP : ∀ θ, P θ = μ.withDensity (fun x ↦ ENNReal.ofReal (p θ x))) (hm : m ≤ m₀) :
    IsSufficientSigma P m ↔
      ∃ (h : X → ℝ) (g : Θ → X → ℝ),
        Measurable h ∧ (∀ x, 0 ≤ h x) ∧
        (∀ θ, Measurable[m] (g θ)) ∧ (∀ θ x, 0 ≤ g θ x) ∧
        (∀ θ, p θ =ᵐ[μ] fun x ↦ g θ x * h x) :=
  ⟨fun hS ↦ let ⟨h, g, hh, hnn, _, hg, hgnn, hfac⟩ :=
      exists_factorization_of_isSufficientSigma hp_meas hp_nn hP hS
    ⟨h, g, hh, hnn, hg, hgnn, hfac⟩,
   fun ⟨_, _, hh, _, hg, hgnn, hfac⟩ ↦
     isSufficientSigma_of_factorization hm hP hh hg hgnn hfac⟩

/-- **Fisher–Neyman factorization theorem (statistic form)**: a measurable statistic $T : X \to S$
is sufficient if and only if $p_\theta(x) = g_\theta(T(x)) h(x)$ $\mu$-a.e. for measurable
nonnegative $g_\theta : S \to \mathbb{R}$ and measurable nonnegative $h : X \to \mathbb{R}$. -/
theorem isCondExpSufficient_iff_factorization [MeasurableSpace X] [MeasurableSpace S]
    {μ : Measure X} [SigmaFinite μ] {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {p : Θ → X → ℝ} (hp_meas : ∀ θ, Measurable (p θ)) (hp_nn : ∀ θ x, 0 ≤ p θ x)
    (hP : ∀ θ, P θ = μ.withDensity (fun x ↦ ENNReal.ofReal (p θ x)))
    {T : X → S} (hT : Measurable T) :
    IsCondExpSufficient P T ↔
      ∃ (h : X → ℝ) (g : Θ → S → ℝ),
        Measurable h ∧ (∀ x, 0 ≤ h x) ∧
        (∀ θ, Measurable (g θ)) ∧ (∀ θ s, 0 ≤ g θ s) ∧
        (∀ θ, p θ =ᵐ[μ] fun x ↦ g θ (T x) * h x) :=
  ⟨fun hS ↦ let ⟨h, g, hh, hnn, _, hg, hgnn, hfac⟩ :=
      exists_factorization_of_isCondExpSufficient hp_meas hp_nn hP hS
    ⟨h, g, hh, hnn, hg, hgnn, hfac⟩,
   fun ⟨_, _, hh, _, hg, hgnn, hfac⟩ ↦
     isCondExpSufficient_of_factorization hP hT hh hg hgnn hfac⟩

/-- For a dominated probability family, any sub-$\sigma$-algebra $m_2 \le m_0$ containing a
sufficient $\sigma$-algebra $m_1$ is sufficient. -/
theorem IsSufficientSigma.mono_of_dominated
    {m₁ m₂ : MeasurableSpace X} [m₀ : MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    (hdom : ∀ θ, P θ ≪ μ) (h12 : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀)
    (hS : IsSufficientSigma P m₁) : IsSufficientSigma P m₂ := by
  by_cases hΘ : Nonempty Θ
  · obtain ⟨θs, w, _, _, _, hQ_prob, hPQ, _, _⟩ :=
      exists_countable_dominating_probMeasure hdom
    let Q : Measure X := Measure.sum fun n ↦ w n • P (θs n)
    have : IsProbabilityMeasure Q := hQ_prob
    exact isSufficientSigma_of_withDensity_measurable hm₂
      (g := fun θ x ↦ ENNReal.ofReal (Q[fun y ↦ ((P θ).rnDeriv Q y).toReal | m₁] x))
      (fun θ ↦ (ENNReal.measurable_ofReal.comp
        stronglyMeasurable_condExp.measurable).mono h12 le_rfl)
      (fun θ ↦ rnDeriv_ae_eq_condExp_of_isSufficientSigma hS hQ_prob hPQ θ)
  · exact ⟨hm₂, fun _ _ ↦
      ⟨0, stronglyMeasurable_const, fun θ ↦ (not_nonempty_iff.mp hΘ).elim θ⟩⟩

/-- For a dominated probability family, if a sufficient statistic $T$ is a measurable function of
a measurable statistic $U$, then $U$ is sufficient. -/
theorem IsCondExpSufficient.of_comp_dominated
    [MeasurableSpace X] [mS : MeasurableSpace S] [mY : MeasurableSpace Y]
    {μ : Measure X} [SigmaFinite μ] {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    (hdom : ∀ θ, P θ ≪ μ) {T : X → S} {U : X → Y} {f : Y → S}
    (hf : Measurable f) (hU : Measurable U) (hcomp : T = f ∘ U) (hT : IsCondExpSufficient P T) :
    IsCondExpSufficient P U :=
  ⟨hU, hT.isSufficientSigma.mono_of_dominated hdom
    (MeasurableSpace.comap_le_comap_of_eq_comp f hf hcomp) hU.comap_le⟩

end Factorization

/-! ### Minimal sufficiency and Lehmann–Scheffé likelihood-ratio criteria -/

section MinimalSufficiency

variable {Θ X S : Type*}

private lemma nonempty_of_isProbabilityMeasure [MeasurableSpace X] [Nonempty Θ]
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)] : Nonempty X := by
  obtain ⟨θ₀⟩ := ‹Nonempty Θ›
  have h1 : P θ₀ Set.univ ≠ 0 := by simp
  exact ⟨(Set.ne_empty_iff_nonempty.mp fun (h : (Set.univ : Set X) = ∅) ↦ by
    rw [h, measure_empty] at h1; exact h1 rfl).some⟩

private lemma exists_factor_of_factorization_on {Y : Type*} [Nonempty X]
    {p : Θ → X → ℝ} {Θ₀ : Set Θ} {T : X → S} {U : X → Y}
    {h : X → ℝ} {g : Θ → Y → ℝ} {N₀ N₁ : Set X} (hh_nn : ∀ x, 0 ≤ h x)
    (hfac_on : ∀ θ ∈ Θ₀, ∀ x, x ∉ N₁ → p θ x = g θ (U x) * h x)
    (hLR : ∀ x x', x ∉ N₀ → x' ∉ N₀ →
      LikelihoodProportionalOn p Θ₀ x x' → T x = T x') :
    ∃ φ : Y → S, ∀ x, x ∉ N₀ ∪ N₁ ∪ {x | h x = 0} → T x = φ (U x) := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let N := N₀ ∪ N₁ ∪ {x | h x = 0}
  have hEq : ∀ x x', x ∉ N → x' ∉ N → U x = U x' → T x = T x' := by
    intro x x' hx hx' hUx
    have hx'h : h x' ≠ 0 := fun h0 ↦ hx' (Or.inr h0)
    refine hLR x x' (fun h ↦ hx (Or.inl (Or.inl h))) (fun h ↦ hx' (Or.inl (Or.inl h)))
      ⟨h x / h x', div_pos (lt_of_le_of_ne (hh_nn x) fun h0 ↦ hx (Or.inr h0.symm))
        (lt_of_le_of_ne (hh_nn x') hx'h.symm), fun θ hθ ↦ ?_⟩
    rw [hfac_on θ hθ x fun h ↦ hx (Or.inl (Or.inr h)),
      hfac_on θ hθ x' fun h ↦ hx' (Or.inl (Or.inr h)), hUx]
    field_simp [hx'h]
  refine ⟨fun y ↦ if hy : ∃ x : X, x ∉ N ∧ U x = y then T hy.choose else T x₀,
    fun x hx ↦ ?_⟩
  dsimp only; split_ifs with hy
  · exact hEq x hy.choose hx hy.choose_spec.1 hy.choose_spec.2.symm
  · exact absurd ⟨x, hx, rfl⟩ hy

/-- **Lehmann–Scheffé likelihood-ratio criterion (countable subset form)**: if $T : X \to S$ is
sufficient and proportionality of $p_\theta(x)$ and $p_\theta(x')$ on a countable subset
$\Theta_0 \subseteq \Theta$ implies $T(x) = T(x')$ outside a common null set $N_0$, then $T$ is
minimal sufficient. -/
theorem isMinimalCondExpSufficient_of_countable_likelihood_ratio
    [MeasurableSpace X] [MeasurableSpace S] [Nonempty Θ]
    {μ : Measure X} [SigmaFinite μ] {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {p : Θ → X → ℝ} (hp_meas : ∀ θ, Measurable (p θ)) (hp_nn : ∀ θ x, 0 ≤ p θ x)
    (hP : ∀ θ, P θ = μ.withDensity (fun x ↦ ENNReal.ofReal (p θ x)))
    {T : X → S} (hT : IsCondExpSufficient P T) {Θ₀ : Set Θ} (hΘ₀ : Θ₀.Countable)
    {N₀ : Set X} (hN₀ : ∀ θ, P θ N₀ = 0)
    (hLR : ∀ x x', x ∉ N₀ → x' ∉ N₀ →
      LikelihoodProportionalOn p Θ₀ x x' → T x = T x') :
    IsMinimalCondExpSufficient P T := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure (P := P)
  refine ⟨hT, fun Y _ U hU ↦ ?_⟩
  obtain ⟨h, g, _, hh_nn, hh_pos, _, _, hfac⟩ :=
    exists_factorization_of_isCondExpSufficient hp_meas hp_nn hP hU
  let N₁ : Set X := ⋃ θ ∈ Θ₀, {x | p θ x ≠ g θ (U x) * h x}
  have hPN₁ : ∀ θ, P θ N₁ = 0 := fun θ ↦ by
    rw [hP θ]; exact withDensity_absolutelyContinuous μ _
      ((measure_biUnion_null_iff hΘ₀).mpr fun θ' _ ↦ ae_iff.mp (hfac θ'))
  refine ⟨N₀ ∪ N₁ ∪ {x | h x = 0},
    fun θ ↦ measure_union_null (measure_union_null (hN₀ θ) (hPN₁ θ)) (hh_pos θ),
    exists_factor_of_factorization_on hh_nn (fun θ hθ x hx ↦ by
      by_contra hne; exact hx (Set.mem_biUnion hθ hne)) hLR⟩

/-- **Lehmann–Scheffé likelihood-ratio criterion (countable parameter space)**: for countable
$\Theta$, if $T$ is sufficient and likelihood proportionality implies equality of $T$ outside a
common null set, then $T$ is minimal sufficient. -/
theorem isMinimalCondExpSufficient_of_likelihood_ratio_countable
    [MeasurableSpace X] [MeasurableSpace S] [Nonempty Θ] [Countable Θ]
    {μ : Measure X} [SigmaFinite μ] {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {p : Θ → X → ℝ} (hp_meas : ∀ θ, Measurable (p θ)) (hp_nn : ∀ θ x, 0 ≤ p θ x)
    (hP : ∀ θ, P θ = μ.withDensity (fun x ↦ ENNReal.ofReal (p θ x)))
    {T : X → S} (hT : IsCondExpSufficient P T) {N₀ : Set X} (hN₀ : ∀ θ, P θ N₀ = 0)
    (hLR : ∀ x x', x ∉ N₀ → x' ∉ N₀ → LikelihoodProportional p x x' → T x = T x') :
    IsMinimalCondExpSufficient P T :=
  isMinimalCondExpSufficient_of_countable_likelihood_ratio hp_meas hp_nn hP hT
    Set.countable_univ hN₀ fun x x' hx hx' hprop ↦
      hLR x x' hx hx' (likelihoodProportional_iff_on_univ.mpr hprop)

/-- **Lehmann–Scheffé likelihood-ratio criterion (separable parameter space with continuous
densities)**: if $\Theta$ is separable and $\theta \mapsto p_\theta(x)$ is continuous for every
$x$, then likelihood proportionality separating $T$ outside a common null set implies $T$ is
minimal sufficient. -/
theorem isMinimalCondExpSufficient_of_likelihood_ratio_separable
    [MeasurableSpace X] [MeasurableSpace S] [Nonempty Θ]
    [TopologicalSpace Θ] [TopologicalSpace.SeparableSpace Θ]
    {μ : Measure X} [SigmaFinite μ] {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {p : Θ → X → ℝ} (hp_meas : ∀ θ, Measurable (p θ)) (hp_nn : ∀ θ x, 0 ≤ p θ x)
    (hp_cont : ∀ x, Continuous fun θ ↦ p θ x)
    (hP : ∀ θ, P θ = μ.withDensity (fun x ↦ ENNReal.ofReal (p θ x)))
    {T : X → S} (hT : IsCondExpSufficient P T) {N₀ : Set X} (hN₀ : ∀ θ, P θ N₀ = 0)
    (hLR : ∀ x x', x ∉ N₀ → x' ∉ N₀ → LikelihoodProportional p x x' → T x = T x') :
    IsMinimalCondExpSufficient P T := by
  obtain ⟨Θ₀, hΘ₀_cnt, hΘ₀_dense⟩ := TopologicalSpace.exists_countable_dense Θ
  refine isMinimalCondExpSufficient_of_countable_likelihood_ratio hp_meas hp_nn hP hT
    hΘ₀_cnt hN₀ fun x x' hx hx' ⟨c, hc, hEq⟩ ↦ hLR x x' hx hx' ⟨c, hc, fun θ ↦ ?_⟩
  have hclosed : IsClosed {t : Θ | p t x = c * p t x'} :=
    isClosed_eq (hp_cont x) (continuous_const.mul (hp_cont x'))
  exact (hΘ₀_dense.closure_eq ▸ hclosed.closure_subset_iff.mpr fun t ht ↦
    hEq t ht) (Set.mem_univ θ)

/-- **Lehmann–Scheffé likelihood-ratio criterion (discrete counting-measure model)**: on a
countable discrete sample space with counting measure, factorization holds everywhere so no
countability or continuity assumption on $\Theta$ is required. -/
theorem isMinimalCondExpSufficient_of_likelihood_ratio_count
    [MeasurableSpace X] [MeasurableSpace S] [Nonempty Θ]
    [Countable X] [MeasurableSingletonClass X]
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {p : Θ → X → ℝ} (hp_meas : ∀ θ, Measurable (p θ)) (hp_nn : ∀ θ x, 0 ≤ p θ x)
    (hP : ∀ θ, P θ = Measure.count.withDensity (fun x ↦ ENNReal.ofReal (p θ x)))
    {T : X → S} (hT : IsCondExpSufficient P T) {N₀ : Set X} (hN₀ : ∀ θ, P θ N₀ = 0)
    (hLR : ∀ x x', x ∉ N₀ → x' ∉ N₀ → LikelihoodProportional p x x' → T x = T x') :
    IsMinimalCondExpSufficient P T := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure (P := P)
  refine ⟨hT, fun Y _ U hU ↦ ?_⟩
  obtain ⟨h, g, _, hh_nn, hh_pos, _, _, hfac⟩ :=
    exists_factorization_of_isCondExpSufficient hp_meas hp_nn hP hU
  have hfac_all : ∀ θ ∈ (Set.univ : Set Θ),
      ∀ x, x ∉ (∅ : Set X) → p θ x = g θ (U x) * h x := fun θ _ x _ ↦ by
    by_contra hne
    have h1 : (1 : ℝ≥0∞) ≤ 0 := (Measure.count_singleton x).symm.trans_le
      ((measure_mono (Set.singleton_subset_iff.mpr hne)).trans_eq (ae_iff.mp (hfac θ)))
    exact absurd h1 (by simp)
  refine ⟨N₀ ∪ ∅ ∪ {x | h x = 0},
    fun θ ↦ measure_union_null (measure_union_null (hN₀ θ) measure_empty) (hh_pos θ),
    exists_factor_of_factorization_on hh_nn hfac_all fun x x' hx hx' hprop ↦
      hLR x x' hx hx' (likelihoodProportional_iff_on_univ.mpr hprop)⟩

/-- Bridge from measurable factorization to minimal sufficient $\sigma$-algebras: if $T : X \to S$
is sufficient and for every sufficient sub-$\sigma$-algebra $m'$ there exists an $m'$-measurable
map $T' : X \to S$ agreeing with $T$ outside a common null set, then $\sigma(T)$ is minimal
sufficient. -/
theorem isMinimalSufficientSigma_of_exists_measurable_factor
    [m₀ : MeasurableSpace X] [mS : MeasurableSpace S]
    {P : Θ → Measure X} {T : X → S} (hT : IsCondExpSufficient P T)
    (hfac : ∀ m' : MeasurableSpace X, IsSufficientSigma P m' →
      ∃ (N : Set X) (T' : X → S),
        (∀ θ, P θ N = 0) ∧ @Measurable X S m' mS T' ∧ ∀ x, x ∉ N → T x = T' x) :
    IsMinimalSufficientSigma P (MeasurableSpace.comap T mS) := by
  refine ⟨hT.isSufficientSigma, fun m' hm' A hA ↦ ?_⟩
  obtain ⟨E, hE, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
  obtain ⟨N, T', hN, hT'_meas, hEq⟩ := hfac m' hm'
  refine ⟨T' ⁻¹' E, hT'_meas hE, fun θ ↦ measure_mono_null (fun x hx ↦ ?_) (hN θ)⟩
  by_contra hxN
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    exact h2 (by simpa [Set.mem_preimage, hEq x hxN] using h1)

end MinimalSufficiency

/-! ### Non-vacuity and sharpness witnesses on two Bernoulli trials -/

section BernoulliWitness

private def bernoulliTwoPMF (θ : Set.Ioo (0 : ℝ) 1) (x : Fin 2 → Bool) : ℝ :=
  (if x 0 then (θ : ℝ) else 1 - θ) * (if x 1 then (θ : ℝ) else 1 - θ)

private noncomputable def bernoulliTwoMeasure (θ : Set.Ioo (0 : ℝ) 1) :
    Measure (Fin 2 → Bool) :=
  Measure.count.withDensity fun x ↦ ENNReal.ofReal (bernoulliTwoPMF θ x)

private def bernoulliTwoSum (x : Fin 2 → Bool) : ℕ :=
  (if x 0 then (1 : ℕ) else 0) + (if x 1 then 1 else 0)

private lemma bernoulliTwoPMF_nonneg (θ : Set.Ioo (0 : ℝ) 1) (x : Fin 2 → Bool) :
    0 ≤ bernoulliTwoPMF θ x := by
  dsimp only [bernoulliTwoPMF]; cases x 0 <;> cases x 1 <;>
    exact mul_nonneg (by first | exact θ.property.1.le | exact sub_nonneg.mpr θ.property.2.le)
      (by first | exact θ.property.1.le | exact sub_nonneg.mpr θ.property.2.le)

private lemma bernoulliTwoMeasure_singleton (θ : Set.Ioo (0 : ℝ) 1) (x : Fin 2 → Bool) :
    bernoulliTwoMeasure θ {x} = ENNReal.ofReal (bernoulliTwoPMF θ x) := by
  rw [bernoulliTwoMeasure, withDensity_apply _ (measurableSet_singleton x),
    Measure.restrict_singleton, lintegral_smul_measure, Measure.count_singleton, one_smul,
    lintegral_dirac]

private lemma bernoulliTwoMeasure_isProbability (θ : Set.Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (bernoulliTwoMeasure θ) := ⟨by
  rw [bernoulliTwoMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_count, tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun x _ ↦
      bernoulliTwoPMF_nonneg θ x]
  let e : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun x ↦ (x 0, x 1), invFun := fun p i ↦ if i = 0 then p.1 else p.2,
      left_inv := fun x ↦ by funext i; fin_cases i <;> rfl, right_inv := fun _ ↦ rfl }
  rw [show (∑ x : Fin 2 → Bool, bernoulliTwoPMF θ x) = 1 by
    rw [← Equiv.sum_comp e.symm]; simp [e, bernoulliTwoPMF, Fintype.sum_prod_type]; ring,
    ENNReal.ofReal_one]⟩

/-- Positive witness: for two independent $\mathrm{Bernoulli}(\theta)$ trials with
$\theta \in (0, 1)$, the sum of outcomes is a sufficient statistic. -/
theorem bernoulliTwo_sum_isCondExpSufficient :
    IsCondExpSufficient
      (fun θ : Set.Ioo (0 : ℝ) 1 ↦ Measure.count.withDensity fun x : Fin 2 → Bool ↦
        ENNReal.ofReal ((if x 0 then (θ : ℝ) else 1 - θ) *
          (if x 1 then (θ : ℝ) else 1 - θ)))
      (fun x : Fin 2 → Bool ↦ (if x 0 then (1 : ℕ) else 0) + (if x 1 then 1 else 0)) := by
  have := bernoulliTwoMeasure_isProbability
  refine isCondExpSufficient_of_factorization (μ := Measure.count) (P := bernoulliTwoMeasure)
    (p := bernoulliTwoPMF) (fun _ ↦ rfl) (measurable_of_countable _) (h := fun _ ↦ (1 : ℝ))
    measurable_const (g := fun θ s ↦ (θ : ℝ) ^ s * (1 - (θ : ℝ)) ^ (2 - s))
    (fun _ ↦ measurable_of_countable _)
    (fun θ _ ↦ mul_nonneg (pow_nonneg θ.property.1.le _)
      (pow_nonneg (sub_nonneg.mpr θ.property.2.le) _))
    fun θ ↦ Filter.Eventually.of_forall fun x ↦ by
      dsimp only [bernoulliTwoPMF, bernoulliTwoSum]; cases x 0 <;> cases x 1 <;> norm_num <;> ring

/-- Positive minimal-sufficiency witness: for two independent $\mathrm{Bernoulli}(\theta)$ trials
($\theta \in (0, 1)$), the sum of outcomes is a minimal sufficient statistic. -/
theorem bernoulliTwo_sum_isMinimalCondExpSufficient :
    IsMinimalCondExpSufficient
      (fun θ : Set.Ioo (0 : ℝ) 1 ↦ Measure.count.withDensity fun x : Fin 2 → Bool ↦
        ENNReal.ofReal ((if x 0 then (θ : ℝ) else 1 - θ) *
          (if x 1 then (θ : ℝ) else 1 - θ)))
      (fun x : Fin 2 → Bool ↦ (if x 0 then (1 : ℕ) else 0) + (if x 1 then 1 else 0)) := by
  have := bernoulliTwoMeasure_isProbability
  have : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num⟩⟩
  refine isMinimalCondExpSufficient_of_likelihood_ratio_count (P := bernoulliTwoMeasure)
    (p := bernoulliTwoPMF) (fun _ ↦ measurable_of_countable _) bernoulliTwoPMF_nonneg
    (fun _ ↦ rfl) bernoulliTwo_sum_isCondExpSufficient (N₀ := ∅) (fun _ ↦ measure_empty) ?_
  intro x x' _ _ ⟨c, _, hEq⟩
  have h1 := hEq ⟨1 / 2, by norm_num⟩; have h2 := hEq ⟨1 / 3, by norm_num⟩
  dsimp only [bernoulliTwoPMF] at h1 h2
  change bernoulliTwoSum x = bernoulliTwoSum x'; dsimp only [bernoulliTwoSum]
  cases h0 : x 0 <;> cases h1' : x 1 <;> cases h0' : x' 0 <;> cases h1'' : x' 1 <;>
    simp only [h0, h1', h0', h1'', Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;>
    norm_num at h1 h2 ⊢ <;> linarith
/-- Sharpness witness: for two independent $\mathrm{Bernoulli}(\theta)$ trials
($\theta \in (0, 1)$), the constant statistic is not sufficient. -/
theorem bernoulliTwo_const_not_isCondExpSufficient :
    ¬ IsCondExpSufficient
      (fun θ : Set.Ioo (0 : ℝ) 1 ↦ Measure.count.withDensity fun x : Fin 2 → Bool ↦
        ENNReal.ofReal ((if x 0 then (θ : ℝ) else 1 - θ) *
          (if x 1 then (θ : ℝ) else 1 - θ)))
      (fun _ : Fin 2 → Bool ↦ ()) := by
  have := bernoulliTwoMeasure_isProbability; intro hS
  have hcomap : MeasurableSpace.comap (fun _ : Fin 2 → Bool ↦ ()) inferInstance = ⊥ :=
    le_antisymm (fun _ ⟨t, _, ht⟩ ↦ by
      rw [← ht]; by_cases hmem : () ∈ t
      · convert MeasurableSet.univ; ext; simp [hmem]
      · convert MeasurableSet.empty; ext; simp [hmem]) bot_le
  let xTT : Fin 2 → Bool := fun _ ↦ true
  obtain ⟨ψ, _, hψ⟩ := (hcomap ▸ hS.isSufficientSigma).exists_condExp_indicator
    (measurableSet_singleton xTT)
  have hval : ∀ θ : Set.Ioo (0 : ℝ) 1, ψ xTT = (θ : ℝ) ^ 2 := fun θ ↦ by
    let ind : (Fin 2 → Bool) → ℝ :=
      ({xTT} : Set (Fin 2 → Bool)).indicator (1 : (Fin 2 → Bool) → ℝ)
    have hce_eq : (bernoulliTwoMeasure θ)[ind | ⊥] xTT = ψ xTT := by
      have hae := ae_iff.mp (hψ θ); by_contra hne
      have hpos : 0 < bernoulliTwoMeasure θ {xTT} := by
        rw [bernoulliTwoMeasure_singleton]
        exact ENNReal.ofReal_pos.mpr (mul_pos θ.property.1 θ.property.1)
      exact not_lt_of_ge
        (by rw [← hae]; exact measure_mono (Set.singleton_subset_iff.mpr hne)) hpos
    rw [← hce_eq, condExp_bot ind, integral_indicator_one (measurableSet_singleton xTT),
      Measure.real, bernoulliTwoMeasure_singleton,
      ENNReal.toReal_ofReal (bernoulliTwoPMF_nonneg θ xTT)]
    simp [bernoulliTwoPMF, xTT, sq]
  have h1 := hval ⟨1 / 2, by norm_num⟩; have h2 := hval ⟨1 / 3, by norm_num⟩
  norm_num at h1 h2; linarith
end BernoulliWitness
end ProbabilityTheory
