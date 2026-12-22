module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import PaperLib.Probability.Decision.OnlineRegret.MinimaxLowerBound
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.Probability.Quantile

/-!
# Rich Probability Spaces and Countable Independent Sampling

This module develops the measure-theoretic sampling infrastructure for rich sub-$\sigma$-algebras
on probability spaces, supporting countable families of independent random variables with
arbitrarily prescribed Borel laws on standard Borel spaces:

1. **Rich Sub-$\sigma$-Algebras**: `PaperLib.ProbabilityTheory.IsRichSubSigmaAlgebra` captures a
   sub-$\sigma$-algebra $\mathcal{G} \le \mathcal{F}$ on $(\Omega, \mathcal{F}, P)$ supporting a
   $\mathcal{G}$-measurable $L^2(P; \mathbb{R}^d)$ realization of every $2$-Wasserstein probability
   law in $\mathcal{P}_2(\mathbb{R}^d)$, together with its definitional API, automatic
   probability-measure extraction (`IsRichSubSigmaAlgebra.isProbabilityMeasure`), and extraction
   of a $\mathcal{G}$-measurable $\mathrm{Unif}([0, 1])$ random variable
   (`IsRichSubSigmaAlgebra.exists_uniform_Icc`).
2. **Inverse-Transform and Countable Independent Sampling**: Borel transport from
   $\mathrm{Unif}([0, 1])$ to any probability law on a nonempty standard Borel space
   (`exists_measurable_map_volume_Icc_eq`) via `TauCeti.embeddingRealMod0MeasureIso` and
   `MeasureTheory.Measure.quantile`; splitting a single $\mathrm{Unif}([0, 1])$ variable into a
   countable i.i.d. $\mathrm{Unif}([0, 1])$ sequence (`exists_iIndepFun_uniform_Icc`) via
   `Measure.infinitePi` on the standard Borel product space `ℕ → ℝ`; and full countable
   independent sampling on rich sub-$\sigma$-algebras (`exists_iIndepFun_of_map_eq_volume_Icc`,
   `IsRichSubSigmaAlgebra.exists_iIndepFun`).
3. **Rademacher Perturbations and Sharpness Witnesses**: centered unit-square Rademacher sign
   integration (`integral_rademacherSign_uniformBool`), product-space independent Rademacher
   enlargement (`indepFun_fst_snd_rademacherSign`, `integral_rademacherSign_comp_snd_prod`),
   $\mathcal{G}$-measurable Rademacher extraction (`IsRichSubSigmaAlgebra.exists_rademacher`),
   and nontrivial positive/negative witnesses (`isRichSubSigmaAlgebra_volume_Icc`,
   `not_isRichSubSigmaAlgebra_dirac`, `not_exists_indepFun_rademacher_of_eq_id`).

## Main declarations

- `PaperLib.ProbabilityTheory.IsRichSubSigmaAlgebra`,
  `PaperLib.ProbabilityTheory.isRichSubSigmaAlgebra_def`,
  `PaperLib.ProbabilityTheory.isRichSubSigmaAlgebra_iff`,
  `PaperLib.ProbabilityTheory.IsRichSubSigmaAlgebra.le`,
  `PaperLib.ProbabilityTheory.IsRichSubSigmaAlgebra.exists_law`,
  `PaperLib.ProbabilityTheory.IsRichSubSigmaAlgebra.isProbabilityMeasure`,
  `PaperLib.ProbabilityTheory.IsRichSubSigmaAlgebra.exists_uniform_Icc`: rich sub-$\sigma$-algebra
  predicate, API, and uniform $[0, 1]$ extraction.
- `PaperLib.ProbabilityTheory.exists_measurable_map_volume_Icc_eq`,
  `PaperLib.ProbabilityTheory.exists_iIndepFun_uniform_Icc`,
  `PaperLib.ProbabilityTheory.exists_iIndepFun_of_map_eq_volume_Icc`,
  `PaperLib.ProbabilityTheory.IsRichSubSigmaAlgebra.exists_iIndepFun`: standard-Borel
  inverse-transform sampling and countable independent sampling on uniform and rich spaces.
- `PaperLib.ProbabilityTheory.integral_rademacherSign_uniformBool`,
  `PaperLib.ProbabilityTheory.integral_rademacherSign_comp_snd_prod`,
  `PaperLib.ProbabilityTheory.indepFun_fst_snd_rademacherSign`,
  `PaperLib.ProbabilityTheory.IsRichSubSigmaAlgebra.exists_rademacher`: Rademacher mean-zero and
  independence witnesses (reusing `ProbabilityTheory.rademacherSign` from
  `PaperLib.Probability.Decision.OnlineRegret.MinimaxLowerBound`).
- `PaperLib.ProbabilityTheory.isRichSubSigmaAlgebra_volume_Icc`,
  `PaperLib.ProbabilityTheory.not_isRichSubSigmaAlgebra_dirac`,
  `PaperLib.ProbabilityTheory.not_exists_indepFun_rademacher_of_eq_id`: domain-authentic positive
  and negative witnesses.

## Source correspondence

-: rich-space sampling overview and
  countable independent sampling from prescribed Borel laws.
- `PaperLib.ProbabilityTheory.IsRichSubSigmaAlgebra`,
  `PaperLib.ProbabilityTheory.isRichSubSigmaAlgebra_def`,
  `PaperLib.ProbabilityTheory.isRichSubSigmaAlgebra_iff`,
  `PaperLib.ProbabilityTheory.IsRichSubSigmaAlgebra.le`,
  `PaperLib.ProbabilityTheory.IsRichSubSigmaAlgebra.exists_law`,
  `PaperLib.ProbabilityTheory.IsRichSubSigmaAlgebra.isProbabilityMeasure`,
  `PaperLib.ProbabilityTheory.IsRichSubSigmaAlgebra.exists_uniform_Icc`.
-
  `PaperLib.ProbabilityTheory.exists_measurable_map_volume_Icc_eq`,
  `PaperLib.ProbabilityTheory.exists_iIndepFun_uniform_Icc`,
  `PaperLib.ProbabilityTheory.exists_iIndepFun_of_map_eq_volume_Icc`,
  `PaperLib.ProbabilityTheory.IsRichSubSigmaAlgebra.exists_iIndepFun`.
-
  `PaperLib.ProbabilityTheory.integral_rademacherSign_uniformBool`,
  `PaperLib.ProbabilityTheory.integral_rademacherSign_comp_snd_prod`,
  `PaperLib.ProbabilityTheory.indepFun_fst_snd_rademacherSign`,
  `PaperLib.ProbabilityTheory.IsRichSubSigmaAlgebra.exists_rademacher`.
-
  `PaperLib.ProbabilityTheory.isRichSubSigmaAlgebra_volume_Icc`,
  `PaperLib.ProbabilityTheory.not_isRichSubSigmaAlgebra_dirac`,
  `PaperLib.ProbabilityTheory.not_exists_indepFun_rademacher_of_eq_id`.

## References

- R. Carmona and F. Delarue, *Probabilistic Theory of Mean Field Games with Applications I*,
  Springer, 2018, doi:10.1007/978-3-319-58920-6.
- R. Carmona and F. Delarue, *Forward-backward stochastic differential equations and controlled
  McKean--Vlasov dynamics*, Ann. Probab. **43** (2015), no. 5, 2647--2700,
  doi:10.1214/14-aop946.
- O. Kallenberg, *Foundations of Modern Probability*, Springer, 2021,
  doi:10.1007/978-3-030-61871-1.
- D. Lacker, *Limit Theory for Controlled McKean--Vlasov Dynamics*, SIAM J. Control Optim.
  **55** (2017), no. 3, 1641--1672, doi:10.1137/16m1095895.
-/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

private lemma isProbabilityMeasure_volume_Icc :
    IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩

private lemma uniformOn_univ_bool_singleton (b : Bool) :
    uniformOn (univ : Set Bool) {b} = 1 / 2 := by
  rw [uniformOn_univ, Measure.count_singleton, Fintype.card_bool, Nat.cast_ofNat]

private lemma iIndepFun_comp_of_map_eq
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {Γ : Ω → Ω'} (hΓ_meas : Measurable Γ) (hΓ_law : P.map Γ = Q)
    {ι : Type*} {S : ι → Type*} [∀ i, MeasurableSpace (S i)]
    {f : ∀ i, Ω' → S i} (hf_meas : ∀ i, Measurable (f i)) (hf_indep : iIndepFun f Q) :
    iIndepFun (fun i ω ↦ f i (Γ ω)) P := by
  have hcomp_meas : ∀ i, Measurable (fun ω ↦ f i (Γ ω)) :=
    fun i ↦ (hf_meas i).comp hΓ_meas
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hcomp_meas]
  have hfun : (fun ω i ↦ f i (Γ ω)) = (fun x i ↦ f i x) ∘ Γ := rfl
  rw [hfun, ← Measure.map_map (Measurable.of_eval hf_meas) hΓ_meas, hΓ_law,
    (iIndepFun_iff_map_fun_eq_infinitePi_map hf_meas).mp hf_indep]
  congr 1
  ext i : 1
  change Q.map (f i) = P.map (f i ∘ Γ)
  rw [← Measure.map_map (hf_meas i) hΓ_meas, hΓ_law]

section RichSubSigmaAlgebra

/-- A sub-$\sigma$-algebra $\mathcal{G} \le \mathcal{F}$ on $(\Omega, \mathcal{F}, P)$ is
*$d$-rich* if every $2$-Wasserstein probability law $\mu \in \mathcal{P}_2(\mathbb{R}^d)$ is
realized as the pushforward $P_\xi$ of some $\mathcal{G}$-measurable random variable
$\xi \in L^2(P; \mathbb{R}^d)$. -/
@[expose]
def IsRichSubSigmaAlgebra {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (𝒢 : MeasurableSpace Ω) (d : ℕ) : Prop :=
  𝒢 ≤ mΩ ∧
    ∀ μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)),
      ∃ ξ : Ω → EuclideanSpace ℝ (Fin d),
        Measurable[𝒢] ξ ∧ MemLp ξ 2 P ∧
          @Measure.map Ω _ mΩ _ ξ P =
            ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
              Measure (EuclideanSpace ℝ (Fin d)))

/-- Definitional equality for `PaperLib.ProbabilityTheory.IsRichSubSigmaAlgebra`. -/
lemma isRichSubSigmaAlgebra_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (𝒢 : MeasurableSpace Ω) (d : ℕ) :
    IsRichSubSigmaAlgebra P 𝒢 d =
      (𝒢 ≤ mΩ ∧
        ∀ μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)),
          ∃ ξ : Ω → EuclideanSpace ℝ (Fin d),
            Measurable[𝒢] ξ ∧ MemLp ξ 2 P ∧
              @Measure.map Ω _ mΩ _ ξ P =
                ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
                  Measure (EuclideanSpace ℝ (Fin d)))) :=
  rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsRichSubSigmaAlgebra`. -/
@[grind =]
lemma isRichSubSigmaAlgebra_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (𝒢 : MeasurableSpace Ω) (d : ℕ) :
    IsRichSubSigmaAlgebra P 𝒢 d ↔
      𝒢 ≤ mΩ ∧
        ∀ μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)),
          ∃ ξ : Ω → EuclideanSpace ℝ (Fin d),
            Measurable[𝒢] ξ ∧ MemLp ξ 2 P ∧
              @Measure.map Ω _ mΩ _ ξ P =
                ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
                  Measure (EuclideanSpace ℝ (Fin d))) :=
  Iff.rfl

/-- A rich sub-$\sigma$-algebra is a sub-$\sigma$-algebra of the ambient measurable space. -/
lemma IsRichSubSigmaAlgebra.le {Ω : Type*} {𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {d : ℕ}
    (h : IsRichSubSigmaAlgebra P 𝒢 d) : 𝒢 ≤ mΩ :=
  h.1

/-- Extract a $\mathcal{G}$-measurable $L^2(P; \mathbb{R}^d)$ realization of any $2$-Wasserstein
probability law on $\mathbb{R}^d$. -/
lemma IsRichSubSigmaAlgebra.exists_law {Ω : Type*} {𝒢 _mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {d : ℕ}
    (h : IsRichSubSigmaAlgebra P 𝒢 d)
    (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) :
    ∃ ξ : Ω → EuclideanSpace ℝ (Fin d),
      Measurable[𝒢] ξ ∧ MemLp ξ 2 P ∧
        P.map ξ = ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d))) :=
  h.2 μ

/-- Any measure admitting a $d$-rich sub-$\sigma$-algebra is automatically a probability measure. -/
theorem IsRichSubSigmaAlgebra.isProbabilityMeasure {Ω : Type*} {𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {d : ℕ}
    (h : IsRichSubSigmaAlgebra P 𝒢 d) : IsProbabilityMeasure P := by
  have hU : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_Icc
  let ν : ProbabilityMeasure ℝ := ⟨volume.restrict (Icc (0 : ℝ) 1), hU⟩
  have hmem : MemLp (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin d))) 2 (ν : Measure ℝ) :=
    memLp_const 0
  obtain ⟨μ, -⟩ := TauCeti.exists_coe_eq_map_of_memLp hmem
  obtain ⟨ξ, hξ_meas, -, hξ_law⟩ := h.exists_law μ
  refine ⟨?_⟩
  have hξm : Measurable ξ := hξ_meas.mono h.le le_rfl
  calc
    P univ = P (ξ ⁻¹' univ) := by simp
    _ = (P.map ξ) univ := (Measure.map_apply hξm MeasurableSet.univ).symm
    _ = ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d))) univ := by rw [hξ_law]
    _ = 1 := measure_univ

/-- Every $d$-rich sub-$\sigma$-algebra with $d > 0$ supports a $\mathcal{G}$-measurable random
variable distributed uniformly on $[0, 1]$. -/
theorem IsRichSubSigmaAlgebra.exists_uniform_Icc {Ω : Type*} {𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {d : ℕ}
    (hd : 0 < d) (h : IsRichSubSigmaAlgebra P 𝒢 d) :
    ∃ Γ : Ω → ℝ, Measurable[𝒢] Γ ∧ P.map Γ = volume.restrict (Icc (0 : ℝ) 1) := by
  have hU : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_Icc
  let i₀ : Fin d := ⟨0, hd⟩
  let ι : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ EuclideanSpace.single i₀ t
  have hι_cont : Continuous ι := by
    have hι_eq : ι = fun t : ℝ ↦ t • EuclideanSpace.single i₀ (1 : ℝ) := by
      ext t i
      simp [ι, PiLp.single_apply]
    rw [hι_eq]
    exact continuous_id.smul continuous_const
  have hι_meas : Measurable ι := hι_cont.measurable
  have hι_memLp : MemLp ι 2 (volume.restrict (Icc (0 : ℝ) 1)) := by
    refine MemLp.of_bound hι_cont.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2
  let ν : ProbabilityMeasure ℝ := ⟨volume.restrict (Icc (0 : ℝ) 1), hU⟩
  obtain ⟨μ, hμ⟩ := TauCeti.exists_coe_eq_map_of_memLp (ν := ν) hι_memLp
  obtain ⟨ξ, hξ_meas, -, hξ_law⟩ := h.exists_law μ
  let proj : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ x i₀
  have hproj_meas : Measurable proj := (PiLp.continuous_apply 2 _ i₀).measurable
  refine ⟨proj ∘ ξ, hproj_meas.comp hξ_meas, ?_⟩
  have hξm : Measurable ξ := hξ_meas.mono h.le le_rfl
  rw [← Measure.map_map hproj_meas hξm, hξ_law, hμ]
  change ((volume.restrict (Icc (0 : ℝ) 1)).map ι).map proj = volume.restrict (Icc (0 : ℝ) 1)
  rw [Measure.map_map hproj_meas hι_meas]
  have hcomp : proj ∘ ι = id := by
    ext t
    simp [proj, ι]
  rw [hcomp, Measure.map_id]

end RichSubSigmaAlgebra

section CountableIndependentSampling

/-- **Standard-Borel inverse-transform sampling**: every probability measure $\mu$ on a nonempty
standard Borel space $S$ is the pushforward of Lebesgue measure on $[0, 1]$ along a Borel
measurable map $\eta : \mathbb{R} \to S$. -/
theorem exists_measurable_map_volume_Icc_eq {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S] (μ : Measure S) [IsProbabilityMeasure μ] :
    ∃ η : ℝ → S, Measurable η ∧ (volume.restrict (Icc (0 : ℝ) 1)).map η = μ := by
  let e := (measurableEmbedding_embeddingReal S).mod0MeasureIso (μ := μ) rfl
  let ν : Measure ℝ := μ.map e.toFun
  have hν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff e.measurable_toFun.aemeasurable).mpr inferInstance
  refine ⟨e.invFun ∘ ν.quantile,
    e.measurable_invFun.comp (Measure.measurable_quantile ν), ?_⟩
  rw [← Measure.map_map e.measurable_invFun (Measure.measurable_quantile ν),
    Measure.restrict_congr_set Ioo_ae_eq_Icc.symm, Measure.map_quantile_volume_Ioo ν,
    show ν = μ.map (embeddingReal S) from e.map_toFun]
  exact e.map_invFun

/-- **Splitting a single uniform $[0, 1]$ variable into an i.i.d. uniform sequence**: there exists a
sequence of Borel measurable maps $U_n : \mathbb{R} \to \mathbb{R}$ that are mutually independent
and each $\mathrm{Unif}([0, 1])$-distributed under Lebesgue measure restricted to $[0, 1]$. -/
theorem exists_iIndepFun_uniform_Icc :
    ∃ U : ℕ → ℝ → ℝ,
      (∀ n, Measurable (U n)) ∧
      (∀ n, (volume.restrict (Icc (0 : ℝ) 1)).map (U n) = volume.restrict (Icc (0 : ℝ) 1)) ∧
      iIndepFun U (volume.restrict (Icc (0 : ℝ) 1)) := by
  have hU_prob : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_Icc
  let μ : Measure (ℕ → ℝ) :=
    Measure.infinitePi fun _ : ℕ ↦ volume.restrict (Icc (0 : ℝ) 1)
  obtain ⟨Φ, hΦ_meas, hΦ_law⟩ := exists_measurable_map_volume_Icc_eq μ
  let U : ℕ → ℝ → ℝ := fun n x ↦ Φ x n
  have hU_meas : ∀ n, Measurable (U n) := fun n ↦ (measurable_pi_apply n).comp hΦ_meas
  have hU_law : ∀ n, (volume.restrict (Icc (0 : ℝ) 1)).map (U n) =
      volume.restrict (Icc (0 : ℝ) 1) := fun n ↦ by
    change (volume.restrict (Icc (0 : ℝ) 1)).map ((fun f : ℕ → ℝ ↦ f n) ∘ Φ) =
      volume.restrict (Icc (0 : ℝ) 1)
    rw [← Measure.map_map (measurable_pi_apply n) hΦ_meas, hΦ_law, Measure.infinitePi_map_eval]
  refine ⟨U, hU_meas, hU_law, ?_⟩
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hU_meas]
  simp_rw [hU_law]
  exact hΦ_law

/-- **Countable independent sampling from a uniform $[0, 1]$ variable**: given a
$\mathcal{G}$-measurable $\mathrm{Unif}([0, 1])$ random variable $\Gamma$ on $(\Omega, \mathcal{F},
P)$ and any countable family of probability laws $\mu_n$ on nonempty standard Borel spaces $S_n$,
there exist mutually independent $\mathcal{G}$-measurable random variables $\xi_n : \Omega \to S_n$
with laws $P_{\xi_n} = \mu_n$. -/
theorem exists_iIndepFun_of_map_eq_volume_Icc
    {Ω : Type*} {𝒢 mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (h𝒢 : 𝒢 ≤ mΩ) {Γ : Ω → ℝ} (hΓ_meas : Measurable[𝒢] Γ)
    (hΓ_law : P.map Γ = volume.restrict (Icc (0 : ℝ) 1))
    {S : ℕ → Type*} [∀ n, MeasurableSpace (S n)] [∀ n, StandardBorelSpace (S n)]
    [∀ n, Nonempty (S n)] (μ : ∀ n, Measure (S n)) [∀ n, IsProbabilityMeasure (μ n)] :
    ∃ ξ : ∀ n, Ω → S n,
      (∀ n, Measurable[𝒢] (ξ n)) ∧
      (∀ n, P.map (ξ n) = μ n) ∧
      iIndepFun ξ P := by
  have hU_prob : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_Icc
  have hΓm : Measurable Γ := hΓ_meas.mono h𝒢 le_rfl
  have hP_prob : IsProbabilityMeasure P := ⟨by
    calc
      P univ = P (Γ ⁻¹' univ) := by simp
      _ = (P.map Γ) univ := (Measure.map_apply hΓm MeasurableSet.univ).symm
      _ = (volume.restrict (Icc (0 : ℝ) 1)) univ := by rw [hΓ_law]
      _ = 1 := measure_univ⟩
  obtain ⟨U, hU_meas, hU_law, hU_indep⟩ := exists_iIndepFun_uniform_Icc
  choose η hη_meas hη_law using fun n ↦ exists_measurable_map_volume_Icc_eq (μ n)
  let ψ : ∀ n, ℝ → S n := fun n t ↦ η n (U n t)
  have hψ_meas : ∀ n, Measurable (ψ n) := fun n ↦ (hη_meas n).comp (hU_meas n)
  have hψ_indep : iIndepFun ψ (volume.restrict (Icc (0 : ℝ) 1)) :=
    hU_indep.comp η hη_meas
  refine ⟨fun n ω ↦ ψ n (Γ ω), fun n ↦ (hψ_meas n).comp hΓ_meas, fun n ↦ ?_, ?_⟩
  · change P.map (ψ n ∘ Γ) = μ n
    rw [← Measure.map_map (hψ_meas n) hΓm, hΓ_law]
    change (volume.restrict (Icc (0 : ℝ) 1)).map (η n ∘ U n) = μ n
    rw [← Measure.map_map (hη_meas n) (hU_meas n), hU_law n, hη_law n]
  · exact iIndepFun_comp_of_map_eq hΓm hΓ_law hψ_meas hψ_indep

/-- **Countable independent sampling on a rich sub-$\sigma$-algebra**: any $d$-rich
sub-$\sigma$-algebra $\mathcal{G} \le \mathcal{F}$ with $d > 0$ supports a countable sequence of
mutually independent $\mathcal{G}$-measurable random variables $\xi_n : \Omega \to S_n$ with
arbitrarily prescribed Borel probability laws $\mu_n$ on nonempty standard Borel spaces $S_n$. -/
theorem IsRichSubSigmaAlgebra.exists_iIndepFun
    {Ω : Type*} {𝒢 mΩ : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    (hd : 0 < d) (h : IsRichSubSigmaAlgebra P 𝒢 d)
    {S : ℕ → Type*} [∀ n, MeasurableSpace (S n)] [∀ n, StandardBorelSpace (S n)]
    [∀ n, Nonempty (S n)] (μ : ∀ n, Measure (S n)) [∀ n, IsProbabilityMeasure (μ n)] :
    ∃ ξ : ∀ n, Ω → S n,
      (∀ n, Measurable[𝒢] (ξ n)) ∧
      (∀ n, P.map (ξ n) = μ n) ∧
      iIndepFun ξ P := by
  obtain ⟨Γ, hΓ_meas, hΓ_law⟩ := h.exists_uniform_Icc hd
  exact exists_iIndepFun_of_map_eq_volume_Icc h.le hΓ_meas hΓ_law μ

end CountableIndependentSampling

section RademacherWitness

/-- The Rademacher sign has expectation $0$ under the fair coin-flip measure
`ProbabilityTheory.uniformOn (Set.univ : Set Bool)`. -/
theorem integral_rademacherSign_uniformBool :
    ∫ b, rademacherSign b ∂uniformOn (univ : Set Bool) = 0 := by
  rw [integral_fintype, Fintype.sum_bool]
  · simp only [Measure.real, uniformOn_univ_bool_singleton, rademacherSign_true,
      rademacherSign_false, smul_eq_mul]
    ring
  · exact Integrable.of_finite

/-- On the product space $(\Omega \times \mathrm{Bool}, P \otimes \mathrm{Unif}(\mathrm{Bool}))$,
the lifted Rademacher sign `fun p ↦ rademacherSign p.2` has expectation $0$. -/
theorem integral_rademacherSign_comp_snd_prod
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    ∫ p : Ω × Bool, rademacherSign p.2
      ∂(P.prod (uniformOn (univ : Set Bool))) = 0 := by
  have hint : Integrable (fun p : Ω × Bool ↦ rademacherSign p.2)
      (P.prod (uniformOn (univ : Set Bool))) := by
    refine Integrable.of_bound (Measurable.of_discrete.comp measurable_snd).aestronglyMeasurable
      1 (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_rademacherSign]
  rw [integral_prod _ hint]
  simp only [integral_rademacherSign_uniformBool, integral_zero]

/-- On the product space $(\Omega \times \mathrm{Bool}, P \otimes \mathrm{Unif}(\mathrm{Bool}))$,
the Rademacher sign `rademacherSign ∘ Prod.snd` is independent of `f ∘ Prod.fst` for every
$P$-a.e.-measurable map $f : \Omega \to S$. -/
theorem indepFun_fst_snd_rademacherSign
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → S} (hf : AEMeasurable f P) :
    IndepFun (f ∘ Prod.fst) (rademacherSign ∘ Prod.snd)
      (P.prod (uniformOn (univ : Set Bool))) := by
  have hfst_snd : IndepFun (Prod.fst : Ω × Bool → Ω) (Prod.snd : Ω × Bool → Bool)
      (P.prod (uniformOn (univ : Set Bool))) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    have hpair : (fun p : Ω × Bool ↦ (p.1, p.2)) = id := rfl
    rw [hpair, Measure.map_id, Measure.map_fst_prod, Measure.map_snd_prod,
      measure_univ, measure_univ, one_smul, one_smul]
  have hf' : AEMeasurable f ((P.prod (uniformOn (univ : Set Bool))).map Prod.fst) := by
    rwa [Measure.map_fst_prod, measure_univ, one_smul]
  exact hfst_snd.comp₀ measurable_fst.aemeasurable measurable_snd.aemeasurable hf'
    Measurable.of_discrete.aemeasurable

/-- Every $d$-rich sub-$\sigma$-algebra with $d > 0$ supports a $\mathcal{G}$-measurable symmetric
$\pm 1$ Rademacher random variable with mean $0$ and square $1$. -/
theorem IsRichSubSigmaAlgebra.exists_rademacher
    {Ω : Type*} {𝒢 mΩ : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    (hd : 0 < d) (h : IsRichSubSigmaAlgebra P 𝒢 d) :
    ∃ α : Ω → ℝ,
      Measurable[𝒢] α ∧
      (∀ ω, α ω = 1 ∨ α ω = -1) ∧
      P {ω | α ω = 1} = 1 / 2 ∧
      P {ω | α ω = -1} = 1 / 2 ∧
      ∫ ω, α ω ∂P = 0 ∧
      (∀ ω, α ω ^ 2 = 1) := by
  obtain ⟨Γ, hΓ_meas, hΓ_law⟩ := h.exists_uniform_Icc hd
  obtain ⟨η, hη_meas, hη_law⟩ :=
    exists_measurable_map_volume_Icc_eq (uniformOn (univ : Set Bool))
  let β : Ω → Bool := η ∘ Γ
  have hβ_measG : Measurable[𝒢] β := hη_meas.comp hΓ_meas
  have hβ_meas : Measurable β := hβ_measG.mono h.le le_rfl
  have hΓm : Measurable Γ := hΓ_meas.mono h.le le_rfl
  have hβ_law : P.map β = uniformOn (univ : Set Bool) := by
    rw [← Measure.map_map hη_meas hΓm, hΓ_law, hη_law]
  refine ⟨rademacherSign ∘ β, Measurable.of_discrete.comp hβ_measG, fun ω ↦ ?_, ?_, ?_, ?_,
    fun ω ↦ rademacherSign_sq (β ω)⟩
  · cases hβ : β ω <;> simp [hβ]
  · have hset : {ω | (rademacherSign ∘ β) ω = 1} = β ⁻¹' {true} := by
      ext ω
      cases hβ : β ω <;> simp [hβ]; norm_num
    rw [hset, ← Measure.map_apply hβ_meas (measurableSet_singleton true), hβ_law,
      uniformOn_univ_bool_singleton]
  · have hset : {ω | (rademacherSign ∘ β) ω = -1} = β ⁻¹' {false} := by
      ext ω
      cases hβ : β ω <;> simp [hβ]; norm_num
    rw [hset, ← Measure.map_apply hβ_meas (measurableSet_singleton false), hβ_law,
      uniformOn_univ_bool_singleton]
  · change ∫ ω, rademacherSign (β ω) ∂P = 0
    rw [← integral_map hβ_meas.aemeasurable Measurable.of_discrete.aestronglyMeasurable, hβ_law,
      integral_rademacherSign_uniformBool]

end RademacherWitness

section Witnesses

/-- **Positive witness**: Lebesgue measure restricted to $[0, 1]$ with its Borel $\sigma$-algebra
is $d$-rich for every dimension $d \in \mathbb{N}$. -/
theorem isRichSubSigmaAlgebra_volume_Icc (d : ℕ) :
    IsRichSubSigmaAlgebra (volume.restrict (Icc (0 : ℝ) 1)) inferInstance d := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_Icc
  refine ⟨le_rfl, fun μ ↦ ?_⟩
  let ν : Measure (EuclideanSpace ℝ (Fin d)) :=
    ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d)))
  obtain ⟨ξ, hξ_meas, hξ_law⟩ := exists_measurable_map_volume_Icc_eq ν
  have hmem_edist :
      MemLp (fun x ↦ edist (ξ x) (0 : EuclideanSpace ℝ (Fin d))) 2
        (volume.restrict (Icc (0 : ℝ) 1)) := by
    rw [← TauCeti.hasFiniteMoment_map_iff_memLp_edist hξ_meas.aemeasurable 0, hξ_law]
    exact μ.hasFiniteMoment
  have hmem : MemLp ξ 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
    (memLp_congr_eNorm (measurable_edist_left.comp hξ_meas).aestronglyMeasurable
      hξ_meas.aestronglyMeasurable
      (.of_forall fun x ↦ by simp [eDist_eq_eNorm_sub])).mp hmem_edist
  exact ⟨ξ, hξ_meas, hmem, hξ_law⟩

/-- **Negative witness**: a Dirac mass $\delta_0$ on $\mathbb{R}$ is not $d$-rich for any
$d > 0$, because its pushforwards are atomic and cannot realize $\mathrm{Unif}([0, 1])$. -/
theorem not_isRichSubSigmaAlgebra_dirac {d : ℕ} (hd : 0 < d) :
    ¬ IsRichSubSigmaAlgebra (Measure.dirac (0 : ℝ)) inferInstance d := by
  intro h
  obtain ⟨Γ, hΓ_meas, hΓ_law⟩ := h.exists_uniform_Icc hd
  have h1 : ((Measure.dirac (0 : ℝ)).map Γ) {Γ 0} = 1 := by
    rw [Measure.map_dirac' hΓ_meas, Measure.dirac_apply_of_mem (mem_singleton _)]
  have h0 : (volume.restrict (Icc (0 : ℝ) 1)) {Γ 0} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null inter_subset_left (measure_singleton _)
  rw [hΓ_law, h0] at h1
  exact zero_ne_one h1

/-- **Sharpness counterexample**: even though $([0, 1], \mathcal{B}([0, 1]), \lambda)$ is rich, it
admits no measurable $\pm 1$-valued random variable $\alpha$ with $\lambda(\alpha = 1) = 1/2$ that
is independent of the identity coordinate $\mathrm{id}$. Thus independent Rademacher perturbations
of an already-given random variable require product-space enlargement rather than richness alone. -/
theorem not_exists_indepFun_rademacher_of_eq_id :
    ¬ ∃ α : ℝ → ℝ,
        Measurable α ∧
        IndepFun id α (volume.restrict (Icc (0 : ℝ) 1)) ∧
        (∀ ω, α ω = 1 ∨ α ω = -1) ∧
        (volume.restrict (Icc (0 : ℝ) 1)) {ω | α ω = 1} = 1 / 2 := by
  rintro ⟨α, hα_meas, h_indep, -, h_half⟩
  let U : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let A : Set ℝ := α ⁻¹' {1}
  have hA_meas : MeasurableSet A := hα_meas (measurableSet_singleton 1)
  have h_mul :=
    indepFun_iff_measure_inter_preimage_eq_mul.mp h_indep A {1} hA_meas (measurableSet_singleton 1)
  have hA_eq : U A = 1 / 2 := h_half
  have h_self : U A = U A * U A := by
    simpa [A, U] using h_mul
  rw [hA_eq] at h_self
  have h_real := congrArg ENNReal.toReal h_self
  norm_num at h_real

end Witnesses

end PaperLib.ProbabilityTheory
