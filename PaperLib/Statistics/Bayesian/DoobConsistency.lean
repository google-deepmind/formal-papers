module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Posterior
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Bernoulli.Measurability

import PaperLib.Probability.Kernel.CondExpKernel
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.StrongLaw

/-!
# Doob's Posterior Consistency Theorem

Finite and countable i.i.d. product sampling Markov kernels, Doob's tail identifiability
theorem on standard Borel parameter spaces with countably generated observation spaces, almost-sure
and $L^1 / L^2$ posterior expectation convergence via Lévy's upward martingale convergence
theorem, augmented-filtration predictive consistency, a Bernoulli parameter estimation witness on
$(0, 1)$, and a non-injective sharpness counterexample.

## Main declarations

- `ProbabilityTheory.Kernel.finSample`, `ProbabilityTheory.Kernel.finSample_def`,
  `ProbabilityTheory.Kernel.finSample_apply`,
  `ProbabilityTheory.Kernel.iidSample`, `ProbabilityTheory.Kernel.iidSample_def`,
  `ProbabilityTheory.Kernel.iidSample_apply`,
  `ProbabilityTheory.Kernel.iidSample_map_finRestrict`,
  `ProbabilityTheory.Kernel.finSample_map_castLE`: finite $n$-fold and countable i.i.d.
  product sampling Markov kernels and their prefix-restriction identities.
- `ProbabilityTheory.exists_measurable_tail_estimator_ae_eq`,
  `ProbabilityTheory.ae_eq_compProd_iidSample`: existence of a Borel measurable tail estimator
  $\hat{\theta} : (\mathbb{N} \to \mathcal{X}) \to \Theta$ recovering the true parameter
  $R(\theta)^{\otimes \mathbb{N}}$-almost surely for every $\theta \in \Theta$ and
  $(Q \otimes R^{\otimes \mathbb{N}})$-almost surely.
- `ProbabilityTheory.samplePrefixSigma`, `ProbabilityTheory.prodSamplePrefixFiltration`,
  `ProbabilityTheory.iSup_prodSamplePrefixFiltration_eq_comap_snd`,
  `ProbabilityTheory.tendsto_ae_condExp_iidSample`,
  `ProbabilityTheory.tendsto_eLpNorm_one_condExp_iidSample`,
  `ProbabilityTheory.tendsto_eLpNorm_two_condExp_iidSample`,
  `ProbabilityTheory.tendsto_ae_posterior_integral`: Doob's posterior consistency theorem in
  conditional-expectation ($a.e.$, $L^1$, $L^2$) and regular posterior kernel integral forms.
- `ProbabilityTheory.augPrefixSigma`, `ProbabilityTheory.augPrefixFiltration`,
  `ProbabilityTheory.iSup_augPrefixFiltration_eq_comap_snd`,
  `ProbabilityTheory.tendsto_ae_condExp_iidSample_prod`,
  `ProbabilityTheory.tendsto_eLpNorm_one_condExp_iidSample_prod`,
  `ProbabilityTheory.tendsto_eLpNorm_two_condExp_iidSample_prod`: augmented-filtration predictive
  consistency for jointly measurable observables $Y(\theta, x_1)$.
- `ProbabilityTheory.bernoulliProbKernel`, `ProbabilityTheory.bernoulliProbKernel_injective`,
  `ProbabilityTheory.uniformUnitIooMeasure`,
  `ProbabilityTheory.bernoulli_doob_posterior_consistency`,
  `ProbabilityTheory.bernoulli_uniform_doob_posterior_consistency`,
  `ProbabilityTheory.exists_not_doobConsistency_of_not_injective`: positive Bernoulli witness on
  $\Theta = (0, 1)$ and sharpness counterexample showing failure of consistency when $R$ is not
  injective.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Finite and infinite product sampling Markov kernels -/

namespace Kernel

/-- The $n$-fold i.i.d. product sampling Markov kernel sending a parameter $\theta \in \Theta$ to
the product measure $(\kappa(\theta))^{\otimes n}$ on $\mathrm{Fin}\,n \to \mathcal{X}$. -/
@[expose]
noncomputable def finSample {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧]
    (κ : Kernel Θ 𝓧) [IsMarkovKernel κ] (n : ℕ) : Kernel Θ (Fin n → 𝓧) where
  toFun θ := Measure.pi (fun _ : Fin n ↦ κ θ)
  measurable' := by
    refine Measurable.measure_of_isPiSystem generateFrom_pi.symm isPiSystem_pi ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      simp_rw [Measure.pi_pi]
      exact Finset.measurable_prod Finset.univ fun i _ ↦
        Kernel.measurable_coe κ (ht i (Set.mem_univ i))
    · simp_rw [measure_univ]
      exact measurable_const

/-- Definitional unfolding of `ProbabilityTheory.Kernel.finSample`. -/
lemma finSample_def {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧]
    (κ : Kernel Θ 𝓧) [IsMarkovKernel κ] (n : ℕ) :
    finSample κ n =
      ⟨fun θ ↦ Measure.pi (fun _ : Fin n ↦ κ θ), (finSample κ n).measurable⟩ := rfl

/-- Evaluation of the $n$-fold i.i.d. sampling kernel at parameter $\theta$. -/
@[simp, grind =]
theorem finSample_apply {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧]
    (κ : Kernel Θ 𝓧) [IsMarkovKernel κ] (n : ℕ) (θ : Θ) :
    finSample κ n θ = Measure.pi (fun _ : Fin n ↦ κ θ) := rfl

instance instIsMarkovKernelFinSample {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧]
    (κ : Kernel Θ 𝓧) [IsMarkovKernel κ] (n : ℕ) :
    IsMarkovKernel (finSample κ n) :=
  ⟨fun θ ↦ by rw [finSample_apply]; infer_instance⟩

/-- The countable i.i.d. product sampling Markov kernel sending a parameter $\theta \in \Theta$ to
the infinite product measure $(\kappa(\theta))^{\otimes \mathbb{N}}$ on
$\mathbb{N} \to \mathcal{X}$. -/
@[expose]
noncomputable def iidSample {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧]
    (κ : Kernel Θ 𝓧) [IsMarkovKernel κ] : Kernel Θ (ℕ → 𝓧) where
  toFun θ := Measure.infinitePi (fun _ : ℕ ↦ κ θ)
  measurable' := by
    refine Measurable.measure_of_isPiSystem generateFrom_measurableCylinders.symm
      isPiSystem_measurableCylinders ?_ ?_
    · intro s hs
      rcases (MeasureTheory.mem_measurableCylinders s).1 hs with ⟨I, S, hS, rfl⟩
      have hcyl : ∀ θ : Θ,
          Measure.infinitePi (fun _ : ℕ ↦ κ θ) (MeasureTheory.cylinder I S) =
            Measure.pi (fun _ : I ↦ κ θ) S := fun θ ↦ by
        rw [MeasureTheory.cylinder, ← Measure.map_apply (Finset.measurable_restrict I) hS,
          Measure.infinitePi_map_restrict]
      simp_rw [hcyl]
      refine (Measure.measurable_coe hS).comp ?_
      refine Measurable.measure_of_isPiSystem generateFrom_pi.symm isPiSystem_pi ?_ ?_
      · rintro _ ⟨t, ht, rfl⟩
        simp_rw [Measure.pi_pi]
        exact Finset.measurable_prod Finset.univ fun i _ ↦
          Kernel.measurable_coe κ (ht i (Set.mem_univ i))
      · simp_rw [measure_univ]
        exact measurable_const
    · simp_rw [measure_univ]
      exact measurable_const

/-- Definitional unfolding of `ProbabilityTheory.Kernel.iidSample`. -/
lemma iidSample_def {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧]
    (κ : Kernel Θ 𝓧) [IsMarkovKernel κ] :
    iidSample κ =
      ⟨fun θ ↦ Measure.infinitePi (fun _ : ℕ ↦ κ θ), (iidSample κ).measurable⟩ := rfl

/-- Evaluation of the countable i.i.d. sampling kernel at parameter $\theta$. -/
@[simp, grind =]
theorem iidSample_apply {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧]
    (κ : Kernel Θ 𝓧) [IsMarkovKernel κ] (θ : Θ) :
    iidSample κ θ = Measure.infinitePi (fun _ : ℕ ↦ κ θ) := rfl

instance instIsMarkovKernelIidSample {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧]
    (κ : Kernel Θ 𝓧) [IsMarkovKernel κ] :
    IsMarkovKernel (iidSample κ) :=
  ⟨fun θ ↦ by rw [iidSample_apply]; infer_instance⟩

/-- Pushing forward the countable i.i.d. sampling kernel along the prefix projection
$x \mapsto (x_0, \dots, x_{n-1})$ yields the finite $n$-sample product kernel. -/
@[simp]
theorem iidSample_map_finRestrict {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧]
    (κ : Kernel Θ 𝓧) [IsMarkovKernel κ] (n : ℕ) :
    (Kernel.iidSample κ).map (fun x (i : Fin n) ↦ x i) = Kernel.finSample κ n := by
  ext θ : 1
  have hmeas : Measurable (fun (x : ℕ → 𝓧) (i : Fin n) ↦ x i) := by fun_prop
  rw [Kernel.map_apply _ hmeas, iidSample_apply, finSample_apply]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : ((fun (x : ℕ → 𝓧) (i : Fin n) ↦ x i) ⁻¹' Set.univ.pi s) =
      (Finset.range n : Set ℕ).pi
        (fun k ↦ if hk : k < n then s ⟨k, hk⟩ else Set.univ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Finset.mem_coe,
      Finset.mem_range]
    refine ⟨fun h k hk ↦ ?_, fun h ⟨k, hk⟩ ↦ ?_⟩
    · rw [dite_eq_left hk]
      exact h ⟨k, hk⟩
    · have hk' := h k hk
      rwa [dite_eq_left hk] at hk'
  rw [hpre, Measure.infinitePi_pi]
  · rw [Finset.prod_range]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [dite_eq_left i.isLt]
  · intro k hk
    simp only [Finset.mem_range] at hk
    rw [dite_eq_left hk]
    exact hs ⟨k, hk⟩

/-- Pushing forward the $n$-sample product kernel along coordinate restriction to the first
$m \le n$ coordinates yields the $m$-sample product kernel. -/
theorem finSample_map_castLE {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧]
    (κ : Kernel Θ 𝓧) [IsMarkovKernel κ] {m n : ℕ} (hmn : m ≤ n) :
    (Kernel.finSample κ n).map (fun x (i : Fin m) ↦ x (Fin.castLE hmn i)) =
      Kernel.finSample κ m := by
  ext θ : 1
  have hmeas : Measurable (fun (x : Fin n → 𝓧) (i : Fin m) ↦ x (Fin.castLE hmn i)) := by fun_prop
  rw [Kernel.map_apply _ hmeas, finSample_apply, finSample_apply]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let t : Fin n → Set 𝓧 := fun j ↦ if hj : (j : ℕ) < m then s ⟨j, hj⟩ else Set.univ
  have hpre : ((fun (x : Fin n → 𝓧) (i : Fin m) ↦ x (Fin.castLE hmn i)) ⁻¹' Set.univ.pi s) =
      Set.univ.pi t := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, t]
    refine ⟨fun h j ↦ ?_, fun h i ↦ ?_⟩
    · split_ifs with hj
      · exact h ⟨j, hj⟩
      · exact Set.mem_univ _
    · have hi := h (Fin.castLE hmn i)
      have him : ((Fin.castLE hmn i : Fin n) : ℕ) < m := i.isLt
      rwa [dite_eq_left him] at hi
  rw [hpre, Measure.pi_pi]
  have hsub : Finset.univ.image (Fin.castLE hmn) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.prod_subset hsub]
  · rw [Finset.prod_image (fun a _ b _ hab ↦ Fin.castLE_injective hmn hab)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [t]
    have him : ((Fin.castLE hmn i : Fin n) : ℕ) < m := i.isLt
    have hfin_eq : (⟨(Fin.castLE hmn i : ℕ), him⟩ : Fin m) = i := Fin.ext rfl
    rw [dite_eq_left him, hfin_eq]
  · intro j _ hj_not
    have hj_ge : ¬ ((j : ℕ) < m) := fun hj_lt ↦
      hj_not (Finset.mem_image.2 ⟨⟨j, hj_lt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp only [t]
    rw [dite_eq_right hj_ge, measure_univ]

end Kernel

/-! ### Doob's tail identifiability theorem -/

private lemma exists_countable_piSystem_generateFrom (𝓧 : Type*) [MeasurableSpace 𝓧]
    [MeasurableSpace.CountablyGenerated 𝓧] :
    ∃ B : ℕ → Set 𝓧, (∀ m, MeasurableSet (B m)) ∧ IsPiSystem (Set.range B) ∧
      ‹MeasurableSpace 𝓧› = MeasurableSpace.generateFrom (Set.range B) := by
  classical
  let A : ℕ → Set 𝓧 := MeasurableSpace.natGeneratingSequence 𝓧
  let C : Set (Set 𝓧) := Set.range (fun I : Finset ℕ ↦ ⋂ n ∈ I, A n)
  have hC_count : C.Countable := Set.countable_range _
  have hC_univ : Set.univ ∈ C := ⟨∅, by simp⟩
  let _ : Countable C := hC_count.to_subtype
  let _ : Nonempty C := ⟨⟨Set.univ, hC_univ⟩⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat C
  let B : ℕ → Set 𝓧 := fun m ↦ (f m).val
  have hB_range : Set.range B = C := by
    ext s
    refine ⟨fun ⟨m, hm⟩ ↦ hm ▸ (f m).property, fun hs ↦ ?_⟩
    obtain ⟨m, hm⟩ := hf ⟨s, hs⟩
    exact ⟨m, congrArg Subtype.val hm⟩
  refine ⟨B, fun m ↦ ?_, ?_, ?_⟩
  · have hm : B m ∈ C := hB_range ▸ Set.mem_range_self m
    rcases hm with ⟨I, hI⟩
    rw [← hI]
    exact MeasurableSet.biInter (Finset.countable_toSet I) fun n _ ↦
      MeasurableSpace.measurableSet_natGeneratingSequence n
  · rw [hB_range]
    rintro _ ⟨I₁, rfl⟩ _ ⟨I₂, rfl⟩ _
    refine ⟨I₁ ∪ I₂, ?_⟩
    ext x
    simp [or_imp, forall_and]
  · rw [hB_range]
    refine le_antisymm ?_ ?_
    · rw [← MeasurableSpace.generateFrom_natGeneratingSequence 𝓧]
      refine MeasurableSpace.generateFrom_mono fun s hs ↦ ?_
      rcases hs with ⟨n, rfl⟩
      exact ⟨{n}, by simp [A]⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨I, rfl⟩
      exact MeasurableSet.biInter (Finset.countable_toSet I) fun n _ ↦
        MeasurableSpace.measurableSet_natGeneratingSequence n

/-- **Doob's Tail Identifiability Theorem**: on a standard Borel parameter space $\Theta$ and a
countably generated observation space $\mathcal{X}$, if a Markov kernel
$R : \Theta \rightsquigarrow \mathcal{X}$ is injective, then there exists a Borel measurable tail
estimator $\hat{\theta} : (\mathbb{N} \to \mathcal{X}) \to \Theta$ such that for every
$\theta \in \Theta$, $\hat{\theta}(x') = \theta$ for $R(\theta)^{\otimes \mathbb{N}}$-almost
every observation sequence $x' \in \mathcal{X}^{\mathbb{N}}$. -/
theorem exists_measurable_tail_estimator_ae_eq {Θ 𝓧 : Type*} [MeasurableSpace Θ]
    [StandardBorelSpace Θ] [Nonempty Θ] [MeasurableSpace 𝓧]
    [MeasurableSpace.CountablyGenerated 𝓧] {R : Kernel Θ 𝓧} [IsMarkovKernel R]
    (hR : Function.Injective R) :
    ∃ thetaHat : (ℕ → 𝓧) → Θ, Measurable thetaHat ∧
      ∀ θ : Θ, ∀ᵐ x' ∂(Kernel.iidSample R θ), thetaHat x' = θ := by
  classical
  rcases exists_countable_piSystem_generateFrom 𝓧 with ⟨B, hB_meas, hB_pi, hB_gen⟩
  let Φ : Θ → (ℕ → ℝ) := fun θ m ↦ (R θ (B m)).toReal
  have hΦ_meas : Measurable Φ :=
    measurable_pi_iff.2 fun m ↦ (Kernel.measurable_coe R (hB_meas m)).ennreal_toReal
  have hΦ_inj : Function.Injective Φ := by
    intro θ₁ θ₂ hΦ_eq
    apply hR
    refine MeasureTheory.ext_of_generate_finite (Set.range B) hB_gen hB_pi ?_ (by simp)
    rintro s ⟨m, rfl⟩
    have hm : (R θ₁ (B m)).toReal = (R θ₂ (B m)).toReal := congrFun hΦ_eq m
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 hm
  have hΦ_emb : MeasurableEmbedding Φ := hΦ_meas.measurableEmbedding hΦ_inj
  let ψ : (ℕ → ℝ) → Θ :=
    fun y ↦ if h : y ∈ Set.range Φ then Classical.choose h else Classical.arbitrary Θ
  have hψ_inv : ∀ θ, ψ (Φ θ) = θ := by
    intro θ
    have h : Φ θ ∈ Set.range Φ := ⟨θ, rfl⟩
    dsimp only [ψ]
    rw [dite_eq_left h]
    exact hΦ_inj (Classical.choose_spec h)
  have hψ_meas : Measurable ψ := by
    intro U hU
    have himg : MeasurableSet (Φ '' U) := hΦ_emb.measurableSet_image.2 hU
    have hrange : MeasurableSet (Set.range Φ) := by
      rw [← Set.image_univ]
      exact hΦ_emb.measurableSet_image.2 MeasurableSet.univ
    by_cases h0 : Classical.arbitrary Θ ∈ U
    · have hpre : ψ ⁻¹' U = (Φ '' U) ∪ (Set.range Φ)ᶜ := by
        ext y
        by_cases hy : y ∈ Set.range Φ
        · rcases hy with ⟨θ, rfl⟩
          simp only [Set.mem_preimage, hψ_inv, Set.mem_union, hΦ_inj.mem_set_image,
            Set.mem_compl_iff, Set.mem_range, exists_apply_eq_apply, not_true_eq_false, or_false]
        · dsimp only [ψ]
          rw [Set.mem_preimage, dite_eq_right hy]
          exact iff_of_true h0 (Or.inr hy)
      rw [hpre]
      exact himg.union hrange.compl
    · have hpre : ψ ⁻¹' U = Φ '' U := by
        ext y
        by_cases hy : y ∈ Set.range Φ
        · rcases hy with ⟨θ, rfl⟩
          simp only [Set.mem_preimage, hψ_inv, hΦ_inj.mem_set_image]
        · dsimp only [ψ]
          rw [Set.mem_preimage, dite_eq_right hy]
          exact iff_of_false h0 fun ⟨θ, _, hθ⟩ ↦ hy ⟨θ, hθ⟩
      rw [hpre]
      exact himg
  let Φhat : (ℕ → 𝓧) → (ℕ → ℝ) := fun x' m ↦
    Filter.limsup (fun n : ℕ ↦
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (B m).indicator (fun _ ↦ (1 : ℝ)) (x' i)) Filter.atTop
  have hΦhat_meas : Measurable Φhat := by
    refine measurable_pi_iff.2 fun m ↦ Measurable.limsup fun n ↦ ?_
    refine measurable_const.mul (Finset.measurable_sum (Finset.range n) fun i _ ↦ ?_)
    exact (measurable_const.indicator (hB_meas m)).comp (measurable_pi_apply i)
  refine ⟨ψ ∘ Φhat, hψ_meas.comp hΦhat_meas, fun θ ↦ ?_⟩
  have hcoord : ∀ m : ℕ, ∀ᵐ x' ∂(Kernel.iidSample R θ), Φhat x' m = Φ θ m := by
    intro m
    let fB : 𝓧 → ℝ := (B m).indicator (fun _ ↦ (1 : ℝ))
    have hfB_meas : Measurable fB := measurable_const.indicator (hB_meas m)
    let Z : ℕ → (ℕ → 𝓧) → ℝ := fun i x' ↦ fB (x' i)
    have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦ hfB_meas.comp (measurable_pi_apply i)
    have hZ0_int : Integrable (Z 0) (Kernel.iidSample R θ) := by
      refine Integrable.of_bound (hZ_meas 0).aestronglyMeasurable 1 (ae_of_all _ fun x' ↦ ?_)
      by_cases hx : x' 0 ∈ B m <;> simp [Z, fB, hx]
    have hZ_iIndep : iIndepFun Z (Kernel.iidSample R θ) := by
      rw [Kernel.iidSample_apply]
      exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ R θ) (X := fun _ ↦ fB) (fun _ ↦ hfB_meas)
    have hZ_indep : Pairwise (fun i j ↦ IndepFun (Z i) (Z j) (Kernel.iidSample R θ)) :=
      fun _ _ hij ↦ hZ_iIndep.indepFun hij
    have hZ_ident :
        ∀ i, IdentDistrib (Z i) (Z 0) (Kernel.iidSample R θ) (Kernel.iidSample R θ) := by
      intro i
      refine ⟨(hZ_meas i).aemeasurable, (hZ_meas 0).aemeasurable, ?_⟩
      rw [Kernel.iidSample_apply]
      change (Measure.infinitePi (fun _ : ℕ ↦ R θ)).map (fB ∘ fun x' ↦ x' i) =
        (Measure.infinitePi (fun _ : ℕ ↦ R θ)).map (fB ∘ fun x' ↦ x' 0)
      rw [← Measure.map_map hfB_meas (measurable_pi_apply i),
        ← Measure.map_map hfB_meas (measurable_pi_apply 0),
        Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
    have hZ0_exp : ∫ x', Z 0 x' ∂(Kernel.iidSample R θ) = Φ θ m := by
      rw [Kernel.iidSample_apply]
      change ∫ x', fB (x' 0) ∂(Measure.infinitePi (fun _ : ℕ ↦ R θ)) = (R θ (B m)).toReal
      rw [← integral_map (measurable_pi_apply 0).aemeasurable hfB_meas.aestronglyMeasurable,
        Measure.infinitePi_map_eval]
      dsimp only [fB]
      rw [integral_indicator_const (1 : ℝ) (hB_meas m), smul_eq_mul, mul_one, measureReal_def]
    filter_upwards [ProbabilityTheory.strong_law_ae Z hZ0_int hZ_indep hZ_ident] with x' hx'
    rw [hZ0_exp] at hx'
    simp_rw [smul_eq_mul] at hx'
    exact hx'.limsup_eq
  rw [← ae_all_iff] at hcoord
  filter_upwards [hcoord] with x' hx'
  have hfun : Φhat x' = Φ θ := funext hx'
  simp only [Function.comp_apply, hfun, hψ_inv]

/-- Joint almost-sure recovery on $(Q \otimes R^{\otimes \mathbb{N}})$: any measurable tail
estimator $\hat{\theta}$ satisfying $\hat{\theta}(x') = \theta$ for
$R(\theta)^{\otimes \mathbb{N}}$-a.e. $x'$ satisfies $\theta = \hat{\theta}(x')$ almost surely
under $Q \otimes \mathrm{iidSample}(R)$. -/
theorem ae_eq_compProd_iidSample {Θ 𝓧 : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ]
    [MeasurableSpace 𝓧] (R : Kernel Θ 𝓧) [IsMarkovKernel R]
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    {thetaHat : (ℕ → 𝓧) → Θ} (hthetaHat_meas : Measurable thetaHat)
    (hthetaHat : ∀ θ : Θ, ∀ᵐ x' ∂(Kernel.iidSample R θ), thetaHat x' = θ) :
    (fun p : Θ × (ℕ → 𝓧) ↦ p.1) =ᵐ[Q ⊗ₘ Kernel.iidSample R] (fun p ↦ thetaHat p.2) := by
  have hmeas : MeasurableSet {p : Θ × (ℕ → 𝓧) | p.1 = thetaHat p.2} :=
    measurableSet_eq_fun measurable_fst (hthetaHat_meas.comp measurable_snd)
  rw [Filter.EventuallyEq, Measure.ae_compProd_iff hmeas]
  exact ae_of_all Q fun θ ↦ (hthetaHat θ).mono fun x' hx' ↦ hx'.symm

/-! ### Sample prefix filtrations and Lévy upward convergence helpers -/

/-- The sub-$\sigma$-algebra on $\Theta \times (\mathbb{N} \to \mathcal{X})$ generated by the first
$n$ observations $(x'_0, \dots, x'_{n-1})$. -/
@[expose, instance_reducible]
def samplePrefixSigma (Θ 𝓧 : Type*) [MeasurableSpace 𝓧] (n : ℕ) :
    MeasurableSpace (Θ × (ℕ → 𝓧)) :=
  MeasurableSpace.comap (fun p : Θ × (ℕ → 𝓧) ↦ fun i : Fin n ↦ p.2 i) inferInstance

/-- Definitional unfolding of `ProbabilityTheory.samplePrefixSigma`. -/
lemma samplePrefixSigma_def (Θ 𝓧 : Type*) [MeasurableSpace 𝓧] (n : ℕ) :
    samplePrefixSigma Θ 𝓧 n =
      MeasurableSpace.comap (fun p : Θ × (ℕ → 𝓧) ↦ fun i : Fin n ↦ p.2 i) inferInstance := rfl

/-- The natural filtration on $\Theta \times (\mathbb{N} \to \mathcal{X})$ generated by the
increasing sample prefixes $(x'_0, \dots, x'_{n-1})_{n \in \mathbb{N}}$. -/
@[expose]
def prodSamplePrefixFiltration (Θ 𝓧 : Type*) [MeasurableSpace Θ] [MeasurableSpace 𝓧] :
    Filtration ℕ (inferInstance : MeasurableSpace (Θ × (ℕ → 𝓧))) where
  seq := samplePrefixSigma Θ 𝓧
  mono' m n hmn := by
    have hcomp : (fun (p : Θ × (ℕ → 𝓧)) (i : Fin m) ↦ p.2 i) =
        (fun (y : Fin n → 𝓧) (i : Fin m) ↦ y (Fin.castLE hmn i)) ∘
          (fun (p : Θ × (ℕ → 𝓧)) (j : Fin n) ↦ p.2 j) := rfl
    have hmeas : Measurable (fun (y : Fin n → 𝓧) (i : Fin m) ↦ y (Fin.castLE hmn i)) := by
      fun_prop
    rw [samplePrefixSigma_def, samplePrefixSigma_def, hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hmeas.comap_le
  le' n := by
    rw [samplePrefixSigma_def]
    exact (by fun_prop : Measurable (fun (p : Θ × (ℕ → 𝓧)) (i : Fin n) ↦ p.2 i)).comap_le

/-- Evaluation of `ProbabilityTheory.prodSamplePrefixFiltration` at index $n$. -/
@[simp, grind =]
lemma prodSamplePrefixFiltration_apply (Θ 𝓧 : Type*) [MeasurableSpace Θ] [MeasurableSpace 𝓧]
    (n : ℕ) :
    prodSamplePrefixFiltration Θ 𝓧 n = samplePrefixSigma Θ 𝓧 n := rfl

/-- The supremum $\bigvee_{n \in \mathbb{N}} \mathcal{F}_n$ of the sample prefix filtration equals
the $\sigma$-algebra generated by the full observation sequence $p \mapsto p.2$. -/
theorem iSup_prodSamplePrefixFiltration_eq_comap_snd (Θ 𝓧 : Type*) [MeasurableSpace Θ]
    [MeasurableSpace 𝓧] :
    ⨆ n, prodSamplePrefixFiltration Θ 𝓧 n = MeasurableSpace.comap Prod.snd inferInstance := by
  refine le_antisymm (iSup_le fun n ↦ ?_) ?_
  · have hcomp : (fun (p : Θ × (ℕ → 𝓧)) (i : Fin n) ↦ p.2 i) =
        (fun (x : ℕ → 𝓧) (i : Fin n) ↦ x i) ∘ Prod.snd := rfl
    have hmeas : Measurable (fun (x : ℕ → 𝓧) (i : Fin n) ↦ x i) := by fun_prop
    rw [prodSamplePrefixFiltration_apply, samplePrefixSigma_def, hcomp,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hmeas.comap_le
  · change (⨆ k : ℕ, (inferInstance : MeasurableSpace 𝓧).comap
        (fun x : ℕ → 𝓧 ↦ x k)).comap Prod.snd ≤ ⨆ n, prodSamplePrefixFiltration Θ 𝓧 n
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun k ↦ ?_
    rw [MeasurableSpace.comap_comp]
    have hcomp : (fun x : ℕ → 𝓧 ↦ x k) ∘ Prod.snd =
        (fun y : Fin (k + 1) → 𝓧 ↦ y ⟨k, Nat.lt_succ_self k⟩) ∘
          (fun (p : Θ × (ℕ → 𝓧)) (i : Fin (k + 1)) ↦ p.2 i) := rfl
    have hmeas : Measurable (fun y : Fin (k + 1) → 𝓧 ↦ y ⟨k, Nat.lt_succ_self k⟩) :=
      measurable_pi_apply _
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact (MeasurableSpace.comap_mono hmeas.comap_le).trans
      (le_iSup (prodSamplePrefixFiltration Θ 𝓧) (k + 1))

private lemma integrable_fst_compProd {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (κ : Kernel Θ Ω) [IsMarkovKernel κ]
    {f : Θ → ℝ} (hf : Integrable f Q) :
    Integrable (fun p : Θ × Ω ↦ f p.1) (Q ⊗ₘ κ) :=
  MeasurePreserving.integrable_comp_of_integrable
    ⟨measurable_fst, Measure.fst_compProd Q κ⟩ hf

private lemma memLp_fst_compProd {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (κ : Kernel Θ Ω) [IsMarkovKernel κ]
    {f : Θ → ℝ} (hf : MemLp f 2 Q) :
    MemLp (fun p : Θ × Ω ↦ f p.1) 2 (Q ⊗ₘ κ) :=
  hf.comp_measurePreserving ⟨measurable_fst, Measure.fst_compProd Q κ⟩

private lemma tendsto_ae_condExp_of_aestronglyMeasurable_iSup {Ω : Type*}
    {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ m₀) {g : Ω → ℝ} (hg_int : Integrable g μ)
    (hg_meas : AEStronglyMeasurable[⨆ n, ℱ n] g μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ μ[g | ℱ n] ω) atTop (𝓝 (g ω)) := by
  have hcond : μ[g | ⨆ n, ℱ n] =ᵐ[μ] g :=
    condExp_of_aestronglyMeasurable' (iSup_le ℱ.le) hg_meas hg_int
  filter_upwards [tendsto_ae_condExp g, hcond] with ω hω hω_eq
  exact hω_eq ▸ hω

private lemma tendsto_eLpNorm_one_condExp_of_aestronglyMeasurable_iSup {Ω : Type*}
    {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ m₀) {g : Ω → ℝ} (hg_int : Integrable g μ)
    (hg_meas : AEStronglyMeasurable[⨆ n, ℱ n] g μ) :
    Tendsto (fun n ↦ eLpNorm (μ[g | ℱ n] - g) 1 μ) atTop (𝓝 0) := by
  have hcond : μ[g | ⨆ n, ℱ n] =ᵐ[μ] g :=
    condExp_of_aestronglyMeasurable' (iSup_le ℱ.le) hg_meas hg_int
  refine (tendsto_eLpNorm_condExp (ℱ := ℱ) g).congr fun n ↦ eLpNorm_congr_ae ?_
  filter_upwards [hcond] with ω hω
  simp [hω]

private lemma tendsto_eLpNorm_two_condExp_of_aestronglyMeasurable_iSup {Ω : Type*}
    {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ m₀) {g : Ω → ℝ} (hg_memLp : MemLp g 2 μ)
    (hg_meas : AEStronglyMeasurable[⨆ n, ℱ n] g μ) :
    Tendsto (fun n ↦ eLpNorm (μ[g | ℱ n] - g) 2 μ) atTop (𝓝 0) := by
  have hcond : μ[g | ⨆ n, ℱ n] =ᵐ[μ] g :=
    condExp_of_aestronglyMeasurable' (iSup_le ℱ.le) hg_meas (hg_memLp.integrable one_le_two)
  refine (tendsto_eLpNorm_two_condExp_monotone ℱ.le (fun _ _ h ↦ ℱ.mono h) hg_memLp).congr
    fun n ↦ eLpNorm_congr_ae ?_
  filter_upwards [hcond] with ω hω
  simp [hω]

private lemma aestronglyMeasurable_iSup_prodSamplePrefixFiltration {Θ 𝓧 : Type*}
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ]
    [MeasurableSpace 𝓧] [MeasurableSpace.CountablyGenerated 𝓧]
    {R : Kernel Θ 𝓧} [IsMarkovKernel R] (hR : Function.Injective R)
    (Q : Measure Θ) [IsProbabilityMeasure Q] {f : Θ → ℝ} (hf : AEStronglyMeasurable f Q) :
    AEStronglyMeasurable[⨆ n, prodSamplePrefixFiltration Θ 𝓧 n]
      (fun p : Θ × (ℕ → 𝓧) ↦ f p.1) (Q ⊗ₘ Kernel.iidSample R) := by
  rcases exists_measurable_tail_estimator_ae_eq hR with ⟨thetaHat, hthetaHat_meas, hthetaHat⟩
  have hae_id : (fun p : Θ × (ℕ → 𝓧) ↦ p.1) =ᵐ[Q ⊗ₘ Kernel.iidSample R]
      (fun p ↦ thetaHat p.2) :=
    ae_eq_compProd_iidSample R Q hthetaHat_meas hthetaHat
  have hmp : MeasurePreserving Prod.fst (Q ⊗ₘ Kernel.iidSample R) Q :=
    ⟨measurable_fst, Measure.fst_compProd Q (Kernel.iidSample R)⟩
  have hae_f : (fun p : Θ × (ℕ → 𝓧) ↦ f p.1) =ᵐ[Q ⊗ₘ Kernel.iidSample R]
      (fun p ↦ hf.mk f (thetaHat p.2)) :=
    (hmp.quasiMeasurePreserving.ae_eq_comp hf.ae_eq_mk).trans
      (hae_id.mono fun p hp ↦ congrArg (hf.mk f) hp)
  have hsm : StronglyMeasurable[⨆ n, prodSamplePrefixFiltration Θ 𝓧 n]
      (fun p : Θ × (ℕ → 𝓧) ↦ hf.mk f (thetaHat p.2)) := by
    rw [iSup_prodSamplePrefixFiltration_eq_comap_snd]
    exact (hf.stronglyMeasurable_mk.comp_measurable hthetaHat_meas).comp_measurable
      (Measurable.of_comap_le le_rfl)
  exact hsm.aestronglyMeasurable.congr hae_f.symm

/-! ### Doob's posterior consistency theorems -/

/-- **Doob's Posterior Consistency Theorem** (almost-sure conditional expectation convergence):
on a standard Borel parameter space $\Theta$ and a countably generated observation space
$\mathcal{X}$ with an injective Markov kernel $R : \Theta \rightsquigarrow \mathcal{X}$ and
prior probability measure $Q$, for any $Q$-integrable observable $f : \Theta \to \mathbb{R}$, the
conditional expectation $(Q \otimes R^{\otimes \mathbb{N}})[f(\theta) \mid x'_0, \dots, x'_{n-1}]$
converges $(Q \otimes R^{\otimes \mathbb{N}})$-almost surely to $f(\theta)$. -/
theorem tendsto_ae_condExp_iidSample {Θ 𝓧 : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ]
    [Nonempty Θ] [MeasurableSpace 𝓧] [MeasurableSpace.CountablyGenerated 𝓧]
    {R : Kernel Θ 𝓧} [IsMarkovKernel R] (hR : Function.Injective R)
    (Q : Measure Θ) [IsProbabilityMeasure Q] {f : Θ → ℝ} (hf : Integrable f Q) :
    ∀ᵐ p ∂(Q ⊗ₘ Kernel.iidSample R),
      Tendsto (fun n ↦
        (Q ⊗ₘ Kernel.iidSample R)[fun p' ↦ f p'.1 | prodSamplePrefixFiltration Θ 𝓧 n] p)
        atTop (𝓝 (f p.1)) :=
  tendsto_ae_condExp_of_aestronglyMeasurable_iSup (prodSamplePrefixFiltration Θ 𝓧)
    (integrable_fst_compProd Q (Kernel.iidSample R) hf)
    (aestronglyMeasurable_iSup_prodSamplePrefixFiltration hR Q hf.1)

/-- **Doob's Posterior Consistency Theorem** ($L^1$ convergence): under the hypotheses of
`ProbabilityTheory.tendsto_ae_condExp_iidSample`, the conditional expectations
$(Q \otimes R^{\otimes \mathbb{N}})[f(\theta) \mid x'_0, \dots, x'_{n-1}]$ converge to $f(\theta)$
in $L^1(Q \otimes R^{\otimes \mathbb{N}})$. -/
theorem tendsto_eLpNorm_one_condExp_iidSample {Θ 𝓧 : Type*} [MeasurableSpace Θ]
    [StandardBorelSpace Θ] [Nonempty Θ] [MeasurableSpace 𝓧]
    [MeasurableSpace.CountablyGenerated 𝓧] {R : Kernel Θ 𝓧} [IsMarkovKernel R]
    (hR : Function.Injective R) (Q : Measure Θ) [IsProbabilityMeasure Q]
    {f : Θ → ℝ} (hf : Integrable f Q) :
    Tendsto (fun n ↦ eLpNorm
      ((Q ⊗ₘ Kernel.iidSample R)[fun p ↦ f p.1 | prodSamplePrefixFiltration Θ 𝓧 n] -
        fun p ↦ f p.1) 1 (Q ⊗ₘ Kernel.iidSample R)) atTop (𝓝 0) :=
  tendsto_eLpNorm_one_condExp_of_aestronglyMeasurable_iSup (prodSamplePrefixFiltration Θ 𝓧)
    (integrable_fst_compProd Q (Kernel.iidSample R) hf)
    (aestronglyMeasurable_iSup_prodSamplePrefixFiltration hR Q hf.1)

/-- **Doob's Posterior Consistency Theorem** ($L^2$ convergence): for any square-integrable
observable $f \in \mathcal{L}^2(Q)$, the conditional expectations
$(Q \otimes R^{\otimes \mathbb{N}})[f(\theta) \mid x'_0, \dots, x'_{n-1}]$ converge to $f(\theta)$
in $L^2(Q \otimes R^{\otimes \mathbb{N}})$. -/
theorem tendsto_eLpNorm_two_condExp_iidSample {Θ 𝓧 : Type*} [MeasurableSpace Θ]
    [StandardBorelSpace Θ] [Nonempty Θ] [MeasurableSpace 𝓧]
    [MeasurableSpace.CountablyGenerated 𝓧] {R : Kernel Θ 𝓧} [IsMarkovKernel R]
    (hR : Function.Injective R) (Q : Measure Θ) [IsProbabilityMeasure Q]
    {f : Θ → ℝ} (hf : MemLp f 2 Q) :
    Tendsto (fun n ↦ eLpNorm
      ((Q ⊗ₘ Kernel.iidSample R)[fun p ↦ f p.1 | prodSamplePrefixFiltration Θ 𝓧 n] -
        fun p ↦ f p.1) 2 (Q ⊗ₘ Kernel.iidSample R)) atTop (𝓝 0) :=
  tendsto_eLpNorm_two_condExp_of_aestronglyMeasurable_iSup (prodSamplePrefixFiltration Θ 𝓧)
    (memLp_fst_compProd Q (Kernel.iidSample R) hf)
    (aestronglyMeasurable_iSup_prodSamplePrefixFiltration hR Q hf.aestronglyMeasurable)

private lemma condExp_samplePrefix_ae_eq_posterior_integral {Θ 𝓧 : Type*} [MeasurableSpace Θ]
    [StandardBorelSpace Θ] [Nonempty Θ] [MeasurableSpace 𝓧]
    (R : Kernel Θ 𝓧) [IsMarkovKernel R] (Q : Measure Θ) [IsProbabilityMeasure Q]
    {f : Θ → ℝ} (hf_meas : StronglyMeasurable f) (hf_int : Integrable f Q) (n : ℕ) :
    (Q ⊗ₘ Kernel.iidSample R)[fun p ↦ f p.1 | prodSamplePrefixFiltration Θ 𝓧 n] =ᵐ[
      Q ⊗ₘ Kernel.iidSample R]
      fun p ↦ ∫ θ', f θ' ∂(((Kernel.finSample R n)†Q) (fun i : Fin n ↦ p.2 i)) := by
  let μ : Measure (Θ × (ℕ → 𝓧)) := Q ⊗ₘ Kernel.iidSample R
  let res : (ℕ → 𝓧) → (Fin n → 𝓧) := fun x i ↦ x i
  have hres_meas : Measurable res := by fun_prop
  let π : Θ × (ℕ → 𝓧) → (Fin n → 𝓧) := fun p ↦ res p.2
  have hπ_meas : Measurable π := hres_meas.comp measurable_snd
  have hg_int : Integrable (fun p : Θ × (ℕ → 𝓧) ↦ f p.1) μ :=
    integrable_fst_compProd Q (Kernel.iidSample R) hf_int
  have hcd : μ[fun p ↦ f p.1 | prodSamplePrefixFiltration Θ 𝓧 n] =ᵐ[μ]
      fun p ↦ ∫ θ', f θ' ∂(condDistrib Prod.fst π μ (π p)) :=
    condExp_ae_eq_integral_condDistrib hπ_meas measurable_fst.aemeasurable hf_meas hg_int
  have hmap_π : μ.map π = (Kernel.finSample R n) ∘ₘ Q := by
    have hcomp : π = res ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map hres_meas measurable_snd]
    change Measure.map res μ.snd = (Kernel.finSample R n) ∘ₘ Q
    rw [Measure.snd_compProd, Measure.map_comp Q (Kernel.iidSample R) hres_meas,
      Kernel.iidSample_map_finRestrict]
  have hpost : condDistrib Prod.fst π μ =ᵐ[μ.map π] (Kernel.finSample R n)†Q := by
    refine condDistrib_ae_eq_of_measure_eq_compProd hπ_meas.aemeasurable
      measurable_fst.aemeasurable ?_
    have hpair : (fun p : Θ × (ℕ → 𝓧) ↦ (π p, p.1)) = Prod.swap ∘ Prod.map id res := rfl
    have hprod_map : μ.map (Prod.map id res) = Q ⊗ₘ Kernel.finSample R n := by
      rw [← Measure.compProd_map hres_meas, Kernel.iidSample_map_finRestrict]
    rw [hpair, ← Measure.map_map measurable_swap (measurable_id.prodMap hres_meas),
      hprod_map, ← compProd_posterior_eq_map_swap, hmap_π]
  have hpost_ae : ∀ᵐ p ∂μ, condDistrib Prod.fst π μ (π p) = ((Kernel.finSample R n)†Q) (π p) :=
    ae_of_ae_map hπ_meas.aemeasurable hpost
  filter_upwards [hcd, hpost_ae] with p hp_cd hp_post
  rw [hp_cd, hp_post]

/-- **Doob's Posterior Consistency Theorem** (regular posterior kernel integral convergence):
on a standard Borel parameter space $\Theta$ and a countably generated observation space
$\mathcal{X}$ with an injective Markov kernel $R : \Theta \rightsquigarrow \mathcal{X}$, for
any prior probability measure $Q$ on $\Theta$ and any $Q$-integrable observable
$f : \Theta \to \mathbb{R}$, for $Q$-almost every true parameter $\theta \in \Theta$ and
$R(\theta)^{\otimes \mathbb{N}}$-almost every sample path $x' \in \mathcal{X}^{\mathbb{N}}$,
the posterior expectation
$\int_\Theta f(\theta')\,\mathrm{d}((R^{\otimes n})^\dagger Q)(x'_0, \dots, x'_{n-1})(\theta')$
converges to $f(\theta)$ as $n \to \infty$. -/
theorem tendsto_ae_posterior_integral {Θ 𝓧 : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ]
    [Nonempty Θ] [MeasurableSpace 𝓧] [MeasurableSpace.CountablyGenerated 𝓧]
    {R : Kernel Θ 𝓧} [IsMarkovKernel R] (hR : Function.Injective R)
    (Q : Measure Θ) [IsProbabilityMeasure Q] {f : Θ → ℝ} (hf : Integrable f Q) :
    ∀ᵐ θ ∂Q, ∀ᵐ x' ∂(Kernel.iidSample R θ),
      Tendsto (fun n ↦ ∫ θ', f θ' ∂(((Kernel.finSample R n)†Q) (fun i : Fin n ↦ x' i)))
        atTop (𝓝 (f θ)) := by
  let f_sm : Θ → ℝ := hf.1.mk f
  have hf_sm_meas : StronglyMeasurable f_sm := hf.1.stronglyMeasurable_mk
  have hf_sm_int : Integrable f_sm Q := hf.congr hf.1.ae_eq_mk
  have hcond_ae : ∀ n : ℕ, ∀ᵐ p ∂(Q ⊗ₘ Kernel.iidSample R),
      (Q ⊗ₘ Kernel.iidSample R)[fun p' ↦ f_sm p'.1 | prodSamplePrefixFiltration Θ 𝓧 n] p =
        ∫ θ', f_sm θ' ∂(((Kernel.finSample R n)†Q) (fun i : Fin n ↦ p.2 i)) :=
    fun n ↦ condExp_samplePrefix_ae_eq_posterior_integral R Q hf_sm_meas hf_sm_int n
  rw [← ae_all_iff] at hcond_ae
  have htend_prod : ∀ᵐ p ∂(Q ⊗ₘ Kernel.iidSample R),
      Tendsto (fun n ↦ ∫ θ', f_sm θ' ∂(((Kernel.finSample R n)†Q) (fun i : Fin n ↦ p.2 i)))
        atTop (𝓝 (f_sm p.1)) := by
    filter_upwards [tendsto_ae_condExp_iidSample hR Q hf_sm_int, hcond_ae] with p hp hpeq
    exact hp.congr hpeq
  have htend_meas : MeasurableSet {p : Θ × (ℕ → 𝓧) |
      Tendsto (fun n ↦ ∫ θ', f_sm θ' ∂(((Kernel.finSample R n)†Q) (fun i : Fin n ↦ p.2 i)))
        atTop (𝓝 (f_sm p.1))} := by
    refine MeasureTheory.measurableSet_tendsto_fun (fun n ↦ ?_)
      (hf_sm_meas.measurable.comp measurable_fst)
    have hint_meas : Measurable
        (fun y : Fin n → 𝓧 ↦ ∫ θ', f_sm θ' ∂(((Kernel.finSample R n)†Q) y)) :=
      (hf_sm_meas.comp_measurable measurable_snd).integral_kernel_prod_right'.measurable
    exact hint_meas.comp (by fun_prop)
  have htend_sm : ∀ᵐ θ ∂Q, ∀ᵐ x' ∂(Kernel.iidSample R θ),
      Tendsto (fun n ↦ ∫ θ', f_sm θ' ∂(((Kernel.finSample R n)†Q) (fun i : Fin n ↦ x' i)))
        atTop (𝓝 (f_sm θ)) :=
    (Measure.ae_compProd_iff htend_meas).1 htend_prod
  let N : Set Θ := toMeasurable Q {θ | f θ ≠ f_sm θ}
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable Q _
  have hN_zero : Q N = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.1 hf.1.ae_eq_mk
  have hnull_post : ∀ n : ℕ, ∀ᵐ x' ∂((Kernel.iidSample R) ∘ₘ Q),
      ((Kernel.finSample R n)†Q) (fun i : Fin n ↦ x' i) N = 0 := by
    intro n
    let res : (ℕ → 𝓧) → (Fin n → 𝓧) := fun x i ↦ x i
    have hres_meas : Measurable res := by fun_prop
    have hlint : ∫⁻ y, ((Kernel.finSample R n)†Q) y N ∂((Kernel.finSample R n) ∘ₘ Q) = 0 := by
      rw [← Measure.bind_apply hN_meas (Kernel.aemeasurable _)]
      change (((Kernel.finSample R n)†Q) ∘ₘ ((Kernel.finSample R n) ∘ₘ Q)) N = 0
      rw [posterior_comp_self, hN_zero]
    have hae_y : ∀ᵐ y ∂((Kernel.finSample R n) ∘ₘ Q), ((Kernel.finSample R n)†Q) y N = 0 :=
      (lintegral_eq_zero_iff (Kernel.measurable_coe _ hN_meas)).1 hlint
    have hmap_comp : ((Kernel.iidSample R) ∘ₘ Q).map res = (Kernel.finSample R n) ∘ₘ Q := by
      rw [Measure.map_comp Q (Kernel.iidSample R) hres_meas, Kernel.iidSample_map_finRestrict]
    rw [← hmap_comp] at hae_y
    exact ae_of_ae_map hres_meas.aemeasurable hae_y
  rw [← ae_all_iff] at hnull_post
  have hnull_comp := Measure.ae_ae_of_ae_comp hnull_post
  filter_upwards [htend_sm, hf.1.ae_eq_mk, hnull_comp] with θ hθ_tend hθ_eq hθ_null
  filter_upwards [hθ_tend, hθ_null] with x' hx'_tend hx'_null
  rw [hθ_eq]
  refine hx'_tend.congr fun n ↦ integral_congr_ae ?_
  have hsub : {θ' | f θ' ≠ f_sm θ'} ⊆ N := subset_toMeasurable Q _
  exact Filter.EventuallyEq.symm (ae_iff.2 (measure_mono_null hsub (hx'_null n)))

/-! ### Augmented-filtration predictive consistency -/

/-- The augmented sub-$\sigma$-algebra on
$\Theta \times (\mathbb{N} \to \mathcal{X}) \times \Omega_1$ generated by the first $n$
observations $(x'_0, \dots, x'_{n-1})$ together with the auxiliary component $x_1 \in \Omega_1$. -/
@[expose, instance_reducible]
def augPrefixSigma (Θ 𝓧 Ω₁ : Type*) [MeasurableSpace 𝓧] [MeasurableSpace Ω₁] (n : ℕ) :
    MeasurableSpace (Θ × (ℕ → 𝓧) × Ω₁) :=
  MeasurableSpace.comap
    (fun p : Θ × (ℕ → 𝓧) × Ω₁ ↦ ((fun i : Fin n ↦ p.2.1 i), p.2.2)) inferInstance

/-- Definitional unfolding of `ProbabilityTheory.augPrefixSigma`. -/
lemma augPrefixSigma_def (Θ 𝓧 Ω₁ : Type*) [MeasurableSpace 𝓧] [MeasurableSpace Ω₁] (n : ℕ) :
    augPrefixSigma Θ 𝓧 Ω₁ n = MeasurableSpace.comap
      (fun p : Θ × (ℕ → 𝓧) × Ω₁ ↦ ((fun i : Fin n ↦ p.2.1 i), p.2.2)) inferInstance := rfl

/-- The augmented natural filtration on
$\Theta \times (\mathbb{N} \to \mathcal{X}) \times \Omega_1$ generated by
$((x'_0, \dots, x'_{n-1}), x_1)_{n \in \mathbb{N}}$. -/
@[expose]
def augPrefixFiltration (Θ 𝓧 Ω₁ : Type*) [MeasurableSpace Θ] [MeasurableSpace 𝓧]
    [MeasurableSpace Ω₁] :
    Filtration ℕ (inferInstance : MeasurableSpace (Θ × (ℕ → 𝓧) × Ω₁)) where
  seq := augPrefixSigma Θ 𝓧 Ω₁
  mono' m n hmn := by
    have hcomp : (fun p : Θ × (ℕ → 𝓧) × Ω₁ ↦ ((fun i : Fin m ↦ p.2.1 i), p.2.2)) =
        (fun q : (Fin n → 𝓧) × Ω₁ ↦ ((fun i : Fin m ↦ q.1 (Fin.castLE hmn i)), q.2)) ∘
          (fun p : Θ × (ℕ → 𝓧) × Ω₁ ↦ ((fun j : Fin n ↦ p.2.1 j), p.2.2)) := rfl
    have hmeas : Measurable
        (fun q : (Fin n → 𝓧) × Ω₁ ↦ ((fun i : Fin m ↦ q.1 (Fin.castLE hmn i)), q.2)) := by
      fun_prop
    rw [augPrefixSigma_def, augPrefixSigma_def, hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hmeas.comap_le
  le' n := by
    rw [augPrefixSigma_def]
    exact (by fun_prop : Measurable
      (fun p : Θ × (ℕ → 𝓧) × Ω₁ ↦ ((fun i : Fin n ↦ p.2.1 i), p.2.2))).comap_le

/-- Evaluation of `ProbabilityTheory.augPrefixFiltration` at index $n$. -/
@[simp, grind =]
lemma augPrefixFiltration_apply (Θ 𝓧 Ω₁ : Type*) [MeasurableSpace Θ] [MeasurableSpace 𝓧]
    [MeasurableSpace Ω₁] (n : ℕ) :
    augPrefixFiltration Θ 𝓧 Ω₁ n = augPrefixSigma Θ 𝓧 Ω₁ n := rfl

/-- The supremum $\bigvee_{n \in \mathbb{N}} \mathcal{G}_n$ of the augmented prefix filtration
equals the $\sigma$-algebra generated by the observation-and-auxiliary pair $p \mapsto p.2$. -/
theorem iSup_augPrefixFiltration_eq_comap_snd (Θ 𝓧 Ω₁ : Type*) [MeasurableSpace Θ]
    [MeasurableSpace 𝓧] [MeasurableSpace Ω₁] :
    ⨆ n, augPrefixFiltration Θ 𝓧 Ω₁ n = MeasurableSpace.comap Prod.snd inferInstance := by
  refine le_antisymm (iSup_le fun n ↦ ?_) ?_
  · have hcomp : (fun p : Θ × (ℕ → 𝓧) × Ω₁ ↦ ((fun i : Fin n ↦ p.2.1 i), p.2.2)) =
        (fun q : (ℕ → 𝓧) × Ω₁ ↦ ((fun i : Fin n ↦ q.1 i), q.2)) ∘ Prod.snd := rfl
    have hmeas : Measurable (fun q : (ℕ → 𝓧) × Ω₁ ↦ ((fun i : Fin n ↦ q.1 i), q.2)) := by
      fun_prop
    rw [augPrefixFiltration_apply, augPrefixSigma_def, hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hmeas.comap_le
  · change (MeasurableSpace.prod
        (⨆ k : ℕ, (inferInstance : MeasurableSpace 𝓧).comap (fun x : ℕ → 𝓧 ↦ x k))
        (inferInstance : MeasurableSpace Ω₁)).comap Prod.snd ≤
      ⨆ n, augPrefixFiltration Θ 𝓧 Ω₁ n
    rw [MeasurableSpace.prod, MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup,
      MeasurableSpace.comap_iSup]
    refine sup_le (iSup_le fun k ↦ ?_) ?_
    · rw [MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
      have hcomp : (fun x : ℕ → 𝓧 ↦ x k) ∘ Prod.fst ∘ Prod.snd =
          (fun q : (Fin (k + 1) → 𝓧) × Ω₁ ↦ q.1 ⟨k, Nat.lt_succ_self k⟩) ∘
            (fun p : Θ × (ℕ → 𝓧) × Ω₁ ↦ ((fun i : Fin (k + 1) ↦ p.2.1 i), p.2.2)) := rfl
      have hmeas : Measurable
          (fun q : (Fin (k + 1) → 𝓧) × Ω₁ ↦ q.1 ⟨k, Nat.lt_succ_self k⟩) := by fun_prop
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact (MeasurableSpace.comap_mono hmeas.comap_le).trans
        (le_iSup (augPrefixFiltration Θ 𝓧 Ω₁) (k + 1))
    · rw [MeasurableSpace.comap_comp]
      have hcomp : Prod.snd ∘ Prod.snd =
          (Prod.snd : (Fin 0 → 𝓧) × Ω₁ → Ω₁) ∘
            (fun p : Θ × (ℕ → 𝓧) × Ω₁ ↦ ((fun i : Fin 0 ↦ p.2.1 i), p.2.2)) := rfl
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact (MeasurableSpace.comap_mono measurable_snd.comap_le).trans
        (le_iSup (augPrefixFiltration Θ 𝓧 Ω₁) 0)

private lemma aestronglyMeasurable_iSup_augPrefixFiltration {Θ 𝓧 Ω₁ : Type*}
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ]
    [MeasurableSpace 𝓧] [MeasurableSpace.CountablyGenerated 𝓧] [MeasurableSpace Ω₁]
    {R : Kernel Θ 𝓧} [IsMarkovKernel R] (hR : Function.Injective R)
    (K₁ : Kernel Θ Ω₁) [IsMarkovKernel K₁] (Q : Measure Θ) [IsProbabilityMeasure Q]
    {Y : Θ × Ω₁ → ℝ} (hY_meas : Measurable Y) :
    AEStronglyMeasurable[⨆ n, augPrefixFiltration Θ 𝓧 Ω₁ n]
      (fun p : Θ × (ℕ → 𝓧) × Ω₁ ↦ Y (p.1, p.2.2)) (Q ⊗ₘ (Kernel.iidSample R ×ₖ K₁)) := by
  rcases exists_measurable_tail_estimator_ae_eq hR with ⟨thetaHat, hthetaHat_meas, hthetaHat⟩
  have hmeas_eq : MeasurableSet {p : Θ × (ℕ → 𝓧) × Ω₁ | p.1 = thetaHat p.2.1} :=
    measurableSet_eq_fun measurable_fst (hthetaHat_meas.comp (measurable_fst.comp measurable_snd))
  have hae_id : (fun p : Θ × (ℕ → 𝓧) × Ω₁ ↦ p.1) =ᵐ[Q ⊗ₘ (Kernel.iidSample R ×ₖ K₁)]
      (fun p ↦ thetaHat p.2.1) := by
    rw [Filter.EventuallyEq, Measure.ae_compProd_iff hmeas_eq]
    refine ae_of_all Q fun θ ↦ ?_
    rw [Kernel.prod_apply]
    have hmp : MeasurePreserving Prod.fst ((Kernel.iidSample R θ).prod (K₁ θ))
        (Kernel.iidSample R θ) := ⟨measurable_fst, Measure.fst_prod⟩
    exact hmp.quasiMeasurePreserving.ae_eq_comp ((hthetaHat θ).mono fun x' hx' ↦ hx'.symm)
  have hae_Y : (fun p : Θ × (ℕ → 𝓧) × Ω₁ ↦ Y (p.1, p.2.2)) =ᵐ[
      Q ⊗ₘ (Kernel.iidSample R ×ₖ K₁)] (fun p ↦ Y (thetaHat p.2.1, p.2.2)) :=
    hae_id.mono fun p hp ↦ congrArg (fun θ ↦ Y (θ, p.2.2)) hp
  have hsm : StronglyMeasurable[⨆ n, augPrefixFiltration Θ 𝓧 Ω₁ n]
      (fun p : Θ × (ℕ → 𝓧) × Ω₁ ↦ Y (thetaHat p.2.1, p.2.2)) := by
    rw [iSup_augPrefixFiltration_eq_comap_snd]
    have hmeas_q : Measurable (fun q : (ℕ → 𝓧) × Ω₁ ↦ Y (thetaHat q.1, q.2)) :=
      hY_meas.comp ((hthetaHat_meas.comp measurable_fst).prodMk measurable_snd)
    exact (hmeas_q.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  exact hsm.aestronglyMeasurable.congr hae_Y.symm

/-- Augmented-filtration predictive consistency (almost-sure convergence): for any Markov kernel
$K_1 : \Theta \rightsquigarrow \Omega_1$ and any jointly measurable observable
$Y : \Theta \times \Omega_1 \to \mathbb{R}$ integrable under
$Q \otimes (\mathrm{iidSample}(R) \times_k K_1)$, the conditional expectation given
$(x'_0, \dots, x'_{n-1}, x_1)$ converges almost surely to $Y(\theta, x_1)$. -/
theorem tendsto_ae_condExp_iidSample_prod {Θ 𝓧 Ω₁ : Type*} [MeasurableSpace Θ]
    [StandardBorelSpace Θ] [Nonempty Θ] [MeasurableSpace 𝓧]
    [MeasurableSpace.CountablyGenerated 𝓧] [MeasurableSpace Ω₁]
    {R : Kernel Θ 𝓧} [IsMarkovKernel R] (hR : Function.Injective R)
    (K₁ : Kernel Θ Ω₁) [IsMarkovKernel K₁] (Q : Measure Θ) [IsProbabilityMeasure Q]
    {Y : Θ × Ω₁ → ℝ} (hY_meas : Measurable Y)
    (hY_int : Integrable (fun p : Θ × (ℕ → 𝓧) × Ω₁ ↦ Y (p.1, p.2.2))
      (Q ⊗ₘ (Kernel.iidSample R ×ₖ K₁))) :
    ∀ᵐ p ∂(Q ⊗ₘ (Kernel.iidSample R ×ₖ K₁)),
      Tendsto (fun n ↦ (Q ⊗ₘ (Kernel.iidSample R ×ₖ K₁))[
        fun p' ↦ Y (p'.1, p'.2.2) | augPrefixFiltration Θ 𝓧 Ω₁ n] p)
        atTop (𝓝 (Y (p.1, p.2.2))) :=
  tendsto_ae_condExp_of_aestronglyMeasurable_iSup (augPrefixFiltration Θ 𝓧 Ω₁) hY_int
    (aestronglyMeasurable_iSup_augPrefixFiltration hR K₁ Q hY_meas)

/-- Augmented-filtration predictive consistency ($L^1$ convergence): for any Markov kernel
$K_1 : \Theta \rightsquigarrow \Omega_1$ and any jointly measurable observable
$Y : \Theta \times \Omega_1 \to \mathbb{R}$ integrable under
$Q \otimes (\mathrm{iidSample}(R) \times_k K_1)$, the conditional expectation given
$(x'_0, \dots, x'_{n-1}, x_1)$ converges to $Y(\theta, x_1)$ in
$L^1(Q \otimes (\mathrm{iidSample}(R) \times_k K_1))$. -/
theorem tendsto_eLpNorm_one_condExp_iidSample_prod {Θ 𝓧 Ω₁ : Type*} [MeasurableSpace Θ]
    [StandardBorelSpace Θ] [Nonempty Θ] [MeasurableSpace 𝓧]
    [MeasurableSpace.CountablyGenerated 𝓧] [MeasurableSpace Ω₁]
    {R : Kernel Θ 𝓧} [IsMarkovKernel R] (hR : Function.Injective R)
    (K₁ : Kernel Θ Ω₁) [IsMarkovKernel K₁] (Q : Measure Θ) [IsProbabilityMeasure Q]
    {Y : Θ × Ω₁ → ℝ} (hY_meas : Measurable Y)
    (hY_int : Integrable (fun p : Θ × (ℕ → 𝓧) × Ω₁ ↦ Y (p.1, p.2.2))
      (Q ⊗ₘ (Kernel.iidSample R ×ₖ K₁))) :
    Tendsto (fun n ↦ eLpNorm ((Q ⊗ₘ (Kernel.iidSample R ×ₖ K₁))[
      fun p ↦ Y (p.1, p.2.2) | augPrefixFiltration Θ 𝓧 Ω₁ n] -
      fun p ↦ Y (p.1, p.2.2)) 1 (Q ⊗ₘ (Kernel.iidSample R ×ₖ K₁))) atTop (𝓝 0) :=
  tendsto_eLpNorm_one_condExp_of_aestronglyMeasurable_iSup (augPrefixFiltration Θ 𝓧 Ω₁) hY_int
    (aestronglyMeasurable_iSup_augPrefixFiltration hR K₁ Q hY_meas)

/-- Augmented-filtration predictive consistency ($L^2$ convergence): for any Markov kernel
$K_1 : \Theta \rightsquigarrow \Omega_1$ and any jointly measurable observable
$Y : \Theta \times \Omega_1 \to \mathbb{R}$ in
$\mathcal{L}^2(Q \otimes (\mathrm{iidSample}(R) \times_k K_1))$, the conditional expectation
given $(x'_0, \dots, x'_{n-1}, x_1)$ converges to $Y(\theta, x_1)$ in
$L^2(Q \otimes (\mathrm{iidSample}(R) \times_k K_1))$. -/
theorem tendsto_eLpNorm_two_condExp_iidSample_prod {Θ 𝓧 Ω₁ : Type*} [MeasurableSpace Θ]
    [StandardBorelSpace Θ] [Nonempty Θ] [MeasurableSpace 𝓧]
    [MeasurableSpace.CountablyGenerated 𝓧] [MeasurableSpace Ω₁]
    {R : Kernel Θ 𝓧} [IsMarkovKernel R] (hR : Function.Injective R)
    (K₁ : Kernel Θ Ω₁) [IsMarkovKernel K₁] (Q : Measure Θ) [IsProbabilityMeasure Q]
    {Y : Θ × Ω₁ → ℝ} (hY_meas : Measurable Y)
    (hY_memLp : MemLp (fun p : Θ × (ℕ → 𝓧) × Ω₁ ↦ Y (p.1, p.2.2)) 2
      (Q ⊗ₘ (Kernel.iidSample R ×ₖ K₁))) :
    Tendsto (fun n ↦ eLpNorm ((Q ⊗ₘ (Kernel.iidSample R ×ₖ K₁))[
      fun p ↦ Y (p.1, p.2.2) | augPrefixFiltration Θ 𝓧 Ω₁ n] -
      fun p ↦ Y (p.1, p.2.2)) 2 (Q ⊗ₘ (Kernel.iidSample R ×ₖ K₁))) atTop (𝓝 0) :=
  tendsto_eLpNorm_two_condExp_of_aestronglyMeasurable_iSup (augPrefixFiltration Θ 𝓧 Ω₁) hY_memLp
    (aestronglyMeasurable_iSup_augPrefixFiltration hR K₁ Q hY_meas)

/-! ### Positive witness and sharpness counterexample -/

/-- The Bernoulli observation Markov kernel on $\Theta = (0, 1)$ sending $\theta \in (0, 1)$ to
$\mathrm{Ber}(\mathrm{true}, \mathrm{false}, \theta)$ on $\mathrm{Bool}$. -/
@[expose]
noncomputable def bernoulliProbKernel : Kernel (Set.Ioo (0 : ℝ) 1) Bool where
  toFun θ := bernoulliMeasure true false ⟨θ.val, θ.property.1.le, θ.property.2.le⟩
  measurable' := _root_.Measurable.bernoulliMeasure measurable_const measurable_const
    measurable_subtypeVal.subtype_mk

/-- Definitional unfolding of `ProbabilityTheory.bernoulliProbKernel`. -/
lemma bernoulliProbKernel_def :
    bernoulliProbKernel =
      ⟨fun θ : Set.Ioo (0 : ℝ) 1 ↦
          bernoulliMeasure true false ⟨θ.val, θ.property.1.le, θ.property.2.le⟩,
        bernoulliProbKernel.measurable⟩ := rfl

/-- Evaluation of `ProbabilityTheory.bernoulliProbKernel` at parameter $\theta \in (0, 1)$. -/
@[simp, grind =]
theorem bernoulliProbKernel_apply (θ : Set.Ioo (0 : ℝ) 1) :
    bernoulliProbKernel θ =
      bernoulliMeasure true false ⟨θ.val, θ.property.1.le, θ.property.2.le⟩ := rfl

instance instIsMarkovKernelBernoulliProbKernel : IsMarkovKernel bernoulliProbKernel :=
  ⟨fun θ ↦ by rw [bernoulliProbKernel_apply]; infer_instance⟩

/-- The Bernoulli observation kernel on $(0, 1)$ is injective. -/
theorem bernoulliProbKernel_injective : Function.Injective bernoulliProbKernel := by
  intro θ₁ θ₂ h
  have htrue : bernoulliProbKernel θ₁ {true} = bernoulliProbKernel θ₂ {true} :=
    congrArg (fun μ : Measure Bool ↦ μ {true}) h
  rw [bernoulliProbKernel_apply, bernoulliProbKernel_apply,
    bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _) rfl (by simp),
    bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _) rfl (by simp)] at htrue
  have hnn : (⟨θ₁.val, θ₁.property.1.le⟩ : ℝ≥0) = ⟨θ₂.val, θ₂.property.1.le⟩ :=
    ENNReal.coe_inj.1 htrue
  exact Subtype.ext (congrArg NNReal.toReal hnn)

/-- The uniform Lebesgue probability measure restricted to the open unit interval
$\Theta = (0, 1)$. -/
@[expose]
noncomputable def uniformUnitIooMeasure : Measure (Set.Ioo (0 : ℝ) 1) :=
  (volume.restrict (Set.Ioo (0 : ℝ) 1)).comap Subtype.val

/-- Definitional unfolding of `ProbabilityTheory.uniformUnitIooMeasure`. -/
lemma uniformUnitIooMeasure_def :
    uniformUnitIooMeasure = (volume.restrict (Set.Ioo (0 : ℝ) 1)).comap Subtype.val := rfl

instance instIsProbabilityMeasureUniformUnitIooMeasure :
    IsProbabilityMeasure uniformUnitIooMeasure := by
  refine ⟨?_⟩
  rw [uniformUnitIooMeasure_def, (MeasurableEmbedding.subtypeVal measurableSet_Ioo).comap_apply,
    Set.image_univ, Subtype.range_coe, Measure.restrict_apply_self, Real.volume_Ioo, sub_zero,
    ENNReal.ofReal_one]

/-- Positive witness of Doob's posterior consistency for Bernoulli coin-flipping on
$\Theta = (0, 1)$: for any probability prior $Q$ on $(0, 1)$, the posterior mean
$\int_{(0,1)} \theta'\,\mathrm{d}((R^{\otimes n})^\dagger Q)(x'_0, \dots, x'_{n-1})(\theta')$
converges almost surely to $\theta$, and the conditional expectation converges in $L^2$. -/
theorem bernoulli_doob_posterior_consistency (Q : Measure (Set.Ioo (0 : ℝ) 1))
    [IsProbabilityMeasure Q] :
    (∀ᵐ (θ : Set.Ioo (0 : ℝ) 1) ∂Q, ∀ᵐ x' ∂(Kernel.iidSample bernoulliProbKernel θ),
      Tendsto (fun n ↦ ∫ θ', (θ' : ℝ) ∂((@posterior (Set.Ioo (0 : ℝ) 1) (Fin n → Bool) _ _
        measurableSet_Ioo.standardBorel ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
        (Kernel.finSample bernoulliProbKernel n) Q _ _) (fun i : Fin n ↦ x' i)))
        atTop (𝓝 (θ : ℝ))) ∧
    Tendsto (fun n ↦ eLpNorm
      ((Q ⊗ₘ Kernel.iidSample bernoulliProbKernel)[
        fun p ↦ (p.1 : ℝ) | prodSamplePrefixFiltration (Set.Ioo (0 : ℝ) 1) Bool n] -
        fun p ↦ (p.1 : ℝ)) 2 (Q ⊗ₘ Kernel.iidSample bernoulliProbKernel)) atTop (𝓝 0) := by
  have hmemLp : MemLp (fun θ : Set.Ioo (0 : ℝ) 1 ↦ (θ : ℝ)) 2 Q := by
    refine MemLp.of_bound measurable_subtypeVal.aestronglyMeasurable 1 (ae_of_all _ fun θ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos θ.property.1]
    exact θ.property.2.le
  refine ⟨@tendsto_ae_posterior_integral (Set.Ioo (0 : ℝ) 1) Bool _ measurableSet_Ioo.standardBorel
      ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩ _ _ bernoulliProbKernel _
      bernoulliProbKernel_injective Q _ _ (hmemLp.integrable one_le_two),
    @tendsto_eLpNorm_two_condExp_iidSample (Set.Ioo (0 : ℝ) 1) Bool _
      measurableSet_Ioo.standardBorel ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩ _ _
      bernoulliProbKernel _ bernoulliProbKernel_injective Q _ _ hmemLp⟩

/-- Specialization of `ProbabilityTheory.bernoulli_doob_posterior_consistency` to the uniform prior
on $\Theta = (0, 1)$. -/
theorem bernoulli_uniform_doob_posterior_consistency :
    ∀ᵐ (θ : Set.Ioo (0 : ℝ) 1) ∂uniformUnitIooMeasure,
      ∀ᵐ x' ∂(Kernel.iidSample bernoulliProbKernel θ),
      Tendsto (fun n ↦ ∫ θ', (θ' : ℝ) ∂((@posterior (Set.Ioo (0 : ℝ) 1) (Fin n → Bool) _ _
        measurableSet_Ioo.standardBorel ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
        (Kernel.finSample bernoulliProbKernel n) uniformUnitIooMeasure _ _)
          (fun i : Fin n ↦ x' i)))
        atTop (𝓝 (θ : ℝ)) :=
  (bernoulli_doob_posterior_consistency uniformUnitIooMeasure).1

/-- Negative sharpness counterexample showing that injectivity of the observation kernel $R$ is
essential in Doob's posterior consistency theorem: on $\Theta = \mathrm{Bool}$ and
$\mathcal{X} = \mathrm{Bool}$ with constant kernel $R(\theta) = \mathrm{Ber}(1/2)$ and uniform
prior $Q = \mathrm{Ber}(1/2)$, $R$ is not injective and the posterior expectation of
$f(b) = \mathbf{1}_{b = \mathrm{true}}$ is identically $1/2 \ne f(\theta)$ for all $n$. -/
theorem exists_not_doobConsistency_of_not_injective :
    ∃ (R : Kernel Bool Bool) (_ : IsMarkovKernel R) (Q : Measure Bool)
      (_ : IsProbabilityMeasure Q) (f : Bool → ℝ),
      ¬ Function.Injective R ∧
      (∀ x' : ℕ → Bool, ∀ n : ℕ,
        ∫ θ', f θ' ∂(((Kernel.finSample R n)†Q) (fun i : Fin n ↦ x' i)) = 1 / 2) ∧
      (∀ θ : Bool, (1 / 2 : ℝ) ≠ f θ) ∧
      (∀ θ : Bool, ¬ ∀ᵐ x' ∂(Kernel.iidSample R θ),
        Tendsto (fun n ↦ ∫ θ', f θ' ∂(((Kernel.finSample R n)†Q) (fun i : Fin n ↦ x' i)))
          atTop (𝓝 (f θ))) := by
  let pHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let μHalf : Measure Bool := bernoulliMeasure true false pHalf
  let R : Kernel Bool Bool := Kernel.const Bool μHalf
  let Q : Measure Bool := μHalf
  let f : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hμHalf : ∀ b : Bool, μHalf {b} ≠ 0 := by
    intro b
    cases b
    · rw [bernoulliMeasure_apply_of_notMem_of_mem pHalf (measurableSet_singleton _)
        (by decide) rfl]
      intro h0
      have h1 : (unitInterval.toNNReal (unitInterval.symm pHalf) : ℝ) = 0 :=
        congrArg NNReal.toReal (ENNReal.coe_eq_zero.1 h0)
      simp only [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, pHalf] at h1
      norm_num at h1
    · rw [bernoulliMeasure_apply_of_mem_of_notMem pHalf (measurableSet_singleton _)
        rfl (by decide)]
      intro h0
      have h1 : (unitInterval.toNNReal pHalf : ℝ) = 0 :=
        congrArg NNReal.toReal (ENNReal.coe_eq_zero.1 h0)
      simp only [unitInterval.coe_toNNReal, pHalf] at h1
      norm_num at h1
  have hall_post : ∀ (n : ℕ) (y : Fin n → Bool), ((Kernel.finSample R n)†Q) y = Q := by
    intro n y
    let ν : Measure (Fin n → Bool) := Measure.pi (fun _ : Fin n ↦ μHalf)
    have hfin : Kernel.finSample R n = Kernel.const Bool ν := by
      ext b : 1
      rfl
    have hcomp : (Kernel.finSample R n) ∘ₘ Q = ν := by
      rw [hfin, ← Measure.snd_compProd, Measure.compProd_const, Measure.snd_prod]
    have hae_post : Kernel.const (Fin n → Bool) Q =ᵐ[ν] (Kernel.finSample R n)†Q := by
      have h : Kernel.const (Fin n → Bool) Q =ᵐ[(Kernel.finSample R n) ∘ₘ Q]
          (Kernel.finSample R n)†Q := by
        refine ae_eq_posterior_of_compProd_eq ?_
        rw [hcomp, hfin, Measure.compProd_const, Measure.compProd_const, Measure.prod_swap]
      rwa [hcomp] at h
    by_contra hne
    have hν_pos : ν {y} ≠ 0 := by
      rw [Measure.pi_singleton, Finset.prod_ne_zero_iff]
      exact fun i _ ↦ hμHalf (y i)
    exact hν_pos (measure_mono_null (fun z hz ↦ by subst hz; exact Ne.symm hne)
      (ae_iff.1 hae_post))
  have hint_half : ∀ (n : ℕ) (x' : ℕ → Bool),
      ∫ θ', f θ' ∂(((Kernel.finSample R n)†Q) (fun i : Fin n ↦ x' i)) = 1 / 2 := by
    intro n x'
    rw [hall_post n (fun i : Fin n ↦ x' i)]
    change ∫ θ', f θ' ∂(bernoulliMeasure true false pHalf) = 1 / 2
    rw [integral_bernoulliMeasure]
    simp only [f, pHalf, ↓reduceIte, smul_eq_mul, mul_one]
    norm_num
  refine ⟨R, inferInstance, Q, inferInstance, f, ?_, fun x' n ↦ hint_half n x', ?_, ?_⟩
  · intro hinj
    have h : R true = R false := rfl
    exact absurd (hinj h) (by decide)
  · intro θ
    cases θ <;> simp [f]
  · intro θ htend
    have hconst : ∀ᵐ x' ∂(Kernel.iidSample R θ),
        ∀ n : ℕ, ∫ θ', f θ' ∂(((Kernel.finSample R n)†Q) (fun i : Fin n ↦ x' i)) = 1 / 2 :=
      ae_of_all _ fun x' n ↦ hint_half n x'
    rcases (htend.and hconst).exists with ⟨x', hx'_tend, hx'_eq⟩
    have htend_half : Tendsto (fun _ : ℕ ↦ (1 / 2 : ℝ)) atTop (𝓝 (f θ)) :=
      hx'_tend.congr hx'_eq
    rw [tendsto_const_nhds_iff] at htend_half
    cases θ <;> simp [f] at htend_half

end ProbabilityTheory
