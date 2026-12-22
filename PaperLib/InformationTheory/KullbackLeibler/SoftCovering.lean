module

public import PaperLib.InformationTheory.KullbackLeibler.MixtureCovering
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Probability.Kernel.Composition.MeasureComp

import PaperLib.Probability.Independence.KolmogorovWeakLaw
import PaperLib.Probability.StatisticalMechanics.DobrushinRetraction
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Probability.ProductMeasure
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Memoryless Soft Covering Lemma and General-Alphabet Random-Coding Decoding

This module develops finite memoryless product Markov kernels, a weak law of large numbers on
`Measure.pi`, Cuff's (2013) memoryless soft covering lemma (Corollary VII.4) for general
measurable spaces, and general-alphabet random-coding channel decoding via information-density
thresholding, all strictly under standard Lean axioms.

## Main declarations

* `InformationTheory.productKernel`: `n`-fold memoryless product Markov kernels
  `x ↦ Measure.pi fun t ↦ κ (x t)`, with `productKernel_def`, `productKernel_apply`,
  `productKernel_apply_pi`, and composition-product identities `comp_productKernel_pi`,
  `map_productKernel_compProd_pi`, `map_symm_compProd_productKernel_pi`.
* `InformationTheory.tendsto_measureReal_average_pi_of_integrable`: WLLN on `Measure.pi`.
* `InformationTheory.soft_covering_pi`: convergence in expectation to `0` of `probTvDist` between
  a random-codebook `uniformMixture` of `productKernel κ n (c m)` and `(κ ∘ₘ μ)^⊗n`.
* `InformationTheory.exists_random_coding_decoder_tendsto` and
  `InformationTheory.random_coding_singleton_error_zero`: general-alphabet random-coding channel
  decoding below capacity and exact zero error for singleton codebooks (`M n = 1`).
* `InformationTheory.softCovering_id_bool_witness`,
  `InformationTheory.randomCoding_id_bool_witness`,
  `InformationTheory.randomCoding_const_bool_witness`: non-vacuity witnesses on `Bool`.

## References

* Yassine Hamdi, Deniz Gündüz, *The Rate-Distortion-Perception Trade-off with Side Information*,
  arXiv:2305.13116 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace InformationTheory

/-! ### 1. Finite Product Markov Kernels -/

section ProductKernel

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The `n`-fold memoryless product kernel sending `x : Fin n → α` to the finite product
measure `Measure.pi fun t ↦ κ (x t)` whenever every fiber `κ a` is a finite measure (and `0`
otherwise). -/
noncomputable def productKernel (κ : Kernel α β) (n : ℕ) :
    Kernel (Fin n → α) (Fin n → β) := by
  classical
  exact if h : ∀ a, IsFiniteMeasure (κ a) then
    { toFun := fun x ↦ Measure.pi fun t ↦ κ (x t)
      measurable' := by
        have : ∀ a, IsFiniteMeasure (κ a) := h
        refine Measurable.measure_of_isPiSystem
          (S := Set.pi Set.univ '' Set.pi Set.univ fun _ : Fin n ↦
            {s : Set β | MeasurableSet s})
          generateFrom_pi.symm isPiSystem_pi ?_ ?_
        · rintro _ ⟨s, hs, rfl⟩
          simp_rw [Measure.pi_pi]
          exact Finset.measurable_prod Finset.univ fun t _ ↦
            (κ.measurable_coe (hs t (mem_univ t))).comp (measurable_pi_apply t)
        · simp_rw [Measure.pi_univ]
          exact Finset.measurable_prod Finset.univ fun t _ ↦
            (κ.measurable_coe .univ).comp (measurable_pi_apply t) }
  else 0

/-- Definitional unfolding of `productKernel` as a measure-valued map when every fiber `κ a` is
a finite measure. -/
theorem productKernel_def (κ : Kernel α β) [hκ : ∀ a, IsFiniteMeasure (κ a)] (n : ℕ) :
    ⇑(productKernel κ n) = fun x ↦ Measure.pi fun t ↦ κ (x t) := by
  classical
  ext1 x; rw [productKernel]; split_ifs; rfl

/-- Evaluation of `productKernel κ n` at `x : Fin n → α` as a finite product measure. -/
@[simp, grind =]
theorem productKernel_apply (κ : Kernel α β) [∀ a, IsFiniteMeasure (κ a)] (n : ℕ)
    (x : Fin n → α) :
    productKernel κ n x = Measure.pi fun t ↦ κ (x t) := by
  rw [productKernel_def]

/-- Evaluation of `productKernel κ n x` on a measurable rectangle `Set.univ.pi s`. -/
theorem productKernel_apply_pi (κ : Kernel α β) [∀ a, IsFiniteMeasure (κ a)] (n : ℕ)
    (x : Fin n → α) (s : Fin n → Set β) :
    productKernel κ n x (Set.univ.pi s) = ∏ t : Fin n, κ (x t) (s t) := by
  rw [productKernel_apply, Measure.pi_pi]

instance instIsFiniteKernelProductKernel (κ : Kernel α β) [IsFiniteKernel κ] (n : ℕ) :
    IsFiniteKernel (productKernel κ n) := by
  refine ⟨κ.bound ^ n, ENNReal.pow_lt_top κ.bound_lt_top, fun x ↦ ?_⟩
  calc productKernel κ n x Set.univ
      = ∏ t : Fin n, κ (x t) Set.univ := by rw [productKernel_apply, Measure.pi_univ]
    _ ≤ ∏ _t : Fin n, κ.bound := by gcongr with t; exact κ.measure_le_bound (x t) Set.univ
    _ = κ.bound ^ n := by simp

instance instIsMarkovKernelProductKernel (κ : Kernel α β) [IsMarkovKernel κ] (n : ℕ) :
    IsMarkovKernel (productKernel κ n) :=
  ⟨fun x ↦ by rw [productKernel_apply]; infer_instance⟩

/-- Pushing an `n`-fold i.i.d. measure `Measure.pi fun _ ↦ μ` forward through `productKernel κ n`
yields the `n`-fold i.i.d. pushforward `Measure.pi fun _ ↦ κ ∘ₘ μ`. -/
theorem comp_productKernel_pi (μ : Measure α) [IsFiniteMeasure μ]
    (κ : Kernel α β) [IsFiniteKernel κ] (n : ℕ) :
    productKernel κ n ∘ₘ (Measure.pi fun _ : Fin n ↦ μ) =
      Measure.pi fun _ : Fin n ↦ κ ∘ₘ μ := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.bind_apply (.univ_pi hs) (productKernel κ n).aemeasurable]
  simp_rw [productKernel_apply_pi]
  rw [TauCeti.lintegral_fintype_prod_eq_prod _ fun t ↦ κ.measurable_coe (hs t)]
  exact Finset.prod_congr rfl fun t _ ↦ (Measure.bind_apply (hs t) κ.aemeasurable).symm

/-- Pushing the `n`-fold product of `μ ⊗ₘ κ` forward along the canonical coordinate-pairing
equivalence `(Fin n → α × β) ≃ᵐ (Fin n → α) × (Fin n → β)` yields
`(Measure.pi fun _ ↦ μ) ⊗ₘ productKernel κ n`. -/
theorem map_productKernel_compProd_pi (μ : Measure α) [IsFiniteMeasure μ]
    (κ : Kernel α β) [IsFiniteKernel κ] (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ μ ⊗ₘ κ).map
        (MeasurableEquiv.arrowProdEquivProdArrow α β (Fin n)) =
      (Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ productKernel κ n := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow α β (Fin n)
  let C := Set.image2 (· ×ˢ ·) {s : Set α | MeasurableSet s} {t : Set β | MeasurableSet t}
  have hfin : (μ ⊗ₘ κ).FiniteSpanningSetsIn C :=
    ⟨fun _ ↦ Set.univ, fun _ ↦ ⟨Set.univ, .univ, Set.univ, .univ, univ_prod_univ⟩,
      fun _ ↦ measure_lt_top _ _, iUnion_const Set.univ⟩
  have h_eq : Measure.pi (fun _ : Fin n ↦ μ ⊗ₘ κ) =
      (((Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ productKernel κ n).map e.symm) := by
    refine Measure.pi_eq_generateFrom (C := fun _ : Fin n ↦ C)
      (fun _ ↦ generateFrom_prod) (fun _ ↦ isPiSystem_prod) (fun _ ↦ hfin) fun R hR ↦ ?_
    choose A hA B hB hAB using fun t ↦ hR t
    have hpre : e.symm ⁻¹' (Set.univ.pi R) = (Set.univ.pi A) ×ˢ (Set.univ.pi B) := by
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, ← hAB, Set.mem_prod]
      exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, fun ⟨hx, hy⟩ i ↦ ⟨hx i, hy i⟩⟩
    rw [Measure.map_apply e.symm.measurable (.univ_pi fun t ↦ (hAB t) ▸ (hA t).prod (hB t)), hpre,
      Measure.compProd_apply_prod (.univ_pi hA) (.univ_pi hB)]
    simp_rw [productKernel_apply_pi]
    rw [Measure.restrict_pi_pi,
      TauCeti.lintegral_fintype_prod_eq_prod _ fun t ↦ κ.measurable_coe (hB t)]
    exact Finset.prod_congr rfl fun t _ ↦ by
      rw [← hAB t, Measure.compProd_apply_prod (hA t) (hB t)]
  rw [h_eq, Measure.map_map e.measurable e.symm.measurable]; simp [e]

/-- Inverse-equivalence form of `map_productKernel_compProd_pi`: pushing
`(Measure.pi fun _ ↦ μ) ⊗ₘ productKernel κ n` forward along
`(MeasurableEquiv.arrowProdEquivProdArrow α β (Fin n)).symm` recovers
`Measure.pi fun _ : Fin n ↦ μ ⊗ₘ κ`. -/
theorem map_symm_compProd_productKernel_pi (μ : Measure α) [IsFiniteMeasure μ]
    (κ : Kernel α β) [IsFiniteKernel κ] (n : ℕ) :
    ((Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ productKernel κ n).map
        (MeasurableEquiv.arrowProdEquivProdArrow α β (Fin n)).symm =
      Measure.pi fun _ : Fin n ↦ μ ⊗ₘ κ := by
  rw [← map_productKernel_compProd_pi μ κ n,
    Measure.map_map (MeasurableEquiv.arrowProdEquivProdArrow α β (Fin n)).symm.measurable
      (MeasurableEquiv.arrowProdEquivProdArrow α β (Fin n)).measurable]
  simp

end ProductKernel

/-! ### 2. Weak Law of Large Numbers on `Measure.pi` -/

section WeakLawPi

private lemma map_restrict_fin_infinitePi {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ μ).map (fun ω (t : Fin n) ↦ ω t) =
      Measure.pi fun _ : Fin n ↦ μ := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  classical
  have hpre : (fun (ω : ℕ → α) (t : Fin n) ↦ ω t) ⁻¹' (Set.univ.pi s) =
      (Finset.range n : Set ℕ).pi (fun k ↦ if hk : k < n then s ⟨k, hk⟩ else Set.univ) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Finset.mem_coe,
      Finset.mem_range]
    refine ⟨fun h k hk ↦ ?_, fun h t ↦ ?_⟩
    · split_ifs; exact h ⟨k, hk⟩
    · have ht := h t.val t.isLt
      split_ifs at ht with htn <;> [exact ht; exact absurd t.isLt htn]
  have hm : Measurable (fun (ω : ℕ → α) (t : Fin n) ↦ ω t) :=
    measurable_pi_iff.mpr fun t ↦ measurable_pi_apply t.val
  rw [Measure.map_apply hm (.univ_pi hs), hpre, Measure.infinitePi_pi]
  · calc ∏ k ∈ Finset.range n, μ (if hk : k < n then s ⟨k, hk⟩ else Set.univ)
        = ∏ k ∈ Finset.range n, (if hk : k < n then μ (s ⟨k, hk⟩) else 1) :=
            Finset.prod_congr rfl fun k _ ↦ by split_ifs <;> simp
      _ = ∏ t : Fin n, (if hk : (t : ℕ) < n then μ (s ⟨t, hk⟩) else 1) :=
            (Fin.prod_univ_eq_prod_range
              (fun k ↦ if hk : k < n then μ (s ⟨k, hk⟩) else 1) n).symm
      _ = ∏ t : Fin n, μ (s t) := Finset.prod_congr rfl fun t _ ↦ by
            split_ifs with htn <;> [rfl; exact absurd t.isLt htn]
  · intro k hk; simp only [Finset.mem_range] at hk; split_ifs; exact hs ⟨k, hk⟩

/-- **Khinchin's Weak Law of Large Numbers on finite product measures**: if `f : α → ℝ` is
integrable against a probability measure `μ`, then the empirical averages on
`Measure.pi fun _ : Fin n ↦ μ` converge in probability to `∫ y, f y ∂μ`. -/
theorem tendsto_measureReal_average_pi_of_integrable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
        (Measure.pi fun _ : Fin n ↦ μ).real
          {x | ε < |(∑ t : Fin n, f (x t)) / n - ∫ y, f y ∂μ|})
      atTop (𝓝 0) := by
  let g : α → ℝ := hf.aestronglyMeasurable.mk f
  have hg_meas : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfg : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
  have hae_set : ∀ n : ℕ,
      (Measure.pi fun _ : Fin n ↦ μ).real
          {x | ε < |(∑ t : Fin n, f (x t)) / n - ∫ y, f y ∂μ|} =
        (Measure.pi fun _ : Fin n ↦ μ).real
          {x | ε < |(∑ t : Fin n, g (x t)) / n - ∫ y, g y ∂μ|} := fun n ↦ by
    have hae_coords : ∀ᵐ x : Fin n → α ∂(Measure.pi fun _ : Fin n ↦ μ),
        ∀ t : Fin n, f (x t) = g (x t) := eventually_all.mpr fun t ↦
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n ↦ μ)).eventually hfg
    refine measureReal_congr (Eventually.mono hae_coords fun x hx ↦ ?_)
    simp [Finset.sum_congr rfl fun t _ ↦ hx t, integral_congr_ae hfg]
  simp_rw [hae_set]
  let P : Measure (ℕ → α) := Measure.infinitePi fun _ : ℕ ↦ μ
  let X : ℕ → (ℕ → α) → ℝ := fun k ω ↦ g (ω k)
  have hident : ∀ k, IdentDistrib (X k) (X 0) P P := fun k ↦
    ⟨(hg_meas.comp (measurable_pi_apply k)).aemeasurable,
     (hg_meas.comp (measurable_pi_apply 0)).aemeasurable, by
      change P.map (g ∘ fun ω ↦ ω k) = P.map (g ∘ fun ω ↦ ω 0)
      rw [← Measure.map_map hg_meas (measurable_pi_apply k),
        ← Measure.map_map hg_meas (measurable_pi_apply 0),
        Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]⟩
  have hmp0 : MeasurePreserving (fun ω : ℕ → α ↦ ω 0) P μ :=
    ⟨measurable_pi_apply 0, Measure.infinitePi_map_eval _ 0⟩
  have hX0_mean : ∫ ω, X 0 ω ∂P = ∫ y, g y ∂μ := by
    change ∫ ω, g (ω 0) ∂P = ∫ y, g y ∂μ
    rw [← hmp0.map_eq, integral_map (measurable_pi_apply 0).aemeasurable
      hg_meas.aestronglyMeasurable]
  have hwlln := ProbabilityTheory.tendsto_average_in_prob_of_integrable
    (fun i j hij ↦ (iIndepFun_infinitePi (X := fun _ : ℕ ↦ g) fun _ ↦ hg_meas).indepFun hij)
    hident (hmp0.integrable_comp_of_integrable (hf.congr hfg)) ε hε
  rw [hX0_mean] at hwlln
  refine hwlln.congr fun n ↦ ?_
  have hS_meas : MeasurableSet
      {x : Fin n → α | ε < |(∑ t : Fin n, g (x t)) / n - ∫ y, g y ∂μ|} :=
    measurableSet_lt measurable_const <| continuous_abs.measurable.comp <|
      ((Finset.measurable_sum Finset.univ fun t _ ↦
        hg_meas.comp (measurable_pi_apply t)).div_const _).sub_const _
  rw [← map_restrict_fin_infinitePi μ n]
  rw [measureReal_def, measureReal_def,
    Measure.map_apply (measurable_pi_iff.mpr fun t ↦ measurable_pi_apply t.val) hS_meas]
  congr 2; ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ g (ω k)) n]

end WeakLawPi

/-! ### 3. General-Alphabet Memoryless Soft Covering Lemma -/

section SoftCovering

private lemma integrable_nonneg_le_const {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {g : Ω → ℝ} (hg : Measurable g)
    (B : ℝ) (h0 : ∀ ω, 0 ≤ g ω) (hB : ∀ ω, g ω ≤ B) : Integrable g P :=
  Integrable.of_bound hg.aestronglyMeasurable B (.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 ω)]; exact hB ω)

private lemma kernel_rnDeriv_density_props {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    (μ : Measure α) [IsProbabilityMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ]
    (hfin : mutualInfo (μ ⊗ₘ κ) ≠ ∞) :
    let ν := κ ∘ₘ μ
    let f : α → β → ℝ := fun a b ↦ (κ.rnDeriv (Kernel.const α ν) a b).toReal
    Measurable (Function.uncurry f) ∧ (∀ a b, 0 ≤ f a b) ∧
    (∀ᵐ a ∂μ, ν.withDensity (fun b ↦ ENNReal.ofReal (f a b)) = κ a) ∧
    (∀ᵐ p ∂(μ ⊗ₘ κ), 0 < f p.1 p.2) ∧
    Integrable (fun p : α × β ↦ Real.log (f p.1 p.2)) (μ ⊗ₘ κ) ∧
    ∫ p : α × β, Real.log (f p.1 p.2) ∂(μ ⊗ₘ κ) = (mutualInfo (μ ⊗ₘ κ)).toReal := by
  intro ν f
  have hρ_fst : (μ ⊗ₘ κ).fst = μ := Measure.fst_compProd μ κ
  have hρ_snd : (μ ⊗ₘ κ).snd = ν := Measure.snd_compProd μ κ
  have hπ_eq : μ.prod ν = μ ⊗ₘ Kernel.const α ν := Measure.compProd_const.symm
  obtain ⟨h_ac, h_int_llr⟩ := klDiv_ne_top_iff.mp
    (by simpa [mutualInfo_def, hρ_fst, hρ_snd] using hfin)
  have h_ae_ac : ∀ᵐ a ∂μ, κ a ≪ ν := by
    simpa [Kernel.const_apply] using (hπ_eq ▸ h_ac).kernel_of_compProd
  have h_wd : ∀ᵐ a ∂μ, ν.withDensity (fun b ↦ ENNReal.ofReal (f a b)) = κ a := by
    filter_upwards [h_ae_ac] with a ha
    have h_ne_top : ∀ᵐ b ∂ν, κ.rnDeriv (Kernel.const α ν) a b ≠ ∞ := by
      simpa [Kernel.const_apply] using Kernel.rnDeriv_ne_top κ (Kernel.const α ν) (a := a)
    have hr := Kernel.withDensity_rnDeriv_eq (κ := κ) (η := Kernel.const α ν) (a := a) ha
    rw [Kernel.withDensity_apply _ (Kernel.measurable_rnDeriv κ (Kernel.const α ν)),
      Kernel.const_apply] at hr
    rwa [withDensity_congr_ae (h_ne_top.mono fun b hb ↦ ENNReal.ofReal_toReal hb)]
  have h_rn_ae_ρ : (μ ⊗ₘ κ).rnDeriv (μ.prod ν) =ᵐ[μ ⊗ₘ κ]
      fun p : α × β ↦ κ.rnDeriv (Kernel.const α ν) p.1 p.2 :=
    h_ac.ae_eq (by rw [hπ_eq]; exact ProbabilityTheory.rnDeriv_measure_compProd_right μ κ _)
  have h_pos : ∀ᵐ p ∂(μ ⊗ₘ κ), 0 < f p.1 p.2 := by
    filter_upwards [Measure.rnDeriv_pos h_ac,
      h_ac.ae_le (Measure.rnDeriv_lt_top (μ ⊗ₘ κ) (μ.prod ν)), h_rn_ae_ρ]
      with p hp_pos hp_lt hp_eq
    rw [show f p.1 p.2 = ((μ ⊗ₘ κ).rnDeriv (μ.prod ν) p).toReal by simp [f, hp_eq]]
    exact ENNReal.toReal_pos hp_pos.ne' hp_lt.ne
  have h_log_ae : (fun p : α × β ↦ Real.log (f p.1 p.2)) =ᵐ[μ ⊗ₘ κ]
      llr (μ ⊗ₘ κ) (μ.prod ν) := h_rn_ae_ρ.mono fun p hp ↦ by dsimp only [f]; rw [llr, hp]
  have h_log_mean : ∫ p : α × β, Real.log (f p.1 p.2) ∂(μ ⊗ₘ κ) =
      (mutualInfo (μ ⊗ₘ κ)).toReal := by
    rw [integral_congr_ae h_log_ae, mutualInfo_def, hρ_fst, hρ_snd,
      toReal_klDiv_of_measure_eq h_ac (by simp)]
  exact ⟨(Kernel.measurable_rnDeriv κ (Kernel.const α ν)).ennreal_toReal,
    fun _ _ ↦ ENNReal.toReal_nonneg, h_wd, h_pos, h_int_llr.congr h_log_ae.symm, h_log_mean⟩

private noncomputable def prodDensity {α β : Type*} (f : α → β → ℝ) (n : ℕ)
    (x : Fin n → α) (y : Fin n → β) : ℝ := ∏ t : Fin n, f (x t) (y t)

private noncomputable def truncProdDensity {α β : Type*} (f : α → β → ℝ) (n : ℕ) (τ : ℝ)
    (x : Fin n → α) (y : Fin n → β) : ℝ :=
  if prodDensity f n x y ≤ τ then prodDensity f n x y else 0

private lemma measurable_prodDensity {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β → ℝ} (hf : Measurable (Function.uncurry f)) (n : ℕ) :
    Measurable fun p : (Fin n → α) × (Fin n → β) ↦ prodDensity f n p.1 p.2 :=
  Finset.measurable_prod Finset.univ fun t _ ↦ show Measurable
    (Function.uncurry f ∘ fun p : (Fin n → α) × (Fin n → β) ↦ (p.1 t, p.2 t)) from
    hf.comp (((measurable_pi_apply t).comp measurable_fst).prodMk
      ((measurable_pi_apply t).comp measurable_snd))

private lemma measurable_truncProdDensity {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β → ℝ} (hf : Measurable (Function.uncurry f)) (n : ℕ) (τ : ℝ) :
    Measurable fun p : (Fin n → α) × (Fin n → β) ↦ truncProdDensity f n τ p.1 p.2 :=
  Measurable.ite (measurableSet_le (measurable_prodDensity hf n) measurable_const)
    (measurable_prodDensity hf n) measurable_const

private lemma prodDensity_nonneg {α β : Type*} {f : α → β → ℝ} (hf_nn : ∀ a b, 0 ≤ f a b)
    (n : ℕ) (x : Fin n → α) (y : Fin n → β) : 0 ≤ prodDensity f n x y :=
  Finset.prod_nonneg fun t _ ↦ hf_nn (x t) (y t)

private lemma truncProdDensity_props {α β : Type*} {f : α → β → ℝ} (hf_nn : ∀ a b, 0 ≤ f a b)
    (n : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (x : Fin n → α) (y : Fin n → β) :
    0 ≤ truncProdDensity f n τ x y ∧ truncProdDensity f n τ x y ≤ τ ∧
      truncProdDensity f n τ x y ≤ prodDensity f n x y := by
  dsimp only [truncProdDensity]; split_ifs with h
  · exact ⟨prodDensity_nonneg hf_nn n x y, h, le_rfl⟩
  · exact ⟨le_rfl, hτ, prodDensity_nonneg hf_nn n x y⟩

private lemma avg_truncProdDensity_bounds {α β : Type*} {f : α → β → ℝ}
    (hf_nn : ∀ a b, 0 ≤ f a b) {n M : ℕ} (hM : 1 ≤ M) {τ : ℝ} (hτ : 0 ≤ τ)
    (c : Fin M → Fin n → α) (y : Fin n → β) :
    0 ≤ (M : ℝ)⁻¹ * ∑ m : Fin M, truncProdDensity f n τ (c m) y ∧
      (M : ℝ)⁻¹ * ∑ m : Fin M, truncProdDensity f n τ (c m) y ≤ τ := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hM)
  refine ⟨mul_nonneg (by positivity)
    (Finset.sum_nonneg fun m _ ↦ (truncProdDensity_props hf_nn n hτ (c m) y).1), ?_⟩
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦
    (truncProdDensity_props hf_nn n hτ (c m) y).2.1) (by positivity)).trans_eq
    (by simp [inv_mul_cancel_left₀ hM_ne])

private lemma integrable_truncProdDensity_right {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {n : ℕ} (νn : Measure (Fin n → β))
    [IsProbabilityMeasure νn] {f : α → β → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ a b, 0 ≤ f a b) {τ : ℝ} (hτ : 0 ≤ τ) (x : Fin n → α) :
    Integrable (fun y ↦ truncProdDensity f n τ x y) νn :=
  integrable_nonneg_le_const νn
    ((measurable_truncProdDensity hf_meas n τ).comp (measurable_const.prodMk measurable_id)) τ
    (fun y ↦ (truncProdDensity_props hf_nn n hτ x y).1)
    (fun y ↦ (truncProdDensity_props hf_nn n hτ x y).2.1)

private lemma integrable_truncProdDensity_left {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {n : ℕ} (μn : Measure (Fin n → α))
    [IsProbabilityMeasure μn] {f : α → β → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ a b, 0 ≤ f a b) {τ : ℝ} (hτ : 0 ≤ τ) (y : Fin n → β) :
    Integrable (fun x ↦ truncProdDensity f n τ x y) μn :=
  integrable_nonneg_le_const μn
    ((measurable_truncProdDensity hf_meas n τ).comp (measurable_id.prodMk measurable_const)) τ
    (fun x ↦ (truncProdDensity_props hf_nn n hτ x y).1)
    (fun x ↦ (truncProdDensity_props hf_nn n hτ x y).2.1)

private lemma e1_props {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {n : ℕ}
    (μn : Measure (Fin n → α)) [IsProbabilityMeasure μn]
    (νn : Measure (Fin n → β)) [IsProbabilityMeasure νn]
    {f : α → β → ℝ} (hf_meas : Measurable (Function.uncurry f)) (hf_nn : ∀ a b, 0 ≤ f a b)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    let e₁ : (Fin n → β) → ℝ := fun y ↦ ∫ x, truncProdDensity f n τ x y ∂μn
    Measurable e₁ ∧ (∀ y, 0 ≤ e₁ y) ∧ (∀ y, e₁ y ≤ τ) ∧ Integrable e₁ νn := by
  intro e₁
  have hm : Measurable e₁ :=
    (measurable_truncProdDensity hf_meas n τ).stronglyMeasurable.integral_prod_left'.measurable
  have h0 : ∀ y, 0 ≤ e₁ y := fun y ↦
    integral_nonneg fun x ↦ (truncProdDensity_props hf_nn n hτ x y).1
  have htau : ∀ y, e₁ y ≤ τ := fun y ↦
    (integral_mono (integrable_truncProdDensity_left μn hf_meas hf_nn hτ y) (integrable_const _)
      fun x ↦ (truncProdDensity_props hf_nn n hτ x y).2.1).trans_eq (by simp)
  exact ⟨hm, h0, htau, integrable_nonneg_le_const νn hm τ h0 htau⟩

private lemma measurable_avg_truncProdDensity {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β → ℝ} (hf_meas : Measurable (Function.uncurry f)) (n M : ℕ) (τ : ℝ) :
    Measurable fun q : (Fin M → Fin n → α) × (Fin n → β) ↦
      (M : ℝ)⁻¹ * ∑ m : Fin M, truncProdDensity f n τ (q.1 m) q.2 :=
  (Finset.measurable_sum Finset.univ fun m _ ↦ (measurable_truncProdDensity hf_meas n τ).comp
    (((measurable_pi_apply m).comp measurable_fst).prodMk measurable_snd)).const_mul _

private lemma productKernel_ae_withDensity_prod {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ]
    (κ : Kernel α β) [IsMarkovKernel κ] (ν : Measure β) [IsProbabilityMeasure ν]
    (f : α → β → ℝ) (hf_meas : Measurable (Function.uncurry f)) (hf_nn : ∀ a b, 0 ≤ f a b)
    (h_wd : ∀ᵐ a ∂μ, ν.withDensity (fun b ↦ ENNReal.ofReal (f a b)) = κ a) (n : ℕ) :
    ∀ᵐ x : Fin n → α ∂(Measure.pi fun _ : Fin n ↦ μ),
      productKernel κ n x =
        (Measure.pi fun _ : Fin n ↦ ν).withDensity
          fun y ↦ ENNReal.ofReal (prodDensity f n x y) := by
  have hae : ∀ᵐ x : Fin n → α ∂(Measure.pi fun _ : Fin n ↦ μ),
      ∀ t : Fin n, ν.withDensity (fun b ↦ ENNReal.ofReal (f (x t) b)) = κ (x t) :=
    eventually_all.mpr fun t ↦ (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n ↦ μ)).eventually h_wd
  filter_upwards [hae] with x hx
  rw [productKernel_apply]
  refine Measure.pi_eq fun B hB ↦ ?_
  rw [withDensity_apply _ (.univ_pi hB), ← lintegral_indicator (.univ_pi hB)]
  have h_prod_eq : ∀ y : Fin n → β,
      (Set.univ.pi B).indicator (fun y ↦ ENNReal.ofReal (prodDensity f n x y)) y =
        ∏ t : Fin n, (B t).indicator (fun b ↦ ENNReal.ofReal (f (x t) b)) (y t) := fun y ↦ by
    by_cases hy : y ∈ Set.univ.pi B
    · rw [indicator_of_mem hy]; simp only [Set.mem_pi, Set.mem_univ, forall_true_left] at hy
      rw [prodDensity, ENNReal.ofReal_prod_of_nonneg fun t _ ↦ hf_nn (x t) (y t)]
      exact Finset.prod_congr rfl fun t _ ↦ by rw [indicator_of_mem (hy t)]
    · rw [indicator_of_notMem hy]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hy
      obtain ⟨t₀, ht₀⟩ := hy
      exact (Finset.prod_eq_zero (Finset.mem_univ t₀) (indicator_of_notMem ht₀ _)).symm
  simp_rw [h_prod_eq]
  have hf_x_meas : ∀ t : Fin n, Measurable fun b ↦ (B t).indicator
      (fun b' ↦ ENNReal.ofReal (f (x t) b')) b := fun t ↦
    ((hf_meas.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal).indicator (hB t)
  rw [TauCeti.lintegral_fintype_prod_eq_prod _ hf_x_meas]
  exact Finset.prod_congr rfl fun t _ ↦ by
    rw [lintegral_indicator (hB t), ← withDensity_apply _ (hB t), hx t]

private lemma integrable_prod_density_of_withDensity {β : Type*} [MeasurableSpace β]
    {μ ν : Measure β} [IsProbabilityMeasure μ] {g : β → ℝ} (hg_meas : Measurable g)
    (hg_nn : ∀ y, 0 ≤ g y) (h_eq : μ = ν.withDensity fun y ↦ ENNReal.ofReal (g y)) :
    Integrable g ν ∧ ∫ y, g y ∂ν = 1 := by
  have hl : ∫⁻ y, ENNReal.ofReal (g y) ∂ν = 1 := by
    simpa [withDensity_apply _ .univ] using (congrArg (fun m : Measure β ↦ m Set.univ) h_eq).symm
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hg_meas.aestronglyMeasurable
    (.of_forall hg_nn)).mp (by simp [hl]), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hg_nn) hg_meas.aestronglyMeasurable, hl,
    ENNReal.toReal_one]

private lemma uniformMixture_withDensity_eq {ι Y : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Y] (ν : Measure Y) (P : ι → Measure Y) (g : ι → Y → ℝ)
    (hg_meas : ∀ m, Measurable (g m)) (hg_nn : ∀ m y, 0 ≤ g m y)
    (hP_eq : ∀ m, P m = ν.withDensity fun y ↦ ENNReal.ofReal (g m y)) :
    uniformMixture Finset.univ P =
      ν.withDensity fun y ↦ ENNReal.ofReal ((Fintype.card ι : ℝ)⁻¹ * ∑ m : ι, g m y) := by
  ext B hB
  rw [uniformMixture_apply, withDensity_apply _ hB]
  simp_rw [hP_eq, withDensity_apply _ hB]
  rw [← lintegral_finsetSum _ fun m _ ↦ (hg_meas m).ennreal_ofReal,
    ← lintegral_const_mul _ (Finset.measurable_sum Finset.univ fun m _ ↦
      (hg_meas m).ennreal_ofReal)]
  refine setLIntegral_congr_fun hB fun y _ ↦ ?_
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  simp only [Finset.card_univ]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hcard_pos,
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun m _ ↦ hg_nn m y]

private lemma probTvDist_uniformMixture_withDensity_eq {ι Y : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (P : ι → Measure Y) [∀ m, IsProbabilityMeasure (P m)] (g : ι → Y → ℝ)
    (hg_meas : ∀ m, Measurable (g m)) (hg_nn : ∀ m y, 0 ≤ g m y)
    (hP_eq : ∀ m, P m = ν.withDensity fun y ↦ ENNReal.ofReal (g m y)) :
    let p : Y → ℝ := fun y ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ m : ι, g m y
    probTvDist (uniformMixture Finset.univ P) ν = (1 / 2 : ℝ) * ∫ y, |p y - 1| ∂ν ∧
      Integrable p ν := by
  intro p
  have hP_int := fun m ↦ integrable_prod_density_of_withDensity (hg_meas m) (hg_nn m) (hP_eq m)
  have hp_meas : Measurable p :=
    (Finset.measurable_sum Finset.univ fun m _ ↦ hg_meas m).const_mul _
  have hp_int : Integrable p ν :=
    (integrable_finsetSum Finset.univ fun m _ ↦ (hP_int m).1).const_mul _
  have hp_one : ∫ y, p y ∂ν = 1 := by
    simp only [p]; rw [integral_const_mul, integral_finsetSum Finset.univ fun m _ ↦ (hP_int m).1]
    simp_rw [(hP_int _).2]; simp [Fintype.card_pos.ne']
  have hprob := probTvDist_withDensity_eq_half_integral_abs_sub ν hp_meas measurable_const
    (fun y ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ hg_nn m y))
    (fun _ ↦ zero_le_one) hp_int (integrable_const _) hp_one (by simp)
  rw [← uniformMixture_withDensity_eq ν P g hg_meas hg_nn hP_eq,
    show ν.withDensity (fun _ ↦ ENNReal.ofReal (1 : ℝ)) = ν by simp] at hprob
  exact ⟨hprob, hp_int⟩

private lemma compProd_real_eq_pi_inter_pos {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ]
    {f : α → β → ℝ} (h_pos : ∀ᵐ p ∂(μ ⊗ₘ κ), 0 < f p.1 p.2) (n : ℕ)
    {A : Set ((Fin n → α) × (Fin n → β))} (hA : MeasurableSet A) :
    ∫ x, (productKernel κ n x).real (Prod.mk x ⁻¹' A) ∂(Measure.pi fun _ : Fin n ↦ μ) =
      (Measure.pi fun _ : Fin n ↦ μ ⊗ₘ κ).real
        ((MeasurableEquiv.arrowProdEquivProdArrow α β (Fin n) ⁻¹' A) ∩
          {z : Fin n → α × β | ∀ t : Fin n, 0 < f (z t).1 (z t).2}) := by
  let μn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ μ
  have h_cp : ∫ x, (productKernel κ n x).real (Prod.mk x ⁻¹' A) ∂μn =
      (μn ⊗ₘ productKernel κ n).real A := by
    rw [measureReal_def, Measure.compProd_apply hA, ← integral_toReal
      ((productKernel κ n).measurable_kernel_prodMk_left hA).aemeasurable
      (.of_forall fun _ ↦ measure_lt_top _ _)]
    simp_rw [measureReal_def]
  rw [h_cp, ← map_productKernel_compProd_pi μ κ n, measureReal_def,
    Measure.map_apply (MeasurableEquiv.arrowProdEquivProdArrow α β (Fin n)).measurable hA,
    ← measureReal_def]
  exact measureReal_congr (Eventually.mono (eventually_all.mpr fun t ↦
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n ↦ μ ⊗ₘ κ)).eventually h_pos)
    fun z hz ↦ ⟨fun h ↦ ⟨h, hz⟩, fun h ↦ h.1⟩)

private lemma softCovering_tail_bounds {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ]
    (ν : Measure β) [IsProbabilityMeasure ν] (f : α → β → ℝ)
    (hf_meas : Measurable (Function.uncurry f)) (hf_nn : ∀ a b, 0 ≤ f a b)
    (h_wd : ∀ᵐ a ∂μ, ν.withDensity (fun b ↦ ENNReal.ofReal (f a b)) = κ a)
    (h_pos : ∀ᵐ p ∂(μ ⊗ₘ κ), 0 < f p.1 p.2) (n : ℕ) (hn : 1 ≤ n) (I δ τ : ℝ) (hδ : 0 < δ)
    (hτ_eq : τ = Real.exp ((n : ℝ) * (I + δ / 2))) :
    let μn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ μ
    let νn : Measure (Fin n → β) := Measure.pi fun _ : Fin n ↦ ν
    0 ≤ 1 - ∫ x, ∫ y, truncProdDensity f n τ x y ∂νn ∂μn ∧
    1 - ∫ x, ∫ y, truncProdDensity f n τ x y ∂νn ∂μn ≤
      (Measure.pi fun _ : Fin n ↦ μ ⊗ₘ κ).real
        {z | δ / 4 < |(∑ t : Fin n, Real.log (f (z t).1 (z t).2)) / n - I|} := by
  intro μn νn
  have hτ : 0 ≤ τ := hτ_eq ▸ (Real.exp_pos _).le
  have hg_meas := measurable_prodDensity hf_meas n
  have hg₁_meas := measurable_truncProdDensity hf_meas n τ
  have hae_wd := productKernel_ae_withDensity_prod μ κ ν f hf_meas hf_nn h_wd n
  have hint_outer : Integrable (fun x ↦ ∫ y, truncProdDensity f n τ x y ∂νn) μn :=
    integrable_nonneg_le_const μn hg₁_meas.stronglyMeasurable.integral_prod_right'.measurable τ
      (fun x ↦ integral_nonneg fun y ↦ (truncProdDensity_props hf_nn n hτ x y).1) fun x ↦
      (integral_mono (integrable_truncProdDensity_right νn hf_meas hf_nn hτ x)
        (integrable_const _) fun y ↦ (truncProdDensity_props hf_nn n hτ x y).2.1).trans_eq (by simp)
  have h_le1 : ∀ᵐ x ∂μn, ∫ y, truncProdDensity f n τ x y ∂νn ≤ 1 := by
    filter_upwards [hae_wd] with x hx
    have h_le : ∫⁻ y, ENNReal.ofReal (truncProdDensity f n τ x y) ∂νn ≤ 1 := calc
      ∫⁻ y, ENNReal.ofReal (truncProdDensity f n τ x y) ∂νn
        ≤ ∫⁻ y, ENNReal.ofReal (prodDensity f n x y) ∂νn := lintegral_mono fun y ↦
            ENNReal.ofReal_le_ofReal (truncProdDensity_props hf_nn n hτ x y).2.2
      _ = 1 := by
            rw [← Measure.restrict_univ (μ := νn), ← withDensity_apply _ .univ, ← hx]; simp
    rw [integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun y ↦ (truncProdDensity_props hf_nn n hτ x y).1)
      (hg₁_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top h_le
  refine ⟨sub_nonneg.mpr (by
    simpa [probReal_univ] using integral_mono_ae hint_outer (integrable_const (1 : ℝ)) h_le1), ?_⟩
  have h_inner_eq : ∀ᵐ x ∂μn, 1 - ∫ y, truncProdDensity f n τ x y ∂νn =
      (productKernel κ n x).real {y | τ < prodDensity f n x y} := by
    filter_upwards [hae_wd] with x hx
    have hS : MeasurableSet {y : Fin n → β | prodDensity f n x y ≤ τ} :=
      measurableSet_le (hg_meas.comp (measurable_const.prodMk measurable_id)) measurable_const
    have h_split : ∫⁻ y, ENNReal.ofReal (truncProdDensity f n τ x y) ∂νn +
        productKernel κ n x {y | τ < prodDensity f n x y} = 1 := by
      have h1 : ∫⁻ y, ENNReal.ofReal (truncProdDensity f n τ x y) ∂νn =
          ∫⁻ y in {y : Fin n → β | prodDensity f n x y ≤ τ},
            ENNReal.ofReal (prodDensity f n x y) ∂νn := by
        rw [← lintegral_indicator hS]
        exact lintegral_congr fun y ↦ by
          by_cases hy : prodDensity f n x y ≤ τ <;> simp [truncProdDensity, hy]
      have hSc : {y : Fin n → β | τ < prodDensity f n x y} =
          {y : Fin n → β | prodDensity f n x y ≤ τ}ᶜ := by ext y; simp [not_le]
      rw [h1, hx, hSc, withDensity_apply _ hS.compl, lintegral_add_compl _ hS]
      simpa [withDensity_apply _ .univ] using
        (congrArg (fun m : Measure (Fin n → β) ↦ m Set.univ) hx).symm
    have h_ne1 : ∫⁻ y, ENNReal.ofReal (truncProdDensity f n τ x y) ∂νn ≠ ∞ :=
      ((lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal
        (truncProdDensity_props hf_nn n hτ x y).2.1).trans_lt (by simp)).ne
    have h_toReal := congrArg ENNReal.toReal h_split
    rw [ENNReal.toReal_add h_ne1 (measure_ne_top _ _), ENNReal.toReal_one,
      ← integral_eq_lintegral_of_nonneg_ae
        (.of_forall fun y ↦ (truncProdDensity_props hf_nn n hτ x y).1)
        (hg₁_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable] at h_toReal
    rw [measureReal_def]; linarith
  have h_prod_meas : MeasurableSet {p : (Fin n → α) × (Fin n → β) | τ < prodDensity f n p.1 p.2} :=
    measurableSet_lt measurable_const hg_meas
  have h_eq_cp : 1 - ∫ x, ∫ y, truncProdDensity f n τ x y ∂νn ∂μn =
      ∫ x, (productKernel κ n x).real
        (Prod.mk x ⁻¹' {p : (Fin n → α) × (Fin n → β) | τ < prodDensity f n p.1 p.2}) ∂μn := by
    rw [show (1 : ℝ) = ∫ _x, (1 : ℝ) ∂μn by simp,
      ← integral_sub (integrable_const 1) hint_outer, integral_congr_ae h_inner_eq]; rfl
  rw [h_eq_cp, compProd_real_eq_pi_inter_pos μ κ h_pos n h_prod_meas]
  refine measureReal_mono fun z ⟨hz1, hz2⟩ ↦ ?_
  change τ < ∏ t : Fin n, f (z t).1 (z t).2 at hz1
  have hlog_lt := Real.log_lt_log (hτ_eq ▸ Real.exp_pos _) hz1
  rw [hτ_eq, Real.log_exp, Real.log_prod fun t _ ↦ (hz2 t).ne'] at hlog_lt
  have hdiv : I + δ / 2 < (∑ t : Fin n, Real.log (f (z t).1 (z t).2)) / n := by
    rw [lt_div_iff₀ (Nat.cast_pos.mpr hn)]; linarith
  exact (by linarith : δ / 4 < (∑ t : Fin n, Real.log (f (z t).1 (z t).2)) / n - I).trans_le
    (le_abs_self _)

private lemma softCovering_l2_bound {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ]
    (ν : Measure β) [IsProbabilityMeasure ν] (f : α → β → ℝ)
    (hf_meas : Measurable (Function.uncurry f)) (hf_nn : ∀ a b, 0 ≤ f a b)
    (h_wd : ∀ᵐ a ∂μ, ν.withDensity (fun b ↦ ENNReal.ofReal (f a b)) = κ a)
    (hν_eq : ν = κ ∘ₘ μ) (n M : ℕ) (hM_pos : 1 ≤ M) (τ : ℝ) (hτ : 0 < τ) :
    let μn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ μ
    let νn : Measure (Fin n → β) := Measure.pi fun _ : Fin n ↦ ν
    let C_law : Measure (Fin M → Fin n → α) := Measure.pi fun _ : Fin M ↦ μn
    let p₁ : (Fin M → Fin n → α) → (Fin n → β) → ℝ :=
      fun c y ↦ (M : ℝ)⁻¹ * ∑ m : Fin M, truncProdDensity f n τ (c m) y
    let e₁ : (Fin n → β) → ℝ := fun y ↦ ∫ x, truncProdDensity f n τ x y ∂μn
    (∀ᵐ y ∂νn, e₁ y ≤ 1) ∧ (∫ c, ∫ y, |p₁ c y - e₁ y| ∂νn ∂C_law) ^ 2 ≤ τ / M ∧
      Integrable (fun c ↦ ∫ y, |p₁ c y - e₁ y| ∂νn) C_law := by
  intro μn νn C_law p₁ e₁
  have hg₁_joint := measurable_truncProdDensity hf_meas n τ
  obtain ⟨he₁_meas, he₁_nn, he₁_le_tau, he₁_int_nu⟩ := e1_props μn νn hf_meas hf_nn hτ.le
  have he₁_ae_le : ∀ᵐ y ∂νn, e₁ y ≤ 1 := by
    have h_lint : ∀ B : Set (Fin n → β), MeasurableSet B →
        ∫⁻ y in B, ENNReal.ofReal (e₁ y) ∂νn ≤ νn B := fun B hB ↦ by
      have hae_wd := productKernel_ae_withDensity_prod μ κ ν f hf_meas hf_nn h_wd n
      have h_ofReal_e₁ : ∀ y, ENNReal.ofReal (e₁ y) =
          ∫⁻ x, ENNReal.ofReal (truncProdDensity f n τ x y) ∂μn := fun y ↦
        ofReal_integral_eq_lintegral_ofReal
          (integrable_truncProdDensity_left μn hf_meas hf_nn hτ.le y)
          (.of_forall fun x ↦ (truncProdDensity_props hf_nn n hτ.le x y).1)
      simp_rw [h_ofReal_e₁]
      calc ∫⁻ y in B, ∫⁻ x, ENNReal.ofReal (truncProdDensity f n τ x y) ∂μn ∂νn
          = ∫⁻ x, ∫⁻ y in B, ENNReal.ofReal (truncProdDensity f n τ x y) ∂νn ∂μn :=
            lintegral_lintegral_swap
              (hg₁_joint.comp measurable_swap).ennreal_ofReal.aemeasurable
        _ ≤ ∫⁻ x, ∫⁻ y in B, ENNReal.ofReal (prodDensity f n x y) ∂νn ∂μn :=
            lintegral_mono fun x ↦ setLIntegral_mono' hB fun y _ ↦
              ENNReal.ofReal_le_ofReal (truncProdDensity_props hf_nn n hτ.le x y).2.2
        _ = (productKernel κ n ∘ₘ μn) B := by
            rw [Measure.bind_apply hB (productKernel κ n).aemeasurable]
            exact lintegral_congr_ae (hae_wd.mono fun x hx ↦ by
              dsimp only; rw [hx, withDensity_apply _ hB])
        _ = νn B := by rw [comp_productKernel_pi μ κ n, ← hν_eq]
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    let B : Set (Fin n → β) := {y | 1 < e₁ y}
    have hB : MeasurableSet B := measurableSet_lt measurable_const he₁_meas
    refine (h_lint B hB).not_gt ?_
    rw [show νn B = ∫⁻ _y in B, (1 : ℝ≥0∞) ∂νn by rw [setLIntegral_const, one_mul]]
    refine setLIntegral_strict_mono hB (fun h0 ↦ hnot <| Filter.Eventually.mono
      (compl_mem_ae_iff.mpr h0) fun y hy ↦ not_not.mpr (le_of_not_gt hy))
      he₁_meas.ennreal_ofReal (by simp [measure_ne_top νn B]) ?_
    filter_upwards with y hy; simpa [B] using (ENNReal.one_lt_ofReal).mpr hy
  refine ⟨he₁_ae_le, ?_⟩
  have hZ_joint : Measurable (fun q : (Fin M → Fin n → α) × (Fin n → β) ↦ p₁ q.1 q.2 - e₁ q.2) :=
    (measurable_avg_truncProdDensity hf_meas n M τ).sub (he₁_meas.comp measurable_snd)
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hM_pos)
  have hZ_bound : ∀ q : (Fin M → Fin n → α) × (Fin n → β), |p₁ q.1 q.2 - e₁ q.2| ≤ 2 * τ :=
    fun q ↦ (abs_sub _ _).trans (by
      have hp := avg_truncProdDensity_bounds hf_nn hM_pos hτ.le q.1 q.2
      linarith [(abs_of_nonneg hp.1).trans_le hp.2,
        (abs_of_nonneg (he₁_nn q.2)).trans_le (he₁_le_tau q.2)])
  have hZ_memLp : MemLp (fun q : (Fin M → Fin n → α) × (Fin n → β) ↦ p₁ q.1 q.2 - e₁ q.2)
      2 (C_law.prod νn) := MemLp.of_bound hZ_joint.aestronglyMeasurable (2 * τ)
    (.of_forall fun q ↦ by simpa [Real.norm_eq_abs] using hZ_bound q)
  have hZ_int : Integrable (fun q : (Fin M → Fin n → α) × (Fin n → β) ↦ |p₁ q.1 q.2 - e₁ q.2|)
      (C_law.prod νn) := integrable_nonneg_le_const (C_law.prod νn)
    (continuous_abs.measurable.comp hZ_joint) (2 * τ) (fun _ ↦ abs_nonneg _) hZ_bound
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (memLp_const (1 : ℝ))
    (show MemLp (fun q ↦ |p₁ q.1 q.2 - e₁ q.2|) 2 (C_law.prod νn) from hZ_memLp.abs)
  simp only [one_mul, one_pow, integral_const, probReal_univ, smul_eq_mul, sq_abs] at hcs
  have h_var_y : ∀ y : Fin n → β, ∫ c, (p₁ c y - e₁ y) ^ 2 ∂C_law ≤ (M : ℝ)⁻¹ * τ * e₁ y := by
    intro y
    let h : (Fin n → α) → ℝ := fun x ↦ truncProdDensity f n τ x y - e₁ y
    have hh_meas : Measurable h :=
      (hg₁_joint.comp (measurable_id.prodMk measurable_const)).sub_const _
    have hh_bound : ∀ x, |h x| ≤ 2 * τ := fun x ↦ (abs_sub _ _).trans (by
      have hp := truncProdDensity_props hf_nn n hτ.le x y
      linarith [(abs_of_nonneg hp.1).trans_le hp.2.1,
        (abs_of_nonneg (he₁_nn y)).trans_le (he₁_le_tau y)])
    have hh_mean : ∫ x, h x ∂μn = 0 := by
      simp only [h]; rw [integral_sub (integrable_truncProdDensity_left μn hf_meas hf_nn hτ.le y)
        (integrable_const _)]; simp [e₁]
    have hp_diff : ∀ c : Fin M → Fin n → α,
        (p₁ c y - e₁ y) ^ 2 = (M : ℝ)⁻¹ ^ 2 * ∑ m₁ : Fin M, ∑ m₂ : Fin M, h (c m₁) * h (c m₂) := by
      intro c
      have hrw : p₁ c y - e₁ y = (M : ℝ)⁻¹ * ∑ m : Fin M, h (c m) := by
        simp only [p₁, h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_sub]
        rw [← mul_assoc, inv_mul_cancel₀ hM_ne, one_mul]
      rw [hrw, mul_pow, sq (∑ m : Fin M, h (c m)), Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun m₁ _ ↦ Finset.mul_sum _ _ _
    have h_pair_int : ∀ m₁ m₂ : Fin M, Integrable (fun c ↦ h (c m₁) * h (c m₂)) C_law :=
      fun m₁ m₂ ↦ Integrable.of_bound ((hh_meas.comp (measurable_pi_apply m₁)).mul
        (hh_meas.comp (measurable_pi_apply m₂))).aestronglyMeasurable ((2 * τ) ^ 2)
        (.of_forall fun c ↦ by
          rw [Real.norm_eq_abs, abs_mul, sq]
          exact mul_le_mul (hh_bound (c m₁)) (hh_bound (c m₂)) (abs_nonneg _) (by linarith))
    have h_off : ∀ m₁ m₂ : Fin M, m₁ ≠ m₂ → ∫ c, h (c m₁) * h (c m₂) ∂C_law = 0 := by
      intro m₁ m₂ hne
      let k : Fin M → (Fin n → α) → ℝ := fun m x ↦ if m = m₁ then h x else if m = m₂ then h x else 1
      have hprod_eq : (fun c : Fin M → Fin n → α ↦ h (c m₁) * h (c m₂)) =
          fun c ↦ ∏ m : Fin M, k m (c m) := by
        ext c
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₁),
          ← Finset.mul_prod_erase (Finset.univ.erase m₁) _
            (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ m₂⟩)]
        have hk3 : ∀ m ∈ (Finset.univ.erase m₁).erase m₂, k m (c m) = 1 := fun m hm ↦ by
          rw [Finset.mem_erase, Finset.mem_erase] at hm; simp [k, hm.1, hm.2.1]
        simp [k, hne.symm, Finset.prod_eq_one hk3]
      rw [hprod_eq, integral_fintype_prod_eq_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ m₁) (by simp [k, hh_mean])
    have hh_sq_le : ∫ x, h x ^ 2 ∂μn ≤ τ * e₁ y := by
      have hg₁_x := integrable_truncProdDensity_left μn hf_meas hf_nn hτ.le y
      have hg₁_sq : Integrable (fun x ↦ truncProdDensity f n τ x y ^ 2) μn :=
        integrable_nonneg_le_const μn
          ((hg₁_joint.comp (measurable_id.prodMk measurable_const)).pow_const 2) (τ ^ 2)
          (fun _ ↦ sq_nonneg _) fun x ↦ by
            have hp := truncProdDensity_props hf_nn n hτ.le x y
            rw [sq, sq]; exact mul_le_mul hp.2.1 hp.2.1 hp.1 hτ.le
      have hsub_int : Integrable (fun x ↦
          truncProdDensity f n τ x y ^ 2 - 2 * e₁ y * truncProdDensity f n τ x y) μn :=
        hg₁_sq.sub (hg₁_x.const_mul _)
      simp_rw [show ∀ x, h x ^ 2 = truncProdDensity f n τ x y ^ 2 -
        2 * e₁ y * truncProdDensity f n τ x y + e₁ y ^ 2 from fun x ↦ by simp only [h]; ring]
      rw [integral_add hsub_int (integrable_const (e₁ y ^ 2)),
        integral_sub hg₁_sq (hg₁_x.const_mul (2 * e₁ y)), integral_const_mul,
        integral_const, probReal_univ, one_smul]
      have hsq_le : ∫ x, truncProdDensity f n τ x y ^ 2 ∂μn ≤ τ * e₁ y := by
        rw [← integral_const_mul]
        exact integral_mono hg₁_sq (hg₁_x.const_mul τ) fun x ↦ by
          have hp := truncProdDensity_props hf_nn n hτ.le x y
          rw [sq]; exact mul_le_mul_of_nonneg_right hp.2.1 hp.1
      change ∫ x, truncProdDensity f n τ x y ^ 2 ∂μn - 2 * e₁ y * e₁ y + e₁ y ^ 2 ≤ τ * e₁ y
      nlinarith [sq_nonneg (e₁ y)]
    simp_rw [hp_diff]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun m₁ _ ↦
      integrable_finsetSum Finset.univ fun m₂ _ ↦ h_pair_int m₁ m₂]
    have hsum_eq : ∑ m₁ : Fin M, ∫ c, ∑ m₂ : Fin M, h (c m₁) * h (c m₂) ∂C_law =
        ∑ _m₁ : Fin M, ∫ x, h x ^ 2 ∂μn := Finset.sum_congr rfl fun m₁ _ ↦ by
      rw [integral_finsetSum Finset.univ fun m₂ _ ↦ h_pair_int m₁ m₂,
        Finset.sum_eq_single m₁ (fun m₂ _ hm₂ ↦ h_off m₁ m₂ hm₂.symm) (by simp)]
      simp_rw [← sq (h _)]
      exact integral_comp_eval (μ := fun _ : Fin M ↦ μn) (hh_meas.pow_const 2).aestronglyMeasurable
    rw [hsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      sq, mul_assoc, inv_mul_cancel_left₀ hM_ne]
    exact (mul_le_mul_of_nonneg_left hh_sq_le (by positivity)).trans_eq (by ring)
  have he₁_mean_le : ∫ y, e₁ y ∂νn ≤ 1 :=
    (integral_mono_ae he₁_int_nu (integrable_const 1) he₁_ae_le).trans_eq (by simp)
  refine ⟨?_, hZ_int.integral_prod_left⟩
  calc (∫ c, ∫ y, |p₁ c y - e₁ y| ∂νn ∂C_law) ^ 2
      = (∫ q : (Fin M → Fin n → α) × (Fin n → β),
          |p₁ q.1 q.2 - e₁ q.2| ∂(C_law.prod νn)) ^ 2 := by rw [integral_prod _ hZ_int]
    _ ≤ ∫ q : (Fin M → Fin n → α) × (Fin n → β),
          (p₁ q.1 q.2 - e₁ q.2) ^ 2 ∂(C_law.prod νn) := hcs
    _ = ∫ y, ∫ c, (p₁ c y - e₁ y) ^ 2 ∂C_law ∂νn := integral_prod_symm _ hZ_memLp.integrable_sq
    _ ≤ ∫ y, (M : ℝ)⁻¹ * τ * e₁ y ∂νn :=
        integral_mono hZ_memLp.integrable_sq.integral_prod_right (he₁_int_nu.const_mul _) h_var_y
    _ = (M : ℝ)⁻¹ * τ * ∫ y, e₁ y ∂νn := integral_const_mul _ _
    _ ≤ (M : ℝ)⁻¹ * τ * 1 := mul_le_mul_of_nonneg_left he₁_mean_le (by positivity)
    _ = τ / M := by ring

private lemma softCovering_tv_bound_per_n {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ]
    (ν : Measure β) [IsProbabilityMeasure ν] (f : α → β → ℝ)
    (hf_meas : Measurable (Function.uncurry f)) (hf_nn : ∀ a b, 0 ≤ f a b)
    (h_wd : ∀ᵐ a ∂μ, ν.withDensity (fun b ↦ ENNReal.ofReal (f a b)) = κ a)
    (hν_eq : ν = κ ∘ₘ μ) (n M : ℕ) (hM_pos : 1 ≤ M) (τ : ℝ) (hτ : 0 < τ) :
    let μn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ μ
    let νn : Measure (Fin n → β) := Measure.pi fun _ : Fin n ↦ ν
    let C_law : Measure (Fin M → Fin n → α) := Measure.pi fun _ : Fin M ↦ μn
    ∫ c : Fin M → Fin n → α,
        probTvDist (uniformMixture Finset.univ fun m ↦ productKernel κ n (c m)) νn ∂C_law ≤
      (1 / 2 : ℝ) * Real.sqrt (τ / M) +
        (1 - ∫ x, ∫ y, truncProdDensity f n τ x y ∂νn ∂μn) := by
  intro μn νn C_law
  let p_c : (Fin M → Fin n → α) → (Fin n → β) → ℝ :=
    fun c y ↦ (M : ℝ)⁻¹ * ∑ m : Fin M, prodDensity f n (c m) y
  let p₁ : (Fin M → Fin n → α) → (Fin n → β) → ℝ :=
    fun c y ↦ (M : ℝ)⁻¹ * ∑ m : Fin M, truncProdDensity f n τ (c m) y
  let p₂ : (Fin M → Fin n → α) → (Fin n → β) → ℝ := fun c y ↦ p_c c y - p₁ c y
  let e₁ : (Fin n → β) → ℝ := fun y ↦ ∫ x, truncProdDensity f n τ x y ∂μn
  have : Nonempty (Fin M) := ⟨⟨0, hM_pos⟩⟩
  have hg_joint := measurable_prodDensity hf_meas n
  have hg₁_joint := measurable_truncProdDensity hf_meas n τ
  have hg_meas_x : ∀ x : Fin n → α, Measurable (fun y : Fin n → β ↦ prodDensity f n x y) :=
    fun x ↦ hg_joint.comp (measurable_const.prodMk measurable_id)
  have hae_good_c : ∀ᵐ c ∂C_law, ∀ m : Fin M,
      productKernel κ n (c m) = νn.withDensity fun y ↦ ENNReal.ofReal (prodDensity f n (c m) y) :=
    eventually_all.mpr fun m ↦ (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin M ↦ μn)).eventually
      (productKernel_ae_withDensity_prod μ κ ν f hf_meas hf_nn h_wd n)
  obtain ⟨he₁_ae, h_l2_sq, hterm1_int⟩ :=
    softCovering_l2_bound μ κ ν f hf_meas hf_nn h_wd hν_eq n M hM_pos τ hτ
  have he₁_int : Integrable e₁ νn := (e1_props μn νn hf_meas hf_nn hτ.le).2.2.2
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hM_pos)
  have h_tv_ae : ∀ᵐ c ∂C_law,
      probTvDist (uniformMixture Finset.univ fun m ↦ productKernel κ n (c m)) νn ≤
        (1 / 2 : ℝ) * ((∫ y, |p₁ c y - e₁ y| ∂νn) + (1 - ∫ y, e₁ y ∂νn) + ∫ y, p₂ c y ∂νn) := by
    filter_upwards [hae_good_c] with c hc
    obtain ⟨h_eq_abs, hp_c_int⟩ :=
      probTvDist_uniformMixture_withDensity_eq νn (fun m ↦ productKernel κ n (c m))
        (fun m y ↦ prodDensity f n (c m) y) (fun m ↦ hg_meas_x (c m))
        (fun m y ↦ prodDensity_nonneg hf_nn n (c m) y) hc
    simp only [Fintype.card_fin] at h_eq_abs hp_c_int
    change probTvDist (uniformMixture Finset.univ fun m ↦ productKernel κ n (c m)) νn =
      (1 / 2 : ℝ) * ∫ y, |p_c c y - 1| ∂νn at h_eq_abs
    change Integrable (p_c c) νn at hp_c_int
    rw [h_eq_abs]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hp₁_int : Integrable (fun y ↦ p₁ c y) νn :=
      (integrable_finsetSum Finset.univ fun m _ ↦
        integrable_truncProdDensity_right νn hf_meas hf_nn hτ.le (c m)).const_mul _
    have hp₂_int : Integrable (fun y ↦ p₂ c y) νn := hp_c_int.sub hp₁_int
    have hp₂_nn : ∀ y, 0 ≤ p₂ c y := fun y ↦ by
      simpa only [p₂, p_c, p₁, sub_nonneg] using mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun m _ ↦ (truncProdDensity_props hf_nn n hτ.le (c m) y).2.2)
        (by positivity)
    have htri : ∀ y, |p_c c y - 1| ≤ |p₁ c y - e₁ y| + |e₁ y - 1| + p₂ c y := fun y ↦ by
      rw [show p_c c y - 1 = (p₁ c y - e₁ y) + (e₁ y - 1) + p₂ c y by simp only [p₂]; ring]
      exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (hp₂_nn y)]; gcongr; exact abs_add_le _ _)
    have hi1 : Integrable (fun y ↦ |p₁ c y - e₁ y|) νn := (hp₁_int.sub he₁_int).abs
    have hi2 : Integrable (fun y ↦ |e₁ y - 1|) νn := (he₁_int.sub (integrable_const 1)).abs
    have hi12 : Integrable (fun y ↦ |p₁ c y - e₁ y| + |e₁ y - 1|) νn := hi1.add hi2
    calc ∫ y, |p_c c y - 1| ∂νn
        ≤ ∫ y, |p₁ c y - e₁ y| + |e₁ y - 1| + p₂ c y ∂νn :=
          integral_mono (hp_c_int.sub (integrable_const 1)).abs (hi12.add hp₂_int) htri
      _ = (∫ y, |p₁ c y - e₁ y| ∂νn) + (∫ y, |e₁ y - 1| ∂νn) + ∫ y, p₂ c y ∂νn := by
          rw [integral_add hi12 hp₂_int, integral_add hi1 hi2]
      _ = (∫ y, |p₁ c y - e₁ y| ∂νn) + (1 - ∫ y, e₁ y ∂νn) + ∫ y, p₂ c y ∂νn := by
          congr 1
          have hae_abs : (fun y ↦ |e₁ y - 1|) =ᵐ[νn] fun y ↦ 1 - e₁ y := he₁_ae.mono fun y hy ↦ by
            dsimp only; rw [abs_of_nonpos (sub_nonpos.mpr hy), neg_sub]
          rw [integral_congr_ae hae_abs, integral_sub (integrable_const 1) he₁_int]; simp
  have hp_c_joint : Measurable (fun q : (Fin M → Fin n → α) × (Fin n → β) ↦ p_c q.1 q.2) :=
    (Finset.measurable_sum Finset.univ fun m _ ↦
      hg_joint.comp (((measurable_pi_apply m).comp measurable_fst).prodMk measurable_snd)).const_mul
      _
  have h_tv_meas : AEStronglyMeasurable (fun c : Fin M → Fin n → α ↦
      probTvDist (uniformMixture Finset.univ fun m ↦ productKernel κ n (c m)) νn) C_law := by
    let F : (Fin M → Fin n → α) → ℝ := fun c ↦ (∫⁻ y, (ENNReal.ofReal (p_c c y) - 1) ∂νn).toReal
    refine ⟨F, (Measurable.lintegral_prod_right'
      (hp_c_joint.ennreal_ofReal.sub measurable_const)).ennreal_toReal.stronglyMeasurable, ?_⟩
    filter_upwards [hae_good_c] with c hc
    have h_mix_eq := uniformMixture_withDensity_eq νn (fun m ↦ productKernel κ n (c m))
      (fun m y ↦ prodDensity f n (c m) y) (fun m ↦ hg_meas_x (c m))
      (fun m y ↦ prodDensity_nonneg hf_nn n (c m) y) hc
    simp only [Fintype.card_fin] at h_mix_eq
    have h_lint_one : ∫⁻ y, ENNReal.ofReal (p_c c y) ∂νn = 1 := by
      have : IsProbabilityMeasure (uniformMixture Finset.univ fun m ↦ productKernel κ n (c m)) :=
        isProbabilityMeasure_uniformMixture Finset.univ_nonempty fun m _ ↦ inferInstance
      calc ∫⁻ y, ENNReal.ofReal (p_c c y) ∂νn
          = (νn.withDensity fun y ↦ ENNReal.ofReal (p_c c y)) Set.univ := by
            rw [withDensity_apply _ .univ, Measure.restrict_univ]
        _ = (uniformMixture Finset.univ fun m ↦ productKernel κ n (c m)) Set.univ := by
            rw [← h_mix_eq]
        _ = 1 := measure_univ
    have h_eq := probTvDist_withDensity_eq_lintegral_sub νn
      (f := fun y ↦ ENNReal.ofReal (p_c c y)) (g := fun _ ↦ (1 : ℝ≥0∞))
      (hp_c_joint.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
      measurable_const h_lint_one (by simp)
    rw [← h_mix_eq, show νn.withDensity (fun _ ↦ (1 : ℝ≥0∞)) = νn by simp] at h_eq
    exact h_eq
  have h_tv_int : Integrable (fun c : Fin M → Fin n → α ↦
      probTvDist (uniformMixture Finset.univ fun m ↦ productKernel κ n (c m)) νn) C_law :=
    Integrable.of_bound h_tv_meas 1 (.of_forall fun c ↦ by
      have : IsProbabilityMeasure (uniformMixture Finset.univ fun m ↦ productKernel κ n (c m)) :=
        isProbabilityMeasure_uniformMixture Finset.univ_nonempty fun m _ ↦ inferInstance
      rw [Real.norm_eq_abs, abs_of_nonneg (probTvDist_nonneg _ _)]; exact probTvDist_le_one _ _)
  have h_e₁_eq_fubini : ∫ y, e₁ y ∂νn = ∫ x, ∫ y, truncProdDensity f n τ x y ∂νn ∂μn := by
    have hg₁_int := integrable_nonneg_le_const (μn.prod νn) hg₁_joint τ
      (fun q ↦ (truncProdDensity_props hf_nn n hτ.le q.1 q.2).1)
      (fun q ↦ (truncProdDensity_props hf_nn n hτ.le q.1 q.2).2.1)
    exact (integral_prod_symm _ hg₁_int).symm.trans (integral_prod _ hg₁_int)
  have h_p₂_ae_eq : ∀ᵐ c ∂C_law,
      (∫ y, p₂ c y ∂νn) = 1 - (M : ℝ)⁻¹ * ∑ m : Fin M, ∫ y, truncProdDensity f n τ (c m) y ∂νn := by
    filter_upwards [hae_good_c] with c hc
    have hP_int := fun m ↦ integrable_prod_density_of_withDensity (hg_meas_x (c m))
      (prodDensity_nonneg hf_nn n (c m)) (hc m)
    have h_mix_one : ∫ y, p_c c y ∂νn = 1 := by
      simp only [p_c]
      rw [integral_const_mul, integral_finsetSum Finset.univ fun m _ ↦ (hP_int m).1]
      simp_rw [(hP_int _).2]; simp [inv_mul_cancel₀ hM_ne]
    have hp₁_int := fun m ↦ integrable_truncProdDensity_right νn hf_meas hf_nn hτ.le (c m)
    simp only [p₂]
    rw [integral_sub ((integrable_finsetSum Finset.univ fun m _ ↦ (hP_int m).1).const_mul _)
        ((integrable_finsetSum Finset.univ fun m _ ↦ hp₁_int m).const_mul _), h_mix_one]
    congr 1; rw [integral_const_mul, integral_finsetSum Finset.univ fun m _ ↦ hp₁_int m]
  have h_coord_int : ∀ m : Fin M,
      Integrable (fun c : Fin M → Fin n → α ↦ ∫ y, truncProdDensity f n τ (c m) y ∂νn) C_law :=
    fun m ↦ integrable_nonneg_le_const C_law
      ((hg₁_joint.stronglyMeasurable.integral_prod_right').measurable.comp (measurable_pi_apply m))
      τ (fun c ↦ integral_nonneg fun y ↦ (truncProdDensity_props hf_nn n hτ.le (c m) y).1)
      fun c ↦ (integral_mono (integrable_truncProdDensity_right νn hf_meas hf_nn hτ.le (c m))
        (integrable_const _) fun y ↦ (truncProdDensity_props hf_nn n hτ.le (c m) y).2.1).trans_eq
        (by simp)
  have hp₂_c_int : Integrable (fun c ↦ ∫ y, p₂ c y ∂νn) C_law :=
    ((integrable_const 1).sub
      ((integrable_finsetSum Finset.univ fun m _ ↦ h_coord_int m).const_mul _)).congr
      (h_p₂_ae_eq.mono fun _ hc ↦ hc.symm)
  have h_int_p₂ : ∫ c, ∫ y, p₂ c y ∂νn ∂C_law =
      1 - ∫ x, ∫ y, truncProdDensity f n τ x y ∂νn ∂μn := by
    rw [integral_congr_ae h_p₂_ae_eq, integral_sub (integrable_const 1)
        ((integrable_finsetSum _ fun m _ ↦ h_coord_int m).const_mul _),
      integral_const_mul, integral_finsetSum _ fun m _ ↦ h_coord_int m]
    have heval : ∀ m : Fin M, ∫ c, ∫ y, truncProdDensity f n τ (c m) y ∂νn ∂C_law =
        ∫ x, ∫ y, truncProdDensity f n τ x y ∂νn ∂μn := fun m ↦ integral_comp_eval
      (μ := fun _ : Fin M ↦ μn)
      hg₁_joint.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    simp_rw [heval]; simp [hM_ne]
  have hrhs_int : Integrable (fun c ↦ (∫ y, |p₁ c y - e₁ y| ∂νn) + (1 - ∫ y, e₁ y ∂νn)) C_law :=
    hterm1_int.add (integrable_const _)
  calc ∫ c, probTvDist (uniformMixture Finset.univ fun m ↦ productKernel κ n (c m)) νn ∂C_law
      ≤ ∫ c, (1 / 2 : ℝ) *
          ((∫ y, |p₁ c y - e₁ y| ∂νn) + (1 - ∫ y, e₁ y ∂νn) + ∫ y, p₂ c y ∂νn) ∂C_law :=
        integral_mono_ae h_tv_int ((hrhs_int.add hp₂_c_int).const_mul _) h_tv_ae
    _ = (1 / 2 : ℝ) * ((∫ c, ∫ y, |p₁ c y - e₁ y| ∂νn ∂C_law) +
          (1 - ∫ y, e₁ y ∂νn) + ∫ c, ∫ y, p₂ c y ∂νn ∂C_law) := by
        rw [integral_const_mul, integral_add hrhs_int hp₂_c_int,
          integral_add hterm1_int (integrable_const _), integral_const, probReal_univ, one_smul]
    _ = (1 / 2 : ℝ) * (∫ c, ∫ y, |p₁ c y - e₁ y| ∂νn ∂C_law) +
          (1 - ∫ x, ∫ y, truncProdDensity f n τ x y ∂νn ∂μn) := by
        rw [h_e₁_eq_fubini, h_int_p₂]; ring
    _ ≤ (1 / 2 : ℝ) * Real.sqrt (τ / M) +
          (1 - ∫ x, ∫ y, truncProdDensity f n τ x y ∂νn ∂μn) := by
        gcongr; exact Real.le_sqrt_of_sq_le h_l2_sq

/-- **General-Alphabet Memoryless Soft Covering Lemma** (Cuff 2013, Corollary VII.4):
if `μ ⊗ₘ κ` has finite mutual information `I = (mutualInfo (μ ⊗ₘ κ)).toReal` and the codebook size
`M n` eventually satisfies `exp (n * (I + δ)) ≤ M n` with `δ > 0`, then the expected normalized
total-variation distance `probTvDist` between the random-codebook `uniformMixture` of
`productKernel κ n (c m)` and `(κ ∘ₘ μ)^⊗n` converges to `0`. -/
theorem soft_covering_pi {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    {μ : Measure α} [IsProbabilityMeasure μ] {κ : Kernel α β} [IsMarkovKernel κ]
    (hfin : mutualInfo (μ ⊗ₘ κ) ≠ ∞)
    {M : ℕ → ℕ} (hM_pos : ∀ n, 1 ≤ M n) {δ : ℝ} (hδ : 0 < δ)
    (hM : ∀ᶠ n : ℕ in atTop,
      Real.exp ((n : ℝ) * ((mutualInfo (μ ⊗ₘ κ)).toReal + δ)) ≤ (M n : ℝ)) :
    Tendsto (fun n : ℕ ↦
        ∫ c : Fin (M n) → Fin n → α,
          probTvDist (uniformMixture Finset.univ fun m ↦ productKernel κ n (c m))
            (Measure.pi fun _ : Fin n ↦ κ ∘ₘ μ)
          ∂(Measure.pi fun _ : Fin (M n) ↦ Measure.pi fun _ : Fin n ↦ μ))
      atTop (𝓝 0) := by
  let ν : Measure β := κ ∘ₘ μ
  let f : α → β → ℝ := fun a b ↦ (κ.rnDeriv (Kernel.const α ν) a b).toReal
  obtain ⟨hf_meas, hf_nn, h_wd, h_pos, h_log_int, h_log_mean⟩ :=
    kernel_rnDeriv_density_props μ κ hfin
  let I : ℝ := (mutualInfo (μ ⊗ₘ κ)).toReal
  let τ : ℕ → ℝ := fun n ↦ Real.exp ((n : ℝ) * (I + δ / 2))
  have hwlln := tendsto_measureReal_average_pi_of_integrable h_log_int (ε := δ / 4) (by linarith)
  rw [h_log_mean] at hwlln
  have h_tail_tendsto : Tendsto (fun n : ℕ ↦
      1 - ∫ x : Fin n → α, ∫ y : Fin n → β, truncProdDensity f n (τ n) x y
        ∂(Measure.pi fun _ : Fin n ↦ ν) ∂(Measure.pi fun _ : Fin n ↦ μ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hwlln
      ((eventually_ge_atTop 1).mono fun n hn ↦
        (softCovering_tail_bounds μ κ ν f hf_meas hf_nn h_wd h_pos n hn I δ (τ n) hδ rfl).1)
      ((eventually_ge_atTop 1).mono fun n hn ↦
        (softCovering_tail_bounds μ κ ν f hf_meas hf_nn h_wd h_pos n hn I δ (τ n) hδ rfl).2)
  have h_exp_tendsto : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.exp (-((n : ℝ) * (δ / 2))))) atTop
      (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_natCast_atTop_atTop).atTop_mul_const (by linarith)))).sqrt
  have h_bound_tendsto : Tendsto (fun n : ℕ ↦
      (1 / 2 : ℝ) * Real.sqrt (Real.exp (-((n : ℝ) * (δ / 2)))) +
        (1 - ∫ x : Fin n → α, ∫ y : Fin n → β, truncProdDensity f n (τ n) x y
          ∂(Measure.pi fun _ : Fin n ↦ ν) ∂(Measure.pi fun _ : Fin n ↦ μ))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds.mul h_exp_tendsto).add h_tail_tendsto)
  have h_tv_le : ∀ᶠ n : ℕ in atTop,
      ∫ c : Fin (M n) → Fin n → α,
        probTvDist (uniformMixture Finset.univ fun m ↦ productKernel κ n (c m))
          (Measure.pi fun _ : Fin n ↦ ν)
        ∂(Measure.pi fun _ : Fin (M n) ↦ Measure.pi fun _ : Fin n ↦ μ) ≤
      (1 / 2 : ℝ) * Real.sqrt (Real.exp (-((n : ℝ) * (δ / 2)))) +
        (1 - ∫ x : Fin n → α, ∫ y : Fin n → β, truncProdDensity f n (τ n) x y
          ∂(Measure.pi fun _ : Fin n ↦ ν) ∂(Measure.pi fun _ : Fin n ↦ μ)) := by
    filter_upwards [hM] with n hnM
    have hper := softCovering_tv_bound_per_n μ κ ν f hf_meas hf_nn h_wd rfl n (M n) (hM_pos n)
      (τ n) (Real.exp_pos _)
    have h_ratio : τ n / (M n : ℝ) ≤ Real.exp (-((n : ℝ) * (δ / 2))) := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr (hM_pos n))]
      calc Real.exp ((n : ℝ) * (I + δ / 2))
          = Real.exp ((n : ℝ) * (I + δ)) * Real.exp (-((n : ℝ) * (δ / 2))) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-((n : ℝ) * (δ / 2))) * (M n : ℝ) := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left hnM (Real.exp_pos _).le
    exact hper.trans (by gcongr)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_bound_tendsto
    (.of_forall fun n ↦ integral_nonneg fun c ↦ probTvDist_nonneg _ _) h_tv_le

end SoftCovering

/-! ### 4. General-Alphabet Random-Coding Channel Decoding -/

section RandomCoding

private lemma measurable_list_find_getD {Γ : Type*} {M : ℕ} [MeasurableSpace Γ]
    (P : Fin M → Γ → Prop) [∀ m x, Decidable (P m x)]
    (hP : ∀ m : Fin M, MeasurableSet {x : Γ | P m x}) (l : List (Fin M)) (d : Fin M) :
    Measurable fun x : Γ ↦ (l.find? (fun m ↦ decide (P m x))).getD d := by
  induction l with
  | nil => exact measurable_const
  | cons m rest ih =>
    have heq : (fun x : Γ ↦ ((m :: rest).find? (fun k ↦ decide (P k x))).getD d) =
        fun x ↦ if P m x then m else (rest.find? (fun k ↦ decide (P k x))).getD d := by
      ext x; by_cases hx : P m x <;> simp [hx]
    rw [heq]; exact Measurable.ite (hP m) measurable_const ih

private noncomputable def typPair {α β : Type*} (f : α → β → ℝ) (n : ℕ) (τ : ℝ)
    (x : Fin n → α) (y : Fin n → β) : Prop :=
  (∀ t : Fin n, 0 < f (x t) (y t)) ∧ τ < prodDensity f n x y

private lemma measurableSet_typPair {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β → ℝ} (hf : Measurable (Function.uncurry f)) (n : ℕ) (τ : ℝ) :
    MeasurableSet {p : (Fin n → α) × (Fin n → β) | typPair f n τ p.1 p.2} := by
  have h1 : MeasurableSet {p : (Fin n → α) × (Fin n → β) | ∀ t : Fin n, 0 < f (p.1 t) (p.2 t)} := by
    rw [show {p : (Fin n → α) × (Fin n → β) | ∀ t : Fin n, 0 < f (p.1 t) (p.2 t)} =
        ⋂ t : Fin n, {p | 0 < f (p.1 t) (p.2 t)} by ext p; simp]
    refine MeasurableSet.iInter fun t ↦ measurableSet_lt measurable_const ?_
    exact show Measurable (Function.uncurry f ∘ fun p : (Fin n → α) × (Fin n → β) ↦
      (p.1 t, p.2 t)) from hf.comp (((measurable_pi_apply t).comp measurable_fst).prodMk
        ((measurable_pi_apply t).comp measurable_snd))
  exact h1.inter (measurableSet_lt measurable_const (measurable_prodDensity hf n))

private lemma randomCoding_dec_measurable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (n M : ℕ) (hM_pos : 1 ≤ M) (τ : ℝ) [∀ x y, Decidable (typPair f n τ x y)] :
    Measurable (Function.uncurry fun (c : Fin M → Fin n → α) (y : Fin n → β) ↦
      ((List.finRange M).find? (fun m ↦ decide (typPair f n τ (c m) y))).getD ⟨0, hM_pos⟩) :=
  measurable_list_find_getD (Γ := (Fin M → Fin n → α) × (Fin n → β))
    (fun m q ↦ typPair f n τ (q.1 m) q.2)
    (fun m ↦ by
      have hproj : Measurable (fun q : (Fin M → Fin n → α) × (Fin n → β) ↦ (q.1 m, q.2)) :=
        ((measurable_pi_apply m).comp measurable_fst).prodMk measurable_snd
      simpa only [Set.preimage_ofPred_eq] using (measurableSet_typPair hf_meas n τ).preimage hproj)
    (List.finRange M) ⟨0, hM_pos⟩

private lemma measurable_prod_typPair_real {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] {f : α → β → ℝ}
    (hf_meas : Measurable (Function.uncurry f)) (n : ℕ) (τ : ℝ) :
    Measurable fun q : (Fin n → α) × (Fin n → α) ↦
      (productKernel κ n q.1).real {y | typPair f n τ q.2 y} := by
  have hS : MeasurableSet {w : ((Fin n → α) × (Fin n → α)) × (Fin n → β) |
      typPair f n τ w.1.2 w.2} := (measurableSet_typPair hf_meas n τ).preimage
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  simpa [measureReal_def, Kernel.comap_apply] using
    (((productKernel κ n).comap Prod.fst measurable_fst).measurable_kernel_prodMk_left
      hS).ennreal_toReal

private lemma randomCoding_miss_bound {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ]
    (f : α → β → ℝ) (hf_meas : Measurable (Function.uncurry f))
    (h_pos : ∀ᵐ p ∂(μ ⊗ₘ κ), 0 < f p.1 p.2)
    (n : ℕ) (hn : 1 ≤ n) (I δ τ : ℝ) (hδ : 0 < δ)
    (hτ_eq : τ = Real.exp ((n : ℝ) * (I - δ / 2))) :
    let μn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ μ
    let ρn : Measure (Fin n → α × β) := Measure.pi fun _ : Fin n ↦ μ ⊗ₘ κ
    ∫ x, (productKernel κ n x).real {y | ¬ typPair f n τ x y} ∂μn ≤
      ρn.real {z | δ / 4 < |(∑ t : Fin n, Real.log (f (z t).1 (z t).2)) / n - I|} := by
  intro μn ρn
  have hT_compl : MeasurableSet {p : (Fin n → α) × (Fin n → β) | ¬ typPair f n τ p.1 p.2} :=
    (measurableSet_typPair hf_meas n τ).compl
  have h_eq : ∫ x, (productKernel κ n x).real {y | ¬ typPair f n τ x y} ∂μn =
      ∫ x, (productKernel κ n x).real
        (Prod.mk x ⁻¹' {p : (Fin n → α) × (Fin n → β) | ¬ typPair f n τ p.1 p.2}) ∂μn := rfl
  rw [h_eq, compProd_real_eq_pi_inter_pos μ κ h_pos n hT_compl]
  refine measureReal_mono fun z ⟨hz1, hz2⟩ ↦ ?_
  have hnot : ¬ τ < prodDensity f n (fun t ↦ (z t).1) (fun t ↦ (z t).2) := fun hgt ↦ hz1 ⟨hz2, hgt⟩
  have hlog_le := Real.log_le_log (Finset.prod_pos fun t _ ↦ hz2 t) (le_of_not_gt hnot)
  rw [hτ_eq, Real.log_exp, Real.log_prod fun t _ ↦ (hz2 t).ne'] at hlog_le
  have hdiv : (∑ t : Fin n, Real.log (f (z t).1 (z t).2)) / n ≤ I - δ / 2 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]; linarith
  exact (by linarith : δ / 4 < I - (∑ t : Fin n, Real.log (f (z t).1 (z t).2)) / n).trans_le
    ((le_abs_self _).trans_eq (abs_sub_comm _ _))

private lemma randomCoding_wrong_bound {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ]
    (ν : Measure β) [IsProbabilityMeasure ν] (f : α → β → ℝ)
    (hf_meas : Measurable (Function.uncurry f)) (hf_nn : ∀ a b, 0 ≤ f a b)
    (h_wd : ∀ᵐ a ∂μ, ν.withDensity (fun b ↦ ENNReal.ofReal (f a b)) = κ a)
    (hν_eq : ν = κ ∘ₘ μ) (n M : ℕ) (I δ τ : ℝ)
    (hτ_eq : τ = Real.exp ((n : ℝ) * (I - δ / 2))) (m m' : Fin M) (hne : m' ≠ m) :
    let μn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ μ
    let C_law : Measure (Fin M → Fin n → α) := Measure.pi fun _ : Fin M ↦ μn
    ∫ c, (productKernel κ n (c m)).real {y | typPair f n τ (c m') y} ∂C_law ≤
      Real.exp (-((n : ℝ) * (I - δ / 2))) := by
  intro μn C_law
  let νn : Measure (Fin n → β) := Measure.pi fun _ : Fin n ↦ ν
  have hT_joint := measurableSet_typPair hf_meas n τ
  have h_meas_false := measurable_prod_typPair_real κ hf_meas n τ
  have hind_pair : IndepFun (fun c : Fin M → Fin n → α ↦ c m) (fun c ↦ c m') C_law :=
    (iIndepFun_pi (X := fun _ (x : Fin n → α) ↦ x) fun _ ↦ measurable_id.aemeasurable).indepFun
      hne.symm
  have hmap_pair : C_law.map (fun c ↦ (c m, c m')) = μn.prod μn := by
    rw [hind_pair.map_prod_eq_prod_map_map (measurable_pi_apply m).aemeasurable
      (measurable_pi_apply m').aemeasurable, (measurePreserving_eval _ m).map_eq,
      (measurePreserving_eval _ m').map_eq]
  have h_eq_fubini :
      ∫ c, (productKernel κ n (c m)).real {y | typPair f n τ (c m') y} ∂C_law =
        ∫ x', ∫ x, (productKernel κ n x).real {y | typPair f n τ x' y} ∂μn ∂μn := by
    have hm1 := integral_map (μ := C_law)
      ((measurable_pi_apply m).prodMk (measurable_pi_apply m')).aemeasurable
      h_meas_false.aestronglyMeasurable
    rw [hmap_pair] at hm1
    exact hm1.symm.trans (integral_prod_symm _ (integrable_nonneg_le_const (μn.prod μn)
      h_meas_false 1 (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_le_one)))
  have h_inner_lint : ∀ x' : Fin n → α,
      ∫⁻ x, productKernel κ n x {y | typPair f n τ x' y} ∂μn =
        νn {y | typPair f n τ x' y} := fun x' ↦ by
    have hTx' : MeasurableSet {y : Fin n → β | typPair f n τ x' y} :=
      hT_joint.preimage (measurable_const.prodMk measurable_id)
    rw [← Measure.bind_apply hTx' (productKernel κ n).aemeasurable, comp_productKernel_pi μ κ n,
      ← hν_eq]
  have h_outer_lint : ∫⁻ x', νn {y | typPair f n τ x' y} ∂μn =
      (Measure.pi fun _ : Fin n ↦ μ.prod ν)
        {z : Fin n → α × β | typPair f n τ (fun t ↦ (z t).1) (fun t ↦ (z t).2)} := by
    change ∫⁻ x', νn (Prod.mk x' ⁻¹'
      {p : (Fin n → α) × (Fin n → β) | typPair f n τ p.1 p.2}) ∂μn = _
    rw [← Measure.prod_apply hT_joint]
    have hpk : productKernel (Kernel.const α ν) n = Kernel.const (Fin n → α) νn := by
      ext x s _; simp [productKernel_apply, νn]
    rw [← Measure.compProd_const (μ := μn) (ν := νn), ← hpk,
      ← map_productKernel_compProd_pi μ (Kernel.const α ν) n,
      Measure.map_apply (MeasurableEquiv.arrowProdEquivProdArrow α β (Fin n)).measurable hT_joint]
    simp_rw [← Measure.compProd_const]; rfl
  have h_markov_lint :
      (Measure.pi fun _ : Fin n ↦ μ.prod ν)
          {z : Fin n → α × β | typPair f n τ (fun t ↦ (z t).1) (fun t ↦ (z t).2)} ≤
        ENNReal.ofReal (Real.exp (-((n : ℝ) * (I - δ / 2)))) := by
    let π := μ.prod ν
    have hS : MeasurableSet
        {z : Fin n → α × β | typPair f n τ (fun t ↦ (z t).1) (fun t ↦ (z t).2)} :=
      hT_joint.preimage (MeasurableEquiv.arrowProdEquivProdArrow α β (Fin n)).measurable
    have h_set_le :
        (Measure.pi fun _ : Fin n ↦ π)
            {z : Fin n → α × β | typPair f n τ (fun t ↦ (z t).1) (fun t ↦ (z t).2)} ≤
          ∫⁻ z : Fin n → α × β, ENNReal.ofReal (τ⁻¹ * ∏ t : Fin n, f (z t).1 (z t).2)
            ∂(Measure.pi fun _ : Fin n ↦ π) := by
      rw [← lintegral_indicator_one hS]
      refine lintegral_mono fun z ↦ ?_
      by_cases hz : typPair f n τ (fun t ↦ (z t).1) (fun t ↦ (z t).2)
      · rw [indicator_of_mem hz, Pi.one_apply]
        have hle1 : 1 ≤ τ⁻¹ * ∏ t : Fin n, f (z t).1 (z t).2 := by
          rw [inv_mul_eq_div, one_le_div (hτ_eq ▸ Real.exp_pos _)]; exact hz.2.le
        simpa using ENNReal.ofReal_le_ofReal hle1
      · rw [indicator_of_notMem hz]; simp
    have h_single : ∫⁻ p : α × β, ENNReal.ofReal (f p.1 p.2) ∂π = 1 := by
      rw [show π = μ ⊗ₘ Kernel.const α ν from Measure.compProd_const.symm,
        Measure.lintegral_compProd (f := fun p : α × β ↦ ENNReal.ofReal (f p.1 p.2))
          hf_meas.ennreal_ofReal]
      have hae : ∀ᵐ a ∂μ, ∫⁻ b, ENNReal.ofReal (f a b) ∂(Kernel.const α ν a) = 1 := by
        filter_upwards [h_wd] with a ha
        simpa [Kernel.const_apply, withDensity_apply _ .univ] using
          congrArg (fun m : Measure β ↦ m Set.univ) ha
      rw [lintegral_congr_ae hae]; simp
    have h_pw : ∀ z : Fin n → α × β,
        ENNReal.ofReal (τ⁻¹ * ∏ t : Fin n, f (z t).1 (z t).2) =
          ENNReal.ofReal τ⁻¹ * ∏ t : Fin n, ENNReal.ofReal (f (z t).1 (z t).2) := fun z ↦ by
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr (hτ_eq ▸ Real.exp_pos _).le),
        ENNReal.ofReal_prod_of_nonneg fun t _ ↦ hf_nn (z t).1 (z t).2]
    have h_prod_m : Measurable fun z : Fin n → α × β ↦
        ∏ t : Fin n, ENNReal.ofReal (f (z t).1 (z t).2) := Finset.measurable_prod Finset.univ
      fun t _ ↦ show Measurable ((fun p : α × β ↦ ENNReal.ofReal (f p.1 p.2)) ∘
        fun z : Fin n → α × β ↦ z t) from hf_meas.ennreal_ofReal.comp (measurable_pi_apply t)
    refine h_set_le.trans_eq ?_
    simp_rw [h_pw]
    rw [lintegral_const_mul (ENNReal.ofReal τ⁻¹) h_prod_m,
      TauCeti.lintegral_fintype_prod_eq_prod _
        (f := fun _ : Fin n ↦ fun p : α × β ↦ ENNReal.ofReal (f p.1 p.2))
        (fun _ ↦ hf_meas.ennreal_ofReal)]
    simp [h_single, hτ_eq, Real.exp_neg]
  have h_eq_toReal :
      ∫ x', ∫ x, (productKernel κ n x).real {y | typPair f n τ x' y} ∂μn ∂μn =
        (∫⁻ x', νn {y | typPair f n τ x' y} ∂μn).toReal := by
    have hm_inner : ∀ x', ∫ x, (productKernel κ n x).real {y | typPair f n τ x' y} ∂μn =
        (νn {y | typPair f n τ x' y}).toReal := fun x' ↦ by
      rw [← h_inner_lint x']
      exact integral_toReal ((productKernel κ n).measurable_coe
        (hT_joint.preimage (measurable_const.prodMk measurable_id))).aemeasurable
        (.of_forall fun _ ↦ measure_lt_top _ _)
    simp_rw [hm_inner]
    exact integral_toReal
      ((Kernel.const (Fin n → α) νn).measurable_kernel_prodMk_left hT_joint).aemeasurable
      (.of_forall fun _ ↦ measure_lt_top _ _)
  rw [h_eq_fubini, h_eq_toReal, h_outer_lint]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h_markov_lint).trans_eq
    (ENNReal.toReal_ofReal (Real.exp_pos _).le)

private lemma randomCoding_err_bound_per_n {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ]
    (ν : Measure β) [IsProbabilityMeasure ν] (f : α → β → ℝ)
    (hf_meas : Measurable (Function.uncurry f)) (hf_nn : ∀ a b, 0 ≤ f a b)
    (h_wd : ∀ᵐ a ∂μ, ν.withDensity (fun b ↦ ENNReal.ofReal (f a b)) = κ a)
    (hν_eq : ν = κ ∘ₘ μ) (h_pos : ∀ᵐ p ∂(μ ⊗ₘ κ), 0 < f p.1 p.2)
    (n M : ℕ) (hn : 1 ≤ n) (hM_pos : 1 ≤ M) (I δ τ : ℝ) (hδ : 0 < δ)
    (hτ_eq : τ = Real.exp ((n : ℝ) * (I - δ / 2)))
    (hnM : (M : ℝ) ≤ Real.exp ((n : ℝ) * (I - δ)))
    [∀ x y, Decidable (typPair f n τ x y)]
    (dec : (Fin M → Fin n → α) → (Fin n → β) → Fin M)
    (hdec_meas : Measurable (Function.uncurry dec))
    (hdec_def : ∀ c y, dec c y =
      ((List.finRange M).find? (fun m ↦ decide (typPair f n τ (c m) y))).getD ⟨0, hM_pos⟩) :
    ∫ c : Fin M → Fin n → α,
        ((M : ℝ)⁻¹ * ∑ m : Fin M, (productKernel κ n (c m)).real {y | dec c y ≠ m})
        ∂(Measure.pi fun _ : Fin M ↦ Measure.pi fun _ : Fin n ↦ μ) ≤
      (Measure.pi fun _ : Fin n ↦ μ ⊗ₘ κ).real
          {z | δ / 4 < |(∑ t : Fin n, Real.log (f (z t).1 (z t).2)) / n - I|} +
        Real.exp (-((n : ℝ) * (δ / 2))) := by
  classical
  let μn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ μ
  let ρn : Measure (Fin n → α × β) := Measure.pi fun _ : Fin n ↦ μ ⊗ₘ κ
  let C_law : Measure (Fin M → Fin n → α) := Measure.pi fun _ : Fin M ↦ μn
  have hT_joint := measurableSet_typPair hf_meas n τ
  have h_union : ∀ (c : Fin M → Fin n → α) (m : Fin M),
      {y : Fin n → β | dec c y ≠ m} ⊆
        {y | ¬ typPair f n τ (c m) y} ∪
          ⋃ m' ∈ Finset.univ.erase m, {y | typPair f n τ (c m') y} := by
    intro c m y hy; by_contra hnot
    simp only [mem_union, mem_iUnion, Finset.mem_erase, not_or, not_exists] at hnot
    have hm : typPair f n τ (c m) y := not_not.mp hnot.1
    have hfind_ne : (List.finRange M).find? (fun k ↦ decide (typPair f n τ (c k) y)) ≠ none := by
      intro hnone; have := List.find?_eq_none.mp hnone m (List.mem_finRange m); simp [hm] at this
    obtain ⟨m', hm'⟩ := Option.ne_none_iff_exists'.mp hfind_ne
    have hm'_eq : m' = m := by_contra fun hne ↦
      hnot.2 m' ⟨hne, Finset.mem_univ _⟩ (by simpa using List.find?_some hm')
    apply hy; rw [hdec_def, hm', hm'_eq, Option.getD_some]
  have h_meas_err : ∀ m : Fin M, Measurable fun c : Fin M → Fin n → α ↦
      (productKernel κ n (c m)).real {y | dec c y ≠ m} := fun m ↦ by
    have hS_m : MeasurableSet {q : (Fin M → Fin n → α) × (Fin n → β) | dec q.1 q.2 ≠ m} :=
      ((measurableSet_singleton m).compl).preimage hdec_meas
    simpa [measureReal_def, Kernel.comap_apply] using
      (((productKernel κ n).comap (fun c ↦ c m)
        (measurable_pi_apply m)).measurable_kernel_prodMk_left hS_m).ennreal_toReal
  have h_meas_miss : Measurable fun x : Fin n → α ↦
      (productKernel κ n x).real {y | ¬ typPair f n τ x y} :=
    ((productKernel κ n).measurable_kernel_prodMk_left hT_joint.compl).ennreal_toReal
  have h_meas_false := measurable_prod_typPair_real κ hf_meas n τ
  have hint_err : ∀ m : Fin M, Integrable (fun c ↦
      (productKernel κ n (c m)).real {y | dec c y ≠ m}) C_law := fun m ↦
    integrable_nonneg_le_const C_law (h_meas_err m) 1
      (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_le_one)
  have h_m_bound : ∀ m : Fin M,
      ∫ c, (productKernel κ n (c m)).real {y | dec c y ≠ m} ∂C_law ≤
        ρn.real {z | δ / 4 < |(∑ t : Fin n, Real.log (f (z t).1 (z t).2)) / n - I|} +
          Real.exp (-((n : ℝ) * (δ / 2))) := by
    intro m
    have h_c_le : ∀ c : Fin M → Fin n → α,
        (productKernel κ n (c m)).real {y | dec c y ≠ m} ≤
          (productKernel κ n (c m)).real {y | ¬ typPair f n τ (c m) y} +
            ∑ m' ∈ Finset.univ.erase m,
              (productKernel κ n (c m)).real {y | typPair f n τ (c m') y} := fun c ↦
      (measureReal_mono (h_union c m)).trans <| (measureReal_union_le _ _).trans <| by
        gcongr; exact measureReal_biUnion_finset_le _ _
    have hint_miss : Integrable (fun c : Fin M → Fin n → α ↦
        (productKernel κ n (c m)).real {y | ¬ typPair f n τ (c m) y}) C_law :=
      integrable_nonneg_le_const C_law (h_meas_miss.comp (measurable_pi_apply m)) 1
        (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_le_one)
    have hm_pair : ∀ m' : Fin M, Measurable fun c : Fin M → Fin n → α ↦ (c m, c m') :=
      fun m' ↦ (measurable_pi_apply m).prodMk (measurable_pi_apply m')
    have hint_false : ∀ m' : Fin M, Integrable (fun c ↦
        (productKernel κ n (c m)).real {y | typPair f n τ (c m') y}) C_law := fun m' ↦
      integrable_nonneg_le_const C_law (h_meas_false.comp (hm_pair m')) 1
        (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_le_one)
    have hint_sum : Integrable (fun c : Fin M → Fin n → α ↦
        (productKernel κ n (c m)).real {y | ¬ typPair f n τ (c m) y} +
          ∑ m' ∈ Finset.univ.erase m,
            (productKernel κ n (c m)).real {y | typPair f n τ (c m') y}) C_law :=
      hint_miss.add (integrable_finsetSum (Finset.univ.erase m) fun m' _ ↦ hint_false m')
    calc ∫ c, (productKernel κ n (c m)).real {y | dec c y ≠ m} ∂C_law
        ≤ (∫ c, (productKernel κ n (c m)).real {y | ¬ typPair f n τ (c m) y} ∂C_law) +
            ∑ m' ∈ Finset.univ.erase m,
              ∫ c, (productKernel κ n (c m)).real {y | typPair f n τ (c m') y} ∂C_law := by
          refine (integral_mono (hint_err m) hint_sum h_c_le).trans_eq ?_
          rw [integral_add hint_miss
              (integrable_finsetSum (Finset.univ.erase m) fun m' _ ↦ hint_false m'),
            integral_finsetSum (Finset.univ.erase m) fun m' _ ↦ hint_false m']
      _ ≤ ρn.real {z | δ / 4 < |(∑ t : Fin n, Real.log (f (z t).1 (z t).2)) / n - I|} +
            ∑ _m' ∈ Finset.univ.erase m, Real.exp (-((n : ℝ) * (I - δ / 2))) := by
          gcongr with m' hm'
          · rw [integral_comp_eval (μ := fun _ : Fin M ↦ μn) h_meas_miss.aestronglyMeasurable]
            exact randomCoding_miss_bound μ κ f hf_meas h_pos n hn I δ τ hδ hτ_eq
          · exact randomCoding_wrong_bound μ κ ν f hf_meas hf_nn h_wd hν_eq n M I δ τ hτ_eq m m'
              (Finset.ne_of_mem_erase hm')
      _ ≤ ρn.real {z | δ / 4 < |(∑ t : Fin n, Real.log (f (z t).1 (z t).2)) / n - I|} +
            (M : ℝ) * Real.exp (-((n : ℝ) * (I - δ / 2))) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          gcongr; exact Nat.cast_le.mpr (Nat.pred_le M)
      _ ≤ ρn.real {z | δ / 4 < |(∑ t : Fin n, Real.log (f (z t).1 (z t).2)) / n - I|} +
            Real.exp (-((n : ℝ) * (δ / 2))) := by
          gcongr
          calc (M : ℝ) * Real.exp (-((n : ℝ) * (I - δ / 2)))
              ≤ Real.exp ((n : ℝ) * (I - δ)) * Real.exp (-((n : ℝ) * (I - δ / 2))) := by gcongr
            _ = Real.exp (-((n : ℝ) * (δ / 2))) := by rw [← Real.exp_add]; congr 1; ring
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hM_pos)
  calc ∫ c, ((M : ℝ)⁻¹ * ∑ m : Fin M, (productKernel κ n (c m)).real {y | dec c y ≠ m}) ∂C_law
      = (M : ℝ)⁻¹ * ∑ m : Fin M, ∫ c, (productKernel κ n (c m)).real {y | dec c y ≠ m} ∂C_law := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun m _ ↦ hint_err m]
    _ ≤ (M : ℝ)⁻¹ * ∑ _m : Fin M,
          (ρn.real {z | δ / 4 < |(∑ t : Fin n, Real.log (f (z t).1 (z t).2)) / n - I|} +
            Real.exp (-((n : ℝ) * (δ / 2)))) := by gcongr with m; exact h_m_bound m
    _ = ρn.real {z | δ / 4 < |(∑ t : Fin n, Real.log (f (z t).1 (z t).2)) / n - I|} +
          Real.exp (-((n : ℝ) * (δ / 2))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ hM_ne]

/-- **General-alphabet random-coding channel coding theorem**: if `μ ⊗ₘ κ` has finite mutual
information `I = (mutualInfo (μ ⊗ₘ κ)).toReal` and `M n ≤ exp (n * (I - δ))` eventually with
`δ > 0`, then there exist measurable decoders `dec n` achieving vanishing expected average error
probability under the random codebook `Measure.pi fun _ : Fin (M n) ↦ Measure.pi fun _ ↦ μ`. -/
theorem exists_random_coding_decoder_tendsto {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    {μ : Measure α} [IsProbabilityMeasure μ] {κ : Kernel α β} [IsMarkovKernel κ]
    (hfin : mutualInfo (μ ⊗ₘ κ) ≠ ∞)
    {M : ℕ → ℕ} (hM_pos : ∀ n, 1 ≤ M n) {δ : ℝ} (hδ : 0 < δ)
    (hM : ∀ᶠ n : ℕ in atTop,
      (M n : ℝ) ≤ Real.exp ((n : ℝ) * ((mutualInfo (μ ⊗ₘ κ)).toReal - δ))) :
    ∃ dec : ∀ n, (Fin (M n) → Fin n → α) → (Fin n → β) → Fin (M n),
      (∀ n, Measurable (Function.uncurry (dec n))) ∧
      Tendsto (fun n : ℕ ↦
          ∫ c : Fin (M n) → Fin n → α,
            ((M n : ℝ)⁻¹ * ∑ m : Fin (M n), (productKernel κ n (c m)).real {y | dec n c y ≠ m})
            ∂(Measure.pi fun _ : Fin (M n) ↦ Measure.pi fun _ : Fin n ↦ μ))
        atTop (𝓝 0) := by
  classical
  let ν : Measure β := κ ∘ₘ μ
  let f : α → β → ℝ := fun a b ↦ (κ.rnDeriv (Kernel.const α ν) a b).toReal
  obtain ⟨hf_meas, hf_nn, h_wd, h_pos, h_log_int, h_log_mean⟩ :=
    kernel_rnDeriv_density_props μ κ hfin
  let I : ℝ := (mutualInfo (μ ⊗ₘ κ)).toReal
  let τ : ℕ → ℝ := fun n ↦ Real.exp ((n : ℝ) * (I - δ / 2))
  let dec : ∀ n, (Fin (M n) → Fin n → α) → (Fin n → β) → Fin (M n) := fun n c y ↦
    ((List.finRange (M n)).find? (fun m ↦ decide (typPair f n (τ n) (c m) y))).getD ⟨0, hM_pos n⟩
  have hdec_meas : ∀ n, Measurable (Function.uncurry (dec n)) := fun n ↦
    randomCoding_dec_measurable hf_meas n (M n) (hM_pos n) (τ n)
  refine ⟨dec, hdec_meas, ?_⟩
  have hwlln := tendsto_measureReal_average_pi_of_integrable h_log_int (ε := δ / 4) (by linarith)
  rw [h_log_mean] at hwlln
  have hexp_tendsto : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) * (δ / 2)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp <|
      tendsto_neg_atTop_atBot.comp ((tendsto_natCast_atTop_atTop).atTop_mul_const (by linarith))
  have hsum_tendsto : Tendsto (fun n : ℕ ↦
      (Measure.pi fun _ : Fin n ↦ μ ⊗ₘ κ).real
          {z | δ / 4 < |(∑ t : Fin n, Real.log (f (z t).1 (z t).2)) / n - I|} +
        Real.exp (-((n : ℝ) * (δ / 2)))) atTop (𝓝 0) := by simpa using hwlln.add hexp_tendsto
  have h_err_le : ∀ᶠ n : ℕ in atTop,
      (∫ c : Fin (M n) → Fin n → α,
          ((M n : ℝ)⁻¹ * ∑ m : Fin (M n), (productKernel κ n (c m)).real {y | dec n c y ≠ m})
          ∂(Measure.pi fun _ : Fin (M n) ↦ Measure.pi fun _ : Fin n ↦ μ)) ≤
        (Measure.pi fun _ : Fin n ↦ μ ⊗ₘ κ).real
            {z | δ / 4 < |(∑ t : Fin n, Real.log (f (z t).1 (z t).2)) / n - I|} +
          Real.exp (-((n : ℝ) * (δ / 2))) :=
    (eventually_ge_atTop 1).mp <| hM.mono fun n hnM hn ↦
      randomCoding_err_bound_per_n μ κ ν f hf_meas hf_nn h_wd rfl h_pos n (M n) hn (hM_pos n)
        I δ (τ n) hδ rfl hnM (dec n) (hdec_meas n) (fun _ _ ↦ rfl)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tendsto
    (.of_forall fun n ↦ integral_nonneg fun c ↦ mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)) h_err_le

/-- **Singleton-codebook random-coding error**: when `M n = 1` for every `n`, the trivial
constant decoder `dec n _ _ := ⟨0, ...⟩` is jointly measurable and attains exact zero error
probability for every `n`. -/
theorem random_coding_singleton_error_zero {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (κ : Kernel α β) [IsMarkovKernel κ]
    {M : ℕ → ℕ} (hM : ∀ n, M n = 1) :
    let dec : ∀ n, (Fin (M n) → Fin n → α) → (Fin n → β) → Fin (M n) :=
      fun n _ _ ↦ ⟨0, (hM n).symm ▸ Nat.zero_lt_one⟩
    (∀ n, Measurable (Function.uncurry (dec n))) ∧
    (∀ n : ℕ,
      ∫ c : Fin (M n) → Fin n → α,
        ((M n : ℝ)⁻¹ * ∑ m : Fin (M n), (productKernel κ n (c m)).real {y | dec n c y ≠ m})
        ∂(Measure.pi fun _ : Fin (M n) ↦ Measure.pi fun _ : Fin n ↦ μ) = 0) ∧
    Tendsto (fun n : ℕ ↦
        ∫ c : Fin (M n) → Fin n → α,
          ((M n : ℝ)⁻¹ * ∑ m : Fin (M n), (productKernel κ n (c m)).real {y | dec n c y ≠ m})
          ∂(Measure.pi fun _ : Fin (M n) ↦ Measure.pi fun _ : Fin n ↦ μ))
      atTop (𝓝 0) := by
  intro dec
  have hzero : ∀ (n : ℕ) (c : Fin (M n) → Fin n → α) (m : Fin (M n)),
      {y : Fin n → β | dec n c y ≠ m} = ∅ := by
    intro n c m; ext y; change (dec n c y ≠ m) ↔ False
    refine ⟨fun hne ↦ hne ?_, False.elim⟩
    ext; have hm : m.val < 1 := hM n ▸ m.isLt; simp only [dec]; omega
  refine ⟨fun _ ↦ measurable_const, fun n ↦ by simp [hzero n], ?_⟩
  exact tendsto_const_nhds.congr' (.of_forall fun n ↦ by simp [hzero n])

end RandomCoding

/-! ### 5. Non-Vacuity Witnesses on `Bool` -/

section Witnesses

private lemma bool_id_mutualInfo_props :
    mutualInfo (uniformBoolMeasure ⊗ₘ (Kernel.id : Kernel Bool Bool)) ≠ ∞ ∧
    (mutualInfo (uniformBoolMeasure ⊗ₘ (Kernel.id : Kernel Bool Bool))).toReal = Real.log 2 := by
  have hmi : mutualInfo (uniformBoolMeasure ⊗ₘ (Kernel.id : Kernel Bool Bool)) =
      ENNReal.ofReal (Real.log 2) := by
    rw [Measure.compProd_id]
    change mutualInfo (uniformBoolMeasure.map fun a ↦ (a, a)) = _
    rw [← diagonalBoolMeasure_def, mutualInfo_diagonalBoolMeasure]
  exact ⟨hmi ▸ ENNReal.ofReal_ne_top, hmi ▸ ENNReal.toReal_ofReal (Real.log_nonneg one_le_two)⟩

/-- Soft-covering witness on `Bool`: the identity channel `Kernel.id : Kernel Bool Bool` with
uniform binary input `uniformBoolMeasure` has mutual information `log 2`, and at rate
`log 2 + 1 / 2` its codebook-averaged normalized total-variation distance to the uniform product
output law vanishes as `n → ∞`. -/
theorem softCovering_id_bool_witness :
    let M : ℕ → ℕ := fun n ↦ Nat.ceil (Real.exp ((n : ℝ) * (Real.log 2 + 1 / 2)))
    (∀ n, 1 ≤ M n) ∧
    Tendsto (fun n : ℕ ↦
        ∫ c : Fin (M n) → Fin n → Bool,
          probTvDist (uniformMixture Finset.univ fun m ↦
              productKernel (Kernel.id : Kernel Bool Bool) n (c m))
            (Measure.pi fun _ : Fin n ↦ (Kernel.id : Kernel Bool Bool) ∘ₘ uniformBoolMeasure)
          ∂(Measure.pi fun _ : Fin (M n) ↦ Measure.pi fun _ : Fin n ↦ uniformBoolMeasure))
      atTop (𝓝 0) := by
  intro M
  obtain ⟨hfin, htoReal⟩ := bool_id_mutualInfo_props
  have hM_pos : ∀ n, 1 ≤ M n := fun n ↦ Nat.one_le_ceil_iff.mpr (Real.exp_pos _)
  exact ⟨hM_pos, soft_covering_pi hfin hM_pos (δ := 1 / 2) (by norm_num)
    (.of_forall fun n ↦ by rw [htoReal]; exact Nat.le_ceil _)⟩

/-- Random-coding decoding witness on `Bool`: for the noiseless binary channel
`Kernel.id : Kernel Bool Bool` with uniform input `uniformBoolMeasure` (`I = log 2 > 0`), at rate
`(3 / 4) * log 2 < log 2` there exist measurable decoders whose random-codebook error probability
converges to `0`. -/
theorem randomCoding_id_bool_witness :
    let δ : ℝ := Real.log 2 / 4
    let M : ℕ → ℕ := fun n ↦ Nat.floor (Real.exp ((n : ℝ) * (Real.log 2 - δ)))
    0 < δ ∧ (∀ n, 1 ≤ M n) ∧
    ∃ dec : ∀ n, (Fin (M n) → Fin n → Bool) → (Fin n → Bool) → Fin (M n),
      (∀ n, Measurable (Function.uncurry (dec n))) ∧
      Tendsto (fun n : ℕ ↦
          ∫ c : Fin (M n) → Fin n → Bool,
            ((M n : ℝ)⁻¹ * ∑ m : Fin (M n),
              (productKernel (Kernel.id : Kernel Bool Bool) n (c m)).real {y | dec n c y ≠ m})
            ∂(Measure.pi fun _ : Fin (M n) ↦ Measure.pi fun _ : Fin n ↦ uniformBoolMeasure))
        atTop (𝓝 0) := by
  intro δ M
  have hδ : 0 < δ := by
    simpa [δ] using div_pos (Real.log_pos one_lt_two) (by norm_num : (0 : ℝ) < 4)
  have hrate_nn : 0 ≤ Real.log 2 - δ := by
    rw [show Real.log 2 - δ = 3 / 4 * Real.log 2 by simp [δ]; ring]
    exact mul_nonneg (by norm_num) (Real.log_nonneg one_le_two)
  have hM_pos : ∀ n, 1 ≤ M n := fun n ↦
    Nat.le_floor (by simpa using Real.one_le_exp (mul_nonneg (Nat.cast_nonneg n) hrate_nn))
  obtain ⟨hfin, htoReal⟩ := bool_id_mutualInfo_props
  exact ⟨hδ, hM_pos, exists_random_coding_decoder_tendsto hfin hM_pos hδ
    (.of_forall fun n ↦ by rw [htoReal]; exact Nat.floor_le (Real.exp_pos _).le)⟩

/-- Zero-rate singleton-codebook witness on `Bool`: the completely noisy channel
`Kernel.const Bool uniformBoolMeasure` with input `uniformBoolMeasure` has mutual information `0`,
and its singleton codebook (`M n = 1`) achieves exact zero error for every blocklength `n`. -/
theorem randomCoding_const_bool_witness :
    mutualInfo (uniformBoolMeasure ⊗ₘ Kernel.const Bool uniformBoolMeasure) = 0 ∧
    let dec : ∀ n, (Fin 1 → Fin n → Bool) → (Fin n → Bool) → Fin 1 := fun _ _ _ ↦ 0
    (∀ n, Measurable (Function.uncurry (dec n))) ∧
    ∀ n : ℕ,
      ∫ c : Fin 1 → Fin n → Bool,
        ((1 : ℝ)⁻¹ * ∑ m : Fin 1,
          (productKernel (Kernel.const Bool uniformBoolMeasure) n (c m)).real {y | dec n c y ≠ m})
        ∂(Measure.pi fun _ : Fin 1 ↦ Measure.pi fun _ : Fin n ↦ uniformBoolMeasure) = 0 := by
  refine ⟨by rw [Measure.compProd_const, mutualInfo_prod], ?_⟩
  obtain ⟨hmeas, _, _⟩ := random_coding_singleton_error_zero uniformBoolMeasure
    (Kernel.const Bool uniformBoolMeasure) (M := fun _ ↦ 1) (fun _ ↦ rfl)
  exact ⟨hmeas, by simp⟩

end Witnesses

end InformationTheory
