/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import TauCeti.InformationTheory.KullbackLeibler.ChainRule
public import TauCeti.Probability.Kernel.Composition.Power

import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Post-Processing Disintegration Chain Rule and Finite-Horizon Markov Path KL

This module establishes the measure-theoretic Kullback–Leibler chain rule under an arbitrary
measurable post-processing map $T : \mathcal{Z} \to \mathcal{Y}$ on standard Borel spaces,
together with the mixture Jensen residual identity for Markov kernels and the $H$-step path-space
KL chain rule for finite-horizon Markov chains.

## Main declarations

- `InformationTheory.klDiv_map_prodMk_left_eq`: invariance of `klDiv` under graph embeddings
  $z \mapsto (T(z), z)$.
- `InformationTheory.klDiv_eq_klDiv_map_add_lintegral_condKernel`: disintegration chain rule
  $D(\mu \Vert \nu) = D(T_\# \mu \Vert T_\# \nu) + \mathbb{E}_{T_\# \mu}[D(\mu(\cdot \mid T=y)
  \Vert \nu(\cdot \mid T=y))]$.
- `InformationTheory.klDiv_eq_klDiv_map_iff`: equality condition characterizing fiberwise equality.
- `InformationTheory.condFiberKernel`,
  `InformationTheory.measurable_lintegral_klDiv_condFiberKernel`,
  `InformationTheory.klDiv_kernel_eq_klDiv_map_add_lintegral`: measurable kernel-indexed conditional
  fibers and pointwise decomposition.
- `InformationTheory.lintegral_klDiv_eq_klDiv_comp_add_lintegral`,
  `InformationTheory.klDiv_comp_le_lintegral_klDiv`,
  `InformationTheory.lintegral_klDiv_eq_klDiv_comp_iff`: mixture Jensen identity for Markov kernels
  identifying the exact nonnegative slack via reverse conditional kernels.
- `InformationTheory.markovPathMeasure`, `InformationTheory.map_eval_markovPathMeasure`,
  `InformationTheory.map_eval_markovPathMeasure_of_invariant`,
  `InformationTheory.klDiv_markovPathMeasure_eq_sum`,
  `InformationTheory.klDiv_markovPathMeasure_same_invariant`: finite-horizon Markov path law and its
  $H$-step KL chain rule.

## References

* Yusuke Hayashi, *Lost and Found in Translation: Variational Diagnostics for Neural Codebook
  Channels*, arXiv:2605.18846 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace InformationTheory

section PostProcessing

variable {𝓩 𝓨 : Type*} [MeasurableSpace 𝓩] [MeasurableSpace 𝓨]

/-- Embedding a space `𝓩` as the graph `z ↦ (T z, z)` preserves relative entropy identically for
any measurable map `T : 𝓩 → 𝓨`. -/
theorem klDiv_map_prodMk_left_eq (μ ν : Measure 𝓩) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {T : 𝓩 → 𝓨} (hT : Measurable T) :
    klDiv (μ.map fun z ↦ (T z, z)) (ν.map fun z ↦ (T z, z)) = klDiv μ ν := by
  have hm : Measurable (fun z ↦ (T z, z)) := hT.prodMk measurable_id
  refine le_antisymm (klDiv_map_le μ ν hm) ?_
  have hrec (ρ : Measure 𝓩) : (ρ.map fun z ↦ (T z, z)).map Prod.snd = ρ := by
    rw [Measure.map_map measurable_snd hm, show (Prod.snd ∘ fun z ↦ (T z, z)) = id from rfl,
      Measure.map_id]
  conv_lhs => rw [← hrec μ, ← hrec ν]
  exact klDiv_map_le _ _ measurable_snd

private lemma fst_map_prodMk (μ : Measure 𝓩) {T : 𝓩 → 𝓨} (hT : Measurable T) :
    (μ.map fun z ↦ (T z, z)).fst = μ.map T :=
  Measure.fst_map_prodMk hT measurable_id

section StandardBorel

variable [StandardBorelSpace 𝓩] [Nonempty 𝓩]

/-- **KL chain rule under disintegration**: for finite measures `μ, ν` on a standard Borel
space `𝓩` and any measurable post-processing `T : 𝓩 → 𝓨`, `klDiv μ ν` decomposes into the
pushforward divergence `klDiv (μ.map T) (ν.map T)` plus the averaged conditional divergence along
fibers of `T`. -/
theorem klDiv_eq_klDiv_map_add_lintegral_condKernel (μ ν : Measure 𝓩)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {T : 𝓩 → 𝓨} (hT : Measurable T) :
    klDiv μ ν = klDiv (μ.map T) (ν.map T) +
      ∫⁻ y, klDiv ((μ.map fun z ↦ (T z, z)).condKernel y)
        ((ν.map fun z ↦ (T z, z)).condKernel y) ∂(μ.map T) := by
  rw [← klDiv_map_prodMk_left_eq μ ν hT, TauCeti.klDiv_eq_klDiv_fst_add_lintegral_condKernel,
    fst_map_prodMk μ hT, fst_map_prodMk ν hT]

/-- When `klDiv (μ.map T) (ν.map T)` is finite, `klDiv μ ν = klDiv (μ.map T) (ν.map T)` holds if
and only if the conditional distributions given `T = y` agree `(μ.map T)`-almost everywhere. -/
theorem klDiv_eq_klDiv_map_iff {μ ν : Measure 𝓩} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {T : 𝓩 → 𝓨} (hT : Measurable T) (hfin : klDiv (μ.map T) (ν.map T) ≠ ∞) :
    klDiv μ ν = klDiv (μ.map T) (ν.map T) ↔
      ∀ᵐ y ∂(μ.map T), (μ.map fun z ↦ (T z, z)).condKernel y =
        (ν.map fun z ↦ (T z, z)).condKernel y := by
  rw [← klDiv_map_prodMk_left_eq μ ν hT]
  have hfin' : klDiv (μ.map fun z ↦ (T z, z)).fst (ν.map fun z ↦ (T z, z)).fst ≠ ∞ := by
    rwa [fst_map_prodMk μ hT, fst_map_prodMk ν hT]
  have hiff := TauCeti.klDiv_eq_klDiv_fst_iff
    (ρ := μ.map fun z ↦ (T z, z)) (σ := ν.map fun z ↦ (T z, z)) hfin'
  rwa [fst_map_prodMk μ hT, fst_map_prodMk ν hT] at hiff

end StandardBorel

section KernelFamily

variable {𝓧 : Type*} [MeasurableSpace 𝓧]
  [MeasurableSpace.CountableOrCountablyGenerated 𝓧 𝓨]
  [StandardBorelSpace 𝓩] [Nonempty 𝓩]

/-- Jointly measurable conditional fiber kernel `(x, y) ↦ κ(· | x, T = y)` associated to a Markov
kernel `κ : Kernel 𝓧 𝓩` and a map `T : 𝓩 → 𝓨`. -/
noncomputable def condFiberKernel (κ : Kernel 𝓧 𝓩) [IsMarkovKernel κ]
    (T : 𝓩 → 𝓨) : Kernel (𝓧 × 𝓨) 𝓩 :=
  ProbabilityTheory.Kernel.condKernel (κ.map (fun z ↦ (T z, z)))

lemma condFiberKernel_def (κ : Kernel 𝓧 𝓩) [IsMarkovKernel κ]
    (T : 𝓩 → 𝓨) :
    condFiberKernel κ T = ProbabilityTheory.Kernel.condKernel (κ.map (fun z ↦ (T z, z))) := by
  rfl

/-- The conditional fiber kernel `condFiberKernel κ T` is a Markov kernel. -/
instance instIsMarkovKernelCondFiberKernel (κ : Kernel 𝓧 𝓩) [IsMarkovKernel κ]
    (T : 𝓩 → 𝓨) : IsMarkovKernel (condFiberKernel κ T) := by
  rw [condFiberKernel_def]
  infer_instance

/-- The integrated conditional fiber divergence `x ↦ ∫⁻ y, klDiv (condFiberKernel κ T (x, y))
(condFiberKernel η T (x, y)) ∂((κ x).map T)` is measurable in `x`. -/
theorem measurable_lintegral_klDiv_condFiberKernel (κ η : Kernel 𝓧 𝓩)
    [IsMarkovKernel κ] [IsMarkovKernel η] {T : 𝓩 → 𝓨} (hT : Measurable T) :
    Measurable fun x ↦ ∫⁻ y,
      klDiv (condFiberKernel κ T (x, y)) (condFiberKernel η T (x, y)) ∂((κ x).map T) := by
  have hm : Measurable fun p : 𝓧 × 𝓨 ↦
      klDiv (condFiberKernel κ T p) (condFiberKernel η T p) :=
    Kernel.measurable_klDiv (condFiberKernel κ T) (condFiberKernel η T)
  have hpush : ∀ x : 𝓧, (κ x).map T = (κ.map T) x := fun x ↦ by
    rw [Kernel.map_apply _ hT]
  simp_rw [hpush]
  exact Measurable.lintegral_kernel_prod_right hm

private lemma kernel_compProd_condFiber (κ : Kernel 𝓧 𝓩) [IsMarkovKernel κ]
    {T : 𝓩 → 𝓨} (hT : Measurable T) (x : 𝓧) :
    ((κ x).map T) ⊗ₘ ((condFiberKernel κ T).comap (fun y ↦ (x, y))
      measurable_prodMk_left) = (κ x).map (fun z ↦ (T z, z)) := by
  have hinst : (κ.map (fun z ↦ (T z, z))).IsCondKernel (condFiberKernel κ T) := by
    rw [condFiberKernel_def]
    infer_instance
  have hdis := ProbabilityTheory.Kernel.disintegrate
    (κ := κ.map (fun z ↦ (T z, z))) (κCond := condFiberKernel κ T)
  have hm : Measurable (fun z ↦ (T z, z)) := hT.prodMk measurable_id
  have hfst : Measure.map Prod.fst ((κ x).map (fun z ↦ (T z, z))) = (κ x).map T := by
    rw [Measure.map_map measurable_fst hm]
    rfl
  ext s hs
  calc (((κ x).map T) ⊗ₘ ((condFiberKernel κ T).comap (fun y ↦ (x, y))
          measurable_prodMk_left)) s
    _ = ∫⁻ y, condFiberKernel κ T (x, y) (Prod.mk y ⁻¹' s) ∂((κ x).map T) := by
      rw [Measure.compProd_apply hs]
      rfl
    _ = ((κ.map (fun z ↦ (T z, z))).fst ⊗ₖ condFiberKernel κ T) x s := by
      rw [Kernel.compProd_apply hs, Kernel.fst_apply, Kernel.map_apply _ hm, hfst]
    _ = ((κ x).map (fun z ↦ (T z, z))) s := by
      rw [hdis, Kernel.map_apply _ hm]

/-- **Kernel-indexed KL disintegration**: for Markov kernels `κ, η : Kernel 𝓧 𝓩` and measurable
`T : 𝓩 → 𝓨`, `klDiv (κ x) (η x)` decomposes cleanly using the jointly measurable fiber kernels
`condFiberKernel κ T` and `condFiberKernel η T`. -/
theorem klDiv_kernel_eq_klDiv_map_add_lintegral (κ η : Kernel 𝓧 𝓩)
    [IsMarkovKernel κ] [IsMarkovKernel η] {T : 𝓩 → 𝓨} (hT : Measurable T) (x : 𝓧) :
    klDiv (κ x) (η x) = klDiv ((κ x).map T) ((η x).map T) +
      ∫⁻ y, klDiv (condFiberKernel κ T (x, y)) (condFiberKernel η T (x, y))
        ∂((κ x).map T) := by
  rw [← klDiv_map_prodMk_left_eq (κ x) (η x) hT,
    ← kernel_compProd_condFiber κ hT x, ← kernel_compProd_condFiber η hT x,
    TauCeti.klDiv_compProd_eq_add_lintegral]
  simp [Kernel.comap_apply]

end KernelFamily

end PostProcessing

section MixtureJensen

variable {𝓧 𝓨 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]

/-- **Kernel mixture KL contraction (Jensen inequality)**: for any finite measure `μ` and Markov
kernels `κ, η : Kernel 𝓧 𝓨`, the relative entropy of the mixtures `κ ∘ₘ μ` and `η ∘ₘ μ` is at
most the `μ`-average of the pointwise kernel relative entropies. -/
theorem klDiv_comp_le_lintegral_klDiv (μ : Measure 𝓧) [IsFiniteMeasure μ]
    (κ η : Kernel 𝓧 𝓨) [IsMarkovKernel κ] [IsMarkovKernel η]
    [MeasurableSpace.CountableOrCountablyGenerated 𝓧 𝓨] :
    klDiv (κ ∘ₘ μ) (η ∘ₘ μ) ≤ ∫⁻ x, klDiv (κ x) (η x) ∂μ := by
  have hsnd (γ : Kernel 𝓧 𝓨) [IsMarkovKernel γ] : (μ ⊗ₘ γ).map Prod.snd = γ ∘ₘ μ := by
    rw [← Measure.snd, Measure.snd_compProd]
  rw [← hsnd κ, ← hsnd η, ← TauCeti.klDiv_compProd_right (μ := μ) (κ := κ) (η := η)]
  exact klDiv_map_le _ _ measurable_snd

/-- **Exact mixture Jensen residual identity**: when `𝓧` is nonempty standard Borel, the difference
between `∫⁻ x, klDiv (κ x) (η x) ∂μ` and `klDiv (κ ∘ₘ μ) (η ∘ₘ μ)` equals the averaged reverse
conditional KL divergence over `y ~ κ ∘ₘ μ`. -/
theorem lintegral_klDiv_eq_klDiv_comp_add_lintegral (μ : Measure 𝓧) [IsFiniteMeasure μ]
    [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [MeasurableSpace.CountableOrCountablyGenerated 𝓧 𝓨]
    (κ η : Kernel 𝓧 𝓨) [IsMarkovKernel κ] [IsMarkovKernel η] :
    ∫⁻ x, klDiv (κ x) (η x) ∂μ = klDiv (κ ∘ₘ μ) (η ∘ₘ μ) +
      ∫⁻ y, klDiv (((μ ⊗ₘ κ).map Prod.swap).condKernel y)
        (((μ ⊗ₘ η).map Prod.swap).condKernel y) ∂(κ ∘ₘ μ) := by
  have hswap (γ : Kernel 𝓧 𝓨) [IsMarkovKernel γ] :
      ((μ ⊗ₘ γ).map Prod.swap).fst = γ ∘ₘ μ := by
    rw [Measure.fst_map_swap, Measure.snd_compProd]
  have heq : klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) =
      klDiv ((μ ⊗ₘ κ).map Prod.swap) ((μ ⊗ₘ η).map Prod.swap) := by
    refine le_antisymm ?_ (klDiv_map_le _ _ measurable_swap)
    have hrec (ρ : Measure (𝓧 × 𝓨)) : (ρ.map Prod.swap).map Prod.swap = ρ := by
      rw [Measure.map_map measurable_swap measurable_swap]
      simp
    conv_lhs => rw [← hrec (μ ⊗ₘ κ), ← hrec (μ ⊗ₘ η)]
    exact klDiv_map_le _ _ measurable_swap
  rw [← TauCeti.klDiv_compProd_right (μ := μ) (κ := κ) (η := η), heq,
    TauCeti.klDiv_eq_klDiv_fst_add_lintegral_condKernel, hswap κ, hswap η]

/-- When `klDiv (κ ∘ₘ μ) (η ∘ₘ μ)` is finite, Jensen's inequality for mixtures holds with equality
if and only if the reverse conditional kernels of `μ ⊗ₘ κ` and `μ ⊗ₘ η` agree `(κ ∘ₘ μ)`-a.e. -/
theorem lintegral_klDiv_eq_klDiv_comp_iff {μ : Measure 𝓧} [IsFiniteMeasure μ]
    [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [MeasurableSpace.CountableOrCountablyGenerated 𝓧 𝓨]
    {κ η : Kernel 𝓧 𝓨} [IsMarkovKernel κ] [IsMarkovKernel η]
    (hfin : klDiv (κ ∘ₘ μ) (η ∘ₘ μ) ≠ ∞) :
    ∫⁻ x, klDiv (κ x) (η x) ∂μ = klDiv (κ ∘ₘ μ) (η ∘ₘ μ) ↔
      ∀ᵐ y ∂(κ ∘ₘ μ), ((μ ⊗ₘ κ).map Prod.swap).condKernel y =
        ((μ ⊗ₘ η).map Prod.swap).condKernel y := by
  rw [lintegral_klDiv_eq_klDiv_comp_add_lintegral]
  nth_rw 2 [← add_zero (klDiv (κ ∘ₘ μ) (η ∘ₘ μ))]
  rw [ENNReal.add_right_inj hfin,
    lintegral_eq_zero_iff (Kernel.measurable_klDiv _ _)]
  simp only [Filter.EventuallyEq, Pi.zero_apply, klDiv_eq_zero_iff]

end MixtureJensen

section MarkovPath

variable {𝓩 : Type*} [MeasurableSpace 𝓩]

private def snocEquiv (H : ℕ) : ((Fin (H + 1) → 𝓩) × 𝓩) ≃ᵐ (Fin (H + 2) → 𝓩) where
  toFun p := Fin.snoc (α := fun _ ↦ 𝓩) p.1 p.2
  invFun q := (Fin.init q, q (Fin.last (H + 1)))
  left_inv p := by
    ext i
    · simp
    · simp
  right_inv q := Fin.snoc_init_self q
  measurable_toFun := by
    change Measurable (fun x : (Fin (H + 1) → 𝓩) × 𝓩 ↦
      Fin.snoc (α := fun _ ↦ 𝓩) x.1 x.2)
    rw [measurable_pi_iff]
    intro i
    refine Fin.lastCases ?_ ?_ i
    · have : (fun x : (Fin (H + 1) → 𝓩) × 𝓩 ↦
          Fin.snoc (α := fun _ ↦ 𝓩) x.1 x.2 (Fin.last (H + 1))) = fun x ↦ x.2 := by
        ext x
        simp
      rw [this]
      exact measurable_snd
    · intro j
      have : (fun x : (Fin (H + 1) → 𝓩) × 𝓩 ↦
          Fin.snoc (α := fun _ ↦ 𝓩) x.1 x.2 j.castSucc) = fun x ↦ x.1 j := by
        ext x
        simp
      rw [this]
      exact (measurable_pi_apply j).comp measurable_fst
  measurable_invFun := by
    change Measurable (fun q : Fin (H + 2) → 𝓩 ↦ (Fin.init q, q (Fin.last (H + 1))))
    refine Measurable.prodMk ?_ (measurable_pi_apply (Fin.last (H + 1)))
    rw [measurable_pi_iff]
    intro i
    exact measurable_pi_apply (Fin.castSucc i)

private lemma measurable_snoc (H : ℕ) :
    Measurable (fun p : (Fin (H + 1) → 𝓩) × 𝓩 ↦
      Fin.snoc (α := fun _ ↦ 𝓩) p.1 p.2) :=
  (snocEquiv H).measurable

/-- Finite-horizon `H`-step Markov path law on `Fin (H + 1) → 𝓩` starting from initial law `μ₀`
and evolving under Markov transition kernel `κ : Kernel 𝓩 𝓩`. -/
noncomputable def markovPathMeasure (μ₀ : Measure 𝓩) (κ : Kernel 𝓩 𝓩) :
    (H : ℕ) → Measure (Fin (H + 1) → 𝓩)
  | 0 => μ₀.map fun z _ ↦ z
  | H + 1 =>
    ((markovPathMeasure μ₀ κ H) ⊗ₘ
      (κ.comap (fun p : Fin (H + 1) → 𝓩 ↦ p (Fin.last H))
        (measurable_pi_apply (Fin.last H)))).map
      (fun p ↦ Fin.snoc (α := fun _ ↦ 𝓩) p.1 p.2)

@[simp]
theorem markovPathMeasure_zero (μ₀ : Measure 𝓩) (κ : Kernel 𝓩 𝓩) :
    markovPathMeasure μ₀ κ 0 = μ₀.map fun z _ ↦ z := by
  rfl

/-- Unfolding equation for the `(H + 1)`-step Markov path measure obtained by appending one
transition under `κ` to the `H`-step path measure. -/
theorem markovPathMeasure_succ (μ₀ : Measure 𝓩) (κ : Kernel 𝓩 𝓩) (H : ℕ) :
    markovPathMeasure μ₀ κ (H + 1) =
      ((markovPathMeasure μ₀ κ H) ⊗ₘ
        (κ.comap (fun p : Fin (H + 1) → 𝓩 ↦ p (Fin.last H))
          (measurable_pi_apply (Fin.last H)))).map
        (fun p ↦ Fin.snoc (α := fun _ ↦ 𝓩) p.1 p.2) := by
  rfl

/-- The `H`-step Markov path measure `markovPathMeasure μ₀ κ H` is a probability measure whenever
`μ₀` is a probability measure and `κ` is a Markov kernel. -/
instance instIsProbabilityMeasureMarkovPathMeasure (μ₀ : Measure 𝓩) [IsProbabilityMeasure μ₀]
    (κ : Kernel 𝓩 𝓩) [IsMarkovKernel κ] :
    ∀ H : ℕ, IsProbabilityMeasure (markovPathMeasure μ₀ κ H)
  | 0 => by
    rw [markovPathMeasure_zero]
    have _ : Measurable (fun (z : 𝓩) (_ : Fin 1) ↦ z) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_id
    infer_instance
  | H + 1 => by
    have := instIsProbabilityMeasureMarkovPathMeasure μ₀ κ H
    rw [markovPathMeasure_succ]
    have _ := (measurable_snoc H).aemeasurable (μ := (markovPathMeasure μ₀ κ H) ⊗ₘ
      (κ.comap (fun p : Fin (H + 1) → 𝓩 ↦ p (Fin.last H)) (measurable_pi_apply (Fin.last H))))
    infer_instance

/-- The `H`-step Markov path measure `markovPathMeasure μ₀ κ H` is a finite measure whenever
`μ₀` is a finite measure and `κ` is a Markov kernel. -/
instance instIsFiniteMeasureMarkovPathMeasure (μ₀ : Measure 𝓩) [IsFiniteMeasure μ₀]
    (κ : Kernel 𝓩 𝓩) [IsMarkovKernel κ] :
    ∀ H : ℕ, IsFiniteMeasure (markovPathMeasure μ₀ κ H)
  | 0 => by
    rw [markovPathMeasure_zero]
    have _ : Measurable (fun (z : 𝓩) (_ : Fin 1) ↦ z) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_id
    infer_instance
  | H + 1 => by
    have := instIsFiniteMeasureMarkovPathMeasure μ₀ κ H
    rw [markovPathMeasure_succ]
    have _ := (measurable_snoc H).aemeasurable (μ := (markovPathMeasure μ₀ κ H) ⊗ₘ
      (κ.comap (fun p : Fin (H + 1) → 𝓩 ↦ p (Fin.last H)) (measurable_pi_apply (Fin.last H))))
    infer_instance

/-- The `t`-th coordinate marginal of `markovPathMeasure μ₀ κ H` is `(κ ^ (t : ℕ)) ∘ₘ μ₀`. -/
theorem map_eval_markovPathMeasure (μ₀ : Measure 𝓩) [IsFiniteMeasure μ₀]
    (κ : Kernel 𝓩 𝓩) [IsMarkovKernel κ] :
    ∀ (H : ℕ) (t : Fin (H + 1)),
      (markovPathMeasure μ₀ κ H).map (fun p ↦ p t) = (κ ^ (t : ℕ)) ∘ₘ μ₀
  | 0, t => by
    have ht : t = 0 := Fin.eq_zero t
    subst ht
    have hm : Measurable (fun (z : 𝓩) (_ : Fin 1) ↦ z) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_id
    rw [markovPathMeasure_zero, Measure.map_map (measurable_pi_apply 0) hm]
    simp [Kernel.one_def, Function.comp_def]
  | H + 1, t => by
    rw [markovPathMeasure_succ,
      Measure.map_map (measurable_pi_apply t) (measurable_snoc H)]
    refine Fin.lastCases ?_ ?_ t
    · have hfn : ((fun p : Fin (H + 2) → 𝓩 ↦ p (Fin.last (H + 1))) ∘
          fun p : (Fin (H + 1) → 𝓩) × 𝓩 ↦
            Fin.snoc (α := fun _ ↦ 𝓩) p.1 p.2) = Prod.snd := by
        ext ⟨p, z⟩
        simp
      rw [hfn, ← Measure.snd, Measure.snd_compProd, Fin.val_last]
      have hpow : κ ^ (H + 1) = κ ∘ₖ (κ ^ H) := by
        rw [pow_succ']
        rfl
      have ih := map_eval_markovPathMeasure μ₀ κ H (Fin.last H)
      rw [Fin.val_last] at ih
      rw [hpow, ← Measure.comp_assoc, ← ih]
      ext s hs
      rw [Measure.bind_apply hs (Kernel.aemeasurable _),
        Measure.bind_apply hs (Kernel.aemeasurable _),
        lintegral_map (κ.measurable_coe hs) (measurable_pi_apply (Fin.last H))]
      rfl
    · intro j
      have hfn : ((fun p : Fin (H + 2) → 𝓩 ↦ p j.castSucc) ∘
          fun p : (Fin (H + 1) → 𝓩) × 𝓩 ↦
            Fin.snoc (α := fun _ ↦ 𝓩) p.1 p.2) =
          (fun p : Fin (H + 1) → 𝓩 ↦ p j) ∘ Prod.fst := by
        ext ⟨p, z⟩
        simp
      rw [hfn, ← Measure.map_map (measurable_pi_apply j) measurable_fst, ← Measure.fst,
        Measure.fst_compProd]
      simpa only [Fin.val_castSucc] using map_eval_markovPathMeasure μ₀ κ H j

/-- If `μ₀` is invariant under `κ`, every coordinate marginal of `markovPathMeasure μ₀ κ H`
equals `μ₀`. -/
theorem map_eval_markovPathMeasure_of_invariant {μ₀ : Measure 𝓩} [IsFiniteMeasure μ₀]
    {κ : Kernel 𝓩 𝓩} [IsMarkovKernel κ] (hinv : κ.Invariant μ₀) (H : ℕ) (t : Fin (H + 1)) :
    (markovPathMeasure μ₀ κ H).map (fun p ↦ p t) = μ₀ := by
  rw [map_eval_markovPathMeasure, hinv.pow_comp]

private lemma klDiv_map_snocEquiv (H : ℕ) (μ ν : Measure ((Fin (H + 1) → 𝓩) × 𝓩))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map (fun p ↦ Fin.snoc (α := fun _ ↦ 𝓩) p.1 p.2))
      (ν.map (fun p ↦ Fin.snoc (α := fun _ ↦ 𝓩) p.1 p.2)) = klDiv μ ν := by
  have heq : (fun p : (Fin (H + 1) → 𝓩) × 𝓩 ↦ Fin.snoc (α := fun _ ↦ 𝓩) p.1 p.2) =
      snocEquiv H := rfl
  rw [heq]
  refine le_antisymm (klDiv_map_le μ ν (snocEquiv H).measurable) ?_
  have hrec (ρ : Measure ((Fin (H + 1) → 𝓩) × 𝓩)) :
      (ρ.map (snocEquiv H)).map (snocEquiv H).symm = ρ := by
    rw [Measure.map_map (snocEquiv H).symm.measurable (snocEquiv H).measurable]
    simp
  conv_lhs => rw [← hrec μ, ← hrec ν]
  exact klDiv_map_le _ _ (snocEquiv H).symm.measurable

/-- **$H$-step Markov path-space KL chain rule**: the path-space KL divergence between two
`H`-step Markov path measures equals the initial KL divergence plus the sum of step-`t` averaged
one-step kernel divergences along the first chain's marginal laws. -/
theorem klDiv_markovPathMeasure_eq_sum [MeasurableSpace.CountablyGenerated 𝓩]
    (μ₀ ν₀ : Measure 𝓩) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν₀]
    (κ η : Kernel 𝓩 𝓩) [IsMarkovKernel κ] [IsMarkovKernel η] :
    ∀ H : ℕ,
      klDiv (markovPathMeasure μ₀ κ H) (markovPathMeasure ν₀ η H) =
        klDiv μ₀ ν₀ +
          ∑ t : Fin H, ∫⁻ z, klDiv (κ z) (η z) ∂((κ ^ (t : ℕ)) ∘ₘ μ₀)
  | 0 => by
    simp only [markovPathMeasure_zero, Fin.sum_univ_zero, add_zero]
    have hm : Measurable (fun (z : 𝓩) (_ : Fin 1) ↦ z) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_id
    refine le_antisymm (klDiv_map_le _ _ hm) ?_
    have hrec (ρ : Measure 𝓩) : (ρ.map fun z (_ : Fin 1) ↦ z).map (fun p ↦ p 0) = ρ := by
      rw [Measure.map_map (measurable_pi_apply 0) hm]
      simp [Function.comp_def]
    conv_lhs => rw [← hrec μ₀, ← hrec ν₀]
    exact klDiv_map_le _ _ (measurable_pi_apply 0)
  | H + 1 => by
    rw [markovPathMeasure_succ, markovPathMeasure_succ, klDiv_map_snocEquiv,
      TauCeti.klDiv_compProd_eq_add_lintegral, klDiv_markovPathMeasure_eq_sum μ₀ ν₀ κ η H]
    have hstep :
        ∫⁻ p, klDiv
          (κ.comap (fun p : Fin (H + 1) → 𝓩 ↦ p (Fin.last H)) (measurable_pi_apply _) p)
          (η.comap (fun p : Fin (H + 1) → 𝓩 ↦ p (Fin.last H)) (measurable_pi_apply _) p)
          ∂(markovPathMeasure μ₀ κ H) =
          ∫⁻ z, klDiv (κ z) (η z) ∂((κ ^ H) ∘ₘ μ₀) := by
      have hm : Measurable fun z : 𝓩 ↦ klDiv (κ z) (η z) := Kernel.measurable_klDiv κ η
      have hmap := map_eval_markovPathMeasure μ₀ κ H (Fin.last H)
      rw [Fin.val_last] at hmap
      rw [← hmap, lintegral_map hm (measurable_pi_apply (Fin.last H))]
      rfl
    rw [hstep, Fin.sum_univ_castSucc, add_assoc]
    simp

/-- When both chains start from a common initial distribution `μ₀` that is invariant under `κ`,
the `H`-step path-space KL divergence equals `H` times the one-step `μ₀`-averaged kernel
divergence. -/
theorem klDiv_markovPathMeasure_same_invariant [MeasurableSpace.CountablyGenerated 𝓩]
    {μ₀ : Measure 𝓩} [IsProbabilityMeasure μ₀] {κ η : Kernel 𝓩 𝓩}
    [IsMarkovKernel κ] [IsMarkovKernel η] (hinv : κ.Invariant μ₀) (H : ℕ) :
    klDiv (markovPathMeasure μ₀ κ H) (markovPathMeasure μ₀ η H) =
      (H : ℝ≥0∞) * ∫⁻ z, klDiv (κ z) (η z) ∂μ₀ := by
  rw [klDiv_markovPathMeasure_eq_sum μ₀ μ₀ κ η H, klDiv_self, zero_add]
  simp [hinv.pow_comp, Finset.sum_const, nsmul_eq_mul]

end MarkovPath

end InformationTheory
