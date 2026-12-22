/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.DifferentialPrivacy.IsotropicGaussian

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Adaptive Multi-Round Gaussian Composition via Sequential Coupling

This module develops finite-horizon adaptive sequential composition for isotropic Gaussian
mechanisms on finite-dimensional real inner product spaces. All results are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Orthogonal rotation of independent Gaussians**:
   `InformationTheory.gaussianReal_orthogonal_rotation_prod` proves that rotating a pair
   `(Z, W) ~ N(m, 1) ⊗ N(0, 1)` by an orthogonal matrix `[[c₁, -s₁], [s₁, c₁]]`
   (`c₁ ^ 2 + s₁ ^ 2 = 1`) produces `N(c₁ * m, 1) ⊗ N(s₁ * m, 1)`.
2. **Adaptive sequential Gaussian process and coupling**:
   `InformationTheory.adaptiveGaussianSeq` defines the joint law on `Fin T → E` of `T`
   sequential rounds `Y_t = q_t(Y_{0:t-1}) + σ_t g_t` with `g_t ~ stdGaussian E`. By induction
   on `T` using orthogonal rotations and `InformationTheory.gaussianStepCouplingMap`,
   `InformationTheory.exists_adaptiveGaussianSeq_coupling` couples any two adaptive query
   sequences `q₁, q₂` with roundwise `ℓ₂`-sensitivity `‖q₂ t x - q₁ t x‖ ≤ Δ t` to a single
   scalar Gaussian shift `(N(0, 1), N(√ν, 1))` with cumulative squared signal-to-noise ratio
   `ν = ∑ t : Fin T, (Δ t / σ t) ^ 2`.
3. **Adaptive Balle--Wang and Gaussian-tail composition theorems and witnesses**:
   `InformationTheory.isApproxIndistinguishable_adaptiveGaussianSeq_balleWang` and
   `InformationTheory.isApproxIndistinguishable_adaptiveGaussianSeq_of_gaussianQ` yield tight
   `(ε, δ)`-indistinguishability under adaptive composition, accompanied by two-round adaptive
   base-case and sharpness theorems.

## Main definitions

- `InformationTheory.adaptiveGaussianSeq`: sequential `T`-round adaptive isotropic Gaussian
  mechanism on `Fin T → E`, with `InformationTheory.adaptiveGaussianSeq_zero` and
  `InformationTheory.adaptiveGaussianSeq_succ`.

## Main results

- `InformationTheory.gaussianReal_orthogonal_rotation_prod`: exact pushforward of
  `gaussianReal m 1 ⊗ gaussianReal 0 1` under planar orthogonal rotations.
- `InformationTheory.isProbabilityMeasure_adaptiveGaussianSeq`: probability normalization of the
  sequential adaptive Gaussian law for measurable queries.
- `InformationTheory.exists_adaptiveGaussianSeq_coupling`: inductive sequential coupling reduction
  to a univariate Gaussian mean shift.
- `InformationTheory.isApproxIndistinguishable_adaptiveGaussianSeq_balleWang`,
  `InformationTheory.isApproxIndistinguishable_adaptiveGaussianSeq_of_gaussianQ`: adaptive
  Balle--Wang and Gaussian-tail `(ε, δ)`-indistinguishability composition theorems.
- `InformationTheory.isApproxIndistinguishable_adaptiveGaussianSeq_two_step_unit`,
  `InformationTheory.not_isApproxIndistinguishable_adaptiveGaussianSeq_two_step_unit_half`:
  two-round adaptive base-case and sharpness theorems.

## References

- B. Balle and Y.-X. Wang, "Improving the Gaussian Mechanism for Differential Privacy: Analytical
  Calibration and Optimal Denoising", *Proc. ICML*, PMLR 80 (2018), 394–403,
  `doi:10.48550/arxiv.1805.06530`.
- J. Dong, A. Roth, and W. Su, "Gaussian Differential Privacy", *J. R. Stat. Soc. Ser. B. Stat.
  Methodol.* 84 (2022), no. 1, 3–37, `doi:10.1111/rssb.12454`.
- M. Abadi, A. Chu, I. Goodfellow, H. B. McMahan, I. Mironov, K. Talwar, and L. Zhang,
  "Deep Learning with Differential Privacy", *Proc. ACM CCS* (2016), 308–318,
  `doi:10.1145/2976749.2978318`.
- C. Dwork and A. Roth, *The Algorithmic Foundations of Differential Privacy*, *Found. Trends Theor.
  Comput. Sci.* 9 (2014), no. 3–4, 211–407, `doi:10.1561/0400000042`.
- O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic
  Modelling 99, Springer, Cham, 2021, `doi:10.1007/978-3-030-61871-1`, ISBN 978-3-030-61871-1.
* Sina Rezaei Aghdam, Ehsan Amid, Marija Furdek, Alexandre Graell i Amat, *Privacy-Preserving
  Wireless Federated Learning Exploiting Inherent Hardware Impairments*, arXiv:2102.10639 (2021)
  (source licensed under CC BY 4.0).

## Tags

differential privacy, Gaussian mechanism, adaptive composition, sequential coupling
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators RealInnerProductSpace

namespace InformationTheory

/-! ### Orthogonal rotation of independent univariate Gaussians -/

section OrthogonalRotation

private lemma integral_exp_linear_prod_gaussianReal (m₁ m₂ a b : ℝ) :
    ∫ q : ℝ × ℝ, Complex.exp (↑(a * q.1 + b * q.2) * Complex.I)
      ∂((gaussianReal m₁ 1).prod (gaussianReal m₂ 1)) =
      Complex.exp (↑(a * m₁ + b * m₂) * Complex.I - ((a ^ 2 / 2 + b ^ 2 / 2 : ℝ) : ℂ)) := by
  have hsplit : ∀ q : ℝ × ℝ,
      Complex.exp (↑(a * q.1 + b * q.2) * Complex.I) =
        Complex.exp (↑a * ↑q.1 * Complex.I) * Complex.exp (↑b * ↑q.2 * Complex.I) := fun q ↦ by
    push_cast
    rw [← Complex.exp_add]
    congr 1
    ring
  have hint : Integrable (fun q : ℝ × ℝ ↦
      Complex.exp (↑a * ↑q.1 * Complex.I) * Complex.exp (↑b * ↑q.2 * Complex.I))
      ((gaussianReal m₁ 1).prod (gaussianReal m₂ 1)) := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun q ↦ ?_)
    rw [norm_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one]
  simp_rw [hsplit]
  rw [integral_prod _ hint]
  simp_rw [integral_const_mul]
  rw [integral_mul_const, ← charFun_apply_real, ← charFun_apply_real,
    charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
  congr 1
  simp only [NNReal.coe_one, Complex.ofReal_one, one_mul]
  push_cast
  ring

/-- Planar orthogonal rotation of independent unit-variance Gaussians: if $c_1^2 + s_1^2 = 1$,
then pushing $\mathcal{N}(m, 1) \otimes \mathcal{N}(0, 1)$ forward under
$(z, w) \mapsto (c_1 z - s_1 w,\, s_1 z + c_1 w)$ yields
$\mathcal{N}(c_1 m, 1) \otimes \mathcal{N}(s_1 m, 1)$. -/
theorem gaussianReal_orthogonal_rotation_prod {c₁ s₁ : ℝ} (hcs : c₁ ^ 2 + s₁ ^ 2 = 1) (m : ℝ) :
    ((gaussianReal m 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦ (c₁ * p.1 - s₁ * p.2, s₁ * p.1 + c₁ * p.2)) =
      (gaussianReal (c₁ * m) 1).prod (gaussianReal (s₁ * m) 1) := by
  let L : ℝ × ℝ → ℝ × ℝ := fun p ↦ (c₁ * p.1 - s₁ * p.2, s₁ * p.1 + c₁ * p.2)
  have hL : Measurable L := by fun_prop
  have : IsProbabilityMeasure (((gaussianReal m 1).prod (gaussianReal 0 1)).map L) :=
    (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFunDual (funext fun f : StrongDual ℝ (ℝ × ℝ) ↦ ?_)
  let t₁ : ℝ := f (1, 0)
  let t₂ : ℝ := f (0, 1)
  have hf_eq : ∀ q : ℝ × ℝ, f q = t₁ * q.1 + t₂ * q.2 := fun q ↦ by
    have hbasis : q = q.1 • ((1 : ℝ), (0 : ℝ)) + q.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hbasis]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hcont : Continuous (fun q : ℝ × ℝ ↦ Complex.exp (↑(f q) * Complex.I)) := by fun_prop
  rw [charFunDual_apply, charFunDual_apply,
    integral_map hL.aemeasurable hcont.aestronglyMeasurable]
  simp_rw [hf_eq]
  have hlin : ∀ p : ℝ × ℝ,
      t₁ * (L p).1 + t₂ * (L p).2 =
        (c₁ * t₁ + s₁ * t₂) * p.1 + (-s₁ * t₁ + c₁ * t₂) * p.2 := fun p ↦ by
    dsimp [L]
    ring
  simp_rw [hlin]
  rw [integral_exp_linear_prod_gaussianReal m 0 (c₁ * t₁ + s₁ * t₂) (-s₁ * t₁ + c₁ * t₂),
    integral_exp_linear_prod_gaussianReal (c₁ * m) (s₁ * m) t₁ t₂]
  congr 1
  have him : (c₁ * t₁ + s₁ * t₂) * m + (-s₁ * t₁ + c₁ * t₂) * 0 =
      t₁ * (c₁ * m) + t₂ * (s₁ * m) := by ring
  have hre : (c₁ * t₁ + s₁ * t₂) ^ 2 / 2 + (-s₁ * t₁ + c₁ * t₂) ^ 2 / 2 =
      t₁ ^ 2 / 2 + t₂ ^ 2 / 2 := by
    calc
      (c₁ * t₁ + s₁ * t₂) ^ 2 / 2 + (-s₁ * t₁ + c₁ * t₂) ^ 2 / 2
          = (c₁ ^ 2 + s₁ ^ 2) * (t₁ ^ 2 / 2 + t₂ ^ 2 / 2) := by ring
      _ = 1 * (t₁ ^ 2 / 2 + t₂ ^ 2 / 2) := by rw [hcs]
      _ = t₁ ^ 2 / 2 + t₂ ^ 2 / 2 := one_mul _
  rw [him, hre]

end OrthogonalRotation

/-! ### Sequential adaptive Gaussian process and coupling -/

section AdaptiveSeq

/-- Joint distribution on $\mathrm{Fin}\,T \to E$ of a $T$-round adaptive isotropic Gaussian
mechanism $Y_t = q_t(Y_{0:t-1}) + \sigma_t g_t$ with independent standard Gaussian innovations
$g_t \sim \gamma_E$. -/
@[expose] def adaptiveGaussianSeq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∀ {T : ℕ}, (∀ t : Fin T, (Fin t → E) → E) → (Fin T → ℝ) → Measure (Fin T → E)
  | 0, _, _ => Measure.dirac Fin.elim0
  | T + 1, q, σ =>
    (adaptiveGaussianSeq (fun t x ↦ q t.castSucc x) (fun t ↦ σ t.castSucc)).bind fun x ↦
      ((stdGaussian E).map fun g ↦ q (Fin.last T) x + σ (Fin.last T) • g).map
        (Fin.snoc (α := fun _ ↦ E) x)

/-- Base case $T = 0$ for `InformationTheory.adaptiveGaussianSeq`. -/
@[simp] lemma adaptiveGaussianSeq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (q : ∀ t : Fin 0, (Fin t → E) → E) (σ : Fin 0 → ℝ) :
    adaptiveGaussianSeq q σ = Measure.dirac Fin.elim0 := rfl

/-- Inductive step $T + 1$ for `InformationTheory.adaptiveGaussianSeq`. -/
@[simp] lemma adaptiveGaussianSeq_succ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {T : ℕ} (q : ∀ t : Fin (T + 1), (Fin t → E) → E) (σ : Fin (T + 1) → ℝ) :
    adaptiveGaussianSeq q σ =
      (adaptiveGaussianSeq (fun t x ↦ q t.castSucc x) (fun t ↦ σ t.castSucc)).bind fun x ↦
        ((stdGaussian E).map fun g ↦ q (Fin.last T) x + σ (Fin.last T) • g).map
          (Fin.snoc (α := fun _ ↦ E) x) := rfl

private lemma measurable_finSnoc {E : Type*} [MeasurableSpace E] {T : ℕ} :
    Measurable (fun p : (Fin T → E) × E ↦ Fin.snoc (α := fun _ ↦ E) p.1 p.2) := by
  refine Measurable.of_eval fun i ↦ ?_
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa using measurable_snd
  · simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply (X := fun _ : Fin T ↦ E) j).comp measurable_fst

private lemma measurable_finSnoc_right {E : Type*} [MeasurableSpace E] {T : ℕ}
    (x : Fin T → E) : Measurable (Fin.snoc (α := fun _ ↦ E) x : E → Fin (T + 1) → E) :=
  measurable_finSnoc.comp (measurable_const.prodMk measurable_id)

private lemma prod_map_eq_bind_map {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : Measure X) (η : Measure Y) [IsProbabilityMeasure η]
    {F : X → Y → Z} (hF : Measurable (fun p : X × Y ↦ F p.1 p.2)) :
    (μ.prod η).map (fun p ↦ F p.1 p.2) = μ.bind (fun x ↦ η.map (F x)) := by
  have hFx : ∀ x : X, Measurable (F x) := fun x ↦ hF.comp (measurable_const.prodMk measurable_id)
  have hm : Measurable (fun x : X ↦ η.map (F x)) := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    simp_rw [Measure.map_apply (hFx _) hA]
    exact measurable_measure_prodMk_left (hF hA)
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply hF hA, Measure.prod_apply (hF hA), Measure.bind_apply hA hm.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  rw [Measure.map_apply (hFx x) hA]
  rfl

private lemma measurable_stepKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {T : ℕ} {q : ∀ t : Fin (T + 1), (Fin t → E) → E} (hq : Measurable (q (Fin.last T)))
    (σ : Fin (T + 1) → ℝ) :
    Measurable (fun x : Fin T → E ↦
      ((stdGaussian E).map fun g ↦ q (Fin.last T) x + σ (Fin.last T) • g).map
        (Fin.snoc (α := fun _ ↦ E) x)) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  have h1 : ∀ x : Fin T → E,
      Measurable (Fin.snoc (α := fun _ ↦ E) x : E → Fin (T + 1) → E) := measurable_finSnoc_right
  have h2 : ∀ x : Fin T → E,
      Measurable (fun g : E ↦ q (Fin.last T) x + σ (Fin.last T) • g) := fun _ ↦ by fun_prop
  have hpair : Measurable (fun p : (Fin T → E) × E ↦
      Fin.snoc (α := fun _ ↦ E) p.1 (q (Fin.last T) p.1 + σ (Fin.last T) • p.2)) :=
    measurable_finSnoc.comp
      (measurable_fst.prodMk (hq.comp measurable_fst |>.add (measurable_snd.const_smul _)))
  simp_rw [Measure.map_apply (h1 _) hA, Measure.map_apply (h2 _) ((h1 _) hA)]
  exact measurable_measure_prodMk_left (hpair hA)

private lemma map_prodAssoc {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (ξ : Measure γ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ] :
    ((μ.prod ν).prod ξ).map (MeasurableEquiv.prodAssoc : (α × β) × γ ≃ᵐ α × β × γ) =
      μ.prod (ν.prod ξ) := by
  let e : (α × β) × γ ≃ᵐ α × β × γ := MeasurableEquiv.prodAssoc
  refine Measure.ext_prod₃ fun {s t u} hs ht hu ↦ ?_
  rw [Measure.map_apply e.measurable (hs.prod (ht.prod hu))]
  have hpre : e ⁻¹' (s ×ˢ t ×ˢ u) = (s ×ˢ t) ×ˢ u := by
    ext ⟨⟨a, b⟩, c⟩
    simp [e, MeasurableEquiv.prodAssoc, and_assoc]
  rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, mul_assoc]

private lemma map_prodAssoc_symm {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (ξ : Measure γ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ] :
    (μ.prod (ν.prod ξ)).map
        ((MeasurableEquiv.prodAssoc : (α × β) × γ ≃ᵐ α × β × γ).symm) =
      (μ.prod ν).prod ξ := by
  let e : (α × β) × γ ≃ᵐ α × β × γ := MeasurableEquiv.prodAssoc
  rw [← map_prodAssoc μ ν ξ, Measure.map_map e.symm.measurable e.measurable]
  simp

private lemma map_prodProdProdComm {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (μ₁ : Measure α) (μ₂ : Measure β)
    (μ₃ : Measure γ) (μ₄ : Measure δ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure μ₃] [IsProbabilityMeasure μ₄] :
    ((μ₁.prod μ₂).prod (μ₃.prod μ₄)).map
        (fun q : (α × β) × (γ × δ) ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))) =
      (μ₁.prod μ₃).prod (μ₂.prod μ₄) := by
  let e₁ : (α × β) × (γ × δ) ≃ᵐ α × (β × (γ × δ)) := MeasurableEquiv.prodAssoc
  let e₂ : β × (γ × δ) ≃ᵐ (β × γ) × δ := (MeasurableEquiv.prodAssoc).symm
  let e₃ : (β × γ) × δ → (γ × β) × δ := Prod.map Prod.swap id
  let e₄ : (γ × β) × δ ≃ᵐ γ × (β × δ) := MeasurableEquiv.prodAssoc
  let e₅ : α × (γ × (β × δ)) ≃ᵐ (α × γ) × (β × δ) := (MeasurableEquiv.prodAssoc).symm
  have he₃ : Measurable e₃ := measurable_swap.prodMap measurable_id
  have hm₂ : Measurable (Prod.map (id : α → α) e₂) := measurable_id.prodMap e₂.measurable
  have hm₃ : Measurable (Prod.map (id : α → α) e₃) := measurable_id.prodMap he₃
  have hm₄ : Measurable (Prod.map (id : α → α) e₄) := measurable_id.prodMap e₄.measurable
  have hcomp :
      (fun q : (α × β) × (γ × δ) ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))) =
        e₅ ∘ Prod.map id e₄ ∘ Prod.map id e₃ ∘ Prod.map id e₂ ∘ e₁ := by
    ext ⟨⟨a, b⟩, ⟨c, d⟩⟩ <;> rfl
  rw [hcomp, ← Measure.map_map e₅.measurable (hm₄.comp (hm₃.comp (hm₂.comp e₁.measurable))),
    ← Measure.map_map hm₄ (hm₃.comp (hm₂.comp e₁.measurable)),
    ← Measure.map_map hm₃ (hm₂.comp e₁.measurable),
    ← Measure.map_map hm₂ e₁.measurable,
    map_prodAssoc,
    ← Measure.map_prod_map _ _ measurable_id e₂.measurable, Measure.map_id, map_prodAssoc_symm,
    ← Measure.map_prod_map _ _ measurable_id he₃, Measure.map_id,
    ← Measure.map_prod_map _ _ measurable_swap measurable_id, Measure.map_id, Measure.prod_swap,
    ← Measure.map_prod_map _ _ measurable_id e₄.measurable, Measure.map_id, map_prodAssoc,
    map_prodAssoc_symm]

/-- For measurable adaptive query functions, `InformationTheory.adaptiveGaussianSeq q σ` is a
probability measure on $\mathrm{Fin}\,T \to E$. -/
theorem isProbabilityMeasure_adaptiveGaussianSeq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {T : ℕ} {q : ∀ t : Fin T, (Fin t → E) → E} (hq : ∀ t : Fin T, Measurable (q t))
    (σ : Fin T → ℝ) :
    IsProbabilityMeasure (adaptiveGaussianSeq q σ) := by
  induction T with
  | zero =>
    rw [adaptiveGaussianSeq_zero]
    infer_instance
  | succ T ih =>
    rw [adaptiveGaussianSeq_succ]
    have : IsProbabilityMeasure
        (adaptiveGaussianSeq (fun t x ↦ q t.castSucc x) (fun t ↦ σ t.castSucc)) :=
      ih (fun t ↦ hq t.castSucc) (fun t ↦ σ t.castSucc)
    refine MeasureTheory.isProbabilityMeasure_bind
      (measurable_stepKernel (hq (Fin.last T)) σ).aemeasurable
      (Eventually.of_forall fun x ↦ ?_)
    have h1 := measurable_finSnoc_right (T := T) x
    have h2 : Measurable (fun g : E ↦ q (Fin.last T) x + σ (Fin.last T) • g) := by fun_prop
    have : IsProbabilityMeasure
        ((stdGaussian E).map fun g ↦ q (Fin.last T) x + σ (Fin.last T) • g) :=
      (Measure.isProbabilityMeasure_map_iff h2.aemeasurable).mpr inferInstance
    exact (Measure.isProbabilityMeasure_map_iff h1.aemeasurable).mpr inferInstance

universe u

/-- Sequential adaptive Gaussian coupling: any two measurable adaptive query sequences
$q^{(1)}, q^{(2)}$ with roundwise $\ell_2$-sensitivity
$\|q^{(2)}_t(x) - q^{(1)}_t(x)\| \le \Delta_t$ ($\sigma_t > 0$, $\Delta_t \ge 0$) are coupled
as pushforwards of $(\mathcal{N}(0, 1) \otimes \nu_{\mathrm{aux}})$ and
$(\mathcal{N}(\sqrt{\nu}, 1) \otimes \nu_{\mathrm{aux}})$ along a common measurable map $\Phi$,
where $\nu = \sum_{t=0}^{T-1} (\Delta_t / \sigma_t)^2$. -/
theorem exists_adaptiveGaussianSeq_coupling {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {T : ℕ} {q₁ q₂ : ∀ t : Fin T, (Fin t → E) → E}
    (hq₁ : ∀ t : Fin T, Measurable (q₁ t)) (hq₂ : ∀ t : Fin T, Measurable (q₂ t))
    {σ Δ : Fin T → ℝ} (hσ : ∀ t : Fin T, 0 < σ t) (hΔ0 : ∀ t : Fin T, 0 ≤ Δ t)
    (hΔ : ∀ (t : Fin T) (x : Fin t → E), ‖q₂ t x - q₁ t x‖ ≤ Δ t) :
    ∃ (Y : Type u) (_ : MeasurableSpace Y) (νaux : Measure Y) (_ : IsProbabilityMeasure νaux)
        (Φ : ℝ × Y → (Fin T → E)),
      Measurable Φ ∧
      ((gaussianReal 0 1).prod νaux).map Φ = adaptiveGaussianSeq q₁ σ ∧
      ((gaussianReal (Real.sqrt (∑ t : Fin T, (Δ t / σ t) ^ 2)) 1).prod νaux).map Φ =
        adaptiveGaussianSeq q₂ σ := by
  induction T with
  | zero =>
    refine ⟨PUnit.{u + 1}, inferInstance, Measure.dirac PUnit.unit, inferInstance,
      fun _ ↦ Fin.elim0, measurable_const, ?_, ?_⟩
    · simp [Measure.map_const]
    · simp [Measure.map_const]
  | succ T ih =>
    let σP : Fin T → ℝ := fun t ↦ σ t.castSucc
    let ΔP : Fin T → ℝ := fun t ↦ Δ t.castSucc
    obtain ⟨YT, _, νT, hνT, ΦT, hΦT, hlaw₁T, hlaw₂T⟩ :=
      ih (fun t ↦ hq₁ t.castSucc) (fun t ↦ hq₂ t.castSucc)
        (fun t ↦ hσ t.castSucc) (fun t ↦ hΔ0 t.castSucc) (fun t x ↦ hΔ t.castSucc x)
    -- Step 1: Build orthogonal splitting weights `(c₁, s₁)` for `ν₁ = ν₀ + dT ^ 2`.
    let ν₀ : ℝ := ∑ t : Fin T, (ΔP t / σP t) ^ 2
    let dT : ℝ := Δ (Fin.last T) / σ (Fin.last T)
    let ν₁ : ℝ := ν₀ + dT ^ 2
    have hν₀_nonneg : 0 ≤ ν₀ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hν₁_nonneg : 0 ≤ ν₁ := add_nonneg hν₀_nonneg (sq_nonneg _)
    have hsum_eq : ∑ t : Fin (T + 1), (Δ t / σ t) ^ 2 = ν₁ :=
      Fin.sum_univ_castSucc (fun t ↦ (Δ t / σ t) ^ 2)
    let c₁ : ℝ := if ν₁ = 0 then 1 else Real.sqrt ν₀ / Real.sqrt ν₁
    let s₁ : ℝ := if ν₁ = 0 then 0 else dT / Real.sqrt ν₁
    have hcs : c₁ ^ 2 + s₁ ^ 2 = 1 := by
      by_cases h0 : ν₁ = 0
      · simp [c₁, s₁, h0]
      · have hsq : (Real.sqrt ν₁) ^ 2 = ν₁ := Real.sq_sqrt hν₁_nonneg
        have hsq0 : (Real.sqrt ν₀) ^ 2 = ν₀ := Real.sq_sqrt hν₀_nonneg
        dsimp [c₁, s₁]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h0), div_pow, div_pow, hsq, hsq0]
        field_simp [h0]
        rfl
    have hc₁_mul : c₁ * Real.sqrt ν₁ = Real.sqrt ν₀ := by
      by_cases h0 : ν₁ = 0
      · have hν₀0 : ν₀ = 0 := by nlinarith [sq_nonneg dT]
        simp [c₁, h0, hν₀0]
      · have hspos : 0 < Real.sqrt ν₁ := Real.sqrt_pos.mpr (lt_of_le_of_ne hν₁_nonneg (Ne.symm h0))
        dsimp [c₁]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0), div_mul_cancel₀ _ hspos.ne']
    have hs₁_mul : s₁ * Real.sqrt ν₁ = dT := by
      by_cases h0 : ν₁ = 0
      · have hd0 : dT = 0 := by nlinarith
        simp [s₁, h0, hd0]
      · have hspos : 0 < Real.sqrt ν₁ := Real.sqrt_pos.mpr (lt_of_le_of_ne hν₁_nonneg (Ne.symm h0))
        dsimp [s₁]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0), div_mul_cancel₀ _ hspos.ne']
    -- Step 2: Construct the `(T + 1)`-round coupling space, auxiliary law, and measurable map `Φ'`.
    let Y' : Type u := ℝ × YT × ℝ × E
    let νaux' : Measure Y' :=
      (gaussianReal 0 1).prod (νT.prod ((gaussianReal 0 1).prod (stdGaussian E)))
    let e₁ : ℝ × ℝ × YT × ℝ × E → (ℝ × ℝ) × (YT × ℝ × E) := fun p ↦ ((p.1, p.2.1), p.2.2)
    let rot : ℝ × ℝ → ℝ × ℝ := fun p ↦ (c₁ * p.1 - s₁ * p.2, s₁ * p.1 + c₁ * p.2)
    let e₂ : (ℝ × ℝ) × (YT × ℝ × E) → (ℝ × YT) × (ℝ × ℝ × E) :=
      fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))
    let merge : (Fin T → E) × (ℝ × ℝ × E) → (Fin (T + 1) → E) := fun r ↦
      Fin.snoc (α := fun _ ↦ E) r.1
        (gaussianStepCouplingMap (q₁ (Fin.last T) r.1) (q₂ (Fin.last T) r.1)
          (σ (Fin.last T)) (Δ (Fin.last T)) r.2.1 r.2.2.1 r.2.2.2)
    let Φ' : ℝ × Y' → (Fin (T + 1) → E) :=
      merge ∘ Prod.map ΦT id ∘ e₂ ∘ Prod.map rot id ∘ e₁
    have he₁ : Measurable e₁ := by fun_prop
    have he₂ : Measurable e₂ := by fun_prop
    have hmerge : Measurable merge := by
      refine measurable_finSnoc.comp (measurable_fst.prodMk ?_)
      exact (measurable_gaussianStepCouplingMap (E := E) _ _).comp
        (((hq₁ (Fin.last T)).comp measurable_fst).prodMk
          (((hq₂ (Fin.last T)).comp measurable_fst).prodMk measurable_snd))
    have hrot : Measurable rot := by fun_prop
    have hΦ' : Measurable Φ' :=
      hmerge.comp ((hΦT.prodMap measurable_id).comp
        (he₂.comp ((hrot.prodMap measurable_id).comp he₁)))
    -- Step 3: Push `(N(m, 1) ⊗ νaux')` along `Φ'` and specialize to `m = 0` and `m = √ν₁`.
    have hpush_gen : ∀ m : ℝ,
        ((gaussianReal m 1).prod νaux').map Φ' =
          (((gaussianReal (c₁ * m) 1).prod νT).map ΦT).bind fun x ↦
            (((gaussianReal (s₁ * m) 1).prod ((gaussianReal 0 1).prod (stdGaussian E))).map
              fun p : ℝ × ℝ × E ↦ gaussianStepCouplingMap (q₁ (Fin.last T) x)
                (q₂ (Fin.last T) x) (σ (Fin.last T)) (Δ (Fin.last T)) p.1 p.2.1 p.2.2).map
              (Fin.snoc (α := fun _ ↦ E) x) := by
      intro m
      let η : Measure (ℝ × E) := (gaussianReal 0 1).prod (stdGaussian E)
      have : IsProbabilityMeasure η := inferInstance
      have he₁_map : ((gaussianReal m 1).prod νaux').map e₁ =
          ((gaussianReal m 1).prod (gaussianReal 0 1)).prod (νT.prod η) :=
        map_prodAssoc_symm (gaussianReal m 1) (gaussianReal 0 1) (νT.prod η)
      have hrot_map : (((gaussianReal m 1).prod (gaussianReal 0 1)).prod (νT.prod η)).map
          (Prod.map rot id) =
          ((gaussianReal (c₁ * m) 1).prod (gaussianReal (s₁ * m) 1)).prod (νT.prod η) := by
        rw [← Measure.map_prod_map _ _ hrot measurable_id, Measure.map_id,
          gaussianReal_orthogonal_rotation_prod hcs m]
      have he₂_map :
          (((gaussianReal (c₁ * m) 1).prod (gaussianReal (s₁ * m) 1)).prod (νT.prod η)).map e₂ =
            ((gaussianReal (c₁ * m) 1).prod νT).prod ((gaussianReal (s₁ * m) 1).prod η) :=
        map_prodProdProdComm (gaussianReal (c₁ * m) 1) (gaussianReal (s₁ * m) 1) νT η
      have hΦT_map :
          (((gaussianReal (c₁ * m) 1).prod νT).prod ((gaussianReal (s₁ * m) 1).prod η)).map
              (Prod.map ΦT id) =
            (((gaussianReal (c₁ * m) 1).prod νT).map ΦT).prod
              ((gaussianReal (s₁ * m) 1).prod η) := by
        rw [← Measure.map_prod_map _ _ hΦT measurable_id, Measure.map_id]
      have hcomp : ((gaussianReal m 1).prod νaux').map Φ' =
          ((((gaussianReal (c₁ * m) 1).prod νT).map ΦT).prod
            ((gaussianReal (s₁ * m) 1).prod η)).map merge := by
        dsimp [Φ']
        rw [← Measure.map_map hmerge ((hΦT.prodMap measurable_id).comp
            (he₂.comp ((hrot.prodMap measurable_id).comp he₁))),
          ← Measure.map_map (hΦT.prodMap measurable_id)
            (he₂.comp ((hrot.prodMap measurable_id).comp he₁)),
          ← Measure.map_map he₂ ((hrot.prodMap measurable_id).comp he₁),
          ← Measure.map_map (hrot.prodMap measurable_id) he₁,
          he₁_map, hrot_map, he₂_map, hΦT_map]
      rw [hcomp, prod_map_eq_bind_map (F := fun x q ↦ merge (x, q)) _ _ hmerge]
      congr 1
      funext x
      have hsnoc_x := measurable_finSnoc_right (T := T) x
      have hcoup_x : Measurable (fun p : ℝ × ℝ × E ↦
          gaussianStepCouplingMap (q₁ (Fin.last T) x) (q₂ (Fin.last T) x)
            (σ (Fin.last T)) (Δ (Fin.last T)) p.1 p.2.1 p.2.2) :=
        (measurable_gaussianStepCouplingMap (E := E) _ _).comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      rw [Measure.map_map hsnoc_x hcoup_x]
      rfl
    refine ⟨Y', inferInstance, νaux', inferInstance, Φ', hΦ', ?_, ?_⟩
    · rw [hpush_gen 0, mul_zero, mul_zero, hlaw₁T, adaptiveGaussianSeq_succ]
      congr 1
      funext x
      rw [map_gaussianStepCouplingMap_zero]
    · rw [hsum_eq, hpush_gen (Real.sqrt ν₁), hc₁_mul, hs₁_mul, hlaw₂T, adaptiveGaussianSeq_succ]
      congr 1
      funext x
      dsimp [dT]
      rw [map_gaussianStepCouplingMap_shift (hσ (Fin.last T)).ne' (hΔ0 (Fin.last T))
        (hΔ (Fin.last T) x)]

/-- Adaptive multi-round Balle--Wang $(\varepsilon, \delta)$-indistinguishability: for any two
measurable adaptive query sequences $q^{(1)}, q^{(2)}$ on $\mathrm{Fin}\,T \to E$ satisfying
roundwise $\ell_2$-sensitivity $\|q^{(2)}_t(x) - q^{(1)}_t(x)\| \le \Delta_t$ ($\sigma_t > 0$,
$\Delta_t \ge 0$, $\varepsilon \ge 0$), if
$\delta_{\mathrm{BW}}\bigl(\varepsilon, \sum_{t=0}^{T-1} (\Delta_t / \sigma_t)^2\bigr) \le \delta$,
then `adaptiveGaussianSeq q₁ σ` and `adaptiveGaussianSeq q₂ σ` are
$(\varepsilon, \delta)$-indistinguishable. -/
theorem isApproxIndistinguishable_adaptiveGaussianSeq_balleWang {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {T : ℕ}
    {q₁ q₂ : ∀ t : Fin T, (Fin t → E) → E}
    (hq₁ : ∀ t : Fin T, Measurable (q₁ t)) (hq₂ : ∀ t : Fin T, Measurable (q₂ t))
    {σ Δ : Fin T → ℝ} (hσ : ∀ t : Fin T, 0 < σ t) (hΔ0 : ∀ t : Fin T, 0 ≤ Δ t)
    (hΔ : ∀ (t : Fin T) (x : Fin t → E), ‖q₂ t x - q₁ t x‖ ≤ Δ t)
    {ε δ : ℝ} (hε : 0 ≤ ε)
    (hδ : balleWangGaussianDelta ε (∑ t : Fin T, (Δ t / σ t) ^ 2) ≤ δ) :
    IsApproxIndistinguishable ε δ (adaptiveGaussianSeq q₁ σ) (adaptiveGaussianSeq q₂ σ) := by
  obtain ⟨Y, _, νaux, hνaux, Φ, hΦ, hlaw₁, hlaw₂⟩ :=
    exists_adaptiveGaussianSeq_coupling hq₁ hq₂ hσ hΔ0 hΔ
  set ν : ℝ := ∑ t : Fin T, (Δ t / σ t) ^ 2
  have hν_nonneg : 0 ≤ ν := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1d : IsApproxIndistinguishable ε δ (gaussianReal 0 1) (gaussianReal (Real.sqrt ν) 1) := by
    refine isApproxIndistinguishable_gaussianReal_balleWang one_ne_zero hε ?_ hδ
    rw [zero_sub, neg_sq, Real.sq_sqrt hν_nonneg, NNReal.coe_one, div_one]
  rw [← hlaw₁, ← hlaw₂]
  exact (h1d.prod_const_right νaux).map hΦ

/-- Adaptive multi-round Gaussian-tail $(\varepsilon, \delta)$-indistinguishability: under the
hypotheses of `isApproxIndistinguishable_adaptiveGaussianSeq_balleWang`, if
$\sum_{t=0}^{T-1} (\Delta_t / \sigma_t)^2 \le \nu$ ($\nu > 0$) and
$2\, Q\bigl((\varepsilon - \nu/2)/\sqrt{\nu}\bigr) \le \delta$, then
`adaptiveGaussianSeq q₁ σ` and `adaptiveGaussianSeq q₂ σ` are
$(\varepsilon, \delta)$-indistinguishable. -/
theorem isApproxIndistinguishable_adaptiveGaussianSeq_of_gaussianQ {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {T : ℕ}
    {q₁ q₂ : ∀ t : Fin T, (Fin t → E) → E}
    (hq₁ : ∀ t : Fin T, Measurable (q₁ t)) (hq₂ : ∀ t : Fin T, Measurable (q₂ t))
    {σ Δ : Fin T → ℝ} (hσ : ∀ t : Fin T, 0 < σ t) (hΔ0 : ∀ t : Fin T, 0 ≤ Δ t)
    (hΔ : ∀ (t : Fin T) (x : Fin t → E), ‖q₂ t x - q₁ t x‖ ≤ Δ t)
    {ε ν δ : ℝ} (hε : 0 ≤ ε) (hνpos : 0 < ν)
    (hν : ∑ t : Fin T, (Δ t / σ t) ^ 2 ≤ ν)
    (hδ : 2 * gaussianQ ((ε - ν / 2) / Real.sqrt ν) ≤ δ) :
    IsApproxIndistinguishable ε δ (adaptiveGaussianSeq q₁ σ) (adaptiveGaussianSeq q₂ σ) := by
  refine isApproxIndistinguishable_adaptiveGaussianSeq_balleWang hq₁ hq₂ hσ hΔ0 hΔ hε ?_
  have hnonneg : 0 ≤ ∑ t : Fin T, (Δ t / σ t) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hQpos : 0 < gaussianQ ((ε - ν / 2) / Real.sqrt ν) := gaussianQ_pos _
  exact (balleWangGaussianDelta_mono_of_le hε hnonneg hν).trans
    ((balleWangGaussianDelta_le_gaussianQ ε hνpos).trans (by linarith))

end AdaptiveSeq

/-! ### Two-round adaptive base-case and sharpness witnesses -/

section Witnesses

/-- Base-case adaptive witness: a two-round adaptive scalar Gaussian mechanism with round-0
sensitivity $0$ and round-1 sign-flip query $q^{(2)}_1(x_0) = \mathrm{sgn}(x_0)$ (sensitivity $1$,
unit noise) is $(0, \delta_{\mathrm{BW}}(0, 1))$-indistinguishable from the zero-mean process. -/
lemma isApproxIndistinguishable_adaptiveGaussianSeq_two_step_unit :
    let q₁ : ∀ t : Fin 2, (Fin t → ℝ) → ℝ := fun _ _ ↦ 0
    let q₂ : ∀ t : Fin 2, (Fin t → ℝ) → ℝ
      | ⟨0, _⟩, _ => 0
      | ⟨1, _⟩, x => if 0 ≤ x 0 then 1 else -1
    IsApproxIndistinguishable 0 (balleWangGaussianDelta 0 1)
      (adaptiveGaussianSeq q₁ fun _ ↦ 1) (adaptiveGaussianSeq q₂ fun _ ↦ 1) := by
  intro q₁ q₂
  have hq₁ : ∀ t : Fin 2, Measurable (q₁ t) := fun _ ↦ measurable_const
  have hq₂ : ∀ t : Fin 2, Measurable (q₂ t) := by
    intro t
    fin_cases t
    · exact measurable_const
    · exact Measurable.ite (measurableSet_Ici.preimage (measurable_pi_apply 0))
        measurable_const measurable_const
  let Δ : Fin 2 → ℝ := ![0, 1]
  have hsum : ∑ t : Fin 2, (Δ t / (1 : ℝ)) ^ 2 = 1 := by
    simp [Fin.sum_univ_two, Δ]
  refine isApproxIndistinguishable_adaptiveGaussianSeq_balleWang (σ := fun _ ↦ (1 : ℝ)) (Δ := Δ)
    hq₁ hq₂ (fun _ ↦ zero_lt_one) (fun t ↦ by fin_cases t <;> simp [Δ]) ?_ le_rfl ?_
  · intro t x
    fin_cases t
    · simp [q₁, q₂, Δ]
    · dsimp [q₁, q₂, Δ]
      split_ifs <;> norm_num
  · rw [hsum]

/-- Sharpness witness: halving the exact Balle--Wang slack causes
$(0, \delta_{\mathrm{BW}}(0, 1)/2)$-indistinguishability to fail for a two-round Gaussian sequence
with total squared SNR $1$. -/
lemma not_isApproxIndistinguishable_adaptiveGaussianSeq_two_step_unit_half :
    let q₁ : ∀ t : Fin 2, (Fin t → ℝ) → ℝ := fun _ _ ↦ 0
    let q₂ : ∀ t : Fin 2, (Fin t → ℝ) → ℝ
      | ⟨0, _⟩, _ => 1
      | ⟨1, _⟩, _ => 0
    ¬ IsApproxIndistinguishable 0 (balleWangGaussianDelta 0 1 / 2)
        (adaptiveGaussianSeq q₁ fun _ ↦ 1) (adaptiveGaussianSeq q₂ fun _ ↦ 1) := by
  intro q₁ q₂ hInd
  have hstd : stdGaussian ℝ = gaussianReal 0 1 := by
    refine Measure.ext_of_charFun (funext fun t : ℝ ↦ ?_)
    rw [charFun_stdGaussian, charFun_gaussianReal, Real.norm_eq_abs]
    simp only [NNReal.coe_one, Complex.ofReal_one, one_mul, Complex.ofReal_zero,
      mul_zero, zero_mul, zero_sub]
    congr 1
    have habs : ((|t| : ℝ) : ℂ) ^ 2 = (t : ℂ) ^ 2 := by exact_mod_cast sq_abs t
    rw [habs]
    ring
  have hproj : Measurable (fun x : Fin 2 → ℝ ↦ x 0) := measurable_pi_apply 0
  have h1d : IsApproxIndistinguishable 0 (balleWangGaussianDelta 0 1 / 2)
      (gaussianReal 0 1) (gaussianReal 1 1) := by
    have hmap := hInd.map hproj
    have heval : ∀ (q : ∀ t : Fin 2, (Fin t → ℝ) → ℝ),
        Measurable (q (Fin.last 0).castSucc) → Measurable (q (Fin.last 1)) →
        (adaptiveGaussianSeq q fun _ ↦ 1).map (fun x : Fin 2 → ℝ ↦ x 0) =
          gaussianReal (q 0 Fin.elim0) 1 := by
      intro q hq0 hq1
      have hk0 : Measurable (fun x : Fin 0 → ℝ ↦
          ((stdGaussian ℝ).map fun g ↦ q (Fin.last 0).castSucc x + (1 : ℝ) • g).map
            (Fin.snoc (α := fun _ ↦ ℝ) x)) :=
        measurable_stepKernel (T := 0) (q := fun t x ↦ q t.castSucc x) hq0 (fun _ ↦ 1)
      have hk1 : Measurable (fun x : Fin 1 → ℝ ↦
          ((stdGaussian ℝ).map fun g ↦ q (Fin.last 1) x + (1 : ℝ) • g).map
            (Fin.snoc (α := fun _ ↦ ℝ) x)) :=
        measurable_stepKernel (T := 1) (q := q) hq1 (fun _ ↦ 1)
      have hsnoc0 := measurable_finSnoc_right (T := 0) (E := ℝ) Fin.elim0
      have hk1_proj : Measurable (fun a : Fin 1 → ℝ ↦
          (((stdGaussian ℝ).map fun g ↦ q (Fin.last 1) a + (1 : ℝ) • g).map
            (Fin.snoc (α := fun _ ↦ ℝ) a)).map (fun x : Fin 2 → ℝ ↦ x 0)) := by
        refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
        simp_rw [Measure.map_apply hproj hS]
        exact (Measure.measurable_coe (hproj hS)).comp hk1
      rw [adaptiveGaussianSeq_succ, adaptiveGaussianSeq_succ, adaptiveGaussianSeq_zero,
        Measure.dirac_bind hk0, Measure.map_bind hk1.aemeasurable hproj.aemeasurable,
        Measure.bind_map hsnoc0.aemeasurable hk1_proj.aemeasurable]
      have hconst_dirac : ∀ a : ℝ,
          (((stdGaussian ℝ).map fun g ↦ q (Fin.last 1) (Fin.snoc Fin.elim0 a) + (1 : ℝ) • g).map
            (Fin.snoc (α := fun _ ↦ ℝ) (Fin.snoc Fin.elim0 a))).map (fun x : Fin 2 → ℝ ↦ x 0) =
            Measure.dirac a := by
        intro a
        have hm1 :
            Measurable (fun g : ℝ ↦ q (Fin.last 1) (Fin.snoc Fin.elim0 a) + (1 : ℝ) • g) := by
          fun_prop
        have hm2 := measurable_finSnoc_right (T := 1) (E := ℝ) (Fin.snoc Fin.elim0 a)
        have : IsProbabilityMeasure
            ((stdGaussian ℝ).map fun g ↦ q (Fin.last 1) (Fin.snoc Fin.elim0 a) + (1 : ℝ) • g) :=
          (Measure.isProbabilityMeasure_map_iff hm1.aemeasurable).mpr inferInstance
        rw [Measure.map_map hproj hm2, Measure.map_map (hproj.comp hm2) hm1]
        have hcomp_const : ((fun x : Fin 2 → ℝ ↦ x 0) ∘
            (Fin.snoc (α := fun _ ↦ ℝ) (Fin.snoc Fin.elim0 a))) ∘
            (fun g : ℝ ↦ q (Fin.last 1) (Fin.snoc Fin.elim0 a) + (1 : ℝ) • g) =
            fun _ : ℝ ↦ a := by
          funext g
          rfl
        rw [hcomp_const, Measure.map_const, measure_univ, one_smul]
      simp_rw [hconst_dirac]
      rw [Measure.bind_dirac, hstd]
      have hshift : (fun g : ℝ ↦ q (Fin.last 0).castSucc Fin.elim0 + (1 : ℝ) • g) =
          (q 0 Fin.elim0 + ·) := by
        funext g
        simp [Fin.castSucc_zero]
      rw [hshift, gaussianReal_map_const_add, zero_add]
    rw [heval q₁ measurable_const measurable_const,
      heval q₂ measurable_const measurable_const] at hmap
    simpa [q₁, q₂] using hmap
  exact not_isApproxIndistinguishable_gaussianReal_unit_shift_half h1d

end Witnesses

end InformationTheory
