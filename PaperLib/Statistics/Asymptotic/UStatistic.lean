module

public import PaperLib.Statistics.Resampling.Subsampling
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.Copula.Measure
import Mathlib.Probability.CentralLimitTheorem
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.Moments.Pi

/-!
# Hoeffding $U$-Statistic Hájek Projection and Asymptotic Normality

First-order Hájek projection, exact $O(n^{-2})$ $L^2$-remainder bounds, and univariate and joint
bivariate central limit theorems for Hoeffding's complete ordered $U$-statistics
`ProbabilityTheory.orderedUStatistic` with symmetric $L^2$ kernels under $\mu^{\otimes n}$.

## Main declarations

- `IsSymmetricKernel`, `uStatMean`, `uStatProj1`, `uStatHajekProj`: kernel symmetry, mean
  $\theta = \mathbb{E}[h]$, first-order projection $g_1$, and linear Hájek projection $\hat{U}_n$.
- `integral_uStatProj1`, `memLp_two_uStatProj1`, `variance_uStatProj1_le`,
  `variance_uStatHajekProj_pi`: centering, $L^2(\mu)$, variance contraction, projection variance.
- `covariance_comp_embedding_eq_zero_of_disjoint`,
  `covariance_comp_embedding_eq_of_card_inter_eq_one`, `abs_covariance_comp_embedding_le`:
  overlap-indexed pairwise kernel covariances.
- `covariance_orderedUStatistic_uStatHajekProj_pi`, `integral_sub_uStatHajekProj_sq_le`,
  `tendsto_integral_sqrt_mul_sub_uStatHajekProj_sq`,
  `tendsto_measureReal_abs_sqrt_mul_sub_uStatHajekProj_ge`: projection orthogonality, $O(n^{-2})$
  $L^2$-remainder bound, and $L^2$/in-probability remainder convergence.
- `tendstoInDistribution_orderedUStatistic`, `uStatScoreCovMatrix`,
  `posSemidef_uStatScoreCovMatrix`, `tendstoInDistribution_orderedUStatistic_score_pair`:
  Hoeffding's univariate CLT and joint bivariate CLT with a centered linear score sum.
- `not_isSymmetricKernel_eval_zero_fin_two`, `exists_uStat_nondegenerate_witness`,
  `exists_uStat_degenerate_witness`: nontrivial degree-$2$ witnesses on $\mathbb{R}$.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Symmetric Kernels, Mean, and First-Order Hájek Projection -/

section Definitions

/-- A kernel $h : (\iota \to \alpha) \to \beta$ is symmetric if it is invariant under every
coordinate permutation $e : \mathrm{Equiv.Perm}\,\iota$. -/
def IsSymmetricKernel {ι α β : Type*} (h : (ι → α) → β) : Prop :=
  ∀ (e : Equiv.Perm ι) (y : ι → α), h (y ∘ e) = h y

/-- Defining formula for `ProbabilityTheory.IsSymmetricKernel`. -/
theorem isSymmetricKernel_def {ι α β : Type*} {h : (ι → α) → β} :
    IsSymmetricKernel h ↔ ∀ (e : Equiv.Perm ι) (y : ι → α), h (y ∘ e) = h y := Iff.rfl

@[simp, grind =]
theorem isSymmetricKernel_iff {ι α β : Type*} {h : (ι → α) → β} :
    IsSymmetricKernel h ↔ ∀ (e : Equiv.Perm ι) (y : ι → α), h (y ∘ e) = h y := Iff.rfl

variable {r n : ℕ} {α : Type*} [MeasurableSpace α]

/-- The expectation $\theta = \int h\,\mathrm{d}\mu^{\otimes (r + 1)}$ of a real kernel
$h : (\mathrm{Fin}\,(r + 1) \to \alpha) \to \mathbb{R}$ under $\mu^{\otimes (r + 1)}$. -/
noncomputable def uStatMean (μ : Measure α) (h : (Fin (r + 1) → α) → ℝ) : ℝ :=
  ∫ y, h y ∂(Measure.pi fun _ : Fin (r + 1) ↦ μ)

/-- Defining formula for `ProbabilityTheory.uStatMean`. -/
lemma uStatMean_def (μ : Measure α) (h : (Fin (r + 1) → α) → ℝ) :
    uStatMean μ h = ∫ y, h y ∂(Measure.pi fun _ : Fin (r + 1) ↦ μ) := rfl

@[simp]
lemma uStatMean_const (μ : Measure α) [IsProbabilityMeasure μ] (c : ℝ) :
    uStatMean μ (fun _ : Fin (r + 1) → α ↦ c) = c := by
  rw [uStatMean_def, integral_const, probReal_univ, one_smul]

/-- The centered first-order conditional projection
$g_1(x) = \int h(\mathrm{update}\,y\,0\,x)\,\mathrm{d}\mu^{\otimes (r + 1)}(y) - \theta$. -/
noncomputable def uStatProj1 (μ : Measure α) (h : (Fin (r + 1) → α) → ℝ) (x : α) : ℝ :=
  ∫ y, h (Function.update y 0 x) ∂(Measure.pi fun _ : Fin (r + 1) ↦ μ) - uStatMean μ h

/-- Defining formula for `ProbabilityTheory.uStatProj1`. -/
lemma uStatProj1_def (μ : Measure α) (h : (Fin (r + 1) → α) → ℝ) (x : α) :
    uStatProj1 μ h x =
      ∫ y, h (Function.update y 0 x) ∂(Measure.pi fun _ : Fin (r + 1) ↦ μ) - uStatMean μ h := rfl

@[simp]
lemma uStatProj1_const (μ : Measure α) [IsProbabilityMeasure μ] (c : ℝ) (x : α) :
    uStatProj1 μ (fun _ : Fin (r + 1) → α ↦ c) x = 0 := by
  rw [uStatProj1_def, uStatMean_const, integral_const, probReal_univ, one_smul, sub_self]

/-- The first-order linear Hájek projection
$\hat{U}_n(x) = \frac{r + 1}{n} \sum_{i : \mathrm{Fin}\,n} g_1(x_i)$. -/
noncomputable def uStatHajekProj (μ : Measure α) (h : (Fin (r + 1) → α) → ℝ) (x : Fin n → α) : ℝ :=
  ((r + 1 : ℕ) : ℝ) / (n : ℝ) * ∑ i : Fin n, uStatProj1 μ h (x i)

/-- Defining formula for `ProbabilityTheory.uStatHajekProj`. -/
lemma uStatHajekProj_def (μ : Measure α) (h : (Fin (r + 1) → α) → ℝ) (x : Fin n → α) :
    uStatHajekProj μ h x = ((r + 1 : ℕ) : ℝ) / (n : ℝ) * ∑ i : Fin n, uStatProj1 μ h (x i) := rfl

@[simp, grind =]
lemma uStatHajekProj_zero (μ : Measure α) (h : (Fin (r + 1) → α) → ℝ) (x : Fin 0 → α) :
    uStatHajekProj μ h x = 0 := by simp [uStatHajekProj_def]

@[simp]
lemma uStatHajekProj_const (μ : Measure α) [IsProbabilityMeasure μ] (c : ℝ) (x : Fin n → α) :
    uStatHajekProj μ (fun _ : Fin (r + 1) → α ↦ c) x = 0 := by simp [uStatHajekProj_def]

/-- Scaling the Hájek projection by $\sqrt{n}$ yields the $n^{-1/2}$-normalized sum of
$(r + 1) g_1(x_i)$ for every $n \in \mathbb{N}$ (including $n = 0$). -/
theorem sqrt_mul_uStatHajekProj (μ : Measure α) (h : (Fin (r + 1) → α) → ℝ) (x : Fin n → α) :
    √(n : ℝ) * uStatHajekProj μ h x =
      (√(n : ℝ))⁻¹ * ∑ i : Fin n, ((r + 1 : ℝ) * uStatProj1 μ h (x i)) := by
  rw [uStatHajekProj_def, ← Finset.mul_sum]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [Nat.cast_add, Nat.cast_one]
    field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']; rw [Real.sq_sqrt hn_pos.le]

end Definitions

/-! ### 2. First-Order Projection Moments and Contraction -/

section ProjectionMoments

private lemma integral_comp_mp {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ν₁ : Measure Ω₁} {ν₂ : Measure Ω₂} {f : Ω₁ → Ω₂}
    (hf : MeasurePreserving f ν₁ ν₂) {g : Ω₂ → E} (hg : AEStronglyMeasurable g ν₂) :
    ∫ x, g (f x) ∂ν₁ = ∫ y, g y ∂ν₂ :=
  (integral_map hf.measurable.aemeasurable (hf.map_eq.symm ▸ hg)).symm.trans (hf.map_eq ▸ rfl)

variable {r n : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]

private lemma measurePreserving_update_zero :
    MeasurePreserving (fun p : α × (Fin (r + 1) → α) ↦ Function.update p.2 0 p.1)
      (μ.prod (Measure.pi fun _ : Fin (r + 1) ↦ μ)) (Measure.pi fun _ : Fin (r + 1) ↦ μ) :=
  (TauCeti.measurePreserving_update_prod_pi (fun _ : Fin (r + 1) ↦ μ) 0).comp
    Measure.measurePreserving_swap

private lemma measurePreserving_finCons :
    MeasurePreserving (fun p : α × (Fin r → α) ↦ Fin.cons p.1 p.2)
      (μ.prod (Measure.pi fun _ : Fin r ↦ μ)) (Measure.pi fun _ : Fin (r + 1) ↦ μ) := by
  simpa only [show Fin.cons μ (fun _ : Fin r ↦ μ) = fun _ : Fin (r + 1) ↦ μ from
    funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i] using
    Measure.measurePreserving_finCons (α := fun _ : Fin (r + 1) ↦ α) μ (fun _ : Fin r ↦ μ)

/-- The first-order projection `uStatProj1` equals the integral over the remaining $r$ coordinates
via `Fin.cons` minus `uStatMean`. -/
theorem uStatProj1_eq_integral_finCons (h : (Fin (r + 1) → α) → ℝ) (x : α) :
    uStatProj1 μ h x =
      ∫ u, h (Fin.cons x u) ∂(Measure.pi fun _ : Fin r ↦ μ) - uStatMean μ h := by
  rw [uStatProj1_def]; congr 1
  simp_rw [show ∀ y : Fin (r + 1) → α, h (Function.update y 0 x) =
    (fun p : α × (Fin r → α) ↦ h (Fin.cons x p.2))
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ α) 0 y) from fun y ↦
    congrArg h (funext fun i ↦ Fin.cases (by simp) (fun _ ↦ by simp [Fin.tail]) i)]
  rw [(measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) ↦ μ) 0).integral_comp'
      (g := fun p : α × (Fin r → α) ↦ h (Fin.cons x p.2)),
    integral_fun_snd (fun u ↦ h (Fin.cons x u)), probReal_univ, one_smul]

/-- If $h$ is integrable under $\mu^{\otimes (r + 1)}$, then `uStatProj1 μ h` is integrable under
$\mu$. -/
theorem integrable_uStatProj1 {h : (Fin (r + 1) → α) → ℝ}
    (hh_int : Integrable h (Measure.pi fun _ : Fin (r + 1) ↦ μ)) :
    Integrable (uStatProj1 μ h) μ :=
  ((measurePreserving_update_zero (r := r) μ).integrable_comp_of_integrable
    hh_int).integral_prod_left.sub (integrable_const (uStatMean μ h))

/-- The first-order conditional projection `uStatProj1` is centered under $\mu$. -/
theorem integral_uStatProj1 {h : (Fin (r + 1) → α) → ℝ}
    (hh_int : Integrable h (Measure.pi fun _ : Fin (r + 1) ↦ μ)) :
    ∫ x, uStatProj1 μ h x ∂μ = 0 := by
  have hmp := measurePreserving_update_zero (r := r) μ
  have hprod : Integrable (fun p : α × (Fin (r + 1) → α) ↦ h (Function.update p.2 0 p.1))
      (μ.prod (Measure.pi fun _ : Fin (r + 1) ↦ μ)) := hmp.integrable_comp_of_integrable hh_int
  simp only [uStatProj1_def]
  rw [integral_sub hprod.integral_prod_left (integrable_const _), ← integral_prod _ hprod,
    integral_comp_mp hmp hh_int.aestronglyMeasurable, integral_const, probReal_univ, one_smul,
    uStatMean_def, sub_self]

private lemma uStatProj1_ae_eq_integral_finCons_sub {h : (Fin (r + 1) → α) → ℝ}
    (hh_int : Integrable h (Measure.pi fun _ : Fin (r + 1) ↦ μ)) :
    ∀ᵐ x ∂μ, uStatProj1 μ h x =
      ∫ u, (h (Fin.cons x u) - uStatMean μ h) ∂(Measure.pi fun _ : Fin r ↦ μ) := by
  have hprod : Integrable (fun p : α × (Fin r → α) ↦ h (Fin.cons p.1 p.2))
      (μ.prod (Measure.pi fun _ : Fin r ↦ μ)) :=
    (measurePreserving_finCons (r := r) μ).integrable_comp_of_integrable hh_int
  filter_upwards [hprod.prod_right_ae] with x hx
  rw [uStatProj1_eq_integral_finCons, integral_sub hx (integrable_const _),
    integral_const, probReal_univ, one_smul]

private lemma memLp_finCons_sub {h : (Fin (r + 1) → α) → ℝ}
    (hh2 : MemLp h 2 (Measure.pi fun _ : Fin (r + 1) ↦ μ)) :
    MemLp (fun p : α × (Fin r → α) ↦ h (Fin.cons p.1 p.2) - uStatMean μ h) 2
      (μ.prod (Measure.pi fun _ : Fin r ↦ μ)) :=
  (hh2.comp_measurePreserving (measurePreserving_finCons (r := r) μ)).sub (memLp_const _)

private lemma uStatProj1_sq_ae_le {h : (Fin (r + 1) → α) → ℝ}
    (hh2 : MemLp h 2 (Measure.pi fun _ : Fin (r + 1) ↦ μ)) :
    ∀ᵐ x ∂μ, (uStatProj1 μ h x) ^ 2 ≤
      ∫ u, (h (Fin.cons x u) - uStatMean μ h) ^ 2 ∂(Measure.pi fun _ : Fin r ↦ μ) := by
  have hF₀ := memLp_finCons_sub μ hh2
  filter_upwards [uStatProj1_ae_eq_integral_finCons_sub μ (hh2.integrable one_le_two),
    (hF₀.integrable one_le_two).prod_right_ae, hF₀.integrable_sq.prod_right_ae] with
    x hxeq hxi hxsq
  rw [hxeq]
  have hv := variance_nonneg (fun u ↦ h (Fin.cons x u) - uStatMean μ h)
    (Measure.pi fun _ : Fin r ↦ μ)
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq hxi.aestronglyMeasurable).mpr hxsq)] at hv
  simpa only [Pi.pow_apply, sub_nonneg] using hv

/-- If $h \in L^2(\mu^{\otimes (r + 1)})$, then `uStatProj1 μ h` belongs to $L^2(\mu)$. -/
theorem memLp_two_uStatProj1 {h : (Fin (r + 1) → α) → ℝ}
    (hh2 : MemLp h 2 (Measure.pi fun _ : Fin (r + 1) ↦ μ)) : MemLp (uStatProj1 μ h) 2 μ := by
  have hg_aem := (integrable_uStatProj1 μ (hh2.integrable one_le_two)).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hg_aem).mpr <|
    (memLp_finCons_sub μ hh2).integrable_sq.integral_prod_left.mono' (hg_aem.pow 2) ?_
  filter_upwards [uStatProj1_sq_ae_le μ hh2] with x hx; rwa [Real.norm_of_nonneg (sq_nonneg _)]

/-- For $h \in L^2(\mu^{\otimes (r + 1)})$,
$\mathrm{Var}_\mu(g_1) = \int g_1(x)^2\,\mathrm{d}\mu(x)$. -/
theorem variance_uStatProj1_eq_integral_sq {h : (Fin (r + 1) → α) → ℝ}
    (hh2 : MemLp h 2 (Measure.pi fun _ : Fin (r + 1) ↦ μ)) :
    Var[uStatProj1 μ h; μ] = ∫ x, (uStatProj1 μ h x) ^ 2 ∂μ := by
  rw [variance_eq_integral (memLp_two_uStatProj1 μ hh2).aemeasurable,
    integral_uStatProj1 μ (hh2.integrable one_le_two)]; simp

/-- Variance contraction: $\mathrm{Var}_\mu(g_1) \le \mathrm{Var}_{\mu^{\otimes (r + 1)}}(h)$. -/
theorem variance_uStatProj1_le {h : (Fin (r + 1) → α) → ℝ}
    (hh2 : MemLp h 2 (Measure.pi fun _ : Fin (r + 1) ↦ μ)) :
    Var[uStatProj1 μ h; μ] ≤ Var[h; Measure.pi fun _ : Fin (r + 1) ↦ μ] := by
  have hF₀_sq := (memLp_finCons_sub μ hh2).integrable_sq
  rw [variance_uStatProj1_eq_integral_sq μ hh2, variance_eq_integral hh2.aemeasurable]
  calc ∫ x, (uStatProj1 μ h x) ^ 2 ∂μ
      ≤ ∫ x, (∫ u, (h (Fin.cons x u) - uStatMean μ h) ^ 2 ∂(Measure.pi fun _ : Fin r ↦ μ)) ∂μ :=
        integral_mono_ae (memLp_two_uStatProj1 μ hh2).integrable_sq
          hF₀_sq.integral_prod_left (uStatProj1_sq_ae_le μ hh2)
    _ = ∫ p : α × (Fin r → α), (h (Fin.cons p.1 p.2) - uStatMean μ h) ^ 2
          ∂(μ.prod (Measure.pi fun _ : Fin r ↦ μ)) := (integral_prod _ hF₀_sq).symm
    _ = ∫ y, (h y - uStatMean μ h) ^ 2 ∂(Measure.pi fun _ : Fin (r + 1) ↦ μ) :=
        integral_comp_mp (measurePreserving_finCons (r := r) μ)
          ((hh2.aestronglyMeasurable.sub aestronglyMeasurable_const).pow 2)

/-- If $h \in L^2(\mu^{\otimes (r + 1)})$, then `uStatHajekProj μ h` lies in
$L^2(\mu^{\otimes n})$. -/
theorem memLp_two_uStatHajekProj {h : (Fin (r + 1) → α) → ℝ}
    (hh2 : MemLp h 2 (Measure.pi fun _ : Fin (r + 1) ↦ μ)) :
    MemLp (uStatHajekProj (n := n) μ h) 2 (Measure.pi fun _ : Fin n ↦ μ) :=
  (memLp_finsetSum Finset.univ fun i _ ↦
    (memLp_two_uStatProj1 μ hh2).comp_measurePreserving (measurePreserving_eval _ i)).const_mul _

/-- The Hájek projection `uStatHajekProj` has mean zero under $\mu^{\otimes n}$. -/
theorem integral_uStatHajekProj_pi {h : (Fin (r + 1) → α) → ℝ}
    (hh_int : Integrable h (Measure.pi fun _ : Fin (r + 1) ↦ μ)) :
    ∫ x, uStatHajekProj (n := n) μ h x ∂(Measure.pi fun _ : Fin n ↦ μ) = 0 := by
  have hg_int := integrable_uStatProj1 μ hh_int
  simp only [uStatHajekProj_def]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun _ _ ↦ integrable_comp_eval hg_int]
  simp_rw [integral_comp_eval (μ := fun _ : Fin n ↦ μ) hg_int.aestronglyMeasurable,
    integral_uStatProj1 μ hh_int]; simp

/-- Exact variance of the Hájek projection under $\mu^{\otimes n}$ for $n \ge 1$:
$\mathrm{Var}_{\mu^{\otimes n}}(\hat{U}_n) = \frac{(r + 1)^2}{n} \mathrm{Var}_\mu(g_1)$. -/
theorem variance_uStatHajekProj_pi (hn : 1 ≤ n) {h : (Fin (r + 1) → α) → ℝ}
    (hh2 : MemLp h 2 (Measure.pi fun _ : Fin (r + 1) ↦ μ)) :
    Var[uStatHajekProj (n := n) μ h; Measure.pi fun _ : Fin n ↦ μ] =
      ((r + 1 : ℝ) ^ 2) * Var[uStatProj1 μ h; μ] / (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show uStatHajekProj (n := n) μ h = fun x : Fin n → α ↦ (((r + 1 : ℕ) : ℝ) / (n : ℝ)) *
        (∑ i : Fin n, fun y : Fin n → α ↦ uStatProj1 μ h (y i)) x from
      funext fun x ↦ by simp [uStatHajekProj_def],
    variance_const_mul, variance_sum_pi (fun _ : Fin n ↦ memLp_two_uStatProj1 μ hh2),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; field_simp [hn_ne]

end ProjectionMoments

/-! ### 3. Pairwise Covariances and Exact $L^2$ Hájek Remainder Bound -/

section HajekRemainder

variable {r n : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]

private lemma integral_comp_emb {h : (Fin (r + 1) → α) → ℝ}
    (hh : AEStronglyMeasurable h (Measure.pi fun _ : Fin (r + 1) ↦ μ)) (e : Fin (r + 1) ↪ Fin n) :
    ∫ x, h (x ∘ e) ∂(Measure.pi fun _ : Fin n ↦ μ) = uStatMean μ h :=
  integral_comp_mp (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ μ) e) hh

private lemma indepFun_comp_embedding_of_disjoint {ι₁ ι₂ κ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype κ] [DecidableEq κ] (e₁ : ι₁ ↪ κ) (e₂ : ι₂ ↪ κ)
    {f₁ : (ι₁ → α) → ℝ} {f₂ : (ι₂ → α) → ℝ}
    (hf₁ : AEMeasurable f₁ (Measure.pi fun _ : ι₁ ↦ μ))
    (hf₂ : AEMeasurable f₂ (Measure.pi fun _ : ι₂ ↦ μ))
    (hdisj : Disjoint (Finset.univ.image e₁) (Finset.univ.image e₂)) :
    (fun x : κ → α ↦ f₁ (x ∘ e₁)) ⟂ᵢ[Measure.pi fun _ : κ ↦ μ]
      (fun x : κ → α ↦ f₂ (x ∘ e₂)) :=
  (((iIndepFun_pi (μ := fun _ : κ ↦ μ) (X := fun _ (a : α) ↦ a)
    (fun _ ↦ aemeasurable_id)).indepFun_finset _ _ hdisj (fun _ ↦ measurable_pi_apply _)).comp
    (hf₁.measurable_mk.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply
      ⟨e₁ i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩))
    (hf₂.measurable_mk.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply
      ⟨e₂ i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩))).congr
    ((TauCeti.measurePreserving_pi_comp_embedding _ e₁).quasiMeasurePreserving.ae_eq_comp
      hf₁.ae_eq_mk.symm)
    ((TauCeti.measurePreserving_pi_comp_embedding _ e₂).quasiMeasurePreserving.ae_eq_comp
      hf₂.ae_eq_mk.symm)

/-- When two embeddings $e_1, e_2 : \mathrm{Fin}\,(r + 1) \hookrightarrow \mathrm{Fin}\,n$ have
disjoint images, $h(x \circ e_1)$ and $h(x \circ e_2)$ have zero covariance under
$\mu^{\otimes n}$. -/
theorem covariance_comp_embedding_eq_zero_of_disjoint {h : (Fin (r + 1) → α) → ℝ}
    (hh2 : MemLp h 2 (Measure.pi fun _ : Fin (r + 1) ↦ μ)) {e₁ e₂ : Fin (r + 1) ↪ Fin n}
    (hcard : ((Finset.univ.image e₁) ∩ (Finset.univ.image e₂)).card = 0) :
    cov[fun x : Fin n → α ↦ h (x ∘ e₁), fun x : Fin n → α ↦ h (x ∘ e₂);
      Measure.pi fun _ : Fin n ↦ μ] = 0 :=
  (indepFun_comp_embedding_of_disjoint μ e₁ e₂ hh2.aemeasurable hh2.aemeasurable
    (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hcard))).covariance_eq_zero
      (hh2.comp_measurePreserving (TauCeti.measurePreserving_pi_comp_embedding _ e₁))
      (hh2.comp_measurePreserving (TauCeti.measurePreserving_pi_comp_embedding _ e₂))

private def optionSumEquiv (r : ℕ) :
    (Option (Fin r ⊕ Fin r) → α) ≃ᵐ α × ((Fin r → α) × (Fin r → α)) where
  toFun w := (w none, (fun j ↦ w (some (Sum.inl j)), fun j ↦ w (some (Sum.inr j))))
  invFun p := fun | none => p.1 | some (Sum.inl j) => p.2.1 j | some (Sum.inr j) => p.2.2 j
  left_inv w := funext fun o ↦ by rcases o with _ | _ | _ <;> rfl
  right_inv _ := rfl
  measurable_toFun := (measurable_pi_apply none).prodMk <|
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (some (Sum.inl j))).prodMk
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (some (Sum.inr j)))
  measurable_invFun := measurable_pi_iff.mpr fun
    | none => measurable_fst
    | some (Sum.inl j) => (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
    | some (Sum.inr j) => (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)

private lemma measurePreserving_optionSumEquiv (r : ℕ) :
    MeasurePreserving (optionSumEquiv (α := α) r) (Measure.pi fun _ : Option (Fin r ⊕ Fin r) ↦ μ)
      (μ.prod ((Measure.pi fun _ : Fin r ↦ μ).prod (Measure.pi fun _ : Fin r ↦ μ))) := by
  have hsymm : MeasurePreserving (optionSumEquiv (α := α) r).symm
      (μ.prod ((Measure.pi fun _ : Fin r ↦ μ).prod (Measure.pi fun _ : Fin r ↦ μ)))
      (Measure.pi fun _ : Option (Fin r ⊕ Fin r) ↦ μ) := by
    refine ⟨(optionSumEquiv r).symm.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    rw [Measure.map_apply (optionSumEquiv r).symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : (optionSumEquiv (α := α) r).symm ⁻¹' (Set.univ.pi s) =
        s none ×ˢ (Set.univ.pi (fun j ↦ s (some (Sum.inl j))) ×ˢ
          Set.univ.pi (fun j ↦ s (some (Sum.inr j)))) := by
      ext ⟨a, u, v⟩; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies,
        Set.mem_prod, optionSumEquiv]
      exact ⟨fun h ↦ ⟨h none, fun j ↦ h (some (Sum.inl j)), fun j ↦ h (some (Sum.inr j))⟩,
        fun ⟨h0, h1, h2⟩ ↦ fun | none => h0 | some (Sum.inl j) => h1 j | some (Sum.inr j) => h2 j⟩
    rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi,
      Fintype.prod_option, Fintype.prod_sum_type]
  exact hsymm.symm (optionSumEquiv r).symm

/-- When two embeddings $e_1, e_2 : \mathrm{Fin}\,(r + 1) \hookrightarrow \mathrm{Fin}\,n$ share
exactly one index, the covariance of $h(x \circ e_1)$ and $h(x \circ e_2)$ for a symmetric kernel
$h \in L^2(\mu^{\otimes (r + 1)})$ equals $\int (g_1(a))^2\,\mathrm{d}\mu(a)$. -/
theorem covariance_comp_embedding_eq_of_card_inter_eq_one {h : (Fin (r + 1) → α) → ℝ}
    (hh_sym : IsSymmetricKernel h) (hh2 : MemLp h 2 (Measure.pi fun _ : Fin (r + 1) ↦ μ))
    {e₁ e₂ : Fin (r + 1) ↪ Fin n}
    (hcard : ((Finset.univ.image e₁) ∩ (Finset.univ.image e₂)).card = 1) :
    cov[fun x : Fin n → α ↦ h (x ∘ e₁), fun x : Fin n → α ↦ h (x ∘ e₂);
      Measure.pi fun _ : Fin n ↦ μ] = ∫ a, (uStatProj1 μ h a) ^ 2 ∂μ := by
  let πr : Measure (Fin r → α) := Measure.pi fun _ : Fin r ↦ μ
  obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp hcard
  have hk₀_mem : k₀ ∈ Finset.univ.image e₁ ∩ Finset.univ.image e₂ := by rw [hk₀]; simp
  obtain ⟨i₁, _, hi₁⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hk₀_mem).1
  obtain ⟨i₂, _, hi₂⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hk₀_mem).2
  let e₁' : Fin (r + 1) ↪ Fin n := (Equiv.swap 0 i₁).toEmbedding.trans e₁
  let e₂' : Fin (r + 1) ↪ Fin n := (Equiv.swap 0 i₂).toEmbedding.trans e₂
  have he₁'_0 : e₁' 0 = k₀ := by simp [e₁', hi₁]
  have he₂'_0 : e₂' 0 = k₀ := by simp [e₂', hi₂]
  have hne (j₁ j₂ : Fin r) : e₁' j₁.succ ≠ e₂' j₂.succ := fun hEq ↦ by
    have hmem : e₁' j₁.succ ∈ Finset.univ.image e₁ ∩ Finset.univ.image e₂ :=
      Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
        Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hEq.symm⟩⟩
    rw [hk₀, Finset.mem_singleton] at hmem
    exact Fin.succ_ne_zero j₁ (e₁'.injective (hmem.trans he₁'_0.symm))
  rw [show (fun x : Fin n → α ↦ h (x ∘ e₁)) = fun x ↦ h (x ∘ e₁') from
      funext fun x ↦ (hh_sym (Equiv.swap 0 i₁) (x ∘ e₁)).symm,
    show (fun x : Fin n → α ↦ h (x ∘ e₂)) = fun x ↦ h (x ∘ e₂') from
      funext fun x ↦ (hh_sym (Equiv.swap 0 i₂) (x ∘ e₂)).symm]
  let E : Option (Fin r ⊕ Fin r) ↪ Fin n :=
    ⟨fun | none => k₀ | some (Sum.inl j) => e₁' j.succ | some (Sum.inr j) => e₂' j.succ,
      fun o₁ o₂ hEq ↦ by
        rcases o₁ with _ | j₁ | j₁ <;> rcases o₂ with _ | j₂ | j₂
        · rfl
        · exact absurd (e₁'.injective (he₁'_0.trans hEq)) (Fin.succ_ne_zero j₂).symm
        · exact absurd (e₂'.injective (he₂'_0.trans hEq)) (Fin.succ_ne_zero j₂).symm
        · exact absurd (e₁'.injective (hEq.trans he₁'_0.symm)) (Fin.succ_ne_zero j₁)
        · exact congrArg (some ∘ Sum.inl) (Fin.succ_injective _ (e₁'.injective hEq))
        · exact absurd hEq (hne j₁ j₂)
        · exact absurd (e₂'.injective (hEq.trans he₂'_0.symm)) (Fin.succ_ne_zero j₁)
        · exact absurd hEq.symm (hne j₂ j₁)
        · exact congrArg (some ∘ Sum.inr) (Fin.succ_injective _ (e₂'.injective hEq))⟩
  let h₀ : (Fin (r + 1) → α) → ℝ := fun y ↦ h y - uStatMean μ h
  let G : α × ((Fin r → α) × (Fin r → α)) → ℝ :=
    fun p ↦ h₀ (Fin.cons p.1 p.2.1) * h₀ (Fin.cons p.1 p.2.2)
  have hG_int : Integrable G (μ.prod (πr.prod πr)) :=
    ((memLp_finCons_sub μ hh2).comp_measurePreserving
      ((MeasurePreserving.id μ).prod measurePreserving_fst)).integrable_mul
      ((memLp_finCons_sub μ hh2).comp_measurePreserving
        ((MeasurePreserving.id μ).prod measurePreserving_snd))
  rw [covariance, integral_comp_emb μ hh2.aestronglyMeasurable e₁',
    integral_comp_emb μ hh2.aestronglyMeasurable e₂']
  simp_rw [show ∀ x : Fin n → α,
      (h (x ∘ e₁') - uStatMean μ h) * (h (x ∘ e₂') - uStatMean μ h) =
        G (optionSumEquiv r (x ∘ E)) from fun x ↦ by
    rw [show x ∘ e₁' = Fin.cons (x k₀) (fun j : Fin r ↦ x (e₁' j.succ)) from
        funext fun i ↦ Fin.cases (by simp [he₁'_0]) (fun _ ↦ rfl) i,
      show x ∘ e₂' = Fin.cons (x k₀) (fun j : Fin r ↦ x (e₂' j.succ)) from
        funext fun i ↦ Fin.cases (by simp [he₂'_0]) (fun _ ↦ rfl) i]; rfl]
  calc ∫ x, G (optionSumEquiv r (x ∘ E)) ∂(Measure.pi fun _ : Fin n ↦ μ)
      = ∫ p, G p ∂(μ.prod (πr.prod πr)) :=
        integral_comp_mp ((measurePreserving_optionSumEquiv μ r).comp
          (TauCeti.measurePreserving_pi_comp_embedding _ E)) hG_int.aestronglyMeasurable
    _ = ∫ a, (∫ u, h₀ (Fin.cons a u) ∂πr) * (∫ v, h₀ (Fin.cons a v) ∂πr) ∂μ := by
        rw [integral_prod G hG_int]; congr 1; funext a
        exact integral_prod_mul (fun u ↦ h₀ (Fin.cons a u)) (fun v ↦ h₀ (Fin.cons a v))
    _ = ∫ a, (uStatProj1 μ h a) ^ 2 ∂μ := integral_congr_ae <|
        (uStatProj1_ae_eq_integral_finCons_sub μ (hh2.integrable one_le_two)).mono fun a ha ↦ by
          dsimp only [h₀]; rw [← ha, sq]

/-- For any two embeddings $e_1, e_2 : \mathrm{Fin}\,(r + 1) \hookrightarrow \mathrm{Fin}\,n$,
$|\mathrm{Cov}_{\mu^{\otimes n}}(h(\cdot \circ e_1), h(\cdot \circ e_2))| \le
\mathrm{Var}_{\mu^{\otimes (r + 1)}}(h)$. -/
theorem abs_covariance_comp_embedding_le {h : (Fin (r + 1) → α) → ℝ}
    (hh2 : MemLp h 2 (Measure.pi fun _ : Fin (r + 1) ↦ μ)) (e₁ e₂ : Fin (r + 1) ↪ Fin n) :
    |cov[fun x : Fin n → α ↦ h (x ∘ e₁), fun x : Fin n → α ↦ h (x ∘ e₂);
      Measure.pi fun _ : Fin n ↦ μ]| ≤ Var[h; Measure.pi fun _ : Fin (r + 1) ↦ μ] := by
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ μ
  let h₀ : (Fin (r + 1) → α) → ℝ := fun y ↦ h y - uStatMean μ h
  have hh₀ : MemLp h₀ 2 (Measure.pi fun _ : Fin (r + 1) ↦ μ) := hh2.sub (memLp_const _)
  have hsq (e : Fin (r + 1) ↪ Fin n) :
      ∫ x, (h₀ (x ∘ e)) ^ 2 ∂Pn = Var[h; Measure.pi fun _ : Fin (r + 1) ↦ μ] := by
    rw [variance_eq_integral hh2.aemeasurable]
    exact integral_comp_mp (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ μ) e)
      (hh₀.aestronglyMeasurable.pow 2)
  have hL (e : Fin (r + 1) ↪ Fin n) : MemLp (fun x : Fin n → α ↦ h₀ (x ∘ e)) 2 Pn :=
    hh₀.comp_measurePreserving (TauCeti.measurePreserving_pi_comp_embedding _ e)
  rw [covariance, integral_comp_emb μ hh2.aestronglyMeasurable e₁,
    integral_comp_emb μ hh2.aestronglyMeasurable e₂]
  calc |∫ x, h₀ (x ∘ e₁) * h₀ (x ∘ e₂) ∂Pn|
      ≤ ∫ x, |h₀ (x ∘ e₁) * h₀ (x ∘ e₂)| ∂Pn := abs_integral_le_integral_abs
    _ ≤ ∫ x, ((h₀ (x ∘ e₁)) ^ 2 + (h₀ (x ∘ e₂)) ^ 2) / 2 ∂Pn :=
        integral_mono ((hL e₁).integrable_mul (hL e₂)).abs
          (((hL e₁).integrable_sq.add (hL e₂).integrable_sq).div_const 2) fun x ↦ by
            rw [abs_mul]; nlinarith [sq_nonneg (|h₀ (x ∘ e₁)| - |h₀ (x ∘ e₂)|),
              sq_abs (h₀ (x ∘ e₁)), sq_abs (h₀ (x ∘ e₂))]
    _ = Var[h; Measure.pi fun _ : Fin (r + 1) ↦ μ] := by
        rw [integral_div, integral_add (hL e₁).integrable_sq (hL e₂).integrable_sq, hsq e₁, hsq e₂]
        ring

private lemma covariance_comp_embedding_proj1 {h : (Fin (r + 1) → α) → ℝ}
    (hh_sym : IsSymmetricKernel h) (hh2 : MemLp h 2 (Measure.pi fun _ : Fin (r + 1) ↦ μ))
    (e : Fin (r + 1) ↪ Fin n) (j : Fin n) :
    cov[fun x : Fin n → α ↦ h (x ∘ e), fun x : Fin n → α ↦ uStatProj1 μ h (x j);
      Measure.pi fun _ : Fin n ↦ μ] =
      if j ∈ Finset.univ.image e then ∫ a, (uStatProj1 μ h a) ^ 2 ∂μ else 0 := by
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ μ
  let πr : Measure (Fin r → α) := Measure.pi fun _ : Fin r ↦ μ
  have hg2 := memLp_two_uStatProj1 μ hh2
  split_ifs with hj
  · obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hj
    let e' : Fin (r + 1) ↪ Fin n := (Equiv.swap 0 i₀).toEmbedding.trans e
    have he'_0 : e' 0 = j := by simp [e', hi₀]
    rw [show (fun x : Fin n → α ↦ h (x ∘ e)) = fun x ↦ h (x ∘ e') from
        funext fun x ↦ (hh_sym (Equiv.swap 0 i₀) (x ∘ e)).symm,
      covariance, integral_comp_emb μ hh2.aestronglyMeasurable e',
      integral_comp_eval (μ := fun _ : Fin n ↦ μ) hg2.aestronglyMeasurable,
      integral_uStatProj1 μ (hh2.integrable one_le_two)]
    simp_rw [sub_zero, show ∀ x : Fin n → α, uStatProj1 μ h (x j) = uStatProj1 μ h ((x ∘ e') 0) from
      fun x ↦ by simp [he'_0]]
    let h₀ : (Fin (r + 1) → α) → ℝ := fun y ↦ h y - uStatMean μ h
    have hint_π : Integrable (fun y : Fin (r + 1) → α ↦ h₀ y * uStatProj1 μ h (y 0))
        (Measure.pi fun _ : Fin (r + 1) ↦ μ) :=
      (hh2.sub (memLp_const _)).integrable_mul
        (hg2.comp_measurePreserving (measurePreserving_eval _ 0))
    have hint_prod : Integrable (fun p : α × (Fin r → α) ↦
        h₀ (Fin.cons p.1 p.2) * uStatProj1 μ h p.1) (μ.prod πr) := by
      simpa only [Function.comp_def, Fin.cons_zero] using
        (measurePreserving_finCons (r := r) μ).integrable_comp_of_integrable hint_π
    calc ∫ x, h₀ (x ∘ e') * uStatProj1 μ h ((x ∘ e') 0) ∂Pn
        = ∫ y, h₀ y * uStatProj1 μ h (y 0) ∂(Measure.pi fun _ : Fin (r + 1) ↦ μ) :=
          integral_comp_mp (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ μ) e')
            hint_π.aestronglyMeasurable
      _ = ∫ p : α × (Fin r → α), h₀ (Fin.cons p.1 p.2) * uStatProj1 μ h p.1 ∂(μ.prod πr) := by
          simpa only [Fin.cons_zero] using
            (integral_comp_mp (measurePreserving_finCons (r := r) μ)
              hint_π.aestronglyMeasurable).symm
      _ = ∫ a, (∫ u, h₀ (Fin.cons a u) ∂πr) * uStatProj1 μ h a ∂μ := by
          rw [integral_prod _ hint_prod]; congr 1; funext a; dsimp only
          exact integral_mul_const _ _
      _ = ∫ a, (uStatProj1 μ h a) ^ 2 ∂μ := integral_congr_ae <|
          (uStatProj1_ae_eq_integral_finCons_sub μ (hh2.integrable one_le_two)).mono fun a ha ↦ by
            dsimp only [h₀]; rw [← ha, sq]
  · let ej : Fin 1 ↪ Fin n := ⟨fun _ ↦ j, fun a b _ ↦ Subsingleton.elim a b⟩
    exact (indepFun_comp_embedding_of_disjoint μ e ej hh2.aemeasurable
      (hg2.comp_measurePreserving (measurePreserving_eval (fun _ : Fin 1 ↦ μ) 0)).aemeasurable
      (Finset.disjoint_right.mpr fun _ hk ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hk; exact hj)).covariance_eq_zero
      (hh2.comp_measurePreserving (TauCeti.measurePreserving_pi_comp_embedding _ e))
      (hg2.comp_measurePreserving (measurePreserving_eval _ j))

/-- Exact Hájek projection orthogonality: for $r + 1 \le n$ and symmetric
$h \in L^2(\mu^{\otimes (r + 1)})$,
$\mathrm{Cov}_{\mu^{\otimes n}}(U_n - \theta, \hat{U}_n) =
\mathrm{Var}_{\mu^{\otimes n}}(\hat{U}_n)$. -/
theorem covariance_orderedUStatistic_uStatHajekProj_pi (hrn : r + 1 ≤ n)
    {h : (Fin (r + 1) → α) → ℝ} (hh_sym : IsSymmetricKernel h)
    (hh2 : MemLp h 2 (Measure.pi fun _ : Fin (r + 1) ↦ μ)) :
    cov[fun x : Fin n → α ↦ orderedUStatistic h x - uStatMean μ h, uStatHajekProj μ h;
      Measure.pi fun _ : Fin n ↦ μ] =
      Var[uStatHajekProj (n := n) μ h; Measure.pi fun _ : Fin n ↦ μ] := by
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ μ
  have hn1 : 1 ≤ n := le_trans (Nat.succ_le_succ (Nat.zero_le r)) hrn
  have hN_ne : ((Fintype.card (Fin (r + 1) ↪ Fin n) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr
      ⟨⟨Fin.castLE hrn, Fin.castLE_injective hrn⟩⟩).ne'
  have hmem_e (e : Fin (r + 1) ↪ Fin n) : MemLp (fun x : Fin n → α ↦ h (x ∘ e)) 2 Pn :=
    hh2.comp_measurePreserving (TauCeti.measurePreserving_pi_comp_embedding _ e)
  have hmem_j (j : Fin n) : MemLp (fun x : Fin n → α ↦ uStatProj1 μ h (x j)) 2 Pn :=
    (memLp_two_uStatProj1 μ hh2).comp_measurePreserving (measurePreserving_eval _ j)
  rw [covariance_sub_const_left (integrable_orderedUStatistic_pi μ (hh2.integrable one_le_two)),
    show (fun x : Fin n → α ↦ orderedUStatistic h x) = fun x ↦
      ((Fintype.card (Fin (r + 1) ↪ Fin n) : ℕ) : ℝ)⁻¹ * ∑ e : Fin (r + 1) ↪ Fin n, h (x ∘ e) from
      funext fun x ↦ by rw [orderedUStatistic_def, smul_eq_mul],
    show uStatHajekProj (n := n) μ h =
      fun x ↦ (((r + 1 : ℕ) : ℝ) / (n : ℝ)) * ∑ j : Fin n, uStatProj1 μ h (x j) from rfl,
    covariance_const_mul_left, covariance_const_mul_right,
    covariance_fun_sum_left hmem_e (memLp_finsetSum Finset.univ fun j _ ↦ hmem_j j)]
  have hinner (e : Fin (r + 1) ↪ Fin n) :
      cov[fun x : Fin n → α ↦ h (x ∘ e), fun x : Fin n → α ↦ ∑ j : Fin n, uStatProj1 μ h (x j); Pn]
        = (r + 1 : ℝ) * ∫ a, (uStatProj1 μ h a) ^ 2 ∂μ := by
    rw [covariance_fun_sum_right hmem_j (hmem_e e),
      Finset.sum_congr rfl fun j _ ↦ covariance_comp_embedding_proj1 μ hh_sym hh2 e j,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      show (Finset.univ.filter fun j : Fin n ↦ j ∈ Finset.univ.image e) = Finset.univ.image e by
        ext j; simp,
      Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
    push_cast; rfl
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [show (fun x : Fin n → α ↦ (((r + 1 : ℕ) : ℝ) / (n : ℝ)) *
        ∑ j : Fin n, uStatProj1 μ h (x j)) = uStatHajekProj (n := n) μ h from rfl,
    variance_uStatHajekProj_pi μ hn1 hh2, variance_uStatProj1_eq_integral_sq μ hh2]
  push_cast; field_simp [hN_ne]

/-- Pythagorean decomposition of the Hájek projection remainder: for $r + 1 \le n$ and symmetric
$h \in L^2(\mu^{\otimes (r + 1)})$,
$\int (U_n - \theta - \hat{U}_n)^2\,\mathrm{d}\mu^{\otimes n} =
\mathrm{Var}_{\mu^{\otimes n}}(U_n) - \mathrm{Var}_{\mu^{\otimes n}}(\hat{U}_n)$. -/
theorem integral_sub_uStatHajekProj_sq_eq_variance_sub (hrn : r + 1 ≤ n)
    {h : (Fin (r + 1) → α) → ℝ} (hh_sym : IsSymmetricKernel h)
    (hh2 : MemLp h 2 (Measure.pi fun _ : Fin (r + 1) ↦ μ)) :
    ∫ x, (orderedUStatistic h x - uStatMean μ h - uStatHajekProj μ h x) ^ 2
        ∂(Measure.pi fun _ : Fin n ↦ μ) =
      Var[fun x : Fin n → α ↦ orderedUStatistic h x; Measure.pi fun _ : Fin n ↦ μ] -
        Var[uStatHajekProj (n := n) μ h; Measure.pi fun _ : Fin n ↦ μ] := by
  have hne : Nonempty (Fin (r + 1) ↪ Fin n) := ⟨⟨Fin.castLE hrn, Fin.castLE_injective hrn⟩⟩
  have hU_mem : MemLp (fun x : Fin n → α ↦ orderedUStatistic h x - uStatMean μ h) 2
      (Measure.pi fun _ : Fin n ↦ μ) := (memLp_two_orderedUStatistic_pi μ hh2).sub (memLp_const _)
  have hH_mem := memLp_two_uStatHajekProj (n := n) μ hh2
  have hsub_aem : AEMeasurable
      (fun x : Fin n → α ↦ orderedUStatistic h x - uStatMean μ h - uStatHajekProj μ h x)
      (Measure.pi fun _ : Fin n ↦ μ) := (hU_mem.sub hH_mem).aemeasurable
  have hmean : ∫ x, (orderedUStatistic h x - uStatMean μ h - uStatHajekProj μ h x)
      ∂(Measure.pi fun _ : Fin n ↦ μ) = 0 := by
    rw [integral_sub (hU_mem.integrable one_le_two) (hH_mem.integrable one_le_two),
      integral_sub (integrable_orderedUStatistic_pi μ (hh2.integrable one_le_two))
        (integrable_const _), integral_orderedUStatistic_pi hne μ (hh2.integrable one_le_two),
      integral_const, probReal_univ, one_smul, uStatMean_def, sub_self,
      integral_uStatHajekProj_pi μ (hh2.integrable one_le_two), sub_self]
  have hv := variance_fun_sub hU_mem hH_mem
  rw [variance_eq_integral hsub_aem, hmean,
    variance_sub_const (memLp_two_orderedUStatistic_pi μ hh2).aestronglyMeasurable,
    covariance_orderedUStatistic_uStatHajekProj_pi μ hrn hh_sym hh2] at hv
  simp_rw [sub_zero] at hv; linarith

private lemma card_filter_eq_on_le (s : Finset (Fin (r + 1))) (f : Fin (r + 1) → Fin n)
    (hf : Set.InjOn f s) :
    (Finset.univ.filter fun e : Fin (r + 1) ↪ Fin n ↦ ∀ i ∈ s, e i = f i).card ≤
      (n - s.card).descFactorial (r + 1 - s.card) := by
  classical
  let φ : {e : Fin (r + 1) ↪ Fin n // ∀ i ∈ s, e i = f i} →
      ({i : Fin (r + 1) // i ∉ s} ↪ {k : Fin n // k ∉ s.image f}) := fun ⟨e, he⟩ ↦
    ⟨fun ⟨i, hi⟩ ↦ ⟨e i, fun hk ↦ by
        obtain ⟨j, hj, hfj⟩ := Finset.mem_image.mp hk
        exact hi (e.injective ((he j hj).trans hfj) ▸ hj)⟩,
      fun ⟨_, _⟩ ⟨_, _⟩ hEq ↦ Subtype.ext (e.injective (congrArg Subtype.val hEq))⟩
  have hφ : Function.Injective φ := fun ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ hEq ↦ Subtype.ext <|
    DFunLike.ext _ _ fun i ↦ if hi : i ∈ s then (h₁ i hi).trans (h₂ i hi).symm
      else congrArg Subtype.val (DFunLike.congr_fun hEq ⟨i, hi⟩)
  rw [← Fintype.card_subtype]
  refine (Fintype.card_le_of_injective φ hφ).trans_eq ?_
  rw [Fintype.card_embedding_eq, Fintype.card_subtype_compl, Fintype.card_subtype_compl,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe,
    Finset.card_image_of_injOn hf]

private lemma card_overlap_eq_one_le (e₁ : Fin (r + 1) ↪ Fin n) :
    (Finset.univ.filter fun e₂ : Fin (r + 1) ↪ Fin n ↦
      ((Finset.univ.image e₁) ∩ (Finset.univ.image e₂)).card = 1).card ≤
        (r + 1) ^ 2 * (n - 1).descFactorial r := by
  classical
  have hsub : (Finset.univ.filter fun e₂ : Fin (r + 1) ↪ Fin n ↦
        ((Finset.univ.image e₁) ∩ (Finset.univ.image e₂)).card = 1) ⊆
      Finset.univ.biUnion fun p : Fin (r + 1) × Fin (r + 1) ↦
        Finset.univ.filter fun e₂ : Fin (r + 1) ↪ Fin n ↦ ∀ i ∈ ({p.2} : Finset _), e₂ i = e₁ p.1 :=
    fun e₂ he₂ ↦ by
      obtain ⟨k, hk⟩ := Finset.card_pos.mp ((Finset.mem_filter.mp he₂).2 ▸ Nat.zero_lt_one)
      obtain ⟨i₁, _, hi₁⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hk).1
      obtain ⟨i₂, _, hi₂⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hk).2
      exact Finset.mem_biUnion.mpr ⟨(i₁, i₂), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ by
          rw [Finset.mem_singleton.mp hi]; exact hi₂.trans hi₁.symm⟩⟩
  refine ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans <|
    (Finset.sum_le_sum fun p _ ↦ by
      simpa only [Finset.card_singleton, Nat.add_sub_cancel] using
        card_filter_eq_on_le {p.2} (fun _ ↦ e₁ p.1) (by simp [Set.injOn_singleton])).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul, sq]

private lemma card_overlap_ge_two_le (e₁ : Fin (r + 1) ↪ Fin n) :
    (Finset.univ.filter fun e₂ : Fin (r + 1) ↪ Fin n ↦
      2 ≤ ((Finset.univ.image e₁) ∩ (Finset.univ.image e₂)).card).card ≤
        (r + 1) ^ 4 * (n - 2).descFactorial (r - 1) := by
  classical
  let idx : Finset ((Fin (r + 1) × Fin (r + 1)) × Fin (r + 1) × Fin (r + 1)) :=
    Finset.univ.filter fun q ↦ q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2
  let f (q : (Fin (r + 1) × Fin (r + 1)) × Fin (r + 1) × Fin (r + 1)) : Fin (r + 1) → Fin n :=
    fun j ↦ if j = q.2.1 then e₁ q.1.1 else e₁ q.1.2
  have hsub : (Finset.univ.filter fun e₂ : Fin (r + 1) ↪ Fin n ↦
        2 ≤ ((Finset.univ.image e₁) ∩ (Finset.univ.image e₂)).card) ⊆
      idx.biUnion fun q ↦ Finset.univ.filter fun e₂ : Fin (r + 1) ↪ Fin n ↦
        ∀ i ∈ ({q.2.1, q.2.2} : Finset _), e₂ i = f q i := fun e₂ he₂ ↦ by
    obtain ⟨k₁, hk₁, k₂, hk₂, hk12⟩ := Finset.one_lt_card.mp
      (Nat.lt_of_lt_of_le Nat.one_lt_two (Finset.mem_filter.mp he₂).2)
    obtain ⟨i₁, _, hi₁⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hk₁).1
    obtain ⟨j₁, _, hj₁⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hk₁).2
    obtain ⟨i₂, _, hi₂⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hk₂).1
    obtain ⟨j₂, _, hj₂⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hk₂).2
    have hi12 : i₁ ≠ i₂ := fun hEq ↦ hk12 (by rw [← hi₁, ← hi₂, hEq])
    have hj12 : j₁ ≠ j₂ := fun hEq ↦ hk12 (by rw [← hj₁, ← hj₂, hEq])
    refine Finset.mem_biUnion.mpr ⟨((i₁, i₂), (j₁, j₂)),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi12, hj12⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ ?_⟩⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simpa [f] using hj₁.trans hi₁.symm
    · rw [Finset.mem_singleton.mp hi]; simpa [f, hj12.symm] using hj₂.trans hi₂.symm
  refine ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans <|
    (Finset.sum_le_sum (g := fun _ ↦ (n - 2).descFactorial (r - 1)) fun q hq ↦ ?_).trans ?_
  · obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hq).2
    have hinj : Set.InjOn (f q) ({q.2.1, q.2.2} : Finset _) := by
      intro a ha b hb hEq
      simp only [Finset.coe_pair, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        simp_all [f, h2.symm, e₁.injective.ne h1, (e₁.injective.ne h1).symm]
    simpa only [Finset.card_pair h2, show r + 1 - 2 = r - 1 by omega] using
      card_filter_eq_on_le {q.2.1, q.2.2} (f q) hinj
  · rw [Finset.sum_const, smul_eq_mul]
    refine Nat.mul_le_mul_right _ ?_
    have hle : idx.card ≤
        (Finset.univ : Finset ((Fin (r + 1) × Fin (r + 1)) × Fin (r + 1) × Fin (r + 1))).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, pow_succ, pow_zero,
      one_mul, mul_assoc] using hle

private lemma uStat_sub_hajek_eq_zero_of_deg_one (hn : 1 ≤ n) (h : (Fin 1 → α) → ℝ)
    (x : Fin n → α) :
    orderedUStatistic h x - uStatMean (r := 0) μ h - uStatHajekProj (r := 0) μ h x = 0 := by
  let Φ : (Fin 1 ↪ Fin n) ≃ Fin n :=
    ⟨fun e ↦ e 0, fun i ↦ ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩,
      fun e ↦ DFunLike.ext _ _ fun a ↦ by rw [Subsingleton.elim a 0]; rfl, fun _ ↦ rfl⟩
  have hg_eq (a : α) :
      uStatProj1 (r := 0) μ h a = h (fun _ : Fin 1 ↦ a) - uStatMean (r := 0) μ h := by
    rw [uStatProj1_def]
    simp_rw [show ∀ y : Fin 1 → α, Function.update y 0 a = fun _ ↦ a from
      fun _ ↦ funext fun i ↦ by rw [Subsingleton.elim i 0]; simp]
    rw [integral_const, probReal_univ, one_smul]
  rw [orderedUStatistic_def, smul_eq_mul, Fintype.card_congr Φ, Fintype.card_fin,
    Fintype.sum_equiv Φ (fun e ↦ h (x ∘ e)) (fun i ↦ h (fun _ ↦ x i))
      (fun e ↦ congrArg h (funext fun a ↦ by rw [Subsingleton.elim a 0]; rfl)),
    uStatHajekProj_def]
  simp_rw [hg_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast; field_simp [hn_ne]; ring

/-- Explicit $O(n^{-2})$ mean-square bound for the Hájek projection remainder: for
$n \ge \max(r + 1, 2)$ and symmetric $h \in L^2(\mu^{\otimes (r + 1)})$,
$\int (U_n - \theta - \hat{U}_n)^2\,\mathrm{d}\mu^{\otimes n} \le
\frac{(r + 1)^4 \mathrm{Var}_{\mu^{\otimes (r + 1)}}(h)}{n (n - 1)}$. -/
theorem integral_sub_uStatHajekProj_sq_le (hrn : r + 1 ≤ n) (hn2 : 2 ≤ n)
    {h : (Fin (r + 1) → α) → ℝ} (hh_sym : IsSymmetricKernel h)
    (hh2 : MemLp h 2 (Measure.pi fun _ : Fin (r + 1) ↦ μ)) :
    ∫ x, (orderedUStatistic h x - uStatMean μ h - uStatHajekProj μ h x) ^ 2
        ∂(Measure.pi fun _ : Fin n ↦ μ) ≤
      ((r + 1 : ℝ) ^ 4 * Var[h; Measure.pi fun _ : Fin (r + 1) ↦ μ]) /
        ((n : ℝ) * ((n : ℝ) - 1)) := by
  classical
  have hn1 : 1 ≤ n := le_trans (by decide : 1 ≤ 2) hn2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn2; linarith
  rcases eq_or_ne r 0 with rfl | hr
  · simp_rw [uStat_sub_hajek_eq_zero_of_deg_one μ hn1 h, zero_pow two_ne_zero, integral_zero]
    exact div_nonneg (mul_nonneg (by positivity) (variance_nonneg _ _)) (by positivity)
  · let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ μ
    let π : Measure (Fin (r + 1) → α) := Measure.pi fun _ : Fin (r + 1) ↦ μ
    let N : ℕ := Fintype.card (Fin (r + 1) ↪ Fin n)
    have hN_eq : N = n.descFactorial (r + 1) := by
      simp only [N, Fintype.card_embedding_eq, Fintype.card_fin]
    have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hN_eq ▸ Nat.descFactorial_pos.mpr hrn)).ne'
    have hN1 : N = n * (n - 1).descFactorial r := by
      rw [hN_eq]; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
      simpa [Nat.add_sub_cancel] using Nat.succ_descFactorial_succ m r
    have hN2 : N = n * (n - 1) * (n - 2).descFactorial (r - 1) := by
      rw [hN_eq]; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn2
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hr)
      rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
        show k + 1 - 1 = k by omega, Nat.succ_descFactorial_succ (m + 1) (k + 1),
        Nat.succ_descFactorial_succ m k, mul_assoc]
    let ζ₁ : ℝ := ∫ a, (uStatProj1 μ h a) ^ 2 ∂μ
    have hinner_le (e₁ : Fin (r + 1) ↪ Fin n) :
        ∑ e₂ : Fin (r + 1) ↪ Fin n,
            cov[fun x : Fin n → α ↦ h (x ∘ e₁), fun x : Fin n → α ↦ h (x ∘ e₂); Pn] ≤
          ((r + 1 : ℝ) ^ 2 * ((n - 1).descFactorial r : ℝ)) * ζ₁ +
            ((r + 1 : ℝ) ^ 4 * ((n - 2).descFactorial (r - 1) : ℝ)) * Var[h; π] := by
      let ov : (Fin (r + 1) ↪ Fin n) → ℕ :=
        fun e₂ ↦ ((Finset.univ.image e₁) ∩ (Finset.univ.image e₂)).card
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e₂ ↦ ov e₂ = 0),
        Finset.sum_eq_zero fun e₂ he₂ ↦
          covariance_comp_embedding_eq_zero_of_disjoint μ hh2 (Finset.mem_filter.mp he₂).2,
        zero_add, ← Finset.sum_filter_add_sum_filter_not _ (fun e₂ ↦ ov e₂ = 1),
        show (Finset.univ.filter (fun e₂ ↦ ¬ov e₂ = 0)).filter (fun e₂ ↦ ov e₂ = 1) =
            Finset.univ.filter (fun e₂ ↦ ov e₂ = 1) by ext e₂; simp; omega,
        show (Finset.univ.filter (fun e₂ ↦ ¬ov e₂ = 0)).filter (fun e₂ ↦ ¬ov e₂ = 1) =
            Finset.univ.filter (fun e₂ ↦ 2 ≤ ov e₂) by ext e₂; simp; omega]
      refine add_le_add ?_ ?_
      · rw [Finset.sum_congr rfl fun e₂ he₂ ↦
            covariance_comp_embedding_eq_of_card_inter_eq_one μ hh_sym hh2
              (Finset.mem_filter.mp he₂).2, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_overlap_eq_one_le e₁)
          (integral_nonneg fun _ ↦ sq_nonneg _)
      · exact (Finset.sum_le_sum fun e₂ _ ↦ (le_abs_self _).trans
          (abs_covariance_comp_embedding_le μ hh2 e₁ e₂)).trans <| by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_overlap_ge_two_le e₁)
            (variance_nonneg h π)
    have hvar_U_le : Var[fun x : Fin n → α ↦ orderedUStatistic h x; Pn] ≤
        ((r + 1 : ℝ) ^ 2) * ζ₁ / (n : ℝ) +
          ((r + 1 : ℝ) ^ 4 * Var[h; π]) / ((n : ℝ) * ((n : ℝ) - 1)) := by
      rw [show (fun x : Fin n → α ↦ orderedUStatistic h x) = fun x ↦ ((N : ℝ)⁻¹) *
            ∑ e : Fin (r + 1) ↪ Fin n, h (x ∘ e) from
            funext fun x ↦ by rw [orderedUStatistic_def, smul_eq_mul],
        variance_const_mul, inv_pow,
        variance_fun_sum (X := fun (e : Fin (r + 1) ↪ Fin n) (x : Fin n → α) ↦ h (x ∘ e)) fun e ↦
          hh2.comp_measurePreserving (TauCeti.measurePreserving_pi_comp_embedding _ e)]
      refine (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun e₁ _ ↦ hinner_le e₁).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])) (by positivity)).trans_eq ?_
      have hd1 : ((n - 1).descFactorial r : ℝ) = (N : ℝ) / (n : ℝ) := by
        have h1 : (N : ℝ) = (n : ℝ) * ((n - 1).descFactorial r : ℝ) := by exact_mod_cast hN1
        rw [h1]; field_simp [hn_pos.ne']
      have hd2 : ((n - 2).descFactorial (r - 1) : ℝ) = (N : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
        have h2 : (N : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n - 2).descFactorial (r - 1) : ℝ) := by
          rw [show ((n : ℝ) - 1) = ((n - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hn1, Nat.cast_one]]
          exact_mod_cast hN2
        rw [h2]; field_simp [hn_pos.ne', hn1_pos.ne']
      rw [hd1, hd2]; dsimp only [N] at hN_ne ⊢; field_simp [hN_ne, hn_pos.ne', hn1_pos.ne']
    rw [integral_sub_uStatHajekProj_sq_eq_variance_sub μ hrn hh_sym hh2,
      variance_uStatHajekProj_pi μ hn1 hh2, variance_uStatProj1_eq_integral_sq μ hh2]
    linarith [hvar_U_le]

/-- Explicit $O(n^{-1})$ mean-square bound for the $\sqrt{n}$-scaled Hájek projection remainder. -/
theorem integral_sqrt_mul_sub_uStatHajekProj_sq_le (hrn : r + 1 ≤ n) (hn2 : 2 ≤ n)
    {h : (Fin (r + 1) → α) → ℝ} (hh_sym : IsSymmetricKernel h)
    (hh2 : MemLp h 2 (Measure.pi fun _ : Fin (r + 1) ↦ μ)) :
    ∫ x, (√(n : ℝ) * (orderedUStatistic h x - uStatMean μ h - uStatHajekProj μ h x)) ^ 2
        ∂(Measure.pi fun _ : Fin n ↦ μ) ≤
      ((r + 1 : ℝ) ^ 4 * Var[h; Measure.pi fun _ : Fin (r + 1) ↦ μ]) / ((n : ℝ) - 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  simp_rw [mul_pow, Real.sq_sqrt hn_pos.le, integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (integral_sub_uStatHajekProj_sq_le μ hrn hn2 hh_sym hh2)
    hn_pos.le).trans_eq ?_
  field_simp [hn_pos.ne']

/-- The $\sqrt{n}$-scaled Hájek projection remainder converges to $0$ in $L^2(\mu^{\otimes n})$. -/
theorem tendsto_integral_sqrt_mul_sub_uStatHajekProj_sq {h : (Fin (r + 1) → α) → ℝ}
    (hh_sym : IsSymmetricKernel h) (hh2 : MemLp h 2 (Measure.pi fun _ : Fin (r + 1) ↦ μ)) :
    Tendsto (fun n : ℕ ↦
        ∫ x : Fin n → α,
          (√(n : ℝ) * (orderedUStatistic h x - uStatMean μ h - uStatHajekProj μ h x)) ^ 2
            ∂(Measure.pi fun _ : Fin n ↦ μ))
      atTop (𝓝 0) := by
  let C : ℝ := (r + 1 : ℝ) ^ 4 * Var[h; Measure.pi fun _ : Fin (r + 1) ↦ μ]
  refine squeeze_zero' (g := fun n : ℕ ↦ C / ((n : ℝ) - 1))
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
    ((tendsto_const_nhds (x := C)).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))))
  filter_upwards [eventually_ge_atTop (max (r + 1) 2)] with n hn
  exact integral_sqrt_mul_sub_uStatHajekProj_sq_le μ
    (le_trans (le_max_left _ _) hn) (le_trans (le_max_right _ _) hn) hh_sym hh2

/-- The $\sqrt{n}$-scaled Hájek projection remainder converges to $0$ in probability under
$\mu^{\otimes n}$. -/
theorem tendsto_measureReal_abs_sqrt_mul_sub_uStatHajekProj_ge {h : (Fin (r + 1) → α) → ℝ}
    (hh_sym : IsSymmetricKernel h) (hh2 : MemLp h 2 (Measure.pi fun _ : Fin (r + 1) ↦ μ))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
        {x : Fin n → α |
          ε ≤ |√(n : ℝ) * (orderedUStatistic h x - uStatMean μ h - uStatHajekProj μ h x)|})
      atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (by
    simpa only [zero_div] using
      (tendsto_integral_sqrt_mul_sub_uStatHajekProj_sq μ hh_sym hh2).div_const (ε ^ 2))
  have hmem : MemLp (fun x : Fin n → α ↦
      √(n : ℝ) * (orderedUStatistic h x - uStatMean μ h - uStatHajekProj μ h x)) 2
      (Measure.pi fun _ : Fin n ↦ μ) :=
    (((memLp_two_orderedUStatistic_pi μ hh2).sub (memLp_const _)).sub
      (memLp_two_uStatHajekProj μ hh2)).const_mul _
  refine ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)) ?_
  simpa only [sq_abs] using TauCeti.meas_ge_le_integral_sq_div_sq
    (Y := fun x : Fin n → α ↦
      |√(n : ℝ) * (orderedUStatistic h x - uStatMean μ h - uStatHajekProj μ h x)|)
    (by simpa only [sq_abs] using hmem.integrable_sq) hε

end HajekRemainder

/-! ### 4. Hoeffding's $U$-Statistic CLT and Joint Bivariate CLT with Linear Score -/

section CentralLimitTheorems

variable {r : ℕ} {α : Type*} [MeasurableSpace α]

/-- The $2 \times 2$ asymptotic covariance matrix for the joint limit of
$(\sqrt{n}(U_n(h; x) - \theta), n^{-1/2} \sum_{i=1}^n s(x_i))$. -/
noncomputable def uStatScoreCovMatrix (μ : Measure α) (h : (Fin (r + 1) → α) → ℝ) (s : α → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![((r + 1 : ℝ) ^ 2) * ∫ a, (uStatProj1 μ h a) ^ 2 ∂μ,
      (r + 1 : ℝ) * ∫ a, uStatProj1 μ h a * s a ∂μ],
    ![(r + 1 : ℝ) * ∫ a, uStatProj1 μ h a * s a ∂μ, ∫ a, (s a) ^ 2 ∂μ]]

/-- Defining formula for `ProbabilityTheory.uStatScoreCovMatrix`. -/
lemma uStatScoreCovMatrix_def (μ : Measure α) (h : (Fin (r + 1) → α) → ℝ) (s : α → ℝ) :
    uStatScoreCovMatrix μ h s =
      Matrix.of ![![((r + 1 : ℝ) ^ 2) * ∫ a, (uStatProj1 μ h a) ^ 2 ∂μ,
          (r + 1 : ℝ) * ∫ a, uStatProj1 μ h a * s a ∂μ],
        ![(r + 1 : ℝ) * ∫ a, uStatProj1 μ h a * s a ∂μ, ∫ a, (s a) ^ 2 ∂μ]] := rfl

@[simp] lemma uStatScoreCovMatrix_zero_zero (μ : Measure α) (h : (Fin (r + 1) → α) → ℝ)
    (s : α → ℝ) :
    uStatScoreCovMatrix μ h s 0 0 = ((r + 1 : ℝ) ^ 2) * ∫ a, (uStatProj1 μ h a) ^ 2 ∂μ := rfl

@[simp] lemma uStatScoreCovMatrix_zero_one (μ : Measure α) (h : (Fin (r + 1) → α) → ℝ)
    (s : α → ℝ) :
    uStatScoreCovMatrix μ h s 0 1 = (r + 1 : ℝ) * ∫ a, uStatProj1 μ h a * s a ∂μ := rfl

@[simp] lemma uStatScoreCovMatrix_one_zero (μ : Measure α) (h : (Fin (r + 1) → α) → ℝ)
    (s : α → ℝ) :
    uStatScoreCovMatrix μ h s 1 0 = (r + 1 : ℝ) * ∫ a, uStatProj1 μ h a * s a ∂μ := rfl

@[simp] lemma uStatScoreCovMatrix_one_one (μ : Measure α) (h : (Fin (r + 1) → α) → ℝ)
    (s : α → ℝ) :
    uStatScoreCovMatrix μ h s 1 1 = ∫ a, (s a) ^ 2 ∂μ := rfl

variable (μ : Measure α) [IsProbabilityMeasure μ]

private lemma measurePreserving_takeFin_infinitePi (n : ℕ) :
    MeasurePreserving (fun (ω : ℕ → α) (i : Fin n) ↦ ω i.val)
      (Measure.infinitePi fun _ : ℕ ↦ μ) (Measure.pi fun _ : Fin n ↦ μ) := by
  refine ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val,
    (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val)
    (MeasurableSet.univ_pi hs)]
  have hpre : (fun (ω : ℕ → α) (i : Fin n) ↦ ω i.val) ⁻¹' (Set.univ.pi s) =
      ((Finset.range n : Finset ℕ) : Set ℕ).pi
        (fun k ↦ if hk : k < n then s ⟨k, hk⟩ else Set.univ) := by
    ext ω; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Finset.mem_coe,
      Finset.mem_range]
    exact ⟨fun h k hk ↦ by simpa [dite_eq_left hk] using h ⟨k, hk⟩,
      fun h i ↦ by simpa [dite_eq_left i.isLt] using h i.val i.isLt⟩
  rw [hpre, Measure.infinitePi_pi _ fun k hk ↦ by
    rw [dite_eq_left (Finset.mem_range.mp hk)]; exact hs _]
  exact (Finset.prod_bij (fun (i : Fin n) _ ↦ i.val) (fun i _ ↦ Finset.mem_range.mpr i.isLt)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
    fun _ _ ↦ by simp).symm

private lemma tendstoInDistribution_pi_sum_multivariateGaussian
    {V : α → EuclideanSpace ℝ (Fin 2)} (hV : MemLp V 2 μ) (hmean : ∫ a, V a ∂μ = 0) :
    TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → α) ↦ (√(n : ℝ))⁻¹ • ∑ i : Fin n, V (x i))
      atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
      (multivariateGaussian 0 (TauCeti.covMatrix (μ.map V))) := by
  let Pinf : Measure (ℕ → α) := Measure.infinitePi fun _ : ℕ ↦ μ
  have hmk (k : ℕ) := measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ μ) k
  have hmap_k (k : ℕ) : Pinf.map (fun ω : ℕ → α ↦ V (ω k)) = μ.map V := by
    change Pinf.map (V ∘ Function.eval k) = μ.map V
    rw [← AEMeasurable.map_map_of_aemeasurable ((hmk k).map_eq.symm ▸ hV.aemeasurable)
      (hmk k).measurable.aemeasurable, (hmk k).map_eq]
  have hclt_inf : TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → α) ↦ (√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, V (ω k))
      atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (fun _ ↦ Pinf)
      (multivariateGaussian 0 (TauCeti.covMatrix (μ.map V))) := by
    have hm0 : ∫ ω : ℕ → α, V (ω 0) ∂(Measure.infinitePi fun _ : ℕ ↦ μ) = 0 :=
      (integral_comp_mp (hmk 0) hV.aestronglyMeasurable).trans hmean
    have hident (k : ℕ) : IdentDistrib (fun ω : ℕ → α ↦ V (ω k)) (fun ω : ℕ → α ↦ V (ω 0))
        Pinf Pinf :=
      ⟨hV.aemeasurable.comp_quasiMeasurePreserving (hmk k).quasiMeasurePreserving,
        hV.aemeasurable.comp_quasiMeasurePreserving (hmk 0).quasiMeasurePreserving,
        (hmap_k k).trans (hmap_k 0).symm⟩
    simpa only [Function.comp_apply, Function.eval, hm0, smul_zero, sub_zero] using
      tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
        (P' := multivariateGaussian 0 (TauCeti.covMatrix (μ.map V))) (Z := id)
        ((iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ ↦ hV.aemeasurable.mk V) fun _ ↦
          hV.aemeasurable.measurable_mk).congr fun k ↦
            (hmk k).quasiMeasurePreserving.ae_eq_comp hV.aemeasurable.ae_eq_mk.symm)
        hident (hV.comp_measurePreserving (hmk 0)) (hmap_k 0 ▸ HasLaw.id)
  have hae (n : ℕ) : AEMeasurable
      (fun x : Fin n → α ↦ (√(n : ℝ))⁻¹ • ∑ i : Fin n, V (x i)) (Measure.pi fun _ : Fin n ↦ μ) :=
    (measurable_const_smul (√(n : ℝ))⁻¹).comp_aemeasurable
      (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hV.aemeasurable.comp_quasiMeasurePreserving
        (measurePreserving_eval (fun _ : Fin n ↦ μ) i).quasiMeasurePreserving)
  refine ⟨hae, hclt_inf.aemeasurable_limit, ?_⟩
  have hlaw (n : ℕ) :
      (Measure.pi fun _ : Fin n ↦ μ).map
          (fun x : Fin n → α ↦ (√(n : ℝ))⁻¹ • ∑ i : Fin n, V (x i)) =
        Pinf.map (fun ω : ℕ → α ↦ (√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, V (ω k)) := by
    have hmp := measurePreserving_takeFin_infinitePi μ n
    rw [← hmp.map_eq, AEMeasurable.map_map_of_aemeasurable (hmp.map_eq.symm ▸ hae n)
      hmp.measurable.aemeasurable]
    congr 1; funext ω; exact congrArg _ (Fin.sum_univ_eq_sum_range (fun k ↦ V (ω k)) n)
  have hpm (n : ℕ) :
      ((Measure.pi fun _ : Fin n ↦ μ).map
          (fun x : Fin n → α ↦ (√(n : ℝ))⁻¹ • ∑ i : Fin n, V (x i))).toProbabilityMeasure =
      (Pinf.map (fun ω : ℕ → α ↦
          (√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, V (ω k))).toProbabilityMeasure :=
    (Measure.toProbabilityMeasure_inj _ _).mpr (hlaw n)
  simpa only [hpm] using hclt_inf.tendsto

private lemma memLp_two_uStatScoreVec {h : (Fin (r + 1) → α) → ℝ}
    (hh2 : MemLp h 2 (Measure.pi fun _ : Fin (r + 1) ↦ μ)) {s : α → ℝ} (hs2 : MemLp s 2 μ) :
    MemLp (fun a : α ↦ WithLp.toLp 2 ![(r + 1 : ℝ) * uStatProj1 μ h a, s a]) 2 μ :=
  (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp_memLp' (memLp_pi_iff.mpr fun i ↦ by
      fin_cases i
      · exact (memLp_two_uStatProj1 μ hh2).const_mul (r + 1 : ℝ)
      · exact hs2)

private lemma covMatrix_uStatScoreVec {h : (Fin (r + 1) → α) → ℝ}
    (hh2 : MemLp h 2 (Measure.pi fun _ : Fin (r + 1) ↦ μ)) {s : α → ℝ} (hs2 : MemLp s 2 μ)
    (hs0 : ∫ a, s a ∂μ = 0) :
    TauCeti.covMatrix (μ.map (fun a : α ↦ WithLp.toLp 2 ![(r + 1 : ℝ) * uStatProj1 μ h a, s a])) =
      uStatScoreCovMatrix μ h s := by
  have hg0 : ∫ a, (r + 1 : ℝ) * uStatProj1 μ h a ∂μ = 0 := by
    rw [integral_const_mul, integral_uStatProj1 μ (hh2.integrable one_le_two), mul_zero]
  ext i j; rw [covMatrix_map_apply (memLp_two_uStatScoreVec μ hh2 hs2) i j]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      uStatScoreCovMatrix_zero_zero, uStatScoreCovMatrix_zero_one, uStatScoreCovMatrix_one_zero,
      uStatScoreCovMatrix_one_one, covariance, hg0, hs0, sub_zero]
  · simp_rw [show ∀ a, ((r + 1 : ℝ) * uStatProj1 μ h a) * ((r + 1 : ℝ) * uStatProj1 μ h a) =
      ((r + 1 : ℝ) ^ 2) * (uStatProj1 μ h a) ^ 2 from fun _ ↦ by ring]; exact integral_const_mul _ _
  · simp_rw [mul_assoc]; exact integral_const_mul _ _
  · simp_rw [show ∀ a, s a * ((r + 1 : ℝ) * uStatProj1 μ h a) =
      (r + 1 : ℝ) * (uStatProj1 μ h a * s a) from fun _ ↦ by ring]; exact integral_const_mul _ _
  · simp_rw [sq]

/-- The joint asymptotic covariance matrix `uStatScoreCovMatrix μ h s` is positive semidefinite
for any $h \in L^2(\mu^{\otimes (r + 1)})$ and centered score $s \in L^2(\mu)$. -/
theorem posSemidef_uStatScoreCovMatrix {h : (Fin (r + 1) → α) → ℝ}
    (hh2 : MemLp h 2 (Measure.pi fun _ : Fin (r + 1) ↦ μ)) {s : α → ℝ} (hs2 : MemLp s 2 μ)
    (hs0 : ∫ a, s a ∂μ = 0) : (uStatScoreCovMatrix μ h s).PosSemidef :=
  covMatrix_uStatScoreVec μ hh2 hs2 hs0 ▸
    posSemidef_covMatrix_map (memLp_two_uStatScoreVec μ hh2 hs2)

/-- **Joint bivariate central limit theorem for a $U$-statistic and a linear score sum**: for a
symmetric kernel $h \in L^2(\mu^{\otimes (r + 1)})$ and any centered square-integrable score
$s \in L^2(\mu)$, $(\sqrt{n}(U_n(h; x) - \theta), n^{-1/2} \sum_{i=1}^n s(x_i))$ converges in
distribution under $\mu^{\otimes n}$ to `multivariateGaussian 0 (uStatScoreCovMatrix μ h s)`. -/
theorem tendstoInDistribution_orderedUStatistic_score_pair {h : (Fin (r + 1) → α) → ℝ}
    (hh_sym : IsSymmetricKernel h) (hh2 : MemLp h 2 (Measure.pi fun _ : Fin (r + 1) ↦ μ))
    {s : α → ℝ} (hs2 : MemLp s 2 μ) (hs0 : ∫ a, s a ∂μ = 0) :
    TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → α) ↦
        WithLp.toLp 2 ![√(n : ℝ) * (orderedUStatistic h x - uStatMean μ h),
          (√(n : ℝ))⁻¹ * ∑ i : Fin n, s (x i)])
      atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
      (multivariateGaussian 0 (uStatScoreCovMatrix μ h s)) := by
  have hV_mean : ∫ a, WithLp.toLp 2 ![(r + 1 : ℝ) * uStatProj1 μ h a, s a] ∂μ = 0 := by
    ext i; rw [eval_integral_piLp (q := 2) (fun j ↦ by
      fin_cases j
      · exact ((memLp_two_uStatProj1 μ hh2).const_mul (r + 1 : ℝ)).integrable one_le_two
      · exact hs2.integrable one_le_two) i, PiLp.zero_apply]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [integral_const_mul, integral_uStatProj1 μ (hh2.integrable one_le_two), mul_zero]
    · simpa only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] using hs0
  have hvec_eq (n : ℕ) (x : Fin n → α) :
      (√(n : ℝ))⁻¹ • ∑ i : Fin n, WithLp.toLp 2 ![(r + 1 : ℝ) * uStatProj1 μ h (x i), s (x i)] =
        WithLp.toLp 2 ![√(n : ℝ) * uStatHajekProj μ h x, (√(n : ℝ))⁻¹ * ∑ i : Fin n, s (x i)] := by
    ext j; rw [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, sqrt_mul_uStatHajekProj]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
  have hclt_hajek : TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → α) ↦
        WithLp.toLp 2 ![√(n : ℝ) * uStatHajekProj μ h x, (√(n : ℝ))⁻¹ * ∑ i : Fin n, s (x i)])
      atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
      (multivariateGaussian 0 (uStatScoreCovMatrix μ h s)) := by
    simpa only [hvec_eq, covMatrix_uStatScoreVec μ hh2 hs2 hs0] using
      tendstoInDistribution_pi_sum_multivariateGaussian μ (memLp_two_uStatScoreVec μ hh2 hs2)
        hV_mean
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hclt_hajek (fun n ↦
    (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 2 ↦ ℝ)).symm.continuous.measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun j ↦ by
        fin_cases j
        · exact (((memLp_two_orderedUStatistic_pi μ hh2).sub
            (memLp_const _)).const_mul _).aemeasurable
        · exact (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
            hs2.aemeasurable.comp_quasiMeasurePreserving
              (measurePreserving_eval _ i).quasiMeasurePreserving).const_mul _)) fun ε hε ↦ ?_
  have hdist_eq (n : ℕ) (x : Fin n → α) :
      dist (WithLp.toLp 2 ![√(n : ℝ) * (orderedUStatistic h x - uStatMean μ h),
          (√(n : ℝ))⁻¹ * ∑ i : Fin n, s (x i)])
        (WithLp.toLp 2 ![√(n : ℝ) * uStatHajekProj μ h x, (√(n : ℝ))⁻¹ * ∑ i : Fin n, s (x i)]) =
        |√(n : ℝ) * (orderedUStatistic h x - uStatMean μ h - uStatHajekProj μ h x)| := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, dist_self, zero_pow two_ne_zero,
      add_zero, Real.dist_eq, ← mul_sub, Real.sqrt_sq_eq_abs, abs_abs]
  simpa only [hdist_eq] using
    tendsto_measureReal_abs_sqrt_mul_sub_uStatHajekProj_ge μ hh_sym hh2 hε

/-- **Hoeffding's univariate $U$-statistic central limit theorem**: for any symmetric kernel
$h \in L^2(\mu^{\otimes (r + 1)})$, $\sqrt{n}(U_n(h; x) - \theta)$ converges in distribution under
$\mu^{\otimes n}$ to $\mathcal{N}(0, (r + 1)^2 \mathrm{Var}_\mu(g_1))$ (including the degenerate
zero-variance case). -/
theorem tendstoInDistribution_orderedUStatistic {h : (Fin (r + 1) → α) → ℝ}
    (hh_sym : IsSymmetricKernel h) (hh2 : MemLp h 2 (Measure.pi fun _ : Fin (r + 1) ↦ μ)) :
    TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → α) ↦ √(n : ℝ) * (orderedUStatistic h x - uStatMean μ h))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
      (gaussianReal 0 (NNReal.mk (((r + 1 : ℝ) ^ 2) * Var[uStatProj1 μ h; μ])
        (mul_nonneg (sq_nonneg _) (variance_nonneg _ _)))) := by
  let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hpair := tendstoInDistribution_orderedUStatistic_score_pair μ hh_sym hh2
    (s := fun _ ↦ 0) (memLp_const 0) (by simp)
  have hS := posSemidef_uStatScoreCovMatrix μ hh2 (s := fun _ ↦ 0) (memLp_const 0) (by simp)
  have hpt (n : ℕ) (x : Fin n → α) :
      ⟪WithLp.toLp 2 ![√(n : ℝ) * (orderedUStatistic h x - uStatMean μ h),
          (√(n : ℝ))⁻¹ * ∑ _ : Fin n, (0 : ℝ)], u₀⟫ =
        √(n : ℝ) * (orderedUStatistic h x - uStatMean μ h) := by
    simp [u₀, PiLp.inner_apply, Fin.sum_univ_two]
  have hv_eq :
      NNReal.mk (u₀.ofLp ⬝ᵥ (uStatScoreCovMatrix μ h (fun _ ↦ 0)).mulVec u₀.ofLp)
        (hS.dotProduct_mulVec_nonneg _) =
      NNReal.mk (((r + 1 : ℝ) ^ 2) * Var[uStatProj1 μ h; μ])
        (mul_nonneg (sq_nonneg _) (variance_nonneg _ _)) :=
    NNReal.coe_injective <| by
      simp [u₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        variance_uStatProj1_eq_integral_sq μ hh2]
  simpa only [inner_zero_left, hpt, hv_eq] using
    (tendstoInDistribution_multivariateGaussian_iff hS hpair.forall_aemeasurable HasLaw.id).mp
      hpair u₀

end CentralLimitTheorems

/-! ### 5. Non-Vacuity and Degeneracy Witnesses -/

section Witnesses

/-- Negative witness on $\mathbb{R}$ showing that $y \mapsto y(0)$ on
$\mathrm{Fin}\,2 \to \mathbb{R}$ is not symmetric. -/
theorem not_isSymmetricKernel_eval_zero_fin_two :
    Nontrivial ℝ ∧ ¬ IsSymmetricKernel (fun y : Fin 2 → ℝ ↦ y 0) :=
  ⟨inferInstance, fun h ↦ by have h0 := h (Equiv.swap 0 1) (![0, 1] : Fin 2 → ℝ); simp at h0⟩

private lemma perm_fin_two_cases (e : Equiv.Perm (Fin 2)) :
    (e 0 = 0 ∧ e 1 = 1) ∨ (e 0 = 1 ∧ e 1 = 0) := by
  have h2 (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hne : e 0 ≠ e 1 := e.injective.ne (by decide)
  rcases h2 (e 0) with h0 | h0 <;> rcases h2 (e 1) with h1 | h1 <;> simp_all

private lemma integral_id_unitUniform : ∫ x : ℝ, x ∂unitUniformMeasure = 1 / 2 := by
  rw [integral_unitUniformMeasure, integral_id]; norm_num

private lemma memLp_two_id_unitUniform : MemLp (fun x : ℝ ↦ x) 2 unitUniformMeasure :=
  memLp_of_bounded (a := (0 : ℝ)) (b := 1) ae_mem_Icc_unitUniformMeasure aestronglyMeasurable_id 2

/-- Positive non-vacuity witness on $\mathbb{R}$: $h(y) = y(0) + y(1)$ under `unitUniformMeasure`
lies in $L^2$ and has strictly positive projection variance $\mathrm{Var}(g_1) = 1 / 12 > 0$. -/
theorem exists_uStat_nondegenerate_witness :
    Nontrivial ℝ ∧ ∃ (μ : Measure ℝ) (h : (Fin 2 → ℝ) → ℝ),
      IsProbabilityMeasure μ ∧ IsSymmetricKernel h ∧
      MemLp h 2 (Measure.pi fun _ : Fin 2 ↦ μ) ∧ 0 < Var[uStatProj1 μ h; μ] := by
  let h : (Fin 2 → ℝ) → ℝ := fun y ↦ y 0 + y 1
  have hsym : IsSymmetricKernel h := fun e y ↦ by
    rcases perm_fin_two_cases e with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h, h0, h1, add_comm]
  have hmem : MemLp h 2 (Measure.pi fun _ : Fin 2 ↦ unitUniformMeasure) :=
    (memLp_two_id_unitUniform.comp_measurePreserving (measurePreserving_eval _ 0)).add
      (memLp_two_id_unitUniform.comp_measurePreserving (measurePreserving_eval _ 1))
  have hint := memLp_two_id_unitUniform.integrable one_le_two
  have hmean : uStatMean unitUniformMeasure h = 1 := by
    rw [uStatMean_def]; dsimp only [h]
    rw [integral_add
      (integrable_comp_eval (μ := fun _ : Fin (1 + 1) ↦ unitUniformMeasure) (i := 0) hint)
      (integrable_comp_eval (μ := fun _ : Fin (1 + 1) ↦ unitUniformMeasure) (i := 1) hint),
      integral_comp_eval (μ := fun _ : Fin (1 + 1) ↦ unitUniformMeasure) (i := 0)
        (f := fun x : ℝ ↦ x) aestronglyMeasurable_id,
      integral_comp_eval (μ := fun _ : Fin (1 + 1) ↦ unitUniformMeasure) (i := 1)
        (f := fun x : ℝ ↦ x) aestronglyMeasurable_id, integral_id_unitUniform]; norm_num
  have hproj (x : ℝ) : uStatProj1 unitUniformMeasure h x = x - 1 / 2 := by
    rw [uStatProj1_def, hmean]
    simp_rw [show ∀ y : Fin 2 → ℝ, h (Function.update y 0 x) = x + y 1 from fun _ ↦ by simp [h]]
    rw [integral_add (integrable_const x)
      (integrable_comp_eval (μ := fun _ : Fin (1 + 1) ↦ unitUniformMeasure) (i := 1) hint),
      integral_const, probReal_univ, one_smul,
      integral_comp_eval (μ := fun _ : Fin (1 + 1) ↦ unitUniformMeasure) (i := 1)
        (f := fun t : ℝ ↦ t) aestronglyMeasurable_id, integral_id_unitUniform]; ring
  refine ⟨inferInstance, unitUniformMeasure, h, inferInstance, hsym, hmem, ?_⟩
  rw [variance_uStatProj1_eq_integral_sq unitUniformMeasure hmem]; simp_rw [hproj]
  rw [integral_unitUniformMeasure,
    intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ t ^ 2) (1 / 2), integral_pow]; norm_num

/-- Degenerate / negative variance witness on $\mathbb{R}$: $h(y) = (y(0) - 1/2)(y(1) - 1/2)$
under `unitUniformMeasure` lies in $L^2$ yet has $g_1 \equiv 0$ and $\mathrm{Var}(g_1) = 0$. -/
theorem exists_uStat_degenerate_witness :
    Nontrivial ℝ ∧ ∃ (μ : Measure ℝ) (h : (Fin 2 → ℝ) → ℝ),
      IsProbabilityMeasure μ ∧ IsSymmetricKernel h ∧
      MemLp h 2 (Measure.pi fun _ : Fin 2 ↦ μ) ∧
      (∀ x, uStatProj1 μ h x = 0) ∧ Var[uStatProj1 μ h; μ] = 0 := by
  let h : (Fin 2 → ℝ) → ℝ := fun y ↦ (y 0 - 1 / 2) * (y 1 - 1 / 2)
  have hsym : IsSymmetricKernel h := fun e y ↦ by
    rcases perm_fin_two_cases e with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h, h0, h1, mul_comm]
  have hmem : MemLp h 2 (Measure.pi fun _ : Fin 2 ↦ unitUniformMeasure) := by
    have hae (i : Fin 2) :
        ∀ᵐ y ∂(Measure.pi fun _ : Fin 2 ↦ unitUniformMeasure), y i ∈ Set.Icc (0 : ℝ) 1 :=
      (measurePreserving_eval (fun _ : Fin 2 ↦ unitUniformMeasure) i).quasiMeasurePreserving.ae
        ae_mem_Icc_unitUniformMeasure
    refine memLp_of_bounded (a := (-1 : ℝ)) (b := 1) ?_
      (((measurable_pi_apply 0).sub measurable_const).mul
        ((measurable_pi_apply 1).sub measurable_const)).aestronglyMeasurable 2
    filter_upwards [hae 0, hae 1] with y h0 h1
    dsimp only [h]; constructor <;> nlinarith [h0.1, h0.2, h1.1, h1.2]
  have hsub : ∫ x : ℝ, (x - 1 / 2) ∂unitUniformMeasure = 0 := by
    rw [integral_sub (memLp_two_id_unitUniform.integrable one_le_two) (integrable_const _),
      integral_id_unitUniform, integral_const, probReal_univ, one_smul]; norm_num
  have hmean : uStatMean unitUniformMeasure h = 0 := by
    rw [uStatMean_def]
    simp_rw [show ∀ y : Fin 2 → ℝ, h y =
      (fun p : ℝ × ℝ ↦ (p.1 - 1 / 2) * (p.2 - 1 / 2)) (MeasurableEquiv.finTwoArrow y) from
      fun _ ↦ rfl]
    rw [(measurePreserving_finTwoArrow unitUniformMeasure).integral_comp'
        (g := fun p : ℝ × ℝ ↦ (p.1 - 1 / 2) * (p.2 - 1 / 2)),
      integral_prod_mul (f := fun x : ℝ ↦ x - 1 / 2) (g := fun y : ℝ ↦ y - 1 / 2), hsub, mul_zero]
  have hproj (x : ℝ) : uStatProj1 unitUniformMeasure h x = 0 := by
    rw [uStatProj1_def, hmean, sub_zero]
    simp_rw [show ∀ y : Fin 2 → ℝ, h (Function.update y 0 x) = (x - 1 / 2) * (y 1 - 1 / 2) from
      fun _ ↦ by simp [h]]
    rw [integral_const_mul,
      integral_comp_eval (μ := fun _ : Fin 2 ↦ unitUniformMeasure) (i := 1)
        (f := fun t : ℝ ↦ t - 1 / 2) (aestronglyMeasurable_id.sub aestronglyMeasurable_const),
      hsub, mul_zero]
  refine ⟨inferInstance, unitUniformMeasure, h, inferInstance, hsym, hmem, hproj, ?_⟩
  rw [variance_uStatProj1_eq_integral_sq unitUniformMeasure hmem]; simp [hproj]

end Witnesses

end ProbabilityTheory
