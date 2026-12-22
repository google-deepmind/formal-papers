module

public import PaperLib.Probability.Diffusion.MartingaleProblem
public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeck

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Poincare
import TauCeti.Probability.Process.TimeAverage

/-!
# Ornstein–Uhlenbeck Bakry–Émery Curvature, Kolmogorov Equations, and Pathwise Langevin Dynamics

Building on `PaperLib.Probability.Diffusion.MartingaleProblem` and
`PaperLib.Probability.Diffusion.OrnsteinUhlenbeck`, this module develops the second-order
Bakry–Émery $\Gamma_2$ calculus, exponential gradient and carré du champ contraction, Kolmogorov
forward/backward differentiation, the local Poincaré inequality, and Doob's global pathwise
Langevin integral equation for the one-dimensional Ornstein–Uhlenbeck diffusion:

1. **Iterated carré du champ and algebraic $C^4$ coincidence**
   (`diffusionCarreDuChampIter`, `diffusionCarreDuChampIter_eq_algebraic`,
   `ornsteinUhlenbeckCarreDuChampIter`, `ornsteinUhlenbeckCarreDuChampIter_eq_algebraic`):
   first-order Bakry–Émery iterated carré du champ $\Gamma_{2,L}$ on $C^3(\mathbb{R})$ for
   $L = \mathcal{L}_{b,a}$ and coincidence on $C^4(\mathbb{R})$ with the algebraic commutator.
2. **Gradient commutation, $C^1_b$ and $C^2_b$ preservation, and carré du champ contraction**
   (`hasDerivAt_ornsteinUhlenbeckSemigroup_space`, `deriv_ornsteinUhlenbeckSemigroup`,
   `deriv_deriv_ornsteinUhlenbeckSemigroup`, `isContDiffOneBounded_ornsteinUhlenbeckSemigroup`,
   `deriv_ornsteinUhlenbeckSemigroup_sq_le`, `isContDiffTwoBounded_ornsteinUhlenbeckSemigroup`,
   `bilinearCarreDuChamp_ornsteinUhlenbeckSemigroup_le`).
3. **Kolmogorov equation, local Poincaré inequality, and exact $\Gamma_2$ curvature identity**
   (`ornsteinUhlenbeckGenerator_ornsteinUhlenbeckSemigroup`,
   `hasDerivAt_ornsteinUhlenbeckSemigroup`, `hasDerivWithinAt_ornsteinUhlenbeckSemigroup`,
   `ornsteinUhlenbeckSemigroup_sq_sub_sq_le`, `ornsteinUhlenbeckCarreDuChampIter_self_eq`,
   `mul_bilinearCarreDuChamp_le_ornsteinUhlenbeckCarreDuChampIter`).
4. **Doob's pathwise Langevin integral representation and adaptedness**
   (`ornsteinUhlenbeckPathwise`, `continuous_ornsteinUhlenbeckPathwise`,
   `ornsteinUhlenbeckPathwise_eq_integral`, `eq_ornsteinUhlenbeckPathwise_of_integral_eq`,
   `existsUnique_continuous_langevin_integral_eq`, `stronglyAdapted_ornsteinUhlenbeckPathwise`).

## Main declarations

* `ProbabilityTheory.diffusionCarreDuChampIter`,
  `ProbabilityTheory.diffusionCarreDuChampIter_eq_algebraic`,
  `ProbabilityTheory.ornsteinUhlenbeckCarreDuChampIter`,
  `ProbabilityTheory.ornsteinUhlenbeckCarreDuChampIter_self_eq`,
  `ProbabilityTheory.mul_bilinearCarreDuChamp_le_ornsteinUhlenbeckCarreDuChampIter`: Bakry–Émery
  iterated carré du champ on $C^3(\mathbb{R})$, algebraic coincidence on $C^4(\mathbb{R})$, and
  exact Ornstein–Uhlenbeck $\Gamma_2$ curvature identity and lower bound.
* `ProbabilityTheory.deriv_ornsteinUhlenbeckSemigroup`,
  `ProbabilityTheory.isContDiffOneBounded_ornsteinUhlenbeckSemigroup`,
  `ProbabilityTheory.deriv_ornsteinUhlenbeckSemigroup_sq_le`,
  `ProbabilityTheory.isContDiffTwoBounded_ornsteinUhlenbeckSemigroup`,
  `ProbabilityTheory.bilinearCarreDuChamp_ornsteinUhlenbeckSemigroup_le`: gradient commutation,
  smooth boundedness preservation, and exponential gradient and carré du champ contraction.
* `ProbabilityTheory.ornsteinUhlenbeckGenerator_ornsteinUhlenbeckSemigroup`,
  `ProbabilityTheory.hasDerivAt_ornsteinUhlenbeckSemigroup`,
  `ProbabilityTheory.hasDerivWithinAt_ornsteinUhlenbeckSemigroup`,
  `ProbabilityTheory.ornsteinUhlenbeckSemigroup_sq_sub_sq_le`: Kolmogorov forward/backward
  differentiation on $[0, \infty)$ and sharp local Poincaré inequality.
* `ProbabilityTheory.ornsteinUhlenbeckPathwise`,
  `ProbabilityTheory.existsUnique_continuous_langevin_integral_eq`,
  `ProbabilityTheory.stronglyAdapted_ornsteinUhlenbeckPathwise`: Doob's global pathwise Langevin
  process, pathwise integral SDE existence and uniqueness, and strong filtration adaptedness.

## References

* Aurelien Lucchi, Frank Proske, Antonio Orvieto, Francis Bach, Hans Kersting, *On the
  Theoretical Properties of Noise Correlation in Stochastic Optimization*, arXiv:2209.09162
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace ProbabilityTheory

section BakryEmeryAndKolmogorov

private lemma contDiff_deriv_of_succ {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ ((n : WithTop ℕ∞) + 1) f) : ContDiff ℝ (n : WithTop ℕ∞) (deriv f) :=
  (contDiff_succ_iff_deriv.mp hf).2.2

/-- First-order Bakry–Émery iterated carré du champ $\Gamma_{2,\mathcal{L}_{b,a}}(f, g)(x)$
associated with `ProbabilityTheory.diffusionGenerator` $L = \mathcal{L}_{b,a}$, defined via the
first-order carré du champ form $\Gamma_1(f, g)(y) = \frac{1}{2} a(y) f'(y) g'(y)$ on
$C^3(\mathbb{R})$. -/
noncomputable def diffusionCarreDuChampIter (b a f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (diffusionGenerator b a (fun y ↦ (1 / 2 : ℝ) * a y * deriv f y * deriv g y) x -
      (1 / 2 : ℝ) * a x * deriv (diffusionGenerator b a f) x * deriv g x -
      (1 / 2 : ℝ) * a x * deriv f x * deriv (diffusionGenerator b a g) x)

/-- Definitional function equality for `ProbabilityTheory.diffusionCarreDuChampIter`. -/
lemma diffusionCarreDuChampIter_def (b a f g : ℝ → ℝ) :
    diffusionCarreDuChampIter b a f g = fun x ↦
      (1 / 2 : ℝ) *
        (diffusionGenerator b a (fun y ↦ (1 / 2 : ℝ) * a y * deriv f y * deriv g y) x -
          (1 / 2 : ℝ) * a x * deriv (diffusionGenerator b a f) x * deriv g x -
          (1 / 2 : ℝ) * a x * deriv f x * deriv (diffusionGenerator b a g) x) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.diffusionCarreDuChampIter`. -/
@[simp, grind =] lemma diffusionCarreDuChampIter_apply (b a f g : ℝ → ℝ) (x : ℝ) :
    diffusionCarreDuChampIter b a f g x =
      (1 / 2 : ℝ) *
        (diffusionGenerator b a (fun y ↦ (1 / 2 : ℝ) * a y * deriv f y * deriv g y) x -
          (1 / 2 : ℝ) * a x * deriv (diffusionGenerator b a f) x * deriv g x -
          (1 / 2 : ℝ) * a x * deriv f x * deriv (diffusionGenerator b a g) x) := rfl

/-- Coincidence on $C^4(\mathbb{R})$ of `ProbabilityTheory.diffusionCarreDuChampIter` with the
purely algebraic commutator $\frac{1}{2}(L(\Gamma_L(f, g)) - \Gamma_L(L f, g) - \Gamma_L(f, L g))$
for $L = \mathcal{L}_{b,a}$ when $b, a \in C^2(\mathbb{R})$. -/
theorem diffusionCarreDuChampIter_eq_algebraic {b a f g : ℝ → ℝ} (hb : ContDiff ℝ 2 b)
    (ha : ContDiff ℝ 2 a) (hf : ContDiff ℝ 4 f) (hg : ContDiff ℝ 4 g) (x : ℝ) :
    diffusionCarreDuChampIter b a f g x =
      (1 / 2 : ℝ) *
        (diffusionGenerator b a (bilinearCarreDuChamp (diffusionGenerator b a) f g) x -
          bilinearCarreDuChamp (diffusionGenerator b a) (diffusionGenerator b a f) g x -
          bilinearCarreDuChamp (diffusionGenerator b a) f (diffusionGenerator b a g) x) := by
  have h24 : (2 : WithTop ℕ∞) ≤ 4 := by norm_num
  have h23 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  have hΓ_eq : bilinearCarreDuChamp (diffusionGenerator b a) f g =
      fun y ↦ (1 / 2 : ℝ) * a y * deriv f y * deriv g y :=
    funext (bilinearCarreDuChamp_diffusionGenerator b a (hf.of_le h24) (hg.of_le h24))
  have hdf1 := contDiff_deriv_of_succ (n := 3) hf; have hdf2 := contDiff_deriv_of_succ (n := 2) hdf1
  have hdg1 := contDiff_deriv_of_succ (n := 3) hg; have hdg2 := contDiff_deriv_of_succ (n := 2) hdg1
  have hLf : ContDiff ℝ 2 (diffusionGenerator b a f) := by
    rw [funext (diffusionGenerator_apply b a f)]
    exact (hb.mul (hdf1.of_le h23)).add ((contDiff_const.mul ha).mul hdf2)
  have hLg : ContDiff ℝ 2 (diffusionGenerator b a g) := by
    rw [funext (diffusionGenerator_apply b a g)]
    exact (hb.mul (hdg1.of_le h23)).add ((contDiff_const.mul ha).mul hdg2)
  rw [diffusionCarreDuChampIter_apply, hΓ_eq,
    bilinearCarreDuChamp_diffusionGenerator b a hLf (hg.of_le h24) x,
    bilinearCarreDuChamp_diffusionGenerator b a (hf.of_le h24) hLg x]

/-- Specialization of `ProbabilityTheory.diffusionCarreDuChampIter` to the Ornstein–Uhlenbeck
coefficients $b(x) = -\gamma(x - \mu)$ and $a(x) = \sigma^2$. -/
noncomputable def ornsteinUhlenbeckCarreDuChampIter (γ μ σ : ℝ) (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  diffusionCarreDuChampIter (fun y ↦ -γ * (y - μ)) (fun _ ↦ σ ^ 2) f g x

/-- Definitional function equality for `ProbabilityTheory.ornsteinUhlenbeckCarreDuChampIter`. -/
lemma ornsteinUhlenbeckCarreDuChampIter_def (γ μ σ : ℝ) (f g : ℝ → ℝ) :
    ornsteinUhlenbeckCarreDuChampIter γ μ σ f g =
      diffusionCarreDuChampIter (fun y ↦ -γ * (y - μ)) (fun _ ↦ σ ^ 2) f g := rfl

/-- Pointwise evaluation of `ProbabilityTheory.ornsteinUhlenbeckCarreDuChampIter`. -/
@[grind =] lemma ornsteinUhlenbeckCarreDuChampIter_apply (γ μ σ : ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    ornsteinUhlenbeckCarreDuChampIter γ μ σ f g x =
      diffusionCarreDuChampIter (fun y ↦ -γ * (y - μ)) (fun _ ↦ σ ^ 2) f g x := rfl

/-- Coincidence on $C^4(\mathbb{R})$ of `ProbabilityTheory.ornsteinUhlenbeckCarreDuChampIter`
with the algebraic commutator of `ProbabilityTheory.ornsteinUhlenbeckGenerator`. -/
theorem ornsteinUhlenbeckCarreDuChampIter_eq_algebraic (γ μ σ : ℝ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 4 f) (hg : ContDiff ℝ 4 g) (x : ℝ) :
    ornsteinUhlenbeckCarreDuChampIter γ μ σ f g x =
      (1 / 2 : ℝ) *
        (ornsteinUhlenbeckGenerator γ μ σ
            (bilinearCarreDuChamp (ornsteinUhlenbeckGenerator γ μ σ) f g) x -
          bilinearCarreDuChamp (ornsteinUhlenbeckGenerator γ μ σ)
            (ornsteinUhlenbeckGenerator γ μ σ f) g x -
          bilinearCarreDuChamp (ornsteinUhlenbeckGenerator γ μ σ) f
            (ornsteinUhlenbeckGenerator γ μ σ g) x) := by
  rw [ornsteinUhlenbeckCarreDuChampIter_apply, ornsteinUhlenbeckGenerator_eq_diffusionGenerator]
  exact diffusionCarreDuChampIter_eq_algebraic (by fun_prop) contDiff_const hf hg x

private lemma integrable_comp_affine_gaussianReal {g : ℝ → ℝ} {K : ℝ}
    (hg : Continuous g) (hK : ∀ y, |g y| ≤ K) (a s : ℝ) :
    Integrable (fun z ↦ g (a + s * z)) (gaussianReal 0 1) :=
  Integrable.of_bound
    (hg.comp (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable K
    (ae_of_all _ fun _ ↦ by simpa [Real.norm_eq_abs] using hK _)

private lemma integrable_mul_comp_affine_gaussianReal {g : ℝ → ℝ} {K : ℝ}
    (hg : Continuous g) (hK : ∀ y, |g y| ≤ K) (a s : ℝ) :
    Integrable (fun z ↦ z * g (a + s * z)) (gaussianReal 0 1) :=
  ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul K).mono'
    (continuous_id.mul
      (hg.comp (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hK _) (abs_nonneg _)).trans_eq (mul_comm _ _))

private lemma integrable_comp_affine_of_deriv_le {f : ℝ → ℝ} {K : ℝ}
    (hf : ContDiff ℝ 1 f) (hK : ∀ y, |deriv f y| ≤ K) (a s : ℝ) :
    Integrable (fun z ↦ f (a + s * z)) (gaussianReal 0 1) := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hf_diff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hf_lip : ∀ y, |f y| ≤ |f 0| + K * |y| := fun y ↦ by
    have hsub : |f y - f 0| ≤ K * |y - 0| :=
      Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ hf_diff z)
        (fun z _ ↦ by simpa [Real.norm_eq_abs] using hK z) convex_univ trivial trivial
    exact (by simpa using abs_add_le (f 0) (f y - f 0) : |f y| ≤ _).trans
      (by simpa using add_le_add_right hsub |f 0|)
  let C0 := |f 0| + K * |a|; let C1 := K * |s|
  refine ((integrable_const C0).add
    ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul C1)).mono'
    (hf.continuous.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs]; change |f (a + s * z)| ≤ C0 + C1 * |z|
  have h2 : |a + s * z| ≤ |a| + |s| * |z| := by simpa [abs_mul] using abs_add_le a (s * z)
  linarith [hf_lip (a + s * z), mul_le_mul_of_nonneg_left h2 hK0,
    show C0 + C1 * |z| = |f 0| + K * (|a| + |s| * |z|) by dsimp [C0, C1]; ring]

/-- Spatial derivative `HasDerivAt` of `ProbabilityTheory.ornsteinUhlenbeckSemigroup`. -/
theorem hasDerivAt_ornsteinUhlenbeckSemigroup_space (γ μ σ t : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hf_bdd : ∃ K, ∀ y, |deriv f y| ≤ K) (x : ℝ) :
    HasDerivAt (ornsteinUhlenbeckSemigroup γ μ σ t f)
      (Real.exp (-γ * t) * ornsteinUhlenbeckSemigroup γ μ σ t (deriv f) x) x := by
  obtain ⟨K, hK⟩ := hf_bdd
  have hf_diff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  let s_t : ℝ := Real.sqrt (ornsteinUhlenbeckVar γ σ t)
  let F : ℝ → ℝ → ℝ := fun u z ↦ f (ornsteinUhlenbeckMean γ μ t u + s_t * z)
  let F' : ℝ → ℝ → ℝ := fun u z ↦
    Real.exp (-γ * t) * deriv f (ornsteinUhlenbeckMean γ μ t u + s_t * z)
  rw [funext fun u ↦ ornsteinUhlenbeckSemigroup_eq_integral_gaussianReal γ μ σ t f u]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := gaussianReal 0 1) (F := F) (F' := F') (x₀ := x)
    (bound := fun _ ↦ Real.exp (-γ * t) * K) (s := univ) univ_mem
    (Eventually.of_forall fun _ ↦ (hf.continuous.comp (by fun_prop)).aestronglyMeasurable)
    (integrable_comp_affine_of_deriv_le hf hK (ornsteinUhlenbeckMean γ μ t x) s_t)
    ((hdf_cont.comp (by fun_prop)).const_mul _).aestronglyMeasurable
    (ae_of_all _ fun z u _ ↦ ?_) (integrable_const _)
    (ae_of_all _ fun z u _ ↦ ?_)).2.congr_deriv ?_
  · rw [Real.norm_eq_abs]; dsimp [F']
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hK _) (Real.exp_pos _).le
  · dsimp [F, F']
    have h_aff : HasDerivAt (fun u : ℝ ↦ μ + Real.exp (-γ * t) * (u - μ) + s_t * z)
        (Real.exp (-γ * t)) u := by
      simpa using ((((hasDerivAt_id u).sub_const μ).const_mul
        (Real.exp (-γ * t))).const_add μ).add_const (s_t * z)
    exact ((hf_diff _).hasDerivAt.comp u h_aff).congr_deriv (mul_comm _ _)
  · dsimp only [F', s_t]
    rw [integral_const_mul, ← ornsteinUhlenbeckSemigroup_eq_integral_gaussianReal]

/-- Gradient commutation $(P_t f)'(x) = e^{-\gamma t}\,(P_t f')(x)$ for $f \in C^1(\mathbb{R})$
with bounded derivative. -/
theorem deriv_ornsteinUhlenbeckSemigroup (γ μ σ t : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hf_bdd : ∃ K, ∀ y, |deriv f y| ≤ K) (x : ℝ) :
    deriv (ornsteinUhlenbeckSemigroup γ μ σ t f) x =
      Real.exp (-γ * t) * ornsteinUhlenbeckSemigroup γ μ σ t (deriv f) x :=
  (hasDerivAt_ornsteinUhlenbeckSemigroup_space γ μ σ t hf hf_bdd x).deriv

/-- Second-order spatial derivative commutation
$(P_t f)''(x) = e^{-2\gamma t}\,(P_t f'')(x)$ for $f \in C^2(\mathbb{R})$ with bounded first
and second derivatives. -/
theorem deriv_deriv_ornsteinUhlenbeckSemigroup (γ μ σ t : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (h1 : ∃ K₁, ∀ y, |deriv f y| ≤ K₁)
    (h2 : ∃ K₂, ∀ y, |deriv (deriv f) y| ≤ K₂) (x : ℝ) :
    deriv (deriv (ornsteinUhlenbeckSemigroup γ μ σ t f)) x =
      Real.exp (-2 * γ * t) * ornsteinUhlenbeckSemigroup γ μ σ t (deriv (deriv f)) x := by
  have hdf1 : ContDiff ℝ 1 (deriv f) := contDiff_deriv_of_succ (n := 1) hf
  rw [funext fun u ↦ deriv_ornsteinUhlenbeckSemigroup γ μ σ t (hf.of_le one_le_two) h1 u]
  have h := (hasDerivAt_ornsteinUhlenbeckSemigroup_space γ μ σ t hdf1 h2 x).const_mul
    (Real.exp (-γ * t))
  rw [h.deriv, ← mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma continuous_gaussian_param {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {g : ℝ → ℝ} (hg : Continuous g) (hbdd : ∃ K, ∀ y, |g y| ≤ K) {α β : X → ℝ}
    (hα : Continuous α) (hβ : Continuous β) :
    Continuous (fun x ↦ ∫ z, g (α x + β x * z) ∂(gaussianReal 0 1)) := by
  obtain ⟨K, hK⟩ := hbdd
  exact MeasureTheory.continuous_of_dominated
    (fun _ ↦ (hg.comp (by fun_prop)).aestronglyMeasurable)
    (fun _ ↦ ae_of_all _ fun _ ↦ by simpa [Real.norm_eq_abs] using hK _)
    (integrable_const K) (ae_of_all _ fun _ ↦ by fun_prop)

/-- `ProbabilityTheory.ornsteinUhlenbeckSemigroup` preserves $C^1_b(\mathbb{R})$. -/
theorem isContDiffOneBounded_ornsteinUhlenbeckSemigroup (γ μ σ t : ℝ) {f : ℝ → ℝ}
    (hf : IsContDiffOneBounded f) :
    IsContDiffOneBounded (ornsteinUhlenbeckSemigroup γ μ σ t f) := by
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv
  rcases hf with ⟨hf_cd, ⟨K₀, hK₀⟩, ⟨K₁, hK₁⟩⟩
  have hderiv : deriv (ornsteinUhlenbeckSemigroup γ μ σ t f) =
      fun x ↦ Real.exp (-γ * t) * ornsteinUhlenbeckSemigroup γ μ σ t (deriv f) x :=
    funext fun x ↦ deriv_ornsteinUhlenbeckSemigroup γ μ σ t hf_cd ⟨K₁, hK₁⟩ x
  refine ⟨contDiff_one_iff_deriv.mpr
    ⟨fun x ↦
      (hasDerivAt_ornsteinUhlenbeckSemigroup_space γ μ σ t hf_cd ⟨K₁, hK₁⟩ x).differentiableAt,
      ?_⟩,
    ⟨K₀, fun x ↦ abs_ornsteinUhlenbeckSemigroup_le γ μ σ t hK₀ x⟩,
    ⟨Real.exp (-γ * t) * max K₁ 0, fun x ↦ ?_⟩⟩
  · rw [hderiv, funext fun x ↦
      ornsteinUhlenbeckSemigroup_eq_integral_gaussianReal γ μ σ t (deriv f) x]
    exact continuous_const.mul (continuous_gaussian_param hdf_cont ⟨K₁, hK₁⟩
      (continuous_ornsteinUhlenbeckMean_right γ μ t) continuous_const)
  · rw [hderiv, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left
      (abs_ornsteinUhlenbeckSemigroup_le γ μ σ t (fun y ↦ (hK₁ y).trans (le_max_left K₁ 0)) x)
      (Real.exp_pos _).le

/-- Exponential gradient-squared contraction
$((P_t f)'(x))^2 \le e^{-2\gamma t}\,P_t((f')^2)(x)$ for $f \in C^1_b(\mathbb{R})$. -/
theorem deriv_ornsteinUhlenbeckSemigroup_sq_le (γ μ σ t : ℝ) {f : ℝ → ℝ}
    (hf : IsContDiffOneBounded f) (x : ℝ) :
    (deriv (ornsteinUhlenbeckSemigroup γ μ σ t f) x) ^ 2 ≤
      Real.exp (-2 * γ * t) *
        ornsteinUhlenbeckSemigroup γ μ σ t (fun y ↦ (deriv f y) ^ 2) x := by
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv
  obtain ⟨K₁, hK₁⟩ := hf.2.2
  let κx := ornsteinUhlenbeckKernel γ μ σ t x
  have hdf_int : Integrable (deriv f) κx :=
    Integrable.of_bound hdf_cont.aestronglyMeasurable K₁
      (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hK₁ y)
  have hdf2_int : Integrable (fun y ↦ (deriv f y) ^ 2) κx :=
    Integrable.of_bound (hdf_cont.pow 2).aestronglyMeasurable (K₁ ^ 2)
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hK₁ y) 2)
  have hcs : (∫ y, deriv f y ∂κx) ^ 2 ≤ ∫ y, (deriv f y) ^ 2 ∂κx := by
    let c := ∫ y, deriv f y ∂κx
    have hnn : 0 ≤ ∫ y, (deriv f y - c) ^ 2 ∂κx := integral_nonneg fun _ ↦ sq_nonneg _
    simp_rw [show ∀ y, (deriv f y - c) ^ 2 = ((deriv f y) ^ 2 + (-2 * c) * deriv f y) + c ^ 2 from
      fun _ ↦ by ring] at hnn
    rw [integral_add (hdf2_int.fun_add (hdf_int.const_mul _)) (integrable_const _),
      integral_add hdf2_int (hdf_int.const_mul _), integral_const_mul, integral_const,
      probReal_univ, one_smul] at hnn
    dsimp [c] at hnn; nlinarith
  rw [deriv_ornsteinUhlenbeckSemigroup γ μ σ t hf.contDiff ⟨K₁, hK₁⟩ x,
    ornsteinUhlenbeckSemigroup_apply, ornsteinUhlenbeckSemigroup_apply]
  have hexp_sq : Real.exp (-γ * t) ^ 2 = Real.exp (-2 * γ * t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  calc (Real.exp (-γ * t) * ∫ y, deriv f y ∂κx) ^ 2
      = Real.exp (-2 * γ * t) * (∫ y, deriv f y ∂κx) ^ 2 := by rw [mul_pow, hexp_sq]
    _ ≤ Real.exp (-2 * γ * t) * ∫ y, (deriv f y) ^ 2 ∂κx :=
        mul_le_mul_of_nonneg_left hcs (Real.exp_pos _).le

/-- `ProbabilityTheory.ornsteinUhlenbeckSemigroup` preserves $C^2_b(\mathbb{R})$. -/
theorem isContDiffTwoBounded_ornsteinUhlenbeckSemigroup (γ μ σ t : ℝ) {f : ℝ → ℝ}
    (hf : IsContDiffTwoBounded f) :
    IsContDiffTwoBounded (ornsteinUhlenbeckSemigroup γ μ σ t f) := by
  have hP_df :=
    isContDiffOneBounded_ornsteinUhlenbeckSemigroup γ μ σ t hf.isContDiffOneBounded_deriv
  have hP_f1 := isContDiffOneBounded_ornsteinUhlenbeckSemigroup γ μ σ t hf.isContDiffOneBounded
  rcases hf with ⟨hf_cd, _, ⟨K₁, hK₁⟩, ⟨K₂, hK₂⟩⟩
  have hderiv1 : deriv (ornsteinUhlenbeckSemigroup γ μ σ t f) =
      fun x ↦ Real.exp (-γ * t) * ornsteinUhlenbeckSemigroup γ μ σ t (deriv f) x :=
    funext fun x ↦ deriv_ornsteinUhlenbeckSemigroup γ μ σ t (hf_cd.of_le one_le_two) ⟨K₁, hK₁⟩ x
  have hcd2 : ContDiff ℝ (1 + 1) (ornsteinUhlenbeckSemigroup γ μ σ t f) := by
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_ornsteinUhlenbeckSemigroup_space γ μ σ t
        (hf_cd.of_le one_le_two) ⟨K₁, hK₁⟩ x).differentiableAt, by simp, ?_⟩
    rw [hderiv1]; exact contDiff_const.mul hP_df.contDiff
  refine ⟨hcd2, hP_f1.2.1, hP_f1.2.2, ⟨Real.exp (-2 * γ * t) * max K₂ 0, fun x ↦ ?_⟩⟩
  rw [deriv_deriv_ornsteinUhlenbeckSemigroup γ μ σ t hf_cd ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩ x,
    abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left
    (abs_ornsteinUhlenbeckSemigroup_le γ μ σ t (fun y ↦ (hK₂ y).trans (le_max_left K₂ 0)) x)
    (Real.exp_pos _).le

/-- Exponential carré du champ contraction
$\Gamma_{\mathcal{L}_{\mathrm{OU}}}(P_t f, P_t f)(x) \le
e^{-2\gamma t}\,P_t(\Gamma_{\mathcal{L}_{\mathrm{OU}}}(f, f))(x)$ for
$f \in C^2_b(\mathbb{R})$. -/
theorem bilinearCarreDuChamp_ornsteinUhlenbeckSemigroup_le (γ μ σ t : ℝ) {f : ℝ → ℝ}
    (hf : IsContDiffTwoBounded f) (x : ℝ) :
    bilinearCarreDuChamp (ornsteinUhlenbeckGenerator γ μ σ)
        (ornsteinUhlenbeckSemigroup γ μ σ t f)
        (ornsteinUhlenbeckSemigroup γ μ σ t f) x ≤
      Real.exp (-2 * γ * t) *
        ornsteinUhlenbeckSemigroup γ μ σ t
          (bilinearCarreDuChamp (ornsteinUhlenbeckGenerator γ μ σ) f f) x := by
  have hPf2 : ContDiff ℝ 2 (ornsteinUhlenbeckSemigroup γ μ σ t f) :=
    (isContDiffTwoBounded_ornsteinUhlenbeckSemigroup γ μ σ t hf).contDiff
  rw [ornsteinUhlenbeckGenerator_eq_diffusionGenerator,
    bilinearCarreDuChamp_diffusionGenerator_self _ _ hPf2 x,
    funext (bilinearCarreDuChamp_diffusionGenerator_self _ _ hf.contDiff),
    ornsteinUhlenbeckSemigroup_const_mul]
  have hsq := deriv_ornsteinUhlenbeckSemigroup_sq_le γ μ σ t hf.isContDiffOneBounded x
  calc (1 / 2 : ℝ) * σ ^ 2 * deriv (ornsteinUhlenbeckSemigroup γ μ σ t f) x ^ 2
      ≤ (1 / 2 : ℝ) * σ ^ 2 *
          (Real.exp (-2 * γ * t) *
            ornsteinUhlenbeckSemigroup γ μ σ t (fun y ↦ deriv f y ^ 2) x) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = Real.exp (-2 * γ * t) *
          ((1 / 2 : ℝ) * σ ^ 2 *
            ornsteinUhlenbeckSemigroup γ μ σ t (fun y ↦ deriv f y ^ 2) x) := by ring

private lemma hasDerivAt_exp_const_mul (c t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Real.exp (c * r)) (c * Real.exp (c * t)) t := by
  have h1 : HasDerivAt (fun r : ℝ ↦ c * r) c t := by simpa using (hasDerivAt_id t).const_mul c
  exact ((Real.hasDerivAt_exp (c * t)).comp t h1).congr_deriv (mul_comm _ _)

private lemma hasDerivWithinAt_Ici_of_tendsto_deriv {u u' : ℝ → ℝ} {a : ℝ}
    (hcont : ContinuousWithinAt u (Ici a) a) (hderiv : ∀ t > a, HasDerivAt u (u' t) t)
    (htend : Tendsto u' (𝓝[>] a) (𝓝 (u' a))) : HasDerivWithinAt u (u' a) (Ici a) a := by
  have hdiff_set : Ici a \ {a} = Ioi a := by
    ext x; simp only [Set.mem_sdiff, mem_Ici, mem_singleton_iff, mem_Ioi]
    exact ⟨fun h ↦ lt_of_le_of_ne h.1 (Ne.symm h.2), fun h ↦ ⟨h.le, h.ne'⟩⟩
  rw [hasDerivWithinAt_iff_tendsto_slope, hdiff_set]
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hev := eventually_nhdsWithin_iff.mp ((Metric.tendsto_nhds.mp htend) (ε / 2) (half_pos hε))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  rw [eventually_nhdsWithin_iff]
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun y hy hyd ↦ ?_⟩
  have hcontOn : ContinuousOn u (Icc a y) := fun z hz ↦ by
    rcases eq_or_lt_of_le hz.1 with rfl | hza
    · exact hcont.mono Icc_subset_Ici_self
    · exact (hderiv z hza).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope u hyd hcontOn
    (fun z hz ↦ (hderiv z hz.1).differentiableAt.differentiableWithinAt)
  have hξ_dist : dist ξ a < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]
    linarith [hξ.2, show y - a < δ by simpa [Real.dist_eq, abs_of_pos (sub_pos.mpr hyd)] using hy]
  have hξb : |u' ξ - u' a| < ε / 2 := by simpa [Real.dist_eq] using hball hξ_dist hξ.1
  rw [(hderiv ξ hξ.1).deriv] at hslope
  rw [slope_def_field, ← hslope, Real.dist_eq]; linarith

/-- Generator-semigroup commutation $(\mathcal{L}_{\mathrm{OU}}(P_t f))(x) =
(P_t(\mathcal{L}_{\mathrm{OU}} f))(x)$ for $\gamma > 0$, $t \ge 0$, and $f \in C^2(\mathbb{R})$
with bounded first and second derivatives. -/
theorem ornsteinUhlenbeckGenerator_ornsteinUhlenbeckSemigroup {γ t : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t)
    (μ σ : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (h1 : ∃ K₁, ∀ y, |deriv f y| ≤ K₁) (h2 : ∃ K₂, ∀ y, |deriv (deriv f) y| ≤ K₂) (x : ℝ) :
    ornsteinUhlenbeckGenerator γ μ σ (ornsteinUhlenbeckSemigroup γ μ σ t f) x =
      ornsteinUhlenbeckSemigroup γ μ σ t (ornsteinUhlenbeckGenerator γ μ σ f) x := by
  have hdf1 : ContDiff ℝ 1 (deriv f) := contDiff_deriv_of_succ (n := 1) hf
  have hd_P1 := deriv_ornsteinUhlenbeckSemigroup γ μ σ t (hf.of_le one_le_two) h1 x
  have hd_P2 := deriv_deriv_ornsteinUhlenbeckSemigroup γ μ σ t hf h1 h2 x
  obtain ⟨K₁, hK₁⟩ := h1; obtain ⟨K₂, hK₂⟩ := h2
  set a_t : ℝ := ornsteinUhlenbeckMean γ μ t x
  set s_t : ℝ := Real.sqrt (ornsteinUhlenbeckVar γ σ t)
  have hv_t : s_t ^ 2 = (σ ^ 2 / (2 * γ)) * (1 - Real.exp (-2 * γ * t)) := by
    dsimp [s_t]; rw [Real.sq_sqrt (NNReal.coe_nonneg _), coe_ornsteinUhlenbeckVar hγ ht σ]
  have hibp := TauCeti.Probability.integral_mul_comp_affine_gaussianReal hdf1 hK₁ hK₂ a_t s_t
  have hint1 := integrable_comp_affine_gaussianReal hdf1.continuous hK₁ a_t s_t
  have hint2 := integrable_mul_comp_affine_gaussianReal hdf1.continuous hK₁ a_t s_t
  have hint3 := integrable_comp_affine_gaussianReal (hdf1.continuous_deriv le_rfl) hK₂ a_t s_t
  have hrhs : ornsteinUhlenbeckSemigroup γ μ σ t (ornsteinUhlenbeckGenerator γ μ σ f) x =
      (-γ * Real.exp (-γ * t) * (x - μ)) * ornsteinUhlenbeckSemigroup γ μ σ t (deriv f) x +
        (-γ * s_t ^ 2 + (1 / 2 : ℝ) * σ ^ 2) *
          ornsteinUhlenbeckSemigroup γ μ σ t (deriv (deriv f)) x := by
    simp_rw [ornsteinUhlenbeckSemigroup_eq_integral_gaussianReal]
    change ∫ z, ornsteinUhlenbeckGenerator γ μ σ f (a_t + s_t * z) ∂(gaussianReal 0 1) =
      (-γ * Real.exp (-γ * t) * (x - μ)) * (∫ z, deriv f (a_t + s_t * z) ∂(gaussianReal 0 1)) +
        (-γ * s_t ^ 2 + (1 / 2 : ℝ) * σ ^ 2) *
          ∫ z, deriv (deriv f) (a_t + s_t * z) ∂(gaussianReal 0 1)
    simp_rw [show ∀ z, ornsteinUhlenbeckGenerator γ μ σ f (a_t + s_t * z) =
        ((-γ * Real.exp (-γ * t) * (x - μ)) * deriv f (a_t + s_t * z) +
          (-γ * s_t) * (z * deriv f (a_t + s_t * z))) +
          ((1 / 2 : ℝ) * σ ^ 2) * deriv (deriv f) (a_t + s_t * z) from fun z ↦ by
        rw [ornsteinUhlenbeckGenerator_apply]; dsimp only [a_t]; rw [ornsteinUhlenbeckMean_apply]
        ring]
    rw [integral_add ((hint1.const_mul _).fun_add (hint2.const_mul _)) (hint3.const_mul _),
      integral_add (hint1.const_mul _) (hint2.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, hibp]
    ring
  rw [hrhs, show -γ * s_t ^ 2 + (1 / 2 : ℝ) * σ ^ 2 =
      (1 / 2 : ℝ) * σ ^ 2 * Real.exp (-2 * γ * t) by rw [hv_t]; have := hγ.ne'; field_simp; ring,
    ornsteinUhlenbeckGenerator_apply, hd_P1, hd_P2]
  ring

private lemma hasDerivAt_sqrt_ornsteinUhlenbeckVar {γ r σ : ℝ} (hγ : 0 < γ) (hr : 0 < r)
    (hσ : σ ≠ 0) :
    HasDerivAt (fun u ↦ Real.sqrt (ornsteinUhlenbeckVar γ σ u))
      (σ ^ 2 * Real.exp (-2 * γ * r) / (2 * Real.sqrt (ornsteinUhlenbeckVar γ σ r))) r := by
  have hv_pos : 0 < (ornsteinUhlenbeckVar γ σ r : ℝ) := by
    rw [coe_ornsteinUhlenbeckVar hγ hr.le σ]
    refine mul_pos (div_pos (sq_pos_of_ne_zero hσ) (by positivity)) ?_
    linarith [Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith : -2 * γ < 0) hr)]
  have hsub : HasDerivAt (fun u ↦ 1 - Real.exp (-2 * γ * u))
      (2 * γ * Real.exp (-2 * γ * r)) r :=
    ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_exp_const_mul (-2 * γ) r)).congr_deriv (by ring)
  have hv_d_raw : HasDerivAt (fun u ↦ (σ ^ 2 / (2 * γ)) * (1 - Real.exp (-2 * γ * u)))
      (σ ^ 2 * Real.exp (-2 * γ * r)) r :=
    (hsub.const_mul (σ ^ 2 / (2 * γ))).congr_deriv (by have := hγ.ne'; field_simp)
  have hv_ev : (fun u ↦ (ornsteinUhlenbeckVar γ σ u : ℝ)) =ᶠ[𝓝 r]
      fun u ↦ (σ ^ 2 / (2 * γ)) * (1 - Real.exp (-2 * γ * u)) := by
    filter_upwards [Ioi_mem_nhds hr] with u hu; exact coe_ornsteinUhlenbeckVar hγ hu.le σ
  exact (hv_d_raw.congr_of_eventuallyEq hv_ev).sqrt hv_pos.ne'

/-- Two-sided Kolmogorov equation on $(0, \infty)$ for $\gamma > 0$, $t > 0$, and
$f \in C^2(\mathbb{R})$ with bounded first and second derivatives. -/
theorem hasDerivAt_ornsteinUhlenbeckSemigroup {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t)
    (μ σ : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (h1 : ∃ K₁, ∀ y, |deriv f y| ≤ K₁) (h2 : ∃ K₂, ∀ y, |deriv (deriv f) y| ≤ K₂) (x : ℝ) :
    HasDerivAt (fun r ↦ ornsteinUhlenbeckSemigroup γ μ σ r f x)
      (ornsteinUhlenbeckGenerator γ μ σ (ornsteinUhlenbeckSemigroup γ μ σ t f) x) t := by
  have hd_P1 := deriv_ornsteinUhlenbeckSemigroup γ μ σ t (hf.of_le one_le_two) h1 x
  have hd_P2 := deriv_deriv_ornsteinUhlenbeckSemigroup γ μ σ t hf h1 h2 x
  rw [show ornsteinUhlenbeckGenerator γ μ σ (ornsteinUhlenbeckSemigroup γ μ σ t f) x =
      -γ * Real.exp (-γ * t) * (x - μ) * ornsteinUhlenbeckSemigroup γ μ σ t (deriv f) x +
        (1 / 2 : ℝ) * σ ^ 2 * Real.exp (-2 * γ * t) *
          ornsteinUhlenbeckSemigroup γ μ σ t (deriv (deriv f)) x by
    rw [ornsteinUhlenbeckGenerator_apply, hd_P1, hd_P2]; ring]
  obtain ⟨K₁, hK₁⟩ := h1; obtain ⟨K₂, hK₂⟩ := h2
  have hK₁0 : 0 ≤ K₁ := (abs_nonneg _).trans (hK₁ 0)
  have hdf1 : ContDiff ℝ 1 (deriv f) := contDiff_deriv_of_succ (n := 1) hf
  have hf_diff : Differentiable ℝ f := hf.differentiable two_ne_zero
  by_cases hσ : σ = 0
  · subst hσ
    rw [show (fun r ↦ ornsteinUhlenbeckSemigroup γ μ 0 r f x) =
        fun r ↦ f (ornsteinUhlenbeckMean γ μ r x) by
          ext r; rw [ornsteinUhlenbeckSemigroup_eq_integral_gaussianReal]; simp,
      show ornsteinUhlenbeckSemigroup γ μ 0 t (deriv f) x =
        deriv f (ornsteinUhlenbeckMean γ μ t x) by
          rw [ornsteinUhlenbeckSemigroup_eq_integral_gaussianReal]; simp]
    have hm : HasDerivAt (fun r ↦ ornsteinUhlenbeckMean γ μ r x)
        (-γ * Real.exp (-γ * t) * (x - μ)) t := by
      simp_rw [ornsteinUhlenbeckMean_apply]
      simpa [mul_assoc] using ((hasDerivAt_exp_const_mul (-γ) t).mul_const (x - μ)).const_add μ
    exact ((hf_diff _).hasDerivAt.comp t hm).congr_deriv (by ring)
  · let t₀ : ℝ := t / 2
    have ht₀ : 0 < t₀ := half_pos ht
    have hv_pos : ∀ r ≥ t₀, 0 < (ornsteinUhlenbeckVar γ σ r : ℝ) := fun r hr ↦ by
      have hr0 : 0 < r := ht₀.trans_le hr
      rw [coe_ornsteinUhlenbeckVar hγ hr0.le σ]
      refine mul_pos (div_pos (sq_pos_of_ne_zero hσ) (by positivity)) ?_
      linarith [Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith : -2 * γ < 0) hr0)]
    have hv_mono : ∀ r ≥ t₀, Real.sqrt (ornsteinUhlenbeckVar γ σ t₀) ≤
        Real.sqrt (ornsteinUhlenbeckVar γ σ r) := fun r hr ↦ by
      apply Real.sqrt_le_sqrt
      rw [coe_ornsteinUhlenbeckVar hγ ht₀.le σ, coe_ornsteinUhlenbeckVar hγ (ht₀.le.trans hr) σ]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (sq_nonneg σ) (by positivity))
      linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hr (by linarith : -2 * γ ≤ 0))]
    have hs_t0_pos : 0 < Real.sqrt (ornsteinUhlenbeckVar γ σ t₀) :=
      Real.sqrt_pos.mpr (hv_pos t₀ le_rfl)
    let F : ℝ → ℝ → ℝ := fun r z ↦
      f (ornsteinUhlenbeckMean γ μ r x + Real.sqrt (ornsteinUhlenbeckVar γ σ r) * z)
    let s_deriv : ℝ → ℝ := fun r ↦
      σ ^ 2 * Real.exp (-2 * γ * r) / (2 * Real.sqrt (ornsteinUhlenbeckVar γ σ r))
    let F' : ℝ → ℝ → ℝ := fun r z ↦
      deriv f (ornsteinUhlenbeckMean γ μ r x + Real.sqrt (ornsteinUhlenbeckVar γ σ r) * z) *
        (-γ * Real.exp (-γ * r) * (x - μ) + s_deriv r * z)
    let B0 : ℝ := K₁ * (γ * |x - μ|)
    let B1 : ℝ := K₁ * (σ ^ 2 / (2 * Real.sqrt (ornsteinUhlenbeckVar γ σ t₀)))
    rw [funext fun r ↦ ornsteinUhlenbeckSemigroup_eq_integral_gaussianReal γ μ σ r f x]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := gaussianReal 0 1) (F := F) (F' := F') (x₀ := t)
      (bound := fun z ↦ B0 + B1 * |z|) (s := Ici t₀) (Ici_mem_nhds (half_lt_self ht))
      (Eventually.of_forall fun _ ↦ (hf.continuous.comp (by fun_prop)).aestronglyMeasurable)
      (integrable_comp_affine_of_deriv_le (hf.of_le one_le_two) hK₁
        (ornsteinUhlenbeckMean γ μ t x) (Real.sqrt (ornsteinUhlenbeckVar γ σ t)))
      ((hdf1.continuous.comp (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun z r hr ↦ ?_)
      ((integrable_const B0).add
        ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul B1))
      (ae_of_all _ fun z r hr ↦ ?_)).2.congr_deriv ?_
    · have hr0 : 0 ≤ r := ht₀.le.trans hr
      have hexp1 : Real.exp (-γ * r) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hr0)
      have hexp2 : Real.exp (-2 * γ * r) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hr0)
      have hs_le : |s_deriv r| ≤ σ ^ 2 / (2 * Real.sqrt (ornsteinUhlenbeckVar γ σ t₀)) := by
        dsimp [s_deriv]
        rw [abs_of_nonneg
          (div_nonneg (mul_nonneg (sq_nonneg σ) (Real.exp_pos _).le) (by positivity))]
        exact (div_le_div_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg σ) hexp2)
          (by positivity)).trans
          (div_le_div_of_nonneg_left (sq_nonneg σ) (by positivity) (by linarith [hv_mono r hr]))
      have hm_le : |-γ * Real.exp (-γ * r) * (x - μ)| ≤ γ * |x - μ| := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos hγ, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp1 hγ.le)
          (abs_nonneg _)).trans_eq (by ring)
      rw [Real.norm_eq_abs]; dsimp [F']; rw [abs_mul]
      have htri := abs_add_le (-γ * Real.exp (-γ * r) * (x - μ)) (s_deriv r * z)
      rw [abs_mul (s_deriv r) z] at htri
      exact (mul_le_mul (hK₁ _)
        (htri.trans (add_le_add hm_le (mul_le_mul_of_nonneg_right hs_le (abs_nonneg _))))
        (abs_nonneg _) hK₁0).trans_eq (by dsimp [B0, B1]; ring)
    · have hm_d : HasDerivAt (fun u ↦ ornsteinUhlenbeckMean γ μ u x)
          (-γ * Real.exp (-γ * r) * (x - μ)) r := by
        simp_rw [ornsteinUhlenbeckMean_apply]
        simpa [mul_assoc] using ((hasDerivAt_exp_const_mul (-γ) r).mul_const (x - μ)).const_add μ
      have hs_d := hasDerivAt_sqrt_ornsteinUhlenbeckVar hγ (ht₀.trans_le hr) hσ
      exact (hf_diff _).hasDerivAt.comp r (hm_d.add (hs_d.mul_const z))
    · set a_t : ℝ := ornsteinUhlenbeckMean γ μ t x
      set s_t : ℝ := Real.sqrt (ornsteinUhlenbeckVar γ σ t)
      have hs_t_pos : 0 < s_t := Real.sqrt_pos.mpr (hv_pos t (half_lt_self ht).le)
      have hibp := TauCeti.Probability.integral_mul_comp_affine_gaussianReal hdf1 hK₁ hK₂ a_t s_t
      have hint1 := integrable_comp_affine_gaussianReal hdf1.continuous hK₁ a_t s_t
      have hint2 := integrable_mul_comp_affine_gaussianReal hdf1.continuous hK₁ a_t s_t
      simp_rw [show ∀ z, F' t z =
          (-γ * Real.exp (-γ * t) * (x - μ)) * deriv f (a_t + s_t * z) +
            s_deriv t * (z * deriv f (a_t + s_t * z)) from fun _ ↦ by dsimp [F', a_t, s_t]; ring]
      rw [integral_add (hint1.const_mul _) (hint2.const_mul _),
        integral_const_mul, integral_const_mul, hibp]
      have hs_mul : s_deriv t * s_t = (1 / 2 : ℝ) * σ ^ 2 * Real.exp (-2 * γ * t) := by
        dsimp only [s_deriv]; change σ ^ 2 * Real.exp (-2 * γ * t) / (2 * s_t) * s_t = _
        have hne : s_t ≠ 0 := hs_t_pos.ne'; field_simp [hne]
      simp_rw [ornsteinUhlenbeckSemigroup_eq_integral_gaussianReal]
      change (-γ * Real.exp (-γ * t) * (x - μ)) *
          (∫ z, deriv f (a_t + s_t * z) ∂(gaussianReal 0 1)) +
          s_deriv t * (s_t * ∫ z, deriv (deriv f) (a_t + s_t * z) ∂(gaussianReal 0 1)) =
        -γ * Real.exp (-γ * t) * (x - μ) * (∫ z, deriv f (a_t + s_t * z) ∂(gaussianReal 0 1)) +
          (1 / 2 : ℝ) * σ ^ 2 * Real.exp (-2 * γ * t) *
            ∫ z, deriv (deriv f) (a_t + s_t * z) ∂(gaussianReal 0 1)
      rw [← mul_assoc (s_deriv t), hs_mul]

private lemma continuous_ornsteinUhlenbeckSemigroup_time (γ μ σ : ℝ) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_bdd : ∃ K, ∀ y, |g y| ≤ K) (x : ℝ) :
    Continuous (fun r ↦ ornsteinUhlenbeckSemigroup γ μ σ r g x) := by
  rw [funext fun r ↦ ornsteinUhlenbeckSemigroup_eq_integral_gaussianReal γ μ σ r g x]
  refine continuous_gaussian_param hg_cont hg_bdd
    (by simp_rw [ornsteinUhlenbeckMean_apply]; fun_prop) ?_
  simp_rw [ornsteinUhlenbeckVar_apply]
  exact Real.continuous_sqrt.comp
    (NNReal.continuous_coe.comp (continuous_real_toNNReal.comp (by fun_prop)))

/-- Kolmogorov backward/forward equation on $[0, \infty)$ for $\gamma > 0$, $t \ge 0$, and
$f \in C^2_b(\mathbb{R})$. -/
theorem hasDerivWithinAt_ornsteinUhlenbeckSemigroup {γ t : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t)
    (μ σ : ℝ) {f : ℝ → ℝ} (hf : IsContDiffTwoBounded f) (x : ℝ) :
    HasDerivWithinAt (fun r ↦ ornsteinUhlenbeckSemigroup γ μ σ r f x)
      (ornsteinUhlenbeckGenerator γ μ σ (ornsteinUhlenbeckSemigroup γ μ σ t f) x)
      (Ici 0) t := by
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv
  have hd2f_cont : Continuous (deriv (deriv f)) := hf.continuous_deriv_deriv
  rcases hf with ⟨hf_cd, ⟨K₀, hK₀⟩, ⟨K₁, hK₁⟩, ⟨K₂, hK₂⟩⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · let u : ℝ → ℝ := fun r ↦ ornsteinUhlenbeckSemigroup γ μ σ r f x
    let u' : ℝ → ℝ := fun r ↦
      -γ * Real.exp (-γ * r) * (x - μ) * ornsteinUhlenbeckSemigroup γ μ σ r (deriv f) x +
        (1 / 2 : ℝ) * σ ^ 2 * Real.exp (-2 * γ * r) *
          ornsteinUhlenbeckSemigroup γ μ σ r (deriv (deriv f)) x
    have hu0 : u' 0 = ornsteinUhlenbeckGenerator γ μ σ
        (ornsteinUhlenbeckSemigroup γ μ σ 0 f) x := by
      rw [funext fun y ↦ ornsteinUhlenbeckSemigroup_zero γ μ σ f y]
      dsimp only [u']
      rw [ornsteinUhlenbeckSemigroup_zero, ornsteinUhlenbeckSemigroup_zero,
        ornsteinUhlenbeckGenerator_apply]
      simp
    rw [← hu0]
    have hu_cont := continuous_ornsteinUhlenbeckSemigroup_time γ μ σ hf_cd.continuous ⟨K₀, hK₀⟩ x
    have hc1 := continuous_ornsteinUhlenbeckSemigroup_time γ μ σ hdf_cont ⟨K₁, hK₁⟩ x
    have hc2 := continuous_ornsteinUhlenbeckSemigroup_time γ μ σ hd2f_cont ⟨K₂, hK₂⟩ x
    have hu'_cont : Continuous u' :=
      (((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
        continuous_const).mul hc1).add
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
          hc2)
    refine hasDerivWithinAt_Ici_of_tendsto_deriv hu_cont.continuousAt.continuousWithinAt
      (fun r hr ↦ ?_) (hu'_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have hd := hasDerivAt_ornsteinUhlenbeckSemigroup hγ hr μ σ hf_cd ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩ x
    have hd_P1 := deriv_ornsteinUhlenbeckSemigroup γ μ σ r (hf_cd.of_le one_le_two) ⟨K₁, hK₁⟩ x
    have hd_P2 := deriv_deriv_ornsteinUhlenbeckSemigroup γ μ σ r hf_cd ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩ x
    refine hd.congr_deriv ?_
    rw [ornsteinUhlenbeckGenerator_apply, hd_P1, hd_P2]; dsimp [u']; ring
  · exact (hasDerivAt_ornsteinUhlenbeckSemigroup hγ ht_pos μ σ hf_cd ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩
      x).hasDerivWithinAt

/-- Local Poincaré inequality $(P_t(f^2))(x) - ((P_t f)(x))^2 \le
\frac{1 - e^{-2\gamma t}}{\gamma}\,P_t(\Gamma_{\mathcal{L}_{\mathrm{OU}}}(f, f))(x)$ for
$\gamma > 0$, $t \ge 0$, and $f \in C^2_b(\mathbb{R})$. -/
theorem ornsteinUhlenbeckSemigroup_sq_sub_sq_le {γ t : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t)
    (μ σ : ℝ) {f : ℝ → ℝ} (hf : IsContDiffTwoBounded f) (x : ℝ) :
    ornsteinUhlenbeckSemigroup γ μ σ t (f ^ 2) x -
        (ornsteinUhlenbeckSemigroup γ μ σ t f x) ^ 2 ≤
      ((1 - Real.exp (-2 * γ * t)) / γ) *
        ornsteinUhlenbeckSemigroup γ μ σ t
          (bilinearCarreDuChamp (ornsteinUhlenbeckGenerator γ μ σ) f f) x := by
  rcases hf with ⟨hf_cd, ⟨K₀, hK₀⟩, ⟨K₁, hK₁⟩, _⟩
  set a_t : ℝ := ornsteinUhlenbeckMean γ μ t x
  set s_t : ℝ := Real.sqrt (ornsteinUhlenbeckVar γ σ t)
  let g : ℝ → ℝ := fun z ↦ f (a_t + s_t * z)
  have hg_cd : ContDiff ℝ 1 g :=
    (hf_cd.of_le one_le_two).comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hg_deriv : ∀ z, deriv g z = deriv f (a_t + s_t * z) * s_t := fun z ↦ by
    have haff : HasDerivAt (fun u : ℝ ↦ a_t + s_t * u) s_t z := by
      simpa using ((hasDerivAt_id z).const_mul s_t).const_add a_t
    exact (((hf_cd.of_le one_le_two).differentiable one_ne_zero _).hasDerivAt.comp z haff).deriv
  have hpoinc := TauCeti.Probability.variance_le_integral_deriv_sq_gaussianReal hg_cd
    ⟨K₀, fun _ ↦ hK₀ _⟩ ⟨K₁ * |s_t|, fun z ↦ by
      rw [hg_deriv z, abs_mul]; exact mul_le_mul_of_nonneg_right (hK₁ _) (abs_nonneg _)⟩
  rw [variance_eq_sub (MemLp.of_bound hg_cd.continuous.aestronglyMeasurable K₀
    (ae_of_all _ fun _ ↦ by simpa [Real.norm_eq_abs] using hK₀ _))] at hpoinc
  have hlhs : (∫ z, (g ^ 2) z ∂(gaussianReal 0 1)) - (∫ z, g z ∂(gaussianReal 0 1)) ^ 2 =
      ornsteinUhlenbeckSemigroup γ μ σ t (f ^ 2) x -
        (ornsteinUhlenbeckSemigroup γ μ σ t f x) ^ 2 := by
    simp_rw [ornsteinUhlenbeckSemigroup_eq_integral_gaussianReal]; rfl
  have hΓ_eq : bilinearCarreDuChamp (ornsteinUhlenbeckGenerator γ μ σ) f f =
      fun y ↦ (1 / 2 : ℝ) * σ ^ 2 * (deriv f y) ^ 2 := by
    rw [ornsteinUhlenbeckGenerator_eq_diffusionGenerator]
    exact funext (bilinearCarreDuChamp_diffusionGenerator_self _ _ hf_cd)
  have hrhs : (∫ z, deriv g z ^ 2 ∂(gaussianReal 0 1)) =
      ((1 - Real.exp (-2 * γ * t)) / γ) *
        ornsteinUhlenbeckSemigroup γ μ σ t
          (bilinearCarreDuChamp (ornsteinUhlenbeckGenerator γ μ σ) f f) x := by
    rw [hΓ_eq, ornsteinUhlenbeckSemigroup_eq_integral_gaussianReal]
    have hv_t : s_t ^ 2 = (σ ^ 2 / (2 * γ)) * (1 - Real.exp (-2 * γ * t)) := by
      dsimp [s_t]; rw [Real.sq_sqrt (NNReal.coe_nonneg _), coe_ornsteinUhlenbeckVar hγ ht σ]
    simp_rw [show ∀ z, deriv g z ^ 2 =
        ((1 - Real.exp (-2 * γ * t)) / γ) *
          ((1 / 2 : ℝ) * σ ^ 2 * (deriv f (a_t + s_t * z)) ^ 2) from fun z ↦ by
      rw [hg_deriv z, show (deriv f (a_t + s_t * z) * s_t) ^ 2 =
        s_t ^ 2 * (deriv f (a_t + s_t * z)) ^ 2 by ring, hv_t]
      have := hγ.ne'; field_simp]
    rw [integral_const_mul]
  linarith [hpoinc, hlhs, hrhs]

/-- Exact Bakry–Émery $\Gamma_2$ curvature identity on $C^3(\mathbb{R})$:
$\Gamma_{2,\mathcal{L}_{\mathrm{OU}}}(f, f)(x) =
\gamma\,\Gamma_{\mathcal{L}_{\mathrm{OU}}}(f, f)(x) + \frac{1}{4}\sigma^4\,(f''(x))^2$. -/
theorem ornsteinUhlenbeckCarreDuChampIter_self_eq (γ μ σ : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) (x : ℝ) :
    ornsteinUhlenbeckCarreDuChampIter γ μ σ f f x =
      γ * bilinearCarreDuChamp (ornsteinUhlenbeckGenerator γ μ σ) f f x +
        (1 / 4 : ℝ) * σ ^ 4 * (deriv (deriv f) x) ^ 2 := by
  have h23 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  have hdf1 := contDiff_deriv_of_succ (n := 2) hf; have hdf2 := contDiff_deriv_of_succ (n := 1) hdf1
  have hf2 := hdf1.differentiable two_ne_zero; have hf3 := hdf2.differentiable one_ne_zero
  have hΓx : bilinearCarreDuChamp (ornsteinUhlenbeckGenerator γ μ σ) f f x =
      (1 / 2 : ℝ) * σ ^ 2 * (deriv f x) ^ 2 := by
    rw [ornsteinUhlenbeckGenerator_eq_diffusionGenerator]
    exact bilinearCarreDuChamp_diffusionGenerator_self _ _ (hf.of_le h23) x
  have hdΓ1 : deriv (fun y ↦ (1 / 2 : ℝ) * σ ^ 2 * deriv f y * deriv f y) =
      fun y ↦ σ ^ 2 * (deriv f y * deriv (deriv f) y) := funext fun y ↦ by
    have h : HasDerivAt (fun z ↦ (1 / 2 : ℝ) * σ ^ 2 * deriv f z * deriv f z)
        (((1 / 2 : ℝ) * σ ^ 2 * deriv (deriv f) y) * deriv f y +
          ((1 / 2 : ℝ) * σ ^ 2 * deriv f y) * deriv (deriv f) y) y :=
      ((hf2 y).hasDerivAt.const_mul ((1 / 2 : ℝ) * σ ^ 2)).mul (hf2 y).hasDerivAt
    rw [h.deriv]; ring
  have hdΓ2 : deriv (deriv (fun y ↦ (1 / 2 : ℝ) * σ ^ 2 * deriv f y * deriv f y)) x =
      σ ^ 2 * ((deriv (deriv f) x) ^ 2 + deriv f x * deriv (deriv (deriv f)) x) := by
    rw [hdΓ1]
    have h : HasDerivAt (fun y ↦ σ ^ 2 * (deriv f y * deriv (deriv f) y))
        (σ ^ 2 * (deriv (deriv f) x * deriv (deriv f) x +
          deriv f x * deriv (deriv (deriv f)) x)) x :=
      ((hf2 x).hasDerivAt.mul (hf3 x).hasDerivAt).const_mul (σ ^ 2)
    rw [h.deriv]; ring
  have hdLf : deriv (diffusionGenerator (fun y ↦ -γ * (y - μ)) (fun _ ↦ σ ^ 2) f) x =
      -γ * deriv f x - γ * (x - μ) * deriv (deriv f) x +
        (1 / 2 : ℝ) * σ ^ 2 * deriv (deriv (deriv f)) x := by
    rw [funext (diffusionGenerator_apply (fun y ↦ -γ * (y - μ)) (fun _ ↦ σ ^ 2) f)]
    have hb_d : HasDerivAt (fun y : ℝ ↦ -γ * (y - μ)) (-γ) x := by
      simpa using ((hasDerivAt_id x).sub_const μ).const_mul (-γ)
    have h : HasDerivAt (fun y ↦ (-γ * (y - μ)) * deriv f y +
          (1 / 2 : ℝ) * σ ^ 2 * deriv (deriv f) y)
        ((-γ * deriv f x + (-γ * (x - μ)) * deriv (deriv f) x) +
          (1 / 2 : ℝ) * σ ^ 2 * deriv (deriv (deriv f)) x) x :=
      (hb_d.mul (hf2 x).hasDerivAt).add ((hf3 x).hasDerivAt.const_mul ((1 / 2 : ℝ) * σ ^ 2))
    rw [h.deriv]; ring
  rw [ornsteinUhlenbeckCarreDuChampIter_apply, diffusionCarreDuChampIter_apply,
    diffusionGenerator_apply, congrFun hdΓ1 x, hdΓ2, hdLf, hΓx]
  ring

/-- Sharp Bakry–Émery curvature lower bound
$\gamma\,\Gamma_{\mathcal{L}_{\mathrm{OU}}}(f, f)(x) \le
\Gamma_{2,\mathcal{L}_{\mathrm{OU}}}(f, f)(x)$ on $C^3(\mathbb{R})$. -/
theorem mul_bilinearCarreDuChamp_le_ornsteinUhlenbeckCarreDuChampIter (γ μ σ : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) (x : ℝ) :
    γ * bilinearCarreDuChamp (ornsteinUhlenbeckGenerator γ μ σ) f f x ≤
      ornsteinUhlenbeckCarreDuChampIter γ μ σ f f x := by
  rw [ornsteinUhlenbeckCarreDuChampIter_self_eq γ μ σ hf x]
  linarith [show 0 ≤ (1 / 4 : ℝ) * σ ^ 4 * (deriv (deriv f) x) ^ 2 by positivity]

end BakryEmeryAndKolmogorov

section PathwiseLangevinSDE

/-- Doob's pathwise Ornstein–Uhlenbeck (Langevin) process driven by
$W : \mathbb{R}_{\ge 0} \to \Omega \to \mathbb{R}$:
$X_t(\omega) = \mu + e^{-\gamma t}(x_0 - \mu) + \sigma(W_t(\omega) - W_0(\omega)) -
\gamma\sigma \int_0^t e^{-\gamma(t - s)}(W_s(\omega) - W_0(\omega))\,\mathrm{d}s$. -/
noncomputable def ornsteinUhlenbeckPathwise {Ω : Type*} (γ μ σ x₀ : ℝ)
    (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω₀ : Ω) : ℝ :=
  μ + Real.exp (-γ * (t : ℝ)) * (x₀ - μ) + σ * (W t ω₀ - W 0 ω₀) -
    γ * σ * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-γ * ((t : ℝ) - s)) * (W s.toNNReal ω₀ - W 0 ω₀)

/-- Definitional function equality for `ProbabilityTheory.ornsteinUhlenbeckPathwise`. -/
lemma ornsteinUhlenbeckPathwise_def {Ω : Type*} (γ μ σ x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) :
    ornsteinUhlenbeckPathwise γ μ σ x₀ W =
      fun (t : ℝ≥0) ω₀ ↦ μ + Real.exp (-γ * (t : ℝ)) * (x₀ - μ) + σ * (W t ω₀ - W 0 ω₀) -
        γ * σ * ∫ s in (0 : ℝ)..(t : ℝ),
          Real.exp (-γ * ((t : ℝ) - s)) * (W s.toNNReal ω₀ - W 0 ω₀) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.ornsteinUhlenbeckPathwise`. -/
@[simp, grind =] lemma ornsteinUhlenbeckPathwise_apply {Ω : Type*} (γ μ σ x₀ : ℝ)
    (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω₀ : Ω) :
    ornsteinUhlenbeckPathwise γ μ σ x₀ W t ω₀ =
      μ + Real.exp (-γ * (t : ℝ)) * (x₀ - μ) + σ * (W t ω₀ - W 0 ω₀) -
        γ * σ * ∫ s in (0 : ℝ)..(t : ℝ),
          Real.exp (-γ * ((t : ℝ) - s)) * (W s.toNNReal ω₀ - W 0 ω₀) := rfl

/-- At time $t = 0$, `ProbabilityTheory.ornsteinUhlenbeckPathwise` evaluates to $x_0$. -/
lemma ornsteinUhlenbeckPathwise_zero {Ω : Type*} (γ μ σ x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω₀ : Ω) :
    ornsteinUhlenbeckPathwise γ μ σ x₀ W 0 ω₀ = x₀ := by simp [ornsteinUhlenbeckPathwise_apply]

private lemma conv_eq_exp_mul_primitive (γ : ℝ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) :
    (∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-γ * ((t : ℝ) - s)) * w s.toNNReal) =
      Real.exp (-γ * (t : ℝ)) * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (γ * s) * w s.toNNReal := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [show Real.exp (-γ * ((t : ℝ) - s)) = Real.exp (-γ * (t : ℝ)) * Real.exp (γ * s) by
    rw [← Real.exp_add]; congr 1; ring, mul_assoc]

/-- Sample-path continuity of `ProbabilityTheory.ornsteinUhlenbeckPathwise` for every continuous
driving trajectory $t \mapsto W_t(\omega_0)$. -/
theorem continuous_ornsteinUhlenbeckPathwise {Ω : Type*} (γ μ σ x₀ : ℝ)
    {W : ℝ≥0 → Ω → ℝ} {ω₀ : Ω} (hWc : Continuous fun t : ℝ≥0 ↦ W t ω₀) :
    Continuous fun t : ℝ≥0 ↦ ornsteinUhlenbeckPathwise γ μ σ x₀ W t ω₀ := by
  let w : ℝ≥0 → ℝ := fun t ↦ W t ω₀ - W 0 ω₀
  have hw : Continuous w := hWc.sub continuous_const
  have heq : (fun t : ℝ≥0 ↦ ornsteinUhlenbeckPathwise γ μ σ x₀ W t ω₀) =
      fun t : ℝ≥0 ↦ μ + Real.exp (-γ * (t : ℝ)) * (x₀ - μ) + σ * w t -
        γ * σ * (Real.exp (-γ * (t : ℝ)) *
          ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (γ * s) * w s.toNNReal) := by
    ext t; rw [ornsteinUhlenbeckPathwise_apply, conv_eq_exp_mul_primitive γ w t]
  rw [heq]
  have hprim : Continuous (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, Real.exp (γ * s) * w s.toNNReal) :=
    intervalIntegral.continuous_primitive (fun a b ↦
      (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (γ * s) * w s.toNNReal).intervalIntegrable
        a b) 0
  have hcomp :
      Continuous (fun t : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (γ * s) * w s.toNNReal) :=
    hprim.comp NNReal.continuous_coe
  fun_prop

/-- Doob's pathwise Langevin process solves the integral Langevin equation
$X_t(\omega_0) = x_0 - \gamma \int_0^t (X_s(\omega_0) - \mu)\,\mathrm{d}s +
\sigma(W_t(\omega_0) - W_0(\omega_0))$ for every continuous driving trajectory. -/
theorem ornsteinUhlenbeckPathwise_eq_integral {Ω : Type*} (γ μ σ x₀ : ℝ)
    {W : ℝ≥0 → Ω → ℝ} {ω₀ : Ω} (hWc : Continuous fun t : ℝ≥0 ↦ W t ω₀) (t : ℝ≥0) :
    ornsteinUhlenbeckPathwise γ μ σ x₀ W t ω₀ =
      x₀ - γ * (∫ s in (0 : ℝ)..(t : ℝ),
        (ornsteinUhlenbeckPathwise γ μ σ x₀ W s.toNNReal ω₀ - μ)) +
        σ * (W t ω₀ - W 0 ω₀) := by
  let w : ℝ≥0 → ℝ := fun u ↦ W u ω₀ - W 0 ω₀; have hw : Continuous w := hWc.sub continuous_const
  let f_int : ℝ → ℝ := fun s ↦ Real.exp (γ * s) * w s.toNNReal
  have hf_cont : Continuous f_int := by dsimp [f_int]; fun_prop
  let F : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, f_int s
  let G : ℝ → ℝ := fun r ↦ Real.exp (-γ * r) * F r
  let H : ℝ → ℝ := fun r ↦ Real.exp (-γ * r) * (x₀ - μ) - γ * σ * G r
  have hF_deriv : ∀ r : ℝ, HasDerivAt F (f_int r) r := fun r ↦
    (intervalIntegral.integral_hasStrictDerivAt_right
      (hf_cont.intervalIntegrable 0 r) (hf_cont.stronglyMeasurableAtFilter volume _)
      hf_cont.continuousAt).hasDerivAt
  have hG_deriv : ∀ r : ℝ, HasDerivAt G (-γ * G r + w r.toNNReal) r := fun r ↦ by
    refine ((hasDerivAt_exp_const_mul (-γ) r).mul (hF_deriv r)).congr_deriv ?_
    dsimp only [G, f_int]
    have h1 : Real.exp (-γ * r) * Real.exp (γ * r) = 1 := by rw [← Real.exp_add]; simp
    linear_combination (w r.toNNReal) * h1
  have hH_deriv : ∀ r : ℝ, HasDerivAt H
      (-γ * (Real.exp (-γ * r) * (x₀ - μ) + σ * w r.toNNReal - γ * σ * G r)) r := fun r ↦
    (((hasDerivAt_exp_const_mul (-γ) r).mul_const (x₀ - μ)).sub
      ((hG_deriv r).const_mul (γ * σ))).congr_deriv (by ring)
  have hF_cont : Continuous F :=
    intervalIntegral.continuous_primitive (fun a b ↦ hf_cont.intervalIntegrable a b) 0
  have hG_cont : Continuous G := by dsimp [G]; fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hH_deriv r)
    ((by fun_prop : Continuous fun r ↦
      -γ * (Real.exp (-γ * r) * (x₀ - μ) + σ * w r.toNNReal - γ * σ * G r)).intervalIntegrable
        0 (t : ℝ))
  have hH0 : H 0 = x₀ - μ := by simp [H, G, F]
  have hHt : H (t : ℝ) = ornsteinUhlenbeckPathwise γ μ σ x₀ W t ω₀ - μ - σ * w t := by
    rw [ornsteinUhlenbeckPathwise_apply, conv_eq_exp_mul_primitive γ w t]
    dsimp [H, G, F, f_int, w]; ring
  have hint_congr :
      (∫ s in (0 : ℝ)..(t : ℝ), -γ * (ornsteinUhlenbeckPathwise γ μ σ x₀ W s.toNNReal ω₀ - μ)) =
      (∫ s in (0 : ℝ)..(t : ℝ),
        -γ * (Real.exp (-γ * s) * (x₀ - μ) + σ * w s.toNNReal - γ * σ * G s)) := by
    rw [intervalIntegral.integral_of_le t.coe_nonneg, intervalIntegral.integral_of_le t.coe_nonneg]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [ornsteinUhlenbeckPathwise_apply, conv_eq_exp_mul_primitive γ w s.toNNReal,
      Real.coe_toNNReal s hs.1.le]
    dsimp [G, F, f_int, w]; ring
  rw [intervalIntegral.integral_const_mul] at hint_congr
  linarith [hftc, hH0, hHt, hint_congr]

/-- Uniqueness of continuous solutions to the pathwise integral Langevin equation. -/
theorem eq_ornsteinUhlenbeckPathwise_of_integral_eq {Ω : Type*} (γ μ σ x₀ : ℝ)
    {W : ℝ≥0 → Ω → ℝ} {ω₀ : Ω} (hWc : Continuous fun t : ℝ≥0 ↦ W t ω₀)
    {Y : ℝ≥0 → ℝ} (hYc : Continuous Y)
    (hY_eq : ∀ t : ℝ≥0, Y t =
      x₀ - γ * (∫ s in (0 : ℝ)..(t : ℝ), (Y s.toNNReal - μ)) + σ * (W t ω₀ - W 0 ω₀)) :
    Y = fun t ↦ ornsteinUhlenbeckPathwise γ μ σ x₀ W t ω₀ := by
  let X : ℝ≥0 → ℝ := fun t ↦ ornsteinUhlenbeckPathwise γ μ σ x₀ W t ω₀
  have hXc : Continuous X := continuous_ornsteinUhlenbeckPathwise γ μ σ x₀ hWc
  let D : ℝ≥0 → ℝ := fun t ↦ Y t - X t; have hD_cont : Continuous D := hYc.sub hXc
  have hD_eq : ∀ t : ℝ≥0, D t = -γ * ∫ s in (0 : ℝ)..(t : ℝ), D s.toNNReal := fun t ↦ by
    have h1 := hY_eq t
    have h2 : X t =
        x₀ - γ * (∫ s in (0 : ℝ)..(t : ℝ), (X s.toNNReal - μ)) + σ * (W t ω₀ - W 0 ω₀) :=
      ornsteinUhlenbeckPathwise_eq_integral γ μ σ x₀ hWc t
    have hsub : (∫ s in (0 : ℝ)..(t : ℝ), (Y s.toNNReal - μ)) -
        (∫ s in (0 : ℝ)..(t : ℝ), (X s.toNNReal - μ)) =
        ∫ s in (0 : ℝ)..(t : ℝ), D s.toNNReal := by
      rw [← intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun s : ℝ ↦ Y s.toNNReal - μ).intervalIntegrable 0 (t : ℝ))
        ((by fun_prop : Continuous fun s : ℝ ↦ X s.toNNReal - μ).intervalIntegrable 0 (t : ℝ))]
      exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [D]; ring
    change Y t - X t = -γ * ∫ s in (0 : ℝ)..(t : ℝ), D s.toNNReal
    linear_combination h1 - h2 - γ * hsub
  let d_ext : ℝ → ℝ := fun s ↦ D s.toNNReal
  have hd_cont : Continuous d_ext := hD_cont.comp continuous_real_toNNReal
  let I : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, d_ext s; let G := fun r ↦ Real.exp (γ * r) * I r
  have hI_deriv : ∀ r : ℝ, HasDerivAt I (d_ext r) r := fun r ↦
    (intervalIntegral.integral_hasStrictDerivAt_right
      (hd_cont.intervalIntegrable 0 r) (hd_cont.stronglyMeasurableAtFilter volume _)
      hd_cont.continuousAt).hasDerivAt
  have hG_deriv : ∀ r : ℝ, HasDerivAt G (Real.exp (γ * r) * (γ * I r + d_ext r)) r := fun r ↦
    ((hasDerivAt_exp_const_mul γ r).mul (hI_deriv r)).congr_deriv (by ring)
  have hG_zero : ∀ t : ℝ≥0, G (t : ℝ) = 0 := fun t ↦ by
    rcases eq_or_lt_of_le t.coe_nonneg with ht0 | ht_pos
    · simp [G, I, ← ht0]
    · have hconst : ∀ r ∈ interior (Icc (0 : ℝ) (t : ℝ)), deriv G r = 0 := by
        rw [interior_Icc]; intro r hr; rw [(hG_deriv r).deriv]
        have hDr : d_ext r = -γ * I r := by
          dsimp [d_ext, I]; conv_rhs => rw [← Real.coe_toNNReal r hr.1.le]
          exact hD_eq r.toNNReal
        rw [hDr]; ring
      have hG_cont : ContinuousOn G (Icc 0 (t : ℝ)) :=
        fun r _ ↦ (hG_deriv r).continuousAt.continuousWithinAt
      have hG_diff : DifferentiableOn ℝ G (interior (Icc 0 (t : ℝ))) :=
        fun r _ ↦ (hG_deriv r).differentiableAt.differentiableWithinAt
      have hle1 := (convex_Icc (0 : ℝ) (t : ℝ)).image_sub_le_mul_sub_of_deriv_le
        hG_cont hG_diff (fun r hr ↦ (hconst r hr).le) 0 ⟨le_rfl, ht_pos.le⟩ (t : ℝ)
        ⟨ht_pos.le, le_rfl⟩ ht_pos.le
      have hle2 := (convex_Icc (0 : ℝ) (t : ℝ)).mul_sub_le_image_sub_of_le_deriv
        hG_cont hG_diff (fun r hr ↦ (hconst r hr).ge) 0 ⟨le_rfl, ht_pos.le⟩ (t : ℝ)
        ⟨ht_pos.le, le_rfl⟩ ht_pos.le
      have hG0 : G 0 = 0 := by simp [G, I]
      linarith
  ext t
  have hIt : I (t : ℝ) = 0 := (mul_eq_zero.mp (hG_zero t)).resolve_left (Real.exp_pos _).ne'
  have hDt : D t = 0 := by rw [hD_eq t]; dsimp [I, d_ext] at hIt; rw [hIt, mul_zero]
  exact sub_eq_zero.mp hDt

/-- Existence and uniqueness of a continuous solution on $\mathbb{R}_{\ge 0}$ to the pathwise
integral Langevin equation driven by any continuous trajectory $t \mapsto W_t(\omega_0)$. -/
theorem existsUnique_continuous_langevin_integral_eq {Ω : Type*} (γ μ σ x₀ : ℝ)
    {W : ℝ≥0 → Ω → ℝ} {ω₀ : Ω} (hWc : Continuous fun t : ℝ≥0 ↦ W t ω₀) :
    ∃! Y : ℝ≥0 → ℝ, Continuous Y ∧
      ∀ t : ℝ≥0, Y t =
        x₀ - γ * (∫ s in (0 : ℝ)..(t : ℝ), (Y s.toNNReal - μ)) + σ * (W t ω₀ - W 0 ω₀) :=
  ⟨fun t ↦ ornsteinUhlenbeckPathwise γ μ σ x₀ W t ω₀,
    ⟨continuous_ornsteinUhlenbeckPathwise γ μ σ x₀ hWc,
      ornsteinUhlenbeckPathwise_eq_integral γ μ σ x₀ hWc⟩,
    fun _ ⟨hYc, hY_eq⟩ ↦ eq_ornsteinUhlenbeckPathwise_of_integral_eq γ μ σ x₀ hWc hYc hY_eq⟩

/-- Strong $(\mathcal{F}_t)$-adaptedness of `ProbabilityTheory.ornsteinUhlenbeckPathwise` whenever
$W$ is strongly $(\mathcal{F}_t)$-adapted and has everywhere continuous sample paths. -/
theorem stronglyAdapted_ornsteinUhlenbeckPathwise {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (γ μ σ x₀ : ℝ) {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : StronglyAdapted ℱ W) (hWc : ∀ ω₀, Continuous fun t : ℝ≥0 ↦ W t ω₀) :
    StronglyAdapted ℱ (ornsteinUhlenbeckPathwise γ μ σ x₀ W) := by
  intro t
  let K : ℝ≥0 → Ω → ℝ := fun u ω₀ ↦ Real.exp (-γ * ((t : ℝ) - (u : ℝ))) * (W u ω₀ - W 0 ω₀)
  have hK_adap : StronglyAdapted ℱ K := fun s ↦
    stronglyMeasurable_const.mul ((hW s).sub (hW.stronglyMeasurable_le zero_le))
  have hK_prog : IsStronglyProgressive ℱ K :=
    hK_adap.isStronglyProgressive_of_continuous fun ω₀ ↦ by dsimp [K]; fun_prop
  have h_conv : StronglyMeasurable[ℱ t]
      (fun ω₀ ↦ ∫ s in (0 : ℝ)..(t : ℝ),
        Real.exp (-γ * ((t : ℝ) - s)) * (W s.toNNReal ω₀ - W 0 ω₀)) := by
    have heq : (fun ω₀ ↦ ∫ s in (0 : ℝ)..(t : ℝ), K s.toNNReal ω₀) =
        fun ω₀ ↦ ∫ s in (0 : ℝ)..(t : ℝ),
          Real.exp (-γ * ((t : ℝ) - s)) * (W s.toNNReal ω₀ - W 0 ω₀) :=
      funext fun ω₀ ↦ intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le t.coe_nonneg] at hs
        simp [K, Real.coe_toNNReal s hs.1]
    exact heq ▸ hK_prog.stronglyAdapted_timeIntegral t
  change StronglyMeasurable[ℱ t] (fun ω₀ ↦ ornsteinUhlenbeckPathwise γ μ σ x₀ W t ω₀)
  simp_rw [ornsteinUhlenbeckPathwise_apply]
  exact (stronglyMeasurable_const.add
    (stronglyMeasurable_const.mul ((hW t).sub (hW.stronglyMeasurable_le zero_le)))).sub
    (stronglyMeasurable_const.mul h_conv)

end PathwiseLangevinSDE

end ProbabilityTheory
