module

public import Mathlib.Combinatorics.SimpleGraph.Star
public import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.FiniteGraph
public import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.SmallGraphs

import TauCeti.Combinatorics.DenseGraphLimits.GraphonSpace.Convergence
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.MeasureTheory.Integral.Prod.Lp
import TauCeti.MeasureTheory.Integral.Prod.MulLog
import TauCeti.MeasureTheory.Integral.Prod.Support
import TauCeti.MeasureTheory.Integral.Prod.Swap
import TauCeti.MeasureTheory.Integral.Prod.WeightedSeries
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic

/-!
# Degree Profiles, Regular Graphons, and Chung–Graham–Wilson Quasirandomness

Forcing two subgraph homomorphism densities in a graphon `W` on `(Ω, μ)` — `t(K₂, W) = p` and
`t(C₄, W) = p ^ 4` — forces `W` to agree with the constant Erdős–Rényi graphon `W_p` in cut norm,
in cut distance across arbitrary probability carriers, and `(μ.prod μ)`-almost everywhere, forcing
`t(F, W) = p ^ e(F)` for every finite simple graph `F` (Thomason, 1987; Chung–Graham–Wilson, 1989;
Lovász–Szegedy, 2006).

## Main declarations

- `TauCeti.DenseGraphLimits.Graphon.degree`, `TauCeti.DenseGraphLimits.Graphon.IsRegularOf`,
  `TauCeti.DenseGraphLimits.Graphon.IsRegular`, `TauCeti.DenseGraphLimits.homDensity_starGraph`,
  `TauCeti.DenseGraphLimits.Graphon.isRegularOf_tfae`: degree profile, regularity, and star moments.
- `TauCeti.DenseGraphLimits.SymmKernel.compSq`, `TauCeti.DenseGraphLimits.boxNormFourPow`,
  `TauCeti.DenseGraphLimits.Graphon.codegree`,
  `TauCeti.DenseGraphLimits.homDensity_cycleGraph_four_sub_pow_four`,
  `TauCeti.DenseGraphLimits.cutNorm_pow_four_le_boxNormFourPow`,
  `TauCeti.DenseGraphLimits.boxNormFourPow_eq_zero_iff_cutNorm_eq_zero`: Hilbert–Schmidt square,
  box-`4` functional, co-degree kernel, `C₄` deficit identity, and cut-norm domination.
- `TauCeti.DenseGraphLimits.quasirandom_tfae`,
  `TauCeti.DenseGraphLimits.tendsto_cutDist_const_tfae`,
  `TauCeti.DenseGraphLimits.tendsto_cutDist_finiteGraphGraphon_const_tfae`: static and sequential
  Chung–Graham–Wilson equivalences across arbitrary carriers and for finite simple graphs.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology unitInterval

namespace TauCeti.DenseGraphLimits

/-! ### 1. Degree profiles and regular graphons -/

section DegreeAndRegularity
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
namespace Graphon

/-- The **degree profile** `d_W(x) = ∫ y, W(x, y) dμ(y)` of a graphon `W` on `(Ω, μ)`. -/
def degree (W : Graphon Ω μ) (x : Ω) : ℝ := ∫ y, W x y ∂μ

/-- Defining integral of `Graphon.degree`. -/
theorem degree_def (W : Graphon Ω μ) (x : Ω) : W.degree x = ∫ y, W x y ∂μ := by rfl

/-- Every one-variable slice `y ↦ W x y` of a graphon is integrable on `(Ω, μ)`. -/
theorem integrable_slice (W : Graphon Ω μ) (x : Ω) : Integrable (fun y ↦ W x y) μ :=
  (integrable_const (1 : ℝ)).mono' (W.measurable.comp measurable_prodMk_left).aestronglyMeasurable
    (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (W.nonneg x y)]; exact W.le_one x y)

/-- The degree profile of a graphon is nonnegative at every point. -/
theorem degree_nonneg (W : Graphon Ω μ) (x : Ω) : 0 ≤ W.degree x :=
  integral_nonneg fun y ↦ W.nonneg x y

/-- The degree profile of a graphon is at most `1` at every point. -/
theorem degree_le_one (W : Graphon Ω μ) (x : Ω) : W.degree x ≤ 1 := by
  simpa [degree_def] using
    integral_mono (W.integrable_slice x) (integrable_const (1 : ℝ)) fun y ↦ W.le_one x y

/-- The degree profile of a graphon takes values in `[0, 1]`. -/
theorem degree_mem_Icc (W : Graphon Ω μ) (x : Ω) : W.degree x ∈ Icc (0 : ℝ) 1 :=
  ⟨W.degree_nonneg x, W.degree_le_one x⟩

/-- The degree profile `Graphon.degree` is measurable on `Ω`. -/
theorem measurable_degree (W : Graphon Ω μ) : Measurable W.degree :=
  W.measurable.stronglyMeasurable.integral_prod_right'.measurable

/-- The degree profile of a graphon is integrable on `(Ω, μ)`. -/
theorem integrable_degree (W : Graphon Ω μ) : Integrable W.degree μ :=
  (integrable_edge_integrand W).integral_prod_left

/-- Every natural-number power of `W.degree` is integrable on `(Ω, μ)`. -/
theorem integrable_degree_pow (W : Graphon Ω μ) (k : ℕ) : Integrable (fun x ↦ W.degree x ^ k) μ :=
  (integrable_const (1 : ℝ)).mono' (W.measurable_degree.pow_const k).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (W.degree_nonneg x) k)]
      exact pow_le_one₀ (W.degree_nonneg x) (W.degree_le_one x))

/-- The squared degree profile `x ↦ W.degree x ^ 2` is integrable on `(Ω, μ)`. -/
theorem integrable_degree_sq (W : Graphon Ω μ) : Integrable (fun x ↦ W.degree x ^ 2) μ :=
  W.integrable_degree_pow 2

/-- If `U` is pointwise `1 - W`, then `U.degree x = 1 - W.degree x` at every point `x`. -/
theorem degree_of_eq_one_sub {U W : Graphon Ω μ} (h : ∀ x y, U x y = 1 - W x y) (x : Ω) :
    U.degree x = 1 - W.degree x := by
  rw [degree_def, degree_def, (funext (h x) : (fun y ↦ U x y) = fun y ↦ (1 : ℝ) - W x y),
    integral_sub (integrable_const 1) (W.integrable_slice x)]; simp

/-- Integrating the degree profile of `W` recovers its edge homomorphism density `t(K₂, W)`. -/
@[simp] theorem integral_degree (W : Graphon Ω μ) :
    ∫ x, W.degree x ∂μ = homDensity (⊤ : SimpleGraph (Fin 2)) W := by
  rw [homDensity_top_fin_two_eq_integral_integral]; rfl

/-- A graphon `W` on `(Ω, μ)` is **`p`-regular** if `W.degree x = p` for `μ`-almost every `x`. -/
def IsRegularOf (W : Graphon Ω μ) (p : ℝ) : Prop := ∀ᵐ x ∂μ, W.degree x = p

/-- Defining equation of `Graphon.IsRegularOf`. -/
theorem isRegularOf_def (W : Graphon Ω μ) (p : ℝ) :
    W.IsRegularOf p = (∀ᵐ x ∂μ, W.degree x = p) := by rfl

/-- A graphon `W` is `p`-regular iff `W.degree x = p` for `μ`-almost every `x`. -/
@[simp, grind =] theorem isRegularOf_iff (W : Graphon Ω μ) (p : ℝ) :
    W.IsRegularOf p ↔ ∀ᵐ x ∂μ, W.degree x = p := by rfl

/-- A graphon `W` on `(Ω, μ)` is **regular** if it is `p`-regular for some real constant `p`. -/
def IsRegular (W : Graphon Ω μ) : Prop := ∃ p : ℝ, W.IsRegularOf p

/-- Defining equation of `Graphon.IsRegular`. -/
theorem isRegular_def (W : Graphon Ω μ) : W.IsRegular = ∃ p : ℝ, W.IsRegularOf p := by rfl

/-- A graphon `W` is regular iff `∃ p, ∀ᵐ x ∂μ, W.degree x = p`. -/
@[simp, grind =] theorem isRegular_iff (W : Graphon Ω μ) :
    W.IsRegular ↔ ∃ p : ℝ, ∀ᵐ x ∂μ, W.degree x = p := by rfl

/-- Every `p`-regular graphon is regular. -/
theorem IsRegularOf.isRegular {W : Graphon Ω μ} {p : ℝ} (h : W.IsRegularOf p) : W.IsRegular :=
  ⟨p, h⟩

/-- Every `p`-regular graphon has edge density `t(K₂, W) = p`. -/
theorem IsRegularOf.homDensity_top_fin_two_eq {W : Graphon Ω μ} {p : ℝ} (h : W.IsRegularOf p) :
    homDensity (⊤ : SimpleGraph (Fin 2)) W = p := by
  rw [← W.integral_degree, integral_congr_ae h]; simp

/-- A graphon `W` is regular if and only if it is `t(K₂, W)`-regular. -/
theorem isRegular_iff_isRegularOf_homDensity_top_fin_two (W : Graphon Ω μ) :
    W.IsRegular ↔ W.IsRegularOf (homDensity (⊤ : SimpleGraph (Fin 2)) W) :=
  ⟨fun ⟨_, hp⟩ ↦ hp.homDensity_top_fin_two_eq ▸ hp, fun h ↦ ⟨_, h⟩⟩

end Graphon
end DegreeAndRegularity

section DegreeConst
variable {Ω : Type*} [MeasurableSpace Ω]
namespace Graphon

/-- The constant graphon `Graphon.const μ p` has constant degree `p` at every point. -/
@[simp] theorem degree_const (μ : Measure Ω) [IsProbabilityMeasure μ] (p : I) (x : Ω) :
    (Graphon.const μ p).degree x = (p : ℝ) := by simp [degree_def]

/-- The constant graphon `Graphon.const μ p` is `p`-regular. -/
theorem isRegularOf_const (μ : Measure Ω) [IsProbabilityMeasure μ] (p : I) :
    (Graphon.const μ p).IsRegularOf (p : ℝ) := ae_of_all _ (degree_const μ p)

/-- The constant graphon `Graphon.const μ p` is regular. -/
theorem isRegular_const (μ : Measure Ω) [IsProbabilityMeasure μ] (p : I) :
    (Graphon.const μ p).IsRegular := ⟨p, isRegularOf_const μ p⟩

end Graphon
end DegreeConst

/-! ### 2. Star moments and degree-variance characterization of regularity -/

section StarMoments
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem edgeFinset_starGraph_zero (k : ℕ) :
    (SimpleGraph.starGraph (0 : Fin (k + 1))).edgeFinset =
      Finset.univ.image fun i : Fin k ↦ s((0 : Fin (k + 1)), i.succ) := by
  ext e; induction e using Sym2.ind with | _ a b =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.starGraph_adj,
      Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · rintro ⟨hab, rfl | rfl⟩
      · obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hab.symm; exact ⟨i, rfl⟩
      · obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hab; exact ⟨i, Sym2.eq_swap⟩
    · rcases Sym2.eq_iff.mp hi.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨(Fin.succ_ne_zero i).symm, Or.inl rfl⟩
      · exact ⟨Fin.succ_ne_zero i, Or.inr rfl⟩

/-- **Star homomorphism densities as degree moments:**
`t(K_{1, k}, W) = ∫ x, W.degree x ^ k ∂μ` for `SimpleGraph.starGraph (0 : Fin (k + 1))`. -/
theorem homDensity_starGraph (W : Graphon Ω μ) (k : ℕ) :
    homDensity (SimpleGraph.starGraph (0 : Fin (k + 1))) W = ∫ x, W.degree x ^ k ∂μ := by
  let F : (Fin (k + 1) → Ω) → ℝ := fun z ↦
    ∏ e ∈ (SimpleGraph.starGraph (0 : Fin (k + 1))).edgeFinset, edgeFactor W z e
  have hF_eq : ∀ z, F z = ∏ i : Fin k, W (z 0) (z i.succ) := fun z ↦ by
    dsimp only [F]; rw [edgeFinset_starGraph_zero, Finset.prod_image]
    · simp only [edgeFactor_mk]
    · intro i _ j _ hij; rcases Sym2.eq_iff.mp hij with ⟨_, h⟩ | ⟨h, _⟩
      · exact Fin.succ_injective _ h
      · exact absurd h.symm (Fin.succ_ne_zero j)
  have hF_bdd : ∀ z, |F z| ≤ 1 := fun z ↦ by
    rw [abs_of_nonneg (homDensity_integrand_nonneg _ W z)]; exact homDensity_integrand_le_one _ W z
  have hint : Integrable
      (fun p : Ω × (Fin k → Ω) ↦
        F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ Ω) 0).symm p))
      (μ.prod (Measure.pi fun _ : Fin k ↦ μ)) :=
    TauCeti.integrable_pi_succ (fun _ : Fin (k + 1) ↦ μ)
      ((integrable_const (1 : ℝ)).mono'
        (measurable_prod_edgeFactor _ fun _ ↦ W).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hF_bdd z))
  rw [homDensity_def]; change ∫ z, F z ∂(Measure.pi fun _ : Fin (k + 1) ↦ μ) = _
  rw [TauCeti.integral_pi_succ (fun _ : Fin (k + 1) ↦ μ), integral_prod _ hint]
  refine integral_congr_ae (ae_of_all _ fun x₀ ↦ ?_)
  simp only [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons, hF_eq,
    Fin.cons_zero, Fin.cons_succ]
  rw [integral_fintype_prod_eq_pow (fun t : Ω ↦ W x₀ t), Fintype.card_fin, Graphon.degree_def]

/-- The `0`-star on one vertex has homomorphism density `1` in every graphon. -/
@[simp] theorem homDensity_starGraph_zero (W : Graphon Ω μ) :
    homDensity (SimpleGraph.starGraph (0 : Fin 1)) W = 1 := by simpa using homDensity_starGraph W 0

/-- The `1`-star on two vertices has the same homomorphism density as `K₂`. -/
theorem homDensity_starGraph_one (W : Graphon Ω μ) :
    homDensity (SimpleGraph.starGraph (0 : Fin 2)) W = homDensity (⊤ : SimpleGraph (Fin 2)) W := by
  simpa using homDensity_starGraph W 1

/-- The `2`-star (cherry `K_{1, 2}`) homomorphism density equals the second degree moment. -/
theorem homDensity_starGraph_two (W : Graphon Ω μ) :
    homDensity (SimpleGraph.starGraph (0 : Fin 3)) W = ∫ x, W.degree x ^ 2 ∂μ :=
  homDensity_starGraph W 2

private theorem integrable_degree_sub_sq (W : Graphon Ω μ) (c : ℝ) :
    Integrable (fun x ↦ (W.degree x - c) ^ 2) μ := by
  have hsub : (fun x ↦ (W.degree x - c) ^ 2) =
      fun x ↦ W.degree x ^ 2 - 2 * c * W.degree x + c ^ 2 := by funext x; ring
  exact hsub ▸ (W.integrable_degree_sq.sub (W.integrable_degree.const_mul (2 * c))).add
    (integrable_const (c ^ 2))

/-- Quadratic expansion of `∫ (d_W(x) - c)^2 dμ(x)` for any `c : ℝ`. -/
theorem integral_degree_sub_sq (W : Graphon Ω μ) (c : ℝ) :
    ∫ x, (W.degree x - c) ^ 2 ∂μ =
      (∫ x, W.degree x ^ 2 ∂μ) - 2 * c * homDensity (⊤ : SimpleGraph (Fin 2)) W + c ^ 2 := by
  have h1 : Integrable (fun x ↦ W.degree x ^ 2 - 2 * c * W.degree x) μ :=
    W.integrable_degree_sq.sub (W.integrable_degree.const_mul (2 * c))
  have hsub : (fun x ↦ (W.degree x - c) ^ 2) =
      fun x ↦ (W.degree x ^ 2 - 2 * c * W.degree x) + c ^ 2 := by funext x; ring
  rw [hsub, integral_add h1 (integrable_const (c ^ 2)),
    integral_sub W.integrable_degree_sq (W.integrable_degree.const_mul (2 * c)),
    integral_const_mul, W.integral_degree]; simp

/-- **Degree-variance identity:** `∫ (d_W - t(K₂, W))^2 = t(K_{1, 2}, W) - t(K₂, W) ^ 2`. -/
theorem integral_degree_sub_homDensity_sq (W : Graphon Ω μ) :
    ∫ x, (W.degree x - homDensity (⊤ : SimpleGraph (Fin 2)) W) ^ 2 ∂μ =
      homDensity (SimpleGraph.starGraph (0 : Fin 3)) W -
        homDensity (⊤ : SimpleGraph (Fin 2)) W ^ 2 := by
  rw [integral_degree_sub_sq, ← homDensity_starGraph_two]; ring

/-- Cauchy–Schwarz lower bound for the cherry density: `t(K₂, W) ^ 2 ≤ t(K_{1, 2}, W)`. -/
theorem sq_homDensity_top_fin_two_le_homDensity_starGraph_two (W : Graphon Ω μ) :
    homDensity (⊤ : SimpleGraph (Fin 2)) W ^ 2 ≤
      homDensity (SimpleGraph.starGraph (0 : Fin 3)) W := by
  have h0 : 0 ≤ ∫ x, (W.degree x - homDensity (⊤ : SimpleGraph (Fin 2)) W) ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  linarith [integral_degree_sub_homDensity_sq W]

/-- A graphon `W` is `p`-regular if and only if `∫ x, (W.degree x - p) ^ 2 ∂μ = 0`. -/
theorem Graphon.isRegularOf_iff_integral_degree_sub_sq_eq_zero (W : Graphon Ω μ) (p : ℝ) :
    W.IsRegularOf p ↔ ∫ x, (W.degree x - p) ^ 2 ∂μ = 0 := by
  rw [integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) (integrable_degree_sub_sq W p),
    Graphon.isRegularOf_iff]
  exact ⟨fun h ↦ h.mono fun x hx ↦ by simp [hx],
    fun h ↦ h.mono fun _ hx ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hx)⟩

/-- A graphon `W` is `p`-regular if and only if `t(K₂, W) = p` and `t(K_{1, 2}, W) = p ^ 2`. -/
theorem Graphon.isRegularOf_iff_homDensity_eq (W : Graphon Ω μ) (p : ℝ) :
    W.IsRegularOf p ↔ homDensity (⊤ : SimpleGraph (Fin 2)) W = p ∧
      homDensity (SimpleGraph.starGraph (0 : Fin 3)) W = p ^ 2 := by
  refine ⟨fun h ↦ ⟨h.homDensity_top_fin_two_eq, ?_⟩, fun ⟨he, hs⟩ ↦ ?_⟩
  · have h2 : ∀ᵐ x ∂μ, W.degree x ^ 2 = p ^ 2 := h.mono fun x hx ↦ by rw [hx]
    rw [homDensity_starGraph_two, integral_congr_ae h2]; simp
  · rw [W.isRegularOf_iff_integral_degree_sub_sq_eq_zero, integral_degree_sub_sq,
      ← homDensity_starGraph_two, he, hs]; ring

/-- **Three-way `$L^2$` characterization of `p`-regularity.** -/
theorem Graphon.isRegularOf_tfae (W : Graphon Ω μ) (p : ℝ) :
    List.TFAE [W.IsRegularOf p, ∫ x, (W.degree x - p) ^ 2 ∂μ = 0,
      homDensity (⊤ : SimpleGraph (Fin 2)) W = p ∧
        homDensity (SimpleGraph.starGraph (0 : Fin 3)) W = p ^ 2] := by
  tfae_have 1 ↔ 2 := W.isRegularOf_iff_integral_degree_sub_sq_eq_zero p
  tfae_have 1 ↔ 3 := W.isRegularOf_iff_homDensity_eq p
  tfae_finish

end StarMoments

/-! ### 3. Hilbert–Schmidt composition, box-`4` functional, and four-cycle deficit -/

section KernelBoxNormFour
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
namespace SymmKernel

/-- **Hilbert–Schmidt composition** `(K ∘ K)(x, z) = ∫ y, K x y * K y z ∂μ`. -/
def compSq (K : SymmKernel Ω μ) (x z : Ω) : ℝ := ∫ y, K x y * K y z ∂μ

/-- Defining integral of `SymmKernel.compSq`. -/
theorem compSq_def (K : SymmKernel Ω μ) (x z : Ω) : K.compSq μ x z = ∫ y, K x y * K y z ∂μ := by rfl

/-- The Hilbert–Schmidt square `K ∘ K` of a symmetric kernel is symmetric. -/
theorem compSq_comm (K : SymmKernel Ω μ) (x z : Ω) : K.compSq μ x z = K.compSq μ z x := by
  rw [compSq_def, compSq_def]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [K.symm x y, K.symm y z, mul_comm])

/-- The Hilbert–Schmidt square of the zero kernel vanishes. -/
@[simp] theorem compSq_zero (x z : Ω) :
    (0 : SymmKernel Ω μ).compSq μ x z = 0 := by simp [compSq_def]

/-- The Hilbert–Schmidt square is invariant under negation. -/
@[simp] theorem compSq_neg (K : SymmKernel Ω μ) (x z : Ω) :
    (-K).compSq μ x z = K.compSq μ x z := by simp [compSq_def]

/-- Scaling a symmetric kernel by `c` scales its Hilbert–Schmidt square by `c ^ 2`. -/
@[simp] theorem compSq_smul (c : ℝ) (K : SymmKernel Ω μ) (x z : Ω) :
    (c • K).compSq μ x z = c ^ 2 * K.compSq μ x z := by
  rw [compSq_def, compSq_def, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by
    simp only [coe_smul, Pi.smul_apply, smul_eq_mul]; ring)

/-- Joint measurability of `K.compSq μ` on `Ω × Ω` for any `SFinite` measure `μ`. -/
theorem measurable_compSq [SFinite μ] (K : SymmKernel Ω μ) :
    Measurable (Function.uncurry (K.compSq μ)) :=
  ((K.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
    (K.measurable.comp (measurable_snd.prodMk
      (measurable_snd.comp measurable_fst)))).stronglyMeasurable.integral_prod_right'.measurable

private theorem abs_mul_le_max_sq {K : SymmKernel Ω μ} {C : ℝ} (hC : ∀ x y, |K x y| ≤ C)
    (x y z : Ω) : |K x y * K y z| ≤ max C 0 ^ 2 := by
  rw [abs_mul, sq]
  exact mul_le_mul ((hC x y).trans (le_max_left C 0)) ((hC y z).trans (le_max_left C 0))
    (abs_nonneg _) (le_max_right C 0)

private theorem integrable_compSq_triple [IsFiniteMeasure μ] (K : SymmKernel Ω μ) :
    Integrable (fun q : (Ω × Ω) × Ω ↦ K q.1.1 q.2 * K q.2 q.1.2) ((μ.prod μ).prod μ) := by
  obtain ⟨C, hC⟩ := K.exists_bound
  exact (integrable_const (max C 0 ^ 2)).mono'
    (((K.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (K.measurable.comp (measurable_snd.prodMk
        (measurable_snd.comp measurable_fst)))).aestronglyMeasurable)
    (ae_of_all _ fun q ↦ (Real.norm_eq_abs _).trans_le (abs_mul_le_max_sq μ hC q.1.1 q.2 q.1.2))

/-- Integrability of each product slice `y ↦ K x y * K y z` for finite `μ`. -/
theorem integrable_compSq_slice [IsFiniteMeasure μ] (K : SymmKernel Ω μ) (x z : Ω) :
    Integrable (fun y ↦ K x y * K y z) μ := by
  obtain ⟨C, hC⟩ := K.exists_bound
  exact (integrable_const (max C 0 ^ 2)).mono'
    (((K.measurable.comp (measurable_const.prodMk measurable_id)).mul
      (K.measurable.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable)
    (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le (abs_mul_le_max_sq μ hC x y z))

private theorem exists_bound_compSq [IsFiniteMeasure μ] (K : SymmKernel Ω μ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x z, |K.compSq μ x z| ≤ M := by
  obtain ⟨C, hC⟩ := K.exists_bound
  refine ⟨max C 0 ^ 2 * μ.real univ, mul_nonneg (sq_nonneg _) measureReal_nonneg, fun x z ↦ ?_⟩
  rw [compSq_def]
  exact abs_integral_le_integral_abs.trans ((integral_mono (K.integrable_compSq_slice μ x z).abs
    (integrable_const (max C 0 ^ 2)) fun y ↦ abs_mul_le_max_sq μ hC x y z).trans_eq
      (by simp [mul_comm]))

/-- The Hilbert–Schmidt square `K.compSq μ` is integrable on `μ.prod μ` for finite `μ`. -/
theorem integrable_compSq [IsFiniteMeasure μ] (K : SymmKernel Ω μ) :
    Integrable (fun p : Ω × Ω ↦ K.compSq μ p.1 p.2) (μ.prod μ) :=
  (K.integrable_compSq_triple μ).integral_prod_left

/-- Square-integrability of `K.compSq μ` on `μ.prod μ` for finite `μ`. -/
theorem integrable_compSq_sq [IsFiniteMeasure μ] (K : SymmKernel Ω μ) :
    Integrable (fun p : Ω × Ω ↦ K.compSq μ p.1 p.2 ^ 2) (μ.prod μ) := by
  obtain ⟨M, _, hM⟩ := K.exists_bound_compSq μ
  refine (integrable_const (M ^ 2)).mono'
    ((K.measurable_compSq μ).pow_const 2).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hM p.1 p.2) 2

end SymmKernel

/-- The **box-`4` functional** `‖K‖_{□₄}^4 = ∫ (K ∘ K)(x, z)^2 d(μ ⊗ μ)(x, z)`. -/
def boxNormFourPow (K : SymmKernel Ω μ) : ℝ := ∫ p : Ω × Ω, K.compSq μ p.1 p.2 ^ 2 ∂(μ.prod μ)

/-- Defining integral of `boxNormFourPow`. -/
theorem boxNormFourPow_def (K : SymmKernel Ω μ) :
    boxNormFourPow μ K = ∫ p : Ω × Ω, K.compSq μ p.1 p.2 ^ 2 ∂(μ.prod μ) := by rfl

/-- The box-`4` functional is nonnegative. -/
theorem boxNormFourPow_nonneg (K : SymmKernel Ω μ) : 0 ≤ boxNormFourPow μ K :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- The box-`4` functional of the zero kernel vanishes. -/
@[simp] theorem boxNormFourPow_zero : boxNormFourPow μ (0 : SymmKernel Ω μ) = 0 := by
  simp [boxNormFourPow_def]

/-- The box-`4` functional is invariant under negation. -/
@[simp] theorem boxNormFourPow_neg (K : SymmKernel Ω μ) :
    boxNormFourPow μ (-K) = boxNormFourPow μ K := by simp [boxNormFourPow_def]

/-- Scaling a symmetric kernel by `c` scales `boxNormFourPow` by `c ^ 4`. -/
@[simp] theorem boxNormFourPow_smul (c : ℝ) (K : SymmKernel Ω μ) :
    boxNormFourPow μ (c • K) = c ^ 4 * boxNormFourPow μ K := by
  rw [boxNormFourPow_def, boxNormFourPow_def, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun p ↦ by dsimp only; rw [SymmKernel.compSq_smul]; ring)

end KernelBoxNormFour

section CodegreeConst
variable {Ω : Type*} [MeasurableSpace Ω]
namespace Graphon

/-- The **co-degree kernel** `S_W(x, z) = ∫ y, W x y * W y z ∂μ` of a graphon `W` on `(Ω, μ)`. -/
def codegree {μ : Measure Ω} [IsProbabilityMeasure μ] (W : Graphon Ω μ) (x z : Ω) : ℝ :=
  W.toSymmKernel.compSq μ x z

/-- The co-degree kernel of `Graphon.const μ p` is constantly `p ^ 2`. -/
@[simp] theorem codegree_const (μ : Measure Ω) [IsProbabilityMeasure μ] (p : I) (x z : Ω) :
    (Graphon.const μ p).codegree x z = (p : ℝ) ^ 2 := by simp [codegree, SymmKernel.compSq_def, sq]

end Graphon
end CodegreeConst

section FourCycleDeficit
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
namespace Graphon

/-- Defining equation of `Graphon.codegree` in terms of `SymmKernel.compSq`. -/
theorem codegree_def (W : Graphon Ω μ) (x z : Ω) :
    W.codegree x z = W.toSymmKernel.compSq μ x z := by rfl

/-- Explicit integral formula for `Graphon.codegree`. -/
theorem codegree_eq_integral (W : Graphon Ω μ) (x z : Ω) :
    W.codegree x z = ∫ y, W x y * W y z ∂μ := by rfl

/-- Symmetry of the co-degree kernel `W.codegree`. -/
theorem codegree_comm (W : Graphon Ω μ) (x z : Ω) : W.codegree x z = W.codegree z x :=
  W.toSymmKernel.compSq_comm μ x z

/-- Nonnegativity of `W.codegree`. -/
theorem codegree_nonneg (W : Graphon Ω μ) (x z : Ω) : 0 ≤ W.codegree x z :=
  integral_nonneg fun y ↦ mul_nonneg (W.nonneg x y) (W.nonneg y z)

/-- Pointwise upper bound `W.codegree x z ≤ 1`. -/
theorem codegree_le_one (W : Graphon Ω μ) (x z : Ω) : W.codegree x z ≤ 1 := by
  have hle : ∀ y, W x y * W y z ≤ 1 := fun y ↦ by
    simpa only [one_mul] using mul_le_mul (W.le_one x y) (W.le_one y z) (W.nonneg y z) zero_le_one
  simpa [codegree_eq_integral] using
    integral_mono (W.toSymmKernel.integrable_compSq_slice μ x z) (integrable_const (1 : ℝ)) hle

/-- Joint measurability of `W.codegree` on `Ω × Ω`. -/
theorem measurable_codegree (W : Graphon Ω μ) : Measurable (Function.uncurry W.codegree) :=
  W.toSymmKernel.measurable_compSq μ

/-- Integrability of `W.codegree` on `μ.prod μ`. -/
theorem integrable_codegree (W : Graphon Ω μ) :
    Integrable (fun p : Ω × Ω ↦ W.codegree p.1 p.2) (μ.prod μ) :=
  W.toSymmKernel.integrable_compSq μ

/-- Square-integrability of `W.codegree` on `μ.prod μ`. -/
theorem integrable_codegree_sq (W : Graphon Ω μ) :
    Integrable (fun p : Ω × Ω ↦ W.codegree p.1 p.2 ^ 2) (μ.prod μ) :=
  W.toSymmKernel.integrable_compSq_sq μ

end Graphon

/-- The four-cycle density `t(C₄, W)` equals `∫ (W.codegree)^2 d(μ ⊗ μ)`. -/
theorem homDensity_cycleGraph_four_eq_integral_codegree_sq (W : Graphon Ω μ) :
    homDensity (SimpleGraph.cycleGraph 4) W =
      ∫ p : Ω × Ω, W.codegree p.1 p.2 ^ 2 ∂(μ.prod μ) := by
  calc homDensity (SimpleGraph.cycleGraph 4) W
      = ∫ q : Ω × Ω, ∫ r : Ω × Ω,
          (W q.1 r.1 * W r.1 q.2) * (W q.2 r.2 * W r.2 q.1) ∂(μ.prod μ) ∂(μ.prod μ) := by
        rw [homDensity_cycleGraph_four]
        simpa only [mul_assoc] using integral_prod _ (integrable_cycleGraph_four W)
    _ = ∫ q : Ω × Ω, (∫ y, W q.1 y * W y q.2 ∂μ) * (∫ y, W q.2 y * W y q.1 ∂μ) ∂(μ.prod μ) :=
        integral_congr_ae (ae_of_all _ fun q ↦
          integral_prod_mul (fun y : Ω ↦ W q.1 y * W y q.2) (fun y : Ω ↦ W q.2 y * W y q.1))
    _ = ∫ q : Ω × Ω, W.codegree q.1 q.2 ^ 2 ∂(μ.prod μ) :=
        integral_congr_ae (ae_of_all _ fun q ↦ by
          change W.codegree q.1 q.2 * W.codegree q.2 q.1 = W.codegree q.1 q.2 ^ 2
          rw [W.codegree_comm q.2 q.1, sq])

/-- The four-cycle homomorphism density `t(C₄, W)` equals the box-`4` functional of `W`. -/
theorem homDensity_cycleGraph_four_eq_boxNormFourPow (W : Graphon Ω μ) :
    homDensity (SimpleGraph.cycleGraph 4) W = boxNormFourPow μ W.toSymmKernel := by
  rw [homDensity_cycleGraph_four_eq_integral_codegree_sq, boxNormFourPow_def]; rfl

/-- Integrating `W.codegree` over `μ.prod μ` recovers the second moment of `W.degree`. -/
theorem integral_codegree_eq_integral_degree_sq (W : Graphon Ω μ) :
    ∫ p : Ω × Ω, W.codegree p.1 p.2 ∂(μ.prod μ) = ∫ x, W.degree x ^ 2 ∂μ := by
  have htriple : Integrable (fun q : (Ω × Ω) × Ω ↦ W q.1.1 q.2 * W q.2 q.1.2)
      ((μ.prod μ).prod μ) := W.toSymmKernel.integrable_compSq_triple μ
  change ∫ p : Ω × Ω, (∫ y, W p.1 y * W y p.2 ∂μ) ∂(μ.prod μ) = _
  rw [← integral_prod _ htriple, integral_prod_symm _ htriple]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only; rw [integral_prod_mul (fun x : Ω ↦ W x y) (fun z : Ω ↦ W y z)]
  rw [integral_congr_ae (ae_of_all _ fun x ↦ W.symm x y), ← Graphon.degree_def, sq]

/-- Integrating `W.codegree` over `μ.prod μ` equals the cherry density `t(K_{1, 2}, W)`. -/
theorem integral_codegree_eq_homDensity_starGraph_two (W : Graphon Ω μ) :
    ∫ p : Ω × Ω, W.codegree p.1 p.2 ∂(μ.prod μ) =
      homDensity (SimpleGraph.starGraph (0 : Fin 3)) W := by
  rw [integral_codegree_eq_integral_degree_sq, homDensity_starGraph_two]

private theorem integral_codegree_sub_sq (W : Graphon Ω μ) (c : ℝ) :
    ∫ p : Ω × Ω, (W.codegree p.1 p.2 - c) ^ 2 ∂(μ.prod μ) =
      homDensity (SimpleGraph.cycleGraph 4) W -
        2 * c * homDensity (SimpleGraph.starGraph (0 : Fin 3)) W + c ^ 2 := by
  have h1 : Integrable (fun p : Ω × Ω ↦ W.codegree p.1 p.2 ^ 2 - 2 * c * W.codegree p.1 p.2)
      (μ.prod μ) := W.integrable_codegree_sq.sub (W.integrable_codegree.const_mul (2 * c))
  have hsub : (fun p : Ω × Ω ↦ (W.codegree p.1 p.2 - c) ^ 2) =
      fun p : Ω × Ω ↦ (W.codegree p.1 p.2 ^ 2 - 2 * c * W.codegree p.1 p.2) + c ^ 2 := by
    funext p; ring
  rw [hsub, integral_add h1 (integrable_const (c ^ 2)),
    integral_sub W.integrable_codegree_sq (W.integrable_codegree.const_mul (2 * c)),
    integral_const_mul, ← homDensity_cycleGraph_four_eq_integral_codegree_sq,
    integral_codegree_eq_homDensity_starGraph_two]; simp

/-- **Unconditional four-cycle deficit decomposition.** -/
theorem homDensity_cycleGraph_four_sub_pow_four (W : Graphon Ω μ) :
    homDensity (SimpleGraph.cycleGraph 4) W - homDensity (⊤ : SimpleGraph (Fin 2)) W ^ 4 =
      (∫ p : Ω × Ω,
        (W.codegree p.1 p.2 - homDensity (SimpleGraph.starGraph (0 : Fin 3)) W) ^ 2 ∂(μ.prod μ)) +
      (homDensity (SimpleGraph.starGraph (0 : Fin 3)) W +
        homDensity (⊤ : SimpleGraph (Fin 2)) W ^ 2) *
        ∫ x, (W.degree x - homDensity (⊤ : SimpleGraph (Fin 2)) W) ^ 2 ∂μ := by
  rw [integral_codegree_sub_sq, integral_degree_sub_homDensity_sq]; ring

/-- Pointwise expansion of the Hilbert–Schmidt square `(K ∘ K)(x, z)` of `K = W - W_p`. -/
theorem compSq_sub_const (W : Graphon Ω μ) (p : I) (x z : Ω) :
    (W.toSymmKernel - (Graphon.const μ p).toSymmKernel).compSq μ x z =
      W.codegree x z - (p : ℝ) * W.degree x - (p : ℝ) * W.degree z + (p : ℝ) ^ 2 := by
  rw [SymmKernel.compSq_def]
  have hpt : (fun y ↦
      (W.toSymmKernel - (Graphon.const μ p).toSymmKernel) x y *
        (W.toSymmKernel - (Graphon.const μ p).toSymmKernel) y z) =
      fun y ↦ ((W x y * W y z - (p : ℝ) * W x y) - (p : ℝ) * W z y) + (p : ℝ) ^ 2 := by
    funext y
    simp only [SymmKernel.coe_sub, Pi.sub_apply, Graphon.coe_toSymmKernel, Graphon.const_apply]
    rw [W.symm y z]; ring
  have h1 : Integrable (fun y ↦ W x y * W y z) μ := W.toSymmKernel.integrable_compSq_slice μ x z
  have h2 : Integrable (fun y ↦ (p : ℝ) * W x y) μ := (W.integrable_slice x).const_mul (p : ℝ)
  have h3 : Integrable (fun y ↦ (p : ℝ) * W z y) μ := (W.integrable_slice z).const_mul (p : ℝ)
  have h12 : Integrable (fun y ↦ W x y * W y z - (p : ℝ) * W x y) μ := h1.sub h2
  have h123 : Integrable (fun y ↦ (W x y * W y z - (p : ℝ) * W x y) - (p : ℝ) * W z y) μ :=
    h12.sub h3
  rw [hpt, integral_add h123 (integrable_const ((p : ℝ) ^ 2)), integral_sub h12 h3,
    integral_sub h1 h2, integral_const_mul, integral_const_mul]
  simp [Graphon.codegree_eq_integral, Graphon.degree_def]

/-- For `p`-regular `W`, `(W - W_p) ∘ (W - W_p)` agrees a.e. with `W.codegree - p ^ 2`. -/
theorem Graphon.IsRegularOf.compSq_sub_const_ae_eq {W : Graphon Ω μ} {p : I}
    (hreg : W.IsRegularOf (p : ℝ)) :
    ∀ᵐ q : Ω × Ω ∂(μ.prod μ),
      (W.toSymmKernel - (Graphon.const μ p).toSymmKernel).compSq μ q.1 q.2 =
        W.codegree q.1 q.2 - (p : ℝ) ^ 2 := by
  filter_upwards [TauCeti.ae_of_ae_fst hreg, TauCeti.ae_of_ae_snd hreg] with q hq1 hq2
  rw [compSq_sub_const, hq1, hq2]; ring

/-- **Centered box-`4` identity for `p`-regular graphons:** `‖W - W_p‖_{□₄}^4 = t(C₄, W) - p^4`. -/
theorem Graphon.IsRegularOf.boxNormFourPow_sub_const {W : Graphon Ω μ} (p : I)
    (hreg : W.IsRegularOf (p : ℝ)) :
    boxNormFourPow μ (W.toSymmKernel - (Graphon.const μ p).toSymmKernel) =
      homDensity (SimpleGraph.cycleGraph 4) W - (p : ℝ) ^ 4 := by
  have hs2 := ((W.isRegularOf_iff_homDensity_eq (p : ℝ)).mp hreg).2
  have hae : ∀ᵐ q : Ω × Ω ∂(μ.prod μ),
      (W.toSymmKernel - (Graphon.const μ p).toSymmKernel).compSq μ q.1 q.2 ^ 2 =
        (W.codegree q.1 q.2 - (p : ℝ) ^ 2) ^ 2 :=
    hreg.compSq_sub_const_ae_eq.mono fun q hq ↦ by rw [hq]
  rw [boxNormFourPow_def, integral_congr_ae hae, integral_codegree_sub_sq, hs2]; ring

/-- If `t(K₂, W) = p` and `t(C₄, W) = p ^ 4`, then `W` is `p`-regular and `‖W - W_p‖_{□₄}^4 = 0`. -/
theorem isRegularOf_and_boxNormFourPow_eq_zero_of_homDensity_eq (W : Graphon Ω μ) (p : I)
    (he : homDensity (⊤ : SimpleGraph (Fin 2)) W = (p : ℝ))
    (hc4 : homDensity (SimpleGraph.cycleGraph 4) W = (p : ℝ) ^ 4) :
    W.IsRegularOf (p : ℝ) ∧
      boxNormFourPow μ (W.toSymmKernel - (Graphon.const μ p).toSymmKernel) = 0 := by
  have hreg : W.IsRegularOf (p : ℝ) := by
    by_cases hp0 : (p : ℝ) = 0
    · rw [Graphon.isRegularOf_iff, hp0]
      exact (integral_eq_zero_iff_of_nonneg W.degree_nonneg W.integrable_degree).mp
        (by rw [W.integral_degree, he, hp0])
    · have hdef := homDensity_cycleGraph_four_sub_pow_four W; rw [he, hc4, sub_self] at hdef
      have hv1 : 0 ≤ ∫ q : Ω × Ω,
          (W.codegree q.1 q.2 - homDensity (SimpleGraph.starGraph (0 : Fin 3)) W) ^ 2
            ∂(μ.prod μ) := integral_nonneg fun _ ↦ sq_nonneg _
      have hv2 : 0 ≤ ∫ x, (W.degree x - (p : ℝ)) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      have hs2 := homDensity_nonneg (SimpleGraph.starGraph (0 : Fin 3)) W
      have hp2 := sq_pos_of_ne_zero hp0
      exact (W.isRegularOf_iff_integral_degree_sub_sq_eq_zero (p : ℝ)).mpr (by nlinarith)
  exact ⟨hreg, by rw [hreg.boxNormFourPow_sub_const p, hc4, sub_self]⟩

end FourCycleDeficit

/-! ### 4. Cut-norm domination by the box-`4` functional -/

section CutNormEqZero
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- On any finite measure space, `cutNorm μ K = 0` iff `K = 0` `(μ.prod μ)`-almost everywhere. -/
theorem cutNorm_eq_zero_iff (K : SymmKernel Ω μ) :
    cutNorm μ K = 0 ↔ ∀ᵐ q ∂(μ.prod μ), K q.1 q.2 = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hae ↦ by rw [cutNorm_congr_ae (L := 0) hae, cutNorm_zero]⟩
  have hrect : ∀ S, MeasurableSet S → ∀ T, MeasurableSet T →
      ∫ q in S ×ˢ T, K q.1 q.2 ∂(μ.prod μ) = 0 := fun S _ T _ ↦ by
    rw [← SymmKernel.rectIntegral_def]
    exact abs_nonpos_iff.mp ((abs_rectIntegral_le_cutNorm μ K S T).trans_eq h0)
  have hall := TauCeti.setIntegral_eq_zero_of_forall_prod K.integrable_uncurry hrect
  exact K.integrable_uncurry.ae_eq_zero_of_forall_setIntegral_eq_zero fun u hu _ ↦ hall u hu

end CutNormEqZero

section BoxNormDomination
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem cs_prob {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {f g : α → ℝ} (hf : Integrable (fun x ↦ f x ^ 2) ν) (hg : Integrable g ν)
    (hle : ∀ x, f x ^ 2 ≤ g x) : (∫ x, f x ∂ν) ^ 2 ≤ ∫ x, g x ∂ν := by
  have hcs : (∫ x, f x ∂ν) ^ 2 ≤ ∫ x, f x ^ 2 ∂ν := by
    simpa [measureReal_def, IsProbabilityMeasure.measure_univ] using
      TauCeti.sq_setIntegral_le_measureReal_mul_setIntegral_sq
        f univ (measure_ne_top ν univ) hf.integrableOn
  exact hcs.trans (integral_mono hf hg hle)

/-- **Test-integral domination:** `K.testIntegral μ u v ^ 4 ≤ boxNormFourPow μ K`. -/
theorem testIntegral_pow_four_le_boxNormFourPow (K : SymmKernel Ω μ) {u v : Ω → ℝ}
    (hu : Measurable u) (hv : Measurable v)
    (hu1 : ∀ x, u x ∈ Icc (-1 : ℝ) 1) (hv1 : ∀ y, v y ∈ Icc (-1 : ℝ) 1) :
    K.testIntegral μ u v ^ 4 ≤ boxNormFourPow μ K := by
  obtain ⟨C, hC⟩ := K.exists_bound; set B := max C 0
  have hKB : ∀ x y, |v y * K x y| ≤ B := fun x y ↦ by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 (hv1 y))).trans
      ((hC x y).trans (le_max_left C 0))
  set g : Ω → ℝ := K.partialIntegral μ v
  have hg_meas : Measurable g := K.measurable_partialIntegral μ hv
  have hslice : ∀ x, Integrable (fun y ↦ v y * K x y) μ := fun x ↦
    (integrable_const B).mono'
      (hv.mul (K.measurable.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le (hKB x y))
  have hg_bdd : ∀ x, |g x| ≤ B := fun x ↦ by
    dsimp only [g]; rw [SymmKernel.partialIntegral_def]
    exact abs_integral_le_integral_abs.trans ((integral_mono (hslice x).abs
      (integrable_const B) (hKB x)).trans_eq (by simp))
  have hg_sq_int : Integrable (fun x ↦ g x ^ 2) μ :=
    (integrable_const (B ^ 2)).mono' (hg_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hg_bdd x) 2)
  have hug_le : ∀ x, (u x * g x) ^ 2 ≤ g x ^ 2 := fun x ↦ by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).2 (abs_le.2 (hu1 x)))
  have hug_int : Integrable (fun x ↦ (u x * g x) ^ 2) μ :=
    hg_sq_int.mono' ((hu.mul hg_meas).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le ((abs_of_nonneg (sq_nonneg _)).trans_le
        (hug_le x)))
  have hcs1 : K.testIntegral μ u v ^ 2 ≤ ∫ x, g x ^ 2 ∂μ := by
    rw [K.testIntegral_eq_integral_partialIntegral μ (K.integrable_testIntegrand μ hu hv hu1 hv1)]
    exact cs_prob hug_int hg_sq_int hug_le
  let H : Ω × (Ω × Ω) → ℝ := fun q ↦ (v q.2.1 * K q.1 q.2.1) * (v q.2.2 * K q.1 q.2.2)
  have hH_int : Integrable H (μ.prod (μ.prod μ)) :=
    (integrable_const (B ^ 2)).mono'
      (((hv.comp (measurable_fst.comp measurable_snd)).mul
        (K.measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))).mul
        ((hv.comp (measurable_snd.comp measurable_snd)).mul
          (K.measurable.comp (measurable_fst.prodMk
            (measurable_snd.comp measurable_snd))))).aestronglyMeasurable
      (ae_of_all _ fun q ↦ by
        rw [Real.norm_eq_abs, abs_mul, sq]
        exact mul_le_mul (hKB q.1 q.2.1) (hKB q.1 q.2.2) (abs_nonneg _) (le_max_right C 0))
  have hg_fubini : ∫ x, g x ^ 2 ∂μ =
      ∫ p : Ω × Ω, v p.1 * v p.2 * K.compSq μ p.1 p.2 ∂(μ.prod μ) := by
    have hgx : (fun x ↦ g x ^ 2) = fun x ↦ ∫ p : Ω × Ω, H (x, p) ∂(μ.prod μ) := by
      funext x; simp only [H, g, SymmKernel.partialIntegral_def, sq, ← integral_prod_mul]
    rw [hgx, ← integral_prod _ hH_int, integral_prod_symm _ hH_int]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only; rw [SymmKernel.compSq_def, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [H]; rw [K.symm x p.1]; ring)
  let F2 : Ω × Ω → ℝ := fun p ↦ v p.1 * v p.2 * K.compSq μ p.1 p.2
  have hF2_le : ∀ p : Ω × Ω, F2 p ^ 2 ≤ K.compSq μ p.1 p.2 ^ 2 := fun p ↦ by
    have hv_prod : (v p.1 * v p.2) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 (hv1 p.1))).trans (abs_le.2 (hv1 p.2))
    simpa only [F2, mul_pow] using mul_le_of_le_one_left (sq_nonneg _) hv_prod
  have hF2_int : Integrable (fun p : Ω × Ω ↦ F2 p ^ 2) (μ.prod μ) :=
    (K.integrable_compSq_sq μ).mono'
      ((((hv.comp measurable_fst).mul (hv.comp measurable_snd)).mul
        (K.measurable_compSq μ)).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hF2_le p)
  calc K.testIntegral μ u v ^ 4 = (K.testIntegral μ u v ^ 2) ^ 2 := by ring
    _ ≤ (∫ x, g x ^ 2 ∂μ) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
    _ ≤ boxNormFourPow μ K := by
      rw [hg_fubini, boxNormFourPow_def]; exact cs_prob hF2_int (K.integrable_compSq_sq μ) hF2_le

/-- **Signed cut-norm domination:** `cutNormSigned μ K ^ 4 ≤ boxNormFourPow μ K`. -/
theorem cutNormSigned_pow_four_le_boxNormFourPow (K : SymmKernel Ω μ) :
    cutNormSigned μ K ^ 4 ≤ boxNormFourPow μ K := by
  set M := boxNormFourPow μ K; set R := Real.sqrt (Real.sqrt M)
  have hR4 : R ^ 4 = M := by
    calc R ^ 4 = (R ^ 2) ^ 2 := by ring
      _ = Real.sqrt M ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg M)]
      _ = M := Real.sq_sqrt (boxNormFourPow_nonneg μ K)
  have hle : cutNormSigned μ K ≤ R := cutNormSigned_le μ fun u v hu hv hu1 hv1 ↦ by
    refine (pow_le_pow_iff_left₀ (abs_nonneg _) (Real.sqrt_nonneg _) (by decide : 4 ≠ 0)).mp ?_
    rw [Even.pow_abs (by decide : Even 4), hR4]
    exact testIntegral_pow_four_le_boxNormFourPow K hu hv hu1 hv1
  exact (pow_le_pow_left₀ (cutNormSigned_nonneg μ K) hle 4).trans_eq hR4

/-- **Cut-norm domination:** `cutNorm μ K ^ 4 ≤ boxNormFourPow μ K`. -/
theorem cutNorm_pow_four_le_boxNormFourPow (K : SymmKernel Ω μ) :
    cutNorm μ K ^ 4 ≤ boxNormFourPow μ K :=
  (pow_le_pow_left₀ (cutNorm_nonneg μ K) (cutNorm_le_cutNormSigned μ K) 4).trans
    (cutNormSigned_pow_four_le_boxNormFourPow K)

/-- `boxNormFourPow μ K = 0` if and only if `cutNorm μ K = 0`. -/
theorem boxNormFourPow_eq_zero_iff_cutNorm_eq_zero (K : SymmKernel Ω μ) :
    boxNormFourPow μ K = 0 ↔ cutNorm μ K = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have hle : cutNorm μ K ^ 4 ≤ 0 := (cutNorm_pow_four_le_boxNormFourPow K).trans_eq h0
    exact eq_zero_of_pow_eq_zero (le_antisymm hle (pow_nonneg (cutNorm_nonneg μ K) 4))
  · have hae_slice := Measure.ae_ae_of_ae_prod ((cutNorm_eq_zero_iff K).mp h0)
    have hcomp : ∀ᵐ q : Ω × Ω ∂(μ.prod μ), K.compSq μ q.1 q.2 ^ 2 = 0 := by
      filter_upwards [TauCeti.ae_of_ae_fst (ν := μ) hae_slice] with q hq
      have hq' : ∀ᵐ y ∂μ, K q.1 y * K y q.2 = 0 := hq.mono fun y hy ↦ by rw [hy, zero_mul]
      rw [SymmKernel.compSq_def, integral_congr_ae hq', integral_zero, sq, zero_mul]
    rw [boxNormFourPow_def, integral_congr_ae hcomp, integral_zero]

end BoxNormDomination

/-! ### 5. Chung–Graham–Wilson quasirandomness equivalence for graphons -/

section QuasirandomStatic
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Chung–Graham–Wilson quasirandomness equivalence for graphons.** -/
theorem quasirandom_tfae (W : Graphon Ω μ) (ν : Measure Ω') [IsProbabilityMeasure ν] (p : I) :
    List.TFAE [cutDist W (Graphon.const ν p) = 0,
      cutNorm μ (W.toSymmKernel - (Graphon.const μ p).toSymmKernel) = 0,
      boxNormFourPow μ (W.toSymmKernel - (Graphon.const μ p).toSymmKernel) = 0,
      ∀ (n : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
        homDensity F W = (p : ℝ) ^ F.edgeFinset.card,
      homDensity (⊤ : SimpleGraph (Fin 2)) W = (p : ℝ) ∧
        homDensity (SimpleGraph.cycleGraph 4) W = (p : ℝ) ^ 4] := by
  tfae_have 1 ↔ 2 := by rw [cutDist_const_right]
  tfae_have 2 ↔ 3 := (boxNormFourPow_eq_zero_iff_cutNorm_eq_zero _).symm
  tfae_have 2 → 4 := fun h0 n F _ ↦ by
    have hc := counting_lemma F W (Graphon.const μ p); rw [h0, mul_zero, homDensity_const] at hc
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hc)
  tfae_have 4 → 5 := fun hall ↦ by
    have hk2 : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide
    have hc4 : (SimpleGraph.cycleGraph 4).edgeFinset.card = 4 := by decide
    have h2 := hall 2 (⊤ : SimpleGraph (Fin 2)); have h4 := hall 4 (SimpleGraph.cycleGraph 4)
    rw [hk2, pow_one] at h2; rw [hc4] at h4; exact ⟨h2, h4⟩
  tfae_have 5 → 3 := fun ⟨he, hc4⟩ ↦
    (isRegularOf_and_boxNormFourPow_eq_zero_of_homDensity_eq W p he hc4).2
  tfae_finish

/-- Cut distance to `Graphon.const ν p` vanishes iff `t(K₂, W) = p` and `t(C₄, W) = p ^ 4`. -/
theorem cutDist_const_eq_zero_iff_homDensity_top_two_and_cycleGraph_four
    (W : Graphon Ω μ) (ν : Measure Ω') [IsProbabilityMeasure ν] (p : I) :
    cutDist W (Graphon.const ν p) = 0 ↔ homDensity (⊤ : SimpleGraph (Fin 2)) W = (p : ℝ) ∧
      homDensity (SimpleGraph.cycleGraph 4) W = (p : ℝ) ^ 4 :=
  (quasirandom_tfae W ν p).out 1 5

/-- Same-carrier cut norm of `W - W_p` vanishes iff `t(K₂, W) = p` and `t(C₄, W) = p ^ 4`. -/
theorem cutNorm_sub_const_eq_zero_iff_homDensity_top_two_and_cycleGraph_four (W : Graphon Ω μ)
    (p : I) : cutNorm μ (W.toSymmKernel - (Graphon.const μ p).toSymmKernel) = 0 ↔
      homDensity (⊤ : SimpleGraph (Fin 2)) W = (p : ℝ) ∧
        homDensity (SimpleGraph.cycleGraph 4) W = (p : ℝ) ^ 4 :=
  (quasirandom_tfae W μ p).out 2 5

/-- Every finite-graph homomorphism density equals `p ^ e(F)` iff `t(K₂, W) = p` and
`t(C₄, W) = p ^ 4`. -/
theorem forall_homDensity_eq_pow_iff_homDensity_top_two_and_cycleGraph_four (W : Graphon Ω μ)
    (p : I) : (∀ (n : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
        homDensity F W = (p : ℝ) ^ F.edgeFinset.card) ↔
      homDensity (⊤ : SimpleGraph (Fin 2)) W = (p : ℝ) ∧
        homDensity (SimpleGraph.cycleGraph 4) W = (p : ℝ) ^ 4 :=
  (quasirandom_tfae W μ p).out 4 5

/-- If `‖W - W_p‖_□ = 0`, then `W x y = p` for `(μ.prod μ)`-almost every `(x, y)`. -/
theorem ae_eq_const_of_cutNorm_sub_const_eq_zero {W : Graphon Ω μ} {p : I}
    (h : cutNorm μ (W.toSymmKernel - (Graphon.const μ p).toSymmKernel) = 0) :
    ∀ᵐ q ∂(μ.prod μ), W q.1 q.2 = (p : ℝ) := by
  filter_upwards [(cutNorm_eq_zero_iff _).mp h] with q hq
  simp only [SymmKernel.coe_sub, Pi.sub_apply, Graphon.coe_toSymmKernel, Graphon.const_apply] at hq
  exact sub_eq_zero.mp hq

/-- If `t(K₂, W) = p` and `t(C₄, W) = p ^ 4`, then `W` is `p`-regular and `W = p` a.e. -/
theorem isRegularOf_and_ae_eq_const_of_homDensity_top_two_and_cycleGraph_four
    (W : Graphon Ω μ) (p : I) (he : homDensity (⊤ : SimpleGraph (Fin 2)) W = (p : ℝ))
    (hc4 : homDensity (SimpleGraph.cycleGraph 4) W = (p : ℝ) ^ 4) :
    W.IsRegularOf (p : ℝ) ∧ ∀ᵐ q ∂(μ.prod μ), W q.1 q.2 = (p : ℝ) :=
  ⟨(isRegularOf_and_boxNormFourPow_eq_zero_of_homDensity_eq W p he hc4).1,
    ae_eq_const_of_cutNorm_sub_const_eq_zero
      ((cutNorm_sub_const_eq_zero_iff_homDensity_top_two_and_cycleGraph_four W p).mpr ⟨he, hc4⟩)⟩

end QuasirandomStatic

/-! ### 6. Sequential Chung–Graham–Wilson quasirandomness -/

section QuasirandomSequential

/-- **Sequential Chung–Graham–Wilson quasirandomness across arbitrary carriers.** -/
theorem tendsto_cutDist_const_tfae
    {Ωs : ℕ → Type*} [∀ k, MeasurableSpace (Ωs k)] {μs : ∀ k, Measure (Ωs k)}
    [∀ k, IsProbabilityMeasure (μs k)] (Ws : ∀ k, Graphon (Ωs k) (μs k))
    {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν] (p : I) :
    List.TFAE [Tendsto (fun k ↦ cutDist (Ws k) (Graphon.const ν p)) atTop (𝓝 0),
      Tendsto (fun k ↦ cutNorm (μs k)
        ((Ws k).toSymmKernel - (Graphon.const (μs k) p).toSymmKernel)) atTop (𝓝 0),
      ∀ (n : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
        Tendsto (fun k ↦ homDensity F (Ws k)) atTop (𝓝 ((p : ℝ) ^ F.edgeFinset.card)),
      Tendsto (fun k ↦ homDensity (⊤ : SimpleGraph (Fin 2)) (Ws k)) atTop (𝓝 (p : ℝ)) ∧
        Tendsto (fun k ↦ homDensity (SimpleGraph.cycleGraph 4) (Ws k)) atTop
          (𝓝 ((p : ℝ) ^ 4))] := by
  tfae_have 1 ↔ 2 := by simp only [cutDist_const_right]
  tfae_have 1 ↔ 3 := by
    rw [tendsto_cutDist_iff_forall_homDensity_tendsto Ws (Graphon.const ν p)]
    simp only [homDensity_const]
  tfae_have 3 → 4 := fun hall ↦ by
    have hk2 : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide
    have hc4 : (SimpleGraph.cycleGraph 4).edgeFinset.card = 4 := by decide
    have h2 := hall 2 (⊤ : SimpleGraph (Fin 2)); have h4 := hall 4 (SimpleGraph.cycleGraph 4)
    rw [hk2, pow_one] at h2; rw [hc4] at h4; exact ⟨h2, h4⟩
  tfae_have 4 → 1 := by
    rintro ⟨he, hc4⟩
    let x : ℕ → GraphonSpaceI := fun k ↦ SeparationQuotient.mk (Ws k).unitIntervalRepr
    let xp : GraphonSpaceI := SeparationQuotient.mk (Graphon.const (volume : Measure I) p)
    have hdist : (fun k ↦ cutDist (Ws k) (Graphon.const ν p)) = fun k ↦ dist (x k) xp := by
      funext k; simp only [x, xp, dist_graphonSpace_mk_mk, Graphon.cutDist_unitIntervalRepr_left]
      rw [cutDist_const_right, cutDist_const_right]
    rw [hdist, ← tendsto_iff_dist_tendsto_zero]
    refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨y, φ, hφ, hy⟩ := CompactSpace.tendsto_subseq (fun j ↦ x (ns j))
    obtain ⟨U, rfl⟩ := SeparationQuotient.surjective_mk y
    have hlim : ∀ {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] {q : ℝ},
        Tendsto (fun k ↦ homDensity F (Ws k)) atTop (𝓝 q) → homDensity F U = q := by
      intro n F _ q hF
      have h1 : Tendsto (fun j ↦ homDensityOnSpace F (x (ns (φ j)))) atTop (𝓝 (homDensity F U)) :=
        by simpa only [Function.comp_def, homDensityOnSpace_mk] using
          ((continuous_homDensityOnSpace F).tendsto (SeparationQuotient.mk U)).comp hy
      have h2 : Tendsto (fun j ↦ homDensityOnSpace F (x (ns (φ j)))) atTop (𝓝 q) := by
        simpa only [x, Function.comp_def, homDensityOnSpace_mk, Graphon.homDensity_unitIntervalRepr]
          using (hF.comp hns).comp hφ.tendsto_atTop
      exact tendsto_nhds_unique h1 h2
    have hUeq : SeparationQuotient.mk U = xp := by
      rw [graphonSpace_mk_eq_mk_iff]
      exact (cutDist_const_eq_zero_iff_homDensity_top_two_and_cycleGraph_four U volume p).mpr
        ⟨hlim _ he, hlim _ hc4⟩
    exact ⟨φ, hUeq ▸ hy⟩
  tfae_finish

/-- Cut-distance convergence of `Ws k` to `Graphon.const ν p` iff `t(K₂, Ws k) → p` and
`t(C₄, Ws k) → p ^ 4`. -/
theorem tendsto_cutDist_const_iff_homDensity_top_two_and_cycleGraph_four
    {Ωs : ℕ → Type*} [∀ k, MeasurableSpace (Ωs k)] {μs : ∀ k, Measure (Ωs k)}
    [∀ k, IsProbabilityMeasure (μs k)] (Ws : ∀ k, Graphon (Ωs k) (μs k))
    {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν] (p : I) :
    Tendsto (fun k ↦ cutDist (Ws k) (Graphon.const ν p)) atTop (𝓝 0) ↔
      Tendsto (fun k ↦ homDensity (⊤ : SimpleGraph (Fin 2)) (Ws k)) atTop (𝓝 (p : ℝ)) ∧
        Tendsto (fun k ↦ homDensity (SimpleGraph.cycleGraph 4) (Ws k)) atTop (𝓝 ((p : ℝ) ^ 4)) :=
  (tendsto_cutDist_const_tfae Ws ν p).out 1 4

/-- **Sequential Chung–Graham–Wilson quasirandomness for finite simple graphs.** -/
theorem tendsto_cutDist_finiteGraphGraphon_const_tfae
    {m : ℕ → ℕ} (hm : ∀ k, 0 < m k) (G : ∀ k, SimpleGraph (Fin (m k)))
    {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν] (p : I) :
    List.TFAE [Tendsto (fun k ↦ cutDist (finiteGraphGraphon (G k)) (Graphon.const ν p)) atTop (𝓝 0),
      ∀ (n : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
        Tendsto (fun k ↦ homDensityFin F (G k)) atTop (𝓝 ((p : ℝ) ^ F.edgeFinset.card)),
      Tendsto (fun k ↦ homDensityFin (⊤ : SimpleGraph (Fin 2)) (G k)) atTop (𝓝 (p : ℝ)) ∧
        Tendsto (fun k ↦ homDensityFin (SimpleGraph.cycleGraph 4) (G k)) atTop
          (𝓝 ((p : ℝ) ^ 4))] := by
  have ht := tendsto_cutDist_const_tfae (fun k ↦ finiteGraphGraphon (G k)) ν p
  tfae_have 1 ↔ 2 := by
    have h13 := ht.out 1 3; simp_rw [homDensity_finiteGraphGraphon _ (hm _)] at h13; exact h13
  tfae_have 1 ↔ 3 := by
    have h14 := ht.out 1 4; simp_rw [homDensity_finiteGraphGraphon _ (hm _)] at h14; exact h14
  tfae_finish

/-- Cut-distance convergence of finite graphs `G k` on nonempty vertex sets `Fin (m k)` to
`Graphon.const ν p` iff `t(K₂, G k) → p` and `t(C₄, G k) → p ^ 4`. -/
theorem tendsto_cutDist_finiteGraphGraphon_const_iff_top_two_and_cycleGraph_four
    {m : ℕ → ℕ} (hm : ∀ k, 0 < m k) (G : ∀ k, SimpleGraph (Fin (m k)))
    {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν] (p : I) :
    Tendsto (fun k ↦ cutDist (finiteGraphGraphon (G k)) (Graphon.const ν p)) atTop (𝓝 0) ↔
      Tendsto (fun k ↦ homDensityFin (⊤ : SimpleGraph (Fin 2)) (G k)) atTop (𝓝 (p : ℝ)) ∧
        Tendsto (fun k ↦ homDensityFin (SimpleGraph.cycleGraph 4) (G k)) atTop (𝓝 ((p : ℝ) ^ 4)) :=
  (tendsto_cutDist_finiteGraphGraphon_const_tfae hm G ν p).out 1 3

end QuasirandomSequential

/-! ### 7. Sharpness and non-vacuity witnesses on `(Fin 2, uniformOn Set.univ)` -/

section Witnesses

private theorem uniformOn_fin_two_real_singleton (x : Fin 2) :
    (uniformOn (univ : Set (Fin 2))).real {x} = 1 / 2 := by
  simp [measureReal_def, uniformOn_univ, ENNReal.toReal_inv]

/-- Every vertex of `finiteGraphGraphonOnFin K₂` on `(Fin 2, uniformOn univ)` has degree `1/2`. -/
@[simp] theorem degree_finiteGraphGraphonOnFin_top_two (x : Fin 2) :
    (finiteGraphGraphonOnFin (⊤ : SimpleGraph (Fin 2))).degree x = 1 / 2 := by
  rw [Graphon.degree_def, integral_fintype Integrable.of_finite]
  simp only [uniformOn_fin_two_real_singleton, smul_eq_mul, finiteGraphGraphonOnFin_apply]
  fin_cases x <;> simp [Fin.sum_univ_two]

/-- `finiteGraphGraphonOnFin K₂` on `(Fin 2, uniformOn Set.univ)` is `(1 / 2)`-regular. -/
theorem isRegularOf_finiteGraphGraphonOnFin_top_two :
    (finiteGraphGraphonOnFin (⊤ : SimpleGraph (Fin 2))).IsRegularOf (1 / 2) :=
  ae_of_all _ degree_finiteGraphGraphonOnFin_top_two

/-- `finiteGraphGraphonOnFin K₂` on `(Fin 2, uniformOn Set.univ)` is regular. -/
theorem isRegular_finiteGraphGraphonOnFin_top_two :
    (finiteGraphGraphonOnFin (⊤ : SimpleGraph (Fin 2))).IsRegular :=
  isRegularOf_finiteGraphGraphonOnFin_top_two.isRegular

/-- The edge density of `finiteGraphGraphonOnFin K₂` on `(Fin 2, uniformOn Set.univ)` is `1 / 2`. -/
@[simp] theorem homDensity_top_two_finiteGraphGraphonOnFin_top_two :
    homDensity (⊤ : SimpleGraph (Fin 2)) (finiteGraphGraphonOnFin (⊤ : SimpleGraph (Fin 2))) =
      1 / 2 := isRegularOf_finiteGraphGraphonOnFin_top_two.homDensity_top_fin_two_eq

/-- The cherry density of `finiteGraphGraphonOnFin K₂` on `(Fin 2, uniformOn Set.univ)` is `1/4`. -/
@[simp] theorem homDensity_starGraph_two_finiteGraphGraphonOnFin_top_two :
    homDensity (SimpleGraph.starGraph (0 : Fin 3))
      (finiteGraphGraphonOnFin (⊤ : SimpleGraph (Fin 2))) = 1 / 4 := by
  have h := ((finiteGraphGraphonOnFin (⊤ : SimpleGraph (Fin 2))).isRegularOf_iff_homDensity_eq
    (1 / 2)).mp isRegularOf_finiteGraphGraphonOnFin_top_two
  norm_num [h.2]

/-- The co-degree kernel of `finiteGraphGraphonOnFin K₂` is `1 / 2` on the diagonal and `0` off. -/
theorem codegree_finiteGraphGraphonOnFin_top_two (x z : Fin 2) :
    (finiteGraphGraphonOnFin (⊤ : SimpleGraph (Fin 2))).codegree x z =
      if x = z then 1 / 2 else 0 := by
  rw [Graphon.codegree_eq_integral, integral_fintype Integrable.of_finite]
  simp only [uniformOn_fin_two_real_singleton, smul_eq_mul, finiteGraphGraphonOnFin_apply]
  fin_cases x <;> fin_cases z <;> simp [Fin.sum_univ_two]

/-- The four-cycle density of `finiteGraphGraphonOnFin K₂` on `(Fin 2, uniformOn univ)` is `1/8`. -/
@[simp] theorem homDensity_cycleGraph_four_finiteGraphGraphonOnFin_top_two :
    homDensity (SimpleGraph.cycleGraph 4) (finiteGraphGraphonOnFin (⊤ : SimpleGraph (Fin 2))) =
      1 / 8 := by
  set W := finiteGraphGraphonOnFin (⊤ : SimpleGraph (Fin 2))
  rw [homDensity_cycleGraph_four_eq_integral_codegree_sq,
    integral_prod _ W.integrable_codegree_sq, integral_fintype Integrable.of_finite]
  simp only [W, uniformOn_fin_two_real_singleton, smul_eq_mul,
    codegree_finiteGraphGraphonOnFin_top_two, integral_fintype Integrable.of_finite,
    Fin.sum_univ_two, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte]; norm_num

/-- On `(Fin 2, uniformOn Set.univ)`, `t(C₄, W_{\mathrm{bip}}) = 1 / 8 ≠ (1 / 2) ^ 4`. -/
theorem homDensity_cycleGraph_four_finiteGraphGraphonOnFin_top_two_ne :
    homDensity (SimpleGraph.cycleGraph 4) (finiteGraphGraphonOnFin (⊤ : SimpleGraph (Fin 2))) ≠
      (1 / 2 : ℝ) ^ 4 := by
  rw [homDensity_cycleGraph_four_finiteGraphGraphonOnFin_top_two]; norm_num

/-- `finiteGraphGraphonOnFin K₂` has cut distance `1 / 8 ≠ 0` from `Graphon.const ν (1 / 2)`. -/
theorem cutDist_finiteGraphGraphonOnFin_top_two_const_half_ne_zero
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] :
    cutDist (finiteGraphGraphonOnFin (⊤ : SimpleGraph (Fin 2)))
      (Graphon.const ν ⟨2⁻¹, by norm_num, by norm_num⟩) ≠ 0 := by
  rw [cutDist_finiteGraphGraphonOnFin_top_two_const_half]; norm_num

/-- **Sharpness of the four-cycle condition in Chung–Graham–Wilson.** -/
theorem exists_isRegularOf_half_and_cutDist_const_ne_zero
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] :
    ∃ W : Graphon (Fin 2) (uniformOn univ), W.IsRegularOf (1 / 2) ∧
      homDensity (⊤ : SimpleGraph (Fin 2)) W = 1 / 2 ∧
      homDensity (SimpleGraph.starGraph (0 : Fin 3)) W = (1 / 2 : ℝ) ^ 2 ∧
      homDensity (SimpleGraph.cycleGraph 4) W = 1 / 8 ∧
      cutDist W (Graphon.const ν ⟨2⁻¹, by norm_num, by norm_num⟩) = 1 / 8 := by
  refine ⟨finiteGraphGraphonOnFin (⊤ : SimpleGraph (Fin 2)),
    isRegularOf_finiteGraphGraphonOnFin_top_two, homDensity_top_two_finiteGraphGraphonOnFin_top_two,
    ?_, homDensity_cycleGraph_four_finiteGraphGraphonOnFin_top_two,
    cutDist_finiteGraphGraphonOnFin_top_two_const_half ν⟩
  rw [homDensity_starGraph_two_finiteGraphGraphonOnFin_top_two]; norm_num

/-- Positive non-vacuity witness for `Graphon.IsRegular` on `(Fin 2, uniformOn Set.univ)`. -/
theorem Graphon.exists_isRegular : ∃ W : Graphon (Fin 2) (uniformOn univ), W.IsRegular :=
  ⟨finiteGraphGraphonOnFin (⊤ : SimpleGraph (Fin 2)), isRegular_finiteGraphGraphonOnFin_top_two⟩

/-- Negative non-tautology witness for `Graphon.IsRegular` on `(Fin 2, uniformOn Set.univ)`. -/
theorem Graphon.exists_not_isRegular : ∃ W : Graphon (Fin 2) (uniformOn univ), ¬ W.IsRegular := by
  let W : Graphon (Fin 2) (uniformOn univ) := Graphon.ofMatrix (uniformOn univ)
    (fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then ⟨1, by norm_num, by norm_num⟩ else 0)
    (fun i j ↦ by simp [and_comm])
  have h0 : W.degree 0 = 1 / 2 := by
    rw [Graphon.degree_def, integral_fintype Integrable.of_finite]
    simp [W, uniformOn_fin_two_real_singleton]
  have h1 : W.degree 1 = 0 := by
    rw [Graphon.degree_def, integral_fintype Integrable.of_finite]
    simp [W, uniformOn_fin_two_real_singleton]
  refine ⟨W, fun ⟨p, hp⟩ ↦ ?_⟩; have hae := ae_iff_of_countable.mp hp
  linarith [hae 0 (by simp [uniformOn_univ]), hae 1 (by simp [uniformOn_univ])]

end Witnesses
end TauCeti.DenseGraphLimits
