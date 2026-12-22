module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Star

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Tchakaloff Positive Quadrature and Cardinality Bounds

Reusable theory of exact finite quadrature rules on subspaces of $C(X, \mathbb{K})$
($\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$): real and complex exactness
(`Quadrature.IsExactQuadrature`, `Quadrature.complexifySubmodule`), Tchakaloff's positive
quadrature theorem with node bounds $N \le \dim_{\mathbb{R}} V + 1$ and $N \le \dim_{\mathbb{R}} V$
when $1 \in V$, Fubini product quadrature rules, the $\dim_{\mathbb{K}} V$ cardinality lower bound
for quadratically exact rules under open-positive measures, and `[Nontrivial]` witnesses on
$[0, 1]$.

## Main declarations

* `Quadrature.IsExactQuadrature`, `Quadrature.isExactQuadrature_def`,
  `Quadrature.isExactQuadrature_iff`, `Quadrature.IsExactQuadrature.apply`,
  `Quadrature.IsExactQuadrature.mono`, `Quadrature.isExactQuadrature_congr_equiv`,
  `Quadrature.isExactQuadrature_span_iff`,
  `Quadrature.IsExactQuadrature.sum_weights_eq_measure_univ`,
  `Quadrature.IsExactQuadrature.sum_weights_eq_one`.
* `Quadrature.complexifySubmodule`, `Quadrature.complexifySubmodule_def`,
  `Quadrature.mem_complexifySubmodule_iff`, `Quadrature.complexifySubmodule_eq_span`,
  `Quadrature.isExactQuadrature_complexifySubmodule_iff`,
  `Quadrature.isExactQuadrature_complexifySubmodule_iff_of_compact`.
* `Quadrature.exists_pos_exactQuadrature`, `Quadrature.exists_pos_exactQuadrature_of_one_mem`,
  `Quadrature.exists_pos_exactQuadrature_complexify`,
  `Quadrature.exists_pos_exactQuadrature_complexify_of_one_mem`.
* `Quadrature.integral_prod_eq_sum_of_isExactQuadrature`, `Quadrature.isExactQuadrature_prod`.
* `Quadrature.finrank_le_card_of_exact_mul`, `Quadrature.finrank_le_card_of_isExactQuadrature_mul`.
* Witnesses on `[0, 1]`: `Quadrature.isExactQuadrature_midpoint_Icc`,
  `Quadrature.not_isExactQuadrature_empty_Icc`, `Quadrature.not_isExactQuadrature_endpoint_Icc`,
  `Quadrature.isExactQuadrature_signed_Icc`, `Quadrature.not_exact_mul_midpoint_Icc`.
-/

@[expose] public section

open MeasureTheory

namespace Quadrature

/-! ### Exact quadrature predicate and complexification -/

section ExactQuadrature

variable {X 𝕜 ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [RCLike 𝕜] [Fintype ι]

/-- A finite quadrature rule `(nodes, weights)` with real weights is *exact* for `μ` on
`V : Submodule 𝕜 C(X, 𝕜)` if `∑ i, (weights i : 𝕜) * f (nodes i) = ∫ x, f x ∂μ` for all `f ∈ V`. -/
def IsExactQuadrature (μ : Measure X) (V : Submodule 𝕜 C(X, 𝕜))
    (nodes : ι → X) (weights : ι → ℝ) : Prop :=
  ∀ f ∈ V, ∑ i, (weights i : 𝕜) * f (nodes i) = ∫ x, f x ∂μ

theorem isExactQuadrature_def (μ : Measure X) (V : Submodule 𝕜 C(X, 𝕜))
    (nodes : ι → X) (weights : ι → ℝ) :
    IsExactQuadrature μ V nodes weights =
      (∀ f ∈ V, ∑ i, (weights i : 𝕜) * f (nodes i) = ∫ x, f x ∂μ) := rfl

section ExactAPI

variable {μ : Measure X} {V W : Submodule 𝕜 C(X, 𝕜)} {nodes : ι → X} {weights : ι → ℝ}

@[simp, grind =]
theorem isExactQuadrature_iff :
    IsExactQuadrature μ V nodes weights ↔
      ∀ f ∈ V, ∑ i, (weights i : 𝕜) * f (nodes i) = ∫ x, f x ∂μ := Iff.rfl

/-- Applying `IsExactQuadrature` to an element `f ∈ V`. -/
theorem IsExactQuadrature.apply (h : IsExactQuadrature μ V nodes weights) {f : C(X, 𝕜)}
    (hf : f ∈ V) : ∑ i, (weights i : 𝕜) * f (nodes i) = ∫ x, f x ∂μ := h f hf

/-- Monotonicity of `IsExactQuadrature` in the subspace `V`. -/
theorem IsExactQuadrature.mono (h : IsExactQuadrature μ V nodes weights) (hWV : W ≤ V) :
    IsExactQuadrature μ W nodes weights := fun f hf ↦ h f (hWV hf)

/-- Reindexing a quadrature rule along an equivalence `e : ι' ≃ ι` preserves exactness. -/
theorem isExactQuadrature_congr_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι) :
    IsExactQuadrature μ V (nodes ∘ e) (weights ∘ e) ↔ IsExactQuadrature μ V nodes weights := by
  simp only [isExactQuadrature_iff, Function.comp_apply]
  exact forall₂_congr fun f _ ↦ by
    rw [Fintype.sum_equiv e _ (fun i ↦ (weights i : 𝕜) * f (nodes i)) (fun _ ↦ rfl)]

/-- Exactness on `Submodule.span 𝕜 S` reduces to exactness on `S` when all generators in `S` are
`μ`-integrable. -/
theorem isExactQuadrature_span_iff {S : Set C(X, 𝕜)} (hint : ∀ f ∈ S, Integrable f μ) :
    IsExactQuadrature μ (Submodule.span 𝕜 S) nodes weights ↔
      ∀ f ∈ S, ∑ i, (weights i : 𝕜) * f (nodes i) = ∫ x, f x ∂μ := by
  refine ⟨fun h f hf ↦ h f (Submodule.subset_span hf), fun h f hf ↦ ?_⟩
  suffices Integrable f μ ∧ ∑ i, (weights i : 𝕜) * f (nodes i) = ∫ x, f x ∂μ from this.2
  induction hf using Submodule.span_induction with
  | mem g hg => exact ⟨hint g hg, h g hg⟩
  | zero => exact ⟨integrable_zero _ _ _, by simp⟩
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    refine ⟨ih₁.1.add ih₂.1, ?_⟩
    simp only [add_apply, mul_add, Finset.sum_add_distrib, ih₁.2, ih₂.2,
      ← integral_add ih₁.1 ih₂.1]
  | smul c g _ ih =>
    refine ⟨ih.1.smul c, ?_⟩
    simp only [smul_apply, smul_eq_mul, mul_left_comm (weights _ : 𝕜) c,
      ← Finset.mul_sum, ih.2, integral_const_mul]

/-- If `(nodes, weights)` is exact for a measure `μ` on a subspace `V` containing `1`,
then `∑ i, weights i = μ.real Set.univ`. -/
theorem IsExactQuadrature.sum_weights_eq_measure_univ
    (h : IsExactQuadrature μ V nodes weights) (h1 : (1 : C(X, 𝕜)) ∈ V) :
    ∑ i, weights i = μ.real Set.univ := by
  have hq := h 1 h1
  simp only [one_apply, mul_one, integral_const] at hq
  rw [← map_sum (algebraMap ℝ 𝕜), Algebra.smul_def, mul_one] at hq
  exact FaithfulSMul.algebraMap_injective ℝ 𝕜 hq

/-- If `(nodes, weights)` is exact for a probability measure `μ` on `V` containing `1`, then
`∑ i, weights i = 1`. -/
theorem IsExactQuadrature.sum_weights_eq_one [IsProbabilityMeasure μ]
    (h : IsExactQuadrature μ V nodes weights) (h1 : (1 : C(X, 𝕜)) ∈ V) :
    ∑ i, weights i = 1 := by simpa using h.sum_weights_eq_measure_univ h1

end ExactAPI

end ExactQuadrature

section Complexification

variable {X : Type*} [TopologicalSpace X]

private def reComp (g : C(X, ℂ)) : C(X, ℝ) :=
  ⟨fun x ↦ (g x).re, Complex.continuous_re.comp g.continuous⟩

private def imComp (g : C(X, ℂ)) : C(X, ℝ) :=
  ⟨fun x ↦ (g x).im, Complex.continuous_im.comp g.continuous⟩

private def ofRealCont (f : C(X, ℝ)) : C(X, ℂ) :=
  ⟨fun x ↦ (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩

/-- The complexification of a real subspace `V : Submodule ℝ C(X, ℝ)` inside `C(X, ℂ)`, consisting
of all `g : C(X, ℂ)` whose real and imaginary parts both belong to `V`. -/
def complexifySubmodule (V : Submodule ℝ C(X, ℝ)) : Submodule ℂ C(X, ℂ) where
  carrier := {g | ⟨fun x ↦ (g x).re, Complex.continuous_re.comp g.continuous⟩ ∈ V ∧
    ⟨fun x ↦ (g x).im, Complex.continuous_im.comp g.continuous⟩ ∈ V}
  zero_mem' := ⟨by convert V.zero_mem using 1; ext x; simp,
    by convert V.zero_mem using 1; ext x; simp⟩
  add_mem' h₁ h₂ := ⟨by convert V.add_mem h₁.1 h₂.1 using 1,
    by convert V.add_mem h₁.2 h₂.2 using 1⟩
  smul_mem' c {_} hg :=
    ⟨by convert V.sub_mem (V.smul_mem c.re hg.1) (V.smul_mem c.im hg.2) using 1
        ext x; simp [Complex.mul_re],
     by convert V.add_mem (V.smul_mem c.re hg.2) (V.smul_mem c.im hg.1) using 1
        ext x; simp [Complex.mul_im]⟩

theorem complexifySubmodule_def (V : Submodule ℝ C(X, ℝ)) :
    (complexifySubmodule V : Set C(X, ℂ)) =
      {g | ⟨fun x ↦ (g x).re, Complex.continuous_re.comp g.continuous⟩ ∈ V ∧
        ⟨fun x ↦ (g x).im, Complex.continuous_im.comp g.continuous⟩ ∈ V} := rfl

@[simp, grind =]
theorem mem_complexifySubmodule_iff {V : Submodule ℝ C(X, ℝ)} {g : C(X, ℂ)} :
    g ∈ complexifySubmodule V ↔
      ⟨fun x ↦ (g x).re, Complex.continuous_re.comp g.continuous⟩ ∈ V ∧
        ⟨fun x ↦ (g x).im, Complex.continuous_im.comp g.continuous⟩ ∈ V := Iff.rfl

/-- `Quadrature.complexifySubmodule V` coincides with the `ℂ`-linear span of `V` embedded into
`C(X, ℂ)`. -/
theorem complexifySubmodule_eq_span (V : Submodule ℝ C(X, ℝ)) :
    complexifySubmodule V = Submodule.span ℂ
      ((fun f : C(X, ℝ) ↦ (⟨fun x ↦ (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩ :
        C(X, ℂ))) '' (V : Set C(X, ℝ))) := by
  apply le_antisymm
  · intro g hg
    have hsplit : g = ofRealCont (reComp g) + Complex.I • ofRealCont (imComp g) := by
      ext x; simp only [add_apply, smul_apply, smul_eq_mul,
        ofRealCont, reComp, imComp, ContinuousMap.coe_mk]
      rw [mul_comm Complex.I, Complex.re_add_im]
    rw [hsplit]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨reComp g, hg.1, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨imComp g, hg.2, rfl⟩))
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨by convert hf using 1, by convert V.zero_mem using 1; ext x; simp⟩

/-- A real quadrature rule is exact on `complexifySubmodule V` if and only if it is exact on `V`,
provided every `f ∈ V` is `μ`-integrable. -/
theorem isExactQuadrature_complexifySubmodule_iff [MeasurableSpace X] {ι : Type*} [Fintype ι]
    {μ : Measure X} {V : Submodule ℝ C(X, ℝ)} {nodes : ι → X} {weights : ι → ℝ}
    (hint : ∀ f ∈ V, Integrable f μ) :
    IsExactQuadrature μ (complexifySubmodule V) nodes weights ↔
      IsExactQuadrature μ V nodes weights := by
  have hofReal : ∀ f : X → ℝ, ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) := fun f ↦ by
    simpa using integral_ofReal (𝕜 := ℂ) (μ := μ) (f := f)
  refine ⟨fun h f hf ↦ ?_, fun h g hg ↦ ?_⟩
  · have hmem : ofRealCont f ∈ complexifySubmodule V :=
      ⟨by convert hf using 1; ext x; simp [ofRealCont],
       by convert V.zero_mem using 1; ext x; simp [ofRealCont]⟩
    have hq' : ∑ i, (weights i : ℂ) * (f (nodes i) : ℂ) = ((∫ x, f x ∂μ : ℝ) : ℂ) := by
      simpa only [ofRealCont, ContinuousMap.coe_mk, Complex.coe_algebraMap, hofReal]
        using h (ofRealCont f) hmem
    exact Complex.ofReal_injective (by
      simpa [Complex.ofReal_sum, Complex.ofReal_mul, Algebra.algebraMap_self] using hq')
  · have hq_re := congrArg Complex.ofReal (h (reComp g) hg.1)
    have hq_im := congrArg (fun r : ℝ ↦ (r : ℂ) * Complex.I) (h (imComp g) hg.2)
    have hsum : ∑ i, (weights i : ℂ) * g (nodes i) =
        (∑ i, (weights i : ℂ) * ((g (nodes i)).re : ℂ)) +
          (∑ i, (weights i : ℂ) * ((g (nodes i)).im : ℂ)) * Complex.I := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        linear_combination (weights i : ℂ) * (Complex.re_add_im (g (nodes i))).symm
    have hre : Integrable (fun x ↦ ((g x).re : ℂ)) μ := (hint (reComp g) hg.1).ofReal
    have him : Integrable (fun x ↦ ((g x).im : ℂ) * Complex.I) μ :=
      (hint (imComp g) hg.2).ofReal.mul_const Complex.I
    have hint_g : ∫ x, g x ∂μ =
        ((∫ x, (g x).re ∂μ : ℝ) : ℂ) + ((∫ x, (g x).im ∂μ : ℝ) : ℂ) * Complex.I := by
      have hfun : (fun x ↦ g x) = fun x ↦ ((g x).re : ℂ) + ((g x).im : ℂ) * Complex.I :=
        funext fun x ↦ (Complex.re_add_im (g x)).symm
      rw [hfun, integral_add hre him, integral_mul_const, hofReal, hofReal]
    simp only [Complex.coe_algebraMap]; rw [hsum, hint_g]
    simp only [reComp, imComp, ContinuousMap.coe_mk, RCLike.ofReal_real_eq_id, id_eq,
      Complex.ofReal_sum, Complex.ofReal_mul] at hq_re hq_im
    rw [hq_re, hq_im]

private lemma integrable_of_continuous_compact [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {μ : Measure X} [IsFiniteMeasure μ]
    (f : C(X, E)) : Integrable f μ := by
  obtain ⟨C, hC⟩ := (isCompact_univ.image f.continuous.norm).isBounded.subset_closedBall 0
  exact Integrable.of_bound f.continuous.measurable.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hC ⟨x, Set.mem_univ x, rfl⟩)

/-- On a compact `OpensMeasurableSpace` with a finite measure, exactness on
`complexifySubmodule V` is unconditionally equivalent to exactness on `V`. -/
theorem isExactQuadrature_complexifySubmodule_iff_of_compact [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ι : Type*} [Fintype ι]
    {μ : Measure X} [IsFiniteMeasure μ] {V : Submodule ℝ C(X, ℝ)}
    {nodes : ι → X} {weights : ι → ℝ} :
    IsExactQuadrature μ (complexifySubmodule V) nodes weights ↔
      IsExactQuadrature μ V nodes weights :=
  isExactQuadrature_complexifySubmodule_iff fun f _ ↦ integrable_of_continuous_compact f

end Complexification

/-! ### Tchakaloff's positive quadrature existence theorem -/

section Tchakaloff

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X]

private lemma tchakaloff_core {μ : Measure X} [IsProbabilityMeasure μ]
    (V : Submodule ℝ C(X, ℝ)) [FiniteDimensional ℝ V] :
    let d := Module.finrank ℝ V
    let b := Module.finBasis ℝ V
    let φ : X → EuclideanSpace ℝ (Fin d) := fun x ↦
      (EuclideanSpace.equiv (Fin d) ℝ).symm fun j ↦ (b j : C(X, ℝ)) x
    ∃ (N : ℕ) (nodes : Fin N → X) (weights : Fin N → ℝ),
      1 ≤ N ∧ AffineIndependent ℝ (fun i ↦ φ (nodes i)) ∧
      (∀ i, 0 < weights i) ∧ ∑ i, weights i = 1 ∧ IsExactQuadrature μ V nodes weights := by
  classical
  set d := Module.finrank ℝ V; set b := Module.finBasis ℝ V
  let φ : X → EuclideanSpace ℝ (Fin d) := fun x ↦
    (EuclideanSpace.equiv (Fin d) ℝ).symm fun j ↦ (b j : C(X, ℝ)) x
  have hφ_cont : Continuous φ := (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
    (continuous_pi fun j ↦ (b j : C(X, ℝ)).continuous)
  let K : Set (EuclideanSpace ℝ (Fin d)) := Set.range φ
  let m : EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm fun j ↦ ∫ x, (b j : C(X, ℝ)) x ∂μ
  have hm_mem : m ∈ convexHull ℝ K := by
    by_contra hm_not
    obtain ⟨L, u, hL_lt, hu_lt⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ K)
      (isCompact_range hφ_cont).convexHull.isClosed hm_not
    let c : Fin d → ℝ := fun j ↦ L (EuclideanSpace.single j 1)
    have hL_eq : ∀ v : EuclideanSpace ℝ (Fin d), L v = ∑ j : Fin d, c j * v j := fun v ↦ by
      have hv : v = ∑ j : Fin d, v j • EuclideanSpace.single j (1 : ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      simp only [map_sum, map_smul, smul_eq_mul, c, mul_comm]
    let f : C(X, ℝ) := ∑ j : Fin d, c j • (b j : C(X, ℝ))
    have hf_le : ∀ x : X, f x ≤ u := fun x ↦ by
      have hfx : f x = L (φ x) := by rw [hL_eq (φ x)]; simp [f, φ]
      exact (hfx ▸ hL_lt (φ x) (subset_convexHull ℝ K ⟨x, rfl⟩)).le
    have hint_f : ∫ x, f x ∂μ = L m := by
      rw [hL_eq m]
      have hfun : (fun x ↦ f x) = fun x ↦ ∑ j : Fin d, c j * (b j : C(X, ℝ)) x := by
        ext x; simp [f]
      rw [hfun, integral_finsetSum _ fun j _ ↦
        (integrable_of_continuous_compact (b j : C(X, ℝ))).const_mul (c j)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul]; rfl
    have hle_u : ∫ x, f x ∂μ ≤ u := by
      simpa [integral_const (μ := μ)] using
        integral_mono (integrable_of_continuous_compact f) (integrable_const (μ := μ) u) hf_le
    linarith
  obtain ⟨ι, _, z, w, hz_sub, hz_aff, hw_pos, hw_sum1, hz_eq⟩ :=
    eq_pos_convex_span_of_mem_convexHull hm_mem
  choose nodes hnodes using fun i : ι ↦ hz_sub (Set.mem_range_self i)
  have hcard_pos : 1 ≤ Fintype.card ι := by
    by_contra h0; have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega); simp at hw_sum1
  have hexact_basis : ∀ j : Fin d, ∑ i, w i * (b j : C(X, ℝ)) (nodes i) =
      ∫ x, (b j : C(X, ℝ)) x ∂μ := fun j ↦ by
    simpa [← hnodes, φ, m, Finset.sum_apply] using
      congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) hz_eq
  have hexact : IsExactQuadrature μ V nodes w := fun f hf ↦ by
    let v : V := ⟨f, hf⟩
    have hv_eq : f = ∑ j : Fin d, b.repr v j • (b j : C(X, ℝ)) := by
      simpa only [Submodule.coe_subtype, map_sum, map_smul] using
        congrArg V.subtype (b.sum_repr v).symm
    have hfun : ∀ x : X, f x = ∑ j : Fin d, b.repr v j * (b j : C(X, ℝ)) x := fun x ↦ by
      rw [hv_eq]; simp
    simp_rw [hfun]
    rw [integral_finsetSum _ fun j _ ↦
      (integrable_of_continuous_compact (b j : C(X, ℝ))).const_mul (b.repr v j)]
    simp_rw [integral_const_mul, ← hexact_basis, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp only [RCLike.ofReal_real_eq_id, id_eq]; ring
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hφ_aff : AffineIndependent ℝ (fun i ↦ φ (nodes (e i))) :=
    (by simpa only [hnodes] using hz_aff : AffineIndependent ℝ (fun i ↦ φ (nodes i))).comp_embedding
      e.toEmbedding
  exact ⟨Fintype.card ι, nodes ∘ e, w ∘ e, hcard_pos, hφ_aff, fun i ↦ hw_pos (e i),
    (Fintype.sum_equiv e (w ∘ e) w fun _ ↦ rfl).trans hw_sum1,
    (isExactQuadrature_congr_equiv e).mpr hexact⟩

/-- **Tchakaloff's Positive Quadrature Theorem**: on a compact `OpensMeasurableSpace` `X` with
probability measure `μ`, every finite-dimensional real subspace `V : Submodule ℝ C(X, ℝ)` admits
an exact quadrature rule with `1 ≤ N ≤ Module.finrank ℝ V + 1` nodes and strictly positive weights
summing to `1`. -/
theorem exists_pos_exactQuadrature {μ : Measure X} [IsProbabilityMeasure μ]
    (V : Submodule ℝ C(X, ℝ)) [FiniteDimensional ℝ V] :
    ∃ (N : ℕ) (nodes : Fin N → X) (weights : Fin N → ℝ),
      1 ≤ N ∧ N ≤ Module.finrank ℝ V + 1 ∧
      (∀ i, 0 < weights i) ∧ ∑ i, weights i = 1 ∧
      IsExactQuadrature μ V nodes weights := by
  obtain ⟨N, nodes, w, hN, hφ_aff, hw_pos, hw_sum1, hexact⟩ := tchakaloff_core (μ := μ) V
  have hle : N ≤ Module.finrank ℝ V + 1 := by
    simpa [finrank_euclideanSpace_fin] using
      hφ_aff.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  exact ⟨N, nodes, w, hN, hle, hw_pos, hw_sum1, hexact⟩

/-- **Tchakaloff's Theorem with Constant Functions (`N ≤ dim V`)**: if `1 ∈ V` under the hypotheses
of `Quadrature.exists_pos_exactQuadrature`, then the number of strictly positive quadrature nodes
can be taken to satisfy `1 ≤ N ≤ Module.finrank ℝ V`. -/
theorem exists_pos_exactQuadrature_of_one_mem {μ : Measure X} [IsProbabilityMeasure μ]
    (V : Submodule ℝ C(X, ℝ)) [FiniteDimensional ℝ V] (h1 : (1 : C(X, ℝ)) ∈ V) :
    ∃ (N : ℕ) (nodes : Fin N → X) (weights : Fin N → ℝ),
      1 ≤ N ∧ N ≤ Module.finrank ℝ V ∧
      (∀ i, 0 < weights i) ∧ ∑ i, weights i = 1 ∧
      IsExactQuadrature μ V nodes weights := by
  obtain ⟨N, nodes, w, hN, hφ_aff, hw_pos, hw_sum1, hexact⟩ := tchakaloff_core (μ := μ) V
  set d := Module.finrank ℝ V; set b := Module.finBasis ℝ V
  let φ : X → EuclideanSpace ℝ (Fin d) := fun x ↦
    (EuclideanSpace.equiv (Fin d) ℝ).symm fun j ↦ (b j : C(X, ℝ)) x
  let α : Fin d → ℝ := b.repr ⟨1, h1⟩
  let ψ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ∑ j : Fin d, α j * v j
      map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by simp [Finset.mul_sum, mul_left_comm] }
  have hψ_one : ∀ x : X, ψ (φ x) = 1 := fun x ↦ by
    change ∑ j : Fin d, α j * (b j : C(X, ℝ)) x = 1
    simpa only [α, Submodule.coe_subtype, map_sum, map_smul, FunLike.coe_sum,
      Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      one_apply] using congrArg (fun g : V ↦ (V.subtype g) x) (b.sum_repr ⟨1, h1⟩)
  have hle_ker : vectorSpan ℝ (Set.range (fun i ↦ φ (nodes i))) ≤ LinearMap.ker ψ := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro v ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩; simp [LinearMap.mem_ker, hψ_one]
  have hker_ne : LinearMap.ker ψ ≠ ⊤ := fun htop ↦ by
    have h0 : ψ (φ (nodes ⟨0, hN⟩)) = 0 := LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)
    linarith [hψ_one (nodes ⟨0, hN⟩)]
  have hdim_lt : Module.finrank ℝ (vectorSpan ℝ (Set.range fun i ↦ φ (nodes i))) < d :=
    ((Submodule.finrank_mono hle_ker).trans_lt (Submodule.finrank_lt hker_ne)).trans_eq
      finrank_euclideanSpace_fin
  have hle : N ≤ d := Nat.le_of_lt_succ (by
    simpa using hφ_aff.card_le_finrank_succ.trans_lt (Nat.add_lt_add_right hdim_lt 1))
  exact ⟨N, nodes, w, hN, hle, hw_pos, hw_sum1, hexact⟩

/-- **Complex Tchakaloff Corollary**: `complexifySubmodule V` admits a strictly positive quadrature
rule of total weight `1` with `1 ≤ N ≤ Module.finrank ℝ V + 1` nodes. -/
theorem exists_pos_exactQuadrature_complexify {μ : Measure X} [IsProbabilityMeasure μ]
    (V : Submodule ℝ C(X, ℝ)) [FiniteDimensional ℝ V] :
    ∃ (N : ℕ) (nodes : Fin N → X) (weights : Fin N → ℝ),
      1 ≤ N ∧ N ≤ Module.finrank ℝ V + 1 ∧
      (∀ i, 0 < weights i) ∧ ∑ i, weights i = 1 ∧
      IsExactQuadrature μ (complexifySubmodule V) nodes weights := by
  obtain ⟨N, nodes, weights, h1, hle, hpos, hsum, hex⟩ := exists_pos_exactQuadrature (μ := μ) V
  exact ⟨N, nodes, weights, h1, hle, hpos, hsum,
    isExactQuadrature_complexifySubmodule_iff_of_compact.mpr hex⟩

/-- **Complex Tchakaloff Corollary with Constant Functions**: when `1 ∈ V`,
`complexifySubmodule V` admits a strictly positive quadrature rule of total weight `1` with
`1 ≤ N ≤ Module.finrank ℝ V` nodes. -/
theorem exists_pos_exactQuadrature_complexify_of_one_mem {μ : Measure X} [IsProbabilityMeasure μ]
    (V : Submodule ℝ C(X, ℝ)) [FiniteDimensional ℝ V] (h1 : (1 : C(X, ℝ)) ∈ V) :
    ∃ (N : ℕ) (nodes : Fin N → X) (weights : Fin N → ℝ),
      1 ≤ N ∧ N ≤ Module.finrank ℝ V ∧
      (∀ i, 0 < weights i) ∧ ∑ i, weights i = 1 ∧
      IsExactQuadrature μ (complexifySubmodule V) nodes weights := by
  obtain ⟨N, nodes, weights, hN, hle, hpos, hsum, hex⟩ :=
    exists_pos_exactQuadrature_of_one_mem (μ := μ) V h1
  exact ⟨N, nodes, weights, hN, hle, hpos, hsum,
    isExactQuadrature_complexifySubmodule_iff_of_compact.mpr hex⟩

end Tchakaloff

/-! ### Product quadrature rules -/

section ProductQuadrature

variable {X₁ X₂ 𝕜 ι₁ ι₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
  [MeasurableSpace X₁] [MeasurableSpace X₂] [RCLike 𝕜] [Fintype ι₁] [Fintype ι₂]
  {μ₁ : Measure X₁} {μ₂ : Measure X₂} [SFinite μ₁] [SFinite μ₂]
  {V₁ : Submodule 𝕜 C(X₁, 𝕜)} {V₂ : Submodule 𝕜 C(X₂, 𝕜)}
  {x : ι₁ → X₁} {ω : ι₁ → ℝ} {y : ι₂ → X₂} {η : ι₂ → ℝ}

/-- **Fubini Product Quadrature Identity**: if `(x, ω)` is exact on `V₁` for `μ₁`, `(y, η)` is
exact on `V₂` for `μ₂`, `f : C(X₁ × X₂, 𝕜)` is `(μ₁.prod μ₂)`-integrable, each slice
`b ↦ f (x l, b)` lies in `V₂`, and `g ∈ V₁` equals `a ↦ ∫ b, f (a, b) ∂μ₂`, then the product rule
integrates `f` exactly. -/
theorem integral_prod_eq_sum_of_isExactQuadrature
    (h₁ : IsExactQuadrature μ₁ V₁ x ω) (h₂ : IsExactQuadrature μ₂ V₂ y η)
    {f : C(X₁ × X₂, 𝕜)} (hf_int : Integrable f (μ₁.prod μ₂))
    (hf_slice : ∀ l : ι₁, (⟨fun b ↦ f (x l, b),
      f.continuous.comp (continuous_const.prodMk continuous_id)⟩ : C(X₂, 𝕜)) ∈ V₂)
    {g : C(X₁, 𝕜)} (hg : g ∈ V₁) (hfg : ∀ a : X₁, g a = ∫ b, f (a, b) ∂μ₂) :
    ∑ p : ι₁ × ι₂, ((ω p.1 * η p.2 : ℝ) : 𝕜) * f (x p.1, y p.2) = ∫ z, f z ∂(μ₁.prod μ₂) := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ l : ι₁,
      ∑ m : ι₂, ((ω l * η m : ℝ) : 𝕜) * f (x l, y m) = (ω l : 𝕜) * g (x l) := fun l ↦ by
    have h2l := h₂ _ (hf_slice l); simp only [ContinuousMap.coe_mk] at h2l
    rw [hfg (x l), ← h2l, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [RCLike.ofReal_mul, mul_assoc]
  simp_rw [hinner]; rw [h₁ g hg, integral_prod _ hf_int]
  exact integral_congr_ae (Filter.Eventually.of_forall hfg)

/-- **Product Quadrature Exactness**: the product of exact rules on `V₁` and `V₂` is exact on any
subspace `W : Submodule 𝕜 C(X₁ × X₂, 𝕜)` of `(μ₁.prod μ₂)`-integrable functions whose horizontal
and vertical slices belong to `V₁` and `V₂` respectively. -/
theorem isExactQuadrature_prod {W : Submodule 𝕜 C(X₁ × X₂, 𝕜)}
    (h₁ : IsExactQuadrature μ₁ V₁ x ω) (h₂ : IsExactQuadrature μ₂ V₂ y η)
    (hW_int : ∀ f ∈ W, Integrable f (μ₁.prod μ₂))
    (hW_left : ∀ f ∈ W, ∀ b : X₂, (⟨fun a ↦ f (a, b),
      f.continuous.comp (continuous_id.prodMk continuous_const)⟩ : C(X₁, 𝕜)) ∈ V₁)
    (hW_right : ∀ f ∈ W, ∀ a : X₁, (⟨fun b ↦ f (a, b),
      f.continuous.comp (continuous_const.prodMk continuous_id)⟩ : C(X₂, 𝕜)) ∈ V₂) :
    IsExactQuadrature (μ₁.prod μ₂) W (fun p : ι₁ × ι₂ ↦ (x p.1, y p.2))
      (fun p : ι₁ × ι₂ ↦ ω p.1 * η p.2) := fun f hf ↦ by
  let g : C(X₁, 𝕜) := ∑ m : ι₂, (η m : 𝕜) • (⟨fun a ↦ f (a, y m),
    f.continuous.comp (continuous_id.prodMk continuous_const)⟩ : C(X₁, 𝕜))
  have hg : g ∈ V₁ := Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (hW_left f hf (y m))
  have hfg : ∀ a : X₁, g a = ∫ b, f (a, b) ∂μ₂ := fun a ↦ by
    simpa only [g, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, ContinuousMap.coe_mk] using h₂ _ (hW_right f hf a)
  exact integral_prod_eq_sum_of_isExactQuadrature h₁ h₂ (hW_int f hf)
    (fun l ↦ hW_right f hf (x l)) hg hfg

end ProductQuadrature

/-! ### Cardinality lower bound for quadratically exact rules -/

section CardinalityLowerBound

variable {X 𝕜 ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [RCLike 𝕜] [Fintype ι]
  {μ : Measure X} [μ.IsOpenPosMeasure] {V : Submodule 𝕜 C(X, 𝕜)} [FiniteDimensional 𝕜 V]
  {nodes : ι → X} {weights : ι → ℝ}

/-- **Quadrature Cardinality Lower Bound**: if `μ` has full support (`[μ.IsOpenPosMeasure]`),
`V : Submodule 𝕜 C(X, 𝕜)` is finite-dimensional, and `(nodes, weights)` integrates `f * star f`
exactly for every `f ∈ V` (with `‖f ·‖ ^ 2` integrable), then
`Module.finrank 𝕜 V ≤ Fintype.card ι`. -/
theorem finrank_le_card_of_exact_mul (hint : ∀ f ∈ V, Integrable (fun x ↦ ‖f x‖ ^ 2) μ)
    (hexact : ∀ f ∈ V,
      ∑ i, (weights i : 𝕜) * (f (nodes i) * star (f (nodes i))) = ∫ x, f x * star (f x) ∂μ) :
    Module.finrank 𝕜 V ≤ Fintype.card ι := by
  by_contra hlt; push Not at hlt
  let ev : V →ₗ[𝕜] (ι → 𝕜) :=
    { toFun := fun f i ↦ (f : C(X, 𝕜)) (nodes i), map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  have hrank : Module.finrank 𝕜 (ι → 𝕜) < Module.finrank 𝕜 V := by
    simpa [Module.finrank_pi] using hlt
  obtain ⟨f, hf_ker, hf_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := ev) hrank)
  have hf_vanish : ∀ i : ι, (f : C(X, 𝕜)) (nodes i) = 0 := congrFun (LinearMap.mem_ker.mp hf_ker)
  have hsum_zero : ∫ x, (f : C(X, 𝕜)) x * star ((f : C(X, 𝕜)) x) ∂μ = 0 := by
    rw [← hexact f.val f.property]; exact Finset.sum_eq_zero fun i _ ↦ by simp [hf_vanish i]
  have hnorm_eq : (fun x ↦ (f : C(X, 𝕜)) x * star ((f : C(X, 𝕜)) x)) =
      fun x ↦ ((‖(f : C(X, 𝕜)) x‖ ^ 2 : ℝ) : 𝕜) :=
    funext fun x ↦ by rw [RCLike.star_def, RCLike.mul_conj]; push_cast; rfl
  rw [hnorm_eq, integral_ofReal] at hsum_zero
  have hae : (fun x ↦ ‖(f : C(X, 𝕜)) x‖ ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) (hint f.val f.property)).mp (by
      simpa using hsum_zero)
  have hzero : (fun x ↦ ‖(f : C(X, 𝕜)) x‖ ^ 2) = 0 :=
    μ.eq_of_ae_eq hae ((f : C(X, 𝕜)).continuous.norm.pow 2) continuous_const
  exact hf_ne (by
    ext x; have hx := congrFun hzero x
    simp only [Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero] at hx; exact hx)

/-- **Compact Cardinality Lower Bound via `IsExactQuadrature`**: on a compact
`OpensMeasurableSpace` with a finite open-positive measure, if `(nodes, weights)` is exact on a
subspace `W` containing `f * star f` for all `f ∈ V`, then `Module.finrank 𝕜 V ≤ Fintype.card ι`. -/
theorem finrank_le_card_of_isExactQuadrature_mul [CompactSpace X] [OpensMeasurableSpace X]
    [IsFiniteMeasure μ] {W : Submodule 𝕜 C(X, 𝕜)}
    (hW : ∀ f ∈ V, f * star f ∈ W) (hexact : IsExactQuadrature μ W nodes weights) :
    Module.finrank 𝕜 V ≤ Fintype.card ι :=
  finrank_le_card_of_exact_mul
    (fun f _ ↦ integrable_of_continuous_compact (⟨fun x ↦ ‖f x‖ ^ 2, f.continuous.norm.pow 2⟩))
    (fun f hf ↦ by simpa using hexact (f * star f) (hW f hf))

end CardinalityLowerBound

/-! ### Non-vacuity and sharpness witnesses on `[0, 1]` -/

section Witnesses

private noncomputable abbrev unitIntervalMeasure : Measure (Set.Icc (0 : ℝ) 1) :=
  Measure.comap Subtype.val volume

private abbrev unitIntervalCoord : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨Subtype.val, continuous_subtypeVal⟩

private lemma integral_unitInterval_eq_interval (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (g : ℝ → ℝ)
    (hfg : ∀ x : Set.Icc (0 : ℝ) 1, f x = g x) :
    ∫ x, f x ∂unitIntervalMeasure = ∫ t in (0 : ℝ)..1, g t := by
  have h1 : ∫ x, f x ∂unitIntervalMeasure = ∫ t in Set.Icc (0 : ℝ) 1, g t := by
    simpa [unitIntervalMeasure, hfg] using
      integral_subtype_comap (μ := (volume : Measure ℝ)) (s := Set.Icc (0 : ℝ) 1)
        measurableSet_Icc g
  rw [h1, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

private lemma integrable_unitInterval_gen :
    ∀ f ∈ ({(1 : C(Set.Icc (0 : ℝ) 1, ℝ)), unitIntervalCoord} : Set C(Set.Icc (0 : ℝ) 1, ℝ)),
      Integrable f unitIntervalMeasure := by
  have : IsFiniteMeasure unitIntervalMeasure := ⟨by
    rw [unitIntervalMeasure,
      MeasurableEmbedding.comap_apply (MeasurableEmbedding.subtypeVal measurableSet_Icc)]
    simp only [Set.image_univ, Subtype.range_coe_subtype]
    change volume (Set.Icc (0 : ℝ) 1) < ⊤; rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  intro f _; exact integrable_of_continuous_compact f

/-- **Positive non-vacuity witness**: on `[Nontrivial]` `Set.Icc (0 : ℝ) 1` with Lebesgue
probability measure, the 1-node midpoint rule `(1/2, 1)` is exact on `span {1, id}`. -/
theorem isExactQuadrature_midpoint_Icc :
    IsExactQuadrature (Measure.comap Subtype.val (volume : Measure ℝ))
      (Submodule.span ℝ {(1 : C(Set.Icc (0 : ℝ) 1, ℝ)), ⟨Subtype.val, continuous_subtypeVal⟩})
      (fun _ : Fin 1 ↦ (⟨1 / 2, by norm_num⟩ : Set.Icc (0 : ℝ) 1))
      (fun _ : Fin 1 ↦ (1 : ℝ)) := by
  rw [isExactQuadrature_span_iff integrable_unitInterval_gen]; rintro f (rfl | rfl)
  · rw [integral_unitInterval_eq_interval 1 (fun _ ↦ 1) (fun _ ↦ rfl)]; simp
  · rw [integral_unitInterval_eq_interval unitIntervalCoord (fun t ↦ t) (fun _ ↦ rfl),
      integral_id]; simp

/-- **Negative non-vacuity witness (empty rule)**: `0` nodes fail exactness on `span {1, id}` over
`Set.Icc (0 : ℝ) 1`. -/
theorem not_isExactQuadrature_empty_Icc :
    ¬ IsExactQuadrature (Measure.comap Subtype.val (volume : Measure ℝ))
      (Submodule.span ℝ {(1 : C(Set.Icc (0 : ℝ) 1, ℝ)), ⟨Subtype.val, continuous_subtypeVal⟩})
      (Fin.elim0 : Fin 0 → Set.Icc (0 : ℝ) 1) (Fin.elim0 : Fin 0 → ℝ) := fun h ↦ by
  have h1 := h 1 (Submodule.subset_span (Set.mem_insert _ _))
  rw [integral_unitInterval_eq_interval 1 (fun _ ↦ 1) (fun _ ↦ rfl)] at h1; simp at h1

/-- **Negative non-vacuity witness (mislocated node)**: the unit-weight rule at `0` fails
`IsExactQuadrature` on `span {1, id}` over `Set.Icc (0 : ℝ) 1`. -/
theorem not_isExactQuadrature_endpoint_Icc :
    ¬ IsExactQuadrature (Measure.comap Subtype.val (volume : Measure ℝ))
      (Submodule.span ℝ {(1 : C(Set.Icc (0 : ℝ) 1, ℝ)), ⟨Subtype.val, continuous_subtypeVal⟩})
      (fun _ : Fin 1 ↦ (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1))
      (fun _ : Fin 1 ↦ (1 : ℝ)) := fun h ↦ by
  have hid := h unitIntervalCoord
    (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  rw [integral_unitInterval_eq_interval unitIntervalCoord (fun t ↦ t) (fun _ ↦ rfl),
    integral_id] at hid
  norm_num at hid

/-- **Signed-weight sharpness witness**: the 3-node rule at `(0, 1/2, 1)` with weights `(-1, 3, -1)`
is exact on `span {1, id}` over `Set.Icc (0 : ℝ) 1` despite negative weights. -/
theorem isExactQuadrature_signed_Icc :
    IsExactQuadrature (Measure.comap Subtype.val (volume : Measure ℝ))
      (Submodule.span ℝ {(1 : C(Set.Icc (0 : ℝ) 1, ℝ)), ⟨Subtype.val, continuous_subtypeVal⟩})
      (![(⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1), ⟨1 / 2, by norm_num⟩, ⟨1, by norm_num⟩])
      (![(-1 : ℝ), 3, -1]) := by
  rw [isExactQuadrature_span_iff integrable_unitInterval_gen]; rintro f (rfl | rfl)
  · rw [integral_unitInterval_eq_interval 1 (fun _ ↦ 1) (fun _ ↦ rfl)]
    simp [Fin.sum_univ_three]; norm_num
  · rw [integral_unitInterval_eq_interval unitIntervalCoord (fun t ↦ t) (fun _ ↦ rfl), integral_id]
    simp [Fin.sum_univ_three]; norm_num

/-- **Quadratic-exactness barrier witness**: the 1-node midpoint rule on `Set.Icc (0 : ℝ) 1` fails
to integrate `f * f` for all `f ∈ span {1, id}`, witnessing the sharpness of
`Quadrature.finrank_le_card_of_exact_mul`. -/
theorem not_exact_mul_midpoint_Icc :
    ¬ ∀ f ∈ Submodule.span ℝ
        {(1 : C(Set.Icc (0 : ℝ) 1, ℝ)), ⟨Subtype.val, continuous_subtypeVal⟩},
      ∑ _ : Fin 1, (1 : ℝ) *
        (f (⟨1 / 2, by norm_num⟩ : Set.Icc (0 : ℝ) 1) *
          f (⟨1 / 2, by norm_num⟩ : Set.Icc (0 : ℝ) 1)) =
        ∫ x, f x * f x ∂(Measure.comap Subtype.val (volume : Measure ℝ)) := fun h ↦ by
  let f : C(Set.Icc (0 : ℝ) 1, ℝ) := unitIntervalCoord - (1 / 2 : ℝ) • 1
  have hq := h f (Submodule.sub_mem _
    (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))))
  have hval : f ⟨1 / 2, by norm_num⟩ = 0 := by simp [f]
  have hint : ∫ x, f x * f x ∂unitIntervalMeasure = 1 / 12 := by
    change ∫ x, (f * f) x ∂unitIntervalMeasure = 1 / 12
    rw [integral_unitInterval_eq_interval (f * f) (fun t ↦ t ^ 2 - t + 1 / 4) (fun x ↦ by
      simp only [mul_apply, f, sub_apply, smul_apply,
        one_apply, ContinuousMap.coe_mk, smul_eq_mul, mul_one]; ring),
      intervalIntegral.integral_add (f := fun t : ℝ ↦ t ^ 2 - t) (g := fun _ ↦ (1 / 4 : ℝ))
        (((continuous_pow 2).sub continuous_id).intervalIntegrable 0 1)
        (continuous_const.intervalIntegrable 0 1),
      intervalIntegral.integral_sub (f := fun t : ℝ ↦ t ^ 2) (g := fun t : ℝ ↦ t)
        ((continuous_pow 2).intervalIntegrable 0 1) (continuous_id.intervalIntegrable 0 1),
      integral_pow, integral_id]
    norm_num
  rw [hval, hint] at hq; norm_num at hq

end Witnesses

end Quadrature

end
