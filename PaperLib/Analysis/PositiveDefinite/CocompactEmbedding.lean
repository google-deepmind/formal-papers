module

public import PaperLib.Analysis.PositiveDefinite.KernelTensorPower
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

import PaperLib.Analysis.PositiveDefinite.AnalyticClosure
import TauCeti.Analysis.Bochner.Gaussian.Basic
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Continuous Embeddings of Reproducing Kernel Hilbert Spaces into $C_0(X, V)$

This module establishes universe-polymorphic continuous linear embeddings of vector-valued and
factored tensor-product reproducing kernel Hilbert spaces (`RKHS`) into spaces of continuous
functions vanishing at infinity (`ZeroAtInftyContinuousMap`, denoted `C₀(X, V)`), proved strictly
under standard Lean axioms:

1. **Vector-valued `RKHS` embedding into `C₀(X, V)`**:
   `RKHS.tendsto_cocompact_of_kerFun` proves that if the diagonal operator norm `‖kernel H x x‖`
   is uniformly bounded on `X` and every kernel section `y ↦ kernel H y x v` tends to `0` along
   `Filter.cocompact X`, then every `f : H` tends to `0` along `Filter.cocompact X`. Combining
   this with `RKHS.continuous_of_continuous_kernel` yields the map `RKHS.toZeroAtInfty` and the
   bundled injective continuous linear operator `RKHS.toZeroAtInftyCLM : H →L[𝕜] C₀(X, V)` with
   guarded supremum norm estimate `‖toZeroAtInftyCLM ...‖ ≤ √M` whenever `0 ≤ M` bounds
   `‖kernel H x x‖`.
2. **Factored product-kernel and tensor-product `RKHS` embeddings on `X × Y` (`CompactSpace Y`)**:
   when `Y` is compact, `Filter.cocompact (X × Y)` is the pullback of `Filter.cocompact X` along
   `Prod.fst`. Consequently, for a scalar `RKHS 𝕜 W (X × Y) 𝕜` whose kernel factors as
   `kernel W p q 1 = k₁ p.1 q.1 * k₂ p.2 q.2` with `k₁` continuous, diagonal-bounded, and
   vanishing along `Filter.cocompact X` in each row and `k₂` continuous on `Y × Y`,
   `RKHS.prodKernelToZeroAtInftyCLM` embeds `W` continuously and injectively into
   `C₀(X × Y, 𝕜)`. Specializing to `RKHS.TensorProdSpace H₁ H₂` and Kolmogorov realizations
   `Matrix.PosSemidef.KolmogorovSpace` yields `RKHS.tensorProdToZeroAtInftyCLM` and
   `RKHS.ofKernelProdToZeroAtInftyCLM`.
3. **Concrete positive and sharpness witnesses**:
   on `ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`, the tensor-product RKHS of the
   Gaussian kernel `exp (-‖x - y‖ ^ 2)` on `ℝ` and the spherical exponential kernel
   `exp ⟪u, v⟫_ℝ` on the unit circle embeds continuously and injectively into `C₀` (demonstrated
   by an example), whereas the constant-one kernel on `ℝ` is positive semidefinite, continuous,
   and bounded, yet its reproducing section at `0` fails to vanish along `Filter.cocompact ℝ`
   (`RKHS.constOne_real_not_tendsto_cocompact`).

## Main declarations

* `RKHS.tendsto_cocompact_of_kerFun`
* `RKHS.toZeroAtInfty`, `RKHS.toZeroAtInfty_def`, `RKHS.toZeroAtInfty_apply`
* `RKHS.toZeroAtInftyCLM`, `RKHS.toZeroAtInftyCLM_def`, `RKHS.toZeroAtInftyCLM_apply`,
  `RKHS.toZeroAtInftyCLM_injective`, `RKHS.norm_toZeroAtInftyCLM_apply_le`,
  `RKHS.norm_toZeroAtInftyCLM_le`
* `RKHS.prodKernelToZeroAtInftyCLM`, `RKHS.prodKernelToZeroAtInftyCLM_def`,
  `RKHS.prodKernelToZeroAtInftyCLM_apply`, `RKHS.prodKernelToZeroAtInftyCLM_injective`,
  `RKHS.norm_prodKernelToZeroAtInftyCLM_apply_le`, `RKHS.norm_prodKernelToZeroAtInftyCLM_le`
* `RKHS.tensorProdToZeroAtInftyCLM`, `RKHS.tensorProdToZeroAtInftyCLM_def`,
  `RKHS.tensorProdToZeroAtInftyCLM_apply`, `RKHS.tensorProdToZeroAtInftyCLM_injective`
* `RKHS.posSemidef_prod_mul`, `RKHS.ofKernelProdToZeroAtInftyCLM`,
  `RKHS.ofKernelProdToZeroAtInftyCLM_def`, `RKHS.ofKernelProdToZeroAtInftyCLM_apply`,
  `RKHS.ofKernelProdToZeroAtInftyCLM_injective`
* `RKHS.constOne_real_not_tendsto_cocompact`

## References

* Pierre-Louis Antonsanti, Joan Glaunès, Thomas Benseghir, Vincent Jugnon, Irène Kaltenmark,
  *Partial Matching in the Space of Varifolds*, arXiv:2103.12441 (2021) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Filter Topology
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix ZeroAtInfty

namespace RKHS

/-! ### 1. General Vector-Valued `RKHS` Embedding into `C₀(X, V)` -/

section VectorValued

variable {𝕜 X V H : Type*} [RCLike 𝕜] [TopologicalSpace X]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [RKHS 𝕜 H X V]

/-- If the diagonal operator norm `‖kernel H x x‖` is uniformly bounded on `X` and every
reproducing kernel section `y ↦ kernel H y x v` vanishes along `Filter.cocompact X`, then every
function `f : H` vanishes along `Filter.cocompact X`. -/
theorem tendsto_cocompact_of_kerFun
    (hbdd : ∃ M : ℝ, ∀ x : X, ‖kernel H x x‖ ≤ M)
    (hzero : ∀ (x : X) (v : V), Tendsto (fun y : X ↦ kernel H y x v) (cocompact X) (𝓝 0))
    (f : H) :
    Tendsto f (cocompact X) (𝓝 0) := by
  obtain ⟨M, hM⟩ := hbdd
  set C : ℝ := √(max 0 M)
  have hC_nonneg : 0 ≤ C := Real.sqrt_nonneg _
  have hC1_pos : 0 < C + 1 := by linarith
  have hsqrt_le (y : X) : √‖kernel H y y‖ ≤ C :=
    Real.sqrt_le_sqrt ((hM y).trans (le_max_right 0 M))
  let S : Submodule 𝕜 H :=
    { carrier := {g : H | Tendsto g (cocompact X) (𝓝 0)}
      zero_mem' := by
        rw [Set.mem_ofPred_eq, coe_zero, Pi.zero_def]
        exact tendsto_const_nhds
      add_mem' := fun {g₁ g₂} hg₁ hg₂ ↦ by
        rw [Set.mem_ofPred_eq, coe_add]
        simpa only [Pi.add_def, add_zero] using hg₁.add hg₂
      smul_mem' := fun c {g} hg ↦ by
        rw [Set.mem_ofPred_eq, coe_smul]
        simpa only [Pi.smul_def, smul_zero] using hg.const_smul c }
  have hS_closed : IsClosed (S : Set H) := by
    rw [← closure_subset_iff_isClosed]
    intro g hg
    rw [Metric.mem_closure_iff] at hg
    change Tendsto g (cocompact X) (𝓝 0)
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hδ : 0 < ε / (2 * (C + 1)) := div_pos hε (mul_pos two_pos hC1_pos)
    obtain ⟨h, hhS, hdist⟩ := hg (ε / (2 * (C + 1))) hδ
    rw [dist_comm, dist_eq_norm] at hdist
    have hh0 : ∀ᶠ y in cocompact X, dist (h y) 0 < ε / 2 :=
      Metric.tendsto_nhds.mp hhS (ε / 2) (half_pos hε)
    filter_upwards [hh0] with y hy
    rw [dist_zero_right] at hy ⊢
    have hsub : ‖(h - g) y‖ < ε / 2 := by
      calc ‖(h - g) y‖ ≤ ‖h - g‖ * √‖kernel H y y‖ := norm_apply_le (h - g) y
        _ ≤ ‖h - g‖ * C := mul_le_mul_of_nonneg_left (hsqrt_le y) (norm_nonneg _)
        _ ≤ ‖h - g‖ * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ < (ε / (2 * (C + 1))) * (C + 1) := mul_lt_mul_of_pos_right hdist hC1_pos
        _ = ε / 2 := by field_simp [ne_of_gt hC1_pos]
    have heq : g y = h y - (h - g) y := by simp [coe_sub]
    rw [heq]
    exact (norm_sub_le _ _).trans_lt ((add_lt_add hy hsub).trans_eq (add_halves ε))
  have hspan : Submodule.span 𝕜 {kerFun H x v | (x : X) (v : V)} ≤ S := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, v, rfl⟩
    change Tendsto (fun y : X ↦ kerFun H x v y) (cocompact X) (𝓝 0)
    simpa only [kerFun_apply] using hzero x v
  have htc : (Submodule.span 𝕜 {kerFun H x v | (x : X) (v : V)}).topologicalClosure ≤ S :=
    (Submodule.span 𝕜 _).topologicalClosure_minimal hspan hS_closed
  rw [kerFun_dense] at htc
  exact htc trivial

/-- Realization of an element `f` of a vector-valued reproducing kernel Hilbert space `H` as an
element of `C₀(X, V)` when `kernel H` is continuous on `X × X`, bounded on the diagonal, and has
sections vanishing along `Filter.cocompact X`. -/
def toZeroAtInfty
    (hcont : Continuous (fun p : X × X ↦ kernel H p.1 p.2))
    (hbdd : ∃ M : ℝ, ∀ x : X, ‖kernel H x x‖ ≤ M)
    (hzero : ∀ (x : X) (v : V), Tendsto (fun y : X ↦ kernel H y x v) (cocompact X) (𝓝 0))
    (f : H) : C₀(X, V) :=
  ⟨⟨f, continuous_of_continuous_kernel hcont f⟩, tendsto_cocompact_of_kerFun hbdd hzero f⟩

/-- Unapplied unfolding equation for `RKHS.toZeroAtInfty`. -/
theorem toZeroAtInfty_def
    (hcont : Continuous (fun p : X × X ↦ kernel H p.1 p.2))
    (hbdd : ∃ M : ℝ, ∀ x : X, ‖kernel H x x‖ ≤ M)
    (hzero : ∀ (x : X) (v : V), Tendsto (fun y : X ↦ kernel H y x v) (cocompact X) (𝓝 0)) :
    toZeroAtInfty hcont hbdd hzero = fun f : H ↦
      ⟨⟨f, continuous_of_continuous_kernel hcont f⟩,
        tendsto_cocompact_of_kerFun hbdd hzero f⟩ := by
  rfl

/-- Pointwise evaluation of `RKHS.toZeroAtInfty` agrees with RKHS function evaluation. -/
@[simp, grind =]
theorem toZeroAtInfty_apply
    (hcont : Continuous (fun p : X × X ↦ kernel H p.1 p.2))
    (hbdd : ∃ M : ℝ, ∀ x : X, ‖kernel H x x‖ ≤ M)
    (hzero : ∀ (x : X) (v : V), Tendsto (fun y : X ↦ kernel H y x v) (cocompact X) (𝓝 0))
    (f : H) (x : X) :
    toZeroAtInfty hcont hbdd hzero f x = f x := by
  rfl

private def toZeroAtInftyLM
    (hcont : Continuous (fun p : X × X ↦ kernel H p.1 p.2))
    (hbdd : ∃ M : ℝ, ∀ x : X, ‖kernel H x x‖ ≤ M)
    (hzero : ∀ (x : X) (v : V), Tendsto (fun y : X ↦ kernel H y x v) (cocompact X) (𝓝 0)) :
    H →ₗ[𝕜] C₀(X, V) where
  toFun := toZeroAtInfty hcont hbdd hzero
  map_add' f g := by ext x; simp [coe_add]
  map_smul' c f := by ext x; simp [coe_smul]

/-- Continuous linear embedding `H →L[𝕜] C₀(X, V)` of a vector-valued reproducing kernel Hilbert
space with continuous, diagonal-bounded kernel whose sections vanish at infinity. -/
def toZeroAtInftyCLM
    (hcont : Continuous (fun p : X × X ↦ kernel H p.1 p.2))
    (hbdd : ∃ M : ℝ, ∀ x : X, ‖kernel H x x‖ ≤ M)
    (hzero : ∀ (x : X) (v : V), Tendsto (fun y : X ↦ kernel H y x v) (cocompact X) (𝓝 0)) :
    H →L[𝕜] C₀(X, V) :=
  (toZeroAtInftyLM hcont hbdd hzero).mkContinuous √(max 0 hbdd.choose) fun f ↦ by
    refine (ZeroAtInftyContinuousMap.norm_le
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f))).mpr fun x ↦ ?_
    change ‖f x‖ ≤ √(max 0 hbdd.choose) * ‖f‖
    rw [mul_comm]
    exact (norm_apply_le f x).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt ((hbdd.choose_spec x).trans (le_max_right 0 _))) (norm_nonneg f))

/-- Coercion of `RKHS.toZeroAtInftyCLM` to a function equals `RKHS.toZeroAtInfty`. -/
theorem toZeroAtInftyCLM_def
    (hcont : Continuous (fun p : X × X ↦ kernel H p.1 p.2))
    (hbdd : ∃ M : ℝ, ∀ x : X, ‖kernel H x x‖ ≤ M)
    (hzero : ∀ (x : X) (v : V), Tendsto (fun y : X ↦ kernel H y x v) (cocompact X) (𝓝 0)) :
    ⇑(toZeroAtInftyCLM hcont hbdd hzero) = toZeroAtInfty hcont hbdd hzero := by
  ext f x
  rfl

/-- Pointwise evaluation of `RKHS.toZeroAtInftyCLM` agrees with RKHS function evaluation. -/
@[simp, grind =]
theorem toZeroAtInftyCLM_apply
    (hcont : Continuous (fun p : X × X ↦ kernel H p.1 p.2))
    (hbdd : ∃ M : ℝ, ∀ x : X, ‖kernel H x x‖ ≤ M)
    (hzero : ∀ (x : X) (v : V), Tendsto (fun y : X ↦ kernel H y x v) (cocompact X) (𝓝 0))
    (f : H) (x : X) :
    toZeroAtInftyCLM hcont hbdd hzero f x = f x := by
  rfl

/-- The canonical continuous linear map `RKHS.toZeroAtInftyCLM` is injective. -/
theorem toZeroAtInftyCLM_injective
    (hcont : Continuous (fun p : X × X ↦ kernel H p.1 p.2))
    (hbdd : ∃ M : ℝ, ∀ x : X, ‖kernel H x x‖ ≤ M)
    (hzero : ∀ (x : X) (v : V), Tendsto (fun y : X ↦ kernel H y x v) (cocompact X) (𝓝 0)) :
    Function.Injective (toZeroAtInftyCLM hcont hbdd hzero) := by
  intro f g hfg
  exact RKHS.ext fun x ↦ by
    simpa only [toZeroAtInftyCLM_apply] using DFunLike.congr_fun hfg x

/-- Quantitative supremum-norm bound `‖toZeroAtInftyCLM ... f‖ ≤ √M * ‖f‖` for any nonnegative
uniform diagonal bound `0 ≤ M` on `‖kernel H x x‖`. -/
theorem norm_toZeroAtInftyCLM_apply_le
    (hcont : Continuous (fun p : X × X ↦ kernel H p.1 p.2))
    (hbdd : ∃ M : ℝ, ∀ x : X, ‖kernel H x x‖ ≤ M)
    (hzero : ∀ (x : X) (v : V), Tendsto (fun y : X ↦ kernel H y x v) (cocompact X) (𝓝 0))
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ x : X, ‖kernel H x x‖ ≤ M) (f : H) :
    ‖toZeroAtInftyCLM hcont hbdd hzero f‖ ≤ √M * ‖f‖ := by
  have hrhs : 0 ≤ √M * ‖f‖ := mul_nonneg (Real.sqrt_nonneg M) (norm_nonneg f)
  refine (ZeroAtInftyContinuousMap.norm_le hrhs).mpr fun x ↦ ?_
  rw [toZeroAtInftyCLM_apply, ← sq_le_sq₀ (norm_nonneg _) hrhs]
  calc ‖f x‖ ^ 2 ≤ (‖f‖ * √‖kernel H x x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le f x) 2
    _ = ‖kernel H x x‖ * ‖f‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (norm_nonneg _), mul_comm]
    _ ≤ M * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_right (hM x) (sq_nonneg _)
    _ = (√M * ‖f‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hM₀]

/-- Operator-norm bound `‖toZeroAtInftyCLM ...‖ ≤ √M` for any nonnegative uniform diagonal bound
`0 ≤ M` on `‖kernel H x x‖`. -/
theorem norm_toZeroAtInftyCLM_le
    (hcont : Continuous (fun p : X × X ↦ kernel H p.1 p.2))
    (hbdd : ∃ M : ℝ, ∀ x : X, ‖kernel H x x‖ ≤ M)
    (hzero : ∀ (x : X) (v : V), Tendsto (fun y : X ↦ kernel H y x v) (cocompact X) (𝓝 0))
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ x : X, ‖kernel H x x‖ ≤ M) :
    ‖toZeroAtInftyCLM hcont hbdd hzero‖ ≤ √M :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg M)
    (norm_toZeroAtInftyCLM_apply_le hcont hbdd hzero hM₀ hM)

end VectorValued

/-! ### 2. Scalar Factored Product-Kernel and Tensor-Product Embeddings (`CompactSpace Y`) -/

section ProductKernel

private lemma clm_scalar_eq_smul_id {𝕜 : Type*} [RCLike 𝕜] (L : 𝕜 →L[𝕜] 𝕜) :
    L = (L 1) • ContinuousLinearMap.id 𝕜 𝕜 := by
  apply ContinuousLinearMap.ext
  intro z
  calc L z = L (z • (1 : 𝕜)) := by rw [smul_eq_mul, mul_one]
    _ = z • L 1 := L.map_smul z 1
    _ = (L 1) * z := by rw [smul_eq_mul, mul_comm]
    _ = ((L 1) • ContinuousLinearMap.id 𝕜 𝕜) z := rfl

private lemma norm_clm_scalar_eq_norm_apply_one {𝕜 : Type*} [RCLike 𝕜] (L : 𝕜 →L[𝕜] 𝕜) :
    ‖L‖ = ‖L 1‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound L (norm_nonneg _) fun z ↦ ?_) ?_
  · rw [clm_scalar_eq_smul_id L]
    simp [norm_mul]
  · simpa only [norm_one, mul_one] using L.le_opNorm (1 : 𝕜)

private lemma kernel_scalar_conj_symm {𝕜 Z W : Type*} [RCLike 𝕜]
    [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [CompleteSpace W] [RKHS 𝕜 W Z 𝕜]
    (p q : Z) :
    kernel W q p 1 = conj (kernel W p q 1) := by
  have h1 : ⟪kernel W p q (1 : 𝕜), (1 : 𝕜)⟫_𝕜 = conj (kernel W p q (1 : 𝕜)) := by
    simp [RCLike.inner_apply]
  have h2 : ⟪kernel W q p (1 : 𝕜), (1 : 𝕜)⟫_𝕜 = conj (kernel W q p (1 : 𝕜)) := by
    simp [RCLike.inner_apply]
  have h3 : conj (kernel W p q (1 : 𝕜)) = conj (conj (kernel W q p (1 : 𝕜))) :=
    calc conj (kernel W p q (1 : 𝕜))
      _ = ⟪kernel W p q (1 : 𝕜), (1 : 𝕜)⟫_𝕜 := h1.symm
      _ = ⟪kerFun W q (1 : 𝕜), kerFun W p (1 : 𝕜)⟫_𝕜 := kernel_inner W p q (1 : 𝕜) (1 : 𝕜)
      _ = conj ⟪kerFun W p (1 : 𝕜), kerFun W q (1 : 𝕜)⟫_𝕜 :=
        (inner_conj_symm (kerFun W q (1 : 𝕜)) (kerFun W p (1 : 𝕜))).symm
      _ = conj ⟪kernel W q p (1 : 𝕜), (1 : 𝕜)⟫_𝕜 :=
        congrArg conj (kernel_inner W q p (1 : 𝕜) (1 : 𝕜)).symm
      _ = conj (conj (kernel W q p (1 : 𝕜))) := congrArg conj h2
  simpa only [RingHomCompTriple.comp_apply, RingHom.id_apply] using h3.symm

private lemma cocompact_prod_eq_comap_fst {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y] :
    cocompact (X × Y) = comap Prod.fst (cocompact X) := by
  rw [← Filter.coprod_cocompact, Filter.cocompact_eq_bot (X := Y), Filter.coprod]
  simp

private lemma tendsto_mul_cocompact_prod_of_compact {𝕜 X Y : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    {g₁ : X → 𝕜} {g₂ : Y → 𝕜}
    (hg₁ : Tendsto g₁ (cocompact X) (𝓝 0))
    (hg₂ : ∃ C : ℝ, ∀ y : Y, ‖g₂ y‖ ≤ C) :
    Tendsto (fun p : X × Y ↦ g₁ p.1 * g₂ p.2) (cocompact (X × Y)) (𝓝 0) := by
  obtain ⟨C, hC⟩ := hg₂
  rw [cocompact_prod_eq_comap_fst, tendsto_zero_iff_norm_tendsto_zero]
  have hfst : Tendsto (fun p : X × Y ↦ ‖g₁ p.1‖) (comap Prod.fst (cocompact X)) (𝓝 0) :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hg₁).comp tendsto_comap
  have h0 : Tendsto (fun p : X × Y ↦ ‖g₁ p.1‖ * max C 0)
      (comap Prod.fst (cocompact X)) (𝓝 0) := by
    simpa only [zero_mul] using hfst.mul_const (max C 0)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) h0
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hC p.2).trans (le_max_left C 0)) (norm_nonneg _)

variable {𝕜 X Y : Type*} [RCLike 𝕜] [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]

section ProdRKHS

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [CompleteSpace W]
  [RKHS 𝕜 W (X × Y) 𝕜]

omit [CompactSpace Y] in
private lemma continuous_kernel_of_prod {k₁ : X → X → 𝕜} {k₂ : Y → Y → 𝕜}
    (hker : ∀ p q : X × Y, kernel W p q 1 = k₁ p.1 q.1 * k₂ p.2 q.2)
    (hcont₁ : Continuous (Function.uncurry k₁))
    (hcont₂ : Continuous (Function.uncurry k₂)) :
    Continuous (fun pq : (X × Y) × (X × Y) ↦ kernel W pq.1 pq.2) := by
  have hscalar : Continuous (fun pq : (X × Y) × (X × Y) ↦ kernel W pq.1 pq.2 1) := by
    have heq : (fun pq : (X × Y) × (X × Y) ↦ kernel W pq.1 pq.2 1) =
        fun pq ↦ Function.uncurry k₁ (pq.1.1, pq.2.1) * Function.uncurry k₂ (pq.1.2, pq.2.2) := by
      ext pq
      exact hker pq.1 pq.2
    rw [heq]
    exact (hcont₁.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd))).mul
      (hcont₂.comp ((continuous_snd.comp continuous_fst).prodMk
        (continuous_snd.comp continuous_snd)))
  have hop : (fun pq : (X × Y) × (X × Y) ↦ kernel W pq.1 pq.2) =
      fun pq ↦ (kernel W pq.1 pq.2 1) • ContinuousLinearMap.id 𝕜 𝕜 := by
    funext pq
    exact clm_scalar_eq_smul_id (kernel W pq.1 pq.2)
  rw [hop]
  exact hscalar.smul continuous_const

omit [TopologicalSpace X] in
private lemma exists_diag_bound_of_prod {k₁ : X → X → 𝕜} {k₂ : Y → Y → 𝕜}
    (hker : ∀ p q : X × Y, kernel W p q 1 = k₁ p.1 q.1 * k₂ p.2 q.2)
    (hbdd₁ : ∃ B₁ : ℝ, ∀ x : X, ‖k₁ x x‖ ≤ B₁)
    (hcont₂ : Continuous (Function.uncurry k₂)) :
    ∃ M : ℝ, ∀ p : X × Y, ‖kernel W p p‖ ≤ M := by
  obtain ⟨B₁, hB₁⟩ := hbdd₁
  have hdiag₂ : Continuous (fun y : Y ↦ k₂ y y) :=
    hcont₂.comp (continuous_id.prodMk continuous_id)
  obtain ⟨B₂, hB₂⟩ := isCompact_univ.exists_bound_of_continuousOn hdiag₂.continuousOn
  refine ⟨max 0 B₁ * max 0 B₂, fun p ↦ ?_⟩
  rw [norm_clm_scalar_eq_norm_apply_one, hker p p, norm_mul]
  exact mul_le_mul ((hB₁ p.1).trans (le_max_right 0 B₁))
    ((hB₂ p.2 trivial).trans (le_max_right 0 B₂)) (norm_nonneg _) (le_max_left 0 B₁)

private lemma tendsto_kernel_prod_cocompact {k₁ : X → X → 𝕜} {k₂ : Y → Y → 𝕜}
    (hker : ∀ p q : X × Y, kernel W p q 1 = k₁ p.1 q.1 * k₂ p.2 q.2)
    (hzero₁ : ∀ x : X, Tendsto (k₁ x) (cocompact X) (𝓝 0))
    (hcont₂ : Continuous (Function.uncurry k₂))
    (p : X × Y) (v : 𝕜) :
    Tendsto (fun p' : X × Y ↦ kernel W p' p v) (cocompact (X × Y)) (𝓝 0) := by
  have hrow₂ : Continuous (k₂ p.2) :=
    hcont₂.comp (continuous_const.prodMk continuous_id)
  obtain ⟨B₂, hB₂⟩ := isCompact_univ.exists_bound_of_continuousOn hrow₂.continuousOn
  have hg₁ : Tendsto (fun x' : X ↦ conj (k₁ p.1 x')) (cocompact X) (𝓝 0) := by
    have hc : Tendsto (conj : 𝕜 → 𝕜) (𝓝 0) (𝓝 0) := by
      simpa only [map_zero] using RCLike.continuous_conj.tendsto (0 : 𝕜)
    exact hc.comp (hzero₁ p.1)
  have hg₂ : ∃ C : ℝ, ∀ y' : Y, ‖conj (k₂ p.2 y')‖ ≤ C :=
    ⟨B₂, fun y' ↦ by simpa only [RCLike.norm_conj] using hB₂ y' trivial⟩
  have h1 : Tendsto (fun p' : X × Y ↦ kernel W p' p 1) (cocompact (X × Y)) (𝓝 0) := by
    have heq : (fun p' : X × Y ↦ kernel W p' p 1) =
        fun p' : X × Y ↦ conj (k₁ p.1 p'.1) * conj (k₂ p.2 p'.2) := by
      ext p'
      rw [kernel_scalar_conj_symm, hker p p', map_mul]
    rw [heq]
    exact tendsto_mul_cocompact_prod_of_compact hg₁ hg₂
  have hv : (fun p' : X × Y ↦ kernel W p' p v) = fun p' : X × Y ↦ kernel W p' p 1 * v := by
    ext p'
    exact DFunLike.congr_fun (clm_scalar_eq_smul_id (kernel W p' p)) v
  rw [hv]
  simpa only [zero_mul] using h1.mul_const v

/-- Continuous linear embedding `W →L[𝕜] C₀(X × Y, 𝕜)` for any scalar reproducing kernel Hilbert
space `W` on `X × Y` (`CompactSpace Y`) whose kernel factors as
`kernel W p q 1 = k₁ p.1 q.1 * k₂ p.2 q.2` with `k₁` continuous, diagonal-bounded, and vanishing
along `Filter.cocompact X` in each row, and `k₂` continuous on `Y × Y`. -/
def prodKernelToZeroAtInftyCLM
    {k₁ : X → X → 𝕜} {k₂ : Y → Y → 𝕜}
    (hker : ∀ p q : X × Y, kernel W p q 1 = k₁ p.1 q.1 * k₂ p.2 q.2)
    (hcont₁ : Continuous (Function.uncurry k₁))
    (hbdd₁ : ∃ B₁ : ℝ, ∀ x : X, ‖k₁ x x‖ ≤ B₁)
    (hzero₁ : ∀ x : X, Tendsto (k₁ x) (cocompact X) (𝓝 0))
    (hcont₂ : Continuous (Function.uncurry k₂)) :
    W →L[𝕜] C₀(X × Y, 𝕜) :=
  toZeroAtInftyCLM
    (continuous_kernel_of_prod hker hcont₁ hcont₂)
    (exists_diag_bound_of_prod hker hbdd₁ hcont₂)
    (tendsto_kernel_prod_cocompact hker hzero₁ hcont₂)

/-- Function-level characterization of `RKHS.prodKernelToZeroAtInftyCLM`. -/
theorem prodKernelToZeroAtInftyCLM_def
    {k₁ : X → X → 𝕜} {k₂ : Y → Y → 𝕜}
    (hker : ∀ p q : X × Y, kernel W p q 1 = k₁ p.1 q.1 * k₂ p.2 q.2)
    (hcont₁ : Continuous (Function.uncurry k₁))
    (hbdd₁ : ∃ B₁ : ℝ, ∀ x : X, ‖k₁ x x‖ ≤ B₁)
    (hzero₁ : ∀ x : X, Tendsto (k₁ x) (cocompact X) (𝓝 0))
    (hcont₂ : Continuous (Function.uncurry k₂))
    (f : W) :
    ⇑(prodKernelToZeroAtInftyCLM hker hcont₁ hbdd₁ hzero₁ hcont₂ f) = ⇑f := by
  rfl

/-- Pointwise evaluation of `RKHS.prodKernelToZeroAtInftyCLM` agrees with function evaluation in
`W`. -/
@[simp, grind =]
theorem prodKernelToZeroAtInftyCLM_apply
    {k₁ : X → X → 𝕜} {k₂ : Y → Y → 𝕜}
    (hker : ∀ p q : X × Y, kernel W p q 1 = k₁ p.1 q.1 * k₂ p.2 q.2)
    (hcont₁ : Continuous (Function.uncurry k₁))
    (hbdd₁ : ∃ B₁ : ℝ, ∀ x : X, ‖k₁ x x‖ ≤ B₁)
    (hzero₁ : ∀ x : X, Tendsto (k₁ x) (cocompact X) (𝓝 0))
    (hcont₂ : Continuous (Function.uncurry k₂))
    (f : W) (p : X × Y) :
    prodKernelToZeroAtInftyCLM hker hcont₁ hbdd₁ hzero₁ hcont₂ f p = f p := by
  rfl

/-- `RKHS.prodKernelToZeroAtInftyCLM` is injective. -/
theorem prodKernelToZeroAtInftyCLM_injective
    {k₁ : X → X → 𝕜} {k₂ : Y → Y → 𝕜}
    (hker : ∀ p q : X × Y, kernel W p q 1 = k₁ p.1 q.1 * k₂ p.2 q.2)
    (hcont₁ : Continuous (Function.uncurry k₁))
    (hbdd₁ : ∃ B₁ : ℝ, ∀ x : X, ‖k₁ x x‖ ≤ B₁)
    (hzero₁ : ∀ x : X, Tendsto (k₁ x) (cocompact X) (𝓝 0))
    (hcont₂ : Continuous (Function.uncurry k₂)) :
    Function.Injective (prodKernelToZeroAtInftyCLM hker hcont₁ hbdd₁ hzero₁ hcont₂) :=
  toZeroAtInftyCLM_injective _ _ _

/-- Quantitative supremum-norm bound for `RKHS.prodKernelToZeroAtInftyCLM` under nonnegative
diagonal bounds `B₁` on `k₁` and `B₂` on `k₂`. -/
theorem norm_prodKernelToZeroAtInftyCLM_apply_le
    {k₁ : X → X → 𝕜} {k₂ : Y → Y → 𝕜}
    (hker : ∀ p q : X × Y, kernel W p q 1 = k₁ p.1 q.1 * k₂ p.2 q.2)
    (hcont₁ : Continuous (Function.uncurry k₁))
    (hbdd₁ : ∃ B₁ : ℝ, ∀ x : X, ‖k₁ x x‖ ≤ B₁)
    (hzero₁ : ∀ x : X, Tendsto (k₁ x) (cocompact X) (𝓝 0))
    (hcont₂ : Continuous (Function.uncurry k₂))
    {B₁ B₂ : ℝ} (hB₁₀ : 0 ≤ B₁) (hB₁ : ∀ x : X, ‖k₁ x x‖ ≤ B₁)
    (hB₂₀ : 0 ≤ B₂) (hB₂ : ∀ y : Y, ‖k₂ y y‖ ≤ B₂) (f : W) :
    ‖prodKernelToZeroAtInftyCLM hker hcont₁ hbdd₁ hzero₁ hcont₂ f‖ ≤ √(B₁ * B₂) * ‖f‖ := by
  refine norm_toZeroAtInftyCLM_apply_le _ _ _ (mul_nonneg hB₁₀ hB₂₀) (fun p ↦ ?_) f
  rw [norm_clm_scalar_eq_norm_apply_one, hker p p, norm_mul]
  exact mul_le_mul (hB₁ p.1) (hB₂ p.2) (norm_nonneg _) hB₁₀

/-- Operator-norm bound `‖prodKernelToZeroAtInftyCLM ...‖ ≤ √(B₁ * B₂)` under nonnegative
diagonal bounds `B₁` on `k₁` and `B₂` on `k₂`. -/
theorem norm_prodKernelToZeroAtInftyCLM_le
    {k₁ : X → X → 𝕜} {k₂ : Y → Y → 𝕜}
    (hker : ∀ p q : X × Y, kernel W p q 1 = k₁ p.1 q.1 * k₂ p.2 q.2)
    (hcont₁ : Continuous (Function.uncurry k₁))
    (hbdd₁ : ∃ B₁ : ℝ, ∀ x : X, ‖k₁ x x‖ ≤ B₁)
    (hzero₁ : ∀ x : X, Tendsto (k₁ x) (cocompact X) (𝓝 0))
    (hcont₂ : Continuous (Function.uncurry k₂))
    {B₁ B₂ : ℝ} (hB₁₀ : 0 ≤ B₁) (hB₁ : ∀ x : X, ‖k₁ x x‖ ≤ B₁)
    (hB₂₀ : 0 ≤ B₂) (hB₂ : ∀ y : Y, ‖k₂ y y‖ ≤ B₂) :
    ‖prodKernelToZeroAtInftyCLM hker hcont₁ hbdd₁ hzero₁ hcont₂‖ ≤ √(B₁ * B₂) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    (norm_prodKernelToZeroAtInftyCLM_apply_le hker hcont₁ hbdd₁ hzero₁ hcont₂
      hB₁₀ hB₁ hB₂₀ hB₂)

end ProdRKHS

section TensorAndOfKernel

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁] [RKHS 𝕜 H₁ X 𝕜]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂] [RKHS 𝕜 H₂ Y 𝕜]

/-- Continuous linear embedding `TensorProdSpace H₁ H₂ →L[𝕜] C₀(X × Y, 𝕜)` for scalar reproducing
kernel Hilbert spaces `H₁` on `X` and `H₂` on compact `Y`. -/
def tensorProdToZeroAtInftyCLM
    (hcont₁ : Continuous (fun p : X × X ↦ kernel H₁ p.1 p.2))
    (hbdd₁ : ∃ M₁ : ℝ, ∀ x : X, ‖kernel H₁ x x‖ ≤ M₁)
    (hzero₁ : ∀ x : X, Tendsto (fun x' : X ↦ kernel H₁ x x' 1) (cocompact X) (𝓝 0))
    (hcont₂ : Continuous (fun q : Y × Y ↦ kernel H₂ q.1 q.2)) :
    TensorProdSpace H₁ H₂ →L[𝕜] C₀(X × Y, 𝕜) :=
  prodKernelToZeroAtInftyCLM
    kernel_tensorProdSpace
    (show Continuous (Function.uncurry fun x x' : X ↦ kernel H₁ x x' (1 : 𝕜)) from
      Continuous.clm_apply hcont₁ continuous_const)
    ⟨hbdd₁.choose, fun x ↦ by
      rw [← norm_clm_scalar_eq_norm_apply_one]; exact hbdd₁.choose_spec x⟩
    hzero₁
    (show Continuous (Function.uncurry fun y y' : Y ↦ kernel H₂ y y' (1 : 𝕜)) from
      Continuous.clm_apply hcont₂ continuous_const)

/-- Function-level characterization of `RKHS.tensorProdToZeroAtInftyCLM`. -/
theorem tensorProdToZeroAtInftyCLM_def
    (hcont₁ : Continuous (fun p : X × X ↦ kernel H₁ p.1 p.2))
    (hbdd₁ : ∃ M₁ : ℝ, ∀ x : X, ‖kernel H₁ x x‖ ≤ M₁)
    (hzero₁ : ∀ x : X, Tendsto (fun x' : X ↦ kernel H₁ x x' 1) (cocompact X) (𝓝 0))
    (hcont₂ : Continuous (fun q : Y × Y ↦ kernel H₂ q.1 q.2))
    (Ψ : TensorProdSpace H₁ H₂) :
    ⇑(tensorProdToZeroAtInftyCLM hcont₁ hbdd₁ hzero₁ hcont₂ Ψ) = ⇑Ψ := by
  rfl

/-- Pointwise evaluation of `RKHS.tensorProdToZeroAtInftyCLM` agrees with function evaluation in
`TensorProdSpace H₁ H₂`. -/
@[simp, grind =]
theorem tensorProdToZeroAtInftyCLM_apply
    (hcont₁ : Continuous (fun p : X × X ↦ kernel H₁ p.1 p.2))
    (hbdd₁ : ∃ M₁ : ℝ, ∀ x : X, ‖kernel H₁ x x‖ ≤ M₁)
    (hzero₁ : ∀ x : X, Tendsto (fun x' : X ↦ kernel H₁ x x' 1) (cocompact X) (𝓝 0))
    (hcont₂ : Continuous (fun q : Y × Y ↦ kernel H₂ q.1 q.2))
    (Ψ : TensorProdSpace H₁ H₂) (p : X × Y) :
    tensorProdToZeroAtInftyCLM hcont₁ hbdd₁ hzero₁ hcont₂ Ψ p = Ψ p := by
  rfl

/-- `RKHS.tensorProdToZeroAtInftyCLM` is injective. -/
theorem tensorProdToZeroAtInftyCLM_injective
    (hcont₁ : Continuous (fun p : X × X ↦ kernel H₁ p.1 p.2))
    (hbdd₁ : ∃ M₁ : ℝ, ∀ x : X, ‖kernel H₁ x x‖ ≤ M₁)
    (hzero₁ : ∀ x : X, Tendsto (fun x' : X ↦ kernel H₁ x x' 1) (cocompact X) (𝓝 0))
    (hcont₂ : Continuous (fun q : Y × Y ↦ kernel H₂ q.1 q.2)) :
    Function.Injective (tensorProdToZeroAtInftyCLM hcont₁ hbdd₁ hzero₁ hcont₂) := by
  exact prodKernelToZeroAtInftyCLM_injective _ _ _ _ _

omit [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y] in
/-- The external tensor product `(p, q) ↦ k₁ p.1 q.1 * k₂ p.2 q.2` of two positive-semidefinite
scalar kernels is positive semidefinite on `X × Y`. -/
theorem posSemidef_prod_mul {k₁ : X → X → 𝕜} {k₂ : Y → Y → 𝕜}
    (hpsd₁ : Matrix.PosSemidef k₁) (hpsd₂ : Matrix.PosSemidef k₂) :
    Matrix.PosSemidef (fun p q : X × Y ↦ k₁ p.1 q.1 * k₂ p.2 q.2) := by
  have heq : (Matrix.submatrix k₁ Prod.fst Prod.fst ⊙ Matrix.submatrix k₂ Prod.snd Prod.snd) =
      fun p q : X × Y ↦ k₁ p.1 q.1 * k₂ p.2 q.2 := by
    ext p q
    rfl
  exact heq ▸ (hpsd₁.submatrix Prod.fst).hadamard (hpsd₂.submatrix Prod.snd)

private lemma kernel_kolmogorovSpace_apply {Z : Type*} {k : Z → Z → 𝕜}
    (hpsd : Matrix.PosSemidef k) (z₁ z₂ : Z) :
    kernel hpsd.KolmogorovSpace z₁ z₂ (1 : 𝕜) = k z₁ z₂ := by
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator k).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hpsd⟩
  rw [OfKernel.kernel_ofKernel]
  change (TauCeti.positiveDefiniteKernelOperator k z₁ z₂) (1 : 𝕜) = k z₁ z₂
  rw [TauCeti.positiveDefiniteKernelOperator_apply, mul_one]

/-- Continuous linear embedding into `C₀(X × Y, 𝕜)` of the canonical Kolmogorov (`OfKernel`)
reproducing kernel Hilbert space generated by a factored positive-semidefinite kernel
`(p, q) ↦ k₁ p.1 q.1 * k₂ p.2 q.2` on `X × Y` (`CompactSpace Y`). -/
def ofKernelProdToZeroAtInftyCLM
    {k₁ : X → X → 𝕜} {k₂ : Y → Y → 𝕜}
    (hpsd₁ : Matrix.PosSemidef k₁)
    (hcont₁ : Continuous (Function.uncurry k₁))
    (hbdd₁ : ∃ B₁ : ℝ, ∀ x : X, ‖k₁ x x‖ ≤ B₁)
    (hzero₁ : ∀ x : X, Tendsto (k₁ x) (cocompact X) (𝓝 0))
    (hpsd₂ : Matrix.PosSemidef k₂)
    (hcont₂ : Continuous (Function.uncurry k₂)) :
    (posSemidef_prod_mul hpsd₁ hpsd₂).KolmogorovSpace →L[𝕜] C₀(X × Y, 𝕜) :=
  prodKernelToZeroAtInftyCLM
    (kernel_kolmogorovSpace_apply (posSemidef_prod_mul hpsd₁ hpsd₂))
    hcont₁ hbdd₁ hzero₁ hcont₂

/-- Function-level characterization of `RKHS.ofKernelProdToZeroAtInftyCLM`. -/
theorem ofKernelProdToZeroAtInftyCLM_def
    {k₁ : X → X → 𝕜} {k₂ : Y → Y → 𝕜}
    (hpsd₁ : Matrix.PosSemidef k₁)
    (hcont₁ : Continuous (Function.uncurry k₁))
    (hbdd₁ : ∃ B₁ : ℝ, ∀ x : X, ‖k₁ x x‖ ≤ B₁)
    (hzero₁ : ∀ x : X, Tendsto (k₁ x) (cocompact X) (𝓝 0))
    (hpsd₂ : Matrix.PosSemidef k₂)
    (hcont₂ : Continuous (Function.uncurry k₂))
    (f : (posSemidef_prod_mul hpsd₁ hpsd₂).KolmogorovSpace) :
    ⇑(ofKernelProdToZeroAtInftyCLM hpsd₁ hcont₁ hbdd₁ hzero₁ hpsd₂ hcont₂ f) = ⇑f := by
  rfl

/-- Pointwise evaluation of `RKHS.ofKernelProdToZeroAtInftyCLM` agrees with function evaluation in
the Kolmogorov RKHS of `(p, q) ↦ k₁ p.1 q.1 * k₂ p.2 q.2`. -/
@[simp, grind =]
theorem ofKernelProdToZeroAtInftyCLM_apply
    {k₁ : X → X → 𝕜} {k₂ : Y → Y → 𝕜}
    (hpsd₁ : Matrix.PosSemidef k₁)
    (hcont₁ : Continuous (Function.uncurry k₁))
    (hbdd₁ : ∃ B₁ : ℝ, ∀ x : X, ‖k₁ x x‖ ≤ B₁)
    (hzero₁ : ∀ x : X, Tendsto (k₁ x) (cocompact X) (𝓝 0))
    (hpsd₂ : Matrix.PosSemidef k₂)
    (hcont₂ : Continuous (Function.uncurry k₂))
    (f : (posSemidef_prod_mul hpsd₁ hpsd₂).KolmogorovSpace) (p : X × Y) :
    ofKernelProdToZeroAtInftyCLM hpsd₁ hcont₁ hbdd₁ hzero₁ hpsd₂ hcont₂ f p = f p := by
  rfl

/-- `RKHS.ofKernelProdToZeroAtInftyCLM` is injective. -/
theorem ofKernelProdToZeroAtInftyCLM_injective
    {k₁ : X → X → 𝕜} {k₂ : Y → Y → 𝕜}
    (hpsd₁ : Matrix.PosSemidef k₁)
    (hcont₁ : Continuous (Function.uncurry k₁))
    (hbdd₁ : ∃ B₁ : ℝ, ∀ x : X, ‖k₁ x x‖ ≤ B₁)
    (hzero₁ : ∀ x : X, Tendsto (k₁ x) (cocompact X) (𝓝 0))
    (hpsd₂ : Matrix.PosSemidef k₂)
    (hcont₂ : Continuous (Function.uncurry k₂)) :
    Function.Injective (ofKernelProdToZeroAtInftyCLM hpsd₁ hcont₁ hbdd₁ hzero₁ hpsd₂ hcont₂) := by
  exact prodKernelToZeroAtInftyCLM_injective _ _ _ _ _

end TensorAndOfKernel

end ProductKernel

/-! ### 3. Concrete Positive and Sharpness Witnesses -/

section Witnesses

private lemma tendsto_gaussian_real_cocompact (x : ℝ) :
    Tendsto (fun y : ℝ ↦ Real.exp (-‖x - y‖ ^ 2)) (cocompact ℝ) (𝓝 0) := by
  have hnorm : Tendsto (fun y : ℝ ↦ ‖x - y‖) (cocompact ℝ) atTop := by
    have hsub : Tendsto (fun y : ℝ ↦ ‖y‖ - ‖x‖) (cocompact ℝ) atTop :=
      tendsto_norm_cocompact_atTop.atTop_add tendsto_const_nhds
    refine tendsto_atTop_mono (fun y ↦ ?_) hsub
    rw [norm_sub_rev]
    exact norm_sub_norm_le y x
  have hsq : Tendsto (fun y : ℝ ↦ ‖x - y‖ ^ 2) (cocompact ℝ) atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hnorm
  have hneg : Tendsto (fun y : ℝ ↦ -‖x - y‖ ^ 2) (cocompact ℝ) atBot :=
    tendsto_neg_atTop_atBot.comp hsq
  exact Real.tendsto_exp_atBot.comp hneg

/-- Concrete positive witness on `ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`: the
tensor-product RKHS of the Gaussian kernel `(x, y) ↦ exp (-‖x - y‖ ^ 2)` on `ℝ` and the
spherical exponential kernel `(u, v) ↦ exp ⟪u, v⟫_ℝ` on the unit circle embeds continuously and
injectively into `C₀(ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ℝ)` with operator norm
at most `√(Real.exp 1)` and nontrivial image. -/
example :
    let k₁ : ℝ → ℝ → ℝ := fun x y ↦ Real.exp (-‖x - y‖ ^ 2)
    let Sph := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
    let k₂ : Sph → Sph → ℝ := fun u v ↦
      Real.exp ⟪(u : EuclideanSpace ℝ (Fin 2)), (v : EuclideanSpace ℝ (Fin 2))⟫_ℝ
    ∃ (hpsd₁ : Matrix.PosSemidef k₁) (hpsd₂ : Matrix.PosSemidef k₂)
      (L : TensorProdSpace hpsd₁.KolmogorovSpace hpsd₂.KolmogorovSpace →L[ℝ] C₀(ℝ × Sph, ℝ)),
      Function.Injective L ∧
      (∀ (Ψ : TensorProdSpace hpsd₁.KolmogorovSpace hpsd₂.KolmogorovSpace) (p : ℝ × Sph),
        L Ψ p = Ψ p) ∧
      ‖L‖ ≤ √(Real.exp 1) ∧
      ∃ Ψ : TensorProdSpace hpsd₁.KolmogorovSpace hpsd₂.KolmogorovSpace, L Ψ ≠ 0 := by
  intro k₁ Sph k₂
  have hpsd₁ : Matrix.PosSemidef k₁ := by
    simpa only [one_mul] using
      TauCeti.posSemidef_exp_neg_mul_sq_norm (V := ℝ) (c := 1) zero_le_one
  have hpsd₂ : Matrix.PosSemidef k₂ :=
    (TauCeti.posSemidef_of_inner_eq
      (Φ₀ := (Subtype.val : Sph → EuclideanSpace ℝ (Fin 2))) fun _ _ ↦ rfl).real_exp
  have hcont₁_sc : Continuous (Function.uncurry k₁) := by
    change Continuous (fun p : ℝ × ℝ ↦ Real.exp (-‖p.1 - p.2‖ ^ 2))
    fun_prop
  have hcont₂_sc : Continuous (Function.uncurry k₂) := by
    change Continuous (fun q : Sph × Sph ↦
      Real.exp ⟪(q.1 : EuclideanSpace ℝ (Fin 2)), (q.2 : EuclideanSpace ℝ (Fin 2))⟫_ℝ)
    exact Real.continuous_exp.comp (Continuous.inner
      (continuous_subtypeVal.comp continuous_fst)
      (continuous_subtypeVal.comp continuous_snd))
  have hcont₁ : Continuous (fun p : ℝ × ℝ ↦ kernel hpsd₁.KolmogorovSpace p.1 p.2) := by
    have hop : (fun p : ℝ × ℝ ↦ kernel hpsd₁.KolmogorovSpace p.1 p.2) =
        fun p : ℝ × ℝ ↦ (k₁ p.1 p.2) • ContinuousLinearMap.id ℝ ℝ := by
      funext p
      rw [clm_scalar_eq_smul_id (kernel hpsd₁.KolmogorovSpace p.1 p.2),
        kernel_kolmogorovSpace_apply]
    rw [hop]
    exact hcont₁_sc.smul continuous_const
  have hcont₂ : Continuous (fun q : Sph × Sph ↦ kernel hpsd₂.KolmogorovSpace q.1 q.2) := by
    have hop : (fun q : Sph × Sph ↦ kernel hpsd₂.KolmogorovSpace q.1 q.2) =
        fun q : Sph × Sph ↦ (k₂ q.1 q.2) • ContinuousLinearMap.id ℝ ℝ := by
      funext q
      rw [clm_scalar_eq_smul_id (kernel hpsd₂.KolmogorovSpace q.1 q.2),
        kernel_kolmogorovSpace_apply]
    rw [hop]
    exact hcont₂_sc.smul continuous_const
  have hdiag₁ (x : ℝ) : ‖kernel hpsd₁.KolmogorovSpace x x‖ ≤ 1 := by
    rw [norm_clm_scalar_eq_norm_apply_one, kernel_kolmogorovSpace_apply]
    simp [k₁]
  have hzero₁ (x : ℝ) :
      Tendsto (fun x' : ℝ ↦ kernel hpsd₁.KolmogorovSpace x x' 1) (cocompact ℝ) (𝓝 0) := by
    simpa only [kernel_kolmogorovSpace_apply] using tendsto_gaussian_real_cocompact x
  let L := tensorProdToZeroAtInftyCLM hcont₁ ⟨1, hdiag₁⟩ hzero₁ hcont₂
  refine ⟨hpsd₁, hpsd₂, L, tensorProdToZeroAtInftyCLM_injective hcont₁ ⟨1, hdiag₁⟩ hzero₁ hcont₂,
    tensorProdToZeroAtInftyCLM_apply hcont₁ ⟨1, hdiag₁⟩ hzero₁ hcont₂, ?_, ?_⟩
  · have h1 : √(Real.exp 1) = √(1 * Real.exp 1) := by rw [one_mul]
    rw [h1]
    refine norm_prodKernelToZeroAtInftyCLM_le _ _ _ _ _ zero_le_one
      (fun x ↦ by rw [kernel_kolmogorovSpace_apply]; simp [k₁]) (Real.exp_pos 1).le fun u ↦ ?_
    rw [kernel_kolmogorovSpace_apply]
    have hu : ⟪(u : EuclideanSpace ℝ (Fin 2)), (u : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp u.property, one_pow]
    dsimp only [k₂]
    rw [hu, Real.norm_of_nonneg (Real.exp_pos 1).le]
  · let v₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have hv₀ : ‖v₀‖ = 1 := by
      have hsq : ‖v₀‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        simp [v₀]
      nlinarith [norm_nonneg v₀]
    let u₀ : Sph := ⟨v₀, by rw [mem_sphere_zero_iff_norm, hv₀]⟩
    refine ⟨kerFun _ (0, u₀) 1, fun h0 ↦ ?_⟩
    have heval : L (kerFun _ (0, u₀) 1) (0, u₀) = 0 := by
      rw [h0]; rfl
    rw [tensorProdToZeroAtInftyCLM_apply, kerFun_apply, kernel_tensorProdSpace,
      kernel_kolmogorovSpace_apply, kernel_kolmogorovSpace_apply] at heval
    have hpos : 0 < k₁ 0 0 * k₂ u₀ u₀ :=
      mul_pos (Real.exp_pos _) (Real.exp_pos _)
    exact hpos.ne' heval

/-- Sharpness witness on `ℝ`: the constant kernel `(x, y) ↦ (1 : ℝ)` is positive semidefinite,
continuous, and uniformly bounded by `1`, yet its reproducing section at `0` in the Kolmogorov
(`OfKernel`) RKHS is identically `1` and does not tend to `0` along `Filter.cocompact ℝ`. -/
theorem constOne_real_not_tendsto_cocompact :
    let k : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    ∃ hpsd : Matrix.PosSemidef k,
      Continuous (Function.uncurry k) ∧
      (∀ x y : ℝ, ‖k x y‖ ≤ 1) ∧
      (∀ x : ℝ, kerFun hpsd.KolmogorovSpace 0 1 x = 1) ∧
      ¬ Tendsto (kerFun hpsd.KolmogorovSpace 0 1) (cocompact ℝ) (𝓝 0) := by
  intro k
  have hpsd : Matrix.PosSemidef k :=
    TauCeti.posSemidef_of_inner_eq (Φ₀ := fun _ : ℝ ↦ (1 : ℝ)) fun _ _ ↦ by
      dsimp [k]; simp
  have hval (x : ℝ) : kerFun hpsd.KolmogorovSpace 0 1 x = 1 := by
    rw [kerFun_apply, kernel_kolmogorovSpace_apply]
  refine ⟨hpsd, continuous_const, fun _ _ ↦ by simp [k], hval, fun htend ↦ ?_⟩
  have hne : (cocompact ℝ).NeBot := by
    rw [Filter.neBot_iff]
    intro hbot
    have hempty : (∅ : Set ℝ) ∈ cocompact ℝ := Filter.empty_mem_iff_bot.mpr hbot
    rw [Filter.mem_cocompact] at hempty
    obtain ⟨K, hK, hKc⟩ := hempty
    have huniv : K = Set.univ :=
      Set.compl_empty_iff.mp (Set.Subset.antisymm hKc (Set.empty_subset _))
    rw [huniv] at hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    have hlt : ‖max R 0 + 1‖ ≤ R :=
      mem_closedBall_zero_iff.mp (hR (Set.mem_univ (max R 0 + 1)))
    rw [Real.norm_of_nonneg (by positivity)] at hlt
    linarith [le_max_left R 0]
  have hconst : Tendsto (kerFun hpsd.KolmogorovSpace 0 1) (cocompact ℝ) (𝓝 (1 : ℝ)) := by
    have heq : (kerFun hpsd.KolmogorovSpace 0 1 : ℝ → ℝ) = fun _ ↦ 1 := funext hval
    rw [heq]
    exact tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique hconst htend)

end Witnesses

end RKHS
