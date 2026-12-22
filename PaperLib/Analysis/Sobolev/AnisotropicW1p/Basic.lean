/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.WeightedPoincareSobolev.Basic
public import TauCeti.Analysis.Sobolev.W1p.ChainRule
public import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
public import TauCeti.Analysis.Sobolev.W1p.CompactSupport
public import TauCeti.MeasureTheory.Function.PreciseRepresentative

/-!
# Anisotropic Sobolev Spaces $W^{1,\boldsymbol{p}}(\Omega)$ and $W^{1,\boldsymbol{p}}_0(\Omega)$

This module builds the foundational API for coordinate partial derivatives and anisotropic
first-order Sobolev spaces on open subsets of $\mathbb{R}^N$ (`EuclideanSpace ℝ (Fin N)`):

1. **Open axis-aligned boxes (`MeasureTheory.openBox`)**:
   Open $\ell^\infty$-boxes with coordinate half-sidelengths `r : Fin N → ℝ`, unifying isotropic
   open cubes `MeasureTheory.openCube` (`openBox c (fun _ ↦ ρ) = openCube c ρ`) with rescaled
   anisotropic cubes, together with convexity, boundedness, and exact volume formulas.
2. **Diagonal coordinate scaling (`Sobolev.diagScale`)**:
   The self-adjoint continuous linear operator `diag (d₀, …, d_{N-1})` on
   `EuclideanSpace ℝ (Fin N)`, its Fréchet derivative, determinant, adjoint identity, and
   properness/injectivity when all weights are nonzero.
3. **Coordinate partial derivatives (`Sobolev.partialDeriv`, `Sobolev.partialDerivL`)**:
   Continuous linear projections sending `u : W1p volume Ω q` to
   `u_{x_i} : Lp ℝ q (volume.restrict Ω)`, compatible with arithmetic, `W1p.posPart`,
   `W1p.posPartAbove`, `W1p.contDiffComp`, `W1p.contDiffSMul`, `W1p.testFunctionSMulComp`,
   `W1p.restrictL`, `W1p0.extendByZeroL`, `W1p.compL`, and `W1p.normedBumpL`, as well as
   $C^1_c$ cutoffs (`Sobolev.contDiffOneSMul`).
4. **Anisotropic Sobolev spaces (`Sobolev.MemAnisotropicW1p`, `Sobolev.MemAnisotropicW1p0`)**:
   The spaces $W^{1,\boldsymbol{p}}(\Omega)$ and $W^{1,\boldsymbol{p}}_0(\Omega)$ for
   exponents `p : Fin N → ℝ` satisfying `∀ i, 1 ≤ p i`, their submodule structure,
   truncation/cutoff/mollification/rescaling stability, a continuity criterion from vanishing
   essential oscillation via `TauCeti.MeasureTheory.preciseRepresentative`, and a nontrivial
   two-dimensional test-function witness with exponents `(3/2, 3)`.

## Main declarations

* `MeasureTheory.openBox`, `MeasureTheory.openBox_def`, `MeasureTheory.mem_openBox_iff`,
  `MeasureTheory.openBox_eq_openCube`, `MeasureTheory.convex_openBox`,
  `MeasureTheory.volume_openBox`, `MeasureTheory.isBounded_openBox`,
  `MeasureTheory.openBox_mono`, `MeasureTheory.ball_subset_openBox`,
  `MeasureTheory.openBox_subset_ball`.
* `Sobolev.diagScale`, `Sobolev.diagScale_def`, `Sobolev.diagScale_apply`,
  `Sobolev.det_diagScale`, `Sobolev.adjoint_diagScale`, `Sobolev.diagScale_injective`,
  `Sobolev.isProperMap_add_diagScale`.
* `Sobolev.partialDerivL`, `Sobolev.partialDeriv`, `Sobolev.partialDeriv_ae`,
  `Sobolev.eLpNorm_partialDeriv_le_eLpNorm_gradient`,
  `Sobolev.eLpNorm_gradient_le_sum_eLpNorm_partialDeriv`,
  `Sobolev.gradient_eq_zero_iff_forall_partialDeriv_eq_zero`,
  `Sobolev.contDiffOneSMul`,
  `Sobolev.contDiffOneSMul_mem_w1p0Submodule_of_hasCompactSupport`.
* `Sobolev.MemAnisotropicW1p`, `Sobolev.MemAnisotropicW1p0`, `Sobolev.anisotropicW1pSubmodule`,
  `Sobolev.anisotropicW1p0Submodule`, `Sobolev.continuousOn_preciseRepresentative_of_osc`,
  `Sobolev.exists_nontrivial_anisotropicW1p0_finTwo`.

## References

* Mariia O. Savchenko, Igor I. Skrypnik, Yevgeniia A. Yevgenieva, *On the continuity of
  solutions to the anisotropic $N$-Laplacian with $L^1$ lower order term*, arXiv:2505.03381
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Open Axis-Aligned Boxes in `EuclideanSpace ℝ (Fin N)` -/

namespace MeasureTheory

section OpenBox

/-- Open axis-aligned box in `EuclideanSpace ℝ (Fin N)` with center `c : Fin N → ℝ` and
coordinate half-sidelengths `r : Fin N → ℝ`. -/
@[expose] def openBox {N : ℕ} (c r : Fin N → ℝ) : Opens (EuclideanSpace ℝ (Fin N)) :=
  ⟨WithLp.ofLp ⁻¹' (Set.univ.pi fun i ↦ Metric.ball (c i) (r i)),
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball).preimage
      (PiLp.continuous_ofLp 2 fun _ : Fin N ↦ ℝ)⟩

/-- Definitional unfolding of `MeasureTheory.openBox`. -/
theorem openBox_def {N : ℕ} (c r : Fin N → ℝ) :
    (openBox c r : Set (EuclideanSpace ℝ (Fin N))) =
      WithLp.ofLp ⁻¹' (Set.univ.pi fun i ↦ Metric.ball (c i) (r i)) := rfl

/-- Membership criterion for `MeasureTheory.openBox`. -/
@[simp, grind =]
theorem mem_openBox_iff {N : ℕ} {c r : Fin N → ℝ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ openBox c r ↔ ∀ i, |x.ofLp i - c i| < r i := by
  rw [← SetLike.mem_coe, openBox_def]
  simp [Real.dist_eq]

/-- An open box with constant half-sidelength `ρ` equals `MeasureTheory.openCube c ρ`. -/
theorem openBox_eq_openCube {N : ℕ} (c : Fin N → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    openBox c (fun _ ↦ ρ) = openCube c ρ := by
  ext x
  simp [mem_openCube_iff_forall hρ]

/-- Monotonicity of `MeasureTheory.openBox` in the half-sidelengths. -/
theorem openBox_mono {N : ℕ} {c r s : Fin N → ℝ} (hrs : ∀ i, r i ≤ s i) :
    openBox c r ≤ openBox c s := fun _ hx ↦
  mem_openBox_iff.2 fun i ↦ lt_of_lt_of_le (mem_openBox_iff.1 hx i) (hrs i)

/-- If some coordinate half-sidelength `r i` is nonpositive, `MeasureTheory.openBox c r` is
empty. -/
theorem openBox_eq_empty_of_nonpos {N : ℕ} (c r : Fin N → ℝ) {i : Fin N} (hi : r i ≤ 0) :
    (openBox c r : Set (EuclideanSpace ℝ (Fin N))) = ∅ :=
  eq_empty_of_forall_notMem fun _ hx ↦
    not_lt.mpr hi ((abs_nonneg _).trans_lt (mem_openBox_iff.1 hx i))

/-- Nonemptiness criterion for `MeasureTheory.openBox`. -/
theorem openBox_nonempty_iff {N : ℕ} {c r : Fin N → ℝ} :
    (openBox c r : Set (EuclideanSpace ℝ (Fin N))).Nonempty ↔ ∀ i, 0 < r i := by
  refine ⟨fun ⟨_, hx⟩ i ↦ (abs_nonneg _).trans_lt (mem_openBox_iff.1 hx i), fun hr ↦ ?_⟩
  exact ⟨WithLp.toLp 2 c, mem_openBox_iff.2 fun i ↦ by simpa using hr i⟩

/-- Every `openBox c r` is convex in `EuclideanSpace ℝ (Fin N)`. -/
theorem convex_openBox {N : ℕ} (c r : Fin N → ℝ) :
    Convex ℝ (openBox c r : Set (EuclideanSpace ℝ (Fin N))) :=
  (convex_pi fun i _ ↦ convex_ball (c i) (r i)).linear_preimage
    (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).toLinearMap

/-- Exact Lebesgue volume of `MeasureTheory.openBox c r` when `∀ i, 0 < r i`. -/
theorem volume_openBox {N : ℕ} (c r : Fin N → ℝ) (hr : ∀ i, 0 < r i) :
    volume (openBox c r : Set (EuclideanSpace ℝ (Fin N))) =
      ENNReal.ofReal (∏ i : Fin N, 2 * r i) := by
  rw [openBox_def, (PiLp.volume_preserving_ofLp (Fin N)).measure_preimage
    ((MeasurableSet.univ_pi fun _ ↦ measurableSet_ball).nullMeasurableSet),
    volume_pi_pi]
  have hfac : ∀ i : Fin N, volume (Metric.ball (c i) (r i)) = ENNReal.ofReal (2 * r i) :=
    fun i ↦ by rw [Real.volume_ball, mul_comm]
  simp_rw [hfac]
  exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by linarith [hr i]).symm

/-- Any box `openBox c r` is contained in `openCube c (1 + ∑ i, max (r i) 0)`. -/
theorem openBox_subset_openCube_sum {N : ℕ} (c r : Fin N → ℝ) :
    (openBox c r : Set (EuclideanSpace ℝ (Fin N))) ⊆
      (openCube c (1 + ∑ i : Fin N, max (r i) 0) : Set (EuclideanSpace ℝ (Fin N))) := by
  intro x hx
  have hrpos : 0 < 1 + ∑ i : Fin N, max (r i) 0 := by positivity
  rw [mem_openCube_iff_forall hrpos]
  intro i
  calc |x.ofLp i - c i| < r i := mem_openBox_iff.1 hx i
    _ ≤ max (r i) 0 := le_max_left _ _
    _ ≤ ∑ j : Fin N, max (r j) 0 :=
      Finset.single_le_sum (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ i)
    _ < 1 + ∑ j : Fin N, max (r j) 0 := lt_one_add _

/-- Every `MeasureTheory.openBox c r` is bounded in `EuclideanSpace ℝ (Fin N)`. -/
theorem isBounded_openBox {N : ℕ} (c r : Fin N → ℝ) :
    Bornology.IsBounded (openBox c r : Set (EuclideanSpace ℝ (Fin N))) :=
  (isBounded_openCube c _).subset (openBox_subset_openCube_sum c r)

/-- An open Euclidean ball of radius `δ ≤ r i` around `WithLp.toLp 2 c` lies in `openBox c r`. -/
theorem ball_subset_openBox {N : ℕ} {c r : Fin N → ℝ} {δ : ℝ} (hδ : ∀ i, δ ≤ r i) :
    Metric.ball (WithLp.toLp 2 c) δ ⊆ (openBox c r : Set (EuclideanSpace ℝ (Fin N))) := by
  intro x hx
  rcases le_or_gt δ 0 with hle | hpos
  · simp [Metric.ball_eq_empty.2 hle] at hx
  rw [SetLike.mem_coe, mem_openBox_iff]
  intro i
  have hi := PiLp.norm_apply_le (x - WithLp.toLp 2 c) i
  rw [PiLp.sub_apply, WithLp.ofLp_toLp, Real.norm_eq_abs] at hi
  exact (hi.trans_lt (by simpa only [dist_eq_norm] using Metric.mem_ball.1 hx)).trans_le (hδ i)

/-- Every `openBox c r` (`∀ i, r i ≤ R`) lies in `ball (WithLp.toLp 2 c) (Real.sqrt N * R)`. -/
theorem openBox_subset_ball {N : ℕ} [NeZero N] {c r : Fin N → ℝ} {R : ℝ} (hR : ∀ i, r i ≤ R) :
    (openBox c r : Set (EuclideanSpace ℝ (Fin N))) ⊆
      Metric.ball (WithLp.toLp 2 c) (Real.sqrt N * R) := by
  intro x hx
  have hrpos : 0 < R :=
    (abs_nonneg _).trans_lt ((mem_openBox_iff.1 hx 0).trans_le (hR 0))
  have hmem : x ∈ (openCube c R : Set (EuclideanSpace ℝ (Fin N))) :=
    (mem_openCube_iff_forall hrpos).2 fun i ↦ (mem_openBox_iff.1 hx i).trans_le (hR i)
  exact openCube_subset_ball c R hmem

/-- Positivity of Lebesgue measure of a non-degenerate `openBox c r`. -/
theorem volume_openBox_pos {N : ℕ} {c r : Fin N → ℝ} (hr : ∀ i, 0 < r i) :
    0 < volume (openBox c r : Set (EuclideanSpace ℝ (Fin N))) := by
  rw [volume_openBox c r hr, ENNReal.ofReal_pos]
  exact Finset.prod_pos fun i _ ↦ by linarith [hr i]

/-- Finiteness of Lebesgue measure of any `openBox c r`. -/
theorem volume_openBox_lt_top {N : ℕ} (c r : Fin N → ℝ) :
    volume (openBox c r : Set (EuclideanSpace ℝ (Fin N))) < ⊤ :=
  (isBounded_openBox c r).measure_lt_top

end OpenBox

end MeasureTheory

namespace Sobolev

open TauCeti

/-! ### Diagonal Coordinate Scaling on `EuclideanSpace ℝ (Fin N)` -/

section DiagScale

/-- Diagonal coordinate scaling operator `x ↦ (d₀ x₀, …, d_{N-1} x_{N-1})` on
`EuclideanSpace ℝ (Fin N)`. -/
@[expose] def diagScale {N : ℕ} (d : Fin N → ℝ) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ d i * x i
      map_add' := fun x y ↦ by ext i; simp [mul_add]
      map_smul' := fun c x ↦ by ext i; simp; ring }

/-- Definitional formula for `Sobolev.diagScale`. -/
theorem diagScale_def {N : ℕ} (d : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    diagScale d x = WithLp.toLp 2 fun i ↦ d i * x i := rfl

/-- Coordinate evaluation of `Sobolev.diagScale`. -/
@[simp, grind =]
theorem diagScale_apply {N : ℕ} (d : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    diagScale d x i = d i * x i := rfl

/-- Zero scaling vector gives the zero diagonal linear map. -/
@[simp, grind =]
theorem diagScale_zero {N : ℕ} : diagScale (0 : Fin N → ℝ) = 0 := by
  ext x i; simp

/-- Unit scaling vector gives the identity linear map. -/
@[simp, grind =]
theorem diagScale_one {N : ℕ} : diagScale (fun _ : Fin N ↦ (1 : ℝ)) = .id ℝ _ := by
  ext x i; simp

/-- Composition of diagonal coordinate scaling maps multiplies their scaling vectors
coordinatewise. -/
@[simp, grind =]
theorem diagScale_comp {N : ℕ} (d₁ d₂ : Fin N → ℝ) :
    (diagScale d₁).comp (diagScale d₂) = diagScale (fun i ↦ d₁ i * d₂ i) := by
  ext x i; simp [mul_assoc]

/-- `Sobolev.diagScale d` is self-adjoint with respect to the Euclidean inner product. -/
@[simp, grind =]
theorem adjoint_diagScale {N : ℕ} (d : Fin N → ℝ) :
    (diagScale d).adjoint = diagScale d := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, diagScale_apply]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Determinant of the diagonal coordinate scaling operator `Sobolev.diagScale d`. -/
@[simp, grind =]
theorem det_diagScale {N : ℕ} (d : Fin N → ℝ) :
    (diagScale d).det = ∏ i : Fin N, d i := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  change LinearMap.det (diagScale d : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] _) = ∏ i : Fin N, d i
  rw [← LinearMap.det_toMatrix b.toBasis]
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis
      (diagScale d : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] _) = Matrix.diagonal d := by
    ext i j
    rw [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.coe_toBasis]
    simp only [b, EuclideanSpace.basisFun_repr, Matrix.diagonal_apply,
      EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    split_ifs with h
    · subst h; simp
    · simp [Ne.symm h]
  rw [hmat, Matrix.det_diagonal]

/-- Operator norm bound for `Sobolev.diagScale d`. -/
theorem norm_diagScale_le {N : ℕ} (d : Fin N → ℝ) {L : ℝ} (hL : 0 ≤ L) (hd : ∀ i, |d i| ≤ L) :
    ‖diagScale d‖ ≤ L := by
  refine ContinuousLinearMap.opNorm_le_bound _ hL fun x ↦ ?_
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  calc √(∑ i : Fin N, ‖diagScale d x i‖ ^ 2)
      ≤ √(∑ i : Fin N, (L * ‖x i‖) ^ 2) := by
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [diagScale_apply, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right (hd i) (abs_nonneg _)) 2
    _ = √(L ^ 2 * ∑ i : Fin N, ‖x i‖ ^ 2) := by
        simp_rw [mul_pow, ← Finset.mul_sum]
    _ = L * √(∑ i : Fin N, ‖x i‖ ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL]

/-- If every coordinate scaling weight `d i` is nonzero, `Sobolev.diagScale d` is injective. -/
theorem diagScale_injective {N : ℕ} {d : Fin N → ℝ} (hd : ∀ i, d i ≠ 0) :
    Function.Injective (diagScale d) := by
  intro x y hxy
  ext i
  exact mul_left_cancel₀ (hd i) (congrArg (fun z : EuclideanSpace ℝ (Fin N) ↦ z i) hxy)

/-- If every coordinate scaling weight `d i` is nonzero, `x ↦ x₀ + diagScale d x` is a proper
map. -/
theorem isProperMap_add_diagScale {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) {d : Fin N → ℝ}
    (hd : ∀ i, d i ≠ 0) :
    IsProperMap (fun x ↦ x₀ + diagScale d x) := by
  let inv : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun y ↦ diagScale (fun i ↦ (d i)⁻¹) (y - x₀)
  have hleft : Function.LeftInverse inv (fun x ↦ x₀ + diagScale d x) := fun x ↦ by
    ext i; simp [inv, hd i]
  have hright : Function.RightInverse inv (fun x ↦ x₀ + diagScale d x) := fun y ↦ by
    ext i; simp [inv, hd i]
  have hcont : Continuous (fun x ↦ x₀ + diagScale d x) :=
    continuous_const.add (diagScale d).continuous
  have hcont_inv : Continuous inv :=
    (diagScale _).continuous.comp (continuous_id.sub continuous_const)
  exact Homeomorph.isProperMap ⟨⟨fun x ↦ x₀ + diagScale d x, inv, hleft, hright⟩, hcont, hcont_inv⟩

/-- Preimage of `MeasureTheory.openBox c r` under diagonal affine map `x ↦ x₀ + diagScale d x`
(`0 < d i`). -/
theorem preimage_add_diagScale_openBox {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) {d : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) (c r : Fin N → ℝ) :
    (fun x ↦ x₀ + diagScale d x) ⁻¹' (openBox c r : Set (EuclideanSpace ℝ (Fin N))) =
      (openBox (fun i ↦ (c i - x₀ i) / d i) (fun i ↦ r i / d i) :
        Set (EuclideanSpace ℝ (Fin N))) := by
  ext x
  simp only [Set.mem_preimage, SetLike.mem_coe, mem_openBox_iff, PiLp.add_apply, diagScale_apply]
  refine forall_congr' fun i ↦ ?_
  have hdi := hd i
  rw [show x₀ i + d i * x i - c i = d i * (x i - (c i - x₀ i) / d i) by
      field_simp [hdi.ne']; ring,
    abs_mul, abs_of_pos hdi, lt_div_iff₀ hdi, mul_comm]

end DiagScale

/-! ### Coordinate Partial Derivatives on `W1p` -/

section PartialDeriv

variable {N : ℕ} {Ω Ω' : Opens (EuclideanSpace ℝ (Fin N))} {q : ENNReal} [Fact (1 ≤ q)]

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- The `i`-th coordinate partial derivative on `W1p (volume : Measure E) Ω q`, as a continuous
linear map into `Lp ℝ q (volume.restrict Ω)`. -/
@[expose] def partialDerivL (i : Fin N) :
    W1p (volume : Measure E) Ω q →L[ℝ] Lp ℝ q ((volume : Measure E).restrict Ω) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) i).compLpL q
    ((volume : Measure E).restrict Ω)).comp W1p.gradient

/-- The `i`-th coordinate partial derivative `u_{x_i} ∈ L^q(Ω)` of a Sobolev function
`u : W1p (volume : Measure E) Ω q`. -/
@[expose] def partialDeriv (i : Fin N) (u : W1p (volume : Measure E) Ω q) :
    Lp ℝ q ((volume : Measure E).restrict Ω) :=
  partialDerivL i u

/-- Applying `partialDerivL i` gives `partialDeriv i`. -/
@[simp, grind =]
theorem partialDerivL_apply (i : Fin N) (u : W1p (volume : Measure E) Ω q) :
    partialDerivL i u = partialDeriv i u := rfl

/-- Almost everywhere on `Ω`, `partialDeriv i u` agrees with the `i`-th coordinate of
`W1p.gradient u`. -/
theorem partialDeriv_ae (i : Fin N) (u : W1p (volume : Measure E) Ω q) :
    (partialDeriv i u : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω]
      fun x ↦ W1p.gradient u x i := by
  rw [partialDeriv, partialDerivL, ContinuousLinearMap.comp_apply]
  filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) i).coeFn_compLpL
    (W1p.gradient u)] with x hx
  simpa using hx

/-- Partial derivative of the zero Sobolev function vanishes. -/
@[simp, grind =]
theorem partialDeriv_zero (i : Fin N) :
    partialDeriv i (0 : W1p (volume : Measure E) Ω q) = 0 :=
  map_zero (partialDerivL i)

/-- Coordinate partial derivatives are additive. -/
@[simp, grind =]
theorem partialDeriv_add (i : Fin N) (u v : W1p (volume : Measure E) Ω q) :
    partialDeriv i (u + v) = partialDeriv i u + partialDeriv i v :=
  map_add (partialDerivL i) u v

/-- Coordinate partial derivatives commute with scalar multiplication. -/
@[simp, grind =]
theorem partialDeriv_smul (i : Fin N) (c : ℝ) (u : W1p (volume : Measure E) Ω q) :
    partialDeriv i (c • u) = c • partialDeriv i u :=
  map_smul (partialDerivL i) c u

/-- Coordinate partial derivatives commute with negation. -/
@[simp, grind =]
theorem partialDeriv_neg (i : Fin N) (u : W1p (volume : Measure E) Ω q) :
    partialDeriv i (-u) = -partialDeriv i u :=
  map_neg (partialDerivL i) u

/-- Coordinate partial derivatives commute with subtraction. -/
@[simp, grind =]
theorem partialDeriv_sub (i : Fin N) (u v : W1p (volume : Measure E) Ω q) :
    partialDeriv i (u - v) = partialDeriv i u - partialDeriv i v :=
  map_sub (partialDerivL i) u v

/-- On a domain of finite Lebesgue measure, a constant Sobolev function has zero partial
derivatives. -/
@[simp, grind =]
theorem partialDeriv_const [IsFiniteMeasure ((volume : Measure E).restrict (Ω : Set E))]
    (i : Fin N) (c : ℝ) :
    partialDeriv i (W1p.const c : W1p (volume : Measure E) Ω q) = 0 := by
  rw [partialDeriv, partialDerivL, ContinuousLinearMap.comp_apply, W1p.gradient_const, map_zero]

/-- Pointwise a.e. bound `|∂_i u| ≤ ‖∇u‖` on `Ω`. -/
theorem abs_partialDeriv_le_norm_gradient_ae (i : Fin N)
    (u : W1p (volume : Measure E) Ω q) :
    ∀ᵐ x ∂(volume : Measure E).restrict Ω,
      |partialDeriv i u x| ≤ ‖W1p.gradient u x‖ := by
  filter_upwards [partialDeriv_ae i u] with x hx
  rw [hx, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le (W1p.gradient u x) i

/-- Pointwise a.e. bound `‖∇u‖ ≤ ∑ i, |∂_i u|` on `Ω`. -/
theorem norm_gradient_le_sum_abs_partialDeriv_ae (u : W1p (volume : Measure E) Ω q) :
    ∀ᵐ x ∂(volume : Measure E).restrict Ω,
      ‖W1p.gradient u x‖ ≤ ∑ i : Fin N, |partialDeriv i u x| := by
  filter_upwards [ae_all_iff.2 fun i ↦ partialDeriv_ae i u] with x hx
  calc ‖W1p.gradient u x‖
      = ‖∑ i : Fin N, W1p.gradient u x i • EuclideanSpace.single i (1 : ℝ)‖ := by
          congr 1; symm
          ext j
          simp [Pi.single_apply, EuclideanSpace.single]
    _ ≤ ∑ i : Fin N, ‖W1p.gradient u x i • EuclideanSpace.single i (1 : ℝ)‖ :=
          norm_sum_le _ _
    _ = ∑ i : Fin N, |partialDeriv i u x| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, hx i]

/-- Pointwise a.e. Euclidean identity `‖∇u x‖^2 = ∑ i, (∂_i u x)^2`. -/
theorem norm_gradient_sq_eq_sum_sq_partialDeriv_ae (u : W1p (volume : Measure E) Ω q) :
    ∀ᵐ x ∂(volume : Measure E).restrict Ω,
      ‖W1p.gradient u x‖ ^ 2 = ∑ i : Fin N, partialDeriv i u x ^ 2 := by
  filter_upwards [ae_all_iff.2 fun i ↦ partialDeriv_ae i u] with x hx
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, hx i]

/-- The weak gradient vanishes if and only if every coordinate partial derivative vanishes. -/
theorem gradient_eq_zero_iff_forall_partialDeriv_eq_zero (u : W1p (volume : Measure E) Ω q) :
    W1p.gradient u = 0 ↔ ∀ i : Fin N, partialDeriv i u = 0 := by
  refine ⟨fun h i ↦ by rw [partialDeriv, partialDerivL]; simp [h], fun h ↦ Lp.ext ?_⟩
  have hzero : ∀ i : Fin N, (partialDeriv i u : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω]
      (0 : E → ℝ) := fun i ↦ by
    have hcoe : ((partialDeriv i u : Lp ℝ q ((volume : Measure E).restrict Ω)) : E → ℝ) =ᵐ[
        (volume : Measure E).restrict Ω]
        ((0 : Lp ℝ q ((volume : Measure E).restrict Ω)) : E → ℝ) :=
      Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ q _ ↦ (f : E → ℝ)) (h i))
    exact hcoe.trans (Lp.coeFn_zero ℝ q _)
  filter_upwards [norm_gradient_le_sum_abs_partialDeriv_ae u,
    ae_all_iff.2 hzero, Lp.coeFn_zero E q ((volume : Measure E).restrict Ω)] with x hle hxi hz
  rw [hz, Pi.zero_apply]
  exact norm_le_zero_iff.1 (hle.trans_eq (by simp [hxi]))

/-- For any exponent `r : ENNReal`, `‖∂_i u‖_{L^r(Ω)} ≤ ‖∇u‖_{L^r(Ω)}`. -/
theorem eLpNorm_partialDeriv_le_eLpNorm_gradient (i : Fin N)
    (u : W1p (volume : Measure E) Ω q) (r : ENNReal) :
    eLpNorm (partialDeriv i u) r ((volume : Measure E).restrict Ω) ≤
      eLpNorm (W1p.gradient u) r ((volume : Measure E).restrict Ω) :=
  eLpNorm_mono_ae (Lp.aestronglyMeasurable _)
    ((abs_partialDeriv_le_norm_gradient_ae i u).mono fun _ hx ↦ by
      simpa [Real.norm_eq_abs] using hx)

/-- For `1 ≤ r`, `‖∇u‖_{L^r(Ω)} ≤ ∑ i, ‖∂_i u‖_{L^r(Ω)}`. -/
theorem eLpNorm_gradient_le_sum_eLpNorm_partialDeriv {r : ENNReal} (hr : 1 ≤ r)
    (u : W1p (volume : Measure E) Ω q) :
    eLpNorm (W1p.gradient u) r ((volume : Measure E).restrict Ω) ≤
      ∑ i : Fin N, eLpNorm (partialDeriv i u) r ((volume : Measure E).restrict Ω) := by
  have h1 : eLpNorm (W1p.gradient u) r ((volume : Measure E).restrict Ω) ≤
      eLpNorm (fun x ↦ ∑ i : Fin N, |partialDeriv i u x|) r
        ((volume : Measure E).restrict Ω) :=
    eLpNorm_mono_ae (Lp.aestronglyMeasurable _)
      ((norm_gradient_le_sum_abs_partialDeriv_ae u).mono fun _ hx ↦ by
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
        exact hx)
  have h2 : eLpNorm (fun x ↦ ∑ i : Fin N, |partialDeriv i u x|) r
        ((volume : Measure E).restrict Ω) ≤
      ∑ i : Fin N, eLpNorm (fun x ↦ |partialDeriv i u x|) r
        ((volume : Measure E).restrict Ω) := by
    have hae : (fun x ↦ ∑ i : Fin N, |partialDeriv i u x|) =
        ∑ i : Fin N, fun x ↦ |partialDeriv i u x| := by ext x; simp
    rw [hae]
    exact eLpNorm_sum_le hr
  refine h1.trans (h2.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_))
  rw [← eLpNorm_norm (partialDeriv i u : E → ℝ) (Lp.aestronglyMeasurable _)]
  exact eLpNorm_congr_ae (Filter.Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).symm)

/-- Partial derivative of the positive part `u⁺` (`q < ⊤`). -/
theorem partialDeriv_posPart_ae (hq : q ≠ ⊤) (i : Fin N)
    (u : W1p (volume : Measure E) Ω q) :
    (partialDeriv i (W1p.posPart hq u) : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω]
      {x | 0 < W1p.value u x}.indicator (partialDeriv i u : E → ℝ) := by
  filter_upwards [partialDeriv_ae i (W1p.posPart hq u), partialDeriv_ae i u,
    W1p.gradient_posPart_ae hq u] with x h1 h2 h3
  rw [h1, h3]
  by_cases hx : 0 < W1p.value u x
  · simp [hx, h2]
  · simp [hx]

/-- Partial derivative of the shifted truncation `(u - k)⁺` (`k ≥ 0`, `q < ⊤`). -/
theorem partialDeriv_posPartAbove_ae (hq : q ≠ ⊤) {k : ℝ} (hk : 0 ≤ k) (i : Fin N)
    (u : W1p (volume : Measure E) Ω q) :
    (partialDeriv i (W1p.posPartAbove hq hk u) : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω]
      {x | k < W1p.value u x}.indicator (partialDeriv i u : E → ℝ) := by
  filter_upwards [partialDeriv_ae i (W1p.posPartAbove hq hk u), partialDeriv_ae i u,
    W1p.gradient_posPartAbove_ae hq hk u] with x h1 h2 h3
  rw [h1, h3]
  by_cases hx : k < W1p.value u x
  · simp [hx, h2]
  · simp [hx]

/-- Partial derivative of `F ∘ u` for `C¹` Lipschitz `F` vanishing at `0` (`q < ⊤`). -/
theorem partialDeriv_contDiffComp_ae (hq : q ≠ ⊤) {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    {M : ℝ≥0} (hM : ∀ t, ‖deriv F t‖₊ ≤ M) (hF0 : F 0 = 0) (i : Fin N)
    (u : W1p (volume : Measure E) Ω q) :
    (partialDeriv i (W1p.contDiffComp hq hF hM hF0 u) : E → ℝ) =ᵐ[
        (volume : Measure E).restrict Ω]
      fun x ↦ deriv F (W1p.value u x) * partialDeriv i u x := by
  filter_upwards [partialDeriv_ae i (W1p.contDiffComp hq hF hM hF0 u),
    partialDeriv_ae i u, W1p.gradient_contDiffComp_ae hq hF hM hF0 u] with x h1 h2 h3
  rw [h1, h3, PiLp.smul_apply, smul_eq_mul, h2]

/-- Partial derivative of `ψ • u` for smooth bounded cutoff `ψ`. -/
theorem partialDeriv_contDiffSMul_ae {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) {M : ℝ}
    (hM : 0 ≤ M) (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (i : Fin N)
    (u : W1p (volume : Measure E) Ω q) :
    (partialDeriv i (W1p.contDiffSMul ψ hψ hM hψM hgradM u) : E → ℝ) =ᵐ[
        (volume : Measure E).restrict Ω]
      fun x ↦ ψ x * partialDeriv i u x + W1p.value u x * ∇ ψ x i := by
  filter_upwards [partialDeriv_ae i (W1p.contDiffSMul ψ hψ hM hψM hgradM u),
    partialDeriv_ae i u, W1p.gradient_contDiffSMul_ae hψ hM hψM hgradM u] with x h1 h2 h3
  rw [h1, h3, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, h2]

/-- Partial derivative of `φ * G(u)` for test function `φ` and `C¹` bounded-derivative `G`
(`q < ⊤`). -/
theorem partialDeriv_testFunctionSMulComp_ae (hq : q ≠ ⊤) (φ : 𝓓(Ω, ℝ)) {G : ℝ → ℝ}
    (hG : ContDiff ℝ 1 G) {M : ℝ≥0} (hM : ∀ t, ‖deriv G t‖₊ ≤ M) (i : Fin N)
    (u : W1p (volume : Measure E) Ω q) :
    (partialDeriv i (W1p.testFunctionSMulComp hq φ hG hM u) : E → ℝ) =ᵐ[
        (volume : Measure E).restrict Ω]
      fun x ↦ (φ : E → ℝ) x * deriv G (W1p.value u x) * partialDeriv i u x +
        G (W1p.value u x) * ∇ (φ : E → ℝ) x i := by
  filter_upwards [partialDeriv_ae i (W1p.testFunctionSMulComp hq φ hG hM u),
    partialDeriv_ae i u, W1p.gradient_testFunctionSMulComp_ae hq φ hG hM u] with x h1 h2 h3
  rw [h1, h3]
  simp [h2, mul_assoc]

/-- Partial derivative of the restriction `W1p.restrictL hV u`. -/
theorem partialDeriv_restrictL_ae {V : Opens E} (hV : V ≤ Ω) (i : Fin N)
    (u : W1p (volume : Measure E) Ω q) :
    (partialDeriv i (W1p.restrictL hV u) : E → ℝ) =ᵐ[(volume : Measure E).restrict V]
      (partialDeriv i u : E → ℝ) := by
  filter_upwards [partialDeriv_ae i (W1p.restrictL hV u),
    ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hV) (partialDeriv_ae i u),
    W1p.gradient_restrictL_ae hV u] with x h1 h2 h3
  rw [h1, h3, h2]

/-- Partial derivative of the zero extension `W1p0.extendByZeroL hsub u`. -/
theorem partialDeriv_extendByZeroL_ae (hsub : Ω ≤ Ω') (i : Fin N)
    (u : W1p0 (volume : Measure E) Ω q) :
    (partialDeriv i (W1p0.extendByZeroL hsub u : W1p (volume : Measure E) Ω' q) : E → ℝ) =ᵐ[
        (volume : Measure E).restrict Ω']
      (Ω : Set E).indicator (partialDeriv i (u : W1p (volume : Measure E) Ω q) : E → ℝ) := by
  have h1 := partialDeriv_ae i (W1p0.extendByZeroL hsub u : W1p (volume : Measure E) Ω' q)
  have h2 := coeFn_extendByZeroLpₗᵢ ℝ Ω.isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.2 hsub) (W1p.gradient (u : W1p (volume : Measure E) Ω q))
  have h3 := (ae_restrict_iff' Ω.isOpen.measurableSet).1
    (partialDeriv_ae i (u : W1p (volume : Measure E) Ω q))
  filter_upwards [h1, h2, ae_restrict_of_ae h3] with x hx1 hx2 hx3
  rw [hx1, W1p0.gradient_extendByZeroL, hx2]
  by_cases hxO : x ∈ (Ω : Set E)
  · simp [hxO, hx3 hxO]
  · simp [hxO]

/-- Partial derivative of a whole-space mollification is the mollification of the partial
derivative (`q < ⊤`). -/
theorem partialDeriv_normedBumpL (hq : q ≠ ⊤) (φ : ContDiffBump (0 : E)) (i : Fin N)
    (u : W1p (volume : Measure E) ⊤ q) :
    partialDeriv i (W1p.normedBumpL hq φ u) =
      normedBumpLp hq φ ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))
        (partialDeriv i u) := by
  simp_rw [partialDeriv, partialDerivL, ContinuousLinearMap.comp_apply]
  rw [W1p.gradient_normedBumpL]
  exact compLpL_normedBumpLp hq φ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) i) (W1p.gradient u)

/-- Partial derivative of a test function on `Ω`. -/
theorem ofTestFunctionₗ_partialDeriv_ae (φ : 𝓓(Ω, ℝ)) (i : Fin N) :
    (partialDeriv i (W1p.ofTestFunctionₗ (volume : Measure E) Ω q φ) : E → ℝ) =ᵐ[
        (volume : Measure E).restrict Ω]
      fun x ↦ fderiv ℝ (φ : E → ℝ) x (EuclideanSpace.single i 1) := by
  have hgrad : (W1p.gradient (W1p.ofTestFunctionₗ (volume : Measure E) Ω q φ) : E → E) =ᵐ[
      (volume : Measure E).restrict Ω] ∇ (φ : E → ℝ) := by
    rw [W1p.gradient_ofTestFunctionₗ]
    exact gradientTestFunctionLp_apply_ae q φ
  filter_upwards [partialDeriv_ae i (W1p.ofTestFunctionₗ (volume : Measure E) Ω q φ),
    hgrad] with x h1 h2
  rw [h1, h2, ← inner_gradient_left (f := (φ : E → ℝ)) (x := x),
    EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, EuclideanSpace.single]

/-- Partial derivative of `W1p.ofExponentLE hpq u` agrees a.e. with `partialDeriv i u`. -/
theorem partialDeriv_ofExponentLE_ae {r : ENNReal} [Fact (1 ≤ r)]
    [IsFiniteMeasure ((volume : Measure E).restrict (Ω : Set E))] (hqr : q ≤ r) (i : Fin N)
    (u : W1p (volume : Measure E) Ω r) :
    (partialDeriv i (W1p.ofExponentLE hqr u) : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω]
      (partialDeriv i u : E → ℝ) := by
  filter_upwards [partialDeriv_ae i (W1p.ofExponentLE hqr u), partialDeriv_ae i u] with x h1 h2
  rw [h1, W1p.coeFn_gradient_ofExponentLE, h2]

/-- Partial derivative of `W1p.compL Φ … u` under a diagonal affine change of variables
`Φ x = x₀ + diagScale d x` (`q < ⊤`). -/
theorem partialDeriv_compL_diagonal_ae {U V : Opens E} (Φ : E → E) (x₀ : E) (d : Fin N → ℝ)
    (hΦeq : Φ = fun x ↦ x₀ + diagScale d x)
    (hq : q ≠ ⊤) (hΦ : DifferentiableOn ℝ Φ U) (hinj : InjOn Φ U)
    (hmaps : MapsTo Φ U V) {L c : ℝ} (hL : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ L)
    (hc : 0 < c) (hdet : ∀ x ∈ (U : Set E), c ≤ |(fderiv ℝ Φ x).det|) (i : Fin N)
    (u : W1p (volume : Measure E) V q) :
    (partialDeriv i (W1p.compL Φ hq hΦ hinj hmaps hL hc hdet u) : E → ℝ) =ᵐ[
        (volume : Measure E).restrict U]
      fun x ↦ d i * partialDeriv i u (Φ x) := by
  have hpull := ae_comp_of_map_absolutelyContinuous
    (hΦ.continuousOn.aemeasurable U.isOpen.measurableSet)
    (Measure.absolutelyContinuous_of_le_smul
      (map_restrict_le_smul_restrict_of_differentiableOn volume U.isOpen hΦ hinj hmaps hc hdet))
    (partialDeriv_ae i u)
  have hfderiv : ∀ x ∈ (U : Set E), fderiv ℝ Φ x = diagScale d := fun x _ ↦ by
    subst hΦeq
    exact (HasFDerivAt.const_add x₀ (diagScale d).hasFDerivAt).fderiv
  filter_upwards [partialDeriv_ae i (W1p.compL Φ hq hΦ hinj hmaps hL hc hdet u),
    W1p.gradient_compL_ae Φ hq hΦ hinj hmaps hL hc hdet u, hpull,
    ae_restrict_mem U.isOpen.measurableSet] with x h1 h2 h3 hxU
  rw [h1, h2, hfderiv x hxU, adjoint_diagScale, diagScale_apply, h3]

/-- For a whole-space Sobolev function `u : W1p volume ⊤ 1` whose `i`-th partial derivative lies
in `L^r`, its mollification `W1p.normedBumpL ENNReal.one_ne_top φ u` does not increase the
`L^r` seminorm of `∂_i u` (`1 ≤ r < ⊤`). -/
theorem eLpNorm_partialDeriv_normedBumpL_le (φ : ContDiffBump (0 : E)) (i : Fin N)
    {r : ENNReal} (hr1 : 1 ≤ r) (hr : r ≠ ⊤) (u : W1p (volume : Measure E) ⊤ 1)
    (hur : MemLp (partialDeriv i u) r (volume : Measure E)) :
    eLpNorm (partialDeriv i (W1p.normedBumpL ENNReal.one_ne_top φ u)) r (volume : Measure E) ≤
      eLpNorm (partialDeriv i u) r (volume : Measure E) := by
  let μ₀ : Measure E := (volume : Measure E).restrict ((⊤ : Opens E) : Set E)
  have hμ₀ : μ₀ = (volume : Measure E) := by simp [μ₀]
  have hconv := normedBumpLp_ae_eq_convolution (F := ℝ) (mu := μ₀) ENNReal.one_ne_top φ
    (Lp.memLp (partialDeriv i u))
  rw [Lp.toLp_coeFn] at hconv
  rw [partialDeriv_normedBumpL ENNReal.one_ne_top φ i u]
  have heq : (normedBumpLp ENNReal.one_ne_top φ μ₀ (partialDeriv i u) : E → ℝ) =ᵐ[volume]
      φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (partialDeriv i u : E → ℝ) := by
    have hae : ae (volume : Measure E) = ae μ₀ := congrArg ae hμ₀.symm
    exact (hconv.filter_mono hae.le).trans (Filter.EventuallyEq.of_eq (by rw [hμ₀]))
  rw [eLpNorm_congr_ae heq]
  have : Fact (1 ≤ r) := ⟨hr1⟩
  exact eLpNorm_normed_convolution_le (p := r) hr φ hur

end PartialDeriv

/-! ### Multiplication by a $C^1$ Cutoff Function -/

section ContDiffOneSMul

variable {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {q : ENNReal} [Fact (1 ≤ q)]

local notation "E" => EuclideanSpace ℝ (Fin N)

private theorem memLp_smul_value_contDiffOne {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ) {M : ℝ}
    (hM : 0 ≤ M) (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (u : W1p (volume : Measure E) Ω q) :
    MemLp (fun x ↦ ψ x • W1p.value u x) q ((volume : Measure E).restrict Ω) := by
  refine MemLp.of_le ((Lp.memLp (W1p.value u)).const_mul M)
    (hψ.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hM]
  exact mul_le_mul_of_nonneg_right (hψM x hx) (abs_nonneg _)

private theorem memLp_smul_gradient_contDiffOne {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ) {M : ℝ}
    (hM : 0 ≤ M) (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (u : W1p (volume : Measure E) Ω q) :
    MemLp (fun x ↦ ψ x • W1p.gradient u x + W1p.value u x • ∇ ψ x) q
      ((volume : Measure E).restrict Ω) := by
  have hgrad_cont : Continuous (∇ ψ) := ContDiff.continuous_gradient hψ one_ne_zero
  refine MemLp.add ?_ ?_
  · refine MemLp.of_le ((Lp.memLp (W1p.gradient u)).const_smul M)
      (hψ.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [norm_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right (hψM x hx) (norm_nonneg _)
  · refine MemLp.of_le ((Lp.memLp (W1p.value u)).const_mul M)
      ((Lp.aestronglyMeasurable (W1p.value u)).smul hgrad_cont.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hgradM x hx) (abs_nonneg _)

/-- **Multiplication by a bounded $C^1$ function in `W^{1,q}(Ω)`** with `|ψ| ≤ M` and
`‖∇ψ‖ ≤ M` on `Ω`. Its weak gradient is `ψ ∇u + u ∇ψ` by the $C^1$ Leibniz rule
`TauCeti.HasWeakFDerivOn.contDiffOn_smul_of_ne_zero`. -/
def contDiffOneSMul (ψ : E → ℝ) (hψ : ContDiff ℝ 1 ψ) {M : ℝ} (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (u : W1p (volume : Measure E) Ω q) : W1p (volume : Measure E) Ω q :=
  W1p.mk ((memLp_smul_value_contDiffOne hψ hM hψM u).toLp _)
    ((memLp_smul_gradient_contDiffOne hψ hM hψM hgradM u).toLp _)
    (by
      have hv := (memLp_smul_value_contDiffOne (Ω := Ω) (q := q) hψ hM hψM u).coeFn_toLp
      have hg := (memLp_smul_gradient_contDiffOne (Ω := Ω) (q := q)
        hψ hM hψM hgradM u).coeFn_toLp
      have hleib := (W1p.hasWeakFDerivOn u).contDiffOn_smul_of_ne_zero hψ.contDiffOn one_ne_zero
      have hleib' : HasWeakFDerivOn (volume : Measure E) Ω (fun x ↦ ψ x • W1p.value u x)
          (fun x ↦ innerSL ℝ (ψ x • W1p.gradient u x + W1p.value u x • ∇ ψ x)) := by
        convert hleib using 2 with x
        ext v
        simp only [innerSL_apply_apply, inner_add_left, inner_smul_left,
          add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
          RCLike.conj_to_real]
        rw [inner_gradient_left]
        ring
      exact (hleib'.congr_ae hv.symm).congr_ae_deriv (hg.mono fun x hx ↦ by simp only [hx]))

/-- The value component of `contDiffOneSMul ψ … u` is `ψ • u` a.e. on `Ω`. -/
theorem value_contDiffOneSMul_ae {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ) {M : ℝ} (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (u : W1p (volume : Measure E) Ω q) :
    ∀ᵐ x ∂(volume : Measure E).restrict Ω,
      W1p.value (contDiffOneSMul ψ hψ hM hψM hgradM u) x = ψ x * W1p.value u x := by
  rw [contDiffOneSMul, W1p.value_mk]
  exact (memLp_smul_value_contDiffOne hψ hM hψM u).coeFn_toLp

/-- The weak gradient of `contDiffOneSMul ψ … u` is `ψ ∇u + u ∇ψ` a.e. on `Ω`. -/
theorem gradient_contDiffOneSMul_ae {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ) {M : ℝ} (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (u : W1p (volume : Measure E) Ω q) :
    ∀ᵐ x ∂(volume : Measure E).restrict Ω,
      W1p.gradient (contDiffOneSMul ψ hψ hM hψM hgradM u) x =
        ψ x • W1p.gradient u x + W1p.value u x • ∇ ψ x := by
  rw [contDiffOneSMul, W1p.gradient_mk]
  exact (memLp_smul_gradient_contDiffOne hψ hM hψM hgradM u).coeFn_toLp

/-- Coordinate partial derivative of `contDiffOneSMul ψ … u`. -/
theorem partialDeriv_contDiffOneSMul_ae {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ) {M : ℝ}
    (hM : 0 ≤ M) (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (i : Fin N)
    (u : W1p (volume : Measure E) Ω q) :
    (partialDeriv i (contDiffOneSMul ψ hψ hM hψM hgradM u) : E → ℝ) =ᵐ[
        (volume : Measure E).restrict Ω]
      fun x ↦ ψ x * partialDeriv i u x + W1p.value u x * ∇ ψ x i := by
  filter_upwards [partialDeriv_ae i (contDiffOneSMul ψ hψ hM hψM hgradM u),
    partialDeriv_ae i u, gradient_contDiffOneSMul_ae hψ hM hψM hgradM u] with x h1 h2 h3
  rw [h1, h3, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, h2]

/-- Multiplying any `u ∈ W^{1,q}(Ω)` (`q < ⊤`) by a $C^1$ cutoff compactly supported in `Ω`
lands in `W^{1,q}_0(Ω)`. -/
theorem contDiffOneSMul_mem_w1p0Submodule_of_hasCompactSupport (hq : q ≠ ⊤) {ψ : E → ℝ}
    (hψ : ContDiff ℝ 1 ψ) {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ Ω, |ψ x| ≤ M)
    (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (hcpt : HasCompactSupport ψ)
    (hts : tsupport ψ ⊆ (Ω : Set E)) (u : W1p (volume : Measure E) Ω q) :
    contDiffOneSMul ψ hψ hM hψM hgradM u ∈ w1p0Submodule (volume : Measure E) Ω q := by
  refine W1p.mem_w1p0Submodule_of_isCompact hq hcpt hts ?_
  filter_upwards [value_contDiffOneSMul_ae hψ hM hψM hgradM u] with x hx hxK
  rw [hx, image_eq_zero_of_notMem_tsupport hxK, zero_mul]

end ContDiffOneSMul

/-! ### Anisotropic Sobolev Spaces $W^{1,\boldsymbol{p}}$ and $W^{1,\boldsymbol{p}}_0$ -/

section AnisotropicSpaces

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- Membership in the anisotropic Sobolev space $W^{1,\boldsymbol{p}}(\Omega)$ (`∀ i, 1 ≤ p i`):
`u ∈ W^{1,1}(Ω)` with every coordinate partial derivative `∂_i u` belonging to `L^{p_i}(Ω)`. -/
@[expose] def MemAnisotropicW1p (Ω : Opens E) (p : Fin N → ℝ)
    (u : W1p (volume : Measure E) Ω 1) : Prop :=
  (∀ i : Fin N, 1 ≤ p i) ∧
    ∀ i : Fin N, MemLp (partialDeriv i u) (ENNReal.ofReal (p i))
      ((volume : Measure E).restrict Ω)

/-- Definitional unfolding of `Sobolev.MemAnisotropicW1p`. -/
theorem memAnisotropicW1p_def (Ω : Opens E) (p : Fin N → ℝ)
    (u : W1p (volume : Measure E) Ω 1) :
    MemAnisotropicW1p Ω p u ↔
      (∀ i : Fin N, 1 ≤ p i) ∧
        ∀ i : Fin N, MemLp (partialDeriv i u) (ENNReal.ofReal (p i))
          ((volume : Measure E).restrict Ω) := Iff.rfl

/-- Membership equivalence for `Sobolev.MemAnisotropicW1p`. -/
@[simp, grind =]
theorem memAnisotropicW1p_iff {Ω : Opens E} {p : Fin N → ℝ}
    {u : W1p (volume : Measure E) Ω 1} :
    MemAnisotropicW1p Ω p u ↔
      (∀ i : Fin N, 1 ≤ p i) ∧
        ∀ i : Fin N, MemLp (partialDeriv i u) (ENNReal.ofReal (p i))
          ((volume : Measure E).restrict Ω) := Iff.rfl

/-- Extract the coordinate exponent condition `∀ i, 1 ≤ p i` from `MemAnisotropicW1p Ω p u`. -/
theorem MemAnisotropicW1p.one_le {Ω : Opens E} {p : Fin N → ℝ}
    {u : W1p (volume : Measure E) Ω 1} (hu : MemAnisotropicW1p Ω p u) : ∀ i : Fin N, 1 ≤ p i :=
  (memAnisotropicW1p_iff.1 hu).1

/-- Extract `L^{p_i}(Ω)` integrability of the `i`-th partial derivative from
`MemAnisotropicW1p Ω p u`. -/
theorem MemAnisotropicW1p.memLp_partialDeriv {Ω : Opens E} {p : Fin N → ℝ}
    {u : W1p (volume : Measure E) Ω 1} (hu : MemAnisotropicW1p Ω p u) (i : Fin N) :
    MemLp (partialDeriv i u) (ENNReal.ofReal (p i)) ((volume : Measure E).restrict Ω) :=
  (memAnisotropicW1p_iff.1 hu).2 i

/-- Membership in the zero-boundary anisotropic Sobolev space $W^{1,\boldsymbol{p}}_0(\Omega)$
(`∀ i, 1 ≤ p i`): `u ∈ W^{1,1}_0(Ω)` with every `∂_i u ∈ L^{p_i}(Ω)`. -/
@[expose] def MemAnisotropicW1p0 (Ω : Opens E) (p : Fin N → ℝ)
    (u : W1p (volume : Measure E) Ω 1) : Prop :=
  u ∈ w1p0Submodule (volume : Measure E) Ω 1 ∧ MemAnisotropicW1p Ω p u

/-- Definitional unfolding of `Sobolev.MemAnisotropicW1p0`. -/
theorem memAnisotropicW1p0_def (Ω : Opens E) (p : Fin N → ℝ)
    (u : W1p (volume : Measure E) Ω 1) :
    MemAnisotropicW1p0 Ω p u ↔
      u ∈ w1p0Submodule (volume : Measure E) Ω 1 ∧ MemAnisotropicW1p Ω p u := Iff.rfl

/-- Membership equivalence for `Sobolev.MemAnisotropicW1p0`. -/
@[simp, grind =]
theorem memAnisotropicW1p0_iff {Ω : Opens E} {p : Fin N → ℝ}
    {u : W1p (volume : Measure E) Ω 1} :
    MemAnisotropicW1p0 Ω p u ↔
      u ∈ w1p0Submodule (volume : Measure E) Ω 1 ∧ MemAnisotropicW1p Ω p u := Iff.rfl

/-- Every element of $W^{1,\boldsymbol{p}}_0(\Omega)$ belongs to $W^{1,1}_0(\Omega)$. -/
theorem MemAnisotropicW1p0.mem_w1p0Submodule {Ω : Opens E} {p : Fin N → ℝ}
    {u : W1p (volume : Measure E) Ω 1} (hu : MemAnisotropicW1p0 Ω p u) :
    u ∈ w1p0Submodule (volume : Measure E) Ω 1 :=
  (memAnisotropicW1p0_iff.1 hu).1

/-- Forget zero-boundary condition from $W^{1,\boldsymbol{p}}_0(\Omega)$ to
$W^{1,\boldsymbol{p}}(\Omega)$. -/
theorem MemAnisotropicW1p0.memAnisotropicW1p {Ω : Opens E} {p : Fin N → ℝ}
    {u : W1p (volume : Measure E) Ω 1} (hu : MemAnisotropicW1p0 Ω p u) :
    MemAnisotropicW1p Ω p u :=
  (memAnisotropicW1p0_iff.1 hu).2

/-- Extract `∀ i, 1 ≤ p i` from `MemAnisotropicW1p0 Ω p u`. -/
theorem MemAnisotropicW1p0.one_le {Ω : Opens E} {p : Fin N → ℝ}
    {u : W1p (volume : Measure E) Ω 1} (hu : MemAnisotropicW1p0 Ω p u) : ∀ i : Fin N, 1 ≤ p i :=
  hu.memAnisotropicW1p.one_le

/-- Extract `L^{p_i}(Ω)` integrability of `∂_i u` from `MemAnisotropicW1p0 Ω p u`. -/
theorem MemAnisotropicW1p0.memLp_partialDeriv {Ω : Opens E} {p : Fin N → ℝ}
    {u : W1p (volume : Measure E) Ω 1} (hu : MemAnisotropicW1p0 Ω p u) (i : Fin N) :
    MemLp (partialDeriv i u) (ENNReal.ofReal (p i)) ((volume : Measure E).restrict Ω) :=
  hu.memAnisotropicW1p.memLp_partialDeriv i

/-- The zero function belongs to $W^{1,\boldsymbol{p}}(\Omega)$ whenever `∀ i, 1 ≤ p i`. -/
theorem MemAnisotropicW1p.zero (Ω : Opens E) {p : Fin N → ℝ} (hp : ∀ i : Fin N, 1 ≤ p i) :
    MemAnisotropicW1p Ω p 0 :=
  memAnisotropicW1p_iff.2 ⟨hp, fun i ↦ by
    rw [partialDeriv_zero]
    exact (MemLp.zero).ae_eq (Lp.coeFn_zero ℝ 1 ((volume : Measure E).restrict Ω)).symm⟩

/-- Closure of $W^{1,\boldsymbol{p}}(\Omega)$ under addition. -/
theorem MemAnisotropicW1p.add {Ω : Opens E} {p : Fin N → ℝ}
    {u v : W1p (volume : Measure E) Ω 1} (hu : MemAnisotropicW1p Ω p u)
    (hv : MemAnisotropicW1p Ω p v) : MemAnisotropicW1p Ω p (u + v) :=
  memAnisotropicW1p_iff.2 ⟨hu.one_le, fun i ↦ by
    rw [partialDeriv_add]
    exact ((hu.memLp_partialDeriv i).add (hv.memLp_partialDeriv i)).ae_eq
      (Lp.coeFn_add (partialDeriv i u) (partialDeriv i v)).symm⟩

/-- Closure of $W^{1,\boldsymbol{p}}(\Omega)$ under scalar multiplication. -/
theorem MemAnisotropicW1p.smul {Ω : Opens E} {p : Fin N → ℝ} (c : ℝ)
    {u : W1p (volume : Measure E) Ω 1} (hu : MemAnisotropicW1p Ω p u) :
    MemAnisotropicW1p Ω p (c • u) :=
  memAnisotropicW1p_iff.2 ⟨hu.one_le, fun i ↦ by
    rw [partialDeriv_smul]
    exact ((hu.memLp_partialDeriv i).const_smul c).ae_eq
      (Lp.coeFn_smul c (partialDeriv i u)).symm⟩

/-- The submodule $W^{1,\boldsymbol{p}}(\Omega) \subseteq W^{1,1}(\Omega)$. -/
def anisotropicW1pSubmodule (Ω : Opens E) (p : Fin N → ℝ) (hp : ∀ i : Fin N, 1 ≤ p i) :
    Submodule ℝ (W1p (volume : Measure E) Ω 1) where
  carrier := {u | MemAnisotropicW1p Ω p u}
  zero_mem' := MemAnisotropicW1p.zero Ω hp
  add_mem' hu hv := hu.add hv
  smul_mem' c _ hu := hu.smul c

/-- Membership equivalence for `Sobolev.anisotropicW1pSubmodule`. -/
@[simp, grind =]
theorem mem_anisotropicW1pSubmodule_iff {Ω : Opens E} {p : Fin N → ℝ}
    {hp : ∀ i : Fin N, 1 ≤ p i} {u : W1p (volume : Measure E) Ω 1} :
    u ∈ anisotropicW1pSubmodule Ω p hp ↔ MemAnisotropicW1p Ω p u := Iff.rfl

/-- The zero function belongs to $W^{1,\boldsymbol{p}}_0(\Omega)$ whenever `∀ i, 1 ≤ p i`. -/
theorem MemAnisotropicW1p0.zero (Ω : Opens E) {p : Fin N → ℝ} (hp : ∀ i : Fin N, 1 ≤ p i) :
    MemAnisotropicW1p0 Ω p 0 :=
  memAnisotropicW1p0_iff.2 ⟨(w1p0Submodule volume Ω 1).zero_mem, MemAnisotropicW1p.zero Ω hp⟩

/-- Closure of $W^{1,\boldsymbol{p}}_0(\Omega)$ under addition. -/
theorem MemAnisotropicW1p0.add {Ω : Opens E} {p : Fin N → ℝ}
    {u v : W1p (volume : Measure E) Ω 1} (hu : MemAnisotropicW1p0 Ω p u)
    (hv : MemAnisotropicW1p0 Ω p v) : MemAnisotropicW1p0 Ω p (u + v) :=
  memAnisotropicW1p0_iff.2
    ⟨(w1p0Submodule volume Ω 1).add_mem hu.mem_w1p0Submodule hv.mem_w1p0Submodule,
      hu.memAnisotropicW1p.add hv.memAnisotropicW1p⟩

/-- Closure of $W^{1,\boldsymbol{p}}_0(\Omega)$ under scalar multiplication. -/
theorem MemAnisotropicW1p0.smul {Ω : Opens E} {p : Fin N → ℝ} (c : ℝ)
    {u : W1p (volume : Measure E) Ω 1} (hu : MemAnisotropicW1p0 Ω p u) :
    MemAnisotropicW1p0 Ω p (c • u) :=
  memAnisotropicW1p0_iff.2
    ⟨(w1p0Submodule volume Ω 1).smul_mem c hu.mem_w1p0Submodule,
      hu.memAnisotropicW1p.smul c⟩

/-- The zero-boundary submodule $W^{1,\boldsymbol{p}}_0(\Omega) \subseteq W^{1,1}(\Omega)$. -/
def anisotropicW1p0Submodule (Ω : Opens E) (p : Fin N → ℝ) (hp : ∀ i : Fin N, 1 ≤ p i) :
    Submodule ℝ (W1p (volume : Measure E) Ω 1) where
  carrier := {u | MemAnisotropicW1p0 Ω p u}
  zero_mem' := MemAnisotropicW1p0.zero Ω hp
  add_mem' hu hv := hu.add hv
  smul_mem' c _ hu := hu.smul c

/-- Membership equivalence for `Sobolev.anisotropicW1p0Submodule`. -/
@[simp, grind =]
theorem mem_anisotropicW1p0Submodule_iff {Ω : Opens E} {p : Fin N → ℝ}
    {hp : ∀ i : Fin N, 1 ≤ p i} {u : W1p (volume : Measure E) Ω 1} :
    u ∈ anisotropicW1p0Submodule Ω p hp ↔ MemAnisotropicW1p0 Ω p u := Iff.rfl

/-- Every smooth test function `φ ∈ C_c^∞(Ω)` belongs to $W^{1,\boldsymbol{p}}_0(\Omega)$
for exponents `∀ i, 1 ≤ p i`. -/
theorem MemAnisotropicW1p0.ofTestFunctionₗ {Ω : Opens E} {p : Fin N → ℝ}
    (hp : ∀ i : Fin N, 1 ≤ p i) (φ : 𝓓(Ω, ℝ)) :
    MemAnisotropicW1p0 Ω p (W1p.ofTestFunctionₗ (volume : Measure E) Ω 1 φ) := by
  refine memAnisotropicW1p0_iff.2
    ⟨W1p.ofTestFunctionₗ_mem_w1p0Submodule φ, memAnisotropicW1p_iff.2 ⟨hp, fun i ↦ ?_⟩⟩
  have hmem : MemLp (fun x ↦ fderiv ℝ (φ : E → ℝ) x (EuclideanSpace.single i 1))
      (ENNReal.ofReal (p i)) ((volume : Measure E).restrict Ω) :=
    ((((φ.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).memLp_of_hasCompactSupport
        (φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1))).mono_measure
          Measure.restrict_le_self
  exact hmem.ae_eq (ofTestFunctionₗ_partialDeriv_ae φ i).symm

/-- Composition with a Lipschitz `C¹` function vanishing at `0` preserves
$W^{1,\boldsymbol{p}}(\Omega)$. -/
theorem MemAnisotropicW1p.contDiffComp {Ω : Opens E} {p : Fin N → ℝ} {F : ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) {M : ℝ≥0} (hM : ∀ t, ‖deriv F t‖₊ ≤ M) (hF0 : F 0 = 0)
    {u : W1p (volume : Measure E) Ω 1} (hu : MemAnisotropicW1p Ω p u) :
    MemAnisotropicW1p Ω p (W1p.contDiffComp ENNReal.one_ne_top hF hM hF0 u) := by
  refine memAnisotropicW1p_iff.2 ⟨hu.one_le, fun i ↦ ?_⟩
  have hcont : Continuous (deriv F) := (contDiff_one_iff_deriv.mp hF).2
  have hmul : MemLp (fun x ↦ deriv F (W1p.value u x) * partialDeriv i u x)
      (ENNReal.ofReal (p i)) ((volume : Measure E).restrict Ω) := by
    refine ((hu.memLp_partialDeriv i).const_mul (M : ℝ)).of_le
      ((hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).mul
        (Lp.aestronglyMeasurable _)) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg M.coe_nonneg]
    exact mul_le_mul_of_nonneg_right
      (by simpa [← NNReal.coe_le_coe] using hM (W1p.value u x)) (abs_nonneg _)
  exact hmul.ae_eq (partialDeriv_contDiffComp_ae ENNReal.one_ne_top hF hM hF0 i u).symm

/-- Positive truncation `(u - k)⁺` (`k ≥ 0`) preserves $W^{1,\boldsymbol{p}}(\Omega)$. -/
theorem MemAnisotropicW1p.posPartAbove {Ω : Opens E} {p : Fin N → ℝ} {k : ℝ} (hk : 0 ≤ k)
    {u : W1p (volume : Measure E) Ω 1} (hu : MemAnisotropicW1p Ω p u) :
    MemAnisotropicW1p Ω p (W1p.posPartAbove ENNReal.one_ne_top hk u) := by
  refine memAnisotropicW1p_iff.2 ⟨hu.one_le, fun i ↦ ?_⟩
  have hnull : NullMeasurableSet {x | k < W1p.value u x} ((volume : Measure E).restrict Ω) :=
    _root_.nullMeasurableSet_lt aemeasurable_const (Lp.aestronglyMeasurable _).aemeasurable
  exact ((hu.memLp_partialDeriv i).indicator hnull).ae_eq
    (partialDeriv_posPartAbove_ae ENNReal.one_ne_top hk i u).symm

/-- Restriction to a smaller open set `V ≤ Ω` preserves $W^{1,\boldsymbol{p}}$. -/
theorem MemAnisotropicW1p.restrictL {V Ω : Opens E} (hV : V ≤ Ω) {p : Fin N → ℝ}
    {u : W1p (volume : Measure E) Ω 1} (hu : MemAnisotropicW1p Ω p u) :
    MemAnisotropicW1p V p (W1p.restrictL hV u) :=
  memAnisotropicW1p_iff.2 ⟨hu.one_le, fun i ↦
    ((hu.memLp_partialDeriv i).mono_measure
      (Measure.restrict_mono_set volume (SetLike.coe_subset_coe.2 hV))).ae_eq
        (partialDeriv_restrictL_ae hV i u).symm⟩

/-- Extension by zero from `Ω` to `Ω'` preserves $W^{1,\boldsymbol{p}}_0$. -/
theorem MemAnisotropicW1p0.extendByZeroL {Ω Ω' : Opens E} (hsub : Ω ≤ Ω') {p : Fin N → ℝ}
    {u : W1p (volume : Measure E) Ω 1} (hu : MemAnisotropicW1p0 Ω p u) :
    MemAnisotropicW1p0 Ω' p
      ((W1p0.extendByZeroL hsub ⟨u, hu.mem_w1p0Submodule⟩ : W1p0 volume Ω' 1) :
        W1p volume Ω' 1) := by
  refine memAnisotropicW1p0_iff.2
    ⟨(W1p0.extendByZeroL hsub ⟨u, hu.mem_w1p0Submodule⟩).property,
      memAnisotropicW1p_iff.2 ⟨hu.one_le, fun i ↦ ?_⟩⟩
  have hmem : MemLp ((Ω : Set E).indicator (partialDeriv i u : E → ℝ))
      (ENNReal.ofReal (p i)) ((volume : Measure E).restrict Ω') := by
    rw [memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet,
      Measure.restrict_restrict_of_subset (SetLike.coe_subset_coe.2 hsub)]
    exact hu.memLp_partialDeriv i
  exact hmem.ae_eq (partialDeriv_extendByZeroL_ae hsub i ⟨u, hu.mem_w1p0Submodule⟩).symm

/-- Multiplying `u ∈ W^{1,\boldsymbol{p}}(Ω)` by a compactly supported $C^1$ cutoff `ψ`
whose support lies in `Ω` yields a function in $W^{1,\boldsymbol{p}}_0(\Omega)$, provided `u`
belongs to `L^{p_i}(tsupport ψ)` for each `i`. -/
theorem MemAnisotropicW1p0.contDiffOneSMul_of_bounded {Ω : Opens E} {p : Fin N → ℝ}
    {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ) {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ Ω, |ψ x| ≤ M)
    (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (hcpt : HasCompactSupport ψ)
    (hts : tsupport ψ ⊆ (Ω : Set E)) {u : W1p (volume : Measure E) Ω 1}
    (hu : MemAnisotropicW1p Ω p u)
    (hubdd : ∀ i : Fin N, MemLp (W1p.value u) (ENNReal.ofReal (p i))
      ((volume : Measure E).restrict (tsupport ψ))) :
    MemAnisotropicW1p0 Ω p (contDiffOneSMul ψ hψ hM hψM hgradM u) := by
  refine memAnisotropicW1p0_iff.2
    ⟨contDiffOneSMul_mem_w1p0Submodule_of_hasCompactSupport
        ENNReal.one_ne_top hψ hM hψM hgradM hcpt hts u,
      memAnisotropicW1p_iff.2 ⟨hu.one_le, fun i ↦ ?_⟩⟩
  have h1 : MemLp (fun x ↦ ψ x * partialDeriv i u x) (ENNReal.ofReal (p i))
      ((volume : Measure E).restrict Ω) := by
    refine ((hu.memLp_partialDeriv i).const_mul M).of_le
      (hψ.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right (hψM x hx) (abs_nonneg _)
  have h2 : MemLp (fun x ↦ W1p.value u x * ∇ ψ x i) (ENNReal.ofReal (p i))
      ((volume : Measure E).restrict Ω) := by
    have hgrad_cont : Continuous (fun x ↦ ∇ ψ x i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) i).continuous.comp
        (ContDiff.continuous_gradient hψ one_ne_zero)
    have hsupp : ∀ x, x ∉ tsupport ψ → ∇ ψ x i = 0 := fun x hx ↦ by
      have hzero : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
      simp [_root_.gradient, hzero.fderiv_eq]
    have hmem_ind : MemLp ((tsupport ψ).indicator fun x ↦ W1p.value u x * ∇ ψ x i)
        (ENNReal.ofReal (p i)) ((volume : Measure E).restrict Ω) := by
      rw [memLp_indicator_iff_restrict hcpt.isClosed.measurableSet.nullMeasurableSet,
        Measure.restrict_restrict_of_subset hts]
      refine ((hubdd i).const_mul M).of_le
        (((Lp.aestronglyMeasurable (W1p.value u)).mono_measure
          (Measure.restrict_mono hts le_rfl)).mul hgrad_cont.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hcpt.isClosed.measurableSet] with x hx
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM, mul_comm M]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact (PiLp.norm_apply_le (∇ ψ x) i).trans (hgradM x (hts hx))
    exact hmem_ind.ae_eq (Filter.Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ tsupport ψ
      · rw [indicator_of_mem hx]
      · dsimp only
        rw [indicator_of_notMem hx, hsupp x hx, mul_zero])
  exact (h1.add h2).ae_eq (partialDeriv_contDiffOneSMul_ae hψ hM hψM hgradM i u).symm

/-- A locally bounded function on `Ω` times any compactly supported $C^1$ cutoff automatically
satisfies the local `L^r(tsupport ψ)` integrability hypothesis. -/
theorem memLp_of_ae_abs_le_on_tsupport {Ω : Opens E} (ψ : E → ℝ) (hcpt : HasCompactSupport ψ)
    (hts : tsupport ψ ⊆ (Ω : Set E)) {u : W1p (volume : Measure E) Ω 1} {C : ℝ}
    (huC : ∀ᵐ x ∂(volume : Measure E).restrict Ω, |W1p.value u x| ≤ C) (r : ENNReal) :
    MemLp (W1p.value u) r ((volume : Measure E).restrict (tsupport ψ)) := by
  have : IsFiniteMeasure ((volume : Measure E).restrict (tsupport ψ)) :=
    isFiniteMeasure_restrict.2 hcpt.isCompact.measure_lt_top.ne
  refine MemLp.of_bound ((Lp.aestronglyMeasurable _).mono_measure
    (Measure.restrict_mono hts le_rfl)) C ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hts huC] with x hx
  simpa [Real.norm_eq_abs] using hx

/-- Diagonal affine change of variables `Φ x = x₀ + diagScale d x` preserves
$W^{1,\boldsymbol{p}}_0$ when `U = Φ ⁻¹' V` and `Φ` is proper. -/
theorem MemAnisotropicW1p0.compL_diagonal {U V : Opens E} (Φ : E → E) (x₀ : E) (d : Fin N → ℝ)
    (hΦeq : Φ = fun x ↦ x₀ + diagScale d x)
    (hΦ : DifferentiableOn ℝ Φ U) (hinj : InjOn Φ U) (hmaps : MapsTo Φ U V)
    {L c : ℝ} (hL : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ L)
    (hc : 0 < c) (hdet : ∀ x ∈ (U : Set E), c ≤ |(fderiv ℝ Φ x).det|)
    (hΦp : IsProperMap Φ) (hUV : (U : Set E) = Φ ⁻¹' V)
    {p : Fin N → ℝ} {u : W1p (volume : Measure E) V 1} (hu : MemAnisotropicW1p0 V p u) :
    MemAnisotropicW1p0 U p (W1p.compL Φ ENNReal.one_ne_top hΦ hinj hmaps hL hc hdet u) := by
  refine memAnisotropicW1p0_iff.2
    ⟨W1p.compL_mem_w1p0Submodule Φ ENNReal.one_ne_top hΦ hinj hmaps hL hc hdet hΦp hUV
        hu.mem_w1p0Submodule,
      memAnisotropicW1p_iff.2 ⟨hu.one_le, fun i ↦ ?_⟩⟩
  have hmap := map_restrict_le_smul_restrict_of_differentiableOn (volume : Measure E)
    U.isOpen hΦ hinj hmaps hc hdet
  have hmeas : AEMeasurable Φ ((volume : Measure E).restrict U) :=
    hΦ.continuousOn.aemeasurable U.isOpen.measurableSet
  have hcomp : MemLp (fun x ↦ partialDeriv i u (Φ x)) (ENNReal.ofReal (p i))
      ((volume : Measure E).restrict U) := by
    rw [memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.2 (by linarith [hu.one_le i])).ne']
    have hbd := eLpNorm_comp_le_of_map_le_smul hmeas hmap (g := (partialDeriv i u : E → ℝ))
      (ENNReal.ofReal (p i))
    refine hbd.trans_lt (ENNReal.mul_lt_top ?_ (hu.memLp_partialDeriv i).eLpNorm_lt_top)
    exact ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
      (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne')
  exact (hcomp.const_mul (d i)).ae_eq (partialDeriv_compL_diagonal_ae Φ x₀ d hΦeq
    ENNReal.one_ne_top hΦ hinj hmaps hL hc hdet i u).symm

end AnisotropicSpaces

/-! ### Continuity Criterion from Vanishing Essential Oscillation -/

section ContinuityCriterion

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- If `u : E → ℝ` is locally integrable on an open set `Ω` and at every point `x₀ ∈ Ω` the
essential oscillation of `u` on `ball x₀ r` vanishes as `r → 0⁺`, then
`TauCeti.MeasureTheory.preciseRepresentative volume u` is continuous on `Ω`. -/
theorem continuousOn_preciseRepresentative_of_osc {Ω : Opens E} {u : E → ℝ}
    (hu : LocallyIntegrableOn u (Ω : Set E) volume)
    (hosc : ∀ x₀ ∈ (Ω : Set E), ∀ ε > 0,
      ∃ r > 0, ∃ a b : ℝ, b - a ≤ ε ∧
        ∀ᵐ y ∂(volume : Measure E).restrict (Metric.ball x₀ r), u y ∈ Set.Icc a b) :
    ContinuousOn (TauCeti.MeasureTheory.preciseRepresentative volume u) (Ω : Set E) := by
  have hf : ∀ x ∈ (Ω : Set E), IntegrableAtFilter u (𝓝 x) volume := fun x hx ↦ by
    obtain ⟨t, ht, hint⟩ := hu x hx
    rw [nhdsWithin_eq_nhds.2 (Ω.isOpen.mem_nhds hx)] at ht
    exact ⟨t, ht, hint⟩
  have hball : ∀ x ∈ (Ω : Set E), ∀ ε > 0, ∃ r > 0, ∃ c : ℝ,
      ∀ᵐ y ∂(volume : Measure E).restrict (Metric.ball x r), u y ∈ Metric.closedBall c ε := by
    intro x hx ε hε
    obtain ⟨r, hr, a, b, hba, hmem⟩ := hosc x hx ε hε
    refine ⟨r, hr, (a + b) / 2, hmem.mono fun y hy ↦ ?_⟩
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> linarith [hy.1, hy.2]
  have hlim : ∀ x ∈ (Ω : Set E),
      Tendsto (fun ε ↦ ⨍ y in Metric.closedBall x ε, u y ∂volume) (𝓝[>] 0)
        (𝓝 (TauCeti.MeasureTheory.preciseRepresentative volume u x)) := fun x hx ↦
    TauCeti.MeasureTheory.tendsto_setAverage_closedBall_preciseRepresentative (hf x hx) (hball x hx)
  refine fun x₀ hx₀ ↦ Metric.continuousWithinAt_iff.2 fun ε hε ↦ ?_
  obtain ⟨r, hr, a, b, hba, hmem⟩ := hosc x₀ hx₀ (ε / 3) (by positivity)
  obtain ⟨δ, hδpos, _⟩ := Metric.isOpen_iff.1 Ω.isOpen x₀ hx₀
  set ρ := min r δ
  refine ⟨ρ, lt_min hr hδpos, fun y hyΩ hy ↦ ?_⟩
  have hyr : dist x₀ y < r := by
    rw [dist_comm]
    exact lt_of_lt_of_le (Metric.mem_ball.1 hy) (min_le_left r δ)
  have hmem' : ∀ᵐ z ∂(volume : Measure E).restrict (Metric.ball x₀ r),
      u z ∈ Metric.closedBall ((a + b) / 2) ((b - a) / 2) :=
    hmem.mono fun z hz ↦ by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> linarith [hz.1, hz.2]
  have hdist := TauCeti.MeasureTheory.dist_preciseRepresentative_le hyr (hf x₀ hx₀) (hf y hyΩ)
    hmem' (hlim x₀ hx₀) (hlim y hyΩ)
  rw [dist_comm]
  calc dist (TauCeti.MeasureTheory.preciseRepresentative volume u x₀)
          (TauCeti.MeasureTheory.preciseRepresentative volume u y)
      ≤ 2 * ((b - a) / 2) := hdist
    _ = b - a := by ring
    _ ≤ ε / 3 := hba
    _ < ε := by linarith

end ContinuityCriterion

/-! ### Non-Vacuity Witness in Dimension `N = 2` -/

section Witness

/-- A nontrivial element of $W^{1,(3/2,3)}_0(Q(0,1))$ in dimension `N = 2` whose exponents
satisfy `1 < p i` and `(3/2)⁻¹ + 3⁻¹ = 1`, and whose coordinate partial derivatives are both
nonzero. -/
theorem exists_nontrivial_anisotropicW1p0_finTwo :
    let Q : Opens (EuclideanSpace ℝ (Fin 2)) := MeasureTheory.openCube 0 1
    let p : Fin 2 → ℝ := ![3 / 2, 3]
    ∃ u : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) Q 1,
      (∀ i, 1 < p i) ∧ (∑ i : Fin 2, (p i)⁻¹ = 1) ∧
      MemAnisotropicW1p0 Q p u ∧
      partialDeriv 0 u ≠ 0 ∧ partialDeriv 1 u ≠ 0 := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let Q : Opens E₂ := MeasureTheory.openCube 0 1
  let p : Fin 2 → ℝ := ![3 / 2, 3]
  let b : ContDiffBump (0 : E₂) := ⟨1 / 4, 1 / 2, by positivity, by linarith⟩
  have hball_sub : Metric.ball (0 : E₂) 1 ⊆ (Q : Set E₂) := by
    intro x hx
    exact MeasureTheory.ball_subset_openCube (0 : Fin 2 → ℝ) 1 (by simpa using hx)
  have hts : tsupport b ⊆ (Q : Set E₂) := by
    refine b.tsupport_eq.symm ▸ fun x hx ↦
      hball_sub (Metric.closedBall_subset_ball (by norm_num) hx)
  let φ : 𝓓(Q, ℝ) := ⟨b, b.contDiff, b.hasCompactSupport, hts⟩
  let u : W1p (volume : Measure E₂) Q 1 := W1p.ofTestFunctionₗ volume Q 1 φ
  have hp1 : ∀ i, 1 < p i := fun i ↦ by fin_cases i <;> norm_num [p]
  have hpsum : ∑ i : Fin 2, (p i)⁻¹ = 1 := by simp [p]; norm_num
  have hpd_ne : ∀ i : Fin 2, partialDeriv i u ≠ 0 := fun i hi ↦ by
    have h0 : (partialDeriv i u : E₂ → ℝ) =ᵐ[volume.restrict (Q : Set E₂)] (0 : E₂ → ℝ) :=
      (Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 1 _ ↦ (f : E₂ → ℝ)) hi)).trans
        (Lp.coeFn_zero ℝ 1 _)
    have hder0 : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : E₂) 1),
        fderiv ℝ (b : E₂ → ℝ) x (EuclideanSpace.single i 1) = 0 := by
      refine ae_restrict_of_ae_restrict_of_subset hball_sub ?_
      filter_upwards [ofTestFunctionₗ_partialDeriv_ae (q := 1) φ i, h0] with x hx1 hx2
      have hφb : (φ : E₂ → ℝ) = b := rfl
      rw [← hφb, ← hx1, hx2, Pi.zero_apply]
    have hcont : Continuous fun x : E₂ ↦ fderiv ℝ (b : E₂ → ℝ) x (EuclideanSpace.single i 1) :=
      ((b.contDiff (n := 1)).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hzero_on : EqOn (fun x : E₂ ↦ fderiv ℝ (b : E₂ → ℝ) x (EuclideanSpace.single i 1)) 0
        (Metric.ball (0 : E₂) 1) := by
      intro x₀ hx₀
      by_contra hne
      let U : Set E₂ :=
        (fun x : E₂ ↦ fderiv ℝ (b : E₂ → ℝ) x (EuclideanSpace.single i 1)) ⁻¹' ({0}ᶜ) ∩
          Metric.ball (0 : E₂) 1
      have hU_open : IsOpen U := (hcont.isOpen_preimage _ isOpen_compl_singleton).inter
        Metric.isOpen_ball
      have hU_pos : 0 < (volume : Measure E₂) U := hU_open.measure_pos volume ⟨x₀, hne, hx₀⟩
      have hnull : (volume : Measure E₂) U = 0 := by
        have hvol0 : (volume.restrict (Metric.ball (0 : E₂) 1))
            ((fun x : E₂ ↦ fderiv ℝ (b : E₂ → ℝ) x (EuclideanSpace.single i 1)) ⁻¹' ({0}ᶜ)) =
            0 := ae_iff.1 hder0
        rwa [Measure.restrict_apply (hcont.measurable (MeasurableSet.singleton 0).compl)] at hvol0
      exact hU_pos.ne' hnull
    let g : ℝ → ℝ := fun t ↦ b (t • EuclideanSpace.single i (1 : ℝ))
    have hg0 : g 0 = 1 := by
      simpa [g] using b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)
    have hg_half : g (3 / 4) = 0 := by
      refine b.zero_of_le_dist ?_
      rw [dist_zero_right, norm_smul, EuclideanSpace.single,
        PiLp.norm_single (p := 2) (fun _ ↦ ℝ), norm_one, mul_one, Real.norm_eq_abs]
      norm_num [b]
    have hcont_g : Continuous g := b.continuous.comp (continuous_id.smul continuous_const)
    have hgd : ∀ t ∈ Set.Ioo (0 : ℝ) (3 / 4), HasDerivAt g 0 t := fun t ht ↦ by
      have ht_ball : t • EuclideanSpace.single i (1 : ℝ) ∈ Metric.ball (0 : E₂) 1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, EuclideanSpace.single,
          PiLp.norm_single (p := 2) (fun _ ↦ ℝ), norm_one, mul_one, Real.norm_eq_abs,
          abs_of_nonneg ht.1.le]
        linarith [ht.2]
      have hfd : HasFDerivAt (b : E₂ → ℝ)
          (fderiv ℝ (b : E₂ → ℝ) (t • EuclideanSpace.single i 1))
          (t • EuclideanSpace.single i 1) :=
        ((b.contDiff (n := 1)).differentiable one_ne_zero _).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ ↦ s • EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i 1) t := by
        simpa using (hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))
      refine ((hfd.comp_hasDerivAt t hline).congr_deriv ?_)
      simp [hzero_on ht_ball]
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ (0 : ℝ))
      (by norm_num : (0 : ℝ) < 3 / 4) hcont_g.continuousOn hgd
    norm_num [hg0, hg_half] at hc
  exact ⟨u, hp1, hpsum, MemAnisotropicW1p0.ofTestFunctionₗ (fun i ↦ (hp1 i).le) φ,
    hpd_ne 0, hpd_ne 1⟩

end Witness

end Sobolev
