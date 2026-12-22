module

public import PaperLib.Analysis.PDE.WeylChamber.Comparability
public import PaperLib.Analysis.PDE.WeylChamber.ChamberSeparation
public import TauCeti.Analysis.PDE.HeatKernel.Basic

/-!
# The Euclidean `η`-Heat Kernel on a Weyl Chamber and Sharp Neumann Bounds

Given a real inner product space `E`, a subset `R ⊆ E` with reflection group `weylGroup R`, and a
sign character `η : weylGroup R →* ℤˣ`, the Euclidean `η`-heat kernel
`weylEtaHeatKernel R η t x y` constructs mixed Dirichlet--Neumann heat kernels on Weyl chambers by
the method of images.

When `R` is a finite Euclidean root system (`IsFiniteEuclideanRootSystem R`), `weylGroup R` is
finite, so `weylEtaHeatKernel R η` is smooth on `(0, ∞) × E × E`, symmetric in `(x, y)`,
`η`-equivariant in each spatial variable, parabolically scale-invariant, solves the classical heat
equation `(∂_t - Δ_x) p_t^η(x, y) = 0`, vanishes on Dirichlet walls/facets (`η(s_α) = -1`), and has
vanishing normal derivative on Neumann walls/facets (`η(s_α) = 1`). For the trivial character
`weylSignTriv R`, chamber distance monotonicity yields the genuinely sharp two-sided Neumann bound
`p_t(x - y) ≤ p_t^{triv}(x, y) ≤ |W| p_t(x - y)` on `closure (weylChamber R x₀)` together with
uniform chamber ball-volume comparability `|B(x, r) ∩ C_+| ≃ r^d` and compatibility with the
convex-domain Neumann Gaussian estimate at the exact exponential rate `c = 1 / 4`.

## Main declarations

* `WeylChamber.weylEtaHeatKernel`, `WeylChamber.weylEtaHeatKernel_def`,
  `WeylChamber.weylEtaHeatKernel_eq_sum_fintype`, `WeylChamber.weylEtaHeatKernel_empty`,
  `WeylChamber.summable_weylEtaHeatKernel_term`.
* Analytic and boundary properties: `WeylChamber.contDiff_weylEtaHeatKernel_left`,
  `WeylChamber.contDiff_weylEtaHeatKernel_right`, `WeylChamber.contDiffOn_weylEtaHeatKernel`,
  `WeylChamber.weylEtaHeatKernel_symm`, `WeylChamber.weylEtaHeatKernel_apply_left`,
  `WeylChamber.weylEtaHeatKernel_apply_right`, `WeylChamber.weylEtaHeatKernel_smul`,
  `WeylChamber.hasDerivAt_weylEtaHeatKernel`,
  `WeylChamber.weylEtaHeatKernel_eq_zero_of_mem_weylWall`,
  `WeylChamber.weylEtaHeatKernel_eq_zero_of_mem_weylFacet`,
  `WeylChamber.weylEtaHeatKernel_weylSignDet_eq_zero_of_mem_weylWall`,
  `WeylChamber.weylEtaHeatKernel_weylSignDet_eq_zero_of_mem_weylFacet`,
  `WeylChamber.fderiv_weylEtaHeatKernel_apply_eq_zero_of_mem_weylWall`,
  `WeylChamber.fderiv_weylEtaHeatKernel_apply_eq_zero_of_mem_weylFacet`,
  `WeylChamber.inner_gradient_weylEtaHeatKernel_eq_zero_of_mem_weylWall`,
  `WeylChamber.inner_gradient_weylEtaHeatKernel_eq_zero_of_mem_weylFacet`.
* Sharp Neumann bounds and chamber ball volume:
  `WeylChamber.heatKernel_le_weylEtaHeatKernel_triv`,
  `WeylChamber.weylEtaHeatKernel_triv_le_card_mul_heatKernel`,
  `WeylChamber.isUniformlyComparableOn_weylEtaHeatKernel_triv_closure`,
  `WeylChamber.isUniformlyComparableOn_weylEtaHeatKernel_triv`,
  `WeylChamber.exists_measure_ball_inter_weylChamber_bounds`,
  `WeylChamber.isUniformlyComparableOn_measure_ball_inter_weylChamber_closure`,
  `WeylChamber.isUniformlyComparableOn_measure_ball_inter_weylChamber`,
  `WeylChamber.isUniformlyComparableOn_weylEtaHeatKernel_triv_ballVolume_closure`,
  `WeylChamber.isUniformlyComparableOn_weylEtaHeatKernel_triv_ballVolume`,
  `WeylChamber.isGenuinelySharpGaussianOn_weylEtaHeatKernel_triv_closure`,
  `WeylChamber.isGenuinelySharpGaussianOn_weylEtaHeatKernel_triv`,
  `WeylChamber.isQualitativelySharpGaussianOn_weylEtaHeatKernel_triv_closure`,
  `WeylChamber.isQualitativelySharpGaussianOn_weylEtaHeatKernel_triv`.
* `[Nontrivial]` witnesses:
  `WeylChamber.weylEtaHeatKernel_weylSignDet_eq_zero_and_triv_pos_witness`,
  `WeylChamber.weylEtaHeatKernel_weylSignDet_pos_witness`.

## References

* Krzysztof Stempak, *Genuinely sharp estimates for heat kernels on some planar cones being Weyl
  chambers*, arXiv:2401.03957 (2024) (source licensed under CC0 1.0).
-/

@[expose] public section
noncomputable section

namespace WeylChamber

open InnerProductSpace Laplacian Module Real Set
open scoped ContDiff RealInnerProductSpace Topology

/-! ### Definition and finiteness of the Euclidean `η`-heat kernel -/

section EtaHeatKernel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Euclidean `η`-heat kernel associated with a root set `R ⊆ E` and a boundary sign character
`η : weylGroup R →* ℤˣ`, defined by the reflection-principle sum
`∑' g : weylGroup R, ((η g : ℤ) : ℝ) * TauCeti.heatKernel t (g.1 x - y)`. -/
def weylEtaHeatKernel (R : Set E) (η : weylGroup R →* ℤˣ) (t : ℝ) (x y : E) : ℝ :=
  ∑' g : weylGroup R, ((η g : ℤ) : ℝ) * TauCeti.heatKernel t (g.val x - y)

theorem weylEtaHeatKernel_def (R : Set E) (η : weylGroup R →* ℤˣ) (t : ℝ) (x y : E) :
    weylEtaHeatKernel R η t x y =
      ∑' g : weylGroup R, ((η g : ℤ) : ℝ) * TauCeti.heatKernel t (g.val x - y) := rfl

/-- When `weylGroup R` carries a `Fintype` instance, `weylEtaHeatKernel` reduces to the finite sum
over `Finset.univ`. -/
theorem weylEtaHeatKernel_eq_sum_fintype (R : Set E) [Fintype ↥(weylGroup R)]
    (η : weylGroup R →* ℤˣ) (t : ℝ) (x y : E) :
    weylEtaHeatKernel R η t x y =
      ∑ g : weylGroup R, ((η g : ℤ) : ℝ) * TauCeti.heatKernel t (g.val x - y) := by
  rw [weylEtaHeatKernel_def, tsum_fintype]

/-- For the empty root set `∅`, `weylGroup ∅` is trivial and `weylEtaHeatKernel ∅ η t x y` equals
the free Euclidean heat kernel `TauCeti.heatKernel t (x - y)`. -/
@[simp, grind =]
theorem weylEtaHeatKernel_empty (η : weylGroup (∅ : Set E) →* ℤˣ) (t : ℝ) (x y : E) :
    weylEtaHeatKernel (∅ : Set E) η t x y = TauCeti.heatKernel t (x - y) := by
  rw [weylEtaHeatKernel_def, tsum_eq_single (1 : weylGroup (∅ : Set E))]
  · simp
  · intro g hg; refine absurd (Subtype.ext ?_) hg
    have hgmem : g.val ∈ Subgroup.closure (weylReflection '' (∅ : Set E)) := by
      rw [← weylGroup_def]; exact g.property
    simpa using hgmem

/-- When `R` is a finite Euclidean root system, the reflection-principle summands in
`weylEtaHeatKernel R η t x y` are summable because `weylGroup R` is finite. -/
theorem summable_weylEtaHeatKernel_term {R : Set E} (hR : IsFiniteEuclideanRootSystem R)
    (η : weylGroup R →* ℤˣ) (t : ℝ) (x y : E) :
    Summable (fun g : weylGroup R ↦ ((η g : ℤ) : ℝ) * TauCeti.heatKernel t (g.val x - y)) := by
  have : Finite ↥(weylGroup R) := hR.finite_weylGroup; exact Summable.of_finite
end EtaHeatKernel

/-! ### Symmetry, equivariance, parabolic scaling, and Dirichlet vanishing -/

section SymmetryEquivarianceAndScaling
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Symmetry of the `η`-heat kernel in its spatial variables:
`weylEtaHeatKernel R η t x y = weylEtaHeatKernel R η t y x`. -/
theorem weylEtaHeatKernel_symm {R : Set E} (η : weylGroup R →* ℤˣ) (t : ℝ) (x y : E) :
    weylEtaHeatKernel R η t x y = weylEtaHeatKernel R η t y x := by
  rw [weylEtaHeatKernel_def, weylEtaHeatKernel_def, ← (Equiv.inv (weylGroup R)).tsum_eq]
  refine tsum_congr fun g ↦ ?_
  have hη : η g⁻¹ = η g := by rw [map_inv, Int.units_inv_eq_self]
  have hnorm : ‖(g⁻¹).val x - y‖ = ‖g.val y - x‖ := by
    calc ‖(g⁻¹).val x - y‖ = ‖g.val ((g⁻¹).val x - y)‖ := (g.val.norm_map _).symm
      _ = ‖x - g.val y‖ := by
          rw [map_sub]; change ‖g.val (g.val.symm x) - g.val y‖ =
              ‖x - g.val y‖; rw [g.val.apply_symm_apply]
      _ = ‖g.val y - x‖ := norm_sub_rev x (g.val y)
  rw [Equiv.inv_apply, hη, TauCeti.heatKernel_apply, TauCeti.heatKernel_apply, hnorm]

/-- Left `η`-equivariance of `weylEtaHeatKernel`: acting by `h : weylGroup R` on `x` multiplies the
kernel by `η h`. -/
theorem weylEtaHeatKernel_apply_left {R : Set E} (η : weylGroup R →* ℤˣ) (t : ℝ)
    (h : weylGroup R) (x y : E) :
    weylEtaHeatKernel R η t (h.val x) y = ((η h : ℤ) : ℝ) * weylEtaHeatKernel R η t x y := by
  rw [weylEtaHeatKernel_def, weylEtaHeatKernel_def, ← (Equiv.mulRight h⁻¹).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hη : ((η (k * h⁻¹) : ℤ) : ℝ) = ((η h : ℤ) : ℝ) * ((η k : ℤ) : ℝ) := by
    rw [map_mul, map_inv, Int.units_inv_eq_self, Units.val_mul, Int.cast_mul, mul_comm]
  have hact : (k * h⁻¹).val (h.val x) = k.val x := by
    change k.val (h.val.symm (h.val x)) = k.val x; rw [h.val.symm_apply_apply]
  change ((η (k * h⁻¹) : ℤ) : ℝ) * TauCeti.heatKernel t ((k * h⁻¹).val (h.val x) - y) =
    ((η h : ℤ) : ℝ) * (((η k : ℤ) : ℝ) * TauCeti.heatKernel t (k.val x - y))
  rw [hη, hact, mul_assoc]

/-- Right `η`-equivariance of `weylEtaHeatKernel`: acting by `h : weylGroup R` on `y` multiplies
the kernel by `η h`. -/
theorem weylEtaHeatKernel_apply_right {R : Set E} (η : weylGroup R →* ℤˣ) (t : ℝ)
    (h : weylGroup R) (x y : E) :
    weylEtaHeatKernel R η t x (h.val y) = ((η h : ℤ) : ℝ) * weylEtaHeatKernel R η t x y := by
  rw [weylEtaHeatKernel_symm η t x (h.val y), weylEtaHeatKernel_apply_left η t h y x,
    weylEtaHeatKernel_symm η t y x]

/-- Parabolic scaling of `weylEtaHeatKernel`: for `lam > 0` and `t > 0`,
`weylEtaHeatKernel R η (lam ^ 2 * t) (lam • x) (lam • y) = lam ^ (-d) * weylEtaHeatKernel R η t x y`
where `d = Module.finrank ℝ E`. -/
theorem weylEtaHeatKernel_smul {R : Set E} (η : weylGroup R →* ℤˣ) {lam t : ℝ}
    (hlam : 0 < lam) (ht : 0 < t) (x y : E) :
    weylEtaHeatKernel R η (lam ^ 2 * t) (lam • x) (lam • y) =
      lam ^ (-(Module.finrank ℝ E : ℝ)) * weylEtaHeatKernel R η t x y := by
  rw [weylEtaHeatKernel_def, weylEtaHeatKernel_def, ← tsum_mul_left]
  refine tsum_congr fun g ↦ ?_
  have _ := ht
  have hvec : g.val (lam • x) - lam • y = lam • (g.val x - y) := by rw [map_smul, smul_sub]
  have hscale := TauCeti.heatKernel_mul_eq_mul_heatKernel_smul (s := t) (sq_nonneg lam)
    (lam • (g.val x - y))
  have hsqrt : (Real.sqrt (lam ^ 2))⁻¹ = lam⁻¹ := by rw [Real.sqrt_sq hlam.le]
  have hpow : (lam⁻¹) ^ Module.finrank ℝ E = lam ^ (-(Module.finrank ℝ E : ℝ)) := by
    rw [inv_pow, ← Real.rpow_natCast, Real.rpow_neg hlam.le]
  rw [hvec, hscale, hsqrt, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul, hpow]; ring

/-- Homogeneous Dirichlet boundary condition on a reflection wall: if `α ∈ R` satisfies
`η s_α = -1`, then `weylEtaHeatKernel R η t x y = 0` for every `x ∈ weylWall α`. -/
theorem weylEtaHeatKernel_eq_zero_of_mem_weylWall {R : Set E} {η : weylGroup R →* ℤˣ}
    {α : E} (hα : α ∈ R) (hη : η ⟨weylReflection α, weylReflection_mem_weylGroup hα⟩ = -1)
    (t : ℝ) {x : E} (hx : x ∈ weylWall α) (y : E) :
    weylEtaHeatKernel R η t x y = 0 := by
  let sα : weylGroup R := ⟨weylReflection α, weylReflection_mem_weylGroup hα⟩
  have hfix : sα.val x = x := weylReflection_eq_self_iff.mpr (mem_weylWall_iff.mp hx)
  have heq := weylEtaHeatKernel_apply_left η t sα x y
  rw [hfix, hη] at heq; norm_num at heq; linarith

/-- Homogeneous Dirichlet boundary condition on a chamber facet: if `α ∈ R` satisfies `η s_α = -1`,
then `weylEtaHeatKernel R η t x y = 0` for every `x ∈ weylFacet R x₀ α`. -/
theorem weylEtaHeatKernel_eq_zero_of_mem_weylFacet {R : Set E} {η : weylGroup R →* ℤˣ}
    {x₀ α : E} (hα : α ∈ R) (hη : η ⟨weylReflection α, weylReflection_mem_weylGroup hα⟩ = -1)
    (t : ℝ) {x : E} (hx : x ∈ weylFacet R x₀ α) (y : E) :
    weylEtaHeatKernel R η t x y = 0 :=
  weylEtaHeatKernel_eq_zero_of_mem_weylWall hα hη t
    (mem_weylWall_iff.mpr (mem_weylFacet_iff.mp hx).2) y
end SymmetryEquivarianceAndScaling

/-! ### Smoothness and Fréchet-derivative Neumann boundary conditions -/

section SmoothnessAndFDerivBoundary
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a finite Euclidean root system `R`, `x ↦ weylEtaHeatKernel R η t x y` is smooth (`C^∞`). -/
theorem contDiff_weylEtaHeatKernel_left {R : Set E} (hR : IsFiniteEuclideanRootSystem R)
    (η : weylGroup R →* ℤˣ) (t : ℝ) (y : E) :
    ContDiff ℝ ∞ (fun x ↦ weylEtaHeatKernel R η t x y) := by
  have : Finite ↥(weylGroup R) := hR.finite_weylGroup; cases nonempty_fintype ↥(weylGroup R)
  have hfun : (fun x ↦ weylEtaHeatKernel R η t x y) =
      fun x ↦ ∑ g : weylGroup R, ((η g : ℤ) : ℝ) * TauCeti.heatKernel t (g.val x - y) :=
    funext fun x ↦ weylEtaHeatKernel_eq_sum_fintype R η t x y
  rw [hfun]; exact ContDiff.sum fun g _ ↦ contDiff_const.mul <|
    (TauCeti.contDiff_heatKernel t).comp (g.val.contDiff.sub contDiff_const)

/-- For a finite Euclidean root system `R`, `y ↦ weylEtaHeatKernel R η t x y` is smooth (`C^∞`). -/
theorem contDiff_weylEtaHeatKernel_right {R : Set E} (hR : IsFiniteEuclideanRootSystem R)
    (η : weylGroup R →* ℤˣ) (t : ℝ) (x : E) :
    ContDiff ℝ ∞ (fun y ↦ weylEtaHeatKernel R η t x y) := by
  have hfun : (fun y ↦ weylEtaHeatKernel R η t x y) = fun y ↦ weylEtaHeatKernel R η t y x :=
    funext fun y ↦ weylEtaHeatKernel_symm η t x y
  rw [hfun]; exact contDiff_weylEtaHeatKernel_left hR η t x

/-- Joint space-time smoothness of `weylEtaHeatKernel` on `(0, ∞) × E × E` for a finite Euclidean
root system `R`. -/
theorem contDiffOn_weylEtaHeatKernel {R : Set E} (hR : IsFiniteEuclideanRootSystem R)
    (η : weylGroup R →* ℤˣ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E × E ↦ weylEtaHeatKernel R η p.1 p.2.1 p.2.2) {p | 0 < p.1} := by
  have : Finite ↥(weylGroup R) := hR.finite_weylGroup; cases nonempty_fintype ↥(weylGroup R)
  have hfun : (fun p : ℝ × E × E ↦ weylEtaHeatKernel R η p.1 p.2.1 p.2.2) =
      fun p : ℝ × E × E ↦ ∑ g : weylGroup R,
        ((η g : ℤ) : ℝ) * TauCeti.heatKernel p.1 (g.val p.2.1 - p.2.2) :=
    funext fun p ↦ weylEtaHeatKernel_eq_sum_fintype R η p.1 p.2.1 p.2.2
  rw [hfun]; refine ContDiffOn.sum fun g _ ↦ contDiffOn_const.mul ?_
  have hterm : (fun p : ℝ × E × E ↦ TauCeti.heatKernel p.1 (g.val p.2.1 - p.2.2)) =
      fun p : ℝ × E × E ↦ (4 * Real.pi * p.1) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖g.val p.2.1 - p.2.2‖ ^ 2 / (4 * p.1)) :=
    funext fun p ↦ TauCeti.heatKernel_apply p.1 (g.val p.2.1 - p.2.2)
  rw [hterm]
  have hpow : ContDiffOn ℝ ∞
      (fun p : ℝ × E × E ↦ (4 * Real.pi * p.1) ^ (-(Module.finrank ℝ E : ℝ) / 2)) {p | 0 < p.1} :=
    (contDiff_const.mul contDiff_fst).contDiffOn.rpow_const_of_ne fun _ (hp : 0 < _) ↦ by positivity
  have hdiff : ContDiff ℝ ∞ (fun p : ℝ × E × E ↦ g.val p.2.1 - p.2.2) :=
    (g.val.contDiff.comp (contDiff_fst.comp contDiff_snd)).sub (contDiff_snd.comp contDiff_snd)
  have hnum : ContDiffOn ℝ ∞ (fun p : ℝ × E × E ↦ -‖g.val p.2.1 - p.2.2‖ ^ 2) {p | 0 < p.1} :=
    ((contDiff_norm_sq ℝ).comp hdiff).neg.contDiffOn
  have hden : ContDiffOn ℝ ∞ (fun p : ℝ × E × E ↦ 4 * p.1) {p | 0 < p.1} :=
    (contDiff_const.mul contDiff_fst).contDiffOn
  exact hpow.mul ((hnum.div hden fun _ (hp : 0 < _) ↦ by positivity).exp)

/-- Homogeneous Neumann normal-derivative boundary condition (Fréchet derivative form) on a
reflection wall: if `α ∈ R` satisfies `η s_α = 1`, then the directional derivative along `α` of
`z ↦ weylEtaHeatKernel R η t z y` vanishes at every `x ∈ weylWall α`. -/
theorem fderiv_weylEtaHeatKernel_apply_eq_zero_of_mem_weylWall {R : Set E}
    (hR : IsFiniteEuclideanRootSystem R) {η : weylGroup R →* ℤˣ} {α : E} (hα : α ∈ R)
    (hη : η ⟨weylReflection α, weylReflection_mem_weylGroup hα⟩ = 1)
    (t : ℝ) {x : E} (hx : x ∈ weylWall α) (y : E) :
    fderiv ℝ (fun z ↦ weylEtaHeatKernel R η t z y) x α = 0 := by
  let f : E → ℝ := fun z ↦ weylEtaHeatKernel R η t z y
  let sα : weylGroup R := ⟨weylReflection α, weylReflection_mem_weylGroup hα⟩
  have hcomp : f ∘ weylReflection α = f := funext fun z ↦ by
    change weylEtaHeatKernel R η t (sα.val z) y = f z
    rw [weylEtaHeatKernel_apply_left η t sα z y, hη]; simp [f]
  have hfix : weylReflection α x = x := weylReflection_eq_self_iff.mpr (mem_weylWall_iff.mp hx)
  have hf : DifferentiableAt ℝ f x :=
    ((contDiff_weylEtaHeatKernel_left hR η t y).differentiable (by simp)).differentiableAt
  have hf_refl : HasFDerivAt f (fderiv ℝ f x) (weylReflection α x) := by
    rw [hfix]; exact hf.hasFDerivAt
  have hchain : HasFDerivAt (f ∘ weylReflection α)
      ((fderiv ℝ f x).comp (weylReflection α).toContinuousLinearEquiv.toContinuousLinearMap) x :=
    hf_refl.comp x (weylReflection α).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  rw [hcomp] at hchain
  have happ := ContinuousLinearMap.ext_iff.mp hchain.fderiv α
  change fderiv ℝ f x α = fderiv ℝ f x (weylReflection α α) at happ
  rw [weylReflection_apply_self, map_neg] at happ; linarith

/-- Homogeneous Neumann normal-derivative boundary condition (Fréchet derivative form) on a chamber
facet: if `α ∈ R` satisfies `η s_α = 1`, then the directional derivative along `α` vanishes at
every `x ∈ weylFacet R x₀ α`. -/
theorem fderiv_weylEtaHeatKernel_apply_eq_zero_of_mem_weylFacet {R : Set E}
    (hR : IsFiniteEuclideanRootSystem R) {η : weylGroup R →* ℤˣ} {x₀ α : E} (hα : α ∈ R)
    (hη : η ⟨weylReflection α, weylReflection_mem_weylGroup hα⟩ = 1)
    (t : ℝ) {x : E} (hx : x ∈ weylFacet R x₀ α) (y : E) :
    fderiv ℝ (fun z ↦ weylEtaHeatKernel R η t z y) x α = 0 :=
  fderiv_weylEtaHeatKernel_apply_eq_zero_of_mem_weylWall hR hα hη t
    (mem_weylWall_iff.mpr (mem_weylFacet_iff.mp hx).2) y

end SmoothnessAndFDerivBoundary

/-! ### Gradient form of the Neumann boundary condition -/

section GradientBoundary
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Homogeneous Neumann normal-derivative boundary condition (gradient inner-product form) on a
reflection wall: if `α ∈ R` satisfies `η s_α = 1`, then
`⟪gradient (fun z ↦ weylEtaHeatKernel R η t z y) x, α⟫ = 0` for every `x ∈ weylWall α`. -/
theorem inner_gradient_weylEtaHeatKernel_eq_zero_of_mem_weylWall {R : Set E}
    (hR : IsFiniteEuclideanRootSystem R) {η : weylGroup R →* ℤˣ} {α : E} (hα : α ∈ R)
    (hη : η ⟨weylReflection α, weylReflection_mem_weylGroup hα⟩ = 1)
    (t : ℝ) {x : E} (hx : x ∈ weylWall α) (y : E) :
    ⟪_root_.gradient (fun z ↦ weylEtaHeatKernel R η t z y) x, α⟫_ℝ = 0 := by
  rw [inner_gradient_left]
  exact fderiv_weylEtaHeatKernel_apply_eq_zero_of_mem_weylWall hR hα hη t hx y

/-- Homogeneous Neumann normal-derivative boundary condition (gradient inner-product form) on a
chamber facet: if `α ∈ R` satisfies `η s_α = 1`, then
`⟪gradient (fun z ↦ weylEtaHeatKernel R η t z y) x, α⟫ = 0` for every `x ∈ weylFacet R x₀ α`. -/
theorem inner_gradient_weylEtaHeatKernel_eq_zero_of_mem_weylFacet {R : Set E}
    (hR : IsFiniteEuclideanRootSystem R) {η : weylGroup R →* ℤˣ} {x₀ α : E} (hα : α ∈ R)
    (hη : η ⟨weylReflection α, weylReflection_mem_weylGroup hα⟩ = 1)
    (t : ℝ) {x : E} (hx : x ∈ weylFacet R x₀ α) (y : E) :
    ⟪_root_.gradient (fun z ↦ weylEtaHeatKernel R η t z y) x, α⟫_ℝ = 0 := by
  rw [inner_gradient_left]
  exact fderiv_weylEtaHeatKernel_apply_eq_zero_of_mem_weylFacet hR hα hη t hx y

end GradientBoundary

/-! ### Classical heat equation and determinant Dirichlet boundary specialization -/

section HeatEquationAndDetBoundary
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma laplacian_finset_sum {ι : Type*} (s : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ 2 (f i)) (x : E) :
    Δ (fun z ↦ ∑ i ∈ s, f i z) x = ∑ i ∈ s, Δ (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hfa : ContDiff ℝ 2 (f a) := hf a (Finset.mem_insert_self a t)
    have hft : ContDiff ℝ 2 (fun z ↦ ∑ i ∈ t, f i z) :=
      ContDiff.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun z ↦ ∑ i ∈ insert a t, f i z) = f a + fun z ↦ ∑ i ∈ t, f i z := by
      ext z; simp [Finset.sum_insert ha]
    rw [hfun, hfa.contDiffAt.laplacian_add hft.contDiffAt, Finset.sum_insert ha,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Classical heat equation for `weylEtaHeatKernel`: for a finite Euclidean root system `R`, any
`y : E`, and `t > 0`, `s ↦ weylEtaHeatKernel R η s x y` has time derivative at `t` equal to the
spatial Laplacian `Δ (fun z ↦ weylEtaHeatKernel R η t z y) x`. -/
theorem hasDerivAt_weylEtaHeatKernel {R : Set E} (hR : IsFiniteEuclideanRootSystem R)
    (η : weylGroup R →* ℤˣ) {t : ℝ} (ht : 0 < t) (x y : E) :
    HasDerivAt (fun s ↦ weylEtaHeatKernel R η s x y)
      (Laplacian.laplacian (fun z ↦ weylEtaHeatKernel R η t z y) x) t := by
  have : Finite ↥(weylGroup R) := hR.finite_weylGroup
  cases nonempty_fintype ↥(weylGroup R)
  have htime : (fun s ↦ weylEtaHeatKernel R η s x y) =
      fun s ↦ ∑ g : weylGroup R, ((η g : ℤ) : ℝ) * TauCeti.heatKernel s (g.val x - y) :=
    funext fun s ↦ weylEtaHeatKernel_eq_sum_fintype R η s x y
  have hspace : (fun z ↦ weylEtaHeatKernel R η t z y) =
      fun z ↦ ∑ g : weylGroup R, ((η g : ℤ) : ℝ) * TauCeti.heatKernel t (g.val z - y) :=
    funext fun z ↦ weylEtaHeatKernel_eq_sum_fintype R η t z y
  rw [htime, hspace]
  have hd : HasDerivAt
      (fun s ↦ ∑ g : weylGroup R, ((η g : ℤ) : ℝ) * TauCeti.heatKernel s (g.val x - y))
      (∑ g : weylGroup R,
        ((η g : ℤ) : ℝ) * Δ (TauCeti.heatKernel t : E → ℝ) (g.val x - y)) t :=
    HasDerivAt.fun_sum fun (g : weylGroup R) _ ↦
      (TauCeti.hasDerivAt_heatKernel ht (g.val x - y)).const_mul _
  refine hd.congr_deriv ?_; symm
  have hlap := laplacian_finset_sum (Finset.univ : Finset (weylGroup R))
    (fun (g : weylGroup R) (z : E) ↦ ((η g : ℤ) : ℝ) * TauCeti.heatKernel t (g.val z - y))
    (fun (g : weylGroup R) _ ↦ contDiff_const.mul <|
      (TauCeti.contDiff_heatKernel t).comp (g.val.contDiff.sub contDiff_const)) x
  rw [hlap]; refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hsmul : (fun z ↦ ((η g : ℤ) : ℝ) * TauCeti.heatKernel t (g.val z - y)) =
      ((η g : ℤ) : ℝ) • fun z ↦ TauCeti.heatKernel t (g.val z - y) := rfl
  have hcg : ContDiffAt ℝ 2 (fun z ↦ TauCeti.heatKernel t (g.val z - y)) x :=
    ((TauCeti.contDiff_heatKernel t).comp (g.val.contDiff.sub contDiff_const)).contDiffAt
  rw [hsmul, InnerProductSpace.laplacian_smul _ hcg, smul_eq_mul]; congr 1
  have hshift : (fun z ↦ TauCeti.heatKernel t (g.val z - y)) =
      (fun w ↦ TauCeti.heatKernel t (w + -y)) ∘ g.val := funext fun _ ↦ by simp [sub_eq_add_neg]
  rw [hshift, TauCeti.laplacian_comp_linearIsometryEquiv_right, Function.comp_apply,
    TauCeti.laplacian_comp_add_right]; simp [sub_eq_add_neg]

/-- Specialization of Dirichlet wall vanishing to `weylSignDet R`: for any root `α ∈ R` of a finite
Euclidean root system and any `x ∈ weylWall α`,
`weylEtaHeatKernel R (weylSignDet R) t x y = 0`. -/
theorem weylEtaHeatKernel_weylSignDet_eq_zero_of_mem_weylWall {R : Set E}
    (hR : IsFiniteEuclideanRootSystem R) {α : E} (hα : α ∈ R) (t : ℝ)
    {x : E} (hx : x ∈ weylWall α) (y : E) :
    weylEtaHeatKernel R (weylSignDet R) t x y = 0 :=
  weylEtaHeatKernel_eq_zero_of_mem_weylWall hα (weylSignDet_weylReflection hR hα) t hx y

/-- Specialization of Dirichlet facet vanishing to `weylSignDet R`: for any root `α ∈ R` of a
finite Euclidean root system and any `x ∈ weylFacet R x₀ α`,
`weylEtaHeatKernel R (weylSignDet R) t x y = 0`. -/
theorem weylEtaHeatKernel_weylSignDet_eq_zero_of_mem_weylFacet {R : Set E}
    (hR : IsFiniteEuclideanRootSystem R) {x₀ α : E} (hα : α ∈ R) (t : ℝ)
    {x : E} (hx : x ∈ weylFacet R x₀ α) (y : E) :
    weylEtaHeatKernel R (weylSignDet R) t x y = 0 :=
  weylEtaHeatKernel_eq_zero_of_mem_weylFacet hα (weylSignDet_weylReflection hR hα) t hx y

end HeatEquationAndDetBoundary

/-! ### Pointwise genuinely sharp Neumann heat-kernel bounds -/

section PointwiseNeumannBounds
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Lower bound for the trivial-character (Neumann) `η`-heat kernel: for `t > 0` and all
`x, y : E`, `TauCeti.heatKernel t (x - y) ≤ weylEtaHeatKernel R (weylSignTriv R) t x y`. -/
theorem heatKernel_le_weylEtaHeatKernel_triv {R : Set E} (hR : IsFiniteEuclideanRootSystem R)
    {t : ℝ} (ht : 0 < t) (x y : E) :
    TauCeti.heatKernel t (x - y) ≤ weylEtaHeatKernel R (weylSignTriv R) t x y := by
  have : Finite ↥(weylGroup R) := hR.finite_weylGroup
  cases nonempty_fintype ↥(weylGroup R)
  rw [weylEtaHeatKernel_eq_sum_fintype]
  have hle := Finset.single_le_sum
    (f := fun g : weylGroup R ↦ ((weylSignTriv R g : ℤ) : ℝ) * TauCeti.heatKernel t (g.val x - y))
    (fun g _ ↦ by rw [weylSignTriv_apply]; simpa using (TauCeti.heatKernel_pos ht (g.val x - y)).le)
    (Finset.mem_univ (1 : weylGroup R))
  simpa using hle

/-- Upper bound for the trivial-character (Neumann) `η`-heat kernel on `closure (weylChamber R x₀)`:
for `t > 0` and `x, y ∈ closure (weylChamber R x₀)`,
`weylEtaHeatKernel R (weylSignTriv R) t x y ≤ |W| * TauCeti.heatKernel t (x - y)`. -/
theorem weylEtaHeatKernel_triv_le_card_mul_heatKernel {R : Set E}
    (hR : IsFiniteEuclideanRootSystem R) {x₀ : E} (hx₀ : x₀ ∉ weylWallUnion R)
    {t : ℝ} (ht : 0 < t) {x y : E} (hx : x ∈ closure (weylChamber R x₀))
    (hy : y ∈ closure (weylChamber R x₀)) :
    weylEtaHeatKernel R (weylSignTriv R) t x y ≤
      (Nat.card ↥(weylGroup R) : ℝ) * TauCeti.heatKernel t (x - y) := by
  have : Finite ↥(weylGroup R) := hR.finite_weylGroup
  cases nonempty_fintype ↥(weylGroup R)
  rw [weylEtaHeatKernel_eq_sum_fintype, Nat.card_eq_fintype_card]
  calc ∑ g : weylGroup R, ((weylSignTriv R g : ℤ) : ℝ) * TauCeti.heatKernel t (g.val x - y)
      ≤ ∑ _g : weylGroup R, TauCeti.heatKernel t (x - y) := by
        refine Finset.sum_le_sum fun g _ ↦ ?_
        rw [weylSignTriv_apply]
        simp only [Units.val_one, Int.cast_one, one_mul]
        have hdist := norm_sub_le_norm_apply_sub_of_mem_closure_weylChamber hR hx₀ hx hy g.property
        have hsq : ‖x - y‖ ^ 2 ≤ ‖g.val x - y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdist 2
        have hexp : -‖g.val x - y‖ ^ 2 / (4 * t) ≤ -‖x - y‖ ^ 2 / (4 * t) := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_right hsq (by positivity)
        rw [TauCeti.heatKernel_apply, TauCeti.heatKernel_apply]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
    _ = (Fintype.card ↥(weylGroup R) : ℝ) * TauCeti.heatKernel t (x - y) := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- On `closure (weylChamber R x₀) × closure (weylChamber R x₀) × (0, ∞)`, the Neumann heat kernel
`weylEtaHeatKernel R (weylSignTriv R)` is uniformly comparable to the whole-space Euclidean heat
kernel `TauCeti.heatKernel`. -/
theorem isUniformlyComparableOn_weylEtaHeatKernel_triv_closure {R : Set E}
    (hR : IsFiniteEuclideanRootSystem R) {x₀ : E} (hx₀ : x₀ ∉ weylWallUnion R) :
    IsUniformlyComparableOn
      {p : E × E × ℝ | p.1 ∈ closure (weylChamber R x₀) ∧
        p.2.1 ∈ closure (weylChamber R x₀) ∧ 0 < p.2.2}
      (fun p ↦ weylEtaHeatKernel R (weylSignTriv R) p.2.2 p.1 p.2.1)
      (fun p ↦ TauCeti.heatKernel p.2.2 (p.1 - p.2.1)) := by
  have : Finite ↥(weylGroup R) := hR.finite_weylGroup
  rw [isUniformlyComparableOn_iff_exists_pos]
  refine ⟨1, (Nat.card ↥(weylGroup R) : ℝ), zero_lt_one, Nat.cast_pos.mpr Nat.card_pos, ?_⟩
  rintro ⟨x, y, t⟩ ⟨hx, hy, ht⟩
  refine ⟨TauCeti.heatKernel_pos ht (x - y), ?_,
    weylEtaHeatKernel_triv_le_card_mul_heatKernel hR hx₀ ht hx hy⟩
  rw [one_mul]; exact heatKernel_le_weylEtaHeatKernel_triv hR ht x y

/-- On `weylChamber R x₀ × weylChamber R x₀ × (0, ∞)`, the Neumann heat kernel
`weylEtaHeatKernel R (weylSignTriv R)` is uniformly comparable to `TauCeti.heatKernel`. -/
theorem isUniformlyComparableOn_weylEtaHeatKernel_triv {R : Set E}
    (hR : IsFiniteEuclideanRootSystem R) {x₀ : E} (hx₀ : x₀ ∉ weylWallUnion R) :
    IsUniformlyComparableOn
      {p : E × E × ℝ | p.1 ∈ weylChamber R x₀ ∧ p.2.1 ∈ weylChamber R x₀ ∧ 0 < p.2.2}
      (fun p ↦ weylEtaHeatKernel R (weylSignTriv R) p.2.2 p.1 p.2.1)
      (fun p ↦ TauCeti.heatKernel p.2.2 (p.1 - p.2.1)) :=
  (isUniformlyComparableOn_weylEtaHeatKernel_triv_closure hR hx₀).mono_set (by
    rintro _ ⟨hx, hy, ht⟩; exact ⟨subset_closure hx, subset_closure hy, ht⟩)

end PointwiseNeumannBounds

/-! ### Uniform chamber ball volume and convex-domain Neumann Gaussian compatibility -/

section ChamberBallVolumeAndNeumannGaussian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Uniform chamber ball-volume bounds: for any finite Euclidean root system `R` on `E` and any
`x₀ : E`, there exists `c₀ ∈ (0, 1]` depending only on `E` and `weylChamber R x₀` such that
`c₀ * |B(0, 1)| * r^d ≤ |B(x, r) ∩ C_+| ≤ |B(0, 1)| * r^d` for all `x ∈ closure (weylChamber R x₀)`
and `r > 0`. -/
theorem exists_measure_ball_inter_weylChamber_bounds {R : Set E}
    (hR : IsFiniteEuclideanRootSystem R) (x₀ : E) :
    ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ closure (weylChamber R x₀), ∀ r > 0,
      c₀ * (MeasureTheory.volume (Metric.ball (0 : E) 1)).toReal * r ^ Module.finrank ℝ E ≤
        (MeasureTheory.volume (Metric.ball x r ∩ weylChamber R x₀)).toReal ∧
      (MeasureTheory.volume (Metric.ball x r ∩ weylChamber R x₀)).toReal ≤
        (MeasureTheory.volume (Metric.ball (0 : E) 1)).toReal * r ^ Module.finrank ℝ E := by
  have hupper : ∀ (x : E) {r : ℝ}, 0 < r →
      (MeasureTheory.volume (Metric.ball x r ∩ weylChamber R x₀)).toReal ≤
        (MeasureTheory.volume (Metric.ball (0 : E) 1)).toReal * r ^ Module.finrank ℝ E := by
    intro x r hr
    have hle := ENNReal.toReal_mono
      (MeasureTheory.measure_ball_lt_top (μ := MeasureTheory.volume) (x := x) (r := r)).ne
      (MeasureTheory.measure_mono (Set.inter_subset_left (t := weylChamber R x₀)))
    rwa [MeasureTheory.Measure.addHaar_ball_of_pos MeasureTheory.volume x hr, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le _), mul_comm] at hle
  by_cases hsub : Subsingleton E
  · refine ⟨1, ⟨zero_lt_one, le_rfl⟩, fun x _ r hr ↦ ⟨?_, hupper x hr⟩⟩
    have hcham_univ : weylChamber R x₀ = Set.univ := by
      ext y; simp only [Set.mem_univ, iff_true]; rw [hsub.elim y x₀]; exact mem_weylChamber_self
    have hball_eq : Metric.ball x r ∩ weylChamber R x₀ = Metric.ball (0 : E) 1 := by
      rw [hcham_univ, Set.inter_univ, hsub.elim x 0]; ext y; simp [hsub.elim y 0, hr]
    rw [Module.finrank_zero_of_subsingleton, pow_zero, one_mul, mul_one, hball_eq]
  · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
    have hex_nz : ∃ v ∈ weylChamber R x₀, v ≠ 0 := by
      by_cases hx₀0 : x₀ = 0
      · obtain ⟨v, hv⟩ := exists_ne (0 : E)
        refine ⟨v, hx₀0 ▸ mem_weylChamber_iff.mpr fun α hα ↦ ?_, hv⟩
        have hpos := (mem_posRoots_iff.mp hα).2; rw [inner_zero_right] at hpos
        exact absurd hpos (lt_irrefl 0)
      · exact ⟨x₀, mem_weylChamber_self, hx₀0⟩
    obtain ⟨v, hv_mem, hv_ne⟩ := hex_nz
    have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let u₀ : E := (2 * ‖v‖)⁻¹ • v
    have hu₀_mem : u₀ ∈ weylChamber R x₀ := mem_weylChamber_iff.mpr fun α hα ↦ by
      rw [real_inner_smul_left]; exact mul_pos (inv_pos.mpr (by positivity)) (hv_mem α hα)
    have hu₀_norm : ‖u₀‖ = 2⁻¹ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)), mul_inv, mul_assoc,
        inv_mul_cancel₀ hv_norm_pos.ne', mul_one]
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp (isOpen_weylChamber hR.finite x₀) u₀ hu₀_mem
    let δ : ℝ := min ε 2⁻¹
    have hδ_pos : 0 < δ := lt_min hε_pos (by norm_num)
    have hδ_le_half : δ ≤ 2⁻¹ := min_le_right ε 2⁻¹
    have hδ_sub : Metric.ball u₀ δ ⊆ weylChamber R x₀ :=
      (Metric.ball_subset_ball (min_le_left ε 2⁻¹)).trans hε_sub
    refine ⟨δ ^ Module.finrank ℝ E, ⟨pow_pos hδ_pos _,
      pow_le_one₀ hδ_pos.le (hδ_le_half.trans (by norm_num))⟩, fun x hx r hr ↦ ⟨?_, hupper x hr⟩⟩
    have hsub_ball : Metric.ball (x + r • u₀) (r * δ) ⊆ Metric.ball x r ∩ weylChamber R x₀ := by
      intro y hy; let w : E := r⁻¹ • (y - x)
      have hy_eq : y = x + r • w := by
        dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
      have hw_dist : ‖w - u₀‖ < δ := by
        have hdiff : y - (x + r • u₀) = r • (w - u₀) := by rw [smul_sub, hy_eq]; abel
        have hy_norm : ‖y - (x + r • u₀)‖ < r * δ := by
          simpa [dist_eq_norm] using Metric.mem_ball.mp hy
        rw [hdiff, norm_smul, Real.norm_of_nonneg hr.le] at hy_norm
        exact lt_of_mul_lt_mul_left hy_norm hr.le
      have hw_mem : w ∈ weylChamber R x₀ := hδ_sub (by simpa [dist_eq_norm] using hw_dist)
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, hy_eq, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hr.le]
        have hw_norm : ‖w‖ < 1 := calc
          ‖w‖ = ‖(w - u₀) + u₀‖ := by abel_nf
          _ ≤ ‖w - u₀‖ + ‖u₀‖ := norm_add_le _ _
          _ < δ + 2⁻¹ := by rw [hu₀_norm]; linarith
          _ ≤ 1 := by linarith
        nlinarith
      · rw [closure_weylChamber_eq] at hx
        exact mem_weylChamber_iff.mpr fun α hα ↦ by
          rw [hy_eq, inner_add_left, real_inner_smul_left]
          exact add_pos_of_nonneg_of_pos (hx α hα) (mul_pos hr (hw_mem α hα))
    have hmono := ENNReal.toReal_mono
      ((MeasureTheory.measure_ball_lt_top (μ := MeasureTheory.volume) (x := x) (r := r)).trans_le'
        (MeasureTheory.measure_mono Set.inter_subset_left)).ne
      (MeasureTheory.measure_mono hsub_ball)
    rw [MeasureTheory.Measure.addHaar_ball_of_pos MeasureTheory.volume (x + r • u₀)
        (mul_pos hr hδ_pos), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg (mul_pos hr hδ_pos).le _), mul_pow] at hmono
    linarith

private lemma toReal_volume_unitBall_pos :
    0 < (MeasureTheory.volume (Metric.ball (0 : E) 1)).toReal :=
  ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos MeasureTheory.volume (Metric.nonempty_ball.mpr zero_lt_one)).ne'
    (MeasureTheory.measure_ball_lt_top (μ := MeasureTheory.volume) (x := (0 : E)) (r := 1)).ne

/-- Uniform comparability `|B(x, r) ∩ C_+| ≃ r^d` on `closure (weylChamber R x₀) × (0, ∞)`. -/
theorem isUniformlyComparableOn_measure_ball_inter_weylChamber_closure {R : Set E}
    (hR : IsFiniteEuclideanRootSystem R) (x₀ : E) :
    IsUniformlyComparableOn
      {p : E × ℝ | p.1 ∈ closure (weylChamber R x₀) ∧ 0 < p.2}
      (fun p ↦ (MeasureTheory.volume (Metric.ball p.1 p.2 ∩ weylChamber R x₀)).toReal)
      (fun p ↦ p.2 ^ Module.finrank ℝ E) := by
  obtain ⟨c₀, hc₀, hbounds⟩ := exists_measure_ball_inter_weylChamber_bounds hR x₀
  have hω : 0 < (MeasureTheory.volume (Metric.ball (0 : E) 1)).toReal := toReal_volume_unitBall_pos
  rw [isUniformlyComparableOn_iff_exists_pos]
  refine ⟨c₀ * (MeasureTheory.volume (Metric.ball (0 : E) 1)).toReal,
    (MeasureTheory.volume (Metric.ball (0 : E) 1)).toReal, mul_pos hc₀.1 hω, hω, ?_⟩
  rintro ⟨x, r⟩ ⟨hx, hr⟩
  obtain ⟨hlo, hhi⟩ := hbounds x hx r hr
  exact ⟨pow_pos hr _, hlo, hhi⟩

/-- Uniform comparability `|B(x, r) ∩ C_+| ≃ r^d` on `weylChamber R x₀ × (0, ∞)`. -/
theorem isUniformlyComparableOn_measure_ball_inter_weylChamber {R : Set E}
    (hR : IsFiniteEuclideanRootSystem R) (x₀ : E) :
    IsUniformlyComparableOn
      {p : E × ℝ | p.1 ∈ weylChamber R x₀ ∧ 0 < p.2}
      (fun p ↦ (MeasureTheory.volume (Metric.ball p.1 p.2 ∩ weylChamber R x₀)).toReal)
      (fun p ↦ p.2 ^ Module.finrank ℝ E) :=
  (isUniformlyComparableOn_measure_ball_inter_weylChamber_closure hR x₀).mono_set (by
    rintro _ ⟨hx, hr⟩; exact ⟨subset_closure hx, hr⟩)

/-- Convex-domain Neumann Gaussian compatibility on `closure (weylChamber R x₀)`: uniformly in
`x, y ∈ closure (weylChamber R x₀)` and `t > 0`, `weylEtaHeatKernel R (weylSignTriv R) t x y` is
comparable to `|B(x, √t) ∩ C_+|⁻¹ * exp(-‖x - y‖² / (4 t))`. -/
theorem isUniformlyComparableOn_weylEtaHeatKernel_triv_ballVolume_closure {R : Set E}
    (hR : IsFiniteEuclideanRootSystem R) {x₀ : E} (hx₀ : x₀ ∉ weylWallUnion R) :
    IsUniformlyComparableOn
      {p : E × E × ℝ | p.1 ∈ closure (weylChamber R x₀) ∧
        p.2.1 ∈ closure (weylChamber R x₀) ∧ 0 < p.2.2}
      (fun p ↦ weylEtaHeatKernel R (weylSignTriv R) p.2.2 p.1 p.2.1)
      (fun p ↦ ((MeasureTheory.volume
          (Metric.ball p.1 (Real.sqrt p.2.2) ∩ weylChamber R x₀)).toReal)⁻¹ *
        Real.exp (-‖p.1 - p.2.1‖ ^ 2 / (4 * p.2.2))) := by
  let S : Set (E × E × ℝ) :=
    {p | p.1 ∈ closure (weylChamber R x₀) ∧ p.2.1 ∈ closure (weylChamber R x₀) ∧ 0 < p.2.2}
  have hker := isUniformlyComparableOn_weylEtaHeatKernel_triv_closure hR hx₀
  have hvol_pull : IsUniformlyComparableOn S
      (fun p ↦ (MeasureTheory.volume
        (Metric.ball p.1 (Real.sqrt p.2.2) ∩ weylChamber R x₀)).toReal)
      (fun p ↦ (Real.sqrt p.2.2) ^ Module.finrank ℝ E) :=
    (isUniformlyComparableOn_measure_ball_inter_weylChamber_closure hR x₀).comp_mapsTo
      (f := fun p : E × E × ℝ ↦ (p.1, Real.sqrt p.2.2)) fun p hp ↦ ⟨hp.1, Real.sqrt_pos.mpr hp.2.2⟩
  have hgauss : IsUniformlyComparableOn S
      (fun p ↦ TauCeti.heatKernel p.2.2 (p.1 - p.2.1))
      (fun p ↦ ((Real.sqrt p.2.2) ^ Module.finrank ℝ E)⁻¹ *
        Real.exp (-‖p.1 - p.2.1‖ ^ 2 / (4 * p.2.2))) := by
    have hrefl : IsUniformlyComparableOn S
        (fun p : E × E × ℝ ↦ ((Real.sqrt p.2.2) ^ Module.finrank ℝ E)⁻¹ *
          Real.exp (-‖p.1 - p.2.1‖ ^ 2 / (4 * p.2.2)))
        (fun p : E × E × ℝ ↦ ((Real.sqrt p.2.2) ^ Module.finrank ℝ E)⁻¹ *
          Real.exp (-‖p.1 - p.2.1‖ ^ 2 / (4 * p.2.2))) :=
      IsUniformlyComparableOn.refl fun p hp ↦ mul_pos
        (inv_pos.mpr (pow_pos (Real.sqrt_pos.mpr hp.2.2) _)) (Real.exp_pos _)
    have hconst := hrefl.const_mul_left
      (c := (4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)) (by positivity)
    refine (IsUniformlyComparableOn.congr ?_ (fun _ _ ↦ rfl)).mp hconst
    intro p hp; dsimp only
    have ht : 0 < p.2.2 := hp.2.2
    have ht_pow : ((Real.sqrt p.2.2) ^ Module.finrank ℝ E)⁻¹ =
        p.2.2 ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_neg ht.le]
      congr 1; ring
    symm
    rw [TauCeti.heatKernel_apply, ht_pow,
      Real.mul_rpow (by positivity : (0 : ℝ) ≤ 4 * Real.pi) ht.le]; ring
  have hvol_exp := hvol_pull.inv.symm.mul
    (IsUniformlyComparableOn.refl (S := S)
      fun p _ ↦ Real.exp_pos (-‖p.1 - p.2.1‖ ^ 2 / (4 * p.2.2)))
  exact hker.trans (hgauss.trans hvol_exp)

/-- Convex-domain Neumann Gaussian compatibility on the open chamber `weylChamber R x₀`. -/
theorem isUniformlyComparableOn_weylEtaHeatKernel_triv_ballVolume {R : Set E}
    (hR : IsFiniteEuclideanRootSystem R) {x₀ : E} (hx₀ : x₀ ∉ weylWallUnion R) :
    IsUniformlyComparableOn
      {p : E × E × ℝ | p.1 ∈ weylChamber R x₀ ∧ p.2.1 ∈ weylChamber R x₀ ∧ 0 < p.2.2}
      (fun p ↦ weylEtaHeatKernel R (weylSignTriv R) p.2.2 p.1 p.2.1)
      (fun p ↦ ((MeasureTheory.volume
          (Metric.ball p.1 (Real.sqrt p.2.2) ∩ weylChamber R x₀)).toReal)⁻¹ *
        Real.exp (-‖p.1 - p.2.1‖ ^ 2 / (4 * p.2.2))) :=
  (isUniformlyComparableOn_weylEtaHeatKernel_triv_ballVolume_closure hR hx₀).mono_set (by
    rintro _ ⟨hx, hy, ht⟩; exact ⟨subset_closure hx, subset_closure hy, ht⟩)

/-- Genuinely sharp Gaussian bound (`c = 1 / 4`) for the Neumann heat kernel on
`closure (weylChamber R x₀) × closure (weylChamber R x₀) × (0, ∞)` with chamber ball-volume profile
`|B(x, √t) ∩ C_+|⁻¹` and Gaussian exponent `‖x - y‖² / t`. -/
theorem isGenuinelySharpGaussianOn_weylEtaHeatKernel_triv_closure {R : Set E}
    (hR : IsFiniteEuclideanRootSystem R) {x₀ : E} (hx₀ : x₀ ∉ weylWallUnion R) :
    IsGenuinelySharpGaussianOn
      {p : E × E × ℝ | p.1 ∈ closure (weylChamber R x₀) ∧
        p.2.1 ∈ closure (weylChamber R x₀) ∧ 0 < p.2.2}
      (1 / 4) (fun p ↦ weylEtaHeatKernel R (weylSignTriv R) p.2.2 p.1 p.2.1)
      (fun p ↦ ((MeasureTheory.volume
        (Metric.ball p.1 (Real.sqrt p.2.2) ∩ weylChamber R x₀)).toReal)⁻¹)
      (fun p ↦ ‖p.1 - p.2.1‖ ^ 2 / p.2.2) := by
  rw [isGenuinelySharpGaussianOn_iff]
  refine ⟨by norm_num, (IsUniformlyComparableOn.congr (fun _ _ ↦ rfl) ?_).mp
    (isUniformlyComparableOn_weylEtaHeatKernel_triv_ballVolume_closure hR hx₀)⟩
  intro p _; dsimp only; congr 2; ring

/-- Genuinely sharp Gaussian bound (`c = 1 / 4`) for the Neumann heat kernel on
`weylChamber R x₀ × weylChamber R x₀ × (0, ∞)`. -/
theorem isGenuinelySharpGaussianOn_weylEtaHeatKernel_triv {R : Set E}
    (hR : IsFiniteEuclideanRootSystem R) {x₀ : E} (hx₀ : x₀ ∉ weylWallUnion R) :
    IsGenuinelySharpGaussianOn
      {p : E × E × ℝ | p.1 ∈ weylChamber R x₀ ∧ p.2.1 ∈ weylChamber R x₀ ∧ 0 < p.2.2}
      (1 / 4) (fun p ↦ weylEtaHeatKernel R (weylSignTriv R) p.2.2 p.1 p.2.1)
      (fun p ↦ ((MeasureTheory.volume
        (Metric.ball p.1 (Real.sqrt p.2.2) ∩ weylChamber R x₀)).toReal)⁻¹)
      (fun p ↦ ‖p.1 - p.2.1‖ ^ 2 / p.2.2) := by
  rw [isGenuinelySharpGaussianOn_iff]
  exact ⟨by norm_num, ((isGenuinelySharpGaussianOn_iff.mp
    (isGenuinelySharpGaussianOn_weylEtaHeatKernel_triv_closure hR hx₀)).2).mono_set (by
      rintro _ ⟨hx, hy, ht⟩; exact ⟨subset_closure hx, subset_closure hy, ht⟩)⟩

/-- Qualitatively sharp convex-domain Neumann Gaussian bound on
`closure (weylChamber R x₀) × closure (weylChamber R x₀) × (0, ∞)`. -/
theorem isQualitativelySharpGaussianOn_weylEtaHeatKernel_triv_closure {R : Set E}
    (hR : IsFiniteEuclideanRootSystem R) {x₀ : E} (hx₀ : x₀ ∉ weylWallUnion R) :
    IsQualitativelySharpGaussianOn
      {p : E × E × ℝ | p.1 ∈ closure (weylChamber R x₀) ∧
        p.2.1 ∈ closure (weylChamber R x₀) ∧ 0 < p.2.2}
      (fun p ↦ weylEtaHeatKernel R (weylSignTriv R) p.2.2 p.1 p.2.1)
      (fun p ↦ ((MeasureTheory.volume
        (Metric.ball p.1 (Real.sqrt p.2.2) ∩ weylChamber R x₀)).toReal)⁻¹)
      (fun p ↦ ‖p.1 - p.2.1‖ ^ 2 / p.2.2) :=
  (isGenuinelySharpGaussianOn_weylEtaHeatKernel_triv_closure hR hx₀).isQualitativelySharpGaussianOn
    fun _ hp ↦ div_nonneg (sq_nonneg _) hp.2.2.le

/-- Qualitatively sharp convex-domain Neumann Gaussian bound on
`weylChamber R x₀ × weylChamber R x₀ × (0, ∞)`. -/
theorem isQualitativelySharpGaussianOn_weylEtaHeatKernel_triv {R : Set E}
    (hR : IsFiniteEuclideanRootSystem R) {x₀ : E} (hx₀ : x₀ ∉ weylWallUnion R) :
    IsQualitativelySharpGaussianOn
      {p : E × E × ℝ | p.1 ∈ weylChamber R x₀ ∧ p.2.1 ∈ weylChamber R x₀ ∧ 0 < p.2.2}
      (fun p ↦ weylEtaHeatKernel R (weylSignTriv R) p.2.2 p.1 p.2.1)
      (fun p ↦ ((MeasureTheory.volume
        (Metric.ball p.1 (Real.sqrt p.2.2) ∩ weylChamber R x₀)).toReal)⁻¹)
      (fun p ↦ ‖p.1 - p.2.1‖ ^ 2 / p.2.2) :=
  (isGenuinelySharpGaussianOn_weylEtaHeatKernel_triv hR hx₀).isQualitativelySharpGaussianOn
    fun _ hp ↦ div_nonneg (sq_nonneg _) hp.2.2.le

end ChamberBallVolumeAndNeumannGaussian

/-! ### `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section NontrivialWitnesses

/-- Concrete evaluation on `EuclideanSpace ℝ (Fin 2)` for the root system `R = {e₀, -e₀}`
(`isFiniteEuclideanRootSystem_witness`): at the wall point `e₁ ∈ weylWall e₀` and interior target
`e₀ + e₁`, the Dirichlet kernel `weylEtaHeatKernel R (weylSignDet R)` vanishes while the Neumann
kernel `weylEtaHeatKernel R (weylSignTriv R)` is strictly positive. -/
theorem weylEtaHeatKernel_weylSignDet_eq_zero_and_triv_pos_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let R₀ : Set (EuclideanSpace ℝ (Fin 2)) := {e₀, -e₀}
    weylEtaHeatKernel R₀ (weylSignDet R₀) 1 e₁ (e₀ + e₁) = 0 ∧
      0 < weylEtaHeatKernel R₀ (weylSignTriv R₀) 1 e₁ (e₀ + e₁) := by
  dsimp only
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let R₀ : Set (EuclideanSpace ℝ (Fin 2)) := {e₀, -e₀}
  have he₁_wall : e₁ ∈ weylWall e₀ := by
    rw [mem_weylWall_iff, EuclideanSpace.inner_single_right]; simp [e₁]
  exact ⟨weylEtaHeatKernel_weylSignDet_eq_zero_of_mem_weylWall
      isFiniteEuclideanRootSystem_witness (Or.inl rfl) 1 he₁_wall (e₀ + e₁),
    (TauCeti.heatKernel_pos zero_lt_one (e₁ - (e₀ + e₁))).trans_le
      (heatKernel_le_weylEtaHeatKernel_triv isFiniteEuclideanRootSystem_witness zero_lt_one
        e₁ (e₀ + e₁))⟩

/-- Interior non-vanishing witness on `EuclideanSpace ℝ (Fin 2)` for `R = {e₀, -e₀}`: at the
off-wall point `e₀`, `weylEtaHeatKernel R (weylSignDet R) 1 e₀ e₀ > 0`. -/
theorem weylEtaHeatKernel_weylSignDet_pos_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let R₀ : Set (EuclideanSpace ℝ (Fin 2)) := {e₀, -e₀}
    0 < weylEtaHeatKernel R₀ (weylSignDet R₀) 1 e₀ e₀ := by
  classical
  intro e₀ R₀
  have hR₀ : IsFiniteEuclideanRootSystem R₀ := isFiniteEuclideanRootSystem_witness
  have : Finite ↥(weylGroup R₀) := hR₀.finite_weylGroup; cases nonempty_fintype ↥(weylGroup R₀)
  let s₀ : weylGroup R₀ := ⟨weylReflection e₀, weylReflection_mem_weylGroup (Or.inl rfl)⟩
  have hs₀_ne : s₀ ≠ 1 := fun h1 ↦
    weylReflection_ne_one (hR₀.ne_zero (Or.inl rfl)) (congr_arg Subtype.val h1)
  have hgroup : ∀ g : weylGroup R₀, g = 1 ∨ g = s₀ := by
    have hcl : ∀ f : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
        f ∈ Subgroup.closure (weylReflection '' R₀) → f = 1 ∨ f = weylReflection e₀ := fun f hf ↦ by
      induction hf using Subgroup.closure_induction with
      | mem _ hmem =>
        rcases hmem with ⟨α, hα, rfl⟩; right
        exact (Set.mem_insert_iff.mp hα).elim (fun h ↦ h ▸ rfl)
          fun h ↦ by rw [Set.mem_singleton_iff.mp h, weylReflection_neg]
      | one => left; rfl
      | mul _ _ _ _ ih₁ ih₂ =>
        rcases ih₁ with rfl | rfl <;> rcases ih₂ with rfl | rfl <;> simp [weylReflection_self]
      | inv _ _ ih => rcases ih with rfl | rfl <;> simp [weylReflection_inv]
    intro g
    have hmem : g.val ∈ Subgroup.closure (weylReflection '' R₀) := by
        rw [← weylGroup_def]; exact g.property
    exact (hcl g.val hmem).imp Subtype.ext Subtype.ext
  have huniv : (Finset.univ : Finset (weylGroup R₀)) = {1, s₀} := by
    ext g; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hgroup g
  rw [weylEtaHeatKernel_eq_sum_fintype, huniv, Finset.sum_pair hs₀_ne.symm]
  have hs₀_det : weylSignDet R₀ s₀ = -1 := weylSignDet_weylReflection hR₀ (Or.inl rfl)
  have hs₀_apply : s₀.val e₀ = -e₀ := weylReflection_apply_self
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hsub_norm : ‖-e₀ - e₀‖ ^ 2 = 4 := by
    have htwo : -e₀ - e₀ = -((2 : ℝ) • e₀) := by rw [two_smul]; abel
    rw [htwo, norm_neg, norm_smul, he₀_norm]; norm_num
  have h1_sub : (1 : weylGroup R₀).val e₀ - e₀ = 0 := sub_self e₀
  rw [map_one, hs₀_det, hs₀_apply, h1_sub]
  simp only [Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg, neg_one_mul,
    TauCeti.heatKernel_apply, norm_zero, hsub_norm]
  have hexp_lt : Real.exp (-4 / (4 * 1)) < Real.exp (-0 ^ 2 / (4 * 1)) :=
    Real.exp_lt_exp.mpr (by norm_num)
  have hc_pos : 0 < (4 * Real.pi * 1) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2) :=
    by positivity
  nlinarith
end NontrivialWitnesses
end WeylChamber
end
