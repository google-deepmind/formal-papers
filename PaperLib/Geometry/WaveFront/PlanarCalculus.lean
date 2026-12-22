module

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Basic

import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Planar Multivariable Calculus for Wave Fronts and Singularities

Reusable planar multivariable calculus on
$\mathbb{R}^2 = \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2)$ for wave fronts,
singular surfaces, and contact orders.

## Main declarations

1. **Coordinate partials**: `WaveFront.partialU`, `WaveFront.partialV`,
   `WaveFront.partialU_eq_paramTangent`, `WaveFront.fderiv_eq_partialU_add_partialV`,
   `WaveFront.partialU_eq_deriv`, `WaveFront.partialU_cross3`, `WaveFront.partialU_tripleProduct3`,
   `ContDiffAt.partialU`, `WaveFront.partialU_partialV_eq_partialV_partialU` (and `V`/3rd-order).
2. **Directional derivatives**: `WaveFront.dirDeriv`, `WaveFront.iterDirDeriv`,
   `ContDiffAt.iterDirDeriv`, vanishing-jet multiplicative & vector-field rescaling up to order 3
   (`WaveFront.iterDirDeriv_three_mul_of_eq_zero`,
   `WaveFront.iterDirDeriv_three_smul_field_of_eq_zero`), and horizontal reductions
   (`WaveFront.dirDeriv_horiz`, `WaveFront.iterDirDeriv_two_horiz`,
   `WaveFront.iterDirDeriv_three_horiz`).
3. **Planar Hessian & Jacobian**: `WaveFront.planarHessian`, `WaveFront.planarHessian_isSymm`,
   `WaveFront.planarHessian_mul_of_critical`, `WaveFront.planarHessian_comp_of_critical`,
   `WaveFront.planarHessianCorank` (coranks 0, 1, 2), `WaveFront.planarJacDet`,
   `WaveFront.planarJacDet_comp`, `WaveFront.IsPlanarCorankOneAt`.
4. **Vertical smooth Hadamard factorization**: `WaveFront.verticalFactor`,
   `WaveFront.verticalFactor_mul_eq`, `WaveFront.verticalFactor_on_line`,
   `WaveFront.contDiffOn_verticalFactor`.
5. **Contact order & $A_k$ singularities**: `WaveFront.HasAkSingularityAt`,
   `WaveFront.HasPointContactAt`, `WaveFront.HasAtLeastPointContactAt`,
   `WaveFront.hasPointContactAt_iff_hasAkSingularityAt`, and polynomial witnesses.
-/

@[expose] public section

open Filter InnerProductGeometry Matrix MeasureTheory WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology unitInterval

namespace WaveFront

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Coordinate partial derivatives on `ℝ²` -/

section PartialDerivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First coordinate partial derivative $\partial_u f(p) = Df(p)(e_0)$ of `f : ℝ² → E` at `p`. -/
def partialU (f : ℝ² → E) (p : ℝ²) : E := fderiv ℝ f p (EuclideanSpace.single 0 1)

/-- Second coordinate partial derivative $\partial_v f(p) = Df(p)(e_1)$ of `f : ℝ² → E` at `p`. -/
def partialV (f : ℝ² → E) (p : ℝ²) : E := fderiv ℝ f p (EuclideanSpace.single 1 1)

/-- Definitional unfolding of `WaveFront.partialU`. -/
theorem partialU_def (f : ℝ² → E) (p : ℝ²) :
    partialU f p = fderiv ℝ f p (EuclideanSpace.single 0 1) := rfl

/-- Definitional unfolding of `WaveFront.partialV`. -/
theorem partialV_def (f : ℝ² → E) (p : ℝ²) :
    partialV f p = fderiv ℝ f p (EuclideanSpace.single 1 1) := rfl

/-- `WaveFront.partialU` agrees with `ParametricSurface.paramTangent` at index `0`. -/
theorem partialU_eq_paramTangent (f : ℝ² → ℝ³) (p : ℝ²) :
    partialU f p = ParametricSurface.paramTangent f p 0 := rfl

/-- `WaveFront.partialV` agrees with `ParametricSurface.paramTangent` at index `1`. -/
theorem partialV_eq_paramTangent (f : ℝ² → ℝ³) (p : ℝ²) :
    partialV f p = ParametricSurface.paramTangent f p 1 := rfl

private lemma eq_coord_smul_single (v : ℝ²) :
    v = v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ) := by
  ext i; fin_cases i <;> simp

private lemma toLp_fin2_self (p : ℝ²) : toLp 2 ![p 0, p 1] = p := by
  ext i; fin_cases i <;> simp

private lemma contDiffAt_eventually_differentiableAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ² → F} {p : ℝ²} (hf : ContDiffAt ℝ 1 f p) :
    ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q :=
  (hf.eventually (by simp)).mono fun _ hq ↦ hq.differentiableAt one_ne_zero

/-- Expanding the Fréchet derivative `fderiv ℝ f p v` in `partialU` and `partialV`. -/
theorem fderiv_eq_partialU_add_partialV (f : ℝ² → E) (p v : ℝ²) :
    fderiv ℝ f p v = v 0 • partialU f p + v 1 • partialV f p := by
  conv_lhs => rw [eq_coord_smul_single v]
  rw [map_add, map_smul, map_smul, partialU_def, partialV_def]

/-- `fderiv ℝ f p` is nonzero if and only if `partialU f p ≠ 0` or `partialV f p ≠ 0`. -/
theorem fderiv_ne_zero_iff_partialU_or_partialV (f : ℝ² → E) (p : ℝ²) :
    fderiv ℝ f p ≠ 0 ↔ partialU f p ≠ 0 ∨ partialV f p ≠ 0 := by
  rw [ne_eq, ← not_and_or, not_iff_not]
  refine ⟨fun h ↦ ⟨by simp [partialU_def, h], by simp [partialV_def, h]⟩, fun ⟨hu, hv⟩ ↦ ?_⟩
  ext v; simp [fderiv_eq_partialU_add_partialV, hu, hv]

/-- `partialU` of a constant function vanishes. -/
@[simp] theorem partialU_const (c : E) (p : ℝ²) :
    partialU (fun _ ↦ c) p = 0 := by simp [partialU_def]

/-- `partialV` of a constant function vanishes. -/
@[simp] theorem partialV_const (c : E) (p : ℝ²) :
    partialV (fun _ ↦ c) p = 0 := by simp [partialV_def]

/-- Negation rule for `partialU`. -/
@[simp] theorem partialU_neg (f : ℝ² → E) (p : ℝ²) :
    partialU (fun q ↦ -f q) p = -partialU f p := by simp [partialU_def, fderiv_fun_neg]

/-- Negation rule for `partialV`. -/
@[simp] theorem partialV_neg (f : ℝ² → E) (p : ℝ²) :
    partialV (fun q ↦ -f q) p = -partialV f p := by simp [partialV_def, fderiv_fun_neg]

/-- Additivity of `partialU` at differentiable points. -/
theorem partialU_add {f g : ℝ² → E} {p : ℝ²}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialU (fun q ↦ f q + g q) p = partialU f p + partialU g p := by
  simp [partialU_def, fderiv_fun_add hf hg]

/-- Additivity of `partialV` at differentiable points. -/
theorem partialV_add {f g : ℝ² → E} {p : ℝ²}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialV (fun q ↦ f q + g q) p = partialV f p + partialV g p := by
  simp [partialV_def, fderiv_fun_add hf hg]

/-- Subtraction rule for `partialU` at differentiable points. -/
theorem partialU_sub {f g : ℝ² → E} {p : ℝ²}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialU (fun q ↦ f q - g q) p = partialU f p - partialU g p := by
  simp [partialU_def, fderiv_fun_sub hf hg]

/-- Subtraction rule for `partialV` at differentiable points. -/
theorem partialV_sub {f g : ℝ² → E} {p : ℝ²}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialV (fun q ↦ f q - g q) p = partialV f p - partialV g p := by
  simp [partialV_def, fderiv_fun_sub hf hg]

/-- Scalar product rule for `partialU` at differentiable points. -/
theorem partialU_smul {c : ℝ² → ℝ} {f : ℝ² → E} {p : ℝ²}
    (hc : DifferentiableAt ℝ c p) (hf : DifferentiableAt ℝ f p) :
    partialU (fun q ↦ c q • f q) p = partialU c p • f p + c p • partialU f p := by
  simp [partialU_def, fderiv_fun_smul hc hf, add_comm]

/-- Scalar product rule for `partialV` at differentiable points. -/
theorem partialV_smul {c : ℝ² → ℝ} {f : ℝ² → E} {p : ℝ²}
    (hc : DifferentiableAt ℝ c p) (hf : DifferentiableAt ℝ f p) :
    partialV (fun q ↦ c q • f q) p = partialV c p • f p + c p • partialV f p := by
  simp [partialV_def, fderiv_fun_smul hc hf, add_comm]

/-- Product rule for `partialU` on real-valued functions. -/
theorem partialU_mul {f g : ℝ² → ℝ} {p : ℝ²}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialU (fun q ↦ f q * g q) p = partialU f p * g p + f p * partialU g p := by
  simpa [smul_eq_mul] using partialU_smul hf hg

/-- Product rule for `partialV` on real-valued functions. -/
theorem partialV_mul {f g : ℝ² → ℝ} {p : ℝ²}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialV (fun q ↦ f q * g q) p = partialV f p * g p + f p * partialV g p := by
  simpa [smul_eq_mul] using partialV_smul hf hg

/-- Inner-product Leibniz rule for `partialU`. -/
theorem partialU_inner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f g : ℝ² → F} {p : ℝ²} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialU (fun q ↦ ⟪f q, g q⟫) p = ⟪partialU f p, g p⟫ + ⟪f p, partialU g p⟫ := by
  rw [partialU_def, (hf.hasFDerivAt.inner ℝ hg.hasFDerivAt).fderiv]; simp [partialU_def, add_comm]

/-- Inner-product Leibniz rule for `partialV`. -/
theorem partialV_inner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f g : ℝ² → F} {p : ℝ²} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialV (fun q ↦ ⟪f q, g q⟫) p = ⟪partialV f p, g p⟫ + ⟪f p, partialV g p⟫ := by
  rw [partialV_def, (hf.hasFDerivAt.inner ℝ hg.hasFDerivAt).fderiv]; simp [partialV_def, add_comm]

private lemma hasDerivAt_horizSlice (v₀ u₀ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (toLp 2 ![u, v₀] : ℝ²)) (EuclideanSpace.single 0 1) u₀ := by
  rw [show (fun u : ℝ ↦ (toLp 2 ![u, v₀] : ℝ²)) = fun u ↦
      u • EuclideanSpace.single 0 (1 : ℝ) + v₀ • EuclideanSpace.single 1 (1 : ℝ) by
    funext u; ext i; fin_cases i <;> simp]
  simpa using ((hasDerivAt_id u₀).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add_const
    (v₀ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

private lemma hasDerivAt_vertSlice (u₀ v₀ : ℝ) :
    HasDerivAt (fun v : ℝ ↦ (toLp 2 ![u₀, v] : ℝ²)) (EuclideanSpace.single 1 1) v₀ := by
  rw [show (fun v : ℝ ↦ (toLp 2 ![u₀, v] : ℝ²)) = fun v ↦
      u₀ • EuclideanSpace.single 0 (1 : ℝ) + v • EuclideanSpace.single 1 (1 : ℝ) by
    funext v; ext i; fin_cases i <;> simp]
  simpa using ((hasDerivAt_id v₀).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add
    (u₀ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))

private lemma hasDerivAt_comp_horiz {f : ℝ² → E} {p : ℝ²} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun u ↦ f (toLp 2 ![u, p 1])) (partialU f p) (p 0) :=
  (by rw [toLp_fin2_self]; exact hf.hasFDerivAt :
    HasFDerivAt f (fderiv ℝ f p) (toLp 2 ![p 0, p 1])).comp_hasDerivAt _
    (hasDerivAt_horizSlice (p 1) (p 0))

private lemma hasDerivAt_comp_vert {f : ℝ² → E} {p : ℝ²} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun v ↦ f (toLp 2 ![p 0, v])) (partialV f p) (p 1) :=
  (by rw [toLp_fin2_self]; exact hf.hasFDerivAt :
    HasFDerivAt f (fderiv ℝ f p) (toLp 2 ![p 0, p 1])).comp_hasDerivAt _
    (hasDerivAt_vertSlice (p 0) (p 1))

/-- At a differentiable point, `partialU f p` is the 1D derivative along `u ↦ f (u, p 1)`. -/
theorem partialU_eq_deriv {f : ℝ² → E} {p : ℝ²} (hf : DifferentiableAt ℝ f p) :
    partialU f p = deriv (fun u ↦ f (toLp 2 ![u, p 1])) (p 0) :=
  (hasDerivAt_comp_horiz hf).deriv.symm

/-- At a differentiable point, `partialV f p` is the 1D derivative along `v ↦ f (p 0, v)`. -/
theorem partialV_eq_deriv {f : ℝ² → E} {p : ℝ²} (hf : DifferentiableAt ℝ f p) :
    partialV f p = deriv (fun v ↦ f (toLp 2 ![p 0, v])) (p 1) :=
  (hasDerivAt_comp_vert hf).deriv.symm

private lemma differentiableAt_cross3 {f g : ℝ² → ℝ³} {p : ℝ²}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    DifferentiableAt ℝ (fun q ↦ cross3 (f q) (g q)) p := by
  have hc : ∀ {h : ℝ² → ℝ³}, DifferentiableAt ℝ h p → ∀ i : Fin 3,
      DifferentiableAt ℝ (fun q ↦ (h q).ofLp i) p := fun hh i ↦
    ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp p
      hh.hasFDerivAt).differentiableAt
  have hpi : DifferentiableAt ℝ (fun q ↦ ofLp (cross3 (f q) (g q))) p :=
    differentiableAt_pi.mpr fun i ↦ by
      fin_cases i
      · simpa only [Fin.zero_eta, cross3_apply_zero] using
          ((hc hf 1).fun_mul (hc hg 2)).fun_sub ((hc hf 2).fun_mul (hc hg 1))
      · simpa only [Fin.mk_one, cross3_apply_one] using
          ((hc hf 2).fun_mul (hc hg 0)).fun_sub ((hc hf 0).fun_mul (hc hg 2))
      · simpa only [Fin.reduceFinMk, cross3_apply_two] using
          ((hc hf 0).fun_mul (hc hg 1)).fun_sub ((hc hf 1).fun_mul (hc hg 0))
  exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp p hpi.hasFDerivAt).differentiableAt

/-- Cross-product Leibniz rule for `partialU` on `ℝ² → ℝ³`. -/
theorem partialU_cross3 {f g : ℝ² → ℝ³} {p : ℝ²}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialU (fun q ↦ cross3 (f q) (g q)) p =
      cross3 (partialU f p) (g p) + cross3 (f p) (partialU g p) := by
  rw [partialU_eq_deriv (differentiableAt_cross3 hf hg),
    deriv_cross3 (hasDerivAt_comp_horiz hf).differentiableAt
      (hasDerivAt_comp_horiz hg).differentiableAt,
    ← partialU_eq_deriv hf, ← partialU_eq_deriv hg, toLp_fin2_self]

/-- Cross-product Leibniz rule for `partialV` on `ℝ² → ℝ³`. -/
theorem partialV_cross3 {f g : ℝ² → ℝ³} {p : ℝ²}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialV (fun q ↦ cross3 (f q) (g q)) p =
      cross3 (partialV f p) (g p) + cross3 (f p) (partialV g p) := by
  rw [partialV_eq_deriv (differentiableAt_cross3 hf hg),
    deriv_cross3 (hasDerivAt_comp_vert hf).differentiableAt
      (hasDerivAt_comp_vert hg).differentiableAt,
    ← partialV_eq_deriv hf, ← partialV_eq_deriv hg, toLp_fin2_self]

/-- Scalar triple-product Leibniz rule for `partialU` on `ℝ² → ℝ³`. -/
theorem partialU_tripleProduct3 {f g h : ℝ² → ℝ³} {p : ℝ²}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hh : DifferentiableAt ℝ h p) :
    partialU (fun q ↦ tripleProduct3 (f q) (g q) (h q)) p =
      tripleProduct3 (partialU f p) (g p) (h p) + tripleProduct3 (f p) (partialU g p) (h p) +
        tripleProduct3 (f p) (g p) (partialU h p) := by
  simp only [tripleProduct3_def]
  rw [partialU_inner hf (differentiableAt_cross3 hg hh), partialU_cross3 hg hh,
    inner_add_right, add_assoc]

/-- Scalar triple-product Leibniz rule for `partialV` on `ℝ² → ℝ³`. -/
theorem partialV_tripleProduct3 {f g h : ℝ² → ℝ³} {p : ℝ²}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hh : DifferentiableAt ℝ h p) :
    partialV (fun q ↦ tripleProduct3 (f q) (g q) (h q)) p =
      tripleProduct3 (partialV f p) (g p) (h p) + tripleProduct3 (f p) (partialV g p) (h p) +
        tripleProduct3 (f p) (g p) (partialV h p) := by
  simp only [tripleProduct3_def]
  rw [partialV_inner hf (differentiableAt_cross3 hg hh), partialV_cross3 hg hh,
    inner_add_right, add_assoc]

/-- `partialU` lowers `ContDiffAt` regularity by at most one order. -/
theorem _root_.ContDiffAt.partialU {f : ℝ² → E} {p : ℝ²} {m n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f p) (hm : m + 1 ≤ n) : ContDiffAt ℝ m (partialU f) p :=
  (hf.fderiv_right hm).clm_apply contDiffAt_const

/-- `partialV` lowers `ContDiffAt` regularity by at most one order. -/
theorem _root_.ContDiffAt.partialV {f : ℝ² → E} {p : ℝ²} {m n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f p) (hm : m + 1 ≤ n) : ContDiffAt ℝ m (partialV f) p :=
  (hf.fderiv_right hm).clm_apply contDiffAt_const

/-- `partialU` lowers `ContDiffOn` regularity by at most one order on an open set. -/
theorem _root_.ContDiffOn.partialU {f : ℝ² → E} {s : Set ℝ²} {m n : WithTop ℕ∞}
    (hf : ContDiffOn ℝ n f s) (hs : IsOpen s) (hm : m + 1 ≤ n) : ContDiffOn ℝ m (partialU f) s :=
  (hf.fderiv_of_isOpen hs hm).clm_apply contDiffOn_const

/-- `partialV` lowers `ContDiffOn` regularity by at most one order on an open set. -/
theorem _root_.ContDiffOn.partialV {f : ℝ² → E} {s : Set ℝ²} {m n : WithTop ℕ∞}
    (hf : ContDiffOn ℝ n f s) (hs : IsOpen s) (hm : m + 1 ≤ n) : ContDiffOn ℝ m (partialV f) s :=
  (hf.fderiv_of_isOpen hs hm).clm_apply contDiffOn_const

private lemma fderiv_coord_second {f : ℝ² → E} {p : ℝ²} (hf : ContDiffAt ℝ 2 f p) (i j : Fin 2) :
    fderiv ℝ (fun q ↦ fderiv ℝ f q (EuclideanSpace.single j 1)) p (EuclideanSpace.single i 1) =
      fderiv ℝ (fderiv ℝ f) p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rw [(hf.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)).fderiv]; rfl

/-- **Schwarz symmetry.** At a $C^2$ point, `partialU (partialV f) p = partialV (partialU f) p`. -/
theorem partialU_partialV_eq_partialV_partialU {f : ℝ² → E} {p : ℝ²} (hf : ContDiffAt ℝ 2 f p) :
    partialU (partialV f) p = partialV (partialU f) p := by
  change fderiv ℝ (fun q ↦ fderiv ℝ f q (EuclideanSpace.single 1 1)) p (EuclideanSpace.single 0 1) =
    fderiv ℝ (fun q ↦ fderiv ℝ f q (EuclideanSpace.single 0 1)) p (EuclideanSpace.single 1 1)
  rw [fderiv_coord_second hf 0 1, fderiv_coord_second hf 1 0]
  exact (hf.isSymmSndFDerivAt (by simp)).eq _ _

private lemma partialU_partialV_eventuallyEq {f : ℝ² → E} {p : ℝ²} (hf : ContDiffAt ℝ 3 f p) :
    partialU (partialV f) =ᶠ[𝓝 p] partialV (partialU f) :=
  (hf.eventually (by simp : (3 : WithTop ℕ∞) ≠ ∞)).mono fun _ hq ↦
    partialU_partialV_eq_partialV_partialU (hq.of_le (by norm_num))

/-- **Third-order Schwarz commutativity (`∂_u ∂_u ∂_v = ∂_v ∂_u ∂_u`).** -/
theorem partialU_partialU_partialV_eq {f : ℝ² → E} {p : ℝ²} (hf : ContDiffAt ℝ 3 f p) :
    partialU (partialU (partialV f)) p = partialV (partialU (partialU f)) p := by
  rw [partialU_def, (partialU_partialV_eventuallyEq hf).fderiv_eq]
  exact partialU_partialV_eq_partialV_partialU (hf.partialU (m := 2) (by norm_num))

/-- **Third-order Schwarz commutativity (`∂_u ∂_v ∂_v = ∂_v ∂_v ∂_u`).** -/
theorem partialU_partialV_partialV_eq {f : ℝ² → E} {p : ℝ²} (hf : ContDiffAt ℝ 3 f p) :
    partialU (partialV (partialV f)) p = partialV (partialV (partialU f)) p := by
  rw [partialU_partialV_eq_partialV_partialU (hf.partialV (m := 2) (by norm_num)),
    partialV_def, (partialU_partialV_eventuallyEq hf).fderiv_eq]; rfl

end PartialDerivatives

/-! ### 2. Directional derivatives along planar vector fields -/

section DirectionalDerivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Directional derivative $X(g)(p) = Dg(p)(X(p))$ along a planar vector field `X : ℝ² → ℝ²`. -/
def dirDeriv (X : ℝ² → ℝ²) (g : ℝ² → E) (p : ℝ²) : E := fderiv ℝ g p (X p)

/-- Iterated directional derivative $X^m g$ along a planar vector field `X : ℝ² → ℝ²`. -/
def iterDirDeriv (X : ℝ² → ℝ²) : ℕ → (ℝ² → E) → (ℝ² → E)
  | 0, g => g
  | m + 1, g => dirDeriv X (iterDirDeriv X m g)

/-- Definitional unfolding of `WaveFront.dirDeriv`. -/
theorem dirDeriv_def (X : ℝ² → ℝ²) (g : ℝ² → E) (p : ℝ²) :
    dirDeriv X g p = fderiv ℝ g p (X p) := rfl

/-- Coordinate expansion of `WaveFront.dirDeriv` in terms of `partialU` and `partialV`. -/
theorem dirDeriv_eq_add (X : ℝ² → ℝ²) (g : ℝ² → E) (p : ℝ²) :
    dirDeriv X g p = X p 0 • partialU g p + X p 1 • partialV g p := by
  rw [dirDeriv_def, fderiv_eq_partialU_add_partialV]

/-- Zero-th iterated directional derivative is the function itself. -/
@[simp, grind =] theorem iterDirDeriv_zero (X : ℝ² → ℝ²) (g : ℝ² → E) :
    iterDirDeriv X 0 g = g := rfl

/-- Inductive step of `WaveFront.iterDirDeriv`. -/
@[simp, grind =] theorem iterDirDeriv_succ (X : ℝ² → ℝ²) (m : ℕ) (g : ℝ² → E) :
    iterDirDeriv X (m + 1) g = dirDeriv X (iterDirDeriv X m g) := rfl

/-- First iterated directional derivative equals `dirDeriv`. -/
theorem iterDirDeriv_one (X : ℝ² → ℝ²) (g : ℝ² → E) : iterDirDeriv X 1 g = dirDeriv X g := rfl

/-- Second iterated directional derivative. -/
theorem iterDirDeriv_two (X : ℝ² → ℝ²) (g : ℝ² → E) :
    iterDirDeriv X 2 g = dirDeriv X (dirDeriv X g) := rfl

/-- Third iterated directional derivative. -/
theorem iterDirDeriv_three (X : ℝ² → ℝ²) (g : ℝ² → E) :
    iterDirDeriv X 3 g = dirDeriv X (dirDeriv X (dirDeriv X g)) := rfl

/-- `dirDeriv` of a constant function vanishes. -/
@[simp] theorem dirDeriv_const (X : ℝ² → ℝ²) (c : E) (p : ℝ²) :
    dirDeriv X (fun _ ↦ c) p = 0 := by simp [dirDeriv_def]

/-- Additivity of `dirDeriv` at differentiable points. -/
theorem dirDeriv_add {X : ℝ² → ℝ²} {f g : ℝ² → E} {p : ℝ²}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    dirDeriv X (fun q ↦ f q + g q) p = dirDeriv X f p + dirDeriv X g p := by
  simp [dirDeriv_def, fderiv_fun_add hf hg]

/-- Scalar product rule for `dirDeriv` at differentiable points. -/
theorem dirDeriv_smul {X : ℝ² → ℝ²} {c : ℝ² → ℝ} {g : ℝ² → E} {p : ℝ²}
    (hc : DifferentiableAt ℝ c p) (hg : DifferentiableAt ℝ g p) :
    dirDeriv X (fun q ↦ c q • g q) p = dirDeriv X c p • g p + c p • dirDeriv X g p := by
  simp [dirDeriv_def, fderiv_fun_smul hc hg, add_comm]

/-- Product rule for `dirDeriv` on real-valued functions. -/
theorem dirDeriv_mul {X : ℝ² → ℝ²} {f g : ℝ² → ℝ} {p : ℝ²}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    dirDeriv X (fun q ↦ f q * g q) p = dirDeriv X f p * g p + f p * dirDeriv X g p := by
  simpa [smul_eq_mul] using dirDeriv_smul hf hg

/-- Smoothness preservation for `dirDeriv`. -/
theorem _root_.ContDiffAt.dirDeriv {X : ℝ² → ℝ²} {g : ℝ² → E} {p : ℝ²} {m n : WithTop ℕ∞}
    (hX : ContDiffAt ℝ m X p) (hg : ContDiffAt ℝ n g p) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (WaveFront.dirDeriv X g) p := (hg.fderiv_right hm).clm_apply hX

/-- Smoothness preservation for `iterDirDeriv`. -/
theorem _root_.ContDiffAt.iterDirDeriv {X : ℝ² → ℝ²} {g : ℝ² → E} {p : ℝ²}
    {k n₁ n₂ : WithTop ℕ∞} {m : ℕ}
    (hX : ContDiffAt ℝ n₁ X p) (hg : ContDiffAt ℝ n₂ g p)
    (hn₁ : k + ((m - 1 : ℕ) : WithTop ℕ∞) ≤ n₁) (hn₂ : k + (m : WithTop ℕ∞) ≤ n₂) :
    ContDiffAt ℝ k (WaveFront.iterDirDeriv X m g) p := by
  induction m generalizing k with
  | zero => exact hg.of_le (by simpa using hn₂)
  | succ m ih =>
      have hk1 : k + (m : WithTop ℕ∞) ≤ n₁ := by simpa using hn₁
      have hX_k := hX.of_le (le_trans le_self_add hk1)
      cases m with
      | zero => exact hX_k.dirDeriv hg (by simpa using hn₂)
      | succ m' =>
          refine hX_k.dirDeriv (ih ?_ ?_) le_rfl
          · exact le_trans (show k + 1 + ((m' + 1 - 1 : ℕ) : WithTop ℕ∞) =
              k + ((m' + 1 : ℕ) : WithTop ℕ∞) by push_cast; ring).le hk1
          · exact le_trans (show k + 1 + ((m' + 1 : ℕ) : WithTop ℕ∞) =
              k + ((m' + 2 : ℕ) : WithTop ℕ∞) by push_cast; ring).le hn₂

/-- **First-order multiplicative rescaling.** If `g p = 0`,
`dirDeriv X (μ * g) p = μ p * dirDeriv X g p`. -/
theorem dirDeriv_mul_of_eq_zero {X : ℝ² → ℝ²} {μ g : ℝ² → ℝ} {p : ℝ²}
    (hμ : DifferentiableAt ℝ μ p) (hg : DifferentiableAt ℝ g p) (hg0 : g p = 0) :
    dirDeriv X (fun q ↦ μ q * g q) p = μ p * dirDeriv X g p := by
  rw [dirDeriv_mul hμ hg, hg0, mul_zero, zero_add]

private lemma iterDirDeriv_two_mul_eventuallyEq {X : ℝ² → ℝ²} {μ g : ℝ² → ℝ} {p : ℝ²}
    (hX : ContDiffAt ℝ 1 X p) (hμ : ContDiffAt ℝ 2 μ p) (hg : ContDiffAt ℝ 2 g p) :
    iterDirDeriv X 2 (fun q ↦ μ q * g q) =ᶠ[𝓝 p]
      fun q ↦ iterDirDeriv X 2 μ q * g q + 2 * (dirDeriv X μ q * dirDeriv X g q) +
        μ q * iterDirDeriv X 2 g q := by
  have hμ_ev := contDiffAt_eventually_differentiableAt (hμ.of_le (by norm_num))
  have hg_ev := contDiffAt_eventually_differentiableAt (hg.of_le (by norm_num))
  have h1_ev : ∀ᶠ q in 𝓝 p, dirDeriv X (fun r ↦ μ r * g r) q =
      dirDeriv X μ q * g q + μ q * dirDeriv X g q := by
    filter_upwards [hμ_ev, hg_ev] with q hμq hgq; exact dirDeriv_mul hμq hgq
  filter_upwards [h1_ev.eventually_nhds, hμ_ev, hg_ev,
    contDiffAt_eventually_differentiableAt (hX.dirDeriv hμ (by norm_num)),
    contDiffAt_eventually_differentiableAt (hX.dirDeriv hg (by norm_num))]
    with q h1q hμq hgq hXμq hXgq
  rw [iterDirDeriv_two, dirDeriv_def, Filter.EventuallyEq.fderiv_eq h1q]
  change dirDeriv X (fun r ↦ dirDeriv X μ r * g r + μ r * dirDeriv X g r) q = _
  rw [dirDeriv_add (hXμq.fun_mul hgq) (hμq.fun_mul hXgq), dirDeriv_mul hXμq hgq,
    dirDeriv_mul hμq hXgq, iterDirDeriv_two, iterDirDeriv_two]; ring

/-- **Second-order multiplicative rescaling.** If `g p = 0` and `dirDeriv X g p = 0`,
`iterDirDeriv X 2 (μ * g) p = μ p * iterDirDeriv X 2 g p`. -/
theorem iterDirDeriv_two_mul_of_eq_zero {X : ℝ² → ℝ²} {μ g : ℝ² → ℝ} {p : ℝ²}
    (hX : ContDiffAt ℝ 1 X p) (hμ : ContDiffAt ℝ 2 μ p) (hg : ContDiffAt ℝ 2 g p)
    (hg0 : g p = 0) (hg1 : dirDeriv X g p = 0) :
    iterDirDeriv X 2 (fun q ↦ μ q * g q) p = μ p * iterDirDeriv X 2 g p := by
  rw [(iterDirDeriv_two_mul_eventuallyEq hX hμ hg).eq_of_nhds, hg0, hg1]; ring

/-- **Third-order multiplicative rescaling.** If `g`, `X g`, and `X^2 g` vanish at `p`,
`iterDirDeriv X 3 (μ * g) p = μ p * iterDirDeriv X 3 g p`. -/
theorem iterDirDeriv_three_mul_of_eq_zero {X : ℝ² → ℝ²} {μ g : ℝ² → ℝ} {p : ℝ²}
    (hX : ContDiffAt ℝ 2 X p) (hμ : ContDiffAt ℝ 3 μ p) (hg : ContDiffAt ℝ 3 g p)
    (hg0 : g p = 0) (hg1 : dirDeriv X g p = 0) (hg2 : iterDirDeriv X 2 g p = 0) :
    iterDirDeriv X 3 (fun q ↦ μ q * g q) p = μ p * iterDirDeriv X 3 g p := by
  have hev := iterDirDeriv_two_mul_eventuallyEq (hX.of_le (by norm_num))
    (hμ.of_le (by norm_num)) (hg.of_le (by norm_num))
  have hμd := hμ.differentiableAt (by norm_num); have hgd := hg.differentiableAt (by norm_num)
  have hXμd := (hX.dirDeriv hμ (by norm_num)).differentiableAt (by norm_num)
  have hXgd := (hX.dirDeriv hg (by norm_num)).differentiableAt (by norm_num)
  have hX2μd :=
    (hX.iterDirDeriv (k := 1) (m := 2) hμ (by norm_num) (by norm_num)).differentiableAt one_ne_zero
  have hX2gd :=
    (hX.iterDirDeriv (k := 1) (m := 2) hg (by norm_num) (by norm_num)).differentiableAt one_ne_zero
  rw [iterDirDeriv_succ, dirDeriv_def, hev.fderiv_eq]
  change dirDeriv X (fun q ↦ iterDirDeriv X 2 μ q * g q + 2 * (dirDeriv X μ q * dirDeriv X g q) +
    μ q * iterDirDeriv X 2 g q) p = _
  rw [dirDeriv_add ((hX2μd.fun_mul hgd).fun_add ((differentiableAt_const _).fun_mul
      (hXμd.fun_mul hXgd))) (hμd.fun_mul hX2gd),
    dirDeriv_add (hX2μd.fun_mul hgd) ((differentiableAt_const _).fun_mul (hXμd.fun_mul hXgd)),
    dirDeriv_mul hX2μd hgd, dirDeriv_mul (differentiableAt_const _) (hXμd.fun_mul hXgd),
    dirDeriv_mul hXμd hXgd, dirDeriv_mul hμd hX2gd, dirDeriv_const,
    show dirDeriv X (dirDeriv X g) p = 0 from hg2, hg0, hg1, hg2]
  simp only [iterDirDeriv_succ]; ring

/-- Rescaling the vector field by a scalar function scales `dirDeriv` pointwise. -/
theorem dirDeriv_smul_field (c : ℝ² → ℝ) (X : ℝ² → ℝ²) (g : ℝ² → E) (p : ℝ²) :
    dirDeriv (fun q ↦ c q • X q) g p = c p • dirDeriv X g p := by simp [dirDeriv_def, map_smul]

/-- **Second-order vector-field rescaling.** If `dirDeriv X g p = 0`, rescaling `X` by `c` scales
`iterDirDeriv X 2 g p` by `(c p)^2`. -/
theorem iterDirDeriv_two_smul_field_of_eq_zero {c : ℝ² → ℝ} {X : ℝ² → ℝ²} {g : ℝ² → E} {p : ℝ²}
    (hc : DifferentiableAt ℝ c p) (hXg : DifferentiableAt ℝ (dirDeriv X g) p)
    (hg1 : dirDeriv X g p = 0) :
    iterDirDeriv (fun q ↦ c q • X q) 2 g p = (c p) ^ 2 • iterDirDeriv X 2 g p := by
  have h1 : dirDeriv (fun q ↦ c q • X q) g = fun q ↦ c q • dirDeriv X g q :=
    funext fun q ↦ dirDeriv_smul_field c X g q
  rw [iterDirDeriv_two, h1, dirDeriv_smul_field, dirDeriv_smul hc hXg, hg1, smul_zero, zero_add,
    smul_smul, sq, iterDirDeriv_two]

/-- **Third-order vector-field rescaling.** If `dirDeriv X g p = 0` and `iterDirDeriv X 2 g p = 0`,
rescaling `X` by `c` scales `iterDirDeriv X 3 g p` by `(c p)^3`. -/
theorem iterDirDeriv_three_smul_field_of_eq_zero {c : ℝ² → ℝ} {X : ℝ² → ℝ²} {g : ℝ² → E} {p : ℝ²}
    (hX : ContDiffAt ℝ 2 X p) (hc : ContDiffAt ℝ 2 c p) (hg : ContDiffAt ℝ 3 g p)
    (hg1 : dirDeriv X g p = 0) (hg2 : iterDirDeriv X 2 g p = 0) :
    iterDirDeriv (fun q ↦ c q • X q) 3 g p = (c p) ^ 3 • iterDirDeriv X 3 g p := by
  have h1 : dirDeriv (fun q ↦ c q • X q) g = fun q ↦ c q • dirDeriv X g q :=
    funext fun q ↦ dirDeriv_smul_field c X g q
  have hXg_c2 := hX.dirDeriv hg (by norm_num)
  have h2 : iterDirDeriv (fun q ↦ c q • X q) 2 g =ᶠ[𝓝 p]
      fun q ↦ (c q * dirDeriv X c q) • dirDeriv X g q + (c q * c q) • iterDirDeriv X 2 g q := by
    filter_upwards [contDiffAt_eventually_differentiableAt (hc.of_le (by norm_num)),
      contDiffAt_eventually_differentiableAt (hXg_c2.of_le (by norm_num))] with q hcq hXgq
    rw [iterDirDeriv_two, h1, dirDeriv_smul_field, dirDeriv_smul hcq hXgq, smul_add, smul_smul,
      smul_smul, iterDirDeriv_two]
  have hcd := hc.differentiableAt (by norm_num); have hXgd := hXg_c2.differentiableAt (by norm_num)
  have hXcd := ((hX.of_le (by norm_num)).dirDeriv hc (by norm_num)).differentiableAt one_ne_zero
  have hX2gd :=
    (hX.iterDirDeriv (k := 1) (m := 2) hg (by norm_num) (by norm_num)).differentiableAt one_ne_zero
  rw [iterDirDeriv_succ, dirDeriv_smul_field, dirDeriv_def, h2.fderiv_eq]
  change c p • dirDeriv X (fun q ↦ (c q * dirDeriv X c q) • dirDeriv X g q +
    (c q * c q) • iterDirDeriv X 2 g q) p = _
  rw [dirDeriv_add ((hcd.fun_mul hXcd).fun_smul hXgd) ((hcd.fun_mul hcd).fun_smul hX2gd),
    dirDeriv_smul (hcd.fun_mul hXcd) hXgd, dirDeriv_smul (hcd.fun_mul hcd) hX2gd,
    ← iterDirDeriv_two, hg1, hg2, smul_zero, zero_add, smul_zero, zero_add, smul_zero, zero_add,
    smul_smul, iterDirDeriv_succ]
  congr 1; ring

/-- Along a point where `X p 1 = 0`, `dirDeriv` reduces to a 1D horizontal derivative. -/
theorem dirDeriv_horiz {X : ℝ² → ℝ²} {g : ℝ² → E} {p : ℝ²}
    (hg : DifferentiableAt ℝ g p) (hX1 : X p 1 = 0) :
    dirDeriv X g p = X p 0 • deriv (fun u ↦ g (toLp 2 ![u, p 1])) (p 0) := by
  rw [dirDeriv_eq_add, hX1, zero_smul, add_zero, partialU_eq_deriv hg]

private lemma contDiffAt_horizSlice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ² → F} {p : ℝ²} {n : WithTop ℕ∞} (hf : ContDiffAt ℝ n f p) :
    ContDiffAt ℝ n (fun u : ℝ ↦ f (toLp 2 ![u, p 1])) (p 0) := by
  have hmap : ContDiffAt ℝ n (fun u : ℝ ↦ (toLp 2 ![u, p 1] : ℝ²)) (p 0) := by
    rw [show (fun u : ℝ ↦ (toLp 2 ![u, p 1] : ℝ²)) = fun u ↦
        u • EuclideanSpace.single 0 (1 : ℝ) + p 1 • EuclideanSpace.single 1 (1 : ℝ) by
      funext u; ext i; fin_cases i <;> simp]
    exact (contDiffAt_id.smul contDiffAt_const).add contDiffAt_const
  exact (by rwa [toLp_fin2_self] : ContDiffAt ℝ n f (toLp 2 ![p 0, p 1])).fun_comp (p 0) hmap

private lemma contDiffAt_deriv1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {t : ℝ} {m n : WithTop ℕ∞} (hf : ContDiffAt ℝ n f t) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (deriv f) t := (hf.fderiv_right hm).clm_apply contDiffAt_const

private lemma eventually_horizSlice {p : ℝ²} {P : ℝ² → Prop} (h : ∀ᶠ q in 𝓝 p, P q) :
    ∀ᶠ u in 𝓝 (p 0), P (toLp 2 ![u, p 1]) := by
  refine (hasDerivAt_horizSlice (p 1) (p 0)).continuousAt.eventually ?_
  dsimp only; rwa [toLp_fin2_self]

/-- **Second-order horizontal restriction formula.** When `X (u, p 1) 1 = 0` for `u` near `p 0`,
`iterDirDeriv X 2 g p` expands in terms of `V₁(u) = X (u, p 1) 0` and `g₀(u) = g (u, p 1)`. -/
theorem iterDirDeriv_two_horiz {X : ℝ² → ℝ²} {g : ℝ² → E} {p : ℝ²}
    (hX : ContDiffAt ℝ 1 X p) (hg : ContDiffAt ℝ 2 g p)
    (hX1 : ∀ᶠ u in 𝓝 (p 0), X (toLp 2 ![u, p 1]) 1 = 0) :
    let V₁ : ℝ → ℝ := fun u ↦ X (toLp 2 ![u, p 1]) 0
    let g₀ : ℝ → E := fun u ↦ g (toLp 2 ![u, p 1])
    iterDirDeriv X 2 g p =
      (V₁ (p 0) * deriv V₁ (p 0)) • deriv g₀ (p 0) + (V₁ (p 0) ^ 2) • iteratedDeriv 2 g₀ (p 0) := by
  intro V₁ g₀
  have hXg_d := (hX.dirDeriv hg (by norm_num)).differentiableAt one_ne_zero
  have hev : (fun u ↦ dirDeriv X g (toLp 2 ![u, p 1])) =ᶠ[𝓝 (p 0)] fun u ↦ V₁ u • deriv g₀ u := by
    filter_upwards [eventually_horizSlice (contDiffAt_eventually_differentiableAt
      (hg.of_le (by norm_num))), hX1] with u hgu hX1u
    simpa [V₁, g₀] using dirDeriv_horiz hgu hX1u
  have hV₁_d : DifferentiableAt ℝ V₁ (p 0) :=
    ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).contDiff.contDiffAt.fun_comp (p 0)
      (contDiffAt_horizSlice hX)).differentiableAt one_ne_zero
  have hdg₀_d := (contDiffAt_deriv1 (contDiffAt_horizSlice hg) (m := 1)
    (by norm_num)).differentiableAt one_ne_zero
  rw [iterDirDeriv_two, dirDeriv_horiz hXg_d (by simpa [toLp_fin2_self] using hX1.self_of_nhds),
    hev.deriv_eq, deriv_fun_smul hV₁_d hdg₀_d, show X p 0 = V₁ (p 0) by simp [V₁, toLp_fin2_self],
    smul_add, smul_smul, smul_smul, ← sq, iteratedDeriv_succ, iteratedDeriv_one, add_comm]

/-- **Third-order horizontal restriction formula.** When `X (u, p 1) 1 = 0` for `u` near `p 0`,
`iterDirDeriv X 3 g p` expands in terms of `V₁(u) = X (u, p 1) 0` and `g₀(u) = g (u, p 1)`. -/
theorem iterDirDeriv_three_horiz {X : ℝ² → ℝ²} {g : ℝ² → E} {p : ℝ²}
    (hX : ContDiffAt ℝ 2 X p) (hg : ContDiffAt ℝ 3 g p)
    (hX1 : ∀ᶠ u in 𝓝 (p 0), X (toLp 2 ![u, p 1]) 1 = 0) :
    let V₁ : ℝ → ℝ := fun u ↦ X (toLp 2 ![u, p 1]) 0
    let g₀ : ℝ → E := fun u ↦ g (toLp 2 ![u, p 1])
    iterDirDeriv X 3 g p =
      (V₁ (p 0) * deriv V₁ (p 0) ^ 2 + V₁ (p 0) ^ 2 * iteratedDeriv 2 V₁ (p 0)) • deriv g₀ (p 0) +
        (3 * V₁ (p 0) ^ 2 * deriv V₁ (p 0)) • iteratedDeriv 2 g₀ (p 0) +
        (V₁ (p 0) ^ 3) • iteratedDeriv 3 g₀ (p 0) := by
  intro V₁ g₀
  have hX2g_d :=
    (hX.iterDirDeriv (k := 1) (m := 2) hg (by norm_num) (by norm_num)).differentiableAt one_ne_zero
  have h2_ev : (fun u ↦ iterDirDeriv X 2 g (toLp 2 ![u, p 1])) =ᶠ[𝓝 (p 0)]
      fun u ↦ (V₁ u * deriv V₁ u) • deriv g₀ u + (V₁ u ^ 2) • iteratedDeriv 2 g₀ u := by
    filter_upwards [eventually_horizSlice ((hX.eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞)).mono
        fun _ hq ↦ hq.of_le (m := 1) (by norm_num)),
      eventually_horizSlice ((hg.eventually (by simp : (3 : WithTop ℕ∞) ≠ ∞)).mono
        fun _ hq ↦ hq.of_le (m := 2) (by norm_num)), hX1.eventually_nhds] with u hXu hgu hX1u
    simpa [V₁, g₀] using iterDirDeriv_two_horiz hXu hgu (by simpa using hX1u)
  have hV₁_c2 : ContDiffAt ℝ 2 V₁ (p 0) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).contDiff.contDiffAt.fun_comp (p 0)
      (contDiffAt_horizSlice hX)
  have hg₀_c3 : ContDiffAt ℝ 3 g₀ (p 0) := contDiffAt_horizSlice hg
  have hV₁_d := hV₁_c2.differentiableAt (by norm_num)
  have hdV₁_d := (contDiffAt_deriv1 hV₁_c2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdg₀_d := (contDiffAt_deriv1 hg₀_c3 (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hd2g₀_d : DifferentiableAt ℝ (iteratedDeriv 2 g₀) (p 0) := by
    rw [show iteratedDeriv 2 g₀ = deriv (deriv g₀) by
      funext u; rw [iteratedDeriv_succ, iteratedDeriv_one]]
    exact (contDiffAt_deriv1 (contDiffAt_deriv1 hg₀_c3 (m := 2) (by norm_num))
      (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [iterDirDeriv_succ, dirDeriv_horiz hX2g_d (by simpa [toLp_fin2_self] using hX1.self_of_nhds),
    h2_ev.deriv_eq,
    deriv_fun_add ((hV₁_d.fun_mul hdV₁_d).fun_smul hdg₀_d) ((hV₁_d.fun_pow 2).fun_smul hd2g₀_d),
    deriv_fun_smul (hV₁_d.fun_mul hdV₁_d) hdg₀_d, deriv_fun_smul (hV₁_d.fun_pow 2) hd2g₀_d,
    deriv_fun_mul hV₁_d hdV₁_d, show deriv (fun u ↦ V₁ u ^ 2) (p 0) =
      2 * V₁ (p 0) * deriv V₁ (p 0) by simpa [sq] using (hV₁_d.hasDerivAt.fun_pow 2).deriv,
    show X p 0 = V₁ (p 0) by simp [V₁, toLp_fin2_self]]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]; module

end DirectionalDerivatives

/-! ### 3. Planar Hessian matrix and Jacobian determinant -/

section PlanarHessianAndJacobian

/-- The $2 \times 2$ **planar Hessian matrix** $(\partial_i \partial_j g(p))_{i,j}$ of
`g : ℝ² → ℝ`. -/
def planarHessian (g : ℝ² → ℝ) (p : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fun q ↦ fderiv ℝ g q (EuclideanSpace.single j 1)) p (EuclideanSpace.single i 1)

/-- Definitional unfolding of `WaveFront.planarHessian`. -/
theorem planarHessian_def (g : ℝ² → ℝ) (p : ℝ²) :
    planarHessian g p = Matrix.of fun i j ↦
      fderiv ℝ (fun q ↦ fderiv ℝ g q (EuclideanSpace.single j 1)) p (EuclideanSpace.single i 1) :=
  rfl

/-- Entrywise evaluation of `WaveFront.planarHessian`. -/
@[simp, grind =] theorem planarHessian_apply (g : ℝ² → ℝ) (p : ℝ²) (i j : Fin 2) :
    planarHessian g p i j =
      fderiv ℝ (fun q ↦ fderiv ℝ g q (EuclideanSpace.single j 1)) p (EuclideanSpace.single i 1) :=
  rfl

/-- At a $C^2$ point of `g`, `planarHessian g p` is symmetric. -/
theorem planarHessian_isSymm {g : ℝ² → ℝ} {p : ℝ²} (hg : ContDiffAt ℝ 2 g p) :
    (planarHessian g p).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, planarHessian_apply, fderiv_coord_second hg]
  exact (hg.isSymmSndFDerivAt (by simp)).eq _ _

/-- Determinant formula for `WaveFront.planarHessian`. -/
theorem planarHessian_det_eq (g : ℝ² → ℝ) (p : ℝ²) :
    (planarHessian g p).det =
      partialU (partialU g) p * partialV (partialV g) p -
        partialU (partialV g) p * partialV (partialU g) p := by rw [Matrix.det_fin_two]; rfl

private lemma hasFDerivAt_mul_of_continuousAt_of_zero {a b : ℝ² → ℝ} {L : ℝ² →L[ℝ] ℝ} {p : ℝ²}
    (ha : ContinuousAt a p) (hb0 : b p = 0) (hb : HasFDerivAt b L p) :
    HasFDerivAt (fun q ↦ a q * b q) (a p • L) p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hshift : Tendsto (fun h : ℝ² ↦ p + h) (𝓝 0) (𝓝 p) := by
    simpa using tendsto_const_nhds.add (tendsto_id : Tendsto id (𝓝 (0 : ℝ²)) (𝓝 0))
  have h1 : (fun h ↦ a (p + h) - a p) =o[𝓝 0] (fun _ : ℝ² ↦ (1 : ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).mpr (by
      simpa [sub_self] using (ha.tendsto.comp hshift).sub_const (a p))
  have h2 : (fun h ↦ b (p + h)) =O[𝓝 0] (fun h : ℝ² ↦ ‖h‖) := by
    simpa [Function.comp_def, hb0, add_sub_cancel_left] using
      (hb.isBigO_sub.norm_right).comp_tendsto hshift
  have h12 : (fun h ↦ (a (p + h) - a p) * b (p + h)) =o[𝓝 0] (fun h : ℝ² ↦ ‖h‖) := by
    simpa only [one_mul] using h1.mul_isBigO h2
  have hbL : (fun h ↦ b (p + h) - L h) =o[𝓝 0] (fun h : ℝ² ↦ h) := by
    simpa [hb0] using hasFDerivAt_iff_isLittleO_nhds_zero.mp hb
  refine (h12.of_norm_right.add (hbL.const_mul_left (a p))).congr'
    (Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
  simp only [hb0, mul_zero, sub_zero, smul_apply, smul_eq_mul]; ring

/-- **Multiplicative scaling of the planar Hessian at a vanishing critical point.** -/
theorem planarHessian_mul_of_critical {μ g : ℝ² → ℝ} {p : ℝ²}
    (hμ : ContDiffAt ℝ 1 μ p) (hg : ContDiffAt ℝ 2 g p)
    (hg0 : g p = 0) (hg1 : fderiv ℝ g p = 0) :
    planarHessian (fun q ↦ μ q * g q) p = μ p • planarHessian g p := by
  ext i j
  simp only [planarHessian_apply, Matrix.smul_apply, smul_eq_mul]
  have hev : (fun q ↦ fderiv ℝ (fun r ↦ μ r * g r) q (EuclideanSpace.single j 1)) =ᶠ[𝓝 p]
      fun q ↦ fderiv ℝ μ q (EuclideanSpace.single j 1) * g q +
        μ q * fderiv ℝ g q (EuclideanSpace.single j 1) := by
    filter_upwards [contDiffAt_eventually_differentiableAt hμ,
      contDiffAt_eventually_differentiableAt (hg.of_le (by norm_num))] with q hμq hgq
    simp [fderiv_fun_mul hμq hgq, add_comm, mul_comm]
  rw [hev.fderiv_eq]
  have ha1 : ContinuousAt (fun q ↦ fderiv ℝ μ q (EuclideanSpace.single j 1)) p :=
    (hμ.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have hg0' : HasFDerivAt g (0 : ℝ² →L[ℝ] ℝ) p :=
    hg1 ▸ (hg.differentiableAt (by norm_num)).hasFDerivAt
  have h1 : HasFDerivAt (fun q ↦ fderiv ℝ μ q (EuclideanSpace.single j 1) * g q)
      (0 : ℝ² →L[ℝ] ℝ) p := by simpa using hasFDerivAt_mul_of_continuousAt_of_zero ha1 hg0 hg0'
  have h2 := hasFDerivAt_mul_of_continuousAt_of_zero hμ.continuousAt (by simp [hg1])
    (hg.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1))
  rw [(h1.fun_add h2).fderiv]; simp [fderiv_coord_second hg]

/-- The **planar Jacobian determinant** $\partial_u g_0 \partial_v g_1 -
\partial_u g_1 \partial_v g_0$ of `g : ℝ² → ℝ²` at `p`. -/
def planarJacDet (g : ℝ² → ℝ²) (p : ℝ²) : ℝ :=
  partialU g p 0 * partialV g p 1 - partialU g p 1 * partialV g p 0

/-- Definitional unfolding of `WaveFront.planarJacDet`. -/
theorem planarJacDet_def (g : ℝ² → ℝ²) (p : ℝ²) :
    planarJacDet g p = partialU g p 0 * partialV g p 1 - partialU g p 1 * partialV g p 0 := rfl

/-- `planarJacDet g p` equals the determinant of the Jacobian matrix of `fderiv ℝ g p`. -/
theorem planarJacDet_eq_det_toMatrix (g : ℝ² → ℝ²) (p : ℝ²) :
    planarJacDet g p =
      (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ g p : ℝ² →ₗ[ℝ] ℝ²)).det := by
  rw [planarJacDet_def, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, partialU_def, partialV_def,
    mul_comm]

/-- **Chain rule for `WaveFront.planarJacDet`.** -/
theorem planarJacDet_comp {f g : ℝ² → ℝ²} {p : ℝ²}
    (hf : DifferentiableAt ℝ f (g p)) (hg : DifferentiableAt ℝ g p) :
    planarJacDet (f ∘ g) p = planarJacDet f (g p) * planarJacDet g p := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [planarJacDet_eq_det_toMatrix, planarJacDet_eq_det_toMatrix, planarJacDet_eq_det_toMatrix,
    fderiv_comp p hf hg]
  change (LinearMap.toMatrix b b
    ((fderiv ℝ f (g p) : ℝ² →ₗ[ℝ] ℝ²).comp (fderiv ℝ g p : ℝ² →ₗ[ℝ] ℝ²))).det = _
  rw [LinearMap.toMatrix_comp b b b, Matrix.det_mul]

/-- Determinant scaling of the planar Hessian under multiplication at a vanishing critical point. -/
theorem planarHessian_det_mul_of_critical {μ g : ℝ² → ℝ} {p : ℝ²}
    (hμ : ContDiffAt ℝ 1 μ p) (hg : ContDiffAt ℝ 2 g p)
    (hg0 : g p = 0) (hg1 : fderiv ℝ g p = 0) :
    (planarHessian (fun q ↦ μ q * g q) p).det = (μ p) ^ 2 * (planarHessian g p).det := by
  rw [planarHessian_mul_of_critical hμ hg hg0 hg1, Matrix.det_smul, Fintype.card_fin]

/-- **Congruence law for the planar Hessian under composition at a critical point.** -/
theorem planarHessian_comp_of_critical {g : ℝ² → ℝ} {φ : ℝ² → ℝ²} {p : ℝ²}
    (hg : ContDiffAt ℝ 2 g (φ p)) (hφ : ContDiffAt ℝ 1 φ p) (hg1 : fderiv ℝ g (φ p) = 0) :
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    let J := LinearMap.toMatrix b b (fderiv ℝ φ p : ℝ² →ₗ[ℝ] ℝ²)
    planarHessian (g ∘ φ) p = Jᵀ * planarHessian g (φ p) * J := by
  intro b J; ext i j
  have hJ : ∀ k l : Fin 2, J k l = fderiv ℝ φ p (EuclideanSpace.single l 1) k := fun k l ↦ by
    simp [J, b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
  have hev : (fun q ↦ fderiv ℝ (g ∘ φ) q (EuclideanSpace.single j 1)) =ᶠ[𝓝 p]
      fun q ↦ ∑ k : Fin 2, fderiv ℝ φ q (EuclideanSpace.single j 1) k *
        fderiv ℝ g (φ q) (EuclideanSpace.single k 1) := by
    filter_upwards [hφ.continuousAt.eventually
        (contDiffAt_eventually_differentiableAt (hg.of_le (by norm_num))),
      contDiffAt_eventually_differentiableAt hφ] with q hgq hφq
    rw [fderiv_comp q hgq hφq, ContinuousLinearMap.comp_apply,
      fderiv_eq_partialU_add_partialV, Fin.sum_univ_two]
    simp [partialU_def, partialV_def, smul_eq_mul]
  have hsum := HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ by
    have ha : ContinuousAt (fun q ↦ fderiv ℝ φ q (EuclideanSpace.single j 1) k) p :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) k).continuous.continuousAt.comp
        ((hφ.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const)
    have hb := (hg.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single k 1)).comp p
      (hφ.differentiableAt one_ne_zero).hasFDerivAt
    exact (by simpa [hJ k j] using
      hasFDerivAt_mul_of_continuousAt_of_zero ha (by simp [hg1]) hb :
      HasFDerivAt (fun q ↦ fderiv ℝ φ q (EuclideanSpace.single j 1) k *
          fderiv ℝ g (φ q) (EuclideanSpace.single k 1))
        (J k j • (((fderiv ℝ (fderiv ℝ g) (φ p)).flip (EuclideanSpace.single k 1)).comp
          (fderiv ℝ φ p))) p)
  rw [planarHessian_apply, hev.fderiv_eq, hsum.fderiv]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
  have hexp : ∀ k : Fin 2, fderiv ℝ (fderiv ℝ g) (φ p) (fderiv ℝ φ p (EuclideanSpace.single i 1))
      (EuclideanSpace.single k 1) = ∑ l : Fin 2, J l i * planarHessian g (φ p) l k := fun k ↦ by
    conv_lhs => rw [eq_coord_smul_single (fderiv ℝ φ p (EuclideanSpace.single i 1))]
    rw [map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply, Fin.sum_univ_two]
    simp [hJ, planarHessian_apply, fderiv_coord_second hg, smul_eq_mul]
  simp_rw [hexp, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Determinant scaling of the planar Hessian under composition at a critical point. -/
theorem planarHessian_det_comp_of_critical {g : ℝ² → ℝ} {φ : ℝ² → ℝ²} {p : ℝ²}
    (hg : ContDiffAt ℝ 2 g (φ p)) (hφ : ContDiffAt ℝ 1 φ p) (hg1 : fderiv ℝ g (φ p) = 0) :
    (planarHessian (g ∘ φ) p).det = (planarJacDet φ p) ^ 2 * (planarHessian g (φ p)).det := by
  rw [planarHessian_comp_of_critical hg hφ hg1, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, ← planarJacDet_eq_det_toMatrix]; ring

/-- Corank $2 - \mathrm{rank}(H_g(p))$ of the planar Hessian matrix of `g` at `p`. -/
def planarHessianCorank (g : ℝ² → ℝ) (p : ℝ²) : ℕ := 2 - (planarHessian g p).rank

/-- Definitional unfolding of `WaveFront.planarHessianCorank`. -/
theorem planarHessianCorank_def (g : ℝ² → ℝ) (p : ℝ²) :
    planarHessianCorank g p = 2 - (planarHessian g p).rank := rfl

private lemma rank_fin2_eq_zero_iff (M : Matrix (Fin 2) (Fin 2) ℝ) : M.rank = 0 ↔ M = 0 := by
  rw [← Matrix.finrank_range_mulVecLin, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  ext i j
  simpa [Matrix.mulVec_single] using
    congrFun (congrFun (congrArg DFunLike.coe h) (Pi.single j (1 : ℝ))) i

private lemma rank_fin2_eq_two_iff (M : Matrix (Fin 2) (Fin 2) ℝ) : M.rank = 2 ↔ M.det ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa using Matrix.rank_of_det_ne_zero h⟩
  have hs : Function.Surjective M.mulVecLin :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using h)
  let e := LinearEquiv.ofBijective M.mulVecLin ⟨LinearMap.injective_iff_surjective.mpr hs, hs⟩
  have hmul : LinearMap.det (M.mulVecLin ∘ₗ e.symm.toLinearMap) = 1 := by
    rw [show M.mulVecLin ∘ₗ e.symm.toLinearMap = LinearMap.id from
      LinearMap.ext fun x ↦ e.apply_symm_apply x, LinearMap.det_id]
  rw [LinearMap.det_comp, Matrix.det_mulVecLin] at hmul
  exact fun h0 ↦ by simp [h0] at hmul

/-- `planarHessianCorank g p = 0` iff the planar Hessian is nonsingular (`det ≠ 0`). -/
theorem planarHessianCorank_eq_zero_iff (g : ℝ² → ℝ) (p : ℝ²) :
    planarHessianCorank g p = 0 ↔ (planarHessian g p).det ≠ 0 := by
  have hle : (planarHessian g p).rank ≤ 2 := by simpa using (planarHessian g p).rank_le_height
  rw [planarHessianCorank_def, ← rank_fin2_eq_two_iff]; omega

/-- `planarHessianCorank g p = 2` iff `planarHessian g p = 0`. -/
theorem planarHessianCorank_eq_two_iff (g : ℝ² → ℝ) (p : ℝ²) :
    planarHessianCorank g p = 2 ↔ planarHessian g p = 0 := by
  rw [planarHessianCorank_def, ← rank_fin2_eq_zero_iff]; omega

/-- `planarHessianCorank g p = 1` iff `planarHessian g p` is nonzero with vanishing determinant. -/
theorem planarHessianCorank_eq_one_iff (g : ℝ² → ℝ) (p : ℝ²) :
    planarHessianCorank g p = 1 ↔ planarHessian g p ≠ 0 ∧ (planarHessian g p).det = 0 := by
  have hle : (planarHessian g p).rank ≤ 2 := by simpa using (planarHessian g p).rank_le_height
  have h0 := rank_fin2_eq_zero_iff (planarHessian g p)
  have h2 := rank_fin2_eq_two_iff (planarHessian g p)
  rw [planarHessianCorank_def]
  exact ⟨fun h ↦ ⟨fun hz ↦ by have := h0.mpr hz; omega,
      by_contra fun hd ↦ by have := h2.mpr hd; omega⟩,
    fun ⟨hne, hd⟩ ↦ by have := mt h0.mp hne; have := mt h2.mp (not_not.mpr hd); omega⟩

/-- Planar map `g : ℝ² → ℝ²` has **corank one** at `p` when `planarJacDet g p = 0` and
`fderiv ℝ g p ≠ 0`. -/
def IsPlanarCorankOneAt (g : ℝ² → ℝ²) (p : ℝ²) : Prop :=
  planarJacDet g p = 0 ∧ fderiv ℝ g p ≠ 0

/-- Characterization of `WaveFront.IsPlanarCorankOneAt`. -/
@[simp, grind =] theorem isPlanarCorankOneAt_iff (g : ℝ² → ℝ²) (p : ℝ²) :
    IsPlanarCorankOneAt g p ↔ planarJacDet g p = 0 ∧ fderiv ℝ g p ≠ 0 := Iff.rfl

/-- Positive witness: `(u, v) ↦ (u, 0)` has corank one at the origin. -/
theorem isPlanarCorankOneAt_projFst : IsPlanarCorankOneAt (fun q : ℝ² ↦ toLp 2 ![q 0, 0]) 0 := by
  let L : ℝ² →L[ℝ] ℝ² :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight (EuclideanSpace.single 0 1)
  have hfun : (fun q : ℝ² ↦ toLp 2 ![q 0, 0]) = fun q ↦ L q := by
    funext q; ext i; fin_cases i <;> simp [L]
  rw [hfun, isPlanarCorankOneAt_iff, planarJacDet_def, partialU_def, partialV_def, L.fderiv]
  refine ⟨by simp [L], fun h ↦ ?_⟩
  simpa [L] using congrArg (fun T : ℝ² →L[ℝ] ℝ² ↦ T (EuclideanSpace.single 0 1) 0) h

/-- Negative witness: the identity map on `ℝ²` does not have corank one at the origin. -/
theorem not_isPlanarCorankOneAt_id : ¬ IsPlanarCorankOneAt (id : ℝ² → ℝ²) 0 := by
  rw [isPlanarCorankOneAt_iff, planarJacDet_def, partialU_def, partialV_def, fderiv_id]; simp

end PlanarHessianAndJacobian

/-! ### 4. Vertical smooth Hadamard factorization -/

section VerticalHadamard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Vertical Hadamard integral factor `∫ t in 0..1, partialV F (q 0, p 1 + t * (q 1 - p 1))`. -/
def verticalFactor (F : ℝ² → E) (p q : ℝ²) : E :=
  ∫ t in (0 : ℝ)..1, partialV F (toLp 2 ![q 0, p 1 + t * (q 1 - p 1)])

/-- Definitional unfolding of `WaveFront.verticalFactor`. -/
theorem verticalFactor_def (F : ℝ² → E) (p q : ℝ²) :
    verticalFactor F p q =
      ∫ t in (0 : ℝ)..1, partialV F (toLp 2 ![q 0, p 1 + t * (q 1 - p 1)]) := rfl

private lemma verticalSeg_mem_ball {p q : ℝ²} {r : ℝ} (hq : q ∈ Metric.ball p r)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (toLp 2 ![q 0, p 1 + t * (q 1 - p 1)] : ℝ²) ∈ Metric.ball p r := by
  rw [Metric.mem_ball] at hq ⊢
  have hsq : dist (toLp 2 ![q 0, p 1 + t * (q 1 - p 1)] : ℝ²) p ^ 2 ≤ dist q p ^ 2 := by
    simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one, sq_abs]
    rw [show p 1 + t * (q 1 - p 1) - p 1 = t * (q 1 - p 1) by ring, mul_pow]
    nlinarith [sq_nonneg (q 1 - p 1), show t ^ 2 ≤ 1 by nlinarith]
  exact lt_of_le_of_lt ((sq_le_sq₀ dist_nonneg dist_nonneg).mp hsq) hq

/-- On the horizontal line `q 1 = p 1`, `verticalFactor F p q` agrees with `partialV F q`. -/
theorem verticalFactor_on_line [CompleteSpace E] (F : ℝ² → E) {p q : ℝ²} (hq : q 1 = p 1) :
    verticalFactor F p q = partialV F q := by
  have hpt : ∀ t : ℝ, (toLp 2 ![q 0, p 1 + t * (q 1 - p 1)] : ℝ²) = q := fun t ↦ by
    ext i; fin_cases i <;> simp [hq]
  rw [verticalFactor_def]; simp_rw [hpt]; rw [intervalIntegral.integral_const]; simp

/-- **Vertical Hadamard factorization.** If `F` is $C^1$ on `Metric.ball p r` and vanishes along
`q 1 = p 1` in the ball, then `F q = (q 1 - p 1) • verticalFactor F p q` on `Metric.ball p r`. -/
theorem verticalFactor_mul_eq [CompleteSpace E] {F : ℝ² → E} {p : ℝ²} {r : ℝ}
    (hF : ContDiffOn ℝ 1 F (Metric.ball p r))
    (hvan : ∀ q ∈ Metric.ball p r, q 1 = p 1 → F q = 0)
    {q : ℝ²} (hq : q ∈ Metric.ball p r) :
    F q = (q 1 - p 1) • verticalFactor F p q := by
  let γ : ℝ → ℝ² := fun t ↦ toLp 2 ![q 0, p 1 + t * (q 1 - p 1)]
  have hγ_d : ∀ t : ℝ, HasDerivAt γ ((q 1 - p 1) • EuclideanSpace.single 1 1) t := fun t ↦ by
    rw [show γ = fun s : ℝ ↦ q 0 • EuclideanSpace.single 0 (1 : ℝ) +
        (p 1 + s * (q 1 - p 1)) • EuclideanSpace.single 1 (1 : ℝ) by
      funext s; ext i; fin_cases i <;> simp [γ]]
    exact ((by simpa using ((hasDerivAt_id t).mul_const (q 1 - p 1)).const_add (p 1) :
      HasDerivAt (fun s : ℝ ↦ p 1 + s * (q 1 - p 1)) (q 1 - p 1) t).smul_const _).const_add _
  have hmem : ∀ t ∈ Set.uIcc (0 : ℝ) 1, γ t ∈ Metric.ball p r := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht; exact verticalSeg_mem_ball hq ht.1 ht.2
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ F (γ s)) ((q 1 - p 1) • partialV F (γ t)) t := fun t ht ↦ by
    simpa [partialV_def, map_smul, Function.comp_def] using
      ((hF.contDiffAt (Metric.isOpen_ball.mem_nhds (hmem t ht))).differentiableAt
        one_ne_zero).hasFDerivAt.comp_hasDerivAt t (hγ_d t)
  have hcont : ContinuousOn (fun t ↦ (q 1 - p 1) • partialV F (γ t)) (Set.uIcc 0 1) :=
    continuousOn_const.smul ((hF.partialV Metric.isOpen_ball (m := 0)
      (by norm_num)).continuousOn.comp (fun t _ ↦ (hγ_d t).continuousAt.continuousWithinAt) hmem)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [show γ 1 = q by ext i; fin_cases i <;> simp [γ],
    hvan (γ 0) (verticalSeg_mem_ball hq le_rfl zero_le_one) (by simp [γ]),
    sub_zero, intervalIntegral.integral_smul] at hFTC
  exact hFTC.symm

/-- **Smoothness of `WaveFront.verticalFactor`.** If `F` is $C^\infty$ on `Metric.ball p r`, then
`verticalFactor F p` is $C^\infty$ on `Metric.ball p r`. -/
theorem contDiffOn_verticalFactor {F : ℝ² → E} {p : ℝ²} {r : ℝ}
    (hF : ContDiffOn ℝ ∞ F (Metric.ball p r)) :
    ContDiffOn ℝ ∞ (verticalFactor F p) (Metric.ball p r) := by
  let ψ : ℝ² × ℝ → ℝ² := fun z ↦ toLp 2 ![z.1 0, p 1 + z.2 * (z.1 1 - p 1)]
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hψ : ContDiff ℝ ∞ ψ := by
    rw [show ψ = fun z : ℝ² × ℝ ↦ P0 z.1 • EuclideanSpace.single 0 (1 : ℝ) +
        (p 1 + z.2 * (P1 z.1 - p 1)) • EuclideanSpace.single 1 (1 : ℝ) by
      funext z; ext i; fin_cases i <;> simp [ψ, P0, P1]]
    exact ((P0.contDiff.comp contDiff_fst).smul contDiff_const).add
      ((contDiff_const.add (contDiff_snd.mul
        ((P1.contDiff.comp contDiff_fst).sub contDiff_const))).smul contDiff_const)
  refine (TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := (volume : Measure I))
    (g := fun _ : I ↦ (1 : ℝ)) (integrable_const 1) continuous_subtypeVal
    (Metric.isOpen_ball.preimage hψ.continuous)
    ((hF.partialV Metric.isOpen_ball (m := ∞) (by simp)).comp hψ.contDiffOn fun _ hz ↦ hz)
    fun q hq t ↦ verticalSeg_mem_ball hq t.property.1 t.property.2).congr fun q _ ↦ ?_
  simp only [verticalFactor_def, one_smul, ψ]
  rw [TauCeti.intervalIntegral_eq_integral_unitInterval]
  rfl

end VerticalHadamard

/-! ### 5. Contact order and $A_k$ singularities -/

section ContactOrder

/-- A 1D function `g : ℝ → ℝ` has an **$A_k$ singularity** at `t₀` when its derivatives of orders
`1 ≤ i ≤ k` vanish at `t₀` while its `(k + 1)`-st derivative is nonzero. -/
def HasAkSingularityAt (g : ℝ → ℝ) (t₀ : ℝ) (k : ℕ) : Prop :=
  (∀ i, 1 ≤ i → i ≤ k → iteratedDeriv i g t₀ = 0) ∧ iteratedDeriv (k + 1) g t₀ ≠ 0

/-- Characterization of `WaveFront.HasAkSingularityAt`. -/
@[simp, grind =] theorem hasAkSingularityAt_iff (g : ℝ → ℝ) (t₀ : ℝ) (k : ℕ) :
    HasAkSingularityAt g t₀ k ↔
      (∀ i, 1 ≤ i → i ≤ k → iteratedDeriv i g t₀ = 0) ∧ iteratedDeriv (k + 1) g t₀ ≠ 0 := Iff.rfl

/-- Planar curve `α` and level set `F` have **exact `(k + 1)`-point contact** at `t₀`. -/
def HasPointContactAt (α : ℝ → ℝ²) (F : ℝ² → ℝ) (t₀ : ℝ) (k : ℕ) : Prop :=
  (∀ i ≤ k, iteratedDeriv i (F ∘ α) t₀ = 0) ∧ iteratedDeriv (k + 1) (F ∘ α) t₀ ≠ 0

/-- Characterization of `WaveFront.HasPointContactAt`. -/
@[simp, grind =] theorem hasPointContactAt_iff (α : ℝ → ℝ²) (F : ℝ² → ℝ) (t₀ : ℝ) (k : ℕ) :
    HasPointContactAt α F t₀ k ↔
      (∀ i ≤ k, iteratedDeriv i (F ∘ α) t₀ = 0) ∧ iteratedDeriv (k + 1) (F ∘ α) t₀ ≠ 0 := Iff.rfl

/-- Planar curve `α` and level set `F` have **at least `(k + 1)`-point contact** at `t₀`. -/
def HasAtLeastPointContactAt (α : ℝ → ℝ²) (F : ℝ² → ℝ) (t₀ : ℝ) (k : ℕ) : Prop :=
  ∀ i ≤ k, iteratedDeriv i (F ∘ α) t₀ = 0

/-- Characterization of `WaveFront.HasAtLeastPointContactAt`. -/
@[simp, grind =] theorem hasAtLeastPointContactAt_iff (α : ℝ → ℝ²) (F : ℝ² → ℝ) (t₀ : ℝ) (k : ℕ) :
    HasAtLeastPointContactAt α F t₀ k ↔ ∀ i ≤ k, iteratedDeriv i (F ∘ α) t₀ = 0 := Iff.rfl

/-- Exact point contact is equivalent to `F (α t₀) = 0` and an $A_k$ singularity of `F ∘ α`. -/
theorem hasPointContactAt_iff_hasAkSingularityAt (α : ℝ → ℝ²) (F : ℝ² → ℝ) (t₀ : ℝ) (k : ℕ) :
    HasPointContactAt α F t₀ k ↔ F (α t₀) = 0 ∧ HasAkSingularityAt (F ∘ α) t₀ k := by
  simp only [hasPointContactAt_iff, hasAkSingularityAt_iff]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by simpa using h0 0 (Nat.zero_le k), fun i _ hi ↦ h0 i hi, h1⟩,
    fun ⟨hval, h0, h1⟩ ↦ ⟨fun i hi ↦ (Nat.eq_zero_or_pos i).elim
      (fun hz ↦ by simpa [hz] using hval) (fun hp ↦ h0 i hp hi), h1⟩⟩

/-- Exact point contact of order `k` implies at least contact of order `k`. -/
theorem HasPointContactAt.hasAtLeastPointContactAt {α : ℝ → ℝ²} {F : ℝ² → ℝ} {t₀ : ℝ} {k : ℕ}
    (h : HasPointContactAt α F t₀ k) : HasAtLeastPointContactAt α F t₀ k := h.1

/-- `HasAtLeastPointContactAt` is antitone in the contact order. -/
theorem HasAtLeastPointContactAt.anti {α : ℝ → ℝ²} {F : ℝ² → ℝ} {t₀ : ℝ} {j k : ℕ}
    (h : HasAtLeastPointContactAt α F t₀ k) (hjk : j ≤ k) :
    HasAtLeastPointContactAt α F t₀ j := fun i hi ↦ h i (hi.trans hjk)

/-- Exact contact order is unique: `HasPointContactAt α F t₀ k` precludes any other `j ≠ k`. -/
theorem HasPointContactAt.not_hasPointContactAt_of_ne {α : ℝ → ℝ²} {F : ℝ² → ℝ} {t₀ : ℝ} {j k : ℕ}
    (h : HasPointContactAt α F t₀ k) (hne : j ≠ k) : ¬ HasPointContactAt α F t₀ j := fun hj ↦
  (lt_or_gt_of_ne hne).elim (fun hlt ↦ hj.2 (h.1 (j + 1) hlt)) (fun hgt ↦ h.2 (hj.1 (k + 1) hgt))

private lemma iteratedDeriv_pow_eq (k i : ℕ) :
    iteratedDeriv i (fun x : ℝ ↦ x ^ k) =
      fun x : ℝ ↦ (Nat.descFactorial k i : ℝ) * x ^ (k - i) := by
  induction i with
  | zero => funext x; simp
  | succ i ih =>
      funext x; rw [iteratedDeriv_succ, ih]
      by_cases h : k ≤ i
      · simp [Nat.sub_eq_zero_of_le h]
      · rw [((hasDerivAt_pow (k - i) x).const_mul (Nat.descFactorial k i : ℝ)).deriv,
          Nat.descFactorial_succ, Nat.cast_mul, Nat.sub_sub]; ring

/-- **Positive witness for contact order.** For `k ≥ 1`, `α(t) = (t, 0)` and `F_k(u, v) = u^k - v`
have exact `k`-point contact (`HasPointContactAt α F_k 0 (k - 1)`). -/
theorem hasPointContactAt_axis_pow {k : ℕ} (hk : 1 ≤ k) :
    HasPointContactAt (fun t : ℝ ↦ (toLp 2 ![t, 0] : ℝ²))
      (fun q : ℝ² ↦ q 0 ^ k - q 1) 0 (k - 1) := by
  rw [hasPointContactAt_iff, show ((fun q : ℝ² ↦ q 0 ^ k - q 1) ∘
      fun t : ℝ ↦ (toLp 2 ![t, 0] : ℝ²)) = fun t : ℝ ↦ t ^ k by funext t; simp]
  exact ⟨fun i hi ↦ by rw [iteratedDeriv_pow_eq]; simp [zero_pow (by omega : k - i ≠ 0)],
    by rw [Nat.sub_add_cancel hk, iteratedDeriv_pow_eq]; simp⟩

/-- **Negative witness for contact order.** For `k ≥ 1`, `α(t) = (t, 0)` and `F_k(u, v) = u^k - v`
do not have at least `(k + 1)`-point contact at the origin. -/
theorem not_hasAtLeastPointContactAt_axis_pow {k : ℕ} (hk : 1 ≤ k) :
    ¬ HasAtLeastPointContactAt (fun t : ℝ ↦ (toLp 2 ![t, 0] : ℝ²))
      (fun q : ℝ² ↦ q 0 ^ k - q 1) 0 k := fun h ↦
  (hasPointContactAt_axis_pow hk).2 (by simpa [Nat.sub_add_cancel hk] using h k le_rfl)

/-- **Positive witness for `HasAkSingularityAt`.** `t ↦ t ^ (k + 1)` has an $A_k$ singularity. -/
theorem hasAkSingularityAt_pow (k : ℕ) : HasAkSingularityAt (fun t : ℝ ↦ t ^ (k + 1)) 0 k :=
  ⟨fun i _ hi ↦ by rw [iteratedDeriv_pow_eq]; simp [zero_pow (by omega : k + 1 - i ≠ 0)],
    by rw [iteratedDeriv_pow_eq]; simp⟩

/-- **Negative witness for `HasAkSingularityAt`.** Zero has no $A_k$ singularity at `0`. -/
theorem not_hasAkSingularityAt_zero (k : ℕ) : ¬ HasAkSingularityAt (fun _ : ℝ ↦ (0 : ℝ)) 0 k :=
  fun ⟨_, hne⟩ ↦ hne (by simp)

end ContactOrder

end

end WaveFront
