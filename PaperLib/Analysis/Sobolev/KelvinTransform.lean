module

public import PaperLib.Analysis.Harmonic.KelvinTransform
public import PaperLib.Analysis.Sobolev.SharpEuclidean.Profile
public import TauCeti.Analysis.Sobolev.D1p0.Basic

import PaperLib.Analysis.Sobolev.SharpStability.TalentiD1p0
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Geometry.Euclidean.Inversion

/-!
# The Euclidean Kelvin Transform on Critical Lebesgue and Homogeneous Sobolev Spaces

For an integer dimension $n \ge 3$, conformal inversion $\iota(x) = \|x\|^{-2} x$ across the unit
sphere $S^{n-1} \subset \mathbb{R}^n$ induces a linear isometric involution on both the critical
Lebesgue space $L^{2^*}(\mathbb{R}^n)$ ($2^* = 2n / (n - 2)$) and the homogeneous Sobolev space
$D^{1,2}_0(\mathbb{R}^n)$, while intertwining the Dirichlet pairing with the dual-weight Kelvin
transform $\mathcal{K}^*[f](x) = \|x\|^{-(n+2)} f(\iota(x))$.

The main analytic ingredients are:
1. The Jacobian change-of-variables formula for unit-sphere inversion on any nontrivial
   finite-dimensional real inner product space equipped with an additive Haar measure:
   $\int g(y)\,dy = \int \|x\|^{-2n} g(\iota(x))\,dx$;
2. Since $(2 - n) 2^* = -2n$, the pointwise Kelvin transform $\mathcal{K}[u](x) = \|x\|^{2-n}
   u(\iota(x))$ preserves the $L^{2^*}$ seminorm and induces a linear isometric involution
   `Sobolev.kelvinLpEquiv` on $L^{2^*}(\mathbb{R}^n)$, together with the $L^2$-duality identity
   $\int f \cdot \mathcal{K}[v] = \int \mathcal{K}^*[f] \cdot v$;
3. In dimension $n \ge 3$, smooth compactly supported test functions vanishing in a neighborhood of
   the origin are dense in $D^{1,2}_0(\mathbb{R}^n)$ (`Sobolev.dense_punctured_testFunctions`);
4. On punctured test functions $\psi \in C_c^\infty(\mathbb{R}^n \setminus \{0\})$, Green's first
   identity combined with the conformal Laplacian identity
   $\Delta(\mathcal{K}[\psi])(x) = \|x\|^{-(n+2)} (\Delta \psi)(\iota(x))$ gives
   $\|\nabla(\mathcal{K}[\psi])\|_{L^2} = \|\nabla \psi\|_{L^2}$, which extends uniquely by
   continuity to a self-adjoint linear isometric involution `Sobolev.kelvinD1p0Equiv` on
   $D^{1,2}_0(\mathbb{R}^n)$ intertwined with $\mathcal{K}$ by the Sobolev embedding
   $D^{1,2}_0(\mathbb{R}^n) \hookrightarrow L^{2^*}(\mathbb{R}^n)$.

## Main declarations

* `Sobolev.kelvinDualTransform`: dual-weight Kelvin transform
  $f \mapsto \|x\|^{-(\dim_{\mathbb{R}} E + 2)} f(\iota(x))$ ($0$ at the origin), with evaluation,
  linearity, and punctured-space involution API (`Sobolev.kelvinDualTransform_def`,
  `Sobolev.kelvinDualTransform_zero`, `Sobolev.kelvinDualTransform_of_ne_zero`,
  `Sobolev.kelvinDualTransform_add`, `Sobolev.kelvinDualTransform_smul`,
  `Sobolev.kelvinDualTransform_involutive_of_ne_zero`).
* `Sobolev.kelvinTransform_one_add_norm_sq_rpow_of_ne_zero`,
  `Sobolev.kelvinDualTransform_one_add_norm_sq_rpow_of_ne_zero`: invariance of the standard
  Aubin--Talenti profile and its critical power under $\mathcal{K}$ and $\mathcal{K}^*$.
* `Sobolev.sobolevConjugate_two_pos`, `Sobolev.one_le_ofReal_sobolevConjugate_two`,
  `Sobolev.two_sub_mul_sobolevConjugate_two`, `Sobolev.sobolevConjugate_three_two`,
  `Sobolev.ofReal_sobolevConjugate_three_two`: critical Sobolev exponent identities for $p = 2$
  and $n \ge 3$ (including $2^* = 6$ for $n = 3$).
* `Sobolev.lintegral_comp_inversion_zero_one`, `Sobolev.integral_comp_inversion_zero_one`,
  `Sobolev.integrable_comp_inversion_zero_one_iff`,
  `Sobolev.quasiMeasurePreserving_inversion_zero_one`: change of variables and
  quasi-measure-preservation for unit-sphere inversion.
* `Sobolev.eLpNorm_kelvinTransform_sobolevConjugate`,
  `Sobolev.memLp_kelvinTransform_sobolevConjugate`,
  `Sobolev.memLp_kelvinTransform_sobolevConjugate_iff`, `Sobolev.kelvinLpEquiv`,
  `Sobolev.kelvinLpEquiv_apply_ae`, `Sobolev.kelvinLpEquiv_symm`,
  `Sobolev.kelvinLpEquiv_involutive`, `Sobolev.integral_mul_kelvinTransform`:
  the $L^{2^*}$-isometric involution and duality pairing.
* `Sobolev.dense_punctured_testFunctions`: density of $C_c^\infty(\mathbb{R}^n \setminus \{0\})$
  in $D^{1,2}_0(\mathbb{R}^n)$ for $n \ge 3$.
* `Sobolev.kelvinTestFunction`, `Sobolev.norm_ofTestFunctionₗ_kelvinTestFunction`,
  `Sobolev.kelvinD1p0Equiv`, `Sobolev.kelvinD1p0Equiv_ofTestFunctionₗ`,
  `Sobolev.kelvinD1p0Equiv_unique`, `Sobolev.kelvinD1p0Equiv_symm`,
  `Sobolev.kelvinD1p0Equiv_involutive`, `Sobolev.inner_kelvinD1p0Equiv_kelvinD1p0Equiv`,
  `Sobolev.inner_kelvinD1p0Equiv_left`, `Sobolev.inner_kelvinD1p0Equiv_right`,
  `Sobolev.sobolevEmbeddingL_kelvinD1p0Equiv_ae`, `Sobolev.kelvinD1p0Equiv_fixed_of_weak_eq`:
  the $D^{1,2}_0(\mathbb{R}^n)$ isometric involution, Sobolev intertwining, and weak-solution
  Kelvin symmetry.

## References

* Antonio J. Fernández, María Medina, Angela Pistoia, *Blowing-up solutions to competitive
  critical systems in dimension 3*, arXiv:2411.07951 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open EuclideanGeometry Filter InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient Laplacian RealInnerProductSpace Topology

namespace Sobolev

/-! ### 1. Dual-Weight Kelvin Transform and Pointwise Symmetries -/

section DualKelvin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **dual-weight unit-sphere Kelvin transform** $\mathcal{K}^*[f] : E \to \mathbb{R}$ of a
scalar function $f : E \to \mathbb{R}$, sending $0$ to $0$ and $x \neq 0$ to
$\|x\|^{-(\dim_{\mathbb{R}} E + 2)} f(\mathrm{inversion}(0, 1)(x))$. It is the formal $L^2$
adjoint of `InnerProductSpace.kelvinTransform` with respect to additive Haar measure. -/
def kelvinDualTransform (f : E → ℝ) (x : E) : ℝ :=
  if ‖x‖ = 0 then 0
  else ‖x‖ ^ (-(Module.finrank ℝ E : ℝ) - 2) * f (EuclideanGeometry.inversion (0 : E) 1 x)

/-- Explicit defining formula for `Sobolev.kelvinDualTransform`. -/
theorem kelvinDualTransform_def (f : E → ℝ) (x : E) :
    kelvinDualTransform f x =
      if ‖x‖ = 0 then 0
      else ‖x‖ ^ (-(Module.finrank ℝ E : ℝ) - 2) * f (EuclideanGeometry.inversion (0 : E) 1 x) := by
  rw [kelvinDualTransform]

/-- By convention, the dual-weight Kelvin transform vanishes at the origin. -/
@[simp, grind =]
theorem kelvinDualTransform_zero (f : E → ℝ) : kelvinDualTransform f (0 : E) = 0 := by
  simp [kelvinDualTransform]

/-- Away from the origin, the dual-weight Kelvin transform evaluates to
$\|x\|^{-\dim_{\mathbb{R}} E - 2} f(\mathrm{inversion}(0, 1)(x))$. -/
theorem kelvinDualTransform_of_ne_zero (f : E → ℝ) {x : E} (hx : x ≠ 0) :
    kelvinDualTransform f x =
      ‖x‖ ^ (-(Module.finrank ℝ E : ℝ) - 2) * f (EuclideanGeometry.inversion (0 : E) 1 x) := by
  simp [kelvinDualTransform, hx]

/-- Pointwise additivity of `Sobolev.kelvinDualTransform`. -/
@[simp, grind =]
theorem kelvinDualTransform_add (f g : E → ℝ) :
    kelvinDualTransform (f + g) = kelvinDualTransform f + kelvinDualTransform g := by
  ext x
  by_cases hx : x = 0
  · subst hx; simp
  · simp [kelvinDualTransform_of_ne_zero _ hx, mul_add]

/-- Pointwise negation symmetry of `Sobolev.kelvinDualTransform`. -/
@[simp, grind =]
theorem kelvinDualTransform_neg (f : E → ℝ) :
    kelvinDualTransform (-f) = -kelvinDualTransform f := by
  ext x
  by_cases hx : x = 0
  · subst hx; simp
  · simp [kelvinDualTransform_of_ne_zero _ hx]

/-- Pointwise subtractivity of `Sobolev.kelvinDualTransform`. -/
@[simp, grind =]
theorem kelvinDualTransform_sub (f g : E → ℝ) :
    kelvinDualTransform (f - g) = kelvinDualTransform f - kelvinDualTransform g := by
  rw [sub_eq_add_neg, kelvinDualTransform_add, kelvinDualTransform_neg, ← sub_eq_add_neg]

/-- Pointwise scalar homogeneity of `Sobolev.kelvinDualTransform`. -/
@[simp, grind =]
theorem kelvinDualTransform_smul (c : ℝ) (f : E → ℝ) :
    kelvinDualTransform (c • f) = c • kelvinDualTransform f := by
  ext x
  by_cases hx : x = 0
  · subst hx; simp
  · rw [Pi.smul_apply, kelvinDualTransform_of_ne_zero (c • f) hx,
      kelvinDualTransform_of_ne_zero f hx, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring

/-- The dual-weight Kelvin transform of the zero function is the zero function. -/
@[simp, grind =]
theorem kelvinDualTransform_zero_fun :
    kelvinDualTransform (0 : E → ℝ) = 0 := by
  ext x
  by_cases hx : x = 0
  · subst hx; simp
  · simp [kelvinDualTransform_of_ne_zero _ hx]

/-- On the unit sphere $\|x\| = 1$, `Sobolev.kelvinDualTransform` fixes values pointwise. -/
theorem kelvinDualTransform_of_norm_eq_one (f : E → ℝ) {x : E} (hx : ‖x‖ = 1) :
    kelvinDualTransform f x = f x := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)
  have hmem : x ∈ sphere (0 : E) 1 := by simp [hx]
  rw [kelvinDualTransform_of_ne_zero f hx0, hx, Real.one_rpow, one_mul,
    inversion_of_mem_sphere hmem]

/-- **Exact involution on $E \setminus \{0\}$**: applying `Sobolev.kelvinDualTransform` twice
recovers $f(x)$ at every nonzero point $x \in E \setminus \{0\}$. -/
theorem kelvinDualTransform_involutive_of_ne_zero (f : E → ℝ) {x : E} (hx : x ≠ 0) :
    kelvinDualTransform (kelvinDualTransform f) x = f x := by
  set n := (Module.finrank ℝ E : ℝ)
  have hι0 : inversion (0 : E) 1 x ≠ 0 := by simp [hx]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [kelvinDualTransform_of_ne_zero _ hx, kelvinDualTransform_of_ne_zero f hι0,
    norm_inversion_zero_one, inversion_inversion (0 : E) one_ne_zero x, ← mul_assoc,
    Real.inv_rpow hxpos.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hxpos (-n - 2)).ne', one_mul]

/-- Set-level involutivity of `Sobolev.kelvinDualTransform` on the punctured space $\{0\}^c$. -/
theorem eqOn_kelvinDualTransform_kelvinDualTransform_compl_zero (f : E → ℝ) :
    EqOn (kelvinDualTransform (kelvinDualTransform f)) f ({0}ᶜ : Set E) :=
  fun _ hx ↦ kelvinDualTransform_involutive_of_ne_zero f hx

/-- Pointwise invariance of the standard Aubin--Talenti radial profile
$x \mapsto (1 + \|x\|^2)^{(2 - n) / 2}$ under `InnerProductSpace.kelvinTransform` away from the
origin. -/
theorem kelvinTransform_one_add_norm_sq_rpow_of_ne_zero {x : E} (hx : x ≠ 0) :
    InnerProductSpace.kelvinTransform
        (fun y : E ↦ (1 + ‖y‖ ^ 2) ^ ((2 - (Module.finrank ℝ E : ℝ)) / 2)) x =
      (1 + ‖x‖ ^ 2) ^ ((2 - (Module.finrank ℝ E : ℝ)) / 2) := by
  set n := (Module.finrank ℝ E : ℝ)
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hxpos
  rw [kelvinTransform_of_ne_zero _ hx, smul_eq_mul, norm_inversion_zero_one]
  have h1 : 1 + (‖x‖⁻¹) ^ 2 = (‖x‖ ^ 2)⁻¹ * (1 + ‖x‖ ^ 2) := by
    field_simp [hxpos.ne']
    ring
  have hpow : (‖x‖ ^ 2) ^ ((2 - n) / 2) = ‖x‖ ^ (2 - n) := by
    rw [← Real.rpow_two ‖x‖, ← Real.rpow_mul hxpos.le]
    congr 1
    ring
  rw [h1, Real.mul_rpow (inv_nonneg.mpr hsq_pos.le) (by positivity),
    Real.inv_rpow hsq_pos.le, hpow, ← mul_assoc,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos hxpos (2 - n)).ne', one_mul]

/-- Pointwise invariance of the critical nonlinear source profile
$x \mapsto (1 + \|x\|^2)^{-(n + 2) / 2}$ under `Sobolev.kelvinDualTransform` away from the
origin. -/
theorem kelvinDualTransform_one_add_norm_sq_rpow_of_ne_zero {x : E} (hx : x ≠ 0) :
    kelvinDualTransform
        (fun y : E ↦ (1 + ‖y‖ ^ 2) ^ (-((Module.finrank ℝ E : ℝ) + 2) / 2)) x =
      (1 + ‖x‖ ^ 2) ^ (-((Module.finrank ℝ E : ℝ) + 2) / 2) := by
  set n := (Module.finrank ℝ E : ℝ)
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hxpos
  rw [kelvinDualTransform_of_ne_zero _ hx, norm_inversion_zero_one]
  have h1 : 1 + (‖x‖⁻¹) ^ 2 = (‖x‖ ^ 2)⁻¹ * (1 + ‖x‖ ^ 2) := by
    field_simp [hxpos.ne']
    ring
  have hpow : (‖x‖ ^ 2) ^ (-(n + 2) / 2) = ‖x‖ ^ (-n - 2) := by
    rw [← Real.rpow_two ‖x‖, ← Real.rpow_mul hxpos.le]
    congr 1
    ring
  rw [h1, Real.mul_rpow (inv_nonneg.mpr hsq_pos.le) (by positivity),
    Real.inv_rpow hsq_pos.le, hpow, ← mul_assoc,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos hxpos (-n - 2)).ne', one_mul]

end DualKelvin

/-! ### 2. Critical Sobolev Exponent Identities for `p = 2` and `n ≥ 3` -/

section ExponentPlumbing

/-- The critical Sobolev exponent $2^* = 2n / (n - 2)$ is positive for $n \ge 3$. -/
theorem sobolevConjugate_two_pos {n : ℕ} (hn : 3 ≤ n) :
    0 < TauCeti.sobolevConjugate n 2 :=
  TauCeti.sobolevConjugate_pos (by norm_num) (by exact_mod_cast (by omega : 2 < n))

/-- For $n \ge 3$, the critical Sobolev exponent $2^*$ satisfies $1 \le 2^*$ in
$\mathbb{R}_{\ge 0}^\infty$. -/
theorem one_le_ofReal_sobolevConjugate_two {n : ℕ} (hn : 3 ≤ n) :
    (1 : ℝ≥0∞) ≤ ENNReal.ofReal (TauCeti.sobolevConjugate n 2) :=
  TauCeti.one_le_ofReal_sobolevConjugate (by norm_num) (by exact_mod_cast (by omega : 2 < n))

/-- The critical Sobolev conjugate reciprocal relation
$(2^*)^{-1} + n^{-1} = 2^{-1}$ in $\mathbb{R}_{\ge 0}^\infty$ on `EuclideanSpace ℝ (Fin n)` for
$n \ge 3$. -/
private lemma sobolevConjugate_two_inv_add_finrank_inv {n : ℕ} (hn : 3 ≤ n) :
    (ENNReal.ofReal (TauCeti.sobolevConjugate n 2))⁻¹ +
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0∞)⁻¹ =
      (2 : ℝ≥0∞)⁻¹ := by
  have h := TauCeti.sobolevConjugate_inv_add_finrank_inv_of_pos (n := n) (p := 2)
    (by norm_num) (by exact_mod_cast (by omega : 2 < n))
  simpa only [ENNReal.ofReal_ofNat] using h

/-- Conformal weight scaling identity $(2 - n) \cdot 2^* = -2n$ for $n \ge 3$. -/
theorem two_sub_mul_sobolevConjugate_two {n : ℕ} (hn : 3 ≤ n) :
    (2 - (n : ℝ)) * TauCeti.sobolevConjugate n 2 = -(2 * (n : ℝ)) := by
  have hsub : (n : ℝ) - 2 ≠ 0 := by
    have : (2 : ℝ) < n := by exact_mod_cast (by omega : 2 < n)
    linarith
  rw [TauCeti.sobolevConjugate_def]
  field_simp [hsub]
  ring

/-- In dimension $n = 3$, the critical Sobolev exponent for $p = 2$ is $2^* = 6$. -/
theorem sobolevConjugate_three_two : TauCeti.sobolevConjugate 3 2 = 6 := by
  rw [TauCeti.sobolevConjugate_def]
  norm_num

/-- In dimension $n = 3$, `ENNReal.ofReal (TauCeti.sobolevConjugate 3 2) = 6`. -/
theorem ofReal_sobolevConjugate_three_two :
    ENNReal.ofReal (TauCeti.sobolevConjugate 3 2) = 6 := by
  rw [sobolevConjugate_three_two, ENNReal.ofReal_ofNat]

/-- Any $p^* \in \mathbb{R}_{\ge 0}^\infty$ satisfying $(p^*)^{-1} + n^{-1} = 2^{-1}$ for $n \ge 3$
equals `ENNReal.ofReal (TauCeti.sobolevConjugate n 2)`. -/
private lemma eq_ofReal_sobolevConjugate_two_of_inv_add {n : ℕ} (hn : 3 ≤ n) {pstar : ℝ≥0∞}
    (hexp : pstar⁻¹ + (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹) :
    pstar = ENNReal.ofReal (TauCeti.sobolevConjugate n 2) := by
  have hstd := sobolevConjugate_two_inv_add_finrank_inv hn
  have hfin_ne_top : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0∞)⁻¹ ≠ ⊤ := by
    rw [finrank_euclideanSpace_fin, ENNReal.inv_ne_top]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hinv : pstar⁻¹ = (ENNReal.ofReal (TauCeti.sobolevConjugate n 2))⁻¹ :=
    (ENNReal.add_left_inj hfin_ne_top).mp (hexp.trans hstd.symm)
  have hinv2 := congrArg Inv.inv hinv
  simpa only [inv_inv] using hinv2

end ExponentPlumbing

/-! ### 3. Change of Variables and Quasi-Measure-Preservation for Unit-Sphere Inversion -/

section InversionJacobian

section InversionBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma image_inversion_zero_one_compl_zero :
    EuclideanGeometry.inversion (0 : E) 1 '' ({0}ᶜ : Set E) = ({0}ᶜ : Set E) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (inversion_eq_center (c := (0 : E)) one_ne_zero).not.mpr hx
  · intro hy
    exact ⟨inversion (0 : E) 1 y, (inversion_eq_center (c := (0 : E)) one_ne_zero).not.mpr hy,
      inversion_inversion (0 : E) one_ne_zero y⟩

private lemma injOn_inversion_zero_one_compl_zero :
    InjOn (EuclideanGeometry.inversion (0 : E) 1) ({0}ᶜ : Set E) :=
  fun x _ y _ hxy ↦ by
    have := congrArg (inversion (0 : E) 1) hxy
    simpa only [inversion_inversion (0 : E) one_ne_zero] using this

private lemma hasFDerivWithinAt_inversion_zero_one {x : E} (hx : x ≠ 0) :
    HasFDerivWithinAt (EuclideanGeometry.inversion (0 : E) 1)
      (fderiv ℝ (EuclideanGeometry.inversion (0 : E) 1) x) ({0}ᶜ : Set E) x :=
  ((contDiffAt_inversion (c := (0 : E)) (R := 1) (n := (1 : ℕ∞ω)) hx).differentiableAt
    one_ne_zero).hasFDerivAt.hasFDerivWithinAt

private lemma abs_det_fderiv_inversion_zero_one [FiniteDimensional ℝ E] [Nontrivial E]
    {x : E} (hx : x ≠ 0) :
    |(fderiv ℝ (EuclideanGeometry.inversion (0 : E) 1) x).det| =
      ‖x‖ ^ (-(2 * (Module.finrank ℝ E : ℝ))) := by
  have hdet := EuclideanGeometry.det_fderiv_inversion (0 : E) x 1
  change |LinearMap.det (fderiv ℝ (inversion (0 : E) 1) x : E →ₗ[ℝ] E)| = _
  rw [hdet, abs_neg, dist_zero_right, one_div, inv_pow, abs_of_nonneg (by positivity),
    ← Real.rpow_natCast ‖x‖ (2 * Module.finrank ℝ E), ← Real.rpow_neg (norm_nonneg x),
    Nat.cast_mul, Nat.cast_ofNat]

end InversionBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Unit-sphere inversion about the origin is Borel measurable. -/
theorem measurable_inversion_zero_one :
    Measurable (EuclideanGeometry.inversion (0 : E) 1) := by
  have hfun : EuclideanGeometry.inversion (0 : E) 1 =
      fun x : E ↦ ((1 : ℝ) / dist x 0) ^ 2 • x := by
    ext x
    simp [EuclideanGeometry.inversion]
  rw [hfun]
  exact ((measurable_const.div (continuous_id.dist continuous_const).measurable).pow_const 2).smul
    measurable_id

variable [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Lebesgue integral change of variables for unit-sphere inversion**: on any nontrivial
finite-dimensional real inner product space with an additive Haar measure $\mu$,
$\int^- g(y)\,d\mu(y) = \int^- \|x\|^{-2n} g(\iota(x))\,d\mu(x)$ for every
$g : E \to \mathbb{R}_{\ge 0}^\infty$. -/
theorem lintegral_comp_inversion_zero_one (g : E → ℝ≥0∞) :
    ∫⁻ y : E, g y ∂μ =
      ∫⁻ x : E, ENNReal.ofReal (‖x‖ ^ (-(2 * (Module.finrank ℝ E : ℝ)))) *
        g (EuclideanGeometry.inversion (0 : E) 1 x) ∂μ := by
  have hmeas : MeasurableSet ({0}ᶜ : Set E) := (measurableSet_singleton (0 : E)).compl
  have hcompl : μ.restrict ({0}ᶜ : Set E) = μ :=
    Measure.restrict_eq_self_of_ae_mem (compl_mem_ae_iff.mpr (measure_singleton (0 : E)))
  calc ∫⁻ y : E, g y ∂μ
      = ∫⁻ y in ({0}ᶜ : Set E), g y ∂μ := by rw [hcompl]
    _ = ∫⁻ y in EuclideanGeometry.inversion (0 : E) 1 '' ({0}ᶜ : Set E), g y ∂μ := by
        rw [image_inversion_zero_one_compl_zero]
    _ = ∫⁻ x in ({0}ᶜ : Set E),
          ENNReal.ofReal |(fderiv ℝ (EuclideanGeometry.inversion (0 : E) 1) x).det| *
            g (EuclideanGeometry.inversion (0 : E) 1 x) ∂μ :=
        lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hmeas
          (fun _ hx ↦ hasFDerivWithinAt_inversion_zero_one hx)
          injOn_inversion_zero_one_compl_zero g
    _ = ∫⁻ x in ({0}ᶜ : Set E),
          ENNReal.ofReal (‖x‖ ^ (-(2 * (Module.finrank ℝ E : ℝ)))) *
            g (EuclideanGeometry.inversion (0 : E) 1 x) ∂μ :=
        setLIntegral_congr_fun hmeas fun x hx ↦ by
          rw [abs_det_fderiv_inversion_zero_one hx]
    _ = ∫⁻ x : E, ENNReal.ofReal (‖x‖ ^ (-(2 * (Module.finrank ℝ E : ℝ)))) *
          g (EuclideanGeometry.inversion (0 : E) 1 x) ∂μ := by rw [hcompl]

/-- **Bochner integral change of variables for unit-sphere inversion**: on any nontrivial
finite-dimensional real inner product space with an additive Haar measure $\mu$,
$\int g(y)\,d\mu(y) = \int \|x\|^{-2n} g(\iota(x))\,d\mu(x)$ for every $g : E \to \mathbb{R}$. -/
theorem integral_comp_inversion_zero_one (g : E → ℝ) :
    ∫ y : E, g y ∂μ =
      ∫ x : E, ‖x‖ ^ (-(2 * (Module.finrank ℝ E : ℝ))) *
        g (EuclideanGeometry.inversion (0 : E) 1 x) ∂μ := by
  have hmeas : MeasurableSet ({0}ᶜ : Set E) := (measurableSet_singleton (0 : E)).compl
  have hcompl : μ.restrict ({0}ᶜ : Set E) = μ :=
    Measure.restrict_eq_self_of_ae_mem (compl_mem_ae_iff.mpr (measure_singleton (0 : E)))
  calc ∫ y : E, g y ∂μ
      = ∫ y in ({0}ᶜ : Set E), g y ∂μ := by rw [hcompl]
    _ = ∫ y in EuclideanGeometry.inversion (0 : E) 1 '' ({0}ᶜ : Set E), g y ∂μ := by
        rw [image_inversion_zero_one_compl_zero]
    _ = ∫ x in ({0}ᶜ : Set E),
          |(fderiv ℝ (EuclideanGeometry.inversion (0 : E) 1) x).det| •
            g (EuclideanGeometry.inversion (0 : E) 1 x) ∂μ :=
        integral_image_eq_integral_abs_det_fderiv_smul μ hmeas
          (fun _ hx ↦ hasFDerivWithinAt_inversion_zero_one hx)
          injOn_inversion_zero_one_compl_zero g
    _ = ∫ x in ({0}ᶜ : Set E),
          ‖x‖ ^ (-(2 * (Module.finrank ℝ E : ℝ))) *
            g (EuclideanGeometry.inversion (0 : E) 1 x) ∂μ :=
        setIntegral_congr_fun hmeas fun x hx ↦ by
          rw [smul_eq_mul, abs_det_fderiv_inversion_zero_one hx]
    _ = ∫ x : E, ‖x‖ ^ (-(2 * (Module.finrank ℝ E : ℝ))) *
          g (EuclideanGeometry.inversion (0 : E) 1 x) ∂μ := by rw [hcompl]

/-- **Integrability criterion under unit-sphere inversion**: $g$ is $\mu$-integrable if and only if
$x \mapsto \|x\|^{-2n} g(\iota(x))$ is $\mu$-integrable. -/
theorem integrable_comp_inversion_zero_one_iff (g : E → ℝ) :
    Integrable g μ ↔
      Integrable (fun x : E ↦ ‖x‖ ^ (-(2 * (Module.finrank ℝ E : ℝ))) *
        g (EuclideanGeometry.inversion (0 : E) 1 x)) μ := by
  have hmeas : MeasurableSet ({0}ᶜ : Set E) := (measurableSet_singleton (0 : E)).compl
  have hcompl : μ.restrict ({0}ᶜ : Set E) = μ :=
    Measure.restrict_eq_self_of_ae_mem (compl_mem_ae_iff.mpr (measure_singleton (0 : E)))
  have hiff := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hmeas
    (fun _ hx ↦ hasFDerivWithinAt_inversion_zero_one hx)
    injOn_inversion_zero_one_compl_zero g
  rw [image_inversion_zero_one_compl_zero, IntegrableOn, IntegrableOn, hcompl] at hiff
  refine hiff.trans (integrable_congr ?_)
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with x hx
  rw [smul_eq_mul, abs_det_fderiv_inversion_zero_one hx]

/-- Unit-sphere inversion is quasi-measure-preserving for every additive Haar measure $\mu$ on a
nontrivial finite-dimensional real inner product space. -/
theorem quasiMeasurePreserving_inversion_zero_one :
    QuasiMeasurePreserving (EuclideanGeometry.inversion (0 : E) 1) μ μ := by
  refine ⟨measurable_inversion_zero_one.aemeasurable,
    Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_⟩
  rw [Measure.map_apply measurable_inversion_zero_one hs]
  have hlint : ∫⁻ x : E, ENNReal.ofReal (‖x‖ ^ (-(2 * (Module.finrank ℝ E : ℝ)))) *
      s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (EuclideanGeometry.inversion (0 : E) 1 x) ∂μ = 0 := by
    rw [← lintegral_comp_inversion_zero_one (μ := μ), lintegral_indicator hs,
      setLIntegral_one, hμs]
  have hmeas_int : Measurable fun x : E ↦
      ENNReal.ofReal (‖x‖ ^ (-(2 * (Module.finrank ℝ E : ℝ)))) *
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (EuclideanGeometry.inversion (0 : E) 1 x) :=
    ((continuous_norm.measurable.pow_const _).ennreal_ofReal).mul
      ((measurable_const.indicator hs).comp measurable_inversion_zero_one)
  have hae : ∀ᵐ x ∂μ, ENNReal.ofReal (‖x‖ ^ (-(2 * (Module.finrank ℝ E : ℝ)))) *
      s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (EuclideanGeometry.inversion (0 : E) 1 x) = 0 :=
    (lintegral_eq_zero_iff hmeas_int).mp hlint
  have hae_notMem : ∀ᵐ x ∂μ, x ∉ EuclideanGeometry.inversion (0 : E) 1 ⁻¹' s := by
    filter_upwards [hae, compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with x hx hx0
    have hpos : 0 < ENNReal.ofReal (‖x‖ ^ (-(2 * (Module.finrank ℝ E : ℝ)))) :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx0) _)
    have hind :
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (EuclideanGeometry.inversion (0 : E) 1 x) = 0 :=
      (mul_eq_zero.mp hx).resolve_left hpos.ne'
    intro hmem
    rw [Set.indicator_of_mem (Set.mem_preimage.mp hmem)] at hind
    exact one_ne_zero hind
  simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hae_notMem

/-- `InnerProductSpace.kelvinTransform` respects almost-everywhere equality with respect to any
additive Haar measure $\mu$. -/
theorem kelvinTransform_ae_eq_of_ae_eq {u v : E → ℝ} (huv : u =ᵐ[μ] v) :
    InnerProductSpace.kelvinTransform u =ᵐ[μ] InnerProductSpace.kelvinTransform v := by
  have hcomp : u ∘ EuclideanGeometry.inversion (0 : E) 1 =ᵐ[μ]
      v ∘ EuclideanGeometry.inversion (0 : E) 1 :=
    (quasiMeasurePreserving_inversion_zero_one (μ := μ)).ae_eq_comp huv
  filter_upwards [hcomp, compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with x hx hx0
  rw [kelvinTransform_of_ne_zero u hx0, kelvinTransform_of_ne_zero v hx0]
  exact congrArg _ hx

/-- `InnerProductSpace.kelvinTransform` is an almost-everywhere involution with respect to any
additive Haar measure $\mu$. -/
theorem kelvinTransform_involutive_ae (u : E → ℝ) :
    InnerProductSpace.kelvinTransform (InnerProductSpace.kelvinTransform u) =ᵐ[μ] u := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with x hx
  exact kelvinTransform_kelvinTransform_of_ne_zero u hx

/-- `InnerProductSpace.kelvinTransform` preserves `AEStronglyMeasurable` with respect to any
additive Haar measure $\mu$. -/
theorem aestronglyMeasurable_kelvinTransform {u : E → ℝ} (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (InnerProductSpace.kelvinTransform u) μ := by
  have hw : AEStronglyMeasurable (fun x : E ↦ ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ))) μ :=
    (continuous_norm.measurable.pow_const _).aestronglyMeasurable
  have hcomp : AEStronglyMeasurable (u ∘ EuclideanGeometry.inversion (0 : E) 1) μ :=
    hu.comp_quasiMeasurePreserving quasiMeasurePreserving_inversion_zero_one
  refine (hw.mul hcomp).congr ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with x hx
  rw [Pi.mul_apply, Function.comp_apply, kelvinTransform_of_ne_zero u hx, smul_eq_mul]

end InversionJacobian

/-! ### 4. Critical `L^{2*}` Isometric Involution and Duality Pairing -/

section LpIsometry

private lemma norm_rpow_neg_two_mul_kelvinTransform_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f v : E → ℝ) {y : E} (hy : y ≠ 0) :
    ‖y‖ ^ (-(2 * (Module.finrank ℝ E : ℝ))) *
        (f (EuclideanGeometry.inversion (0 : E) 1 y) *
          InnerProductSpace.kelvinTransform v (EuclideanGeometry.inversion (0 : E) 1 y)) =
      kelvinDualTransform f y * v y := by
  set n := (Module.finrank ℝ E : ℝ)
  have hι0 : inversion (0 : E) 1 y ≠ 0 := by simp [hy]
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  rw [kelvinTransform_of_ne_zero v hι0, smul_eq_mul, norm_inversion_zero_one,
    inversion_inversion (0 : E) one_ne_zero y, Real.inv_rpow hypos.le,
    ← Real.rpow_neg hypos.le, kelvinDualTransform_of_ne_zero f hy]
  have hexp : ‖y‖ ^ (-(2 * n)) * ‖y‖ ^ (-(2 - n)) = ‖y‖ ^ (-n - 2) := by
    rw [← Real.rpow_add hypos]
    congr 1
    ring
  calc ‖y‖ ^ (-(2 * n)) * (f (inversion (0 : E) 1 y) * (‖y‖ ^ (-(2 - n)) * v y))
      = (‖y‖ ^ (-(2 * n)) * ‖y‖ ^ (-(2 - n))) * f (inversion (0 : E) 1 y) * v y := by ring
    _ = ‖y‖ ^ (-n - 2) * f (inversion (0 : E) 1 y) * v y := by rw [hexp]

/-- **Formal $L^2$-duality of the Kelvin transform**: on any nontrivial finite-dimensional real
inner product space with additive Haar measure $\mu$,
$\int f(x) (\mathcal{K}[v])(x)\,d\mu(x) = \int (\mathcal{K}^*[f])(y) v(y)\,d\mu(y)$ for all
$f, v : E \to \mathbb{R}$. -/
theorem integral_mul_kelvinTransform {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] (f v : E → ℝ) :
    ∫ x : E, f x * InnerProductSpace.kelvinTransform v x ∂μ =
      ∫ y : E, kelvinDualTransform f y * v y ∂μ := by
  rw [integral_comp_inversion_zero_one (μ := μ)
    (fun x ↦ f x * InnerProductSpace.kelvinTransform v x)]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with y hy
  exact norm_rpow_neg_two_mul_kelvinTransform_eq f v hy

/-- **Integrability equivalence for the Kelvin duality pairing**: $f \cdot \mathcal{K}[v]$ is
$\mu$-integrable if and only if $\mathcal{K}^*[f] \cdot v$ is $\mu$-integrable. -/
theorem integrable_mul_kelvinTransform_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] (f v : E → ℝ) :
    Integrable (fun x : E ↦ f x * InnerProductSpace.kelvinTransform v x) μ ↔
      Integrable (fun y : E ↦ kelvinDualTransform f y * v y) μ := by
  rw [integrable_comp_inversion_zero_one_iff (μ := μ)]
  refine integrable_congr ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with y hy
  exact norm_rpow_neg_two_mul_kelvinTransform_eq f v hy

private lemma nontrivial_euclideanSpace_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)

/-- The Kelvin transform preserves the critical $L^{2^*}$ extended seminorm for every additive Haar
measure $\mu$ on `EuclideanSpace ℝ (Fin n)` ($n \ge 3$). -/
theorem eLpNorm_kelvinTransform_sobolevConjugate {n : ℕ} (hn : 3 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [μ.IsAddHaarMeasure]
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    eLpNorm (InnerProductSpace.kelvinTransform u)
        (ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) μ =
      eLpNorm u (ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) μ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_three_le hn
  by_cases hu : AEStronglyMeasurable u μ
  · have huK : AEStronglyMeasurable (InnerProductSpace.kelvinTransform u) μ :=
      aestronglyMeasurable_kelvinTransform hu
    set p := TauCeti.sobolevConjugate n 2
    have hp_pos : 0 < p := sobolevConjugate_two_pos hn
    have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
    have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop huK,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hu, ENNReal.toReal_ofReal hp_pos.le]
    congr 1
    rw [lintegral_comp_inversion_zero_one (μ := μ) (fun y ↦ ‖u y‖ₑ ^ p)]
    refine lintegral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin n)))]
      with x hx
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hwpos : 0 < ‖x‖ ^ (2 - (n : ℝ)) := Real.rpow_pos_of_pos hxpos _
    rw [kelvinTransform_of_ne_zero u hx, smul_eq_mul, finrank_euclideanSpace_fin, eNorm_mul,
      ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, Real.eNorm_of_nonneg hwpos.le,
      ENNReal.ofReal_rpow_of_pos hwpos, ← Real.rpow_mul hxpos.le,
      two_sub_mul_sobolevConjugate_two hn]
  · have huK : ¬ AEStronglyMeasurable (InnerProductSpace.kelvinTransform u) μ := fun h ↦
      hu ((aestronglyMeasurable_kelvinTransform h).congr (kelvinTransform_involutive_ae u))
    rw [eLpNorm_of_not_aestronglyMeasurable huK, eLpNorm_of_not_aestronglyMeasurable hu]

/-- The Kelvin transform preserves critical $L^{2^*}$ membership on `EuclideanSpace ℝ (Fin n)`
($n \ge 3$) for any additive Haar measure $\mu$. -/
theorem memLp_kelvinTransform_sobolevConjugate {n : ℕ} (hn : 3 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [μ.IsAddHaarMeasure]
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u (ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) μ) :
    MemLp (InnerProductSpace.kelvinTransform u)
      (ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) μ := by
  have hp_pos : 0 < ENNReal.ofReal (TauCeti.sobolevConjugate n 2) :=
    ENNReal.ofReal_pos.mpr (sobolevConjugate_two_pos hn)
  rw [memLp_iff_eLpNorm_of_pos hp_pos, eLpNorm_kelvinTransform_sobolevConjugate hn,
    ← memLp_iff_eLpNorm_of_pos hp_pos]
  exact hu

/-- Critical $L^{2^*}$ membership equivalence under the Kelvin transform on
`EuclideanSpace ℝ (Fin n)` ($n \ge 3$). -/
theorem memLp_kelvinTransform_sobolevConjugate_iff {n : ℕ} (hn : 3 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [μ.IsAddHaarMeasure]
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    MemLp (InnerProductSpace.kelvinTransform u)
        (ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) μ ↔
      MemLp u (ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) μ := by
  have hp_pos : 0 < ENNReal.ofReal (TauCeti.sobolevConjugate n 2) :=
    ENNReal.ofReal_pos.mpr (sobolevConjugate_two_pos hn)
  rw [memLp_iff_eLpNorm_of_pos hp_pos, memLp_iff_eLpNorm_of_pos hp_pos,
    eLpNorm_kelvinTransform_sobolevConjugate hn]

/-- Internal version of the $L^{2^*}$ Kelvin isometric involution for an arbitrary additive Haar
measure $\mu$ on `EuclideanSpace ℝ (Fin n)`. -/
private def kelvinLpEquivMeasure (n : ℕ) (hn : 3 ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [μ.IsAddHaarMeasure] :
    let _ := Fact.mk (one_le_ofReal_sobolevConjugate_two hn)
    Lp ℝ (ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) μ ≃ₗᵢ[ℝ]
      Lp ℝ (ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) μ :=
  let _ := Fact.mk (one_le_ofReal_sobolevConjugate_two hn)
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_three_le hn
  let toFun : Lp ℝ (ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) μ →
      Lp ℝ (ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) μ :=
    fun f ↦ (memLp_kelvinTransform_sobolevConjugate hn (Lp.memLp f)).toLp
      (InnerProductSpace.kelvinTransform f)
  have hinv : ∀ f, toFun (toFun f) = f := fun f ↦ by
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans ?_
    exact (kelvinTransform_ae_eq_of_ae_eq (MemLp.coeFn_toLp _)).trans
      (kelvinTransform_involutive_ae f)
  { toFun := toFun
    invFun := toFun
    left_inv := hinv
    right_inv := hinv
    map_add' := fun f g ↦ by
      dsimp only [toFun]
      rw [← MemLp.toLp_add]
      apply MemLp.toLp_congr
      exact (kelvinTransform_ae_eq_of_ae_eq (Lp.coeFn_add f g)).trans
        (Filter.EventuallyEq.of_eq (kelvinTransform_add (f : EuclideanSpace ℝ (Fin n) → ℝ) g))
    map_smul' := fun c f ↦ by
      dsimp only [toFun, RingHom.id_apply]
      rw [← MemLp.toLp_const_smul]
      apply MemLp.toLp_congr
      exact (kelvinTransform_ae_eq_of_ae_eq (Lp.coeFn_smul c f)).trans
        (Filter.EventuallyEq.of_eq (kelvinTransform_smul c (f : EuclideanSpace ℝ (Fin n) → ℝ)))
    norm_map' := fun f ↦ by
      change ‖toFun f‖ = ‖f‖
      dsimp only [toFun]
      rw [Lp.norm_toLp, eLpNorm_kelvinTransform_sobolevConjugate hn, Lp.norm_def] }

private lemma kelvinLpEquivMeasure_apply_ae (n : ℕ) (hn : 3 ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [μ.IsAddHaarMeasure]
    (f : Lp ℝ (ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) μ) :
    let _ := Fact.mk (one_le_ofReal_sobolevConjugate_two hn)
    (kelvinLpEquivMeasure n hn μ f : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[μ]
      InnerProductSpace.kelvinTransform (f : EuclideanSpace ℝ (Fin n) → ℝ) :=
  MemLp.coeFn_toLp (memLp_kelvinTransform_sobolevConjugate hn (Lp.memLp f))

/-- **The $L^{2^*}$-isometric Kelvin involution**: for $n \ge 3$ and $2^* = 2n / (n - 2)$, the
Kelvin transform induces a linear isometric involution on $L^{2^*}(\mathbb{R}^n)$. -/
def kelvinLpEquiv (n : ℕ) (hn : 3 ≤ n) :
    let _ := Fact.mk (one_le_ofReal_sobolevConjugate_two hn)
    Lp ℝ (ENNReal.ofReal (TauCeti.sobolevConjugate n 2))
        (volume : Measure (EuclideanSpace ℝ (Fin n))) ≃ₗᵢ[ℝ]
      Lp ℝ (ENNReal.ofReal (TauCeti.sobolevConjugate n 2))
        (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  kelvinLpEquivMeasure n hn volume

/-- Almost-everywhere evaluation of `Sobolev.kelvinLpEquiv`: it acts pointwise a.e. by
`InnerProductSpace.kelvinTransform`. -/
theorem kelvinLpEquiv_apply_ae (n : ℕ) (hn : 3 ≤ n)
    (f : Lp ℝ (ENNReal.ofReal (TauCeti.sobolevConjugate n 2))
      (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    let _ := Fact.mk (one_le_ofReal_sobolevConjugate_two hn)
    (kelvinLpEquiv n hn f : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      InnerProductSpace.kelvinTransform (f : EuclideanSpace ℝ (Fin n) → ℝ) :=
  kelvinLpEquivMeasure_apply_ae n hn volume f

/-- `Sobolev.kelvinLpEquiv` is its own inverse. -/
@[simp]
theorem kelvinLpEquiv_symm (n : ℕ) (hn : 3 ≤ n) :
    let _ := Fact.mk (one_le_ofReal_sobolevConjugate_two hn)
    (kelvinLpEquiv n hn).symm = kelvinLpEquiv n hn := by
  let _ := Fact.mk (one_le_ofReal_sobolevConjugate_two hn)
  exact LinearIsometryEquiv.ext fun _ ↦ rfl

/-- `Sobolev.kelvinLpEquiv` is an involution on $L^{2^*}(\mathbb{R}^n)$. -/
@[simp]
theorem kelvinLpEquiv_involutive (n : ℕ) (hn : 3 ≤ n)
    (f : Lp ℝ (ENNReal.ofReal (TauCeti.sobolevConjugate n 2))
      (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    let _ := Fact.mk (one_le_ofReal_sobolevConjugate_two hn)
    kelvinLpEquiv n hn (kelvinLpEquiv n hn f) = f := by
  let _ := Fact.mk (one_le_ofReal_sobolevConjugate_two hn)
  exact (kelvinLpEquiv n hn).left_inv f

end LpIsometry

/-! ### 5. Density of Punctured Test Functions in `D^{1,2}_0(ℝⁿ)` -/

section PuncturedDensity

/-- Pointwise Fréchet derivative bound for the product of a rescaled smooth bump at the origin
with a test function. -/
private lemma norm_fderiv_bump_mul_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (phi : 𝓓((⊤ : Opens E), ℝ)) {M₀ M₁ Mη ε : ℝ} (hε : 0 < ε)
    (hM₀ : ∀ x : E, ‖phi x‖ ≤ M₀) (hM₁ : ∀ x : E, ‖fderiv ℝ (phi : E → ℝ) x‖ ≤ M₁)
    (hMη : ∀ x : E, ‖fderiv ℝ ((⟨1, 2, zero_lt_one, one_lt_two⟩ : ContDiffBump (0 : E)) : E → ℝ)
      x‖ ≤ Mη)
    (x : E) :
    let b : ContDiffBump (0 : E) := ⟨ε, 2 * ε, hε, by linarith⟩
    ‖fderiv ℝ (fun y : E ↦ b y * phi y) x‖ ≤
      (closedBall (0 : E) (2 * ε)).indicator (fun _ ↦ M₀ * Mη * ε⁻¹ + M₁) x := by
  intro b
  let η : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg (phi 0)).trans (hM₀ 0)
  by_cases hx : x ∈ closedBall (0 : E) (2 * ε)
  · rw [Set.indicator_of_mem hx]
    have hbm_diff : DifferentiableAt ℝ (b : E → ℝ) x :=
      (b.contDiff (n := 1)).differentiable one_ne_zero x
    have hphi_diff : DifferentiableAt ℝ (phi : E → ℝ) x :=
      phi.contDiff.differentiable (by simp) x
    have hprod : fderiv ℝ (fun y : E ↦ b y * phi y) x =
        b x • fderiv ℝ (phi : E → ℝ) x + phi x • fderiv ℝ (b : E → ℝ) x :=
      fderiv_mul hbm_diff hphi_diff
    have hfbm : fderiv ℝ (b : E → ℝ) x = ε⁻¹ • fderiv ℝ (η : E → ℝ) (ε⁻¹ • x) := by
      have hfun : (b : E → ℝ) = fun y : E ↦ (η : E → ℝ) (ε⁻¹ • y) := funext fun y ↦ by
        simp only [ContDiffBump.apply, b, η, sub_zero, inv_one, one_smul]
        congr 1
        field_simp [hε.ne']
      rw [hfun, fderiv_comp_smul]
    rw [hprod, hfbm]
    calc ‖b x • fderiv ℝ (phi : E → ℝ) x +
            phi x • (ε⁻¹ • fderiv ℝ (η : E → ℝ) (ε⁻¹ • x))‖
        ≤ ‖b x • fderiv ℝ (phi : E → ℝ) x‖ +
            ‖phi x • (ε⁻¹ • fderiv ℝ (η : E → ℝ) (ε⁻¹ • x))‖ := norm_add_le _ _
      _ = |b x| * ‖fderiv ℝ (phi : E → ℝ) x‖ +
            |phi x| * (|ε⁻¹| * ‖fderiv ℝ (η : E → ℝ) (ε⁻¹ • x)‖) := by
          simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * M₁ + M₀ * (ε⁻¹ * Mη) := by
          have h1 : |b x| * ‖fderiv ℝ (phi : E → ℝ) x‖ ≤ 1 * M₁ := by
            rw [abs_of_nonneg b.nonneg]
            exact mul_le_mul b.le_one (hM₁ x) (norm_nonneg _) zero_le_one
          have h2 : |phi x| * (|ε⁻¹| * ‖fderiv ℝ (η : E → ℝ) (ε⁻¹ • x)‖) ≤
              M₀ * (ε⁻¹ * Mη) := by
            rw [abs_of_pos (inv_pos.mpr hε)]
            exact mul_le_mul (hM₀ x)
              (mul_le_mul_of_nonneg_left (hMη _) (inv_nonneg.mpr hε.le))
              (by positivity) hM₀_nn
          linarith
      _ = M₀ * Mη * ε⁻¹ + M₁ := by ring
  · rw [Set.indicator_of_notMem hx]
    have hopen : IsOpen (closedBall (0 : E) (2 * ε))ᶜ := isClosed_closedBall.isOpen_compl
    have hev : (fun y : E ↦ b y * phi y) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      have hy0 : b y = 0 := b.zero_of_le_dist (by
        have : ¬ dist y 0 ≤ 2 * ε := by simpa [mem_closedBall] using hy
        linarith)
      rw [hy0, zero_mul]
    rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]

/-- For a test function $\varphi \in C_c^\infty(E)$ on a finite-dimensional real inner product
space with $\dim_{\mathbb{R}} E \ge 3$ and additive Haar measure $\mu$, cutting off near the origin
with a rescaled smooth bump yields punctured test functions converging to $\varphi$ in
$D^{1,2}_0(E)$. -/
private lemma mem_closure_punctured_ofTestFunctionₗ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] (hdim : 3 ≤ Module.finrank ℝ E)
    (phi : 𝓓((⊤ : Opens E), ℝ)) :
    TauCeti.D1p0.ofTestFunctionₗ μ ⊤ 2 phi ∈
      closure {u : TauCeti.D1p0 μ ⊤ 2 |
        ∃ psi : 𝓓((⊤ : Opens E), ℝ),
          (0 : E) ∉ tsupport (psi : E → ℝ) ∧ u = TauCeti.D1p0.ofTestFunctionₗ μ ⊤ 2 psi} := by
  let η : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  obtain ⟨M₀, hM₀⟩ := phi.continuous.bounded_above_of_compact_support phi.hasCompactSupport
  obtain ⟨M₁, hM₁⟩ :=
    ((phi.contDiff.of_le (by simp)).continuous_fderiv
      one_ne_zero).bounded_above_of_compact_support (phi.hasCompactSupport.fderiv ℝ)
  obtain ⟨Mη, hMη⟩ :=
    ((η.contDiff (n := (1 : ℕ∞))).continuous_fderiv
      one_ne_zero).bounded_above_of_compact_support (η.hasCompactSupport.fderiv ℝ)
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg (phi 0)).trans (hM₀ 0)
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg (fderiv ℝ (phi : E → ℝ) 0)).trans (hM₁ 0)
  have hMη_nn : 0 ≤ Mη := (norm_nonneg (fderiv ℝ (η : E → ℝ) 0)).trans (hMη 0)
  let ε : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
  have hε_pos : ∀ m : ℕ, 0 < ε m := fun m ↦ by positivity
  let b : ℕ → ContDiffBump (0 : E) := fun m ↦ ⟨ε m, 2 * ε m, hε_pos m, by linarith [hε_pos m]⟩
  let chi : ℕ → 𝓓((⊤ : Opens E), ℝ) := fun m ↦
    ⟨fun x ↦ (b m) x * phi x, (b m).contDiff.mul phi.contDiff,
      (b m).hasCompactSupport.mul_right, subset_univ _⟩
  let psi : ℕ → 𝓓((⊤ : Opens E), ℝ) := fun m ↦ phi - chi m
  have hpsi_mem : ∀ m : ℕ, (0 : E) ∉ tsupport (psi m : E → ℝ) := fun m ↦ by
    rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [ball_mem_nhds (0 : E) (hε_pos m)] with x hx
    have hbx : (b m) x = 1 := (b m).one_of_mem_closedBall (ball_subset_closedBall hx)
    change phi x - (b m) x * phi x = 0
    rw [hbx, one_mul, sub_self]
  set V := μ.real (ball (0 : E) 1)
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  have hnorm_sq_le : ∀ m : ℕ,
      ‖TauCeti.D1p0.ofTestFunctionₗ μ ⊤ 2 (chi m)‖ ^ 2 ≤
        (M₀ * Mη + M₁ * ε m) ^ 2 * 2 ^ Module.finrank ℝ E * V *
          (ε m) ^ (Module.finrank ℝ E - 2) := fun m ↦ by
    set C := M₀ * Mη * (ε m)⁻¹ + M₁
    have hC_nn : 0 ≤ C := by positivity
    have hball_meas : MeasurableSet (closedBall (0 : E) (2 * ε m)) := measurableSet_closedBall
    have hball_lt_top : μ (closedBall (0 : E) (2 * ε m)) < ⊤ := measure_closedBall_lt_top
    have hel : eLpNorm (fderiv ℝ (chi m : E → ℝ)) 2 μ ≤
        ENNReal.ofReal C * μ (closedBall (0 : E) (2 * ε m)) ^ (1 / (2 : ℝ)) := by
      have hmeas_df : AEStronglyMeasurable (fderiv ℝ (chi m : E → ℝ)) μ :=
        (((chi m).contDiff.of_le (by simp)).continuous_fderiv one_ne_zero).aestronglyMeasurable
      calc eLpNorm (fderiv ℝ (chi m : E → ℝ)) 2 μ
          ≤ eLpNorm ((closedBall (0 : E) (2 * ε m)).indicator (fun _ ↦ C)) 2 μ := by
            refine eLpNorm_mono hmeas_df fun x ↦ ?_
            rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ hC_nn) x)]
            exact norm_fderiv_bump_mul_le phi (hε_pos m) hM₀ hM₁ hMη x
        _ = ‖C‖ₑ * μ (closedBall (0 : E) (2 * ε m)) ^ (1 / (2 : ℝ≥0∞).toReal) :=
            eLpNorm_indicator_const hball_meas.nullMeasurableSet (by norm_num) (by norm_num)
        _ = ENNReal.ofReal C * μ (closedBall (0 : E) (2 * ε m)) ^ (1 / (2 : ℝ)) := by
            rw [Real.eNorm_of_nonneg hC_nn, ENNReal.toReal_ofNat]
    have hvol : μ (closedBall (0 : E) (2 * ε m)) =
        ENNReal.ofReal ((2 * ε m) ^ Module.finrank ℝ E) * μ (ball (0 : E) 1) :=
      Measure.addHaar_closedBall μ 0 (by positivity)
    have htoReal : ‖TauCeti.D1p0.ofTestFunctionₗ μ ⊤ 2 (chi m)‖ ≤
        C * ((2 * ε m) ^ Module.finrank ℝ E * V) ^ (1 / (2 : ℝ)) := by
      rw [TauCeti.D1p0.norm_ofTestFunctionₗ]
      have hfin : ENNReal.ofReal C * μ (closedBall (0 : E) (2 * ε m)) ^ (1 / (2 : ℝ)) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_lt_top_of_nonneg (by positivity)
          hball_lt_top.ne).ne
      refine (ENNReal.toReal_mono hfin hel).trans_eq ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_nn, ← ENNReal.toReal_rpow, hvol,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← measureReal_def]
    have hsq : ‖TauCeti.D1p0.ofTestFunctionₗ μ ⊤ 2 (chi m)‖ ^ 2 ≤
        (C * ((2 * ε m) ^ Module.finrank ℝ E * V) ^ (1 / (2 : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htoReal 2
    have hrpow_sq : (((2 * ε m) ^ Module.finrank ℝ E * V) ^ (1 / (2 : ℝ))) ^ 2 =
        (2 * ε m) ^ Module.finrank ℝ E * V := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [mul_pow, hrpow_sq] at hsq
    refine hsq.trans_eq ?_
    have hpow_eps : (ε m) ^ Module.finrank ℝ E =
        (ε m) ^ (Module.finrank ℝ E - 2) * (ε m) ^ 2 := by
      conv_lhs => rw [(Nat.sub_add_cancel (by omega : 2 ≤ Module.finrank ℝ E)).symm]
      rw [pow_add]
    have hcancel : C * ε m = M₀ * Mη + M₁ * ε m := by
      dsimp only [C]
      field_simp [(hε_pos m).ne']
    rw [mul_pow, hpow_eps]
    calc C ^ 2 * (2 ^ Module.finrank ℝ E * ((ε m) ^ (Module.finrank ℝ E - 2) * (ε m) ^ 2) * V)
        = (C * ε m) ^ 2 * 2 ^ Module.finrank ℝ E * V * (ε m) ^ (Module.finrank ℝ E - 2) := by
          ring
      _ = (M₀ * Mη + M₁ * ε m) ^ 2 * 2 ^ Module.finrank ℝ E * V *
            (ε m) ^ (Module.finrank ℝ E - 2) := by rw [hcancel]
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, ← one_div] using tendsto_one_div_add_atTop_nhds_zero_nat
  have hbound_lim : Tendsto
      (fun m : ℕ ↦ (M₀ * Mη + M₁ * ε m) ^ 2 * 2 ^ Module.finrank ℝ E * V *
        (ε m) ^ (Module.finrank ℝ E - 2)) atTop (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ ↦
        (M₀ * Mη + M₁ * t) ^ 2 * 2 ^ Module.finrank ℝ E * V * t ^ (Module.finrank ℝ E - 2)) := by
      fun_prop
    have h0 : (M₀ * Mη + M₁ * 0) ^ 2 * 2 ^ Module.finrank ℝ E * V *
        (0 : ℝ) ^ (Module.finrank ℝ E - 2) = 0 := by
      rw [zero_pow (by omega : Module.finrank ℝ E - 2 ≠ 0), mul_zero]
    simpa only [Function.comp_def, h0] using (hcont.tendsto 0).comp hε_lim
  have hnorm_lim : Tendsto
      (fun m : ℕ ↦ ‖TauCeti.D1p0.ofTestFunctionₗ μ ⊤ 2 (chi m)‖) atTop (𝓝 0) := by
    have hsq_lim := squeeze_zero (fun m ↦ sq_nonneg _) hnorm_sq_le hbound_lim
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  have htendsto : Tendsto (fun m : ℕ ↦ TauCeti.D1p0.ofTestFunctionₗ μ ⊤ 2 (psi m))
      atTop (𝓝 (TauCeti.D1p0.ofTestFunctionₗ μ ⊤ 2 phi)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine hnorm_lim.congr fun m ↦ ?_
    have hsub : TauCeti.D1p0.ofTestFunctionₗ μ ⊤ 2 (psi m) -
        TauCeti.D1p0.ofTestFunctionₗ μ ⊤ 2 phi =
        -TauCeti.D1p0.ofTestFunctionₗ μ ⊤ 2 (chi m) := by
      rw [← map_sub, ← map_neg]
      congr 1
      simp [psi]
    rw [hsub, norm_neg]
  exact mem_closure_of_tendsto htendsto
    (Eventually.of_forall fun m ↦ ⟨psi m, hpsi_mem m, rfl⟩)

/-- **Density of test functions supported away from the origin**: in dimension $n \ge 3$, the image
of $C_c^\infty(\mathbb{R}^n \setminus \{0\})$ is dense in $D^{1,2}_0(\mathbb{R}^n)$. -/
theorem dense_punctured_testFunctions (n : ℕ) (hn : 3 ≤ n) :
    Dense {u : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 |
      ∃ phi : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
        (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport (phi : EuclideanSpace ℝ (Fin n) → ℝ) ∧
        u = TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 phi} := by
  let S : Set (TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2) :=
    {u | ∃ phi : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
      (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport (phi : EuclideanSpace ℝ (Fin n) → ℝ) ∧
      u = TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 phi}
  have hsub : range (TauCeti.D1p0.ofTestFunctionₗ
      (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2) ⊆ closure S := by
    rintro _ ⟨phi, rfl⟩
    exact mem_closure_punctured_ofTestFunctionₗ (by rw [finrank_euclideanSpace_fin]; exact hn) phi
  have hdense := (TauCeti.D1p0.denseRange_ofTestFunctionₗ
    (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (Omega := ⊤) (p := 2)).closure_eq
  rw [dense_iff_closure_eq]
  exact eq_univ_of_univ_subset (hdense ▸ closure_minimal hsub isClosed_closure)

end PuncturedDensity

/-! ### 6. Punctured Test-Function Kelvin Involution and `D^{1,2}_0` Isometry -/

section D1p0Isometry

section PuncturedTestFunction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma kelvinTransform_eventually_zero_nhds_zero {phi : 𝓓((⊤ : Opens E), ℝ)} :
    InnerProductSpace.kelvinTransform (phi : E → ℝ) =ᶠ[𝓝 (0 : E)] 0 := by
  obtain ⟨R, hR⟩ := phi.hasCompactSupport.isBounded.subset_closedBall (0 : E)
  let R' : ℝ := max R 1
  have hR'_pos : 0 < R' := by positivity
  have hsub : tsupport (phi : E → ℝ) ⊆ closedBall (0 : E) R' :=
    hR.trans (closedBall_subset_closedBall (le_max_left R 1))
  filter_upwards [ball_mem_nhds (0 : E) (inv_pos.mpr hR'_pos)] with x hx
  by_cases hx0 : x = 0
  · subst hx0; simp
  · have hnorm_x : ‖x‖ < R'⁻¹ := by simpa [mem_ball, dist_zero_right] using hx
    have hnorm_ι : R' < ‖inversion (0 : E) 1 x‖ :=
      (inv_lt_norm_inversion_iff (inv_pos.mpr hR'_pos) hx0).mpr hnorm_x |> fun h ↦ by
        simpa only [inv_inv] using h
    have hnot : inversion (0 : E) 1 x ∉ tsupport (phi : E → ℝ) := fun hmem ↦ by
      have hle : ‖inversion (0 : E) 1 x‖ ≤ R' := by
        simpa [mem_closedBall, dist_zero_right] using hsub hmem
      linarith
    rw [kelvinTransform_of_ne_zero _ hx0, image_eq_zero_of_notMem_tsupport hnot, smul_zero]
    rfl

private lemma contDiff_kelvinTransform_of_testFunction (phi : 𝓓((⊤ : Opens E), ℝ)) :
    ContDiff ℝ (⊤ : ℕ∞) (InnerProductSpace.kelvinTransform (phi : E → ℝ)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      kelvinTransform_eventually_zero_nhds_zero
  · exact InnerProductSpace.ContDiffAt.kelvinTransform hx (phi.contDiff.contDiffAt)

variable [FiniteDimensional ℝ E]

private lemma hasCompactSupport_kelvinTransform_of_notMem_tsupport
    {phi : 𝓓((⊤ : Opens E), ℝ)} (h0 : (0 : E) ∉ tsupport (phi : E → ℝ)) :
    HasCompactSupport (InnerProductSpace.kelvinTransform (phi : E → ℝ)) := by
  have hopen : IsOpen (tsupport (phi : E → ℝ))ᶜ := (isClosed_tsupport _).isOpen_compl
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen 0 h0
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) r⁻¹) ?_
  intro x hx
  rw [mem_closedBall_zero_iff]
  by_contra hlt
  push Not at hlt
  have hx0 : x ≠ 0 := norm_pos_iff.mp ((inv_pos.mpr hr_pos).trans hlt)
  have hι_ball : inversion (0 : E) 1 x ∈ ball (0 : E) r := by
    rw [mem_ball_zero_iff]
    exact (norm_inversion_lt_inv_iff (inv_pos.mpr hr_pos) hx0).mpr hlt |> fun h ↦ by
      simpa only [inv_inv] using h
  have hphi0 : (phi : E → ℝ) (inversion (0 : E) 1 x) = 0 :=
    image_eq_zero_of_notMem_tsupport (hr_sub hι_ball)
  exact hx (by rw [kelvinTransform_of_ne_zero _ hx0, hphi0, smul_zero])

/-- The Kelvin transform of a test function $\varphi \in C_c^\infty(E)$ supported away from the
origin is again a test function in $C_c^\infty(E)$. -/
def kelvinTestFunction (phi : 𝓓((⊤ : Opens E), ℝ))
    (h0 : (0 : E) ∉ tsupport (phi : E → ℝ)) : 𝓓((⊤ : Opens E), ℝ) where
  toFun := InnerProductSpace.kelvinTransform (phi : E → ℝ)
  contDiff' := contDiff_kelvinTransform_of_testFunction phi
  hasCompactSupport' := hasCompactSupport_kelvinTransform_of_notMem_tsupport h0
  tsupport_subset' := subset_univ _

/-- Coercion of `Sobolev.kelvinTestFunction` to a function equals
`InnerProductSpace.kelvinTransform`. -/
@[simp, grind =]
theorem coe_kelvinTestFunction (phi : 𝓓((⊤ : Opens E), ℝ))
    (h0 : (0 : E) ∉ tsupport (phi : E → ℝ)) :
    (kelvinTestFunction phi h0 : E → ℝ) = InnerProductSpace.kelvinTransform (phi : E → ℝ) := by
  rw [kelvinTestFunction]
  rfl

/-- The Kelvin transform of a punctured test function is again supported away from the origin. -/
theorem zero_notMem_tsupport_kelvinTestFunction (phi : 𝓓((⊤ : Opens E), ℝ))
    (h0 : (0 : E) ∉ tsupport (phi : E → ℝ)) :
    (0 : E) ∉ tsupport (kelvinTestFunction phi h0 : E → ℝ) :=
  notMem_tsupport_iff_eventuallyEq.mpr kelvinTransform_eventually_zero_nhds_zero

/-- Applying `Sobolev.kelvinTestFunction` twice recovers the original punctured test function. -/
@[simp, grind =]
theorem kelvinTestFunction_involutive (phi : 𝓓((⊤ : Opens E), ℝ))
    (h0 : (0 : E) ∉ tsupport (phi : E → ℝ)) :
    kelvinTestFunction (kelvinTestFunction phi h0)
        (zero_notMem_tsupport_kelvinTestFunction phi h0) = phi := by
  ext x
  change InnerProductSpace.kelvinTransform
      (InnerProductSpace.kelvinTransform (phi : E → ℝ)) x = phi x
  by_cases hx : x = 0
  · subst hx
    rw [kelvinTransform_zero, image_eq_zero_of_notMem_tsupport h0]
  · exact kelvinTransform_kelvinTransform_of_ne_zero _ hx

/-- **Dirichlet energy invariance on punctured test functions**: for every nontrivial
finite-dimensional real inner product space $E$ with additive Haar measure $\mu$ and every
$\varphi \in C_c^\infty(E \setminus \{0\})$, $\|\nabla(\mathcal{K}\varphi)\|_{L^2(\mu)} =
\|\nabla\varphi\|_{L^2(\mu)}$. -/
theorem norm_ofTestFunctionₗ_kelvinTestFunction [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    (phi : 𝓓((⊤ : Opens E), ℝ)) (h0 : (0 : E) ∉ tsupport (phi : E → ℝ)) :
    ‖TauCeti.D1p0.ofTestFunctionₗ μ ⊤ 2 (kelvinTestFunction phi h0)‖ =
      ‖TauCeti.D1p0.ofTestFunctionₗ μ ⊤ 2 phi‖ := by
  let psi := kelvinTestFunction phi h0
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    TauCeti.D1p0.inner_ofTestFunctionₗ, TauCeti.D1p0.inner_ofTestFunctionₗ,
    TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian
      (fun _ _ ↦ (psi.contDiff.of_le (by simp)).contDiffAt)
      (psi.contDiff.of_le (by simp)) psi.hasCompactSupport,
    TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian
      (fun _ _ ↦ (phi.contDiff.of_le (by simp)).contDiffAt)
      (phi.contDiff.of_le (by simp)) phi.hasCompactSupport]
  congr 1
  rw [integral_comp_inversion_zero_one (μ := μ) (fun y ↦ (phi : E → ℝ) y * Δ (phi : E → ℝ) y)]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with x hx
  set n := (Module.finrank ℝ E : ℝ)
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hlap : Δ (psi : E → ℝ) x =
      ‖x‖ ^ (-(n + 2)) * Δ (phi : E → ℝ) (inversion (0 : E) 1 x) := by
    simpa only [psi, coe_kelvinTestFunction, smul_eq_mul] using
      InnerProductSpace.ContDiffAt.laplacian_kelvinTransform hx
        ((phi.contDiff.of_le (by simp)).contDiffAt)
  have hval : (psi : E → ℝ) x = ‖x‖ ^ (2 - n) * (phi : E → ℝ) (inversion (0 : E) 1 x) := by
    rw [coe_kelvinTestFunction, kelvinTransform_of_ne_zero _ hx, smul_eq_mul]
  rw [hval, hlap]
  have hexp : ‖x‖ ^ (2 - n) * ‖x‖ ^ (-(n + 2)) = ‖x‖ ^ (-(2 * n)) := by
    rw [← Real.rpow_add hxpos]
    congr 1
    ring
  calc ‖x‖ ^ (2 - n) * (phi : E → ℝ) (inversion (0 : E) 1 x) *
        (‖x‖ ^ (-(n + 2)) * Δ (phi : E → ℝ) (inversion (0 : E) 1 x))
      = (‖x‖ ^ (2 - n) * ‖x‖ ^ (-(n + 2))) *
          ((phi : E → ℝ) (inversion (0 : E) 1 x) * Δ (phi : E → ℝ) (inversion (0 : E) 1 x)) := by
        ring
    _ = ‖x‖ ^ (-(2 * n)) *
          ((phi : E → ℝ) (inversion (0 : E) 1 x) * Δ (phi : E → ℝ) (inversion (0 : E) 1 x)) := by
        rw [hexp]

end PuncturedTestFunction

/-- The real vector subspace of test functions supported away from the origin. -/
private def puncturedTestSubmodule (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Submodule ℝ 𝓓((⊤ : Opens E), ℝ) where
  carrier := {phi | (0 : E) ∉ tsupport (phi : E → ℝ)}
  zero_mem' := by simp
  add_mem' {phi psi} hphi hpsi hmem := by
    have hsub : tsupport ((phi + psi : 𝓓((⊤ : Opens E), ℝ)) : E → ℝ) ⊆
        tsupport (phi : E → ℝ) ∪ tsupport (psi : E → ℝ) := tsupport_add _ _
    rcases hsub hmem with h | h
    · exact hphi h
    · exact hpsi h
  smul_mem' c {phi} hphi hmem :=
    hphi (tsupport_smul_subset_right (fun _ : E ↦ c) (phi : E → ℝ) hmem)

/-- The Kelvin transform as a linear involution on the subspace of punctured test functions. -/
private def kelvinPuncturedEquiv (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    puncturedTestSubmodule E ≃ₗ[ℝ] puncturedTestSubmodule E where
  toFun phi := ⟨kelvinTestFunction phi.val phi.property,
    zero_notMem_tsupport_kelvinTestFunction phi.val phi.property⟩
  invFun phi := ⟨kelvinTestFunction phi.val phi.property,
    zero_notMem_tsupport_kelvinTestFunction phi.val phi.property⟩
  left_inv phi := Subtype.ext (kelvinTestFunction_involutive phi.val phi.property)
  right_inv phi := Subtype.ext (kelvinTestFunction_involutive phi.val phi.property)
  map_add' phi psi := Subtype.ext <| TestFunction.ext fun x ↦ by
    change InnerProductSpace.kelvinTransform ((phi.val : E → ℝ) + (psi.val : E → ℝ)) x =
      InnerProductSpace.kelvinTransform (phi.val : E → ℝ) x +
        InnerProductSpace.kelvinTransform (psi.val : E → ℝ) x
    rw [kelvinTransform_add, Pi.add_apply]
  map_smul' c phi := Subtype.ext <| TestFunction.ext fun x ↦ by
    change InnerProductSpace.kelvinTransform (c • (phi.val : E → ℝ)) x =
      c * InnerProductSpace.kelvinTransform (phi.val : E → ℝ) x
    rw [kelvinTransform_smul, Pi.smul_apply, smul_eq_mul]

private def puncturedOfTestFunctionₗ (n : ℕ) :
    puncturedTestSubmodule (EuclideanSpace ℝ (Fin n)) →ₗ[ℝ]
      TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 :=
  (TauCeti.D1p0.ofTestFunctionₗ (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2).domRestrict
    (puncturedTestSubmodule (EuclideanSpace ℝ (Fin n)))

private lemma denseRange_puncturedOfTestFunctionₗ (n : ℕ) (hn : 3 ≤ n) :
    DenseRange (puncturedOfTestFunctionₗ n) := by
  have hrange : range (puncturedOfTestFunctionₗ n) =
      {u : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 |
        ∃ phi : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
          (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport (phi : EuclideanSpace ℝ (Fin n) → ℝ) ∧
          u = TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 phi} := by
    ext u
    simp only [mem_range, mem_ofPred_eq, puncturedOfTestFunctionₗ, LinearMap.domRestrict_apply]
    constructor
    · rintro ⟨⟨phi, h0⟩, rfl⟩
      exact ⟨phi, h0, rfl⟩
    · rintro ⟨phi, h0, rfl⟩
      exact ⟨⟨phi, h0⟩, rfl⟩
  rw [DenseRange, hrange]
  exact dense_punctured_testFunctions n hn

private lemma norm_puncturedOfTestFunctionₗ_kelvinPuncturedEquiv (n : ℕ) (hn : 3 ≤ n)
    (phi : puncturedTestSubmodule (EuclideanSpace ℝ (Fin n))) :
    ‖puncturedOfTestFunctionₗ n (kelvinPuncturedEquiv (EuclideanSpace ℝ (Fin n)) phi)‖ =
      ‖puncturedOfTestFunctionₗ n phi‖ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_three_le hn
  exact norm_ofTestFunctionₗ_kelvinTestFunction phi.val phi.property

/-- **The homogeneous Sobolev Kelvin involution on $D^{1,2}_0(\mathbb{R}^n)$**: for $n \ge 3$,
the unique linear isometric involution of $D^{1,2}_0(\mathbb{R}^n)$ extending
$\varphi \mapsto \mathcal{K}\varphi$ on $C_c^\infty(\mathbb{R}^n \setminus \{0\})$. -/
def kelvinD1p0Equiv (n : ℕ) (hn : 3 ≤ n) :
    TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 ≃ₗᵢ[ℝ]
      TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 :=
  (kelvinPuncturedEquiv (EuclideanSpace ℝ (Fin n))).extendOfIsometry
    (puncturedOfTestFunctionₗ n) (puncturedOfTestFunctionₗ n)
    (denseRange_puncturedOfTestFunctionₗ n hn)
    (denseRange_puncturedOfTestFunctionₗ n hn)
    (norm_puncturedOfTestFunctionₗ_kelvinPuncturedEquiv n hn)

/-- On every test function $\varphi \in C_c^\infty(\mathbb{R}^n \setminus \{0\})$,
`Sobolev.kelvinD1p0Equiv` sends the class of $\varphi$ to the class of
`Sobolev.kelvinTestFunction`. -/
theorem kelvinD1p0Equiv_ofTestFunctionₗ (n : ℕ) (hn : 3 ≤ n)
    (phi : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ))
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport (phi : EuclideanSpace ℝ (Fin n) → ℝ)) :
    kelvinD1p0Equiv n hn (TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 phi) =
      TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 (kelvinTestFunction phi h0) :=
  LinearEquiv.extendOfIsometry_eq (kelvinPuncturedEquiv (EuclideanSpace ℝ (Fin n)))
    (puncturedOfTestFunctionₗ n) (puncturedOfTestFunctionₗ n)
    (denseRange_puncturedOfTestFunctionₗ n hn)
    (denseRange_puncturedOfTestFunctionₗ n hn)
    (norm_puncturedOfTestFunctionₗ_kelvinPuncturedEquiv n hn) ⟨phi, h0⟩

/-- **Uniqueness of `Sobolev.kelvinD1p0Equiv`**: any continuous linear endomorphism of
$D^{1,2}_0(\mathbb{R}^n)$ ($n \ge 3$) agreeing with $\varphi \mapsto \mathcal{K}\varphi$ on
$C_c^\infty(\mathbb{R}^n \setminus \{0\})$ equals `Sobolev.kelvinD1p0Equiv`. -/
theorem kelvinD1p0Equiv_unique (n : ℕ) (hn : 3 ≤ n)
    (T : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 →L[ℝ]
      TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2)
    (hT : ∀ (phi : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ))
      (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport (phi : EuclideanSpace ℝ (Fin n) → ℝ)),
      T (TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 phi) =
        TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 (kelvinTestFunction phi h0)) :
    T = (kelvinD1p0Equiv n hn).toLinearIsometry.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  refine (denseRange_puncturedOfTestFunctionₗ n hn).induction_on u
    (isClosed_eq T.continuous (kelvinD1p0Equiv n hn).continuous) fun ⟨phi, h0⟩ ↦ ?_
  have h0' : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport (phi : EuclideanSpace ℝ (Fin n) → ℝ) := h0
  change T (TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 phi) =
    kelvinD1p0Equiv n hn (TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 phi)
  rw [hT phi h0', kelvinD1p0Equiv_ofTestFunctionₗ n hn phi h0']

/-- `Sobolev.kelvinD1p0Equiv` is its own inverse. -/
@[simp, grind =]
theorem kelvinD1p0Equiv_symm (n : ℕ) (hn : 3 ≤ n) :
    (kelvinD1p0Equiv n hn).symm = kelvinD1p0Equiv n hn :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

/-- `Sobolev.kelvinD1p0Equiv` is an involution on $D^{1,2}_0(\mathbb{R}^n)$. -/
@[grind =]
theorem kelvinD1p0Equiv_involutive (n : ℕ) (hn : 3 ≤ n)
    (u : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2) :
    kelvinD1p0Equiv n hn (kelvinD1p0Equiv n hn u) = u := by
  conv_lhs => rw [← kelvinD1p0Equiv_symm n hn]
  exact (kelvinD1p0Equiv n hn).symm_apply_apply u

/-- `Sobolev.kelvinD1p0Equiv` preserves the Dirichlet inner product on $D^{1,2}_0(\mathbb{R}^n)$. -/
theorem inner_kelvinD1p0Equiv_kelvinD1p0Equiv (n : ℕ) (hn : 3 ≤ n)
    (u v : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2) :
    ⟪kelvinD1p0Equiv n hn u, kelvinD1p0Equiv n hn v⟫_ℝ = ⟪u, v⟫_ℝ :=
  (kelvinD1p0Equiv n hn).inner_map_map u v

/-- Self-adjointness of `Sobolev.kelvinD1p0Equiv` (left-to-right form). -/
theorem inner_kelvinD1p0Equiv_left (n : ℕ) (hn : 3 ≤ n)
    (u v : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2) :
    ⟪kelvinD1p0Equiv n hn u, v⟫_ℝ = ⟪u, kelvinD1p0Equiv n hn v⟫_ℝ := by
  rw [← (kelvinD1p0Equiv n hn).inner_map_map u (kelvinD1p0Equiv n hn v),
    kelvinD1p0Equiv_involutive n hn v]

/-- Self-adjointness of `Sobolev.kelvinD1p0Equiv` (right-to-left form). -/
theorem inner_kelvinD1p0Equiv_right (n : ℕ) (hn : 3 ≤ n)
    (u v : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2) :
    ⟪u, kelvinD1p0Equiv n hn v⟫_ℝ = ⟪kelvinD1p0Equiv n hn u, v⟫_ℝ :=
  (inner_kelvinD1p0Equiv_left n hn u v).symm

/-- **Sobolev embedding intertwining**: for every $u \in D^{1,2}_0(\mathbb{R}^n)$ ($n \ge 3$) and
the critical Sobolev embedding $D^{1,2}_0(\mathbb{R}^n) \hookrightarrow L^{2^*}(\mathbb{R}^n)$,
the embedded function of `kelvinD1p0Equiv n hn u` agrees Lebesgue-almost everywhere with
`InnerProductSpace.kelvinTransform` of the embedded function of $u$. -/
theorem sobolevEmbeddingL_kelvinD1p0Equiv_ae (n : ℕ) (hn : 3 ≤ n)
    {pstar : ℝ≥0∞}
    (hexp : pstar⁻¹ + (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹)
    (u : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2) :
    let _ := Fact.mk (TauCeti.one_le_of_inv_add_eq_inv hexp)
    (TauCeti.D1p0.sobolevEmbeddingL hexp (kelvinD1p0Equiv n hn u) :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      InnerProductSpace.kelvinTransform
        (TauCeti.D1p0.sobolevEmbeddingL hexp u : EuclideanSpace ℝ (Fin n) → ℝ) := by
  have hp_eq : pstar = ENNReal.ofReal (TauCeti.sobolevConjugate n 2) :=
    eq_ofReal_sobolevConjugate_two_of_inv_add hn hexp
  subst hp_eq
  let _ := Fact.mk (TauCeti.one_le_of_inv_add_eq_inv hexp)
  have hμ : (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (⊤ : Opens (EuclideanSpace ℝ (Fin n))) = volume := by
    simp
  have hhaar : ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (⊤ : Opens (EuclideanSpace ℝ (Fin n)))).IsAddHaarMeasure := by
    rw [hμ]; infer_instance
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_three_le hn
  have hpstar_ne_top : ENNReal.ofReal (TauCeti.sobolevConjugate n 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  let K_lp := kelvinLpEquivMeasure n hn
    ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (⊤ : Opens (EuclideanSpace ℝ (Fin n))))
  have heq_lp : TauCeti.D1p0.sobolevEmbeddingL hexp (kelvinD1p0Equiv n hn u) =
      K_lp (TauCeti.D1p0.sobolevEmbeddingL hexp u) := by
    refine (denseRange_puncturedOfTestFunctionₗ n hn).induction_on u
      (isClosed_eq
        ((TauCeti.D1p0.sobolevEmbeddingL hexp).continuous.comp (kelvinD1p0Equiv n hn).continuous)
        (K_lp.continuous.comp (TauCeti.D1p0.sobolevEmbeddingL hexp).continuous))
      fun ⟨phi, h0⟩ ↦ ?_
    have h0' : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport (phi : EuclideanSpace ℝ (Fin n) → ℝ) := h0
    change TauCeti.D1p0.sobolevEmbeddingL hexp
        (kelvinD1p0Equiv n hn (TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 phi)) =
      K_lp (TauCeti.D1p0.sobolevEmbeddingL hexp (TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 phi))
    rw [kelvinD1p0Equiv_ofTestFunctionₗ n hn phi h0',
      TauCeti.D1p0.sobolevEmbeddingL_ofTestFunctionₗ hpstar_ne_top hexp,
      TauCeti.D1p0.sobolevEmbeddingL_ofTestFunctionₗ hpstar_ne_top hexp]
    apply Lp.ext
    filter_upwards
      [TauCeti.testFunctionLp_apply_ae
        (mu := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) (kelvinTestFunction phi h0'),
      kelvinLpEquivMeasure_apply_ae n hn _
        (TauCeti.testFunctionLp (mu := (volume : Measure (EuclideanSpace ℝ (Fin n))))
          (ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) phi),
      kelvinTransform_ae_eq_of_ae_eq
        (TauCeti.testFunctionLp_apply_ae
          (mu := (volume : Measure (EuclideanSpace ℝ (Fin n))))
          (ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) phi)] with x h1 h2 h3
    rw [h1, h2, h3]
    exact congrFun (coe_kelvinTestFunction phi h0') x
  rw [heq_lp]
  have hae := kelvinLpEquivMeasure_apply_ae n hn
    ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (⊤ : Opens (EuclideanSpace ℝ (Fin n))))
    (TauCeti.D1p0.sobolevEmbeddingL hexp u)
  have hae_eq : ae ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (⊤ : Opens (EuclideanSpace ℝ (Fin n)))) = ae volume := congrArg ae hμ
  rw [Filter.EventuallyEq, ← hae_eq]
  exact hae

/-- **Kelvin symmetry of weak solutions to $-\Delta u = f$**: if $u \in D^{1,2}_0(\mathbb{R}^n)$
($n \ge 3$) satisfies the weak equation $\langle u, v \rangle_{D^{1,2}_0} = \int f v$ for all
$v \in D^{1,2}_0(\mathbb{R}^n)$ and $\mathcal{K}^*[f] = f$ Lebesgue-almost everywhere, then $u$ is
invariant under `Sobolev.kelvinD1p0Equiv`. -/
theorem kelvinD1p0Equiv_fixed_of_weak_eq (n : ℕ) (hn : 3 ≤ n)
    {pstar : ℝ≥0∞}
    (hexp : pstar⁻¹ + (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹)
    {u : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hweak : ∀ v : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2,
      let _ := Fact.mk (TauCeti.one_le_of_inv_add_eq_inv hexp)
      ⟪u, v⟫_ℝ = ∫ x, f x * (TauCeti.D1p0.sobolevEmbeddingL hexp v :
        EuclideanSpace ℝ (Fin n) → ℝ) x)
    (hf : kelvinDualTransform f =ᵐ[volume] f) :
    kelvinD1p0Equiv n hn u = u := by
  let _ := Fact.mk (TauCeti.one_le_of_inv_add_eq_inv hexp)
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_three_le hn
  refine ext_inner_right ℝ fun v ↦ ?_
  calc ⟪kelvinD1p0Equiv n hn u, v⟫_ℝ
      = ⟪u, kelvinD1p0Equiv n hn v⟫_ℝ := inner_kelvinD1p0Equiv_left n hn u v
    _ = ∫ x, f x * (TauCeti.D1p0.sobolevEmbeddingL hexp (kelvinD1p0Equiv n hn v) :
          EuclideanSpace ℝ (Fin n) → ℝ) x := hweak (kelvinD1p0Equiv n hn v)
    _ = ∫ x, f x * InnerProductSpace.kelvinTransform
          (TauCeti.D1p0.sobolevEmbeddingL hexp v : EuclideanSpace ℝ (Fin n) → ℝ) x :=
        integral_congr_ae ((sobolevEmbeddingL_kelvinD1p0Equiv_ae n hn hexp v).mono fun x hx ↦
          congrArg (f x * ·) hx)
    _ = ∫ y, kelvinDualTransform f y *
          (TauCeti.D1p0.sobolevEmbeddingL hexp v : EuclideanSpace ℝ (Fin n) → ℝ) y :=
        integral_mul_kelvinTransform f _
    _ = ∫ y, f y *
          (TauCeti.D1p0.sobolevEmbeddingL hexp v : EuclideanSpace ℝ (Fin n) → ℝ) y :=
        integral_congr_ae (hf.mono fun y hy ↦ congrArg (· * _) hy)
    _ = ⟪u, v⟫_ℝ := (hweak v).symm

end D1p0Isometry

end Sobolev
