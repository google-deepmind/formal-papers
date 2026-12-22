/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import TauCeti.Analysis.PositiveDefinite.SemigroupGroup.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Conjugate, Real-Part, and Nonnegative Power-Series Closure of Positive-Definite Kernels

This file develops the analytic closure theory for positive-semidefinite scalar kernels
`K : X → X → 𝕜` (`[RCLike 𝕜]`) and positive-definite functions (`TauCeti.IsPositiveDefinite`,
`TauCeti.IsPositiveDefiniteSub`, and `TauCeti.IsSemigroupGroupPD`):

1. **Power-series and Drury--Arveson kernels**: `TauCeti.powerSeriesKernel` for entrywise power
   series `∑' n, (a n : 𝕜) * K x y ^ n` with real coefficients, and `TauCeti.druryArvesonKernel`
   for `(1 - ⟪x, y⟫_𝕜)⁻¹` on the open unit ball `Metric.ball (0 : E) 1` of any inner-product space
   `E` over `𝕜`.
2. **Pointwise limits, conjugation, and real-part closure**: filter-level and sequential pointwise
   limits of positive-semidefinite kernels and semigroup-group positive-definite functions,
   equivalence under entrywise conjugation, equivalence under scalar lifting `ℝ → 𝕜`, and closure
   under taking real parts.
3. **Nonnegative power-series closure and uniform diagonal radius test**: entrywise convergence of
   nonnegative power series preserves positive semidefiniteness; when `RCLike.re (K x x) ≤ R` and
   `∑' n, a n * R ^ n` converges, the series converges absolutely and uniformly on `X × X`,
   preserving both positive semidefiniteness and joint continuity.
4. **Exponential, hyperbolic, compound-Poisson, geometric-resolvent, and Drury--Arveson kernels**:
   closure under `NormedSpace.exp`, `exp z - z`, `Real.exp`, `Complex.exp`, `Real.cosh`,
   `Complex.cosh`, `Real.sinh`, and `Complex.sinh`; compound-Poisson difference-positive-definite
   functions `x ↦ Complex.exp (t * (F x - F 0))`; geometric resolvents `(1 - K x y)⁻¹` under a
   strict diagonal bound `r < 1`; and positive semidefiniteness of the Drury--Arveson kernel on
   every inner-product space.
5. **Sharpness of coefficient nonnegativity**: on `ℝ`, `(x, y) ↦ Real.exp (x * y)` is positive
   semidefinite and `(x, y) ↦ (1 - x * y)⁻¹` is positive semidefinite on `Set.Ioo (-1 : ℝ) 1`,
   whereas `(x, y) ↦ Real.cos (x * y)` is not positive semidefinite.

## Main declarations

* `TauCeti.powerSeriesKernel`, `TauCeti.druryArvesonKernel`: power-series and Drury--Arveson
  inner-product kernels.
* `Matrix.PosSemidef.of_tendsto`, `TauCeti.IsSemigroupGroupPD.of_tendsto`,
  `Matrix.posSemidef_conj_iff`, `Matrix.posSemidef_ofReal_iff`, `Matrix.PosSemidef.re`: pointwise
  limits, conjugation, scalar lift, and real-part closure.
* `TauCeti.posSemidef_powerSeriesKernel`, `TauCeti.posSemidef_powerSeriesKernel_of_re_diag_le`,
  `TauCeti.continuous_and_posSemidef_powerSeriesKernel`, `TauCeti.IsPositiveDefinite.tsum_pow`,
  `TauCeti.IsPositiveDefiniteSub.tsum_pow`: nonnegative power-series closure and continuity.
* `Matrix.PosSemidef.exp`, `Matrix.PosSemidef.exp_sub_self`, `Matrix.PosSemidef.inv_one_sub`,
  `TauCeti.IsPositiveDefiniteSub.compoundPoisson`, `TauCeti.posSemidef_druryArvesonKernel`,
  `TauCeti.not_posSemidef_real_cos_mul`: exponential, hyperbolic, compound-Poisson, resolvent,
  Drury--Arveson, and sharpness results.

## References

* Ioana Rădulescu, Alexandra Băicoianu, Adela Mihai, *Conformal Transformation of Kernels: A
  Geometric Perspective on Text Classification*, arXiv:2406.00499 (2024) (source licensed under
  CC BY 4.0).
-/

public section

open Matrix Filter
open ComplexConjugate
open scoped ComplexOrder Topology InnerProductSpace NNReal

/-! ### Power-series kernels and the Drury--Arveson kernel -/

namespace TauCeti

section PowerSeriesKernel

variable {X 𝕜 : Type*} [RCLike 𝕜]

/-- The entrywise power-series kernel `S_a(K)(x, y) = ∑' n : ℕ, (a n : 𝕜) * K x y ^ n` associated
with a real coefficient sequence `a : ℕ → ℝ` and a scalar kernel `K : X → X → 𝕜`. -/
noncomputable def powerSeriesKernel (a : ℕ → ℝ) (K : X → X → 𝕜) (x y : X) : 𝕜 :=
  ∑' n : ℕ, (a n : 𝕜) * K x y ^ n

/-- Explicit series formula for `TauCeti.powerSeriesKernel`. -/
theorem powerSeriesKernel_def (a : ℕ → ℝ) (K : X → X → 𝕜) (x y : X) :
    powerSeriesKernel a K x y = ∑' n : ℕ, (a n : 𝕜) * K x y ^ n := by
  rfl

/-- The power-series kernel associated with the zero coefficient sequence vanishes identically. -/
@[simp, grind =]
theorem powerSeriesKernel_zero_left (K : X → X → 𝕜) (x y : X) :
    powerSeriesKernel 0 K x y = 0 := by
  simp [powerSeriesKernel]

/-- When the power series `∑' n, (a n : 𝕜) * K x y ^ n` is summable at `(x, y)`, it converges to
`powerSeriesKernel a K x y`. -/
theorem hasSum_powerSeriesKernel {a : ℕ → ℝ} {K : X → X → 𝕜} {x y : X}
    (h : Summable fun n : ℕ ↦ (a n : 𝕜) * K x y ^ n) :
    HasSum (fun n : ℕ ↦ (a n : 𝕜) * K x y ^ n) (powerSeriesKernel a K x y) :=
  h.hasSum

end PowerSeriesKernel

section DruryArvesonKernel

variable (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The Drury--Arveson (or multivariate Szegő) kernel `(x, y) ↦ (1 - ⟪x, y⟫_𝕜)⁻¹` on the open unit
ball `Metric.ball (0 : E) 1` of an inner-product space `E` over `𝕜`. -/
noncomputable def druryArvesonKernel (x y : Metric.ball (0 : E) 1) : 𝕜 :=
  (1 - ⟪(x : E), (y : E)⟫_𝕜)⁻¹

/-- Explicit formula for `TauCeti.druryArvesonKernel`. -/
theorem druryArvesonKernel_def (x y : Metric.ball (0 : E) 1) :
    druryArvesonKernel 𝕜 x y = (1 - ⟪(x : E), (y : E)⟫_𝕜)⁻¹ := by
  rfl

/-- For any two vectors `x, y` in the open unit ball `Metric.ball (0 : E) 1`, their inner product
has norm strictly less than `1`. -/
theorem norm_inner_lt_one_of_mem_ball (x y : Metric.ball (0 : E) 1) :
    ‖⟪(x : E), (y : E)⟫_𝕜‖ < 1 := by
  have hx : ‖(x : E)‖ < 1 := mem_ball_zero_iff.mp x.property
  have hy : ‖(y : E)‖ < 1 := mem_ball_zero_iff.mp y.property
  have hprod : ‖(x : E)‖ * ‖(y : E)‖ < 1 := by nlinarith [norm_nonneg (x : E), norm_nonneg (y : E)]
  exact (norm_inner_le_norm (x : E) (y : E)).trans_lt hprod

/-- For any two vectors `x, y` in the open unit ball `Metric.ball (0 : E) 1`, the denominator
`1 - ⟪x, y⟫_𝕜` of the Drury--Arveson kernel is nonzero. -/
theorem one_sub_inner_ne_zero_of_mem_ball (x y : Metric.ball (0 : E) 1) :
    1 - ⟪(x : E), (y : E)⟫_𝕜 ≠ 0 := by
  refine sub_ne_zero.mpr fun h ↦ ?_
  have hlt := norm_inner_lt_one_of_mem_ball 𝕜 x y
  rw [← h, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- Evaluating the Drury--Arveson kernel with first argument `0` gives `1`. -/
@[simp, grind =]
theorem druryArvesonKernel_zero_left (y : Metric.ball (0 : E) 1) :
    druryArvesonKernel 𝕜 ⟨0, Metric.mem_ball_self zero_lt_one⟩ y = 1 := by
  simp [druryArvesonKernel]

/-- Evaluating the Drury--Arveson kernel with second argument `0` gives `1`. -/
@[simp, grind =]
theorem druryArvesonKernel_zero_right (x : Metric.ball (0 : E) 1) :
    druryArvesonKernel 𝕜 x ⟨0, Metric.mem_ball_self zero_lt_one⟩ = 1 := by
  simp [druryArvesonKernel]

end DruryArvesonKernel

end TauCeti

/-! ### Pointwise limits, conjugation, and real-part closure -/

namespace Matrix.PosSemidef

variable {X 𝕜 : Type*} [RCLike 𝕜]

/-- Positive semidefiniteness of scalar kernels is preserved under pointwise limits along a
nontrivial filter when the approximating kernels are eventually positive semidefinite. -/
theorem of_tendsto {ι : Type*} {l : Filter ι} [NeBot l] {K : ι → X → X → 𝕜} {L : X → X → 𝕜}
    (hK : ∀ᶠ i in l, Matrix.PosSemidef (K i))
    (hlim : ∀ x y : X, Tendsto (fun i ↦ K i x y) l (𝓝 (L x y))) :
    Matrix.PosSemidef L :=
  isClosed_setOfPred_posSemidef.mem_of_tendsto
    (tendsto_pi_nhds.2 fun x ↦ tendsto_pi_nhds.2 fun y ↦ hlim x y) hK

/-- Positive semidefiniteness of scalar kernels is preserved under pointwise limits along a
nontrivial filter. -/
theorem of_forall_tendsto {ι : Type*} {l : Filter ι} [NeBot l] {K : ι → X → X → 𝕜} {L : X → X → 𝕜}
    (hK : ∀ i, Matrix.PosSemidef (K i))
    (hlim : ∀ x y : X, Tendsto (fun i ↦ K i x y) l (𝓝 (L x y))) :
    Matrix.PosSemidef L :=
  of_tendsto (Eventually.of_forall hK) hlim

/-- Sequential pointwise limits of eventually positive-semidefinite kernels are positive
semidefinite. -/
theorem of_seq_tendsto {K : ℕ → X → X → 𝕜} {L : X → X → 𝕜}
    (hK : ∀ᶠ n in atTop, Matrix.PosSemidef (K n))
    (hlim : ∀ x y : X, Tendsto (fun n ↦ K n x y) atTop (𝓝 (L x y))) :
    Matrix.PosSemidef L :=
  of_tendsto hK hlim

/-- Entrywise conjugation preserves positive semidefiniteness of an `RCLike`-valued kernel. -/
theorem «conj» {K : X → X → 𝕜} (hK : Matrix.PosSemidef K) :
    Matrix.PosSemidef fun x y ↦ conj (K x y) := by
  obtain ⟨hsymm, hpos⟩ := TauCeti.posSemidef_iff_finite_sum.{_, _, 0}.mp hK
  refine TauCeti.posSemidef_iff_finite_sum.{_, _, 0}.mpr ⟨fun a b ↦ ?_, fun v x ↦ ?_⟩
  · simpa only [RCLike.star_def, starRingEnd_self_apply] using (hsymm b a).symm
  · have h := hpos v (fun i ↦ star (x i))
    rw [Finset.sum_comm]
    refine le_of_le_of_eq h (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_)
    have hk : conj (K (v i) (v j)) = K (v j) (v i) := by
      simpa only [RCLike.star_def] using hsymm (v i) (v j)
    rw [hk, star_star]
    ring

end Matrix.PosSemidef

/-- Entrywise conjugation preserves and reflects positive semidefiniteness of an `RCLike`-valued
kernel. -/
@[simp]
theorem Matrix.posSemidef_conj_iff {X 𝕜 : Type*} [RCLike 𝕜] {K : X → X → 𝕜} :
    Matrix.PosSemidef (fun x y ↦ conj (K x y)) ↔ Matrix.PosSemidef K :=
  ⟨fun h ↦ by simpa using h.conj, Matrix.PosSemidef.conj⟩

/-- A real kernel `M : X → X → ℝ` is positive semidefinite over `ℝ` if and only if its scalar lift
`(x, y) ↦ (M x y : 𝕜)` is positive semidefinite over `𝕜`. -/
@[simp]
theorem Matrix.posSemidef_ofReal_iff {X 𝕜 : Type*} [RCLike 𝕜] {M : X → X → ℝ} :
    Matrix.PosSemidef (fun x y : X ↦ (M x y : 𝕜)) ↔ Matrix.PosSemidef M := by
  rw [TauCeti.posSemidef_iff_finite_sum.{_, _, 0}, TauCeti.posSemidef_iff_finite_sum.{_, _, 0}]
  constructor
  · rintro ⟨hsymm, hpos⟩
    refine ⟨fun a b ↦ ?_, fun v x ↦ ?_⟩
    · have h := hsymm a b
      rw [RCLike.star_def, RCLike.conj_ofReal] at h
      exact RCLike.ofReal_injective h
    · have h := hpos v (fun i ↦ (x i : 𝕜))
      have hre : 0 ≤ RCLike.re (∑ i, ∑ j, star (x i : 𝕜) * (M (v i) (v j) : 𝕜) * (x j : 𝕜)) :=
        (RCLike.nonneg_iff.mp h).1
      simpa [map_sum] using hre
  · rintro ⟨hsymm, hpos⟩
    have hsymm' (a b : X) : M a b = M b a := by simpa using hsymm a b
    refine ⟨fun a b ↦ by simp [hsymm' a b], fun v c ↦ ?_⟩
    rw [RCLike.nonneg_iff]
    refine ⟨?_, ?_⟩
    · simp only [map_sum]
      have hterm (i j) : RCLike.re (star (c i) * (M (v i) (v j) : 𝕜) * c j) =
          star (RCLike.re (c i)) * M (v i) (v j) * RCLike.re (c j) +
            star (RCLike.im (c i)) * M (v i) (v j) * RCLike.im (c j) := by
        simp [RCLike.mul_re, RCLike.conj_re, RCLike.conj_im]
      simp_rw [hterm, Finset.sum_add_distrib]
      exact add_nonneg (hpos v fun i ↦ RCLike.re (c i)) (hpos v fun i ↦ RCLike.im (c i))
    · simp only [map_sum]
      have hterm (i j) : RCLike.im (star (c i) * (M (v i) (v j) : 𝕜) * c j) =
          RCLike.re (c i) * M (v i) (v j) * RCLike.im (c j) -
            RCLike.im (c i) * M (v i) (v j) * RCLike.re (c j) := by
        simp [RCLike.mul_im, RCLike.conj_re, RCLike.conj_im]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, sub_eq_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsymm' (v j) (v i)]
      ring

namespace Matrix.PosSemidef

variable {X 𝕜 : Type*} [RCLike 𝕜] {K : X → X → 𝕜}

/-- The scalar-lifted real-part kernel `(x, y) ↦ (RCLike.re (K x y) : 𝕜)` of a positive-semidefinite
kernel `K` is positive semidefinite over `𝕜`. -/
theorem ofReal_re (hK : Matrix.PosSemidef K) :
    Matrix.PosSemidef fun x y ↦ (RCLike.re (K x y) : 𝕜) := by
  have h2 : (0 : ℝ) ≤ 2⁻¹ := by positivity
  have hsum : Matrix.PosSemidef ((2⁻¹ : ℝ) • (K + fun x y ↦ conj (K x y))) :=
    (hK.add hK.conj).smul h2
  have heq : ((2⁻¹ : ℝ) • (K + fun x y ↦ conj (K x y))) = fun x y ↦ (RCLike.re (K x y) : 𝕜) := by
    ext x y
    apply RCLike.ext
    · simp [RCLike.smul_re]
      ring
    · simp [RCLike.smul_im]
  exact heq ▸ hsum

/-- The real-part kernel `(x, y) ↦ RCLike.re (K x y)` of a positive-semidefinite kernel `K` is
positive semidefinite over `ℝ`. -/
theorem re (hK : Matrix.PosSemidef K) :
    Matrix.PosSemidef fun x y ↦ RCLike.re (K x y) :=
  Matrix.posSemidef_ofReal_iff.mp hK.ofReal_re

end Matrix.PosSemidef

namespace TauCeti

section Monoid

variable {M : Type*} [AddMonoid M] [StarAddMonoid M] {F : M → ℂ}

/-- Pointwise conjugation preserves positive definiteness on an involutive additive monoid. -/
theorem IsPositiveDefinite.«conj» (hF : IsPositiveDefinite F) :
    IsPositiveDefinite fun x ↦ conj (F x) :=
  IsPositiveDefinite.of_posSemidef hF.posSemidef.conj

/-- Pointwise conjugation preserves and reflects positive definiteness on an involutive additive
monoid. -/
@[simp]
theorem isPositiveDefinite_conj_iff :
    IsPositiveDefinite (fun x ↦ conj (F x)) ↔ IsPositiveDefinite F :=
  ⟨fun h ↦ by simpa using h.conj, IsPositiveDefinite.conj⟩

/-- Taking the real part preserves positive definiteness on an involutive additive monoid. -/
theorem IsPositiveDefinite.re (hF : IsPositiveDefinite F) :
    IsPositiveDefinite fun x ↦ ((F x).re : ℂ) :=
  IsPositiveDefinite.of_posSemidef hF.posSemidef.ofReal_re

end Monoid

section AddCommGroup

variable {G : Type*} [AddCommGroup G] {F : G → ℂ}

/-- Pointwise conjugation preserves difference-positive-definiteness on an additive commutative
group. -/
theorem IsPositiveDefiniteSub.«conj» (hF : IsPositiveDefiniteSub F) :
    IsPositiveDefiniteSub fun x ↦ conj (F x) :=
  IsPositiveDefiniteSub.of_posSemidef hF.posSemidef.conj

/-- Pointwise conjugation preserves and reflects difference-positive-definiteness on an additive
commutative group. -/
@[simp]
theorem isPositiveDefiniteSub_conj_iff :
    IsPositiveDefiniteSub (fun x ↦ conj (F x)) ↔ IsPositiveDefiniteSub F :=
  ⟨fun h ↦ by simpa using h.conj, IsPositiveDefiniteSub.conj⟩

/-- Taking the real part preserves difference-positive-definiteness on an additive commutative
group. -/
theorem IsPositiveDefiniteSub.re (hF : IsPositiveDefiniteSub F) :
    IsPositiveDefiniteSub fun x ↦ ((F x).re : ℂ) :=
  IsPositiveDefiniteSub.of_posSemidef hF.posSemidef.ofReal_re

/-- For a difference-positive-definite function `F : G → ℂ`, the real part at `x` satisfies
`((F x).re : ℂ) = (F x + F (-x)) / 2`. -/
theorem IsPositiveDefiniteSub.ofReal_re_eq_add_neg_div_two
    (hF : IsPositiveDefiniteSub F) (x : G) :
    ((F x).re : ℂ) = (F x + F (-x)) / 2 := by
  rw [hF.map_neg x]
  apply Complex.ext <;> simp

end AddCommGroup

section SemigroupGroup

variable {V : Type*} [AddCommGroup V] {F : ℝ≥0 × V → ℂ}

/-- Semigroup-group positive definiteness on `ℝ≥0 × V` is preserved under pointwise limits along a
nontrivial filter. -/
theorem IsSemigroupGroupPD.of_tendsto {ι : Type*} {l : Filter ι} [NeBot l]
    {F : ι → ℝ≥0 × V → ℂ} {G : ℝ≥0 × V → ℂ}
    (hF : ∀ᶠ i in l, IsSemigroupGroupPD (F i))
    (hlim : ∀ p : ℝ≥0 × V, Tendsto (fun i ↦ F i p) l (𝓝 (G p))) :
    IsSemigroupGroupPD G :=
  isSemigroupGroupPD_iff_isPositiveDefinite.mpr <|
    IsPositiveDefinite.of_tendsto
      (hF.mono fun _ hi ↦ isSemigroupGroupPD_iff_isPositiveDefinite.mp hi)
      fun p ↦ hlim (p.1, WithNegStar.ofNegStar p.2)

/-- Pointwise conjugation preserves semigroup-group positive definiteness on `ℝ≥0 × V`. -/
theorem IsSemigroupGroupPD.«conj» (hF : IsSemigroupGroupPD F) :
    IsSemigroupGroupPD fun x ↦ conj (F x) :=
  IsSemigroupGroupPD.of_posSemidef hF.posSemidef.conj

/-- Pointwise conjugation preserves and reflects semigroup-group positive definiteness on
`ℝ≥0 × V`. -/
@[simp]
theorem isSemigroupGroupPD_conj_iff :
    IsSemigroupGroupPD (fun x ↦ conj (F x)) ↔ IsSemigroupGroupPD F :=
  ⟨fun h ↦ by simpa using h.conj, IsSemigroupGroupPD.conj⟩

/-- Taking the real part preserves semigroup-group positive definiteness on `ℝ≥0 × V`. -/
theorem IsSemigroupGroupPD.re (hF : IsSemigroupGroupPD F) :
    IsSemigroupGroupPD fun x ↦ ((F x).re : ℂ) :=
  IsSemigroupGroupPD.of_posSemidef hF.posSemidef.ofReal_re

end SemigroupGroup

end TauCeti

/-! ### Nonnegative power-series closure and uniform diagonal radius test -/

/-- If `K : X → X → 𝕜` is positive semidefinite and its diagonal real parts are bounded above by
`R`, then every entry satisfies `‖K x y‖ ≤ R`. -/
theorem Matrix.PosSemidef.norm_le_of_re_diag_le {X 𝕜 : Type*} [RCLike 𝕜] {K : X → X → 𝕜} {R : ℝ}
    (hK : Matrix.PosSemidef K) (hdiag : ∀ x, RCLike.re (K x x) ≤ R) (x y : X) :
    ‖K x y‖ ≤ R := by
  have hnonneg : ∀ z : X, 0 ≤ RCLike.re (K z z) := fun z ↦
    (RCLike.nonneg_iff.mp (by simpa using hK.diag_nonneg (i := z))).1
  refine le_of_sq_le_sq ?_ ((hnonneg x).trans (hdiag x))
  calc ‖K x y‖ ^ 2 = RCLike.normSq (K x y) := (RCLike.normSq_eq_def' _).symm
    _ ≤ RCLike.re (K x x) * RCLike.re (K y y) := hK.normSq_le x y
    _ ≤ R * R := mul_le_mul (hdiag x) (hdiag y) (hnonneg y) ((hnonneg x).trans (hdiag x))
    _ = R ^ 2 := (sq R).symm

namespace TauCeti

section PowerSeriesClosure

variable {X 𝕜 : Type*} [RCLike 𝕜] {a : ℕ → ℝ} {K : X → X → 𝕜} {R : ℝ}

/-- If `a : ℕ → ℝ` has nonnegative terms, `K : X → X → 𝕜` is positive semidefinite, and the power
series `∑' n, (a n : 𝕜) * K x y ^ n` is summable at every `(x, y)`, then `powerSeriesKernel a K` is
positive semidefinite. -/
theorem posSemidef_powerSeriesKernel (ha : ∀ n, 0 ≤ a n) (hK : Matrix.PosSemidef K)
    (hsum : ∀ x y, Summable fun n ↦ (a n : 𝕜) * K x y ^ n) :
    Matrix.PosSemidef (powerSeriesKernel a K) := by
  refine Matrix.PosSemidef.of_forall_tendsto (l := atTop)
    (K := fun N : ℕ ↦ ∑ n ∈ Finset.range N, (a n : 𝕜) • fun x y ↦ K x y ^ n)
    (fun N ↦ Matrix.posSemidef_sum (Finset.range N) fun n _ ↦
      (hK.hadamard_pow n).smul (RCLike.ofReal_nonneg.mpr (ha n)))
    fun x y ↦ ?_
  have heq : (fun N : ℕ ↦ (∑ n ∈ Finset.range N, (a n : 𝕜) • fun x y ↦ K x y ^ n) x y) =
      fun N : ℕ ↦ ∑ n ∈ Finset.range N, (a n : 𝕜) * K x y ^ n := by
    ext N
    simp [Finset.sum_apply, RCLike.real_smul_eq_coe_mul]
  rw [heq]
  exact (hsum x y).hasSum.tendsto_sum_nat

/-- **Uniform diagonal radius test (absolute summability).** If `a n ≥ 0`, `K` is positive
semidefinite with `RCLike.re (K x x) ≤ R`, and `∑' n, a n * R ^ n` is summable, then
`∑' n, a n * ‖K x y‖ ^ n` is summable for all `x, y : X`. -/
theorem summable_mul_norm_pow_of_re_diag_le (ha : ∀ n, 0 ≤ a n) (hK : Matrix.PosSemidef K)
    (hdiag : ∀ x, RCLike.re (K x x) ≤ R) (hRsum : Summable fun n ↦ a n * R ^ n) (x y : X) :
    Summable fun n ↦ a n * ‖K x y‖ ^ n :=
  Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (ha n) (pow_nonneg (norm_nonneg _) n))
    (fun n ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hK.norm_le_of_re_diag_le hdiag x y) n) (ha n))
    hRsum

/-- **Uniform diagonal radius test (series summability).** If `a n ≥ 0`, `K` is positive
semidefinite with `RCLike.re (K x x) ≤ R`, and `∑' n, a n * R ^ n` is summable, then
`fun n ↦ (a n : 𝕜) * K x y ^ n` is summable in `𝕜` for all `x, y : X`. -/
theorem summable_powerSeriesKernel_of_re_diag_le (ha : ∀ n, 0 ≤ a n) (hK : Matrix.PosSemidef K)
    (hdiag : ∀ x, RCLike.re (K x x) ≤ R) (hRsum : Summable fun n ↦ a n * R ^ n) (x y : X) :
    Summable fun n ↦ (a n : 𝕜) * K x y ^ n := by
  refine Summable.of_norm ?_
  have hnorm : (fun n : ℕ ↦ ‖(a n : 𝕜) * K x y ^ n‖) = fun n ↦ a n * ‖K x y‖ ^ n := by
    ext n
    rw [norm_mul, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (ha n)]
  rw [hnorm]
  exact summable_mul_norm_pow_of_re_diag_le ha hK hdiag hRsum x y

/-- **Uniform diagonal radius test (entrywise norm bound).** If `a n ≥ 0`, `K` is positive
semidefinite with `RCLike.re (K x x) ≤ R`, and `∑' n, a n * R ^ n` is summable, then
`‖powerSeriesKernel a K x y‖ ≤ ∑' n, a n * R ^ n` for all `x, y : X`. -/
theorem norm_powerSeriesKernel_le_of_re_diag_le (ha : ∀ n, 0 ≤ a n) (hK : Matrix.PosSemidef K)
    (hdiag : ∀ x, RCLike.re (K x x) ≤ R) (hRsum : Summable fun n ↦ a n * R ^ n) (x y : X) :
    ‖powerSeriesKernel a K x y‖ ≤ ∑' n, a n * R ^ n := by
  have hsum := summable_powerSeriesKernel_of_re_diag_le ha hK hdiag hRsum x y
  have hbound (n : ℕ) : ‖(a n : 𝕜) * K x y ^ n‖ ≤ a n * R ^ n := by
    rw [norm_mul, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (ha n)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hK.norm_le_of_re_diag_le hdiag x y) n) (ha n)
  exact (norm_tsum_le_tsum_norm hsum.norm).trans (Summable.tsum_le_tsum hbound hsum.norm hRsum)

/-- **Uniform diagonal radius test (positive semidefiniteness).** If `a n ≥ 0`, `K` is positive
semidefinite with `RCLike.re (K x x) ≤ R`, and `∑' n, a n * R ^ n` is summable, then
`powerSeriesKernel a K` is positive semidefinite. -/
theorem posSemidef_powerSeriesKernel_of_re_diag_le (ha : ∀ n, 0 ≤ a n) (hK : Matrix.PosSemidef K)
    (hdiag : ∀ x, RCLike.re (K x x) ≤ R) (hRsum : Summable fun n ↦ a n * R ^ n) :
    Matrix.PosSemidef (powerSeriesKernel a K) :=
  posSemidef_powerSeriesKernel ha hK
    (summable_powerSeriesKernel_of_re_diag_le ha hK hdiag hRsum)

end PowerSeriesClosure

section FunctionPowerSeries

variable {M G : Type*} [AddMonoid M] [StarAddMonoid M] [AddCommGroup G] {a : ℕ → ℝ}

/-- If `F : M → ℂ` is positive definite on an involutive additive monoid and
`∑' n, (a n : ℂ) * F x ^ n` is summable with `a n ≥ 0`, then `x ↦ ∑' n, (a n : ℂ) * F x ^ n` is
positive definite on `M`. -/
theorem IsPositiveDefinite.tsum_pow {F : M → ℂ} (ha : ∀ n, 0 ≤ a n) (hF : IsPositiveDefinite F)
    (hsum : ∀ x, Summable fun n : ℕ ↦ (a n : ℂ) * F x ^ n) :
    IsPositiveDefinite fun x ↦ ∑' n : ℕ, (a n : ℂ) * F x ^ n :=
  IsPositiveDefinite.of_posSemidef <|
    posSemidef_powerSeriesKernel ha hF.posSemidef fun x y ↦ hsum (x + star y)

/-- If `F : G → ℂ` is difference-positive-definite on an additive commutative group and
`∑' n, a n * (F 0).re ^ n` is summable with `a n ≥ 0`, then `∑' n, a n * ‖F x‖ ^ n` is summable at
every `x : G`. -/
theorem IsPositiveDefiniteSub.summable_mul_norm_pow {F : G → ℂ} (ha : ∀ n, 0 ≤ a n)
    (hF : IsPositiveDefiniteSub F) (hsum : Summable fun n : ℕ ↦ a n * (F 0).re ^ n) (x : G) :
    Summable fun n : ℕ ↦ a n * ‖F x‖ ^ n := by
  simpa using summable_mul_norm_pow_of_re_diag_le ha hF.posSemidef
    (fun z ↦ by simp) hsum x 0

/-- If `F : G → ℂ` is difference-positive-definite on an additive commutative group and
`∑' n, a n * (F 0).re ^ n` is summable with `a n ≥ 0`, then `x ↦ ∑' n, (a n : ℂ) * F x ^ n` is
difference-positive-definite on `G`. -/
theorem IsPositiveDefiniteSub.tsum_pow {F : G → ℂ} (ha : ∀ n, 0 ≤ a n)
    (hF : IsPositiveDefiniteSub F) (hsum : Summable fun n : ℕ ↦ a n * (F 0).re ^ n) :
    IsPositiveDefiniteSub fun x ↦ ∑' n : ℕ, (a n : ℂ) * F x ^ n :=
  IsPositiveDefiniteSub.of_posSemidef <|
    posSemidef_powerSeriesKernel_of_re_diag_le ha hF.posSemidef (fun z ↦ by simp) hsum

end FunctionPowerSeries

/-! ### Joint continuity of power-series kernels under uniform diagonal bounds -/

section Continuity

variable {X 𝕜 G : Type*} [TopologicalSpace X] [RCLike 𝕜] [AddCommGroup G] [TopologicalSpace G]
  {a : ℕ → ℝ} {K : X → X → 𝕜} {F : G → ℂ} {R : ℝ}

/-- If `K : X → X → 𝕜` is jointly continuous and positive semidefinite with
`RCLike.re (K x x) ≤ R`, and `∑' n, a n * R ^ n` is summable with `a n ≥ 0`, then
`powerSeriesKernel a K` is jointly continuous and positive semidefinite. -/
theorem continuous_and_posSemidef_powerSeriesKernel (ha : ∀ n, 0 ≤ a n)
    (hK_cont : Continuous (Function.uncurry K)) (hK : Matrix.PosSemidef K)
    (hdiag : ∀ x, RCLike.re (K x x) ≤ R) (hRsum : Summable fun n ↦ a n * R ^ n) :
    Continuous (Function.uncurry (powerSeriesKernel a K)) ∧
      Matrix.PosSemidef (powerSeriesKernel a K) := by
  refine ⟨?_, posSemidef_powerSeriesKernel_of_re_diag_le ha hK hdiag hRsum⟩
  refine continuous_tsum (fun n ↦ continuous_const.mul (hK_cont.pow n)) hRsum fun n p ↦ ?_
  rw [norm_mul, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (ha n)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hK.norm_le_of_re_diag_le hdiag p.1 p.2) n) (ha n)

/-- If `F : G → ℂ` is continuous and difference-positive-definite on a topological additive
commutative group `G`, and `∑' n, a n * (F 0).re ^ n` is summable with `a n ≥ 0`, then
`x ↦ ∑' n, (a n : ℂ) * F x ^ n` is continuous and difference-positive-definite on `G`. -/
theorem IsPositiveDefiniteSub.continuous_and_tsum_pow (ha : ∀ n, 0 ≤ a n)
    (hF_cont : Continuous F) (hF : IsPositiveDefiniteSub F)
    (hsum : Summable fun n : ℕ ↦ a n * (F 0).re ^ n) :
    Continuous (fun x ↦ ∑' n : ℕ, (a n : ℂ) * F x ^ n) ∧
      IsPositiveDefiniteSub (fun x ↦ ∑' n : ℕ, (a n : ℂ) * F x ^ n) := by
  refine ⟨?_, hF.tsum_pow ha hsum⟩
  refine continuous_tsum (fun n ↦ continuous_const.mul (hF_cont.pow n)) hsum fun n x ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (ha n)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hF.norm_apply_le_map_zero_re x) n) (ha n)

end Continuity

end TauCeti

/-! ### Exponential, hyperbolic, compound-Poisson, and Drury--Arveson kernels -/

namespace Matrix.PosSemidef

section ExpHyperbolic

variable {X 𝕜 : Type*} [RCLike 𝕜]

private theorem hasSum_factorial_inv_mul_pow (z : 𝕜) :
    HasSum (fun n : ℕ ↦ (((n.factorial : ℝ)⁻¹ : ℝ) : 𝕜) * z ^ n) (NormedSpace.exp z) := by
  refine (NormedSpace.expSeries_div_hasSum_exp z).congr_fun fun n ↦ ?_
  rw [div_eq_inv_mul]
  push_cast
  rfl

/-- Entrywise application of `NormedSpace.exp` preserves positive semidefiniteness of an
`RCLike`-valued kernel. -/
theorem exp {K : X → X → 𝕜} (hK : Matrix.PosSemidef K) :
    Matrix.PosSemidef fun x y ↦ NormedSpace.exp (K x y) := by
  have hpos := TauCeti.posSemidef_powerSeriesKernel
    (a := fun n : ℕ ↦ (n.factorial : ℝ)⁻¹)
    (fun n ↦ by positivity) hK
    (fun x y ↦ (hasSum_factorial_inv_mul_pow (K x y)).summable)
  have heq : TauCeti.powerSeriesKernel (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹) K =
      fun x y ↦ NormedSpace.exp (K x y) := by
    ext x y
    exact (hasSum_factorial_inv_mul_pow (K x y)).tsum_eq
  exact heq ▸ hpos

/-- If `K : X → X → 𝕜` is positive semidefinite, then `(x, y) ↦ NormedSpace.exp (K x y) - K x y` is
positive semidefinite. -/
theorem exp_sub_self {K : X → X → 𝕜} (hK : Matrix.PosSemidef K) :
    Matrix.PosSemidef fun x y ↦ NormedSpace.exp (K x y) - K x y := by
  let a : ℕ → ℝ := fun n ↦ if n = 1 then 0 else (n.factorial : ℝ)⁻¹
  have ha (n : ℕ) : 0 ≤ a n := by
    dsimp [a]
    split_ifs <;> positivity
  have hhasSum (z : 𝕜) :
      HasSum (fun n : ℕ ↦ (a n : 𝕜) * z ^ n) (NormedSpace.exp z - z) := by
    refine ((hasSum_factorial_inv_mul_pow z).sub (hasSum_ite_eq (1 : ℕ) z)).congr_fun fun n ↦ ?_
    by_cases hn : n = 1
    · subst hn
      simp [a]
    · simp [a, hn]
  have hpos := TauCeti.posSemidef_powerSeriesKernel ha hK
    (fun x y ↦ (hhasSum (K x y)).summable)
  have heq : TauCeti.powerSeriesKernel a K = fun x y ↦ NormedSpace.exp (K x y) - K x y := by
    ext x y
    exact (hhasSum (K x y)).tsum_eq
  exact heq ▸ hpos

/-- Entrywise application of `Real.exp` preserves positive semidefiniteness of a real kernel. -/
theorem real_exp {K : X → X → ℝ} (hK : Matrix.PosSemidef K) :
    Matrix.PosSemidef fun x y ↦ Real.exp (K x y) := by
  simpa [Real.exp_eq_exp_ℝ] using hK.exp

/-- Entrywise application of `Complex.exp` preserves positive semidefiniteness of a complex
kernel. -/
theorem complex_exp {K : X → X → ℂ} (hK : Matrix.PosSemidef K) :
    Matrix.PosSemidef fun x y ↦ Complex.exp (K x y) := by
  simpa [Complex.exp_eq_exp_ℂ] using hK.exp

/-- Entrywise application of `Complex.cosh` preserves positive semidefiniteness of a complex
kernel. -/
theorem complex_cosh {K : X → X → ℂ} (hK : Matrix.PosSemidef K) :
    Matrix.PosSemidef fun x y ↦ Complex.cosh (K x y) := by
  have hhasSum (z : ℂ) :
      HasSum (fun n : ℕ ↦ ((((2 * n).factorial : ℝ)⁻¹ : ℝ) : ℂ) * (z ^ 2) ^ n)
        (Complex.cosh z) := by
    refine (Complex.hasSum_cosh z).congr_fun fun n ↦ ?_
    rw [div_eq_inv_mul, ← pow_mul]
    push_cast
    rfl
  have hpos := TauCeti.posSemidef_powerSeriesKernel
    (a := fun n : ℕ ↦ ((2 * n).factorial : ℝ)⁻¹)
    (fun n ↦ by positivity) (hK.hadamard_pow 2)
    (fun x y ↦ (hhasSum (K x y)).summable)
  have heq : TauCeti.powerSeriesKernel (fun n : ℕ ↦ ((2 * n).factorial : ℝ)⁻¹)
      (fun a b ↦ K a b ^ 2) = fun x y ↦ Complex.cosh (K x y) := by
    ext x y
    exact (hhasSum (K x y)).tsum_eq
  exact heq ▸ hpos

/-- Entrywise application of `Real.cosh` preserves positive semidefiniteness of a real kernel. -/
theorem real_cosh {K : X → X → ℝ} (hK : Matrix.PosSemidef K) :
    Matrix.PosSemidef fun x y ↦ Real.cosh (K x y) := by
  rw [← Matrix.posSemidef_ofReal_iff (𝕜 := ℂ)]
  simpa [Complex.ofReal_cosh] using (Matrix.posSemidef_ofReal_iff (𝕜 := ℂ).mpr hK).complex_cosh

/-- Entrywise application of `Complex.sinh` preserves positive semidefiniteness of a complex
kernel. -/
theorem complex_sinh {K : X → X → ℂ} (hK : Matrix.PosSemidef K) :
    Matrix.PosSemidef fun x y ↦ Complex.sinh (K x y) := by
  refine Matrix.PosSemidef.of_forall_tendsto (l := atTop)
    (K := fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      (((2 * n + 1).factorial : ℝ)⁻¹ : ℝ) • fun x y ↦ K x y ^ (2 * n + 1))
    (fun N ↦ Matrix.posSemidef_sum (Finset.range N) fun n _ ↦
      (hK.hadamard_pow (2 * n + 1)).smul (α := ℝ) (by positivity))
    fun x y ↦ ?_
  have heq : (fun N : ℕ ↦ (∑ n ∈ Finset.range N,
      (((2 * n + 1).factorial : ℝ)⁻¹ : ℝ) • fun x y ↦ K x y ^ (2 * n + 1)) x y) =
      fun N : ℕ ↦ ∑ n ∈ Finset.range N, K x y ^ (2 * n + 1) / (2 * n + 1).factorial := by
    ext N
    simp [Finset.sum_apply, Complex.real_smul, div_eq_inv_mul]
  rw [heq]
  exact (Complex.hasSum_sinh (K x y)).tendsto_sum_nat

/-- Entrywise application of `Real.sinh` preserves positive semidefiniteness of a real kernel. -/
theorem real_sinh {K : X → X → ℝ} (hK : Matrix.PosSemidef K) :
    Matrix.PosSemidef fun x y ↦ Real.sinh (K x y) := by
  rw [← Matrix.posSemidef_ofReal_iff (𝕜 := ℂ)]
  simpa [Complex.ofReal_sinh] using (Matrix.posSemidef_ofReal_iff (𝕜 := ℂ).mpr hK).complex_sinh

end ExpHyperbolic

section Resolvent

variable {X 𝕜 : Type*} [RCLike 𝕜] {K : X → X → 𝕜} {r : ℝ}

/-- If `K : X → X → 𝕜` is positive semidefinite and `RCLike.re (K x x) ≤ r` with `r < 1`, then
`1 - K x y ≠ 0` for all `x, y : X`. -/
theorem one_sub_ne_zero_of_re_diag_le (hK : Matrix.PosSemidef K) (hr : r < 1)
    (hdiag : ∀ x, RCLike.re (K x x) ≤ r) (x y : X) :
    1 - K x y ≠ 0 := by
  refine sub_ne_zero.mpr fun h ↦ ?_
  have hnorm : ‖K x y‖ < 1 := (hK.norm_le_of_re_diag_le hdiag x y).trans_lt hr
  rw [← h, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

/-- If `K : X → X → 𝕜` is positive semidefinite and `RCLike.re (K x x) ≤ r` with `r < 1`, then the
geometric resolvent kernel `(x, y) ↦ (1 - K x y)⁻¹` is positive semidefinite. -/
theorem inv_one_sub (hK : Matrix.PosSemidef K) (hr : r < 1)
    (hdiag : ∀ x, RCLike.re (K x x) ≤ r) :
    Matrix.PosSemidef fun x y ↦ (1 - K x y)⁻¹ := by
  let R : ℝ := max r 0
  have hR1 : R < 1 := max_lt hr zero_lt_one
  have hdiagR (x : X) : RCLike.re (K x x) ≤ R := (hdiag x).trans (le_max_left r 0)
  have hRsum : Summable fun n : ℕ ↦ (1 : ℝ) * R ^ n := by
    simpa using summable_geometric_of_lt_one (le_max_right r 0) hR1
  have hpos := TauCeti.posSemidef_powerSeriesKernel_of_re_diag_le
    (a := fun _ ↦ 1) (fun _ ↦ zero_le_one) hK hdiagR hRsum
  have heq : TauCeti.powerSeriesKernel (fun _ ↦ 1) K = fun x y ↦ (1 - K x y)⁻¹ := by
    ext x y
    have hnorm : ‖K x y‖ < 1 := (hK.norm_le_of_re_diag_le hdiag x y).trans_lt hr
    simpa [TauCeti.powerSeriesKernel] using tsum_geometric_of_norm_lt_one hnorm
  exact heq ▸ hpos

end Resolvent

end Matrix.PosSemidef

namespace TauCeti

section FunctionExpHyperbolic

variable {M G V : Type*} [AddMonoid M] [StarAddMonoid M] [AddCommGroup G] [AddCommGroup V]

/-- Composition with `Complex.exp` preserves positive definiteness on an involutive additive
monoid. -/
theorem IsPositiveDefinite.exp {F : M → ℂ} (hF : IsPositiveDefinite F) :
    IsPositiveDefinite fun x ↦ Complex.exp (F x) :=
  IsPositiveDefinite.of_posSemidef hF.posSemidef.complex_exp

/-- Composition with `Complex.cosh` preserves positive definiteness on an involutive additive
monoid. -/
theorem IsPositiveDefinite.cosh {F : M → ℂ} (hF : IsPositiveDefinite F) :
    IsPositiveDefinite fun x ↦ Complex.cosh (F x) :=
  IsPositiveDefinite.of_posSemidef hF.posSemidef.complex_cosh

/-- Composition with `Complex.sinh` preserves positive definiteness on an involutive additive
monoid. -/
theorem IsPositiveDefinite.sinh {F : M → ℂ} (hF : IsPositiveDefinite F) :
    IsPositiveDefinite fun x ↦ Complex.sinh (F x) :=
  IsPositiveDefinite.of_posSemidef hF.posSemidef.complex_sinh

/-- Composition with `Complex.exp` preserves difference-positive-definiteness on an additive
commutative group. -/
theorem IsPositiveDefiniteSub.exp {F : G → ℂ} (hF : IsPositiveDefiniteSub F) :
    IsPositiveDefiniteSub fun x ↦ Complex.exp (F x) :=
  IsPositiveDefiniteSub.of_posSemidef hF.posSemidef.complex_exp

/-- Composition with `Complex.cosh` preserves difference-positive-definiteness on an additive
commutative group. -/
theorem IsPositiveDefiniteSub.cosh {F : G → ℂ} (hF : IsPositiveDefiniteSub F) :
    IsPositiveDefiniteSub fun x ↦ Complex.cosh (F x) :=
  IsPositiveDefiniteSub.of_posSemidef hF.posSemidef.complex_cosh

/-- Composition with `Complex.sinh` preserves difference-positive-definiteness on an additive
commutative group. -/
theorem IsPositiveDefiniteSub.sinh {F : G → ℂ} (hF : IsPositiveDefiniteSub F) :
    IsPositiveDefiniteSub fun x ↦ Complex.sinh (F x) :=
  IsPositiveDefiniteSub.of_posSemidef hF.posSemidef.complex_sinh

/-- Composition with `Complex.exp` preserves semigroup-group positive definiteness on
`ℝ≥0 × V`. -/
theorem IsSemigroupGroupPD.exp {F : ℝ≥0 × V → ℂ} (hF : IsSemigroupGroupPD F) :
    IsSemigroupGroupPD fun x ↦ Complex.exp (F x) :=
  IsSemigroupGroupPD.of_posSemidef hF.posSemidef.complex_exp

/-- Composition with `Complex.cosh` preserves semigroup-group positive definiteness on
`ℝ≥0 × V`. -/
theorem IsSemigroupGroupPD.cosh {F : ℝ≥0 × V → ℂ} (hF : IsSemigroupGroupPD F) :
    IsSemigroupGroupPD fun x ↦ Complex.cosh (F x) :=
  IsSemigroupGroupPD.of_posSemidef hF.posSemidef.complex_cosh

/-- Composition with `Complex.sinh` preserves semigroup-group positive definiteness on
`ℝ≥0 × V`. -/
theorem IsSemigroupGroupPD.sinh {F : ℝ≥0 × V → ℂ} (hF : IsSemigroupGroupPD F) :
    IsSemigroupGroupPD fun x ↦ Complex.sinh (F x) :=
  IsSemigroupGroupPD.of_posSemidef hF.posSemidef.complex_sinh

/-- **Compound-Poisson closure.** For any difference-positive-definite function `F : G → ℂ` and any
`t ≥ 0`, the function `x ↦ Complex.exp ((t : ℂ) * (F x - F 0))` is difference-positive-definite on
`G`. -/
theorem IsPositiveDefiniteSub.compoundPoisson {F : G → ℂ} {t : ℝ}
    (hF : IsPositiveDefiniteSub F) (ht : 0 ≤ t) :
    IsPositiveDefiniteSub fun x ↦ Complex.exp ((t : ℂ) * (F x - F 0)) := by
  have ht' : (0 : ℂ) ≤ (t : ℂ) := RCLike.ofReal_nonneg.mpr ht
  have hscale : (0 : ℂ) ≤ Complex.exp (-(t : ℂ) * F 0) := by
    rw [hF.map_zero_eq_ofReal_re]
    have heq : (-(t : ℂ) * ((F 0).re : ℂ)) = ((-t * (F 0).re : ℝ) : ℂ) := by push_cast; ring
    rw [heq, ← Complex.ofReal_exp]
    exact RCLike.ofReal_nonneg.mpr (Real.exp_nonneg _)
  have hprod := ((hF.const_mul ht').exp).const_mul hscale
  have hfun : (fun x ↦ Complex.exp (-(t : ℂ) * F 0) * Complex.exp ((t : ℂ) * F x)) =
      fun x ↦ Complex.exp ((t : ℂ) * (F x - F 0)) := by
    ext x
    rw [← Complex.exp_add]
    congr 1
    ring
  exact hfun ▸ hprod

/-- The compound-Poisson function `x ↦ Complex.exp ((t : ℂ) * (F x - F 0))` takes the value `1` at
`0`. -/
theorem IsPositiveDefiniteSub.compoundPoisson_apply_zero (F : G → ℂ) (t : ℝ) :
    (fun x ↦ Complex.exp ((t : ℂ) * (F x - F 0))) 0 = 1 := by
  simp

/-- For any difference-positive-definite function `F : G → ℂ` and `t ≥ 0`, the compound-Poisson
function satisfies `‖Complex.exp ((t : ℂ) * (F x - F 0))‖ ≤ 1` for all `x : G`. -/
theorem IsPositiveDefiniteSub.norm_compoundPoisson_le_one {F : G → ℂ} {t : ℝ}
    (hF : IsPositiveDefiniteSub F) (ht : 0 ≤ t) (x : G) :
    ‖Complex.exp ((t : ℂ) * (F x - F 0))‖ ≤ 1 := by
  simpa using (hF.compoundPoisson ht).norm_apply_le_map_zero_re x

end FunctionExpHyperbolic

section DruryArvesonPosSemidef

variable (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- For every inner-product space `E` over `𝕜`, the Drury--Arveson kernel
`druryArvesonKernel 𝕜 (x, y) = (1 - ⟪x, y⟫_𝕜)⁻¹` is positive semidefinite on the open unit ball
`Metric.ball (0 : E) 1`. -/
theorem posSemidef_druryArvesonKernel :
    Matrix.PosSemidef (druryArvesonKernel 𝕜 (E := E)) := by
  refine Matrix.posSemidef_iff_submatrix_finset.mpr fun s ↦ ?_
  let G : s → s → 𝕜 := fun i j ↦ ⟪(i.val : E), (j.val : E)⟫_𝕜
  have hG : Matrix.PosSemidef G :=
    Matrix.posSemidef_gram 𝕜 (fun i : s ↦ (i.val : E))
  let r : ℝ := if hs : s.Nonempty then s.sup' hs (fun x ↦ ‖(x : E)‖ ^ 2) else 0
  have hr : r < 1 := by
    dsimp [r]
    split_ifs with hs
    · rw [Finset.sup'_lt_iff]
      intro x _
      have hx : ‖(x : E)‖ < 1 := mem_ball_zero_iff.mp x.property
      nlinarith [norm_nonneg (x : E)]
    · exact zero_lt_one
  have hdiag (i : s) : RCLike.re (G i i) ≤ r := by
    have hs : s.Nonempty := ⟨i.val, i.property⟩
    have hre : RCLike.re (G i i) = ‖(i.val : E)‖ ^ 2 := by
      simp [G, inner_self_eq_norm_sq_to_K]
    rw [hre]
    dsimp [r]
    rw [dite_eq_left_of_eq_true (eq_true hs)]
    exact Finset.le_sup' (fun x : Metric.ball (0 : E) 1 ↦ ‖(x : E)‖ ^ 2) i.property
  exact hG.inv_one_sub hr hdiag

end DruryArvesonPosSemidef

/-! ### Sharpness of coefficient nonnegativity -/

section Sharpness

/-- On `ℝ`, the exponential inner-product kernel `(x, y) ↦ Real.exp (x * y)` is positive
semidefinite. -/
theorem posSemidef_real_exp_mul :
    Matrix.PosSemidef fun x y : ℝ ↦ Real.exp (x * y) := by
  have h1 : Matrix.PosSemidef fun x y : ℝ ↦ x * y := by
    refine TauCeti.posSemidef_iff_finite_sum.{0, 0, 0}.mpr
      ⟨fun a b ↦ by simp [mul_comm], fun v c ↦ ?_⟩
    have hsq : ∑ i, ∑ j, star (c i) * (v i * v j) * c j = (∑ i, c i * v i) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [star_trivial]
      ring
    rw [hsq]
    exact sq_nonneg _
  exact h1.real_exp

/-- For `x, y ∈ Set.Ioo (-1 : ℝ) 1`, the denominator `1 - x * y` of the one-dimensional Szegő
kernel is nonzero. -/
theorem one_sub_mul_ne_zero_of_mem_Ioo (x y : Set.Ioo (-1 : ℝ) 1) :
    1 - (x : ℝ) * (y : ℝ) ≠ 0 := by
  have h := one_sub_inner_ne_zero_of_mem_ball ℝ
    ⟨(x : ℝ), by simp [Real.ball_eq_Ioo]⟩
    ⟨(y : ℝ), by simp [Real.ball_eq_Ioo]⟩
  simpa [mul_comm] using h

/-- On `Set.Ioo (-1 : ℝ) 1`, the one-dimensional Szegő kernel `(x, y) ↦ (1 - x * y)⁻¹` is positive
semidefinite. -/
theorem posSemidef_inv_one_sub_mul_Ioo :
    Matrix.PosSemidef fun x y : Set.Ioo (-1 : ℝ) 1 ↦ (1 - (x : ℝ) * (y : ℝ))⁻¹ := by
  let ι : Set.Ioo (-1 : ℝ) 1 → Metric.ball (0 : ℝ) 1 :=
    fun x ↦ ⟨(x : ℝ), by simp [Real.ball_eq_Ioo]⟩
  have h := (posSemidef_druryArvesonKernel ℝ (E := ℝ)).submatrix ι
  have heq : Matrix.submatrix (Matrix.of (druryArvesonKernel ℝ (E := ℝ))) ι ι =
      fun x y : Set.Ioo (-1 : ℝ) 1 ↦ (1 - (x : ℝ) * (y : ℝ))⁻¹ := by
    ext x y
    rw [Matrix.submatrix_apply, Matrix.of_apply, druryArvesonKernel_def]
    simp [ι, mul_comm]
  exact heq ▸ h

/-- On `ℝ`, the kernel `(x, y) ↦ Real.cos (x * y)` is not positive semidefinite, witnessing the
sharpness of coefficient nonnegativity in `TauCeti.posSemidef_powerSeriesKernel`. -/
theorem not_posSemidef_real_cos_mul :
    ¬ Matrix.PosSemidef fun x y : ℝ ↦ Real.cos (x * y) := by
  intro h
  have hsum := (posSemidef_iff_finite_sum.mp h).2 ![0, Real.sqrt Real.pi] ![1, -1]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial,
    zero_mul, mul_zero, Real.cos_zero, Real.mul_self_sqrt Real.pi_pos.le, Real.cos_pi] at hsum
  linarith

end Sharpness

end TauCeti
