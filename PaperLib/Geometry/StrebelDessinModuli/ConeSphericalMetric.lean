module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.FubiniStudy
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius

/-!
# Cone Spherical Metrics on the Riemann Sphere

Foundations (under standard Lean axioms) for constant-curvature `+1` cone spherical metrics on
`OnePoint ℂ` (built
directly on `OnePoint.fubiniStudyDensity` and the canonical `GL (Fin 2) ℂ` Möbius action from
`TauCeti`), conical divisors, and the Euclidean Laplacian pullback calculus.

## Main declarations

* `strebelConeDivisor`, `fourThreePiDivisor`, `pullbackDivisor`: conical divisors and pullback.
* `roundSphereDensity`, `complexLaplacian`: spherical density (`4π · OnePoint.fubiniStudyDensity`)
  and Euclidean Laplacian on `ℂ`, with its holomorphic pullback law.
* `ConeSphericalMetric`, `ConeSphericalMetric.pullback`, `IsMobiusEquivConeMetric`: constant
  curvature `+1` cone spherical metrics, their topology, and their `GL (Fin 2) ℂ` Möbius action.
-/

public noncomputable section

open Complex Filter Function Matrix OnePoint Set Topology
open scoped MatrixGroups

namespace TauCeti.RiemannSurface

/-! ### 1. Conical divisors on `OnePoint ℂ` -/

/-- The conical divisor `∑ p ∈ P, (L p - 1)[p] + ∑ z ∈ Z, (m z / 2)[z]` on `OnePoint ℂ`. -/
@[expose] def strebelConeDivisor (P : Finset (OnePoint ℂ)) (L : OnePoint ℂ → ℝ)
    (Z : Finset (OnePoint ℂ)) (m : OnePoint ℂ → ℕ) : OnePoint ℂ →₀ ℝ :=
  ∑ p ∈ P, Finsupp.single p (L p - 1) + ∑ z ∈ Z, Finsupp.single z ((m z : ℝ) / 2)

/-- Definitional unfolding of `strebelConeDivisor`. -/
lemma strebelConeDivisor_def (P : Finset (OnePoint ℂ)) (L : OnePoint ℂ → ℝ)
    (Z : Finset (OnePoint ℂ)) (m : OnePoint ℂ → ℕ) :
    strebelConeDivisor P L Z m =
      ∑ p ∈ P, Finsupp.single p (L p - 1) + ∑ z ∈ Z, Finsupp.single z ((m z : ℝ) / 2) := rfl

/-- Pointwise evaluation of `strebelConeDivisor` as a sum over `P` and `Z`. -/
lemma strebelConeDivisor_apply (P : Finset (OnePoint ℂ)) (L : OnePoint ℂ → ℝ)
    (Z : Finset (OnePoint ℂ)) (m : OnePoint ℂ → ℕ) (x : OnePoint ℂ) :
    strebelConeDivisor P L Z m x =
      (∑ p ∈ P, Finsupp.single p (L p - 1) x) +
        (∑ z ∈ Z, Finsupp.single z ((m z : ℝ) / 2) x) := by
  change (FunLike.evalAddMonoidHom (OnePoint ℂ →₀ ℝ) x) (strebelConeDivisor P L Z m) = _
  rw [strebelConeDivisor_def, map_add, map_sum, map_sum]; rfl

/-- The conical divisor `∑ z ∈ S, (1 / 2)[z]` (cone angle `3π` at each `z ∈ S`). -/
@[expose] def fourThreePiDivisor (S : Finset (OnePoint ℂ)) : OnePoint ℂ →₀ ℝ :=
  ∑ z ∈ S, Finsupp.single z (1 / 2 : ℝ)

/-- Definitional unfolding of `fourThreePiDivisor`. -/
lemma fourThreePiDivisor_def (S : Finset (OnePoint ℂ)) :
    fourThreePiDivisor S = ∑ z ∈ S, Finsupp.single z (1 / 2 : ℝ) := rfl

/-- Value of `fourThreePiDivisor S` at a point `x ∈ S`. -/
lemma fourThreePiDivisor_apply_of_mem {S : Finset (OnePoint ℂ)} {x : OnePoint ℂ} (hx : x ∈ S) :
    fourThreePiDivisor S x = 1 / 2 := by
  classical
  change (FunLike.evalAddMonoidHom (OnePoint ℂ →₀ ℝ) x) (fourThreePiDivisor S) = _
  rw [fourThreePiDivisor_def, map_sum]; simp [Finsupp.single_apply, hx]

/-- Value of `fourThreePiDivisor S` at a point `x ∉ S`. -/
lemma fourThreePiDivisor_apply_of_notMem {S : Finset (OnePoint ℂ)} {x : OnePoint ℂ} (hx : x ∉ S) :
    fourThreePiDivisor S x = 0 := by
  classical
  change (FunLike.evalAddMonoidHom (OnePoint ℂ →₀ ℝ) x) (fourThreePiDivisor S) = _
  rw [fourThreePiDivisor_def, map_sum]; simp [Finsupp.single_apply, hx]

/-- The support of `fourThreePiDivisor S` is `S`. -/
@[simp] lemma support_fourThreePiDivisor (S : Finset (OnePoint ℂ)) :
    (fourThreePiDivisor S).support = S := by
  ext x; by_cases hx : x ∈ S <;>
    simp [Finsupp.mem_support_iff, fourThreePiDivisor_apply_of_mem,
      fourThreePiDivisor_apply_of_notMem, hx]

/-- When `L = 1` on `P` and `m = 1` on `Z`, `strebelConeDivisor P L Z m = fourThreePiDivisor Z`. -/
theorem strebelConeDivisor_eq_fourThreePiDivisor {P Z : Finset (OnePoint ℂ)}
    {L : OnePoint ℂ → ℝ} {m : OnePoint ℂ → ℕ}
    (hL : ∀ p ∈ P, L p = 1) (hm : ∀ z ∈ Z, m z = 1) :
    strebelConeDivisor P L Z m = fourThreePiDivisor Z := by
  rw [strebelConeDivisor_def, fourThreePiDivisor_def,
    Finset.sum_eq_zero fun p hp ↦ by simp [hL p hp], zero_add]
  exact Finset.sum_congr rfl fun z hz ↦ by simp [hm z hz]

/-- Pullback of a real divisor on `OnePoint ℂ` along `e : OnePoint ℂ ≃ OnePoint ℂ`. -/
@[expose] def pullbackDivisor (e : OnePoint ℂ ≃ OnePoint ℂ) (D : OnePoint ℂ →₀ ℝ) :
    OnePoint ℂ →₀ ℝ := Finsupp.equivMapDomain e.symm D

/-- Definitional unfolding of `pullbackDivisor`. -/
lemma pullbackDivisor_def (e : OnePoint ℂ ≃ OnePoint ℂ) (D : OnePoint ℂ →₀ ℝ) :
    pullbackDivisor e D = Finsupp.equivMapDomain e.symm D := rfl

/-- Pointwise evaluation of `pullbackDivisor`. -/
@[simp] lemma pullbackDivisor_apply (e : OnePoint ℂ ≃ OnePoint ℂ) (D : OnePoint ℂ →₀ ℝ)
    (x : OnePoint ℂ) : pullbackDivisor e D x = D (e x) := by
  rw [pullbackDivisor_def, Finsupp.equivMapDomain_apply, Equiv.symm_symm]

/-- Membership in the support of `pullbackDivisor e D`. -/
lemma mem_support_pullbackDivisor_iff (e : OnePoint ℂ ≃ OnePoint ℂ) (D : OnePoint ℂ →₀ ℝ)
    (x : OnePoint ℂ) : x ∈ (pullbackDivisor e D).support ↔ e x ∈ D.support := by
  simp [Finsupp.mem_support_iff]

/-- The support of `pullbackDivisor e D` is the image of `D.support` under `e.symm`. -/
lemma support_pullbackDivisor (e : OnePoint ℂ ≃ OnePoint ℂ) (D : OnePoint ℂ →₀ ℝ) :
    (pullbackDivisor e D).support = D.support.map e.symm.toEmbedding := by ext x; simp

/-- Pulling back a divisor along the identity equivalence fixes it. -/
@[simp] lemma pullbackDivisor_refl (D : OnePoint ℂ →₀ ℝ) :
    pullbackDivisor (Equiv.refl (OnePoint ℂ)) D = D := by ext x; simp

/-- Pulling back a divisor is contravariant under composition of bijections. -/
@[simp] lemma pullbackDivisor_trans (e₁ e₂ : OnePoint ℂ ≃ OnePoint ℂ) (D : OnePoint ℂ →₀ ℝ) :
    pullbackDivisor (e₁.trans e₂) D = pullbackDivisor e₁ (pullbackDivisor e₂ D) := by ext x; simp

/-- Pullback of `fourThreePiDivisor S` along a bijection `e`. -/
lemma pullbackDivisor_fourThreePiDivisor (e : OnePoint ℂ ≃ OnePoint ℂ) (S : Finset (OnePoint ℂ)) :
    pullbackDivisor e (fourThreePiDivisor S) = fourThreePiDivisor (S.map e.symm.toEmbedding) := by
  ext x; by_cases hx : e x ∈ S
  · rw [pullbackDivisor_apply, fourThreePiDivisor_apply_of_mem hx,
      fourThreePiDivisor_apply_of_mem (Finset.mem_map.mpr ⟨e x, hx, by simp⟩)]
  · have hx' : x ∉ S.map e.symm.toEmbedding := fun h ↦ by
      rcases Finset.mem_map.mp h with ⟨y, hy, hyx⟩; exact hx (by simpa [← hyx] using hy)
    rw [pullbackDivisor_apply, fourThreePiDivisor_apply_of_notMem hx,
      fourThreePiDivisor_apply_of_notMem hx']

/-- Pullback of `strebelConeDivisor` along a bijection `e`. -/
lemma pullbackDivisor_strebelConeDivisor (e : OnePoint ℂ ≃ OnePoint ℂ)
    (P : Finset (OnePoint ℂ)) (L : OnePoint ℂ → ℝ) (Z : Finset (OnePoint ℂ)) (m : OnePoint ℂ → ℕ) :
    pullbackDivisor e (strebelConeDivisor P L Z m) =
      strebelConeDivisor (P.map e.symm.toEmbedding) (L ∘ e)
        (Z.map e.symm.toEmbedding) (m ∘ e) := by
  classical
  ext x; rw [pullbackDivisor_apply, strebelConeDivisor_apply, strebelConeDivisor_apply]
  have hsum (S : Finset (OnePoint ℂ)) (f : OnePoint ℂ → ℝ) :
      ∑ y ∈ S.map e.symm.toEmbedding, Finsupp.single y (f (e y)) x =
        ∑ y ∈ S, Finsupp.single y (f y) (e x) := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun y _ ↦ by simp [Finsupp.single_apply, Equiv.eq_symm_apply]
  dsimp only [Function.comp_def]
  rw [hsum P (fun y ↦ L y - 1), hsum Z (fun y ↦ (m y : ℝ) / 2)]

/-! ### 2. Unit-curvature spherical density and the Euclidean Laplacian on `ℂ` -/

/-- The standard unit-curvature spherical metric density `4 / (1 + ‖z‖²)²` on `ℂ`. -/
@[expose] def roundSphereDensity (z : ℂ) : ℝ := 4 / (1 + ‖z‖ ^ 2) ^ 2

/-- Definitional unfolding of `roundSphereDensity`. -/
lemma roundSphereDensity_def (z : ℂ) : roundSphereDensity z = 4 / (1 + ‖z‖ ^ 2) ^ 2 := rfl

/-- `roundSphereDensity` is `4π` times `TauCeti`'s canonical `OnePoint.fubiniStudyDensity`. -/
theorem roundSphereDensity_eq_fubiniStudyDensity (z : ℂ) :
    roundSphereDensity z = 4 * Real.pi * OnePoint.fubiniStudyDensity z := by
  rw [roundSphereDensity_def, OnePoint.fubiniStudyDensity_def]; have := Real.pi_ne_zero; field_simp

/-- Value of `roundSphereDensity` at the origin. -/
@[simp] lemma roundSphereDensity_zero : roundSphereDensity 0 = 4 := by simp [roundSphereDensity_def]

/-- `roundSphereDensity` is strictly positive everywhere on `ℂ`. -/
lemma roundSphereDensity_pos (z : ℂ) : 0 < roundSphereDensity z := by
  rw [roundSphereDensity_def]; positivity

/-- `roundSphereDensity` is smooth on `ℂ`. -/
lemma contDiff_roundSphereDensity {n : WithTop ℕ∞} : ContDiff ℝ n roundSphereDensity := by
  rw [show roundSphereDensity = fun z ↦ 4 * Real.pi * OnePoint.fubiniStudyDensity z from
    funext roundSphereDensity_eq_fubiniStudyDensity]
  exact contDiff_const.mul OnePoint.contDiff_fubiniStudyDensity

/-- Transformation law of `roundSphereDensity` under inversion `z ↦ z⁻¹`. -/
lemma roundSphereDensity_inv {z : ℂ} (hz : z ≠ 0) :
    roundSphereDensity z⁻¹ = ‖z‖ ^ 4 * roundSphereDensity z := by
  rw [roundSphereDensity_eq_fubiniStudyDensity, roundSphereDensity_eq_fubiniStudyDensity,
    OnePoint.fubiniStudyDensity_inv hz]; ring

/-- The two-dimensional Euclidean Laplacian `Δ u = ∂²u/∂x² + ∂²u/∂y²` on `ℂ`. -/
@[expose] def complexLaplacian (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  deriv (fun x : ℝ ↦ deriv (fun t : ℝ ↦ u (t + z.im * Complex.I)) x) z.re +
    deriv (fun y : ℝ ↦ deriv (fun t : ℝ ↦ u (z.re + t * Complex.I)) y) z.im

/-- Definitional unfolding of `complexLaplacian`. -/
lemma complexLaplacian_def (u : ℂ → ℝ) (z : ℂ) :
    complexLaplacian u z =
      deriv (fun x : ℝ ↦ deriv (fun t : ℝ ↦ u (t + z.im * Complex.I)) x) z.re +
        deriv (fun y : ℝ ↦ deriv (fun t : ℝ ↦ u (z.re + t * Complex.I)) y) z.im := rfl

/-- `complexLaplacian` depends only on the germ of `u` at `z`. -/
lemma complexLaplacian_congr {u v : ℂ → ℝ} {z : ℂ} (h : u =ᶠ[𝓝 z] v) :
    complexLaplacian u z = complexLaplacian v z := by
  obtain ⟨U, hUsub, hUopen, hzU⟩ := mem_nhds_iff.mp h
  have hdir (f : ℝ → ℂ) {a : ℝ} (hf : Continuous f) (hfa : f a = z) :
      deriv (fun x : ℝ ↦ deriv (fun t : ℝ ↦ u (f t)) x) a =
        deriv (fun x : ℝ ↦ deriv (fun t : ℝ ↦ v (f t)) x) a := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [(hUopen.preimage hf).mem_nhds (by simpa [hfa] using hzU)] with x hxU
    exact Filter.EventuallyEq.deriv_eq <|
      Filter.Eventually.mono ((hUopen.preimage hf).mem_nhds hxU) fun _ ht ↦ hUsub ht
  rw [complexLaplacian_def, complexLaplacian_def,
    hdir (fun t : ℝ ↦ (t : ℂ) + z.im * Complex.I) (by fun_prop) (Complex.re_add_im z),
    hdir (fun t : ℝ ↦ (z.re : ℂ) + (t : ℂ) * Complex.I) (by fun_prop) (Complex.re_add_im z)]

/-- On any `C²` function `u : ℂ → ℝ` at `z`, `complexLaplacian u z` is the trace of `D²u(z)`. -/
lemma complexLaplacian_eq_sndFDeriv {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    complexLaplacian u z =
      fderiv ℝ (fderiv ℝ u) z 1 1 + fderiv ℝ (fderiv ℝ u) z Complex.I Complex.I := by
  have hu_ev : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ u w :=
    (hu.eventually (by simp)).mono fun _ hw ↦ hw.differentiableAt (by simp)
  have hfd := ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hdir (f : ℝ → ℂ) {a : ℝ} {e : ℂ} (hf : ∀ x, HasDerivAt f e x) (hfa : f a = z) :
      deriv (fun x : ℝ ↦ deriv (fun t : ℝ ↦ u (f t)) x) a = fderiv ℝ (fderiv ℝ u) z e e := by
    have h1 : (fun x : ℝ ↦ deriv (fun t : ℝ ↦ u (f t)) x) =ᶠ[𝓝 a]
        fun x : ℝ ↦ fderiv ℝ u (f x) e := by
      filter_upwards [(hf a).continuousAt.eventually (by simpa [hfa] using hu_ev)] with x hx
      exact (hx.hasFDerivAt.comp_hasDerivAt x (hf x)).deriv
    have hd : HasDerivAt (fun x : ℝ ↦ fderiv ℝ u (f x) e) (fderiv ℝ (fderiv ℝ u) z e e) a := by
      simpa [hfa] using ((by simpa [hfa] using hfd :
        HasFDerivAt (fderiv ℝ u) _ (f a)).comp_hasDerivAt a (hf a)).clm_apply
        (hasDerivAt_const a e)
    rw [h1.deriv_eq, hd.deriv]
  rw [complexLaplacian_def,
    hdir (fun t : ℝ ↦ (t : ℂ) + z.im * Complex.I) (fun x ↦ by
      simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := x)).add_const
        (z.im * Complex.I))
      (Complex.re_add_im z),
    hdir (fun t : ℝ ↦ (z.re : ℂ) + (t : ℂ) * Complex.I) (fun y ↦ by
      simpa using ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := y)).mul_const
        Complex.I).const_add (z.re : ℂ)) (Complex.re_add_im z)]

/-- The Laplacian of a sum of `C²` functions is the sum of their Laplacians. -/
lemma complexLaplacian_add {u v : ℂ → ℝ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z) :
    complexLaplacian (fun w ↦ u w + v w) z = complexLaplacian u z + complexLaplacian v z := by
  rw [complexLaplacian_eq_sndFDeriv (hu.add hv), complexLaplacian_eq_sndFDeriv hu,
    complexLaplacian_eq_sndFDeriv hv]
  have h1 : fderiv ℝ (fun w ↦ u w + v w) =ᶠ[𝓝 z] (fderiv ℝ u + fderiv ℝ v) := by
    filter_upwards [hu.eventually (by simp), hv.eventually (by simp)] with w hwu hwv
    exact fderiv_add (hwu.differentiableAt (by simp)) (hwv.differentiableAt (by simp))
  rw [h1.fderiv_eq, fderiv_add ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))
    ((hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))]
  simp only [add_apply]; ring

/-- The Laplacian commutes with real scalar multiplication on `C²` functions. -/
lemma complexLaplacian_const_mul (c : ℝ) {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    complexLaplacian (fun w ↦ c * u w) z = c * complexLaplacian u z := by
  rw [complexLaplacian_eq_sndFDeriv (contDiffAt_const.mul hu), complexLaplacian_eq_sndFDeriv hu]
  have h1 : fderiv ℝ (fun w ↦ c * u w) =ᶠ[𝓝 z] (c • fderiv ℝ u) :=
    (hu.eventually (by simp)).mono fun _ hwu ↦ fderiv_const_mul (hwu.differentiableAt (by simp)) c
  rw [h1.fderiv_eq,
    fderiv_const_smul ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)) c]
  simp only [smul_apply, smul_eq_mul]; ring

/-- The Laplacian of a constant function vanishes. -/
@[simp] lemma complexLaplacian_const (c : ℝ) (z : ℂ) : complexLaplacian (fun _ ↦ c) z = 0 := by
  simp [complexLaplacian_def]

/-- **Holomorphic pullback law**: for `C²` `u : ℂ → ℝ` and holomorphic `f : ℂ → ℂ`,
`Δ (u ∘ f)(z) = ‖f'(z)‖² · (Δ u)(f(z))`. -/
theorem complexLaplacian_comp_holomorphic {u : ℂ → ℝ} {f : ℂ → ℂ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u (f z)) (hf : ContDiffAt ℂ 2 f z) :
    complexLaplacian (fun w ↦ u (f w)) z = ‖deriv f z‖ ^ 2 * complexLaplacian u (f z) := by
  have hf_r : ContDiffAt ℝ 2 f z := hf.restrict_scalars ℝ
  have hcomp : ContDiffAt ℝ 2 (fun w ↦ u (f w)) z := hu.comp z hf_r
  rw [complexLaplacian_eq_sndFDeriv hcomp, complexLaplacian_eq_sndFDeriv hu]
  have hfd_f (w : ℂ) (hw : DifferentiableAt ℂ f w) (v : ℂ) : fderiv ℝ f w v = deriv f w * v := by
    rw [(hw.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]; simp [mul_comm]
  have hdf_diff : DifferentiableAt ℂ (deriv f) z := by
    rw [show deriv f = fun w ↦ fderiv ℂ f w 1 from funext fun w ↦ by simp [fderiv_eq_smul_deriv]]
    exact ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).contDiff.contDiffAt.comp z
      (hf.fderiv_right (m := 1) (by norm_num))).differentiableAt (by simp)
  have hdiag (v : ℂ) :
      fderiv ℝ (fderiv ℝ (fun w ↦ u (f w))) z v v =
        fderiv ℝ (fderiv ℝ u) (f z) (deriv f z * v) (deriv f z * v) +
          fderiv ℝ u (f z) (deriv (deriv f) z * (v * v)) := by
    have hev : (fun w ↦ fderiv ℝ (fun x ↦ u (f x)) w v) =ᶠ[𝓝 z]
        fun w ↦ (fderiv ℝ u (f w)) (deriv f w * v) := by
      filter_upwards [hf.eventually (by simp),
        hf_r.continuousAt.eventually (hu.eventually (by simp))] with w hfw huw
      change (fderiv ℝ (u ∘ f) w) v = _
      rw [fderiv_comp w (huw.differentiableAt (by simp))
        ((hfw.differentiableAt (by simp)).restrictScalars ℝ),
        ContinuousLinearMap.comp_apply, hfd_f w (hfw.differentiableAt (by simp)) v]
    have hLHS := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z
      ((hcomp.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
    have hg1 := ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by simp)).hasFDerivAt.comp z (hf_r.differentiableAt (by simp)).hasFDerivAt
    have hap := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) (hLHS.unique ((hg1.clm_apply
      ((hdf_diff.hasDerivAt.mul_const v).hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq hev))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      add_apply, ContinuousLinearMap.flip_apply, hfd_f z (hf.differentiableAt (by simp)) v] at hap
    have hsm : (ContinuousLinearMap.toSpanSingleton ℂ (deriv (deriv f) z * v)).restrictScalars ℝ v =
        deriv (deriv f) z * (v * v) := by simp [smul_eq_mul]; ring
    rw [hsm, add_comm] at hap; exact hap
  rw [hdiag 1, hdiag Complex.I]
  set H := fderiv ℝ (fderiv ℝ u) (f z); set c := deriv f z
  have hsymm : H 1 Complex.I = H Complex.I 1 := hu.isSymmSndFDerivAt (by simp) 1 Complex.I
  have hq (w : ℂ) (a b : ℝ) (hw : w = a • (1 : ℂ) + b • Complex.I) :
      H w w = a ^ 2 * H 1 1 + 2 * a * b * H 1 Complex.I + b ^ 2 * H Complex.I Complex.I := by
    rw [hw]; simp only [map_add, _root_.map_smul, add_apply, smul_apply, smul_eq_mul, hsymm]; ring
  have hlin : fderiv ℝ u (f z) (deriv (deriv f) z * (1 * 1)) +
      fderiv ℝ u (f z) (deriv (deriv f) z * (Complex.I * Complex.I)) = 0 := by
    rw [← map_add, show deriv (deriv f) z * (1 * 1) + deriv (deriv f) z * (Complex.I * Complex.I) =
      0 by rw [Complex.I_mul_I]; ring, map_zero]
  have hnorm : ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hq (c * 1) c.re c.im (by simp [Complex.real_smul, Complex.re_add_im]),
    hq (c * Complex.I) (-c.im) c.re (by apply Complex.ext <;> simp [Complex.real_smul]), hnorm]
  linarith [hlin]

/-- The Euclidean Laplacian of a radial function `w ↦ g (‖w‖²)` is
`4 g'(‖z‖²) + 4 ‖z‖² g''(‖z‖²)`. -/
lemma complexLaplacian_radial {g g' : ℝ → ℝ} {d'' : ℝ} {z : ℂ}
    (hg' : ∀ᶠ r in 𝓝 (‖z‖ ^ 2), HasDerivAt g (g' r) r) (hg'' : HasDerivAt g' d'' (‖z‖ ^ 2)) :
    complexLaplacian (fun w : ℂ ↦ g (‖w‖ ^ 2)) z = 4 * g' (‖z‖ ^ 2) + 4 * ‖z‖ ^ 2 * d'' := by
  have hnorm (a b : ℝ) : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  have hzsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by rw [← hnorm, Complex.re_add_im]
  have hdir (a b : ℝ) (hab : b ^ 2 + a ^ 2 = ‖z‖ ^ 2) :
      deriv (fun x : ℝ ↦ deriv (fun t : ℝ ↦ g (t ^ 2 + a ^ 2)) x) b =
        2 * g' (‖z‖ ^ 2) + 4 * b ^ 2 * d'' := by
    have hsq (x : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 2 + a ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const (a ^ 2)
    have h1 : (fun x : ℝ ↦ deriv (fun t : ℝ ↦ g (t ^ 2 + a ^ 2)) x) =ᶠ[𝓝 b]
        fun x : ℝ ↦ 2 * x * g' (x ^ 2 + a ^ 2) := by
      filter_upwards [(by fun_prop : ContinuousAt (fun x : ℝ ↦ x ^ 2 + a ^ 2) b).eventually
        (by simpa [hab] using hg')] with x hx
      simpa [Function.comp_def, mul_comm] using (hx.comp x (hsq x)).deriv
    have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x * g' (x ^ 2 + a ^ 2))
        (2 * g' (‖z‖ ^ 2) + 4 * b ^ 2 * d'') b := by
      refine ((by simpa using (hasDerivAt_id b).const_mul 2 :
        HasDerivAt (fun x : ℝ ↦ 2 * x) 2 b).mul ((hab.symm ▸ hg'').comp b (hsq b))).congr_deriv ?_
      rw [hab]; ring
    rw [h1.deriv_eq, h2.deriv]
  have hre : (fun t : ℝ ↦ g (‖(t : ℂ) + z.im * Complex.I‖ ^ 2)) =
      fun t : ℝ ↦ g (t ^ 2 + z.im ^ 2) := funext fun t ↦ by rw [hnorm]
  have him : (fun t : ℝ ↦ g (‖(z.re : ℂ) + (t : ℂ) * Complex.I‖ ^ 2)) =
      fun t : ℝ ↦ g (t ^ 2 + z.re ^ 2) := funext fun t ↦ by rw [hnorm, add_comm]
  rw [complexLaplacian_def, hre, him, hdir z.im z.re hzsq, hdir z.re z.im (by rw [add_comm, hzsq])]
  linear_combination 4 * d'' * hzsq

private lemma complexLaplacian_log_add_norm_sq (c : ℝ) {z : ℂ} (hpos : 0 < c + ‖z‖ ^ 2) :
    complexLaplacian (fun w ↦ Real.log (c + ‖w‖ ^ 2)) z = 4 * c / (c + ‖z‖ ^ 2) ^ 2 := by
  have hg' : ∀ᶠ r : ℝ in 𝓝 (‖z‖ ^ 2), HasDerivAt (fun t ↦ Real.log (c + t)) (c + r)⁻¹ r := by
    filter_upwards [(by fun_prop : ContinuousAt (fun r : ℝ ↦ c + r) (‖z‖ ^ 2)).eventually
      (Ioi_mem_nhds hpos)] with r hr
    simpa using ((hasDerivAt_id' r).const_add c).log hr.ne'
  have hg'' : HasDerivAt (fun r : ℝ ↦ (c + r)⁻¹) (-((c + ‖z‖ ^ 2) ^ 2)⁻¹) (‖z‖ ^ 2) :=
    (((by simpa using (hasDerivAt_id' (‖z‖ ^ 2)).const_add c :
      HasDerivAt (fun r : ℝ ↦ c + r) 1 (‖z‖ ^ 2)).inv hpos.ne').congr_deriv
      (by simp [neg_div, one_div]))
  rw [complexLaplacian_radial hg' hg'']; field_simp [hpos.ne']; ring

/-- `log ‖z‖` is harmonic on `ℂ \ {0}`. -/
theorem complexLaplacian_log_norm {z : ℂ} (hz : z ≠ 0) :
    complexLaplacian (fun w ↦ Real.log ‖w‖) z = 0 := by
  have hpos : 0 < 0 + ‖z‖ ^ 2 := by have := norm_pos_iff.mpr hz; positivity
  have hcd : ContDiffAt ℝ 2 (fun w : ℂ ↦ Real.log (0 + ‖w‖ ^ 2)) z :=
    ((contDiff_const.add (contDiff_norm_sq ℝ)).contDiffAt).log hpos.ne'
  have hev : (fun w : ℂ ↦ Real.log ‖w‖) =ᶠ[𝓝 z] fun w ↦ (1 / 2 : ℝ) * Real.log (0 + ‖w‖ ^ 2) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w _; rw [zero_add, Real.log_pow]; ring
  rw [complexLaplacian_congr hev, complexLaplacian_const_mul (1 / 2) hcd,
    complexLaplacian_log_add_norm_sq 0 hpos]; ring

/-- `roundSphereDensity` satisfies the constant-curvature `+1` Liouville equation
`Δ log ρ = -2 ρ`. -/
theorem complexLaplacian_log_roundSphereDensity (z : ℂ) :
    complexLaplacian (fun w ↦ Real.log (roundSphereDensity w)) z = -2 * roundSphereDensity z := by
  have hpos : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have hcd : ContDiffAt ℝ 2 (fun w : ℂ ↦ Real.log (1 + ‖w‖ ^ 2)) z :=
    ((contDiff_const.add (contDiff_norm_sq ℝ)).contDiffAt).log hpos.ne'
  have heq : (fun w : ℂ ↦ Real.log (roundSphereDensity w)) =
      fun w ↦ Real.log 4 + (-2 : ℝ) * Real.log (1 + ‖w‖ ^ 2) := funext fun w ↦ by
    rw [roundSphereDensity_def, Real.log_div (by norm_num) (by positivity), Real.log_pow]; ring
  rw [heq, complexLaplacian_add contDiffAt_const (contDiffAt_const.mul hcd),
    complexLaplacian_const, zero_add, complexLaplacian_const_mul (-2) hcd,
    complexLaplacian_log_add_norm_sq 1 hpos, roundSphereDensity_def]; ring

private lemma contDiffAt_log_norm {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ 2 (fun w : ℂ ↦ Real.log ‖w‖) z :=
  (contDiffAt_id.norm ℝ hz).log (norm_ne_zero_iff.mpr hz)

/-- The Euclidean Laplacian of a `C²` function at `z` is continuous at `z`. -/
lemma continuousAt_complexLaplacian {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    ContinuousAt (complexLaplacian u) z := by
  have hcont : ContinuousAt (fderiv ℝ (fderiv ℝ u)) z :=
    ((hu.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  have hdir (e : ℂ) : ContinuousAt (fun w ↦ fderiv ℝ (fderiv ℝ u) w e e) z :=
    ((ContinuousLinearMap.apply ℝ ℝ e).continuous.comp
      (ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℝ) e).continuous).continuousAt.comp hcont
  exact ((hdir 1).add (hdir Complex.I)).congr
    ((hu.eventually (by simp)).mono fun _ hw ↦ (complexLaplacian_eq_sndFDeriv hw).symm)

/-- Holomorphic pullback of `log ρ` preserves `C²` regularity and transforms the Laplacian by
`‖f'(z)‖²`. -/
lemma complexLaplacian_log_pullback {ρ : ℂ → ℝ} {f : ℂ → ℂ} {z : ℂ}
    (hρ_pos : ∀ᶠ w in 𝓝 (f z), 0 < ρ w) (hρ_cd : ContDiffAt ℝ 2 (fun w ↦ Real.log (ρ w)) (f z))
    (hf : ContDiffAt ℂ ⊤ f z) (hdf : deriv f z ≠ 0) :
    ContDiffAt ℝ 2 (fun w ↦ Real.log (ρ (f w) * ‖deriv f w‖ ^ 2)) z ∧
      complexLaplacian (fun w ↦ Real.log (ρ (f w) * ‖deriv f w‖ ^ 2)) z =
        ‖deriv f z‖ ^ 2 * complexLaplacian (fun w ↦ Real.log (ρ w)) (f z) := by
  have hf2 : ContDiffAt ℂ 2 f z := hf.of_le (by simp)
  have hdf2 : ContDiffAt ℂ 2 (deriv f) z := by
    rw [show deriv f = fun w ↦ fderiv ℂ f w 1 from funext fun w ↦ by simp [fderiv_eq_smul_deriv]]
    exact (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).contDiff.contDiffAt.comp z
      (hf.fderiv_right (m := 2) (by simp))
  have h1 : ContDiffAt ℝ 2 (fun w ↦ Real.log (ρ (f w))) z := hρ_cd.comp z (hf2.restrict_scalars ℝ)
  have hlog : ContDiffAt ℝ 2 (fun w ↦ Real.log ‖deriv f w‖) z :=
    (contDiffAt_log_norm hdf).comp z (hdf2.restrict_scalars ℝ)
  have hev : (fun w ↦ Real.log (ρ (f w) * ‖deriv f w‖ ^ 2)) =ᶠ[𝓝 z]
      fun w ↦ Real.log (ρ (f w)) + 2 * Real.log ‖deriv f w‖ := by
    filter_upwards [hf2.continuousAt.eventually hρ_pos,
      hdf2.continuousAt.eventually (isOpen_ne.mem_nhds hdf)] with w hpw hdw
    rw [Real.log_mul hpw.ne' (pow_pos (norm_pos_iff.mpr hdw) 2).ne', Real.log_pow]; ring
  refine ⟨(h1.add (contDiffAt_const.mul hlog)).congr_of_eventuallyEq hev, ?_⟩
  rw [complexLaplacian_congr hev, complexLaplacian_add h1 (contDiffAt_const.mul hlog),
    complexLaplacian_comp_holomorphic hρ_cd hf2, complexLaplacian_const_mul 2 hlog,
    complexLaplacian_comp_holomorphic (contDiffAt_log_norm hdf) hdf2,
    complexLaplacian_log_norm hdf]; ring

/-- For nonnegative `x`, `x ^ (-4 : ℝ) = (x ^ 4)⁻¹`. -/
private lemma rpow_neg_four {x : ℝ} (hx : 0 ≤ x) : x ^ (-4 : ℝ) = (x ^ 4)⁻¹ := by
  rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx, Real.rpow_natCast]

/-- Punctured neighborhoods of `z₀ : ℂ` eventually avoid any finite set `S : Set ℂ`. -/
lemma eventually_nhdsWithin_avoid_finite {S : Set ℂ} (hS : S.Finite) (z₀ : ℂ) :
    ∀ᶠ z : ℂ in 𝓝[≠] z₀, z ∉ S := by
  rw [eventually_nhdsWithin_iff]
  filter_upwards [((hS.subset (Set.sdiff_subset (t := {z₀}))).isClosed.isOpen_compl).mem_nhds
    (by simp)] with z hz hz0 hmem
  exact hz ⟨hmem, hz0⟩

/-! ### 3. Canonical cone spherical metrics on `OnePoint ℂ` and Möbius pullback -/

/-- A constant-curvature `+1` cone spherical metric `ds² = ρ(z) |dz|²` on the Riemann sphere
`OnePoint ℂ` with conical divisor `D = ∑ β_p [p]` (`β_p > -1`, cone angle `2π (1 + β_p)`). -/
@[ext]
structure ConeSphericalMetric where
  /-- Conformal metric density `ρ : ℂ → ℝ` in the affine coordinate (`ds² = ρ(z) |dz|²`). -/
  density : ℂ → ℝ
  /-- Conical divisor `D = ∑ β_p [p]` encoding cone angles `2π (1 + β_p)`. -/
  divisor : OnePoint ℂ →₀ ℝ
  /-- Every conical weight satisfies `β_p > -1` (positive cone angle `2π (1 + β_p) > 0`). -/
  gt_neg_one : ∀ p : OnePoint ℂ, -1 < divisor p
  /-- Canonical zero normalization of `density` at finite conical singularities. -/
  density_eq_zero : ∀ z : ℂ, (z : OnePoint ℂ) ∈ divisor.support → density z = 0
  /-- Strict positivity of the density away from the conical support. -/
  density_pos : ∀ z : ℂ, (z : OnePoint ℂ) ∉ divisor.support → 0 < density z
  /-- `C²` regularity of `log ρ` away from the conical support in the affine chart. -/
  smooth_log_density : ∀ z : ℂ, (z : OnePoint ℂ) ∉ divisor.support →
    ContDiffAt ℝ 2 (fun w ↦ Real.log (density w)) z
  /-- Constant Gaussian curvature `+1` (`Δ log ρ = -2 ρ`) away from the conical support. -/
  curvature_one : ∀ z : ℂ, (z : OnePoint ℂ) ∉ divisor.support →
    complexLaplacian (fun w ↦ Real.log (density w)) z = -2 * density z
  /-- Conical asymptotic `‖z - z₀‖^(-2 β_{z₀}) ρ(z) → c > 0` at every finite point `z₀`. -/
  asymptotic_coe : ∀ z₀ : ℂ, ∃ c > 0,
    Tendsto (fun z : ℂ ↦ ‖z - z₀‖ ^ (-(2 * divisor (z₀ : OnePoint ℂ))) * density z)
      (𝓝[≠] z₀) (𝓝 c)
  /-- Conical asymptotic `‖w‖^(-2 β_∞ - 4) ρ(w⁻¹) → c > 0` in the inverted chart at `∞`. -/
  asymptotic_infty : ∃ c > 0,
    Tendsto (fun w : ℂ ↦ ‖w‖ ^ (-(2 * divisor ∞) - 4) * density w⁻¹) (𝓝[≠] 0) (𝓝 c)
  /-- `C²` regularity of the inverted-chart density at `∞` when `∞` is not a cone point. -/
  smooth_log_invDensity_zero : (∞ : OnePoint ℂ) ∉ divisor.support →
    ∃ ρ₀ : ℂ → ℝ, ContDiffAt ℝ 2 (fun w ↦ Real.log (ρ₀ w)) 0 ∧ 0 < ρ₀ 0 ∧
      ∀ᶠ w in 𝓝[≠] (0 : ℂ), ρ₀ w = ‖w‖ ^ (-4 : ℝ) * density w⁻¹

/-- Topology on `ConeSphericalMetric` induced by the conformal factor `z ↦ g.density z / ρ₀(z)`
relative to `roundSphereDensity`. -/
instance instTopologicalSpaceConeSphericalMetric : TopologicalSpace ConeSphericalMetric :=
  TopologicalSpace.induced
    (fun g : ConeSphericalMetric ↦ fun z : ℂ ↦ g.density z / roundSphereDensity z) inferInstance

namespace ConeSphericalMetric

private lemma isOpen_compl_support (g : ConeSphericalMetric) :
    IsOpen ((g.divisor.support : Set (OnePoint ℂ))ᶜ) :=
  g.divisor.support.finite_toSet.isClosed.isOpen_compl

private lemma eventually_notMem_support_coe (g : ConeSphericalMetric) {z : ℂ}
    (hz : (z : OnePoint ℂ) ∉ g.divisor.support) :
    ∀ᶠ w : ℂ in 𝓝 z, (w : OnePoint ℂ) ∉ g.divisor.support :=
  (g.isOpen_compl_support.preimage OnePoint.continuous_coe).mem_nhds hz

private lemma eventually_density_pos (g : ConeSphericalMetric) {z : ℂ}
    (hz : (z : OnePoint ℂ) ∉ g.divisor.support) : ∀ᶠ w : ℂ in 𝓝 z, 0 < g.density w :=
  (g.eventually_notMem_support_coe hz).mono fun w hw ↦ g.density_pos w hw

private lemma continuousAt_density (g : ConeSphericalMetric) {z : ℂ}
    (hz : (z : OnePoint ℂ) ∉ g.divisor.support) : ContinuousAt g.density z :=
  (Real.continuous_exp.continuousAt.comp (g.smooth_log_density z hz).continuousAt).congr
    ((g.eventually_density_pos hz).mono fun _ hw ↦ Real.exp_log hw)

private lemma limUnder_invDensity_eq (g : ConeSphericalMetric)
    (hinf : (∞ : OnePoint ℂ) ∉ g.divisor.support)
    {ρ₀ : ℂ → ℝ} (hcd : ContDiffAt ℝ 2 (fun w ↦ Real.log (ρ₀ w)) 0)
    (hpos : 0 < ρ₀ 0) (hev : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ρ₀ w = ‖w‖ ^ (-4 : ℝ) * g.density w⁻¹) :
    limUnder (𝓝[≠] (0 : ℂ)) (fun w : ℂ ↦ ‖w‖ ^ (-4 : ℝ) * g.density w⁻¹) = ρ₀ 0 ∧
      (∀ᶠ w in 𝓝 (0 : ℂ), 0 < ρ₀ w) ∧
      complexLaplacian (fun w ↦ Real.log (ρ₀ w)) 0 = -2 * ρ₀ 0 := by
  have hinf_ev : ∀ᶠ w : ℂ in 𝓝[≠] (0 : ℂ), ((w⁻¹ : ℂ) : OnePoint ℂ) ∉ g.divisor.support :=
    (OnePoint.tendsto_coe_infty.comp (by
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_nhdsNE_zero)).eventually (g.isOpen_compl_support.mem_nhds hinf)
  have hpos_ne : ∀ᶠ w in 𝓝[≠] (0 : ℂ), 0 < ρ₀ w := by
    filter_upwards [hev, hinf_ev, self_mem_nhdsWithin] with w hw hns hw0
    rw [hw]; exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hw0) _)
      (g.density_pos w⁻¹ hns)
  have hpos_nhds : ∀ᶠ w in 𝓝 (0 : ℂ), 0 < ρ₀ w :=
    (eventually_nhdsWithin_iff.mp hpos_ne).mono fun w hw ↦
      (eq_or_ne w 0).elim (fun h ↦ h ▸ hpos) hw
  have hcont : ContinuousAt ρ₀ 0 :=
    (Real.continuous_exp.continuousAt.comp hcd.continuousAt).congr
      (hpos_nhds.mono fun _ hw ↦ Real.exp_log hw)
  have hlim := ((hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev).limUnder_eq
  refine ⟨hlim, hpos_nhds, tendsto_nhds_unique
    ((continuousAt_complexLaplacian hcd).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
    ((tendsto_const_nhds.mul (hcont.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ)))).congr' ?_)⟩
  rcases eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev) with ⟨U, hU, hUo, h0U⟩
  filter_upwards [hinf_ev, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (hUo.mem_nhds h0U)] with w hns hw0 hwU
  have hd_inv : deriv (fun u : ℂ ↦ u⁻¹) w = -(w ^ 2)⁻¹ := (hasDerivAt_inv hw0).deriv
  have hd_ne : deriv (fun u : ℂ ↦ u⁻¹) w ≠ 0 := by
    rw [hd_inv]; exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hw0))
  have hpb := complexLaplacian_log_pullback (g.eventually_density_pos hns)
    (g.smooth_log_density w⁻¹ hns) (contDiffAt_id.inv hw0) hd_ne
  have hev_w : (fun u ↦ Real.log (ρ₀ u)) =ᶠ[𝓝 w]
      fun u ↦ Real.log (g.density u⁻¹ * ‖deriv (fun t : ℂ ↦ t⁻¹) u‖ ^ 2) := by
    filter_upwards [hUo.mem_nhds hwU, isOpen_ne.mem_nhds hw0] with u huU hu0
    rw [hU u huU hu0, (hasDerivAt_inv hu0).deriv, rpow_neg_four (norm_nonneg u)]
    simp only [norm_neg, norm_inv, norm_pow, inv_pow]; congr 1; ring
  rw [complexLaplacian_congr hev_w, hpb.2, g.curvature_one w⁻¹ hns, hU w hwU hw0, hd_inv,
    rpow_neg_four (norm_nonneg w)]
  simp only [norm_neg, norm_inv, norm_pow, inv_pow]; ring

private def mat2 (a b c d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d

private def mobiusInvMatrix : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (mat2 0 1 1 0) (by simp [Matrix.det_fin_two, mat2])

private def mobiusEval (A : GL (Fin 2) ℂ) (z : ℂ) : ℂ :=
  (A 0 0 * z + A 0 1) / (A 1 0 * z + A 1 1)

private def mobiusDeriv (A : GL (Fin 2) ℂ) (z : ℂ) : ℂ :=
  (A : Matrix (Fin 2) (Fin 2) ℂ).det / (A 1 0 * z + A 1 1) ^ 2

private lemma smul_coe_eq_mobiusEval (A : GL (Fin 2) ℂ) {z : ℂ} (hz : A 1 0 * z + A 1 1 ≠ 0) :
    A • (z : OnePoint ℂ) = ((mobiusEval A z : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_some_eq_ite]; simp [hz, mobiusEval]

private lemma hasDerivAt_mobiusEval (A : GL (Fin 2) ℂ) {z : ℂ} (hz : A 1 0 * z + A 1 1 ≠ 0) :
    HasDerivAt (mobiusEval A) (mobiusDeriv A z) z := by
  refine ((((hasDerivAt_id' z).const_mul (A 0 0)).add_const (A 0 1)).div
    (((hasDerivAt_id' z).const_mul (A 1 0)).add_const (A 1 1)) hz).congr_deriv ?_
  rw [mobiusDeriv, Matrix.det_fin_two]; ring

private lemma contDiffAt_mobiusEval (A : GL (Fin 2) ℂ) {z : ℂ} (hz : A 1 0 * z + A 1 1 ≠ 0) :
    ContDiffAt ℂ ⊤ (mobiusEval A) z :=
  ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const).div
    ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const) hz

private lemma mobiusEval_sub (A : GL (Fin 2) ℂ) {z z₀ : ℂ}
    (hz : A 1 0 * z + A 1 1 ≠ 0) (hz₀ : A 1 0 * z₀ + A 1 1 ≠ 0) :
    mobiusEval A z - mobiusEval A z₀ = (A : Matrix (Fin 2) (Fin 2) ℂ).det * (z - z₀) /
      ((A 1 0 * z + A 1 1) * (A 1 0 * z₀ + A 1 1)) := by
  rw [mobiusEval, mobiusEval, Matrix.det_fin_two, div_sub_div _ _ hz hz₀]; congr 1; ring

private lemma mobiusEval_tendsto_nhdsNE (B : GL (Fin 2) ℂ) {z₀ : ℂ}
    (hB : B 1 0 * z₀ + B 1 1 ≠ 0) :
    Tendsto (mobiusEval B) (𝓝[≠] z₀) (𝓝[≠] (mobiusEval B z₀)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨((contDiffAt_mobiusEval B hB).continuousAt.tendsto).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [nhdsWithin_le_nhds ((by fun_prop :
    ContinuousAt (fun z : ℂ ↦ B 1 0 * z + B 1 1) z₀).eventually_ne hB),
    self_mem_nhdsWithin] with z hdz hz0 heq
  have hsub := mobiusEval_sub B hdz hB; rw [heq, sub_self] at hsub
  exact (div_ne_zero (mul_ne_zero B.det_ne_zero (sub_ne_zero.mpr hz0)) (mul_ne_zero hdz hB))
    hsub.symm

private lemma mobiusEval_mul (A B : GL (Fin 2) ℂ) {z : ℂ}
    (hB : B 1 0 * z + B 1 1 ≠ 0) (hAB : (A * B) 1 0 * z + (A * B) 1 1 ≠ 0) :
    mobiusEval A (mobiusEval B z) = mobiusEval (A * B) z := by
  have h1 : A • (B • (z : OnePoint ℂ)) = (A * B) • (z : OnePoint ℂ) := (mul_smul A B _).symm
  rw [smul_coe_eq_mobiusEval B hB, smul_coe_eq_mobiusEval (A * B) hAB,
    OnePoint.smul_some_eq_ite] at h1
  split_ifs at h1 with h
  · exact absurd h1 (OnePoint.infty_ne_coe _)
  · exact OnePoint.coe_injective h1

private lemma mobiusDeriv_mul (A B : GL (Fin 2) ℂ) {z : ℂ} (hB : B 1 0 * z + B 1 1 ≠ 0) :
    mobiusDeriv A (mobiusEval B z) * mobiusDeriv B z = mobiusDeriv (A * B) z := by
  have hden : A 1 0 * mobiusEval B z + A 1 1 =
      ((A * B) 1 0 * z + (A * B) 1 1) / (B 1 0 * z + B 1 1) := by
    rw [mobiusEval, show (A * B) 1 0 = A 1 0 * B 0 0 + A 1 1 * B 1 0 by
      simp [Matrix.mul_apply, Fin.sum_univ_two],
      show (A * B) 1 1 = A 1 0 * B 0 1 + A 1 1 * B 1 1 by
      simp [Matrix.mul_apply, Fin.sum_univ_two], mul_div_assoc', div_add' _ _ _ hB]
    congr 1; ring
  rw [mobiusDeriv, mobiusDeriv, mobiusDeriv, hden,
    show ((A * B : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det =
      (A : Matrix (Fin 2) (Fin 2) ℂ).det * (B : Matrix (Fin 2) (Fin 2) ℂ).det by
      rw [Units.val_mul, Matrix.det_mul],
    div_pow, div_div_eq_mul_div, div_mul_div_comm, mul_right_comm _ ((B 1 0 * z + B 1 1) ^ 2),
    mul_div_mul_right _ _ (pow_ne_zero 2 hB)]

private lemma mobiusInvMatrix_mul_entries (A : GL (Fin 2) ℂ) :
    (mobiusInvMatrix * A) 0 0 = A 1 0 ∧ (mobiusInvMatrix * A) 0 1 = A 1 1 ∧
      (mobiusInvMatrix * A) 1 0 = A 0 0 ∧ (mobiusInvMatrix * A) 1 1 = A 0 1 ∧
      ((mobiusInvMatrix * A : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det =
        -(A : Matrix (Fin 2) (Fin 2) ℂ).det := by
  refine ⟨by simp [mobiusInvMatrix, mat2, Matrix.mul_apply, Fin.sum_univ_two],
    by simp [mobiusInvMatrix, mat2, Matrix.mul_apply, Fin.sum_univ_two],
    by simp [mobiusInvMatrix, mat2, Matrix.mul_apply, Fin.sum_univ_two],
    by simp [mobiusInvMatrix, mat2, Matrix.mul_apply, Fin.sum_univ_two], ?_⟩
  rw [Units.val_mul, Matrix.det_mul]; simp [mobiusInvMatrix, mat2, Matrix.det_fin_two]

private lemma mobiusInvMatrix_mul_pullback_eq (A : GL (Fin 2) ℂ) {z : ℂ}
    (hnum : A 0 0 * z + A 0 1 ≠ 0) :
    (mobiusEval (mobiusInvMatrix * A) z)⁻¹ = mobiusEval A z ∧
      ‖mobiusEval (mobiusInvMatrix * A) z‖ ^ (-4 : ℝ) *
        ‖mobiusDeriv (mobiusInvMatrix * A) z‖ ^ 2 = ‖mobiusDeriv A z‖ ^ 2 := by
  obtain ⟨h00, h01, h10, h11, hdet⟩ := mobiusInvMatrix_mul_entries A
  refine ⟨by simp [mobiusEval, h00, h01, h10, h11], ?_⟩
  rw [rpow_neg_four (norm_nonneg _)]
  simp only [mobiusEval, mobiusDeriv, h00, h01, h10, h11, hdet, norm_div, norm_neg,
    norm_pow, div_pow, inv_div]
  rw [← pow_mul, div_mul_div_comm, mul_comm (_ ^ 4),
    mul_div_mul_right _ _ (pow_ne_zero 4 (norm_ne_zero_iff.mpr hnum))]; ring

private lemma mobius_num_ne_zero_of_den_eq_zero (A : GL (Fin 2) ℂ) {z : ℂ}
    (hz : A 1 0 * z + A 1 1 = 0) :
    A 1 0 ≠ 0 ∧ A 0 0 * z + A 0 1 ≠ 0 ∧
      A 1 0 * (A 0 0 * z + A 0 1) = -(A : Matrix (Fin 2) (Fin 2) ℂ).det := by
  have hmul : A 1 0 * (A 0 0 * z + A 0 1) = -(A : Matrix (Fin 2) (Fin 2) ℂ).det := by
    rw [Matrix.det_fin_two]; linear_combination A 0 0 * hz
  have hdet : A 1 0 * (A 0 0 * z + A 0 1) ≠ 0 := hmul.symm ▸ neg_ne_zero.mpr A.det_ne_zero
  exact ⟨left_ne_zero_of_mul hdet, right_ne_zero_of_mul hdet, hmul⟩

private lemma eventually_nhdsWithin_mobius_den_ne_zero (A : GL (Fin 2) ℂ) (z₀ : ℂ) :
    ∀ᶠ z : ℂ in 𝓝[≠] z₀, A 1 0 * z + A 1 1 ≠ 0 :=
  eventually_nhdsWithin_avoid_finite (S := {z : ℂ | A 1 0 * z + A 1 1 = 0})
    (((Set.finite_singleton ∞).preimage
      ((MulAction.injective A).comp OnePoint.coe_injective).injOn).subset
        fun _ hz ↦ OnePoint.smul_some_eq_infty_iff.mpr hz) z₀

private def pullbackDensity (g : ConeSphericalMetric) (A : GL (Fin 2) ℂ) (z : ℂ) : ℝ := by
  classical
  exact if A • (z : OnePoint ℂ) ∈ g.divisor.support then 0
  else if A 1 0 * z + A 1 1 ≠ 0 then
    g.density (mobiusEval A z) * ‖mobiusDeriv A z‖ ^ 2
  else
    limUnder (𝓝[≠] (0 : ℂ)) (fun w : ℂ ↦ ‖w‖ ^ (-4 : ℝ) * g.density w⁻¹) *
      (‖(A : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 4 / ‖(A : Matrix (Fin 2) (Fin 2) ℂ).det‖ ^ 2)

private lemma pullbackDensity_eq_zero (g : ConeSphericalMetric) (A : GL (Fin 2) ℂ) {z : ℂ}
    (hz : A • (z : OnePoint ℂ) ∈ g.divisor.support) : pullbackDensity g A z = 0 := by
  classical simp [pullbackDensity, hz]

private lemma pullbackDensity_of_den_ne_zero (g : ConeSphericalMetric) (A : GL (Fin 2) ℂ) {z : ℂ}
    (hns : A • (z : OnePoint ℂ) ∉ g.divisor.support) (hd : A 1 0 * z + A 1 1 ≠ 0) :
    pullbackDensity g A z = g.density (mobiusEval A z) * ‖mobiusDeriv A z‖ ^ 2 := by
  classical simp [pullbackDensity, hns, hd]

private lemma pullbackDensity_pos_smooth_curvature (g : ConeSphericalMetric) (A : GL (Fin 2) ℂ)
    {z₀ : ℂ} (hns : A • (z₀ : OnePoint ℂ) ∉ g.divisor.support) :
    0 < pullbackDensity g A z₀ ∧
      ContDiffAt ℝ 2 (fun w ↦ Real.log (pullbackDensity g A w)) z₀ ∧
      complexLaplacian (fun w ↦ Real.log (pullbackDensity g A w)) z₀ =
        -2 * pullbackDensity g A z₀ := by
  have hns_ev : ∀ᶠ z : ℂ in 𝓝 z₀, A • (z : OnePoint ℂ) ∉ g.divisor.support :=
    (g.isOpen_compl_support.preimage
      ((continuous_const_smul A).comp OnePoint.continuous_coe)).mem_nhds hns
  by_cases hd₀ : A 1 0 * z₀ + A 1 1 = 0
  · have hinf : (∞ : OnePoint ℂ) ∉ g.divisor.support := by
      rwa [OnePoint.smul_some_eq_infty_iff.mpr hd₀] at hns
    obtain ⟨ρ₀, hρ₀_cd, hρ₀_pos, hρ₀_ev⟩ := g.smooth_log_invDensity_zero hinf
    obtain ⟨hlim, hρ₀_pos_nhds, hρ₀_curv⟩ := g.limUnder_invDensity_eq hinf hρ₀_cd hρ₀_pos hρ₀_ev
    obtain ⟨_, hnum_ne, hmul⟩ := mobius_num_ne_zero_of_den_eq_zero A hd₀
    obtain ⟨h00, h01, h10, h11, hdet⟩ := mobiusInvMatrix_mul_entries A
    let B := mobiusInvMatrix * A
    have hB0 : B 1 0 * z₀ + B 1 1 ≠ 0 := by simpa [B, h10, h11] using hnum_ne
    have hψ0 : mobiusEval B z₀ = 0 := by simp [mobiusEval, B, h00, h01, hd₀]
    have hdB_ne : deriv (mobiusEval B) z₀ ≠ 0 := by
      rw [(hasDerivAt_mobiusEval B hB0).deriv, mobiusDeriv]
      exact div_ne_zero B.det_ne_zero (pow_ne_zero 2 hB0)
    have hval0 : pullbackDensity g A z₀ = ρ₀ (mobiusEval B z₀) * ‖deriv (mobiusEval B) z₀‖ ^ 2 := by
      classical
      have hp0 : pullbackDensity g A z₀ = ρ₀ 0 *
          (‖(A : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 4 /
            ‖(A : Matrix (Fin 2) (Fin 2) ℂ).det‖ ^ 2) := by
        dsimp only [pullbackDensity]; simp only [hns, hd₀, ne_eq, not_true_eq_false, ↓reduceIte,
          hlim]
      rw [hp0, hψ0, (hasDerivAt_mobiusEval B hB0).deriv, mobiusDeriv]
      simp only [B, h10, h11, hdet, norm_div, norm_neg, norm_pow, div_pow]
      have hn : ‖A 1 0‖ * ‖A 0 0 * z₀ + A 0 1‖ = ‖(A : Matrix (Fin 2) (Fin 2) ℂ).det‖ := by
        rw [← norm_mul, hmul, norm_neg]
      have hnum_p := norm_ne_zero_iff.mpr hnum_ne
      rw [show ‖A 1 0‖ = ‖(A : Matrix (Fin 2) (Fin 2) ℂ).det‖ / ‖A 0 0 * z₀ + A 0 1‖ by
        field_simp [hnum_p]; linarith [hn]]
      field_simp [norm_ne_zero_iff.mpr A.det_ne_zero, hnum_p]
    have hev_eq : pullbackDensity g A =ᶠ[𝓝 z₀]
        fun z ↦ ρ₀ (mobiusEval B z) * ‖deriv (mobiusEval B) z‖ ^ 2 := by
      have hρ_ev : ∀ᶠ z in 𝓝[≠] z₀,
          ρ₀ (mobiusEval B z) = ‖mobiusEval B z‖ ^ (-4 : ℝ) * g.density (mobiusEval B z)⁻¹ :=
        (by simpa [hψ0] using mobiusEval_tendsto_nhdsNE B hB0 :
          Tendsto (mobiusEval B) (𝓝[≠] z₀) (𝓝[≠] 0)).eventually hρ₀_ev
      filter_upwards [hns_ev, (by fun_prop :
          ContinuousAt (fun z : ℂ ↦ A 0 0 * z + A 0 1) z₀).eventually_ne hnum_ne,
        eventually_nhdsWithin_iff.mp hρ_ev,
        eventually_nhdsWithin_iff.mp (eventually_nhdsWithin_mobius_den_ne_zero A z₀)]
        with z hnsz hnz hρz hdz
      rcases eq_or_ne z z₀ with rfl | hz0
      · exact hval0
      · obtain ⟨hinv, hnorm⟩ := mobiusInvMatrix_mul_pullback_eq A hnz
        rw [pullbackDensity_of_den_ne_zero g A hnsz (hdz hz0), hρz hz0,
          (hasDerivAt_mobiusEval B (by simpa [B, h10, h11] using hnz)).deriv, hinv,
          mul_right_comm, hnorm]; ring
    have hpb := complexLaplacian_log_pullback (by rwa [hψ0]) (by rwa [hψ0])
      (contDiffAt_mobiusEval B hB0) hdB_ne
    exact ⟨by rw [hval0, hψ0]; exact mul_pos hρ₀_pos (pow_pos (norm_pos_iff.mpr hdB_ne) 2),
      hpb.1.congr_of_eventuallyEq (hev_eq.mono fun _ h ↦ congrArg Real.log h), by
      rw [complexLaplacian_congr (hev_eq.mono fun _ h ↦ congrArg Real.log h), hpb.2, hψ0,
        hρ₀_curv, hval0, hψ0]; ring⟩
  · have hy0 : (mobiusEval A z₀ : OnePoint ℂ) ∉ g.divisor.support := by
      rwa [← smul_coe_eq_mobiusEval A hd₀]
    have hev_eq : pullbackDensity g A =ᶠ[𝓝 z₀]
        fun z ↦ g.density (mobiusEval A z) * ‖deriv (mobiusEval A) z‖ ^ 2 := by
      filter_upwards [hns_ev, (by fun_prop :
        ContinuousAt (fun z : ℂ ↦ A 1 0 * z + A 1 1) z₀).eventually_ne hd₀] with z hnsz hdz
      rw [pullbackDensity_of_den_ne_zero g A hnsz hdz, (hasDerivAt_mobiusEval A hdz).deriv]
    have hd_ne : deriv (mobiusEval A) z₀ ≠ 0 := by
      rw [(hasDerivAt_mobiusEval A hd₀).deriv, mobiusDeriv]
      exact div_ne_zero A.det_ne_zero (pow_ne_zero 2 hd₀)
    have hpb := complexLaplacian_log_pullback (g.eventually_density_pos hy0)
      (g.smooth_log_density _ hy0) (contDiffAt_mobiusEval A hd₀) hd_ne
    exact ⟨by
        rw [pullbackDensity_of_den_ne_zero g A hns hd₀]
        exact mul_pos (g.density_pos _ hy0) (pow_pos (norm_pos_iff.mpr
          (by rw [← (hasDerivAt_mobiusEval A hd₀).deriv]; exact hd_ne)) 2),
      hpb.1.congr_of_eventuallyEq (hev_eq.mono fun _ h ↦ congrArg Real.log h), by
        rw [complexLaplacian_congr (hev_eq.mono fun _ h ↦ congrArg Real.log h), hpb.2,
          g.curvature_one _ hy0, pullbackDensity_of_den_ne_zero g A hns hd₀,
          (hasDerivAt_mobiusEval A hd₀).deriv]; ring⟩

private lemma pullbackDensity_asymptotic_via_mobius (B : GL (Fin 2) ℂ) {z₀ : ℂ}
    (hB : B 1 0 * z₀ + B 1 1 ≠ 0) {F : ℂ → ℝ} {α c₀ : ℝ} (hc₀ : 0 < c₀)
    (ht₀ : Tendsto (fun w : ℂ ↦ ‖w - mobiusEval B z₀‖ ^ (-(2 * α)) * F w)
      (𝓝[≠] (mobiusEval B z₀)) (𝓝 c₀)) :
    ∃ c > 0, Tendsto (fun z : ℂ ↦ ‖z - z₀‖ ^ (-(2 * α)) *
      (F (mobiusEval B z) * ‖mobiusDeriv B z‖ ^ 2)) (𝓝[≠] z₀) (𝓝 c) := by
  have hden_cont : ContinuousAt (fun z : ℂ ↦ B 1 0 * z + B 1 1) z₀ := by fun_prop
  let q : ℂ → ℝ := fun z ↦
    ‖(B : Matrix (Fin 2) (Fin 2) ℂ).det‖ / (‖B 1 0 * z + B 1 1‖ * ‖B 1 0 * z₀ + B 1 1‖)
  have hq0 : 0 < q z₀ := div_pos (norm_pos_iff.mpr B.det_ne_zero)
    (mul_pos (norm_pos_iff.mpr hB) (norm_pos_iff.mpr hB))
  have ht2 : Tendsto (fun z ↦ q z ^ (2 * α)) (𝓝[≠] z₀) (𝓝 (q z₀ ^ (2 * α))) :=
    ((continuousAt_const.div ((continuous_norm.continuousAt.comp hden_cont).mul continuousAt_const)
      (mul_ne_zero (norm_ne_zero_iff.mpr hB) (norm_ne_zero_iff.mpr hB))).rpow_const
      (Or.inl hq0.ne')).tendsto.mono_left nhdsWithin_le_nhds
  have ht3 : Tendsto (fun z ↦ ‖mobiusDeriv B z‖ ^ 2) (𝓝[≠] z₀) (𝓝 (‖mobiusDeriv B z₀‖ ^ 2)) :=
    ((continuous_norm.continuousAt.comp (continuousAt_const.div (hden_cont.pow 2)
      (pow_ne_zero 2 hB))).pow 2).tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨_, mul_pos (mul_pos hc₀ (Real.rpow_pos_of_pos hq0 _))
    (pow_pos (norm_pos_iff.mpr (div_ne_zero B.det_ne_zero (pow_ne_zero 2 hB))) 2),
    ((ht₀.comp (mobiusEval_tendsto_nhdsNE B hB)).mul ht2 |>.mul ht3).congr' ?_⟩
  filter_upwards [nhdsWithin_le_nhds (hden_cont.eventually_ne hB),
    self_mem_nhdsWithin] with z hdz hz0
  have hqz : 0 < q z := div_pos (norm_pos_iff.mpr B.det_ne_zero)
    (mul_pos (norm_pos_iff.mpr hdz) (norm_pos_iff.mpr hB))
  have hz_pos : 0 < ‖z - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz0)
  dsimp only [Function.comp_apply]
  rw [show ‖mobiusEval B z - mobiusEval B z₀‖ = q z * ‖z - z₀‖ by
      rw [mobiusEval_sub B hdz hB, norm_div, norm_mul, norm_mul]; simp only [q]; ring,
    Real.mul_rpow hqz.le hz_pos.le, Real.rpow_neg hqz.le]
  field_simp [(Real.rpow_pos_of_pos hqz _).ne']

private lemma pullbackDensity_asymptotic_coe (g : ConeSphericalMetric) (A : GL (Fin 2) ℂ)
    (z₀ : ℂ) : ∃ c > 0, Tendsto
      (fun z : ℂ ↦ ‖z - z₀‖ ^ (-(2 * g.divisor (A • (z₀ : OnePoint ℂ)))) * pullbackDensity g A z)
      (𝓝[≠] z₀) (𝓝 c) := by
  have hns_ev : ∀ᶠ z : ℂ in 𝓝[≠] z₀, A • (z : OnePoint ℂ) ∉ g.divisor.support :=
    eventually_nhdsWithin_avoid_finite (g.divisor.support.finite_toSet.preimage
      ((MulAction.injective A).comp OnePoint.coe_injective).injOn) z₀
  by_cases hd₀ : A 1 0 * z₀ + A 1 1 = 0
  · obtain ⟨_, hnum_ne, _⟩ := mobius_num_ne_zero_of_den_eq_zero A hd₀
    obtain ⟨h00, h01, h10, h11, _⟩ := mobiusInvMatrix_mul_entries A
    rw [OnePoint.smul_some_eq_infty_iff.mpr hd₀]
    obtain ⟨c₀, hc₀, ht₀⟩ := g.asymptotic_infty
    let B := mobiusInvMatrix * A
    have hψ0 : mobiusEval B z₀ = 0 := by simp [mobiusEval, B, h00, h01, hd₀]
    have ht₀' : Tendsto (fun w : ℂ ↦ ‖w - mobiusEval B z₀‖ ^ (-(2 * g.divisor ∞)) *
        (‖w‖ ^ (-4 : ℝ) * g.density w⁻¹)) (𝓝[≠] (mobiusEval B z₀)) (𝓝 c₀) := by
      rw [hψ0]; refine ht₀.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      rw [sub_zero, ← mul_assoc, ← Real.rpow_add (norm_pos_iff.mpr hw), ← sub_eq_add_neg]
    obtain ⟨c, hc, ht⟩ := pullbackDensity_asymptotic_via_mobius B
      (by simpa [B, h10, h11] using hnum_ne) hc₀ ht₀'
    refine ⟨c, hc, ht.congr' ?_⟩
    filter_upwards [hns_ev, eventually_nhdsWithin_mobius_den_ne_zero A z₀,
      nhdsWithin_le_nhds ((by fun_prop :
        ContinuousAt (fun z : ℂ ↦ A 0 0 * z + A 0 1) z₀).eventually_ne hnum_ne)]
      with z hnsz hdz hnz
    obtain ⟨hinv, hnorm⟩ := mobiusInvMatrix_mul_pullback_eq A hnz
    rw [pullbackDensity_of_den_ne_zero g A hnsz hdz, hinv, mul_right_comm, hnorm]; ring
  · rw [smul_coe_eq_mobiusEval A hd₀]
    obtain ⟨c₀, hc₀, ht₀⟩ := g.asymptotic_coe (mobiusEval A z₀)
    obtain ⟨c, hc, ht⟩ := pullbackDensity_asymptotic_via_mobius A hd₀ hc₀ ht₀
    refine ⟨c, hc, ht.congr' ?_⟩
    filter_upwards [hns_ev, eventually_nhdsWithin_mobius_den_ne_zero A z₀] with z hnsz hdz
    rw [pullbackDensity_of_den_ne_zero g A hnsz hdz]

private lemma pullbackDensity_inv_eq (g : ConeSphericalMetric) (A : GL (Fin 2) ℂ) :
    ∀ᶠ w : ℂ in 𝓝[≠] (0 : ℂ),
      ‖w‖ ^ (-4 : ℝ) * pullbackDensity g A w⁻¹ = pullbackDensity g (A * mobiusInvMatrix) w := by
  filter_upwards [eventually_nhdsWithin_avoid_finite (g.divisor.support.finite_toSet.preimage
      ((MulAction.injective (A * mobiusInvMatrix)).comp OnePoint.coe_injective).injOn) 0,
    eventually_nhdsWithin_mobius_den_ne_zero (A * mobiusInvMatrix) 0,
    self_mem_nhdsWithin] with w hns hden hw0
  have hw0' : w ≠ 0 := hw0
  have hsm : A • ((w⁻¹ : ℂ) : OnePoint ℂ) = (A * mobiusInvMatrix) • (w : OnePoint ℂ) := by
    rw [mul_smul]; congr 1
    rw [OnePoint.smul_some_eq_ite]; simp [mobiusInvMatrix, mat2, hw0', one_div]
  have hJw : mobiusInvMatrix 1 0 * w + mobiusInvMatrix 1 1 ≠ 0 := by
    simpa [mobiusInvMatrix, mat2] using hw0'
  have hAden : A 1 0 * w⁻¹ + A 1 1 ≠ 0 := fun h0 ↦ hden <|
    OnePoint.smul_some_eq_infty_iff.mp (by rw [← hsm, OnePoint.smul_some_eq_infty_iff]; exact h0)
  rw [pullbackDensity_of_den_ne_zero g A (by rwa [hsm]) hAden,
    pullbackDensity_of_den_ne_zero g (A * mobiusInvMatrix) hns hden,
    ← mobiusEval_mul A mobiusInvMatrix hJw hden, ← mobiusDeriv_mul A mobiusInvMatrix hJw,
    show mobiusEval mobiusInvMatrix w = w⁻¹ by simp [mobiusEval, mobiusInvMatrix, mat2, one_div],
    show mobiusDeriv mobiusInvMatrix w = -w⁻¹ ^ 2 by
      simp [mobiusDeriv, mobiusInvMatrix, mat2, Matrix.det_fin_two, inv_pow, neg_div, one_div],
    rpow_neg_four (norm_nonneg w)]
  simp only [norm_mul, mul_pow, norm_neg, norm_pow, norm_inv, inv_pow]; ring

/-- Pullback of a `ConeSphericalMetric` along a Möbius transformation `A : GL (Fin 2) ℂ`. -/
def pullback (g : ConeSphericalMetric) (A : GL (Fin 2) ℂ) : ConeSphericalMetric where
  density := pullbackDensity g A
  divisor := pullbackDivisor (MulAction.toPerm A) g.divisor
  gt_neg_one p := by simpa [MulAction.toPerm_apply] using g.gt_neg_one (A • p)
  density_eq_zero z hz := pullbackDensity_eq_zero g A (by simpa [MulAction.toPerm_apply] using hz)
  density_pos z hz :=
    (pullbackDensity_pos_smooth_curvature g A (by simpa [MulAction.toPerm_apply] using hz)).1
  smooth_log_density z hz :=
    (pullbackDensity_pos_smooth_curvature g A (by simpa [MulAction.toPerm_apply] using hz)).2.1
  curvature_one z hz :=
    (pullbackDensity_pos_smooth_curvature g A (by simpa [MulAction.toPerm_apply] using hz)).2.2
  asymptotic_coe z₀ := by simpa [MulAction.toPerm_apply] using pullbackDensity_asymptotic_coe g A z₀
  asymptotic_infty := by
    obtain ⟨c, hc, ht⟩ := pullbackDensity_asymptotic_coe g (A * mobiusInvMatrix) 0
    refine ⟨c, hc, ht.congr' ?_⟩
    filter_upwards [pullbackDensity_inv_eq g A, self_mem_nhdsWithin] with w hw hw0
    have hsm : (A * mobiusInvMatrix) • ((0 : ℂ) : OnePoint ℂ) = A • ∞ := by
      rw [mul_smul, OnePoint.smul_some_eq_infty_iff.mpr (by simp [mobiusInvMatrix, mat2])]
    rw [sub_zero, hsm, ← hw, pullbackDivisor_apply, MulAction.toPerm_apply,
      ← mul_assoc, ← Real.rpow_add (norm_pos_iff.mpr hw0)]; ring_nf
  smooth_log_invDensity_zero hinf := by
    have hns : (A * mobiusInvMatrix) • ((0 : ℂ) : OnePoint ℂ) ∉ g.divisor.support := by
      rw [mul_smul, OnePoint.smul_some_eq_infty_iff.mpr (by simp [mobiusInvMatrix, mat2])]
      simpa [MulAction.toPerm_apply] using hinf
    obtain ⟨hpos, hcd, _⟩ := pullbackDensity_pos_smooth_curvature g (A * mobiusInvMatrix) hns
    exact ⟨pullbackDensity g (A * mobiusInvMatrix), hcd, hpos,
      (pullbackDensity_inv_eq g A).mono fun _ h ↦ h.symm⟩

/-- Divisor of the Möbius pullback `g.pullback A`. -/
lemma divisor_pullback (g : ConeSphericalMetric) (A : GL (Fin 2) ℂ) :
    (g.pullback A).divisor = pullbackDivisor (MulAction.toPerm A) g.divisor := by rfl

/-- Pointwise divisor value of the Möbius pullback `g.pullback A`. -/
@[simp] lemma divisor_pullback_apply (g : ConeSphericalMetric) (A : GL (Fin 2) ℂ) (x : OnePoint ℂ) :
    (g.pullback A).divisor x = g.divisor (A • x) := by simp [divisor_pullback]

/-- Pointwise density of the Möbius pullback `g.pullback A` away from the divisor support and
the pole `A 1 0 * z + A 1 1 = 0`. -/
theorem density_pullback_of_den_ne_zero (g : ConeSphericalMetric) (A : GL (Fin 2) ℂ) {z : ℂ}
    (hns : A • (z : OnePoint ℂ) ∉ g.divisor.support) (hd : A 1 0 * z + A 1 1 ≠ 0) :
    (g.pullback A).density z =
      g.density ((A 0 0 * z + A 0 1) / (A 1 0 * z + A 1 1)) *
        ‖(A : Matrix (Fin 2) (Fin 2) ℂ).det / (A 1 0 * z + A 1 1) ^ 2‖ ^ 2 :=
  pullbackDensity_of_den_ne_zero g A hns hd

/-- Pulling back by the identity matrix fixes a cone spherical metric. -/
@[simp] theorem pullback_one (g : ConeSphericalMetric) : g.pullback 1 = g := by
  ext z
  · by_cases hz : (z : OnePoint ℂ) ∈ g.divisor.support
    · rw [g.density_eq_zero z hz]; exact pullbackDensity_eq_zero g 1 (by simpa using hz)
    · change pullbackDensity g 1 z = g.density z
      rw [pullbackDensity_of_den_ne_zero g 1 (by simpa using hz) (by simp)]
      simp [mobiusEval, mobiusDeriv]
  · simp [divisor_pullback]

/-- Möbius pullback is a contravariant action of `GL (Fin 2) ℂ` on `ConeSphericalMetric`. -/
@[simp] theorem pullback_mul (g : ConeSphericalMetric) (A B : GL (Fin 2) ℂ) :
    (g.pullback A).pullback B = g.pullback (A * B) := by
  ext z
  · by_cases hz : (A * B) • (z : OnePoint ℂ) ∈ g.divisor.support
    · rw [((g.pullback A).pullback B).density_eq_zero z
          (by simpa [Finsupp.mem_support_iff, mul_smul] using hz),
        (g.pullback (A * B)).density_eq_zero z (by simpa [Finsupp.mem_support_iff] using hz)]
    · have h1 : (z : OnePoint ℂ) ∉ ((g.pullback A).pullback B).divisor.support := by
        simpa [Finsupp.mem_support_iff, mul_smul] using hz
      have h2 : (z : OnePoint ℂ) ∉ (g.pullback (A * B)).divisor.support := by
        simpa [Finsupp.mem_support_iff] using hz
      refine tendsto_nhds_unique
        ((((g.pullback A).pullback B).continuousAt_density h1).tendsto.mono_left
          (nhdsWithin_le_nhds (s := {z}ᶜ)))
        ((((g.pullback (A * B)).continuousAt_density h2).tendsto.mono_left
          (nhdsWithin_le_nhds (s := {z}ᶜ))).congr' ?_)
      filter_upwards [nhdsWithin_le_nhds ((g.pullback (A * B)).eventually_notMem_support_coe h2),
        eventually_nhdsWithin_mobius_den_ne_zero B z,
        eventually_nhdsWithin_mobius_den_ne_zero (A * B) z] with w hw_ns hBw hABw
      have hns_AB : (A * B) • (w : OnePoint ℂ) ∉ g.divisor.support := by
        simpa [Finsupp.mem_support_iff] using hw_ns
      have hns_B : B • (w : OnePoint ℂ) ∉ (g.pullback A).divisor.support := by
        simpa [Finsupp.mem_support_iff, mul_smul] using hns_AB
      have hBw_sm := smul_coe_eq_mobiusEval B hBw
      have hA_den : A 1 0 * mobiusEval B w + A 1 1 ≠ 0 := fun h0 ↦ hABw <|
        OnePoint.smul_some_eq_infty_iff.mp
          (by rw [mul_smul, hBw_sm, OnePoint.smul_some_eq_infty_iff]; exact h0)
      change pullbackDensity g (A * B) w = pullbackDensity (g.pullback A) B w
      rw [pullbackDensity_of_den_ne_zero (g.pullback A) B hns_B hBw,
        pullbackDensity_of_den_ne_zero g (A * B) hns_AB hABw]
      change _ = pullbackDensity g A (mobiusEval B w) * ‖mobiusDeriv B w‖ ^ 2
      rw [pullbackDensity_of_den_ne_zero g A (by rwa [← hBw_sm, ← mul_smul]) hA_den,
        mobiusEval_mul A B hBw hABw, ← mobiusDeriv_mul A B hBw, norm_mul, mul_pow]; ring
  · simp [mul_smul]

end ConeSphericalMetric

/-- Two cone spherical metrics are Möbius equivalent iff one is the pullback of the other. -/
@[expose] def IsMobiusEquivConeMetric (g₁ g₂ : ConeSphericalMetric) : Prop :=
  ∃ A : GL (Fin 2) ℂ, g₂ = g₁.pullback A

/-- Definitional characterization of `IsMobiusEquivConeMetric`. -/
lemma isMobiusEquivConeMetric_iff {g₁ g₂ : ConeSphericalMetric} :
    IsMobiusEquivConeMetric g₁ g₂ ↔ ∃ A : GL (Fin 2) ℂ, g₂ = g₁.pullback A := Iff.rfl

/-- Reflexivity of `IsMobiusEquivConeMetric`. -/
lemma IsMobiusEquivConeMetric.refl (g : ConeSphericalMetric) : IsMobiusEquivConeMetric g g :=
  ⟨1, (g.pullback_one).symm⟩

/-- Symmetry of `IsMobiusEquivConeMetric`. -/
lemma IsMobiusEquivConeMetric.symm {g₁ g₂ : ConeSphericalMetric}
    (h : IsMobiusEquivConeMetric g₁ g₂) : IsMobiusEquivConeMetric g₂ g₁ := by
  rcases h with ⟨A, rfl⟩
  exact ⟨A⁻¹, by
    rw [ConeSphericalMetric.pullback_mul, mul_inv_cancel, ConeSphericalMetric.pullback_one]⟩

/-- Transitivity of `IsMobiusEquivConeMetric`. -/
lemma IsMobiusEquivConeMetric.trans {g₁ g₂ g₃ : ConeSphericalMetric}
    (h₁₂ : IsMobiusEquivConeMetric g₁ g₂) (h₂₃ : IsMobiusEquivConeMetric g₂ g₃) :
    IsMobiusEquivConeMetric g₁ g₃ := by
  rcases h₁₂ with ⟨A, rfl⟩; rcases h₂₃ with ⟨B, rfl⟩
  exact ⟨A * B, ConeSphericalMetric.pullback_mul g₁ A B⟩

/-- `IsMobiusEquivConeMetric` is an equivalence relation on `ConeSphericalMetric`. -/
theorem equivalence_isMobiusEquivConeMetric : Equivalence IsMobiusEquivConeMetric :=
  ⟨IsMobiusEquivConeMetric.refl, IsMobiusEquivConeMetric.symm, IsMobiusEquivConeMetric.trans⟩

end TauCeti.RiemannSurface
