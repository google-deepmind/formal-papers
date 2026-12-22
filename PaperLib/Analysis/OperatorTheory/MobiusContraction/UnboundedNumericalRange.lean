module

public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Unbounded Numerical Ranges, Support Functions, and Half-Open Conjugate Chords

This module develops the numerical range of partially defined (generally unbounded) linear
operators on inner product spaces together with the extended-real support function and half-open
conjugate horizontal chord on `ℂ`, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Numerical range of partially defined operators (`PaperLib.LinearPMap.numericalRange`)**: for
   `A : E →ₗ.[𝕜] E`, its numerical range is
   `W(A) = {⟪(x : E), A x⟫_𝕜 | x : A.domain, ‖(x : E)‖ = 1}`. We prove compatibility with
   `ContinuousLinearMap.numericalRange`, extension monotonicity, and Toeplitz–Hausdorff convexity
   `PaperLib.LinearPMap.convex_numericalRange` via two-dimensional Riesz restriction.
2. **Extended-real support functions (`PaperLib.Complex.supportFunction`)**: the support function
   `h_Ω(z) = sSup {((z * star w).re : EReal) | w ∈ Ω}`, its order characterizations, and closed-form
   evaluations on the closed right half-plane `{w : ℂ | 0 ≤ w.re}` and on `Set.univ`.
3. **Half-open conjugate horizontal segments (`PaperLib.Complex.conjHalfOpenSegment`)**: the
   half-open segment `[-star μ, μ)` and its disk-chord characterization for distinct complex
   parameters.

## Main definitions

* `PaperLib.LinearPMap.numericalRange`: the numerical range of a partially defined linear operator
  `A : E →ₗ.[𝕜] E`.
* `PaperLib.Complex.supportFunction`: the extended-real support function of a subset `Ω : Set ℂ`.
* `PaperLib.Complex.conjHalfOpenSegment`: the half-open conjugate horizontal chord `[-star μ, μ)`
  in `ℂ`.

## Main results

* `PaperLib.LinearPMap.toPMap_top_numericalRange`, `PaperLib.LinearPMap.numericalRange_mono`,
  `PaperLib.LinearPMap.bot_numericalRange`, `PaperLib.LinearPMap.convex_numericalRange`:
  compatibility with bounded operators, extension monotonicity, empty range on `⊥`, and
  Toeplitz–Hausdorff convexity for partially defined operators.
* `PaperLib.Complex.supportFunction_le_iff`, `PaperLib.Complex.supportFunction_rightHalfPlane`,
  `PaperLib.Complex.supportFunction_univ`: order characterization and closed-form support functions
  on the closed right half-plane and the full complex plane.
* `PaperLib.Complex.neg_star_mem_conjHalfOpenSegment`,
  `PaperLib.Complex.self_notMem_conjHalfOpenSegment`,
  `PaperLib.Complex.im_eq_zero_and_re_le_zero_and_norm_le_iff_conjHalfOpenSegment`: endpoint
  membership and geometric disk-chord characterization of `[-star μ, μ)`.

## References

* Otto Toeplitz, *Das algebraische Analogon zu einem Satze von Fejér*, Math. Z. **2** (1918),
  187–197, `doi:10.1007/bf01212904`.
* Felix Hausdorff, *Der Wertvorrat einer Bilinearform*, Math. Z. **3** (1919), 314–316,
  `doi:10.1007/bf01292610`.
* Tosio Kato, *Perturbation Theory for Linear Operators*, Springer, Berlin, 1995,
  `doi:10.1007/978-3-642-66282-9`.
* Karl E. Gustafson and Duggirala K. M. Rao, *Numerical Range: The Field of Values of Linear
  Operators and Matrices*, Springer, New York, 1997, `doi:10.1007/978-1-4613-8498-4`.
* Thomas Ransford, Dashdondog Tsedenbayar, *Contractivity of M\"obius functions of operators*,
  arXiv:2409.14125 (2024) (source licensed under CC BY 4.0).

## Tags

numerical range, unbounded operator, Toeplitz-Hausdorff, support function, conjugate segment
-/

public section

open scoped InnerProductSpace ComplexConjugate

/-! ### Numerical Range of Unbounded Operators (`PaperLib.LinearPMap.numericalRange`) -/

namespace PaperLib.LinearPMap

section Seminormed

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The *numerical range* of a partially defined (possibly unbounded) linear operator
`A : E →ₗ.[𝕜] E`, consisting of all inner products `⟪(x : E), A x⟫_𝕜` for unit vectors `x` in
the domain submodule `A.domain`. -/
def numericalRange (A : E →ₗ.[𝕜] E) : Set 𝕜 :=
  (fun x : A.domain ↦ ⟪(x : E), A x⟫_𝕜) '' Metric.sphere (0 : A.domain) 1

/-- Definitional equation for `PaperLib.LinearPMap.numericalRange`. -/
theorem numericalRange_def (A : E →ₗ.[𝕜] E) :
    numericalRange A =
      (fun x : A.domain ↦ ⟪(x : E), A x⟫_𝕜) '' Metric.sphere (0 : A.domain) 1 := by
  rfl

/-- Membership characterization for `PaperLib.LinearPMap.numericalRange`. -/
@[grind =]
theorem mem_numericalRange_iff {A : E →ₗ.[𝕜] E} {z : 𝕜} :
    z ∈ numericalRange A ↔ ∃ x : A.domain, ‖(x : E)‖ = 1 ∧ ⟪(x : E), A x⟫_𝕜 = z := by
  simp [numericalRange_def]

/-- Every unit vector in `A.domain` contributes `⟪(x : E), A x⟫_𝕜` to `numericalRange A`. -/
theorem inner_apply_self_mem_numericalRange (A : E →ₗ.[𝕜] E) {x : A.domain}
    (hx : ‖(x : E)‖ = 1) : ⟪(x : E), A x⟫_𝕜 ∈ numericalRange A :=
  mem_numericalRange_iff.mpr ⟨x, hx, rfl⟩

/-- Viewing a bounded linear operator `T : E →L[𝕜] E` as a partially defined operator on `⊤`
preserves its numerical range. -/
@[simp]
theorem toPMap_top_numericalRange (T : E →L[𝕜] E) :
    numericalRange (T.toLinearMap.toPMap ⊤) = T.numericalRange := by
  ext z
  simp only [mem_numericalRange_iff, ContinuousLinearMap.mem_numericalRange_iff]
  exact ⟨fun ⟨x, hx, hz⟩ ↦ ⟨x, hx, hz⟩, fun ⟨x, hx, hz⟩ ↦ ⟨⟨x, Submodule.mem_top⟩, hx, hz⟩⟩

/-- Monotonicity of the numerical range under operator extension `A ≤ B`. -/
@[gcongr]
theorem numericalRange_mono {A B : E →ₗ.[𝕜] E} (h : A ≤ B) :
    numericalRange A ⊆ numericalRange B := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz
  refine mem_numericalRange_iff.mpr ⟨⟨x, h.1 x.property⟩, hx, ?_⟩
  rw [← h.2 (x := x) (y := ⟨x, h.1 x.property⟩) rfl]

/-- The numerical range of the zero-domain operator `⊥` is empty. -/
@[simp]
theorem bot_numericalRange : numericalRange (⊥ : E →ₗ.[𝕜] E) = ∅ := by
  ext z
  simp only [mem_numericalRange_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨x, hx⟩, hnorm, -⟩
  change x ∈ (⊥ : Submodule 𝕜 E) at hx
  rw [Submodule.mem_bot] at hx
  subst hx
  simp at hnorm

end Seminormed

section Convexity

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private lemma convex_numericalRange_of_isometry {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace 𝕜 K] [FiniteDimensional 𝕜 K]
    (A : E →ₗ.[𝕜] E) (ι : K →ₗ[𝕜] A.domain)
    (hι_inner : ∀ u v : K, ⟪(ι u : E), (ι v : E)⟫_𝕜 = ⟪u, v⟫_𝕜)
    (u₀ u₁ : K) (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) :
    ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • ⟪((ι u₀ : A.domain) : E), A (ι u₀)⟫_𝕜 +
        b • ⟪((ι u₁ : A.domain) : E), A (ι u₁)⟫_𝕜 ∈ numericalRange A := by
  intro a b ha hb hab
  have hcomp : CompleteSpace K := FiniteDimensional.completeSpace 𝕜 K
  let φ : K → StrongDual 𝕜 K := fun v ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun u : K ↦ ⟪A (ι v), (ι u : E)⟫_𝕜
        map_add' := fun x y ↦ by simp [map_add, inner_add_right]
        map_smul' := fun c x ↦ by simp [map_smul, inner_smul_right] }
  have hφ_apply : ∀ v u : K, φ v u = ⟪A (ι v), (ι u : E)⟫_𝕜 := fun _ _ ↦ rfl
  have hφ_add : ∀ v₁ v₂ : K, φ (v₁ + v₂) = φ v₁ + φ v₂ := by
    intro v₁ v₂; ext u
    simp [hφ_apply, map_add, _root_.LinearPMap.map_add, inner_add_left]
  have hφ_smul : ∀ (c : 𝕜) (v : K), φ (c • v) = starRingEnd 𝕜 c • φ v := by
    intro c v; ext u
    simp [hφ_apply, map_smul, _root_.LinearPMap.map_smul, inner_smul_left]
  let B_lin : K →ₗ[𝕜] K :=
    { toFun := fun v ↦ (InnerProductSpace.toDual 𝕜 K).symm (φ v)
      map_add' := fun v₁ v₂ ↦ by
        rw [hφ_add, ((InnerProductSpace.toDual 𝕜 K).symm).map_add]
      map_smul' := fun c v ↦ by
        rw [hφ_smul, ((InnerProductSpace.toDual 𝕜 K).symm).map_smulₛₗ]
        simp }
  let B : K →L[𝕜] K := B_lin.toContinuousLinearMap
  have hB_inner : ∀ u v : K, ⟪u, B v⟫_𝕜 = ⟪((ι u : A.domain) : E), A (ι v)⟫_𝕜 := by
    intro u v
    have hdual : ⟪B v, u⟫_𝕜 = ⟪A (ι v), (ι u : E)⟫_𝕜 := by
      change ⟪(InnerProductSpace.toDual 𝕜 K).symm (φ v), u⟫_𝕜 = _
      rw [InnerProductSpace.toDual_symm_apply, hφ_apply]
    simpa only [inner_conj_symm] using congrArg (starRingEnd 𝕜) hdual
  have hw₀ : ⟪((ι u₀ : A.domain) : E), A (ι u₀)⟫_𝕜 ∈ B.numericalRange := by
    rw [← hB_inner u₀ u₀]
    exact B.inner_apply_self_mem_numericalRange hu₀
  have hw₁ : ⟪((ι u₁ : A.domain) : E), A (ι u₁)⟫_𝕜 ∈ B.numericalRange := by
    rw [← hB_inner u₁ u₁]
    exact B.inner_apply_self_mem_numericalRange hu₁
  obtain ⟨w, hw_norm, hw_eq⟩ :=
    ContinuousLinearMap.mem_numericalRange_iff.mp (B.convex_numericalRange hw₀ hw₁ ha hb hab)
  have hw_normE : ‖((ι w : A.domain) : E)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← inner_self_eq_norm_sq (𝕜 := 𝕜),
      hι_inner w w, inner_self_eq_norm_sq (𝕜 := 𝕜), hw_norm, one_pow]
  refine mem_numericalRange_iff.mpr ⟨ι w, hw_normE, ?_⟩
  rw [← hB_inner w w, hw_eq]

/-- **Toeplitz–Hausdorff theorem for unbounded operators**: the numerical range of any partially
defined linear operator on an inner product space over `ℝ` or `ℂ` is convex. -/
theorem convex_numericalRange (A : E →ₗ.[𝕜] E) : Convex ℝ (numericalRange A) := by
  intro z₀ hz₀ z₁ hz₁ a b ha hb hab
  obtain ⟨x₀, hx₀, rfl⟩ := mem_numericalRange_iff.mp hz₀
  obtain ⟨x₁, hx₁, rfl⟩ := mem_numericalRange_iff.mp hz₁
  let K : Submodule 𝕜 A.domain := Submodule.span 𝕜 ({x₀, x₁} : Set A.domain)
  have _ : FiniteDimensional 𝕜 K := FiniteDimensional.span_of_finite 𝕜 (Set.toFinite _)
  let u₀ : K := ⟨x₀, Submodule.subset_span (by simp)⟩
  let u₁ : K := ⟨x₁, Submodule.subset_span (by simp)⟩
  exact convex_numericalRange_of_isometry A K.subtype (fun _ _ ↦ rfl) u₀ u₁ hx₀ hx₁ ha hb hab

private theorem exists_mem_and_notMem_numericalRange_euclideanSpace :
    ∃ A : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2),
      A.domain ≠ ⊤ ∧ (1 : ℂ) ∈ numericalRange A ∧ (0 : ℂ) ∉ numericalRange A := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let A : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { domain := Submodule.span ℂ {e₀}
      toFun := Submodule.subtype _ }
  refine ⟨A, ?_, ?_, ?_⟩
  · intro htop
    have he₁_mem : e₁ ∈ Submodule.span ℂ {e₀} := by
      change e₁ ∈ A.domain
      rw [htop]
      exact Submodule.mem_top
    rw [Submodule.mem_span_singleton] at he₁_mem
    obtain ⟨c, hc⟩ := he₁_mem
    have h1 : (c • e₀) 1 = e₁ 1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hc
    simp [e₀, e₁] at h1
  · refine mem_numericalRange_iff.mpr ⟨⟨e₀, Submodule.mem_span_singleton_self e₀⟩, he₀_norm, ?_⟩
    change ⟪e₀, e₀⟫_ℂ = 1
    rw [inner_self_eq_norm_sq_to_K, he₀_norm]
    norm_num
  · intro h0
    obtain ⟨x, hx_norm, hx_eq⟩ := mem_numericalRange_iff.mp h0
    change ⟪(x : EuclideanSpace ℂ (Fin 2)), (x : EuclideanSpace ℂ (Fin 2))⟫_ℂ = 0 at hx_eq
    rw [inner_self_eq_norm_sq_to_K, hx_norm] at hx_eq
    norm_num at hx_eq

example :
    ∃ A : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2),
      A.domain ≠ ⊤ ∧ (1 : ℂ) ∈ numericalRange A ∧ (0 : ℂ) ∉ numericalRange A :=
  exists_mem_and_notMem_numericalRange_euclideanSpace

end Convexity

end PaperLib.LinearPMap

/-! ### Support Functions and Half-Open Conjugate Segments on `ℂ` -/

namespace PaperLib.Complex

open _root_.Complex

/-- The *support function* $h_\Omega : \mathbb{C} \to [-\infty, \infty]$ of a subset
$\Omega \subseteq \mathbb{C}$, defined by
$h_\Omega(z) = \sup \{ \mathrm{Re}(z \overline{w}) : w \in \Omega \}$ in `EReal`. -/
noncomputable def supportFunction (Ω : Set ℂ) (z : ℂ) : EReal :=
  sSup ((fun w : ℂ ↦ ((z * star w).re : EReal)) '' Ω)

/-- Definitional equation for `PaperLib.Complex.supportFunction`. -/
theorem supportFunction_def (Ω : Set ℂ) (z : ℂ) :
    supportFunction Ω z = sSup ((fun w : ℂ ↦ ((z * star w).re : EReal)) '' Ω) := by
  rfl

/-- The support function of the empty set is `⊥`. -/
@[simp]
theorem supportFunction_empty (z : ℂ) : supportFunction ∅ z = ⊥ := by
  simp [supportFunction_def]

/-- The support function of a singleton `{w}` is `((z * star w).re : EReal)`. -/
@[simp]
theorem supportFunction_singleton (w z : ℂ) :
    supportFunction {w} z = ((z * star w).re : EReal) := by
  simp [supportFunction_def]

/-- Every element `w ∈ Ω` bounds `supportFunction Ω z` from below by `(z * star w).re`. -/
theorem le_supportFunction {Ω : Set ℂ} {w : ℂ} (hw : w ∈ Ω) (z : ℂ) :
    ((z * star w).re : EReal) ≤ supportFunction Ω z :=
  le_sSup ⟨w, hw, rfl⟩

/-- Upper-bound characterization of `PaperLib.Complex.supportFunction`. -/
@[grind =]
theorem supportFunction_le_iff {Ω : Set ℂ} {z : ℂ} {c : EReal} :
    supportFunction Ω z ≤ c ↔ ∀ w ∈ Ω, ((z * star w).re : EReal) ≤ c := by
  rw [supportFunction_def, sSup_le_iff]
  simp

/-- At `z = 0`, the support function of any nonempty set vanishes. -/
@[simp]
theorem supportFunction_zero_right {Ω : Set ℂ} (hΩ : Ω.Nonempty) :
    supportFunction Ω 0 = 0 := by
  refine le_antisymm (supportFunction_le_iff.mpr fun _ _ ↦ by simp) ?_
  obtain ⟨w, hw⟩ := hΩ
  simpa using le_supportFunction hw 0

/-- When `Ω` is nonempty, `supportFunction Ω z` never takes the value `-∞` (`⊥`), so its image
lies in `(-∞, ∞]`. -/
theorem supportFunction_ne_bot_of_nonempty {Ω : Set ℂ} (hΩ : Ω.Nonempty) (z : ℂ) :
    supportFunction Ω z ≠ ⊥ := by
  obtain ⟨w, hw⟩ := hΩ
  intro hbot
  have hle := le_supportFunction hw z
  rw [hbot] at hle
  exact EReal.coe_ne_bot _ (le_bot_iff.mp hle)

/-- Monotonicity of `PaperLib.Complex.supportFunction` in the set argument. -/
@[gcongr]
theorem supportFunction_mono {Ω₁ Ω₂ : Set ℂ} (h : Ω₁ ⊆ Ω₂) (z : ℂ) :
    supportFunction Ω₁ z ≤ supportFunction Ω₂ z :=
  supportFunction_le_iff.mpr fun _ hw ↦ le_supportFunction (h hw) z

/-- Explicit formula for the support function of the closed right half-plane
`{w : ℂ | 0 ≤ w.re}`: it equals `0` on the nonpositive real axis (`z.im = 0 ∧ z.re ≤ 0`) and
`⊤` (`+∞`) everywhere else. -/
theorem supportFunction_rightHalfPlane (z : ℂ) :
    supportFunction {w : ℂ | 0 ≤ w.re} z =
      if z.im = 0 ∧ z.re ≤ 0 then (0 : EReal) else ⊤ := by
  split_ifs with hz
  · refine le_antisymm ?_ ?_
    · refine supportFunction_le_iff.mpr fun w hw ↦ ?_
      have hre : (z * star w).re = z.re * w.re + z.im * w.im := by simp [mul_re]
      rw [hre, hz.1, zero_mul, add_zero]
      exact EReal.coe_nonpos.mpr (mul_nonpos_of_nonpos_of_nonneg hz.2 hw)
    · simpa using le_supportFunction (w := 0) (by simp) z
  · generalize hS : supportFunction {w : ℂ | 0 ≤ w.re} z = S
    induction S with
    | top => rfl
    | bot =>
      have h0 : (0 : EReal) ≤ supportFunction {w : ℂ | 0 ≤ w.re} z := by
        simpa using le_supportFunction (w := 0) (by simp) z
      rw [hS] at h0
      exact absurd (le_bot_iff.mp h0) (EReal.coe_ne_bot (0 : ℝ))
    | coe M =>
      exfalso
      by_cases hzim : z.im = 0
      · have hzre : 0 < z.re := lt_of_not_ge fun hle ↦ hz ⟨hzim, hle⟩
        let t : ℝ := (max M 0 + 1) / z.re
        have ht : 0 ≤ t := div_nonneg (by positivity) hzre.le
        have hmem : (t : ℂ) ∈ {w : ℂ | 0 ≤ w.re} := by simpa using ht
        have hle := le_supportFunction hmem z
        have hval : (z * star (t : ℂ)).re = max M 0 + 1 := by
          have h1 : (z * star (t : ℂ)).re = z.re * t := by simp [mul_re]
          rw [h1]
          exact mul_div_cancel₀ (max M 0 + 1) hzre.ne'
        rw [hS, hval, EReal.coe_le_coe_iff] at hle
        linarith [le_max_left M 0]
      · let t : ℝ := (max M 0 + 1) / z.im
        let w : ℂ := Complex.I * (t : ℂ)
        have hmem : w ∈ {w : ℂ | 0 ≤ w.re} := by simp [w]
        have hle := le_supportFunction hmem z
        have hval : (z * star w).re = max M 0 + 1 := by
          have h1 : (z * star w).re = z.im * t := by simp [w, mul_re]
          rw [h1, mul_div_cancel₀ _ hzim]
        rw [hS, hval, EReal.coe_le_coe_iff] at hle
        linarith [le_max_left M 0]

/-- The support function of the full complex plane `Set.univ` equals `⊤` (`+∞`) at every nonzero
complex number `z ≠ 0`. -/
theorem supportFunction_univ {z : ℂ} (hz : z ≠ 0) :
    supportFunction Set.univ z = ⊤ := by
  generalize hS : supportFunction Set.univ z = S
  induction S with
  | top => rfl
  | bot =>
    have h0 : (0 : EReal) ≤ supportFunction Set.univ z := by
      simpa using le_supportFunction (w := 0) (Set.mem_univ 0) z
    rw [hS] at h0
    exact absurd (le_bot_iff.mp h0) (EReal.coe_ne_bot (0 : ℝ))
  | coe M =>
    exfalso
    have hnorm : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
    let c : ℝ := (max M 0 + 1) / ‖z‖ ^ 2
    let w : ℂ := (c : ℂ) * z
    have hle := le_supportFunction (Set.mem_univ w) z
    have hval : (z * star w).re = max M 0 + 1 := by
      have hz_mul : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        simpa [Complex.star_def, Complex.normSq_eq_norm_sq] using Complex.mul_conj z
      have hzw : z * star w = ((c * ‖z‖ ^ 2 : ℝ) : ℂ) := by
        calc z * star w = (c : ℂ) * (z * star z) := by
              simp only [w, star_mul', Complex.star_def, conj_ofReal]; ring
          _ = ((c * ‖z‖ ^ 2 : ℝ) : ℂ) := by rw [hz_mul]; push_cast; ring
      rw [hzw, ofReal_re]
      exact div_mul_cancel₀ (max M 0 + 1) hnorm.ne'
    rw [hS, hval, EReal.coe_le_coe_iff] at hle
    linarith [le_max_left M 0]

/-- The half-open horizontal segment $[-\overline{\mu}, \mu) :=
\{-(1 - t)\overline{\mu} + t\mu : t \in [0, 1)\}$ in $\mathbb{C}$. -/
def conjHalfOpenSegment (μ : ℂ) : Set ℂ :=
  (fun t : ℝ ↦ -((1 - t : ℝ) : ℂ) * star μ + (t : ℝ) * μ) '' Set.Ico (0 : ℝ) 1

/-- Definitional equation for `PaperLib.Complex.conjHalfOpenSegment`. -/
theorem conjHalfOpenSegment_def (μ : ℂ) :
    conjHalfOpenSegment μ =
      (fun t : ℝ ↦ -((1 - t : ℝ) : ℂ) * star μ + (t : ℝ) * μ) '' Set.Ico (0 : ℝ) 1 := by
  rfl

/-- Membership characterization for `PaperLib.Complex.conjHalfOpenSegment`. -/
@[grind =]
theorem mem_conjHalfOpenSegment_iff {μ z : ℂ} :
    z ∈ conjHalfOpenSegment μ ↔
      ∃ t : ℝ, (0 ≤ t ∧ t < 1) ∧ -((1 - t : ℝ) : ℂ) * star μ + (t : ℝ) * μ = z := by
  simp [conjHalfOpenSegment_def]

/-- The left endpoint `-star μ` always belongs to `conjHalfOpenSegment μ`. -/
theorem neg_star_mem_conjHalfOpenSegment (μ : ℂ) : -star μ ∈ conjHalfOpenSegment μ :=
  mem_conjHalfOpenSegment_iff.mpr ⟨0, ⟨le_rfl, zero_lt_one⟩, by simp⟩

/-- When `0 < μ.re`, the right endpoint `μ` does not belong to `conjHalfOpenSegment μ`. -/
theorem self_notMem_conjHalfOpenSegment {μ : ℂ} (hμ : 0 < μ.re) :
    μ ∉ conjHalfOpenSegment μ := by
  rw [mem_conjHalfOpenSegment_iff]
  rintro ⟨t, ⟨-, ht1⟩, heq⟩
  have hre := congrArg re heq
  simp at hre
  nlinarith

private theorem exists_mem_and_exists_notMem_conjHalfOpenSegment :
    (∃ z : ℂ, z ∈ conjHalfOpenSegment 1) ∧ (∃ z : ℂ, z ∉ conjHalfOpenSegment 1) :=
  ⟨⟨-1, by simpa using neg_star_mem_conjHalfOpenSegment 1⟩,
    ⟨1, self_notMem_conjHalfOpenSegment (by simp)⟩⟩

example :
    (∃ z : ℂ, z ∈ conjHalfOpenSegment 1) ∧ (∃ z : ℂ, z ∉ conjHalfOpenSegment 1) :=
  exists_mem_and_exists_notMem_conjHalfOpenSegment

private theorem exists_supportFunction_rightHalfPlane_zero_and_top :
    (∃ z : ℂ, supportFunction {w : ℂ | 0 ≤ w.re} z = 0) ∧
      (∃ z : ℂ, supportFunction {w : ℂ | 0 ≤ w.re} z = ⊤) :=
  ⟨⟨-1, by rw [supportFunction_rightHalfPlane]; simp⟩,
    ⟨1, by rw [supportFunction_rightHalfPlane]; simp⟩⟩

example :
    (∃ z : ℂ, supportFunction {w : ℂ | 0 ≤ w.re} z = 0) ∧
      (∃ z : ℂ, supportFunction {w : ℂ | 0 ≤ w.re} z = ⊤) :=
  exists_supportFunction_rightHalfPlane_zero_and_top

/-- Geometric characterization of the half-open horizontal chord `conjHalfOpenSegment μ`: for
distinct complex numbers `lam ≠ μ`, the difference `lam - μ` lies on `(-∞, 0)` and `‖lam‖ ≤ ‖μ‖`
if and only if `0 < μ.re` and `lam ∈ conjHalfOpenSegment μ`. -/
theorem im_eq_zero_and_re_le_zero_and_norm_le_iff_conjHalfOpenSegment
    {lam μ : ℂ} (hne : lam ≠ μ) :
    ((lam - μ).im = 0 ∧ (lam - μ).re ≤ 0 ∧ ‖lam‖ ≤ ‖μ‖) ↔
      0 < μ.re ∧ lam ∈ conjHalfOpenSegment μ := by
  refine ⟨fun ⟨him, hre, hnorm⟩ ↦ ?_, fun ⟨hμre, hmem⟩ ↦ ?_⟩
  · have him_eq : lam.im = μ.im := sub_eq_zero.mp (by simpa using him)
    have hre_ne : lam.re ≠ μ.re := fun h ↦ hne (Complex.ext h him_eq)
    have hre_lt : lam.re < μ.re := lt_of_le_of_ne (by simpa using hre) hre_ne
    have hsq : lam.re ^ 2 + lam.im ^ 2 ≤ μ.re ^ 2 + μ.im ^ 2 := by
      have h1 : ‖lam‖ ^ 2 ≤ ‖μ‖ ^ 2 :=
        (sq_le_sq₀ (norm_nonneg lam) (norm_nonneg μ)).mpr hnorm
      have hl : ‖lam‖ ^ 2 = lam.re ^ 2 + lam.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hm : ‖μ‖ ^ 2 = μ.re ^ 2 + μ.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      linarith
    rw [him_eq] at hsq
    have : lam.re ^ 2 ≤ μ.re ^ 2 := by linarith
    have hsum_nonneg : 0 ≤ lam.re + μ.re := by nlinarith
    have hμre_pos : 0 < μ.re := by linarith
    refine ⟨hμre_pos, mem_conjHalfOpenSegment_iff.mpr ⟨(lam.re + μ.re) / (2 * μ.re), ?_, ?_⟩⟩
    · refine ⟨div_nonneg hsum_nonneg (by positivity), ?_⟩
      rw [div_lt_one (by positivity)]
      linarith
    · set s : ℝ := (lam.re + μ.re) / (2 * μ.re)
      apply Complex.ext
      · have lhs_re : (-((1 - s : ℝ) : ℂ) * star μ + (s : ℝ) * μ).re =
            -(1 - s) * μ.re + s * μ.re := by simp
        rw [lhs_re]
        dsimp only [s]
        field_simp [hμre_pos.ne']
        ring
      · have lhs_im : (-((1 - s : ℝ) : ℂ) * star μ + (s : ℝ) * μ).im =
            (1 - s) * μ.im + s * μ.im := by
          have : (-((1 - s : ℝ) : ℂ) * star μ + (s : ℝ) * μ).im =
              -((s - 1) * μ.im) + s * μ.im := by simp
          linarith
        rw [lhs_im, him_eq]
        ring
  · obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := mem_conjHalfOpenSegment_iff.mp hmem
    have hpt_re : (-((1 - t : ℝ) : ℂ) * star μ + (t : ℝ) * μ).re = (2 * t - 1) * μ.re := by
      have : (-((1 - t : ℝ) : ℂ) * star μ + (t : ℝ) * μ).re =
          -(1 - t) * μ.re + t * μ.re := by simp
      linarith
    have hpt_im : (-((1 - t : ℝ) : ℂ) * star μ + (t : ℝ) * μ).im = μ.im := by
      have : (-((1 - t : ℝ) : ℂ) * star μ + (t : ℝ) * μ).im =
          -((t - 1) * μ.im) + t * μ.im := by simp
      linarith
    have hsub_im : (-((1 - t : ℝ) : ℂ) * star μ + (t : ℝ) * μ - μ).im = 0 := by
      rw [sub_im, hpt_im, sub_self]
    have hsub_re : (-((1 - t : ℝ) : ℂ) * star μ + (t : ℝ) * μ - μ).re ≤ 0 := by
      rw [sub_re, hpt_re]
      nlinarith
    have hnorm : ‖-((1 - t : ℝ) : ℂ) * star μ + (t : ℝ) * μ‖ ≤ ‖μ‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      have hl : ‖-((1 - t : ℝ) : ℂ) * star μ + (t : ℝ) * μ‖ ^ 2 =
          ((2 * t - 1) * μ.re) ^ 2 + μ.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hpt_re, hpt_im]
        ring
      have hm : ‖μ‖ ^ 2 = μ.re ^ 2 + μ.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      have : μ.re ^ 2 - ((2 * t - 1) * μ.re) ^ 2 = 4 * t * (1 - t) * μ.re ^ 2 := by ring
      have hnonneg : 0 ≤ 4 * t * (1 - t) * μ.re ^ 2 :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg μ.re)
      linarith
    exact ⟨hsub_im, hsub_re, hnorm⟩

end PaperLib.Complex
