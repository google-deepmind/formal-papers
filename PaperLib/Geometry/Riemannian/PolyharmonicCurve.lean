module

public import PaperLib.Geometry.PseudoRiemannian.CurveBitension
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local

import PaperLib.Geometry.Riemannian.CurveBienergy
import TauCeti.Geometry.Manifold.Riemannian.Isometry.AlongCurve
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Iterated Covariant Derivatives Along Curves, Polyharmonic Curves, and Maeta's Theorem

Higher-order covariant differentiation along curves on smooth manifolds, the curve `r`-tension
field and `r`-harmonic (polyharmonic) and triharmonic curve predicates, invariance under local and
global Riemannian isometries, the geodesic-to-polyharmonic hierarchy, and Maeta's theorem showing
that no unit-speed proper `r`-harmonic curve exists in a finite-dimensional Euclidean space, paired
with the non-unit-speed quadratic sharpness witness on `ℝ`.

## Main declarations

- `TauCeti.Manifold.iteratedAlongCurveWithin`, `TauCeti.Manifold.iteratedAlongCurve`,
  `TauCeti.Manifold.contMDiffOn_iteratedAlongCurveWithin_lc`,
  `TauCeti.Manifold.contMDiff_iteratedAlongCurve_lc`,
  `TauCeti.Manifold.iteratedAlongCurveWithin_leviCivita_model_space`,
  `TauCeti.Manifold.iteratedAlongCurve_leviCivita_model_space`
- `TauCeti.IsLocalRiemannianIsometry.mfderiv_iteratedAlongCurveWithin`,
  `TauCeti.IsLocalRiemannianIsometry.mfderiv_iteratedAlongCurve`,
  `TauCeti.IsLocalRiemannianIsometry.mfderiv_iteratedAlongCurveWithin_curveVelocityWithin`,
  `TauCeti.IsLocalRiemannianIsometry.mfderiv_iteratedAlongCurve_curveVelocity`
- `TauCeti.Manifold.curvePolyTensionWithin`, `TauCeti.Manifold.curvePolyTension`,
  `TauCeti.Manifold.curveTritensionWithin`, `TauCeti.Manifold.curveTritension`,
  `TauCeti.Manifold.curvePolyTensionWithin_one_eq_curveTensionWithin`,
  `TauCeti.Manifold.curvePolyTensionWithin_two_eq_curveBitensionWithin`,
  `TauCeti.Manifold.curveTritensionWithin_eq`, `TauCeti.Manifold.curveTritension_eq`
- `TauCeti.Manifold.IsPolyharmonicCurveWithin`, `TauCeti.Manifold.IsPolyharmonicCurve`,
  `TauCeti.Manifold.IsProperPolyharmonicCurveWithin`, `TauCeti.Manifold.IsProperPolyharmonicCurve`,
  `TauCeti.Manifold.IsTriharmonicCurveWithin`, `TauCeti.Manifold.IsTriharmonicCurve`,
  `TauCeti.Manifold.IsProperTriharmonicCurveWithin`, `TauCeti.Manifold.IsProperTriharmonicCurve`
- `TauCeti.Manifold.IsHarmonicCurveWithin.isPolyharmonicCurveWithin`,
  `TauCeti.Manifold.IsGeodesicCurveOn.isPolyharmonicCurveWithin`,
  `TauCeti.IsLocalRiemannianIsometry.mfderiv_curvePolyTensionWithin`,
  `TauCeti.IsLocalRiemannianIsometry.mfderiv_curvePolyTension`,
  `TauCeti.RiemannianIsometry.isPolyharmonicCurveWithin_comp_iff`,
  `TauCeti.RiemannianIsometry.isPolyharmonicCurve_comp_iff`,
  `TauCeti.RiemannianIsometry.isProperPolyharmonicCurveWithin_comp_iff`,
  `TauCeti.RiemannianIsometry.isProperPolyharmonicCurve_comp_iff`,
  `TauCeti.RiemannianIsometry.isProperTriharmonicCurveWithin_comp_iff`,
  `TauCeti.RiemannianIsometry.isProperTriharmonicCurve_comp_iff`
- `TauCeti.Manifold.curvePolyTensionWithin_leviCivita_model_space`,
  `TauCeti.Manifold.curvePolyTension_leviCivita_model_space`,
  `TauCeti.Manifold.not_isProperPolyharmonicCurveWithin_Ioo_model_space`,
  `TauCeti.Manifold.not_isProperPolyharmonicCurve_model_space`,
  `TauCeti.Manifold.isProperPolyharmonicCurve_sq_real`

## References

* Stefano Montaldo, Andrea Ratto, *Triharmonic curves in the 3-dimensional Sol space*,
  arXiv:2404.01963 (2024) (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative Filter Manifold Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Iterated Covariant Derivatives Along a Curve -/

section IteratedAlongCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))

/-- The `k`-th **iterated covariant derivative** `D_t^k V` of a tangent field `V` along a curve
`γ : ℝ → M` within a parameter set `s`, defined recursively by `D_t^0 V = V` and
`D_t^(k + 1) V = D_t (D_t^k V)` via `CovariantDerivative.alongCurveWithin`. -/
def iteratedAlongCurveWithin (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t)) (s : Set ℝ) :
    ℕ → ∀ t, TangentSpace I (γ t)
  | 0 => V
  | k + 1 => alongCurveWithin cov γ (iteratedAlongCurveWithin γ V s k) s

/-- The unrestricted `k`-th **iterated covariant derivative** `D_t^k V` of a tangent field `V`
along `γ : ℝ → M`, equal to `iteratedAlongCurveWithin` on `Set.univ`. -/
def iteratedAlongCurve (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t)) (k : ℕ) (t : ℝ) :
    TangentSpace I (γ t) :=
  iteratedAlongCurveWithin cov γ V Set.univ k t

theorem iteratedAlongCurveWithin_def (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t)) (s : Set ℝ)
    (k : ℕ) (t : ℝ) :
    iteratedAlongCurveWithin cov γ V s k t =
      match k with
      | 0 => V t
      | m + 1 => alongCurveWithin cov γ (iteratedAlongCurveWithin cov γ V s m) s t := by
  cases k <;> rfl

theorem iteratedAlongCurve_def (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t)) (k : ℕ) (t : ℝ) :
    iteratedAlongCurve cov γ V k t = iteratedAlongCurveWithin cov γ V Set.univ k t := by rfl

@[simp, grind =] theorem iteratedAlongCurveWithin_zero (γ : ℝ → M)
    (V : ∀ t, TangentSpace I (γ t)) (s : Set ℝ) (t : ℝ) :
    iteratedAlongCurveWithin cov γ V s 0 t = V t := by rfl

@[simp, grind =] theorem iteratedAlongCurveWithin_succ (γ : ℝ → M)
    (V : ∀ t, TangentSpace I (γ t)) (s : Set ℝ) (k : ℕ) (t : ℝ) :
    iteratedAlongCurveWithin cov γ V s (k + 1) t =
      alongCurveWithin cov γ (iteratedAlongCurveWithin cov γ V s k) s t := by rfl

theorem iteratedAlongCurveWithin_one (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t)) (s : Set ℝ)
    (t : ℝ) :
    iteratedAlongCurveWithin cov γ V s 1 t = alongCurveWithin cov γ V s t := by rfl

@[simp, grind =] theorem iteratedAlongCurveWithin_univ (γ : ℝ → M)
    (V : ∀ t, TangentSpace I (γ t)) (k : ℕ) (t : ℝ) :
    iteratedAlongCurveWithin cov γ V Set.univ k t = iteratedAlongCurve cov γ V k t := by rfl

@[simp, grind =] theorem iteratedAlongCurve_zero (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t))
    (t : ℝ) :
    iteratedAlongCurve cov γ V 0 t = V t := by rfl

@[simp, grind =] theorem iteratedAlongCurve_succ (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t))
    (k : ℕ) (t : ℝ) :
    iteratedAlongCurve cov γ V (k + 1) t =
      alongCurve cov γ (iteratedAlongCurve cov γ V k) t := by
  rw [← iteratedAlongCurveWithin_univ, iteratedAlongCurveWithin_succ]
  have heq : iteratedAlongCurveWithin cov γ V Set.univ k = iteratedAlongCurve cov γ V k :=
    funext fun r ↦ iteratedAlongCurveWithin_univ cov γ V k r
  rw [heq, alongCurveWithin_univ]

theorem iteratedAlongCurve_one (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t)) (t : ℝ) :
    iteratedAlongCurve cov γ V 1 t = alongCurve cov γ V t :=
  iteratedAlongCurve_succ cov γ V 0 t

@[simp] theorem iteratedAlongCurveWithin_zero_section (γ : ℝ → M) (s : Set ℝ) (k : ℕ) (t : ℝ) :
    iteratedAlongCurveWithin cov γ (fun r ↦ (0 : TangentSpace I (γ r))) s k t = 0 := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    have heq : iteratedAlongCurveWithin cov γ (fun r ↦ (0 : TangentSpace I (γ r))) s k =
        fun r ↦ (0 : TangentSpace I (γ r)) := funext ih
    rw [iteratedAlongCurveWithin_succ, heq, alongCurveWithin_zero]

@[simp] theorem iteratedAlongCurve_zero_section (γ : ℝ → M) (k : ℕ) (t : ℝ) :
    iteratedAlongCurve cov γ (fun r ↦ (0 : TangentSpace I (γ r))) k t = 0 :=
  iteratedAlongCurveWithin_zero_section cov γ Set.univ k t

@[simp] theorem iteratedAlongCurveWithin_const_smul (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t))
    (c : ℝ) (s : Set ℝ) (k : ℕ) (t : ℝ) :
    iteratedAlongCurveWithin cov γ (fun r ↦ c • V r) s k t =
      c • iteratedAlongCurveWithin cov γ V s k t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    have heq : iteratedAlongCurveWithin cov γ (fun r ↦ c • V r) s k =
        fun r ↦ c • iteratedAlongCurveWithin cov γ V s k r := funext ih
    rw [iteratedAlongCurveWithin_succ, heq, alongCurveWithin_const_smul,
      iteratedAlongCurveWithin_succ]

@[simp] theorem iteratedAlongCurve_const_smul (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t)) (c : ℝ)
    (k : ℕ) (t : ℝ) :
    iteratedAlongCurve cov γ (fun r ↦ c • V r) k t = c • iteratedAlongCurve cov γ V k t :=
  iteratedAlongCurveWithin_const_smul cov γ V c Set.univ k t

/-- Two tangent fields along `γ` that agree on `𝓝[s] t` and at `t` have the same `k`-th iterated
covariant derivative within `s` at `t`. -/
theorem iteratedAlongCurveWithin_congr {γ : ℝ → M} {V W : ∀ t, TangentSpace I (γ t)}
    {s : Set ℝ} {t : ℝ} (h : ∀ᶠ r in 𝓝[s] t, V r = W r) (ht : V t = W t) (k : ℕ) :
    iteratedAlongCurveWithin cov γ V s k t = iteratedAlongCurveWithin cov γ W s k t := by
  induction k generalizing t with
  | zero => exact ht
  | succ k ih =>
    obtain ⟨U, hUsub, hUopen, htU⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
    have hev : ∀ᶠ r in 𝓝[s] t,
        iteratedAlongCurveWithin cov γ V s k r = iteratedAlongCurveWithin cov γ W s k r := by
      refine Filter.eventually_of_mem (inter_mem_nhdsWithin s (hUopen.mem_nhds htU))
        fun r ⟨hrs, hrU⟩ ↦ ih ?_ (hUsub hrU hrs)
      exact Filter.eventually_of_mem (inter_mem_nhdsWithin s (hUopen.mem_nhds hrU))
        fun y ⟨hys, hyU⟩ ↦ hUsub hyU hys
    rw [iteratedAlongCurveWithin_succ, iteratedAlongCurveWithin_succ,
      alongCurveWithin_congr cov γ _ hev (ih h ht)]

/-- Two tangent fields along `γ` that agree near `t` have the same unrestricted `k`-th iterated
covariant derivative at `t`. -/
theorem iteratedAlongCurve_congr {γ : ℝ → M} {V W : ∀ t, TangentSpace I (γ t)} {t : ℝ}
    (h : ∀ᶠ r in 𝓝 t, V r = W r) (k : ℕ) :
    iteratedAlongCurve cov γ V k t = iteratedAlongCurve cov γ W k t := by
  rw [← iteratedAlongCurveWithin_univ, ← iteratedAlongCurveWithin_univ]
  exact iteratedAlongCurveWithin_congr cov (by rwa [nhdsWithin_univ]) h.self_of_nhds k

/-- When `s` is a neighborhood of `t`, `iteratedAlongCurveWithin` agrees with the unrestricted
`iteratedAlongCurve` at `t` for every order `k`. -/
theorem iteratedAlongCurveWithin_of_mem_nhds (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t))
    {s : Set ℝ} {t : ℝ} (hs : s ∈ 𝓝 t) (k : ℕ) :
    iteratedAlongCurveWithin cov γ V s k t = iteratedAlongCurve cov γ V k t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    have hint : interior s ∈ 𝓝 t := interior_mem_nhds.mpr hs
    have hev : ∀ᶠ r in 𝓝[s] t,
        iteratedAlongCurveWithin cov γ V s k r = iteratedAlongCurve cov γ V k r :=
      Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds hint) fun r hr ↦
        ih (mem_interior_iff_mem_nhds.mp hr)
    rw [iteratedAlongCurveWithin_succ, alongCurveWithin_congr cov γ _ hev (ih hs),
      alongCurveWithin_of_mem_nhds cov γ _ hs, iteratedAlongCurve_succ]

/-- When `s ∈ 𝓝 t`, the `k`-th iterated covariant derivative of `curveVelocityWithin I γ s` within
`s` agrees with the unrestricted `k`-th iterated covariant derivative of `curveVelocity I γ`. -/
theorem iteratedAlongCurveWithin_curveVelocityWithin_of_mem_nhds (γ : ℝ → M) {s : Set ℝ} {t : ℝ}
    (hs : s ∈ 𝓝 t) (k : ℕ) :
    iteratedAlongCurveWithin cov γ (curveVelocityWithin I γ s) s k t =
      iteratedAlongCurve cov γ (curveVelocity I γ) k t := by
  have hint : interior s ∈ 𝓝 t := interior_mem_nhds.mpr hs
  have hvel : ∀ᶠ r in 𝓝[s] t, curveVelocityWithin I γ s r = curveVelocity I γ r :=
    Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds hint) fun r hr ↦
      curveVelocityWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hr)
  rw [iteratedAlongCurveWithin_congr cov hvel (curveVelocityWithin_of_mem_nhds hs) k,
    iteratedAlongCurveWithin_of_mem_nhds cov γ _ hs k]

theorem iteratedAlongCurveWithin_one_curveVelocityWithin (γ : ℝ → M) (s : Set ℝ) (t : ℝ) :
    iteratedAlongCurveWithin cov γ (curveVelocityWithin I γ s) s 1 t =
      curveTensionWithin I cov γ s t := by
  rw [iteratedAlongCurveWithin_one, curveTensionWithin_def, accelerationWithin_def]

theorem iteratedAlongCurve_one_curveVelocity (γ : ℝ → M) (t : ℝ) :
    iteratedAlongCurve cov γ (curveVelocity I γ) 1 t = curveTension I cov γ t := by
  rw [iteratedAlongCurve_one, curveTension_def, acceleration_def]

end IteratedAlongCurve

/-! ### 2. Smoothness of Lifts and Isometry Covariance of Iterated Derivatives -/

section IteratedSmoothness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- On a parameter set `s` with unique derivatives, every iterated Levi-Civita derivative along `γ`
of a tangent field with a `C^∞` tangent-bundle lift on `s` has a `C^∞` tangent-bundle lift on
`s`. -/
theorem contMDiffOn_iteratedAlongCurveWithin_lc {γ : ℝ → M}
    {V : ∀ t, TangentSpace I (γ t)} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (V r)) s) (k : ℕ) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r ↦ TotalSpace.mk' E (γ r)
        (iteratedAlongCurveWithin (leviCivitaConnection I M) γ V s k r)) s := by
  induction k with
  | zero => exact hV
  | succ k ih =>
    let _ : IsManifold I ((⊤ : ℕ∞) + 1) M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsManifold I ((⊤ : ℕ∞) + 1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
    let _ : ContMDiffVectorBundle ((⊤ : ℕ∞) + 1) E (TangentSpace I : M → Type _) I :=
      TangentBundle.contMDiffVectorBundle
    exact CovariantDerivative.contMDiffOn_alongCurveWithin (n := (⊤ : ℕ∞))
      (leviCivitaConnection I M) γ
      (iteratedAlongCurveWithin (leviCivitaConnection I M) γ V s k)
      (fun x ↦ contMDiffCovariantDerivativeOn_leviCivitaConnection (m := ∞) (k := ∞)
        (trivializationAt E (TangentSpace I) x).open_baseSet (by simp) (by simp))
      hs (by simpa using ih)

/-- Every unrestricted iterated Levi-Civita derivative along `γ` of a tangent field with a `C^∞`
tangent-bundle lift has a `C^∞` tangent-bundle lift. -/
theorem contMDiff_iteratedAlongCurve_lc {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)}
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (V r))) (k : ℕ) :
    ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r ↦ TotalSpace.mk' E (γ r)
        (iteratedAlongCurve (leviCivitaConnection I M) γ V k r)) := by
  rw [← contMDiffOn_univ]
  simpa only [iteratedAlongCurveWithin_univ] using
    contMDiffOn_iteratedAlongCurveWithin_lc uniqueDiffOn_univ hV.contMDiffOn k

/-- Along a `C^∞` curve on `s` (with `UniqueDiffOn ℝ s`), every iterated Levi-Civita derivative of
`curveVelocityWithin I γ s` has a `C^∞` tangent-bundle lift on `s`. -/
theorem contMDiffOn_iteratedAlongCurveWithin_curveVelocityWithin_lc {γ : ℝ → M} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s) (k : ℕ) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r ↦ TotalSpace.mk' E (γ r)
        (iteratedAlongCurveWithin (leviCivitaConnection I M) γ
          (curveVelocityWithin I γ s) s k r)) s := by
  have hvel : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r ↦ TotalSpace.mk' E (γ r) (curveVelocityWithin I γ s r)) s :=
    (hγ.contMDiffOn_curveVelocityLiftWithin (m := ∞) (by simp) hs.uniqueMDiffOn).congr
      fun r _ ↦ (curveVelocityLiftWithin_apply γ s r).symm
  exact contMDiffOn_iteratedAlongCurveWithin_lc hs hvel k

/-- Along a globally `C^∞` curve, every unrestricted iterated Levi-Civita derivative of
`curveVelocity I γ` has a `C^∞` tangent-bundle lift. -/
theorem contMDiff_iteratedAlongCurve_curveVelocity_lc {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (k : ℕ) :
    ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r ↦ TotalSpace.mk' E (γ r)
        (iteratedAlongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) k r)) := by
  rw [← contMDiffOn_univ]
  have h := contMDiffOn_iteratedAlongCurveWithin_curveVelocityWithin_lc
    uniqueDiffOn_univ hγ.contMDiffOn k
  exact h.congr fun r hr ↦ congrArg (TotalSpace.mk' E (γ r))
    (iteratedAlongCurveWithin_curveVelocityWithin_of_mem_nhds
      (leviCivitaConnection I M) γ (isOpen_univ.mem_nhds hr) k).symm

end IteratedSmoothness

end TauCeti.Manifold

namespace TauCeti.IsLocalRiemannianIsometry

open TauCeti.Manifold

section IteratedCovariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]

/-- **Local-isometry covariance of iterated covariant derivatives within a parameter set.**
For a local Riemannian isometry `f : M → N` and a tangent field `V` along `γ` with a `C^∞`
tangent-bundle lift on `s` (`UniqueDiffOn ℝ s`, in particular any open set `s`), `df` intertwines
all iterated Levi-Civita derivatives of `V` along `γ` with those of `df(V)` along `f ∘ γ`. -/
theorem mfderiv_iteratedAlongCurveWithin {f : M → N} (hf : IsLocalRiemannianIsometry I J f)
    {γ : ℝ → M} {V : ∀ r, TangentSpace I (γ r)} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (V r)) s)
    (k : ℕ) {t : ℝ} (ht : t ∈ s) :
    mfderiv I J f (γ t)
        (iteratedAlongCurveWithin (leviCivitaConnection I M) γ V s k t) =
      iteratedAlongCurveWithin (leviCivitaConnection J N) (f ∘ γ)
        (fun r ↦ mfderiv I J f (γ r) (V r)) s k t := by
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s :=
    (Bundle.contMDiff_proj (fun x : M ↦ TangentSpace I x) (IB := I)
      (n := ∞)).comp_contMDiffOn hV
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    have hWk := contMDiffOn_iteratedAlongCurveWithin_lc hs hV k
    have hcoord : DifferentiableWithinAt ℝ
        (sectionCoord ℝ (F := E) γ
          (iteratedAlongCurveWithin (leviCivitaConnection I M) γ V s k) (γ t)) s t :=
      differentiableWithinAt_sectionCoord γ _
        ((hWk t ht).mdifferentiableWithinAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
    rw [iteratedAlongCurveWithin_succ, iteratedAlongCurveWithin_succ,
      hf.mfderiv_alongCurveWithin ((hγ.mdifferentiableOn (by simp)) t ht) hcoord]
    exact alongCurveWithin_congr (leviCivitaConnection J N) (f ∘ γ) _
      (eventually_mem_nhdsWithin.mono fun r hr ↦ ih hr) (ih ht)

/-- **Global local-isometry covariance of iterated covariant derivatives.** For a local Riemannian
isometry `f : M → N` and a tangent field `V` along `γ` with a globally `C^∞` tangent-bundle lift,
`df` intertwines every unrestricted iterated Levi-Civita derivative along `γ` with that of `df(V)`
along `f ∘ γ`. -/
theorem mfderiv_iteratedAlongCurve {f : M → N} (hf : IsLocalRiemannianIsometry I J f)
    {γ : ℝ → M} {V : ∀ r, TangentSpace I (γ r)}
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (V r)))
    (k : ℕ) (t : ℝ) :
    mfderiv I J f (γ t) (iteratedAlongCurve (leviCivitaConnection I M) γ V k t) =
      iteratedAlongCurve (leviCivitaConnection J N) (f ∘ γ)
        (fun r ↦ mfderiv I J f (γ r) (V r)) k t := by
  rw [← iteratedAlongCurveWithin_univ, ← iteratedAlongCurveWithin_univ]
  exact hf.mfderiv_iteratedAlongCurveWithin uniqueDiffOn_univ hV.contMDiffOn k (mem_univ t)

/-- Specialization of `mfderiv_iteratedAlongCurveWithin` to `curveVelocityWithin`: for a `C^∞`
curve `γ` on `s` (`UniqueDiffOn ℝ s`), `df` maps `D_t^k γ'` along `γ` to `D_t^k (f ∘ γ)'` along
`f ∘ γ`. -/
theorem mfderiv_iteratedAlongCurveWithin_curveVelocityWithin {f : M → N}
    (hf : IsLocalRiemannianIsometry I J f) {γ : ℝ → M} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s)
    (k : ℕ) {t : ℝ} (ht : t ∈ s) :
    mfderiv I J f (γ t)
        (iteratedAlongCurveWithin (leviCivitaConnection I M) γ
          (curveVelocityWithin I γ s) s k t) =
      iteratedAlongCurveWithin (leviCivitaConnection J N) (f ∘ γ)
        (curveVelocityWithin J (f ∘ γ) s) s k t := by
  have hvel_lift : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r ↦ TotalSpace.mk' E (γ r) (curveVelocityWithin I γ s r)) s :=
    (hγ.contMDiffOn_curveVelocityLiftWithin (m := ∞) (by simp) hs.uniqueMDiffOn).congr
      fun r _ ↦ (curveVelocityLiftWithin_apply γ s r).symm
  have hvel_map : ∀ r ∈ s, mfderiv I J f (γ r) (curveVelocityWithin I γ s r) =
      curveVelocityWithin J (f ∘ γ) s r := fun r hr ↦
    (curveVelocityWithin_map (hf.mdifferentiableAt (γ r)) (hs r hr)
      ((hγ.mdifferentiableOn (by simp)) r hr)).symm
  rw [hf.mfderiv_iteratedAlongCurveWithin hs hvel_lift k ht]
  exact iteratedAlongCurveWithin_congr (leviCivitaConnection J N)
    (eventually_mem_nhdsWithin.mono hvel_map) (hvel_map t ht) k

/-- Specialization of `mfderiv_iteratedAlongCurve` to `curveVelocity`: for a globally `C^∞` curve
`γ`, `df` maps `D_t^k γ'` along `γ` to `D_t^k (f ∘ γ)'` along `f ∘ γ`. -/
theorem mfderiv_iteratedAlongCurve_curveVelocity {f : M → N}
    (hf : IsLocalRiemannianIsometry I J f) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (k : ℕ) (t : ℝ) :
    mfderiv I J f (γ t)
        (iteratedAlongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) k t) =
      iteratedAlongCurve (leviCivitaConnection J N) (f ∘ γ) (curveVelocity J (f ∘ γ)) k t := by
  have h := hf.mfderiv_iteratedAlongCurveWithin_curveVelocityWithin
    uniqueDiffOn_univ hγ.contMDiffOn k (mem_univ t)
  rwa [iteratedAlongCurveWithin_curveVelocityWithin_of_mem_nhds _ γ (isOpen_univ.mem_nhds trivial),
    iteratedAlongCurveWithin_curveVelocityWithin_of_mem_nhds _ (f ∘ γ)
      (isOpen_univ.mem_nhds trivial)] at h

end IteratedCovariance

end TauCeti.IsLocalRiemannianIsometry

namespace TauCeti.Manifold

/-! ### 3. Curve `r`-Tension Field, Polyharmonic Curves, and Triharmonic Curves -/

section PolyharmonicDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

variable (I) (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- The **curve `r`-tension field** (polyharmonic curve operator of order `r`) of `γ : ℝ → M`
within a parameter set `s`: equal to `0` at `r = 0`, and for `r ≥ 1` given by
`D_t^(2r - 1) γ' + ∑_{ℓ = 0}^{r - 2} (-1)^ℓ R(D_t^(2r - 3 - ℓ) γ', D_t^ℓ γ') γ'`. -/
def curvePolyTensionWithin (γ : ℝ → M) (r : ℕ) (s : Set ℝ) (t : ℝ) : TangentSpace I (γ t) :=
  if r = 0 then 0
  else
    iteratedAlongCurveWithin cov γ (curveVelocityWithin I γ s) s (2 * r - 1) t +
      ∑ ℓ : Fin (r - 1), ((-1 : ℝ) ^ (ℓ : ℕ)) •
        cov.curvatureTensor (γ t)
          (iteratedAlongCurveWithin cov γ (curveVelocityWithin I γ s) s (2 * r - 3 - ℓ) t)
          (iteratedAlongCurveWithin cov γ (curveVelocityWithin I γ s) s ℓ t)
          (curveVelocityWithin I γ s t)

/-- The unrestricted **curve `r`-tension field** of `γ : ℝ → M`. -/
def curvePolyTension (γ : ℝ → M) (r : ℕ) (t : ℝ) : TangentSpace I (γ t) :=
  curvePolyTensionWithin I cov γ r Set.univ t

/-- The **curve tritension field** (`r = 3` polyharmonic tension field) of `γ : ℝ → M` within a
parameter set `s`. -/
def curveTritensionWithin (γ : ℝ → M) (s : Set ℝ) (t : ℝ) : TangentSpace I (γ t) :=
  curvePolyTensionWithin I cov γ 3 s t

/-- The unrestricted **curve tritension field** (`r = 3` polyharmonic tension field) of
`γ : ℝ → M`. -/
def curveTritension (γ : ℝ → M) (t : ℝ) : TangentSpace I (γ t) :=
  curvePolyTension I cov γ 3 t

theorem curvePolyTensionWithin_def (γ : ℝ → M) (r : ℕ) (s : Set ℝ) (t : ℝ) :
    curvePolyTensionWithin I cov γ r s t =
      if r = 0 then 0
      else
        iteratedAlongCurveWithin cov γ (curveVelocityWithin I γ s) s (2 * r - 1) t +
          ∑ ℓ : Fin (r - 1), ((-1 : ℝ) ^ (ℓ : ℕ)) •
            cov.curvatureTensor (γ t)
              (iteratedAlongCurveWithin cov γ (curveVelocityWithin I γ s) s (2 * r - 3 - ℓ) t)
              (iteratedAlongCurveWithin cov γ (curveVelocityWithin I γ s) s ℓ t)
              (curveVelocityWithin I γ s t) := by rfl

@[simp, grind =]
theorem curvePolyTensionWithin_univ (γ : ℝ → M) (r : ℕ) (t : ℝ) :
    curvePolyTensionWithin I cov γ r Set.univ t = curvePolyTension I cov γ r t := by rfl

theorem curvePolyTension_def (γ : ℝ → M) (r : ℕ) (t : ℝ) :
    curvePolyTension I cov γ r t = curvePolyTensionWithin I cov γ r Set.univ t := by rfl

@[simp, grind =]
theorem curvePolyTensionWithin_zero (γ : ℝ → M) (s : Set ℝ) (t : ℝ) :
    curvePolyTensionWithin I cov γ 0 s t = 0 := by
  simp [curvePolyTensionWithin_def]

@[simp, grind =]
theorem curvePolyTension_zero (γ : ℝ → M) (t : ℝ) :
    curvePolyTension I cov γ 0 t = 0 :=
  curvePolyTensionWithin_zero I cov γ Set.univ t

theorem curvePolyTensionWithin_of_ne_zero (γ : ℝ → M) {r : ℕ} (hr : r ≠ 0)
    (s : Set ℝ) (t : ℝ) :
    curvePolyTensionWithin I cov γ r s t =
      iteratedAlongCurveWithin cov γ (curveVelocityWithin I γ s) s (2 * r - 1) t +
        ∑ ℓ : Fin (r - 1), ((-1 : ℝ) ^ (ℓ : ℕ)) •
          cov.curvatureTensor (γ t)
            (iteratedAlongCurveWithin cov γ (curveVelocityWithin I γ s) s (2 * r - 3 - ℓ) t)
            (iteratedAlongCurveWithin cov γ (curveVelocityWithin I γ s) s ℓ t)
            (curveVelocityWithin I γ s t) := by
  simp [curvePolyTensionWithin_def, hr]

theorem curvePolyTension_of_ne_zero (γ : ℝ → M) {r : ℕ} (hr : r ≠ 0) (t : ℝ) :
    curvePolyTension I cov γ r t =
      iteratedAlongCurve cov γ (curveVelocity I γ) (2 * r - 1) t +
        ∑ ℓ : Fin (r - 1), ((-1 : ℝ) ^ (ℓ : ℕ)) •
          cov.curvatureTensor (γ t)
            (iteratedAlongCurve cov γ (curveVelocity I γ) (2 * r - 3 - ℓ) t)
            (iteratedAlongCurve cov γ (curveVelocity I γ) ℓ t)
            (curveVelocity I γ t) := by
  have hvel : curveVelocityWithin I γ Set.univ = curveVelocity I γ := curveVelocityWithin_univ
  rw [← curvePolyTensionWithin_univ, curvePolyTensionWithin_of_ne_zero I cov γ hr, hvel]
  simp only [iteratedAlongCurveWithin_univ]

theorem curveTritensionWithin_def (γ : ℝ → M) (s : Set ℝ) (t : ℝ) :
    curveTritensionWithin I cov γ s t = curvePolyTensionWithin I cov γ 3 s t := by rfl

@[simp, grind =]
theorem curveTritensionWithin_univ (γ : ℝ → M) (t : ℝ) :
    curveTritensionWithin I cov γ Set.univ t = curveTritension I cov γ t := by rfl

theorem curveTritension_def (γ : ℝ → M) (t : ℝ) :
    curveTritension I cov γ t = curvePolyTension I cov γ 3 t := by rfl

@[simp]
theorem curvePolyTensionWithin_const (x : M) (r : ℕ) (s : Set ℝ) (t : ℝ) :
    curvePolyTensionWithin I cov (fun _ : ℝ ↦ x) r s t = 0 := by
  by_cases hr : r = 0
  · subst hr; exact curvePolyTensionWithin_zero I cov _ s t
  · have hvel : curveVelocityWithin I (fun _ : ℝ ↦ x) s =
        fun q ↦ (0 : TangentSpace I ((fun _ : ℝ ↦ x) q)) :=
      funext fun _ ↦ curveVelocityWithin_const x
    rw [curvePolyTensionWithin_of_ne_zero I cov _ hr, hvel]
    simp

@[simp] theorem curvePolyTension_const (x : M) (r : ℕ) (t : ℝ) :
    curvePolyTension I cov (fun _ : ℝ ↦ x) r t = 0 :=
  curvePolyTensionWithin_const I cov x r Set.univ t

@[simp] theorem curveTritensionWithin_const (x : M) (s : Set ℝ) (t : ℝ) :
    curveTritensionWithin I cov (fun _ : ℝ ↦ x) s t = 0 :=
  curvePolyTensionWithin_const I cov x 3 s t

@[simp] theorem curveTritension_const (x : M) (t : ℝ) :
    curveTritension I cov (fun _ : ℝ ↦ x) t = 0 :=
  curvePolyTension_const I cov x 3 t

/-- At order `r = 1`, `curvePolyTensionWithin` equals the tension field `curveTensionWithin`. -/
theorem curvePolyTensionWithin_one_eq_curveTensionWithin (γ : ℝ → M) (s : Set ℝ) (t : ℝ) :
    curvePolyTensionWithin I cov γ 1 s t = curveTensionWithin I cov γ s t := by
  have h0 : iteratedAlongCurveWithin cov γ (curveVelocityWithin I γ s) s 0 =
      curveVelocityWithin I γ s := funext fun q ↦ iteratedAlongCurveWithin_zero _ _ _ _ q
  rw [curvePolyTensionWithin_of_ne_zero I cov γ one_ne_zero,
    show 2 * 1 - 1 = 0 + 1 from rfl, iteratedAlongCurveWithin_succ, h0,
    show 1 - 1 = 0 from rfl, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    curveTensionWithin_def, accelerationWithin_def]

/-- At order `r = 1`, `curvePolyTension` equals the unrestricted tension field `curveTension`. -/
theorem curvePolyTension_one_eq_curveTension (γ : ℝ → M) (t : ℝ) :
    curvePolyTension I cov γ 1 t = curveTension I cov γ t := by
  rw [← curvePolyTensionWithin_univ, curvePolyTensionWithin_one_eq_curveTensionWithin,
    curveTensionWithin_univ]

/-- At order `r = 2`, `curvePolyTensionWithin` equals the bitension field `curveBitensionWithin`. -/
theorem curvePolyTensionWithin_two_eq_curveBitensionWithin (γ : ℝ → M) (s : Set ℝ) (t : ℝ) :
    curvePolyTensionWithin I cov γ 2 s t = curveBitensionWithin I cov γ s t := by
  have h0 : iteratedAlongCurveWithin cov γ (curveVelocityWithin I γ s) s 0 =
      curveVelocityWithin I γ s := funext fun q ↦ iteratedAlongCurveWithin_zero _ _ _ _ q
  have h1 : iteratedAlongCurveWithin cov γ (curveVelocityWithin I γ s) s 1 =
      accelerationWithin cov γ s :=
    funext fun q ↦ by rw [iteratedAlongCurveWithin_succ, h0, accelerationWithin_def]
  have h2 : iteratedAlongCurveWithin cov γ (curveVelocityWithin I γ s) s 2 =
      alongCurveWithin cov γ (accelerationWithin cov γ s) s :=
    funext fun q ↦ by rw [iteratedAlongCurveWithin_succ cov γ _ s 1 q, h1]
  rw [curvePolyTensionWithin_of_ne_zero I cov γ two_ne_zero,
    curveBitensionWithin_eq_iterated_alongCurveWithin_add_curvature,
    show 2 * 2 - 1 = 2 + 1 from rfl, iteratedAlongCurveWithin_succ, h2,
    show 2 - 1 = 1 from rfl, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul, iteratedAlongCurveWithin_zero,
    show 2 * 2 - 3 = 1 from rfl, h1]

/-- At order `r = 2`, `curvePolyTension` equals the unrestricted bitension field
`curveBitension`. -/
theorem curvePolyTension_two_eq_curveBitension (γ : ℝ → M) (t : ℝ) :
    curvePolyTension I cov γ 2 t = curveBitension I cov γ t := by
  rw [← curvePolyTensionWithin_univ, curvePolyTensionWithin_two_eq_curveBitensionWithin,
    curveBitensionWithin_univ]

/-- Explicit three-term expansion of `curveTritensionWithin` (`r = 3`):
`D_t^5 γ' + R(D_t^3 γ', γ') γ' - R(D_t^2 γ', D_t γ') γ'`. -/
theorem curveTritensionWithin_eq (γ : ℝ → M) (s : Set ℝ) (t : ℝ) :
    curveTritensionWithin I cov γ s t =
      iteratedAlongCurveWithin cov γ (curveVelocityWithin I γ s) s 5 t +
        cov.curvatureTensor (γ t)
          (iteratedAlongCurveWithin cov γ (curveVelocityWithin I γ s) s 3 t)
          (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t) -
        cov.curvatureTensor (γ t)
          (iteratedAlongCurveWithin cov γ (curveVelocityWithin I γ s) s 2 t)
          (iteratedAlongCurveWithin cov γ (curveVelocityWithin I γ s) s 1 t)
          (curveVelocityWithin I γ s t) := by
  rw [curveTritensionWithin_def, curvePolyTensionWithin_of_ne_zero I cov γ (by decide)]
  simp only [Nat.reduceMul, Nat.reduceSub, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
    pow_zero, pow_one, Nat.sub_zero, one_smul, neg_one_smul, iteratedAlongCurveWithin_zero]
  abel

/-- Explicit three-term expansion of `curveTritension` (`r = 3`):
`D_t^5 γ' + R(D_t^3 γ', γ') γ' - R(D_t^2 γ', D_t γ') γ'`. -/
theorem curveTritension_eq (γ : ℝ → M) (t : ℝ) :
    curveTritension I cov γ t =
      iteratedAlongCurve cov γ (curveVelocity I γ) 5 t +
        cov.curvatureTensor (γ t)
          (iteratedAlongCurve cov γ (curveVelocity I γ) 3 t)
          (curveVelocity I γ t) (curveVelocity I γ t) -
        cov.curvatureTensor (γ t)
          (iteratedAlongCurve cov γ (curveVelocity I γ) 2 t)
          (iteratedAlongCurve cov γ (curveVelocity I γ) 1 t)
          (curveVelocity I γ t) := by
  rw [curveTritension_def, curvePolyTension_of_ne_zero I cov γ (by decide)]
  simp only [Nat.reduceMul, Nat.reduceSub, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
    pow_zero, pow_one, Nat.sub_zero, one_smul, neg_one_smul, iteratedAlongCurve_zero]
  abel

/-- When `s ∈ 𝓝 t`, `curvePolyTensionWithin` agrees with `curvePolyTension` at `t`. -/
theorem curvePolyTensionWithin_of_mem_nhds (γ : ℝ → M) (r : ℕ) {s : Set ℝ} {t : ℝ}
    (hs : s ∈ 𝓝 t) :
    curvePolyTensionWithin I cov γ r s t = curvePolyTension I cov γ r t := by
  by_cases hr : r = 0
  · subst hr; simp
  · rw [curvePolyTensionWithin_of_ne_zero I cov γ hr, curvePolyTension_of_ne_zero I cov γ hr]
    simp only [iteratedAlongCurveWithin_curveVelocityWithin_of_mem_nhds cov γ hs,
      curveVelocityWithin_of_mem_nhds hs]

/-- When `s ∈ 𝓝 t`, `curveTritensionWithin` agrees with `curveTritension` at `t`. -/
theorem curveTritensionWithin_of_mem_nhds (γ : ℝ → M) {s : Set ℝ} {t : ℝ} (hs : s ∈ 𝓝 t) :
    curveTritensionWithin I cov γ s t = curveTritension I cov γ t :=
  curvePolyTensionWithin_of_mem_nhds I cov γ 3 hs

/-- A curve `γ : ℝ → M` is **`r`-harmonic** (polyharmonic of order `r`) on `s` with respect to
`cov` if its `r`-tension field `curvePolyTensionWithin` vanishes everywhere on `s`. -/
def IsPolyharmonicCurveWithin (γ : ℝ → M) (r : ℕ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, curvePolyTensionWithin I cov γ r s t = 0

/-- A curve `γ : ℝ → M` is **`r`-harmonic** (polyharmonic of order `r`) on `ℝ` with respect to
`cov` if its unrestricted `r`-tension field vanishes everywhere. -/
def IsPolyharmonicCurve (γ : ℝ → M) (r : ℕ) : Prop :=
  IsPolyharmonicCurveWithin I cov γ r Set.univ

/-- A curve `γ : ℝ → M` is **proper `r`-harmonic** on `s` with respect to `cov` if it is
`r`-harmonic on `s` and *not* harmonic (`r = 1`) on `s`. -/
def IsProperPolyharmonicCurveWithin (γ : ℝ → M) (r : ℕ) (s : Set ℝ) : Prop :=
  IsPolyharmonicCurveWithin I cov γ r s ∧ ¬ IsHarmonicCurveWithin I cov γ s

/-- A curve `γ : ℝ → M` is **proper `r`-harmonic** on `ℝ` with respect to `cov` if it is
`r`-harmonic on `ℝ` and *not* harmonic (`r = 1`) on `ℝ`. -/
def IsProperPolyharmonicCurve (γ : ℝ → M) (r : ℕ) : Prop :=
  IsPolyharmonicCurve I cov γ r ∧ ¬ IsHarmonicCurve I cov γ

/-- A curve `γ : ℝ → M` is **triharmonic** (`3`-harmonic) on `s` with respect to `cov` if its
tritension field vanishes everywhere on `s`. -/
def IsTriharmonicCurveWithin (γ : ℝ → M) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, curveTritensionWithin I cov γ s t = 0

/-- A curve `γ : ℝ → M` is **triharmonic** (`3`-harmonic) on `ℝ` with respect to `cov`. -/
def IsTriharmonicCurve (γ : ℝ → M) : Prop :=
  IsTriharmonicCurveWithin I cov γ Set.univ

/-- A curve `γ : ℝ → M` is **proper triharmonic** on `s` with respect to `cov` if it is triharmonic
on `s` and not harmonic on `s`. -/
def IsProperTriharmonicCurveWithin (γ : ℝ → M) (s : Set ℝ) : Prop :=
  IsTriharmonicCurveWithin I cov γ s ∧ ¬ IsHarmonicCurveWithin I cov γ s

/-- A curve `γ : ℝ → M` is **proper triharmonic** on `ℝ` with respect to `cov` if it is triharmonic
on `ℝ` and not harmonic on `ℝ`. -/
def IsProperTriharmonicCurve (γ : ℝ → M) : Prop :=
  IsTriharmonicCurve I cov γ ∧ ¬ IsHarmonicCurve I cov γ

theorem isPolyharmonicCurveWithin_def (γ : ℝ → M) (r : ℕ) (s : Set ℝ) :
    IsPolyharmonicCurveWithin I cov γ r s ↔
      ∀ t ∈ s, curvePolyTensionWithin I cov γ r s t = 0 := Iff.rfl

@[simp, grind =] theorem isPolyharmonicCurveWithin_iff (γ : ℝ → M) (r : ℕ) (s : Set ℝ) :
    IsPolyharmonicCurveWithin I cov γ r s ↔
      ∀ t ∈ s, curvePolyTensionWithin I cov γ r s t = 0 := Iff.rfl

theorem isPolyharmonicCurveWithin_univ (γ : ℝ → M) (r : ℕ) :
    IsPolyharmonicCurveWithin I cov γ r Set.univ ↔ IsPolyharmonicCurve I cov γ r := Iff.rfl

theorem isPolyharmonicCurve_def (γ : ℝ → M) (r : ℕ) :
    IsPolyharmonicCurve I cov γ r ↔ IsPolyharmonicCurveWithin I cov γ r Set.univ := Iff.rfl

@[simp, grind =] theorem isPolyharmonicCurve_iff (γ : ℝ → M) (r : ℕ) :
    IsPolyharmonicCurve I cov γ r ↔ ∀ t : ℝ, curvePolyTension I cov γ r t = 0 := by
  simp [IsPolyharmonicCurve]

theorem isProperPolyharmonicCurveWithin_def (γ : ℝ → M) (r : ℕ) (s : Set ℝ) :
    IsProperPolyharmonicCurveWithin I cov γ r s ↔
      IsPolyharmonicCurveWithin I cov γ r s ∧ ¬ IsHarmonicCurveWithin I cov γ s := Iff.rfl

@[grind =] theorem isProperPolyharmonicCurveWithin_iff (γ : ℝ → M) (r : ℕ) (s : Set ℝ) :
    IsProperPolyharmonicCurveWithin I cov γ r s ↔
      IsPolyharmonicCurveWithin I cov γ r s ∧ ¬ IsHarmonicCurveWithin I cov γ s := Iff.rfl

theorem isProperPolyharmonicCurve_def (γ : ℝ → M) (r : ℕ) :
    IsProperPolyharmonicCurve I cov γ r ↔
      IsPolyharmonicCurve I cov γ r ∧ ¬ IsHarmonicCurve I cov γ := Iff.rfl

@[grind =] theorem isProperPolyharmonicCurve_iff (γ : ℝ → M) (r : ℕ) :
    IsProperPolyharmonicCurve I cov γ r ↔
      IsPolyharmonicCurve I cov γ r ∧ ¬ IsHarmonicCurve I cov γ := Iff.rfl

theorem isProperPolyharmonicCurveWithin_univ (γ : ℝ → M) (r : ℕ) :
    IsProperPolyharmonicCurveWithin I cov γ r Set.univ ↔
      IsProperPolyharmonicCurve I cov γ r := by
  rw [isProperPolyharmonicCurveWithin_def, isProperPolyharmonicCurve_def,
    isPolyharmonicCurveWithin_univ, isHarmonicCurveWithin_univ]

theorem isTriharmonicCurveWithin_def (γ : ℝ → M) (s : Set ℝ) :
    IsTriharmonicCurveWithin I cov γ s ↔
      ∀ t ∈ s, curveTritensionWithin I cov γ s t = 0 := Iff.rfl

@[simp, grind =] theorem isTriharmonicCurveWithin_iff (γ : ℝ → M) (s : Set ℝ) :
    IsTriharmonicCurveWithin I cov γ s ↔
      ∀ t ∈ s, curveTritensionWithin I cov γ s t = 0 := Iff.rfl

theorem isTriharmonicCurveWithin_univ (γ : ℝ → M) :
    IsTriharmonicCurveWithin I cov γ Set.univ ↔ IsTriharmonicCurve I cov γ := Iff.rfl

theorem isTriharmonicCurve_def (γ : ℝ → M) :
    IsTriharmonicCurve I cov γ ↔ IsTriharmonicCurveWithin I cov γ Set.univ := Iff.rfl

@[simp, grind =] theorem isTriharmonicCurve_iff (γ : ℝ → M) :
    IsTriharmonicCurve I cov γ ↔ ∀ t : ℝ, curveTritension I cov γ t = 0 := by
  simp [IsTriharmonicCurve]

theorem isProperTriharmonicCurveWithin_def (γ : ℝ → M) (s : Set ℝ) :
    IsProperTriharmonicCurveWithin I cov γ s ↔
      IsTriharmonicCurveWithin I cov γ s ∧ ¬ IsHarmonicCurveWithin I cov γ s := Iff.rfl

@[grind =] theorem isProperTriharmonicCurveWithin_iff (γ : ℝ → M) (s : Set ℝ) :
    IsProperTriharmonicCurveWithin I cov γ s ↔
      IsTriharmonicCurveWithin I cov γ s ∧ ¬ IsHarmonicCurveWithin I cov γ s := Iff.rfl

theorem isProperTriharmonicCurve_def (γ : ℝ → M) :
    IsProperTriharmonicCurve I cov γ ↔
      IsTriharmonicCurve I cov γ ∧ ¬ IsHarmonicCurve I cov γ := Iff.rfl

@[grind =] theorem isProperTriharmonicCurve_iff (γ : ℝ → M) :
    IsProperTriharmonicCurve I cov γ ↔
      IsTriharmonicCurve I cov γ ∧ ¬ IsHarmonicCurve I cov γ := Iff.rfl

theorem isProperTriharmonicCurveWithin_univ (γ : ℝ → M) :
    IsProperTriharmonicCurveWithin I cov γ Set.univ ↔ IsProperTriharmonicCurve I cov γ := by
  rw [isProperTriharmonicCurveWithin_def, isProperTriharmonicCurve_def,
    isTriharmonicCurveWithin_univ, isHarmonicCurveWithin_univ]

/-! ### 4. Polyharmonic Hierarchy & Order Bridges -/

/-- Order `r = 0` polyharmonicity within `s` holds trivially by the zero-order guard. -/
theorem isPolyharmonicCurveWithin_zero (γ : ℝ → M) (s : Set ℝ) :
    IsPolyharmonicCurveWithin I cov γ 0 s := by simp

/-- Order `r = 0` polyharmonicity on `ℝ` holds trivially by the zero-order guard. -/
theorem isPolyharmonicCurve_zero (γ : ℝ → M) : IsPolyharmonicCurve I cov γ 0 := by simp

/-- Order `r = 1` polyharmonicity within `s` is equivalent to harmonicity (`IsHarmonicCurveWithin`)
within `s`. -/
theorem isPolyharmonicCurveWithin_one_iff (γ : ℝ → M) (s : Set ℝ) :
    IsPolyharmonicCurveWithin I cov γ 1 s ↔ IsHarmonicCurveWithin I cov γ s := by
  simp [curvePolyTensionWithin_one_eq_curveTensionWithin]

/-- Order `r = 1` polyharmonicity on `ℝ` is equivalent to `IsHarmonicCurve`. -/
theorem isPolyharmonicCurve_one_iff (γ : ℝ → M) :
    IsPolyharmonicCurve I cov γ 1 ↔ IsHarmonicCurve I cov γ := by
  simp [curvePolyTension_one_eq_curveTension]

/-- No curve is proper `1`-harmonic on `s`. -/
@[simp]
theorem not_isProperPolyharmonicCurveWithin_one (γ : ℝ → M) (s : Set ℝ) :
    ¬ IsProperPolyharmonicCurveWithin I cov γ 1 s := by
  rw [isProperPolyharmonicCurveWithin_iff, isPolyharmonicCurveWithin_one_iff]
  exact fun ⟨h, nh⟩ ↦ nh h

/-- No curve is proper `1`-harmonic on `ℝ`. -/
@[simp]
theorem not_isProperPolyharmonicCurve_one (γ : ℝ → M) :
    ¬ IsProperPolyharmonicCurve I cov γ 1 := by
  rw [← isProperPolyharmonicCurveWithin_univ]
  exact not_isProperPolyharmonicCurveWithin_one I cov γ Set.univ

/-- Order `r = 2` polyharmonicity within `s` is equivalent to biharmonicity
(`IsBiharmonicCurveWithin`). -/
theorem isPolyharmonicCurveWithin_two_iff (γ : ℝ → M) (s : Set ℝ) :
    IsPolyharmonicCurveWithin I cov γ 2 s ↔ IsBiharmonicCurveWithin I cov γ s := by
  simp [curvePolyTensionWithin_two_eq_curveBitensionWithin]

/-- Order `r = 2` polyharmonicity on `ℝ` is equivalent to `IsBiharmonicCurve`. -/
theorem isPolyharmonicCurve_two_iff (γ : ℝ → M) :
    IsPolyharmonicCurve I cov γ 2 ↔ IsBiharmonicCurve I cov γ := by
  simp [curvePolyTension_two_eq_curveBitension]

/-- Order `r = 3` polyharmonicity within `s` is equivalent to `IsTriharmonicCurveWithin`. -/
theorem isPolyharmonicCurveWithin_three_iff (γ : ℝ → M) (s : Set ℝ) :
    IsPolyharmonicCurveWithin I cov γ 3 s ↔ IsTriharmonicCurveWithin I cov γ s := by
  simp [curveTritensionWithin_def]

/-- Order `r = 3` polyharmonicity on `ℝ` is equivalent to `IsTriharmonicCurve`. -/
theorem isPolyharmonicCurve_three_iff (γ : ℝ → M) :
    IsPolyharmonicCurve I cov γ 3 ↔ IsTriharmonicCurve I cov γ := by
  simp [curveTritension_def]

/-- Order `r = 3` proper polyharmonicity within `s` is equivalent to
`IsProperTriharmonicCurveWithin`. -/
theorem isProperPolyharmonicCurveWithin_three_iff (γ : ℝ → M) (s : Set ℝ) :
    IsProperPolyharmonicCurveWithin I cov γ 3 s ↔
      IsProperTriharmonicCurveWithin I cov γ s := by
  rw [isProperPolyharmonicCurveWithin_def, isProperTriharmonicCurveWithin_def,
    isPolyharmonicCurveWithin_three_iff]

/-- Order `r = 3` proper polyharmonicity on `ℝ` is equivalent to `IsProperTriharmonicCurve`. -/
theorem isProperPolyharmonicCurve_three_iff (γ : ℝ → M) :
    IsProperPolyharmonicCurve I cov γ 3 ↔ IsProperTriharmonicCurve I cov γ := by
  rw [isProperPolyharmonicCurve_def, isProperTriharmonicCurve_def, isPolyharmonicCurve_three_iff]

variable {I cov}

omit [T2Space M] [cov.ContMDiffCovariantDerivative ∞] in
private theorem iteratedAlongCurveWithin_eq_zero_of_isHarmonicCurveWithin
    {γ : ℝ → M} {s : Set ℝ} (h : IsHarmonicCurveWithin I cov γ s)
    {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : t ∈ s) :
    iteratedAlongCurveWithin cov γ (curveVelocityWithin I γ s) s k t = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction m generalizing t with
  | zero =>
    rw [Nat.zero_add, iteratedAlongCurveWithin_one_curveVelocityWithin]
    exact (isHarmonicCurveWithin_iff I cov γ s).mp h t ht
  | succ m ih =>
    have hev : ∀ᶠ r in 𝓝[s] t,
        iteratedAlongCurveWithin cov γ (curveVelocityWithin I γ s) s (m + 1) r =
          (0 : TangentSpace I (γ r)) :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun r hr ↦ ih hr
    rw [iteratedAlongCurveWithin_succ, alongCurveWithin_congr cov γ _ hev (ih ht),
      alongCurveWithin_zero]

/-- **Every harmonic curve on `s` is `r`-harmonic on `s` for every order `r`.** -/
theorem IsHarmonicCurveWithin.isPolyharmonicCurveWithin {γ : ℝ → M} {s : Set ℝ}
    (h : IsHarmonicCurveWithin I cov γ s) (r : ℕ) :
    IsPolyharmonicCurveWithin I cov γ r s := by
  by_cases hr : r = 0
  · subst hr; exact isPolyharmonicCurveWithin_zero I cov γ s
  · intro t ht
    rw [curvePolyTensionWithin_of_ne_zero I cov γ hr,
      iteratedAlongCurveWithin_eq_zero_of_isHarmonicCurveWithin h (by omega) ht, zero_add]
    refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
    have hℓ := ℓ.isLt
    rw [iteratedAlongCurveWithin_eq_zero_of_isHarmonicCurveWithin h (by omega) ht,
      map_zero, LinearMap.zero_apply, LinearMap.zero_apply, smul_zero]

/-- **Every all-time harmonic curve is `r`-harmonic for every order `r`.** -/
theorem IsHarmonicCurve.isPolyharmonicCurve {γ : ℝ → M}
    (h : IsHarmonicCurve I cov γ) (r : ℕ) :
    IsPolyharmonicCurve I cov γ r := by
  rw [isPolyharmonicCurve_def]
  exact ((isHarmonicCurveWithin_univ I cov γ).mpr h).isPolyharmonicCurveWithin r

/-- Every harmonic curve on `s` is triharmonic on `s`. -/
theorem IsHarmonicCurveWithin.isTriharmonicCurveWithin {γ : ℝ → M} {s : Set ℝ}
    (h : IsHarmonicCurveWithin I cov γ s) :
    IsTriharmonicCurveWithin I cov γ s := by
  rw [← isPolyharmonicCurveWithin_three_iff]
  exact h.isPolyharmonicCurveWithin 3

/-- Every all-time harmonic curve is triharmonic. -/
theorem IsHarmonicCurve.isTriharmonicCurve {γ : ℝ → M}
    (h : IsHarmonicCurve I cov γ) :
    IsTriharmonicCurve I cov γ := by
  rw [← isPolyharmonicCurve_three_iff]
  exact h.isPolyharmonicCurve 3

end PolyharmonicDefs

section GeodesicPolyharmonic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Every geodesic on `s` is harmonic on `s` for the Levi-Civita connection. -/
theorem IsGeodesicCurveOn.isHarmonicCurveWithin {γ : ℝ → M} {s : Set ℝ}
    (h : IsGeodesicCurveOn I γ s) :
    IsHarmonicCurveWithin I (leviCivitaConnection I M) γ s := by
  rw [isHarmonicCurveWithin_iff]
  intro t ht
  rw [curveTensionWithin_def]
  exact h.accelerationWithin_eq_zero t ht

/-- Every all-time geodesic is harmonic on `ℝ` for the Levi-Civita connection. -/
theorem IsGeodesicCurve.isHarmonicCurve {γ : ℝ → M} (h : IsGeodesicCurve I γ) :
    IsHarmonicCurve I (leviCivitaConnection I M) γ := by
  rw [isHarmonicCurve_def]
  exact ((isGeodesicCurveOn_univ (I := I) (γ := γ)).mpr h).isHarmonicCurveWithin

variable [T2Space M]

/-- **Every geodesic on `s` is `r`-harmonic on `s` for every order `r`.** -/
theorem IsGeodesicCurveOn.isPolyharmonicCurveWithin {γ : ℝ → M} {s : Set ℝ}
    (h : IsGeodesicCurveOn I γ s) (r : ℕ) :
    IsPolyharmonicCurveWithin I (leviCivitaConnection I M) γ r s :=
  h.isHarmonicCurveWithin.isPolyharmonicCurveWithin r

/-- **Every all-time geodesic is `r`-harmonic for every order `r`.** -/
theorem IsGeodesicCurve.isPolyharmonicCurve {γ : ℝ → M}
    (h : IsGeodesicCurve I γ) (r : ℕ) :
    IsPolyharmonicCurve I (leviCivitaConnection I M) γ r :=
  h.isHarmonicCurve.isPolyharmonicCurve r

/-- Every geodesic on `s` is triharmonic on `s`. -/
theorem IsGeodesicCurveOn.isTriharmonicCurveWithin {γ : ℝ → M} {s : Set ℝ}
    (h : IsGeodesicCurveOn I γ s) :
    IsTriharmonicCurveWithin I (leviCivitaConnection I M) γ s :=
  h.isHarmonicCurveWithin.isTriharmonicCurveWithin

/-- Every all-time geodesic is triharmonic. -/
theorem IsGeodesicCurve.isTriharmonicCurve {γ : ℝ → M} (h : IsGeodesicCurve I γ) :
    IsTriharmonicCurve I (leviCivitaConnection I M) γ :=
  h.isHarmonicCurve.isTriharmonicCurve

end GeodesicPolyharmonic

end TauCeti.Manifold

/-! ### 5. Invariance of Polyharmonicity Under Local and Global Riemannian Isometries -/

namespace TauCeti

open TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

namespace IsLocalRiemannianIsometry

/-- **Naturality of `curvePolyTensionWithin` under local Riemannian isometries.** Along a `C^∞`
curve on `s` (`UniqueDiffOn ℝ s`, in particular any open set `s`), `df` carries the `r`-tension
field of `γ` to the `r`-tension field of `f ∘ γ`. -/
theorem mfderiv_curvePolyTensionWithin {f : M → N} (hf : IsLocalRiemannianIsometry I J f)
    {γ : ℝ → M} {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s)
    (r : ℕ) {t : ℝ} (ht : t ∈ s) :
    mfderiv I J f (γ t)
        (curvePolyTensionWithin I (leviCivitaConnection I M) γ r s t) =
      curvePolyTensionWithin J (leviCivitaConnection J N) (f ∘ γ) r s t := by
  by_cases hr : r = 0
  · subst hr; simp
  · have hvel : mfderiv I J f (γ t) (curveVelocityWithin I γ s t) =
        curveVelocityWithin J (f ∘ γ) s t :=
      (curveVelocityWithin_map (hf.mdifferentiableAt (γ t)) (hs t ht)
        ((hγ.mdifferentiableOn (by simp)) t ht)).symm
    rw [curvePolyTensionWithin_of_ne_zero I _ γ hr,
      curvePolyTensionWithin_of_ne_zero J _ (f ∘ γ) hr,
      map_add, map_sum,
      hf.mfderiv_iteratedAlongCurveWithin_curveVelocityWithin hs hγ (2 * r - 1) ht]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [map_smul, hf.mfderiv_curvatureTensor,
      hf.mfderiv_iteratedAlongCurveWithin_curveVelocityWithin hs hγ (2 * r - 3 - ℓ) ht,
      hf.mfderiv_iteratedAlongCurveWithin_curveVelocityWithin hs hγ ℓ ht, hvel]
    rfl

/-- **Naturality of `curvePolyTension` under local Riemannian isometries.** Along a globally `C^∞`
curve `γ`, `df` carries the unrestricted `r`-tension field of `γ` to that of `f ∘ γ`. -/
theorem mfderiv_curvePolyTension {f : M → N} (hf : IsLocalRiemannianIsometry I J f)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (r : ℕ) (t : ℝ) :
    mfderiv I J f (γ t) (curvePolyTension I (leviCivitaConnection I M) γ r t) =
      curvePolyTension J (leviCivitaConnection J N) (f ∘ γ) r t :=
  hf.mfderiv_curvePolyTensionWithin uniqueDiffOn_univ hγ.contMDiffOn r (mem_univ t)

/-- Naturality of `curveTritensionWithin` under local Riemannian isometries. -/
theorem mfderiv_curveTritensionWithin {f : M → N} (hf : IsLocalRiemannianIsometry I J f)
    {γ : ℝ → M} {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s)
    {t : ℝ} (ht : t ∈ s) :
    mfderiv I J f (γ t) (curveTritensionWithin I (leviCivitaConnection I M) γ s t) =
      curveTritensionWithin J (leviCivitaConnection J N) (f ∘ γ) s t :=
  hf.mfderiv_curvePolyTensionWithin hs hγ 3 ht

/-- Naturality of `curveTritension` under local Riemannian isometries. -/
theorem mfderiv_curveTritension {f : M → N} (hf : IsLocalRiemannianIsometry I J f)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (t : ℝ) :
    mfderiv I J f (γ t) (curveTritension I (leviCivitaConnection I M) γ t) =
      curveTritension J (leviCivitaConnection J N) (f ∘ γ) t :=
  hf.mfderiv_curvePolyTension hγ 3 t

/-- A `C^∞` curve on `s` (`UniqueDiffOn ℝ s`) is `r`-harmonic exactly when its image under a local
Riemannian isometry is `r`-harmonic on `s`. -/
theorem isPolyharmonicCurveWithin_comp_iff {f : M → N} (hf : IsLocalRiemannianIsometry I J f)
    {γ : ℝ → M} {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s)
    (r : ℕ) :
    IsPolyharmonicCurveWithin J (leviCivitaConnection J N) (f ∘ γ) r s ↔
      IsPolyharmonicCurveWithin I (leviCivitaConnection I M) γ r s := by
  simp only [isPolyharmonicCurveWithin_iff]
  refine forall₂_congr fun t ht ↦ ?_
  rw [← hf.mfderiv_curvePolyTensionWithin hs hγ r ht, map_eq_zero_iff _ (hf.mfderiv_injective _)]

/-- A globally `C^∞` curve is `r`-harmonic on `ℝ` exactly when its image under a local Riemannian
isometry is `r`-harmonic on `ℝ`. -/
theorem isPolyharmonicCurve_comp_iff {f : M → N} (hf : IsLocalRiemannianIsometry I J f)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (r : ℕ) :
    IsPolyharmonicCurve J (leviCivitaConnection J N) (f ∘ γ) r ↔
      IsPolyharmonicCurve I (leviCivitaConnection I M) γ r :=
  hf.isPolyharmonicCurveWithin_comp_iff uniqueDiffOn_univ hγ.contMDiffOn r

end IsLocalRiemannianIsometry

namespace RiemannianIsometry

/-- A Riemannian isometry preserves `r`-harmonicity of `C^∞` curves on any set `s` with unique
derivatives (in particular any open set `s`). -/
theorem isPolyharmonicCurveWithin_comp_iff (Φ : RiemannianIsometry I J M N)
    {γ : ℝ → M} {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s)
    (r : ℕ) :
    IsPolyharmonicCurveWithin J (leviCivitaConnection J N) (Φ ∘ γ) r s ↔
      IsPolyharmonicCurveWithin I (leviCivitaConnection I M) γ r s :=
  Φ.isLocalRiemannianIsometry.isPolyharmonicCurveWithin_comp_iff hs hγ r

/-- A Riemannian isometry preserves all-time `r`-harmonicity of `C^∞` curves. -/
theorem isPolyharmonicCurve_comp_iff (Φ : RiemannianIsometry I J M N)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (r : ℕ) :
    IsPolyharmonicCurve J (leviCivitaConnection J N) (Φ ∘ γ) r ↔
      IsPolyharmonicCurve I (leviCivitaConnection I M) γ r :=
  Φ.isLocalRiemannianIsometry.isPolyharmonicCurve_comp_iff hγ r

/-- A Riemannian isometry preserves triharmonicity of `C^∞` curves on `s` (`UniqueDiffOn ℝ s`). -/
theorem isTriharmonicCurveWithin_comp_iff (Φ : RiemannianIsometry I J M N)
    {γ : ℝ → M} {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s) :
    IsTriharmonicCurveWithin J (leviCivitaConnection J N) (Φ ∘ γ) s ↔
      IsTriharmonicCurveWithin I (leviCivitaConnection I M) γ s := by
  rw [← isPolyharmonicCurveWithin_three_iff, ← isPolyharmonicCurveWithin_three_iff]
  exact Φ.isPolyharmonicCurveWithin_comp_iff hs hγ 3

/-- A Riemannian isometry preserves all-time triharmonicity of `C^∞` curves. -/
theorem isTriharmonicCurve_comp_iff (Φ : RiemannianIsometry I J M N)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) :
    IsTriharmonicCurve J (leviCivitaConnection J N) (Φ ∘ γ) ↔
      IsTriharmonicCurve I (leviCivitaConnection I M) γ := by
  rw [← isPolyharmonicCurve_three_iff, ← isPolyharmonicCurve_three_iff]
  exact Φ.isPolyharmonicCurve_comp_iff hγ 3

/-- A Riemannian isometry preserves **proper `r`-harmonicity** of `C^∞` curves on `s`
(`UniqueDiffOn ℝ s`). -/
theorem isProperPolyharmonicCurveWithin_comp_iff (Φ : RiemannianIsometry I J M N)
    {γ : ℝ → M} {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s)
    (r : ℕ) :
    IsProperPolyharmonicCurveWithin J (leviCivitaConnection J N) (Φ ∘ γ) r s ↔
      IsProperPolyharmonicCurveWithin I (leviCivitaConnection I M) γ r s := by
  rw [isProperPolyharmonicCurveWithin_iff, isProperPolyharmonicCurveWithin_iff,
    ← isPolyharmonicCurveWithin_one_iff, ← isPolyharmonicCurveWithin_one_iff,
    Φ.isPolyharmonicCurveWithin_comp_iff hs hγ r,
    Φ.isPolyharmonicCurveWithin_comp_iff hs hγ 1]

/-- A Riemannian isometry preserves all-time **proper `r`-harmonicity** of `C^∞` curves. -/
theorem isProperPolyharmonicCurve_comp_iff (Φ : RiemannianIsometry I J M N)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (r : ℕ) :
    IsProperPolyharmonicCurve J (leviCivitaConnection J N) (Φ ∘ γ) r ↔
      IsProperPolyharmonicCurve I (leviCivitaConnection I M) γ r := by
  rw [← isProperPolyharmonicCurveWithin_univ, ← isProperPolyharmonicCurveWithin_univ]
  exact Φ.isProperPolyharmonicCurveWithin_comp_iff uniqueDiffOn_univ hγ.contMDiffOn r

/-- A Riemannian isometry preserves **proper triharmonicity** of `C^∞` curves on `s`
(`UniqueDiffOn ℝ s`). -/
theorem isProperTriharmonicCurveWithin_comp_iff (Φ : RiemannianIsometry I J M N)
    {γ : ℝ → M} {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s) :
    IsProperTriharmonicCurveWithin J (leviCivitaConnection J N) (Φ ∘ γ) s ↔
      IsProperTriharmonicCurveWithin I (leviCivitaConnection I M) γ s := by
  rw [← isProperPolyharmonicCurveWithin_three_iff, ← isProperPolyharmonicCurveWithin_three_iff]
  exact Φ.isProperPolyharmonicCurveWithin_comp_iff hs hγ 3

/-- A Riemannian isometry preserves all-time **proper triharmonicity** of `C^∞` curves. -/
theorem isProperTriharmonicCurve_comp_iff (Φ : RiemannianIsometry I J M N)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) :
    IsProperTriharmonicCurve J (leviCivitaConnection J N) (Φ ∘ γ) ↔
      IsProperTriharmonicCurve I (leviCivitaConnection I M) γ := by
  rw [← isProperPolyharmonicCurve_three_iff, ← isProperPolyharmonicCurve_three_iff]
  exact Φ.isProperPolyharmonicCurve_comp_iff hγ 3

end RiemannianIsometry

end TauCeti

/-! ### 6. Model-Space Evaluation, Maeta's Theorem in Euclidean Space, and Sharpness Witness -/

namespace TauCeti.Manifold

section ModelSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem alongCurveWithin_leviCivita_model_space
    (γ : ℝ → E) (V : ∀ r, TangentSpace 𝓘(ℝ, E) (γ r)) (s : Set ℝ) (t : ℝ) :
    NormedSpace.fromTangentSpace (γ t)
        (CovariantDerivative.alongCurveWithin (leviCivitaConnection 𝓘(ℝ, E) E) γ V s t) =
      derivWithin (fun r ↦ NormedSpace.fromTangentSpace (γ r) (V r)) s t := by
  have hcoord : sectionCoord ℝ (F := E) γ V (γ t) =
      fun r ↦ NormedSpace.fromTangentSpace (γ r) (V r) := by
    ext r
    rw [sectionCoord_apply,
      Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ (by simp),
      trivializationAt_model_space_apply]
    rfl
  rw [alongCurveWithin_apply, symmL_trivializationAt_self, alongCurveInChartWithin_apply,
    christoffelMap_leviCivita_model_space, zero_apply, zero_apply, add_zero, hcoord]
  rfl

/-- In a finite-dimensional real inner-product space `E`, the `k`-th iterated Levi-Civita
derivative along `γ` within `s` reduces to `iteratedDerivWithin k` of the vector reading of `V`. -/
theorem iteratedAlongCurveWithin_leviCivita_model_space
    (γ : ℝ → E) (V : ∀ r, TangentSpace 𝓘(ℝ, E) (γ r)) (s : Set ℝ) (k : ℕ) (t : ℝ) :
    NormedSpace.fromTangentSpace (γ t)
        (iteratedAlongCurveWithin (leviCivitaConnection 𝓘(ℝ, E) E) γ V s k t) =
      iteratedDerivWithin k (fun r ↦ NormedSpace.fromTangentSpace (γ r) (V r)) s t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedAlongCurveWithin_succ, alongCurveWithin_leviCivita_model_space,
      show (fun r ↦ NormedSpace.fromTangentSpace (γ r)
          (iteratedAlongCurveWithin (leviCivitaConnection 𝓘(ℝ, E) E) γ V s k r)) =
        iteratedDerivWithin k (fun r ↦ NormedSpace.fromTangentSpace (γ r) (V r)) s from funext ih,
      ← iteratedDerivWithin_succ]

/-- In a finite-dimensional real inner-product space `E`, the unrestricted `k`-th iterated
Levi-Civita derivative along `γ` reduces to `iteratedDeriv k` of the vector reading of `V`. -/
theorem iteratedAlongCurve_leviCivita_model_space
    (γ : ℝ → E) (V : ∀ r, TangentSpace 𝓘(ℝ, E) (γ r)) (k : ℕ) (t : ℝ) :
    NormedSpace.fromTangentSpace (γ t)
        (iteratedAlongCurve (leviCivitaConnection 𝓘(ℝ, E) E) γ V k t) =
      iteratedDeriv k (fun r ↦ NormedSpace.fromTangentSpace (γ r) (V r)) t := by
  rw [← iteratedAlongCurveWithin_univ, iteratedAlongCurveWithin_leviCivita_model_space,
    iteratedDerivWithin_univ]

/-- In a finite-dimensional real inner-product space `E`, the `k`-th iterated Levi-Civita
derivative of `curveVelocityWithin 𝓘(ℝ, E) γ s` within `s` reduces to
`iteratedDerivWithin (k + 1) γ s t`. -/
theorem iteratedAlongCurveWithin_curveVelocityWithin_leviCivita_model_space
    (γ : ℝ → E) (s : Set ℝ) (k : ℕ) (t : ℝ) :
    NormedSpace.fromTangentSpace (γ t)
        (iteratedAlongCurveWithin (leviCivitaConnection 𝓘(ℝ, E) E) γ
          (curveVelocityWithin 𝓘(ℝ, E) γ s) s k t) =
      iteratedDerivWithin (k + 1) γ s t := by
  have hvel : (fun r ↦ NormedSpace.fromTangentSpace (γ r) (curveVelocityWithin 𝓘(ℝ, E) γ s r)) =
      derivWithin γ s := funext fun _ ↦ curveVelocityWithin_eq_derivWithin
  rw [iteratedAlongCurveWithin_leviCivita_model_space, hvel, ← iteratedDerivWithin_succ']

/-- In a finite-dimensional real inner-product space `E`, the unrestricted `k`-th iterated
Levi-Civita derivative of `curveVelocity 𝓘(ℝ, E) γ` reduces to `iteratedDeriv (k + 1) γ t`. -/
theorem iteratedAlongCurve_curveVelocity_leviCivita_model_space
    (γ : ℝ → E) (k : ℕ) (t : ℝ) :
    NormedSpace.fromTangentSpace (γ t)
        (iteratedAlongCurve (leviCivitaConnection 𝓘(ℝ, E) E) γ
          (curveVelocity 𝓘(ℝ, E) γ) k t) =
      iteratedDeriv (k + 1) γ t := by
  have hvel : (fun r ↦ NormedSpace.fromTangentSpace (γ r) (curveVelocity 𝓘(ℝ, E) γ r)) =
      deriv γ := funext fun _ ↦ curveVelocity_eq_deriv
  rw [iteratedAlongCurve_leviCivita_model_space, hvel, ← iteratedDeriv_succ']

/-- In a finite-dimensional real inner-product space `E`, for `1 ≤ r`, `curvePolyTensionWithin`
reduces to `iteratedDerivWithin (2 * r) γ s t` (since the curvature tensor vanishes). -/
theorem curvePolyTensionWithin_leviCivita_model_space
    (γ : ℝ → E) {r : ℕ} (hr : 1 ≤ r) (s : Set ℝ) (t : ℝ) :
    NormedSpace.fromTangentSpace (γ t)
        (curvePolyTensionWithin 𝓘(ℝ, E) (leviCivitaConnection 𝓘(ℝ, E) E) γ r s t) =
      iteratedDerivWithin (2 * r) γ s t := by
  rw [curvePolyTensionWithin_of_ne_zero 𝓘(ℝ, E) _ γ (by omega),
    curvatureTensor_leviCivitaConnection_model_space]
  simp only [LinearMap.zero_apply, smul_zero, Finset.sum_const_zero, add_zero,
    iteratedAlongCurveWithin_curveVelocityWithin_leviCivita_model_space]
  rw [show 2 * r - 1 + 1 = 2 * r by omega]

/-- On an open parameter set `s` in `ℝ`, for `1 ≤ r` and `t ∈ s`, `curvePolyTensionWithin` in a
finite-dimensional inner-product space `E` evaluates to `iteratedDeriv (2 * r) γ t`. -/
theorem curvePolyTensionWithin_leviCivita_model_space_of_isOpen
    (γ : ℝ → E) {r : ℕ} (hr : 1 ≤ r) {s : Set ℝ} (hs : IsOpen s) {t : ℝ} (ht : t ∈ s) :
    NormedSpace.fromTangentSpace (γ t)
        (curvePolyTensionWithin 𝓘(ℝ, E) (leviCivitaConnection 𝓘(ℝ, E) E) γ r s t) =
      iteratedDeriv (2 * r) γ t := by
  rw [curvePolyTensionWithin_leviCivita_model_space γ hr s t, iteratedDerivWithin_of_isOpen hs ht]

/-- In a finite-dimensional real inner-product space `E`, for `1 ≤ r`, the unrestricted
`r`-tension field `curvePolyTension` reduces to `iteratedDeriv (2 * r) γ t`. -/
theorem curvePolyTension_leviCivita_model_space
    (γ : ℝ → E) {r : ℕ} (hr : 1 ≤ r) (t : ℝ) :
    NormedSpace.fromTangentSpace (γ t)
        (curvePolyTension 𝓘(ℝ, E) (leviCivitaConnection 𝓘(ℝ, E) E) γ r t) =
      iteratedDeriv (2 * r) γ t := by
  rw [← curvePolyTensionWithin_univ, curvePolyTensionWithin_leviCivita_model_space γ hr,
    iteratedDerivWithin_univ]

/-- In a finite-dimensional real inner-product space `E`, `curveTritensionWithin` reduces to
`iteratedDerivWithin 6 γ s t`. -/
theorem curveTritensionWithin_leviCivita_model_space (γ : ℝ → E) (s : Set ℝ) (t : ℝ) :
    NormedSpace.fromTangentSpace (γ t)
        (curveTritensionWithin 𝓘(ℝ, E) (leviCivitaConnection 𝓘(ℝ, E) E) γ s t) =
      iteratedDerivWithin 6 γ s t :=
  curvePolyTensionWithin_leviCivita_model_space γ (by decide) s t

/-- In a finite-dimensional real inner-product space `E`, `curveTritension` reduces to
`iteratedDeriv 6 γ t`. -/
theorem curveTritension_leviCivita_model_space (γ : ℝ → E) (t : ℝ) :
    NormedSpace.fromTangentSpace (γ t)
        (curveTritension 𝓘(ℝ, E) (leviCivitaConnection 𝓘(ℝ, E) E) γ t) =
      iteratedDeriv 6 γ t :=
  curvePolyTension_leviCivita_model_space γ (by decide) t

/-! #### Maeta's Theorem in Finite-Dimensional Euclidean Space -/

omit [FiniteDimensional ℝ E] in
private lemma exists_eqOn_polynomial_of_iteratedDeriv_eq_zero {a b : ℝ} (hab : a < b) :
    ∀ (k : ℕ) {g : ℝ → E}, ContDiffOn ℝ (k : ℕ) g (Ioo a b) →
      (∀ t ∈ Ioo a b, iteratedDeriv k g t = 0) →
      ∃ c : ℕ → E, ∀ t ∈ Ioo a b, g t = ∑ j ∈ Finset.range k, t ^ j • c j
  | 0, g, _, hzero => ⟨fun _ ↦ 0, fun t ht ↦ by simpa using hzero t ht⟩
  | k + 1, g, hg, hzero => by
    have hg'_cd : ContDiffOn ℝ (k : ℕ) (deriv g) (Ioo a b) :=
      (hg.derivWithin isOpen_Ioo.uniqueDiffOn (m := (k : ℕ)) (by norm_cast)).congr
        fun t ht ↦ (derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht)).symm
    have hg'_zero : ∀ t ∈ Ioo a b, iteratedDeriv k (deriv g) t = 0 := fun t ht ↦ by
      rw [← iteratedDeriv_succ']; exact hzero t ht
    obtain ⟨c', hc'⟩ := exists_eqOn_polynomial_of_iteratedDeriv_eq_zero hab k hg'_cd hg'_zero
    let P₀ : ℝ → E := fun t ↦ ∑ j ∈ Finset.range k, (t ^ (j + 1) / (j + 1 : ℝ)) • c' j
    have hP₀_deriv : ∀ t : ℝ, HasDerivAt P₀ (∑ j ∈ Finset.range k, t ^ j • c' j) t := fun t ↦ by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      have hj : (j + 1 : ℝ) ≠ 0 := Nat.cast_add_one_ne_zero j
      have hpow : HasDerivAt (fun q : ℝ ↦ q ^ (j + 1) / (j + 1 : ℝ)) (t ^ j) t := by
        refine ((hasDerivAt_pow (j + 1) t).div_const (j + 1 : ℝ)).congr_deriv ?_
        push_cast; field_simp [hj]
      exact hpow.smul_const (c' j)
    let t₀ : ℝ := (a + b) / 2
    have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
    let c₀ : E := g t₀ - P₀ t₀
    have hg_diff : DifferentiableOn ℝ g (Ioo a b) := hg.differentiableOn (by simp)
    have hRHS_diff : DifferentiableOn ℝ (fun t ↦ c₀ + P₀ t) (Ioo a b) := fun t _ ↦
      ((hP₀_deriv t).const_add c₀).differentiableAt.differentiableWithinAt
    have heq : EqOn g (fun t ↦ c₀ + P₀ t) (Ioo a b) :=
      (convex_Ioo a b).eqOn_of_fderivWithin_eq hg_diff hRHS_diff isOpen_Ioo.uniqueDiffOn
        (fun t ht ↦ by
          rw [← toSpanSingleton_derivWithin, ← toSpanSingleton_derivWithin,
            derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht), hc' t ht,
            (((hP₀_deriv t).const_add c₀).hasDerivWithinAt).derivWithin
              (isOpen_Ioo.uniqueDiffOn t ht)])
        ht₀ (by simp [c₀])
    let c : ℕ → E
      | 0 => c₀
      | j + 1 => (j + 1 : ℝ)⁻¹ • c' j
    refine ⟨c, fun t ht ↦ ?_⟩
    rw [heq ht, Finset.sum_range_succ']
    dsimp only
    rw [add_comm c₀ (P₀ t)]
    simp only [c, pow_zero, one_smul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [div_eq_mul_inv, mul_smul]

omit [FiniteDimensional ℝ E] in
private lemma coeff_eq_zero_of_norm_sq_polynomial_eq_const {a b : ℝ} (hab : a < b)
    (c : ℕ → E) :
    ∀ (k : ℕ) {C : ℝ},
      (∀ t ∈ Ioo a b, ‖∑ j ∈ Finset.range k, t ^ j • c j‖ ^ 2 = C) →
      ∀ j, 1 ≤ j → j < k → c j = 0
  | 0, _, _, j, _, hj => absurd hj (Nat.not_lt_zero j)
  | 1, _, _, j, hj1, hj => by omega
  | d + 2, C, hconst, j, hj1, hj => by
    set m := d + 1
    let P : Polynomial ℝ :=
      (∑ i ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m + 1),
        Polynomial.C (inner ℝ (c i) (c l)) * Polynomial.X ^ (i + l)) - Polynomial.C C
    have hPeval : ∀ t ∈ Ioo a b, P.eval t = 0 := fun t ht ↦ by
      have hsq : ‖∑ i ∈ Finset.range (m + 1), t ^ i • c i‖ ^ 2 =
          ∑ i ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m + 1),
            inner ℝ (c i) (c l) * t ^ (i + l) := by
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [real_inner_smul_left, real_inner_smul_right, pow_add]
        ring
      have heval_sum : P.eval t =
          (∑ i ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m + 1),
            inner ℝ (c i) (c l) * t ^ (i + l)) - C := by
        change Polynomial.evalRingHom t P = _
        simp only [P, map_sub, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [heval_sum, ← hsq, hconst t ht, sub_self]
    have hPzero : P = 0 := by
      by_contra hPne
      refine Set.Ioo_infinite hab ((Finset.finite_toSet P.roots.toFinset).subset fun t ht ↦ ?_)
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPne).mpr (hPeval t ht))
    have hcoeff : P.coeff (2 * m) = inner ℝ (c m) (c m) := by
      have hm0 : 2 * m ≠ 0 := by omega
      simp only [P, Polynomial.coeff_sub, Polynomial.finsetSum_coeff,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_of_ne_zero hm0, sub_zero]
      rw [Finset.sum_eq_single m, Finset.sum_eq_single m]
      · simp [show 2 * m = m + m by omega]
      · intro l hl hlm
        rw [Finset.mem_range] at hl
        simp [show 2 * m ≠ m + l by omega]
      · intro hm_mem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm_mem
      · intro i hi him
        rw [Finset.mem_range] at hi
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        rw [Finset.mem_range] at hl
        simp [show 2 * m ≠ i + l by omega]
      · intro hm_mem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm_mem
    have hcm : c m = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      rw [← hcoeff, hPzero, Polynomial.coeff_zero]
    have hconst' : ∀ t ∈ Ioo a b, ‖∑ l ∈ Finset.range m, t ^ l • c l‖ ^ 2 = C := fun t ht ↦ by
      have hsum : ∑ l ∈ Finset.range (m + 1), t ^ l • c l =
          ∑ l ∈ Finset.range m, t ^ l • c l := by
        rw [Finset.sum_range_succ, hcm, smul_zero, add_zero]
      rw [← hsum]; exact hconst t ht
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hlt
    · exact hcm
    · exact coeff_eq_zero_of_norm_sq_polynomial_eq_const hab c m hconst' j hj1 hlt

/-- **Maeta's theorem on an open interval (implication form).** In a finite-dimensional real
inner-product space `E`, any `C^(2r)` unit-speed `r`-harmonic curve (`r ≥ 1`) on a nonempty open
interval `Ioo a b` (`a < b`) is harmonic (an affine geodesic segment) on `Ioo a b`. -/
theorem IsPolyharmonicCurveWithin.isHarmonicCurveWithin_Ioo_model_space
    {γ : ℝ → E} {r : ℕ} {a b : ℝ} (hab : a < b) (hr : 1 ≤ r)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (2 * r : ℕ) γ (Ioo a b))
    (hunit : ∀ t ∈ Ioo a b, ‖curveVelocityWithin 𝓘(ℝ, E) γ (Ioo a b) t‖ = 1)
    (hpoly : IsPolyharmonicCurveWithin 𝓘(ℝ, E) (leviCivitaConnection 𝓘(ℝ, E) E) γ r (Ioo a b)) :
    IsHarmonicCurveWithin 𝓘(ℝ, E) (leviCivitaConnection 𝓘(ℝ, E) E) γ (Ioo a b) := by
  have hγ_cd : ContDiffOn ℝ (2 * r : ℕ) γ (Ioo a b) := contMDiffOn_iff_contDiffOn.mp hγ
  have hd_cd : ContDiffOn ℝ (2 * r - 1 : ℕ) (deriv γ) (Ioo a b) := by
    have h2r : ((2 * r - 1 : ℕ) : ℕ∞ω) + 1 ≤ ((2 * r : ℕ) : ℕ∞ω) := by norm_cast; omega
    exact (hγ_cd.derivWithin isOpen_Ioo.uniqueDiffOn h2r).congr
      fun t ht ↦ (derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht)).symm
  have hd_zero : ∀ t ∈ Ioo a b, iteratedDeriv (2 * r - 1) (deriv γ) t = 0 := fun t ht ↦ by
    rw [← iteratedDeriv_succ', show 2 * r - 1 + 1 = 2 * r by omega,
      ← curvePolyTensionWithin_leviCivita_model_space_of_isOpen γ hr isOpen_Ioo ht,
      (isPolyharmonicCurveWithin_iff _ _ γ r (Ioo a b)).mp hpoly t ht, map_zero]
  obtain ⟨c, hc⟩ := exists_eqOn_polynomial_of_iteratedDeriv_eq_zero hab (2 * r - 1) hd_cd hd_zero
  have hnorm_sq : ∀ t ∈ Ioo a b,
      ‖∑ j ∈ Finset.range (2 * r - 1), t ^ j • c j‖ ^ 2 = (1 : ℝ) := fun t ht ↦ by
    have hv : ‖deriv γ t‖ = 1 := by
      have hu := hunit t ht
      rw [norm_tangentSpace_vectorSpace, curveVelocityWithin_eq_derivWithin,
        derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht)] at hu
      exact hu
    rw [← hc t ht, hv, one_pow]
  have hczero := coeff_eq_zero_of_norm_sq_polynomial_eq_const hab c (2 * r - 1) hnorm_sq
  have hconst_vel : EqOn (derivWithin γ (Ioo a b)) (fun _ ↦ c 0) (Ioo a b) := fun t ht ↦ by
    rw [derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht), hc t ht,
      Finset.sum_eq_single 0]
    · simp
    · intro j hj hj0
      rw [Finset.mem_range] at hj
      rw [hczero j (by omega) hj, smul_zero]
    · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
  rw [isHarmonicCurveWithin_iff]
  intro t ht
  apply (NormedSpace.fromTangentSpace (γ t)).injective
  rw [map_zero, curveTensionWithin_leviCivita_model_space,
    derivWithin_congr hconst_vel (hconst_vel ht), derivWithin_fun_const]

/-- **Maeta's theorem on an open interval:** in a finite-dimensional real inner-product space `E`,
there is no unit-speed proper `r`-harmonic curve (`r ≥ 1`) of class `C^(2r)` (in particular `C^∞`)
on `Ioo a b` (`a < b`). -/
theorem not_isProperPolyharmonicCurveWithin_Ioo_model_space
    {γ : ℝ → E} {r : ℕ} {a b : ℝ} (hab : a < b) (hr : 1 ≤ r)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (2 * r : ℕ) γ (Ioo a b))
    (hunit : ∀ t ∈ Ioo a b, ‖curveVelocityWithin 𝓘(ℝ, E) γ (Ioo a b) t‖ = 1) :
    ¬ IsProperPolyharmonicCurveWithin 𝓘(ℝ, E)
        (leviCivitaConnection 𝓘(ℝ, E) E) γ r (Ioo a b) := fun ⟨hpoly, hnot_harm⟩ ↦
  hnot_harm (hpoly.isHarmonicCurveWithin_Ioo_model_space hab hr hγ hunit)

/-- **Maeta's theorem on `ℝ` (implication form).** Every `C^(2r)` unit-speed `r`-harmonic curve
(`r ≥ 1`) on `ℝ` in a finite-dimensional real inner-product space `E` is harmonic. -/
theorem IsPolyharmonicCurve.isHarmonicCurve_model_space
    {γ : ℝ → E} {r : ℕ} (hr : 1 ≤ r)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (2 * r : ℕ) γ)
    (hunit : ∀ t : ℝ, ‖curveVelocity 𝓘(ℝ, E) γ t‖ = 1)
    (hpoly : IsPolyharmonicCurve 𝓘(ℝ, E) (leviCivitaConnection 𝓘(ℝ, E) E) γ r) :
    IsHarmonicCurve 𝓘(ℝ, E) (leviCivitaConnection 𝓘(ℝ, E) E) γ := by
  rw [isHarmonicCurve_iff]
  intro t
  have ht_mem : t ∈ Ioo (t - 1) (t + 1) := ⟨by linarith, by linarith⟩
  have hpoly_Ioo : IsPolyharmonicCurveWithin 𝓘(ℝ, E) (leviCivitaConnection 𝓘(ℝ, E) E) γ r
      (Ioo (t - 1) (t + 1)) := fun q hq ↦ by
    rw [curvePolyTensionWithin_of_mem_nhds 𝓘(ℝ, E) _ γ r (isOpen_Ioo.mem_nhds hq)]
    exact (isPolyharmonicCurve_iff _ _ γ r).mp hpoly q
  have hunit_Ioo : ∀ q ∈ Ioo (t - 1) (t + 1),
      ‖curveVelocityWithin 𝓘(ℝ, E) γ (Ioo (t - 1) (t + 1)) q‖ = 1 := fun q hq ↦ by
    rw [curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hq)]
    exact hunit q
  have hharm_Ioo := hpoly_Ioo.isHarmonicCurveWithin_Ioo_model_space (by linarith) hr
    hγ.contMDiffOn hunit_Ioo
  rw [← curveTensionWithin_of_mem_nhds 𝓘(ℝ, E) _ (isOpen_Ioo.mem_nhds ht_mem)]
  exact (isHarmonicCurveWithin_iff _ _ γ _).mp hharm_Ioo t ht_mem

/-- **Maeta's theorem on `ℝ`:** in a finite-dimensional real inner-product space `E`, there is no
all-time `C^(2r)` (in particular `C^∞`) unit-speed proper `r`-harmonic curve (`r ≥ 1`). -/
theorem not_isProperPolyharmonicCurve_model_space
    {γ : ℝ → E} {r : ℕ} (hr : 1 ≤ r)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (2 * r : ℕ) γ)
    (hunit : ∀ t : ℝ, ‖curveVelocity 𝓘(ℝ, E) γ t‖ = 1) :
    ¬ IsProperPolyharmonicCurve 𝓘(ℝ, E) (leviCivitaConnection 𝓘(ℝ, E) E) γ r :=
  fun ⟨hpoly, hnot_harm⟩ ↦ hnot_harm (hpoly.isHarmonicCurve_model_space hr hγ hunit)

/-- **Sharpness of the unit-speed hypothesis in Maeta's theorem:** on `ℝ` (`𝓘(ℝ, ℝ)`), the
non-unit-speed quadratic curve `t ↦ t ^ 2` is proper `r`-harmonic for every `r ≥ 2`. -/
theorem isProperPolyharmonicCurve_sq_real {r : ℕ} (hr : 2 ≤ r) :
    IsProperPolyharmonicCurve 𝓘(ℝ, ℝ) (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ)
      (fun t : ℝ ↦ t ^ 2) r := by
  let γ : ℝ → ℝ := fun t ↦ t ^ 2
  have hd1 : deriv γ = fun t : ℝ ↦ 2 * t :=
    funext fun t ↦ by rw [(hasDerivAt_pow 2 t).deriv]; ring
  have hd2 : deriv (deriv γ) = fun _ : ℝ ↦ (2 : ℝ) := by
    rw [hd1]
    exact funext fun t ↦ by rw [((hasDerivAt_id' t).const_mul (2 : ℝ)).deriv, mul_one]
  have hd3 : deriv (deriv (deriv γ)) = fun _ : ℝ ↦ (0 : ℝ) := by
    rw [hd2]; exact deriv_const' (2 : ℝ)
  refine ⟨?_, ?_⟩
  · rw [isPolyharmonicCurve_iff]
    intro t
    apply (NormedSpace.fromTangentSpace (γ t)).injective
    rw [map_zero, curvePolyTension_leviCivita_model_space γ (by omega)]
    obtain ⟨m, hm⟩ : ∃ m, 2 * r = m + 3 := ⟨2 * r - 3, by omega⟩
    rw [hm, iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ', hd3,
      iteratedDeriv_fun_const_zero]
  · intro hharm
    have h0 := congrArg (NormedSpace.fromTangentSpace (γ 0))
      ((isHarmonicCurve_iff 𝓘(ℝ, ℝ) _ γ).mp hharm 0)
    rw [map_zero, curveTension_leviCivita_model_space, hd2] at h0
    norm_num at h0

end ModelSpace

end TauCeti.Manifold

end
