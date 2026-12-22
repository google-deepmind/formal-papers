module

public import PaperLib.Geometry.Euclidean.WaveFront.CurveFlatness
public import PaperLib.Geometry.WaveFront.LegendreCurve

import PaperLib.Analysis.Calculus.SmoothRoot
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Legendre Curvature Criteria for Planar Cusp Singularities

Reuses local smooth $\mathcal{A}$-equivalence `PaperLib.WaveFront.IsCurveAEquivAt` and the
monomial cusp models `PaperLib.WaveFront.cuspModel` from
`PaperLib.Geometry.Euclidean.WaveFront.CurveFlatness`, and proves necessary and sufficient
Legendre curvature recognition criteria for the four foundational cusp singularities of smooth
Legendre curves in the unit tangent bundle of the Euclidean plane `EuclideanSpace ℝ (Fin 2)`
(following Bruce and Gaffney 1982, Porteous 2001, and Fukunaga and Takahashi 2013), proved
strictly under standard Lean axioms:

1. **Cusp type predicate and normal-form helpers**: `IsCuspTypeAt i j γ t₀` (built on
   `PaperLib.WaveFront.IsCurveAEquivAt` and `PaperLib.WaveFront.cuspModel`), germ congruence,
   and `cuspModel_zero_right`.
2. **Necessary and sufficient Legendre curvature cusp criteria**: complete bidirectional (`↔`)
   characterizations at any interior parameter `t₀ ∈ interior I` of a smooth Legendre curve
   `(γ, ν)` in terms of `legendreL I ν` and `legendreBeta I γ ν` for:
   - $3/2$-cusps (`(2, 3)`-cusps): `isThreeTwoCusp_iff`,
   - $5/2$-cusps (`(2, 5)`-cusps): `isFiveTwoCusp_iff`,
   - $4/3$-cusps (`(3, 4)`-cusps): `isFourThreeCusp_iff`,
   - $5/3$-cusps (`(3, 5)`-cusps): `isFiveThreeCusp_iff`.
3. **Canonical Legendre lifts, circle involute cusp, and mutual exclusivity**: canonical global
   Legendre normal lifts `cuspModelNormal i j` for `1 ≤ i < j` (`isLegendreCurveOn_cuspModel`),
   verification that `circleInvolute` has a $(2, 3)$-cusp at `0`
   (`isThreeTwoCusp_circleInvolute_zero`), and pairwise mutual exclusivity of the four cusp types
   (`not_isCurveAEquivAt_cuspModel`, `IsCuspTypeAt.ne_of_cuspTypes`).

## Main declarations

* `LegendreCurve.IsCuspTypeAt`, `LegendreCurve.IsCuspTypeAt.congr`,
  `LegendreCurve.cuspModel_zero_right`.
* `LegendreCurve.isThreeTwoCusp_iff`, `LegendreCurve.isFiveTwoCusp_iff`,
  `LegendreCurve.isFourThreeCusp_iff`, `LegendreCurve.isFiveThreeCusp_iff`.
* `LegendreCurve.cuspModelNormal`, `LegendreCurve.isLegendreCurveOn_cuspModel`,
  `LegendreCurve.isThreeTwoCusp_circleInvolute_zero`,
  `LegendreCurve.not_isCurveAEquivAt_cuspModel`, `LegendreCurve.IsCuspTypeAt.ne_of_cuspTypes`.

## References

* Nozomi Nakatsuyama, Masatomo Takahashi, *Bertrand Legendre curves in the unit tangent bundle
  over Euclidean plane*, arXiv:2604.07905 (2026) (source licensed under CC BY 4.0).
-/

public section

open EuclideanGeometry Filter Set Topology
open scoped ContDiff InnerProductSpace

namespace LegendreCurve

export PaperLib.WaveFront (
  IsCurveAEquivAt isCurveAEquivAt_def isCurveAEquivAt_iff
  IsCurveAEquivAt.refl IsCurveAEquivAt.symm IsCurveAEquivAt.trans
  IsCurveAEquivAt.congr_left IsCurveAEquivAt.congr_right
  IsCurveAEquivAt.of_maps
  cuspModel cuspModel_def cuspModel_apply_zero cuspModel_apply_one
  contDiff_cuspModel
)

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Monomial cusp type predicate -/

/-- Zero-evaluation of the monomial cusp model `cuspModel i j` when `1 ≤ i` and `1 ≤ j`. -/
@[simp, grind =] theorem cuspModel_zero_right {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    cuspModel i j 0 = 0 := by
  ext k; fin_cases k
  · simp [zero_pow (by omega : i ≠ 0)]
  · simp [zero_pow (by omega : j ≠ 0)]

/-- A planar curve `γ : ℝ → ℝ²` has an `(i, j)`-cusp at `t₀` if its germ at `t₀` is locally
smoothly $\mathcal{A}$-equivalent to the germ of `cuspModel i j` at `0`. -/
def IsCuspTypeAt (i j : ℕ) (γ : ℝ → ℝ²) (t₀ : ℝ) : Prop :=
  IsCurveAEquivAt γ (cuspModel i j) t₀ 0

/-- Definitional equality for `LegendreCurve.IsCuspTypeAt`. -/
theorem isCuspTypeAt_def (i j : ℕ) (γ : ℝ → ℝ²) (t₀ : ℝ) :
    IsCuspTypeAt i j γ t₀ = IsCurveAEquivAt γ (cuspModel i j) t₀ 0 := by rfl

/-- Biconditional unfolding of `LegendreCurve.IsCuspTypeAt`. -/
theorem isCuspTypeAt_iff (i j : ℕ) (γ : ℝ → ℝ²) (t₀ : ℝ) :
    IsCuspTypeAt i j γ t₀ ↔ IsCurveAEquivAt γ (cuspModel i j) t₀ 0 := by rfl

/-- Germ congruence for `LegendreCurve.IsCuspTypeAt`. -/
theorem IsCuspTypeAt.congr {i j : ℕ} {γ γ' : ℝ → ℝ²} {t₀ : ℝ}
    (hγ : γ' =ᶠ[𝓝 t₀] γ) (h : IsCuspTypeAt i j γ t₀) :
    IsCuspTypeAt i j γ' t₀ :=
  h.congr_left hγ

/-! ### 2. Local diffeomorphism builders and interior-point translation to `0` -/

private lemma coe_nat_le_infty (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := mod_cast (le_top : (k : ℕ∞) ≤ ⊤)

private lemma eventually_diffAt_of_contDiffAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x₀ : E}
    (hf : ContDiffAt ℝ ∞ f x₀) : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ f x :=
  ((hf.of_le (coe_nat_le_infty 1)).eventually (by simp)).mono fun _ h ↦ h.differentiableAt (by simp)

private lemma exists_localDiffeo1D {ψ : ℝ → ℝ} {c : ℝ}
    (hψ : ContDiffAt ℝ ∞ ψ 0) (hψ0 : ψ 0 = 0) (hd : HasDerivAt ψ c 0) (hc : c ≠ 0) :
    ∃ φ : OpenPartialHomeomorph ℝ ℝ,
      (φ : ℝ → ℝ) = ψ ∧ 0 ∈ φ.source ∧ φ 0 = 0 ∧
      ContDiffAt ℝ ∞ φ 0 ∧ ContDiffAt ℝ ∞ φ.symm 0 ∧ φ.symm 0 = 0 ∧
      (∀ᶠ w in 𝓝 0, φ (φ.symm w) = w) := by
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofContinuousLinearMap
    (c • ContinuousLinearMap.id ℝ ℝ) (c⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    (ContinuousLinearMap.ext fun x ↦ by
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul]
      field_simp [hc])
    (ContinuousLinearMap.ext fun x ↦ by
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul]
      field_simp [hc])
  have hfderiv : HasFDerivAt ψ (e : ℝ →L[ℝ] ℝ) 0 :=
    hd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun x ↦ by simp [e, mul_comm])
  have hstrict : HasStrictFDerivAt ψ (e : ℝ →L[ℝ] ℝ) 0 := hψ.hasStrictFDerivAt hfderiv (by simp)
  let φ : OpenPartialHomeomorph ℝ ℝ := hstrict.toOpenPartialHomeomorph ψ
  have hcoe : (φ : ℝ → ℝ) = ψ := rfl
  have hmem : (0 : ℝ) ∈ φ.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hφ0 : φ 0 = 0 := by rw [hcoe, hψ0]
  have h0_tgt : (0 : ℝ) ∈ φ.target := hφ0 ▸ φ.map_source hmem
  have hsymm0 : φ.symm 0 = 0 := by simpa [hφ0] using φ.left_inv hmem
  refine ⟨φ, hcoe, hmem, hφ0, hcoe ▸ hψ,
    hstrict.contDiffAt_toOpenPartialHomeomorph_symm h0_tgt (by rwa [hsymm0]), hsymm0, ?_⟩
  filter_upwards [φ.open_target.mem_nhds h0_tgt] with w hw; exact φ.right_inv hw

private lemma isCurveAEquivAt_of_localDiffeo2D {γ₁ γ₂ : ℝ → ℝ²}
    {Ψ : ℝ² → ℝ²} {e : ℝ² ≃L[ℝ] ℝ²}
    (hΨ : ContDiffAt ℝ ∞ Ψ (γ₁ 0)) (hΨ0 : Ψ (γ₁ 0) = γ₂ 0)
    (hfderiv : HasFDerivAt Ψ (e : ℝ² →L[ℝ] ℝ²) (γ₁ 0))
    (heq : ∀ᶠ t in 𝓝 0, Ψ (γ₁ t) = γ₂ t) : IsCurveAEquivAt γ₁ γ₂ 0 0 :=
  IsCurveAEquivAt.of_maps rfl contDiffAt_id (by simp) hΨ0 hΨ e hfderiv heq

private lemma isCurveAEquivAt_comp_symm {γ : ℝ → ℝ²} {φ : OpenPartialHomeomorph ℝ ℝ}
    (h0 : (0 : ℝ) ∈ φ.source) (hφ0 : φ 0 = 0)
    (hφ : ContDiffAt ℝ ∞ φ 0) (hφs : ContDiffAt ℝ ∞ φ.symm 0) :
    IsCurveAEquivAt γ (fun u ↦ γ (φ.symm u)) 0 0 := by
  have hsymm0 : φ.symm 0 = 0 := by simpa [hφ0] using φ.left_inv h0
  rw [isCurveAEquivAt_iff]
  refine ⟨φ, OpenPartialHomeomorph.refl ℝ², h0, hφ0, hφ, hφs,
    mem_univ (γ 0), by simp [hsymm0], contDiffAt_id, contDiffAt_id, ?_⟩
  filter_upwards [φ.open_source.mem_nhds h0] with t ht; simp [φ.left_inv ht]

private lemma isCurveAEquivAt_shift (γ : ℝ → ℝ²) (t₀ : ℝ) :
    IsCurveAEquivAt γ (fun s ↦ γ (s + t₀)) t₀ 0 :=
  IsCurveAEquivAt.of_maps (σ := fun t ↦ t - t₀) (sub_self t₀)
    (contDiff_id.sub contDiff_const).contDiffAt (by simp) (by simp) contDiffAt_id
    (ContinuousLinearEquiv.refl ℝ ℝ²) (hasFDerivAt_id _) (Eventually.of_forall fun t ↦ by simp)

private lemma isCuspTypeAt_shift_iff {i j : ℕ} {γ : ℝ → ℝ²} {t₀ : ℝ} (hγ : ContinuousAt γ t₀) :
    IsCuspTypeAt i j γ t₀ ↔ IsCuspTypeAt i j (fun s ↦ γ (s + t₀)) 0 := by
  have hsh := isCurveAEquivAt_shift γ t₀
  have hγ0 : ContinuousAt (fun s ↦ γ (s + t₀)) 0 :=
    ContinuousAt.comp (g := γ) (f := fun s ↦ s + t₀) (by simpa using hγ)
      (continuous_id.add continuous_const).continuousAt
  exact ⟨fun h ↦ (hsh.symm hγ).trans hγ0 h, fun h ↦ hsh.trans hγ h⟩

private lemma derivWithin_eq_deriv_of_mem_interior {I : Set ℝ} (f : ℝ → ℝ)
    {t₀ : ℝ} (ht₀ : t₀ ∈ interior I) :
    derivWithin f I t₀ = deriv f t₀ ∧
      derivWithin (derivWithin f I) I t₀ = iteratedDeriv 2 f t₀ := by
  have hev : derivWithin f I =ᶠ[𝓝 t₀] deriv f :=
    eventually_of_mem (isOpen_interior.mem_nhds ht₀) fun _ ht ↦
      derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht)
  exact ⟨hev.eq_of_nhds, by rw [derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht₀),
    hev.deriv_eq, iteratedDeriv_succ, iteratedDeriv_one]⟩

private lemma deriv_openPartialHomeomorph_ne_zero {φ : OpenPartialHomeomorph ℝ ℝ}
    (h0 : (0 : ℝ) ∈ φ.source) (hφ0 : φ 0 = 0)
    (hφ : ContDiffAt ℝ ∞ φ 0) (hφs : ContDiffAt ℝ ∞ φ.symm 0) :
    deriv φ 0 ≠ 0 ∧ deriv φ.symm 0 * deriv φ 0 = 1 := by
  have hdφ : HasDerivAt φ (deriv φ 0) 0 := (hφ.differentiableAt (by simp)).hasDerivAt
  have hdφs : HasDerivAt φ.symm (deriv φ.symm 0) (φ 0) :=
    hφ0.symm ▸ (hφs.differentiableAt (by simp)).hasDerivAt
  have hev : (φ.symm ∘ φ) =ᶠ[𝓝 0] id :=
    eventually_of_mem (φ.open_source.mem_nhds h0) fun _ ↦ φ.left_inv
  have hmul : deriv φ.symm 0 * deriv φ 0 = 1 :=
    (hdφs.comp 0 hdφ).unique ((hasDerivAt_id 0).congr_of_eventuallyEq hev)
  exact ⟨fun hz ↦ by simp [hz] at hmul, hmul⟩

private lemma planarCross_fderiv_diffeo_ne_zero {Φ : OpenPartialHomeomorph ℝ² ℝ²} {p₀ : ℝ²}
    (hp₀ : p₀ ∈ Φ.source) (hΦ0 : Φ p₀ = 0)
    (hΦ : ContDiffAt ℝ ∞ Φ p₀) (hΦs : ContDiffAt ℝ ∞ Φ.symm 0) {u : ℝ²} (hu : ‖u‖ = 1) :
    planarCross (fderiv ℝ Φ p₀ u) (fderiv ℝ Φ p₀ (rot90 u)) ≠ 0 := by
  have hdΦ : HasFDerivAt Φ (fderiv ℝ Φ p₀) p₀ := (hΦ.differentiableAt (by simp)).hasFDerivAt
  have hdΦs : HasFDerivAt Φ.symm (fderiv ℝ Φ.symm 0) (Φ p₀) :=
    hΦ0.symm ▸ (hΦs.differentiableAt (by simp)).hasFDerivAt
  have hev : (Φ.symm ∘ Φ) =ᶠ[𝓝 p₀] id :=
    eventually_of_mem (Φ.open_source.mem_nhds hp₀) fun _ ↦ Φ.left_inv
  have hclm : (fderiv ℝ Φ.symm 0).comp (fderiv ℝ Φ p₀) = ContinuousLinearMap.id ℝ ℝ² :=
    (hdΦs.comp p₀ hdΦ).unique ((hasFDerivAt_id p₀).congr_of_eventuallyEq hev)
  have hdet_mul : LinearMap.det (fderiv ℝ Φ.symm 0).toLinearMap *
      LinearMap.det (fderiv ℝ Φ p₀).toLinearMap = 1 := by
    rw [← LinearMap.det_comp, show (fderiv ℝ Φ.symm 0).toLinearMap.comp
      (fderiv ℝ Φ p₀).toLinearMap = LinearMap.id from LinearMap.ext fun x ↦
        DFunLike.congr_fun hclm x, LinearMap.det_id]
  have hdet2 := planarCross_comp_linearMap (fderiv ℝ Φ p₀).toLinearMap u (rot90 u)
  simp only [ContinuousLinearMap.coe_coe, planarCross_self_rot90, hu, one_pow, mul_one] at hdet2
  rw [hdet2]; exact fun hz ↦ by simp [hz] at hdet_mul

/-! ### 3. Converse direction: cusp equivalence implies curvature conditions -/

private structure LocalFrame (γ ν : ℝ → ℝ²) (ℓ β : ℝ → ℝ) (r : ℝ) : Prop where
  hr : 0 < r
  hγ : ContDiffOn ℝ ∞ γ (Ioo (-r) r)
  hν : ContDiffOn ℝ ∞ ν (Ioo (-r) r)
  hν1 : ∀ s ∈ Ioo (-r) r, ‖ν s‖ = 1
  hdγ : ∀ s ∈ Ioo (-r) r, HasDerivAt γ (β s • rot90 (ν s)) s
  hdν : ∀ s ∈ Ioo (-r) r, HasDerivAt ν (ℓ s • rot90 (ν s)) s
  hℓ : ContDiffOn ℝ ∞ ℓ (Ioo (-r) r)
  hβ : ContDiffOn ℝ ∞ β (Ioo (-r) r)

private lemma LocalFrame.mem_nhds {γ ν ℓ β r} (F : LocalFrame γ ν ℓ β r) :
    Ioo (-r) r ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds ⟨by linarith [F.hr], by linarith [F.hr]⟩

private lemma LocalFrame.contDiffAt_zero {γ ν ℓ β r} (F : LocalFrame γ ν ℓ β r) :
    ContDiffAt ℝ ∞ γ 0 ∧ ContDiffAt ℝ ∞ ℓ 0 ∧ ContDiffAt ℝ ∞ β 0 :=
  ⟨F.hγ.contDiffAt F.mem_nhds, F.hℓ.contDiffAt F.mem_nhds, F.hβ.contDiffAt F.mem_nhds⟩

private lemma LocalFrame.hdμ {γ ν ℓ β r} (F : LocalFrame γ ν ℓ β r) {s : ℝ}
    (hs : s ∈ Ioo (-r) r) : HasDerivAt (fun u ↦ rot90 (ν u)) (-ℓ s • ν s) s :=
  (hasDerivAt_rot90_comp (F.hdν s hs)).congr_deriv
    (by rw [rot90_smul, rot90_rot90, smul_neg, neg_smul])

private lemma hasDerivAt_cuspModel (i j : ℕ) (u : ℝ) :
    HasDerivAt (cuspModel i j)
      (WithLp.toLp 2 ![(i : ℝ) * u ^ (i - 1), (j : ℝ) * u ^ (j - 1)]) u := by
  have hi_d : HasDerivAt (fun t : ℝ ↦ t ^ i) ((i : ℝ) * u ^ (i - 1)) u := hasDerivAt_pow i u
  have hj_d : HasDerivAt (fun t : ℝ ↦ t ^ j) ((j : ℝ) * u ^ (j - 1)) u := hasDerivAt_pow j u
  have hsum := (hi_d.smul_const (WithLp.toLp 2 ![1, 0] : ℝ²)).add
    (hj_d.smul_const (WithLp.toLp 2 ![0, 1] : ℝ²))
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · ext k; fin_cases k <;> simp [cuspModel_def]
  · ext k; fin_cases k <;> simp

private lemma converse_cusp_orders {γ ν : ℝ → ℝ²} {ℓ β : ℝ → ℝ} {r : ℝ}
    (F : LocalFrame γ ν ℓ β r) {i j : ℕ} (hi : 2 ≤ i) (hij : i < j)
    (hcusp : IsCuspTypeAt i j γ 0) :
    ((∀ m < i - 1, iteratedDeriv m β 0 = 0) ∧ iteratedDeriv (i - 1) β 0 ≠ 0) ∧
    ∃ v₁ q₁ w₁ : ℝ → ℝ, ContDiffAt ℝ ∞ v₁ 0 ∧ ContDiffAt ℝ ∞ q₁ 0 ∧ ContDiffAt ℝ ∞ w₁ 0 ∧
      w₁ 0 ≠ 0 ∧ (∀ m < j - i, iteratedDeriv m v₁ 0 = 0) ∧ iteratedDeriv (j - i) v₁ 0 ≠ 0 ∧
      (deriv v₁ =ᶠ[𝓝 0] fun s ↦ β s * q₁ s - ℓ s * w₁ s) ∧
      (β 0 = 0 → ℓ 0 = 0 → deriv q₁ 0 = 0 ∧ deriv w₁ 0 = 0) := by
  have h0_mem : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith [F.hr], by linarith [F.hr]⟩
  have hI_nhds := F.mem_nhds
  let μ : ℝ → ℝ² := fun s ↦ rot90 (ν s)
  have hγ0_cd : ContDiffAt ℝ ∞ γ 0 := F.hγ.contDiffAt hI_nhds
  have hν0_cd : ContDiffAt ℝ ∞ ν 0 := F.hν.contDiffAt hI_nhds
  have hμ0_cd : ContDiffAt ℝ ∞ μ 0 := contDiffAt_rot90_comp hν0_cd
  rw [isCuspTypeAt_iff, isCurveAEquivAt_iff] at hcusp
  obtain ⟨φ, Φ, hφ_src, hφ0, hφ_cd, hφs_cd, hΦ_src, hΦ0_raw, hΦ_cd, hΦs_cd_raw, heq⟩ := hcusp
  have hΦ0 : Φ (γ 0) = 0 := by rwa [cuspModel_zero_right (by omega) (by omega)] at hΦ0_raw
  have hΦs_cd : ContDiffAt ℝ ∞ Φ.symm 0 := by
    rwa [cuspModel_zero_right (by omega) (by omega)] at hΦs_cd_raw
  have ⟨hdφ0_ne, _⟩ := deriv_openPartialHomeomorph_ne_zero hφ_src hφ0 hφ_cd hφs_cd
  obtain ⟨gφ, hgφ_cd, hgφ0, hφ_fac⟩ := ContDiff.exists_contDiffAt_eq_pow_mul_zero (k := 1) hφ_cd
    (fun m hm ↦ by interval_cases m; simpa using hφ0)
  have hgφ0_ne : gφ 0 ≠ 0 := (by simpa using hgφ0 : gφ 0 = deriv φ 0) ▸ hdφ0_ne
  have hφ_eq_mul : ∀ s : ℝ, φ s = s * gφ s := fun s ↦ by simpa using hφ_fac s
  let V : ℝ → ℝ² := fun s ↦ fderiv ℝ Φ (γ s) (μ s)
  let W : ℝ → ℝ² := fun s ↦ fderiv ℝ Φ (γ s) (ν s)
  let Q : ℝ → ℝ² := fun s ↦ fderiv ℝ (fderiv ℝ Φ) (γ s) (μ s) (μ s)
  have hΦ1_cd : ContDiffAt ℝ ∞ (fderiv ℝ Φ) (γ 0) := hΦ_cd.fderiv_right (by simp)
  have hΦ2_cd : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ Φ)) (γ 0) := hΦ1_cd.fderiv_right (by simp)
  have hV_cd : ContDiffAt ℝ ∞ V 0 := (hΦ1_cd.comp 0 hγ0_cd).clm_apply hμ0_cd
  have hW_cd : ContDiffAt ℝ ∞ W 0 := (hΦ1_cd.comp 0 hγ0_cd).clm_apply hν0_cd
  have hQ_cd : ContDiffAt ℝ ∞ Q 0 := ((hΦ2_cd.comp 0 hγ0_cd).clm_apply hμ0_cd).clm_apply hμ0_cd
  have hdet_WV : planarCross (W 0) (V 0) ≠ 0 :=
    planarCross_fderiv_diffeo_ne_zero hΦ_src hΦ0 hΦ_cd hΦs_cd (F.hν1 0 h0_mem)
  have hchain_ev : ∀ᶠ s in 𝓝 0,
      β s • V s =
        deriv φ s • WithLp.toLp 2 ![(i : ℝ) * φ s ^ (i - 1), (j : ℝ) * φ s ^ (j - 1)] := by
    have heq' : (Φ ∘ γ) =ᶠ[𝓝 0] (cuspModel i j ∘ φ) := heq
    filter_upwards [hI_nhds, hγ0_cd.continuousAt.tendsto.eventually
      (eventually_diffAt_of_contDiffAt hΦ_cd), eventually_diffAt_of_contDiffAt hφ_cd,
      heq'.deriv] with s hs hΦds hφds hdeq
    have hl : HasDerivAt (Φ ∘ γ) (β s • V s) s :=
      (hΦds.hasFDerivAt.comp_hasDerivAt s (F.hdγ s hs)).congr_deriv (by simp [V, μ])
    rw [← hl.deriv, hdeq, ((hasDerivAt_cuspModel i j (φ s)).scomp s hφds.hasDerivAt).deriv]
  let H : ℝ → ℝ := fun s ↦ (i : ℝ) * (V s) 1 - (j : ℝ) * φ s ^ (j - i) * (V s) 0
  have hV0_proj : ContDiffAt ℝ ∞ (fun s ↦ (V s) 0) 0 := contDiffAt_euclidean.mp hV_cd 0
  have hV1_proj : ContDiffAt ℝ ∞ (fun s ↦ (V s) 1) 0 := contDiffAt_euclidean.mp hV_cd 1
  have hH_cd : ContDiffAt ℝ ∞ H 0 := by dsimp only [H]; fun_prop
  have hdφ_cd : ContDiffAt ℝ ∞ (deriv φ) 0 := hφ_cd.derivWithin (by simp)
  have hH_imp : ∀ᶠ s in 𝓝 0, s ≠ 0 → H s = 0 := by
    filter_upwards [hdφ_cd.continuousAt.eventually_ne hdφ0_ne,
      hgφ_cd.continuousAt.eventually_ne hgφ0_ne, hchain_ev] with s hdφs hgφs hch hs0
    have hc0 : β s * (V s) 0 = deriv φ s * ((i : ℝ) * φ s ^ (i - 1)) := by
      simpa using congrArg (fun v : ℝ² ↦ v 0) hch
    have hc1 : β s * (V s) 1 = deriv φ s * ((j : ℝ) * φ s ^ (j - 1)) := by
      simpa using congrArg (fun v : ℝ² ↦ v 1) hch
    have hpow_eq : φ s ^ (j - 1) = φ s ^ (i - 1) * φ s ^ (j - i) := by
      rw [← pow_add]; congr 1; omega
    have hprod : deriv φ s * φ s ^ (i - 1) * H s = 0 := by
      dsimp only [H]
      have hsub : deriv φ s * ((i : ℝ) * φ s ^ (i - 1)) * (V s) 1 -
          deriv φ s * ((j : ℝ) * φ s ^ (j - 1)) * (V s) 0 = 0 := by rw [← hc0, ← hc1]; ring
      rw [hpow_eq] at hsub; linarith
    exact (mul_eq_zero.mp hprod).resolve_left
      (mul_ne_zero hdφs (pow_ne_zero _ (by rw [hφ_eq_mul s]; exact mul_ne_zero hs0 hgφs)))
  have hH0 : H 0 = 0 := tendsto_nhds_unique
    (hH_cd.continuousAt.continuousWithinAt (s := {(0 : ℝ)}ᶜ)).tendsto
    (tendsto_const_nhds.congr' (EventuallyEq.symm (by
      filter_upwards [nhdsWithin_le_nhds hH_imp, self_mem_nhdsWithin] with s hs hs0
      exact hs hs0)))
  have hH_ev : ∀ᶠ s in 𝓝 0, H s = 0 := hH_imp.mono fun s hs ↦ by by_cases h : s = 0 <;> simp_all
  have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hV0_1 : (V 0) 1 = 0 := by
    have h0 : (i : ℝ) * (V 0) 1 - (j : ℝ) * (φ 0) ^ (j - i) * (V 0) 0 = 0 := hH0
    rw [hφ0, zero_pow (by omega : j - i ≠ 0), mul_zero, zero_mul, sub_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left hi_ne
  have hwV_ne : -(W 0) 1 * (V 0) 0 ≠ 0 := by simpa [planarCross_def, hV0_1] using hdet_WV
  have hW0_1_ne : (W 0) 1 ≠ 0 := fun hz ↦ hwV_ne (by simp [hz])
  have hV0_0_ne : (V 0) 0 ≠ 0 := fun hz ↦ hwV_ne (by simp [hz])
  let Gβ : ℝ → ℝ := fun s ↦ (i : ℝ) * deriv φ s * gφ s ^ (i - 1) / (V s) 0
  have hGβ_cd : ContDiffAt ℝ ∞ Gβ 0 :=
    ((contDiffAt_const.mul hdφ_cd).mul (hgφ_cd.pow (i - 1))).div hV0_proj hV0_0_ne
  have hβ_fac : ∀ᶠ s in 𝓝 0, β s = (s - 0) ^ (i - 1) * Gβ s := by
    filter_upwards [hV0_proj.continuousAt.eventually_ne hV0_0_ne, hchain_ev] with s hVs0 hch
    have hc0 : β s * (V s) 0 = deriv φ s * ((i : ℝ) * φ s ^ (i - 1)) := by
      simpa using congrArg (fun v : ℝ² ↦ v 0) hch
    rw [hφ_eq_mul s, mul_pow] at hc0; dsimp only [Gβ]; rw [sub_zero, ← mul_div_assoc]
    exact (eq_div_iff hVs0).mpr (by linarith)
  obtain ⟨hβ_lt, hβ_eq⟩ := ContDiff.iteratedDeriv_eq_zero_of_eq_pow_mul hGβ_cd hβ_fac
  have hβ_ne : iteratedDeriv (i - 1) β 0 ≠ 0 := by
    rw [hβ_eq]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (div_ne_zero (mul_ne_zero (mul_ne_zero hi_ne hdφ0_ne) (pow_ne_zero _ hgφ0_ne)) hV0_0_ne)
  let v₁ : ℝ → ℝ := fun s ↦ (V s) 1
  let q₁ : ℝ → ℝ := fun s ↦ (Q s) 1
  let w₁ : ℝ → ℝ := fun s ↦ (W s) 1
  let Gv : ℝ → ℝ := fun s ↦ ((j : ℝ) / (i : ℝ)) * (V s) 0 * gφ s ^ (j - i)
  have hGv_cd : ContDiffAt ℝ ∞ Gv 0 := by dsimp only [Gv]; fun_prop
  have hv₁_fac : ∀ᶠ s in 𝓝 0, v₁ s = (s - 0) ^ (j - i) * Gv s := by
    filter_upwards [hH_ev] with s hs
    have hrel : (i : ℝ) * v₁ s = (j : ℝ) * φ s ^ (j - i) * (V s) 0 := by
      dsimp only [H, v₁] at hs ⊢; linarith
    rw [hφ_eq_mul s, mul_pow] at hrel; dsimp only [Gv]; rw [sub_zero]
    exact mul_left_cancel₀ hi_ne (hrel.trans (by field_simp [hi_ne]))
  obtain ⟨hv₁_lt, hv₁_eq⟩ := ContDiff.iteratedDeriv_eq_zero_of_eq_pow_mul hGv_cd hv₁_fac
  have hv₁_ne : iteratedDeriv (j - i) v₁ 0 ≠ 0 := by
    rw [hv₁_eq]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (mul_ne_zero (mul_ne_zero (div_ne_zero hj_ne hi_ne) hV0_0_ne) (pow_ne_zero _ hgφ0_ne))
  let p₁ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hdv₁_ev : deriv v₁ =ᶠ[𝓝 0] fun s ↦ β s * q₁ s - ℓ s * w₁ s := by
    filter_upwards [hI_nhds, hγ0_cd.continuousAt.tendsto.eventually
      (eventually_diffAt_of_contDiffAt hΦ1_cd)] with s hs hΦ1d
    have hdA : HasDerivAt (fderiv ℝ Φ ∘ γ) (β s • fderiv ℝ (fderiv ℝ Φ) (γ s) (μ s)) s :=
      (hΦ1d.hasFDerivAt.comp_hasDerivAt s (F.hdγ s hs)).congr_deriv (by simp [μ])
    have hdV : HasDerivAt V (β s • Q s - ℓ s • W s) s :=
      (hdA.clm_apply (F.hdμ hs)).congr_deriv (by dsimp only [Q, W, μ]; simp [sub_eq_add_neg])
    have hdv₁ : HasDerivAt v₁ (β s * q₁ s - ℓ s * w₁ s) s :=
      (p₁.hasFDerivAt.comp_hasDerivAt s hdV).congr_deriv (by simp [p₁, q₁, w₁])
    exact hdv₁.deriv
  refine ⟨⟨hβ_lt, hβ_ne⟩, v₁, q₁, w₁, hV1_proj, contDiffAt_euclidean.mp hQ_cd 1,
    contDiffAt_euclidean.mp hW_cd 1, hW0_1_ne, hv₁_lt, hv₁_ne, hdv₁_ev, fun hβ0 hℓ0 ↦ ?_⟩
  have hdγ0 : HasDerivAt γ 0 0 := (F.hdγ 0 h0_mem).congr_deriv (by simp [hβ0])
  have hdν0 : HasDerivAt ν 0 0 := (F.hdν 0 h0_mem).congr_deriv (by simp [hℓ0])
  have hdμ0 : HasDerivAt μ 0 0 := (F.hdμ h0_mem).congr_deriv (by simp [hℓ0])
  have hdA0 : HasDerivAt (fderiv ℝ Φ ∘ γ) 0 0 :=
    ((hΦ1_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hdγ0).congr_deriv (by simp)
  have hdW0 : HasDerivAt W 0 0 := (hdA0.clm_apply hdν0).congr_deriv (by simp)
  have hdB0 : HasDerivAt (fderiv ℝ (fderiv ℝ Φ) ∘ γ) 0 0 :=
    ((hΦ2_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hdγ0).congr_deriv (by simp)
  have hdBμ0 : HasDerivAt (fun s ↦ fderiv ℝ (fderiv ℝ Φ) (γ s) (μ s)) 0 0 :=
    (hdB0.clm_apply hdμ0).congr_deriv (by simp)
  have hdQ0 : HasDerivAt Q 0 0 := (hdBμ0.clm_apply hdμ0).congr_deriv (by simp)
  have hdq₁0 : HasDerivAt q₁ 0 0 := (p₁.hasFDerivAt.comp_hasDerivAt 0 hdQ0).congr_deriv (by simp)
  have hdw₁0 : HasDerivAt w₁ 0 0 := (p₁.hasFDerivAt.comp_hasDerivAt 0 hdW0).congr_deriv (by simp)
  exact ⟨hdq₁0.deriv, hdw₁0.deriv⟩

private lemma converse_three_two {γ ν ℓ β r} (F : LocalFrame γ ν ℓ β r)
    (hcusp : IsCuspTypeAt 2 3 γ 0) : β 0 = 0 ∧ deriv β 0 ≠ 0 ∧ ℓ 0 ≠ 0 := by
  obtain ⟨⟨hβ_lt, hβ1_ne⟩, v₁, _, _, _, _, _, _, _, hv₁1_ne, hdv₁_ev, _⟩ :=
    converse_cusp_orders F (by omega : 2 ≤ 2) (by omega : 2 < 3) hcusp
  have hβ0 : β 0 = 0 := by simpa using hβ_lt 0 (by omega)
  have hdv₁0 : deriv v₁ 0 ≠ 0 := by simpa using hv₁1_ne
  rw [hdv₁_ev.eq_of_nhds, hβ0, zero_mul, zero_sub] at hdv₁0
  exact ⟨hβ0, by simpa using hβ1_ne, fun hℓ0 ↦ hdv₁0 (by simp [hℓ0])⟩

private lemma converse_four_three {γ ν ℓ β r} (F : LocalFrame γ ν ℓ β r)
    (hcusp : IsCuspTypeAt 3 4 γ 0) :
    β 0 = 0 ∧ deriv β 0 = 0 ∧ iteratedDeriv 2 β 0 ≠ 0 ∧ ℓ 0 ≠ 0 := by
  obtain ⟨⟨hβ_lt, hβ2_ne⟩, v₁, _, _, _, _, _, _, _, hv₁1_ne, hdv₁_ev, _⟩ :=
    converse_cusp_orders F (by omega : 2 ≤ 3) (by omega : 3 < 4) hcusp
  have hβ0 : β 0 = 0 := by simpa using hβ_lt 0 (by omega)
  have hdv₁0 : deriv v₁ 0 ≠ 0 := by simpa using hv₁1_ne
  rw [hdv₁_ev.eq_of_nhds, hβ0, zero_mul, zero_sub] at hdv₁0
  exact ⟨hβ0, by simpa using hβ_lt 1 (by omega), hβ2_ne, fun hℓ0 ↦ hdv₁0 (by simp [hℓ0])⟩

private lemma converse_five_three {γ ν ℓ β r} (F : LocalFrame γ ν ℓ β r)
    (hcusp : IsCuspTypeAt 3 5 γ 0) :
    β 0 = 0 ∧ deriv β 0 = 0 ∧ ℓ 0 = 0 ∧ iteratedDeriv 2 β 0 ≠ 0 ∧ deriv ℓ 0 ≠ 0 := by
  have hℓ0_cd : ContDiffAt ℝ ∞ ℓ 0 := F.hℓ.contDiffAt F.mem_nhds
  have hβ0_cd : ContDiffAt ℝ ∞ β 0 := F.hβ.contDiffAt F.mem_nhds
  obtain ⟨⟨hβ_lt, hβ2_ne⟩, v₁, q₁, w₁, _, hq₁_cd, hw₁_cd, hw₁0, hv₁_lt, hv₁2_ne, hdv₁_ev, _⟩ :=
    converse_cusp_orders F (by omega : 2 ≤ 3) (by omega : 3 < 5) hcusp
  have hβ0 : β 0 = 0 := by simpa using hβ_lt 0 (by omega)
  have hdβ0 : deriv β 0 = 0 := by simpa using hβ_lt 1 (by omega)
  have hdv₁0 : deriv v₁ 0 = 0 := by simpa using hv₁_lt 1 (by omega)
  have hℓ0 : ℓ 0 = 0 := by
    rw [hdv₁_ev.eq_of_nhds, hβ0, zero_mul, zero_sub, neg_eq_zero] at hdv₁0
    exact (mul_eq_zero.mp hdv₁0).resolve_right hw₁0
  have hv₁2_eq : iteratedDeriv 2 v₁ 0 = -deriv ℓ 0 * w₁ 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdv₁_ev.deriv_eq]
    have hd : HasDerivAt (fun s ↦ β s * q₁ s - ℓ s * w₁ s)
        ((deriv β 0 * q₁ 0 + β 0 * deriv q₁ 0) - (deriv ℓ 0 * w₁ 0 + ℓ 0 * deriv w₁ 0)) 0 :=
      ((hβ0_cd.differentiableAt (by simp)).hasDerivAt.mul
        (hq₁_cd.differentiableAt (by simp)).hasDerivAt).sub
        ((hℓ0_cd.differentiableAt (by simp)).hasDerivAt.mul
          (hw₁_cd.differentiableAt (by simp)).hasDerivAt)
    rw [hd.deriv, hβ0, hdβ0, hℓ0]; ring
  rw [hv₁2_eq] at hv₁2_ne
  exact ⟨hβ0, hdβ0, hℓ0, hβ2_ne, fun hdℓ0 ↦ hv₁2_ne (by simp [hdℓ0])⟩

private lemma converse_five_two {γ ν ℓ β r} (F : LocalFrame γ ν ℓ β r)
    (hcusp : IsCuspTypeAt 2 5 γ 0) :
    β 0 = 0 ∧ ℓ 0 = 0 ∧ deriv β 0 ≠ 0 ∧
      iteratedDeriv 2 ℓ 0 * deriv β 0 - deriv ℓ 0 * iteratedDeriv 2 β 0 ≠ 0 := by
  have hℓ0_cd : ContDiffAt ℝ ∞ ℓ 0 := F.hℓ.contDiffAt F.mem_nhds
  have hβ0_cd : ContDiffAt ℝ ∞ β 0 := F.hβ.contDiffAt F.mem_nhds
  obtain ⟨⟨hβ_lt, hβ1_ne⟩, v₁, q₁, w₁, _, hq₁_cd, hw₁_cd, hw₁0, hv₁_lt, hv₁3_ne, hdv₁_ev,
    hdqw0⟩ := converse_cusp_orders F (by omega : 2 ≤ 2) (by omega : 2 < 5) hcusp
  have hβ0 : β 0 = 0 := by simpa using hβ_lt 0 (by omega)
  have hdβ0 : deriv β 0 ≠ 0 := by simpa using hβ1_ne
  have hdv₁0 : deriv v₁ 0 = 0 := by simpa using hv₁_lt 1 (by omega)
  have hℓ0 : ℓ 0 = 0 := by
    rw [hdv₁_ev.eq_of_nhds, hβ0, zero_mul, zero_sub, neg_eq_zero] at hdv₁0
    exact (mul_eq_zero.mp hdv₁0).resolve_right hw₁0
  obtain ⟨hdq₁0, hdw₁0⟩ := hdqw0 hβ0 hℓ0
  let d2v₁ : ℝ → ℝ :=
    fun s ↦ (deriv β s * q₁ s + β s * deriv q₁ s) - (deriv ℓ s * w₁ s + ℓ s * deriv w₁ s)
  have hddv₁_ev : deriv (fun s ↦ β s * q₁ s - ℓ s * w₁ s) =ᶠ[𝓝 0] d2v₁ := by
    filter_upwards [eventually_diffAt_of_contDiffAt hβ0_cd,
      eventually_diffAt_of_contDiffAt hq₁_cd, eventually_diffAt_of_contDiffAt hℓ0_cd,
      eventually_diffAt_of_contDiffAt hw₁_cd] with s h1 h2 h3 h4
    exact ((h1.hasDerivAt.mul h2.hasDerivAt).sub (h3.hasDerivAt.mul h4.hasDerivAt)).deriv
  have hv₁2_rel : deriv β 0 * q₁ 0 - deriv ℓ 0 * w₁ 0 = 0 := by
    have h2 : iteratedDeriv 2 v₁ 0 = d2v₁ 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hdv₁_ev.deriv_eq, hddv₁_ev.eq_of_nhds]
    rw [hv₁_lt 2 (by omega)] at h2; dsimp only [d2v₁] at h2
    rw [hβ0, hℓ0, hdq₁0, hdw₁0] at h2; linarith
  have hv₁3_eq :
      iteratedDeriv 3 v₁ 0 = iteratedDeriv 2 β 0 * q₁ 0 - iteratedDeriv 2 ℓ 0 * w₁ 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
      (hdv₁_ev.deriv.trans hddv₁_ev).deriv_eq]
    have hdβ_cd : ContDiffAt ℝ ∞ (deriv β) 0 := hβ0_cd.derivWithin (by simp)
    have hdq_cd : ContDiffAt ℝ ∞ (deriv q₁) 0 := hq₁_cd.derivWithin (by simp)
    have hdℓ_cd : ContDiffAt ℝ ∞ (deriv ℓ) 0 := hℓ0_cd.derivWithin (by simp)
    have hdw_cd : ContDiffAt ℝ ∞ (deriv w₁) 0 := hw₁_cd.derivWithin (by simp)
    have hd : HasDerivAt d2v₁
        (((deriv (deriv β) 0 * q₁ 0 + deriv β 0 * deriv q₁ 0) +
          (deriv β 0 * deriv q₁ 0 + β 0 * deriv (deriv q₁) 0)) -
         ((deriv (deriv ℓ) 0 * w₁ 0 + deriv ℓ 0 * deriv w₁ 0) +
          (deriv ℓ 0 * deriv w₁ 0 + ℓ 0 * deriv (deriv w₁) 0))) 0 :=
      (((hdβ_cd.differentiableAt (by simp)).hasDerivAt.mul
        (hq₁_cd.differentiableAt (by simp)).hasDerivAt).add
        ((hβ0_cd.differentiableAt (by simp)).hasDerivAt.mul
          (hdq_cd.differentiableAt (by simp)).hasDerivAt)).sub
        (((hdℓ_cd.differentiableAt (by simp)).hasDerivAt.mul
          (hw₁_cd.differentiableAt (by simp)).hasDerivAt).add
          ((hℓ0_cd.differentiableAt (by simp)).hasDerivAt.mul
            (hdw_cd.differentiableAt (by simp)).hasDerivAt))
    rw [hd.deriv, hβ0, hℓ0, hdq₁0, hdw₁0, iteratedDeriv_succ, iteratedDeriv_one,
      iteratedDeriv_succ, iteratedDeriv_one]; ring
  have hprod_ne : deriv β 0 * iteratedDeriv 3 v₁ 0 ≠ 0 := mul_ne_zero hdβ0 hv₁3_ne
  rw [show deriv β 0 * iteratedDeriv 3 v₁ 0 =
    -(iteratedDeriv 2 ℓ 0 * deriv β 0 - deriv ℓ 0 * iteratedDeriv 2 β 0) * w₁ 0 by
      rw [hv₁3_eq]; linear_combination iteratedDeriv 2 β 0 * hv₁2_rel] at hprod_ne
  exact ⟨hβ0, hℓ0, hdβ0, fun hz ↦ hprod_ne (by simp [hz])⟩

/-! ### 4. Forward direction: curvature conditions imply cusp equivalence -/

private noncomputable def pairCurve (x y : ℝ → ℝ) (t : ℝ) : ℝ² :=
  WithLp.toLp 2 ![x t, y t]

private lemma contDiffAt_pairCurve {x y : ℝ → ℝ} {t₀ : ℝ}
    (hx : ContDiffAt ℝ ∞ x t₀) (hy : ContDiffAt ℝ ∞ y t₀) :
    ContDiffAt ℝ ∞ (pairCurve x y) t₀ := by
  rw [contDiffAt_euclidean]; intro k; fin_cases k <;> simpa [pairCurve]

private noncomputable def mat2D (b₀₀ b₀₁ b₁₀ b₁₁ : ℝ) : ℝ² →L[ℝ] ℝ² :=
  (b₀₀ • (EuclideanSpace.proj 0 : ℝ² →L[ℝ] ℝ) +
    b₀₁ • (EuclideanSpace.proj 1 : ℝ² →L[ℝ] ℝ)).smulRight (WithLp.toLp 2 ![1, 0]) +
  (b₁₀ • (EuclideanSpace.proj 0 : ℝ² →L[ℝ] ℝ) +
    b₁₁ • (EuclideanSpace.proj 1 : ℝ² →L[ℝ] ℝ)).smulRight (WithLp.toLp 2 ![0, 1])

private lemma mat2D_comp_eq_id {b₀₀ b₀₁ b₁₀ b₁₁ c₀₀ c₀₁ c₁₀ c₁₁ : ℝ}
    (h00 : b₀₀ * c₀₀ + b₀₁ * c₁₀ = 1) (h01 : b₀₀ * c₀₁ + b₀₁ * c₁₁ = 0)
    (h10 : b₁₀ * c₀₀ + b₁₁ * c₁₀ = 0) (h11 : b₁₀ * c₀₁ + b₁₁ * c₁₁ = 1) :
    (mat2D b₀₀ b₀₁ b₁₀ b₁₁).comp (mat2D c₀₀ c₀₁ c₁₀ c₁₁) = ContinuousLinearMap.id ℝ ℝ² := by
  ext v k; fin_cases k
  · simp only [mat2D, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      Fin.zero_eta, Fin.isValue, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      PiLp.proj_apply, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero]
    linear_combination v 0 * h00 + v 1 * h01
  · simp only [mat2D, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      Fin.mk_one, Fin.isValue, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      PiLp.proj_apply, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, mul_one, zero_add]
    linear_combination v 0 * h10 + v 1 * h11

private noncomputable def equiv2D {a₀₀ a₀₁ a₁₀ a₁₁ : ℝ}
    (hd : a₀₀ * a₁₁ - a₀₁ * a₁₀ ≠ 0) : ℝ² ≃L[ℝ] ℝ² :=
  let d := a₀₀ * a₁₁ - a₀₁ * a₁₀
  ContinuousLinearEquiv.ofContinuousLinearMap
    (mat2D a₀₀ a₀₁ a₁₀ a₁₁) (mat2D (a₁₁ / d) (-a₀₁ / d) (-a₁₀ / d) (a₀₀ / d))
    (mat2D_comp_eq_id
      (by
        rw [show a₀₀ * (a₁₁ / d) + a₀₁ * (-a₁₀ / d) = d / d by dsimp [d]; ring]
        exact div_self hd)
      (by ring) (by ring)
      (by
        rw [show a₁₀ * (-a₀₁ / d) + a₁₁ * (a₀₀ / d) = d / d by dsimp [d]; ring]
        exact div_self hd))
    (mat2D_comp_eq_id
      (by rw [show a₁₁ / d * a₀₀ + -a₀₁ / d * a₁₀ = d / d by dsimp [d]; ring]; exact div_self hd)
      (by ring) (by ring)
      (by rw [show -a₁₀ / d * a₀₁ + a₀₀ / d * a₁₁ = d / d by dsimp [d]; ring]; exact div_self hd))

private lemma equiv2D_toContinuousLinearMap {a₀₀ a₀₁ a₁₀ a₁₁ : ℝ}
    (hd : a₀₀ * a₁₁ - a₀₁ * a₁₀ ≠ 0) :
    (equiv2D hd : ℝ² →L[ℝ] ℝ²) = mat2D a₀₀ a₀₁ a₁₀ a₁₁ := rfl

private lemma isCurveAEquivAt_of_pair2D {γ₁ γ₂ : ℝ → ℝ²}
    {F₀ F₁ : ℝ² → ℝ} {a₀₀ a₀₁ a₁₀ a₁₁ : ℝ}
    (hd : a₀₀ * a₁₁ - a₀₁ * a₁₀ ≠ 0)
    (hF₀_cd : ContDiffAt ℝ ∞ F₀ (γ₁ 0)) (hF₁_cd : ContDiffAt ℝ ∞ F₁ (γ₁ 0))
    (hF₀_0 : F₀ (γ₁ 0) = γ₂ 0 0) (hF₁_0 : F₁ (γ₁ 0) = γ₂ 0 1)
    (hF₀_d : HasFDerivAt F₀
      (a₀₀ • (EuclideanSpace.proj 0 : ℝ² →L[ℝ] ℝ) +
        a₀₁ • (EuclideanSpace.proj 1 : ℝ² →L[ℝ] ℝ)) (γ₁ 0))
    (hF₁_d : HasFDerivAt F₁
      (a₁₀ • (EuclideanSpace.proj 0 : ℝ² →L[ℝ] ℝ) +
        a₁₁ • (EuclideanSpace.proj 1 : ℝ² →L[ℝ] ℝ)) (γ₁ 0))
    (heq : ∀ᶠ t in 𝓝 0, WithLp.toLp 2 ![F₀ (γ₁ t), F₁ (γ₁ t)] = γ₂ t) :
    IsCurveAEquivAt γ₁ γ₂ 0 0 := by
  let e₀ : ℝ² := WithLp.toLp 2 ![1, 0]
  let e₁ : ℝ² := WithLp.toLp 2 ![0, 1]
  have hΨ_cd : ContDiffAt ℝ ∞ (fun p ↦ WithLp.toLp 2 ![F₀ p, F₁ p]) (γ₁ 0) := by
    rw [contDiffAt_euclidean]; intro k; fin_cases k <;> assumption
  have hfderiv : HasFDerivAt (fun p ↦ WithLp.toLp 2 ![F₀ p, F₁ p])
      (equiv2D hd : ℝ² →L[ℝ] ℝ²) (γ₁ 0) := by
    rw [equiv2D_toContinuousLinearMap]
    exact ((hF₀_d.smul_const e₀).add (hF₁_d.smul_const e₁)).congr_of_eventuallyEq
      (Eventually.of_forall fun p ↦ by ext k; fin_cases k <;> simp [e₀, e₁])
  exact isCurveAEquivAt_of_localDiffeo2D hΨ_cd (by ext k; fin_cases k <;> simp [hF₀_0, hF₁_0])
    hfderiv heq

private lemma isCurveAEquivAt_scale_comp_symm {x y : ℝ → ℝ} {a b : ℝ}
    {φ : OpenPartialHomeomorph ℝ ℝ}
    (hx : ContDiffAt ℝ ∞ x 0) (hy : ContDiffAt ℝ ∞ y 0)
    (hx0 : x 0 = 0) (hy0 : y 0 = 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (h0 : (0 : ℝ) ∈ φ.source) (hφ0 : φ 0 = 0)
    (hφ : ContDiffAt ℝ ∞ φ 0) (hφs : ContDiffAt ℝ ∞ φ.symm 0) :
    IsCurveAEquivAt (pairCurve x y)
      (pairCurve (fun u ↦ a * x (φ.symm u)) (fun u ↦ b * y (φ.symm u))) 0 0 := by
  let p₀ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hscale : IsCurveAEquivAt (pairCurve x y)
      (pairCurve (fun t ↦ a * x t) (fun t ↦ b * y t)) 0 0 :=
    isCurveAEquivAt_of_pair2D (a₀₀ := a) (a₀₁ := 0) (a₁₀ := 0) (a₁₁ := b)
      (by simpa using mul_ne_zero ha hb)
      (contDiffAt_const.mul p₀.contDiff.contDiffAt) (contDiffAt_const.mul p₁.contDiff.contDiffAt)
      (by simp [pairCurve, p₀, hx0]) (by simp [pairCurve, p₁, hy0])
      ((p₀.hasFDerivAt.const_smul a).congr_fderiv (by simp [p₀]))
      ((p₁.hasFDerivAt.const_smul b).congr_fderiv (by simp [p₁])) (Eventually.of_forall fun _ ↦ rfl)
  exact hscale.trans (contDiffAt_pairCurve hx hy).continuousAt
    (isCurveAEquivAt_comp_symm h0 hφ0 hφ hφs)

private lemma exists_eq_pow_succ_mul_of_deriv {k : ℕ} {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ ∞ f 0) (hf0 : f 0 = 0)
    (hg : ContDiffAt ℝ ∞ g 0) (hdf : ∀ᶠ s in 𝓝 0, deriv f s = s ^ k * g s) :
    (∀ m < k + 1, iteratedDeriv m f 0 = 0) ∧
      iteratedDeriv (k + 1) f 0 = (k.factorial : ℝ) * g 0 ∧
      ∃ G : ℝ → ℝ, ContDiffAt ℝ ∞ G 0 ∧
        G 0 = g 0 / ((k + 1 : ℕ) : ℝ) ∧ ∀ s : ℝ, f s = s ^ (k + 1) * G s := by
  obtain ⟨hd_lt, hd_eq⟩ := ContDiff.iteratedDeriv_eq_zero_of_eq_pow_mul hg (by simpa using hdf)
  have hz : ∀ m < k + 1, iteratedDeriv m f 0 = 0 := fun m hm ↦ by
    cases m with
    | zero => simpa using hf0
    | succ j => rw [iteratedDeriv_succ']; exact hd_lt j (by omega)
  have hfk : iteratedDeriv (k + 1) f 0 = (k.factorial : ℝ) * g 0 := by
    rw [iteratedDeriv_succ']; exact hd_eq
  obtain ⟨G, hG_cd, hG0, hfG⟩ := ContDiff.exists_contDiffAt_eq_pow_mul_zero hf hz
  refine ⟨hz, hfk, G, hG_cd, ?_, fun s ↦ by simpa using hfG s⟩
  rw [hG0, hfk, Nat.factorial_succ, Nat.cast_mul, mul_comm ((k + 1 : ℕ) : ℝ),
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]

private lemma coframe_coords {γ ν ℓ β r} (F : LocalFrame γ ν ℓ β r) :
    ∃ X Y c m : ℝ → ℝ,
      IsCurveAEquivAt γ (pairCurve X Y) 0 0 ∧ ContDiffAt ℝ ∞ X 0 ∧ ContDiffAt ℝ ∞ Y 0 ∧
      ContDiffAt ℝ ∞ c 0 ∧ ContDiffAt ℝ ∞ m 0 ∧ X 0 = 0 ∧ Y 0 = 0 ∧ c 0 = 1 ∧ m 0 = 0 ∧
      (∀ᶠ s in 𝓝 0, deriv X s = β s * c s) ∧ (∀ᶠ s in 𝓝 0, deriv Y s = β s * m s) ∧
      (∀ᶠ s in 𝓝 0, deriv c s = ℓ s * m s) ∧ (∀ᶠ s in 𝓝 0, deriv m s = -ℓ s * c s) := by
  have h0_mem : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith [F.hr], by linarith [F.hr]⟩
  have hI_nhds := F.mem_nhds
  let μ : ℝ → ℝ² := fun s ↦ rot90 (ν s)
  have hγ0_cd : ContDiffAt ℝ ∞ γ 0 := F.hγ.contDiffAt hI_nhds
  have hμ0_cd : ContDiffAt ℝ ∞ μ 0 := contDiffAt_rot90_comp (F.hν.contDiffAt hI_nhds)
  let X : ℝ → ℝ := fun s ↦ ⟪γ s - γ 0, μ 0⟫_ℝ
  let Y : ℝ → ℝ := fun s ↦ ⟪γ s - γ 0, ν 0⟫_ℝ
  let c : ℝ → ℝ := fun s ↦ ⟪μ s, μ 0⟫_ℝ
  let m : ℝ → ℝ := fun s ↦ ⟪μ s, ν 0⟫_ℝ
  have hν0_norm : ‖ν 0‖ = 1 := F.hν1 0 h0_mem
  have hdet_ne : μ 0 0 * ν 0 1 - μ 0 1 * ν 0 0 ≠ 0 := by
    rw [← planarCross_def]; simp [μ, planarCross_rot90_self, hν0_norm]
  have h_equiv : IsCurveAEquivAt γ (pairCurve X Y) 0 0 := by
    refine isCurveAEquivAt_of_pair2D (F₀ := fun p ↦ ⟪p - γ 0, μ 0⟫_ℝ)
      (F₁ := fun p ↦ ⟪p - γ 0, ν 0⟫_ℝ) (a₀₀ := μ 0 0) (a₀₁ := μ 0 1) (a₁₀ := ν 0 0) (a₁₁ := ν 0 1)
      hdet_ne ((contDiffAt_id.sub contDiffAt_const).inner ℝ contDiffAt_const)
      ((contDiffAt_id.sub contDiffAt_const).inner ℝ contDiffAt_const)
      (by simp [pairCurve, X]) (by simp [pairCurve, Y]) ?_ ?_ (Eventually.of_forall fun _ ↦ rfl)
    · refine (((hasFDerivAt_id (γ 0)).sub_const (γ 0)).inner ℝ
        (hasFDerivAt_const (μ 0) (γ 0))).congr_fderiv (by
          ext v; simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm])
    · refine (((hasFDerivAt_id (γ 0)).sub_const (γ 0)).inner ℝ
        (hasFDerivAt_const (ν 0) (γ 0))).congr_fderiv (by
          ext v; simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm])
  refine ⟨X, Y, c, m, h_equiv, (hγ0_cd.sub contDiffAt_const).inner ℝ contDiffAt_const,
    (hγ0_cd.sub contDiffAt_const).inner ℝ contDiffAt_const, hμ0_cd.inner ℝ contDiffAt_const,
    hμ0_cd.inner ℝ contDiffAt_const, by simp [X], by simp [Y],
    by rw [show c 0 = ⟪rot90 (ν 0), rot90 (ν 0)⟫_ℝ from rfl, inner_rot90_rot90,
      real_inner_self_eq_norm_sq, hν0_norm, one_pow], by simp [m, μ, inner_rot90_self], ?_, ?_, ?_,
    ?_⟩
  · exact eventually_of_mem hI_nhds fun s hs ↦ ((((F.hdγ s hs).sub_const (γ 0)).inner ℝ
      (hasDerivAt_const s (μ 0))).congr_deriv (by simp [c, μ, real_inner_smul_left])).deriv
  · exact eventually_of_mem hI_nhds fun s hs ↦ ((((F.hdγ s hs).sub_const (γ 0)).inner ℝ
      (hasDerivAt_const s (ν 0))).congr_deriv (by simp [m, μ, real_inner_smul_left])).deriv
  · exact eventually_of_mem hI_nhds fun s hs ↦ (((F.hdμ hs).inner ℝ
      (hasDerivAt_const s (μ 0))).congr_deriv
      (by simp [m, μ, real_inner_smul_left, inner_rot90_left])).deriv
  · exact eventually_of_mem hI_nhds fun s hs ↦ (((F.hdμ hs).inner ℝ
      (hasDerivAt_const s (ν 0))).congr_deriv (by simp [c, μ, real_inner_smul_left])).deriv

private lemma isCurveAEquivAt_sub_sq {x y : ℝ → ℝ} (c : ℝ) (hx0 : x 0 = 0) (hy0 : y 0 = 0) :
    IsCurveAEquivAt (pairCurve x y) (pairCurve x (fun t ↦ y t - c * x t ^ 2)) 0 0 := by
  let p₀ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 1
  have h0 : pairCurve x y 0 = 0 := by ext k; fin_cases k <;> simp [pairCurve, hx0, hy0]
  refine isCurveAEquivAt_of_pair2D (F₀ := fun p ↦ p₀ p) (F₁ := fun p ↦ p₁ p - c * p₀ p ^ 2)
    (a₀₀ := 1) (a₀₁ := 0) (a₁₀ := 0) (a₁₁ := 1) (by norm_num) p₀.contDiff.contDiffAt
    (p₁.contDiff.contDiffAt.sub (contDiffAt_const.mul (p₀.contDiff.contDiffAt.pow 2)))
    (by simp [pairCurve, p₀, hx0]) (by simp [pairCurve, p₀, p₁, hx0, hy0])
    (p₀.hasFDerivAt.congr_fderiv (by simp [p₀])) ?_
    (Eventually.of_forall fun t ↦ by ext k; fin_cases k <;> simp [pairCurve, p₀, p₁])
  rw [h0]; refine (p₁.hasFDerivAt.sub ((p₀.hasFDerivAt.pow 2).const_mul c)).congr_fderiv ?_
  ext v; simp [p₀, p₁]

private lemma isCuspTypeAt_two_odd_of_coords {m : ℕ} {X Z GZ : ℝ → ℝ}
    (hX_cd : ContDiffAt ℝ ∞ X 0) (hX0 : X 0 = 0)
    (hX1 : iteratedDeriv 1 X 0 = 0) (hX2 : iteratedDeriv 2 X 0 ≠ 0)
    (hGZ_cd : ContDiffAt ℝ ∞ GZ 0) (hGZ0 : GZ 0 ≠ 0)
    (hZ_eq : ∀ s : ℝ, Z s = s ^ (2 * m + 1) * GZ s) :
    IsCuspTypeAt 2 (2 * m + 1) (pairCurve X Z) 0 := by
  have hZ_cd : ContDiffAt ℝ ∞ Z 0 :=
    ((contDiffAt_id.pow (2 * m + 1)).mul hGZ_cd).congr_of_eventuallyEq (Eventually.of_forall hZ_eq)
  have hZ0 : Z 0 = 0 := by simp [hZ_eq 0, zero_pow (by omega : 2 * m + 1 ≠ 0)]
  obtain ⟨φ, σ, hφ_src, hφ0, hφ_cd, hφs_cd, _, hσ_mem, _, hX_pull⟩ :=
    ContDiff.exists_localDiffeo_sq_factor hX_cd hX0 hX1 hX2
  have hσ_sq : σ * σ = 1 := by rcases hσ_mem with rfl | rfl <;> norm_num
  have hφs0 : φ.symm 0 = 0 := by simpa [hφ0] using φ.left_inv hφ_src
  have ⟨_, hmul_φ⟩ := deriv_openPartialHomeomorph_ne_zero hφ_src hφ0 hφ_cd hφs_cd
  obtain ⟨q, hq_cd, hq0, hφs_fac⟩ := ContDiff.exists_contDiffAt_eq_pow_mul_zero (k := 1) hφs_cd
    (fun k hk ↦ by interval_cases k; simpa using hφs0)
  have hq0_ne : q 0 ≠ 0 := by
    simpa [hq0] using (fun hz ↦ by simp [hz] at hmul_φ : deriv φ.symm 0 ≠ 0)
  let g : ℝ → ℝ := fun u ↦ Z (φ.symm u)
  have h_pull : IsCurveAEquivAt (pairCurve X Z) (pairCurve (· ^ 2) g) 0 0 := by
    refine (isCurveAEquivAt_scale_comp_symm (a := σ) (b := 1) hX_cd hZ_cd hX0 hZ0
      (fun hz ↦ by simp [hz] at hσ_sq) one_ne_zero hφ_src hφ0 hφ_cd hφs_cd).congr_right ?_
    filter_upwards [hX_pull] with u hu; ext k; fin_cases k
    · simp only [pairCurve, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [hu, ← mul_assoc, hσ_sq, one_mul]
    · simp [pairCurve, g]
  let G : ℝ → ℝ := fun u ↦ q u ^ (2 * m + 1) * GZ (φ.symm u)
  have hG_cd : ContDiffAt ℝ ∞ G 0 := (hq_cd.pow (2 * m + 1)).mul ((hφs0 ▸ hGZ_cd).comp 0 hφs_cd)
  have hg_cd : ContDiffAt ℝ ∞ g 0 := (hφs0 ▸ hZ_cd).comp 0 hφs_cd
  obtain ⟨hg_lt, hg_top⟩ := ContDiff.iteratedDeriv_eq_zero_of_eq_pow_mul (k := 2 * m + 1) (f := g)
    hG_cd (Eventually.of_forall fun u ↦ by
      have h1 : φ.symm u = u * q u := by simpa using hφs_fac u
      dsimp only [g, G]; rw [hZ_eq (φ.symm u), h1, mul_pow, sub_zero]; ring)
  have hg0 : g 0 = 0 := by simpa using hg_lt 0 (by omega)
  have hg_ne : iteratedDeriv (2 * m + 1) g 0 ≠ 0 := by
    rw [hg_top]; exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (mul_ne_zero (pow_ne_zero _ hq0_ne) (by simpa [hφs0] using hGZ0))
  obtain ⟨α, b, hα_cd, hb_cd, hdecomp⟩ := ContDiff.exists_contDiffAt_even_odd_1d hg_cd
  have hα0 : α 0 = 0 := by have h0 := mem_of_mem_nhds hdecomp; simp [hg0] at h0; exact h0.symm
  obtain ⟨hb_van, hb_ne_iff⟩ := ContDiff.even_odd_decomp_vanish_odd_order hα_cd hb_cd hdecomp m
  obtain ⟨h, hh_cd, hh0, hbh⟩ := ContDiff.exists_contDiffAt_eq_pow_mul_zero hb_cd
    (hb_van.mp fun j hj ↦ hg_lt (2 * j + 1) (by omega))
  have hh0_ne : h 0 ≠ 0 := by
    rw [hh0]
    exact div_ne_zero (hb_ne_iff.mp hg_ne) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  let p₀ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 1
  let q₀ : ℝ² := cuspModel 2 (2 * m + 1) 0
  have h0_cusp : q₀ = 0 := cuspModel_zero_right (by omega) (by omega)
  have hα_cd' : ContDiffAt ℝ ∞ α (p₀ q₀) := by simpa [p₀, h0_cusp] using hα_cd
  have hh_cd' : ContDiffAt ℝ ∞ h (p₀ q₀) := by simpa [p₀, h0_cusp] using hh_cd
  have h_inv : IsCurveAEquivAt (cuspModel 2 (2 * m + 1)) (pairCurve (· ^ 2) g) 0 0 := by
    refine isCurveAEquivAt_of_pair2D (F₀ := fun q ↦ p₀ q)
      (F₁ := fun q ↦ α (p₀ q) + p₁ q * h (p₀ q))
      (a₀₀ := 1) (a₀₁ := 0) (a₁₀ := deriv α 0) (a₁₁ := h 0) (by simpa using hh0_ne)
      p₀.contDiff.contDiffAt ((hα_cd'.comp q₀ p₀.contDiff.contDiffAt).add
        (p₁.contDiff.contDiffAt.mul (hh_cd'.comp q₀ p₀.contDiff.contDiffAt)))
      (by simp [pairCurve, p₀, q₀, h0_cusp]) (by simp [pairCurve, p₀, p₁, q₀, h0_cusp, hα0, hg0])
      (p₀.hasFDerivAt.congr_fderiv (by simp [p₀])) ?_ ?_
    · have hp₀_0 : p₀ q₀ = 0 := by simp [p₀, h0_cusp]
      have hd1 := (hp₀_0 ▸ (hα_cd.differentiableAt (by simp)).hasDerivAt).comp_hasFDerivAt
        q₀ p₀.hasFDerivAt
      have hd2 := p₁.hasFDerivAt.mul
        ((hp₀_0 ▸ (hh_cd.differentiableAt (by simp)).hasDerivAt).comp_hasFDerivAt q₀ p₀.hasFDerivAt)
      exact (hd1.add hd2).congr_fderiv (by ext v; simp [p₀, p₁, h0_cusp])
    · filter_upwards [hdecomp] with u hu; ext k; fin_cases k
      · simp [pairCurve, p₀]
      · simp only [pairCurve, p₀, p₁, Fin.mk_one, Fin.isValue, PiLp.proj_apply,
          cuspModel_apply_zero, cuspModel_apply_one, hu]
        rw [show b (u ^ 2) = (u ^ 2) ^ m * h (u ^ 2) by simpa using hbh (u ^ 2), ← pow_mul,
          ← mul_assoc, ← pow_succ']
  exact h_pull.trans (contDiffAt_pairCurve hX_cd hZ_cd).continuousAt
    (h_inv.symm (contDiff_cuspModel 2 (2 * m + 1)).continuous.continuousAt)

private lemma isCuspTypeAt_three_of_conductor {j : ℕ} {Y₁ : ℝ → ℝ}
    (hj4 : 4 ≤ j) (hj3 : j % 3 ≠ 0) (hY₁ : ContDiffAt ℝ ∞ Y₁ 0)
    (hlead : ∀ k < 2 * j - 2, iteratedDeriv k (fun w ↦ Y₁ w - w ^ j) 0 = 0) :
    IsCuspTypeAt 3 j (pairCurve (· ^ 3) Y₁) 0 := by
  have hY₁0 : Y₁ 0 = 0 := by
    have h0 : Y₁ 0 - (0 : ℝ) ^ j = 0 := by simpa using hlead 0 (by omega)
    rwa [zero_pow (by omega : j ≠ 0), sub_zero] at h0
  obtain ⟨A₀, A₁, A₂, hA₀, hA₁, hA₂, hA₀_0, hdA₀_0, hA₁_0, hflat⟩ :=
    ContDiff.exists_cubic_semigroup_flat_remainder hj4 hj3 hY₁ hlead
  let R : ℝ → ℝ := fun w ↦ Y₁ w - w ^ j - A₀ (w ^ 3) - Y₁ w * A₁ (w ^ 3) - Y₁ w ^ 2 * A₂ (w ^ 3)
  have hR_cd : ContDiffAt ℝ ∞ R 0 :=
    ((((hY₁.sub (contDiffAt_id.pow j)).sub (hA₀.contDiffAt.comp 0 (contDiffAt_id.pow 3))).sub
      (hY₁.mul (hA₁.contDiffAt.comp 0 (contDiffAt_id.pow 3)))).sub
      ((hY₁.pow 2).mul (hA₂.contDiffAt.comp 0 (contDiffAt_id.pow 3))))
  let H : ℝ → ℝ := fun x ↦ R (ContDiff.signedCubeRoot x)
  obtain ⟨hH_cd, hH_flat⟩ := ContDiff.contDiffAt_comp_signedCubeRoot_of_flat hR_cd hflat
  have hH_0 : H 0 = 0 := by simpa [H] using hH_flat 0
  have hdH_0 : deriv H 0 = 0 := by simpa [H] using hH_flat 1
  let p₀ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 1
  let q₀ : ℝ² := pairCurve (· ^ 3) Y₁ 0
  have hγ₁_0 : q₀ = 0 := by ext k; fin_cases k <;> simp [q₀, pairCurve, hY₁0]
  have hγ₂_0 : cuspModel 3 j 0 = 0 := cuspModel_zero_right (by omega) (by omega)
  have hH_cd' : ContDiffAt ℝ ∞ H (p₀ q₀) := by simpa [p₀, hγ₁_0] using hH_cd
  refine isCurveAEquivAt_of_pair2D (F₀ := fun p ↦ p₀ p)
    (F₁ := fun p ↦ p₁ p - A₀ (p₀ p) - p₁ p * A₁ (p₀ p) - p₁ p ^ 2 * A₂ (p₀ p) - H (p₀ p))
    (a₀₀ := 1) (a₀₁ := 0) (a₁₀ := 0) (a₁₁ := 1) (by norm_num) p₀.contDiff.contDiffAt
    (((((p₁.contDiff.contDiffAt.sub (hA₀.contDiffAt.comp q₀ p₀.contDiff.contDiffAt)).sub
      (p₁.contDiff.contDiffAt.mul (hA₁.contDiffAt.comp q₀ p₀.contDiff.contDiffAt))).sub
      ((p₁.contDiff.contDiffAt.pow 2).mul (hA₂.contDiffAt.comp q₀ p₀.contDiff.contDiffAt))).sub
      (hH_cd'.comp q₀ p₀.contDiff.contDiffAt)))
    (by simp [pairCurve, p₀, hγ₂_0]) (by simp [pairCurve, p₀, p₁, hγ₂_0, hY₁0, hA₀_0, hH_0])
    (p₀.hasFDerivAt.congr_fderiv (by simp [p₀])) ?_ ?_
  · rw [show pairCurve (· ^ 3) Y₁ 0 = 0 from hγ₁_0]
    have hf0 := ((hA₀.differentiable (by simp) 0).hasDerivAt.congr_deriv hdA₀_0).comp_hasFDerivAt
      (0 : ℝ²) p₀.hasFDerivAt
    have hf1 := p₁.hasFDerivAt.mul
      ((hA₁.differentiable (by simp) 0).hasDerivAt.comp_hasFDerivAt (0 : ℝ²) p₀.hasFDerivAt)
    have hf2 := (p₁.hasFDerivAt.pow 2).mul
      ((hA₂.differentiable (by simp) 0).hasDerivAt.comp_hasFDerivAt (0 : ℝ²) p₀.hasFDerivAt)
    have hf3 := ((hH_cd.differentiableAt (by simp)).hasDerivAt.congr_deriv hdH_0).comp_hasFDerivAt
      (0 : ℝ²) p₀.hasFDerivAt
    exact ((((p₁.hasFDerivAt.sub hf0).sub hf1).sub hf2).sub hf3).congr_fderiv
      (by ext v; simp [p₀, p₁, hA₁_0])
  · refine Eventually.of_forall fun w ↦ ?_; ext k; fin_cases k
    · simp [pairCurve, p₀]
    · simp only [pairCurve, p₀, p₁, Fin.mk_one, Fin.isValue, PiLp.proj_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, cuspModel_apply_one, H,
        ContDiff.signedCubeRoot_cube, R]; ring

private lemma exists_cube_unit_pullback {j : ℕ} (hj : 4 ≤ j) {X Y GY : ℝ → ℝ}
    (hX_cd : ContDiffAt ℝ ∞ X 0) (hX0 : X 0 = 0)
    (hX1 : iteratedDeriv 1 X 0 = 0) (hX2 : iteratedDeriv 2 X 0 = 0)
    (hX3 : iteratedDeriv 3 X 0 ≠ 0) (hGY_cd : ContDiffAt ℝ ∞ GY 0) (hGY0 : GY 0 ≠ 0)
    (hY_eq : ∀ s : ℝ, Y s = s ^ j * GY s) :
    ∃ Y₀ V₀ : ℝ → ℝ, IsCurveAEquivAt (pairCurve X Y) (pairCurve (· ^ 3) Y₀) 0 0 ∧
      ContDiffAt ℝ ∞ Y₀ 0 ∧ ContDiffAt ℝ ∞ V₀ 0 ∧ ∀ u : ℝ, Y₀ u = u ^ j * (1 + u * V₀ u) := by
  have hY_cd : ContDiffAt ℝ ∞ Y 0 :=
    ((contDiffAt_id.pow j).mul hGY_cd).congr_of_eventuallyEq (Eventually.of_forall hY_eq)
  have hY0 : Y 0 = 0 := by simp [hY_eq 0, zero_pow (by omega : j ≠ 0)]
  obtain ⟨φ, hφ_src, hφ0, hφ_cd, hφs_cd, _, _, hX_pull⟩ :=
    ContDiff.exists_localDiffeo_cube_factor hX_cd hX0 hX1 hX2 hX3
  have hφs0 : φ.symm 0 = 0 := by simpa [hφ0] using φ.left_inv hφ_src
  have ⟨_, hmul_φ⟩ := deriv_openPartialHomeomorph_ne_zero hφ_src hφ0 hφ_cd hφs_cd
  obtain ⟨q, hq_cd, hq0, hφs_fac⟩ := ContDiff.exists_contDiffAt_eq_pow_mul_zero (k := 1) hφs_cd
    (fun k hk ↦ by interval_cases k; simpa using hφs0)
  have hq0_ne : q 0 ≠ 0 := by
    simpa [hq0] using (fun hz ↦ by simp [hz] at hmul_φ : deriv φ.symm 0 ≠ 0)
  let cY : ℝ := q 0 ^ j * GY 0
  have hcY_ne : cY ≠ 0 := mul_ne_zero (pow_ne_zero _ hq0_ne) hGY0
  let Y₀ : ℝ → ℝ := fun u ↦ cY⁻¹ * Y (φ.symm u)
  have hY₀_cd : ContDiffAt ℝ ∞ Y₀ 0 := contDiffAt_const.mul ((hφs0 ▸ hY_cd).comp 0 hφs_cd)
  have h_pull : IsCurveAEquivAt (pairCurve X Y) (pairCurve (· ^ 3) Y₀) 0 0 := by
    refine (isCurveAEquivAt_scale_comp_symm hX_cd hY_cd hX0 hY0 one_ne_zero (inv_ne_zero hcY_ne)
      hφ_src hφ0 hφ_cd hφs_cd).congr_right ?_
    filter_upwards [hX_pull] with u hu; ext k; fin_cases k <;> simp [pairCurve, Y₀, hu]
  let U₀ : ℝ → ℝ := fun u ↦ cY⁻¹ * (q u ^ j * GY (φ.symm u))
  have hU₀_cd : ContDiffAt ℝ ∞ U₀ 0 :=
    contDiffAt_const.mul ((hq_cd.pow j).mul ((hφs0 ▸ hGY_cd).comp 0 hφs_cd))
  have hU₀_0 : U₀ 0 = 1 := by dsimp only [U₀]; rw [hφs0]; exact inv_mul_cancel₀ hcY_ne
  obtain ⟨V₀, hV₀_cd, _, hV₀_fac⟩ := ContDiff.exists_contDiffAt_eq_pow_mul_zero (k := 1)
    (f := fun u ↦ U₀ u - 1) (hU₀_cd.sub contDiffAt_const)
    (fun k hk ↦ by interval_cases k; simp [hU₀_0])
  refine ⟨Y₀, V₀, h_pull, hY₀_cd, hV₀_cd, fun u ↦ ?_⟩
  have h1 : φ.symm u = u * q u := by simpa using hφs_fac u
  have h2 : U₀ u - 1 = u * V₀ u := by simpa using hV₀_fac u
  calc Y₀ u = cY⁻¹ * ((u * q u) ^ j * GY (φ.symm u)) := by
        dsimp only [Y₀]; rw [hY_eq (φ.symm u)]; conv_lhs => arg 2; arg 1; rw [h1]
    _ = u ^ j * U₀ u := by dsimp only [U₀]; rw [mul_pow]; ring
    _ = u ^ j * (1 + u * V₀ u) := by linear_combination u ^ j * h2

private lemma isCuspTypeAt_three_four_or_five_of_unit {j : ℕ} {Y W : ℝ → ℝ}
    (hj : j = 4 ∨ j = 5) (hW_cd : ContDiffAt ℝ ∞ W 0)
    (hYW : ∀ u : ℝ, Y u = u ^ j * (1 + u ^ (j - 3) * W u)) :
    IsCuspTypeAt 3 j (pairCurve (· ^ 3) Y) 0 := by
  have hj4 : 4 ≤ j := by rcases hj with rfl | rfl <;> omega
  have hj3 : j % 3 ≠ 0 := by rcases hj with rfl | rfl <;> omega
  let m : ℕ := j - 3
  have hm_ne : m ≠ 0 := by dsimp only [m]; omega
  let U : ℝ → ℝ := fun u ↦ 1 + u ^ m * W u
  have hU_cd : ContDiffAt ℝ ∞ U 0 := by dsimp only [U]; fun_prop
  have hU0 : U 0 = 1 := by simp [U, zero_pow hm_ne]
  have hY_cd : ContDiffAt ℝ ∞ Y 0 :=
    ((contDiffAt_id.pow j).mul hU_cd).congr_of_eventuallyEq (Eventually.of_forall hYW)
  have hY0 : Y 0 = 0 := by simp [hYW 0, zero_pow (by omega : j ≠ 0)]
  let a : ℝ := W 0
  let c_sh : ℝ := (3 / (j : ℝ)) * a
  let p₀ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 1
  have h_sh : IsCurveAEquivAt (pairCurve (· ^ 3) Y)
      (pairCurve (fun u ↦ u ^ 3 + c_sh * Y u) Y) 0 0 :=
    isCurveAEquivAt_of_pair2D (F₀ := fun p ↦ p₀ p + c_sh * p₁ p) (F₁ := fun p ↦ p₁ p)
      (a₀₀ := 1) (a₀₁ := c_sh) (a₁₀ := 0) (a₁₁ := 1) (by norm_num)
      (p₀.contDiff.contDiffAt.add (contDiffAt_const.mul p₁.contDiff.contDiffAt))
      p₁.contDiff.contDiffAt (by simp [pairCurve, p₀, p₁, hY0]) (by simp [pairCurve, p₁, hY0])
      ((p₀.hasFDerivAt.add (p₁.hasFDerivAt.const_smul c_sh)).congr_fderiv (by simp [p₀, p₁]))
      (p₁.hasFDerivAt.congr_fderiv (by simp [p₁]))
      (Eventually.of_forall fun u ↦ by ext k; fin_cases k <;> simp [pairCurve, p₀, p₁])
  let B : ℝ → ℝ := fun u ↦ 1 + c_sh * u ^ m * U u
  have hB_cd : ContDiffAt ℝ ∞ B 0 := by dsimp only [B]; fun_prop
  have hB0 : B 0 = 1 := by simp [B, zero_pow hm_ne]
  let h : ℝ → ℝ := fun u ↦ (B u) ^ (1 / 3 : ℝ)
  have hh_cd : ContDiffAt ℝ ∞ h 0 := ContDiffAt.comp (g := fun y : ℝ ↦ y ^ (1 / 3 : ℝ)) (f := B) 0
    (Real.contDiffAt_rpow_const_of_ne (by linarith : B 0 ≠ 0)) hB_cd
  have hh0 : h 0 = 1 := by simp [h, hB0]
  let ψ₁ : ℝ → ℝ := fun u ↦ u * h u
  obtain ⟨φ₁, hφ₁_coe, hφ₁_mem, hφ₁0, hφ₁_cd, hφ₁s_cd, hφ₁s0, hφ₁_rinv⟩ :=
    exists_localDiffeo1D (ψ := ψ₁) (contDiffAt_id.mul hh_cd) (by simp [ψ₁])
      (((hasDerivAt_id (0 : ℝ)).mul ((hh_cd.differentiableAt (by simp)).hasDerivAt)).congr_deriv
        (by simp [hh0])) one_ne_zero
  have hh_cube : ∀ᶠ u in 𝓝 0, h u ^ 3 = B u := by
    have hB_pos : (0 : ℝ) < B 0 := by rw [hB0]; norm_num
    filter_upwards [hB_cd.continuousAt.eventually (lt_mem_nhds hB_pos)] with u hu
    dsimp only [h]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (le_of_lt hu)]; norm_num
  let Y₁ : ℝ → ℝ := fun w ↦ Y (φ₁.symm w)
  have hY₁_cd : ContDiffAt ℝ ∞ Y₁ 0 := (hφ₁s0 ▸ hY_cd).comp 0 hφ₁s_cd
  have htend_φ₁ : Tendsto φ₁.symm (𝓝 0) (𝓝 0) := by
    simpa [hφ₁s0] using hφ₁s_cd.continuousAt.tendsto
  have h_reparam : IsCurveAEquivAt (pairCurve (fun u ↦ u ^ 3 + c_sh * Y u) Y)
      (pairCurve (· ^ 3) Y₁) 0 0 := by
    refine (isCurveAEquivAt_comp_symm hφ₁_mem hφ₁0 hφ₁_cd hφ₁s_cd).congr_right ?_
    filter_upwards [htend_φ₁.eventually hh_cube, hφ₁_rinv] with w hcube hrinv
    ext k; fin_cases k
    · simp only [pairCurve]
      have hpow : (φ₁.symm w) ^ j = (φ₁.symm w) ^ 3 * (φ₁.symm w) ^ m := by
        rw [← pow_add]; congr 1; dsimp only [m]; omega
      have h1 : (φ₁.symm w) ^ 3 + c_sh * Y (φ₁.symm w) = (ψ₁ (φ₁.symm w)) ^ 3 := by
        calc (φ₁.symm w) ^ 3 + c_sh * Y (φ₁.symm w)
            = (φ₁.symm w) ^ 3 * B (φ₁.symm w) := by simp only [hYW (φ₁.symm w), U, B, hpow]; ring
          _ = (ψ₁ (φ₁.symm w)) ^ 3 := by rw [← hcube]; simp only [ψ₁, mul_pow]
      rw [h1, show ψ₁ (φ₁.symm w) = w by rwa [← hφ₁_coe]]
    · rfl
  obtain ⟨W₁, hW₁_cd, _, hW₁_fac⟩ := ContDiff.exists_contDiffAt_eq_pow_mul_zero (k := 1)
    (f := fun u ↦ W u - a) (hW_cd.sub contDiffAt_const) (fun k hk ↦ by interval_cases k; simp [a])
  have hW_eq : ∀ u : ℝ, W u = a + u * W₁ u := fun u ↦ by
    have h1 : W u - a = u * W₁ u := by simpa using hW₁_fac u
    linarith
  have hD_fac : ∃ K₀ : ℝ → ℝ, ContDiffAt ℝ ∞ K₀ 0 ∧
      ∀ u : ℝ, U u ^ 3 - B u ^ j = u ^ (j - 2) * K₀ u := by
    rcases hj with rfl | rfl
    · let K₀ : ℝ → ℝ := fun u ↦ 3 * W₁ u - 3 * a * W u + W u ^ 2 * (3 + u * W u) -
        ((3 / 4 : ℝ) * a * U u) ^ 2 *
          (6 + 4 * ((3 / 4 : ℝ) * a * u * U u) + ((3 / 4 : ℝ) * a * u * U u) ^ 2)
      refine ⟨K₀, by dsimp only [K₀]; fun_prop, fun u ↦ ?_⟩
      dsimp only [K₀, U, B, c_sh, m]; norm_num; linear_combination (3 * u) * hW_eq u
    · let K₀ : ℝ → ℝ := fun u ↦ 3 * W₁ u - 3 * a * u * W u + u * W u ^ 2 * (3 + u ^ 2 * W u) -
        u * ((3 / 5 : ℝ) * a * U u) ^ 2 * (10 + 10 * ((3 / 5 : ℝ) * a * u ^ 2 * U u) +
          5 * ((3 / 5 : ℝ) * a * u ^ 2 * U u) ^ 2 + ((3 / 5 : ℝ) * a * u ^ 2 * U u) ^ 3)
      refine ⟨K₀, by dsimp only [K₀]; fun_prop, fun u ↦ ?_⟩
      dsimp only [K₀, U, B, c_sh, m]; norm_num; linear_combination (3 * u ^ 2) * hW_eq u
  obtain ⟨K₀, hK₀_cd, hK₀_eq⟩ := hD_fac
  let S : ℝ → ℝ := fun u ↦ U u ^ 2 + U u * h u ^ j + (h u ^ j) ^ 2
  have hS_cd : ContDiffAt ℝ ∞ S 0 := by dsimp only [S]; fun_prop
  have hS0_ne : S 0 ≠ 0 := by simp [S, hU0, hh0]; norm_num
  have hdiff_u : ∀ᶠ u in 𝓝 0, Y u - ψ₁ u ^ j = u ^ (2 * j - 2) * (K₀ u / S u) := by
    filter_upwards [hh_cube, hS_cd.continuousAt.eventually_ne hS0_ne] with u hcube hSu
    have hcube_diff : (U u - h u ^ j) * S u = u ^ (j - 2) * K₀ u := by
      calc (U u - h u ^ j) * S u = U u ^ 3 - (h u ^ 3) ^ j := by dsimp only [S]; ring
        _ = U u ^ 3 - B u ^ j := by rw [hcube]
        _ = u ^ (j - 2) * K₀ u := hK₀_eq u
    have hUh : U u - h u ^ j = u ^ (j - 2) * (K₀ u / S u) := by
      rw [← mul_div_assoc]; exact (eq_div_iff hSu).mpr hcube_diff
    have hpow : u ^ j * u ^ (j - 2) = u ^ (2 * j - 2) := by rw [← pow_add]; congr 1; omega
    calc Y u - ψ₁ u ^ j = u ^ j * (U u - h u ^ j) := by simp only [hYW u, U, ψ₁, mul_pow]; ring
      _ = u ^ (2 * j - 2) * (K₀ u / S u) := by rw [hUh, ← mul_assoc, hpow]
  obtain ⟨q₁, hq₁_cd, _, hφ₁s_fac⟩ := ContDiff.exists_contDiffAt_eq_pow_mul_zero (k := 1) hφ₁s_cd
    (fun k hk ↦ by interval_cases k; simpa using hφ₁s0)
  let G₁ : ℝ → ℝ := fun w ↦ q₁ w ^ (2 * j - 2) * (K₀ (φ₁.symm w) / S (φ₁.symm w))
  have hG₁_cd : ContDiffAt ℝ ∞ G₁ 0 :=
    (hq₁_cd.pow (2 * j - 2)).mul ((hφ₁s0 ▸ hK₀_cd.div hS_cd hS0_ne).comp 0 hφ₁s_cd)
  have hdiff_w : ∀ᶠ w in 𝓝 0, Y₁ w - w ^ j = (w - 0) ^ (2 * j - 2) * G₁ w := by
    filter_upwards [htend_φ₁.eventually hdiff_u, hφ₁_rinv] with w hdu hrinv
    have h1 : φ₁.symm w = w * q₁ w := by simpa using hφ₁s_fac w
    have h2 : ψ₁ (φ₁.symm w) = w := by rwa [← hφ₁_coe]
    dsimp only [G₁]
    rw [show Y₁ w - w ^ j = Y (φ₁.symm w) - ψ₁ (φ₁.symm w) ^ j by rw [h2], hdu]
    conv_lhs => arg 1; arg 1; rw [h1]
    rw [mul_pow, sub_zero, mul_assoc]
  obtain ⟨hlead, _⟩ := ContDiff.iteratedDeriv_eq_zero_of_eq_pow_mul hG₁_cd hdiff_w
  exact h_sh.trans (contDiffAt_pairCurve (contDiffAt_id.pow 3) hY_cd).continuousAt
    (h_reparam.trans (contDiffAt_pairCurve ((contDiffAt_id.pow 3).add (contDiffAt_const.mul hY_cd))
      hY_cd).continuousAt (isCuspTypeAt_three_of_conductor hj4 hj3 hY₁_cd hlead))

private lemma sufficiency_three_two {γ ν ℓ β r} (F : LocalFrame γ ν ℓ β r)
    (hβ0 : β 0 = 0) (hdβ0 : deriv β 0 ≠ 0) (hℓ0 : ℓ 0 ≠ 0) : IsCuspTypeAt 2 3 γ 0 := by
  obtain ⟨hγ0_cd, hℓ0_cd, hβ0_cd⟩ := F.contDiffAt_zero
  obtain ⟨X, Y, c, m, h_eq0, hX_cd, hY_cd, hc_cd, hm_cd, hX0, hY0, hc0, hm0, hdX, hdY, _, hdm⟩ :=
    coframe_coords F
  obtain ⟨gβ, hgβ_cd, hgβ0, hβ_fac⟩ := ContDiff.exists_contDiffAt_eq_pow_mul_zero (k := 1) hβ0_cd
    (fun k hk ↦ by interval_cases k; simpa using hβ0)
  have hgβ0_eq : gβ 0 = deriv β 0 := by simpa using hgβ0
  obtain ⟨hX_lt, hX2_eq, _⟩ := exists_eq_pow_succ_mul_of_deriv (k := 1) hX_cd hX0
    (hgβ_cd.mul hc_cd) (hdX.mono fun s hs ↦ by
      rw [hs, show β s = s * gβ s by simpa using hβ_fac s]; ring)
  obtain ⟨_, _, gm, hgm_cd, hgm0, hm_fac⟩ := exists_eq_pow_succ_mul_of_deriv (k := 0) hm_cd hm0
    (hℓ0_cd.neg.mul hc_cd) (hdm.mono fun s hs ↦ by simp [hs])
  obtain ⟨_, _, GY, hGY_cd, hGY0, hY_fac⟩ := exists_eq_pow_succ_mul_of_deriv (k := 2) hY_cd hY0
    (hgβ_cd.mul hgm_cd) (hdY.mono fun s hs ↦ by
      rw [hs, show β s = s * gβ s by simpa using hβ_fac s,
        show m s = s * gm s by simpa using hm_fac s]; ring)
  have hGY0_ne : GY 0 ≠ 0 := by
    rw [hGY0]
    exact div_ne_zero (mul_ne_zero (hgβ0_eq ▸ hdβ0) (by simp [hgm0, hc0, hℓ0])) (by norm_num)
  exact h_eq0.trans hγ0_cd.continuousAt
    (isCuspTypeAt_two_odd_of_coords (m := 1) hX_cd hX0 (hX_lt 1 (by omega))
      (by rw [hX2_eq]; simp [hgβ0_eq, hc0, hdβ0]) hGY_cd hGY0_ne hY_fac)

private lemma sufficiency_five_two {γ ν ℓ β r} (F : LocalFrame γ ν ℓ β r)
    (hβ0 : β 0 = 0) (hℓ0 : ℓ 0 = 0) (hdβ0 : deriv β 0 ≠ 0)
    (hwron : iteratedDeriv 2 ℓ 0 * deriv β 0 - deriv ℓ 0 * iteratedDeriv 2 β 0 ≠ 0) :
    IsCuspTypeAt 2 5 γ 0 := by
  obtain ⟨hγ0_cd, hℓ0_cd, hβ0_cd⟩ := F.contDiffAt_zero
  obtain ⟨X, Y, c, m, h_eq0, hX_cd, hY_cd, hc_cd, hm_cd, hX0, hY0, hc0, hm0, hdX, hdY, hdc, hdm⟩ :=
    coframe_coords F
  let c₂ : ℝ := -deriv ℓ 0 / (2 * deriv β 0)
  let Y₁ : ℝ → ℝ := fun s ↦ Y s - c₂ * X s ^ 2
  have hY₁_cd : ContDiffAt ℝ ∞ Y₁ 0 := by dsimp only [Y₁]; fun_prop
  have h_sub := isCurveAEquivAt_sub_sq c₂ hX0 hY0
  have htaylor2 : ∀ {f : ℝ → ℝ}, ContDiffAt ℝ ∞ f 0 → f 0 = 0 →
      ∃ f₂ : ℝ → ℝ, ContDiffAt ℝ ∞ f₂ 0 ∧ f₂ 0 = iteratedDeriv 2 f 0 / 2 ∧
        ∀ s : ℝ, f s = s * (deriv f 0 + s * f₂ s) := by
    intro f hf hf0
    let Ff : ℝ → ℝ := fun s ↦ f s - s * deriv f 0
    have hFf_cd : ContDiffAt ℝ ∞ Ff 0 := hf.sub (contDiffAt_id.mul contDiffAt_const)
    have hdFf0 : deriv Ff 0 = 0 := by
      have hd : HasDerivAt Ff (deriv f 0 - 1 * deriv f 0) 0 :=
        (hf.differentiableAt (by simp)).hasDerivAt.sub
          ((hasDerivAt_id (0 : ℝ)).mul_const (deriv f 0))
      rw [hd.deriv]; ring
    obtain ⟨f₂, hf₂_cd, hf₂0, hF_fac⟩ := ContDiff.exists_contDiffAt_eq_pow_mul_zero (k := 2) hFf_cd
      (fun k hk ↦ by interval_cases k <;> simp [Ff, hf0, hdFf0])
    have hF2 : iteratedDeriv 2 Ff 0 = iteratedDeriv 2 f 0 := by
      have hsub := iteratedDeriv_fun_sub (n := 2) (x := 0) (g := fun s ↦ s * deriv f 0)
        (hf.of_le (coe_nat_le_infty 2)) (contDiffAt_id.mul contDiffAt_const)
      have hlin : iteratedDeriv 2 (fun s : ℝ ↦ s * deriv f 0) 0 = 0 := by
        have hd1 : deriv (fun s : ℝ ↦ s * deriv f 0) = fun _ ↦ deriv f 0 :=
          funext fun s ↦ ((hasDerivAt_id s).mul_const (deriv f 0) |>.congr_deriv
            (one_mul _)).deriv
        rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]; simp
      dsimp only [Ff]; rw [hsub, hlin, sub_zero]
    refine ⟨f₂, hf₂_cd, by rw [hf₂0, hF2]; norm_num, fun s ↦ ?_⟩
    have h1 : f s - s * deriv f 0 = s ^ 2 * f₂ s := by simpa [Ff] using hF_fac s
    linarith
  obtain ⟨ℓ₂, hℓ₂_cd, hℓ₂0, hℓ_fac2⟩ := htaylor2 hℓ0_cd hℓ0
  obtain ⟨β₂, hβ₂_cd, hβ₂0, hβ_fac2⟩ := htaylor2 hβ0_cd hβ0
  let gℓ : ℝ → ℝ := fun s ↦ deriv ℓ 0 + s * ℓ₂ s
  let gβ : ℝ → ℝ := fun s ↦ deriv β 0 + s * β₂ s
  have hgℓ_cd : ContDiffAt ℝ ∞ gℓ 0 := by dsimp only [gℓ]; fun_prop
  have hgβ_cd : ContDiffAt ℝ ∞ gβ 0 := by dsimp only [gβ]; fun_prop
  obtain ⟨hX_lt, hX2_eq, GX, hGX_cd, _, hX_fac⟩ := exists_eq_pow_succ_mul_of_deriv (k := 1)
    hX_cd hX0 (hgβ_cd.mul hc_cd) (hdX.mono fun s hs ↦ by rw [hs, hβ_fac2 s]; ring)
  obtain ⟨_, _, gm, hgm_cd, _, hm_fac⟩ := exists_eq_pow_succ_mul_of_deriv (k := 1)
    hm_cd hm0 (hgℓ_cd.neg.mul hc_cd) (hdm.mono fun s hs ↦ by rw [hs, hℓ_fac2 s]; ring)
  obtain ⟨_, _, gc, hgc_cd, _, hc_fac⟩ := exists_eq_pow_succ_mul_of_deriv (k := 3)
    (f := fun u ↦ c u - 1) (hc_cd.sub contDiffAt_const) (by simp [hc0]) (hgℓ_cd.mul hgm_cd)
    (hdc.mono fun s hs ↦ by rw [deriv_sub_const 1, hs, hℓ_fac2 s, hm_fac s]; ring)
  have hc_eq : ∀ s : ℝ, c s = 1 + s ^ 4 * gc s := fun s ↦ by
    have h1 := hc_fac s; norm_num at h1; linarith
  let M : ℝ → ℝ := fun s ↦ m s - 2 * c₂ * X s * c s
  have hM_cd : ContDiffAt ℝ ∞ M 0 := by dsimp only [M]; fun_prop
  let KM : ℝ → ℝ := fun s ↦ (-ℓ₂ s - 2 * c₂ * β₂ s) + s ^ 3 *
    (-gℓ s * gc s - 2 * c₂ * gβ s * gc s * (2 + s ^ 4 * gc s) - 2 * c₂ * GX s * gℓ s * gm s)
  have hKM_cd : ContDiffAt ℝ ∞ KM 0 := by dsimp only [KM]; fun_prop
  have hKM0_ne : KM 0 ≠ 0 := by
    dsimp only [KM, c₂]; rw [hℓ₂0, hβ₂0]
    simp only [ne_eq, zero_pow (by omega : 3 ≠ 0), zero_mul, add_zero]
    intro hz; apply hwron
    have h2β : 2 * deriv β 0 ≠ 0 := mul_ne_zero two_ne_zero hdβ0
    field_simp [hdβ0, h2β] at hz; linarith
  have hdM_ev : ∀ᶠ s in 𝓝 0, deriv M s = s ^ 2 * KM s := by
    filter_upwards [((hm_cd.of_le (coe_nat_le_infty 1)).eventually (by simp)),
      ((hX_cd.of_le (coe_nat_le_infty 1)).eventually (by simp)),
      ((hc_cd.of_le (coe_nat_le_infty 1)).eventually (by simp)),
      hdm, hdX, hdc] with s hmd hXd hcd hdms hdXs hdcs
    have hd1 : HasDerivAt M (deriv m s - (2 * c₂ * deriv X s * c s + 2 * c₂ * X s * deriv c s)) s :=
      (hmd.differentiableAt (by simp)).hasDerivAt.sub
        (((hXd.differentiableAt (by simp)).hasDerivAt.const_mul (2 * c₂)).mul
          (hcd.differentiableAt (by simp)).hasDerivAt)
    rw [hd1.deriv, hdms, hdXs, hdcs, hℓ_fac2 s, hβ_fac2 s, hX_fac s, hm_fac s, hc_eq s]
    dsimp only [KM, gℓ, gβ, c₂]; field_simp [hdβ0]; ring
  obtain ⟨_, _, gM, hgM_cd, hgM0, hM_fac⟩ := exists_eq_pow_succ_mul_of_deriv (k := 2)
    hM_cd (by simp [M, hm0, hX0]) hKM_cd hdM_ev
  have hgM0_ne : gM 0 ≠ 0 := by rw [hgM0]; exact div_ne_zero hKM0_ne (by norm_num)
  have hdY₁_ev : ∀ᶠ s in 𝓝 0, deriv Y₁ s = s ^ 4 * (gβ s * gM s) := by
    filter_upwards [((hY_cd.of_le (coe_nat_le_infty 1)).eventually (by simp)),
      ((hX_cd.of_le (coe_nat_le_infty 1)).eventually (by simp)), hdY, hdX] with s hYd hXd hdYs hdXs
    have hd1 : HasDerivAt Y₁ (deriv Y s - c₂ * ((2 : ℕ) * X s ^ (2 - 1) * deriv X s)) s :=
      (hYd.differentiableAt (by simp)).hasDerivAt.sub
        (((hXd.differentiableAt (by simp)).hasDerivAt.pow 2).const_mul c₂)
    rw [hd1.deriv, hdYs, hdXs]
    have hrel : β s * m s - c₂ * ((2 : ℕ) * X s ^ (2 - 1) * (β s * c s)) = β s * M s := by
      dsimp only [M]; norm_num; ring
    rw [hrel, hβ_fac2 s, hM_fac s]; dsimp only [gβ]; ring
  obtain ⟨_, _, GY₁, hGY₁_cd, hGY₁0, hY₁_fac⟩ := exists_eq_pow_succ_mul_of_deriv (k := 4)
    hY₁_cd (by simp [Y₁, hY0, hX0]) (hgβ_cd.mul hgM_cd) hdY₁_ev
  have hGY₁0_ne : GY₁ 0 ≠ 0 := by
    rw [hGY₁0]; exact div_ne_zero (mul_ne_zero (by simp [gβ, hdβ0]) hgM0_ne) (by norm_num)
  exact h_eq0.trans hγ0_cd.continuousAt
    (h_sub.trans (contDiffAt_pairCurve hX_cd hY_cd).continuousAt
      (isCuspTypeAt_two_odd_of_coords (m := 2) hX_cd hX0 (hX_lt 1 (by omega))
        (by rw [hX2_eq]; simp [gβ, hc0, hdβ0]) hGY₁_cd hGY₁0_ne hY₁_fac))

private lemma sufficiency_four_three {γ ν ℓ β r} (F : LocalFrame γ ν ℓ β r)
    (hβ0 : β 0 = 0) (hdβ0 : deriv β 0 = 0) (hβ2 : iteratedDeriv 2 β 0 ≠ 0) (hℓ0 : ℓ 0 ≠ 0) :
    IsCuspTypeAt 3 4 γ 0 := by
  obtain ⟨hγ0_cd, hℓ0_cd, hβ0_cd⟩ := F.contDiffAt_zero
  obtain ⟨X, Y, c, m, h_eq0, hX_cd, hY_cd, hc_cd, hm_cd, hX0, hY0, hc0, hm0, hdX, hdY, _, hdm⟩ :=
    coframe_coords F
  obtain ⟨gβ, hgβ_cd, hgβ0, hβ_fac⟩ := ContDiff.exists_contDiffAt_eq_pow_mul_zero (k := 2) hβ0_cd
    (fun k hk ↦ by interval_cases k <;> simpa using ‹_›)
  have hgβ0_ne : gβ 0 ≠ 0 := by rw [hgβ0]; exact div_ne_zero hβ2 (by norm_num)
  obtain ⟨hX_lt, hX3_eq, _⟩ := exists_eq_pow_succ_mul_of_deriv (k := 2) hX_cd hX0
    (hgβ_cd.mul hc_cd) (hdX.mono fun s hs ↦ by
      rw [hs, show β s = s ^ 2 * gβ s by simpa using hβ_fac s]; ring)
  obtain ⟨_, _, gm, hgm_cd, hgm0, hm_fac⟩ := exists_eq_pow_succ_mul_of_deriv (k := 0) hm_cd hm0
    (hℓ0_cd.neg.mul hc_cd) (hdm.mono fun s hs ↦ by simp [hs])
  obtain ⟨_, _, GY, hGY_cd, hGY0, hY_fac⟩ := exists_eq_pow_succ_mul_of_deriv (k := 3) hY_cd hY0
    (hgβ_cd.mul hgm_cd) (hdY.mono fun s hs ↦ by
      rw [hs, show β s = s ^ 2 * gβ s by simpa using hβ_fac s,
        show m s = s * gm s by simpa using hm_fac s]; ring)
  have hGY0_ne : GY 0 ≠ 0 := by
    rw [hGY0]; exact div_ne_zero (mul_ne_zero hgβ0_ne (by simp [hgm0, hc0, hℓ0])) (by norm_num)
  obtain ⟨Y₀, V₀, h_pull, _, hV₀_cd, hY₀_eq⟩ := exists_cube_unit_pullback (by omega : 4 ≤ 4)
    hX_cd hX0 (hX_lt 1 (by omega)) (hX_lt 2 (by omega))
    (by rw [hX3_eq]; simp [hc0, hgβ0_ne]) hGY_cd hGY0_ne hY_fac
  exact h_eq0.trans hγ0_cd.continuousAt
    (h_pull.trans (contDiffAt_pairCurve hX_cd hY_cd).continuousAt
      (isCuspTypeAt_three_four_or_five_of_unit (Or.inl rfl) hV₀_cd
        (fun u ↦ by simpa using hY₀_eq u)))

private lemma sufficiency_five_three {γ ν ℓ β r} (F : LocalFrame γ ν ℓ β r)
    (hβ0 : β 0 = 0) (hdβ0 : deriv β 0 = 0) (hℓ0 : ℓ 0 = 0)
    (hβ2 : iteratedDeriv 2 β 0 ≠ 0) (hdℓ0 : deriv ℓ 0 ≠ 0) : IsCuspTypeAt 3 5 γ 0 := by
  obtain ⟨hγ0_cd, hℓ0_cd, hβ0_cd⟩ := F.contDiffAt_zero
  obtain ⟨X, Y, c, m, h_eq0, hX_cd, hY_cd, hc_cd, hm_cd, hX0, hY0, hc0, hm0, hdX, hdY, _, hdm⟩ :=
    coframe_coords F
  obtain ⟨gβ, hgβ_cd, hgβ0, hβ_fac⟩ := ContDiff.exists_contDiffAt_eq_pow_mul_zero (k := 2) hβ0_cd
    (fun k hk ↦ by interval_cases k <;> simpa using ‹_›)
  have hgβ0_ne : gβ 0 ≠ 0 := by rw [hgβ0]; exact div_ne_zero hβ2 (by norm_num)
  obtain ⟨gℓ, hgℓ_cd, hgℓ0, hℓ_fac⟩ := ContDiff.exists_contDiffAt_eq_pow_mul_zero (k := 1) hℓ0_cd
    (fun k hk ↦ by interval_cases k; simpa using hℓ0)
  have hgℓ0_ne : gℓ 0 ≠ 0 := by simpa [hgℓ0] using hdℓ0
  obtain ⟨hX_lt, hX3_eq, _⟩ := exists_eq_pow_succ_mul_of_deriv (k := 2) hX_cd hX0
    (hgβ_cd.mul hc_cd) (hdX.mono fun s hs ↦ by
      rw [hs, show β s = s ^ 2 * gβ s by simpa using hβ_fac s]; ring)
  obtain ⟨_, _, gm, hgm_cd, hgm0, hm_fac⟩ := exists_eq_pow_succ_mul_of_deriv (k := 1) hm_cd hm0
    (hgℓ_cd.neg.mul hc_cd) (hdm.mono fun s hs ↦ by
      rw [hs, show ℓ s = s * gℓ s by simpa using hℓ_fac s]; ring)
  have hgm0_ne : gm 0 ≠ 0 := by rw [hgm0]; exact div_ne_zero (by simp [hc0, hgℓ0_ne]) (by norm_num)
  obtain ⟨_, _, GY, hGY_cd, hGY0, hY_fac⟩ := exists_eq_pow_succ_mul_of_deriv (k := 4) hY_cd hY0
    (hgβ_cd.mul hgm_cd) (hdY.mono fun s hs ↦ by
      rw [hs, show β s = s ^ 2 * gβ s by simpa using hβ_fac s,
        show m s = s ^ 2 * gm s by simpa using hm_fac s]; ring)
  have hGY0_ne : GY 0 ≠ 0 := by
    rw [hGY0]; exact div_ne_zero (mul_ne_zero hgβ0_ne hgm0_ne) (by norm_num)
  obtain ⟨Y₀, V₀, h_pull, hY₀_cd, hV₀_cd, hY₀_eq⟩ := exists_cube_unit_pullback (by omega : 4 ≤ 5)
    hX_cd hX0 (hX_lt 1 (by omega)) (hX_lt 2 (by omega))
    (by rw [hX3_eq]; simp [hc0, hgβ0_ne]) hGY_cd hGY0_ne hY_fac
  let c₁ : ℝ := V₀ 0
  let Y₁ : ℝ → ℝ := fun u ↦ Y₀ u - c₁ * (u ^ 3) ^ 2
  have h_sub := isCurveAEquivAt_sub_sq (x := (· ^ 3)) (y := Y₀) c₁ (by simp) (by simp [hY₀_eq 0])
  obtain ⟨W, hW_cd, _, hW_fac⟩ := ContDiff.exists_contDiffAt_eq_pow_mul_zero (k := 1)
    (f := fun u ↦ V₀ u - c₁) (hV₀_cd.sub contDiffAt_const)
    (fun k hk ↦ by interval_cases k; simp [c₁])
  have hY₁_eq : ∀ u : ℝ, Y₁ u = u ^ 5 * (1 + u ^ (5 - 3) * W u) := fun u ↦ by
    have h1 : V₀ u - c₁ = u * W u := by simpa using hW_fac u
    dsimp only [Y₁]; rw [hY₀_eq u]; linear_combination u ^ 6 * h1
  exact h_eq0.trans hγ0_cd.continuousAt
    (h_pull.trans (contDiffAt_pairCurve hX_cd hY_cd).continuousAt
      (h_sub.trans (contDiffAt_pairCurve (contDiffAt_id.pow 3) hY₀_cd).continuousAt
        (isCuspTypeAt_three_four_or_five_of_unit (Or.inr rfl) hW_cd hY₁_eq)))

/-! ### 5. Necessary and sufficient Legendre curvature cusp criteria at interior points -/

private lemma exists_shifted_localFrame {I : Set ℝ} {γ ν : ℝ → ℝ²} {t₀ : ℝ}
    (h : IsLegendreCurveOn I γ ν) (ht₀ : t₀ ∈ interior I) :
    ∃ r > 0, LocalFrame (fun s ↦ γ (s + t₀)) (fun s ↦ ν (s + t₀))
      (fun s ↦ legendreL I ν (s + t₀)) (fun s ↦ legendreBeta I γ ν (s + t₀)) r := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds ht₀)
  have hsub : ∀ s ∈ Ioo (-r) r, s + t₀ ∈ interior I := fun s hs ↦
    hball (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_right, abs_lt]; exact hs)
  have hγ_sh : ContDiffOn ℝ ∞ (fun s ↦ γ (s + t₀)) (Ioo (-r) r) :=
    h.contDiffOn_curve.comp (contDiff_id.add contDiff_const).contDiffOn
      fun s hs ↦ interior_subset (hsub s hs)
  have hν_sh : ContDiffOn ℝ ∞ (fun s ↦ ν (s + t₀)) (Ioo (-r) r) :=
    h.contDiffOn_normal.comp (contDiff_id.add contDiff_const).contDiffOn
      fun s hs ↦ interior_subset (hsub s hs)
  have hℓ_sh : ContDiffOn ℝ ∞ (fun s ↦ legendreL I ν (s + t₀)) (Ioo (-r) r) :=
    ((hν_sh.derivWithin isOpen_Ioo.uniqueDiffOn (by simp)).congr
      (fun s hs ↦ (derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hs)).symm)
      |>.inner ℝ (contDiffOn_rot90_comp hν_sh)).congr fun s hs ↦ by
        rw [legendreL_eq_inner_deriv ν (hsub s hs), deriv_comp_add_const, legendreMu_def]
  have hβ_sh : ContDiffOn ℝ ∞ (fun s ↦ legendreBeta I γ ν (s + t₀)) (Ioo (-r) r) :=
    ((hγ_sh.derivWithin isOpen_Ioo.uniqueDiffOn (by simp)).congr
      (fun s hs ↦ (derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hs)).symm)
      |>.inner ℝ (contDiffOn_rot90_comp hν_sh)).congr fun s hs ↦ by
        rw [legendreBeta_eq_inner_deriv γ ν (hsub s hs), deriv_comp_add_const, legendreMu_def]
  refine ⟨r, hr, ⟨hr, hγ_sh, hν_sh, fun s hs ↦ h.norm_normal (interior_subset (hsub s hs)),
    fun s hs ↦ ((hγ_sh.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
      |>.congr_deriv (by
        rw [deriv_comp_add_const, h.deriv_curve_of_mem_interior (hsub s hs), legendreMu_def]),
    fun s hs ↦ ((hν_sh.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
      |>.congr_deriv (by
        rw [deriv_comp_add_const, h.deriv_normal_of_mem_interior (hsub s hs), legendreMu_def]),
    hℓ_sh, hβ_sh⟩⟩

/-- **Legendre curvature criterion for a $3/2$-cusp (`(2, 3)`-cusp)**: at an interior point
`t₀ ∈ interior I` of a smooth Legendre curve `(γ, ν)`, `γ` has a `(2, 3)`-cusp at `t₀` if and
only if $\beta(t_0) = 0$, $\dot{\beta}(t_0) \ne 0$, and $\ell(t_0) \ne 0$. -/
theorem isThreeTwoCusp_iff {I : Set ℝ} {γ ν : ℝ → ℝ²} {t₀ : ℝ}
    (h : IsLegendreCurveOn I γ ν) (ht₀ : t₀ ∈ interior I) :
    IsCuspTypeAt 2 3 γ t₀ ↔
      legendreBeta I γ ν t₀ = 0 ∧ derivWithin (legendreBeta I γ ν) I t₀ ≠ 0 ∧
        legendreL I ν t₀ ≠ 0 := by
  obtain ⟨r, _, F⟩ := exists_shifted_localFrame h ht₀
  have hγ_cont := (h.contDiffOn_curve.contDiffAt (mem_interior_iff_mem_nhds.mp ht₀)).continuousAt
  rw [isCuspTypeAt_shift_iff hγ_cont, (derivWithin_eq_deriv_of_mem_interior _ ht₀).1]
  simpa [deriv_comp_add_const] using (⟨converse_three_two F,
    fun ⟨h1, h2, h3⟩ ↦ sufficiency_three_two F h1 h2 h3⟩ :
    IsCuspTypeAt 2 3 (fun s ↦ γ (s + t₀)) 0 ↔ _)

/-- **Legendre curvature criterion for a $5/2$-cusp (`(2, 5)`-cusp)**: at an interior point
`t₀ ∈ interior I` of a smooth Legendre curve `(γ, ν)`, `γ` has a `(2, 5)`-cusp at `t₀` if and
only if $\beta(t_0) = 0$, $\ell(t_0) = 0$, $\dot{\beta}(t_0) \ne 0$, and
$\ddot{\ell}(t_0)\,\dot{\beta}(t_0) - \dot{\ell}(t_0)\,\ddot{\beta}(t_0) \ne 0$. -/
theorem isFiveTwoCusp_iff {I : Set ℝ} {γ ν : ℝ → ℝ²} {t₀ : ℝ}
    (h : IsLegendreCurveOn I γ ν) (ht₀ : t₀ ∈ interior I) :
    IsCuspTypeAt 2 5 γ t₀ ↔
      legendreBeta I γ ν t₀ = 0 ∧ legendreL I ν t₀ = 0 ∧
        derivWithin (legendreBeta I γ ν) I t₀ ≠ 0 ∧
        derivWithin (derivWithin (legendreL I ν) I) I t₀ *
            derivWithin (legendreBeta I γ ν) I t₀ -
          derivWithin (legendreL I ν) I t₀ *
            derivWithin (derivWithin (legendreBeta I γ ν) I) I t₀ ≠ 0 := by
  obtain ⟨r, _, F⟩ := exists_shifted_localFrame h ht₀
  have hγ_cont := (h.contDiffOn_curve.contDiffAt (mem_interior_iff_mem_nhds.mp ht₀)).continuousAt
  obtain ⟨hℓ1, hℓ2⟩ := derivWithin_eq_deriv_of_mem_interior (legendreL I ν) ht₀
  obtain ⟨hβ1, hβ2⟩ := derivWithin_eq_deriv_of_mem_interior (legendreBeta I γ ν) ht₀
  rw [isCuspTypeAt_shift_iff hγ_cont, hℓ1, hℓ2, hβ1, hβ2]
  have hsh : ∀ f : ℝ → ℝ, iteratedDeriv 2 (fun s ↦ f (s + t₀)) 0 = iteratedDeriv 2 f t₀ :=
    fun f ↦ by simpa using congrFun (iteratedDeriv_comp_add_const 2 f t₀) 0
  simpa [deriv_comp_add_const, hsh] using (⟨converse_five_two F,
    fun ⟨h1, h2, h3, h4⟩ ↦ sufficiency_five_two F h1 h2 h3 h4⟩ :
    IsCuspTypeAt 2 5 (fun s ↦ γ (s + t₀)) 0 ↔ _)

/-- **Legendre curvature criterion for a $4/3$-cusp (`(3, 4)`-cusp)**: at an interior point
`t₀ ∈ interior I` of a smooth Legendre curve `(γ, ν)`, `γ` has a `(3, 4)`-cusp at `t₀` if and
only if $\beta(t_0) = 0$, $\dot{\beta}(t_0) = 0$, $\ddot{\beta}(t_0) \ne 0$, and
$\ell(t_0) \ne 0$. -/
theorem isFourThreeCusp_iff {I : Set ℝ} {γ ν : ℝ → ℝ²} {t₀ : ℝ}
    (h : IsLegendreCurveOn I γ ν) (ht₀ : t₀ ∈ interior I) :
    IsCuspTypeAt 3 4 γ t₀ ↔
      legendreBeta I γ ν t₀ = 0 ∧ derivWithin (legendreBeta I γ ν) I t₀ = 0 ∧
        derivWithin (derivWithin (legendreBeta I γ ν) I) I t₀ ≠ 0 ∧
        legendreL I ν t₀ ≠ 0 := by
  obtain ⟨r, _, F⟩ := exists_shifted_localFrame h ht₀
  have hγ_cont := (h.contDiffOn_curve.contDiffAt (mem_interior_iff_mem_nhds.mp ht₀)).continuousAt
  obtain ⟨hβ1, hβ2⟩ := derivWithin_eq_deriv_of_mem_interior (legendreBeta I γ ν) ht₀
  rw [isCuspTypeAt_shift_iff hγ_cont, hβ1, hβ2]
  have hsh : iteratedDeriv 2 (fun s ↦ legendreBeta I γ ν (s + t₀)) 0 =
      iteratedDeriv 2 (legendreBeta I γ ν) t₀ := by
    simpa using congrFun (iteratedDeriv_comp_add_const 2 (legendreBeta I γ ν) t₀) 0
  simpa [deriv_comp_add_const, hsh] using (⟨converse_four_three F,
    fun ⟨h1, h2, h3, h4⟩ ↦ sufficiency_four_three F h1 h2 h3 h4⟩ :
    IsCuspTypeAt 3 4 (fun s ↦ γ (s + t₀)) 0 ↔ _)

/-- **Legendre curvature criterion for a $5/3$-cusp (`(3, 5)`-cusp)**: at an interior point
`t₀ ∈ interior I` of a smooth Legendre curve `(γ, ν)`, `γ` has a `(3, 5)`-cusp at `t₀` if and
only if $\beta(t_0) = 0$, $\dot{\beta}(t_0) = 0$, $\ell(t_0) = 0$, $\ddot{\beta}(t_0) \ne 0$, and
$\dot{\ell}(t_0) \ne 0$. -/
theorem isFiveThreeCusp_iff {I : Set ℝ} {γ ν : ℝ → ℝ²} {t₀ : ℝ}
    (h : IsLegendreCurveOn I γ ν) (ht₀ : t₀ ∈ interior I) :
    IsCuspTypeAt 3 5 γ t₀ ↔
      legendreBeta I γ ν t₀ = 0 ∧ derivWithin (legendreBeta I γ ν) I t₀ = 0 ∧
        legendreL I ν t₀ = 0 ∧ derivWithin (derivWithin (legendreBeta I γ ν) I) I t₀ ≠ 0 ∧
        derivWithin (legendreL I ν) I t₀ ≠ 0 := by
  obtain ⟨r, _, F⟩ := exists_shifted_localFrame h ht₀
  have hγ_cont := (h.contDiffOn_curve.contDiffAt (mem_interior_iff_mem_nhds.mp ht₀)).continuousAt
  obtain ⟨hβ1, hβ2⟩ := derivWithin_eq_deriv_of_mem_interior (legendreBeta I γ ν) ht₀
  rw [isCuspTypeAt_shift_iff hγ_cont,
    (derivWithin_eq_deriv_of_mem_interior (legendreL I ν) ht₀).1, hβ1, hβ2]
  have hsh : iteratedDeriv 2 (fun s ↦ legendreBeta I γ ν (s + t₀)) 0 =
      iteratedDeriv 2 (legendreBeta I γ ν) t₀ := by
    simpa using congrFun (iteratedDeriv_comp_add_const 2 (legendreBeta I γ ν) t₀) 0
  simpa [deriv_comp_add_const, hsh] using (⟨converse_five_three F,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ sufficiency_five_three F h1 h2 h3 h4 h5⟩ :
    IsCuspTypeAt 3 5 (fun s ↦ γ (s + t₀)) 0 ↔ _)

/-! ### 6. Canonical Legendre lifts, circle involute cusp, and mutual exclusivity -/

/-- Canonical global unit normal field $t \mapsto (-j t^{j - i}, i) / \|(-j t^{j - i}, i)\|$
lifting the monomial cusp model `cuspModel i j` to a smooth Legendre curve on `univ` whenever
`1 ≤ i < j`. -/
noncomputable def cuspModelNormal (i j : ℕ) (t : ℝ) : ℝ² :=
  ‖WithLp.toLp 2 ![-(j : ℝ) * t ^ (j - i), (i : ℝ)]‖⁻¹ •
    WithLp.toLp 2 ![-(j : ℝ) * t ^ (j - i), (i : ℝ)]

/-- Definitional equality for `LegendreCurve.cuspModelNormal`. -/
theorem cuspModelNormal_def (i j : ℕ) : cuspModelNormal i j = fun t ↦
    ‖WithLp.toLp 2 ![-(j : ℝ) * t ^ (j - i), (i : ℝ)]‖⁻¹ •
      WithLp.toLp 2 ![-(j : ℝ) * t ^ (j - i), (i : ℝ)] := by rfl

@[simp, grind =] theorem cuspModelNormal_apply (i j : ℕ) (t : ℝ) : cuspModelNormal i j t =
    ‖WithLp.toLp 2 ![-(j : ℝ) * t ^ (j - i), (i : ℝ)]‖⁻¹ •
      WithLp.toLp 2 ![-(j : ℝ) * t ^ (j - i), (i : ℝ)] := by rfl

/-- For every integer pair `1 ≤ i < j`, `(cuspModel i j, cuspModelNormal i j)` is a global smooth
Legendre curve on `univ`. -/
theorem isLegendreCurveOn_cuspModel {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    IsLegendreCurveOn univ (cuspModel i j) (cuspModelNormal i j) := by
  let w : ℝ → ℝ² := fun t ↦ WithLp.toLp 2 ![-(j : ℝ) * t ^ (j - i), (i : ℝ)]
  have hw_cd : ContDiff ℝ ∞ w := by
    rw [contDiff_euclidean]; intro k; fin_cases k
    · exact contDiff_const.mul (contDiff_id.pow (j - i))
    · exact contDiff_const
  have hw_ne : ∀ t : ℝ, w t ≠ 0 := fun t hz ↦ by
    have h1 := congrArg (fun v : ℝ² ↦ v 1) hz; simp [w] at h1; omega
  have hν_cd : ContDiff ℝ ∞ (cuspModelNormal i j) :=
    ContDiff.smul (ContDiff.inv
      (contDiff_iff_contDiffAt.mpr fun t ↦ hw_cd.contDiffAt.norm ℝ (hw_ne t))
      fun t ↦ norm_ne_zero_iff.mpr (hw_ne t)) hw_cd
  rw [isLegendreCurveOn_iff]
  refine ⟨(contDiff_cuspModel i j).contDiffOn, hν_cd.contDiffOn, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · rw [cuspModelNormal_apply, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hw_ne t))]
  · rw [derivWithin_univ, (hasDerivAt_cuspModel i j t).deriv, cuspModelNormal_apply,
      real_inner_smul_right, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      RCLike.inner_apply, conj_trivial]
    have hpow : t ^ (i - 1) * t ^ (j - i) = t ^ (j - 1) := by rw [← pow_add]; congr 1; omega
    have hsum : (-(j : ℝ) * t ^ (j - i)) * ((i : ℝ) * t ^ (i - 1)) +
        (i : ℝ) * ((j : ℝ) * t ^ (j - 1)) = 0 := by
      calc (-(j : ℝ) * t ^ (j - i)) * ((i : ℝ) * t ^ (i - 1)) + (i : ℝ) * ((j : ℝ) * t ^ (j - 1))
          = -(i : ℝ) * (j : ℝ) * (t ^ (i - 1) * t ^ (j - i)) + (i : ℝ) * (j : ℝ) * t ^ (j - 1) :=
            by ring
        _ = 0 := by rw [hpow]; ring
    rw [hsum, mul_zero]

/-- The classical involute of the unit circle `circleInvolute` has a $3/2$-cusp (`(2, 3)`-cusp)
at `0`. -/
theorem isThreeTwoCusp_circleInvolute_zero : IsCuspTypeAt 2 3 circleInvolute 0 := by
  obtain ⟨_, hleg, _, hL, hβ⟩ := isLegendreCurveOn_circleInvolute_and_not_regular
  rw [isThreeTwoCusp_iff hleg (by simp : (0 : ℝ) ∈ interior (univ : Set ℝ))]
  have hd : HasDerivAt (fun t : ℝ ↦ -t) (-1) 0 := (hasDerivAt_id' (0 : ℝ)).neg
  refine ⟨by simp [hβ 0], ?_, by simp [hL 0]⟩
  rw [show legendreBeta univ circleInvolute (fun s ↦ rot90 (unitCircle s)) = fun t : ℝ ↦ -t
    from funext hβ, derivWithin_univ, hd.deriv]; norm_num

/-- Distinct cusp normal forms in `{(2, 3), (2, 5), (3, 4), (3, 5)}` are not locally smoothly
$\mathcal{A}$-equivalent at `0`. -/
theorem not_isCurveAEquivAt_cuspModel {i₁ j₁ i₂ j₂ : ℕ}
    (h₁ : (i₁, j₁) ∈ ({(2, 3), (2, 5), (3, 4), (3, 5)} : Set (ℕ × ℕ)))
    (h₂ : (i₂, j₂) ∈ ({(2, 3), (2, 5), (3, 4), (3, 5)} : Set (ℕ × ℕ)))
    (hne : (i₁, j₁) ≠ (i₂, j₂)) : ¬ IsCurveAEquivAt (cuspModel i₁ j₁) (cuspModel i₂ j₂) 0 0 := by
  intro heq
  have h0_int : (0 : ℝ) ∈ interior (univ : Set ℝ) := by simp
  have hdisj : ∀ {γ ν : ℝ → ℝ²}, IsLegendreCurveOn univ γ ν →
      ∀ {a b c d : ℕ}, (a, b) ∈ ({(2, 3), (2, 5), (3, 4), (3, 5)} : Set (ℕ × ℕ)) →
        (c, d) ∈ ({(2, 3), (2, 5), (3, 4), (3, 5)} : Set (ℕ × ℕ)) → (a, b) ≠ (c, d) →
        IsCuspTypeAt a b γ 0 → IsCuspTypeAt c d γ 0 → False := by
    intro γ ν hL a b c d ha hc hne' hA hB
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at ha hc
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne' rfl
    · exact ((isThreeTwoCusp_iff hL h0_int).mp hA).2.2 ((isFiveTwoCusp_iff hL h0_int).mp hB).2.1
    · exact ((isThreeTwoCusp_iff hL h0_int).mp hA).2.1 ((isFourThreeCusp_iff hL h0_int).mp hB).2.1
    · exact ((isThreeTwoCusp_iff hL h0_int).mp hA).2.1 ((isFiveThreeCusp_iff hL h0_int).mp hB).2.1
    · exact ((isThreeTwoCusp_iff hL h0_int).mp hB).2.2 ((isFiveTwoCusp_iff hL h0_int).mp hA).2.1
    · exact hne' rfl
    · exact ((isFiveTwoCusp_iff hL h0_int).mp hA).2.2.1 ((isFourThreeCusp_iff hL h0_int).mp hB).2.1
    · exact ((isFiveTwoCusp_iff hL h0_int).mp hA).2.2.1 ((isFiveThreeCusp_iff hL h0_int).mp hB).2.1
    · exact ((isThreeTwoCusp_iff hL h0_int).mp hB).2.1 ((isFourThreeCusp_iff hL h0_int).mp hA).2.1
    · exact ((isFiveTwoCusp_iff hL h0_int).mp hB).2.2.1 ((isFourThreeCusp_iff hL h0_int).mp hA).2.1
    · exact hne' rfl
    · exact ((isFourThreeCusp_iff hL h0_int).mp hA).2.2.2
        ((isFiveThreeCusp_iff hL h0_int).mp hB).2.2.1
    · exact ((isThreeTwoCusp_iff hL h0_int).mp hB).2.1 ((isFiveThreeCusp_iff hL h0_int).mp hA).2.1
    · exact ((isFiveTwoCusp_iff hL h0_int).mp hB).2.2.1 ((isFiveThreeCusp_iff hL h0_int).mp hA).2.1
    · exact ((isFourThreeCusp_iff hL h0_int).mp hB).2.2.2
        ((isFiveThreeCusp_iff hL h0_int).mp hA).2.2.1
    · exact hne' rfl
  have h1_bd : 1 ≤ i₁ ∧ i₁ < j₁ := by
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at h₁
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  exact hdisj (isLegendreCurveOn_cuspModel h1_bd.1 h1_bd.2) h₁ h₂ hne (IsCurveAEquivAt.refl _ 0) heq

/-- **Pairwise mutual exclusivity of the four cusp types**: for any planar curve `γ : ℝ → ℝ²`
continuous at `t₀ : ℝ`, `γ` can belong to at most one of the four cusp types `(2, 3)`, `(2, 5)`,
`(3, 4)`, `(3, 5)` at `t₀`. -/
theorem IsCuspTypeAt.ne_of_cuspTypes {γ : ℝ → ℝ²} {t₀ : ℝ} {i₁ j₁ i₂ j₂ : ℕ}
    (hγ : ContinuousAt γ t₀)
    (h₁ : (i₁, j₁) ∈ ({(2, 3), (2, 5), (3, 4), (3, 5)} : Set (ℕ × ℕ)))
    (h₂ : (i₂, j₂) ∈ ({(2, 3), (2, 5), (3, 4), (3, 5)} : Set (ℕ × ℕ)))
    (hc₁ : IsCuspTypeAt i₁ j₁ γ t₀) (hc₂ : IsCuspTypeAt i₂ j₂ γ t₀) : (i₁, j₁) = (i₂, j₂) := by
  by_contra hne
  exact not_isCurveAEquivAt_cuspModel h₁ h₂ hne
    ((hc₁.symm hγ).trans (contDiff_cuspModel i₁ j₁).continuous.continuousAt hc₂)

end LegendreCurve
