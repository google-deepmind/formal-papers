module

public import PaperLib.Analysis.OperatorSemigroup.Regularity
public import PaperLib.Analysis.Semigroups.Spectral

import PaperLib.Analysis.Semigroups.SemigroupAbscissa.Pruss
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.Normed.Operator.Resolvent.NeumannSeries

/-!
# Gevrey Class Semigroups, Immediate Differentiability, and Hilbert-Space Spectral Stability

This module develops immediately differentiable and Gevrey class one-parameter operator semigroups
(`TauCeti.Semigroups.StronglyContinuousSemigroup`) on normed, Banach, and Hilbert spaces,
proving Pazy's four-way characterization of immediate differentiability and spectrum-determined
growth / exponential stability for immediately norm-continuous, immediately differentiable, and
Gevrey semigroups on complex Hilbert spaces. S. W. Taylor's (1989) imaginary-axis resolvent decay
criterion for Gevrey regularity is proved in the companion module
`PaperLib.Analysis.Semigroups.GevreyTaylor`.

## Main declarations

* `StronglyContinuousSemigroup.IsDifferentiableAfter`,
  `StronglyContinuousSemigroup.IsImmediatelyDifferentiable` — pointwise orbit differentiability
  after `t₀` and on `(0, ∞)`, with `_def`, `_iff`, monotonicity, and `expShift` / `similar`
  invariance.
* `StronglyContinuousSemigroup.isImmediatelyDifferentiable_tfae`,
  `StronglyContinuousSemigroup.IsImmediatelyDifferentiable.contDiffOn_Ioi`,
  `StronglyContinuousSemigroup.IsImmediatelyDifferentiable.isImmediatelyNormContinuous`,
  `StronglyContinuousSemigroup.IsImmediatelyDifferentiable.continuousOn_norm_iteratedDeriv` —
  Pazy's four-way characterization of immediate differentiability via generator domain mapping,
  operator-norm differentiability, and `C^∞` smoothness on `(0, ∞)`.
* `StronglyContinuousSemigroup.IsGevreyAfter`, `StronglyContinuousSemigroup.IsGevrey` — Gevrey
  class `δ > 1` operator semigroups, with `_def`, `_iff`, monotonicity in `t₀` and `δ`,
  `IsGevrey.isImmediatelyDifferentiable`, and complex-linear equivalence with
  `complexLinearOperator` derivatives.
* `StronglyContinuousSemigroup.IsImmediatelyNormContinuous.growthBound_eq_complexSpectralBound`,
  `StronglyContinuousSemigroup.IsImmediatelyDifferentiable.growthBound_eq_complexSpectralBound`,
  `StronglyContinuousSemigroup.IsGevrey.growthBound_eq_complexSpectralBound`,
  `IsImmediatelyNormContinuous.isUniformlyExponentiallyStable_of_spectrum_subset_leftHalfPlane`,
  `IsImmediatelyDifferentiable.isUniformlyExponentiallyStable_of_spectrum_subset_leftHalfPlane`,
  `IsGevrey.isUniformlyExponentiallyStable_of_spectrum_subset_leftHalfPlane` —
  spectrum-determined growth `ω₀(S) = s(A)` and left-half-plane spectral stability on complex
  Hilbert spaces via operator-norm Riemann–Lebesgue decay, Neumann series, and Prüss's theorem.
* `lp.unitaryDiagContractionSemigroup`,
  `lp.not_unitaryDiagSemigroup_isImmediatelyDifferentiable`,
  `lp.not_unitaryDiagSemigroup_isGevrey` — concrete infinite-dimensional
  diagonal `ℓ²(ℕ; ℂ)` hypothesis-sharpness witness failing immediate differentiability and Gevrey
  regularity.

## References

* Matteo Caggio, Filippo Dell'Oro, *Gevrey regularity for the Euler-Bernoulli beam equation with
  localized structural damping*, arXiv:2212.07110 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set TauCeti.Semigroups
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Interval NNReal Topology lp

/-! ### 1. Differentiable and Immediately Differentiable Semigroups -/

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

section DifferentiableSemigroups

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A `C₀`-semigroup `S` on `X` is **differentiable after `t₀`** if for every `t > t₀` and every
initial state `x : X`, the orbit `s ↦ S.realOperator s x` is differentiable at `t`. -/
def IsDifferentiableAfter (S : StronglyContinuousSemigroup X) (t₀ : ℝ≥0) : Prop :=
  ∀ t : ℝ, (t₀ : ℝ) < t → ∀ x : X, DifferentiableAt ℝ (fun s ↦ S.realOperator s x) t

/-- Unfolding equation for `StronglyContinuousSemigroup.IsDifferentiableAfter`. -/
theorem isDifferentiableAfter_def (S : StronglyContinuousSemigroup X) (t₀ : ℝ≥0) :
    S.IsDifferentiableAfter t₀ =
      (∀ t : ℝ, (t₀ : ℝ) < t → ∀ x : X, DifferentiableAt ℝ (fun s ↦ S.realOperator s x) t) :=
  (rfl)

/-- Pointwise characterization of `StronglyContinuousSemigroup.IsDifferentiableAfter`. -/
@[simp, grind =]
theorem isDifferentiableAfter_iff (S : StronglyContinuousSemigroup X) (t₀ : ℝ≥0) :
    S.IsDifferentiableAfter t₀ ↔
      ∀ t : ℝ, (t₀ : ℝ) < t → ∀ x : X, DifferentiableAt ℝ (fun s ↦ S.realOperator s x) t :=
  Iff.rfl

/-- Monotonicity of `IsDifferentiableAfter` in the threshold time `t₀`. -/
theorem IsDifferentiableAfter.mono {S : StronglyContinuousSemigroup X} {t₀ t₁ : ℝ≥0}
    (h : S.IsDifferentiableAfter t₀) (hle : t₀ ≤ t₁) : S.IsDifferentiableAfter t₁ :=
  fun t ht x ↦ h t ((NNReal.coe_le_coe.mpr hle).trans_lt ht) x

/-- A `C₀`-semigroup `S` on `X` is **immediately differentiable** if it is differentiable after
`0`, i.e., every orbit `s ↦ S.realOperator s x` is differentiable at every `t > 0`. -/
def IsImmediatelyDifferentiable (S : StronglyContinuousSemigroup X) : Prop :=
  S.IsDifferentiableAfter 0

/-- Unfolding equation for `StronglyContinuousSemigroup.IsImmediatelyDifferentiable`. -/
theorem isImmediatelyDifferentiable_def (S : StronglyContinuousSemigroup X) :
    S.IsImmediatelyDifferentiable = S.IsDifferentiableAfter 0 :=
  (rfl)

/-- Pointwise characterization of `StronglyContinuousSemigroup.IsImmediatelyDifferentiable`. -/
@[simp, grind =]
theorem isImmediatelyDifferentiable_iff (S : StronglyContinuousSemigroup X) :
    S.IsImmediatelyDifferentiable ↔
      ∀ t : ℝ, 0 < t → ∀ x : X, DifferentiableAt ℝ (fun s ↦ S.realOperator s x) t := by
  simp only [isImmediatelyDifferentiable_def, isDifferentiableAfter_iff, NNReal.coe_zero]

/-- Immediate differentiability implies differentiability after any threshold `t₀ : ℝ≥0`. -/
theorem IsImmediatelyDifferentiable.isDifferentiableAfter {S : StronglyContinuousSemigroup X}
    (h : S.IsImmediatelyDifferentiable) (t₀ : ℝ≥0) : S.IsDifferentiableAfter t₀ :=
  IsDifferentiableAfter.mono h zero_le

/-- If every orbit is differentiable at `t > 0`, then `S.realOperator t` maps `X` into `S.domain`.
-/
theorem realOperator_mem_domain_of_differentiableAt {S : StronglyContinuousSemigroup X} {t : ℝ}
    (ht : 0 < t) {x : X} (hdiff : DifferentiableAt ℝ (fun s ↦ S.realOperator s x) t) :
    S.realOperator t x ∈ S.domain := by
  rw [S.mem_domain_iff_differentiableWithinAt_realOperator_zero]
  have hdiff' : DifferentiableAt ℝ (fun s ↦ S.realOperator s x) (0 + t) := by
    rwa [zero_add]
  have hshift : DifferentiableAt ℝ (fun h : ℝ ↦ S.realOperator (h + t) x) 0 :=
    hdiff'.comp (0 : ℝ) (differentiableAt_id.add_const t)
  refine hshift.differentiableWithinAt.congr ?_ (by simp)
  intro h (hh : 0 ≤ h)
  exact (S.realOperator_add_apply h t hh ht.le x).symm

/-- Every differentiable-after-`t₀` semigroup maps `X` into `S.domain` for all `t > t₀`. -/
theorem IsDifferentiableAfter.realOperator_mem_domain {S : StronglyContinuousSemigroup X}
    {t₀ : ℝ≥0} (h : S.IsDifferentiableAfter t₀) {t : ℝ} (ht : (t₀ : ℝ) < t) (x : X) :
    S.realOperator t x ∈ S.domain :=
  S.realOperator_mem_domain_of_differentiableAt (t₀.coe_nonneg.trans_lt ht) (h t ht x)

/-- Every immediately differentiable semigroup maps `X` into `S.domain` at all `t > 0`. -/
theorem IsImmediatelyDifferentiable.realOperator_mem_domain {S : StronglyContinuousSemigroup X}
    (h : S.IsImmediatelyDifferentiable) {t : ℝ} (ht : 0 < t) (x : X) :
    S.realOperator t x ∈ S.domain :=
  IsDifferentiableAfter.realOperator_mem_domain h (by simpa using ht) x

private theorem isDifferentiableAfter_expShift_of {S : StronglyContinuousSemigroup X} {t₀ : ℝ≥0}
    (h : S.IsDifferentiableAfter t₀) (lam : ℝ) : (S.expShift lam).IsDifferentiableAfter t₀ := by
  intro t ht x
  have hexp : DifferentiableAt ℝ (fun s : ℝ ↦ Real.exp (-(lam * s))) t := by fun_prop
  refine (hexp.smul (h t ht x)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (t₀.coe_nonneg.trans_lt ht)] with s (hs : 0 < s)
  rw [S.expShift_realOperator_of_nonneg lam s hs.le, smul_apply]
  rfl

/-- Invariance of `IsDifferentiableAfter` under exponential shifting `S.expShift lam`. -/
theorem isDifferentiableAfter_expShift_iff (S : StronglyContinuousSemigroup X) (lam : ℝ)
    (t₀ : ℝ≥0) : (S.expShift lam).IsDifferentiableAfter t₀ ↔ S.IsDifferentiableAfter t₀ :=
  ⟨fun h ↦ by simpa using isDifferentiableAfter_expShift_of h (-lam),
    fun h ↦ isDifferentiableAfter_expShift_of h lam⟩

/-- Invariance of `IsImmediatelyDifferentiable` under exponential shifting `S.expShift lam`. -/
theorem isImmediatelyDifferentiable_expShift_iff (S : StronglyContinuousSemigroup X) (lam : ℝ) :
    (S.expShift lam).IsImmediatelyDifferentiable ↔ S.IsImmediatelyDifferentiable :=
  S.isDifferentiableAfter_expShift_iff lam 0

variable [CompleteSpace X]

/-- Closed-graph boundedness of `A S(s)`: when `S.realOperator s` maps `X` into `S.domain` on a
Banach space `X`, `x ↦ S.generator ⟨S.realOperator s x, ...⟩` is a continuous linear map. -/
private noncomputable def generatorCompRealOperatorOfMem (S : StronglyContinuousSemigroup X)
    {s : ℝ} (hdom : ∀ x : X, S.realOperator s x ∈ S.domain) : X →L[ℝ] X := by
  let L : X →ₗ[ℝ] X :=
    { toFun := fun x ↦ S.generator ⟨S.realOperator s x, by rw [S.generator_domain]; exact hdom x⟩
      map_add' := fun x y ↦ by
        have hsub : (⟨S.realOperator s (x + y), by rw [S.generator_domain]; exact hdom (x + y)⟩ :
            S.generator.domain) =
            ⟨S.realOperator s x, by rw [S.generator_domain]; exact hdom x⟩ +
              ⟨S.realOperator s y, by rw [S.generator_domain]; exact hdom y⟩ :=
          Subtype.ext ((S.realOperator s).map_add x y)
        rw [hsub, S.generator.map_add]
      map_smul' := fun c x ↦ by
        have hsub : (⟨S.realOperator s (c • x), by rw [S.generator_domain]; exact hdom (c • x)⟩ :
            S.generator.domain) =
            c • ⟨S.realOperator s x, by rw [S.generator_domain]; exact hdom x⟩ :=
          Subtype.ext ((S.realOperator s).map_smul c x)
        rw [hsub, S.generator.map_smul, RingHom.id_apply] }
  have hclosed : IsClosed (L.graph : Set (X × X)) := by
    have hpre : (L.graph : Set (X × X)) =
        (fun p : X × X ↦ (S.realOperator s p.1, p.2)) ⁻¹' (S.generator.graph : Set (X × X)) := by
      ext ⟨x, y⟩
      simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_preimage,
        LinearPMap.mem_graph_iff]
      constructor
      · rintro rfl
        exact ⟨⟨S.realOperator s x, by rw [S.generator_domain]; exact hdom x⟩, rfl, rfl⟩
      · rintro ⟨z, hz1, hz2⟩
        have hzeq : z = ⟨S.realOperator s x, by rw [S.generator_domain]; exact hdom x⟩ :=
          Subtype.ext hz1
        rw [← hz2, hzeq]
        rfl
    rw [hpre]
    exact S.isClosed_generator.preimage
      (((S.realOperator s).continuous.comp continuous_fst).prodMk continuous_snd)
  exact ContinuousLinearMap.ofIsClosedGraph hclosed

private theorem generatorCompRealOperatorOfMem_apply (S : StronglyContinuousSemigroup X) {s : ℝ}
    (hdom : ∀ x : X, S.realOperator s x ∈ S.domain) (x : X) :
    S.generatorCompRealOperatorOfMem hdom x =
      S.generator ⟨S.realOperator s x, by rw [S.generator_domain]; exact hdom x⟩ :=
  rfl

/-- Integral representation of `S(u) - S(v)` above a smoothing time `s > 0`: for `u, v ≥ s`,
`(S.realOperator u - S.realOperator v) x = ∫ τ in (v - s)..(u - s), S(τ) (A S(s) x)`. -/
private theorem realOperator_sub_eq_intervalIntegral_of_mem_domain
    (S : StronglyContinuousSemigroup X) {s u v : ℝ} (hs : 0 < s)
    (hdom : ∀ x : X, S.realOperator s x ∈ S.domain) (hu : s ≤ u) (hv : s ≤ v) (x : X) :
    S.realOperator u x - S.realOperator v x =
      ∫ τ in (v - s)..(u - s), S.realOperator τ (S.generatorCompRealOperatorOfMem hdom x) := by
  let y : S.domain := ⟨S.realOperator s x, hdom x⟩
  have hu0 : 0 ≤ u - s := sub_nonneg.mpr hu
  have hv0 : 0 ≤ v - s := sub_nonneg.mpr hv
  have h1 : S.realOperator u x = S.realOperator (u - s) (y : X) := by
    rw [← S.realOperator_add_apply (u - s) s hu0 hs.le x, sub_add_cancel]
  have h2 : S.realOperator v x = S.realOperator (v - s) (y : X) := by
    rw [← S.realOperator_add_apply (v - s) s hv0 hs.le x, sub_add_cancel]
  have horb_u := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hu0
    ((S.realOperator_continuousOn_Ici y).mono Set.Icc_subset_Ici_self)
    (fun τ hτ ↦ (S.realOperator_hasDerivWithinAt_map_generator y hτ.1.le).mono
      Set.Ioi_subset_Ici_self)
    ((S.continuous_realOperator_apply _).intervalIntegrable (μ := volume) 0 (u - s))
  have horb_v := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hv0
    ((S.realOperator_continuousOn_Ici y).mono Set.Icc_subset_Ici_self)
    (fun τ hτ ↦ (S.realOperator_hasDerivWithinAt_map_generator y hτ.1.le).mono
      Set.Ioi_subset_Ici_self)
    ((S.continuous_realOperator_apply _).intervalIntegrable (μ := volume) 0 (v - s))
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    ((S.continuous_realOperator_apply (S.generatorCompRealOperatorOfMem hdom x)).intervalIntegrable
      (μ := volume) 0 (v - s))
    ((S.continuous_realOperator_apply (S.generatorCompRealOperatorOfMem hdom x)).intervalIntegrable
      (μ := volume) (v - s) (u - s))
  rw [h1, h2]
  have hgen_eq : S.generator ⟨(y : X), by rw [S.generator_domain]; exact y.property⟩ =
      S.generatorCompRealOperatorOfMem hdom x := rfl
  rw [hgen_eq, S.realOperator_zero_apply] at horb_u horb_v
  have hsub1 : S.realOperator (u - s) (y : X) - (y : X) =
      ∫ τ in (0 : ℝ)..(u - s), S.realOperator τ (S.generatorCompRealOperatorOfMem hdom x) :=
    horb_u.symm
  have hsub2 : S.realOperator (v - s) (y : X) - (y : X) =
      ∫ τ in (0 : ℝ)..(v - s), S.realOperator τ (S.generatorCompRealOperatorOfMem hdom x) :=
    horb_v.symm
  calc S.realOperator (u - s) (y : X) - S.realOperator (v - s) (y : X)
      = (S.realOperator (u - s) (y : X) - (y : X)) -
          (S.realOperator (v - s) (y : X) - (y : X)) := by abel
    _ = (∫ τ in (0 : ℝ)..(u - s), S.realOperator τ (S.generatorCompRealOperatorOfMem hdom x)) -
          ∫ τ in (0 : ℝ)..(v - s), S.realOperator τ (S.generatorCompRealOperatorOfMem hdom x) := by
        rw [hsub1, hsub2]
    _ = ∫ τ in (v - s)..(u - s), S.realOperator τ (S.generatorCompRealOperatorOfMem hdom x) :=
        sub_eq_of_eq_add' hadj.symm

/-- Operator-norm Lipschitz continuity on `[s, T]` when `S(s)(X) ⊆ D(A)`. -/
private theorem continuousAt_realOperator_of_forall_mem_domain
    (S : StronglyContinuousSemigroup X) (hdom : ∀ t : ℝ, 0 < t → ∀ x : X,
      S.realOperator t x ∈ S.domain) {t : ℝ} (ht : 0 < t) :
    ContinuousAt S.realOperator t := by
  rcases S.existsGrowthBound with ⟨ω0, M, hb⟩
  set s : ℝ := t / 2
  have hs : 0 < s := half_pos ht
  let Bs : X →L[ℝ] X := S.generatorCompRealOperatorOfMem (hdom s hs)
  set K : ℝ := M * Real.exp (max ω0 0 * (t + 1)) * ‖Bs‖
  have hK_nn : 0 ≤ K := by positivity [hb.one_le]
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min (t / 4) (ε / (K + 1)), lt_min (by linarith) (div_pos hε (by positivity)),
    fun {u} hu_dist ↦ ?_⟩
  rw [Real.dist_eq] at hu_dist
  have hu_close : |u - t| < t / 4 := hu_dist.trans_le (min_le_left _ _)
  have hu_eps : |u - t| < ε / (K + 1) := hu_dist.trans_le (min_le_right _ _)
  have hu_ge : s ≤ u := by
    have := abs_lt.mp hu_close
    dsimp only [s]; linarith
  have ht_ge : s ≤ t := by dsimp only [s]; linarith
  rw [dist_eq_norm]
  have hop : ‖S.realOperator u - S.realOperator t‖ ≤ K * |u - t| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK_nn (abs_nonneg _)) fun x ↦ ?_
    rw [sub_apply,
      S.realOperator_sub_eq_intervalIntegral_of_mem_domain hs (hdom s hs) hu_ge ht_ge x]
    have hbd : ∀ τ ∈ Set.uIoc (t - s) (u - s),
        ‖S.realOperator τ (Bs x)‖ ≤ M * Real.exp (max ω0 0 * (t + 1)) * ‖Bs‖ * ‖x‖ := by
      intro τ hτ
      have hτ0 : 0 ≤ τ := by
        rcases le_total (t - s) (u - s) with hle | hle
        · rw [Set.uIoc_of_le hle] at hτ; linarith [hτ.1]
        · rw [Set.uIoc_of_ge hle] at hτ; linarith [hτ.1]
      have hτ_le : τ ≤ t + 1 := by
        have := abs_lt.mp hu_close
        rcases le_total (t - s) (u - s) with hle | hle
        · rw [Set.uIoc_of_le hle] at hτ; dsimp only [s] at hτ; linarith [hτ.2]
        · rw [Set.uIoc_of_ge hle] at hτ; dsimp only [s] at hτ; linarith [hτ.2]
      calc ‖S.realOperator τ (Bs x)‖
          ≤ ‖S.realOperator τ‖ * ‖Bs x‖ := (S.realOperator τ).le_opNorm _
        _ ≤ (M * Real.exp (max ω0 0 * (t + 1))) * (‖Bs‖ * ‖x‖) :=
            mul_le_mul (hb.norm_le_mul_exp_max_zero_mul_of_le hτ0 hτ_le) (Bs.le_opNorm x)
              (norm_nonneg _) (by positivity [hb.one_le])
        _ = M * Real.exp (max ω0 0 * (t + 1)) * ‖Bs‖ * ‖x‖ := by ring
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have hsub_abs : |(u - s) - (t - s)| = |u - t| := by congr 1; ring
    rw [hsub_abs] at hint
    calc ‖∫ τ in (t - s)..(u - s), S.realOperator τ (Bs x)‖
        ≤ M * Real.exp (max ω0 0 * (t + 1)) * ‖Bs‖ * ‖x‖ * |u - t| := hint
      _ = K * |u - t| * ‖x‖ := by dsimp only [K]; ring
  calc ‖S.realOperator u - S.realOperator t‖
      ≤ K * |u - t| := hop
    _ ≤ (K + 1) * |u - t| := by gcongr; linarith
    _ < (K + 1) * (ε / (K + 1)) := by gcongr
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Operator-norm derivative `HasDerivAt S.realOperator (S(t - s) ∘L B(s)) t` for `t > s > 0`
when every `S(r)` (`r > 0`) maps into `S.domain`. -/
private theorem hasDerivAt_realOperator_of_forall_mem_domain
    (S : StronglyContinuousSemigroup X)
    (hdom : ∀ r : ℝ, 0 < r → ∀ x : X, S.realOperator r x ∈ S.domain)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    HasDerivAt S.realOperator
      ((S.realOperator (t - s)).comp (S.generatorCompRealOperatorOfMem (hdom s hs))) t := by
  let Bs : X →L[ℝ] X := S.generatorCompRealOperatorOfMem (hdom s hs)
  have hcont : ContinuousAt S.realOperator (t - s) :=
    S.continuousAt_realOperator_of_forall_mem_domain hdom (sub_pos.mpr hst)
  refine HasDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_)
  have hc' : 0 < c / (‖Bs‖ + 1) := div_pos hc (by positivity)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (c / (‖Bs‖ + 1)) hc'
  filter_upwards [Metric.ball_mem_nhds t (lt_min hδ (sub_pos.mpr hst))] with u hu
  rw [Metric.mem_ball, Real.dist_eq] at hu
  have hu_δ : |u - t| < δ := hu.trans_le (min_le_left _ _)
  have hu_gt_s : s < u := by
    have := (abs_lt.mp (hu.trans_le (min_le_right _ _))).1
    linarith
  rw [Real.norm_eq_abs]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  simp only [sub_apply, smul_apply]
  rw [S.realOperator_sub_eq_intervalIntegral_of_mem_domain hs (hdom s hs) hu_gt_s.le hst.le x]
  have hint_const : (u - t) • ((S.realOperator (t - s)).comp Bs) x =
      ∫ _ in (t - s)..(u - s), S.realOperator (t - s) (Bs x) := by
    rw [intervalIntegral.integral_const, show (u - s) - (t - s) = u - t by ring,
      ContinuousLinearMap.comp_apply]
  rw [hint_const, ← intervalIntegral.integral_sub
    ((S.continuous_realOperator_apply (Bs x)).intervalIntegrable (μ := volume) _ _)
    (continuous_const.intervalIntegrable (μ := volume) _ _)]
  have hbd : ∀ τ ∈ Set.uIoc (t - s) (u - s),
      ‖S.realOperator τ (Bs x) - S.realOperator (t - s) (Bs x)‖ ≤
        (c / (‖Bs‖ + 1)) * ‖Bs‖ * ‖x‖ := by
    intro τ hτ
    have hτ_dist : dist τ (t - s) < δ := by
      rw [Real.dist_eq]
      rcases le_total (t - s) (u - s) with hle | hle
      · rw [Set.uIoc_of_le hle] at hτ
        rw [abs_of_pos (sub_pos.mpr hτ.1)]
        calc τ - (t - s) ≤ (u - s) - (t - s) := by linarith [hτ.2]
          _ = u - t := by ring
          _ ≤ |u - t| := le_abs_self _
          _ < δ := hu_δ
      · rw [Set.uIoc_of_ge hle] at hτ
        rw [abs_of_nonpos (sub_nonpos.mpr hτ.2)]
        calc -((τ - (t - s))) = (t - s) - τ := by ring
          _ < (t - s) - (u - s) := by linarith [hτ.1]
          _ = -(u - t) := by ring
          _ ≤ |u - t| := neg_le_abs _
          _ < δ := hu_δ
    have hop_lt := hball hτ_dist
    rw [dist_eq_norm] at hop_lt
    calc ‖(S.realOperator τ - S.realOperator (t - s)) (Bs x)‖
        ≤ ‖S.realOperator τ - S.realOperator (t - s)‖ * ‖Bs x‖ :=
          (S.realOperator τ - S.realOperator (t - s)).le_opNorm _
      _ ≤ (c / (‖Bs‖ + 1)) * (‖Bs‖ * ‖x‖) :=
          mul_le_mul hop_lt.le (Bs.le_opNorm x) (norm_nonneg _) (by positivity)
      _ = (c / (‖Bs‖ + 1)) * ‖Bs‖ * ‖x‖ := by ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [show |(u - s) - (t - s)| = |u - t| by congr 1; ring] at hint
  calc ‖∫ τ in (t - s)..(u - s), (S.realOperator τ (Bs x) - S.realOperator (t - s) (Bs x))‖
      ≤ (c / (‖Bs‖ + 1)) * ‖Bs‖ * ‖x‖ * |u - t| := hint
    _ ≤ (c / (‖Bs‖ + 1)) * (‖Bs‖ + 1) * ‖x‖ * |u - t| := by gcongr; linarith
    _ = c * |u - t| * ‖x‖ := by
        rw [div_mul_cancel₀ c (by positivity)]; ring

/-- Smoothness `ContDiffOn ℝ ∞ S.realOperator (Set.Ioi 0)` from `S(t)(X) ⊆ D(A)` (`t > 0`). -/
private theorem contDiffOn_Ioi_of_forall_mem_domain (S : StronglyContinuousSemigroup X)
    (hdom : ∀ t : ℝ, 0 < t → ∀ x : X, S.realOperator t x ∈ S.domain) :
    ContDiffOn ℝ ∞ S.realOperator (Set.Ioi 0) := by
  suffices hfin : ∀ k : ℕ, ContDiffOn ℝ k S.realOperator (Set.Ioi 0) from
    contDiffOn_infty.mpr hfin
  intro k
  induction k with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun t ht ↦
      (S.continuousAt_realOperator_of_forall_mem_domain hdom ht).continuousWithinAt
  | succ k ih =>
    intro t (ht : 0 < t)
    set s : ℝ := t / 2
    have hs : 0 < s := half_pos ht
    have hst : s < t := half_lt_self ht
    let Bs : X →L[ℝ] X := S.generatorCompRealOperatorOfMem (hdom s hs)
    let R_Bs : (X →L[ℝ] X) →L[ℝ] (X →L[ℝ] X) :=
      ContinuousLinearMap.compL ℝ X X X |>.flip Bs
    have hOn_s : ContDiffOn ℝ ((k : ℕ) + 1) S.realOperator (Set.Ioi s) := by
      rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun u (hu : s < u) ↦
        (S.hasDerivAt_realOperator_of_forall_mem_domain hdom hs hu).differentiableAt
          |>.differentiableWithinAt, by simp, ?_⟩
      have hderiv_eq : Set.EqOn (deriv S.realOperator)
          (fun u : ℝ ↦ R_Bs (S.realOperator (u - s))) (Set.Ioi s) := fun u (hu : s < u) ↦
        (S.hasDerivAt_realOperator_of_forall_mem_domain hdom hs hu).deriv
      refine (R_Bs.contDiff.comp_contDiffOn ?_).congr hderiv_eq
      exact ih.comp (contDiff_id.sub contDiff_const).contDiffOn
        (fun u (hu : s < u) ↦ sub_pos.mpr hu)
    exact (hOn_s.contDiffAt (Ioi_mem_nhds hst)).contDiffWithinAt

/-- **Pazy's Characterization of Immediately Differentiable Semigroups** (`List.TFAE` form,
Pazy Lemma 2.4.2): on a Banach space `X`, the following four properties of a strongly continuous
semigroup `S` are equivalent:
1. `S.IsImmediatelyDifferentiable` (every orbit `s ↦ S(s) x` is differentiable on `(0, ∞)`);
2. `∀ t > 0, ∀ x : X, S.realOperator t x ∈ S.domain` (`S(t)(X) ⊆ D(A)` for all `t > 0`);
3. `∀ t > 0, DifferentiableAt ℝ S.realOperator t` (`S` is differentiable in operator norm on
   `(0, ∞)`);
4. `ContDiffOn ℝ ∞ S.realOperator (Set.Ioi 0)` (`S` is `C^∞` in operator norm on `(0, ∞)`). -/
theorem isImmediatelyDifferentiable_tfae (S : StronglyContinuousSemigroup X) :
    List.TFAE
      [ S.IsImmediatelyDifferentiable,
        ∀ t : ℝ, 0 < t → ∀ x : X, S.realOperator t x ∈ S.domain,
        ∀ t : ℝ, 0 < t → DifferentiableAt ℝ S.realOperator t,
        ContDiffOn ℝ ∞ S.realOperator (Set.Ioi 0) ] := by
  tfae_have 4 → 3 := fun h t ht ↦
    (h.contDiffAt (Ioi_mem_nhds ht)).differentiableAt (by simp)
  tfae_have 3 → 1 := fun h ↦ S.isImmediatelyDifferentiable_iff.mpr fun t ht x ↦
    ((ContinuousLinearMap.apply ℝ X x).differentiableAt.comp t (h t ht))
  tfae_have 1 → 2 := fun h t ht x ↦ h.realOperator_mem_domain ht x
  tfae_have 2 → 4 := S.contDiffOn_Ioi_of_forall_mem_domain
  tfae_finish

/-- On a Banach space `X`, `S` is immediately differentiable iff `S(t)(X) ⊆ S.domain` for all
`t > 0`. -/
theorem isImmediatelyDifferentiable_iff_mem_domain (S : StronglyContinuousSemigroup X) :
    S.IsImmediatelyDifferentiable ↔
      ∀ t : ℝ, 0 < t → ∀ x : X, S.realOperator t x ∈ S.domain :=
  (S.isImmediatelyDifferentiable_tfae).out 1 2

/-- On a Banach space `X`, `S` is immediately differentiable iff `S.realOperator` is differentiable
in operator norm at every `t > 0`. -/
theorem isImmediatelyDifferentiable_iff_differentiableAt_realOperator
    (S : StronglyContinuousSemigroup X) :
    S.IsImmediatelyDifferentiable ↔
      ∀ t : ℝ, 0 < t → DifferentiableAt ℝ S.realOperator t :=
  (S.isImmediatelyDifferentiable_tfae).out 1 3

/-- On a Banach space `X`, `S` is immediately differentiable iff `S.realOperator` is `C^∞` in
operator norm on `(0, ∞)`. -/
theorem isImmediatelyDifferentiable_iff_contDiffOn_Ioi (S : StronglyContinuousSemigroup X) :
    S.IsImmediatelyDifferentiable ↔ ContDiffOn ℝ ∞ S.realOperator (Set.Ioi 0) :=
  (S.isImmediatelyDifferentiable_tfae).out 1 4

/-- Every immediately differentiable semigroup on a Banach space is `C^∞` in operator norm on
`(0, ∞)`. -/
theorem IsImmediatelyDifferentiable.contDiffOn_Ioi {S : StronglyContinuousSemigroup X}
    (h : S.IsImmediatelyDifferentiable) : ContDiffOn ℝ ∞ S.realOperator (Set.Ioi 0) :=
  (S.isImmediatelyDifferentiable_iff_contDiffOn_Ioi).mp h

/-- Every immediately differentiable semigroup on a Banach space is differentiable in operator norm
at every `t > 0`. -/
theorem IsImmediatelyDifferentiable.differentiableAt_realOperator
    {S : StronglyContinuousSemigroup X} (h : S.IsImmediatelyDifferentiable) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ S.realOperator t :=
  (S.isImmediatelyDifferentiable_iff_differentiableAt_realOperator).mp h t ht

/-- Every immediately differentiable semigroup on a Banach space is immediately norm-continuous. -/
theorem IsImmediatelyDifferentiable.isImmediatelyNormContinuous
    {S : StronglyContinuousSemigroup X} (h : S.IsImmediatelyDifferentiable) :
    S.IsImmediatelyNormContinuous :=
  (S.isImmediatelyNormContinuous_iff_continuousOn_Ioi).mpr h.contDiffOn_Ioi.continuousOn

/-- For an immediately differentiable semigroup on a Banach space, every iterated operator-norm
derivative `t ↦ iteratedDeriv n S.realOperator t` is continuous on `(0, ∞)`. -/
theorem IsImmediatelyDifferentiable.continuousOn_iteratedDeriv
    {S : StronglyContinuousSemigroup X} (h : S.IsImmediatelyDifferentiable) (n : ℕ) :
    ContinuousOn (iteratedDeriv n S.realOperator) (Set.Ioi 0) := by
  have hwithin : ContinuousOn (iteratedDerivWithin n S.realOperator (Set.Ioi 0)) (Set.Ioi 0) :=
    h.contDiffOn_Ioi.continuousOn_iteratedDerivWithin (by simp) isOpen_Ioi.uniqueDiffOn
  exact hwithin.congr fun t ht ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioi ht).symm

/-- For an immediately differentiable semigroup on a Banach space, `t ↦ ‖S^{(n)}(t)‖` is
continuous on `(0, ∞)` for every `n : ℕ`. -/
theorem IsImmediatelyDifferentiable.continuousOn_norm_iteratedDeriv
    {S : StronglyContinuousSemigroup X} (h : S.IsImmediatelyDifferentiable) (n : ℕ) :
    ContinuousOn (fun t : ℝ ↦ ‖iteratedDeriv n S.realOperator t‖) (Set.Ioi 0) :=
  continuous_norm.comp_continuousOn (h.continuousOn_iteratedDeriv n)

omit [CompleteSpace X] in
private theorem isDifferentiableAfter_similar_of {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {S : StronglyContinuousSemigroup X} {t₀ : ℝ≥0}
    (h : S.IsDifferentiableAfter t₀) (e : X ≃L[ℝ] Y) :
    (S.similar e).IsDifferentiableAfter t₀ := by
  intro t ht y
  have hd : DifferentiableAt ℝ (fun s ↦ e (S.realOperator s (e.symm y))) t :=
    e.toContinuousLinearMap.differentiableAt.comp t (h t ht (e.symm y))
  exact hd.congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ S.similar_realOperator_apply e s y)

omit [CompleteSpace X] in
/-- Invariance of `IsDifferentiableAfter` under topological linear similarity `e : X ≃L[ℝ] Y`. -/
theorem isDifferentiableAfter_similar_iff {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : StronglyContinuousSemigroup X) (e : X ≃L[ℝ] Y) (t₀ : ℝ≥0) :
    (S.similar e).IsDifferentiableAfter t₀ ↔ S.IsDifferentiableAfter t₀ := by
  have hsymm : (S.similar e).similar e.symm = S := by ext t x; simp
  exact ⟨fun h ↦ hsymm ▸ isDifferentiableAfter_similar_of h e.symm,
    fun h ↦ isDifferentiableAfter_similar_of h e⟩

omit [CompleteSpace X] in
/-- Invariance of `IsImmediatelyDifferentiable` under topological linear similarity. -/
theorem isImmediatelyDifferentiable_similar_iff {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (S : StronglyContinuousSemigroup X) (e : X ≃L[ℝ] Y) :
    (S.similar e).IsImmediatelyDifferentiable ↔ S.IsImmediatelyDifferentiable :=
  S.isDifferentiableAfter_similar_iff e 0

end DifferentiableSemigroups

/-! ### 2. Gevrey Class $\delta$ Operator Semigroups -/

section GevreySemigroups

section RealGevrey

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A `C₀`-semigroup `S` on `X` is of **Gevrey class `δ` after `t₀`** (`1 < δ`) if `S.realOperator`
is `C^∞` in operator norm on `(t₀, ∞)` and on every compact `K ⊆ (t₀, ∞)` and every `θ > 0` there
exists `C > 0` such that `‖S^{(n)}(t)‖ ≤ C * θ ^ n * (n!) ^ δ` for all `t ∈ K` and `n : ℕ`
(S. W. Taylor 1989; S. Chen and R. Triggiani 1990). -/
def IsGevreyAfter (S : StronglyContinuousSemigroup X) (δ : ℝ) (t₀ : ℝ≥0) : Prop :=
  1 < δ ∧ ContDiffOn ℝ ∞ S.realOperator (Set.Ioi (t₀ : ℝ)) ∧
    ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ioi (t₀ : ℝ) → ∀ θ : ℝ, 0 < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ t ∈ K, ∀ n : ℕ,
        ‖iteratedDeriv n S.realOperator t‖ ≤ C * θ ^ n * (n.factorial : ℝ) ^ δ

/-- Unfolding equation for `StronglyContinuousSemigroup.IsGevreyAfter`. -/
theorem isGevreyAfter_def (S : StronglyContinuousSemigroup X) (δ : ℝ) (t₀ : ℝ≥0) :
    S.IsGevreyAfter δ t₀ =
      (1 < δ ∧ ContDiffOn ℝ ∞ S.realOperator (Set.Ioi (t₀ : ℝ)) ∧
        ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ioi (t₀ : ℝ) → ∀ θ : ℝ, 0 < θ →
          ∃ C : ℝ, 0 < C ∧ ∀ t ∈ K, ∀ n : ℕ,
            ‖iteratedDeriv n S.realOperator t‖ ≤ C * θ ^ n * (n.factorial : ℝ) ^ δ) :=
  (rfl)

/-- Logical characterization of `StronglyContinuousSemigroup.IsGevreyAfter`. -/
@[simp, grind =]
theorem isGevreyAfter_iff (S : StronglyContinuousSemigroup X) (δ : ℝ) (t₀ : ℝ≥0) :
    S.IsGevreyAfter δ t₀ ↔
      1 < δ ∧ ContDiffOn ℝ ∞ S.realOperator (Set.Ioi (t₀ : ℝ)) ∧
        ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ioi (t₀ : ℝ) → ∀ θ : ℝ, 0 < θ →
          ∃ C : ℝ, 0 < C ∧ ∀ t ∈ K, ∀ n : ℕ,
            ‖iteratedDeriv n S.realOperator t‖ ≤ C * θ ^ n * (n.factorial : ℝ) ^ δ :=
  Iff.rfl

/-- A `C₀`-semigroup `S` on `X` is of **Gevrey class `δ`** if it is Gevrey of order `δ` on `(0, ∞)`
(`t₀ = 0`). -/
def IsGevrey (S : StronglyContinuousSemigroup X) (δ : ℝ) : Prop :=
  S.IsGevreyAfter δ 0

/-- Unfolding equation for `StronglyContinuousSemigroup.IsGevrey`. -/
theorem isGevrey_def (S : StronglyContinuousSemigroup X) (δ : ℝ) :
    S.IsGevrey δ = S.IsGevreyAfter δ 0 :=
  (rfl)

/-- Logical characterization of `StronglyContinuousSemigroup.IsGevrey`. -/
@[simp, grind =]
theorem isGevrey_iff (S : StronglyContinuousSemigroup X) (δ : ℝ) :
    S.IsGevrey δ ↔
      1 < δ ∧ ContDiffOn ℝ ∞ S.realOperator (Set.Ioi 0) ∧
        ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ioi 0 → ∀ θ : ℝ, 0 < θ →
          ∃ C : ℝ, 0 < C ∧ ∀ t ∈ K, ∀ n : ℕ,
            ‖iteratedDeriv n S.realOperator t‖ ≤ C * θ ^ n * (n.factorial : ℝ) ^ δ := by
  simp only [isGevrey_def, isGevreyAfter_iff, NNReal.coe_zero]

/-- A Gevrey-after-`t₀` semigroup has order `1 < δ`. -/
theorem IsGevreyAfter.one_lt {S : StronglyContinuousSemigroup X} {δ : ℝ} {t₀ : ℝ≥0}
    (h : S.IsGevreyAfter δ t₀) : 1 < δ :=
  h.1

/-- A Gevrey-after-`t₀` semigroup is `C^∞` in operator norm on `(t₀, ∞)`. -/
theorem IsGevreyAfter.contDiffOn {S : StronglyContinuousSemigroup X} {δ : ℝ} {t₀ : ℝ≥0}
    (h : S.IsGevreyAfter δ t₀) : ContDiffOn ℝ ∞ S.realOperator (Set.Ioi (t₀ : ℝ)) :=
  h.2.1

/-- Monotonicity of `IsGevreyAfter` in the threshold time `t₀ ≤ t₁`. -/
theorem IsGevreyAfter.mono_time {S : StronglyContinuousSemigroup X} {δ : ℝ} {t₀ t₁ : ℝ≥0}
    (h : S.IsGevreyAfter δ t₀) (hle : t₀ ≤ t₁) : S.IsGevreyAfter δ t₁ := by
  have hsub : Set.Ioi (t₁ : ℝ) ⊆ Set.Ioi (t₀ : ℝ) :=
    Set.Ioi_subset_Ioi (NNReal.coe_le_coe.mpr hle)
  exact ⟨h.1, h.2.1.mono hsub, fun K hK hKsub θ hθ ↦ h.2.2 K hK (hKsub.trans hsub) θ hθ⟩

/-- Monotonicity of `IsGevreyAfter` in the Gevrey exponent `δ₁ ≤ δ₂`. -/
theorem IsGevreyAfter.mono_order {S : StronglyContinuousSemigroup X} {δ₁ δ₂ : ℝ} {t₀ : ℝ≥0}
    (h : S.IsGevreyAfter δ₁ t₀) (hle : δ₁ ≤ δ₂) : S.IsGevreyAfter δ₂ t₀ := by
  refine ⟨h.1.trans_le hle, h.2.1, fun K hK hKsub θ hθ ↦ ?_⟩
  obtain ⟨C, hC, hbd⟩ := h.2.2 K hK hKsub θ hθ
  refine ⟨C, hC, fun t ht n ↦ (hbd t ht n).trans ?_⟩
  have hfac : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hfac hle) (by positivity)

/-- Every `IsGevrey δ` semigroup satisfies `IsGevreyAfter δ t₀` for every `t₀ : ℝ≥0`. -/
theorem IsGevrey.isGevreyAfter {S : StronglyContinuousSemigroup X} {δ : ℝ}
    (h : S.IsGevrey δ) (t₀ : ℝ≥0) : S.IsGevreyAfter δ t₀ :=
  IsGevreyAfter.mono_time h zero_le

/-- Monotonicity of `IsGevrey` in the Gevrey exponent `δ₁ ≤ δ₂`. -/
theorem IsGevrey.mono {S : StronglyContinuousSemigroup X} {δ₁ δ₂ : ℝ}
    (h : S.IsGevrey δ₁) (hle : δ₁ ≤ δ₂) : S.IsGevrey δ₂ :=
  IsGevreyAfter.mono_order h hle

/-- Every Gevrey-after-`t₀` semigroup is differentiable after `t₀`. -/
theorem IsGevreyAfter.isDifferentiableAfter {S : StronglyContinuousSemigroup X} {δ : ℝ} {t₀ : ℝ≥0}
    (h : S.IsGevreyAfter δ t₀) : S.IsDifferentiableAfter t₀ :=
  fun t ht x ↦ (ContinuousLinearMap.apply ℝ X x).differentiableAt.comp t
    ((h.contDiffOn.contDiffAt (Ioi_mem_nhds ht)).differentiableAt (by simp))

/-- Every Gevrey semigroup is immediately differentiable. -/
theorem IsGevrey.isImmediatelyDifferentiable {S : StronglyContinuousSemigroup X} {δ : ℝ}
    (h : S.IsGevrey δ) : S.IsImmediatelyDifferentiable :=
  IsGevreyAfter.isDifferentiableAfter h

/-- Every Gevrey semigroup is immediately norm-continuous. -/
theorem IsGevrey.isImmediatelyNormContinuous {S : StronglyContinuousSemigroup X} {δ : ℝ}
    (h : S.IsGevrey δ) : S.IsImmediatelyNormContinuous :=
  (S.isImmediatelyNormContinuous_iff_continuousOn_Ioi).mpr h.2.1.continuousOn

end RealGevrey

section ComplexGevrey

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private noncomputable def clmComplexPart (T : X →L[ℝ] X) : X →L[ℂ] X :=
  let J : X →L[ℝ] X := (Complex.I • ContinuousLinearMap.id ℂ X).restrictScalars ℝ
  let P : X →L[ℝ] X := (2⁻¹ : ℝ) • (T - J.comp (T.comp J))
  { toFun := P
    map_add' := P.map_add
    map_smul' := fun z x ↦ by
      have hJ : ∀ u : X, J u = Complex.I • u := fun _ ↦ rfl
      have hII : ∀ u : X, Complex.I • (Complex.I • u) = -u := fun u ↦ by
        rw [smul_smul, Complex.I_mul_I, neg_one_smul]
      have hPI : ∀ u : X, P (Complex.I • u) = Complex.I • P u := fun u ↦ by
        change (2⁻¹ : ℝ) • (T (Complex.I • u) - Complex.I • T (Complex.I • (Complex.I • u))) =
          Complex.I • ((2⁻¹ : ℝ) • (T u - Complex.I • T (Complex.I • u)))
        rw [hII u, T.map_neg, smul_neg, sub_neg_eq_add, smul_comm Complex.I (2⁻¹ : ℝ),
          smul_sub, hII (T (Complex.I • u)), sub_neg_eq_add, add_comm]
      have hz : ∀ u : X, z • u = (z.re : ℝ) • u + (z.im : ℝ) • (Complex.I • u) := fun u ↦ by
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
          smul_smul, ← add_smul]
        simp only [Complex.coe_algebraMap, Complex.re_add_im]
      rw [RingHom.id_apply, hz x, P.map_add, P.map_smul, P.map_smul, hPI x, ← hz (P x)]
    cont := P.continuous }

private theorem clmComplexPart_apply (T : X →L[ℝ] X) (x : X) :
    clmComplexPart T x = (2⁻¹ : ℝ) • (T x - Complex.I • T (Complex.I • x)) :=
  rfl

/-- Explicit continuous `ℝ`-linear retraction `(X →L[ℝ] X) →L[ℝ] (X →L[ℂ] X)` sending `T` to
`x ↦ 2⁻¹ • (T x - i • T (i • x))`, which is a left inverse to `restrictScalars ℝ`. -/
private noncomputable def clmComplexRetract : (X →L[ℝ] X) →L[ℝ] (X →L[ℂ] X) :=
  LinearMap.mkContinuous
    { toFun := clmComplexPart
      map_add' := fun T₁ T₂ ↦ by
        ext x
        simp only [clmComplexPart_apply, add_apply, smul_add, smul_sub]
        abel
      map_smul' := fun c T ↦ by
        ext x
        simp only [clmComplexPart_apply, smul_apply, RingHom.id_apply]
        rw [smul_sub, smul_comm c (2⁻¹ : ℝ), smul_comm Complex.I c, ← smul_sub, ← smul_sub] }
    1 fun T ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x ↦ ?_
      change ‖clmComplexPart T x‖ ≤ ‖T‖ * ‖x‖
      rw [clmComplexPart_apply, norm_smul, Real.norm_of_nonneg (by norm_num)]
      have h1 : ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
      have h2 : ‖Complex.I • T (Complex.I • x)‖ ≤ ‖T‖ * ‖x‖ := by
        rw [norm_smul, Complex.norm_I, one_mul]
        simpa [norm_smul] using T.le_opNorm (Complex.I • x)
      linarith [norm_sub_le (T x) (Complex.I • T (Complex.I • x))]

private theorem clmComplexRetract_restrictScalars (L : X →L[ℂ] X) :
    clmComplexRetract (L.restrictScalars ℝ) = L := by
  ext x
  change clmComplexPart (L.restrictScalars ℝ) x = L x
  rw [clmComplexPart_apply]
  change (2⁻¹ : ℝ) • (L x - Complex.I • L (Complex.I • x)) = L x
  rw [L.map_smul, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, ← two_smul ℝ (L x),
    smul_smul]
  norm_num

private theorem clm_iteratedDeriv_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : ℝ → E} {t : ℝ}
    (hf : ContDiffAt ℝ ∞ f t) (n : ℕ) :
    iteratedDeriv n (L ∘ f) t = L (iteratedDeriv n f t) := by
  have h := L.iteratedFDeriv_comp_left hf (i := n) (WithTop.coe_le_coe.mpr le_top)
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv, h]
  rfl

/-- For a complex-linear semigroup `S`, `IsGevreyAfter δ t₀` is equivalent to `C^∞` regularity and
the same Gevrey factorial bounds for the `ℂ`-linear operator family
`t ↦ S.complexLinearOperator hS t.toNNReal` in `X →L[ℂ] X`. -/
theorem isGevreyAfter_iff_complexLinearOperator (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (δ : ℝ) (t₀ : ℝ≥0) :
    S.IsGevreyAfter δ t₀ ↔
      1 < δ ∧
        ContDiffOn ℝ ∞ (fun t : ℝ ↦ S.complexLinearOperator hS t.toNNReal) (Set.Ioi (t₀ : ℝ)) ∧
        ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ioi (t₀ : ℝ) → ∀ θ : ℝ, 0 < θ →
          ∃ C : ℝ, 0 < C ∧ ∀ t ∈ K, ∀ n : ℕ,
            ‖iteratedDeriv n (fun s : ℝ ↦ S.complexLinearOperator hS s.toNNReal) t‖ ≤
              C * θ ^ n * (n.factorial : ℝ) ^ δ := by
  let ι : (X →L[ℂ] X) →L[ℝ] (X →L[ℝ] X) :=
    (ContinuousLinearMap.restrictScalarsIsometry ℂ X X ℝ ℝ).toContinuousLinearMap
  let Fc : ℝ → X →L[ℂ] X := fun t ↦ S.complexLinearOperator hS t.toNNReal
  have hreal_eq : S.realOperator = ι ∘ Fc := by
    ext t x
    rw [S.realOperator_def, Function.comp_apply]
    exact (S.complexLinearOperator_apply hS t.toNNReal x).symm
  have hFc_eq : Fc = clmComplexRetract ∘ S.realOperator := by
    ext t x
    rw [hreal_eq, Function.comp_apply, Function.comp_apply]
    change (Fc t) x = clmComplexRetract ((Fc t).restrictScalars ℝ) x
    rw [clmComplexRetract_restrictScalars]
  have hsmooth_iff : ContDiffOn ℝ ∞ S.realOperator (Set.Ioi (t₀ : ℝ)) ↔
      ContDiffOn ℝ ∞ Fc (Set.Ioi (t₀ : ℝ)) :=
    ⟨fun h ↦ hFc_eq ▸ clmComplexRetract.contDiff.comp_contDiffOn h,
      fun h ↦ hreal_eq ▸ ι.contDiff.comp_contDiffOn h⟩
  rw [isGevreyAfter_iff]
  refine ⟨fun ⟨hδ, hcd, hbd⟩ ↦ ⟨hδ, hsmooth_iff.mp hcd, fun K hK hKsub θ hθ ↦ ?_⟩,
    fun ⟨hδ, hcd, hbd⟩ ↦ ⟨hδ, hsmooth_iff.mpr hcd, fun K hK hKsub θ hθ ↦ ?_⟩⟩
  · obtain ⟨C, hC, hCK⟩ := hbd K hK hKsub θ hθ
    refine ⟨C, hC, fun t ht n ↦ ?_⟩
    have hcdFc : ContDiffAt ℝ ∞ Fc t := (hsmooth_iff.mp hcd).contDiffAt (Ioi_mem_nhds (hKsub ht))
    have hnorm : ‖iteratedDeriv n S.realOperator t‖ = ‖iteratedDeriv n Fc t‖ := by
      rw [hreal_eq, clm_iteratedDeriv_comp ι hcdFc n]
      exact ContinuousLinearMap.norm_restrictScalars _
    exact hnorm ▸ hCK t ht n
  · obtain ⟨C, hC, hCK⟩ := hbd K hK hKsub θ hθ
    refine ⟨C, hC, fun t ht n ↦ ?_⟩
    have hcdFc : ContDiffAt ℝ ∞ Fc t := hcd.contDiffAt (Ioi_mem_nhds (hKsub ht))
    have hnorm : ‖iteratedDeriv n S.realOperator t‖ = ‖iteratedDeriv n Fc t‖ := by
      rw [hreal_eq, clm_iteratedDeriv_comp ι hcdFc n]
      exact ContinuousLinearMap.norm_restrictScalars _
    exact hnorm.symm ▸ hCK t ht n

/-- Complex-linear characterization of `IsGevrey δ` in terms of `S.complexLinearOperator hS`. -/
theorem isGevrey_iff_complexLinearOperator (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (δ : ℝ) :
    S.IsGevrey δ ↔
      1 < δ ∧ ContDiffOn ℝ ∞ (fun t : ℝ ↦ S.complexLinearOperator hS t.toNNReal) (Set.Ioi 0) ∧
        ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ioi 0 → ∀ θ : ℝ, 0 < θ →
          ∃ C : ℝ, 0 < C ∧ ∀ t ∈ K, ∀ n : ℕ,
            ‖iteratedDeriv n (fun s : ℝ ↦ S.complexLinearOperator hS s.toNNReal) t‖ ≤
              C * θ ^ n * (n.factorial : ℝ) ^ δ := by
  simpa only [isGevrey_def, NNReal.coe_zero] using
    S.isGevreyAfter_iff_complexLinearOperator hS δ 0

end ComplexGevrey

end GevreySemigroups

/-! ### 3. Spectrum-Determined Growth and Exponential Stability on Complex Hilbert Spaces -/

section SpectrumDeterminedGrowth

section BanachResolventDecay

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- **Operator-norm Riemann–Lebesgue lemma for immediately norm-continuous semigroups**: if `S` is
immediately norm-continuous with growth bound `(ω₁, M₁)` and `a₀ > ω₁`, then
`‖R(a₀ + i b, A)‖ → 0` as `|b| → ∞` along `Filter.cocompact ℝ`. -/
theorem IsImmediatelyNormContinuous.tendsto_resolvent_complexGenerator_cocompact_zero
    {S : StronglyContinuousSemigroup X} (hcont : S.IsImmediatelyNormContinuous)
    (hS : S.IsComplexLinear) {ω₁ M₁ a₀ : ℝ} (hb : S.HasGrowthBound ω₁ M₁) (ha₀ : ω₁ < a₀) :
    Tendsto (fun b : ℝ ↦
      LinearPMap.resolvent (S.complexGenerator hS) ((a₀ : ℂ) + (b : ℂ) * Complex.I))
      (cocompact ℝ) (𝓝 0) := by
  let F : ℝ → (X →L[ℂ] X) := Set.indicator (Set.Ioi 0)
    (fun t ↦ Real.exp (-(a₀ * t)) • S.complexLinearOperator hS t.toNNReal)
  have hF_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ Real.exp (-(a₀ * t)) • S.complexLinearOperator hS t.toNNReal)
      (volume.restrict (Set.Ioi 0)) := by
    have hcont_c : ContinuousOn (fun t : ℝ ↦ S.complexLinearOperator hS t.toNNReal)
        (Set.Ioi 0) := by
      have heq : (fun t : ℝ ↦ S.complexLinearOperator hS t.toNNReal) =
          clmComplexRetract ∘ S.realOperator := by
        ext t x
        rw [Function.comp_apply, S.realOperator_def,
          ← S.complexLinearOperator_restrictScalars hS t.toNNReal,
          clmComplexRetract_restrictScalars]
      rw [heq]
      exact clmComplexRetract.continuous.comp_continuousOn hcont.continuousOn_Ioi
    exact ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(a₀ * t))).continuousOn.smul
      hcont_c).aestronglyMeasurable measurableSet_Ioi
  have hF_int_on : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-(a₀ * t)) • S.complexLinearOperator hS t.toNNReal) (Set.Ioi 0) := by
    refine Integrable.mono'
      ((exp_neg_integrableOn_Ioi 0 (sub_pos.mpr ha₀)).integrable.const_mul M₁) hF_meas ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      ← ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ),
      S.complexLinearOperator_restrictScalars, ← S.realOperator_def]
    calc Real.exp (-(a₀ * t)) * ‖S.realOperator t‖
        ≤ Real.exp (-(a₀ * t)) * (M₁ * Real.exp (ω₁ * t)) :=
          mul_le_mul_of_nonneg_left (hb.bound t ht.le) (Real.exp_nonneg _)
      _ = M₁ * Real.exp (-(a₀ - ω₁) * t) := by
          rw [show -(a₀ - ω₁) * t = -(a₀ * t) + ω₁ * t by ring, Real.exp_add]; ring
  have hF_int : Integrable F := (integrable_indicator_iff measurableSet_Ioi).mpr hF_int_on
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  let φ : ℝ ≃ₜ ℝ := Homeomorph.mulRight₀ (2 * Real.pi)⁻¹ (inv_ne_zero hpi)
  have hfreq : Tendsto φ (cocompact ℝ) (cocompact ℝ) := φ.map_cocompact.le
  refine ((Real.tendsto_integral_exp_smul_cocompact F).comp hfreq).congr fun b ↦ ?_
  ext x
  have hchar : Integrable (fun t : ℝ ↦ 𝐞 (-(t * φ b)) • F t) := by
    refine hF_int.norm.mono'
      (((Real.continuous_fourierChar.comp (by fun_prop)).aestronglyMeasurable).smul
        hF_int.aestronglyMeasurable)
      (.of_forall fun t ↦ by
        rw [Circle.smul_def, norm_smul, Real.fourierChar_apply, Complex.norm_exp_ofReal_mul_I,
          one_mul])
  rw [Function.comp_apply, ContinuousLinearMap.integral_apply hchar x,
    S.resolvent_complexGenerator_apply hS hb (by simp [ha₀]) x,
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Set.Ioi (0 : ℝ)
  · simp only [F, Set.indicator_of_mem ht, Circle.smul_def, Real.fourierChar_apply, smul_apply,
      S.complexLinearOperator_apply hS, ← S.realOperator_def]
    rw [show (Real.exp (-(a₀ * t)) • S.realOperator t x : X) =
        Complex.ofReal (Real.exp (-(a₀ * t))) • S.realOperator t x from
          (Complex.coe_smul _ _).symm,
      Complex.ofReal_exp, smul_smul, ← Complex.exp_add]
    congr 2
    change Complex.ofReal (2 * Real.pi * -(t * (b * (2 * Real.pi)⁻¹))) * Complex.I + _ = _
    push_cast
    field_simp [hpi]
    ring
  · simp only [F, Set.indicator_of_notMem ht, Circle.smul_def, smul_zero, zero_apply]

/-- On any complex Banach space, if `S` is immediately norm-continuous and
`complexSpectralBound A < σ`, then `{z : ℂ | σ ≤ z.re} ⊆ A.resolventSet` and `A.resolvent` is
uniformly bounded in operator norm on `{z : ℂ | σ ≤ z.re}`. -/
theorem IsImmediatelyNormContinuous.resolvent_bounded_halfPlane_of_complexSpectralBound_lt
    {S : StronglyContinuousSemigroup X} (hcont : S.IsImmediatelyNormContinuous)
    (hS : S.IsComplexLinear) {σ : ℝ}
    (hσ : complexSpectralBound (S.complexGenerator hS) < (σ : EReal)) :
    {z : ℂ | σ ≤ z.re} ⊆ (S.complexGenerator hS).continuousResolventSet ∧
      ∃ K : ℝ, ∀ z : ℂ, σ ≤ z.re →
        ‖LinearPMap.resolvent (S.complexGenerator hS) z‖ ≤ K := by
  set A := S.complexGenerator hS
  have hmem : {z : ℂ | σ ≤ z.re} ⊆ A.continuousResolventSet := fun z hz ↦
    mem_continuousResolventSet_of_complexSpectralBound_lt
      (hσ.trans_le (EReal.coe_le_coe_iff.mpr hz))
  rcases S.existsGrowthBound with ⟨ω₁, M₁, hb₁⟩
  set a₀ : ℝ := max ω₁ σ + 1
  have ha₀_ω : ω₁ + 1 ≤ a₀ := by dsimp only [a₀]; linarith [le_max_left ω₁ σ]
  have ha₀_σ : σ + 1 ≤ a₀ := by dsimp only [a₀]; linarith [le_max_right ω₁ σ]
  have ha₀_gt : ω₁ < a₀ := by linarith
  have hdenom_pos : 0 < a₀ - σ + 1 := by linarith
  have hrl := tendsto_zero_iff_norm_tendsto_zero.mp
    (hcont.tendsto_resolvent_complexGenerator_cocompact_zero hS hb₁ ha₀_gt)
  have hrad_pos : 0 < 1 / (2 * (a₀ - σ + 1)) := by positivity
  obtain ⟨K_c, hKc_comp, hKc_out⟩ :=
    Filter.hasBasis_cocompact.eventually_iff.mp (hrl.eventually (gt_mem_nhds hrad_pos))
  obtain ⟨B₁, hB₁⟩ := hKc_comp.isBounded.subset_closedBall 0
  set B₀ : ℝ := max B₁ 1 + 1
  have hB₀_pos : 0 < B₀ := by dsimp only [B₀]; positivity
  have hsmall_tail : ∀ b : ℝ, B₀ ≤ |b| →
      ‖A.resolvent ((a₀ : ℂ) + (b : ℂ) * Complex.I)‖ ≤ 1 / (2 * (a₀ - σ + 1)) := fun b hb ↦ by
    have hnot : b ∉ K_c := fun hmem_c ↦ by
      have hle := hB₁ hmem_c
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hle
      dsimp only [B₀] at hb
      linarith [le_max_left B₁ 1]
    exact (hKc_out hnot).le
  let rect : Set ℂ := Set.Icc σ a₀ ×ℂ Set.Icc (-B₀) B₀
  have hrect_comp : IsCompact rect := isCompact_Icc.reProdIm isCompact_Icc
  have hrect_sub : rect ⊆ A.continuousResolventSet := fun z hz ↦ hmem hz.1.1
  obtain ⟨M_rect, hM_rect⟩ := hrect_comp.exists_bound_of_continuousOn
    ((LinearPMap.analyticOnNhd_resolvent A).continuousOn.mono hrect_sub)
  refine ⟨hmem, max (max M₁ 1) M_rect, fun z hz ↦ ?_⟩
  rcases le_or_gt a₀ z.re with hz_hi | hz_lo
  · have hle := S.norm_resolvent_complexGenerator_le hS hb₁ (by linarith : ω₁ < z.re)
    have h1 : M₁ / (z.re - ω₁) ≤ M₁ :=
      div_le_self (zero_le_one.trans hb₁.one_le) (by linarith)
    exact (hle.trans h1).trans ((le_max_left M₁ 1).trans (le_max_left _ _))
  · rcases le_or_gt B₀ |z.im| with him_hi | him_lo
    · set w : ℂ := (a₀ : ℂ) + (z.im : ℂ) * Complex.I
      have hw_re : ω₁ < w.re := by simp [w, ha₀_gt]
      have hw_mem : w ∈ A.continuousResolventSet :=
        S.mem_continuousResolventSet_complexGenerator hS hb₁ hw_re
      have hzw_norm : ‖z - w‖ = a₀ - z.re := by
        have hzw : z - w = ((z.re - a₀ : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [w]
        rw [hzw, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith), neg_sub]
      have hRw := hsmall_tail z.im him_hi
      have hq : ‖z - w‖ * ‖A.resolvent w‖ ≤ 1 / 2 := by
        rw [hzw_norm]
        calc (a₀ - z.re) * ‖A.resolvent w‖
            ≤ (a₀ - σ) * (1 / (2 * (a₀ - σ + 1))) :=
              mul_le_mul (by linarith) hRw (norm_nonneg _) (by linarith)
          _ ≤ (a₀ - σ + 1) * (1 / (2 * (a₀ - σ + 1))) := by gcongr; linarith
          _ = 1 / 2 := by field_simp [hdenom_pos.ne']
      have hneum := LinearPMap.norm_resolvent_sub_sum_le hw_mem
        (hq.trans_lt (by norm_num : (1 / 2 : ℝ) < 1)) 0
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one] at hneum
      have h1 : ‖A.resolvent z‖ ≤ 1 := by
        calc ‖A.resolvent z‖
            ≤ ‖A.resolvent w‖ / (1 - ‖z - w‖ * ‖A.resolvent w‖) := hneum
          _ ≤ (1 / (2 * (a₀ - σ + 1))) / (1 / 2) := by
              refine div_le_div₀ (by positivity) hRw (by norm_num) (by linarith)
          _ = 1 / (a₀ - σ + 1) := by field_simp [hdenom_pos.ne']
          _ ≤ 1 := div_le_one_of_le₀ (by linarith) hdenom_pos.le
      exact h1.trans ((le_max_right M₁ 1).trans (le_max_left _ _))
    · have hz_rect : z ∈ rect :=
        ⟨⟨hz, hz_lo.le⟩, ⟨(abs_lt.mp him_lo).1.le, (abs_lt.mp him_lo).2.le⟩⟩
      exact (hM_rect z hz_rect).trans (le_max_right _ _)

/-- On any complex Banach space, if `S` is immediately norm-continuous and every spectral point of
`A = S.complexGenerator hS` has strictly negative real part (`z.re < 0`), then
`complexSpectralBound A < 0` (the spectrum is bounded away from the imaginary axis). -/
theorem IsImmediatelyNormContinuous.complexSpectralBound_lt_zero_of_spectrum_subset_leftHalfPlane
    {S : StronglyContinuousSemigroup X} (hcont : S.IsImmediatelyNormContinuous)
    (hS : S.IsComplexLinear)
    (hspec : ∀ z ∈ (S.complexGenerator hS).spectrum, z.re < 0) :
    complexSpectralBound (S.complexGenerator hS) < 0 := by
  set A := S.complexGenerator hS
  rcases S.existsGrowthBound with ⟨ω₁, M₁, hb₁⟩
  set a₀ : ℝ := max ω₁ 0 + 1
  have ha₀_ω : ω₁ < a₀ := by dsimp only [a₀]; linarith [le_max_left ω₁ 0]
  have ha₀_pos : 0 < a₀ := by dsimp only [a₀]; linarith [le_max_right ω₁ 0]
  have hrl := tendsto_zero_iff_norm_tendsto_zero.mp
    (hcont.tendsto_resolvent_complexGenerator_cocompact_zero hS hb₁ ha₀_ω)
  obtain ⟨K_c, hKc_comp, hKc_out⟩ := Filter.hasBasis_cocompact.eventually_iff.mp
    (hrl.eventually (gt_mem_nhds (by positivity : 0 < 1 / (2 * (a₀ + 1)))))
  obtain ⟨B₁, hB₁⟩ := hKc_comp.isBounded.subset_closedBall 0
  set B₀ : ℝ := max B₁ 1 + 1
  have hB₀_pos : 0 < B₀ := by dsimp only [B₀]; positivity
  have himag_mem : ∀ b : ℝ, (b : ℂ) * Complex.I ∈ A.continuousResolventSet := fun b ↦ by
    by_contra hnot
    have hlt := hspec _ ((A.mem_spectrum_iff _).mpr hnot)
    simp at hlt
  have hcont_imag : ContinuousOn (fun b : ℝ ↦ A.resolvent ((b : ℂ) * Complex.I))
      (Set.Icc (-B₀) B₀) :=
    (LinearPMap.analyticOnNhd_resolvent A).continuousOn.comp (by fun_prop)
      fun b _ ↦ himag_mem b
  obtain ⟨M_im, hM_im⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_imag
  set M' : ℝ := max M_im 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M_im 1)
  set ε : ℝ := min (1 / 2) (1 / (2 * M'))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hspec_le : ∀ z ∈ A.spectrum, z.re ≤ -ε := by
    intro z hz
    by_contra! hgt
    have hz_neg : z.re < 0 := hspec z hz
    rcases le_or_gt B₀ |z.im| with him_hi | him_lo
    · have hnot : z.im ∉ K_c := fun hc ↦ by
        have hle := hB₁ hc
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hle
        dsimp only [B₀] at him_hi
        linarith [le_max_left B₁ 1]
      set w : ℂ := (a₀ : ℂ) + (z.im : ℂ) * Complex.I
      have hw_re : ω₁ < w.re := by simp [w, ha₀_ω]
      have hw_mem : w ∈ A.continuousResolventSet :=
        S.mem_continuousResolventSet_complexGenerator hS hb₁ hw_re
      have hzw_norm : ‖z - w‖ = a₀ - z.re := by
        have hzw : z - w = ((z.re - a₀ : ℝ) : ℂ) := by apply Complex.ext <;> simp [w]
        rw [hzw, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith), neg_sub]
      have hmul_lt : ‖z - w‖ * ‖A.resolvent w‖ < 1 := by
        rw [hzw_norm]
        have hε_le : ε ≤ 1 / 2 := min_le_left _ _
        calc (a₀ - z.re) * ‖A.resolvent w‖
            ≤ (a₀ + 1) * (1 / (2 * (a₀ + 1))) :=
              mul_le_mul (by linarith) (hKc_out hnot).le (norm_nonneg _) (by linarith)
          _ = 1 / 2 := by field_simp [show a₀ + 1 ≠ 0 by linarith]
          _ < 1 := by norm_num
      exact (A.mem_spectrum_iff z).mp hz
        (TauCeti.LinearPMap.mem_continuousResolventSet_of_norm_mul_lt_one hw_mem hmul_lt)
    · set w : ℂ := (z.im : ℂ) * Complex.I
      have hw_mem : w ∈ A.continuousResolventSet := himag_mem z.im
      have hzw_norm : ‖z - w‖ = -z.re := by
        have hzw : z - w = (z.re : ℂ) := by apply Complex.ext <;> simp [w]
        rw [hzw, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hz_neg]
      have hRw : ‖A.resolvent w‖ ≤ M' :=
        (hM_im z.im ⟨(abs_lt.mp him_lo).1.le, (abs_lt.mp him_lo).2.le⟩).trans (le_max_left _ _)
      have hmul_lt : ‖z - w‖ * ‖A.resolvent w‖ < 1 := by
        rw [hzw_norm]
        have hε_le : ε ≤ 1 / (2 * M') := min_le_right _ _
        calc (-z.re) * ‖A.resolvent w‖
            ≤ ε * M' := mul_le_mul (by linarith) hRw (norm_nonneg _) hε_pos.le
          _ ≤ (1 / (2 * M')) * M' := mul_le_mul_of_nonneg_right hε_le hM'_pos.le
          _ = 1 / 2 := by field_simp [hM'_pos.ne']
          _ < 1 := by norm_num
      exact (A.mem_spectrum_iff z).mp hz
        (TauCeti.LinearPMap.mem_continuousResolventSet_of_norm_mul_lt_one hw_mem hmul_lt)
  have hle_eps : complexSpectralBound A ≤ ((-ε : ℝ) : EReal) := by
    rw [complexSpectralBound_def, sSup_le_iff]
    rintro _ ⟨z, hz, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hspec_le z hz)
  exact hle_eps.trans_lt (by rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]; linarith)

end BanachResolventDecay

section HilbertSDG

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Spectrum-Determined Growth for Immediately Norm-Continuous Semigroups on Hilbert Spaces**:
for any immediately norm-continuous complex-linear `C₀`-semigroup `S` on a complex Hilbert space
`H`, the uniform growth bound equals the spectral bound:
`S.growthBound = complexSpectralBound (S.complexGenerator hS)`. -/
theorem IsImmediatelyNormContinuous.growthBound_eq_complexSpectralBound
    {S : StronglyContinuousSemigroup H} (hcont : S.IsImmediatelyNormContinuous)
    (hS : S.IsComplexLinear) :
    S.growthBound = complexSpectralBound (S.complexGenerator hS) := by
  refine le_antisymm ?_ (S.complexSpectralBound_complexGenerator_le_growthBound hS)
  by_contra! hlt
  have htop : S.growthBound < ⊤ := S.growthBound_lt_top
  have hex_mid : ∃ σ : ℝ,
      complexSpectralBound (S.complexGenerator hS) < (σ : EReal) ∧
        (σ : EReal) < S.growthBound := by
    have hgb_ne_bot : S.growthBound ≠ ⊥ := (bot_le.trans_lt hlt).ne'
    set g : ℝ := S.growthBound.toReal
    have hg_coe : (g : EReal) = S.growthBound := EReal.coe_toReal htop.ne hgb_ne_bot
    rcases eq_or_ne (complexSpectralBound (S.complexGenerator hS)) ⊥ with hbot | hsb_ne_bot
    · refine ⟨g - 1, hbot ▸ EReal.bot_lt_coe (g - 1), ?_⟩
      rw [← hg_coe, EReal.coe_lt_coe_iff]; linarith
    · have hsb_ne_top : complexSpectralBound (S.complexGenerator hS) ≠ ⊤ :=
        (hlt.trans htop).ne
      set s₀ : ℝ := (complexSpectralBound (S.complexGenerator hS)).toReal
      have hs₀_coe : (s₀ : EReal) = complexSpectralBound (S.complexGenerator hS) :=
        EReal.coe_toReal hsb_ne_top hsb_ne_bot
      have hs₀_lt_g : s₀ < g := by rwa [← EReal.coe_lt_coe_iff, hs₀_coe, hg_coe]
      refine ⟨(s₀ + g) / 2, ?_, ?_⟩
      · rw [← hs₀_coe, EReal.coe_lt_coe_iff]; linarith
      · rw [← hg_coe, EReal.coe_lt_coe_iff]; linarith
  obtain ⟨σ, hσ_gt, hσ_lt⟩ := hex_mid
  obtain ⟨hmem, K, hK⟩ :=
    hcont.resolvent_bounded_halfPlane_of_complexSpectralBound_lt hS hσ_gt
  have hle :=
    PaperLib.Semigroups.StronglyContinuousSemigroup.growthBound_le_of_resolvent_bounded_halfPlane
      S hS (fun z (hz : σ < z.re) ↦ hmem hz.le) ⟨K, fun z hz ↦ hK z hz.le⟩
  exact hle.not_gt hσ_lt

/-- **Spectrum-Determined Growth for Immediately Differentiable Semigroups on Hilbert Spaces**. -/
theorem IsImmediatelyDifferentiable.growthBound_eq_complexSpectralBound
    {S : StronglyContinuousSemigroup H} (hdiff : S.IsImmediatelyDifferentiable)
    (hS : S.IsComplexLinear) :
    S.growthBound = complexSpectralBound (S.complexGenerator hS) :=
  hdiff.isImmediatelyNormContinuous.growthBound_eq_complexSpectralBound hS

/-- **Spectrum-Determined Growth for Gevrey Semigroups on Hilbert Spaces**. -/
theorem IsGevrey.growthBound_eq_complexSpectralBound
    {S : StronglyContinuousSemigroup H} {δ : ℝ} (hgev : S.IsGevrey δ) (hS : S.IsComplexLinear) :
    S.growthBound = complexSpectralBound (S.complexGenerator hS) :=
  hgev.isImmediatelyDifferentiable.growthBound_eq_complexSpectralBound hS

/-- **Left-Half-Plane Spectral Stability for Immediately Norm-Continuous Semigroups**: on a complex
Hilbert space `H`, if `S` is immediately norm-continuous and every `z ∈ σ(A)` satisfies `z.re < 0`,
then `S` is uniformly exponentially stable. -/
theorem IsImmediatelyNormContinuous.isUniformlyExponentiallyStable_of_spectrum_subset_leftHalfPlane
    {S : StronglyContinuousSemigroup H} (hcont : S.IsImmediatelyNormContinuous)
    (hS : S.IsComplexLinear)
    (hspec : ∀ z ∈ (S.complexGenerator hS).spectrum, z.re < 0) :
    S.IsUniformlyExponentiallyStable := by
  rw [S.isUniformlyExponentiallyStable_iff_growthBound_lt_zero,
    hcont.growthBound_eq_complexSpectralBound hS]
  exact hcont.complexSpectralBound_lt_zero_of_spectrum_subset_leftHalfPlane hS hspec

/-- **Left-Half-Plane Spectral Stability for Immediately Differentiable Semigroups**: on a complex
Hilbert space `H`, if `S` is immediately differentiable and every `z ∈ σ(A)` satisfies `z.re < 0`,
then `S` is uniformly exponentially stable. -/
theorem IsImmediatelyDifferentiable.isUniformlyExponentiallyStable_of_spectrum_subset_leftHalfPlane
    {S : StronglyContinuousSemigroup H} (hdiff : S.IsImmediatelyDifferentiable)
    (hS : S.IsComplexLinear)
    (hspec : ∀ z ∈ (S.complexGenerator hS).spectrum, z.re < 0) :
    S.IsUniformlyExponentiallyStable :=
  hdiff.isImmediatelyNormContinuous.isUniformlyExponentiallyStable_of_spectrum_subset_leftHalfPlane
    hS hspec

/-- **Left-Half-Plane Spectral Stability for Gevrey Semigroups**: on a complex Hilbert space `H`,
if `S.IsGevrey δ` and every `z ∈ σ(A)` satisfies `z.re < 0`, then `S` is uniformly exponentially
stable. -/
theorem IsGevrey.isUniformlyExponentiallyStable_of_spectrum_subset_leftHalfPlane
    {S : StronglyContinuousSemigroup H} {δ : ℝ} (hgev : S.IsGevrey δ) (hS : S.IsComplexLinear)
    (hspec : ∀ z ∈ (S.complexGenerator hS).spectrum, z.re < 0) :
    S.IsUniformlyExponentiallyStable :=
  hgev.isImmediatelyDifferentiable.isUniformlyExponentiallyStable_of_spectrum_subset_leftHalfPlane
    hS hspec

end HilbertSDG

end SpectrumDeterminedGrowth

/-! ### 4. Concrete Infinite-Dimensional Diagonal $\ell^2(\mathbb{N}; \mathbb{C})$ Witnesses -/

end TauCeti.Semigroups.StronglyContinuousSemigroup

namespace lp

section LpDiagonalWitnesses

/-- Unitary diagonal coefficient family `n ↦ exp (i * t * (n + 1))` in `ℓ^∞(ℕ, ℂ)` (`t ≥ 0`),
demonstrating that an imaginary-axis spectrum without real damping fails immediate
differentiability and Gevrey regularity. -/
private noncomputable def unitaryDiagCoeff (t : ℝ) : ℓ^∞(ℕ, ℂ) :=
  ⟨fun n : ℕ ↦ Complex.exp (((t * ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I),
    memℓp_infty ⟨1, by rintro _ ⟨n, rfl⟩; exact (Complex.norm_exp_ofReal_mul_I _).le⟩⟩

@[simp]
private theorem unitaryDiagCoeff_apply (t : ℝ) (n : ℕ) :
    unitaryDiagCoeff t n = Complex.exp (((t * ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) :=
  (rfl)

private theorem norm_unitaryDiagCoeff_apply (t : ℝ) (n : ℕ) :
    ‖unitaryDiagCoeff t n‖ = 1 := by
  rw [unitaryDiagCoeff_apply, Complex.norm_exp_ofReal_mul_I]

private noncomputable def evalRealLp2CLM (n : ℕ) : ℓ^2(ℕ, ℂ) →L[ℝ] ℂ :=
  (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n).restrictScalars ℝ

private theorem evalRealLp2CLM_apply (n : ℕ) (z : ℓ^2(ℕ, ℂ)) :
    evalRealLp2CLM n z = z n :=
  rfl

/-- Contraction semigroup on `ℓ^2(ℕ, ℂ)` generated by the purely imaginary unbounded diagonal
multiplier `i (n + 1)`. -/
noncomputable def unitaryDiagContractionSemigroup : ContractionSemigroup ℓ^2(ℕ, ℂ) where
  toFun t := (lp.diagonalCLM (p := 2) (unitaryDiagCoeff (t : ℝ))).restrictScalars ℝ
  map_zero' := by
    ext x n
    simp
  map_add' s t := by
    ext x n
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      lp.diagonalCLM_apply, unitaryDiagCoeff_apply, NNReal.coe_add]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  continuousAt_zero' x := by
    let T : ℝ≥0 → ℓ^2(ℕ, ℂ) →L[ℝ] ℓ^2(ℕ, ℂ) := fun t ↦
      (lp.diagonalCLM (p := 2) (unitaryDiagCoeff (t : ℝ))).restrictScalars ℝ
    have hbd : ∀ t : ℝ≥0, ‖T t‖ ≤ 1 := fun t ↦ by
      dsimp only [T]
      rw [ContinuousLinearMap.norm_restrictScalars, lp.norm_diagonalCLM]
      exact lp.norm_le_of_forall_le zero_le_one fun n ↦ (norm_unitaryDiagCoeff_apply _ _).le
    have hT0 : T 0 x = x := by ext n; simp [T]
    have hfin : ∀ (s : Finset ℕ),
        Tendsto (fun t : ℝ≥0 ↦ T t (∑ i ∈ s, lp.single 2 i (x i)))
          (𝓝 0) (𝓝 (∑ i ∈ s, lp.single 2 i (x i))) := fun s ↦ by
      simp_rw [map_sum]
      refine tendsto_finsetSum s fun i _ ↦ ?_
      have hsingle : ∀ t : ℝ≥0, T t (lp.single 2 i (x i)) =
          lp.single 2 i (Complex.exp (((t : ℝ) * ((i : ℝ) + 1) : ℝ) * Complex.I) * x i) :=
        fun t ↦ by
          ext j
          by_cases hj : j = i
          · subst hj; simp [T]
          · simp [T, lp.single_apply, hj]
      simp_rw [hsingle]
      have hf : Continuous (fun t : ℝ≥0 ↦
          Complex.exp (((t : ℝ) * ((i : ℝ) + 1) : ℝ) * Complex.I) * x i) := by fun_prop
      have hsc : Tendsto (fun t : ℝ≥0 ↦
          Complex.exp (((t : ℝ) * ((i : ℝ) + 1) : ℝ) * Complex.I) * x i) (𝓝 0) (𝓝 (x i)) := by
        simpa using (hf.continuousAt (x := (0 : ℝ≥0))).tendsto
      rw [tendsto_iff_norm_sub_tendsto_zero] at hsc ⊢
      refine hsc.congr fun t ↦ ?_
      rw [← lp.single_sub, lp.norm_single (by norm_num)]
    rw [ContinuousAt, hT0, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨s, hs⟩ := (Metric.tendsto_nhds.mp (lp.hasSum_single (by norm_num) x)
      (ε / 3) (by positivity)).exists
    set y : ℓ^2(ℕ, ℂ) := ∑ i ∈ s, lp.single 2 i (x i)
    rw [dist_eq_norm] at hs
    filter_upwards [Metric.tendsto_nhds.mp (hfin s) (ε / 3) (by positivity)] with t ht
    rw [dist_eq_norm] at ht ⊢
    have h1 : ‖T t (x - y)‖ ≤ ‖x - y‖ := by
      calc ‖T t (x - y)‖ ≤ ‖T t‖ * ‖x - y‖ := (T t).le_opNorm _
        _ ≤ 1 * ‖x - y‖ := mul_le_mul_of_nonneg_right (hbd t) (norm_nonneg _)
        _ = ‖x - y‖ := one_mul _
    have hxy : ‖x - y‖ < ε / 3 := by rwa [norm_sub_rev]
    have hdecomp : T t x - x = T t (x - y) + (T t y - y) + (y - x) := by
      rw [map_sub]; abel
    rw [hdecomp]
    calc ‖T t (x - y) + (T t y - y) + (y - x)‖
        ≤ ‖T t (x - y) + (T t y - y)‖ + ‖y - x‖ := norm_add_le _ _
      _ ≤ ‖T t (x - y)‖ + ‖T t y - y‖ + ‖y - x‖ := by
          linarith [norm_add_le (T t (x - y)) (T t y - y)]
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  contracting t := by
    rw [ContinuousLinearMap.norm_restrictScalars, lp.norm_diagonalCLM]
    exact lp.norm_le_of_forall_le zero_le_one fun n ↦ (norm_unitaryDiagCoeff_apply _ _).le

/-- Coordinatewise action of `lp.unitaryDiagContractionSemigroup`. -/
@[simp]
theorem unitaryDiagContractionSemigroup_apply (t : ℝ≥0) (x : ℓ^2(ℕ, ℂ)) (n : ℕ) :
    unitaryDiagContractionSemigroup t x n =
      Complex.exp (((t : ℝ) * ((n : ℝ) + 1) : ℝ) * Complex.I) * x n := by
  change ((lp.diagonalCLM (p := 2) (unitaryDiagCoeff (t : ℝ))).restrictScalars ℝ x) n = _
  simp

/-- Hypothesis-sharpness witness on `ℓ^2(ℕ, ℂ)`: the unitary diagonal `C₀`-semigroup
`lp.unitaryDiagContractionSemigroup` is **not** immediately differentiable (hence not Gevrey of any
order `δ`), because the harmonic sequence `x_n = 1 / (n + 1)` belongs to `ℓ^2(ℕ, ℂ)` while its
formal time derivative `i` does not belong to `ℓ^2(ℕ, ℂ)`. -/
theorem not_unitaryDiagSemigroup_isImmediatelyDifferentiable :
    ¬ unitaryDiagContractionSemigroup.toStronglyContinuousSemigroup.IsImmediatelyDifferentiable :=
  by
  intro hdiff
  let S := unitaryDiagContractionSemigroup.toStronglyContinuousSemigroup
  have hmem_l2 : Memℓp (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ : ℂ)) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have hsum : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.2 one_lt_two)
    refine hsum.congr fun n ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hnorm : ‖((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)‖ ^ (2 : ℝ) = (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), Real.rpow_two,
        inv_pow]
      push_cast; rfl
    simpa [ENNReal.toReal_ofNat] using hnorm.symm
  let x : ℓ^2(ℕ, ℂ) := ⟨fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ : ℂ), hmem_l2⟩
  have hd : DifferentiableAt ℝ (fun t : ℝ ↦ S.realOperator t x) 1 :=
    hdiff 1 zero_lt_one x
  set y : ℓ^2(ℕ, ℂ) := deriv (fun t : ℝ ↦ S.realOperator t x) 1
  have hcoord : ∀ n : ℕ,
      y n = Complex.I * Complex.exp (((1 * ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) := by
    intro n
    have hev : HasDerivAt (fun t : ℝ ↦ evalRealLp2CLM n (S.realOperator t x))
        (evalRealLp2CLM n y) 1 :=
      (evalRealLp2CLM n).hasFDerivAt.comp_hasDerivAt 1 hd.hasDerivAt
    have heq_pos : (fun t : ℝ ↦ evalRealLp2CLM n (S.realOperator t x)) =ᶠ[𝓝 1]
        fun t : ℝ ↦ Complex.exp (((t * ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) *
          (((n : ℝ) + 1)⁻¹ : ℂ) := by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with t (ht : 0 < t)
      rw [evalRealLp2CLM_apply]
      change (S.realOperator t x) n = _
      rw [S.realOperator_def, ContractionSemigroup.toStronglyContinuousSemigroup_apply,
        unitaryDiagContractionSemigroup_apply, Real.coe_toNNReal t ht.le]
      rfl
    have hsc_deriv : HasDerivAt
        (fun t : ℝ ↦ Complex.exp (((t * ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) *
          (((n : ℝ) + 1)⁻¹ : ℂ))
        (Complex.I * Complex.exp (((1 * ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)) 1 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ t * ((n : ℝ) + 1)) ((n : ℝ) + 1) 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).mul_const ((n : ℝ) + 1)
      have hc : HasDerivAt (fun t : ℝ ↦ ((t * ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)
          ((((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I) 1 := by
        simpa only [smul_eq_mul, mul_comm Complex.I] using hlin.ofReal_comp.smul_const Complex.I
      have hexp := hc.cexp.mul_const (((n : ℝ) + 1)⁻¹ : ℂ)
      refine hexp.congr_deriv ?_
      have hne : ((n : ℂ) + 1) ≠ 0 := by
        exact_mod_cast (by positivity : (n : ℝ) + 1 ≠ 0)
      push_cast
      field_simp [hne]
    rw [← evalRealLp2CLM_apply]
    exact (hev.congr_of_eventuallyEq heq_pos.symm).unique hsc_deriv
  have hy_norm : ∀ n : ℕ, ‖y n‖ = 1 := fun n ↦ by
    rw [hcoord n, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I]
  have hy_sum : Summable (fun n : ℕ ↦ ‖y n‖ ^ (2 : ℝ)) :=
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp y)
  simp only [hy_norm, Real.one_rpow] at hy_sum
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := 1)) hy_sum.tendsto_atTop_zero)

/-- The unitary diagonal `C₀`-semigroup on `ℓ^2(ℕ, ℂ)` is not of Gevrey class `δ` for any `δ`. -/
theorem not_unitaryDiagSemigroup_isGevrey (δ : ℝ) :
    ¬ unitaryDiagContractionSemigroup.toStronglyContinuousSemigroup.IsGevrey δ :=
  fun h ↦ not_unitaryDiagSemigroup_isImmediatelyDifferentiable h.isImmediatelyDifferentiable

end LpDiagonalWitnesses

end lp

end
