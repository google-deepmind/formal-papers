/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
public import PaperLib.Analysis.EllipticGamma.OddTheta
public import PaperLib.NumberTheory.ModularForms.WeierstrassZeta
public import PaperLib.Algebra.QuantumGroup.EllipticDynamicalRMatrix.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification

/-!
# Entire Solutions of Hirota's Three-Term Theta Functional Equation

This module defines `Complex.IsHirotaEntire` for nonzero entire functions $f : \mathbb{C} \to
\mathbb{C}$ satisfying the three-term Hirota--Riemann identity
$$
f(z + \alpha) f(z - \alpha) f(\beta + \gamma) f(\beta - \gamma)
  + f(z + \beta) f(z - \beta) f(\gamma + \alpha) f(\gamma - \alpha)
  + f(z + \gamma) f(z - \gamma) f(\alpha + \beta) f(\alpha - \beta) = 0,
$$
derives oddness, simple zero at the origin ($f(0) = 0$ and $f'(0) \neq 0$), and countability of
the zero set, bridges `UpperHalfPlane.jacobiOddTheta` with `EllipticGamma.oddTheta 1`, and proves
the complete Weierstrass classification theorem (`Complex.IsHirotaEntire.classification`): every
solution is of the form $C e^{c z^2} \theta(b z)$ where $\theta$ is either
`EllipticGamma.oddTheta 1 τ` for some $\tau \in \mathbb{H}$, `Complex.sin`, or `id`.

## Main declarations

* `Complex.IsHirotaEntire`, `Complex.isHirotaEntire_def`, `Complex.isHirotaEntire_iff`:
  predicate for nonzero entire functions satisfying Hirota's three-term addition identity, with
  `IsHirotaEntire.of_isOddRiemannTheta` and gauge invariance
  `IsHirotaEntire.const_mul_exp_sq_comp_mul`.
* `Complex.IsHirotaEntire.map_zero`, `Complex.IsHirotaEntire.map_neg`,
  `Complex.IsHirotaEntire.isOddRiemannTheta`, `Complex.IsHirotaEntire.deriv_zero_ne_zero`,
  `Complex.IsHirotaEntire.countable_zeroSet`: core deductions from `IsHirotaEntire`.
* `UpperHalfPlane.exists_const_mul_jacobiOddTheta_eq_oddTheta`: proportionality between
  `UpperHalfPlane.jacobiOddTheta` and `EllipticGamma.oddTheta 1` on $\mathbb{C}$.
* `Complex.IsHirotaEntire.classification`: complete classification of `IsHirotaEntire` solutions
  into elliptic (`EllipticGamma.oddTheta 1 τ`), trigonometric (`Complex.sin`), and rational
  (`id`) families up to $C e^{c z^2}$ and argument dilation.
* `Complex.isHirotaEntire_oddTheta`, `Complex.isHirotaEntire_jacobiOddTheta`,
  `Complex.isHirotaEntire_sin`, `Complex.isHirotaEntire_id`, `Complex.not_isHirotaEntire_one`,
  `Complex.not_isHirotaEntire_cube`: positive and negative witnesses.

## References

* Masatoshi Noumi, Ayako Sano, *An infinite family of higher-order difference operators that
  commute with Ruijsenaars operators of type A*, arXiv:2012.03135 (2021) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped PeriodPair Real UpperHalfPlane

namespace Complex

/-! ### 1. Definition and Basic Deductions -/

section Basic

/-- A nonzero entire function $f : \mathbb{C} \to \mathbb{C}$ satisfying Hirota's three-term
addition functional equation. -/
def IsHirotaEntire (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ (∃ z₀ : ℂ, f z₀ ≠ 0) ∧
    ∀ z α β γ : ℂ,
      f (z + α) * f (z - α) * (f (β + γ) * f (β - γ)) +
        f (z + β) * f (z - β) * (f (γ + α) * f (γ - α)) +
        f (z + γ) * f (z - γ) * (f (α + β) * f (α - β)) = 0

/-- Definitional equality for `Complex.IsHirotaEntire`. -/
theorem isHirotaEntire_def (f : ℂ → ℂ) :
    IsHirotaEntire f =
      (Differentiable ℂ f ∧ (∃ z₀ : ℂ, f z₀ ≠ 0) ∧
        ∀ z α β γ : ℂ,
          f (z + α) * f (z - α) * (f (β + γ) * f (β - γ)) +
            f (z + β) * f (z - β) * (f (γ + α) * f (γ - α)) +
            f (z + γ) * f (z - γ) * (f (α + β) * f (α - β)) = 0) :=
  rfl

/-- Characterization of `Complex.IsHirotaEntire`. -/
@[simp, grind =]
theorem isHirotaEntire_iff (f : ℂ → ℂ) :
    IsHirotaEntire f ↔
      Differentiable ℂ f ∧ (∃ z₀ : ℂ, f z₀ ≠ 0) ∧
        ∀ z α β γ : ℂ,
          f (z + α) * f (z - α) * (f (β + γ) * f (β - γ)) +
            f (z + β) * f (z - β) * (f (γ + α) * f (γ - α)) +
            f (z + γ) * f (z - γ) * (f (α + β) * f (α - β)) = 0 :=
  Iff.rfl

/-- An `IsHirotaEntire` function is complex differentiable on $\mathbb{C}$. -/
theorem IsHirotaEntire.differentiable {f : ℂ → ℂ} (hf : IsHirotaEntire f) : Differentiable ℂ f :=
  hf.1

/-- An `IsHirotaEntire` function is not identically zero. -/
theorem IsHirotaEntire.exists_ne_zero {f : ℂ → ℂ} (hf : IsHirotaEntire f) : ∃ z₀ : ℂ, f z₀ ≠ 0 :=
  hf.2.1

/-- The three-term Hirota addition identity for an `IsHirotaEntire` function. -/
theorem IsHirotaEntire.hirota {f : ℂ → ℂ} (hf : IsHirotaEntire f) (z α β γ : ℂ) :
    f (z + α) * f (z - α) * (f (β + γ) * f (β - γ)) +
      f (z + β) * f (z - β) * (f (γ + α) * f (γ - α)) +
      f (z + γ) * f (z - γ) * (f (α + β) * f (α - β)) = 0 := hf.2.2 z α β γ

/-- Any nonzero entire `EllipticDynamicalRMatrix.IsOddRiemannTheta` function satisfies
`IsHirotaEntire`. -/
theorem IsHirotaEntire.of_isOddRiemannTheta {f : ℂ → ℂ}
    (hθ : EllipticDynamicalRMatrix.IsOddRiemannTheta f) (hf : Differentiable ℂ f)
    (hne : ∃ z₀ : ℂ, f z₀ ≠ 0) : IsHirotaEntire f := by
  refine ⟨hf, hne, fun z α β γ ↦ ?_⟩
  have hr := hθ.riemann z α β γ
  rw [add_comm γ α, show γ - α = -(α - γ) by ring, hθ.neg]; linear_combination hr

/-- Gauge invariance of `IsHirotaEntire` under $z \mapsto C e^{c z^2} f(b z)$ for $C \neq 0$
and $b \neq 0$. -/
theorem IsHirotaEntire.const_mul_exp_sq_comp_mul {f : ℂ → ℂ} (hf : IsHirotaEntire f)
    {C : ℂ} (hC : C ≠ 0) (c : ℂ) {b : ℂ} (hb : b ≠ 0) :
    IsHirotaEntire (fun z ↦ C * exp (c * z ^ 2) * f (b * z)) := by
  refine ⟨?_, ?_, fun z α β γ ↦ ?_⟩
  · exact (((differentiable_id.pow 2).const_mul c).cexp.const_mul C).mul
      (hf.differentiable.comp (differentiable_id.const_mul b))
  · obtain ⟨z₀, hz₀⟩ := hf.exists_ne_zero
    refine ⟨z₀ / b, ?_⟩
    dsimp only; rw [mul_div_cancel₀ _ hb]
    exact mul_ne_zero (mul_ne_zero hC (exp_ne_zero _)) hz₀
  · have hterm (u v w t : ℂ) :
        (C * exp (c * (u + v) ^ 2) * f (b * (u + v))) *
          (C * exp (c * (u - v) ^ 2) * f (b * (u - v))) *
          ((C * exp (c * (w + t) ^ 2) * f (b * (w + t))) *
            (C * exp (c * (w - t) ^ 2) * f (b * (w - t)))) =
          C ^ 4 * exp (2 * c * (u ^ 2 + v ^ 2 + w ^ 2 + t ^ 2)) *
            (f (b * u + b * v) * f (b * u - b * v) *
              (f (b * w + b * t) * f (b * w - b * t))) := by
      have hexp :
          exp (c * (u + v) ^ 2) * exp (c * (u - v) ^ 2) *
            (exp (c * (w + t) ^ 2) * exp (c * (w - t) ^ 2)) =
            exp (2 * c * (u ^ 2 + v ^ 2 + w ^ 2 + t ^ 2)) := by
        rw [← exp_add, ← exp_add, ← exp_add]; congr 1; ring
      rw [mul_add b u v, mul_sub b u v, mul_add b w t, mul_sub b w t]
      linear_combination
        C ^ 4 * (f (b * u + b * v) * f (b * u - b * v) *
          (f (b * w + b * t) * f (b * w - b * t))) * hexp
    rw [hterm z α β γ, hterm z β γ α, hterm z γ α β,
      show z ^ 2 + β ^ 2 + γ ^ 2 + α ^ 2 = z ^ 2 + α ^ 2 + β ^ 2 + γ ^ 2 by ring,
      show z ^ 2 + γ ^ 2 + α ^ 2 + β ^ 2 = z ^ 2 + α ^ 2 + β ^ 2 + γ ^ 2 by ring]
    linear_combination C ^ 4 * exp (2 * c * (z ^ 2 + α ^ 2 + β ^ 2 + γ ^ 2)) *
      hf.hirota (b * z) (b * α) (b * β) (b * γ)

/-- Any `IsHirotaEntire` function vanishes at the origin: $f(0) = 0$. -/
theorem IsHirotaEntire.map_zero {f : ℂ → ℂ} (hf : IsHirotaEntire f) : f 0 = 0 := by
  obtain ⟨z₀, hz₀⟩ := hf.exists_ne_zero
  have h := hf.hirota z₀ 0 0 0
  simp only [add_zero, sub_zero] at h
  have h3 : (3 : ℂ) * f z₀ ^ 2 * f 0 ^ 2 = 0 := by linear_combination h
  have h3z : (3 : ℂ) * f z₀ ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hz₀)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h3).resolve_left h3z)

/-- Any `IsHirotaEntire` function is odd: $f(-w) = -f(w)$. -/
theorem IsHirotaEntire.map_neg {f : ℂ → ℂ} (hf : IsHirotaEntire f) (w : ℂ) : f (-w) = -f w := by
  have hrel : ∀ z : ℂ, f z ^ 2 * f (2 * z - w) * (f w + f (-w)) = 0 := fun z ↦ by
    have h := hf.hirota z (z - w) z 0
    rw [show z + (z - w) = 2 * z - w by ring, show z - (z - w) = w by ring, sub_self,
      show z - w + z = 2 * z - w by ring, show z - w - z = -w by ring,
      add_zero, sub_zero, hf.map_zero] at h
    linear_combination h
  by_contra hne
  have hprod : ∀ z ∈ (Set.univ : Set ℂ), (f z ^ 2) * f (2 * z - w) = 0 := fun z _ ↦
    (mul_eq_zero.mp (hrel z)).resolve_right (fun heq ↦ hne (eq_neg_of_add_eq_zero_right heq))
  have han1 : AnalyticOnNhd ℂ (fun z : ℂ ↦ f z ^ 2) Set.univ := fun z _ ↦
    (hf.differentiable.analyticAt z).pow 2
  have han2 : AnalyticOnNhd ℂ (fun z : ℂ ↦ f (2 * z - w)) Set.univ := fun z _ ↦
    (hf.differentiable.comp ((differentiable_id.const_mul 2).sub_const w)).analyticAt z
  obtain ⟨z₀, hz₀⟩ := hf.exists_ne_zero
  rcases han1.eq_zero_or_eq_zero_of_mul_eq_zero han2 hprod isPreconnected_univ with h1 | h2
  · exact hz₀ (sq_eq_zero_iff.mp (h1 z₀ (Set.mem_univ z₀)))
  · have hval := h2 ((z₀ + w) / 2) (Set.mem_univ _)
    rw [show 2 * ((z₀ + w) / 2) - w = z₀ by ring] at hval
    exact hz₀ hval

/-- Any `IsHirotaEntire` function satisfies `EllipticDynamicalRMatrix.IsOddRiemannTheta`. -/
theorem IsHirotaEntire.isOddRiemannTheta {f : ℂ → ℂ} (hf : IsHirotaEntire f) :
    EllipticDynamicalRMatrix.IsOddRiemannTheta f where
  neg := hf.map_neg
  zero := hf.map_zero
  riemann u v w z := by
    have h := hf.hirota u v w z
    rw [add_comm z v, show z - v = -(v - z) by ring, hf.map_neg] at h
    linear_combination h

/-- The origin is a simple zero of any `IsHirotaEntire` function: $f'(0) \neq 0$. -/
theorem IsHirotaEntire.deriv_zero_ne_zero {f : ℂ → ℂ} (hf : IsHirotaEntire f) :
    deriv f 0 ≠ 0 := by
  have hf_an : ∀ z : ℂ, AnalyticAt ℂ f z := fun z ↦ hf.differentiable.analyticAt z
  have htop : analyticOrderAt f 0 ≠ ⊤ := fun h ↦ by
    obtain ⟨z₀, hz₀⟩ := hf.exists_ne_zero
    exact hz₀ (congrFun ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 0 hf_an).mp h) z₀)
  set k := analyticOrderNatAt f 0
  have hk0 : analyticOrderAt f 0 ≠ 0 := (hf_an 0).analyticOrderAt_ne_zero.mpr hf.map_zero
  obtain ⟨φ, hφ_an, hφ0, hφ_eq⟩ := (hf_an 0).analyticOrderAt_ne_top.mp htop
  have hφ_eq' : f =ᶠ[𝓝 0] fun z : ℂ ↦ z ^ k * φ z :=
    hφ_eq.mono fun z hz ↦ by simpa only [sub_zero, smul_eq_mul] using hz
  have htend (m : ℂ) : Tendsto (fun ε : ℂ ↦ m * ε) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℂ ↦ m * ε) := continuous_const.mul continuous_id
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hm (m : ℂ) : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), f (m * ε) = (m * ε) ^ k * φ (m * ε) :=
    (htend m).eventually hφ_eq'
  have hrel (ε : ℂ) :
      f (5 * ε) * f ε * f ε ^ 2 + f (3 * ε) ^ 3 * f ε - f (4 * ε) * f (2 * ε) ^ 3 = 0 := by
    have hw := hf.isOddRiemannTheta.weierstrass_sq f (3 * ε) (2 * ε) ε
    rw [show 3 * ε + 2 * ε = 5 * ε by ring, show 3 * ε - 2 * ε = ε by ring,
      show 3 * ε + ε = 4 * ε by ring, show 3 * ε - ε = 2 * ε by ring,
      show 2 * ε + ε = 3 * ε by ring, show 2 * ε - ε = ε by ring] at hw
    linear_combination hw
  have hc (m : ℂ) : Tendsto (fun ε : ℂ ↦ φ (m * ε)) (𝓝[≠] 0) (𝓝 (φ 0)) :=
    hφ_an.continuousAt.tendsto.comp (htend m)
  have hlim_val :
      Tendsto (fun ε : ℂ ↦
        (5 : ℂ) ^ k * φ (5 * ε) * φ ε ^ 3 + (27 : ℂ) ^ k * φ (3 * ε) ^ 3 * φ ε -
          (32 : ℂ) ^ k * φ (4 * ε) * φ (2 * ε) ^ 3)
        (𝓝[≠] 0) (𝓝 (((5 : ℂ) ^ k + (27 : ℂ) ^ k - (32 : ℂ) ^ k) * φ 0 ^ 4)) := by
    have hc1 : Tendsto φ (𝓝[≠] 0) (𝓝 (φ 0)) := by simpa using hc 1
    have hlim_eq :
        (5 : ℂ) ^ k * φ 0 * φ 0 ^ 3 + (27 : ℂ) ^ k * φ 0 ^ 3 * φ 0 -
          (32 : ℂ) ^ k * φ 0 * φ 0 ^ 3 =
          ((5 : ℂ) ^ k + (27 : ℂ) ^ k - (32 : ℂ) ^ k) * φ 0 ^ 4 := by ring
    rw [← hlim_eq]
    exact (((tendsto_const_nhds (x := (5 : ℂ) ^ k)).mul (hc 5)).mul (hc1.pow 3)).add
      (((tendsto_const_nhds (x := (27 : ℂ) ^ k)).mul ((hc 3).pow 3)).mul hc1) |>.sub
      (((tendsto_const_nhds (x := (32 : ℂ) ^ k)).mul (hc 4)).mul ((hc 2).pow 3))
  have hev : (fun ε : ℂ ↦
      (f (5 * ε) * f ε * f ε ^ 2 + f (3 * ε) ^ 3 * f ε - f (4 * ε) * f (2 * ε) ^ 3) /
        ε ^ (4 * k)) =ᶠ[𝓝[≠] 0]
      (fun ε : ℂ ↦
        (5 : ℂ) ^ k * φ (5 * ε) * φ ε ^ 3 + (27 : ℂ) ^ k * φ (3 * ε) ^ 3 * φ ε -
          (32 : ℂ) ^ k * φ (4 * ε) * φ (2 * ε) ^ 3) := by
    filter_upwards [hm 5, hm 4, hm 3, hm 2, hm 1, self_mem_nhdsWithin] with
      ε h5 h4 h3 h2 h1 (hε : ε ≠ 0)
    rw [one_mul] at h1; rw [h5, h4, h3, h2, h1]
    have hp27 : ((3 : ℂ) ^ k) ^ 3 = (27 : ℂ) ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hp32 : (4 : ℂ) ^ k * ((2 : ℂ) ^ k) ^ 3 = (32 : ℂ) ^ k := by
      rw [← pow_mul, mul_comm k 3, pow_mul, ← mul_pow]; norm_num
    have hexp :
        (5 * ε) ^ k * φ (5 * ε) * (ε ^ k * φ ε) * (ε ^ k * φ ε) ^ 2 +
          ((3 * ε) ^ k * φ (3 * ε)) ^ 3 * (ε ^ k * φ ε) -
          (4 * ε) ^ k * φ (4 * ε) * ((2 * ε) ^ k * φ (2 * ε)) ^ 3 =
          ((5 : ℂ) ^ k * φ (5 * ε) * φ ε ^ 3 + (27 : ℂ) ^ k * φ (3 * ε) ^ 3 * φ ε -
            (32 : ℂ) ^ k * φ (4 * ε) * φ (2 * ε) ^ 3) * (ε ^ k) ^ 4 := by
      simp only [mul_pow]
      linear_combination (φ (3 * ε) ^ 3 * φ ε * (ε ^ k) ^ 4) * hp27 -
        (φ (4 * ε) * φ (2 * ε) ^ 3 * (ε ^ k) ^ 4) * hp32
    rw [hexp, show (ε ^ k) ^ 4 = ε ^ (4 * k) by rw [← pow_mul, mul_comm],
      mul_div_cancel_right₀ _ (pow_ne_zero _ hε)]
  have hpow_eq : ((5 : ℂ) ^ k + (27 : ℂ) ^ k - (32 : ℂ) ^ k) * φ 0 ^ 4 = 0 :=
    tendsto_nhds_unique (hlim_val.congr' hev.symm)
      (by simp_rw [hrel, zero_div]; exact tendsto_const_nhds)
  have hnat : 5 ^ k + 27 ^ k = 32 ^ k := by
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hpow_eq).resolve_right (pow_ne_zero 4 hφ0))
  have hk_ne0 : k ≠ 0 := fun hk0' ↦ by
    have hcast : (k : ℕ∞) = analyticOrderAt f 0 := Nat.cast_analyticOrderNatAt htop
    rw [hk0', Nat.cast_zero] at hcast; exact hk0 hcast.symm
  have hk1 : k = 1 := by
    by_contra hk_ne
    have h5 := Nat.pow_lt_pow_left (a := 5) (b := 32) (n := k - 1) (by norm_num) (by omega)
    have h27 := Nat.pow_lt_pow_left (a := 27) (b := 32) (n := k - 1) (by norm_num) (by omega)
    have hp (a : ℕ) : a ^ k = a * a ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    rw [hp 5, hp 27, hp 32] at hnat; omega
  have hord1 : analyticOrderAt f 0 = 1 := by
    have hcast : (k : ℕ∞) = analyticOrderAt f 0 := Nat.cast_analyticOrderNatAt htop
    rw [hk1, Nat.cast_one] at hcast; exact hcast.symm
  simpa using ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hf_an 0)).mp hord1).2

/-- The zero set of any `IsHirotaEntire` function is countable. -/
theorem IsHirotaEntire.countable_zeroSet {f : ℂ → ℂ} (hf : IsHirotaEntire f) :
    {z : ℂ | f z = 0}.Countable := by
  have han : AnalyticOnNhd ℂ f Set.univ := fun z _ ↦ hf.differentiable.analyticAt z
  obtain ⟨z₀, hz₀⟩ := hf.exists_ne_zero
  have hsub : {z : ℂ | f z = 0} = ⋃ n : ℕ, {z ∈ Metric.closedBall (0 : ℂ) n | f z = 0} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun hz ↦ ⟨Nat.ceil ‖z‖, Nat.le_ceil ‖z‖, hz⟩, fun ⟨_, _, hz⟩ ↦ hz⟩
  rw [hsub]
  exact Set.countable_iUnion fun n ↦
    (han.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_univ (Set.mem_univ z₀) hz₀
      (isCompact_closedBall 0 n) (Set.subset_univ _)).countable

end Basic

end Complex

/-! ### 2. Proportionality of `jacobiOddTheta` and `EllipticGamma.oddTheta` -/

namespace UpperHalfPlane

/-- For every $\tau \in \mathbb{H}$, `EllipticGamma.oddTheta 1 τ` is a nonzero constant multiple of
`τ.jacobiOddTheta`. -/
theorem exists_const_mul_jacobiOddTheta_eq_oddTheta (τ : ℍ) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ z : ℂ, C * τ.jacobiOddTheta z = EllipticGamma.oddTheta 1 τ z := by
  classical
  set L := τ.periodPair
  set θ₁ : ℂ → ℂ := τ.jacobiOddTheta
  set θ₂ : ℂ → ℂ := EllipticGamma.oddTheta 1 (τ : ℂ)
  have hθ₁_diff : Differentiable ℂ θ₁ := differentiable_jacobiOddTheta τ
  have hθ₂_diff : Differentiable ℂ θ₂ := EllipticGamma.differentiable_oddTheta one_ne_zero τ.im_pos
  have hb : deriv θ₁ 0 ≠ 0 := deriv_jacobiOddTheta_zero_ne_zero τ
  have ha : deriv θ₂ 0 ≠ 0 := EllipticGamma.deriv_oddTheta_zero_ne_zero one_ne_zero τ.im_pos
  set c : ℂ := deriv θ₂ 0 / deriv θ₁ 0
  have hc : c ≠ 0 := div_ne_zero ha hb
  have hdA : HasDerivAt θ₂ (c * deriv θ₁ 0) 0 := by
    rw [div_mul_cancel₀ _ hb]; exact (hθ₂_diff 0).hasDerivAt
  have hθ₁_zero_iff : ∀ z : ℂ, θ₁ z = 0 ↔ z ∈ L.lattice := jacobiOddTheta_eq_zero_iff τ
  have hθ₂_zero_iff : ∀ z : ℂ, θ₂ z = 0 ↔ z ∈ L.lattice := fun z ↦ by
    rw [show θ₂ z = EllipticGamma.oddTheta 1 (τ : ℂ) z from rfl,
      EllipticGamma.oddTheta_eq_zero_iff one_ne_zero τ.im_pos z, PeriodPair.mem_lattice]
    simp only [L, periodPair_ω₁, periodPair_ω₂, mul_one]
    exact ⟨fun ⟨m, n, h⟩ ↦ ⟨n, m, by linear_combination -h⟩,
      fun ⟨m, n, h⟩ ↦ ⟨n, m, by linear_combination -h⟩⟩
  let H : ℂ → ℂ := fun z ↦ if z ∈ L.lattice then c else θ₂ z / θ₁ z
  have hper₁ : Function.Periodic H 1 := fun z ↦ by
    have h1L : (1 : ℂ) ∈ L.lattice := τ.one_mem_lattice_periodPair
    have hq2 : θ₂ (z + 1) = -θ₂ z := EllipticGamma.oddTheta_add_period one_ne_zero τ.im_pos z
    simp only [H, L.lattice.add_mem_iff_left h1L, show θ₁ (z + 1) = -θ₁ z from
      jacobiOddTheta_add_one τ z, hq2, neg_div_neg_eq]
  have hperτ : Function.Periodic H (τ : ℂ) := fun z ↦ by
    have hτL : (τ : ℂ) ∈ L.lattice := τ.coe_mem_lattice_periodPair
    have hq1 : θ₁ (z + τ) = -Complex.exp (-π * Complex.I * τ - 2 * π * Complex.I * z) * θ₁ z :=
      jacobiOddTheta_add_tau τ z
    have hq2 : θ₂ (z + τ) = -Complex.exp (-π * Complex.I * τ - 2 * π * Complex.I * z) * θ₂ z := by
      have h' := EllipticGamma.oddTheta_add_quasiPeriod one_ne_zero τ.im_pos z
      simp only [one_mul, div_one] at h'
      dsimp only [θ₂]
      rw [h', show -Complex.exp (-π * Complex.I * τ) * Complex.exp (-2 * π * Complex.I * z) =
        -Complex.exp (-π * Complex.I * τ - 2 * π * Complex.I * z) by
          rw [neg_mul, ← Complex.exp_add]; congr 2; ring]
    have hfac : -Complex.exp (-π * Complex.I * τ - 2 * π * Complex.I * z) ≠ 0 :=
      neg_ne_zero.mpr (Complex.exp_ne_zero _)
    simp only [H, L.lattice.add_mem_iff_left hτL, hq1, hq2, mul_div_mul_left _ _ hfac]
  have hperL : ∀ w ∈ L.lattice, Function.Periodic H w := fun w hw ↦ by
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
    simp only [L, periodPair_ω₁, periodPair_ω₂]
    exact hperτ.int_mul_add_int_mul hper₁ m n
  have hH₀ : DifferentiableAt ℂ H 0 :=
    TauCeti.differentiableAt_of_eventuallyEq_div (hθ₂_diff.analyticAt 0) (hθ₁_diff.analyticAt 0)
      (EllipticGamma.oddTheta_zero 1 τ) (jacobiOddTheta_zero τ) hdA (hθ₁_diff 0).hasDerivAt hb
      (by simp only [H, L.lattice.zero_mem, ite_true])
      ((L.eventually_notMem_lattice 0).mono fun x hx ↦ by simp only [H, hx, ite_false])
  have hH : Differentiable ℂ H := L.differentiable_of_periodic hperL hH₀ fun x hx ↦
    ((hθ₂_diff x).div (hθ₁_diff x) (mt (hθ₁_zero_iff x).mp hx)).congr_of_eventuallyEq <| by
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hx] with y hy
      simp [H, show y ∉ L.lattice from hy]
  have hconst (z : ℂ) : H z = c := by
    have := hH.apply_eq_apply_of_bounded (IsZLattice.isCompact_range_of_periodic L.lattice H
      hH.continuous fun w l hl ↦ hperL l hl w).isBounded z 0
    simpa [H, L.lattice.zero_mem] using this
  refine ⟨c, hc, fun z ↦ ?_⟩
  by_cases hz : z ∈ L.lattice
  · rw [(hθ₁_zero_iff z).mpr hz, (hθ₂_zero_iff z).mpr hz, mul_zero]
  · have hHz := hconst z
    simp only [H, hz, ite_false] at hHz
    rw [← hHz, div_mul_cancel₀ _ (mt (hθ₁_zero_iff z).mp hz)]

end UpperHalfPlane

/-! ### 3. Witnesses -/

namespace Complex

section Witnesses

/-- Positive elliptic witness: `EllipticGamma.oddTheta r τ` satisfies `IsHirotaEntire` for all
$r \neq 0$ and $\mathrm{Im}\,\tau > 0$. -/
theorem isHirotaEntire_oddTheta {r τ : ℂ} (hr : r ≠ 0) (hτ : 0 < τ.im) :
    IsHirotaEntire (EllipticGamma.oddTheta r τ) :=
  IsHirotaEntire.of_isOddRiemannTheta
    { neg := EllipticGamma.oddTheta_neg r τ
      zero := EllipticGamma.oddTheta_zero r τ
      riemann := EllipticGamma.oddTheta_riemann_addition hr hτ }
    (EllipticGamma.differentiable_oddTheta hr hτ)
    ⟨r / 2, EllipticGamma.oddTheta_ne_zero_half_period hr hτ⟩

/-- Positive elliptic witness: `τ.jacobiOddTheta` satisfies `IsHirotaEntire` for every
$\tau \in \mathbb{H}$. -/
theorem isHirotaEntire_jacobiOddTheta (τ : ℍ) : IsHirotaEntire τ.jacobiOddTheta := by
  obtain ⟨C, hC, hEq⟩ := UpperHalfPlane.exists_const_mul_jacobiOddTheta_eq_oddTheta τ
  have hfun : τ.jacobiOddTheta =
      fun z ↦ C⁻¹ * exp (0 * z ^ 2) * EllipticGamma.oddTheta 1 τ (1 * z) := by
    ext z; simp only [zero_mul, exp_zero, one_mul]; rw [← hEq z]; field_simp [hC]
  rw [hfun]
  exact (isHirotaEntire_oddTheta one_ne_zero τ.im_pos).const_mul_exp_sq_comp_mul
    (inv_ne_zero hC) 0 one_ne_zero

/-- Positive trigonometric witness: `Complex.sin` satisfies `IsHirotaEntire`. -/
theorem isHirotaEntire_sin : IsHirotaEntire Complex.sin :=
  IsHirotaEntire.of_isOddRiemannTheta EllipticDynamicalRMatrix.isOddRiemannTheta_complex_sin
    Complex.differentiable_sin ⟨(π : ℂ) / 2, by simp⟩

/-- Positive rational witness: `id : ℂ → ℂ` satisfies `IsHirotaEntire`. -/
theorem isHirotaEntire_id : IsHirotaEntire (id : ℂ → ℂ) :=
  IsHirotaEntire.of_isOddRiemannTheta EllipticDynamicalRMatrix.instIsOddRiemannThetaId
    differentiable_id ⟨1, one_ne_zero⟩

/-- Negative witness: the constant function $1$ does not satisfy `IsHirotaEntire`. -/
theorem not_isHirotaEntire_one : ¬ IsHirotaEntire (fun _ : ℂ ↦ 1) := fun h ↦ by
  have h0 : (1 : ℂ) = 0 := h.map_zero
  norm_num at h0

/-- Negative witness: $z \mapsto z^3$ is entire, odd, and vanishes at $0$, but does not satisfy
`IsHirotaEntire`. -/
theorem not_isHirotaEntire_cube : ¬ IsHirotaEntire (fun z : ℂ ↦ z ^ 3) := fun h ↦ by
  have hr := h.hirota 3 2 1 0
  norm_num at hr

end Witnesses

/-! ### 4. Weierstrass ODE and Classification -/

section Classification

private lemma iteratedDeriv_eq_zero_of_even {f : ℂ → ℂ}
    (heven : ∀ᶠ z in 𝓝 (0 : ℂ), f (-z) = f z) {k : ℕ} (hk : Odd k) :
    iteratedDeriv k f 0 = 0 := by
  have h1 := Filter.EventuallyEq.iteratedDeriv_eq k heven
  rw [iteratedDeriv_comp_neg k f 0, neg_zero, hk.neg_one_pow, neg_smul, one_smul] at h1
  exact CharZero.eq_neg_self_iff.mp h1.symm

private lemma deriv_even_of_odd {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hodd : ∀ z, f (-z) = -f z) (z : ℂ) : deriv f (-z) = deriv f z := by
  have hd1 : HasDerivAt (fun w ↦ f (-w)) (-deriv f (-z)) z := by
    simpa only [Function.comp_def, mul_neg, mul_one] using
      (hf (-z)).hasDerivAt.comp z (hasDerivAt_neg z)
  have hd2 : HasDerivAt (fun w ↦ f (-w)) (-deriv f z) z :=
    (hf z).hasDerivAt.neg.congr_of_eventuallyEq (Eventually.of_forall hodd)
  exact neg_inj.mp (hd1.unique hd2)

private lemma deriv_odd_of_even {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (heven : ∀ z, f (-z) = f z) (z : ℂ) : deriv f (-z) = -deriv f z := by
  have hd1 : HasDerivAt (fun w ↦ f (-w)) (-deriv f (-z)) z := by
    simpa only [Function.comp_def, mul_neg, mul_one] using
      (hf (-z)).hasDerivAt.comp z (hasDerivAt_neg z)
  have hd2 : HasDerivAt (fun w ↦ f (-w)) (deriv f z) z :=
    (hf z).hasDerivAt.congr_of_eventuallyEq (Eventually.of_forall heven)
  linear_combination -hd1.unique hd2

private lemma iteratedDeriv_two_mul_zero {a b : ℂ → ℂ} (ha : AnalyticAt ℂ a 0)
    (hb : AnalyticAt ℂ b 0) :
    iteratedDeriv 2 (a * b) 0 =
      iteratedDeriv 2 a 0 * b 0 + 2 * iteratedDeriv 1 a 0 * iteratedDeriv 1 b 0 +
        a 0 * iteratedDeriv 2 b 0 := by
  rw [iteratedDeriv_mul ha.contDiffAt hb.contDiffAt, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one,
    Nat.cast_ofNat, iteratedDeriv_zero, zero_add]
  rw [show (2 - 0 : ℕ) = 2 by rfl, show (2 - 1 : ℕ) = 1 by rfl, show (2 - 2 : ℕ) = 0 by rfl,
    iteratedDeriv_zero]
  ring

private lemma iteratedDeriv_two_inv_sq_zero {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0)
    (hu0 : u 0 = 1) (hu_even : ∀ z, u (-z) = u z) :
    iteratedDeriv 2 (fun z ↦ (u z ^ 2)⁻¹) 0 = -2 * iteratedDeriv 2 u 0 := by
  let w : ℂ → ℂ := fun z ↦ (u z ^ 2)⁻¹
  have hw_an : AnalyticAt ℂ w 0 := (hu.pow 2).inv (by simp [hu0])
  have hu1 : iteratedDeriv 1 u 0 = 0 :=
    iteratedDeriv_eq_zero_of_even (Eventually.of_forall hu_even) (by decide : Odd 1)
  have hw1 : iteratedDeriv 1 w 0 = 0 :=
    iteratedDeriv_eq_zero_of_even (Eventually.of_forall fun z ↦ by simp [w, hu_even])
      (by decide : Odd 1)
  have hprod : (w * (u * u)) =ᶠ[𝓝 0] fun _ ↦ (1 : ℂ) := by
    filter_upwards [hu.continuousAt.eventually_ne (y := (0 : ℂ)) (by simp [hu0])] with z hz
    simp only [Pi.mul_apply, w, ← sq]; exact inv_mul_cancel₀ (pow_ne_zero 2 hz)
  have h0 : iteratedDeriv 2 (w * (u * u)) 0 = 0 := by
    rw [Filter.EventuallyEq.iteratedDeriv_eq 2 hprod, iteratedDeriv_const]; norm_num
  rw [iteratedDeriv_two_mul_zero hw_an (hu.mul hu), iteratedDeriv_two_mul_zero hu hu] at h0
  simp only [Pi.mul_apply, w, hu0, hu1, hw1, one_pow, inv_one] at h0
  linear_combination h0

private lemma taylor_even_laurent_limits {P y : ℂ → ℂ} (hy : AnalyticAt ℂ y 0)
    (heven : ∀ᶠ z in 𝓝 (0 : ℂ), y (-z) = y z) (hy0 : y 0 = 1) (hy2 : iteratedDeriv 2 y 0 = 0)
    (hPy : ∀ᶠ z in 𝓝[≠] (0 : ℂ), P z = y z / z ^ 2) :
    let c₂ : ℂ := iteratedDeriv 4 y 0 / 24
    let c₄ : ℂ := iteratedDeriv 6 y 0 / 720
    Tendsto (fun z ↦ deriv (deriv P) z - 6 * P z ^ 2) (𝓝[≠] 0) (𝓝 (-10 * c₂)) ∧
      Tendsto (fun z ↦ deriv P z ^ 2 - 4 * P z ^ 3 + 20 * c₂ * P z) (𝓝[≠] 0) (𝓝 (-28 * c₄)) := by
  intro c₂ c₄
  have hd1 : iteratedDeriv 1 y 0 = 0 := iteratedDeriv_eq_zero_of_even heven (by decide : Odd 1)
  have hd3 : iteratedDeriv 3 y 0 = 0 := iteratedDeriv_eq_zero_of_even heven (by decide : Odd 3)
  have hd5 : iteratedDeriv 5 y 0 = 0 := iteratedDeriv_eq_zero_of_even heven (by decide : Odd 5)
  have hd7 : iteratedDeriv 7 y 0 = 0 := iteratedDeriv_eq_zero_of_even heven (by decide : Odd 7)
  have hd4 : iteratedDeriv 4 y 0 = 24 * c₂ := by simp only [c₂]; ring
  have hd6 : iteratedDeriv 6 y 0 = 720 * c₄ := by simp only [c₄]; ring
  obtain ⟨E₀, hE₀, hy_exp⟩ := hy.exists_eventuallyEq_sum_add_pow_mul 8
  obtain ⟨E₁, hE₁, hy1_exp⟩ := hy.deriv.exists_eventuallyEq_sum_add_pow_mul 7
  obtain ⟨E₂, hE₂, hy2_exp⟩ := hy.deriv.deriv.exists_eventuallyEq_sum_add_pow_mul 6
  have hy_form : ∀ᶠ z in 𝓝 (0 : ℂ), y z = 1 + c₂ * z ^ 4 + c₄ * z ^ 6 + z ^ 8 * E₀ z := by
    filter_upwards [hy_exp] with z hz
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDeriv_zero, hy0, hd1, hy2, hd3, hd4, hd5, hd6, hd7, smul_eq_mul] at hz
    norm_num [Nat.factorial] at hz; rw [hz]; ring
  have hy1_form : ∀ᶠ z in 𝓝 (0 : ℂ),
      deriv y z = 4 * c₂ * z ^ 3 + 6 * c₄ * z ^ 5 + z ^ 7 * E₁ z := by
    filter_upwards [hy1_exp] with z hz
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      ← iteratedDeriv_succ', Nat.reduceAdd, hd1, hy2, hd3, hd4, hd5, hd6, hd7, smul_eq_mul] at hz
    norm_num [Nat.factorial] at hz; rw [hz]; ring
  have hy2_form : ∀ᶠ z in 𝓝 (0 : ℂ),
      deriv (deriv y) z = 12 * c₂ * z ^ 2 + 30 * c₄ * z ^ 4 + z ^ 6 * E₂ z := by
    filter_upwards [hy2_exp] with z hz
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      ← iteratedDeriv_succ', Nat.reduceAdd, hy2, hd3, hd4, hd5, hd6, hd7, smul_eq_mul] at hz
    norm_num [Nat.factorial] at hz; rw [hz]; ring
  obtain ⟨U, hU_prop, hU_open, h0U⟩ := eventually_nhds_iff.mp
    ((hy.eventually_analyticAt.and (eventually_nhdsWithin_iff.mp hPy)).and
      (hy_form.and (hy1_form.and hy2_form)))
  have hderiv1 : ∀ z ∈ U, z ≠ 0 → deriv P z = (deriv y z * z - 2 * y z) / z ^ 3 :=
    fun z hz hnz ↦ by
      have hev : P =ᶠ[𝓝 z] fun w ↦ y w / w ^ 2 := by
        filter_upwards [hU_open.mem_nhds hz, isOpen_compl_singleton.mem_nhds hnz] with w hw hwnz
        exact (hU_prop w hw).1.2 hwnz
      have hq : HasDerivAt (fun w : ℂ ↦ y w / w ^ 2) ((deriv y z * z - 2 * y z) / z ^ 3) z := by
        convert (hU_prop z hz).1.1.differentiableAt.hasDerivAt.fun_div
          ((hasDerivAt_id' z).fun_pow 2) (pow_ne_zero 2 hnz) using 1
        field_simp [hnz]; ring
      rw [hev.deriv_eq, hq.deriv]
  have hderiv2 : ∀ z ∈ U, z ≠ 0 → deriv (deriv P) z =
      (deriv (deriv y) z * z ^ 2 - 4 * deriv y z * z + 6 * y z) / z ^ 4 := fun z hz hnz ↦ by
    have hev_d : deriv P =ᶠ[𝓝 z] fun w : ℂ ↦ (deriv y w * w - 2 * y w) / w ^ 3 := by
      filter_upwards [hU_open.mem_nhds hz, isOpen_compl_singleton.mem_nhds hnz] with w hw hwnz
      exact hderiv1 w hw hwnz
    have hy_an := (hU_prop z hz).1.1
    have hnum : HasDerivAt (fun w : ℂ ↦ deriv y w * w - 2 * y w)
        (deriv (deriv y) z * z - deriv y z) z := by
      convert (hy_an.deriv.differentiableAt.hasDerivAt.fun_mul (hasDerivAt_id' z)).fun_sub
        (hy_an.differentiableAt.hasDerivAt.const_mul 2) using 1
      ring
    have hq : HasDerivAt (fun w : ℂ ↦ (deriv y w * w - 2 * y w) / w ^ 3)
        ((deriv (deriv y) z * z ^ 2 - 4 * deriv y z * z + 6 * y z) / z ^ 4) z := by
      convert hnum.fun_div ((hasDerivAt_id' z).fun_pow 3) (pow_ne_zero 3 hnz) using 1
      field_simp [hnz]; ring
    rw [hev_d.deriv_eq, hq.deriv]
  let B₀ : ℂ → ℂ := fun z ↦ c₂ + c₄ * z ^ 2 + z ^ 4 * E₀ z
  let B₁ : ℂ → ℂ := fun z ↦ 4 * c₂ + 6 * c₄ * z ^ 2 + z ^ 4 * E₁ z
  let G₁ : ℂ → ℂ := fun z ↦ E₂ z - 4 * E₁ z - 6 * E₀ z - 6 * B₀ z ^ 2
  let G₂ : ℂ → ℂ := fun z ↦
    -4 * E₁ z - 4 * E₀ z + (B₁ z - 2 * B₀ z) ^ 2 - 12 * B₀ z ^ 2 - 4 * z ^ 4 * B₀ z ^ 3 +
      20 * c₂ * B₀ z
  have hG₁_cont : ContinuousAt G₁ 0 := by
    have h0 := hE₀.continuousAt; have h1 := hE₁.continuousAt; have h2 := hE₂.continuousAt
    fun_prop
  have hG₂_cont : ContinuousAt G₂ 0 := by
    have h0 := hE₀.continuousAt; have h1 := hE₁.continuousAt; fun_prop
  refine ⟨?_, ?_⟩
  · have ht1 : Tendsto (fun z : ℂ ↦ -10 * c₂ + z ^ 4 * G₁ z) (𝓝[≠] 0) (𝓝 (-10 * c₂)) := by
      simpa using (continuousAt_const.fun_add
        ((continuousAt_id.fun_pow 4).fun_mul hG₁_cont)).tendsto.mono_left nhdsWithin_le_nhds
    refine ht1.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU_open.mem_nhds h0U),
      self_mem_nhdsWithin] with z hzU (hnz : z ≠ 0)
    rw [hderiv2 z hzU hnz, (hU_prop z hzU).1.2 hnz, (hU_prop z hzU).2.1,
      (hU_prop z hzU).2.2.1, (hU_prop z hzU).2.2.2]
    dsimp only [G₁, B₀]; field_simp [hnz]; ring
  · have ht2 : Tendsto (fun z : ℂ ↦ -28 * c₄ + z ^ 2 * G₂ z) (𝓝[≠] 0) (𝓝 (-28 * c₄)) := by
      simpa using (continuousAt_const.fun_add
        ((continuousAt_id.fun_pow 2).fun_mul hG₂_cont)).tendsto.mono_left nhdsWithin_le_nhds
    refine ht2.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU_open.mem_nhds h0U),
      self_mem_nhdsWithin] with z hzU (hnz : z ≠ 0)
    rw [hderiv1 z hzU hnz, (hU_prop z hzU).1.2 hnz, (hU_prop z hzU).2.1,
      (hU_prop z hzU).2.2.1]
    dsimp only [G₂, B₀, B₁]; field_simp [hnz]; ring

private lemma laurent_even_coeffs_of_ode {P y : ℂ → ℂ} {g₂ g₃ : ℂ} (hy : AnalyticAt ℂ y 0)
    (heven : ∀ᶠ z in 𝓝 (0 : ℂ), y (-z) = y z) (hy0 : y 0 = 1) (hy2 : iteratedDeriv 2 y 0 = 0)
    (hPy : ∀ᶠ z in 𝓝[≠] (0 : ℂ), P z = y z / z ^ 2)
    (hODE1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), deriv (deriv P) z = 6 * P z ^ 2 - g₂ / 2)
    (hODE2 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), deriv P z ^ 2 = 4 * P z ^ 3 - g₂ * P z - g₃) :
    ∀ k < 7, iteratedDeriv k y 0 = if k = 0 then 1 else
      if k = 4 then 24 * (g₂ / 20) else if k = 6 then 720 * (g₃ / 28) else 0 := by
  obtain ⟨hlim1, hlim2⟩ := taylor_even_laurent_limits hy heven hy0 hy2 hPy
  have hc₂ : iteratedDeriv 4 y 0 / 24 = g₂ / 20 := by
    have h := tendsto_nhds_unique hlim1 ((tendsto_const_nhds (x := -g₂ / 2)).congr'
      (hODE1.mono fun z hz ↦ by linear_combination -hz))
    linear_combination -h / 10
  have hc₄ : iteratedDeriv 6 y 0 / 720 = g₃ / 28 := by
    have h2c : Tendsto (fun z ↦ deriv P z ^ 2 - 4 * P z ^ 3 + 20 * (iteratedDeriv 4 y 0 / 24) * P z)
        (𝓝[≠] 0) (𝓝 (-g₃)) := by
      rw [show 20 * (iteratedDeriv 4 y 0 / 24) = g₂ by linear_combination 20 * hc₂]
      exact (tendsto_const_nhds (x := -g₃)).congr' (hODE2.mono fun z hz ↦ by linear_combination -hz)
    have h := tendsto_nhds_unique hlim2 h2c
    linear_combination -h / 28
  intro k hk
  interval_cases k
  · simpa using hy0
  · simp [iteratedDeriv_eq_zero_of_even heven (by decide : Odd 1)]
  · simpa using hy2
  · simp [iteratedDeriv_eq_zero_of_even heven (by decide : Odd 3)]
  · norm_num; linear_combination 24 * hc₂
  · simp [iteratedDeriv_eq_zero_of_even heven (by decide : Odd 5)]
  · norm_num; linear_combination 720 * hc₄

private lemma eventuallyEq_of_weierstrass_ode {P P₀ y y₀ : ℂ → ℂ} {g₂ : ℂ}
    (hy : AnalyticAt ℂ y 0) (hy₀ : AnalyticAt ℂ y₀ 0) (hy0 : y 0 = 1) (hy₀0 : y₀ 0 = 1)
    (hcoeff : ∀ k < 7, iteratedDeriv k y 0 = iteratedDeriv k y₀ 0)
    (hPy : ∀ᶠ z in 𝓝[≠] (0 : ℂ), P z = y z / z ^ 2)
    (hP₀y : ∀ᶠ z in 𝓝[≠] (0 : ℂ), P₀ z = y₀ z / z ^ 2)
    (hODE : ∀ᶠ z in 𝓝[≠] (0 : ℂ), deriv (deriv P) z = 6 * P z ^ 2 - g₂ / 2)
    (hODE₀ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), deriv (deriv P₀) z = 6 * P₀ z ^ 2 - g₂ / 2) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), P z = P₀ z := by
  have hH_an : AnalyticAt ℂ (fun z ↦ y z - y₀ z) 0 := hy.sub hy₀
  have hord7 : ((7 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun z ↦ y z - y₀ z) 0 := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hH_an]
    intro i hi; rw [iteratedDeriv_fun_sub hy.contDiffAt hy₀.contDiffAt, hcoeff i hi, sub_self]
  obtain ⟨D, hD_an, hHD⟩ := (natCast_le_analyticOrderAt hH_an).mp
    (le_trans (show ((2 : ℕ) : ℕ∞) ≤ ((7 : ℕ) : ℕ∞) by norm_cast) hord7)
  have hD_eq : ∀ᶠ z in 𝓝[≠] (0 : ℂ), D z = P z - P₀ z := by
    filter_upwards [nhdsWithin_le_nhds hHD, hPy, hP₀y, self_mem_nhdsWithin] with
      z hz hP hP₀ (hnz : z ≠ 0)
    simp only [sub_zero, smul_eq_mul] at hz
    rw [hP, hP₀, ← sub_div, hz, mul_div_cancel_left₀ _ (pow_ne_zero 2 hnz)]
  by_cases hD_zero : analyticOrderAt D 0 = ⊤
  · filter_upwards [nhdsWithin_le_nhds (analyticOrderAt_eq_top.mp hD_zero), hD_eq] with z hz0 hzd
    exact sub_eq_zero.mp (hzd.symm.trans hz0)
  exfalso
  have hord_sum : analyticOrderAt (fun z ↦ y z - y₀ z) 0 = 2 + analyticOrderAt D 0 := by
    have heq : (fun z ↦ y z - y₀ z) =ᶠ[𝓝 0] ((fun z : ℂ ↦ z ^ 2) * D) :=
      hHD.mono fun z hz ↦ by simpa only [sub_zero, smul_eq_mul, Pi.mul_apply] using hz
    have hpow2 : AnalyticAt ℂ (fun z : ℂ ↦ z ^ 2) 0 := by fun_prop
    have hpow2_ord : analyticOrderAt (fun z : ℂ ↦ z ^ 2) 0 = 2 := by
      convert analyticOrderAt_centeredMonomial (𝕜 := ℂ) (z₀ := 0) (n := 2) using 2
      ext z; simp
    rw [analyticOrderAt_congr heq, analyticOrderAt_mul hpow2 hD_an, hpow2_ord]
  rw [hord_sum] at hord7
  have hm_ge : 5 ≤ analyticOrderNatAt D 0 := by
    have hle : (5 : ℕ∞) ≤ analyticOrderAt D 0 := by
      rw [← Nat.cast_analyticOrderNatAt hD_zero] at hord7 ⊢; norm_cast at hord7 ⊢; omega
    exact_mod_cast (Nat.cast_analyticOrderNatAt hD_zero).symm ▸ hle
  set m := analyticOrderNatAt D 0
  obtain ⟨u, hu_an, hu0, huD⟩ := hD_an.analyticOrderAt_ne_top.mp hD_zero
  have huD' : D =ᶠ[𝓝 0] fun z ↦ z ^ m * u z :=
    huD.mono fun z hz ↦ by simpa only [sub_zero, smul_eq_mul] using hz
  have analytic_of_div {F Y : ℂ → ℂ} (hY : AnalyticAt ℂ Y 0)
      (hFY : ∀ᶠ z in 𝓝[≠] (0 : ℂ), F z = Y z / z ^ 2) :
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), AnalyticAt ℂ F z := by
    obtain ⟨V, hV_prop, hV_open, h0V⟩ := eventually_nhds_iff.mp
      (hY.eventually_analyticAt.and (eventually_nhdsWithin_iff.mp hFY))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hV_open.mem_nhds h0V),
      self_mem_nhdsWithin] with z hzV hnz
    refine ((hV_prop z hzV).1.div (analyticAt_id.fun_pow 2) (pow_ne_zero 2 hnz)).congr ?_
    filter_upwards [hV_open.mem_nhds hzV, isOpen_compl_singleton.mem_nhds hnz] with w hw hwnz
    exact ((hV_prop w hw).2 hwnz).symm
  have hD_ode : ∀ᶠ z in 𝓝[≠] (0 : ℂ), deriv (deriv D) z = 6 * (P z + P₀ z) * D z := by
    obtain ⟨U, hU_prop, hU_open, h0U⟩ := eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (hD_eq.and (hODE.and hODE₀)))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU_open.mem_nhds h0U),
      analytic_of_div hy hPy, analytic_of_div hy₀ hP₀y, self_mem_nhdsWithin] with
      z hzU hPa hP₀a (hnz : z ≠ 0)
    have hd1 : deriv D =ᶠ[𝓝 z] fun w ↦ deriv P w - deriv P₀ w := by
      filter_upwards [hU_open.mem_nhds hzU, isOpen_compl_singleton.mem_nhds hnz,
        hPa.eventually_analyticAt, hP₀a.eventually_analyticAt] with w hw hwnz hPwa hP₀wa
      have hw_nhds : D =ᶠ[𝓝 w] fun t ↦ P t - P₀ t := by
        filter_upwards [hU_open.mem_nhds hw, isOpen_compl_singleton.mem_nhds hwnz] with t ht htnz
        exact (hU_prop t ht htnz).1
      rw [hw_nhds.deriv_eq, deriv_fun_sub hPwa.differentiableAt hP₀wa.differentiableAt]
    rw [hd1.deriv_eq, deriv_fun_sub hPa.deriv.differentiableAt hP₀a.deriv.differentiableAt,
      (hU_prop z hzU hnz).2.1, (hU_prop z hzU hnz).2.2, (hU_prop z hzU hnz).1]
    ring
  have hD_deriv2 : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      deriv (deriv D) z = z ^ (m - 2) *
        (m * (m - 1) * u z + 2 * m * z * deriv u z + z ^ 2 * deriv (deriv u) z) := by
    obtain ⟨U, hU_prop, hU_open, h0U⟩ := eventually_nhds_iff.mp
      (hu_an.eventually_analyticAt.and huD')
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU_open.mem_nhds h0U),
      self_mem_nhdsWithin] with z hzU _
    have hua := (hU_prop z hzU).1
    have hm1 : deriv D =ᶠ[𝓝 z] fun w : ℂ ↦ (m : ℂ) * w ^ (m - 1) * u w + w ^ m * deriv u w := by
      filter_upwards [hU_open.mem_nhds hzU] with w hw
      have hDw : D =ᶠ[𝓝 w] fun t ↦ t ^ m * u t := by
        filter_upwards [hU_open.mem_nhds hw] with t ht; exact (hU_prop t ht).2
      have hd : HasDerivAt (fun t ↦ t ^ m * u t)
          ((m : ℂ) * w ^ (m - 1) * u w + w ^ m * deriv u w) w := by
        convert ((hasDerivAt_id' w).fun_pow m).fun_mul
          (hU_prop w hw).1.differentiableAt.hasDerivAt using 1
        simp only [mul_one]
      rw [hDw.deriv_eq, hd.deriv]
    have hp1 : HasDerivAt (fun w : ℂ ↦ (m : ℂ) * w ^ (m - 1))
        ((m : ℂ) * (((m - 1 : ℕ) : ℂ) * z ^ (m - 2))) z := by
      convert ((hasDerivAt_id' z).fun_pow (m - 1)).const_mul (m : ℂ) using 1
      simp only [mul_one, show m - 1 - 1 = m - 2 by omega]
    have hp2 : HasDerivAt (fun w : ℂ ↦ w ^ m) ((m : ℂ) * z ^ (m - 1)) z := by
      convert (hasDerivAt_id' z).fun_pow m using 1; simp only [mul_one]
    have hm2 : HasDerivAt (fun w : ℂ ↦ (m : ℂ) * w ^ (m - 1) * u w + w ^ m * deriv u w)
        ((m : ℂ) * (((m - 1 : ℕ) : ℂ) * z ^ (m - 2)) * u z + (m : ℂ) * z ^ (m - 1) * deriv u z +
          ((m : ℂ) * z ^ (m - 1) * deriv u z + z ^ m * deriv (deriv u) z)) z := by
      convert (hp1.fun_mul hua.differentiableAt.hasDerivAt).fun_add
        (hp2.fun_mul hua.deriv.differentiableAt.hasDerivAt) using 1
    rw [hm1.deriv_eq, hm2.deriv,
      show z ^ (m - 1) = z ^ (m - 2) * z by rw [← pow_succ, show m - 2 + 1 = m - 1 by omega],
      show z ^ m = z ^ (m - 2) * z ^ 2 by rw [← pow_add, show m - 2 + 2 = m by omega],
      show ((m - 1 : ℕ) : ℂ) = (m : ℂ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_one]]
    ring
  have hpoly_eq : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      (m : ℂ) * ((m : ℂ) - 1) * u z + 2 * (m : ℂ) * z * deriv u z +
        z ^ 2 * deriv (deriv u) z = 6 * (y z + y₀ z) * u z := by
    filter_upwards [hD_ode, hD_deriv2, hPy, hP₀y, nhdsWithin_le_nhds huD',
      self_mem_nhdsWithin] with z hode hd2 hP hP₀ hDu (hnz : z ≠ 0)
    have hzm : z ^ m = z ^ (m - 2) * z ^ 2 := by rw [← pow_add, show m - 2 + 2 = m by omega]
    rw [hd2, hP, hP₀, hDu, hzm] at hode
    exact mul_left_cancel₀ (pow_ne_zero _ hnz) <| by
      calc z ^ (m - 2) * ((m : ℂ) * ((m : ℂ) - 1) * u z + 2 * (m : ℂ) * z * deriv u z +
            z ^ 2 * deriv (deriv u) z)
          = 6 * (y z / z ^ 2 + y₀ z / z ^ 2) * (z ^ (m - 2) * z ^ 2 * u z) := hode
        _ = z ^ (m - 2) * (6 * (y z + y₀ z) * u z) := by field_simp [hnz]
  have heq_lim : (m : ℂ) * ((m : ℂ) - 1) * u 0 = 12 * u 0 := by
    have hc1 := hu_an.continuousAt; have hc2 := hu_an.deriv.continuousAt
    have hc3 := hu_an.deriv.deriv.continuousAt; have hc4 := hy.continuousAt
    have hc5 := hy₀.continuousAt
    have hL : Tendsto (fun z : ℂ ↦ (m : ℂ) * ((m : ℂ) - 1) * u z + 2 * (m : ℂ) * z * deriv u z +
        z ^ 2 * deriv (deriv u) z) (𝓝[≠] 0) (𝓝 ((m : ℂ) * ((m : ℂ) - 1) * u 0)) := by
      simpa using ((((continuousAt_const.fun_mul hc1).fun_add
        ((continuousAt_const.fun_mul continuousAt_id).fun_mul hc2)).fun_add
        ((continuousAt_id.fun_pow 2).fun_mul hc3)).tendsto.mono_left nhdsWithin_le_nhds)
    have hR : Tendsto (fun z : ℂ ↦ 6 * (y z + y₀ z) * u z) (𝓝[≠] 0) (𝓝 (12 * u 0)) := by
      simpa [hy0, hy₀0, show (6 : ℂ) * (1 + 1) = 12 by norm_num] using
        (((continuousAt_const (y := (6 : ℂ))).fun_mul (hc4.fun_add hc5)).fun_mul
          hc1).tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (hL.congr' hpoly_eq) hR
  have hm_nat : m * (m - 1) = 12 := by
    have h' : ((m * (m - 1) : ℕ) : ℂ) = (12 : ℂ) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; exact mul_right_cancel₀ hu0 heq_lim
    exact_mod_cast h'
  have hm_ge20 : 20 ≤ m * (m - 1) := by
    calc 20 = 5 * 4 := by norm_num
      _ ≤ m * (m - 1) := Nat.mul_le_mul hm_ge (by omega)
  omega

private lemma eq_const_mul_exp_sq_of_logDeriv_deriv_eq {g f₀ : ℂ → ℂ}
    (hg_diff : Differentiable ℂ g) (hg0 : g 0 = 0) (hdg0 : deriv g 0 = 1)
    (hg_neg : ∀ z, g (-z) = -g z)
    (hf₀_diff : Differentiable ℂ f₀) (hf₀0 : f₀ 0 = 0) (hdf₀0 : deriv f₀ 0 ≠ 0)
    (hf₀_neg : ∀ z, f₀ (-z) = -f₀ z) {c₂ : ℂ}
    (hlog : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      deriv (fun w ↦ deriv g w / g w) z - deriv (fun w ↦ deriv f₀ w / f₀ w) z = c₂) :
    ∃ (C c : ℂ), C ≠ 0 ∧ ∀ z : ℂ, g z = C * exp (c * z ^ 2) * f₀ z := by
  let h : ℂ → ℂ := dslope g 0
  let h₀ : ℂ → ℂ := dslope f₀ 0
  have hh_an : ∀ z, AnalyticAt ℂ h z := fun z ↦ (hg_diff.analyticAt z).dslope 0
  have hh₀_an : ∀ z, AnalyticAt ℂ h₀ z := fun z ↦ (hf₀_diff.analyticAt z).dslope 0
  have hfac : ∀ z, g z = z * h z := fun z ↦ by simpa [h, hg0] using (sub_smul_dslope g 0 z).symm
  have hfac₀ : ∀ z, f₀ z = z * h₀ z := fun z ↦ by
    simpa [h₀, hf₀0] using (sub_smul_dslope f₀ 0 z).symm
  have hh0 : h 0 = 1 := by simp [h, hdg0]
  have hh₀0 : h₀ 0 = deriv f₀ 0 := by simp [h₀]
  have hdh0 : deriv h 0 = 0 := by
    have heven : ∀ z, h (-z) = h z := fun z ↦ by
      by_cases hz : z = 0
      · simp [hz]
      · simp only [h, dslope_of_ne _ (neg_ne_zero.mpr hz), dslope_of_ne _ hz, slope_def_field,
          hg0, sub_zero, hg_neg, neg_div_neg_eq]
    have hev := deriv_odd_of_even (fun z ↦ (hh_an z).differentiableAt) heven 0
    rw [neg_zero] at hev; exact CharZero.eq_neg_self_iff.mp hev
  have hdh₀0 : deriv h₀ 0 = 0 := by
    have heven : ∀ z, h₀ (-z) = h₀ z := fun z ↦ by
      by_cases hz : z = 0
      · simp [hz]
      · simp only [h₀, dslope_of_ne _ (neg_ne_zero.mpr hz), dslope_of_ne _ hz, slope_def_field,
          hf₀0, sub_zero, hf₀_neg, neg_div_neg_eq]
    have hev := deriv_odd_of_even (fun z ↦ (hh₀_an z).differentiableAt) heven 0
    rw [neg_zero] at hev; exact CharZero.eq_neg_self_iff.mp hev
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    ((eventually_nhdsWithin_iff.mp hlog).and
      (((hh_an 0).continuousAt.eventually_ne (y := (0 : ℂ)) (by simp [hh0])).and
        ((hh₀_an 0).continuousAt.eventually_ne (y := (0 : ℂ)) (by simp [hh₀0, hdf₀0]))))
  let φ : ℂ → ℂ := fun z ↦ deriv h z / h z - deriv h₀ z / h₀ z
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 r) := fun z hz ↦
    (((hh_an z).deriv.differentiableAt.div (hh_an z).differentiableAt (hball z hz).2.1).sub
      ((hh₀_an z).deriv.differentiableAt.div (hh₀_an z).differentiableAt
        (hball z hz).2.2)).differentiableWithinAt
  have hφ_deriv_off : ∀ z ∈ Metric.ball (0 : ℂ) r, z ≠ 0 → deriv φ z = c₂ := fun z hz hnz ↦ by
    have hd_mul {F H : ℂ → ℂ} (hH : ∀ t, AnalyticAt ℂ H t) (hFH : ∀ t, F t = t * H t)
        {w : ℂ} (hw : w ≠ 0) (hHw : H w ≠ 0) : deriv F w / F w = 1 / w + deriv H w / H w := by
      have hd : HasDerivAt F (H w + w * deriv H w) w := by
        have h' := (hasDerivAt_id w).mul (hH w).differentiableAt.hasDerivAt
        rw [one_mul] at h'; exact h'.congr_of_eventuallyEq (Eventually.of_forall hFH)
      rw [hd.deriv, hFH w]; field_simp [hw, hHw]
    have hev : φ =ᶠ[𝓝 z] fun w ↦ deriv g w / g w - deriv f₀ w / f₀ w := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz,
        isOpen_compl_singleton.mem_nhds hnz] with w hw hwnz
      simp only [φ, hd_mul hh_an hfac hwnz (hball w hw).2.1,
        hd_mul hh₀_an hfac₀ hwnz (hball w hw).2.2]; ring
    have hga := (hg_diff.analyticAt z).deriv.fun_div (hg_diff.analyticAt z)
      (by rw [hfac z]; exact mul_ne_zero hnz (hball z hz).2.1)
    have hf₀a := (hf₀_diff.analyticAt z).deriv.fun_div (hf₀_diff.analyticAt z)
      (by rw [hfac₀ z]; exact mul_ne_zero hnz (hball z hz).2.2)
    rw [hev.deriv_eq, (hga.differentiableAt.hasDerivAt.fun_sub
      hf₀a.differentiableAt.hasDerivAt).deriv]
    exact (hball z hz).1 hnz
  have hφ_deriv : ∀ z ∈ Metric.ball (0 : ℂ) r, deriv φ z = c₂ := fun z hz ↦ by
    by_cases hnz : z = 0
    · subst hnz
      have hcont : ContinuousAt (deriv φ) 0 :=
        ((hφ_diff.analyticOnNhd Metric.isOpen_ball 0 hz).deriv).continuousAt
      have hev : (deriv φ) =ᶠ[𝓝[≠] (0 : ℂ)] fun _ ↦ c₂ := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hr),
          self_mem_nhdsWithin] with w hw hwnz
        exact hφ_deriv_off w hw hwnz
      exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' hev.symm)
    · exact hφ_deriv_off z hz hnz
  have hφ_lin : ∀ z ∈ Metric.ball (0 : ℂ) r, φ z = c₂ * z := fun z hz ↦ by
    have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball 0 r).isPreconnected
      (f := fun w ↦ φ w - c₂ * w)
      (fun w hw ↦ ((hφ_diff w hw).sub ((differentiableAt_id.const_mul c₂).differentiableWithinAt)))
      (fun w hw ↦ by
        have hd1 := (hφ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
        have hd2 : HasDerivAt (fun t ↦ c₂ * t) c₂ w := by
          simpa using (hasDerivAt_id' w).const_mul c₂
        simp only [Pi.zero_apply]
        rw [(hd1.fun_sub hd2).deriv, hφ_deriv w hw, sub_self])
      hz (Metric.mem_ball_self hr)
    rw [show φ 0 = 0 by simp [φ, hdh0, hdh₀0], mul_zero, sub_zero] at hconst
    exact sub_eq_zero.mp hconst
  set c : ℂ := c₂ / 2
  set C : ℂ := (deriv f₀ 0)⁻¹
  let q : ℂ → ℂ := fun z ↦ h z / (exp (c * z ^ 2) * h₀ z)
  have hq_const : ∀ z ∈ Metric.ball (0 : ℂ) r, q z = C := fun z hz ↦ by
    have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball 0 r).isPreconnected
      (f := q)
      (fun w hw ↦ ((hh_an w).differentiableAt.div
        ((((differentiableAt_id.pow 2).const_mul c).cexp).mul (hh₀_an w).differentiableAt)
        (mul_ne_zero (exp_ne_zero _) (hball w hw).2.2)).differentiableWithinAt)
      (fun w hw ↦ by
        have hh₀w := (hball w hw).2.2; have hhw := (hball w hw).2.1
        have hew : exp (c * w ^ 2) ≠ 0 := exp_ne_zero _
        have hdw1 : HasDerivAt (fun t ↦ exp (c * t ^ 2)) (exp (c * w ^ 2) * (2 * c * w)) w := by
          convert (((hasDerivAt_id' w).fun_pow 2).const_mul c).cexp using 1; ring
        have hdw := hdw1.fun_mul (hh₀_an w).differentiableAt.hasDerivAt
        simp only [Pi.zero_apply]
        rw [((hh_an w).differentiableAt.hasDerivAt.fun_div hdw (mul_ne_zero hew hh₀w)).deriv]
        have hφw := hφ_lin w hw; dsimp only [φ] at hφw
        have hφw' : deriv h w * h₀ w - h w * deriv h₀ w = c₂ * w * (h w * h₀ w) := by
          field_simp [hhw, hh₀w] at hφw; linear_combination hφw
        have h2c : 2 * c = c₂ := by simp only [c]; ring
        rw [h2c]; field_simp [hew, hh₀w]; linear_combination hφw')
      hz (Metric.mem_ball_self hr)
    simpa [q, C, hh0, hh₀0] using hconst
  have hglobal : (g : ℂ → ℂ) = fun z ↦ C * exp (c * z ^ 2) * f₀ z := by
    have han1 : AnalyticOnNhd ℂ g Set.univ := fun z _ ↦ hg_diff.analyticAt z
    have han2 : AnalyticOnNhd ℂ (fun z ↦ C * exp (c * z ^ 2) * f₀ z) Set.univ := fun z _ ↦
      ((((differentiable_id.pow 2).const_mul c).cexp.const_mul C).mul hf₀_diff).analyticAt z
    refine han1.eq_of_frequently_eq (z₀ := 0) han2
      ((eventually_nhdsWithin_iff.mpr ?_).frequently)
    filter_upwards [Metric.ball_mem_nhds 0 hr] with z hz _
    have h1 := (div_eq_iff (mul_ne_zero (exp_ne_zero _) (hball z hz).2.2)).mp (hq_const z hz)
    rw [hfac z, hfac₀ z, show h z = C * exp (c * z ^ 2) * h₀ z by linear_combination h1]; ring
  exact ⟨C, c, inv_ne_zero hdf₀0, congrFun hglobal⟩

private lemma hirota_normalized_ode {g : ℂ → ℂ} (hg : IsHirotaEntire g) (hdg : deriv g 0 = 1) :
    let Q : ℂ → ℂ := fun z ↦ deriv (deriv g) z * g z - deriv g z ^ 2
    let c₀ : ℂ := iteratedDeriv 3 g 0 / 3
    let P : ℂ → ℂ := fun z ↦ -Q z / g z ^ 2 + c₀
    let h : ℂ → ℂ := dslope g 0
    let R : ℂ → ℂ := fun z ↦ -Q z / h z ^ 2 + c₀ * z ^ 2
    ∃ g₂ g₃ : ℂ,
      AnalyticAt ℂ R 0 ∧ (∀ z, R (-z) = R z) ∧ R 0 = 1 ∧ iteratedDeriv 2 R 0 = 0 ∧
        (∀ᶠ z in 𝓝[≠] (0 : ℂ), P z = R z / z ^ 2) ∧
        (∀ z, g z ≠ 0 → deriv (deriv P) z = 6 * P z ^ 2 - g₂ / 2) ∧
        (∀ z, g z ≠ 0 → deriv P z ^ 2 = 4 * P z ^ 3 - g₂ * P z - g₃) := by
  intro Q c₀ P h R
  have hg_an : ∀ z, AnalyticAt ℂ g z := fun z ↦ hg.differentiable.analyticAt z
  have hh_an : ∀ z, AnalyticAt ℂ h z := fun z ↦ (hg_an z).dslope 0
  have hQ_an : ∀ z, AnalyticAt ℂ Q z := fun z ↦
    ((hg_an z).deriv.deriv.mul (hg_an z)).sub ((hg_an z).deriv.pow 2)
  have hfac : ∀ z, g z = z * h z := fun z ↦ by
    simpa [h, hg.map_zero] using (sub_smul_dslope g 0 z).symm
  have hh0 : h 0 = 1 := by simp [h, hdg]
  have hh_even : ∀ z, h (-z) = h z := fun z ↦ by
    by_cases hz : z = 0
    · simp [hz]
    · simp only [h, dslope_of_ne _ (neg_ne_zero.mpr hz), dslope_of_ne _ hz, slope_def_field,
        hg.map_zero, sub_zero, hg.map_neg, neg_div_neg_eq]
  have hdg_even : ∀ z, deriv g (-z) = deriv g z :=
    deriv_even_of_odd hg.differentiable hg.map_neg
  have hddg_odd : ∀ z, deriv (deriv g) (-z) = -deriv (deriv g) z :=
    deriv_odd_of_even (fun z ↦ (hg_an z).deriv.differentiableAt) hdg_even
  have hQ_even : ∀ z, Q (-z) = Q z := fun z ↦ by simp only [Q, hddg_odd, hg.map_neg, hdg_even]; ring
  have hQ0 : Q 0 = -1 := by simp [Q, hg.map_zero, hdg]
  have hR_an : AnalyticAt ℂ R 0 :=
    ((hQ_an 0).neg.div ((hh_an 0).pow 2) (by simp [hh0])).add
      (analyticAt_const.mul (analyticAt_id.pow 2))
  have hR_even : ∀ z, R (-z) = R z := fun z ↦ by simp only [R, hQ_even, hh_even, neg_sq]
  have hR0 : R 0 = 1 := by simp [R, hQ0, hh0]
  have hPR : ∀ᶠ z in 𝓝[≠] (0 : ℂ), P z = R z / z ^ 2 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((hh_an 0).continuousAt.eventually_ne
      (y := (0 : ℂ)) (by simp [hh0])), self_mem_nhdsWithin] with z hhz (hnz : z ≠ 0)
    simp only [P, R, hfac z]; field_simp [hnz, hhz]
  have hiter_two_prod : ∀ w : ℂ,
      iteratedDeriv 2 (fun β ↦ g (w + β) * g (w - β)) 0 = 2 * Q w := fun w ↦ by
    have ha1 : ContDiffAt ℂ 2 (fun β ↦ g (w + β)) 0 :=
      ((hg_an (w + 0)).comp (analyticAt_const.fun_add analyticAt_id)).contDiffAt
    have ha2 : ContDiffAt ℂ 2 (fun β ↦ g (w - β)) 0 :=
      ((hg_an (w - 0)).comp (analyticAt_const.fun_sub analyticAt_id)).contDiffAt
    rw [iteratedDeriv_fun_mul ha1 ha2, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    simp only [iteratedDeriv_comp_const_add, iteratedDeriv_comp_const_sub]
    simp only [iteratedDeriv_zero, iteratedDeriv_one, add_zero, sub_zero, Q]
    norm_num [Nat.choose]; rw [iteratedDeriv_succ, iteratedDeriv_one]; ring
  have htwo_var : ∀ z α : ℂ, g (z + α) * g (z - α) = Q z * g α ^ 2 - g z ^ 2 * Q α := by
    intro z α
    let F₁ : ℂ → ℂ := fun β ↦ g (z + α) * g (z - α) * g β ^ 2 - g (z + β) * g (z - β) * g α ^ 2
    let F₂ : ℂ → ℂ := fun β ↦ g z ^ 2 * (g (α + β) * g (α - β))
    have hF0 : F₁ + F₂ = 0 := by
      ext β; dsimp only [F₁, F₂, Pi.add_apply, Pi.zero_apply]
      linear_combination hg.isOddRiemannTheta.weierstrass_sq g z α β
    have hF_d2 : iteratedDeriv 2 (F₁ + F₂) 0 = 0 := by rw [hF0]; simp
    have h1 : ContDiffAt ℂ 2 (fun β ↦ g (z + α) * g (z - α) * g β ^ 2) 0 :=
      (analyticAt_const.fun_mul ((hg_an 0).fun_pow 2)).contDiffAt
    have h2 : ContDiffAt ℂ 2 (fun β ↦ g (z + β) * g (z - β) * g α ^ 2) 0 :=
      ((((hg_an (z + 0)).comp (analyticAt_const.fun_add analyticAt_id)).fun_mul
        ((hg_an (z - 0)).comp (analyticAt_const.fun_sub analyticAt_id))).fun_mul
        analyticAt_const).contDiffAt
    have h3 : ContDiffAt ℂ 2 F₂ 0 :=
      (analyticAt_const.fun_mul
        (((hg_an (α + 0)).comp (analyticAt_const.fun_add analyticAt_id)).fun_mul
          ((hg_an (α - 0)).comp (analyticAt_const.fun_sub analyticAt_id)))).contDiffAt
    have hd_sq : iteratedDeriv 2 (fun β ↦ g β ^ 2) 0 = 2 := by
      have heq : (fun β ↦ g β ^ 2) = fun β ↦ -(g (0 + β) * g (0 - β)) := by
        ext β; simp only [zero_add, zero_sub, hg.map_neg]; ring
      rw [heq, iteratedDeriv_fun_neg, hiter_two_prod 0, hQ0]; ring
    rw [iteratedDeriv_add (h1.sub h2) h3] at hF_d2
    change iteratedDeriv 2 (fun β ↦ g (z + α) * g (z - α) * g β ^ 2 -
        g (z + β) * g (z - β) * g α ^ 2) 0 +
      iteratedDeriv 2 (fun β ↦ g z ^ 2 * (g (α + β) * g (α - β))) 0 = 0 at hF_d2
    rw [iteratedDeriv_fun_sub h1 h2, iteratedDeriv_const_mul_field, hd_sq,
      iteratedDeriv_mul_const_field, hiter_two_prod z,
      iteratedDeriv_const_mul_field, hiter_two_prod α] at hF_d2
    linear_combination hF_d2 / 2
  have hidentity_near0 : ∀ z : ℂ, g z ≠ 0 → ∀ᶠ α in 𝓝 (0 : ℂ),
      (g (z + α) * g (z - α) / g z ^ 2) * (h α ^ 2)⁻¹ = R α - α ^ 2 * P z := by
    intro z hgz
    filter_upwards [(hh_an 0).continuousAt.eventually_ne (y := (0 : ℂ)) (by simp [hh0])] with α hα
    have h2 := htwo_var z α; rw [hfac α] at h2
    dsimp only [P, R]; field_simp [hgz, hα]; linear_combination h2
  have hdh2 : iteratedDeriv 2 h 0 = c₀ := by
    have hmul : iteratedDeriv 3 (id * h) 0 = 3 * iteratedDeriv 2 h 0 := by
      rw [iteratedDeriv_mul analyticAt_id.contDiffAt (hh_an 0).contDiffAt, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty]
      simp [iteratedDeriv_id]
    rw [show id * h = g from funext fun z ↦ (hfac z).symm] at hmul
    linear_combination -hmul / 3
  let v : ℂ → ℂ := fun α ↦ (h α ^ 2)⁻¹
  have hv_an : AnalyticAt ℂ v 0 := ((hh_an 0).pow 2).inv (by simp [hh0])
  have hv_even : ∀ α, v (-α) = v α := fun α ↦ by simp [v, hh_even]
  have hv0 : v 0 = 1 := by simp [v, hh0]
  have hv1 : iteratedDeriv 1 v 0 = 0 :=
    iteratedDeriv_eq_zero_of_even (Eventually.of_forall hv_even) (by decide : Odd 1)
  have hv3 : iteratedDeriv 3 v 0 = 0 :=
    iteratedDeriv_eq_zero_of_even (Eventually.of_forall hv_even) (by decide : Odd 3)
  have hv2 : iteratedDeriv 2 v 0 = -2 * c₀ := by
    rw [iteratedDeriv_two_inv_sq_zero (hh_an 0) hh0 hh_even, hdh2]
  let L : ℂ → ℂ := fun w ↦ deriv g w / g w
  have hL_an : ∀ z : ℂ, g z ≠ 0 → AnalyticAt ℂ L z := fun z hgz ↦
    (hg_an z).deriv.fun_div (hg_an z) hgz
  have hP_eq_L : ∀ z : ℂ, g z ≠ 0 → P =ᶠ[𝓝 z] fun w ↦ -deriv L w + c₀ := fun z hgz ↦ by
    filter_upwards [(isOpen_compl_singleton.preimage hg.differentiable.continuous).mem_nhds hgz]
      with w hgw
    have hdL : HasDerivAt L (Q w / g w ^ 2) w := by
      convert (hg_an w).deriv.differentiableAt.hasDerivAt.fun_div
        (hg_an w).differentiableAt.hasDerivAt hgw using 1
      dsimp only [Q]; ring
    dsimp only [P]; rw [hdL.deriv]; ring
  let u (z α : ℂ) : ℂ := g (z + α) * g (z - α) / g z ^ 2
  have hu_an (z : ℂ) : AnalyticAt ℂ (u z) 0 := by
    have h1 := ((hg_an (z + 0)).comp (analyticAt_const.fun_add analyticAt_id)).fun_mul
      ((hg_an (z - 0)).comp (analyticAt_const.fun_sub analyticAt_id))
    simpa only [u, div_eq_mul_inv, Function.comp_def] using h1.fun_mul analyticAt_const
  have hu_even (z α : ℂ) : u z (-α) = u z α := by
    simp only [u, sub_neg_eq_add, ← sub_eq_add_neg]; ring
  have hu0 {z : ℂ} (hgz : g z ≠ 0) : u z 0 = 1 := by
    simp only [u, add_zero, sub_zero, ← sq, div_self (pow_ne_zero 2 hgz)]
  have hu1 (z : ℂ) : iteratedDeriv 1 (u z) 0 = 0 :=
    iteratedDeriv_eq_zero_of_even (Eventually.of_forall (hu_even z)) (by decide : Odd 1)
  have hu3 (z : ℂ) : iteratedDeriv 3 (u z) 0 = 0 :=
    iteratedDeriv_eq_zero_of_even (Eventually.of_forall (hu_even z)) (by decide : Odd 3)
  have hu2 {z : ℂ} (hgz : g z ≠ 0) : iteratedDeriv 2 (u z) 0 = 2 * (-P z + c₀) := by
    simp only [u, iteratedDeriv_div_const, hiter_two_prod z, P]; field_simp [hgz]; ring
  have hP_deriv2_const : ∀ z : ℂ, g z ≠ 0 →
      deriv (deriv P) z - 6 * P z ^ 2 =
        -(iteratedDeriv 4 R 0 - iteratedDeriv 4 v 0 + 12 * c₀ ^ 2) / 2 := by
    intro z hgz
    have hU4 : iteratedDeriv 4 (u z) 0 =
        2 * (iteratedDeriv 4 g z * g z - 4 * iteratedDeriv 3 g z * deriv g z +
          3 * iteratedDeriv 2 g z ^ 2) / g z ^ 2 := by
      have ha1 : ContDiffAt ℂ 4 (fun α ↦ g (z + α)) 0 :=
        ((hg_an (z + 0)).comp (analyticAt_const.fun_add analyticAt_id)).contDiffAt
      have ha2 : ContDiffAt ℂ 4 (fun α ↦ g (z - α)) 0 :=
        ((hg_an (z - 0)).comp (analyticAt_const.fun_sub analyticAt_id)).contDiffAt
      simp only [u, iteratedDeriv_div_const]
      rw [iteratedDeriv_fun_mul ha1 ha2, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty]
      simp only [iteratedDeriv_comp_const_add, iteratedDeriv_comp_const_sub, iteratedDeriv_zero,
        iteratedDeriv_one, add_zero, sub_zero, show Odd 3 by decide, Odd.neg_one_pow,
        show Even 4 by decide, Even.neg_pow, one_pow, smul_eq_mul]
      norm_num [Nat.choose]; ring
    have hL_prod : (L * g) =ᶠ[𝓝 z] deriv g := by
      filter_upwards [(isOpen_compl_singleton.preimage hg.differentiable.continuous).mem_nhds hgz]
        with w hgw
      simp only [Pi.mul_apply, L, div_mul_cancel₀ _ hgw]
    have hLg1 : deriv g z = L z * g z := by simp only [L, div_mul_cancel₀ _ hgz]
    have hLg2 : deriv L z * g z + L z * deriv g z = iteratedDeriv 2 g z := by
      have h' := Filter.EventuallyEq.iteratedDeriv_eq 1 hL_prod
      rw [iteratedDeriv_mul (hL_an z hgz).contDiffAt (hg_an z).contDiffAt,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        ← iteratedDeriv_succ'] at h'
      simp only [zero_add, iteratedDeriv_zero, iteratedDeriv_one] at h'
      norm_num [Nat.choose] at h'; rw [← h']; ring
    have hLg3 : iteratedDeriv 2 L z * g z + 2 * deriv L z * deriv g z +
        L z * iteratedDeriv 2 g z = iteratedDeriv 3 g z := by
      have h' := Filter.EventuallyEq.iteratedDeriv_eq 2 hL_prod
      rw [iteratedDeriv_mul (hL_an z hgz).contDiffAt (hg_an z).contDiffAt, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        ← iteratedDeriv_succ'] at h'
      simp only [zero_add, iteratedDeriv_zero, iteratedDeriv_one] at h'
      norm_num [Nat.choose] at h'; rw [← h']; ring
    have hLg4 : iteratedDeriv 3 L z * g z + 3 * iteratedDeriv 2 L z * deriv g z +
        3 * deriv L z * iteratedDeriv 2 g z + L z * iteratedDeriv 3 g z =
        iteratedDeriv 4 g z := by
      have h' := Filter.EventuallyEq.iteratedDeriv_eq 3 hL_prod
      rw [iteratedDeriv_mul (hL_an z hgz).contDiffAt (hg_an z).contDiffAt, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, ← iteratedDeriv_succ'] at h'
      simp only [zero_add, iteratedDeriv_zero, iteratedDeriv_one] at h'
      norm_num [Nat.choose] at h'; rw [← h']; ring
    have hP_L : P z = -deriv L z + c₀ := (hP_eq_L z hgz).self_of_nhds
    have hPdd_L : deriv (deriv P) z = -iteratedDeriv 3 L z := by
      have hd1 : deriv P =ᶠ[𝓝 z] fun w ↦ -deriv (deriv L) w := by
        filter_upwards [(isOpen_compl_singleton.preimage hg.differentiable.continuous).mem_nhds hgz]
          with w hgw
        have h_rhs : HasDerivAt (fun t ↦ -deriv L t + c₀) (-deriv (deriv L) w) w :=
          (hL_an w hgw).deriv.differentiableAt.hasDerivAt.neg.add_const c₀
        rw [(hP_eq_L w hgw).deriv_eq, h_rhs.deriv]
      rw [hd1.deriv_eq, deriv.fun_neg]; simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    have hg2_L : iteratedDeriv 2 g z = (deriv L z + L z ^ 2) * g z := by
      linear_combination -hLg2 + L z * hLg1
    have hg3_L : iteratedDeriv 3 g z =
        (iteratedDeriv 2 L z + 3 * L z * deriv L z + L z ^ 3) * g z := by
      linear_combination -hLg3 + 2 * deriv L z * hLg1 + L z * hg2_L
    have hg4_L : iteratedDeriv 4 g z =
        (iteratedDeriv 3 L z + 4 * L z * iteratedDeriv 2 L z + 3 * deriv L z ^ 2 +
          6 * L z ^ 2 * deriv L z + L z ^ 4) * g z := by
      linear_combination -hLg4 + 3 * iteratedDeriv 2 L z * hLg1 + 3 * deriv L z * hg2_L +
        L z * hg3_L
    have hu4_eq : iteratedDeriv 4 (u z) 0 = -2 * deriv (deriv P) z + 12 * (P z - c₀) ^ 2 := by
      rw [hU4, hLg1, hg2_L, hg3_L, hg4_L, hP_L, hPdd_L]; field_simp [hgz]; ring
    have heq4 := Filter.EventuallyEq.iteratedDeriv_eq 4 (hidentity_near0 z hgz)
    have hleib : iteratedDeriv 4 (u z * v) 0 =
        iteratedDeriv 4 (u z) 0 + 6 * (2 * (-P z + c₀)) * (-2 * c₀) + iteratedDeriv 4 v 0 := by
      rw [iteratedDeriv_mul (hu_an z).contDiffAt hv_an.contDiffAt, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num [Nat.choose]
      simp only [hu0 hgz, hu2 hgz, hu3 z, hv0, hv2, hv3]; ring
    have hrhs4 : iteratedDeriv 4 (fun α ↦ R α - α ^ 2 * P z) 0 = iteratedDeriv 4 R 0 := by
      rw [iteratedDeriv_fun_sub hR_an.contDiffAt
          (by fun_prop : AnalyticAt ℂ (fun α : ℂ ↦ α ^ 2 * P z) 0).contDiffAt,
        iteratedDeriv_mul_const_field, iteratedDeriv_fun_pow_zero]
      simp
    change iteratedDeriv 4 (u z * v) 0 = iteratedDeriv 4 (fun α ↦ R α - α ^ 2 * P z) 0 at heq4
    rw [hleib, hu4_eq, hrhs4] at heq4
    linear_combination -heq4 / 2
  set c₂ : ℂ := iteratedDeriv 4 R 0 / 24
  set c₄ : ℂ := iteratedDeriv 6 R 0 / 720
  set g₂ : ℂ := 20 * c₂
  set g₃ : ℂ := 28 * c₄
  have hR2 : iteratedDeriv 2 R 0 = 0 := by
    obtain ⟨z₀, hz₀⟩ := hg.exists_ne_zero
    have h2eq := Filter.EventuallyEq.iteratedDeriv_eq 2 (hidentity_near0 z₀ hz₀)
    have hlhs2 : iteratedDeriv 2 (u z₀ * v) 0 = -2 * P z₀ := by
      rw [iteratedDeriv_two_mul_zero (hu_an z₀) hv_an]
      simp only [hu0 hz₀, hu1 z₀, hu2 hz₀, hv0, hv1, hv2]; ring
    have hrhs2 :
        iteratedDeriv 2 (fun α ↦ R α - α ^ 2 * P z₀) 0 = iteratedDeriv 2 R 0 - 2 * P z₀ := by
      rw [iteratedDeriv_fun_sub hR_an.contDiffAt
          (by fun_prop : AnalyticAt ℂ (fun α : ℂ ↦ α ^ 2 * P z₀) 0).contDiffAt,
        iteratedDeriv_mul_const_field, iteratedDeriv_fun_pow_zero]
      simp
    change iteratedDeriv 2 (u z₀ * v) 0 = iteratedDeriv 2 (fun α ↦ R α - α ^ 2 * P z₀) 0 at h2eq
    rw [hlhs2, hrhs2] at h2eq
    linear_combination -h2eq
  obtain ⟨hlim1, hlim2⟩ :=
    taylor_even_laurent_limits hR_an (Eventually.of_forall hR_even) hR0 hR2 hPR
  have hev_g_ne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), g z ≠ 0 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((hh_an 0).continuousAt.eventually_ne
      (y := (0 : ℂ)) (by simp [hh0])), self_mem_nhdsWithin] with z hhz hnz
    rw [hfac z]; exact mul_ne_zero hnz hhz
  have hC₁_eq : -(iteratedDeriv 4 R 0 - iteratedDeriv 4 v 0 + 12 * c₀ ^ 2) / 2 = -g₂ / 2 := by
    have hconst : Tendsto (fun z ↦ deriv (deriv P) z - 6 * P z ^ 2) (𝓝[≠] 0)
        (𝓝 (-(iteratedDeriv 4 R 0 - iteratedDeriv 4 v 0 + 12 * c₀ ^ 2) / 2)) :=
      tendsto_const_nhds.congr' (hev_g_ne.mono fun z hgz ↦ (hP_deriv2_const z hgz).symm)
    rw [tendsto_nhds_unique hconst hlim1]; simp only [g₂]; ring
  have hODE1 : ∀ z, g z ≠ 0 → deriv (deriv P) z = 6 * P z ^ 2 - g₂ / 2 := fun z hgz ↦ by
    have h := hP_deriv2_const z hgz; rw [hC₁_eq] at h; linear_combination h
  have hODE2 : ∀ z, g z ≠ 0 → deriv P z ^ 2 = 4 * P z ^ 3 - g₂ * P z - g₃ := by
    let U : Set ℂ := {z : ℂ | g z ≠ 0}
    have hU_open : IsOpen U := isOpen_compl_singleton.preimage hg.differentiable.continuous
    have hU_conn : IsPreconnected U :=
      (Set.Countable.isConnected_compl_of_one_lt_rank (E := ℂ) (by simp)
        hg.countable_zeroSet).isPreconnected
    let W : ℂ → ℂ := fun z ↦ deriv P z ^ 2 - 4 * P z ^ 3 + g₂ * P z
    have hP_an_on : ∀ z ∈ U, AnalyticAt ℂ P z := fun z hz ↦
      ((hL_an z hz).deriv.neg.fun_add analyticAt_const).congr (hP_eq_L z hz).symm
    have hW_diff : DifferentiableOn ℂ W U := fun z hz ↦ by
      have hPa := hP_an_on z hz
      exact (((hPa.deriv.fun_pow 2).fun_sub (analyticAt_const.fun_mul (hPa.fun_pow 3))).fun_add
        (analyticAt_const.fun_mul hPa)).differentiableAt.differentiableWithinAt
    have hW_deriv : ∀ z ∈ U, deriv W z = 0 := fun z hz ↦ by
      have hPa := hP_an_on z hz
      have hWd : HasDerivAt W (2 * deriv P z * deriv (deriv P) z -
          12 * P z ^ 2 * deriv P z + g₂ * deriv P z) z := by
        convert ((hPa.deriv.differentiableAt.hasDerivAt.pow 2).sub
          ((hPa.differentiableAt.hasDerivAt.pow 3).const_mul 4)).add
          (hPa.differentiableAt.hasDerivAt.const_mul g₂) using 1
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
      rw [hWd.deriv, hODE1 z hz]; ring
    obtain ⟨z₁, hz₁⟩ := hg.exists_ne_zero
    have hW_const : ∀ z ∈ U, W z = W z₁ := fun z hz ↦
      hU_open.is_const_of_deriv_eq_zero hU_conn hW_diff hW_deriv hz hz₁
    have hlimW : Tendsto W (𝓝[≠] 0) (𝓝 (W z₁)) :=
      tendsto_const_nhds.congr' (hev_g_ne.mono fun z hz ↦ (hW_const z hz).symm)
    have hWz₁ : W z₁ = -g₃ := by
      have heq := tendsto_nhds_unique hlimW hlim2; dsimp only [g₃, c₄]; linear_combination heq
    intro z hz; have hWz := (hW_const z hz).trans hWz₁; dsimp only [W] at hWz
    linear_combination hWz
  exact ⟨g₂, g₃, hR_an, hR_even, hR0, hR2, hPR, hODE1, hODE2⟩

/-- **Weierstrass classification of entire Hirota functions**: every nonzero entire function
$f : \mathbb{C} \to \mathbb{C}$ satisfying Hirota's three-term addition identity has the form
$f(z) = C e^{c z^2} \theta(b z)$ with $C, b \neq 0$, where $\theta$ is either
`EllipticGamma.oddTheta 1 τ` ($\tau \in \mathbb{H}$), `Complex.sin`, or `id`. -/
theorem IsHirotaEntire.classification {f : ℂ → ℂ} (hf : IsHirotaEntire f) :
    ∃ (C c b : ℂ), C ≠ 0 ∧ b ≠ 0 ∧
      ((∃ τ : ℍ, ∀ z, f z = C * exp (c * z ^ 2) * EllipticGamma.oddTheta 1 τ (b * z)) ∨
        (∀ z, f z = C * exp (c * z ^ 2) * sin (b * z)) ∨
        (∀ z, f z = C * exp (c * z ^ 2) * (b * z))) := by
  have hdf0 : deriv f 0 ≠ 0 := hf.deriv_zero_ne_zero
  let g : ℂ → ℂ := fun z ↦ (deriv f 0)⁻¹ * exp (0 * z ^ 2) * f (1 * z)
  have hg : IsHirotaEntire g := hf.const_mul_exp_sq_comp_mul (inv_ne_zero hdf0) 0 one_ne_zero
  have hg_eq : g = fun z ↦ f z / deriv f 0 := by
    ext z; simp only [g, zero_mul, exp_zero, one_mul, mul_one, inv_mul_eq_div]
  have hdg : deriv g 0 = 1 := by rw [hg_eq, deriv_div_const, div_self hdf0]
  let Q : ℂ → ℂ := fun z ↦ deriv (deriv g) z * g z - deriv g z ^ 2
  let c₀ : ℂ := iteratedDeriv 3 g 0 / 3
  let P : ℂ → ℂ := fun z ↦ -Q z / g z ^ 2 + c₀
  let h : ℂ → ℂ := dslope g 0
  let R : ℂ → ℂ := fun z ↦ -Q z / h z ^ 2 + c₀ * z ^ 2
  obtain ⟨g₂, g₃, hR_an, hR_even, hR0, hR2, hPR, hODE1, hODE2⟩ := hirota_normalized_ode hg hdg
  have hg_an : ∀ z, AnalyticAt ℂ g z := fun z ↦ hg.differentiable.analyticAt z
  have hh_an : ∀ z, AnalyticAt ℂ h z := fun z ↦ (hg_an z).dslope 0
  have hh0 : h 0 = 1 := by simp [h, hdg]
  have hev_g_ne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), g z ≠ 0 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((hh_an 0).continuousAt.eventually_ne
      (y := (0 : ℂ)) (by simp [hh0])), self_mem_nhdsWithin] with z hhz hnz
    have hfac : g z = z * h z := by simpa [h, hg.map_zero] using (sub_smul_dslope g 0 z).symm
    rw [hfac]; exact mul_ne_zero hnz hhz
  have hP_logDeriv : ∀ᶠ z in 𝓝[≠] (0 : ℂ), P z = -deriv (fun w ↦ deriv g w / g w) z + c₀ := by
    filter_upwards [hev_g_ne] with z hgz
    have hdL : HasDerivAt (fun w ↦ deriv g w / g w) (Q z / g z ^ 2) z := by
      convert (hg_an z).deriv.differentiableAt.hasDerivAt.div
        (hg_an z).differentiableAt.hasDerivAt hgz using 1
      dsimp only [Q]; ring
    dsimp only [P]; rw [hdL.deriv]; ring
  have hP_ODE1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), deriv (deriv P) z = 6 * P z ^ 2 - g₂ / 2 :=
    hev_g_ne.mono hODE1
  have hP_ODE2 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), deriv P z ^ 2 = 4 * P z ^ 3 - g₂ * P z - g₃ :=
    hev_g_ne.mono hODE2
  have hR_coeffs := laurent_even_coeffs_of_ode hR_an (Eventually.of_forall hR_even) hR0 hR2 hPR
    hP_ODE1 hP_ODE2
  by_cases hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0
  · obtain ⟨L, hg₂, hg₃⟩ := PeriodPair.exists_g₂_g₃_eq hΔ
    obtain ⟨cu, τ, hL_lat⟩ := L.exists_lattice_eq_smul_periodPair
    set b : ℂ := (cu : ℂ)⁻¹; have hb : b ≠ 0 := inv_ne_zero cu.ne_zero
    let f₀ : ℂ → ℂ := fun z ↦ τ.jacobiOddTheta (b * z)
    have hf₀_diff : Differentiable ℂ f₀ :=
      (UpperHalfPlane.differentiable_jacobiOddTheta τ).comp (differentiable_id.const_mul b)
    have hdf₀_0 : deriv f₀ 0 ≠ 0 := by
      have hmul : HasDerivAt (fun z : ℂ ↦ b * z) b 0 := by
        simpa only [mul_one] using (hasDerivAt_id' (0 : ℂ)).const_mul b
      have hcomp := (UpperHalfPlane.differentiable_jacobiOddTheta τ 0).hasDerivAt.comp_of_eq 0
        hmul (by simp)
      change HasDerivAt f₀ (deriv τ.jacobiOddTheta 0 * b) 0 at hcomp
      rw [hcomp.deriv]; exact mul_ne_zero (UpperHalfPlane.deriv_jacobiOddTheta_zero_ne_zero τ) hb
    let P₀ : ℂ → ℂ := ℘[L]; let y₀ : ℂ → ℂ := fun z ↦ 1 + z ^ 2 * ℘[L - (0 : ℂ)] z
    have hy₀_an : AnalyticAt ℂ y₀ 0 := analyticAt_const.fun_add
      ((analyticAt_id.fun_pow 2).fun_mul (L.analyticAt_weierstrassPExcept 0))
    have hy₀_2 : iteratedDeriv 2 y₀ 0 = 0 := by
      have h1 : ContDiffAt ℂ 2 (fun _ : ℂ ↦ (1 : ℂ)) 0 := analyticAt_const.contDiffAt
      have h2 : ContDiffAt ℂ 2 ((fun z : ℂ ↦ z ^ 2) * ℘[L - (0 : ℂ)]) 0 :=
        ((by fun_prop : AnalyticAt ℂ (fun z : ℂ ↦ z ^ 2) 0).mul
          (L.analyticAt_weierstrassPExcept 0)).contDiffAt
      rw [show y₀ = (fun _ : ℂ ↦ (1 : ℂ)) + (fun z : ℂ ↦ z ^ 2) * ℘[L - (0 : ℂ)] from rfl,
        iteratedDeriv_add h1 h2, iteratedDeriv_two_mul_zero (by fun_prop)
          (L.analyticAt_weierstrassPExcept 0), iteratedDeriv_const]; simp
    have hP₀y : ∀ᶠ z in 𝓝[≠] (0 : ℂ), P₀ z = y₀ z / z ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with z (hnz : z ≠ 0)
      have hadd := L.weierstrassPExcept_add 0 z
      simp only [ZeroMemClass.coe_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, div_zero] at hadd
      dsimp only [P₀, y₀]; rw [← hadd]; field_simp [hnz]; ring
    have hP₀_ODE1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), deriv (deriv P₀) z = 6 * P₀ z ^ 2 - g₂ / 2 := by
      filter_upwards [L.eventually_notMem_lattice 0] with z hz
      rw [PeriodPair.deriv_weierstrassP, (L.hasDerivAt_derivWeierstrassP hz).deriv, hg₂]
    have hP₀_ODE2 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), deriv P₀ z ^ 2 = 4 * P₀ z ^ 3 - g₂ * P₀ z - g₃ := by
      filter_upwards [L.eventually_notMem_lattice 0] with z hz
      rw [PeriodPair.deriv_weierstrassP, L.derivWeierstrassP_sq z hz, hg₂, hg₃]
    have hy₀_coeffs := laurent_even_coeffs_of_ode hy₀_an
      (Eventually.of_forall fun z ↦ by dsimp only [y₀]; rw [L.weierstrassPExcept_neg]; simp)
      (by simp [y₀]) hy₀_2 hP₀y hP₀_ODE1 hP₀_ODE2
    have hPP₀ := eventuallyEq_of_weierstrass_ode hR_an hy₀_an hR0 (by simp [y₀])
      (fun k hk ↦ (hR_coeffs k hk).trans (hy₀_coeffs k hk).symm) hPR hP₀y hP_ODE1 hP₀_ODE1
    let η₂ : ℂ := τ.periodPair.quasiPeriod ⟨1, τ.one_mem_lattice_periodPair⟩
    have hf₀_log : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
        deriv (fun w ↦ deriv f₀ w / f₀ w) z = -P₀ z - b ^ 2 * η₂ := by
      have hopen : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
      filter_upwards [L.eventually_notMem_lattice 0, self_mem_nhdsWithin] with z hz _
      have hbz_notMem : ∀ w ∉ L.lattice, b * w ∉ τ.periodPair.lattice := fun w hw hmem ↦ by
        have hcmem : (cu : ℂ) * (b * w) ∈ (cu • τ.periodPair).lattice :=
          (τ.periodPair.mul_mem_lattice_smul_iff cu).mpr hmem
        rw [show (cu : ℂ) * (b * w) = w by simp [b]] at hcmem; exact hw (hL_lat ▸ hcmem)
      have hev_log : (fun w ↦ deriv f₀ w / f₀ w) =ᶠ[𝓝 z]
          fun w ↦ b * (τ.periodPair.weierstrassZeta (b * w) - η₂ * (b * w)) := by
        filter_upwards [hopen.mem_nhds hz] with w hw
        have hd_f₀ : deriv f₀ w = b * deriv τ.jacobiOddTheta (b * w) := by
          have hcomp : HasDerivAt f₀ (deriv τ.jacobiOddTheta (b * w) * b) w :=
            (UpperHalfPlane.differentiable_jacobiOddTheta τ (b * w)).hasDerivAt.comp w
              (by simpa only [mul_one] using (hasDerivAt_id' w).const_mul b)
          rw [hcomp.deriv]; ring
        rw [hd_f₀, mul_div_assoc]
        exact congrArg (b * ·)
          (UpperHalfPlane.deriv_jacobiOddTheta_div_eq_weierstrassZeta_sub τ (hbz_notMem w hw))
      have hmuld : HasDerivAt (fun w : ℂ ↦ b * w) b z := by
        simpa only [mul_one] using (hasDerivAt_id' z).const_mul b
      have htot := (((τ.periodPair.hasDerivAt_weierstrassZeta (hbz_notMem z hz)).comp z
        hmuld).sub (hmuld.const_mul η₂)).const_mul b
      rw [hev_log.deriv_eq]
      have htot' := htot.deriv
      change deriv (fun w ↦ b * (τ.periodPair.weierstrassZeta (b * w) - η₂ * (b * w))) z = _
        at htot'
      rw [htot']
      have hp_scale : b ^ 2 * ℘[τ.periodPair] (b * z) = P₀ z := by
        have hs := τ.periodPair.weierstrassP_smul cu (b * z)
        rw [show (cu : ℂ) * (b * z) = z by simp [b],
          ← PeriodPair.weierstrassP_eq_of_lattice_eq hL_lat] at hs
        dsimp only [P₀]; rw [hs]; simp only [b, inv_pow, div_eq_mul_inv, mul_comm]
      linear_combination -hp_scale
    have hlog_eq : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
        deriv (fun w ↦ deriv g w / g w) z - deriv (fun w ↦ deriv f₀ w / f₀ w) z =
          c₀ + b ^ 2 * η₂ := by
      filter_upwards [hP_logDeriv, hf₀_log, hPP₀] with z h1 h2 h3
      have h1' : deriv (fun w ↦ deriv g w / g w) z = c₀ - P z := by rw [h1]; ring
      have h3' : P z = P₀ z := h3
      rw [h1', h3', h2]; ring
    obtain ⟨C₀, c, hC₀, hg_f₀⟩ := eq_const_mul_exp_sq_of_logDeriv_deriv_eq hg.differentiable
      hg.map_zero hdg hg.map_neg hf₀_diff (by simp [f₀]) hdf₀_0
      (fun z ↦ by simp [f₀, mul_neg]) hlog_eq
    obtain ⟨C₁, hC₁, hθ_eq⟩ := UpperHalfPlane.exists_const_mul_jacobiOddTheta_eq_oddTheta τ
    refine ⟨deriv f 0 * C₀ * C₁⁻¹, c, b, mul_ne_zero (mul_ne_zero hdf0 hC₀) (inv_ne_zero hC₁), hb,
      Or.inl ⟨τ, fun z ↦ ?_⟩⟩
    rw [show f z = deriv f 0 * g z by rw [hg_eq, mul_div_cancel₀ _ hdf0], hg_f₀ z]
    dsimp only [f₀]; rw [← hθ_eq (b * z)]; field_simp [hC₁]
  · by_cases hg₂ : g₂ ≠ 0
    · have hg₃_sq : g₂ ^ 3 = 27 * g₃ ^ 2 := sub_eq_zero.mp (not_not.mp hΔ)
      set e : ℂ := 3 * g₃ / (2 * g₂)
      have he_sq : 12 * e ^ 2 = g₂ := by
        have h1 : 12 * e ^ 2 = 27 * g₃ ^ 2 / g₂ ^ 2 := by simp only [e]; field_simp [hg₂]; ring
        rw [h1, ← hg₃_sq]; field_simp [hg₂]
      have he_cube : 8 * e ^ 3 = g₃ := by
        have h2 : 4 * e ^ 2 = g₂ / 3 := by linear_combination he_sq / 3
        rw [show 8 * e ^ 3 = (2 * e) * (4 * e ^ 2) by ring, h2]; simp only [e]; field_simp [hg₂]
      have he_ne : e ≠ 0 := fun h0 ↦
        hg₂ (by rw [h0, zero_pow two_ne_zero, mul_zero] at he_sq; exact he_sq.symm)
      set k : ℂ := exp (log (3 * e) / 2)
      have hk_sq : k ^ 2 = 3 * e := by
        rw [← exp_natCast_mul, show (2 : ℕ) * (log (3 * e) / 2) = log (3 * e) by ring,
          exp_log (mul_ne_zero (by norm_num) he_ne)]
      have hk : k ≠ 0 := fun h0 ↦
        mul_ne_zero (by norm_num) he_ne (hk_sq.symm.trans (by rw [h0, zero_pow two_ne_zero]))
      have hk4 : 4 / 3 * k ^ 4 = g₂ := by
        calc 4 / 3 * k ^ 4 = 4 / 3 * (k ^ 2) ^ 2 := by ring
          _ = 12 * e ^ 2 := by rw [hk_sq]; ring
          _ = g₂ := he_sq
      have hk6 : 8 / 27 * k ^ 6 = g₃ := by
        calc 8 / 27 * k ^ 6 = 8 / 27 * (k ^ 2) ^ 3 := by ring
          _ = 8 * e ^ 3 := by rw [hk_sq]; ring
          _ = g₃ := he_cube
      let f₀ : ℂ → ℂ := fun z ↦ sin (k * z)
      have hf₀_diff : Differentiable ℂ f₀ := differentiable_sin.comp (differentiable_id.const_mul k)
      have hkmul (w : ℂ) : HasDerivAt (fun t : ℂ ↦ k * t) k w := by
        simpa only [mul_one] using (hasDerivAt_id' w).const_mul k
      have hsin_d (w : ℂ) : HasDerivAt (fun t ↦ sin (k * t)) (k * cos (k * w)) w := by
        have h := (hasDerivAt_sin (k * w)).comp w (hkmul w)
        change HasDerivAt (fun t ↦ sin (k * t)) (cos (k * w) * k) w at h
        rw [show cos (k * w) * k = k * cos (k * w) by ring] at h; exact h
      have hcos_d (w : ℂ) : HasDerivAt (fun t ↦ cos (k * t)) (-k * sin (k * w)) w := by
        have h := (hasDerivAt_cos (k * w)).comp w (hkmul w)
        change HasDerivAt (fun t ↦ cos (k * t)) (-sin (k * w) * k) w at h
        rw [show -sin (k * w) * k = -k * sin (k * w) by ring] at h; exact h
      have hdf₀_0 : deriv f₀ 0 ≠ 0 := by rw [(hsin_d 0).deriv]; simp [hk]
      let u₀ : ℂ → ℂ := fun z ↦ dslope sin 0 (k * z)
      have hu₀_an : ∀ t, AnalyticAt ℂ u₀ t := fun t ↦
        ((differentiable_sin.analyticAt _).dslope 0).comp (by fun_prop)
      have hu₀0 : u₀ 0 = 1 := by simp [u₀, deriv_sin]
      have hu₀_even : ∀ z, u₀ (-z) = u₀ z := fun z ↦ by
        by_cases hz : z = 0
        · simp [hz]
        · have hkz := mul_ne_zero hk hz
          simp only [u₀, mul_neg, dslope_of_ne _ (neg_ne_zero.mpr hkz),
            dslope_of_ne _ hkz, slope_def_field, sin_zero, sub_zero, sin_neg, neg_div_neg_eq]
      have hfac_sin : ∀ z, sin (k * z) = k * z * u₀ z := fun z ↦ by
        simpa [u₀, sin_zero, mul_assoc] using (sub_smul_dslope sin 0 (k * z)).symm
      have hu₀_2 : iteratedDeriv 2 u₀ 0 = -k ^ 2 / 3 := by
        have h3_sin : iteratedDeriv 3 f₀ 0 = -k ^ 3 := by
          have hd1 : deriv f₀ = fun w ↦ k * cos (k * w) := funext fun w ↦ (hsin_d w).deriv
          have hd2 : deriv (deriv f₀) = fun w ↦ -(k ^ 2 * sin (k * w)) := by
            ext w; rw [hd1, ((hcos_d w).const_mul k).deriv]; ring
          rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd2]
          simp only [← neg_mul]
          rw [((hsin_d 0).const_mul (-(k ^ 2))).deriv]; simp; ring
        have h3_mul :
            iteratedDeriv 3 (id * (fun z ↦ k * u₀ z)) 0 = 3 * k * iteratedDeriv 2 u₀ 0 := by
          rw [iteratedDeriv_mul analyticAt_id.contDiffAt
              (analyticAt_const.fun_mul (hu₀_an 0)).contDiffAt, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.range_zero, Finset.sum_empty]
          simp [iteratedDeriv_id, iteratedDeriv_const_mul_field]; ring
        rw [show id * (fun z ↦ k * u₀ z) = f₀ from by
          ext z; simp only [f₀, Pi.mul_apply, id_eq, hfac_sin z]; ring, h3_sin] at h3_mul
        linear_combination -mul_left_cancel₀ hk
          (show k * (-k ^ 2) = k * (3 * iteratedDeriv 2 u₀ 0) by linear_combination h3_mul) / 3
      let P₀ : ℂ → ℂ := fun z ↦ k ^ 2 / sin (k * z) ^ 2 - k ^ 2 / 3
      let y₀ : ℂ → ℂ := fun z ↦ (u₀ z ^ 2)⁻¹ - (k ^ 2 / 3) * z ^ 2
      have hy₀_an : AnalyticAt ℂ y₀ 0 :=
        (((hu₀_an 0).pow 2).inv (by simp [hu₀0])).sub
          (analyticAt_const.fun_mul (analyticAt_id.fun_pow 2))
      have hy₀_2 : iteratedDeriv 2 y₀ 0 = 0 := by
        dsimp only [y₀]
        have h1 : ContDiffAt ℂ 2 (fun z ↦ (u₀ z ^ 2)⁻¹) 0 :=
          (((hu₀_an 0).fun_pow 2).inv (by simp [hu₀0])).contDiffAt
        have h2 : ContDiffAt ℂ 2 (fun z : ℂ ↦ (k ^ 2 / 3) * z ^ 2) 0 :=
          (by fun_prop : AnalyticAt ℂ (fun z : ℂ ↦ (k ^ 2 / 3) * z ^ 2) 0).contDiffAt
        rw [iteratedDeriv_fun_sub h1 h2, iteratedDeriv_two_inv_sq_zero (hu₀_an 0) hu₀0 hu₀_even,
          hu₀_2, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
        simp; ring
      have hev_sin_ne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), sin (k * z) ≠ 0 := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds ((hu₀_an 0).continuousAt.eventually_ne
          (y := (0 : ℂ)) (by simp [hu₀0])), self_mem_nhdsWithin] with z hzu hnz
        rw [hfac_sin z]; exact mul_ne_zero (mul_ne_zero hk hnz) hzu
      have hP₀y : ∀ᶠ z in 𝓝[≠] (0 : ℂ), P₀ z = y₀ z / z ^ 2 := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds ((hu₀_an 0).continuousAt.eventually_ne
          (y := (0 : ℂ)) (by simp [hu₀0])), self_mem_nhdsWithin] with z hzu hnz
        dsimp only [P₀, y₀]
        rw [hfac_sin z, sub_div, inv_eq_one_div, div_div,
          mul_div_cancel_right₀ _ (pow_ne_zero 2 hnz), mul_pow, mul_pow]
        field_simp [hk, hnz, hzu]
      have hP₀_deriv1 : ∀ z : ℂ, sin (k * z) ≠ 0 →
          HasDerivAt P₀ (-2 * k ^ 3 * cos (k * z) / sin (k * z) ^ 3) z := fun z hs ↦ by
        convert ((hasDerivAt_const z (k ^ 2)).fun_div ((hsin_d z).fun_pow 2)
          (pow_ne_zero 2 hs)).sub_const (k ^ 2 / 3) using 1
        field_simp [hs]; ring
      have hcos_sq (z : ℂ) : cos (k * z) ^ 2 = 1 - sin (k * z) ^ 2 :=
        eq_sub_of_add_eq' (sin_sq_add_cos_sq (k * z))
      have hP₀_ODE1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), deriv (deriv P₀) z = 6 * P₀ z ^ 2 - g₂ / 2 := by
        obtain ⟨U, hU_eq, hU_open, h0U⟩ := eventually_nhds_iff.mp
          (eventually_nhdsWithin_iff.mp hev_sin_ne)
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hU_open.mem_nhds h0U),
          self_mem_nhdsWithin] with z hzU hnz
        have hs := hU_eq z hzU hnz
        have hev_d : deriv P₀ =ᶠ[𝓝 z] fun w ↦ -2 * k ^ 3 * cos (k * w) / sin (k * w) ^ 3 := by
          filter_upwards [hU_open.mem_nhds hzU, isOpen_compl_singleton.mem_nhds hnz] with w hw hwnz
          exact (hP₀_deriv1 w (hU_eq w hw hwnz)).deriv
        have hq := ((hcos_d z).const_mul (-2 * k ^ 3)).fun_div ((hsin_d z).fun_pow 3)
          (pow_ne_zero 3 hs)
        rw [hev_d.deriv_eq, hq.deriv, ← hk4]; dsimp only [P₀]; field_simp [hs]; rw [hcos_sq z]; ring
      have hP₀_ODE2 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), deriv P₀ z ^ 2 = 4 * P₀ z ^ 3 - g₂ * P₀ z - g₃ := by
        filter_upwards [hev_sin_ne] with z hs
        rw [(hP₀_deriv1 z hs).deriv, ← hk4, ← hk6]; dsimp only [P₀]; field_simp [hs]
        rw [hcos_sq z]; ring
      have hy₀_coeffs := laurent_even_coeffs_of_ode hy₀_an
        (Eventually.of_forall fun z ↦ by simp [y₀, hu₀_even]) (by simp [y₀, hu₀0]) hy₀_2
        hP₀y hP₀_ODE1 hP₀_ODE2
      have hPP₀ := eventuallyEq_of_weierstrass_ode hR_an hy₀_an hR0 (by simp [y₀, hu₀0])
        (fun m hm ↦ (hR_coeffs m hm).trans (hy₀_coeffs m hm).symm) hPR hP₀y hP_ODE1 hP₀_ODE1
      have hf₀_log : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
          deriv (fun w ↦ deriv f₀ w / f₀ w) z = -P₀ z - k ^ 2 / 3 := by
        obtain ⟨U, hU_eq, hU_open, h0U⟩ := eventually_nhds_iff.mp
          (eventually_nhdsWithin_iff.mp hev_sin_ne)
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hU_open.mem_nhds h0U),
          self_mem_nhdsWithin] with z hzU hnz
        have hs := hU_eq z hzU hnz
        have hev_log : (fun w ↦ deriv f₀ w / f₀ w) =ᶠ[𝓝 z]
            fun w ↦ k * cos (k * w) / sin (k * w) := by
          filter_upwards [hU_open.mem_nhds hzU] with w _; dsimp only [f₀]; rw [(hsin_d w).deriv]
        have hq := ((hcos_d z).const_mul k).fun_div (hsin_d z) hs
        rw [hev_log.deriv_eq, hq.deriv]; dsimp only [P₀]; field_simp [hs]; rw [hcos_sq z]; ring
      have hlog_eq : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
          deriv (fun w ↦ deriv g w / g w) z - deriv (fun w ↦ deriv f₀ w / f₀ w) z =
            c₀ + k ^ 2 / 3 := by
        filter_upwards [hP_logDeriv, hf₀_log, hPP₀] with z h1 h2 h3
        have h1' : deriv (fun w ↦ deriv g w / g w) z = c₀ - P z := by rw [h1]; ring
        have h3' : P z = P₀ z := h3
        rw [h1', h3', h2]; ring
      obtain ⟨C₀, c, hC₀, hg_f₀⟩ := eq_const_mul_exp_sq_of_logDeriv_deriv_eq hg.differentiable
        hg.map_zero hdg hg.map_neg hf₀_diff (by simp [f₀]) hdf₀_0
        (fun z ↦ by simp [f₀, mul_neg]) hlog_eq
      refine ⟨deriv f 0 * C₀, c, k, mul_ne_zero hdf0 hC₀, hk, Or.inr (Or.inl fun z ↦ ?_)⟩
      rw [show f z = deriv f 0 * g z by rw [hg_eq, mul_div_cancel₀ _ hdf0], hg_f₀ z]
      dsimp only [f₀]; ring
    · have hg₂0 : g₂ = 0 := not_not.mp hg₂
      have hg₃0 : g₃ = 0 := by
        have h' : g₂ ^ 3 - 27 * g₃ ^ 2 = 0 := not_not.mp hΔ
        rw [hg₂0, zero_pow (by norm_num), zero_sub] at h'
        exact sq_eq_zero_iff.mp
          ((mul_eq_zero.mp (by linear_combination -h' : (27 : ℂ) * g₃ ^ 2 = 0)).resolve_left
            (by norm_num))
      let P₀ : ℂ → ℂ := fun z ↦ 1 / z ^ 2
      let y₀ : ℂ → ℂ := fun _ ↦ 1
      have hP₀_ODE1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), deriv (deriv P₀) z = 6 * P₀ z ^ 2 - g₂ / 2 := by
        filter_upwards [self_mem_nhdsWithin] with z (hnz : z ≠ 0)
        have hd1 : deriv P₀ =ᶠ[𝓝 z] fun w : ℂ ↦ -2 / w ^ 3 := by
          filter_upwards [isOpen_compl_singleton.mem_nhds hnz] with w (hwnz : w ≠ 0)
          have hq : HasDerivAt P₀ (-2 / w ^ 3) w := by
            convert (hasDerivAt_const w (1 : ℂ)).fun_div ((hasDerivAt_id' w).fun_pow 2)
              (pow_ne_zero 2 hwnz) using 1
            field_simp [hwnz]; ring
          exact hq.deriv
        have hq2 : HasDerivAt (fun w : ℂ ↦ -2 / w ^ 3) (6 / z ^ 4) z := by
          convert (hasDerivAt_const z (-2 : ℂ)).fun_div ((hasDerivAt_id' z).fun_pow 3)
            (pow_ne_zero 3 hnz) using 1
          field_simp [hnz]; ring
        rw [hd1.deriv_eq, hq2.deriv, hg₂0]; dsimp only [P₀]; field_simp [hnz]; ring
      have hcoeff : ∀ k < 7, iteratedDeriv k R 0 = iteratedDeriv k y₀ 0 := fun k hk ↦ by
        rw [hR_coeffs k hk, hg₂0, hg₃0]
        interval_cases k <;> simp [y₀, iteratedDeriv_const]
      have hPP₀ := eventuallyEq_of_weierstrass_ode hR_an analyticAt_const hR0 rfl hcoeff hPR
        (Eventually.of_forall fun _ ↦ rfl) hP_ODE1 hP₀_ODE1
      have hf₀_log : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
          deriv (fun w ↦ deriv (id : ℂ → ℂ) w / id w) z = -P₀ z := by
        filter_upwards [self_mem_nhdsWithin] with z (hnz : z ≠ 0)
        have hev : (fun w ↦ deriv (id : ℂ → ℂ) w / id w) =ᶠ[𝓝 z] fun w : ℂ ↦ w⁻¹ :=
          Eventually.of_forall fun w ↦ by simp
        have hq : HasDerivAt (fun w : ℂ ↦ w⁻¹) (-(z ^ 2)⁻¹) z := by
          convert (hasDerivAt_id' z).fun_inv hnz using 1
          ring
        rw [hev.deriv_eq, hq.deriv]; dsimp only [P₀]; ring
      have hlog_eq : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
          deriv (fun w ↦ deriv g w / g w) z -
            deriv (fun w ↦ deriv (id : ℂ → ℂ) w / id w) z = c₀ := by
        filter_upwards [hP_logDeriv, hf₀_log, hPP₀] with z h1 h2 h3
        have h1' : deriv (fun w ↦ deriv g w / g w) z = c₀ - P z := by rw [h1]; ring
        have h3' : P z = P₀ z := h3
        rw [h1', h3', h2]; ring
      obtain ⟨C₀, c, hC₀, hg_f₀⟩ := eq_const_mul_exp_sq_of_logDeriv_deriv_eq hg.differentiable
        hg.map_zero hdg hg.map_neg differentiable_id rfl (by simp) (fun _ ↦ rfl) hlog_eq
      refine ⟨deriv f 0 * C₀, c, 1, mul_ne_zero hdf0 hC₀, one_ne_zero, Or.inr (Or.inr fun z ↦ ?_)⟩
      rw [show f z = deriv f 0 * g z by rw [hg_eq, mul_div_cancel₀ _ hdf0], hg_f₀ z]
      dsimp only [id_eq]; ring

end Classification

end Complex
