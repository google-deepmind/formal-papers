/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.ImaginaryTransformExt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.Identities
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Addition.Basic

/-!
# Complex Addition Theorems, Period-Lattice Injectivity, and Four-Point Coplanarity

This module establishes the global analytic and algebraic identities for the complex Jacobi
elliptic functions `JacobiElliptic.complexSn`, `JacobiElliptic.complexCn`, and
`JacobiElliptic.complexDn` from
`PaperLib.Analysis.SpecialFunctions.JacobiElliptic.ImaginaryTransformExt`, and bridges them
onto the canonical carrier `JacobiElliptic.complexJacobiSn`, `JacobiElliptic.complexJacobiCn`,
and `JacobiElliptic.complexJacobiDn` from
`PaperLib.Analysis.SpecialFunctions.JacobiElliptic.ThetaQuotients`.

## Main declarations

* `Complex.eq_zero_of_differentiableOn_compl_countable_of_real`: identity principle from the
  real axis off a closed countable exceptional set in $\mathbb{C}$.
* `JacobiElliptic.complexSn_add`, `JacobiElliptic.complexCn_add`, `JacobiElliptic.complexDn_add`,
  and `JacobiElliptic.complexJacobiSn_add`, `JacobiElliptic.complexJacobiCn_add`,
  `JacobiElliptic.complexJacobiDn_add`: complex addition theorems for $\mathrm{sn}$,
  $\mathrm{cn}$, and $\mathrm{dn}$ away from poles and denominator zeros.
* `JacobiElliptic.complexSn_cn_dn_eq_iff` and `JacobiElliptic.complexJacobiSn_cn_dn_eq_iff`:
  period-lattice injectivity asserting that $(\mathrm{sn}, \mathrm{cn}, \mathrm{dn})$ takes equal
  values at non-poles $z, w \in \mathbb{C}$ if and only if
  $z - w \in 4 K \mathbb{Z} + 4 K' i \mathbb{Z}$.
* `JacobiElliptic.det_complex_four_point_eq_zero` and
  `JacobiElliptic.det_complexJacobi_four_point_eq_zero`: four-point coplanarity determinant
  asserting that for any four non-poles $z_1, z_2, z_3, z_4 \in \mathbb{C}$ summing to $0$, the
  affine points $(\mathrm{cn}(z_j, k), \mathrm{sn}(z_j, k), \mathrm{dn}(z_j, k)) \in \mathbb{C}^3$
  are coplanar.

## References

* Nina Smeenk, *Geometry of the discrete time Euler top and related 3-dimensional birational
  maps*, arXiv:2206.12003 (2022) (source licensed under CC BY 4.0).
-/

public section

/-! ### Identity Principle off a Closed Countable Set -/

namespace Complex

open scoped Topology

/-- Identity principle from the real line off a closed countable exceptional set `S ⊆ ℂ`:
a function holomorphic on `Sᶜ` that vanishes on `ℝ \ S` vanishes identically on `Sᶜ`. -/
theorem eq_zero_of_differentiableOn_compl_countable_of_real {S : Set ℂ} (hS : S.Countable)
    (hopen : IsOpen Sᶜ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Sᶜ)
    (hreal : ∀ x : ℝ, (x : ℂ) ∉ S → f (x : ℂ) = 0) {z : ℂ} (hz : z ∉ S) : f z = 0 := by
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num
  have hconn : IsConnected Sᶜ := hS.isConnected_compl_of_one_lt_rank hrank
  have han : AnalyticOnNhd ℂ f Sᶜ := (Complex.analyticOnNhd_iff_differentiableOn hopen).mpr hf
  let T : Set ℝ := (fun x : ℝ ↦ (x : ℂ)) ⁻¹' S
  have hT : T.Countable := hS.preimage Complex.ofReal_injective
  obtain ⟨x₀, hx₀⟩ : Tᶜ.Nonempty := (hT.dense_compl ℝ).nonempty
  have hfreq : ∃ᶠ w in 𝓝[≠] (x₀ : ℂ), f w = 0 := by
    rw [Filter.Frequently, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    rintro ⟨ε, hε, hball⟩
    have hT' : (T ∪ {x₀}).Countable := hT.union (Set.countable_singleton x₀)
    obtain ⟨x, hxball, hxcompl⟩ :=
      (hT'.dense_compl ℝ).inter_open_nonempty (Metric.ball x₀ ε) Metric.isOpen_ball
        ⟨x₀, Metric.mem_ball_self hε⟩
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, not_or] at hxcompl
    have hdist : dist (x : ℂ) (x₀ : ℂ) < ε := by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm]
      exact Metric.mem_ball.mp hxball
    exact hball hdist (Complex.ofReal_injective.ne hxcompl.2) (hreal x hxcompl.1)
  exact han.eqOn_zero_of_preconnected_of_frequently_eq_zero hconn.isPreconnected hx₀ hfreq hz

end Complex

namespace JacobiElliptic

open Complex
open scoped Topology

/-! ### Complex Addition Theorems -/

private lemma countable_pole_union_translate {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    (a : ℂ) :
    ({z : ℂ | IsComplexPole k z} ∪ {z : ℂ | IsComplexPole k (z + a)}).Countable :=
  (countable_setOf_isComplexPole hk0 hk1).union
    ((countable_setOf_isComplexPole hk0 hk1).preimage (add_left_injective a))

private lemma isOpen_compl_pole_union_translate (k : ℝ) (a : ℂ) :
    IsOpen ({z : ℂ | IsComplexPole k z} ∪ {z : ℂ | IsComplexPole k (z + a)})ᶜ := by
  have h1 := isOpen_setOf_not_isComplexPole k
  have h2 : IsOpen {z : ℂ | ¬ IsComplexPole k (z + a)} :=
    h1.preimage (f := fun z : ℂ ↦ z + a) (continuous_id.add continuous_const)
  convert h1.inter h2 using 1
  ext z; simp

private lemma eq_zero_of_two_vars_real {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    {F : ℂ → ℂ → ℂ}
    (hd1 : ∀ (y : ℝ) (t : ℂ), ¬ IsComplexPole k t → ¬ IsComplexPole k (t + (y : ℂ)) →
      DifferentiableAt ℂ (fun q ↦ F q (y : ℂ)) t)
    (hd2 : ∀ (z t : ℂ), ¬ IsComplexPole k z → ¬ IsComplexPole k t → ¬ IsComplexPole k (z + t) →
      DifferentiableAt ℂ (fun q ↦ F z q) t)
    (hreal : ∀ x y : ℝ, F (x : ℂ) (y : ℂ) = 0)
    {z w : ℂ} (hz : ¬ IsComplexPole k z) (hw : ¬ IsComplexPole k w)
    (hzw : ¬ IsComplexPole k (z + w)) : F z w = 0 := by
  have hstep1 : ∀ (y : ℝ) (u : ℂ), ¬ IsComplexPole k u → ¬ IsComplexPole k (u + (y : ℂ)) →
      F u (y : ℂ) = 0 := fun y u hu huy ↦
    Complex.eq_zero_of_differentiableOn_compl_countable_of_real (f := fun q ↦ F q (y : ℂ))
      (countable_pole_union_translate hk0 hk1 (y : ℂ))
      (isOpen_compl_pole_union_translate k (y : ℂ))
      (fun t ht ↦ by
        simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or] at ht
        exact (hd1 y t ht.1 ht.2).differentiableWithinAt)
      (fun x _ ↦ hreal x y)
      (by simp only [Set.mem_union, Set.mem_ofPred_eq, not_or]; exact ⟨hu, huy⟩)
  refine Complex.eq_zero_of_differentiableOn_compl_countable_of_real (f := fun q ↦ F z q)
    (countable_pole_union_translate hk0 hk1 z) (isOpen_compl_pole_union_translate k z)
    (fun t ht ↦ by
      simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or] at ht
      exact (hd2 z t hz ht.1 (by simpa only [add_comm] using ht.2)).differentiableWithinAt)
    (fun y hy ↦ by
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hy
      exact hstep1 y z hz (by simpa only [add_comm] using hy.2))
    (by simp only [Set.mem_union, Set.mem_ofPred_eq, not_or]
        exact ⟨hw, by simpa only [add_comm] using hzw⟩)

/-- Complex addition theorem for `JacobiElliptic.complexSn`. -/
theorem complexSn_add {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) {z w : ℂ}
    (hz : ¬ IsComplexPole k z) (hw : ¬ IsComplexPole k w) (hzw : ¬ IsComplexPole k (z + w))
    (hden : 1 - (k : ℂ) ^ 2 * complexSn k z ^ 2 * complexSn k w ^ 2 ≠ 0) :
    complexSn k (z + w) =
      (complexSn k z * complexCn k w * complexDn k w +
        complexSn k w * complexCn k z * complexDn k z) /
        (1 - (k : ℂ) ^ 2 * complexSn k z ^ 2 * complexSn k w ^ 2) := by
  refine eq_div_of_mul_eq hden (sub_eq_zero.mp ?_)
  refine eq_zero_of_two_vars_real hk0 hk1
    (F := fun u v ↦ complexSn k (u + v) *
        (1 - (k : ℂ) ^ 2 * complexSn k u ^ 2 * complexSn k v ^ 2) -
      (complexSn k u * complexCn k v * complexDn k v +
        complexSn k v * complexCn k u * complexDn k u))
    ?_ ?_ ?_ hz hw hzw
  · intro y t ht hty
    have hsn := (hasDerivAt_complexSn hk0 hk1 ht).differentiableAt
    have hcn := (hasDerivAt_complexCn hk0 hk1 ht).differentiableAt
    have hdn := (hasDerivAt_complexDn hk0 hk1 ht).differentiableAt
    have hadd := (hasDerivAt_complexSn hk0 hk1 hty).differentiableAt.comp t
      (differentiableAt_id.add (differentiableAt_const _))
    exact (hadd.mul ((differentiableAt_const _).sub
      (((differentiableAt_const _).mul (hsn.pow 2)).mul (differentiableAt_const _)))).sub
      (((hsn.mul (differentiableAt_const _)).mul (differentiableAt_const _)).add
        (((differentiableAt_const _).mul hcn).mul hdn))
  · intro u t _ ht hut
    have hsn := (hasDerivAt_complexSn hk0 hk1 ht).differentiableAt
    have hcn := (hasDerivAt_complexCn hk0 hk1 ht).differentiableAt
    have hdn := (hasDerivAt_complexDn hk0 hk1 ht).differentiableAt
    have hadd := (hasDerivAt_complexSn hk0 hk1 hut).differentiableAt.comp t
      ((differentiableAt_const _).add differentiableAt_id)
    exact (hadd.mul ((differentiableAt_const _).sub
      ((differentiableAt_const _).mul (hsn.pow 2)))).sub
      ((((differentiableAt_const _).mul hcn).mul hdn).add
        ((hsn.mul (differentiableAt_const _)).mul (differentiableAt_const _)))
  · intro x y
    have hpos := TauCeti.Real.one_sub_sq_mul_jacobiSn_sq_mul_jacobiSn_sq_pos hk1 x y
    have hmul : TauCeti.Real.jacobiSn k (x + y) *
        (1 - k ^ 2 * TauCeti.Real.jacobiSn k x ^ 2 * TauCeti.Real.jacobiSn k y ^ 2) =
        TauCeti.Real.jacobiSn k x * TauCeti.Real.jacobiCn k y * TauCeti.Real.jacobiDn k y +
        TauCeti.Real.jacobiSn k y * TauCeti.Real.jacobiCn k x * TauCeti.Real.jacobiDn k x := by
      rw [TauCeti.Real.jacobiSn_add hk1 x y, div_mul_cancel₀ _ hpos.ne']
    rw [← Complex.ofReal_add, complexSn_ofReal, complexSn_ofReal, complexSn_ofReal,
      complexCn_ofReal, complexCn_ofReal, complexDn_ofReal, complexDn_ofReal]
    exact_mod_cast sub_eq_zero.mpr hmul

/-- Complex addition theorem for `JacobiElliptic.complexCn`. -/
theorem complexCn_add {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) {z w : ℂ}
    (hz : ¬ IsComplexPole k z) (hw : ¬ IsComplexPole k w) (hzw : ¬ IsComplexPole k (z + w))
    (hden : 1 - (k : ℂ) ^ 2 * complexSn k z ^ 2 * complexSn k w ^ 2 ≠ 0) :
    complexCn k (z + w) =
      (complexCn k z * complexCn k w -
        complexSn k z * complexDn k z * complexSn k w * complexDn k w) /
        (1 - (k : ℂ) ^ 2 * complexSn k z ^ 2 * complexSn k w ^ 2) := by
  refine eq_div_of_mul_eq hden (sub_eq_zero.mp ?_)
  refine eq_zero_of_two_vars_real hk0 hk1
    (F := fun u v ↦ complexCn k (u + v) *
        (1 - (k : ℂ) ^ 2 * complexSn k u ^ 2 * complexSn k v ^ 2) -
      (complexCn k u * complexCn k v -
        complexSn k u * complexDn k u * complexSn k v * complexDn k v))
    ?_ ?_ ?_ hz hw hzw
  · intro y t ht hty
    have hsn := (hasDerivAt_complexSn hk0 hk1 ht).differentiableAt
    have hcn := (hasDerivAt_complexCn hk0 hk1 ht).differentiableAt
    have hdn := (hasDerivAt_complexDn hk0 hk1 ht).differentiableAt
    have hadd := (hasDerivAt_complexCn hk0 hk1 hty).differentiableAt.comp t
      (differentiableAt_id.add (differentiableAt_const _))
    exact (hadd.mul ((differentiableAt_const _).sub
      (((differentiableAt_const _).mul (hsn.pow 2)).mul (differentiableAt_const _)))).sub
      ((hcn.mul (differentiableAt_const _)).sub
        (((hsn.mul hdn).mul (differentiableAt_const _)).mul (differentiableAt_const _)))
  · intro u t _ ht hut
    have hsn := (hasDerivAt_complexSn hk0 hk1 ht).differentiableAt
    have hcn := (hasDerivAt_complexCn hk0 hk1 ht).differentiableAt
    have hdn := (hasDerivAt_complexDn hk0 hk1 ht).differentiableAt
    have hadd := (hasDerivAt_complexCn hk0 hk1 hut).differentiableAt.comp t
      ((differentiableAt_const _).add differentiableAt_id)
    exact (hadd.mul ((differentiableAt_const _).sub
      ((differentiableAt_const _).mul (hsn.pow 2)))).sub
      (((differentiableAt_const _).mul hcn).sub (((differentiableAt_const _).mul hsn).mul hdn))
  · intro x y
    have hpos := TauCeti.Real.one_sub_sq_mul_jacobiSn_sq_mul_jacobiSn_sq_pos hk1 x y
    have hmul : TauCeti.Real.jacobiCn k (x + y) *
        (1 - k ^ 2 * TauCeti.Real.jacobiSn k x ^ 2 * TauCeti.Real.jacobiSn k y ^ 2) =
        TauCeti.Real.jacobiCn k x * TauCeti.Real.jacobiCn k y -
        TauCeti.Real.jacobiSn k x * TauCeti.Real.jacobiDn k x *
          TauCeti.Real.jacobiSn k y * TauCeti.Real.jacobiDn k y := by
      rw [TauCeti.Real.jacobiCn_add hk1 x y, div_mul_cancel₀ _ hpos.ne']
    rw [← Complex.ofReal_add, complexCn_ofReal, complexCn_ofReal, complexCn_ofReal,
      complexSn_ofReal, complexSn_ofReal, complexDn_ofReal, complexDn_ofReal]
    exact_mod_cast sub_eq_zero.mpr hmul

/-- Complex addition theorem for `JacobiElliptic.complexDn`. -/
theorem complexDn_add {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) {z w : ℂ}
    (hz : ¬ IsComplexPole k z) (hw : ¬ IsComplexPole k w) (hzw : ¬ IsComplexPole k (z + w))
    (hden : 1 - (k : ℂ) ^ 2 * complexSn k z ^ 2 * complexSn k w ^ 2 ≠ 0) :
    complexDn k (z + w) =
      (complexDn k z * complexDn k w -
        (k : ℂ) ^ 2 * complexSn k z * complexCn k z * complexSn k w * complexCn k w) /
        (1 - (k : ℂ) ^ 2 * complexSn k z ^ 2 * complexSn k w ^ 2) := by
  refine eq_div_of_mul_eq hden (sub_eq_zero.mp ?_)
  refine eq_zero_of_two_vars_real hk0 hk1
    (F := fun u v ↦ complexDn k (u + v) *
        (1 - (k : ℂ) ^ 2 * complexSn k u ^ 2 * complexSn k v ^ 2) -
      (complexDn k u * complexDn k v -
        (k : ℂ) ^ 2 * complexSn k u * complexCn k u * complexSn k v * complexCn k v))
    ?_ ?_ ?_ hz hw hzw
  · intro y t ht hty
    have hsn := (hasDerivAt_complexSn hk0 hk1 ht).differentiableAt
    have hcn := (hasDerivAt_complexCn hk0 hk1 ht).differentiableAt
    have hdn := (hasDerivAt_complexDn hk0 hk1 ht).differentiableAt
    have hadd := (hasDerivAt_complexDn hk0 hk1 hty).differentiableAt.comp t
      (differentiableAt_id.add (differentiableAt_const _))
    exact (hadd.mul ((differentiableAt_const _).sub
      (((differentiableAt_const _).mul (hsn.pow 2)).mul (differentiableAt_const _)))).sub
      ((hdn.mul (differentiableAt_const _)).sub
        (((((differentiableAt_const _).mul hsn).mul hcn).mul (differentiableAt_const _)).mul
          (differentiableAt_const _)))
  · intro u t _ ht hut
    have hsn := (hasDerivAt_complexSn hk0 hk1 ht).differentiableAt
    have hcn := (hasDerivAt_complexCn hk0 hk1 ht).differentiableAt
    have hdn := (hasDerivAt_complexDn hk0 hk1 ht).differentiableAt
    have hadd := (hasDerivAt_complexDn hk0 hk1 hut).differentiableAt.comp t
      ((differentiableAt_const _).add differentiableAt_id)
    exact (hadd.mul ((differentiableAt_const _).sub
      ((differentiableAt_const _).mul (hsn.pow 2)))).sub
      (((differentiableAt_const _).mul hdn).sub (((differentiableAt_const _).mul hsn).mul hcn))
  · intro x y
    have hpos := TauCeti.Real.one_sub_sq_mul_jacobiSn_sq_mul_jacobiSn_sq_pos hk1 x y
    have hmul : TauCeti.Real.jacobiDn k (x + y) *
        (1 - k ^ 2 * TauCeti.Real.jacobiSn k x ^ 2 * TauCeti.Real.jacobiSn k y ^ 2) =
        TauCeti.Real.jacobiDn k x * TauCeti.Real.jacobiDn k y -
        k ^ 2 * TauCeti.Real.jacobiSn k x * TauCeti.Real.jacobiCn k x *
          TauCeti.Real.jacobiSn k y * TauCeti.Real.jacobiCn k y := by
      rw [TauCeti.Real.jacobiDn_add hk1 x y, div_mul_cancel₀ _ hpos.ne']
    rw [← Complex.ofReal_add, complexDn_ofReal, complexDn_ofReal, complexDn_ofReal,
      complexSn_ofReal, complexSn_ofReal, complexCn_ofReal, complexCn_ofReal]
    exact_mod_cast sub_eq_zero.mpr hmul

/-! ### Period-Lattice Injectivity -/

private lemma complexCn_real_eq_one_iff {k : ℝ} (hk1 : k ^ 2 < 1) (x : ℝ) :
    TauCeti.Real.jacobiCn k x = 1 ↔ ∃ m : ℤ, x = 4 * (m : ℝ) * TauCeti.Real.legendreK k := by
  rw [TauCeti.Real.jacobiCn_def, Real.cos_eq_one_iff]
  constructor
  · rintro ⟨m, hm⟩
    rw [show (m : ℝ) * (2 * Real.pi) = ((2 * m : ℤ) : ℝ) * Real.pi by push_cast; ring] at hm
    have h1 := (TauCeti.Real.jacobiAm_eq_iff hk1).mp hm.symm
    rw [TauCeti.Real.legendreF_int_mul_pi k (2 * m)] at h1
    exact ⟨m, by push_cast at h1; linarith⟩
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    rw [show (m : ℝ) * (2 * Real.pi) = ((2 * m : ℤ) : ℝ) * Real.pi by push_cast; ring]
    refine ((TauCeti.Real.jacobiAm_eq_iff hk1).mpr ?_).symm
    rw [TauCeti.Real.legendreF_int_mul_pi k (2 * m)]; push_cast; ring

private lemma complexSn_cn_dn_eq_zero_one_one {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    {z : ℂ} (hz : ¬ IsComplexPole k z)
    (hsn : complexSn k z = 0) (hcn : complexCn k z = 1) (hdn : complexDn k z = 1) :
    ∃ m n : ℤ,
      z = ((4 * (m : ℝ) * TauCeti.Real.legendreK k : ℝ) : ℂ) +
        ((4 * (n : ℝ) * TauCeti.Real.legendreK √(1 - k ^ 2) : ℝ) : ℂ) * I := by
  have hk' : √(1 - k ^ 2) ^ 2 < 1 := by rw [Real.sq_sqrt (by linarith)]; linarith
  rw [isComplexPole_iff_den_eq_zero] at hz
  set s := TauCeti.Real.jacobiSn k z.re
  set c := TauCeti.Real.jacobiCn k z.re
  set d := TauCeti.Real.jacobiDn k z.re
  set s₁ := TauCeti.Real.jacobiSn √(1 - k ^ 2) z.im
  set c₁ := TauCeti.Real.jacobiCn √(1 - k ^ 2) z.im
  set d₁ := TauCeti.Real.jacobiDn √(1 - k ^ 2) z.im
  have hd_pos : 0 < d := TauCeti.Real.jacobiDn_pos hk1 z.re
  have hd1_pos : 0 < d₁ := TauCeti.Real.jacobiDn_pos hk' z.im
  have hsn_num : ((s * d₁ : ℝ) : ℂ) + ((c * d * s₁ * c₁ : ℝ) : ℂ) * I = 0 := by
    rw [complexSn_def, div_eq_zero_iff] at hsn
    exact hsn.resolve_right (Complex.ofReal_ne_zero.mpr hz)
  have hs0 : s = 0 :=
    (mul_eq_zero.mp (by simpa using congrArg Complex.re hsn_num)).resolve_right hd1_pos.ne'
  have hD_eq : complexDen k z = c₁ ^ 2 := by
    rw [complexDen_def]; change c₁ ^ 2 + k ^ 2 * s ^ 2 * s₁ ^ 2 = c₁ ^ 2; rw [hs0]; ring
  have hc1_ne : c₁ ≠ 0 := fun hc10 ↦ hz (by rw [hD_eq, hc10]; ring)
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    have hpyth : s ^ 2 + c ^ 2 = 1 := TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq k z.re
    rw [hs0, hc0] at hpyth; norm_num at hpyth
  have hs10 : s₁ = 0 := by
    have him : c * d * s₁ * c₁ = 0 := by simpa using congrArg Complex.im hsn_num
    exact (mul_eq_zero.mp ((mul_eq_zero.mp him).resolve_right hc1_ne)).resolve_left
      (mul_ne_zero hc_ne hd_pos.ne')
  have hd_eq : d = 1 := by
    have hsq : d ^ 2 = 1 - k ^ 2 * s ^ 2 := TauCeti.Real.jacobiDn_sq hk1.le z.re
    rw [hs0] at hsq; nlinarith
  have hd1_eq : d₁ = 1 := by
    have hsq : d₁ ^ 2 = 1 - √(1 - k ^ 2) ^ 2 * s₁ ^ 2 := TauCeti.Real.jacobiDn_sq hk'.le z.im
    rw [hs10] at hsq; nlinarith
  have hD1 : complexDen k z = 1 := by
    have hpyth : s₁ ^ 2 + c₁ ^ 2 = 1 := TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq √(1 - k ^ 2) z.im
    rw [hs10] at hpyth; linarith
  have hc1_eq : c₁ = 1 := by
    rw [complexDn_def, hD1] at hdn
    have hre := congrArg Complex.re hdn
    simp only [ofReal_one, div_one, sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, one_re,
      mul_zero, zero_mul, sub_zero] at hre
    change d * c₁ * d₁ = 1 at hre; rw [hd_eq, hd1_eq] at hre; linarith
  have hc_eq : c = 1 := by
    rw [complexCn_def, hD1] at hcn
    have hre := congrArg Complex.re hcn
    simp only [ofReal_one, div_one, sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, one_re,
      mul_zero, zero_mul, sub_zero] at hre
    change c * c₁ = 1 at hre; rw [hc1_eq] at hre; linarith
  obtain ⟨m, hm⟩ := (complexCn_real_eq_one_iff hk1 z.re).mp hc_eq
  obtain ⟨n, hn⟩ := (complexCn_real_eq_one_iff hk' z.im).mp hc1_eq
  exact ⟨m, n, Complex.ext (by simp [hm]) (by simp [hn])⟩

private lemma lipschitzOnWith_jacobiVec (k : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    LipschitzOnWith ⟨(2 + 2 * k ^ 2) * R, by positivity⟩
      (fun p : ℂ × ℂ × ℂ ↦ (p.2.1 * p.2.2, -p.1 * p.2.2, -(k : ℂ) ^ 2 * p.1 * p.2.1))
      (Metric.closedBall (0 : ℂ × ℂ × ℂ) R) := by
  refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hp hq
  rw [dist_eq_norm, dist_eq_norm]
  have hp1 : ‖p.1‖ ≤ R := (le_max_left _ _).trans hp
  have hp2 : ‖p.2.1‖ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hp
  have hq2 : ‖q.2.1‖ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hq
  have hq3 : ‖q.2.2‖ ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hq
  have hd1 : ‖p.1 - q.1‖ ≤ ‖p - q‖ := le_max_left _ _
  have hd2 : ‖p.2.1 - q.2.1‖ ≤ ‖p - q‖ := (le_max_left _ _).trans (le_max_right _ _)
  have hd3 : ‖p.2.2 - q.2.2‖ ≤ ‖p - q‖ := (le_max_right _ _).trans (le_max_right _ _)
  have hbilin : ∀ {a₁ b₁ a₂ b₂ : ℂ}, ‖a₁‖ ≤ R → ‖b₂‖ ≤ R →
      ‖a₁ - a₂‖ ≤ ‖p - q‖ → ‖b₁ - b₂‖ ≤ ‖p - q‖ → ‖a₁ * b₁ - a₂ * b₂‖ ≤ 2 * R * ‖p - q‖ :=
    fun {a₁ b₁ a₂ b₂} ha₁ hb₂ hda hdb ↦ calc ‖a₁ * b₁ - a₂ * b₂‖
        = ‖a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂‖ := by ring_nf
      _ ≤ ‖a₁‖ * ‖b₁ - b₂‖ + ‖a₁ - a₂‖ * ‖b₂‖ := by
          simpa only [norm_mul] using norm_add_le (a₁ * (b₁ - b₂)) ((a₁ - a₂) * b₂)
      _ ≤ R * ‖p - q‖ + ‖p - q‖ * R := add_le_add (mul_le_mul ha₁ hdb (norm_nonneg _) hR)
          (mul_le_mul hda hb₂ (norm_nonneg _) (norm_nonneg _))
      _ = 2 * R * ‖p - q‖ := by ring
  have hnonneg : 0 ≤ 2 * k ^ 2 * R * ‖p - q‖ := by positivity
  have hc1 : ‖p.2.1 * p.2.2 - q.2.1 * q.2.2‖ ≤ (2 + 2 * k ^ 2) * R * ‖p - q‖ :=
    (hbilin hp2 hq3 hd2 hd3).trans (by linarith)
  have hc2 : ‖-p.1 * p.2.2 - -q.1 * q.2.2‖ ≤ (2 + 2 * k ^ 2) * R * ‖p - q‖ := by
    rw [show -p.1 * p.2.2 - -q.1 * q.2.2 = -(p.1 * p.2.2 - q.1 * q.2.2) by ring, norm_neg]
    exact (hbilin hp1 hq3 hd1 hd3).trans (by linarith)
  have hc3 : ‖-(k : ℂ) ^ 2 * p.1 * p.2.1 - -(k : ℂ) ^ 2 * q.1 * q.2.1‖ ≤
      (2 + 2 * k ^ 2) * R * ‖p - q‖ := by
    rw [show -(k : ℂ) ^ 2 * p.1 * p.2.1 - -(k : ℂ) ^ 2 * q.1 * q.2.1 =
        -((k : ℂ) ^ 2 * (p.1 * p.2.1 - q.1 * q.2.1)) by ring,
      norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hmul := mul_le_mul_of_nonneg_left (hbilin hp1 hq2 hd1 hd2) (sq_nonneg k)
    nlinarith [norm_nonneg (p - q)]
  simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
  exact max_le hc1 (max_le hc2 hc3)

private lemma hasDerivAt_real_shift {f : ℂ → ℂ} {z w : ℂ} {t : ℝ}
    (hf : HasDerivAt f w (z + (t : ℂ))) :
    HasDerivAt (fun s : ℝ ↦ f (z + (s : ℂ))) w t := by
  simpa only [ofRealCLM_apply, ofReal_one, mul_one] using!
    hf.comp t (Complex.ofRealCLM.hasDerivAt.const_add z)

private lemma not_isComplexPole_sub_of_shift_eq {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    {z w : ℂ}
    (hsn_all : ∀ t : ℂ, ¬ IsComplexPole k (z + t) → ¬ IsComplexPole k (w + t) →
      complexSn k (z + t) = complexSn k (w + t)) :
    ¬ IsComplexPole k (z - w) := by
  intro hpole
  have hk' : √(1 - k ^ 2) ^ 2 < 1 := by rw [Real.sq_sqrt (by linarith)]; linarith
  set K := TauCeti.Real.legendreK k
  set K' := TauCeti.Real.legendreK √(1 - k ^ 2)
  have hK'pos : 0 < K' := TauCeti.Real.legendreK_pos hk'
  obtain ⟨m, n, hzw_eq⟩ := (isComplexPole_iff hk0 hk1 (z - w)).mp hpole
  have hsn_eq_vert : ∀ r : ℝ, 0 < r → r < K' →
      |TauCeti.Real.jacobiSn √(1 - k ^ 2) ((2 * (n : ℝ) + 1) * K' + r)| =
        ‖complexSn k ((r : ℂ) * I)‖ *
          |TauCeti.Real.jacobiCn √(1 - k ^ 2) ((2 * (n : ℝ) + 1) * K' + r)| := by
    intro r hr0 hrK
    set t : ℂ := -w + (r : ℂ) * I
    have hwt : w + t = (r : ℂ) * I := by ring
    have hzt : z + t = ((2 * (m : ℝ) * K : ℝ) : ℂ) +
        ((((2 * (n : ℝ) + 1) * K' + r) : ℝ) : ℂ) * I := by
      rw [show z + t = (z - w) + (r : ℂ) * I by ring, hzw_eq]; push_cast; ring
    have hwt_np : ¬ IsComplexPole k (w + t) := by
      rw [hwt, isComplexPole_iff hk0 hk1]
      rintro ⟨a, b, hab⟩
      have him : r = (2 * (b : ℝ) + 1) * K' := by simpa using congrArg Complex.im hab
      have h1 : (1 : ℝ) ≤ |2 * (b : ℝ) + 1| := by
        exact_mod_cast Int.one_le_abs (by omega : (2 * b + 1 : ℤ) ≠ 0)
      have hge : K' ≤ |r| := by rw [him, abs_mul, abs_of_pos hK'pos]; nlinarith
      rw [abs_of_pos hr0] at hge; linarith
    have hzt_np : ¬ IsComplexPole k (z + t) := by
      rw [hzt, isComplexPole_iff hk0 hk1]
      rintro ⟨a, b, hab⟩
      have him : (2 * (n : ℝ) + 1) * K' + r = (2 * (b : ℝ) + 1) * K' := by
        simpa using congrArg Complex.im hab
      have hr_eq : r = 2 * ((b - n : ℤ) : ℝ) * K' := by push_cast; linarith
      by_cases hbn : b = n
      · subst hbn; simp at hr_eq; linarith
      · have h1R : (1 : ℝ) ≤ |((b - n : ℤ) : ℝ)| := by
          rw [← Int.cast_abs]
          exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hbn)
        have hge : 2 * K' ≤ |r| := by
          rw [hr_eq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos hK'pos]; nlinarith
        rw [abs_of_pos hr0] at hge; linarith
    have hsn_t := hsn_all t hzt_np hwt_np
    rw [hwt] at hsn_t
    have hre_zt : (z + t).re = 2 * (m : ℝ) * K := by rw [hzt]; simp
    have him_zt : (z + t).im = (2 * (n : ℝ) + 1) * K' + r := by rw [hzt]; simp
    have hs0 : TauCeti.Real.jacobiSn k (z + t).re = 0 :=
      (JacobiElliptic.jacobiSn_eq_zero_iff hk1).mpr ⟨m, hre_zt⟩
    have hc_abs : |TauCeti.Real.jacobiCn k (z + t).re| = 1 := by
      have hpyth := TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq k (z + t).re
      rw [hs0] at hpyth
      have hsq : TauCeti.Real.jacobiCn k (z + t).re ^ 2 = 1 := by linarith
      exact (sq_eq_one_iff.mp hsq).elim (fun h ↦ by rw [h, abs_one])
        (fun h ↦ by rw [h, abs_neg, abs_one])
    have hd_eq : TauCeti.Real.jacobiDn k (z + t).re = 1 := by
      have hsq := TauCeti.Real.jacobiDn_sq hk1.le (z + t).re
      rw [hs0] at hsq; nlinarith [TauCeti.Real.jacobiDn_pos hk1 (z + t).re]
    have hc1_ne : TauCeti.Real.jacobiCn √(1 - k ^ 2) ((2 * (n : ℝ) + 1) * K' + r) ≠ 0 := by
      intro hc10
      apply hzt_np
      rw [isComplexPole_iff_den_eq_zero, complexDen_def, hs0, him_zt, hc10]; ring
    have hsn_zt : complexSn k (z + t) =
        ((TauCeti.Real.jacobiCn k (z + t).re *
          TauCeti.Real.jacobiSn √(1 - k ^ 2) ((2 * (n : ℝ) + 1) * K' + r) /
          TauCeti.Real.jacobiCn √(1 - k ^ 2) ((2 * (n : ℝ) + 1) * K' + r) : ℝ) : ℂ) * I := by
      rw [complexSn_def, complexDen_def, hs0, hd_eq, him_zt]
      have hc1C := Complex.ofReal_ne_zero.mpr hc1_ne
      push_cast; field_simp [hc1C]; ring
    have hnorm : ‖complexSn k (z + t)‖ =
        |TauCeti.Real.jacobiSn √(1 - k ^ 2) ((2 * (n : ℝ) + 1) * K' + r)| /
          |TauCeti.Real.jacobiCn √(1 - k ^ 2) ((2 * (n : ℝ) + 1) * K' + r)| := by
      rw [hsn_zt, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_div, abs_mul, hc_abs, one_mul]
    rw [← hsn_t, hnorm, div_mul_cancel₀ _ (abs_ne_zero.mpr hc1_ne)]
  have hLHS : Filter.Tendsto
      (fun r : ℝ ↦ |TauCeti.Real.jacobiSn √(1 - k ^ 2) ((2 * (n : ℝ) + 1) * K' + r)|)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hcont : Continuous
        (fun r : ℝ ↦ |TauCeti.Real.jacobiSn √(1 - k ^ 2) ((2 * (n : ℝ) + 1) * K' + r)|) :=
      continuous_abs.comp ((TauCeti.Real.continuous_jacobiSn _).comp
        (continuous_const.add continuous_id))
    have hval : |TauCeti.Real.jacobiSn √(1 - k ^ 2) ((2 * (n : ℝ) + 1) * K' + 0)| = 1 := by
      rw [add_zero]
      have hc10 : TauCeti.Real.jacobiCn √(1 - k ^ 2) ((2 * (n : ℝ) + 1) * K') = 0 :=
        (JacobiElliptic.jacobiCn_eq_zero_iff hk').mpr ⟨n, rfl⟩
      have hpyth :=
        TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq √(1 - k ^ 2) ((2 * (n : ℝ) + 1) * K')
      rw [hc10] at hpyth
      have hsq : TauCeti.Real.jacobiSn √(1 - k ^ 2) ((2 * (n : ℝ) + 1) * K') ^ 2 = 1 := by
        linarith
      exact (sq_eq_one_iff.mp hsq).elim (fun h ↦ by rw [h, abs_one])
        (fun h ↦ by rw [h, abs_neg, abs_one])
    have ht := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [hval] at ht
  have hRHS : Filter.Tendsto
      (fun r : ℝ ↦ ‖complexSn k ((r : ℂ) * I)‖ *
        |TauCeti.Real.jacobiCn √(1 - k ^ 2) ((2 * (n : ℝ) + 1) * K' + r)|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Filter.Tendsto (fun r : ℝ ↦ ‖complexSn k ((r : ℂ) * I)‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hsn0 : ContinuousAt (complexSn k) 0 :=
        (hasDerivAt_complexSn hk0 hk1 (not_isComplexPole_zero k)).continuousAt
      have hlin : ContinuousAt (fun r : ℝ ↦ (r : ℂ) * I) 0 :=
        (Complex.continuous_ofReal.mul continuous_const).continuousAt
      have hcomp : ContinuousAt (fun r : ℝ ↦ complexSn k ((r : ℂ) * I)) 0 := by
        have h0 : ((0 : ℝ) : ℂ) * I = 0 := by simp
        exact ContinuousAt.comp (h0.symm ▸ hsn0) hlin
      have ht := hcomp.norm.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa [complexSn_zero] using ht
    have h2 : Filter.Tendsto
        (fun r : ℝ ↦ |TauCeti.Real.jacobiCn √(1 - k ^ 2) ((2 * (n : ℝ) + 1) * K' + r)|)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous
          (fun r : ℝ ↦ |TauCeti.Real.jacobiCn √(1 - k ^ 2) ((2 * (n : ℝ) + 1) * K' + r)|) :=
        continuous_abs.comp ((TauCeti.Real.continuous_jacobiCn _).comp
          (continuous_const.add continuous_id))
      have hval : |TauCeti.Real.jacobiCn √(1 - k ^ 2) ((2 * (n : ℝ) + 1) * K' + 0)| = 0 := by
        rw [add_zero, (JacobiElliptic.jacobiCn_eq_zero_iff hk').mpr ⟨n, rfl⟩, abs_zero]
      have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [hval] at ht
    simpa using h1.mul h2
  have hev : (fun r : ℝ ↦ |TauCeti.Real.jacobiSn √(1 - k ^ 2) ((2 * (n : ℝ) + 1) * K' + r)|)
      =ᶠ[𝓝[>] (0 : ℝ)]
      (fun r : ℝ ↦ ‖complexSn k ((r : ℂ) * I)‖ *
        |TauCeti.Real.jacobiCn √(1 - k ^ 2) ((2 * (n : ℝ) + 1) * K' + r)|) := by
    filter_upwards [Ioo_mem_nhdsGT hK'pos] with r hr
    exact hsn_eq_vert r hr.1 hr.2
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique (hLHS.congr' hev) hRHS
  norm_num at h10

/-- Period-lattice injectivity: off poles, `(sn, cn, dn)` takes equal values at `z` and `w` iff
`z - w ∈ 4K ℤ + 4K' i ℤ`. -/
theorem complexSn_cn_dn_eq_iff {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) {z w : ℂ}
    (hz : ¬ IsComplexPole k z) (hw : ¬ IsComplexPole k w) :
    (complexSn k z = complexSn k w ∧ complexCn k z = complexCn k w ∧
      complexDn k z = complexDn k w) ↔
      ∃ m n : ℤ,
        z - w = ((4 * (m : ℝ) * TauCeti.Real.legendreK k : ℝ) : ℂ) +
          ((4 * (n : ℝ) * TauCeti.Real.legendreK √(1 - k ^ 2) : ℝ) : ℂ) * I := by
  constructor
  · rintro ⟨hsn, hcn, hdn⟩
    let S : Set ℂ := {t : ℂ | IsComplexPole k (z + t)} ∪ {t : ℂ | IsComplexPole k (w + t)}
    have hS_count : S.Countable :=
      ((countable_setOf_isComplexPole hk0 hk1).preimage (add_right_injective z)).union
        ((countable_setOf_isComplexPole hk0 hk1).preimage (add_right_injective w))
    have hU_open : IsOpen Sᶜ := by
      have h1 : IsOpen {t : ℂ | ¬ IsComplexPole k (z + t)} :=
        (isOpen_setOf_not_isComplexPole k).preimage (f := fun t : ℂ ↦ z + t)
          (continuous_const.add continuous_id)
      have h2 : IsOpen {t : ℂ | ¬ IsComplexPole k (w + t)} :=
        (isOpen_setOf_not_isComplexPole k).preimage (f := fun t : ℂ ↦ w + t)
          (continuous_const.add continuous_id)
      convert h1.inter h2 using 1; ext t; simp [S]
    have h0U : (0 : ℂ) ∈ Sᶜ := by
      simp only [S, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, add_zero, not_or]
      exact ⟨hz, hw⟩
    obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
    set ε : ℝ := δ / 2
    have hεpos : 0 < ε := half_pos hδpos
    have hIcc_sub : ∀ t ∈ Set.Icc (-ε) ε, (t : ℂ) ∈ Sᶜ := fun t ht ↦ by
      apply hball
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      have habs : |t| ≤ ε := abs_le.mpr ht
      have hlt : ε < δ := half_lt_self hδpos
      linarith
    let f : ℝ → ℂ × ℂ × ℂ := fun t ↦
      (complexSn k (z + (t : ℂ)), complexCn k (z + (t : ℂ)), complexDn k (z + (t : ℂ)))
    let g : ℝ → ℂ × ℂ × ℂ := fun t ↦
      (complexSn k (w + (t : ℂ)), complexCn k (w + (t : ℂ)), complexDn k (w + (t : ℂ)))
    let v : ℝ → (ℂ × ℂ × ℂ) → (ℂ × ℂ × ℂ) := fun _ p ↦
      (p.2.1 * p.2.2, -p.1 * p.2.2, -(k : ℂ) ^ 2 * p.1 * p.2.1)
    have hf_deriv : ∀ t ∈ Set.Icc (-ε) ε, HasDerivAt f (v t (f t)) t := fun t ht ↦ by
      have hmem := hIcc_sub t ht
      simp only [S, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or] at hmem
      exact (hasDerivAt_real_shift (hasDerivAt_complexSn hk0 hk1 hmem.1)).prodMk
        ((hasDerivAt_real_shift (hasDerivAt_complexCn hk0 hk1 hmem.1)).prodMk
          (hasDerivAt_real_shift (hasDerivAt_complexDn hk0 hk1 hmem.1)))
    have hg_deriv : ∀ t ∈ Set.Icc (-ε) ε, HasDerivAt g (v t (g t)) t := fun t ht ↦ by
      have hmem := hIcc_sub t ht
      simp only [S, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or] at hmem
      exact (hasDerivAt_real_shift (hasDerivAt_complexSn hk0 hk1 hmem.2)).prodMk
        ((hasDerivAt_real_shift (hasDerivAt_complexCn hk0 hk1 hmem.2)).prodMk
          (hasDerivAt_real_shift (hasDerivAt_complexDn hk0 hk1 hmem.2)))
    obtain ⟨Rf, hRf⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (fun t ht ↦ (hf_deriv t ht).continuousAt.continuousWithinAt)
    obtain ⟨Rg, hRg⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
    set R : ℝ := max (max Rf Rg) 0
    have hfg_Ioo : Set.EqOn f g (Set.Ioo (-ε) ε) := by
      refine ODE_solution_unique_of_mem_Ioo (K := ⟨(2 + 2 * k ^ 2) * R, by positivity⟩)
        (s := fun _ ↦ Metric.closedBall 0 R)
        (fun _ _ ↦ lipschitzOnWith_jacobiVec k (le_max_right _ _))
        ⟨neg_lt_zero.mpr hεpos, hεpos⟩ ?_ ?_ (by simp [f, g, hsn, hcn, hdn])
      · intro t ht
        exact ⟨hf_deriv t (Set.Ioo_subset_Icc_self ht), by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact (hRf t (Set.Ioo_subset_Icc_self ht)).trans
            ((le_max_left _ _).trans (le_max_left _ _))⟩
      · intro t ht
        exact ⟨hg_deriv t (Set.Ioo_subset_Icc_self ht), by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact (hRg t (Set.Ioo_subset_Icc_self ht)).trans
            ((le_max_right _ _).trans (le_max_left _ _))⟩
    have hrank : 1 < Module.rank ℝ ℂ := by
      rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num
    have hU_conn : IsConnected Sᶜ := hS_count.isConnected_compl_of_one_lt_rank hrank
    have hcont_shift : ∀ {φ : ℂ → ℂ},
        (∀ u, ¬ IsComplexPole k u → DifferentiableAt ℂ φ u) →
        (∀ s ∈ Set.Ioo (-ε) ε, φ (z + (s : ℂ)) = φ (w + (s : ℂ))) →
        ∀ t ∈ Sᶜ, φ (z + t) = φ (w + t) := by
      intro φ hφ hIoo t ht
      have hF : DifferentiableOn ℂ (fun q ↦ φ (z + q) - φ (w + q)) Sᶜ := fun q hq ↦ by
        simp only [S, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or] at hq
        exact (((hφ _ hq.1).comp q ((differentiableAt_const _).add differentiableAt_id)).sub
          ((hφ _ hq.2).comp q
            ((differentiableAt_const _).add differentiableAt_id))).differentiableWithinAt
      have hAn := (Complex.analyticOnNhd_iff_differentiableOn hU_open).mpr hF
      have hfreq : ∃ᶠ q in 𝓝[≠] (0 : ℂ), φ (z + q) - φ (w + q) = 0 := by
        rw [Filter.Frequently, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
        rintro ⟨r, hr, hbr⟩
        set s : ℝ := min (ε / 2) (r / 2)
        have hs_pos : 0 < s := lt_min (half_pos hεpos) (half_pos hr)
        have hs_Ioo : s ∈ Set.Ioo (-ε) ε :=
          ⟨by linarith, (min_le_left _ _).trans_lt (half_lt_self hεpos)⟩
        have hs_dist : dist (s : ℂ) (0 : ℂ) < r := by
          rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
          exact (min_le_right _ _).trans_lt (half_lt_self hr)
        exact hbr hs_dist (Complex.ofReal_ne_zero.mpr hs_pos.ne') (sub_eq_zero.mpr (hIoo s hs_Ioo))
      exact sub_eq_zero.mp
        (hAn.eqOn_zero_of_preconnected_of_frequently_eq_zero hU_conn.isPreconnected h0U hfreq ht)
    have hsn_all := hcont_shift (fun u hu ↦ (hasDerivAt_complexSn hk0 hk1 hu).differentiableAt)
      (fun s hs ↦ congrArg Prod.fst (hfg_Ioo hs))
    have hcn_all := hcont_shift (fun u hu ↦ (hasDerivAt_complexCn hk0 hk1 hu).differentiableAt)
      (fun s hs ↦ congrArg (fun p ↦ p.2.1) (hfg_Ioo hs))
    have hdn_all := hcont_shift (fun u hu ↦ (hasDerivAt_complexDn hk0 hk1 hu).differentiableAt)
      (fun s hs ↦ congrArg (fun p ↦ p.2.2) (hfg_Ioo hs))
    have hzw_not_pole : ¬ IsComplexPole k (z - w) :=
      not_isComplexPole_sub_of_shift_eq hk0 hk1 fun t hzt hwt ↦ hsn_all t (by
        simp only [S, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or]
        exact ⟨hzt, hwt⟩)
    have hmwU : -w ∈ Sᶜ := by
      simp only [S, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or]
      exact ⟨by simpa [sub_eq_add_neg] using hzw_not_pole, by simp⟩
    exact complexSn_cn_dn_eq_zero_one_one hk0 hk1 hzw_not_pole
      (by simpa [sub_eq_add_neg, complexSn_zero] using hsn_all (-w) hmwU)
      (by simpa [sub_eq_add_neg, complexCn_zero] using hcn_all (-w) hmwU)
      (by simpa [sub_eq_add_neg, complexDn_zero] using hdn_all (-w) hmwU)
  · rintro ⟨m, n, hzw⟩
    rw [show z = w + ((4 * (m : ℝ) * TauCeti.Real.legendreK k : ℝ) : ℂ) +
        ((4 * (n : ℝ) * TauCeti.Real.legendreK √(1 - k ^ 2) : ℝ) : ℂ) * I by
      linear_combination hzw]
    exact ⟨complexSn_add_four_mul_int hk0 hk1 w m n,
      complexCn_add_four_mul_int hk0 hk1 w m n,
      complexDn_add_four_mul_int hk0 hk1 w m n⟩

/-! ### Four-Point Coplanarity Determinant -/

private lemma forall_fin_four {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i, P i := fun i ↦ by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma det_complex_M'_eq_zero {k sa ca da sb cb db sc cc dc : ℝ}
    (hca2 : ca ^ 2 = 1 - sa ^ 2) (hda2 : da ^ 2 = 1 - k ^ 2 * sa ^ 2)
    (hcb2 : cb ^ 2 = 1 - sb ^ 2) (hdb2 : db ^ 2 = 1 - k ^ 2 * sb ^ 2)
    (hcc2 : cc ^ 2 = 1 - sc ^ 2) (hdc2 : dc ^ 2 = 1 - k ^ 2 * sc ^ 2)
    (hda_pos : 0 < da) (hdb_pos : 0 < db) (hdc_pos : 0 < dc) :
    (Matrix.of ![![ca * cb, sa * cb * db, da * db, 1 - k ^ 2 * sa ^ 2 * sb ^ 2],
                 ![-sa * da * sb * db, sb * ca * da, -k ^ 2 * sa * ca * sb * cb, 0],
                 ![ca * cc, -sa * cc * dc, da * dc, 1 - k ^ 2 * sa ^ 2 * sc ^ 2],
                 ![sa * da * sc * dc, sc * ca * da, k ^ 2 * sa * ca * sc * cc, 0]]).det = 0 := by
  set C : ℝ := k ^ 2 * cb * cc - (1 - k ^ 2) - db * dc
  let v : Fin 4 → ℝ :=
    ![k ^ 2 * ca * (cb + cc), k ^ 2 * sa * (db * cc - cb * dc), -da * (db + dc), -C]
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, ?_, ?_⟩
  · intro hv
    have h2 : v 2 = 0 := congrFun hv 2
    simp only [v, Matrix.cons_val] at h2
    nlinarith
  · ext i
    revert i
    refine forall_fin_four ?_ ?_ ?_ ?_
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply, v,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply, Fin.isValue]
      linear_combination
        (k ^ 2 * cb * cc + k ^ 2 * cb ^ 2) * hca2 + (-db * dc - db ^ 2) * hda2 +
        (k ^ 2 - k ^ 2 * sa ^ 2 - k ^ 2 * sa ^ 2 * db * dc) * hcb2 +
        (-1 + k ^ 2 * sa ^ 2 + k ^ 2 * sa ^ 2 * cb * cc) * hdb2
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply, v,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply, Fin.isValue]
      ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply, v,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply, Fin.isValue]
      linear_combination
        (k ^ 2 * cc ^ 2 + k ^ 2 * cb * cc) * hca2 + (-dc ^ 2 - db * dc) * hda2 +
        (k ^ 2 - k ^ 2 * sa ^ 2 - k ^ 2 * sa ^ 2 * db * dc) * hcc2 +
        (-1 + k ^ 2 * sa ^ 2 + k ^ 2 * sa ^ 2 * cb * cc) * hdc2
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply, v,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply, Fin.isValue]
      ring

private lemma det_complex_four_point_real {k : ℝ} (hk1 : k ^ 2 < 1) {x₁ x₂ x₃ x₄ : ℝ}
    (hsum : x₁ + x₂ + x₃ + x₄ = 0) :
    (Matrix.of ![![TauCeti.Real.jacobiCn k x₁, TauCeti.Real.jacobiSn k x₁,
                    TauCeti.Real.jacobiDn k x₁, 1],
                 ![TauCeti.Real.jacobiCn k x₂, TauCeti.Real.jacobiSn k x₂,
                    TauCeti.Real.jacobiDn k x₂, 1],
                 ![TauCeti.Real.jacobiCn k x₃, TauCeti.Real.jacobiSn k x₃,
                    TauCeti.Real.jacobiDn k x₃, 1],
                 ![TauCeti.Real.jacobiCn k x₄, TauCeti.Real.jacobiSn k x₄,
                    TauCeti.Real.jacobiDn k x₄, 1]]).det = 0 := by
  set a : ℝ := (x₁ + x₂) / 2
  set b : ℝ := (x₁ - x₂) / 2
  set c : ℝ := (x₃ - x₄) / 2
  have hx1 : x₁ = a + b := by dsimp [a, b]; ring
  have hx2 : x₂ = a + (-b) := by dsimp [a, b]; ring
  have hx3 : x₃ = (-a) + c := by dsimp [a, c]; linarith
  have hx4 : x₄ = (-a) + (-c) := by dsimp [a, c]; linarith
  set sa := TauCeti.Real.jacobiSn k a
  set ca := TauCeti.Real.jacobiCn k a
  set da := TauCeti.Real.jacobiDn k a
  set sb := TauCeti.Real.jacobiSn k b
  set cb := TauCeti.Real.jacobiCn k b
  set db := TauCeti.Real.jacobiDn k b
  set sc := TauCeti.Real.jacobiSn k c
  set cc := TauCeti.Real.jacobiCn k c
  set dc := TauCeti.Real.jacobiDn k c
  have hΔ₁ : 1 - k ^ 2 * sa ^ 2 * sb ^ 2 ≠ 0 :=
    (TauCeti.Real.one_sub_sq_mul_jacobiSn_sq_mul_jacobiSn_sq_pos hk1 a b).ne'
  have hΔ₂ : 1 - k ^ 2 * sa ^ 2 * sc ^ 2 ≠ 0 :=
    (TauCeti.Real.one_sub_sq_mul_jacobiSn_sq_mul_jacobiSn_sq_pos hk1 a c).ne'
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
    ![![TauCeti.Real.jacobiCn k x₁, TauCeti.Real.jacobiSn k x₁, TauCeti.Real.jacobiDn k x₁, 1],
      ![TauCeti.Real.jacobiCn k x₂, TauCeti.Real.jacobiSn k x₂, TauCeti.Real.jacobiDn k x₂, 1],
      ![TauCeti.Real.jacobiCn k x₃, TauCeti.Real.jacobiSn k x₃, TauCeti.Real.jacobiDn k x₃, 1],
      ![TauCeti.Real.jacobiCn k x₄, TauCeti.Real.jacobiSn k x₄, TauCeti.Real.jacobiDn k x₄, 1]]
  let M' : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
    ![![ca * cb, sa * cb * db, da * db, 1 - k ^ 2 * sa ^ 2 * sb ^ 2],
      ![-sa * da * sb * db, sb * ca * da, -k ^ 2 * sa * ca * sb * cb, 0],
      ![ca * cc, -sa * cc * dc, da * dc, 1 - k ^ 2 * sa ^ 2 * sc ^ 2],
      ![sa * da * sc * dc, sc * ca * da, k ^ 2 * sa * ca * sc * cc, 0]]
  let D : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.diagonal ![1 - k ^ 2 * sa ^ 2 * sb ^ 2, 1 - k ^ 2 * sa ^ 2 * sb ^ 2,
      1 - k ^ 2 * sa ^ 2 * sc ^ 2, 1 - k ^ 2 * sa ^ 2 * sc ^ 2]
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
    ![![1, 1, 0, 0], ![1, -1, 0, 0], ![0, 0, 1, 1], ![0, 0, 1, -1]]
  have hDM : D * M = A * M' := by
    have hΔ₁' : 1 - k ^ 2 * TauCeti.Real.jacobiSn k a ^ 2 * TauCeti.Real.jacobiSn k b ^ 2 ≠ 0 :=
      hΔ₁
    have hΔ₂' : 1 - k ^ 2 * TauCeti.Real.jacobiSn k a ^ 2 * TauCeti.Real.jacobiSn k c ^ 2 ≠ 0 :=
      hΔ₂
    ext i j
    dsimp only [D]
    rw [Matrix.diagonal_mul, Matrix.mul_apply, Fin.sum_univ_four]
    revert i j
    refine forall_fin_four ?_ ?_ ?_ ?_
    · refine forall_fin_four ?_ ?_ ?_ ?_ <;>
      · simp only [M, A, M', Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Fin.isValue, hx1, TauCeti.Real.jacobiSn_add hk1,
          TauCeti.Real.jacobiCn_add hk1, TauCeti.Real.jacobiDn_add hk1]
        dsimp only [sa, ca, da, sb, cb, db, sc, cc, dc]
        field_simp [hΔ₁']; ring
    · refine forall_fin_four ?_ ?_ ?_ ?_ <;>
      · simp only [M, A, M', Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Fin.isValue, hx2, TauCeti.Real.jacobiSn_add hk1,
          TauCeti.Real.jacobiCn_add hk1, TauCeti.Real.jacobiDn_add hk1,
          TauCeti.Real.jacobiSn_neg, TauCeti.Real.jacobiCn_neg, TauCeti.Real.jacobiDn_neg, neg_sq]
        dsimp only [sa, ca, da, sb, cb, db, sc, cc, dc]
        field_simp [hΔ₁']; ring
    · refine forall_fin_four ?_ ?_ ?_ ?_ <;>
      · simp only [M, A, M', Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Fin.isValue, hx3, TauCeti.Real.jacobiSn_add hk1,
          TauCeti.Real.jacobiCn_add hk1, TauCeti.Real.jacobiDn_add hk1,
          TauCeti.Real.jacobiSn_neg, TauCeti.Real.jacobiCn_neg, TauCeti.Real.jacobiDn_neg, neg_sq]
        dsimp only [sa, ca, da, sb, cb, db, sc, cc, dc]
        field_simp [hΔ₂']; ring
    · refine forall_fin_four ?_ ?_ ?_ ?_ <;>
      · simp only [M, A, M', Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Fin.isValue, hx4, TauCeti.Real.jacobiSn_add hk1,
          TauCeti.Real.jacobiCn_add hk1, TauCeti.Real.jacobiDn_add hk1,
          TauCeti.Real.jacobiSn_neg, TauCeti.Real.jacobiCn_neg, TauCeti.Real.jacobiDn_neg, neg_sq]
        dsimp only [sa, ca, da, sb, cb, db, sc, cc, dc]
        field_simp [hΔ₂']; ring
  have hdetM' : M'.det = 0 :=
    det_complex_M'_eq_zero (by linarith [TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq k a])
      (TauCeti.Real.jacobiDn_sq hk1.le a)
      (by linarith [TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq k b])
      (TauCeti.Real.jacobiDn_sq hk1.le b)
      (by linarith [TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq k c])
      (TauCeti.Real.jacobiDn_sq hk1.le c)
      (TauCeti.Real.jacobiDn_pos hk1 a) (TauCeti.Real.jacobiDn_pos hk1 b)
      (TauCeti.Real.jacobiDn_pos hk1 c)
  have hdetDM : D.det * M.det = 0 := by
    rw [← Matrix.det_mul, hDM, Matrix.det_mul, hdetM', mul_zero]
  have hdetD : D.det ≠ 0 := by
    simp only [D, Matrix.det_diagonal, Fin.prod_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hΔ₁ hΔ₁) hΔ₂) hΔ₂
  exact (mul_eq_zero.mp hdetDM).resolve_left hdetD

private lemma differentiableAt_det_fin_four {M : ℂ → Matrix (Fin 4) (Fin 4) ℂ} {z : ℂ}
    (hM : ∀ i j, DifferentiableAt ℂ (fun t ↦ M t i j) z) :
    DifferentiableAt ℂ (fun t ↦ (M t).det) z := by
  have h : (fun t ↦ (M t).det) = fun t ↦
      ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (M t (σ 0) 0 * M t (σ 1) 1 * M t (σ 2) 2 * M t (σ 3) 3) := by
    funext t
    simp [Matrix.det_apply, Fin.prod_univ_four, Units.smul_def, zsmul_eq_mul]
  rw [h]
  exact DifferentiableAt.fun_sum fun σ _ ↦
    (differentiableAt_const _).mul
      ((((hM (σ 0) 0).mul (hM (σ 1) 1)).mul (hM (σ 2) 2)).mul (hM (σ 3) 3))

/-- Four-point coplanarity determinant: if `z₁ + z₂ + z₃ + z₄ = 0` away from poles, then the
four affine points `(cn(zⱼ, k), sn(zⱼ, k), dn(zⱼ, k)) ∈ ℂ³` are coplanar. -/
theorem det_complex_four_point_eq_zero {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    {z₁ z₂ z₃ z₄ : ℂ}
    (h₁ : ¬ IsComplexPole k z₁) (h₂ : ¬ IsComplexPole k z₂)
    (h₃ : ¬ IsComplexPole k z₃) (h₄ : ¬ IsComplexPole k z₄)
    (hsum : z₁ + z₂ + z₃ + z₄ = 0) :
    Matrix.det ![![complexCn k z₁, complexSn k z₁, complexDn k z₁, 1],
                 ![complexCn k z₂, complexSn k z₂, complexDn k z₂, 1],
                 ![complexCn k z₃, complexSn k z₃, complexDn k z₃, 1],
                 ![complexCn k z₄, complexSn k z₄, complexDn k z₄, 1]] = 0 := by
  let F : ℂ → ℂ → ℂ → ℂ := fun w₁ w₂ w₃ ↦
    Matrix.det ![![complexCn k w₁, complexSn k w₁, complexDn k w₁, 1],
                 ![complexCn k w₂, complexSn k w₂, complexDn k w₂, 1],
                 ![complexCn k w₃, complexSn k w₃, complexDn k w₃, 1],
                 ![complexCn k (-(w₁ + w₂ + w₃)), complexSn k (-(w₁ + w₂ + w₃)),
                    complexDn k (-(w₁ + w₂ + w₃)), 1]]
  have hdiff_neg : ∀ {a t : ℂ}, ¬ IsComplexPole k (t + a) →
      DifferentiableAt ℂ (fun q ↦ complexSn k (-(q + a))) t ∧
      DifferentiableAt ℂ (fun q ↦ complexCn k (-(q + a))) t ∧
      DifferentiableAt ℂ (fun q ↦ complexDn k (-(q + a))) t := by
    intro a t ht
    have hnt : ¬ IsComplexPole k (-(t + a)) := by rwa [isComplexPole_neg_iff]
    have hlin : DifferentiableAt ℂ (fun q : ℂ ↦ -(q + a)) t :=
      (differentiableAt_id.add (differentiableAt_const _)).neg
    exact ⟨DifferentiableAt.comp (g := complexSn k) t
        (hasDerivAt_complexSn hk0 hk1 hnt).differentiableAt hlin,
      DifferentiableAt.comp (g := complexCn k) t
        (hasDerivAt_complexCn hk0 hk1 hnt).differentiableAt hlin,
      DifferentiableAt.comp (g := complexDn k) t
        (hasDerivAt_complexDn hk0 hk1 hnt).differentiableAt hlin⟩
  have hstep1 : ∀ (x₂ x₃ : ℝ) (w₁ : ℂ),
      ¬ IsComplexPole k w₁ → ¬ IsComplexPole k (w₁ + ((x₂ : ℂ) + (x₃ : ℂ))) →
      F w₁ (x₂ : ℂ) (x₃ : ℂ) = 0 := by
    intro x₂ x₃ w₁ hw₁ hlast
    refine Complex.eq_zero_of_differentiableOn_compl_countable_of_real
      (f := fun q ↦ F q (x₂ : ℂ) (x₃ : ℂ))
      (countable_pole_union_translate hk0 hk1 ((x₂ : ℂ) + (x₃ : ℂ)))
      (isOpen_compl_pole_union_translate k ((x₂ : ℂ) + (x₃ : ℂ))) ?_ ?_
      (by simp only [Set.mem_union, Set.mem_ofPred_eq, not_or]; exact ⟨hw₁, hlast⟩)
    · intro t ht
      simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or] at ht
      obtain ⟨hs4, hc4, hd4⟩ := hdiff_neg ht.2
      have hs1 := (hasDerivAt_complexSn hk0 hk1 ht.1).differentiableAt
      have hc1 := (hasDerivAt_complexCn hk0 hk1 ht.1).differentiableAt
      have hd1 := (hasDerivAt_complexDn hk0 hk1 ht.1).differentiableAt
      have harg : ∀ q : ℂ, -(q + (x₂ : ℂ) + (x₃ : ℂ)) = -(q + ((x₂ : ℂ) + (x₃ : ℂ))) :=
        fun q ↦ by ring
      refine (differentiableAt_det_fin_four fun i j ↦ ?_).differentiableWithinAt
      fin_cases i <;> fin_cases j <;> dsimp only <;> simp only [harg]
      all_goals first | exact hs1 | exact hc1 | exact hd1 | exact hs4 | exact hc4 | exact hd4 |
        exact differentiableAt_const _
    · intro x₁ _
      let M_real : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
        ![![TauCeti.Real.jacobiCn k x₁, TauCeti.Real.jacobiSn k x₁,
            TauCeti.Real.jacobiDn k x₁, 1],
          ![TauCeti.Real.jacobiCn k x₂, TauCeti.Real.jacobiSn k x₂,
            TauCeti.Real.jacobiDn k x₂, 1],
          ![TauCeti.Real.jacobiCn k x₃, TauCeti.Real.jacobiSn k x₃,
            TauCeti.Real.jacobiDn k x₃, 1],
          ![TauCeti.Real.jacobiCn k (-(x₁ + x₂ + x₃)), TauCeti.Real.jacobiSn k (-(x₁ + x₂ + x₃)),
            TauCeti.Real.jacobiDn k (-(x₁ + x₂ + x₃)), 1]]
      have hreal : M_real.det = 0 := det_complex_four_point_real hk1
        (x₁ := x₁) (x₂ := x₂) (x₃ := x₃) (x₄ := -(x₁ + x₂ + x₃)) (by ring)
      have hsumC : -((x₁ : ℂ) + (x₂ : ℂ) + (x₃ : ℂ)) = ((-(x₁ + x₂ + x₃) : ℝ) : ℂ) := by
        push_cast; ring
      have hcast : F (x₁ : ℂ) (x₂ : ℂ) (x₃ : ℂ) = (M_real.det : ℂ) := by
        conv_rhs => rw [← Complex.ofRealHom_eq_coe, RingHom.map_det]
        simp only [F, hsumC]
        congr 1; ext i j
        revert i j
        refine forall_fin_four ?_ ?_ ?_ ?_ <;>
        · refine forall_fin_four ?_ ?_ ?_ ?_ <;>
            simp only [M_real, RingHom.mapMatrix_apply, Matrix.map_apply,
              Complex.ofRealHom_eq_coe, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
              complexSn_ofReal, complexCn_ofReal, complexDn_ofReal, Complex.ofReal_one]
      rw [hcast, hreal, Complex.ofReal_zero]
  have hstep2 : ∀ (w₁ : ℂ) (x₃ : ℝ) (w₂ : ℂ),
      ¬ IsComplexPole k w₁ → ¬ IsComplexPole k w₂ → ¬ IsComplexPole k (w₂ + (w₁ + (x₃ : ℂ))) →
      F w₁ w₂ (x₃ : ℂ) = 0 := by
    intro w₁ x₃ w₂ hw₁ hw₂ hlast
    refine Complex.eq_zero_of_differentiableOn_compl_countable_of_real
      (f := fun q ↦ F w₁ q (x₃ : ℂ))
      (countable_pole_union_translate hk0 hk1 (w₁ + (x₃ : ℂ)))
      (isOpen_compl_pole_union_translate k (w₁ + (x₃ : ℂ))) ?_ ?_
      (by simp only [Set.mem_union, Set.mem_ofPred_eq, not_or]; exact ⟨hw₂, hlast⟩)
    · intro t ht
      simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or] at ht
      obtain ⟨hs4, hc4, hd4⟩ := hdiff_neg ht.2
      have hs2 := (hasDerivAt_complexSn hk0 hk1 ht.1).differentiableAt
      have hc2 := (hasDerivAt_complexCn hk0 hk1 ht.1).differentiableAt
      have hd2 := (hasDerivAt_complexDn hk0 hk1 ht.1).differentiableAt
      have harg : ∀ q : ℂ, -(w₁ + q + (x₃ : ℂ)) = -(q + (w₁ + (x₃ : ℂ))) := fun q ↦ by ring
      refine (differentiableAt_det_fin_four fun i j ↦ ?_).differentiableWithinAt
      fin_cases i <;> fin_cases j <;> dsimp only <;> simp only [harg]
      all_goals first | exact hs2 | exact hc2 | exact hd2 | exact hs4 | exact hc4 | exact hd4 |
        exact differentiableAt_const _
    · intro x₂ hx₂
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hx₂
      refine hstep1 x₂ x₃ w₁ hw₁ ?_
      rw [show w₁ + ((x₂ : ℂ) + (x₃ : ℂ)) = (x₂ : ℂ) + (w₁ + (x₃ : ℂ)) by ring]; exact hx₂.2
  have hstep3 : ∀ (w₁ w₂ w₃ : ℂ),
      ¬ IsComplexPole k w₁ → ¬ IsComplexPole k w₂ → ¬ IsComplexPole k w₃ →
      ¬ IsComplexPole k (w₃ + (w₁ + w₂)) → F w₁ w₂ w₃ = 0 := by
    intro w₁ w₂ w₃ hw₁ hw₂ hw₃ hlast
    refine Complex.eq_zero_of_differentiableOn_compl_countable_of_real
      (f := fun q ↦ F w₁ w₂ q)
      (countable_pole_union_translate hk0 hk1 (w₁ + w₂))
      (isOpen_compl_pole_union_translate k (w₁ + w₂)) ?_ ?_
      (by simp only [Set.mem_union, Set.mem_ofPred_eq, not_or]; exact ⟨hw₃, hlast⟩)
    · intro t ht
      simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or] at ht
      obtain ⟨hs4, hc4, hd4⟩ := hdiff_neg ht.2
      have hs3 := (hasDerivAt_complexSn hk0 hk1 ht.1).differentiableAt
      have hc3 := (hasDerivAt_complexCn hk0 hk1 ht.1).differentiableAt
      have hd3 := (hasDerivAt_complexDn hk0 hk1 ht.1).differentiableAt
      have harg : ∀ q : ℂ, -(w₁ + w₂ + q) = -(q + (w₁ + w₂)) := fun q ↦ by ring
      refine (differentiableAt_det_fin_four fun i j ↦ ?_).differentiableWithinAt
      fin_cases i <;> fin_cases j <;> dsimp only <;> simp only [harg]
      all_goals first | exact hs3 | exact hc3 | exact hd3 | exact hs4 | exact hc4 | exact hd4 |
        exact differentiableAt_const _
    · intro x₃ hx₃
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hx₃
      refine hstep2 w₁ x₃ w₂ hw₁ hw₂ ?_
      rw [show w₂ + (w₁ + (x₃ : ℂ)) = (x₃ : ℂ) + (w₁ + w₂) by ring]; exact hx₃.2
  have hz4 : z₄ = -(z₁ + z₂ + z₃) := by linear_combination hsum
  rw [hz4] at h₄ ⊢
  refine hstep3 z₁ z₂ z₃ h₁ h₂ h₃ ?_
  rw [show z₃ + (z₁ + z₂) = z₁ + z₂ + z₃ by ring, ← isComplexPole_neg_iff]
  exact h₄

/-! ### Bridged Identities for `complexJacobiSn`, `complexJacobiCn`, and `complexJacobiDn` -/

/-- Global complex addition theorem for `JacobiElliptic.complexJacobiSn` (`k ^ 2 < 1`). -/
theorem complexJacobiSn_add {k : ℝ} (hk1 : k ^ 2 < 1) {z w : ℂ}
    (hz : ¬ IsComplexPole k z) (hw : ¬ IsComplexPole k w) (hzw : ¬ IsComplexPole k (z + w))
    (hden : 1 - (k : ℂ) ^ 2 * complexJacobiSn k z ^ 2 * complexJacobiSn k w ^ 2 ≠ 0) :
    complexJacobiSn k (z + w) =
      (complexJacobiSn k z * complexJacobiCn k w * complexJacobiDn k w +
        complexJacobiSn k w * complexJacobiCn k z * complexJacobiDn k z) /
        (1 - (k : ℂ) ^ 2 * complexJacobiSn k z ^ 2 * complexJacobiSn k w ^ 2) := by
  by_cases hk0 : k = 0
  · subst hk0; simp [Complex.sin_add]; ring
  · have hk0' : 0 < k ^ 2 := sq_pos_iff.mpr hk0
    simp only [complexJacobiSn_eq_complexSn hk0' hk1, complexJacobiCn_eq_complexCn hk0' hk1,
      complexJacobiDn_eq_complexDn hk0' hk1] at hden ⊢
    exact complexSn_add hk0' hk1 hz hw hzw hden

/-- Global complex addition theorem for `JacobiElliptic.complexJacobiCn` (`k ^ 2 < 1`). -/
theorem complexJacobiCn_add {k : ℝ} (hk1 : k ^ 2 < 1) {z w : ℂ}
    (hz : ¬ IsComplexPole k z) (hw : ¬ IsComplexPole k w) (hzw : ¬ IsComplexPole k (z + w))
    (hden : 1 - (k : ℂ) ^ 2 * complexJacobiSn k z ^ 2 * complexJacobiSn k w ^ 2 ≠ 0) :
    complexJacobiCn k (z + w) =
      (complexJacobiCn k z * complexJacobiCn k w -
        complexJacobiSn k z * complexJacobiDn k z *
          complexJacobiSn k w * complexJacobiDn k w) /
        (1 - (k : ℂ) ^ 2 * complexJacobiSn k z ^ 2 * complexJacobiSn k w ^ 2) := by
  by_cases hk0 : k = 0
  · subst hk0; simp [Complex.cos_add]
  · have hk0' : 0 < k ^ 2 := sq_pos_iff.mpr hk0
    simp only [complexJacobiSn_eq_complexSn hk0' hk1, complexJacobiCn_eq_complexCn hk0' hk1,
      complexJacobiDn_eq_complexDn hk0' hk1] at hden ⊢
    exact complexCn_add hk0' hk1 hz hw hzw hden

/-- Global complex addition theorem for `JacobiElliptic.complexJacobiDn` (`k ^ 2 < 1`). -/
theorem complexJacobiDn_add {k : ℝ} (hk1 : k ^ 2 < 1) {z w : ℂ}
    (hz : ¬ IsComplexPole k z) (hw : ¬ IsComplexPole k w) (hzw : ¬ IsComplexPole k (z + w))
    (hden : 1 - (k : ℂ) ^ 2 * complexJacobiSn k z ^ 2 * complexJacobiSn k w ^ 2 ≠ 0) :
    complexJacobiDn k (z + w) =
      (complexJacobiDn k z * complexJacobiDn k w -
        (k : ℂ) ^ 2 * complexJacobiSn k z * complexJacobiCn k z *
          complexJacobiSn k w * complexJacobiCn k w) /
        (1 - (k : ℂ) ^ 2 * complexJacobiSn k z ^ 2 * complexJacobiSn k w ^ 2) := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hk0' : 0 < k ^ 2 := sq_pos_iff.mpr hk0
    simp only [complexJacobiSn_eq_complexSn hk0' hk1, complexJacobiCn_eq_complexCn hk0' hk1,
      complexJacobiDn_eq_complexDn hk0' hk1] at hden ⊢
    exact complexDn_add hk0' hk1 hz hw hzw hden

/-- Period-lattice injectivity for `(complexJacobiSn, complexJacobiCn, complexJacobiDn)` off
poles (`0 < k ^ 2 < 1`): equal values at `z` and `w` iff `z - w ∈ 4K ℤ + 4K' i ℤ`. -/
theorem complexJacobiSn_cn_dn_eq_iff {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) {z w : ℂ}
    (hz : ¬ IsComplexPole k z) (hw : ¬ IsComplexPole k w) :
    (complexJacobiSn k z = complexJacobiSn k w ∧
      complexJacobiCn k z = complexJacobiCn k w ∧
      complexJacobiDn k z = complexJacobiDn k w) ↔
      ∃ m n : ℤ,
        z - w = ((4 * (m : ℝ) * TauCeti.Real.legendreK k : ℝ) : ℂ) +
          ((4 * (n : ℝ) * TauCeti.Real.legendreK √(1 - k ^ 2) : ℝ) : ℂ) * I := by
  simp only [complexJacobiSn_eq_complexSn hk0 hk1, complexJacobiCn_eq_complexCn hk0 hk1,
    complexJacobiDn_eq_complexDn hk0 hk1]
  exact complexSn_cn_dn_eq_iff hk0 hk1 hz hw

/-- Four-point coplanarity determinant for `(complexJacobiCn, complexJacobiSn, complexJacobiDn)`:
if `z₁ + z₂ + z₃ + z₄ = 0` away from poles (`k ^ 2 < 1`), the four affine points are coplanar. -/
theorem det_complexJacobi_four_point_eq_zero {k : ℝ} (hk1 : k ^ 2 < 1)
    {z₁ z₂ z₃ z₄ : ℂ}
    (h₁ : ¬ IsComplexPole k z₁) (h₂ : ¬ IsComplexPole k z₂)
    (h₃ : ¬ IsComplexPole k z₃) (h₄ : ¬ IsComplexPole k z₄)
    (hsum : z₁ + z₂ + z₃ + z₄ = 0) :
    Matrix.det ![![complexJacobiCn k z₁, complexJacobiSn k z₁, complexJacobiDn k z₁, 1],
                 ![complexJacobiCn k z₂, complexJacobiSn k z₂, complexJacobiDn k z₂, 1],
                 ![complexJacobiCn k z₃, complexJacobiSn k z₃, complexJacobiDn k z₃, 1],
                 ![complexJacobiCn k z₄, complexJacobiSn k z₄, complexJacobiDn k z₄, 1]] = 0 := by
  by_cases hk0 : k = 0
  · subst hk0
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨![0, 0, 1, -1], ?_, ?_⟩
    · intro hv
      have h2 : (![0, 0, 1, -1] : Fin 4 → ℂ) 2 = 0 := congrFun hv 2
      norm_num at h2
    · ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · have hk0' : 0 < k ^ 2 := sq_pos_iff.mpr hk0
    simp only [complexJacobiSn_eq_complexSn hk0' hk1, complexJacobiCn_eq_complexCn hk0' hk1,
      complexJacobiDn_eq_complexDn hk0' hk1]
    exact det_complex_four_point_eq_zero hk0' hk1 h₁ h₂ h₃ h₄ hsum

end JacobiElliptic
