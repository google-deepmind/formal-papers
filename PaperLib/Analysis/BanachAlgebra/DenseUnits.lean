/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachAlgebra.StableRank
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Banach Algebras with Dense Invertible Group

This module develops foundational theory and canonical examples for complete unital normed rings
and Banach algebras whose group of two-sided invertible elements is norm-dense:

1. **Rieffel's direct-finiteness criterion and simultaneous lifting**: any normed ring with
   summable geometric series and dense unit group is Dedekind-finite (`IsDedekindFiniteMonoid`,
   `NormedRing.isDedekindFiniteMonoid_of_dense_isUnit`), and along any surjective continuous linear
   map `φ : A →L[𝕜] B` between complete normed `𝕜`-algebras with dense unit groups, every nonempty
   open set (and in particular every open ball) in `A` contains a unit `s` whose image `φ s` is
   also a unit (`ContinuousLinearMap.exists_mem_open_isUnit_map`,
   `ContinuousLinearMap.exists_mem_ball_isUnit_map`).
2. **Complex vs.\ real interval continuous function algebras**: `C(Set.Icc a b, ℂ)` always has
   norm-dense units (`ContinuousMap.dense_isUnit_Icc_complex`) and topological stable rank `1`
   when `a ≤ b` (`Ring.hasTopStableRankOne_continuousMap_Icc_complex`,
   `Ring.topologicalStableRank_continuousMap_Icc_complex`), whereas whenever `a < b` the real
   algebra `C(Set.Icc a b, ℝ)` has topological stable rank `2` and non-dense units
   (`Ring.topologicalStableRank_continuousMap_Icc_of_lt`,
   `ContinuousMap.not_dense_isUnit_Icc_real`).
3. **Witnesses and infinite-dimensional operator counterexample**: non-unit regular approximation in
   `C(Set.Icc (0 : ℝ) 1, ℂ)` (`ContinuousMap.witness_dense_isUnit_Icc_complex`), and failure of
   both Dedekind finiteness and unit-group density on `lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] _` via
   unilateral shifts (`ContinuousLinearMap.not_isDedekindFiniteMonoid_lp_two_nat`,
   `ContinuousLinearMap.not_dense_isUnit_lp_two_nat`).

## Main declarations

* `NormedRing.isDedekindFiniteMonoid_of_dense_isUnit`: Rieffel's direct-finiteness theorem from
  dense units in complete normed rings (or normed rings with summable geometric series).
* `ContinuousLinearMap.exists_mem_open_isUnit_map`,
  `ContinuousLinearMap.exists_mem_ball_isUnit_map`: simultaneous unit lifting along surjective
  bounded linear maps.
* `ContinuousMap.dense_isUnit_Icc_complex`, `Ring.hasTopStableRankOne_continuousMap_Icc_complex`,
  `Ring.topologicalStableRank_continuousMap_Icc_complex`: density of units and topological stable
  rank `1` for `C(Set.Icc a b, ℂ)`.
* `Ring.topologicalStableRank_continuousMap_Icc_of_lt`,
  `ContinuousMap.not_dense_isUnit_Icc_real`: topological stable rank `2` and non-density of units
  in `C(Set.Icc a b, ℝ)` when `a < b`.
* `ContinuousMap.witness_dense_isUnit_Icc_complex`,
  `ContinuousLinearMap.not_isDedekindFiniteMonoid_lp_two_nat`,
  `ContinuousLinearMap.not_dense_isUnit_lp_two_nat`: non-vacuity and sharpness witnesses.

## References

* Hayden Julius, *Fixed product preserving mappings on Banach algebras*, arXiv:2201.12912 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Polynomial Set Topology

/-! ### 1. Rieffel's direct-finiteness criterion -/

namespace NormedRing

/-- **Rieffel's direct-finiteness criterion**: if `R` is a unital normed ring with summable
geometric series (in particular, any complete unital normed ring) whose unit group is norm-dense,
then `R` is Dedekind-finite (`a * b = 1 → b * a = 1`). -/
theorem isDedekindFiniteMonoid_of_dense_isUnit {R : Type*} [NormedRing R]
    [HasSummableGeomSeries R] (hdense : Dense {u : R | IsUnit u}) :
    IsDedekindFiniteMonoid R where
  mul_eq_one_symm {a b} hab := by
    by_cases hb : b = 0
    · subst hb
      have h10 : (1 : R) = 0 := hab.symm.trans (mul_zero a)
      calc
        0 * a = 0 := zero_mul a
        _ = 1 := h10.symm
    · have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
      obtain ⟨_, hdist, u, rfl⟩ := Metric.dense_iff.mp hdense a (‖b‖⁻¹) (inv_pos.mpr hb_pos)
      rw [Metric.mem_ball, dist_eq_norm] at hdist
      have hnorm : ‖-((u : R) - a) * b‖ < 1 := by
        calc
          ‖-((u : R) - a) * b‖ ≤ ‖-((u : R) - a)‖ * ‖b‖ := norm_mul_le _ _
          _ = ‖(u : R) - a‖ * ‖b‖ := by rw [norm_neg]
          _ < ‖b‖⁻¹ * ‖b‖ := mul_lt_mul_of_pos_right hdist hb_pos
          _ = 1 := inv_mul_cancel₀ hb_pos.ne'
      let v : Rˣ := Units.oneSub (-((u : R) - a) * b) hnorm
      have hv_eq : (v : R) = (u : R) * b := by
        rw [Units.val_oneSub]
        calc
          1 - (-((u : R) - a) * b) = 1 + ((u : R) - a) * b := by rw [neg_mul, sub_neg_eq_add]
          _ = a * b + ((u : R) - a) * b := by rw [hab]
          _ = (u : R) * b := by rw [← add_mul, add_sub_cancel]
      let w : Rˣ := u⁻¹ * v
      have hw_eq : (w : R) = b := by
        rw [Units.val_mul, hv_eq, ← mul_assoc, u.inv_mul, one_mul]
      have haw : a = (↑w⁻¹ : R) := by
        calc
          a = a * 1 := (mul_one a).symm
          _ = a * ((w : R) * (↑w⁻¹ : R)) := by rw [w.mul_inv]
          _ = (a * b) * (↑w⁻¹ : R) := by rw [← mul_assoc, hw_eq]
          _ = (↑w⁻¹ : R) := by rw [hab, one_mul]
      rw [← hw_eq, haw, w.mul_inv]

end NormedRing

/-! ### 2. Simultaneous unit lifting along surjective continuous linear maps -/

namespace ContinuousLinearMap

/-- Along a surjective continuous linear map `φ : A →L[𝕜] B` between complete normed `𝕜`-algebras
with dense unit groups, every nonempty open set `U ⊆ A` contains a unit `s ∈ U` such that `φ s`
is also a unit. -/
theorem exists_mem_open_isUnit_map {𝕜 A B : Type*} [NontriviallyNormedField 𝕜]
    [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
    [NormedRing B] [NormedAlgebra 𝕜 B] [CompleteSpace B]
    {φ : A →L[𝕜] B} (hsurj : Function.Surjective φ)
    (hdenseA : Dense {u : A | IsUnit u}) (hdenseB : Dense {v : B | IsUnit v})
    {U : Set A} (hU : IsOpen U) (hUne : U.Nonempty) :
    ∃ s ∈ U, IsUnit s ∧ IsUnit (φ s) := by
  have hphiU_open : IsOpen (φ '' U) := φ.isOpenMap hsurj U hU
  have hphiU_ne : (φ '' U).Nonempty := hUne.image φ
  obtain ⟨_, ⟨⟨a₀, ha₀U, rfl⟩, ha₀_unit⟩⟩ :=
    hdenseB.inter_open_nonempty (φ '' U) hphiU_open hphiU_ne
  let W : Set A := U ∩ φ ⁻¹' {v : B | IsUnit v}
  have hW_open : IsOpen W := hU.inter (Units.isOpen.preimage φ.continuous)
  have hW_ne : W.Nonempty := ⟨a₀, ha₀U, ha₀_unit⟩
  obtain ⟨s, ⟨hsW, hs_unit⟩⟩ := hdenseA.inter_open_nonempty W hW_open hW_ne
  exact ⟨s, hsW.1, hs_unit, hsW.2⟩

/-- Along a surjective continuous linear map `φ : A →L[𝕜] B` between complete normed `𝕜`-algebras
with dense unit groups, every open ball `Metric.ball a r` (`r > 0`) contains a unit `s` such that
`φ s` is also a unit. -/
theorem exists_mem_ball_isUnit_map {𝕜 A B : Type*} [NontriviallyNormedField 𝕜]
    [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
    [NormedRing B] [NormedAlgebra 𝕜 B] [CompleteSpace B]
    {φ : A →L[𝕜] B} (hsurj : Function.Surjective φ)
    (hdenseA : Dense {u : A | IsUnit u}) (hdenseB : Dense {v : B | IsUnit v})
    (a : A) {r : ℝ} (hr : 0 < r) :
    ∃ s ∈ Metric.ball a r, IsUnit s ∧ IsUnit (φ s) :=
  exists_mem_open_isUnit_map hsurj hdenseA hdenseB Metric.isOpen_ball ⟨a, Metric.mem_ball_self hr⟩

end ContinuousLinearMap

/-! ### 3. Density of units and stable rank of `C(Set.Icc a b, ℂ)` vs. `C(Set.Icc a b, ℝ)` -/

namespace ContinuousMap

/-- For all `a b : ℝ`, the group of units `{f : C(Set.Icc a b, ℂ) | IsUnit f}` is norm-dense in
`C(Set.Icc a b, ℂ)`. -/
theorem dense_isUnit_Icc_complex (a b : ℝ) :
    Dense {f : C(Set.Icc a b, ℂ) | IsUnit f} := by
  rw [Metric.dense_iff]
  intro f ε hε
  let f₁ : C(Set.Icc a b, ℝ) := ⟨fun x ↦ (f x).re, Complex.continuous_re.comp f.continuous⟩
  let f₂ : C(Set.Icc a b, ℝ) := ⟨fun x ↦ (f x).im, Complex.continuous_im.comp f.continuous⟩
  obtain ⟨p₁, hp₁⟩ := exists_polynomial_near_continuousMap a b f₁ (ε / 4) (by positivity)
  obtain ⟨p₂, hp₂⟩ := exists_polynomial_near_continuousMap a b f₂ (ε / 4) (by positivity)
  have hcomp_pt : ∀ (q₁ q₂ : ℝ[X]) (c₁ c₂ : ℝ) (x : Set.Icc a b),
      ‖(((q₁.eval x.val + c₁ : ℝ) : ℂ) + Complex.I * ((q₂.eval x.val + c₂ : ℝ) : ℂ)) - f x‖ ≤
        |q₁.eval x.val - f₁ x| + |c₁| + (|q₂.eval x.val - f₂ x| + |c₂|) := by
    intro q₁ q₂ c₁ c₂ x
    have hsplit : (((q₁.eval x.val + c₁ : ℝ) : ℂ) + Complex.I * ((q₂.eval x.val +
        c₂ : ℝ) : ℂ)) - f x =
        (((q₁.eval x.val - f₁ x + c₁ : ℝ) : ℂ)) +
          Complex.I * (((q₂.eval x.val - f₂ x + c₂ : ℝ) : ℂ)) := by
      have hf : f x = ((f₁ x : ℝ) : ℂ) + Complex.I * ((f₂ x : ℝ) : ℂ) := by
        calc
          f x = ((f x).re : ℂ) + ((f x).im : ℂ) * Complex.I := (Complex.re_add_im (f x)).symm
          _ = ((f₁ x : ℝ) : ℂ) + Complex.I * ((f₂ x : ℝ) : ℂ) := by
            simp [f₁, f₂, mul_comm Complex.I]
      rw [hf]
      push_cast
      ring
    rw [hsplit]
    calc
      ‖(((q₁.eval x.val - f₁ x + c₁ : ℝ) : ℂ)) +
            Complex.I * (((q₂.eval x.val - f₂ x + c₂ : ℝ) : ℂ))‖
          ≤ ‖(((q₁.eval x.val - f₁ x + c₁ : ℝ) : ℂ))‖ +
              ‖Complex.I * (((q₂.eval x.val - f₂ x + c₂ : ℝ) : ℂ))‖ := norm_add_le _ _
      _ = |q₁.eval x.val - f₁ x + c₁| + |q₂.eval x.val - f₂ x + c₂| := by
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ (|q₁.eval x.val - f₁ x| + |c₁|) + (|q₂.eval x.val - f₂ x| + |c₂|) :=
            add_le_add (abs_add_le _ _) (abs_add_le _ _)
  by_cases hp₂_zero : p₂ = 0
  · let u : C(Set.Icc a b, ℂ) :=
      ⟨fun x ↦ ((p₁.eval x.val : ℝ) : ℂ) + Complex.I * ((ε / 4 : ℝ) : ℂ),
        (Complex.continuous_ofReal.comp
          (p₁.continuous.comp continuous_subtypeVal)).add continuous_const⟩
    have hu_nz : ∀ x : Set.Icc a b, u x ≠ 0 := fun x hx ↦ by
      have him : (u x).im = ε / 4 := by simp [u]
      rw [hx, Complex.zero_im] at him
      linarith
    have hu_dist : u ∈ Metric.ball f ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hle : ‖u - f‖ ≤ 3 * ε / 4 := by
        refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
        have h1 : |p₁.eval x.val - f₁ x| < ε / 4 :=
          (ContinuousMap.norm_coe_le_norm (p₁.toContinuousMapOn (Set.Icc a b) - f₁) x).trans_lt
            hp₁
        have h2 : |0 - f₂ x| < ε / 4 := by
          have h :=
            (ContinuousMap.norm_coe_le_norm (p₂.toContinuousMapOn (Set.Icc a b) - f₂) x).trans_lt
              hp₂
          simpa [hp₂_zero] using h
        have hpt := hcomp_pt p₁ 0 0 (ε / 4) x
        have hu_eq : u x = ((p₁.eval x.val + 0 : ℝ) : ℂ) +
            Complex.I * (((0 : ℝ[X]).eval x.val + ε / 4 : ℝ) : ℂ) := by
          simp [u]
        rw [← hu_eq] at hpt
        simp only [Polynomial.eval_zero, abs_zero, add_zero,
          abs_of_pos (show 0 < ε / 4 by positivity)] at hpt
        change ‖u x - f x‖ ≤ 3 * ε / 4
        linarith
      linarith
    exact ⟨u, hu_dist, (ContinuousMap.isUnit_iff_forall_ne_zero u).mpr hu_nz⟩
  · obtain ⟨c, hc_mem, hc_not_S⟩ :=
      (Set.Ioo_infinite (show 0 < ε / 4 by positivity)).exists_notMem_finset
        (p₂.roots.toFinset.image (fun r ↦ -p₁.eval r))
    let u : C(Set.Icc a b, ℂ) :=
      ⟨fun x ↦ ((p₁.eval x.val + c : ℝ) : ℂ) + Complex.I * ((p₂.eval x.val : ℝ) : ℂ),
        (Complex.continuous_ofReal.comp
          ((p₁.continuous.comp continuous_subtypeVal).add continuous_const)).add
          (continuous_const.mul
            (Complex.continuous_ofReal.comp (p₂.continuous.comp continuous_subtypeVal)))⟩
    have hu_nz : ∀ x : Set.Icc a b, u x ≠ 0 := fun x hx ↦ by
      have him : p₂.IsRoot x.val := by
        have h := congrArg Complex.im hx
        simpa [u, Polynomial.IsRoot] using h
      have hre : p₁.eval x.val + c = 0 := by
        have h := congrArg Complex.re hx
        simpa [u] using h
      have hrt : x.val ∈ p₂.roots.toFinset :=
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp₂_zero).mpr him)
      exact hc_not_S (Finset.mem_image.mpr ⟨x.val, hrt, by linarith⟩)
    have hu_dist : u ∈ Metric.ball f ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hle : ‖u - f‖ ≤ 3 * ε / 4 := by
        refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
        have h1 : |p₁.eval x.val - f₁ x| < ε / 4 :=
          (ContinuousMap.norm_coe_le_norm (p₁.toContinuousMapOn (Set.Icc a b) - f₁) x).trans_lt
            hp₁
        have h2 : |p₂.eval x.val - f₂ x| < ε / 4 :=
          (ContinuousMap.norm_coe_le_norm (p₂.toContinuousMapOn (Set.Icc a b) - f₂) x).trans_lt
            hp₂
        have hpt := hcomp_pt p₁ p₂ c 0 x
        have hu_eq : u x = ((p₁.eval x.val + c : ℝ) : ℂ) +
            Complex.I * ((p₂.eval x.val + 0 : ℝ) : ℂ) := by
          simp [u]
        rw [← hu_eq] at hpt
        simp only [abs_zero, add_zero, abs_of_pos hc_mem.1] at hpt
        change ‖u x - f x‖ ≤ 3 * ε / 4
        linarith [hc_mem.2]
      linarith
    exact ⟨u, hu_dist, (ContinuousMap.isUnit_iff_forall_ne_zero u).mpr hu_nz⟩

end ContinuousMap

namespace Ring

/-- For all `a b : ℝ`, `C(Set.Icc a b, ℂ)` has topological stable rank one
(`HasTopStableRankOne`). -/
theorem hasTopStableRankOne_continuousMap_Icc_complex (a b : ℝ) :
    HasTopStableRankOne C(Set.Icc a b, ℂ) :=
  (hasTopStableRankOne_iff).mpr (ContinuousMap.dense_isUnit_Icc_complex a b)

/-- Whenever `a ≤ b`, the complex Banach algebra `C(Set.Icc a b, ℂ)` has exact topological stable
rank `1`. -/
theorem topologicalStableRank_continuousMap_Icc_complex (a b : ℝ) (hab : a ≤ b) :
    topologicalStableRank C(Set.Icc a b, ℂ) = 1 := by
  have hnt : Nontrivial C(Set.Icc a b, ℂ) := ⟨⟨1, 0, fun h ↦ by
    have ha := congrArg (fun f : C(Set.Icc a b, ℂ) ↦ f ⟨a, Set.left_mem_Icc.mpr hab⟩) h
    simp at ha⟩⟩
  exact topologicalStableRank_eq_one_iff_hasTopStableRankOne.mpr
    (hasTopStableRankOne_continuousMap_Icc_complex a b)

/-- Whenever `a < b`, the real Banach algebra `C(Set.Icc a b, ℝ)` has exact topological stable
rank `2`. -/
theorem topologicalStableRank_continuousMap_Icc_of_lt {a b : ℝ} (hab : a < b) :
    topologicalStableRank C(Set.Icc a b, ℝ) = 2 := by
  let φ : Set.Icc a b ≃ₜ Set.Icc (0 : ℝ) 1 := iccHomeoI a b hab
  let e : C(Set.Icc a b, ℝ) ≃+* C(Set.Icc (0 : ℝ) 1, ℝ) :=
    { toFun := fun f ↦ f.comp ⟨φ.symm, φ.symm.continuous⟩
      invFun := fun g ↦ g.comp ⟨φ, φ.continuous⟩
      left_inv := fun f ↦ by ext x; simp
      right_inv := fun g ↦ by ext x; simp
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hcomp : ∀ {X Y : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
      [CompactSpace Y] (ψ : C(X, Y)), Continuous (fun f : C(Y, ℝ) ↦ f.comp ψ) := fun ψ ↦
    LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun f g ↦ by
      rw [NNReal.coe_one, one_mul]
      exact (ContinuousMap.dist_le dist_nonneg).mpr fun x ↦
        ContinuousMap.dist_apply_le_dist (ψ x))
  rw [topologicalStableRank_congr e (hcomp _) (hcomp _)]
  exact topologicalStableRank_continuousMap_Icc

end Ring

namespace ContinuousMap

/-- Whenever `a < b`, the group of invertible functions in `C(Set.Icc a b, ℝ)` is not
norm-dense. -/
theorem not_dense_isUnit_Icc_real {a b : ℝ} (hab : a < b) :
    ¬ Dense {f : C(Set.Icc a b, ℝ) | IsUnit f} := by
  have htsr := Ring.topologicalStableRank_continuousMap_Icc_of_lt hab
  rw [Ring.topologicalStableRank_eq_two_iff_hasTopStableRankTwo,
    Ring.hasTopStableRankTwo_iff] at htsr
  exact htsr.1

/-! ### 4. Witnesses and infinite-dimensional operator counterexample -/

/-- Positive non-vacuity witness on `C(Set.Icc (0 : ℝ) 1, ℂ)`: the unit group is dense, the ring
is Dedekind-finite, and `f₀(t) = t - 1 / 2` is a non-unit with trivial annihilator approximated by
the unit `f₀ + i / 8`. -/
theorem witness_dense_isUnit_Icc_complex :
    let A := C(Set.Icc (0 : ℝ) 1, ℂ)
    Nontrivial A ∧
      Dense {u : A | IsUnit u} ∧
      IsDedekindFiniteMonoid A ∧
      ∃ f₀ u : A, ¬ IsUnit f₀ ∧ IsLeftRegular f₀ ∧ IsRightRegular f₀ ∧
        IsUnit u ∧ ‖u - f₀‖ < (1 / 4 : ℝ) := by
  intro A
  have hdense : Dense {u : A | IsUnit u} := dense_isUnit_Icc_complex 0 1
  have hnt : Nontrivial A := ⟨⟨1, 0, fun h ↦ by
    have h0 := congrArg (fun f : A ↦ f ⟨0, by norm_num, by norm_num⟩) h
    change (1 : ℂ) = 0 at h0
    exact one_ne_zero h0⟩⟩
  let f₀ : A := ⟨fun t ↦ ((t.val - 1 / 2 : ℝ) : ℂ),
    Complex.continuous_ofReal.comp (continuous_subtypeVal.sub continuous_const)⟩
  let u : A := f₀ + ContinuousMap.const _ (((1 / 8 : ℝ) : ℂ) * Complex.I)
  have hf₀_not_unit : ¬ IsUnit f₀ := fun hu ↦ by
    have hhalf : f₀ ⟨1 / 2, by norm_num, by norm_num⟩ = 0 := by
      change (((1 / 2 : ℝ) - 1 / 2 : ℝ) : ℂ) = 0
      simp
    exact (ContinuousMap.isUnit_iff_forall_ne_zero f₀).mp hu ⟨1 / 2, by norm_num, by norm_num⟩
      hhalf
  have hf₀_reg : IsLeftRegular f₀ := fun g₁ g₂ hg ↦ by
    dsimp only at hg
    ext t
    have hpt := congrArg (fun f : A ↦ f t) hg
    change f₀ t * g₁ t = f₀ t * g₂ t at hpt
    by_cases ht : t.val = 1 / 2
    · have hcont : Continuous (fun s : Set.Icc (0 : ℝ) 1 ↦ g₁ s - g₂ s) :=
        g₁.continuous.sub g₂.continuous
      have heq_ne : ∀ s : Set.Icc (0 : ℝ) 1, s.val ≠ 1 / 2 → g₁ s - g₂ s = 0 := fun s hs ↦ by
        have hps := congrArg (fun f : A ↦ f s) hg
        change f₀ s * g₁ s = f₀ s * g₂ s at hps
        have hnz : f₀ s ≠ 0 := by
          change (((s.val - 1 / 2 : ℝ) : ℂ) ≠ 0)
          exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hs)
        exact sub_eq_zero.mpr (mul_left_cancel₀ hnz hps)
      have ht_mem : t ∈ closure {s : Set.Icc (0 : ℝ) 1 | s.val ≠ 1 / 2} := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        let δ : ℝ := min (ε / 2) (1 / 4)
        have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
        refine ⟨⟨1 / 2 + δ, Set.mem_Icc.mpr ⟨by linarith [hδ_pos],
          by linarith [min_le_right (ε / 2) (1 / 4 : ℝ)]⟩⟩, ?_, ?_⟩
        · change (1 / 2 + δ : ℝ) ≠ 1 / 2
          linarith
        · rw [Subtype.dist_eq, Real.dist_eq, ht]
          change |1 / 2 - (1 / 2 + δ)| < ε
          rw [show 1 / 2 - (1 / 2 + δ) = -δ by ring, abs_neg, abs_of_pos hδ_pos]
          exact (min_le_left (ε / 2) (1 / 4 : ℝ)).trans_lt (by linarith)
      have hsub : {s : Set.Icc (0 : ℝ) 1 | s.val ≠ 1 / 2} ⊆
          {s : Set.Icc (0 : ℝ) 1 | g₁ s - g₂ s = 0} := heq_ne
      have h0 : g₁ t - g₂ t = 0 :=
        (isClosed_eq hcont continuous_const).closure_subset (closure_mono hsub ht_mem)
      exact sub_eq_zero.mp h0
    · have hnz : f₀ t ≠ 0 := by
        change (((t.val - 1 / 2 : ℝ) : ℂ) ≠ 0)
        exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr ht)
      exact mul_left_cancel₀ hnz hpt
  have hf₀_rreg : IsRightRegular f₀ := fun g₁ g₂ hg ↦ hf₀_reg (by
    simpa only [mul_comm f₀] using hg)
  have hu_apply : ∀ s : Set.Icc (0 : ℝ) 1,
      u s = ((s.val - 1 / 2 : ℝ) : ℂ) + ((1 / 8 : ℝ) : ℂ) * Complex.I := fun s ↦ rfl
  have hu_unit : IsUnit u := (ContinuousMap.isUnit_iff_forall_ne_zero u).mpr fun t h0 ↦ by
    have him : (u t).im = 1 / 8 := by
      rw [hu_apply]
      simp
    rw [h0, Complex.zero_im] at him
    norm_num at him
  have hu_dist : ‖u - f₀‖ < (1 / 4 : ℝ) := by
    have hle : ‖u - f₀‖ ≤ 1 / 8 := by
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
      change ‖u t - f₀ t‖ ≤ 1 / 8
      have hdiff : u t - f₀ t = ((1 / 8 : ℝ) : ℂ) * Complex.I := by
        rw [hu_apply]
        change (((t.val - 1 / 2 : ℝ) : ℂ) + ((1 / 8 : ℝ) : ℂ) * Complex.I) -
          ((t.val - 1 / 2 : ℝ) : ℂ) = ((1 / 8 : ℝ) : ℂ) * Complex.I
        ring
      rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    linarith
  exact ⟨hnt, hdense, NormedRing.isDedekindFiniteMonoid_of_dense_isUnit hdense,
    f₀, u, hf₀_not_unit, hf₀_reg, hf₀_rreg, hu_unit, hu_dist⟩

end ContinuousMap

namespace ContinuousLinearMap

private noncomputable def l2RightShift :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  let f : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    { toFun := fun x ↦ ⟨fun n ↦ match n with | 0 => 0 | n + 1 => x n, by
        have hs : Summable fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ) := (lp.memℓp x).summable (by norm_num)
        refine memℓp_gen ?_
        simp only [ENNReal.toReal_ofNat]
        rw [← summable_nat_add_iff 1]
        simpa using hs⟩
      map_add' := fun x y ↦ by
        ext n
        change (match n with | 0 => (0 : ℂ) | n + 1 => (x + y) n) =
          ((match n with | 0 => (0 : ℂ) | n + 1 => x n) +
            (match n with | 0 => (0 : ℂ) | n + 1 => y n))
        cases n with
        | zero => exact (zero_add 0).symm
        | succ k => rfl
      map_smul' := fun c x ↦ by
        ext n
        change (match n with | 0 => (0 : ℂ) | n + 1 => (c • x) n) =
          c • (match n with | 0 => (0 : ℂ) | n + 1 => x n)
        cases n with
        | zero => exact (smul_zero c).symm
        | succ k => rfl }
  LinearMap.mkContinuous f 1 fun x ↦ by
    rw [one_mul]
    refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg x) ?_
    rw [lp.norm_rpow_eq_tsum (by norm_num) x]
    have hs : Summable fun n : ℕ ↦
        ‖match n with | 0 => (0 : ℂ) | n + 1 => x n‖ ^ (2 : ℝ) := by
      rw [← summable_nat_add_iff 1]
      simpa using (lp.memℓp x).summable (by norm_num)
    have htsum : (∑' n : ℕ, ‖match n with | 0 => (0 : ℂ) | n + 1 => x n‖ ^ (2 : ℝ)) =
        ∑' n : ℕ, ‖x n‖ ^ (2 : ℝ) := by
      rw [hs.tsum_eq_zero_add]
      simp
    simpa [f, ENNReal.toReal_ofNat] using htsum.le

private noncomputable def l2LeftShift :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  let f : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    { toFun := fun x ↦ ⟨fun n ↦ x (n + 1), by
        refine memℓp_gen ?_
        simp only [ENNReal.toReal_ofNat]
        exact ((lp.memℓp x).summable (by norm_num)).comp_injective Nat.succ_injective⟩
      map_add' := fun x y ↦ by ext n; rfl
      map_smul' := fun c x ↦ by ext n; rfl }
  LinearMap.mkContinuous f 1 fun x ↦ by
    rw [one_mul]
    refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg x) ?_
    rw [lp.norm_rpow_eq_tsum (by norm_num) x]
    have hs : Summable fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ) := by
      simpa using (lp.memℓp x).summable (by norm_num)
    have hle : (∑' n : ℕ, ‖x (n + 1)‖ ^ (2 : ℝ)) ≤ ∑' n : ℕ, ‖x n‖ ^ (2 : ℝ) := by
      have heq := hs.tsum_eq_zero_add
      have hnonneg : 0 ≤ ‖x 0‖ ^ (2 : ℝ) := by positivity
      linarith [heq]
    simpa [f, ENNReal.toReal_ofNat] using hle

/-- The bounded operator algebra `lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2` is not
Dedekind-finite: the unilateral left shift `L` and right shift `R` satisfy `L * R = 1` while
`R * L ≠ 1`. -/
theorem not_isDedekindFiniteMonoid_lp_two_nat :
    ¬ IsDedekindFiniteMonoid (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) := by
  intro hdf
  have hLR : l2LeftShift * l2RightShift = 1 := by
    ext x n
    rfl
  have hRL : l2RightShift * l2LeftShift = 1 := mul_eq_one_symm hLR
  let e0 : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
  have h0 := congrArg (fun T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦ T e0 0) hRL
  change l2RightShift (l2LeftShift e0) 0 = e0 0 at h0
  have hlhs : l2RightShift (l2LeftShift e0) 0 = (0 : ℂ) := rfl
  have hrhs : e0 0 = (1 : ℂ) := by simp [e0]
  rw [hlhs, hrhs] at h0
  exact zero_ne_one h0

/-- The group of invertible operators on `lp (fun _ : ℕ ↦ ℂ) 2` is not norm-dense in
`lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2` (by contraposition with Rieffel's direct
finiteness criterion). -/
theorem not_dense_isUnit_lp_two_nat :
    ¬ Dense {T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 | IsUnit T} :=
  fun hdense ↦ not_isDedekindFiniteMonoid_lp_two_nat
    (NormedRing.isDedekindFiniteMonoid_of_dense_isUnit hdense)

end ContinuousLinearMap
