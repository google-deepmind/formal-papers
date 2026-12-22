module

public import PaperLib.Analysis.ODE.NonlocalLinearBVP.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.ProjIcc
import PaperLib.Analysis.ODE.Wronskian

/-!
# Companion System, Propagator Reduction, and Homogeneous Green's Function Equivalence

This module develops the companion-system Dyson propagator reduction and homogeneous Green's
function existence, uniqueness, and equivalence theory for `n`-th order linear two-point BVPs on
`[a, b]` (`a < b`):

1. **Companion system & Dyson propagator reduction**: embedding `T_n[M] u = σ` as an
   `n`-dimensional first-order linear system solved via `TauCeti.linearPropagator`.
2. **Homogeneous Green's function existence, uniqueness, and equivalence**: proving kernel
   uniqueness on `[a, b] × [a, b]` for all `1 ≤ n`, automatic joint continuity on `[a, b] × [a, b]`
   for `2 ≤ n`, and the three-way equivalence between existence of the homogeneous Green's
   function, triviality of the homogeneous kernel, and unique solvability of the unit-boundary
   problems `ω_i`.

## Main declarations

* `ODE.eqOn_of_isHomGreenFunctionOn`, `ODE.continuousOn_uncurry_of_isHomGreenFunctionOn`:
  uniqueness on `[a, b] × [a, b]` (`1 ≤ n`) and joint continuity (`2 ≤ n`).
* `ODE.exists_isHomGreenFunctionOn_iff_hom_unique`,
  `ODE.exists_isHomGreenFunctionOn_iff_existsUnique_unitBC`,
  `ODE.existsUnique_isHomGreenFunctionOn_iff`: three-way equivalence and existence/uniqueness.

## References

* Alberto Cabada, Lucía López-Somoza, Mouhcine Yousfi, *Constant sign Green's function of a
  second order perturbed periodic problem*, arXiv:2201.09843 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped intervalIntegral Matrix

namespace ODE

/-! ### 1. Companion System and Dyson Propagator Reduction -/

section CompanionSystem

private noncomputable def clampFun {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  f (Set.projIcc a b hab t)

private lemma continuous_clampFun {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) : Continuous (clampFun hab f) :=
  hf.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
    fun _ ↦ (Set.projIcc a b hab _).property

private lemma clampFun_eq_of_mem {a b t : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) (ht : t ∈ Icc a b) :
    clampFun hab f t = f t := by
  simp [clampFun, Set.projIcc_of_mem hab ht]

private noncomputable def companionMatrix {a b : ℝ} (hab : a ≤ b) (n : ℕ)
    (coeff : Fin n → ℝ → ℝ) (M : ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i.val + 1 < n then
      if j.val = i.val + 1 then 1 else 0
    else
      -(clampFun hab (coeff j) t + if j.val = 0 then M else 0)

private noncomputable def companionOp {a b : ℝ} (hab : a ≤ b) (n : ℕ)
    (coeff : Fin n → ℝ → ℝ) (M : ℝ) (t : ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (companionMatrix hab n coeff M t))

private lemma companionOp_apply {a b : ℝ} (hab : a ≤ b) (n : ℕ)
    (coeff : Fin n → ℝ → ℝ) (M : ℝ) (t : ℝ) (v : Fin n → ℝ) :
    companionOp hab n coeff M t v = companionMatrix hab n coeff M t *ᵥ v := by
  simp [companionOp]

private lemma continuous_companionMatrix {a b : ℝ} (hab : a ≤ b) (n : ℕ)
    {coeff : Fin n → ℝ → ℝ} (hcoeff : ∀ k : Fin n, ContinuousOn (coeff k) (Icc a b)) (M : ℝ) :
    Continuous (companionMatrix hab n coeff M) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [companionMatrix, Matrix.of_apply]
  split_ifs
  · exact continuous_const
  · exact continuous_const
  · exact ((continuous_clampFun hab (hcoeff j)).add continuous_const).neg
  · exact ((continuous_clampFun hab (hcoeff j)).add continuous_const).neg

private lemma continuous_companionOp {a b : ℝ} (hab : a ≤ b) (n : ℕ)
    {coeff : Fin n → ℝ → ℝ} (hcoeff : ∀ k : Fin n, ContinuousOn (coeff k) (Icc a b)) (M : ℝ) :
    Continuous (companionOp hab n coeff M) := by
  let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toLin'.toLinearMap
  exact L.continuous_of_finiteDimensional.comp (continuous_companionMatrix hab n hcoeff M)

private lemma companionOp_row_lt {a b : ℝ} (hab : a ≤ b) {n : ℕ}
    (coeff : Fin n → ℝ → ℝ) (M : ℝ) (f : ℝ → ℝ) (v : Fin n → ℝ) (t : ℝ)
    (i : Fin n) (hi : i.val + 1 < n) :
    (companionOp hab n coeff M t v + fun k : Fin n ↦ if k.val + 1 = n then f t else 0) i =
      v ⟨i.val + 1, hi⟩ := by
  have hne : i.val + 1 ≠ n := ne_of_lt hi
  simp only [Pi.add_apply, companionOp_apply, Matrix.mulVec, dotProduct, companionMatrix,
    Matrix.of_apply, hi, ↓reduceIte, hne, add_zero]
  rw [Finset.sum_eq_single ⟨i.val + 1, hi⟩]
  · simp
  · intro j _ hj
    have : j.val ≠ i.val + 1 := fun h ↦ hj (Fin.ext h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma companionOp_row_last {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 1 ≤ n)
    (coeff : Fin n → ℝ → ℝ) (M : ℝ) (f : ℝ → ℝ) (v : Fin n → ℝ) (t : ℝ) :
    (companionOp hab n coeff M t v + fun k : Fin n ↦ if k.val + 1 = n then f t else 0)
        ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ =
      -(∑ k : Fin n, clampFun hab (coeff k) t * v k) - M * v ⟨0, hn⟩ + f t := by
  have heq : n - 1 + 1 = n := Nat.sub_add_cancel hn
  simp only [Pi.add_apply, companionOp_apply, Matrix.mulVec, dotProduct, companionMatrix,
    Matrix.of_apply, heq, lt_self_iff_false, ↓reduceIte]
  have hsplit :
      (∑ x : Fin n, -(clampFun hab (coeff x) t + if x.val = 0 then M else 0) * v x) =
        -(∑ x : Fin n, clampFun hab (coeff x) t * v x) -
          ∑ x : Fin n, (if x.val = 0 then M else 0) * v x := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit]
  congr 2
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp
  · intro j _ hj
    have : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma hasDerivAt_pi_companion_iff {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 1 ≤ n)
    (coeff : Fin n → ℝ → ℝ) (M : ℝ) (f : ℝ → ℝ) (Y : ℝ → Fin n → ℝ) (t : ℝ) :
    HasDerivAt Y (companionOp hab n coeff M t (Y t) +
      (fun i : Fin n ↦ if i.val + 1 = n then f t else 0)) t ↔
    (∀ i : Fin n, (h : i.val + 1 < n) → HasDerivAt (fun τ ↦ Y τ i) (Y t ⟨i.val + 1, h⟩) t) ∧
    HasDerivAt (fun τ ↦ Y τ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
      (-(∑ k : Fin n, clampFun hab (coeff k) t * Y t k) - M * Y t ⟨0, hn⟩ + f t) t := by
  rw [hasDerivAt_pi]
  constructor
  · intro hY
    refine ⟨fun i hi ↦ (hY i).congr_deriv (companionOp_row_lt hab coeff M f (Y t) t i hi),
      (hY ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).congr_deriv
        (companionOp_row_last hab hn coeff M f (Y t) t)⟩
  · rintro ⟨hstep, hlast⟩ i
    by_cases hi : i.val + 1 < n
    · exact (hstep i hi).congr_deriv (companionOp_row_lt hab coeff M f (Y t) t i hi).symm
    · have hi_eq : i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ :=
        Fin.ext (by dsimp; have := i.isLt; omega)
      subst hi_eq
      exact hlast.congr_deriv (companionOp_row_last hab hn coeff M f (Y t) t).symm

private noncomputable def jetVec (a b : ℝ) (n : ℕ) (u : ℝ → ℝ) (t : ℝ) : Fin n → ℝ :=
  fun i ↦ iteratedDerivWithin (i : ℕ) u (Icc a b) t

private lemma continuousOn_sum_fin {ι : Type*} {s : Set ℝ} (t : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ t, ContinuousOn (f i) s) : ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert i t hi ih =>
    have hfun : (fun x ↦ ∑ j ∈ insert i t, f j x) = fun x ↦ f i x + ∑ j ∈ t, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [hfun]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma companion_sol_to_scalar {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 1 ≤ n)
    {coeff : Fin n → ℝ → ℝ} (hcoeff : ∀ k : Fin n, ContinuousOn (coeff k) (Icc a b)) (M : ℝ)
    {σ : ℝ → ℝ} (hσ : ContinuousOn σ (Icc a b)) {Y : ℝ → Fin n → ℝ}
    (hY : ∀ t : ℝ, HasDerivAt Y (companionOp hab.le n coeff M t (Y t) +
      (fun i : Fin n ↦ if i.val + 1 = n then clampFun hab.le σ t else 0)) t) :
    ContDiffOn ℝ n (fun t ↦ Y t ⟨0, hn⟩) (Icc a b) ∧
    (∀ (k : Fin n), ∀ t ∈ Icc a b,
      iteratedDerivWithin (k : ℕ) (fun τ ↦ Y τ ⟨0, hn⟩) (Icc a b) t = Y t k) ∧
    (∀ t ∈ Icc a b, monicNthOrderOpOn a b n coeff M (fun τ ↦ Y τ ⟨0, hn⟩) t = σ t) := by
  have hY_cont : ∀ i : Fin n, Continuous (fun t ↦ Y t i) := fun i ↦
    (continuous_apply i).comp (continuous_iff_continuousAt.mpr fun t ↦ (hY t).continuousAt)
  have hstep : ∀ (i : Fin n) (hi : i.val + 1 < n) (t : ℝ),
      HasDerivAt (fun τ ↦ Y τ i) (Y t ⟨i.val + 1, hi⟩) t := fun i hi t ↦
    ((hasDerivAt_pi_companion_iff hab.le hn coeff M (clampFun hab.le σ) Y t).mp (hY t)).1 i hi
  have hlast : ∀ t : ℝ, HasDerivAt (fun τ ↦ Y τ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
      (-(∑ k : Fin n, clampFun hab.le (coeff k) t * Y t k) -
        M * Y t ⟨0, hn⟩ + clampFun hab.le σ t) t := fun t ↦
    ((hasDerivAt_pi_companion_iff hab.le hn coeff M (clampFun hab.le σ) Y t).mp (hY t)).2
  have hderiv_eq : ∀ (k : Fin n), ∀ t ∈ Icc a b,
      iteratedDerivWithin (k : ℕ) (fun τ ↦ Y τ ⟨0, hn⟩) (Icc a b) t = Y t k := by
    intro ⟨k, hk⟩
    induction k with
    | zero => intro t _; simp
    | succ m ih =>
      intro t ht
      have hm : m < n := Nat.lt_of_succ_lt hk
      rw [iteratedDerivWithin_succ]
      have heq : EqOn (iteratedDerivWithin m (fun τ ↦ Y τ ⟨0, hn⟩) (Icc a b))
          (fun τ ↦ Y τ ⟨m, hm⟩) (Icc a b) := fun τ hτ ↦ ih hm τ hτ
      rw [derivWithin_congr heq (heq ht)]
      exact ((hstep ⟨m, hm⟩ hk t).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hab t ht)
  have hlast_cont : ContinuousOn (fun t ↦ -(∑ k : Fin n, clampFun hab.le (coeff k) t * Y t k) -
      M * Y t ⟨0, hn⟩ + clampFun hab.le σ t) (Icc a b) :=
    ((continuousOn_sum_fin Finset.univ fun k _ ↦
      (continuous_clampFun hab.le (hcoeff k)).continuousOn.mul (hY_cont k).continuousOn).neg.sub
      (continuousOn_const.mul (hY_cont ⟨0, hn⟩).continuousOn)).add
      (continuous_clampFun hab.le hσ).continuousOn
  have hY_cd : ∀ (m : ℕ) (k : Fin n), m + k.val ≤ n → ContDiffOn ℝ m (fun t ↦ Y t k) (Icc a b) := by
    intro m
    induction m with
    | zero => intro k _; exact contDiffOn_zero.mpr (hY_cont k).continuousOn
    | succ m ih =>
      intro k hmk
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)]
      by_cases hk : k.val + 1 < n
      · refine ⟨fun t ht ↦ (hstep k hk t).differentiableAt.differentiableWithinAt,
          by simp, ?_⟩
        refine (ih ⟨k.val + 1, hk⟩ (by dsimp; omega)).congr fun t ht ↦ ?_
        exact ((hstep k hk t).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hab t ht)
      · have hm0 : m = 0 := by omega
        have hk_eq : k = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ :=
          Fin.ext (by dsimp; have := k.isLt; omega)
        subst hm0; subst hk_eq
        refine ⟨fun t ht ↦ (hlast t).differentiableAt.differentiableWithinAt, by simp, ?_⟩
        rw [Nat.cast_zero, contDiffOn_zero]
        exact hlast_cont.congr fun t ht ↦
          ((hlast t).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hab t ht)
  refine ⟨hY_cd n ⟨0, hn⟩ (by simp), hderiv_eq, fun t ht ↦ ?_⟩
  simp only [monicNthOrderOpOn_apply]
  have hn_deriv : iteratedDerivWithin n (fun τ ↦ Y τ ⟨0, hn⟩) (Icc a b) t =
      -(∑ k : Fin n, coeff k t * Y t k) - M * Y t ⟨0, hn⟩ + σ t := by
    have hns : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    have hstepn : iteratedDerivWithin n (fun τ ↦ Y τ ⟨0, hn⟩) (Icc a b) t =
        derivWithin (iteratedDerivWithin (n - 1) (fun τ ↦ Y τ ⟨0, hn⟩) (Icc a b)) (Icc a b) t := by
      rw [← iteratedDerivWithin_succ, ← hns]
    rw [hstepn]
    have heq : EqOn (iteratedDerivWithin (n - 1) (fun τ ↦ Y τ ⟨0, hn⟩) (Icc a b))
        (fun τ ↦ Y τ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) (Icc a b) :=
      fun τ hτ ↦ hderiv_eq ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ τ hτ
    rw [derivWithin_congr heq (heq ht),
      ((hlast t).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hab t ht)]
    simp only [clampFun_eq_of_mem hab.le _ ht]
  rw [hn_deriv]
  have hsum : (∑ k : Fin n, coeff k t *
      iteratedDerivWithin (k : ℕ) (fun τ ↦ Y τ ⟨0, hn⟩) (Icc a b) t) =
      ∑ k : Fin n, coeff k t * Y t k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hderiv_eq k t ht]
  rw [hsum]
  ring

private lemma jetVec_eq_companion_sol {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 1 ≤ n)
    {coeff : Fin n → ℝ → ℝ} (hcoeff : ∀ k : Fin n, ContinuousOn (coeff k) (Icc a b)) (M : ℝ)
    {σ : ℝ → ℝ} (hσ : ContinuousOn σ (Icc a b)) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ n u (Icc a b))
    (hode : ∀ t ∈ Icc a b, monicNthOrderOpOn a b n coeff M u t = σ t) :
    ∀ t ∈ Icc a b, jetVec a b n u t =
      TauCeti.linearPropagator (companionOp hab.le n coeff M) t a (jetVec a b n u a) +
        ∫ s in a..t, TauCeti.linearPropagator (companionOp hab.le n coeff M) t s
          (fun i : Fin n ↦ if i.val + 1 = n then clampFun hab.le σ s else 0) := by
  let A := companionOp hab.le n coeff M
  have hA : Continuous A := continuous_companionOp hab.le n hcoeff M
  let F : ℝ → Fin n → ℝ := fun s i ↦ if i.val + 1 = n then clampFun hab.le σ s else 0
  have hF : Continuous F := by
    rw [continuous_pi_iff]
    intro i
    by_cases hi : i.val + 1 = n
    · simpa [F, hi] using continuous_clampFun hab.le hσ
    · simpa [F, hi] using continuous_const
  let Z : ℝ → Fin n → ℝ := fun t ↦
    TauCeti.linearPropagator A t a (jetVec a b n u a) +
      ∫ s in a..t, TauCeti.linearPropagator A t s (F s)
  have hZ : ∀ t : ℝ, HasDerivAt Z (A t (Z t) + F t) t :=
    fun t ↦ TauCeti.hasDerivAt_linearPropagator_apply_add_integral hA hF a (jetVec a b n u a) t
  have hZa : Z a = jetVec a b n u a := by
    simp [Z, TauCeti.linearPropagator_self hA a]
  let W : ℝ → Fin n → ℝ := fun t ↦ jetVec a b n u t - Z t
  have hjet_deriv : ∀ t ∈ Icc a b,
      HasDerivWithinAt (jetVec a b n u) (A t (jetVec a b n u t) + F t) (Icc a b) t := by
    intro t ht
    rw [hasDerivWithinAt_pi]
    intro i
    have hdiff_i : DifferentiableWithinAt ℝ (iteratedDerivWithin (i : ℕ) u (Icc a b)) (Icc a b) t :=
      hu.differentiableOn_iteratedDerivWithin (by exact_mod_cast i.isLt) (uniqueDiffOn_Icc hab) t ht
    have hderiv_i : HasDerivWithinAt (fun x ↦ jetVec a b n u x i)
        (iteratedDerivWithin (i.val + 1) u (Icc a b) t) (Icc a b) t := by
      simpa only [jetVec, iteratedDerivWithin_succ] using hdiff_i.hasDerivWithinAt
    by_cases hi : i.val + 1 < n
    · exact hderiv_i.congr_deriv
        (companionOp_row_lt hab.le coeff M (clampFun hab.le σ) (jetVec a b n u t) t i hi).symm
    · have hi_eq : i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ :=
        Fin.ext (by dsimp; have := i.isLt; omega)
      subst hi_eq
      refine hderiv_i.congr_deriv ?_
      have hlast := companionOp_row_last hab.le hn coeff M (clampFun hab.le σ) (jetVec a b n u t) t
      rw [hlast]
      simp only [clampFun_eq_of_mem hab.le _ ht, jetVec]
      have hns : n - 1 + 1 = n := Nat.sub_add_cancel hn
      rw [hns]
      have hode_t := hode t ht
      simp only [monicNthOrderOpOn_apply, iteratedDerivWithin_zero] at hode_t ⊢
      linarith
  let V : ℝ → Fin n → ℝ := fun t ↦ TauCeti.linearPropagator A a t (W t)
  have hV_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt V 0 (Icc a b) t := by
    intro t ht
    have hW : HasDerivWithinAt W (A t (W t)) (Icc a b) t := by
      have := (hjet_deriv t ht).sub (hZ t).hasDerivWithinAt
      refine this.congr_deriv ?_
      simp only [W, map_sub]; abel
    have hprop := (TauCeti.hasDerivAt_linearPropagator_right hA a t).hasDerivWithinAt (s := Icc a b)
    refine (hprop.clm_apply hW).congr_deriv ?_
    change -(TauCeti.linearPropagator A a t * A t) (W t) +
        (TauCeti.linearPropagator A a t) (A t (W t)) = 0
    exact neg_add_cancel _
  have hV_const : ∀ t ∈ Icc a b, V t = V a := by
    intro t ht
    have hdiff : DifferentiableOn ℝ V (Icc a b) :=
      fun τ hτ ↦ (hV_deriv τ hτ).differentiableWithinAt
    have hzero : ∀ τ ∈ Icc a b, fderivWithin ℝ V (Icc a b) τ = 0 := by
      intro τ hτ
      rw [(hV_deriv τ hτ).hasFDerivWithinAt.fderivWithin ((uniqueDiffOn_Icc hab) τ hτ)]
      ext x; simp
    exact (convex_Icc a b).is_const_of_fderivWithin_eq_zero hdiff hzero ht (left_mem_Icc.mpr hab.le)
  intro t ht
  have hVt : V t = 0 := by
    rw [hV_const t ht]
    simp [V, W, hZa]
  have hWt : W t = 0 := by
    calc W t = (1 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (W t) := rfl
      _ = (TauCeti.linearPropagator A t a * TauCeti.linearPropagator A a t) (W t) := by
            rw [TauCeti.linearPropagator_mul_swap hA t a]
      _ = TauCeti.linearPropagator A t a (V t) := rfl
      _ = 0 := by rw [hVt, map_zero]
  exact sub_eq_zero.mp hWt

private noncomputable def boundaryMatrix {a b : ℝ} (hab : a ≤ b) (n : ℕ)
    (coeff : Fin n → ℝ → ℝ) (M : ℝ) (α β : Fin n → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of α +
    Matrix.of β * LinearMap.toMatrix'
      (TauCeti.linearPropagator (companionOp hab n coeff M) b a).toLinearMap

private lemma twoPointBoundaryFunctional_eq_mulVec {a b : ℝ} (n : ℕ)
    (α β : Fin n → Fin n → ℝ) (u : ℝ → ℝ) (i : Fin n) :
    twoPointBoundaryFunctional a b n (α i) (β i) u =
      (Matrix.of α *ᵥ jetVec a b n u a + Matrix.of β *ᵥ jetVec a b n u b) i := by
  simp only [twoPointBoundaryFunctional_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply, jetVec, Finset.sum_add_distrib]

private lemma boundaryVec_inhom_sol {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 1 ≤ n)
    {coeff : Fin n → ℝ → ℝ} (hcoeff : ∀ k : Fin n, ContinuousOn (coeff k) (Icc a b)) (M : ℝ)
    (α β : Fin n → Fin n → ℝ) {σ : ℝ → ℝ} (hσ : ContinuousOn σ (Icc a b)) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ n u (Icc a b))
    (hode : ∀ t ∈ Icc a b, monicNthOrderOpOn a b n coeff M u t = σ t) (i : Fin n) :
    twoPointBoundaryFunctional a b n (α i) (β i) u =
      (boundaryMatrix hab.le n coeff M α β *ᵥ jetVec a b n u a +
        Matrix.of β *ᵥ ∫ s in a..b, TauCeti.linearPropagator (companionOp hab.le n coeff M) b s
          (fun k : Fin n ↦ if k.val + 1 = n then clampFun hab.le σ s else 0)) i := by
  rw [twoPointBoundaryFunctional_eq_mulVec,
    jetVec_eq_companion_sol hab hn hcoeff M hσ hu hode b (right_mem_Icc.mpr hab.le),
    Matrix.mulVec_add, ← add_assoc, boundaryMatrix, Matrix.add_mulVec]
  have hlin : LinearMap.toMatrix'
      (TauCeti.linearPropagator (companionOp hab.le n coeff M) b a).toLinearMap *ᵥ
      jetVec a b n u a =
      TauCeti.linearPropagator (companionOp hab.le n coeff M) b a (jetVec a b n u a) := by
    rw [← Matrix.mulVecLin_apply, LinearMap.mulVecLin_toMatrix']; rfl
  have hbm : Matrix.of β *ᵥ TauCeti.linearPropagator (companionOp hab.le n coeff M) b a
      (jetVec a b n u a) =
      (Matrix.of β * LinearMap.toMatrix'
        (TauCeti.linearPropagator (companionOp hab.le n coeff M) b a).toLinearMap) *ᵥ
        jetVec a b n u a := by
    rw [← hlin, Matrix.mulVec_mulVec]
  rw [hbm]

private lemma boundaryVec_hom_sol {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 1 ≤ n)
    {coeff : Fin n → ℝ → ℝ} (hcoeff : ∀ k : Fin n, ContinuousOn (coeff k) (Icc a b)) (M : ℝ)
    (α β : Fin n → Fin n → ℝ) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ n u (Icc a b))
    (hode : ∀ t ∈ Icc a b, monicNthOrderOpOn a b n coeff M u t = 0) (i : Fin n) :
    twoPointBoundaryFunctional a b n (α i) (β i) u =
      (boundaryMatrix hab.le n coeff M α β *ᵥ jetVec a b n u a) i := by
  have hb := boundaryVec_inhom_sol hab hn hcoeff M α β continuousOn_const hu hode i
  have hint0 : (∫ s in a..b, TauCeti.linearPropagator (companionOp hab.le n coeff M) b s
      (fun k : Fin n ↦ if k.val + 1 = n then clampFun hab.le (fun _ : ℝ ↦ (0 : ℝ)) s else 0)) =
      0 := by
    have hfun : (fun s ↦ TauCeti.linearPropagator (companionOp hab.le n coeff M) b s
        (fun k : Fin n ↦ if k.val + 1 = n then clampFun hab.le (fun _ : ℝ ↦ (0 : ℝ)) s else 0)) =
        fun _ ↦ 0 := by
      ext s k
      have h0 : (fun j : Fin n ↦
          if j.val + 1 = n then clampFun hab.le (fun _ : ℝ ↦ (0 : ℝ)) s else 0) = 0 := by
        ext j; simp [clampFun]
      rw [h0, map_zero]
    rw [hfun]
    exact intervalIntegral.integral_zero
  rw [hint0, Matrix.mulVec_zero, add_zero] at hb
  exact hb

private lemma isInhomTwoPointBVPSol_companion {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 1 ≤ n)
    {coeff : Fin n → ℝ → ℝ} (hcoeff : ∀ k : Fin n, ContinuousOn (coeff k) (Icc a b)) (M : ℝ)
    (α β : Fin n → Fin n → ℝ) (v₀ : Fin n → ℝ) :
    let A := companionOp hab.le n coeff M
    let u : ℝ → ℝ := fun t ↦ TauCeti.linearPropagator A t a v₀ ⟨0, hn⟩
    ContDiffOn ℝ n u (Icc a b) ∧
    (∀ t ∈ Icc a b, monicNthOrderOpOn a b n coeff M u t = 0) ∧
    (∀ i : Fin n, twoPointBoundaryFunctional a b n (α i) (β i) u =
      (boundaryMatrix hab.le n coeff M α β *ᵥ v₀) i) := by
  let A := companionOp hab.le n coeff M
  have hA : Continuous A := continuous_companionOp hab.le n hcoeff M
  let Y : ℝ → Fin n → ℝ := fun t ↦ TauCeti.linearPropagator A t a v₀
  have hY : ∀ t : ℝ, HasDerivAt Y (A t (Y t) +
      (fun i : Fin n ↦ if i.val + 1 =
          n then clampFun hab.le (fun _ : ℝ ↦ (0 : ℝ)) t else 0)) t := by
    intro t
    have h1 := TauCeti.hasDerivAt_linearPropagator_apply hA a v₀ t
    have h0 : (fun i : Fin n ↦
        if i.val + 1 = n then clampFun hab.le (fun _ : ℝ ↦ (0 : ℝ)) t else 0) = 0 := by
      ext i; simp [clampFun]
    rw [h0, add_zero]
    exact h1
  have ⟨hcd, hjet, hode⟩ := companion_sol_to_scalar hab hn hcoeff M continuousOn_const hY
  have hjet_a : jetVec a b n (fun t ↦ Y t ⟨0, hn⟩) a = v₀ := by
    ext k
    rw [jetVec, hjet k a (left_mem_Icc.mpr hab.le)]
    simp [Y, TauCeti.linearPropagator_self hA a]
  refine ⟨hcd, hode, fun i ↦ ?_⟩
  rw [boundaryVec_hom_sol hab hn hcoeff M α β hcd hode i, hjet_a]

private lemma isUnit_boundaryMatrix_iff_hom_unique {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 1 ≤ n)
    {coeff : Fin n → ℝ → ℝ} (hcoeff : ∀ k : Fin n, ContinuousOn (coeff k) (Icc a b)) (M : ℝ)
    (α β : Fin n → Fin n → ℝ) :
    IsUnit (boundaryMatrix hab.le n coeff M α β) ↔
      ∀ u, IsHomTwoPointBVPSol a b n coeff M α β u → EqOn u 0 (Icc a b) := by
  let D := boundaryMatrix hab.le n coeff M α β
  constructor
  · intro hD u ⟨hcd, hode, hbc⟩ t ht
    have hDv : D *ᵥ jetVec a b n u a = 0 := by
      ext i; rw [← boundaryVec_hom_sol hab hn hcoeff M α β hcd hode i]; exact hbc i
    have hv0 : jetVec a b n u a = 0 := by
      have hdet : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD
      calc jetVec a b n u a = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ jetVec a b n u a := by simp
        _ = (D⁻¹ * D) *ᵥ jetVec a b n u a := by rw [Matrix.nonsing_inv_mul D hdet]
        _ = D⁻¹ *ᵥ (D *ᵥ jetVec a b n u a) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hDv, Matrix.mulVec_zero]
    have hjb := jetVec_eq_companion_sol hab hn hcoeff M continuousOn_const hcd hode t ht
    have hint0 : (∫ s in a..t, TauCeti.linearPropagator (companionOp hab.le n coeff M) t s
        (fun k : Fin n ↦ if k.val + 1 = n then clampFun hab.le (fun _ : ℝ ↦ (0 : ℝ)) s else 0)) =
        0 := by
      have hfun : (fun s ↦ TauCeti.linearPropagator (companionOp hab.le n coeff M) t s
          (fun k : Fin n ↦ if k.val + 1 = n then clampFun hab.le (fun _ : ℝ ↦ (0 : ℝ)) s else 0)) =
          fun _ ↦ 0 := by
        ext s k
        have h0 : (fun j : Fin n ↦
            if j.val + 1 = n then clampFun hab.le (fun _ : ℝ ↦ (0 : ℝ)) s else 0) = 0 := by
          ext j; simp [clampFun]
        rw [h0, map_zero]
      rw [hfun]
      exact intervalIntegral.integral_zero
    rw [hv0, map_zero, hint0, add_zero] at hjb
    have h0 := congrFun hjb ⟨0, hn⟩
    simpa [jetVec] using h0
  · intro huniq
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨v₀, hv₀_ne, hv₀_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have ⟨hcd, hode, hbc⟩ := isInhomTwoPointBVPSol_companion hab hn hcoeff M α β v₀
    let A := companionOp hab.le n coeff M
    have hA : Continuous A := continuous_companionOp hab.le n hcoeff M
    let u : ℝ → ℝ := fun t ↦ TauCeti.linearPropagator A t a v₀ ⟨0, hn⟩
    have hsol : IsHomTwoPointBVPSol a b n coeff M α β u :=
      ⟨hcd, hode, fun i ↦ by rw [hbc i, hv₀_mul]; rfl⟩
    have hu0 : EqOn u 0 (Icc a b) := huniq u hsol
    have hjet0 : jetVec a b n u a = 0 := by
      ext k
      have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
      have hcon := iteratedDerivWithin_congr (f := u) (g := 0) (s := Icc a b) (n := (k : ℕ)) hu0 ha
      simpa [jetVec] using hcon
    have hu_deriv := (companion_sol_to_scalar hab hn hcoeff M continuousOn_const
      (σ := fun _ ↦ 0) fun t ↦ by
        have h1 := TauCeti.hasDerivAt_linearPropagator_apply hA a v₀ t
        have h0 : (fun i : Fin n ↦
            if i.val + 1 = n then clampFun hab.le (fun _ : ℝ ↦ (0 : ℝ)) t else 0) = 0 := by
          ext i; simp [clampFun]
        rw [h0, add_zero]
        exact h1).2.1
    have hv₀0 : v₀ = 0 := by
      ext k
      have hk := hu_deriv k a (left_mem_Icc.mpr hab.le)
      have hjk : iteratedDerivWithin (k : ℕ) u (Icc a b) a = 0 := by
        simpa [jetVec] using congrFun hjet0 k
      rw [hjk, TauCeti.linearPropagator_self hA a, one_apply_eq_self] at hk
      exact hk.symm
    exact hv₀_ne hv₀0

private lemma isUnit_boundaryMatrix_iff_existsUnique_unitBC {a b : ℝ} (hab : a < b) {n : ℕ}
    (hn : 1 ≤ n) {coeff : Fin n → ℝ → ℝ} (hcoeff : ∀ k : Fin n, ContinuousOn (coeff k) (Icc a b))
    (M : ℝ) (α β : Fin n → Fin n → ℝ) :
    IsUnit (boundaryMatrix hab.le n coeff M α β) ↔
      ∀ i : Fin n, ∃! ω : ℝ → ℝ, EqOn ω (fun t ↦ if t ∈ Icc a b then ω t else 0) univ ∧
        IsInhomTwoPointBVPSol a b n coeff M α β 0 (fun j ↦ if j = i then 1 else 0) ω := by
  let D := boundaryMatrix hab.le n coeff M α β
  constructor
  · intro hD i
    have hD_det : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD
    let ei : Fin n → ℝ := fun j ↦ if j = i then 1 else 0
    let v₀ : Fin n → ℝ := D⁻¹ *ᵥ ei
    have ⟨hcd, hode, hbc⟩ := isInhomTwoPointBVPSol_companion hab hn hcoeff M α β v₀
    let A := companionOp hab.le n coeff M
    let ω₀ : ℝ → ℝ := fun t ↦ if t ∈ Icc a b then TauCeti.linearPropagator A t a v₀ ⟨0, hn⟩ else 0
    have heq : EqOn ω₀ (fun t ↦ TauCeti.linearPropagator A t a v₀ ⟨0, hn⟩) (Icc a b) :=
      fun t ht ↦ ite_eq_left ht
    have hcd0 : ContDiffOn ℝ n ω₀ (Icc a b) := hcd.congr heq
    have hode0 : ∀ t ∈ Icc a b, monicNthOrderOpOn a b n coeff M ω₀ t = 0 := fun t ht ↦ by
      rw [monicNthOrderOpOn_congr n coeff M heq ht]; exact hode t ht
    have hbc0 : ∀ j : Fin n, twoPointBoundaryFunctional a b n (α j) (β j) ω₀ = ei j := fun j ↦ by
      rw [twoPointBoundaryFunctional_congr hab.le n (α j) (β j) heq, hbc j]
      dsimp only [v₀]
      have hmul : D *ᵥ (D⁻¹ *ᵥ ei) = ei := by
        calc D *ᵥ (D⁻¹ *ᵥ ei) = (D * D⁻¹) *ᵥ ei := by rw [Matrix.mulVec_mulVec]
          _ = 1 *ᵥ ei := by rw [Matrix.mul_nonsing_inv D hD_det]
          _ = ei := Matrix.one_mulVec ei
      rw [hmul]
    refine ⟨ω₀, ⟨fun t _ ↦ by dsimp [ω₀]; split_ifs <;> rfl, hcd0, hode0, hbc0⟩, ?_⟩
    rintro ω ⟨hω_zero, hω_sol⟩
    have hsub := isHomTwoPointBVPSol_sub hab n coeff M α β hω_sol ⟨hcd0, hode0, hbc0⟩
    have hhom_u := (isUnit_boundaryMatrix_iff_hom_unique hab hn hcoeff M α β).mp hD (ω - ω₀) hsub
    ext t
    by_cases ht : t ∈ Icc a b
    · exact sub_eq_zero.mp (hhom_u ht)
    · have h1 := hω_zero (mem_univ t)
      simp only [ht, ↓reduceIte] at h1
      simp only [ω₀, ht, ↓reduceIte, h1]
  · intro hex
    rw [isUnit_boundaryMatrix_iff_hom_unique hab hn hcoeff M α β]
    intro u hu
    rcases n with _ | m
    · omega
    · obtain ⟨ω, ⟨_, hω_sol⟩, hω_uniq⟩ := hex ⟨0, hn⟩
      let ω_zero : ℝ → ℝ := fun t ↦ if t ∈ Icc a b then ω t + u t else 0
      have heq_sum : EqOn ω_zero (ω + u) (Icc a b) :=
        fun t ht ↦ ite_eq_left ht
      have hsol_sum : IsInhomTwoPointBVPSol a b (m + 1) coeff M α β 0
          (fun j ↦ if j = ⟨0, hn⟩ then 1 else 0) ω_zero := by
        have hadd := isInhomTwoPointBVPSol_add hab (m + 1) coeff M α β hω_sol
          ((isHomTwoPointBVPSol_iff_inhom_zero a b (m + 1) coeff M α β u).mp hu)
        refine ⟨hadd.1.congr heq_sum, fun t ht ↦ ?_, fun j ↦ ?_⟩
        · rw [monicNthOrderOpOn_congr (m + 1) coeff M heq_sum ht, hadd.2.1 t ht]; simp
        · rw [twoPointBoundaryFunctional_congr hab.le (m + 1) (α j) (β j) heq_sum, hadd.2.2 j]; simp
      have huniq_eq := hω_uniq ω_zero ⟨fun t _ ↦ by dsimp [ω_zero]; split_ifs <;> rfl, hsol_sum⟩
      intro t ht
      have h1 := congrFun huniq_eq t
      dsimp only [ω_zero] at h1
      rw [ite_eq_left ht] at h1
      change u t = 0
      linarith

end CompanionSystem

/-! ### 2. Homogeneous Green's Function: Construction, Uniqueness, and Three-Way Equivalence -/

section HomGreenEquivalence

private noncomputable def evalCoordCLM (n : ℕ) (i : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)

private lemma evalCoordCLM_apply (n : ℕ) (i : Fin n) (v : Fin n → ℝ) :
    evalCoordCLM n i v = v i := rfl

private noncomputable def constructedGreenBase {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 1 ≤ n)
    (coeff : Fin n → ℝ → ℝ) (M : ℝ) (α β : Fin n → Fin n → ℝ) (t s : ℝ) : ℝ :=
  let A := companionOp hab n coeff M
  let D := boundaryMatrix hab n coeff M α β
  let eLast : Fin n → ℝ := fun k ↦ if k.val + 1 = n then 1 else 0
  let v₀ : Fin n → ℝ := -(D⁻¹ *ᵥ (Matrix.of β *ᵥ (TauCeti.linearPropagator A b s eLast)))
  TauCeti.linearPropagator A t a v₀ ⟨0, hn⟩

private noncomputable def constructedGreen {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 1 ≤ n)
    (coeff : Fin n → ℝ → ℝ) (M : ℝ) (α β : Fin n → Fin n → ℝ) (t s : ℝ) : ℝ :=
  let A := companionOp hab n coeff M
  let eLast : Fin n → ℝ := fun k ↦ if k.val + 1 = n then 1 else 0
  let base : ℝ := constructedGreenBase hab hn coeff M α β t s
  if s ≤ t then base + TauCeti.linearPropagator A t s eLast ⟨0, hn⟩ else base

private lemma continuous_constructedGreenBase {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 1 ≤ n)
    {coeff : Fin n → ℝ → ℝ} (hcoeff : ∀ k : Fin n, ContinuousOn (coeff k) (Icc a b)) (M : ℝ)
    (α β : Fin n → Fin n → ℝ) :
    Continuous (Function.uncurry (constructedGreenBase hab hn coeff M α β)) := by
  let A := companionOp hab n coeff M
  have hA : Continuous A := continuous_companionOp hab n hcoeff M
  let D := boundaryMatrix hab n coeff M α β
  let eLast : Fin n → ℝ := fun k ↦ if k.val + 1 = n then 1 else 0
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' (-(D⁻¹ * Matrix.of β)))
  have hprop : Continuous (fun q : ℝ × ℝ ↦ TauCeti.linearPropagator A q.1 q.2) :=
    TauCeti.continuous_linearPropagator hA
  let vFn : ℝ → Fin n → ℝ :=
    fun s ↦ -(D⁻¹ *ᵥ (Matrix.of β *ᵥ (TauCeti.linearPropagator A b s eLast)))
  have hv₀ : Continuous vFn := by
    have hfun : vFn = fun s ↦ L (TauCeti.linearPropagator A b s eLast) := by
      ext s i; simp [vFn, L, Matrix.mulVec_mulVec]
    rw [hfun]
    exact L.continuous.comp
      ((hprop.comp ((continuous_const : Continuous fun _ : ℝ ↦ b).prodMk continuous_id)).clm_apply
        (continuous_const : Continuous fun _ : ℝ ↦ eLast))
  have hprop_fst : Continuous (fun p : ℝ × ℝ ↦ TauCeti.linearPropagator A p.1 a) :=
    hprop.comp (continuous_fst.prodMk (continuous_const : Continuous fun _ : ℝ × ℝ ↦ a))
  exact (continuous_apply ⟨0, hn⟩).comp (hprop_fst.clm_apply (hv₀.comp continuous_snd))

private lemma constructedGreen_continuousOn_lower {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 1 ≤ n)
    {coeff : Fin n → ℝ → ℝ} (hcoeff : ∀ k : Fin n, ContinuousOn (coeff k) (Icc a b)) (M : ℝ)
    (α β : Fin n → Fin n → ℝ) :
    ContinuousOn (Function.uncurry (constructedGreen hab hn coeff M α β))
      {p : ℝ × ℝ | p ∈ Icc a b ×ˢ Icc a b ∧ p.2 ≤ p.1} := by
  let A := companionOp hab n coeff M
  have hA : Continuous A := continuous_companionOp hab n hcoeff M
  let eLast : Fin n → ℝ := fun k ↦ if k.val + 1 = n then 1 else 0
  have hprop : Continuous (fun q : ℝ × ℝ ↦ TauCeti.linearPropagator A q.1 q.2) :=
    TauCeti.continuous_linearPropagator hA
  have hbase : Continuous (Function.uncurry (constructedGreenBase hab hn coeff M α β)) :=
    continuous_constructedGreenBase hab hn hcoeff M α β
  have hstep : Continuous (fun p : ℝ × ℝ ↦ TauCeti.linearPropagator A p.1 p.2 eLast ⟨0, hn⟩) :=
    (continuous_apply (ι := Fin n) (A := fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).comp
      (hprop.clm_apply (continuous_const : Continuous fun _ : ℝ × ℝ ↦ eLast))
  refine (hbase.add hstep).continuousOn.congr fun p hp ↦ ?_
  dsimp only [Function.uncurry, constructedGreen, Pi.add_apply]
  exact ite_eq_left hp.2

private lemma constructedGreen_upper_continuousOn {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 1 ≤ n)
    {coeff : Fin n → ℝ → ℝ} (hcoeff : ∀ k : Fin n, ContinuousOn (coeff k) (Icc a b)) (M : ℝ)
    (α β : Fin n → Fin n → ℝ) :
    ContinuousOn (Function.uncurry (constructedGreenBase hab hn coeff M α β))
        {p : ℝ × ℝ | p ∈ Icc a b ×ˢ Icc a b ∧ p.1 ≤ p.2} ∧
      ∀ p ∈ Icc a b ×ˢ Icc a b, p.1 < p.2 →
        constructedGreen hab hn coeff M α β p.1 p.2 =
          constructedGreenBase hab hn coeff M α β p.1 p.2 := by
  refine ⟨(continuous_constructedGreenBase hab hn hcoeff M α β).continuousOn, fun p _ hlt ↦ ?_⟩
  dsimp only [constructedGreen]
  exact ite_eq_right (not_le.mpr hlt)

private lemma constructedGreen_continuousOn_of_two_le {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 2 ≤ n)
    {coeff : Fin n → ℝ → ℝ} (hcoeff : ∀ k : Fin n, ContinuousOn (coeff k) (Icc a b)) (M : ℝ)
    (α β : Fin n → Fin n → ℝ) :
    ContinuousOn (Function.uncurry (constructedGreen hab (by omega) coeff M α β))
      (Icc a b ×ˢ Icc a b) := by
  have hn1 : 1 ≤ n := by omega
  have hA : Continuous (companionOp hab n coeff M) := continuous_companionOp hab n hcoeff M
  have hbase : Continuous (Function.uncurry (constructedGreenBase hab hn1 coeff M α β)) :=
    continuous_constructedGreenBase hab hn1 hcoeff M α β
  have hlower := constructedGreen_continuousOn_lower hab hn1 hcoeff M α β
  have hupper : ContinuousOn (Function.uncurry (constructedGreen hab hn1 coeff M α β))
      {p : ℝ × ℝ | p ∈ Icc a b ×ˢ Icc a b ∧ p.1 ≤ p.2} := by
    refine hbase.continuousOn.congr fun p hp ↦ ?_
    dsimp only [Function.uncurry, constructedGreen]
    by_cases hle : p.2 ≤ p.1
    · have heq : p.1 = p.2 := le_antisymm hp.2 hle
      rw [ite_eq_left hle, heq,
        TauCeti.linearPropagator_self hA p.2, one_apply_eq_self]
      have hne : (0 : ℕ) + 1 ≠ n := by omega
      simp [hne]
    · exact ite_eq_right hle
  have hunion : Icc a b ×ˢ Icc a b =
      {p : ℝ × ℝ | p ∈ Icc a b ×ˢ Icc a b ∧ p.2 ≤ p.1} ∪
      {p : ℝ × ℝ | p ∈ Icc a b ×ˢ Icc a b ∧ p.1 ≤ p.2} := by
    ext p
    simp only [mem_union, mem_ofPred_eq]
    constructor
    · intro hp; rcases le_total p.2 p.1 with h | h <;> [exact Or.inl ⟨hp, h⟩; exact Or.inr ⟨hp, h⟩]
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hc1 : IsClosed {p : ℝ × ℝ | p ∈ Icc a b ×ˢ Icc a b ∧ p.2 ≤ p.1} :=
    (isClosed_Icc.prod isClosed_Icc).inter (isClosed_le continuous_snd continuous_fst)
  have hc2 : IsClosed {p : ℝ × ℝ | p ∈ Icc a b ×ˢ Icc a b ∧ p.1 ≤ p.2} :=
    (isClosed_Icc.prod isClosed_Icc).inter (isClosed_le continuous_fst continuous_snd)
  rw [hunion]
  exact hlower.union_of_isClosed hupper hc1 hc2

private lemma constructedGreen_isHomGreenFunctionOn {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 1 ≤ n)
    {coeff : Fin n → ℝ → ℝ} (hcoeff : ∀ k : Fin n, ContinuousOn (coeff k) (Icc a b)) (M : ℝ)
    (α β : Fin n → Fin n → ℝ)
    (hD : IsUnit (boundaryMatrix hab.le n coeff M α β)) :
    IsHomGreenFunctionOn a b n coeff M α β (constructedGreen hab.le hn coeff M α β) := by
  let A := companionOp hab.le n coeff M
  have hA : Continuous A := continuous_companionOp hab.le n hcoeff M
  let D := boundaryMatrix hab.le n coeff M α β
  have hD_det : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD
  have hDDinv : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D hD_det
  let eLast : Fin n → ℝ := fun k ↦ if k.val + 1 = n then 1 else 0
  let v₀ : ℝ → Fin n → ℝ :=
    fun s ↦ -(D⁻¹ *ᵥ (Matrix.of β *ᵥ (TauCeti.linearPropagator A b s eLast)))
  have hprop : Continuous (fun q : ℝ × ℝ ↦ TauCeti.linearPropagator A q.1 q.2) :=
    TauCeti.continuous_linearPropagator hA
  have hv₀ : Continuous v₀ := by
    let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
      LinearMap.toContinuousLinearMap (Matrix.toLin' (-(D⁻¹ * Matrix.of β)))
    have hfun : v₀ = fun s ↦ L (TauCeti.linearPropagator A b s eLast) := by
      ext s i; simp [v₀, L, Matrix.mulVec_mulVec]
    rw [hfun]
    exact L.continuous.comp
      ((hprop.comp ((continuous_const : Continuous fun _ : ℝ ↦ b).prodMk continuous_id)).clm_apply
        (continuous_const : Continuous fun _ : ℝ ↦ eLast))
  refine ⟨constructedGreen_continuousOn_lower hab.le hn hcoeff M α β,
    ⟨constructedGreenBase hab.le hn coeff M α β,
      constructedGreen_upper_continuousOn hab.le hn hcoeff M α β⟩, ?_⟩
  intro σ hσ
  let σtilde : ℝ → ℝ := clampFun hab.le σ
  have hσtilde : Continuous σtilde := continuous_clampFun hab.le hσ
  let F : ℝ → Fin n → ℝ := fun s ↦ σtilde s • eLast
  have hF : Continuous F := hσtilde.smul continuous_const
  let x₀ : Fin n → ℝ := ∫ s in a..b, σtilde s • v₀ s
  let Y : ℝ → Fin n → ℝ := fun t ↦
    TauCeti.linearPropagator A t a x₀ + ∫ s in a..t, TauCeti.linearPropagator A t s (F s)
  have hY_deriv : ∀ t : ℝ, HasDerivAt Y (A t (Y t) + F t) t :=
    fun t ↦ TauCeti.hasDerivAt_linearPropagator_apply_add_integral hA hF a x₀ t
  have hY_deriv' : ∀ t : ℝ, HasDerivAt Y (A t (Y t) +
      (fun i : Fin n ↦ if i.val + 1 = n then clampFun hab.le σ t else 0)) t := fun t ↦ by
    convert hY_deriv t using 2
    ext i; simp [F, eLast, σtilde]
  have ⟨hcdY, hjetY, hodeY⟩ := companion_sol_to_scalar hab hn hcoeff M hσ hY_deriv'
  have hcont_prop : ∀ t : ℝ,
      Continuous (fun s ↦ TauCeti.linearPropagator A t s (F s)) := fun t ↦
    (hprop.comp ((continuous_const : Continuous fun _ : ℝ ↦ t).prodMk continuous_id)).clm_apply hF
  have hint_base : IntervalIntegrable (fun s ↦ σtilde s • v₀ s) volume a b :=
    (hσtilde.smul hv₀).intervalIntegrable a b
  have hu_eq : EqOn (fun t ↦ Y t ⟨0, hn⟩)
      (fun t ↦ ∫ s in a..b, constructedGreen hab.le hn coeff M α β t s * σ s) (Icc a b) := by
    intro t ht
    let ev := evalCoordCLM n ⟨0, hn⟩
    have hcomm_base :
        TauCeti.linearPropagator A t a x₀ ⟨0, hn⟩ =
          ∫ s in a..b, constructedGreenBase hab.le hn coeff M α β t s * σtilde s := by
      let L : (Fin n → ℝ) →L[ℝ] ℝ := ev.comp (TauCeti.linearPropagator A t a)
      have hL : L x₀ = ∫ s in a..b, L (σtilde s • v₀ s) :=
        (L.intervalIntegral_comp_comm hint_base).symm
      calc TauCeti.linearPropagator A t a x₀ ⟨0, hn⟩
          = L x₀ := rfl
        _ = ∫ s in a..b, L (σtilde s • v₀ s) := hL
        _ = ∫ s in a..b, constructedGreenBase hab.le hn coeff M α β t s * σtilde s := by
            refine intervalIntegral.integral_congr fun s _ ↦ ?_
            have hLpt : L (σtilde s • v₀ s) =
                constructedGreenBase hab.le hn coeff M α β t s * σtilde s := by
              simp only [L, ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul, mul_comm]
              rfl
            exact hLpt
    have hcomm_step :
        (∫ s in a..t, TauCeti.linearPropagator A t s (F s)) ⟨0, hn⟩ =
          ∫ s in a..t, TauCeti.linearPropagator A t s eLast ⟨0, hn⟩ * σtilde s := by
      have hL : ev (∫ s in a..t, TauCeti.linearPropagator A t s (F s)) =
          ∫ s in a..t, ev (TauCeti.linearPropagator A t s (F s)) :=
        (ev.intervalIntegral_comp_comm ((hcont_prop t).intervalIntegrable a t)).symm
      calc (∫ s in a..t, TauCeti.linearPropagator A t s (F s)) ⟨0, hn⟩
          = ev (∫ s in a..t, TauCeti.linearPropagator A t s (F s)) := rfl
        _ = ∫ s in a..t, ev (TauCeti.linearPropagator A t s (F s)) := hL
        _ = ∫ s in a..t, TauCeti.linearPropagator A t s eLast ⟨0, hn⟩ * σtilde s := by
            refine intervalIntegral.integral_congr fun s _ ↦ ?_
            simp [ev, evalCoordCLM_apply, F, map_smul, smul_eq_mul, mul_comm]
    have h_sub_at : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have h_sub_tb : Icc t b ⊆ Icc a b := Icc_subset_Icc_left ht.1
    have hb_int : IntervalIntegrable
        (fun s ↦ constructedGreenBase hab.le hn coeff M α β t s * σtilde s) volume a b := by
      have hc : Continuous (fun s ↦ constructedGreenBase hab.le hn coeff M α β t s * σtilde s) :=
        ((continuous_constructedGreenBase hab.le hn hcoeff M α β).comp
          (Continuous.prodMk_right t)).mul hσtilde
      exact hc.intervalIntegrable a b
    have hs_int : IntervalIntegrable
        (fun s ↦ TauCeti.linearPropagator A t s eLast ⟨0, hn⟩ * σtilde s) volume a t := by
      have hts : Continuous (fun s ↦ TauCeti.linearPropagator A t s eLast) :=
        (hprop.comp ((continuous_const : Continuous fun _ : ℝ ↦ t).prodMk continuous_id)).clm_apply
          (continuous_const : Continuous fun _ : ℝ ↦ eLast)
      exact (((continuous_apply (ι := Fin n) (A := fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).comp hts).mul
        hσtilde).intervalIntegrable a t
    have hb_at : IntervalIntegrable
        (fun s ↦ constructedGreenBase hab.le hn coeff M α β t s * σtilde s) volume a t :=
      hb_int.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hab.le]; exact h_sub_at)
    have hb_tb : IntervalIntegrable
        (fun s ↦ constructedGreenBase hab.le hn coeff M α β t s * σtilde s) volume t b :=
      hb_int.mono_set (by rw [uIcc_of_le ht.2, uIcc_of_le hab.le]; exact h_sub_tb)
    have hsplit_base :
        (∫ s in a..b, constructedGreenBase hab.le hn coeff M α β t s * σtilde s) =
          (∫ s in a..t, constructedGreenBase hab.le hn coeff M α β t s * σtilde s) +
          (∫ s in t..b, constructedGreenBase hab.le hn coeff M α β t s * σtilde s) :=
      (intervalIntegral.integral_add_adjacent_intervals hb_at hb_tb).symm
    have hpart1 :
        (∫ s in a..t, constructedGreenBase hab.le hn coeff M α β t s * σtilde s) +
          (∫ s in a..t, TauCeti.linearPropagator A t s eLast ⟨0, hn⟩ * σtilde s) =
          ∫ s in a..t, constructedGreen hab.le hn coeff M α β t s * σ s := by
      rw [← intervalIntegral.integral_add hb_at hs_int]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs
      have hs_ab : s ∈ Icc a b := h_sub_at hs
      dsimp only [constructedGreen]
      rw [ite_eq_left hs.2]
      have hσs : σtilde s = σ s := clampFun_eq_of_mem hab.le σ hs_ab
      rw [hσs]; ring
    have hpart2 :
        (∫ s in t..b, constructedGreenBase hab.le hn coeff M α β t s * σtilde s) =
          ∫ s in t..b, constructedGreen hab.le hn coeff M α β t s * σ s := by
      refine intervalIntegral.integral_congr_Ioo_of_le ht.2 fun s hs ↦ ?_
      have hs_ab : s ∈ Icc a b := h_sub_tb ⟨hs.1.le, hs.2.le⟩
      have hσs : σtilde s = σ s := clampFun_eq_of_mem hab.le σ hs_ab
      dsimp only [constructedGreen]
      rw [ite_eq_right (not_le.mpr hs.1), hσs]
    have hg_at : IntervalIntegrable
        (fun s ↦ constructedGreen hab.le hn coeff M α β t s * σ s) volume a t := by
      refine (hb_at.add hs_int).congr fun s hs ↦ ?_
      rw [Set.uIoc_of_le ht.1] at hs
      have hs_ab : s ∈ Icc a b := h_sub_at ⟨hs.1.le, hs.2⟩
      have hσs : σtilde s = σ s := clampFun_eq_of_mem hab.le σ hs_ab
      dsimp only [constructedGreen]
      rw [ite_eq_left hs.2, hσs]; ring
    have hg_tb : IntervalIntegrable
        (fun s ↦ constructedGreen hab.le hn coeff M α β t s * σ s) volume t b := by
      refine hb_tb.congr fun s hs ↦ ?_
      rw [Set.uIoc_of_le ht.2] at hs
      have hs_ab : s ∈ Icc a b := h_sub_tb ⟨hs.1.le, hs.2⟩
      have hσs : σtilde s = σ s := clampFun_eq_of_mem hab.le σ hs_ab
      dsimp only [constructedGreen]
      rw [ite_eq_right (not_le.mpr hs.1), hσs]
    have hsplit_g :
        (∫ s in a..b, constructedGreen hab.le hn coeff M α β t s * σ s) =
          (∫ s in a..t, constructedGreen hab.le hn coeff M α β t s * σ s) +
          (∫ s in t..b, constructedGreen hab.le hn coeff M α β t s * σ s) :=
      (intervalIntegral.integral_add_adjacent_intervals hg_at hg_tb).symm
    dsimp only [Y]
    rw [Pi.add_apply, hcomm_base, hcomm_step, hsplit_base, hsplit_g]
    linarith [hpart1, hpart2]
  have hbcY : ∀ i : Fin n,
      twoPointBoundaryFunctional a b n (α i) (β i) (fun t ↦ Y t ⟨0, hn⟩) = 0 := by
    intro i
    rw [boundaryVec_inhom_sol hab hn hcoeff M α β hσ hcdY hodeY i]
    have hjet_a : jetVec a b n (fun t ↦ Y t ⟨0, hn⟩) a = x₀ := by
      ext k
      rw [jetVec, hjetY k a (left_mem_Icc.mpr hab.le)]
      simp [Y, TauCeti.linearPropagator_self hA a]
    rw [hjet_a]
    let M₁ : Matrix (Fin n) (Fin n) ℝ := Matrix.of β
    let M₂ : Matrix (Fin n) (Fin n) ℝ := D⁻¹ * M₁
    let L₂ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
      LinearMap.toContinuousLinearMap (Matrix.toLin' M₂)
    let LD : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
      LinearMap.toContinuousLinearMap (Matrix.toLin' D)
    have hx₀_comm : D *ᵥ x₀ =
        -(Matrix.of β *ᵥ ∫ s in a..b, TauCeti.linearPropagator A b s (F s)) := by
      have hx₀_eq : x₀ = -L₂ (∫ s in a..b, TauCeti.linearPropagator A b s (F s)) := by
        rw [← L₂.intervalIntegral_comp_comm ((hcont_prop b).intervalIntegrable a b)]
        dsimp only [x₀]
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        ext k
        simp [L₂, M₂, M₁, Matrix.mulVec_mulVec, v₀, F, map_smul, smul_eq_mul]
      calc D *ᵥ x₀ = LD x₀ := by simp [LD]
        _ = -(D *ᵥ (D⁻¹ *ᵥ
              (Matrix.of β *ᵥ ∫ s in a..b, TauCeti.linearPropagator A b s (F s)))) := by
            rw [hx₀_eq]; simp [LD, L₂, M₂, M₁, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
        _ = -((D * D⁻¹) *ᵥ
              (Matrix.of β *ᵥ ∫ s in a..b, TauCeti.linearPropagator A b s (F s))) := by
            rw [Matrix.mulVec_mulVec]
        _ = -(Matrix.of β *ᵥ ∫ s in a..b, TauCeti.linearPropagator A b s (F s)) := by
            rw [hDDinv, Matrix.one_mulVec]
    have hF_eq : (∫ s in a..b, TauCeti.linearPropagator A b s
        (fun k : Fin n ↦ if k.val + 1 = n then clampFun hab.le σ s else 0)) =
        ∫ s in a..b, TauCeti.linearPropagator A b s (F s) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      congr 1; ext k; simp [F, eLast, σtilde]
    rw [hF_eq, hx₀_comm]
    simp
  have hu_sol : IsInhomTwoPointBVPSol a b n coeff M α β σ 0
      (fun t ↦ ∫ s in a..b, constructedGreen hab.le hn coeff M α β t s * σ s) := by
    refine ⟨hcdY.congr hu_eq.symm, fun t ht ↦ ?_, fun i ↦ ?_⟩
    · rw [monicNthOrderOpOn_congr n coeff M hu_eq.symm ht]; exact hodeY t ht
    · rw [twoPointBoundaryFunctional_congr hab.le n (α i) (β i) hu_eq.symm]; exact hbcY i
  refine ⟨hu_sol, fun v hv ↦ ?_⟩
  have hsub := isHomTwoPointBVPSol_sub hab n coeff M α β hv hu_sol
  have hzero := (isUnit_boundaryMatrix_iff_hom_unique hab hn hcoeff M α β).mp hD (v - _) hsub
  intro t ht
  exact sub_eq_zero.mp (hzero ht)

private lemma eqOn_zero_of_integral_nonneg_eq_zero {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hnn : ∀ s ∈ Icc a b, 0 ≤ f s)
    (hint0 : ∫ s in a..b, f s = 0) :
    EqOn f 0 (Icc a b) := by
  intro s₀ hs₀
  by_contra hne
  have hne' : f s₀ ≠ 0 := by simpa only [Pi.zero_apply] using hne
  have hpos : 0 < f s₀ := lt_of_le_of_ne (hnn s₀ hs₀) hne'.symm
  set c : ℝ := f s₀ / 2
  have hc : 0 < c := half_pos hpos
  have hmem : {s | c < f s} ∈ 𝓝[Icc a b] s₀ := hf s₀ hs₀ (Ioi_mem_nhds (half_lt_self hpos))
  rw [Metric.mem_nhdsWithin_iff] at hmem
  rcases hmem with ⟨ε, hε, hball⟩
  set u : ℝ := max a (s₀ - ε / 2)
  set v : ℝ := min b (s₀ + ε / 2)
  have huv : u < v :=
    max_lt (lt_min hab (by linarith [hs₀.1])) (lt_min (by linarith [hs₀.2]) (by linarith))
  have hua : a ≤ u := le_max_left _ _
  have hvb : v ≤ b := min_le_left _ _
  have h_au : Icc a u ⊆ Icc a b := Icc_subset_Icc_right (huv.le.trans hvb)
  have h_uv : Icc u v ⊆ Icc a b := Icc_subset_Icc hua hvb
  have h_vb : Icc v b ⊆ Icc a b := Icc_subset_Icc_left (hua.trans huv.le)
  have hint_ab : IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab.le
  have hint_au : IntervalIntegrable f volume a u :=
    hint_ab.mono_set (by rw [uIcc_of_le hua, uIcc_of_le hab.le]; exact h_au)
  have hint_uv : IntervalIntegrable f volume u v :=
    hint_ab.mono_set (by rw [uIcc_of_le huv.le, uIcc_of_le hab.le]; exact h_uv)
  have hint_vb : IntervalIntegrable f volume v b :=
    hint_ab.mono_set (by rw [uIcc_of_le hvb, uIcc_of_le hab.le]; exact h_vb)
  have hsplit : (∫ s in a..b, f s) =
      (∫ s in a..u, f s) + (∫ s in u..v, f s) + (∫ s in v..b, f s) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hint_au hint_uv,
      intervalIntegral.integral_add_adjacent_intervals (hint_au.trans hint_uv) hint_vb]
  have hge_au : 0 ≤ ∫ s in a..u, f s :=
    intervalIntegral.integral_nonneg hua fun s hs ↦ hnn s (h_au hs)
  have hge_vb : 0 ≤ ∫ s in v..b, f s :=
    intervalIntegral.integral_nonneg hvb fun s hs ↦ hnn s (h_vb hs)
  have hge_uv : c * (v - u) ≤ ∫ s in u..v, f s := by
    have hconst : (∫ _ in u..v, c) = c * (v - u) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on huv.le intervalIntegrable_const hint_uv fun s hs ↦ ?_
    have hmem_Icc : s ∈ Icc a b := h_uv hs
    have hdist : dist s s₀ < ε := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [(le_max_right a (s₀ - ε / 2)).trans hs.1],
        by linarith [hs.2.trans (min_le_right b (s₀ + ε / 2))]⟩
    exact (hball ⟨hdist, hmem_Icc⟩).le
  have hpos_int : 0 < c * (v - u) := mul_pos hc (sub_pos.mpr huv)
  linarith

private lemma intervalIntegrable_split_continuousOn {a b t : ℝ} (ht : t ∈ Icc a b)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a t))
    (hfg : ∃ g' : ℝ → ℝ, ContinuousOn g' (Icc t b) ∧ ∀ s ∈ Ioc t b, f s = g' s)
    (hg : ContinuousOn g (Icc a b)) :
    IntervalIntegrable (fun s ↦ f s * g s) volume a b := by
  rcases hfg with ⟨g', hg', hfg_eq⟩
  have hi1 : IntervalIntegrable (fun s ↦ f s * g s) volume a t :=
    (hf.mul (hg.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
  have hi2_aux : IntervalIntegrable (fun s ↦ g' s * g s) volume t b :=
    (hg'.mul (hg.mono (Icc_subset_Icc_left ht.1))).intervalIntegrable_of_Icc ht.2
  have hi2 : IntervalIntegrable (fun s ↦ f s * g s) volume t b := by
    refine hi2_aux.congr fun s hs ↦ ?_
    rw [Set.uIoc_of_le ht.2] at hs
    exact congrArg (· * g s) (hfg_eq s hs).symm
  exact hi1.trans hi2

private lemma eqOn_zero_of_split_continuousOn {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
    {f : ℝ → ℝ}
    (h1 : ContinuousOn f (Icc a t))
    (h2 : ∃ g : ℝ → ℝ, ContinuousOn g (Icc t b) ∧ ∀ s ∈ Ioc t b, f s = g s)
    (h : ∀ σ : ℝ → ℝ, ContinuousOn σ (Icc a b) → ∫ s in a..b, f s * σ s = 0) :
    (a < t → EqOn f 0 (Icc a t)) ∧ (t < b → EqOn f 0 (Ioc t b)) := by
  rcases h2 with ⟨g, hg, hfg⟩
  have h_sub_at : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have h_sub_tb : Icc t b ⊆ Icc a b := Icc_subset_Icc_left ht.1
  have hc_union : Icc a b = Icc a t ∪ Icc t b := by
    ext s; simp only [mem_union, mem_Icc]; constructor
    · intro hs
      rcases le_total s t with hst | hts
      · exact Or.inl ⟨hs.1, hst⟩
      · exact Or.inr ⟨hts, hs.2⟩
    · rintro (⟨hsa, hst⟩ | ⟨hts, hsb⟩)
      · exact ⟨hsa, hst.trans ht.2⟩
      · exact ⟨ht.1.trans hts, hsb⟩
  constructor
  · intro hat
    let σ₁ : ℝ → ℝ := fun s ↦ if s ≤ t then (t - s) * f s else 0
    have hσ₁ : ContinuousOn σ₁ (Icc a b) := by
      rw [hc_union]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
      · refine (((continuousOn_const (c := t)).sub continuousOn_id).mul h1).congr fun s hs ↦ ?_
        dsimp only [σ₁]; exact ite_eq_left hs.2
      · refine (continuousOn_const (c := (0 : ℝ))).congr fun s hs ↦ ?_
        dsimp only [σ₁]
        by_cases hst : s ≤ t
        · have heq : s = t := le_antisymm hst hs.1
          rw [ite_eq_left hst, heq, sub_self, zero_mul]
        · exact ite_eq_right hst
    have hint0 := h σ₁ hσ₁
    have hint_full := intervalIntegrable_split_continuousOn ht h1 ⟨g, hg, hfg⟩ hσ₁
    have hsplit : (∫ s in a..b, f s * σ₁ s) =
        (∫ s in a..t, f s * σ₁ s) + ∫ s in t..b, f s * σ₁ s :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hint_full.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hab.le]; exact h_sub_at))
        (hint_full.mono_set (by rw [uIcc_of_le ht.2, uIcc_of_le hab.le]; exact h_sub_tb))).symm
    have hpart2 : ∫ s in t..b, f s * σ₁ s = 0 := by
      have : ∫ s in t..b, f s * σ₁ s = ∫ _ in t..b, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        refine Filter.Eventually.of_forall fun s hs ↦ ?_
        rw [Set.uIoc_of_le ht.2] at hs
        dsimp only [σ₁]
        rw [ite_eq_right (not_le.mpr hs.1), mul_zero]
      rw [this, intervalIntegral.integral_zero]
    have hpart1 : ∫ s in a..t, f s * σ₁ s = ∫ s in a..t, (t - s) * f s ^ 2 := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs
      dsimp only [σ₁]
      rw [ite_eq_left hs.2]
      ring
    have hint_at : ∫ s in a..t, (t - s) * f s ^ 2 = 0 := by linarith
    have hprod_zero := eqOn_zero_of_integral_nonneg_eq_zero hat
      (((continuousOn_const (c := t)).sub continuousOn_id).mul (h1.pow 2))
      (fun s hs ↦ mul_nonneg (sub_nonneg.mpr hs.2) (sq_nonneg _)) hint_at
    have h_ico : EqOn f 0 (Ico a t) := fun s hs ↦ by
      have hz := hprod_zero ⟨hs.1, hs.2.le⟩
      have hts : 0 < t - s := sub_pos.mpr hs.2
      have hsq : f s ^ 2 = 0 := (mul_eq_zero.mp hz).resolve_left hts.ne'
      exact sq_eq_zero_iff.mp hsq
    intro s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · have h_tend : Tendsto f (𝓝[Ico a s] s) (𝓝 (f s)) :=
        tendsto_nhdsWithin_mono_left Ico_subset_Icc_self (h1 s hs)
      have h_tend0 : Tendsto f (𝓝[Ico a s] s) (𝓝 (0 : ℝ)) :=
        tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ (h_ico hx).symm)
      have : NeBot (𝓝[Ico a s] s) := by
        rw [nhdsWithin_Ico_eq_nhdsLT hat]
        infer_instance
      exact tendsto_nhds_unique h_tend h_tend0
    · exact h_ico ⟨hs.1, hlt⟩
  · intro htb
    let σ₂ : ℝ → ℝ := fun s ↦ if t ≤ s then (s - t) * g s else 0
    have hσ₂ : ContinuousOn σ₂ (Icc a b) := by
      rw [hc_union]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
      · refine (continuousOn_const (c := (0 : ℝ))).congr fun s hs ↦ ?_
        dsimp only [σ₂]
        by_cases hts : t ≤ s
        · have heq : s = t := le_antisymm hs.2 hts
          rw [ite_eq_left hts, heq, sub_self, zero_mul]
        · exact ite_eq_right hts
      · refine ((continuousOn_id.sub (continuousOn_const (c := t))).mul hg).congr fun s hs ↦ ?_
        dsimp only [σ₂]; exact ite_eq_left hs.1
    have hint0 := h σ₂ hσ₂
    have hint_full := intervalIntegrable_split_continuousOn ht h1 ⟨g, hg, hfg⟩ hσ₂
    have hsplit : (∫ s in a..b, f s * σ₂ s) =
        (∫ s in a..t, f s * σ₂ s) + ∫ s in t..b, f s * σ₂ s :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hint_full.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hab.le]; exact h_sub_at))
        (hint_full.mono_set (by rw [uIcc_of_le ht.2, uIcc_of_le hab.le]; exact h_sub_tb))).symm
    have hpart1 : ∫ s in a..t, f s * σ₂ s = 0 := by
      have : ∫ s in a..t, f s * σ₂ s = ∫ _ in a..t, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        have hne : ∀ᵐ s ∂volume, s ≠ t := ae_iff.mpr (by simp)
        filter_upwards [hne] with s hne hs
        rw [Set.uIoc_of_le ht.1] at hs
        have hlt : s < t := lt_of_le_of_ne hs.2 hne
        dsimp only [σ₂]
        rw [ite_eq_right (not_le.mpr hlt), mul_zero]
      rw [this, intervalIntegral.integral_zero]
    have hpart2 : ∫ s in t..b, f s * σ₂ s = ∫ s in t..b, (s - t) * g s ^ 2 := by
      refine intervalIntegral.integral_congr_ae ?_
      refine Filter.Eventually.of_forall fun s hs ↦ ?_
      rw [Set.uIoc_of_le ht.2] at hs
      dsimp only [σ₂]
      rw [ite_eq_left hs.1.le, hfg s hs]
      ring
    have hint_tb : ∫ s in t..b, (s - t) * g s ^ 2 = 0 := by linarith
    have hprod_zero := eqOn_zero_of_integral_nonneg_eq_zero htb
      ((continuousOn_id.sub (continuousOn_const (c := t))).mul (hg.pow 2))
      (fun s hs ↦ mul_nonneg (sub_nonneg.mpr hs.1) (sq_nonneg _)) hint_tb
    intro s hs
    have hz := hprod_zero ⟨hs.1.le, hs.2⟩
    have hst : 0 < s - t := sub_pos.mpr hs.1
    have hsq : g s ^ 2 = 0 := (mul_eq_zero.mp hz).resolve_left hst.ne'
    rw [hfg s hs]
    exact sq_eq_zero_iff.mp hsq

/-- Uniqueness of homogeneous Green's functions on `[a, b] × [a, b]` for all `1 ≤ n`. -/
theorem eqOn_of_isHomGreenFunctionOn {a b : ℝ} (hab : a < b) {n : ℕ}
    {coeff : Fin n → ℝ → ℝ} {M : ℝ} {α β : Fin n → Fin n → ℝ} {G₁ G₂ : ℝ → ℝ → ℝ}
    (h₁ : IsHomGreenFunctionOn a b n coeff M α β G₁)
    (h₂ : IsHomGreenFunctionOn a b n coeff M α β G₂) :
    EqOn (Function.uncurry G₁) (Function.uncurry G₂) (Icc a b ×ˢ Icc a b) := by
  rcases h₁.2.1 with ⟨G₁u, hG₁u_cont, hG₁u_eq⟩
  rcases h₂.2.1 with ⟨G₂u, hG₂u_cont, hG₂u_eq⟩
  let D : ℝ → ℝ → ℝ := fun t s ↦ G₁ t s - G₂ t s
  let Du : ℝ → ℝ → ℝ := fun t s ↦ G₁u t s - G₂u t s
  have hD_lower : ContinuousOn (Function.uncurry D)
      {p : ℝ × ℝ | p ∈ Icc a b ×ˢ Icc a b ∧ p.2 ≤ p.1} :=
    h₁.1.sub h₂.1
  have hDu_upper : ContinuousOn (Function.uncurry Du)
      {p : ℝ × ℝ | p ∈ Icc a b ×ˢ Icc a b ∧ p.1 ≤ p.2} :=
    hG₁u_cont.sub hG₂u_cont
  have hSlice : ∀ t ∈ Icc a b,
      (a < t → ∀ s ∈ Icc a t, D t s = 0) ∧ (t < b → ∀ s ∈ Ioc t b, D t s = 0) := by
    intro t ht
    have h1 : ContinuousOn (fun s ↦ D t s) (Icc a t) :=
      hD_lower.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs ↦ ⟨⟨ht, ⟨hs.1, hs.2.trans ht.2⟩⟩, hs.2⟩
    have h2 : ContinuousOn (fun s ↦ Du t s) (Icc t b) :=
      hDu_upper.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs ↦ ⟨⟨ht, ⟨ht.1.trans hs.1, hs.2⟩⟩, hs.1⟩
    have h2eq : ∀ s ∈ Ioc t b, D t s = Du t s := fun s hs ↦ by
      dsimp only [D, Du]
      rw [hG₁u_eq (t, s) ⟨ht, ⟨ht.1.trans hs.1.le, hs.2⟩⟩ hs.1,
        hG₂u_eq (t, s) ⟨ht, ⟨ht.1.trans hs.1.le, hs.2⟩⟩ hs.1]
    have hint0 : ∀ σ : ℝ → ℝ, ContinuousOn σ (Icc a b) → ∫ s in a..b, D t s * σ s = 0 := by
      intro σ hσ
      have heq := (h₁.2.2 σ hσ).2 _ (h₂.2.2 σ hσ).1 ht
      have hi1 : IntervalIntegrable (fun s ↦ G₁ t s * σ s) volume a b := by
        refine intervalIntegrable_split_continuousOn ht ?_ ⟨fun s ↦ G₁u t s, ?_, ?_⟩ hσ
        · exact h₁.1.comp (continuous_const.prodMk continuous_id).continuousOn
            fun s hs ↦ ⟨⟨ht, ⟨hs.1, hs.2.trans ht.2⟩⟩, hs.2⟩
        · exact hG₁u_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            fun s hs ↦ ⟨⟨ht, ⟨ht.1.trans hs.1, hs.2⟩⟩, hs.1⟩
        · exact fun s hs ↦ hG₁u_eq (t, s) ⟨ht, ⟨ht.1.trans hs.1.le, hs.2⟩⟩ hs.1
      have hi2 : IntervalIntegrable (fun s ↦ G₂ t s * σ s) volume a b := by
        refine intervalIntegrable_split_continuousOn ht ?_ ⟨fun s ↦ G₂u t s, ?_, ?_⟩ hσ
        · exact h₂.1.comp (continuous_const.prodMk continuous_id).continuousOn
            fun s hs ↦ ⟨⟨ht, ⟨hs.1, hs.2.trans ht.2⟩⟩, hs.2⟩
        · exact hG₂u_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            fun s hs ↦ ⟨⟨ht, ⟨ht.1.trans hs.1, hs.2⟩⟩, hs.1⟩
        · exact fun s hs ↦ hG₂u_eq (t, s) ⟨ht, ⟨ht.1.trans hs.1.le, hs.2⟩⟩ hs.1
      have hfun : (fun s ↦ D t s * σ s) = fun s ↦ G₁ t s * σ s - G₂ t s * σ s := by
        ext s; dsimp [D]; ring
      rw [hfun, intervalIntegral.integral_sub hi1 hi2, sub_eq_zero]
      exact heq.symm
    exact eqOn_zero_of_split_continuousOn hab ht h1 ⟨fun s ↦ Du t s, h2, h2eq⟩ hint0
  have hD_zero : ∀ p ∈ Icc a b ×ˢ Icc a b, D p.1 p.2 = 0 := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    rcases lt_or_ge t s with hts | hst
    · have htb : t < b := hts.trans_le hs.2
      exact (hSlice t ht).2 htb s ⟨hts, hs.2⟩
    · rcases eq_or_lt_of_le ht.1 with hta | hat
      · have hta' : t = a := hta.symm
        have hsa : s = t := le_antisymm hst (hta' ▸ hs.1)
        have htb : t < b := hta' ▸ hab
        have h_tend : Tendsto (fun t' ↦ Function.uncurry D (t', s)) (𝓝[Ioc t b] t)
            (𝓝 (Function.uncurry D (t, s))) := by
          refine (hD_lower (t, s) ⟨⟨ht, hs⟩, hst⟩).tendsto.comp ?_
          refine tendsto_nhdsWithin_iff.mpr
            ⟨(continuous_id.prodMk continuous_const).continuousWithinAt,
            eventually_nhdsWithin_of_forall fun t' ht' ↦ ?_⟩
          refine ⟨⟨⟨?_, ht'.2⟩, hs⟩, ?_⟩
          · rw [← hta']; exact ht'.1.le
          · rw [hsa]; exact ht'.1.le
        have h_tend0 : Tendsto (fun t' ↦ Function.uncurry D (t', s)) (𝓝[Ioc t b] t) (𝓝 (0 : ℝ)) :=
          tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t' ht' ↦ by
            have ht'1 : a ≤ t' := by rw [← hta']; exact ht'.1.le
            have hat' : a < t' := by rw [← hta']; exact ht'.1
            have hst' : s ≤ t' := by rw [hsa]; exact ht'.1.le
            exact ((hSlice t' ⟨ht'1, ht'.2⟩).1 hat' s ⟨hs.1, hst'⟩).symm)
        have : NeBot (𝓝[Ioc t b] t) := by
          rw [nhdsWithin_Ioc_eq_nhdsGT htb]
          infer_instance
        exact tendsto_nhds_unique h_tend h_tend0
      · exact (hSlice t ht).1 hat s ⟨hs.1, hst⟩
  rintro ⟨t, s⟩ hts
  exact sub_eq_zero.mp (hD_zero (t, s) hts)

/-- Every homogeneous Green's function for `2 ≤ n` with continuous coefficients is jointly
continuous on `[a, b] × [a, b]`. -/
theorem continuousOn_uncurry_of_isHomGreenFunctionOn {a b : ℝ} (hab : a < b) {n : ℕ}
    (hn : 2 ≤ n) {coeff : Fin n → ℝ → ℝ} (hcoeff : ∀ k : Fin n, ContinuousOn (coeff k) (Icc a b))
    {M : ℝ} {α β : Fin n → Fin n → ℝ} {G : ℝ → ℝ → ℝ}
    (hG : IsHomGreenFunctionOn a b n coeff M α β G) :
    ContinuousOn (Function.uncurry G) (Icc a b ×ˢ Icc a b) := by
  have huniq : ∀ u, IsHomTwoPointBVPSol a b n coeff M α β u → EqOn u 0 (Icc a b) := by
    intro u hu
    have h0 := (isHomTwoPointBVPSol_iff_inhom_zero a b n coeff M α β u).mp hu
    have heq := (hG.2.2 0 continuousOn_const).2 u h0
    intro t ht
    simpa using heq ht
  have hD : IsUnit (boundaryMatrix hab.le n coeff M α β) :=
    (isUnit_boundaryMatrix_iff_hom_unique hab (by omega) hcoeff M α β).mpr huniq
  have hG₀ := constructedGreen_isHomGreenFunctionOn hab (by omega) hcoeff M α β hD
  have hsame := eqOn_of_isHomGreenFunctionOn hab hG hG₀
  exact (constructedGreen_continuousOn_of_two_le hab.le hn hcoeff M α β).congr hsame

/-- Existence of a homogeneous Green's function is equivalent to triviality of the homogeneous
kernel. -/
theorem exists_isHomGreenFunctionOn_iff_hom_unique {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 1 ≤ n)
    {coeff : Fin n → ℝ → ℝ} (hcoeff : ∀ k : Fin n, ContinuousOn (coeff k) (Icc a b)) (M : ℝ)
    (α β : Fin n → Fin n → ℝ) :
    (∃ G : ℝ → ℝ → ℝ, IsHomGreenFunctionOn a b n coeff M α β G) ↔
      ∀ u : ℝ → ℝ, IsHomTwoPointBVPSol a b n coeff M α β u → EqOn u 0 (Icc a b) := by
  constructor
  · rintro ⟨G, hG⟩ u hu
    have h0 := (isHomTwoPointBVPSol_iff_inhom_zero a b n coeff M α β u).mp hu
    have heq := (hG.2.2 0 continuousOn_const).2 u h0
    intro t ht
    simpa using heq ht
  · intro huniq
    have hD := (isUnit_boundaryMatrix_iff_hom_unique hab hn hcoeff M α β).mpr huniq
    exact ⟨constructedGreen hab.le hn coeff M α β,
      constructedGreen_isHomGreenFunctionOn hab hn hcoeff M α β hD⟩

/-- Existence of a homogeneous Green's function is equivalent to unique solvability of the `n`
unit-boundary problems `ω_i`. -/
theorem exists_isHomGreenFunctionOn_iff_existsUnique_unitBC {a b : ℝ} (hab : a < b) {n : ℕ}
    (hn : 1 ≤ n) {coeff : Fin n → ℝ → ℝ}
    (hcoeff : ∀ k : Fin n, ContinuousOn (coeff k) (Icc a b)) (M : ℝ)
    (α β : Fin n → Fin n → ℝ) :
    (∃ G : ℝ → ℝ → ℝ, IsHomGreenFunctionOn a b n coeff M α β G) ↔
      ∀ i : Fin n, ∃! ω : ℝ → ℝ, EqOn ω (fun t ↦ if t ∈ Icc a b then ω t else 0) univ ∧
        IsInhomTwoPointBVPSol a b n coeff M α β 0 (fun j ↦ if j = i then 1 else 0) ω := by
  rw [exists_isHomGreenFunctionOn_iff_hom_unique hab hn hcoeff M α β,
    ← isUnit_boundaryMatrix_iff_hom_unique hab hn hcoeff M α β,
    isUnit_boundaryMatrix_iff_existsUnique_unitBC hab hn hcoeff M α β]

/-- Simultaneous existence-and-uniqueness (on `[a, b] × [a, b]`) characterization of the
homogeneous Green's function. -/
theorem existsUnique_isHomGreenFunctionOn_iff {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 1 ≤ n)
    {coeff : Fin n → ℝ → ℝ} (hcoeff : ∀ k : Fin n, ContinuousOn (coeff k) (Icc a b)) (M : ℝ)
    (α β : Fin n → Fin n → ℝ) :
    ((∃ G : ℝ → ℝ → ℝ, IsHomGreenFunctionOn a b n coeff M α β G) ∧
      ∀ G₁ G₂ : ℝ → ℝ → ℝ, IsHomGreenFunctionOn a b n coeff M α β G₁ →
        IsHomGreenFunctionOn a b n coeff M α β G₂ →
        EqOn (Function.uncurry G₁) (Function.uncurry G₂) (Icc a b ×ˢ Icc a b)) ↔
      (∀ u : ℝ → ℝ, IsHomTwoPointBVPSol a b n coeff M α β u → EqOn u 0 (Icc a b)) ∧
      (∀ i : Fin n, ∃! ω : ℝ → ℝ, EqOn ω (fun t ↦ if t ∈ Icc a b then ω t else 0) univ ∧
        IsInhomTwoPointBVPSol a b n coeff M α β 0 (fun j ↦ if j = i then 1 else 0) ω) := by
  constructor
  · rintro ⟨hex, _⟩
    exact ⟨(exists_isHomGreenFunctionOn_iff_hom_unique hab hn hcoeff M α β).mp hex,
      (exists_isHomGreenFunctionOn_iff_existsUnique_unitBC hab hn hcoeff M α β).mp hex⟩
  · rintro ⟨huniq, _⟩
    exact ⟨(exists_isHomGreenFunctionOn_iff_hom_unique hab hn hcoeff M α β).mpr huniq,
      fun _ _ h₁ h₂ ↦ eqOn_of_isHomGreenFunctionOn hab h₁ h₂⟩

end HomGreenEquivalence

end ODE
