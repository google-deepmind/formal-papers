/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.BogovskiiKernel
public import PaperLib.Analysis.BoundedVariation.OperatorBV.CEllipticIdentity
public import PaperLib.Analysis.BoundedVariation.OperatorBV.SmithAveraging
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

import PaperLib.Analysis.BoundedVariation.OperatorBV.SmithSingularIntegral
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Taylor Integral Remainder and Building Blocks for the Smith Representation

Provides the analytic building blocks underlying the Smith integral representation formula on a
bounded star-shaped open set $U \subset \mathbb{R}^d$, all proved strictly under standard Lean
axioms:

1. **Taylor integral remainder and radial derivatives**
   (`PaperLib.OperatorBV.taylor_integral_remainder_at_one`,
   `PaperLib.OperatorBV.exists_radial_iteratedDeriv_coeffs`,
   `PaperLib.OperatorBV.exists_poly_decomp`).
2. **Smooth tail integral operator `PaperLib.OperatorBV.smithTailOp`** on $t \in [1/2, 1]$ with
   smooth cutoff `PaperLib.OperatorBV.smithInvCutoff`, smoothness
   (`PaperLib.OperatorBV.contDiff_smithTailOp`), and integration-by-parts derivative identity
   (`PaperLib.OperatorBV.lineDeriv_smithTailOp`).
3. **$L^p(U)$ gradient estimates** for polynomial boundary terms
   (`PaperLib.OperatorBV.exists_eLpNorm_lineDeriv_polyTerm_le`), smooth tail terms
   (`PaperLib.OperatorBV.exists_eLpNorm_lineDeriv_smithTailTerm_le`), and singular-integral terms
   (`PaperLib.OperatorBV.exists_eLpNorm_lineDeriv_singTerm_le`).

## Main declarations

* `PaperLib.OperatorBV.taylor_integral_remainder_at_one`
* `PaperLib.OperatorBV.exists_radial_iteratedDeriv_coeffs`
* `PaperLib.OperatorBV.exists_poly_decomp`
* `PaperLib.OperatorBV.tsupport_iteratedCoordDerivFun_subset`
* `PaperLib.OperatorBV.integral_intervalIntegral_swap_compact`
* `PaperLib.OperatorBV.smithInvCutoff`, `PaperLib.OperatorBV.contDiff_smithInvCutoff`,
  `PaperLib.OperatorBV.smithInvCutoff_eq_inv`
* `PaperLib.OperatorBV.smithTailOp`, `PaperLib.OperatorBV.smithTailOp_def`,
  `PaperLib.OperatorBV.smithTailOp_apply`, `PaperLib.OperatorBV.contDiff_smithTailOp`,
  `PaperLib.OperatorBV.lineDeriv_smithTailOp`
* `PaperLib.OperatorBV.exists_eLpNorm_lineDeriv_polyTerm_le`
* `PaperLib.OperatorBV.exists_eLpNorm_lineDeriv_smithTailTerm_le`
* `PaperLib.OperatorBV.exists_eLpNorm_lineDeriv_singTerm_le`

## References

* Pascal Steinke, *Inequalities for $\mathrm{BV}^{\mathbb{A}} $-Functions*, arXiv:2112.06019
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.OperatorBV

open Bornology Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Interval LineDeriv NNReal Real
  RealInnerProductSpace Topology


private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Taylor integral remainder, radial derivatives, and polynomial decomposition -/

section TaylorAndPolynomials

private lemma contDiff_iteratedDeriv_local {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : ℝ → G} (hg : ContDiff ℝ ∞ g) (n : ℕ) : ContDiff ℝ ∞ (iteratedDeriv n g) := by
  rw [iteratedDeriv_eq_iterate]; exact hg.iterate_deriv n

private lemma contDiff_finset_prod_real {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : E ↦ (1 : ℝ)))
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x :=
      funext fun x ↦ Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Taylor's formula with integral remainder expanded at `1`:**
for a smooth curve `g : ℝ → G` into a complete real normed space and `L ≥ 1`,
`g 0` equals its degree-`(L - 1)` Taylor polynomial at `1` plus the `L`-th order
integral remainder over `[0, 1]`. -/
theorem taylor_integral_remainder_at_one {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] {g : ℝ → G} (hg : ContDiff ℝ ∞ g)
    (L : ℕ) (hL : 1 ≤ L) :
    g 0 = (∑ k ∈ Finset.range L,
        ((-1 : ℝ) ^ k / (k.factorial : ℝ)) • iteratedDeriv k g 1) +
      ((-1 : ℝ) ^ L / ((L - 1).factorial : ℝ)) •
        ∫ t in (0 : ℝ)..1, t ^ (L - 1) • iteratedDeriv L g t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL; clear hL
  induction m with
  | zero =>
    have hftc : ∫ t in (0 : ℝ)..1, deriv g t = g 1 - g 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (hg.differentiable (by simp) t).hasDerivAt)
        ((hg.continuous_deriv (by simp)).intervalIntegrable 0 1)
    simp only [Nat.reduceAdd, Nat.sub_self, pow_zero, one_smul, iteratedDeriv_one, hftc,
      Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, div_one,
      iteratedDeriv_zero, pow_one, neg_smul]
    abel
  | succ m ih =>
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hg1 := contDiff_iteratedDeriv_local hg (m + 1)
    have hg2 := contDiff_iteratedDeriv_local hg (m + 2)
    let u : ℝ → ℝ := fun t ↦ t ^ (m + 1) / ((m + 1 : ℕ) : ℝ)
    let w : ℝ → G := iteratedDeriv (m + 1) g
    let w' : ℝ → G := iteratedDeriv (m + 2) g
    have hu_d (t : ℝ) : HasDerivAt u (t ^ m) t := by
      have h2 : ((m + 1 : ℕ) : ℝ) * t ^ m / ((m + 1 : ℕ) : ℝ) = t ^ m := by field_simp [hm1]
      simpa only [u, Nat.add_sub_cancel, h2] using
        (hasDerivAt_pow (m + 1) t).div_const ((m + 1 : ℕ) : ℝ)
    have hw_d (t : ℝ) : HasDerivAt w (w' t) t := by
      have h := (hg1.differentiable (by simp) t).hasDerivAt; rwa [← iteratedDeriv_succ] at h
    have hc1 : Continuous (fun t : ℝ ↦ t ^ m • w t) := (continuous_pow m).smul hg1.continuous
    have hc2 : Continuous (fun t : ℝ ↦ u t • w' t) :=
      ((continuous_pow (m + 1)).div_const _).smul hg2.continuous
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (hu_d t).smul (hw_d t)) ((hc2.add hc1).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_add (hc2.intervalIntegrable 0 1)
      (hc1.intervalIntegrable 0 1)] at hftc
    have hpull : ∫ t in (0 : ℝ)..1, u t • w' t =
        ((m + 1 : ℕ) : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1, t ^ (m + 1) • w' t := by
      rw [← intervalIntegral.integral_smul]
      exact intervalIntegral.integral_congr fun t _ ↦ by simp only [u, div_eq_inv_mul, mul_smul]
    have hibp : ∫ t in (0 : ℝ)..1, t ^ m • w t =
        ((m + 1 : ℕ) : ℝ)⁻¹ • w 1 -
          ((m + 1 : ℕ) : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1, t ^ (m + 1) • w' t := by
      have hu0 : u 0 = 0 := by simp [u]
      have hu1 : u 1 = ((m + 1 : ℕ) : ℝ)⁻¹ := by simp [u, one_div]
      change (∫ x in (0 : ℝ)..1, u x • w' x) + ∫ x in (0 : ℝ)..1, x ^ m • w x =
        u 1 • w 1 - u 0 • w 0 at hftc
      rw [hu0, zero_smul, sub_zero, hu1, hpull] at hftc
      exact eq_sub_of_add_eq' hftc
    have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hcf1 : ((-1 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) * ((m + 1 : ℕ) : ℝ)⁻¹ =
        (-1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
      rw [hfac]; field_simp [hm1, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]
    have hcf2 : -((-1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) =
        (-1 : ℝ) ^ (m + 2) / ((m + 1).factorial : ℝ) := by rw [pow_succ]; ring
    rw [ih, Nat.add_sub_cancel, hibp, smul_sub, smul_smul, smul_smul, hcf1,
      Finset.sum_range_succ (n := m + 1), Nat.add_sub_cancel, sub_eq_add_neg, ← neg_smul, hcf2,
      add_assoc]

private lemma multiIndex_induction {d : ℕ} (P : (Fin d → ℕ) → Prop)
    (h0 : P 0) (hstep : ∀ α i, P α → P (α + Pi.single i 1)) (α : Fin d → ℕ) : P α := by
  suffices ∀ n (β : Fin d → ℕ), ∑ i, β i = n → P β from this (∑ i, α i) α rfl
  intro n; induction n with
  | zero =>
    intro β hβ
    have : β = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero <|
      (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (β j)) (Finset.mem_univ i)).trans hβ.le
    rwa [this]
  | succ n ih =>
    intro β hβ
    have ⟨i, hi⟩ : ∃ i : Fin d, 0 < β i := by
      by_contra hall; push Not at hall
      have : ∑ i : Fin d, β i = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.le_zero.mp (hall i)
      omega
    let γ : Fin d → ℕ := Function.update β i (β i - 1)
    have hγβ : γ + Pi.single i 1 = β := funext fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp only [Pi.add_apply, γ, Function.update_self, Pi.single_eq_same]; omega
      · simp only [Pi.add_apply, γ, Function.update_of_ne hji, Pi.single_eq_of_ne hji, add_zero]
    have hsum : ∑ j, γ j = n := by
      have h1 : ∑ j, (γ + Pi.single i 1 : Fin d → ℕ) j = (∑ j, γ j) + 1 := by
        rw [Pi.add_def, Finset.sum_add_distrib]; simp [Pi.single_apply]
      rw [hγβ, hβ] at h1; omega
    rw [← hγβ]; exact hstep γ i (ih γ hsum)

private lemma hasDerivAt_radial {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ ∞ f) (x y : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f ((1 - s) • x + s • y))
      (∑ i : Fin (Module.finrank ℝ E),
        ⟪stdOrthonormalBasis ℝ E i, y - x⟫_ℝ •
          lineDeriv ℝ f ((1 - t) • x + t • y) (stdOrthonormalBasis ℝ E i)) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ (1 - s) • x + s • y) (y - x) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • x) (-x) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const x
    have h2 : HasDerivAt (fun s : ℝ ↦ s • y) y t := by
      simpa using (hasDerivAt_id t).smul_const y
    simpa [sub_eq_add_neg, add_comm] using h1.fun_add h2
  have hcomp : HasDerivAt (fun s : ℝ ↦ f ((1 - s) • x + s • y))
      (fderiv ℝ f ((1 - t) • x + t • y) (y - x)) t :=
    (hf.differentiable (by simp) ((1 - t) • x + t • y)).hasFDerivAt.comp_hasDerivAt t hline
  set bE := stdOrthonormalBasis ℝ E
  have hrepr : fderiv ℝ f ((1 - t) • x + t • y) (y - x) =
      ∑ i : Fin (Module.finrank ℝ E), ⟪bE i, y - x⟫_ℝ •
        lineDeriv ℝ f ((1 - t) • x + t • y) (bE i) := by
    conv_lhs => rw [← bE.sum_repr' (y - x)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, (hf.differentiable (by simp) _).lineDeriv_eq_fderiv]
  rwa [hrepr] at hcomp

private lemma prod_pow_add_single {d : ℕ} (a : Fin d → ℝ) (α : Fin d → ℕ) (i : Fin d) :
    (∏ j : Fin d, a j ^ (α + Pi.single i 1 : Fin d → ℕ) j) = (∏ j : Fin d, a j ^ α j) * a i := by
  have h1 (j : Fin d) : a j ^ (α + Pi.single i 1 : Fin d → ℕ) j =
      a j ^ α j * (if j = i then a i else 1) := by
    by_cases hji : j = i
    · subst hji; simp [pow_succ]
    · simp [hji]
  simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

/-- **Multinomial chain rule along radial segments:**
the `m`-th derivative of `s ↦ u ((1 - s) • x + s • y)` expands as a linear combination of
monomials `∏ i, ⟪bE i, y - x⟫^α_i` times `iteratedCoordDerivFun α u ((1 - t) • x + t • y)`
over multi-indices `α` of order `m`. -/
theorem exists_radial_iteratedDeriv_coeffs {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (m : ℕ) :
    ∃ c : (Fin (Module.finrank ℝ E) → ℕ) → ℝ,
      ∀ (u : E → F), ContDiff ℝ ∞ u → ∀ (x y : E) (t : ℝ),
        iteratedDeriv m (fun s : ℝ ↦ u ((1 - s) • x + s • y)) t =
          ∑ α ∈ multiIndicesEq (Module.finrank ℝ E) m,
            c α • (∏ i : Fin (Module.finrank ℝ E),
              ⟪stdOrthonormalBasis ℝ E i, y - x⟫_ℝ ^ α i) •
                iteratedCoordDerivFun α u ((1 - t) • x + t • y) := by
  classical
  set d' := Module.finrank ℝ E; set bE := stdOrthonormalBasis ℝ E
  induction m with
  | zero =>
    refine ⟨fun _ ↦ 1, fun u _ x y t ↦ ?_⟩
    rw [iteratedDeriv_zero, Finset.sum_eq_single (0 : Fin d' → ℕ)]
    · simp [iteratedCoordDerivFun_zero]
    · intro α hα hne; exfalso; rw [mem_multiIndicesEq] at hα; apply hne; ext i
      exact Nat.eq_zero_of_le_zero <|
        (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (α j)) (Finset.mem_univ i)).trans hα.le
    · intro h0; exact absurd (mem_multiIndicesEq.mpr (by simp)) h0
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨fun γ ↦ ∑ i : Fin d', if 0 < γ i then c (Function.update γ i (γ i - 1)) else 0,
      fun u hu x y t ↦ ?_⟩
    rw [iteratedDeriv_succ,
      show iteratedDeriv m (fun s : ℝ ↦ u ((1 - s) • x + s • y)) =
        fun s : ℝ ↦ ∑ α ∈ multiIndicesEq d' m, c α • (∏ i : Fin d', ⟪bE i, y - x⟫_ℝ ^ α i) •
          iteratedCoordDerivFun α u ((1 - s) • x + s • y) from funext fun s ↦ hc u hu x y s]
    have hderiv : HasDerivAt
        (fun s : ℝ ↦ ∑ α ∈ multiIndicesEq d' m, c α • (∏ i : Fin d', ⟪bE i, y - x⟫_ℝ ^ α i) •
          iteratedCoordDerivFun α u ((1 - s) • x + s • y))
        (∑ α ∈ multiIndicesEq d' m, c α • (∏ i : Fin d', ⟪bE i, y - x⟫_ℝ ^ α i) •
          ∑ i : Fin d', ⟪bE i, y - x⟫_ℝ •
            lineDeriv ℝ (iteratedCoordDerivFun α u) ((1 - t) • x + t • y) (bE i)) t :=
      HasDerivAt.fun_sum fun α _ ↦
        ((hasDerivAt_radial (contDiff_iteratedCoordDerivFun α hu) x y t).const_smul _).const_smul _
    rw [hderiv.deriv]
    let term : (Fin d' → ℕ) → F := fun γ ↦
      (∏ j : Fin d', ⟪bE j, y - x⟫_ℝ ^ γ j) • iteratedCoordDerivFun γ u ((1 - t) • x + t • y)
    have hrew : ∑ α ∈ multiIndicesEq d' m, c α • (∏ j : Fin d', ⟪bE j, y - x⟫_ℝ ^ α j) •
          ∑ i : Fin d', ⟪bE i, y - x⟫_ℝ •
            lineDeriv ℝ (iteratedCoordDerivFun α u) ((1 - t) • x + t • y) (bE i) =
        ∑ i : Fin d', ∑ α ∈ multiIndicesEq d' m, c α • term (α + Pi.single i 1) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [term]
      rw [iteratedCoordDerivFun_add_single α i hu, prod_pow_add_single, smul_smul, smul_smul,
        smul_smul]; congr 1; ring
    have hbij (i : Fin d') :
        ∑ α ∈ multiIndicesEq d' m, c α • term (α + Pi.single i 1) =
          ∑ γ ∈ multiIndicesEq d' (m + 1),
            (if 0 < γ i then c (Function.update γ i (γ i - 1)) else 0) • term γ := by
      have hite (γ : Fin d' → ℕ) :
          (if 0 < γ i then c (Function.update γ i (γ i - 1)) else 0) • term γ =
          if 0 < γ i then c (Function.update γ i (γ i - 1)) • term γ else 0 := by split_ifs <;> simp
      simp_rw [hite, ← Finset.sum_filter]
      refine Finset.sum_bij (fun α _ ↦ α + Pi.single i 1) ?_ ?_ ?_ ?_
      · intro α hα; rw [Finset.mem_filter, mem_multiIndicesEq]
        refine ⟨?_, by simp [Pi.add_apply]⟩
        rw [Pi.add_def, Finset.sum_add_distrib]
        simpa [Pi.single_apply] using mem_multiIndicesEq.mp hα
      · intro α₁ _ α₂ _ h; ext j; have hj := congrFun h j; simp only [Pi.add_apply] at hj; omega
      · intro γ hγ; rw [Finset.mem_filter, mem_multiIndicesEq] at hγ
        refine ⟨Function.update γ i (γ i - 1), ?_, ?_⟩
        · rw [mem_multiIndicesEq]
          have h1 : ∑ j, (Function.update γ i (γ i - 1) + Pi.single i 1 : Fin d' → ℕ) j =
              (∑ j, Function.update γ i (γ i - 1) j) + 1 := by
            rw [Pi.add_def, Finset.sum_add_distrib]; simp [Pi.single_apply]
          have h2 : Function.update γ i (γ i - 1) + Pi.single i 1 = γ := funext fun j ↦ by
            by_cases hji : j = i
            · subst hji; simp only [Pi.add_apply, Function.update_self, Pi.single_eq_same]; omega
            · simp only [Pi.add_apply, Function.update_of_ne hji, Pi.single_eq_of_ne hji, add_zero]
          rw [h2, hγ.1] at h1; omega
        · ext j; by_cases hji : j = i
          · subst hji; simp only [Pi.add_apply, Function.update_self, Pi.single_eq_same]; omega
          · simp only [Pi.add_apply, Function.update_of_ne hji, Pi.single_eq_of_ne hji, add_zero]
      · intro α _; congr 2; ext j; by_cases hji : j = i
        · subst hji; simp [Pi.add_apply]
        · simp [Pi.add_apply, Function.update_of_ne hji, Pi.single_eq_of_ne hji]
    rw [hrew]; simp_rw [hbij]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun γ _ ↦ by rw [Finset.sum_smul]

/-- **Bilinear polynomial decomposition of `(y - x)^α`:**
every monomial `∏ i, ⟪bE i, y - x⟫^α_i` separates into a finite sum of products
`∑ κ, q κ x * r κ y` of smooth functions of `x` and `y`. -/
theorem exists_poly_decomp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (α : Fin (Module.finrank ℝ E) → ℕ) :
    ∃ (K : ℕ) (q r : Fin K → E → ℝ),
      (∀ κ, ContDiff ℝ ∞ (q κ)) ∧ (∀ κ, ContDiff ℝ ∞ (r κ)) ∧
      ∀ x y : E,
        (∏ i : Fin (Module.finrank ℝ E), ⟪stdOrthonormalBasis ℝ E i, y - x⟫_ℝ ^ α i) =
          ∑ κ : Fin K, q κ x * r κ y := by
  set bE := stdOrthonormalBasis ℝ E
  refine multiIndex_induction (fun β ↦ ∃ (K : ℕ) (q r : Fin K → E → ℝ),
      (∀ κ, ContDiff ℝ ∞ (q κ)) ∧ (∀ κ, ContDiff ℝ ∞ (r κ)) ∧
      ∀ x y : E, (∏ i, ⟪bE i, y - x⟫_ℝ ^ β i) = ∑ κ : Fin K, q κ x * r κ y) ?_ ?_ α
  · exact ⟨1, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ ↦ contDiff_const, fun _ ↦ contDiff_const,
      fun _ _ ↦ by simp⟩
  · intro β i ⟨K, q, r, hq, hr, hqr⟩
    let q' : Fin (K + K) → E → ℝ := fun κ ↦
      if h : κ.val < K then q ⟨κ.val, h⟩ else fun x ↦ -(q ⟨κ.val - K, by omega⟩ x * ⟪bE i, x⟫_ℝ)
    let r' : Fin (K + K) → E → ℝ := fun κ ↦
      if h : κ.val < K then fun y ↦ r ⟨κ.val, h⟩ y * ⟪bE i, y⟫_ℝ else r ⟨κ.val - K, by omega⟩
    refine ⟨K + K, q', r', fun κ ↦ ?_, fun κ ↦ ?_, fun x y ↦ ?_⟩
    · dsimp only [q']; split_ifs with h
      · exact hq ⟨κ.val, h⟩
      · exact ((hq ⟨κ.val - K, by omega⟩).mul (innerSL ℝ (bE i)).contDiff).neg
    · dsimp only [r']; split_ifs with h
      · exact (hr ⟨κ.val, h⟩).mul (innerSL ℝ (bE i)).contDiff
      · exact hr ⟨κ.val - K, by omega⟩
    · rw [prod_pow_add_single, hqr x y, Fin.sum_univ_add]
      have hL : ∑ κ : Fin K, q' (Fin.castAdd K κ) x * r' (Fin.castAdd K κ) y =
          (∑ κ : Fin K, q κ x * r κ y) * ⟪bE i, y⟫_ℝ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun κ _ ↦ ?_
        simp only [q', r', Fin.val_castAdd, κ.isLt, ↓reduceDIte]; ring
      have hR : ∑ κ : Fin K, q' (Fin.natAdd K κ) x * r' (Fin.natAdd K κ) y =
          -((∑ κ : Fin K, q κ x * r κ y) * ⟪bE i, x⟫_ℝ) := by
        rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun κ _ ↦ ?_
        have hnot : ¬ (K + κ.val < K) := by omega
        simp only [q', r', Fin.val_natAdd, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
        ring
      rw [hL, hR, inner_sub_right, mul_sub, sub_eq_add_neg]

end TaylorAndPolynomials

/-! ### 2. Integral-operator building blocks and $L^p$ estimates on star-shaped domains -/

section BuildingBlocks

private lemma contDiff_lineDeriv_dir {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f) (v : E) :
    ContDiff ℝ ∞ (fun x ↦ lineDeriv ℝ f x v) := by
  have heq : (fun x ↦ lineDeriv ℝ f x v) = fun x ↦ fderiv ℝ f x v :=
    funext fun x ↦ (hf.differentiable (by simp) x).lineDeriv_eq_fderiv
  rw [heq]; exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma continuous_lineDeriv_dir {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f) (v : E) :
    Continuous (fun x ↦ lineDeriv ℝ f x v) := (contDiff_lineDeriv_dir hf v).continuous

private lemma exists_bound_on_bounded_open {d : ℕ} {U : Opens (Euc d)}
    (hUb : Bornology.IsBounded (U : Set (Euc d))) {f : Euc d → ℝ} (hf : Continuous f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ (U : Set (Euc d)), ‖f x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hUb.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max M 0, le_max_right _ _, fun x hx ↦ (hM x (subset_closure hx)).trans (le_max_left _ _)⟩

private lemma tsupport_lineDeriv_subset_local {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (v : E) :
    tsupport (fun x ↦ lineDeriv ℝ f x v) ⊆ tsupport f := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closure
  by_contra hnot
  have hzero : f =ᶠ[𝓝 x] fun _ ↦ (0 : F) :=
    Filter.mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hnot) fun _ hy ↦
      image_eq_zero_of_notMem_tsupport hy
  have hfd : HasFDerivAt f (0 : E →L[ℝ] F) x :=
    (hasFDerivAt_const (0 : F) x).congr_of_eventuallyEq hzero
  exact hx (by simpa using (hfd.hasLineDerivAt v).lineDeriv)

/-- Iterated coordinate differentiation preserves topological support inclusion. -/
theorem tsupport_iteratedCoordDerivFun_subset {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : Fin (Module.finrank ℝ E) → ℕ) {f : E → F} (hf : ContDiff ℝ ∞ f) :
    tsupport (iteratedCoordDerivFun α f) ⊆ tsupport f := by
  refine multiIndex_induction (fun β ↦ tsupport (iteratedCoordDerivFun β f) ⊆ tsupport f)
    (by rw [iteratedCoordDerivFun_zero]) (fun β i ih ↦ ?_) α
  rw [iteratedCoordDerivFun_add_single β i hf]
  exact (tsupport_lineDeriv_subset_local _ _).trans ih

/-- **Fubini swap between a compactly supported spatial integral and an interval integral.** -/
theorem integral_intervalIntegral_swap_compact {d : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a b : ℝ} (hab : a ≤ b) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) {F : ℝ × EuclideanSpace ℝ (Fin d) → G} (hF : Continuous F) :
    ∫ y : EuclideanSpace ℝ (Fin d), φ y • ∫ t in a..b, F (t, y) =
      ∫ t in a..b, ∫ y : EuclideanSpace ℝ (Fin d), φ y • F (t, y) := by
  simp_rw [← intervalIntegral.integral_smul, intervalIntegral.integral_of_le hab]
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := a) (b := b)).prod hφc).exists_bound_of_continuousOn
    ((hφ.comp continuous_snd).smul hF).continuousOn
  have hfin : ((volume.restrict (Ioc a b)).prod (volume : Measure (Euc d)))
      ((Ioc a b) ×ˢ tsupport φ) < ⊤ := by
    rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc, Set.inter_self]
    exact ENNReal.mul_lt_top measure_Ioc_lt_top hφc.measure_lt_top
  have hind : Integrable (Set.indicator ((Ioc a b) ×ˢ tsupport φ) (fun _ ↦ max M 0))
      ((volume.restrict (Ioc a b)).prod volume) :=
    (integrable_indicator_iff (measurableSet_Ioc.prod isClosed_closure.measurableSet)).mpr
      (integrableOn_const (hs := hfin.ne))
  have hae : ∀ᵐ p : ℝ × Euc d ∂((volume.restrict (Ioc a b)).prod volume), p.1 ∈ Ioc a b := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)]
    exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ Eventually.of_forall fun _ ↦ ht
  have hint : Integrable (fun p : ℝ × Euc d ↦ φ p.2 • F p)
      ((volume.restrict (Ioc a b)).prod volume) := by
    refine hind.mono' ((hφ.comp continuous_snd).smul hF).aestronglyMeasurable ?_
    filter_upwards [hae] with p ht
    rcases p with ⟨t, y⟩; dsimp only at ht ⊢
    by_cases hy : y ∈ tsupport φ
    · rw [Set.indicator_of_mem (show (t, y) ∈ (Ioc a b) ×ˢ tsupport φ from ⟨ht, hy⟩)]
      exact (hM (t, y) ⟨Ioc_subset_Icc_self ht, hy⟩).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ le_max_right _ _) _
  exact (MeasureTheory.integral_integral_swap hint).symm

private lemma isFiniteMeasure_restrict_of_isBounded {d : ℕ}
    {U : Opens (Euc d)} (hUb : Bornology.IsBounded (U : Set (Euc d))) :
    IsFiniteMeasure (volume.restrict (U : Set (Euc d))) := by
  refine ⟨?_⟩; rw [Measure.restrict_apply_univ]
  obtain ⟨R, hR⟩ := hUb.subset_closedBall (0 : Euc d)
  exact (measure_mono hR).trans_lt measure_closedBall_lt_top

private lemma eLpNorm_le_of_pointwise_integral_bound {d : ℕ} {V : Type*}
    [NormedAddCommGroup V]
    {U : Opens (Euc d)} (hUb : Bornology.IsBounded (U : Set (Euc d)))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ (∞ : ℝ≥0∞))
    {C₁ : ℝ} (hC₁ : 0 ≤ C₁) {F : Euc d → ℝ} (hF : Continuous F)
    {v : Euc d → V} (hv : Continuous v) (hvc : HasCompactSupport v)
    (hbd : ∀ x ∈ (U : Set (Euc d)), ‖F x‖ ≤ C₁ * ∫ y in (U : Set (Euc d)), ‖v y‖) :
    eLpNorm F p (volume.restrict (U : Set (Euc d))) ≤
      ENNReal.ofReal (C₁ * (volume (U : Set (Euc d))).toReal) *
        eLpNorm v p (volume.restrict (U : Set (Euc d))) := by
  set μU : Measure (Euc d) := volume.restrict (U : Set (Euc d))
  have _ : IsFiniteMeasure μU := isFiniteMeasure_restrict_of_isBounded hUb
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hμU_ne : volume (U : Set (Euc d)) ≠ ⊤ := by
    have hlt := measure_lt_top μU Set.univ; rw [Measure.restrict_apply_univ] at hlt; exact hlt.ne
  have h1 : eLpNorm F p μU ≤ μU Set.univ ^ p.toReal⁻¹ *
      ENNReal.ofReal (C₁ * ∫ y in (U : Set (Euc d)), ‖v y‖) :=
    eLpNorm_le_of_ae_bound hF.aestronglyMeasurable
      ((ae_restrict_mem U.isOpen.measurableSet).mono fun x hx ↦ hbd x hx)
  have hint_eq : ENNReal.ofReal (∫ y in (U : Set (Euc d)), ‖v y‖) = eLpNorm v 1 μU := by
    rw [eLpNorm_one_eq_lintegral_eNorm hv.aestronglyMeasurable,
      ofReal_integral_norm_eq_lintegral_eNorm (hv.integrable_of_hasCompactSupport hvc).integrableOn]
  have hholder : eLpNorm v 1 μU ≤
    eLpNorm v p μU * (volume (U : Set (Euc d))) ^ (1 - p.toReal⁻¹) := by
    simpa [μU, Measure.restrict_apply_univ, one_div] using
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp1 hv.aestronglyMeasurable (μ := μU)
  have hrpow : (volume (U : Set (Euc d))) ^ p.toReal⁻¹ *
      (volume (U : Set (Euc d))) ^ (1 - p.toReal⁻¹) = volume (U : Set (Euc d)) := by
    by_cases h0 : volume (U : Set (Euc d)) = 0
    · rw [h0, ENNReal.zero_rpow_of_pos (inv_pos.mpr (ENNReal.toReal_pos hp0 hptop)), zero_mul]
    · rw [← ENNReal.rpow_add _ _ h0 hμU_ne, add_sub_cancel, ENNReal.rpow_one]
  calc eLpNorm F p μU
      ≤ (volume (U : Set (Euc d))) ^ p.toReal⁻¹ *
          ENNReal.ofReal (C₁ * ∫ y in (U : Set (Euc d)), ‖v y‖) := by
        simpa [μU, Measure.restrict_apply_univ] using h1
    _ = (volume (U : Set (Euc d))) ^ p.toReal⁻¹ * ENNReal.ofReal C₁ * eLpNorm v 1 μU := by
        rw [ENNReal.ofReal_mul hC₁, hint_eq, mul_assoc]
    _ ≤ (volume (U : Set (Euc d))) ^ p.toReal⁻¹ * ENNReal.ofReal C₁ *
          (eLpNorm v p μU * (volume (U : Set (Euc d))) ^ (1 - p.toReal⁻¹)) :=
        mul_le_mul_of_nonneg_left hholder zero_le
    _ = ENNReal.ofReal C₁ * ((volume (U : Set (Euc d))) ^ p.toReal⁻¹ *
          (volume (U : Set (Euc d))) ^ (1 - p.toReal⁻¹)) * eLpNorm v p μU := by ring
    _ = ENNReal.ofReal (C₁ * (volume (U : Set (Euc d))).toReal) * eLpNorm v p μU := by
        rw [hrpow, ENNReal.ofReal_mul hC₁, ENNReal.ofReal_toReal hμU_ne]

/-- **$L^p$ gradient bound for polynomial boundary terms** in the Smith representation. -/
theorem exists_eLpNorm_lineDeriv_polyTerm_le {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {U : Opens (EuclideanSpace ℝ (Fin d))}
    (hUb : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ (∞ : ℝ≥0∞))
    {q η : EuclideanSpace ℝ (Fin d) → ℝ} (hq : ContDiff ℝ ∞ q) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η)
    (hηU : tsupport η ⊆ (U : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (v : EuclideanSpace ℝ (Fin d) → V), ContDiff ℝ ∞ v → HasCompactSupport v →
        ∀ (k : Fin (Module.finrank ℝ V)) (j : Fin d),
          eLpNorm (fun x ↦ lineDeriv ℝ
              (fun z ↦ ⟪stdOrthonormalBasis ℝ V k,
                q z • ∫ y : EuclideanSpace ℝ (Fin d), η y • v y⟫_ℝ)
              x (EuclideanSpace.single j (1 : ℝ))) p
              (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) ≤
            ENNReal.ofReal C *
              eLpNorm v p (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) := by
  set bV := stdOrthonormalBasis ℝ V
  obtain ⟨Mη', hMη'⟩ := hηc.exists_bound_of_continuousOn hη.continuous.continuousOn
  let Mη : ℝ := max Mη' 0; have hMη_nn : 0 ≤ Mη := le_max_right _ _
  have hη_bd (y : Euc d) : ‖η y‖ ≤ Mη := by
    by_cases hy : y ∈ tsupport η
    · exact (hMη' y hy).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]; exact hMη_nn
  choose Mq hMq_nn hMq_bd using fun j : Fin d ↦
    exists_bound_on_bounded_open hUb (continuous_lineDeriv_dir hq (EuclideanSpace.single j (1 : ℝ)))
  let MqMax : ℝ := ∑ j : Fin d, Mq j
  have hMqMax_nn : 0 ≤ MqMax := Finset.sum_nonneg fun j _ ↦ hMq_nn j
  refine ⟨MqMax * Mη * (volume (U : Set (Euc d))).toReal,
    mul_nonneg (mul_nonneg hMqMax_nn hMη_nn) ENNReal.toReal_nonneg, fun v hv hvc k j ↦ ?_⟩
  set c_int : ℝ := ⟪bV k, ∫ y : Euc d, η y • v y⟫_ℝ
  have hld (x : Euc d) : lineDeriv ℝ (fun z ↦ ⟪bV k, q z • ∫ y : Euc d, η y • v y⟫_ℝ) x
      (EuclideanSpace.single j (1 : ℝ)) =
      lineDeriv ℝ q x (EuclideanSpace.single j (1 : ℝ)) * c_int := by
    have heq : (fun z ↦ ⟪bV k, q z • ∫ y : Euc d, η y • v y⟫_ℝ) = fun z ↦ q z * c_int :=
      funext fun z ↦ by simp [c_int, real_inner_smul_right]
    rw [heq, (((hq.differentiable (by simp) x).hasFDerivAt.mul_const c_int).hasLineDerivAt
      _).lineDeriv, smul_apply, ← (hq.differentiable (by simp) x).lineDeriv_eq_fderiv, smul_eq_mul,
      mul_comm]
  have hcontF : Continuous (fun x ↦ lineDeriv ℝ
      (fun z ↦ ⟪bV k, q z • ∫ y : Euc d, η y • v y⟫_ℝ) x (EuclideanSpace.single j (1 : ℝ))) := by
    simp_rw [hld]; exact (continuous_lineDeriv_dir hq _).mul continuous_const
  refine eLpNorm_le_of_pointwise_integral_bound hUb hptop (mul_nonneg hMqMax_nn hMη_nn)
    hcontF hv.continuous hvc fun x hx ↦ ?_
  rw [hld x, norm_mul]
  have h1 : ‖lineDeriv ℝ q x (EuclideanSpace.single j (1 : ℝ))‖ ≤ MqMax :=
    (hMq_bd j x hx).trans (Finset.single_le_sum (fun i _ ↦ hMq_nn i) (Finset.mem_univ j))
  have h2 : ‖c_int‖ ≤ Mη * ∫ y in (U : Set (Euc d)), ‖v y‖ := by
    have hc1 : ‖c_int‖ ≤ ‖∫ y : Euc d, η y • v y‖ := by
      simpa [c_int, bV.orthonormal.1 k] using abs_real_inner_le_norm (bV k) (∫ y, η y • v y)
    refine hc1.trans ((norm_integral_le_integral_norm _).trans ?_)
    have hcompl : ∀ y ∉ (U : Set (Euc d)), ‖η y • v y‖ = 0 := fun y hy ↦ by
      simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hηU h))]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, ← integral_const_mul]
    refine setIntegral_mono_on
      ((hη.continuous.smul hv.continuous).integrable_of_hasCompactSupport
        hηc.smul_right).norm.integrableOn
      ((hv.continuous.norm.integrable_of_hasCompactSupport hvc.norm).const_mul Mη).integrableOn
      U.isOpen.measurableSet fun y _ ↦ by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hη_bd y) (norm_nonneg _)
  have := mul_le_mul h1 h2 (norm_nonneg _) hMqMax_nn; linarith

private def invBump : ContDiffBump (3 / 4 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- Smooth cutoff equal to `t⁻¹` on `[1 / 2, 1]` and vanishing near `0`. -/
def smithInvCutoff (t : ℝ) : ℝ := invBump t * t⁻¹

/-- `smithInvCutoff` is smooth on `ℝ`. -/
theorem contDiff_smithInvCutoff : ContDiff ℝ ∞ smithInvCutoff := by
  rw [contDiff_iff_contDiffAt]; intro t
  by_cases ht : 0 < t
  · exact invBump.contDiff.contDiffAt.mul (contDiffAt_inv ℝ ht.ne')
  · have hev : smithInvCutoff =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds (show t < 1 / 4 by linarith)] with s hs
      have hnot : s ∉ Metric.ball (3 / 4 : ℝ) (1 / 2) := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; intro h; linarith [Set.mem_Iio.mp hs, h.1]
      have hb0 : invBump s = 0 := by
        by_contra hne; exact hnot (invBump.support_eq ▸ Function.mem_support.mpr hne)
      simp [smithInvCutoff, hb0]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- On `[1 / 2, 1]`, `smithInvCutoff t` agrees with `t⁻¹`. -/
theorem smithInvCutoff_eq_inv {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1) :
    smithInvCutoff t = t⁻¹ := by
  have hmem : t ∈ Metric.closedBall (3 / 4 : ℝ) (1 / 4) := by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith [ht.1, ht.2]
  simp [smithInvCutoff, invBump.one_of_mem_closedBall hmem]

/-- Smooth tail integral operator over `t ∈ [1 / 2, 1]` appearing in the Smith representation:
`(smithTailOp w η v) x = ∫ t in (1 / 2)..1, w t • ∫ y, η y • v ((1 - t) • x + t • y)`. -/
def smithTailOp {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (w : ℝ → ℝ) (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → V) (x : EuclideanSpace ℝ (Fin d)) : V :=
  ∫ t in (1 / 2 : ℝ)..1,
    w t • ∫ y : EuclideanSpace ℝ (Fin d), η y • v ((1 - t) • x + t • y)

/-- Definitional equation for `smithTailOp`. -/
theorem smithTailOp_def {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (w : ℝ → ℝ) (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → V) :
    smithTailOp w η v = fun x ↦
      ∫ t in (1 / 2 : ℝ)..1,
        w t • ∫ y : EuclideanSpace ℝ (Fin d), η y • v ((1 - t) • x + t • y) := by
  rfl

/-- Pointwise evaluation of `smithTailOp`. -/
@[simp]
theorem smithTailOp_apply {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (w : ℝ → ℝ) (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → V) (x : EuclideanSpace ℝ (Fin d)) :
    smithTailOp w η v x =
      ∫ t in (1 / 2 : ℝ)..1,
        w t • ∫ y : EuclideanSpace ℝ (Fin d), η y • v ((1 - t) • x + t • y) := by
  rfl

private lemma intervalIntegral_half_one_eq_unit {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (H : ℝ → G) :
    ∫ t in (1 / 2 : ℝ)..1, H t = (1 / 2 : ℝ) • ∫ s in (0 : ℝ)..1, H ((1 + s) / 2) := by
  have h1 := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := (1 : ℝ))
    (c := (1 / 2 : ℝ)) (d := (1 / 2 : ℝ)) (f := H) (by norm_num)
  have h2 : (fun s : ℝ ↦ H ((1 / 2 : ℝ) * s + 1 / 2)) = fun s ↦ H ((1 + s) / 2) :=
    funext fun s ↦ by congr 1; ring
  rw [h2] at h1; norm_num at h1; rw [h1, smul_smul]; norm_num

/-- Smoothness of `smithTailOp w η v` when `w`, `η`, `v` are smooth and `η` has compact
support. -/
theorem contDiff_smithTailOp {d : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    {v : EuclideanSpace ℝ (Fin d) → V} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (smithTailOp w η v) := by
  have hfun : smithTailOp w η v = fun x ↦ (1 / 2 : ℝ) • ∫ s in (0 : ℝ)..1,
      w ((1 + s) / 2) • ∫ y : Euc d, η y • v ((1 - (1 + s) / 2) • x + ((1 + s) / 2) • y) :=
    funext fun x ↦ intervalIntegral_half_one_eq_unit _
  rw [hfun]
  have haff : ContDiff ℝ ∞ (fun p : (Euc d × ℝ) × Euc d ↦
      (1 - (1 + p.1.2) / 2) • p.1.1 + ((1 + p.1.2) / 2) • p.2) :=
    ((contDiff_const.sub ((contDiff_const.add (contDiff_snd.comp contDiff_fst)).div_const 2)).smul
      (contDiff_fst.comp contDiff_fst)).add
      (((contDiff_const.add (contDiff_snd.comp contDiff_fst)).div_const 2).smul contDiff_snd)
  have hprod : ContDiff ℝ ∞ (fun p : Euc d × ℝ ↦ w ((1 + p.2) / 2) •
      ∫ y : Euc d, η y • v ((1 - (1 + p.2) / 2) • p.1 + ((1 + p.2) / 2) • y)) :=
    (hw.comp ((contDiff_const.add contDiff_snd).div_const 2)).smul
      (TauCeti.PDE.contDiff_integral_compact_smul (μ := (volume : Measure (Euc d)))
        hη.continuous hηc (hv.comp haff))
  exact (TauCeti.PDE.contDiff_intervalIntegral_unit hprod).const_smul (1 / 2 : ℝ)

/-- Integration-by-parts directional derivative identity for `smithTailOp`. -/
theorem lineDeriv_smithTailOp {d : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    {v : EuclideanSpace ℝ (Fin d) → V} (hv : ContDiff ℝ ∞ v)
    (x e : EuclideanSpace ℝ (Fin d)) :
    lineDeriv ℝ (smithTailOp w η v) x e =
      smithTailOp (fun t ↦ -(w t * (1 - t) * smithInvCutoff t))
        (fun y ↦ lineDeriv ℝ η y e) v x := by
  have haff : ContDiff ℝ ∞ (fun p : (Euc d × ℝ) × Euc d ↦
      (1 - (1 + p.1.2) / 2) • p.1.1 + ((1 + p.1.2) / 2) • p.2) :=
    ((contDiff_const.sub ((contDiff_const.add (contDiff_snd.comp contDiff_fst)).div_const 2)).smul
      (contDiff_fst.comp contDiff_fst)).add
      (((contDiff_const.add (contDiff_snd.comp contDiff_fst)).div_const 2).smul contDiff_snd)
  let G : Euc d × ℝ → V := fun p ↦ w ((1 + p.2) / 2) •
    ∫ y : Euc d, η y • v ((1 - (1 + p.2) / 2) • p.1 + ((1 + p.2) / 2) • y)
  have hG : ContDiff ℝ ∞ G :=
    (hw.comp ((contDiff_const.add contDiff_snd).div_const 2)).smul
      (TauCeti.PDE.contDiff_integral_compact_smul (μ := (volume : Measure (Euc d)))
        hη.continuous hηc (hv.comp haff))
  have hfun : smithTailOp w η v = (1 / 2 : ℝ) • fun z ↦ ∫ s in (0 : ℝ)..1, G (z, s) :=
    funext fun z ↦ intervalIntegral_half_one_eq_unit _
  have hfd := (TauCeti.PDE.hasFDerivAt_intervalIntegral_unit hG x).const_smul (1 / 2 : ℝ)
  rw [hfun, (hfd.hasLineDerivAt e).lineDeriv, smul_apply]
  have hcont_s : Continuous (fun s : ℝ ↦ fderiv ℝ (fun z ↦ G (z, s)) x) := by
    have heq (s : ℝ) : fderiv ℝ (fun z ↦ G (z, s)) x =
        (fderiv ℝ G (x, s)).comp (ContinuousLinearMap.inl ℝ (Euc d) ℝ) := by
      change fderiv ℝ (G ∘ fun z ↦ (z, s)) x = _
      exact ((hG.differentiable (by simp) (x, s)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).prodMk (hasFDerivAt_const s x))).fderiv
    simp_rw [heq]
    exact ((ContinuousLinearMap.compL ℝ (Euc d) (Euc d × ℝ) V).flip
      (ContinuousLinearMap.inl ℝ (Euc d) ℝ)).continuous.comp
      ((hG.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id))
  have hcomm_e := ((ContinuousLinearMap.apply ℝ V e).intervalIntegral_comp_comm
    (hcont_s.intervalIntegrable (μ := volume) 0 1)).symm
  change (1 / 2 : ℝ) • (ContinuousLinearMap.apply ℝ V e)
      (∫ s in (0 : ℝ)..1, fderiv ℝ (fun z ↦ G (z, s)) x) = _
  rw [hcomm_e]
  have hinner_fd (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) 1) :
      fderiv ℝ (fun z ↦ w t • ∫ y : Euc d, η y • v ((1 - t) • z + t • y)) x e =
        (-(w t * (1 - t) * smithInvCutoff t)) •
          ∫ y : Euc d, lineDeriv ℝ η y e • v ((1 - t) • x + t • y) := by
    have hF_cd : ContDiff ℝ ∞ (fun p : Euc d × Euc d ↦ v ((1 - t) • p.1 + t • p.2)) :=
      hv.comp ((contDiff_fst.const_smul (1 - t)).add (contDiff_snd.const_smul t))
    have hfd_w : HasFDerivAt (fun z ↦ w t • ∫ y : Euc d, η y • v ((1 - t) • z + t • y))
        (w t • ∫ y : Euc d, η y • fderiv ℝ (fun z ↦ v ((1 - t) • z + t • y)) x) x :=
      (TauCeti.PDE.hasFDerivAt_integral_compact_smul (μ := (volume : Measure (Euc d)))
        hη.continuous hηc hF_cd x).const_smul (w t)
    rw [hfd_w.fderiv, smul_apply]
    have hfd_x (y : Euc d) : fderiv ℝ (fun z ↦ v ((1 - t) • z + t • y)) x =
        (1 - t) • fderiv ℝ v ((1 - t) • x + t • y) := by
      have hlin : HasFDerivAt (fun z : Euc d ↦ (1 - t) • z + t • y)
          ((1 - t) • ContinuousLinearMap.id ℝ (Euc d)) x := by
        simpa using ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul (1 - t)).fun_add
          (hasFDerivAt_const (t • y) x)
      change fderiv ℝ (v ∘ fun z ↦ (1 - t) • z + t • y) x = _
      simpa [ContinuousLinearMap.comp_smul] using
        ((hv.differentiable (by simp) _).hasFDerivAt.comp x hlin).fderiv
    have hcont_y : Continuous (fun y : Euc d ↦
        η y • fderiv ℝ (fun z ↦ v ((1 - t) • z + t • y)) x) := by
      simp_rw [hfd_x]
      exact hη.continuous.smul (((hv.continuous_fderiv (by simp)).comp
        (continuous_const.add (continuous_id.const_smul t))).const_smul (1 - t))
    have hev_y := ((ContinuousLinearMap.apply ℝ V e).integral_comp_comm
      (hcont_y.integrable_of_hasCompactSupport (μ := volume) hηc.smul_right)).symm
    change w t • (ContinuousLinearMap.apply ℝ V e)
      (∫ y : Euc d, η y • fderiv ℝ (fun z ↦ v ((1 - t) • z + t • y)) x) = _
    rw [hev_y]
    have hpoint (y : Euc d) : (ContinuousLinearMap.apply ℝ V e)
          (η y • fderiv ℝ (fun z ↦ v ((1 - t) • z + t • y)) x) =
        ((1 - t) * t⁻¹) • (η y • lineDeriv ℝ (fun z ↦ v ((1 - t) • x + t • z)) y e) := by
      have hlin2 : HasFDerivAt (fun z : Euc d ↦ (1 - t) • x + t • z)
          (t • ContinuousLinearMap.id ℝ (Euc d)) y := by
        simpa using (hasFDerivAt_const ((1 - t) • x) y).fun_add
          ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul t)
      have hfd2 : lineDeriv ℝ (fun z ↦ v ((1 - t) • x + t • z)) y e =
          t • fderiv ℝ v ((1 - t) • x + t • y) e := by
        have h := (((hv.differentiable (by simp) _).hasFDerivAt.comp y hlin2).hasLineDerivAt
          e).lineDeriv
        change lineDeriv ℝ (v ∘ fun z ↦ (1 - t) • x + t • z) y e = _
        simpa [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
          map_smul] using h
      have ht0 : t ≠ 0 := by linarith [ht.1]
      simp only [ContinuousLinearMap.apply_apply, smul_apply, hfd_x, hfd2, smul_smul]
      congr 1; field_simp [ht0]
    simp_rw [hpoint, integral_smul]
    have hg_cd : ContDiff ℝ ∞ (fun z : Euc d ↦ v ((1 - t) • x + t • z)) :=
      hv.comp (contDiff_const.add (contDiff_id.const_smul t))
    have hη'_cs : HasCompactSupport (fun y : Euc d ↦ lineDeriv ℝ η y e) :=
      HasCompactSupport.of_support_subset_isCompact hηc
        (subset_closure.trans (tsupport_lineDeriv_subset_local η e))
    have hibp := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (μ := (volume : Measure (Euc d))) (B := ContinuousLinearMap.lsmul ℝ ℝ (E := V))
      (f := η) (f' := fun y ↦ lineDeriv ℝ η y e) (g := fun z ↦ v ((1 - t) • x + t • z))
      (g' := fun y ↦ lineDeriv ℝ (fun z ↦ v ((1 - t) • x + t • z)) y e) (v := e)
      (((continuous_lineDeriv_dir hη e).smul hg_cd.continuous).integrable_of_hasCompactSupport
        hη'_cs.smul_right)
      ((hη.continuous.smul (continuous_lineDeriv_dir hg_cd e)).integrable_of_hasCompactSupport
        hηc.smul_right)
      ((hη.continuous.smul hg_cd.continuous).integrable_of_hasCompactSupport hηc.smul_right)
      (fun y _ ↦ by
        have h := (hη.differentiable (by simp) y).hasFDerivAt.hasLineDerivAt e
        rw [h.lineDeriv]; exact h)
      (fun y _ ↦ by
        have h := (hg_cd.differentiable (by simp) y).hasFDerivAt.hasLineDerivAt e
        rw [h.lineDeriv]; exact h)
    simp only [ContinuousLinearMap.lsmul_apply] at hibp
    rw [hibp, smul_neg, smul_neg, smul_smul, smithInvCutoff_eq_inv ht, ← neg_smul]
    congr 1; ring
  have hcongr : ∫ s in (0 : ℝ)..1, (ContinuousLinearMap.apply ℝ V e)
        (fderiv ℝ (fun z ↦ G (z, s)) x) =
      ∫ s in (0 : ℝ)..1, (-(w ((1 + s) / 2) * (1 - (1 + s) / 2) * smithInvCutoff ((1 + s) / 2))) •
        ∫ y : Euc d, lineDeriv ℝ η y e • v ((1 - (1 + s) / 2) • x + ((1 + s) / 2) • y) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hs
      exact hinner_fd ((1 + s) / 2) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [hcongr, smithTailOp]
  exact (intervalIntegral_half_one_eq_unit (fun t ↦ (-(w t * (1 - t) * smithInvCutoff t)) •
    ∫ y : Euc d, lineDeriv ℝ η y e • v ((1 - t) • x + t • y))).symm

private lemma norm_smithTailOp_le {d : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {U : Opens (Euc d)} {x₀ : Euc d} {r₀ : ℝ}
    (hstar : TauCeti.PDE.IsStarShapedWrtBall (U : Set (Euc d)) x₀ r₀)
    {w : ℝ → ℝ} (hw : Continuous w) {η : Euc d → ℝ} (hη : Continuous η)
    (hηc : HasCompactSupport η) (hη_supp : tsupport η ⊆ Metric.ball x₀ r₀) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (v : Euc d → V), Continuous v → HasCompactSupport v →
        ∀ x ∈ (U : Set (Euc d)),
          ‖smithTailOp w η v x‖ ≤ C * ∫ z in (U : Set (Euc d)), ‖v z‖ := by
  obtain ⟨Mw', hMw'⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (1 / 2 : ℝ) 1)
    hw.continuousOn
  obtain ⟨Mη', hMη'⟩ := hηc.exists_bound_of_continuousOn hη.continuousOn
  let Mw : ℝ := max Mw' 0; let Mη : ℝ := max Mη' 0
  have hMw_nn : 0 ≤ Mw := le_max_right _ _; have hMη_nn : 0 ≤ Mη := le_max_right _ _
  have hη_bd (y : Euc d) : ‖η y‖ ≤ Mη := by
    by_cases hy : y ∈ tsupport η
    · exact (hMη' y hy).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]; exact hMη_nn
  refine ⟨(1 / 2 : ℝ) * (Mw * (Mη * (2 : ℝ) ^ d)), by positivity, fun v hv hvc x hx ↦ ?_⟩
  have hslice (t : ℝ) (ht : t ∈ Set.uIoc (1 / 2 : ℝ) 1) :
      ‖w t • ∫ y : Euc d, η y • v ((1 - t) • x + t • y)‖ ≤
        Mw * (Mη * (2 : ℝ) ^ d) * ∫ z in (U : Set (Euc d)), ‖v z‖ := by
    rw [Set.uIoc_of_le (by norm_num)] at ht
    have ht_icc : t ∈ Icc (1 / 2 : ℝ) 1 := Ioc_subset_Icc_self ht
    have ht_pos : 0 < t := by linarith [ht_icc.1]
    rw [norm_smul]
    have hint_y : ‖∫ y : Euc d, η y • v ((1 - t) • x + t • y)‖ ≤
        Mη * (2 : ℝ) ^ d * ∫ z in (U : Set (Euc d)), ‖v z‖ := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hind_eq : (fun z : Euc d ↦ ‖(U : Set (Euc d)).indicator v z‖) =
          (U : Set (Euc d)).indicator (fun z ↦ ‖v z‖) := funext fun z ↦ by
        by_cases hz : z ∈ (U : Set (Euc d)) <;> simp [hz]
      have hind_int : Integrable (fun y : Euc d ↦
          ‖(U : Set (Euc d)).indicator v ((1 - t) • x + t • y)‖) volume := by
        have h1 : Integrable (fun z : Euc d ↦ ‖(U : Set (Euc d)).indicator v z‖) volume := by
          rw [hind_eq, integrable_indicator_iff U.isOpen.measurableSet]
          exact (hv.norm.integrable_of_hasCompactSupport hvc.norm).integrableOn
        exact (h1.comp_add_left ((1 - t) • x)).comp_smul ht_pos.ne'
      have hmono : ∫ y : Euc d, ‖η y • v ((1 - t) • x + t • y)‖ ≤
          Mη * ∫ y : Euc d, ‖(U : Set (Euc d)).indicator v ((1 - t) • x + t • y)‖ := by
        rw [← integral_const_mul]
        refine integral_mono
          ((hη.smul (hv.comp (by fun_prop))).integrable_of_hasCompactSupport hηc.smul_right).norm
          (hind_int.const_mul Mη) fun y ↦ ?_
        by_cases hy : y ∈ tsupport η
        · rw [Set.indicator_of_mem (hstar.seg_mem hx (hη_supp hy) ⟨by linarith [ht_icc.1],
          ht_icc.2⟩),
            norm_smul]
          exact mul_le_mul_of_nonneg_right (hη_bd y) (norm_nonneg _)
        · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, norm_zero]
          exact mul_nonneg hMη_nn (norm_nonneg _)
      have hcov : ∫ y : Euc d, ‖(U : Set (Euc d)).indicator v ((1 - t) • x + t • y)‖ =
          (t ^ d)⁻¹ * ∫ z in (U : Set (Euc d)), ‖v z‖ := by
        have hsmul := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Euc d)))
          (fun z : Euc d ↦ ‖(U : Set (Euc d)).indicator v ((1 - t) • x + z)‖) t (hR := ht_pos.le)
        have hadd := integral_add_left_eq_self (μ := (volume : Measure (Euc d)))
          (fun z : Euc d ↦ ‖(U : Set (Euc d)).indicator v z‖) ((1 - t) • x)
        rw [finrank_euclideanSpace_fin, smul_eq_mul] at hsmul
        rw [hsmul, hadd, hind_eq, integral_indicator U.isOpen.measurableSet]
      have ht_pow : (t ^ d)⁻¹ ≤ (2 : ℝ) ^ d := by
        rw [← inv_pow]; refine pow_le_pow_left₀ (inv_nonneg.mpr ht_pos.le) ?_ d
        rw [inv_le_comm₀ ht_pos (by norm_num)]; linarith [ht_icc.1]
      refine hmono.trans ?_; rw [hcov, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht_pow
        (setIntegral_nonneg U.isOpen.measurableSet fun _ _ ↦ norm_nonneg _)) hMη_nn
    have := mul_le_mul ((hMw' t ht_icc).trans (le_max_left _ _)) hint_y (norm_nonneg _) hMw_nn
    linarith
  rw [smithTailOp]
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hslice
  have habs : |(1 : ℝ) - 1 / 2| = 1 / 2 := by norm_num
  rw [habs] at hI; linarith

/-- **$L^p$ gradient bound for smooth-tail terms** over `t ∈ [1 / 2, 1]` on a bounded
star-shaped domain `U`. -/
theorem exists_eLpNorm_lineDeriv_smithTailTerm_le {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {U : Opens (EuclideanSpace ℝ (Fin d))}
    (hUb : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin d))))
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ}
    (hstar : TauCeti.PDE.IsStarShapedWrtBall (U : Set (EuclideanSpace ℝ (Fin d))) x₀ r₀)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ (∞ : ℝ≥0∞))
    {q η : EuclideanSpace ℝ (Fin d) → ℝ} (hq : ContDiff ℝ ∞ q) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hη_supp : tsupport η ⊆ Metric.ball x₀ r₀) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (v : EuclideanSpace ℝ (Fin d) → V), ContDiff ℝ ∞ v → HasCompactSupport v →
        ∀ (k : Fin (Module.finrank ℝ V)) (j : Fin d),
          eLpNorm (fun x ↦ lineDeriv ℝ
              (fun z ↦ ⟪stdOrthonormalBasis ℝ V k, q z • smithTailOp smithInvCutoff η v z⟫_ℝ)
              x (EuclideanSpace.single j (1 : ℝ))) p
              (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) ≤
            ENNReal.ofReal C *
              eLpNorm v p (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) := by
  set bV := stdOrthonormalBasis ℝ V
  obtain ⟨Mq, hMq_nn, hq_bd⟩ := exists_bound_on_bounded_open hUb hq.continuous
  choose Mdq hMdq_nn hMdq_bd using fun j : Fin d ↦
    exists_bound_on_bounded_open hUb (continuous_lineDeriv_dir hq (EuclideanSpace.single j (1 : ℝ)))
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := norm_smithTailOp_le (V := V) hstar contDiff_smithInvCutoff.continuous
    hη.continuous hηc hη_supp
  choose C₁ hC₁_nn hC₁ using fun j : Fin d ↦
    norm_smithTailOp_le (V := V) hstar
      (by have := contDiff_smithInvCutoff.continuous; fun_prop : Continuous fun t : ℝ ↦
        -(smithInvCutoff t * (1 - t) * smithInvCutoff t))
      (continuous_lineDeriv_dir hη (EuclideanSpace.single j (1 : ℝ)))
      (HasCompactSupport.of_support_subset_isCompact hηc
        (subset_closure.trans (tsupport_lineDeriv_subset_local η _)))
      ((tsupport_lineDeriv_subset_local η _).trans hη_supp)
  let Ctot : ℝ := (∑ j : Fin d, Mdq j) * C₀ + Mq * (∑ j : Fin d, C₁ j)
  have hCtot_nn : 0 ≤ Ctot :=
    add_nonneg (mul_nonneg (Finset.sum_nonneg fun j _ ↦ hMdq_nn j) hC₀_nn)
      (mul_nonneg hMq_nn (Finset.sum_nonneg fun j _ ↦ hC₁_nn j))
  refine ⟨Ctot * (volume (U : Set (Euc d))).toReal, mul_nonneg hCtot_nn ENNReal.toReal_nonneg,
    fun v hv hvc k j ↦ ?_⟩
  set e_j : Euc d := EuclideanSpace.single j (1 : ℝ)
  have hT_cd := contDiff_smithTailOp contDiff_smithInvCutoff hη hηc hv
  have hld (x : Euc d) :
      lineDeriv ℝ (fun z ↦ ⟪bV k, q z • smithTailOp smithInvCutoff η v z⟫_ℝ) x e_j =
      lineDeriv ℝ q x e_j * ⟪bV k, smithTailOp smithInvCutoff η v x⟫_ℝ +
        q x * ⟪bV k, lineDeriv ℝ (smithTailOp smithInvCutoff η v) x e_j⟫_ℝ := by
    have heq : (fun z ↦ ⟪bV k, q z • smithTailOp smithInvCutoff η v z⟫_ℝ) =
        q * (fun z ↦ ⟪bV k, smithTailOp smithInvCutoff η v z⟫_ℝ) :=
      funext fun z ↦ real_inner_smul_right _ _ _
    have h2 : HasFDerivAt (fun z ↦ ⟪bV k, smithTailOp smithInvCutoff η v z⟫_ℝ)
        ((innerSL ℝ (bV k)).comp (fderiv ℝ (smithTailOp smithInvCutoff η v) x)) x :=
      (innerSL ℝ (bV k)).hasFDerivAt.comp x (hT_cd.differentiable (by simp) x).hasFDerivAt
    rw [heq, (((hq.differentiable (by simp) x).hasFDerivAt.mul h2).hasLineDerivAt e_j).lineDeriv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      smul_eq_mul]
    rw [← (hq.differentiable (by simp) x).lineDeriv_eq_fderiv,
      ← (hT_cd.differentiable (by simp) x).lineDeriv_eq_fderiv]; ring
  have hcontF : Continuous
      (fun x ↦ lineDeriv ℝ (fun z ↦ ⟪bV k, q z • smithTailOp smithInvCutoff η v z⟫_ℝ) x e_j) :=
    continuous_lineDeriv_dir ((innerSL ℝ (bV k)).contDiff.comp (hq.smul hT_cd)) e_j
  refine eLpNorm_le_of_pointwise_integral_bound hUb hptop hCtot_nn hcontF hv.continuous hvc
    fun x hx ↦ ?_
  rw [hld x, lineDeriv_smithTailOp contDiff_smithInvCutoff hη hηc hv]
  refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
  have ha1 : ‖lineDeriv ℝ q x e_j‖ ≤ ∑ i : Fin d, Mdq i :=
    (hMdq_bd j x hx).trans (Finset.single_le_sum (fun i _ ↦ hMdq_nn i) (Finset.mem_univ j))
  have ha2_in :
      ‖⟪bV k, smithTailOp smithInvCutoff η v x⟫_ℝ‖ ≤ ‖smithTailOp smithInvCutoff η v x‖ := by
    simpa [bV.orthonormal.1 k] using
      abs_real_inner_le_norm (bV k) (smithTailOp smithInvCutoff η v x)
  have hb2_in : ‖⟪bV k, smithTailOp (fun t ↦ -(smithInvCutoff t * (1 - t) * smithInvCutoff t))
      (fun y ↦ lineDeriv ℝ η y e_j) v x⟫_ℝ‖ ≤
      ‖smithTailOp (fun t ↦ -(smithInvCutoff t * (1 - t) * smithInvCutoff t))
        (fun y ↦ lineDeriv ℝ η y e_j) v x‖ := by
    simpa [bV.orthonormal.1 k] using abs_real_inner_le_norm (bV k) _
  have hb2 := hb2_in.trans ((hC₁ j v hv.continuous hvc x hx).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun i _ ↦ hC₁_nn i) (Finset.mem_univ j))
    (setIntegral_nonneg U.isOpen.measurableSet fun _ _ ↦ norm_nonneg _)))
  have h1 := mul_le_mul ha1 (ha2_in.trans (hC₀ v hv.continuous hvc x hx)) (norm_nonneg _)
    (Finset.sum_nonneg fun i _ ↦ hMdq_nn i)
  have h2 := mul_le_mul (hq_bd x hx) hb2 (norm_nonneg _) hMq_nn
  linarith

/-- **$L^p$ gradient bound for singular-integral terms** in the Smith representation on a
bounded star-shaped domain `U` ($1 < p < \infty$). -/
theorem exists_eLpNorm_lineDeriv_singTerm_le {d : ℕ} (hd : 0 < d) {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)}
    {U : Opens (EuclideanSpace ℝ (Fin d))}
    (hUb : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin d))))
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ}
    (hstar : TauCeti.PDE.IsStarShapedWrtBall (U : Set (EuclideanSpace ℝ (Fin d))) x₀ r₀)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ (∞ : ℝ≥0∞))
    {q ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hq : ContDiff ℝ ∞ q) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψ_supp : tsupport ψ ⊆ Metric.ball x₀ r₀)
    (r_w : Fin (Module.finrank ℝ W)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (v : EuclideanSpace ℝ (Fin d) → V), ContDiff ℝ ∞ v → HasCompactSupport v →
        ∀ j : Fin d,
          eLpNorm (fun x ↦ lineDeriv ℝ
              (fun z ↦ q z * smithAvgOp ψ
                (fun y ↦ ⟪stdOrthonormalBasis ℝ W r_w, firstOrderApply A v y⟫_ℝ) z)
              x (EuclideanSpace.single j (1 : ℝ))) p
              (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) ≤
            ENNReal.ofReal C *
              eLpNorm (firstOrderApply A v) p
                (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) := by
  set bW := stdOrthonormalBasis ℝ W; set μU := volume.restrict (U : Set (Euc d))
  obtain ⟨Cψ, hCψ_pos, hCψ⟩ :=
    exists_eLpNorm_lineDeriv_smithAvgOp_le hd hUb hstar hψ hψc hψ_supp hp1 hptop
  obtain ⟨Mq, hMq_nn, hq_bd⟩ := exists_bound_on_bounded_open hUb hq.continuous
  choose Mdq hMdq_nn hMdq_bd using fun j : Fin d ↦
    exists_bound_on_bounded_open hUb (continuous_lineDeriv_dir hq (EuclideanSpace.single j (1 : ℝ)))
  let MdqMax : ℝ := ∑ j : Fin d, Mdq j
  have hMdqMax_nn : 0 ≤ MdqMax := Finset.sum_nonneg fun j _ ↦ hMdq_nn j
  refine ⟨(MdqMax + Mq) * Cψ, mul_nonneg (add_nonneg hMdqMax_nn hMq_nn) hCψ_pos.le,
    fun v hv hvc j ↦ ?_⟩
  set e_j : Euc d := EuclideanSpace.single j (1 : ℝ)
  let w : Euc d → ℝ := fun y ↦ ⟪bW r_w, firstOrderApply A v y⟫_ℝ
  have hw_cd : ContDiff ℝ ∞ w := (innerSL ℝ (bW r_w)).contDiff.comp (contDiff_firstOrderApply A hv)
  have hw_cs : HasCompactSupport w :=
    (hasCompactSupport_firstOrderApply A hvc).comp_left (inner_zero_right _)
  have hS_cd : ContDiff ℝ ∞ (smithAvgOp ψ w) := contDiff_smithAvgOp hψ hψc hw_cd
  have hld : (fun x ↦ lineDeriv ℝ (fun z ↦ q z * smithAvgOp ψ w z) x e_j) =
      (fun x ↦ lineDeriv ℝ q x e_j * smithAvgOp ψ w x) +
      (fun x ↦ q x * lineDeriv ℝ (smithAvgOp ψ w) x e_j) := funext fun x ↦ by
    have h1 := (hq.differentiable (by simp) x).hasFDerivAt
    have h2 := (hS_cd.differentiable (by simp) x).hasFDerivAt
    rw [((h1.fun_mul h2).hasLineDerivAt e_j).lineDeriv]
    simp only [Pi.add_apply, add_apply, smul_apply, smul_eq_mul]
    rw [← (hq.differentiable (by simp) x).lineDeriv_eq_fderiv,
      ← (hS_cd.differentiable (by simp) x).lineDeriv_eq_fderiv]; ring
  rw [hld]
  have hterm1 : eLpNorm (fun x ↦ lineDeriv ℝ q x e_j * smithAvgOp ψ w x) p μU ≤
      ENNReal.ofReal MdqMax * eLpNorm (smithAvgOp ψ w) p μU := by
    rw [← Real.eNorm_eq_ofReal hMdqMax_nn, ← eLpNorm_const_smul]
    refine eLpNorm_mono_ae
      ((continuous_lineDeriv_dir hq _).mul hS_cd.continuous).aestronglyMeasurable
      ((ae_restrict_mem U.isOpen.measurableSet).mono fun x hx ↦ ?_)
    rw [norm_mul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hMdqMax_nn]
    exact mul_le_mul_of_nonneg_right
      ((hMdq_bd j x hx).trans (Finset.single_le_sum (fun i _ ↦ hMdq_nn i) (Finset.mem_univ j)))
      (norm_nonneg _)
  have hterm2 : eLpNorm (fun x ↦ q x * lineDeriv ℝ (smithAvgOp ψ w) x e_j) p μU ≤
      ENNReal.ofReal Mq * eLpNorm (fun x ↦ lineDeriv ℝ (smithAvgOp ψ w) x e_j) p μU := by
    rw [← Real.eNorm_eq_ofReal hMq_nn, ← eLpNorm_const_smul]
    refine eLpNorm_mono_ae
      (hq.continuous.mul (continuous_lineDeriv_dir hS_cd _)).aestronglyMeasurable
      ((ae_restrict_mem U.isOpen.measurableSet).mono fun x hx ↦ ?_)
    rw [norm_mul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hMq_nn]
    exact mul_le_mul_of_nonneg_right (hq_bd x hx) (norm_nonneg _)
  have hw_le : eLpNorm w p μU ≤ eLpNorm (firstOrderApply A v) p μU :=
    eLpNorm_mono hw_cd.continuous.aestronglyMeasurable fun y ↦ by
      simpa [w, bW.orthonormal.1 r_w] using abs_real_inner_le_norm (bW r_w) (firstOrderApply A v y)
  have hS_bd := hCψ w hw_cd hw_cs
  have h1 := hterm1.trans (mul_le_mul_of_nonneg_left
    (hS_bd.1.trans (mul_le_mul_of_nonneg_left hw_le zero_le)) zero_le)
  have h2 := hterm2.trans (mul_le_mul_of_nonneg_left
    ((hS_bd.2 j).trans (mul_le_mul_of_nonneg_left hw_le zero_le)) zero_le)
  refine (eLpNorm_add_le Fact.out).trans ((add_le_add h1 h2).trans_eq ?_)
  rw [ENNReal.ofReal_mul (add_nonneg hMdqMax_nn hMq_nn), ENNReal.ofReal_add hMdqMax_nn hMq_nn]; ring


end BuildingBlocks

end PaperLib.OperatorBV

end
