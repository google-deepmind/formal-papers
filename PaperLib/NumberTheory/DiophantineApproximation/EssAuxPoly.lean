/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.EssAbsEvertse
public import PaperLib.NumberTheory.DiophantineApproximation.EssFormRoth
public import TauCeti.RingTheory.MvPolynomial.HasseDeriv.Subspace

import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import PaperLib.NumberTheory.DiophantineApproximation.EssAuxConstruct
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Auxiliary Polynomial Contradiction Engine for Lacunary Height Cubes

Combines Evertse's absolute triangularization (`EssAbsEvertse`), integer auxiliary polynomials
(`EssAuxConstruct`), linear-form Roth's lemma (`EssFormRoth`), and codimension-one Hasse-jet
nonvanishing (`HasseDeriv.Subspace`) to rule out long lacunary negative-sum height cubes under
standard Lean axioms.

## Main definitions

* `PaperLib.NumberTheory.DiophantineApproximation.infPlacePow`: place-wise power weight supported
  on infinite places with exponent `[F_w : ℝ] / [F : ℚ]`.
* `PaperLib.NumberTheory.DiophantineApproximation.intL1`: `ℓ¹`-norm of coefficient magnitudes of a
  multivariate integer polynomial.

## Main results

* `PaperLib.NumberTheory.DiophantineApproximation`:
  `exists_hasseDeriv_blockLinearForm_ne_zero_of_formIndex_lt` — Hasse-derivative nonvanishing along
  codimension-one orthogonal subspaces from `formIndex` bounds.
* `PaperLib.NumberTheory.DiophantineApproximation.finprod_infPlacePow`: product formula identity
  `∏ᶠ u, infPlacePow F R u = R`.
* `PaperLib.NumberTheory.DiophantineApproximation.normAbs_eval_map_int_le`: local place bound on
  evaluations of integer multivariate polynomials.
* `PaperLib.NumberTheory.DiophantineApproximation.exists_balanced_degrees`: balanced multidegree
  selection for lacunary height sequences.
* `PaperLib.NumberTheory.DiophantineApproximation.not_exists_lacunary_topGap_fixedPerm`:
  fixed-permutation contradiction for lacunary negative-sum height cubes.
* `PaperLib.NumberTheory.DiophantineApproximation.not_exists_lacunary_topGap`: general
  auxiliary-polynomial contradiction for lacunary negative-sum height cubes.

## References

* J.-H. Evertse and H. P. Schlickewei, *A quantitative version of the Absolute Subspace Theorem*,
  J. reine angew. Math. 548 (2002), 21–127, doi:10.1515/crll.2002.060.
* J.-H. Evertse, H. P. Schlickewei, and W. M. Schmidt, *Linear Equations in Variables which Lie
  in a Multiplicative Group*, Ann. of Math. 155 (2002), 807–836, doi:10.2307/3062133.
* J.-H. Evertse and K. Győry, *Unit Equations in Diophantine Number Theory*, Cambridge University
  Press, 2015, doi:10.1017/cbo9781316160749.
-/

noncomputable section

open Finset Function IsDedekindDomain Matrix Module MvPolynomial NumberField
open TauCeti TauCeti.GlobalNumberFields
open scoped ENNReal

namespace PaperLib.NumberTheory.DiophantineApproximation

/-! ### Part 1: Bridge from `formIndex` to Nonzero Subspace Hasse Derivatives -/

section FormIndexBridge

private lemma exists_leftInv_blockLinearForm_off {E : Type*} [Field E] {m N : ℕ}
    {z : Fin m → Fin N → E} {i₀ : Fin m → Fin N} (hi₀ : ∀ h, z h (i₀ h) ≠ 0)
    {w : Fin m → Fin (N - 1) → Fin N → E}
    (hw_li : ∀ h, LinearIndependent E (w h)) (hwz : ∀ h a, w h a ⬝ᵥ z h = 0) :
    ∃ Ψ : MvPolynomial (Fin m × Fin (N - 1)) E →ₐ[E] MvPolynomial (Fin m × Fin N) E,
      ∀ h l, l ≠ i₀ h →
        Ψ (aeval (blockLinearForm (fun h' l' a ↦ w h' a l'))
          (X (h, l) : MvPolynomial (Fin m × Fin N) E)) = X (h, l) := by
  classical
  have hcard (h : Fin m) : Fintype.card (Fin (N - 1)) = Fintype.card {l : Fin N // l ≠ i₀ h} := by
    rw [Fintype.card_subtype, show Finset.univ.filter (fun l : Fin N ↦ l ≠ i₀ h) =
      univ.erase (i₀ h) from by ext l; simp, Finset.card_erase_of_mem (mem_univ _),
      Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  let e (h : Fin m) : Fin (N - 1) ≃ {l : Fin N // l ≠ i₀ h} := Fintype.equivOfCardEq (hcard h)
  let M : Fin m → Matrix (Fin (N - 1)) (Fin (N - 1)) E := fun h r a ↦ w h a (e h r).val
  have hM_unit (h : Fin m) : IsUnit (M h).det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    change Function.Injective (M h).mulVecLin
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro c hc
    let v : Fin N → E := ∑ a : Fin (N - 1), c a • w h a
    have hv_off (l : Fin N) (hl : l ≠ i₀ h) : v l = 0 := by
      have h1 := congrFun (LinearMap.mem_ker.mp hc) ((e h).symm ⟨l, hl⟩)
      rw [Matrix.mulVecLin_apply] at h1
      simp only [Matrix.mulVec, dotProduct, M, Equiv.apply_symm_apply, Pi.zero_apply] at h1
      simpa [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using h1
    have hv_dot : v ⬝ᵥ z h = 0 := by
      simp only [v, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun a _ ↦ by
        rw [show ∑ l : Fin N, c a * w h a l * z h l = c a * (w h a ⬝ᵥ z h) by
          simp only [dotProduct, Finset.mul_sum, mul_assoc], hwz h a, mul_zero]
    have hv_i0 : v (i₀ h) = 0 := by
      rw [dotProduct, ← Finset.add_sum_erase _ _ (mem_univ (i₀ h)),
        Finset.sum_eq_zero fun l hl ↦ by rw [hv_off l (Finset.ne_of_mem_erase hl), zero_mul],
        add_zero] at hv_dot
      exact (mul_eq_zero.mp hv_dot).resolve_right (hi₀ h)
    exact funext (Fintype.linearIndependent_iff.mp (hw_li h) c (funext fun l ↦
      (eq_or_ne l (i₀ h)).elim (fun heq ↦ heq ▸ hv_i0) (hv_off l)))
  let Ψ : MvPolynomial (Fin m × Fin (N - 1)) E →ₐ[E] MvPolynomial (Fin m × Fin N) E :=
    aeval fun p ↦ ∑ r : Fin (N - 1), C ((M p.1)⁻¹ p.2 r) * X (p.1, (e p.1 r).val)
  refine ⟨Ψ, fun h l hl ↦ ?_⟩
  let s : Fin (N - 1) := (e h).symm ⟨l, hl⟩; have hes : (e h s).val = l := by simp [s]
  simp only [aeval_X, blockLinearForm_apply, map_sum, map_mul, algHom_C, algebraMap_eq, Ψ]
  rw [show ∑ a : Fin (N - 1), C (w h a l) *
        ∑ r : Fin (N - 1), C ((M h)⁻¹ a r) * X (h, (e h r).val) =
        ∑ r : Fin (N - 1), C (((M h) * (M h)⁻¹) s r) * X (h, (e h r).val) by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ ↦ by simp only [M, hes, map_mul, mul_assoc],
    Matrix.mul_nonsing_inv (M h) (hM_unit h),
    Finset.sum_eq_single s (fun r _ hrs ↦ by simp [hrs.symm]) (by simp)]
  simp [hes]

/-- Given a polynomial `F` over `E` with `formIndex d z F < t`, and in each block `h` a
codimension-one subspace spanned by linearly independent `w h : Fin (N - 1) → Fin N → E` orthogonal
to `z h ≠ 0`, there exists a Hasse derivative order `i` of normalized total weight `< t` whose
specialization along `blockLinearForm` is nonzero. -/
public theorem exists_hasseDeriv_blockLinearForm_ne_zero_of_formIndex_lt {E : Type*} [Field E]
    {m N : ℕ} {d : Fin m → ℕ} (hd : ∀ h, 0 < d h) {z : Fin m → Fin N → E} (hz : ∀ h, z h ≠ 0)
    {w : Fin m → Fin (N - 1) → Fin N → E} (hw_li : ∀ h, LinearIndependent E (w h))
    (hwz : ∀ h a, w h a ⬝ᵥ z h = 0) {F : MvPolynomial (Fin m × Fin N) E}
    {t : ℝ} (ht : 0 < t) (hidx : MvPolynomial.formIndex d z F < ENNReal.ofReal t) :
    ∃ i : Fin m × Fin N →₀ ℕ,
      (∑ h : Fin m, (∑ l : Fin N, (i (h, l) : ℝ)) / (d h : ℝ)) < t ∧
      aeval (blockLinearForm (fun h l a ↦ w h a l)) (MvPolynomial.hasseDeriv i F) ≠ 0 := by
  classical
  choose i₀ hi₀' using fun h ↦ Function.ne_iff.mp (hz h)
  have hi₀ (h : Fin m) : z h (i₀ h) ≠ 0 := hi₀' h
  set G : MvPolynomial (Fin m × Fin N) E := substFormInv z i₀ F
  have hFG : F = substForm z i₀ G := (substForm_substFormInv hi₀ F).symm
  rw [formIndex_eq_iInf hi₀] at hidx
  obtain ⟨n₀, hn₀⟩ := iInf_lt_iff.mp hidx
  obtain ⟨hn₀_supp, hn₀_lt⟩ := iInf_lt_iff.mp hn₀
  let diag (n : Fin m × Fin N →₀ ℕ) := n.filter fun p ↦ p.2 = i₀ p.1
  let off (n : Fin m × Fin N →₀ ℕ) := n.filter fun p ↦ ¬p.2 = i₀ p.1
  let i : Fin m × Fin N →₀ ℕ := diag n₀
  have hi_wt : (∑ h : Fin m, (∑ l : Fin N, (i (h, l) : ℝ)) / (d h : ℝ)) < t := by
    rw [show ∑ h : Fin m, (∑ l : Fin N, (i (h, l) : ℝ)) / (d h : ℝ) =
        ∑ h : Fin m, (n₀ (h, i₀ h) : ℝ) / (d h : ℝ) from
      Finset.sum_congr rfl fun h _ ↦ congrArg (· / (d h : ℝ)) <| by
        rw [Finset.sum_eq_single (i₀ h)]
        · simp [i, diag]
        · intro l _ hli; simp [i, diag, hli]
        · exact fun hnot ↦ absurd (mem_univ _) hnot]
    have henn : ENNReal.ofReal (∑ h : Fin m, (n₀ (h, i₀ h) : ℝ) / (d h : ℝ)) =
        ∑ h : Fin m, (n₀ (h, i₀ h) : ℝ≥0∞) / (d h : ℝ≥0∞) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun h _ ↦ by positivity)]
      exact Finset.sum_congr rfl fun h _ ↦ by
        rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (hd h)),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    rw [← henn] at hn₀_lt; exact (ENNReal.ofReal_lt_ofReal_iff ht).mp hn₀_lt
  refine ⟨i, hi_wt, ?_⟩
  let S := MvPolynomial (Fin m × Fin (N - 1)) E
  let a : Fin m × Fin N → S := blockLinearForm (fun h l k ↦ w h k l)
  let Φ : MvPolynomial (Fin m × Fin N) E →ₐ[E] S := aeval a
  let π_diag : MvPolynomial (Fin m × Fin N) S →ₐ[S] MvPolynomial (Fin m × Fin N) S :=
    aeval fun p ↦ if p.2 = i₀ p.1 then X p else 0
  have hπ_mon (s : Fin m × Fin N →₀ ℕ) (r : S) :
      π_diag (monomial s r) = if ∀ p, p.2 ≠ i₀ p.1 → s p = 0 then monomial s r else 0 := by
    by_cases hall : ∀ p, p.2 ≠ i₀ p.1 → s p = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
      conv_lhs => rw [monomial_eq, map_mul, algHom_C, algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod]
      rw [show ∏ p, π_diag (X p ^ s p) = ∏ p, (X p : MvPolynomial (Fin m × Fin N) S) ^ s p from
        Finset.prod_congr rfl fun p _ ↦ by
          rw [map_pow]; dsimp only [π_diag]; rw [aeval_X]
          by_cases hp : p.2 = i₀ p.1
          · simp [hp]
          · simp [hp, hall p hp],
        ← Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), ← monomial_eq]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hall), monomial_eq, map_mul, algHom_C,
        algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod]
      push Not at hall; obtain ⟨p, hp, hsp⟩ := hall
      rw [Finset.prod_eq_zero (mem_univ p) (by
        rw [map_pow]; dsimp only [π_diag]; rw [aeval_X, ite_eq_right hp, zero_pow hsp]), mul_zero]
  have hπ_coeff (H : MvPolynomial (Fin m × Fin N) S) : (π_diag H).coeff i = H.coeff i := by
    conv_lhs => rw [H.as_sum, map_sum]
    rw [coeff_sum, Finset.sum_eq_single i]
    · rw [hπ_mon, ite_eq_left (fun p hp ↦ by simp [i, diag, hp]), coeff_monomial]; simp
    · intro s _ hsi; rw [hπ_mon]; split_ifs
      · rw [coeff_monomial, ite_eq_right hsi.symm]
      · simp
    · intro hnot; simp [MvPolynomial.notMem_support_iff.mp hnot]
  let Θ : MvPolynomial (Fin m × Fin N) E →+* MvPolynomial (Fin m × Fin N) S :=
    π_diag.toRingHom.comp ((taylor a).toRingHom.comp
      ((MvPolynomial.map (C : E →+* S)).comp (substForm z i₀).toRingHom))
  have hΘ_X_diag (h : Fin m) : Θ (X (h, i₀ h)) = C (C (z h (i₀ h))) * X (h, i₀ h) := by
    have hdot : ∑ l : Fin N, C (z h l) * a (h, l) = 0 := by
      simp only [a, blockLinearForm_apply, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [show ∑ l : Fin N, C (z h l) * (C (w h k l) * X (h, k)) =
            C (w h k ⬝ᵥ z h) * X (h, k) by
          rw [dotProduct, map_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ ↦ by rw [← mul_assoc, ← C_mul, mul_comm (z h l)],
          hwz h k, map_zero, zero_mul]
    change π_diag (taylor a (MvPolynomial.map C (substForm z i₀ (X (h, i₀ h))))) = _
    rw [substForm_X_self, map_sum, map_sum, map_sum]
    simp_rw [show ∀ l : Fin N, π_diag (taylor a (MvPolynomial.map C (C (z h l) * X (h, l)))) =
        C (C (z h l)) * π_diag (X (h, l)) + C (C (z h l) * a (h, l)) from fun l ↦ by
      simp only [map_mul, map_C, map_X, taylor_X, mul_add, map_add, algHom_C, algebraMap_eq]]
    rw [Finset.sum_add_distrib, show ∑ l : Fin N, C (C (z h l)) * π_diag (X (h, l)) =
        C (C (z h (i₀ h))) * X (h, i₀ h) by
      rw [Finset.sum_eq_single (i₀ h) (fun l _ hli ↦ by simp [π_diag, hli]) (by simp)]
      simp [π_diag], ← map_sum, hdot, map_zero, add_zero]
  have hΘ_mon (n : Fin m × Fin N →₀ ℕ) :
      Θ (monomial n (G.coeff n)) = monomial (diag n)
        (C (∏ h : Fin m, z h (i₀ h) ^ n (h, i₀ h)) * Φ (monomial (off n) (G.coeff n))) := by
    rw [show monomial n (G.coeff n) = monomial (off n) (G.coeff n) * monomial (diag n) 1 by
      rw [monomial_mul_monomial, mul_one,
        ← (Finsupp.filter_add_filter_not n _).symm.trans (add_comm _ _)], map_mul]
    have hoff_eq : Θ (monomial (off n) (G.coeff n)) = C (Φ (monomial (off n) (G.coeff n))) := by
      rw [monomial_eq, map_mul, show Θ (C (G.coeff n)) = C (C (G.coeff n)) by simp [Θ],
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod, map_mul, algHom_C, algebraMap_eq,
        map_prod, map_mul, map_prod]
      congr 1; refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [map_pow, map_pow, map_pow]; by_cases hp : p.2 = i₀ p.1
      · simp [off, hp]
      · simp [Θ, substForm_X_of_ne hp, map_X, taylor_X, π_diag, hp, Φ]
    have hdiag_eq : Θ (monomial (diag n) 1) =
        monomial (diag n) (C (∏ h : Fin m, z h (i₀ h) ^ n (h, i₀ h))) := by
      rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod,
        monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_prod_type,
        Fintype.prod_prod_type, map_prod, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun h _ ↦ ?_
      rw [Finset.prod_eq_single (i₀ h) (fun l _ hli ↦ by simp [diag, hli]) (by simp),
        Finset.prod_eq_single (i₀ h) (fun l _ hli ↦ by simp [diag, hli]) (by simp),
        map_pow, hΘ_X_diag h, mul_pow, map_pow]
      simp [diag]
    rw [hoff_eq, hdiag_eq, C_mul_monomial, mul_comm]
  set Q₀ := ∑ n ∈ G.support with diag n = i, monomial (off n) (G.coeff n)
  have hΦF : Φ (MvPolynomial.hasseDeriv i F) =
      C (∏ h : Fin m, z h (i₀ h) ^ n₀ (h, i₀ h)) * Φ Q₀ := by
    rw [show Φ (MvPolynomial.hasseDeriv i F) = (Θ G).coeff i by
        change _ = (π_diag (taylor a (MvPolynomial.map C (substForm z i₀ G)))).coeff i
        rw [hπ_coeff, coeff_taylor, hasseDeriv_map, ← hFG, eval_map, aeval_def]; rfl,
      G.as_sum, map_sum, coeff_sum]
    simp_rw [hΘ_mon, coeff_monomial, eq_comm (a := i)]
    rw [← Finset.sum_filter, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have heq (h : Fin m) : n (h, i₀ h) = n₀ (h, i₀ h) := by
      simpa [diag, i] using DFunLike.congr_fun (Finset.mem_filter.mp hn).2 (h, i₀ h)
    simp_rw [heq]
  have hQ₀_ne : Q₀ ≠ 0 := fun h0 ↦ by
    have hcoeff : Q₀.coeff (off n₀) = G.coeff n₀ := by
      dsimp only [Q₀]; rw [coeff_sum, Finset.sum_eq_single n₀]
      · simp
      · intro n hn hne; rw [Finset.mem_filter] at hn
        have hoff_ne : off n ≠ off n₀ := fun heq ↦ hne <|
          (Finsupp.filter_add_filter_not n (fun p ↦ p.2 = i₀ p.1)).symm.trans <|
            (congrArg₂ (· + ·) hn.2 heq).trans
              (Finsupp.filter_add_filter_not n₀ (fun p ↦ p.2 = i₀ p.1))
        simp [coeff_monomial, hoff_ne.symm]
      · exact fun hnot ↦
          absurd (show n₀ ∈ G.support.filter (fun n ↦ diag n = i) from
            Finset.mem_filter.mpr ⟨hn₀_supp, rfl⟩) hnot
    rw [h0] at hcoeff; exact MvPolynomial.mem_support_iff.mp hn₀_supp hcoeff.symm
  obtain ⟨Ψ, hΨ⟩ := exists_leftInv_blockLinearForm_off hi₀ hw_li hwz
  have hΨQ₀ : Ψ (Φ Q₀) = Q₀ := by
    dsimp only [Q₀]; rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [monomial_eq, map_mul, map_mul, algHom_C, AlgHom.commutes, algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod, map_prod]
    congr 1; refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [map_pow, map_pow]; by_cases hp : p.2 = i₀ p.1
    · simp [off, hp]
    · rw [hΨ p.1 p.2 hp]
  rw [hΦF]
  exact mul_ne_zero (C_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun h _ ↦ pow_ne_zero _ (hi₀ h)))
    (fun h0 ↦ hQ₀_ne (by rw [← hΨQ₀, h0, map_zero]))

end FormIndexBridge
/-! ### Part 2: Place Bounds, `ℓ¹`-Norm Bounds, and Degree Selection -/

section LocalBounds

/-- Place-wise power weight supported on infinite places of `F`, assigning `1` to finite places
and `R ^ (w.mult / [F : ℚ])` to each infinite place `w`. -/
public def infPlacePow (F : Type*) [Field F] [NumberField F] (R : ℝ) : Place F → ℝ
  | Sum.inl _ => 1
  | Sum.inr w => R ^ ((w.mult : ℝ) / (Module.finrank ℚ F : ℝ))

/-- If `1 ≤ R`, then `1 ≤ infPlacePow F R u` at every place `u`. -/
public theorem one_le_infPlacePow (F : Type*) [Field F] [NumberField F] {R : ℝ} (hR : 1 ≤ R)
    (u : Place F) : 1 ≤ infPlacePow F R u := by
  cases u with | inl _ => exact le_rfl | inr w => exact Real.one_le_rpow hR (by positivity)

/-- `infPlacePow F R` has finite multiplicative support (contained in the infinite places). -/
public theorem hasFiniteMulSupport_infPlacePow (F : Type*) [Field F] [NumberField F] (R : ℝ) :
    HasFiniteMulSupport (infPlacePow F R) :=
  ((Set.finite_univ (α := InfinitePlace F)).image Sum.inr).subset fun
    | Sum.inl _, hu => absurd rfl hu
    | Sum.inr w, _ => ⟨w, Set.mem_univ w, rfl⟩

/-- For `0 < R`, the global product of `infPlacePow F R` over all places of `F` equals `R`. -/
public theorem finprod_infPlacePow (F : Type*) [Field F] [NumberField F] {R : ℝ} (hR : 0 < R) :
    ∏ᶠ u : Place F, infPlacePow F R u = R := by
  classical
  have hsub : Function.mulSupport (infPlacePow F R) ⊆
      ((Finset.univ.image (Sum.inr : InfinitePlace F → Place F) : Finset (Place F)) :
        Set (Place F)) := fun | Sum.inl _, hu => absurd rfl hu | Sum.inr w, _ => by simp
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub,
    Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
  dsimp only [infPlacePow]
  have hDpos : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  rw [← Real.rpow_sum_of_pos hR, ← Finset.sum_div,
    show (∑ w : InfinitePlace F, (w.mult : ℝ)) = (Module.finrank ℚ F : ℝ) by
      exact_mod_cast InfinitePlace.sum_mult_eq (K := F), div_self hDpos.ne', Real.rpow_one]

private lemma finset_prod_rpow {α : Type*} (s : Finset α) (f : α → ℝ) (hf : ∀ a ∈ s, 0 ≤ f a)
    (r : ℝ) : (∏ a ∈ s, f a) ^ r = ∏ a ∈ s, (f a) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has, Real.mul_rpow
      (hf a (Finset.mem_insert_self _ _))
      (Finset.prod_nonneg fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

private lemma normAbs_inl_intCast_le_one {F : Type*} [Field F] [NumberField F]
    (p : HeightOneSpectrum (𝓞 F)) (m : ℤ) : normAbs (Sum.inl p) (m : F) ≤ 1 := by
  let abv : AbsoluteValue F ℝ := HeightOneSpectrum.adicAbv F p
  have hna : IsNonarchimedean abv := fun a b ↦ by
    simpa only [abv, ← FinitePlace.norm_embedding, ← FinitePlace.mk_apply] using
      (FinitePlace.mk p).add_le a b
  have hnat (n : ℕ) : abv (n : F) ≤ 1 := by
    induction n with
    | zero => simp [abv]
    | succ n ih => rw [Nat.cast_succ]; exact (hna _ _).trans (max_le ih (by simp [abv]))
  have hint : abv (m : F) ≤ 1 := by
    rcases Int.natAbs_eq m with h | h
    · rw [h, Int.cast_natCast]; exact hnat m.natAbs
    · rw [h, Int.cast_neg, Int.cast_natCast, abv.map_neg]; exact hnat m.natAbs
  rw [normAbs_inl]; exact Real.rpow_le_one (apply_nonneg abv _) hint (by positivity)

/-- Local place bound for evaluating a multivariate integer polynomial `R` at `y : σ → E`,
bounded by `infPlacePow E L1 u * M` whenever `∑ s, |R.coeff s| ≤ L1` and each monomial has local
value at most `M`. -/
public theorem normAbs_eval_map_int_le {E σ : Type*} [Field E] [NumberField E] [Fintype σ]
    (R : MvPolynomial σ ℤ) (y : σ → E) (u : Place E) {L1 M : ℝ} (hL1 : 0 ≤ L1) (hM : 0 ≤ M)
    (hl1 : ∑ s ∈ R.support, |(R.coeff s : ℝ)| ≤ L1)
    (hmon : ∀ s ∈ R.support, ∏ p : σ, normAbs u (y p) ^ s p ≤ M) :
    normAbs u (eval y (MvPolynomial.map (Int.castRingHom E) R)) ≤ infPlacePow E L1 u * M := by
  classical
  rw [show eval y (MvPolynomial.map (Int.castRingHom E) R) =
      ∑ s ∈ R.support, (R.coeff s : E) * ∏ p : σ, y p ^ s p by
    conv_lhs => rw [R.as_sum]
    rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_monomial, eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]; rfl]
  cases u with
  | inl p =>
    dsimp only [infPlacePow]; rw [one_mul]
    let abv : AbsoluteValue E ℝ := HeightOneSpectrum.adicAbv E p
    have hna : IsNonarchimedean abv := fun a b ↦ by
      simpa only [abv, ← FinitePlace.norm_embedding, ← FinitePlace.mk_apply] using
        (FinitePlace.mk p).add_le a b
    have hsum_abv : ∀ S : Finset (σ →₀ ℕ), S ⊆ R.support →
        abv (∑ s ∈ S, (R.coeff s : E) * ∏ q : σ, y q ^ s q) ≤ M ^ Module.finrank ℚ E := by
      intro S; induction S using Finset.induction_on with
      | empty => intro _; rw [Finset.sum_empty, map_zero]; exact pow_nonneg hM _
      | @insert a S haS ih =>
        intro hsub; rw [Finset.sum_insert haS]
        refine (hna _ _).trans (max_le ?_ (ih ((Finset.subset_insert _ _).trans hsub)))
        have hterm : normAbs (Sum.inl p) ((R.coeff a : E) * ∏ q : σ, y q ^ a q) ≤ M := by
          rw [map_mul, map_prod]; simp_rw [map_pow]
          exact (mul_le_mul_of_nonneg_right (normAbs_inl_intCast_le_one p (R.coeff a))
            (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (normAbs_nonneg _ _) _)).trans
            (by rw [one_mul]; exact hmon a (hsub (Finset.mem_insert_self _ _)))
        simpa only [abv, normAbs_pow_finrank, normalizedAbsValue_inl] using
          pow_le_pow_left₀ (normAbs_nonneg _ _) hterm (Module.finrank ℚ E)
    rw [normAbs_inl]
    have h1 := Real.rpow_le_rpow (apply_nonneg abv _) (hsum_abv R.support Subset.rfl)
      (show (0 : ℝ) ≤ 1 / (Module.finrank ℚ E : ℝ) by positivity)
    rw [one_div, Real.pow_rpow_inv_natCast hM Module.finrank_pos.ne'] at h1
    simpa only [abv, one_div] using h1
  | inr w =>
    dsimp only [infPlacePow]; set α : ℝ := (w.mult : ℝ) / (Module.finrank ℚ E : ℝ)
    have hα : 0 < α := div_pos (Nat.cast_pos.mpr w.mult_pos) (Nat.cast_pos.mpr Module.finrank_pos)
    have hw_mon (s : σ →₀ ℕ) (hs : s ∈ R.support) : ∏ q : σ, w (y q) ^ s q ≤ M ^ α⁻¹ := by
      have hpow : (∏ q : σ, w (y q) ^ s q) ^ α ≤ M := by
        rw [finset_prod_rpow _ _ (fun q _ ↦ pow_nonneg (apply_nonneg w _) _)]
        simp_rw [show ∀ q : σ, (w (y q) ^ s q) ^ α = normAbs (Sum.inr w) (y q) ^ s q from fun q ↦ by
          rw [normAbs_inr, ← Real.rpow_natCast, ← Real.rpow_mul (apply_nonneg w _),
            mul_comm, Real.rpow_mul (apply_nonneg w _), Real.rpow_natCast]]
        exact hmon s hs
      have hnn : 0 ≤ ∏ q : σ, w (y q) ^ s q :=
        Finset.prod_nonneg fun q _ ↦ pow_nonneg (apply_nonneg w _) (s q)
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hpow (inv_nonneg.mpr hα.le)
      rwa [← Real.rpow_mul hnn, mul_inv_cancel₀ hα.ne', Real.rpow_one] at h1
    have hw_sum : w (∑ s ∈ R.support, (R.coeff s : E) * ∏ q : σ, y q ^ s q) ≤ L1 * M ^ α⁻¹ :=
      calc w (∑ s ∈ R.support, (R.coeff s : E) * ∏ q : σ, y q ^ s q)
          ≤ ∑ s ∈ R.support, w ((R.coeff s : E) * ∏ q : σ, y q ^ s q) := w.val.sum_le _ _
        _ = ∑ s ∈ R.support, |(R.coeff s : ℝ)| * ∏ q : σ, w (y q) ^ s q :=
            Finset.sum_congr rfl fun s _ ↦ by
              rw [map_mul, map_prod]; simp_rw [map_pow]; congr 1
              rw [← InfinitePlace.norm_embedding_eq, map_intCast,
                show ((R.coeff s : ℤ) : ℂ) = ((R.coeff s : ℝ) : ℂ) by norm_cast,
                Complex.norm_real, Real.norm_eq_abs]
        _ ≤ L1 * M ^ α⁻¹ := (Finset.sum_le_sum fun s hs ↦
            mul_le_mul_of_nonneg_left (hw_mon s hs) (abs_nonneg _)).trans <| by
              rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hl1 (Real.rpow_nonneg hM _)
    rw [normAbs_inr]
    exact (Real.rpow_le_rpow (apply_nonneg w _) hw_sum hα.le).trans_eq <| by
      rw [Real.mul_rpow hL1 (Real.rpow_nonneg hM _), ← Real.rpow_mul hM,
        inv_mul_cancel₀ hα.ne', Real.rpow_one]

/-- The `ℓ¹`-norm of the coefficients of a multivariate integer polynomial `F`. -/
public def intL1 {σ : Type*} (F : MvPolynomial σ ℤ) : ℝ :=
  ∑ s ∈ F.support, |(F.coeff s : ℝ)|

/-- Nonnegativity of `intL1`. -/
public theorem intL1_nonneg {σ : Type*} (F : MvPolynomial σ ℤ) : 0 ≤ intL1 F :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- `intL1` of a single monomial equals the absolute value of its coefficient. -/
public theorem intL1_monomial {σ : Type*} (u : σ →₀ ℕ) (r : ℤ) :
    intL1 (monomial u r) = |(r : ℝ)| := by
  classical
  by_cases hr : r = 0 <;> simp [hr, intL1, support_monomial, coeff_monomial]

/-- Triangle inequality for `intL1` under addition. -/
public theorem intL1_add_le {σ : Type*} (F G : MvPolynomial σ ℤ) :
    intL1 (F + G) ≤ intL1 F + intL1 G := by
  classical
  have hsub (P : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)} (hs : P.support ⊆ s) :
      intL1 P = ∑ u ∈ s, |(P.coeff u : ℝ)| := Finset.sum_subset hs fun u _ hu ↦ by
    rw [MvPolynomial.notMem_support_iff.mp hu, Int.cast_zero, abs_zero]
  rw [hsub (F + G) MvPolynomial.support_add, hsub F Finset.subset_union_left,
    hsub G Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun u _ ↦ by
    rw [AddMonoidAlgebra.coeff_add, add_apply, Int.cast_add]; exact abs_add_le _ _

/-- Triangle inequality for `intL1` over finite sums. -/
public theorem intL1_sum_le {α σ : Type*} (s : Finset α) (f : α → MvPolynomial σ ℤ) :
    intL1 (∑ a ∈ s, f a) ≤ ∑ a ∈ s, intL1 (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intL1]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact (intL1_add_le _ _).trans (by gcongr)

/-- Submultiplicativity of `intL1` under polynomial multiplication. -/
public theorem intL1_mul_le {σ : Type*} (F G : MvPolynomial σ ℤ) :
    intL1 (F * G) ≤ intL1 F * intL1 G := by
  rw [show F * G = ∑ a ∈ F.support, ∑ b ∈ G.support, monomial (a + b) (F.coeff a * G.coeff b) by
    conv_lhs => rw [F.as_sum, G.as_sum]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ monomial_mul_monomial]
  exact ((intL1_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ intL1_sum_le _ _)).trans_eq <| by
    simp_rw [intL1_monomial, Int.cast_mul, abs_mul]; rw [intL1, intL1, Finset.sum_mul_sum]

/-- Submultiplicativity of `intL1` under powers. -/
public theorem intL1_pow_le {σ : Type*} (F : MvPolynomial σ ℤ) (k : ℕ) :
    intL1 (F ^ k) ≤ intL1 F ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, show (1 : MvPolynomial σ ℤ) = monomial 0 1 from rfl,
      intL1_monomial]; simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (intL1_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (intL1_nonneg F))

/-- Submultiplicativity of `intL1` over finite products. -/
public theorem intL1_prod_le {α σ : Type*} (s : Finset α) (f : α → MvPolynomial σ ℤ) :
    intL1 (∏ a ∈ s, f a) ≤ ∏ a ∈ s, intL1 (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty,
      show (1 : MvPolynomial σ ℤ) = monomial 0 1 from rfl, intL1_monomial]; simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (intL1_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (intL1_nonneg _))

private lemma intL1_blockSubst_hasseDeriv_le {m N H₀ : ℕ} (hN : 2 ≤ N) (hH₀ : 1 ≤ H₀)
    {d : Fin m → ℕ} (hd : ∀ h, 0 < d h) {P : MvPolynomial (Fin m × Fin N) ℤ}
    (hPhom : ∀ s ∈ P.support, ∀ h : Fin m, ∑ k : Fin N, s (h, k) = d h)
    (hPbd : ∀ s, |(P.coeff s : ℝ)| ≤ ((2 : ℝ) ^ N * (N : ℝ) * (H₀ : ℝ)) ^ (∑ h : Fin m, d h))
    (j : Fin m × Fin N →₀ ℕ) {B : Matrix (Fin N) (Fin N) ℤ}
    (hB : ∀ r c, |(B r c : ℝ)| ≤ (H₀ : ℝ)) :
    intL1 (blockSubst B (MvPolynomial.hasseDeriv j P)) ≤
      (2 * (8 : ℝ) ^ N * (N : ℝ) ^ 2 * (H₀ : ℝ) ^ 2) ^ (∑ h : Fin m, d h) := by
  classical
  let Dsum := ∑ h : Fin m, d h; let Q := MvPolynomial.hasseDeriv j P
  have hNH_ge1 : (1 : ℝ) ≤ (N : ℝ) * (H₀ : ℝ) :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ N by omega)) (by exact_mod_cast hH₀)
  have hQ_supp (t : Fin m × Fin N →₀ ℕ) (ht : t ∈ Q.support) : t + j ∈ P.support := by
    rw [MvPolynomial.mem_support_iff, hasseDeriv_coeff] at ht
    exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul ht)
  have hQ_card : (Q.support.card : ℝ) ≤ ((2 : ℝ) ^ N) ^ Dsum :=
    (Nat.cast_le.mpr <| (Finset.card_image_of_injective _ (add_left_injective j)).symm.trans_le <|
      Finset.card_le_card fun s hs ↦ by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
        exact mem_multiMons.mpr (hPhom _ (hQ_supp t ht))).trans <| by
      exact_mod_cast (show (multiMons (Fin N) d).card ≤ (2 ^ N) ^ Dsum by
        rw [card_multiMons, ← Finset.prod_pow_eq_pow_sum]; refine Finset.prod_le_prod fun h _ ↦ ?_
        simp only [Fintype.card_fin]
        calc (N + d h - 1).choose (d h) ≤ 2 ^ (N + d h - 1) := Nat.choose_le_two_pow _ _
          _ ≤ 2 ^ (N * d h) := Nat.pow_le_pow_right (by norm_num) (by
              have h1 := Nat.add_le_add_left (Nat.le_mul_of_pos_left (d h - 1) (by omega : 0 < N)) N
              have h2 : N + N * (d h - 1) = N * d h := by
                rw [add_comm, ← Nat.mul_add_one, Nat.sub_add_cancel (hd h)]
              have := hd h; omega)
          _ = (2 ^ N) ^ d h := by rw [pow_mul])
  have hQ_coeff (t : Fin m × Fin N →₀ ℕ) (ht : t ∈ Q.support) :
      |(Q.coeff t : ℝ)| ≤ (2 * (2 : ℝ) ^ N * (N : ℝ) * (H₀ : ℝ)) ^ Dsum := by
    have hbin : ((j.prod fun q k ↦ (t q + k).choose k : ℕ) : ℝ) ≤ (2 : ℝ) ^ Dsum := by
      exact_mod_cast (by
        rw [show (j.prod fun q k ↦ (t q + k).choose k) = j.prod fun q k ↦ ((t + j) q).choose k from
          Finsupp.prod_congr fun q _ ↦ by rw [add_apply],
          ← show (t + j).degree = Dsum by
            rw [Finsupp.degree_eq_sum, Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun h _ ↦ hPhom _ (hQ_supp t ht) h]
        exact Finsupp.prod_choose_le_two_pow_degree j (t + j))
    rw [show Q.coeff t = _ from hasseDeriv_coeff j t P, Int.cast_mul, Int.cast_natCast,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul hbin (hPbd (t + j)) (abs_nonneg _) (by positivity)).trans_eq
      (by rw [← mul_pow]; ring)
  have hX (p : Fin m × Fin N) : intL1 (blockSubst B (X p)) ≤ (N : ℝ) * (H₀ : ℝ) := by
    rcases p with ⟨h, r⟩; rw [blockSubst_X]
    exact ((intL1_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ by
      rw [X, C_mul_monomial, mul_one, intL1_monomial])).trans
      ((Finset.sum_le_sum fun k _ ↦ hB r k).trans_eq (by simp))
  have hmon_bd (t : Fin m × Fin N →₀ ℕ) (ht : t ∈ Q.support) :
      intL1 (blockSubst B (monomial t (Q.coeff t))) ≤
        |(Q.coeff t : ℝ)| * ((N : ℝ) * (H₀ : ℝ)) ^ Dsum := by
    have hdeg_le : ∑ p : Fin m × Fin N, t p ≤ Dsum := by
      rw [← show ∑ p : Fin m × Fin N, (t + j) p = Dsum by
        rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun h _ ↦ hPhom _ (hQ_supp t ht) h]
      exact Finset.sum_le_sum fun p _ ↦ Nat.le_add_right _ _
    rw [show blockSubst B (monomial t (Q.coeff t)) =
        C (Q.coeff t) * ∏ p : Fin m × Fin N, (blockSubst B (X p)) ^ t p by
      rw [monomial_eq, map_mul, algHom_C, algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod]
      congr 1; exact Finset.prod_congr rfl fun p _ ↦ map_pow _ _ _]
    calc intL1 (C (Q.coeff t) * ∏ p, (blockSubst B (X p)) ^ t p)
        ≤ |(Q.coeff t : ℝ)| * ∏ p, intL1 ((blockSubst B (X p)) ^ t p) :=
          (intL1_mul_le _ _).trans (by
            rw [show intL1 (C (Q.coeff t) : MvPolynomial (Fin m × Fin N) ℤ) = |(Q.coeff t : ℝ)| by
              rw [← monomial_zero', intL1_monomial]]
            exact mul_le_mul_of_nonneg_left (intL1_prod_le _ _) (abs_nonneg _))
      _ ≤ |(Q.coeff t : ℝ)| * ∏ p, ((N : ℝ) * (H₀ : ℝ)) ^ t p :=
          mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun p _ ↦ intL1_nonneg _) fun p _ ↦
            (intL1_pow_le _ _).trans (pow_le_pow_left₀ (intL1_nonneg _) (hX p) _)) (abs_nonneg _)
      _ ≤ |(Q.coeff t : ℝ)| * ((N : ℝ) * (H₀ : ℝ)) ^ Dsum := by
          rw [Finset.prod_pow_eq_pow_sum]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hNH_ge1 hdeg_le) (abs_nonneg _)
  calc intL1 (blockSubst B Q)
      ≤ ∑ t ∈ Q.support, intL1 (blockSubst B (monomial t (Q.coeff t))) := by
        conv_lhs => rw [Q.as_sum, map_sum]
        exact intL1_sum_le _ _
    _ ≤ ((2 : ℝ) ^ N) ^ Dsum * ((2 * (2 : ℝ) ^ N * (N : ℝ) * (H₀ : ℝ)) ^ Dsum *
          ((N : ℝ) * (H₀ : ℝ)) ^ Dsum) :=
        ((Finset.sum_le_sum fun t ht ↦ (hmon_bd t ht).trans
          (mul_le_mul_of_nonneg_right (hQ_coeff t ht) (by positivity))).trans_eq (by simp)).trans
          (mul_le_mul_of_nonneg_right hQ_card (by positivity))
    _ = (2 * (4 : ℝ) ^ N * (N : ℝ) ^ 2 * (H₀ : ℝ) ^ 2) ^ Dsum := by
        rw [← mul_pow, ← mul_pow]; congr 1
        rw [show (4 : ℝ) ^ N = (2 : ℝ) ^ N * (2 : ℝ) ^ N by rw [← mul_pow]; norm_num]; ring
    _ ≤ (2 * (8 : ℝ) ^ N * (N : ℝ) ^ 2 * (H₀ : ℝ) ^ 2) ^ Dsum :=
        pow_le_pow_left₀ (by positivity) (by
          have h48 : (4 : ℝ) ^ N ≤ (8 : ℝ) ^ N := pow_le_pow_left₀ (by norm_num) (by norm_num) N
          nlinarith [show 0 ≤ 2 * ((N : ℝ) ^ 2 * (H₀ : ℝ) ^ 2) by positivity]) Dsum

private lemma finprod_exp_eq_exp_finsum {α : Type*} {f : α → ℝ} (hf : HasFiniteSupport f) :
    HasFiniteMulSupport (fun a ↦ Real.exp (f a)) ∧
      ∏ᶠ a : α, Real.exp (f a) = Real.exp (∑ᶠ a : α, f a) := by
  classical
  have hsupp : Function.mulSupport (fun a ↦ Real.exp (f a)) = Function.support f := by
    ext a; simp [Function.mem_mulSupport, Function.mem_support]
  refine ⟨by rw [HasFiniteMulSupport, hsupp]; exact hf, ?_⟩
  rw [finprod_eq_prod_of_mulSupport_subset _ (fun a ha ↦ hf.mem_toFinset.mpr (hsupp ▸ ha)),
    finsum_eq_sum_of_support_subset _ (fun a ha ↦ hf.mem_toFinset.mpr ha), Real.exp_sum]

private lemma det_submatrix_perm_isUnit {N : ℕ} (G : Matrix (Fin N) (Fin N) ℤ)
    (hG : IsUnit G.det) (π : Equiv.Perm (Fin N)) : IsUnit (G.submatrix π id).det := by
  rw [Matrix.det_permute]; exact ((Equiv.Perm.sign π).isUnit.map (Int.castRingHom ℤ)).mul hG

private lemma inv_submatrix_perm {N : ℕ} (G : Matrix (Fin N) (Fin N) ℤ)
    (hG : IsUnit G.det) (π : Equiv.Perm (Fin N)) : (G.submatrix π id)⁻¹ = G⁻¹.submatrix id π := by
  have hmul : G⁻¹.submatrix id π * G.submatrix π id = 1 := by
    ext r l; simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    rw [Equiv.sum_comp π (fun k ↦ G⁻¹ r k * G k l)]
    exact congrFun (congrFun (Matrix.nonsing_inv_mul G hG) r) l
  calc (G.submatrix π id)⁻¹ = (G⁻¹.submatrix id π * G.submatrix π id) * (G.submatrix π id)⁻¹ := by
        rw [hmul, Matrix.one_mul]
    _ = G⁻¹.submatrix id π := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (det_submatrix_perm_isUnit G hG π),
          Matrix.mul_one]

/-- Given a lacunary positive sequence `q : Fin m → ℝ` satisfying `(2 / σ) * q h ≤ q (h + 1)`,
selects a positive scale `D` and positive integer degrees `d : Fin m → ℕ` such that
`(1 - η_d) * D ≤ d h * q h ≤ D`, `d (h + 1) ≤ σ * d h`, and `∑ h, d h ≤ 2 * d 0`. -/
public theorem exists_balanced_degrees {m : ℕ} (hm : 0 < m) {σ η_d : ℝ}
    (hσ : 0 < σ) (hσ_half : σ ≤ 1 / 2) (hηd : 0 < η_d) (hηd_half : η_d < 1 / 2)
    {q : Fin m → ℝ} (hq_pos : ∀ h, 0 < q h)
    (hqlac : ∀ h : Fin (m - 1), (2 / σ) * q ⟨h.val, Nat.lt_of_lt_of_le h.isLt (Nat.sub_le m 1)⟩ ≤
      q ⟨h.val + 1, Nat.add_lt_of_lt_sub h.isLt⟩) :
    ∃ (D : ℝ) (d : Fin m → ℕ), 0 < D ∧ (∀ h, 0 < d h) ∧
      (∀ h, (1 - η_d) * D ≤ (d h : ℝ) * q h) ∧ (∀ h, (d h : ℝ) * q h ≤ D) ∧
      (∀ h : Fin (m - 1), (d ⟨h.val + 1, Nat.add_lt_of_lt_sub h.isLt⟩ : ℝ) ≤
        σ * (d ⟨h.val, Nat.lt_of_lt_of_le h.isLt (Nat.sub_le m 1)⟩ : ℝ)) ∧
      ∑ h : Fin m, (d h : ℝ) ≤ 2 * (d ⟨0, hm⟩ : ℝ) := by
  let D : ℝ := ((∑ h : Fin m, q h) + 1) / η_d
  have hD_pos : 0 < D := div_pos (by
    have : 0 ≤ ∑ h : Fin m, q h := Finset.sum_nonneg fun h _ ↦ (hq_pos h).le; linarith) hηd
  have hq_le_ηdD (h : Fin m) : q h ≤ η_d * D := by
    have hle := Finset.single_le_sum (f := q) (fun r _ ↦ (hq_pos r).le) (mem_univ h)
    rw [show η_d * D = (∑ r : Fin m, q r) + 1 by dsimp only [D]; field_simp [hηd.ne']]; linarith
  let d (h : Fin m) : ℕ := ⌊D / q h⌋₊
  have hd_le (h : Fin m) : (d h : ℝ) * q h ≤ D :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hD_pos.le (hq_pos h).le))
      (hq_pos h).le).trans_eq (div_mul_cancel₀ D (hq_pos h).ne')
  have hd_ge (h : Fin m) : (1 - η_d) * D ≤ (d h : ℝ) * q h := by
    have hmul := mul_lt_mul_of_pos_right (Nat.sub_one_lt_floor (D / q h)) (hq_pos h)
    rw [sub_mul, div_mul_cancel₀ D (hq_pos h).ne', one_mul] at hmul; linarith [hq_le_ηdD h]
  have hd_pos (h : Fin m) : 0 < d h := Nat.cast_pos.mp (pos_of_mul_pos_left
    (lt_of_lt_of_le (mul_pos (by linarith) hD_pos) (hd_ge h)) (hq_pos h).le)
  have hd_dec (h : Fin (m - 1)) : (d ⟨h.val + 1, Nat.add_lt_of_lt_sub h.isLt⟩ : ℝ) ≤
      σ * (d ⟨h.val, Nat.lt_of_lt_of_le h.isLt (Nat.sub_le m 1)⟩ : ℝ) := by
    let h0 : Fin m := ⟨h.val, Nat.lt_of_lt_of_le h.isLt (Nat.sub_le m 1)⟩
    let h1 : Fin m := ⟨h.val + 1, Nat.add_lt_of_lt_sub h.isLt⟩
    have h0_ge : (1 / 2) * (D / q h0) ≤ (d h0 : ℝ) := by
      rw [show (1 / 2 : ℝ) * (D / q h0) = ((1 / 2) * D) / q h0 by ring, div_le_iff₀ (hq_pos h0)]
      nlinarith [hd_ge h0]
    have hD_div : D / q h1 ≤ (σ / 2) * (D / q h0) := by
      rw [div_le_iff₀ (hq_pos h1), show (σ / 2) * (D / q h0) * q h1 = D * (q h1 / ((2 / σ) * q h0))
        by field_simp [hσ.ne', (hq_pos h0).ne']]
      exact le_mul_of_one_le_right hD_pos.le
        ((one_le_div (mul_pos (div_pos zero_lt_two hσ) (hq_pos h0))).mpr (hqlac h))
    exact ((((le_div_iff₀ (hq_pos h1)).mpr (hd_le h1)).trans hD_div).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left h0_ge hσ.le)
  have hsum : ∑ h : Fin m, (d h : ℝ) ≤ 2 * (d ⟨0, hm⟩ : ℝ) := by
    have hpow : ∀ k : ℕ, (hk : k < m) → (d ⟨k, hk⟩ : ℝ) ≤ (1 / 2 : ℝ) ^ k * (d ⟨0, hm⟩ : ℝ) := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        exact (((hd_dec ⟨k, Nat.lt_sub_of_add_lt hk⟩).trans
          (mul_le_mul_of_nonneg_right hσ_half (Nat.cast_nonneg _))).trans
          (mul_le_mul_of_nonneg_left (ih (Nat.lt_of_succ_lt hk)) (by norm_num))).trans_eq
          (by rw [pow_succ']; ring)
    have hgeom : ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) m,
        show ((1 / 2 : ℝ) ^ m - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ m by ring]
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]
    exact (Finset.sum_le_sum fun h _ ↦ hpow h.val h.isLt).trans <| by
      rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range]
      exact mul_le_mul_of_nonneg_right hgeom (Nat.cast_nonneg _)
  exact ⟨D, d, hD_pos, hd_pos, hd_ge, hd_le, hd_dec, hsum⟩

end LocalBounds

/-! ### Part 3: Local Place Bound, Product Formula, and Main Contradiction Theorems -/

section MainContradiction

private def localPlaceBound {K E : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] (w₀ : InfinitePlace K)
    {m N H₀ : ℕ} (B_box ε_gap δ_cube errCoef D : ℝ)
    (c : Place K → Fin N → ℝ) (d : Fin m → ℕ) (π₀ : Equiv.Perm (Fin N))
    (T_place : Place E → ℝ) (A : Fin m → Place E → ℝ) (u : Place E) : ℝ :=
  infPlacePow E ((2 * (8 : ℝ) ^ N * (N : ℝ) ^ 2 * (H₀ : ℝ) ^ 2) ^ (∑ h : Fin m, d h)) u *
  (T_place u) ^ (∑ h : Fin m, d h) * (∏ h : Fin m, (A h u) ^ d h) *
  Real.exp (D * ((m : ℝ) / (N : ℝ)) * (∑ k : Fin N, pullbackWeights K E c u (π₀ k)) +
    errCoef * D * (m : ℝ) * (∑ k : Fin N, |pullbackWeights K E c u (π₀ k)|)) *
  Real.exp (Set.indicator {v : Place E | placeComap K E v = Sum.inr w₀}
    (fun v ↦ ((placeLocalDeg K E v : ℝ) / (Module.finrank K E : ℝ)) *
      ((-(ε_gap / (N : ℝ)) + δ_cube + errCoef * ((N : ℝ) * B_box)) * D * (m : ℝ))) u)

private lemma local_eval_bound_aux {K E : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] (w₀ : InfinitePlace K)
    {m N H₀ : ℕ} (hN : 2 ≤ N) (hH₀ : 1 ≤ H₀)
    {B_box ε_gap δ_cube η η_d ε₀ D : ℝ} (hB_nn : 0 ≤ B_box) (hδ_nn : 0 ≤ δ_cube) (hD_pos : 0 < D)
    {L : Place K → Fin N → Fin N → K} {c : Place K → Fin N → ℝ} {a_cube : Fin (N - 1) → ℝ}
    (ha_box : ∀ k, |a_cube k| ≤ B_box)
    (ha_sum : ∑ k : Fin N, a_cube ⟨min k.val (N - 2), by omega⟩ ≤ -ε_gap)
    {Q : Fin m → ℝ} (hQ_pos : ∀ h, 0 < Q h) (hq_pos : ∀ h, 0 < Real.log (Q h))
    {d : Fin m → ℕ} (hd_pos : ∀ h, 0 < d h)
    (hd_ge : ∀ h, (1 - η_d) * D ≤ (d h : ℝ) * Real.log (Q h))
    (hd_le : ∀ h, (d h : ℝ) * Real.log (Q h) ≤ D)
    {μ : Fin m → Fin (N - 1) → ℝ} (hμ_pos : ∀ h a, 0 < μ h a)
    (hμ_cube : ∀ h a, |Real.log (μ h a) / Real.log (Q h) - a_cube a| ≤ δ_cube)
    {P : MvPolynomial (Fin m × Fin N) ℤ}
    (hP_hom : ∀ s ∈ P.support, ∀ h : Fin m, ∑ k : Fin N, s (h, k) = d h)
    (hP_bd : ∀ s, |(P.coeff s : ℝ)| ≤ ((2 : ℝ) ^ N * (N : ℝ) * (H₀ : ℝ)) ^ (∑ h : Fin m, d h))
    {j : Fin m × Fin N →₀ ℕ}
    (hj_lt : ∑ h : Fin m, (∑ l : Fin N, (j (h, l) : ℝ)) / (d h : ℝ) ≤ 2 * (m : ℝ) * ε₀)
    {x : Fin m → Fin N → E} {π₀ : Equiv.Perm (Fin N)}
    {T_place : Place E → ℝ} {A : Fin m → Place E → ℝ} (u : Place E)
    (hT1 : 1 ≤ T_place u) (hA1 : ∀ h, 1 ≤ A h u) {G : Matrix (Fin N) (Fin N) ℤ}
    (hG_det : IsUnit G.det) (hG_inv : ∀ r k, |(G⁻¹ r k : ℝ)| ≤ (H₀ : ℝ))
    (hL_eq : Matrix.of (L (placeComap K E u)) = G.map (Int.castRingHom K))
    (hP_conc : ∀ s ∈ (blockSubst (G⁻¹.submatrix id π₀) P).support, ∀ k : Fin N,
      |(∑ h : Fin m, (s (h, k) : ℝ) / (d h : ℝ)) - (m : ℝ) / (N : ℝ)| ≤ (m : ℝ) * η)
    (hx_away : placeComap K E u ≠ Sum.inr w₀ → ∀ h k, normAbs u (pullbackForms K E L u (π₀ k) ⬝ᵥ
      x h) * (Q h) ^ (-pullbackWeights K E c u (π₀ k)) ≤ T_place u * A h u)
    (hx_above : placeComap K E u = Sum.inr w₀ → ∀ h k, normAbs u (pullbackForms K E L u (π₀ k) ⬝ᵥ
      x h) * (Q h) ^ (-pullbackWeights K E c u (π₀ k)) ≤ T_place u * A h u *
      (μ h ⟨min k.val (N -
          2), by omega⟩) ^ ((placeLocalDeg K E u : ℝ) / (Module.finrank K E : ℝ))) :
    normAbs u (eval (fun p : Fin m × Fin N ↦ x p.1 p.2)
        (MvPolynomial.hasseDeriv j (MvPolynomial.map (Int.castRingHom E) P))) ≤
      localPlaceBound w₀ (H₀ := H₀) B_box ε_gap δ_cube (η_d + 2 * ε₀ + η) D c d π₀ T_place A u := by
  classical
  let Dsum := ∑ h : Fin m, d h; let errCoef := η_d + 2 * ε₀ + η; let q h := Real.log (Q h)
  let Au := G.submatrix π₀ id; have hAu_det := det_submatrix_perm_isUnit G hG_det π₀
  have hBu_eq : Au⁻¹ = G⁻¹.submatrix id π₀ := inv_submatrix_perm G hG_det π₀
  let Ru := blockSubst Au⁻¹ (MvPolynomial.hasseDeriv j P)
  let yu (p : Fin m × Fin N) : E := pullbackForms K E L u (π₀ p.2) ⬝ᵥ x p.1
  have hval_Ru : eval yu (MvPolynomial.map (Int.castRingHom E) Ru) =
      eval (fun p : Fin m × Fin N ↦ x p.1 p.2)
        (MvPolynomial.hasseDeriv j (MvPolynomial.map (Int.castRingHom E) P)) := by
    rw [show eval yu (MvPolynomial.map (Int.castRingHom E) Ru) = aeval yu Ru by
        rw [eval_map, aeval_def]; congr 1,
      show Ru = blockSubst Au⁻¹ (MvPolynomial.hasseDeriv j P) from rfl,
      aeval_blockSubst]
    have harg : (fun p : Fin m × Fin N ↦ ∑ k : Fin N, algebraMap ℤ E (Au⁻¹ p.2 k) * yu (p.1, k)) =
        fun p : Fin m × Fin N ↦ x p.1 p.2 := funext fun ⟨h, r⟩ ↦ by
      have hy_exp (k : Fin N) : yu (h, k) = ∑ l : Fin N, (Au k l : E) * x h l :=
        Finset.sum_congr rfl fun l _ ↦ congrArg (· * x h l) <| by
          rw [pullbackForms_def]
          have hLkl : L (placeComap K E u) (π₀ k) l = ((G (π₀ k) l : ℤ) : K) := by
            simpa [Matrix.of_apply, Matrix.map_apply] using congrFun (congrFun hL_eq (π₀ k)) l
          rw [hLkl, map_intCast]; rfl
      simp_rw [hy_exp, eq_intCast, Finset.mul_sum]; rw [Finset.sum_comm]
      simp_rw [show ∀ l : Fin N, (∑ k : Fin N, (Au⁻¹ r k : E) * ((Au k l : E) * x h l)) =
          (((Au⁻¹ * Au) r l : ℤ) : E) * x h l from fun l ↦ by
        rw [Matrix.mul_apply, Int.cast_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [Int.cast_mul, mul_assoc],
        Matrix.nonsing_inv_mul Au hAu_det]
      rw [Finset.sum_eq_single r (fun l _ hlr ↦ by simp [hlr.symm]) (by simp)]; simp
    rw [harg, aeval_def, ← eval_map,
      show algebraMap ℤ E = Int.castRingHom E from RingHom.ext_int _ _, ← hasseDeriv_map]
  have hRu_l1 : intL1 Ru ≤ (2 * (8 : ℝ) ^ N * (N : ℝ) ^ 2 * (H₀ : ℝ) ^ 2) ^ Dsum :=
    intL1_blockSubst_hasseDeriv_le hN hH₀ hd_pos hP_hom hP_bd j
      (fun r k ↦ by rw [hBu_eq]; exact hG_inv r (π₀ k))
  let μ_fac (h : Fin m) (k : Fin N) : ℝ :=
    if placeComap K E u = Sum.inr w₀ then
      (μ h ⟨min k.val (N - 2), by omega⟩) ^ ((placeLocalDeg K E u : ℝ) / (Module.finrank K E : ℝ))
    else 1
  have hfac (h : Fin m) (k : Fin N) : normAbs u (yu (h, k)) ≤
      (T_place u * A h u) * (Q h) ^ pullbackWeights K E c u (π₀ k) * μ_fac h k := by
    have hcore : normAbs u (yu (h, k)) * (Q h) ^ (-pullbackWeights K E c u (π₀ k)) ≤
        T_place u * A h u * μ_fac h k := by
      dsimp only [μ_fac]; split_ifs with hu
      · exact hx_above hu h k
      · rw [mul_one]; exact hx_away hu h k
    calc normAbs u (yu (h, k))
        = normAbs u (yu (h, k)) * (Q h) ^ (-pullbackWeights K E c u (π₀ k)) *
            (Q h) ^ pullbackWeights K E c u (π₀ k) := by
          rw [mul_assoc, ← Real.rpow_add (hQ_pos h), neg_add_cancel, Real.rpow_zero, mul_one]
      _ ≤ (T_place u * A h u) * (Q h) ^ pullbackWeights K E c u (π₀ k) * μ_fac h k :=
          (mul_le_mul_of_nonneg_right hcore
            (Real.rpow_pos_of_pos (hQ_pos h) _).le).trans_eq (by ring)
  let Fc_u : ℝ := Real.exp (D * ((m : ℝ) / (N : ℝ)) *
    (∑ k : Fin N, pullbackWeights K E c u (π₀ k)) +
    errCoef * D * (m : ℝ) * (∑ k : Fin N, |pullbackWeights K E c u (π₀ k)|))
  let Fw0_u : ℝ := Real.exp (Set.indicator {v : Place E | placeComap K E v = Sum.inr w₀}
    (fun v ↦ ((placeLocalDeg K E v : ℝ) / (Module.finrank K E : ℝ)) *
      ((-(ε_gap / (N : ℝ)) + δ_cube + errCoef * ((N : ℝ) * B_box)) * D * (m : ℝ))) u)
  have hmon_bd (s : Fin m × Fin N →₀ ℕ) (hs : s ∈ Ru.support) :
      ∏ p : Fin m × Fin N, normAbs u (yu p) ^ s p ≤
        (T_place u) ^ Dsum * (∏ h : Fin m, (A h u) ^ d h) * Fc_u * Fw0_u := by
    obtain ⟨e, he_blk, hse_supp⟩ := hasseDeriv_blockSubst_support hAu_det hs
    have hse_hom (h : Fin m) : ∑ k : Fin N, (s + e) (h, k) = d h :=
      isMultiHomogeneous_iff.mp (IsMultiHomogeneous.blockSubst
        (isMultiHomogeneous_iff.mpr fun t ht ↦ hP_hom t (MvPolynomial.mem_support_iff.mpr ht)) Au⁻¹)
        (s + e) (MvPolynomial.mem_support_iff.mp hse_supp) h
    have hs_sum_le (h : Fin m) : ∑ k : Fin N, s (h, k) ≤ d h := by
      rw [← hse_hom h]; exact Finset.sum_le_sum fun k _ ↦ Nat.le_add_right _ _
    have hSk_err (k : Fin N) :
        |(∑ h : Fin m, (s (h, k) : ℝ) * q h) - D * ((m : ℝ) / (N : ℝ))| ≤
          errCoef * D * (m : ℝ) := by
      have hdecomp : (∑ h : Fin m, (s (h, k) : ℝ) * q h) - D * ((m : ℝ) / (N : ℝ)) =
          (∑ h : Fin m, (s (h, k) : ℝ) * (q h - D / (d h : ℝ))) -
            D * (∑ h : Fin m, (e (h, k) : ℝ) / (d h : ℝ)) +
            D * ((∑ h : Fin m, ((s + e) (h, k) : ℝ) / (d h : ℝ)) - (m : ℝ) / (N : ℝ)) := by
        rw [show ∑ h : Fin m, ((s + e) (h, k) : ℝ) / (d h : ℝ) =
            (∑ h : Fin m, (s (h, k) : ℝ) / (d h : ℝ)) + ∑ h : Fin m, (e (h, k) : ℝ) / (d h : ℝ) by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun h _ ↦ by simp [add_apply, add_div],
          show ∑ h : Fin m, (s (h, k) : ℝ) * (q h - D / (d h : ℝ)) =
            (∑ h : Fin m, (s (h, k) : ℝ) * q h) - D * ∑ h : Fin m, (s (h, k) : ℝ) / (d h : ℝ) by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun h _ ↦ by ring]
        ring
      have hp1 : |∑ h : Fin m, (s (h, k) : ℝ) * (q h - D / (d h : ℝ))| ≤ η_d * D * (m : ℝ) :=
        (Finset.abs_sum_le_sum_abs _ _).trans <|
          (Finset.sum_le_sum (g := fun _ : Fin m ↦ η_d * D) fun h _ ↦ by
            have hdh_pos : (0 : ℝ) < (d h : ℝ) := Nat.cast_pos.mpr (hd_pos h)
            have hq_sub : |q h - D / (d h : ℝ)| ≤ η_d * (D / (d h : ℝ)) := by
              have hle : q h ≤ D / (d h : ℝ) := (le_div_iff₀ hdh_pos).mpr (by linarith [hd_le h])
              have hge : ((1 - η_d) * D) / (d h : ℝ) ≤ q h :=
                (div_le_iff₀ hdh_pos).mpr (by linarith [hd_ge h])
              rw [abs_of_nonpos (sub_nonpos.mpr hle)]
              have : (1 - η_d) * (D / (d h : ℝ)) = ((1 - η_d) * D) / (d h : ℝ) := by ring
              linarith
            have hs_le : (s (h, k) : ℝ) ≤ (d h : ℝ) := by
              exact_mod_cast (Finset.single_le_sum (f := fun l ↦ s (h, l))
                (fun _ _ ↦ Nat.zero_le _) (mem_univ k)).trans (hs_sum_le h)
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            exact (mul_le_mul hs_le hq_sub (abs_nonneg _) hdh_pos.le).trans_eq
              (by field_simp [hdh_pos.ne'])).trans_eq (by simp [mul_comm])
      have hp2 : |D * ∑ h : Fin m, (e (h, k) : ℝ) / (d h : ℝ)| ≤ 2 * ε₀ * D * (m : ℝ) := by
        rw [abs_of_nonneg (mul_nonneg hD_pos.le (Finset.sum_nonneg fun h _ ↦ by positivity))]
        exact (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun h _ ↦ div_le_div_of_nonneg_right
          (Finset.single_le_sum (f := fun l ↦ (e (h, l) : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)
            (mem_univ k)) (Nat.cast_nonneg _)).trans <| (Finset.sum_congr rfl fun h _ ↦
            congrArg (· / (d h : ℝ)) (by exact_mod_cast he_blk h)).trans_le hj_lt)
          hD_pos.le).trans_eq (by ring)
      have hp3 : |D * ((∑ h : Fin m, ((s + e) (h, k) : ℝ) / (d h : ℝ)) - (m : ℝ) / (N : ℝ))| ≤
          η * D * (m : ℝ) := by
        rw [abs_mul, abs_of_nonneg hD_pos.le]
        exact (mul_le_mul_of_nonneg_left (hP_conc (s + e) (by rwa [← hBu_eq]) k)
          hD_pos.le).trans_eq (by ring)
      rw [hdecomp]
      have ht1 := abs_add_le ((∑ h : Fin m, (s (h, k) : ℝ) * (q h - D / (d h : ℝ))) -
        D * (∑ h : Fin m, (e (h, k) : ℝ) / (d h : ℝ)))
        (D * ((∑ h : Fin m, ((s + e) (h, k) : ℝ) / (d h : ℝ)) - (m : ℝ) / (N : ℝ)))
      have ht2 := abs_sub (∑ h : Fin m, (s (h, k) : ℝ) * (q h - D / (d h : ℝ)))
        (D * (∑ h : Fin m, (e (h, k) : ℝ) / (d h : ℝ)))
      dsimp only [errCoef]; linarith
    have hTA_prod : ∏ h : Fin m, ∏ k : Fin N, (T_place u * A h u) ^ s (h, k) ≤
        (T_place u) ^ Dsum * ∏ h : Fin m, (A h u) ^ d h := by
      calc ∏ h : Fin m, ∏ k : Fin N, (T_place u * A h u) ^ s (h, k)
          = ∏ h : Fin m, (T_place u * A h u) ^ (∑ k : Fin N, s (h, k)) :=
            Finset.prod_congr rfl fun h _ ↦ Finset.prod_pow_eq_pow_sum _ _ _
        _ ≤ ∏ h : Fin m, (T_place u * A h u) ^ d h :=
            Finset.prod_le_prod₀ (fun h _ ↦ pow_nonneg (mul_nonneg (zero_le_one.trans hT1)
              (zero_le_one.trans (hA1 h))) _) fun h _ ↦
              pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hT1 (hA1 h)) (hs_sum_le h)
        _ = (T_place u) ^ Dsum * ∏ h : Fin m, (A h u) ^ d h := by
            simp_rw [mul_pow]; rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hQ_prod :
        ∏ h : Fin m, ∏ k : Fin N, ((Q h) ^ pullbackWeights K E c u (π₀ k)) ^ s (h, k) ≤ Fc_u := by
      have h1 (h : Fin m) (k : Fin N) : ((Q h) ^ pullbackWeights K E c u (π₀ k)) ^ s (h, k) =
          Real.exp (pullbackWeights K E c u (π₀ k) * ((s (h, k) : ℝ) * q h)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hQ_pos h).le,
          Real.rpow_def_of_pos (hQ_pos h)]; congr 1; dsimp only [q]; ring
      rw [show ∏ h : Fin m, ∏ k : Fin N, ((Q h) ^ pullbackWeights K E c u (π₀ k)) ^ s (h, k) =
          Real.exp (∑ k : Fin N,
            pullbackWeights K E c u (π₀ k) * ∑ h : Fin m, (s (h, k) : ℝ) * q h) by
        simp_rw [h1, ← Real.exp_sum]; congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm]
      refine Real.exp_le_exp.mpr ?_
      rw [show ∑ k : Fin N, pullbackWeights K E c u (π₀ k) * ∑ h : Fin m, (s (h, k) : ℝ) * q h =
          D * ((m : ℝ) / (N : ℝ)) * (∑ k : Fin N, pullbackWeights K E c u (π₀ k)) +
            ∑ k : Fin N, pullbackWeights K E c u (π₀ k) *
              ((∑ h : Fin m, (s (h, k) : ℝ) * q h) - D * ((m : ℝ) / (N : ℝ))) by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring]
      gcongr
      exact (Finset.sum_le_sum fun k _ ↦ ((le_abs_self _).trans_eq (abs_mul _ _)).trans
        (mul_le_mul_of_nonneg_left (hSk_err k) (abs_nonneg _))).trans_eq
        (by rw [← Finset.sum_mul, mul_comm])
    have hμ_prod : ∏ h : Fin m, ∏ k : Fin N, (μ_fac h k) ^ s (h, k) ≤ Fw0_u := by
      by_cases hu : placeComap K E u = Sum.inr w₀
      · let α : ℝ := (placeLocalDeg K E u : ℝ) / (Module.finrank K E : ℝ)
        have h1 (h : Fin m) (k : Fin N) : (μ_fac h k) ^ s (h, k) =
            Real.exp (α * ((s (h, k) : ℝ) * Real.log (μ h ⟨min k.val (N - 2), by omega⟩))) := by
          simp only [μ_fac, hu, ite_true]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (hμ_pos h _).le,
            Real.rpow_def_of_pos (hμ_pos h _)]; congr 1; ring
        rw [show ∏ h : Fin m, ∏ k : Fin N, (μ_fac h k) ^ s (h, k) =
            Real.exp (α * ∑ k : Fin N, ∑ h : Fin m,
              (s (h, k) : ℝ) * Real.log (μ h ⟨min k.val (N - 2), by omega⟩)) by
          simp_rw [h1, ← Real.exp_sum]; congr 1; rw [Finset.sum_comm, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm]
        dsimp only [Fw0_u]; rw [Set.indicator_of_mem hu]
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have hsum_Sk_le : ∑ k : Fin N, ∑ h : Fin m, (s (h, k) : ℝ) * q h ≤ D * (m : ℝ) := by
          rw [Finset.sum_comm]
          calc ∑ h : Fin m, ∑ k : Fin N, (s (h, k) : ℝ) * q h
              = ∑ h : Fin m, (∑ k : Fin N, (s (h, k) : ℝ)) * q h :=
                Finset.sum_congr rfl fun h _ ↦ (Finset.sum_mul _ _ _).symm
            _ ≤ ∑ _h : Fin m, D := Finset.sum_le_sum fun h _ ↦
                (mul_le_mul_of_nonneg_right (by exact_mod_cast hs_sum_le h) (hq_pos h).le).trans
                  (hd_le h)
            _ = D * (m : ℝ) := by simp [mul_comm]
        have hstep : ∑ k : Fin N, ∑ h : Fin m,
                (s (h, k) : ℝ) * Real.log (μ h ⟨min k.val (N - 2), by omega⟩) ≤
              (∑ k : Fin N, a_cube ⟨min k.val (N - 2), by omega⟩) * (D * ((m : ℝ) / (N : ℝ))) +
                (∑ k : Fin N, a_cube ⟨min k.val (N - 2), by omega⟩ *
                  ((∑ h : Fin m, (s (h, k) : ℝ) * q h) - D * ((m : ℝ) / (N : ℝ)))) +
                δ_cube * (∑ k : Fin N, ∑ h : Fin m, (s (h, k) : ℝ) * q h) :=
          calc ∑ k : Fin N, ∑ h : Fin m,
                  (s (h, k) : ℝ) * Real.log (μ h ⟨min k.val (N - 2), by omega⟩)
              ≤ ∑ k : Fin N, (a_cube ⟨min k.val (N - 2), by omega⟩ + δ_cube) *
                  (∑ h : Fin m, (s (h, k) : ℝ) * q h) := Finset.sum_le_sum fun k _ ↦ by
                rw [Finset.mul_sum]; refine Finset.sum_le_sum fun h _ ↦ ?_
                have hc := (abs_sub_le_iff.mp (hμ_cube h ⟨min k.val (N - 2), by omega⟩)).1
                have hlog := (div_le_iff₀ (hq_pos h)).mp
                  (show Real.log (μ h ⟨min k.val (N - 2), by omega⟩) / q h ≤
                    a_cube ⟨min k.val (N - 2), by omega⟩ + δ_cube by dsimp only [q]; linarith)
                exact (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)).trans_eq (by ring)
            _ = _ := by
                rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
                  ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun k _ ↦ by ring
        have hp1 : (∑ k : Fin N, a_cube ⟨min k.val (N - 2), by omega⟩) * (D * ((m : ℝ) / (N : ℝ))) ≤
            -(ε_gap / (N : ℝ)) * D * (m : ℝ) :=
          (mul_le_mul_of_nonneg_right ha_sum (by positivity)).trans_eq (by ring)
        have hp2 : ∑ k : Fin N, a_cube ⟨min k.val (N - 2), by omega⟩ *
            ((∑ h : Fin m, (s (h, k) : ℝ) * q h) - D * ((m : ℝ) / (N : ℝ))) ≤
            errCoef * ((N : ℝ) * B_box) * D * (m : ℝ) :=
          (Finset.sum_le_sum fun k _ ↦ ((le_abs_self _).trans_eq (abs_mul _ _)).trans
            (mul_le_mul (ha_box _) (hSk_err k) (abs_nonneg _) hB_nn)).trans_eq (by simp; ring)
        have hp3 : δ_cube * (∑ k : Fin N, ∑ h : Fin m, (s (h, k) : ℝ) * q h) ≤
            δ_cube * D * (m : ℝ) :=
          (mul_le_mul_of_nonneg_left hsum_Sk_le hδ_nn).trans_eq (by ring)
        linarith
      · simp [μ_fac, Fw0_u, hu]
    rw [Fintype.prod_prod_type]
    have hTFA_nn : 0 ≤ (T_place u) ^ Dsum * ∏ h : Fin m, (A h u) ^ d h :=
      mul_nonneg (pow_nonneg (zero_le_one.trans hT1) _)
        (Finset.prod_nonneg fun h _ ↦ pow_nonneg (zero_le_one.trans (hA1 h)) _)
    calc ∏ h : Fin m, ∏ k : Fin N, normAbs u (yu (h, k)) ^ s (h, k)
        ≤ ∏ h : Fin m, ∏ k : Fin N,
            ((T_place u * A h u) * (Q h) ^ pullbackWeights K E c u (π₀ k) * μ_fac h k) ^
              s (h, k) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
            pow_nonneg (normAbs_nonneg _ _) _) fun h _ ↦
            Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (normAbs_nonneg _ _) _) fun k _ ↦
              pow_le_pow_left₀ (normAbs_nonneg _ _) (hfac h k) _
      _ = (∏ h : Fin m, ∏ k : Fin N, (T_place u * A h u) ^ s (h, k)) *
            (∏ h : Fin m, ∏ k : Fin N, ((Q h) ^ pullbackWeights K E c u (π₀ k)) ^ s (h, k)) *
            (∏ h : Fin m, ∏ k : Fin N, (μ_fac h k) ^ s (h, k)) := by
          simp_rw [mul_pow, Finset.prod_mul_distrib]
      _ ≤ (T_place u) ^ Dsum * (∏ h : Fin m, (A h u) ^ d h) * Fc_u * Fw0_u :=
          mul_le_mul (mul_le_mul hTA_prod hQ_prod (Finset.prod_nonneg fun h _ ↦ Finset.prod_nonneg
            fun k _ ↦ pow_nonneg (Real.rpow_pos_of_pos (hQ_pos h) _).le _) hTFA_nn) hμ_prod
            (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg (by
              dsimp only [μ_fac]; split_ifs
              · exact Real.rpow_nonneg (hμ_pos _ _).le _
              · exact zero_le_one) _) (mul_nonneg hTFA_nn (Real.exp_pos _).le)
  have hM_nn : 0 ≤ (T_place u) ^ Dsum * (∏ h : Fin m, (A h u) ^ d h) * Fc_u * Fw0_u :=
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hT1) _)
      (Finset.prod_nonneg fun h _ ↦ pow_nonneg (zero_le_one.trans (hA1 h)) _))
      (Real.exp_pos _).le) (Real.exp_pos _).le
  rw [← hval_Ru]
  exact (normAbs_eval_map_int_le Ru yu u (by positivity) hM_nn hRu_l1 hmon_bd).trans_eq
    (by dsimp only [localPlaceBound, Fc_u, Fw0_u, Dsum, errCoef]; ring)

private lemma global_product_contradiction_aux {K E : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] (w₀ : InfinitePlace K)
    {m N H₀ : ℕ} (hN : 2 ≤ N) (hH₀ : 1 ≤ H₀) (hm_pos : 0 < m)
    {W_tot B_box ε_gap δ_cube errCoef ε₀ D q0 C_tail A_bd : ℝ}
    (hε_gap : 0 < ε_gap) (hε₀_pos : 0 < ε₀) (hD_pos : 0 < D) (hq0_pos : 0 < q0)
    (hCtail_ge1 : 1 ≤ C_tail)
    (hCtail_eq : C_tail = (2 * (8 : ℝ) ^ N * (N : ℝ) ^ 2 * (H₀ : ℝ) ^ 2) *
      ((N : ℝ) ^ 2 / ε₀) * A_bd)
    (hδ_le : δ_cube ≤ ε_gap / (8 * (N : ℝ)))
    (herr_le : errCoef * (W_tot + (N : ℝ) * B_box) ≤ (11 / 16) * (ε_gap / (N : ℝ)))
    (herr_nn : 0 ≤ errCoef) (hq0_tail : (16 * (N : ℝ) / ((m : ℝ) * ε_gap)) * Real.log C_tail ≤ q0)
    {c : Place K → Fin N → ℝ} (hc : HasFiniteSupport c)
    (hc_sum : ∑ᶠ v : Place K, ∑ i : Fin N, c v i = 0)
    (hc_abs : ∑ᶠ v : Place K, ∑ i : Fin N, |c v i| ≤ W_tot)
    {d : Fin m → ℕ} (hDsum_le : ∑ h : Fin m, (d h : ℝ) ≤ 2 * (d ⟨0, hm_pos⟩ : ℝ))
    (hd0_le : (d ⟨0, hm_pos⟩ : ℝ) * q0 ≤ D)
    {π₀ : Equiv.Perm (Fin N)} {T_place : Place E → ℝ} {A : Fin m → Place E → ℝ}
    (hT_fin : HasFiniteMulSupport T_place)
    (hT_prod : ∏ᶠ u : Place E, T_place u = ((N - 1 : ℕ) : ℝ) * ((N : ℝ) / ε₀))
    (hA1 : ∀ h u, 1 ≤ A h u) (hAfin : ∀ h, HasFiniteMulSupport (A h))
    (hAprod : ∀ h, ∏ᶠ u : Place E, A h u ≤ A_bd)
    {val : E} (hval_ne : val ≠ 0) (hlocal : ∀ u : Place E, normAbs u val ≤
      localPlaceBound w₀ (H₀ := H₀) B_box ε_gap δ_cube errCoef D c d π₀ T_place A u) :
    False := by
  classical
  let Dsum := ∑ h : Fin m, d h
  let coefW0 : ℝ := -(ε_gap / (N : ℝ)) + δ_cube + errCoef * ((N : ℝ) * B_box)
  let Fcoeff := infPlacePow E ((2 * (8 : ℝ) ^ N * (N : ℝ) ^ 2 * (H₀ : ℝ) ^ 2) ^ Dsum)
  let FT (u : Place E) := (T_place u) ^ Dsum
  let FA (u : Place E) := ∏ h : Fin m, (A h u) ^ d h
  let expC (u : Place E) := D * ((m : ℝ) / (N : ℝ)) * (∑ k : Fin N, pullbackWeights K E c u (π₀ k))
    + errCoef * D * (m : ℝ) * (∑ k : Fin N, |pullbackWeights K E c u (π₀ k)|)
  let Fc (u : Place E) := Real.exp (expC u)
  let expW0 : Place E → ℝ := Set.indicator {v : Place E | placeComap K E v = Sum.inr w₀}
    (fun v ↦ ((placeLocalDeg K E v : ℝ) / (Module.finrank K E : ℝ)) * (coefW0 * D * (m : ℝ)))
  let Fw0 (u : Place E) := Real.exp (expW0 u)
  let U (u : Place E) := Fcoeff u * FT u * FA u * Fc u * Fw0 u
  have hFcoeff_fin : HasFiniteMulSupport Fcoeff := hasFiniteMulSupport_infPlacePow E _
  have hFT_fin : HasFiniteMulSupport FT := hT_fin.subset fun u hu h1 ↦ hu (by simp [FT, h1])
  have hFA_fin : HasFiniteMulSupport FA :=
    (Set.finite_iUnion fun h : Fin m ↦ hAfin h).subset fun u hu ↦ by
      by_contra hnot; exact hu (Finset.prod_eq_one fun h _ ↦ by
        have h1 : A h u = 1 := by by_contra hne; exact hnot (Set.mem_iUnion.mpr ⟨h, hne⟩)
        simp [h1])
  have hFc_pair := finprod_exp_eq_exp_finsum (f := expC)
    ((hasFiniteSupport_pullbackWeights K E hc).subset fun u hu h0 ↦ hu <| by
      have h0k (k : Fin N) : pullbackWeights K E c u (π₀ k) = 0 := congrFun h0 (π₀ k)
      simp [expC, h0k])
  have hFw0_pair := finprod_exp_eq_exp_finsum (f := expW0)
    ((finite_fiber_placeComap K E (Sum.inr w₀)).subset fun u hu ↦ by
      change placeComap K E u = Sum.inr w₀; by_contra hne
      exact hu (Set.indicator_of_notMem hne _))
  have hFc_fin : HasFiniteMulSupport Fc := hFc_pair.1
  have hFw0_fin : HasFiniteMulSupport Fw0 := hFw0_pair.1
  have h1_le_prod : (1 : ℝ) ≤ ∏ᶠ u : Place E, U u := by
    rw [← finprod_normAbs_eq_one hval_ne]
    exact finprod_le_finprod₀ (hasFiniteMulSupport_normAbs hval_ne) (fun u ↦ normAbs_nonneg u val)
      ((((hFcoeff_fin.mul hFT_fin).mul hFA_fin).mul hFc_fin).mul hFw0_fin) hlocal
  have hprod_pow : ∀ {f : Place E → ℝ} (_ : HasFiniteMulSupport f) (k : ℕ),
      ∏ᶠ u : Place E, f u ^ k = (∏ᶠ u : Place E, f u) ^ k := fun hf k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      simp_rw [pow_succ]
      rw [finprod_mul_distrib (hf.subset fun u hu h1 ↦ hu (by simp [h1])) hf, ih]
  have hprod_FT : ∏ᶠ u : Place E, FT u ≤ ((N : ℝ) ^ 2 / ε₀) ^ Dsum := by
    rw [show ∏ᶠ u : Place E, FT u = (∏ᶠ u : Place E, T_place u) ^ Dsum from hprod_pow hT_fin Dsum,
      hT_prod]
    refine pow_le_pow_left₀ (by positivity) ?_ Dsum
    have hNsub : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
    exact (mul_le_mul_of_nonneg_right hNsub (by positivity)).trans_eq (by ring)
  have hprod_FA : ∏ᶠ u : Place E, FA u ≤ A_bd ^ Dsum := by
    dsimp only [FA]
    rw [finprod_prod_comm Finset.univ (fun u h ↦ A h u ^ d h)
      (fun h _ ↦ (hAfin h).subset fun u hu h1 ↦ hu (by simp [h1]))]
    simp_rw [fun h ↦ hprod_pow (hAfin h) (d h)]
    exact (Finset.prod_le_prod₀ (fun h _ ↦ pow_nonneg (finprod_nonneg fun u ↦
      zero_le_one.trans (hA1 h u)) _) fun h _ ↦
      pow_le_pow_left₀ (finprod_nonneg fun u ↦ zero_le_one.trans (hA1 h u))
        (hAprod h) _).trans_eq (Finset.prod_pow_eq_pow_sum _ _ _)
  have hprod_Fc : ∏ᶠ u : Place E, Fc u ≤ Real.exp (errCoef * W_tot * D * (m : ℝ)) := by
    rw [hFc_pair.2]; refine Real.exp_le_exp.mpr ?_
    have hfin1 : HasFiniteSupport (fun u : Place E ↦
        D * ((m : ℝ) / (N : ℝ)) * ∑ k : Fin N, pullbackWeights K E c u (π₀ k)) :=
      (hasFiniteSupport_pullbackWeights K E hc).subset fun u hu h0 ↦ hu <| by
        have h0k (k : Fin N) : pullbackWeights K E c u (π₀ k) = 0 := congrFun h0 (π₀ k); simp [h0k]
    have hfin2 : HasFiniteSupport (fun u : Place E ↦
        errCoef * D * (m : ℝ) * ∑ k : Fin N, |pullbackWeights K E c u (π₀ k)|) :=
      (hasFiniteSupport_pullbackWeights K E hc).subset fun u hu h0 ↦ hu <| by
        have h0k (k : Fin N) : pullbackWeights K E c u (π₀ k) = 0 := congrFun h0 (π₀ k); simp [h0k]
    rw [show ∑ᶠ u : Place E, expC u = _ from finsum_add_distrib hfin1 hfin2,
      show ∑ᶠ u : Place E,
          D * ((m : ℝ) / (N : ℝ)) * ∑ k : Fin N, pullbackWeights K E c u (π₀ k) = 0 by
        simp_rw [show ∀ u, ∑ k : Fin N, pullbackWeights K E c u (π₀ k) =
          ∑ i : Fin N, pullbackWeights K E c u i from
            fun u ↦ Equiv.sum_comp π₀ (fun i ↦ pullbackWeights K E c u i), ← smul_eq_mul]
        rw [← smul_finsum, smul_eq_mul, finsum_pullbackWeights K E hc, hc_sum, mul_zero], zero_add]
    simp_rw [show ∀ u, ∑ k : Fin N, |pullbackWeights K E c u (π₀ k)| =
      ∑ i : Fin N, |pullbackWeights K E c u i| from
        fun u ↦ Equiv.sum_comp π₀ (fun i ↦ |pullbackWeights K E c u i|), ← smul_eq_mul]
    rw [← smul_finsum, smul_eq_mul, finsum_abs_pullbackWeights K E hc]
    exact (mul_le_mul_of_nonneg_left hc_abs (by positivity)).trans_eq (by ring)
  have hprod_Fw0 : ∏ᶠ u : Place E, Fw0 u = Real.exp (coefW0 * D * (m : ℝ)) := by
    rw [hFw0_pair.2]; congr 1
    have hS_fin := finite_fiber_placeComap K E (Sum.inr w₀)
    have hsub : Function.support expW0 ⊆ (hS_fin.toFinset : Set (Place E)) := fun u hu ↦ by
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]; by_contra hne
      exact hu (Set.indicator_of_notMem hne _)
    rw [finsum_eq_sum_of_support_subset _ hsub,
      show ∑ u ∈ hS_fin.toFinset, expW0 u = (∑ u ∈ hS_fin.toFinset,
          ((placeLocalDeg K E u : ℝ) / (Module.finrank K E : ℝ))) * (coefW0 * D * (m : ℝ)) by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun u hu ↦ Set.indicator_of_mem (hS_fin.mem_toFinset.mp hu) _]
    have hfin_sub : Finite {u : Place E // placeComap K E u = Sum.inr w₀} :=
      Set.finite_coe_iff.mpr hS_fin
    let _ : Fintype {u : Place E // placeComap K E u = Sum.inr w₀} := Fintype.ofFinite _
    rw [show ∑ u ∈ hS_fin.toFinset, ((placeLocalDeg K E u : ℝ) / (Module.finrank K E : ℝ)) = 1 by
      rw [← finsum_placeLocalDeg_div_eq_one K E (Sum.inr w₀), finsum_eq_sum_of_fintype]
      exact Finset.sum_bij (fun u hu ↦ ⟨u, hS_fin.mem_toFinset.mp hu⟩) (fun _ _ ↦ mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun b _ ↦ ⟨b.val, hS_fin.mem_toFinset.mpr b.property, rfl⟩) (fun _ _ ↦ rfl), one_mul]
  have h1_le_final : (1 : ℝ) ≤
      C_tail ^ Dsum * Real.exp ((errCoef * W_tot + coefW0) * D * (m : ℝ)) := by
    have h1 := hFcoeff_fin.mul hFT_fin; have h2 := h1.mul hFA_fin; have h3 := h2.mul hFc_fin
    have hm1 : ∏ᶠ u, (Fcoeff * FT) u = (∏ᶠ u, Fcoeff u) * ∏ᶠ u, FT u :=
      finprod_mul_distrib hFcoeff_fin hFT_fin
    have hm2 : ∏ᶠ u, (Fcoeff * FT * FA) u = (∏ᶠ u, (Fcoeff * FT) u) * ∏ᶠ u, FA u :=
      finprod_mul_distrib h1 hFA_fin
    have hm3 : ∏ᶠ u, (Fcoeff * FT * FA * Fc) u = (∏ᶠ u, (Fcoeff * FT * FA) u) * ∏ᶠ u, Fc u :=
      finprod_mul_distrib h2 hFc_fin
    have hm4 : ∏ᶠ u, U u = (∏ᶠ u, (Fcoeff * FT * FA * Fc) u) * ∏ᶠ u, Fw0 u :=
      finprod_mul_distrib h3 hFw0_fin
    rw [show ∏ᶠ u, U u = ((∏ᶠ u, Fcoeff u) * (∏ᶠ u, FT u) * (∏ᶠ u, FA u)) *
      ((∏ᶠ u, Fc u) * (∏ᶠ u, Fw0 u)) by rw [hm4, hm3, hm2, hm1]; ring] at h1_le_prod
    have htail_prod : (∏ᶠ u, Fcoeff u) * (∏ᶠ u, FT u) * (∏ᶠ u, FA u) ≤ C_tail ^ Dsum := by
      rw [finprod_infPlacePow E (by positivity)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hprod_FT (by positivity)) hprod_FA
        (finprod_nonneg fun u ↦ Finset.prod_nonneg fun h _ ↦
          pow_nonneg (zero_le_one.trans (hA1 h u)) _) (by positivity)).trans_eq
        (by rw [← mul_pow, ← mul_pow, hCtail_eq])
    have hexp_prod : (∏ᶠ u, Fc u) * (∏ᶠ u, Fw0 u) ≤
        Real.exp ((errCoef * W_tot + coefW0) * D * (m : ℝ)) := by
      rw [hprod_Fw0]; exact (mul_le_mul_of_nonneg_right hprod_Fc (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; congr 1; ring)
    exact h1_le_prod.trans (mul_le_mul htail_prod hexp_prod
      (mul_nonneg (finprod_nonneg fun _ ↦ (Real.exp_pos _).le)
        (finprod_nonneg fun _ ↦ (Real.exp_pos _).le)) (by positivity))
  have hlog_ge : 0 ≤ (Dsum : ℝ) * Real.log C_tail + (errCoef * W_tot + coefW0) * D * (m : ℝ) := by
    have hlog := Real.log_le_log zero_lt_one h1_le_final
    rwa [Real.log_one, Real.log_mul (pow_pos (lt_of_lt_of_le zero_lt_one hCtail_ge1) _).ne'
      (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at hlog
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have htail_log : (Dsum : ℝ) * Real.log C_tail ≤ (1 / 8) * (ε_gap / (N : ℝ)) * D * (m : ℝ) := by
    have hlog_div : Real.log C_tail / q0 ≤ (m : ℝ) * ε_gap / (16 * (N : ℝ)) := by
      rw [div_le_iff₀ hq0_pos]
      have h1 := mul_le_mul_of_nonneg_left hq0_tail
        (show 0 ≤ (m : ℝ) * ε_gap / (16 * (N : ℝ)) by positivity)
      rwa [← mul_assoc, show (m : ℝ) * ε_gap / (16 * (N : ℝ)) *
        (16 * (N : ℝ) / ((m : ℝ) * ε_gap)) = 1 by
        field_simp [hmR_pos.ne', hε_gap.ne', hNR_pos.ne'], one_mul] at h1
    calc (Dsum : ℝ) * Real.log C_tail ≤ (2 * (D / q0)) * Real.log C_tail := by
          rw [show (Dsum : ℝ) = ∑ h : Fin m, (d h : ℝ) by simp [Dsum]]
          exact mul_le_mul_of_nonneg_right (hDsum_le.trans (mul_le_mul_of_nonneg_left
            ((le_div_iff₀ hq0_pos).mpr hd0_le) zero_le_two)) (Real.log_nonneg hCtail_ge1)
      _ = 2 * D * (Real.log C_tail / q0) := by ring
      _ ≤ (1 / 8) * (ε_gap / (N : ℝ)) * D * (m : ℝ) :=
          (mul_le_mul_of_nonneg_left hlog_div (by positivity)).trans_eq (by ring)
  have hmain_neg : errCoef * W_tot + coefW0 ≤ -(3 / 16) * (ε_gap / (N : ℝ)) := by
    have hδ : δ_cube ≤ (1 / 8) * (ε_gap / (N : ℝ)) := hδ_le.trans_eq (by ring)
    have : errCoef * W_tot + coefW0 = -(ε_gap / (N : ℝ)) + δ_cube +
      errCoef * (W_tot + (N : ℝ) * B_box) := by dsimp only [coefW0]; ring
    linarith
  have h2 := mul_le_mul_of_nonneg_right hmain_neg (show 0 ≤ D * (m : ℝ) by positivity)
  have hpos : 0 < (1 / 16) * (ε_gap / (N : ℝ)) * D * (m : ℝ) := by positivity
  linarith

/-- **Fixed-permutation auxiliary-polynomial contradiction**: given `m ≥ 1` lacunary blocks over
an extension `E / K` sharing a single triangularization permutation `π₀` at `w₀` with triangular
basis `w` and global-product-bounded place factors `A`, any sufficiently large, sufficiently
lacunary sequence of blocks lying in a negative-sum height cube yields a contradiction via the
product formula on `E`. -/
public theorem not_exists_lacunary_topGap_fixedPerm {K E : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] (w₀ : InfinitePlace K)
    {m N T₀ H₀ : ℕ} (hm : 0 < m) (hN : 2 ≤ N) (hT₀ : 0 < T₀) (hH₀ : 1 ≤ H₀)
    {W_tot B_box ε_gap c_lo δ_cube η η_d ε₀ σ q₀ A_bd : ℝ}
    (hB_nn : 0 ≤ B_box) (hε_gap : 0 < ε_gap) (hc_lo : 0 < c_lo)
    (hδ_nn : 0 ≤ δ_cube) (hδ_le : δ_cube ≤ ε_gap / (8 * (N : ℝ)))
    (hη_pos : 0 < η) (hηd_pos : 0 < η_d) (hηd_half : η_d < 1 / 2)
    (hε₀_pos : 0 < ε₀) (hε₀_le1 : ε₀ ≤ 1)
    (herr_le : (η_d + 2 * ε₀ + η) * (W_tot + (N : ℝ) * B_box) ≤ (11 / 16) * (ε_gap / (N : ℝ)))
    (hprob : 2 * ((T₀ * N.factorial : ℕ) : ℝ) * (N : ℝ) * Real.exp (-2 * (m : ℝ) * η ^ 2) ≤ 1 / 2)
    (hσ_pos : 0 < σ) (hσ_half : σ ≤ 1 / 2)
    (hσ_eps : σ ≤ (ε₀ / 4) ^ (2 ^ (m - 1)))
    (hA_bd : 1 ≤ A_bd)
    (hq₀_ge1 : 1 ≤ q₀)
    (hq₀_roth : (2 * (N : ℝ) / (σ * c_lo)) *
      (2 * Real.log ((2 : ℝ) ^ N * (N : ℝ) * (H₀ : ℝ)) + 4 * (m : ℝ)) ≤ q₀)
    (hq₀_tail : (16 * (N : ℝ) / ((m : ℝ) * ε_gap)) *
      Real.log ((2 * (8 : ℝ) ^ N * (N : ℝ) ^ 2 * (H₀ : ℝ) ^ 2) *
        ((N : ℝ) ^ 2 / ε₀) * A_bd) ≤ q₀)
    (G_mat : Fin T₀ → Matrix (Fin N) (Fin N) ℤ) (hG_det : ∀ τ, IsUnit (G_mat τ).det)
    (hG_inv_bound : ∀ τ i j, |((G_mat τ)⁻¹ i j : ℝ)| ≤ (H₀ : ℝ))
    {L : Place K → Fin N → Fin N → K}
    (hL_mem : ∀ v, ∃ τ : Fin T₀, Matrix.of (L v) = (G_mat τ).map (Int.castRingHom K))
    {c : Place K → Fin N → ℝ} (hc : HasFiniteSupport c)
    (hc_sum : ∑ᶠ v : Place K, ∑ i : Fin N, c v i = 0)
    (hc_abs : ∑ᶠ v : Place K, ∑ i : Fin N, |c v i| ≤ W_tot)
    {a_cube : Fin (N - 1) → ℝ} (ha_box : ∀ k, |a_cube k| ≤ B_box)
    (ha_sum : ∑ k : Fin N, a_cube ⟨min k.val (N - 2), by omega⟩ ≤ -ε_gap)
    (Q : Fin m → ℝ) (μ : Fin m → Fin (N - 1) → ℝ)
    (w : Fin m → Fin (N - 1) → Fin N → E) (z : Fin m → Fin N → E)
    (π₀ : Equiv.Perm (Fin N)) (A : Fin m → Place E → ℝ) (hQ_pos : ∀ h, 0 < Q h)
    (hQ0 : ∀ h, q₀ ≤ Real.log (Q h))
    (hQlac : ∀ h : Fin (m - 1),
      (2 / σ) * Real.log (Q ⟨h.val, by omega⟩) ≤ Real.log (Q ⟨h.val + 1, by omega⟩))
    (hμ_pos : ∀ h a, 0 < μ h a) (hμ_mono : ∀ h, Monotone (μ h))
    (hμ_cube : ∀ h a, |Real.log (μ h a) / Real.log (Q h) - a_cube a| ≤ δ_cube)
    (hw_li : ∀ h, LinearIndependent E (w h)) (hz_ne : ∀ h, z h ≠ 0) (hwz : ∀ h a, w h a ⬝ᵥ z h = 0)
    (hz_ht : ∀ h, c_lo * Real.log (Q h) ≤ Height.logHeight (z h) / (Module.finrank ℚ E : ℝ))
    (hA1 : ∀ h u, 1 ≤ A h u) (hAfin : ∀ h, HasFiniteMulSupport (A h))
    (hAprod : ∀ h, ∏ᶠ u : Place E, A h u ≤ A_bd)
    (haway : ∀ h (a : Fin (N - 1)) (u : Place E), placeComap K E u ≠ Sum.inr w₀ → ∀ j : Fin N,
      normAbs u (pullbackForms K E L u j ⬝ᵥ w h a) *
        (Q h) ^ (-pullbackWeights K E c u j) ≤ A h u)
    (habove : ∀ h (a : Fin (N - 1)) (u : Place E), placeComap K E u = Sum.inr w₀ → ∀ i : Fin N,
      normAbs u (pullbackForms K E L u (π₀ i) ⬝ᵥ w h a) *
        (Q h) ^ (-pullbackWeights K E c u (π₀ i)) ≤ A h u *
        (μ h ⟨min i.val a.val, by omega⟩) ^ ((placeLocalDeg K E u : ℝ) /
            (Module.finrank K E : ℝ))) :
    False := by
  classical
  let C_tail : ℝ := (2 * (8 : ℝ) ^ N * (N : ℝ) ^ 2 * (H₀ : ℝ) ^ 2) *
    ((N : ℝ) ^ 2 / ε₀) * A_bd
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hCtail_ge1 : 1 ≤ C_tail := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have h1 : (1 : ℝ) ≤ 2 * (8 : ℝ) ^ N * (N : ℝ) ^ 2 * (H₀ : ℝ) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ (by norm_num)))
        (one_le_pow₀ hN1)) (one_le_pow₀ (by exact_mod_cast hH₀))
    have h2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 / ε₀ :=
      (one_le_div hε₀_pos).mpr (hε₀_le1.trans (one_le_pow₀ hN1))
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) hA_bd
  have hq₀_pos : 0 < q₀ := lt_of_lt_of_le zero_lt_one hq₀_ge1
  have hq_pos (h : Fin m) : 0 < Real.log (Q h) :=
    lt_of_lt_of_le zero_lt_one (hq₀_ge1.trans (hQ0 h))
  -- Step 1: Choose balanced multidegrees `d : Fin m → ℕ`.
  obtain ⟨D, d, hD_pos, hd_pos, hd_ge, hd_le, hd_dec, hDsum_le⟩ :=
    exists_balanced_degrees hm hσ_pos hσ_half hηd_pos hηd_half hq_pos hQlac
  -- Step 2: Construct the integer auxiliary polynomial `P` via `exists_auxPoly_int`.
  let T := T₀ * N.factorial
  have hT_pos : 0 < T := Nat.mul_pos hT₀ (Nat.factorial_pos N)
  let eTP : Fin T ≃ Fin T₀ × Equiv.Perm (Fin N) :=
    (Fintype.equivFinOfCardEq (by simp [T, Fintype.card_perm])).symm
  let B_fam (idx : Fin T) := (G_mat (eTP idx).1)⁻¹.submatrix id (eTP idx).2
  have hprob' : 2 * (T : ℝ) * (N : ℝ) * Real.exp (-2 * (m : ℝ) * η ^ 2) ≤ 1 / 2 := by
    simpa [T] using hprob
  obtain ⟨P, hP_ne, hP_hom, hP_bd, hP_conc⟩ := exists_auxPoly_int hm hN hT_pos hd_pos hη_pos
    hprob' B_fam hH₀ (fun idx i j ↦ hG_inv_bound (eTP idx).1 i ((eTP idx).2 j))
  -- Step 3: Map `P` to `E`, apply Roth's lemma and codimension-one Hasse-jet nonvanishing.
  let PE : MvPolynomial (Fin m × Fin N) E := MvPolynomial.map (Int.castRingHom E) P
  obtain ⟨hPE_ne, hPE_hom, hPE_ht⟩ := logHeight_map_auxPoly_le E hP_ne hP_hom hP_bd
  have hPE_mh : PE.IsMultiHomogeneous d :=
    isMultiHomogeneous_iff.mpr fun s hs ↦ hPE_hom s (MvPolynomial.mem_support_iff.mpr hs)
  have hMh (h : Fin m) :
      PE.logHeight + 4 * (m : ℝ) * (d ⟨0, hm⟩ : ℝ) * (Module.finrank ℚ E : ℝ) ≤
        σ * ((d h : ℝ) * (Height.logHeight (z h) / (N : ℝ))) := by
    have hdegE_pos : (0 : ℝ) < (Module.finrank ℚ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
    have hlogB_nn : 0 ≤ Real.log ((2 : ℝ) ^ N * (N : ℝ) * (H₀ : ℝ)) :=
      Real.log_nonneg <| one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
          (by exact_mod_cast (show 1 ≤ N by omega))) (by exact_mod_cast hH₀)
    have hLHS : PE.logHeight + 4 * (m : ℝ) * (d ⟨0, hm⟩ : ℝ) * (Module.finrank ℚ E : ℝ) ≤
        (Module.finrank ℚ E : ℝ) * (d ⟨0, hm⟩ : ℝ) *
          (2 * Real.log ((2 : ℝ) ^ N * (N : ℝ) * (H₀ : ℝ)) + 4 * (m : ℝ)) := by
      linarith [hPE_ht.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hDsum_le hlogB_nn) hdegE_pos.le)]
    have hq0_mul : 2 * Real.log ((2 : ℝ) ^ N * (N : ℝ) * (H₀ : ℝ)) + 4 * (m : ℝ) ≤
        (σ * c_lo / (2 * (N : ℝ))) * Real.log (Q ⟨0, hm⟩) := by
      have h1 := mul_le_mul_of_nonneg_left (hq₀_roth.trans (hQ0 ⟨0, hm⟩))
        (show 0 ≤ σ * c_lo / (2 * (N : ℝ)) by positivity)
      rwa [← mul_assoc, show σ * c_lo / (2 * (N : ℝ)) * (2 * (N : ℝ) / (σ * c_lo)) = 1 by
        field_simp [hσ_pos.ne', hc_lo.ne', hNR_pos.ne'], one_mul] at h1
    have hdh_ge : (1 / 2 : ℝ) * D ≤ (d h : ℝ) * Real.log (Q h) := by nlinarith [hd_ge h]
    have hz_lb : (Module.finrank ℚ E : ℝ) * (c_lo * Real.log (Q h)) ≤ Height.logHeight (z h) := by
      linarith [(le_div_iff₀ hdegE_pos).mp (hz_ht h)]
    refine hLHS.trans ?_
    calc (Module.finrank ℚ E : ℝ) * (d ⟨0, hm⟩ : ℝ) *
          (2 * Real.log ((2 : ℝ) ^ N * (N : ℝ) * (H₀ : ℝ)) + 4 * (m : ℝ))
        ≤ (Module.finrank ℚ E : ℝ) * (σ * c_lo / (2 * (N : ℝ))) *
            ((d ⟨0, hm⟩ : ℝ) * Real.log (Q ⟨0, hm⟩)) :=
          (mul_le_mul_of_nonneg_left hq0_mul (by positivity)).trans_eq (by ring)
      _ ≤ (Module.finrank ℚ E : ℝ) * (σ * c_lo / (N : ℝ)) * ((1 / 2) * D) :=
          (mul_le_mul_of_nonneg_left (hd_le ⟨0, hm⟩) (by positivity)).trans_eq (by ring)
      _ ≤ (Module.finrank ℚ E : ℝ) * (σ * c_lo / (N : ℝ)) * ((d h : ℝ) * Real.log (Q h)) :=
          mul_le_mul_of_nonneg_left hdh_ge (by positivity)
      _ = σ * ((d h : ℝ) * (((Module.finrank ℚ E : ℝ) * (c_lo * Real.log (Q h))) / (N : ℝ))) := by
          ring
      _ ≤ σ * ((d h : ℝ) * (Height.logHeight (z h) / (N : ℝ))) := by gcongr
  have hRoth := formIndex_le_of_logHeight_le_sigma hm hN hσ_pos hσ_half hd_pos hd_dec
    hz_ne hPE_ne hPE_hom hMh
  have hσ_root : σ ^ ((1 : ℝ) / 2 ^ (m - 1)) ≤ ε₀ / 4 :=
    (Real.rpow_le_rpow hσ_pos.le hσ_eps (by positivity)).trans_eq <| by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_pow, Nat.cast_ofNat,
        mul_one_div_cancel (by positivity), Real.rpow_one]
  have hidx_lt : MvPolynomial.formIndex d z PE < ENNReal.ofReal ((m : ℝ) * ε₀) :=
    hRoth.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (mul_pos hmR_pos hε₀_pos)).mpr <| by
      have : 2 * (m : ℝ) * σ ^ ((1 : ℝ) / 2 ^ (m - 1)) ≤ 2 * (m : ℝ) * (ε₀ / 4) := by gcongr
      linarith [mul_pos hmR_pos hε₀_pos])
  obtain ⟨i, hi_wt, hi_ne⟩ := exists_hasseDeriv_blockLinearForm_ne_zero_of_formIndex_lt hd_pos hz_ne
    hw_li hwz (mul_pos hmR_pos hε₀_pos) hidx_lt
  obtain ⟨t, j, ht_nat, _, hj_wt, hval_ne'⟩ :=
    hPE_mh.exists_int_eval_hasseDeriv_ne_zero_of_codim_one
      (by simp only [Fintype.card_fin]; omega) hd_pos hε₀_pos
      (by simp only [Fintype.card_fin]; exact hε₀_le1.trans (by exact_mod_cast (by omega : 1 ≤ N)))
      (fun h ↦ ⟨⟨0, by omega⟩, (hw_li h).ne_zero _⟩)
      (by simpa [Fintype.card_fin] using hi_wt) hi_ne
  have hj_lt : ∑ h : Fin m, (∑ l : Fin N, (j (h, l) : ℝ)) / (d h : ℝ) ≤ 2 * (m : ℝ) * ε₀ := by
    simp only [Fintype.card_fin] at hj_wt
    linarith [show 0 < (1 / (N : ℝ)) * (m : ℝ) * ε₀ by positivity]
  let x : Fin m → Fin N → E := fun h ↦ ∑ a : Fin (N - 1), (t h a : E) • w h a
  let val : E := eval (fun p : Fin m × Fin N ↦ x p.1 p.2) (MvPolynomial.hasseDeriv j PE)
  have hval_ne : val ≠ 0 := by
    dsimp only [val]
    rwa [show (fun p : Fin m × Fin N ↦ x p.1 p.2) =
      fun p : Fin m × Fin N ↦ ∑ a : Fin (N - 1), (t p.1 a : E) * w p.1 a p.2 from
        funext fun p ↦ by simp [x, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]]
  -- Step 4: Assemble place-by-place bounds and apply the product formula contradiction.
  let Z : ℝ := (N : ℝ) / ε₀
  have hZ_ge1 : 1 ≤ Z := (one_le_div hε₀_pos).mpr
    (hε₀_le1.trans (by exact_mod_cast (show 1 ≤ N by omega)))
  have ht_abs (h : Fin m) (a : Fin (N - 1)) : |(t h a : ℝ)| ≤ Z := by
    have h1 := ht_nat h a; simp only [Fintype.card_fin] at h1
    simpa only [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] using h1
  let T_place : Place E → ℝ := infPlacePow E (((N - 1 : ℕ) : ℝ) * Z)
  have hNZ_ge1 : (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) * Z :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ N - 1 by omega)) hZ_ge1
  have hlocal (u : Place E) : normAbs u val ≤
      localPlaceBound w₀ (H₀ := H₀) B_box ε_gap δ_cube (η_d + 2 * ε₀ + η) D c d π₀ T_place A u := by
    obtain ⟨τ_u, hτ_u⟩ := hL_mem (placeComap K E u)
    have hres (h : Fin m) := localCoord_sum_zsmul_le w₀ hN (hQ_pos h) (fun a ↦ (hμ_pos h a).le)
      (hμ_mono h) (fun v ↦ zero_le_one.trans (hA1 h v)) (haway h) (habove h) (t h) hZ_ge1 (ht_abs h)
    refine local_eval_bound_aux w₀ hN hH₀ hB_nn hδ_nn hD_pos
      ha_box ha_sum hQ_pos hq_pos hd_pos hd_ge hd_le hμ_pos hμ_cube hP_hom hP_bd hj_lt u
      (one_le_infPlacePow E hNZ_ge1 u) (fun h ↦ hA1 h u) (hG_det τ_u) (hG_inv_bound τ_u) hτ_u
      (fun s hs k ↦ hP_conc (eTP.symm (τ_u, π₀)) s (by simpa [B_fam] using hs) k)
      (fun hu h k ↦ (hres h).2.2.2.1 u hu (π₀ k)) (fun hu h k ↦ (hres h).2.2.2.2 u hu k)
  have hq0_tail : (16 * (N : ℝ) / ((m : ℝ) * ε_gap)) * Real.log C_tail ≤
      Real.log (Q ⟨0, hm⟩) := hq₀_tail.trans (hQ0 ⟨0, hm⟩)
  exact global_product_contradiction_aux w₀ hN hH₀ hm hε_gap hε₀_pos hD_pos (hq_pos ⟨0, hm⟩)
    hCtail_ge1 rfl hδ_le herr_le (by positivity) hq0_tail
    hc hc_sum hc_abs hDsum_le (hd_le ⟨0, hm⟩) (hasFiniteMulSupport_infPlacePow E _)
    (finprod_infPlacePow E (lt_of_lt_of_le zero_lt_one hNZ_ge1)) hA1 hAfin hAprod hval_ne hlocal

/-- **Auxiliary-polynomial contradiction for lacunary negative-sum height cubes**: over a number
field `K`, there cannot exist `m' > N! * (m - 1)` sufficiently large lacunary blocks
`(Q h, y h, z h)` lying in a cube `a_cube` with `∑ k, a_cube (min k (N - 2)) ≤ -ε_gap` and linear
forms drawn from `T₀` unimodular integer matrices `G_mat`. -/
public theorem not_exists_lacunary_topGap {K : Type*} [Field K] [NumberField K]
    {m m' N T₀ H₀ : ℕ} (hm : 0 < m) (hm' : N.factorial * (m - 1) < m')
    (hN : 2 ≤ N) (hT₀ : 0 < T₀) (hH₀ : 1 ≤ H₀)
    {W_tot B_box ε_gap c_lo δ_cube η η_d ε₀ σ q₀ : ℝ}
    (hB_nn : 0 ≤ B_box) (hε_gap : 0 < ε_gap) (hc_lo : 0 < c_lo)
    (hδ_nn : 0 ≤ δ_cube) (hδ_le : δ_cube ≤ ε_gap / (8 * (N : ℝ)))
    (hη_pos : 0 < η) (hηd_pos : 0 < η_d) (hηd_half : η_d < 1 / 2)
    (hε₀_pos : 0 < ε₀) (hε₀_le1 : ε₀ ≤ 1)
    (herr_le : (η_d + 2 * ε₀ + η) * (W_tot + (N : ℝ) * B_box) ≤ (11 / 16) * (ε_gap / (N : ℝ)))
    (hprob : 2 * ((T₀ * N.factorial : ℕ) : ℝ) * (N : ℝ) * Real.exp (-2 * (m : ℝ) * η ^ 2) ≤ 1 / 2)
    (hσ_pos : 0 < σ) (hσ_half : σ ≤ 1 / 2)
    (hσ_eps : σ ≤ (ε₀ / 4) ^ (2 ^ (m - 1)))
    (hq₀_ge1 : 1 ≤ q₀)
    (hq₀_roth : (2 * (N : ℝ) / (σ * c_lo)) *
      (2 * Real.log ((2 : ℝ) ^ N * (N : ℝ) * (H₀ : ℝ)) + 4 * (m : ℝ)) ≤ q₀)
    (hq₀_tail : (16 * (N : ℝ) / ((m : ℝ) * ε_gap)) *
      Real.log ((2 * (8 : ℝ) ^ N * (N : ℝ) ^ 2 * (H₀ : ℝ) ^ 2) *
        ((N : ℝ) ^ 2 / ε₀) * ((10 * N : ℕ) : ℝ) ^ (N ^ 2)) ≤ q₀)
    (G_mat : Fin T₀ → Matrix (Fin N) (Fin N) ℤ) (hG_det : ∀ τ, IsUnit (G_mat τ).det)
    (hG_inv_bound : ∀ τ i j, |((G_mat τ)⁻¹ i j : ℝ)| ≤ (H₀ : ℝ))
    {L : Place K → Fin N → Fin N → K}
    (hL_mem : ∀ v, ∃ τ : Fin T₀, Matrix.of (L v) = (G_mat τ).map (Int.castRingHom K))
    {c : Place K → Fin N → ℝ} (hc : HasFiniteSupport c)
    (hc_sum : ∑ᶠ v : Place K, ∑ i : Fin N, c v i = 0)
    (hc_abs : ∑ᶠ v : Place K, ∑ i : Fin N, |c v i| ≤ W_tot)
    {a_cube : Fin (N - 1) → ℝ} (ha_box : ∀ k, |a_cube k| ≤ B_box)
    (ha_sum : ∑ k : Fin N, a_cube ⟨min k.val (N - 2), by omega⟩ ≤ -ε_gap)
    (Q : Fin m' → ℝ)
    (y : Fin m' → Fin (N - 1) → Fin N → K)
    (z : Fin m' → Fin N → K) (hQ_pos : ∀ h, 0 < Q h)
    (hQ0 : ∀ h, q₀ ≤ Real.log (Q h))
    (hQlac : ∀ h : Fin (m' - 1),
      (2 / σ) * Real.log (Q ⟨h.val, by omega⟩) ≤ Real.log (Q ⟨h.val + 1, by omega⟩))
    (hy_li : ∀ h, LinearIndependent K (y h))
    (hy_mono : ∀ h, Monotone fun a : Fin (N - 1) ↦ twistedHeight L c (Q h) (y h a))
    (hz_ne : ∀ h, z h ≠ 0) (hyz : ∀ h a, y h a ⬝ᵥ z h = 0)
    (hz_ht : ∀ h, c_lo * Real.log (Q h) ≤ Height.logHeight (z h) / (Module.finrank ℚ K : ℝ))
    (hcube : ∀ h a, |Real.log (twistedHeight L c (Q h) (y h a)) / Real.log (Q h) - a_cube a| ≤
      δ_cube) :
    False := by
  classical
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hL_li (v : Place K) : LinearIndependent K (L v) := by
    obtain ⟨τ, hτ⟩ := hL_mem v
    have hdet : IsUnit (Matrix.of (L v)).det := by
      rw [hτ]; change IsUnit ((Int.castRingHom K).mapMatrix (G_mat τ)).det
      rw [← RingHom.map_det]; exact (hG_det τ).map (Int.castRingHom K)
    exact Matrix.linearIndependent_rows_of_det_ne_zero (A := Matrix.of (L v)) hdet.ne_zero
  have hL_fin : (Set.range L).Finite :=
    (Set.finite_range fun τ : Fin T₀ ↦ (fun i j ↦ ((G_mat τ i j : ℤ) : K))).subset <| by
      rintro _ ⟨v, rfl⟩; obtain ⟨τ, hτ⟩ := hL_mem v
      exact ⟨τ, funext fun i ↦ funext fun j ↦ by
        simpa [Matrix.of_apply, Matrix.map_apply] using (congrFun (congrFun hτ i) j).symm⟩
  obtain ⟨E, hfinE, wAll, πAll, AAll, htri⟩ := exists_triangular_basis_family w₀ hN (fun _ ↦ hL_li)
    (fun _ ↦ hL_fin) (fun _ ↦ hc) hQ_pos hy_li hy_mono
  let _ : NumberField E := numberField_of_finiteDimensional (K := K) (E := E)
  have hcard_lt : Fintype.card (Equiv.Perm (Fin N)) * (m - 1) < Fintype.card (Fin m') := by
    simpa only [Fintype.card_perm, Fintype.card_fin] using hm'
  obtain ⟨π₀, hπ₀_card⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card πAll hcard_lt
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq
    ((Nat.sub_add_cancel hm).symm.trans_le (Nat.succ_le_of_lt hπ₀_card))
  let idx : Fin m ↪o Fin m' := S.orderEmbOfFin hS_card
  have hπ_idx (h : Fin m) : πAll (idx h) = π₀ :=
    (Finset.mem_filter.mp (hS_sub (Finset.orderEmbOfFin_mem S hS_card h))).2
  have hratio_ge1 : (1 : ℝ) ≤ 2 / σ := (one_le_div hσ_pos).mpr (by linarith)
  have hq_nn (r : Fin m') : 0 ≤ Real.log (Q r) := zero_le_one.trans (hq₀_ge1.trans (hQ0 r))
  have hlac_lt (a b : Fin m') (hab : a < b) : (2 / σ) * Real.log (Q a) ≤ Real.log (Q b) := by
    have hstep : ∀ k : ℕ, (hk : a.val + k + 1 < m') →
        (2 / σ) * Real.log (Q a) ≤ Real.log (Q ⟨a.val + k + 1, hk⟩) := by
      intro k; induction k with
      | zero => intro hk; simpa [Fin.eta] using hQlac ⟨a.val, by omega⟩
      | succ k ih =>
        intro hk
        exact ((ih (by omega)).trans (le_mul_of_one_le_left (hq_nn _) hratio_ge1)).trans
          (hQlac ⟨a.val + k + 1, by omega⟩)
    have hk_eq : a.val + (b.val - a.val - 1) + 1 = b.val := by have : a.val < b.val := hab; omega
    simpa [Fin.ext_iff, hk_eq] using hstep (b.val - a.val - 1) (by rw [hk_eq]; exact b.isLt)
  let zE : Fin m → Fin N → E := fun h ↦ algebraMap K E ∘ z (idx h)
  have hzE_ne (h : Fin m) : zE h ≠ 0 := fun h0 ↦ hz_ne (idx h) <| funext fun j ↦
    (algebraMap K E).injective (by simpa [zE] using congrFun h0 j)
  have hwzE (h : Fin m) (a : Fin (N - 1)) : wAll (idx h) a ⬝ᵥ zE h = 0 := by
    obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp
      (by rw [← (htri (idx h)).2.1]; exact Submodule.subset_span ⟨a, rfl⟩)
    rw [← hr]; simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
      zE, Function.comp_apply]
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [show ∑ j : Fin N, r b * (algebraMap K E) (y (idx h) b j) * (algebraMap K E) (z (idx h) j) =
      r b * algebraMap K E (y (idx h) b ⬝ᵥ z (idx h)) by
        rw [dotProduct, map_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, mul_assoc],
      hyz (idx h) b, map_zero, mul_zero]
  have hzE_ht (h : Fin m) :
      c_lo * Real.log (Q (idx h)) ≤ Height.logHeight (zE h) / (Module.finrank ℚ E : ℝ) := by
    have hdeg_mul : (Module.finrank ℚ E : ℝ) = (Module.finrank ℚ K : ℝ) * (Module.finrank K E : ℝ)
      := by exact_mod_cast (Module.finrank_mul_finrank ℚ K E).symm
    have hKE_pos : (0 : ℝ) < (Module.finrank K E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
    rw [show Height.logHeight (zE h) / (Module.finrank ℚ E : ℝ) =
      Height.logHeight (z (idx h)) / (Module.finrank ℚ K : ℝ) by
        dsimp only [zE]; rw [NumberField.logHeight_algebraMap, hdeg_mul,
          mul_comm (Module.finrank K E : ℝ), mul_div_mul_right _ _ hKE_pos.ne']]
    exact hz_ht (idx h)
  have hAbd : (1 : ℝ) ≤ ((10 * N : ℕ) : ℝ) ^ (N ^ 2) :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ 10 * N by omega))
  exact not_exists_lacunary_topGap_fixedPerm (E := E) w₀ hm hN hT₀ hH₀ hB_nn hε_gap hc_lo
    hδ_nn hδ_le hη_pos hηd_pos hηd_half hε₀_pos hε₀_le1 herr_le hprob hσ_pos hσ_half hσ_eps
    hAbd hq₀_ge1 hq₀_roth hq₀_tail
    G_mat hG_det hG_inv_bound hL_mem hc hc_sum hc_abs ha_box ha_sum
    (fun h ↦ Q (idx h)) (fun h a ↦ twistedHeight L c (Q (idx h)) (y (idx h) a))
    (fun h ↦ wAll (idx h)) zE π₀ (fun h ↦ AAll (idx h)) (fun h ↦ hQ_pos (idx h))
    (fun h ↦ hQ0 (idx h)) (fun h ↦ hlac_lt (idx ⟨h.val, by omega⟩) (idx ⟨h.val + 1, by omega⟩)
      (idx.strictMono (show (⟨h.val, by omega⟩ : Fin m) < ⟨h.val + 1, by omega⟩ from
        Nat.lt_succ_self h.val)))
    (fun h a ↦ twistedHeight_pos (hQ_pos (idx h)) hL_li ((hy_li (idx h)).ne_zero a))
    (fun h ↦ hy_mono (idx h)) (fun h a ↦ hcube (idx h) a) (fun h ↦ (htri (idx h)).1)
    hzE_ne hwzE hzE_ht (fun h ↦ (htri (idx h)).2.2.1) (fun h ↦ (htri (idx h)).2.2.2.1)
    (fun h ↦ (htri (idx h)).2.2.2.2.1) (fun h ↦ (htri (idx h)).2.2.2.2.2.1)
    (fun h a u hu i ↦ by have hab := (htri (idx h)).2.2.2.2.2.2 a u hu i; rwa [hπ_idx h] at hab)

end MainContradiction

end PaperLib.NumberTheory.DiophantineApproximation
