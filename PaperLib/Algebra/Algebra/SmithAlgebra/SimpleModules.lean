/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Algebra.SmithAlgebra.Center
public import PaperLib.Algebra.Algebra.SmithAlgebra.Verma
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.SimpleModule.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Lagrange

/-!
# Smith Algebras: Verma Submodules, Unique Simple Quotients, and Finite-Dimensional Simple Modules

Over fields of characteristic zero, this module establishes the weight-space splitting of submodules
of `VermaModule k g lam`, classifies all submodules via `vermaRootSet` and `xShiftSubmodule`,
constructs the unique maximal proper submodule `VermaModule.maxSubmodule` and unique simple quotient
`SimpleQuotient k g lam`, proves isomorphism classification
`SimpleQuotient k g lam ≃ₗ SimpleQuotient k g mu ↔ lam = mu`, classifies all finite-dimensional
simple left `SmithAlgebra k g`-modules over algebraically closed fields of characteristic zero,
and verifies the complex $\mathfrak{sl}_2$ specialization benchmark.

## Main definitions

* `PaperLib.Algebra.SmithAlgebra.VermaModule.weightSupport`,
  `PaperLib.Algebra.SmithAlgebra.vermaRootSet`,
  `PaperLib.Algebra.SmithAlgebra.xShiftSubmodule`: weight support, positive integer root gaps,
  and shifted submodules of `VermaModule k g lam`.
* `PaperLib.Algebra.SmithAlgebra.VermaModule.maxSubmodule`,
  `PaperLib.Algebra.SmithAlgebra.SimpleQuotient`,
  `PaperLib.Algebra.SmithAlgebra.SimpleQuotient.highestWeightVector`: unique maximal proper
  submodule and unique simple quotient of `VermaModule k g lam`.
* `PaperLib.Algebra.SmithAlgebra.sl2Potential`: explicit normalized potential for the
  $\mathfrak{sl}_2$ specialization `g = Polynomial.X`.

## Main results

* `PaperLib.Algebra.SmithAlgebra.VermaModule.x_pow_smul_mem_of_mem_submodule`,
  `PaperLib.Algebra.SmithAlgebra.VermaModule.mem_submodule_iff_forall_repr`,
  `PaperLib.Algebra.SmithAlgebra.VermaModule.restrictScalars_submodule_eq_span`: weight-space
  decomposition of submodules of `VermaModule k g lam`.
* `PaperLib.Algebra.SmithAlgebra.mem_xShiftSubmodule_iff_of_mem_vermaRootSet`,
  `PaperLib.Algebra.SmithAlgebra.VermaModule.eq_xShiftSubmodule_of_ne_bot_of_ne_top`: explicit
  classification of proper nonzero submodules via positive integer root gaps
  `u(λ) - u(λ - j) = 0`.
* `PaperLib.Algebra.SmithAlgebra.VermaModule.isCoatom_maxSubmodule`,
  `PaperLib.Algebra.SmithAlgebra.VermaModule.eq_maxSubmodule_of_isCoatom`,
  `PaperLib.Algebra.SmithAlgebra.VermaModule.existsUnique_isCoatom_vermaModule`,
  `PaperLib.Algebra.SmithAlgebra.SimpleQuotient.instModuleFiniteSmithAlgebra`,
  `PaperLib.Algebra.SmithAlgebra.isSimpleModule_simpleQuotient`,
  `PaperLib.Algebra.SmithAlgebra.isSimpleModule_quotient_iff_eq_maxSubmodule`,
  `PaperLib.Algebra.SmithAlgebra.VermaModule.maxSubmodule_eq_xShiftSubmodule`,
  `PaperLib.Algebra.SmithAlgebra.finrank_simpleQuotient`,
  `PaperLib.Algebra.SmithAlgebra.VermaModule.maxSubmodule_eq_bot`,
  `PaperLib.Algebra.SmithAlgebra.VermaModule.isSimpleModule_vermaModule`,
  `PaperLib.Algebra.SmithAlgebra.not_module_finite_simpleQuotient`,
  `PaperLib.Algebra.SmithAlgebra.SimpleQuotient.y_smul_eq_zero_iff`,
  `PaperLib.Algebra.SmithAlgebra.simpleQuotient_nonempty_linearEquiv_iff`: unique maximal
  submodule, simple quotient, dimension dichotomy, and isomorphism classification.
* `PaperLib.Algebra.SmithAlgebra.existsUnique_simpleQuotient_of_isSimpleModule_of_finite`,
  `PaperLib.Algebra.SmithAlgebra.existsUnique_simpleQuotient_iso_xShift_of_finite`: classification
  of finite-dimensional simple left `SmithAlgebra k g`-modules over an algebraically closed field
  of characteristic zero.
* `PaperLib.Algebra.SmithAlgebra.delta_sl2Potential`,
  `PaperLib.Algebra.SmithAlgebra.sl2Potential_eq_potential`,
  `PaperLib.Algebra.SmithAlgebra.sl2Potential_eval_sub`,
  `PaperLib.Algebra.SmithAlgebra.mem_vermaRootSet_sl2_iff`,
  `PaperLib.Algebra.SmithAlgebra.finrank_simpleQuotient_sl2`,
  `PaperLib.Algebra.SmithAlgebra.finrank_simpleQuotient_sl2_one`,
  `PaperLib.Algebra.SmithAlgebra.not_module_finite_simpleQuotient_sl2_one_third`: complex
  $\mathfrak{sl}_2$ Verma specialization benchmark.

## References

* S. P. Smith, *A class of algebras similar to the enveloping algebra of $\mathfrak{sl}(2)$*,
  Trans. Amer. Math. Soc. **322** (1990), no. 1, 285–314, DOI:10.2307/2001532.
* J. E. Humphreys, *Representations of Semisimple Lie Algebras in the BGG Category $\mathcal{O}$*,
  Graduate Studies in Mathematics 94, AMS (2008), DOI:10.1090/gsm/094.
* J. Dixmier, *Enveloping Algebras*, Graduate Studies in Mathematics 11, AMS (1996),
  DOI:10.1090/gsm/011.
* Vyacheslav Futorny, Samuel A. Lopes, Eduardo M. Mendonça, *Representations of Smith algebras
  which are free over the Cartan subalgebra*, arXiv:2308.07881 (2023) (source licensed under CC
  BY 4.0).

## Tags

Smith algebra, Verma module, simple module, highest weight classification
-/

public section

noncomputable section

open Polynomial

namespace PaperLib.Algebra.SmithAlgebra

/-! ### 1. Weight-space decomposition and submodules of Verma modules -/

section VermaDefsField

variable {k : Type*} [Field k] {g : k[X]} {lam : k}

/-- Weight support `S(N) = {n : ℕ | x ^ n • v_λ ∈ N}` of a submodule of `VermaModule k g lam`. -/
@[expose] def VermaModule.weightSupport
    (N : Submodule (SmithAlgebra k g) (VermaModule k g lam)) : Set ℕ :=
  {n : ℕ | x k g ^ n • VermaModule.highestWeightVector k g lam ∈ N}

/-- Definitional characterization of `VermaModule.weightSupport`. -/
theorem VermaModule.weightSupport_def
    (N : Submodule (SmithAlgebra k g) (VermaModule k g lam)) :
    VermaModule.weightSupport N =
      {n : ℕ | x k g ^ n • VermaModule.highestWeightVector k g lam ∈ N} :=
  rfl

/-- Membership characterization for `VermaModule.weightSupport`. -/
@[simp, grind =]
theorem VermaModule.mem_weightSupport_iff
    (N : Submodule (SmithAlgebra k g) (VermaModule k g lam)) (n : ℕ) :
    n ∈ VermaModule.weightSupport N ↔
      x k g ^ n • VermaModule.highestWeightVector k g lam ∈ N :=
  Iff.rfl

/-- Set of positive integer root gaps `J(λ) = {j ≥ 1 | u(λ) - u(λ - j) = 0}`. -/
@[expose] def vermaRootSet (u : k[X]) (lam : k) : Set ℕ :=
  {j : ℕ | 1 ≤ j ∧ u.eval lam - u.eval (lam - (j : k)) = 0}

/-- Definitional characterization of `vermaRootSet`. -/
theorem vermaRootSet_def (u : k[X]) (lam : k) :
    vermaRootSet u lam = {j : ℕ | 1 ≤ j ∧ u.eval lam - u.eval (lam - (j : k)) = 0} :=
  rfl

/-- Membership characterization for `vermaRootSet`. -/
@[simp, grind =]
theorem mem_vermaRootSet_iff (u : k[X]) (lam : k) (j : ℕ) :
    j ∈ vermaRootSet u lam ↔ 1 ≤ j ∧ u.eval lam - u.eval (lam - (j : k)) = 0 :=
  Iff.rfl

/-- Submodule `xShiftSubmodule R g lam j` generated by `x ^ j • v_λ`. -/
@[expose] def xShiftSubmodule (R : Type*) [CommRing R] (g : R[X]) (lam : R) (j : ℕ) :
    Submodule (SmithAlgebra R g) (VermaModule R g lam) :=
  Submodule.span (SmithAlgebra R g) {x R g ^ j • VermaModule.highestWeightVector R g lam}

/-- Definitional characterization of `xShiftSubmodule`. -/
theorem xShiftSubmodule_def (R : Type*) [CommRing R] (g : R[X]) (lam : R) (j : ℕ) :
    xShiftSubmodule R g lam j =
      Submodule.span (SmithAlgebra R g) {x R g ^ j • VermaModule.highestWeightVector R g lam} :=
  rfl

/-- Shifting a submodule up by `x`: for any `n ≥ j`, `x ^ j • v_λ ∈ N` implies
`x ^ n • v_λ ∈ N`. -/
theorem VermaModule.x_pow_smul_mem_of_le
    {N : Submodule (SmithAlgebra k g) (VermaModule k g lam)} {j n : ℕ}
    (hj : x k g ^ j • highestWeightVector k g lam ∈ N) (hjn : j ≤ n) :
    x k g ^ n • highestWeightVector k g lam ∈ N := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjn
  rw [add_comm, pow_add, mul_smul]
  exact N.smul_mem _ hj

end VermaDefsField

section VermaRepr

variable {k : Type*} [Field k] {g : k[X]} {lam : k}

private lemma smul_base_smul_comm {R A M : Type*} [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (s : A) (c : R) (v : M) : s • (c • v) = c • (s • v) := by
  rw [← algebraMap_smul A c v, ← algebraMap_smul A c (s • v), smul_smul, smul_smul,
    Algebra.commutes]

private lemma map_base_smul {R A M N : Type*} [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    (f : M ≃ₗ[A] N) (c : R) (v : M) : f (c • v) = c • f v := by
  rw [← algebraMap_smul A c v, f.map_smul, algebraMap_smul]

private lemma sum_pbwBasis_repr (w : VermaModule k g lam) :
    ∑ m ∈ ((VermaModule.pbwBasis k g lam).repr w).support,
      ((VermaModule.pbwBasis k g lam).repr w m) • VermaModule.pbwBasis k g lam m = w := by
  have h := (VermaModule.pbwBasis k g lam).linearCombination_repr w
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
  exact h

private lemma pbwBasis_repr_x_smul (w : VermaModule k g lam) (n : ℕ) :
    (VermaModule.pbwBasis k g lam).repr (x k g • w) n =
      if n = 0 then 0 else (VermaModule.pbwBasis k g lam).repr w (n - 1) := by
  conv_lhs => rw [← sum_pbwBasis_repr w]
  rw [Finset.smul_sum, map_sum, sum_apply]
  have hterm : ∀ m ∈ ((VermaModule.pbwBasis k g lam).repr w).support,
      ((VermaModule.pbwBasis k g lam).repr
        (x k g • ((VermaModule.pbwBasis k g lam).repr w m •
          VermaModule.pbwBasis k g lam m))) n =
      if m + 1 = n then (VermaModule.pbwBasis k g lam).repr w m else 0 := by
    intro m _
    have hmv : x k g • VermaModule.pbwBasis k g lam m = VermaModule.pbwBasis k g lam (m + 1) := by
      simp [VermaModule.pbwBasis_apply, ← mul_smul, ← pow_succ']
    rw [smul_base_smul_comm, hmv, map_smul, smul_apply, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp only [eq_comm (a := n)]
  rw [Finset.sum_congr rfl hterm]
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      Nat.add_right_cancel_iff]
    by_cases hn : n ∈ ((VermaModule.pbwBasis k g lam).repr w).support
    · rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h ↦ (h hn).elim)]
    · simp only [Finset.sum_ite_eq', hn, ↓reduceIte]
      exact (Finsupp.notMem_support_iff.mp hn).symm

private lemma pbwBasis_repr_h_smul (w : VermaModule k g lam) (n : ℕ) :
    (VermaModule.pbwBasis k g lam).repr (h k g • w) n =
      (lam - (n : k)) * (VermaModule.pbwBasis k g lam).repr w n := by
  conv_lhs => rw [← sum_pbwBasis_repr w]
  rw [Finset.smul_sum, map_sum, sum_apply]
  have hterm : ∀ m ∈ ((VermaModule.pbwBasis k g lam).repr w).support,
      ((VermaModule.pbwBasis k g lam).repr
        (h k g • ((VermaModule.pbwBasis k g lam).repr w m •
          VermaModule.pbwBasis k g lam m))) n =
      if m = n then (lam - (m : k)) * (VermaModule.pbwBasis k g lam).repr w m else 0 := by
    intro m _
    have hmv : h k g • VermaModule.pbwBasis k g lam m =
        (lam - (m : k)) • VermaModule.pbwBasis k g lam m := by
      rw [VermaModule.pbwBasis_apply, VermaModule.h_smul_x_pow_highestWeightVector]
    rw [smul_base_smul_comm, hmv, map_smul, smul_apply, map_smul, smul_apply,
      Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, smul_eq_mul, mul_ite, mul_one,
      mul_zero, mul_comm ((VermaModule.pbwBasis k g lam).repr w m), ite_mul, zero_mul]
    simp only [eq_comm (a := n)]
  rw [Finset.sum_congr rfl hterm]
  by_cases hn : n ∈ ((VermaModule.pbwBasis k g lam).repr w).support
  · simp [Finset.sum_ite_eq', hn]
  · simp only [Finset.sum_ite_eq', hn, ↓reduceIte, Finsupp.notMem_support_iff.mp hn, mul_zero]

private lemma pbwBasis_repr_y_smul {u : k[X]} (hu : delta k u = g)
    (w : VermaModule k g lam) (r : ℕ) :
    (VermaModule.pbwBasis k g lam).repr (y k g • w) r =
      (u.eval (lam - ((r + 1 : ℕ) : k)) - u.eval lam) *
        (VermaModule.pbwBasis k g lam).repr w (r + 1) := by
  conv_lhs => rw [← sum_pbwBasis_repr w]
  rw [Finset.smul_sum, map_sum, sum_apply]
  have hterm : ∀ m ∈ ((VermaModule.pbwBasis k g lam).repr w).support,
      ((VermaModule.pbwBasis k g lam).repr
        (y k g • ((VermaModule.pbwBasis k g lam).repr w m •
          VermaModule.pbwBasis k g lam m))) r =
      if m = r + 1 then
        (u.eval (lam - ((r + 1 : ℕ) : k)) - u.eval lam) *
          (VermaModule.pbwBasis k g lam).repr w (r + 1)
      else 0 := by
    intro m _
    cases m with
    | zero =>
      have hv0 : VermaModule.pbwBasis k g lam 0 = VermaModule.highestWeightVector k g lam := by
        simp [VermaModule.pbwBasis_apply]
      rw [smul_base_smul_comm, hv0, VermaModule.y_smul_highestWeightVector, smul_zero, map_zero,
        zero_apply]
      simp
    | succ m =>
      have hmv : y k g • VermaModule.pbwBasis k g lam (m + 1) =
          (u.eval (lam - ((m + 1 : ℕ) : k)) - u.eval lam) •
            VermaModule.pbwBasis k g lam m := by
        rw [VermaModule.pbwBasis_apply,
          VermaModule.y_smul_x_pow_succ_highestWeightVector_potential lam hu m,
          VermaModule.pbwBasis_apply]
      rw [smul_base_smul_comm, hmv, map_smul, smul_apply, map_smul, smul_apply,
        Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, smul_eq_mul]
      by_cases hmr : m = r
      · subst hmr; simp [mul_comm]
      · simp [hmr, Ne.symm hmr]
  rw [Finset.sum_congr rfl hterm]
  by_cases hr : r + 1 ∈ ((VermaModule.pbwBasis k g lam).repr w).support
  · simp [Finset.sum_ite_eq', hr]
  · simp only [Finset.sum_ite_eq', hr, ↓reduceIte, Finsupp.notMem_support_iff.mp hr, mul_zero]

/-- When `delta k u = g` and `j ∈ vermaRootSet u lam`, `xShiftSubmodule k g lam j` consists exactly
of elements whose PBW coordinates vanish below `j`. -/
theorem mem_xShiftSubmodule_iff_of_mem_vermaRootSet {u : k[X]} (hu : delta k u = g)
    {j : ℕ} (hj : j ∈ vermaRootSet u lam) (w : VermaModule k g lam) :
    w ∈ xShiftSubmodule k g lam j ↔
      ∀ n : ℕ, n < j → (VermaModule.pbwBasis k g lam).repr w n = 0 := by
  let W : Submodule (SmithAlgebra k g) (VermaModule k g lam) :=
    { carrier := {w | ∀ n < j, (VermaModule.pbwBasis k g lam).repr w n = 0}
      zero_mem' := fun n _ ↦ by simp
      add_mem' := fun ha hb n hn ↦ by simp [ha n hn, hb n hn]
      smul_mem' := fun s a ha ↦ by
        induction s using induction_generators k g generalizing a with
        | hx =>
          intro n hn
          rw [pbwBasis_repr_x_smul]
          split_ifs with hn0
          · rfl
          · exact ha (n - 1) (by omega)
        | hy =>
          intro n hn
          rw [pbwBasis_repr_y_smul hu]
          by_cases hnj : n + 1 < j
          · rw [ha (n + 1) hnj, mul_zero]
          · have heq : n + 1 = j := by omega
            have hroot : u.eval (lam - ((n + 1 : ℕ) : k)) - u.eval lam = 0 := by
              have h0 := hj.2
              rw [← heq] at h0
              rwa [← neg_eq_zero, neg_sub] at h0
            rw [hroot, zero_mul]
        | hh =>
          intro n hn
          rw [pbwBasis_repr_h_smul, ha n hn, mul_zero]
        | halg r =>
          intro n hn
          rw [algebraMap_smul, map_smul, smul_apply, ha n hn, smul_zero]
        | hadd s₁ s₂ hs₁ hs₂ =>
          intro n hn
          rw [add_smul, map_add, add_apply, hs₁ a ha n hn, hs₂ a ha n hn, add_zero]
        | hmul s₁ s₂ hs₁ hs₂ =>
          rw [mul_smul]
          exact hs₁ (s₂ • a) (hs₂ a ha) }
  have hgen : x k g ^ j • VermaModule.highestWeightVector k g lam ∈ W := by
    intro n hn
    rw [VermaModule.pbwBasis_repr_x_pow_smul, ite_eq_right_iff.mpr (by omega)]
  have hW_eq : xShiftSubmodule k g lam j = W := by
    refine le_antisymm ?_ ?_
    · rw [xShiftSubmodule_def, Submodule.span_le]
      rintro z rfl
      exact hgen
    · intro z hz
      rw [← sum_pbwBasis_repr z]
      refine Submodule.sum_mem _ fun m hm ↦ ?_
      have hmj : j ≤ m := by
        by_contra hlt
        exact absurd (hz m (Nat.lt_of_not_ge hlt)) (Finsupp.mem_support_iff.mp hm)
      rw [← algebraMap_smul (SmithAlgebra k g)]
      refine (xShiftSubmodule k g lam j).smul_mem _ ?_
      rw [VermaModule.pbwBasis_apply]
      exact VermaModule.x_pow_smul_mem_of_le
        (Submodule.subset_span (Set.mem_singleton _)) hmj
  rw [hW_eq]
  rfl

end VermaRepr

section VermaSimple

variable {k : Type*} [Field k] [CharZero k] {g : k[X]} {lam : k}

namespace VermaModule

/-- Weight-space splitting of submodules over a characteristic-zero field via Lagrange
interpolation: any weight component appearing with nonzero coefficient in `w ∈ N` lies in `N`. -/
theorem x_pow_smul_mem_of_mem_submodule
    (N : Submodule (SmithAlgebra k g) (VermaModule k g lam)) {w : VermaModule k g lam}
    (hw : w ∈ N) {n : ℕ} (hn : (pbwBasis k g lam).repr w n ≠ 0) :
    x k g ^ n • highestWeightVector k g lam ∈ N := by
  let s : Finset ℕ := ((pbwBasis k g lam).repr w).support
  have hns : n ∈ s := Finsupp.mem_support_iff.mpr hn
  let v : ℕ → k := fun m ↦ lam - (m : k)
  have hinj : Set.InjOn v s := fun a _ b _ hab ↦
    Nat.cast_injective (sub_right_inj.mp hab)
  let P : k[X] := Lagrange.basis s v n
  have hw_exp : w = ∑ m ∈ s, ((pbwBasis k g lam).repr w m) •
      (x k g ^ m • highestWeightVector k g lam) := by
    have hsum := sum_pbwBasis_repr w
    simpa only [pbwBasis_apply] using hsum.symm
  have hact : cartanHom k g P • w =
      ((pbwBasis k g lam).repr w n) • (x k g ^ n • highestWeightVector k g lam) := by
    conv_lhs => rw [hw_exp]
    rw [Finset.smul_sum, Finset.sum_eq_single n]
    · rw [smul_base_smul_comm, cartanHom_smul_x_pow_highestWeightVector]
      change ((pbwBasis k g lam).repr w n) • P.eval (v n) •
        (x k g ^ n • highestWeightVector k g lam) = _
      rw [Lagrange.eval_basis_self hinj hns, one_smul]
    · intro m hm hmn
      rw [smul_base_smul_comm, cartanHom_smul_x_pow_highestWeightVector]
      change ((pbwBasis k g lam).repr w m) • P.eval (v m) •
        (x k g ^ m • highestWeightVector k g lam) = 0
      rw [Lagrange.eval_basis_of_ne hmn.symm hm, zero_smul, smul_zero]
    · exact fun hn_not ↦ (hn_not hns).elim
  have hmem : cartanHom k g P • w ∈ N := N.smul_mem (cartanHom k g P) hw
  rw [hact, ← algebraMap_smul (SmithAlgebra k g)] at hmem
  have hinv := N.smul_mem (algebraMap k (SmithAlgebra k g) ((pbwBasis k g lam).repr w n)⁻¹) hmem
  rwa [smul_smul, ← map_mul, inv_mul_cancel₀ hn, map_one, one_smul] at hinv

/-- Membership in a submodule `N` is equivalent to every nonzero PBW coordinate belonging to
`weightSupport N`. -/
theorem mem_submodule_iff_forall_repr
    (N : Submodule (SmithAlgebra k g) (VermaModule k g lam)) (w : VermaModule k g lam) :
    w ∈ N ↔ ∀ n : ℕ, (pbwBasis k g lam).repr w n ≠ 0 → n ∈ weightSupport N := by
  refine ⟨fun hw n hn ↦ x_pow_smul_mem_of_mem_submodule N hw hn, fun h ↦ ?_⟩
  rw [← sum_pbwBasis_repr w]
  refine Submodule.sum_mem N fun n hn ↦ ?_
  rw [← algebraMap_smul (SmithAlgebra k g)]
  refine N.smul_mem _ ?_
  rw [pbwBasis_apply]
  exact h n (Finsupp.mem_support_iff.mp hn)

/-- Over `k`, every `SmithAlgebra k g`-submodule `N ⊆ V(λ)` equals the `k`-span of its weight
vectors `{x ^ n • v_λ | n ∈ weightSupport N}`. -/
theorem restrictScalars_submodule_eq_span
    (N : Submodule (SmithAlgebra k g) (VermaModule k g lam)) :
    N.restrictScalars k = Submodule.span k
      {w : VermaModule k g lam | ∃ n ∈ weightSupport N,
        w = x k g ^ n • highestWeightVector k g lam} := by
  refine le_antisymm ?_ ?_
  · intro w hw
    change w ∈ N at hw
    rw [← sum_pbwBasis_repr w]
    refine Submodule.sum_mem _ fun n hn ↦ ?_
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨n, x_pow_smul_mem_of_mem_submodule N hw (Finsupp.mem_support_iff.mp hn),
      pbwBasis_apply k g lam n⟩
  · refine Submodule.span_le.mpr ?_
    rintro w ⟨n, hn, rfl⟩
    exact hn

end VermaModule

/-- Every proper submodule of `VermaModule k g lam` avoids `highestWeightVector k g lam`, hence has
vanishing `0`-th PBW coordinate. -/
theorem VermaModule.pbwBasis_repr_zero_eq_zero_of_ne_top
    {N : Submodule (SmithAlgebra k g) (VermaModule k g lam)} (hN : N ≠ ⊤)
    {w : VermaModule k g lam} (hw : w ∈ N) :
    (pbwBasis k g lam).repr w 0 = 0 := by
  by_contra h0
  have hv : highestWeightVector k g lam ∈ N := by
    simpa only [pow_zero, one_smul] using x_pow_smul_mem_of_mem_submodule N hw h0
  have htop : N = ⊤ := Submodule.eq_top_iff'.mpr fun z ↦ by
    have hz : z ∈ Submodule.span (SmithAlgebra k g) {highestWeightVector k g lam} := by
      rw [submodule_span_highestWeightVector]
      trivial
    exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv) hz
  exact hN htop

/-- When `delta k u = g`, every proper nonzero submodule `N` of `VermaModule k g lam` has the form
`xShiftSubmodule k g lam j` for `j = sInf (weightSupport N) ∈ vermaRootSet u lam`. -/
theorem VermaModule.eq_xShiftSubmodule_of_ne_bot_of_ne_top {u : k[X]} (hu : delta k u = g)
    {N : Submodule (SmithAlgebra k g) (VermaModule k g lam)} (hbot : N ≠ ⊥) (htop : N ≠ ⊤) :
    sInf (weightSupport N) ∈ vermaRootSet u lam ∧
      N = xShiftSubmodule k g lam (sInf (weightSupport N)) := by
  have hne : (weightSupport N).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    refine hbot (eq_bot_iff.mpr fun w hw ↦ ?_)
    rw [← sum_pbwBasis_repr w]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hemp_mem : n ∈ weightSupport N :=
      x_pow_smul_mem_of_mem_submodule N hw (Finsupp.mem_support_iff.mp hn)
    rw [hemp] at hemp_mem
    exact hemp_mem.elim
  set j := sInf (weightSupport N)
  have hj_mem : j ∈ weightSupport N := Nat.sInf_mem hne
  have hj_le : ∀ m ∈ weightSupport N, j ≤ m := fun _ hm ↦ Nat.sInf_le hm
  have h0 : 0 ∉ weightSupport N := fun h0_mem ↦
    one_ne_zero <| by
      have hr := pbwBasis_repr_zero_eq_zero_of_ne_top htop h0_mem
      simp only [pow_zero, one_smul] at hr
      have hv0 : highestWeightVector k g lam = pbwBasis k g lam 0 := by simp [pbwBasis_apply]
      rw [hv0, Module.Basis.repr_self, Finsupp.single_eq_same] at hr
      exact hr
  have hj1 : 1 ≤ j := by
    by_contra hj0
    exact h0 ((by omega : j = 0) ▸ hj_mem)
  obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hj1)
  have hj'_add : j = j' + 1 := hj'
  have hy_mem : y k g • (x k g ^ (j' + 1) • highestWeightVector k g lam) ∈ N :=
    N.smul_mem (y k g) (by rwa [← hj'_add])
  rw [y_smul_x_pow_succ_highestWeightVector_potential lam hu j',
    ← algebraMap_smul (SmithAlgebra k g)] at hy_mem
  have hroot : u.eval lam - u.eval (lam - (j : k)) = 0 := by
    by_contra hc
    have hne_c : u.eval (lam - ((j' + 1 : ℕ) : k)) - u.eval lam ≠ 0 := by
      intro hz
      exact hc (by rw [hj'_add, ← neg_eq_zero, neg_sub]; exact hz)
    have hinv := N.smul_mem (algebraMap k (SmithAlgebra k g)
      (u.eval (lam - ((j' + 1 : ℕ) : k)) - u.eval lam)⁻¹) hy_mem
    rw [smul_smul, ← map_mul, inv_mul_cancel₀ hne_c, map_one, one_smul] at hinv
    have hle := hj_le j' hinv
    omega
  have hj_root : j ∈ vermaRootSet u lam := ⟨hj1, hroot⟩
  refine ⟨hj_root, ?_⟩
  rw [SetLike.ext_iff]
  intro w
  rw [mem_xShiftSubmodule_iff_of_mem_vermaRootSet hu hj_root, mem_submodule_iff_forall_repr]
  constructor
  · intro hw n hnj
    by_contra hwn
    have hle := hj_le n (hw n hwn)
    omega
  · intro hw n hwn
    refine x_pow_smul_mem_of_le hj_mem ?_
    by_contra hlt
    exact hwn (hw n (Nat.lt_of_not_ge hlt))

end VermaSimple

/-! ### 2. Unique maximal submodule and simple quotient `L(λ)` -/

/-- Unique maximal proper submodule `M_max(λ) = sSup {N | N ≠ ⊤}` of `VermaModule k g lam`. -/
@[expose] def VermaModule.maxSubmodule (k : Type*) [Field k] (g : k[X]) (lam : k) :
    Submodule (SmithAlgebra k g) (VermaModule k g lam) :=
  sSup {N : Submodule (SmithAlgebra k g) (VermaModule k g lam) | N ≠ ⊤}

/-- Definitional characterization of `VermaModule.maxSubmodule`. -/
theorem VermaModule.maxSubmodule_def (k : Type*) [Field k] (g : k[X]) (lam : k) :
    VermaModule.maxSubmodule k g lam =
      sSup {N : Submodule (SmithAlgebra k g) (VermaModule k g lam) | N ≠ ⊤} :=
  rfl

/-- Every proper submodule of `VermaModule k g lam` is contained in `maxSubmodule k g lam`. -/
theorem VermaModule.le_maxSubmodule_of_ne_top {k : Type*} [Field k] {g : k[X]} {lam : k}
    {N : Submodule (SmithAlgebra k g) (VermaModule k g lam)} (hN : N ≠ ⊤) :
    N ≤ maxSubmodule k g lam :=
  le_sSup hN

section VermaSimpleQuot

variable {k : Type*} [Field k] [CharZero k] {g : k[X]} {lam : k}

/-- Every vector in `VermaModule.maxSubmodule k g lam` has vanishing `0`-th PBW coordinate. -/
theorem VermaModule.pbwBasis_repr_zero_eq_zero_of_mem_maxSubmodule
    {w : VermaModule k g lam} (hw : w ∈ maxSubmodule k g lam) :
    (pbwBasis k g lam).repr w 0 = 0 := by
  let K0 : Submodule k (VermaModule k g lam) := LinearMap.ker ((pbwBasis k g lam).coord 0)
  have hle : (maxSubmodule k g lam).toAddSubmonoid ≤ K0.toAddSubmonoid := by
    rw [maxSubmodule_def, Submodule.toAddSubmonoid_sSup]
    refine sSup_le fun A ⟨N, hN, hNA⟩ ↦ hNA ▸ fun z hz ↦ ?_
    exact pbwBasis_repr_zero_eq_zero_of_ne_top hN hz
  exact hle hw

/-- `highestWeightVector k g lam` does not belong to `maxSubmodule k g lam`. -/
theorem VermaModule.highestWeightVector_notMem_maxSubmodule :
    highestWeightVector k g lam ∉ maxSubmodule k g lam := by
  intro hmem
  have h0 := pbwBasis_repr_zero_eq_zero_of_mem_maxSubmodule hmem
  have hv0 : highestWeightVector k g lam = pbwBasis k g lam 0 := by simp [pbwBasis_apply]
  rw [hv0, Module.Basis.repr_self, Finsupp.single_eq_same] at h0
  exact one_ne_zero h0

/-- `maxSubmodule k g lam` is a proper submodule of `VermaModule k g lam`. -/
theorem VermaModule.maxSubmodule_ne_top :
    maxSubmodule k g lam ≠ ⊤ :=
  fun htop ↦ highestWeightVector_notMem_maxSubmodule (htop ▸ Submodule.mem_top)

/-- `maxSubmodule k g lam` is a maximal proper submodule (`IsCoatom`) of `VermaModule k g lam`. -/
theorem VermaModule.isCoatom_maxSubmodule : IsCoatom (maxSubmodule k g lam) :=
  ⟨maxSubmodule_ne_top, fun _ hgt ↦
    by_contra fun hne ↦ hgt.not_ge (le_maxSubmodule_of_ne_top hne)⟩

/-- Any maximal proper submodule (`IsCoatom`) of `V(λ)` equals `maxSubmodule k g lam`. -/
theorem VermaModule.eq_maxSubmodule_of_isCoatom
    {N : Submodule (SmithAlgebra k g) (VermaModule k g lam)} (hN : IsCoatom N) :
    N = maxSubmodule k g lam := by
  refine le_antisymm (le_maxSubmodule_of_ne_top hN.1) ?_
  by_contra hnot
  have hlt : N < maxSubmodule k g lam :=
    lt_of_le_of_ne (le_maxSubmodule_of_ne_top hN.1) fun heq ↦ hnot heq.ge
  exact maxSubmodule_ne_top (hN.2 _ hlt)

/-- `maxSubmodule k g lam` is the unique maximal proper submodule (`IsCoatom`) of `V(λ)`. -/
theorem VermaModule.existsUnique_isCoatom_vermaModule :
    ∃! N : Submodule (SmithAlgebra k g) (VermaModule k g lam), IsCoatom N :=
  ⟨maxSubmodule k g lam, isCoatom_maxSubmodule, fun _ hN ↦ eq_maxSubmodule_of_isCoatom hN⟩

end VermaSimpleQuot

/-- Unique simple quotient module `L(λ) = V(λ) / M_max(λ)` of `VermaModule k g lam`. -/
@[expose] def SimpleQuotient (k : Type*) [Field k] (g : k[X]) (lam : k) : Type _ :=
  VermaModule k g lam ⧸ VermaModule.maxSubmodule k g lam

namespace SimpleQuotient

noncomputable instance instAddCommGroup (k : Type*) [Field k] (g : k[X]) (lam : k) :
    AddCommGroup (SimpleQuotient k g lam) :=
  inferInstanceAs (AddCommGroup (VermaModule k g lam ⧸ VermaModule.maxSubmodule k g lam))

noncomputable instance instModuleSmithAlgebra (k : Type*) [Field k] (g : k[X])
    (lam : k) :
    Module (SmithAlgebra k g) (SimpleQuotient k g lam) :=
  inferInstanceAs
    (Module (SmithAlgebra k g) (VermaModule k g lam ⧸ VermaModule.maxSubmodule k g lam))

noncomputable instance instModuleBase (k : Type*) [Field k] (g : k[X]) (lam : k) :
    Module k (SimpleQuotient k g lam) :=
  inferInstanceAs (Module k (VermaModule k g lam ⧸ VermaModule.maxSubmodule k g lam))

noncomputable instance instIsScalarTower (k : Type*) [Field k] (g : k[X])
    (lam : k) :
    IsScalarTower k (SmithAlgebra k g) (SimpleQuotient k g lam) :=
  inferInstanceAs
    (IsScalarTower k (SmithAlgebra k g) (VermaModule k g lam ⧸ VermaModule.maxSubmodule k g lam))

section SimpleQuotientOps

variable {k : Type*} [Field k] {g : k[X]} {lam : k}

/-- Canonical quotient projection `VermaModule k g lam →ₗ[SmithAlgebra k g] SimpleQuotient k g lam`.
-/
@[expose] def mk : VermaModule k g lam →ₗ[SmithAlgebra k g] SimpleQuotient k g lam :=
  Submodule.mkQ (VermaModule.maxSubmodule k g lam)

/-- Definitional characterization of `SimpleQuotient.mk`. -/
theorem mk_def :
    (mk : VermaModule k g lam →ₗ[SmithAlgebra k g] SimpleQuotient k g lam) =
      Submodule.mkQ (VermaModule.maxSubmodule k g lam) :=
  rfl

/-- Surjectivity of `SimpleQuotient.mk`. -/
theorem mk_surjective :
    Function.Surjective (mk (k := k) (g := g) (lam := lam)) :=
  Submodule.Quotient.mk_surjective (VermaModule.maxSubmodule k g lam)

/-- Vanishing criterion in `SimpleQuotient k g lam`. -/
@[simp, grind =]
theorem mk_eq_zero_iff (v : VermaModule k g lam) :
    mk v = 0 ↔ v ∈ VermaModule.maxSubmodule k g lam :=
  Submodule.Quotient.mk_eq_zero (VermaModule.maxSubmodule k g lam)

end SimpleQuotientOps

/-- `SimpleQuotient k g lam` is finitely generated (cyclic) as a left `SmithAlgebra k g`-module. -/
noncomputable instance instModuleFiniteSmithAlgebra (k : Type*) [Field k] (g : k[X]) (lam : k) :
    Module.Finite (SmithAlgebra k g) (SimpleQuotient k g lam) :=
  Module.Finite.of_surjective (mk (k := k) (g := g) (lam := lam)) mk_surjective

/-- Canonical highest-weight vector `v̄_λ = v_λ + M_max(λ)` in `SimpleQuotient k g lam`. -/
@[expose] def highestWeightVector (k : Type*) [Field k] (g : k[X]) (lam : k) :
    SimpleQuotient k g lam :=
  mk (VermaModule.highestWeightVector k g lam)

section SimpleQuotientHw

variable {k : Type*} [Field k] {g : k[X]} {lam : k}

/-- Definitional characterization of `SimpleQuotient.highestWeightVector`. -/
theorem highestWeightVector_def :
    highestWeightVector k g lam = mk (VermaModule.highestWeightVector k g lam) :=
  rfl

/-- `SimpleQuotient.highestWeightVector` is nonzero over a characteristic-zero field. -/
theorem highestWeightVector_ne_zero [CharZero k] : highestWeightVector k g lam ≠ 0 := by
  rw [highestWeightVector_def, ne_eq, mk_eq_zero_iff]
  exact VermaModule.highestWeightVector_notMem_maxSubmodule

/-- `h` acts on `SimpleQuotient.highestWeightVector` by `lam`. -/
@[simp, grind =]
theorem h_smul_highestWeightVector :
    h k g • highestWeightVector k g lam = lam • highestWeightVector k g lam := by
  rw [highestWeightVector_def, ← map_smul, VermaModule.h_smul_highestWeightVector,
    ← algebraMap_smul (SmithAlgebra k g), map_smul, algebraMap_smul]

/-- `y` annihilates `SimpleQuotient.highestWeightVector`. -/
@[simp, grind =]
theorem y_smul_highestWeightVector :
    y k g • highestWeightVector k g lam = 0 := by
  rw [highestWeightVector_def, ← map_smul, VermaModule.y_smul_highestWeightVector, map_zero]

end SimpleQuotientHw

end SimpleQuotient

section VermaSimpleQuotProps

variable {k : Type*} [Field k] [CharZero k] {g : k[X]} {lam : k}

/-- `SimpleQuotient k g lam` is a simple left `SmithAlgebra k g`-module. -/
instance isSimpleModule_simpleQuotient :
    IsSimpleModule (SmithAlgebra k g) (SimpleQuotient k g lam) :=
  isSimpleModule_iff_isCoatom.mpr VermaModule.isCoatom_maxSubmodule

/-- A quotient `VermaModule k g lam ⧸ N` is simple iff `N = VermaModule.maxSubmodule k g lam`. -/
theorem isSimpleModule_quotient_iff_eq_maxSubmodule
    (N : Submodule (SmithAlgebra k g) (VermaModule k g lam)) :
    IsSimpleModule (SmithAlgebra k g) (VermaModule k g lam ⧸ N) ↔
      N = VermaModule.maxSubmodule k g lam := by
  rw [isSimpleModule_iff_isCoatom]
  exact ⟨VermaModule.eq_maxSubmodule_of_isCoatom, fun hN ↦
    hN ▸ VermaModule.isCoatom_maxSubmodule⟩

/-- When `delta k u = g` and `vermaRootSet u lam` is nonempty,
`maxSubmodule k g lam = xShiftSubmodule k g lam (sInf (vermaRootSet u lam))`. -/
theorem VermaModule.maxSubmodule_eq_xShiftSubmodule {u : k[X]} (hu : delta k u = g)
    (hne : (vermaRootSet u lam).Nonempty) :
    maxSubmodule k g lam = xShiftSubmodule k g lam (sInf (vermaRootSet u lam)) := by
  set j₀ := sInf (vermaRootSet u lam)
  have hj₀ : j₀ ∈ vermaRootSet u lam := Nat.sInf_mem hne
  have hx_ne_top : xShiftSubmodule k g lam j₀ ≠ ⊤ := by
    intro htop
    have hv_mem : highestWeightVector k g lam ∈ xShiftSubmodule k g lam j₀ :=
      htop ▸ Submodule.mem_top
    rw [mem_xShiftSubmodule_iff_of_mem_vermaRootSet hu hj₀] at hv_mem
    have h0 := hv_mem 0 hj₀.1
    have hv0 : highestWeightVector k g lam = pbwBasis k g lam 0 := by simp [pbwBasis_apply]
    rw [hv0, Module.Basis.repr_self, Finsupp.single_eq_same] at h0
    exact one_ne_zero h0
  have hx_le : xShiftSubmodule k g lam j₀ ≤ maxSubmodule k g lam :=
    le_maxSubmodule_of_ne_top hx_ne_top
  have hx_ne_bot : xShiftSubmodule k g lam j₀ ≠ ⊥ := by
    intro hbot
    have hmem : x k g ^ j₀ • highestWeightVector k g lam ∈ xShiftSubmodule k g lam j₀ :=
      Submodule.subset_span (Set.mem_singleton _)
    rw [hbot, Submodule.mem_bot] at hmem
    have hr := congrArg (fun v ↦ (pbwBasis k g lam).repr v j₀) hmem
    rw [← pbwBasis_apply, Module.Basis.repr_self, Finsupp.single_eq_same, map_zero,
      zero_apply] at hr
    exact one_ne_zero hr
  have hmax_ne_bot : maxSubmodule k g lam ≠ ⊥ := by
    intro hbot
    rw [hbot, le_bot_iff] at hx_le
    exact hx_ne_bot hx_le
  obtain ⟨hm_root, hm_eq⟩ :=
    eq_xShiftSubmodule_of_ne_bot_of_ne_top hu hmax_ne_bot maxSubmodule_ne_top
  have hle₁ : j₀ ≤ sInf (weightSupport (maxSubmodule k g lam)) := Nat.sInf_le hm_root
  have hj₀_supp : j₀ ∈ weightSupport (maxSubmodule k g lam) :=
    hx_le (Submodule.subset_span (Set.mem_singleton _))
  have hle₂ : sInf (weightSupport (maxSubmodule k g lam)) ≤ j₀ := Nat.sInf_le hj₀_supp
  rw [hm_eq, Nat.le_antisymm hle₂ hle₁]

private noncomputable def simpleQuotientEquivFin {u : k[X]} (hu : delta k u = g)
    (hne : (vermaRootSet u lam).Nonempty) :
    SimpleQuotient k g lam ≃ₗ[k] (Fin (sInf (vermaRootSet u lam)) → k) := by
  set j₀ := sInf (vermaRootSet u lam)
  have hj₀ : j₀ ∈ vermaRootSet u lam := Nat.sInf_mem hne
  have hmax : VermaModule.maxSubmodule k g lam = xShiftSubmodule k g lam j₀ :=
    VermaModule.maxSubmodule_eq_xShiftSubmodule hu hne
  let proj : VermaModule k g lam →ₗ[k] (Fin j₀ → k) :=
    { toFun := fun v i ↦ (VermaModule.pbwBasis k g lam).repr v i.val
      map_add' := fun a b ↦ by ext i; simp
      map_smul' := fun r a ↦ by ext i; simp }
  have hker : ∀ v ∈ VermaModule.maxSubmodule k g lam, proj v = 0 := by
    intro v hv
    rw [hmax, mem_xShiftSubmodule_iff_of_mem_vermaRootSet hu hj₀] at hv
    ext i
    exact hv i.val i.isLt
  let fwd : SimpleQuotient k g lam →ₗ[k] (Fin j₀ → k) :=
    ((VermaModule.maxSubmodule k g lam).restrictScalars k).liftQ proj hker
  let bwd : (Fin j₀ → k) →ₗ[k] SimpleQuotient k g lam :=
    { toFun := fun c ↦
        SimpleQuotient.mk (∑ i : Fin j₀, c i • VermaModule.pbwBasis k g lam i.val)
      map_add' := fun c d ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
      map_smul' := fun r c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hsum : (∑ i : Fin j₀, (r * c i) • VermaModule.pbwBasis k g lam i.val) =
            r • ∑ i : Fin j₀, c i • VermaModule.pbwBasis k g lam i.val := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul]
        rw [hsum, ← algebraMap_smul (SmithAlgebra k g), map_smul, algebraMap_smul] }
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · refine LinearMap.ext fun c ↦ ?_
    change proj (∑ i : Fin j₀, c i • VermaModule.pbwBasis k g lam i.val) = c
    ext i
    change ((VermaModule.pbwBasis k g lam).repr
      (∑ t : Fin j₀, c t • VermaModule.pbwBasis k g lam t.val)) i.val = c i
    rw [map_sum, sum_apply]
    simp only [map_smul, smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro t _ hti
      rw [ite_eq_right_iff.mpr (fun h ↦ (hti (Fin.ext h.symm)).elim), mul_zero]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  · refine LinearMap.ext fun q ↦ ?_
    obtain ⟨v, rfl⟩ := SimpleQuotient.mk_surjective q
    change SimpleQuotient.mk
      (∑ i : Fin j₀, proj v i • VermaModule.pbwBasis k g lam i.val) = SimpleQuotient.mk v
    rw [← sub_eq_zero, ← map_sub]
    change SimpleQuotient.mk
      ((∑ i : Fin j₀, ((VermaModule.pbwBasis k g lam).repr v i.val) •
        VermaModule.pbwBasis k g lam i.val) - v) = 0
    rw [SimpleQuotient.mk_eq_zero_iff, hmax, mem_xShiftSubmodule_iff_of_mem_vermaRootSet hu hj₀]
    intro n hn
    rw [map_sub, sub_apply, map_sum, sum_apply]
    simp only [map_smul, smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single (⟨n, hn⟩ : Fin j₀)]
    · simp
    · intro t _ htn
      rw [ite_eq_right_iff.mpr (fun h ↦ (htn (Fin.ext h.symm)).elim), mul_zero]
    · intro hmem
      exact (hmem (Finset.mem_univ (⟨n, hn⟩ : Fin j₀))).elim

/-- When `delta k u = g` and `vermaRootSet u lam` is nonempty with minimum `j₀`, the quotient
`SimpleQuotient k g lam` has `k`-dimension `j₀` (and is finite-dimensional). -/
theorem finrank_simpleQuotient {u : k[X]} (hu : delta k u = g)
    (hne : (vermaRootSet u lam).Nonempty) :
    Module.Finite k (SimpleQuotient k g lam) ∧
      Module.finrank k (SimpleQuotient k g lam) = sInf (vermaRootSet u lam) := by
  let e := simpleQuotientEquivFin hu hne
  refine ⟨e.symm.finiteDimensional, ?_⟩
  rw [e.finrank_eq, Module.finrank_fin_fun]

/-- When `delta k u = g` and `vermaRootSet u lam = ∅`, `VermaModule.maxSubmodule k g lam = ⊥`. -/
theorem VermaModule.maxSubmodule_eq_bot {u : k[X]} (hu : delta k u = g)
    (hemp : vermaRootSet u lam = ∅) :
    maxSubmodule k g lam = ⊥ := by
  by_contra hne
  obtain ⟨hr, _⟩ := eq_xShiftSubmodule_of_ne_bot_of_ne_top hu hne maxSubmodule_ne_top
  rw [hemp] at hr
  exact hr

/-- When `delta k u = g` and `vermaRootSet u lam = ∅`, `SimpleQuotient k g lam` is isomorphic to
`VermaModule k g lam` as a `SmithAlgebra k g`-module. -/
noncomputable def simpleQuotientEquivVerma {u : k[X]} (hu : delta k u = g)
    (hemp : vermaRootSet u lam = ∅) :
    SimpleQuotient k g lam ≃ₗ[SmithAlgebra k g] VermaModule k g lam :=
  Submodule.quotEquivOfEqBot (VermaModule.maxSubmodule k g lam)
    (VermaModule.maxSubmodule_eq_bot hu hemp)

/-- When `delta k u = g` and `vermaRootSet u lam = ∅`, `VermaModule k g lam` is simple. -/
theorem VermaModule.isSimpleModule_vermaModule {u : k[X]} (hu : delta k u = g)
    (hemp : vermaRootSet u lam = ∅) :
    IsSimpleModule (SmithAlgebra k g) (VermaModule k g lam) :=
  (simpleQuotientEquivVerma hu hemp).isSimpleModule_iff.mp isSimpleModule_simpleQuotient

/-- When `delta k u = g` and `vermaRootSet u lam = ∅`, `SimpleQuotient k g lam` is
infinite-dimensional over `k`. -/
theorem not_module_finite_simpleQuotient {u : k[X]} (hu : delta k u = g)
    (hemp : vermaRootSet u lam = ∅) :
    ¬ Module.Finite k (SimpleQuotient k g lam) := by
  intro hfin
  let e : SimpleQuotient k g lam ≃ₗ[k] VermaModule k g lam :=
    (simpleQuotientEquivVerma hu hemp).restrictScalars k
  have hfinV : Module.Finite k (VermaModule k g lam) := e.finiteDimensional
  let f : Fin (Module.finrank k (VermaModule k g lam) + 1) → VermaModule k g lam :=
    fun i ↦ VermaModule.pbwBasis k g lam i.val
  have hli : LinearIndependent k f :=
    (VermaModule.pbwBasis k g lam).linearIndependent.comp Fin.val Fin.val_injective
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

/-- Over a characteristic-zero field, the kernel of `y` acting on `SimpleQuotient k g lam` is the
1-dimensional `k`-span of `SimpleQuotient.highestWeightVector k g lam`. -/
theorem SimpleQuotient.y_smul_eq_zero_iff (w : SimpleQuotient k g lam) :
    y k g • w = 0 ↔ w ∈ Submodule.span k {SimpleQuotient.highestWeightVector k g lam} := by
  constructor
  · intro hy
    obtain ⟨v, rfl⟩ := SimpleQuotient.mk_surjective w
    have hmem : y k g • v ∈ VermaModule.maxSubmodule k g lam := by
      rwa [← SimpleQuotient.mk_eq_zero_iff, map_smul]
    set u := potential k g
    have hu : delta k u = g := delta_potential k g
    by_cases hne : (vermaRootSet u lam).Nonempty
    · have hmax : VermaModule.maxSubmodule k g lam =
          xShiftSubmodule k g lam (sInf (vermaRootSet u lam)) :=
        VermaModule.maxSubmodule_eq_xShiftSubmodule hu hne
      have hj₀ : sInf (vermaRootSet u lam) ∈ vermaRootSet u lam := Nat.sInf_mem hne
      rw [hmax, mem_xShiftSubmodule_iff_of_mem_vermaRootSet hu hj₀] at hmem
      have hv_diff : v - ((VermaModule.pbwBasis k g lam).repr v 0) •
          VermaModule.highestWeightVector k g lam ∈ VermaModule.maxSubmodule k g lam := by
        rw [hmax, mem_xShiftSubmodule_iff_of_mem_vermaRootSet hu hj₀]
        intro n hn
        cases n with
        | zero =>
          have hv0 : VermaModule.highestWeightVector k g lam = VermaModule.pbwBasis k g lam 0 := by
            simp [VermaModule.pbwBasis_apply]
          rw [map_sub, sub_apply, map_smul, smul_apply, hv0,
            Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one, sub_self]
        | succ r =>
          have hv0 : VermaModule.highestWeightVector k g lam = VermaModule.pbwBasis k g lam 0 := by
            simp [VermaModule.pbwBasis_apply]
          have hr_mem := hmem r (by omega)
          rw [pbwBasis_repr_y_smul hu] at hr_mem
          have hnz : u.eval (lam - ((r + 1 : ℕ) : k)) - u.eval lam ≠ 0 := by
            intro hz
            have hr_root : r + 1 ∈ vermaRootSet u lam :=
              ⟨Nat.succ_pos r, by rw [← neg_eq_zero, neg_sub]; exact hz⟩
            have hle := Nat.sInf_le hr_root
            omega
          have hv_zero := (mul_eq_zero.mp hr_mem).resolve_left hnz
          rw [map_sub, sub_apply, map_smul, smul_apply, hv0,
            Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right_iff.mpr (by omega),
            smul_zero, sub_zero, hv_zero]
      rw [← SimpleQuotient.mk_eq_zero_iff, map_sub,
        ← algebraMap_smul (SmithAlgebra k g), map_smul, algebraMap_smul, sub_eq_zero] at hv_diff
      rw [hv_diff, ← SimpleQuotient.highestWeightVector_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [VermaModule.maxSubmodule_eq_bot hu hne, Submodule.mem_bot] at hmem
      have hv_zero : ∀ n : ℕ, 1 ≤ n → (VermaModule.pbwBasis k g lam).repr v n = 0 := by
        intro n hn
        obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
        have hr_mem := congrArg (fun z ↦ (VermaModule.pbwBasis k g lam).repr z r) hmem
        rw [map_zero, zero_apply, pbwBasis_repr_y_smul hu] at hr_mem
        have hnz : u.eval (lam - ((r + 1 : ℕ) : k)) - u.eval lam ≠ 0 := by
          intro hz
          have hr_root : r + 1 ∈ vermaRootSet u lam :=
            ⟨Nat.succ_pos r, by rw [← neg_eq_zero, neg_sub]; exact hz⟩
          rw [hne] at hr_root
          exact hr_root
        exact (mul_eq_zero.mp hr_mem).resolve_left hnz
      have hv_eq : v = ((VermaModule.pbwBasis k g lam).repr v 0) •
          VermaModule.highestWeightVector k g lam := by
        apply (VermaModule.pbwBasis k g lam).repr.injective
        ext n
        cases n with
        | zero =>
          have hv0 : VermaModule.highestWeightVector k g lam = VermaModule.pbwBasis k g lam 0 := by
            simp [VermaModule.pbwBasis_apply]
          rw [map_smul, smul_apply, hv0, Module.Basis.repr_self,
            Finsupp.single_eq_same, smul_eq_mul, mul_one]
        | succ r =>
          have hv0 : VermaModule.highestWeightVector k g lam = VermaModule.pbwBasis k g lam 0 := by
            simp [VermaModule.pbwBasis_apply]
          rw [hv_zero (r + 1) (Nat.succ_pos r), map_smul, smul_apply, hv0,
            Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right_iff.mpr (by omega),
            smul_zero]
      rw [hv_eq, ← algebraMap_smul (SmithAlgebra k g), map_smul, algebraMap_smul,
        ← SimpleQuotient.highestWeightVector_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · intro hw
    rw [Submodule.mem_span_singleton] at hw
    rcases hw with ⟨c, rfl⟩
    rw [smul_base_smul_comm, SimpleQuotient.y_smul_highestWeightVector, smul_zero]

/-- Two simple Verma quotients `SimpleQuotient k g lam` and `SimpleQuotient k g mu` are
`SmithAlgebra k g`-linearly isomorphic if and only if `lam = mu`. -/
theorem simpleQuotient_nonempty_linearEquiv_iff (lam mu : k) :
    Nonempty (SimpleQuotient k g lam ≃ₗ[SmithAlgebra k g] SimpleQuotient k g mu) ↔ lam = mu := by
  constructor
  · rintro ⟨Φ⟩
    have hy : y k g • Φ (SimpleQuotient.highestWeightVector k g lam) = 0 := by
      rw [← map_smul, SimpleQuotient.y_smul_highestWeightVector, map_zero]
    rw [SimpleQuotient.y_smul_eq_zero_iff, Submodule.mem_span_singleton] at hy
    rcases hy with ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      intro hzero
      rw [hzero, zero_smul] at hc
      exact SimpleQuotient.highestWeightVector_ne_zero (Φ.injective (by simpa using hc.symm))
    have hh : lam • Φ (SimpleQuotient.highestWeightVector k g lam) =
        mu • Φ (SimpleQuotient.highestWeightVector k g lam) := by
      calc lam • Φ (SimpleQuotient.highestWeightVector k g lam)
          = Φ (lam • SimpleQuotient.highestWeightVector k g lam) :=
            (map_base_smul Φ lam (SimpleQuotient.highestWeightVector k g lam)).symm
        _ = Φ (h k g • SimpleQuotient.highestWeightVector k g lam) := by
            rw [SimpleQuotient.h_smul_highestWeightVector]
        _ = h k g • Φ (SimpleQuotient.highestWeightVector k g lam) := Φ.map_smul _ _
        _ = h k g • (c • SimpleQuotient.highestWeightVector k g mu) := by rw [← hc]
        _ = c • (h k g • SimpleQuotient.highestWeightVector k g mu) :=
            smul_base_smul_comm (h k g) c _
        _ = mu • (c • SimpleQuotient.highestWeightVector k g mu) := by
            rw [SimpleQuotient.h_smul_highestWeightVector, smul_comm]
        _ = mu • Φ (SimpleQuotient.highestWeightVector k g lam) := by rw [hc]
    have hdiff : (lam - mu) • (c • SimpleQuotient.highestWeightVector k g mu) = 0 := by
      rw [sub_smul, hc, hh, ← hc, sub_self]
    have hnz : c • SimpleQuotient.highestWeightVector k g mu ≠ 0 :=
      smul_ne_zero hc0 SimpleQuotient.highestWeightVector_ne_zero
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hnz)
  · rintro rfl
    exact ⟨LinearEquiv.refl (SmithAlgebra k g) (SimpleQuotient k g lam)⟩

end VermaSimpleQuotProps

/-! ### 3. Classification of finite-dimensional simple modules -/

section FiniteSimple

private lemma h_smul_y_pow_eigenvector {k : Type*} [Field k] {g : k[X]}
    {M : Type*} [AddCommGroup M] [Module k M] [Module (SmithAlgebra k g) M]
    [IsScalarTower k (SmithAlgebra k g) M] {lam₀ : k} {w₀ : M}
    (hw₀ : h k g • w₀ = lam₀ • w₀) (m : ℕ) :
    h k g • (y k g ^ m • w₀) = (lam₀ + (m : k)) • (y k g ^ m • w₀) := by
  induction m with
  | zero => simpa using hw₀
  | succ m ih =>
    have hhy : h k g * y k g = y k g * h k g + y k g := by
      calc h k g * y k g = (h k g * y k g - y k g * h k g) + y k g * h k g := by abel
        _ = y k g + y k g * h k g := by rw [h_mul_y_sub_y_mul_h]
        _ = y k g * h k g + y k g := by rw [add_comm]
    rw [pow_succ', mul_smul, ← mul_smul (h k g), hhy, add_smul, mul_smul, ih,
      smul_base_smul_comm]
    have hadd : (lam₀ + ((m + 1 : ℕ) : k)) • (y k g • y k g ^ m • w₀) =
        (lam₀ + (m : k)) • (y k g • y k g ^ m • w₀) + y k g • y k g ^ m • w₀ := by
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, add_smul, one_smul]
    exact hadd.symm

/-- Every finite-dimensional simple left `SmithAlgebra k g`-module over an algebraically closed
field of characteristic zero is isomorphic to `SimpleQuotient k g lam` for a unique `lam : k`. -/
theorem existsUnique_simpleQuotient_of_isSimpleModule_of_finite
    {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {g : k[X]}
    {M : Type*} [AddCommGroup M] [Module k M] [Module (SmithAlgebra k g) M]
    [IsScalarTower k (SmithAlgebra k g) M] [IsSimpleModule (SmithAlgebra k g) M]
    [Module.Finite k M] :
    ∃! lam : k, Nonempty (M ≃ₗ[SmithAlgebra k g] SimpleQuotient k g lam) := by
  classical
  let hOp : Module.End k M :=
    { toFun := fun v ↦ h k g • v
      map_add' := fun a b ↦ smul_add (h k g) a b
      map_smul' := fun c v ↦ by rw [RingHom.id_apply, smul_base_smul_comm] }
  have _ : Nontrivial M := IsSimpleModule.nontrivial (SmithAlgebra k g) M
  obtain ⟨lam₀, hEval⟩ := hOp.exists_eigenvalue
  obtain ⟨w₀, hw₀_eig, hw₀_ne⟩ := hEval.exists_hasEigenvector
  have hw₀ : h k g • w₀ = lam₀ • w₀ := by
    simpa [hOp, Module.End.mem_eigenspace_iff] using hw₀_eig
  have hex_zero : ∃ n : ℕ, y k g ^ n • w₀ = 0 := by
    by_contra hall
    push Not at hall
    let f : Fin (Module.finrank k M + 1) → M := fun i ↦ y k g ^ (i : ℕ) • w₀
    have hli : LinearIndependent k f := by
      refine Module.End.eigenvectors_linearIndependent' hOp
        (fun i : Fin (Module.finrank k M + 1) ↦ lam₀ + (i : k)) ?_ f ?_
      · intro i j hij
        exact Fin.ext (Nat.cast_injective (add_left_cancel hij))
      · intro i
        refine ⟨?_, hall i⟩
        rw [Module.End.mem_eigenspace_iff]
        exact h_smul_y_pow_eigenvector hw₀ i
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hle
    omega
  let n₀ := Nat.find hex_zero
  have hn₀_spec : y k g ^ n₀ • w₀ = 0 := Nat.find_spec hex_zero
  have hn₀_pos : 1 ≤ n₀ := by
    by_contra h0
    have hz : n₀ = 0 := by omega
    rw [hz, pow_zero, one_smul] at hn₀_spec
    exact hw₀_ne hn₀_spec
  let m := n₀ - 1
  have hm_lt : m < n₀ := by omega
  have hm_succ : m + 1 = n₀ := by omega
  set v : M := y k g ^ m • w₀
  have hv_ne : v ≠ 0 := Nat.find_min hex_zero hm_lt
  set lam : k := lam₀ + (m : k)
  have hh_v : h k g • v = algebraMap k (SmithAlgebra k g) lam • v := by
    rw [algebraMap_smul]
    exact h_smul_y_pow_eigenvector hw₀ m
  have hy_v : y k g • v = 0 := by
    rw [← mul_smul, ← pow_succ', hm_succ]
    exact hn₀_spec
  let ψ := VermaModule.lift lam v hh_v hy_v
  have hrange : LinearMap.range ψ = ⊤ := by
    rcases ((isSimpleModule_iff (SmithAlgebra k g) M).mp inferInstance).eq_bot_or_eq_top
        (LinearMap.range ψ) with hbot | htop
    · exfalso
      have hv_range : v ∈ LinearMap.range ψ :=
        ⟨VermaModule.highestWeightVector k g lam,
          VermaModule.lift_highestWeightVector lam v hh_v hy_v⟩
      rw [hbot, Submodule.mem_bot] at hv_range
      exact hv_ne hv_range
    · exact htop
  have hsurj : Function.Surjective ψ := LinearMap.range_eq_top.mp hrange
  let isoKer : (VermaModule k g lam ⧸ LinearMap.ker ψ) ≃ₗ[SmithAlgebra k g] M :=
    ψ.quotKerEquivOfSurjective hsurj
  have hsimpQ : IsSimpleModule (SmithAlgebra k g) (VermaModule k g lam ⧸ LinearMap.ker ψ) :=
    isoKer.isSimpleModule_iff.mpr inferInstance
  have hker : LinearMap.ker ψ = VermaModule.maxSubmodule k g lam :=
    (isSimpleModule_quotient_iff_eq_maxSubmodule (LinearMap.ker ψ)).mp hsimpQ
  let isoM : M ≃ₗ[SmithAlgebra k g] SimpleQuotient k g lam :=
    isoKer.symm.trans (Submodule.quotEquivOfEq (LinearMap.ker ψ)
      (VermaModule.maxSubmodule k g lam) hker)
  refine ⟨lam, ⟨isoM⟩, fun mu ⟨isoMu⟩ ↦ ?_⟩
  exact (simpleQuotient_nonempty_linearEquiv_iff mu lam).mp ⟨isoMu.symm.trans isoM⟩

/-- Detailed classification of finite-dimensional simple left `SmithAlgebra k g`-modules over an
algebraically closed field of characteristic zero: if `delta k u = g`, then `M` is isomorphic to
`V(λ) / x^j V(λ)` for a unique `λ : k`, where `j = Module.finrank k M ≥ 1` is the minimal
positive integer satisfying `u(λ) - u(λ - j) = 0`. -/
theorem existsUnique_simpleQuotient_iso_xShift_of_finite
    {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {g u : k[X]} (hu : delta k u = g)
    {M : Type*} [AddCommGroup M] [Module k M] [Module (SmithAlgebra k g) M]
    [IsScalarTower k (SmithAlgebra k g) M] [IsSimpleModule (SmithAlgebra k g) M]
    [Module.Finite k M] :
    ∃! lam : k,
      Nonempty (M ≃ₗ[SmithAlgebra k g] SimpleQuotient k g lam) ∧
        VermaModule.maxSubmodule k g lam = xShiftSubmodule k g lam (Module.finrank k M) ∧
        Nonempty (M ≃ₗ[SmithAlgebra k g]
          (VermaModule k g lam ⧸ xShiftSubmodule k g lam (Module.finrank k M))) ∧
        Module.finrank k M ∈ vermaRootSet u lam ∧
        (∀ n ∈ vermaRootSet u lam, Module.finrank k M ≤ n) ∧
        1 ≤ Module.finrank k M := by
  obtain ⟨lam, ⟨iso⟩, huniq⟩ :=
    existsUnique_simpleQuotient_of_isSimpleModule_of_finite (k := k) (g := g) (M := M)
  have hfinL : Module.Finite k (SimpleQuotient k g lam) :=
    (iso.restrictScalars k).finiteDimensional
  have hne : (vermaRootSet u lam).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact not_module_finite_simpleQuotient hu hemp hfinL
  obtain ⟨_, hdimL⟩ := finrank_simpleQuotient hu hne
  have hdim : Module.finrank k M = sInf (vermaRootSet u lam) := by
    rw [(iso.restrictScalars k).finrank_eq, hdimL]
  have hmax : VermaModule.maxSubmodule k g lam =
      xShiftSubmodule k g lam (Module.finrank k M) := by
    rw [hdim]
    exact VermaModule.maxSubmodule_eq_xShiftSubmodule hu hne
  let isoShift : M ≃ₗ[SmithAlgebra k g]
      (VermaModule k g lam ⧸ xShiftSubmodule k g lam (Module.finrank k M)) :=
    iso.trans (Submodule.quotEquivOfEq (VermaModule.maxSubmodule k g lam)
      (xShiftSubmodule k g lam (Module.finrank k M)) hmax)
  have hj_mem : Module.finrank k M ∈ vermaRootSet u lam := hdim ▸ Nat.sInf_mem hne
  refine ⟨lam, ⟨⟨iso⟩, hmax, ⟨isoShift⟩, hj_mem, fun n hn ↦ hdim ▸ Nat.sInf_le hn,
    hj_mem.1⟩, fun mu hmu ↦ huniq mu hmu.1⟩

end FiniteSimple

/-! ### 4. Complex $\mathfrak{sl}_2$ Verma specialization benchmark -/

section Sl2VermaBenchmark

/-- Normalized potential `u(X) = -1/2 * X * (X + 1)` over `ℂ` satisfying `delta ℂ sl2Potential = X`.
-/
noncomputable def sl2Potential : ℂ[X] :=
  -(1 / 2 : ℂ) • (Polynomial.X * (Polynomial.X + 1))

/-- Backward difference of `sl2Potential` equals `Polynomial.X`. -/
@[grind =]
theorem delta_sl2Potential : delta ℂ sl2Potential = Polynomial.X := by
  rw [sl2Potential, delta_apply, Polynomial.smul_comp, Polynomial.mul_comp,
    Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp]
  simp only [Polynomial.smul_eq_C_mul]
  have h : Polynomial.C (-(1 / 2 : ℂ)) * (-2) = 1 := by
    rw [← map_ofNat (Polynomial.C : ℂ →+* ℂ[X]) 2, ← map_neg, ← map_mul]
    norm_num
  linear_combination Polynomial.X * h

/-- `sl2Potential` equals the canonical normalized potential `potential ℂ Polynomial.X`. -/
theorem sl2Potential_eq_potential : sl2Potential = potential ℂ Polynomial.X :=
  eq_potential ℂ delta_sl2Potential (by simp [sl2Potential])

/-- Factorization `sl2Potential(λ) - sl2Potential(λ - j) = 1/2 * j * (j - 2λ - 1)`. -/
theorem sl2Potential_eval_sub (lam : ℂ) (j : ℕ) :
    sl2Potential.eval lam - sl2Potential.eval (lam - (j : ℂ)) =
      (1 / 2 : ℂ) * (j : ℂ) * ((j : ℂ) - 2 * lam - 1) := by
  simp only [sl2Potential, Polynomial.eval_smul, smul_eq_mul,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one]
  ring

/-- Root-gap characterization for complex `sl₂` Verma modules: `j ∈ vermaRootSet sl2Potential lam`
if and only if `1 ≤ j` and `2 * lam + 1 = j`. -/
@[grind =]
theorem mem_vermaRootSet_sl2_iff (lam : ℂ) (j : ℕ) :
    j ∈ vermaRootSet sl2Potential lam ↔ 1 ≤ j ∧ 2 * lam + 1 = (j : ℂ) := by
  rw [mem_vermaRootSet_iff, sl2Potential_eval_sub]
  refine and_congr_right fun hj ↦ ?_
  have hj0 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hj)
  have hhalf : (1 / 2 : ℂ) * (j : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hj0
  rw [mul_eq_zero, or_iff_right hhalf, sub_eq_zero, sub_eq_iff_eq_add]
  constructor <;> intro h <;> linear_combination -h

/-- When `2 * lam = (n : ℂ)` for `n : ℕ`, the simple `sl₂`-quotient `SimpleQuotient ℂ X lam` has
complex dimension `n + 1`. -/
theorem finrank_simpleQuotient_sl2 {lam : ℂ} {n : ℕ} (hlam : 2 * lam = (n : ℂ)) :
    Module.Finite ℂ (SimpleQuotient ℂ Polynomial.X lam) ∧
      Module.finrank ℂ (SimpleQuotient ℂ Polynomial.X lam) = n + 1 := by
  have hmem : n + 1 ∈ vermaRootSet sl2Potential lam := by
    rw [mem_vermaRootSet_sl2_iff]
    refine ⟨Nat.succ_pos n, ?_⟩
    push_cast [hlam]
    rfl
  have hmin : sInf (vermaRootSet sl2Potential lam) = n + 1 := by
    refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨n + 1, hmem⟩ fun m hm ↦ ?_)
    rw [mem_vermaRootSet_sl2_iff] at hm
    have heq : (m : ℂ) = ((n + 1 : ℕ) : ℂ) := by
      push_cast
      rw [← hm.2, hlam]
    exact (Nat.cast_injective heq).ge
  simpa only [hmin] using finrank_simpleQuotient delta_sl2Potential ⟨n + 1, hmem⟩

/-- Benchmark witness: for `g = Polynomial.X` and highest `h`-weight `1` (i.e. `H`-weight `2`),
the simple quotient `SimpleQuotient ℂ Polynomial.X (1 : ℂ)` has dimension `3`. -/
theorem finrank_simpleQuotient_sl2_one :
    Module.finrank ℂ (SimpleQuotient ℂ Polynomial.X (1 : ℂ)) = 3 :=
  (finrank_simpleQuotient_sl2 (lam := 1) (n := 2) (by norm_num)).2

/-- Benchmark witness: for `g = Polynomial.X` and non-integral highest weight `1 / 3 : ℂ`,
`SimpleQuotient ℂ Polynomial.X (1 / 3 : ℂ)` is infinite-dimensional over `ℂ`. -/
theorem not_module_finite_simpleQuotient_sl2_one_third :
    ¬ Module.Finite ℂ (SimpleQuotient ℂ Polynomial.X (1 / 3 : ℂ)) := by
  refine not_module_finite_simpleQuotient delta_sl2Potential ?_
  ext j
  simp only [mem_vermaRootSet_sl2_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ heq
  have hj : (j : ℂ) = (5 / 3 : ℂ) := by linear_combination -heq
  have h5 : ((3 : ℕ) : ℂ) * (j : ℂ) = ((5 : ℕ) : ℂ) := by
    push_cast
    linear_combination 3 * hj
  norm_cast at h5
  omega

end Sl2VermaBenchmark

end PaperLib.Algebra.SmithAlgebra
