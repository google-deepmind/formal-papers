/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.Basic
public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.Isogeny
public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.NeronSeveri
public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.Rosati
public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.CMSplitting

import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.PoincareReducibility
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Picard Numbers of Powers and Hulek–Laface Bounds for Simple Complex Tori

This module establishes exact formulas for the Picard number `(A.pow k).picardNumber` of powers of
polarizable complex tori and elliptic curves (both with and without complex multiplication), proves
that a simple complex torus `A` satisfies `finrank ℤ A.End ≤ 2 * A.dim`, derives the Hulek–Laface
upper bound `2 * A.picardNumber ≤ 3 * A.dim` for simple polarizable complex tori together with its
power consequence `2 * (A.pow k).picardNumber ≤ A.dim * k * (2 * k + 1)`, and records explicit
`2`-dimensional upper-half-plane Picard number benchmarks, under standard Lean axioms.

## Main declarations

- `PaperLib.AlgebraicGeometry.ComplexTorus.two_mul_picardNumber_pow`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.picardNumber_pow`: exact Picard number formula `(A.pow
  k).picardNumber = k * A.picardNumber + k * (k - 1) / 2 * finrank ℤ A.End` for polarizable complex
  tori.
- `ComplexTorus.IsEllipticCurve.finrank_end_eq_one_of_not_hasComplexMultiplication`,
  `ComplexTorus.IsEllipticCurve.two_mul_picardNumber_pow_of_not_hasComplexMultiplication`,
  `ComplexTorus.IsEllipticCurve.picardNumber_pow_of_not_hasComplexMultiplication`,
  `ComplexTorus.IsEllipticCurve.picardNumber_pow_of_hasComplexMultiplication`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.HasComplexMultiplication.picardNumber_pow`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.HasComplexMultiplication.isRhoMaximal_pow`: Picard
  numbers of powers of non-CM and CM elliptic curves (`k * (k + 1) / 2` versus `k ^ 2`).
- `PaperLib.AlgebraicGeometry.ComplexTorus.IsSimple.finrank_end_le_two_mul_dim`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.IsSimple.finrank_ratEnd_le_two_mul_dim`: endomorphism
  rank bound `finrank ℤ A.End ≤ 2 * A.dim` for simple complex tori.
- `PaperLib.AlgebraicGeometry.ComplexTorus.IsSimple.two_mul_picardNumber_le_three_mul_dim`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.IsSimple.two_mul_picardNumber_pow_le`: Hulek–Laface
  Picard number bounds `2 * A.picardNumber ≤ 3 * A.dim` and `2 * (A.pow k).picardNumber ≤ A.dim * k
  * (2 * k + 1)` for simple polarizable complex tori.
- `PaperLib.AlgebraicGeometry.ComplexTorus.picardNumber_pow_two_ofUpperHalfPlane_I`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.picardNumber_pow_two_ofUpperHalfPlane_cbrt_two_mul_I`:
  concrete `2`-dimensional CM (`ρ = 4`) and non-CM (`ρ = 3`) upper-half-plane benchmarks.

## References

* Robert Auffarth, Jorge Duque Franco, *On the Picard number and the extension degree of period
  matrices of complex tori*, arXiv:2503.21642 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Function Module
open scoped TensorProduct

universe u

namespace PaperLib.AlgebraicGeometry

namespace ComplexTorus

/-! ### 1. Exact Picard number formulas for powers and elliptic curve powers -/

private def powSuccIso (A : ComplexTorus.{u}) (k : ℕ) :
    (A.pow (k + 1)).Iso (A.prod (A.pow k)) :=
  Iso.ofAnalyticEquiv
    { toFun v := (v 0, fun i ↦ v i.succ)
      invFun p := Fin.cons p.1 p.2
      left_inv v := Fin.cons_self_tail v
      right_inv _ := Prod.ext rfl (funext fun _ ↦ rfl)
      map_add' _ _ := Prod.ext rfl (funext fun _ ↦ rfl)
      map_smul' _ _ := Prod.ext rfl (funext fun _ ↦ rfl) }
    (fun _ hv ↦ ⟨hv 0 trivial, fun i _ ↦ hv i.succ trivial⟩)
    (fun _ hw j _ ↦ Fin.cases hw.1 (fun i ↦ hw.2 i trivial) j)

private lemma finrank_hom_pow_right (A : ComplexTorus.{u}) (k : ℕ) :
    Module.finrank ℤ (A.Hom (A.pow k)) = k * Module.finrank ℤ A.End := by
  change Module.finrank ℤ (A.Hom (finPi fun _ : Fin k ↦ A)) = _
  rw [finrank_hom_finPi_right]; simp

/-- Twice the Picard number of the `k`-fold power `A.pow k` of a polarizable complex torus `A`:
`2 * (A.pow k).picardNumber = 2 * k * A.picardNumber + k * (k - 1) * finrank ℤ A.End`. -/
theorem two_mul_picardNumber_pow {A : ComplexTorus.{u}} (hA : A.IsPolarizable) (k : ℕ) :
    2 * (A.pow k).picardNumber =
      2 * k * A.picardNumber + k * (k - 1) * Module.finrank ℤ A.End := by
  induction k with
  | zero =>
    have h0 : (A.pow 0).picardNumber = 0 := picardNumber_eq_zero_of_dim_eq_zero (by simp)
    simp [h0]
  | succ k ih =>
    have hstep : (A.pow (k + 1)).picardNumber =
        A.picardNumber + (A.pow k).picardNumber + k * Module.finrank ℤ A.End := by
      rw [(powSuccIso A k).picardNumber_eq, picardNumber_prod hA (hA.pow k),
        finrank_hom_pow_right]
    have hmul : 2 * (A.pow (k + 1)).picardNumber =
        2 * A.picardNumber + 2 * (A.pow k).picardNumber + 2 * (k * Module.finrank ℤ A.End) := by
      rw [hstep]; ring
    rw [hmul, ih]
    rcases k with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]; ring

/-- **Picard number formula for powers**: for any polarizable complex torus `A` and `k : ℕ`,
`(A.pow k).picardNumber = k * A.picardNumber + k * (k - 1) / 2 * finrank ℤ A.End`. -/
theorem picardNumber_pow {A : ComplexTorus.{u}} (hA : A.IsPolarizable) (k : ℕ) :
    (A.pow k).picardNumber =
      k * A.picardNumber + k * (k - 1) / 2 * Module.finrank ℤ A.End := by
  obtain ⟨m, hm⟩ := Nat.even_mul_pred_self k
  have h2 := two_mul_picardNumber_pow hA k
  have hdiv : k * (k - 1) / 2 = m := by omega
  rw [hdiv]
  rw [hm] at h2
  have hlin : 2 * (A.pow k).picardNumber =
      2 * (k * A.picardNumber + m * Module.finrank ℤ A.End) := by
    linear_combination h2
  omega

/-- An elliptic curve without complex multiplication has endomorphism `ℤ`-rank equal to `1`. -/
theorem IsEllipticCurve.finrank_end_eq_one_of_not_hasComplexMultiplication
    {E : ComplexTorus.{u}} (hE : E.IsEllipticCurve) (hncm : ¬ E.HasComplexMultiplication) :
    Module.finrank ℤ E.End = 1 := by
  have hge : 1 ≤ Module.finrank ℤ E.End := hE.one_le_finrank_end
  have hnot_gt : ¬ (1 < Module.finrank ℤ E.End) := fun hlt ↦
    hncm ((hasComplexMultiplication_iff_lt E).mpr ⟨hE, hlt⟩)
  omega

/-- For an elliptic curve `E` without complex multiplication and any `k : ℕ`,
`2 * (E.pow k).picardNumber = k * (k + 1)`. -/
theorem IsEllipticCurve.two_mul_picardNumber_pow_of_not_hasComplexMultiplication
    {E : ComplexTorus.{u}} (hE : E.IsEllipticCurve) (hncm : ¬ E.HasComplexMultiplication)
    (k : ℕ) : 2 * (E.pow k).picardNumber = k * (k + 1) := by
  rw [two_mul_picardNumber_pow hE.isPolarizable k, hE.picardNumber_eq_one,
    hE.finrank_end_eq_one_of_not_hasComplexMultiplication hncm]
  rcases k with _ | m
  · simp
  · simp only [Nat.add_sub_cancel]; ring

/-- For an elliptic curve `E` without complex multiplication and any `k : ℕ`,
`(E.pow k).picardNumber = k * (k + 1) / 2`. -/
theorem IsEllipticCurve.picardNumber_pow_of_not_hasComplexMultiplication
    {E : ComplexTorus.{u}} (hE : E.IsEllipticCurve) (hncm : ¬ E.HasComplexMultiplication)
    (k : ℕ) : (E.pow k).picardNumber = k * (k + 1) / 2 := by
  have h2 := hE.two_mul_picardNumber_pow_of_not_hasComplexMultiplication hncm k
  omega

/-- For an elliptic curve `E` with complex multiplication and any `k : ℕ`,
`(E.pow k).picardNumber = k ^ 2`. -/
theorem IsEllipticCurve.picardNumber_pow_of_hasComplexMultiplication
    {E : ComplexTorus.{u}} (hE : E.IsEllipticCurve) (hcm : E.HasComplexMultiplication)
    (k : ℕ) : (E.pow k).picardNumber = k ^ 2 := by
  have h2 := two_mul_picardNumber_pow hE.isPolarizable k
  rw [hE.picardNumber_eq_one, ((hasComplexMultiplication_iff E).mp hcm).2] at h2
  have hsq : 2 * (E.pow k).picardNumber = 2 * k ^ 2 := by
    rw [h2]
    rcases k with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]; ring
  omega

/-- Every `k`-fold power `E.pow k` of a complex-multiplication elliptic curve `E` has Picard number
`k ^ 2`. -/
theorem HasComplexMultiplication.picardNumber_pow {E : ComplexTorus.{u}}
    (hcm : E.HasComplexMultiplication) (k : ℕ) : (E.pow k).picardNumber = k ^ 2 :=
  ((hasComplexMultiplication_iff E).mp hcm).1.picardNumber_pow_of_hasComplexMultiplication hcm k

/-- Every `k`-fold power `E.pow k` of a complex-multiplication elliptic curve `E` is `ρ`-maximal. -/
theorem HasComplexMultiplication.isRhoMaximal_pow {E : ComplexTorus.{u}}
    (hcm : E.HasComplexMultiplication) (k : ℕ) : (E.pow k).IsRhoMaximal := by
  rw [isRhoMaximal_iff, hcm.picardNumber_pow k, dim_pow,
    (isEllipticCurve_iff E).mp ((hasComplexMultiplication_iff E).mp hcm).1, mul_one]

/-! ### 2. Endomorphism rank, Rosati symmetry, and Hulek–Laface bounds for simple tori -/

/-- For any simple complex torus `A`, evaluating endomorphisms at a nonzero period lattice vector
embeds `A.End` `ℤ`-linearly into `A.lattice`, yielding `finrank ℤ A.End ≤ 2 * A.dim`. -/
theorem IsSimple.finrank_end_le_two_mul_dim {A : ComplexTorus.{u}} (hA : A.IsSimple) :
    Module.finrank ℤ A.End ≤ 2 * A.dim := by
  have hdim : 0 < A.dim := ((isSimple_iff A).mp hA).1
  have hlat_pos : 0 < Module.finrank ℤ A.lattice := by rw [A.finrank_lattice]; omega
  have _ : Nontrivial A.lattice := Module.nontrivial_of_finrank_pos hlat_pos
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : A.lattice)
  have hx₀_val : (x₀ : A.space) ≠ 0 := fun h0 ↦ hx₀ (Subtype.ext h0)
  let ev : A.End →ₗ[ℤ] A.lattice :=
    { toFun f := f.integralRep x₀
      map_add' f g := by simp
      map_smul' n f := Subtype.ext <| by
        change ((n • f).integralRep x₀ : A.space) = n • (f.integralRep x₀ : A.space)
        rw [coe_integralRep_apply, map_zsmul, LinearMap.smul_apply, coe_integralRep_apply] }
  have hev_inj : Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    by_contra hf_ne
    have hisog : f.IsIsogeny := Hom.isIsogeny_of_isSimple hA hA hf_ne
    have hinj : Injective f.analyticRep := (f.isIsogeny_iff_bijective_analyticRep.mp hisog).1
    have hval0 : f.analyticRep x₀.val = 0 := by
      have hsub : (f.integralRep x₀ : A.space) = 0 := congrArg Subtype.val hf
      rwa [coe_integralRep_apply] at hsub
    exact hx₀_val (hinj (hval0.trans (map_zero f.analyticRep).symm))
  calc Module.finrank ℤ A.End
      ≤ Module.finrank ℤ A.lattice := LinearMap.finrank_le_finrank_of_injective hev_inj
    _ = 2 * A.dim := A.finrank_lattice

/-- For any simple complex torus `A`, `finrank ℚ A.RatEnd ≤ 2 * A.dim`. -/
theorem IsSimple.finrank_ratEnd_le_two_mul_dim {A : ComplexTorus.{u}} (hA : A.IsSimple) :
    Module.finrank ℚ A.RatEnd ≤ 2 * A.dim := by
  rw [finrank_ratEnd]; exact hA.finrank_end_le_two_mul_dim

private lemma eigenvalue_eq_re_of_hermitian_selfAdjoint {V : Type u} [AddCommGroup V]
    [Module ℂ V] {H₀ : HermitianForm V} (hH₀ : H₀.IsPositiveDef) {T : Module.End ℂ V}
    (hT : ∀ v w : V, H₀ (T v) w = H₀ v (T w)) {c : ℂ} {v₀ : V} (hv₀ : v₀ ≠ 0)
    (hTv₀ : T v₀ = c • v₀) : c = (c.re : ℂ) := by
  have hdiag_pos : 0 < (H₀ v₀ v₀).re := (H₀.isPositiveDef_iff.mp hH₀) v₀ hv₀
  have hdiag_ne : H₀ v₀ v₀ ≠ 0 := fun h0 ↦ by simp [h0] at hdiag_pos
  have heq : c * H₀ v₀ v₀ = star c * H₀ v₀ v₀ := by
    calc c * H₀ v₀ v₀ = H₀ (c • v₀) v₀ := (H₀.map_smul_left c v₀ v₀).symm
      _ = H₀ (T v₀) v₀ := by rw [hTv₀]
      _ = H₀ v₀ (T v₀) := hT v₀ v₀
      _ = H₀ v₀ (c • v₀) := by rw [hTv₀]
      _ = star c * H₀ v₀ v₀ := H₀.map_smul_right c v₀ v₀
  have hstar : c = star c := mul_right_cancel₀ hdiag_ne heq
  have him : c.im = 0 := by
    have h := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at h; linarith
  exact Complex.ext (by simp) (by simpa using him)

private lemma finrank_comm_selfAdjoint_aux :
    ∀ (n : ℕ) {V : Type u} [AddCommGroup V] [Module ℝ V] [Module ℂ V]
      [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V], Module.finrank ℂ V = n →
      ∀ {H₀ : HermitianForm V}, H₀.IsPositiveDef → ∀ (C : Submodule ℝ (Module.End ℂ V)),
        (∀ T ∈ C, ∀ v w : V, H₀ (T v) w = H₀ v (T w)) →
        (∀ S ∈ C, ∀ T ∈ C, S ∘ₗ T = T ∘ₗ S) → Module.finrank ℝ C ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ _ _ hn H₀ hH₀ C hSA hComm
    have _ : FiniteDimensional ℝ (Module.End ℂ V) := FiniteDimensional.trans ℝ ℂ (Module.End ℂ V)
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have _ : Subsingleton V := Module.finrank_zero_iff.mp hn
      have _ : Subsingleton (Module.End ℂ V) := inferInstance
      have _ : Subsingleton C := inferInstance
      simp [Module.finrank_zero_of_subsingleton]
    · have _ : Nontrivial V := Module.nontrivial_of_finrank_pos (hn ▸ hn_pos)
      by_cases hscalar : C ≤ Submodule.span ℝ {(LinearMap.id : Module.End ℂ V)}
      · have hid_ne : (LinearMap.id : Module.End ℂ V) ≠ 0 := one_ne_zero
        have hle1 : Module.finrank ℝ (Submodule.span ℝ {(LinearMap.id : Module.End ℂ V)}) ≤ 1 := by
          rw [finrank_span_singleton hid_ne]
        exact (Submodule.finrank_mono hscalar).trans (hle1.trans hn_pos)
      · obtain ⟨T₀, hT₀C, hT₀_not⟩ := not_le_iff_exists_mem_notMem.mp hscalar
        obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T₀
        obtain ⟨v₀, hv₀⟩ := hc.exists_hasEigenvector
        have hc_re : c = (c.re : ℂ) :=
          eigenvalue_eq_re_of_hermitian_selfAdjoint hH₀ (hSA T₀ hT₀C) hv₀.2 hv₀.apply_eq_smul
        have hTv₀ : T₀ v₀ = c.re • v₀ := by
          rw [hv₀.apply_eq_smul, hc_re]; exact algebraMap_smul ℂ c.re v₀
        let T_shift : Module.End ℂ V := T₀ - c.re • LinearMap.id
        let W₁ : Submodule ℂ V := LinearMap.ker T_shift
        let W₂ : Submodule ℂ V := H₀.orthogonalSubspace W₁
        have hv₀_mem : v₀ ∈ W₁ := LinearMap.mem_ker.mpr <| by simp [T_shift, hTv₀]
        have hW₁_pos : 0 < Module.finrank ℂ W₁ := Module.finrank_pos_iff_exists_ne_zero.mpr
          ⟨⟨v₀, hv₀_mem⟩, fun h0 ↦ hv₀.2 (congrArg Subtype.val h0)⟩
        have hW₁_ne_top : W₁ ≠ ⊤ := fun htop ↦ hT₀_not <| by
          have hT₀_eq : T₀ = c.re • (LinearMap.id : Module.End ℂ V) := LinearMap.ext fun v ↦ by
            have hv : v ∈ W₁ := by rw [htop]; trivial
            exact sub_eq_zero.mp <| by
              simpa only [T_shift, LinearMap.sub_apply, LinearMap.smul_apply,
                LinearMap.id_apply] using LinearMap.mem_ker.mp hv
          rw [hT₀_eq]; exact Submodule.smul_mem _ c.re (Submodule.subset_span rfl)
        have hW₁_lt : Module.finrank ℂ W₁ < n := hn ▸ Submodule.finrank_lt hW₁_ne_top
        have hcompl : IsCompl W₁ W₂ := hH₀.isCompl_orthogonalSubspace W₁
        have hinf : W₁ ⊓ W₂ = ⊥ := hcompl.inf_eq_bot
        have hsup : W₁ ⊔ W₂ = ⊤ := hcompl.sup_eq_top
        have hsum : Module.finrank ℂ W₁ + Module.finrank ℂ W₂ = n := by
          have hs := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
          rw [hsup, hinf, finrank_top, finrank_bot, add_zero, hn] at hs; exact hs.symm
        have hW₂_lt : Module.finrank ℂ W₂ < n := by omega
        have hinv₁ : ∀ {S : Module.End ℂ V}, S ∈ C → ∀ w ∈ W₁, S w ∈ W₁ := fun {S} hSC w hw ↦ by
          have hw' : T₀ w = c.re • w := sub_eq_zero.mp <| by
            simpa only [T_shift, LinearMap.sub_apply, LinearMap.smul_apply,
              LinearMap.id_apply] using LinearMap.mem_ker.mp hw
          have hST : T₀ (S w) = S (T₀ w) := LinearMap.congr_fun (hComm T₀ hT₀C S hSC) w
          exact LinearMap.mem_ker.mpr <| by
            simp only [T_shift, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
            rw [hST, hw', LinearMap.map_smul_of_tower S c.re w, sub_self]
        have hinv₂ : ∀ {S : Module.End ℂ V}, S ∈ C → ∀ v ∈ W₂, S v ∈ W₂ := fun {S} hSC v hv ↦
          (H₀.mem_orthogonalSubspace_iff W₁).mpr fun w hw ↦ by
            rw [hSA S hSC v w, (H₀.mem_orthogonalSubspace_iff W₁).mp hv (S w) (hinv₁ hSC w hw)]
        let res₁ : C →ₗ[ℝ] Module.End ℂ W₁ :=
          { toFun S := S.val.restrict fun w hw ↦ hinv₁ S.property w hw
            map_add' _ _ := LinearMap.ext fun _ ↦ Subtype.ext rfl
            map_smul' _ _ := LinearMap.ext fun _ ↦ Subtype.ext rfl }
        let res₂ : C →ₗ[ℝ] Module.End ℂ W₂ :=
          { toFun S := S.val.restrict fun v hv ↦ hinv₂ S.property v hv
            map_add' _ _ := LinearMap.ext fun _ ↦ Subtype.ext rfl
            map_smul' _ _ := LinearMap.ext fun _ ↦ Subtype.ext rfl }
        let C₁ : Submodule ℝ (Module.End ℂ W₁) := LinearMap.range res₁
        let C₂ : Submodule ℝ (Module.End ℂ W₂) := LinearMap.range res₂
        have _ : FiniteDimensional ℝ (Module.End ℂ W₁) :=
          FiniteDimensional.trans ℝ ℂ (Module.End ℂ W₁)
        have _ : FiniteDimensional ℝ (Module.End ℂ W₂) :=
          FiniteDimensional.trans ℝ ℂ (Module.End ℂ W₂)
        let pair : C →ₗ[ℝ] C₁ × C₂ := res₁.rangeRestrict.prod res₂.rangeRestrict
        have hpair_inj : Injective pair := by
          rw [injective_iff_map_eq_zero]; intro S hS
          have h1 : res₁ S = 0 := congrArg Subtype.val (congrArg Prod.fst hS)
          have h2 : res₂ S = 0 := congrArg Subtype.val (congrArg Prod.snd hS)
          have hker₁ : W₁ ≤ LinearMap.ker S.val := fun w hw ↦
            congrArg Subtype.val (LinearMap.congr_fun h1 ⟨w, hw⟩)
          have hker₂ : W₂ ≤ LinearMap.ker S.val := fun v hv ↦
            congrArg Subtype.val (LinearMap.congr_fun h2 ⟨v, hv⟩)
          have htop_le : (⊤ : Submodule ℂ V) ≤ LinearMap.ker S.val := hsup ▸ sup_le hker₁ hker₂
          exact Subtype.ext (LinearMap.ext fun _ ↦ htop_le Submodule.mem_top)
        have hle_prod : Module.finrank ℝ C ≤ Module.finrank ℝ C₁ + Module.finrank ℝ C₂ :=
          (LinearMap.finrank_le_finrank_of_injective hpair_inj).trans (le_of_eq Module.finrank_prod)
        have hC₁_le : Module.finrank ℝ C₁ ≤ Module.finrank ℂ W₁ :=
          ih (Module.finrank ℂ W₁) hW₁_lt rfl (hH₀.comp_of_injective W₁.subtype_injective) C₁
            (by rintro _ ⟨S, rfl⟩ w₁ w₂; exact hSA S.val S.property w₁.val w₂.val)
            (by rintro _ ⟨S₁, rfl⟩ _ ⟨S₂, rfl⟩
                exact LinearMap.ext fun w ↦ Subtype.ext
                  (LinearMap.congr_fun (hComm S₁.val S₁.property S₂.val S₂.property) w.val))
        have hC₂_le : Module.finrank ℝ C₂ ≤ Module.finrank ℂ W₂ :=
          ih (Module.finrank ℂ W₂) hW₂_lt rfl (hH₀.comp_of_injective W₂.subtype_injective) C₂
            (by rintro _ ⟨S, rfl⟩ v₁ v₂; exact hSA S.val S.property v₁.val v₂.val)
            (by rintro _ ⟨S₁, rfl⟩ _ ⟨S₂, rfl⟩
                exact LinearMap.ext fun v ↦ Subtype.ext
                  (LinearMap.congr_fun (hComm S₁.val S₁.property S₂.val S₂.property) v.val))
        omega

private lemma finrank_comm_selfAdjoint_le {V : Type u} [AddCommGroup V] [Module ℝ V] [Module ℂ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] {H₀ : HermitianForm V}
    (hH₀ : H₀.IsPositiveDef) (C : Submodule ℝ (Module.End ℂ V))
    (hSA : ∀ T ∈ C, ∀ v w : V, H₀ (T v) w = H₀ v (T w))
    (hComm : ∀ S ∈ C, ∀ T ∈ C, S ∘ₗ T = T ∘ₗ S) :
    Module.finrank ℝ C ≤ Module.finrank ℂ V :=
  finrank_comm_selfAdjoint_aux (Module.finrank ℂ V) rfl hH₀ C hSA hComm

private lemma antiInvolution_finrank_eq_add {D : Type u} [Ring D] [Algebra ℚ D]
    [FiniteDimensional ℚ D] (inv : D →ₗ[ℚ] D) (hinv : ∀ x : D, inv (inv x) = x) :
    Module.finrank ℚ D = Module.finrank ℚ (LinearMap.eqLocus inv LinearMap.id) +
      Module.finrank ℚ (LinearMap.ker (inv + LinearMap.id)) := by
  let S : D →ₗ[ℚ] D := inv + LinearMap.id
  set Dplus := LinearMap.eqLocus inv LinearMap.id
  set Dminus := LinearMap.ker S
  have hplus_mem : ∀ x : D, (2⁻¹ : ℚ) • (x + inv x) ∈ Dplus := fun x ↦
    LinearMap.mem_eqLocus.mpr <| by rw [map_smul, map_add, hinv, add_comm]; rfl
  have hminus_mem : ∀ x : D, (2⁻¹ : ℚ) • (x - inv x) ∈ Dminus := fun x ↦
    LinearMap.mem_ker.mpr <| by
      dsimp [S]
      rw [map_smul, map_sub, hinv, ← smul_add, show inv x - x + (x - inv x) = 0 by abel, smul_zero]
  let e : D ≃ₗ[ℚ] Dplus × Dminus :=
    { toFun x := (⟨(2⁻¹ : ℚ) • (x + inv x), hplus_mem x⟩, ⟨(2⁻¹ : ℚ) • (x - inv x), hminus_mem x⟩)
      invFun p := p.1.val + p.2.val
      left_inv x := by
        dsimp only; rw [← smul_add, show x + inv x + (x - inv x) = (2 : ℚ) • x by
          rw [two_smul]; abel, smul_smul]; norm_num
      right_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ by
        have ha' : inv a = a := LinearMap.mem_eqLocus.mp ha
        have hb' : inv b = -b := eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp hb)
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · dsimp only; rw [map_add, ha', hb', show a + b + (a + -b) = (2 : ℚ) • a by
            rw [two_smul]; abel, smul_smul]; norm_num
        · dsimp only; rw [map_add, ha', hb', show a + b - (a + -b) = (2 : ℚ) • b by
            rw [two_smul]; abel, smul_smul]; norm_num
      map_add' x y := Prod.ext
        (Subtype.ext <| by
          change (2⁻¹ : ℚ) • (x + y + inv (x + y)) =
            (2⁻¹ : ℚ) • (x + inv x) + (2⁻¹ : ℚ) • (y + inv y)
          rw [map_add, ← smul_add]; congr 1; abel)
        (Subtype.ext <| by
          change (2⁻¹ : ℚ) • (x + y - inv (x + y)) =
            (2⁻¹ : ℚ) • (x - inv x) + (2⁻¹ : ℚ) • (y - inv y)
          rw [map_add, ← smul_add]; congr 1; abel)
      map_smul' q x := Prod.ext
        (Subtype.ext <| by
          change (2⁻¹ : ℚ) • (q • x + inv (q • x)) = q • (2⁻¹ : ℚ) • (x + inv x)
          rw [map_smul, ← smul_add, smul_comm])
        (Subtype.ext <| by
          change (2⁻¹ : ℚ) • (q • x - inv (q • x)) = q • (2⁻¹ : ℚ) • (x - inv x)
          rw [map_smul, ← smul_sub, smul_comm]) }
  rw [e.finrank_eq, Module.finrank_prod]

private lemma divisionRing_antiInvolution_symm_bound {D : Type u} [Ring D] [Algebra ℚ D]
    [FiniteDimensional ℚ D] (hunit : ∀ x : D, x ≠ 0 → IsUnit x) (inv : D →ₗ[ℚ] D)
    (hmul : ∀ x y : D, inv (x * y) = inv y * inv x) (hinv : ∀ x : D, inv (inv x) = x)
    {u : D} (hu0 : u ≠ 0) (hu : inv u = -u) :
    4 * Module.finrank ℚ (LinearMap.eqLocus inv LinearMap.id) ≤ 3 * Module.finrank ℚ D := by
  have hsum := antiInvolution_finrank_eq_add inv hinv
  set Dplus := LinearMap.eqLocus inv LinearMap.id
  set Dminus := LinearMap.ker (inv + LinearMap.id)
  suffices hle : Module.finrank ℚ Dplus ≤ 3 * Module.finrank ℚ Dminus by omega
  let L : Dplus →ₗ[ℚ] Dminus :=
    { toFun x := ⟨u * x.val + x.val * u, LinearMap.mem_ker.mpr <| by
        have hx : inv x.val = x.val := LinearMap.mem_eqLocus.mp x.property
        simp only [LinearMap.add_apply, LinearMap.id_apply, map_add, hmul, hx, hu, mul_neg,
          neg_mul]; abel⟩
      map_add' x y := Subtype.ext <| by
        change u * (x.val + y.val) + (x.val + y.val) * u =
            (u * x.val + x.val * u) + (u * y.val + y.val * u)
        rw [mul_add, add_mul]; abel
      map_smul' q x := Subtype.ext <| by
        change u * (q • x.val) + (q • x.val) * u = q • (u * x.val + x.val * u)
        rw [mul_smul_comm, smul_mul_assoc, smul_add] }
  have hrL := LinearMap.finrank_range_add_finrank_ker L
  have hleL := Submodule.finrank_le (LinearMap.range L)
  set K : Submodule ℚ Dplus := LinearMap.ker L
  have hL_rk : Module.finrank ℚ Dplus ≤ Module.finrank ℚ Dminus + Module.finrank ℚ K := by omega
  by_cases hK : K = ⊥
  · rw [show Module.finrank ℚ K = 0 by rw [hK, finrank_bot]] at hL_rk; omega
  · have hex : ∃ v ∈ K, v ≠ 0 := by
      by_contra! hall
      exact hK (eq_bot_iff.mpr fun v hv ↦ (Submodule.mem_bot ℚ).mpr (hall v hv))
    obtain ⟨v, hvK, hv0⟩ := hex
    have hv1 : v.val ≠ 0 := fun h0 ↦ hv0 (Subtype.ext h0)
    have hv_sym : inv v.val = v.val := LinearMap.mem_eqLocus.mp v.property
    have hv_anti : v.val * u = -(u * v.val) :=
      eq_neg_of_add_eq_zero_right (congrArg Subtype.val (LinearMap.mem_ker.mp hvK))
    let M_map : K →ₗ[ℚ] Dminus :=
      { toFun x := ⟨v.val * x.val.val - x.val.val * v.val, LinearMap.mem_ker.mpr <| by
          have hx : inv x.val.val = x.val.val := LinearMap.mem_eqLocus.mp x.val.property
          simp only [LinearMap.add_apply, LinearMap.id_apply, map_sub, hmul, hx, hv_sym]; abel⟩
        map_add' x y := Subtype.ext <| by
          change v.val * (x.val.val + y.val.val) - (x.val.val + y.val.val) * v.val =
            (v.val * x.val.val - x.val.val * v.val) + (v.val * y.val.val - y.val.val * v.val)
          rw [mul_add, add_mul]; abel
        map_smul' q x := Subtype.ext <| by
          change v.val * (q • x.val.val) - (q • x.val.val) * v.val =
              q • (v.val * x.val.val - x.val.val * v.val)
          rw [mul_smul_comm, smul_mul_assoc, smul_sub] }
    have hrM := LinearMap.finrank_range_add_finrank_ker M_map
    have hleM := Submodule.finrank_le (LinearMap.range M_map)
    set M : Submodule ℚ K := LinearMap.ker M_map
    have hM_rk : Module.finrank ℚ K ≤ Module.finrank ℚ Dminus + Module.finrank ℚ M := by omega
    let N_map : M →ₗ[ℚ] Dminus :=
      { toFun y := ⟨u * v.val * y.val.val.val, LinearMap.mem_ker.mpr <| by
          let z : D := y.val.val.val
          have hz_sym : inv z = z := LinearMap.mem_eqLocus.mp y.val.val.property
          have hz_u : z * u = -(u * z) :=
            eq_neg_of_add_eq_zero_right (congrArg Subtype.val (LinearMap.mem_ker.mp y.val.property))
          have hz_v : z * v.val = v.val * z :=
            (sub_eq_zero.mp (congrArg Subtype.val (LinearMap.mem_ker.mp y.property))).symm
          have hinv_prod : inv (u * v.val * z) = -(u * v.val * z) := by
            calc inv (u * v.val * z)
                = inv z * (inv v.val * inv u) := by rw [hmul (u * v.val) z, hmul u v.val]
              _ = z * (v.val * (-u)) := by rw [hz_sym, hv_sym, hu]
              _ = -((z * v.val) * u) := by rw [mul_neg, mul_neg, mul_assoc]
              _ = -(v.val * (z * u)) := by rw [hz_v, mul_assoc]
              _ = v.val * (u * z) := by rw [hz_u, mul_neg, neg_neg]
              _ = (v.val * u) * z := (mul_assoc v.val u z).symm
              _ = -(u * v.val * z) := by rw [hv_anti, neg_mul]
          change inv (u * v.val * z) + u * v.val * z = 0
          rw [hinv_prod, neg_add_cancel]⟩
        map_add' y₁ y₂ := Subtype.ext <| by
          change u * v.val * (y₁.val.val.val + y₂.val.val.val) =
              u * v.val * y₁.val.val.val + u * v.val * y₂.val.val.val
          rw [mul_add]
        map_smul' q y := Subtype.ext <| by
          change u * v.val * (q • y.val.val.val) =
              q • (u * v.val * y.val.val.val); rw [mul_smul_comm] }
    have hN_inj : Injective N_map := by
      rw [injective_iff_map_eq_zero]; intro y hy
      have hprod : u * (v.val * y.val.val.val) = 0 := by
          rw [← mul_assoc]; exact congrArg Subtype.val hy
      have hz0 : y.val.val.val = 0 :=
        (hunit v.val hv1).mul_right_eq_zero.mp ((hunit u hu0).mul_right_eq_zero.mp hprod)
      exact Subtype.ext (Subtype.ext (Subtype.ext hz0))
    have hN_rk := LinearMap.finrank_le_finrank_of_injective hN_inj
    omega

private lemma picardNumber_le_dim_of_forall_rosatiInvolution_eq {A : ComplexTorus.{u}}
    {H₀ : HermitianForm A.space} (hH₀ : A.IsPolarization H₀)
    (hsym : ∀ φ : A.RatEnd, rosatiInvolution hH₀ φ = φ) : A.picardNumber ≤ A.dim := by
  have hH₀_pos : H₀.IsPositiveDef := ((isPolarization_iff A H₀).mp hH₀).2
  have hcomm_rat : ∀ φ ψ : A.RatEnd, φ * ψ = ψ * φ := fun φ ψ ↦ by
    calc φ * ψ = rosatiInvolution hH₀ (φ * ψ) := (hsym (φ * ψ)).symm
      _ = rosatiInvolution hH₀ ψ * rosatiInvolution hH₀ φ := rosatiInvolution_mul hH₀ φ ψ
      _ = ψ * φ := by rw [hsym ψ, hsym φ]
  have hsa_rat : ∀ (φ : A.RatEnd) (v w : A.space),
      H₀ (ratAnalyticRep A A φ v) w = H₀ v (ratAnalyticRep A A φ w) := fun φ v w ↦ by
    rw [← ratEndAnalyticAlgHom_eq_ratAnalyticRep]
    have hadj : hermitianAdjoint hH₀ (ratEndAnalyticAlgHom A φ) = ratEndAnalyticAlgHom A φ := by
      rw [← ratEndAnalyticAlgHom_rosatiInvolution, hsym φ]
    rw [hermitianAdjoint_spec hH₀, hadj]
  have hsa_real : ∀ (z : ℝ ⊗[ℚ] A.RatEnd) (v w : A.space),
      H₀ (realRatAnalyticRep A A z v) w = H₀ v (realRatAnalyticRep A A z w) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul r φ =>
      intro v w
      simp only [realRatAnalyticRep_tmul, LinearMap.smul_apply, H₀.map_real_smul_left,
        H₀.map_real_smul_right, hsa_rat φ v w]
    | add x y ihx ihy =>
      intro v w
      simp only [map_add, LinearMap.add_apply, H₀.map_add_left, H₀.map_add_right, ihx v w, ihy v w]
  have hcomm_real : ∀ z₁ z₂ : ℝ ⊗[ℚ] A.RatEnd,
      realRatAnalyticRep A A z₁ ∘ₗ realRatAnalyticRep A A z₂ =
        realRatAnalyticRep A A z₂ ∘ₗ realRatAnalyticRep A A z₁ := fun z₁ ↦ by
    induction z₁ using TensorProduct.inductionOn with
    | tmul r₁ φ₁ =>
      intro z₂
      induction z₂ using TensorProduct.inductionOn with
      | tmul r₂ φ₂ =>
        rw [realRatAnalyticRep_tmul, realRatAnalyticRep_tmul,
          ← ratEndAnalyticAlgHom_eq_ratAnalyticRep, ← ratEndAnalyticAlgHom_eq_ratAnalyticRep]
        refine LinearMap.ext fun v ↦ ?_
        change (r₁ • ratEndAnalyticAlgHom A φ₁) ((r₂ • ratEndAnalyticAlgHom A φ₂) v) =
          (r₂ • ratEndAnalyticAlgHom A φ₂) ((r₁ • ratEndAnalyticAlgHom A φ₁) v)
        have hmul_apply : ∀ (φ ψ : A.RatEnd) (u : A.space),
            ratEndAnalyticAlgHom A φ (ratEndAnalyticAlgHom A ψ u) =
              ratEndAnalyticAlgHom A (φ * ψ) u := fun φ ψ _ ↦ by rw [map_mul]; rfl
        simp only [LinearMap.smul_apply, ← algebraMap_smul ℂ r₁, ← algebraMap_smul ℂ r₂,
          map_smul, smul_smul, mul_comm (algebraMap ℝ ℂ r₁) (algebraMap ℝ ℂ r₂),
          hmul_apply, hcomm_rat φ₁ φ₂]
      | add x y ihx ihy => rw [map_add, LinearMap.comp_add, LinearMap.add_comp, ihx, ihy]
    | add x y ihx ihy =>
      intro z₂; rw [map_add, LinearMap.add_comp, LinearMap.comp_add, ihx z₂, ihy z₂]
  let C : Submodule ℝ (Module.End ℂ A.space) := LinearMap.range (realRatAnalyticRep A A)
  have hC_le : Module.finrank ℝ C ≤ A.dim := by
    rw [dim_def]
    exact finrank_comm_selfAdjoint_le hH₀_pos C
      (by rintro _ ⟨z, rfl⟩ v w; exact hsa_real z v w)
      (by rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩; exact hcomm_real z₁ z₂)
  let b := Module.Free.chooseBasis ℚ A.RatEnd
  have _ : FiniteDimensional ℝ (ℝ ⊗[ℚ] A.RatEnd) := Module.Finite.of_basis (b.baseChange ℝ)
  have hfin_eq : Module.finrank ℚ A.RatEnd = Module.finrank ℝ C := by
    rw [Module.finrank_eq_card_basis b, ← Module.finrank_eq_card_basis (b.baseChange ℝ)]
    exact (LinearEquiv.ofInjective (realRatAnalyticRep A A)
      (realRatAnalyticRep_injective A A)).finrank_eq
  calc A.picardNumber
      = Module.finrank ℚ (rosatiSymmSubmodule hH₀) := picardNumber_eq_finrank_rosatiSymm hH₀
    _ ≤ Module.finrank ℚ A.RatEnd := Submodule.finrank_le (rosatiSymmSubmodule hH₀)
    _ = Module.finrank ℝ C := hfin_eq
    _ ≤ A.dim := hC_le

/-- **Hulek–Laface Picard bound for simple polarizable complex tori**: for any simple polarizable
complex torus `A`, `2 * A.picardNumber ≤ 3 * A.dim`. -/
theorem IsSimple.two_mul_picardNumber_le_three_mul_dim {A : ComplexTorus.{u}} (hA : A.IsSimple)
    (hp : A.IsPolarizable) : 2 * A.picardNumber ≤ 3 * A.dim := by
  obtain ⟨H₀, hH₀⟩ := hp
  by_cases hskew : ∃ u : A.RatEnd, u ≠ 0 ∧ rosatiInvolution hH₀ u = -u
  · obtain ⟨u, hu0, hu⟩ := hskew
    have hsym_eq : rosatiSymmSubmodule hH₀ =
        LinearMap.eqLocus (rosatiInvolution hH₀) LinearMap.id :=
      Submodule.ext fun φ ↦ mem_rosatiSymmSubmodule_iff hH₀
    have h4 : 4 * A.picardNumber ≤ 3 * Module.finrank ℚ A.RatEnd := by
      rw [picardNumber_eq_finrank_rosatiSymm hH₀, hsym_eq]
      exact divisionRing_antiInvolution_symm_bound (fun _ hx ↦ hA.isUnit_of_ne_zero hx)
        (rosatiInvolution hH₀) (rosatiInvolution_mul hH₀) (rosatiInvolution_rosatiInvolution hH₀)
        hu0 hu
    have hrat : Module.finrank ℚ A.RatEnd ≤ 2 * A.dim := hA.finrank_ratEnd_le_two_mul_dim
    omega
  · have hsym_all : ∀ φ : A.RatEnd, rosatiInvolution hH₀ φ = φ := fun φ ↦ by
      by_contra hne
      have hu0 : φ - rosatiInvolution hH₀ φ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have hu : rosatiInvolution hH₀ (φ - rosatiInvolution hH₀ φ) =
          -(φ - rosatiInvolution hH₀ φ) := by
        rw [map_sub, rosatiInvolution_rosatiInvolution]; abel
      exact hskew ⟨φ - rosatiInvolution hH₀ φ, hu0, hu⟩
    have hle : A.picardNumber ≤ A.dim :=
      picardNumber_le_dim_of_forall_rosatiInvolution_eq hH₀ hsym_all
    omega

/-- **Hulek–Laface Picard bound for powers of a simple polarizable complex torus**: for any simple
polarizable complex torus `A` and `k : ℕ`,
`2 * (A.pow k).picardNumber ≤ A.dim * k * (2 * k + 1)`. -/
theorem IsSimple.two_mul_picardNumber_pow_le {A : ComplexTorus.{u}} (hA : A.IsSimple)
    (hp : A.IsPolarizable) (k : ℕ) : 2 * (A.pow k).picardNumber ≤ A.dim * k * (2 * k + 1) := by
  rw [two_mul_picardNumber_pow hp k, show 2 * k * A.picardNumber = k * (2 * A.picardNumber) by ring]
  refine (Nat.add_le_add (Nat.mul_le_mul_left k (hA.two_mul_picardNumber_le_three_mul_dim hp))
    (Nat.mul_le_mul_left (k * (k - 1)) hA.finrank_end_le_two_mul_dim)).trans (le_of_eq ?_)
  rcases k with _ | m
  · simp
  · simp only [Nat.add_sub_cancel]; ring

/-! ### 3. Concrete `2`-dimensional upper-half-plane Picard number benchmarks -/

/-- **Positive `ρ`-maximal benchmark in dimension `2`**: the square `(E_i)^2` of the Gaussian
elliptic curve `E_i = ℂ / (ℤ i + ℤ)` has Picard number `4 = 2 ^ 2`. -/
theorem picardNumber_pow_two_ofUpperHalfPlane_I :
    ((ofUpperHalfPlane Complex.I (by simp)).pow 2).picardNumber = 4 := by
  rw [hasComplexMultiplication_ofUpperHalfPlane_I.picardNumber_pow 2]; norm_num

/-- **Non-CM benchmark in dimension `2`**: for `τ = 2^(1/3) i`, the square `(E_τ)^2` of the
elliptic curve `E_τ = ℂ / (ℤ τ + ℤ)` has Picard number `3 = 2 * 3 / 2 < 4`. -/
theorem picardNumber_pow_two_ofUpperHalfPlane_cbrt_two_mul_I :
    have hτ : ((((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * Complex.I).im ≠ 0 := by simp
    ((ofUpperHalfPlane ((((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * Complex.I) hτ).pow 2).picardNumber =
      3 := by
  intro hτ
  rw [(isEllipticCurve_ofUpperHalfPlane _ hτ).picardNumber_pow_of_not_hasComplexMultiplication
    not_hasComplexMultiplication_ofUpperHalfPlane_cbrt_two_mul_I 2]

end ComplexTorus

end PaperLib.AlgebraicGeometry
