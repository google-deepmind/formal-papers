/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorTheory.ElementaryOperator.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import PaperLib.Analysis.OperatorTheory.ElementaryOperator.LocalAlgebraic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-!
# Fong–Sourour Characterization of Nilpotent and Power-Compact Generalized Derivations

This module establishes the Fong–Sourour characterization of nilpotent and power-compact
generalized derivations `PaperLib.ContinuousLinearMap.genDerivation S T` (`X ↦ S ∘L X - X ∘L T`)
and inner derivations `PaperLib.ContinuousLinearMap.innerDerivation A` on complex normed spaces.

On nontrivial complex normed spaces, `genDerivation S T` is nilpotent if and only if `S - c • id`
and `T - c • id` are both nilpotent for a common scalar `c : ℂ`. On infinite-dimensional complex
normed spaces, compactness of a power `genDerivation S T ^ n` already forces the sharp
quantitative nilpotency `(S - c • id) ^ n = 0` and `(T - c • id) ^ n = 0` for a common scalar
`c : ℂ`, yielding the full Fong–Sourour three-way `List.TFAE` equivalence between nilpotency,
power-compactness, and common scalar-shift nilpotency. We also record sharpness of the
infinite-dimensionality hypothesis on `ℂ × ℂ` and non-vacuity witnesses on
`lp (fun _ : ℕ ↦ ℂ) 2`.

## Main results

* `PaperLib.ContinuousLinearMap.isNilpotent_genDerivation_iff_exists_isNilpotent_sub_smul`:
  characterization of nilpotent generalized derivations on nontrivial complex normed spaces.
* `PaperLib.ContinuousLinearMap.isNilpotent_innerDerivation_iff_exists_isNilpotent_sub_smul`:
  characterization of nilpotent inner derivations on nontrivial complex normed spaces.
* `PaperLib.ContinuousLinearMap.exists_pow_sub_smul_eq_zero_of_isCompactOperator_genDerivation_pow`:
  quantitative power-compactness implies `(S - c • id) ^ n = 0` and `(T - c • id) ^ n = 0` on
  infinite-dimensional complex normed spaces.
* `PaperLib.ContinuousLinearMap.tfae_isNilpotent_genDerivation`:
  Fong–Sourour `List.TFAE` equivalence for generalized derivations on infinite-dimensional complex
  normed spaces.
* `PaperLib.ContinuousLinearMap.tfae_isNilpotent_innerDerivation`:
  Fong–Sourour `List.TFAE` equivalence for inner derivations on infinite-dimensional complex
  normed spaces.
* `PaperLib.ContinuousLinearMap.exists_isCompactOperator_genDerivation_not_isNilpotent_prod_complex`
  — sharpness witness on `ℂ × ℂ` showing infinite-dimensionality cannot be dropped.
* `PaperLib.ContinuousLinearMap.not_finiteDimensional_lp_two_complex`:
  infinite-dimensionality witness for `lp (fun _ : ℕ ↦ ℂ) 2`.
* `PaperLib.ContinuousLinearMap.exists_isNilpotent_and_not_isNilpotent_genDerivation_lp_two_complex`
  — active nilpotent and non-nilpotent, non-power-compact witnesses on `lp (fun _ : ℕ ↦ ℂ) 2`.

## References

* J. B. Conway, *A Course in Functional Analysis*, Springer-Verlag, 1990.
* C. K. Fong and A. R. Sourour, *On the operator identity ∑ A_k X B_k ≡ 0*,
  Canadian Journal of Mathematics 31 (1979), no. 4, 845–857, DOI: `10.4153/CJM-1979-080-X`.
-/

public section

open ContinuousLinearMap

namespace PaperLib.ContinuousLinearMap

section Helpers

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

private lemma exists_apply_ne_zero {A : E →L[ℂ] F} (hA : A ≠ 0) : ∃ x : E, A x ≠ 0 := by
  by_contra h
  push Not at h
  exact hA (ContinuousLinearMap.ext h)

private lemma exists_dual_apply_eq_one {x : E} (hx : x ≠ 0) :
    ∃ f : StrongDual ℂ E, f x = 1 := by
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  obtain ⟨g, _, hgx⟩ := exists_dual_vector ℂ x hnorm
  refine ⟨((‖x‖ : ℂ)⁻¹) • g, ?_⟩
  simp only [smul_apply, smul_eq_mul, hgx]
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hnorm)

private lemma dual_genDerivation_pow_smulRight_eq (S : F →L[ℂ] F) (T : E →L[ℂ] E) (n : ℕ)
    (x : F) (g : StrongDual ℂ F) (hg1 : g ((S ^ n) x) = 1)
    (hg0 : ∀ j : Fin n, g ((S ^ (j : ℕ)) x) = 0) (f : StrongDual ℂ E) (z : E) :
    g ((genDerivation S T ^ n) (f.smulRight x) z) = f z := by
  rw [genDerivation_pow_smulRight_apply, map_sum, Finset.sum_eq_single 0]
  · simp [hg1]
  · intro k hk hk0
    have hlt : n - k < n := by
      have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      omega
    simp [map_smul, hg0 ⟨n - k, hlt⟩]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0

end Helpers

/-! ## Nilpotent generalized derivations on nontrivial complex normed spaces -/

section NilpotentCharacterization

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- On nontrivial complex normed spaces `E` and `F`, the generalized derivation
`genDerivation S T` is nilpotent if and only if there exists a common scalar `c : ℂ` such that
both `S - c • id ℂ F` and `T - c • id ℂ E` are nilpotent. -/
theorem isNilpotent_genDerivation_iff_exists_isNilpotent_sub_smul [Nontrivial E] [Nontrivial F]
    (S : F →L[ℂ] F) (T : E →L[ℂ] E) :
    IsNilpotent (genDerivation S T) ↔
      ∃ c : ℂ, IsNilpotent (S - c • ContinuousLinearMap.id ℂ F) ∧
        IsNilpotent (T - c • ContinuousLinearMap.id ℂ E) := by
  refine ⟨fun h ↦ ?_,
    fun ⟨_, hS, hT⟩ ↦ isNilpotent_genDerivation_of_isNilpotent_sub_smul hS hT⟩
  obtain ⟨n, hn⟩ := h
  have hdep : ∀ x : F, ¬ LinearIndependent ℂ (fun i : Fin (n + 1) ↦ (S ^ (i : ℕ)) x) :=
    fun x hv ↦ by
      obtain ⟨g, hg1, hg0⟩ := exists_dual_apply_last_one_and_castSucc_zero hv
      obtain ⟨z₀, hz₀⟩ := exists_ne (0 : E)
      obtain ⟨f₀, hf₀⟩ := exists_dual_apply_eq_one hz₀
      have hzero : g ((genDerivation S T ^ n) (f₀.smulRight x) z₀) = 0 := by
        rw [hn]
        simp
      rw [dual_genDerivation_pow_smulRight_eq S T n x g hg1 hg0 f₀ z₀, hf₀] at hzero
      exact one_ne_zero hzero
  obtain ⟨p, hpmonic, _, hp⟩ :=
    exists_monic_aeval_eq_zero_of_forall_not_linearIndependent S n hdep
  obtain ⟨c, x₀, hx₀, hSx₀⟩ := exists_eigenvector_of_aeval_eq_zero hpmonic.ne_zero hp
  have hTc : (c • ContinuousLinearMap.id ℂ E - T) ^ n = 0 := by
    ext z
    by_contra hz
    obtain ⟨f, hf⟩ := exists_dual_apply_eq_one hz
    have hzero : (genDerivation S T ^ n) (f.smulRight x₀) z = 0 := by
      rw [hn]
      rfl
    rw [genDerivation_pow_smulRight_of_apply_eq_smul T hSx₀ n f z, hf, one_smul] at hzero
    exact hx₀ hzero
  have hTn : (T - c • ContinuousLinearMap.id ℂ E) ^ n = 0 := by
    rw [show T - c • ContinuousLinearMap.id ℂ E = -(c • ContinuousLinearMap.id ℂ E - T) from
      (neg_sub _ _).symm, neg_pow, hTc, mul_zero]
  obtain ⟨f, hf0, hfT⟩ := exists_ne_zero_comp_eq_smul_of_pow_eq_zero hTn
  obtain ⟨z₀, hfz₀⟩ := exists_apply_ne_zero hf0
  have hSn : (S - c • ContinuousLinearMap.id ℂ F) ^ n = 0 := by
    ext x
    have hzero : (genDerivation S T ^ n) (f.smulRight x) z₀ = 0 := by
      rw [hn]
      rfl
    rw [genDerivation_pow_smulRight_of_comp_eq_smul S hfT n x z₀] at hzero
    exact (smul_eq_zero.mp hzero).resolve_left hfz₀
  exact ⟨c, ⟨n, hSn⟩, ⟨n, hTn⟩⟩

/-- On a nontrivial complex normed space `E`, the inner derivation `innerDerivation A` is nilpotent
if and only if `A - c • id ℂ E` is nilpotent for some scalar `c : ℂ`. -/
theorem isNilpotent_innerDerivation_iff_exists_isNilpotent_sub_smul [Nontrivial E]
    (A : E →L[ℂ] E) :
    IsNilpotent (innerDerivation A) ↔
      ∃ c : ℂ, IsNilpotent (A - c • ContinuousLinearMap.id ℂ E) := by
  rw [innerDerivation_def, isNilpotent_genDerivation_iff_exists_isNilpotent_sub_smul]
  simp only [and_self]

end NilpotentCharacterization

/-! ## Fong–Sourour characterization on infinite-dimensional complex normed spaces -/

section FongSourour

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Quantitative Fong–Sourour theorem: if `E` and `F` are infinite-dimensional complex normed
spaces and `genDerivation S T ^ n` is compact, then there exists a common scalar `c : ℂ` with
`(S - c • id ℂ F) ^ n = 0` and `(T - c • id ℂ E) ^ n = 0`. -/
theorem exists_pow_sub_smul_eq_zero_of_isCompactOperator_genDerivation_pow
    (hE : ¬ FiniteDimensional ℂ E) (hF : ¬ FiniteDimensional ℂ F)
    (S : F →L[ℂ] F) (T : E →L[ℂ] E) {n : ℕ}
    (hc : IsCompactOperator (genDerivation S T ^ n)) :
    ∃ c : ℂ, (S - c • ContinuousLinearMap.id ℂ F) ^ n = 0 ∧
      (T - c • ContinuousLinearMap.id ℂ E) ^ n = 0 := by
  have hdep : ∀ x : F, ¬ LinearIndependent ℂ (fun i : Fin (n + 1) ↦ (S ^ (i : ℕ)) x) :=
    fun x hv ↦ by
      obtain ⟨g, hg1, hg0⟩ := exists_dual_apply_last_one_and_castSucc_zero hv
      let Φ : StrongDual ℂ E →L[ℂ] StrongDual ℂ E :=
        (compL ℂ E F ℂ g).comp ((genDerivation S T ^ n).comp ((smulRightL ℂ ℂ ℂ E F).flip x))
      have hΦ_comp : IsCompactOperator Φ :=
        (hc.comp_clm ((smulRightL ℂ ℂ ℂ E F).flip x)).clm_comp (compL ℂ E F ℂ g)
      have hΦ_id : (Φ : StrongDual ℂ E → StrongDual ℂ E) = _root_.id := funext fun f ↦
        ContinuousLinearMap.ext fun z ↦
          dual_genDerivation_pow_smulRight_eq S T n x g hg1 hg0 f z
      exact not_finiteDimensional_strongDual hE
        (FiniteDimensional.of_isCompactOperator_id (hΦ_id ▸ hΦ_comp))
  obtain ⟨p, hpmonic, _, hp⟩ :=
    exists_monic_aeval_eq_zero_of_forall_not_linearIndependent S n hdep
  obtain ⟨c, hV_inf⟩ :=
    exists_infiniteDimensional_ker_sub_smul_of_aeval_eq_zero hF hpmonic.ne_zero hp
  let V : Submodule ℂ F := LinearMap.ker (S - c • ContinuousLinearMap.id ℂ F).toLinearMap
  have hV_closed : IsClosed (V : Set F) :=
    isClosed_singleton.preimage (S - c • ContinuousLinearMap.id ℂ F).continuous
  have hTc : (c • ContinuousLinearMap.id ℂ E - T) ^ n = 0 := by
    by_contra hne
    obtain ⟨z₀, hz₀⟩ := exists_apply_ne_zero hne
    obtain ⟨f₀, hf₀⟩ := exists_dual_apply_eq_one hz₀
    let Ψ : V →L[ℂ] F :=
      (apply ℂ F z₀).comp
        ((genDerivation S T ^ n).comp ((smulRightL ℂ ℂ ℂ E F f₀).comp V.subtypeL))
    have hΨ_comp : IsCompactOperator Ψ :=
      (hc.comp_clm ((smulRightL ℂ ℂ ℂ E F f₀).comp V.subtypeL)).clm_comp (apply ℂ F z₀)
    have hΨ_eq : (Ψ : V → F) = V.subtypeL := funext fun x ↦ by
      have hSx : S x.val = c • x.val := sub_eq_zero.mp (by simpa [V] using x.property)
      change (genDerivation S T ^ n) (f₀.smulRight x.val) z₀ = x.val
      rw [genDerivation_pow_smulRight_of_apply_eq_smul T hSx n f₀ z₀, hf₀, one_smul]
    exact hV_inf (finiteDimensional_of_isClosed_of_isCompactOperator_subtypeL hV_closed
      (hΨ_eq ▸ hΨ_comp))
  have hTn : (T - c • ContinuousLinearMap.id ℂ E) ^ n = 0 := by
    rw [show T - c • ContinuousLinearMap.id ℂ E = -(c • ContinuousLinearMap.id ℂ E - T) from
      (neg_sub _ _).symm, neg_pow, hTc, mul_zero]
  have hW_inf := exists_infiniteDimensional_ker_precomp_sub_smul hE hTn
  let W : Submodule ℂ (StrongDual ℂ E) :=
    LinearMap.ker (precomp ℂ (T - c • ContinuousLinearMap.id ℂ E) :
      StrongDual ℂ E →L[ℂ] StrongDual ℂ E).toLinearMap
  have hW_closed : IsClosed (W : Set (StrongDual ℂ E)) :=
    isClosed_singleton.preimage (precomp ℂ (T - c • ContinuousLinearMap.id ℂ E)).continuous
  have hSn : (S - c • ContinuousLinearMap.id ℂ F) ^ n = 0 := by
    by_contra hne
    obtain ⟨x₀, hx₀⟩ := exists_apply_ne_zero hne
    obtain ⟨g₀, hg₀⟩ := exists_dual_apply_eq_one hx₀
    let Θ : W →L[ℂ] StrongDual ℂ E :=
      (compL ℂ E F ℂ g₀).comp
        ((genDerivation S T ^ n).comp (((smulRightL ℂ ℂ ℂ E F).flip x₀).comp W.subtypeL))
    have hΘ_comp : IsCompactOperator Θ :=
      (hc.comp_clm (((smulRightL ℂ ℂ ℂ E F).flip x₀).comp W.subtypeL)).clm_comp
        (compL ℂ E F ℂ g₀)
    have hΘ_eq : (Θ : W → StrongDual ℂ E) = W.subtypeL := funext fun f ↦
      ContinuousLinearMap.ext fun z ↦ by
        have hfT : f.val.comp T = c • f.val := by
          ext w
          have hf0 : f.val ((T - c • ContinuousLinearMap.id ℂ E) w) = 0 :=
            DFunLike.congr_fun f.property w
          rw [sub_apply, smul_apply, id_apply, map_sub, map_smul, smul_eq_mul] at hf0
          exact sub_eq_zero.mp hf0
        change g₀ ((genDerivation S T ^ n) (f.val.smulRight x₀) z) = f.val z
        rw [genDerivation_pow_smulRight_of_comp_eq_smul S hfT n x₀ z, map_smul, hg₀,
          smul_eq_mul, mul_one]
    exact hW_inf (finiteDimensional_of_isClosed_of_isCompactOperator_subtypeL hW_closed
      (hΘ_eq ▸ hΘ_comp))
  exact ⟨c, hSn, hTn⟩

/-- **Fong–Sourour theorem** for generalized derivations on infinite-dimensional complex normed
spaces `E` and `F`: nilpotency of `genDerivation S T`, compactness of some positive power
`genDerivation S T ^ n` (`1 ≤ n`), and simultaneous nilpotency of `S - c • id` and
`T - c • id` for a common scalar `c : ℂ` are pairwise equivalent. -/
theorem tfae_isNilpotent_genDerivation (hE : ¬ FiniteDimensional ℂ E)
    (hF : ¬ FiniteDimensional ℂ F) (S : F →L[ℂ] F) (T : E →L[ℂ] E) :
    List.TFAE
      [IsNilpotent (genDerivation S T),
       ∃ n : ℕ, 1 ≤ n ∧ IsCompactOperator (genDerivation S T ^ n),
       ∃ c : ℂ, IsNilpotent (S - c • ContinuousLinearMap.id ℂ F) ∧
         IsNilpotent (T - c • ContinuousLinearMap.id ℂ E)] := by
  tfae_have 1 → 2 := fun ⟨m, hm⟩ ↦
    ⟨m + 1, Nat.succ_le_succ (Nat.zero_le m), by
      rw [pow_succ, hm, zero_mul]
      exact isCompactOperator_zero⟩
  tfae_have 2 → 3 := fun ⟨n, _, hc⟩ ↦ by
    obtain ⟨c, hSn, hTn⟩ :=
      exists_pow_sub_smul_eq_zero_of_isCompactOperator_genDerivation_pow hE hF S T hc
    exact ⟨c, ⟨n, hSn⟩, ⟨n, hTn⟩⟩
  tfae_have 3 → 1 := fun ⟨_, hS, hT⟩ ↦
    isNilpotent_genDerivation_of_isNilpotent_sub_smul hS hT
  tfae_finish

/-- **Fong–Sourour theorem** for inner derivations on an infinite-dimensional complex normed
space `E`: nilpotency of `innerDerivation A`, compactness of some positive power
`innerDerivation A ^ n` (`1 ≤ n`), and nilpotency of `A - c • id ℂ E` for some scalar
`c : ℂ` are pairwise equivalent. -/
theorem tfae_isNilpotent_innerDerivation (hE : ¬ FiniteDimensional ℂ E) (A : E →L[ℂ] E) :
    List.TFAE
      [IsNilpotent (innerDerivation A),
       ∃ n : ℕ, 1 ≤ n ∧ IsCompactOperator (innerDerivation A ^ n),
       ∃ c : ℂ, IsNilpotent (A - c • ContinuousLinearMap.id ℂ E)] := by
  rw [innerDerivation_def]
  simpa only [and_self] using tfae_isNilpotent_genDerivation hE hE A A

end FongSourour

/-! ## Sharpness and non-vacuity witnesses -/

section Witnesses

/-- Sharpness witness for infinite-dimensionality in `tfae_isNilpotent_genDerivation`: on the
finite-dimensional space `ℂ × ℂ`, the first-coordinate projection `P` and `0` yield a compact
generalized derivation `genDerivation P 0 ^ 1` that is not nilpotent. -/
theorem exists_isCompactOperator_genDerivation_not_isNilpotent_prod_complex :
    ∃ (S T : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)),
      IsCompactOperator ⇑(genDerivation S T ^ 1) ∧ ¬ IsNilpotent (genDerivation S T) := by
  let P : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := (inl ℂ ℂ ℂ).comp (fst ℂ ℂ ℂ)
  have : LocallyCompactSpace ((ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) :=
    .of_finiteDimensional_of_complete ℂ _
  refine ⟨P, 0, isCompactOperator_of_locallyCompactSpace_dom _, fun ⟨k, hk⟩ ↦ ?_⟩
  have hpow : ∀ m : ℕ, (genDerivation P 0 ^ m) P = P := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      ext <;> simp [P]
  have hP0 : P = 0 := by
    rw [← hpow k, hk]
    rfl
  have h1 : (1 : ℂ) = 0 := by
    simpa [P] using congrArg Prod.fst (DFunLike.congr_fun hP0 ((1 : ℂ), (0 : ℂ)))
  exact one_ne_zero h1

/-- Infinite-dimensionality witness: the complex Hilbert sequence space `lp (fun _ : ℕ ↦ ℂ) 2`
is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_lp_two_complex :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
  classical
  intro hfin
  let d : ℕ := Module.finrank ℂ (lp (fun _ : ℕ ↦ ℂ) 2)
  let v : Fin (d + 1) → lp (fun _ : ℕ ↦ ℂ) 2 :=
    fun i ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 (i : ℕ) (1 : ℂ)
  have hv : LinearIndependent ℂ v := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    have hval : (∑ j : Fin (d + 1), c j • v j) (i : ℕ) = 0 := by
      rw [hc]
      rfl
    simp only [v, FunLike.coe_sum, FunLike.coe_smul, lp.coeFn_single, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.val_inj, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hval
    exact hval
  have hle := hv.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

/-- Non-vacuity witness on `lp (fun _ : ℕ ↦ ℂ) 2`: there exist both a nilpotent generalized
derivation and a non-nilpotent, non-power-compact generalized derivation on
`lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem exists_isNilpotent_and_not_isNilpotent_genDerivation_lp_two_complex :
    (∃ S T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      IsNilpotent (genDerivation S T)) ∧
    (∃ S T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      ¬ IsNilpotent (genDerivation S T) ∧
        ∀ n : ℕ, 1 ≤ n → ¬ IsCompactOperator (genDerivation S T ^ n)) := by
  let I : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2)
  let Z : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := 0
  refine ⟨⟨Z, Z, ⟨1, by ext X x; simp [Z]⟩⟩, ⟨I, Z, ?_⟩⟩
  have hid : genDerivation I Z = 1 := by
    ext X x
    simp [I, Z]
  have hnot : ¬ IsNilpotent (genDerivation I Z) := by
    rintro ⟨k, hk⟩
    have h1 : I = 0 := by
      have hval : (genDerivation I Z ^ k) I = 0 := by
        rw [hk]
        rfl
      simpa [hid] using hval
    have h0 := DFunLike.congr_fun h1 (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ))
    have h10 : (1 : ℂ) = 0 := by
      simpa [I, lp.single_apply_self] using congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ f 0) h0
    exact one_ne_zero h10
  refine ⟨hnot, fun n hn hc ↦ hnot ?_⟩
  have htfae := (tfae_isNilpotent_genDerivation not_finiteDimensional_lp_two_complex
    not_finiteDimensional_lp_two_complex I Z).out 2 1
  exact htfae.mp ⟨n, hn, hc⟩

end Witnesses

end PaperLib.ContinuousLinearMap
