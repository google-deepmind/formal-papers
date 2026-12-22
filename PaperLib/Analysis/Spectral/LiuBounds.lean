/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.CompactCoercive
public import PaperLib.Analysis.Spectral.RitzSpectrum
public import TauCeti.Analysis.Normed.Lp.Basic

import TauCeti.Analysis.InnerProductSpace.Variational.Rayleigh

/-!
# Liu's Verified Eigenvalue Inclusion and Temple's Lower Bound

Verified upper and lower eigenvalue enclosure theory for symmetric coercive variational eigenvalue
problems `M u v = λ ⟪J u, J v⟫_X`, where `M` is a symmetric coercive continuous bilinear form on a
real Hilbert space `V` and `J : V →L[ℝ] X` is a compact operator into an infinite-dimensional
real Hilbert space `X`.

* **Liu's verified eigenvalue inclusion** (`IsCoercive.liu_eigenvalue_inclusion`): constructs the
  `M`-orthogonal Ritz projection `IsCoercive.ritzProj` onto a finite-dimensional subspace `V_h` and
  proves that any projection error constant `0 ≤ C_M` satisfying
  `‖J (u - R_M u)‖ ^ 2 ≤ C_M ^ 2 * M (u - R_M u) (u - R_M u)` yields the two-sided inclusion
  `λ_{h,i} / (1 + C_M ^ 2 * λ_{h,i}) ≤ λ_i ≤ λ_{h,i}` for every `i : Fin (finrank ℝ V_h)`.
* **Temple's spectral-gap lower bound** (`IsCoercive.temple_lower_bound`): given a trial vector
  `w : V` with `J w ≠ 0`, representation `∀ v, M w v = ⟪r, J v⟫_ℝ`, Rayleigh quotient
  `η = M w w / ‖J w‖ ^ 2`, and strict separation `η < ν ≤ λ_1`, proves
  `η - ‖r - η • J w‖ ^ 2 / (‖J w‖ ^ 2 * (ν - η)) ≤ λ_0`.
* **Concrete `ℓ²(ℕ, ℝ)` witnesses**: computes the exact variational eigenvalues `(n + 1) ^ 2` for
  `IsCoercive.harmonicDiagOp`, exhibits a positive Liu enclosure on `span {e₀, e₁}` with
  `C_M = 1 / 3`, and gives a sharpness witness on `span {e₁}` showing that an invalid `C_M = 0`
  falsifies the lower bound (`4 ≤ 1`).

## Main declarations

* `IsCoercive.ritzProj`, `IsCoercive.apply_ritzProj_eq`, `IsCoercive.sub_ritzProj_ortho`,
  `IsCoercive.eq_ritzProj_of_forall_ortho`, `IsCoercive.existsUnique_ritzProj`,
  `IsCoercive.ritzProj_pythagoras`, `IsCoercive.liu_eigenvalue_inclusion`.
* `IsCoercive.temple_lower_bound`.
* `IsCoercive.variationalEigval_harmonicDiagOp`,
  `IsCoercive.liu_eigenvalue_inclusion_harmonicDiagOp_witness`,
  `IsCoercive.liu_lower_bound_sharpness_witness`.

## References

* X. Liu, *A framework of verified eigenvalue bounds for self-adjoint differential operators*,
  Appl. Math. Comput. 267 (2015), 341–355.
* G. Temple, *The theory of Rayleigh's principle as applied to continuous systems*,
  Proc. Roy. Soc. London Ser. A 119 (1928), 276–293.
* K. Sekine, K. Tanaka, S. Oishi, *Inverse norm estimation of perturbed Laplace operators and
  corresponding eigenvalue problems* (2019).
-/

@[expose] public section

noncomputable section

open Filter Module Topology
open scoped InnerProductSpace Matrix

namespace IsCoercive

private lemma exists_mem_span_ne_zero_forall_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {k : ℕ} (f : Fin (k + 1) → V) (hf : LinearIndependent ℝ f) (g : Fin k → V →ₗ[ℝ] ℝ) :
    ∃ w ∈ Submodule.span ℝ (Set.range f), w ≠ 0 ∧ ∀ j : Fin k, g j w = 0 := by
  let W : Submodule ℝ V := Submodule.span ℝ (Set.range f)
  have hWdim : Module.finrank ℝ W = k + 1 := by rw [finrank_span_eq_card hf, Fintype.card_fin]
  have : FiniteDimensional ℝ W := Module.finite_of_finrank_pos (by omega)
  let F : W →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun w j ↦ g j w.val
      map_add' := fun w₁ w₂ ↦ by ext j; simp [map_add]
      map_smul' := fun r w ↦ by ext j; simp [map_smul] }
  have hlt : Module.finrank ℝ (Fin k → ℝ) < Module.finrank ℝ W := by
    rw [Module.finrank_fin_fun, hWdim]; exact Nat.lt_succ_self k
  obtain ⟨w, hwker, hwne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := F) hlt)
  refine ⟨w.val, w.property, fun h ↦ hwne (Subtype.ext h), fun j ↦ ?_⟩
  exact congrFun (LinearMap.mem_ker.mp hwker) j

/-! ### 3. `M`-Orthogonal Ritz Projection and Liu's Eigenvalue Inclusion -/

section RitzProjectionAndLiu

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] {M : V →L[ℝ] V →L[ℝ] ℝ}

omit [CompleteSpace V] in
/-- Restriction of a coercive bilinear form to a submodule remains coercive. -/
lemma isCoercive_bilinearComp_subtypeL (hM : IsCoercive M) (V_h : Submodule ℝ V) :
    IsCoercive (M.bilinearComp V_h.subtypeL V_h.subtypeL) := by
  obtain ⟨C, hC, hle⟩ := id hM
  exact ⟨C, hC, fun u ↦ by simpa using hle (u : V)⟩

/-- The unique `M`-orthogonal Ritz projection `R_M : V →L[ℝ] V_h` onto a finite-dimensional
subspace `V_h`, characterized by `M (u - R_M u) v_h = 0` for all `v_h ∈ V_h`. -/
def ritzProj (hM : IsCoercive M) (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h] :
    V →L[ℝ] V_h :=
  let _ : CompleteSpace V_h := V_h.isClosed_of_finiteDimensional.completeSpace_coe
  let hMh := isCoercive_bilinearComp_subtypeL hM V_h
  let rhs : V →L[ℝ] StrongDual ℝ V_h :=
    ((ContinuousLinearMap.compL ℝ V_h V ℝ).flip V_h.subtypeL).comp M
  hMh.solutionOfFunctional.comp rhs

theorem ritzProj_def (hM : IsCoercive M) (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h] :
    hM.ritzProj V_h =
      let _ : CompleteSpace V_h := V_h.isClosed_of_finiteDimensional.completeSpace_coe
      let hMh := isCoercive_bilinearComp_subtypeL hM V_h
      let rhs : V →L[ℝ] StrongDual ℝ V_h :=
        ((ContinuousLinearMap.compL ℝ V_h V ℝ).flip V_h.subtypeL).comp M
      hMh.solutionOfFunctional.comp rhs := rfl

/-- Galerkin identity for `ritzProj`: `M (R_M u) v_h = M u v_h` for every `v_h : V_h`. -/
@[simp, grind =]
theorem apply_ritzProj_eq (hM : IsCoercive M) (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h]
    (u : V) (v_h : V_h) :
    M (hM.ritzProj V_h u : V) (v_h : V) = M u (v_h : V) := by
  let _ : CompleteSpace V_h := V_h.isClosed_of_finiteDimensional.completeSpace_coe
  let hMh := isCoercive_bilinearComp_subtypeL hM V_h
  let rhs : V →L[ℝ] StrongDual ℝ V_h :=
    ((ContinuousLinearMap.compL ℝ V_h V ℝ).flip V_h.subtypeL).comp M
  simpa [ritzProj, ContinuousLinearMap.comp_apply, rhs] using
    hMh.apply_solutionOfFunctional_eq (rhs u) v_h

/-- `M`-orthogonality of the Ritz projection residual `u - R_M u` to `V_h`. -/
theorem sub_ritzProj_ortho (hM : IsCoercive M) (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h]
    (u : V) {v_h : V} (hv_h : v_h ∈ V_h) :
    M (u - (hM.ritzProj V_h u : V)) v_h = 0 := by
  rw [map_sub, sub_apply, hM.apply_ritzProj_eq V_h u ⟨v_h, hv_h⟩, sub_self]

/-- Uniqueness of the `M`-orthogonal Ritz projection onto `V_h`. -/
theorem eq_ritzProj_of_forall_ortho (hM : IsCoercive M) (V_h : Submodule ℝ V)
    [FiniteDimensional ℝ V_h] {u : V} {w : V_h}
    (hw : ∀ v_h ∈ V_h, M (u - (w : V)) v_h = 0) : w = hM.ritzProj V_h u := by
  apply Subtype.ext
  by_contra hne
  have hmem : (w : V) - (hM.ritzProj V_h u : V) ∈ V_h :=
    V_h.sub_mem w.property (hM.ritzProj V_h u).property
  have h1 := hw _ hmem
  have h2 := hM.sub_ritzProj_ortho V_h u hmem
  have h0 : M ((w : V) - (hM.ritzProj V_h u : V)) ((w : V) - (hM.ritzProj V_h u : V)) = 0 := by
    have hdiff : (w : V) - (hM.ritzProj V_h u : V) =
        (u - (hM.ritzProj V_h u : V)) - (u - (w : V)) := by abel
    conv_lhs => arg 1; rw [hdiff]
    rw [M.map_sub, sub_apply, h2, h1, sub_zero]
  have hpos := hM.apply_self_pos (sub_ne_zero.mpr hne)
  linarith

/-- Existence and uniqueness of the `M`-orthogonal projection onto `V_h`. -/
theorem existsUnique_ritzProj (hM : IsCoercive M) (V_h : Submodule ℝ V)
    [FiniteDimensional ℝ V_h] (u : V) :
    ∃! w : V_h, ∀ v_h ∈ V_h, M (u - (w : V)) v_h = 0 :=
  ⟨hM.ritzProj V_h u, fun _ hv ↦ hM.sub_ritzProj_ortho V_h u hv,
    fun _ hw ↦ hM.eq_ritzProj_of_forall_ortho V_h hw⟩

/-- The Ritz projection fixes every element of `V_h`. -/
@[simp]
theorem ritzProj_coe_apply (hM : IsCoercive M) (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h]
    (w : V_h) : hM.ritzProj V_h (w : V) = w :=
  (hM.eq_ritzProj_of_forall_ortho V_h (u := (w : V)) (w := w) fun _ _ ↦ by simp).symm

/-- Coerced to `V`, the Ritz projection fixes every element of `V_h`. -/
theorem ritzProj_mem_eq_self (hM : IsCoercive M) (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h]
    {w : V} (hw : w ∈ V_h) : (hM.ritzProj V_h w : V) = w :=
  congrArg Subtype.val (hM.ritzProj_coe_apply V_h ⟨w, hw⟩)

/-- `M`-Pythagorean identity for the Ritz projection `R_M`:
`M u u = M (R_M u) (R_M u) + M (u - R_M u) (u - R_M u)`. -/
theorem ritzProj_pythagoras (hM : IsCoercive M) (hsymm : ∀ u v : V, M u v = M v u)
    (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h] (u : V) :
    M u u = M (hM.ritzProj V_h u : V) (hM.ritzProj V_h u : V) +
        M (u - (hM.ritzProj V_h u : V)) (u - (hM.ritzProj V_h u : V)) := by
  let uh : V := (hM.ritzProj V_h u : V)
  have h1 : M (u - uh) uh = 0 := hM.sub_ritzProj_ortho V_h u (hM.ritzProj V_h u).property
  have h2 : M uh (u - uh) = 0 := (hsymm uh (u - uh)).trans h1
  have hu : u = uh + (u - uh) := (add_sub_cancel uh u).symm
  calc M u u = M (uh + (u - uh)) (uh + (u - uh)) := by conv_lhs => rw [hu]
    _ = M uh uh + M uh (u - uh) + (M (u - uh) uh + M (u - uh) (u - uh)) := by
        simp only [map_add, add_apply]; ring
    _ = M uh uh + M (u - uh) (u - uh) := by rw [h1, h2]; ring

/-- **Liu's verified eigenvalue inclusion theorem**: if `0 ≤ C_M` bounds the `X`-norm of the
Ritz projection residual via `‖J (u - R_M u)‖ ^ 2 ≤ C_M ^ 2 * M (u - R_M u) (u - R_M u)`, then
for every `i : Fin (finrank ℝ V_h)`,
`λ_{h,i} / (1 + C_M ^ 2 * λ_{h,i}) ≤ λ_i ≤ λ_{h,i}`. -/
theorem liu_eigenvalue_inclusion [CompleteSpace X] (hM : IsCoercive M)
    (hsymm : ∀ u v : V, M u v = M v u) (J : V →L[ℝ] X) (hJ : IsCompactOperator J)
    (hJinj : Function.Injective J) (hdense : DenseRange J) (hinf : ¬ FiniteDimensional ℝ X)
    (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h] {C_M : ℝ} (hCM_nonneg : 0 ≤ C_M)
    (hCM : ∀ u : V, ‖J (u - (hM.ritzProj V_h u : V))‖ ^ 2 ≤
        C_M ^ 2 * M (u - (hM.ritzProj V_h u : V)) (u - (hM.ritzProj V_h u : V)))
    (i : Fin (Module.finrank ℝ V_h)) :
    hM.ritzEigval hsymm J hJinj V_h i / (1 + C_M ^ 2 * hM.ritzEigval hsymm J hJinj V_h i) ≤
      hM.variationalEigval hsymm J hJ hdense hinf (i : ℕ) ∧
    hM.variationalEigval hsymm J hJ hdense hinf (i : ℕ) ≤
      hM.ritzEigval hsymm J hJinj V_h i := by
  let eigval := hM.variationalEigval hsymm J hJ hdense hinf
  let eigvec := hM.variationalEigenvec hsymm J hJ hdense hinf
  let basis := hM.variationalBasis hsymm J hJ hdense hinf
  let ritzVal := hM.ritzEigval hsymm J hJinj V_h
  let ritzVec := hM.ritzEigvec hsymm J hJinj V_h
  constructor
  · let fE : Fin ((i : ℕ) + 1) → V := fun k ↦ eigvec k.val
    have hlinE : LinearIndependent ℝ fE :=
      (hM.linearIndependent_variationalEigenvec hsymm J hJ hdense hinf).comp _ Fin.val_injective
    let gE : Fin (i : ℕ) → V →ₗ[ℝ] ℝ := fun k ↦
      M.toBilinForm (ritzVec ⟨k.val, k.isLt.trans i.isLt⟩ : V) ∘ₗ
        V_h.subtype ∘ₗ (hM.ritzProj V_h).toLinearMap
    obtain ⟨u, humem, hune, huker⟩ := exists_mem_span_ne_zero_forall_eq_zero fE hlinE gE
    have hJu_pos : 0 < ‖J u‖ ^ 2 :=
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun h0 ↦ hune (hJinj (h0.trans (map_zero J).symm)))
    let uh : V := (hM.ritzProj V_h u : V)
    let e : V := u - uh
    have horth_uh : ∀ k : Fin (Module.finrank ℝ V_h), k < i → M (ritzVec k : V) uh = 0 :=
      fun k hki ↦ by simpa [gE, uh] using huker ⟨k.val, hki⟩
    have hritz_low := hM.ritzEigval_mul_sq_le_apply_self hsymm J hJinj V_h i
      (hM.ritzProj V_h u).property horth_uh
    have huIic : u ∈ Submodule.span ℝ (eigvec '' Set.Iic (i : ℕ)) :=
      Submodule.span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨k.val, Nat.le_of_lt_succ k.isLt, rfl⟩) humem
    have hMup := hM.apply_self_le_variationalEigval_mul_sq hsymm J hJ hdense hinf huIic
    have hpyth : M u u = M uh uh + M e e := hM.ritzProj_pythagoras hsymm V_h u
    have hrpos : 0 < ritzVal i := hM.ritzEigval_pos hsymm J hJinj V_h i
    have hMuh_nn : 0 ≤ M uh uh := hM.apply_self_nonneg uh
    have hMee_nn : 0 ≤ M e e := hM.apply_self_nonneg e
    have hJuh_bound : ‖J uh‖ ≤ (Real.sqrt (ritzVal i))⁻¹ * Real.sqrt (M uh uh) := by
      have hsq : ‖J uh‖ ^ 2 ≤ ((Real.sqrt (ritzVal i))⁻¹ * Real.sqrt (M uh uh)) ^ 2 := by
        rw [mul_pow, inv_pow, Real.sq_sqrt hrpos.le, Real.sq_sqrt hMuh_nn]
        calc ‖J uh‖ ^ 2 ≤ M uh uh / ritzVal i := (le_div_iff₀' hrpos).mpr hritz_low
          _ = (ritzVal i)⁻¹ * M uh uh := div_eq_inv_mul _ _
      exact le_of_sq_le_sq hsq (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _))
    have hJe_bound : ‖J e‖ ≤ C_M * Real.sqrt (M e e) := by
      refine (Real.le_sqrt_of_sq_le (hCM u)).trans_eq ?_
      rw [Real.sqrt_mul (sq_nonneg C_M), Real.sqrt_sq hCM_nonneg]
    have htri : ‖J u‖ ≤
        (Real.sqrt (ritzVal i))⁻¹ * Real.sqrt (M uh uh) + C_M * Real.sqrt (M e e) := by
      calc ‖J u‖ = ‖J uh + J e‖ := by rw [← map_add, add_sub_cancel]
        _ ≤ ‖J uh‖ + ‖J e‖ := norm_add_le _ _
        _ ≤ _ := add_le_add hJuh_bound hJe_bound
    have hcs : ((Real.sqrt (ritzVal i))⁻¹ * Real.sqrt (M uh uh) + C_M * Real.sqrt (M e e)) ^ 2 ≤
        ((ritzVal i)⁻¹ + C_M ^ 2) * M u u := by
      have hsq : ((Real.sqrt (ritzVal i))⁻¹ * Real.sqrt (M uh uh) + C_M * Real.sqrt (M e e)) ^ 2 ≤
          (((Real.sqrt (ritzVal i))⁻¹) ^ 2 + C_M ^ 2) *
            ((Real.sqrt (M uh uh)) ^ 2 + (Real.sqrt (M e e)) ^ 2) := by
        nlinarith [sq_nonneg ((Real.sqrt (ritzVal i))⁻¹ * Real.sqrt (M e e) -
          C_M * Real.sqrt (M uh uh))]
      rwa [inv_pow, Real.sq_sqrt hrpos.le, Real.sq_sqrt hMuh_nn, Real.sq_sqrt hMee_nn,
        ← hpyth] at hsq
    have hcomb : ‖J u‖ ^ 2 ≤ ((ritzVal i)⁻¹ + C_M ^ 2) * (eigval (i : ℕ) * ‖J u‖ ^ 2) :=
      ((pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs).trans
        (mul_le_mul_of_nonneg_left hMup (add_nonneg (inv_nonneg.mpr hrpos.le) (sq_nonneg C_M)))
    have h1le : 1 ≤ ((ritzVal i)⁻¹ + C_M ^ 2) * eigval (i : ℕ) :=
      le_of_mul_le_mul_right (by simpa [mul_assoc] using hcomb) hJu_pos
    rw [div_le_iff₀ (by positivity)]
    have h' := mul_le_mul_of_nonneg_left h1le hrpos.le
    have hid : ritzVal i * (((ritzVal i)⁻¹ + C_M ^ 2) * eigval (i : ℕ)) =
        (1 + C_M ^ 2 * ritzVal i) * eigval (i : ℕ) := by field_simp [hrpos.ne']
    change ritzVal i ≤ eigval (i : ℕ) * (1 + C_M ^ 2 * ritzVal i)
    linarith
  · let fW : Fin ((i : ℕ) + 1) → V := fun k ↦ (ritzVec ⟨k.val, by omega⟩ : V)
    have hlinW : LinearIndependent ℝ fW :=
      (hM.linearIndependent_ritzEigvec hsymm J hJinj V_h).comp _
        (fun a b hab ↦ Fin.ext (by simpa using congrArg Fin.val hab))
    let gW : Fin (i : ℕ) → V →ₗ[ℝ] ℝ := fun k ↦
      (innerSL ℝ (basis k.val)).toLinearMap ∘ₗ J.toLinearMap
    obtain ⟨w, hwmem, hwne, hwker⟩ := exists_mem_span_ne_zero_forall_eq_zero fW hlinW gW
    have hJw_pos : 0 < ‖J w‖ ^ 2 :=
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun h0 ↦ hwne (hJinj (h0.trans (map_zero J).symm)))
    have hwIic : w ∈ Submodule.span ℝ ((fun k ↦ (ritzVec k : V)) '' Set.Iic i) :=
      Submodule.span_mono (by
        rintro _ ⟨k, rfl⟩; exact ⟨⟨k.val, by omega⟩, Nat.le_of_lt_succ k.isLt, rfl⟩) hwmem
    have hlow := hM.variationalEigval_mul_sq_le_apply_self hsymm J hJ hdense hinf
      (fun k hk ↦ by simpa [gW] using hwker ⟨k, hk⟩)
    have hup := hM.apply_self_le_ritzEigval_mul_sq hsymm J hJinj V_h i hwIic
    exact le_of_mul_le_mul_right (hlow.trans hup) hJw_pos

end RitzProjectionAndLiu

/-! ### 4. Temple's Spectral-Gap Lower Bound -/

section TempleBound

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] {M : V →L[ℝ] V →L[ℝ] ℝ}

/-- **Temple's spectral-gap lower bound**: if `w : V` satisfies `J w ≠ 0` and
`∀ v : V, M w v = ⟪r, J v⟫_ℝ` for some `r : X`, and `η := M w w / ‖J w‖ ^ 2` lies strictly
below a spectral-gap bound `ν ≤ variationalEigval ... 1`, then
`η - ‖r - η • J w‖ ^ 2 / (‖J w‖ ^ 2 * (ν - η)) ≤ variationalEigval ... 0`. -/
theorem temple_lower_bound (hM : IsCoercive M) (hsymm : ∀ u v : V, M u v = M v u)
    (J : V →L[ℝ] X) (hJ : IsCompactOperator J) (hdense : DenseRange J)
    (hinf : ¬ FiniteDimensional ℝ X) {w : V} (hw : J w ≠ 0) {r : X}
    (hr : ∀ v : V, M w v = ⟪r, J v⟫_ℝ) {ν : ℝ} (hην : M w w / ‖J w‖ ^ 2 < ν)
    (hν : ν ≤ hM.variationalEigval hsymm J hJ hdense hinf 1) :
    M w w / ‖J w‖ ^ 2 -
        ‖r - (M w w / ‖J w‖ ^ 2) • J w‖ ^ 2 / (‖J w‖ ^ 2 * (ν - M w w / ‖J w‖ ^ 2)) ≤
      hM.variationalEigval hsymm J hJ hdense hinf 0 := by
  let eigval := hM.variationalEigval hsymm J hJ hdense hinf
  let eigvec := hM.variationalEigenvec hsymm J hJ hdense hinf
  let basis := hM.variationalBasis hsymm J hJ hdense hinf
  let η : ℝ := M w w / ‖J w‖ ^ 2
  have hJw_pos : 0 < ‖J w‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hw)
  have hr_coeff : ∀ n : ℕ, ⟪basis n, r⟫_ℝ = eigval n * ⟪basis n, J w⟫_ℝ := fun n ↦ by
    calc ⟪basis n, r⟫_ℝ = ⟪r, J (eigvec n)⟫_ℝ := by rw [map_variationalEigenvec, real_inner_comm]
      _ = M w (eigvec n) := (hr (eigvec n)).symm
      _ = M (eigvec n) w := hsymm w (eigvec n)
      _ = eigval n * ⟪basis n, J w⟫_ℝ := by
          rw [hM.variationalEigenvec_apply_eq hsymm J hJ hdense hinf n w, map_variationalEigenvec]
  have hres_coeff : ∀ n : ℕ, ⟪basis n, r - η • J w⟫_ℝ = (eigval n - η) * ⟪basis n, J w⟫_ℝ :=
    fun n ↦ by rw [inner_sub_right, inner_smul_right, hr_coeff n]; ring
  have hres_comm : ∀ n : ℕ, ⟪r - η • J w, basis n⟫_ℝ = (eigval n - η) * ⟪basis n, J w⟫_ℝ :=
    fun n ↦ (real_inner_comm _ _).trans (hres_coeff n)
  have hS1 : HasSum (fun n ↦ (eigval n - η) ^ 2 * ⟪basis n, J w⟫_ℝ ^ 2)
      (‖r - η • J w‖ ^ 2) := by
    have h := basis.hasSum_inner_mul_inner (r - η • J w) (r - η • J w)
    rw [real_inner_self_eq_norm_sq] at h
    refine h.congr_fun fun n ↦ ?_
    rw [hres_comm n, hres_coeff n]; ring
  have hS2 : HasSum (fun n ↦ (eigval n - η) * ⟪basis n, J w⟫_ℝ ^ 2) 0 := by
    have h := basis.hasSum_inner_mul_inner (r - η • J w) (J w)
    have horth : ⟪r - η • J w, J w⟫_ℝ = 0 := by
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        ← hr w, div_mul_cancel₀ (M w w) hJw_pos.ne', sub_self]
    rw [horth] at h
    refine h.congr_fun fun n ↦ ?_
    rw [hres_comm n]; ring
  have hS3 : HasSum (fun n ↦ ⟪basis n, J w⟫_ℝ ^ 2) (‖J w‖ ^ 2) := by
    have h := basis.hasSum_inner_mul_inner (J w) (J w)
    rw [real_inner_self_eq_norm_sq] at h
    exact h.congr_fun fun n ↦ by rw [real_inner_comm (J w) (basis n), sq]
  have hScomb : HasSum (fun n ↦ (eigval n - eigval 0) * (eigval n - ν) * ⟪basis n, J w⟫_ℝ ^ 2)
      (‖r - η • J w‖ ^ 2 + (2 * η - eigval 0 - ν) * 0 -
        (η - eigval 0) * (ν - η) * ‖J w‖ ^ 2) :=
    ((hS1.add (hS2.mul_left (2 * η - eigval 0 - ν))).sub
      (hS3.mul_left ((η - eigval 0) * (ν - η)))).congr_fun fun n ↦ by ring
  have hterm_nonneg :
      ∀ n : ℕ, 0 ≤ (eigval n - eigval 0) * (eigval n - ν) * ⟪basis n, J w⟫_ℝ ^ 2 := fun n ↦ by
    cases n with
    | zero => simp [eigval]
    | succ k =>
      have h0 := hM.variationalEigval_monotone hsymm J hJ hdense hinf (Nat.zero_le (k + 1))
      have h1 := hν.trans
        (hM.variationalEigval_monotone hsymm J hJ hdense hinf (Nat.le_add_left 1 k))
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h1)) (sq_nonneg _)
  have hsum_nonneg : 0 ≤ ‖r - η • J w‖ ^ 2 - (η - eigval 0) * (ν - η) * ‖J w‖ ^ 2 := by
    have h0 := hScomb.nonneg hterm_nonneg; linarith
  have hdiv : η - eigval 0 ≤ ‖r - η • J w‖ ^ 2 / (‖J w‖ ^ 2 * (ν - η)) := by
    rw [le_div_iff₀ (mul_pos hJw_pos (sub_pos.mpr hην))]; linarith
  change η - ‖r - η • J w‖ ^ 2 / (‖J w‖ ^ 2 * (ν - η)) ≤ eigval 0
  linarith

end TempleBound

/-! ### 5. Concrete `ℓ²(ℕ, ℝ)` Witnesses -/

section Witnesses

private lemma lp_norm_sq_eq_tsum (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    HasSum (fun n : ℕ ↦ x n ^ 2) (‖x‖ ^ 2) :=
  (lp.hasSum_norm_sq x).congr_fun fun n ↦ by rw [Real.norm_eq_abs, sq_abs]

private lemma harmonicDiagOp_single (n : ℕ) :
    harmonicDiagOp (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)) =
      (((n : ℝ) + 1)⁻¹) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) := by
  ext k
  rw [harmonicDiagOp_apply, FunLike.coe_smul, Pi.smul_apply, lp.single_apply, smul_eq_mul,
    Pi.single_apply]
  split_ifs with h
  · subst h; simp [div_eq_inv_mul]
  · simp

private lemma inner_single_apply (n : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ⟪lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ), x⟫_ℝ = x n := by
  rw [lp.inner_single_left]; simp

private lemma norm_sq_add_smul_lp_single (a b : ℝ) :
    ‖a • lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ) +
        b • lp.single (E := fun _ : ℕ ↦ ℝ) 2 1 (1 : ℝ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  let e0 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  let e1 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 1 (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp [e0, lp.norm_single]
  have he1_norm : ‖e1‖ = 1 := by simp [e1, lp.norm_single]
  have he01 : ⟪e0, e1⟫_ℝ = 0 := by simp [e0, e1, lp.inner_single_left, lp.single_apply]
  have he10 : ⟪e1, e0⟫_ℝ = 0 := by rw [real_inner_comm, he01]
  change ‖a • e0 + b • e1‖ ^ 2 = a ^ 2 + b ^ 2
  rw [← real_inner_self_eq_norm_sq, inner_add_add_self]
  simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, he01, he10,
    real_inner_self_eq_norm_sq, he0_norm, he1_norm]
  ring

/-- Exact computation of the canonical variational eigenvalues of `harmonicDiagOp` on `ℓ²(ℕ, ℝ)`:
the `n`-th variational eigenvalue is `(n + 1) ^ 2`. -/
theorem variationalEigval_harmonicDiagOp
    (hM : IsCoercive (innerSL ℝ (E := lp (fun _ : ℕ ↦ ℝ) 2))) (n : ℕ) :
    hM.variationalEigval (fun u v ↦ real_inner_comm v u) harmonicDiagOp
        isCompactOperator_harmonicDiagOp denseRange_harmonicDiagOp
        lp.not_finite n = ((n : ℝ) + 1) ^ 2 := by
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun k ↦ lp.single 2 k (1 : ℝ)
  have horth_e : Orthonormal ℝ e := ⟨fun k ↦ by rw [lp.norm_single (by norm_num), norm_one],
    fun k l hkl ↦ by simp [e, lp.inner_single_left, lp.single_apply, Pi.single_eq_of_ne hkl]⟩
  let b := hM.variationalBasis (fun u v ↦ real_inner_comm v u) harmonicDiagOp
    isCompactOperator_harmonicDiagOp denseRange_harmonicDiagOp lp.not_finite
  let eigvec := hM.variationalEigenvec (fun u v ↦ real_inner_comm v u) harmonicDiagOp
    isCompactOperator_harmonicDiagOp denseRange_harmonicDiagOp lp.not_finite
  refine le_antisymm ?_ ?_
  · let fW : Fin (n + 1) → lp (fun _ : ℕ ↦ ℝ) 2 := fun k ↦ e k.val
    let gW : Fin n → lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] ℝ :=
      fun k ↦ (innerSL ℝ (b k.val)).toLinearMap ∘ₗ harmonicDiagOp.toLinearMap
    obtain ⟨w, hwmem, hwne, hwker⟩ := exists_mem_span_ne_zero_forall_eq_zero fW
      (horth_e.linearIndependent.comp _ Fin.val_injective) gW
    have hJpos : 0 < ‖harmonicDiagOp w‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
      (fun h0 ↦ hwne (injective_harmonicDiagOp (h0.trans (map_zero _).symm))))
    have hlow := hM.variationalEigval_mul_sq_le_apply_self (fun u v ↦ real_inner_comm v u)
      harmonicDiagOp isCompactOperator_harmonicDiagOp denseRange_harmonicDiagOp
      lp.not_finite (fun k hk ↦ by simpa [gW] using hwker ⟨k, hk⟩)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hwmem
    have hw_eval : ∀ m : ℕ, n + 1 ≤ m → w m = 0 := fun m hm ↦ by
      rw [← hc]
      simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        fW, e, lp.single_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by
        simp [Pi.single_eq_of_ne (show m ≠ k.val by omega)]
    have hup : ‖w‖ ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * ‖harmonicDiagOp w‖ ^ 2 := by
      refine hasSum_le (fun m ↦ ?_) (lp_norm_sq_eq_tsum w)
        ((lp_norm_sq_eq_tsum (harmonicDiagOp w)).mul_left (((n : ℝ) + 1) ^ 2))
      rw [harmonicDiagOp_apply]
      by_cases hm : m < n + 1
      · have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : m + 1 ≤ n + 1)
        have hmpos : 0 < (m : ℝ) + 1 := by positivity
        rw [div_pow, mul_div_assoc']
        calc w m ^ 2 = 1 * w m ^ 2 := (one_mul _).symm
          _ ≤ (((n : ℝ) + 1) ^ 2 / ((m : ℝ) + 1) ^ 2) * w m ^ 2 :=
              mul_le_mul_of_nonneg_right ((one_le_div (by positivity)).mpr
                (pow_le_pow_left₀ hmpos.le hle 2)) (sq_nonneg _)
          _ = ((n : ℝ) + 1) ^ 2 * w m ^ 2 / ((m : ℝ) + 1) ^ 2 := by ring
      · simp [hw_eval m (not_lt.mp hm)]
    change _ ≤ innerSL ℝ w w at hlow
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq] at hlow
    exact le_of_mul_le_mul_right (hlow.trans hup) hJpos
  · let fV : Fin (n + 1) → lp (fun _ : ℕ ↦ ℝ) 2 := fun k ↦ eigvec k.val
    have hlinV : LinearIndependent ℝ fV :=
      (hM.linearIndependent_variationalEigenvec (fun u v ↦ real_inner_comm v u) harmonicDiagOp
        isCompactOperator_harmonicDiagOp denseRange_harmonicDiagOp
        lp.not_finite).comp _ Fin.val_injective
    let gV : Fin n → lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] ℝ := fun k ↦ (innerSL ℝ (e k.val)).toLinearMap
    obtain ⟨v, hvmem, hvne, hvker⟩ := exists_mem_span_ne_zero_forall_eq_zero fV hlinV gV
    have hJpos : 0 < ‖harmonicDiagOp v‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
      (fun h0 ↦ hvne (injective_harmonicDiagOp (h0.trans (map_zero _).symm))))
    have hvzero : ∀ k < n, v k = 0 := fun k hk ↦ by
      simpa [gV, innerSL_apply_apply, e, inner_single_apply] using hvker ⟨k, hk⟩
    have hlow : ((n : ℝ) + 1) ^ 2 * ‖harmonicDiagOp v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      refine hasSum_le (fun m ↦ ?_)
        ((lp_norm_sq_eq_tsum (harmonicDiagOp v)).mul_left (((n : ℝ) + 1) ^ 2))
        (lp_norm_sq_eq_tsum v)
      rw [harmonicDiagOp_apply]
      by_cases hm : m < n
      · simp [hvzero m hm]
      · have hle : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (not_lt.mp hm)
        have hnpos : 0 < (n : ℝ) + 1 := by positivity
        rw [div_pow, mul_div_assoc']
        calc ((n : ℝ) + 1) ^ 2 * v m ^ 2 / ((m : ℝ) + 1) ^ 2
            = (((n : ℝ) + 1) ^ 2 / ((m : ℝ) + 1) ^ 2) * v m ^ 2 := by ring
          _ ≤ 1 * v m ^ 2 := mul_le_mul_of_nonneg_right
              ((div_le_one (by positivity)).mpr (pow_le_pow_left₀ hnpos.le hle 2)) (sq_nonneg _)
          _ = v m ^ 2 := one_mul _
    have hvIic : v ∈ Submodule.span ℝ (eigvec '' Set.Iic n) :=
      Submodule.span_mono (by
        rintro _ ⟨k, rfl⟩; exact ⟨k.val, Nat.le_of_lt_succ k.isLt, rfl⟩) hvmem
    have hup := hM.apply_self_le_variationalEigval_mul_sq (fun u v ↦ real_inner_comm v u)
      harmonicDiagOp isCompactOperator_harmonicDiagOp denseRange_harmonicDiagOp
      lp.not_finite hvIic
    change innerSL ℝ v v ≤ _ at hup
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq] at hup
    exact le_of_mul_le_mul_right (hlow.trans hup) hJpos

private lemma ritzEigval_harmonicDiagOp_span2
    (hM : IsCoercive (innerSL ℝ (E := lp (fun _ : ℕ ↦ ℝ) 2)))
    (V_h : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) [FiniteDimensional ℝ V_h]
    (hVh : V_h = Submodule.span ℝ
      {lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ), lp.single (E := fun _ : ℕ ↦ ℝ) 2 1 (1 : ℝ)})
    (hfin : Module.finrank ℝ V_h = 2) :
    hM.ritzEigval (fun u v ↦ real_inner_comm v u) harmonicDiagOp injective_harmonicDiagOp
        V_h ⟨0, by omega⟩ = 1 ∧
      hM.ritzEigval (fun u v ↦ real_inner_comm v u) harmonicDiagOp injective_harmonicDiagOp
        V_h ⟨1, by omega⟩ = 4 := by
  let e0 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  let e1 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 1 (1 : ℝ)
  have he0_mem : e0 ∈ V_h := hVh ▸ Submodule.subset_span (Set.mem_insert _ _)
  have he1_mem : e1 ∈ V_h := hVh ▸ Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  have hw_norms : ∀ w ∈ V_h,
      ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 ∧ ‖harmonicDiagOp w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 / 4 := by
    intro w hw
    rw [hVh] at hw
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hw
    have ha : (a • e0 + b • e1) 0 = a := by
      rw [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_smul]; simp [e0, e1, lp.single_apply]
    have hb : (a • e0 + b • e1) 1 = b := by
      rw [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_smul]; simp [e0, e1, lp.single_apply]
    rw [ha, hb]
    refine ⟨norm_sq_add_smul_lp_single a b, ?_⟩
    have hJ : harmonicDiagOp (a • e0 + b • e1) = a • e0 + (b / 2) • e1 := by
      rw [map_add, map_smul, map_smul, harmonicDiagOp_single 0, harmonicDiagOp_single 1]
      norm_num [e0, e1, smul_smul, div_eq_mul_inv]
    rw [hJ, norm_sq_add_smul_lp_single a (b / 2)]; ring
  let ritzVal := hM.ritzEigval (fun u v ↦ real_inner_comm v u)
    harmonicDiagOp injective_harmonicDiagOp V_h
  let ritzVec := hM.ritzEigvec (fun u v ↦ real_inner_comm v u)
    harmonicDiagOp injective_harmonicDiagOp V_h
  let i0 : Fin (Module.finrank ℝ V_h) := ⟨0, by omega⟩
  let i1 : Fin (Module.finrank ℝ V_h) := ⟨1, by omega⟩
  have hr0 : ritzVal i0 = 1 := by
    refine le_antisymm ?_ ?_
    · have hlow := hM.ritzEigval_mul_sq_le_apply_self (fun u v ↦ real_inner_comm v u)
        harmonicDiagOp injective_harmonicDiagOp V_h i0 he0_mem
        (fun k hk ↦ absurd (show k.val < 0 from hk) (Nat.not_lt_zero k.val))
      have hJe0 : ‖harmonicDiagOp e0‖ ^ 2 = 1 := by
        rw [(hw_norms e0 he0_mem).2]; simp [e0, lp.single_apply]
      have he0M : innerSL ℝ e0 e0 = 1 := by
        rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, lp.norm_single (by norm_num),
          norm_one, one_pow]
      simpa [hJe0, he0M] using hlow
    · let v0 := ritzVec i0
      have hv0_norm := hw_norms v0.val v0.property
      have hJe0 : ‖harmonicDiagOp v0.val‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        exact hM.inner_ritzEigvec (fun u v ↦ real_inner_comm v u)
          harmonicDiagOp injective_harmonicDiagOp V_h i0 i0
      have hMv0 : ‖v0.val‖ ^ 2 = ritzVal i0 := by
        have heq := hM.ritzEigvec_apply_eq (fun u v ↦ real_inner_comm v u)
          harmonicDiagOp injective_harmonicDiagOp V_h i0 v0
        change ⟪v0.val, v0.val⟫_ℝ =
          ritzVal i0 * ⟪harmonicDiagOp v0.val, harmonicDiagOp v0.val⟫_ℝ at heq
        rwa [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hJe0, mul_one] at heq
      rw [hv0_norm.1] at hMv0; rw [hv0_norm.2] at hJe0
      dsimp only [ritzVal] at hMv0 ⊢; linarith [sq_nonneg (v0.val 1)]
  have hr1 : ritzVal i1 = 4 := by
    refine le_antisymm ?_ ?_
    · let v1 := ritzVec i1
      have hv1_norm := hw_norms v1.val v1.property
      have hJe1 : ‖harmonicDiagOp v1.val‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        exact hM.inner_ritzEigvec (fun u v ↦ real_inner_comm v u)
          harmonicDiagOp injective_harmonicDiagOp V_h i1 i1
      have hMv1 : ‖v1.val‖ ^ 2 = ritzVal i1 := by
        have heq := hM.ritzEigvec_apply_eq (fun u v ↦ real_inner_comm v u)
          harmonicDiagOp injective_harmonicDiagOp V_h i1 v1
        change ⟪v1.val, v1.val⟫_ℝ =
          ritzVal i1 * ⟪harmonicDiagOp v1.val, harmonicDiagOp v1.val⟫_ℝ at heq
        rwa [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hJe1, mul_one] at heq
      rw [hv1_norm.1] at hMv1; rw [hv1_norm.2] at hJe1
      dsimp only [ritzVal] at hMv1 ⊢; linarith [sq_nonneg (v1.val 0)]
    · let S : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
        Submodule.span ℝ ((fun k ↦ (ritzVec k : lp (fun _ : ℕ ↦ ℝ) 2)) '' Set.Iic i1)
      have hSV : S ≤ V_h :=
        Submodule.span_le.mpr (by rintro _ ⟨k, -, rfl⟩; exact (ritzVec k).property)
      have himg : (fun k ↦ (ritzVec k : lp (fun _ : ℕ ↦ ℝ) 2)) '' Set.Iic i1 =
          Set.range (fun k ↦ (ritzVec k : lp (fun _ : ℕ ↦ ℝ) 2)) := by
        ext x
        exact ⟨fun ⟨k, _, h⟩ ↦ ⟨k, h⟩, fun ⟨k, h⟩ ↦
          ⟨k, Fin.le_iff_val_le_val.mpr
            (by have hk : k.val < 2 := hfin ▸ k.isLt; change k.val ≤ 1; omega), h⟩⟩
      have hSdim : Module.finrank ℝ S = Module.finrank ℝ V_h := by
        rw [show S = Submodule.span ℝ (Set.range (fun k ↦ (ritzVec k : lp (fun _ : ℕ ↦ ℝ) 2))) by
          simp [S, himg]]
        rw [finrank_span_eq_card (hM.linearIndependent_ritzEigvec (fun u v ↦ real_inner_comm v u)
          harmonicDiagOp injective_harmonicDiagOp V_h), Fintype.card_fin]
      have hSeq : S = V_h := Submodule.eq_of_le_of_finrank_eq hSV hSdim
      have hup := hM.apply_self_le_ritzEigval_mul_sq (fun u v ↦ real_inner_comm v u)
        harmonicDiagOp injective_harmonicDiagOp V_h i1 (hSeq.symm ▸ he1_mem)
      have hJe1 : ‖harmonicDiagOp e1‖ ^ 2 = 1 / 4 := by
        rw [(hw_norms e1 he1_mem).2]; simp [e1, lp.single_apply]
      have he1M : innerSL ℝ e1 e1 = 1 := by
        rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, lp.norm_single (by norm_num),
          norm_one, one_pow]
      rw [hJe1, he1M] at hup
      dsimp only [ritzVal] at *; linarith
  exact ⟨hr0, hr1⟩

/-- **Positive `ℓ²(ℕ, ℝ)` witness for Liu's eigenvalue inclusion**: for `M = ⟪·, ·⟫`,
`J = harmonicDiagOp`, and `V_h = span {e₀, e₁}`, the projection constant `C_M = 1 / 3` satisfies
the Ritz projection approximation bound and `IsCoercive.liu_eigenvalue_inclusion` gives the
verified enclosures `9 / 10 ≤ λ₀ ≤ 1` and `36 / 13 ≤ λ₁ ≤ 4`. -/
theorem liu_eigenvalue_inclusion_harmonicDiagOp_witness :
    let e0 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
    let e1 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 1 (1 : ℝ)
    let V_h : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := Submodule.span ℝ {e0, e1}
    let symm : ∀ u v : lp (fun _ : ℕ ↦ ℝ) 2, innerSL ℝ u v = innerSL ℝ v u :=
      fun u v ↦ real_inner_comm v u
    ∃ (hM : IsCoercive (innerSL ℝ (E := lp (fun _ : ℕ ↦ ℝ) 2)))
      (_ : FiniteDimensional ℝ V_h) (_ : Module.finrank ℝ V_h = 2),
      (∀ u : lp (fun _ : ℕ ↦ ℝ) 2,
        ‖harmonicDiagOp (u - (hM.ritzProj V_h u : lp (fun _ : ℕ ↦ ℝ) 2))‖ ^ 2 ≤
          (1 / 3 : ℝ) ^ 2 *
            innerSL ℝ (u - (hM.ritzProj V_h u : lp (fun _ : ℕ ↦ ℝ) 2))
              (u - (hM.ritzProj V_h u : lp (fun _ : ℕ ↦ ℝ) 2))) ∧
      (∀ i : Fin (Module.finrank ℝ V_h),
        let r := hM.ritzEigval symm harmonicDiagOp injective_harmonicDiagOp V_h i
        let lam := hM.variationalEigval symm harmonicDiagOp isCompactOperator_harmonicDiagOp
          denseRange_harmonicDiagOp lp.not_finite (i : ℕ)
        r / (1 + (1 / 3 : ℝ) ^ 2 * r) ≤ lam ∧ lam ≤ r) ∧
      ((9 / 10 : ℝ) ≤ hM.variationalEigval symm harmonicDiagOp isCompactOperator_harmonicDiagOp
          denseRange_harmonicDiagOp lp.not_finite 0 ∧
        hM.variationalEigval symm harmonicDiagOp isCompactOperator_harmonicDiagOp
          denseRange_harmonicDiagOp lp.not_finite 0 ≤ 1) ∧
      ((36 / 13 : ℝ) ≤ hM.variationalEigval symm harmonicDiagOp isCompactOperator_harmonicDiagOp
          denseRange_harmonicDiagOp lp.not_finite 1 ∧
        hM.variationalEigval symm harmonicDiagOp isCompactOperator_harmonicDiagOp
          denseRange_harmonicDiagOp lp.not_finite 1 ≤ 4) := by
  let e0 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  let e1 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 1 (1 : ℝ)
  let V_h : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := Submodule.span ℝ {e0, e1}
  let hM : IsCoercive (innerSL ℝ (E := lp (fun _ : ℕ ↦ ℝ) 2)) := TauCeti.isCoercive_innerSL
  have horth : Orthonormal ℝ (fun k : Fin 2 ↦ if k = 0 then e0 else e1) := by
    refine ⟨fun k ↦ by fin_cases k <;> simp [e0, e1, lp.norm_single], fun k l hkl ↦ ?_⟩
    fin_cases k <;> fin_cases l <;> simp_all [e0, e1, lp.inner_single_left, lp.single_apply]
  have hspan_eq : V_h = Submodule.span ℝ (Set.range (fun k : Fin 2 ↦ if k = 0 then e0 else e1)) :=
    congrArg (Submodule.span ℝ) (by ext x; simp [Fin.exists_fin_two, eq_comm])
  have hdim : Module.finrank ℝ V_h = 2 := by
    rw [hspan_eq, finrank_span_eq_card horth.linearIndependent, Fintype.card_fin]
  have hfin : FiniteDimensional ℝ V_h := Module.finite_of_finrank_pos (by omega)
  have he0_mem : e0 ∈ V_h := Submodule.subset_span (Set.mem_insert _ _)
  have he1_mem : e1 ∈ V_h := Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  have hCM : ∀ u : lp (fun _ : ℕ ↦ ℝ) 2,
      ‖harmonicDiagOp (u - (hM.ritzProj V_h u : lp (fun _ : ℕ ↦ ℝ) 2))‖ ^ 2 ≤
        (1 / 3 : ℝ) ^ 2 *
          innerSL ℝ (u - (hM.ritzProj V_h u : lp (fun _ : ℕ ↦ ℝ) 2))
            (u - (hM.ritzProj V_h u : lp (fun _ : ℕ ↦ ℝ) 2)) := by
    intro u
    let w := u - (hM.ritzProj V_h u : lp (fun _ : ℕ ↦ ℝ) 2)
    have hw0 : w 0 = 0 := by
      have h := hM.sub_ritzProj_ortho V_h u he0_mem
      rw [innerSL_apply_apply, real_inner_comm, inner_single_apply] at h; exact h
    have hw1 : w 1 = 0 := by
      have h := hM.sub_ritzProj_ortho V_h u he1_mem
      rw [innerSL_apply_apply, real_inner_comm, inner_single_apply] at h; exact h
    have hle : ‖harmonicDiagOp w‖ ^ 2 ≤ (1 / 3 : ℝ) ^ 2 * ‖w‖ ^ 2 := by
      refine hasSum_le (fun n ↦ ?_) (lp_norm_sq_eq_tsum (harmonicDiagOp w))
        ((lp_norm_sq_eq_tsum w).mul_left ((1 / 3 : ℝ) ^ 2))
      rw [harmonicDiagOp_apply]
      rcases n with _ | _ | k
      · simp [hw0]
      · simp [hw1]
      · have hpos : (3 : ℝ) ≤ (k + 2 : ℕ) + 1 := by norm_cast; omega
        rw [div_pow, div_eq_mul_inv, mul_comm (w (k + 2) ^ 2)]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← one_div, one_div_pow]
        exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    rwa [innerSL_apply_apply, real_inner_self_eq_norm_sq]
  have hincl := fun i ↦ hM.liu_eigenvalue_inclusion
    (fun u v ↦ real_inner_comm v u) harmonicDiagOp isCompactOperator_harmonicDiagOp
    injective_harmonicDiagOp denseRange_harmonicDiagOp lp.not_finite
    V_h (by norm_num) hCM i
  obtain ⟨hr0, hr1⟩ := ritzEigval_harmonicDiagOp_span2 hM V_h rfl hdim
  have hi0 := hincl ⟨0, by omega⟩
  have hi1 := hincl ⟨1, by omega⟩
  rw [hr0] at hi0; rw [hr1] at hi1; norm_num at hi0 hi1
  exact ⟨hM, hfin, hdim, hCM, hincl, hi0, hi1⟩

/-- **Sharpness witness on `ℓ²(ℕ, ℝ)`**: on `V_h = span {e₁}`, the Ritz eigenvalue is `4` while
the principal variational eigenvalue is `1`; consequently `C_M = 0` fails the projection error
hypothesis at `e₀` and makes Liu's lower bound formula `4 / (1 + 0 ^ 2 * 4) ≤ 1` false. -/
theorem liu_lower_bound_sharpness_witness :
    let e1 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 1 (1 : ℝ)
    let V_h : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := Submodule.span ℝ {e1}
    let symm : ∀ u v : lp (fun _ : ℕ ↦ ℝ) 2, innerSL ℝ u v = innerSL ℝ v u :=
      fun u v ↦ real_inner_comm v u
    ∃ (hM : IsCoercive (innerSL ℝ (E := lp (fun _ : ℕ ↦ ℝ) 2)))
      (_ : FiniteDimensional ℝ V_h) (_ : Module.finrank ℝ V_h = 1),
      let r0 := hM.ritzEigval symm harmonicDiagOp injective_harmonicDiagOp V_h ⟨0, by omega⟩
      let lam0 := hM.variationalEigval symm harmonicDiagOp isCompactOperator_harmonicDiagOp
        denseRange_harmonicDiagOp lp.not_finite 0
      r0 = 4 ∧ lam0 = 1 ∧
      ¬ (∀ u : lp (fun _ : ℕ ↦ ℝ) 2,
          ‖harmonicDiagOp (u - (hM.ritzProj V_h u : lp (fun _ : ℕ ↦ ℝ) 2))‖ ^ 2 ≤
            (0 : ℝ) ^ 2 *
              innerSL ℝ (u - (hM.ritzProj V_h u : lp (fun _ : ℕ ↦ ℝ) 2))
                (u - (hM.ritzProj V_h u : lp (fun _ : ℕ ↦ ℝ) 2))) ∧
      ¬ (r0 / (1 + (0 : ℝ) ^ 2 * r0) ≤ lam0) := by
  let e0 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  let e1 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 1 (1 : ℝ)
  let V_h : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := Submodule.span ℝ {e1}
  let hM : IsCoercive (innerSL ℝ (E := lp (fun _ : ℕ ↦ ℝ) 2)) := TauCeti.isCoercive_innerSL
  have he1_ne : e1 ≠ 0 := by
    intro h0
    have := lp.norm_single (E := fun _ : ℕ ↦ ℝ) (p := 2) (by norm_num) 1 (1 : ℝ)
    rw [show lp.single (E := fun _ : ℕ ↦ ℝ) 2 1 (1 : ℝ) = e1 from rfl, h0, norm_zero] at this
    norm_num at this
  have hdim : Module.finrank ℝ V_h = 1 := finrank_span_singleton he1_ne
  have hfin : FiniteDimensional ℝ V_h := Module.finite_of_finrank_pos (by omega)
  let ritzVal := hM.ritzEigval (fun u v ↦ real_inner_comm v u)
    harmonicDiagOp injective_harmonicDiagOp V_h
  let ritzVec := hM.ritzEigvec (fun u v ↦ real_inner_comm v u)
    harmonicDiagOp injective_harmonicDiagOp V_h
  have hw_eval : ∀ w ∈ V_h, ‖w‖ ^ 2 = 4 * ‖harmonicDiagOp w‖ ^ 2 := by
    intro w hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have ha1 : ‖a • e1‖ ^ 2 = a ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, lp.norm_single (by norm_num), norm_one, mul_one, sq_abs]
    have ha2 : ‖harmonicDiagOp (a • e1)‖ ^ 2 = a ^ 2 / 4 := by
      rw [map_smul, harmonicDiagOp_single 1, smul_smul, norm_smul, Real.norm_eq_abs,
        lp.norm_single (by norm_num), norm_one, mul_one, sq_abs]; ring
    rw [ha1, ha2]; ring
  have hr0 : ritzVal ⟨0, by omega⟩ = 4 := by
    let v0 := ritzVec ⟨0, by omega⟩
    have hJe : ‖harmonicDiagOp v0.val‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      exact hM.inner_ritzEigvec (fun u v ↦ real_inner_comm v u)
        harmonicDiagOp injective_harmonicDiagOp V_h ⟨0, by omega⟩ ⟨0, by omega⟩
    have heq := hM.ritzEigvec_apply_eq (fun u v ↦ real_inner_comm v u)
      harmonicDiagOp injective_harmonicDiagOp V_h ⟨0, by omega⟩ v0
    change ⟪v0.val, v0.val⟫_ℝ = ritzVal ⟨0, by omega⟩ *
      ⟪harmonicDiagOp v0.val, harmonicDiagOp v0.val⟫_ℝ at heq
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hJe, mul_one,
      hw_eval v0.val v0.property, hJe] at heq
    dsimp only [ritzVal]; linarith
  have hlam0 : hM.variationalEigval (fun u v ↦ real_inner_comm v u)
      harmonicDiagOp isCompactOperator_harmonicDiagOp denseRange_harmonicDiagOp
      lp.not_finite 0 = 1 := by
    simpa using variationalEigval_harmonicDiagOp hM 0
  have hnotCM : ¬ (∀ u : lp (fun _ : ℕ ↦ ℝ) 2,
      ‖harmonicDiagOp (u - (hM.ritzProj V_h u : lp (fun _ : ℕ ↦ ℝ) 2))‖ ^ 2 ≤
        (0 : ℝ) ^ 2 *
          innerSL ℝ (u - (hM.ritzProj V_h u : lp (fun _ : ℕ ↦ ℝ) 2))
            (u - (hM.ritzProj V_h u : lp (fun _ : ℕ ↦ ℝ) 2))) := by
    intro h
    have he0proj : (hM.ritzProj V_h e0 : lp (fun _ : ℕ ↦ ℝ) 2) = 0 := by
      refine congrArg Subtype.val
        (hM.eq_ritzProj_of_forall_ortho V_h (u := e0) (w := 0) ?_).symm
      intro v_h hv_h
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv_h
      change ⟪e0 - 0, a • e1⟫_ℝ = 0
      rw [sub_zero, inner_smul_right, lp.inner_single_left]
      simp [e1, lp.single_apply]
    have hu := h e0
    rw [he0proj, sub_zero, harmonicDiagOp_single 0] at hu
    norm_num [e0, lp.norm_single] at hu
  have hfalse : ¬ (ritzVal ⟨0, by omega⟩ / (1 + (0 : ℝ) ^ 2 * ritzVal ⟨0, by omega⟩) ≤
      hM.variationalEigval (fun u v ↦ real_inner_comm v u)
        harmonicDiagOp isCompactOperator_harmonicDiagOp denseRange_harmonicDiagOp
        lp.not_finite 0) := by
    rw [hr0, hlam0]; norm_num
  exact ⟨hM, hfin, hdim, hr0, hlam0, hnotCM, hfalse⟩

end Witnesses

end IsCoercive

end
