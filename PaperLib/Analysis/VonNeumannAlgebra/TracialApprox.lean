/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.VonNeumannAlgebra.BasicConstruction
public import PaperLib.Analysis.VonNeumannAlgebra.FiniteDimensional
public import PaperLib.Analysis.OperatorAlgebraClassification.CornerFactor
public import PaperLib.Analysis.OperatorAlgebraClassification.GroupVonNeumann

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.InnerProductSpace.Polar.Finite
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant
import TauCeti.Analysis.VonNeumannAlgebra.Kaplansky

/-!
# Finite-Dimensional Tracial Reduction, Polar Factorization, and AFD Unitary Approximation

This module provides three reusable tools for finite-dimensional and approximately
finite-dimensional (`IsAFD`) concrete von Neumann algebras `M : VonNeumannAlgebra H`:
1. **Faithful-support central reduction**: for any finite-dimensional von Neumann algebra `M` and
   any tracial state `τ : M →ₚ[ℂ] ℂ` (not assumed faithful), restricting to the sum `z ∈ M.center`
   of minimal central projections where `τ z_k > 0` yields a nontrivial finite-dimensional corner
   `M_z = z M z` with a faithful tracial state `τ_z` preserving all unitary correlation moments
   `τ_z((z U_j)^* (z U_i)) = τ(U_j^* U_i)`.
2. **Finite-dimensional unitary polar decomposition**: every contraction `x` in a
   finite-dimensional concrete von Neumann algebra `M` factors as `x = v * p` with `v ∈ unitary M`,
   `0 ≤ p ≤ 1`, and `p * p = star x * x`.
3. **AFD unitary correlation approximation**: for any concrete von Neumann algebra `R` satisfying
   `R.IsAFD` and any tracial vector state `τ(x) = ⟨ξ₀, x ξ₀⟩` on `R`, the correlation matrix
   `(τ(U_j^* U_i))` of any finite tuple of unitaries `U : Fin n → unitary R` is arbitrarily well
   approximated in every entry by correlation matrices from finite-dimensional concrete von Neumann
   subalgebras `M ≤ R`.

## Main declarations

* `VonNeumannAlgebra.exists_minimalCenterBlockHom`: full matrix block isomorphism `M_n(ℂ) →⋆ₙₐ[ℂ] M`
  onto a minimal central projection summand `z M`.
* `VonNeumannAlgebra.exists_faithful_tracialCorner_of_finiteDimensional`: faithful-support corner
  reduction preserving unitary tracial moments.
* `VonNeumannAlgebra.exists_unitary_mul_abs_eq_of_finiteDimensional`: unitary polar decomposition
  for contractions in finite-dimensional concrete von Neumann algebras.
* `VonNeumannAlgebra.exists_finiteDimensional_unitaries_approx_of_isAFD`: approximation of AFD
  unitary correlation matrices by finite-dimensional tracial unitary correlation matrices.

## References

* Michiya Mori, *On the shape of correlation matrices for unitaries*, arXiv:2308.03345 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder
open TauCeti Filter Topology

namespace VonNeumannAlgebra

section PositiveLinearHelpers

variable {A : Type*} [CStarAlgebra A] [PartialOrder A]

private lemma map_nonneg_im_zero (τ : A →ₚ[ℂ] ℂ) {x : A} (hx : 0 ≤ x) :
    0 ≤ (τ x).re ∧ (τ x).im = 0 := by
  have h := Complex.nonneg_iff.mp (map_nonneg τ hx)
  exact ⟨h.1, h.2.symm⟩

end PositiveLinearHelpers

universe u

section FaithfulSupportCorner

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isStarProjection_finset_sum_center {M : VonNeumannAlgebra H} {r : ℕ}
    (z : Fin r → H →L[ℂ] H) (hz_min : ∀ k, M.center.IsMinimalProj (z k))
    (hz_orth : ∀ k l, k ≠ l → z k * z l = 0) (S : Finset (Fin r)) :
    (∑ k ∈ S, z k) ∈ M.center ∧ IsStarProjection (∑ k ∈ S, z k) := by
  refine ⟨sum_mem fun k _ ↦ (hz_min k).1, ⟨?_, ?_⟩⟩
  · change (∑ k ∈ S, z k) * (∑ l ∈ S, z l) = ∑ k ∈ S, z k
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single k
      (fun l hl hlk ↦ hz_orth k l (Ne.symm hlk)) (fun h ↦ (h hk).elim)]
    exact (hz_min k).2.1.isIdempotentElem.eq
  · change star (∑ k ∈ S, z k) = ∑ k ∈ S, z k
    rw [star_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (hz_min k).2.1.isSelfAdjoint.star_eq

/-- For any minimal central projection `z` in a finite-dimensional concrete von Neumann algebra
`M`, the direct summand `z M` is `*`-isomorphic to `Matrix (Fin n) (Fin n) ℂ` for some `n > 0`
via an injective non-unital `*`-algebra homomorphism `Φ : Matrix (Fin n) (Fin n) ℂ →⋆ₙₐ[ℂ] M`
satisfying `Φ 1 = z`. -/
theorem exists_minimalCenterBlockHom {M : VonNeumannAlgebra H}
    [FiniteDimensional ℂ M] {z : H →L[ℂ] H} (hz : M.center.IsMinimalProj z) :
    ∃ (n : ℕ) (_ : 0 < n) (Φ : Matrix (Fin n) (Fin n) ℂ →⋆ₙₐ[ℂ] M),
      Function.Injective Φ ∧
      (∀ T : M, ∃ C : Matrix (Fin n) (Fin n) ℂ,
        (⟨z, M.center_le hz.1⟩ : M) * T = Φ C) ∧
      (∀ C : Matrix (Fin n) (Fin n) ℂ, (⟨z, M.center_le hz.1⟩ : M) * Φ C = Φ C) ∧
      Φ 1 = ⟨z, M.center_le hz.1⟩ := by
  classical
  obtain ⟨n, hn, v, hvM, he₀_min, hinit, horth, hsum, hexp⟩ :=
    exists_matrixUnits_of_isMinimalProj_center hz
  let e₀ : H →L[ℂ] H := star (v ⟨0, hn⟩) * v ⟨0, hn⟩
  have he₀ : IsStarProjection e₀ := he₀_min.2.1
  have hv_init : ∀ i, v i * e₀ = v i := fun i ↦ by
    have h : star (v i * (1 - e₀)) * (v i * (1 - e₀)) = 0 := by
      simp only [star_mul, star_sub, star_one, he₀.isSelfAdjoint.star_eq, mul_assoc]
      rw [← mul_assoc (star (v i)), hinit i, mul_sub, mul_one, he₀.isIdempotentElem.eq,
        sub_self, mul_zero]
    have hn0 := CStarRing.norm_star_mul_self (x := v i * (1 - e₀))
    rw [h, norm_zero, ← sq] at hn0
    exact (sub_eq_zero.mp (by
      simpa [mul_sub] using norm_eq_zero.mp (sq_eq_zero_iff.mp hn0.symm))).symm
  have hunit_mul : ∀ a b c d : Fin n,
      (v a * star (v b)) * (v c * star (v d)) = if b = c then v a * star (v d) else 0 := by
    intro a b c d
    by_cases hbc : b = c
    · subst hbc
      simp only [↓reduceIte]
      calc (v a * star (v b)) * (v b * star (v d))
          = (v a * (star (v b) * v b)) * star (v d) := by simp [mul_assoc]
        _ = v a * star (v d) := by rw [hinit b, hv_init a]
    · simp only [hbc, ↓reduceIte]
      calc (v a * star (v b)) * (v c * star (v d))
          = v a * (star (v b) * v c) * star (v d) := by simp [mul_assoc]
        _ = 0 := by rw [horth b c hbc, mul_zero, zero_mul]
  let Φ : Matrix (Fin n) (Fin n) ℂ →⋆ₙₐ[ℂ] M :=
    { toFun := fun C ↦ ⟨∑ i, ∑ j, C i j • (v i * star (v j)), sum_mem fun i _ ↦ sum_mem fun j _ ↦
        SMulMemClass.smul_mem _ (mul_mem (hvM i) (star_mem (hvM j)))⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun C D ↦ Subtype.ext <| by
        change ∑ i, ∑ j, (C i j + D i j) • (v i * star (v j)) =
          (∑ i, ∑ j, C i j • (v i * star (v j))) + ∑ i, ∑ j, D i j • (v i * star (v j))
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c C ↦ Subtype.ext <| by
        change ∑ i, ∑ j, (c * C i j) • (v i * star (v j)) =
          c • ∑ i, ∑ j, C i j • (v i * star (v j))
        simp only [Finset.smul_sum, smul_smul]
      map_mul' := fun C D ↦ Subtype.ext <| by
        change ∑ i, ∑ l, (C * D) i l • (v i * star (v l)) =
          (∑ i, ∑ j, C i j • (v i * star (v j))) * (∑ k, ∑ l, D k l • (v k * star (v l)))
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        have hrhs : (∑ j, (C i j • (v i * star (v j))) *
            ∑ k, ∑ l, D k l • (v k * star (v l))) =
            ∑ j, ∑ l, (C i j * D j l) • (v i * star (v l)) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.mul_sum, Finset.sum_eq_single j]
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [smul_mul_assoc, mul_smul_comm, smul_smul, hunit_mul i j j l,
                ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
            · intro k _ hkj
              rw [Finset.mul_sum]
              exact Finset.sum_eq_zero fun l _ ↦ by
                rw [smul_mul_assoc, mul_smul_comm, hunit_mul i j k l,
                  ite_eq_right_iff.mpr fun h ↦ (hkj h.symm).elim, smul_zero, smul_zero]
            · exact fun h ↦ (h (Finset.mem_univ j)).elim
        rw [hrhs, Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ ↦ by rw [Matrix.mul_apply, Finset.sum_smul]
      map_star' := fun C ↦ Subtype.ext <| by
        change ∑ i, ∑ j, (star C) i j • (v i * star (v j)) =
          star (∑ i, ∑ j, C i j • (v i * star (v j)))
        rw [star_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [star_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.star_apply, star_smul] }
  have hΦ1 : Φ 1 = ⟨z, M.center_le hz.1⟩ := Subtype.ext <| by
    change ∑ i, ∑ j, (1 : Matrix (Fin n) (Fin n) ℂ) i j • (v i * star (v j)) = z
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Matrix.one_apply_ne (Ne.symm hji)])
      (fun h ↦ (h (Finset.mem_univ i)).elim)]
    simp [Matrix.one_apply_eq]
  have hΦ_z : ∀ C : Matrix (Fin n) (Fin n) ℂ, (⟨z, M.center_le hz.1⟩ : M) * Φ C = Φ C := fun C ↦ by
    rw [← hΦ1, ← map_mul, one_mul]
  have hΦ_inj : Function.Injective Φ := fun C₁ C₂ hC ↦ by
    have hz_eq : z * (Φ C₂).val = (Φ C₂).val := congrArg Subtype.val (hΦ_z C₂)
    obtain ⟨_, _, huniq⟩ := hexp (Φ C₂).val (Φ C₂).property
    have h1 : z * (Φ C₂).val = ∑ i, ∑ j, C₁ i j • (v i * star (v j)) := by
      rw [hz_eq, ← hC]; rfl
    have h2 : z * (Φ C₂).val = ∑ i, ∑ j, C₂ i j • (v i * star (v j)) := hz_eq
    exact (huniq C₁ h1).trans (huniq C₂ h2).symm
  exact ⟨n, hn, Φ, hΦ_inj, fun T ↦ by
    obtain ⟨C, hC, _⟩ := hexp T.val T.property
    exact ⟨C, Subtype.ext hC⟩, hΦ_z, hΦ1⟩

private lemma tracial_matrix_functional_eq {n : ℕ} [NeZero n]
    (φ : Matrix (Fin n) (Fin n) ℂ →ₚ[ℂ] ℂ)
    (hφ_tr : ∀ C D : Matrix (Fin n) (Fin n) ℂ, φ (C * D) = φ (D * C))
    (C : Matrix (Fin n) (Fin n) ℂ) :
    φ C = φ 1 * Matrix.normalizedTrace n C := by
  let E : Fin n → Fin n → Matrix (Fin n) (Fin n) ℂ := fun i j ↦ Matrix.single i j 1
  let z0 : Fin n := 0
  have hE_mul : ∀ i j k l : Fin n, E i j * E k l = if j = k then E i l else 0 := by
    intro i j k l
    by_cases hjk : j = k
    · subst hjk; simp [E, Matrix.single_mul_single_same]
    · simp [E, Matrix.single_mul_single_of_ne _ _ _ _ hjk, hjk]
  have hE_val (i j : Fin n) : φ (E i j) = if i = j then φ (E z0 z0) else 0 := by
    rw [show E i j = E i z0 * E z0 j by simpa using (hE_mul i z0 z0 j).symm,
      hφ_tr (E i z0) (E z0 j)]
    by_cases hij : i = j
    · subst hij; simp [hE_mul z0 i i z0]
    · simp [hE_mul z0 j i z0, Ne.symm hij, hij]
  have hdiag : φ (E z0 z0) = (n : ℂ)⁻¹ * φ 1 := by
    have h1 : φ 1 = (n : ℂ) * φ (E z0 z0) := by
      have hone : (1 : Matrix (Fin n) (Fin n) ℂ) = ∑ i : Fin n, E i i := by
        ext a b
        rw [Matrix.sum_apply]
        by_cases hab : a = b
        · subst hab
          rw [Finset.sum_eq_single a (fun k _ hka ↦ by simp [E, hka]) (by simp)]
          simp [E]
        · rw [Matrix.one_apply_ne hab, Finset.sum_eq_zero fun k _ ↦ by
            by_cases hka : k = a <;> simp [E, hka, hab]]
      rw [hone, map_sum]
      calc ∑ i : Fin n, φ (E i i) = ∑ _i : Fin n, φ (E z0 z0) :=
            Finset.sum_congr rfl fun i _ ↦ by simp [hE_val i i]
        _ = (n : ℂ) * φ (E z0 z0) := by simp
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    rw [h1, ← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
  have hdecomp : C = ∑ i : Fin n, ∑ j : Fin n, C i j • E i j := by
    ext a b
    rw [Matrix.sum_apply, Finset.sum_eq_single a]
    · rw [Matrix.sum_apply, Finset.sum_eq_single b]
      · simp [E]
      · intro j _ hjb; simp [E, hjb]
      · simp
    · intro i _ hia
      rw [Matrix.sum_apply]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [E, hia]
    · simp
  calc φ C = φ (∑ i : Fin n, ∑ j : Fin n, C i j • E i j) := by conv_lhs => rw [hdecomp]
    _ = ∑ i : Fin n, ∑ j : Fin n, C i j * φ (E i j) := by
        simp [map_smul, smul_eq_mul]
    _ = ∑ i : Fin n, C i i * φ (E z0 z0) := Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [hE_val]; simp [hji.symm])
          (by simp), hE_val]
        simp
    _ = φ 1 * ((n : ℂ)⁻¹ * Matrix.trace C) := by
        rw [← Finset.sum_mul, hdiag, Matrix.trace]
        change (∑ i : Fin n, C i i) * ((n : ℂ)⁻¹ * φ 1) = φ 1 * ((n : ℂ)⁻¹ * ∑ i : Fin n, C i i)
        ring
    _ = φ 1 * Matrix.normalizedTrace n C := rfl

private lemma coe_sum_vonNeumann {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    [CompleteSpace H'] {M : VonNeumannAlgebra H'} {ι : Type*} (s : Finset ι) (f : ι → M) :
    ((∑ i ∈ s, f i : M) : H' →L[ℂ] H') = ∑ i ∈ s, (f i : H' →L[ℂ] H') := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMemClass.coe_add, ih]

private lemma cornerEmbed_add {M : VonNeumannAlgebra H} {p : H →L[ℂ] H}
    (hpM : p ∈ M) (hp : IsStarProjection p)
    (x y : cornerVonNeumannAlgebra M hpM hp) :
    cornerEmbed M hpM hp (x + y) = cornerEmbed M hpM hp x + cornerEmbed M hpM hp y :=
  Subtype.ext (liftCornerOp_add p x.val y.val)

private lemma cornerEmbed_sub {M : VonNeumannAlgebra H} {p : H →L[ℂ] H}
    (hpM : p ∈ M) (hp : IsStarProjection p)
    (x y : cornerVonNeumannAlgebra M hpM hp) :
    cornerEmbed M hpM hp (x - y) = cornerEmbed M hpM hp x - cornerEmbed M hpM hp y := by
  apply eq_sub_of_add_eq
  rw [← cornerEmbed_add, sub_add_cancel]

private lemma cornerEmbed_smul {M : VonNeumannAlgebra H} {p : H →L[ℂ] H}
    (hpM : p ∈ M) (hp : IsStarProjection p) (c : ℂ)
    (x : cornerVonNeumannAlgebra M hpM hp) :
    cornerEmbed M hpM hp (c • x) = c • cornerEmbed M hpM hp x :=
  Subtype.ext (liftCornerOp_smul p c x.val)

private lemma cornerEmbed_mul {M : VonNeumannAlgebra H} {p : H →L[ℂ] H}
    (hpM : p ∈ M) (hp : IsStarProjection p)
    (x y : cornerVonNeumannAlgebra M hpM hp) :
    cornerEmbed M hpM hp (x * y) = cornerEmbed M hpM hp x * cornerEmbed M hpM hp y :=
  Subtype.ext (liftCornerOp_mul p x.val y.val)

private lemma cornerEmbed_star {M : VonNeumannAlgebra H} {p : H →L[ℂ] H}
    (hpM : p ∈ M) (hp : IsStarProjection p)
    (x : cornerVonNeumannAlgebra M hpM hp) :
    cornerEmbed M hpM hp (star x) = star (cornerEmbed M hpM hp x) :=
  Subtype.ext (liftCornerOp_star p x.val)

private lemma map_star_mul_eq_zero_of_map_star_mul_self_eq_zero
    {M : VonNeumannAlgebra H} (τ : M →ₚ[ℂ] ℂ) {a b : M}
    (ha : τ (star a * a) = 0) : τ (star a * b) = 0 := by
  by_contra hne
  let c : ℂ := -(τ (star a * b))
  have hcs_real : ∀ t : ℝ,
      0 ≤ (τ (star ((t : ℂ) • (c • a) + b) * ((t : ℂ) • (c • a) + b))).re := fun t ↦
    (Complex.nonneg_iff.mp (map_nonneg τ (star_mul_self_nonneg _))).1
  have hexpand : ∀ t : ℝ,
      τ (star ((t : ℂ) • (c • a) + b) * ((t : ℂ) • (c • a) + b)) =
        (t : ℂ) * (star c * τ (star a * b)) + (t : ℂ) * (c * τ (star b * a)) +
          τ (star b * b) := fun t ↦ by
    have hzero1 : τ (star ((t : ℂ) • (c • a)) * ((t : ℂ) • (c • a))) = 0 := by
      rw [star_smul, star_smul, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
        map_smul, map_smul, map_smul, map_smul, ha, smul_zero, smul_zero, smul_zero, smul_zero]
    have hba : τ (star ((t : ℂ) • (c • a)) * b) = (t : ℂ) * (star c * τ (star a * b)) := by
      rw [star_smul, star_smul, smul_mul_assoc, smul_mul_assoc, map_smul, map_smul,
        Complex.star_def, Complex.conj_ofReal, smul_eq_mul, smul_eq_mul]
    have hab : τ (star b * ((t : ℂ) • (c • a))) = (t : ℂ) * (c * τ (star b * a)) := by
      rw [mul_smul_comm, mul_smul_comm, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [star_add, add_mul, mul_add, mul_add, map_add, map_add, map_add, hzero1, zero_add,
      hba, hab]
    ring
  have hconj : τ (star b * a) = star (τ (star a * b)) := by
    have hnn_plus := (Complex.nonneg_iff.mp (map_nonneg τ (star_mul_self_nonneg (a + b)))).2
    have hnn_i := (Complex.nonneg_iff.mp (map_nonneg τ
      (star_mul_self_nonneg (Complex.I • a + b)))).2
    have hbb_im : (τ (star b * b)).im = 0 :=
      (Complex.nonneg_iff.mp (map_nonneg τ (star_mul_self_nonneg b))).2.symm
    have h1 : (τ (star a * b)).im + (τ (star b * a)).im = 0 := by
      have hsub : star (a + b) * (a + b) = star a * a + star a * b + star b * a + star b * b := by
        rw [star_add, add_mul, mul_add, mul_add]; abel
      rw [hsub, map_add, map_add, map_add, ha, zero_add, Complex.add_im, Complex.add_im,
        hbb_im, add_zero] at hnn_plus
      exact hnn_plus.symm
    have h2 : -(τ (star a * b)).re + (τ (star b * a)).re = 0 := by
      have hsub : star (Complex.I • a + b) * (Complex.I • a + b) =
          star (Complex.I • a) * (Complex.I • a) + star (Complex.I • a) * b +
            star b * (Complex.I • a) + star b * b := by
        rw [star_add, add_mul, mul_add, mul_add]; abel
      have haI : τ (star (Complex.I • a) * (Complex.I • a)) = 0 := by
        rw [star_smul, smul_mul_assoc, mul_smul_comm, map_smul, map_smul, ha, smul_zero, smul_zero]
      rw [hsub, map_add, map_add, map_add, haI, zero_add, star_smul, smul_mul_assoc, mul_smul_comm,
        map_smul, map_smul, Complex.star_def, Complex.conj_I, smul_eq_mul, smul_eq_mul,
        neg_mul, Complex.add_im, Complex.add_im, hbb_im, add_zero] at hnn_i
      simp only [Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, zero_add] at hnn_i
      exact hnn_i.symm
    apply Complex.ext
    · rw [Complex.star_def, Complex.conj_re]; linarith
    · rw [Complex.star_def, Complex.conj_im]; linarith
  have hnorm2 : 0 < ‖τ (star a * b)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  let t : ℝ := ((τ (star b * b)).re + 1) / (2 * ‖τ (star a * b)‖ ^ 2)
  have hge := hcs_real t
  rw [hexpand t, hconj] at hge
  have hprod : star c * τ (star a * b) = -((‖τ (star a * b)‖ ^ 2 : ℝ) : ℂ) := by
    dsimp [c]
    rw [map_neg, neg_mul, Complex.conj_mul']
    push_cast; rfl
  have hprod2 : c * star (τ (star a * b)) = -((‖τ (star a * b)‖ ^ 2 : ℝ) : ℂ) := by
    dsimp [c]
    rw [neg_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hprod, hprod2] at hge
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
    sub_zero, zero_mul] at hge
  have ht_eval : t * (2 * ‖τ (star a * b)‖ ^ 2) = (τ (star b * b)).re + 1 :=
    div_mul_cancel₀ _ (by positivity)
  linarith

/-- **Finite-dimensional faithful-support tracial reduction:** given a finite-dimensional
concrete von Neumann algebra `M` with any tracial state `τ : M →ₚ[ℂ] ℂ`, restricting to the
support central projection `z ∈ M.center` produces a nontrivial finite-dimensional concrete von
Neumann algebra `M_z` equipped with a faithful tracial state `τ_z` preserving all tracial moments
along a unital `*`-homomorphism `π : M →⋆ₐ[ℂ] M_z`. -/
theorem exists_faithful_tracialCorner_of_finiteDimensional
    (M : VonNeumannAlgebra H) [FiniteDimensional ℂ M] {τ : M →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) :
    ∃ (H' : Type u) (_ : NormedAddCommGroup H') (_ : InnerProductSpace ℂ H')
      (_ : CompleteSpace H') (M' : VonNeumannAlgebra H') (_ : FiniteDimensional ℂ M')
      (_ : Nontrivial M') (τ' : M' →ₚ[ℂ] ℂ) (π : M →⋆ₐ[ℂ] M'),
      τ'.IsTracialState ∧ τ'.IsFaithful ∧ ∀ x : M, τ' (π x) = τ x := by
  classical
  obtain ⟨r, z, hz_min, hz_orth, hz_sum⟩ := exists_central_decomp_of_finiteDimensional M
  let zM : Fin r → M := fun k ↦ ⟨z k, M.center_le (hz_min k).1⟩
  let S : Finset (Fin r) := Finset.univ.filter fun k ↦ 0 < (τ (zM k)).re
  let z_pos : H →L[ℂ] H := ∑ k ∈ S, z k
  have hz_pos_pair := isStarProjection_finset_sum_center z hz_min hz_orth S
  have hz_pos_M : z_pos ∈ M := M.center_le hz_pos_pair.1
  have hz_pos_proj : IsStarProjection z_pos := hz_pos_pair.2
  have hz_rem_zero : τ ⟨1 - z_pos, sub_mem (one_mem M) hz_pos_M⟩ = 0 := by
    have hrem_eq : (⟨1 - z_pos, sub_mem (one_mem M) hz_pos_M⟩ : M) = ∑ k ∈ Sᶜ, zM k := by
      apply Subtype.ext
      rw [coe_sum_vonNeumann]
      change (1 : H →L[ℂ] H) - ∑ k ∈ S, z k = ∑ k ∈ Sᶜ, z k
      rw [← hz_sum, ← Finset.sum_add_sum_compl S z]
      abel
    rw [hrem_eq, map_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_proj : IsStarProjection (zM k) :=
      ⟨Subtype.ext (hz_min k).2.1.isIdempotentElem.eq,
        Subtype.ext (hz_min k).2.1.isSelfAdjoint.star_eq⟩
    have hnn := map_nonneg_im_zero τ hk_proj.nonneg
    have hle0 : (τ (zM k)).re ≤ 0 := by
      have hk_not : k ∉ S := Finset.mem_compl.mp hk
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk_not
      exact hk_not
    exact Complex.ext (le_antisymm hle0 hnn.1) hnn.2
  let z_posM : M := ⟨z_pos, hz_pos_M⟩
  have hτ_zpos : τ z_posM = 1 := by
    have h1 : z_posM + ⟨1 - z_pos, sub_mem (one_mem M) hz_pos_M⟩ = 1 :=
      Subtype.ext (by simp [z_posM])
    have hsum := congrArg τ h1
    rw [map_add, hz_rem_zero, add_zero, hτ.map_one] at hsum
    exact hsum
  let Mz := cornerVonNeumannAlgebra M hz_pos_M hz_pos_proj
  let ι := cornerEmbed M hz_pos_M hz_pos_proj
  have hMz_fin : FiniteDimensional ℂ Mz := by
    let embLM : Mz →ₗ[ℂ] M :=
      { toFun := ι
        map_add' := cornerEmbed_add hz_pos_M hz_pos_proj
        map_smul' := cornerEmbed_smul hz_pos_M hz_pos_proj }
    exact FiniteDimensional.of_injective embLM (cornerEmbed_injective M hz_pos_M hz_pos_proj)
  have hMz_nt : Nontrivial Mz := ⟨⟨1, 0, fun h ↦ by
    have h2 : z_posM = 0 := Subtype.ext <| by
      have h1' : (ι 1 : M).val = (ι 0 : M).val := congrArg (fun x : Mz ↦ (ι x : M).val) h
      have hl : (ι 1 : M).val = z_pos := by
        change liftCornerOp z_pos 1 = z_pos
        exact liftCornerOp_one hz_pos_proj
      have hr : (ι 0 : M).val = 0 := by rw [map_zero ι]; rfl
      exact hl.symm.trans (h1'.trans hr)
    have h3 := congrArg τ h2
    rw [hτ_zpos, map_zero] at h3
    exact one_ne_zero h3⟩⟩
  have hι_mono : Monotone ι := fun x y hxy ↦ by
    rw [← sub_nonneg, ← cornerEmbed_sub hz_pos_M hz_pos_proj]
    have hpos : (0 : cornerSubspace z_pos →L[ℂ] cornerSubspace z_pos) ≤ y.val - x.val :=
      sub_nonneg.mpr (Subtype.coe_le_coe.mpr hxy)
    change (0 : M) ≤ ι (y - x)
    rw [← Subtype.coe_le_coe, ZeroMemClass.coe_zero]
    change (0 : H →L[ℂ] H) ≤ liftCornerOp z_pos (y.val - x.val)
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff] at hpos ⊢
    refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (by
      rw [isSelfAdjoint_iff, ← liftCornerOp_star]
      exact congrArg (liftCornerOp z_pos)
        (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hpos.1)),
      fun v ↦ ?_⟩
    let Pz := (cornerSubspace z_pos).orthogonalProjectionOnto
    have hv_split : v = (Pz v : H) + (v - (Pz v : H)) := by abel
    have horth_v : v - (Pz v : H) ∈ (cornerSubspace z_pos)ᗮ :=
      Submodule.sub_starProjection_mem_orthogonal v
    have hinner : ⟪liftCornerOp z_pos (y.val - x.val) v, v⟫_ℂ =
        ⟪(y.val - x.val) (Pz v), Pz v⟫_ℂ := by
      rw [liftCornerOp_apply]
      calc ⟪((y.val - x.val) (Pz v) : H), v⟫_ℂ
          = ⟪((y.val - x.val) (Pz v) : H), (Pz v : H) + (v - (Pz v : H))⟫_ℂ := by
            rw [← hv_split]
        _ = ⟪((y.val - x.val) (Pz v) : H), (Pz v : H)⟫_ℂ +
              ⟪((y.val - x.val) (Pz v) : H), v - (Pz v : H)⟫_ℂ := inner_add_right _ _ _
        _ = ⟪(y.val - x.val) (Pz v), Pz v⟫_ℂ := by
            rw [(Submodule.mem_orthogonal (cornerSubspace z_pos) (v - (Pz v : H))).mp horth_v _
              ((y.val - x.val) (Pz v)).property, add_zero]; rfl
    rw [hinner]
    exact hpos.2 _
  let τz : Mz →ₚ[ℂ] ℂ :=
    { toFun := fun x ↦ τ (ι x)
      map_add' := fun x y ↦ by rw [cornerEmbed_add hz_pos_M hz_pos_proj, map_add]
      map_smul' := fun c x ↦ by rw [cornerEmbed_smul hz_pos_M hz_pos_proj, map_smul]; rfl
      monotone' := fun x y hxy ↦ OrderHomClass.mono τ (hι_mono hxy) }
  have hτz_tr : τz.IsTracialState := by
    refine ⟨?_, fun x y ↦ ?_⟩
    · change τ ⟨liftCornerOp z_pos 1, _⟩ = 1
      rw [show (⟨liftCornerOp z_pos 1, (1 : Mz).property⟩ : M) = z_posM from
        Subtype.ext (liftCornerOp_one hz_pos_proj), hτ_zpos]
    · change τ (ι (x * y)) = τ (ι (y * x))
      rw [cornerEmbed_mul hz_pos_M hz_pos_proj, cornerEmbed_mul hz_pos_M hz_pos_proj,
        hτ.map_mul_comm]
  have hzk_disj : ∀ k ∉ S, zM k * z_posM = 0 := fun k hk ↦ Subtype.ext <| by
    change z k * ∑ l ∈ S, z l = 0
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun l hl ↦ hz_orth k l (fun heq ↦ hk (heq ▸ hl))
  have hτz_faith : τz.IsFaithful := by
    intro x hx
    let a : M := ι x
    have ha_tr : τ (star a * a) = 0 := by
      change τ (ι (star x * x)) = 0 at hx
      rw [cornerEmbed_mul hz_pos_M hz_pos_proj, cornerEmbed_star hz_pos_M hz_pos_proj] at hx
      exact hx
    have hza : z_posM * a = a := Subtype.ext (mul_liftCornerOp_eq hz_pos_proj x.val).1
    have hzk_a_zero : ∀ k : Fin r, zM k * a = 0 := fun k ↦ by
      by_cases hk : k ∈ S
      · obtain ⟨n, hn, Φ, _, hexp, _, hΦ1⟩ := exists_minimalCenterBlockHom (hz_min k)
        have _ : NeZero n := ⟨hn.ne'⟩
        let φ : Matrix (Fin n) (Fin n) ℂ →ₚ[ℂ] ℂ :=
          { toFun := fun C ↦ τ (Φ C)
            map_add' := fun C D ↦ by rw [map_add Φ, map_add]
            map_smul' := fun c C ↦ by rw [map_smul Φ, map_smul]; rfl
            monotone' := fun C D hCD ↦ by
              apply OrderHomClass.mono τ
              rw [← sub_nonneg, ← map_sub Φ]
              obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr hCD)
              rw [hB, map_mul Φ, map_star Φ]
              exact star_mul_self_nonneg _ }
        have hφ_tr : ∀ C D : Matrix (Fin n) (Fin n) ℂ, φ (C * D) = φ (D * C) := fun C D ↦ by
          change τ (Φ (C * D)) = τ (Φ (D * C))
          rw [map_mul Φ, map_mul Φ, hτ.map_mul_comm]
        have hφ1_ne : φ 1 ≠ 0 := by
          have hk_pos : 0 < (τ (zM k)).re := (Finset.mem_filter.mp hk).2
          have h1 : φ 1 = τ (zM k) := congrArg τ hΦ1
          intro h0
          rw [h0] at h1
          have hre := congrArg Complex.re h1
          rw [Complex.zero_re] at hre
          linarith
        obtain ⟨C, hC⟩ := hexp a
        have hzk_comm : ∀ y : M, zM k * y = y * zM k := fun y ↦
          Subtype.ext (mem_commutant_iff.mp (mem_center_iff.mp
              (hz_min k).1).2 y.val y.property).symm
        have h1zk_comm : ∀ y : M, (1 - zM k) * y = y * (1 - zM k) := fun y ↦ by
          rw [sub_mul, mul_sub, one_mul, mul_one, hzk_comm y]
        have hzk_proj : IsStarProjection (zM k) :=
          ⟨Subtype.ext (hz_min k).2.1.isIdempotentElem.eq,
            Subtype.ext (hz_min k).2.1.isSelfAdjoint.star_eq⟩
        have hle_aa : zM k * (star a * a) ≤ star a * a := by
          rw [← sub_nonneg]
          have hsub_eq : star a * a - zM k * (star a * a) =
              star (a * (1 - zM k)) * (a * (1 - zM k)) := by
            calc star a * a - zM k * (star a * a)
                = (1 - zM k) * (star a * a) := by rw [sub_mul, one_mul]
              _ = ((1 - zM k) * (1 - zM k)) * (star a * a) := by
                  rw [hzk_proj.one_sub.isIdempotentElem.eq]
              _ = (1 - zM k) * (star a * ((1 - zM k) * a)) := by
                  rw [mul_assoc (1 - zM k), ← mul_assoc (1 - zM k) (star a), h1zk_comm (star a),
                    mul_assoc (star a)]
              _ = ((1 - zM k) * star a) * ((1 - zM k) * a) := by simp only [mul_assoc]
              _ = star (a * (1 - zM k)) * (a * (1 - zM k)) := by
                  rw [star_mul, hzk_proj.one_sub.isSelfAdjoint.star_eq, h1zk_comm a]
          rw [hsub_eq]
          exact star_mul_self_nonneg _
        have hnn_zk : 0 ≤ zM k * (star a * a) := by
          have heq : zM k * (star a * a) = star (zM k * a) * (zM k * a) := by
            rw [star_mul, hzk_proj.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc (zM k) (star a),
              hzk_comm (star a), mul_assoc (star a), ← mul_assoc (zM k) (zM k),
              hzk_proj.isIdempotentElem.eq]
          rw [heq]
          exact star_mul_self_nonneg _
        have hφCC : φ (star C * C) = 0 := by
          have h1 : τ (zM k * (star a * a)) = 0 := by
            have hmono1 := OrderHomClass.mono τ hnn_zk
            have hmono2 := OrderHomClass.mono τ hle_aa
            rw [map_zero] at hmono1
            rw [ha_tr] at hmono2
            exact le_antisymm hmono2 hmono1
          have heq : Φ (star C * C) = zM k * (star a * a) := by
            rw [map_mul Φ, map_star Φ, ← hC, star_mul, hzk_proj.isSelfAdjoint.star_eq, mul_assoc,
              ← mul_assoc (zM k) (star a), hzk_comm (star a), mul_assoc (star a),
              ← mul_assoc (zM k) (zM k), hzk_proj.isIdempotentElem.eq]
          change τ (Φ (star C * C)) = 0
          rw [heq, h1]
        rw [tracial_matrix_functional_eq φ hφ_tr (star C * C), mul_eq_zero] at hφCC
        have hC0 : C = 0 := Matrix.isFaithful_normalizedTrace n C (hφCC.resolve_left hφ1_ne)
        rw [hC, hC0, map_zero Φ]
      · calc zM k * a = zM k * (z_posM * a) := by rw [hza]
          _ = (zM k * z_posM) * a := (mul_assoc _ _ _).symm
          _ = 0 := by rw [hzk_disj k hk, zero_mul]
    have ha0 : a = 0 := by
      have hsum_zM : ∑ k : Fin r, zM k = 1 := Subtype.ext <| by
        rw [coe_sum_vonNeumann]
        exact hz_sum
      calc a = (∑ k : Fin r, zM k) * a := by rw [hsum_zM, one_mul]
        _ = ∑ k : Fin r, zM k * a := Finset.sum_mul _ _ _
        _ = 0 := Finset.sum_eq_zero fun k _ ↦ hzk_a_zero k
    exact cornerEmbed_injective M hz_pos_M hz_pos_proj (ha0.trans (map_zero ι).symm)
  let π : M →⋆ₐ[ℂ] Mz :=
    { toFun := fun x ↦
        ⟨compressOp z_pos x.val, compressOp_mem_cornerVonNeumannAlgebra hz_pos_M hz_pos_proj
            x.property⟩
      map_one' := Subtype.ext <| by
        change compressOp z_pos 1 = 1
        ext v
        change ((cornerSubspace z_pos).orthogonalProjectionOnto v.val : H) = v.val
        rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
      map_mul' := fun x y ↦ Subtype.ext <| by
        apply Function.LeftInverse.injective (compressOp_liftCornerOp z_pos)
        change liftCornerOp z_pos (compressOp z_pos (x.val * y.val)) =
          liftCornerOp z_pos (compressOp z_pos x.val * compressOp z_pos y.val)
        rw [liftCornerOp_mul, liftCornerOp_compressOp hz_pos_proj,
          liftCornerOp_compressOp hz_pos_proj, liftCornerOp_compressOp hz_pos_proj]
        have hzx : z_pos * x.val = x.val * z_pos :=
          (mem_commutant_iff.mp (mem_center_iff.mp hz_pos_pair.1).2 x.val x.property).symm
        calc z_pos * (x.val * y.val) * z_pos
            = z_pos * (x.val * z_pos) * y.val * z_pos := by
                rw [← hzx, ← mul_assoc z_pos z_pos, hz_pos_proj.isIdempotentElem.eq]
                simp only [mul_assoc]
          _ = z_pos * (x.val * (z_pos * z_pos)) * y.val * z_pos := by
                rw [hz_pos_proj.isIdempotentElem.eq]
          _ = (z_pos * x.val * z_pos) * (z_pos * y.val * z_pos) := by simp only [mul_assoc]
      map_zero' := Subtype.ext <| by ext v; simp [compressOp_apply]
      map_add' := fun x y ↦ Subtype.ext <| by ext v; simp [compressOp_apply]
      commutes' := fun c ↦ Subtype.ext <| by
        ext v
        change ((cornerSubspace z_pos).orthogonalProjectionOnto (c • v.val) : H) = c • v.val
        rw [map_smul, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]; rfl
      map_star' := fun x ↦ Subtype.ext <| by
        apply Function.LeftInverse.injective (compressOp_liftCornerOp z_pos)
        change liftCornerOp z_pos (compressOp z_pos (star x.val)) =
          liftCornerOp z_pos (star (compressOp z_pos x.val))
        rw [liftCornerOp_star, liftCornerOp_compressOp hz_pos_proj,
          liftCornerOp_compressOp hz_pos_proj, star_mul, star_mul,
          hz_pos_proj.isSelfAdjoint.star_eq, mul_assoc] }
  refine ⟨cornerSubspace z_pos, inferInstance, inferInstance, inferInstance, Mz, hMz_fin,
    hMz_nt, τz, π, hτz_tr, hτz_faith, fun x ↦ ?_⟩
  have hlift : ι (π x) = z_posM * x := Subtype.ext <| by
    change liftCornerOp z_pos (compressOp z_pos x.val) = z_pos * x.val
    rw [liftCornerOp_compressOp hz_pos_proj, mul_assoc,
      mem_commutant_iff.mp (mem_center_iff.mp hz_pos_pair.1).2 x.val x.property, ← mul_assoc,
      hz_pos_proj.isIdempotentElem.eq]
  change τ (ι (π x)) = τ x
  rw [hlift]
  have hdiff : x - z_posM * x = (1 - z_posM) * x := by rw [sub_mul, one_mul]
  have hrem0 : τ ((1 - z_posM) * x) = 0 := by
    have h1z_proj : IsStarProjection (1 - z_posM) :=
      ⟨Subtype.ext hz_pos_proj.one_sub.isIdempotentElem.eq,
        Subtype.ext hz_pos_proj.one_sub.isSelfAdjoint.star_eq⟩
    have h1z_sq : τ (star (1 - z_posM) * (1 - z_posM)) = 0 := by
      rw [h1z_proj.isSelfAdjoint.star_eq, h1z_proj.isIdempotentElem.eq]
      exact hz_rem_zero
    simpa [h1z_proj.isSelfAdjoint.star_eq] using
      map_star_mul_eq_zero_of_map_star_mul_self_eq_zero τ (b := x) h1z_sq
  have hsub0 : τ x - τ (z_posM * x) = 0 := by rw [← map_sub, hdiff, hrem0]
  exact (sub_eq_zero.mp hsub0).symm

end FaithfulSupportCorner

section FiniteDimPolarDecomposition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma exists_matrix_unitary_polar {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ (V : unitary (Matrix (Fin n) (Fin n) ℂ)) (B : Matrix (Fin n) (Fin n) ℂ),
      Bᴴ = B ∧ (B * B) * (B * B) = Aᴴ * A ∧ (V : Matrix (Fin n) (Fin n) ℂ) * (B * B) = A := by
  let e := LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (Fin n) ℂ)
  let L : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) := e.symm A
  obtain ⟨U, hU⟩ := L.exists_linearIsometryEquiv_eqOn_polarFactor rfl
  let V_mat : Matrix (Fin n) (Fin n) ℂ := e U.toLinearMap
  have hU_adj : U.toLinearMap.adjoint ∘ₗ U.toLinearMap = 1 := by
    rw [U.adjoint_toLinearMap_eq_symm]
    ext x; simp
  have hU_adj' : U.toLinearMap ∘ₗ U.toLinearMap.adjoint = 1 := by
    rw [U.adjoint_toLinearMap_eq_symm]
    ext x; simp
  have hV_unit : V_mat ∈ unitary (Matrix (Fin n) (Fin n) ℂ) := by
    rw [Unitary.mem_iff]
    constructor
    · change star (e U.toLinearMap) * e U.toLinearMap = 1
      rw [← map_star, ← map_mul, Module.End.mul_eq_comp, LinearMap.star_eq_adjoint, hU_adj,
        map_one]
    · change e U.toLinearMap * star (e U.toLinearMap) = 1
      rw [← map_star, ← map_mul, Module.End.mul_eq_comp, LinearMap.star_eq_adjoint, hU_adj',
        map_one]
  let B : Matrix (Fin n) (Fin n) ℂ := e L.isPositive_operatorAbs.sqrt
  have hB_sa : Bᴴ = B := by
    change star (e L.isPositive_operatorAbs.sqrt) = _
    rw [← map_star, LinearMap.star_eq_adjoint, L.isPositive_operatorAbs.sqrt_isSymmetric.adjoint_eq]
  have hB_sq : B * B = e L.operatorAbs := by
    change e L.isPositive_operatorAbs.sqrt * e L.isPositive_operatorAbs.sqrt = _
    rw [← map_mul, Module.End.mul_eq_comp, L.isPositive_operatorAbs.sqrt_sq]
  have hsq : (B * B) * (B * B) = Aᴴ * A := by
    rw [hB_sq, ← map_mul, Module.End.mul_eq_comp, L.operatorAbs_sq, ← Module.End.mul_eq_comp,
      map_mul, show e L.adjoint = star (e L) from map_star e L,
      show e L = A from e.apply_symm_apply A]
    rfl
  have hprod : V_mat * (B * B) = A := by
    rw [hB_sq]
    change e U.toLinearMap * e L.operatorAbs = A
    rw [← map_mul, Module.End.mul_eq_comp]
    have hcomp : U.toLinearMap ∘ₗ L.operatorAbs = L := by
      ext x
      have hx : L.operatorAbs x ∈ L.kerᗮ := by
        rw [← L.range_operatorAbs]
        exact ⟨x, rfl⟩
      change (U (L.operatorAbs x)).ofLp _ = (L x).ofLp _
      rw [hU hx, L.polarFactor_operatorAbs_apply]
    rw [hcomp]
    exact e.apply_symm_apply A
  exact ⟨⟨V_mat, hV_unit⟩, B, hB_sa, hsq, hprod⟩

/-- **Finite-dimensional unitary polar decomposition:** every contraction `x` in a
finite-dimensional concrete von Neumann algebra `M : VonNeumannAlgebra H` factors as
`x = (v : M) * p` with `v : unitary M`, `0 ≤ p ≤ 1`, and `p * p = star x * x`. -/
theorem exists_unitary_mul_abs_eq_of_finiteDimensional {M : VonNeumannAlgebra H}
    [FiniteDimensional ℂ M] {x : M} (hx : ‖x‖ ≤ 1) :
    ∃ (v : unitary M) (p : M), 0 ≤ p ∧ p ≤ 1 ∧ p * p = star x * x ∧ (v : M) * p = x := by
  classical
  obtain ⟨r, z, hz_min, hz_orth, hz_sum⟩ := exists_central_decomp_of_finiteDimensional M
  let zM : Fin r → M := fun k ↦ ⟨z k, M.center_le (hz_min k).1⟩
  have hzk_proj : ∀ k : Fin r, IsStarProjection (zM k) := fun k ↦
    ⟨Subtype.ext (hz_min k).2.1.isIdempotentElem.eq,
      Subtype.ext (hz_min k).2.1.isSelfAdjoint.star_eq⟩
  have hzk_comm : ∀ (k : Fin r) (y : M), zM k * y = y * zM k := fun k y ↦
    Subtype.ext (mem_commutant_iff.mp (mem_center_iff.mp (hz_min k).1).2 y.val y.property).symm
  have hzk_orth : ∀ k l : Fin r, k ≠ l → zM k * zM l = 0 := fun k l hkl ↦
    Subtype.ext (hz_orth k l hkl)
  have hcomp : ∀ k : Fin r, ∃ (v_k b_k : M),
      star v_k * v_k = zM k ∧ v_k * star v_k = zM k ∧ zM k * v_k = v_k ∧
      star b_k = b_k ∧ zM k * b_k = b_k ∧
      (b_k * b_k) * (b_k * b_k) = zM k * (star x * x) ∧
      v_k * (b_k * b_k) = zM k * x := fun k ↦ by
    obtain ⟨n, _, Φ, _, hexp, hΦz, hΦ1⟩ := exists_minimalCenterBlockHom (hz_min k)
    obtain ⟨C, hC⟩ := hexp x
    obtain ⟨V, B, hB_sa, hB_sq, hV_prod⟩ := exists_matrix_unitary_polar C
    let v_k : M := Φ (V : Matrix (Fin n) (Fin n) ℂ)
    let b_k : M := Φ B
    refine ⟨v_k, b_k, ?_, ?_, hΦz _, ?_, hΦz B, ?_, ?_⟩
    · rw [← map_star Φ, ← map_mul Φ, (Unitary.mem_iff.mp V.property).1, hΦ1]
    · rw [← map_star Φ, ← map_mul Φ, (Unitary.mem_iff.mp V.property).2, hΦ1]
    · rw [← map_star Φ]; congr 1
    · rw [← map_mul Φ, ← map_mul Φ, hB_sq, ← Matrix.star_eq_conjTranspose,
        map_mul Φ, map_star Φ, ← hC, star_mul,
        (hzk_proj k).isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc (zM k) (star x),
        hzk_comm k (star x), mul_assoc (star x), ← mul_assoc (zM k) (zM k),
        (hzk_proj k).isIdempotentElem.eq]
    · rw [← map_mul Φ, ← map_mul Φ, hV_prod, ← hC]
  choose v_k b_k hv_star hv_mul hv_z hb_sa hb_z hb_sq hvp using hcomp
  have hv_orth : ∀ k l : Fin r, k ≠ l → star (v_k k) * v_k l = 0 := fun k l hkl ↦ by
    have h1 : star (v_k k) * zM k = star (v_k k) := by
      simpa [star_mul, (hzk_proj k).isSelfAdjoint.star_eq] using congrArg star (hv_z k)
    calc star (v_k k) * v_k l = (star (v_k k) * zM k) * (zM l * v_k l) := by
          rw [h1, hv_z l]
      _ = star (v_k k) * (zM k * zM l) * v_k l := by simp only [mul_assoc]
      _ = 0 := by rw [hzk_orth k l hkl, mul_zero, zero_mul]
  have hv_orth' : ∀ k l : Fin r, k ≠ l → v_k k * star (v_k l) = 0 := fun k l hkl ↦ by
    have h1 : star (v_k l) * zM l = star (v_k l) := by
      simpa [star_mul, (hzk_proj l).isSelfAdjoint.star_eq] using congrArg star (hv_z l)
    calc v_k k * star (v_k l) = (v_k k * zM k) * (zM l * star (v_k l)) := by
          rw [← hzk_comm k (v_k k), hv_z k, hzk_comm l (star (v_k l)), h1]
      _ = v_k k * (zM k * zM l) * star (v_k l) := by simp only [mul_assoc]
      _ = 0 := by rw [hzk_orth k l hkl, mul_zero, zero_mul]
  have hb_orth : ∀ k l : Fin r, k ≠ l → b_k k * b_k l = 0 := fun k l hkl ↦ by
    calc b_k k * b_k l = (b_k k * zM k) * (zM l * b_k l) := by
          rw [← hzk_comm k (b_k k), hb_z k, hb_z l]
      _ = b_k k * (zM k * zM l) * b_k l := by simp only [mul_assoc]
      _ = 0 := by rw [hzk_orth k l hkl, mul_zero, zero_mul]
  let vM : M := ∑ k : Fin r, v_k k
  let bM : M := ∑ k : Fin r, b_k k
  let p : M := bM * bM
  have hsum_zM : ∑ k : Fin r, zM k = 1 := Subtype.ext <| by
    rw [coe_sum_vonNeumann]
    exact hz_sum
  have hvM_unit : vM ∈ unitary M := by
    rw [Unitary.mem_iff]
    refine ⟨?_, ?_⟩
    · simp only [vM, star_sum, Finset.sum_mul]
      calc ∑ k : Fin r, star (v_k k) * ∑ l : Fin r, v_k l
          = ∑ k : Fin r, star (v_k k) * v_k k := Finset.sum_congr rfl fun k _ ↦ by
              rw [Finset.mul_sum, Finset.sum_eq_single k (fun l _ hlk ↦ hv_orth k l hlk.symm)
                (by simp)]
        _ = ∑ k : Fin r, zM k := Finset.sum_congr rfl fun k _ ↦ hv_star k
        _ = 1 := hsum_zM
    · simp only [vM, star_sum, Finset.sum_mul]
      calc ∑ k : Fin r, v_k k * ∑ l : Fin r, star (v_k l)
          = ∑ k : Fin r, v_k k * star (v_k k) := Finset.sum_congr rfl fun k _ ↦ by
              rw [Finset.mul_sum, Finset.sum_eq_single k (fun l _ hlk ↦ hv_orth' k l hlk.symm)
                (by simp)]
        _ = ∑ k : Fin r, zM k := Finset.sum_congr rfl fun k _ ↦ hv_mul k
        _ = 1 := hsum_zM
  have hbM_sa : star bM = bM := by
    simp only [bM, star_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hb_sa k
  have hp_nn : 0 ≤ p := by
    change 0 ≤ bM * bM
    conv_rhs => lhs; rw [← hbM_sa]
    exact star_mul_self_nonneg bM
  have hp_eq_sum : p = ∑ k : Fin r, b_k k * b_k k := by
    simp only [p, bM, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single k (fun l _ hlk ↦ hb_orth k l hlk.symm) (by simp)]
  have hbb_orth : ∀ k l : Fin r, k ≠ l → (b_k k * b_k k) * (b_k l * b_k l) = 0 :=
    fun k l hkl ↦ by
      rw [mul_assoc, ← mul_assoc (b_k k) (b_k l), hb_orth k l hkl, zero_mul, mul_zero]
  have hp_sq : p * p = star x * x := by
    rw [hp_eq_sum, Finset.sum_mul]
    calc ∑ k : Fin r, (b_k k * b_k k) * ∑ l : Fin r, (b_k l * b_k l)
        = ∑ k : Fin r, (b_k k * b_k k) * (b_k k * b_k k) :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [Finset.mul_sum, Finset.sum_eq_single k (fun l _ hlk ↦ hbb_orth k l hlk.symm)
                (by simp)]
      _ = ∑ k : Fin r, zM k * (star x * x) := Finset.sum_congr rfl fun k _ ↦ hb_sq k
      _ = (∑ k : Fin r, zM k) * (star x * x) := (Finset.sum_mul _ _ _).symm
      _ = star x * x := by rw [hsum_zM, one_mul]
  have hvb_orth : ∀ k l : Fin r, k ≠ l → v_k k * (b_k l * b_k l) = 0 := fun k l hkl ↦ by
    calc v_k k * (b_k l * b_k l) = (v_k k * zM k) * ((zM l * b_k l) * b_k l) := by
          rw [← hzk_comm k (v_k k), hv_z k, hb_z l]
      _ = v_k k * (zM k * zM l) * (b_k l * b_k l) := by simp only [mul_assoc]
      _ = 0 := by rw [hzk_orth k l hkl, mul_zero, zero_mul]
  have hvp_tot : vM * p = x := by
    rw [hp_eq_sum]
    simp only [vM, Finset.sum_mul]
    calc ∑ k : Fin r, v_k k * ∑ l : Fin r, (b_k l * b_k l)
        = ∑ k : Fin r, v_k k * (b_k k * b_k k) :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [Finset.mul_sum, Finset.sum_eq_single k (fun l _ hlk ↦ hvb_orth k l hlk.symm)
                (by simp)]
      _ = ∑ k : Fin r, zM k * x := Finset.sum_congr rfl fun k _ ↦ hvp k
      _ = (∑ k : Fin r, zM k) * x := (Finset.sum_mul _ _ _).symm
      _ = x := by rw [hsum_zM, one_mul]
  have hp_le : p ≤ 1 := by
    have hnorm_p_sq : ‖p‖ ^ 2 ≤ 1 := by
      have hp_sa : IsSelfAdjoint p := hp_nn.isSelfAdjoint
      calc ‖p‖ ^ 2 = ‖star p * p‖ := by rw [CStarRing.norm_star_mul_self, sq]
        _ = ‖p * p‖ := by rw [hp_sa.star_eq]
        _ = ‖star x * x‖ := by rw [hp_sq]
        _ = ‖x‖ ^ 2 := by rw [CStarRing.norm_star_mul_self, sq]
        _ ≤ 1 := by nlinarith [norm_nonneg x]
    have hnorm_p : ‖p‖ ≤ 1 := by nlinarith [norm_nonneg p]
    have h1 := hp_nn.isSelfAdjoint.le_algebraMap_norm_self
    rw [Algebra.algebraMap_eq_smul_one] at h1
    have hle_smul : p ≤ (‖p‖ : ℂ) • (1 : M) := by simpa [Complex.real_smul] using h1
    have hsmul_le : (‖p‖ : ℂ) • (1 : M) ≤ (1 : M) := by
      rw [← sub_nonneg]
      have heq : (1 : M) - (‖p‖ : ℂ) • (1 : M) = (1 - ‖p‖ : ℝ) • (1 : M) := by
        rw [← IsScalarTower.algebraMap_smul ℂ (1 - ‖p‖ : ℝ) (1 : M),
          Complex.coe_algebraMap, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
      rw [heq]
      exact smul_nonneg (sub_nonneg.mpr hnorm_p) (zero_le_one)
    exact hle_smul.trans hsmul_le
  exact ⟨⟨vM, hvM_unit⟩, p, hp_nn, hp_le, hp_sq, hvp_tot⟩

end FiniteDimPolarDecomposition

section AFDUnitaryApproximation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma norm_one_sub_sq_le_one_sub_mul_self {M : VonNeumannAlgebra H} {p : M}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : (1 - p) * (1 - p) ≤ 1 - p * p := by
  have hp_sa : IsSelfAdjoint p := hp0.isSelfAdjoint
  have hspec_nn : ∀ t ∈ spectrum ℝ p, 0 ≤ t := fun t ht ↦ spectrum_nonneg_of_nonneg hp0 ht
  have hspec_le : ∀ t ∈ spectrum ℝ p, t ≤ 1 := fun t ht ↦
    (le_algebraMap_iff_spectrum_le (a := p) (r := 1)).mp
      (by simpa [Algebra.algebraMap_eq_smul_one] using hp1) t ht
  have hdiff_eq : (1 - p * p) - (1 - p) * (1 - p) = cfc (fun t : ℝ ↦ 2 * t - 2 * (t * t)) p := by
    have hp2 : p * p = cfc (fun t : ℝ ↦ t * t) p := by
      conv_lhs => rw [← cfc_id ℝ p hp_sa]
      exact (cfc_mul id id p continuous_id.continuousOn continuous_id.continuousOn).symm
    have h2p : (2 : ℝ) • p = cfc (fun t : ℝ ↦ 2 * t) p := by
      conv_lhs => rw [← cfc_id ℝ p hp_sa]
      exact (cfc_const_mul (2 : ℝ) (id : ℝ → ℝ) p continuous_id.continuousOn).symm
    have h2p2 : (2 : ℝ) • (p * p) = cfc (fun t : ℝ ↦ 2 * (t * t)) p := by
      rw [hp2]
      exact (cfc_const_mul (2 : ℝ) (fun t : ℝ ↦ t * t) p
        (continuous_id.mul continuous_id).continuousOn).symm
    have halg : (1 - p * p) - (1 - p) * (1 - p) = (2 : ℝ) • p - (2 : ℝ) • (p * p) := by
      simp only [sub_mul, mul_sub, one_mul, mul_one]
      rw [show (2 : ℝ) • p = p + p from by rw [← one_add_one_eq_two, add_smul, one_smul],
        show (2 : ℝ) • (p * p) = p * p + p * p from by
          rw [← one_add_one_eq_two, add_smul, one_smul]]
      abel
    rw [halg, h2p, h2p2, ← cfc_sub (fun t : ℝ ↦ 2 * t) (fun t : ℝ ↦ 2 * (t * t)) p
      (continuous_const.mul continuous_id).continuousOn
      (continuous_const.mul (continuous_id.mul continuous_id)).continuousOn]
  rw [← sub_nonneg, hdiff_eq]
  exact cfc_nonneg fun t ht ↦ by nlinarith [hspec_nn t ht, hspec_le t ht]

/-- **AFD unitary correlation approximation:** if `R : VonNeumannAlgebra H` satisfies `R.IsAFD`
and carries a tracial vector state `τ(x) = ⟨ξ₀, x ξ₀⟩` with `‖ξ₀‖ = 1`, then for any `n : ℕ`,
any `U : Fin n → unitary R`, and any `ε > 0`, there exist a finite-dimensional concrete von
Neumann algebra `M : VonNeumannAlgebra H` (`M ≤ R`), a tracial state `τM : M →ₚ[ℂ] ℂ`, and
unitaries `V : Fin n → unitary M` approximating `(τ(U_j^* U_i))` entrywise within `ε`. -/
theorem exists_finiteDimensional_unitaries_approx_of_isAFD {R : VonNeumannAlgebra H}
    (hR : R.IsAFD) {τ : R →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (ξ₀ : H) (hξ₀ : ‖ξ₀‖ = 1) (hvec : ∀ x : R, τ x = ⟪ξ₀, x.val ξ₀⟫_ℂ)
    (n : ℕ) (U : Fin n → unitary R) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : VonNeumannAlgebra H) (_ : FiniteDimensional ℂ M) (τM : M →ₚ[ℂ] ℂ)
      (V : Fin n → unitary M),
      τM.IsTracialState ∧
      ∀ i j : Fin n, ‖τM (star (V j : M) * (V i : M)) - τ (star (U j : R) * (U i : R))‖ < ε := by
  classical
  have _ : Nontrivial H := ⟨⟨ξ₀, 0, fun h ↦ by simp [h] at hξ₀⟩⟩
  obtain ⟨F, hF_mono, hF_fin, hF_gen⟩ := hR
  let S₀ : StarSubalgebra ℂ (H →L[ℂ] H) :=
    { carrier := ⋃ k : ℕ, (F k : Set (H →L[ℂ] H))
      mul_mem' := fun {a b} ha hb ↦ by
        obtain ⟨k₁, hk₁⟩ := Set.mem_iUnion.mp ha
        obtain ⟨k₂, hk₂⟩ := Set.mem_iUnion.mp hb
        exact Set.mem_iUnion.mpr ⟨max k₁ k₂,
          mul_mem (hF_mono (le_max_left k₁ k₂) hk₁) (hF_mono (le_max_right k₁ k₂) hk₂)⟩
      one_mem' := Set.mem_iUnion.mpr ⟨0, (F 0).one_mem⟩
      add_mem' := fun {a b} ha hb ↦ by
        obtain ⟨k₁, hk₁⟩ := Set.mem_iUnion.mp ha
        obtain ⟨k₂, hk₂⟩ := Set.mem_iUnion.mp hb
        exact Set.mem_iUnion.mpr ⟨max k₁ k₂,
          add_mem (hF_mono (le_max_left k₁ k₂) hk₁) (hF_mono (le_max_right k₁ k₂) hk₂)⟩
      zero_mem' := Set.mem_iUnion.mpr ⟨0, (F 0).zero_mem⟩
      algebraMap_mem' := fun c ↦ Set.mem_iUnion.mpr ⟨0, (F 0).algebraMap_mem c⟩
      star_mem' := fun {a} ha ↦ by
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ha
        exact Set.mem_iUnion.mpr ⟨k, star_mem hk⟩ }
  have hS₀_cc : (S₀ : Set (H →L[ℂ] H)).centralizer.centralizer = (R : Set (H →L[ℂ] H)) := by
    rw [← coe_adjoin_coe S₀]
    exact congrArg SetLike.coe hF_gen
  let δ : ℝ := min (1 / 4) ((ε / 6) ^ 2 / 2)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hU_cl : ∀ i : Fin n,
      ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H ((U i : R) : H →L[ℂ] H) ∈
        closure (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H ''
          ((S₀ : Set (H →L[ℂ] H)) ∩ Metric.closedBall 0 1)) := fun i ↦ by
    rw [S₀.closure_image_toPointwiseConvergenceCLM_inter_closedBall, hS₀_cc]
    refine ⟨((U i : R) : H →L[ℂ] H), ⟨(U i).val.property, ?_⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖((U i : R) : H →L[ℂ] H)‖ ^ 2 = 1 := by
      rw [sq, ← CStarRing.norm_star_mul_self]
      have h1 : star (U i : R) * (U i : R) = 1 := (Unitary.mem_iff.mp (U i).property).1
      have h1' : star ((U i : R) : H →L[ℂ] H) * ((U i : R) : H →L[ℂ] H) = 1 :=
        congrArg Subtype.val h1
      rw [h1', norm_one]
    nlinarith [norm_nonneg (((U i : R) : H →L[ℂ] H))]
  let q := ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H
  have hex_x : ∀ i : Fin n, ∃ (k : ℕ) (x : H →L[ℂ] H),
      x ∈ F k ∧ ‖x‖ ≤ 1 ∧ ‖(x - ((U i : R) : H →L[ℂ] H)) ξ₀‖ < δ := fun i ↦ by
    let nh : Set (H →Lₚₜ[ℂ] H) :=
      {T | ‖PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) H ξ₀ T -
        ((U i : R) : H →L[ℂ] H) ξ₀‖ < δ}
    have hnh_open : IsOpen nh := by
      refine isOpen_lt ?_ continuous_const
      exact Continuous.norm (Continuous.sub
        (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) H ξ₀).continuous continuous_const)
    have hmem_nh : q ((U i : R) : H →L[ℂ] H) ∈ nh := by
      change ‖((U i : R) : H →L[ℂ] H) ξ₀ - ((U i : R) : H →L[ℂ] H) ξ₀‖ < δ
      simpa using hδ
    obtain ⟨_, hx_nh, ⟨x, ⟨hxS, hx_ball⟩, rfl⟩⟩ :=
      mem_closure_iff.mp (hU_cl i) nh hnh_open hmem_nh
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxS
    rw [Metric.mem_closedBall, dist_zero_right] at hx_ball
    exact ⟨k, x, hxk, hx_ball, hx_nh⟩
  choose k_of x_of hxk hx_ball hx_ap using hex_x
  let K : ℕ := Finset.univ.sup k_of
  have hFK : ∀ i : Fin n, x_of i ∈ F K := fun i ↦
    hF_mono (Finset.le_sup (Finset.mem_univ i)) (hxk i)
  have _ : FiniteDimensional ℂ (F K) := hF_fin K
  let M : VonNeumannAlgebra H := (F K).toVonNeumannAlgebraOfFiniteDimensional
  have hM_fin : FiniteDimensional ℂ M := by
    let eM : F K ≃ₗ[ℂ] M :=
      { toFun := fun x ↦ ⟨x.val, x.property⟩
        invFun := fun x ↦ ⟨x.val, x.property⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact Module.Finite.equiv eM
  have hMR : M ≤ R := fun T hT ↦ by
    have hTF : T ∈ F K := hT
    have hT_adj : T ∈ adjoin (⋃ k : ℕ, (F k : Set (H →L[ℂ] H))) :=
      subset_adjoin _ (Set.mem_iUnion.mpr ⟨K, hTF⟩)
    rwa [hF_gen] at hT_adj
  let τM : M →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀
    (τ.toLinearMap.comp (inclusion hMR).toLinearMap) fun x hx ↦
      map_nonneg τ (Subtype.coe_le_coe.mp (Subtype.coe_le_coe.mpr hx))
  have hτM_tr : τM.IsTracialState :=
    ⟨by change τ (inclusion hMR 1) = 1; rw [map_one, hτ.map_one],
     fun x y ↦ by
       change τ (inclusion hMR (x * y)) = τ (inclusion hMR (y * x))
       rw [map_mul (inclusion hMR), map_mul (inclusion hMR), hτ.map_mul_comm]⟩
  have hex_V : ∀ i : Fin n, ∃ V : unitary M,
      ‖(((V : M) : H →L[ℂ] H) - ((U i : R) : H →L[ℂ] H)) ξ₀‖ < Real.sqrt (2 * δ) + δ :=
    fun i ↦ by
      let xM : M := ⟨x_of i, hFK i⟩
      have hxM_norm : ‖xM‖ ≤ 1 := hx_ball i
      obtain ⟨V, p, hp0, hp1, hp_sq, hVp⟩ := exists_unitary_mul_abs_eq_of_finiteDimensional hxM_norm
      have hV_sub_x : ‖(((V : M) : H →L[ℂ] H) - x_of i) ξ₀‖ ^ 2 < 2 * δ := by
        let d : M := (V : M) - xM
        have hd_eq : d = (V : M) * (1 - p) := by
          dsimp [d]; rw [mul_sub, mul_one, hVp]
        have hd_star : star d * d = (1 - p) * (1 - p) := by
          rw [hd_eq, star_mul, mul_assoc, ← mul_assoc (star (V : M)) (V : M),
            (Unitary.mem_iff.mp V.property).1, one_mul, star_sub, star_one,
                hp0.isSelfAdjoint.star_eq]
        have hd_norm_sq : ‖d.val ξ₀‖ ^ 2 = (τ (inclusion hMR (star d * d))).re := by
          have h1 : (τ (inclusion hMR (star d * d))).re =
              (⟪ξ₀, (star d.val * d.val) ξ₀⟫_ℂ).re := by
            rw [hvec]; rfl
          have h2 : ⟪ξ₀, (star d.val * d.val) ξ₀⟫_ℂ = ⟪d.val ξ₀, d.val ξ₀⟫_ℂ := by
            rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
              ContinuousLinearMap.adjoint_inner_right]
          rw [h1, h2, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
            ← Complex.ofReal_pow, Complex.ofReal_re]
        have hle_1mp : (τ (inclusion hMR ((1 - p) * (1 - p)))).re ≤
            (τ (inclusion hMR (1 - p * p))).re := by
          have hmono := OrderHomClass.mono τM (norm_one_sub_sq_le_one_sub_mul_self hp0 hp1)
          exact (Complex.le_def.mp hmono).1
        have h1mp_eq : (τ (inclusion hMR (1 - p * p))).re = 1 - ‖x_of i ξ₀‖ ^ 2 := by
          rw [hp_sq]
          have h1 : (τ (inclusion hMR (1 - star xM * xM))).re =
              (τ 1).re - (τ (inclusion hMR (star xM * xM))).re := by
            rw [map_sub, map_sub, map_one, Complex.sub_re]
          have h2 : (τ (inclusion hMR (star xM * xM))).re = ‖x_of i ξ₀‖ ^ 2 := by
            rw [hvec]
            have h3 : ⟪ξ₀, (star xM.val * xM.val) ξ₀⟫_ℂ = ⟪xM.val ξ₀, xM.val ξ₀⟫_ℂ := by
              rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
                ContinuousLinearMap.adjoint_inner_right]
            change (⟪ξ₀, (star xM.val * xM.val) ξ₀⟫_ℂ).re = _
            rw [h3, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
              ← Complex.ofReal_pow, Complex.ofReal_re]
          rw [h1, hτ.map_one, Complex.one_re, h2]
        have hrev : 1 - ‖x_of i ξ₀‖ ≤ ‖(x_of i - ((U i : R) : H →L[ℂ] H)) ξ₀‖ := by
          have hUξ : ‖((U i : R) : H →L[ℂ] H) ξ₀‖ = 1 := by
            have hsq : ‖((U i : R) : H →L[ℂ] H) ξ₀‖ ^ 2 = 1 := by
              have h1 : (star (U i : R) * (U i : R)).val = 1 :=
                congrArg Subtype.val (Unitary.mem_iff.mp (U i).property).1
              have h2 :
                  ⟪((U i : R) : H →L[ℂ] H) ξ₀, ((U i : R) : H →L[ℂ] H) ξ₀⟫_ℂ =
                    ⟪ξ₀, ξ₀⟫_ℂ := by
                rw [← ContinuousLinearMap.adjoint_inner_right,
                  ← ContinuousLinearMap.star_eq_adjoint, ← mul_apply_eq_comp,
                  ← StarMemClass.coe_star, ← MulMemClass.coe_mul, h1, one_apply_eq_self]
              rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hξ₀] at h2
              have h2' : ‖((U i : R) : H →L[ℂ] H) ξ₀‖ ^ 2 = (1 : ℝ) ^ 2 := by exact_mod_cast h2
              simpa using h2'
            nlinarith [norm_nonneg (((U i : R) : H →L[ℂ] H) ξ₀)]
          rw [← hUξ, sub_apply]
          exact norm_sub_norm_le _ _ |>.trans_eq (by rw [norm_sub_rev])
        have h1mx_lt : 1 - ‖x_of i ξ₀‖ ^ 2 < 2 * δ := by
          have hx_le1 : ‖x_of i ξ₀‖ ≤ 1 := by
            have := (ContinuousLinearMap.le_opNorm (x_of i) ξ₀)
            rw [hξ₀, mul_one] at this
            exact this.trans (hx_ball i)
          have h1p : 1 + ‖x_of i ξ₀‖ ≤ 2 := by linarith
          have hdiff_nn : 0 ≤ 1 - ‖x_of i ξ₀‖ := by linarith
          calc 1 - ‖x_of i ξ₀‖ ^ 2 = (1 - ‖x_of i ξ₀‖) * (1 + ‖x_of i ξ₀‖) := by ring
            _ ≤ (1 - ‖x_of i ξ₀‖) * 2 := mul_le_mul_of_nonneg_left h1p hdiff_nn
            _ ≤ ‖(x_of i - ((U i : R) : H →L[ℂ] H)) ξ₀‖ * 2 :=
                mul_le_mul_of_nonneg_right hrev (by norm_num)
            _ < δ * 2 := mul_lt_mul_of_pos_right (hx_ap i) (by norm_num)
            _ = 2 * δ := mul_comm _ _
        calc ‖(((V : M) : H →L[ℂ] H) - x_of i) ξ₀‖ ^ 2 = ‖d.val ξ₀‖ ^ 2 := rfl
          _ = (τ (inclusion hMR (star d * d))).re := hd_norm_sq
          _ = (τ (inclusion hMR ((1 - p) * (1 - p)))).re := by rw [hd_star]
          _ ≤ (τ (inclusion hMR (1 - p * p))).re := hle_1mp
          _ = 1 - ‖x_of i ξ₀‖ ^ 2 := h1mp_eq
          _ < 2 * δ := h1mx_lt
      have hVx_lt : ‖(((V : M) : H →L[ℂ] H) - x_of i) ξ₀‖ < Real.sqrt (2 * δ) := by
        have h1 : ‖(((V : M) : H →L[ℂ] H) - x_of i) ξ₀‖ < Real.sqrt (2 * δ) :=
          (Real.lt_sqrt (norm_nonneg _)).mpr hV_sub_x
        exact h1
      refine ⟨V, ?_⟩
      calc ‖(((V : M) : H →L[ℂ] H) - ((U i : R) : H →L[ℂ] H)) ξ₀‖
          = ‖((((V : M) : H →L[ℂ] H) - x_of i) ξ₀) +
              ((x_of i - ((U i : R) : H →L[ℂ] H)) ξ₀)‖ := by
              congr 1; simp only [sub_apply]; abel
        _ ≤ ‖(((V : M) : H →L[ℂ] H) - x_of i) ξ₀‖ +
              ‖(x_of i - ((U i : R) : H →L[ℂ] H)) ξ₀‖ := norm_add_le _ _
        _ < Real.sqrt (2 * δ) + δ := add_lt_add hVx_lt (hx_ap i)
  choose V hV_ap using hex_V
  refine ⟨M, hM_fin, τM, V, hτM_tr, fun i j ↦ ?_⟩
  have hunit_norm : ∀ (W : H →L[ℂ] H), star W * W = 1 → ‖W ξ₀‖ = 1 := fun W hW ↦ by
    have hsq : ‖W ξ₀‖ ^ 2 = 1 := by
      have h2 : ⟪W ξ₀, W ξ₀⟫_ℂ = ⟪ξ₀, ξ₀⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          ← mul_apply_eq_comp, hW, one_apply_eq_self]
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hξ₀] at h2
      have h2' : ‖W ξ₀‖ ^ 2 = (1 : ℝ) ^ 2 := by exact_mod_cast h2
      simpa using h2'
    nlinarith [norm_nonneg (W ξ₀)]
  have hVi_norm : ‖((V i : M) : H →L[ℂ] H) ξ₀‖ = 1 :=
    hunit_norm _ (congrArg Subtype.val (Unitary.mem_iff.mp (V i).property).1)
  have hUj_norm : ‖((U j : R) : H →L[ℂ] H) ξ₀‖ = 1 :=
    hunit_norm _ (congrArg Subtype.val (Unitary.mem_iff.mp (U j).property).1)
  have hdiff_eq : τM (star (V j : M) * (V i : M)) - τ (star (U j : R) * (U i : R)) =
      ⟪(((V j : M) : H →L[ℂ] H) - ((U j : R) : H →L[ℂ] H)) ξ₀,
        ((V i : M) : H →L[ℂ] H) ξ₀⟫_ℂ +
      ⟪((U j : R) : H →L[ℂ] H) ξ₀,
        (((V i : M) : H →L[ℂ] H) - ((U i : R) : H →L[ℂ] H)) ξ₀⟫_ℂ := by
    have h1 : τM (star (V j : M) * (V i : M)) =
        ⟪((V j : M) : H →L[ℂ] H) ξ₀, ((V i : M) : H →L[ℂ] H) ξ₀⟫_ℂ := by
      change τ (inclusion hMR (star (V j : M) * (V i : M))) = _
      rw [hvec]
      change ⟪ξ₀, (star ((V j : M) : H →L[ℂ] H) * ((V i : M) : H →L[ℂ] H)) ξ₀⟫_ℂ = _
      rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
    have h2 : τ (star (U j : R) * (U i : R)) =
        ⟪((U j : R) : H →L[ℂ] H) ξ₀, ((U i : R) : H →L[ℂ] H) ξ₀⟫_ℂ := by
      rw [hvec]
      change ⟪ξ₀, (star ((U j : R) : H →L[ℂ] H) * ((U i : R) : H →L[ℂ] H)) ξ₀⟫_ℂ = _
      rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
    rw [h1, h2, sub_apply, sub_apply, inner_sub_left, inner_sub_right]
    ring
  rw [hdiff_eq]
  have hb1 : ‖⟪(((V j : M) : H →L[ℂ] H) - ((U j : R) : H →L[ℂ] H)) ξ₀,
      ((V i : M) : H →L[ℂ] H) ξ₀⟫_ℂ‖ < Real.sqrt (2 * δ) + δ := by
    have hcs := norm_inner_le_norm (𝕜 := ℂ)
      ((((V j : M) : H →L[ℂ] H) - ((U j : R) : H →L[ℂ] H)) ξ₀)
      (((V i : M) : H →L[ℂ] H) ξ₀)
    rw [hVi_norm, mul_one] at hcs
    exact hcs.trans_lt (hV_ap j)
  have hb2 : ‖⟪((U j : R) : H →L[ℂ] H) ξ₀,
      (((V i : M) : H →L[ℂ] H) - ((U i : R) : H →L[ℂ] H)) ξ₀⟫_ℂ‖ < Real.sqrt (2 * δ) + δ := by
    have hcs := norm_inner_le_norm (𝕜 := ℂ)
      (((U j : R) : H →L[ℂ] H) ξ₀)
      ((((V i : M) : H →L[ℂ] H) - ((U i : R) : H →L[ℂ] H)) ξ₀)
    rw [hUj_norm, one_mul] at hcs
    exact hcs.trans_lt (hV_ap i)
  have hsqrt_le : Real.sqrt (2 * δ) ≤ ε / 6 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc 2 * δ ≤ 2 * ((ε / 6) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      _ = (ε / 6) ^ 2 := by ring
  have hδ_le : δ ≤ ε / 6 := by
    have h1 : 2 * δ ≤ (ε / 6) ^ 2 := by
      calc 2 * δ ≤ 2 * ((ε / 6) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
        _ = (ε / 6) ^ 2 := by ring
    have hδ_le_half : δ ≤ 1 / 4 := min_le_left _ _
    nlinarith [sq_nonneg (ε / 6 - 1 / 2)]
  calc ‖⟪(((V j : M) : H →L[ℂ] H) - ((U j : R) : H →L[ℂ] H)) ξ₀,
        ((V i : M) : H →L[ℂ] H) ξ₀⟫_ℂ +
      ⟪((U j : R) : H →L[ℂ] H) ξ₀,
        (((V i : M) : H →L[ℂ] H) - ((U i : R) : H →L[ℂ] H)) ξ₀⟫_ℂ‖
      ≤ ‖⟪(((V j : M) : H →L[ℂ] H) - ((U j : R) : H →L[ℂ] H)) ξ₀,
          ((V i : M) : H →L[ℂ] H) ξ₀⟫_ℂ‖ +
        ‖⟪((U j : R) : H →L[ℂ] H) ξ₀,
          (((V i : M) : H →L[ℂ] H) - ((U i : R) : H →L[ℂ] H)) ξ₀⟫_ℂ‖ := norm_add_le _ _
    _ < (Real.sqrt (2 * δ) + δ) + (Real.sqrt (2 * δ) + δ) := add_lt_add hb1 hb2
    _ ≤ (ε / 6 + ε / 6) + (ε / 6 + ε / 6) := by linarith
    _ < ε := by linarith

end AFDUnitaryApproximation

end VonNeumannAlgebra
