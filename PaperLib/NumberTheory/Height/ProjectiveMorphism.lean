/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Projectivization.SegreVeronese
public import PaperLib.NumberTheory.FaltingsMordell.CallSilverman
public import TauCeti.NumberTheory.Height.Matrix
public import TauCeti.NumberTheory.Height.Northcott

import TauCeti.NumberTheory.Height.Rat
import TauCeti.NumberTheory.NumberField.AdjoinPair

/-!
# Segre, Veronese, and Homogeneous Morphism Heights on Projective Space

This file develops the height machine for Segre embeddings, Veronese embeddings, projective linear
maps, and base-point-free homogeneous polynomial morphisms on finite-dimensional projective spaces
`ℙ K (ι → K)` over fields equipped with admissible absolute values (`Height.AdmissibleAbsValues K`),
together with absolute projective tuple counterparts in characteristic zero and Call–Silverman
dynamical canonical heights for homogeneous projective endomorphisms of degree `d ≥ 2`.

## Main declarations

* `Projectivization.segre`, `Projectivization.segrePi`, `Projectivization.mulHeight_segre`,
  `Projectivization.mulHeight_segrePi`, `TauCeti.absoluteProjectiveTupleHeight_fun_mul_eq`,
  `Projectivization.fun_mul_ne_zero`, `Projectivization.fun_prod_ne_zero`: Segre embeddings,
  injectivity, and exact multiplicative/logarithmic height identities.
* `Height.mulHeight_veroneseMonomials`, `Projectivization.mulHeight_veronese`,
  `TauCeti.absoluteProjectiveTupleHeight_veroneseMonomials`: exact degree-`d` Veronese height
  scaling, including transcendental coordinates in characteristic zero.
* `Projectivization.mulHeight_map_le`, `Projectivization.abs_logHeight_map_linearEquiv_sub_le`,
  `Projectivization.sumDiffLinearEquiv`, `Projectivization.mulHeight_map_sumDiffLinearEquiv_ne`:
  bi-Lipschitz height bounds for projective linear maps and a non-invariance witness over `ℚ`.
* `MvPolynomial.IsBasePointFreeHomogeneous`, `Projectivization.homogEvalMap`,
  `Projectivization.abs_logHeight_homogEvalMap_sub_le`,
  `MvPolynomial.exists_homogeneous_sum_mul_eq_X_pow_iff`: Weil's homogeneous morphism bounds and
  Hilbert's Nullstellensatz criterion.
* `Projectivization.canonicalHomogHeight`, `Projectivization.eq_canonicalHomogHeight_iff`,
  `Projectivization.northcott_canonicalHomogHeight`,
  `Projectivization.canonicalHomogHeight_eq_zero_iff_exists_iterate_eq`: dynamical canonical height
  for homogeneous endomorphisms of degree `d ≥ 2`, Northcott transfer, and preperiodicity.
-/

public section

open scoped LinearAlgebra.Projectivization

/-! ### Segre embeddings -/

namespace Projectivization

section Segre

variable {K : Type*} [Field K] {ι ι' : Type*}

/-- The outer-product tuple `(i, j) ↦ x i * y j` of two nonzero tuples is nonzero. -/
theorem fun_mul_ne_zero {x : ι → K} (hx : x ≠ 0) {y : ι' → K} (hy : y ≠ 0) :
    (fun p : ι × ι' ↦ x p.1 * y p.2) ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
  exact Function.ne_iff.mpr ⟨(i, j), mul_ne_zero hi hj⟩

/-- Injectivity equivalence for the binary Segre embedding `Projectivization.segre`. -/
@[simp] theorem segre_eq_segre_iff {p₁ p₂ : ℙ K (ι → K)} {q₁ q₂ : ℙ K (ι' → K)} :
    segre K (p₁, q₁) = segre K (p₂, q₂) ↔ p₁ = p₂ ∧ q₁ = q₂ := by
  rw [← Prod.mk.injEq]
  exact (segre_injective K (σ := ι) (τ := ι')).eq_iff

end Segre

/-- Multiplicative height is strictly multiplicative under the binary Segre embedding. -/
@[simp] theorem mulHeight_segre {K : Type*} [Field K] [Height.AdmissibleAbsValues K]
    {ι ι' : Type*} [Finite ι] [Finite ι'] (p : ℙ K (ι → K)) (q : ℙ K (ι' → K)) :
    (segre K (p, q)).mulHeight = p.mulHeight * q.mulHeight := by
  induction p using Projectivization.ind with | h x hx => ?_
  induction q using Projectivization.ind with | h y hy => ?_
  rw [segre_mk, mulHeight_mk, mulHeight_mk, mulHeight_mk, segreVec_def,
    Height.mulHeight_fun_mul_eq hx hy]

/-- Logarithmic height is strictly additive under the binary Segre embedding. -/
@[simp] theorem logHeight_segre {K : Type*} [Field K] [Height.AdmissibleAbsValues K]
    {ι ι' : Type*} [Finite ι] [Finite ι'] (p : ℙ K (ι → K)) (q : ℙ K (ι' → K)) :
    (segre K (p, q)).logHeight = p.logHeight + q.logHeight := by
  induction p using Projectivization.ind with | h x hx => ?_
  induction q using Projectivization.ind with | h y hy => ?_
  rw [segre_mk, logHeight_mk, logHeight_mk, logHeight_mk, segreVec_def,
    Height.logHeight_fun_mul_eq hx hy]

section SegrePi

variable {K : Type*} [Field K] {α : Type*} [Fintype α] {ι : α → Type*}

/-- The outer-product tensor `f ↦ ∏ a, x a (f a)` of a family of nonzero tuples is nonzero. -/
theorem fun_prod_ne_zero {x : (a : α) → ι a → K} (hx : ∀ a, x a ≠ 0) :
    (fun f : (a : α) → ι a ↦ ∏ a, x a (f a)) ≠ 0 := by
  choose g hg using fun a ↦ Function.ne_iff.mp (hx a)
  exact Function.ne_iff.mpr ⟨g, Finset.prod_ne_zero_iff.mpr fun a _ ↦ hg a⟩

/-- The multilinear Segre embedding `((a : α) → ℙ K (ι a → K)) → ℙ K (((a : α) → ι a) → K)`
sending a finite family of projective points `([x a])` to `[f ↦ ∏ a, x a (f a)]`. -/
noncomputable def segrePi (p : (a : α) → ℙ K (ι a → K)) : ℙ K (((a : α) → ι a) → K) :=
  mk K (fun f : (a : α) → ι a ↦ ∏ a, (p a).rep (f a))
    (fun_prod_ne_zero fun a ↦ (p a).rep_ne_zero)

/-- Unfolding equation for `segrePi` in terms of chosen representatives `(p a).rep`. -/
theorem segrePi_def (p : (a : α) → ℙ K (ι a → K)) :
    segrePi p = mk K (fun f : (a : α) → ι a ↦ ∏ a, (p a).rep (f a))
      (fun_prod_ne_zero fun a ↦ (p a).rep_ne_zero) := by rfl

/-- Evaluation of the multilinear Segre embedding `segrePi` on projective classes
`mk K (x a) (hx a)`. -/
@[simp] theorem segrePi_mk (x : (a : α) → ι a → K) (hx : ∀ a, x a ≠ 0) :
    segrePi (fun a ↦ mk K (x a) (hx a)) =
      mk K (fun f : (a : α) → ι a ↦ ∏ a, x a (f a)) (fun_prod_ne_zero hx) := by
  choose c hc using fun a ↦ exists_smul_eq_mk_rep K (x a) (hx a)
  rw [segrePi_def, mk_eq_mk_iff]
  refine ⟨∏ a, c a, funext fun f ↦ ?_⟩
  simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, Units.coe_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a _ ↦ by simpa [Units.smul_def] using congrFun (hc a) (f a)

/-- The multilinear Segre embedding `segrePi` is injective for every finite index set `α`. -/
theorem segrePi_injective : Function.Injective (segrePi (K := K) (ι := ι)) := by
  classical
  intro p q h
  funext a
  rw [segrePi_def, segrePi_def, mk_eq_mk_iff] at h
  obtain ⟨c, hc⟩ := h
  choose g hg using fun b ↦ Function.ne_iff.mp (p b).rep_ne_zero
  have hrel (f : (b : α) → ι b) :
      (c : K) * ∏ b, (q b).rep (f b) = ∏ b, (p b).rep (f b) := congrFun hc f
  have hprod_p : (∏ b ∈ Finset.univ.erase a, (p b).rep (g b)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun b _ ↦ hg b
  have hupd (r : (b : α) → ℙ K (ι b → K)) (i : ι a) :
      (∏ b, (r b).rep (Function.update g a i b)) =
        (r a).rep i * ∏ b ∈ Finset.univ.erase a, (r b).rep (g b) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a), Function.update_self]
    exact congrArg ((r a).rep i * ·) (Finset.prod_congr rfl fun b hb ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)])
  rw [← (p a).mk_rep, ← (q a).mk_rep, mk_eq_mk_iff']
  refine ⟨(c : K) * (∏ b ∈ Finset.univ.erase a, (q b).rep (g b)) /
      (∏ b ∈ Finset.univ.erase a, (p b).rep (g b)), funext fun i ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, div_eq_iff hprod_p]
  have hf := hrel (Function.update g a i)
  rw [hupd p i, hupd q i] at hf; linear_combination hf

/-- Injectivity equivalence for the multilinear Segre embedding `segrePi`. -/
@[simp] theorem segrePi_eq_segrePi_iff {p q : (a : α) → ℙ K (ι a → K)} :
    segrePi p = segrePi q ↔ p = q := segrePi_injective.eq_iff

end SegrePi

/-- Multiplicative height of a multilinear Segre image equals the product of the factor heights. -/
@[simp] theorem mulHeight_segrePi {K : Type*} [Field K] [Height.AdmissibleAbsValues K]
    {α : Type*} [Fintype α] {ι : α → Type*} [∀ a, Finite (ι a)] (p : (a : α) → ℙ K (ι a → K)) :
    (segrePi p).mulHeight = ∏ a, (p a).mulHeight := by
  rw [segrePi_def, mulHeight_mk, Height.mulHeight_fun_prod_eq fun a ↦ (p a).rep_ne_zero]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  conv_rhs => rw [← (p a).mk_rep, mulHeight_mk]

/-- Logarithmic height of a multilinear Segre image equals the sum of the factor heights. -/
@[simp] theorem logHeight_segrePi {K : Type*} [Field K] [Height.AdmissibleAbsValues K]
    {α : Type*} [Fintype α] {ι : α → Type*} [∀ a, Finite (ι a)] (p : (a : α) → ℙ K (ι a → K)) :
    (segrePi p).logHeight = ∑ a, (p a).logHeight := by
  rw [segrePi_def, logHeight_mk, Height.logHeight_fun_prod_eq fun a ↦ (p a).rep_ne_zero]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  conv_rhs => rw [← (p a).mk_rep, logHeight_mk]

end Projectivization

/-! ### Veronese heights ( (c)) -/

namespace Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {N : ℕ} [NeZero N]

/-- Over a field with admissible absolute values, the multiplicative height of the degree-`d`
Veronese monomial tuple `veroneseMonomials d v` in `N ≥ 1` variables equals `mulHeight v ^ d`. -/
@[simp] theorem mulHeight_veroneseMonomials (d : ℕ) (v : Fin N → K) :
    mulHeight (TauCeti.veroneseMonomials d v) = mulHeight v ^ d := by
  rcases d.eq_zero_or_pos with rfl | hd
  · have hsub : Subsingleton (Fin (TauCeti.veroneseDim N 0)) := by
      refine ⟨fun a b ↦ TauCeti.veroneseExponent_injective 0 (funext fun i ↦ ?_)⟩
      have ha := Finset.sum_eq_zero_iff.mp (TauCeti.sum_veroneseExponent 0 a) i (Finset.mem_univ i)
      have hb := Finset.sum_eq_zero_iff.mp (TauCeti.sum_veroneseExponent 0 b) i (Finset.mem_univ i)
      omega
    rw [mulHeight_eq_one_of_subsingleton, pow_zero]
  · rw [← mulHeight_pow v d]
    refine mulHeight_eq_of_forall_iSup_eq fun w ↦ le_antisymm ?_ ?_
    · refine ciSup_le fun k ↦ ?_
      rw [TauCeti.veroneseMonomials_apply, map_prod]
      calc ∏ i : Fin N, w (v i ^ TauCeti.veroneseExponent N d k i)
          = ∏ i : Fin N, w (v i) ^ TauCeti.veroneseExponent N d k i := by simp [map_pow]
        _ ≤ ∏ i : Fin N, (⨆ j : Fin N, w (v j)) ^ TauCeti.veroneseExponent N d k i := by
            gcongr with i; exact Finite.le_ciSup_of_le i le_rfl
        _ = (⨆ j : Fin N, w (v j)) ^ d := by
            rw [Finset.prod_pow_eq_pow_sum, TauCeti.sum_veroneseExponent]
        _ = ⨆ j : Fin N, w ((v ^ d) j) := by
            obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun j : Fin N ↦ w (v j))
              Finset.univ_nonempty
            have hmax : (⨆ j : Fin N, w (v j)) = w (v i₀) :=
              le_antisymm (ciSup_le fun j ↦ hi₀ j (Finset.mem_univ j))
                (Finite.le_ciSup_of_le i₀ le_rfl)
            rw [hmax]
            refine le_antisymm (Finite.le_ciSup_of_le i₀ (by simp [map_pow])) (ciSup_le fun j ↦ ?_)
            simp only [Pi.pow_apply, map_pow]; gcongr; exact hi₀ j (Finset.mem_univ j)
    · refine ciSup_le fun i ↦ ?_
      let k₀ : Fin (TauCeti.veroneseDim N d) :=
        (TauCeti.veroneseExponentEquiv N d).symm ⟨Pi.single i d, Fintype.sum_pi_single' i d⟩
      exact Finite.le_ciSup_of_le k₀ (by simp [k₀, TauCeti.veroneseMonomials_apply,
        Fintype.prod_pow_pi_single])

/-- Over a field with admissible absolute values, the logarithmic height of the degree-`d`
Veronese monomial tuple `veroneseMonomials d v` in `N ≥ 1` variables equals `d * logHeight v`. -/
@[simp] theorem logHeight_veroneseMonomials (d : ℕ) (v : Fin N → K) :
    logHeight (TauCeti.veroneseMonomials d v) = d * logHeight v := by
  rw [logHeight_eq_log_mulHeight, mulHeight_veroneseMonomials, Real.log_pow,
    logHeight_eq_log_mulHeight]

end Height

namespace Projectivization

/-- Multiplicative height scales by exact exponent `d` under `Projectivization.veronese K d`. -/
@[simp] theorem mulHeight_veronese {K : Type*} [Field K] [Height.AdmissibleAbsValues K]
    {N : ℕ} [NeZero N] (d : ℕ) (p : ℙ K (Fin N → K)) :
    (veronese K d p).mulHeight = p.mulHeight ^ d := by
  induction p using Projectivization.ind with | h v hv => ?_
  rw [veronese_mk, mulHeight_mk, mulHeight_mk, Height.mulHeight_veroneseMonomials]

/-- Logarithmic height scales by exact factor `d` under `Projectivization.veronese K d`. -/
@[simp] theorem logHeight_veronese {K : Type*} [Field K] [Height.AdmissibleAbsValues K]
    {N : ℕ} [NeZero N] (d : ℕ) (p : ℙ K (Fin N → K)) :
    (veronese K d p).logHeight = d * p.logHeight := by
  induction p using Projectivization.ind with | h v hv => ?_
  rw [veronese_mk, logHeight_mk, logHeight_mk, Height.logHeight_veroneseMonomials]

end Projectivization

namespace TauCeti

open Height Module

section AbsSegreVeronese

variable {F : Type*} [Field F] [CharZero F]

/-- Over any field `F` of characteristic zero, the absolute projective tuple height is strictly
multiplicative on outer products of nonzero tuples whose coordinates are algebraic over `ℚ`. -/
theorem absoluteProjectiveTupleHeight_fun_mul_eq {ι ι' : Type*} [Finite ι] [Finite ι']
    {x : ι → F} {y : ι' → F} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx : ∀ i, IsAlgebraic ℚ (x i)) (hy : ∀ j, IsAlgebraic ℚ (y j)) :
    absoluteProjectiveTupleHeight (fun p : ι × ι' ↦ x p.1 * y p.2) =
      absoluteProjectiveTupleHeight x * absoluteProjectiveTupleHeight y := by
  let z : ι ⊕ ι' → F := Sum.elim x y
  obtain ⟨E, _, u, hu⟩ := exists_numberField_comp (x := z) (by rintro (i | j); exacts [hx i, hy j])
  let f := algebraMap E F
  have hxu : x = f ∘ (u ∘ Sum.inl) := funext fun i ↦ (congrFun hu (Sum.inl i)).symm
  have hyu : y = f ∘ (u ∘ Sum.inr) := funext fun j ↦ (congrFun hu (Sum.inr j)).symm
  have hu1 : u ∘ Sum.inl ≠ 0 := fun h0 ↦ hx0 (by simp [hxu, h0])
  have hu2 : u ∘ Sum.inr ≠ 0 := fun h0 ↦ hy0 (by simp [hyu, h0])
  have hxy : (fun p : ι × ι' ↦ x p.1 * y p.2) =
      f ∘ fun p : ι × ι' ↦ (u ∘ Sum.inl) p.1 * (u ∘ Sum.inr) p.2 := by funext p; simp [hxu, hyu]
  rw [hxy, hxu, hyu]
  simp only [absoluteProjectiveTupleHeight_comp, absoluteProjectiveTupleHeight_eq]
  rw [mulHeight_fun_mul_eq hu1 hu2, Real.mul_rpow (mulHeight_pos _).le (mulHeight_pos _).le]

/-- Over any field `F` of characteristic zero, the absolute projective tuple height of the
degree-`d` Veronese monomial tuple in `N ≥ 1` variables equals `absoluteProjectiveTupleHeight v ^ d`
unconditionally (covering both algebraic and transcendental coordinates). -/
@[simp] theorem absoluteProjectiveTupleHeight_veroneseMonomials {N : ℕ} [NeZero N] (d : ℕ)
    (v : Fin N → F) :
    absoluteProjectiveTupleHeight (veroneseMonomials d v) =
      absoluteProjectiveTupleHeight v ^ d := by
  rcases d.eq_zero_or_pos with rfl | hd
  · have hsub : Subsingleton (Fin (veroneseDim N 0)) := by
      refine ⟨fun a b ↦ veroneseExponent_injective 0 (funext fun i ↦ ?_)⟩
      have ha := Finset.sum_eq_zero_iff.mp (sum_veroneseExponent 0 a) i (Finset.mem_univ i)
      have hb := Finset.sum_eq_zero_iff.mp (sum_veroneseExponent 0 b) i (Finset.mem_univ i)
      omega
    rw [absoluteProjectiveTupleHeight_eq_one_of_subsingleton, pow_zero]
  · by_cases hv : ∀ i, IsIntegral ℚ (v i)
    · obtain ⟨E, _, u, rfl⟩ := exists_numberField_comp fun i ↦ (hv i).isAlgebraic
      have hcomp : veroneseMonomials d (algebraMap E F ∘ u) =
          algebraMap E F ∘ veroneseMonomials d u := by funext k; simp [veroneseMonomials_apply]
      rw [hcomp, absoluteProjectiveTupleHeight_comp, absoluteProjectiveTupleHeight_comp,
        absoluteProjectiveTupleHeight_eq, absoluteProjectiveTupleHeight_eq,
        mulHeight_veroneseMonomials, Real.rpow_pow_comm (mulHeight_pos _).le]
    · obtain ⟨i₀, hi₀⟩ := not_forall.mp hv
      let k₀ : Fin (veroneseDim N d) :=
        (veroneseExponentEquiv N d).symm ⟨Pi.single i₀ d, Fintype.sum_pi_single' i₀ d⟩
      have hk₀ : ¬ IsIntegral ℚ (veroneseMonomials d v k₀) := fun hint ↦ hi₀ <|
        ((by simp [k₀, veroneseMonomials_apply, Fintype.prod_pow_pi_single] :
          veroneseMonomials d v k₀ = v i₀ ^ d) ▸ hint).of_pow hd
      rw [absoluteProjectiveTupleHeight_of_not_isIntegral hi₀,
        absoluteProjectiveTupleHeight_of_not_isIntegral hk₀, one_pow]

end AbsSegreVeronese

end TauCeti

/-! ### Projective linear maps and automorphisms -/

namespace Projectivization

section LinearMapHelper

private lemma linearMap_apply_eq_sum_toMatrix {K : Type*} [Field K] {ι ι' : Type*}
    [Fintype ι] [Finite ι'] [DecidableEq ι]
    (f : (ι → K) →ₗ[K] (ι' → K)) (x : ι → K) :
    f x = fun j ↦ ∑ i, LinearMap.toMatrix (Pi.basisFun K ι) (Pi.basisFun K ι') f j i * x i := by
  ext j
  have h := congrFun (LinearMap.toMatrix_mulVec_repr (Pi.basisFun K ι) (Pi.basisFun K ι') f x) j
  simpa [Matrix.mulVec, dotProduct] using h.symm

private lemma map_symm_map_linearEquiv {K : Type*} [Field K] {ι ι' : Type*}
    (e : (ι → K) ≃ₗ[K] (ι' → K)) (p : ℙ K (ι → K)) :
    map e.symm.toLinearMap e.symm.injective (map e.toLinearMap e.injective p) = p := by
  induction p using Projectivization.ind with | h x hx => ?_
  rw [map_mk, map_mk]; exact (mk_eq_mk_iff' K _ _ _ _).mpr ⟨1, by simp⟩

end LinearMapHelper

section LinearAutomorphism

variable {K : Type*} [Field K] [Height.AdmissibleAbsValues K]

/-- Multiplicative height upper bound for `Projectivization.map f hf` represented by an uncurried
coefficient tuple `A : ι' × ι → K` over a nonempty finite domain `ι`. -/
theorem mulHeight_map_le_of_uncurried {ι ι' : Type*} [Fintype ι] [Nonempty ι] [Finite ι']
    {f : (ι → K) →ₗ[K] (ι' → K)} (hf : Function.Injective f) (A : ι' × ι → K)
    (hA : ∀ (x : ι → K) (j : ι'), f x j = ∑ i, A (j, i) * x i) (p : ℙ K (ι → K)) :
    (map f hf p).mulHeight ≤
      Nat.card ι ^ Height.totalWeight K * Height.mulHeight A * p.mulHeight := by
  induction p using Projectivization.ind with | h x hx => ?_
  rw [map_mk, mulHeight_mk, mulHeight_mk, show f x = fun j ↦ ∑ i, A (j, i) * x i from funext (hA x)]
  exact Height.mulHeight_linearMap_apply_le A x

/-- Logarithmic height upper bound for `Projectivization.map f hf` represented by an uncurried
coefficient tuple `A : ι' × ι → K` over any finite domain `ι`. -/
theorem logHeight_map_le_of_uncurried {ι ι' : Type*} [Fintype ι] [Finite ι']
    {f : (ι → K) →ₗ[K] (ι' → K)} (hf : Function.Injective f) (A : ι' × ι → K)
    (hA : ∀ (x : ι → K) (j : ι'), f x j = ∑ i, A (j, i) * x i) (p : ℙ K (ι → K)) :
    (map f hf p).logHeight ≤
      Height.totalWeight K * Real.log (Nat.card ι) + Height.logHeight A + p.logHeight := by
  induction p using Projectivization.ind with | h x hx => ?_
  rw [map_mk, logHeight_mk, logHeight_mk, show f x = fun j ↦ ∑ i, A (j, i) * x i from funext (hA x)]
  exact Height.logHeight_linearMap_apply_le A x

/-- Multiplicative height upper bound for `Projectivization.map f hf` represented by a matrix
`A : Matrix ι' ι K` (`Matrix.mulHeight A`) over nonempty finite `ι`. -/
theorem mulHeight_map_le_of_matrix {ι ι' : Type*} [Fintype ι] [Nonempty ι] [Finite ι']
    {f : (ι → K) →ₗ[K] (ι' → K)} (hf : Function.Injective f) (A : Matrix ι' ι K)
    (hA : ∀ (x : ι → K) (j : ι'), f x j = ∑ i, A j i * x i) (p : ℙ K (ι → K)) :
    (map f hf p).mulHeight ≤
      Nat.card ι ^ Height.totalWeight K * A.mulHeight * p.mulHeight := by
  rw [Matrix.mulHeight_def]
  exact mulHeight_map_le_of_uncurried hf (fun q : ι' × ι ↦ A q.1 q.2) hA p

/-- Logarithmic height upper bound for `Projectivization.map f hf` represented by a matrix
`A : Matrix ι' ι K` (`Matrix.logHeight A`) over any finite `ι`. -/
theorem logHeight_map_le_of_matrix {ι ι' : Type*} [Fintype ι] [Finite ι']
    {f : (ι → K) →ₗ[K] (ι' → K)} (hf : Function.Injective f) (A : Matrix ι' ι K)
    (hA : ∀ (x : ι → K) (j : ι'), f x j = ∑ i, A j i * x i) (p : ℙ K (ι → K)) :
    (map f hf p).logHeight ≤
      Height.totalWeight K * Real.log (Nat.card ι) + A.logHeight + p.logHeight := by
  rw [Matrix.logHeight_def]
  exact logHeight_map_le_of_uncurried hf (fun q : ι' × ι ↦ A q.1 q.2) hA p

/-- Multiplicative height upper bound for any injective linear map `f : (ι → K) →ₗ[K] (ι' → K)` in
terms of its standard-basis matrix `LinearMap.toMatrix (Pi.basisFun K ι) (Pi.basisFun K ι') f`. -/
theorem mulHeight_map_le {ι ι' : Type*} [Fintype ι] [Nonempty ι] [Finite ι']
    [DecidableEq ι] {f : (ι → K) →ₗ[K] (ι' → K)}
    (hf : Function.Injective f) (p : ℙ K (ι → K)) :
    (map f hf p).mulHeight ≤
      Nat.card ι ^ Height.totalWeight K *
        (LinearMap.toMatrix (Pi.basisFun K ι) (Pi.basisFun K ι') f).mulHeight * p.mulHeight :=
  mulHeight_map_le_of_matrix hf _ (fun x ↦ congrFun (linearMap_apply_eq_sum_toMatrix f x)) p

/-- Logarithmic height upper bound for any injective linear map `f : (ι → K) →ₗ[K] (ι' → K)` in
terms of its standard-basis matrix `LinearMap.toMatrix (Pi.basisFun K ι) (Pi.basisFun K ι') f`. -/
theorem logHeight_map_le {ι ι' : Type*} [Fintype ι] [Finite ι']
    [DecidableEq ι] {f : (ι → K) →ₗ[K] (ι' → K)}
    (hf : Function.Injective f) (p : ℙ K (ι → K)) :
    (map f hf p).logHeight ≤
      Height.totalWeight K * Real.log (Nat.card ι) +
        (LinearMap.toMatrix (Pi.basisFun K ι) (Pi.basisFun K ι') f).logHeight + p.logHeight :=
  logHeight_map_le_of_matrix hf _ (fun x ↦ congrFun (linearMap_apply_eq_sum_toMatrix f x)) p

/-- Multiplicative height lower bound under a linear equivalence `e : (ι → K) ≃ₗ[K] (ι' → K)` whose
inverse is represented by an uncurried coefficient tuple `B : ι × ι' → K`. -/
theorem mulHeight_map_linearEquiv_ge_of_uncurried {ι ι' : Type*} [Finite ι] [Fintype ι']
    [Nonempty ι'] (e : (ι → K) ≃ₗ[K] (ι' → K)) (B : ι × ι' → K)
    (hB : ∀ (y : ι' → K) (i : ι), e.symm y i = ∑ j, B (i, j) * y j) (p : ℙ K (ι → K)) :
    (Nat.card ι' ^ Height.totalWeight K * Height.mulHeight B)⁻¹ * p.mulHeight ≤
      (map e.toLinearMap e.injective p).mulHeight := by
  have hle := mulHeight_map_le_of_uncurried e.symm.injective B hB (map e.toLinearMap e.injective p)
  rw [map_symm_map_linearEquiv e p] at hle
  have hpos : 0 < (Nat.card ι' : ℝ) ^ Height.totalWeight K * Height.mulHeight B :=
    mul_pos (mod_cast Nat.one_le_pow _ _ Nat.card_pos) (Height.mulHeight_pos B)
  exact (inv_mul_le_iff₀ hpos).mpr hle

/-- Uniform logarithmic height distortion bound under a linear equivalence
`e : (ι → K) ≃ₗ[K] (ι' → K)` represented with its inverse by uncurried tuples `A` and `B`. -/
theorem abs_logHeight_map_linearEquiv_sub_le_of_uncurried {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : (ι → K) ≃ₗ[K] (ι' → K)) (A : ι' × ι → K) (B : ι × ι' → K)
    (hA : ∀ (x : ι → K) (j : ι'), e x j = ∑ i, A (j, i) * x i)
    (hB : ∀ (y : ι' → K) (i : ι), e.symm y i = ∑ j, B (i, j) * y j) (p : ℙ K (ι → K)) :
    |(map e.toLinearMap e.injective p).logHeight - p.logHeight| ≤
      max (Height.totalWeight K * Real.log (Nat.card ι) + Height.logHeight A)
        (Height.totalWeight K * Real.log (Nat.card ι') + Height.logHeight B) := by
  have h1 := logHeight_map_le_of_uncurried e.injective A hA p
  have h2 := logHeight_map_le_of_uncurried e.symm.injective B hB (map e.toLinearMap e.injective p)
  rw [map_symm_map_linearEquiv e p] at h2
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · linarith [le_max_left (Height.totalWeight K * Real.log (Nat.card ι) + Height.logHeight A)
      (Height.totalWeight K * Real.log (Nat.card ι') + Height.logHeight B)]
  · linarith [le_max_right (Height.totalWeight K * Real.log (Nat.card ι) + Height.logHeight A)
      (Height.totalWeight K * Real.log (Nat.card ι') + Height.logHeight B)]

/-- Multiplicative height lower bound under a linear equivalence `e : (ι → K) ≃ₗ[K] (ι' → K)` whose
inverse has matrix `B : Matrix ι ι' K`. -/
theorem mulHeight_map_linearEquiv_ge_of_matrix {ι ι' : Type*} [Finite ι] [Fintype ι'] [Nonempty ι']
    (e : (ι → K) ≃ₗ[K] (ι' → K)) (B : Matrix ι ι' K)
    (hB : ∀ (y : ι' → K) (i : ι), e.symm y i = ∑ j, B i j * y j) (p : ℙ K (ι → K)) :
    (Nat.card ι' ^ Height.totalWeight K * B.mulHeight)⁻¹ * p.mulHeight ≤
      (map e.toLinearMap e.injective p).mulHeight := by
  rw [Matrix.mulHeight_def]
  exact mulHeight_map_linearEquiv_ge_of_uncurried e (fun q : ι × ι' ↦ B q.1 q.2) hB p

/-- Uniform logarithmic height distortion bound under a linear equivalence
`e : (ι → K) ≃ₗ[K] (ι' → K)` with forward matrix `A` and inverse matrix `B`. -/
theorem abs_logHeight_map_linearEquiv_sub_le_of_matrix {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : (ι → K) ≃ₗ[K] (ι' → K)) (A : Matrix ι' ι K) (B : Matrix ι ι' K)
    (hA : ∀ (x : ι → K) (j : ι'), e x j = ∑ i, A j i * x i)
    (hB : ∀ (y : ι' → K) (i : ι), e.symm y i = ∑ j, B i j * y j) (p : ℙ K (ι → K)) :
    |(map e.toLinearMap e.injective p).logHeight - p.logHeight| ≤
      max (Height.totalWeight K * Real.log (Nat.card ι) + A.logHeight)
        (Height.totalWeight K * Real.log (Nat.card ι') + B.logHeight) := by
  rw [Matrix.logHeight_def, Matrix.logHeight_def]
  exact abs_logHeight_map_linearEquiv_sub_le_of_uncurried e
    (fun q : ι' × ι ↦ A q.1 q.2) (fun q : ι × ι' ↦ B q.1 q.2) hA hB p

/-- Multiplicative height lower bound under any linear equivalence `e : (ι → K) ≃ₗ[K] (ι' → K)` in
terms of the standard-basis matrix of `e.symm`. -/
theorem mulHeight_map_linearEquiv_ge {ι ι' : Type*} [Finite ι] [Fintype ι'] [Nonempty ι']
    [DecidableEq ι'] (e : (ι → K) ≃ₗ[K] (ι' → K)) (p : ℙ K (ι → K)) :
    (Nat.card ι' ^ Height.totalWeight K *
        (LinearMap.toMatrix (Pi.basisFun K ι') (Pi.basisFun K ι) e.symm.toLinearMap).mulHeight)⁻¹ *
      p.mulHeight ≤ (map e.toLinearMap e.injective p).mulHeight :=
  mulHeight_map_linearEquiv_ge_of_matrix e _
    (fun y ↦ congrFun (linearMap_apply_eq_sum_toMatrix e.symm.toLinearMap y)) p

/-- Uniform logarithmic height distortion bound under any linear equivalence
`e : (ι → K) ≃ₗ[K] (ι' → K)` in terms of the standard-basis matrices of `e` and `e.symm`. -/
theorem abs_logHeight_map_linearEquiv_sub_le {ι ι' : Type*} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] (e : (ι → K) ≃ₗ[K] (ι' → K)) (p : ℙ K (ι → K)) :
    |(map e.toLinearMap e.injective p).logHeight - p.logHeight| ≤
      max
        (Height.totalWeight K * Real.log (Nat.card ι) +
          (LinearMap.toMatrix (Pi.basisFun K ι) (Pi.basisFun K ι') e.toLinearMap).logHeight)
        (Height.totalWeight K * Real.log (Nat.card ι') +
          (LinearMap.toMatrix (Pi.basisFun K ι') (Pi.basisFun K ι) e.symm.toLinearMap).logHeight) :=
  abs_logHeight_map_linearEquiv_sub_le_of_matrix e _ _
    (fun x ↦ congrFun (linearMap_apply_eq_sum_toMatrix e.toLinearMap x))
    (fun y ↦ congrFun (linearMap_apply_eq_sum_toMatrix e.symm.toLinearMap y)) p

end LinearAutomorphism

section SumDiffExample

/-- The `ℚ`-linear automorphism `(x₀, x₁) ↦ (x₀ + x₁, x₀ - x₁)` of `Fin 2 → ℚ`, with explicit
inverse `(y₀, y₁) ↦ ((y₀ + y₁) / 2, (y₀ - y₁) / 2)`. -/
def sumDiffLinearEquiv : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) where
  toFun x := ![x 0 + x 1, x 0 - x 1]
  map_add' x y := by ext i; fin_cases i <;> simp [add_add_add_comm, add_sub_add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp [mul_add, mul_sub]
  invFun y := ![(y 0 + y 1) / 2, (y 0 - y 1) / 2]
  left_inv x := by ext i; fin_cases i <;> simp [add_add_sub_cancel, add_sub_sub_cancel]
  right_inv y := by
    ext i; fin_cases i <;> simp [add_div, sub_div, add_add_sub_cancel, add_sub_sub_cancel]

/-- Forward evaluation formula for `sumDiffLinearEquiv`. -/
@[simp, grind =] theorem sumDiffLinearEquiv_apply (x : Fin 2 → ℚ) :
    sumDiffLinearEquiv x = ![x 0 + x 1, x 0 - x 1] := by rfl

/-- Inverse evaluation formula for `sumDiffLinearEquiv`. -/
@[simp, grind =] theorem sumDiffLinearEquiv_symm_apply (y : Fin 2 → ℚ) :
    sumDiffLinearEquiv.symm y = ![(y 0 + y 1) / 2, (y 0 - y 1) / 2] := by rfl

/-- The rational projective point `p = [1 : 2] ∈ ℙ ℚ (Fin 2 → ℚ)` has multiplicative height `2`. -/
theorem mulHeight_mk_one_two_rat :
    (mk ℚ ![(1 : ℚ), 2] (by simp)).mulHeight = 2 := by
  rw [mulHeight_mk, ← Height.mulHeight₁_div_eq_mulHeight,
    show (1 : ℚ) / 2 = ((1 : ℤ) : ℚ) / (2 : ℤ) by norm_num,
    Rat.mulHeight₁_intCast_div_of_isCoprime (by decide)]; norm_num

/-- Under `sumDiffLinearEquiv`, `[1 : 2]` maps to `[3 : -1]` of multiplicative height `3`. -/
theorem mulHeight_map_sumDiffLinearEquiv_mk_one_two_rat :
    (map sumDiffLinearEquiv.toLinearMap sumDiffLinearEquiv.injective
      (mk ℚ ![(1 : ℚ), 2] (by simp))).mulHeight = 3 := by
  have heval : sumDiffLinearEquiv ![(1 : ℚ), 2] = ![(3 : ℚ), -1] := by
    ext i; fin_cases i <;> norm_num
  rw [map_mk, mulHeight_mk]
  change Height.mulHeight (sumDiffLinearEquiv ![(1 : ℚ), 2]) = 3
  rw [heval, ← Height.mulHeight₁_div_eq_mulHeight,
    show (3 : ℚ) / (-1 : ℚ) = ((3 : ℤ) : ℚ) / (-1 : ℤ) by norm_num,
    Rat.mulHeight₁_intCast_div_of_isCoprime (by decide)]; norm_num

/-- Projective linear automorphisms need not preserve projective height: at `p = [1 : 2]` over `ℚ`,
`sumDiffLinearEquiv` sends a point of multiplicative height `2` to one of height `3 ≠ 2`. -/
theorem mulHeight_map_sumDiffLinearEquiv_ne :
    let p := mk ℚ ![(1 : ℚ), 2] (by simp)
    p.mulHeight = 2 ∧
      (map sumDiffLinearEquiv.toLinearMap sumDiffLinearEquiv.injective p).mulHeight = 3 ∧
      (map sumDiffLinearEquiv.toLinearMap sumDiffLinearEquiv.injective p).mulHeight ≠
        p.mulHeight := by
  refine ⟨mulHeight_mk_one_two_rat, mulHeight_map_sumDiffLinearEquiv_mk_one_two_rat, ?_⟩
  rw [mulHeight_mk_one_two_rat, mulHeight_map_sumDiffLinearEquiv_mk_one_two_rat]; norm_num

end SumDiffExample

end Projectivization

/-! ### Homogeneous morphisms & Nullstellensatz -/

namespace MvPolynomial

section BasePointFree

variable {K : Type*} [Field K] {ι ι' : Type*}

/-- A family `P : ι' → MvPolynomial ι K` of multivariate polynomials is base-point-free homogeneous
of degree `d` over `K` if each `P j` is homogeneous of degree `d` and `(P j).eval x` does not vanish
simultaneously at any nonzero tuple `x : ι → K`. -/
def IsBasePointFreeHomogeneous (d : ℕ) (P : ι' → MvPolynomial ι K) : Prop :=
  (∀ j, (P j).IsHomogeneous d) ∧ ∀ x : ι → K, x ≠ 0 → (fun j ↦ (P j).eval x) ≠ 0

/-- Unfolding equation for `IsBasePointFreeHomogeneous`. -/
theorem isBasePointFreeHomogeneous_def (d : ℕ) (P : ι' → MvPolynomial ι K) :
    IsBasePointFreeHomogeneous d P =
      ((∀ j, (P j).IsHomogeneous d) ∧ ∀ x : ι → K, x ≠ 0 → (fun j ↦ (P j).eval x) ≠ 0) := by rfl

/-- Unfolding equivalence for `IsBasePointFreeHomogeneous`. -/
@[simp, grind =] theorem isBasePointFreeHomogeneous_iff (d : ℕ) (P : ι' → MvPolynomial ι K) :
    IsBasePointFreeHomogeneous d P ↔
      (∀ j, (P j).IsHomogeneous d) ∧ ∀ x : ι → K, x ≠ 0 → (fun j ↦ (P j).eval x) ≠ 0 := Iff.rfl

/-- Every member of a base-point-free homogeneous family of degree `d` is homogeneous of degree
`d`. -/
theorem IsBasePointFreeHomogeneous.isHomogeneous {d : ℕ} {P : ι' → MvPolynomial ι K}
    (hP : IsBasePointFreeHomogeneous d P) (j : ι') : (P j).IsHomogeneous d := hP.1 j

/-- Evaluating a base-point-free homogeneous family at any nonzero vector yields a nonzero tuple. -/
theorem IsBasePointFreeHomogeneous.eval_ne_zero {d : ℕ} {P : ι' → MvPolynomial ι K}
    (hP : IsBasePointFreeHomogeneous d P) {x : ι → K} (hx : x ≠ 0) :
    (fun j ↦ (P j).eval x) ≠ 0 := hP.2 x hx

/-- Coordinate `d`-th powers `i ↦ X i ^ d` form a base-point-free homogeneous family of degree `d`
over any field `K`. -/
theorem isBasePointFreeHomogeneous_X_pow (d : ℕ) :
    IsBasePointFreeHomogeneous d (fun i : ι ↦ (X i : MvPolynomial ι K) ^ d) := by
  refine ⟨fun i ↦ by simpa using (isHomogeneous_X K i).pow d, fun x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact Function.ne_iff.mpr ⟨i, by simpa using pow_ne_zero d hi⟩

/-- Positive `[Nontrivial]` witness for `IsBasePointFreeHomogeneous` on `Fin 2 → ℚ`. -/
theorem exists_isBasePointFreeHomogeneous_rat (d : ℕ) :
    ∃ P : Fin 2 → MvPolynomial (Fin 2) ℚ, IsBasePointFreeHomogeneous d P :=
  ⟨fun i ↦ X i ^ d, isBasePointFreeHomogeneous_X_pow d⟩

/-- The repeated linear coordinate family `![X 0, X 0]` on `Fin 2` over `ℚ` is homogeneous of degree
`1` but fails `IsBasePointFreeHomogeneous` because it vanishes at `![0, 1] ≠ 0`. -/
theorem not_isBasePointFreeHomogeneous_const_X_zero :
    ¬ IsBasePointFreeHomogeneous 1
      (fun _ : Fin 2 ↦ (X 0 : MvPolynomial (Fin 2) ℚ)) := by
  intro h
  exact h.eval_ne_zero (x := ![(0 : ℚ), 1]) (Function.ne_iff.mpr ⟨1, by simp⟩) (by ext j; simp)

/-- Negative `[Nontrivial]` witness for `IsBasePointFreeHomogeneous` on `Fin 2 → ℚ`. -/
theorem exists_not_isBasePointFreeHomogeneous_rat :
    ∃ P : Fin 2 → MvPolynomial (Fin 2) ℚ,
      (∀ j, (P j).IsHomogeneous 1) ∧ ¬ IsBasePointFreeHomogeneous 1 P :=
  ⟨fun _ ↦ X 0, fun _ ↦ isHomogeneous_X ℚ 0, not_isBasePointFreeHomogeneous_const_X_zero⟩

end BasePointFree

section Nullstellensatz

/-- **Hilbert's Nullstellensatz criterion on projective space**
: for an algebraically closed extension `L / K`, a family
`P: ι' → MvPolynomial ι K` of degree-`d` homogeneous polynomials over `K` has no nontrivial common
zero in `(ι → L) \ {0}` if and only if there exist `m: ℕ` and degree-`m` homogeneous polynomials
`Q: ι × ι' → MvPolynomial ι K` over `K` such that `∑ j, Q (i, j) * P j = X i ^ (m + d)` for every
coordinate `i: ι`. -/
theorem exists_homogeneous_sum_mul_eq_X_pow_iff
    {K L ι ι' : Type*} [Field K] [Field L] [Algebra K L] [IsAlgClosed L]
    [Finite ι] [Fintype ι'] {d : ℕ}
    {P : ι' → MvPolynomial ι K} (hP : ∀ j, (P j).IsHomogeneous d) :
    (∀ x : ι → L, x ≠ 0 → (fun j ↦ aeval x (P j)) ≠ 0) ↔
      ∃ (m : ℕ) (Q : ι × ι' → MvPolynomial ι K),
        (∀ a, (Q a).IsHomogeneous m) ∧
        ∀ i : ι, ∑ j, Q (i, j) * P j = X i ^ (m + d) := by
  let _ := Fintype.ofFinite ι
  refine ⟨fun hzero ↦ ?_, fun ⟨m, Q, _, hPQ⟩ x hx hPx ↦ ?_⟩
  · have hrad (i : ι) : (X i : MvPolynomial ι K) ∈ (Ideal.span (Set.range P)).radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := L)]
      refine mem_vanishingIdeal_iff.mpr fun x hx ↦ ?_
      by_cases hx0 : x = 0
      · subst hx0; simp
      · exfalso; refine hzero x hx0 (funext fun j ↦ ?_)
        rw [zeroLocus_span] at hx; exact hx (P j) ⟨j, rfl⟩
    choose r hr using fun i ↦ Ideal.mem_radical_iff.mp (hrad i)
    let m : ℕ := Finset.univ.sup r
    have hmem (i : ι) : (X i : MvPolynomial ι K) ^ (m + d) ∈ Ideal.span (Set.range P) := by
      have hle : r i ≤ m + d :=
        (Finset.le_sup (f := r) (Finset.mem_univ i)).trans (Nat.le_add_right m d)
      rw [← Nat.add_sub_of_le hle, pow_add]; exact Ideal.mul_mem_right _ _ (hr i)
    have hsum_mem (i : ι) : ∃ c : ι' → MvPolynomial ι K, ∑ j, c j * P j = X i ^ (m + d) := by
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hmem i)
      exact ⟨fun j ↦ c j, by simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype] using hc⟩
    choose c hc using hsum_mem
    refine ⟨m, fun a ↦ homogeneousComponent m (c a.1 a.2),
      fun a ↦ homogeneousComponent_isHomogeneous m _, fun i ↦ ?_⟩
    have hcomp := congrArg (homogeneousComponent (m + d)) (hc i)
    have hX : homogeneousComponent (m + d) ((X i : MvPolynomial ι K) ^ (m + d)) =
        X i ^ (m + d) :=
      homogeneousComponent_eq_self (by simpa using (isHomogeneous_X K i).pow (m + d))
    rw [map_sum, hX] at hcomp
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) hcomp
    rw [IsHomogeneous.homogeneousComponent_mul_right (hP j) (c i j) (m + d),
      ite_eq_left (Nat.le_add_left d m), Nat.add_sub_cancel]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have hev := congrArg (aeval x) (hPQ i)
    simp only [map_sum, map_mul, map_pow, aeval_X] at hev
    have h0 : ∑ j, (aeval x) (Q (i, j)) * (aeval x) (P j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have hj : aeval x (P j) = 0 := congrFun hPx j
        rw [hj, mul_zero]
    exact pow_ne_zero (m + d) hi (hev.symm.trans h0)

end Nullstellensatz

end MvPolynomial

namespace Projectivization

open MvPolynomial Height

section HomogMorphism

variable {K : Type*} [Field K] {ι ι' : Type*}

/-- The homogeneous projective morphism `ℙ K (ι → K) → ℙ K (ι' → K)` induced by a base-point-free
homogeneous polynomial family `P` of degree `d`, sending `[x]` to `[j ↦ (P j).eval x]`. -/
noncomputable def homogEvalMap {d : ℕ} {P : ι' → MvPolynomial ι K}
    (hP : IsBasePointFreeHomogeneous d P) : ℙ K (ι → K) → ℙ K (ι' → K) :=
  Projectivization.lift
    (fun x : { v : ι → K // v ≠ 0 } ↦
      mk K (fun j ↦ (P j).eval x.val) (hP.eval_ne_zero x.prop))
    (by rintro ⟨-, hx⟩ ⟨y, hy⟩ t rfl
        refine (mk_eq_mk_iff' K _ _ _ _).mpr ⟨t ^ d, funext fun j ↦ ?_⟩
        simpa [smul_eq_mul] using (IsHomogeneous.eval_smul (hP.isHomogeneous j) t y).symm)

/-- Unfolding formula for `homogEvalMap` on the chosen representative `p.rep`. -/
theorem homogEvalMap_def {d : ℕ} {P : ι' → MvPolynomial ι K}
    (hP : IsBasePointFreeHomogeneous d P) (p : ℙ K (ι → K)) :
    homogEvalMap hP p = mk K (fun j ↦ (P j).eval p.rep) (hP.eval_ne_zero p.rep_ne_zero) := by
  (conv_lhs => rw [← p.mk_rep]); rfl

/-- Evaluation of `homogEvalMap` on a projective class `mk K x hx`. -/
@[simp, grind =] theorem homogEvalMap_mk {d : ℕ} {P : ι' → MvPolynomial ι K}
    (hP : IsBasePointFreeHomogeneous d P) {x : ι → K} (hx : x ≠ 0) :
    homogEvalMap hP (mk K x hx) = mk K (fun j ↦ (P j).eval x) (hP.eval_ne_zero hx) := by rfl

end HomogMorphism

section WeilBounds

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

/-- Weil's explicit multiplicative height upper bound for a base-point-free homogeneous morphism of
degree `d`: `(homogEvalMap hP p).mulHeight ≤ max (mulHeightBound P) 1 * p.mulHeight ^ d`. -/
theorem mulHeight_homogEvalMap_le {ι ι' : Type*} [Finite ι] [Finite ι'] {d : ℕ}
    {P : ι' → MvPolynomial ι K} (hP : IsBasePointFreeHomogeneous d P) (p : ℙ K (ι → K)) :
    (homogEvalMap hP p).mulHeight ≤ max (mulHeightBound P) 1 * p.mulHeight ^ d := by
  induction p using Projectivization.ind with | h x hx => ?_
  rw [homogEvalMap_mk, mulHeight_mk, mulHeight_mk]; exact mulHeight_eval_le hP.isHomogeneous x

/-- Weil's explicit logarithmic height upper bound for a base-point-free homogeneous morphism of
degree `d`: `(homogEvalMap hP p).logHeight ≤ log (max (mulHeightBound P) 1) + d * p.logHeight`. -/
theorem logHeight_homogEvalMap_le {ι ι' : Type*} [Finite ι] [Finite ι'] {d : ℕ}
    {P : ι' → MvPolynomial ι K} (hP : IsBasePointFreeHomogeneous d P) (p : ℙ K (ι → K)) :
    (homogEvalMap hP p).logHeight ≤ Real.log (max (mulHeightBound P) 1) + d * p.logHeight := by
  induction p using Projectivization.ind with | h x hx => ?_
  rw [homogEvalMap_mk, logHeight_mk, logHeight_mk]; exact logHeight_eval_le hP.isHomogeneous x

/-- Weil's explicit multiplicative height lower bound for a base-point-free homogeneous morphism of
degree `d` admitting a degree-`m` Nullstellensatz witness `Q`. -/
theorem mulHeight_homogEvalMap_ge {ι ι' : Type*} [Finite ι] [Fintype ι'] {m d : ℕ}
    {P : ι' → MvPolynomial ι K} (hP : IsBasePointFreeHomogeneous d P)
    {Q : ι × ι' → MvPolynomial ι K} (hQ : ∀ a, (Q a).IsHomogeneous m)
    (hPQ : ∀ (x : ι → K) (i : ι), ∑ j, (Q (i, j)).eval x * (P j).eval x = x i ^ (m + d))
    (p : ℙ K (ι → K)) :
    (Nat.card ι' ^ totalWeight K * max (mulHeightBound Q) 1)⁻¹ * p.mulHeight ^ d ≤
      (homogEvalMap hP p).mulHeight := by
  induction p using Projectivization.ind with | h x hx => ?_
  rw [homogEvalMap_mk, mulHeight_mk, mulHeight_mk]; exact mulHeight_eval_ge hQ P (hPQ x)

/-- Weil's explicit logarithmic height lower bound for a base-point-free homogeneous morphism of
degree `d` admitting a degree-`m` Nullstellensatz witness `Q`. -/
theorem logHeight_homogEvalMap_ge {ι ι' : Type*} [Finite ι] [Fintype ι'] {m d : ℕ}
    {P : ι' → MvPolynomial ι K} (hP : IsBasePointFreeHomogeneous d P)
    {Q : ι × ι' → MvPolynomial ι K} (hQ : ∀ a, (Q a).IsHomogeneous m)
    (hPQ : ∀ (x : ι → K) (i : ι), ∑ j, (Q (i, j)).eval x * (P j).eval x = x i ^ (m + d))
    (p : ℙ K (ι → K)) :
    -(totalWeight K * Real.log (Nat.card ι') + Real.log (max (mulHeightBound Q) 1)) +
        d * p.logHeight ≤
      (homogEvalMap hP p).logHeight := by
  induction p using Projectivization.ind with | h x hx => ?_
  rw [homogEvalMap_mk, logHeight_mk, logHeight_mk]
  have hge := logHeight_eval_ge hQ P (hPQ x)
  obtain ⟨j₀, -⟩ := Function.ne_iff.mp (hP.eval_ne_zero hx)
  have : Nonempty ι' := ⟨j₀⟩
  have hcard : (Nat.card ι' : ℝ) ^ totalWeight K ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hlog : Real.log ((Nat.card ι' : ℝ) ^ totalWeight K * max (mulHeightBound Q) 1) =
      totalWeight K * Real.log (Nat.card ι') + Real.log (max (mulHeightBound Q) 1) := by
    rw [Real.log_mul hcard (by positivity), Real.log_pow]
  linarith

/-- Explicit uniform bound on `|(homogEvalMap hP p).logHeight - d * p.logHeight|` for a
base-point-free homogeneous morphism admitting a degree-`m` Nullstellensatz witness `Q`. -/
theorem abs_logHeight_homogEvalMap_sub_le {ι ι' : Type*} [Finite ι] [Fintype ι'] {m d : ℕ}
    {P : ι' → MvPolynomial ι K} (hP : IsBasePointFreeHomogeneous d P)
    {Q : ι × ι' → MvPolynomial ι K} (hQ : ∀ a, (Q a).IsHomogeneous m)
    (hPQ : ∀ (x : ι → K) (i : ι), ∑ j, (Q (i, j)).eval x * (P j).eval x = x i ^ (m + d))
    (p : ℙ K (ι → K)) :
    |(homogEvalMap hP p).logHeight - d * p.logHeight| ≤
      max (Real.log (max (mulHeightBound P) 1))
        (totalWeight K * Real.log (Nat.card ι') + Real.log (max (mulHeightBound Q) 1)) := by
  have h1 := logHeight_homogEvalMap_le hP p
  have h2 := logHeight_homogEvalMap_ge hP hQ hPQ p
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · linarith [le_max_left (Real.log (max (mulHeightBound P) 1))
      (totalWeight K * Real.log (Nat.card ι') + Real.log (max (mulHeightBound Q) 1))]
  · linarith [le_max_right (Real.log (max (mulHeightBound P) 1))
      (totalWeight K * Real.log (Nat.card ι') + Real.log (max (mulHeightBound Q) 1))]

end WeilBounds

/-! ### Dynamical canonical height ( (c)) -/

section CanonicalHomogHeight

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*} [Fintype ι]

/-- For a homogeneous projective endomorphism `homogEvalMap hP` of degree `d ≥ 2` admitting a
Nullstellensatz witness `Q`, `Projectivization.logHeight` is `(homogEvalMap hP, d)`-quasi-scaling
on `ℙ K (ι → K)`. -/
theorem isQuasiScalingHeight_logHeight_homogEvalMap {m d : ℕ} (hd : 2 ≤ d)
    {P : ι → MvPolynomial ι K} (hP : IsBasePointFreeHomogeneous d P)
    {Q : ι × ι → MvPolynomial ι K} (hQ : ∀ a, (Q a).IsHomogeneous m)
    (hPQ : ∀ (x : ι → K) (i : ι), ∑ j, (Q (i, j)).eval x * (P j).eval x = x i ^ (m + d)) :
    IsQuasiScalingHeight (homogEvalMap hP) (d : ℝ) logHeight := by
  rw [isQuasiScalingHeight_iff]
  exact ⟨by exact_mod_cast Nat.lt_of_lt_of_le one_lt_two hd, _,
    abs_logHeight_homogEvalMap_sub_le hP hQ hPQ⟩

/-- The Call–Silverman dynamical canonical height on `ℙ K (ι → K)` associated to a base-point-free
homogeneous endomorphism `homogEvalMap hP` of degree `d`. -/
noncomputable def canonicalHomogHeight {d : ℕ} {P : ι → MvPolynomial ι K}
    (hP : IsBasePointFreeHomogeneous d P) (p : ℙ K (ι → K)) : ℝ :=
  dynamicalHeight (homogEvalMap hP) (d : ℝ) logHeight p

/-- Unfolding equation for `canonicalHomogHeight`. -/
theorem canonicalHomogHeight_def {d : ℕ} {P : ι → MvPolynomial ι K}
    (hP : IsBasePointFreeHomogeneous d P) (p : ℙ K (ι → K)) :
    canonicalHomogHeight hP p = dynamicalHeight (homogEvalMap hP) (d : ℝ) logHeight p := by rfl

/-- Exact degree-`d` scaling of `canonicalHomogHeight` along `homogEvalMap hP` when `d ≥ 2` and
`(P, Q)` satisfies the Nullstellensatz identity. -/
theorem canonicalHomogHeight_homogEvalMap {m d : ℕ} (hd : 2 ≤ d)
    {P : ι → MvPolynomial ι K} (hP : IsBasePointFreeHomogeneous d P)
    {Q : ι × ι → MvPolynomial ι K} (hQ : ∀ a, (Q a).IsHomogeneous m)
    (hPQ : ∀ (x : ι → K) (i : ι), ∑ j, (Q (i, j)).eval x * (P j).eval x = x i ^ (m + d))
    (p : ℙ K (ι → K)) :
    canonicalHomogHeight hP (homogEvalMap hP p) = d * canonicalHomogHeight hP p :=
  dynamicalHeight_apply_map (isQuasiScalingHeight_logHeight_homogEvalMap hd hP hQ hPQ) p

/-- Exact iterate scaling of `canonicalHomogHeight` along `(homogEvalMap hP)^[n]` when `d ≥ 2` and
`(P, Q)` satisfies the Nullstellensatz identity. -/
theorem canonicalHomogHeight_iterate {m d : ℕ} (hd : 2 ≤ d)
    {P : ι → MvPolynomial ι K} (hP : IsBasePointFreeHomogeneous d P)
    {Q : ι × ι → MvPolynomial ι K} (hQ : ∀ a, (Q a).IsHomogeneous m)
    (hPQ : ∀ (x : ι → K) (i : ι), ∑ j, (Q (i, j)).eval x * (P j).eval x = x i ^ (m + d))
    (n : ℕ) (p : ℙ K (ι → K)) :
    canonicalHomogHeight hP ((homogEvalMap hP)^[n] p) =
      (d : ℝ) ^ n * canonicalHomogHeight hP p :=
  dynamicalHeight_iterate (isQuasiScalingHeight_logHeight_homogEvalMap hd hP hQ hPQ) n p

/-- The dynamical canonical height `canonicalHomogHeight hP` is everywhere nonnegative when `d ≥ 2`
and `(P, Q)` satisfies the Nullstellensatz identity. -/
theorem canonicalHomogHeight_nonneg {m d : ℕ} (hd : 2 ≤ d)
    {P : ι → MvPolynomial ι K} (hP : IsBasePointFreeHomogeneous d P)
    {Q : ι × ι → MvPolynomial ι K} (hQ : ∀ a, (Q a).IsHomogeneous m)
    (hPQ : ∀ (x : ι → K) (i : ι), ∑ j, (Q (i, j)).eval x * (P j).eval x = x i ^ (m + d))
    (p : ℙ K (ι → K)) :
    0 ≤ canonicalHomogHeight hP p := by
  refine dynamicalHeight_nonneg_of_bddBelow
    (isQuasiScalingHeight_logHeight_homogEvalMap hd hP hQ hPQ) ⟨0, ?_⟩ p
  rintro _ ⟨q, rfl⟩; exact q.logHeight_nonneg

/-- Explicit uniform difference bound `|canonicalHomogHeight hP p - p.logHeight| ≤ C / (d - 1)` for
`C = max (log (max (mulHeightBound P) 1)) (totalWeight K * log #ι + log (max (mulHeightBound Q) 1))`
when `d ≥ 2`. -/
theorem abs_canonicalHomogHeight_sub_logHeight_le {m d : ℕ} (hd : 2 ≤ d)
    {P : ι → MvPolynomial ι K} (hP : IsBasePointFreeHomogeneous d P)
    {Q : ι × ι → MvPolynomial ι K} (hQ : ∀ a, (Q a).IsHomogeneous m)
    (hPQ : ∀ (x : ι → K) (i : ι), ∑ j, (Q (i, j)).eval x * (P j).eval x = x i ^ (m + d))
    (p : ℙ K (ι → K)) :
    |canonicalHomogHeight hP p - p.logHeight| ≤
      max (Real.log (max (mulHeightBound P) 1))
        (totalWeight K * Real.log (Nat.card ι) + Real.log (max (mulHeightBound Q) 1)) /
        ((d : ℝ) - 1) :=
  abs_dynamicalHeight_sub_le (by exact_mod_cast Nat.lt_of_lt_of_le one_lt_two hd)
    (abs_logHeight_homogEvalMap_sub_le hP hQ hPQ) p

/-- Uniqueness characterization of `canonicalHomogHeight hP` as the unique real-valued function on
`ℙ K (ι → K)` within bounded distance of `logHeight` that scales by `d` along `homogEvalMap hP`. -/
theorem eq_canonicalHomogHeight_iff {m d : ℕ} (hd : 2 ≤ d)
    {P : ι → MvPolynomial ι K} (hP : IsBasePointFreeHomogeneous d P)
    {Q : ι × ι → MvPolynomial ι K} (hQ : ∀ a, (Q a).IsHomogeneous m)
    (hPQ : ∀ (x : ι → K) (i : ι), ∑ j, (Q (i, j)).eval x * (P j).eval x = x i ^ (m + d))
    {H : ℙ K (ι → K) → ℝ} :
    H = canonicalHomogHeight hP ↔
      (∀ p, H (homogEvalMap hP p) = d * H p) ∧ ∃ M : ℝ, ∀ p, |H p - p.logHeight| ≤ M :=
  eq_dynamicalHeight_iff (isQuasiScalingHeight_logHeight_homogEvalMap hd hP hQ hPQ)

/-- Whenever scalar multiplicative height on `K` has the Northcott property,
`canonicalHomogHeight hP` has the Northcott finiteness property on `ℙ K (ι → K)`. -/
theorem northcott_canonicalHomogHeight {m d : ℕ} (hd : 2 ≤ d)
    {P : ι → MvPolynomial ι K} (hP : IsBasePointFreeHomogeneous d P)
    {Q : ι × ι → MvPolynomial ι K} (hQ : ∀ a, (Q a).IsHomogeneous m)
    (hPQ : ∀ (x : ι → K) (i : ι), ∑ j, (Q (i, j)).eval x * (P j).eval x = x i ^ (m + d))
    [Northcott (mulHeight₁ (K := K))] :
    Northcott (canonicalHomogHeight hP) :=
  (northcott_dynamicalHeight_iff
    (isQuasiScalingHeight_logHeight_homogEvalMap hd hP hQ hPQ)).mpr inferInstance

/-- Whenever scalar multiplicative height on `K` has the Northcott property, a projective point
`p : ℙ K (ι → K)` satisfies `canonicalHomogHeight hP p = 0` if and only if `p` is preperiodic under
`homogEvalMap hP`. -/
theorem canonicalHomogHeight_eq_zero_iff_exists_iterate_eq {m d : ℕ} (hd : 2 ≤ d)
    {P : ι → MvPolynomial ι K} (hP : IsBasePointFreeHomogeneous d P)
    {Q : ι × ι → MvPolynomial ι K} (hQ : ∀ a, (Q a).IsHomogeneous m)
    (hPQ : ∀ (x : ι → K) (i : ι), ∑ j, (Q (i, j)).eval x * (P j).eval x = x i ^ (m + d))
    [Northcott (mulHeight₁ (K := K))] (p : ℙ K (ι → K)) :
    canonicalHomogHeight hP p = 0 ↔
      ∃ r s : ℕ, r < s ∧ (homogEvalMap hP)^[r] p = (homogEvalMap hP)^[s] p :=
  dynamicalHeight_eq_zero_iff_exists_iterate_eq
    (isQuasiScalingHeight_logHeight_homogEvalMap hd hP hQ hPQ) p

/-- For the coordinate `d`-th power morphism `P i = X i ^ d` (`d ≥ 2`), the dynamical canonical
height coincides identically with the standard logarithmic height `Projectivization.logHeight`. -/
theorem canonicalHomogHeight_X_pow_eq_logHeight {d : ℕ} (hd : 2 ≤ d) (p : ℙ K (ι → K)) :
    canonicalHomogHeight (isBasePointFreeHomogeneous_X_pow (K := K) (ι := ι) d) p =
      p.logHeight := by
  classical
  let P : ι → MvPolynomial ι K := fun i ↦ X i ^ d
  let Q : ι × ι → MvPolynomial ι K := fun a ↦ if a.1 = a.2 then 1 else 0
  have hQ (a : ι × ι) : (Q a).IsHomogeneous 0 := by
    dsimp only [Q]; split_ifs; exacts [isHomogeneous_one ι K, isHomogeneous_zero ι K 0]
  have hPQ (x : ι → K) (i : ι) : ∑ j, (Q (i, j)).eval x * (P j).eval x = x i ^ (0 + d) := by
    simp [P, Q]
  have hqs := isQuasiScalingHeight_logHeight_homogEvalMap hd
    (isBasePointFreeHomogeneous_X_pow (K := K) (ι := ι) d) hQ hPQ
  have hEq : (logHeight : ℙ K (ι → K) → ℝ) =
      canonicalHomogHeight (isBasePointFreeHomogeneous_X_pow (K := K) (ι := ι) d) := by
    refine eq_dynamicalHeight_of_map_eq_and_bdd hqs (fun q ↦ ?_) ⟨0, fun q ↦ by simp⟩
    induction q using Projectivization.ind with | h x hx => ?_
    rw [homogEvalMap_mk, logHeight_mk, logHeight_mk]
    have hpow : (fun j ↦ ((X j : MvPolynomial ι K) ^ d).eval x) = x ^ d := by ext j; simp
    rw [hpow, logHeight_pow]
  exact (congrFun hEq p).symm

/-- Concrete `[Nontrivial]` witness on `ℙ ℚ (Fin 2 → ℚ)`: for the squaring morphism
`![X 0 ^ 2, X 1 ^ 2]` at `p = [1 : 2]`, the dynamical canonical height equals `Real.log 2 > 0`. -/
theorem canonicalHomogHeight_sq_rat_eq_logHeight :
    let p := mk ℚ ![(1 : ℚ), 2] (by simp)
    canonicalHomogHeight (isBasePointFreeHomogeneous_X_pow (K := ℚ) (ι := Fin 2) 2) p =
      Real.log 2 ∧
      0 < canonicalHomogHeight (isBasePointFreeHomogeneous_X_pow (K := ℚ) (ι := Fin 2) 2) p := by
  have hlog : (mk ℚ ![(1 : ℚ), 2] (by simp)).logHeight = Real.log 2 := by
    rw [logHeight_eq_log_mulHeight, mulHeight_mk_one_two_rat]
  have hcan : canonicalHomogHeight (isBasePointFreeHomogeneous_X_pow (K := ℚ) (ι := Fin 2) 2)
      (mk ℚ ![(1 : ℚ), 2] (by simp)) = Real.log 2 := by
    rw [canonicalHomogHeight_X_pow_eq_logHeight (by omega), hlog]
  exact ⟨hcan, hcan ▸ Real.log_pos one_lt_two⟩

end CanonicalHomogHeight

end Projectivization
