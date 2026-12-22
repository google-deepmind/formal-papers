module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Discrete Valuation Ring Cokernel and Resultant Length Formulas

Module-length formulas over discrete valuation rings for square matrix cokernels and monic
polynomial Sylvester resultants, established via elementary Smith normal form reduction and the
Sylvester linear map.

## Main declarations

- `PaperLib.AlgebraicGeometry.length_cokernel_mulVecLin_eq_addVal_det`: over a discrete valuation
  ring `R`, the length of the cokernel of an `n × n` matrix `M` with `det M ≠ 0` equals the
  additive valuation of `det M`.
- `PaperLib.AlgebraicGeometry.length_quotient_span_pair_eq_addVal_resultant`: over a discrete
  valuation ring `R`, the length of `R[X] / (P, Q)` for monic polynomials `P, Q` with nonzero
  resultant equals the additive valuation of `resultant P Q`.

## References

* James H. Davenport, Matthew England, Scott McCallum, Ali K. Uncu, *Iterated Resultants and
  Rational Functions in Real Quantifier Elimination*, arXiv:2312.16210 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Function Polynomial Set IsDiscreteValuationRing

namespace PaperLib.AlgebraicGeometry

/-! ### 2. DVR Matrix Cokernel Length and Sylvester Resultant Length -/

section DVRLength

private theorem length_quotient_span_singleton_eq_addVal {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {a : R} (ha : a ≠ 0) :
    Module.length R (R ⧸ Ideal.span ({a} : Set R)) = addVal R a := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible R
  obtain ⟨k, u, rfl⟩ := eq_unit_mul_pow_irreducible ha hϖ
  have hval : addVal R (↑u * ϖ ^ k) = (k : ℕ∞) := by
    rw [addVal_mul, addVal_eq_zero_iff.2 u.isUnit, zero_add, addVal_pow, addVal_uniformizer hϖ,
      nsmul_eq_mul, mul_one]
  have hspan : Ideal.span ({(↑u : R) * ϖ ^ k} : Set R) = IsLocalRing.maximalIdeal R ^ k := by
    rw [Ideal.span_singleton_mul_left_unit u.isUnit, ← Ideal.span_singleton_pow,
      ← (irreducible_iff_uniformizer ϖ).1 hϖ]
  rw [hval, LinearEquiv.length_eq (Submodule.quotEquivOfEq _ _ hspan),
    length_quotient_pow_maximalIdeal]

private theorem length_cokernel_mul_left_unit {R : Type*} [CommRing R] {n : ℕ}
    (U M : Matrix (Fin n) (Fin n) R) (hU : IsUnit U.det) :
    Module.length R ((Fin n → R) ⧸ LinearMap.range (U * M).mulVecLin) =
      Module.length R ((Fin n → R) ⧸ LinearMap.range M.mulVecLin) := by
  obtain ⟨U_u, hU_u⟩ := (Matrix.isUnit_iff_isUnit_det U).2 hU
  let e : (Fin n → R) ≃ₗ[R] (Fin n → R) := LinearEquiv.ofLinearMap U.mulVecLin
    (↑(U_u⁻¹) : Matrix (Fin n) (Fin n) R).mulVecLin
    (LinearMap.ext fun _ ↦ by simp [Matrix.mulVec_mulVec, ← hU_u])
    (LinearMap.ext fun _ ↦ by simp [Matrix.mulVec_mulVec, ← hU_u])
  have hmap : (LinearMap.range M.mulVecLin).map (e : (Fin n → R) →ₗ[R] (Fin n → R)) =
      LinearMap.range (U * M).mulVecLin := by
    ext x; simp only [Submodule.mem_map, LinearMap.mem_range, e, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_ofLinearMap, Matrix.mulVecLin_apply]
    exact ⟨fun ⟨_, ⟨v, rfl⟩, hx⟩ ↦ ⟨v, by rwa [← Matrix.mulVec_mulVec]⟩,
      fun ⟨v, hv⟩ ↦ ⟨M.mulVec v, ⟨v, rfl⟩, by rwa [Matrix.mulVec_mulVec]⟩⟩
  exact (LinearEquiv.length_eq (Submodule.Quotient.equiv _ _ e hmap)).symm

private theorem length_cokernel_mul_right_unit {R : Type*} [CommRing R] {n : ℕ}
    (M V : Matrix (Fin n) (Fin n) R) (hV : IsUnit V.det) :
    Module.length R ((Fin n → R) ⧸ LinearMap.range (M * V).mulVecLin) =
      Module.length R ((Fin n → R) ⧸ LinearMap.range M.mulVecLin) := by
  obtain ⟨V_u, hV_u⟩ := (Matrix.isUnit_iff_isUnit_det V).2 hV
  have hrange : LinearMap.range (M * V).mulVecLin = LinearMap.range M.mulVecLin := by
    ext x; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    refine ⟨fun ⟨v, hv⟩ ↦ ⟨V.mulVec v, by rwa [Matrix.mulVec_mulVec]⟩, fun ⟨v, hv⟩ ↦
      ⟨(↑(V_u⁻¹) : Matrix (Fin n) (Fin n) R).mulVec v, ?_⟩⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← hV_u, Units.mul_inv, Matrix.mul_one, hv]
  exact LinearEquiv.length_eq (Submodule.quotEquivOfEq _ _ hrange)

private theorem det_eq_one_of_row_zero_block {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (h00 : A 0 0 = 1)
    (h0j : ∀ j : Fin n, A 0 j.succ = 0) (hblock : A.submatrix Fin.succ Fin.succ = 1) :
    A.det = 1 := by
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single_of_mem (0 : Fin (n + 1)) (Finset.mem_univ _)]
  · simp [h00, Fin.succAbove_zero, hblock]
  · intro j _ hj; obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hj; simp [h0j k]

private noncomputable def quotProdEquivProdQuot {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (S : Submodule R M) (T : Submodule R N) : ((M × N) ⧸ S.prod T) ≃ₗ[R] (M ⧸ S) × (N ⧸ T) := by
  let f : (M × N) →ₗ[R] (M ⧸ S) × (N ⧸ T) := S.mkQ.prodMap T.mkQ
  refine (Submodule.quotEquivOfEq _ _ (by ext ⟨a, b⟩; simp [f] : LinearMap.ker f = S.prod T).symm)
    |>.trans (LinearMap.quotKerEquivOfSurjective f fun ⟨x, y⟩ ↦ ?_)
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective S x
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective T y; exact ⟨(a, b), rfl⟩

/-- Over a discrete valuation ring `R`, the `R`-module length of the cokernel of an `n × n` matrix
`M` with `M.det ≠ 0` equals `IsDiscreteValuationRing.addVal R M.det`. -/
theorem length_cokernel_mulVecLin_eq_addVal_det {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (hM : M.det ≠ 0) :
    Module.length R ((Fin n → R) ⧸ LinearMap.range M.mulVecLin) =
      IsDiscreteValuationRing.addVal R M.det := by
  induction n with
  | zero => rw [Matrix.det_isEmpty, addVal_eq_zero_iff.2 isUnit_one]; exact Module.length_eq_zero
  | succ n ih =>
    obtain ⟨⟨i₀, j₀⟩, _, hmin⟩ := Finset.exists_min_image
      ((Finset.univ : Finset (Fin (n + 1))) ×ˢ (Finset.univ : Finset (Fin (n + 1))))
      (fun p ↦ addVal R (M p.1 p.2)) ⟨(0, 0), Finset.mem_product.2 ⟨Finset.mem_univ _,
        Finset.mem_univ _⟩⟩
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i₀
    let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 j₀
    let P : Matrix (Fin (n + 1)) (Fin (n + 1)) R := (1 : Matrix _ _ R).submatrix σ id
    let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) R := (1 : Matrix _ _ R).submatrix id τ
    have hP_unit : IsUnit P.det := by
      rw [Matrix.det_permute, Matrix.det_one, mul_one]
      exact (Units.map (Int.castRingHom R).toMonoidHom (Equiv.Perm.sign σ)).isUnit
    have hQ_unit : IsUnit Q.det := by
      rw [Matrix.det_permute', Matrix.det_one, mul_one]
      exact (Units.map (Int.castRingHom R).toMonoidHom (Equiv.Perm.sign τ)).isUnit
    let M₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) R := P * M * Q
    have hM₁_entry (i j : Fin (n + 1)) : M₁ i j = M (σ i) (τ j) := by
      simp only [M₁, P, Q, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
      rw [Finset.sum_eq_single_of_mem (τ j) (Finset.mem_univ _)]
      · rw [Finset.sum_eq_single_of_mem (σ i) (Finset.mem_univ _)]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
      · intro k _ hk; simp [hk]
    have hM₁_det : addVal R M₁.det = addVal R M.det := by
      simp only [M₁, Matrix.det_mul, addVal_mul, addVal_eq_zero_iff.2 hP_unit,
        addVal_eq_zero_iff.2 hQ_unit, zero_add, add_zero]
    have hM₁_det_ne : M₁.det ≠ 0 := fun h0 ↦ hM (addVal_eq_top_iff.1 <| by
      rw [← hM₁_det, h0, addVal_eq_top_iff])
    have hM₁_min (i j : Fin (n + 1)) : addVal R (M₁ 0 0) ≤ addVal R (M₁ i j) := by
      rw [hM₁_entry 0 0, hM₁_entry i j]; simp only [σ, τ, Equiv.swap_apply_left]
      exact hmin (σ i, τ j) (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
    have hM₁_00_ne : M₁ 0 0 ≠ 0 := fun h0 ↦ by
      have hM₁_zero : M₁ = 0 := by
        ext i j; have hle := hM₁_min i j
        rw [h0, addVal_eq_top_iff.2 rfl, top_le_iff] at hle; exact addVal_eq_top_iff.1 hle
      rw [hM₁_zero, Matrix.det_zero] at hM₁_det_ne; exact hM₁_det_ne rfl
    choose r hr using fun i : Fin n ↦ addVal_le_iff_dvd.1 (hM₁_min i.succ 0)
    choose c hc using fun j : Fin n ↦ addVal_le_iff_dvd.1 (hM₁_min 0 j.succ)
    let L : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun i j ↦
      Fin.cases (if j = 0 then 1 else 0)
        (fun i' ↦ Fin.cases (-(r i')) (fun j' ↦ (1 : Matrix (Fin n) (Fin n) R) i' j') j) i
    let W : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun i j ↦
      Fin.cases (Fin.cases 1 (fun j' ↦ -(c j')) j)
        (fun i' ↦ Fin.cases 0 (fun j' ↦ (1 : Matrix (Fin n) (Fin n) R) i' j') j) i
    have hL_det : L.det = 1 :=
      det_eq_one_of_row_zero_block L (by simp [L]) (fun _ ↦ by simp [L]) (by ext i j; simp [L])
    have hW_det : W.det = 1 := by
      rw [← Matrix.det_transpose]
      exact det_eq_one_of_row_zero_block W.transpose (by simp [W]) (fun _ ↦ by simp [W])
        (by ext i j; simp [W, Function.swap, Matrix.one_apply, eq_comm])
    let M₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) R := L * M₁ * W
    have hLM₁_0 (j : Fin (n + 1)) : (L * M₁) 0 j = M₁ 0 j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (0 : Fin (n + 1)) (Finset.mem_univ _)]
      · simp [L]
      · intro k _ hk; simp [L, hk]
    have hLM₁_i0 (i : Fin n) : (L * M₁) i.succ 0 = 0 := by
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      have htail : ∑ k : Fin n, L i.succ k.succ * M₁ k.succ 0 = M₁ i.succ 0 := by
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
        · simp [L]
        · intro k _ hk; simp [L, Matrix.one_apply, Ne.symm hk]
      rw [htail]; simp only [L, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, hr i]; ring
    have hM₂_00 : M₂ 0 0 = M₁ 0 0 := by
      change ((L * M₁) * W) 0 0 = M₁ 0 0
      rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (0 : Fin (n + 1)) (Finset.mem_univ _)]
      · simp [W, hLM₁_0]
      · intro k _ hk; obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.2 hk; simp [W]
    have hM₂_0j (j : Fin n) : M₂ 0 j.succ = 0 := by
      change ((L * M₁) * W) 0 j.succ = 0; rw [Matrix.mul_apply, Fin.sum_univ_succ]
      have htail : ∑ k : Fin n, (L * M₁) 0 k.succ * W k.succ j.succ = M₁ 0 j.succ := by
        rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
        · simp [W, hLM₁_0]
        · intro k _ hk; simp [W, Matrix.one_apply, hk]
      rw [htail, hLM₁_0 0]; simp only [W, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
        hc j]; ring
    have hM₂_i0 (i : Fin n) : M₂ i.succ 0 = 0 := by
      change ((L * M₁) * W) i.succ 0 = 0
      rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (0 : Fin (n + 1)) (Finset.mem_univ _)]
      · simp [W, hLM₁_i0]
      · intro k _ hk; obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.2 hk; simp [W]
    let M' : Matrix (Fin n) (Fin n) R := M₂.submatrix Fin.succ Fin.succ
    have hM₂_det : M₂.det = M₁ 0 0 * M'.det := by
      rw [Matrix.det_succ_row_zero, Finset.sum_eq_single_of_mem (0 : Fin (n +
        1)) (Finset.mem_univ _)]
      · simp [hM₂_00, Fin.succAbove_zero, M']
      · intro j _ hj; obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hj; simp [hM₂_0j k]
    have hM₂_addVal : addVal R M₂.det = addVal R M.det := by
      rw [← hM₁_det]; simp only [M₂, Matrix.det_mul, hL_det, hW_det, one_mul, mul_one]
    have hM'_det_ne : M'.det ≠ 0 := fun h0 ↦ hM (addVal_eq_top_iff.1 <| by
      rw [← hM₂_addVal, hM₂_det, h0, mul_zero, addVal_eq_top_iff])
    have hlen_eq : Module.length R ((Fin (n + 1) → R) ⧸ LinearMap.range M.mulVecLin) =
        Module.length R ((Fin (n + 1) → R) ⧸ LinearMap.range M₂.mulVecLin) :=
      ((length_cokernel_mul_left_unit P M hP_unit).symm.trans
        (length_cokernel_mul_right_unit (P * M) Q hQ_unit).symm).trans
        ((length_cokernel_mul_left_unit L M₁ (hL_det.symm ▸ isUnit_one)).symm.trans
          (length_cokernel_mul_right_unit (L * M₁) W (hW_det.symm ▸ isUnit_one)).symm)
    let e_split : (Fin (n + 1) → R) ≃ₗ[R] R × (Fin n → R) :=
      { toFun := fun v ↦ (v 0, fun i ↦ v i.succ), invFun := fun p ↦ Fin.cons p.1 p.2,
        left_inv := fun v ↦ by ext i; cases i using Fin.cases <;> simp,
        right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl }
    let S₁ : Submodule R R := Ideal.span ({M₁ 0 0} : Set R)
    have hmap_M₂ : (LinearMap.range M₂.mulVecLin).map (e_split : (Fin (n + 1) → R) →ₗ[R] _) =
        S₁.prod (LinearMap.range M'.mulVecLin) := by
      ext ⟨a, b⟩; simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_prod, S₁,
        Ideal.mem_span_singleton, e_split, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply]
      constructor
      · rintro ⟨_, ⟨v, rfl⟩, hpair⟩; obtain ⟨ha, hb⟩ := Prod.mk.inj hpair
        refine ⟨⟨v 0, ?_⟩, ⟨fun j ↦ v j.succ, ?_⟩⟩
        · rw [← ha, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hM₂_00,
            Finset.sum_eq_zero fun j _ ↦ by rw [hM₂_0j j, zero_mul], add_zero]
        · ext i; rw [← congrFun hb i]; symm
          rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hM₂_i0 i, zero_mul, zero_add]; rfl
      · rintro ⟨⟨x, rfl⟩, ⟨u, rfl⟩⟩
        refine ⟨M₂.mulVec (Fin.cons x u), ⟨Fin.cons x u, rfl⟩, Prod.ext ?_ ?_⟩
        · change M₂.mulVec (Fin.cons x u) 0 = M₁ 0 0 * x
          rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hM₂_00,
            Finset.sum_eq_zero fun j _ ↦ by rw [hM₂_0j j, zero_mul], add_zero]; rfl
        · ext i; change M₂.mulVec (Fin.cons x u) i.succ = M'.mulVec u i
          rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hM₂_i0 i, zero_mul, zero_add]; rfl
    rw [hlen_eq, LinearEquiv.length_eq ((Submodule.Quotient.equiv _ _ e_split hmap_M₂).trans
        (quotProdEquivProdQuot S₁ (LinearMap.range M'.mulVecLin))), Module.length_prod,
      length_quotient_span_singleton_eq_addVal hM₁_00_ne, ih M' hM'_det_ne, ← hM₂_addVal,
      hM₂_det, addVal_mul]

/-- Over a discrete valuation ring `R`, the `R`-module length of `R[X] / (P, Q)` for monic
polynomials `P, Q ∈ R[X]` with nonzero resultant equals the additive valuation of
`P.resultant Q`. -/
theorem length_quotient_span_pair_eq_addVal_resultant {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {P Q : Polynomial R} (hP : P.Monic) (hQ : Q.Monic)
    (hres : P.resultant Q ≠ 0) :
    Module.length R (Polynomial R ⧸ Ideal.span ({P, Q} : Set (Polynomial R))) =
      IsDiscreteValuationRing.addVal R (P.resultant Q) := by
  set m := P.natDegree; set n := Q.natDegree
  by_cases hm : m = 0
  · have hP1 : P = 1 := (Monic.natDegree_eq_zero hP).1 hm
    have htop : Ideal.span ({P, Q} : Set R[X]) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (mem_insert P _)) (hP1 ▸ isUnit_one)
    have hres1 : P.resultant Q = 1 := by
      have : P.resultant Q = (C (1 : R)).resultant Q 0 n := by simp [hP1, n]
      rw [this, resultant_C_left]; simp
    have : Subsingleton (R[X] ⧸ Ideal.span ({P, Q} : Set R[X])) :=
      Ideal.Quotient.subsingleton_iff.2 htop
    rw [hres1, addVal_eq_zero_iff.2 isUnit_one]; exact Module.length_eq_zero
  by_cases hn : n = 0
  · have hQ1 : Q = 1 := (Monic.natDegree_eq_zero hQ).1 hn
    have htop : Ideal.span ({P, Q} : Set R[X]) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) (hQ1 ▸ isUnit_one)
    have hres1 : P.resultant Q = 1 := by
      have : P.resultant Q = P.resultant (C (1 : R)) m 0 := by simp [hQ1, m]
      rw [this, resultant_C_right]; simp
    have : Subsingleton (R[X] ⧸ Ideal.span ({P, Q} : Set R[X])) :=
      Ideal.Quotient.subsingleton_iff.2 htop
    rw [hres1, addVal_eq_zero_iff.2 isUnit_one]; exact Module.length_eq_zero
  let I : Ideal R[X] := Ideal.span ({P, Q} : Set R[X])
  let φ : R[X]_(m + n) →ₗ[R] (R[X] ⧸ I) :=
    (Submodule.mkQ I).restrictScalars R ∘ₗ Submodule.subtype R[X]_(m + n)
  have hφ_surj : Surjective φ := fun q ↦ by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hdeg : (f %ₘ P).degree < ((m + n : ℕ) : WithBot ℕ) :=
      lt_of_lt_of_le (degree_modByMonic_lt f hP) (by
        rw [degree_eq_natDegree hP.ne_zero]; exact WithBot.coe_le_coe.2 (Nat.le_add_right m n))
    refine ⟨⟨f %ₘ P, mem_degreeLT.2 hdeg⟩, ?_⟩
    change Ideal.Quotient.mk I (f %ₘ P) = Ideal.Quotient.mk I f
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← neg_sub, Ideal.neg_mem_iff,
      show f - f %ₘ P = P * (f /ₘ P) by linear_combination -(modByMonic_add_div f P)]
    exact I.mul_mem_right _ (Ideal.subset_span (mem_insert P _))
  have hφ_ker : LinearMap.ker φ = LinearMap.range (P.sylvesterMap Q (le_refl m) (le_refl n)) := by
    ext ⟨h, hh⟩; simp only [LinearMap.mem_ker, φ, LinearMap.comp_apply, Submodule.subtype_apply,
      LinearMap.restrictScalars_apply, Submodule.mkQ_apply, LinearMap.mem_range]
    change Ideal.Quotient.mk I h = 0 ↔ _; rw [Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro hmem; obtain ⟨A, B, hAB⟩ := Ideal.mem_span_pair.1 hmem
      let B₀ := B %ₘ P; let K := B /ₘ P; let A₀ := A + K * Q
      have hB₀_deg : B₀.degree < (m : WithBot ℕ) := by
        rw [← degree_eq_natDegree hP.ne_zero]; exact degree_modByMonic_lt B hP
      have heq_h : P * A₀ + Q * B₀ = h := by
        have hdiv : B₀ + P * K = B := modByMonic_add_div B P
        calc P * A₀ + Q * B₀ = A * P + (B₀ + P * K) * Q := by dsimp [A₀]; ring
          _ = A * P + B * Q := by rw [hdiv]
          _ = h := hAB
      have hA₀_deg : A₀.degree < (n : WithBot ℕ) := by
        by_cases hA₀ : A₀ = 0
        · rw [hA₀, degree_zero]; exact WithBot.bot_lt_coe n
        · have hPA₀ : P * A₀ = h - Q * B₀ := by linear_combination heq_h
          have hQB₀_deg : (Q * B₀).degree < ((m + n : ℕ) : WithBot ℕ) := by
            rw [degree_mul, degree_eq_natDegree hQ.ne_zero]
            rcases eq_or_ne B₀ 0 with hB0 | hB0
            · rw [hB0, degree_zero, WithBot.add_bot]; exact WithBot.bot_lt_coe _
            · rw [degree_eq_natDegree hB0] at hB₀_deg ⊢; norm_cast at hB₀_deg ⊢; omega
          have hsub_deg := lt_of_le_of_lt (degree_sub_le h (Q * B₀))
            (max_lt (mem_degreeLT.1 hh) hQB₀_deg)
          rw [← hPA₀, degree_mul, degree_eq_natDegree hP.ne_zero,
            degree_eq_natDegree hA₀] at hsub_deg
          rw [degree_eq_natDegree hA₀]; norm_cast at hsub_deg ⊢; omega
      exact ⟨(⟨B₀, mem_degreeLT.2 hB₀_deg⟩, ⟨A₀, mem_degreeLT.2 hA₀_deg⟩), Subtype.ext heq_h⟩
    · rintro ⟨⟨⟨p, _⟩, ⟨q, _⟩⟩, hpq⟩
      have heq : P * q + Q * p = h := congrArg Subtype.val hpq; rw [← heq]
      exact I.add_mem (I.mul_mem_right q (Ideal.subset_span (mem_insert P _)))
        (I.mul_mem_right p (Ideal.subset_span (by simp)))
  have heq₁ := (Submodule.quotEquivOfEq _ _ hφ_ker.symm).trans
    (LinearMap.quotKerEquivOfSurjective φ hφ_surj)
  let b₁ := ((degreeLT.basis R m).prod (degreeLT.basis R n)).reindex finSumFinEquiv
  let b₂ := degreeLT.basis R (m + n)
  let M : Matrix (Fin (m + n)) (Fin (m + n)) R := P.sylvester Q m n
  have hmat := toMatrix_sylvesterMap' P Q (le_refl m) (le_refl n)
  have hmap_range : (LinearMap.range (P.sylvesterMap Q (le_refl m) (le_refl n))).map
      (b₂.equivFun : R[X]_(m + n) →ₗ[R] (Fin (m + n) → R)) = LinearMap.range M.mulVecLin := by
    ext v; simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_toLinearMap,
      Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; refine ⟨b₁.equivFun x, ?_⟩
      have h1 := LinearMap.toMatrix_mulVec_repr b₁ b₂ (P.sylvesterMap Q (le_refl m) (le_refl n)) x
      rw [hmat] at h1; simpa [Module.Basis.equivFun_apply] using h1
    · rintro ⟨u, rfl⟩
      refine ⟨P.sylvesterMap Q (le_refl m) (le_refl n) (b₁.equivFun.symm u), ⟨_, rfl⟩, ?_⟩
      have h1 := LinearMap.toMatrix_mulVec_repr b₁ b₂ (P.sylvesterMap Q (le_refl m) (le_refl n))
        (b₁.equivFun.symm u)
      rw [hmat, show (⇑(b₁.repr (b₁.equivFun.symm u)) : Fin (m + n) → R) = u from
        _root_.funext fun i ↦ congrFun (b₁.equivFun.apply_symm_apply u) i] at h1
      exact h1.symm
  rw [← LinearEquiv.length_eq heq₁,
    LinearEquiv.length_eq (Submodule.Quotient.equiv _ _ b₂.equivFun hmap_range)]
  exact length_cokernel_mulVecLin_eq_addVal_det M hres

end DVRLength

end PaperLib.AlgebraicGeometry
