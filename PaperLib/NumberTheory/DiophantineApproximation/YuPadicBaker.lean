/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicExtrap
public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicMultiplicity

import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Coordinate-Ring Bridge and Baker–Yu Multiplicity Obstruction

This module connects the extrapolated vanishing of `auxPsi` from `YuPadicExtrap` to the algebraic
multiplicity estimate `yu_multiplicity_estimate` from `YuPadicMultiplicity`:

1. Coordinate-ring auxiliary polynomial `auxCoordPoly`, membership in `yuDegOneSubmodule`, and
   nonvanishing `auxCoordPoly_ne_zero`.
2. Exact iterated-derivation and origin-evaluation identity
   `yuEvalOrigin_coordTranslate_iterDeriv_auxCoordPoly`.
3. Full-rank determinant witness `exists_det_ne_zero_of_ker_eq_span`.
4. The complete Baker–Yu multiplicity obstruction theorem `yu_baker_multiplicity_obstruction`.
-/

public section

open IsDedekindDomain BigOperators
open scoped NumberField

namespace NumberField.YuPadic

section AlgebraicBridge

variable {K : Type*} [Field K]

private theorem algebraMap_addMonoidAlgebra_eq_single {n : ℕ} {Λ₀ : Submodule ℤ (Fin n → ℤ)}
    (c : K) :
    algebraMap K (AddMonoidAlgebra K Λ₀) c = AddMonoidAlgebra.single (0 : Λ₀) c := by
  rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single,
    smul_eq_mul, mul_one]

private theorem polyMap_mul_coordExp_eq_sum {n : ℕ} {Λ₀ : Submodule ℤ (Fin n → ℤ)}
    (P : Polynomial K) (x : Λ₀) :
    P.map (algebraMap K (AddMonoidAlgebra K Λ₀)) * coordExp x =
      ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j • coordMon j x := by
  have hP : P = ∑ j ∈ Finset.range (P.natDegree + 1), Polynomial.monomial j (P.coeff j) :=
    P.as_sum_range
  conv_lhs => rw [hP]
  rw [Polynomial.map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmon : Polynomial.monomial j (algebraMap K (AddMonoidAlgebra K Λ₀) (P.coeff j)) =
      P.coeff j • (coordX : YuCoordRing K Λ₀) ^ j := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Algebra.smul_def]; rfl
  rw [Polynomial.map_monomial, hmon, smul_mul_assoc, coordX_pow_mul_coordExp]

private theorem powDeriv_coordDerivX_polyMap_mul_coordExp {n : ℕ} {Λ₀ : Submodule ℤ (Fin n → ℤ)}
    (P : Polynomial K) (x : Λ₀) (m : ℕ) :
    powDeriv (coordDerivX : Derivation K (YuCoordRing K Λ₀) (YuCoordRing K Λ₀)) m
        (P.map (algebraMap K (AddMonoidAlgebra K Λ₀)) * coordExp x) =
      ((Polynomial.derivative^[m] P).map (algebraMap K (AddMonoidAlgebra K Λ₀))) * coordExp x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [powDeriv_succ, ih, Function.iterate_succ_apply', Derivation.leibniz,
      coordDerivX_coordExp, smul_zero, zero_add, smul_eq_mul, mul_comm (coordExp x)]
    change Polynomial.derivative
        ((Polynomial.derivative^[m] P).map (algebraMap K (AddMonoidAlgebra K Λ₀))) * coordExp x = _
    rw [Polynomial.derivative_map]

private theorem powDeriv_coordDerivWeight_polyMap_mul_coordExp {n : ℕ}
    {Λ₀ : Submodule ℤ (Fin n → ℤ)} (w : Λ₀ →+ K) (P : Polynomial K) (x : Λ₀) (r : ℕ) :
    powDeriv (coordDerivWeight w) r (P.map (algebraMap K (AddMonoidAlgebra K Λ₀)) * coordExp x) =
      (w x) ^ r • (P.map (algebraMap K (AddMonoidAlgebra K Λ₀)) * coordExp x) := by
  have h1 : coordDerivWeight w (P.map (algebraMap K (AddMonoidAlgebra K Λ₀)) * coordExp x) =
      w x • (P.map (algebraMap K (AddMonoidAlgebra K Λ₀)) * coordExp x) := by
    rw [polyMap_mul_coordExp_eq_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Derivation.map_smul, coordDerivWeight_coordMon, smul_comm]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [powDeriv_succ, ih, Derivation.map_smul, h1, smul_smul, pow_succ]

private theorem iterDeriv_yuDerivs_polyMap_mul_coordExp {n m : ℕ}
    {Λ₀ : Submodule ℤ (Fin n → ℤ)} (w : Fin m → (Λ₀ →+ K))
    (γ : Fin (m + 1) → ℕ) (P : Polynomial K) (x : Λ₀) :
    iterDeriv (yuDerivs w) γ (P.map (algebraMap K (AddMonoidAlgebra K Λ₀)) * coordExp x) =
      (∏ a : Fin m, (w a x) ^ (γ a.succ)) •
        (((Polynomial.derivative^[γ 0] P).map (algebraMap K (AddMonoidAlgebra K Λ₀))) *
          coordExp x) := by
  induction m with
  | zero =>
    rw [iterDeriv_succ]
    have hα0 : (fun i : Fin 0 ↦ γ i.castSucc) = 0 := by ext i; exact i.elim0
    rw [hα0, iterDeriv_zero]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_smul]
    exact powDeriv_coordDerivX_polyMap_mul_coordExp P x (γ 0)
  | succ m ih =>
    rw [iterDeriv_succ]
    have hlast : yuDerivs w (Fin.last (m + 1)) = coordDerivWeight (w (Fin.last m)) := rfl
    have hcast : (fun i : Fin (m + 1) ↦ yuDerivs w i.castSucc) =
        yuDerivs (fun a : Fin m ↦ w a.castSucc) := by
      ext i
      refine Fin.cases rfl (fun j ↦ rfl) i
    rw [hlast, powDeriv_coordDerivWeight_polyMap_mul_coordExp, map_smul, hcast,
      ih (fun a ↦ w a.castSucc) (fun i ↦ γ i.castSucc), smul_smul, Fin.prod_univ_castSucc,
      mul_comm]
    rfl

private theorem yuEvalOrigin_coordTranslate_polyMap_mul_coordExp {n : ℕ}
    {Λ₀ : Submodule ℤ (Fin n → ℤ)} (χ : Multiplicative Λ₀ →* Kˣ) (s : ℤ)
    (R : Polynomial K) (x : Λ₀) :
    yuEvalOrigin (coordTranslate χ s
        (R.map (algebraMap K (AddMonoidAlgebra K Λ₀)) * coordExp x)) =
      R.eval (s : K) * ((χ (Multiplicative.ofAdd x) ^ s : Kˣ) : K) := by
  rw [map_mul, map_mul, coordTranslate_coordExp, map_smul, yuEvalOrigin_coordExp, smul_eq_mul,
    mul_one]
  congr 1
  have hpoly : R.map (algebraMap K (AddMonoidAlgebra K Λ₀)) = Polynomial.aeval coordX R := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    conv_lhs => rw [Polynomial.as_sum_range R]
    rw [Polynomial.map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
    rfl
  rw [hpoly]
  let φ : YuCoordRing K Λ₀ →ₐ[K] K := yuEvalOrigin.comp (coordTranslate χ s).toAlgHom
  change φ (Polynomial.aeval coordX R) = R.eval (s : K)
  rw [← Polynomial.aeval_algHom_apply]
  have hφX : φ coordX = (s : K) := by
    simp [φ, coordTranslate_coordX, yuEvalOrigin_coordX]
  rw [hφX, Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id]

end AlgebraicBridge

section CharZeroBridge

variable {K : Type*} [Field K] [CharZero K]

/-- Auxiliary coordinate-ring element `F ∈ YuCoordRing K Λ₀` built from Siegel coefficients
`pCoeff` and Feldman polynomials `feldmanPoly kF ℓ`. -/
noncomputable def auxCoordPoly {n L₀ : ℕ} {Λ₀ : Submodule ℤ (Fin n → ℤ)}
    (kF : ℕ) (ΩFin : Finset (Fin n → ℤ)) (hΩ : ∀ x ∈ ΩFin, x ∈ Λ₀)
    (pCoeff : Fin L₀ × ΩFin → ℤ) : YuCoordRing K Λ₀ :=
  ∑ idx : Fin L₀ × ΩFin,
    (pCoeff idx : K) •
      ((((feldmanPoly kF idx.1.val).map (algebraMap ℚ K)).map
          (algebraMap K (AddMonoidAlgebra K Λ₀))) *
        coordExp (⟨idx.2.val, hΩ idx.2.val idx.2.property⟩ : Λ₀))

/-- `auxCoordPoly` belongs to the degree-one subspace `yuDegOneSubmodule K Λ₀ L₀ Ω`. -/
theorem auxCoordPoly_mem_degOne {n L₀ : ℕ} {Λ₀ : Submodule ℤ (Fin n → ℤ)}
    (kF : ℕ) (Ω : Set (Fin n → ℤ)) (ΩFin : Finset (Fin n → ℤ))
    (hΩ : ∀ x ∈ ΩFin, x ∈ Λ₀) (hΩ_sub : ∀ x ∈ ΩFin, x ∈ Ω)
    (pCoeff : Fin L₀ × ΩFin → ℤ) :
    auxCoordPoly (K := K) kF ΩFin hΩ pCoeff ∈ yuDegOneSubmodule K Λ₀ L₀ Ω := by
  rw [auxCoordPoly]
  refine Submodule.sum_mem _ fun idx _ ↦ Submodule.smul_mem _ _ ?_
  rw [polyMap_mul_coordExp_eq_sum]
  refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
  have hdeg : ((feldmanPoly kF idx.1.val).map (algebraMap ℚ K)).natDegree = idx.1.val := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ K).injective, natDegree_feldmanPoly]
  have hj_lt : j < L₀ := by
    have := Finset.mem_range.mp hj
    have := idx.1.isLt
    omega
  exact Submodule.subset_span ⟨j, hj_lt, ⟨idx.2.val, hΩ idx.2.val idx.2.property⟩, hΩ_sub
      idx.2.val idx.2.property, rfl⟩

/-- Nonzero integer coefficients produce a nonzero element `auxCoordPoly ≠ 0`. -/
theorem auxCoordPoly_ne_zero {n L₀ : ℕ} {Λ₀ : Submodule ℤ (Fin n → ℤ)}
    (kF : ℕ) (ΩFin : Finset (Fin n → ℤ)) (hΩ : ∀ x ∈ ΩFin, x ∈ Λ₀)
    {pCoeff : Fin L₀ × ΩFin → ℤ} (hp_ne : pCoeff ≠ 0) :
    auxCoordPoly (K := K) kF ΩFin hΩ pCoeff ≠ 0 := by
  classical
  have hex : ∃ idx : Fin L₀ × ΩFin, pCoeff idx ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hp_ne (funext hall)
  obtain ⟨⟨ℓ₀, x₀⟩, hℓ₀⟩ := hex
  let S : Finset (Fin L₀) := Finset.univ.filter fun ℓ ↦ pCoeff (ℓ, x₀) ≠ 0
  have hS_ne : S.Nonempty := ⟨ℓ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓ₀⟩⟩
  obtain ⟨ℓ_max, hℓm_mem, hℓm_max⟩ := Finset.exists_max_image S (fun ℓ : Fin L₀ ↦ ℓ.val) hS_ne
  have hcoeff_ne :
      ((auxCoordPoly (K := K) kF ΩFin hΩ pCoeff).coeff ℓ_max.val).coeff
          ⟨x₀.val, hΩ x₀.val x₀.property⟩ ≠ 0 := by
    have hterm_coeff : ∀ idx : Fin L₀ × ΩFin,
        ((((pCoeff idx : K) •
          ((((feldmanPoly kF idx.1.val).map (algebraMap ℚ K)).map
            (algebraMap K (AddMonoidAlgebra K Λ₀))) *
          coordExp (⟨idx.2.val, hΩ idx.2.val idx.2.property⟩ : Λ₀))).coeff ℓ_max.val).coeff
            ⟨x₀.val, hΩ x₀.val x₀.property⟩) =
        if idx = (ℓ_max, x₀) then
          (pCoeff (ℓ_max, x₀) : K) * algebraMap ℚ K (feldmanPoly kF ℓ_max.val).leadingCoeff
        else 0 := by
      intro idx
      have hce : (coordExp (⟨idx.2.val, hΩ idx.2.val idx.2.property⟩ : Λ₀) : YuCoordRing K Λ₀) =
          Polynomial.C (AddMonoidAlgebra.single ⟨idx.2.val, hΩ idx.2.val idx.2.property⟩ 1) := rfl
      rw [AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul, smul_apply,
        smul_eq_mul, hce, Polynomial.coeff_mul_C, Polynomial.coeff_map,
        algebraMap_addMonoidAlgebra_eq_single, AddMonoidAlgebra.single_mul_single, zero_add,
        mul_one, AddMonoidAlgebra.coeff_single, Polynomial.coeff_map, Finsupp.single_apply]
      by_cases hx : idx.2 = x₀
      · have hx_sub : (⟨idx.2.val, hΩ idx.2.val idx.2.property⟩ : Λ₀) =
          ⟨x₀.val, hΩ x₀.val x₀.property⟩ :=
          Subtype.ext (congrArg (fun z : ΩFin ↦ z.val) hx)
        simp only [hx_sub, ↓reduceIte]
        by_cases hℓ : idx.1 = ℓ_max
        · have hidx : idx = (ℓ_max, x₀) := Prod.ext hℓ hx
          simp only [hidx, ↓reduceIte]
          rw [Polynomial.leadingCoeff, natDegree_feldmanPoly]
        · have hidx : idx ≠ (ℓ_max, x₀) := fun h ↦ hℓ (congrArg Prod.fst h)
          simp only [hidx, ↓reduceIte]
          by_cases hp0 : pCoeff idx = 0
          · simp [hp0]
          · have hmem : idx.1 ∈ S :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [show (idx.1, x₀) = idx from
                Prod.ext rfl hx.symm]⟩
            have hle := hℓm_max idx.1 hmem
            have hlt : idx.1.val < ℓ_max.val := lt_of_le_of_ne hle (fun heq ↦ hℓ (Fin.ext heq))
            have hdeg : (feldmanPoly kF idx.1.val).natDegree < ℓ_max.val := by
              rwa [natDegree_feldmanPoly]
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, map_zero, mul_zero]
      · have hx_sub : (⟨idx.2.val, hΩ idx.2.val idx.2.property⟩ : Λ₀) ≠ ⟨x₀.val, hΩ x₀.val
          x₀.property⟩ :=
          fun h ↦ hx (Subtype.ext (congrArg (fun z : Λ₀ ↦ z.val) h))
        have hidx : idx ≠ (ℓ_max, x₀) := fun h ↦ hx (congrArg Prod.snd h)
        simp only [hx_sub.symm, hidx, ↓reduceIte, mul_zero]
    rw [auxCoordPoly, Polynomial.finsetSum_coeff, AddMonoidAlgebra.coeff_sum, sum_apply]
    simp_rw [hterm_coeff]
    rw [Finset.sum_ite_eq' Finset.univ (ℓ_max, x₀)]
    simp only [Finset.mem_univ, ↓reduceIte]
    have hp_m : pCoeff (ℓ_max, x₀) ≠ 0 := (Finset.mem_filter.mp hℓm_mem).2
    have hlead : (feldmanPoly kF ℓ_max.val).leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (feldmanPoly_ne_zero kF ℓ_max.val)
    exact mul_ne_zero (Int.cast_ne_zero.mpr hp_m)
      (fun h0 ↦ hlead ((algebraMap ℚ K).injective (by simpa using h0)))
  intro h0
  apply hcoeff_ne
  rw [h0, Polynomial.coeff_zero, AddMonoidAlgebra.coeff_zero, zero_apply]

/-- Exact evaluation identity linking `auxCoordPoly` derivations at translate `s` to `auxPsi`. -/
theorem yuEvalOrigin_coordTranslate_iterDeriv_auxCoordPoly {n m L₀ kF q : ℕ}
    (hkF : 1 ≤ kF) {α : Fin n → K}
    {Λ₀ : Submodule ℤ (Fin n → ℤ)}
    (w : Fin m → (Fin n → ℤ) → ℤ)
    (w_hom : Fin m → (Λ₀ →+ K))
    (hw_eq : ∀ (a : Fin m) (x : Λ₀), w_hom a x = (w a x.val : K))
    (χ : Multiplicative Λ₀ →* Kˣ)
    (hχ_eq : ∀ x : Λ₀, ((χ (Multiplicative.ofAdd x) : Kˣ) : K) =
      ∏ j : Fin n, α j ^ ((q : ℤ) * x.val j))
    (ΩFin : Finset (Fin n → ℤ)) (hΩ : ∀ x ∈ ΩFin, x ∈ Λ₀)
    (pCoeff : Fin L₀ × ΩFin → ℤ) (s : ℕ) (γ : Fin (m + 1) → ℕ) :
    yuEvalOrigin (coordTranslate χ (s : ℤ)
        (iterDeriv (yuDerivs w_hom) γ (auxCoordPoly (K := K) kF ΩFin hΩ pCoeff))) =
      ((γ 0).factorial : K) / ((Nat.lcmUpto kF : K) ^ (γ 0)) *
        ∑ κ ∈ Fintype.piFinset (fun a : Fin m ↦ Finset.Icc 0 (γ a.succ)),
          (∏ a : Fin m, (binomMulPowCoeff 0 (γ a.succ) (κ a) : K)) *
            auxPsi kF q α w ΩFin pCoeff s (γ 0) κ := by
  set dF : ℕ := Nat.lcmUpto kF
  have hdF_ne : (dF : K) ^ (γ 0) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.lcmUpto_pos kF).ne')
  have hχ_pow : ∀ x : Λ₀,
      ((χ (Multiplicative.ofAdd x) ^ (s : ℤ) : Kˣ) : K) =
        ∏ j : Fin n, α j ^ ((q * s : ℤ) * x.val j) := fun x ↦ by
    rw [Units.val_zpow_eq_zpow_val, hχ_eq x, ← Finset.prod_zpow]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← zpow_mul]; congr 1; ring
  have heval_deriv : ∀ ℓ : ℕ,
      (Polynomial.derivative^[γ 0] ((feldmanPoly kF ℓ).map (algebraMap ℚ K))).eval (s : K) =
        ((γ 0).factorial : K) / ((dF : K) ^ (γ 0)) * (feldmanShiftInt kF ℓ (s : ℤ) (γ 0) : K) := by
    intro ℓ
    have hfac : Polynomial.derivative^[γ 0] ((feldmanPoly kF ℓ).map (algebraMap ℚ K)) =
        (γ 0).factorial • Polynomial.hasseDeriv (γ 0) ((feldmanPoly kF ℓ).map (algebraMap ℚ K)) :=
      (congrFun (Polynomial.factorial_smul_hasseDeriv (R := K) (γ 0)) _).symm
    rw [hfac, Polynomial.eval_smul, nsmul_eq_mul, ← Polynomial.taylor_coeff]
    have hq0 := cast_feldmanShiftInt hkF ℓ (s : ℤ) (γ 0)
    rw [Int.cast_natCast] at hq0
    have hq := congrArg (algebraMap ℚ K) hq0
    simp only [map_intCast, map_mul, map_pow, map_natCast] at hq
    have hmap : algebraMap ℚ K ((Polynomial.taylor (s : ℚ) (feldmanPoly kF ℓ)).coeff (γ 0)) =
        (Polynomial.taylor (s : K) ((feldmanPoly kF ℓ).map (algebraMap ℚ K))).coeff (γ 0) := by
      rw [← Polynomial.coeff_map, Polynomial.map_taylor, map_natCast]
    rw [hmap] at hq
    field_simp [hdF_ne]
    rw [hq]; ring
  rw [auxCoordPoly, map_sum, map_sum, map_sum]
  have hterm : ∀ idx : Fin L₀ × ΩFin,
      yuEvalOrigin (coordTranslate χ (s : ℤ) (iterDeriv (yuDerivs w_hom) γ
        ((pCoeff idx : K) •
          ((((feldmanPoly kF idx.1.val).map (algebraMap ℚ K)).map
              (algebraMap K (AddMonoidAlgebra K Λ₀))) *
            coordExp (⟨idx.2.val, hΩ idx.2.val idx.2.property⟩ : Λ₀))))) =
      ((γ 0).factorial : K) / ((dF : K) ^ (γ 0)) *
        ∑ κ ∈ Fintype.piFinset (fun a : Fin m ↦ Finset.Icc 0 (γ a.succ)),
          (∏ a : Fin m, (binomMulPowCoeff 0 (γ a.succ) (κ a) : K)) *
            ((pCoeff idx : K) * (feldmanShiftInt kF idx.1.val (s : ℤ) (γ 0) : K) *
              (∏ a : Fin m, (intChoose (w a idx.2.val) (κ a) : K)) *
              ∏ j : Fin n, α j ^ ((q * s : ℤ) * idx.2.val j)) := fun idx ↦ by
    rw [map_smul, map_smul, map_smul, iterDeriv_yuDerivs_polyMap_mul_coordExp, map_smul, map_smul,
      yuEvalOrigin_coordTranslate_polyMap_mul_coordExp, smul_eq_mul, smul_eq_mul,
      Int.cast_natCast, heval_deriv idx.1.val, hχ_pow ⟨idx.2.val, hΩ idx.2.val idx.2.property⟩]
    have hpow_expand :
        ∏ a : Fin m, (w_hom a ⟨idx.2.val, hΩ idx.2.val idx.2.property⟩) ^ (γ a.succ) =
          ∑ κ ∈ Fintype.piFinset (fun a : Fin m ↦ Finset.Icc 0 (γ a.succ)),
            (∏ a : Fin m, (binomMulPowCoeff 0 (γ a.succ) (κ a) : K)) *
              (∏ a : Fin m, (intChoose (w a idx.2.val) (κ a) : K)) := by
      have hfac : ∀ a : Fin m,
          (w_hom a ⟨idx.2.val, hΩ idx.2.val idx.2.property⟩) ^ (γ a.succ) =
            ∑ k ∈ Finset.Icc 0 (γ a.succ),
              (binomMulPowCoeff 0 (γ a.succ) k : K) * (intChoose (w a idx.2.val) k : K) :=
                  fun a ↦ by
        rw [hw_eq a ⟨idx.2.val, hΩ idx.2.val idx.2.property⟩]
        have hz := congrArg (Int.cast (R := K)) (pow_mul_intChoose (w a idx.2.val) 0 (γ a.succ))
        simp only [intChoose_zero, mul_one, zero_add, Int.cast_pow, Int.cast_sum, Int.cast_mul,
          Int.cast_natCast] at hz
        exact hz
      simp_rw [hfac]
      rw [Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun κ _ ↦ Finset.prod_mul_distrib
    rw [hpow_expand, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ _ ↦ by ring
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [auxPsi_eq, Finset.mul_sum]

/-- Full-rank determinant witness: if `m` integer linear forms on a rank-`(m+1)` lattice `Λ₀`
have common kernel contained in the `ℚ`-line of `c`, then there exist `x : Fin m → Λ₀` with
`det (w_i (x_j)) ≠ 0` in `K`. -/
theorem exists_det_ne_zero_of_ker_eq_span {n m : ℕ} {Λ₀ : Submodule ℤ (Fin n → ℤ)}
    (hm : m + 1 = Module.finrank ℤ Λ₀) (c : Λ₀)
    (w_int : Fin m → (Λ₀ →+ ℤ))
    (hw_ker : ∀ x : Λ₀, (∀ a : Fin m, w_int a x = 0) → ∃ u t : ℤ, u ≠ 0 ∧ u • x = t • c) :
    ∃ x : Fin m → Λ₀, Matrix.det (fun i j : Fin m ↦ (w_int i (x j) : K)) ≠ 0 := by
  classical
  let e : Module.Basis (Fin (m + 1)) ℤ Λ₀ := Module.finBasisOfFinrankEq ℤ Λ₀ hm.symm
  let φ : (Fin (m + 1) → ℚ) →ₗ[ℚ] (Fin m → ℚ) :=
    { toFun := fun v a ↦ ∑ k : Fin (m + 1), v k * (w_int a (e k) : ℚ)
      map_add' := fun v₁ v₂ ↦ by
        ext a; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        ext a; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  let c_vec : Fin (m + 1) → ℚ := fun k ↦ (e.repr c k : ℚ)
  have hker_le : LinearMap.ker φ ≤ Submodule.span ℚ {c_vec} := by
    intro v hv
    rw [LinearMap.mem_ker] at hv
    let D : ℕ := ∏ k : Fin (m + 1), (v k).den
    have hD_pos : 0 < D := Finset.prod_pos fun k _ ↦ (v k).pos
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    let z : Fin (m + 1) → ℤ := fun k ↦
      (v k).num * (((∏ l ∈ Finset.univ.erase k, (v l).den : ℕ) : ℤ))
    have hDz : ∀ k : Fin (m + 1), (D : ℚ) * v k = (z k : ℚ) := fun k ↦ by
      have hDsplit : D = (v k).den * ∏ l ∈ Finset.univ.erase k, (v l).den :=
        (Finset.mul_prod_erase Finset.univ (fun l ↦ (v l).den) (Finset.mem_univ k)).symm
      rw [hDsplit, Nat.cast_mul, mul_assoc,
        mul_comm ((∏ l ∈ Finset.univ.erase k, (v l).den : ℕ) : ℚ), ← mul_assoc,
        mul_comm ((v k).den : ℚ), Rat.mul_den_eq_num]
      simp [z]
    let x : Λ₀ := ∑ k : Fin (m + 1), z k • e k
    have hwx : ∀ a : Fin m, w_int a x = 0 := fun a ↦ by
      have hq : (w_int a x : ℚ) = 0 := by
        have hsum : w_int a x = ∑ k : Fin (m + 1), z k * w_int a (e k) := by
          simp [x, map_sum, map_zsmul]
        rw [hsum, Int.cast_sum]
        calc ∑ k : Fin (m + 1), ((z k * w_int a (e k) : ℤ) : ℚ)
            = ∑ k : Fin (m + 1), (D : ℚ) * (v k * (w_int a (e k) : ℚ)) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Int.cast_mul, ← hDz k, mul_assoc]
          _ = (D : ℚ) * (φ v a) := by rw [← Finset.mul_sum]; rfl
          _ = 0 := by rw [hv, Pi.zero_apply, mul_zero]
      exact Int.cast_eq_zero.mp hq
    obtain ⟨u, t, hu0, huc⟩ := hw_ker x hwx
    rw [Submodule.mem_span_singleton]
    refine ⟨(t : ℚ) / ((u : ℚ) * (D : ℚ)), ?_⟩
    have huD : (u : ℚ) * (D : ℚ) ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hu0) hD_ne
    ext k
    have hk := congrArg (fun y : Λ₀ ↦ e.repr y k) huc
    simp only [map_zsmul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hk
    have hxk : e.repr x k = z k := by
      simp [x, map_sum, e.repr_self, Finsupp.single_apply]
    rw [hxk] at hk
    have hkq : (u : ℚ) * ((D : ℚ) * v k) = (t : ℚ) * c_vec k := by
      rw [hDz k]
      dsimp only [c_vec]
      exact_mod_cast hk
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [huD]
    linarith
  have hker_rk : Module.finrank ℚ (LinearMap.ker φ) ≤ 1 := by
    calc Module.finrank ℚ (LinearMap.ker φ)
        ≤ Module.finrank ℚ (Submodule.span ℚ {c_vec}) := Submodule.finrank_mono hker_le
      _ ≤ ({c_vec} : Set (Fin (m + 1) → ℚ)).toFinset.card := finrank_span_le_card {c_vec}
      _ = 1 := by simp
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [Module.finrank_fin_fun] at hrn
  have hrange_eq : Module.finrank ℚ (LinearMap.range φ) = m := by
    have hle : Module.finrank ℚ (LinearMap.range φ) ≤ m := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range φ)
    omega
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq (by rw [hrange_eq, Module.finrank_fin_fun])
  have hex_pre : ∀ j : Fin m, ∃ v : Fin (m + 1) → ℚ, φ v = Pi.single j 1 :=
    fun j ↦ hsurj (Pi.single j 1)
  choose v hv using hex_pre
  let D : Fin m → ℕ := fun j ↦ ∏ k : Fin (m + 1), (v j k).den
  have hD_pos : ∀ j : Fin m, 0 < D j := fun j ↦ Finset.prod_pos fun k _ ↦ (v j k).pos
  let z : Fin m → Fin (m + 1) → ℤ := fun j k ↦
    (v j k).num * (((∏ l ∈ Finset.univ.erase k, (v j l).den : ℕ) : ℤ))
  have hDz : ∀ j k, (D j : ℚ) * v j k = (z j k : ℚ) := fun j k ↦ by
    have hDsplit : D j = (v j k).den * ∏ l ∈ Finset.univ.erase k, (v j l).den :=
      (Finset.mul_prod_erase Finset.univ (fun l ↦ (v j l).den) (Finset.mem_univ k)).symm
    rw [hDsplit, Nat.cast_mul, mul_assoc,
      mul_comm ((∏ l ∈ Finset.univ.erase k, (v j l).den : ℕ) : ℚ), ← mul_assoc,
      mul_comm ((v j k).den : ℚ), Rat.mul_den_eq_num]
    simp [z]
  let x : Fin m → Λ₀ := fun j ↦ ∑ k : Fin (m + 1), z j k • e k
  refine ⟨x, ?_⟩
  have hmat : (fun i j : Fin m ↦ (w_int i (x j) : K)) = Matrix.diagonal (fun j ↦ (D j : K)) := by
    ext i j
    have hq : (w_int i (x j) : ℚ) = if i = j then (D j : ℚ) else 0 := by
      have hsum : w_int i (x j) = ∑ k : Fin (m + 1), z j k * w_int i (e k) := by
        simp [x, map_sum, map_zsmul]
      rw [hsum, Int.cast_sum]
      calc ∑ k : Fin (m + 1), ((z j k * w_int i (e k) : ℤ) : ℚ)
          = ∑ k : Fin (m + 1), (D j : ℚ) * (v j k * (w_int i (e k) : ℚ)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Int.cast_mul, ← hDz j k, mul_assoc]
        _ = (D j : ℚ) * (φ (v j) i) := by rw [← Finset.mul_sum]; rfl
        _ = (D j : ℚ) * (Pi.single j (1 : ℚ) : Fin m → ℚ) i := by rw [hv j]
        _ = if i = j then (D j : ℚ) else 0 := by
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij]
    have hK := congrArg (algebraMap ℚ K) hq
    simp only [map_intCast] at hK
    rw [hK, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hmat, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (hD_pos j).ne'

end CharZeroBridge

section MultiplicityObstruction

variable {K : Type*} [Field K] [NumberField K]

/-- Complete Baker–Yu multiplicity obstruction: given a `p`-saturated sublattice `Λ₀` of rank
`m + 1` containing `b` and parameters satisfying the Siegel count and `K_steps` Schwarz
extrapolation inequalities, one of the four multiplicity-estimate obstructions must hold. -/
theorem yu_baker_multiplicity_obstruction
    {n m L₀ kF K_steps S' T' B : ℕ}
    (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)})
    {Λ₀ : Submodule ℤ (Fin n → ℤ)} (hm : m + 1 = Module.finrank ℤ Λ₀)
    {α : Fin n → K} (hα : ∀ j, α j ≠ 0)
    {h : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ) (hh : ∀ j, δ ≤ h j)
    (hH : ∀ j, NumberField.absLogHeight₁ (α j) ≤ h j)
    (hΛ₀ : Λ₀ ≤ yuArithLattice v α hα)
    (hpsat : ∀ x : Fin n → ℤ, (p : ℤ) • x ∈ Λ₀ → x ∈ Λ₀)
    {b : Fin n → ℤ} (hbΛ₀ : b ∈ Λ₀) (hb0 : b ≠ 0)
    (hΞ : (∏ j, α j ^ b j) - 1 ≠ 0)
    (hlt : (v.asIdeal.ramificationIdx ℤ : ℤ) <
      ((p : ℤ) - 1) * localOrder v ((∏ j, α j ^ b j) - 1))
    (hB : ∀ j, (b j).natAbs ≤ B) (hB3 : 3 ≤ B)
    (hL₀ : 2 ≤ L₀) (hkF : 1 ≤ kF)
    {U ε_cov A : ℝ} (hε0 : 0 ≤ ε_cov) (hε1 : ε_cov < 1) (hA : 0 < A) (hU : 0 ≤ U)
    (hcov : (Module.finrank ℤ Λ₀ : ℝ) ^ 2 *
      ((2 : ℝ) ^ Module.finrank ℤ Λ₀ / unitBallVol (Module.finrank ℤ Λ₀)) *
      latCovolume h Λ₀ / δ ^ (Module.finrank ℤ Λ₀ - 1) ≤ ε_cov * U)
    (hopt : ∀ K' : Submodule ℤ (Fin n → ℤ), K' ≤ Λ₀ → b ∈ K' →
      A ^ (Module.finrank ℤ Λ₀ - Module.finrank ℤ K') * latCovolume h Λ₀ ≤ latCovolume h K')
    (S T M : ℕ → ℕ) (hS₀ : 1 ≤ S 0) (hT₀ : 1 ≤ T 0)
    (hstep : ∀ k < K_steps, T (k + 1) + M k ≤ T k)
    (hSK : (m + 2) * S' < S K_steps) (hTK : (m + 2) * T' ≤ T K_steps)
    (hcount : 2 * Module.finrank ℚ K * (S 0 * (T 0 + m + 1).choose (m + 1)) ≤
      L₀ * (weightedBox h Λ₀ U).ncard)
    (hstep_bound :
      let e := v.asIdeal.ramificationIdx ℤ
      let f := v.asIdeal.inertiaDeg ℤ
      let d := Module.finrank ℚ K
      let q := yuQ p e
      let W : ℝ := 2 * (B : ℝ) * U / δ
      let N : ℕ := L₀ * (weightedBox h Λ₀ U).ncard
      let A_siegel : ℝ :=
        (Nat.lcmUpto kF : ℝ) ^ (T 0) *
          (Real.exp 1 * ((S 0 : ℝ) + (kF : ℝ)) / (kF : ℝ)) ^ (L₀ + kF) *
          (Real.exp 1 * (1 + (m : ℝ) * W / (T 0 : ℝ))) ^ (T 0) *
          Real.exp (2 * (d : ℝ) * (q : ℝ) * (S 0 : ℝ) * (n : ℝ) * U)
      ∀ k < K_steps,
        ((d : ℝ) / ((f : ℝ) * Real.log (p : ℝ))) *
          (Real.log (3 * (N : ℝ) ^ 2 * A_siegel) +
            (T 0 : ℝ) * Real.log (Nat.lcmUpto kF : ℝ) +
            ((L₀ + kF : ℕ) : ℝ) *
              Real.log (Real.exp 1 * ((S (k + 1) : ℝ) + (kF : ℝ)) / (kF : ℝ)) +
            (T 0 : ℝ) * Real.log (Real.exp 1 * (1 + (m : ℝ) * W / (T 0 : ℝ))) +
            2 * (q : ℝ) * (S (k + 1) : ℝ) * (n : ℝ) * U) <
          min ((S k : ℝ) * (M k : ℝ) * yuRho p e - 2 * (L₀ : ℝ) * yuRho p e)
            ((localOrder v ((∏ j, α j ^ b j) - 1) : ℝ) -
              (e : ℝ) * (Nat.log p B : ℝ) -
              (T 0 : ℝ) * (e : ℝ) * (Nat.log p kF : ℝ) -
              (S k : ℝ) * (M k : ℝ) * (e : ℝ) / ((p : ℝ) - 1) -
              (M k : ℝ) * (e : ℝ) * (Nat.log p (S k) : ℝ))) :
    let r := Module.finrank ℤ Λ₀
    (∃ dT : ℕ, 1 ≤ dT ∧ dT ≤ r - 1 ∧
      ((r - dT).factorial : ℝ) * (T' : ℝ) ^ (r - dT) * (1 - ε_cov) ^ dT * (δ / 2) ^ (r - dT) ≤
        ((r + 1).factorial : ℝ) / ((dT + 1).factorial : ℝ) * U ^ (r - dT)) ∨
    (∃ dT : ℕ, 1 ≤ dT ∧ dT ≤ r ∧
      ((S' + 1 : ℕ) : ℝ) * ((r + 1 - dT).factorial : ℝ) * (T' : ℝ) ^ (r + 1 - dT) *
          (1 - ε_cov) ^ dT * (δ / 2) ^ (r - dT) ≤
        ((r + 1).factorial : ℝ) / (dT.factorial : ℝ) *
          ((L₀ - 1 : ℕ) : ℝ) * U ^ (r - dT)) ∨
    (∃ r' dT : ℕ, r' ≤ r - 1 ∧ dT ≤ r' ∧
      ((r - dT - 1).factorial : ℝ) * ((S' + 1 : ℕ) : ℝ) * (T' : ℝ) ^ (r - dT - 1) *
          (1 - ε_cov) ^ dT * (A / (max 1 r' : ℝ)) ^ dT * (2 : ℝ) ^ dT ≤
        ((r + 1).factorial : ℝ) / ((dT + 1).factorial : ℝ) *
          cubeSliceVol h Λ₀ * U ^ (r - dT) / latCovolume h Λ₀) ∨
    (∃ r' dT : ℕ, r' ≤ r - 1 ∧ dT ≤ r' ∧
      ((r - dT).factorial : ℝ) * ((S' + 1 : ℕ) : ℝ) * (T' : ℝ) ^ (r - dT) *
          (1 - ε_cov) ^ dT * (A / (max 1 r' : ℝ)) ^ dT * (2 : ℝ) ^ dT ≤
        ((r + 1).factorial : ℝ) / (dT.factorial : ℝ) * ((L₀ - 1 : ℕ) : ℝ) *
          cubeSliceVol h Λ₀ * U ^ (r - dT) / latCovolume h Λ₀) := by
  classical
  set e := v.asIdeal.ramificationIdx ℤ
  set f := v.asIdeal.inertiaDeg ℤ
  set d := Module.finrank ℚ K
  set q := yuQ p e
  have hhpos : ∀ j, 0 < h j := fun j ↦ lt_of_lt_of_le hδ (hh j)
  have hflog_pos : 0 < (f : ℝ) * Real.log (p : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (v.asIdeal.inertiaDeg_pos ℤ))
      (Real.log_pos (by exact_mod_cast hp.one_lt))
  obtain ⟨v₀, c, i₀, J, ηJ, ε, hcΛ₀, hb_eq, hc_le, hpv₀_le, hci₀_ndvd, _, hJcard, hηJ_ord,
      hε_ne, hε_ord, hdecompJ, hker_delta⟩ :=
    exists_linear_form_decomp v hp hv hα hΛ₀ hpsat hbΛ₀ hb0 hΞ hlt
  have hJm : Fintype.card J = m := by rw [Fintype.card_coe]; omega
  let eJ : Fin m ≃ J := (Fintype.equivFinOfCardEq hJm).symm
  let η : Fin m → v.adicCompletion K := fun a ↦ ηJ (eJ a)
  have hη : ∀ a : Fin m, OrderGe v (η a) (yuR p e : ℝ) := fun a ↦ hηJ_ord (eJ a)
  let w : Fin m → (Fin n → ℤ) → ℤ := fun a x ↦ c i₀ * x (eJ a).val - c (eJ a).val * x i₀
  have hdecomp : ∀ x : Λ₀, padicLogLatticeHom v hp hv hα hΛ₀ x =
      (∑ a : Fin m, (w a x.val : v.adicCompletion K) * η a) +
        (x.val i₀ : v.adicCompletion K) * ε := fun x ↦ by
    rw [hdecompJ x]
    congr 1
    exact (Fintype.sum_equiv eJ _ _ fun a ↦ rfl).symm
  -- Show `ε ∈ InExpDisk v p` from `Lp c = c_{i₀} * ε` and `¬ (p ∣ c_{i₀})`.
  have hε_in : InExpDisk v p ε := by
    have hci₀_ne : c i₀ ≠ 0 := fun h0 ↦ hci₀_ndvd (by simp [h0])
    have hLpc : padicLogLatticeHom v hp hv hα hΛ₀ ⟨c, hcΛ₀⟩ =
        (c i₀ : v.adicCompletion K) * ε := by
      have hd := hdecomp ⟨c, hcΛ₀⟩
      have hw0 : ∀ a : Fin m, w a c = 0 := fun a ↦ by simp [w, mul_comm]
      simpa [hw0] using hd
    have hord_c := orderGe_padicLogLatticeHom v hp hv hα hΛ₀ ⟨c, hcΛ₀⟩
    rw [hLpc] at hord_c
    have hval_ci : Valued.v (c i₀ : v.adicCompletion K) = 1 := by
      have hmap : (c i₀ : v.adicCompletion K) = algebraMap K (v.adicCompletion K) (c i₀ : K) := by
        simp
      have hv_eq : Valued.v (algebraMap K (v.adicCompletion K) (c i₀ : K)) =
          v.valuation K (c i₀ : K) :=
        HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v _
      rw [hmap, hv_eq, valuation_intCast_eq_one_of_not_dvd v hv hci₀_ndvd]
    have hord_ci : compOrder v (c i₀ : v.adicCompletion K) = 0 := by
      have hexp := valued_eq_exp_neg_compOrder v (Int.cast_ne_zero.mpr hci₀_ne)
      rw [hval_ci, ← WithZero.exp_zero] at hexp
      have := WithZero.exp_injective hexp
      omega
    have hprod_ne : (c i₀ : v.adicCompletion K) * ε ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hci₀_ne) hε_ne
    have hgeR : (yuR p e : ℝ) ≤ (compOrder v ε : ℝ) := by
      have h1 := hord_c.le_compOrder hprod_ne
      rw [compOrder_mul v (Int.cast_ne_zero.mpr hci₀_ne) hε_ne, hord_ci, zero_add] at h1
      exact h1
    have hgeRZ : (yuR p e : ℤ) ≤ compOrder v ε := by exact_mod_cast hgeR
    have h2e : 2 * e ≤ (p - 1) * yuR p e :=
      two_mul_e_le_pred_mul_yuR hp (v.asIdeal.ramificationIdx_pos ℤ)
    have h2eZ : (2 * e : ℤ) ≤ ((p : ℤ) - 1) * (yuR p e : ℤ) := by
      have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
        rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
      have h' : ((2 * e : ℕ) : ℤ) ≤ (((p - 1) * yuR p e : ℕ) : ℤ) := by exact_mod_cast h2e
      push_cast at h'
      rwa [hp1] at h'
    have he_pos : (0 : ℤ) < (e : ℤ) := by exact_mod_cast v.asIdeal.ramificationIdx_pos ℤ
    have hp1_pos : (0 : ℤ) < (p : ℤ) - 1 := by have := hp.two_le; omega
    rw [inExpDisk_iff]
    right
    nlinarith
  have hv₀_le : v₀ ≤ Nat.log p B := by
    have hsup : max (Finset.univ.sup fun j : Fin n ↦ (b j).natAbs) 3 ≤ B :=
      max_le (Finset.sup_le fun j _ ↦ hB j) hB3
    exact Nat.le_log_of_pow_le hp.one_lt (hpv₀_le.trans hsup)
  have hε_ord_ge :
      (localOrder v ((∏ j, α j ^ b j) - 1) : ℝ) - (e : ℝ) * (Nat.log p B : ℝ) ≤
        (compOrder v ε : ℝ) := by
    have h1 : (compOrder v ε : ℝ) =
        (localOrder v ((∏ j, α j ^ b j) - 1) : ℝ) + (e : ℝ) * (yuStepIdx p e : ℝ) -
          (e : ℝ) * (v₀ : ℝ) := by exact_mod_cast hε_ord
    rw [h1]
    have hvR : (v₀ : ℝ) ≤ (Nat.log p B : ℝ) := by exact_mod_cast hv₀_le
    have hstep0 : (0 : ℝ) ≤ (e : ℝ) * (yuStepIdx p e : ℝ) := by positivity
    nlinarith
  -- Construct finite box `ΩFin` and apply Siegel's lemma.
  let ΩFin : Finset (Fin n → ℤ) := (finite_weightedBox hhpos Λ₀ U).toFinset
  have hΩ_iff : ∀ x, x ∈ ΩFin ↔ x ∈ weightedBox h Λ₀ U := fun x ↦
    Set.Finite.mem_toFinset (finite_weightedBox hhpos Λ₀ U)
  have hΩ_card : ΩFin.card = (weightedBox h Λ₀ U).ncard :=
    (Set.ncard_eq_toFinset_card (weightedBox h Λ₀ U) (finite_weightedBox hhpos Λ₀ U)).symm
  have hΩ_mem : ∀ x ∈ ΩFin, x ∈ Λ₀ := fun x hx ↦ (mem_weightedBox.mp ((hΩ_iff x).mp hx)).1
  have hΩ_box : ∀ x ∈ ΩFin, ∀ j, |h j * (x j : ℝ)| ≤ U := fun x hx j ↦ by
    simpa [weightedEmbed_apply] using (mem_weightedBox.mp ((hΩ_iff x).mp hx)).2 j
  set W : ℝ := 2 * (B : ℝ) * U / δ
  have hW_nn : 0 ≤ W := by positivity
  have hΩ_w : ∀ x ∈ ΩFin, ∀ a : Fin m, |(w a x : ℝ)| ≤ W := fun x hx a ↦ by
    have hcoord : ∀ j : Fin n, |(x j : ℝ)| ≤ U / δ := fun j ↦ by
      rw [le_div_iff₀ hδ]
      calc |(x j : ℝ)| * δ ≤ |(x j : ℝ)| * h j := mul_le_mul_of_nonneg_left (hh j) (abs_nonneg _)
        _ = |h j * (x j : ℝ)| := by rw [abs_mul, abs_of_pos (hhpos j), mul_comm]
        _ ≤ U := hΩ_box x hx j
    have hcB : ∀ j : Fin n, |(c j : ℝ)| ≤ (B : ℝ) := fun j ↦ by
      have habs : |(c j : ℝ)| = ((c j).natAbs : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      rw [habs]
      exact_mod_cast (hc_le j).trans (hB j)
    dsimp only [w, W]
    push_cast
    calc |(c i₀ : ℝ) * (x (eJ a).val : ℝ) - (c (eJ a).val : ℝ) * (x i₀ : ℝ)|
        ≤ |(c i₀ : ℝ) * (x (eJ a).val : ℝ)| + |(c (eJ a).val : ℝ) * (x i₀ : ℝ)| := abs_sub _ _
      _ = |(c i₀ : ℝ)| * |(x (eJ a).val : ℝ)| + |(c (eJ a).val : ℝ)| * |(x i₀ : ℝ)| := by
          rw [abs_mul, abs_mul]
      _ ≤ (B : ℝ) * (U / δ) + (B : ℝ) * (U / δ) :=
          add_le_add (mul_le_mul (hcB i₀) (hcoord (eJ a).val) (abs_nonneg _) (Nat.cast_nonneg B))
            (mul_le_mul (hcB (eJ a).val) (hcoord i₀) (abs_nonneg _) (Nat.cast_nonneg B))
      _ = 2 * (B : ℝ) * U / δ := by ring
  have hcount' : 2 * d * (S 0 * (T 0 + m + 1).choose (m + 1)) ≤ L₀ * ΩFin.card := by
    rwa [hΩ_card]
  have hN_pos : 1 ≤ L₀ * ΩFin.card := by
    have h1 : 1 ≤ S 0 * (T 0 + m + 1).choose (m + 1) :=
      Nat.mul_pos hS₀ (Nat.choose_pos (by omega))
    have hd1 : 1 ≤ d := Module.finrank_pos
    nlinarith
  obtain ⟨pCoeff, hp_ne, hp_van0, hp_L1⟩ :=
    exists_siegel_coeffs hkF hS₀ hT₀ hhpos hH hU hW_nn w ΩFin hΩ_box hΩ_w hN_pos hcount'
  -- Extrapolate vanishing of `auxPsi` through all `K_steps` rounds.
  have hT_le0 : ∀ k ≤ K_steps, T k ≤ T 0 := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih => intro hk; have := hstep k (by omega); have := ih (by omega); omega
  have hp_L1_pos : 0 < ∑ idx : Fin L₀ × ΩFin, |(pCoeff idx : ℝ)| := by
    have hex : ∃ idx : Fin L₀ × ΩFin, pCoeff idx ≠ 0 := by
      by_contra hall; push Not at hall; exact hp_ne (funext hall)
    obtain ⟨idx₀, hidx₀⟩ := hex
    exact lt_of_lt_of_le (abs_pos.mpr (Int.cast_ne_zero.mpr hidx₀))
      (Finset.single_le_sum (f := fun idx ↦ |(pCoeff idx : ℝ)|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ idx₀))
  have hvanK : ∀ s < S K_steps, ∀ (m₀ : ℕ) (τ : Fin m → ℕ), m₀ + ∑ a, τ a ≤ T K_steps →
      auxPsi kF q α w ΩFin pCoeff s m₀ τ = 0 := by
    refine extrapolation_auxPsi_eq_zero v hp hv hkF hα hΛ₀ w η hη i₀ ε hε_in hdecomp
      ΩFin hΩ_mem pCoeff S T M hstep hp_van0 fun k hk s hs m₀ τ hsum hne ↦ ?_
    have hTk1_le : T (k + 1) ≤ T 0 := hT_le0 (k + 1) (by omega)
    have hliouv := localOrder_auxPsi_mul_le v hp hv hkF hT₀ hhpos hH hU hW_nn w ΩFin hΩ_box hΩ_w
      (S_hi := S (k + 1)) hs.le (hsum.trans hTk1_le) hne
    have hlog_p : Real.log (∑ idx : Fin L₀ × ΩFin, |(pCoeff idx : ℝ)|) ≤
        Real.log (3 * ((L₀ * (weightedBox h Λ₀ U).ncard : ℕ) : ℝ) ^ 2 *
          ((Nat.lcmUpto kF : ℝ) ^ (T 0) *
            (Real.exp 1 * ((S 0 : ℝ) + (kF : ℝ)) / (kF : ℝ)) ^ (L₀ + kF) *
            (Real.exp 1 * (1 + (m : ℝ) * W / (T 0 : ℝ))) ^ (T 0) *
            Real.exp (2 * (d : ℝ) * (q : ℝ) * (S 0 : ℝ) * (n : ℝ) * U))) := by
      rw [← hΩ_card]
      exact Real.log_le_log hp_L1_pos hp_L1
    have hord_le : (localOrder v (auxPsi kF q α w ΩFin pCoeff s m₀ τ) : ℝ) ≤
        ((d : ℝ) / ((f : ℝ) * Real.log (p : ℝ))) *
          (Real.log (3 * ((L₀ * (weightedBox h Λ₀ U).ncard : ℕ) : ℝ) ^ 2 *
              ((Nat.lcmUpto kF : ℝ) ^ (T 0) *
                (Real.exp 1 * ((S 0 : ℝ) + (kF : ℝ)) / (kF : ℝ)) ^ (L₀ + kF) *
                (Real.exp 1 * (1 + (m : ℝ) * W / (T 0 : ℝ))) ^ (T 0) *
                Real.exp (2 * (d : ℝ) * (q : ℝ) * (S 0 : ℝ) * (n : ℝ) * U))) +
            (T 0 : ℝ) * Real.log (Nat.lcmUpto kF : ℝ) +
            ((L₀ + kF : ℕ) : ℝ) *
              Real.log (Real.exp 1 * ((S (k + 1) : ℝ) + (kF : ℝ)) / (kF : ℝ)) +
            (T 0 : ℝ) * Real.log (Real.exp 1 * (1 + (m : ℝ) * W / (T 0 : ℝ))) +
            2 * (q : ℝ) * (S (k + 1) : ℝ) * (n : ℝ) * U) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hflog_pos]
      refine hliouv.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d))
      linarith
    have hlt_step := hstep_bound k hk
    have hmin_le :
        min ((S k : ℝ) * (M k : ℝ) * yuRho p e - 2 * (L₀ : ℝ) * yuRho p e)
          ((localOrder v ((∏ j, α j ^ b j) - 1) : ℝ) -
            (e : ℝ) * (Nat.log p B : ℝ) -
            (T 0 : ℝ) * (e : ℝ) * (Nat.log p kF : ℝ) -
            (S k : ℝ) * (M k : ℝ) * (e : ℝ) / ((p : ℝ) - 1) -
            (M k : ℝ) * (e : ℝ) * (Nat.log p (S k) : ℝ)) ≤
        min ((S k : ℝ) * (M k : ℝ) * yuRho p e - 2 * (L₀ : ℝ) * yuRho p e)
          ((compOrder v ε : ℝ) - (T 0 : ℝ) * (e : ℝ) * (Nat.log p kF : ℝ) -
            (S k : ℝ) * (M k : ℝ) * (e : ℝ) / ((p : ℝ) - 1) -
            (M k : ℝ) * (e : ℝ) * (Nat.log p (S k) : ℝ)) := by
      exact min_le_min le_rfl (by linarith)
    exact lt_of_le_of_lt hord_le (lt_of_lt_of_le hlt_step hmin_le)
  -- Build the coordinate-ring inputs to `yu_multiplicity_estimate`.
  let cΛ : Λ₀ := ⟨c, hcΛ₀⟩
  have hc0 : cΛ ≠ 0 := by
    intro h0
    have hc_zero : c = 0 := congrArg Subtype.val h0
    exact hb0 (by rw [hb_eq, hc_zero, smul_zero])
  have hopt_c : ∀ K' : Submodule ℤ (Fin n → ℤ), K' ≤ Λ₀ → cΛ.val ∈ K' →
      A ^ (Module.finrank ℤ Λ₀ - Module.finrank ℤ K') * latCovolume h Λ₀ ≤ latCovolume h K' :=
    fun K' hK' hcK' ↦ hopt K' hK' (by rw [hb_eq]; exact K'.smul_mem _ hcK')
  have hprod_ne : ∀ x : Λ₀, (∏ j : Fin n, α j ^ ((q : ℤ) * x.val j)) ≠ 0 := fun x ↦
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ zpow_ne_zero _ (hα j)
  let χ : Multiplicative Λ₀ →* Kˣ :=
    { toFun := fun x ↦ Units.mk0 (∏ j : Fin n, α j ^ ((q : ℤ) * (Multiplicative.toAdd x).val j))
        (hprod_ne (Multiplicative.toAdd x))
      map_one' := by apply Units.ext; simp
      map_mul' := fun x y ↦ by
        apply Units.ext
        simp only [Units.val_mul, Units.val_mk0, toAdd_mul, Submodule.coe_add, Pi.add_apply,
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [mul_add, zpow_add₀ (hα j)] }
  have hχ_inf : ∀ s : ℤ, s ≠ 0 → χ (Multiplicative.ofAdd cΛ) ^ s ≠ 1 := by
    intro s hs h1
    have hpow : (χ (Multiplicative.ofAdd cΛ) ^ s) ^ ((p : ℤ) ^ v₀) = 1 := by rw [h1, one_zpow]
    rw [← zpow_mul] at hpow
    have hval := congrArg Units.val hpow
    simp only [Units.val_zpow_eq_zpow_val, Units.val_one, χ, MonoidHom.coe_mk, OneHom.coe_mk,
      Units.val_mk0, toAdd_ofAdd] at hval
    rw [← Finset.prod_zpow] at hval
    have hprod_b : (∏ j : Fin n, α j ^ b j) ^ ((q : ℤ) * s) = 1 := by
      rw [← Finset.prod_zpow]
      refine (Finset.prod_congr rfl fun j _ ↦ ?_).trans hval
      rw [← zpow_mul, ← zpow_mul]
      congr 1
      have hbj : b j = (p : ℤ) ^ v₀ * c j := by
        simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hb_eq j
      rw [hbj]; ring
    have hqs : (q : ℤ) * s ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (yuQ_pos hp).ne') hs
    exact zpow_ne_one_of_localOrder_sub_one_gt v hp hv (sub_ne_zero.mp hΞ) hlt hqs hprod_b
  let w_int : Fin m → (Λ₀ →+ ℤ) := fun a ↦
    { toFun := fun x ↦ w a x.val
      map_zero' := by simp [w]
      map_add' := fun x y ↦ by simp only [w, Submodule.coe_add, Pi.add_apply]; ring }
  let w_hom : Fin m → (Λ₀ →+ K) := fun a ↦ (Int.castAddHom K).comp (w_int a)
  have hw_c : ∀ a : Fin m, w_hom a cΛ = 0 := fun a ↦ by
    change ((c i₀ * c (eJ a).val - c (eJ a).val * c i₀ : ℤ) : K) = 0
    have : c i₀ * c (eJ a).val - c (eJ a).val * c i₀ = 0 := by ring
    rw [this, Int.cast_zero]
  have hw_ker : ∀ x : Λ₀, (∀ a : Fin m, w_int a x = 0) → ∃ u t : ℤ, u ≠ 0 ∧ u • x = t • cΛ := by
    intro x hx
    have hJ0 : ∀ a : J, c i₀ * x.val a.val - c a.val * x.val i₀ = 0 := fun a ↦ by
      have := hx (eJ.symm a)
      simpa [w_int, w] using this
    have hcol := (hker_delta x.val x.property).mp hJ0
    have hci₀_ne : c i₀ ≠ 0 := fun h0 ↦ hci₀_ndvd (by simp [h0])
    exact ⟨c i₀, x.val i₀, hci₀_ne, Subtype.ext hcol⟩
  have hw_det : ∃ x : Fin m → Λ₀, Matrix.det (fun i j : Fin m ↦ w_hom i (x j)) ≠ 0 :=
    exists_det_ne_zero_of_ker_eq_span hm cΛ w_int hw_ker
  let F : YuCoordRing K Λ₀ := auxCoordPoly kF ΩFin hΩ_mem pCoeff
  have hF0 : F ≠ 0 := auxCoordPoly_ne_zero kF ΩFin hΩ_mem hp_ne
  have hFV : F ∈ yuDegOneSubmodule K Λ₀ L₀ (weightedBox h Λ₀ U) :=
    auxCoordPoly_mem_degOne kF (weightedBox h Λ₀ U) ΩFin hΩ_mem (fun x hx ↦ (hΩ_iff x).mp hx) pCoeff
  have hvanF : ∀ (t : ℕ) (γ : Fin (m + 1) → ℕ),
      t ≤ (m + 2) * S' → (∑ i, γ i) ≤ (m + 2) * T' →
      yuEvalOrigin (coordTranslate χ (t : ℤ) (iterDeriv (yuDerivs w_hom) γ F)) = 0 := by
    intro t γ ht hγ
    rw [yuEvalOrigin_coordTranslate_iterDeriv_auxCoordPoly hkF w w_hom
      (fun _ _ ↦ rfl) χ (fun _ ↦ rfl) ΩFin hΩ_mem pCoeff t γ]
    have hsum0 : ∑ κ ∈ Fintype.piFinset (fun a : Fin m ↦ Finset.Icc 0 (γ a.succ)),
        (∏ a : Fin m, (binomMulPowCoeff 0 (γ a.succ) (κ a) : K)) *
          auxPsi kF q α w ΩFin pCoeff t (γ 0) κ = 0 := by
      refine Finset.sum_eq_zero fun κ hκ ↦ ?_
      rw [Fintype.mem_piFinset] at hκ
      have hκ_le : ∑ a : Fin m, κ a ≤ ∑ a : Fin m, γ a.succ :=
        Finset.sum_le_sum fun a _ ↦ (Finset.mem_Icc.mp (hκ a)).2
      have hsum_γ : γ 0 + ∑ a : Fin m, γ a.succ = ∑ i : Fin (m + 1), γ i :=
        (Fin.sum_univ_succ γ).symm
      rw [hvanK t (by omega) (γ 0) κ (by omega), mul_zero]
    rw [hsum0, mul_zero]
  exact yu_multiplicity_estimate hm hδ hh hL₀ hε0 hε1 hA hcov cΛ hc0 hopt_c χ hχ_inf
    w_hom hw_c hw_det hF0 hFV hvanF

end MultiplicityObstruction

end NumberField.YuPadic
