/-
Copyright (c) 2026 PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib Contributors
-/

module

public import PaperLib.Computability.Complexity.IntPolyIrreducibility.Cert
public import PaperLib.Computability.Complexity.IntPolyIrreducibility.Soundness
public import PaperLib.Computability.Complexity.IntPolyIrreducibility.HenselRabin
public import Mathlib.Algebra.Polynomial.CoeffList

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import PaperLib.NumberTheory.GeometryOfNumbers.LLLApprox
import PaperLib.NumberTheory.GeometryOfNumbers.LLLReduction

/-!
# Completeness and Polynomial Size Bounds for Integer Polynomial Irreducibility Certificates

Completes the NP witness construction for `PaperLib.Computability.cantor_irreducibleIntPoly_inNP`:
1. **Resultant lower bound**: For any nonzero polynomial `G ∈ ℤ[X]` of degree `< d` divisible by
   the Hensel factor `h_k` modulo `p^k`, `p^k` divides `resultant P G ≠ 0`. Taking
   `k = 6 * B^3 + 2 * B^2 + 2` forces `2^d * Msq < ‖G‖_2^2` for every nonzero vector in the
   Hensel lattice `L(h_k, p^k)`.
2. **LLL Gram–Schmidt lattice witness `(B, V, Q)`**: Applying
   `Matrix.exists_gl_isLovaszReduced` to the lower-triangular Hensel lattice basis `B_0`
   yields a `3/4`-reduced basis `B` whose Gram–Schmidt norms all exceed `Msq`, integer
   change-of-basis matrix `V` with `V * B = B_0`, and exact integer multiples `Q_i = Δ_i · b_i*`
   of the Gram–Schmidt vectors with polynomially bounded bit-lengths.
3. **Global polynomial certificate bound**: Combines `exists_hensel_rabin_cert` with the lattice
   witness to establish `exists_checkIrredCert`, proving that every irreducible primitive integer
   polynomial has a valid `checkIrredCert` witness whose encoded length is bounded by a fixed
   polynomial in the input bit-length.

## References

- D. G. Cantor, *Irreducible polynomials with integral coefficients have succinct certificates*,
  Journal of Algorithms 2 (1981), no. 4, 385–392, `doi:10.1016/0196-6774(81)90036-5`.
- A. K. Lenstra, H. W. Lenstra Jr., and L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), no. 4, 515–534, `doi:10.1007/BF01457454`.
-/

public section

namespace PaperLib.Computability.IntPolyIrred

open Polynomial PaperLib.Computability
open InnerProductSpace
open scoped Matrix RealInnerProductSpace

/-! ### Helper Bounds on Matrix Determinants and Bit-Sizes -/

private lemma natAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma natAbs_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, ih]

private lemma natAbs_det_le_fin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (K : ℕ)
    (hM : ∀ i j, (M i j).natAbs ≤ K) : M.det.natAbs ≤ n.factorial * K ^ n := by
  rw [Matrix.det_apply]
  calc (∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i).natAbs
      ≤ ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i).natAbs :=
        natAbs_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), K ^ n := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        rw [Units.smul_def, zsmul_eq_mul, Int.natAbs_mul, natAbs_prod]
        have hle : ∏ i : Fin n, (M (σ i) i).natAbs ≤ K ^ n := by
          calc ∏ i : Fin n, (M (σ i) i).natAbs ≤ ∏ _i : Fin n, K :=
                Finset.prod_le_prod fun i _ ↦ hM (σ i) i
            _ = K ^ n := by simp
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
          simpa [hs] using hle
    _ = n.factorial * K ^ n := by simp [Fintype.card_perm]

private lemma natAbs_adjugate_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (K : ℕ) (hK : 1 ≤ K)
    (hM : ∀ i j, (M i j).natAbs ≤ K) (i j : Fin n) :
    (M.adjugate i j).natAbs ≤ n.factorial * K ^ n := by
  rw [Matrix.adjugate_apply]
  refine natAbs_det_le_fin _ K fun r c ↦ ?_
  by_cases hr : r = j
  · subst hr
    simp only [Matrix.updateRow_self]
    by_cases hc : c = i
    · subst hc; simp [hK]
    · simp [Pi.single_eq_of_ne hc]
  · simp [Matrix.updateRow_ne hr, hM r c]

private lemma nat_size_le_of_lt_two_pow {n m : ℕ} (h : n < 2 ^ m) : n.size ≤ m :=
  Nat.size_le.mpr h

private lemma two_mul_le_two_pow {n : ℕ} (hn : 2 ≤ n) : 2 * n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ b _ ih =>
    have : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
    omega

private lemma heightBound_succ_le_two_pow {cs : List ℤ} (h2 : 2 ≤ cs.length) :
    let B := (_root_.Computability.encodeBinaryIntList cs).length
    (heightBound cs).toNat + 1 ≤ 2 ^ (2 * B) := by
  intro B
  have hB_ge : cs.length + (cs.map fun z ↦ z.natAbs.size + 1).sum ≤ B :=
    length_and_bits_le_encodeBinaryIntList cs
  have hB2 : 2 ≤ B := by omega
  have hmem_lt : ∀ z ∈ cs, z.natAbs < 2 ^ B := fun z hz ↦ by
    have hmem : z.natAbs.size + 1 ∈ cs.map fun w ↦ w.natAbs.size + 1 :=
      List.mem_map.mpr ⟨z, hz, rfl⟩
    have hsz : z.natAbs.size + 1 ≤ B :=
      (List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ hmem).trans (by omega)
    calc z.natAbs < 2 ^ z.natAbs.size := Nat.size_le.mp le_rfl
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) (by omega)
  have hsum_aux : ∀ xs : List ℤ, (∀ z ∈ xs, z.natAbs < 2 ^ B) →
      (xs.map Int.natAbs).sum ≤ xs.length * 2 ^ B := by
    intro xs
    induction xs with
    | nil => intro _; simp
    | cons z t ih =>
      intro hxs
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hz := (hxs z (List.mem_cons_self ..)).le
      have ht := ih (fun w hw ↦ hxs w (List.mem_cons_of_mem _ hw))
      omega
  have hsum_le : (cs.map Int.natAbs).sum ≤ cs.length * 2 ^ B := hsum_aux cs hmem_lt
  have hmap_aux : ∀ xs : List ℤ,
      (xs.map fun z ↦ (z.natAbs : ℤ)).sum = ((xs.map Int.natAbs).sum : ℤ) := by
    intro xs
    induction xs with
    | nil => simp
    | cons z t ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      rw [ih]
  have hH_eq : (heightBound cs).toNat = (cs.map Int.natAbs).sum + 1 := by
    rw [heightBound_def]
    rw [hmap_aux cs]
    omega
  have h2B := two_mul_le_two_pow hB2
  have hpow2 : 2 ^ (2 * B) = 2 ^ B * 2 ^ B := by rw [← pow_add, two_mul]
  have hcs_lt : cs.length + 1 ≤ 2 ^ B := by omega
  have h2B_pos : 2 ≤ 2 ^ B := by omega
  rw [hH_eq, hpow2]
  calc (cs.map Int.natAbs).sum + 1 + 1
      ≤ cs.length * 2 ^ B + 2 := by omega
    _ ≤ cs.length * 2 ^ B + 2 ^ B := by omega
    _ = (cs.length + 1) * 2 ^ B := by ring
    _ ≤ 2 ^ B * 2 ^ B := Nat.mul_le_mul_right _ hcs_lt

/-! ### Resultant Lower Bound on the Hensel Lattice -/

private lemma resultant_lower_bound {cs hk : List ℤ} {p l k : ℕ}
    (h2 : 2 ≤ cs.length) (hlast : cs.getLastD 0 ≠ 0) (hIrr : Irreducible (ofCoeffList cs))
    (hp : Nat.Prime p) (hl1 : 1 ≤ l) (hld : l < cs.length - 1) (hk1 : 1 ≤ k)
    (hhkLen : hk.length = l + 1) (hmon : hk.getD l 0 = 1)
    (hdvdP : (ofCoeffList hk).map (Int.castRingHom (ZMod (p ^ k))) ∣
      (ofCoeffList cs).map (Int.castRingHom (ZMod (p ^ k))))
    (hk_ge : 6 * (_root_.Computability.encodeBinaryIntList cs).length ^ 3 +
      2 * (_root_.Computability.encodeBinaryIntList cs).length ^ 2 + 2 ≤ k)
    {v : Fin (cs.length - 1) → ℤ} (hv_ne : ∃ j, v j ≠ 0)
    (hv_span : ∃ c : Fin (cs.length - 1) → ℤ, ∀ j,
      v j = ∑ i : Fin (cs.length - 1), c i * b0Entry l ((p : ℤ) ^ k) hk i.val j.val) :
    (2 : ℤ) ^ (cs.length - 1) * (heightBound cs + 1) ^ (2 * (cs.length - 1)) <
      ∑ j : Fin (cs.length - 1), (v j) ^ 2 := by
  set B := (_root_.Computability.encodeBinaryIntList cs).length
  let d := cs.length - 1
  set P := ofCoeffList cs
  set H := (heightBound cs).toNat
  have hB_ge : cs.length + (cs.map fun z ↦ z.natAbs.size + 1).sum ≤ B :=
    length_and_bits_le_encodeBinaryIntList cs
  have hd_lt_B : d < B := by omega
  have hB2 : 2 ≤ B := by omega
  have hlast' : cs.getD d 0 ≠ 0 := by rwa [← getLastD_eq_getD_sub_one]
  have hP_deg_ne := natDegree_ofCoeffList_eq_of_getD_ne_zero hlast'
  have hP_deg : P.natDegree = d := hP_deg_ne.1
  have hP_prim : P.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r ⟨Q, hQ⟩
    rcases hIrr.isUnit_or_isUnit hQ with hu | hu
    · exact isUnit_C.mp hu
    · have hq0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hle : P.natDegree ≤ (C r).natDegree + Q.natDegree := by
        rw [hQ]; exact Polynomial.natDegree_mul_le
      rw [Polynomial.natDegree_C, hq0, hP_deg] at hle
      omega
  set G : ℤ[X] := ∑ j : Fin d, monomial j.val (v j)
  have hG_coeff : ∀ j : ℕ, G.coeff j = if h : j < d then v ⟨j, h⟩ else 0 := fun j ↦ by
    rw [show G.coeff j = (lcoeff ℤ j) G from rfl, map_sum]
    simp only [lcoeff_apply, coeff_monomial, Finsupp.single_apply]
    by_cases hj : j < d
    · rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp [hj]
      · intro b _ hb
        have hne : b.val ≠ j := fun h ↦ hb (Fin.ext h)
        simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · simp [hj]
      · intro b _
        have hne : b.val ≠ j := by omega
        simp [hne.symm]
  have hG_ne : G ≠ 0 := by
    rcases hv_ne with ⟨j, hj⟩
    intro h0
    have := congrArg (fun F : ℤ[X] ↦ F.coeff j.val) h0
    have hj2 : j.val < d := j.isLt
    rw [hG_coeff, coeff_zero] at this
    simp only [hj2, ↓reduceDIte] at this
    exact hj this
  have hG_deg_lt : G.natDegree < d := by
    by_contra hge
    have hc : G.coeff G.natDegree = 0 := by
      rw [hG_coeff]; simp [show ¬ G.natDegree < d by omega]
    exact leadingCoeff_ne_zero.mpr hG_ne hc
  set PQ : ℚ[X] := P.map (Int.castRingHom ℚ)
  set GQ : ℚ[X] := G.map (Int.castRingHom ℚ)
  have hPQ_irr : Irreducible PQ :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hP_prim).mp hIrr
  have hPQ_deg : PQ.natDegree = d := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _) P, hP_deg]
  have hGQ_ne : GQ ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hG_ne
  have hGQ_deg : GQ.natDegree = G.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) G
  have hcopQ : IsCoprime PQ GQ := by
    refine hPQ_irr.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
    have hle := natDegree_le_of_dvd hdvd hGQ_ne
    omega
  set R : ℤ := Polynomial.resultant P G d G.natDegree
  have hR_ne : R ≠ 0 := by
    intro h0
    have hmap : Polynomial.resultant PQ GQ d G.natDegree = (Int.castRingHom ℚ) R :=
      Polynomial.resultant_map_map P G d G.natDegree (Int.castRingHom ℚ)
    rw [h0, map_zero, ← hPQ_deg, ← hGQ_deg] at hmap
    exact Polynomial.resultant_ne_zero PQ GQ hcopQ hmap
  set φ := Int.castRingHom (ZMod (p ^ k))
  set h : ℤ[X] := ofCoeffList hk
  have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
  let _ : Fact (1 < p ^ k) := ⟨hpk_gt1⟩
  have hdeg_h : h.natDegree = l := by
    have hle : h.natDegree ≤ l := natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦
      coeff_ofCoeffList_eq_zero_of_le hk (by omega)
    have hge : l ≤ h.natDegree :=
      le_natDegree_of_ne_zero (by rw [coeff_ofCoeffList, hmon]; decide)
    exact le_antisymm hle hge
  have hmon_h : h.Monic := by rw [Monic, leadingCoeff, hdeg_h, coeff_ofCoeffList, hmon]
  have hdvdG : h.map φ ∣ G.map φ := by
    rcases hv_span with ⟨c, hc⟩
    have hG_eq : G = ∑ i : Fin d, C (c i) *
        (if i.val < l then C ((p : ℤ) ^ k) * X ^ i.val else X ^ (i.val - l) * h) := by
      ext j
      rw [hG_coeff, show (∑ i : Fin d, C (c i) *
          (if i.val < l then C ((p : ℤ) ^ k) * X ^ i.val else X ^ (i.val - l) * h)).coeff j =
          ∑ i : Fin d, (C (c i) *
            (if i.val < l then C ((p : ℤ) ^ k) * X ^ i.val else X ^ (i.val - l) * h)).coeff j from
        map_sum (Polynomial.lcoeff ℤ j) _ _]
      by_cases hj : j < d
      · simp only [hj, ↓reduceDIte]
        rw [hc ⟨j, hj⟩]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [coeff_C_mul]
        congr 1
        by_cases hil : i.val < l
        · simp only [hil, ↓reduceIte, b0Entry_of_lt hil, coeff_C_mul, coeff_X_pow]
          by_cases hij : i.val = j
          · subst hij; simp
          · have hji : j ≠ i.val := fun h ↦ hij h.symm
            simp [hij, hji]
        · simp only [hil, ↓reduceIte, b0Entry_of_ge (Nat.le_of_not_lt hil), coeff_X_pow_mul']
          by_cases hle : i.val - l ≤ j
          · simp only [hle, ↓reduceIte, h, coeff_ofCoeffList]
          · simp only [hle, ↓reduceIte]
      · simp only [hj, ↓reduceDIte]
        symm
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [coeff_C_mul]
        suffices
            (if i.val < l then C ((p : ℤ) ^ k) * X ^ i.val else X ^ (i.val - l) * h).coeff j =
              0 by
          rw [this, mul_zero]
        by_cases hil : i.val < l
        · simp only [hil, ↓reduceIte, coeff_C_mul, coeff_X_pow]
          have hne : j ≠ i.val := by omega
          simp [hne]
        · simp only [hil, ↓reduceIte, coeff_X_pow_mul']
          split_ifs with hle
          · exact coeff_ofCoeffList_eq_zero_of_le hk (by omega)
          · rfl
    rw [hG_eq, Polynomial.map_sum]
    refine Finset.dvd_sum fun i _ ↦ ?_
    rw [Polynomial.map_mul]
    refine dvd_mul_of_dvd_right ?_ _
    by_cases hil : i.val < l
    · simp only [hil, ↓reduceIte, Polynomial.map_mul, Polynomial.map_C]
      have h0 : φ ((p : ℤ) ^ k) = 0 := by
        rw [show ((p : ℤ) ^ k) = ((p ^ k : ℕ) : ℤ) by push_cast; rfl, map_natCast,
          ZMod.natCast_self]
      rw [h0, C_0, zero_mul]
      exact dvd_zero _
    · simp only [hil, ↓reduceIte, Polynomial.map_mul]
      exact dvd_mul_left _ _
  have hpk_dvd_R : (p : ℤ) ^ k ∣ R := by
    obtain ⟨a, b, _, _, hab⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant P G
      (le_of_eq hP_deg) le_rfl (Or.inl (by omega))
    have hmap := congrArg (Polynomial.map φ) hab
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at hmap
    have hdvdC : h.map φ ∣ C (φ R) := by
      rw [← hmap]
      exact dvd_add (dvd_mul_of_dvd_left hdvdP _) (dvd_mul_of_dvd_left hdvdG _)
    rcases hdvdC with ⟨u, hu⟩
    have hu0 : u = 0 := by
      by_contra hne
      have hmon_bar : (h.map φ).Monic := hmon_h.map φ
      have hdeg_bar : (h.map φ).natDegree = l := by rw [hmon_h.natDegree_map, hdeg_h]
      have hdegC := congrArg Polynomial.natDegree hu
      rw [natDegree_C, hmon_bar.natDegree_mul' hne, hdeg_bar] at hdegC
      omega
    rw [hu0, mul_zero] at hu
    have hφR : φ R = 0 := by
      have hc := congrArg (fun F : (ZMod (p ^ k))[X] ↦ F.coeff 0) hu
      simpa using hc
    have hdvd_nat := (ZMod.intCast_zmod_eq_zero_iff_dvd R (p ^ k)).mp hφR
    simpa [Nat.cast_pow] using hdvd_nat
  have hpk_le_R : p ^ k ≤ R.natAbs := by
    have hdvd_nat : p ^ k ∣ R.natAbs := Int.natCast_dvd.mp (by rw [Nat.cast_pow]; exact hpk_dvd_R)
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hR_ne) hdvd_nat
  by_contra hle
  push Not at hle
  set K : ℕ := 2 ^ d * (H + 1) ^ d
  have hH_pos : 1 ≤ heightBound cs := by
    rw [heightBound_def]
    have : 0 ≤ (cs.map fun z ↦ (z.natAbs : ℤ)).sum :=
      List.sum_nonneg fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact Nat.cast_nonneg _
    omega
  have hH_toNat : (H : ℤ) = heightBound cs := Int.toNat_of_nonneg (by omega)
  have hP_entry : ∀ i, (P.coeff i).natAbs ≤ K := fun i ↦ by
    have hPi : (P.coeff i).natAbs ≤ H := by
      rw [coeff_ofCoeffList]
      by_cases hi : i < cs.length
      · have hle' : ((cs.getD i 0).natAbs : ℤ) ≤ (cs.map fun z ↦ (z.natAbs : ℤ)).sum :=
          List.single_le_sum (fun x hx ↦ by
            rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact Nat.cast_nonneg _) _
            (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
                exact List.mem_map.mpr ⟨cs[i], List.getElem_mem hi, rfl⟩)
        have : heightBound cs = (cs.map fun z ↦ (z.natAbs : ℤ)).sum + 1 := rfl
        omega
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
          Option.getD_none]
        simp
    have hH_le : H ≤ (H + 1) ^ d :=
      (Nat.le_succ H).trans (Nat.le_self_pow (by omega) (H + 1))
    exact hPi.trans (hH_le.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  have hG_entry : ∀ i, (G.coeff i).natAbs ≤ K := fun i ↦ by
    rw [hG_coeff]
    split_ifs with hi
    · have hsq_le : ((v ⟨i, hi⟩) ^ 2 : ℤ) ≤
          (2 : ℤ) ^ d * (heightBound cs + 1) ^ (2 * d) := by
        have h1 : (v ⟨i, hi⟩) ^ 2 ≤ ∑ j : Fin d, (v j) ^ 2 :=
          Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ _)
        exact h1.trans hle
      have hsq_nat : (v ⟨i, hi⟩).natAbs ^ 2 ≤ 2 ^ d * (H + 1) ^ (2 * d) := by
        have hcast :
            ((v ⟨i, hi⟩).natAbs ^ 2 : ℤ) ≤ ((2 ^ d * (H + 1) ^ (2 * d) : ℕ) : ℤ) := by
          push_cast [hH_toNat]
          simpa only [sq_abs] using hsq_le
        exact_mod_cast hcast
      have hK_sq : 2 ^ d * (H + 1) ^ (2 * d) ≤ K ^ 2 := by
        have h1 : K ^ 2 = 2 ^ (2 * d) * (H + 1) ^ (2 * d) := by
          simp only [K, mul_pow, ← pow_mul]; ring
        rw [h1]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (hsq_nat.trans hK_sq)
    · simp
  have hR_ub : R.natAbs ≤ (d + G.natDegree).factorial * K ^ (d + G.natDegree) := by
    refine natAbs_det_le_fin (Polynomial.sylvester P G d G.natDegree) K fun i j ↦ ?_
    unfold Polynomial.sylvester
    simp only [Matrix.of_apply]
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [Fin.addCases_left]
      split_ifs
      · exact hG_entry _
      · simp
    | right j₁ =>
      simp only [Fin.addCases_right]
      split_ifs
      · exact hP_entry _
      · simp
  have hdg : d + G.natDegree ≤ 2 * B := by omega
  have h2B := two_mul_le_two_pow hB2
  have hfac : (d + G.natDegree).factorial ≤ 2 ^ (2 * B ^ 2) := by
    calc (d + G.natDegree).factorial
        ≤ (d + G.natDegree) ^ (d + G.natDegree) := Nat.factorial_le_pow _
      _ ≤ (2 * B) ^ (2 * B) := (Nat.pow_le_pow_left hdg _).trans
          (Nat.pow_le_pow_right (by omega) hdg)
      _ ≤ (2 ^ B) ^ (2 * B) := Nat.pow_le_pow_left h2B _
      _ = 2 ^ (2 * B ^ 2) := by rw [← pow_mul]; congr 1; ring
  have hH_ub : H + 1 ≤ 2 ^ (2 * B) := heightBound_succ_le_two_pow h2
  have hK_ub : K ≤ 2 ^ (3 * B ^ 2) := by
    calc K = 2 ^ d * (H + 1) ^ d := rfl
      _ ≤ 2 ^ B * (2 ^ (2 * B)) ^ B :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
            ((Nat.pow_le_pow_left hH_ub _).trans (Nat.pow_le_pow_right (by positivity) (by omega)))
      _ = 2 ^ (B + 2 * B ^ 2) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ (3 * B ^ 2) := Nat.pow_le_pow_right (by decide) (by nlinarith)
  have hK_pow : K ^ (d + G.natDegree) ≤ 2 ^ (6 * B ^ 3) := by
    calc K ^ (d + G.natDegree)
        ≤ (2 ^ (3 * B ^ 2)) ^ (2 * B) :=
          (Nat.pow_le_pow_left hK_ub _).trans (Nat.pow_le_pow_right (by positivity) hdg)
      _ = 2 ^ (6 * B ^ 3) := by rw [← pow_mul]; congr 1; ring
  have hR_lt : R.natAbs < 2 ^ k := by
    calc R.natAbs ≤ (d + G.natDegree).factorial * K ^ (d + G.natDegree) := hR_ub
      _ ≤ 2 ^ (2 * B ^ 2) * 2 ^ (6 * B ^ 3) := Nat.mul_le_mul hfac hK_pow
      _ = 2 ^ (6 * B ^ 3 + 2 * B ^ 2) := by rw [← pow_add]; congr 1; ring
      _ < 2 ^ k := Nat.pow_lt_pow_right (by decide) (by omega)
  have h2k_le_pk : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
  omega

/-! ### LLL Lattice Witness Construction -/

private lemma exists_lattice_witness {d l : ℕ} {pk Msq : ℤ} {hk : List ℤ}
    (hl1 : 1 ≤ l) (hld : l < d) (hpk2 : 2 ≤ pk) (hMsq1 : 1 ≤ Msq)
    (hhkLen : hk.length = l + 1) (hmon : hk.getD l 0 = 1)
    (hhkB : ∀ i < l, 0 ≤ hk.getD i 0 ∧ hk.getD i 0 < pk)
    (hshort : ∀ v : Fin d → ℤ, (∃ j, v j ≠ 0) →
      (∃ c : Fin d → ℤ, ∀ j, v j = ∑ i : Fin d, c i * b0Entry l pk hk i.val j.val) →
      (2 : ℤ) ^ d * Msq < ∑ j : Fin d, (v j) ^ 2) :
    let PK := pk.natAbs
    ∃ lat : LatticePart,
      checkLattice d l pk Msq hk lat = true ∧
      lat.1.length = d ∧ lat.2.1.length = d ∧ lat.2.2.length = d ∧
      (∀ row ∈ lat.1, row.length = d ∧ ∀ z ∈ row, z.natAbs ≤ d * PK ^ l) ∧
      (∀ row ∈ lat.2.1, row.length = d ∧
        ∀ z ∈ row, z.natAbs ≤ d * PK * d.factorial * (d * PK ^ l) ^ d) ∧
      (∀ row ∈ lat.2.2, row.length = d ∧
        ∀ z ∈ row, z.natAbs ≤
          (d + 1) * d * d.factorial * (d ^ 3 * PK ^ (2 * l)) ^ (d + 1) * (d * PK ^ l)) := by
  intro PK
  have hPK_eq : (PK : ℤ) = pk := Int.natAbs_of_nonneg (by omega)
  have hPK_ge2 : 2 ≤ PK := by omega
  have hd_pos : 1 ≤ d := by omega
  set B0mat : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i j ↦ b0Entry l pk hk i.val j.val
  have hB0_lower : B0mat.IsLowerTriangular := fun i j (hij : i < j) ↦ by
    simp only [B0mat, Matrix.of_apply, b0Entry_def]
    by_cases hil : i.val < l
    · have hne : i.val ≠ j.val := ne_of_lt hij
      simp [hil, hne]
    · simp only [hil, ↓reduceIte]
      split_ifs with hle
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      · rfl
  have hB0_det : B0mat.det = pk ^ l := by
    rw [Matrix.det_of_isLowerTriangular _ hB0_lower]
    have hdiag : ∀ i : Fin d, B0mat i i = if i.val < l then pk else 1 := fun i ↦ by
      simp only [B0mat, Matrix.of_apply, b0Entry_def]
      by_cases hil : i.val < l
      · simp [hil]
      · have hle : i.val - l ≤ i.val := by omega
        have hsub : i.val - (i.val - l) = l := by omega
        simp only [hil, ↓reduceIte, hle, hsub]
        exact hmon
    simp_rw [hdiag]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 1
    have hcard : (Finset.univ.filter fun x : Fin d ↦ x.val < l).card = l := by
      have heq : (Finset.univ.filter fun x : Fin d ↦ x.val < l) =
          (Finset.range l).attach.image fun x ↦
            ⟨x.val, by have := Finset.mem_range.mp x.property; omega⟩ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun h ↦ ⟨x.val, h, Fin.ext rfl⟩,
          fun ⟨a, ha, hax⟩ ↦ by cases hax; exact ha⟩
      rw [heq, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        exact Subtype.ext (congrArg Fin.val hab)
    exact hcard
  have hB0_det_ne : B0mat.det ≠ 0 := by
    rw [hB0_det]; exact pow_ne_zero l (by omega)
  set B0col : Matrix (Fin d) (Fin d) ℤ := B0matᵀ
  have hB0_LI : LinearIndependent ℝ B0col.colVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul : ((Int.castRingHom ℝ).mapMatrix B0col) *ᵥ c = 0 := by
      ext i
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) hc
      simpa [Matrix.mulVec, dotProduct, Matrix.colVec, mul_comm] using hi
    have hdet_ne : ((Int.castRingHom ℝ).mapMatrix B0col).det ≠ 0 := by
      rw [← RingHom.map_det, Matrix.det_transpose, eq_intCast]
      exact_mod_cast hB0_det_ne
    have hzero := congrArg (((Int.castRingHom ℝ).mapMatrix B0col).adjugate *ᵥ ·) hmul
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hzero
    intro j
    have hj := congrFun hzero j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
    exact (mul_eq_zero.mp hj).resolve_left hdet_ne
  obtain ⟨U, hred⟩ := Matrix.exists_gl_isLovaszReduced B0col hB0_LI (by norm_num : (3 / 4 : ℝ) < 1)
  set Bcol : Matrix (Fin d) (Fin d) ℤ := B0col * (U : Matrix (Fin d) (Fin d) ℤ)
  have hLI : LinearIndependent ℝ Bcol.colVec := Matrix.linearIndependent_colVec_mul_gl hB0_LI U
  set Bmat : Matrix (Fin d) (Fin d) ℤ := Bcolᵀ
  set Vmat : Matrix (Fin d) (Fin d) ℤ := ((U⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ)ᵀ
  have hVB : Vmat * Bmat = B0mat := by
    simp only [Vmat, Bmat, Bcol, B0col, ← Matrix.transpose_mul, Matrix.mul_assoc,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one, Matrix.transpose_transpose]
  have hU_det_sq : (U : Matrix (Fin d) (Fin d) ℤ).det ^ 2 = 1 := by
    have h1 : (U : Matrix (Fin d) (Fin d) ℤ).det *
        ((U⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h1 with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have hBdet_sq : Bmat.det ^ 2 = pk ^ (2 * l) := by
    rw [show Bmat.det = B0mat.det * (U : Matrix (Fin d) (Fin d) ℤ).det by
      simp [Bmat, Bcol, B0col, Matrix.det_transpose, Matrix.det_mul, mul_comm],
      mul_pow, hU_det_sq, mul_one, hB0_det, ← pow_mul, mul_comm l 2]
  have hBdet_ne : Bmat.det ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by decide)] at hBdet_sq
    exact pow_ne_zero (2 * l) (by omega) hBdet_sq.symm
  let toEuc (v : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦ (v j : ℝ)
  have htoEuc_row (i : Fin d) : toEuc (Bmat i) = Bcol.colVec i := rfl
  have hinner_toEuc (u v : Fin d → ℤ) :
      ⟪toEuc u, toEuc v⟫_ℝ = ((dotProduct u v : ℤ) : ℝ) := by
    simp [toEuc, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hnorm_sq_toEuc (u : Fin d → ℤ) :
      ‖toEuc u‖ ^ 2 = ((dotProduct u u : ℤ) : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, hinner_toEuc]
  -- First vector `Bmat 0` is nonzero and in the Hensel lattice, hence `2^d * Msq < ‖b_0‖^2`
  let i0 : Fin d := ⟨0, hd_pos⟩
  have hb0_ne : ∃ j : Fin d, Bmat i0 j ≠ 0 := by
    by_contra h0
    push Not at h0
    have hreal0 : Bcol.colVec i0 = 0 := by
      ext j; simp [show Bcol j i0 = Bmat i0 j from rfl, h0 j]
    exact hLI.ne_zero i0 hreal0
  have hb0_span : ∃ c : Fin d → ℤ, ∀ j,
      Bmat i0 j = ∑ r : Fin d, c r * b0Entry l pk hk r.val j.val := by
    refine ⟨fun r ↦ (U : Matrix (Fin d) (Fin d) ℤ) r i0, fun j ↦ ?_⟩
    simp only [Bmat, Bcol, B0col, Matrix.transpose_apply, Matrix.mul_apply, B0mat, Matrix.of_apply]
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  have hb0_norm : (2 : ℤ) ^ d * Msq < ∑ j : Fin d, (Bmat i0 j) ^ 2 :=
    hshort (Bmat i0) hb0_ne hb0_span
  have hgs_gt_Msq :
      ∀ i : Fin d, (Msq : ℝ) < ‖ZLattice.gsoVec Bcol.colVec i‖ ^ 2 := fun i ↦ by
    have hchain := hred.gsoVec_norm_sq_le_pow (by norm_num : (1 : ℝ) / 4 < 3 / 4)
      (show i0 ≤ i from Nat.zero_le i.val)
    rw [ZLattice.lovaszApproxBase_three_fourths,
      show i.val - i0.val = i.val by simp [i0],
      show ZLattice.gsoVec Bcol.colVec i0 = Bcol.colVec i0 from
        ZLattice.gsoVec_zero hd_pos] at hchain
    have hb0_eq :
        ‖Bcol.colVec i0‖ ^ 2 = ((∑ j : Fin d, (Bmat i0 j) ^ 2 : ℤ) : ℝ) := by
      rw [← htoEuc_row i0, hnorm_sq_toEuc]; simp [dotProduct, sq]
    rw [hb0_eq] at hchain
    have hb0_real :
        (2 : ℝ) ^ d * (Msq : ℝ) < ((∑ j : Fin d, (Bmat i0 j) ^ 2 : ℤ) : ℝ) := by
      exact_mod_cast hb0_norm
    have h2i_le : (2 : ℝ) ^ i.val ≤ (2 : ℝ) ^ d :=
      pow_le_pow_right₀ (by norm_num) (le_of_lt i.isLt)
    have hgs_nn : 0 ≤ ‖ZLattice.gsoVec Bcol.colVec i‖ ^ 2 := sq_nonneg _
    have hmul :
        (2 : ℝ) ^ d * (Msq : ℝ) < (2 : ℝ) ^ d * ‖ZLattice.gsoVec Bcol.colVec i‖ ^ 2 :=
      hb0_real.trans_le (hchain.trans (mul_le_mul_of_nonneg_right h2i_le hgs_nn))
    exact lt_of_mul_lt_mul_left hmul (by positivity)
  have hgs_ge1 :
      ∀ i : Fin d, (1 : ℝ) ≤ ‖ZLattice.gsoVec Bcol.colVec i‖ ^ 2 := fun i ↦ by
    have : (1 : ℝ) ≤ (Msq : ℝ) := by exact_mod_cast hMsq1
    exact this.trans (hgs_gt_Msq i).le
  have hprod_gs :
      ∏ i : Fin d, ‖ZLattice.gsoVec Bcol.colVec i‖ ^ 2 = (pk : ℝ) ^ (2 * l) := by
    have hdet := Matrix.det_gramPrefix_eq_prod_gsoVec_norm_sq Bcol d le_rfl
    have hgp : Matrix.gramPrefix Bcol d le_rfl = Bcolᵀ * Bcol := by
      ext r s; simp [Matrix.gramPrefix, Matrix.mul_apply]
    rw [hgp, Matrix.det_mul, Matrix.det_transpose, ← sq] at hdet
    have hdet' : ((Bmat.det ^ 2 : ℤ) : ℝ) = ∏ j : Fin d, ‖ZLattice.gsoVec Bcol.colVec j‖ ^ 2 := by
      simpa [Bmat] using hdet
    rw [hBdet_sq] at hdet'
    simpa using hdet'.symm
  have hgs_ub :
      ∀ i : Fin d, ‖ZLattice.gsoVec Bcol.colVec i‖ ^ 2 ≤ (pk : ℝ) ^ (2 * l) := fun i ↦ by
    rw [← hprod_gs, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hprod_ge1 :
        (1 : ℝ) ≤ ∏ j ∈ Finset.univ.erase i, ‖ZLattice.gsoVec Bcol.colVec j‖ ^ 2 := by
      induction (Finset.univ.erase i) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        exact one_le_mul_of_one_le_of_one_le (hgs_ge1 a) ih
    exact le_mul_of_one_le_right (sq_nonneg _) hprod_ge1
  -- Norm bound on each row of `Bmat`
  have hB_row_sq : ∀ i : Fin d, ((dotProduct (Bmat i) (Bmat i) : ℤ) : ℝ) ≤
      (d : ℝ) * (pk : ℝ) ^ (2 * l) := fun i ↦ by
    rw [← hnorm_sq_toEuc, htoEuc_row i]
    have hdecomp := ZLattice.eq_gsoVec_add_sum Bcol.colVec i
    have hnorm_eq : ‖Bcol.colVec i‖ ^ 2 =
        ‖ZLattice.gsoVec Bcol.colVec i‖ ^ 2 +
          ∑ j ∈ Finset.Iio i,
            ZLattice.gsoMu Bcol.colVec i j ^ 2 *
              ‖ZLattice.gsoVec Bcol.colVec j‖ ^ 2 := by
      have horth : ⟪ZLattice.gsoVec Bcol.colVec i,
          ∑ j ∈ Finset.Iio i,
            ZLattice.gsoMu Bcol.colVec i j • ZLattice.gsoVec Bcol.colVec j⟫_ℝ = 0 := by
        rw [inner_sum]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [inner_smul_right, ZLattice.gsoVec_orthogonal Bcol.colVec
          (ne_of_gt (Finset.mem_Iio.mp hj)), mul_zero]
      rw [hdecomp, norm_add_sq_real, horth, mul_zero, add_zero]
      congr 1
      have hsum_sq : ∀ s : Finset (Fin d),
          (∀ a ∈ s, ∀ b ∈ s, a ≠ b →
            ⟪ZLattice.gsoMu Bcol.colVec i a • ZLattice.gsoVec Bcol.colVec a,
              ZLattice.gsoMu Bcol.colVec i b • ZLattice.gsoVec Bcol.colVec b⟫_ℝ = 0) →
          ‖∑ j ∈ s, ZLattice.gsoMu Bcol.colVec i j • ZLattice.gsoVec Bcol.colVec j‖ ^ 2 =
            ∑ j ∈ s, ‖ZLattice.gsoMu Bcol.colVec i j •
              ZLattice.gsoVec Bcol.colVec j‖ ^ 2 := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq_real]
          have hia : ⟪ZLattice.gsoMu Bcol.colVec i a • ZLattice.gsoVec Bcol.colVec a,
              ∑ j ∈ s, ZLattice.gsoMu Bcol.colVec i j •
                ZLattice.gsoVec Bcol.colVec j⟫_ℝ = 0 := by
            rw [inner_sum]
            refine Finset.sum_eq_zero fun b hb ↦ hs a (Finset.mem_insert_self a s) b
              (Finset.mem_insert_of_mem hb) (fun h ↦ ha (h ▸ hb))
          rw [hia, mul_zero, add_zero, ih fun x hx y hy hxy ↦
            hs x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy]
      rw [hsum_sq (Finset.Iio i) fun a _ b _ hab ↦ by
        rw [inner_smul_left, inner_smul_right, ZLattice.gsoVec_orthogonal Bcol.colVec hab,
          mul_zero, mul_zero]]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hnorm_eq]
    have hsum_le : ∑ j ∈ Finset.Iio i,
          ZLattice.gsoMu Bcol.colVec i j ^ 2 *
            ‖ZLattice.gsoVec Bcol.colVec j‖ ^ 2 ≤
        ∑ _j ∈ Finset.Iio i, (pk : ℝ) ^ (2 * l) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hμ := hred.1 i j (Finset.mem_Iio.mp hj)
      have hμ2 : ZLattice.gsoMu Bcol.colVec i j ^ 2 ≤ 1 := by
        nlinarith [sq_abs (ZLattice.gsoMu Bcol.colVec i j),
          abs_nonneg (ZLattice.gsoMu Bcol.colVec i j)]
      calc ZLattice.gsoMu Bcol.colVec i j ^ 2 *
              ‖ZLattice.gsoVec Bcol.colVec j‖ ^ 2
          ≤ 1 * (pk : ℝ) ^ (2 * l) := mul_le_mul hμ2 (hgs_ub j) (sq_nonneg _) zero_le_one
        _ = (pk : ℝ) ^ (2 * l) := one_mul _
    have hcard_le : ((Finset.Iio i).card : ℝ) + 1 ≤ (d : ℝ) := by
      have h1 : (Finset.Iio i).card < d := by rw [Fin.card_Iio]; exact i.isLt
      exact_mod_cast h1
    calc ‖ZLattice.gsoVec Bcol.colVec i‖ ^ 2 +
            ∑ j ∈ Finset.Iio i,
              ZLattice.gsoMu Bcol.colVec i j ^ 2 *
                ‖ZLattice.gsoVec Bcol.colVec j‖ ^ 2
        ≤ (pk : ℝ) ^ (2 * l) + ∑ _j ∈ Finset.Iio i, (pk : ℝ) ^ (2 * l) :=
          add_le_add (hgs_ub i) hsum_le
      _ = ((Finset.Iio i).card + 1 : ℝ) * (pk : ℝ) ^ (2 * l) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (d : ℝ) * (pk : ℝ) ^ (2 * l) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
  have hB_entry : ∀ i j : Fin d, (Bmat i j).natAbs ≤ d * PK ^ l := fun i j ↦ by
    have hsq_le : (Bmat i j) ^ 2 ≤ dotProduct (Bmat i) (Bmat i) := by
      simpa [dotProduct, sq] using
        Finset.single_le_sum (fun k _ ↦ sq_nonneg (Bmat i k)) (Finset.mem_univ j)
    have hsq_real : ((Bmat i j).natAbs ^ 2 : ℝ) ≤ (d : ℝ) * (PK : ℝ) ^ (2 * l) := by
      have h1 :
          ((Bmat i j).natAbs ^ 2 : ℝ) ≤ ((dotProduct (Bmat i) (Bmat i) : ℤ) : ℝ) := by
        have hz : (((Bmat i j).natAbs ^ 2 : ℕ) : ℤ) ≤ dotProduct (Bmat i) (Bmat i) := by
          simpa only [Nat.cast_pow, Int.natAbs_sq] using hsq_le
        have hr : ((((Bmat i j).natAbs ^ 2 : ℕ) : ℤ) : ℝ) ≤
            ((dotProduct (Bmat i) (Bmat i) : ℤ) : ℝ) := Int.cast_le.mpr hz
        simpa using hr
      have hPK_r : (PK : ℝ) = (pk : ℝ) := by exact_mod_cast hPK_eq
      exact h1.trans (by rw [hPK_r]; exact hB_row_sq i)
    have hsq_nat : (Bmat i j).natAbs ^ 2 ≤ (d * PK ^ l) ^ 2 := by
      have hcast : ((Bmat i j).natAbs ^ 2 : ℝ) ≤ (((d * PK ^ l) ^ 2 : ℕ) : ℝ) := by
        refine hsq_real.trans ?_
        push_cast
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
        rw [mul_pow, ← pow_mul, mul_comm l 2]
        nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) PK) (2 * l)]
      exact_mod_cast hcast
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq_nat
  -- Entry bound on `Vmat`
  have hB0_entry : ∀ i j : Fin d, (B0mat i j).natAbs ≤ PK := fun i j ↦ by
    simp only [B0mat, Matrix.of_apply, b0Entry_def]
    by_cases hil : i.val < l
    · simp only [hil, ↓reduceIte]
      split_ifs <;> simp [PK]
    · simp only [hil, ↓reduceIte]
      split_ifs with hle
      · by_cases hlt : j.val - (i.val - l) < l
        · obtain ⟨h0, hup⟩ := hhkB _ hlt
          omega
        · by_cases heq : j.val - (i.val - l) = l
          · rw [heq, hmon]; omega
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
            simp
      · simp
  have hV_entry : ∀ i j : Fin d,
      (Vmat i j).natAbs ≤ d * PK * d.factorial * (d * PK ^ l) ^ d := fun i j ↦ by
    have hmul_adj : Bmat.det • Vmat = B0mat * Bmat.adjugate := by
      calc Bmat.det • Vmat = Vmat * (Bmat.det • (1 : Matrix (Fin d) (Fin d) ℤ)) := by
            rw [Matrix.mul_smul, Matrix.mul_one]
        _ = Vmat * (Bmat * Bmat.adjugate) := by rw [Matrix.mul_adjugate]
        _ = B0mat * Bmat.adjugate := by rw [← Matrix.mul_assoc, hVB]
    have hdet_pos : 1 ≤ Bmat.det.natAbs := Int.natAbs_pos.mpr hBdet_ne
    have hij := congrArg (fun M : Matrix (Fin d) (Fin d) ℤ ↦ (M i j).natAbs) hmul_adj
    simp only [Matrix.smul_apply, smul_eq_mul, Int.natAbs_mul, Matrix.mul_apply] at hij
    have hK_ge1 : 1 ≤ d * PK ^ l := Nat.mul_pos hd_pos (pow_pos (by omega) l)
    calc (Vmat i j).natAbs
        ≤ Bmat.det.natAbs * (Vmat i j).natAbs := Nat.le_mul_of_pos_left _ hdet_pos
      _ = (∑ k : Fin d, B0mat i k * Bmat.adjugate k j).natAbs := hij
      _ ≤ ∑ k : Fin d, (B0mat i k * Bmat.adjugate k j).natAbs := natAbs_sum_le _ _
      _ ≤ ∑ _k : Fin d, PK * (d.factorial * (d * PK ^ l) ^ d) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [Int.natAbs_mul]
          exact Nat.mul_le_mul (hB0_entry i k) (natAbs_adjugate_le Bmat _ hK_ge1 hB_entry k j)
      _ = d * PK * d.factorial * (d * PK ^ l) ^ d := by simp [mul_assoc]
  -- Construct exact integer Gram–Schmidt multiples `Qfun i`
  let Gmat (i : Fin d) : Matrix (Fin i.val) (Fin i.val) ℤ :=
    Matrix.of fun r s ↦ dotProduct (Bmat ⟨r.val, by omega⟩) (Bmat ⟨s.val, by omega⟩)
  let Δ (i : Fin d) : ℤ := (Gmat i).det
  let wvec (i : Fin d) : Fin i.val → ℤ :=
    (Gmat i).adjugate *ᵥ fun r ↦ dotProduct (Bmat i) (Bmat ⟨r.val, by omega⟩)
  let Qfun (i : Fin d) (j : Fin d) : ℤ :=
    Δ i * Bmat i j - ∑ r : Fin i.val, wvec i r * Bmat ⟨r.val, by omega⟩ j
  have hΔ_ne : ∀ i : Fin d, Δ i ≠ 0 := fun i ↦ by
    have hgp : Gmat i = Matrix.gramPrefix Bcol i.val i.isLt.le := by
      ext r s; simp [Gmat, Matrix.gramPrefix, Matrix.mul_apply, dotProduct, Bmat]; rfl
    have hdet := Matrix.det_gramPrefix_eq_prod_gsoVec_norm_sq Bcol i.val i.isLt.le
    rw [← hgp] at hdet
    have hpos : (0 : ℝ) < (Δ i : ℝ) := by
      rw [show (Δ i : ℝ) = ((Gmat i).det : ℝ) from rfl, hdet]
      exact Finset.prod_pos fun j _ ↦ ZLattice.gsoVec_norm_sq_pos hLI _
    exact_mod_cast hpos.ne'
  have hQ_orth : ∀ (i : Fin d) (s : Fin d), s < i → dotProduct (Bmat s) (Qfun i) = 0 := by
    intro i s hsi
    let s' : Fin i.val := ⟨s.val, hsi⟩
    have hsum_eq : dotProduct (Bmat s) (Qfun i) =
        Δ i * dotProduct (Bmat s) (Bmat i) -
          ∑ r : Fin i.val, wvec i r * Gmat i s' r := by
      simp only [dotProduct, Qfun, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [Gmat, Matrix.of_apply, dotProduct, Finset.mul_sum, s']
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_eq]
    have hGw : ∑ r : Fin i.val, wvec i r * Gmat i s' r =
        Δ i * dotProduct (Bmat i) (Bmat s) := by
      have h1 : ∑ r : Fin i.val, wvec i r * Gmat i s' r = (Gmat i *ᵥ wvec i) s' := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
      rw [h1]
      simp only [wvec, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, Δ, s']
    rw [hGw, dotProduct_comm, sub_self]
  have hQ_eq_gs : ∀ i : Fin d,
      toEuc (Qfun i) = (Δ i : ℝ) • ZLattice.gsoVec Bcol.colVec i := fun i ↦ by
    have hΔr : (Δ i : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (hΔ_ne i)
    set v : EuclideanSpace ℝ (Fin d) := (Δ i : ℝ)⁻¹ • toEuc (Qfun i)
    have hv_eq : v = ZLattice.gsoVec Bcol.colVec i := by
      have hQ_lin : toEuc (Qfun i) =
          (Δ i : ℝ) • Bcol.colVec i -
            ∑ r : Fin i.val, (wvec i r : ℝ) • Bcol.colVec ⟨r.val, by omega⟩ := by
        ext j
        simp [toEuc, Qfun, Matrix.colVec, Finset.sum_apply, Bmat]
      have hsub : v - Bcol.colVec i =
          - ∑ r : Fin i.val,
            ((wvec i r : ℝ) / (Δ i : ℝ)) • Bcol.colVec ⟨r.val, by omega⟩ := by
        simp only [v, hQ_lin, smul_sub, smul_smul, inv_mul_cancel₀ hΔr, one_smul,
          sub_sub_cancel_left, Finset.smul_sum, div_eq_inv_mul]
      have hmem_v : v - Bcol.colVec i ∈ Submodule.span ℝ (Bcol.colVec '' Set.Iio i) := by
        rw [hsub]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ ?_)
        exact Submodule.subset_span ⟨⟨r.val, by omega⟩, Fin.mk_lt_mk.mpr r.isLt, rfl⟩
      have hmem_gs : Bcol.colVec i - ZLattice.gsoVec Bcol.colVec i ∈
          Submodule.span ℝ (Bcol.colVec '' Set.Iio i) := by
        rw [← InnerProductSpace.span_gramSchmidt_Iio ℝ Bcol.colVec i,
          ZLattice.eq_gsoVec_add_sum Bcol.colVec i, add_sub_cancel_left]
        refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩
      have hdiff_mem : v - ZLattice.gsoVec Bcol.colVec i ∈
          Submodule.span ℝ (Bcol.colVec '' Set.Iio i) := by
        rw [show v - ZLattice.gsoVec Bcol.colVec i =
            (v - Bcol.colVec i) + (Bcol.colVec i - ZLattice.gsoVec Bcol.colVec i) by abel]
        exact Submodule.add_mem _ hmem_v hmem_gs
      have horth_diff : ∀ w ∈ Submodule.span ℝ (Bcol.colVec '' Set.Iio i),
          ⟪w, v - ZLattice.gsoVec Bcol.colVec i⟫_ℝ = 0 := fun w hw ↦ by
        refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy ↦ by
            rw [inner_add_left, hx, hy, add_zero])
          (fun _ _ _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hw
        rintro _ ⟨s, hsi, rfl⟩
        rw [inner_sub_right]
        have h1 : ⟪Bcol.colVec s, v⟫_ℝ = 0 := by
          dsimp only [v]
          rw [inner_smul_right, ← htoEuc_row s, hinner_toEuc, hQ_orth i s hsi, Int.cast_zero,
            mul_zero]
        have h2 : ⟪Bcol.colVec s, ZLattice.gsoVec Bcol.colVec i⟫_ℝ = 0 := by
          rw [ZLattice.eq_gsoVec_add_sum Bcol.colVec s, inner_add_left,
            ZLattice.gsoVec_orthogonal Bcol.colVec hsi.ne, zero_add, sum_inner]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [inner_smul_left, ZLattice.gsoVec_orthogonal Bcol.colVec
            ((Finset.mem_Iio.mp hj).trans hsi).ne, mul_zero]
        rw [h1, h2, sub_self]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp (horth_diff _ hdiff_mem))
    rw [← hv_eq, smul_smul, mul_inv_cancel₀ hΔr, one_smul]
  have hQ_ineq : ∀ i : Fin d,
      Msq * dotProduct (Qfun i) (Qfun i) <
        dotProduct (Bmat i) (Qfun i) * dotProduct (Bmat i) (Qfun i) := fun i ↦ by
    have hΔr : (Δ i : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (hΔ_ne i)
    have hQQ : ((dotProduct (Qfun i) (Qfun i) : ℤ) : ℝ) =
        (Δ i : ℝ) ^ 2 * ‖ZLattice.gsoVec Bcol.colVec i‖ ^ 2 := by
      rw [← hnorm_sq_toEuc, hQ_eq_gs i, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hBQ : ((dotProduct (Bmat i) (Qfun i) : ℤ) : ℝ) =
        (Δ i : ℝ) * ‖ZLattice.gsoVec Bcol.colVec i‖ ^ 2 := by
      rw [← hinner_toEuc, htoEuc_row i, hQ_eq_gs i, inner_smul_right]
      have hbi : ⟪Bcol.colVec i, ZLattice.gsoVec Bcol.colVec i⟫_ℝ =
          ‖ZLattice.gsoVec Bcol.colVec i‖ ^ 2 := by
        rw [ZLattice.eq_gsoVec_add_sum Bcol.colVec i, inner_add_left, real_inner_self_eq_norm_sq,
          sum_inner]
        have hz : ∑ j ∈ Finset.Iio i,
            ⟪ZLattice.gsoMu Bcol.colVec i j • ZLattice.gsoVec Bcol.colVec j,
              ZLattice.gsoVec Bcol.colVec i⟫_ℝ = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            rw [inner_smul_left, ZLattice.gsoVec_orthogonal Bcol.colVec
              (Finset.mem_Iio.mp hj).ne, mul_zero]
        rw [hz, add_zero]
      rw [hbi]
    have hlt_real : (Msq : ℝ) * ((dotProduct (Qfun i) (Qfun i) : ℤ) : ℝ) <
        ((dotProduct (Bmat i) (Qfun i) : ℤ) : ℝ) *
          ((dotProduct (Bmat i) (Qfun i) : ℤ) : ℝ) := by
      rw [hQQ, hBQ]
      have hpos : 0 < (Δ i : ℝ) ^ 2 * ‖ZLattice.gsoVec Bcol.colVec i‖ ^ 2 :=
        mul_pos (sq_pos_of_ne_zero hΔr) (lt_of_lt_of_le (by norm_num) (hgs_ge1 i))
      have hlt := mul_lt_mul_of_pos_right (hgs_gt_Msq i) hpos
      linarith
    exact_mod_cast hlt_real
  -- Entry bound on `Qfun`
  have hG_entry : ∀ (i : Fin d) (r s : Fin i.val),
      (Gmat i r s).natAbs ≤ d ^ 3 * PK ^ (2 * l) := fun i r s ↦ by
    simp only [Gmat, Matrix.of_apply, dotProduct]
    calc (∑ j : Fin d, Bmat ⟨r.val, by omega⟩ j * Bmat ⟨s.val, by omega⟩ j).natAbs
        ≤ ∑ j : Fin d,
            (Bmat ⟨r.val, by omega⟩ j * Bmat ⟨s.val, by omega⟩ j).natAbs :=
          natAbs_sum_le _ _
      _ ≤ ∑ _j : Fin d, (d * PK ^ l) * (d * PK ^ l) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [Int.natAbs_mul]
          exact Nat.mul_le_mul (hB_entry ⟨r.val, by omega⟩ j) (hB_entry ⟨s.val, by omega⟩ j)
      _ = d ^ 3 * PK ^ (2 * l) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          rw [two_mul, pow_add]; ring
  have hdot_le : ∀ (a b : Fin d),
      (dotProduct (Bmat a) (Bmat b)).natAbs ≤ d ^ 3 * PK ^ (2 * l) := fun a b ↦ by
    simp only [dotProduct]
    calc (∑ j : Fin d, Bmat a j * Bmat b j).natAbs
        ≤ ∑ j : Fin d, (Bmat a j * Bmat b j).natAbs := natAbs_sum_le _ _
      _ ≤ ∑ _j : Fin d, (d * PK ^ l) * (d * PK ^ l) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [Int.natAbs_mul]
          exact Nat.mul_le_mul (hB_entry a j) (hB_entry b j)
      _ = d ^ 3 * PK ^ (2 * l) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          rw [two_mul, pow_add]; ring
  set Gbd : ℕ := d ^ 3 * PK ^ (2 * l)
  have hGbd_ge1 : 1 ≤ Gbd := Nat.mul_pos (pow_pos hd_pos 3) (pow_pos (by omega) _)
  have hΔ_ub : ∀ i : Fin d, (Δ i).natAbs ≤ d.factorial * Gbd ^ d := fun i ↦ by
    have h1 := natAbs_det_le_fin (Gmat i) Gbd (hG_entry i)
    exact h1.trans (Nat.mul_le_mul (Nat.factorial_le (le_of_lt i.isLt))
      (Nat.pow_le_pow_right hGbd_ge1 (le_of_lt i.isLt)))
  have hw_ub : ∀ (i : Fin d) (r : Fin i.val),
      (wvec i r).natAbs ≤ d * d.factorial * Gbd ^ (d + 1) := fun i r ↦ by
    simp only [wvec, Matrix.mulVec, dotProduct]
    calc (∑ s : Fin i.val, (Gmat i).adjugate r s *
            dotProduct (Bmat i) (Bmat ⟨s.val, by omega⟩)).natAbs
        ≤ ∑ s : Fin i.val, ((Gmat i).adjugate r s *
            dotProduct (Bmat i) (Bmat ⟨s.val, by omega⟩)).natAbs :=
          natAbs_sum_le _ _
      _ ≤ ∑ _s : Fin i.val, (d.factorial * Gbd ^ d) * Gbd := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          rw [Int.natAbs_mul]
          have hadj := (natAbs_adjugate_le (Gmat i) Gbd hGbd_ge1 (hG_entry i) r s).trans
            (Nat.mul_le_mul (Nat.factorial_le (le_of_lt i.isLt))
              (Nat.pow_le_pow_right hGbd_ge1 (le_of_lt i.isLt)))
          exact Nat.mul_le_mul hadj (hdot_le i ⟨s.val, by omega⟩)
      _ = i.val * (d.factorial * Gbd ^ d * Gbd) := by simp
      _ ≤ d * (d.factorial * Gbd ^ d * Gbd) := Nat.mul_le_mul_right _ (le_of_lt i.isLt)
      _ = d * d.factorial * Gbd ^ (d + 1) := by rw [pow_succ]; ring
  have hQ_entry : ∀ i j : Fin d,
      (Qfun i j).natAbs ≤
        (d + 1) * d * d.factorial * Gbd ^ (d + 1) * (d * PK ^ l) := fun i j ↦ by
    have h1 : (Δ i * Bmat i j).natAbs ≤
        d * d.factorial * Gbd ^ (d + 1) * (d * PK ^ l) := by
      rw [Int.natAbs_mul]
      have hΔ1 : (Δ i).natAbs ≤ d * d.factorial * Gbd ^ (d + 1) := by
        calc (Δ i).natAbs ≤ d.factorial * Gbd ^ d := hΔ_ub i
          _ ≤ d * d.factorial * Gbd ^ d :=
              Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hd_pos)
          _ ≤ d * d.factorial * Gbd ^ d * Gbd := Nat.le_mul_of_pos_right _ hGbd_ge1
          _ = d * d.factorial * Gbd ^ (d + 1) := by rw [pow_succ]; ring
      exact Nat.mul_le_mul hΔ1 (hB_entry i j)
    have h2 : (∑ r : Fin i.val, wvec i r * Bmat ⟨r.val, by omega⟩ j).natAbs ≤
        d * (d * d.factorial * Gbd ^ (d + 1) * (d * PK ^ l)) := by
      calc (∑ r : Fin i.val, wvec i r * Bmat ⟨r.val, by omega⟩ j).natAbs
          ≤ ∑ r : Fin i.val, (wvec i r * Bmat ⟨r.val, by omega⟩ j).natAbs :=
            natAbs_sum_le _ _
        _ ≤ ∑ _r : Fin i.val, (d * d.factorial * Gbd ^ (d + 1)) * (d * PK ^ l) := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            rw [Int.natAbs_mul]
            exact Nat.mul_le_mul (hw_ub i r) (hB_entry ⟨r.val, by omega⟩ j)
        _ = i.val * (d * d.factorial * Gbd ^ (d + 1) * (d * PK ^ l)) := by simp
        _ ≤ d * (d * d.factorial * Gbd ^ (d + 1) * (d * PK ^ l)) :=
            Nat.mul_le_mul_right _ (le_of_lt i.isLt)
    calc (Qfun i j).natAbs
        ≤ (Δ i * Bmat i j).natAbs +
            (∑ r : Fin i.val, wvec i r * Bmat ⟨r.val, by omega⟩ j).natAbs :=
          Int.natAbs_sub_le _ _
      _ ≤ d * d.factorial * Gbd ^ (d + 1) * (d * PK ^ l) +
            d * (d * d.factorial * Gbd ^ (d + 1) * (d * PK ^ l)) := Nat.add_le_add h1 h2
      _ = (d + 1) * d * d.factorial * Gbd ^ (d + 1) * (d * PK ^ l) := by ring
  -- Convert `Bmat`, `Vmat`, `Qfun` to `List (List ℤ)` and verify `checkLattice`
  let Blist : List (List ℤ) :=
    (List.range d).map fun i ↦ (List.range d).map fun j ↦
      if hi : i < d then if hj : j < d then Bmat ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0
  let Vlist : List (List ℤ) :=
    (List.range d).map fun i ↦ (List.range d).map fun j ↦
      if hi : i < d then if hj : j < d then Vmat ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0
  let Qlist : List (List ℤ) :=
    (List.range d).map fun i ↦ (List.range d).map fun j ↦
      if hi : i < d then if hj : j < d then Qfun ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0
  have hB_get : ∀ (i j : ℕ) (hi : i < d) (hj : j < d),
      (Blist.getD i []).getD j 0 = Bmat ⟨i, hi⟩ ⟨j, hj⟩ := fun i j hi hj ↦ by
    simp [Blist, List.getD_eq_getElem?_getD, hi, hj]
  have hV_get : ∀ (i j : ℕ) (hi : i < d) (hj : j < d),
      (Vlist.getD i []).getD j 0 = Vmat ⟨i, hi⟩ ⟨j, hj⟩ := fun i j hi hj ↦ by
    simp [Vlist, List.getD_eq_getElem?_getD, hi, hj]
  have hQ_get : ∀ (i j : ℕ) (hi : i < d) (hj : j < d),
      (Qlist.getD i []).getD j 0 = Qfun ⟨i, hi⟩ ⟨j, hj⟩ := fun i j hi hj ↦ by
    simp [Qlist, List.getD_eq_getElem?_getD, hi, hj]
  have hB_rowlen : ∀ i < d, (Blist.getD i []).length = d := fun i hi ↦ by
    simp [Blist, List.getD_eq_getElem?_getD, hi]
  have hV_rowlen : ∀ i < d, (Vlist.getD i []).length = d := fun i hi ↦ by
    simp [Vlist, List.getD_eq_getElem?_getD, hi]
  have hQ_rowlen : ∀ i < d, (Qlist.getD i []).length = d := fun i hi ↦ by
    simp [Qlist, List.getD_eq_getElem?_getD, hi]
  have hchk : checkLattice d l pk Msq hk (Blist, Vlist, Qlist) = true := by
    rw [checkLattice_def]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨by simp [Blist], by simp [Vlist]⟩, by simp [Qlist]⟩,
      ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro row hrow; rcases List.mem_map.mp hrow with ⟨_, _, rfl⟩; simp
    · intro row hrow; rcases List.mem_map.mp hrow with ⟨_, _, rfl⟩; simp
    · intro row hrow; rcases List.mem_map.mp hrow with ⟨_, _, rfl⟩; simp
    · intro i hi j hj
      rw [dotProd_eq_sum, hV_rowlen i hi, ← Fin.sum_univ_eq_sum_range]
      have hsum : ∑ r : Fin d, (Vlist.getD i []).getD r.val 0 *
            (Blist.map fun row ↦ row.getD j 0).getD r.val 0 =
          ∑ r : Fin d, Vmat ⟨i, hi⟩ r * Bmat r ⟨j, hj⟩ := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hV_get i r.val hi r.isLt]
        congr 1
        have hcol : (Blist.map fun row ↦ row.getD j 0).getD r.val 0 =
            (Blist.getD r.val []).getD j 0 := by
          have hlen : r.val < Blist.length := by simp [Blist]
          have h1 : (Blist.map fun row ↦ row.getD j 0).getD r.val 0 =
              Blist[r.val].getD j 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen,
              Option.map_some, Option.getD_some]
          have h2 : Blist.getD r.val [] = Blist[r.val] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
          rw [h1, h2]
        rw [hcol, hB_get r.val j r.isLt hj]
      rw [hsum]
      have := congrArg (fun M : Matrix (Fin d) (Fin d) ℤ ↦ M ⟨i, hi⟩ ⟨j, hj⟩) hVB
      simpa [Matrix.mul_apply, B0mat] using this
    · intro i hi j hj
      rw [dotProd_eq_sum, hB_rowlen j (by omega), ← Fin.sum_univ_eq_sum_range]
      have hsum : ∑ c : Fin d, (Blist.getD j []).getD c.val 0 * (Qlist.getD i []).getD c.val 0 =
          dotProduct (Bmat ⟨j, by omega⟩) (Qfun ⟨i, hi⟩) := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [hB_get j c.val (by omega) c.isLt, hQ_get i c.val hi c.isLt]
      rw [hsum]
      exact hQ_orth ⟨i, hi⟩ ⟨j, by omega⟩ (Fin.mk_lt_mk.mpr hj)
    · intro i hi
      have hdq : dotProd (Qlist.getD i []) (Qlist.getD i []) =
          dotProduct (Qfun ⟨i, hi⟩) (Qfun ⟨i, hi⟩) := by
        rw [dotProd_eq_sum, hQ_rowlen i hi, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [hQ_get i c.val hi c.isLt]
      have hdbq : dotProd (Blist.getD i []) (Qlist.getD i []) =
          dotProduct (Bmat ⟨i, hi⟩) (Qfun ⟨i, hi⟩) := by
        rw [dotProd_eq_sum, hB_rowlen i hi, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [hB_get i c.val hi c.isLt, hQ_get i c.val hi c.isLt]
      rw [hdq, hdbq]
      exact hQ_ineq ⟨i, hi⟩
  refine ⟨(Blist, Vlist, Qlist), hchk, by simp [Blist], by simp [Vlist], by simp [Qlist],
    ?_, ?_, ?_⟩
  · intro row hrow
    rcases List.mem_map.mp hrow with ⟨i, hi, rfl⟩
    refine ⟨by simp, fun z hz ↦ ?_⟩
    rcases List.mem_map.mp hz with ⟨j, hj, rfl⟩
    simp only [List.mem_range.mp hi, List.mem_range.mp hj, ↓reduceDIte]
    exact hB_entry ⟨i, List.mem_range.mp hi⟩ ⟨j, List.mem_range.mp hj⟩
  · intro row hrow
    rcases List.mem_map.mp hrow with ⟨i, hi, rfl⟩
    refine ⟨by simp, fun z hz ↦ ?_⟩
    rcases List.mem_map.mp hz with ⟨j, hj, rfl⟩
    simp only [List.mem_range.mp hi, List.mem_range.mp hj, ↓reduceDIte]
    exact hV_entry ⟨i, List.mem_range.mp hi⟩ ⟨j, List.mem_range.mp hj⟩
  · intro row hrow
    rcases List.mem_map.mp hrow with ⟨i, hi, rfl⟩
    refine ⟨by simp, fun z hz ↦ ?_⟩
    rcases List.mem_map.mp hz with ⟨j, hj, rfl⟩
    simp only [List.mem_range.mp hi, List.mem_range.mp hj, ↓reduceDIte]
    exact hQ_entry ⟨i, List.mem_range.mp hi⟩ ⟨j, List.mem_range.mp hj⟩

/-! ### Encoding Size Bounds and Complete Witness Theorem -/

private lemma length_encPoly_le (xs : List ℤ) (M : ℕ)
    (h : ∀ z ∈ xs, z.natAbs.size + 1 ≤ M) :
    (encPoly xs).length ≤ xs.length * (2 * M + 1) := by
  refine length_encList_le encIntBin xs M fun z hz ↦ ?_
  rw [length_encIntBin]
  exact h z hz

private lemma length_encMat_le (Mmat : List (List ℤ)) (R C E : ℕ)
    (hR : Mmat.length ≤ R) (hC : ∀ row ∈ Mmat, row.length ≤ C)
    (hE : ∀ row ∈ Mmat, ∀ z ∈ row, z.natAbs.size + 1 ≤ E) :
    (encList encPoly Mmat).length ≤ R * (2 * (C * (2 * E + 1)) + 1) := by
  have h1 := length_encList_le encPoly Mmat (C * (2 * E + 1)) fun row hrow ↦
    (length_encPoly_le row E (hE row hrow)).trans (Nat.mul_le_mul_right _ (hC row hrow))
  exact h1.trans (Nat.mul_le_mul_right _ hR)

/-- Fixed polynomial upper-bounding the encoded length of the irreducibility certificate. -/
@[expose] noncomputable def irredCertPoly : Polynomial ℕ :=
  Polynomial.C (10 ^ 8) * (Polynomial.X + 1) ^ 10

/-- **Completeness with polynomial witness length**: every irreducible integer polynomial of
degree `≥ 1` has a valid `checkIrredCert` certificate whose encoded length is at most
`irredCertPoly.eval (encodeBinaryIntList cs).length`. -/
theorem exists_checkIrredCert (cs : List ℤ)
    (h : 2 ≤ cs.length ∧ cs.getLastD 0 ≠ 0 ∧ Irreducible (ofCoeffList cs)) :
    ∃ cert : IrredCert, checkIrredCert (cs, cert) = true ∧
      (encIrredCert cert).length ≤
        irredCertPoly.eval (_root_.Computability.encodeBinaryIntList cs).length := by
  rcases h with ⟨h2, hlast, hIrr⟩
  set B := (_root_.Computability.encodeBinaryIntList cs).length
  set d := cs.length - 1
  set H := (heightBound cs).toNat
  have hB_ge : cs.length + (cs.map fun z ↦ z.natAbs.size + 1).sum ≤ B :=
    length_and_bits_le_encodeBinaryIntList cs
  have hd_lt_B : d < B := by omega
  have hB2 : 2 ≤ B := by omega
  have hlast' : cs.getD d 0 ≠ 0 := by rwa [← getLastD_eq_getD_sub_one]
  let kFn : ℕ → ℕ := fun l ↦ if l < d then 6 * B ^ 3 + 2 * B ^ 2 + 2 else 1
  have hkFn : ∀ l, 1 ≤ kFn l := fun l ↦ by dsimp only [kFn]; split_ifs <;> omega
  obtain ⟨u, p, l, hk, qk, rk, s, t, w, rabin, hp, hp_le, hl1, hld, hulen, hudot, hubound,
    hchkPrime, hlc_mod, hhkLen, hhkMon, hhkMod, hhkB, hqkLen, hqkB, hrkLen, hrkB, hsLen, hsB,
    htLen, htB, hwLen, hwB, hP_eq, hbez_eq, hchkRabin, hrabLen, hrabB⟩ :=
    exists_hensel_rabin_cert h2 hlast hIrr kFn hkFn
  set k := kFn l
  have hk1 : 1 ≤ k := hkFn l
  have hB1_le : B ≤ B ^ 2 := Nat.le_self_pow (by decide) B
  have hB2_le : B ^ 2 ≤ B ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hB3_le : B ^ 3 ≤ B ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hB4_le : B ^ 4 ≤ B ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hB5_le : B ^ 5 ≤ B ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  have hB6_le : B ^ 6 ≤ B ^ 7 := Nat.pow_le_pow_right (by omega) (by decide)
  have hB7_le : B ^ 7 ≤ B ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
  have hB2_ge4 : 4 ≤ B ^ 2 := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ B ^ 2 := Nat.pow_le_pow_left hB2 2
  have hk_ub : k ≤ 9 * B ^ 3 := by
    dsimp only [k, kFn]; split_ifs <;> omega
  set pk : ℤ := (p : ℤ) ^ k
  set Msq : ℤ := (heightBound cs + 1) ^ (2 * d)
  have hH_pos : 1 ≤ heightBound cs := by
    rw [heightBound_def]
    have : 0 ≤ (cs.map fun z ↦ (z.natAbs : ℤ)).sum :=
      List.sum_nonneg fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact Nat.cast_nonneg _
    omega
  have hMsq1 : 1 ≤ Msq := one_le_pow₀ (by omega)
  have hpk2 : 2 ≤ pk := by
    have : 2 ≤ p ^ k := (hp.two_le).trans (Nat.le_self_pow (by omega) p)
    dsimp only [pk]
    exact_mod_cast this
  -- Build lattice witness when `l < d`, and trivial empty lattice when `l = d`
  have hlat_ex : ∃ lat : LatticePart,
      (if hk.length < cs.length then checkLattice d l pk Msq hk lat else true) = true ∧
      lat.1.length ≤ d ∧ lat.2.1.length ≤ d ∧ lat.2.2.length ≤ d ∧
      (∀ row ∈ lat.1, row.length ≤ d ∧ ∀ z ∈ row, z.natAbs ≤ d * (p ^ k) ^ l) ∧
      (∀ row ∈ lat.2.1, row.length ≤ d ∧
        ∀ z ∈ row, z.natAbs ≤ d * p ^ k * d.factorial * (d * (p ^ k) ^ l) ^ d) ∧
      (∀ row ∈ lat.2.2, row.length ≤ d ∧
        ∀ z ∈ row, z.natAbs ≤
          (d + 1) * d * d.factorial * (d ^ 3 * (p ^ k) ^ (2 * l)) ^ (d + 1) *
            (d * (p ^ k) ^ l)) := by
    by_cases hlt : hk.length < cs.length
    · have hld_lt : l < d := by omega
      have hk_ge : 6 * B ^ 3 + 2 * B ^ 2 + 2 ≤ k := by
        simp only [k, kFn, hld_lt, ↓reduceIte]; exact le_rfl
      have hdvdP : (ofCoeffList hk).map (Int.castRingHom (ZMod (p ^ k))) ∣
          (ofCoeffList cs).map (Int.castRingHom (ZMod (p ^ k))) := by
        have hP_int := (polyEq_eq_true_iff _ _).mp hP_eq
        rw [ofCoeffList_polyAdd, ofCoeffList_polyMul, ofCoeffList_polyScale] at hP_int
        have hmap := congrArg (Polynomial.map (Int.castRingHom (ZMod (p ^ k)))) hP_int
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at hmap
        have h0 : (Int.castRingHom (ZMod (p ^ k))) ((p : ℤ) ^ k) = 0 := by
          rw [show ((p : ℤ) ^ k) = ((p ^ k : ℕ) : ℤ) by push_cast; rfl, map_natCast,
            ZMod.natCast_self]
        rw [h0, C_0, zero_mul, add_zero] at hmap
        exact ⟨_, hmap⟩
      have hshort : ∀ v : Fin d → ℤ, (∃ j, v j ≠ 0) →
          (∃ c : Fin d → ℤ, ∀ j, v j = ∑ i : Fin d, c i * b0Entry l pk hk i.val j.val) →
          (2 : ℤ) ^ d * Msq < ∑ j : Fin d, (v j) ^ 2 := fun v hv1 hv2 ↦
        resultant_lower_bound h2 hlast hIrr hp hl1 hld_lt hk1 hhkLen hhkMon hdvdP hk_ge hv1 hv2
      obtain ⟨lat, hchk, h1, h2', h3, hB, hV, hQ⟩ :=
        exists_lattice_witness hl1 hld_lt hpk2 hMsq1 hhkLen hhkMon hhkMod hshort
      have hPK_eq : pk.natAbs = p ^ k := by simp [pk]
      rw [hPK_eq] at hB hV hQ
      refine ⟨lat, by simp [hlt, hchk], h1.le, h2'.le, h3.le,
        fun r hr ↦ ⟨(hB r hr).1.le, (hB r hr).2⟩,
        fun r hr ↦ ⟨(hV r hr).1.le, (hV r hr).2⟩,
        fun r hr ↦ ⟨(hQ r hr).1.le, (hQ r hr).2⟩⟩
    · refine ⟨([], [], []), by simp [hlt], by simp, by simp, by simp,
        by simp, by simp, by simp⟩
  obtain ⟨lat, hlat_chk, hBlen, hVlen, hQlen, hB_bd, hV_bd, hQ_bd⟩ := hlat_ex
  let hens : HenselPart := ((p, k), (hk, qk, rk, s, t, w))
  let cert : IrredCert := (u, hens, rabin, lat)
  have hcheck : checkIrredCert (cs, cert) = true := by
    rw [checkIrredCert_def]
    simp only [cert, hens, Bool.and_eq_true, decide_eq_true_eq]
    have hhk_l : hk.length - 1 = l := by omega
    rw [hhk_l]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h2, hlast'⟩, hulen⟩, hudot⟩, hchkPrime⟩, hlc_mod⟩, hk1⟩,
      by omega⟩, by omega⟩, hhkMon⟩, hP_eq⟩, hbez_eq⟩, hchkRabin⟩, hlat_chk⟩
  refine ⟨cert, hcheck, ?_⟩
  -- Polynomial size bound for `(encIrredCert cert).length`
  have h2B := two_mul_le_two_pow hB2
  have hH_ub : H + 1 ≤ 2 ^ (2 * B) := heightBound_succ_le_two_pow h2
  have hp_ub2 : p ≤ 256 * B ^ 4 := by
    have h1 : 9 * B ^ 2 + 7 ≤ 16 * B ^ 2 := by omega
    have h2' : (9 * B ^ 2 + 7) ^ 2 ≤ 256 * B ^ 4 := by
      calc (9 * B ^ 2 + 7) ^ 2 ≤ (16 * B ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = 256 * B ^ 4 := by ring
    exact hp_le.trans h2'
  have hp_size : p.size ≤ 4 * B + 9 := nat_size_le_of_lt_two_pow (by
    have hB4 : B ^ 4 ≤ (2 ^ B) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have hle : p ≤ 2 ^ (4 * B + 8) := by
      calc p ≤ 256 * B ^ 4 := hp_ub2
        _ ≤ 2 ^ 8 * (2 ^ B) ^ 4 := Nat.mul_le_mul (by decide) hB4
        _ = 2 ^ (4 * B + 8) := by rw [← pow_mul, ← pow_add, show 8 + B * 4 = 4 * B + 8 by ring]
    exact hle.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
  have hpk_lt_pow : p ^ k < 2 ^ (81 * B ^ 4) := by
    have hp_lt : p < 2 ^ (9 * B) := by
      have : p < 2 ^ p.size := Nat.size_le.mp le_rfl
      exact this.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have h9Bk : 9 * B * k ≤ 81 * B ^ 4 := by
      calc 9 * B * k ≤ 9 * B * (9 * B ^ 3) := Nat.mul_le_mul_left _ hk_ub
        _ = 81 * B ^ 4 := by ring
    calc p ^ k < (2 ^ (9 * B)) ^ k := Nat.pow_lt_pow_left hp_lt (by omega)
      _ = 2 ^ (9 * B * k) := by rw [← pow_mul]
      _ ≤ 2 ^ (81 * B ^ 4) := Nat.pow_le_pow_right (by decide) h9Bk
  -- Common exponent bound `E := 2000 * B ^ 6` for every integer in `cert`
  set E : ℕ := 2000 * B ^ 6
  have hE_def : E = 2000 * B ^ 6 := rfl
  have hE_ge : ∀ n : ℕ, n < 2 ^ (E - 1) → n.size + 1 ≤ E := fun n hn ↦ by
    have := nat_size_le_of_lt_two_pow hn
    omega
  have hpk_pow_lt : (p ^ k) ^ B < 2 ^ (81 * B ^ 5) := by
    calc (p ^ k) ^ B < (2 ^ (81 * B ^ 4)) ^ B := Nat.pow_lt_pow_left hpk_lt_pow (by omega)
      _ = 2 ^ (81 * B ^ 5) := by rw [← pow_mul, show 81 * B ^ 4 * B = 81 * B ^ 5 by ring]
  have hfac_lt : d.factorial < 2 ^ (B ^ 2) := by
    calc d.factorial ≤ d ^ d := Nat.factorial_le_pow d
      _ ≤ B ^ B :=
          (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ < (2 ^ B) ^ B := Nat.pow_lt_pow_left (by omega) (by omega)
      _ = 2 ^ (B ^ 2) := by rw [← pow_mul, show B * B = B ^ 2 by ring]
  have hdu_bd : ∀ z ∈ u, z.natAbs.size + 1 ≤ E := fun z hz ↦ hE_ge z.natAbs <| by
    have h1 := hubound z hz
    calc z.natAbs ≤ H ^ cs.length := h1
      _ ≤ (2 ^ (2 * B)) ^ B :=
          (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
      _ = 2 ^ (2 * B ^ 2) := by rw [← pow_mul, show 2 * B * B = 2 * B ^ 2 by ring]
      _ < 2 ^ (E - 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hhk_sz : ∀ z ∈ hk, z.natAbs.size + 1 ≤ E := fun z hz ↦ hE_ge z.natAbs <|
    (hhkB z hz).trans_lt
      (hpk_lt_pow.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have hqk_sz : ∀ z ∈ qk, z.natAbs.size + 1 ≤ E := fun z hz ↦ hE_ge z.natAbs <|
    (hqkB z hz).trans_lt
      (hpk_lt_pow.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have hrk_sz : ∀ z ∈ rk, z.natAbs.size + 1 ≤ E := fun z hz ↦ hE_ge z.natAbs <| by
    have h1 := hrkB z hz
    have h2' : (d + 1) * p ^ (2 * k) < 2 ^ (B + 162 * B ^ 4) := by
      have hp2k : p ^ (2 * k) < 2 ^ (162 * B ^ 4) := by
        rw [two_mul, pow_add]
        calc p ^ k * p ^ k < 2 ^ (81 * B ^ 4) * 2 ^ (81 * B ^ 4) :=
              Nat.mul_lt_mul'' hpk_lt_pow hpk_lt_pow
          _ = 2 ^ (162 * B ^ 4) := by
              rw [← pow_add, show 81 * B ^ 4 + 81 * B ^ 4 = 162 * B ^ 4 by ring]
      calc (d + 1) * p ^ (2 * k) ≤ B * p ^ (2 * k) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ 2 ^ B * p ^ (2 * k) := Nat.mul_le_mul_right _ (by omega)
        _ < 2 ^ B * 2 ^ (162 * B ^ 4) := Nat.mul_lt_mul_of_pos_left hp2k (by positivity)
        _ = 2 ^ (B + 162 * B ^ 4) := by rw [← pow_add]
    have hH2 : H < 2 ^ (B + 162 * B ^ 4) :=
      (by omega : H < H + 1).trans_le
        (hH_ub.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    calc z.natAbs ≤ H + (d + 1) * p ^ (2 * k) := h1
      _ < 2 ^ (B + 162 * B ^ 4) + 2 ^ (B + 162 * B ^ 4) := Nat.add_lt_add hH2 h2'
      _ = 2 ^ (B + 162 * B ^ 4 + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ (E - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hs_sz : ∀ z ∈ s, z.natAbs.size + 1 ≤ E := fun z hz ↦ hE_ge z.natAbs <|
    (hsB z hz).trans_lt ((Nat.size_le.mp le_rfl).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have ht_sz : ∀ z ∈ t, z.natAbs.size + 1 ≤ E := fun z hz ↦ hE_ge z.natAbs <|
    (htB z hz).trans_lt ((Nat.size_le.mp le_rfl).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have hw_sz : ∀ z ∈ w, z.natAbs.size + 1 ≤ E := fun z hz ↦ hE_ge z.natAbs <| by
    have h1 := hwB z hz
    have hp_lt : p < 2 ^ (9 * B) :=
      (Nat.size_le.mp le_rfl).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    calc z.natAbs ≤ 2 * d * p * p ^ k + 1 := h1
      _ ≤ 2 ^ B * p * p ^ k + 1 := by
          have : 2 * d ≤ 2 ^ B := by omega
          exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)) 1
      _ < 2 ^ B * 2 ^ (9 * B) * 2 ^ (81 * B ^ 4) + 2 ^ (10 * B + 81 * B ^ 4) := by
          have hmul : 2 ^ B * p * p ^ k < 2 ^ B * 2 ^ (9 * B) * 2 ^ (81 * B ^ 4) :=
            Nat.mul_lt_mul'' (Nat.mul_lt_mul_of_pos_left hp_lt (by positivity)) hpk_lt_pow
          have h1lt : 1 < 2 ^ (10 * B + 81 * B ^ 4) :=
            Nat.one_lt_pow (by omega) (by decide)
          omega
      _ = 2 ^ (10 * B + 81 * B ^ 4 + 1) := by
          have : 2 ^ B * 2 ^ (9 * B) * 2 ^ (81 * B ^ 4) = 2 ^ (10 * B + 81 * B ^ 4) := by
            rw [← pow_add, ← pow_add, show B + 9 * B + 81 * B ^ 4 = 10 * B + 81 * B ^ 4 by ring]
          rw [this, pow_succ]; ring
      _ ≤ 2 ^ (E - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hB_sz : ∀ row ∈ lat.1, ∀ z ∈ row, z.natAbs.size + 1 ≤ E := fun row hrow z hz ↦
    hE_ge z.natAbs <| by
      have h1 := (hB_bd row hrow).2 z hz
      have hpl : (p ^ k) ^ l < 2 ^ (81 * B ^ 5) :=
        (Nat.pow_le_pow_right (pow_pos hp.pos k) (by omega : l ≤ B)).trans_lt hpk_pow_lt
      calc z.natAbs ≤ d * (p ^ k) ^ l := h1
        _ ≤ 2 ^ B * (p ^ k) ^ l := Nat.mul_le_mul_right _ (by omega)
        _ < 2 ^ B * 2 ^ (81 * B ^ 5) := Nat.mul_lt_mul_of_pos_left hpl (by positivity)
        _ = 2 ^ (B + 81 * B ^ 5) := by rw [← pow_add]
        _ ≤ 2 ^ (E - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hV_sz : ∀ row ∈ lat.2.1, ∀ z ∈ row, z.natAbs.size + 1 ≤ E := fun row hrow z hz ↦
    hE_ge z.natAbs <| by
      have h1 := (hV_bd row hrow).2 z hz
      have hbase : d * (p ^ k) ^ l < 2 ^ (82 * B ^ 5) := by
        have hpl : (p ^ k) ^ l < 2 ^ (81 * B ^ 5) :=
          (Nat.pow_le_pow_right (pow_pos hp.pos k) (by omega : l ≤ B)).trans_lt hpk_pow_lt
        calc d * (p ^ k) ^ l ≤ 2 ^ B * (p ^ k) ^ l := Nat.mul_le_mul_right _ (by omega)
          _ < 2 ^ B * 2 ^ (81 * B ^ 5) := Nat.mul_lt_mul_of_pos_left hpl (by positivity)
          _ = 2 ^ (B + 81 * B ^ 5) := by rw [← pow_add]
          _ ≤ 2 ^ (82 * B ^ 5) := Nat.pow_le_pow_right (by decide) (by omega)
      have hpow : (d * (p ^ k) ^ l) ^ d < 2 ^ (82 * B ^ 6) := by
        calc (d * (p ^ k) ^ l) ^ d
            < (2 ^ (82 * B ^ 5)) ^ d := Nat.pow_lt_pow_left hbase (by omega)
          _ ≤ (2 ^ (82 * B ^ 5)) ^ B := Nat.pow_le_pow_right (by positivity) (by omega)
          _ = 2 ^ (82 * B ^ 6) := by rw [← pow_mul, show 82 * B ^ 5 * B = 82 * B ^ 6 by ring]
      calc z.natAbs ≤ d * p ^ k * d.factorial * (d * (p ^ k) ^ l) ^ d := h1
        _ < 2 ^ B * 2 ^ (81 * B ^ 4) * 2 ^ (B ^ 2) * 2 ^ (82 * B ^ 6) := by
            have h12 : d * p ^ k < 2 ^ B * 2 ^ (81 * B ^ 4) :=
              (Nat.mul_le_mul_right _ (by omega : d ≤ 2 ^ B)).trans_lt
                (Nat.mul_lt_mul_of_pos_left hpk_lt_pow (by positivity))
            have h123 : d * p ^ k * d.factorial < 2 ^ B * 2 ^ (81 * B ^ 4) * 2 ^ (B ^ 2) :=
              Nat.mul_lt_mul'' h12 hfac_lt
            exact Nat.mul_lt_mul'' h123 hpow
        _ = 2 ^ (B + 81 * B ^ 4 + B ^ 2 + 82 * B ^ 6) := by
            rw [← pow_add, ← pow_add, ← pow_add]
        _ ≤ 2 ^ (E - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hQ_sz : ∀ row ∈ lat.2.2, ∀ z ∈ row, z.natAbs.size + 1 ≤ E := fun row hrow z hz ↦
    hE_ge z.natAbs <| by
      have h1 := (hQ_bd row hrow).2 z hz
      have hpl : (p ^ k) ^ l < 2 ^ (81 * B ^ 5) :=
        (Nat.pow_le_pow_right (pow_pos hp.pos k) (by omega : l ≤ B)).trans_lt hpk_pow_lt
      have hbase1 : d * (p ^ k) ^ l < 2 ^ (82 * B ^ 5) := by
        calc d * (p ^ k) ^ l ≤ 2 ^ B * (p ^ k) ^ l := Nat.mul_le_mul_right _ (by omega)
          _ < 2 ^ B * 2 ^ (81 * B ^ 5) := Nat.mul_lt_mul_of_pos_left hpl (by positivity)
          _ = 2 ^ (B + 81 * B ^ 5) := by rw [← pow_add]
          _ ≤ 2 ^ (82 * B ^ 5) := Nat.pow_le_pow_right (by decide) (by omega)
      have hGbd_lt : d ^ 3 * (p ^ k) ^ (2 * l) < 2 ^ (165 * B ^ 5) := by
        have hd3 : d ^ 3 ≤ 2 ^ (3 * B) := by
          calc d ^ 3 ≤ (2 ^ B) ^ 3 := Nat.pow_le_pow_left (by omega) 3
            _ = 2 ^ (3 * B) := by rw [← pow_mul, show B * 3 = 3 * B by ring]
        have hp2l : (p ^ k) ^ (2 * l) < 2 ^ (162 * B ^ 5) := by
          rw [two_mul, pow_add]
          calc (p ^ k) ^ l * (p ^ k) ^ l < 2 ^ (81 * B ^ 5) * 2 ^ (81 * B ^ 5) :=
                Nat.mul_lt_mul'' hpl hpl
            _ = 2 ^ (162 * B ^ 5) := by
                rw [← pow_add, show 81 * B ^ 5 + 81 * B ^ 5 = 162 * B ^ 5 by ring]
        calc d ^ 3 * (p ^ k) ^ (2 * l)
            ≤ 2 ^ (3 * B) * (p ^ k) ^ (2 * l) := Nat.mul_le_mul_right _ hd3
          _ < 2 ^ (3 * B) * 2 ^ (162 * B ^ 5) := Nat.mul_lt_mul_of_pos_left hp2l (by positivity)
          _ = 2 ^ (3 * B + 162 * B ^ 5) := by rw [← pow_add]
          _ ≤ 2 ^ (165 * B ^ 5) := Nat.pow_le_pow_right (by decide) (by omega)
      have hGbd_pow : (d ^ 3 * (p ^ k) ^ (2 * l)) ^ (d + 1) < 2 ^ (165 * B ^ 6) := by
        calc (d ^ 3 * (p ^ k) ^ (2 * l)) ^ (d + 1)
            < (2 ^ (165 * B ^ 5)) ^ (d + 1) := Nat.pow_lt_pow_left hGbd_lt (by omega)
          _ ≤ (2 ^ (165 * B ^ 5)) ^ B := Nat.pow_le_pow_right (by positivity) (by omega)
          _ = 2 ^ (165 * B ^ 6) := by
              rw [← pow_mul, show 165 * B ^ 5 * B = 165 * B ^ 6 by ring]
      have hd1d : (d + 1) * d ≤ 2 ^ (2 * B) := by
        calc (d + 1) * d ≤ 2 ^ B * 2 ^ B := Nat.mul_le_mul (by omega) (by omega)
          _ = 2 ^ (2 * B) := by rw [← pow_add, two_mul]
      calc z.natAbs
          ≤ (d + 1) * d * d.factorial * (d ^ 3 * (p ^ k) ^ (2 * l)) ^ (d + 1) *
              (d * (p ^ k) ^ l) := h1
        _ < 2 ^ (2 * B) * 2 ^ (B ^ 2) * 2 ^ (165 * B ^ 6) * 2 ^ (82 * B ^ 5) := by
            have h12 : (d + 1) * d * d.factorial < 2 ^ (2 * B) * 2 ^ (B ^ 2) :=
              (Nat.mul_le_mul_right _ hd1d).trans_lt
                (Nat.mul_lt_mul_of_pos_left hfac_lt (by positivity))
            have h123 := Nat.mul_lt_mul'' h12 hGbd_pow
            exact Nat.mul_lt_mul'' h123 hbase1
        _ = 2 ^ (2 * B + B ^ 2 + 165 * B ^ 6 + 82 * B ^ 5) := by
            rw [← pow_add, ← pow_add, ← pow_add]
        _ ≤ 2 ^ (E - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  -- Now bound each component's encoded length in terms of `B` and `E`
  have hBE_le : B * (2 * E + 1) ≤ 4001 * B ^ 7 := by
    have : B * (2 * E + 1) = 4000 * B ^ 7 + B := by rw [hE_def]; ring
    omega
  have hlu : (encPoly u).length ≤ 4001 * B ^ 7 :=
    ((length_encPoly_le u E hdu_bd).trans (Nat.mul_le_mul_right _ (by omega))).trans hBE_le
  have hlhk : (encPoly hk).length ≤ 4001 * B ^ 7 :=
    ((length_encPoly_le hk E hhk_sz).trans (Nat.mul_le_mul_right _ (by omega))).trans hBE_le
  have hlqk : (encPoly qk).length ≤ 4001 * B ^ 7 :=
    ((length_encPoly_le qk E hqk_sz).trans (Nat.mul_le_mul_right _ (by omega))).trans hBE_le
  have hlrk : (encPoly rk).length ≤ 4001 * B ^ 7 :=
    ((length_encPoly_le rk E hrk_sz).trans (Nat.mul_le_mul_right _ (by omega))).trans hBE_le
  have hls : (encPoly s).length ≤ 4001 * B ^ 7 :=
    ((length_encPoly_le s E hs_sz).trans (Nat.mul_le_mul_right _ (by omega))).trans hBE_le
  have hlt : (encPoly t).length ≤ 4001 * B ^ 7 :=
    ((length_encPoly_le t E ht_sz).trans (Nat.mul_le_mul_right _ (by omega))).trans hBE_le
  have hlw : (encPoly w).length ≤ 8002 * B ^ 7 := by
    have h1 := (length_encPoly_le w E hw_sz).trans
      (Nat.mul_le_mul_right _ (by omega : w.length ≤ 2 * B))
    have h2' : 2 * B * (2 * E + 1) = 2 * (B * (2 * E + 1)) := by ring
    omega
  have hl_hens : (encHenselPart hens).length ≤ 400000 * B ^ 7 := by
    simp only [encHenselPart_def, hens, length_encPair_eq, encUnary_apply, List.length_replicate]
    omega
  have hl_rabin : (encList encRabinStep rabin).length ≤ 10 ^ 6 * B ^ 8 := by
    have hstep_le :
        ∀ step ∈ rabin, (encRabinStep step).length ≤ 10 ^ 5 * B ^ 3 := fun step hst ↦ by
      obtain ⟨hs1, hs2, hb1, hb2, hb21, hb22, hz21, hz22⟩ := hrabB step hst
      have hbits_le : p.bits.length ≤ 4 * B + 9 := by
        rw [Nat.size_eq_bits_len]; exact hp_size
      have hpair_le : ∀ pr : List ℤ × List ℤ, pr.1.length ≤ l → pr.2.length ≤ l →
          (∀ z ∈ pr.1, 0 ≤ z ∧ z < (p : ℤ)) →
          (∀ z ∈ pr.2, 0 ≤ z ∧ z < (p : ℤ)) →
          (encPair encPoly encPoly pr).length ≤ 300 * B ^ 2 := fun pr h1 h2' hz1 hz2 ↦ by
        have hpe : ∀ xs : List ℤ, xs.length ≤ l →
            (∀ z ∈ xs, 0 ≤ z ∧ z < (p : ℤ)) →
            (encPoly xs).length ≤ 30 * B ^ 2 := fun xs hxl hxz ↦ by
          have h0' := (length_encPoly_le xs (4 * B + 10) fun z hz ↦ by
            obtain ⟨h0, hlt⟩ := hxz z hz
            have hna : z.natAbs < p := by omega
            have hsz : z.natAbs.size ≤ p.size := Nat.size_le_size hna.le
            omega).trans (Nat.mul_le_mul_right _ (by omega : xs.length ≤ B))
          have : B * (2 * (4 * B + 10) + 1) = 8 * B ^ 2 + 21 * B := by ring
          omega
        rw [length_encPair_eq]
        have ha := hpe pr.1 h1 hz1
        have hb := hpe pr.2 h2' hz2
        omega
      have hl1 : (encList (encPair encPoly encPoly) step.1.1).length ≤ 10000 * B ^ 3 := by
        have h := (length_encList_le (encPair encPoly encPoly) step.1.1 (300 * B ^ 2)
          fun pr hpr ↦ hpair_le pr (hb1 pr hpr).1 (hb1 pr hpr).2.1
            (hb1 pr hpr).2.2.1 (hb1 pr hpr).2.2.2).trans
          (Nat.mul_le_mul_right _ (by omega : step.1.1.length ≤ 4 * B + 9))
        have : (4 * B + 9) * (2 * (300 * B ^ 2) + 1) =
            2400 * B ^ 3 + 5400 * B ^ 2 + 4 * B + 9 := by ring
        omega
      have hl2 : (encList (encPair encPoly encPoly) step.1.2).length ≤ 10000 * B ^ 3 := by
        have h := (length_encList_le (encPair encPoly encPoly) step.1.2 (300 * B ^ 2)
          fun pr hpr ↦ hpair_le pr (hb2 pr hpr).1 (hb2 pr hpr).2.1
            (hb2 pr hpr).2.2.1 (hb2 pr hpr).2.2.2).trans
          (Nat.mul_le_mul_right _ (by omega : step.1.2.length ≤ 4 * B + 10))
        have : (4 * B + 10) * (2 * (300 * B ^ 2) + 1) =
            2400 * B ^ 3 + 6000 * B ^ 2 + 4 * B + 10 := by ring
        omega
      have hl3 : (encPair encPoly encPoly step.2).length ≤ 300 * B ^ 2 :=
        hpair_le step.2 hb21 hb22 hz21 hz22
      have hst_eq : (encRabinStep step).length =
          2 * (2 * (encList (encPair encPoly encPoly) step.1.1).length + 1 +
            (encList (encPair encPoly encPoly) step.1.2).length) + 1 +
            (encPair encPoly encPoly step.2).length := by
        rcases step with ⟨⟨a, b⟩, c⟩
        simp only [encRabinStep_def, encPowStep_def, length_encPair_eq]
      omega
    have h := length_encList_le encRabinStep rabin (10 ^ 5 * B ^ 3) hstep_le
    have hlen : rabin.length ≤ B := by omega
    have hB37 : B ^ 3 ≤ B ^ 7 := Nat.pow_le_pow_right (by omega) (by decide)
    calc (encList encRabinStep rabin).length
        ≤ rabin.length * (2 * (10 ^ 5 * B ^ 3) + 1) := h
      _ ≤ B * (2 * (10 ^ 5 * B ^ 7) + 1) := Nat.mul_le_mul hlen (by omega)
      _ = 2 * 10 ^ 5 * B ^ 8 + B := by ring
      _ ≤ 10 ^ 6 * B ^ 8 := by omega
  have hl_lat : (encLatticePart lat).length ≤ 10 ^ 6 * B ^ 8 := by
    have hmat_ub : B * (2 * (B * (2 * E + 1)) + 1) ≤ 10000 * B ^ 8 := by
      have : B * (2 * (B * (2 * E + 1)) + 1) = 8000 * B ^ 8 + 2 * B ^ 2 + B := by
        rw [hE_def]; ring
      omega
    have hm1 := (length_encMat_le lat.1 B B E (by omega)
      (fun r hr ↦ (hB_bd r hr).1.trans (by omega)) hB_sz).trans hmat_ub
    have hm2 := (length_encMat_le lat.2.1 B B E (by omega)
      (fun r hr ↦ (hV_bd r hr).1.trans (by omega)) hV_sz).trans hmat_ub
    have hm3 := (length_encMat_le lat.2.2 B B E (by omega)
      (fun r hr ↦ (hQ_bd r hr).1.trans (by omega)) hQ_sz).trans hmat_ub
    have hlat_eq : (encLatticePart lat).length =
        2 * (encList encPoly lat.1).length + 1 +
          (2 * (encList encPoly lat.2.1).length + 1 + (encList encPoly lat.2.2).length) := by
      rcases lat with ⟨a, b, c⟩
      simp only [encLatticePart_def, length_encPair_eq]
    omega
  have hl_cert : (encIrredCert cert).length ≤ 10 ^ 8 * B ^ 8 := by
    simp only [encIrredCert_def, cert, length_encPair_eq]
    omega
  have hpoly_ge : 10 ^ 8 * B ^ 8 ≤ irredCertPoly.eval B := by
    simp only [irredCertPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    have h1 : B ^ 8 ≤ (B + 1) ^ 10 :=
      (Nat.pow_le_pow_left (Nat.le_succ B) 8).trans
        (Nat.pow_le_pow_right (by omega) (by decide))
    exact Nat.mul_le_mul_left _ h1
  exact hl_cert.trans hpoly_ge

end PaperLib.Computability.IntPolyIrred

end
