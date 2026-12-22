/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.DimensionTwoExponents

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Two-Dimensional Central Multiarrangements: Balanced Exponent Bounds

Establishes Abe's characteristic-zero balanced exponent difference bound
(`abs_sub_le_card_sub_two_of_isBalancedMulti`) together with boundary and equality witnesses
(`not_isBalancedMulti_coordPlanesCentral`, `exists_isBalancedMulti_threeLines`).

## Main declarations

* `abs_sub_le_card_sub_two_of_isBalancedMulti`.
* `not_isBalancedMulti_coordPlanesCentral`, `exists_isBalancedMulti_threeLines`.

## References

* Shota Maehara, *On an exponent-preserving duality for Coxeter multiarrangements of type
  $B_2$*, arXiv:2610.36547 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace HyperplaneArrangement

open scoped LinearAlgebra.Projectivization Finset
open Module (Dual finrank)
open MvPolynomial (C X pderiv)
open PaperLib.Projectivization (hyperplane hyperplane_mk mem_hyperplane_iff_rep)

section AbeBound

private lemma derivative_props_of_one_le_natDegree {K : Type*} [Field K] [CharZero K]
    {p : Polynomial K} (hp : p ≠ 0) (hdeg : 1 ≤ p.natDegree) :
    p.derivative ≠ 0 ∧ p.derivative.natDegree = p.natDegree - 1 ∧
      p.derivative.leadingCoeff = p.leadingCoeff * (p.natDegree : K) := by
  have hdeg_eq : p.natDegree - 1 + 1 = p.natDegree := by omega
  have hcast : ((p.natDegree - 1 : ℕ) : K) + 1 = (p.natDegree : K) := by exact_mod_cast hdeg_eq
  have hcoeff : p.derivative.coeff (p.natDegree - 1) = p.leadingCoeff * (p.natDegree : K) := by
    rw [Polynomial.coeff_derivative, hdeg_eq, Polynomial.coeff_natDegree, hcast]
  have hne0 : p.derivative.coeff (p.natDegree - 1) ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp)
      (Nat.cast_ne_zero.mpr (by omega))
  have hd_ne : p.derivative ≠ 0 := fun h0 ↦ hne0 (by simp [h0])
  have hle : p.derivative.natDegree ≤ p.natDegree - 1 :=
    (Polynomial.natDegree_derivative_le (p := p)).trans (Nat.sub_le_sub_right le_rfl 1)
  have hge : p.natDegree - 1 ≤ p.derivative.natDegree :=
    Polynomial.le_natDegree_of_ne_zero hne0
  have hdeq : p.derivative.natDegree = p.natDegree - 1 := le_antisymm hle hge
  refine ⟨hd_ne, hdeq, ?_⟩
  rw [← Polynomial.coeff_natDegree, hdeq, hcoeff]

private lemma natDegree_eq_of_mul_derivative_eq {K : Type*} [Field K] [CharZero K]
    {F H : Polynomial K} (hF : F ≠ 0) (hH : H ≠ 0)
    (hW : H * F.derivative = H.derivative * F) :
    H.natDegree = F.natDegree := by
  by_cases hF0 : F.natDegree = 0
  · have hFd : F.derivative = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hF0, Polynomial.derivative_C]
    rw [hFd, mul_zero, zero_eq_mul] at hW
    have hHd : H.derivative = 0 := hW.resolve_right hF
    by_contra hne
    exact (derivative_props_of_one_le_natDegree hH (by omega)).1 hHd
  · have hF1 : 1 ≤ F.natDegree := by omega
    obtain ⟨hFd_ne, _, hFd_lc⟩ := derivative_props_of_one_le_natDegree hF hF1
    have hH1 : 1 ≤ H.natDegree := by
      by_contra hlt
      have hH0 : H.natDegree = 0 := by omega
      have hHd : H.derivative = 0 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hH0, Polynomial.derivative_C]
      rw [hHd, zero_mul, mul_eq_zero] at hW
      exact hW.elim hH hFd_ne
    obtain ⟨_, _, hHd_lc⟩ := derivative_props_of_one_le_natDegree hH hH1
    have hlc := congrArg Polynomial.leadingCoeff hW
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, hFd_lc, hHd_lc] at hlc
    have h1 : H.leadingCoeff * F.leadingCoeff ≠ 0 :=
      mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hH)
        (Polynomial.leadingCoeff_ne_zero.mpr hF)
    have hcast : (F.natDegree : K) = (H.natDegree : K) := mul_left_cancel₀ h1 (by
      calc H.leadingCoeff * F.leadingCoeff * (F.natDegree : K)
          = H.leadingCoeff * (F.leadingCoeff * (F.natDegree : K)) := by ring
        _ = H.leadingCoeff * (H.natDegree : K) * F.leadingCoeff := hlc
        _ = H.leadingCoeff * F.leadingCoeff * (H.natDegree : K) := by ring)
    exact (Nat.cast_injective hcast).symm

private lemma exists_eq_C_mul_of_mul_derivative_eq {K : Type*} [Field K] [CharZero K]
    {F G : Polynomial K} (hF : F ≠ 0) (hW : G * F.derivative = G.derivative * F) :
    ∃ c : K, G = Polynomial.C c * F := by
  by_cases hG : G = 0
  · exact ⟨0, by simp [hG]⟩
  · have hdeg : G.natDegree = F.natDegree := natDegree_eq_of_mul_derivative_eq hF hG hW
    let c : K := G.leadingCoeff / F.leadingCoeff
    let H : Polynomial K := G - Polynomial.C c * F
    by_cases hH : H = 0
    · exact ⟨c, sub_eq_zero.mp hH⟩
    · have hHW : H * F.derivative = H.derivative * F := by
        have hd : H.derivative = G.derivative - Polynomial.C c * F.derivative := by
          simp [H]
        rw [hd]
        calc (G - Polynomial.C c * F) * F.derivative
            = G * F.derivative - Polynomial.C c * (F * F.derivative) := by ring
          _ = G.derivative * F - Polynomial.C c * F.derivative * F := by rw [hW]; ring
          _ = (G.derivative - Polynomial.C c * F.derivative) * F := by ring
      have hdegH : H.natDegree = F.natDegree := natDegree_eq_of_mul_derivative_eq hF hH hHW
      have hcoeff0 : H.coeff F.natDegree = 0 := by
        simp only [H, Polynomial.coeff_sub, Polynomial.coeff_C_mul, ← hdeg,
          Polynomial.coeff_natDegree]
        rw [hdeg, Polynomial.coeff_natDegree,
          div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.mpr hF), sub_self]
      have hcoeff_ne : H.coeff F.natDegree ≠ 0 := by
        rw [← hdegH, Polynomial.coeff_natDegree]
        exact Polynomial.leadingCoeff_ne_zero.mpr hH
      exact (hcoeff_ne hcoeff0).elim

private lemma natDegree_wronskian_le {K : Type*} [Field K] {F G : Polynomial K} {a : ℕ}
    (ha : 1 ≤ a) (hF : F.natDegree ≤ a) (hG : G.natDegree ≤ a) :
    (G * F.derivative - G.derivative * F).natDegree ≤ 2 * a - 2 := by
  set W := G * F.derivative - G.derivative * F
  have hFd : F.derivative.natDegree ≤ a - 1 :=
    (Polynomial.natDegree_derivative_le (p := F)).trans (Nat.sub_le_sub_right hF 1)
  have hGd : G.derivative.natDegree ≤ a - 1 :=
    (Polynomial.natDegree_derivative_le (p := G)).trans (Nat.sub_le_sub_right hG 1)
  have h1 : (G * F.derivative).natDegree ≤ 2 * a - 1 :=
    Polynomial.natDegree_mul_le.trans (by omega)
  have h2 : (G.derivative * F).natDegree ≤ 2 * a - 1 :=
    Polynomial.natDegree_mul_le.trans (by omega)
  have hW_le : W.natDegree ≤ 2 * a - 1 := (Polynomial.natDegree_sub_le _ _).trans (by omega)
  by_cases hW0 : W = 0
  · simp [hW0]
  · have hcoeff : W.coeff (2 * a - 1) = 0 := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_mul, Polynomial.coeff_mul]
      have hsum1 : ∑ x ∈ Finset.antidiagonal (2 * a - 1), G.coeff x.1 * F.derivative.coeff x.2 =
          G.coeff a * F.derivative.coeff (a - 1) := by
        refine Finset.sum_eq_single (a, a - 1) (fun x hx hne ↦ ?_)
          (fun hni ↦ (hni (Finset.mem_antidiagonal.mpr (by omega))).elim)
        rw [Finset.mem_antidiagonal] at hx
        rcases lt_trichotomy x.1 a with hlt | heq | hgt
        · have hlt2 : F.derivative.natDegree < x.2 := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt2, mul_zero]
        · exact (hne (Prod.ext heq (by omega))).elim
        · have hlt1 : G.natDegree < x.1 := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt1, zero_mul]
      have hsum2 : ∑ x ∈ Finset.antidiagonal (2 * a - 1), G.derivative.coeff x.1 * F.coeff x.2 =
          G.derivative.coeff (a - 1) * F.coeff a := by
        refine Finset.sum_eq_single (a - 1, a) (fun x hx hne ↦ ?_)
          (fun hni ↦ (hni (Finset.mem_antidiagonal.mpr (by omega))).elim)
        rw [Finset.mem_antidiagonal] at hx
        rcases lt_trichotomy x.2 a with hlt | heq | hgt
        · have hlt1 : G.derivative.natDegree < x.1 := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt1, zero_mul]
        · exact (hne (Prod.ext (by omega) heq)).elim
        · have hlt2 : F.natDegree < x.2 := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt2, mul_zero]
      have hdeg_eq : a - 1 + 1 = a := by omega
      rw [hsum1, hsum2, Polynomial.coeff_derivative, Polynomial.coeff_derivative]
      rw [hdeg_eq]
      ring
    have hW_ne : W.natDegree ≠ 2 * a - 1 := fun heq ↦ by
      have hlc := Polynomial.leadingCoeff_ne_zero.mpr hW0
      rw [← Polynomial.coeff_natDegree, heq, hcoeff] at hlc
      exact hlc rfl
    omega

private noncomputable def shearY (K : Type*) [Field K] (c : K) :
    (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) where
  toFun v j := if j = 0 then v 0 + c * v 1 else v 1
  invFun w j := if j = 0 then w 0 - c * w 1 else w 1
  map_add' u v := funext fun j ↦ by
    fin_cases j
    · simp; ring
    · simp
  map_smul' r v := funext fun j ↦ by
    fin_cases j
    · simp [smul_eq_mul]; ring
    · simp
  left_inv v := funext fun j ↦ by fin_cases j <;> simp
  right_inv w := funext fun j ↦ by fin_cases j <;> simp

private lemma exists_shear_forall_proj_zero_ne_zero {K : Type*} [Field K] [CharZero K]
    (A : Finset (ℙ K (Dual K (Fin 2 → K)))) :
    ∃ e : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K),
      ∀ H ∈ mapCentral e A,
        hyperplane H ≠ LinearMap.ker (LinearMap.proj (R := K) (0 : Fin 2)) := by
  classical
  let bad : ℙ K (Dual K (Fin 2 → K)) → Set K := fun H ↦
    if H.rep (Pi.single 0 1) = 0 then ∅
    else {H.rep (Pi.single 1 1) / H.rep (Pi.single 0 1)}
  have hfin : (⋃ H ∈ A, bad H).Finite :=
    A.finite_toSet.biUnion fun H _ ↦ by
      dsimp only [bad]
      split_ifs
      · exact Set.finite_empty
      · exact Set.finite_singleton _
  obtain ⟨c, hc⟩ := Set.Infinite.exists_notMem_finite Set.infinite_univ hfin
  refine ⟨shearY K c, fun H' hH' heq ↦ ?_⟩
  obtain ⟨H, hH, rfl⟩ := (mem_mapCentral_iff_exists (shearY K c)).mp hH'
  have hmem : (Pi.single 1 (1 : K) : Fin 2 → K) ∈ hyperplane (mapDual (shearY K c) H) := by
    rw [heq, LinearMap.mem_ker, LinearMap.proj_apply, Pi.single_eq_of_ne (by decide)]
  rw [hyperplane_mapDual, Submodule.mem_map_equiv, mem_hyperplane_iff_rep] at hmem
  have hsymm : (shearY K c).symm (Pi.single 1 (1 : K)) =
      Pi.single 1 (1 : K) - c • Pi.single 0 (1 : K) :=
    funext fun j ↦ by fin_cases j <;> simp [shearY]
  rw [hsymm, map_sub, map_smul, smul_eq_mul] at hmem
  by_cases ha : H.rep (Pi.single 0 1) = 0
  · have hb : H.rep (Pi.single 1 1) = 0 := by simpa [ha] using hmem
    apply H.rep_ne_zero
    refine LinearMap.ext fun v ↦ ?_
    have hv : v = v 0 • Pi.single 0 (1 : K) + v 1 • Pi.single 1 (1 : K) :=
      funext fun j ↦ by fin_cases j <;> simp
    rw [hv, map_add, map_smul, map_smul, ha, hb, smul_zero, smul_zero, add_zero,
      LinearMap.zero_apply]
  · have hc_eq : c = H.rep (Pi.single 1 1) / H.rep (Pi.single 0 1) :=
      eq_div_of_mul_eq ha (sub_eq_zero.mp hmem).symm
    exact hc.2 (Set.mem_iUnion₂.mpr ⟨H, hH, by simp [bad, ha, hc_eq]⟩)

/-- **Abe's balanced `2`-multiarrangement theorem**: in characteristic zero, if `(A, k)` is a
nonempty balanced central multiarrangement in a `2`-dimensional space `V` with multi-exponents
`{d₁, d₂}`, then `|(d₁ : ℤ) - d₂| ≤ (A.card : ℤ) - 2`. -/
theorem abs_sub_le_card_sub_two_of_isBalancedMulti {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [CharZero K] [Module.Finite K V]
    (hdim : finrank K V = 2) {A : Finset (ℙ K (Dual K V))} (hne : A.Nonempty)
    {k : ℙ K (Dual K V) → ℕ} (hbal : IsBalancedMulti A k) {d₁ d₂ : ℕ}
    (hmult : multiExponents A k = {d₁, d₂}) :
    |(d₁ : ℤ) - d₂| ≤ (A.card : ℤ) - 2 := by
  classical
  have hwlog : ∀ a b : ℕ, a ≤ b → multiExponents A k = {a, b} →
      (b : ℤ) - a ≤ (A.card : ℤ) - 2 := by
    intro a b hab hmult_ab
    by_cases heq : a = b
    · subst heq
      have h3 : 3 ≤ A.card := three_le_card_of_isBalancedMulti_nonempty hne hbal
      omega
    · have hab_lt : a < b := by omega
      have hfreeA : IsFreeMultiCentral A k := isFreeMultiCentral_of_finrank_eq_two hdim A k
      have hsum_ab : ∑ J ∈ A, k J = a + b := by
        have hs := hfreeA.sum_multiExponents
        simpa [hmult_ab] using hs.symm
      let e₀ : V ≃ₗ[K] (Fin 2 → K) := (Module.finBasisOfFinrankEq K V hdim).equivFun
      obtain ⟨e₁, he₁⟩ := exists_shear_forall_proj_zero_ne_zero (K := K) (mapCentral e₀ A)
      let e : V ≃ₗ[K] (Fin 2 → K) := e₀.trans e₁
      set B : Finset (ℙ K (Dual K (Fin 2 → K))) := mapCentral e A
      set m : ℙ K (Dual K (Fin 2 → K)) → ℕ := k ∘ mapDual e.symm
      have hB_ker : ∀ H ∈ B,
          hyperplane H ≠ LinearMap.ker (LinearMap.proj (R := K) (0 : Fin 2)) := by
        simpa [B, e, mapCentral_trans] using he₁
      have hB_card : B.card = A.card := by simp [B, mapCentral_def]
      have hB_bal : IsBalancedMulti B m := (isBalancedMulti_mapCentral_iff e A k).mpr hbal
      have hB_sum : ∑ H ∈ B, m H = a + b := by
        rw [← hsum_ab]
        dsimp [B]
        rw [mapCentral_def, Finset.sum_map]
        exact Finset.sum_congr rfl fun J _ ↦ by
          change k (mapDual e.symm (mapDual e J)) = k J
          rw [← mapDual_symm, Equiv.symm_apply_apply]
      obtain ⟨θ, d, hθd, hdet⟩ := (isFreeMultiCoord_def B m).mp (isFreeMultiCoord_fin_two B m)
      have hmult_d : Finset.univ.val.map d = {a, b} := by
        rw [← coordMultiExponents_eq_of_saito hθd hdet, ← multiExponents_eq_coordMultiExponents e,
          hmult_ab]
      have hex_j₀ : ∃ j₀ : Fin 2, d j₀ = a := by
        have ha_mem : a ∈ Finset.univ.val.map d := by simp [hmult_d]
        obtain ⟨j₀, _, hj₀⟩ := Multiset.mem_map.mp ha_mem
        exact ⟨j₀, hj₀⟩
      obtain ⟨j₀, hj₀⟩ := hex_j₀
      let η := θ j₀
      have hη_mem : η ∈ logDerMultiSubmodule B m := (hθd j₀).1
      have hη_hom : IsHomogeneousDeriv η a := hj₀ ▸ (hθd j₀).2
      have hη_ne : η (X 0) ≠ 0 ∨ η (X 1) ≠ 0 := by
        by_contra hzero
        push Not at hzero
        have hdet0 : (saitoMatrix θ).det = 0 := by
          rw [Matrix.det_fin_two]
          rcases Fin.exists_fin_two.mp ⟨j₀, rfl⟩ with rfl | rfl <;>
            simp [η, saitoMatrix_apply, hzero.1, hzero.2]
        obtain ⟨u, hu⟩ := hdet
        rw [hdet0, zero_mul] at hu
        exact multiDefiningPoly_ne_zero B m hu.symm
      set F : Polynomial K := dehomogY K (η (X 0))
      set G : Polynomial K := dehomogY K (η (X 1))
      have hF_hom : (η (X 0)).IsHomogeneous a := (isHomogeneousDeriv_iff.mp hη_hom) 0
      have hG_hom : (η (X 1)).IsHomogeneous a := (isHomogeneousDeriv_iff.mp hη_hom) 1
      have hF_deg : F.natDegree ≤ a := natDegree_dehomogY_le hF_hom
      have hG_deg : G.natDegree ≤ a := natDegree_dehomogY_le hG_hom
      have hFG_ne : F ≠ 0 ∨ G ≠ 0 := by
        by_contra h0
        push Not at h0
        rcases hη_ne with h0x | h1x
        · apply h0x
          rw [← homogOfPoly_dehomogY hF_hom]
          simp [F, h0.1]
        · apply h1x
          rw [← homogOfPoly_dehomogY hG_hom]
          simp [G, h0.2]
      choose bH cH hbch using fun H : ↥B ↦ line_coord_of_ne_zero (hB_ker H.val H.property)
      have hdvd_H : ∀ H : ↥B,
          (Polynomial.X - Polynomial.C (cH H)) ^ m H.val ∣ (G - Polynomial.C (cH H) * F) := by
        intro H
        have hmem := (mem_logDerMultiSubmodule_iff.mp hη_mem) H.val H.property
        rw [(hbch H).1, mul_pow] at hmem
        have hcmul : ∀ (c : K) (f : MvPolynomial (Fin 2) K), η (C c * f) = C c * η f :=
          fun c f ↦ by
            rw [← MvPolynomial.smul_eq_C_mul, η.map_smul_of_tower, MvPolynomial.smul_eq_C_mul]
        have hderiv : η (C ((bH H : K)) * (X 1 - C (cH H) * X 0)) =
            C ((bH H : K)) * (η (X 1) - C (cH H) * η (X 0)) := by
          rw [hcmul, map_sub, hcmul]
        rw [hderiv] at hmem
        have hu_dvd : (X 1 - C (cH H) * X 0) ^ m H.val ∣ (η (X 1) - C (cH H) * η (X 0)) := by
          obtain ⟨q, hq⟩ := hmem
          have hinv : (C ((bH H)⁻¹ : K) : MvPolynomial (Fin 2) K) * C (bH H : K) = 1 := by
            rw [← map_mul C, inv_mul_cancel₀ (bH H).ne_zero, map_one]
          refine ⟨C ((bH H)⁻¹ : K) * C (bH H : K) ^ m H.val * q, ?_⟩
          calc η (X 1) - C (cH H) * η (X 0)
              = (C ((bH H)⁻¹ : K) * C (bH H : K)) *
                  (η (X 1) - C (cH H) * η (X 0)) := by rw [hinv, one_mul]
            _ = C ((bH H)⁻¹ : K) *
                  (C (bH H : K) * (η (X 1) - C (cH H) * η (X 0))) := by ring
            _ = C ((bH H)⁻¹ : K) *
                  (C (bH H : K) ^ m H.val * (X 1 - C (cH H) * X 0) ^ m H.val * q) := by rw [hq]
            _ = (X 1 - C (cH H) * X 0) ^ m H.val *
                  (C ((bH H)⁻¹ : K) * C (bH H : K) ^ m H.val * q) := by ring
        have hdeh := map_dvd (dehomogY K) hu_dvd
        simpa [F, G] using hdeh
      have hne_H : ∀ H : ↥B, G - Polynomial.C (cH H) * F ≠ 0 := by
        intro H₀ hzero
        have hG_eq : G = Polynomial.C (cH H₀) * F := sub_eq_zero.mp hzero
        have hF_ne : F ≠ 0 := fun h0 ↦
          hFG_ne.elim (fun h ↦ h h0) fun h1 ↦ h1 (by simp [hG_eq, h0])
        have hdvd_er : ∀ H ∈ (Finset.univ : Finset ↥B).erase H₀,
            (Polynomial.X - Polynomial.C (cH H)) ^ m H.val ∣ F := by
          intro H hH
          have hne_c : cH H₀ ≠ cH H := fun heq ↦ Finset.ne_of_mem_erase hH <| Subtype.ext <|
            ((hbch H).2 H₀.val (hB_ker H₀.val H₀.property) (bH H₀) (cH H₀) (hbch H₀).1).mpr heq.symm
          have hsub_ne : cH H₀ - cH H ≠ 0 := sub_ne_zero.mpr hne_c
          obtain ⟨q, hq⟩ := hdvd_H H
          have hq' : Polynomial.C (cH H₀ - cH H) * F =
              (Polynomial.X - Polynomial.C (cH H)) ^ m H.val * q := by
            calc Polynomial.C (cH H₀ - cH H) * F = G - Polynomial.C (cH H) * F := by
                  rw [hG_eq, map_sub]
                  ring
              _ = (Polynomial.X - Polynomial.C (cH H)) ^ m H.val * q := hq
          refine ⟨Polynomial.C (cH H₀ - cH H)⁻¹ * q, ?_⟩
          calc F = Polynomial.C (cH H₀ - cH H)⁻¹ * (Polynomial.C (cH H₀ - cH H) * F) := by
                rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hsub_ne, map_one, one_mul]
            _ = Polynomial.C (cH H₀ - cH H)⁻¹ *
                  ((Polynomial.X - Polynomial.C (cH H)) ^ m H.val * q) := by rw [hq']
            _ = (Polynomial.X - Polynomial.C (cH H)) ^ m H.val *
                  (Polynomial.C (cH H₀ - cH H)⁻¹ * q) := by ring
        have hcop_er : ∀ H₁ ∈ (Finset.univ : Finset ↥B).erase H₀,
            ∀ H₂ ∈ (Finset.univ : Finset ↥B).erase H₀, H₁ ≠ H₂ →
              IsCoprime ((Polynomial.X - Polynomial.C (cH H₁)) ^ m H₁.val)
                ((Polynomial.X - Polynomial.C (cH H₂)) ^ m H₂.val) := by
          intro H₁ _ H₂ _ h12
          have hc12 : cH H₁ ≠ cH H₂ := fun heq ↦ h12 <| Subtype.ext <|
            ((hbch H₁).2 H₂.val (hB_ker H₂.val H₂.property) (bH H₂) (cH H₂) (hbch H₂).1).mpr heq
          exact (isCoprime_X_sub_C_of_ne hc12).pow
        have hprod_dvd := prod_dvd_of_pairwise_coprime ((Finset.univ : Finset ↥B).erase H₀)
          (fun H ↦ (Polynomial.X - Polynomial.C (cH H)) ^ m H.val) F hcop_er hdvd_er
        have hdeg_le := (Polynomial.natDegree_le_of_dvd hprod_dvd hF_ne).trans hF_deg
        rw [Polynomial.natDegree_prod_of_monic _ _ fun H _ ↦
          (Polynomial.monic_X_sub_C (cH H)).pow (m H.val)] at hdeg_le
        have hterm : ∀ H : ↥B,
            ((Polynomial.X - Polynomial.C (cH H)) ^ m H.val).natDegree = m H.val := fun H ↦
          (Polynomial.natDegree_pow _ _).trans (by simp)
        rw [Finset.sum_congr rfl fun H _ ↦ hterm H] at hdeg_le
        have hsplit := Finset.add_sum_erase (Finset.univ : Finset ↥B) (fun H ↦ m H.val)
          (Finset.mem_univ H₀)
        have huniv : ∑ H : ↥B, m H.val = a + b := by
          rw [Finset.sum_coe_sort B m, hB_sum]
        have hbal0 := isBalancedMulti_iff.mp hB_bal H₀.val H₀.property
        rw [hB_sum] at hbal0
        omega
      set W : Polynomial K := G * F.derivative - G.derivative * F
      have hcop_all : ∀ H₁ ∈ (Finset.univ : Finset ↥B),
          ∀ H₂ ∈ (Finset.univ : Finset ↥B), H₁ ≠ H₂ →
            ∀ r₁ r₂ : ℕ,
              IsCoprime ((Polynomial.X - Polynomial.C (cH H₁)) ^ r₁)
                ((Polynomial.X - Polynomial.C (cH H₂)) ^ r₂) := by
        intro H₁ _ H₂ _ h12 r₁ r₂
        have hc12 : cH H₁ ≠ cH H₂ := fun heq ↦ h12 <| Subtype.ext <|
          ((hbch H₁).2 H₂.val (hB_ker H₂.val H₂.property) (bH H₂) (cH H₂) (hbch H₂).1).mpr heq
        exact (isCoprime_X_sub_C_of_ne hc12).pow_left.pow_right
      by_cases hW0 : W = 0
      · have hW_eq : G * F.derivative = G.derivative * F := sub_eq_zero.mp hW0
        by_cases hF0 : F = 0
        · have hG_ne : G ≠ 0 := hFG_ne.elim (fun h ↦ (h hF0).elim) id
          have hdvd_G : ∀ H ∈ (Finset.univ : Finset ↥B),
              (Polynomial.X - Polynomial.C (cH H)) ^ m H.val ∣ G := fun H _ ↦ by
            simpa [hF0] using hdvd_H H
          have hprod_dvd := prod_dvd_of_pairwise_coprime (Finset.univ : Finset ↥B)
            (fun H ↦ (Polynomial.X - Polynomial.C (cH H)) ^ m H.val) G
            (fun H₁ h1 H₂ h2 h12 ↦ hcop_all H₁ h1 H₂ h2 h12 _ _) hdvd_G
          have hdeg_le := (Polynomial.natDegree_le_of_dvd hprod_dvd hG_ne).trans hG_deg
          rw [Polynomial.natDegree_prod_of_monic _ _ fun H _ ↦
            (Polynomial.monic_X_sub_C (cH H)).pow (m H.val)] at hdeg_le
          have hterm : ∀ H : ↥B,
              ((Polynomial.X - Polynomial.C (cH H)) ^ m H.val).natDegree = m H.val := fun H ↦
            (Polynomial.natDegree_pow _ _).trans (by simp)
          rw [Finset.sum_congr rfl fun H _ ↦ hterm H, Finset.sum_coe_sort B m, hB_sum] at hdeg_le
          omega
        · obtain ⟨c₀, hc₀⟩ := exists_eq_C_mul_of_mul_derivative_eq hF0 hW_eq
          have hdvd_F : ∀ H ∈ (Finset.univ : Finset ↥B),
              (Polynomial.X - Polynomial.C (cH H)) ^ m H.val ∣ F := fun H _ ↦ by
            have hne_c : c₀ ≠ cH H := fun heq ↦
              hne_H H (by rw [hc₀, heq, sub_self])
            have hsub_ne : c₀ - cH H ≠ 0 := sub_ne_zero.mpr hne_c
            obtain ⟨q, hq⟩ := hdvd_H H
            have hq' : Polynomial.C (c₀ - cH H) * F =
                (Polynomial.X - Polynomial.C (cH H)) ^ m H.val * q := by
              calc Polynomial.C (c₀ - cH H) * F = G - Polynomial.C (cH H) * F := by
                    rw [hc₀, map_sub]
                    ring
                _ = (Polynomial.X - Polynomial.C (cH H)) ^ m H.val * q := hq
            refine ⟨Polynomial.C (c₀ - cH H)⁻¹ * q, ?_⟩
            calc F = Polynomial.C (c₀ - cH H)⁻¹ * (Polynomial.C (c₀ - cH H) * F) := by
                  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hsub_ne, map_one, one_mul]
              _ = Polynomial.C (c₀ - cH H)⁻¹ *
                    ((Polynomial.X - Polynomial.C (cH H)) ^ m H.val * q) := by rw [hq']
              _ = (Polynomial.X - Polynomial.C (cH H)) ^ m H.val *
                    (Polynomial.C (c₀ - cH H)⁻¹ * q) := by ring
          have hprod_dvd := prod_dvd_of_pairwise_coprime (Finset.univ : Finset ↥B)
            (fun H ↦ (Polynomial.X - Polynomial.C (cH H)) ^ m H.val) F
            (fun H₁ h1 H₂ h2 h12 ↦ hcop_all H₁ h1 H₂ h2 h12 _ _) hdvd_F
          have hdeg_le := (Polynomial.natDegree_le_of_dvd hprod_dvd hF0).trans hF_deg
          rw [Polynomial.natDegree_prod_of_monic _ _ fun H _ ↦
            (Polynomial.monic_X_sub_C (cH H)).pow (m H.val)] at hdeg_le
          have hterm : ∀ H : ↥B,
              ((Polynomial.X - Polynomial.C (cH H)) ^ m H.val).natDegree = m H.val := fun H ↦
            (Polynomial.natDegree_pow _ _).trans (by simp)
          rw [Finset.sum_congr rfl fun H _ ↦ hterm H, Finset.sum_coe_sort B m, hB_sum] at hdeg_le
          omega
      · have ha1 : 1 ≤ a := by
          by_contra ha0
          have hF0 : F.natDegree = 0 := by omega
          have hG0 : G.natDegree = 0 := by omega
          have hFd : F.derivative = 0 := by
            rw [Polynomial.eq_C_of_natDegree_eq_zero hF0, Polynomial.derivative_C]
          have hGd : G.derivative = 0 := by
            rw [Polynomial.eq_C_of_natDegree_eq_zero hG0, Polynomial.derivative_C]
          exact hW0 (by simp [W, hFd, hGd])
        have hW_deg : W.natDegree ≤ 2 * a - 2 := natDegree_wronskian_le ha1 hF_deg hG_deg
        have hdvd_W : ∀ H ∈ (Finset.univ : Finset ↥B),
            (Polynomial.X - Polynomial.C (cH H)) ^ (m H.val - 1) ∣ W := by
          intro H _
          by_cases hm0 : m H.val = 0
          · rw [hm0, Nat.zero_sub, pow_zero]
            exact one_dvd _
          · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hm0
            rw [hr, Nat.succ_sub_one]
            have h1 := hdvd_H H
            rw [hr] at h1
            obtain ⟨q, hq⟩ := h1
            have hdvd_base : (Polynomial.X - Polynomial.C (cH H)) ^ r ∣
                (G - Polynomial.C (cH H) * F) :=
              (pow_dvd_pow _ (Nat.le_succ r)).trans ⟨q, hq⟩
            have hqd := congrArg Polynomial.derivative hq
            have hder_lhs : (G - Polynomial.C (cH H) * F).derivative =
                G.derivative - Polynomial.C (cH H) * F.derivative := by
              simp
            have hder_rhs : ((Polynomial.X - Polynomial.C (cH H)) ^ (r + 1) * q).derivative =
                (Polynomial.X - Polynomial.C (cH H)) ^ r *
                  (Polynomial.C ((r + 1 : ℕ) : K) * q +
                    (Polynomial.X - Polynomial.C (cH H)) * q.derivative) := by
              rw [Polynomial.derivative_mul, Polynomial.derivative_pow]
              simp only [Polynomial.derivative_sub, Polynomial.derivative_X,
                Polynomial.derivative_C, sub_zero, mul_one, Nat.add_sub_cancel]
              rw [pow_succ']
              ring
            have hdvd_deriv : (Polynomial.X - Polynomial.C (cH H)) ^ r ∣
                (G.derivative - Polynomial.C (cH H) * F.derivative) :=
              ⟨Polynomial.C ((r + 1 : ℕ) : K) * q +
                (Polynomial.X - Polynomial.C (cH H)) * q.derivative,
                by rw [← hder_lhs, hqd]; exact hder_rhs⟩
            have hW_id : W = (G - Polynomial.C (cH H) * F) * F.derivative -
                (G.derivative - Polynomial.C (cH H) * F.derivative) * F := by
              dsimp only [W]
              ring
            rw [hW_id]
            exact dvd_sub (dvd_mul_of_dvd_left hdvd_base _) (dvd_mul_of_dvd_left hdvd_deriv _)
        have hprod_dvd := prod_dvd_of_pairwise_coprime (Finset.univ : Finset ↥B)
          (fun H ↦ (Polynomial.X - Polynomial.C (cH H)) ^ (m H.val - 1)) W
          (fun H₁ h1 H₂ h2 h12 ↦ hcop_all H₁ h1 H₂ h2 h12 _ _) hdvd_W
        have hdeg_le := (Polynomial.natDegree_le_of_dvd hprod_dvd hW0).trans hW_deg
        rw [Polynomial.natDegree_prod_of_monic _ _ fun H _ ↦
          (Polynomial.monic_X_sub_C (cH H)).pow (m H.val - 1)] at hdeg_le
        have hterm : ∀ H : ↥B,
            ((Polynomial.X - Polynomial.C (cH H)) ^ (m H.val - 1)).natDegree = m H.val - 1 :=
                fun H ↦
          (Polynomial.natDegree_pow _ _).trans (by simp)
        rw [Finset.sum_congr rfl fun H _ ↦ hterm H] at hdeg_le
        have hsum_ge : (a : ℤ) + b - B.card ≤ ∑ H : ↥B, ((m H.val - 1 : ℕ) : ℤ) := by
          have h1 : (a : ℤ) + b = ∑ H : ↥B, (m H.val : ℤ) := by
            rw [← Nat.cast_sum, Finset.sum_coe_sort B m, hB_sum]
            push_cast
            rfl
          have h2 : (B.card : ℤ) = ∑ _ : ↥B, (1 : ℤ) := by simp
          rw [h1, h2, ← Finset.sum_sub_distrib]
          refine Finset.sum_le_sum fun H _ ↦ ?_
          omega
        have hsum_le : ∑ H : ↥B, ((m H.val - 1 : ℕ) : ℤ) ≤ 2 * (a : ℤ) - 2 := by
          rw [← Nat.cast_sum]
          omega
        omega
  rcases le_total d₁ d₂ with h12 | h21
  · have h := hwlog d₁ d₂ h12 hmult
    exact abs_sub_le_iff.mpr ⟨by omega, h⟩
  · have h := hwlog d₂ d₁ h21 (hmult.trans (Multiset.pair_comm d₁ d₂))
    exact abs_sub_le_iff.mpr ⟨h, by omega⟩

end AbeBound

section Witnesses

/-- Every multiarrangement on the two coordinate lines `coordPlanesCentral K` in `Fin 2 → K`
fails to be balanced over any field `K`. -/
theorem not_isBalancedMulti_coordPlanesCentral (K : Type*) [Field K]
    (k : ℙ K (Dual K (Fin 2 → K)) → ℕ) :
    ¬ IsBalancedMulti (coordPlanesCentral K) k := by
  intro hbal
  have hne : (coordPlanesCentral K).Nonempty :=
    Finset.card_pos.mp (by rw [coordPlanesCentral_card]; omega)
  have h3 := three_le_card_of_isBalancedMulti_nonempty hne hbal
  rw [coordPlanesCentral_card] at h3
  omega

/-- Positive witness for Abe's bound: three distinct lines `x = 0`, `y = 0`, and `x - y = 0` in
`Fin 2 → K` with constant multiplicity `1` form a balanced multiarrangement of cardinality `3`
with multi-exponents `{1, 2}` over any field `K`, achieving equality `|(1 : ℤ) - 2| = 3 - 2`. -/
theorem exists_isBalancedMulti_threeLines (K : Type*) [Field K] :
    ∃ (A : Finset (ℙ K (Dual K (Fin 2 → K)))) (k : ℙ K (Dual K (Fin 2 → K)) → ℕ),
      A.card = 3 ∧ IsBalancedMulti A k ∧ multiExponents A k = {1, 2} := by
  classical
  let α₀ : Dual K (Fin 2 → K) := LinearMap.proj (R := K) (0 : Fin 2)
  let α₁ : Dual K (Fin 2 → K) := LinearMap.proj (R := K) (1 : Fin 2)
  let α₂ : Dual K (Fin 2 → K) :=
    (LinearMap.proj (R := K) (0 : Fin 2) : Dual K (Fin 2 → K)) -
      LinearMap.proj (R := K) (1 : Fin 2)
  have hα₀ : α₀ ≠ 0 := fun h ↦ by
    have := LinearMap.congr_fun h (Pi.single 0 (1 : K)); simp [α₀] at this
  have hα₁ : α₁ ≠ 0 := fun h ↦ by
    have := LinearMap.congr_fun h (Pi.single 1 (1 : K)); simp [α₁] at this
  have hα₂ : α₂ ≠ 0 := fun h ↦ by
    have := LinearMap.congr_fun h (Pi.single 0 (1 : K)); simp [α₂] at this
  let H₀ := Projectivization.mk K α₀ hα₀
  let H₁ := Projectivization.mk K α₁ hα₁
  let H₂ := Projectivization.mk K α₂ hα₂
  have h01 : H₀ ≠ H₁ := fun heq ↦ by
    have hmem : (Pi.single 1 (1 : K) : Fin 2 → K) ∈ hyperplane H₀ := by
      rw [hyperplane_mk, LinearMap.mem_ker]
      simp [α₀]
    rw [heq, hyperplane_mk, LinearMap.mem_ker] at hmem
    simp [α₁] at hmem
  have h02 : H₀ ≠ H₂ := fun heq ↦ by
    have hmem : (Pi.single 1 (1 : K) : Fin 2 → K) ∈ hyperplane H₀ := by
      rw [hyperplane_mk, LinearMap.mem_ker]
      simp [α₀]
    rw [heq, hyperplane_mk, LinearMap.mem_ker] at hmem
    simp [α₂] at hmem
  have h12 : H₁ ≠ H₂ := fun heq ↦ by
    have hmem : (Pi.single 0 (1 : K) : Fin 2 → K) ∈ hyperplane H₁ := by
      rw [hyperplane_mk, LinearMap.mem_ker]
      simp [α₁]
    rw [heq, hyperplane_mk, LinearMap.mem_ker] at hmem
    simp [α₂] at hmem
  let A : Finset (ℙ K (Dual K (Fin 2 → K))) := {H₀, H₁, H₂}
  let k : ℙ K (Dual K (Fin 2 → K)) → ℕ := fun _ ↦ 1
  have hcard : A.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  have hsum : ∑ J ∈ A, k J = 3 := by
    simp [A, k, h01, h02, h12]
  have hbal : IsBalancedMulti A k := by
    rw [isBalancedMulti_iff]
    intro H _
    rw [hsum]
    simp [k]
  let e := LinearEquiv.refl K (Fin 2 → K)
  have hmapA : mapCentral e A = A := mapCentral_refl A
  have hmapk : k ∘ mapDual e.symm = k := rfl
  let θ₀ : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
    (X 0 : MvPolynomial (Fin 2) K) • pderiv (R := K) (0 : Fin 2) +
      (X 1 : MvPolynomial (Fin 2) K) • pderiv (R := K) (1 : Fin 2)
  let θ₁ : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
    ((X 0 : MvPolynomial (Fin 2) K) * (X 0 - X 1)) • pderiv (R := K) (0 : Fin 2)
  have hθ₀_hom : IsHomogeneousDeriv θ₀ 1 := by
    rw [isHomogeneousDeriv_iff]
    intro i
    have h1 := isHomogeneousDeriv_iff.mp (isHomogeneousDeriv_smul
      (MvPolynomial.isHomogeneous_X K 0) (isHomogeneousDeriv_pderiv (0 : Fin 2))) i
    have h2 := isHomogeneousDeriv_iff.mp (isHomogeneousDeriv_smul
      (MvPolynomial.isHomogeneous_X K 1) (isHomogeneousDeriv_pderiv (1 : Fin 2))) i
    simpa [θ₀] using h1.add h2
  have hθ₁_hom : IsHomogeneousDeriv θ₁ 2 := by
    have hhom_p : ((X 0 : MvPolynomial (Fin 2) K) * (X 0 - X 1)).IsHomogeneous 2 := by
      simpa only [show 1 + 1 = 2 from rfl] using
        (MvPolynomial.isHomogeneous_X K 0).mul
          ((MvPolynomial.isHomogeneous_X K 0).sub (MvPolynomial.isHomogeneous_X K 1))
    simpa [θ₁] using isHomogeneousDeriv_smul hhom_p (isHomogeneousDeriv_pderiv (0 : Fin 2))
  obtain ⟨u₀, hu₀⟩ :=
    (Projectivization.mk_eq_mk_iff K α₀ H₀.rep hα₀ H₀.rep_ne_zero).mp H₀.mk_rep.symm
  obtain ⟨u₁, hu₁⟩ :=
    (Projectivization.mk_eq_mk_iff K α₁ H₁.rep hα₁ H₁.rep_ne_zero).mp H₁.mk_rep.symm
  obtain ⟨u₂, hu₂⟩ :=
    (Projectivization.mk_eq_mk_iff K α₂ H₂.rep hα₂ H₂.rep_ne_zero).mp H₂.mk_rep.symm
  have hlin₀ : linearPoly H₀.rep = C ((u₀⁻¹ : Kˣ) : K) * X 0 := by
    have h0 : H₀.rep = u₀⁻¹ • α₀ := eq_inv_smul_iff.mpr hu₀
    rw [h0, Units.smul_def, linearPoly_smul, linearPoly_proj]
  have hlin₁ : linearPoly H₁.rep = C ((u₁⁻¹ : Kˣ) : K) * X 1 := by
    have h1 : H₁.rep = u₁⁻¹ • α₁ := eq_inv_smul_iff.mpr hu₁
    rw [h1, Units.smul_def, linearPoly_smul, linearPoly_proj]
  have hlin₂ : linearPoly H₂.rep = C ((u₂⁻¹ : Kˣ) : K) * (X 0 - X 1) := by
    have h2 : H₂.rep = u₂⁻¹ • α₂ := eq_inv_smul_iff.mpr hu₂
    rw [h2, Units.smul_def, linearPoly_smul]
    dsimp only [α₂]
    rw [linearPoly_sub, linearPoly_proj, linearPoly_proj]
  have hcmul : ∀ (θ : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
      (c : K) (f : MvPolynomial (Fin 2) K), θ (C c * f) = C c * θ f := fun θ c f ↦ by
    rw [← MvPolynomial.smul_eq_C_mul, θ.map_smul_of_tower, MvPolynomial.smul_eq_C_mul]
  have hθ₀_x0 : θ₀ (X 0) = X 0 := by simp [θ₀]
  have hθ₀_x1 : θ₀ (X 1) = X 1 := by simp [θ₀]
  have hθ₁_x0 : θ₁ (X 0) = X 0 * (X 0 - X 1) := by simp [θ₁]
  have hθ₁_x1 : θ₁ (X 1) = 0 := by simp [θ₁]
  have hθ₀_mem : θ₀ ∈ logDerMultiSubmodule (mapCentral e A) (k ∘ mapDual e.symm) := by
    rw [hmapA, hmapk, mem_logDerMultiSubmodule_iff]
    intro H hH
    simp only [k, pow_one]
    rcases (by simpa [A] using hH : H = H₀ ∨ H = H₁ ∨ H = H₂) with rfl | rfl | rfl
    · rw [hlin₀, hcmul, hθ₀_x0]
    · rw [hlin₁, hcmul, hθ₀_x1]
    · rw [hlin₂, hcmul, map_sub, hθ₀_x0, hθ₀_x1]
  have hθ₁_mem : θ₁ ∈ logDerMultiSubmodule (mapCentral e A) (k ∘ mapDual e.symm) := by
    rw [hmapA, hmapk, mem_logDerMultiSubmodule_iff]
    intro H hH
    simp only [k, pow_one]
    rcases (by simpa [A] using hH : H = H₀ ∨ H = H₁ ∨ H = H₂) with rfl | rfl | rfl
    · rw [hlin₀, hcmul, hθ₁_x0]
      exact ⟨X 0 - X 1, by ring⟩
    · rw [hlin₁, hcmul, hθ₁_x1, mul_zero]
      exact dvd_zero _
    · rw [hlin₂, hcmul, map_sub, hθ₁_x0, hθ₁_x1, sub_zero]
      exact ⟨X 0, by ring⟩
  have hdet : Associated (saitoMatrix ![θ₀, θ₁]).det
      (multiDefiningPoly (mapCentral e A) (k ∘ mapDual e.symm)) := by
    rw [hmapA, hmapk, det_saitoMatrix_fin_two, hθ₀_x0, hθ₀_x1, hθ₁_x0, hθ₁_x1]
    have hrhs : multiDefiningPoly A k =
        C ((u₀⁻¹ * u₁⁻¹ * u₂⁻¹ : Kˣ) : K) * (X 0 * X 1 * (X 0 - X 1)) := by
      rw [multiDefiningPoly_def, Finset.prod_insert (by simp [h01, h02]),
        Finset.prod_insert (by simp [h12]), Finset.prod_singleton]
      simp only [k, pow_one, hlin₀, hlin₁, hlin₂, Units.val_mul, map_mul]
      ring
    rw [hrhs]
    refine ⟨Units.map (C : K →+* MvPolynomial (Fin 2) K).toMonoidHom
      (-(u₀⁻¹ * u₁⁻¹ * u₂⁻¹)), ?_⟩
    change (X 0 * 0 - X 0 * (X 0 - X 1) * X 1) * C ((-(u₀⁻¹ * u₁⁻¹ * u₂⁻¹ : Kˣ) : Kˣ) : K) =
      C ((u₀⁻¹ * u₁⁻¹ * u₂⁻¹ : Kˣ) : K) * (X 0 * X 1 * (X 0 - X 1))
    simp only [Units.val_neg, Units.val_mul, map_neg, map_mul]
    ring
  refine ⟨A, k, hcard, hbal, ?_⟩
  rw [multiExponents_eq_of_saitoBasis e (θ := ![θ₀, θ₁]) (d := ![1, 2])
    (fun j ↦ by fin_cases j <;> exact ⟨‹_›, ‹_›⟩) hdet]
  rw [show (Finset.univ : Finset (Fin 2)).val = {(0 : Fin 2), 1} by decide]
  simp [Multiset.insert_eq_cons]

end Witnesses

end HyperplaneArrangement
