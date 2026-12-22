/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.DimensionTwo
public import PaperLib.Geometry.HyperplaneArrangement.TwoDimMulti

import PaperLib.Geometry.HyperplaneArrangement.DimensionTwoExponents
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.FinCases

/-!
# Multiarrangement Exponent Bounds: Unbalanced and Small Multiplicities

Develops exact exponent formulas for central multiarrangements `(A, k)` in two-dimensional vector
spaces `V` over an arbitrary field `K`:

1. **Balanced and unbalanced multiarrangements**: balancedness predicate
   `IsBalancedMultiCentral` (identified with the canonical `IsBalancedMulti` from `DimensionTwo`)
   and exact Wakefield--Yuzvinsky unbalanced exponents when some `|k| ≤ 2 * k H`
   (`multiExponents_of_unbalanced`, delegating to `DimensionTwoExponents.multiExponents_of_half_le`,
   and `multiExponentDiff_of_unbalanced`).
2. **Small-multiplicity multiarrangements**: exact Wakefield--Yuzvinsky exponents when
   `|k| ≤ 2 * A.card - 2` (`multiExponents_of_sum_le`).

## Main declarations

* `IsBalancedMultiCentral`, `isBalancedMultiCentral_iff_isBalancedMulti`,
  `isBalancedMultiCentral_iff`, `multiExponents_of_unbalanced`, `multiExponentDiff_of_unbalanced`.
* `multiExponents_of_sum_le`.

## References

* Shota Maehara, *Exponents of $2$-multiarrangements and Wakefield--Yuzvinsky matrices*,
  arXiv:2509.16569 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace HyperplaneArrangement

open scoped LinearAlgebra.Projectivization Finset
open MvPolynomial (C X)
open Module (Dual finrank)

section UnbalancedHelpers

private lemma linearPoly_fin2_eq {K : Type*} [CommSemiring K] (α : Dual K (Fin 2 → K)) :
    linearPoly α = C (α (Pi.single 0 1)) * X 0 + C (α (Pi.single 1 1)) * X 1 := by
  rw [linearPoly_def, Fin.sum_univ_two]

private lemma prime_dvd_finset_prod' {R ι : Type*} [CommSemiring R] {p : R} (hp : Prime p)
    (s : Finset ι) (f : ι → R) : p ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, false_and, exists_false, iff_false]
    exact fun h ↦ hp.not_isUnit (isUnit_of_dvd_one h)
  | insert a s ha ih => rw [Finset.prod_insert ha, hp.dvd_mul, ih]; simp

private lemma prime_pow_dvd_of_dvd_mul_not_dvd' {R : Type*} [CommRing R] [IsDomain R]
    {p a b : R} (hp : Prime p) (hnb : ¬ p ∣ b) : ∀ {m : ℕ}, p ^ m ∣ a * b → p ^ m ∣ a
  | 0, _ => by simp
  | m + 1, hdvd => by
    obtain ⟨a', rfl⟩ := (hp.dvd_or_dvd (dvd_trans ⟨p ^ m, pow_succ' p m⟩ hdvd)).resolve_right hnb
    obtain ⟨c, hc⟩ := hdvd
    obtain ⟨d, rfl⟩ := prime_pow_dvd_of_dvd_mul_not_dvd' hp hnb (m := m)
      ⟨c, mul_left_cancel₀ hp.ne_zero (by rw [← mul_assoc, hc, pow_succ']; ring)⟩
    exact ⟨d, by rw [pow_succ']; ring⟩

private lemma prod_pow_dvd_of_forall_pow_dvd' {R ι : Type*} [CommRing R] [IsDomain R]
    {s : Finset ι} {f : ι → R} {k : ι → ℕ} {q : R}
    (hp : ∀ i ∈ s, Prime (f i)) (hnd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ f i ∣ f j)
    (hdvd : ∀ i ∈ s, f i ^ k i ∣ q) : (∏ i ∈ s, f i ^ k i) ∣ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    obtain ⟨r, rfl⟩ := ih (fun i hi ↦ hp i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj hij ↦ hnd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
      (fun i hi ↦ hdvd i (Finset.mem_insert_of_mem hi))
    have hap := hp a (Finset.mem_insert_self a s)
    have hna : ¬ f a ∣ ∏ i ∈ s, f i ^ k i := by
      rw [prime_dvd_finset_prod' hap]; rintro ⟨j, hj, hdiv⟩
      exact hnd a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj)
        (fun h ↦ ha (h ▸ hj)) (hap.dvd_of_dvd_pow hdiv)
    obtain ⟨t, rfl⟩ := prime_pow_dvd_of_dvd_mul_not_dvd' hap hna
      (mul_comm (∏ i ∈ s, f i ^ k i) r ▸ hdvd a (Finset.mem_insert_self a s))
    exact ⟨t, by ring⟩

private lemma isHomogeneous_of_dvd_isHomogeneous' {K σ : Type*} [CommRing K]
    {a b : MvPolynomial σ K} {da db : ℕ} (ha : a.IsHomogeneous da) (hb : b.IsHomogeneous db)
    (hdvd : a ∣ b) : ∃ q : MvPolynomial σ K, q.IsHomogeneous (db - da) ∧ b = a * q := by
  classical
  by_cases hb0 : b = 0
  · exact ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, by simp [hb0]⟩
  obtain ⟨r, rfl⟩ := hdvd
  refine ⟨MvPolynomial.homogeneousComponent (db - da) r,
    MvPolynomial.homogeneousComponent_isHomogeneous _ _, ?_⟩
  have hsum : a * r = ∑ k ∈ Finset.range (r.totalDegree + 1),
      a * MvPolynomial.homogeneousComponent k r := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent (φ := r)]
    rw [Finset.mul_sum]
  have hcomp := congrArg (MvPolynomial.homogeneousComponent db) hsum
  rw [MvPolynomial.homogeneousComponent_of_mem hb, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    map_sum] at hcomp
  have hterm : ∀ k ∈ Finset.range (r.totalDegree + 1),
      MvPolynomial.homogeneousComponent db (a * MvPolynomial.homogeneousComponent k r) =
        if k = db - da ∧ da ≤ db then a * MvPolynomial.homogeneousComponent (db - da) r
        else 0 := by
    intro k _
    rw [MvPolynomial.homogeneousComponent_of_mem
      (ha.mul (MvPolynomial.homogeneousComponent_isHomogeneous k r))]
    split_ifs with h1 h2 h2
    · obtain ⟨rfl, _⟩ := h2; rfl
    · exfalso; apply h2; exact ⟨by omega, by omega⟩
    · exfalso; apply h1; omega
    · rfl
  rw [Finset.sum_congr rfl hterm] at hcomp
  by_cases hcond : db - da ∈ Finset.range (r.totalDegree + 1) ∧ da ≤ db
  · rw [Finset.sum_eq_single (db - da)] at hcomp
    · simpa [hcond.1, hcond.2] using hcomp
    · intro k _ hkne; simp [hkne]
    · intro hnot; exact (hnot hcond.1).elim
  · exfalso
    have hzero : (∑ x ∈ Finset.range (r.totalDegree + 1),
        if x = db - da ∧ da ≤ db then a * MvPolynomial.homogeneousComponent (db - da) r else 0) =
        0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ite_eq_right_iff.mpr ?_
      rintro ⟨rfl, hda⟩
      exact False.elim (hcond ⟨hk, hda⟩)
    rw [hzero] at hcomp
    exact hb0 hcomp

end UnbalancedHelpers

/-! ### 1. Balanced, Unbalanced, and Small-Multiplicity Multiarrangements -/

section StructureTheorems

variable {K V : Type*} [Field K]

/-- A `2`-dimensional multiarrangement `(A, k)` is *balanced* if every hyperplane satisfies
`2 * k H < ∑ J ∈ A, k J` (strictly less than half the total multiplicity). -/
@[expose] def IsBalancedMultiCentral [AddCommGroup V] [Module K V]
    (A : Finset (ℙ K (Dual K V))) (k : ℙ K (Dual K V) → ℕ) : Prop :=
  IsBalancedMulti A k

/-- `IsBalancedMultiCentral` coincides with the canonical balancedness predicate
`IsBalancedMulti`. -/
theorem isBalancedMultiCentral_iff_isBalancedMulti [AddCommGroup V] [Module K V]
    (A : Finset (ℙ K (Dual K V))) (k : ℙ K (Dual K V) → ℕ) :
    IsBalancedMultiCentral A k ↔ IsBalancedMulti A k :=
  Iff.rfl

@[simp, grind =]
theorem isBalancedMultiCentral_iff [AddCommGroup V] [Module K V]
    (A : Finset (ℙ K (Dual K V))) (k : ℙ K (Dual K V) → ℕ) :
    IsBalancedMultiCentral A k ↔ ∀ H ∈ A, 2 * k H < ∑ J ∈ A, k J :=
  isBalancedMulti_iff

/-- **Wakefield–Yuzvinsky unbalanced exponents**: if a `2`-dimensional central multiarrangement
`(A, k)` is unbalanced with `H ∈ A` and `∑ J ∈ A, k J ≤ 2 * k H`, then its multi-exponents are
`{k H, ∑ J ∈ A, k J - k H}`. -/
theorem multiExponents_of_unbalanced [AddCommGroup V] [Module K V] [Module.Finite K V]
    (hdim : finrank K V = 2) {A : Finset (ℙ K (Dual K V))} {k : ℙ K (Dual K V) → ℕ}
    {H : ℙ K (Dual K V)} (hH : H ∈ A) (hunb : ∑ J ∈ A, k J ≤ 2 * k H) :
    multiExponents A k = {k H, ∑ J ∈ A, k J - k H} :=
  multiExponents_of_half_le hdim k hH hunb

/-- **Exponent difference in the unbalanced case**:
if `H ∈ A` and `∑ J ∈ A, k J ≤ 2 * k H`, then `Δ(A, k) = 2 * k H - ∑ J ∈ A, k J`. -/
theorem multiExponentDiff_of_unbalanced [AddCommGroup V] [Module K V] [Module.Finite K V]
    (hdim : finrank K V = 2) {A : Finset (ℙ K (Dual K V))} {k : ℙ K (Dual K V) → ℕ}
    {H : ℙ K (Dual K V)} (hH : H ∈ A) (hunb : ∑ J ∈ A, k J ≤ 2 * k H) :
    multiExponentDiff A k = 2 * k H - ∑ J ∈ A, k J := by
  classical
  have hle_sum : k H ≤ ∑ J ∈ A, k J :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hH
  set s := ∑ J ∈ A, k J
  let d : Fin 2 → ℕ := ![k H, s - k H]
  have hexp : multiExponents A k = Finset.univ.val.map d := by
    rw [multiExponents_of_unbalanced hdim hH hunb,
      show (Finset.univ : Finset (Fin 2)).val = {(0 : Fin 2), 1} by decide]
    simp [d, s]
  rw [multiExponentDiff_eq_of_degrees hexp]
  have hd0 : d 0 = k H := rfl
  have hd1 : d 1 = s - k H := rfl
  rw [hd0, hd1]
  split_ifs with h <;> omega

private lemma x0_mul_eq_x1_mul_iff {f g : MvPolynomial (Fin 2) K}
    (h : X 0 * g = X 1 * f) : ∃ q : MvPolynomial (Fin 2) K, f = X 0 * q ∧ g = X 1 * q := by
  have h0ne : (LinearMap.proj (R := K) (0 : Fin 2) : Dual K (Fin 2 → K)) ≠ 0 := fun h0 ↦ by
    have := LinearMap.congr_fun h0 (Pi.single 0 (1 : K)); simp at this
  have hp0 : Prime (X 0 : MvPolynomial (Fin 2) K) := by
    simpa [linearPoly_proj] using prime_linearPoly (K := K) (σ := Fin 2) h0ne
  have hnot0 : ¬ ((X 0 : MvPolynomial (Fin 2) K) ∣ X 1) := by
    intro ⟨r, hr⟩
    have := congrArg (MvPolynomial.eval ![0, 1]) hr
    simp at this
  obtain ⟨q, hqf⟩ := (hp0.dvd_or_dvd ⟨g, h.symm⟩).resolve_left hnot0
  refine ⟨q, hqf, mul_left_cancel₀ (MvPolynomial.X_ne_zero 0) (by rw [h, hqf]; ring)⟩

/-- **Wakefield–Yuzvinsky small-multiplicity exponents**: if a `2`-dimensional central
multiarrangement `(A, k)` satisfies `1 ≤ k H` for all `H ∈ A` and `∑ H ∈ A, k H ≤ 2 * A.card - 2`
(with `2 ≤ A.card`), then `multiExponents A k = {∑ H ∈ A, k H - A.card + 1, A.card - 1}`. -/
theorem multiExponents_of_sum_le [AddCommGroup V] [Module K V] [Module.Finite K V]
    (hdim : finrank K V = 2) {A : Finset (ℙ K (Dual K V))} {k : ℙ K (Dual K V) → ℕ}
    (hkpos : ∀ H ∈ A, 1 ≤ k H) (hcard : 2 ≤ A.card) (hsum : ∑ H ∈ A, k H ≤ 2 * A.card - 2) :
    multiExponents A k = {∑ H ∈ A, k H - A.card + 1, A.card - 1} := by
  classical
  let e : V ≃ₗ[K] (Fin 2 → K) := (Module.finBasisOfFinrankEq K V hdim).equivFun
  let B := mapCentral e A
  let m := k ∘ mapDual e.symm
  have hmpos : ∀ H ∈ B, 1 ≤ m H := fun H hH ↦ by
    obtain ⟨J, hJ, rfl⟩ := (mem_mapCentral_iff_exists e).mp hH
    simpa [m, ← mapDual_symm] using hkpos J hJ
  have hBcard : B.card = A.card := card_mapCentral e A
  have hm_sum : ∑ H ∈ B, m H = ∑ H ∈ A, k H := by
    dsimp only [B, m]
    rw [mapCentral_def, Finset.sum_map]
    refine Finset.sum_congr rfl fun H _ ↦ ?_
    change k (mapDual e.symm (mapDual e H)) = k H
    rw [← mapDual_symm, Equiv.symm_apply_apply]
  have hA_card_le_sum : A.card ≤ ∑ H ∈ A, k H := by
    simpa using Finset.card_nsmul_le_sum A k 1 fun H hH ↦ hkpos H hH
  set Q₀ : MvPolynomial (Fin 2) K := ∏ H ∈ B, linearPoly H.rep ^ (m H - 1)
  have hQ₀_hom : Q₀.IsHomogeneous (∑ H ∈ B, (m H - 1)) :=
    MvPolynomial.IsHomogeneous.prod B (fun H ↦ linearPoly H.rep ^ (m H - 1))
      (fun H ↦ m H - 1) fun H _ ↦ by
        simpa [one_mul] using (isHomogeneous_linearPoly H.rep).pow (m H - 1)
  have hdegQ₀ : ∑ H ∈ B, (m H - 1) = ∑ H ∈ A, k H - A.card := by
    have hsum1 : ∑ H ∈ B, m H = (∑ H ∈ B, (m H - 1)) + B.card := by
      calc ∑ H ∈ B, m H = ∑ H ∈ B, ((m H - 1) + 1) :=
            Finset.sum_congr rfl fun H hH ↦ (Nat.sub_add_cancel (hmpos H hH)).symm
        _ = (∑ H ∈ B, (m H - 1)) + ∑ _H ∈ B, 1 := Finset.sum_add_distrib
        _ = (∑ H ∈ B, (m H - 1)) + B.card := by simp
    omega
  have hQ₀_ne : Q₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun H _ ↦
    pow_ne_zero _ (mt linearPoly_eq_zero_iff.mp H.rep_ne_zero)
  let θ₀ : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
    Q₀ • eulerDeriv K (Fin 2)
  have hθ₀_deg : IsHomogeneousDeriv θ₀ (∑ H ∈ A, k H - A.card + 1) := by
    have hhom := isHomogeneousDeriv_smul hQ₀_hom
      (isHomogeneousDeriv_eulerDeriv (K := K) (σ := Fin 2))
    rwa [hdegQ₀] at hhom
  have hθ₀_mem : θ₀ ∈ logDerMultiSubmodule B m := by
    rw [mem_logDerMultiSubmodule_iff]; intro H hH
    have heul : linearPoly H.rep ^ 1 ∣ eulerDeriv K (Fin 2) (linearPoly H.rep) := by
      rw [pow_one, eulerDeriv_of_isHomogeneous (isHomogeneous_linearPoly H.rep), one_nsmul]
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      ← Nat.sub_add_cancel (hmpos H hH), pow_add]
    exact mul_dvd_mul (Finset.dvd_prod_of_mem (fun J ↦ linearPoly J.rep ^ (m J - 1)) hH) heul
  obtain ⟨η, d, hηd, hdet, hsum_d⟩ := exists_homogeneous_basis_fin2 B m
  have hexp_A : multiExponents A k = Finset.univ.val.map d :=
    multiExponents_eq_of_saitoBasis e hηd hdet
  have hpair : (Finset.univ : Finset (Fin 2)).val.map d = {d 0, d 1} := by
    rw [show (Finset.univ : Finset (Fin 2)).val = {(0 : Fin 2), 1} by decide]
    simp
  have hsum_A : ∑ H ∈ A, k H = d 0 + d 1 := by omega
  have hmin_le : min (d 0) (d 1) ≤ ∑ H ∈ A, k H - A.card + 1 := by
    rw [min_deg_le_iff_exists_deriv_fin2 B m hηd hdet]
    refine ⟨θ₀, hθ₀_mem, fun h0 ↦ hQ₀_ne ?_, hθ₀_deg⟩
    have hx := congrArg (fun D ↦ D (X 0)) h0
    simp only [θ₀, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, zero_apply,
      eulerDeriv_X, mul_eq_zero, MvPolynomial.X_ne_zero, or_false] at hx
    exact hx
  have hmin_ge : ∑ H ∈ A, k H - A.card + 1 ≤ min (d 0) (d 1) := by
    by_contra hlt
    have hlt_lt : min (d 0) (d 1) < ∑ H ∈ A, k H - A.card + 1 := by omega
    have hlt_card : min (d 0) (d 1) < A.card - 1 := by omega
    obtain ⟨θ, dθ, hθ_mem, hlt_dθ, hlt_dθ2, hθ_ne0, hθ_hom⟩ :
        ∃ (θ : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) (dθ : ℕ),
          θ ∈ logDerMultiSubmodule B m ∧ dθ < A.card - 1 ∧
            dθ < ∑ H ∈ A, k H - A.card + 1 ∧ θ ≠ 0 ∧ IsHomogeneousDeriv θ dθ := by
      rcases le_or_gt (d 0) (d 1) with h01 | h10
      · exact ⟨η 0, d 0, (hηd 0).1, by rw [min_eq_left h01] at hlt_card; exact hlt_card,
          by rw [min_eq_left h01] at hlt_lt; exact hlt_lt,
          fun h0 ↦ (linearIndependent_of_det_saitoMatrix_ne_zero fun hd0 ↦
            multiDefiningPoly_ne_zero B m (by
              obtain ⟨u, hu⟩ := hdet; rw [hd0, zero_mul] at hu; exact hu.symm)).ne_zero 0 h0,
          (hηd 0).2⟩
      · exact ⟨η 1, d 1, (hηd 1).1, by rw [min_eq_right h10.le] at hlt_card; exact hlt_card,
          by rw [min_eq_right h10.le] at hlt_lt; exact hlt_lt,
          fun h0 ↦ (linearIndependent_of_det_saitoMatrix_ne_zero fun hd0 ↦
            multiDefiningPoly_ne_zero B m (by
              obtain ⟨u, hu⟩ := hdet; rw [hd0, zero_mul] at hu; exact hu.symm)).ne_zero 1 h0,
          (hηd 1).2⟩
    set W : MvPolynomial (Fin 2) K := X 0 * θ (X 1) - X 1 * θ (X 0)
    have hW_hom : W.IsHomogeneous (dθ + 1) := by
      have h1 := (MvPolynomial.isHomogeneous_X K (0 : Fin 2)).mul
        ((isHomogeneousDeriv_iff.mp hθ_hom) 1)
      have h2 := (MvPolynomial.isHomogeneous_X K (1 : Fin 2)).mul
        ((isHomogeneousDeriv_iff.mp hθ_hom) 0)
      simpa [add_comm] using h1.sub h2
    have hW_dvd : (∏ H ∈ B, linearPoly H.rep) ∣ W := by
      simpa using prod_pow_dvd_of_forall_pow_dvd' (k := fun _ ↦ 1) (s := B)
        (f := fun H ↦ linearPoly H.rep)
        (fun H _ ↦ prime_linearPoly H.rep_ne_zero)
        (fun H₁ _ H₂ _ hne hdiv ↦ hne (by
          have ha := (irreducible_linearPoly H₁.rep_ne_zero).associated_of_dvd
            (irreducible_linearPoly H₂.rep_ne_zero) hdiv
          rwa [associated_linearPoly_iff H₁.rep_ne_zero H₂.rep_ne_zero,
            H₁.mk_rep, H₂.mk_rep] at ha))
        fun H hH ↦ by
          have hH_dvd : linearPoly H.rep ∣ θ (linearPoly H.rep) := by
            have h1 := (pow_dvd_pow (linearPoly H.rep) (hmpos H hH)).trans
              ((mem_logDerMultiSubmodule_iff.mp hθ_mem) H hH)
            rwa [pow_one] at h1
          have hlin_val : θ (linearPoly H.rep) =
              C (H.rep (Pi.single 0 1)) * θ (X 0) + C (H.rep (Pi.single 1 1)) * θ (X 1) := by
            rw [deriv_apply_linearPoly, Fin.sum_univ_two]
          have hid1 : C (H.rep (Pi.single 1 1)) * W =
              X 0 * θ (linearPoly H.rep) - θ (X 0) * linearPoly H.rep := by
            rw [hlin_val, linearPoly_fin2_eq]; dsimp only [W]; ring
          have hid0 : C (H.rep (Pi.single 0 1)) * W =
              linearPoly H.rep * θ (X 1) - X 1 * θ (linearPoly H.rep) := by
            rw [hlin_val, linearPoly_fin2_eq]; dsimp only [W]; ring
          have hdiv1 : linearPoly H.rep ∣ C (H.rep (Pi.single 1 1)) * W :=
            hid1 ▸ dvd_sub (dvd_mul_of_dvd_right hH_dvd _) (dvd_mul_left _ _)
          have hdiv0 : linearPoly H.rep ∣ C (H.rep (Pi.single 0 1)) * W :=
            hid0 ▸ dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right hH_dvd _)
          have hne01 : H.rep (Pi.single 0 1) ≠ 0 ∨ H.rep (Pi.single 1 1) ≠ 0 := by
            by_contra hall; push Not at hall
            apply H.rep_ne_zero; apply linearPoly_injective
            rw [linearPoly_fin2_eq, hall.1, hall.2, map_zero, zero_mul, zero_mul, add_zero,
              linearPoly_zero]
          rcases hne01 with ha0 | hb0
          · have hcu : IsUnit (C (H.rep (Pi.single 0 1)) : MvPolynomial (Fin 2) K) :=
              (isUnit_iff_ne_zero.mpr ha0).map (C : K →+* MvPolynomial (Fin 2) K)
            simpa [pow_one] using hcu.dvd_mul_left.mp hdiv0
          · have hcu : IsUnit (C (H.rep (Pi.single 1 1)) : MvPolynomial (Fin 2) K) :=
              (isUnit_iff_ne_zero.mpr hb0).map (C : K →+* MvPolynomial (Fin 2) K)
            simpa [pow_one] using hcu.dvd_mul_left.mp hdiv1
    have hW0 : W = 0 := by
      by_contra hWne
      have hdeg_W : W.totalDegree = dθ + 1 := hW_hom.totalDegree hWne
      have hP_ne : (∏ H ∈ B, linearPoly H.rep) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun H _ ↦ mt linearPoly_eq_zero_iff.mp H.rep_ne_zero
      have hP_hom : (∏ H ∈ B, linearPoly H.rep).IsHomogeneous B.card := by
        simpa using MvPolynomial.IsHomogeneous.prod B (fun H ↦ linearPoly H.rep) (fun _ ↦ 1)
          fun H _ ↦ isHomogeneous_linearPoly H.rep
      have hdeg_P : (∏ H ∈ B, linearPoly H.rep).totalDegree = B.card :=
        hP_hom.totalDegree hP_ne
      obtain ⟨r, hr⟩ := hW_dvd
      have hr0 : r ≠ 0 := fun h0 ↦ hWne (by simp [hr, h0])
      have htd := congrArg MvPolynomial.totalDegree hr
      rw [hdeg_W, MvPolynomial.totalDegree_mul_of_isDomain hP_ne hr0, hdeg_P] at htd
      omega
    obtain ⟨f, hf0, hf1⟩ := x0_mul_eq_x1_mul_iff (sub_eq_zero.mp hW0)
    have hθ_eq : θ = f • eulerDeriv K (Fin 2) := deriv_ext_X fun i ↦ by
      fin_cases i
      · simp [hf0, mul_comm]
      · simp [hf1, mul_comm]
    have hf0_ne : f ≠ 0 := fun h0 ↦ hθ_ne0 (by rw [hθ_eq, h0, zero_smul])
    have hX0_hom : (X 0 : MvPolynomial (Fin 2) K).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X K (0 : Fin 2)
    have hθ0_hom := (isHomogeneousDeriv_iff.mp hθ_hom) 0
    have h1_le_d : 1 ≤ dθ := by
      have hne0 : θ (X 0) ≠ 0 := by
        rw [hf0]; exact mul_ne_zero (MvPolynomial.X_ne_zero 0) hf0_ne
      have ht := hθ0_hom.totalDegree hne0
      rw [hf0, MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero 0) hf0_ne,
        MvPolynomial.totalDegree_X] at ht
      omega
    obtain ⟨f', hf'_hom, hf'_eq⟩ := isHomogeneous_of_dvd_isHomogeneous' hX0_hom hθ0_hom ⟨f, hf0⟩
    have hf_eq : f = f' := mul_left_cancel₀ (MvPolynomial.X_ne_zero 0) (hf0.symm.trans hf'_eq)
    have hf_hom : f.IsHomogeneous (dθ - 1) := hf_eq ▸ hf'_hom
    have hQ₀_dvd : Q₀ ∣ f := by
      refine prod_pow_dvd_of_forall_pow_dvd' (k := fun H ↦ m H - 1) (s := B)
        (f := fun H ↦ linearPoly H.rep)
        (fun H _ ↦ prime_linearPoly H.rep_ne_zero)
        (fun H₁ _ H₂ _ hne hdiv ↦ hne (by
          have ha := (irreducible_linearPoly H₁.rep_ne_zero).associated_of_dvd
            (irreducible_linearPoly H₂.rep_ne_zero) hdiv
          rwa [associated_linearPoly_iff H₁.rep_ne_zero H₂.rep_ne_zero,
            H₁.mk_rep, H₂.mk_rep] at ha))
        fun H hH ↦ ?_
      have hH_mem := (mem_logDerMultiSubmodule_iff.mp hθ_mem) H hH
      rw [hθ_eq, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        eulerDeriv_of_isHomogeneous (isHomogeneous_linearPoly H.rep), one_nsmul,
        ← Nat.sub_add_cancel (hmpos H hH), pow_add, pow_one] at hH_mem
      exact (mul_dvd_mul_iff_right (mt linearPoly_eq_zero_iff.mp H.rep_ne_zero)).mp hH_mem
    obtain ⟨q, hq⟩ := hQ₀_dvd
    have hq0 : q ≠ 0 := fun h0 ↦ hf0_ne (by simp [hq, h0])
    have htd := congrArg MvPolynomial.totalDegree hq
    rw [hf_hom.totalDegree hf0_ne, MvPolynomial.totalDegree_mul_of_isDomain hQ₀_ne hq0,
      hQ₀_hom.totalDegree hQ₀_ne, hdegQ₀] at htd
    have hsum_k := hlt_dθ2
    omega
  rw [hexp_A, hpair]
  rcases le_or_gt (d 0) (d 1) with h01 | h10
  · have hd0 : d 0 = ∑ H ∈ A, k H - A.card + 1 := by
      have : min (d 0) (d 1) = d 0 := min_eq_left h01
      omega
    have hd1 : d 1 = A.card - 1 := by omega
    rw [hd0, hd1]
  · have hd1 : d 1 = ∑ H ∈ A, k H - A.card + 1 := by
      have : min (d 0) (d 1) = d 1 := min_eq_right h10.le
      omega
    have hd0 : d 0 = A.card - 1 := by omega
    rw [hd0, hd1, Multiset.pair_comm]

end StructureTheorems

end HyperplaneArrangement
