/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
public import TauCeti.FieldTheory.FunctionField.Different.Hurwitz
public import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
public import TauCeti.FieldTheory.FunctionField.Place.BoundedDegree
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Inertia
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Automorphism
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
public import PaperLib.NumberTheory.FunctionField.ZetaSeries

/-!
# Bombieri–Stepanov Elementary Upper and Lower Bounds for Function Fields

This module implements Bombieri's elementary proof (following Stichtenoth, §5.2) of the
upper and lower bounds on rational places of an algebraic function field over a finite
field of square order $q = r^2$ with $r > (g + 1)^2$.

## Main results

* `TauCeti.sum_degree_frobTwist_le`: for any $k$-automorphism $\sigma$ of $F$, the sum
  of degrees of places $P$ at which $\sigma(x) \equiv x^q \pmod{P}$ for all $x \in \mathcal{O}_P$
  is at most $q + 2 g r + 1$.
* `TauCeti.natCard_rationalPlaces_le_of_isSquare`: $N_1(F / k) \le q + 2 g r$.
* `TauCeti.finrank_mul_card_add_one_le_of_galois`: Galois-covering lower bound on
  $N_1(F / k)$ inside a finite Galois extension $E / k(x)$.
-/

public section

namespace TauCeti

open AlgebraicGeometry

universe u v w

/-! ### 1. Square cardinality of a finite field and Frobenius power -/

section SquareCard

private lemma exists_prime_pow_eq_of_card_eq_sq {k : Type u} [Field k] [Finite k]
    {r : ℕ} (hq : Nat.card k = r ^ 2) :
    ∃ (p a : ℕ), p.Prime ∧ CharP k p ∧ r = p ^ a := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  obtain ⟨p, hchar, n, hp, hcard⟩ := FiniteField.card' k
  have hcard_eq : r ^ 2 = p ^ (n : ℕ) := by
    rw [← hq, Nat.card_eq_fintype_card]; exact hcard
  have hfac := congrArg (fun m ↦ m.factorization p) hcard_eq
  simp only [Nat.factorization_pow, smul_apply, smul_eq_mul,
    hp.factorization_self, mul_one] at hfac
  have hrpos : 0 < r := by
    by_contra h
    have hr0 : r = 0 := by omega
    rw [hr0, zero_pow (by omega)] at hcard_eq
    exact (pow_ne_zero _ hp.ne_zero) hcard_eq.symm
  have hdvd : 2 ∣ (n : ℕ) := ⟨r.factorization p, hfac.symm⟩
  obtain ⟨a, ha⟩ := hdvd
  have hsq : r ^ 2 = (p ^ a) ^ 2 := by
    rw [hcard_eq, ha, mul_comm, pow_mul]
  have hr_eq : r = p ^ a := by
    nlinarith [Nat.zero_le r, Nat.zero_le (p ^ a)]
  exact ⟨p, a, hp, hchar, hr_eq⟩

private lemma sum_pow_eq_pow_sum_of_card_eq_sq {k : Type u} {F : Type v}
    [Field k] [Finite k] [Field F] [Algebra k F]
    {r : ℕ} (hq : Nat.card k = r ^ 2) {ι : Type*} (s : Finset ι) (f : ι → F) :
    (∑ i ∈ s, f i) ^ r = ∑ i ∈ s, (f i) ^ r := by
  obtain ⟨p, a, hp, hchar, rfl⟩ := exists_prime_pow_eq_of_card_eq_sq hq
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : CharP k p := hchar
  let _ : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  exact map_sum (iterateFrobenius F p a) f s

private lemma pow_sq_eq_self_of_card_eq_sq {k : Type u} [Field k] [Finite k]
    {r : ℕ} (hq : Nat.card k = r ^ 2) (c : k) : (c ^ r) ^ r = c := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  rw [← pow_mul, ← sq, ← hq, Nat.card_eq_fintype_card]
  exact FiniteField.pow_card c

end SquareCard

/-! ### 2. Distinct pole-order subset in $\mathcal{L}(m Q)$ -/

section PoleOrderSubset

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

private lemma exists_finset_card_eq_dim_and_injOn_ord
    (hF : IsFunctionField k F) (Q : Place k F) (hQ : Q.degree = 1) (m : ℕ) :
    ∃ S : Finset F,
      S.card = Divisor.dim ((m : ℤ) • WeilDivisor.ofPoint Q) ∧
      (∀ u ∈ S, u ∈ riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint Q) ∧
        u ≠ 0 ∧ -(m : ℤ) ≤ Q.ord u ∧ Q.ord u ≤ 0) ∧
      Set.InjOn Q.ord (S : Set F) := by
  classical
  induction m with
  | zero =>
    have hneg : riemannRochSpace (-WeilDivisor.ofPoint Q) = ⊥ :=
      riemannRochSpace_eq_bot_of_degree_neg hF (by
        rw [Divisor.degree_neg, Divisor.degree_ofPoint, hQ]; omega)
    have hdim0 : Divisor.dim (-WeilDivisor.ofPoint Q) = 0 := by
      rw [Divisor.dim_def, hneg, finrank_bot]
    have hle : Divisor.dim (0 : Divisor k F) ≤ 1 := by
      have h2 := Divisor.dim_le_dim_add_degree_sub hF
        (D := -WeilDivisor.ofPoint Q) (E := 0) (neg_nonpos.mpr (WeilDivisor.ofPoint_nonneg Q))
      rw [Divisor.degree_zero, Divisor.degree_neg, Divisor.degree_ofPoint, hQ] at h2
      omega
    have hge : 1 ≤ Divisor.dim (0 : Divisor k F) := by
      rw [Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF]
      exact (Submodule.ne_bot_iff _).mpr
        ⟨1, one_mem_riemannRochSpace_iff.mpr le_rfl, one_ne_zero⟩
    have hdim0_eq : Divisor.dim (0 : Divisor k F) = 1 := le_antisymm hle hge
    refine ⟨{1}, by simp [hdim0_eq], ?_, by simp [Set.InjOn]⟩
    intro u hu
    rw [Finset.mem_singleton] at hu
    subst hu
    refine ⟨by simp, one_ne_zero, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨S, hScard, hSmem, hSinj⟩ := ih
    set Dm : Divisor k F := (m : ℤ) • WeilDivisor.ofPoint Q
    set Dmp : Divisor k F := ((m + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint Q
    have hDmp_eq : Dmp = Dm + WeilDivisor.ofPoint Q := by
      simp only [Dmp, Dm, Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]
    have hleD : Dm ≤ Dmp := by
      rw [hDmp_eq]; exact le_add_of_nonneg_right (WeilDivisor.ofPoint_nonneg Q)
    have hdim_le : Divisor.dim Dmp ≤ Divisor.dim Dm + 1 := by
      have h := Divisor.dim_le_dim_add_degree_sub hF hleD
      have hdeg_diff : Divisor.degree Dmp - Divisor.degree Dm = 1 := by
        rw [hDmp_eq, Divisor.degree_add, Divisor.degree_ofPoint, hQ]; omega
      omega
    have hdim_ge : Divisor.dim Dm ≤ Divisor.dim Dmp := Divisor.dim_mono hF hleD
    by_cases hstep : Divisor.dim Dmp = Divisor.dim Dm
    · refine ⟨S, by rw [hScard, hstep], ?_, hSinj⟩
      intro u hu
      obtain ⟨hmem, hne, hlo, hhi⟩ := hSmem u hu
      exact ⟨riemannRochSpace_mono hleD hmem, hne, by omega, hhi⟩
    · have hdim_eq : Divisor.dim Dmp = Divisor.dim Dm + 1 := by omega
      have hlt : riemannRochSpace Dm < riemannRochSpace Dmp := by
        refine lt_of_le_of_ne (riemannRochSpace_mono hleD) fun heq ↦ hstep ?_
        rw [Divisor.dim_def, Divisor.dim_def, heq]
      obtain ⟨w, hwDmp, hwNot⟩ := exists_mem_notMem_of_lt hlt
      have hwSub : w ∉ riemannRochSpace (Dmp - WeilDivisor.ofPoint Q) := by
        rwa [hDmp_eq, add_sub_cancel_right]
      have hwne : w ≠ 0 := fun h0 ↦ hwNot (h0 ▸ Submodule.zero_mem _)
      have hword : Q.ord w = -((m + 1 : ℕ) : ℤ) := by
        have h := Divisor.ord_eq_neg_coeff_of_not_mem_sub_ofPoint hwDmp hwSub
        simpa [Dmp] using h
      have hwNotS : w ∉ S := fun hwS ↦ by
        have := (hSmem w hwS).2.2.1
        omega
      refine ⟨insert w S, by rw [Finset.card_insert_of_notMem hwNotS, hScard, hdim_eq], ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huS
        · exact ⟨hwDmp, hwne, by omega, by omega⟩
        · obtain ⟨hmem, hne, hlo, hhi⟩ := hSmem u huS
          exact ⟨riemannRochSpace_mono hleD hmem, hne, by omega, hhi⟩
      · intro u₁ hu₁ u₂ hu₂ heq
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu₁) with rfl | h1 <;>
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu₂) with rfl | h2
        · rfl
        · exfalso; have := (hSmem u₂ h2).2.2.1; omega
        · exfalso; have := (hSmem u₁ h1).2.2.1; omega
        · exact hSinj h1 h2 heq

end PoleOrderSubset

/-! ### 3. Bombieri's twisted Frobenius upper bound -/

section BombieriUpper

variable {k : Type u} {F : Type v} [Field k] [Finite k] [Field F] [Algebra k F]

private lemma linearIndependent_mul_pow_of_injOn_ord
    {Q : Place k F} {r m : ℕ} (hq : Nat.card k = r ^ 2) (hm : m < r)
    {S : Finset F}
    (hS : ∀ u ∈ S, u ≠ 0 ∧ -(m : ℤ) ≤ Q.ord u ∧ Q.ord u ≤ 0)
    (hSinj : Set.InjOn Q.ord (S : Set F))
    {T : Finset F} (hT : LinearIndependent k (fun v : T ↦ (v : F))) :
    LinearIndependent k (fun p : S × T ↦ (p.1 : F) * ((p.2 : F) ^ r)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  -- Regroup as `∑ u ∈ S, u * w_u ^ r = 0` where `w_u = ∑ v ∈ T, (c (u, v) ^ r) • v`.
  have hsum : ∑ u : S, (u : F) * (∑ v : T, (c (u, v) ^ r) • (v : F)) ^ r = 0 := by
    rw [← hc, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [sum_pow_eq_pow_sum_of_card_eq_sq hq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Algebra.smul_def, mul_pow, ← map_pow, pow_sq_eq_self_of_card_eq_sq hq,
      ← Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
    ring
  -- Show each `w_u = 0` using strict valuation mod `r` at `Q`.
  have hw0 : ∀ u : S, ∑ v : T, (c (u, v) ^ r) • (v : F) = 0 := by
    by_contra hnot
    push Not at hnot
    let A : Finset S := Finset.univ.filter fun u ↦ ∑ v : T, (c (u, v) ^ r) • (v : F) ≠ 0
    have hAne : A.Nonempty := by
      obtain ⟨u, hu⟩ := hnot
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
    let g : S → F := fun u ↦ (u : F) * (∑ v : T, (c (u, v) ^ r) • (v : F)) ^ r
    have hg_ne : ∀ u ∈ A, g u ≠ 0 := fun u hu ↦
      mul_ne_zero (hS u u.property).1 (pow_ne_zero r (Finset.mem_filter.mp hu).2)
    have hord_inj : ∀ u₁ ∈ A, ∀ u₂ ∈ A, u₁ ≠ u₂ → Q.ord (g u₁) ≠ Q.ord (g u₂) := by
      intro u₁ hu₁ u₂ hu₂ hne heq
      have hw1 : ∑ v : T, (c (u₁, v) ^ r) • (v : F) ≠ 0 := (Finset.mem_filter.mp hu₁).2
      have hw2 : ∑ v : T, (c (u₂, v) ^ r) • (v : F) ≠ 0 := (Finset.mem_filter.mp hu₂).2
      have ho1 : Q.ord (g u₁) =
          Q.ord (u₁ : F) + (r : ℤ) * Q.ord (∑ v : T, (c (u₁, v) ^ r) • (v : F)) := by
        simp only [g]
        rw [Q.ord_mul (hS u₁ u₁.property).1 (pow_ne_zero r hw1), Q.ord_pow _ r]
      have ho2 : Q.ord (g u₂) =
          Q.ord (u₂ : F) + (r : ℤ) * Q.ord (∑ v : T, (c (u₂, v) ^ r) • (v : F)) := by
        simp only [g]
        rw [Q.ord_mul (hS u₂ u₂.property).1 (pow_ne_zero r hw2), Q.ord_pow _ r]
      rw [ho1, ho2] at heq
      have hdiff : (r : ℤ) ∣ Q.ord (u₁ : F) - Q.ord (u₂ : F) := by
        refine ⟨Q.ord (∑ v : T, (c (u₂, v) ^ r) • (v : F)) -
          Q.ord (∑ v : T, (c (u₁, v) ^ r) • (v : F)), ?_⟩
        linarith
      have h1 := hS u₁ u₁.property
      have h2 := hS u₂ u₂.property
      have hord_eq : Q.ord (u₁ : F) = Q.ord (u₂ : F) := by
        obtain ⟨q', hq'⟩ := hdiff
        have hlt : -(r : ℤ) < Q.ord (u₁ : F) - Q.ord (u₂ : F) := by omega
        have hgt : Q.ord (u₁ : F) - Q.ord (u₂ : F) < (r : ℤ) := by omega
        have hq0 : q' = 0 := by nlinarith
        rw [hq0, mul_zero] at hq'
        omega
      exact hne (Subtype.ext (hSinj u₁.property u₂.property hord_eq))
    obtain ⟨u₀, hu₀A, hu₀min⟩ := Finset.exists_min_image A (fun u ↦ Q.ord (g u)) hAne
    have hsumA : ∑ u ∈ A, g u = 0 := by
      rw [← hsum]
      refine Finset.sum_subset (Finset.subset_univ A) fun u _ huA ↦ ?_
      have hw : ∑ v : T, (c (u, v) ^ r) • (v : F) = 0 := by
        by_contra h
        exact huA (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
      have hr0 : r ≠ 0 := by omega
      change (u : F) * (∑ v : T, (c (u, v) ^ r) • (v : F)) ^ r = 0
      rw [hw, zero_pow hr0, mul_zero]
    have hlt_all : ∀ u ∈ A, u ≠ u₀ → Q.ord (g u₀) < Q.ord (g u) := fun u hu hne ↦
      lt_of_le_of_ne (hu₀min u hu) (hord_inj u₀ hu₀A u hu hne.symm)
    exact Q.sum_ne_zero_of_forall_ord_lt hu₀A (hg_ne u₀ hu₀A) hlt_all hsumA
  intro ⟨u, v⟩
  have hlin := (Fintype.linearIndependent_iff.mp hT) (fun v' ↦ c (u, v') ^ r) (hw0 u) v
  exact eq_zero_of_pow_eq_zero hlin

omit [Finite k] in
private lemma valuation_mul_lt_one_of_mem_integers (P : Place k F) {a b : F}
    (ha : a ∈ P.integers) (hb : P.valuation b < 1) : P.valuation (a * b) < 1 := by
  by_cases ha0 : a = 0
  · rw [ha0, zero_mul, map_zero]; exact zero_lt_one
  by_cases hb0 : b = 0
  · rw [hb0, mul_zero, map_zero]; exact zero_lt_one
  have ho_a : 0 ≤ P.ord a := P.mem_integers_iff_ord_nonneg.mp ha
  have ho_b : 0 < P.ord b := (P.valuation_lt_one_iff_ord_pos hb0).mp hb
  refine (P.valuation_lt_one_iff_ord_pos (mul_ne_zero ha0 hb0)).mpr ?_
  rw [P.ord_mul ha0 hb0]
  omega

omit [Finite k] in
private lemma sum_degree_le_of_mem_riemannRochSpace_ofPoint
    (hF : IsFunctionField k F) (Q : Place k F) (hQ : Q.degree = 1) (N : ℕ)
    (T : Finset (Place k F)) {z : F} (hz_ne : z ≠ 0)
    (hz_mem : z ∈ riemannRochSpace ((N : ℤ) • WeilDivisor.ofPoint Q))
    (hz_ord_pos : ∀ P ∈ T, 0 < P.ord z) :
    ∑ P ∈ T, P.degree ≤ N := by
  have hsum_le :
      (∑ P ∈ T, (P.degree : ℤ)) ≤ Divisor.degree (Divisor.zeros hF (Units.mk0 z hz_ne)) := by
    rw [Divisor.degree_eq_sum_support]
    have hsub : T ⊆ (Divisor.zeros hF (Units.mk0 z hz_ne)).support := fun P hP ↦
      (Divisor.mem_support_zeros_iff hF).mpr (by simpa using hz_ord_pos P hP)
    calc ∑ P ∈ T, (P.degree : ℤ)
        ≤ ∑ P ∈ T, (Divisor.zeros hF (Units.mk0 z hz_ne)) P * (P.degree : ℤ) := by
          refine Finset.sum_le_sum fun P hP ↦ ?_
          have hord1 : 1 ≤ P.ord z := hz_ord_pos P hP
          have hcoeff : (Divisor.zeros hF (Units.mk0 z hz_ne)) P = P.ord z := by
            change (Divisor.zeros hF (Units.mk0 z hz_ne)).coeff P = P.ord z
            rw [Divisor.coeff_zeros, Units.val_mk0, max_eq_left (by omega)]
          rw [hcoeff]
          exact le_mul_of_one_le_left (Nat.cast_nonneg _) hord1
      _ ≤ ∑ P ∈ (Divisor.zeros hF (Units.mk0 z hz_ne)).support,
            (Divisor.zeros hF (Units.mk0 z hz_ne)) P * (P.degree : ℤ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun P hP _ ↦ ?_
          have hpos : 0 < P.ord z := (Divisor.mem_support_zeros_iff hF).mp hP
          have hcoeff : (Divisor.zeros hF (Units.mk0 z hz_ne)) P = P.ord z := by
            change (Divisor.zeros hF (Units.mk0 z hz_ne)).coeff P = P.ord z
            rw [Divisor.coeff_zeros, Units.val_mk0, max_eq_left hpos.le]
          rw [hcoeff]
          exact mul_nonneg hpos.le (Nat.cast_nonneg _)
  have hpoles_le : Divisor.poles hF (Units.mk0 z hz_ne) ≤ (N : ℤ) • WeilDivisor.ofPoint Q := by
    intro P
    change (Divisor.poles hF (Units.mk0 z hz_ne)).coeff P ≤
      ((N : ℤ) • WeilDivisor.ofPoint Q).coeff P
    rw [Divisor.coeff_poles, Units.val_mk0]
    have hmem := (mem_riemannRochSpace_iff_neg_le_ord hz_ne).mp hz_mem P
    have hDnn : 0 ≤ ((N : ℤ) • WeilDivisor.ofPoint Q).coeff P := by
      by_cases hPQ : P = Q
      · subst hPQ
        rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one]
        exact Nat.cast_nonneg _
      · rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hPQ, mul_zero]
    exact max_le (by omega) hDnn
  have hdeg_poles : Divisor.degree (Divisor.zeros hF (Units.mk0 z hz_ne)) ≤ (N : ℤ) := by
    rw [Divisor.degree_zeros_eq_degree_poles hF]
    calc Divisor.degree (Divisor.poles hF (Units.mk0 z hz_ne))
        ≤ Divisor.degree ((N : ℤ) • WeilDivisor.ofPoint Q) := Divisor.degree_le_of_le hpoles_le
      _ = (N : ℤ) := by
          rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, hQ, Nat.cast_one, mul_one]
  have hfinal_int : (∑ P ∈ T, (P.degree : ℤ)) ≤ (N : ℤ) := hsum_le.trans hdeg_poles
  exact_mod_cast hfinal_int

/-- **Bombieri's $\sigma$-twisted Frobenius upper bound** (Stichtenoth, Lemma 5.2.4 / §5.2):
for a function field `F / k` with exact finite constant field `k` of square order `q = r^2`
satisfying `(g + 1)^2 < r`, a rational place `Q`, and any `k`-automorphism `σ` of `F`, the
sum of degrees of places `P` outside `{Q, σ • Q}` satisfying `σ(x) ≡ x^q (mod P)` for all
`x ∈ 𝒪_P` is at most `q + (2 g + 1) r - 1`. -/
theorem sum_degree_frobTwist_le_sub_one
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (Q : Place k F) (hQ : Q.degree = 1)
    {r : ℕ} (hq : Nat.card k = r ^ 2) (hr : (genus k F + 1) ^ 2 < r)
    (σ : F ≃ₐ[k] F) (T : Finset (Place k F))
    (hTneQ : Q ∉ T) (hTneσQ : Q.map σ ∉ T)
    (hTfrob : ∀ P ∈ T, ∀ x : F, x ∈ P.integers → P.valuation (σ x - x ^ Nat.card k) < 1) :
    ∑ P ∈ T, P.degree ≤ Nat.card k + (2 * genus k F + 1) * r - 1 := by
  classical
  set g := genus k F
  have hr2 : 2 ≤ r := by
    have : 1 ≤ (g + 1) ^ 2 := Nat.one_le_pow 2 (g + 1) (by omega)
    omega
  set m : ℕ := r - 1
  set l : ℕ := r + 2 * g
  set Dm : Divisor k F := (m : ℤ) • WeilDivisor.ofPoint Q
  set Dl : Divisor k F := (l : ℤ) • WeilDivisor.ofPoint Q
  set Dtarget : Divisor k F :=
    ((r * m : ℕ) : ℤ) • WeilDivisor.ofPoint Q + (l : ℤ) • WeilDivisor.ofPoint (Q.map σ)
  set Dpole : Divisor k F := ((m + r * l : ℕ) : ℤ) • WeilDivisor.ofPoint Q
  obtain ⟨S, hScard, hSprop, hSinj⟩ := exists_finset_card_eq_dim_and_injOn_ord hF Q hQ m
  let _ : FiniteDimensional k (riemannRochSpace Dl) := finiteDimensional_riemannRochSpace hF Dl
  let _ : FiniteDimensional k (riemannRochSpace Dtarget) :=
    finiteDimensional_riemannRochSpace hF Dtarget
  let bL := Module.finBasis k (riemannRochSpace Dl)
  let B : Finset F := Finset.univ.image (fun i ↦ (bL i : F))
  have hB_inj : Function.Injective (fun i ↦ (bL i : F)) :=
    Subtype.val_injective.comp bL.injective
  have hBcard : B.card = Divisor.dim Dl := by
    rw [Finset.card_image_of_injective _ hB_inj, Finset.card_univ, Fintype.card_fin,
      Divisor.dim_def]
  have hBmem : ∀ v ∈ B, v ∈ riemannRochSpace Dl := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact (bL i).property
  have hBli : LinearIndependent k (fun v : B ↦ (v : F)) := by
    have hli : LinearIndependent k (fun i ↦ (bL i : F)) :=
      bL.linearIndependent.map' (riemannRochSpace Dl).subtype (Submodule.ker_subtype _)
    let e : Fin (Module.finrank k (riemannRochSpace Dl)) ≃ B :=
      Equiv.ofBijective (fun i ↦ ⟨(bL i : F), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
        ⟨fun i j h ↦ hB_inj (congrArg (Subtype.val : B → F) h), fun ⟨v, hv⟩ ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
          exact ⟨i, rfl⟩⟩
    have hfun : ((fun i ↦ (bL i : F)) ∘ e.symm) = (fun v : B ↦ (v : F)) := by
      funext v
      have hv : e (e.symm v) = v := e.apply_symm_apply v
      exact congrArg (Subtype.val : B → F) hv
    rw [← hfun]
    exact hli.comp e.symm e.symm.injective
  -- Construct the `k`-linear map `Φ : (S × B → k) →ₗ[k] riemannRochSpace Dtarget`.
  have hmem_target : ∀ u ∈ S, ∀ v ∈ B, u ^ r * σ v ∈ riemannRochSpace Dtarget := by
    intro u hu v hv
    have huD : u ^ r ∈ riemannRochSpace (((r * m : ℕ) : ℤ) • WeilDivisor.ofPoint Q) := by
      have h1 := pow_mem_riemannRochSpace_zsmul (hSprop u hu).1 r
      have hDm : (r : ℤ) • Dm = ((r * m : ℕ) : ℤ) • WeilDivisor.ofPoint Q := by
        simp only [Dm, smul_smul, Nat.cast_mul]
      rwa [hDm] at h1
    have hvD : σ v ∈ riemannRochSpace ((l : ℤ) • WeilDivisor.ofPoint (Q.map σ)) := by
      have h1 := (mem_riemannRochSpace_smul_iff (k := k) (F := k) σ Dl).mpr (hBmem v hv)
      have hsm : σ • Dl = (l : ℤ) • WeilDivisor.ofPoint (Q.map σ) := by
        ext P
        simp only [Dl, WeilDivisor.coeff_smul, WeilDivisor.coeff_zsmul]
        by_cases hPQ : P = Q.map σ
        · subst hPQ
          have hinv : σ⁻¹ • Q.map σ = Q := by
            have hσQ : Q.map σ = σ • Q := rfl
            rw [hσQ, inv_smul_smul]
          rw [hinv, WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_self]
        · have hinv : σ⁻¹ • P ≠ Q := by
            intro heq
            apply hPQ
            have hσQ : Q.map σ = σ • Q := rfl
            rw [hσQ, ← heq, smul_inv_smul]
          rw [WeilDivisor.coeff_ofPoint_of_ne hinv, WeilDivisor.coeff_ofPoint_of_ne hPQ]
      rwa [hsm] at h1
    exact mul_mem_riemannRochSpace_add huD hvD
  let Φ : (S × B → k) →ₗ[k] riemannRochSpace Dtarget :=
    { toFun := fun d ↦
        ⟨∑ p : S × B, d p • ((p.1 : F) ^ r * σ (p.2 : F)),
          Submodule.sum_mem _ fun p _ ↦
            Submodule.smul_mem _ _ (hmem_target p.1 p.1.property p.2 p.2.property)⟩
      map_add' := fun d₁ d₂ ↦ Subtype.ext <| by
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a d ↦ Subtype.ext <| by
        simp [Finset.smul_sum, mul_smul] }
  -- Dimension inequality: `dim(Dm) * dim(Dl) > dim(Dtarget)`.
  have hdeg_Dm : Divisor.degree Dm = (m : ℤ) := by
    simp [Dm, Divisor.degree_ofPoint, hQ]
  have hdeg_Dl : Divisor.degree Dl = (l : ℤ) := by
    simp [Dl, Divisor.degree_ofPoint, hQ]
  have hdeg_σQ : (Q.map σ).degree = 1 := by
    rw [Place.degree_map, hQ]
  have hdeg_Dtarget : Divisor.degree Dtarget = (r * m + l : ℕ) := by
    simp [Dtarget, Divisor.degree_add, Divisor.degree_ofPoint, hQ, hdeg_σQ]
  have hdim_Dm : (m : ℤ) + 1 - (g : ℤ) ≤ (Divisor.dim Dm : ℤ) := by
    have := Divisor.degree_add_one_sub_genus_le_dim hF Dm
    rwa [hdeg_Dm] at this
  have hdim_Dl : (l : ℤ) + 1 - (g : ℤ) ≤ (Divisor.dim Dl : ℤ) := by
    have := Divisor.degree_add_one_sub_genus_le_dim hF Dl
    rwa [hdeg_Dl] at this
  have hdim_Dtarget : (Divisor.dim Dtarget : ℤ) = (r * m + l : ℕ) + 1 - (g : ℤ) := by
    have hge : 2 * (g : ℤ) - 1 ≤ Divisor.degree Dtarget := by
      rw [hdeg_Dtarget]; omega
    have h := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex hge
    rwa [hdeg_Dtarget] at h
  have hfinrank_lt :
      Module.finrank k (riemannRochSpace Dtarget) < Module.finrank k (S × B → k) := by
    rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
      hScard, hBcard, ← Divisor.dim_def]
    have hm_int : (m : ℤ) = (r : ℤ) - 1 := by omega
    have hl_int : (l : ℤ) = (r : ℤ) + 2 * (g : ℤ) := by omega
    have hrm : (r : ℤ) * (m : ℤ) = (r : ℤ) * ((r : ℤ) - 1) := by rw [hm_int]
    have hm1 : (m : ℤ) + 1 - (g : ℤ) = (r : ℤ) - (g : ℤ) := by omega
    have hl1 : (l : ℤ) + 1 - (g : ℤ) = (r : ℤ) + (g : ℤ) + 1 := by omega
    have hr_gt : ((g : ℤ) + 1) ^ 2 < (r : ℤ) := by exact_mod_cast hr
    have hg0 : (0 : ℤ) ≤ g := Nat.cast_nonneg g
    have hpos1 : (0 : ℤ) ≤ (r : ℤ) - (g : ℤ) := by nlinarith only [hr_gt, hg0]
    have hpos2 : (0 : ℤ) ≤ (r : ℤ) + (g : ℤ) + 1 := by omega
    have hmul : ((r : ℤ) - (g : ℤ)) * ((r : ℤ) + (g : ℤ) + 1) ≤
        (Divisor.dim Dm : ℤ) * (Divisor.dim Dl : ℤ) :=
      mul_le_mul (by omega) (by omega) hpos2 (by omega)
    have hstrict : (Divisor.dim Dtarget : ℤ) < ((r : ℤ) - (g : ℤ)) * ((r : ℤ) + (g : ℤ) + 1) := by
      rw [hdim_Dtarget]
      push_cast
      nlinarith only [hr_gt, hm_int, hl_int]
    have hlt_int : (Divisor.dim Dtarget : ℤ) < (Divisor.dim Dm : ℤ) * (Divisor.dim Dl : ℤ) :=
      lt_of_lt_of_le hstrict hmul
    exact_mod_cast hlt_int
  -- Obtain nonzero `d ∈ ker Φ` and set `c p = (d p) ^ r`.
  have hker_ne : LinearMap.ker Φ ≠ ⊥ := by
    intro hbot
    have hinj := LinearMap.ker_eq_bot.mp hbot
    exact not_le_of_gt hfinrank_lt (LinearMap.finrank_le_finrank_of_injective hinj)
  obtain ⟨d, hdker, hdne⟩ := (Submodule.ne_bot_iff _).mp hker_ne
  let c : S × B → k := fun p ↦ (d p) ^ r
  have hcne : c ≠ 0 := by
    intro hc0
    apply hdne
    ext p
    have hp0 : (d p) ^ r = 0 := congrFun hc0 p
    exact eq_zero_of_pow_eq_zero hp0
  have hΦ_zero : ∑ p : S × B, (c p ^ r) • ((p.1 : F) ^ r * σ (p.2 : F)) = 0 := by
    have h1 : (Φ d : F) = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hdker)
    simpa [Φ, c, pow_sq_eq_self_of_card_eq_sq hq] using h1
  -- Define `z = ∑ p, c p • (p.1 * p.2 ^ r) ∈ riemannRochSpace Dpole`, and show `z ≠ 0`.
  let z : F := ∑ p : S × B, c p • ((p.1 : F) * ((p.2 : F) ^ r))
  have hz_ne : z ≠ 0 := by
    have hli := linearIndependent_mul_pow_of_injOn_ord hq (m := m) (by omega)
      (fun u hu ↦ ⟨(hSprop u hu).2.1, (hSprop u hu).2.2.1, (hSprop u hu).2.2.2⟩) hSinj hBli
    intro hz0
    have hall := Fintype.linearIndependent_iff.mp hli c hz0
    exact hcne (funext hall)
  have hz_mem : z ∈ riemannRochSpace Dpole := by
    refine Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ ?_
    have hv : ((p.2 : F) ^ r) ∈ riemannRochSpace (((r * l : ℕ) : ℤ) • WeilDivisor.ofPoint Q) := by
      have h1 := pow_mem_riemannRochSpace_zsmul (hBmem p.2 p.2.property) r
      have hDl : (r : ℤ) • Dl = ((r * l : ℕ) : ℤ) • WeilDivisor.ofPoint Q := by
        simp only [Dl, smul_smul, Nat.cast_mul]
      rwa [hDl] at h1
    have hprod := mul_mem_riemannRochSpace_add (hSprop p.1 p.1.property).1 hv
    have hDeq : Dm + ((r * l : ℕ) : ℤ) • WeilDivisor.ofPoint Q = Dpole := by
      simp only [Dm, Dpole, Nat.cast_add, add_zsmul]
    rwa [hDeq] at hprod
  -- Show `z` vanishes at every `P ∈ T`.
  have hz_ord_pos : ∀ P ∈ T, 0 < P.ord z := by
    intro P hPT
    have hPneQ : P ≠ Q := fun h ↦ hTneQ (h ▸ hPT)
    have hPneσQ : P ≠ Q.map σ := fun h ↦ hTneσQ (h ▸ hPT)
    have hz_pow : z ^ r =
        ∑ p : S × B, (c p ^ r) • ((p.1 : F) ^ r * ((p.2 : F) ^ Nat.card k - σ (p.2 : F))) := by
      have h1 : z ^ r = ∑ p : S × B, (c p ^ r) • ((p.1 : F) ^ r * (p.2 : F) ^ Nat.card k) := by
        simp only [z]
        rw [sum_pow_eq_pow_sum_of_card_eq_sq hq]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hp2 : ((p.2 : F) ^ r) ^ r = (p.2 : F) ^ Nat.card k := by rw [← pow_mul, ← sq, ← hq]
        rw [Algebra.smul_def, mul_pow, mul_pow, ← map_pow, hp2, ← Algebra.smul_def]
      calc z ^ r = z ^ r - 0 := (sub_zero _).symm
        _ = (∑ p : S × B, (c p ^ r) • ((p.1 : F) ^ r * (p.2 : F) ^ Nat.card k)) -
            (∑ p : S × B, (c p ^ r) • ((p.1 : F) ^ r * σ (p.2 : F))) := by rw [h1, hΦ_zero]
        _ = ∑ p : S × B, (c p ^ r) • ((p.1 : F) ^ r * ((p.2 : F) ^ Nat.card k - σ (p.2 : F))) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [← smul_sub, ← mul_sub]
    have hval_lt : P.valuation (z ^ r) < 1 := by
      rw [hz_pow]
      have hterm : ∀ p ∈ (Finset.univ : Finset (S × B)),
          P.valuation ((c p ^ r) •
            ((p.1 : F) ^ r * ((p.2 : F) ^ Nat.card k - σ (p.2 : F)))) < 1 := by
        intro p _
        have hu_int : (p.1 : F) ∈ P.integers := by
          have hmem := mem_riemannRochSpace_iff.mp (hSprop p.1 p.1.property).1 P
          have hcoeff : Dm.coeff P = 0 := by
            rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hPneQ, mul_zero]
          rw [hcoeff, WithZero.exp_zero] at hmem
          exact P.mem_integers_iff.mpr hmem
        have hv_int : (p.2 : F) ∈ P.integers := by
          have hmem := mem_riemannRochSpace_iff.mp (hBmem p.2 p.2.property) P
          have hcoeff : Dl.coeff P = 0 := by
            rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hPneQ, mul_zero]
          rw [hcoeff, WithZero.exp_zero] at hmem
          exact P.mem_integers_iff.mpr hmem
        have hsub_lt : P.valuation ((p.2 : F) ^ Nat.card k - σ (p.2 : F)) < 1 := by
          rw [Valuation.map_sub_swap]
          exact hTfrob P hPT (p.2 : F) hv_int
        have ha_int : algebraMap k F (c p ^ r) * (p.1 : F) ^ r ∈ P.integers :=
          mul_mem (P.algebraMap_mem_integers _) (pow_mem hu_int r)
        rw [Algebra.smul_def, ← mul_assoc]
        exact valuation_mul_lt_one_of_mem_integers P ha_int hsub_lt
      exact P.valuation.map_sum_lt' zero_lt_one hterm
    have hzr_pos : 0 < P.ord (z ^ r) :=
      (P.valuation_lt_one_iff_ord_pos (pow_ne_zero r hz_ne)).mp hval_lt
    rw [P.ord_pow z r] at hzr_pos
    exact pos_of_mul_pos_right hzr_pos (Nat.cast_nonneg r)
  have hfinal_nat : ∑ P ∈ T, P.degree ≤ m + r * l :=
    sum_degree_le_of_mem_riemannRochSpace_ofPoint hF Q hQ (m + r * l) T hz_ne hz_mem hz_ord_pos
  have hcalc : m + r * l = Nat.card k + (2 * g + 1) * r - 1 := by
    rw [hq]
    have h1 : 1 ≤ r ^ 2 + (2 * g + 1) * r :=
      Nat.le_add_right_of_le (Nat.one_le_pow 2 r (by omega))
    have h2 : (m : ℤ) + (r : ℤ) * (l : ℤ) = (r : ℤ) ^ 2 + (2 * (g : ℤ) + 1) * (r : ℤ) - 1 := by
      have hm_int : (m : ℤ) = (r : ℤ) - 1 := by omega
      have hl_int : (l : ℤ) = (r : ℤ) + 2 * (g : ℤ) := by omega
      rw [hm_int, hl_int]; ring
    zify [h1]
    exact h2
  rwa [hcalc] at hfinal_nat

/-- **Bombieri's $\sigma$-twisted Frobenius upper bound (including `Q` and `σ • Q`)**:
the sum of degrees of any finite set `T` of places where `σ(x) ≡ x^q (mod P)` is at most
`q + (2 g + 1) r + 1`. -/
theorem sum_degree_frobTwist_le
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (Q : Place k F) (hQ : Q.degree = 1)
    {r : ℕ} (hq : Nat.card k = r ^ 2) (hr : (genus k F + 1) ^ 2 < r)
    (σ : F ≃ₐ[k] F) (T : Finset (Place k F))
    (hTfrob : ∀ P ∈ T, ∀ x : F, x ∈ P.integers → P.valuation (σ x - x ^ Nat.card k) < 1) :
    ∑ P ∈ T, P.degree ≤ Nat.card k + (2 * genus k F + 1) * r + 1 := by
  classical
  let T' : Finset (Place k F) := (T.erase Q).erase (Q.map σ)
  have hT' : ∑ P ∈ T', P.degree ≤ Nat.card k + (2 * genus k F + 1) * r - 1 :=
    sum_degree_frobTwist_le_sub_one hF hex Q hQ hq hr σ T'
      (fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl)
      (Finset.notMem_erase _ _)
      (fun P hP ↦ hTfrob P (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hP)))
  have hsub : T ⊆ insert (Q.map σ) (insert Q T') := fun P hP ↦ by
    by_cases h1 : P = Q.map σ
    · simp [h1]
    · by_cases h2 : P = Q
      · simp [h2]
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h2, hP⟩⟩))
  have hsum_ins : ∀ (x : Place k F) (s : Finset (Place k F)),
      ∑ P ∈ insert x s, P.degree ≤ x.degree + ∑ P ∈ s, P.degree := by
    intro x s
    by_cases hx : x ∈ s
    · rw [Finset.insert_eq_of_mem hx]; omega
    · rw [Finset.sum_insert hx]
  have hsum_le : ∑ P ∈ T, P.degree ≤ (Q.map σ).degree + Q.degree + ∑ P ∈ T', P.degree := by
    calc ∑ P ∈ T, P.degree
        ≤ ∑ P ∈ insert (Q.map σ) (insert Q T'), P.degree :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ (Q.map σ).degree + ∑ P ∈ insert Q T', P.degree := hsum_ins _ _
      _ ≤ (Q.map σ).degree + (Q.degree + ∑ P ∈ T', P.degree) :=
          Nat.add_le_add_left (hsum_ins _ _) _
      _ = (Q.map σ).degree + Q.degree + ∑ P ∈ T', P.degree := by omega
  have hdegσ : (Q.map σ).degree = 1 := by rw [Place.degree_map, hQ]
  have hqpos : 1 ≤ Nat.card k := by
    have : 1 ≤ r := by
      have : 1 ≤ (genus k F + 1) ^ 2 := Nat.one_le_pow 2 (genus k F + 1) (by omega)
      omega
    rw [hq]; exact Nat.one_le_pow 2 r this
  omega

/-- **Bombieri's upper bound on rational places over a large square finite field**:
when `|k| = r^2` with `r > (g + 1)^2`, `N_1(F / k) ≤ |k| + (2 g + 1) r`. -/
theorem natCard_rationalPlaces_le_of_isSquare
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {r : ℕ} (hq : Nat.card k = r ^ 2) (hr : (genus k F + 1) ^ 2 < r) :
    Nat.card {P : Place k F | P.degree = 1} ≤ Nat.card k + (2 * genus k F + 1) * r := by
  classical
  have hfin : ({P : Place k F | P.degree = 1}).Finite :=
    (Place.finite_setOf_degree_le hF 1).subset fun P hP ↦ le_of_eq hP
  by_cases hne : ({P : Place k F | P.degree = 1}).Nonempty
  · obtain ⟨Q, hQ⟩ := hne
    let T : Finset (Place k F) := hfin.toFinset.erase Q
    have hTfrob : ∀ P ∈ T, ∀ x : F, x ∈ P.integers →
        P.valuation ((AlgEquiv.refl : F ≃ₐ[k] F) x - x ^ Nat.card k) < 1 := by
      intro P hPT x hx
      have hPdeg : P.degree = 1 := hfin.mem_toFinset.mp (Finset.mem_of_mem_erase hPT)
      obtain ⟨c, hc⟩ := (Place.degree_eq_one_iff_forall_exists_valuation_sub_lt_one P).mp hPdeg x hx
      have hres_x : IsLocalRing.residue P.integers ⟨x, hx⟩ =
          algebraMap k P.ResidueField c := by
        have hsub : (⟨x, hx⟩ : P.integers) - algebraMap k P.integers c =
            ⟨x - algebraMap k F c, P.integers.sub_mem hx (P.algebraMap_mem_integers c)⟩ :=
          Subtype.ext rfl
        have halg : algebraMap k P.ResidueField c =
            IsLocalRing.residue P.integers (algebraMap k P.integers c) := rfl
        rw [← sub_eq_zero, halg, ← map_sub, hsub]
        exact (P.residue_eq_zero_iff_valuation_lt_one).mpr hc
      have hcq : c ^ Nat.card k = c := by
        let _ : Fintype k := Fintype.ofFinite k
        rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card c
      have hsub_mem : x - x ^ Nat.card k ∈ P.integers :=
        P.integers.sub_mem hx (P.integers.pow_mem hx _)
      have hres0 : IsLocalRing.residue P.integers ⟨x - x ^ Nat.card k, hsub_mem⟩ = 0 := by
        have hpow : (⟨x - x ^ Nat.card k, hsub_mem⟩ : P.integers) =
            ⟨x, hx⟩ - ⟨x, hx⟩ ^ Nat.card k := Subtype.ext rfl
        rw [hpow, map_sub, map_pow, hres_x, ← map_pow, hcq, sub_self]
      exact (P.residue_eq_zero_iff_valuation_lt_one).mp hres0
    have hQmap : Q.map (AlgEquiv.refl : F ≃ₐ[k] F) = Q := by
      ext x; simp
    have hbound := sum_degree_frobTwist_le_sub_one hF hex Q hQ hq hr AlgEquiv.refl T
      (Finset.notMem_erase _ _) (by rw [hQmap]; exact Finset.notMem_erase _ _) hTfrob
    have hsumT : ∑ P ∈ T, P.degree = T.card := by
      calc ∑ P ∈ T, P.degree = ∑ _P ∈ T, 1 :=
            Finset.sum_congr rfl fun P hP ↦ hfin.mem_toFinset.mp (Finset.mem_of_mem_erase hP)
        _ = T.card := by simp
    rw [hsumT] at hbound
    have hcard : Nat.card {P : Place k F | P.degree = 1} = T.card + 1 := by
      rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin]
      have hQmem : Q ∈ hfin.toFinset := hfin.mem_toFinset.mpr hQ
      exact (Finset.card_erase_add_one hQmem).symm
    have hqpos : 1 ≤ Nat.card k := by
      have : 1 ≤ r := by
        have : 1 ≤ (genus k F + 1) ^ 2 := Nat.one_le_pow 2 (genus k F + 1) (by omega)
        omega
      rw [hq]; exact Nat.one_le_pow 2 r this
    omega
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Nat.card_coe_set_eq, Set.ncard_empty]
    exact Nat.zero_le _

end BombieriUpper

/-! ### 4. Galois-covering lower bound on rational places -/

section GaloisLower

variable {k : Type u} {F : Type v} {E : Type w}
variable [Field k] [Finite k] [Field F] [Field E]
variable [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
variable [Algebra (RatFunc k) F] [Algebra (RatFunc k) E]
variable [IsScalarTower k (RatFunc k) F] [IsScalarTower k (RatFunc k) E]
variable [IsScalarTower (RatFunc k) F E]
variable [FiniteDimensional (RatFunc k) E] [IsGalois (RatFunc k) E]

private lemma exists_frob_aut_at_place (hE : IsFunctionField k E)
    (P' : Place k E) (hPdeg : (P'.restrict k (RatFunc k)).degree = 1) :
    ∃ σ : E ≃ₐ[RatFunc k] E,
      ∀ x : E, x ∈ P'.integers → P'.valuation (σ x - x ^ Nat.card k) < 1 := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  let _ : FiniteDimensional k P'.ResidueField := P'.finiteDimensional_residueField hE
  let _ : Finite P'.ResidueField := Module.finite_of_finite k
  let _ : Fintype P'.ResidueField := Fintype.ofFinite _
  -- Characteristic `p` and `Nat.card k = p ^ m`.
  obtain ⟨p, hchar_k, m, hp, hcard⟩ := FiniteField.card' k
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : CharP k p := hchar_k
  let _ : CharP P'.ResidueField p :=
    charP_of_injective_algebraMap (algebraMap k P'.ResidueField).injective p
  have hq_eq : Nat.card k = p ^ (m : ℕ) := by
    rw [Nat.card_eq_fintype_card]; exact hcard
  -- Frobenius `x ↦ x ^ q` on `P'.ResidueField` as an automorphism over `(P'|k(x)).ResidueField`.
  let frobRing : P'.ResidueField →+* P'.ResidueField :=
    { toFun := fun a ↦ a ^ Nat.card k
      map_one' := one_pow _
      map_mul' := fun a b ↦ mul_pow a b _
      map_zero' := zero_pow (by rw [hq_eq]; exact pow_ne_zero _ hp.ne_zero)
      map_add' := fun a b ↦ by
        rw [hq_eq]
        exact map_add (iterateFrobenius P'.ResidueField p (m : ℕ)) a b }
  have hfrob_bij : Function.Bijective frobRing :=
    Finite.injective_iff_bijective.mp frobRing.injective
  let frobEquiv : P'.ResidueField ≃+* P'.ResidueField := RingEquiv.ofBijective frobRing hfrob_bij
  let frobAlg : P'.ResidueField ≃ₐ[(P'.restrict k (RatFunc k)).ResidueField] P'.ResidueField :=
    AlgEquiv.ofCommutes frobEquiv fun y ↦ by
      have hsurj := (Place.degree_eq_one_iff_algebraMap_surjective
        (P'.restrict k (RatFunc k))).mp hPdeg
      obtain ⟨c, rfl⟩ := hsurj y
      change (algebraMap (P'.restrict k (RatFunc k)).ResidueField P'.ResidueField
        (algebraMap k _ c)) ^ Nat.card k = _
      rw [← IsScalarTower.algebraMap_apply k
          (P'.restrict k (RatFunc k)).ResidueField P'.ResidueField,
        ← map_pow]
      have hcq : c ^ Nat.card k = c := by
        rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card c
      rw [hcq]
  obtain ⟨g, hg⟩ := Place.residueAut_surjective (RatFunc k) P' frobAlg
  refine ⟨(g : E ≃ₐ[RatFunc k] E), fun x hx ↦ ?_⟩
  have hgx_mem : (g : E ≃ₐ[RatFunc k] E) x ∈ P'.integers := (g • (⟨x, hx⟩ : P'.integers)).property
  have hsub_mem : (g : E ≃ₐ[RatFunc k] E) x - x ^ Nat.card k ∈ P'.integers :=
    P'.integers.sub_mem hgx_mem (P'.integers.pow_mem hx _)
  have hres : IsLocalRing.residue P'.integers
      ⟨(g : E ≃ₐ[RatFunc k] E) x - x ^ Nat.card k, hsub_mem⟩ = 0 := by
    have hsplit : (⟨(g : E ≃ₐ[RatFunc k] E) x - x ^ Nat.card k, hsub_mem⟩ : P'.integers) =
        g • (⟨x, hx⟩ : P'.integers) - (⟨x, hx⟩ : P'.integers) ^ Nat.card k := Subtype.ext rfl
    rw [hsplit, map_sub, map_pow, ← Place.residueAut_residue (RatFunc k) P' g ⟨x, hx⟩, hg]
    exact sub_self _
  exact (P'.residue_eq_zero_iff_valuation_lt_one).mp hres

private lemma natCard_rationalPlaces_ratFunc :
    Nat.card {P : Place k (RatFunc k) | P.degree = 1} = Nat.card k + 1 := by
  classical
  have hA1 := Divisor.effectiveDivisorCount_ratFunc k 1
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero, pow_one,
    add_comm 1 (Nat.card k)] at hA1
  rw [← hA1, Divisor.effectiveDivisorCount_def]
  let f : {P : Place k (RatFunc k) | P.degree = 1} →
      {D : Divisor k (RatFunc k) | 0 ≤ D ∧ Divisor.degree D = (1 : ℕ)} :=
    fun ⟨P, hP⟩ ↦ ⟨WeilDivisor.ofPoint P, WeilDivisor.ofPoint_nonneg P, by
      rw [Divisor.degree_ofPoint, hP, Nat.cast_one]⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro ⟨P₁, _⟩ ⟨P₂, _⟩ h
    apply Subtype.ext
    have hD : (WeilDivisor.ofPoint P₁ : Divisor k (RatFunc k)) = WeilDivisor.ofPoint P₂ :=
      congrArg Subtype.val h
    by_contra hne
    have hc := congrArg (fun D : Divisor k (RatFunc k) ↦ D.coeff P₁) hD
    rw [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hne] at hc
    omega
  · intro ⟨D, hDnn, hDdeg⟩
    have hDdeg1 : Divisor.degree D = 1 := by simpa using hDdeg
    have hsupp_ne : D.support.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hD0 : D = 0 := by
        ext P
        by_contra hne
        exact Finset.notMem_empty P (hemp ▸ (WeilDivisor.mem_support_iff.mpr hne))
      rw [hD0, Divisor.degree_zero] at hDdeg1
      omega
    obtain ⟨P, hPmem⟩ := hsupp_ne
    have hPpos : 1 ≤ D P := by
      have h1 : 0 ≤ D P := hDnn P
      have h2 : D P ≠ 0 := WeilDivisor.mem_support_iff.mp hPmem
      omega
    have hPdeg_ge : (1 : ℤ) ≤ (P.degree : ℤ) := by
      exact_mod_cast P.one_le_degree_of_isFunctionField (IsFunctionField.ratFunc k)
    have hsum := Divisor.degree_eq_sum_support D
    have hle_sum : D P * (P.degree : ℤ) ≤ Divisor.degree D := by
      rw [hsum]
      exact Finset.single_le_sum (fun Q _ ↦ mul_nonneg (hDnn Q) (Nat.cast_nonneg _)) hPmem
    have hDP1 : D P = 1 := by nlinarith
    have hPdeg1Z : (P.degree : ℤ) = 1 := by nlinarith
    have hPdeg1 : P.degree = 1 := by exact_mod_cast hPdeg1Z
    refine ⟨⟨P, hPdeg1⟩, Subtype.ext ?_⟩
    have hrest0 : ∀ Q ∈ D.support, Q ≠ P → D Q * (Q.degree : ℤ) = 0 := by
      have hsplit := Finset.add_sum_erase D.support (fun Q ↦ D Q * (Q.degree : ℤ)) hPmem
      rw [← hsum, hDdeg1, hDP1, hPdeg1Z] at hsplit
      have hsum0 : ∑ Q ∈ D.support.erase P, D Q * (Q.degree : ℤ) = 0 := by linarith
      intro Q hQ hne
      exact (Finset.sum_eq_zero_iff_of_nonneg fun R _ ↦
        mul_nonneg (hDnn R) (Nat.cast_nonneg _)).mp hsum0 Q (Finset.mem_erase.mpr ⟨hne, hQ⟩)
    ext Q
    by_cases hQP : Q = P
    · subst hQP
      rw [WeilDivisor.coeff_ofPoint_self]
      exact hDP1.symm
    · rw [WeilDivisor.coeff_ofPoint_of_ne hQP]
      by_cases hQsupp : Q ∈ D.support
      · have hmul0 := hrest0 Q hQsupp hQP
        have hQpos : (0 : ℤ) < Q.degree := by
          exact_mod_cast Q.one_le_degree_of_isFunctionField (IsFunctionField.ratFunc k)
        exact ((mul_eq_zero.mp hmul0).resolve_right hQpos.ne').symm
      · exact (not_not.mp (mt WeilDivisor.mem_support_iff.mpr hQsupp)).symm

/-- **Bombieri's Galois-covering lower bound on rational places** (Stichtenoth, §5.2):
for `k(x) ≤ F ≤ E` with `E / k(x)` finite Galois, exact finite constant field `k` of square
cardinality `q = r^2` with `r > (g(E) + 1)^2`, and at least one rational place `Q` of `E`,
the number of rational places of `F / k` satisfies the cleared-denominator lower bound
`[E : F] (q + 1) ≤ [E : F] N_1(F / k) + [E : k(x)] (2 g(E) + 2 [E : k(x)]) +
([E : k(x)] - [E : F]) ((2 g(E) + 1) r + 1)`. -/
theorem finrank_mul_card_add_one_le_of_galois
    (hexE : IsIntegrallyClosedIn k E)
    (Q : Place k E) (hQ : Q.degree = 1)
    {r : ℕ} (hq : Nat.card k = r ^ 2) (hr : (genus k E + 1) ^ 2 < r) :
    Module.finrank F E * (Nat.card k + 1) ≤
      Module.finrank F E * Nat.card {P : Place k F | P.degree = 1} +
      Module.finrank (RatFunc k) E * (2 * genus k E + 2 * Module.finrank (RatFunc k) E) +
      (Module.finrank (RatFunc k) E - Module.finrank F E) * ((2 * genus k E + 1) * r + 1) := by
  classical
  have hK₀ : IsFunctionField k (RatFunc k) := IsFunctionField.ratFunc k
  have hE : IsFunctionField k E := isFunctionField_iff_functionField.mpr inferInstance
  let _ : FiniteDimensional (RatFunc k) F := Module.Finite.left (RatFunc k) F E
  let _ : FiniteDimensional F E := Module.Finite.right (RatFunc k) F E
  let _ : IsGalois F E := IsGalois.tower_top_of_isGalois (RatFunc k) F E
  have hF : IsFunctionField k F := isFunctionField_iff_functionField.mpr inferInstance
  -- Let `R₁` be the finite set of rational places of `k(x)` that are unramified in `E`.
  have hfin_rat : ({P : Place k (RatFunc k) | P.degree = 1}).Finite :=
    (Place.finite_setOf_degree_le hK₀ 1).subset fun P hP ↦ le_of_eq hP
  let S_rat : Finset (Place k (RatFunc k)) := hfin_rat.toFinset
  have hS_rat_card : S_rat.card = Nat.card k + 1 := by
    rw [← Set.ncard_eq_toFinset_card _ hfin_rat, ← Nat.card_coe_set_eq]
    exact natCard_rationalPlaces_ratFunc
  let S_unram : Finset (Place k (RatFunc k)) :=
    S_rat.filter fun P ↦ P.ramificationIdxIn E = 1
  let S_ram : Finset (Place k (RatFunc k)) :=
    S_rat.filter fun P ↦ P.ramificationIdxIn E ≠ 1
  have hcard_split : S_unram.card + S_ram.card = Nat.card k + 1 := by
    rw [Finset.card_filter_add_card_filter_not, hS_rat_card]
  -- Bound `S_ram.card ≤ 2 * g(E) + 2 * [E : k(x)]` using the tame Hurwitz bound.
  have hS_ram_le : S_ram.card ≤ 2 * genus k E + 2 * Module.finrank (RatFunc k) E := by
    have hhur := geometricDegree_mul_add_degree_tameDifferent_le
      (k := k) (k' := k) (F := RatFunc k) (F' := E) hK₀ hE inferInstance hexE
    rw [geometricDegree_eq_finrank, genus_ratFunc] at hhur
    simp only [Nat.cast_zero, mul_zero, zero_sub] at hhur
    have htame_le : Divisor.degree (Divisor.tameDifferent k E hK₀) ≤
        2 * (genus k E : ℤ) - 2 + 2 * (Module.finrank (RatFunc k) E : ℤ) := by
      linarith
    -- For each `P ∈ S_ram`, pick one `P' | P`, which satisfies `e(P'|P) ≥ 2` and `deg P' ≥ 1`.
    have hex_above : ∀ P ∈ S_ram, ∃ P' : Place k E, P'.restrict k (RatFunc k) = P := fun P _ ↦
      Place.restrict_surjective_of_finiteDimensional hK₀ hE P
    let liftP : Place k (RatFunc k) → Place k E := fun P ↦
      if h : P ∈ S_ram then (hex_above P h).choose else Q
    have hlift_inj : Set.InjOn liftP (S_ram : Set (Place k (RatFunc k))) := by
      intro P₁ h₁ P₂ h₂ heq
      have h1 : (liftP P₁).restrict k (RatFunc k) = P₁ := by
        have h₁' : P₁ ∈ S_ram := Finset.mem_coe.mp h₁
        simp only [liftP, h₁', ↓reduceDIte]
        exact (hex_above P₁ h₁').choose_spec
      have h2 : (liftP P₂).restrict k (RatFunc k) = P₂ := by
        have h₂' : P₂ ∈ S_ram := Finset.mem_coe.mp h₂
        simp only [liftP, h₂', ↓reduceDIte]
        exact (hex_above P₂ h₂').choose_spec
      rw [← h1, ← h2, heq]
    have hlift_supp : S_ram.image liftP ⊆ (Divisor.tameDifferent k E hK₀).support := by
      intro P' hP'
      obtain ⟨P, hPram, rfl⟩ := Finset.mem_image.mp hP'
      have hres : (liftP P).restrict k (RatFunc k) = P := by
        simp only [liftP, hPram, ↓reduceDIte]
        exact (hex_above P hPram).choose_spec
      have he_eq : Place.ramificationIdx (RatFunc k) (liftP P) = P.ramificationIdxIn E :=
        (Place.ramificationIdxIn_eq_ramificationIdx hres).symm
      have he_pos : 0 < Place.ramificationIdx (RatFunc k) (liftP P) :=
        Place.ramificationIdx_pos _ _
      have he_ne1 : Place.ramificationIdx (RatFunc k) (liftP P) ≠ 1 := by
        rw [he_eq]; exact (Finset.mem_filter.mp hPram).2
      rw [WeilDivisor.mem_support_iff, Divisor.coeff_tameDifferent]
      omega
    have hcard_le_tame : (S_ram.card : ℤ) ≤ Divisor.degree (Divisor.tameDifferent k E hK₀) := by
      rw [← Finset.card_image_of_injOn hlift_inj, Divisor.degree_eq_sum_support]
      calc ((S_ram.image liftP).card : ℤ)
          = ∑ _P' ∈ S_ram.image liftP, (1 : ℤ) := by simp
        _ ≤ ∑ P' ∈ S_ram.image liftP, (Divisor.tameDifferent k E hK₀) P' * (P'.degree : ℤ) := by
            refine Finset.sum_le_sum fun P' hP' ↦ ?_
            have hcoeff : 1 ≤ (Divisor.tameDifferent k E hK₀) P' := by
              have hne : (Divisor.tameDifferent k E hK₀).coeff P' ≠ 0 :=
                WeilDivisor.mem_support_iff.mp (hlift_supp hP')
              have hnn : 0 ≤ (Divisor.tameDifferent k E hK₀).coeff P' := by
                have := Place.ramificationIdx_pos (RatFunc k) P'
                rw [Divisor.coeff_tameDifferent]; omega
              change 1 ≤ (Divisor.tameDifferent k E hK₀).coeff P'
              omega
            have hdeg1 : (1 : ℤ) ≤ P'.degree := by
              exact_mod_cast P'.one_le_degree_of_isFunctionField hE
            nlinarith
        _ ≤ ∑ P' ∈ (Divisor.tameDifferent k E hK₀).support,
              (Divisor.tameDifferent k E hK₀) P' * (P'.degree : ℤ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hlift_supp fun P' _ _ ↦ ?_
            have hnn : 0 ≤ (Divisor.tameDifferent k E hK₀) P' := by
              have := Place.ramificationIdx_pos (RatFunc k) P'
              change 0 ≤ (Divisor.tameDifferent k E hK₀).coeff P'
              rw [Divisor.coeff_tameDifferent]; omega
            exact mul_nonneg hnn (Nat.cast_nonneg _)
    omega
  -- Collect all places `P'` of `E` lying over `S_unram`.
  let fibre (P : Place k (RatFunc k)) : Finset (Place k E) :=
    (Place.finite_setOf_restrict_eq (k := k) (k' := k) (F := RatFunc k) (F' := E) P).toFinset
  let Ω : Finset (Place k E) := S_unram.biUnion fibre
  have hmem_Ω : ∀ P' : Place k E, P' ∈ Ω ↔ P'.restrict k (RatFunc k) ∈ S_unram := by
    intro P'
    simp only [Ω, fibre, Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun ⟨P, hP, heq⟩ ↦ heq ▸ hP, fun h ↦ ⟨_, h, rfl⟩⟩
  -- Total degree of `Ω` equals `[E : k(x)] * S_unram.card`.
  have hsum_Ω : ∑ P' ∈ Ω, P'.degree = Module.finrank (RatFunc k) E * S_unram.card := by
    have hdisj : Set.PairwiseDisjoint (S_unram : Set (Place k (RatFunc k))) fibre := by
      intro P₁ _ P₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro P' h1 h2
      rw [Set.Finite.mem_toFinset] at h1 h2
      exact hne (h1.symm.trans h2)
    rw [Finset.sum_biUnion hdisj]
    have hfibre : ∀ P ∈ S_unram, ∑ P' ∈ fibre P, P'.degree = Module.finrank (RatFunc k) E := by
      intro P hP
      have hPdeg : P.degree = 1 := hfin_rat.mem_toFinset.mp (Finset.mem_filter.mp hP).1
      have hPunram : P.ramificationIdxIn E = 1 := (Finset.mem_filter.mp hP).2
      obtain ⟨P₀, hP₀⟩ := Place.restrict_surjective_of_finiteDimensional
        (k := k) (F := RatFunc k) (F' := E) hK₀ hE P
      have hfund := Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank
        (k := k) (F := RatFunc k) P₀
      have he1 : Place.ramificationIdx (RatFunc k) P₀ = 1 := by
        rw [← Place.ramificationIdxIn_eq_ramificationIdx hP₀, hPunram]
      rw [he1, one_mul] at hfund
      have hdeg_all : ∀ P' ∈ fibre P, P'.degree = Place.relativeDegree k (RatFunc k) P₀ := by
        intro P' hP'
        rw [Set.Finite.mem_toFinset] at hP'
        have hrel := Place.relativeDegree_eq_of_restrict_eq (hP'.trans hP₀.symm)
        have hdeg := Place.degree_eq_degree_restrict_mul_relativeDegree k (RatFunc k) P'
        rw [hP', hPdeg, one_mul, hrel] at hdeg
        exact hdeg
      rw [Finset.sum_congr rfl hdeg_all, Finset.sum_const, smul_eq_mul,
        ← Set.ncard_eq_toFinset_card _
          (Place.finite_setOf_restrict_eq (k := k) (k' := k) (F := RatFunc k) (F' := E) P), ← hP₀]
      exact hfund
    rw [Finset.sum_congr rfl hfibre, Finset.sum_const, smul_eq_mul, mul_comm]
  -- Assign a Frobenius automorphism `frobOf P' ∈ Gal(E / k(x))` to every `P' ∈ Ω`.
  have hfrob_ex : ∀ P' ∈ Ω, ∃ σ : E ≃ₐ[RatFunc k] E,
      ∀ x : E, x ∈ P'.integers → P'.valuation (σ x - x ^ Nat.card k) < 1 := by
    intro P' hP'
    have hPdeg : (P'.restrict k (RatFunc k)).degree = 1 :=
      hfin_rat.mem_toFinset.mp (Finset.mem_filter.mp ((hmem_Ω P').mp hP')).1
    exact exists_frob_aut_at_place hE P' hPdeg
  let frobOf : Place k E → (E ≃ₐ[RatFunc k] E) := fun P' ↦
    if h : P' ∈ Ω then (hfrob_ex P' h).choose else AlgEquiv.refl
  -- Partition `Ω` by `frobOf P' = σ` over `G = (E ≃ₐ[RatFunc k] E)`.
  let _ : Fintype (E ≃ₐ[RatFunc k] E) := Fintype.ofFinite _
  let Ω_of (σ : E ≃ₐ[RatFunc k] E) : Finset (Place k E) := Ω.filter fun P' ↦ frobOf P' = σ
  have hsum_G : ∑ σ : E ≃ₐ[RatFunc k] E, ∑ P' ∈ Ω_of σ, P'.degree = ∑ P' ∈ Ω, P'.degree := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := frobOf) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
  -- Split `G` into `H` (fixing `F` pointwise) and `G \ H`.
  let H : Finset (E ≃ₐ[RatFunc k] E) :=
    Finset.univ.filter fun σ ↦ ∀ y : F, σ (algebraMap F E y) = algebraMap F E y
  let Hc : Finset (E ≃ₐ[RatFunc k] E) :=
    Finset.univ.filter fun σ ↦ ¬∀ y : F, σ (algebraMap F E y) = algebraMap F E y
  have hG_card : Fintype.card (E ≃ₐ[RatFunc k] E) = Module.finrank (RatFunc k) E := by
    rw [← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank (RatFunc k) E
  have hH_card : H.card = Module.finrank F E := by
    let eH : (E ≃ₐ[F] E) ≃ H :=
      { toFun := fun τ ↦ ⟨τ.restrictScalars (RatFunc k),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y ↦ τ.commutes y⟩⟩
        invFun := fun ⟨σ, hσ⟩ ↦
          AlgEquiv.ofCommutes σ.toRingEquiv (Finset.mem_filter.mp hσ).2
        left_inv := fun τ ↦ AlgEquiv.ext fun _ ↦ rfl
        right_inv := fun ⟨σ, _⟩ ↦ Subtype.ext (AlgEquiv.ext fun _ ↦ rfl) }
    rw [← Fintype.card_coe, ← Fintype.card_congr eH, ← Nat.card_eq_fintype_card]
    exact IsGalois.card_aut_eq_finrank F E
  have hHc_card : Hc.card = Module.finrank (RatFunc k) E - Module.finrank F E := by
    have hadd : H.card + Hc.card = Fintype.card (E ≃ₐ[RatFunc k] E) := by
      simpa [H, Hc] using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (E ≃ₐ[RatFunc k] E)))
        (p := fun σ ↦ ∀ y : F, σ (algebraMap F E y) = algebraMap F E y)
    omega
  -- Upper bound on `∑ P' ∈ Ω_of σ, P'.degree` for EVERY `σ ∈ G` by Bombieri's lemma!
  have hbomb : ∀ σ : E ≃ₐ[RatFunc k] E,
      ∑ P' ∈ Ω_of σ, P'.degree ≤ Nat.card k + (2 * genus k E + 1) * r + 1 := by
    intro σ
    refine sum_degree_frobTwist_le hE hexE Q hQ hq hr (σ.restrictScalars k) (Ω_of σ) ?_
    intro P' hP' x hx
    obtain ⟨hP'Ω, hσeq⟩ := Finset.mem_filter.mp hP'
    have hspec := (hfrob_ex P' hP'Ω).choose_spec
    have hfrob_eq : frobOf P' = (hfrob_ex P' hP'Ω).choose := by
      simp only [frobOf, hP'Ω, ↓reduceDIte]
    rw [← hfrob_eq, hσeq] at hspec
    exact hspec x hx
  -- Every `P' ∈ Ω_of σ` with `σ ∈ H` restricts to a rational place of `F / k`.
  have hfin_ratF : ({P : Place k F | P.degree = 1}).Finite :=
    (Place.finite_setOf_degree_le hF 1).subset fun P hP ↦ le_of_eq hP
  let S_ratF : Finset (Place k F) := hfin_ratF.toFinset
  have hH_maps_to_ratF : ∀ σ ∈ H, ∀ P' ∈ Ω_of σ, P'.restrict k F ∈ S_ratF := by
    intro σ hσH P' hP'
    obtain ⟨hP'Ω, hσeq⟩ := Finset.mem_filter.mp hP'
    have hfix : ∀ y : F, σ (algebraMap F E y) = algebraMap F E y := (Finset.mem_filter.mp hσH).2
    have hspec := (hfrob_ex P' hP'Ω).choose_spec
    have hfrob_eq : frobOf P' = (hfrob_ex P' hP'Ω).choose := by
      simp only [frobOf, hP'Ω, ↓reduceDIte]
    rw [← hfrob_eq, hσeq] at hspec
    set PF := P'.restrict k F
    -- Show every element of `PF.ResidueField` satisfies `a ^ q = a`, hence `|PF.ResidueField| ≤ q`.
    let _ : FiniteDimensional k PF.ResidueField := PF.finiteDimensional_residueField hF
    let _ : Finite PF.ResidueField := Module.finite_of_finite k
    let _ : Fintype PF.ResidueField := Fintype.ofFinite _
    let _ : Fintype k := Fintype.ofFinite k
    have hpow_id : ∀ a : PF.ResidueField, a ^ Nat.card k = a := by
      intro a
      obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective (R := PF.integers) a
      have hyE : algebraMap F E (y : F) ∈ P'.integers :=
        (Place.mem_integers_restrict_iff k F P' (y : F)).mp y.property
      have hval := hspec (algebraMap F E (y : F)) hyE
      rw [hfix (y : F), ← map_pow, ← map_sub] at hval
      have hvalF : PF.valuation ((y : F) - (y : F) ^ Nat.card k) < 1 := by
        have hcomp : P'.valuation (algebraMap F E ((y : F) - (y : F) ^ Nat.card k)) < 1 := hval
        by_contra hnot
        have hge : 1 ≤ PF.valuation ((y : F) - (y : F) ^ Nat.card k) := not_lt.mp hnot
        have hne0 : (y : F) - (y : F) ^ Nat.card k ≠ 0 := by
          intro h0; rw [h0, map_zero] at hge; exact not_lt_of_ge hge zero_lt_one
        have hord_le : PF.ord ((y : F) - (y : F) ^ Nat.card k) ≤ 0 := by
          by_contra hpos
          exact not_le_of_gt ((PF.valuation_lt_one_iff_ord_pos hne0).mpr (not_le.mp hpos)) hge
        have hordE_pos : 0 < P'.ord (algebraMap F E ((y : F) - (y : F) ^ Nat.card k)) :=
          (P'.valuation_lt_one_iff_ord_pos ((map_ne_zero (algebraMap F E)).mpr hne0)).mp hcomp
        rw [Place.ord_algebraMap_restrict k F P'] at hordE_pos
        have he_pos : (0 : ℤ) < Place.ramificationIdx F P' := by
          exact_mod_cast Place.ramificationIdx_pos F P'
        nlinarith
      have hsub_mem : (y : F) - (y : F) ^ Nat.card k ∈ PF.integers :=
        PF.integers.sub_mem y.property (PF.integers.pow_mem y.property _)
      have hres0 : IsLocalRing.residue PF.integers ⟨(y : F) - (y : F) ^ Nat.card k, hsub_mem⟩ = 0 :=
        (PF.residue_eq_zero_iff_valuation_lt_one).mpr hvalF
      have hsplit : (⟨(y : F) - (y : F) ^ Nat.card k, hsub_mem⟩ : PF.integers) =
          y - y ^ Nat.card k := Subtype.ext rfl
      rw [hsplit, map_sub, map_pow, sub_eq_zero] at hres0
      exact hres0.symm
    have hcard_le : Fintype.card PF.ResidueField ≤ Nat.card k := by
      let poly : Polynomial PF.ResidueField := Polynomial.X ^ Nat.card k - Polynomial.X
      have hq2 : 2 ≤ Nat.card k := by
        have := Finite.one_lt_card (α := k); omega
      have hdeg_poly : poly.natDegree = Nat.card k := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow _
        · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega
      have hpoly_ne : poly ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg_poly; omega
      have hroots : ∀ a : PF.ResidueField, a ∈ poly.roots := fun a ↦
        (Polynomial.mem_roots hpoly_ne).mpr (by
          simp only [poly, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
            Polynomial.eval_X, hpow_id a, sub_self])
      calc Fintype.card PF.ResidueField
          = (Finset.univ : Finset PF.ResidueField).card := rfl
        _ ≤ poly.roots.toFinset.card := Finset.card_le_card fun a _ ↦
            Multiset.mem_toFinset.mpr (hroots a)
        _ ≤ poly.roots.card := Multiset.toFinset_card_le _
        _ ≤ poly.natDegree := Polynomial.card_roots' poly
        _ = Nat.card k := hdeg_poly
    have hcard_pow : Fintype.card PF.ResidueField = (Nat.card k) ^ PF.degree := by
      rw [Place.degree_eq_finrank, Module.card_eq_pow_finrank (K := k), Nat.card_eq_fintype_card]
    have hdeg1 : PF.degree = 1 := by
      have hge1 : 1 ≤ PF.degree := PF.one_le_degree_of_isFunctionField hF
      have hq2 : 2 ≤ Nat.card k := by
        have := Finite.one_lt_card (α := k); omega
      by_contra hne1
      have hge2 : 2 ≤ PF.degree := by omega
      have hlt : Nat.card k < (Nat.card k) ^ PF.degree := by
        calc Nat.card k < Nat.card k * Nat.card k := by nlinarith
          _ = (Nat.card k) ^ 2 := (sq _).symm
          _ ≤ (Nat.card k) ^ PF.degree := Nat.pow_le_pow_right (by omega) hge2
      omega
    exact hfin_ratF.mem_toFinset.mpr hdeg1
  -- Therefore `∑ σ ∈ H, ∑ P' ∈ Ω_of σ, deg P' ≤ [E : F] * S_ratF.card`.
  have hsum_H_le : ∑ σ ∈ H, ∑ P' ∈ Ω_of σ, P'.degree ≤ Module.finrank F E * S_ratF.card := by
    let Ω_H : Finset (Place k E) := H.biUnion Ω_of
    have hdisjH : Set.PairwiseDisjoint (H : Set (E ≃ₐ[RatFunc k] E)) Ω_of := by
      intro σ₁ _ σ₂ _ hne
      change Disjoint (Ω_of σ₁) (Ω_of σ₂)
      rw [Finset.disjoint_left]
      intro P' h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [← Finset.sum_biUnion hdisjH]
    -- Every `P' ∈ Ω_H` lies in the union over `PF ∈ S_ratF` of places above `PF`.
    let fibreF (PF : Place k F) : Finset (Place k E) :=
      (Place.finite_setOf_restrict_eq (k := k) (k' := k) (F := F) (F' := E) PF).toFinset
    let Ω_above : Finset (Place k E) := S_ratF.biUnion fibreF
    have hsub_above : Ω_H ⊆ Ω_above := by
      intro P' hP'
      obtain ⟨σ, hσH, hP'σ⟩ := Finset.mem_biUnion.mp hP'
      exact Finset.mem_biUnion.mpr ⟨P'.restrict k F, hH_maps_to_ratF σ hσH P' hP'σ,
        (Place.finite_setOf_restrict_eq
          (k := k) (k' := k) (F := F) (F' := E) (P'.restrict k F)).mem_toFinset.mpr rfl⟩
    have hdisjF : Set.PairwiseDisjoint (S_ratF : Set (Place k F)) fibreF := by
      intro P₁ _ P₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro P' h1 h2
      rw [Set.Finite.mem_toFinset] at h1 h2
      exact hne (h1.symm.trans h2)
    calc ∑ P' ∈ Ω_H, P'.degree
        ≤ ∑ P' ∈ Ω_above, P'.degree := Finset.sum_le_sum_of_subset hsub_above
      _ = ∑ PF ∈ S_ratF, ∑ P' ∈ fibreF PF, P'.degree := Finset.sum_biUnion hdisjF
      _ ≤ ∑ _PF ∈ S_ratF, Module.finrank F E := by
          refine Finset.sum_le_sum fun PF hPF ↦ ?_
          have hPFdeg : PF.degree = 1 := hfin_ratF.mem_toFinset.mp hPF
          have hsum_ef := Place.sum_ramificationIdx_mul_relativeDegree_le_finrank k F PF
            (fibreF PF) (fun P' hP' ↦
              (Place.finite_setOf_restrict_eq
                (k := k) (k' := k) (F := F) (F' := E) PF).mem_toFinset.mp hP')
          calc ∑ P' ∈ fibreF PF, P'.degree
              ≤ ∑ P' ∈ fibreF PF,
                  Place.ramificationIdx F P' * Place.relativeDegree k F P' := by
                refine Finset.sum_le_sum fun P' hP' ↦ ?_
                have hres : P'.restrict k F = PF :=
                  (Place.finite_setOf_restrict_eq
                    (k := k) (k' := k) (F := F) (F' := E) PF).mem_toFinset.mp hP'
                have hdeg := Place.degree_eq_degree_restrict_mul_relativeDegree k F P'
                rw [hres, hPFdeg, one_mul] at hdeg
                rw [hdeg]
                exact Nat.le_mul_of_pos_left _ (Place.ramificationIdx_pos F P')
            _ ≤ Module.finrank F E := hsum_ef
      _ = Module.finrank F E * S_ratF.card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- Combine `hsum_Ω = ∑_{σ ∈ H} + ∑_{σ ∈ Hc}` with `hbomb` and `hsum_H_le`.
  have hsplit_G : ∑ σ ∈ H, ∑ P' ∈ Ω_of σ, P'.degree + ∑ σ ∈ Hc, ∑ P' ∈ Ω_of σ, P'.degree =
      Module.finrank (RatFunc k) E * S_unram.card := by
    rw [← hsum_Ω, ← hsum_G]
    simpa [H, Hc] using Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (E ≃ₐ[RatFunc k] E)))
      (p := fun σ ↦ ∀ y : F, σ (algebraMap F E y) = algebraMap F E y)
      (f := fun σ ↦ ∑ P' ∈ Ω_of σ, P'.degree)
  have hsum_Hc_le : ∑ σ ∈ Hc, ∑ P' ∈ Ω_of σ, P'.degree ≤
      (Module.finrank (RatFunc k) E - Module.finrank F E) *
        (Nat.card k + (2 * genus k E + 1) * r + 1) := by
    calc ∑ σ ∈ Hc, ∑ P' ∈ Ω_of σ, P'.degree
        ≤ ∑ _σ ∈ Hc, (Nat.card k + (2 * genus k E + 1) * r + 1) :=
          Finset.sum_le_sum fun σ _ ↦ hbomb σ
      _ = Hc.card * (Nat.card k + (2 * genus k E + 1) * r + 1) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = (Module.finrank (RatFunc k) E - Module.finrank F E) *
            (Nat.card k + (2 * genus k E + 1) * r + 1) := by
          rw [hHc_card]
  have hS_ratF_card : S_ratF.card = Nat.card {P : Place k F | P.degree = 1} := by
    rw [← Set.ncard_eq_toFinset_card _ hfin_ratF, ← Nat.card_coe_set_eq]
  have hdeg_le : Module.finrank F E ≤ Module.finrank (RatFunc k) E := by
    have hmul := Module.finrank_mul_finrank (RatFunc k) F E
    have hpos : 0 < Module.finrank (RatFunc k) F := Module.finrank_pos
    nlinarith
  have hS_unram_ge : Module.finrank (RatFunc k) E * (Nat.card k + 1) ≤
      Module.finrank (RatFunc k) E * S_unram.card +
      Module.finrank (RatFunc k) E * (2 * genus k E + 2 * Module.finrank (RatFunc k) E) := by
    have h1 : Nat.card k + 1 ≤
        S_unram.card + (2 * genus k E + 2 * Module.finrank (RatFunc k) E) := by
      omega
    calc Module.finrank (RatFunc k) E * (Nat.card k + 1)
        ≤ Module.finrank (RatFunc k) E *
            (S_unram.card + (2 * genus k E + 2 * Module.finrank (RatFunc k) E)) :=
          Nat.mul_le_mul_left _ h1
      _ = _ := Nat.mul_add _ _ _
  -- Rearrange in `ℤ` to avoid natural subtraction edge cases.
  rw [← hS_ratF_card]
  zify [hdeg_le] at hsum_Hc_le hsum_H_le hsplit_G hS_unram_ge ⊢
  linarith

end GaloisLower

end TauCeti
