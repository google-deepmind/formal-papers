module

public import PaperLib.NumberTheory.AlmostPrime.Defs

import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Unconditional Single-Form Semiprimes, CRT Reductions, and Sharpness Counterexamples

Standard Lean axioms arithmetic theorems for squarefree semiprimes in linear progressions, the
Chinese Remainder
Theorem progression reduction from divisibility-constrained linear forms to admissible triples, and
explicit counterexamples establishing the sharpness of exact-quotient, admissibility, and
slope-difference coprimality hypotheses.

## Main declarations

- `Nat.infinite_linear_mem_e2Set_of_coprime`: for any primitive linear form $a x + b$ ($a > 0$,
  $\gcd(a, b) = 1$) and threshold $C$, infinitely many $x > 0$ satisfy $a x + b \in E_2(C)$.
- `Nat.eq_one_and_infinite_isExactE2Quotient_of_eq`: equal-slope simultaneous exact
  $E_2(C)$-quotient base case when $a_i = a_j$ and $\gcd(r_k, |a_i - a_j|) = 1$.
- `Nat.exists_crt_progression_admissible_triple`: Chinese Remainder Theorem progression reduction
  converting $(a_i x + b_i) / r_i$ under pairwise coprime moduli $r_0, r_1, r_2$ into a positive
  admissible triple $(A_i y + B_i)$ with nonzero discriminant.
- `Nat.exists_div_mem_e2Set_not_isExactE2Quotient`,
  `Nat.even_triple_not_admissible_and_notMem_e2Set`,
  `Nat.not_exists_pair_isExactE2Quotient_one_seven_thirteen`: explicit counterexamples refuting
  truncated floor division, dropping admissibility, and dropping $\gcd(r_i, |a_i - a_j|) = 1$.

## References

* Sean Eberhard, *Ratios of consecutive values of the divisor function*, arXiv:2505.00727 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nat

/-! ### Single primitive linear forms and equal-slope reduction -/

/-- For every primitive linear form $a x + b$ with $a > 0$ and $\gcd(a, b) = 1$ and every threshold
$C \in \mathbb{N}$, there exist infinitely many $x > 0$ such that $a x + b \in E_2(C)$. -/
theorem infinite_linear_mem_e2Set_of_coprime {a b : ℕ} (ha : 0 < a) (hcop : a.Coprime b)
    (C : ℕ) : {x : ℕ | 0 < x ∧ a * x + b ∈ e2Set C}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun X ↦ ?_
  obtain ⟨p₁, hp₁C, hp₁, hmod₁⟩ :=
    Nat.forall_exists_prime_gt_and_modEq C ha.ne' (Nat.coprime_one_left a)
  obtain ⟨p₂, hp₂_gt, hp₂, hmod₂⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max p₁ (a * X + b)) ha.ne' hcop.symm
  have hp₁₂ : p₁ < p₂ := (le_max_left _ _).trans_lt hp₂_gt
  have hp₂_bound : a * X + b < p₂ := (le_max_right _ _).trans_lt hp₂_gt
  have hmod_mul : p₁ * p₂ ≡ b [MOD a] := by simpa using hmod₁.mul hmod₂
  have hp₁_pos : 1 ≤ p₁ := hp₁.pos
  have hb_le : b ≤ p₁ * p₂ := by nlinarith
  have hdvd : a ∣ p₁ * p₂ - b :=
    (Nat.modEq_iff_dvd' hb_le).mp hmod_mul.symm
  obtain ⟨x, hx⟩ := hdvd
  have haxb : a * x + b = p₁ * p₂ := by omega
  have hXlt : X < x := by
    have hlt_mul : a * X < a * x := by nlinarith
    exact (Nat.mul_lt_mul_left ha).mp hlt_mul
  refine ⟨x, ⟨by omega, ?_⟩, hXlt⟩
  rw [haxb]
  exact hp₁.mul_mem_e2Set hp₂ hp₁₂.ne hp₁C (hp₁C.trans hp₁₂)

/-- Equal-slope simultaneous exact $E_2(C)$-quotient theorem: if $a_i = a_j$ and both $r_i$ and
$r_j$ are coprime to $|a_i - a_j|$, then $r_i = r_j = 1$ and infinitely many $x > 0$ yield
simultaneous exact $E_2(C)$-quotients for $a_i x + 1$ and $a_j x + 1$. -/
theorem eq_one_and_infinite_isExactE2Quotient_of_eq {a r : Fin 3 → ℕ} (ha : ∀ k, 0 < a k)
    {i j : Fin 3} (heq : a i = a j)
    (hcop_i : (r i).Coprime ((a i : ℤ) - (a j : ℤ)).natAbs)
    (hcop_j : (r j).Coprime ((a j : ℤ) - (a i : ℤ)).natAbs) :
    r i = 1 ∧ r j = 1 ∧ ∀ C : ℕ,
      {x : ℕ | 0 < x ∧ IsExactE2Quotient (r i) (a i * x + 1) C ∧
        IsExactE2Quotient (r j) (a j * x + 1) C}.Infinite := by
  have hri : r i = 1 := by
    rw [heq, sub_self, Int.natAbs_zero, Nat.coprime_zero_right] at hcop_i
    exact hcop_i
  have hrj : r j = 1 := by
    rw [heq, sub_self, Int.natAbs_zero, Nat.coprime_zero_right] at hcop_j
    exact hcop_j
  refine ⟨hri, hrj, fun C ↦ ?_⟩
  have hinf := infinite_linear_mem_e2Set_of_coprime (ha i) (Nat.coprime_one_right (a i)) C
  refine hinf.mono ?_
  rintro x ⟨hx, hmem⟩
  change 0 < x ∧ IsExactE2Quotient (r i) (a i * x + 1) C ∧ IsExactE2Quotient (r j) (a j * x + 1) C
  rw [hri, hrj, ← heq, isExactE2Quotient_one_left]
  exact ⟨hx, hmem, hmem⟩

/-! ### Chinese Remainder Theorem progression reduction -/

private lemma exists_nat_linear_dvd_of_coprime {r a : ℕ} (b : ℤ) (hr : 0 < r)
    (hcop : r.Coprime a) : ∃ u : ℕ, (r : ℤ) ∣ (a : ℤ) * (u : ℤ) + b := by
  have : NeZero r := ⟨hr.ne'⟩
  let ua : (ZMod r)ˣ := ZMod.unitOfCoprime a hcop.symm
  let z : ZMod r := -(↑ua⁻¹ : ZMod r) * (b : ZMod r)
  refine ⟨z.val, (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val z]
  have hua : (a : ZMod r) * (↑ua⁻¹ : ZMod r) = 1 := by
    change (ua : ZMod r) * (↑ua⁻¹ : ZMod r) = 1
    exact Units.mul_inv ua
  calc
    (a : ZMod r) * (-(↑ua⁻¹ : ZMod r) * (b : ZMod r)) + (b : ZMod r)
      = -((a : ZMod r) * (↑ua⁻¹ : ZMod r)) * (b : ZMod r) + (b : ZMod r) := by ring
    _ = 0 := by rw [hua]; ring

private lemma exists_crt_fin_three {r : Fin 3 → ℕ}
    (hcop : Pairwise fun i j ↦ (r i).Coprime (r j)) (u : Fin 3 → ℕ) :
    ∃ x : ℕ, ∀ i : Fin 3, x ≡ u i [MOD r i] := by
  have h01 : (r 0).Coprime (r 1) := hcop (by decide)
  have h02 : (r 0).Coprime (r 2) := hcop (by decide)
  have h12 : (r 1).Coprime (r 2) := hcop (by decide)
  have h01_2 : (r 0 * r 1).Coprime (r 2) := h02.mul_left h12
  let c01 := Nat.chineseRemainder h01 (u 0) (u 1)
  let c012 := Nat.chineseRemainder h01_2 c01.val (u 2)
  refine ⟨c012.val, fun i ↦ ?_⟩
  fin_cases i
  · exact (c012.property.1.of_mul_right (r 1)).trans c01.property.1
  · exact (c012.property.1.of_mul_left (r 0)).trans c01.property.2
  · exact c012.property.2

/-- Chinese Remainder Theorem progression reduction for three integer linear forms constrained by
pairwise coprime moduli $r_0, r_1, r_2$: produces a shift $x_0 \in \mathbb{N}$ and positive
coefficients $A, B : \mathrm{Fin}\,3 \to \mathbb{N}$ factoring $a_i(x_0 + R y) + b_i =
r_i(A_i y + B_i)$ with nonzero discriminant and full admissibility across all primes. -/
theorem exists_crt_progression_admissible_triple
    (a r : Fin 3 → ℕ) (b : Fin 3 → ℤ)
    (ha : ∀ i, 0 < a i) (hr : ∀ i, 0 < r i)
    (hcop_rr : Pairwise fun i j ↦ (r i).Coprime (r j))
    (hcop_ra : ∀ i, (r i).Coprime (a i))
    (hcop_det : ∀ i j, i ≠ j → (r i).Coprime ((a i : ℤ) * b j - (a j : ℤ) * b i).natAbs)
    (hdisc : Int.linearFormDiscriminant 3 (fun i ↦ (a i : ℤ)) b ≠ 0)
    (hadm_outside :
      ∀ p : ℕ, p.Prime → ¬ p ∣ ∏ i, r i →
        Int.linearFormSolutionCount 3 (fun i ↦ (a i : ℤ)) b p < p) :
    let R := ∏ i, r i
    ∃ (x₀ : ℕ) (A B : Fin 3 → ℕ),
      (∀ i, 0 < A i) ∧ (∀ i, 0 < B i) ∧
      (∀ i y, (a i : ℤ) * (x₀ + R * y : ℕ) + b i = (r i : ℤ) * (A i * y + B i : ℕ)) ∧
      Int.linearFormDiscriminant 3 (fun i ↦ (A i : ℤ)) (fun i ↦ (B i : ℤ)) ≠ 0 ∧
      Int.IsAdmissibleLinearFormTuple 3 (fun i ↦ (A i : ℤ)) (fun i ↦ (B i : ℤ)) := by
  intro R
  have hR_pos : 0 < R := Finset.prod_pos fun i _ ↦ hr i
  choose u hu using fun i : Fin 3 ↦ exists_nat_linear_dvd_of_coprime (b i) (hr i) (hcop_ra i)
  obtain ⟨x_crt, hxcrt⟩ := exists_crt_fin_three hcop_rr u
  let K : ℕ := (Finset.univ.sup fun i : Fin 3 ↦ (b i).natAbs) + 1
  let x₀ : ℕ := x_crt + K * R
  have hri_dvd_R : ∀ i : Fin 3, r i ∣ R := fun i ↦ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hx₀_pos_val : ∀ i : Fin 3, 0 < (a i : ℤ) * (x₀ : ℤ) + b i := fun i ↦ by
    have hb_le : (b i).natAbs ≤ Finset.univ.sup fun j : Fin 3 ↦ (b j).natAbs :=
      Finset.le_sup (f := fun j : Fin 3 ↦ (b j).natAbs) (Finset.mem_univ i)
    have hKR : K ≤ K * R := Nat.le_mul_of_pos_right K hR_pos
    have hx₀_ge : K ≤ x₀ := hKR.trans (Nat.le_add_left _ _)
    have hax₀ : (K : ℤ) ≤ (a i : ℤ) * (x₀ : ℤ) :=
      (Int.ofNat_le.mpr hx₀_ge).trans
        (le_mul_of_one_le_left (Nat.cast_nonneg x₀) (by exact_mod_cast ha i))
    have hK_gt : (b i).natAbs < K := Nat.lt_add_one_iff.mpr hb_le
    omega
  have hx₀_dvd : ∀ i : Fin 3, (r i : ℤ) ∣ (a i : ℤ) * (x₀ : ℤ) + b i := fun i ↦ by
    have hmod_crt : (x_crt : ℤ) ≡ (u i : ℤ) [ZMOD (r i : ℤ)] :=
      Int.natCast_modEq_iff.mpr (hxcrt i)
    have hR_dvd : (r i : ℤ) ∣ (K : ℤ) * (R : ℤ) :=
      dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (hri_dvd_R i)) _
    have hx₀_mod : (x₀ : ℤ) ≡ (u i : ℤ) [ZMOD (r i : ℤ)] := by
      have h1 : (x₀ : ℤ) ≡ (x_crt : ℤ) [ZMOD (r i : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        have heq : (x_crt : ℤ) - (x₀ : ℤ) = -((K : ℤ) * (R : ℤ)) := by
          dsimp [x₀]; ring
        rw [heq]
        exact hR_dvd.neg_right
      exact h1.trans hmod_crt
    have hlin_mod :
        (a i : ℤ) * (x₀ : ℤ) + b i ≡ (a i : ℤ) * (u i : ℤ) + b i [ZMOD (r i : ℤ)] :=
      ((Int.ModEq.refl (a i : ℤ)).mul hx₀_mod).add (Int.ModEq.refl (b i))
    have hsub_dvd : (r i : ℤ) ∣
        ((a i : ℤ) * (x₀ : ℤ) + b i) - ((a i : ℤ) * (u i : ℤ) + b i) :=
      Int.modEq_iff_dvd.mp hlin_mod.symm
    have hsum := dvd_add hsub_dvd (hu i)
    rwa [sub_add_cancel] at hsum
  let A : Fin 3 → ℕ := fun i ↦ a i * (R / r i)
  choose q hq using hx₀_dvd
  have hq_pos : ∀ i : Fin 3, 0 < q i := fun i ↦ by
    have hpos := hx₀_pos_val i
    rw [hq i] at hpos
    exact pos_of_mul_pos_right hpos (Nat.cast_nonneg (r i))
  let B : Fin 3 → ℕ := fun i ↦ (q i).toNat
  have hB_pos : ∀ i : Fin 3, 0 < B i := fun i ↦ Int.lt_toNat.mpr (hq_pos i)
  have hrB : ∀ i : Fin 3, (r i : ℤ) * (B i : ℤ) = (a i : ℤ) * (x₀ : ℤ) + b i := fun i ↦ by
    dsimp [B]
    rw [Int.toNat_of_nonneg (hq_pos i).le, ← hq i]
  have hA_pos : ∀ i : Fin 3, 0 < A i := fun i ↦
    Nat.mul_pos (ha i) (Nat.div_pos (Nat.le_of_dvd hR_pos (hri_dvd_R i)) (hr i))
  have hrA : ∀ i : Fin 3, r i * A i = a i * R := fun i ↦ by
    dsimp [A]
    rw [← mul_assoc, mul_comm (r i) (a i), mul_assoc, Nat.mul_div_cancel' (hri_dvd_R i)]
  have hfac : ∀ i y, (a i : ℤ) * (x₀ + R * y : ℕ) + b i = (r i : ℤ) * (A i * y + B i : ℕ) :=
    fun i y ↦ by
      have hrA_Z : (r i : ℤ) * (A i : ℤ) = (a i : ℤ) * (R : ℤ) := by exact_mod_cast hrA i
      calc
        (a i : ℤ) * (x₀ + R * y : ℕ) + b i
          = (a i : ℤ) * (R : ℤ) * (y : ℤ) + ((a i : ℤ) * (x₀ : ℤ) + b i) := by push_cast; ring
        _ = (r i : ℤ) * (A i : ℤ) * (y : ℤ) + (r i : ℤ) * (B i : ℤ) := by rw [hrA_Z, hrB i]
        _ = (r i : ℤ) * (A i * y + B i : ℕ) := by push_cast; ring
  have hdet_id : ∀ i j : Fin 3,
      (r i : ℤ) * (r j : ℤ) * ((A i : ℤ) * (B j : ℤ) - (A j : ℤ) * (B i : ℤ)) =
        (R : ℤ) * ((a i : ℤ) * b j - (a j : ℤ) * b i) := fun i j ↦ by
    have hrAi : (r i : ℤ) * (A i : ℤ) = (a i : ℤ) * (R : ℤ) := by exact_mod_cast hrA i
    have hrAj : (r j : ℤ) * (A j : ℤ) = (a j : ℤ) * (R : ℤ) := by exact_mod_cast hrA j
    calc
      (r i : ℤ) * (r j : ℤ) * ((A i : ℤ) * (B j : ℤ) - (A j : ℤ) * (B i : ℤ))
        = ((r i : ℤ) * (A i : ℤ)) * ((r j : ℤ) * (B j : ℤ)) -
            ((r j : ℤ) * (A j : ℤ)) * ((r i : ℤ) * (B i : ℤ)) := by ring
      _ = ((a i : ℤ) * (R : ℤ)) * ((a j : ℤ) * (x₀ : ℤ) + b j) -
            ((a j : ℤ) * (R : ℤ)) * ((a i : ℤ) * (x₀ : ℤ) + b i) := by
          rw [hrAi, hrAj, hrB i, hrB j]
      _ = (R : ℤ) * ((a i : ℤ) * b j - (a j : ℤ) * b i) := by ring
  have hdisc_AB : Int.linearFormDiscriminant 3 (fun i ↦ (A i : ℤ)) (fun i ↦ (B i : ℤ)) ≠ 0 := by
    obtain ⟨_, hdet_ab⟩ := Int.linearFormDiscriminant_ne_zero_iff.mp hdisc
    refine Int.linearFormDiscriminant_ne_zero_iff.mpr
      ⟨fun i ↦ Nat.cast_ne_zero.mpr (hA_pos i).ne', fun i j hij ↦ ?_⟩
    intro hzero
    have h1 := hdet_id i j
    rw [hzero, mul_zero] at h1
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hR_pos.ne') (hdet_ab i j hij) h1.symm
  refine ⟨x₀, A, B, hA_pos, hB_pos, hfac, hdisc_AB, ?_⟩
  rw [Int.isAdmissibleLinearFormTuple_def]
  intro p hp
  by_cases hpR : p ∣ R
  · obtain ⟨i, _, hpri⟩ := Prime.exists_mem_finset_dvd hp.prime hpR
    have hp_not_rj : ∀ j : Fin 3, j ≠ i → ¬ p ∣ r j := fun j hji hprj ↦
      Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpri hprj (hcop_rr hji.symm)
    have hp_dvd_Aj : ∀ j : Fin 3, j ≠ i → (p : ℤ) ∣ (A j : ℤ) := fun j hji ↦ by
      refine Int.ofNat_dvd.mpr (dvd_mul_of_dvd_right ?_ (a j))
      have hprod_erase : R / r j = ∏ k ∈ Finset.univ.erase j, r k :=
        (Nat.eq_div_of_mul_eq_right (hr j).ne'
          (Finset.mul_prod_erase Finset.univ r (Finset.mem_univ j))).symm
      rw [hprod_erase]
      exact dvd_trans hpri (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hji.symm,
        Finset.mem_univ i⟩))
    have hp_not_Bj : ∀ j : Fin 3, j ≠ i → ¬ (p : ℤ) ∣ (B j : ℤ) := fun j hji hpBj ↦ by
      have hid : (a i : ℤ) * ((r j : ℤ) * (B j : ℤ)) - (a j : ℤ) * ((r i : ℤ) * (B i : ℤ)) =
          (a i : ℤ) * b j - (a j : ℤ) * b i := by
        rw [hrB j, hrB i]; ring
      have hdvd1 : (p : ℤ) ∣ (a i : ℤ) * ((r j : ℤ) * (B j : ℤ)) :=
        dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hpBj _) _
      have hdvd2 : (p : ℤ) ∣ (a j : ℤ) * ((r i : ℤ) * (B i : ℤ)) :=
        dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hpri) _) _
      have hdvd_detZ : (p : ℤ) ∣ (a i : ℤ) * b j - (a j : ℤ) * b i := by
        rw [← hid]
        exact _root_.dvd_sub hdvd1 hdvd2
      have hdvd_det : p ∣ ((a i : ℤ) * b j - (a j : ℤ) * b i).natAbs :=
        Int.ofNat_dvd_left.mp hdvd_detZ
      exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpri hdvd_det (hcop_det i j hji.symm)
    have hp_not_Ai : ¬ (p : ℤ) ∣ (A i : ℤ) := fun hpAi_Z ↦ by
      have hpAi : p ∣ a i * (R / r i) := Int.ofNat_dvd.mp hpAi_Z
      rcases hp.dvd_mul.mp hpAi with hpai | hpdiv
      · exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpri hpai (hcop_ra i)
      · have hprod_erase : R / r i = ∏ k ∈ Finset.univ.erase i, r k :=
          (Nat.eq_div_of_mul_eq_right (hr i).ne'
            (Finset.mul_prod_erase Finset.univ r (Finset.mem_univ i))).symm
        rw [hprod_erase] at hpdiv
        obtain ⟨j, hj_mem, hprj⟩ := Prime.exists_mem_finset_dvd hp.prime hpdiv
        exact hp_not_rj j (Finset.mem_erase.mp hj_mem).1 hprj
    have hpZ : _root_.Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    by_cases hpBi : (p : ℤ) ∣ (B i : ℤ)
    · refine Int.linearFormSolutionCount_lt_of_exists_not_dvd (n := 1) hp.one_lt fun hdvd ↦ ?_
      obtain ⟨k, _, hpk⟩ := Prime.exists_mem_finset_dvd hpZ hdvd
      by_cases hki : k = i
      · subst hki
        rw [Nat.cast_one, mul_one] at hpk
        exact hp_not_Ai ((dvd_add_left hpBi).mp hpk)
      · rw [Nat.cast_one, mul_one] at hpk
        exact hp_not_Bj k hki ((dvd_add_right (hp_dvd_Aj k hki)).mp hpk)
    · refine Int.linearFormSolutionCount_lt_of_exists_not_dvd (n := 0) hp.pos fun hdvd ↦ ?_
      obtain ⟨k, _, hpk⟩ := Prime.exists_mem_finset_dvd hpZ hdvd
      rw [Nat.cast_zero, mul_zero, zero_add] at hpk
      by_cases hki : k = i
      · subst hki; exact hpBi hpk
      · exact hp_not_Bj k hki hpk
  · obtain ⟨n, _, hndvd⟩ :=
      Int.linearFormSolutionCount_lt_iff_exists_not_dvd.mp (hadm_outside p hp hpR)
    have : NeZero p := ⟨hp.ne_zero⟩
    have hcop_Rp : R.Coprime p := (hp.coprime_iff_not_dvd.mpr hpR).symm
    let uR : (ZMod p)ˣ := ZMod.unitOfCoprime R hcop_Rp
    let yz : ZMod p := (↑uR⁻¹ : ZMod p) * ((n : ZMod p) - (x₀ : ZMod p))
    refine Int.linearFormSolutionCount_lt_of_exists_not_dvd (n := yz.val) (ZMod.val_lt yz)
      fun hdvd ↦ hndvd ?_
    have hyz_mod : (x₀ : ZMod p) + (R : ZMod p) * (yz.val : ZMod p) = (n : ZMod p) := by
      rw [ZMod.natCast_zmod_val yz]
      have huR : (R : ZMod p) * (↑uR⁻¹ : ZMod p) = 1 := Units.mul_inv uR
      calc
        (x₀ : ZMod p) + (R : ZMod p) * ((↑uR⁻¹ : ZMod p) * ((n : ZMod p) - (x₀ : ZMod p)))
          = (x₀ : ZMod p) + ((R : ZMod p) * (↑uR⁻¹ : ZMod p)) *
              ((n : ZMod p) - (x₀ : ZMod p)) := by ring
        _ = (n : ZMod p) := by rw [huR]; ring
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd ⊢
    have hprod_eq :
        ((∏ k : Fin 3, ((a k : ℤ) * (n : ℤ) + b k) : ℤ) : ZMod p) =
          (∏ k : Fin 3, (r k : ZMod p)) *
            ((∏ k : Fin 3, ((A k : ℤ) * (yz.val : ℤ) + (B k : ℤ)) : ℤ) : ZMod p) := by
      simp only [Int.cast_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hfk := congrArg (fun z : ℤ ↦ (z : ZMod p)) (hfac k yz.val)
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_add, Nat.cast_mul] at hfk ⊢
      rw [hyz_mod] at hfk
      exact hfk
    rw [hprod_eq, hdvd, mul_zero]

/-! ### Hypothesis-sharpness counterexamples (under standard Lean axioms) -/

/-- Floor-division hazard witness: truncated natural division satisfies $19 / 3 = 6 \in E_2(1)$,
whereas $19$ does not have exact $E_2(1)$-quotient by $3$. -/
theorem exists_div_mem_e2Set_not_isExactE2Quotient :
    19 / 3 ∈ e2Set 1 ∧ ¬ IsExactE2Quotient 3 19 1 := by
  refine ⟨⟨2, 3, Nat.prime_two, Nat.prime_three, by decide, by decide, by decide, by decide⟩, ?_⟩
  rw [isExactE2Quotient_def]
  rintro ⟨hdvd, -⟩
  omega

/-- Dropping admissibility: the positive-slope triple $a = (2, 2, 2)$, $b = (2, 4, 6)$ has nonzero
discriminant $E(a, b) \ne 0$, fails `Int.IsAdmissibleLinearFormTuple` (at $p = 2$), and never
takes values in `Nat.e2Set 2`. -/
theorem even_triple_not_admissible_and_notMem_e2Set :
    let a : Fin 3 → ℕ := ![2, 2, 2]
    let b : Fin 3 → ℕ := ![2, 4, 6]
    (∀ i, 0 < a i) ∧
      Int.linearFormDiscriminant 3 (fun i ↦ (a i : ℤ)) (fun i ↦ (b i : ℤ)) ≠ 0 ∧
      ¬ Int.IsAdmissibleLinearFormTuple 3 (fun i ↦ (a i : ℤ)) (fun i ↦ (b i : ℤ)) ∧
      ∀ (n : ℕ) (i : Fin 3), a i * n + b i ∉ e2Set 2 := by
  intro a b
  have ha : ∀ i : Fin 3, 0 < a i := fun i ↦ by fin_cases i <;> decide
  have hdisc : Int.linearFormDiscriminant 3 (fun i ↦ (a i : ℤ)) (fun i ↦ (b i : ℤ)) ≠ 0 := by
    refine Int.linearFormDiscriminant_ne_zero_iff.mpr ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> decide
    · fin_cases i <;> fin_cases j <;> simp [a, b] at hij ⊢
  have hnot_adm : ¬ Int.IsAdmissibleLinearFormTuple 3 (fun i ↦ (a i : ℤ)) (fun i ↦ (b i : ℤ)) := by
    rw [Int.isAdmissibleLinearFormTuple_def]
    intro hadm
    obtain ⟨n, _, hndvd⟩ :=
      Int.linearFormSolutionCount_lt_iff_exists_not_dvd.mp (hadm 2 Nat.prime_two)
    apply hndvd
    have hdiv0 : (2 : ℤ) ∣ (a 0 : ℤ) * (n : ℤ) + (b 0 : ℤ) := ⟨(n : ℤ) + 1, by simp [a, b]; ring⟩
    exact dvd_trans hdiv0 (Finset.dvd_prod_of_mem _ (Finset.mem_univ 0))
  refine ⟨ha, hdisc, hnot_adm, fun n i hmem ↦ ?_⟩
  obtain ⟨k, hk⟩ := odd_of_mem_e2Set_of_two_le (le_refl 2) hmem
  fin_cases i <;> simp [a, b] at hk <;> omega

/-- Dropping slope-difference coprimality $\gcd(r_i, |a_i - a_j|) = 1$: the triple $a = (1, 7, 13)$,
$r = (2, 3, 5)$ has pairwise distinct positive slopes, pairwise coprime positive moduli, and
$\gcd(r_i, a_j) = 1$ for all $i, j$, yet fails $\gcd(r_i, |a_i - a_j|) = 1$ and admits *zero*
simultaneous exact $E_2(3)$-quotients for any $x \in \mathbb{N}$ and $i < j$. -/
theorem not_exists_pair_isExactE2Quotient_one_seven_thirteen :
    let a : Fin 3 → ℕ := ![1, 7, 13]
    let r : Fin 3 → ℕ := ![2, 3, 5]
    (∀ i, 0 < a i) ∧ (∀ i, 0 < r i) ∧
      Pairwise (fun i j ↦ (r i).Coprime (r j)) ∧
      (∀ i j, (r i).Coprime (a j)) ∧
      Pairwise (fun i j ↦ a i ≠ a j) ∧
      ¬ (∀ i j, i ≠ j → (r i).Coprime ((a i : ℤ) - (a j : ℤ)).natAbs) ∧
      ∀ (x : ℕ) (i j : Fin 3), i < j →
        ¬ (IsExactE2Quotient (r i) (a i * x + 1) 3 ∧ IsExactE2Quotient (r j) (a j * x + 1) 3) := by
  intro a r
  refine ⟨fun i ↦ by fin_cases i <;> decide,
    fun i ↦ by fin_cases i <;> decide,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> revert hij <;> decide,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> decide,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> revert hij <;> decide,
    fun hdiff ↦ by
      have h10 := hdiff 1 0 (by decide)
      revert h10; decide,
    fun x i j hij ⟨hi, hj⟩ ↦ ?_⟩
  obtain ⟨-, q₁, hq₁, hm₁⟩ := isExactE2Quotient_iff_exists.mp hi
  obtain ⟨-, q₂, hq₂, hm₂⟩ := isExactE2Quotient_iff_exists.mp hj
  obtain ⟨k₁, hk₁⟩ := odd_of_mem_e2Set_of_two_le (by decide : 2 ≤ 3) hq₁
  obtain ⟨k₂, hk₂⟩ := odd_of_mem_e2Set_of_two_le (by decide : 2 ≤ 3) hq₂
  have hnot3 : ¬ 3 ∣ q₂ := not_dvd_of_mem_e2Set_of_le hq₂ Nat.prime_three (le_refl 3)
  fin_cases i <;> fin_cases j
  · exact (lt_irrefl _ hij).elim
  · dsimp [a, r] at hm₁ hm₂; omega
  · dsimp [a, r] at hm₁ hm₂; omega
  · exact (not_lt_of_gt (by decide : (0 : Fin 3) < 1) hij).elim
  · exact (lt_irrefl _ hij).elim
  · dsimp [a, r] at hm₁ hm₂
    apply hnot3
    have hdiv3 : 3 ∣ 5 * q₂ := by omega
    exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 3 5) hdiv3)
  · exact (not_lt_of_gt (by decide : (0 : Fin 3) < 2) hij).elim
  · exact (not_lt_of_gt (by decide : (1 : Fin 3) < 2) hij).elim
  · exact (lt_irrefl _ hij).elim

end Nat
