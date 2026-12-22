module

public import PaperLib.NumberTheory.Kloosterman.BinaryKloosterman

import PaperLib.NumberTheory.Kloosterman.TeichmullerSum
import Mathlib.Algebra.CharP.Two
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# 2-Adic Congruences for Binary Kloosterman Sums Modulo 8 and Modulo 16

Over a finite field $F$ of characteristic $2$ with $m = [F : \mathbb{F}_2]$ ($|F| = 2^m$), lifting
$\mathcal{K}_{2^m}(a)$ into $W_2(F)$ as
$2^m - 2 \sum_{x \in F^\times} \tau(\mathrm{Tr}_{2^m}(x^{-1} + a x))$ characterizes divisibility of
$\mathcal{K}_{2^m}(a)$ by $8$ ($m \ge 3$) and by $16$ ($m \ge 4$), under standard Lean axioms.

## Main declarations

- `FiniteField.eight_dvd_binaryKloostermanSum_iff`,
  `FiniteField.not_eight_dvd_binaryKloostermanSum_one_of_binaryDegree_eq_two`
- `FiniteField.sixteen_dvd_binaryKloostermanSum_iff`,
  `FiniteField.absTrace_eq_zero_and_subtrace_eq_zero_of_dvd_binaryKloostermanSum`
- `FiniteField.binaryKloostermanSum_one_of_binaryDegree_eq_four`,
  `FiniteField.exists_subtrace_ne_zero_of_dvd_binaryKloostermanSum_of_binaryDegree_eq_three`,
  `FiniteField.exists_subtrace_ne_zero_of_dvd_binaryKloostermanSum_galoisField_two_three`

## References

* Lucien Lapierre, Petr Lisonek, *Non-existence results for vectorial bent functions with Dillon
  exponent*, arXiv:2110.15585 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace FiniteField

local notation "τ" => WittVector.teichmuller 2

private lemma sq_inj_char2 {F : Type*} [CommRing F] [IsDomain F] [CharP F 2] :
    Function.Injective fun x : F ↦ x ^ 2 := fun x y hxy ↦ by
  dsimp only at hxy; have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  exact sub_eq_zero.mp (mul_self_eq_zero.mp (by linear_combination hxy + (y ^ 2 - x * y) * h2))

private lemma pow4_inj_char2 {F : Type*} [CommRing F] [IsDomain F] [CharP F 2] :
    Function.Injective fun x : F ↦ x ^ 4 := fun x y hxy ↦
  sq_inj_char2 (sq_inj_char2 (by dsimp only at hxy ⊢; linear_combination hxy))

private lemma sum_sq_char2 {ι F : Type*} [CommRing F] [CharP F 2] (s : Finset ι) (f : ι → F) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, f i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, add_pow_char, ih]

private lemma sum_pow4_char2 {ι F : Type*} [CommRing F] [CharP F 2] (s : Finset ι) (f : ι → F) :
    (∑ i ∈ s, f i) ^ 4 = ∑ i ∈ s, f i ^ 4 := by
  rw [show (∑ i ∈ s, f i) ^ 4 = ((∑ i ∈ s, f i) ^ 2) ^ 2 by ring, sum_sq_char2, sum_sq_char2]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma pow_two_pow_deg {F : Type*} [Field F] [Finite F] [CharP F 2] (y : F) :
    y ^ 2 ^ binaryDegree F = y := by
  let _ := Fintype.ofFinite F; rw [← card_eq_two_pow_binaryDegree]; exact FiniteField.pow_card y

private lemma half_frob_sq {F : Type*} [Field F] [Finite F] [CharP F 2] (y : F) :
    (y ^ 2 ^ (binaryDegree F - 1)) ^ 2 = y := by
  rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (binaryDegree_pos F), pow_two_pow_deg]

private lemma card_sub_one_int {F : Type*} [Field F] [Fintype F] [CharP F 2] :
    (Fintype.card F - 1 : ℤ) = (2 : ℤ) ^ binaryDegree F - 1 := by
  rw [card_eq_two_pow_binaryDegree]; push_cast; rfl

private lemma zpow_two_pow_eq {G : Type*} [DivInvMonoid G] (u : G) (n : ℕ) :
    u ^ ((2 : ℤ) ^ n) = u ^ (2 ^ n) := by
  rw [show ((2 : ℤ) ^ n) = ((2 ^ n : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]

private lemma natCast_two_pow_sub_one {F : Type*} [Field F] [Finite F] [CharP F 2] :
    ((2 ^ binaryDegree F - 1 : ℕ) : F) = 1 := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (binaryDegree_pos F).ne'
  rw [show 2 ^ binaryDegree F - 1 = 2 * (2 ^ r - 1) + 1 by
    rw [hr, pow_succ']; have := Nat.one_le_two_pow (n := r); omega]; push_cast
  rw [show (2 : F) = 0 from CharP.cast_eq_zero F 2, zero_mul, zero_add]

private lemma dvd_iff_eq_zero_of_abs_lt {d k : ℤ} (hlo : -d < k) (hhi : k < d) : d ∣ k ↔ k = 0 :=
  ⟨fun ⟨q, hq⟩ ↦ by
    have hd : 0 < d := by omega
    have hq0 : q = 0 := by have : -1 < q ∧ q < 1 := ⟨by nlinarith, by nlinarith⟩; omega
    rw [hq0, mul_zero] at hq; exact hq, fun hk ↦ hk ▸ dvd_zero d⟩

private lemma two_pow_bounds {m i : ℕ} (hm : 2 ≤ m) (hi : i < m) : (0 : ℤ) < (2 : ℤ) ^ i ∧
    (2 : ℤ) ^ i ≤ (2 : ℤ) ^ (m - 1) ∧ 2 * (2 : ℤ) ^ (m - 1) = (2 : ℤ) ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm; refine ⟨by positivity,
    by exact_mod_cast Nat.pow_le_pow_right (n := 2) (by omega) (Nat.le_pred_of_lt hi),
    by rw [show 2 + d - 1 = 1 + d by omega]; ring⟩

private lemma sum_units_teich_zpow {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (k : ℤ) : ∑ x : Fˣ, τ ((x : F) ^ k) =
      if (Fintype.card F - 1 : ℤ) ∣ k then ((Fintype.card F - 1 : ℕ) : WittVector 2 F) else 0 := by
  have hc_int : (Fintype.card F - 1 : ℤ) = (Fintype.card Fˣ : ℤ) := by
    rw [Fintype.card_units]; have := Fintype.card_pos (α := F); omega
  split_ifs with hdvd
  · obtain ⟨q, hq⟩ := hdvd; have hterm : ∀ x : Fˣ, τ ((x : F) ^ k) = 1 := fun x ↦ by
      rw [← Units.val_zpow_eq_zpow_val, show x ^ k = 1 by
        rw [hq, hc_int, zpow_mul, zpow_natCast, pow_card_eq_one, one_zpow], Units.val_one, map_one]
    simp [hterm, Fintype.card_units]
  · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hgk : g ^ k ≠ 1 := fun h1 ↦ hdvd <| by
      rw [hc_int, ← Nat.card_eq_fintype_card, ← orderOf_eq_card_of_forall_mem_zpowers hg]
      exact orderOf_dvd_iff_zpow_eq_one.mpr h1
    have hT_ne : τ ((g : F) ^ k) - 1 ≠ 0 := fun h0 ↦ hgk <| Units.ext <| by
      have hc := congrArg (WittVector.constantCoeff (p := 2) (R := F)) h0
      simp only [map_sub, map_one, map_zero, WittVector.constantCoeff_apply,
        WittVector.teichmuller_coeff_zero] at hc
      rwa [Units.val_zpow_eq_zpow_val, Units.val_one, ← sub_eq_zero]
    set S : WittVector 2 F := ∑ x : Fˣ, τ ((x : F) ^ k)
    have hmul_S : τ ((g : F) ^ k) * S = S := by
      rw [Finset.mul_sum]; refine Fintype.sum_bijective (g * ·) (Group.mulLeft_bijective g) _ _
        fun x ↦ by rw [← map_mul, ← mul_zpow, Units.val_mul]
    exact (mul_eq_zero.mp (show (τ ((g : F) ^ k) - 1) * S = 0 by
      linear_combination hmul_S)).resolve_left hT_ne

private lemma sum_units_zpow_field {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (k : ℤ) : ∑ x : Fˣ, (x : F) ^ k = if (Fintype.card F - 1 : ℤ) ∣ k then 1 else 0 := by
  have hc := congrArg (WittVector.constantCoeff (p := 2) (R := F)) (sum_units_teich_zpow (F := F) k)
  rw [map_sum] at hc; simp only [WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero] at hc; rw [hc]; split_ifs
  · rw [card_eq_two_pow_binaryDegree, ← WittVector.constantCoeff_apply, map_natCast]
    exact natCast_two_pow_sub_one
  · exact WittVector.zero_coeff 2 F 0

private lemma witt_kloosterman_eq {F : Type*} [Field F] [Fintype F] [CharP F 2] (a : F) :
    let _ := Classical.decEq F
    (binaryKloostermanSum F a : WittVector 2 F) = (2 : WittVector 2 F) ^ binaryDegree F -
      2 * ∑ x : Fˣ, τ (absTrace (binaryDegree F) ((x : F)⁻¹ + a * (x : F))) := by
  let _ := Classical.decEq F; dsimp only; rw [binaryKloostermanSum_eq_one_add_sum_units]; push_cast
  have hterm : ∀ x : Fˣ, (binaryAddChar F ℤ ((x : F)⁻¹ + a * (x : F)) : WittVector 2 F) =
      1 - 2 * τ (absTrace (binaryDegree F) ((x : F)⁻¹ + a * (x : F))) := fun x ↦ by
    rw [binaryAddChar_def]; dsimp only
    rcases absTrace_binaryDegree_eq_zero_or_one ((x : F)⁻¹ + a * (x : F)) with h0 | h1
    · rw [h0, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, WittVector.teichmuller_zero]; ring
    · rw [h1, ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero, map_one]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]; have hnat : 1 + Fintype.card Fˣ = 2 ^ binaryDegree F := by
    rw [Fintype.card_units, card_eq_two_pow_binaryDegree]
    have := Nat.one_le_two_pow (n := binaryDegree F); omega
  linear_combination (by simpa using congrArg (Nat.cast (R := WittVector 2 F)) hnat :
    1 + (Fintype.card Fˣ : WittVector 2 F) = (2 : WittVector 2 F) ^ binaryDegree F)

private def klooCoeff {F : Type*} [Field F] (m : ℕ) (a : F) : Fin (m + m) → F :=
  Fin.addCases (fun _ ↦ 1) (fun i ↦ a ^ 2 ^ i.val)

private def klooExp (m : ℕ) : Fin (m + m) → ℤ :=
  Fin.addCases (fun i ↦ -((2 : ℤ) ^ i.val)) (fun i ↦ (2 : ℤ) ^ i.val)

private def klooTerm {F : Type*} [Field F] (m : ℕ) (a : F) (x : Fˣ) (r : Fin (m + m)) : F :=
  klooCoeff m a r * (x : F) ^ klooExp m r

private lemma klooCoeff_castAdd {F : Type*} [Field F] (m : ℕ) (a : F) (i : Fin m) :
    klooCoeff m a (Fin.castAdd m i) = 1 := Fin.addCases_left i

private lemma klooCoeff_natAdd {F : Type*} [Field F] (m : ℕ) (a : F) (i : Fin m) :
    klooCoeff m a (Fin.natAdd m i) = a ^ 2 ^ i.val := Fin.addCases_right i

private lemma klooExp_castAdd (m : ℕ) (i : Fin m) :
    klooExp m (Fin.castAdd m i) = -((2 : ℤ) ^ i.val) := Fin.addCases_left i

private lemma klooExp_natAdd (m : ℕ) (i : Fin m) :
    klooExp m (Fin.natAdd m i) = (2 : ℤ) ^ i.val := Fin.addCases_right i

private lemma fin_add_eq (m : ℕ) (r : Fin (m + m)) :
    (∃ i : Fin m, r = Fin.castAdd m i) ∨ (∃ i : Fin m, r = Fin.natAdd m i) :=
  if h : r.val < m then Or.inl ⟨⟨r.val, h⟩, Fin.ext rfl⟩
  else Or.inr ⟨⟨r.val - m, by omega⟩, Fin.ext (by dsimp; omega)⟩

private lemma sum_klooTerm_eq_absTrace {F : Type*} [Field F] [CharP F 2] (m : ℕ) (a : F) (x : Fˣ) :
    ∑ r : Fin (m + m), klooTerm m a x r = absTrace m ((x : F)⁻¹ + a * (x : F)) := by
  rw [Fin.sum_univ_add, absTrace_add, absTrace_def, absTrace_def, ← Fin.sum_univ_eq_sum_range,
    ← Fin.sum_univ_eq_sum_range]; congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · rw [klooTerm, klooCoeff_castAdd, klooExp_castAdd, one_mul, zpow_neg, zpow_two_pow_eq, inv_pow]
  · rw [klooTerm, klooCoeff_natAdd, klooExp_natAdd, zpow_two_pow_eq, mul_pow]

private lemma sum_units_teich_klooTerm {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {m : ℕ} (hm : 2 ≤ m) {a : F} (ha : a ≠ 0) (hm_eq : m = binaryDegree F) :
    ∑ x : Fˣ, ∑ r : Fin (m + m), τ (klooTerm m a x r) = 0 := by
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hnd : ∀ i : Fin m, ∀ ε : ℤ, (ε = 1 ∨ ε = -1) →
      ¬ (Fintype.card F - 1 : ℤ) ∣ (ε * (2 : ℤ) ^ i.val) := fun i ε hε hd ↦ by
    obtain ⟨hp, hle, hm2⟩ := two_pow_bounds hm i.isLt
    have h2m1 : (2 : ℤ) ≤ (2 : ℤ) ^ (m - 1) := by
      exact_mod_cast Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ m - 1 by omega)
    rw [card_sub_one_int, ← hm_eq,
      dvd_iff_eq_zero_of_abs_lt (by rcases hε with rfl | rfl <;> linarith)
        (by rcases hε with rfl | rfl <;> linarith)] at hd; rcases hε with rfl | rfl <;> linarith
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := fin_add_eq m r
  · simp_rw [show ∀ x : Fˣ, klooTerm m a x (Fin.castAdd m i) = (x : F) ^ (-((2 : ℤ) ^ i.val)) from
      fun _ ↦ by rw [klooTerm, klooCoeff_castAdd, klooExp_castAdd, one_mul], sum_units_teich_zpow]
    exact ite_eq_right_iff.mpr fun hd ↦ (hnd i (-1) (Or.inr rfl) (by simpa using hd)).elim
  · let ua : Fˣ := Units.mk0 a ha
    simp_rw [show ∀ x : Fˣ, klooTerm m a x (Fin.natAdd m i) =
        ((ua * x : Fˣ) : F) ^ ((2 : ℤ) ^ i.val)
      from fun x ↦ by rw [klooTerm, klooCoeff_natAdd, klooExp_natAdd, zpow_two_pow_eq,
        zpow_two_pow_eq, Units.val_mul, Units.val_mk0, mul_pow]]
    rw [Fintype.sum_bijective (ua * ·) (Group.mulLeft_bijective ua) _
      (fun y : Fˣ ↦ τ ((y : F) ^ ((2 : ℤ) ^ i.val))) fun _ ↦ rfl, sum_units_teich_zpow]
    exact ite_eq_right_iff.mpr fun hd ↦ (hnd i 1 (Or.inl rfl) (by simpa using hd)).elim

private def finCycSucc {m : ℕ} (hm : 0 < m) (i : Fin m) : Fin m :=
    ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩

private lemma pow_two_pow_finCycSucc {F : Type*} [Field F] [Finite F] [CharP F 2] {m : ℕ}
    (hm : m = binaryDegree F) (hm_pos : 0 < m) (a : F) (i : Fin m) :
    a ^ 2 ^ (finCycSucc hm_pos i).val = (a ^ 2 ^ i.val) ^ 2 := by
  by_cases hk : i.val + 1 < m
  · rw [show (finCycSucc hm_pos i).val = i.val + 1 from Nat.mod_eq_of_lt hk, pow_succ, pow_mul]
  · have hi_eq : i.val + 1 = m := by omega
    rw [show (finCycSucc hm_pos i).val = 0 by dsimp only [finCycSucc]; rw [hi_eq, Nat.mod_self],
      pow_zero, pow_one, ← pow_mul, ← pow_succ, hi_eq, hm, pow_two_pow_deg]

private lemma pair_exp_dvd_iff {m : ℕ} (hm : 3 ≤ m) {r s : Fin (m + m)} (hrs : r < s) :
    ((2 : ℤ) ^ m - 1) ∣ (klooExp m r + klooExp m s) ↔
      ∃ i : Fin m, r = Fin.castAdd m i ∧ s = Fin.natAdd m i := by
  refine ⟨fun hdvd ↦ ?_, fun ⟨i, hr, hs⟩ ↦ by rw [hr, hs, klooExp_castAdd, klooExp_natAdd]; simp⟩
  have hm2 : (2 : ℤ) ≤ (2 : ℤ) ^ (m - 2) :=
    by exact_mod_cast Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ m - 2 by omega)
  have two_pow_pred2 : ∀ {u : ℕ}, u < m - 1 → (2 : ℤ) ^ u ≤ (2 : ℤ) ^ (m - 2) := fun {u} hu ↦
    by exact_mod_cast Nat.pow_le_pow_right (n := 2) (by omega) (show u ≤ m - 2 by omega)
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := fin_add_eq m r <;> obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := fin_add_eq m s
  · rw [Fin.lt_def, Fin.val_castAdd, Fin.val_castAdd] at hrs
    have hj_lt : j.val < m := j.isLt
    have hi := two_pow_pred2 (show i.val < m - 1 by omega)
    obtain ⟨hpi, _, _⟩ := two_pow_bounds (by omega) i.isLt
    obtain ⟨hpj, hj, hm2'⟩ := two_pow_bounds (by omega) j.isLt
    have h4 : (2 : ℤ) ^ m = 4 * (2 : ℤ) ^ (m - 2) := by
      have : (2 : ℤ) ^ (m - 1) = 2 * (2 : ℤ) ^ (m - 2) := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
        rw [hd, show 3 + d - 1 = 2 + d by omega, show 3 + d - 2 = 1 + d by omega]; ring
      linarith
    rw [klooExp_castAdd, klooExp_castAdd, dvd_iff_eq_zero_of_abs_lt (by linarith) (by linarith)]
      at hdvd; linarith
  · obtain ⟨hpi, hi, _⟩ := two_pow_bounds (by omega) i.isLt
    obtain ⟨hpj, hj, hm2'⟩ := two_pow_bounds (by omega) j.isLt
    rw [klooExp_castAdd, klooExp_natAdd, dvd_iff_eq_zero_of_abs_lt (by linarith) (by linarith)]
      at hdvd
    exact ⟨i, rfl, congrArg (Fin.natAdd m) (Fin.ext (Nat.pow_right_injective (by decide : 1 < 2)
      (by exact_mod_cast (by linarith : (2 : ℤ) ^ j.val = (2 : ℤ) ^ i.val) :
        (2 : ℕ) ^ j.val = 2 ^ i.val)))⟩
  · exfalso; rw [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hrs; omega
  · rw [Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd] at hrs
    have hj_lt : j.val < m := j.isLt
    have hi := two_pow_pred2 (show i.val < m - 1 by omega)
    obtain ⟨hpi, _, _⟩ := two_pow_bounds (by omega) i.isLt
    obtain ⟨hpj, hj, hm2'⟩ := two_pow_bounds (by omega) j.isLt
    have h4 : (2 : ℤ) ^ m = 4 * (2 : ℤ) ^ (m - 2) := by
      have : (2 : ℤ) ^ (m - 1) = 2 * (2 : ℤ) ^ (m - 2) := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
        rw [hd, show 3 + d - 1 = 2 + d by omega, show 3 + d - 2 = 1 + d by omega]; ring
      linarith
    rw [klooExp_natAdd, klooExp_natAdd, dvd_iff_eq_zero_of_abs_lt (by linarith) (by linarith)]
      at hdvd; linarith

private lemma sum_pair_diag {M : Type*} [AddCommMonoid M] (m : ℕ)
    (Φ : Fin (m + m) → Fin (m + m) → M) : (∑ r : Fin (m + m), ∑ s : Fin (m + m),
      if ∃ i : Fin m, r = Fin.castAdd m i ∧ s = Fin.natAdd m i then Φ r s else 0) =
      ∑ i : Fin m, Φ (Fin.castAdd m i) (Fin.natAdd m i) := by
  classical
  rw [Fin.sum_univ_add, show (∑ i : Fin m, ∑ s : Fin (m + m),
      if ∃ k : Fin m, Fin.natAdd m i = Fin.castAdd m k ∧ s = Fin.natAdd m k then
        Φ (Fin.natAdd m i) s else 0) = 0 from Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero
      fun s _ ↦ ite_eq_right_iff.mpr fun ⟨k, hk, _⟩ ↦ by
        have hv := congrArg Fin.val hk; simp only [Fin.val_natAdd, Fin.val_castAdd] at hv; omega,
    add_zero]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [show ∀ s : Fin (m + m), (∃ k : Fin m, Fin.castAdd m i = Fin.castAdd m k ∧
      s = Fin.natAdd m k) ↔ s = Fin.natAdd m i from fun s ↦
    ⟨fun ⟨k, hk, hs⟩ ↦ hs.trans (congrArg (Fin.natAdd m) (Fin.castAdd_injective m m hk).symm),
      fun hs ↦ ⟨i, rfl, hs⟩⟩]; simp

private abbrev quadIdx (F : Type*) [Field F] [CharP F 2] :=
  Fin ((binaryDegree F + binaryDegree F) * (binaryDegree F + binaryDegree F))

private noncomputable def klooQuadRoot {F : Type*} [Field F] [CharP F 2] (a : F) (x : Fˣ)
    (α : quadIdx F) : F :=
  let m := binaryDegree F; let p := finProdFinEquiv.symm α
  if p.1 < p.2 then (klooTerm m a x p.1 * klooTerm m a x p.2) ^ 2 ^ (m - 1) else 0

private lemma klooQuadRoot_sq {F : Type*} [Field F] [Finite F] [CharP F 2] (a : F) (x : Fˣ)
    (α : quadIdx F) : klooQuadRoot a x α ^ 2 = let m := binaryDegree F
      let p := finProdFinEquiv.symm α
      if p.1 < p.2 then klooTerm m a x p.1 * klooTerm m a x p.2 else 0 := by
  dsimp only [klooQuadRoot]; split_ifs <;> [exact half_frob_sq _; simp]

private lemma sum_klooQuadRoot_eq {F : Type*} [Field F] [Finite F] [CharP F 2] (a : F) (x : Fˣ)
    {b : F} (hb : b ^ 2 = ∑ r : Fin (binaryDegree F + binaryDegree F),
      ∑ s : Fin (binaryDegree F + binaryDegree F),
        if r < s then klooTerm (binaryDegree F) a x r * klooTerm (binaryDegree F) a x s else 0) :
    (∑ α, klooQuadRoot a x α) = b := by
  apply sq_inj_char2; dsimp only; rw [sum_sq_char2, hb]; simp_rw [klooQuadRoot_sq]
  rw [← finProdFinEquiv.sum_comp]; simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]

private lemma sum_units_teich_quadRoot {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (hm : 3 ≤ binaryDegree F) (a : F) : ∑ x : Fˣ, ∑ α, τ (klooQuadRoot a x α) =
      ((2 ^ binaryDegree F - 1 : ℕ) : WittVector 2 F) *
        ∑ i : Fin (binaryDegree F), τ (a ^ 2 ^ i.val) := by
  let m := binaryDegree F; have hm_pos : 0 < m := by omega
  have hfcard : Fintype.card F - 1 = 2 ^ m - 1 := by rw [card_eq_two_pow_binaryDegree]
  have hsq_u_bij : Function.Bijective (fun y : Fˣ ↦ y ^ 2) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h ↦ Units.ext (sq_inj_char2
      (by simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h)), rfl⟩
  rw [Finset.sum_comm, ← finProdFinEquiv.sum_comp]; simp only [Fintype.sum_prod_type]
  have hpair : ∀ r s : Fin (m + m), (∑ x : Fˣ, τ (klooQuadRoot a x (finProdFinEquiv (r, s)))) =
      if ∃ i : Fin m, r = Fin.castAdd m i ∧ s = Fin.natAdd m i then
        ((2 ^ m - 1 : ℕ) : WittVector 2 F) * τ ((klooCoeff m a r * klooCoeff m a s) ^ 2 ^ (m - 1))
      else 0 := fun r s ↦ by
    by_cases hrs : r < s
    · have hg_eval : ∀ y : Fˣ, klooQuadRoot a (y ^ 2) (finProdFinEquiv (r, s)) =
          (klooCoeff m a r * klooCoeff m a s) ^ 2 ^ (m - 1) *
            (y : F) ^ (klooExp m r + klooExp m s) := fun y ↦ by
        dsimp only [klooQuadRoot, klooTerm]
        rw [Equiv.symm_apply_apply, ite_eq_left_iff.mpr fun h ↦ absurd hrs h]
        have hy : (((y ^ 2 : Fˣ) : F) ^ (klooExp m r + klooExp m s)) ^ 2 ^ (m - 1) =
            (y : F) ^ (klooExp m r + klooExp m s) := by
          rw [Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm (klooExp m r + _),
            zpow_mul, zpow_natCast, ← pow_mul, mul_comm 2, pow_mul, half_frob_sq]
        rw [show klooCoeff m a r * ((y ^ 2 : Fˣ) : F) ^ klooExp m r *
            (klooCoeff m a s * ((y ^ 2 : Fˣ) : F) ^ klooExp m s) = (klooCoeff m a r *
              klooCoeff m a s) * ((y ^ 2 : Fˣ) : F) ^ (klooExp m r + klooExp m s) by
          rw [zpow_add₀ (y ^ 2).ne_zero]; ring, mul_pow, hy]
      rw [← Fintype.sum_bijective (fun y : Fˣ ↦ y ^ 2) hsq_u_bij _ _ fun _ ↦ rfl]
      simp_rw [hg_eval, map_mul, ← Finset.mul_sum, sum_units_teich_zpow, card_sub_one_int, hfcard]
      rw [ite_congr (propext (pair_exp_dvd_iff (m := m) hm hrs)) (fun _ ↦ rfl) (fun _ ↦ rfl)]
      split_ifs <;> ring
    · have hno : ¬ ∃ i : Fin m, r = Fin.castAdd m i ∧ s = Fin.natAdd m i := fun ⟨i, hr, hs⟩ ↦
        hrs (by rw [hr, hs, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega)
      have hg0 : ∀ x : Fˣ, klooQuadRoot a x (finProdFinEquiv (r, s)) = 0 := fun x ↦ by
        dsimp only [klooQuadRoot]
        rw [Equiv.symm_apply_apply, ite_eq_right_iff.mpr fun h ↦ (hrs h).elim]
      rw [ite_eq_right_iff.mpr fun h ↦ (hno h).elim]; simp [hg0, WittVector.teichmuller_zero]
  dsimp only [m] at hpair ⊢; simp_rw [hpair]; rw [sum_pair_diag]
  simp_rw [klooCoeff_castAdd, klooCoeff_natAdd, one_mul, ← Finset.mul_sum]; congr 1
  have hcyc_bij : Function.Bijective (finCycSucc hm_pos) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij ↦ by
      have hv := congrArg Fin.val hij; dsimp only [finCycSucc] at hv
      by_cases hi : i.val + 1 < m <;> by_cases hj : j.val + 1 < m
      · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv; exact Fin.ext (by omega)
      · rw [Nat.mod_eq_of_lt hi, show j.val + 1 = m by omega, Nat.mod_self] at hv; omega
      · rw [show i.val + 1 = m by omega, Nat.mod_self, Nat.mod_eq_of_lt hj] at hv; omega
      · exact Fin.ext (by omega), rfl⟩
  rw [← Fintype.sum_bijective (finCycSucc hm_pos) hcyc_bij _ _ fun _ ↦ rfl]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
  rw [pow_two_pow_finCycSucc rfl hm_pos, ← pow_mul, mul_comm 2, pow_mul, half_frob_sq]

private lemma witt_eight_dvd_sub {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (hm : 3 ≤ binaryDegree F) {a : F} (ha : a ≠ 0) :
    (8 : WittVector 2 F) ∣ (binaryKloostermanSum F a : WittVector 2 F) -
      4 * τ (absTrace (binaryDegree F) a) := by
  let _ := Classical.decEq F; let m := binaryDegree F
  choose b E hb hE using fun x : Fˣ ↦
    WittVector.teichmuller_sum_decomp_mod_four (m + m) (klooTerm m a x)
  simp_rw [sum_klooTerm_eq_absTrace] at hE
  have hsum_T : ∑ x : Fˣ, τ (absTrace m ((x : F)⁻¹ + a * (x : F))) =
      -2 * (∑ x : Fˣ, τ (b x)) - 4 * ∑ x : Fˣ, E x := by
    simp_rw [hE, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sum_units_teich_klooTerm (by omega) ha rfl]; ring
  have hsum_b : ∑ x : Fˣ, b x = absTrace m a := by
    have hc := congrArg (WittVector.constantCoeff (p := 2) (R := F)) (sum_units_teich_quadRoot hm a)
    simp only [map_sum, map_mul, map_natCast, WittVector.constantCoeff_apply,
      WittVector.teichmuller_coeff_zero, fun x ↦ sum_klooQuadRoot_eq a x (hb x)] at hc
    rw [hc, natCast_two_pow_sub_one, one_mul, absTrace_def, ← Fin.sum_univ_eq_sum_range]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
  have hdvd_2m : (8 : WittVector 2 F) ∣ (2 : WittVector 2 F) ^ m :=
    ⟨(2 : WittVector 2 F) ^ d, by dsimp only [m]; rw [hd, pow_add]; norm_num⟩
  have hdvd_four :=
    WittVector.four_mul_sum_teichmuller_sub_four_mul_teichmuller_sum_dvd_eight Finset.univ b
  rw [hsum_b] at hdvd_four; rw [show (binaryKloostermanSum F a : WittVector 2 F) -
    4 * τ (absTrace m a) = (2 : WittVector 2 F) ^ m + ((∑ x ∈ (Finset.univ : Finset Fˣ),
      4 * τ (b x)) - 4 * τ (absTrace m a)) + 8 * ∑ x : Fˣ, E x by
    rw [witt_kloosterman_eq, hsum_T, ← Finset.mul_sum]; ring]
  exact dvd_add (dvd_add hdvd_2m hdvd_four) ⟨∑ x : Fˣ, E x, rfl⟩

/-- Over any finite field `F` of characteristic `2` with `[F : 𝔽₂] ≥ 3` and `a ≠ 0`,
`8 ∣ binaryKloostermanSum F a` holds iff `absTrace (binaryDegree F) a = 0`. -/
theorem eight_dvd_binaryKloostermanSum_iff {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (hm : 3 ≤ binaryDegree F) {a : F} (ha : a ≠ 0) :
    (8 : ℤ) ∣ binaryKloostermanSum F a ↔ absTrace (binaryDegree F) a = 0 := by
  have hw := witt_eight_dvd_sub hm ha
  rcases absTrace_binaryDegree_eq_zero_or_one a with h0 | h1
  · rw [h0, WittVector.teichmuller_zero, mul_zero, sub_zero] at hw
    have hiff := WittVector.two_pow_dvd_intCast_iff (F := F) 3 (binaryKloostermanSum F a)
    norm_num at hiff; exact ⟨fun _ ↦ h0, fun _ ↦ hiff.mp hw⟩
  · rw [h1, map_one, mul_one] at hw
    have hiff := WittVector.two_pow_dvd_intCast_iff (F := F) 3 (binaryKloostermanSum F a - 4)
    norm_num at hiff; obtain ⟨q2, hq2⟩ := hiff.mp (by simpa using hw)
    exact ⟨fun ⟨q1, hq1⟩ ↦ by omega, fun h0 ↦ (one_ne_zero (h1.symm.trans h0)).elim⟩

/-- Sharpness of `3 ≤ binaryDegree F` in `FiniteField.eight_dvd_binaryKloostermanSum_iff`: for
`[F : 𝔽₂] = 2`, `absTrace (binaryDegree F) 1 = 0` while `¬ (8 : ℤ) ∣ binaryKloostermanSum F 1`. -/
theorem not_eight_dvd_binaryKloostermanSum_one_of_binaryDegree_eq_two {F : Type*} [Field F]
    [Fintype F] [CharP F 2] (hm : binaryDegree F = 2) :
    absTrace (binaryDegree F) (1 : F) = 0 ∧ ¬ (8 : ℤ) ∣ binaryKloostermanSum F 1 :=
  ⟨by rw [hm, absTrace_one]; exact CharP.cast_eq_zero F 2,
    by rw [binaryKloostermanSum_one_of_binaryDegree_eq_two hm]; decide⟩

private lemma add_sum_teich_coeffs {F : Type*} [CommRing F] [CharP F 2] :
    ∀ (m : ℕ) (X : WittVector 2 F) (v : Fin m → F),
      (X + ∑ i : Fin m, τ (v i)).coeff 0 = X.coeff 0 + (∑ i : Fin m, τ (v i)).coeff 0 ∧
      (X + ∑ i : Fin m, τ (v i)).coeff 1 = X.coeff 1 + (∑ i : Fin m, τ (v i)).coeff 1 +
        X.coeff 0 * (∑ i : Fin m, τ (v i)).coeff 0
  | 0, _, _ => by simp
  | m + 1, X, v => by
    let Y := ∑ i : Fin m, τ (v i.castSucc); let a := v (Fin.last m)
    obtain ⟨ih0, ih1⟩ := add_sum_teich_coeffs m X (fun i ↦ v i.castSucc)
    rw [Fin.sum_univ_castSucc, ← add_assoc]
    have hX0 := WittVector.add_teichmuller_coeff_zero (X + Y) a
    have hX1 := WittVector.add_teichmuller_coeff_one (X + Y) a
    have hY0 := WittVector.add_teichmuller_coeff_zero Y a
    have hY1 := WittVector.add_teichmuller_coeff_one Y a
    exact ⟨by linear_combination hX0 + ih0 - hY0,
      by linear_combination hX1 + ih1 + a * ih0 - hY1 - X.coeff 0 * hY0⟩

private lemma sum_lt_succ {M : Type*} [AddCommMonoid M] (n : ℕ)
    (Φ : Fin (n + 1) → Fin (n + 1) → M) :
    (∑ r : Fin (n + 1), ∑ s : Fin (n + 1), if r < s then Φ r s else 0) =
      (∑ i : Fin n, ∑ j : Fin n, if i < j then Φ i.castSucc j.castSucc else 0) +
        ∑ i : Fin n, Φ i.castSucc (Fin.last n) := by
  rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero fun s _ ↦
    ite_eq_right_iff.mpr fun hx ↦ (not_lt.mpr (Fin.le_last s) hx).elim, add_zero]
  simp_rw [show ∀ i : Fin n, (∑ s : Fin (n + 1), if i.castSucc < s then Φ i.castSucc s else 0) =
      (∑ j : Fin n, if i < j then Φ i.castSucc j.castSucc else 0) + Φ i.castSucc (Fin.last n) from
    fun i ↦ by rw [Fin.sum_univ_castSucc]; simp [Fin.castSucc_lt_last], Finset.sum_add_distrib]

private noncomputable def pairWitt {F : Type*} [CommRing F] (n : ℕ) (h : Fin n → F) :
    WittVector 2 F := ∑ r : Fin n, ∑ s : Fin n, if r < s then τ (h r * h s) else 0

private lemma pairWitt_coeffs {F : Type*} [CommRing F] [CharP F 2] : ∀ (n : ℕ) (h : Fin n → F),
    (pairWitt n h).coeff 0 = (∑ r : Fin n, ∑ s : Fin n, if r < s then h r * h s else 0) ∧
    (pairWitt n h).coeff 1 + (∑ r : Fin n, τ (h r)).coeff 2 =
      (∑ p : Fin n, h p) ^ 2 * ∑ r : Fin n, ∑ s : Fin n, if r < s then h r * h s else 0
  | 0, _ => by simp [pairWitt]
  | n + 1, h => by
    let h' : Fin n → F := fun i ↦ h i.castSucc; let z : F := h (Fin.last n)
    let e1 : F := ∑ i : Fin n, h' i
    let e2 : F := ∑ i : Fin n, ∑ j : Fin n, if i < j then h' i * h' j else 0
    obtain ⟨ih0, ih1⟩ := pairWitt_coeffs n h'
    have hp_step : pairWitt (n + 1) h = pairWitt n h' + ∑ i : Fin n, τ (h' i * z) :=
      sum_lt_succ n fun r s ↦ τ (h r * h s)
    have he2_step : (∑ r : Fin (n + 1), ∑ s : Fin (n + 1), if r < s then h r * h s else 0) =
        e2 + e1 * z := by
      rw [sum_lt_succ n fun r s ↦ h r * h s]; dsimp only [e2, e1, h', z]; rw [Finset.sum_mul]
    obtain ⟨hu0, hu1⟩ := add_sum_teich_coeffs n (pairWitt n h') (fun i ↦ h' i * z)
    obtain ⟨hy0, hy1, _⟩ := WittVector.sum_teichmuller_coeffs n (fun i ↦ h' i * z)
    obtain ⟨hw0, hw1, _⟩ := WittVector.sum_teichmuller_coeffs n h'
    have hy0_eq : (∑ i : Fin n, h' i * z) = e1 * z := (Finset.sum_mul _ _ z).symm
    have hy1_eq : (∑ i : Fin n, ∑ j : Fin n, if i < j then h' i * z * (h' j * z) else 0) =
        e2 * z ^ 2 := by
      simp_rw [e2, Finset.sum_mul, ite_mul, zero_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    rw [← hp_step, ih0, hy0, hy0_eq] at hu0; rw [← hp_step, ih0, hy0, hy0_eq, hy1, hy1_eq] at hu1
    have hw2 := WittVector.add_teichmuller_coeff_two (∑ i : Fin n, τ (h' i)) z
    rw [← Fin.sum_univ_castSucc (f := fun r ↦ τ (h r)), hw0, hw1] at hw2
    refine ⟨by rw [he2_step]; exact hu0, ?_⟩
    rw [Fin.sum_univ_castSucc h, he2_step]; dsimp only [e1, e2, z] at ih1 hu1 hw2 ⊢
    linear_combination hu1 + hw2 + ih1 - e1 ^ 2 * z ^ 2 * CharP.cast_eq_zero F 2

private lemma sym2_finProd_add_c4_eq {F : Type*} [CommRing F] [CharP F 2] (n : ℕ) (h : Fin n → F) :
    let u : Fin (n * n) → F := fun α ↦
      let p := finProdFinEquiv.symm α; if p.1 < p.2 then h p.1 * h p.2 else 0
    (∑ α : Fin (n * n), ∑ β : Fin (n * n), if α < β then u α * u β else 0) +
      ((∑ r : Fin n, ∑ s : Fin n, if r < s then h r ^ 3 * h s + h r * h s ^ 3 else 0) +
        ∑ q : Fin n, ∑ r : Fin n, ∑ s : Fin n, ∑ t : Fin n,
          if q < r ∧ r < s ∧ s < t then h q * h r * h s * h t else 0) =
      (∑ p : Fin n, h p) ^ 2 * ∑ r : Fin n, ∑ s : Fin n, if r < s then h r * h s else 0 := by
  intro u; have hu_witt : (∑ α : Fin (n * n), τ (u α)) = pairWitt n h := by
    rw [← finProdFinEquiv.sum_comp]; simp only [u, Equiv.symm_apply_apply, Fintype.sum_prod_type,
      pairWitt]; refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs <;> simp [WittVector.teichmuller_zero]
  have hc1 := (WittVector.sum_teichmuller_coeffs (n * n) u).2.1
  have hc2 := (WittVector.sum_teichmuller_coeffs n h).2.2
  rw [hu_witt] at hc1; rw [← hc1, ← hc2]; exact (pairWitt_coeffs n h).2

private def signedPowEq (m a b c : ℕ) (s₁ s₂ s₃ : ℤ) : Prop :=
  a = b ∧ s₁ = s₂ ∧ s₃ = -s₁ ∧ c = (a + 1) % m

private def signedPowGoal (m i j k : ℕ) (ε₁ ε₂ ε₃ : ℤ) : Prop :=
  signedPowEq m i j k ε₁ ε₂ ε₃ ∨ signedPowEq m i k j ε₁ ε₃ ε₂ ∨ signedPowEq m j k i ε₂ ε₃ ε₁

private lemma signed_pow3_sorted {m i j k : ℕ} (hm : 4 ≤ m) (hij : i ≤ j) (hjk : j ≤ k)
    (hk : k < m) {ε₁ ε₂ ε₃ : ℤ} (h₁ : ε₁ = 1 ∨ ε₁ = -1) (h₂ : ε₂ = 1 ∨ ε₂ = -1)
    (h₃ : ε₃ = 1 ∨ ε₃ = -1) (hnn : 0 ≤ ε₁ * (2 : ℤ) ^ i + ε₂ * (2 : ℤ) ^ j + ε₃ * (2 : ℤ) ^ k)
    (hdvd : ((2 : ℤ) ^ m - 1) ∣ (ε₁ * (2 : ℤ) ^ i + ε₂ * (2 : ℤ) ^ j + ε₃ * (2 : ℤ) ^ k)) :
    signedPowEq m i j k ε₁ ε₂ ε₃ ∨ signedPowEq m j k i ε₂ ε₃ ε₁ := by
  obtain ⟨q, hq⟩ := hdvd
  obtain ⟨_, h1, hm2⟩ := two_pow_bounds (by omega : 2 ≤ m) (show i < m by omega)
  obtain ⟨_, h2, _⟩ := two_pow_bounds (by omega : 2 ≤ m) (show j < m by omega)
  obtain ⟨_, h3, _⟩ := two_pow_bounds (by omega : 2 ≤ m) hk; have hpow_m := hm2.symm
  have hm1_ge : (8 : ℤ) ≤ (2 : ℤ) ^ (m - 1) :=
    by exact_mod_cast Nat.pow_le_pow_right (n := 2) (by omega) (show 3 ≤ m - 1 by omega)
  have hs_le : ∀ {s : ℤ}, (s = 1 ∨ s = -1) → ∀ u, s * (2 : ℤ) ^ u ≤ (2 : ℤ) ^ u := fun hs u ↦ by
    rcases hs with rfl | rfl <;> linarith [show (0 : ℤ) ≤ (2 : ℤ) ^ u by positivity]
  have hs1 := hs_le h₁ i; have hs2 := hs_le h₂ j; have hs3 := hs_le h₃ k
  rcases (show q = 0 ∨ q = 1 by have : 0 ≤ q ∧ q < 2 := ⟨by nlinarith, by nlinarith⟩; omega) with
    rfl | rfl
  · rw [mul_zero] at hq; obtain ⟨d1, rfl⟩ := Nat.exists_eq_add_of_le hij
    obtain ⟨d2, hd2⟩ := Nat.exists_eq_add_of_le (hij.trans hjk)
    rw [hd2] at hq hjk hk ⊢; rw [pow_add, pow_add] at hq
    have hinner := (mul_eq_zero.mp (show (2 : ℤ) ^ i *
      (ε₁ + ε₂ * (2 : ℤ) ^ d1 + ε₃ * (2 : ℤ) ^ d2) = 0 by linear_combination hq)).resolve_left
      (by positivity)
    obtain rfl : d1 = 0 := by
      by_contra hd1; obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd1
      obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d2 ≠ 0)
      rw [pow_succ, pow_succ] at hinner
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> rcases h₃ with rfl | rfl <;> omega
    rw [pow_zero, mul_one] at hinner; have hd2_pos : (0 : ℤ) < (2 : ℤ) ^ d2 := by positivity
    obtain rfl : ε₁ = ε₂ := by rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
      rcases h₃ with rfl | rfl <;> first | rfl | omega
    have hε3 : ε₃ = -ε₁ ∧ (2 : ℤ) ^ d2 = 2 := by
      rcases h₁ with rfl | rfl <;> rcases h₃ with rfl | rfl <;> exact ⟨by omega, by linarith⟩
    obtain rfl : d2 = 1 :=
      Nat.pow_right_injective (by omega) (by exact_mod_cast hε3.2 : (2 : ℕ) ^ d2 = 2 ^ 1)
    exact Or.inl ⟨by omega, rfl, hε3.1, (Nat.mod_eq_of_lt hk).symm⟩
  · rw [mul_one] at hq; obtain rfl : i = 0 := by
      rcases i with _ | i'; · rfl
      exfalso; obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j by omega)
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k by omega)
      rw [pow_succ', pow_add, pow_one, pow_add, pow_one, hpow_m] at hq
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> rcases h₃ with rfl | rfl <;> omega
    rw [pow_zero, mul_one] at hq; have h1_ub : ε₁ ≤ 1 := by rcases h₁ with rfl | rfl <;> omega
    have hjk_max : j = m - 1 ∧ k = m - 1 := by
      by_contra hne; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
      have hj2 : (2 : ℤ) ^ j ≤ (2 : ℤ) ^ (m - 2) :=
        by exact_mod_cast Nat.pow_le_pow_right (n := 2) (by omega) (show j ≤ m - 2 by omega)
      have hrel : (2 : ℤ) ^ (m - 1) = 2 * (2 : ℤ) ^ (m - 2) := by
        rw [hd, show 4 + d - 1 = 3 + d by omega, show 4 + d - 2 = 2 + d by omega]; ring
      have hm2_ge : (4 : ℤ) ≤ (2 : ℤ) ^ (m - 2) :=
        by exact_mod_cast Nat.pow_le_pow_right (n := 2) (by omega) (show 2 ≤ m - 2 by omega)
      linarith
    rw [hjk_max.1, hjk_max.2, hpow_m] at hq
    have hsigns : ε₂ = 1 ∧ ε₃ = 1 ∧ ε₁ = -1 := by
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> rcases h₃ with rfl | rfl <;> omega
    exact Or.inr ⟨hjk_max.1.trans hjk_max.2.symm, hsigns.1.trans hsigns.2.1.symm, by omega,
      by rw [hjk_max.1, show m - 1 + 1 = m by omega, Nat.mod_self]⟩

private lemma signed_pow3_dvd {m i j k : ℕ} (hm : 4 ≤ m) (hi : i < m) (hj : j < m) (hk : k < m)
    {ε₁ ε₂ ε₃ : ℤ} (h₁ : ε₁ = 1 ∨ ε₁ = -1) (h₂ : ε₂ = 1 ∨ ε₂ = -1) (h₃ : ε₃ = 1 ∨ ε₃ = -1)
    (hdvd : ((2 : ℤ) ^ m - 1) ∣ (ε₁ * (2 : ℤ) ^ i + ε₂ * (2 : ℤ) ^ j + ε₃ * (2 : ℤ) ^ k)) :
    signedPowGoal m i j k ε₁ ε₂ ε₃ := by
  have hsym : ∀ {a b c s₁ s₂ s₃}, signedPowEq m a b c s₁ s₂ s₃ → signedPowEq m b a c s₂ s₁ s₃ :=
    fun ⟨e1, e2, _, e4⟩ ↦ ⟨e1.symm, e2.symm, by omega, e1 ▸ e4⟩
  have h12 : ∀ {a b c s₁ s₂ s₃}, signedPowGoal m b a c s₂ s₁ s₃ → signedPowGoal m a b c s₁ s₂ s₃ :=
    fun h ↦ h.elim (fun x ↦ Or.inl (hsym x)) (fun x ↦ x.elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl))
  have h23 : ∀ {a b c s₁ s₂ s₃}, signedPowGoal m a c b s₁ s₃ s₂ → signedPowGoal m a b c s₁ s₂ s₃ :=
    fun h ↦ h.elim (Or.inr ∘ Or.inl) (fun x ↦ x.elim Or.inl (fun y ↦ Or.inr (Or.inr (hsym y))))
  have hsrt : ∀ {a b c : ℕ} {s₁ s₂ s₃ : ℤ}, a ≤ b → b ≤ c → c < m → (s₁ = 1 ∨ s₁ = -1) →
      (s₂ = 1 ∨ s₂ = -1) → (s₃ = 1 ∨ s₃ = -1) →
      ((2 : ℤ) ^ m - 1) ∣ (s₁ * (2 : ℤ) ^ a + s₂ * (2 : ℤ) ^ b + s₃ * (2 : ℤ) ^ c) →
      signedPowGoal m a b c s₁ s₂ s₃ := fun {a b c s₁ s₂ s₃} hab hbc hcm hs1 hs2 hs3 hd ↦ by
    by_cases hnn : 0 ≤ s₁ * (2 : ℤ) ^ a + s₂ * (2 : ℤ) ^ b + s₃ * (2 : ℤ) ^ c
    · exact (signed_pow3_sorted hm hab hbc hcm hs1 hs2 hs3 hnn hd).imp id Or.inr
    · have hnd : ((2 : ℤ) ^ m - 1) ∣
          ((-s₁) * (2 : ℤ) ^ a + (-s₂) * (2 : ℤ) ^ b + (-s₃) * (2 : ℤ) ^ c) := by
        convert hd.neg_right using 1; ring
      rcases signed_pow3_sorted hm hab hbc hcm (by rcases hs1 with rfl | rfl <;> omega)
          (by rcases hs2 with rfl | rfl <;> omega) (by rcases hs3 with rfl | rfl <;> omega)
          (by rw [neg_mul, neg_mul, neg_mul]; omega) hnd with ⟨e1, _, _, e4⟩ | ⟨e1, _, _, e4⟩
      · exact Or.inl ⟨e1, by omega, by omega, e4⟩
      · exact Or.inr (Or.inr ⟨e1, by omega, by omega, e4⟩)
  have hmax : ∀ {a b c : ℕ} {s₁ s₂ s₃ : ℤ}, a ≤ c → b ≤ c → c < m → (s₁ = 1 ∨ s₁ = -1) →
      (s₂ = 1 ∨ s₂ = -1) → (s₃ = 1 ∨ s₃ = -1) →
      ((2 : ℤ) ^ m - 1) ∣ (s₁ * (2 : ℤ) ^ a + s₂ * (2 : ℤ) ^ b + s₃ * (2 : ℤ) ^ c) →
      signedPowGoal m a b c s₁ s₂ s₃ := fun hac hbc hcm hs1 hs2 hs3 hd ↦
    (le_total _ _).elim (fun hab ↦ hsrt hab hbc hcm hs1 hs2 hs3 hd)
      (fun hba ↦ h12 (hsrt hba hac hcm hs2 hs1 hs3 (by convert hd using 1; ring)))
  rcases le_total i k with hik | hki <;> rcases le_total j k with hjk | hkj
  · exact hmax hik hjk hk h₁ h₂ h₃ hdvd
  · exact h23 (hmax (hik.trans hkj) hkj hj h₁ h₃ h₂ (by convert hdvd using 1; ring))
  · exact h12 (h23 (hmax (hjk.trans hki) hki hi h₂ h₃ h₁ (by convert hdvd using 1; ring)))
  · rcases le_total i j with hij | hji
    · exact h23 (hmax hij hkj hj h₁ h₃ h₂ (by convert hdvd using 1; ring))
    · exact h12 (h23 (hmax hji hki hi h₂ h₃ h₁ (by convert hdvd using 1; ring)))

private def isTripleDiag {m : ℕ} (hm : 0 < m) (p r s : Fin (m + m)) : Prop :=
  (∃ i : Fin m, p = Fin.castAdd m i ∧ r = Fin.castAdd m i ∧ s = Fin.natAdd m (finCycSucc hm i)) ∨
  (∃ i : Fin m, p = Fin.natAdd m i ∧ r = Fin.castAdd m (finCycSucc hm i) ∧ s = Fin.natAdd m i)

private lemma triple_exp_dvd_iff {m : ℕ} (hm : 4 ≤ m) {p r s : Fin (m + m)} (hrs : r < s) :
    ((2 : ℤ) ^ m - 1) ∣ (klooExp m p + klooExp m r + klooExp m s) ↔
      isTripleDiag (Nat.zero_lt_of_lt hm) p r s := by
  have hm_pos : 0 < m := Nat.zero_lt_of_lt hm
  have hcyc_dvd : ∀ i : Fin m,
      ((2 : ℤ) ^ m - 1) ∣ ((2 : ℤ) ^ (finCycSucc hm_pos i).val - 2 * (2 : ℤ) ^ i.val) := fun i ↦ by
    by_cases hlt : i.val + 1 < m
    · rw [(show (finCycSucc hm_pos i).val = i.val + 1 from Nat.mod_eq_of_lt hlt), pow_succ']; simp
    · have hi_eq : i.val = m - 1 := by omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m by omega)
      rw [show (finCycSucc hm_pos i).val = 0 by
          dsimp only [finCycSucc]; rw [hi_eq, show m - 1 + 1 = m by omega, Nat.mod_self],
        hi_eq, pow_zero, hd, show 1 + d - 1 = d by omega, pow_add, pow_one]; exact ⟨-1, by ring⟩
  refine ⟨fun hdvd ↦ ?_, ?_⟩
  · let idx : Fin (m + m) → Fin m := Fin.addCases id id
    let sgn : Fin (m + m) → ℤ := Fin.addCases (fun _ ↦ -1) (fun _ ↦ 1)
    have hexp : ∀ u : Fin (m + m), klooExp m u = sgn u * (2 : ℤ) ^ (idx u).val := fun u ↦ by
      obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := fin_add_eq m u <;>
        simp only [idx, sgn, klooExp, Fin.addCases_left, Fin.addCases_right, id_eq, one_mul,
          neg_one_mul]
    have hsgn : ∀ u : Fin (m + m), sgn u = 1 ∨ sgn u = -1 := fun u ↦ by
      obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := fin_add_eq m u <;>
        simp only [sgn, Fin.addCases_left, Fin.addCases_right, true_or, or_true]
    have hinj : ∀ u v : Fin (m + m), idx u = idx v → sgn u = sgn v → u = v := fun u v h1 h2 ↦ by
      obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := fin_add_eq m u <;> obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := fin_add_eq m v
      · simp only [idx, Fin.addCases_left] at h1; exact congrArg _ h1
      · simp only [sgn, Fin.addCases_left, Fin.addCases_right] at h2; omega
      · simp only [sgn, Fin.addCases_right, Fin.addCases_left] at h2; omega
      · simp only [idx, Fin.addCases_right] at h1; exact congrArg _ h1
    rw [hexp p, hexp r, hexp s] at hdvd
    rcases signed_pow3_dvd hm (idx p).isLt (idx r).isLt (idx s).isLt
        (hsgn p) (hsgn r) (hsgn s) hdvd with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, _, _⟩
    · obtain rfl : p = r := hinj p r (Fin.ext h1) h2
      obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := fin_add_eq m p <;> obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := fin_add_eq m s
      · simp only [sgn, Fin.addCases_left] at h3; omega
      · simp only [idx, Fin.addCases_left, Fin.addCases_right] at h4
        exact Or.inl ⟨i, rfl, rfl, congrArg (Fin.natAdd m) (Fin.ext h4)⟩
      · exfalso; rw [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hrs; omega
      · simp only [sgn, Fin.addCases_right] at h3; omega
    · obtain rfl : p = s := hinj p s (Fin.ext h1) h2
      obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := fin_add_eq m p <;> obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := fin_add_eq m r
      · simp only [sgn, Fin.addCases_left] at h3; omega
      · exfalso; rw [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hrs; omega
      · simp only [idx, Fin.addCases_right, Fin.addCases_left] at h4
        exact Or.inr ⟨i, rfl, congrArg (Fin.castAdd m) (Fin.ext h4), rfl⟩
      · simp only [sgn, Fin.addCases_right] at h3; omega
    · exact (hrs.ne (hinj r s (Fin.ext h1) h2)).elim
  · rintro (⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩) <;> rw [klooExp_castAdd, klooExp_natAdd]
    · convert hcyc_dvd i using 1; ring
    · convert (hcyc_dvd i).neg_right using 1; ring

private lemma sum_units_triple_eq_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (hm : 4 ≤ binaryDegree F) (a : F) :
    (∑ x : Fˣ, (∑ p : Fin (binaryDegree F + binaryDegree F), klooTerm (binaryDegree F) a x p) *
      ∑ r : Fin (binaryDegree F + binaryDegree F), ∑ s : Fin (binaryDegree F + binaryDegree F),
        if r < s then klooTerm (binaryDegree F) a x r * klooTerm (binaryDegree F) a x s else 0) =
      0 := by
  classical
  let m := binaryDegree F; have hm_pos : 0 < m := Nat.zero_lt_of_lt hm
  have hc_m : (Fintype.card F - 1 : ℤ) = (2 : ℤ) ^ m - 1 := card_sub_one_int
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_ite, mul_zero]; rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Fˣ))]
  have hinner : ∀ p r s : Fin (m + m),
      (∑ x : Fˣ, if r < s then klooTerm m a x p * (klooTerm m a x r * klooTerm m a x s) else 0) =
        if isTripleDiag hm_pos p r s then klooCoeff m a p * klooCoeff m a r * klooCoeff m a s
        else 0 := fun p r s ↦ by
    by_cases hrs : r < s
    · simp only [hrs, ↓reduceIte]
      simp_rw [show ∀ x : Fˣ, klooTerm m a x p * (klooTerm m a x r * klooTerm m a x s) =
          (klooCoeff m a p * klooCoeff m a r * klooCoeff m a s) *
            (x : F) ^ (klooExp m p + klooExp m r + klooExp m s) from fun x ↦ by
        dsimp only [klooTerm]; rw [zpow_add₀ x.ne_zero, zpow_add₀ x.ne_zero]; ring,
        ← Finset.mul_sum, sum_units_zpow_field, hc_m]
      rw [ite_congr (propext (triple_exp_dvd_iff (m := m) hm hrs)) (fun _ ↦ rfl) (fun _ ↦ rfl)]
      split_ifs <;> ring
    · have hno : ¬ isTripleDiag hm_pos p r s := by
        rintro (⟨i, _, rfl, rfl⟩ | ⟨i, _, rfl, rfl⟩) <;>
          exact hrs (by rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega)
      rw [ite_eq_right_iff.mpr fun h ↦ (hno h).elim]
      exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ (hrs h).elim
  dsimp only [m] at hinner ⊢; simp_rw [hinner]; rw [Fin.sum_univ_add]
  have hleft : ∀ i : Fin m, (∑ r : Fin (m + m), ∑ s : Fin (m + m),
      if isTripleDiag hm_pos (Fin.castAdd m i) r s then
        klooCoeff m a (Fin.castAdd m i) * klooCoeff m a r * klooCoeff m a s else 0) =
      a ^ 2 ^ (finCycSucc hm_pos i).val := fun i ↦ by
    simp_rw [show ∀ r s : Fin (m + m), isTripleDiag hm_pos (Fin.castAdd m i) r s ↔
        (r = Fin.castAdd m i ∧ s = Fin.natAdd m (finCycSucc hm_pos i)) from fun r s ↦
      ⟨by rintro (⟨k, hk, rfl, rfl⟩ | ⟨k, hk, _, _⟩)
          · exact ⟨congrArg _ (Fin.castAdd_injective m m hk).symm,
              congrArg (Fin.natAdd m ∘ finCycSucc hm_pos) (Fin.castAdd_injective m m hk).symm⟩
          · have hv := congrArg Fin.val hk; simp at hv; omega,
        fun ⟨hr, hs⟩ ↦ Or.inl ⟨i, rfl, hr, hs⟩⟩, ite_and]
    simp [-Fin.natAdd_eq_addNat, klooCoeff_castAdd, klooCoeff_natAdd]
  have hright : ∀ i : Fin m, (∑ r : Fin (m + m), ∑ s : Fin (m + m),
      if isTripleDiag hm_pos (Fin.natAdd m i) r s then
        klooCoeff m a (Fin.natAdd m i) * klooCoeff m a r * klooCoeff m a s else 0) =
      a ^ 2 ^ (finCycSucc hm_pos i).val := fun i ↦ by
    simp_rw [show ∀ r s : Fin (m + m), isTripleDiag hm_pos (Fin.natAdd m i) r s ↔
        (r = Fin.castAdd m (finCycSucc hm_pos i) ∧ s = Fin.natAdd m i) from fun r s ↦
      ⟨by rintro (⟨k, hk, _, _⟩ | ⟨k, hk, rfl, rfl⟩)
          · have hv := congrArg Fin.val hk; simp at hv; omega
          · exact ⟨congrArg (Fin.castAdd m ∘ finCycSucc hm_pos) (Fin.natAdd_injective m m hk).symm,
              congrArg _ (Fin.natAdd_injective m m hk).symm⟩,
        fun ⟨hr, hs⟩ ↦ Or.inr ⟨i, rfl, hr, hs⟩⟩, ite_and]
    simp [-Fin.natAdd_eq_addNat, klooCoeff_castAdd, klooCoeff_natAdd,
      pow_two_pow_finCycSucc rfl hm_pos, sq]
  rw [Finset.sum_congr rfl fun i _ ↦ hleft i, Finset.sum_congr rfl fun i _ ↦ hright i]
  exact CharTwo.add_self_eq_zero _

private lemma witt_sixteen_dvd_add {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (hm : 4 ≤ binaryDegree F) {a : F} (ha : a ≠ 0) :
    (16 : WittVector 2 F) ∣ (binaryKloostermanSum F a : WittVector 2 F) +
      4 * τ (absTrace (binaryDegree F) a) + 8 * τ (subtrace (binaryDegree F) a) := by
  let _ := Classical.decEq F; let m := binaryDegree F; let N := (m + m) * (m + m)
  choose b c E hb hc hE using fun x : Fˣ ↦
    WittVector.teichmuller_sum_decomp_mod_eight (m + m) (klooTerm m a x)
  simp_rw [sum_klooTerm_eq_absTrace] at hE
  have hgb : ∀ x : Fˣ, (∑ α : Fin N, klooQuadRoot a x α) = b x := fun x ↦
    sum_klooQuadRoot_eq a x (hb x)
  choose d Eb hd hEb using fun x : Fˣ ↦
    WittVector.teichmuller_sum_decomp_mod_four N (klooQuadRoot a x)
  simp_rw [hgb] at hEb
  have hsum_dc_eq : ∑ x : Fˣ, c x = ∑ x : Fˣ, d x := by
    apply pow4_inj_char2; dsimp only; rw [sum_pow4_char2, sum_pow4_char2]
    suffices hadd0 : ∑ x : Fˣ, (d x ^ 4 + c x ^ 4) = 0 by
      rw [Finset.sum_add_distrib] at hadd0
      linear_combination hadd0 - CharTwo.add_self_eq_zero (∑ x : Fˣ, d x ^ 4)
    have hd4_c4 : ∀ x : Fˣ, d x ^ 4 + c x ^ 4 = (∑ p : Fin (m + m), klooTerm m a x p) *
        ∑ r : Fin (m + m), ∑ s : Fin (m + m),
          if r < s then klooTerm m a x r * klooTerm m a x s else 0 := fun x ↦ by
      rw [show d x ^ 4 = ∑ α : quadIdx F, ∑ β : quadIdx F,
          if α < β then klooQuadRoot a x α ^ 2 * klooQuadRoot a x β ^ 2 else 0 by
        rw [show d x ^ 4 = (d x ^ 2) ^ 2 by ring, hd x, sum_sq_char2]
        refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [sum_sq_char2]
        exact Finset.sum_congr rfl fun β _ ↦ by split_ifs <;> ring]
      simp_rw [klooQuadRoot_sq a x]; dsimp only [m]
      rw [hc x, sym2_finProd_add_c4_eq (m + m) (klooTerm m a x), sum_klooTerm_eq_absTrace,
        absTrace_binaryDegree_sq_eq_self]
    simp_rw [hd4_c4]; exact sum_units_triple_eq_zero hm a
  obtain ⟨sa, Ea, hsa, hEa⟩ :=
    WittVector.teichmuller_sum_decomp_mod_four m (fun i : Fin m ↦ a ^ 2 ^ i.val)
  have hsa_eq : sa = subtrace m a := by
    apply sq_inj_char2; dsimp only; rw [hsa, subtrace_binaryDegree_sq_eq_self, subtrace_def,
      Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [← pow_add]; rw [show (∑ i : Fin m, if i < j then a ^ (2 ^ i.val + 2 ^ j.val) else 0) =
        ∑ t ∈ Finset.range m, if t < j.val then a ^ (2 ^ t + 2 ^ j.val) else 0 from
      Fin.sum_univ_eq_sum_range (fun t ↦ if t < j.val then a ^ (2 ^ t + 2 ^ j.val) else 0) m,
      ← Finset.sum_filter]; congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans j.isLt, h⟩⟩
  rw [show (∑ i : Fin m, a ^ 2 ^ i.val) = absTrace m a by
    rw [absTrace_def, ← Fin.sum_univ_eq_sum_range], hsa_eq] at hEa
  have hcast_2m1 : ((2 ^ m - 1 : ℕ) : WittVector 2 F) = (2 : WittVector 2 F) ^ m - 1 := by
    have hnat := congrArg (Nat.cast (R := WittVector 2 F))
      (Nat.sub_add_cancel (Nat.one_le_two_pow (n := m)))
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at hnat
    linear_combination hnat
  have hsum_T : ∑ x : Fˣ, τ (absTrace m ((x : F)⁻¹ + a * (x : F))) =
      -2 * (∑ x : Fˣ, τ (b x)) - 4 * (∑ x : Fˣ, τ (c x)) - 8 * ∑ x : Fˣ, E x := by
    simp_rw [hE, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sum_units_teich_klooTerm (by omega) ha rfl]; ring
  have hsum_b_witt : ∑ x : Fˣ, τ (b x) = ((2 : WittVector 2 F) ^ m - 1) *
      (τ (absTrace m a) + 2 * τ (subtrace m a) + 4 * Ea) -
        2 * (∑ x : Fˣ, τ (d x)) - 4 * ∑ x : Fˣ, Eb x := by
    simp_rw [hEb, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sum_units_teich_quadRoot (by omega) a, hcast_2m1, show (∑ i : Fin m, τ (a ^ 2 ^ i.val)) =
      τ (absTrace m a) + 2 * τ (subtrace m a) + 4 * Ea by linear_combination -hEa]
  obtain ⟨Qc, hQc⟩ :=
    WittVector.four_mul_sum_teichmuller_sub_four_mul_teichmuller_sum_dvd_eight Finset.univ c
  obtain ⟨Qd, hQd⟩ :=
    WittVector.four_mul_sum_teichmuller_sub_four_mul_teichmuller_sum_dvd_eight Finset.univ d
  obtain ⟨k0, hk0⟩ := Nat.exists_eq_add_of_le hm
  have h2m_eq : (2 : WittVector 2 F) ^ m = 16 * (2 : WittVector 2 F) ^ k0 := by
    dsimp only [m]; rw [hk0, pow_add]; norm_num
  refine ⟨(2 : WittVector 2 F) ^ k0 + 4 * (2 : WittVector 2 F) ^ k0 *
      (τ (absTrace m a) + 2 * τ (subtrace m a) + 4 * Ea) -
      Ea - ∑ x : Fˣ, Eb x + ∑ x : Fˣ, E x + (Qc - Qd), ?_⟩
  rw [witt_kloosterman_eq, hsum_T, hsum_b_witt]; simp only [← Finset.mul_sum] at hQc hQd
  rw [hsum_dc_eq] at hQc; linear_combination h2m_eq +
    4 * (τ (absTrace m a) + 2 * τ (subtrace m a) + 4 * Ea) * h2m_eq + 2 * hQc - 2 * hQd

/-- Over any finite field `F` of characteristic `2` with `[F : 𝔽₂] ≥ 4` and `a ≠ 0`, `16` divides
`binaryKloostermanSum F a` iff `absTrace (binaryDegree F) a = 0` and
`subtrace (binaryDegree F) a = 0`. -/
theorem sixteen_dvd_binaryKloostermanSum_iff {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (hm : 4 ≤ binaryDegree F) {a : F} (ha : a ≠ 0) : (16 : ℤ) ∣ binaryKloostermanSum F a ↔
      absTrace (binaryDegree F) a = 0 ∧ subtrace (binaryDegree F) a = 0 := by
  let _ := Classical.decEq F; have hw := witt_sixteen_dvd_add hm ha
  let t : ℤ := if absTrace (binaryDegree F) a = 0 then 0 else 1
  let s : ℤ := if subtrace (binaryDegree F) a = 0 then 0 else 1
  have ht : τ (absTrace (binaryDegree F) a) = (t : WittVector 2 F) := by
    rcases absTrace_binaryDegree_eq_zero_or_one a with h | h <;>
      simp [t, h, WittVector.teichmuller_zero]
  have hs : τ (subtrace (binaryDegree F) a) = (s : WittVector 2 F) := by
    rcases subtrace_binaryDegree_eq_zero_or_one a with h | h <;>
      simp [s, h, WittVector.teichmuller_zero]
  rw [ht, hs] at hw; have hdvd := WittVector.two_pow_dvd_intCast_iff (F := F) 4
    (binaryKloostermanSum F a + 4 * t + 8 * s)
  norm_num at hdvd; obtain ⟨q, hq⟩ := hdvd.mp hw
  dsimp only [t, s] at hq; split_ifs at hq with h1 h2 h2
  · exact ⟨fun _ ↦ ⟨h1, h2⟩, fun _ ↦ ⟨q, by omega⟩⟩
  all_goals exact ⟨fun ⟨q', hq'⟩ ↦ by omega, fun ⟨_, _⟩ ↦ by contradiction⟩

/-- Over any finite field `F` of characteristic `2` with `[F : 𝔽₂] ≥ 4`, if `a ≠ 0` and
`(16 : ℤ) ∣ binaryKloostermanSum F a`, then both trace and subtrace of `a` vanish. -/
theorem absTrace_eq_zero_and_subtrace_eq_zero_of_dvd_binaryKloostermanSum {F : Type*} [Field F]
    [Fintype F] [CharP F 2] (hm : 4 ≤ binaryDegree F) {a : F} (ha : a ≠ 0)
    (hdvd : (16 : ℤ) ∣ binaryKloostermanSum F a) :
    absTrace (binaryDegree F) a = 0 ∧ subtrace (binaryDegree F) a = 0 :=
  (sixteen_dvd_binaryKloostermanSum_iff hm ha).mp hdvd

private lemma exists_absTrace_ne_zero {F : Type*} [Field F] [Finite F] [CharP F 2]
    (hm : 3 ≤ binaryDegree F) (a : F) :
    ∃ x : Fˣ, absTrace (binaryDegree F) ((x : F)⁻¹ + a * (x : F)) ≠ 0 := by
  classical
  let _ := Fintype.ofFinite F; by_contra! hall; let m := binaryDegree F
  have hm1_ge : (4 : ℤ) ≤ (2 : ℤ) ^ (m - 1) :=
    by exact_mod_cast Nat.pow_le_pow_right (n := 2) (by omega) (show 2 ≤ m - 1 by omega)
  have hzero : ∑ x : Fˣ, (x : F) * absTrace m ((x : F)⁻¹ + a * (x : F)) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by rw [hall x, mul_zero]
  have hone : ∑ x : Fˣ, (x : F) * absTrace m ((x : F)⁻¹ + a * (x : F)) = 1 := by
    simp_rw [← sum_klooTerm_eq_absTrace, Finset.mul_sum]; rw [Finset.sum_comm, Fin.sum_univ_add]
    have hleft : (∑ i : Fin m, ∑ x : Fˣ, (x : F) * klooTerm m a x (Fin.castAdd m i)) = 1 := by
      have hterm : ∀ i : Fin m, (∑ x : Fˣ, (x : F) * klooTerm m a x (Fin.castAdd m i)) =
          if i = ⟨0, by omega⟩ then 1 else 0 := fun i ↦ by
        obtain ⟨_, hle, hm2⟩ := two_pow_bounds (by omega : 2 ≤ m) i.isLt
        simp_rw [show ∀ x : Fˣ, (x : F) * klooTerm m a x (Fin.castAdd m i) =
            (x : F) ^ ((1 : ℤ) - (2 : ℤ) ^ i.val) from fun x ↦ by
          rw [klooTerm, klooCoeff_castAdd, klooExp_castAdd, one_mul, sub_eq_add_neg,
            zpow_add₀ x.ne_zero, zpow_one], sum_units_zpow_field, card_sub_one_int]
        by_cases hi : i.val = 0
        · rw [hi, pow_zero, sub_self, ite_eq_left_iff.mpr fun h ↦ absurd (dvd_zero _) h,
            ite_eq_left_iff.mpr fun h ↦ absurd (Fin.ext hi) h]
        · have hi_ge : (2 : ℤ) ≤ (2 : ℤ) ^ i.val :=
            by exact_mod_cast Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ i.val by omega)
          have hnd : ¬ ((2 : ℤ) ^ m - 1) ∣ ((1 : ℤ) - (2 : ℤ) ^ i.val) := by
            rw [dvd_iff_eq_zero_of_abs_lt (by linarith) (by linarith)]; omega
          rw [ite_eq_right_iff.mpr fun h ↦ (hnd h).elim,
            ite_eq_right_iff.mpr fun h ↦ (hi (congrArg Fin.val h)).elim]
      simp_rw [hterm]; simp
    have hright : (∑ i : Fin m, ∑ x : Fˣ, (x : F) * klooTerm m a x (Fin.natAdd m i)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        obtain ⟨hp, hle, hm2⟩ := two_pow_bounds (by omega : 2 ≤ m) i.isLt
        simp_rw [show ∀ x : Fˣ, (x : F) * klooTerm m a x (Fin.natAdd m i) =
            a ^ 2 ^ i.val * (x : F) ^ ((1 : ℤ) + (2 : ℤ) ^ i.val) from fun x ↦ by
          rw [klooTerm, klooCoeff_natAdd, klooExp_natAdd, zpow_add₀ x.ne_zero, zpow_one]; ring,
          ← Finset.mul_sum, sum_units_zpow_field, card_sub_one_int]
        have hnd : ¬ ((2 : ℤ) ^ m - 1) ∣ ((1 : ℤ) + (2 : ℤ) ^ i.val) := by
          rw [dvd_iff_eq_zero_of_abs_lt (by linarith) (by linarith)]; omega
        rw [ite_eq_right_iff.mpr fun h ↦ (hnd h).elim, mul_zero]
    rw [hleft, hright, add_zero]
  exact one_ne_zero (hone.symm.trans hzero)

private lemma kloosterman_lt_card {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (hm : 3 ≤ binaryDegree F) (a : F) : -((2 : ℤ) ^ binaryDegree F) < binaryKloostermanSum F a ∧
      binaryKloostermanSum F a < (2 : ℤ) ^ binaryDegree F := by
  classical
  obtain ⟨x₀, hx₀⟩ := exists_absTrace_ne_zero hm a
  rw [binaryKloostermanSum_eq_one_add_sum_units]
  let g : Fˣ → ℤ := fun x ↦ binaryAddChar F ℤ ((x : F)⁻¹ + a * (x : F))
  have hg_b : ∀ x : Fˣ, -1 ≤ g x ∧ g x ≤ 1 := fun x ↦ by
    dsimp only [g]; rw [binaryAddChar_def]; dsimp only; split_ifs <;> omega
  have hx0_lt : g x₀ < 1 := by
    dsimp only [g]; rw [binaryAddChar_def, ite_eq_right_iff.mpr fun h ↦ (hx₀ h).elim]; omega
  have hcu : (Fintype.card Fˣ : ℤ) = (2 : ℤ) ^ binaryDegree F - 1 := by
    rw [Fintype.card_units, Nat.cast_sub Fintype.card_pos, Nat.cast_one, card_sub_one_int]
  have hlo : -((Fintype.card Fˣ : ℤ)) ≤ ∑ x : Fˣ, g x := by
    simpa using Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ (hg_b x).1
  have hhi : ∑ x : Fˣ, g x < (Fintype.card Fˣ : ℤ) := by
    simpa using Finset.sum_lt_sum (fun x (_ : x ∈ Finset.univ) ↦ (hg_b x).2)
      ⟨x₀, Finset.mem_univ x₀, hx0_lt⟩
  change -((2 : ℤ) ^ binaryDegree F) < 1 + ∑ x : Fˣ, g x ∧
    1 + ∑ x : Fˣ, g x < (2 : ℤ) ^ binaryDegree F; omega

/-- Over any finite field `F` of characteristic `2` with `[F : 𝔽₂] = 4`, $\mathcal{K}_{16}(1) = 0$.
-/
theorem binaryKloostermanSum_one_of_binaryDegree_eq_four {F : Type*} [Field F] [Fintype F]
    [CharP F 2] (hm : binaryDegree F = 4) : binaryKloostermanSum F 1 = 0 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have htr : absTrace (binaryDegree F) (1 : F) = 0 := by
    rw [hm, absTrace_one]; push_cast; linear_combination 2 * h2
  have hsub : subtrace (binaryDegree F) (1 : F) = 0 := by
    rw [hm, subtrace_succ, subtrace_succ, subtrace_succ, subtrace_one, absTrace_one, absTrace_one,
      absTrace_one]; simp only [one_pow, mul_one, zero_add]; push_cast; linear_combination 3 * h2
  obtain ⟨q, hq⟩ := (sixteen_dvd_binaryKloostermanSum_iff hm.ge one_ne_zero).mpr ⟨htr, hsub⟩
  obtain ⟨hlo, hhi⟩ := kloosterman_lt_card (F := F) (by omega) 1; rw [hm] at hlo hhi; omega

/-- Sharpness of `4 ≤ binaryDegree F` in `FiniteField.sixteen_dvd_binaryKloostermanSum_iff`: for
`[F : 𝔽₂] = 3`, there exists `a ≠ 0` with `binaryKloostermanSum F a = 0` and `subtrace 3 a ≠ 0`. -/
theorem exists_subtrace_ne_zero_of_dvd_binaryKloostermanSum_of_binaryDegree_eq_three {F : Type*}
    [Field F] [Fintype F] [CharP F 2] (hm : binaryDegree F = 3) :
    ∃ a : F, a ≠ 0 ∧ binaryKloostermanSum F a = 0 ∧ subtrace (binaryDegree F) a ≠ 0 := by
  classical
  have hcard : Fintype.card F = 8 := by rw [card_eq_two_pow_binaryDegree, hm]; norm_num
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hg1 : (g : F) ≠ 1 := fun h1 ↦ by
    have hsub : ∀ x : Fˣ, x = 1 := fun x ↦ by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
      rw [← hk, show g = 1 from Units.ext h1, one_zpow]
    have hle := Fintype.card_le_one_iff.mpr fun x y ↦ (hsub x).trans (hsub y).symm
    rw [Fintype.card_units, hcard] at hle; omega
  set a : F := (g : F) + (g : F) ^ 2
  have ha0 : a ≠ 0 := fun h0 ↦ (mul_eq_zero.mp (show (g : F) * ((g : F) - 1) = 0 by
    linear_combination h0 - (g : F) * h2)).elim g.ne_zero (fun h1 ↦ hg1 (sub_eq_zero.mp h1))
  have htr : absTrace (binaryDegree F) a = 0 := by
    rw [absTrace_add, absTrace_sq_arg, absTrace_binaryDegree_sq_eq_self]
    exact CharTwo.add_self_eq_zero _
  have htr3 : absTrace 3 a = 0 := hm ▸ htr; have ha7 : a ^ 7 = 1 := by
    have hp : Units.mk0 a ha0 ^ Fintype.card Fˣ = 1 := pow_card_eq_one
    rw [Fintype.card_units, hcard] at hp
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hp
  have hident : (a - 1) * (1 + absTrace 3 a + subtrace 3 a) = a ^ 7 - 1 := by
    simp only [absTrace_succ, absTrace_zero, subtrace_succ, subtrace_zero, zero_add,
      pow_zero, pow_one]; ring
  rw [htr3, ha7, add_zero, sub_self] at hident
  have ha1_ne : a - 1 ≠ 0 := fun h0 ↦ by
    rw [sub_eq_zero.mp h0, absTrace_one] at htr3
    exact one_ne_zero (by linear_combination htr3 - h2)
  have hsub_ne : subtrace 3 a ≠ 0 := fun h0 ↦ by
    have h10 := (mul_eq_zero.mp hident).resolve_left ha1_ne
    rw [h0, add_zero] at h10; exact one_ne_zero h10
  obtain ⟨q, hq⟩ := (eight_dvd_binaryKloostermanSum_iff (F := F) (by omega) ha0).mpr htr
  obtain ⟨hlo, hhi⟩ := kloosterman_lt_card (F := F) (by omega) a
  rw [hm] at hlo hhi; exact ⟨a, ha0, by omega, hm.symm ▸ hsub_ne⟩

/-- Concrete instance of degree-`3` sharpness on `GaloisField 2 3` ($\mathrm{GF}(2^3)$). -/
theorem exists_subtrace_ne_zero_of_dvd_binaryKloostermanSum_galoisField_two_three :
    let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
    ∃ a : GaloisField 2 3,
      a ≠ 0 ∧ binaryKloostermanSum (GaloisField 2 3) a = 0 ∧ subtrace 3 a ≠ 0 := by
  let _ : Fact (0 < 3) := ⟨by decide⟩
  let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  have hm : binaryDegree (GaloisField 2 3) = 3 := binaryDegree_galoisField
  obtain ⟨a, ha, hk0, hsub⟩ :=
    exists_subtrace_ne_zero_of_dvd_binaryKloostermanSum_of_binaryDegree_eq_three hm
  rw [hm] at hsub; exact ⟨a, ha, hk0, hsub⟩

end FiniteField
