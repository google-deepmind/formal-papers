module

public import PaperLib.NumberTheory.Divisor.CompositeSequence.ModularPeriod
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.FieldTheory.Finite.Basic

/-!
# Pocklington's Primality Theorem and Recursive Primality Certificates

This module formalizes Pocklington's primality theorem (`Nat.prime_of_pocklington_powMod`) using
multiplicative orders in finite fields `ZMod r` and `p`-adic factorizations, together with a
kernel-computable recursive certificate tree `Nat.PocklingtonCert` and its decidable checker
`Nat.checkPocklingtonCert`.

## Main declarations

- `Nat.prime_of_pocklington_powMod`: Pocklington's primality criterion via `Nat.powMod`.
- `Nat.PocklingtonCert`, `Nat.PocklingtonCert.target`: recursive Pocklington certificate tree
  with bounded small-prime leaves and prime-power factor witness lists.
- `Nat.checkPocklingtonCert`, `Nat.checkPocklingtonWitnesses`: kernel-computable recursive
  certificate checker using `PaperLib.Nat.fastPowMod` and `Nat.gcd` with `Nat.decidablePrime`
  gated by `p ≤ 1000`.
- `Nat.prime_of_checkPocklingtonCert`: soundness theorem certifying `c.target.Prime` from
  `checkPocklingtonCert c = true`.
- Positive witnesses (`Nat.prime_five_of_pocklingtonCert`, `Nat.prime_641_of_pocklingtonCert`,
  `Nat.prime_17449_of_pocklingtonCert`), negative certificate checks
  (`Nat.checkPocklingtonCert_small_9_false`, `Nat.checkPocklingtonCert_small_1009_false`,
  `Nat.checkPocklingtonCert_step_15_false`, `Nat.checkPocklingtonCert_step_duplicate_false`),
  and sharpness of the `p ≤ F * F` hypothesis (`Nat.pocklington_sq_sharp`).

## References

* Thomas Luckner, R. James Philpott, *$d$-Translated Unit Sensitive Primes*, arXiv:2607.25910
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nat

/-! ### 1. Pocklington's Primality Theorem -/

section Pocklington

private lemma prime_pow_factorization_succ_dvd {q m M : ℕ} (hq : q.Prime)
    (hdvd : m ∣ M * q) (hndvd : ¬ m ∣ M) :
    q ^ (M.factorization q + 1) ∣ m := by
  have hM : M ≠ 0 := by
    rintro rfl
    exact hndvd (dvd_zero m)
  have hm : m ≠ 0 := by
    rintro rfl
    rcases Nat.mul_eq_zero.mp (zero_dvd_iff.mp hdvd) with rfl | hq0
    · exact hM rfl
    · exact hq.ne_zero hq0
  have hlt : M.factorization q < m.factorization q := by
    by_contra hle
    push Not at hle
    have hfac : m.factorization ≤ M.factorization := by
      intro s
      by_cases hs : s = q
      · subst hs
        exact hle
      · have hle_mul : m.factorization s ≤ (M * q).factorization s :=
          ((Nat.factorization_le_iff_dvd hm (mul_ne_zero hM hq.ne_zero)).mpr hdvd) s
        have hq_s : q.factorization s = 0 := by
          rw [hq.factorization, Finsupp.single_eq_of_ne hs]
        rw [Nat.factorization_mul hM hq.ne_zero, add_apply, hq_s, add_zero] at hle_mul
        exact hle_mul
    exact hndvd ((Nat.factorization_le_iff_dvd hm hM).mp hfac)
  exact (hq.pow_dvd_iff_le_factorization hm).mpr hlt

/-- **Pocklington's primality theorem**: if `p ≥ 2`, `F > 0` divides `p - 1` with `p ≤ F * F`,
and every prime `q ∣ F` admits a witness `a : ℕ` satisfying `Nat.powMod a (p - 1) p = 1` and
`Nat.Coprime (Nat.powMod a ((p - 1) / q) p - 1) p`, then `p` is prime. -/
theorem prime_of_pocklington_powMod {p F : ℕ} (hp : 2 ≤ p) (hF_pos : 0 < F)
    (hF_dvd : F ∣ p - 1) (hF_sq : p ≤ F * F)
    (hw : ∀ q : ℕ, q.Prime → q ∣ F →
      ∃ a : ℕ, Nat.powMod a (p - 1) p = 1 ∧
        Nat.Coprime (Nat.powMod a ((p - 1) / q) p - 1) p) :
    p.Prime := by
  by_contra hnp
  let r := p.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd : r ∣ p := Nat.minFac_dvd p
  have hr_sq : r * r ≤ p := by
    have := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
    simpa [sq] using this
  have : Fact r.Prime := ⟨hr⟩
  have hF_dvd_r1 : F ∣ r - 1 := by
    have hr1_ne0 : r - 1 ≠ 0 := by
      have := hr.two_le
      omega
    rw [← Nat.factorization_le_iff_dvd hF_pos.ne' hr1_ne0]
    intro q
    by_cases hq_dvd : q.Prime ∧ q ∣ F
    · rcases hq_dvd with ⟨hq, hqF⟩
      obtain ⟨a, ha_pow, ha_cop⟩ := hw q hq hqF
      let b : ZMod r := (a : ZMod r)
      have ha_pow_mod : a ^ (p - 1) % p = 1 := by
        simpa [Nat.powMod_def] using ha_pow
      have hb_pow : b ^ (p - 1) = 1 := by
        have hmodEq : a ^ (p - 1) ≡ 1 [MOD p] := by
          simpa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < p)] using ha_pow_mod
        have hmodEq_r : a ^ (p - 1) ≡ 1 [MOD r] := Nat.ModEq.of_dvd hr_dvd hmodEq
        have hcast : ((a ^ (p - 1) : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmodEq_r
        simpa [b] using hcast
      have hb_ne_zero : b ≠ 0 := by
        intro hb0
        have hp1_ne0 : p - 1 ≠ 0 := by omega
        rw [hb0, zero_pow hp1_ne0] at hb_pow
        exact zero_ne_one hb_pow
      have hb_sub_ne_one : b ^ ((p - 1) / q) ≠ 1 := by
        intro h1
        set m := Nat.powMod a ((p - 1) / q) p
        have hm_eq : m = a ^ ((p - 1) / q) % p := Nat.powMod_def _ _ _
        have hm_pos : 1 ≤ m := by
          by_contra hm0
          have hm_zero : m = 0 := by omega
          rw [hm_zero] at ha_cop
          simp only [Nat.zero_sub, Nat.coprime_zero_left] at ha_cop
          omega
        have hm_modEq : a ^ ((p - 1) / q) ≡ m [MOD r] := by
          have hmod_p : a ^ ((p - 1) / q) ≡ m [MOD p] := by
            simp [Nat.ModEq, hm_eq]
          exact Nat.ModEq.of_dvd hr_dvd hmod_p
        have hm_zmod : (m : ZMod r) = 1 := by
          have hcast : ((a ^ ((p - 1) / q) : ℕ) : ZMod r) = (m : ZMod r) :=
            (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm_modEq
          rw [← hcast]
          simpa [b] using h1
        have hr_dvd_m1 : r ∣ m - 1 := by
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hm_pos, Nat.cast_one, hm_zmod, sub_self]
        have hr_dvd_gcd : r ∣ Nat.gcd (m - 1) p := Nat.dvd_gcd hr_dvd_m1 hr_dvd
        rw [ha_cop.gcd_eq_one] at hr_dvd_gcd
        have := hr.two_le
        have := Nat.le_of_dvd Nat.one_pos hr_dvd_gcd
        omega
      have hq_dvd_p1 : q ∣ p - 1 := hqF.trans hF_dvd
      have hp1_eq : p - 1 = ((p - 1) / q) * q := (Nat.div_mul_cancel hq_dvd_p1).symm
      have hord_dvd : orderOf b ∣ ((p - 1) / q) * q := by
        rw [← hp1_eq]
        exact orderOf_dvd_of_pow_eq_one hb_pow
      have hord_ndvd : ¬ orderOf b ∣ (p - 1) / q := by
        intro hd
        exact hb_sub_ne_one (orderOf_dvd_iff_pow_eq_one.mp hd)
      have hq_pow_dvd_ord : q ^ (((p - 1) / q).factorization q + 1) ∣ orderOf b :=
        prime_pow_factorization_succ_dvd hq hord_dvd hord_ndvd
      have hdiv_ne0 : (p - 1) / q ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hp1_eq
        omega
      have hfac_le : F.factorization q ≤ (p - 1).factorization q :=
        (Nat.factorization_le_iff_dvd hF_pos.ne' (by omega)).mpr hF_dvd q
      have hfac_p1 : (p - 1).factorization q = ((p - 1) / q).factorization q + 1 := by
        conv_lhs => rw [hp1_eq]
        rw [Nat.factorization_mul hdiv_ne0 hq.ne_zero, add_apply,
          hq.factorization, Finsupp.single_eq_same]
      have hq_pow_dvd_F_ord : q ^ (F.factorization q) ∣ orderOf b :=
        (Nat.pow_dvd_pow q (by omega : F.factorization q ≤ ((p - 1) / q).factorization q + 1)).trans
          hq_pow_dvd_ord
      have hfermat : b ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one hb_ne_zero
      have hq_pow_dvd_r1 : q ^ (F.factorization q) ∣ r - 1 :=
        hq_pow_dvd_F_ord.trans (orderOf_dvd_of_pow_eq_one hfermat)
      exact (hq.pow_dvd_iff_le_factorization hr1_ne0).mp hq_pow_dvd_r1
    · have hFq0 : F.factorization q = 0 := by
        rw [Nat.factorization_eq_zero_iff]
        tauto
      rw [hFq0]
      exact Nat.zero_le _
  have hF_le_r1 : F ≤ r - 1 := Nat.le_of_dvd (by have := hr.two_le; omega) hF_dvd_r1
  have hF_lt_r : F < r := by
    have := hr.two_le
    omega
  nlinarith

end Pocklington

/-! ### 2. Recursive Pocklington Primality Certificates -/

section Certificate

/-- Recursive Pocklington primality certificate tree. A leaf `.small p` delegates primality to
a bounded trial-division check (`2 ≤ p ≤ 1000`), while an internal node `.step p F witnesses`
certifies `p` via a list of prime-power witnesses `(q, e, a, sub)` with `F = ∏ q ^ e`. -/
inductive PocklingtonCert : Type where
  /-- Base certificate for a small prime `2 ≤ p ≤ 1000`. -/
  | small (p : ℕ) : PocklingtonCert
  /-- Inductive Pocklington certificate for `p` using factored divisor `F` of `p - 1` and
  witness tuples `(q, e, a, sub)`. -/
  | step (p F : ℕ) (witnesses : List (ℕ × ℕ × ℕ × PocklingtonCert)) : PocklingtonCert

/-- Target natural number certified by a `Nat.PocklingtonCert`. -/
def PocklingtonCert.target : PocklingtonCert → ℕ
  | .small p => p
  | .step p _ _ => p

@[simp, grind =]
theorem PocklingtonCert.target_small (p : ℕ) :
    (PocklingtonCert.small p).target = p := rfl

@[simp, grind =]
theorem PocklingtonCert.target_step (p F : ℕ)
    (witnesses : List (ℕ × ℕ × ℕ × PocklingtonCert)) :
    (PocklingtonCert.step p F witnesses).target = p := rfl

mutual
/-- Checks a list of Pocklington prime-power factor witnesses `(q, e, a, sub)` against target
`p`: each entry must satisfy `1 ≤ e`, `sub.target = q`, `checkPocklingtonCert sub = true`,
`q ^ e ∣ p - 1`, `PaperLib.Nat.fastPowMod a (p - 1) p = 1`, and
`Nat.Coprime (PaperLib.Nat.fastPowMod a ((p - 1) / q) p - 1) p`. -/
def checkPocklingtonWitnesses (p : ℕ) : List (ℕ × ℕ × ℕ × PocklingtonCert) → Bool
  | [] => true
  | (q, e, a, sub) :: rest =>
    decide (1 ≤ e) && (sub.target == q) && checkPocklingtonCert sub &&
      ((p - 1) % (q ^ e) == 0) &&
      (PaperLib.Nat.fastPowMod a (p - 1) p == 1) &&
      (Nat.gcd (PaperLib.Nat.fastPowMod a ((p - 1) / q) p - 1) p == 1) &&
      checkPocklingtonWitnesses p rest

/-- Kernel-computable recursive checker for `Nat.PocklingtonCert`. Base leaves `.small p` are
gated by `2 ≤ p ≤ 1000` so `Nat.decidablePrime` never runs on large integers. -/
def checkPocklingtonCert : PocklingtonCert → Bool
  | .small p => decide (2 ≤ p) && decide (p ≤ 1000) && decide (p.Prime)
  | .step p F witnesses =>
    decide (2 ≤ p) && decide (0 < F) && decide (p ≤ F * F) &&
      (F == (witnesses.map fun (q, e, _, _) ↦ q ^ e).prod) &&
      decide ((witnesses.map (·.1)).Nodup) &&
      checkPocklingtonWitnesses p witnesses
end

@[simp, grind =]
theorem checkPocklingtonCert_small (p : ℕ) :
    checkPocklingtonCert (.small p) =
      (decide (2 ≤ p) && decide (p ≤ 1000) && decide (p.Prime)) := rfl

@[simp, grind =]
theorem checkPocklingtonCert_step (p F : ℕ)
    (witnesses : List (ℕ × ℕ × ℕ × PocklingtonCert)) :
    checkPocklingtonCert (.step p F witnesses) =
      (decide (2 ≤ p) && decide (0 < F) && decide (p ≤ F * F) &&
        (F == (witnesses.map fun (q, e, _, _) ↦ q ^ e).prod) &&
        decide ((witnesses.map (·.1)).Nodup) &&
        checkPocklingtonWitnesses p witnesses) := rfl

@[simp, grind =]
theorem checkPocklingtonWitnesses_nil (p : ℕ) :
    checkPocklingtonWitnesses p [] = true := rfl

@[simp, grind =]
theorem checkPocklingtonWitnesses_cons (p q e a : ℕ) (sub : PocklingtonCert)
    (rest : List (ℕ × ℕ × ℕ × PocklingtonCert)) :
    checkPocklingtonWitnesses p ((q, e, a, sub) :: rest) =
      (decide (1 ≤ e) && (sub.target == q) && checkPocklingtonCert sub &&
        ((p - 1) % (q ^ e) == 0) &&
        (PaperLib.Nat.fastPowMod a (p - 1) p == 1) &&
        (Nat.gcd (PaperLib.Nat.fastPowMod a ((p - 1) / q) p - 1) p == 1) &&
        checkPocklingtonWitnesses p rest) := rfl

/-- Acceptance characterization of `Nat.checkPocklingtonCert` on `.small p`. -/
theorem checkPocklingtonCert_small_eq_true_iff (p : ℕ) :
    checkPocklingtonCert (.small p) = true ↔ 2 ≤ p ∧ p ≤ 1000 ∧ p.Prime := by
  simp only [checkPocklingtonCert_small, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private lemma coprime_pow_list_prod {q e : ℕ} (hq : q.Prime) :
    ∀ {l : List (ℕ × ℕ × ℕ × PocklingtonCert)},
      q ∉ l.map (·.1) →
      (∀ w ∈ l, w.1.Prime) →
      Nat.Coprime (q ^ e) (l.map fun (q', e', _, _) ↦ q' ^ e').prod
  | [], _, _ => Nat.coprime_one_right _
  | (q', e', a', sub') :: rest, hnotmem, hprimes => by
    simp only [List.map_cons, List.mem_cons, not_or] at hnotmem
    simp only [List.map_cons, List.prod_cons]
    have hq' : q'.Prime := hprimes (q', e', a', sub') (by simp)
    have hcop1 : Nat.Coprime (q ^ e) (q' ^ e') :=
      Nat.coprime_pow_primes e e' hq hq' hnotmem.1
    have hcop2 : Nat.Coprime (q ^ e) (rest.map fun (q', e', _, _) ↦ q' ^ e').prod :=
      coprime_pow_list_prod hq hnotmem.2 fun w hw ↦ hprimes w (List.mem_cons_of_mem _ hw)
    exact hcop1.mul_right hcop2

private lemma prod_dvd_of_witnesses {p : ℕ} :
    ∀ {l : List (ℕ × ℕ × ℕ × PocklingtonCert)},
      (l.map (·.1)).Nodup →
      (∀ w ∈ l, w.1.Prime ∧ w.1 ^ w.2.1 ∣ p - 1) →
      (l.map fun (q, e, _, _) ↦ q ^ e).prod ∣ p - 1
  | [], _, _ => one_dvd _
  | (q, e, a, sub) :: rest, hnodup, hprop => by
    simp only [List.map_cons, List.nodup_cons] at hnodup
    simp only [List.map_cons, List.prod_cons]
    have hhead := hprop (q, e, a, sub) (by simp)
    have hrest_prop : ∀ w ∈ rest, w.1.Prime ∧ w.1 ^ w.2.1 ∣ p - 1 :=
      fun w hw ↦ hprop w (List.mem_cons_of_mem _ hw)
    have hrest_dvd : (rest.map fun (q', e', _, _) ↦ q' ^ e').prod ∣ p - 1 :=
      prod_dvd_of_witnesses hnodup.2 hrest_prop
    have hcop : Nat.Coprime (q ^ e) (rest.map fun (q', e', _, _) ↦ q' ^ e').prod :=
      coprime_pow_list_prod hhead.1 hnodup.1 fun w hw ↦ (hrest_prop w hw).1
    exact hcop.mul_dvd_of_dvd_of_dvd hhead.2 hrest_dvd

private lemma exists_witness_of_prime_dvd_prod {r : ℕ} (hr : r.Prime) :
    ∀ {l : List (ℕ × ℕ × ℕ × PocklingtonCert)},
      (∀ w ∈ l, w.1.Prime) →
      r ∣ (l.map fun (q, e, _, _) ↦ q ^ e).prod →
      ∃ w ∈ l, w.1 = r
  | [], _, hdvd => by
    simp only [List.map_nil, List.prod_nil] at hdvd
    exact absurd (Nat.dvd_one.mp hdvd) hr.ne_one
  | (q, e, a, sub) :: rest, hprimes, hdvd => by
    simp only [List.map_cons, List.prod_cons] at hdvd
    rcases hr.dvd_mul.mp hdvd with hleft | hright
    · have hq : q.Prime := hprimes (q, e, a, sub) (by simp)
      have heq : r = q := Nat.prime_eq_prime_of_dvd_pow hr hq hleft
      exact ⟨(q, e, a, sub), by simp, heq.symm⟩
    · obtain ⟨w, hw_mem, hw_eq⟩ :=
        exists_witness_of_prime_dvd_prod hr
          (fun w hw ↦ hprimes w (List.mem_cons_of_mem _ hw)) hright
      exact ⟨w, List.mem_cons_of_mem _ hw_mem, hw_eq⟩

mutual
private theorem checkPocklingtonWitnesses_sound :
    ∀ {p : ℕ} {witnesses : List (ℕ × ℕ × ℕ × PocklingtonCert)},
      checkPocklingtonWitnesses p witnesses = true →
      ∀ w ∈ witnesses,
        w.1.Prime ∧ 1 ≤ w.2.1 ∧ w.1 ^ w.2.1 ∣ p - 1 ∧
          Nat.powMod w.2.2.1 (p - 1) p = 1 ∧
          Nat.Coprime (Nat.powMod w.2.2.1 ((p - 1) / w.1) p - 1) p
  | _, [], _ => fun _ hw ↦ by simp at hw
  | p, (q, e, a, sub) :: rest, h => by
    simp only [checkPocklingtonWitnesses_cons, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨he1, htarget⟩, hsub⟩, hdvd_mod⟩, hpow⟩, hgcd⟩, hrest⟩
    have hq_prime : q.Prime := by
      have ht := prime_of_checkPocklingtonCert hsub
      rwa [htarget] at ht
    have hrest_sound := checkPocklingtonWitnesses_sound hrest
    intro w hw
    simp only [List.mem_cons] at hw
    rcases hw with rfl | hw_rest
    · have hpow' : Nat.powMod a (p - 1) p = 1 := by
        simpa [Nat.powMod_def, ← PaperLib.Nat.fastPowMod_eq_pow_mod] using hpow
      have hgcd' : Nat.gcd (Nat.powMod a ((p - 1) / q) p - 1) p = 1 := by
        simpa [Nat.powMod_def, ← PaperLib.Nat.fastPowMod_eq_pow_mod] using hgcd
      refine ⟨hq_prime, he1, Nat.dvd_of_mod_eq_zero hdvd_mod, hpow',
        Nat.coprime_iff_gcd_eq_one.mpr hgcd'⟩
    · exact hrest_sound w hw_rest

/-- Soundness of `Nat.checkPocklingtonCert`: an accepted certificate guarantees `c.target.Prime`. -/
theorem prime_of_checkPocklingtonCert :
    ∀ {c : PocklingtonCert}, checkPocklingtonCert c = true → c.target.Prime
  | .small p, hc => by
    obtain ⟨_, _, hp⟩ := (checkPocklingtonCert_small_eq_true_iff p).mp hc
    exact hp
  | .step p F witnesses, hc => by
    simp only [checkPocklingtonCert_step, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    rcases hc with ⟨⟨⟨⟨⟨hp2, hF_pos⟩, hF_sq⟩, hF_eq⟩, hnodup⟩, hw_chk⟩
    have hw_sound := checkPocklingtonWitnesses_sound hw_chk
    have hF_dvd : F ∣ p - 1 := by
      rw [hF_eq]
      exact prod_dvd_of_witnesses hnodup
        fun w hw ↦ ⟨(hw_sound w hw).1, (hw_sound w hw).2.2.1⟩
    refine prime_of_pocklington_powMod hp2 hF_pos hF_dvd hF_sq fun q hq hqF ↦ ?_
    rw [hF_eq] at hqF
    obtain ⟨w, hw_mem, hw_q⟩ :=
      exists_witness_of_prime_dvd_prod hq (fun w hw ↦ (hw_sound w hw).1) hqF
    rcases w with ⟨q', e', a', sub'⟩
    dsimp only at hw_q
    subst hw_q
    have hws := hw_sound (q', e', a', sub') hw_mem
    exact ⟨a', hws.2.2.2.1, hws.2.2.2.2⟩
end

end Certificate

/-! ### 3. Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Positive Pocklington certificate witness: `5` is prime via `.small 5`. -/
theorem prime_five_of_pocklingtonCert : (5 : ℕ).Prime :=
  prime_of_checkPocklingtonCert (c := .small 5) rfl

/-- Positive Pocklington certificate witness: `641` is prime via `.step` using `F = 2 ^ 7`. -/
theorem prime_641_of_pocklingtonCert : (641 : ℕ).Prime :=
  prime_of_checkPocklingtonCert
    (c := .step 641 128 [(2, 7, 3, .small 2)]) rfl

/-- Positive recursive Pocklington certificate witness: `17449` is prime via a 2-level
`.step` tree factoring `17448 = 2 ^ 3 * 3 * 727` with `727 - 1 = 6 * 11 ^ 2`. -/
theorem prime_17449_of_pocklingtonCert : (17449 : ℕ).Prime :=
  prime_of_checkPocklingtonCert
    (c := .step 17449 17448
      [ (2, 3, 7, .small 2),
        (3, 1, 2, .small 3),
        (727, 1, 2, .step 727 121 [(11, 2, 2, .small 11)]) ]) rfl

/-- Negative certificate witness: `.small 9` is rejected. -/
theorem checkPocklingtonCert_small_9_false :
    checkPocklingtonCert (.small 9) = false := rfl

/-- Negative certificate witness: `.small 1009` is rejected by the `p ≤ 1000` leaf guard. -/
theorem checkPocklingtonCert_small_1009_false :
    checkPocklingtonCert (.small 1009) = false := rfl

/-- Negative certificate witness: `.step 15 2 [(2, 1, 14, .small 2)]` fails `p ≤ F * F`. -/
theorem checkPocklingtonCert_step_15_false :
    checkPocklingtonCert (.step 15 2 [(2, 1, 14, .small 2)]) = false := rfl

/-- Negative certificate witness: duplicate primes in `witnesses` fail the `Nodup` check. -/
theorem checkPocklingtonCert_step_duplicate_false :
    checkPocklingtonCert
      (.step 17 16 [(2, 2, 3, .small 2), (2, 2, 3, .small 2)]) = false := rfl

/-- Sharpness of `p ≤ F * F` in `Nat.prime_of_pocklington_powMod`: for `p = 15` and `F = 2`,
`2 ∣ 15 - 1` and `a = 14` satisfies `Nat.powMod 14 14 15 = 1` and
`Nat.Coprime (Nat.powMod 14 7 15 - 1) 15`, yet `15` is not prime because `15 > 2 * 2`. -/
theorem pocklington_sq_sharp :
    ∃ p F : ℕ, 2 ≤ p ∧ 0 < F ∧ F ∣ p - 1 ∧ ¬ p ≤ F * F ∧
      (∀ q : ℕ, q.Prime → q ∣ F →
        ∃ a : ℕ, Nat.powMod a (p - 1) p = 1 ∧
          Nat.Coprime (Nat.powMod a ((p - 1) / q) p - 1) p) ∧
      ¬ p.Prime := by
  refine ⟨15, 2, by decide, by decide, by decide, by decide, fun q hq hqd ↦ ?_, by decide⟩
  have hq2 : q = 2 := (Nat.dvd_prime Nat.prime_two).mp hqd |>.resolve_left hq.ne_one
  subst hq2
  exact ⟨14, by decide, by decide⟩

end Witnesses

end Nat
