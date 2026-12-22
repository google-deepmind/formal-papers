module

public import PaperLib.Algebra.Group.Pointwise.PowerMonoid.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Int.Interval
public import TauCeti.NumberTheory.NumericalSemigroup.Basic

import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nathanson's Sumset Structure Theorem and Asymptotic Stabilization

This module formalizes Nathanson's (1972) structure theorem for iterated sumsets of finite sets of
nonnegative integers containing `0` with `gcd = 1`, together with the resulting asymptotic sumset
stabilization identity `(k + 1) • A = k • A + {0, max A}` for every finite `A : Finset ℕ`
containing `0`.

## Main declarations

- `Finset.gcd_id_eq_setGcd`: identification of `A.gcd id` with `Nat.setGcd (A : Set ℕ)`.
- `Finset.exists_nathanson_sumset_decomp`: Nathanson's sumset structure theorem in `ℤ`: for finite
  `A ⊆ ℕ` with `0 ∈ A` and `A.gcd id = 1`, setting `a := A.max' ⟨0, h0⟩` and `n := #A - 1`,
  there exist `b c : ℕ` and `B ⊆ Finset.Icc 0 ((b : ℤ) - 2)`,
  `C ⊆ Finset.Icc 0 ((c : ℤ) - 2)` such that
  `(k • A).image (Nat.cast : ℕ → ℤ) = B ∪ Finset.Icc (b : ℤ) (k * a - c) ∪
    C.image (fun x ↦ (k * a : ℤ) - x)` for every `k ≥ a ^ 2 * n`.
- `Finset.exists_nathanson_sumset_decomp_nat`: native `ℕ` formulation with bounded fringes
  `(b = 0 ∧ B = ∅) ∨ (2 ≤ b ∧ B ⊆ Finset.Icc 0 (b - 2))` and `b + c ≤ k * a`.
- `ReducedFinAddPowerMonoid.exists_nathanson_sumset_decomp`: carrier form on
  `ReducedFinAddPowerMonoid ℕ`.
- `Finset.eventually_succ_nsmul_eq_add_pair_max_nat`: asymptotic stabilization
  `(k + 1) • A = k • A + {0, A.max' _}` for every `A : Finset ℕ` with `0 ∈ A`.
- `Finset.exists_nathanson_sumset_decomp_two_three`,
  `Finset.not_exists_nathanson_sumset_decomp_even`: non-vacuity and sharpness witnesses.

## References

* Salvatore Tringali, Weihao Yan, *A conjecture by Bienvenu and Geroldinger on power monoids*,
  arXiv:2310.17713 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

namespace Finset

section Helpers

/-- For a finite set of natural numbers `A`, `A.gcd id` coincides with `Nat.setGcd (A : Set ℕ)`. -/
theorem gcd_id_eq_setGcd (A : Finset ℕ) : A.gcd id = Nat.setGcd (A : Set ℕ) := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_setGcd_iff.mpr fun m hm ↦ Finset.gcd_dvd hm
  · exact Finset.dvd_gcd fun m hm ↦ Nat.setGcd_dvd_of_mem hm

private lemma nsmul_mem_addSubmonoid_closure {A : Finset ℕ} {k x : ℕ}
    (hx : x ∈ k • A) : x ∈ AddSubmonoid.closure (A : Set ℕ) := by
  induction k generalizing x with
  | zero =>
    rw [zero_nsmul, mem_zero] at hx
    subst hx
    exact zero_mem _
  | succ k ih =>
    rw [succ_nsmul, mem_add] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    exact add_mem (ih hu) (AddSubmonoid.subset_closure hv)

private lemma list_sum_mem_nsmul {A : Finset ℕ} (h0 : 0 ∈ A) :
    ∀ (k : ℕ) (l : List ℕ), (∀ y ∈ l, y ∈ A) → l.length ≤ k → l.sum ∈ k • A := by
  intro k
  induction k with
  | zero =>
    intro l _ hlen
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    rw [List.sum_nil, zero_nsmul]
    exact mem_zero.mpr rfl
  | succ k ih =>
    intro l hl hlen
    cases l with
    | nil =>
      rw [List.sum_nil, succ_nsmul]
      simpa using add_mem_add (ih [] (fun _ h ↦ by cases h) (Nat.zero_le k)) h0
    | cons x xs =>
      rw [List.sum_cons, succ_nsmul, add_comm]
      have hx : x ∈ A := hl x (by simp)
      have hxs : xs.sum ∈ k • A :=
        ih xs (fun y hy ↦ hl y (by simp [hy])) (by simpa using hlen)
      exact add_mem_add hx hxs

private lemma list_sum_mem_closure {A : Finset ℕ} {l : List ℕ}
    (hl : ∀ y ∈ l, y ∈ A) : l.sum ∈ AddSubmonoid.closure (A : Set ℕ) := by
  induction l with
  | nil => simp [zero_mem]
  | cons x xs ih =>
    rw [List.sum_cons]
    exact add_mem (AddSubmonoid.subset_closure (hl x (by simp)))
      (ih fun y hy ↦ hl y (by simp [hy]))

private lemma exists_pos_list_of_mem_closure {A : Finset ℕ} {x : ℕ}
    (hx : x ∈ AddSubmonoid.closure (A : Set ℕ)) :
    ∃ l : List ℕ, (∀ y ∈ l, y ∈ A ∧ 0 < y) ∧ l.sum = x := by
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy =>
    rcases Nat.eq_zero_or_pos y with rfl | hy_pos
    · exact ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), rfl⟩
    · refine ⟨[y], fun z hz ↦ ?_, List.sum_singleton⟩
      rw [List.mem_singleton.mp hz]
      exact ⟨hy, hy_pos⟩
  | zero => exact ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), rfl⟩
  | add u v _ _ ihu ihv =>
    obtain ⟨lu, hlu, hsu⟩ := ihu
    obtain ⟨lv, hlv, hsv⟩ := ihv
    refine ⟨lu ++ lv, fun z hz ↦ ?_, by simp [hsu, hsv]⟩
    rcases List.mem_append.mp hz with h | h
    · exact hlu z h
    · exact hlv z h

private lemma length_le_sum_of_pos_list {l : List ℕ} (hl : ∀ y ∈ l, 0 < y) :
    l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx : 0 < x := hl x (by simp)
    have hxs : xs.length ≤ xs.sum := ih fun y hy ↦ hl y (by simp [hy])
    simp only [List.length_cons, List.sum_cons]
    omega

private lemma mem_nsmul_of_mem_closure_of_le {A : Finset ℕ} (h0 : 0 ∈ A) {x k : ℕ}
    (hx : x ∈ AddSubmonoid.closure (A : Set ℕ)) (hxk : x ≤ k) : x ∈ k • A := by
  obtain ⟨l, hl, rfl⟩ := exists_pos_list_of_mem_closure hx
  have hlen : l.length ≤ l.sum := length_le_sum_of_pos_list fun y hy ↦ (hl y hy).2
  exact list_sum_mem_nsmul h0 k l (fun y hy ↦ (hl y hy).1) (hlen.trans hxk)

private lemma list_sum_le_length_mul {l : List ℕ} {M : ℕ} (hl : ∀ y ∈ l, y ≤ M) :
    l.sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    have hy : y ≤ M := hl y (by simp)
    have hys : ys.sum ≤ ys.length * M := ih fun z hz ↦ hl z (by simp [hz])
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

private lemma apery_rep_bound {A : Finset ℕ} (h0 : 0 ∈ A) (hgcd : A.gcd id = 1) :
    let a := A.max' ⟨0, h0⟩
    1 ≤ a ∧ ∀ w : ℕ, w ∈ AddSubmonoid.closure (A : Set ℕ) →
      (∀ u ∈ AddSubmonoid.closure (A : Set ℕ), u % a = w % a → w ≤ u) →
      ∃ l : List ℕ, (∀ y ∈ l, y ∈ A ∧ 0 < y ∧ y < a) ∧ l.sum = w ∧ l.length ≤ a - 1 := by
  intro a
  have ha_pos : 0 < a := by
    by_contra! ha0
    have ha_zero : a = 0 := Nat.le_zero.mp ha0
    have hgcd0 : A.gcd id = 0 := by
      rw [Finset.gcd_eq_zero_iff]
      intro x hx
      have hxle : x ≤ a := Finset.le_max' A x hx
      change x = 0
      omega
    omega
  refine ⟨ha_pos, fun w hw hmin ↦ ?_⟩
  obtain ⟨l, hl_pos, hlsum⟩ := exists_pos_list_of_mem_closure hw
  have hlt_a : ∀ y ∈ l, y < a := by
    intro y hy
    have hyA : y ∈ A := (hl_pos y hy).1
    have hyle : y ≤ a := Finset.le_max' A y hyA
    rcases lt_or_eq_of_le hyle with hlt | rfl
    · exact hlt
    · exfalso
      obtain ⟨l1, l2, hsplit⟩ := List.append_of_mem hy
      let l' : List ℕ := l1 ++ l2
      have hl'_sub : ∀ z ∈ l', z ∈ A := by
        intro z hz
        have hzl : z ∈ l := by
          rw [hsplit]
          rcases List.mem_append.mp hz with h | h <;> simp [h]
        exact (hl_pos z hzl).1
      have hl'_sum : l'.sum + a = w := by
        calc l'.sum + a = (l1.sum + l2.sum) + a := by simp [l', List.sum_append]
          _ = l1.sum + (a + l2.sum) := by ring
          _ = l.sum := by rw [hsplit]; simp [List.sum_append, List.sum_cons]
          _ = w := hlsum
      have hl'_mem : l'.sum ∈ AddSubmonoid.closure (A : Set ℕ) := list_sum_mem_closure hl'_sub
      have hl'_mod : l'.sum % a = w % a := by
        rw [← hl'_sum, Nat.add_mod_right]
      have hle_w := hmin l'.sum hl'_mem hl'_mod
      omega
  have hlen_lt : l.length < a := by
    by_contra! hlen_ge
    let f : Fin (a + 1) → Fin a := fun i ↦ ⟨(l.take i.val).sum % a, Nat.mod_lt _ ha_pos⟩
    have hcard : Fintype.card (Fin a) < Fintype.card (Fin (a + 1)) := by simp
    obtain ⟨i, j, hij_ne, hij_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    wlog hij : i.val < j.val generalizing i j
    · exact this j i hij_ne.symm hij_eq.symm
        (lt_of_le_of_ne (not_lt.mp hij) (fun h ↦ hij_ne (Fin.ext h).symm))
    let l1 := l.take i.val
    let mid := (l.drop i.val).take (j.val - i.val)
    let l2 := l.drop j.val
    have hsplit1 : l.take j.val = l1 ++ mid := by
      have : j.val = i.val + (j.val - i.val) := by omega
      conv_lhs => rw [this, List.take_add]
    have hsplit_all : l = l1 ++ mid ++ l2 := by
      rw [← hsplit1, List.take_append_drop]
    have hmid_ne : mid ≠ [] := by
      intro hnil
      have hlen_mid : mid.length = 0 := by rw [hnil, List.length_nil]
      rw [List.length_take, List.length_drop] at hlen_mid
      have hj_le : j.val ≤ l.length := le_trans (Nat.le_of_lt_succ j.isLt) hlen_ge
      omega
    have hmid_pos : 0 < mid.sum := by
      cases hmid_eq : mid with
      | nil => exact absurd hmid_eq hmid_ne
      | cons z zs =>
        have hz_mem : z ∈ l := by
          rw [hsplit_all]
          simp [hmid_eq]
        have hz_pos : 0 < z := (hl_pos z hz_mem).2
        rw [List.sum_cons]
        omega
    have hmod_take : (l.take i.val).sum % a = (l.take j.val).sum % a :=
      congrArg Fin.val hij_eq
    have hdvd_mid : a ∣ mid.sum := by
      rw [hsplit1, List.sum_append] at hmod_take
      have hmodeq : l1.sum ≡ l1.sum + mid.sum [MOD a] := hmod_take
      have hdvd_sub := (Nat.modEq_iff_dvd' (Nat.le_add_right l1.sum mid.sum)).mp hmodeq
      simpa only [Nat.add_sub_cancel_left] using hdvd_sub
    let l' := l1 ++ l2
    have hl'_sub : ∀ z ∈ l', z ∈ A := by
      intro z hz
      have hzl : z ∈ l := by
        rw [hsplit_all]
        rcases List.mem_append.mp hz with h | h <;> simp [h]
      exact (hl_pos z hzl).1
    have hl'_mem : l'.sum ∈ AddSubmonoid.closure (A : Set ℕ) := list_sum_mem_closure hl'_sub
    have hw_eq : w = l'.sum + mid.sum := by
      calc w = l.sum := hlsum.symm
        _ = l1.sum + mid.sum + l2.sum := by rw [hsplit_all]; simp [List.sum_append, add_assoc]
        _ = (l1.sum + l2.sum) + mid.sum := by ac_rfl
        _ = l'.sum + mid.sum := by rw [List.sum_append]
    obtain ⟨u, hu⟩ := hdvd_mid
    have hl'_mod : l'.sum % a = w % a := by
      rw [hw_eq, hu, mul_comm, Nat.add_mul_mod_self_right]
    have hle_w := hmin l'.sum hl'_mem hl'_mod
    omega
  exact ⟨l, fun y hy ↦ ⟨(hl_pos y hy).1, (hl_pos y hy).2, hlt_a y hy⟩,
    hlsum, Nat.le_pred_of_lt hlen_lt⟩

private lemma conductor_le_sq_sub_one {A : Finset ℕ} (h0 : 0 ∈ A) (hgcd : A.gcd id = 1) :
    (AddSubmonoid.closure (A : Set ℕ)).numericalConductor ≤ (A.max' ⟨0, h0⟩ - 1) ^ 2 := by
  let S := AddSubmonoid.closure (A : Set ℕ)
  have hS : S.IsNumericalSemigroup :=
    (AddSubmonoid.isNumericalSemigroup_closure_iff (A : Set ℕ)).mpr
      (by rw [← gcd_id_eq_setGcd, hgcd])
  obtain ⟨ha_pos, hapery⟩ := apery_rep_bound h0 hgcd
  let a := A.max' ⟨0, h0⟩
  rw [AddSubmonoid.numericalConductor_le_iff hS]
  intro m hm
  let P : ℕ → Prop := fun u ↦ u ∈ S ∧ u % a = m % a
  have hex : ∃ u, P u := by
    obtain ⟨c, hc⟩ := (AddSubmonoid.isNumericalSemigroup_iff_exists_bound S).mp hS
    refine ⟨c * a + m % a, hc _ ?_, by simp⟩
    calc c ≤ c * a := Nat.le_mul_of_pos_right c ha_pos
      _ ≤ c * a + m % a := Nat.le_add_right _ _
  classical
  let w := Nat.find hex
  have hw_spec : P w := Nat.find_spec hex
  have hw_min : ∀ u ∈ S, u % a = w % a → w ≤ u := fun u hu hmod ↦
    Nat.find_min' hex ⟨hu, hmod.trans hw_spec.2⟩
  obtain ⟨l, hl_bnd, hlsum, hlen⟩ := hapery w hw_spec.1 hw_min
  have hw_le_sq : w ≤ (a - 1) ^ 2 := by
    have hsum_le : l.sum ≤ l.length * (a - 1) :=
      list_sum_le_length_mul fun y hy ↦ Nat.le_pred_of_lt (hl_bnd y hy).2.2
    calc w = l.sum := hlsum.symm
      _ ≤ l.length * (a - 1) := hsum_le
      _ ≤ (a - 1) * (a - 1) := Nat.mul_le_mul_right (a - 1) hlen
      _ = (a - 1) ^ 2 := (sq (a - 1)).symm
  have hmw : w ≤ m := hw_le_sq.trans hm
  have hdvd : a ∣ (m - w) :=
    (Nat.modEq_iff_dvd' hmw).mp (show w ≡ m [MOD a] from hw_spec.2)
  obtain ⟨u, hu⟩ := hdvd
  have hm_eq : m = w + a * u := by omega
  rw [hm_eq, mul_comm a u]
  exact S.add_mem hw_spec.1
    (S.nsmul_mem (AddSubmonoid.subset_closure (Finset.max'_mem A ⟨0, h0⟩)) u)

private lemma mem_nsmul_of_conductor_le_of_two_mul_le {A : Finset ℕ} (h0 : 0 ∈ A)
    (hgcd : A.gcd id = 1) {k x : ℕ}
    (hx_cond : (AddSubmonoid.closure (A : Set ℕ)).numericalConductor ≤ x)
    (hx_half : 2 * x ≤ k * A.max' ⟨0, h0⟩)
    (hk_bound : 2 * (A.max' ⟨0, h0⟩ - 1) ≤ k) : x ∈ k • A := by
  let S := AddSubmonoid.closure (A : Set ℕ)
  have hS : S.IsNumericalSemigroup :=
    (AddSubmonoid.isNumericalSemigroup_closure_iff (A : Set ℕ)).mpr
      (by rw [← gcd_id_eq_setGcd, hgcd])
  obtain ⟨ha_pos, hapery⟩ := apery_rep_bound h0 hgcd
  let a := A.max' ⟨0, h0⟩
  have hxS : x ∈ S := AddSubmonoid.mem_of_numericalConductor_le hS hx_cond
  classical
  let P : ℕ → Prop := fun u ↦ u ∈ S ∧ u % a = x % a
  have hex : ∃ u, P u := ⟨x, hxS, rfl⟩
  let w := Nat.find hex
  have hw_spec : P w := Nat.find_spec hex
  have hw_min : ∀ u ∈ S, u % a = w % a → w ≤ u := fun u hu hmod ↦
    Nat.find_min' hex ⟨hu, hmod.trans hw_spec.2⟩
  have hw_le_x : w ≤ x := Nat.find_min' hex ⟨hxS, rfl⟩
  obtain ⟨l, hl_bnd, hlsum, hlen⟩ := hapery w hw_spec.1 hw_min
  have hdvd : a ∣ (x - w) :=
    (Nat.modEq_iff_dvd' hw_le_x).mp (show w ≡ x [MOD a] from hw_spec.2)
  obtain ⟨u, hu⟩ := hdvd
  have hua_le_x : u * a ≤ x := by
    rw [mul_comm]
    omega
  have h2u_le_k : 2 * u ≤ k := by
    have h2ua : 2 * u * a ≤ k * a := by nlinarith
    exact Nat.le_of_mul_le_mul_right h2ua ha_pos
  have htot : l.length + u ≤ k := by omega
  let l' := l ++ List.replicate u a
  have hl'_mem : ∀ y ∈ l', y ∈ A := by
    intro y hy
    rcases List.mem_append.mp hy with h | h
    · exact (hl_bnd y h).1
    · rw [(List.mem_replicate.mp h).2]
      exact Finset.max'_mem A ⟨0, h0⟩
  have hl'_sum : l'.sum = x := by
    simp only [l', List.sum_append, List.sum_replicate, smul_eq_mul, hlsum]
    rw [mul_comm u a]
    omega
  have hl'_len : l'.length ≤ k := by
    simp [l', List.length_append, List.length_replicate, htot]
  exact hl'_sum ▸ list_sum_mem_nsmul h0 k l' hl'_mem hl'_len

private lemma reflect_zero_mem {A : Finset ℕ} (h0 : 0 ∈ A) :
    0 ∈ A.image (fun x ↦ A.max' ⟨0, h0⟩ - x) :=
  Finset.mem_image.mpr ⟨A.max' ⟨0, h0⟩, Finset.max'_mem A ⟨0, h0⟩, Nat.sub_self _⟩

private lemma reflect_max_eq {A : Finset ℕ} (h0 : 0 ∈ A) :
    (A.image (fun x ↦ A.max' ⟨0, h0⟩ - x)).max' ⟨0, reflect_zero_mem h0⟩ = A.max' ⟨0, h0⟩ := by
  apply le_antisymm
  · rw [Finset.max'_le_iff (A.image (fun x ↦ A.max' ⟨0, h0⟩ - x)) ⟨0, reflect_zero_mem h0⟩]
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    exact Nat.sub_le _ _
  · exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨0, h0, Nat.sub_zero _⟩)

private lemma reflect_gcd_eq_one {A : Finset ℕ} (h0 : 0 ∈ A) (hgcd : A.gcd id = 1) :
    (A.image (fun x ↦ A.max' ⟨0, h0⟩ - x)).gcd id = 1 := by
  let a := A.max' ⟨0, h0⟩
  let A' := A.image (fun x ↦ a - x)
  apply Nat.dvd_one.mp
  rw [← hgcd]
  refine Finset.dvd_gcd fun x hx ↦ ?_
  have ha_mem : a ∈ A' := Finset.mem_image.mpr ⟨0, h0, Nat.sub_zero a⟩
  have hax_mem : a - x ∈ A' := Finset.mem_image.mpr ⟨x, hx, rfl⟩
  have hd_a : A'.gcd id ∣ a := Finset.gcd_dvd ha_mem
  have hd_ax : A'.gcd id ∣ a - x := Finset.gcd_dvd hax_mem
  have hx_le : x ≤ a := Finset.le_max' A x hx
  exact (Nat.dvd_sub_iff_right hx_le hd_a).mp hd_ax

private lemma nsmul_reflect_le {A : Finset ℕ} (h0 : 0 ∈ A) (k u : ℕ)
    (hu : u ∈ k • A.image (fun y ↦ A.max' ⟨0, h0⟩ - y)) : u ≤ k * A.max' ⟨0, h0⟩ := by
  let a := A.max' ⟨0, h0⟩
  induction k generalizing u with
  | zero =>
    rw [zero_nsmul, mem_zero] at hu
    simp [hu]
  | succ k ih =>
    rw [succ_nsmul, mem_add] at hu
    obtain ⟨p, hp, q, hq, rfl⟩ := hu
    obtain ⟨q₀, _, rfl⟩ := Finset.mem_image.mp hq
    have hp_le := ih p hp
    have hq_le : a - q₀ ≤ a := Nat.sub_le a q₀
    rw [add_mul, one_mul]
    exact Nat.add_le_add hp_le hq_le

private lemma mem_nsmul_reflect_iff {A : Finset ℕ} (h0 : 0 ∈ A) (k x : ℕ) :
    x ∈ k • A ↔ ∃ _ : x ≤ k * A.max' ⟨0, h0⟩,
      k * A.max' ⟨0, h0⟩ - x ∈ k • A.image (fun y ↦ A.max' ⟨0, h0⟩ - y) := by
  set a := A.max' ⟨0, h0⟩
  induction k generalizing x with
  | zero =>
    simp only [zero_nsmul, zero_mul, mem_zero]
    constructor
    · rintro rfl
      exact ⟨le_rfl, rfl⟩
    · rintro ⟨hx0, _⟩
      exact Nat.le_zero.mp hx0
  | succ k ih =>
    constructor
    · intro hx
      rw [succ_nsmul, mem_add] at hx
      obtain ⟨u, hu, y, hy, rfl⟩ := hx
      obtain ⟨huk, hu'⟩ := (ih u).mp hu
      have hy_le : y ≤ a := Finset.le_max' A y hy
      have htot : u + y ≤ (k + 1) * a := by
        rw [add_mul, one_mul]
        exact Nat.add_le_add huk hy_le
      refine ⟨htot, ?_⟩
      rw [succ_nsmul, mem_add]
      refine ⟨k * a - u, hu', a - y, Finset.mem_image.mpr ⟨y, hy, rfl⟩, ?_⟩
      have hsum : (k + 1) * a = k * a + a := by rw [add_mul, one_mul]
      omega
    · rintro ⟨hxle, hx'⟩
      rw [succ_nsmul, mem_add] at hx'
      obtain ⟨u', hu', y', hy', heq⟩ := hx'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
      have hy_le : y ≤ a := Finset.le_max' A y hy
      have hu'_le : u' ≤ k * a := nsmul_reflect_le h0 k u' hu'
      have hsum : (k + 1) * a = k * a + a := by rw [add_mul, one_mul]
      have hx_decomp : x = (k * a - u') + y := by omega
      rw [hx_decomp, succ_nsmul]
      refine add_mem_add ((ih (k * a - u')).mpr ⟨Nat.sub_le _ _, ?_⟩) hy
      rwa [Nat.sub_sub_self hu'_le]

private lemma card_ge_three_of_two_le_max {A : Finset ℕ} (h0 : 0 ∈ A) (hgcd : A.gcd id = 1)
    (ha : 2 ≤ A.max' ⟨0, h0⟩) : 3 ≤ #A := by
  let a := A.max' ⟨0, h0⟩
  have ha_mem : a ∈ A := Finset.max'_mem A ⟨0, h0⟩
  have ha_ne0 : a ≠ 0 := by omega
  have hex : ∃ y ∈ A, y ≠ 0 ∧ y ≠ a := by
    by_contra! hall
    have hsub : A ⊆ {0, a} := fun y hy ↦ by
      rcases eq_or_ne y 0 with rfl | hy0
      · simp
      · simp [hall y hy hy0]
    have hgcd_eq : A.gcd id = a := by
      apply Nat.dvd_antisymm
      · exact Finset.gcd_dvd ha_mem
      · refine Finset.dvd_gcd fun y hy ↦ ?_
        rcases Finset.mem_insert.mp (hsub hy) with rfl | hya
        · exact dvd_zero a
        · rw [Finset.mem_singleton.mp hya]
          exact dvd_rfl
    omega
  obtain ⟨y, hy, hy0, hya⟩ := hex
  have hsub : ({0, y, a} : Finset ℕ) ⊆ A := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hcard3 : #({0, y, a} : Finset ℕ) = 3 := by
    rw [card_insert_of_notMem (by simp [hy0.symm, ha_ne0.symm]),
      card_insert_of_notMem (by simp [hya]), card_singleton]
  exact hcard3 ▸ card_le_card hsub

private lemma numericalConductor_ne_one (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    S.numericalConductor ≠ 1 := by
  intro hc
  have h1 : 1 ∈ S := AddSubmonoid.mem_of_numericalConductor_le hS (by omega)
  have htop : S = ⊤ := top_unique fun n _ ↦ by
    simpa only [smul_eq_mul, mul_one] using S.nsmul_mem h1 n
  have hc0 : S.numericalConductor = 0 := (AddSubmonoid.numericalConductor_eq_zero_iff hS).mpr htop
  omega

end Helpers

/-! ### Nathanson's sumset structure theorem -/

section NathansonStructure

/-- **Nathanson's sumset structure theorem (`ℕ` form)**: for any finite set `A ⊆ ℕ` with
`0 ∈ A` and `A.gcd id = 1`, setting `a := A.max' ⟨0, h0⟩` and `n := #A - 1`, there exist
`b, c : ℕ` and fringes `B, C : Finset ℕ` with `(b = 0 ∧ B = ∅) ∨ (2 ≤ b ∧ B ⊆ Icc 0 (b - 2))`
and `(c = 0 ∧ C = ∅) ∨ (2 ≤ c ∧ C ⊆ Icc 0 (c - 2))` such that for all `k ≥ a ^ 2 * n`,
`b + c ≤ k * a` and `k • A = B ∪ Icc b (k * a - c) ∪ C.image (fun x ↦ k * a - x)`. -/
theorem exists_nathanson_sumset_decomp_nat {A : Finset ℕ} (h0 : 0 ∈ A) (hgcd : A.gcd id = 1) :
    let a : ℕ := A.max' ⟨0, h0⟩
    let n : ℕ := #A - 1
    ∃ (b c : ℕ) (B C : Finset ℕ),
      ((b = 0 ∧ B = ∅) ∨ (2 ≤ b ∧ B ⊆ Icc 0 (b - 2))) ∧
      ((c = 0 ∧ C = ∅) ∨ (2 ≤ c ∧ C ⊆ Icc 0 (c - 2))) ∧
      (∀ x ∈ C, x < c) ∧ (∀ x ∈ B, x < b) ∧
      ∀ k : ℕ, a ^ 2 * n ≤ k →
        b + c ≤ k * a ∧
        k • A = B ∪ Icc b (k * a - c) ∪ C.image (fun x ↦ k * a - x) := by
  set a : ℕ := A.max' ⟨0, h0⟩
  set n : ℕ := #A - 1
  have ha_def : A.max' ⟨0, h0⟩ = a := rfl
  let A' : Finset ℕ := A.image (fun x ↦ a - x)
  have h0' : 0 ∈ A' := reflect_zero_mem h0
  have hgcd' : A'.gcd id = 1 := reflect_gcd_eq_one h0 hgcd
  have ha' : A'.max' ⟨0, h0'⟩ = a := reflect_max_eq h0
  let S := AddSubmonoid.closure (A : Set ℕ)
  let S' := AddSubmonoid.closure (A' : Set ℕ)
  have hS : S.IsNumericalSemigroup :=
    (AddSubmonoid.isNumericalSemigroup_closure_iff (A : Set ℕ)).mpr
      (by rw [← gcd_id_eq_setGcd, hgcd])
  have hS' : S'.IsNumericalSemigroup :=
    (AddSubmonoid.isNumericalSemigroup_closure_iff (A' : Set ℕ)).mpr
      (by rw [← gcd_id_eq_setGcd, hgcd'])
  let b := S.numericalConductor
  let c := S'.numericalConductor
  have hb_ne1 : b ≠ 1 := numericalConductor_ne_one S hS
  have hc_ne1 : c ≠ 1 := numericalConductor_ne_one S' hS'
  classical
  let B : Finset ℕ := (Finset.range b).filter (· ∈ S)
  let C : Finset ℕ := (Finset.range c).filter (· ∈ S')
  refine ⟨b, c, B, C, ?_, ?_, ?_, ?_, fun k hk ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos b with hb0 | hb_pos
    · exact Or.inl ⟨hb0, by simp [B, hb0]⟩
    · have hb2 : 2 ≤ b := by omega
      refine Or.inr ⟨hb2, fun x hx ↦ ?_⟩
      have hx_range : x < b := (mem_range.mp (mem_filter.mp hx).1)
      have hxS : x ∈ S := (mem_filter.mp hx).2
      have hb1_notMem : b - 1 ∉ S := by
        have htop : S ≠ ⊤ := fun h ↦ by
          have : b = 0 := (AddSubmonoid.numericalConductor_eq_zero_iff hS).mpr h
          omega
        have hfrob := AddSubmonoid.numericalFrobenius_toNat_notMem hS htop
        have hadd1 := S.numericalFrobenius_add_one
        change S.numericalFrobenius + 1 = (b : ℤ) at hadd1
        have hnn := AddSubmonoid.numericalFrobenius_nonneg hS htop
        have heq : S.numericalFrobenius.toNat = b - 1 := by omega
        exact heq ▸ hfrob
      have hx_ne : x ≠ b - 1 := fun h ↦ hb1_notMem (h ▸ hxS)
      exact mem_Icc.mpr ⟨Nat.zero_le x, by omega⟩
  · rcases Nat.eq_zero_or_pos c with hc0 | hc_pos
    · exact Or.inl ⟨hc0, by simp [C, hc0]⟩
    · have hc2 : 2 ≤ c := by omega
      refine Or.inr ⟨hc2, fun x hx ↦ ?_⟩
      have hx_range : x < c := (mem_range.mp (mem_filter.mp hx).1)
      have hxS' : x ∈ S' := (mem_filter.mp hx).2
      have hc1_notMem : c - 1 ∉ S' := by
        have htop' : S' ≠ ⊤ := fun h ↦ by
          have : c = 0 := (AddSubmonoid.numericalConductor_eq_zero_iff hS').mpr h
          omega
        have hfrob := AddSubmonoid.numericalFrobenius_toNat_notMem hS' htop'
        have hadd1 := S'.numericalFrobenius_add_one
        change S'.numericalFrobenius + 1 = (c : ℤ) at hadd1
        have hnn := AddSubmonoid.numericalFrobenius_nonneg hS' htop'
        have heq : S'.numericalFrobenius.toNat = c - 1 := by omega
        exact heq ▸ hfrob
      have hx_ne : x ≠ c - 1 := fun h ↦ hc1_notMem (h ▸ hxS')
      exact mem_Icc.mpr ⟨Nat.zero_le x, by omega⟩
  · exact fun x hx ↦ mem_range.mp (mem_filter.mp hx).1
  · exact fun x hx ↦ mem_range.mp (mem_filter.mp hx).1
  · have ha_pos : 1 ≤ a := (apery_rep_bound h0 hgcd).1
    have hb_le : b ≤ (a - 1) ^ 2 := conductor_le_sq_sub_one h0 hgcd
    have hc_le : c ≤ (a - 1) ^ 2 := by
      simpa only [ha'] using conductor_le_sq_sub_one h0' hgcd'
    have hn_pos : 1 ≤ n := by
      have hcard2 : 2 ≤ #A := by
        rcases eq_or_ne a 1 with ha1 | ha_ne1
        · have h1A : 1 ∈ A := ha1 ▸ Finset.max'_mem A ⟨0, h0⟩
          have hsub : ({0, 1} : Finset ℕ) ⊆ A := by
            intro z hz
            rcases mem_insert.mp hz with rfl | hz1
            · exact h0
            · exact (mem_singleton.mp hz1) ▸ h1A
          simpa using card_le_card hsub
        · have := card_ge_three_of_two_le_max h0 hgcd (by omega)
          omega
      omega
    have hk_ge_sq : (a - 1) ^ 2 ≤ k := by
      calc (a - 1) ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left (Nat.sub_le a 1) 2
        _ ≤ a ^ 2 * n := Nat.le_mul_of_pos_right _ hn_pos
        _ ≤ k := hk
    have hk_ge_2a : 2 * (a - 1) ≤ k := by
      rcases eq_or_ne a 1 with ha1 | ha_ne1
      · simp [ha1]
      · have hcard3 := card_ge_three_of_two_le_max h0 hgcd (by omega)
        have hn2 : 2 ≤ n := by omega
        have ha2 : 2 ≤ a := by omega
        have h2a_sq : 2 * (a - 1) ≤ a ^ 2 * n := by
          zify [ha_pos]
          nlinarith
        exact h2a_sq.trans hk
    have hbc_le : b + c ≤ k * a := by
      rcases eq_or_ne a 1 with ha1 | ha_ne1
      · simp [ha1] at hb_le hc_le
        omega
      · have hcard3 := card_ge_three_of_two_le_max h0 hgcd (by omega)
        have hn2 : 2 ≤ n := by omega
        have ha2 : 2 ≤ a := by omega
        nlinarith
    refine ⟨hbc_le, ?_⟩
    ext x
    simp only [mem_union, mem_Icc, mem_image, mem_filter, mem_range, B, C]
    constructor
    · intro hx
      have hxS : x ∈ S := nsmul_mem_addSubmonoid_closure hx
      obtain ⟨hx_le, hx'⟩ := (mem_nsmul_reflect_iff h0 k x).mp hx
      change x ≤ k * a at hx_le
      change k * a - x ∈ k • A.image (fun y ↦ a - y) at hx'
      have hx'S : k * a - x ∈ S' := nsmul_mem_addSubmonoid_closure hx'
      by_cases hxb : x < b
      · exact Or.inl (Or.inl ⟨hxb, hxS⟩)
      · by_cases hxc : x ≤ k * a - c
        · exact Or.inl (Or.inr ⟨by omega, hxc⟩)
        · right
          exact ⟨k * a - x, ⟨by omega, hx'S⟩, by omega⟩
    · rintro ((⟨hxb, hxS⟩ | ⟨hbx, hxc⟩) | ⟨y, ⟨hyc, hyS'⟩, rfl⟩)
      · exact mem_nsmul_of_mem_closure_of_le h0 hxS ((hxb.le.trans hb_le).trans hk_ge_sq)
      · by_cases hhalf : 2 * x ≤ k * a
        · exact mem_nsmul_of_conductor_le_of_two_mul_le h0 hgcd hbx hhalf hk_ge_2a
        · have hx_le : x ≤ k * a := by omega
          refine (mem_nsmul_reflect_iff h0 k x).mpr ⟨hx_le, ?_⟩
          have hhalf' : 2 * (k * a - x) ≤ k * A'.max' ⟨0, h0'⟩ := by
            rw [ha']
            omega
          have hcx' : c ≤ k * a - x := by omega
          have hk2a' : 2 * (A'.max' ⟨0, h0'⟩ - 1) ≤ k := by rwa [ha']
          exact mem_nsmul_of_conductor_le_of_two_mul_le h0' hgcd' hcx' hhalf' hk2a'
      · have hy_le_ka : y ≤ k * a := by omega
        refine (mem_nsmul_reflect_iff h0 k (k * a - y)).mpr ⟨Nat.sub_le _ _, ?_⟩
        rw [Nat.sub_sub_self hy_le_ka]
        exact mem_nsmul_of_mem_closure_of_le h0' hyS' ((hyc.le.trans hc_le).trans hk_ge_sq)

/-- **Nathanson's sumset structure theorem (`ℤ` form)**: for any finite set `A ⊆ ℕ` with `0 ∈ A`
and `A.gcd id = 1`, setting `a := A.max' ⟨0, h0⟩` and `n := #A - 1`, there exist `b, c : ℕ` and
subsets `B ⊆ Finset.Icc 0 ((b : ℤ) - 2)` and `C ⊆ Finset.Icc 0 ((c : ℤ) - 2)` such that
`(k • A).image (Nat.cast : ℕ → ℤ) = B ∪ Finset.Icc (b : ℤ) (k * a - c) ∪
C.image (fun x ↦ (k * a : ℤ) - x)` for every `k ≥ a ^ 2 * n`. -/
theorem exists_nathanson_sumset_decomp {A : Finset ℕ} (h0 : 0 ∈ A) (hgcd : A.gcd id = 1) :
    let a : ℕ := A.max' ⟨0, h0⟩
    let n : ℕ := #A - 1
    ∃ (b c : ℕ) (B C : Finset ℤ),
      B ⊆ Finset.Icc 0 ((b : ℤ) - 2) ∧
      C ⊆ Finset.Icc 0 ((c : ℤ) - 2) ∧
      ∀ k : ℕ, a ^ 2 * n ≤ k →
        (k • A).image (Nat.cast : ℕ → ℤ) =
          B ∪ Finset.Icc (b : ℤ) (((k * a : ℕ) : ℤ) - (c : ℤ)) ∪
            C.image (fun x ↦ (((k * a : ℕ) : ℤ) - x)) := by
  set a : ℕ := A.max' ⟨0, h0⟩
  set n : ℕ := #A - 1
  obtain ⟨b, c, B₀, C₀, hB₀, hC₀, hC₀_lt, _, hmain⟩ :=
    exists_nathanson_sumset_decomp_nat h0 hgcd
  refine ⟨b, c, B₀.image (Nat.cast : ℕ → ℤ), C₀.image (Nat.cast : ℕ → ℤ), ?_, ?_, fun k hk ↦ ?_⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    rcases hB₀ with ⟨hb0, hBe⟩ | ⟨hb2, hBsub⟩
    · simp [hBe] at hx
    · have hle := (mem_Icc.mp (hBsub hx)).2
      rw [mem_Icc]
      omega
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    rcases hC₀ with ⟨hc0, hCe⟩ | ⟨hc2, hCsub⟩
    · simp [hCe] at hx
    · have hle := (mem_Icc.mp (hCsub hx)).2
      rw [mem_Icc]
      omega
  · obtain ⟨hbc_le, heq⟩ := hmain k hk
    change b + c ≤ k * a at hbc_le
    change k • A = B₀ ∪ Icc b (k * a - c) ∪ C₀.image (fun x ↦ k * a - x) at heq
    ext z
    simp only [mem_union, mem_image, mem_Icc]
    constructor
    · rintro ⟨m, hm, rfl⟩
      rw [heq, mem_union, mem_union, mem_Icc, mem_image] at hm
      rcases hm with (hmB | ⟨hbm, hmc⟩) | ⟨y, hy, rfl⟩
      · exact Or.inl (Or.inl ⟨m, hmB, rfl⟩)
      · exact Or.inl (Or.inr ⟨by omega, by omega⟩)
      · refine Or.inr ⟨(y : ℤ), ⟨y, hy, rfl⟩, ?_⟩
        have hyc : y < c := hC₀_lt y hy
        have hyka : y ≤ k * a := by omega
        omega
    · rintro ((⟨m, hmB, rfl⟩ | ⟨hbz, hzc⟩) | ⟨w, ⟨y, hyC, rfl⟩, rfl⟩)
      · refine ⟨m, ?_, rfl⟩
        rw [heq]
        exact mem_union_left _ (mem_union_left _ hmB)
      · have hz0 : 0 ≤ z := by omega
        refine ⟨z.toNat, ?_, Int.toNat_of_nonneg hz0⟩
        rw [heq]
        refine mem_union_left _ (mem_union_right _ (mem_Icc.mpr ⟨by omega, by omega⟩))
      · have hyc : y < c := hC₀_lt y hyC
        have hyka : y ≤ k * a := by omega
        refine ⟨k * a - y, ?_, by omega⟩
        rw [heq]
        exact mem_union_right _ (mem_image.mpr ⟨y, hyC, rfl⟩)

/-- **Asymptotic sumset stabilization on `ℕ`**: for every finite set `A : Finset ℕ` containing `0`,
there exists `k₀ : ℕ` such that `(k + 1) • A = k • A + {0, A.max' ⟨0, h0⟩}` for all `k ≥ k₀`. -/
theorem eventually_succ_nsmul_eq_add_pair_max_nat {A : Finset ℕ} (h0 : 0 ∈ A) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, (k + 1) • A = k • A + {0, A.max' ⟨0, h0⟩} := by
  set a : ℕ := A.max' ⟨0, h0⟩
  have ha_def : A.max' ⟨0, h0⟩ = a := rfl
  rcases Nat.eq_zero_or_pos a with ha0 | ha_pos
  · refine ⟨0, fun k _ ↦ ?_⟩
    have hA0 : A = {0} := by
      ext x
      simp only [mem_singleton]
      exact ⟨fun hx ↦ Nat.le_zero.mp (ha0 ▸ Finset.le_max' A x hx), fun hx ↦ hx ▸ h0⟩
    have hnsmul0 : ∀ m : ℕ, m • ({0} : Finset ℕ) = {0} := by
      intro m
      induction m with
      | zero =>
        rw [zero_nsmul]
        ext z
        simp [mem_zero]
      | succ m ih =>
        rw [succ_nsmul, ih]
        ext z
        simp
    change (k + 1) • A = k • A + {0, a}
    rw [ha0, hA0, hnsmul0 (k + 1), hnsmul0 k]
    ext y
    simp
  · set q : ℕ := A.gcd id
    have hq_def : A.gcd id = q := rfl
    have hq_pos : 0 < q := by
      rw [Nat.pos_iff_ne_zero, ← hq_def, Finset.gcd_ne_zero_iff]
      exact ⟨a, Finset.max'_mem A ⟨0, h0⟩, ha_pos.ne'⟩
    let Ahat : Finset ℕ := A.image (· / q)
    have h0hat : 0 ∈ Ahat := Finset.mem_image.mpr ⟨0, h0, Nat.zero_div q⟩
    have hgcd_hat : Ahat.gcd id = 1 := by
      rw [Finset.gcd_image]
      refine Finset.extract_gcd' id (· / q) ⟨a, Finset.max'_mem A ⟨0, h0⟩, ha_pos.ne'⟩ ?_
      intro y hy
      exact (Nat.mul_div_cancel' (hq_def ▸ Finset.gcd_dvd hy)).symm
    set ahat : ℕ := Ahat.max' ⟨0, h0hat⟩
    have hahat_def : Ahat.max' ⟨0, h0hat⟩ = ahat := rfl
    have hahat_pos : 0 < ahat := (apery_rep_bound h0hat hgcd_hat).1
    have ha_eq : a = q * ahat := by
      have ha_dvd : q ∣ a := hq_def ▸ Finset.gcd_dvd (Finset.max'_mem A ⟨0, h0⟩)
      apply le_antisymm
      · have ha_div_mem : a / q ∈ Ahat :=
          Finset.mem_image.mpr ⟨a, Finset.max'_mem A ⟨0, h0⟩, rfl⟩
        have hle := Finset.le_max' Ahat (a / q) ha_div_mem
        calc a = q * (a / q) := (Nat.mul_div_cancel' ha_dvd).symm
          _ ≤ q * ahat := Nat.mul_le_mul_left q hle
      · obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp (Finset.max'_mem Ahat ⟨0, h0hat⟩)
        have hyle : y ≤ a := Finset.le_max' A y hy
        have hqy : q * ahat = y := by
          calc q * ahat = q * (y / q) := by rw [← hahat_def, hy_eq]
            _ = y := Nat.mul_div_cancel' (hq_def ▸ Finset.gcd_dvd hy)
        exact hqy ▸ hyle
    have hA_eq : A = Ahat.image (q * ·) := by
      ext y
      simp only [Ahat, mem_image]
      constructor
      · intro hy
        exact ⟨y / q, ⟨y, hy, rfl⟩, Nat.mul_div_cancel' (hq_def ▸ Finset.gcd_dvd hy)⟩
      · rintro ⟨z, ⟨y₀, hy₀, rfl⟩, rfl⟩
        rwa [Nat.mul_div_cancel' (hq_def ▸ Finset.gcd_dvd hy₀)]
    have hnsmul_eq : ∀ k : ℕ, k • A = (k • Ahat).image (q * ·) := by
      intro k
      rw [hA_eq]
      change k • (Ahat.image (AddMonoidHom.mulLeft q)) = (k • Ahat).image (AddMonoidHom.mulLeft q)
      induction k with
      | zero =>
        rw [zero_nsmul, zero_nsmul]
        ext z
        simp
      | succ k ih => rw [succ_nsmul, succ_nsmul, ih, Finset.image_add]
    obtain ⟨b, c, B, C, _, _, hC_lt, hB_lt, hmain⟩ :=
      exists_nathanson_sumset_decomp_nat h0hat hgcd_hat
    let k₀ : ℕ := max (ahat ^ 2 * (#Ahat - 1)) (b + c + 2)
    refine ⟨k₀, fun k hk ↦ ?_⟩
    have hk1 : ahat ^ 2 * (#Ahat - 1) ≤ k := (le_max_left _ _).trans hk
    have hk2 : ahat ^ 2 * (#Ahat - 1) ≤ k + 1 := hk1.trans (Nat.le_succ k)
    have hbc_bnd : b + c + 2 ≤ k := (le_max_right _ _).trans hk
    have hstab_hat : (k + 1) • Ahat = k • Ahat + {0, ahat} := by
      apply subset_antisymm
      · intro x hx
        obtain ⟨hbc_k, heq_k⟩ := hmain k (by simpa only [hahat_def] using hk1)
        obtain ⟨hbc_k1, heq_k1⟩ := hmain (k + 1) (by simpa only [hahat_def] using hk2)
        rw [hahat_def] at hbc_k hbc_k1 heq_k heq_k1
        rw [heq_k1, mem_union, mem_union, mem_Icc, mem_image] at hx
        have hsub_k : k • Ahat ⊆ k • Ahat + {0, ahat} := fun y hy ↦
          mem_add.mpr ⟨y, hy, 0, by simp, add_zero y⟩
        by_cases hx_hi : x ≤ k * ahat - c
        · refine hsub_k ?_
          rw [heq_k, mem_union, mem_union, mem_Icc]
          rcases hx with (hxB | ⟨hbx, _⟩) | ⟨y, hyC, rfl⟩
          · exact Or.inl (Or.inl hxB)
          · exact Or.inl (Or.inr ⟨hbx, hx_hi⟩)
          · have hyc : y < c := hC_lt y hyC
            exfalso
            have hk_pos : 1 ≤ k := by omega
            have ha1 : 1 ≤ ahat := hahat_pos
            have hk_mul : ahat ≤ k * ahat := Nat.le_mul_of_pos_left ahat hk_pos
            have hadd : (k + 1) * ahat = k * ahat + ahat := by rw [add_mul, one_mul]
            omega
        · have hx_ge : k * ahat - c < x := Nat.lt_of_not_ge hx_hi
          have h1_le_ahat : 1 ≤ ahat := hahat_pos
          have hk_ge_2 : 2 ≤ k := by omega
          have hkm1_le : k - 1 ≤ (k - 1) * ahat := Nat.le_mul_of_pos_right (k - 1) h1_le_ahat
          have h_km1 : (k - 1) * ahat + ahat = k * ahat := by
            have hk1' : (k - 1) + 1 = k := by omega
            calc (k - 1) * ahat + ahat = (k - 1 + 1) * ahat := by rw [add_mul, one_mul]
              _ = k * ahat := by rw [hk1']
          have hx_ge_a : ahat ≤ x := by omega
          have hx_sub_ge_b : b ≤ x - ahat := by omega
          have hx_sub_le : x - ahat ≤ k * ahat := by
            rcases hx with (hxB | ⟨_, hx_le⟩) | ⟨y, _, rfl⟩
            · exfalso
              have := hB_lt x hxB
              omega
            · rw [add_mul, one_mul] at hx_le
              omega
            · rw [add_mul, one_mul]
              omega
          have hx_sub_mem : x - ahat ∈ k • Ahat := by
            rw [heq_k, mem_union, mem_union, mem_Icc, mem_image]
            by_cases hsub_c : x - ahat ≤ k * ahat - c
            · exact Or.inl (Or.inr ⟨hx_sub_ge_b, hsub_c⟩)
            · have hy_mem_C : k * ahat - (x - ahat) ∈ C := by
                rcases hx with (hxB | ⟨_, hxc⟩) | ⟨y, hyC, hy_eq⟩
                · exfalso
                  have := hB_lt x hxB
                  omega
                · exfalso
                  rw [add_mul, one_mul] at hxc
                  omega
                · have hyc : y < c := hC_lt y hyC
                  have hmatch : k * ahat - (x - ahat) = y := by
                    rw [← hy_eq, add_mul, one_mul]
                    omega
                  rwa [hmatch]
              exact Or.inr ⟨k * ahat - (x - ahat), hy_mem_C, by omega⟩
          exact mem_add.mpr ⟨x - ahat, hx_sub_mem, ahat, by simp, Nat.sub_add_cancel hx_ge_a⟩
      · rw [succ_nsmul]
        exact add_subset_add_left (fun z hz ↦ by
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact h0hat
          · exact Finset.max'_mem Ahat ⟨0, h0hat⟩)
    calc (k + 1) • A = ((k + 1) • Ahat).image (q * ·) := hnsmul_eq (k + 1)
      _ = (k • Ahat + {0, ahat}).image (q * ·) := by rw [hstab_hat]
      _ = (k • Ahat).image (AddMonoidHom.mulLeft q) +
            ({0, ahat} : Finset ℕ).image (AddMonoidHom.mulLeft q) := by
          simpa using (Finset.image_add (AddMonoidHom.mulLeft q)
            (s := k • Ahat) (t := {0, ahat}))
      _ = k • A + {0, A.max' ⟨0, h0⟩} := by
        rw [hnsmul_eq k, ha_def]
        congr 1
        ext z
        simp [ha_eq]

end NathansonStructure

end Finset

namespace ReducedFinAddPowerMonoid

/-- Carrier form of Nathanson's sumset structure theorem on `ReducedFinAddPowerMonoid ℕ`. -/
theorem exists_nathanson_sumset_decomp {A : ReducedFinAddPowerMonoid ℕ}
    (hgcd : Nat.setGcd (A : Set ℕ) = 1) :
    let Af := A.coe_finite.toFinset
    have h0 : 0 ∈ Af := A.coe_finite.mem_toFinset.mpr A.zero_mem
    let a : ℕ := Af.max' ⟨0, h0⟩
    let n : ℕ := Af.card - 1
    ∃ (b c : ℕ) (B C : Finset ℤ),
      B ⊆ Finset.Icc 0 ((b : ℤ) - 2) ∧
      C ⊆ Finset.Icc 0 ((c : ℤ) - 2) ∧
      ∀ k : ℕ, a ^ 2 * n ≤ k →
        ((k • A : ReducedFinAddPowerMonoid ℕ) : Set ℕ) =
          {m : ℕ | (m : ℤ) ∈ B ∪ Finset.Icc (b : ℤ) (((k * a : ℕ) : ℤ) - (c : ℤ)) ∪
            C.image (fun x ↦ (((k * a : ℕ) : ℤ) - x))} := by
  classical
  intro Af h0 a n
  have hgcd' : Af.gcd id = 1 := by
    rw [Finset.gcd_id_eq_setGcd]
    simpa only [Af, Set.Finite.coe_toFinset] using hgcd
  obtain ⟨b, c, B, C, hB, hC, hmain⟩ := Finset.exists_nathanson_sumset_decomp h0 hgcd'
  have hcoe_kA :
      ∀ m : ℕ, ((m • A : ReducedFinAddPowerMonoid ℕ) : Set ℕ) = ((m • Af : Finset ℕ) : Set ℕ) := by
    intro m
    rw [coe_nsmul]
    induction m with
    | zero => simp [Af]
    | succ m ih =>
      rw [succ_nsmul, succ_nsmul, Finset.coe_add, ih]
      simp [Af]
  refine ⟨b, c, B, C, hB, hC, fun k hk ↦ ?_⟩
  ext m
  have hm_mem : m ∈ ((k • A : ReducedFinAddPowerMonoid ℕ) : Set ℕ) ↔ m ∈ k • Af := by
    rw [hcoe_kA k, Finset.mem_coe]
  rw [hm_mem, Set.mem_ofPred_eq, ← hmain k hk]
  simp only [Finset.mem_image, Nat.cast_inj, exists_eq_right]

end ReducedFinAddPowerMonoid

namespace Finset

/-! ### Non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness: `A = {0, 2, 3}` satisfies `0 ∈ A` and `A.gcd id = 1`, hence admits
Nathanson's sumset decomposition for `k ≥ 18`. -/
theorem exists_nathanson_sumset_decomp_two_three :
    let A : Finset ℕ := {0, 2, 3}
    ∃ h0 : 0 ∈ A, A.gcd id = 1 ∧
      ∃ (b c : ℕ) (B C : Finset ℤ),
        B ⊆ Finset.Icc 0 ((b : ℤ) - 2) ∧
        C ⊆ Finset.Icc 0 ((c : ℤ) - 2) ∧
        ∀ k : ℕ, (A.max' ⟨0, h0⟩) ^ 2 * (A.card - 1) ≤ k →
          (k • A).image (Nat.cast : ℕ → ℤ) =
            B ∪ Finset.Icc (b : ℤ) (((k * A.max' ⟨0, h0⟩ : ℕ) : ℤ) - (c : ℤ)) ∪
              C.image (fun x ↦ (((k * A.max' ⟨0, h0⟩ : ℕ) : ℤ) - x)) := by
  refine ⟨by decide, by decide, ?_⟩
  exact exists_nathanson_sumset_decomp (A := {0, 2, 3}) (by decide) (by decide)

private lemma even_of_mem_nsmul_zero_two (k m : ℕ) (hm : m ∈ k • ({0, 2} : Finset ℕ)) :
    2 ∣ m := by
  induction k generalizing m with
  | zero =>
    rw [zero_nsmul, mem_zero] at hm
    simp [hm]
  | succ k ih =>
    rw [succ_nsmul, mem_add] at hm
    obtain ⟨u, hu, v, hv, rfl⟩ := hm
    have h2u : 2 ∣ u := ih u hu
    have h2v : 2 ∣ v := by
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl <;> decide
    exact dvd_add h2u h2v

/-- Sharpness witness: the condition `A.gcd id = 1` cannot be omitted in Nathanson's structure
theorem; for `A = {0, 2}`, `k • A` consists solely of even integers and never contains a discrete
interval of length `≥ 2`. -/
theorem not_exists_nathanson_sumset_decomp_even :
    ¬ ∃ (b c : ℕ) (B C : Finset ℤ),
      B ⊆ Finset.Icc 0 ((b : ℤ) - 2) ∧
      C ⊆ Finset.Icc 0 ((c : ℤ) - 2) ∧
      ∀ k : ℕ, 4 ≤ k →
        (k • ({0, 2} : Finset ℕ)).image (Nat.cast : ℕ → ℤ) =
          B ∪ Finset.Icc (b : ℤ) (((k * 2 : ℕ) : ℤ) - (c : ℤ)) ∪
            C.image (fun x ↦ (((k * 2 : ℕ) : ℤ) - x)) := by
  rintro ⟨b, c, B, C, _, _, hmain⟩
  let k : ℕ := max 4 (b + c + 2)
  have hk4 : 4 ≤ k := le_max_left _ _
  have hbc : b + c + 2 ≤ k := le_max_right _ _
  have h1 : ((b : ℤ) + 1) ∈
      B ∪ Finset.Icc (b : ℤ) (((k * 2 : ℕ) : ℤ) - (c : ℤ)) ∪
        C.image (fun x ↦ (((k * 2 : ℕ) : ℤ) - x)) := by
    refine mem_union_left _ (mem_union_right _ (mem_Icc.mpr ⟨by omega, ?_⟩))
    change (b : ℤ) + 1 ≤ ((k * 2 : ℕ) : ℤ) - (c : ℤ)
    omega
  have h2 : ((b : ℤ) + 2) ∈
      B ∪ Finset.Icc (b : ℤ) (((k * 2 : ℕ) : ℤ) - (c : ℤ)) ∪
        C.image (fun x ↦ (((k * 2 : ℕ) : ℤ) - x)) := by
    refine mem_union_left _ (mem_union_right _ (mem_Icc.mpr ⟨by omega, ?_⟩))
    change (b : ℤ) + 2 ≤ ((k * 2 : ℕ) : ℤ) - (c : ℤ)
    omega
  rw [← hmain k hk4] at h1 h2
  obtain ⟨m₁, hm₁, hzm₁⟩ := mem_image.mp h1
  obtain ⟨m₂, hm₂, hzm₂⟩ := mem_image.mp h2
  have h2_1 := even_of_mem_nsmul_zero_two k m₁ hm₁
  have h2_2 := even_of_mem_nsmul_zero_two k m₂ hm₂
  omega

end Finset
