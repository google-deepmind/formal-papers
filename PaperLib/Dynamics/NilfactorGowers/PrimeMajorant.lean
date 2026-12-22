module

public import PaperLib.Dynamics.NilfactorGowers.HypergraphTransference
public import PaperLib.Dynamics.NilfactorGowers.PrimeCorrelation

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Linear Forms Condition for the Goldston–Yıldırım Majorant

This module lifts the fixed-box, fixed-wraparound Goldston–Yıldırım correlation theorem
(`abs_boxAvg_gyMajorantInt_sub_one_le`) to the full `ZMod N` generalized linear forms condition
(`HasGenLinearFormsCond`) for `gyMajorant (16 * T + 4) W N R b`.

## Main declaration

* `Dynamics.hasGenLinearFormsCond_gyMajorant`: for any `D, T, L` and `η > 0`, choosing `w ≥ w₀`
  and `W` divisible by all primes `≤ w`, for all sufficiently large `R` and `N ≥ R ^ (4 * T + 2)`
  and `b ≥ 1` coprime to `W`, the normalized Goldston–Yıldırım sieve majorant
  `gyMajorant (16 * T + 4) W N R b` satisfies `HasGenLinearFormsCond D T L η`.
-/

@[expose] public section

namespace Dynamics

open Finset
open scoped BigOperators

/-! ### Section 1: Integer Wraparound and Lattice-Box Arithmetic -/

private lemma zmod_intCast_val_eq_emod {N : ℕ} [NeZero N] (z : ℤ) :
    ((z : ZMod N).val : ℤ) = z % (N : ℤ) := by
  have hNpos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr (NeZero.pos N)
  have hnn : 0 ≤ z % (N : ℤ) := Int.emod_nonneg z hNpos.ne'
  have hlt : z % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos z hNpos
  let r : ℕ := (z % (N : ℤ)).toNat
  have hr_eq : (r : ℤ) = z % (N : ℤ) := Int.toNat_of_nonneg hnn
  have hr_lt : r < N := by omega
  have hcast : (z : ZMod N) = (r : ZMod N) := by
    have hdiv : (N : ℤ) * (z / (N : ℤ)) + z % (N : ℤ) = z := Int.mul_ediv_add_emod z (N : ℤ)
    calc (z : ZMod N)
        = (((N : ℤ) * (z / (N : ℤ)) + z % (N : ℤ) : ℤ) : ZMod N) := by rw [hdiv]
      _ = ((N : ℕ) : ZMod N) * ((z / (N : ℤ) : ℤ) : ZMod N) + ((r : ℤ) : ZMod N) := by
          rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, hr_eq]
      _ = (r : ZMod N) := by rw [ZMod.natCast_self, zero_mul, zero_add, Int.cast_natCast]
  rw [hcast, ZMod.val_natCast_of_lt hr_lt, hr_eq]

private lemma gyMajorant_intCast_eq {m W N R b : ℕ} [NeZero N]
    (hm : 1 ≤ m) (hR : 2 ≤ R) (hb : 1 ≤ b) (z : ℤ) :
    gyMajorant m W N R b (z : ZMod N) =
      gyMajorantInt m W R ((W : ℤ) * z + (b : ℤ) - (W : ℤ) * (N : ℤ) * (z / (N : ℤ))) := by
  rw [gyMajorant_eq_gyMajorantInt hm hR hb]
  congr 1
  push_cast
  rw [zmod_intCast_val_eq_emod z]
  have hdiv : (N : ℤ) * (z / (N : ℤ)) + z % (N : ℤ) = z := Int.mul_ediv_add_emod z (N : ℤ)
  nlinarith

private lemma sum_zmod_eq_sum_latticeBox {D N : ℕ} [NeZero N] (F : (Fin D → ZMod N) → ℝ) :
    ∑ x : Fin D → ZMod N, F x =
      ∑ v ∈ latticeBox (fun _ : Fin D ↦ 0) N, F (fun a ↦ (v a : ZMod N)) := by
  refine Finset.sum_bij (fun x _ ↦ fun a ↦ (x a).val) ?_ ?_ ?_ ?_
  · intro x _
    rw [mem_latticeBox]
    intro a
    rw [zero_add]
    exact ⟨Nat.zero_le _, ZMod.val_lt (x a)⟩
  · intro x _ y _ hxy
    ext a
    have ha : (x a).val = (y a).val := congrFun hxy a
    rw [← ZMod.natCast_zmod_val (x a), ← ZMod.natCast_zmod_val (y a), ha]
  · intro v hv
    rw [mem_latticeBox] at hv
    refine ⟨fun a ↦ (v a : ZMod N), Finset.mem_univ _, ?_⟩
    ext a
    have hva : v a < N := by simpa using (hv a).2
    exact ZMod.val_natCast_of_lt hva
  · intro x _
    congr 1
    ext a
    exact (ZMod.natCast_zmod_val (x a)).symm

private lemma succ_pow_sub_pow_le {Q : ℕ} (hQ : 1 ≤ Q) :
    ∀ D : ℕ, (Q + 1) ^ D - Q ^ D ≤ D * 2 ^ D * Q ^ (D - 1)
  | 0 => by simp
  | 1 => by simp
  | D + 2 => by
    have ih := succ_pow_sub_pow_le hQ (D + 1)
    have hle : Q ^ (D + 1) ≤ (Q + 1) ^ (D + 1) := Nat.pow_le_pow_left (Nat.le_succ Q) _
    have hexpand : (Q + 1) ^ (D + 2) - Q ^ (D + 2) =
        (Q + 1) * ((Q + 1) ^ (D + 1) - Q ^ (D + 1)) + Q ^ (D + 1) := by
      have h1 : (Q + 1) ^ (D + 2) = (Q + 1) * (Q + 1) ^ (D + 1) := pow_succ' (Q + 1) (D + 1)
      have h2 : Q ^ (D + 2) = Q * Q ^ (D + 1) := pow_succ' Q (D + 1)
      have h3 : (Q + 1) * ((Q + 1) ^ (D + 1) - Q ^ (D + 1)) =
          (Q + 1) * (Q + 1) ^ (D + 1) - (Q + 1) * Q ^ (D + 1) := Nat.mul_sub_left_distrib _ _ _
      have h4 : (Q + 1) * Q ^ (D + 1) = Q * Q ^ (D + 1) + Q ^ (D + 1) := by ring
      have h5 : (Q + 1) * Q ^ (D + 1) ≤ (Q + 1) * (Q + 1) ^ (D + 1) :=
        Nat.mul_le_mul_left _ hle
      omega
    rw [hexpand]
    have hQ2 : Q + 1 ≤ 2 * Q := by omega
    have hmul : (Q + 1) * ((Q + 1) ^ (D + 1) - Q ^ (D + 1)) ≤
        (2 * Q) * ((D + 1) * 2 ^ (D + 1) * Q ^ D) :=
      Nat.mul_le_mul hQ2 (by simpa using ih)
    have hpow : (2 * Q) * ((D + 1) * 2 ^ (D + 1) * Q ^ D) =
        (D + 1) * 2 ^ (D + 2) * Q ^ (D + 1) := by
      rw [pow_succ' 2 (D + 1), pow_succ' Q D]; ring
    have hfinal : (D + 1) * 2 ^ (D + 2) * Q ^ (D + 1) + Q ^ (D + 1) ≤
        (D + 2) * 2 ^ (D + 2) * Q ^ (D + 1) := by
      have h1 : Q ^ (D + 1) ≤ 2 ^ (D + 2) * Q ^ (D + 1) :=
        Nat.le_mul_of_pos_left _ (by positivity)
      calc (D + 1) * 2 ^ (D + 2) * Q ^ (D + 1) + Q ^ (D + 1)
          ≤ (D + 1) * 2 ^ (D + 2) * Q ^ (D + 1) + 2 ^ (D + 2) * Q ^ (D + 1) :=
            Nat.add_le_add_left h1 _
        _ = (D + 2) * 2 ^ (D + 2) * Q ^ (D + 1) := by ring
    exact (Nat.add_le_add_right (hmul.trans_eq hpow) _).trans hfinal

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert his]
    have hunion : ∑ x ∈ t i ∪ s.biUnion t, f x ≤
        (∑ x ∈ t i, f x) + ∑ x ∈ s.biUnion t, f x := by
      have h := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ x ∈ t i ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ ↦ hf x
      linarith
    linarith

/-! ### Section 2: Wraparound Control and 1D Bad-Box Counting -/

private lemma abs_linForm_sub_le {D L H : ℕ} {c : Fin D → ℤ} (hc : ∀ a, |c a| ≤ (L : ℤ))
    {lo v : Fin D → ℕ} (hv : v ∈ latticeBox lo H) :
    |(∑ a : Fin D, c a * (v a : ℤ)) - (∑ a : Fin D, c a * (lo a : ℤ))| ≤
      ((D * L * H : ℕ) : ℤ) := by
  rw [mem_latticeBox] at hv
  rw [← Finset.sum_sub_distrib]
  calc |∑ a : Fin D, (c a * (v a : ℤ) - c a * (lo a : ℤ))|
      ≤ ∑ a : Fin D, |c a * (v a : ℤ) - c a * (lo a : ℤ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin D, ((L : ℤ) * (H : ℤ)) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [← mul_sub, abs_mul]
        have hva := hv a
        have hdiff : |(v a : ℤ) - (lo a : ℤ)| ≤ (H : ℤ) := by
          rw [abs_of_nonneg (by omega)]
          omega
        exact mul_le_mul (hc a) hdiff (abs_nonneg _) (Int.natCast_nonneg L)
    _ = ((D * L * H : ℕ) : ℤ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

private lemma ediv_eq_of_good_rem {N B : ℤ} (hN : 0 < N) {x y : ℤ}
    (hdiff : |x - y| ≤ B) (hlo : B ≤ y % N) (hhi : y % N < N - B) :
    x / N = y / N := by
  have hdiv : N * (y / N) + y % N = y := Int.mul_ediv_add_emod y N
  have hge : N * (y / N) ≤ x := by
    have h1 := (abs_sub_le_iff.mp hdiff).2
    linarith
  have hlt : x < N * (y / N + 1) := by
    have h1 := (abs_sub_le_iff.mp hdiff).1
    linarith
  have hle1 : y / N ≤ x / N := by
    rw [Int.le_ediv_iff_mul_le hN]
    linarith
  have hlt2 : x / N < y / N + 1 := by
    rw [Int.ediv_lt_iff_lt_mul hN]
    linarith
  omega

private lemma ediv_mem_three_of_abs_sub_le {N : ℤ} (hN : 0 < N) {x y : ℤ}
    (hdiff : |x - y| ≤ N) :
    ∃ δ : Fin 3, x / N = y / N + (δ.val : ℤ) - 1 := by
  have hdiv : N * (y / N) + y % N = y := Int.mul_ediv_add_emod y N
  have hrem0 : 0 ≤ y % N := Int.emod_nonneg y hN.ne'
  have hremN : y % N < N := Int.emod_lt_of_pos y hN
  have hge : N * (y / N - 1) ≤ x := by
    have h1 := (abs_sub_le_iff.mp hdiff).2
    linarith
  have hlt : x < N * (y / N + 2) := by
    have h1 := (abs_sub_le_iff.mp hdiff).1
    linarith
  have hlo : y / N - 1 ≤ x / N := by
    rw [Int.le_ediv_iff_mul_le hN]
    linarith
  have hhi : x / N < y / N + 2 := by
    rw [Int.ediv_lt_iff_lt_mul hN]
    linarith
  have hcases : x / N = y / N - 1 ∨ x / N = y / N ∨ x / N = y / N + 1 := by omega
  rcases hcases with h0 | h1 | h2
  · exact ⟨⟨0, by omega⟩, by simp; omega⟩
  · exact ⟨⟨1, by omega⟩, by simp; omega⟩
  · exact ⟨⟨2, by omega⟩, by simp; omega⟩

private lemma box_sum_le_three_pow {D T t L m W N R b H : ℕ} [NeZero N]
    (hm : m = 16 * T + 4) (hW : 1 ≤ W) (hR : 2 ≤ R) (hb : 1 ≤ b) (hH : 1 ≤ H)
    (hDLH : D * L * H ≤ N) {ε : ℝ} (hε : ε ≤ 1)
    (c : Fin t → Fin D → ℤ) (hcL : ∀ i a, |c i a| ≤ (L : ℤ))
    (lo : Fin D → ℕ)
    (havg : ∀ q : Fin t → ℤ,
      |((H : ℝ) ^ D)⁻¹ *
        (∑ v ∈ latticeBox lo H, ∏ i : Fin t,
          gyMajorantInt m W R
            ((W : ℤ) * (∑ a : Fin D, c i a * (v a : ℤ)) + (b : ℤ) -
              (W : ℤ) * (N : ℤ) * q i)) - 1| ≤ ε) :
    (∑ v ∈ latticeBox lo H,
        ∏ i : Fin t, gyMajorant m W N R b
          (∑ a : Fin D, (c i a : ZMod N) * (v a : ZMod N))) ≤
      (2 * (3 : ℝ) ^ t) * (H : ℝ) ^ D := by
  have hm1 : 1 ≤ m := by omega
  have hNpos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr (NeZero.pos N)
  have hHD_pos : (0 : ℝ) < (H : ℝ) ^ D := pow_pos (Nat.cast_pos.mpr hH) D
  let Lval : (Fin D → ℕ) → Fin t → ℤ := fun v i ↦ ∑ a : Fin D, c i a * (v a : ℤ)
  let q0 : Fin t → ℤ := fun i ↦ Lval lo i / (N : ℤ)
  have hpt : ∀ v ∈ latticeBox lo H,
      (∏ i : Fin t, gyMajorant m W N R b
        (∑ a : Fin D, (c i a : ZMod N) * (v a : ZMod N))) ≤
      ∑ δ : Fin t → Fin 3,
        ∏ i : Fin t, gyMajorantInt m W R
          ((W : ℤ) * Lval v i + (b : ℤ) -
            (W : ℤ) * (N : ℤ) * (q0 i + ((δ i).val : ℤ) - 1)) := by
    intro v hv
    have hex : ∀ i : Fin t, ∃ d : Fin 3, Lval v i / (N : ℤ) = q0 i + (d.val : ℤ) - 1 := by
      intro i
      have hdiff : |Lval v i - Lval lo i| ≤ (N : ℤ) :=
        (abs_linForm_sub_le (hcL i) hv).trans (Int.ofNat_le.mpr hDLH)
      exact ediv_mem_three_of_abs_sub_le hNpos hdiff
    choose δ₀ hδ₀ using hex
    have hEq : (∏ i : Fin t, gyMajorant m W N R b
        (∑ a : Fin D, (c i a : ZMod N) * (v a : ZMod N))) =
      ∏ i : Fin t, gyMajorantInt m W R
        ((W : ℤ) * Lval v i + (b : ℤ) -
          (W : ℤ) * (N : ℤ) * (q0 i + ((δ₀ i).val : ℤ) - 1)) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hcast : (∑ a : Fin D, (c i a : ZMod N) * (v a : ZMod N)) = (Lval v i : ZMod N) := by
        simp [Lval]
      rw [hcast, gyMajorant_intCast_eq hm1 hR hb, hδ₀ i]
    rw [hEq]
    refine Finset.single_le_sum (f := fun δ : Fin t → Fin 3 ↦
      ∏ i : Fin t, gyMajorantInt m W R
        ((W : ℤ) * Lval v i + (b : ℤ) -
          (W : ℤ) * (N : ℤ) * (q0 i + ((δ i).val : ℤ) - 1))) ?_ (Finset.mem_univ δ₀)
    intro δ _
    exact Finset.prod_nonneg fun i _ ↦ gyMajorantInt_nonneg hm1 hW hR _
  calc (∑ v ∈ latticeBox lo H,
          ∏ i : Fin t, gyMajorant m W N R b
            (∑ a : Fin D, (c i a : ZMod N) * (v a : ZMod N)))
      ≤ ∑ v ∈ latticeBox lo H, ∑ δ : Fin t → Fin 3,
          ∏ i : Fin t, gyMajorantInt m W R
            ((W : ℤ) * Lval v i + (b : ℤ) -
              (W : ℤ) * (N : ℤ) * (q0 i + ((δ i).val : ℤ) - 1)) :=
        Finset.sum_le_sum hpt
    _ = ∑ δ : Fin t → Fin 3, ∑ v ∈ latticeBox lo H,
          ∏ i : Fin t, gyMajorantInt m W R
            ((W : ℤ) * Lval v i + (b : ℤ) -
              (W : ℤ) * (N : ℤ) * (q0 i + ((δ i).val : ℤ) - 1)) :=
        Finset.sum_comm
    _ ≤ ∑ _δ : Fin t → Fin 3, (2 * (H : ℝ) ^ D) := by
        refine Finset.sum_le_sum fun δ _ ↦ ?_
        have hq := havg (fun i ↦ q0 i + ((δ i).val : ℤ) - 1)
        have hup : ((H : ℝ) ^ D)⁻¹ *
            (∑ v ∈ latticeBox lo H, ∏ i : Fin t,
              gyMajorantInt m W R
                ((W : ℤ) * Lval v i + (b : ℤ) -
                  (W : ℤ) * (N : ℤ) * (q0 i + ((δ i).val : ℤ) - 1))) ≤ 2 := by
          have h1 := (abs_sub_le_iff.mp hq).1
          linarith
        have hmul := mul_le_mul_of_nonneg_left hup hHD_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ hHD_pos.ne', one_mul] at hmul
        linarith
    _ = (2 * (3 : ℝ) ^ t) * (H : ℝ) ^ D := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
        norm_num; ring

private lemma card_bad_1d_le {Q D L H N : ℕ} (hH : 1 ≤ H) (hN : 1 ≤ N)
    (hDLH : D * L * H ≤ N) (hQH : Q * H ≤ N)
    {c₀ S₀ : ℤ} (hc₀_ne : c₀ ≠ 0) (hc₀_le : |c₀| ≤ (L : ℤ)) :
    (Finset.univ.filter fun x : Fin Q ↦
      (S₀ + c₀ * (H : ℤ) * (x.val : ℤ)) % (N : ℤ) < ((D * L * H : ℕ) : ℤ) ∨
      (N : ℤ) - ((D * L * H : ℕ) : ℤ) ≤
        (S₀ + c₀ * (H : ℤ) * (x.val : ℤ)) % (N : ℤ)).card ≤
      (2 * L + 3) * (2 * D * L + 1) := by
  have hNpos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
  have hHpos : (0 : ℤ) < (H : ℤ) := Int.natCast_pos.mpr hH
  let f : ℕ → ℤ := fun x ↦ S₀ + c₀ * (H : ℤ) * (x : ℤ)
  let B : ℤ := ((D * L * H : ℕ) : ℤ)
  have hBN : B ≤ (N : ℤ) := Int.ofNat_le.mpr hDLH
  let k₀ : ℤ := S₀ / (N : ℤ)
  let K : Finset ℤ := Finset.Icc (k₀ - ((L : ℤ) + 1)) (k₀ + ((L : ℤ) + 1))
  let Sk : ℤ → Finset (Fin Q) := fun k ↦
    Finset.univ.filter fun x : Fin Q ↦ |f x.val - k * (N : ℤ)| ≤ B
  have hsub : (Finset.univ.filter fun x : Fin Q ↦
      f x.val % (N : ℤ) < B ∨ (N : ℤ) - B ≤ f x.val % (N : ℤ)) ⊆ K.biUnion Sk := by
    intro x hx
    rw [Finset.mem_filter] at hx
    let q : ℤ := f x.val / (N : ℤ)
    let rem : ℤ := f x.val % (N : ℤ)
    have hdiv : (N : ℤ) * q + rem = f x.val := Int.mul_ediv_add_emod (f x.val) (N : ℤ)
    have hrem0 : 0 ≤ rem := Int.emod_nonneg (f x.val) hNpos.ne'
    have hremN : rem < (N : ℤ) := Int.emod_lt_of_pos (f x.val) hNpos
    have hex_k : ∃ k : ℤ, |f x.val - k * (N : ℤ)| ≤ B := by
      rcases hx.2 with hlo | hhi
      · refine ⟨q, ?_⟩
        have heq : f x.val - q * (N : ℤ) = rem := by linarith
        rw [heq, abs_of_nonneg hrem0]
        exact hlo.le
      · refine ⟨q + 1, ?_⟩
        have heq : f x.val - (q + 1) * (N : ℤ) = rem - (N : ℤ) := by linarith
        rw [heq, abs_of_nonpos (by linarith)]
        linarith
    obtain ⟨k, hk_dist⟩ := hex_k
    have hfx_S0 : |f x.val - S₀| ≤ (L : ℤ) * (N : ℤ) := by
      have heq : f x.val - S₀ = c₀ * ((H : ℤ) * (x.val : ℤ)) := by simp [f]; ring
      have hHx_nn : 0 ≤ (H : ℤ) * (x.val : ℤ) :=
        mul_nonneg (Int.natCast_nonneg H) (Int.natCast_nonneg x.val)
      rw [heq, abs_mul, abs_of_nonneg hHx_nn]
      have hHx : (H : ℤ) * (x.val : ℤ) ≤ (N : ℤ) := by
        have h1 : x.val * H ≤ Q * H := Nat.mul_le_mul_right H x.isLt.le
        have h2 : H * x.val ≤ N := by rw [mul_comm]; exact h1.trans hQH
        exact_mod_cast h2
      exact mul_le_mul hc₀_le hHx hHx_nn (Int.natCast_nonneg L)
    have hS0_k0 : |S₀ - k₀ * (N : ℤ)| < (N : ℤ) := by
      have hdiv0 : (N : ℤ) * k₀ + S₀ % (N : ℤ) = S₀ := Int.mul_ediv_add_emod S₀ (N : ℤ)
      have hr0 : 0 ≤ S₀ % (N : ℤ) := Int.emod_nonneg S₀ hNpos.ne'
      have hrN : S₀ % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos S₀ hNpos
      have heq : S₀ - k₀ * (N : ℤ) = S₀ % (N : ℤ) := by linarith
      rw [heq, abs_of_nonneg hr0]
      exact hrN
    have hk_diff : |(k - k₀) * (N : ℤ)| < ((L : ℤ) + 2) * (N : ℤ) := by
      have htri : (k - k₀) * (N : ℤ) =
          (k * (N : ℤ) - f x.val) + (f x.val - S₀) + (S₀ - k₀ * (N : ℤ)) := by ring
      rw [htri]
      have h1 := abs_add_le ((k * (N : ℤ) - f x.val) + (f x.val - S₀)) (S₀ - k₀ * (N : ℤ))
      have h2 := abs_add_le (k * (N : ℤ) - f x.val) (f x.val - S₀)
      have hsym : |k * (N : ℤ) - f x.val| = |f x.val - k * (N : ℤ)| := abs_sub_comm _ _
      linarith
    rw [abs_mul, abs_of_pos hNpos] at hk_diff
    have hk_abs : |k - k₀| < (L : ℤ) + 2 := lt_of_mul_lt_mul_right hk_diff hNpos.le
    have hk_mem : k ∈ K := by
      rw [Finset.mem_Icc]
      have h1 := (abs_lt.mp hk_abs).1
      have h2 := (abs_lt.mp hk_abs).2
      omega
    exact Finset.mem_biUnion.mpr ⟨k, hk_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_dist⟩⟩
  have hSk_card : ∀ k : ℤ, (Sk k).card ≤ 2 * D * L + 1 := by
    intro k
    let S' : Finset ℕ := (Sk k).image Fin.val
    have hcard_eq : (Sk k).card = S'.card :=
      (Finset.card_image_of_injective _ Fin.val_injective).symm
    rw [hcard_eq]
    by_cases hne : S'.Nonempty
    · let m₀ : ℕ := S'.min' hne
      have hm₀_mem : m₀ ∈ S' := Finset.min'_mem S' hne
      obtain ⟨x₀, hx₀, hm₀_eq⟩ := Finset.mem_image.mp hm₀_mem
      have hx₀_dist : |f m₀ - k * (N : ℤ)| ≤ B := by
        rw [← hm₀_eq]; exact (Finset.mem_filter.mp hx₀).2
      have hsub_Icc : S' ⊆ Finset.Icc m₀ (m₀ + 2 * D * L) := by
        intro y hy
        rw [Finset.mem_Icc]
        have hle : m₀ ≤ y := Finset.min'_le S' y hy
        obtain ⟨xy, hxy, hy_eq⟩ := Finset.mem_image.mp hy
        have hxy_dist : |f y - k * (N : ℤ)| ≤ B := by
          rw [← hy_eq]; exact (Finset.mem_filter.mp hxy).2
        have hfy : |f y - f m₀| ≤ 2 * B := by
          have h1 : f y - f m₀ = (f y - k * (N : ℤ)) - (f m₀ - k * (N : ℤ)) := by ring
          rw [h1]
          exact (abs_sub _ _).trans (by linarith)
        have hfac : |f y - f m₀| = |c₀| * (H : ℤ) * ((y : ℤ) - (m₀ : ℤ)) := by
          have h1 : f y - f m₀ = c₀ * ((H : ℤ) * ((y : ℤ) - (m₀ : ℤ))) := by simp [f]; ring
          rw [h1, abs_mul, abs_of_nonneg (mul_nonneg hHpos.le (by omega)), mul_assoc]
        have hc1 : (1 : ℤ) ≤ |c₀| := Int.one_le_abs hc₀_ne
        have hstep : (H : ℤ) * ((y : ℤ) - (m₀ : ℤ)) ≤ 2 * ((D * L : ℕ) : ℤ) * (H : ℤ) := by
          have h2 : (1 : ℤ) * ((H : ℤ) * ((y : ℤ) - (m₀ : ℤ))) ≤
              |c₀| * ((H : ℤ) * ((y : ℤ) - (m₀ : ℤ))) :=
            mul_le_mul_of_nonneg_right hc1 (mul_nonneg hHpos.le (by omega))
          have hB_eq : 2 * B = 2 * ((D * L : ℕ) : ℤ) * (H : ℤ) := by
            simp only [B]; push_cast; ring
          linarith
        have hsub_le : (y : ℤ) - (m₀ : ℤ) ≤ ((2 * D * L : ℕ) : ℤ) := by
          have h1 : (y : ℤ) - (m₀ : ℤ) ≤ 2 * ((D * L : ℕ) : ℤ) := by nlinarith
          have h2 : ((2 * D * L : ℕ) : ℤ) = 2 * ((D * L : ℕ) : ℤ) := by push_cast; ring
          linarith
        exact ⟨hle, by omega⟩
      exact (Finset.card_le_card hsub_Icc).trans (by simp; omega)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      omega
  have hK_card : K.card = 2 * L + 3 := by
    simp only [K, Int.card_Icc]
    omega
  calc (Finset.univ.filter fun x : Fin Q ↦
          f x.val % (N : ℤ) < B ∨ (N : ℤ) - B ≤ f x.val % (N : ℤ)).card
      ≤ (K.biUnion Sk).card := Finset.card_le_card hsub
    _ ≤ ∑ k ∈ K, (Sk k).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ K, (2 * D * L + 1) := Finset.sum_le_sum fun k _ ↦ hSk_card k
    _ = (2 * L + 3) * (2 * D * L + 1) := by rw [Finset.sum_const, smul_eq_mul, hK_card]

private lemma card_bad_boxes_le {D t L Q H N : ℕ} (hQ : 1 ≤ Q) (hH : 1 ≤ H) (hN : 1 ≤ N)
    (hDLH : D * L * H ≤ N) (hQH : Q * H ≤ N)
    (c : Fin t → Fin D → ℤ) (hnz : ∀ i, ∃ a, c i a ≠ 0) (hcL : ∀ i a, |c i a| ≤ (L : ℤ)) :
    (Finset.univ.filter fun u : Fin D → Fin Q ↦
      ∃ i : Fin t,
        (∑ a : Fin D, c i a * (((u a).val * H : ℕ) : ℤ)) % (N : ℤ) < ((D * L * H : ℕ) : ℤ) ∨
        (N : ℤ) - ((D * L * H : ℕ) : ℤ) ≤
          (∑ a : Fin D, c i a * (((u a).val * H : ℕ) : ℤ)) % (N : ℤ)).card ≤
      t * (2 * L + 3) * (2 * D * L + 1) * Q ^ (D - 1) := by
  let P : Fin t → (Fin D → Fin Q) → Prop := fun i u ↦
    (∑ a : Fin D, c i a * (((u a).val * H : ℕ) : ℤ)) % (N : ℤ) < ((D * L * H : ℕ) : ℤ) ∨
    (N : ℤ) - ((D * L * H : ℕ) : ℤ) ≤
      (∑ a : Fin D, c i a * (((u a).val * H : ℕ) : ℤ)) % (N : ℤ)
  have hsub : (Finset.univ.filter fun u : Fin D → Fin Q ↦ ∃ i : Fin t, P i u) ⊆
      (Finset.univ : Finset (Fin t)).biUnion (fun i ↦ Finset.univ.filter (P i)) := by
    intro u hu
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hu).2
    exact Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hsingle : ∀ i : Fin t,
      (Finset.univ.filter (P i)).card ≤ (2 * L + 3) * (2 * D * L + 1) * Q ^ (D - 1) := by
    intro i
    obtain ⟨a₀, ha₀⟩ := hnz i
    let e : (Fin D → Fin Q) ≃ (Fin Q × ({a : Fin D // a ≠ a₀} → Fin Q)) :=
      { toFun := fun u ↦ (u a₀, fun b ↦ u b.val)
        invFun := fun p a ↦ if h : a = a₀ then p.1 else p.2 ⟨a, h⟩
        left_inv := fun u ↦ by
          ext a
          dsimp only
          split_ifs with h
          · subst h; rfl
          · rfl
        right_inv := fun p ↦ by
          ext
          · simp
          · rename_i b; simp [b.property] }
    let fiber : ({a : Fin D // a ≠ a₀} → Fin Q) → Finset (Fin Q) := fun rest ↦
      Finset.univ.filter fun x : Fin Q ↦ P i (e.symm (x, rest))
    have hcard_eq : (Finset.univ.filter (P i)).card =
        ∑ rest : {a : Fin D // a ≠ a₀} → Fin Q, (fiber rest).card := by
      have h1 : (Finset.univ.filter (P i)).card =
          (Finset.univ.filter fun p : Fin Q × ({a : Fin D // a ≠ a₀} → Fin Q) ↦
            P i (e.symm p)).card := by
        refine Finset.card_bij (fun u _ ↦ e u) ?_ ?_ ?_
        · intro u hu
          rw [Finset.mem_filter] at hu ⊢
          exact ⟨Finset.mem_univ _, by simpa using hu.2⟩
        · intro u₁ _ u₂ _ h; exact e.injective h
        · intro p hp
          rw [Finset.mem_filter] at hp
          exact ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩, e.apply_symm_apply p⟩
      rw [h1]
      have h2 : (Finset.univ.filter fun p : Fin Q × ({a : Fin D // a ≠ a₀} → Fin Q) ↦
          P i (e.symm p)) =
        (Finset.univ : Finset ({a : Fin D // a ≠ a₀} → Fin Q)).biUnion
          (fun rest ↦ (fiber rest).image (fun x ↦ (x, rest))) := by
        ext ⟨x, rest⟩
        simp [fiber]
      rw [h2, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun rest _ ↦ ?_
        exact Finset.card_image_of_injective _ fun x₁ x₂ h ↦ (Prod.mk.inj h).1
      · intro r₁ _ r₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hp2
        exact hne (Prod.mk.inj h2).2.symm
    rw [hcard_eq]
    have hfiber_le : ∀ rest : {a : Fin D // a ≠ a₀} → Fin Q,
        (fiber rest).card ≤ (2 * L + 3) * (2 * D * L + 1) := by
      intro rest
      let x0 : Fin Q := ⟨0, hQ⟩
      let S₀ : ℤ :=
        ∑ a ∈ Finset.univ.erase a₀, c i a * (((e.symm (x0, rest) a).val * H : ℕ) : ℤ)
      have hsum_eq : ∀ x : Fin Q,
          (∑ a : Fin D, c i a * (((e.symm (x, rest) a).val * H : ℕ) : ℤ)) =
            S₀ + c i a₀ * (H : ℤ) * (x.val : ℤ) := by
        intro x
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
        have hhead : c i a₀ * (((e.symm (x, rest) a₀).val * H : ℕ) : ℤ) =
            c i a₀ * (H : ℤ) * (x.val : ℤ) := by
          simp [e]; ring
        have htail :
            ∑ a ∈ Finset.univ.erase a₀, c i a * (((e.symm (x, rest) a).val * H : ℕ) : ℤ) = S₀ := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have hne : a ≠ a₀ := Finset.ne_of_mem_erase ha
          simp [e, hne]
        rw [hhead, htail]; ring
      have hfilt_eq : fiber rest = Finset.univ.filter fun x : Fin Q ↦
          (S₀ + c i a₀ * (H : ℤ) * (x.val : ℤ)) % (N : ℤ) < ((D * L * H : ℕ) : ℤ) ∨
          (N : ℤ) - ((D * L * H : ℕ) : ℤ) ≤
            (S₀ + c i a₀ * (H : ℤ) * (x.val : ℤ)) % (N : ℤ) := by
        ext x
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, P, hsum_eq x]
      rw [hfilt_eq]
      exact card_bad_1d_le hH hN hDLH hQH ha₀ (hcL i a₀)
    have hcard_rest : Fintype.card {a : Fin D // a ≠ a₀} = D - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    calc ∑ rest : {a : Fin D // a ≠ a₀} → Fin Q, (fiber rest).card
        ≤ ∑ _rest : {a : Fin D // a ≠ a₀} → Fin Q, (2 * L + 3) * (2 * D * L + 1) :=
          Finset.sum_le_sum fun rest _ ↦ hfiber_le rest
      _ = Fintype.card ({a : Fin D // a ≠ a₀} → Fin Q) * ((2 * L + 3) * (2 * D * L + 1)) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = (2 * L + 3) * (2 * D * L + 1) * Q ^ (D - 1) := by
          rw [Fintype.card_fun, Fintype.card_fin, hcard_rest]
          ring
  calc (Finset.univ.filter fun u : Fin D → Fin Q ↦ ∃ i : Fin t, P i u).card
      ≤ ((Finset.univ : Finset (Fin t)).biUnion (fun i ↦ Finset.univ.filter (P i))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ i : Fin t, (Finset.univ.filter (P i)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin t, ((2 * L + 3) * (2 * D * L + 1) * Q ^ (D - 1)) :=
        Finset.sum_le_sum fun i _ ↦ hsingle i
    _ = t * (2 * L + 3) * (2 * D * L + 1) * Q ^ (D - 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

/-! ### Section 3: Partitioning `latticeBox 0 N` and Main Theorem -/

private lemma latticeBox_inner_eq_biUnion {D Q H : ℕ} (hH : 1 ≤ H) :
    latticeBox (fun _ : Fin D ↦ 0) (Q * H) =
      (Finset.univ : Finset (Fin D → Fin Q)).biUnion
        (fun u ↦ latticeBox (fun a ↦ (u a).val * H) H) := by
  ext v
  simp only [mem_latticeBox, Finset.mem_biUnion, Finset.mem_univ, true_and, zero_add]
  constructor
  · intro hv
    refine ⟨fun a ↦ ⟨v a / H, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact (hv a).2)⟩, fun a ↦ ?_⟩
    exact ⟨Nat.div_mul_le_self (v a) H,
      by have := Nat.lt_div_mul_add (a := v a) (b := H) hH; omega⟩
  · rintro ⟨u, hu⟩ a
    refine ⟨Nat.zero_le _, ?_⟩
    have h1 : (u a).val + 1 ≤ Q := (u a).isLt
    have h2 : ((u a).val + 1) * H ≤ Q * H := Nat.mul_le_mul_right H h1
    have h3 := (hu a).2
    rw [add_mul, one_mul] at h2
    omega

private lemma pairwiseDisjoint_inner_boxes {D Q H : ℕ} :
    ((Finset.univ : Finset (Fin D → Fin Q)) : Set (Fin D → Fin Q)).PairwiseDisjoint
      (fun u ↦ latticeBox (fun a ↦ (u a).val * H) H) := by
  intro u₁ _ u₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rw [mem_latticeBox] at hv₁ hv₂
  apply hne
  ext a
  have h1 := hv₁ a
  have h2 := hv₂ a
  by_contra hneq
  rcases lt_or_gt_of_ne hneq with hlt | hgt
  · have : (u₁ a).val * H + H ≤ (u₂ a).val * H := by
      have hle : (u₁ a).val + 1 ≤ (u₂ a).val := hlt
      have hmul := Nat.mul_le_mul_right H hle
      rw [add_mul, one_mul] at hmul; exact hmul
    omega
  · have : (u₂ a).val * H + H ≤ (u₁ a).val * H := by
      have hle : (u₂ a).val + 1 ≤ (u₁ a).val := hgt
      have hmul := Nat.mul_le_mul_right H hle
      rw [add_mul, one_mul] at hmul; exact hmul
    omega

private lemma card_bdry_boxes_eq (D Q : ℕ) :
    (Finset.univ.filter fun u : Fin D → Fin (Q + 1) ↦
      ∃ a : Fin D, (u a).val = Q).card = (Q + 1) ^ D - Q ^ D := by
  have hcomp : (Finset.univ.filter fun u : Fin D → Fin (Q + 1) ↦
      ¬ ∃ a : Fin D, (u a).val = Q).card = Q ^ D := by
    have hbij : (Finset.univ.filter fun u : Fin D → Fin (Q + 1) ↦
        ¬ ∃ a : Fin D, (u a).val = Q).card =
        (Finset.univ : Finset (Fin D → Fin Q)).card := by
      refine Finset.card_bij
        (fun u hu a ↦ ⟨(u a).val, by
          have h1 := (Finset.mem_filter.mp hu).2
          have h2 := (u a).isLt
          have h3 : (u a).val ≠ Q := fun heq ↦ h1 ⟨a, heq⟩
          omega⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro u₁ _ u₂ _ h
        ext a
        exact congrArg (Fin.val (n := Q)) (congrFun h a)
      · intro u _
        refine ⟨fun a ↦ ⟨(u a).val, Nat.lt_succ_of_lt (u a).isLt⟩, ?_, by ext a; rfl⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rintro ⟨a, ha⟩
        exact (u a).isLt.ne ha
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin D → Fin (Q + 1))))
    (p := fun u ↦ ∃ a : Fin D, (u a).val = Q)
  have htot : (Finset.univ : Finset (Fin D → Fin (Q + 1))).card = (Q + 1) ^ D := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  omega

private lemma bdry_boxes_cover {D Q H N : ℕ} (hQ : 1 ≤ Q) (hH : 1 ≤ H)
    (hQH : Q * H ≤ N) (hN_sub_H : N - H ≤ Q * H) :
    latticeBox (fun _ : Fin D ↦ 0) N \ latticeBox (fun _ : Fin D ↦ 0) (Q * H) ⊆
      (Finset.univ.filter fun u : Fin D → Fin (Q + 1) ↦ ∃ a : Fin D, (u a).val = Q).biUnion
        (fun u ↦ latticeBox (fun a ↦ if (u a).val < Q then (u a).val * H else N - H) H) := by
  intro v hv
  rw [Finset.mem_sdiff, mem_latticeBox, mem_latticeBox] at hv
  have hex_ge : ∃ a : Fin D, Q * H ≤ v a := by
    by_contra hnot
    push Not at hnot
    exact hv.2 fun a ↦ ⟨Nat.zero_le _, by simpa using hnot a⟩
  let u : Fin D → Fin (Q + 1) := fun a ↦
    if h : v a < Q * H then
      ⟨v a / H, Nat.lt_succ_of_lt (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h))⟩
    else ⟨Q, Nat.lt_succ_self Q⟩
  refine Finset.mem_biUnion.mpr ⟨u, ?_, ?_⟩
  · rw [Finset.mem_filter]
    obtain ⟨a₀, ha₀⟩ := hex_ge
    refine ⟨Finset.mem_univ _, ⟨a₀, ?_⟩⟩
    simp [u, not_lt.mpr ha₀]
  · rw [mem_latticeBox]
    intro a
    by_cases ha : v a < Q * H
    · have hdiv_lt : v a / H < Q := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ha)
      have hval : (u a).val = v a / H := by simp [u, ha]
      simp only [hval, hdiv_lt, ↓reduceIte]
      exact ⟨Nat.div_mul_le_self (v a) H,
        by have := Nat.lt_div_mul_add (a := v a) (b := H) hH; omega⟩
    · have hval : (u a).val = Q := by simp [u, ha]
      simp only [hval, lt_irrefl, ↓reduceIte]
      have hva : v a < N := by simpa using (hv.1 a).2
      have hge : Q * H ≤ v a := not_lt.mp ha
      have hHN : H ≤ N := (Nat.le_mul_of_pos_left H hQ).trans hQH
      exact ⟨hN_sub_H.trans hge, by omega⟩

private lemma bdry_sum_le_card_mul {D Q H N : ℕ} (hQ : 1 ≤ Q) (hH : 1 ≤ H)
    (hQH : Q * H ≤ N) (hN_sub_H : N - H ≤ Q * H) {F : (Fin D → ℕ) → ℝ}
    (hF_nn : ∀ v, 0 ≤ F v) {B : ℝ}
    (hbox_upper : ∀ lo : Fin D → ℕ, (∑ v ∈ latticeBox lo H, F v) ≤ B) :
    (∑ v ∈ latticeBox (fun _ : Fin D ↦ 0) N \ latticeBox (fun _ : Fin D ↦ 0) (Q * H), F v) ≤
      (((Q + 1) ^ D - Q ^ D : ℕ) : ℝ) * B := by
  let bdryU : Finset (Fin D → Fin (Q + 1)) :=
    Finset.univ.filter fun u ↦ ∃ a : Fin D, (u a).val = Q
  let loExt : (Fin D → Fin (Q + 1)) → Fin D → ℕ := fun u a ↦
    if (u a).val < Q then (u a).val * H else N - H
  calc (∑ v ∈ latticeBox (fun _ : Fin D ↦ 0) N \ latticeBox (fun _ : Fin D ↦ 0) (Q * H), F v)
      ≤ ∑ v ∈ bdryU.biUnion (fun u ↦ latticeBox (loExt u) H), F v :=
        Finset.sum_le_sum_of_subset_of_nonneg (bdry_boxes_cover hQ hH hQH hN_sub_H)
          (fun v _ _ ↦ hF_nn v)
    _ ≤ ∑ u ∈ bdryU, ∑ v ∈ latticeBox (loExt u) H, F v :=
        sum_biUnion_le_of_nonneg bdryU (fun u ↦ latticeBox (loExt u) H) hF_nn
    _ ≤ ∑ _u ∈ bdryU, B := Finset.sum_le_sum fun u _ ↦ hbox_upper (loExt u)
    _ = (((Q + 1) ^ D - Q ^ D : ℕ) : ℝ) * B := by
        rw [Finset.sum_const, nsmul_eq_mul, card_bdry_boxes_eq D Q]

private lemma combine_box_bounds {N_pow H_pow : ℝ} {good_c bad_c bdry_c : ℕ}
    {S_all S_good S_bad S_bdry ε η M : ℝ}
    (hND_pos : 0 < N_pow) (hε_nn : 0 ≤ ε) (hε_le1 : ε ≤ 1) (hε_half : ε ≤ η / 2) (hM_ge1 : 1 ≤ M)
    (hsplit : S_all = S_good + S_bad + S_bdry)
    (hgood_lo : (good_c : ℝ) * (1 - ε) * H_pow ≤ S_good)
    (hgood_up : S_good ≤ (good_c : ℝ) * (1 + ε) * H_pow)
    (hbad_nn : 0 ≤ S_bad) (hbad_up : S_bad ≤ (bad_c : ℝ) * (M * H_pow))
    (hbdry_nn : 0 ≤ S_bdry) (hbdry_up : S_bdry ≤ (bdry_c : ℝ) * (M * H_pow))
    (hgood_le : (good_c : ℝ) * H_pow ≤ N_pow)
    (hN_le : N_pow ≤ ((good_c + (bad_c + bdry_c) : ℕ) : ℝ) * H_pow)
    (herr_scaled : ((bad_c + bdry_c : ℕ) : ℝ) * (H_pow / N_pow) * M ≤ η / 2) :
    |S_all / N_pow - 1| ≤ η := by
  have hH_nn : 0 ≤ H_pow := by
    by_contra hlt
    push Not at hlt
    have h1 : ((good_c + (bad_c + bdry_c) : ℕ) : ℝ) * H_pow ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hlt.le
    linarith
  have herr_nn : 0 ≤ ((bad_c + bdry_c : ℕ) : ℝ) * (H_pow / N_pow) :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg hH_nn hND_pos.le)
  have hgood_frac_le1 : (good_c : ℝ) * H_pow / N_pow ≤ 1 :=
    (div_le_one hND_pos).mpr hgood_le
  have hgood_frac_ge :
      1 - ((bad_c + bdry_c : ℕ) : ℝ) * (H_pow / N_pow) ≤ (good_c : ℝ) * H_pow / N_pow := by
    have hdiv := div_le_div_of_nonneg_right hN_le hND_pos.le
    rw [div_self hND_pos.ne', Nat.cast_add, add_mul, add_div] at hdiv
    have heq : ((bad_c + bdry_c : ℕ) : ℝ) * H_pow / N_pow =
        ((bad_c + bdry_c : ℕ) : ℝ) * (H_pow / N_pow) := by ring
    linarith
  have hS_upper : S_all / N_pow ≤ 1 + η := by
    have htot : S_all ≤ (good_c : ℝ) * H_pow * (1 + ε) +
        ((bad_c + bdry_c : ℕ) : ℝ) * H_pow * M := by
      rw [hsplit, Nat.cast_add]; linarith
    have hdiv := div_le_div_of_nonneg_right htot hND_pos.le
    rw [add_div] at hdiv
    have h1 : (good_c : ℝ) * H_pow * (1 + ε) / N_pow ≤ 1 + ε := by
      rw [mul_div_right_comm]
      exact (mul_le_mul_of_nonneg_right hgood_frac_le1 (by linarith)).trans_eq (one_mul _)
    have h2 : ((bad_c + bdry_c : ℕ) : ℝ) * H_pow * M / N_pow ≤ η / 2 := by
      have heq : ((bad_c + bdry_c : ℕ) : ℝ) * H_pow * M / N_pow =
          ((bad_c + bdry_c : ℕ) : ℝ) * (H_pow / N_pow) * M := by ring
      rw [heq]; exact herr_scaled
    linarith
  have hS_lower : 1 - η ≤ S_all / N_pow := by
    have htot : (good_c : ℝ) * H_pow * (1 - ε) ≤ S_all := by
      rw [hsplit]; linarith
    have hdiv := div_le_div_of_nonneg_right htot hND_pos.le
    rw [mul_div_right_comm] at hdiv
    have h1m : 0 ≤ 1 - ε := by linarith
    have herr_le : ((bad_c + bdry_c : ℕ) : ℝ) * (H_pow / N_pow) ≤ η / 2 := by
      have hmul : ((bad_c + bdry_c : ℕ) : ℝ) * (H_pow / N_pow) * 1 ≤
          ((bad_c + bdry_c : ℕ) : ℝ) * (H_pow / N_pow) * M :=
        mul_le_mul_of_nonneg_left hM_ge1 herr_nn
      linarith
    have hprod : (1 - ((bad_c + bdry_c : ℕ) : ℝ) * (H_pow / N_pow)) * (1 - ε) ≤
        (good_c : ℝ) * H_pow / N_pow * (1 - ε) :=
      mul_le_mul_of_nonneg_right hgood_frac_ge h1m
    have hmul_nn : 0 ≤ ((bad_c + bdry_c : ℕ) : ℝ) * (H_pow / N_pow) * ε :=
      mul_nonneg herr_nn hε_nn
    linarith
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **Generalized Linear Forms Condition for the Goldston–Yıldırım Majorant**:
for any `D, T, L` and `η > 0`, choosing `w ≥ w₀` and any `W ≥ 1` divisible by all primes `≤ w`,
there exists `R₀` such that for all `R ≥ R₀`, `N ≥ R ^ (4 * T + 2)`, and `b ≥ 1` coprime to `W`,
`gyMajorant (16 * T + 4) W N R b` satisfies `HasGenLinearFormsCond D T L η`. -/
theorem hasGenLinearFormsCond_gyMajorant (D T L : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ w₀ : ℕ, ∀ w ≥ w₀, ∀ {W : ℕ}, 1 ≤ W → (∀ p, p.Prime → p ≤ w → p ∣ W) →
      ∃ R₀ : ℕ, ∀ {N R b : ℕ} [NeZero N],
        R₀ ≤ R → R ^ (4 * T + 2) ≤ N → 1 ≤ b → Nat.Coprime b W →
        HasGenLinearFormsCond D T L η (gyMajorant (16 * T + 4) W N R b) := by
  rcases Nat.eq_zero_or_pos D with rfl | hD_pos
  · refine ⟨0, fun _ _ _ _ _ ↦ ⟨0, fun {N R b} _ _ _ _ _ t _ c hnz _ _ ↦ ?_⟩⟩
    cases t with
    | zero => simp [hη.le]
    | succ t0 =>
      obtain ⟨a, _⟩ := hnz 0
      exact Fin.elim0 a
  let ε : ℝ := min 1 (η / 2)
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_le_half : ε ≤ η / 2 := min_le_right _ _
  let C_bad : ℕ := T * (2 * L + 3) * (2 * D * L + 1)
  let C_bdry : ℕ := D * 2 ^ D
  obtain ⟨Q₁, hQ₁⟩ := exists_nat_gt
    (((C_bad + C_bdry : ℕ) : ℝ) * (2 * (3 : ℝ) ^ T) / (η / 2))
  let Q : ℕ := max (max 1 (D * L)) Q₁
  have hQ1 : 1 ≤ Q := le_trans (le_max_left _ _) (le_max_left _ _)
  have hQ_DL : D * L ≤ Q := le_trans (le_max_right _ _) (le_max_left _ _)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ1
  have hC_bound : ((C_bad + C_bdry : ℕ) : ℝ) * (2 * (3 : ℝ) ^ T) / (Q : ℝ) ≤ η / 2 := by
    rw [div_le_iff₀ hQ_pos]
    have hgt : ((C_bad + C_bdry : ℕ) : ℝ) * (2 * (3 : ℝ) ^ T) / (η / 2) < (Q : ℝ) :=
      lt_of_lt_of_le hQ₁ (Nat.cast_le.mpr (le_max_right _ _))
    have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < η / 2)).mp hgt
    linarith
  obtain ⟨w₀, hw₀⟩ := abs_boxAvg_gyMajorantInt_sub_one_le D T L hε_pos
  refine ⟨w₀, fun w hw W hW1 hW_dvd ↦ ?_⟩
  obtain ⟨R₁, hR₁⟩ := hw₀ w hw hW1 hW_dvd
  refine ⟨max (max 2 Q) R₁, fun {N R b} _ hR hRN hb hbW ↦ ?_⟩
  have hR2 : 2 ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
  have hQR : Q ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have hR_ge1 : R₁ ≤ R := le_trans (le_max_right _ _) hR
  let H : ℕ := N / Q
  have hHR : R ^ (4 * T + 1) ≤ H := by
    have hmul : Q * R ^ (4 * T + 1) ≤ N := calc
      Q * R ^ (4 * T + 1) ≤ R * R ^ (4 * T + 1) := Nat.mul_le_mul_right _ hQR
      _ = R ^ (4 * T + 2) := by rw [← pow_succ']
      _ ≤ N := hRN
    exact (Nat.le_div_iff_mul_le hQ1).mpr (by rw [mul_comm]; exact hmul)
  have hQH : Q * H ≤ N := Nat.mul_div_le N Q
  have hQ_le_H : Q ≤ H :=
    hQR.trans ((Nat.le_self_pow (by omega : 4 * T + 1 ≠ 0) R).trans hHR)
  have hH1 : 1 ≤ H := hQ1.trans hQ_le_H
  have hN1 : 1 ≤ N := NeZero.pos N
  have hN_lt_add : N < Q * H + H := by
    have hmod : N % Q < Q := Nat.mod_lt N hQ1
    have hdiv : Q * H + N % Q = N := Nat.div_add_mod N Q
    omega
  have hN_lt : N < (Q + 1) * H := by
    have : (Q + 1) * H = Q * H + H := by ring
    omega
  have hN_sub_H : N - H ≤ Q * H := by omega
  have hDLH : D * L * H ≤ N := (Nat.mul_le_mul_right H hQ_DL).trans hQH
  have hHD_pos : (0 : ℝ) < (H : ℝ) ^ D := pow_pos (Nat.cast_pos.mpr hH1) D
  have hND_pos : (0 : ℝ) < (N : ℝ) ^ D := pow_pos (Nat.cast_pos.mpr hN1) D
  have hQD_pos : (0 : ℝ) < (Q : ℝ) ^ D := pow_pos hQ_pos D
  have hHD_div_ND : (H : ℝ) ^ D / (N : ℝ) ^ D ≤ ((Q : ℝ) ^ D)⁻¹ := by
    rw [div_le_iff₀ hND_pos, ← div_eq_inv_mul, le_div_iff₀ hQD_pos]
    have h1 : ((Q * H : ℕ) : ℝ) ^ D ≤ (N : ℝ) ^ D :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hQH) D
    rw [Nat.cast_mul, mul_pow] at h1
    linarith
  intro t ht c hnz hcL hlin
  by_cases ht0 : t = 0
  · subst ht0
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_pow]
    rw [div_self hND_pos.ne', sub_self, abs_zero]
    exact hη.le
  let m : ℕ := 16 * T + 4
  have hm1 : 1 ≤ m := by omega
  let F : (Fin D → ℕ) → ℝ := fun v ↦
    ∏ i : Fin t, gyMajorant m W N R b (∑ a : Fin D, (c i a : ZMod N) * (v a : ZMod N))
  have hF_nn : ∀ v, 0 ≤ F v := fun v ↦
    Finset.prod_nonneg fun i _ ↦ gyMajorant_nonneg hm1 hW1 hR2 b _
  rw [sum_zmod_eq_sum_latticeBox]
  have hbox_corr : ∀ (q : Fin t → ℤ) (lo : Fin D → ℕ),
      |((H : ℝ) ^ D)⁻¹ *
        (∑ v ∈ latticeBox lo H, ∏ i : Fin t,
          gyMajorantInt m W R
            ((W : ℤ) * (∑ a : Fin D, c i a * (v a : ℤ)) + (b : ℤ) -
              (W : ℤ) * (N : ℤ) * q i)) - 1| ≤ ε :=
    fun q lo ↦ hR₁ hR_ge1 hHR hbW t ht c hnz hcL hlin q lo
  have hbox_upper : ∀ lo : Fin D → ℕ,
      (∑ v ∈ latticeBox lo H, F v) ≤ (2 * (3 : ℝ) ^ T) * (H : ℝ) ^ D := fun lo ↦ by
    have h1 := box_sum_le_three_pow rfl hW1 hR2 hb hH1 hDLH hε_le1 c hcL lo (fun q ↦ hbox_corr q lo)
    have h3 : (3 : ℝ) ^ t ≤ (3 : ℝ) ^ T := pow_le_pow_right₀ (by norm_num) ht
    exact h1.trans (by gcongr)
  have hinner_sub : latticeBox (fun _ : Fin D ↦ 0) (Q * H) ⊆ latticeBox (fun _ : Fin D ↦ 0) N := by
    intro v hv
    rw [mem_latticeBox] at hv ⊢
    intro a
    rw [zero_add]
    exact ⟨(hv a).1, lt_of_lt_of_le (by simpa using (hv a).2) hQH⟩
  let isBad : (Fin D → Fin Q) → Prop := fun u ↦
    ∃ i : Fin t,
      (∑ a : Fin D, c i a * (((u a).val * H : ℕ) : ℤ)) % (N : ℤ) < ((D * L * H : ℕ) : ℤ) ∨
      (N : ℤ) - ((D * L * H : ℕ) : ℤ) ≤
        (∑ a : Fin D, c i a * (((u a).val * H : ℕ) : ℤ)) % (N : ℤ)
  let badU : Finset (Fin D → Fin Q) := Finset.univ.filter isBad
  let goodU : Finset (Fin D → Fin Q) := Finset.univ.filter (fun u ↦ ¬ isBad u)
  have hbad_card : badU.card ≤ C_bad * Q ^ (D - 1) := by
    have h1 := card_bad_boxes_le hQ1 hH1 hN1 hDLH hQH c hnz hcL
    have h2 : t * (2 * L + 3) * (2 * D * L + 1) ≤ C_bad :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht)
    exact h1.trans (Nat.mul_le_mul_right _ h2)
  have hgood_add_bad : goodU.card + badU.card = Q ^ D := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin D → Fin Q))) (p := isBad)
    simpa [goodU, badU, add_comm] using h1
  have hsplit : ∑ v ∈ latticeBox (fun _ : Fin D ↦ 0) N, F v =
      (∑ u ∈ goodU, ∑ v ∈ latticeBox (fun a ↦ (u a).val * H) H, F v) +
      (∑ u ∈ badU, ∑ v ∈ latticeBox (fun a ↦ (u a).val * H) H, F v) +
      (∑ v ∈ latticeBox (fun _ : Fin D ↦ 0) N \ latticeBox (fun _ : Fin D ↦ 0) (Q * H), F v) := by
    have h1 : ∑ v ∈ latticeBox (fun _ : Fin D ↦ 0) N, F v =
        (∑ v ∈ latticeBox (fun _ : Fin D ↦ 0) (Q * H), F v) +
        (∑ v ∈ latticeBox (fun _ : Fin D ↦ 0) N \ latticeBox (fun _ : Fin D ↦ 0) (Q * H), F v) :=
      (Finset.sum_sdiff hinner_sub).symm.trans (add_comm _ _)
    rw [h1, latticeBox_inner_eq_biUnion hH1, Finset.sum_biUnion pairwiseDisjoint_inner_boxes,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ isBad, add_comm (∑ u ∈ badU, _)]
  have hgood_box : ∀ u ∈ goodU,
      (1 - ε) * (H : ℝ) ^ D ≤ (∑ v ∈ latticeBox (fun a ↦ (u a).val * H) H, F v) ∧
      (∑ v ∈ latticeBox (fun a ↦ (u a).val * H) H, F v) ≤ (1 + ε) * (H : ℝ) ^ D := by
    intro u hu
    have hnotbad : ¬ isBad u := (Finset.mem_filter.mp hu).2
    let lo : Fin D → ℕ := fun a ↦ (u a).val * H
    let q : Fin t → ℤ := fun i ↦ (∑ a : Fin D, c i a * (lo a : ℤ)) / (N : ℤ)
    have hbox_eq : (∑ v ∈ latticeBox lo H, F v) =
        ∑ v ∈ latticeBox lo H, ∏ i : Fin t,
          gyMajorantInt m W R
            ((W : ℤ) * (∑ a : Fin D, c i a * (v a : ℤ)) + (b : ℤ) -
              (W : ℤ) * (N : ℤ) * q i) := by
      refine Finset.sum_congr rfl fun v hv ↦ Finset.prod_congr rfl fun i _ ↦ ?_
      have hcast : (∑ a : Fin D, (c i a : ZMod N) * (v a : ZMod N)) =
          ((∑ a : Fin D, c i a * (v a : ℤ) : ℤ) : ZMod N) := by simp
      rw [hcast, gyMajorant_intCast_eq hm1 hR2 hb]
      have hgood_i : ((D * L * H : ℕ) : ℤ) ≤
          (∑ a : Fin D, c i a * (lo a : ℤ)) % (N : ℤ) ∧
          (∑ a : Fin D, c i a * (lo a : ℤ)) % (N : ℤ) < (N : ℤ) - ((D * L * H : ℕ) : ℤ) := by
        have hni : ¬ ((∑ a : Fin D, c i a * (lo a : ℤ)) % (N : ℤ) < ((D * L * H : ℕ) : ℤ) ∨
            (N : ℤ) - ((D * L * H : ℕ) : ℤ) ≤ (∑ a : Fin D, c i a * (lo a : ℤ)) % (N : ℤ)) :=
          fun h ↦ hnotbad ⟨i, h⟩
        rw [not_or, not_lt, not_le] at hni
        exact hni
      rw [ediv_eq_of_good_rem (Int.natCast_pos.mpr hN1)
        (abs_linForm_sub_le (hcL i) hv) hgood_i.1 hgood_i.2]
    rw [hbox_eq]
    set Sbox : ℝ := ∑ v ∈ latticeBox lo H, ∏ i : Fin t,
      gyMajorantInt m W R
        ((W : ℤ) * (∑ a : Fin D, c i a * (v a : ℤ)) + (b : ℤ) - (W : ℤ) * (N : ℤ) * q i)
    have hcorr := hbox_corr q lo
    have h1 := (abs_sub_le_iff.mp hcorr).1
    have h2 := (abs_sub_le_iff.mp hcorr).2
    have hcancel : ((H : ℝ) ^ D)⁻¹ * Sbox * (H : ℝ) ^ D = Sbox := by
      rw [mul_comm (((H : ℝ) ^ D)⁻¹), mul_assoc, inv_mul_cancel₀ hHD_pos.ne', mul_one]
    exact ⟨by have := mul_le_mul_of_nonneg_right (show 1 - ε ≤ ((H : ℝ) ^ D)⁻¹ * Sbox by linarith)
                hHD_pos.le; linarith,
           by have := mul_le_mul_of_nonneg_right (show ((H : ℝ) ^ D)⁻¹ * Sbox ≤ 1 + ε by linarith)
                hHD_pos.le; linarith⟩
  have hgood_lo : (goodU.card : ℝ) * (1 - ε) * (H : ℝ) ^ D ≤
      ∑ u ∈ goodU, ∑ v ∈ latticeBox (fun a ↦ (u a).val * H) H, F v := by
    calc (goodU.card : ℝ) * (1 - ε) * (H : ℝ) ^ D
        = ∑ _u ∈ goodU, ((1 - ε) * (H : ℝ) ^ D) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ u ∈ goodU, ∑ v ∈ latticeBox (fun a ↦ (u a).val * H) H, F v :=
          Finset.sum_le_sum fun u hu ↦ (hgood_box u hu).1
  have hgood_up : (∑ u ∈ goodU, ∑ v ∈ latticeBox (fun a ↦ (u a).val * H) H, F v) ≤
      (goodU.card : ℝ) * (1 + ε) * (H : ℝ) ^ D := by
    calc (∑ u ∈ goodU, ∑ v ∈ latticeBox (fun a ↦ (u a).val * H) H, F v)
        ≤ ∑ _u ∈ goodU, ((1 + ε) * (H : ℝ) ^ D) :=
          Finset.sum_le_sum fun u hu ↦ (hgood_box u hu).2
      _ = (goodU.card : ℝ) * (1 + ε) * (H : ℝ) ^ D := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hbad_up : (∑ u ∈ badU, ∑ v ∈ latticeBox (fun a ↦ (u a).val * H) H, F v) ≤
      (badU.card : ℝ) * ((2 * (3 : ℝ) ^ T) * (H : ℝ) ^ D) := by
    calc (∑ u ∈ badU, ∑ v ∈ latticeBox (fun a ↦ (u a).val * H) H, F v)
        ≤ ∑ _u ∈ badU, ((2 * (3 : ℝ) ^ T) * (H : ℝ) ^ D) :=
          Finset.sum_le_sum fun u _ ↦ hbox_upper _
      _ = (badU.card : ℝ) * ((2 * (3 : ℝ) ^ T) * (H : ℝ) ^ D) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  let bdry_c : ℕ := (Q + 1) ^ D - Q ^ D
  have hbdry_card : bdry_c ≤ C_bdry * Q ^ (D - 1) := succ_pow_sub_pow_le hQ1 D
  have hbdry_up := bdry_sum_le_card_mul hQ1 hH1 hQH hN_sub_H hF_nn hbox_upper
  have hgood_le : (goodU.card : ℝ) * (H : ℝ) ^ D ≤ (N : ℝ) ^ D := by
    have hnat : goodU.card * H ^ D ≤ N ^ D := calc
      goodU.card * H ^ D ≤ Q ^ D * H ^ D := Nat.mul_le_mul_right _ (by omega)
      _ = (Q * H) ^ D := (Nat.mul_pow Q H D).symm
      _ ≤ N ^ D := Nat.pow_le_pow_left hQH D
    exact_mod_cast hnat
  have hN_le : (N : ℝ) ^ D ≤ ((goodU.card + (badU.card + bdry_c) : ℕ) : ℝ) * (H : ℝ) ^ D := by
    have hle : Q ^ D ≤ (Q + 1) ^ D := Nat.pow_le_pow_left (Nat.le_succ Q) D
    have h1 : N ^ D ≤ ((Q + 1) * H) ^ D := Nat.pow_le_pow_left hN_lt.le D
    have hsum : goodU.card + (badU.card + bdry_c) = (Q + 1) ^ D := by dsimp only [bdry_c]; omega
    rw [Nat.mul_pow, ← hsum] at h1
    exact_mod_cast h1
  have herr_scaled : ((badU.card + bdry_c : ℕ) : ℝ) * ((H : ℝ) ^ D / (N : ℝ) ^ D) *
      (2 * (3 : ℝ) ^ T) ≤ η / 2 := by
    have hcard_le : ((badU.card + bdry_c : ℕ) : ℝ) ≤
        ((C_bad + C_bdry : ℕ) : ℝ) * (Q : ℝ) ^ (D - 1) := by
      have hnat : badU.card + bdry_c ≤ (C_bad + C_bdry) * Q ^ (D - 1) := by
        rw [add_mul]; exact Nat.add_le_add hbad_card hbdry_card
      exact_mod_cast hnat
    have hpow_div : (Q : ℝ) ^ (D - 1) * ((Q : ℝ) ^ D)⁻¹ = (Q : ℝ)⁻¹ := by
      have hQD : (Q : ℝ) ^ D = (Q : ℝ) ^ (D - 1) * (Q : ℝ) := by
        conv_lhs => rw [show D = (D - 1) + 1 by omega, pow_succ]
      rw [hQD, mul_inv_rev, ← mul_assoc, mul_comm ((Q : ℝ) ^ (D - 1)) ((Q : ℝ)⁻¹),
        mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hQ_pos.ne'), mul_one]
    have hfrac : ((badU.card + bdry_c : ℕ) : ℝ) * ((H : ℝ) ^ D / (N : ℝ) ^ D) ≤
        ((C_bad + C_bdry : ℕ) : ℝ) / (Q : ℝ) := by
      calc ((badU.card + bdry_c : ℕ) : ℝ) * ((H : ℝ) ^ D / (N : ℝ) ^ D)
          ≤ (((C_bad + C_bdry : ℕ) : ℝ) * (Q : ℝ) ^ (D - 1)) * ((Q : ℝ) ^ D)⁻¹ :=
            mul_le_mul hcard_le hHD_div_ND (by positivity) (by positivity)
        _ = ((C_bad + C_bdry : ℕ) : ℝ) / (Q : ℝ) := by
            rw [mul_assoc, hpow_div, div_eq_mul_inv]
    calc ((badU.card + bdry_c : ℕ) : ℝ) * ((H : ℝ) ^ D / (N : ℝ) ^ D) * (2 * (3 : ℝ) ^ T)
        ≤ (((C_bad + C_bdry : ℕ) : ℝ) / (Q : ℝ)) * (2 * (3 : ℝ) ^ T) :=
          mul_le_mul_of_nonneg_right hfrac (by positivity)
      _ = ((C_bad + C_bdry : ℕ) : ℝ) * (2 * (3 : ℝ) ^ T) / (Q : ℝ) := by ring
      _ ≤ η / 2 := hC_bound
  have h3T : (1 : ℝ) ≤ 2 * (3 : ℝ) ^ T := by
    have : (1 : ℝ) ≤ (3 : ℝ) ^ T := one_le_pow₀ (by norm_num)
    linarith
  exact combine_box_bounds hND_pos hε_pos.le hε_le1 hε_le_half h3T hsplit hgood_lo hgood_up
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun v _ ↦ hF_nn v) hbad_up
    (Finset.sum_nonneg fun v _ ↦ hF_nn v) hbdry_up hgood_le hN_le herr_scaled

end Dynamics
