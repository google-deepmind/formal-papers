/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.GroupTheory.Coxeter.InvolutionBruhat

import TauCeti.GroupTheory.Coxeter.StrongExchange

/-!
# Bruhat Subword Cancellation and Reflection Action on Involutions

Develops Coxeter Bruhat subword cancellation for pairs sharing a right or left ascent, together
with Incitti's simple-reflection step operator `InvolutionBruhat.reflStep` on involutions in
symmetric groups and its effect on Coxeter length, cycle count, and `ellHat`.

## Main declarations

* `CoxeterSystem.bruhatLE_of_bruhatLE_mul_simple_of_not_isRightDescent`,
  `CoxeterSystem.bruhatLE_of_bruhatLE_simple_mul_of_not_isLeftDescent`: Bruhat subword
  cancellation when a simple reflection is an ascent of both endpoints.
* `Equiv.Perm.transposition_mul_eq_mul_transposition_iff_of_involutive`,
  `Equiv.Perm.cycCount_mul_transposition_of_comm`,
  `Equiv.Perm.two_mul_ellHat_eq_length_add_cycCount`,
  `Equiv.Perm.ellHat_mul_transposition_of_comm`,
  `Equiv.Perm.isLeftDescent_mul_transposition_of_ne`,
  `Equiv.Perm.cycCount_conj_transposition_of_ne`,
  `Equiv.Perm.ellHat_conj_transposition_of_ne`: action of right-descent simple reflections on
  involution cycle counts and `ellHat`.
* `Equiv.Perm.InvolutionBruhat.reflStep` and its order, length, descent, and `ellHat` API
  (`reflStep_val_of_comm`, `reflStep_val_of_ne`, `reflStep_invol`, `reflStep_ellHat_add_one`,
  `reflStep_length_lt`, `not_isRightDescent_reflStep`, `reflStep_lt`,
  `le_reflStep_of_not_isRightDescent`, `reflStep_lt_reflStep`,
  `isRightDescent_reflStep_of_not`, `le_of_reflStep_le`, `le_of_conj_le_of_isRightDescent`).

## References

* Michael Coopman, Zachary Hamaker, *Involutions under Bruhat order and labeled Motzkin paths*,
  arXiv:2106.06021 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace CoxeterSystem

/-- Subword cancellation on the right: if `u ≤ w * s_i` and `i` is a right ascent of both `w` and
`u`, then `u ≤ w`. -/
theorem bruhatLE_of_bruhatLE_mul_simple_of_not_isRightDescent {B W : Type*} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {u w : W} {i : B}
    (h : cs.BruhatLE u (w * cs.simple i)) (hw : ¬ cs.IsRightDescent w i)
    (hu : ¬ cs.IsRightDescent u i) : cs.BruhatLE u w := by
  obtain ⟨ω, hωred, hωprod⟩ := cs.exists_isReduced w
  have hωi_prod : cs.wordProd (ω ++ [i]) = w * cs.simple i := by
    rw [cs.wordProd_append, cs.wordProd_singleton, ← hωprod]
  have hωi_red : cs.IsReduced (ω ++ [i]) := by
    rw [IsReduced, hωi_prod, cs.not_isRightDescent_iff.mp hw, List.length_append,
      List.length_singleton, ← hωred.eq, ← hωprod]
  obtain ⟨α, hαsub, hαprod, hαlen⟩ :=
    h.exists_sublist_wordProd_eq_length_eq (ω ++ [i]) hωi_prod
  obtain ⟨α₁, α₂, rfl, hα₁, hα₂⟩ := List.sublist_append_iff.mp hαsub
  rcases List.sublist_singleton.mp hα₂ with rfl | rfl
  · rw [List.append_nil] at hαprod; rw [hωprod, ← hαprod]
    exact cs.bruhatLE_wordProd_of_sublist hωred hα₁
  · have hprod : cs.wordProd α₁ = u * cs.simple i := by
      rw [← hαprod, cs.wordProd_append, cs.wordProd_singleton, mul_assoc,
        cs.simple_mul_simple_self, mul_one]
    have hle := cs.length_wordProd_le α₁
    rw [hprod, cs.not_isRightDescent_iff.mp hu] at hle
    rw [List.length_append, List.length_singleton] at hαlen; omega

/-- Subword cancellation on the left: if `u ≤ s_i * w` and `i` is a left ascent of both `w` and
`u`, then `u ≤ w`. -/
theorem bruhatLE_of_bruhatLE_simple_mul_of_not_isLeftDescent {B W : Type*} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {u w : W} {i : B}
    (h : cs.BruhatLE u (cs.simple i * w)) (hw : ¬ cs.IsLeftDescent w i)
    (hu : ¬ cs.IsLeftDescent u i) : cs.BruhatLE u w := by
  have hinv : cs.BruhatLE u⁻¹ (w⁻¹ * cs.simple i) := by
    simpa only [mul_inv_rev, cs.inv_simple] using h.inv
  simpa using (cs.bruhatLE_of_bruhatLE_mul_simple_of_not_isRightDescent hinv
    (cs.isRightDescent_inv_iff.not.mpr hw) (cs.isRightDescent_inv_iff.not.mpr hu)).inv

end CoxeterSystem

namespace Equiv.Perm

open TauCeti TauCeti.BraidGroup

section InvolutionDescent

private theorem transposition_apply_apply {n : ℕ} (i : Fin (n - 1)) (x : Fin n) :
    transposition i (transposition i x) = x := by
  rw [← mul_apply, transposition_mul_self, one_apply]

private theorem perm_inv_of_involutive {α : Type*} {w : Perm α} (hw : Function.Involutive w) :
    w⁻¹ = w := ext fun x ↦ (Equiv.symm_apply_eq w).mpr (hw x).symm

private theorem transposition_lt_self_iff {n : ℕ} {i : Fin (n - 1)} {x : Fin n} :
    transposition i x < x ↔ x = strandSucc i := by
  constructor
  · intro h; rw [Fin.lt_def, val_transposition_apply] at h
    split_ifs at h with h1 h2 <;>
      first | exact Fin.ext (by simpa [val_strandSucc] using h2) | omega
  · rintro rfl; rw [transposition_apply_strandSucc, Fin.lt_def, val_strand, val_strandSucc]; omega

private theorem lt_transposition_of_lt_of_ne {n : ℕ} {i : Fin (n - 1)} {x y : Fin n}
    (hxy : x < y) (hne : ¬ (x = strand i ∧ y = strandSucc i)) :
    transposition i x < transposition i y := by
  by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hgt
  · exact hxy.ne ((transposition i).injective heq.symm)
  · exact hne (eq_strand_of_transposition_lt hxy hgt)

private theorem transposition_comm_of_maps {n : ℕ} (w : Perm (Fin n)) (i : Fin (n - 1))
    (h : (w (strand i) = strand i ∧ w (strandSucc i) = strandSucc i) ∨
         (w (strand i) = strandSucc i ∧ w (strandSucc i) = strand i)) :
    transposition i * w = w * transposition i := by
  ext x; rw [mul_apply, mul_apply, transposition_eq_swap]
  by_cases hxa : x = strand i
  · subst hxa; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, Equiv.swap_apply_left, h2]
    · rw [h1, Equiv.swap_apply_right, Equiv.swap_apply_left, h2]
  · by_cases hxb : x = strandSucc i
    · subst hxb; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h2, Equiv.swap_apply_right, h1]
      · rw [h2, Equiv.swap_apply_left, Equiv.swap_apply_right, h1]
    · have hne : w x ≠ strand i ∧ w x ≠ strandSucc i := by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨fun e ↦ hxa (w.injective (e.trans h1.symm)),
            fun e ↦ hxb (w.injective (e.trans h2.symm))⟩
        · exact ⟨fun e ↦ hxb (w.injective (e.trans h2.symm)),
            fun e ↦ hxa (w.injective (e.trans h1.symm))⟩
      rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hne.1 hne.2]

private theorem ne_comm_conj_of_ne {n : ℕ} {w : Perm (Fin n)} {i : Fin (n - 1)}
    (h : transposition i * w ≠ w * transposition i) :
    transposition i * (transposition i * w * transposition i) ≠
      (transposition i * w * transposition i) * transposition i := fun heq ↦ h <| by
  have h1 : transposition i * (transposition i * w * transposition i) = w * transposition i := by
    simp only [← mul_assoc, transposition_mul_self, one_mul]
  have h2 : transposition i * w * transposition i * transposition i = transposition i * w := by
    rw [mul_assoc, transposition_mul_self, mul_one]
  rw [h1, h2] at heq; exact heq.symm

/-- An involution `w` with a right descent at `i` commutes with `s_i` if and only if `w` swaps
`strand i` and `strandSucc i`. -/
theorem transposition_mul_eq_mul_transposition_iff_of_involutive {n : ℕ} {w : Perm (Fin n)}
    (hw : Function.Involutive w) {i : Fin (n - 1)}
    (hdesc : (permCoxeterSystem n).IsRightDescent w i) :
    transposition i * w = w * transposition i ↔
      w (strand i) = strandSucc i ∧ w (strandSucc i) = strand i := by
  refine ⟨fun hcomm ↦ ?_, fun h ↦ transposition_comm_of_maps w i (Or.inr h)⟩
  have h1 : w (strand i) = strandSucc i := transposition_lt_self_iff.mp <| by
    have happ := DFunLike.congr_fun hcomm (strand i)
    simp only [mul_apply, transposition_apply_strand] at happ
    rw [happ]; exact isRightDescent_permCoxeterSystem_iff.mp hdesc
  exact ⟨h1, by rw [← h1, hw (strand i)]⟩

private theorem involutive_mul_transposition_of_comm {n : ℕ} {w : Perm (Fin n)}
    (hw : Function.Involutive w) {i : Fin (n - 1)}
    (hcomm : transposition i * w = w * transposition i) :
    Function.Involutive (w * transposition i) := fun x ↦ by
  change w ((transposition i * w) (transposition i x)) = x
  rw [hcomm]; simp only [mul_apply, transposition_apply_apply]; exact hw x

private theorem involutive_conj_transposition {n : ℕ} {w : Perm (Fin n)}
    (hw : Function.Involutive w) (i : Fin (n - 1)) :
    Function.Involutive (transposition i * w * transposition i) := fun x ↦ by
  simp only [mul_apply, transposition_apply_apply]
  rw [hw (transposition i x), transposition_apply_apply]

/-- When an involution `w` has a right descent at `i` and commutes with `s_i`, right multiplication
by `s_i` drops `cycCount` by `1`. -/
theorem cycCount_mul_transposition_of_comm {n : ℕ} {w : Perm (Fin n)}
    (hw : Function.Involutive w) {i : Fin (n - 1)}
    (hdesc : (permCoxeterSystem n).IsRightDescent w i)
    (hcomm : transposition i * w = w * transposition i) :
    (w * transposition i).cycCount + 1 = w.cycCount := by
  obtain ⟨h1, h2⟩ := (transposition_mul_eq_mul_transposition_iff_of_involutive hw hdesc).mp hcomm
  have hmem : (strand i, strandSucc i) ∈ w.cycPairs :=
    mem_cycPairs_iff.mpr ⟨Fin.lt_def.mpr (by simp), h1⟩
  have herase : (w * transposition i).cycPairs = w.cycPairs.erase (strand i, strandSucc i) := by
    ext ⟨x, y⟩; rw [Finset.mem_erase, mem_cycPairs_iff, mem_cycPairs_iff]; dsimp only
    constructor
    · rintro ⟨hxy, hwx⟩
      by_cases hxa : x = strand i
      · subst hxa; simp only [mul_apply, transposition_apply_strand, h2] at hwx
        exact absurd hwx hxy.ne
      · by_cases hxb : x = strandSucc i
        · subst hxb; simp only [mul_apply, transposition_apply_strandSucc, h1] at hwx
          exact absurd hwx hxy.ne
        · rw [mul_apply, transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hxa hxb] at hwx
          exact ⟨fun h ↦ hxa (congrArg Prod.fst h), hxy, hwx⟩
    · rintro ⟨hne, hxy, hwx⟩
      have hxa : x ≠ strand i := fun h ↦ hne (Prod.ext h (by rw [← h, hwx] at h1; exact h1))
      have hxb : x ≠ strandSucc i := by
        rintro rfl; rw [← hwx, h2, Fin.lt_def, val_strand, val_strandSucc] at hxy; omega
      refine ⟨hxy, ?_⟩
      rw [mul_apply, transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hxa hxb, hwx]
  rw [cycCount_def, cycCount_def, herase]; exact Finset.card_erase_add_one hmem

/-- For any involution `w : Perm (Fin n)`, `2 * ellHat w = ℓ(w) + c(w)`. -/
theorem two_mul_ellHat_eq_length_add_cycCount {n : ℕ} {w : Perm (Fin n)}
    (hw : Function.Involutive w) :
    2 * ellHat w = (permCoxeterSystem n).length w + w.cycCount := by
  have h := two_mul_card_visibleInversions_of_involutive hw; rw [Finset.inversions_univ] at h
  rw [ellHat_eq_card_visibleInversions hw, permCoxeterSystem_length_eq_card_inversion, h]

/-- When an involution `w` has a right descent at `i` and commutes with `s_i`, right multiplication
by `s_i` drops `ellHat` by `1`. -/
theorem ellHat_mul_transposition_of_comm {n : ℕ} {w : Perm (Fin n)}
    (hw : Function.Involutive w) {i : Fin (n - 1)}
    (hdesc : (permCoxeterSystem n).IsRightDescent w i)
    (hcomm : transposition i * w = w * transposition i) :
    ellHat (w * transposition i) + 1 = ellHat w := by
  have h1 := two_mul_ellHat_eq_length_add_cycCount hw
  have h2 := two_mul_ellHat_eq_length_add_cycCount (involutive_mul_transposition_of_comm hw hcomm)
  have hlen := (permCoxeterSystem n).isRightDescent_iff.mp hdesc
  rw [permCoxeterSystem_simple] at hlen
  have hcyc := cycCount_mul_transposition_of_comm hw hdesc hcomm; omega

/-- When an involution `w` has a right descent at `i` and does not commute with `s_i`, `i` is a
left descent of `w * s_i`. -/
theorem isLeftDescent_mul_transposition_of_ne {n : ℕ} {w : Perm (Fin n)}
    (hw : Function.Involutive w) {i : Fin (n - 1)}
    (hdesc : (permCoxeterSystem n).IsRightDescent w i)
    (hnc : transposition i * w ≠ w * transposition i) :
    (permCoxeterSystem n).IsLeftDescent (w * transposition i) i := by
  rw [isLeftDescent_permCoxeterSystem_iff]
  have hinv : (w * transposition i)⁻¹ = transposition i * w := by
    rw [mul_inv_rev, transposition_eq_swap, Equiv.swap_inv, ← transposition_eq_swap,
      perm_inv_of_involutive hw]
  rw [hinv, mul_apply, mul_apply]
  exact lt_transposition_of_lt_of_ne (isRightDescent_permCoxeterSystem_iff.mp hdesc)
    fun ⟨h2, h1⟩ ↦ hnc (transposition_comm_of_maps w i (Or.inr ⟨h1, h2⟩))

/-- When an involution `w` does not commute with `s_i`, conjugating by `s_i` preserves
`cycCount`. -/
theorem cycCount_conj_transposition_of_ne {n : ℕ} {w : Perm (Fin n)}
    (hw : Function.Involutive w) {i : Fin (n - 1)}
    (hnc : transposition i * w ≠ w * transposition i) :
    (transposition i * w * transposition i).cycCount = w.cycCount := by
  let s := transposition i; let w' := s * w * s; have hw' := involutive_conj_transposition hw i
  have hnp : ¬ (w (strand i) = strandSucc i ∧ w (strandSucc i) = strand i) :=
    fun h ↦ hnc (transposition_comm_of_maps w i (Or.inr h))
  have hnp' : ¬ (w' (strand i) = strandSucc i ∧ w' (strandSucc i) = strand i) := fun ⟨h1, h2⟩ ↦
    hnp ⟨by simpa [w', s, mul_apply, transposition_apply_strand,
        transposition_apply_strandSucc, transposition_apply_apply] using congrArg s h2,
      by simpa [w', s, mul_apply, transposition_apply_strand,
        transposition_apply_strandSucc, transposition_apply_apply] using congrArg s h1⟩
  rw [cycCount_def, cycCount_def]
  refine (Finset.card_bij (fun p _ ↦ (s p.1, s p.2)) ?_ ?_ ?_).symm
  · intro ⟨x, y⟩ hp; rw [mem_cycPairs_iff] at hp ⊢; dsimp only at hp ⊢
    exact ⟨lt_transposition_of_lt_of_ne hp.1 fun ⟨h1, h2⟩ ↦ by
        subst h1 h2; exact hnp ⟨hp.2, by rw [← hp.2, hw]⟩,
      by simp only [s, mul_apply, transposition_apply_apply, hp.2]⟩
  · intro ⟨_, _⟩ _ ⟨_, _⟩ _ heq
    obtain ⟨hx, hy⟩ := Prod.mk.inj heq; exact Prod.ext (s.injective hx) (s.injective hy)
  · intro ⟨u, v⟩ hq; rw [mem_cycPairs_iff] at hq; dsimp only at hq
    refine ⟨(s u, s v), mem_cycPairs_iff.mpr ⟨lt_transposition_of_lt_of_ne hq.1
      fun ⟨h1, h2⟩ ↦ by subst h1 h2; exact hnp' ⟨hq.2, by rw [← hq.2, hw']⟩,
      by simpa [w', s, mul_apply, transposition_apply_apply] using congrArg s hq.2⟩,
      by ext <;> simp [s, transposition_apply_apply]⟩

/-- When an involution `w` has a right descent at `i` and does not commute with `s_i`, conjugating
by `s_i` drops `ellHat` by `1`. -/
theorem ellHat_conj_transposition_of_ne {n : ℕ} {w : Perm (Fin n)}
    (hw : Function.Involutive w) {i : Fin (n - 1)}
    (hdesc : (permCoxeterSystem n).IsRightDescent w i)
    (hnc : transposition i * w ≠ w * transposition i) :
    ellHat (transposition i * w * transposition i) + 1 = ellHat w := by
  have h1 := two_mul_ellHat_eq_length_add_cycCount hw
  have h2 := two_mul_ellHat_eq_length_add_cycCount (involutive_conj_transposition hw i)
  have hlen1 := (permCoxeterSystem n).isRightDescent_iff.mp hdesc
  have hlen2 := (permCoxeterSystem n).isLeftDescent_iff.mp
    (isLeftDescent_mul_transposition_of_ne hw hdesc hnc)
  rw [permCoxeterSystem_simple] at hlen1 hlen2; rw [← mul_assoc] at hlen2
  have hcyc := cycCount_conj_transposition_of_ne hw hnc; omega

end InvolutionDescent

namespace InvolutionBruhat

open TauCeti TauCeti.BraidGroup

private theorem isLeftDescent_iff_right {n : ℕ} (σ : InvolutionBruhat n) {i : Fin (n - 1)} :
    (permCoxeterSystem n).IsLeftDescent σ.val i ↔
      (permCoxeterSystem n).IsRightDescent σ.val i := by
  rw [← CoxeterSystem.isRightDescent_inv_iff, σ.inv_eq_self]

private theorem not_isRightDescent_mul_s {n : ℕ} {w : Perm (Fin n)} {i : Fin (n - 1)}
    (h : (permCoxeterSystem n).IsRightDescent w i) :
    ¬ (permCoxeterSystem n).IsRightDescent (w * transposition i) i := by
  simpa [permCoxeterSystem_simple] using
    (permCoxeterSystem n).isRightDescent_iff_not_isRightDescent_mul.mp h

private theorem not_isLeftDescent_s_mul {n : ℕ} {w : Perm (Fin n)} {i : Fin (n - 1)}
    (h : (permCoxeterSystem n).IsLeftDescent w i) :
    ¬ (permCoxeterSystem n).IsLeftDescent (transposition i * w) i := by
  simpa [permCoxeterSystem_simple] using
    (permCoxeterSystem n).isLeftDescent_iff_not_isLeftDescent_mul.mp h

private theorem ble_mul_s_desc {n : ℕ} {u v : Perm (Fin n)} {i : Fin (n - 1)}
    (h : (permCoxeterSystem n).BruhatLE u v) (hv : (permCoxeterSystem n).IsRightDescent v i) :
    (permCoxeterSystem n).BruhatLE (u * transposition i) v := by
  simpa [permCoxeterSystem_simple] using h.mul_simple_of_isRightDescent i hv

private theorem ble_s_mul_desc {n : ℕ} {u v : Perm (Fin n)} {i : Fin (n - 1)}
    (h : (permCoxeterSystem n).BruhatLE u v) (hv : (permCoxeterSystem n).IsLeftDescent v i) :
    (permCoxeterSystem n).BruhatLE (transposition i * u) v := by
  simpa [permCoxeterSystem_simple] using h.simple_mul_of_isLeftDescent i hv

private theorem ble_s_mul_s_mul_desc {n : ℕ} {u v : Perm (Fin n)} {i : Fin (n - 1)}
    (h : (permCoxeterSystem n).BruhatLE u v) (hu : (permCoxeterSystem n).IsLeftDescent u i) :
    (permCoxeterSystem n).BruhatLE (transposition i * u) (transposition i * v) := by
  simpa [permCoxeterSystem_simple] using h.simple_mul_simple_mul_of_isLeftDescent hu

private theorem ble_mul_s_asc {n : ℕ} {u v : Perm (Fin n)} {i : Fin (n - 1)}
    (h : (permCoxeterSystem n).BruhatLE u v) (hv : ¬ (permCoxeterSystem n).IsRightDescent v i) :
    (permCoxeterSystem n).BruhatLE (u * transposition i) (v * transposition i) := by
  simpa [permCoxeterSystem_simple] using h.mul_simple_of_not_isRightDescent i hv

private theorem ble_s_mul_asc {n : ℕ} {u v : Perm (Fin n)} {i : Fin (n - 1)}
    (h : (permCoxeterSystem n).BruhatLE u v) (hv : ¬ (permCoxeterSystem n).IsLeftDescent v i) :
    (permCoxeterSystem n).BruhatLE (transposition i * u) (transposition i * v) := by
  simpa [permCoxeterSystem_simple] using h.simple_mul_of_not_isLeftDescent i hv

private theorem ble_cancel_r {n : ℕ} {u v : Perm (Fin n)} {i : Fin (n - 1)}
    (h : (permCoxeterSystem n).BruhatLE u (v * transposition i))
    (hv : ¬ (permCoxeterSystem n).IsRightDescent v i)
    (hu : ¬ (permCoxeterSystem n).IsRightDescent u i) :
    (permCoxeterSystem n).BruhatLE u v :=
  (permCoxeterSystem n).bruhatLE_of_bruhatLE_mul_simple_of_not_isRightDescent
    (by simpa [permCoxeterSystem_simple] using h) hv hu

private theorem ble_cancel_l {n : ℕ} {u v : Perm (Fin n)} {i : Fin (n - 1)}
    (h : (permCoxeterSystem n).BruhatLE u (transposition i * v))
    (hv : ¬ (permCoxeterSystem n).IsLeftDescent v i)
    (hu : ¬ (permCoxeterSystem n).IsLeftDescent u i) :
    (permCoxeterSystem n).BruhatLE u v :=
  (permCoxeterSystem n).bruhatLE_of_bruhatLE_simple_mul_of_not_isLeftDescent
    (by simpa [permCoxeterSystem_simple] using h) hv hu

/-- Incitti's reflection-step action of a simple transposition `s_i` on an involution `σ`:
returns `σ * s_i` when `s_i` commutes with `σ`, and `s_i * σ * s_i` otherwise. -/
noncomputable def reflStep {n : ℕ} (σ : InvolutionBruhat n) (i : Fin (n - 1)) :
    InvolutionBruhat n := by
  classical
  exact if hcomm : transposition i * σ.val = σ.val * transposition i then
    ⟨σ.val * transposition i, Perm.ext fun x ↦ by
      simpa [mul_apply] using involutive_mul_transposition_of_comm σ.involutive hcomm x⟩
  else
    ⟨transposition i * σ.val * transposition i, Perm.ext fun x ↦ by
      simpa [mul_apply] using involutive_conj_transposition σ.involutive i x⟩

/-- Underlying permutation of `reflStep σ i` when `s_i` commutes with `σ`. -/
theorem reflStep_val_of_comm {n : ℕ} (σ : InvolutionBruhat n) (i : Fin (n - 1))
    (hcomm : transposition i * σ.val = σ.val * transposition i) :
    (reflStep σ i).val = σ.val * transposition i := by classical simp [reflStep, hcomm]

/-- Underlying permutation of `reflStep σ i` when `s_i` does not commute with `σ`. -/
theorem reflStep_val_of_ne {n : ℕ} (σ : InvolutionBruhat n) (i : Fin (n - 1))
    (hnc : transposition i * σ.val ≠ σ.val * transposition i) :
    (reflStep σ i).val = transposition i * σ.val * transposition i := by
  classical simp [reflStep, hnc]

/-- Applying `reflStep · i` twice recovers the original involution. -/
@[simp]
theorem reflStep_invol {n : ℕ} (ρ' : InvolutionBruhat n) (i : Fin (n - 1)) :
    reflStep (reflStep ρ' i) i = ρ' := by
  ext x
  by_cases hcomm : transposition i * ρ'.val = ρ'.val * transposition i
  · have hcomm' : transposition i * (reflStep ρ' i).val =
        (reflStep ρ' i).val * transposition i := by
      rw [reflStep_val_of_comm ρ' i hcomm, ← mul_assoc, hcomm, mul_assoc]
    rw [reflStep_val_of_comm _ i hcomm', reflStep_val_of_comm ρ' i hcomm,
      mul_transposition_mul_self]
  · have hnc' : transposition i * (reflStep ρ' i).val ≠
        (reflStep ρ' i).val * transposition i := by
      rw [reflStep_val_of_ne ρ' i hcomm]; exact ne_comm_conj_of_ne hcomm
    rw [reflStep_val_of_ne _ i hnc', reflStep_val_of_ne ρ' i hcomm]
    simp [mul_assoc, transposition_apply_apply]

/-- A right descent `i` of `σ` makes `reflStep σ i` drop `ellHat` by `1`. -/
theorem reflStep_ellHat_add_one {n : ℕ} {σ : InvolutionBruhat n} {i : Fin (n - 1)}
    (hdesc : (permCoxeterSystem n).IsRightDescent σ.val i) :
    (reflStep σ i).ellHat + 1 = σ.ellHat := by
  by_cases hcomm : transposition i * σ.val = σ.val * transposition i
  · rw [ellHat_def, ellHat_def, reflStep_val_of_comm σ i hcomm]
    exact ellHat_mul_transposition_of_comm σ.involutive hdesc hcomm
  · rw [ellHat_def, ellHat_def, reflStep_val_of_ne σ i hcomm]
    exact ellHat_conj_transposition_of_ne σ.involutive hdesc hcomm

/-- A right descent `i` of `σ` strictly decreases Coxeter length under `reflStep σ i`. -/
theorem reflStep_length_lt {n : ℕ} {σ : InvolutionBruhat n} {i : Fin (n - 1)}
    (hdesc : (permCoxeterSystem n).IsRightDescent σ.val i) :
    (permCoxeterSystem n).length (reflStep σ i).val < (permCoxeterSystem n).length σ.val := by
  have h1 := (permCoxeterSystem n).isRightDescent_iff.mp hdesc; rw [permCoxeterSystem_simple] at h1
  by_cases hcomm : transposition i * σ.val = σ.val * transposition i
  · rw [reflStep_val_of_comm σ i hcomm]; omega
  · rw [reflStep_val_of_ne σ i hcomm, mul_assoc]
    have h2 := (permCoxeterSystem n).isLeftDescent_iff.mp
      (isLeftDescent_mul_transposition_of_ne σ.involutive hdesc hcomm)
    rw [permCoxeterSystem_simple] at h2; omega

/-- If `i` is a right descent of `σ`, then `i` is a right ascent of `reflStep σ i`. -/
theorem not_isRightDescent_reflStep {n : ℕ} {σ : InvolutionBruhat n} {i : Fin (n - 1)}
    (hdesc : (permCoxeterSystem n).IsRightDescent σ.val i) :
    ¬ (permCoxeterSystem n).IsRightDescent (reflStep σ i).val i := by
  by_cases hcomm : transposition i * σ.val = σ.val * transposition i
  · rw [reflStep_val_of_comm σ i hcomm]; exact not_isRightDescent_mul_s hdesc
  · have hnotleft := not_isLeftDescent_s_mul
      (isLeftDescent_mul_transposition_of_ne σ.involutive hdesc hcomm)
    rw [← mul_assoc, ← reflStep_val_of_ne σ i hcomm] at hnotleft
    exact fun h ↦ hnotleft ((isLeftDescent_iff_right (reflStep σ i)).mpr h)

/-- If `i` is a right descent of `σ`, then `reflStep σ i < σ` in Bruhat order. -/
theorem reflStep_lt {n : ℕ} {σ : InvolutionBruhat n} {i : Fin (n - 1)}
    (hdesc : (permCoxeterSystem n).IsRightDescent σ.val i) : reflStep σ i < σ := by
  rw [lt_iff]; refine ⟨?_, fun heq ↦ absurd (reflStep_ellHat_add_one hdesc)
    (by rw [ellHat_def, ellHat_def, heq]; omega)⟩
  have h1 := ble_mul_s_desc ((permCoxeterSystem n).bruhatLE_refl σ.val) hdesc
  by_cases hcomm : transposition i * σ.val = σ.val * transposition i
  · rwa [reflStep_val_of_comm σ i hcomm]
  · rw [reflStep_val_of_ne σ i hcomm]
    exact (ble_s_mul_desc ((permCoxeterSystem n).bruhatLE_refl (σ.val * transposition i))
      (isLeftDescent_mul_transposition_of_ne σ.involutive hdesc hcomm)).trans h1

/-- If `σ ≤ τ`, `i` is a right ascent of `σ`, and `i` is a right descent of `τ`, then
`σ ≤ reflStep τ i`. -/
theorem le_reflStep_of_not_isRightDescent {n : ℕ} {σ τ : InvolutionBruhat n}
    {i : Fin (n - 1)} (hle : σ ≤ τ) (hσ : ¬ (permCoxeterSystem n).IsRightDescent σ.val i)
    (hτ : (permCoxeterSystem n).IsRightDescent τ.val i) : σ ≤ reflStep τ i := by
  rw [le_iff] at hle ⊢; have hτ' := not_isRightDescent_reflStep hτ
  by_cases hcomm : transposition i * τ.val = τ.val * transposition i
  · rw [reflStep_val_of_comm τ i hcomm] at hτ' ⊢
    exact ble_cancel_r (by simpa [mul_transposition_mul_self] using hle) hτ' hσ
  · have hnotl := (isLeftDescent_iff_right (reflStep τ i)).not.mpr hτ'
    rw [reflStep_val_of_ne τ i hcomm] at hnotl ⊢
    have hle1 := ble_cancel_r (by simpa [mul_transposition_mul_self] using hle)
      (not_isRightDescent_mul_s hτ) hσ
    exact ble_cancel_l (by simpa [← mul_assoc, transposition_mul_self] using hle1)
      hnotl ((isLeftDescent_iff_right σ).not.mpr hσ)

/-- If `σ < τ` and both `σ` and `τ` have a right descent at `i`, then
`reflStep σ i < reflStep τ i`. -/
theorem reflStep_lt_reflStep {n : ℕ} {σ τ : InvolutionBruhat n} {i : Fin (n - 1)}
    (hlt : σ < τ) (hσ : (permCoxeterSystem n).IsRightDescent σ.val i)
    (hτ : (permCoxeterSystem n).IsRightDescent τ.val i) : reflStep σ i < reflStep τ i := by
  rw [lt_iff] at hlt ⊢; obtain ⟨hle, hne⟩ := hlt
  have hσ' := not_isRightDescent_reflStep hσ; have hτ' := not_isRightDescent_reflStep hτ
  refine ⟨?_, fun heq ↦ hne ?_⟩
  · by_cases hcσ : transposition i * σ.val = σ.val * transposition i <;>
        by_cases hcτ : transposition i * τ.val = τ.val * transposition i
    · rw [reflStep_val_of_comm σ i hcσ, reflStep_val_of_comm τ i hcτ, ← hcσ, ← hcτ]
      exact ble_s_mul_s_mul_desc hle ((isLeftDescent_iff_right σ).mpr hσ)
    · rw [reflStep_val_of_comm σ i hcσ] at hσ' ⊢; rw [reflStep_val_of_ne τ i hcτ] at hτ' ⊢
      have hsσ := ble_s_mul_s_mul_desc hle ((isLeftDescent_iff_right σ).mpr hσ)
      exact ble_cancel_r (by simpa [hcσ, mul_transposition_mul_self] using hsσ) hτ' hσ'
    · rw [reflStep_val_of_ne σ i hcσ, reflStep_val_of_comm τ i hcτ, ← hcτ, mul_assoc]
      exact ble_s_mul_s_mul_desc (ble_mul_s_desc hle hτ)
        (isLeftDescent_mul_transposition_of_ne σ.involutive hσ hcσ)
    · rw [reflStep_val_of_ne σ i hcσ, reflStep_val_of_ne τ i hcτ, mul_assoc]
      have h2 := ble_cancel_r
        (by simpa [mul_transposition_mul_self] using ble_mul_s_desc hle hτ)
        (not_isRightDescent_mul_s hτ) (not_isRightDescent_mul_s hσ)
      exact ble_s_mul_s_mul_desc h2 (isLeftDescent_mul_transposition_of_ne σ.involutive hσ hcσ)
  · have h := congrArg (fun x ↦ (reflStep x i).val) (InvolutionBruhat.ext heq)
    rwa [reflStep_invol, reflStep_invol] at h

/-- If `i` is a right ascent of `ρ'`, then `i` is a right descent of `reflStep ρ' i`. -/
theorem isRightDescent_reflStep_of_not {n : ℕ} {ρ' : InvolutionBruhat n}
    {i : Fin (n - 1)} (hnot : ¬ (permCoxeterSystem n).IsRightDescent ρ'.val i) :
    (permCoxeterSystem n).IsRightDescent (reflStep ρ' i).val i := by
  by_cases hcomm : transposition i * ρ'.val = ρ'.val * transposition i
  · rw [reflStep_val_of_comm ρ' i hcomm]
    have hnot' := hnot
    rw [(permCoxeterSystem n).isRightDescent_iff_not_isRightDescent_mul,
      permCoxeterSystem_simple] at hnot'; exact not_not.mp hnot'
  · rw [reflStep_val_of_ne ρ' i hcomm, isRightDescent_permCoxeterSystem_iff]
    have hasc : ρ'.val (strand i) < ρ'.val (strandSucc i) :=
      (lt_or_gt_of_ne (ρ'.val.injective.ne (strand_ne_strandSucc i))).resolve_right
        fun h ↦ hnot (isRightDescent_permCoxeterSystem_iff.mpr h)
    simp only [mul_apply, transposition_apply_strandSucc, transposition_apply_strand]
    exact lt_transposition_of_lt_of_ne hasc fun h ↦
      hcomm (transposition_comm_of_maps ρ'.val i (Or.inl h))

/-- Lifting Bruhat order across `reflStep · i` when `v` has a right descent at `i`. -/
theorem le_of_reflStep_le {n : ℕ} {u v : InvolutionBruhat n} {i : Fin (n - 1)}
    (hv : (permCoxeterSystem n).IsRightDescent v.val i)
    (h' : reflStep u i ≤ reflStep v i) : u ≤ v := by
  rw [le_iff] at h' ⊢
  have hv' := not_isRightDescent_reflStep hv
  have hnotl_v' := (isLeftDescent_iff_right (reflStep v i)).not.mpr hv'
  by_cases hcu : transposition i * u.val = u.val * transposition i <;>
      by_cases hcv : transposition i * v.val = v.val * transposition i
  · rw [reflStep_val_of_comm v i hcv] at hv'
    rw [reflStep_val_of_comm u i hcu, reflStep_val_of_comm v i hcv] at h'
    simpa [mul_transposition_mul_self] using ble_mul_s_asc h' hv'
  · rw [reflStep_val_of_ne v i hcv] at hnotl_v'
    rw [reflStep_val_of_comm u i hcu, reflStep_val_of_ne v i hcv, ← hcu] at h'
    have hlift : (permCoxeterSystem n).BruhatLE u.val (v.val * transposition i) := by
      simpa [← mul_assoc, transposition_mul_self] using ble_s_mul_asc h' hnotl_v'
    exact hlift.trans (ble_mul_s_desc ((permCoxeterSystem n).bruhatLE_refl v.val) hv)
  · rw [reflStep_val_of_comm v i hcv] at hv'
    rw [reflStep_val_of_ne u i hcu, reflStep_val_of_comm v i hcv] at h'
    have hlift1 : (permCoxeterSystem n).BruhatLE (transposition i * u.val) v.val := by
      simpa [mul_transposition_mul_self] using ble_mul_s_asc h' hv'
    simpa [← mul_assoc, transposition_mul_self] using
      ble_s_mul_desc hlift1 ((isLeftDescent_iff_right v).mpr hv)
  · rw [reflStep_val_of_ne v i hcv] at hv'
    rw [reflStep_val_of_ne u i hcu, reflStep_val_of_ne v i hcv] at h'
    have hlift1 : (permCoxeterSystem n).BruhatLE (transposition i * u.val)
        (transposition i * v.val) := by
      simpa [mul_transposition_mul_self] using ble_mul_s_asc h' hv'
    simpa [← mul_assoc, transposition_mul_self] using
      ble_s_mul_asc hlift1 (not_isLeftDescent_s_mul ((isLeftDescent_iff_right v).mpr hv))

/-- If `s_i * u * s_i ≤ v` and `i` is a right descent of `v`, then `u ≤ v`. -/
theorem le_of_conj_le_of_isRightDescent {n : ℕ} {u v : InvolutionBruhat n}
    {i : Fin (n - 1)} (hv : (permCoxeterSystem n).IsRightDescent v.val i)
    (hle : (permCoxeterSystem n).BruhatLE (transposition i * u.val * transposition i) v.val) :
    u ≤ v := by
  rw [le_iff]
  have h1 : (permCoxeterSystem n).BruhatLE (u.val * transposition i) v.val := by
    simpa [← mul_assoc, transposition_mul_self] using
      ble_s_mul_desc hle ((isLeftDescent_iff_right v).mpr hv)
  simpa [mul_transposition_mul_self] using ble_mul_s_desc h1 hv

end InvolutionBruhat

end Equiv.Perm
