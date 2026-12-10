/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar

/-!
# Joining two tracks at a common end

Two tracks that meet only at a common end join into one track. This file proves this and gives the
positions of the vertices in the joined list. It is used to build a third path from a cycle of `H`
to a branch in the result on nonlocal attachment paths.

## Main results

* `isTrackFrom_append`: two tracks meeting only at a common end form a track

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} [DecidableEq W] {H : SimpleGraph W}

omit [DecidableEq W] in
/-- The list `T₁ ++ T₂.tail` has length `|T₁| + |T₂| - 1`. -/
theorem length_append_tail (T₁ T₂ : List W) :
    (T₁ ++ T₂.tail).length = T₁.length + (T₂.length - 1) := by
  simp only [List.length_append, List.length_tail]

omit [DecidableEq W] in
/-- A vertex lies in `T₁ ++ T₂.tail` exactly when it lies in `T₁` or in `T₂.tail`. -/
theorem mem_append_tail {T₁ T₂ : List W} {z : W} :
    z ∈ T₁ ++ T₂.tail ↔ z ∈ T₁ ∨ z ∈ T₂.tail := List.mem_append

omit [DecidableEq W] in
/-- The first `|T₁|` entries of `T₁ ++ T₂.tail` are those of `T₁`. -/
theorem getElem_append_tail_left (T₁ T₂ : List W) (i : ℕ) (hi : i < T₁.length)
    (h : i < (T₁ ++ T₂.tail).length) : (T₁ ++ T₂.tail)[i] = T₁[i] :=
  List.getElem_append_left hi

omit [DecidableEq W] in
/-- If `T₁` is a track ending at `b` and `T₂` a track starting at `b`, then entry `|T₁| - 1 + k` of
`T₁ ++ T₂.tail` is entry `k` of `T₂`. For `k = 0` this is the common vertex `b`. -/
theorem getElem_append_tail_right {T₁ T₂ : List W} {a b d : W}
    (h₁ : IsTrackFrom H T₁ a b) (h₂ : IsTrackFrom H T₂ b d) (k : ℕ) (hk : k < T₂.length)
    (h : T₁.length - 1 + k < (T₁ ++ T₂.tail).length) :
    (T₁ ++ T₂.tail)[T₁.length - 1 + k] = T₂[k] := by
  classical
  have h1pos : 0 < T₁.length := List.length_pos_of_ne_nil h₁.ne_nil
  have h2pos : 0 < T₂.length := List.length_pos_of_ne_nil h₂.ne_nil
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have hb1 : T₁[T₁.length - 1]'(by omega) = b := by
      have h' := h₁.getLast?_eq
      rw [List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by omega : T₁.length - 1 < T₁.length)] at h'
      exact Option.some_injective _ h'
    have hb2 : T₂[0]'(by omega) = b := by
      have h' := h₂.head?_eq
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < T₂.length)] at h'
      exact Option.some_injective _ h'
    simp only [Nat.add_zero] at h ⊢
    rw [getElem_append_tail_left T₁ T₂ _ (by omega) h, hb1, hb2]
  · have hge : T₁.length ≤ T₁.length - 1 + k := by omega
    rw [List.getElem_append_right hge]
    have : T₁.length - 1 + k - T₁.length < T₂.tail.length := by
      rw [List.length_tail]; omega
    rw [List.getElem_tail]
    exact getElem_eq_of_index_eq T₂ (by omega) _ _

omit [DecidableEq W] in
/-- **Two tracks meeting only at a common end concatenate to a track.** -/
theorem isTrackFrom_append {T₁ T₂ : List W} {a b d : W}
    (h₁ : IsTrackFrom H T₁ a b) (h₂ : IsTrackFrom H T₂ b d)
    (hdisj : ∀ z ∈ T₁, z ∈ T₂ → z = b) :
    IsTrackFrom H (T₁ ++ T₂.tail) a d := by
  classical
  have h1pos : 0 < T₁.length := List.length_pos_of_ne_nil h₁.ne_nil
  have h2pos : 0 < T₂.length := List.length_pos_of_ne_nil h₂.ne_nil
  have hlen := length_append_tail T₁ T₂
  have hb1 : T₁[T₁.length - 1]'(by omega) = b := by
    have h' := h₁.getLast?_eq
    rw [List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by omega : T₁.length - 1 < T₁.length)] at h'
    exact Option.some_injective _ h'
  have hb2 : T₂[0]'(by omega) = b := by
    have h' := h₂.head?_eq
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < T₂.length)] at h'
    exact Option.some_injective _ h'
  have hbtail : b ∉ T₂.tail := by
    intro hmem
    obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hmem
    rw [List.length_tail] at hi
    rw [List.getElem_tail] at hie
    have := h₂.nodup.getElem_inj_iff (hi := (by omega : i + 1 < T₂.length))
      (hj := (by omega : 0 < T₂.length)) |>.mp (hie.trans hb2.symm)
    omega
  have htailsub : ∀ z ∈ T₂.tail, z ∈ T₂ := fun z hz => List.mem_of_mem_tail hz
  refine ⟨⟨by simp [h₁.ne_nil], ?_, ?_⟩, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨h₁.nodup, List.Nodup.sublist (List.tail_sublist _) h₂.nodup, ?_⟩
    intro x hx y hy hxy
    subst hxy
    exact hbtail (hdisj x hx (htailsub x hy) ▸ hy)
  · intro i hi
    rw [hlen] at hi
    rcases Nat.lt_or_ge (i + 1) T₁.length with hcase | hcase
    · rw [getElem_append_tail_left T₁ T₂ i (by omega) (by rw [hlen]; omega),
        getElem_append_tail_left T₁ T₂ (i + 1) hcase (by rw [hlen]; omega)]
      exact h₁.adj i hcase
    · have hi1 : i = T₁.length - 1 + (i + 1 - T₁.length) := by omega
      have he1 : (T₁ ++ T₂.tail)[i]'(by rw [hlen]; omega)
          = T₂[i + 1 - T₁.length]'(by omega) := by
        rw [getElem_eq_of_index_eq (T₁ ++ T₂.tail) hi1 (by rw [hlen]; omega)
          (by rw [hlen]; omega)]
        exact getElem_append_tail_right h₁ h₂ _ (by omega) (by rw [hlen]; omega)
      have hi2 : i + 1 = T₁.length - 1 + (i + 2 - T₁.length) := by omega
      have he2 : (T₁ ++ T₂.tail)[i + 1]'(by rw [hlen]; omega)
          = T₂[i + 2 - T₁.length]'(by omega) := by
        rw [getElem_eq_of_index_eq (T₁ ++ T₂.tail) hi2 (by rw [hlen]; omega)
          (by rw [hlen]; omega)]
        exact getElem_append_tail_right h₁ h₂ _ (by omega) (by rw [hlen]; omega)
      rw [he1, he2]
      have := h₂.adj (i + 1 - T₁.length) (by omega)
      rw [getElem_eq_of_index_eq T₂ (show i + 1 - T₁.length + 1 = i + 2 - T₁.length by omega)
        (by omega) (by omega)] at this
      exact this
  · rw [List.head?_append, h₁.head?_eq]
    rfl
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by rw [hlen]; omega)]
    have hidx : (T₁ ++ T₂.tail).length - 1 = T₁.length - 1 + (T₂.length - 1) := by
      rw [hlen]; omega
    have hd : T₂[T₂.length - 1]'(by omega) = d := by
      have h' := h₂.getLast?_eq
      rw [List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by omega : T₂.length - 1 < T₂.length)] at h'
      exact Option.some_injective _ h'
    rw [getElem_eq_of_index_eq (T₁ ++ T₂.tail) hidx (by rw [hlen]; omega) (by rw [hlen]; omega),
      getElem_append_tail_right h₁ h₂ _ (by omega) (by rw [hlen]; omega), hd]

end PaperLib.PerfectGraph
