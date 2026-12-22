module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Int.Interval

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Sumset Equality Characterization in `ℤ`

This module establishes the Freiman–Tao–Vu equality characterization for the classical integer
sumset cardinality lower bound `#A + #B - 1 ≤ #(A + B)` (provided in
`PaperLib.Combinatorics.Additive.IntegerSumset.Affine` as
`PaperLib.Finset.card_add_ge_of_nonempty`):

When `2 ≤ #A` and `2 ≤ #B` for finite subsets `A, B : Finset ℤ`, equality
`#(A + B) = #A + #B - 1` holds if and only if `A` and `B` are arithmetic progressions with the
same positive common difference `d : ℤ`, i.e.,
`A = (Finset.Icc 0 ((#A : ℤ) - 1)).image (fun i ↦ a + d * i)` and
`B = (Finset.Icc 0 ((#B : ℤ) - 1)).image (fun j ↦ b + d * j)`.

## Main declarations

* `Finset.card_add_eq_iff_same_step_arithProg`: equality characterization
  `#(A + B) = #A + #B - 1 ↔ ∃ a b d : ℤ, 0 < d ∧ ...` for `2 ≤ #A` and `2 ≤ #B`.

## References

* Ryann Cartor, Rafael G. L. D'Oliveira, Salim El Rouayheb, Daniel Heinlein, David Karpuk, et
  al., *Secure Distributed Matrix Multiplication with Precomputation*, arXiv:2405.06121 (2026)
  (source licensed under CC0 1.0).
-/

public section

open scoped Pointwise

namespace Finset

/-! ### Disjoint Boundary Subsets for Integer Sumsets -/

private lemma image_add_right_subset_add {A B : Finset ℤ} {b : ℤ} (hb : b ∈ B) :
    A.image (· + b) ⊆ A + B := by
  intro x hx
  rcases mem_image.mp hx with ⟨a, ha, rfl⟩
  exact add_mem_add ha hb

private lemma image_add_left_subset_add {A B : Finset ℤ} {a : ℤ} (ha : a ∈ A) :
    B.image (a + ·) ⊆ A + B := by
  intro x hx
  rcases mem_image.mp hx with ⟨b, hb, rfl⟩
  exact add_mem_add ha hb

private lemma disjoint_min_right_max_left {A B : Finset ℤ} (hA : A.Nonempty) (hB : B.Nonempty) :
    Disjoint (A.image (· + B.min' hB)) ((B.erase (B.min' hB)).image (A.max' hA + ·)) := by
  rw [disjoint_left]
  intro x hx₁ hx₂
  rcases mem_image.mp hx₁ with ⟨a, ha, rfl⟩
  rcases mem_image.mp hx₂ with ⟨b, hb, hEq⟩
  have hb_ne : b ≠ B.min' hB := (mem_erase.mp hb).1
  have hb_mem : b ∈ B := (mem_erase.mp hb).2
  have hb_lt : B.min' hB < b := lt_of_le_of_ne (min'_le B b hb_mem) hb_ne.symm
  have ha_le : a ≤ A.max' hA := le_max' A a ha
  linarith

private lemma card_union_min_right_max_left {A B : Finset ℤ} (hA : A.Nonempty) (hB : B.Nonempty) :
    #(A.image (· + B.min' hB) ∪ (B.erase (B.min' hB)).image (A.max' hA + ·)) =
      #A + #B - 1 := by
  rw [card_union_of_disjoint (disjoint_min_right_max_left hA hB),
    card_image_of_injective _ (add_left_injective _),
    card_image_of_injective _ (add_right_injective _),
    card_erase_of_mem (min'_mem B hB)]
  have hB_pos : 1 ≤ #B := Finset.card_pos.mpr hB
  omega

/-! ### Arithmetic Progressions in `ℤ` and Equality Characterization -/

private lemma image_Icc_arithProg_card {a d n : ℤ} (hd : 0 < d) :
    #((Icc 0 n).image (fun i ↦ a + d * i)) = (n + 1).toNat := by
  have hinj : Set.InjOn (fun i : ℤ ↦ a + d * i) (Icc 0 n : Set ℤ) := by
    intro i _ j _ hEq
    have hmul : d * i = d * j := by linarith
    exact mul_left_cancel₀ (ne_of_gt hd) hmul
  rw [card_image_of_injOn hinj, Int.card_Icc]
  congr 1
  omega

private lemma image_Icc_arithProg_add {a b d m n : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    (Icc 0 m).image (fun i ↦ a + d * i) + (Icc 0 n).image (fun j ↦ b + d * j) =
      (Icc 0 (m + n)).image (fun k ↦ (a + b) + d * k) := by
  ext z
  simp only [mem_add, mem_image, mem_Icc]
  constructor
  · rintro ⟨_, ⟨i, ⟨hi0, him⟩, rfl⟩, _, ⟨j, ⟨hj0, hjn⟩, rfl⟩, rfl⟩
    refine ⟨i + j, ⟨by omega, by omega⟩, ?_⟩
    ring
  · rintro ⟨k, ⟨hk0, hkmn⟩, rfl⟩
    by_cases hkm : k ≤ m
    · refine ⟨a + d * k, ⟨k, ⟨hk0, hkm⟩, rfl⟩, b + d * 0, ⟨0, ⟨le_rfl, hn⟩, rfl⟩, ?_⟩
      ring
    · refine ⟨a + d * m, ⟨m, ⟨hm, le_rfl⟩, rfl⟩, b + d * (k - m),
        ⟨k - m, ⟨by omega, by omega⟩, rfl⟩, ?_⟩
      ring

private lemma erase_nonempty_of_two_le {S : Finset ℤ} (hS : 2 ≤ #S) (x : ℤ) :
    (S.erase x).Nonempty := by
  rw [← Finset.ne_empty_iff_nonempty]
  intro h_empty
  by_cases hx : x ∈ S
  · have hcard := Finset.card_erase_of_mem hx
    rw [h_empty, Finset.card_empty] at hcard
    omega
  · rw [Finset.erase_eq_of_notMem hx] at h_empty
    rw [h_empty, Finset.card_empty] at hS
    omega

private lemma step_closure_of_add_eq {A B : Finset ℤ} (hA : A.Nonempty) (hB : B.Nonempty)
    (hcard : #(A + B) = #A + #B - 1) (hB2 : 2 ≤ #B) :
    let b₀ := B.min' hB
    let b'₀ := (B.erase b₀).min' (erase_nonempty_of_two_le hB2 b₀)
    ∀ x ∈ A, x < A.max' hA → x + (b'₀ - b₀) ∈ A := by
  intro b₀ b'₀ x hx hx_lt
  have hB'_ne : (B.erase b₀).Nonempty := erase_nonempty_of_two_le hB2 b₀
  have hb'₀_mem_erase : b'₀ ∈ B.erase b₀ := min'_mem _ hB'_ne
  have hb'₀_mem : b'₀ ∈ B := (mem_erase.mp hb'₀_mem_erase).2
  have hsub : A.image (· + b₀) ∪ (B.erase b₀).image (A.max' hA + ·) ⊆ A + B :=
    union_subset (image_add_right_subset_add (min'_mem B hB))
      ((image_subset_image (erase_subset _ B)).trans (image_add_left_subset_add (max'_mem A hA)))
  have heq : A.image (· + b₀) ∪ (B.erase b₀).image (A.max' hA + ·) = A + B :=
    eq_of_subset_of_card_le hsub (by rw [card_union_min_right_max_left hA hB, hcard])
  have hmem : x + b'₀ ∈ A.image (· + b₀) ∪ (B.erase b₀).image (A.max' hA + ·) := by
    rw [heq]
    exact add_mem_add hx hb'₀_mem
  rcases mem_union.mp hmem with h1 | h2
  · rcases mem_image.mp h1 with ⟨a, ha, ha_eq⟩
    have ha_val : x + (b'₀ - b₀) = a := by linarith
    rwa [ha_val]
  · rcases mem_image.mp h2 with ⟨b, hb, hb_eq⟩
    have hb_le : b'₀ ≤ b := min'_le _ b hb
    linarith

private lemma nat_mul_step_mem_of_le_max {A : Finset ℤ} (hA : A.Nonempty) {d : ℤ} (hd : 0 < d)
    (hstep : ∀ x ∈ A, x < A.max' hA → x + d ∈ A) :
    ∀ k : ℕ, A.min' hA + d * (k : ℤ) ≤ A.max' hA → A.min' hA + d * (k : ℤ) ∈ A := by
  intro k
  induction k with
  | zero =>
    intro _
    simpa using min'_mem A hA
  | succ k ih =>
    intro hle
    have hstep_le : d * (k : ℤ) ≤ d * ((k + 1 : ℕ) : ℤ) := by
      push_cast
      nlinarith
    have hprev_mem : A.min' hA + d * (k : ℤ) ∈ A := ih (by linarith)
    rcases eq_or_lt_of_le (le_max' A _ hprev_mem) with h_eq | h_lt
    · exfalso
      have hstep_lt : d * (k : ℤ) < d * ((k + 1 : ℕ) : ℤ) := by
        push_cast
        nlinarith
      linarith
    · have hnext := hstep _ hprev_mem h_lt
      convert hnext using 1
      push_cast
      ring

private lemma arithProg_of_step_closure {A : Finset ℤ} (hA : A.Nonempty) {d : ℤ} (hd : 0 < d)
    (hstep : ∀ x ∈ A, x < A.max' hA → x + d ∈ A) :
    A = (Icc 0 ((#A : ℤ) - 1)).image (fun i ↦ A.min' hA + d * i) := by
  set a₀ := A.min' hA
  set a₁ := A.max' hA
  have ha₀_le_a₁ : a₀ ≤ a₁ := min'_le A a₁ (max'_mem A hA)
  set K : ℕ := ((a₁ - a₀) / d).toNat
  have hK_nonneg : 0 ≤ (a₁ - a₀) / d := Int.ediv_nonneg (by omega) (le_of_lt hd)
  have hK_cast : (K : ℤ) = (a₁ - a₀) / d := Int.toNat_of_nonneg hK_nonneg
  have hK_mul_le : a₀ + d * (K : ℤ) ≤ a₁ := by
    have hmul : d * ((a₁ - a₀) / d) ≤ a₁ - a₀ := Int.mul_ediv_self_le (ne_of_gt hd)
    rw [hK_cast]
    linarith
  have hK_mem : a₀ + d * (K : ℤ) ∈ A := nat_mul_step_mem_of_le_max hA hd hstep K hK_mul_le
  have ha₁_eq : a₁ = a₀ + d * (K : ℤ) := by
    rcases eq_or_lt_of_le hK_mul_le with h_eq | h_lt
    · exact h_eq.symm
    · exfalso
      have hsucc_mem : (a₀ + d * (K : ℤ)) + d ∈ A := hstep _ hK_mem h_lt
      have hsucc_le : (a₀ + d * (K : ℤ)) + d ≤ a₁ := le_max' A _ hsucc_mem
      have hrem : (a₁ - a₀) % d < d := Int.emod_lt_of_pos (a₁ - a₀) hd
      have hdiv_mod : d * ((a₁ - a₀) / d) + (a₁ - a₀) % d = a₁ - a₀ :=
        Int.mul_ediv_add_emod (a₁ - a₀) d
      rw [hK_cast] at hsucc_le
      linarith
  have hA_eq_Icc : A = (Icc 0 (K : ℤ)).image (fun i ↦ a₀ + d * i) := by
    ext x
    simp only [mem_image, mem_Icc]
    constructor
    · intro hx
      have hx_lo : a₀ ≤ x := min'_le A x hx
      have hx_hi : x ≤ a₁ := le_max' A x hx
      set j : ℤ := (x - a₀) / d
      set r : ℤ := (x - a₀) % d
      have hr0 : 0 ≤ r := Int.emod_nonneg (x - a₀) (ne_of_gt hd)
      have hrd : r < d := Int.emod_lt_of_pos (x - a₀) hd
      have hdecomp : x = a₀ + d * j + r := by
        have := Int.mul_ediv_add_emod (x - a₀) d
        linarith
      have hj0 : 0 ≤ j := Int.ediv_nonneg (by omega) (le_of_lt hd)
      have hjK : j ≤ (K : ℤ) := by
        have : d * j ≤ d * (K : ℤ) := by nlinarith
        exact le_of_mul_le_mul_left this hd
      by_cases hr : r = 0
      · exact ⟨j, ⟨hj0, hjK⟩, by linarith⟩
      · exfalso
        have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
        have hj_lt_K : j < (K : ℤ) := by
          by_contra hj_ge
          have : d * (K : ℤ) ≤ d * j := by nlinarith
          linarith
        set m : ℕ := ((K : ℤ) - j).toNat
        have hm_cast : (m : ℤ) = (K : ℤ) - j := Int.toNat_of_nonneg (by omega)
        have hm_pos : 1 ≤ m := by omega
        have h_shift : ∀ t : ℕ, t ≤ m → x + d * (t : ℤ) ∈ A := by
          intro t
          induction t with
          | zero =>
            intro _
            simpa using hx
          | succ t iht =>
            intro htm
            have ht_mem : x + d * (t : ℤ) ∈ A := iht (by omega)
            have ht_lt : x + d * (t : ℤ) < a₁ := by
              have : (t : ℤ) ≤ (m : ℤ) - 1 := by omega
              have : d * (t : ℤ) ≤ d * ((m : ℤ) - 1) := by nlinarith
              nlinarith
            convert hstep _ ht_mem ht_lt using 1
            push_cast
            ring
        have htop_mem : x + d * (m : ℤ) ∈ A := h_shift m le_rfl
        have htop_le : x + d * (m : ℤ) ≤ a₁ := le_max' A _ htop_mem
        nlinarith
    · rintro ⟨i, ⟨hi0, hiK⟩, rfl⟩
      set ni : ℕ := i.toNat
      have hni : (ni : ℤ) = i := Int.toNat_of_nonneg hi0
      rw [← hni]
      apply nat_mul_step_mem_of_le_max hA hd hstep ni
      have : d * (ni : ℤ) ≤ d * (K : ℤ) := by nlinarith
      linarith
  have hcardA : #A = K + 1 := by
    rw [hA_eq_Icc, image_Icc_arithProg_card hd]
    omega
  have hK_eq : (K : ℤ) = (#A : ℤ) - 1 := by omega
  exact hK_eq ▸ hA_eq_Icc

/-- Freiman–Tao–Vu sumset equality characterization in `ℤ`: for finite sets `A, B : Finset ℤ` with
`2 ≤ #A` and `2 ≤ #B`, `#(A + B) = #A + #B - 1` holds if and only if `A` and `B` are arithmetic
progressions with the same positive common difference `d`. -/
theorem card_add_eq_iff_same_step_arithProg {A B : Finset ℤ} (hA2 : 2 ≤ #A) (hB2 : 2 ≤ #B) :
    #(A + B) = #A + #B - 1 ↔
      ∃ a b d : ℤ, 0 < d ∧
        A = (Icc 0 ((#A : ℤ) - 1)).image (fun i ↦ a + d * i) ∧
        B = (Icc 0 ((#B : ℤ) - 1)).image (fun j ↦ b + d * j) := by
  constructor
  · intro hcard
    have hA : A.Nonempty := card_pos.mp (by omega)
    have hB : B.Nonempty := card_pos.mp (by omega)
    have hBA_card : #(B + A) = #B + #A - 1 := by rw [add_comm B A, hcard]; omega
    set a₀ := A.min' hA
    set b₀ := B.min' hB
    set a'₀ := (A.erase a₀).min' (erase_nonempty_of_two_le hA2 a₀)
    set b'₀ := (B.erase b₀).min' (erase_nonempty_of_two_le hB2 b₀)
    have ha'₀_mem : a'₀ ∈ A.erase a₀ := min'_mem _ _
    have hb'₀_mem : b'₀ ∈ B.erase b₀ := min'_mem _ _
    have ha'₀_gt : a₀ < a'₀ :=
      lt_of_le_of_ne (min'_le A a'₀ (mem_of_mem_erase ha'₀_mem))
        (ne_of_mem_erase ha'₀_mem).symm
    have hb'₀_gt : b₀ < b'₀ :=
      lt_of_le_of_ne (min'_le B b'₀ (mem_of_mem_erase hb'₀_mem))
        (ne_of_mem_erase hb'₀_mem).symm
    have hstepA : ∀ x ∈ A, x < A.max' hA → x + (b'₀ - b₀) ∈ A :=
      step_closure_of_add_eq hA hB hcard hB2
    have hstepB : ∀ y ∈ B, y < B.max' hB → y + (a'₀ - a₀) ∈ B :=
      step_closure_of_add_eq hB hA hBA_card hA2
    have ha₀_lt_max : a₀ < A.max' hA :=
      lt_of_lt_of_le ha'₀_gt (le_max' A a'₀ (mem_of_mem_erase ha'₀_mem))
    have hb₀_lt_max : b₀ < B.max' hB :=
      lt_of_lt_of_le hb'₀_gt (le_max' B b'₀ (mem_of_mem_erase hb'₀_mem))
    have hmemA_step : a₀ + (b'₀ - b₀) ∈ A.erase a₀ :=
      mem_erase.mpr ⟨by linarith, hstepA a₀ (min'_mem A hA) ha₀_lt_max⟩
    have hmemB_step : b₀ + (a'₀ - a₀) ∈ B.erase b₀ :=
      mem_erase.mpr ⟨by linarith, hstepB b₀ (min'_mem B hB) hb₀_lt_max⟩
    have hd_eq : a'₀ - a₀ = b'₀ - b₀ := by
      have h1 : a'₀ ≤ a₀ + (b'₀ - b₀) := min'_le _ _ hmemA_step
      have h2 : b'₀ ≤ b₀ + (a'₀ - a₀) := min'_le _ _ hmemB_step
      linarith
    set d : ℤ := b'₀ - b₀
    have hd_pos : 0 < d := by linarith
    have hstepB' : ∀ y ∈ B, y < B.max' hB → y + d ∈ B := fun y hy hlt ↦ hd_eq ▸ hstepB y hy hlt
    refine ⟨a₀, b₀, d, hd_pos, arithProg_of_step_closure hA hd_pos hstepA,
      arithProg_of_step_closure hB hd_pos hstepB'⟩
  · rintro ⟨a, b, d, hd, hA_eq, hB_eq⟩
    have hm : 0 ≤ (#A : ℤ) - 1 := by omega
    have hn : 0 ≤ (#B : ℤ) - 1 := by omega
    calc
      #(A + B) =
          #((Icc 0 ((#A : ℤ) - 1)).image (fun i ↦ a + d * i) +
            (Icc 0 ((#B : ℤ) - 1)).image (fun j ↦ b + d * j)) := by rw [← hA_eq, ← hB_eq]
      _ = #((Icc 0 (((#A : ℤ) - 1) + ((#B : ℤ) - 1))).image (fun k ↦ (a + b) + d * k)) := by
          rw [image_Icc_arithProg_add hm hn]
      _ = ((((#A : ℤ) - 1) + ((#B : ℤ) - 1)) + 1).toNat := image_Icc_arithProg_card hd
      _ = #A + #B - 1 := by omega

end Finset
