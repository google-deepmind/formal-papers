module

public import PaperLib.Computability.Complexity.Valiant.XorGadget

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Two-Track Variable Gadget Matrix and Exact Permanent Factorization

Defines the `(2 * (n + 1) + 1)`-vertex two-track cycle-cover gadget matrix
`Computability.valiantTrackMat` over `Computability.TrackVertex n` with arbitrary step and loop
weights over any commutative semiring `R`, and proves unconditionally that its permanent equals the
sum of the two directed cycle weights (`Computability.valiantTrackMat_permanent`).

## Main declarations

- **Vertex carrier and matrix**: `Computability.TrackVertex`, `Computability.trackVertex`,
  `Computability.trackVertex_true`, `Computability.trackVertex_false`,
  `Computability.valiantTrackMat`, `Computability.valiantTrackMat_apply`,
  `Computability.valiantTrackMat_inl_inl`.
- **Exact permanent factorization**: `Computability.valiantTrackMat_permanent`.
-/

public section

namespace Computability

/-- Canonical vertex type for a two-track variable gadget with `n + 1` steps per track:
one entry/exit hub `Unit` plus two directed tracks of length `n + 1`. -/
abbrev TrackVertex (n : ℕ) : Type :=
  Unit ⊕ (Fin (n + 1) ⊕ Fin (n + 1))

/-- Embeds index `i : Fin (n + 1)` onto the `b`-selected track (`true` = left, `false` = right)
of `TrackVertex n`. -/
@[expose]
def trackVertex (b : Bool) {n : ℕ} (i : Fin (n + 1)) : TrackVertex n :=
  if b then Sum.inr (Sum.inl i) else Sum.inr (Sum.inr i)

/-- Left (`true`) branch specialization of `Computability.trackVertex`. -/
@[simp]
lemma trackVertex_true {n : ℕ} (i : Fin (n + 1)) :
    trackVertex true i = Sum.inr (Sum.inl i) := rfl

/-- Right (`false`) branch specialization of `Computability.trackVertex`. -/
@[simp]
lemma trackVertex_false {n : ℕ} (i : Fin (n + 1)) :
    trackVertex false i = Sum.inr (Sum.inr i) := rfl

/-- Two-track variable gadget matrix over a commutative semiring `R` with forward edge weights
`step b i` and diagonal self-loop weights `loop b i`. -/
@[expose]
def valiantTrackMat (n : ℕ) {R : Type*} [Zero R] [One R] (step loop : Bool → Fin (n + 1) → R) :
    Matrix (TrackVertex n) (TrackVertex n) R :=
  Matrix.of fun x y ↦ match x, y with
  | .inl (), .inr (.inl i) => if i.val = 0 then 1 else 0
  | .inl (), .inr (.inr i) => if i.val = 0 then 1 else 0
  | .inr (.inl i), .inr (.inl j) =>
      if i = j then loop true i
      else if i.val + 1 = j.val then step true i
      else 0
  | .inr (.inl i), .inl () => if i.val + 1 = n + 1 then 1 else 0
  | .inr (.inr i), .inr (.inr j) =>
      if i = j then loop false i
      else if i.val + 1 = j.val then step false i
      else 0
  | .inr (.inr i), .inl () => if i.val + 1 = n + 1 then 1 else 0
  | _, _ => 0

/-- Definitional entry formula for `Computability.valiantTrackMat`. -/
lemma valiantTrackMat_apply (n : ℕ) {R : Type*} [Zero R] [One R]
    (step loop : Bool → Fin (n + 1) → R) (x y : TrackVertex n) :
    valiantTrackMat n step loop x y = match x, y with
    | .inl (), .inr (.inl i) => if i.val = 0 then 1 else 0
    | .inl (), .inr (.inr i) => if i.val = 0 then 1 else 0
    | .inr (.inl i), .inr (.inl j) =>
        if i = j then loop true i
        else if i.val + 1 = j.val then step true i
        else 0
    | .inr (.inl i), .inl () => if i.val + 1 = n + 1 then 1 else 0
    | .inr (.inr i), .inr (.inr j) =>
        if i = j then loop false i
        else if i.val + 1 = j.val then step false i
        else 0
    | .inr (.inr i), .inl () => if i.val + 1 = n + 1 then 1 else 0
    | _, _ => 0 :=
  rfl

/-- Hub-to-hub entry of `Computability.valiantTrackMat` vanishes. -/
@[simp]
lemma valiantTrackMat_inl_inl (n : ℕ) {R : Type*} [Zero R] [One R]
    (step loop : Bool → Fin (n + 1) → R) :
    valiantTrackMat n step loop (Sum.inl ()) (Sum.inl ()) = 0 := rfl

private def trackCyclePerm (n : ℕ) (b : Bool) : Equiv.Perm (TrackVertex n) where
  toFun
    | .inl () => trackVertex b ⟨0, Nat.succ_pos n⟩
    | .inr (.inl i) =>
        if b then
          if h : i.val + 1 < n + 1 then Sum.inr (Sum.inl ⟨i.val + 1, h⟩) else Sum.inl ()
        else Sum.inr (Sum.inl i)
    | .inr (.inr i) =>
        if !b then
          if h : i.val + 1 < n + 1 then Sum.inr (Sum.inr ⟨i.val + 1, h⟩) else Sum.inl ()
        else Sum.inr (Sum.inr i)
  invFun
    | .inl () => trackVertex b ⟨n, Nat.lt_succ_self n⟩
    | .inr (.inl i) =>
        if b then
          if _ : i.val = 0 then Sum.inl () else Sum.inr (Sum.inl ⟨i.val - 1, by omega⟩)
        else Sum.inr (Sum.inl i)
    | .inr (.inr i) =>
        if !b then
          if _ : i.val = 0 then Sum.inl () else Sum.inr (Sum.inr ⟨i.val - 1, by omega⟩)
        else Sum.inr (Sum.inr i)
  left_inv x := by
    cases b <;> rcases x with ⟨⟩ | (i | i) <;> dsimp only [trackVertex]
    · simp
    · simp
    · have hi := i.isLt
      by_cases hlt : i.val + 1 < n + 1
      · simp [hlt]
      · simp [hlt, Fin.ext_iff]; omega
    · simp
    · have hi := i.isLt
      by_cases hlt : i.val + 1 < n + 1
      · simp [hlt]
      · simp [hlt, Fin.ext_iff]; omega
    · simp
  right_inv x := by
    cases b <;> rcases x with ⟨⟩ | (i | i) <;> dsimp only [trackVertex]
    · simp
    · simp
    · have hi := i.isLt
      by_cases hz : i.val = 0
      · simp [hz, Fin.ext_iff]
      · have hm : i.val - 1 < n := by omega
        simp [hz, hm, Fin.ext_iff]; omega
    · simp
    · have hi := i.isLt
      by_cases hz : i.val = 0
      · simp [hz, Fin.ext_iff]
      · have hm : i.val - 1 < n := by omega
        simp [hz, hm, Fin.ext_iff]; omega
    · simp

private lemma trackMat_eq_zero_of_ne_branch (n : ℕ) {R : Type*} [Zero R] [One R]
    (step loop : Bool → Fin (n + 1) → R) (b : Bool) (i : Fin (n + 1)) (y : TrackVertex n)
    (hy1 : y ≠ trackVertex b i)
    (hy2 : y ≠ (if h : i.val + 1 < n + 1 then trackVertex b ⟨i.val + 1, h⟩ else Sum.inl ())) :
    valiantTrackMat n step loop (trackVertex b i) y = 0 := by
  have hi := i.isLt
  cases b <;> rcases y with u | (j | j)
  · cases u; simp only [trackVertex, Bool.false_eq_true, ↓reduceIte] at hy2 ⊢
    rw [valiantTrackMat_apply]
    by_cases hlt : i.val + 1 < n + 1
    · exact ite_eq_right (by omega)
    · rw [dite_eq_right hlt] at hy2; exact absurd rfl hy2
  · rfl
  · simp only [trackVertex, Bool.false_eq_true, ↓reduceIte] at hy1 hy2 ⊢
    rw [valiantTrackMat_apply]
    by_cases h1 : i = j
    · exact absurd (by rw [h1]) hy1
    · by_cases h2 : i.val + 1 = j.val
      · have hlt : i.val + 1 < n + 1 := by have := j.isLt; omega
        rw [dite_eq_left hlt] at hy2
        exact absurd (by congr 2; exact Fin.ext h2.symm) hy2
      · simp [h1, h2]
  · cases u; simp only [trackVertex, ↓reduceIte] at hy2 ⊢
    rw [valiantTrackMat_apply]
    by_cases hlt : i.val + 1 < n + 1
    · exact ite_eq_right (by omega)
    · rw [dite_eq_right hlt] at hy2; exact absurd rfl hy2
  · simp only [trackVertex, ↓reduceIte] at hy1 hy2 ⊢
    rw [valiantTrackMat_apply]
    by_cases h1 : i = j
    · exact absurd (by rw [h1]) hy1
    · by_cases h2 : i.val + 1 = j.val
      · have hlt : i.val + 1 < n + 1 := by have := j.isLt; omega
        rw [dite_eq_left hlt] at hy2
        exact absurd (by congr 2; exact Fin.ext h2.symm) hy2
      · simp [h1, h2]
  · rfl

private lemma prod_trackCyclePerm_mat (n : ℕ) {R : Type*} [CommSemiring R]
    (step loop : Bool → Fin (n + 1) → R) (b : Bool) :
    (∏ x : TrackVertex n, valiantTrackMat n step loop x (trackCyclePerm n b x)) =
      (∏ i : Fin (n + 1), if _ : i.val + 1 < n + 1 then step b i else 1) *
        (∏ i : Fin (n + 1), loop (!b) i) := by
  rw [Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_sum_type]
  cases b <;> simp only [Bool.not_false, Bool.not_true]
  · have h0 : valiantTrackMat n step loop (Sum.inl ())
        (trackCyclePerm n false (Sum.inl ())) = 1 := by
      simp [trackCyclePerm, trackVertex, valiantTrackMat_apply]
    have hL : (∏ i : Fin (n + 1),
        valiantTrackMat n step loop (Sum.inr (Sum.inl i))
          (trackCyclePerm n false (Sum.inr (Sum.inl i)))) =
        ∏ i : Fin (n + 1), loop true i := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [trackCyclePerm, valiantTrackMat_apply]
    have hR : (∏ i : Fin (n + 1),
        valiantTrackMat n step loop (Sum.inr (Sum.inr i))
          (trackCyclePerm n false (Sum.inr (Sum.inr i)))) =
        ∏ i : Fin (n + 1), if _ : i.val + 1 < n + 1 then step false i else 1 := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi := i.isLt
      by_cases hlt : i.val < n
      · have hne : i ≠ ⟨i.val + 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp only at this; omega
        simp [trackCyclePerm, hlt, valiantTrackMat_apply, hne]
      · have heq : i.val = n := by omega
        simp [trackCyclePerm, valiantTrackMat_apply, heq]
    rw [h0, one_mul, hL, hR, mul_comm]
  · have h0 : valiantTrackMat n step loop (Sum.inl ())
        (trackCyclePerm n true (Sum.inl ())) = 1 := by
      simp [trackCyclePerm, trackVertex, valiantTrackMat_apply]
    have hR : (∏ i : Fin (n + 1),
        valiantTrackMat n step loop (Sum.inr (Sum.inr i))
          (trackCyclePerm n true (Sum.inr (Sum.inr i)))) =
        ∏ i : Fin (n + 1), loop false i := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [trackCyclePerm, valiantTrackMat_apply]
    have hL : (∏ i : Fin (n + 1),
        valiantTrackMat n step loop (Sum.inr (Sum.inl i))
          (trackCyclePerm n true (Sum.inr (Sum.inl i)))) =
        ∏ i : Fin (n + 1), if _ : i.val + 1 < n + 1 then step true i else 1 := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi := i.isLt
      by_cases hlt : i.val < n
      · have hne : i ≠ ⟨i.val + 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp only at this; omega
        simp [trackCyclePerm, hlt, valiantTrackMat_apply, hne]
      · have heq : i.val = n := by omega
        simp [trackCyclePerm, valiantTrackMat_apply, heq]
    rw [h0, one_mul, hL, hR]

private lemma perm_eq_trackCyclePerm_of_prod_ne_zero (n : ℕ) {R : Type*} [CommSemiring R]
    (step loop : Bool → Fin (n + 1) → R) (σ : Equiv.Perm (TrackVertex n))
    (hnz : (∏ x : TrackVertex n, valiantTrackMat n step loop x (σ x)) ≠ 0) :
    σ = trackCyclePerm n true ∨ σ = trackCyclePerm n false := by
  have hmem : ∀ x, valiantTrackMat n step loop x (σ x) ≠ 0 := fun x hx ↦
    hnz (Finset.prod_eq_zero (Finset.mem_univ x) hx)
  have hstart : ∃ b : Bool, σ (Sum.inl ()) = trackVertex b ⟨0, Nat.succ_pos n⟩ := by
    have hs := hmem (Sum.inl ())
    cases h0 : σ (Sum.inl ()) with
    | inl _ => simp [h0, valiantTrackMat_apply] at hs
    | inr s =>
      cases s with
      | inl i =>
        rw [h0, valiantTrackMat_apply] at hs
        have hi : i.val = 0 := by by_contra h; exact hs (ite_eq_right h)
        exact ⟨true, by simp [trackVertex, show i = ⟨0, Nat.succ_pos n⟩ from Fin.ext hi]⟩
      | inr i =>
        rw [h0, valiantTrackMat_apply] at hs
        have hi : i.val = 0 := by by_contra h; exact hs (ite_eq_right h)
        exact ⟨false, by simp [trackVertex, show i = ⟨0, Nat.succ_pos n⟩ from Fin.ext hi]⟩
  obtain ⟨b, hb⟩ := hstart
  have hfwd : ∀ (i : ℕ) (hi : i < n + 1),
      σ (trackVertex b ⟨i, hi⟩) =
        if h : i + 1 < n + 1 then trackVertex b ⟨i + 1, h⟩ else Sum.inl () := by
    intro i
    induction i with
    | zero =>
      intro hi
      have hne : σ (trackVertex b ⟨0, hi⟩) ≠ trackVertex b ⟨0, hi⟩ := fun h ↦ by
        have := σ.injective (h.trans hb.symm)
        cases b <;> simp [trackVertex] at this
      by_contra hbad
      exact hmem _ (trackMat_eq_zero_of_ne_branch n step loop b ⟨0, hi⟩ _ hne hbad)
    | succ k ih =>
      intro hi
      have hk : k < n + 1 := by omega
      have hprev := ih hk
      rw [dite_eq_left hi] at hprev
      have hne : σ (trackVertex b ⟨k + 1, hi⟩) ≠ trackVertex b ⟨k + 1, hi⟩ := fun h ↦ by
        have := σ.injective (h.trans hprev.symm)
        cases b <;> simp [trackVertex] at this
      by_contra hbad
      exact hmem _ (trackMat_eq_zero_of_ne_branch n step loop b ⟨k + 1, hi⟩ _ hne hbad)
  have hbwd : ∀ (d : ℕ), d < n + 1 →
      σ (trackVertex (!b) ⟨n - d, by omega⟩) = trackVertex (!b) ⟨n - d, by omega⟩ := by
    intro d
    induction d with
    | zero =>
      intro _
      have hend := hfwd n (Nat.lt_succ_self n)
      rw [dite_eq_right (Nat.lt_irrefl (n + 1))] at hend
      have hne : σ (trackVertex (!b) ⟨n - 0, by omega⟩) ≠ Sum.inl () := fun h ↦ by
        have := σ.injective (h.trans hend.symm)
        cases b <;> simp [trackVertex] at this
      by_contra hbad
      exact hmem _ (trackMat_eq_zero_of_ne_branch n step loop (!b)
        ⟨n - 0, by omega⟩ _ hbad (by rw [dite_eq_right (by dsimp only; omega)]; exact hne))
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hne : σ (trackVertex (!b) ⟨n - (d + 1), by omega⟩) ≠
          (if h : (n - (d + 1)) + 1 < n + 1 then trackVertex (!b) ⟨(n - (d + 1)) + 1, h⟩
          else Sum.inl ()) := by
        rw [dite_eq_left (by omega)]
        intro h
        have hinj : trackVertex (!b) (⟨n - (d + 1), by omega⟩ : Fin (n + 1)) =
            trackVertex (!b) (⟨n - d, by omega⟩ : Fin (n + 1)) := by
          apply σ.injective
          rw [h, hprev]
          exact congrArg (trackVertex (!b)) (Fin.ext (by dsimp only; omega))
        cases b <;> simp [trackVertex, Fin.ext_iff] at hinj <;> omega
      by_contra hbad
      exact hmem _ (trackMat_eq_zero_of_ne_branch n step loop (!b)
        ⟨n - (d + 1), by omega⟩ _ hbad (by simpa using hne))
  have hcyc : σ = trackCyclePerm n b := by
    ext x
    rcases x with ⟨⟩ | (i | i)
    · rw [hb]; cases b <;> simp [trackCyclePerm, trackVertex]
    · have hi := i.isLt
      cases b
      · have hd : n - i.val < n + 1 := by omega
        have h' := hbwd (n - i.val) hd
        have heq : (⟨n - (n - i.val), by omega⟩ : Fin (n + 1)) = i := Fin.ext (by dsimp only; omega)
        simp only [Bool.not_false, trackVertex, ↓reduceIte, heq] at h'
        exact h'.trans (by simp [trackCyclePerm])
      · have h' := hfwd i.val hi
        simp only [trackVertex, ↓reduceIte] at h'
        refine h'.trans ?_
        dsimp only [trackCyclePerm]
        by_cases hlt : i.val + 1 < n + 1 <;> simp [hlt, trackVertex] <;> omega
    · have hi := i.isLt
      cases b
      · have h' := hfwd i.val hi
        simp only [trackVertex, Bool.false_eq_true, ↓reduceIte] at h'
        refine h'.trans ?_
        dsimp only [trackCyclePerm]
        by_cases hlt : i.val + 1 < n + 1 <;> simp [hlt, trackVertex] <;> omega
      · have hd : n - i.val < n + 1 := by omega
        have h' := hbwd (n - i.val) hd
        have heq : (⟨n - (n - i.val), by omega⟩ : Fin (n + 1)) = i := Fin.ext (by dsimp only; omega)
        simp only [Bool.not_true, trackVertex, Bool.false_eq_true, ↓reduceIte, heq] at h'
        exact h'.trans (by simp [trackCyclePerm])
  cases b
  · exact Or.inr hcyc
  · exact Or.inl hcyc

/-- Exact permanent of `valiantTrackMat n step loop`: the sum of the two complementary directed
cycle products (`true` track traversed × `false` track self-loops, and conversely). -/
theorem valiantTrackMat_permanent (n : ℕ) {R : Type*} [CommSemiring R]
    (step loop : Bool → Fin (n + 1) → R) :
    (valiantTrackMat n step loop).permanent =
      (∏ i : Fin (n + 1), if _ : i.val + 1 < n + 1 then step true i else 1) *
        (∏ i : Fin (n + 1), loop false i) +
      (∏ i : Fin (n + 1), if _ : i.val + 1 < n + 1 then step false i else 1) *
        (∏ i : Fin (n + 1), loop true i) := by
  classical
  have hne : trackCyclePerm n true ≠ trackCyclePerm n false := fun h ↦ by
    have := congrFun (congrArg DFunLike.coe h) (Sum.inl ())
    simp [trackCyclePerm, trackVertex] at this
  rw [permanent_eq_sum_row,
    Finset.sum_eq_add (trackCyclePerm n true) (trackCyclePerm n false) hne (fun σ _ h12 ↦ by
      by_contra hnz
      rcases perm_eq_trackCyclePerm_of_prod_ne_zero n step loop σ hnz with rfl | rfl
      · exact h12.1 rfl
      · exact h12.2 rfl)
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h),
    prod_trackCyclePerm_mat n step loop true, prod_trackCyclePerm_mat n step loop false]
  simp only [Bool.not_true, Bool.not_false]

end Computability
