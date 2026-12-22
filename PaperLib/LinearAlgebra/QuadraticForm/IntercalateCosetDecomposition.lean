module

public import PaperLib.LinearAlgebra.QuadraticForm.IntercalateThreeCoset

import Mathlib.Tactic.FinCases

/-!
# Coset Decomposition and Dyadic Embedding of `10 × 10` Intercalate Matrices

Completing `PaperLib.LinearAlgebra.QuadraticForm.IntercalateBlockAlignment` and
`PaperLib.LinearAlgebra.QuadraticForm.IntercalateThreeCoset`, this module resolves the
empty-third-coset branch (where every row and column maps `{0, 1, 2, 3}` into `{0..11}`) and
deduces the unconditional dyadic embedding theorem
`Matrix.exists_dyadicIntercalateMatrix_ten_sixteen`: every `10 × 10` intercalate matrix with at most
`16` colors arises up to injective color relabeling from `Matrix.dyadicIntercalateMatrix u v` over
`Fin 16` for injective coordinate maps `u, v : Fin 10 → Fin 16`.

## Main declarations

* `Matrix.exists_dyadicIntercalateMatrix_ten_sixteen`: every `10 × 10` intercalate matrix with
  `colorCount ≤ 16` embeds up to injective color relabeling as `Matrix.dyadicIntercalateMatrix` over
  `Fin 16`.

## References

* Jun Zhu, *On a Conjecture of D. B. Shapiro*, arXiv:2606.10391 (2026) (source licensed under
  CC0 1.0).
-/

public section

namespace Matrix

section CosetDecomposition

private lemma xor_inj_left' {a b c : ℕ} (h : a ^^^ b = a ^^^ c) : b = c := by
  have h' := congrArg (a ^^^ ·) h
  simpa [← Nat.xor_assoc] using h'

private lemma xor_inj_right' {a b c : ℕ} (h : a ^^^ c = b ^^^ c) : a = b := by
  have h' := congrArg (· ^^^ c) h
  simpa [Nat.xor_assoc] using h'

private abbrev f4Ten (t : Fin 4) : Fin 10 := ⟨t.val, by have := t.isLt; omega⟩

private def rSet4 (M : Matrix (Fin 10) (Fin 10) (Fin 16)) (i : Fin 10) : Finset (Fin 16) :=
  Finset.univ.image fun t : Fin 4 ↦ M i (f4Ten t)

private lemma rSet4_ge_four {M : Matrix (Fin 10) (Fin 10) (Fin 16)} (hI : M.IsIntercalate)
    (hq : ∀ s t : Fin 10, s.val < 4 → t.val < 4 → (M s t).val = s.val ^^^ t.val)
    {i : Fin 10} (hi : 4 ≤ i.val) (t : Fin 4) :
    4 ≤ (M i (f4Ten t)).val := by
  by_contra hlt
  have hlt4 : (M i (f4Ten t)).val < 4 := Nat.lt_of_not_le hlt
  let s : Fin 4 := ⟨(M i (f4Ten t)).val ^^^ t.val, Nat.xor_lt_two_pow (n := 2) hlt4 t.isLt⟩
  have heq : M i (f4Ten t) = M (f4Ten s) (f4Ten t) := by
    refine Fin.ext ?_
    rw [hq (f4Ten s) (f4Ten t) s.isLt t.isLt]
    change (M i (f4Ten t)).val = ((M i (f4Ten t)).val ^^^ t.val) ^^^ t.val
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have hi_eq := hI.inj_col (f4Ten t) heq
  have hv : i.val = s.val := by simpa [f4Ten] using congrArg Fin.val hi_eq
  have hslt := s.isLt
  omega

private lemma cSet4_ge_four {M : Matrix (Fin 10) (Fin 10) (Fin 16)} (hI : M.IsIntercalate)
    (hq : ∀ s t : Fin 10, s.val < 4 → t.val < 4 → (M s t).val = s.val ^^^ t.val)
    {j : Fin 10} (hj : 4 ≤ j.val) (t : Fin 4) :
    4 ≤ (M (f4Ten t) j).val := by
  by_contra hlt
  have hlt4 : (M (f4Ten t) j).val < 4 := Nat.lt_of_not_le hlt
  let s : Fin 4 := ⟨t.val ^^^ (M (f4Ten t) j).val, Nat.xor_lt_two_pow (n := 2) t.isLt hlt4⟩
  have heq : M (f4Ten t) j = M (f4Ten t) (f4Ten s) := by
    refine Fin.ext ?_
    rw [hq (f4Ten t) (f4Ten s) t.isLt s.isLt]
    change (M (f4Ten t) j).val = t.val ^^^ (t.val ^^^ (M (f4Ten t) j).val)
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have hj_eq := hI.inj_row (f4Ten t) heq
  have hv : j.val = s.val := by simpa [f4Ten] using congrArg Fin.val hj_eq
  have hslt := s.isLt
  omega

private lemma branch2_no_B3_four {A : Matrix (Fin 10) (Fin 10) (Fin 16)} (hA : A.IsIntercalate)
    (hq : ∀ s t : Fin 10, s.val < 4 → t.val < 4 → (A s t).val = s.val ^^^ t.val)
    {k₂ : Fin 10} (h04 : (A 0 4).val = 4) (hk₂0 : (A k₂ 0).val = 8)
    (hi12 : ∀ i : Fin 10, (A i 0).val < 12)
    (hir : ∀ i : Fin 10, ∀ s : Fin 4, (A i (f4Ten s)).val = (A i 0).val ^^^ s.val)
    (hj12 : ∀ j : Fin 10, (A 0 j).val < 12)
    (hjc : ∀ j : Fin 10, ∀ s : Fin 4, (A (f4Ten s) j).val = s.val ^^^ (A 0 j).val)
    (hsurj_r : ∀ x : Fin 4, ∃ i : Fin 10, (A i 0).val = 4 ^^^ x.val)
    (hsurj_c : ∀ y : Fin 4, ∃ j : Fin 10, (A 0 j).val = 8 ^^^ y.val) :
    ∃ (u v : Fin 10 → Fin 16) (σ : Equiv.Perm (Fin 16)),
      Function.Injective u ∧ Function.Injective v ∧
        ∀ i j, σ (A i j) = dyadicIntercalateMatrix (n := 4) u v i j := by
  let ir : Fin 4 → Fin 10 := fun x ↦ Classical.choose (hsurj_r x)
  let jc : Fin 4 → Fin 10 := fun y ↦ Classical.choose (hsurj_c y)
  have hir_val : ∀ x : Fin 4, (A (ir x) 0).val = 4 ^^^ x.val := fun x ↦
    Classical.choose_spec (hsurj_r x)
  have hjc_val : ∀ y : Fin 4, (A 0 (jc y)).val = 8 ^^^ y.val := fun y ↦
    Classical.choose_spec (hsurj_c y)
  have hir_inj : Function.Injective ir := fun x₁ x₂ h ↦ by
    have hv := (hir_val x₁).symm.trans ((congrArg (fun i ↦ (A i 0).val) h).trans (hir_val x₂))
    exact Fin.ext (xor_inj_left' hv)
  have hjc_inj : Function.Injective jc := fun y₁ y₂ h ↦ by
    have hv := (hjc_val y₁).symm.trans ((congrArg (fun j ↦ (A 0 j).val) h).trans (hjc_val y₂))
    exact Fin.ext (xor_inj_left' hv)
  have hS_ge12 : ∀ x y : Fin 4, 12 ≤ (A (ir x) (jc y)).val := fun x y ↦
    (two_coset_cell_dichotomy_fin16 hA hq (hi12 (ir x)) (hir (ir x)) (hj12 (jc y))
      (hjc (jc y))).2 (by rw [hir_val x, hjc_val y]; fin_cases x <;> fin_cases y <;> decide)
  have hS_diag : ∀ x : Fin 4, A (ir x) (jc x) = A k₂ 4 := fun x ↦ by
    have hv1 := (two_coset_cell_dichotomy_fin16 hA hq (hi12 (ir x)) (hir (ir x)) (hj12 4)
      (hjc 4)).1 (by rw [hir_val x, h04]; fin_cases x <;> decide)
    have hv2 := (two_coset_cell_dichotomy_fin16 hA hq (hi12 k₂) (hir k₂) (hj12 (jc x))
      (hjc (jc x))).1 (by rw [hk₂0, hjc_val x]; fin_cases x <;> decide)
    have heq : A (ir x) 4 = A k₂ (jc x) := Fin.ext (hv1.trans
      (by rw [hir_val x, h04, hk₂0, hjc_val x]; fin_cases x <;> decide) |>.trans hv2.symm)
    exact hA.intercalate heq
  have hS_sym : ∀ x y : Fin 4, A (ir x) (jc y) = A (ir y) (jc x) := fun x y ↦
    hA.intercalate ((hS_diag x).trans (hS_diag y).symm)
  let g12 : Fin 4 → Fin 16 := fun y ↦ A (ir 0) (jc y)
  have hg12_inj : Function.Injective g12 := fun y₁ y₂ h ↦ hjc_inj (hA.inj_row (ir 0) h)
  obtain ⟨σ₃, hσ₃_lt, hσ₃_eq⟩ := perm_fin16_block 12 4 (by decide) g12 hg12_inj (hS_ge12 0)
  let M : Matrix (Fin 10) (Fin 10) (Fin 16) := A.map σ₃
  have hI : M.IsIntercalate := hA.map σ₃.injective
  have hσ₃_ge12 : ∀ c : Fin 16, 12 ≤ c.val → 12 ≤ (σ₃ c).val := fun c hc ↦ by
    by_contra hlt; have heq := σ₃.injective (hσ₃_lt (σ₃ c) (Nat.lt_of_not_le hlt)); omega
  have h12_xor : ∀ t : Fin 4, 12 + t.val = 12 ^^^ t.val := by decide
  have hM0y : ∀ y : Fin 4, (M (ir 0) (jc y)).val = 12 ^^^ y.val := fun y ↦ by
    change (σ₃ (g12 y)).val = 12 ^^^ y.val
    rw [hσ₃_eq y]; exact h12_xor y
  have hMx0 : ∀ x : Fin 4, (M (ir x) (jc 0)).val = 12 ^^^ x.val := fun x ↦ by
    change (σ₃ (A (ir x) (jc 0))).val = _
    rw [hS_sym x 0]; exact hM0y x
  have hMxx : ∀ x : Fin 4, (M (ir x) (jc x)).val = 12 := fun x ↦ by
    change (σ₃ (A (ir x) (jc x))).val = 12
    rw [hS_diag x, ← hS_diag 0]; exact hM0y 0
  have hM_sym : ∀ x y : Fin 4, M (ir x) (jc y) = M (ir y) (jc x) := fun x y ↦
    congrArg σ₃ (hS_sym x y)
  have hS_ne : ∀ x y z : Fin 4, y ≠ z → M (ir x) (jc y) ≠ M (ir x) (jc z) :=
    fun x _ _ hne h ↦ hne (hjc_inj (hI.inj_row (ir x) h))
  have hS_ne_c : ∀ x y z : Fin 4, x ≠ z → M (ir x) (jc y) ≠ M (ir z) (jc y) :=
    fun _ y _ hne h ↦ hne (hir_inj (hI.inj_col (jc y) h))
  have only15 : ∀ c : Fin 16, 12 ≤ c.val → c.val ≠ 12 → c.val ≠ 13 → c.val ≠ 14 → c.val = 15 :=
    by decide
  have only14 : ∀ c : Fin 16, 12 ≤ c.val → c.val ≠ 12 → c.val ≠ 13 → c.val ≠ 15 → c.val = 14 :=
    by decide
  have only13 : ∀ c : Fin 16, 12 ≤ c.val → c.val ≠ 12 → c.val ≠ 14 → c.val ≠ 15 → c.val = 13 :=
    by decide
  have h12_val : (M (ir 1) (jc 2)).val = 15 := only15 _ (hσ₃_ge12 _ (hS_ge12 1 2))
    (fun h ↦ hS_ne 1 2 1 (by decide) (Fin.ext (h.trans (hMxx 1).symm)))
    (fun h ↦ hS_ne 1 2 0 (by decide) (Fin.ext (h.trans (hMx0 1).symm)))
    (fun h ↦ hS_ne_c 1 2 0 (by decide) (Fin.ext (h.trans (hM0y 2).symm)))
  have h13_val : (M (ir 1) (jc 3)).val = 14 := only14 _ (hσ₃_ge12 _ (hS_ge12 1 3))
    (fun h ↦ hS_ne 1 3 1 (by decide) (Fin.ext (h.trans (hMxx 1).symm)))
    (fun h ↦ hS_ne 1 3 0 (by decide) (Fin.ext (h.trans (hMx0 1).symm)))
    (fun h ↦ hS_ne 1 3 2 (by decide) (Fin.ext (h.trans h12_val.symm)))
  have h23_val : (M (ir 2) (jc 3)).val = 13 := only13 _ (hσ₃_ge12 _ (hS_ge12 2 3))
    (fun h ↦ hS_ne 2 3 2 (by decide) (Fin.ext (h.trans (hMxx 2).symm)))
    (fun h ↦ hS_ne 2 3 0 (by decide) (Fin.ext (h.trans (hMx0 2).symm)))
    (fun h ↦ hS_ne_c 2 3 0 (by decide) (Fin.ext (h.trans (hM0y 3).symm)))
  have hS_all : ∀ x y : Fin 4, (M (ir x) (jc y)).val = (4 ^^^ x.val) ^^^ (8 ^^^ y.val) := by
    intro x y
    fin_cases x <;> fin_cases y <;>
      first
      | (rw [hMxx _]; rfl)
      | (rw [hM0y _]; rfl)
      | (rw [hMx0 _]; rfl)
      | (rw [h12_val]; rfl)
      | (rw [h13_val]; rfl)
      | (rw [h23_val]; rfl)
      | (rw [congrArg Fin.val (hM_sym 2 1), h12_val]; rfl)
      | (rw [congrArg Fin.val (hM_sym 3 1), h13_val]; rfl)
      | (rw [congrArg Fin.val (hM_sym 3 2), h23_val]; rfl)
  have hi0M : ∀ i : Fin 10, M i 0 = A i 0 := fun i ↦ hσ₃_lt _ (hi12 i)
  have h0jM : ∀ j : Fin 10, M 0 j = A 0 j := fun j ↦ hσ₃_lt _ (hj12 j)
  refine ⟨fun i ↦ M i 0, fun j ↦ M 0 j, σ₃, hI.inj_col 0, hI.inj_row 0, fun i j ↦ ?_⟩
  refine Fin.ext ?_
  change (M i j).val = (M i 0).val ^^^ (M 0 j).val
  rw [hi0M, h0jM]
  by_cases hxor : ((A i 0).val ^^^ (A 0 j).val) < 12
  · have hval := (two_coset_cell_dichotomy_fin16 hA hq (hi12 i) (hir i) (hj12 j) (hjc j)).1 hxor
    change (σ₃ (A i j)).val = _
    rw [hσ₃_lt _ (hval ▸ hxor), hval]
  · have hai4 : 4 ≤ (A i 0).val := by
      by_contra hlt
      have hlt' : (A i 0).val < 4 := Nat.lt_of_not_le hlt
      have hx : ∀ x : Fin 4, ∀ y : Fin 12, x.val ^^^ y.val < 12 := by decide
      have h1 : (A i 0).val ^^^ (A 0 j).val < 12 := hx ⟨(A i 0).val, hlt'⟩ ⟨(A 0 j).val, hj12 j⟩
      omega
    have haj4 : 4 ≤ (A 0 j).val := by
      by_contra hlt
      have hlt' : (A 0 j).val < 4 := Nat.lt_of_not_le hlt
      have hx : ∀ x : Fin 12, ∀ y : Fin 4, x.val ^^^ y.val < 12 := by decide
      have h1 : (A i 0).val ^^^ (A 0 j).val < 12 := hx ⟨(A i 0).val, hi12 i⟩ ⟨(A 0 j).val, hlt'⟩
      omega
    by_cases hi8 : (A i 0).val < 8
    · have hj8 : 8 ≤ (A 0 j).val := by
        have h1 : ∀ x y : Fin 12, x.val < 8 → y.val < 8 → x.val ^^^ y.val < 8 := by decide
        by_contra hlt
        have hlt' : (A 0 j).val < 8 := Nat.lt_of_not_le hlt
        have h2 : (A i 0).val ^^^ (A 0 j).val < 8 :=
          h1 ⟨(A i 0).val, hi12 i⟩ ⟨(A 0 j).val, hj12 j⟩ hi8 hlt'
        omega
      let x : Fin 4 := ⟨(A i 0).val ^^^ 4, by
        have hx : ∀ c : Fin 8, 4 ≤ c.val → c.val ^^^ 4 < 4 := by decide
        exact hx ⟨(A i 0).val, hi8⟩ hai4⟩
      let y : Fin 4 := ⟨(A 0 j).val ^^^ 8, by
        have hx : ∀ c : Fin 12, 8 ≤ c.val → c.val ^^^ 8 < 4 := by decide
        exact hx ⟨(A 0 j).val, hj12 j⟩ hj8⟩
      have hix : ir x = i := hA.inj_col 0 (Fin.ext ((hir_val x).trans (by
        dsimp [x]; rw [Nat.xor_comm 4, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero])))
      have hjy : jc y = j := hA.inj_row 0 (Fin.ext ((hjc_val y).trans (by
        dsimp [y]; rw [Nat.xor_comm 8, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero])))
      rw [← hix, ← hjy, hS_all x y, ← hir_val x, ← hjc_val y]
    · have hi_ge8 : 8 ≤ (A i 0).val := Nat.le_of_not_lt hi8
      have hj8 : (A 0 j).val < 8 := by
        have h1 : ∀ x y : Fin 12, 8 ≤ x.val → 8 ≤ y.val → x.val ^^^ y.val < 4 := by decide
        by_contra hge
        have hge' : 8 ≤ (A 0 j).val := Nat.le_of_not_lt hge
        have h2 : (A i 0).val ^^^ (A 0 j).val < 4 :=
          h1 ⟨(A i 0).val, hi12 i⟩ ⟨(A 0 j).val, hj12 j⟩ hi_ge8 hge'
        omega
      let a : Fin 4 := ⟨(A i 0).val ^^^ 8, by
        have hx : ∀ c : Fin 12, 8 ≤ c.val → c.val ^^^ 8 < 4 := by decide
        exact hx ⟨(A i 0).val, hi12 i⟩ hi_ge8⟩
      let b : Fin 4 := ⟨(A 0 j).val ^^^ 4, by
        have hx : ∀ c : Fin 8, 4 ≤ c.val → c.val ^^^ 4 < 4 := by decide
        exact hx ⟨(A 0 j).val, hj8⟩ haj4⟩
      let y : Fin 4 := ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow (n := 2) a.isLt b.isLt⟩
      have ha_eq : (A i 0).val = 8 ^^^ a.val := by
        dsimp [a]; rw [Nat.xor_comm 8, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      have hb_eq : (A 0 j).val = 4 ^^^ b.val := by
        dsimp [b]; rw [Nat.xor_comm 4, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      have h1_lt : (A (ir 0) 0).val ^^^ (A 0 j).val < 12 := by
        rw [hir_val 0, hb_eq]
        have hx : ∀ d : Fin 4, (4 ^^^ 0) ^^^ (4 ^^^ d.val) < 12 := by decide
        exact hx b
      have h2_lt : (A i 0).val ^^^ (A 0 (jc y)).val < 12 := by
        rw [ha_eq, hjc_val y]
        have hx : ∀ c d : Fin 4, (8 ^^^ c.val) ^^^ (8 ^^^ (c.val ^^^ d.val)) < 12 := by decide
        exact hx a b
      have hv1 := (two_coset_cell_dichotomy_fin16 hA hq (hi12 (ir 0)) (hir (ir 0))
        (hj12 j) (hjc j)).1 h1_lt
      have hv2 := (two_coset_cell_dichotomy_fin16 hA hq (hi12 i) (hir i)
        (hj12 (jc y)) (hjc (jc y))).1 h2_lt
      have heqA : A (ir 0) j = A i (jc y) := by
        refine Fin.ext (hv1.trans (?_ : _ = (A i 0).val ^^^ (A 0 (jc y)).val) |>.trans hv2.symm)
        rw [hir_val 0, hb_eq, ha_eq, hjc_val y]
        have hx : ∀ c d : Fin 4,
            (4 ^^^ 0) ^^^ (4 ^^^ d.val) = (8 ^^^ c.val) ^^^ (8 ^^^ (c.val ^^^ d.val)) := by decide
        exact hx a b
      have heqM : M i j = M (ir 0) (jc y) := congrArg σ₃ (hA.intercalate heqA).symm
      rw [congrArg Fin.val heqM, hS_all 0 y, ha_eq, hb_eq]
      have hx : ∀ c d : Fin 4,
          (4 ^^^ 0) ^^^ (8 ^^^ (c.val ^^^ d.val)) = (8 ^^^ c.val) ^^^ (4 ^^^ d.val) := by decide
      exact hx a b

private lemma cross_coset_three_three_inj {A : Matrix (Fin 10) (Fin 10) (Fin 16)}
    (hA : A.IsIntercalate) (hi12 : ∀ i : Fin 10, (A i 0).val < 12)
    (hj12 : ∀ j : Fin 10, (A 0 j).val < 12)
    {R1 C2 : Finset (Fin 10)} {r1Map c2Map : Fin 10 → Fin 4} {g12 : Fin 4 → Fin 16}
    (hr1_inj : Set.InjOn r1Map R1) (hc2_inj : Set.InjOn c2Map C2)
    (hr1_val : ∀ i ∈ R1, (r1Map i).val = (A i 0).val ^^^ 4)
    (hc2_val : ∀ j ∈ C2, (c2Map j).val = (A 0 j).val ^^^ 8)
    (hg12_12 : ∀ i ∈ R1, ∀ j ∈ C2, ∀ t : Fin 4,
      (A i 0).val ^^^ (A 0 j).val = 12 ^^^ t.val → A i j = g12 t)
    (hR1_3 : R1.card = 3) (hC2_3 : C2.card = 3) :
    Function.Injective g12 := by
  intro t₁ t₂ heq
  by_contra hne
  let U : Finset (Fin 4) := R1.image r1Map
  let V : Finset (Fin 4) := C2.image c2Map
  have hU3 : U.card = 3 := (Finset.card_image_of_injOn hr1_inj).trans hR1_3
  have hV3 : V.card = 3 := (Finset.card_image_of_injOn hc2_inj).trans hC2_3
  let sh1 : Fin 4 → Fin 4 := fun y ↦ ⟨y.val ^^^ t₁.val, Nat.xor_lt_two_pow (n := 2) y.isLt t₁.isLt⟩
  let sh2 : Fin 4 → Fin 4 := fun y ↦ ⟨y.val ^^^ t₂.val, Nat.xor_lt_two_pow (n := 2) y.isLt t₂.isLt⟩
  have hsh1_inj : Function.Injective sh1 := fun y₁ y₂ h ↦
    Fin.ext (xor_inj_right' (congrArg Fin.val h))
  have hsh2_inj : Function.Injective sh2 := fun y₁ y₂ h ↦
    Fin.ext (xor_inj_right' (congrArg Fin.val h))
  have hV1 : (V.image sh1).card = 3 := (Finset.card_image_of_injective _ hsh1_inj).trans hV3
  have hV2 : (V.image sh2).card = 3 := (Finset.card_image_of_injective _ hsh2_inj).trans hV3
  have hV12 : 2 ≤ (V.image sh1 ∩ V.image sh2).card := by
    have hu := Finset.card_union_add_card_inter (V.image sh1) (V.image sh2)
    have hle : (V.image sh1 ∪ V.image sh2).card ≤ 4 :=
      le_trans (Finset.card_le_univ _) (by decide)
    omega
  have hUV : 0 < (U ∩ (V.image sh1 ∩ V.image sh2)).card := by
    have hu := Finset.card_union_add_card_inter U (V.image sh1 ∩ V.image sh2)
    have hle : (U ∪ (V.image sh1 ∩ V.image sh2)).card ≤ 4 :=
      le_trans (Finset.card_le_univ _) (by decide)
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hUV
  rcases Finset.mem_inter.mp hx with ⟨hxU, hxV12⟩
  rcases Finset.mem_inter.mp hxV12 with ⟨hxV1, hxV2⟩
  rcases Finset.mem_image.mp hxU with ⟨i₀, hi₀, hi₀x⟩
  rcases Finset.mem_image.mp hxV1 with ⟨y₁, hy₁V, hy₁x⟩
  rcases Finset.mem_image.mp hy₁V with ⟨j₁, hj₁, hj₁y⟩
  rcases Finset.mem_image.mp hxV2 with ⟨y₂, hy₂V, hy₂x⟩
  rcases Finset.mem_image.mp hy₂V with ⟨j₂, hj₂, hj₂y⟩
  have hv1 : (A i₀ 0).val ^^^ 4 = ((A 0 j₁).val ^^^ 8) ^^^ t₁.val :=
    (hr1_val i₀ hi₀).symm.trans ((congrArg Fin.val hi₀x).trans
      ((congrArg Fin.val hy₁x).symm.trans
        (congrArg (· ^^^ t₁.val) ((congrArg Fin.val hj₁y).symm.trans (hc2_val j₁ hj₁)))))
  have hv2 : (A i₀ 0).val ^^^ 4 = ((A 0 j₂).val ^^^ 8) ^^^ t₂.val :=
    (hr1_val i₀ hi₀).symm.trans ((congrArg Fin.val hi₀x).trans
      ((congrArg Fin.val hy₂x).symm.trans
        (congrArg (· ^^^ t₂.val) ((congrArg Fin.val hj₂y).symm.trans (hc2_val j₂ hj₂)))))
  have hx_eq : ∀ a b : Fin 12, ∀ t : Fin 4, a.val ^^^ 4 = (b.val ^^^ 8) ^^^ t.val →
      a.val ^^^ b.val = 12 ^^^ t.val := by decide
  have hm1 : A i₀ j₁ = g12 t₁ :=
    hg12_12 i₀ hi₀ j₁ hj₁ t₁ (hx_eq ⟨(A i₀ 0).val, hi12 i₀⟩ ⟨(A 0 j₁).val, hj12 j₁⟩ t₁ hv1)
  have hm2 : A i₀ j₂ = g12 t₂ :=
    hg12_12 i₀ hi₀ j₂ hj₂ t₂ (hx_eq ⟨(A i₀ 0).val, hi12 i₀⟩ ⟨(A 0 j₂).val, hj12 j₂⟩ t₂ hv2)
  have hjj : j₁ = j₂ := hA.inj_row i₀ (hm1.trans (heq.trans hm2.symm))
  subst hjj
  exact hne (Fin.ext (xor_inj_left' (hv1.symm.trans hv2)))

private lemma cross_coset_four_inj_row {A : Matrix (Fin 10) (Fin 10) (Fin 16)}
    (hA : A.IsIntercalate) {bR bC : ℕ} (hb : (bR = 4 ∧ bC = 8) ∨ (bR = 8 ∧ bC = 4))
    {S_R S_C : Finset (Fin 10)} {g12 : Fin 4 → Fin 16}
    (hsurj : ∀ d : Fin 4, ∃ i ∈ S_R, (A i 0).val = bR ^^^ d.val)
    (hc_pos : 0 < S_C.card)
    (hc_form : ∀ j ∈ S_C, ∃ y : Fin 4, (A 0 j).val = bC ^^^ y.val)
    (hg : ∀ i ∈ S_R, ∀ j ∈ S_C, ∀ t : Fin 4,
      (A i 0).val ^^^ (A 0 j).val = 12 ^^^ t.val → A i j = g12 t) :
    Function.Injective g12 := by
  intro t₁ t₂ heq
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hc_pos
  obtain ⟨y, hy⟩ := hc_form j₀ hj₀
  obtain ⟨i₁, hi₁_mem, hi₁⟩ :=
    hsurj ⟨y.val ^^^ t₁.val, Nat.xor_lt_two_pow (n := 2) y.isLt t₁.isLt⟩
  obtain ⟨i₂, hi₂_mem, hi₂⟩ :=
    hsurj ⟨y.val ^^^ t₂.val, Nat.xor_lt_two_pow (n := 2) y.isLt t₂.isLt⟩
  have hxor_id : ∀ d t : Fin 4, (bR ^^^ (d.val ^^^ t.val)) ^^^ (bC ^^^ d.val) = 12 ^^^ t.val := by
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hm1 : A i₁ j₀ = g12 t₁ := hg i₁ hi₁_mem j₀ hj₀ t₁ (by rw [hi₁, hy]; exact hxor_id y t₁)
  have hm2 : A i₂ j₀ = g12 t₂ := hg i₂ hi₂_mem j₀ hj₀ t₂ (by rw [hi₂, hy]; exact hxor_id y t₂)
  have hii : i₁ = i₂ := hA.inj_col j₀ (hm1.trans (heq.trans hm2.symm))
  have hv : bR ^^^ (y.val ^^^ t₁.val) = bR ^^^ (y.val ^^^ t₂.val) :=
    hi₁.symm.trans ((congrArg (fun i ↦ (A i 0).val) hii).trans hi₂)
  exact Fin.ext (xor_inj_left' (xor_inj_left' hv))

private lemma cross_coset_four_inj_col {A : Matrix (Fin 10) (Fin 10) (Fin 16)}
    (hA : A.IsIntercalate) {bR bC : ℕ} (hb : (bR = 4 ∧ bC = 8) ∨ (bR = 8 ∧ bC = 4))
    {S_R S_C : Finset (Fin 10)} {g12 : Fin 4 → Fin 16}
    (hr_pos : 0 < S_R.card)
    (hr_form : ∀ i ∈ S_R, ∃ x : Fin 4, (A i 0).val = bR ^^^ x.val)
    (hsurj : ∀ d : Fin 4, ∃ j ∈ S_C, (A 0 j).val = bC ^^^ d.val)
    (hg : ∀ i ∈ S_R, ∀ j ∈ S_C, ∀ t : Fin 4,
      (A i 0).val ^^^ (A 0 j).val = 12 ^^^ t.val → A i j = g12 t) :
    Function.Injective g12 := by
  intro t₁ t₂ heq
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hr_pos
  obtain ⟨x, hx⟩ := hr_form i₀ hi₀
  obtain ⟨j₁, hj₁_mem, hj₁⟩ :=
    hsurj ⟨x.val ^^^ t₁.val, Nat.xor_lt_two_pow (n := 2) x.isLt t₁.isLt⟩
  obtain ⟨j₂, hj₂_mem, hj₂⟩ :=
    hsurj ⟨x.val ^^^ t₂.val, Nat.xor_lt_two_pow (n := 2) x.isLt t₂.isLt⟩
  have hxor_id : ∀ d t : Fin 4, (bR ^^^ d.val) ^^^ (bC ^^^ (d.val ^^^ t.val)) = 12 ^^^ t.val := by
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hm1 : A i₀ j₁ = g12 t₁ := hg i₀ hi₀ j₁ hj₁_mem t₁ (by rw [hx, hj₁]; exact hxor_id x t₁)
  have hm2 : A i₀ j₂ = g12 t₂ := hg i₀ hi₀ j₂ hj₂_mem t₂ (by rw [hx, hj₂]; exact hxor_id x t₂)
  have hjj : j₁ = j₂ := hA.inj_row i₀ (hm1.trans (heq.trans hm2.symm))
  have hv : bC ^^^ (x.val ^^^ t₁.val) = bC ^^^ (x.val ^^^ t₂.val) :=
    hj₁.symm.trans ((congrArg (fun j ↦ (A 0 j).val) hjj).trans hj₂)
  exact Fin.ext (xor_inj_left' (xor_inj_left' hv))

private lemma branch2_no_B3 {A : Matrix (Fin 10) (Fin 10) (Fin 16)} (hA : A.IsIntercalate)
    (hq : ∀ s t : Fin 10, s.val < 4 → t.val < 4 → (A s t).val = s.val ^^^ t.val)
    {k₂ : Fin 10} (h40 : (A 4 0).val = 4) (h04 : (A 0 4).val = 4)
    (hk₂0 : (A k₂ 0).val = 8) (h0k₂ : (A 0 k₂).val = 8)
    (hi12 : ∀ i : Fin 10, (A i 0).val < 12)
    (hir : ∀ i : Fin 10, ∀ s : Fin 4, (A i (f4Ten s)).val = (A i 0).val ^^^ s.val)
    (hj12 : ∀ j : Fin 10, (A 0 j).val < 12)
    (hjc : ∀ j : Fin 10, ∀ s : Fin 4, (A (f4Ten s) j).val = s.val ^^^ (A 0 j).val) :
    ∃ (u v : Fin 10 → Fin 16) (σ : Equiv.Perm (Fin 16)),
      Function.Injective u ∧ Function.Injective v ∧
        ∀ i j, σ (A i j) = dyadicIntercalateMatrix (n := 4) u v i j := by
  by_cases hs48 : (∀ x : Fin 4, ∃ i : Fin 10, (A i 0).val = 4 ^^^ x.val) ∧
      (∀ y : Fin 4, ∃ j : Fin 10, (A 0 j).val = 8 ^^^ y.val)
  · exact branch2_no_B3_four hA hq h04 hk₂0 hi12 hir hj12 hjc hs48.1 hs48.2
  · by_cases hs84 : (∀ x : Fin 4, ∃ i : Fin 10, (A i 0).val = 8 ^^^ x.val) ∧
        (∀ y : Fin 4, ∃ j : Fin 10, (A 0 j).val = 4 ^^^ y.val)
    · have hqT : ∀ s t : Fin 10, s.val < 4 → t.val < 4 → (Aᵀ s t).val = s.val ^^^ t.val :=
        fun s t hs ht ↦ (hq t s ht hs).trans (Nat.xor_comm _ _)
      obtain ⟨u, v, σ, hu, hv, hM⟩ := branch2_no_B3_four hA.transpose hqT h40 h0k₂ hj12
        (fun j s ↦ (hjc j s).trans (Nat.xor_comm _ _)) hi12
        (fun i s ↦ (hir i s).trans (Nat.xor_comm _ _)) hs84.2 hs84.1
      refine ⟨v, u, σ, hv, hu, fun i j ↦ (hM j i).trans (Fin.ext (Nat.xor_comm _ _))⟩
    · let R1 : Finset (Fin 10) := Finset.univ.filter fun i : Fin 10 ↦ 4 ≤ i.val ∧ (A i 0).val < 8
      let R2 : Finset (Fin 10) := Finset.univ.filter fun i : Fin 10 ↦ 4 ≤ i.val ∧ 8 ≤ (A i 0).val
      let C1 : Finset (Fin 10) := Finset.univ.filter fun j : Fin 10 ↦ 4 ≤ j.val ∧ (A 0 j).val < 8
      let C2 : Finset (Fin 10) := Finset.univ.filter fun j : Fin 10 ↦ 4 ≤ j.val ∧ 8 ≤ (A 0 j).val
      have h6_card : (Finset.univ.filter fun k : Fin 10 ↦ 4 ≤ k.val).card = 6 := by decide
      have hR_sum : R1.card + R2.card = 6 := by
        have hu_eq : R1 ∪ R2 = Finset.univ.filter (fun i : Fin 10 ↦ 4 ≤ i.val) := by
          ext i; simp only [R1, R2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and]; omega
        have hd_eq : Disjoint R1 R2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
        have hc := (Finset.card_union_of_disjoint hd_eq).symm
        rw [hu_eq, h6_card] at hc; omega
      have hC_sum : C1.card + C2.card = 6 := by
        have hu_eq : C1 ∪ C2 = Finset.univ.filter (fun j : Fin 10 ↦ 4 ≤ j.val) := by
          ext j; simp only [C1, C2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and]; omega
        have hd_eq : Disjoint C1 C2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
        have hc := (Finset.card_union_of_disjoint hd_eq).symm
        rw [hu_eq, h6_card] at hc; omega
      let r1Map : Fin 10 → Fin 4 := fun i ↦
        if h : 4 ≤ i.val ∧ (A i 0).val < 8 then
          ⟨(A i 0).val ^^^ 4, by
            have hge : 4 ≤ (A i 0).val := rSet4_ge_four hA hq h.1 0
            have hx : ∀ c : Fin 8, 4 ≤ c.val → c.val ^^^ 4 < 4 := by decide
            exact hx ⟨(A i 0).val, h.2⟩ hge⟩
        else 0
      let r2Map : Fin 10 → Fin 4 := fun i ↦
        if h : 4 ≤ i.val ∧ 8 ≤ (A i 0).val then
          ⟨(A i 0).val ^^^ 8, by
            have hx : ∀ c : Fin 12, 8 ≤ c.val → c.val ^^^ 8 < 4 := by decide
            exact hx ⟨(A i 0).val, hi12 i⟩ h.2⟩
        else 0
      let c1Map : Fin 10 → Fin 4 := fun j ↦
        if h : 4 ≤ j.val ∧ (A 0 j).val < 8 then
          ⟨(A 0 j).val ^^^ 4, by
            have hge : 4 ≤ (A 0 j).val := cSet4_ge_four hA hq h.1 0
            have hx : ∀ c : Fin 8, 4 ≤ c.val → c.val ^^^ 4 < 4 := by decide
            exact hx ⟨(A 0 j).val, h.2⟩ hge⟩
        else 0
      let c2Map : Fin 10 → Fin 4 := fun j ↦
        if h : 4 ≤ j.val ∧ 8 ≤ (A 0 j).val then
          ⟨(A 0 j).val ^^^ 8, by
            have hx : ∀ c : Fin 12, 8 ≤ c.val → c.val ^^^ 8 < 4 := by decide
            exact hx ⟨(A 0 j).val, hj12 j⟩ h.2⟩
        else 0
      have hr1_inj : Set.InjOn r1Map R1 := fun i₁ h₁ i₂ h₂ heq ↦ by
        rcases (Finset.mem_filter.mp h₁).2 with ⟨h1a, h1b⟩
        rcases (Finset.mem_filter.mp h₂).2 with ⟨h2a, h2b⟩
        simp only [r1Map, h1a, h1b, h2a, h2b, and_self, ↓reduceDIte] at heq
        exact hA.inj_col 0 (Fin.ext (xor_inj_right' (congrArg Fin.val heq)))
      have hr2_inj : Set.InjOn r2Map R2 := fun i₁ h₁ i₂ h₂ heq ↦ by
        rcases (Finset.mem_filter.mp h₁).2 with ⟨h1a, h1b⟩
        rcases (Finset.mem_filter.mp h₂).2 with ⟨h2a, h2b⟩
        simp only [r2Map, h1a, h1b, h2a, h2b, and_self, ↓reduceDIte] at heq
        exact hA.inj_col 0 (Fin.ext (xor_inj_right' (congrArg Fin.val heq)))
      have hc1_inj : Set.InjOn c1Map C1 := fun j₁ h₁ j₂ h₂ heq ↦ by
        rcases (Finset.mem_filter.mp h₁).2 with ⟨h1a, h1b⟩
        rcases (Finset.mem_filter.mp h₂).2 with ⟨h2a, h2b⟩
        simp only [c1Map, h1a, h1b, h2a, h2b, and_self, ↓reduceDIte] at heq
        exact hA.inj_row 0 (Fin.ext (xor_inj_right' (congrArg Fin.val heq)))
      have hc2_inj : Set.InjOn c2Map C2 := fun j₁ h₁ j₂ h₂ heq ↦ by
        rcases (Finset.mem_filter.mp h₁).2 with ⟨h1a, h1b⟩
        rcases (Finset.mem_filter.mp h₂).2 with ⟨h2a, h2b⟩
        simp only [c2Map, h1a, h1b, h2a, h2b, and_self, ↓reduceDIte] at heq
        exact hA.inj_row 0 (Fin.ext (xor_inj_right' (congrArg Fin.val heq)))
      have hR1_le4 : R1.card ≤ 4 :=
        (Finset.card_image_of_injOn hr1_inj).symm ▸ le_trans (Finset.card_le_univ _) (by decide)
      have hR2_le4 : R2.card ≤ 4 :=
        (Finset.card_image_of_injOn hr2_inj).symm ▸ le_trans (Finset.card_le_univ _) (by decide)
      have hC1_le4 : C1.card ≤ 4 :=
        (Finset.card_image_of_injOn hc1_inj).symm ▸ le_trans (Finset.card_le_univ _) (by decide)
      have hC2_le4 : C2.card ≤ 4 :=
        (Finset.card_image_of_injOn hc2_inj).symm ▸ le_trans (Finset.card_le_univ _) (by decide)
      have hR1_4_mem : R1.card = 4 → ∀ x : Fin 4, ∃ i ∈ R1, (A i 0).val = 4 ^^^ x.val :=
        fun hc4 x ↦ by
          have himg : R1.image r1Map = Finset.univ := Finset.eq_of_subset_of_card_le
            (Finset.subset_univ _) (by rw [Finset.card_image_of_injOn hr1_inj, hc4]; decide)
          rcases Finset.mem_image.mp (himg ▸ Finset.mem_univ x) with ⟨i, hi, rfl⟩
          rcases (Finset.mem_filter.mp hi).2 with ⟨h1a, h1b⟩
          refine ⟨i, hi, ?_⟩
          simp only [r1Map, h1a, h1b, and_self, ↓reduceDIte]
          rw [Nat.xor_comm 4, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      have hC2_4_mem : C2.card = 4 → ∀ y : Fin 4, ∃ j ∈ C2, (A 0 j).val = 8 ^^^ y.val :=
        fun hc4 y ↦ by
          have himg : C2.image c2Map = Finset.univ := Finset.eq_of_subset_of_card_le
            (Finset.subset_univ _) (by rw [Finset.card_image_of_injOn hc2_inj, hc4]; decide)
          rcases Finset.mem_image.mp (himg ▸ Finset.mem_univ y) with ⟨j, hj, rfl⟩
          rcases (Finset.mem_filter.mp hj).2 with ⟨h1a, h1b⟩
          refine ⟨j, hj, ?_⟩
          simp only [c2Map, h1a, h1b, and_self, ↓reduceDIte]
          rw [Nat.xor_comm 8, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      have hR2_4_mem : R2.card = 4 → ∀ x : Fin 4, ∃ i ∈ R2, (A i 0).val = 8 ^^^ x.val :=
        fun hc4 x ↦ by
          have himg : R2.image r2Map = Finset.univ := Finset.eq_of_subset_of_card_le
            (Finset.subset_univ _) (by rw [Finset.card_image_of_injOn hr2_inj, hc4]; decide)
          rcases Finset.mem_image.mp (himg ▸ Finset.mem_univ x) with ⟨i, hi, rfl⟩
          rcases (Finset.mem_filter.mp hi).2 with ⟨h1a, h1b⟩
          refine ⟨i, hi, ?_⟩
          simp only [r2Map, h1a, h1b, and_self, ↓reduceDIte]
          rw [Nat.xor_comm 8, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      have hC1_4_mem : C1.card = 4 → ∀ y : Fin 4, ∃ j ∈ C1, (A 0 j).val = 4 ^^^ y.val :=
        fun hc4 y ↦ by
          have himg : C1.image c1Map = Finset.univ := Finset.eq_of_subset_of_card_le
            (Finset.subset_univ _) (by rw [Finset.card_image_of_injOn hc1_inj, hc4]; decide)
          rcases Finset.mem_image.mp (himg ▸ Finset.mem_univ y) with ⟨j, hj, rfl⟩
          rcases (Finset.mem_filter.mp hj).2 with ⟨h1a, h1b⟩
          refine ⟨j, hj, ?_⟩
          simp only [c1Map, h1a, h1b, and_self, ↓reduceDIte]
          rw [Nat.xor_comm 4, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      have hnot_both_48 : ¬ (R1.card = 4 ∧ C2.card = 4) := fun ⟨h1, h2⟩ ↦
        hs48 ⟨fun x ↦ let ⟨i, _, hx⟩ := hR1_4_mem h1 x; ⟨i, hx⟩,
          fun y ↦ let ⟨j, _, hy⟩ := hC2_4_mem h2 y; ⟨j, hy⟩⟩
      have hnot_both_84 : ¬ (R2.card = 4 ∧ C1.card = 4) := fun ⟨h1, h2⟩ ↦
        hs84 ⟨fun x ↦ let ⟨i, _, hx⟩ := hR2_4_mem h1 x; ⟨i, hx⟩,
          fun y ↦ let ⟨j, _, hy⟩ := hC1_4_mem h2 y; ⟨j, hy⟩⟩
      have hsum_12 : 5 ≤ R1.card + C2.card := by omega
      have hsum_21 : 5 ≤ R2.card + C1.card := by omega
      have hex_12 : ∀ t : Fin 4, ∃ i ∈ R1, ∃ j ∈ C2,
          (A i 0).val ^^^ (A 0 j).val = 12 ^^^ t.val := fun t ↦ by
        let U : Finset (Fin 4) := R1.image r1Map
        let sh : Fin 4 → Fin 4 := fun y ↦
          ⟨y.val ^^^ t.val, Nat.xor_lt_two_pow (n := 2) y.isLt t.isLt⟩
        have hsh_inj : Function.Injective sh := fun y₁ y₂ h ↦
          Fin.ext (xor_inj_right' (congrArg Fin.val h))
        let V : Finset (Fin 4) := (C2.image c2Map).image sh
        have hU : U.card = R1.card := Finset.card_image_of_injOn hr1_inj
        have hV : V.card = C2.card := by
          rw [Finset.card_image_of_injective _ hsh_inj, Finset.card_image_of_injOn hc2_inj]
        have hun : (U ∪ V).card ≤ 4 := le_trans (Finset.card_le_univ _) (by decide)
        have hinc := Finset.card_union_add_card_inter U V
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (U ∩ V).card)
        rcases Finset.mem_inter.mp hw with ⟨hwU, hwV⟩
        rcases Finset.mem_image.mp hwU with ⟨i, hi, hiw⟩
        rcases Finset.mem_image.mp hwV with ⟨z, hz, hzw⟩
        rcases Finset.mem_image.mp hz with ⟨j, hj, hjz⟩
        rcases (Finset.mem_filter.mp hi).2 with ⟨h1a, h1b⟩
        rcases (Finset.mem_filter.mp hj).2 with ⟨h2a, h2b⟩
        simp only [r1Map, h1a, h1b, and_self, ↓reduceDIte] at hiw
        simp only [c2Map, h2a, h2b, and_self, ↓reduceDIte] at hjz
        have hvw : (A i 0).val ^^^ 4 = ((A 0 j).val ^^^ 8) ^^^ t.val :=
          (congrArg Fin.val hiw).trans ((congrArg Fin.val hzw).symm.trans
            (congrArg (· ^^^ t.val) (congrArg Fin.val hjz).symm))
        refine ⟨i, hi, j, hj, ?_⟩
        have hx : ∀ x y : Fin 12, ∀ t : Fin 4, x.val ^^^ 4 = (y.val ^^^ 8) ^^^ t.val →
            x.val ^^^ y.val = 12 ^^^ t.val := by decide
        exact hx ⟨(A i 0).val, hi12 i⟩ ⟨(A 0 j).val, hj12 j⟩ t hvw
      have hex_21 : ∀ t : Fin 4, ∃ i' ∈ R2, ∃ j' ∈ C1,
          (A i' 0).val ^^^ (A 0 j').val = 12 ^^^ t.val := fun t ↦ by
        let U : Finset (Fin 4) := R2.image r2Map
        let sh : Fin 4 → Fin 4 := fun y ↦
          ⟨y.val ^^^ t.val, Nat.xor_lt_two_pow (n := 2) y.isLt t.isLt⟩
        have hsh_inj : Function.Injective sh := fun y₁ y₂ h ↦
          Fin.ext (xor_inj_right' (congrArg Fin.val h))
        let V : Finset (Fin 4) := (C1.image c1Map).image sh
        have hU : U.card = R2.card := Finset.card_image_of_injOn hr2_inj
        have hV : V.card = C1.card := by
          rw [Finset.card_image_of_injective _ hsh_inj, Finset.card_image_of_injOn hc1_inj]
        have hun : (U ∪ V).card ≤ 4 := le_trans (Finset.card_le_univ _) (by decide)
        have hinc := Finset.card_union_add_card_inter U V
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (U ∩ V).card)
        rcases Finset.mem_inter.mp hw with ⟨hwU, hwV⟩
        rcases Finset.mem_image.mp hwU with ⟨i', hi', hiw⟩
        rcases Finset.mem_image.mp hwV with ⟨z, hz, hzw⟩
        rcases Finset.mem_image.mp hz with ⟨j', hj', hjz⟩
        rcases (Finset.mem_filter.mp hi').2 with ⟨h1a, h1b⟩
        rcases (Finset.mem_filter.mp hj').2 with ⟨h2a, h2b⟩
        simp only [r2Map, h1a, h1b, and_self, ↓reduceDIte] at hiw
        simp only [c1Map, h2a, h2b, and_self, ↓reduceDIte] at hjz
        have hvw : (A i' 0).val ^^^ 8 = ((A 0 j').val ^^^ 4) ^^^ t.val :=
          (congrArg Fin.val hiw).trans ((congrArg Fin.val hzw).symm.trans
            (congrArg (· ^^^ t.val) (congrArg Fin.val hjz).symm))
        refine ⟨i', hi', j', hj', ?_⟩
        have hx : ∀ x y : Fin 12, ∀ t : Fin 4, x.val ^^^ 8 = (y.val ^^^ 4) ^^^ t.val →
            x.val ^^^ y.val = 12 ^^^ t.val := by decide
        exact hx ⟨(A i' 0).val, hi12 i'⟩ ⟨(A 0 j').val, hj12 j'⟩ t hvw
      have hbridge : ∀ i ∈ R1, ∀ j ∈ C2, ∀ i' ∈ R2, ∀ j' ∈ C1,
          (A i 0).val ^^^ (A 0 j).val = (A i' 0).val ^^^ (A 0 j').val →
          A i j = A i' j' := by
        intro i hi j hj i' hi' j' hj' hxor_eq
        rcases (Finset.mem_filter.mp hi).2 with ⟨_, hi8⟩
        rcases (Finset.mem_filter.mp hj).2 with ⟨_, hj8⟩
        rcases (Finset.mem_filter.mp hi').2 with ⟨_, hi'8⟩
        rcases (Finset.mem_filter.mp hj').2 with ⟨_, hj'8⟩
        have hij'_lt : (A i 0).val ^^^ (A 0 j').val < 12 := by
          have hx : ∀ x y : Fin 8, x.val ^^^ y.val < 12 := by decide
          exact hx ⟨(A i 0).val, hi8⟩ ⟨(A 0 j').val, hj'8⟩
        have hi'j_lt : (A i' 0).val ^^^ (A 0 j).val < 12 := by
          have hx : ∀ x y : Fin 12, 8 ≤ x.val → 8 ≤ y.val → x.val ^^^ y.val < 12 := by decide
          exact hx ⟨(A i' 0).val, hi12 i'⟩ ⟨(A 0 j).val, hj12 j⟩ hi'8 hj8
        have heq : A i j' = A i' j := by
          refine Fin.ext ?_
          rw [(two_coset_cell_dichotomy_fin16 hA hq (hi12 i) (hir i) (hj12 j') (hjc j')).1 hij'_lt,
            (two_coset_cell_dichotomy_fin16 hA hq (hi12 i') (hir i') (hj12 j) (hjc j)).1 hi'j_lt]
          calc (A i 0).val ^^^ (A 0 j').val =
                ((A i 0).val ^^^ (A 0 j).val) ^^^ ((A 0 j).val ^^^ (A 0 j').val) := by
                rw [Nat.xor_assoc, ← Nat.xor_assoc (A 0 j).val, Nat.xor_self, Nat.zero_xor]
            _ = ((A i' 0).val ^^^ (A 0 j').val) ^^^ ((A 0 j').val ^^^ (A 0 j).val) := by
                rw [hxor_eq, Nat.xor_comm (A 0 j).val (A 0 j').val]
            _ = (A i' 0).val ^^^ (A 0 j).val := by
                rw [Nat.xor_assoc, ← Nat.xor_assoc (A 0 j').val, Nat.xor_self, Nat.zero_xor]
        exact hA.intercalate heq
      let g12 : Fin 4 → Fin 16 := fun t ↦
        let i' := Classical.choose (hex_21 t)
        let j' := Classical.choose (Classical.choose_spec (hex_21 t)).2
        A i' j'
      have hg12_spec : ∀ t : Fin 4, ∃ i' ∈ R2, ∃ j' ∈ C1,
          (A i' 0).val ^^^ (A 0 j').val = 12 ^^^ t.val ∧ g12 t = A i' j' := fun t ↦ by
        let i' := Classical.choose (hex_21 t)
        have hi' := Classical.choose_spec (hex_21 t)
        let j' := Classical.choose hi'.2
        have hj' := Classical.choose_spec hi'.2
        exact ⟨i', hi'.1, j', hj'.1, hj'.2, rfl⟩
      have hg12_12 : ∀ i ∈ R1, ∀ j ∈ C2, ∀ t : Fin 4,
          (A i 0).val ^^^ (A 0 j).val = 12 ^^^ t.val → A i j = g12 t := by
        intro i hi j hj t ht
        obtain ⟨i', hi', j', hj', ht', hg⟩ := hg12_spec t
        rw [hg]
        exact hbridge i hi j hj i' hi' j' hj' (ht.trans ht'.symm)
      have hg12_21 : ∀ i' ∈ R2, ∀ j' ∈ C1, ∀ t : Fin 4,
          (A i' 0).val ^^^ (A 0 j').val = 12 ^^^ t.val → A i' j' = g12 t := by
        intro i' hi' j' hj' t ht
        obtain ⟨i, hi, j, hj, ht12⟩ := hex_12 t
        rw [← hg12_12 i hi j hj t ht12]
        exact (hbridge i hi j hj i' hi' j' hj' (ht12.trans ht.symm)).symm
      have hg12_ge : ∀ t : Fin 4, 12 ≤ (g12 t).val := fun t ↦ by
        obtain ⟨i', _, j', _, ht', hg⟩ := hg12_spec t
        rw [hg]
        exact (two_coset_cell_dichotomy_fin16 hA hq (hi12 i') (hir i') (hj12 j') (hjc j')).2
          (by rw [ht']; fin_cases t <;> decide)
      have hr1_form : ∀ i ∈ R1, ∃ x : Fin 4, (A i 0).val = 4 ^^^ x.val := fun i hi ↦ by
        rcases (Finset.mem_filter.mp hi).2 with ⟨h1a, h1b⟩
        refine ⟨r1Map i, ?_⟩
        simp only [r1Map, h1a, h1b, and_self, ↓reduceDIte]
        rw [Nat.xor_comm 4, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      have hr2_form : ∀ i ∈ R2, ∃ x : Fin 4, (A i 0).val = 8 ^^^ x.val := fun i hi ↦ by
        rcases (Finset.mem_filter.mp hi).2 with ⟨h1a, h1b⟩
        refine ⟨r2Map i, ?_⟩
        simp only [r2Map, h1a, h1b, and_self, ↓reduceDIte]
        rw [Nat.xor_comm 8, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      have hc1_form : ∀ j ∈ C1, ∃ y : Fin 4, (A 0 j).val = 4 ^^^ y.val := fun j hj ↦ by
        rcases (Finset.mem_filter.mp hj).2 with ⟨h1a, h1b⟩
        refine ⟨c1Map j, ?_⟩
        simp only [c1Map, h1a, h1b, and_self, ↓reduceDIte]
        rw [Nat.xor_comm 4, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      have hc2_form : ∀ j ∈ C2, ∃ y : Fin 4, (A 0 j).val = 8 ^^^ y.val := fun j hj ↦ by
        rcases (Finset.mem_filter.mp hj).2 with ⟨h1a, h1b⟩
        refine ⟨c2Map j, ?_⟩
        simp only [c2Map, h1a, h1b, and_self, ↓reduceDIte]
        rw [Nat.xor_comm 8, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      have hg12_inj : Function.Injective g12 := by
        by_cases hR1_4 : R1.card = 4
        · exact cross_coset_four_inj_row hA (Or.inl ⟨rfl, rfl⟩) (hR1_4_mem hR1_4)
            (by omega) hc2_form hg12_12
        · by_cases hC2_4 : C2.card = 4
          · exact cross_coset_four_inj_col hA (Or.inl ⟨rfl, rfl⟩) (by omega) hr1_form
              (hC2_4_mem hC2_4) hg12_12
          · by_cases hR2_4 : R2.card = 4
            · exact cross_coset_four_inj_row hA (Or.inr ⟨rfl, rfl⟩) (hR2_4_mem hR2_4)
                (by omega) hc1_form hg12_21
            · by_cases hC1_4 : C1.card = 4
              · exact cross_coset_four_inj_col hA (Or.inr ⟨rfl, rfl⟩) (by omega) hr2_form
                  (hC1_4_mem hC1_4) hg12_21
              · exact cross_coset_three_three_inj hA hi12 hj12 hr1_inj hc2_inj
                  (fun i hi ↦ by
                    rcases (Finset.mem_filter.mp hi).2 with ⟨h1a, h1b⟩
                    simp [r1Map, h1a, h1b])
                  (fun j hj ↦ by
                    rcases (Finset.mem_filter.mp hj).2 with ⟨h1a, h1b⟩
                    simp [c2Map, h1a, h1b])
                  hg12_12 (by omega) (by omega)
      obtain ⟨σ₃, hσ₃_lt, hσ₃_eq⟩ := perm_fin16_block 12 4 (by decide) g12 hg12_inj hg12_ge
      let M : Matrix (Fin 10) (Fin 10) (Fin 16) := A.map σ₃
      have hI : M.IsIntercalate := hA.map σ₃.injective
      have h12_xor : ∀ t : Fin 4, 12 + t.val = 12 ^^^ t.val := by decide
      have hi0M : ∀ i : Fin 10, M i 0 = A i 0 := fun i ↦ hσ₃_lt _ (hi12 i)
      have h0jM : ∀ j : Fin 10, M 0 j = A 0 j := fun j ↦ hσ₃_lt _ (hj12 j)
      refine ⟨fun i ↦ M i 0, fun j ↦ M 0 j, σ₃, hI.inj_col 0, hI.inj_row 0, fun i j ↦ ?_⟩
      refine Fin.ext ?_
      change (M i j).val = (M i 0).val ^^^ (M 0 j).val
      rw [hi0M, h0jM]
      by_cases hxor : ((A i 0).val ^^^ (A 0 j).val) < 12
      · have hval := (two_coset_cell_dichotomy_fin16 hA hq (hi12 i) (hir i) (hj12 j) (hjc j)).1 hxor
        change (σ₃ (A i j)).val = _
        rw [hσ₃_lt _ (hval ▸ hxor), hval]
      · have hxor_ge12 : 12 ≤ (A i 0).val ^^^ (A 0 j).val := Nat.le_of_not_lt hxor
        have hi4 : 4 ≤ i.val := by
          by_contra hlt
          have hi_lt4 : i.val < 4 := Nat.lt_of_not_le hlt
          have h0 := hq i 0 hi_lt4 (by decide)
          change (A i 0).val = i.val ^^^ 0 at h0; rw [Nat.xor_zero] at h0
          have hai_lt4 : (A i 0).val < 4 := by omega
          have hx : ∀ x : Fin 4, ∀ y : Fin 12, x.val ^^^ y.val < 12 := by decide
          have h1 : (A i 0).val ^^^ (A 0 j).val < 12 :=
            hx ⟨(A i 0).val, hai_lt4⟩ ⟨(A 0 j).val, hj12 j⟩
          omega
        have hj4 : 4 ≤ j.val := by
          by_contra hlt
          have hj_lt4 : j.val < 4 := Nat.lt_of_not_le hlt
          have h0 := hq 0 j (by decide) hj_lt4
          change (A 0 j).val = 0 ^^^ j.val at h0; rw [Nat.zero_xor] at h0
          have haj_lt4 : (A 0 j).val < 4 := by omega
          have hx : ∀ x : Fin 12, ∀ y : Fin 4, x.val ^^^ y.val < 12 := by decide
          have h1 : (A i 0).val ^^^ (A 0 j).val < 12 :=
            hx ⟨(A i 0).val, hi12 i⟩ ⟨(A 0 j).val, haj_lt4⟩
          omega
        let t : Fin 4 := ⟨((A i 0).val ^^^ (A 0 j).val) ^^^ 12, by
          have hx : ∀ x y : Fin 12, 12 ≤ x.val ^^^ y.val →
              (x.val ^^^ y.val) ^^^ 12 < 4 := by decide
          exact hx ⟨(A i 0).val, hi12 i⟩ ⟨(A 0 j).val, hj12 j⟩ hxor_ge12⟩
        have ht_val : (A i 0).val ^^^ (A 0 j).val = 12 ^^^ t.val := by
          dsimp [t]; rw [Nat.xor_comm 12, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        by_cases hi8 : (A i 0).val < 8
        · have hj8 : 8 ≤ (A 0 j).val := by
            have h1 : ∀ x y : Fin 12, x.val < 8 → y.val < 8 → x.val ^^^ y.val < 8 := by decide
            by_contra hlt
            have hj_lt8 : (A 0 j).val < 8 := Nat.lt_of_not_le hlt
            have h2 : (A i 0).val ^^^ (A 0 j).val < 8 :=
              h1 ⟨(A i 0).val, hi12 i⟩ ⟨(A 0 j).val, hj12 j⟩ hi8 hj_lt8
            omega
          have hij_g : A i j = g12 t :=
            hg12_12 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi4, hi8⟩)
              j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj4, hj8⟩) t ht_val
          change (σ₃ (A i j)).val = _
          rw [hij_g, hσ₃_eq t, ht_val]; exact h12_xor t
        · have hi_ge8 : 8 ≤ (A i 0).val := Nat.le_of_not_lt hi8
          have hj8 : (A 0 j).val < 8 := by
            have h1 : ∀ x y : Fin 12, 8 ≤ x.val → 8 ≤ y.val → x.val ^^^ y.val < 4 := by decide
            by_contra hge
            have hj_ge8 : 8 ≤ (A 0 j).val := Nat.le_of_not_lt hge
            have h2 : (A i 0).val ^^^ (A 0 j).val < 4 :=
              h1 ⟨(A i 0).val, hi12 i⟩ ⟨(A 0 j).val, hj12 j⟩ hi_ge8 hj_ge8
            omega
          have hij_g : A i j = g12 t :=
            hg12_21 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi4, hi_ge8⟩)
              j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj4, hj8⟩) t ht_val
          change (σ₃ (A i j)).val = _
          rw [hij_g, hσ₃_eq t, ht_val]; exact h12_xor t

private lemma dyadic_branch_two {N : Matrix (Fin 10) (Fin 10) (Fin 16)}
    (hN : N.IsIntercalate)
    (h0 : ∀ a : Fin 10, a.val < 7 → N a a = 0)
    (hq : ∀ s t : Fin 10, s.val < 4 → t.val < 4 → (N s t).val = s.val ^^^ t.val)
    (hnot : ¬ (rSet4 N 4 = rSet4 N 5 ∧ rSet4 N 4 = rSet4 N 6)) :
    ∃ (u v : Fin 10 → Fin 16) (σ : Equiv.Perm (Fin 16)),
      Function.Injective u ∧ Function.Injective v ∧
        ∀ i j, σ (N i j) = dyadicIntercalateMatrix (n := 4) u v i j := by
  have hex_k₂ : ∃ k₂ : Fin 10, 4 ≤ k₂.val ∧ k₂.val < 7 ∧ rSet4 N 4 ≠ rSet4 N k₂ := by
    by_cases h45 : rSet4 N 4 = rSet4 N 5
    · exact ⟨6, by decide, by decide, fun h46 ↦ hnot ⟨h45, h46⟩⟩
    · exact ⟨5, by decide, by decide, h45⟩
  obtain ⟨k₂, hk₂_ge4, hk₂_lt7, h4k₂_ne⟩ := hex_k₂
  let g4 : Fin 4 → Fin 16 := fun t ↦ N 4 (f4Ten t)
  have hg4_inj : Function.Injective g4 := fun t₁ t₂ h ↦
    Fin.ext (by simpa [f4Ten] using congrArg Fin.val (hN.inj_row 4 h))
  obtain ⟨σ₁, hσ₁_lt, hσ₁_eq⟩ :=
    perm_fin16_block 4 4 (by decide) g4 hg4_inj (rSet4_ge_four hN hq (by decide))
  let M₁ : Matrix (Fin 10) (Fin 10) (Fin 16) := N.map σ₁
  have hI₁ : M₁.IsIntercalate := hN.map σ₁.injective
  have h0₁ : ∀ a : Fin 10, a.val < 7 → M₁ a a = 0 := fun a ha ↦ by
    change σ₁ (N a a) = 0; rw [h0 a ha]; exact hσ₁_lt 0 (by decide)
  have hq₁ : ∀ s t : Fin 10, s.val < 4 → t.val < 4 → (M₁ s t).val = s.val ^^^ t.val :=
    fun s t hs ht ↦ by
      change (σ₁ (N s t)).val = _
      rw [hσ₁_lt (N s t) (hq s t hs ht ▸ Nat.xor_lt_two_pow (n := 2) hs ht)]
      exact hq s t hs ht
  have hM₁_sym7 : ∀ a b : Fin 10, a.val < 7 → b.val < 7 → M₁ a b = M₁ b a := fun a b ha hb ↦
    hI₁.intercalate ((h0₁ a ha).trans (h0₁ b hb).symm)
  have hM₁_4t : ∀ t : Fin 4, (M₁ 4 (f4Ten t)).val = 4 ^^^ t.val := fun t ↦ by
    have h1 : M₁ 4 (f4Ten t) = ⟨4 + t.val, by have := t.isLt; omega⟩ := hσ₁_eq t
    rw [h1]; change 4 + t.val = 4 ^^^ t.val; fin_cases t <;> rfl
  have hM₁_t4 : ∀ t : Fin 4, (M₁ (f4Ten t) 4).val = 4 ^^^ t.val := fun t ↦ by
    rw [hM₁_sym7 (f4Ten t) 4 (by change t.val < 7; have := t.isLt; omega) (by decide)]
    exact hM₁_4t t
  have hr4k₂_ne₁ : rSet4 M₁ 4 ≠ rSet4 M₁ k₂ := fun heq ↦ by
    apply h4k₂_ne
    have himg := congrArg (Finset.image σ₁.symm) heq
    simpa [rSet4, M₁, Finset.image_image, Function.comp_def] using himg
  let gk₂ : Fin 4 → Fin 16 := fun t ↦ M₁ k₂ (f4Ten t)
  have hgk₂_inj : Function.Injective gk₂ := fun t₁ t₂ h ↦
    Fin.ext (by simpa [f4Ten] using congrArg Fin.val (hI₁.inj_row k₂ h))
  have hgk₂_ge8 : ∀ t : Fin 4, 8 ≤ (gk₂ t).val := fun t ↦ by
    have hge4 := rSet4_ge_four hI₁ hq₁ hk₂_ge4 t
    by_contra hlt8
    have hgk_lt8 : (gk₂ t).val < 8 := Nat.lt_of_not_le hlt8
    have hd_lt : (gk₂ t).val ^^^ 4 < 4 := by
      have hx : ∀ c : Fin 8, 4 ≤ c.val → c.val ^^^ 4 < 4 := by decide
      exact hx ⟨(gk₂ t).val, hgk_lt8⟩ hge4
    let d : Fin 4 := ⟨(gk₂ t).val ^^^ 4, hd_lt⟩
    have hab : M₁ k₂ (f4Ten t) = M₁ (f4Ten d) 4 := by
      refine Fin.ext ?_
      rw [hM₁_t4 d]; dsimp [d, gk₂]
      rw [Nat.xor_comm 4, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    have hdt : (M₁ k₂ 4).val = d.val ^^^ t.val :=
      (congrArg Fin.val (hI₁.intercalate hab)).trans (hq₁ (f4Ten d) (f4Ten t) d.isLt t.isLt)
    have hsub : rSet4 M₁ k₂ ⊆ rSet4 M₁ 4 := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨s, _, rfl⟩
      let s' : Fin 4 := ⟨s.val ^^^ (d.val ^^^ t.val),
        Nat.xor_lt_two_pow (n := 2) s.isLt (Nat.xor_lt_two_pow (n := 2) d.isLt t.isLt)⟩
      have hm_eq : M₁ k₂ 4 = M₁ (f4Ten s') (f4Ten s) := by
        refine Fin.ext (hdt.trans ?_)
        rw [hq₁ (f4Ten s') (f4Ten s) s'.isLt s.isLt]
        change d.val ^^^ t.val = (s.val ^^^ (d.val ^^^ t.val)) ^^^ s.val
        rw [Nat.xor_comm s.val, Nat.xor_assoc (d.val ^^^ t.val), Nat.xor_self, Nat.xor_zero]
      have hs' : M₁ k₂ (f4Ten s) = M₁ 4 (f4Ten s') :=
        (hI₁.intercalate hm_eq).trans
          (hM₁_sym7 (f4Ten s') 4 (by change s'.val < 7; have := s'.isLt; omega) (by decide))
      rw [hs']
      exact Finset.mem_image_of_mem _ (Finset.mem_univ s')
    have hc4 : (rSet4 M₁ 4).card = 4 := by
      have hinj : Function.Injective (fun s : Fin 4 ↦ M₁ 4 (f4Ten s)) := fun s₁ s₂ h ↦
        Fin.ext (by simpa [f4Ten] using congrArg Fin.val (hI₁.inj_row 4 h))
      rw [rSet4, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hck₂ : (rSet4 M₁ k₂).card = 4 := by
      rw [rSet4, Finset.card_image_of_injective _ hgk₂_inj, Finset.card_univ, Fintype.card_fin]
    exact hr4k₂_ne₁ (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  obtain ⟨σ₂, hσ₂_lt, hσ₂_eq⟩ := perm_fin16_block 8 4 (by decide) gk₂ hgk₂_inj hgk₂_ge8
  let A : Matrix (Fin 10) (Fin 10) (Fin 16) := M₁.map σ₂
  have hA : A.IsIntercalate := hI₁.map σ₂.injective
  have h0₂ : ∀ a : Fin 10, a.val < 7 → A a a = 0 := fun a ha ↦ by
    change σ₂ (M₁ a a) = 0; rw [h0₁ a ha]; exact hσ₂_lt 0 (by decide)
  have hq₂ : ∀ s t : Fin 10, s.val < 4 → t.val < 4 → (A s t).val = s.val ^^^ t.val :=
    fun s t hs ht ↦ by
      change (σ₂ (M₁ s t)).val = _
      have hlt8 : (M₁ s t).val < 8 := by
        rw [hq₁ s t hs ht]; have := Nat.xor_lt_two_pow (n := 2) hs ht; omega
      rw [hσ₂_lt _ hlt8]; exact hq₁ s t hs ht
  have hA_sym7 : ∀ a b : Fin 10, a.val < 7 → b.val < 7 → A a b = A b a := fun a b ha hb ↦
    hA.intercalate ((h0₂ a ha).trans (h0₂ b hb).symm)
  have h4r : ∀ t : Fin 4, (A 4 (f4Ten t)).val = 4 ^^^ t.val := fun t ↦ by
    change (σ₂ (M₁ 4 (f4Ten t))).val = _
    have hlt8 : (M₁ 4 (f4Ten t)).val < 8 := by rw [hM₁_4t t]; fin_cases t <;> decide
    rw [hσ₂_lt _ hlt8, hM₁_4t t]
  have h4c : ∀ t : Fin 4, (A (f4Ten t) 4).val = 4 ^^^ t.val := fun t ↦ by
    rw [hA_sym7 (f4Ten t) 4 (by change t.val < 7; have := t.isLt; omega) (by decide)]
    exact h4r t
  have hk₂r : ∀ t : Fin 4, (A k₂ (f4Ten t)).val = 8 ^^^ t.val := fun t ↦ by
    have h1 : A k₂ (f4Ten t) = ⟨8 + t.val, by have := t.isLt; omega⟩ := hσ₂_eq t
    rw [h1]; change 8 + t.val = 8 ^^^ t.val; fin_cases t <;> rfl
  have hk₂c : ∀ t : Fin 4, (A (f4Ten t) k₂).val = 8 ^^^ t.val := fun t ↦ by
    rw [hA_sym7 (f4Ten t) k₂ (by change t.val < 7; have := t.isLt; omega) hk₂_lt7]
    exact hk₂r t
  have h4k₂_eq : A 4 k₂ = A k₂ 4 := hA_sym7 4 k₂ (by decide) hk₂_lt7
  have hqAT : ∀ s t : Fin 10, s.val < 4 → t.val < 4 → (Aᵀ s t).val = s.val ^^^ t.val :=
    fun s t hs ht ↦ (hq₂ t s ht hs).trans (Nat.xor_comm _ _)
  by_cases hex_i₃ : ∃ i₃ : Fin 10, 4 ≤ i₃.val ∧ ∀ s : Fin 4, 12 ≤ (A i₃ (f4Ten s)).val
  · obtain ⟨i₃, hi₃_ge, hi₃_12⟩ := hex_i₃
    obtain ⟨u, v, σ₃, hu, hv, hM⟩ :=
      dyadic_of_three_coset_row_fin16 hA hq₂ h4k₂_eq h4r h4c hk₂r hk₂c hi₃_ge hi₃_12
    exact ⟨u, v, (σ₁.trans σ₂).trans σ₃, hu, hv, hM⟩
  · by_cases hex_j₃ : ∃ j₃ : Fin 10, 4 ≤ j₃.val ∧ ∀ s : Fin 4, 12 ≤ (A (f4Ten s) j₃).val
    · obtain ⟨j₃, hj₃_ge, hj₃_12⟩ := hex_j₃
      obtain ⟨u, v, σ₃, hu, hv, hM⟩ :=
        dyadic_of_three_coset_row_fin16 hA.transpose hqAT h4k₂_eq.symm h4c h4r hk₂c hk₂r
          hj₃_ge hj₃_12
      refine ⟨v, u, (σ₁.trans σ₂).trans σ₃, hv, hu, fun i j ↦ ?_⟩
      change σ₃ (A i j) = dyadicIntercalateMatrix (n := 4) v u i j
      exact (hM j i).trans (Fin.ext (Nat.xor_comm _ _))
    · push Not at hex_i₃ hex_j₃
      have hrow_all : ∀ i : Fin 10, (A i 0).val < 12 ∧
          ∀ s : Fin 4, (A i (f4Ten s)).val = (A i 0).val ^^^ s.val := fun i ↦ by
        rcases two_coset_row_dichotomy_fin16 hA hq₂ h4c hk₂c i with h | ⟨hi4, hi12⟩
        · exact h
        · obtain ⟨s, hs⟩ := hex_i₃ i hi4
          exact absurd (hi12 s) (Nat.not_le_of_gt hs)
      have hcol_all : ∀ j : Fin 10, (A 0 j).val < 12 ∧
          ∀ s : Fin 4, (A (f4Ten s) j).val = s.val ^^^ (A 0 j).val := fun j ↦ by
        rcases two_coset_row_dichotomy_fin16 hA.transpose hqAT h4r hk₂r j with
          ⟨hj12, h⟩ | ⟨hj4, hj12⟩
        · exact ⟨hj12, fun s ↦ (h s).trans (Nat.xor_comm _ _)⟩
        · obtain ⟨s, hs⟩ := hex_j₃ j hj4
          exact absurd (hj12 s) (Nat.not_le_of_gt hs)
      obtain ⟨u, v, σ₃, hu, hv, hM⟩ := branch2_no_B3 hA hq₂
        (by have h := h4r 0; change (A 4 0).val = 4 at h; exact h)
        (by have h := h4c 0; change (A 0 4).val = 4 at h; exact h)
        (by have h := hk₂r 0; change (A k₂ 0).val = 8 at h; exact h)
        (by have h := hk₂c 0; change (A 0 k₂).val = 8 at h; exact h)
        (fun i ↦ (hrow_all i).1) (fun i ↦ (hrow_all i).2)
        (fun j ↦ (hcol_all j).1) (fun j ↦ (hcol_all j).2)
      exact ⟨u, v, (σ₁.trans σ₂).trans σ₃, hu, hv, hM⟩

/-- Every `10 × 10` intercalate matrix with at most `16` colors embeds up to injective color
relabeling as a rank-`4` dyadic intercalate matrix `Matrix.dyadicIntercalateMatrix u v` over
`Fin 16` for injective coordinate maps `u, v : Fin 10 → Fin 16`. -/
theorem exists_dyadicIntercalateMatrix_ten_sixteen {γ : Type*} [DecidableEq γ]
    (M : Matrix (Fin 10) (Fin 10) γ) (hI : M.IsIntercalate) (hc : M.colorCount ≤ 16) :
    ∃ (u v : Fin 10 → Fin 16) (π : Fin 16 → γ),
      Function.Injective u ∧ Function.Injective v ∧ Function.Injective π ∧
        ∀ i j, M i j = π (dyadicIntercalateMatrix (n := 4) u v i j) := by
  let S : Finset γ := Finset.univ.image fun ij : Fin 10 × Fin 10 ↦ M ij.1 ij.2
  have hS_le : S.card ≤ 16 := by simpa [S, colorCount_def] using hc
  let eS : S ≃ Fin S.card := S.equivFin
  let ι : S → Fin 16 := fun x ↦ Fin.castLE hS_le (eS x)
  have hι_inj : Function.Injective ι := (Fin.castLE_injective hS_le).comp eS.injective
  let N₀ : Matrix (Fin 10) (Fin 10) (Fin 16) := Matrix.of fun i j ↦
    ι ⟨M i j, Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩⟩
  have hN₀_iff : ∀ i₁ j₁ i₂ j₂, N₀ i₁ j₁ = N₀ i₂ j₂ ↔ M i₁ j₁ = M i₂ j₂ :=
    fun i₁ j₁ i₂ j₂ ↦ ⟨fun h ↦ congrArg Subtype.val (hι_inj h),
      fun h ↦ congrArg ι (Subtype.ext h)⟩
  have hN₀ : N₀.IsIntercalate :=
    ⟨fun i _ _ h ↦ hI.inj_row i ((hN₀_iff _ _ _ _).mp h),
     fun j _ _ h ↦ hI.inj_col j ((hN₀_iff _ _ _ _).mp h),
     fun _ _ _ _ h ↦ (hN₀_iff _ _ _ _).mpr (hI.intercalate ((hN₀_iff _ _ _ _).mp h))⟩
  obtain ⟨p, q, σ₀, h0, hq⟩ := exists_quat_seven_zeros_fin16 N₀ hN₀
  let N : Matrix (Fin 10) (Fin 10) (Fin 16) := (N₀.submatrix p q).map σ₀
  have hN : N.IsIntercalate := (hN₀.submatrix p.injective q.injective).map σ₀.injective
  have hex_dyad : ∃ (u' v' : Fin 10 → Fin 16) (σ : Equiv.Perm (Fin 16)),
      Function.Injective u' ∧ Function.Injective v' ∧
        ∀ i j, σ (N i j) = dyadicIntercalateMatrix (n := 4) u' v' i j := by
    by_cases hsingle : rSet4 N 4 = rSet4 N 5 ∧ rSet4 N 4 = rSet4 N 6
    · exact dyadic_of_single_coset_fin16 hN h0 hq hsingle.1 hsingle.2
    · exact dyadic_branch_two hN h0 hq hsingle
  obtain ⟨u', v', σ, hu', hv', hN_eq⟩ := hex_dyad
  let u : Fin 10 → Fin 16 := fun i ↦ u' (p.symm i)
  let v : Fin 10 → Fin 16 := fun j ↦ v' (q.symm j)
  have hu : Function.Injective u := hu'.comp p.symm.injective
  have hv : Function.Injective v := hv'.comp q.symm.injective
  let σTot : Equiv.Perm (Fin 16) := σ₀.trans σ
  have hN₀_dyad : ∀ i j, σTot (N₀ i j) = dyadicIntercalateMatrix (n := 4) u v i j := fun i j ↦ by
    have h := hN_eq (p.symm i) (q.symm j)
    change σ (σ₀ (N₀ (p (p.symm i)) (q (q.symm j)))) =
      dyadicIntercalateMatrix (n := 4) u v i j at h
    rwa [p.apply_symm_apply, q.apply_symm_apply] at h
  have hsurj : ∀ z : Fin 16, ∃ ij : Fin 10 × Fin 10,
      dyadicIntercalateMatrix (n := 4) u v ij.1 ij.2 = z := by
    have hcc := colorCount_dyadicIntercalateMatrix_ten_sixteen hu hv
    rw [colorCount_def] at hcc
    have huniv : (Finset.univ.image fun ij : Fin 10 × Fin 10 ↦
        dyadicIntercalateMatrix (n := 4) u v ij.1 ij.2) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [hcc]; decide)
    intro z
    have hm : z ∈ Finset.univ.image (fun ij : Fin 10 × Fin 10 ↦
        dyadicIntercalateMatrix (n := 4) u v ij.1 ij.2) := huniv ▸ Finset.mem_univ z
    rcases Finset.mem_image.mp hm with ⟨ij, _, hij⟩
    exact ⟨ij, hij⟩
  let π : Fin 16 → γ := fun z ↦ M (Classical.choose (hsurj z)).1 (Classical.choose (hsurj z)).2
  have hπ_spec : ∀ z : Fin 16,
      dyadicIntercalateMatrix (n := 4) u v
        (Classical.choose (hsurj z)).1 (Classical.choose (hsurj z)).2 = z :=
    fun z ↦ Classical.choose_spec (hsurj z)
  have hπ_eq : ∀ i j, M i j = π (dyadicIntercalateMatrix (n := 4) u v i j) := fun i j ↦ by
    set z := dyadicIntercalateMatrix (n := 4) u v i j
    let ij := Classical.choose (hsurj z)
    have h1 : σTot (N₀ i j) = σTot (N₀ ij.1 ij.2) :=
      (hN₀_dyad i j).trans (hπ_spec z).symm |>.trans (hN₀_dyad ij.1 ij.2).symm
    exact (hN₀_iff i j ij.1 ij.2).mp (σTot.injective h1)
  have hπ_inj : Function.Injective π := fun z₁ z₂ h ↦ by
    let ij₁ := Classical.choose (hsurj z₁)
    let ij₂ := Classical.choose (hsurj z₂)
    have hN_eq' : N₀ ij₁.1 ij₁.2 = N₀ ij₂.1 ij₂.2 := (hN₀_iff _ _ _ _).mpr h
    rw [← hπ_spec z₁, ← hπ_spec z₂, ← hN₀_dyad ij₁.1 ij₁.2, ← hN₀_dyad ij₂.1 ij₂.2, hN_eq']
  exact ⟨u, v, π, hu, hv, hπ_inj, hπ_eq⟩

end CosetDecomposition

end Matrix

end
