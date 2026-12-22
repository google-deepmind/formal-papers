module

public import PaperLib.LinearAlgebra.QuadraticForm.IntercalateBlockAlignment

import Mathlib.Tactic.FinCases

/-!
# Three-Coset Row Dichotomy and Active Third-Coset Alignment over `Fin 16`

Continuing `PaperLib.LinearAlgebra.QuadraticForm.IntercalateBlockAlignment`, suppose a `10 × 10`
intercalate matrix `A` over `Fin 16` has the `4 × 4` bitwise-XOR corner on `{0, 1, 2, 3}²` together
with two disjoint `4`-cosets `B₁ = {4, 5, 6, 7}` and `B₂ = {8, 9, 10, 11}` realized across
`{0, 1, 2, 3}` by columns `4` and `k₂`. This module proves:

1. **Row and cell coset dichotomies** (`Matrix.two_coset_row_dichotomy_fin16`,
   `Matrix.two_coset_cell_dichotomy_fin16`): every row either aligns with `(A i 0) ^^^ s` inside
   `{0..11}` across columns `{0..3}` or maps `{0..3}` into the third coset `B₃ = {12, 13, 14, 15}`;
   moreover, any pair of `{0..11}`-aligned coordinates `(i, j)` satisfies
   `A i j = (A i 0) ^^^ (A 0 j)` when `(A i 0) ^^^ (A 0 j) < 12` and `12 ≤ A i j` otherwise.
2. **Active third-coset dyadic completion** (`Matrix.dyadic_of_three_coset_row_fin16`): whenever
   at least one row `i₃ ≥ 4` maps `{0..3}` into `B₃ = {12..15}`, relabeling `B₃` forces the entire
   `10 × 10` matrix to equal `Matrix.dyadicIntercalateMatrix u v`.

## Main declarations

* `Matrix.two_coset_row_dichotomy_fin16`: row coset dichotomy relative to `{0..3}`, `B₁`, and `B₂`.
* `Matrix.two_coset_cell_dichotomy_fin16`: XOR determination on `< 12` vs `≥ 12` cells for aligned
  rows and columns.
* `Matrix.dyadic_of_three_coset_row_fin16`: dyadic completion when some row realizes the third
  coset `B₃ = {12..15}` on columns `{0..3}`.

## References

* Jun Zhu, *On a Conjecture of D. B. Shapiro*, arXiv:2606.10391 (2026) (source licensed under
  CC0 1.0).
-/

public section

namespace Matrix

section ThreeCosetRow

private lemma xor_inj_left' {a b c : ℕ} (h : a ^^^ b = a ^^^ c) : b = c := by
  have h' := congrArg (a ^^^ ·) h
  simpa [← Nat.xor_assoc] using h'

private lemma xor_inj_right' {a b c : ℕ} (h : a ^^^ c = b ^^^ c) : a = b := by
  have h' := congrArg (· ^^^ c) h
  simpa [Nat.xor_assoc] using h'

private abbrev f4Ten (t : Fin 4) : Fin 10 := ⟨t.val, by have := t.isLt; omega⟩

private def rSet4 (M : Matrix (Fin 10) (Fin 10) (Fin 16)) (i : Fin 10) : Finset (Fin 16) :=
  Finset.univ.image fun t : Fin 4 ↦ M i (f4Ten t)

private def cSet4 (M : Matrix (Fin 10) (Fin 10) (Fin 16)) (j : Fin 10) : Finset (Fin 16) :=
  Finset.univ.image fun t : Fin 4 ↦ M (f4Ten t) j

private lemma rSet4_card {M : Matrix (Fin 10) (Fin 10) (Fin 16)} (hI : M.IsIntercalate)
    (i : Fin 10) : (rSet4 M i).card = 4 := by
  have hinj : Function.Injective (fun t : Fin 4 ↦ M i (f4Ten t)) := fun t₁ t₂ h ↦
    Fin.ext (by simpa [f4Ten] using congrArg Fin.val (hI.inj_row i h))
  rw [rSet4, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private lemma cSet4_card {M : Matrix (Fin 10) (Fin 10) (Fin 16)} (hI : M.IsIntercalate)
    (j : Fin 10) : (cSet4 M j).card = 4 := by
  have hinj : Function.Injective (fun t : Fin 4 ↦ M (f4Ten t) j) := fun t₁ t₂ h ↦
    Fin.ext (by simpa [f4Ten] using congrArg Fin.val (hI.inj_col j h))
  rw [cSet4, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private lemma rSet4_ge_four {M : Matrix (Fin 10) (Fin 10) (Fin 16)} (hI : M.IsIntercalate)
    (hq : ∀ s t : Fin 10, s.val < 4 → t.val < 4 → (M s t).val = s.val ^^^ t.val)
    {i : Fin 10} (hi : 4 ≤ i.val) (t : Fin 4) :
    4 ≤ (M i (f4Ten t)).val := by
  by_contra hlt
  have hlt4 : (M i (f4Ten t)).val < 4 := by omega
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
  have hlt4 : (M (f4Ten t) j).val < 4 := by omega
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

private lemma coset_align {M : Matrix (Fin 10) (Fin 10) (Fin 16)} (hI : M.IsIntercalate)
    (hq : ∀ s t : Fin 10, s.val < 4 → t.val < 4 → (M s t).val = s.val ^^^ t.val)
    {i j : Fin 10} {a b : Fin 4} (hab : M i (f4Ten a) = M (f4Ten b) j) :
    (M i j).val = a.val ^^^ b.val ∧
      (∀ t : Fin 4,
        M i (f4Ten ⟨t.val ^^^ (a.val ^^^ b.val),
          Nat.xor_lt_two_pow (n := 2) t.isLt (Nat.xor_lt_two_pow (n := 2) a.isLt b.isLt)⟩) =
          M (f4Ten t) j) ∧
      rSet4 M i = cSet4 M j := by
  have hmij : M i j = M (f4Ten b) (f4Ten a) := hI.intercalate hab
  have hv : (M i j).val = a.val ^^^ b.val := by
    rw [hmij, hq (f4Ten b) (f4Ten a) b.isLt a.isLt]
    exact Nat.xor_comm b.val a.val
  have hall : ∀ t : Fin 4,
      M i (f4Ten ⟨t.val ^^^ (a.val ^^^ b.val),
        Nat.xor_lt_two_pow (n := 2) t.isLt (Nat.xor_lt_two_pow (n := 2) a.isLt b.isLt)⟩) =
        M (f4Ten t) j := by
    intro t
    let t' : Fin 4 := ⟨t.val ^^^ (a.val ^^^ b.val),
      Nat.xor_lt_two_pow (n := 2) t.isLt (Nat.xor_lt_two_pow (n := 2) a.isLt b.isLt)⟩
    have hm_eq : M i j = M (f4Ten t) (f4Ten t') := by
      refine Fin.ext ?_
      rw [hv, hq (f4Ten t) (f4Ten t') t.isLt t'.isLt]
      change a.val ^^^ b.val = t.val ^^^ (t.val ^^^ (a.val ^^^ b.val))
      rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    exact hI.intercalate hm_eq
  refine ⟨hv, hall, ?_⟩
  ext c
  simp only [rSet4, cSet4, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, rfl⟩
    let t : Fin 4 := ⟨s.val ^^^ (a.val ^^^ b.val),
      Nat.xor_lt_two_pow (n := 2) s.isLt (Nat.xor_lt_two_pow (n := 2) a.isLt b.isLt)⟩
    refine ⟨t, ?_⟩
    rw [← hall t]
    congr 2; ext
    change (s.val ^^^ (a.val ^^^ b.val)) ^^^ (a.val ^^^ b.val) = s.val
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  · rintro ⟨t, rfl⟩
    exact ⟨⟨t.val ^^^ (a.val ^^^ b.val),
      Nat.xor_lt_two_pow (n := 2) t.isLt (Nat.xor_lt_two_pow (n := 2) a.isLt b.isLt)⟩, hall t⟩

private lemma val_lt_four_iff_rSet_eq_cSet {M : Matrix (Fin 10) (Fin 10) (Fin 16)}
    (hI : M.IsIntercalate)
    (hq : ∀ s t : Fin 10, s.val < 4 → t.val < 4 → (M s t).val = s.val ^^^ t.val)
    (i j : Fin 10) :
    (M i j).val < 4 ↔ rSet4 M i = cSet4 M j := by
  constructor
  · intro hlt
    let d : Fin 4 := ⟨(M i j).val, hlt⟩
    have heq : M i j = M (f4Ten 0) (f4Ten d) := by
      refine Fin.ext ?_
      rw [hq (f4Ten 0) (f4Ten d) (by decide) d.isLt]
      simp [d]
    exact (coset_align hI hq (hI.intercalate heq)).2.2
  · intro hset
    have hmem : M i (f4Ten 0) ∈ cSet4 M j :=
      hset ▸ Finset.mem_image_of_mem _ (Finset.mem_univ 0)
    rcases Finset.mem_image.mp hmem with ⟨b, _, hb⟩
    rw [(coset_align hI hq hb.symm).1]
    exact Nat.xor_lt_two_pow (n := 2) (by decide) b.isLt

private lemma align_row_with_col_coset {A : Matrix (Fin 10) (Fin 10) (Fin 16)}
    (hA : A.IsIntercalate)
    (hq : ∀ s t : Fin 10, s.val < 4 → t.val < 4 → (A s t).val = s.val ^^^ t.val)
    {j₀ : Fin 10} {base : ℕ} (hbase : base = 4 ∨ base = 8)
    (hj₀ : ∀ t : Fin 4, (A (f4Ten t) j₀).val = base ^^^ t.val)
    {i : Fin 10} {a b : Fin 4} (hab : A i (f4Ten a) = A (f4Ten b) j₀) :
    (A i 0).val < 12 ∧ ∀ s : Fin 4, (A i (f4Ten s)).val = (A i 0).val ^^^ s.val := by
  have hd_lt : a.val ^^^ b.val < 4 := Nat.xor_lt_two_pow (n := 2) a.isLt b.isLt
  have hform : ∀ s : Fin 4, (A i (f4Ten s)).val = (base ^^^ (a.val ^^^ b.val)) ^^^ s.val := by
    intro s
    let t : Fin 4 := ⟨s.val ^^^ (a.val ^^^ b.val), Nat.xor_lt_two_pow (n := 2) s.isLt hd_lt⟩
    have hal := (coset_align hA hq hab).2.1 t
    have hal' : A i (f4Ten s) = A (f4Ten t) j₀ := by
      convert hal using 2; ext
      change s.val = (s.val ^^^ (a.val ^^^ b.val)) ^^^ (a.val ^^^ b.val)
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    rw [hal', hj₀ t]
    change base ^^^ (s.val ^^^ (a.val ^^^ b.val)) = (base ^^^ (a.val ^^^ b.val)) ^^^ s.val
    rw [← Nat.xor_assoc, Nat.xor_comm base s.val, Nat.xor_assoc, Nat.xor_comm s.val]
  have h0_eq : (A i 0).val = base ^^^ (a.val ^^^ b.val) := by
    have h00 := hform 0
    change (A i 0).val = (base ^^^ (a.val ^^^ b.val)) ^^^ 0 at h00
    rwa [Nat.xor_zero] at h00
  refine ⟨?_, fun s ↦ h0_eq.symm ▸ hform s⟩
  rw [h0_eq]
  rcases hbase with rfl | rfl
  · have hlt : ∀ d : Fin 4, 4 ^^^ d.val < 12 := by decide
    exact hlt ⟨_, hd_lt⟩
  · have hlt : ∀ d : Fin 4, 8 ^^^ d.val < 12 := by decide
    exact hlt ⟨_, hd_lt⟩

/-- When an intercalate `10 × 10` matrix `A` over `Fin 16` has the `4 × 4` bitwise-XOR corner on
`{0..3}²` and columns `4` and `k₂` realizing `{4 ^^^ t}` and `{8 ^^^ t}` on `{0..3}`, every row `i`
either aligns as `(A i 0) ^^^ s` inside `{0..11}` across `{0..3}` or maps `{0..3}` into `{12..15}`.
-/
theorem two_coset_row_dichotomy_fin16 {A : Matrix (Fin 10) (Fin 10) (Fin 16)} (hA : A.IsIntercalate)
    (hq : ∀ s t : Fin 10, s.val < 4 → t.val < 4 → (A s t).val = s.val ^^^ t.val)
    {k₂ : Fin 10}
    (h4c : ∀ t : Fin 4, (A ⟨t.val, by have := t.isLt; omega⟩ 4).val = 4 ^^^ t.val)
    (hk₂c : ∀ t : Fin 4, (A ⟨t.val, by have := t.isLt; omega⟩ k₂).val = 8 ^^^ t.val)
    (i : Fin 10) :
    ((A i 0).val < 12 ∧
        ∀ s : Fin 4, (A i ⟨s.val, by have := s.isLt; omega⟩).val = (A i 0).val ^^^ s.val) ∨
      (4 ≤ i.val ∧ ∀ s : Fin 4, 12 ≤ (A i ⟨s.val, by have := s.isLt; omega⟩).val) := by
  by_cases hi : i.val < 4
  · left
    have hi0 : (A i 0).val = i.val := by
      have h := hq i 0 hi (by decide)
      change (A i 0).val = i.val ^^^ 0 at h
      rwa [Nat.xor_zero] at h
    exact ⟨by omega, fun s ↦ by rw [hi0]; exact hq i (f4Ten s) hi s.isLt⟩
  · have hi4 : 4 ≤ i.val := Nat.le_of_not_lt hi
    by_cases hall : ∀ s : Fin 4, 12 ≤ (A i (f4Ten s)).val
    · exact Or.inr ⟨hi4, hall⟩
    · push Not at hall
      obtain ⟨a, ha_lt12⟩ := hall
      have hge4 : 4 ≤ (A i (f4Ten a)).val := rSet4_ge_four hA hq hi4 a
      by_cases ha8 : (A i (f4Ten a)).val < 8
      · have hb_lt : (A i (f4Ten a)).val ^^^ 4 < 4 := by
          have hx : ∀ c : Fin 8, 4 ≤ c.val → c.val ^^^ 4 < 4 := by decide
          exact hx ⟨(A i (f4Ten a)).val, ha8⟩ hge4
        have hab : A i (f4Ten a) = A (f4Ten ⟨_, hb_lt⟩) 4 := by
          refine Fin.ext ?_
          rw [h4c ⟨_, hb_lt⟩]
          change (A i (f4Ten a)).val = 4 ^^^ ((A i (f4Ten a)).val ^^^ 4)
          rw [Nat.xor_comm 4, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        exact Or.inl (align_row_with_col_coset hA hq (Or.inl rfl) h4c hab)
      · have ha_ge8 : 8 ≤ (A i (f4Ten a)).val := Nat.le_of_not_lt ha8
        have hb_lt : (A i (f4Ten a)).val ^^^ 8 < 4 := by
          have hx : ∀ c : Fin 12, 8 ≤ c.val → c.val ^^^ 8 < 4 := by decide
          exact hx ⟨(A i (f4Ten a)).val, ha_lt12⟩ ha_ge8
        have hab : A i (f4Ten a) = A (f4Ten ⟨_, hb_lt⟩) k₂ := by
          refine Fin.ext ?_
          rw [hk₂c ⟨_, hb_lt⟩]
          change (A i (f4Ten a)).val = 8 ^^^ ((A i (f4Ten a)).val ^^^ 8)
          rw [Nat.xor_comm 8, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        exact Or.inl (align_row_with_col_coset hA hq (Or.inr rfl) hk₂c hab)

/-- For any `{0..11}`-aligned row `i` and column `j` of `A`, `(A i j).val` equals
`(A i 0).val ^^^ (A 0 j).val` when the XOR is `< 12` and satisfies `12 ≤ (A i j).val` otherwise. -/
theorem two_coset_cell_dichotomy_fin16 {A : Matrix (Fin 10) (Fin 10) (Fin 16)}
    (hA : A.IsIntercalate)
    (hq : ∀ s t : Fin 10, s.val < 4 → t.val < 4 → (A s t).val = s.val ^^^ t.val)
    {i j : Fin 10} (hi12 : (A i 0).val < 12)
    (hir : ∀ s : Fin 4, (A i ⟨s.val, by have := s.isLt; omega⟩).val = (A i 0).val ^^^ s.val)
    (hj12 : (A 0 j).val < 12)
    (hjc : ∀ s : Fin 4, (A ⟨s.val, by have := s.isLt; omega⟩ j).val = s.val ^^^ (A 0 j).val) :
    (((A i 0).val ^^^ (A 0 j).val) < 12 → (A i j).val = (A i 0).val ^^^ (A 0 j).val) ∧
      (12 ≤ (A i 0).val ^^^ (A 0 j).val → 12 ≤ (A i j).val) := by
  have hi_lt4_iff : i.val < 4 ↔ (A i 0).val < 4 :=
    ⟨fun h ↦ by
      have h0 := hq i 0 h (by decide)
      change (A i 0).val = i.val ^^^ 0 at h0
      rw [Nat.xor_zero] at h0; omega,
     fun h ↦ by
      by_contra hge
      have hi4 : 4 ≤ i.val := Nat.le_of_not_lt hge
      have h4 : 4 ≤ (A i 0).val := rSet4_ge_four hA hq hi4 0
      omega⟩
  have hj_lt4_iff : j.val < 4 ↔ (A 0 j).val < 4 :=
    ⟨fun h ↦ by
      have h0 := hq 0 j (by decide) h
      change (A 0 j).val = 0 ^^^ j.val at h0
      rw [Nat.zero_xor] at h0; omega,
     fun h ↦ by
      by_contra hge
      have hj4 : 4 ≤ j.val := Nat.le_of_not_lt hge
      have h4 : 4 ≤ (A 0 j).val := cSet4_ge_four hA hq hj4 0
      omega⟩
  constructor
  · intro hlt12
    by_cases hi : i.val < 4
    · have hi0 : (A i 0).val = i.val := by
        have h0 := hq i 0 hi (by decide)
        change (A i 0).val = i.val ^^^ 0 at h0
        rwa [Nat.xor_zero] at h0
      rw [hi0]; exact hjc ⟨i.val, hi⟩
    · by_cases hj : j.val < 4
      · have hj0 : (A 0 j).val = j.val := by
          have h0 := hq 0 j (by decide) hj
          change (A 0 j).val = 0 ^^^ j.val at h0
          rwa [Nat.zero_xor] at h0
        rw [hj0]; exact hir ⟨j.val, hj⟩
      · have hai : 4 ≤ (A i 0).val := by omega
        have haj : 4 ≤ (A 0 j).val := by omega
        have hd_lt : (A i 0).val ^^^ (A 0 j).val < 4 := by
          have hx : ∀ x y : Fin 12, 4 ≤ x.val → 4 ≤ y.val → x.val ^^^ y.val < 12 →
              x.val ^^^ y.val < 4 := by decide
          exact hx ⟨(A i 0).val, hi12⟩ ⟨(A 0 j).val, hj12⟩ hai haj hlt12
        let d : Fin 4 := ⟨(A i 0).val ^^^ (A 0 j).val, hd_lt⟩
        have hab : A i (f4Ten d) = A (f4Ten 0) j := by
          refine Fin.ext ?_
          rw [hir d, hjc 0]
          change (A i 0).val ^^^ ((A i 0).val ^^^ (A 0 j).val) = 0 ^^^ (A 0 j).val
          rw [← Nat.xor_assoc, Nat.xor_self]
        simpa [d] using (coset_align hA hq hab).1
  · intro hge12
    have hi4 : 4 ≤ i.val := by
      by_contra hlt
      have hx : ∀ x : Fin 4, ∀ y : Fin 12, x.val ^^^ y.val < 12 := by decide
      have h1 : (A i 0).val ^^^ (A 0 j).val < 12 :=
        hx ⟨(A i 0).val, hi_lt4_iff.mp (Nat.lt_of_not_le hlt)⟩ ⟨(A 0 j).val, hj12⟩
      omega
    have hj4 : 4 ≤ j.val := by
      by_contra hlt
      have hx : ∀ x : Fin 12, ∀ y : Fin 4, x.val ^^^ y.val < 12 := by decide
      have h1 : (A i 0).val ^^^ (A 0 j).val < 12 :=
        hx ⟨(A i 0).val, hi12⟩ ⟨(A 0 j).val, hj_lt4_iff.mp (Nat.lt_of_not_le hlt)⟩
      omega
    by_contra hlt
    have hz12 : (A i j).val < 12 := Nat.lt_of_not_le hlt
    by_cases hlt4 : (A i j).val < 4
    · have hr_eq := (val_lt_four_iff_rSet_eq_cSet hA hq i j).mp hlt4
      have hm : A i (f4Ten 0) ∈ cSet4 A j := hr_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ 0)
      rcases Finset.mem_image.mp hm with ⟨t, _, ht⟩
      have hv : (A i 0).val = t.val ^^^ (A 0 j).val := (congrArg Fin.val ht).symm.trans (hjc t)
      have hx : (A i 0).val ^^^ (A 0 j).val = t.val := by
        rw [hv, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      have := t.isLt
      omega
    · have hai : 4 ≤ (A i 0).val := by omega
      have haj : 4 ≤ (A 0 j).val := by omega
      have hzj : 4 ≤ (A i j).val := Nat.le_of_not_lt hlt4
      have hor_z : ((A i 0).val ^^^ (A i j).val) < 4 ∨ ((A i j).val ^^^ (A 0 j).val) < 4 := by
        by_cases hx8 : (A i 0).val < 8
        · have hy8 : 8 ≤ (A 0 j).val := by
            have h1 : ∀ x y : Fin 12, x.val < 8 → y.val < 8 → x.val ^^^ y.val < 8 := by decide
            by_contra hy_lt
            have hy_lt8 : (A 0 j).val < 8 := Nat.lt_of_not_le hy_lt
            have h2 : (A i 0).val ^^^ (A 0 j).val < 8 :=
              h1 ⟨(A i 0).val, hi12⟩ ⟨(A 0 j).val, hj12⟩ hx8 hy_lt8
            omega
          by_cases hz8 : (A i j).val < 8
          · left
            have h2 : ∀ x z : Fin 8, 4 ≤ x.val → 4 ≤ z.val → x.val ^^^ z.val < 4 := by decide
            exact h2 ⟨(A i 0).val, hx8⟩ ⟨(A i j).val, hz8⟩ hai hzj
          · right
            have hz_ge8 : 8 ≤ (A i j).val := Nat.le_of_not_lt hz8
            have h2 : ∀ z y : Fin 12, 8 ≤ z.val → 8 ≤ y.val → z.val ^^^ y.val < 4 := by decide
            exact h2 ⟨(A i j).val, hz12⟩ ⟨(A 0 j).val, hj12⟩ hz_ge8 hy8
        · have hx_ge8 : 8 ≤ (A i 0).val := Nat.le_of_not_lt hx8
          have hy8 : (A 0 j).val < 8 := by
            have h1 : ∀ x y : Fin 12, 8 ≤ x.val → 8 ≤ y.val → x.val ^^^ y.val < 4 := by decide
            by_contra hy_ge
            have hy_ge8 : 8 ≤ (A 0 j).val := Nat.le_of_not_lt hy_ge
            have h2 : (A i 0).val ^^^ (A 0 j).val < 4 :=
              h1 ⟨(A i 0).val, hi12⟩ ⟨(A 0 j).val, hj12⟩ hx_ge8 hy_ge8
            omega
          by_cases hz8 : (A i j).val < 8
          · right
            have h2 : ∀ z y : Fin 8, 4 ≤ z.val → 4 ≤ y.val → z.val ^^^ y.val < 4 := by decide
            exact h2 ⟨(A i j).val, hz8⟩ ⟨(A 0 j).val, hy8⟩ hzj haj
          · left
            have hz_ge8 : 8 ≤ (A i j).val := Nat.le_of_not_lt hz8
            have h2 : ∀ x z : Fin 12, 8 ≤ x.val → 8 ≤ z.val → x.val ^^^ z.val < 4 := by decide
            exact h2 ⟨(A i 0).val, hi12⟩ ⟨(A i j).val, hz12⟩ hx_ge8 hz_ge8
      rcases hor_z with hxz | hzy
      · have heq : A i j = A i (f4Ten ⟨_, hxz⟩) := by
          refine Fin.ext ?_
          rw [hir ⟨_, hxz⟩]
          change (A i j).val = (A i 0).val ^^^ ((A i 0).val ^^^ (A i j).val)
          rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
        have hv : j.val = (A i 0).val ^^^ (A i j).val := by
          simpa [f4Ten] using congrArg Fin.val (hA.inj_row i heq)
        omega
      · have heq : A i j = A (f4Ten ⟨_, hzy⟩) j := by
          refine Fin.ext ?_
          rw [hjc ⟨_, hzy⟩]
          change (A i j).val = ((A i j).val ^^^ (A 0 j).val) ^^^ (A 0 j).val
          rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        have hv : i.val = (A i j).val ^^^ (A 0 j).val := by
          simpa [f4Ten] using congrArg Fin.val (hA.inj_col j heq)
        omega

private lemma branch2_B3_row_lt12_col {M : Matrix (Fin 10) (Fin 10) (Fin 16)} (hI : M.IsIntercalate)
    (hq : ∀ s t : Fin 10, s.val < 4 → t.val < 4 → (M s t).val = s.val ^^^ t.val)
    {k₂ : Fin 10} (h40 : (M 4 0).val = 4) (h04 : (M 0 4).val = 4)
    (hk₂0 : (M k₂ 0).val = 8) (h0k₂ : (M 0 k₂).val = 8)
    (h4k₂ : (M 4 k₂).val = 12) (hk₂4 : (M k₂ 4).val = 12)
    (hall_r : ∀ i : Fin 10, ∀ s : Fin 4, (M i (f4Ten s)).val = (M i 0).val ^^^ s.val)
    (hall_c : ∀ j : Fin 10, ∀ s : Fin 4, (M (f4Ten s) j).val = s.val ^^^ (M 0 j).val)
    {i j : Fin 10} (hi : 12 ≤ (M i 0).val) (hj : (M 0 j).val < 12) :
    (M i j).val = (M i 0).val ^^^ (M 0 j).val := by
  by_cases hj4 : j.val < 4
  · have hj0 : (M 0 j).val = j.val := by
      have h0 := hq 0 j (by decide) hj4
      change (M 0 j).val = 0 ^^^ j.val at h0
      rwa [Nat.zero_xor] at h0
    rw [hj0]; exact hall_r i ⟨j.val, hj4⟩
  · have hj_ge4 : 4 ≤ j.val := Nat.le_of_not_lt hj4
    have hi4 : 4 ≤ i.val := by
      by_contra hlt
      have h0 := hq i 0 (Nat.lt_of_not_le hlt) (by decide)
      change (M i 0).val = i.val ^^^ 0 at h0
      rw [Nat.xor_zero] at h0; omega
    have hj0_ge4 : 4 ≤ (M 0 j).val := cSet4_ge_four hI hq hj_ge4 0
    have hd_lt : (M i 0).val ^^^ 12 < 4 := by
      have hx : ∀ c : Fin 16, 12 ≤ c.val → c.val ^^^ 12 < 4 := by decide
      exact hx (M i 0) hi
    let di : Fin 4 := ⟨(M i 0).val ^^^ 12, hd_lt⟩
    have hMi_di : (M i (f4Ten di)).val = 12 := by
      rw [hall_r i di]; dsimp [di]
      have hx : ∀ c : Fin 16, 12 ≤ c.val → c.val ^^^ (c.val ^^^ 12) = 12 := by decide
      exact hx (M i 0) hi
    have hMik₂ : (M i k₂).val = (M i 0).val ^^^ 8 := by
      have heq : M i (f4Ten di) = M 4 k₂ := Fin.ext (hMi_di.trans h4k₂.symm)
      rw [congrArg Fin.val (hI.intercalate heq), hall_r 4 di, h40]; dsimp [di]
      have hx : ∀ c : Fin 16, 4 ^^^ (c.val ^^^ 12) = c.val ^^^ 8 := by decide
      exact hx (M i 0)
    have hMi4 : (M i 4).val = (M i 0).val ^^^ 4 := by
      have heq : M i (f4Ten di) = M k₂ 4 := Fin.ext (hMi_di.trans hk₂4.symm)
      rw [congrArg Fin.val (hI.intercalate heq), hall_r k₂ di, hk₂0]; dsimp [di]
      have hx : ∀ c : Fin 16, 8 ^^^ (c.val ^^^ 12) = c.val ^^^ 4 := by decide
      exact hx (M i 0)
    have hmij_ge4 : 4 ≤ (M i j).val := by
      by_contra hlt4
      have hr_eq := (val_lt_four_iff_rSet_eq_cSet hI hq i j).mp (Nat.lt_of_not_le hlt4)
      have hm : M i (f4Ten 0) ∈ cSet4 M j := hr_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ 0)
      rcases Finset.mem_image.mp hm with ⟨t, _, ht⟩
      have hv : (M i 0).val = t.val ^^^ (M 0 j).val := (congrArg Fin.val ht).symm.trans (hall_c j t)
      have hx : ∀ t : Fin 4, ∀ y : Fin 12, t.val ^^^ y.val < 12 := by decide
      have h1 : t.val ^^^ (M 0 j).val < 12 := hx t ⟨(M 0 j).val, hj⟩
      omega
    have hmij_lt12 : (M i j).val < 12 := by
      by_contra hge12
      have ht_lt : (M i 0).val ^^^ (M i j).val < 4 := by
        have hx : ∀ c d : Fin 16, 12 ≤ c.val → 12 ≤ d.val → c.val ^^^ d.val < 4 := by decide
        exact hx (M i 0) (M i j) hi (Nat.le_of_not_lt hge12)
      have heq : M i j = M i (f4Ten ⟨_, ht_lt⟩) := by
        refine Fin.ext ?_
        rw [hall_r i ⟨_, ht_lt⟩]
        change (M i j).val = (M i 0).val ^^^ ((M i 0).val ^^^ (M i j).val)
        rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      have hv : j.val = (M i 0).val ^^^ (M i j).val := by
        simpa [f4Ten] using congrArg Fin.val (hI.inj_row i heq)
      omega
    by_cases hj8 : (M 0 j).val < 8
    · have hmij_ge8 : 8 ≤ (M i j).val := by
        by_contra hlt8
        have hm8 : (M i j).val < 8 := Nat.lt_of_not_le hlt8
        have ht_lt : (M i j).val ^^^ (M 0 j).val < 4 := by
          have hx : ∀ c d : Fin 8, 4 ≤ c.val → 4 ≤ d.val → c.val ^^^ d.val < 4 := by decide
          exact hx ⟨(M i j).val, hm8⟩ ⟨(M 0 j).val, hj8⟩ hmij_ge4 hj0_ge4
        have heq : M i j = M (f4Ten ⟨_, ht_lt⟩) j := by
          refine Fin.ext ?_
          rw [hall_c j ⟨_, ht_lt⟩]
          change (M i j).val = ((M i j).val ^^^ (M 0 j).val) ^^^ (M 0 j).val
          rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        have hv : i.val = (M i j).val ^^^ (M 0 j).val := by
          simpa [f4Ten] using congrArg Fin.val (hI.inj_col j heq)
        omega
      have ht_lt : (M i j).val ^^^ 8 < 4 := by
        have hx : ∀ c : Fin 12, 8 ≤ c.val → c.val ^^^ 8 < 4 := by decide
        exact hx ⟨(M i j).val, hmij_lt12⟩ hmij_ge8
      let t : Fin 4 := ⟨(M i j).val ^^^ 8, ht_lt⟩
      have heq : M i j = M (f4Ten t) k₂ := by
        refine Fin.ext ?_
        rw [hall_c k₂ t, h0k₂]; dsimp [t]
        rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      have hint := congrArg Fin.val (hI.intercalate heq)
      rw [hMik₂, hall_c j t] at hint
      dsimp [t] at hint
      calc (M i j).val = (((M i j).val ^^^ 8) ^^^ (M 0 j).val) ^^^ 8 ^^^ (M 0 j).val := by
            rw [Nat.xor_assoc ((M i j).val ^^^ 8), Nat.xor_comm (M 0 j).val 8,
              ← Nat.xor_assoc, Nat.xor_assoc (M i j).val, Nat.xor_self, Nat.xor_zero,
              Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        _ = (M i 0).val ^^^ (M 0 j).val := by
            rw [← hint, Nat.xor_assoc (M i 0).val, Nat.xor_self, Nat.xor_zero]
    · have hj_ge8 : 8 ≤ (M 0 j).val := Nat.le_of_not_lt hj8
      have hmij_lt8 : (M i j).val < 8 := by
        by_contra hge8
        have hm_ge8 : 8 ≤ (M i j).val := Nat.le_of_not_lt hge8
        have ht_lt : (M i j).val ^^^ (M 0 j).val < 4 := by
          have hx : ∀ c d : Fin 12, 8 ≤ c.val → 8 ≤ d.val → c.val ^^^ d.val < 4 := by decide
          exact hx ⟨(M i j).val, hmij_lt12⟩ ⟨(M 0 j).val, hj⟩ hm_ge8 hj_ge8
        have heq : M i j = M (f4Ten ⟨_, ht_lt⟩) j := by
          refine Fin.ext ?_
          rw [hall_c j ⟨_, ht_lt⟩]
          change (M i j).val = ((M i j).val ^^^ (M 0 j).val) ^^^ (M 0 j).val
          rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        have hv : i.val = (M i j).val ^^^ (M 0 j).val := by
          simpa [f4Ten] using congrArg Fin.val (hI.inj_col j heq)
        omega
      have ht_lt : (M i j).val ^^^ 4 < 4 := by
        have hx : ∀ c : Fin 8, 4 ≤ c.val → c.val ^^^ 4 < 4 := by decide
        exact hx ⟨(M i j).val, hmij_lt8⟩ hmij_ge4
      let t : Fin 4 := ⟨(M i j).val ^^^ 4, ht_lt⟩
      have heq : M i j = M (f4Ten t) 4 := by
        refine Fin.ext ?_
        rw [hall_c 4 t, h04]; dsimp [t]
        rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      have hint := congrArg Fin.val (hI.intercalate heq)
      rw [hMi4, hall_c j t] at hint
      dsimp [t] at hint
      calc (M i j).val = (((M i j).val ^^^ 4) ^^^ (M 0 j).val) ^^^ 4 ^^^ (M 0 j).val := by
            rw [Nat.xor_assoc ((M i j).val ^^^ 4), Nat.xor_comm (M 0 j).val 4,
              ← Nat.xor_assoc, Nat.xor_assoc (M i j).val, Nat.xor_self, Nat.xor_zero,
              Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        _ = (M i 0).val ^^^ (M 0 j).val := by
            rw [← hint, Nat.xor_assoc (M i 0).val, Nat.xor_self, Nat.xor_zero]

private lemma branch2_all_aligned_finish {M : Matrix (Fin 10) (Fin 10) (Fin 16)}
    (hI : M.IsIntercalate)
    (hq : ∀ s t : Fin 10, s.val < 4 → t.val < 4 → (M s t).val = s.val ^^^ t.val)
    {k₂ i₃ : Fin 10} (h40 : (M 4 0).val = 4) (h04 : (M 0 4).val = 4)
    (hk₂0 : (M k₂ 0).val = 8) (h0k₂ : (M 0 k₂).val = 8)
    (h4k₂ : (M 4 k₂).val = 12) (hk₂4 : (M k₂ 4).val = 12)
    (hall_r : ∀ i : Fin 10, ∀ s : Fin 4, (M i (f4Ten s)).val = (M i 0).val ^^^ s.val)
    (hall_c : ∀ j : Fin 10, ∀ s : Fin 4, (M (f4Ten s) j).val = s.val ^^^ (M 0 j).val)
    (hi₃ : 12 ≤ (M i₃ 0).val) (i j : Fin 10) :
    (M i j).val = (M i 0).val ^^^ (M 0 j).val := by
  by_cases hi12 : (M i 0).val < 12 <;> by_cases hj12 : (M 0 j).val < 12
  · by_cases hxor : ((M i 0).val ^^^ (M 0 j).val) < 12
    · exact (two_coset_cell_dichotomy_fin16 hI hq hi12 (hall_r i) hj12 (hall_c j)).1 hxor
    · have hge12 := (two_coset_cell_dichotomy_fin16 hI hq hi12 (hall_r i) hj12 (hall_c j)).2
        (Nat.le_of_not_lt hxor)
      have ht_lt : (M i₃ 0).val ^^^ (M i j).val < 4 := by
        have hx : ∀ c d : Fin 16, 12 ≤ c.val → 12 ≤ d.val → c.val ^^^ d.val < 4 := by decide
        exact hx (M i₃ 0) (M i j) hi₃ hge12
      let t : Fin 4 := ⟨(M i₃ 0).val ^^^ (M i j).val, ht_lt⟩
      have heq : M i j = M i₃ (f4Ten t) := by
        refine Fin.ext ?_
        rw [hall_r i₃ t]; dsimp [t]
        rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      have hint := congrArg Fin.val (hI.intercalate heq)
      have hi₃j := branch2_B3_row_lt12_col hI hq h40 h04 hk₂0 h0k₂ h4k₂ hk₂4
        hall_r hall_c hi₃ hj12
      rw [hall_r i t, hi₃j] at hint
      dsimp [t] at hint
      calc (M i j).val = (M i 0).val ^^^ ((M i 0).val ^^^ ((M i₃ 0).val ^^^ (M i j).val)) ^^^
          (M i₃ 0).val := by
            rw [← Nat.xor_assoc (M i 0).val, Nat.xor_self, Nat.zero_xor,
              Nat.xor_comm (M i₃ 0).val, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        _ = (M i 0).val ^^^ (M 0 j).val := by
            rw [hint, Nat.xor_assoc, Nat.xor_comm ((M i₃ 0).val ^^^ (M 0 j).val),
              ← Nat.xor_assoc (M i₃ 0).val, Nat.xor_self, Nat.zero_xor]
  · have hqT : ∀ s t : Fin 10, s.val < 4 → t.val < 4 → (Mᵀ s t).val = s.val ^^^ t.val :=
      fun s t hs ht ↦ (hq t s ht hs).trans (Nat.xor_comm _ _)
    have hj_ge12 : 12 ≤ (Mᵀ j 0).val := Nat.le_of_not_lt hj12
    have hT := branch2_B3_row_lt12_col hI.transpose hqT h04 h40 h0k₂ hk₂0 hk₂4 h4k₂
      (fun j' s ↦ (hall_c j' s).trans (Nat.xor_comm _ _))
      (fun i' s ↦ (hall_r i' s).trans (Nat.xor_comm _ _)) hj_ge12 hi12
    exact hT.trans (Nat.xor_comm _ _)
  · exact branch2_B3_row_lt12_col hI hq h40 h04 hk₂0 h0k₂ h4k₂ hk₂4
      hall_r hall_c (Nat.le_of_not_lt hi12) hj12
  · have hd_lt : (M i 0).val ^^^ (M 0 j).val < 4 := by
      have hx : ∀ c d : Fin 16, 12 ≤ c.val → 12 ≤ d.val → c.val ^^^ d.val < 4 := by decide
      exact hx (M i 0) (M 0 j) (Nat.le_of_not_lt hi12) (Nat.le_of_not_lt hj12)
    let d : Fin 4 := ⟨(M i 0).val ^^^ (M 0 j).val, hd_lt⟩
    have hab : M i (f4Ten d) = M (f4Ten 0) j := by
      refine Fin.ext ?_
      rw [hall_r i d, hall_c j 0]
      change (M i 0).val ^^^ ((M i 0).val ^^^ (M 0 j).val) = 0 ^^^ (M 0 j).val
      rw [← Nat.xor_assoc, Nat.xor_self]
    simpa [d] using (coset_align hI hq hab).1

private lemma branch2_lock_C1 {M : Matrix (Fin 10) (Fin 10) (Fin 16)} (hI : M.IsIntercalate)
    (hqM : ∀ s t : Fin 10, s.val < 4 → t.val < 4 → (M s t).val = s.val ^^^ t.val)
    {k₂ i₃ i : Fin 10} {d₀ d' : Fin 4}
    (hk₂rM : ∀ t : Fin 4, (M k₂ (f4Ten t)).val = 8 ^^^ t.val)
    (hk₂cM : ∀ t : Fin 4, (M (f4Ten t) k₂).val = 8 ^^^ t.val)
    (hi₃_ge : 4 ≤ i₃.val) (hi₃_12M : ∀ s : Fin 4, 12 ≤ (M i₃ (f4Ten s)).val)
    (hi₃_rM : ∀ s : Fin 4, (M i₃ (f4Ten s)).val = (12 ^^^ d₀.val) ^^^ s.val)
    (hall_cM : ∀ j : Fin 10, (M 0 j).val < 12 ∧
      ∀ s : Fin 4, (M (f4Ten s) j).val = s.val ^^^ (M 0 j).val)
    (hi4 : 4 ≤ i.val) (hi12 : ∀ s : Fin 4, 12 ≤ (M i (f4Ten s)).val)
    (hMik₂ : (M i k₂).val = 4 ^^^ d'.val) (hMi₃k₂ : (M i₃ k₂).val = 4 ^^^ d₀.val)
    {j : Fin 10} (hj4 : 4 ≤ j.val) (hj8 : (M 0 j).val < 8)
    {a : Fin 4} (ha : a.val = (M 0 j).val ^^^ 4) :
    (M i (f4Ten ⟨d'.val ^^^ a.val, Nat.xor_lt_two_pow (n := 2) d'.isLt a.isLt⟩)).val =
      12 ^^^ a.val := by
  have ha_val : (M 0 j).val = 4 ^^^ a.val := by
    rw [ha, Nat.xor_comm 4, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have hB3_r : ∀ r : Fin 10, (∀ t : Fin 4, 12 ≤ (M r (f4Ten t)).val) →
      rSet4 M r = Finset.univ.filter (fun c : Fin 16 ↦ 12 ≤ c.val) := fun r hr ↦ by
    refine Finset.eq_of_subset_of_card_le (fun c hc ↦ ?_) (by rw [rSet4_card hI r]; decide)
    rcases Finset.mem_image.mp hc with ⟨t, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr t⟩
  have hrow_B3_C1 : ∀ r : Fin 10, 4 ≤ r.val → (∀ t : Fin 4, 12 ≤ (M r (f4Ten t)).val) →
      ∀ dr : Fin 4, (M r k₂).val = 4 ^^^ dr.val →
      (M r j).val = 8 ^^^ (dr.val ^^^ a.val) := by
    intro r hr4 hr12 dr hdr
    have hge4 : 4 ≤ (M r j).val := by
      by_contra hlt4
      have hreq := (val_lt_four_iff_rSet_eq_cSet hI hqM r j).mp (Nat.lt_of_not_le hlt4)
      have hm : M r (f4Ten 0) ∈ cSet4 M j :=
        hreq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ 0)
      rcases Finset.mem_image.mp hm with ⟨t, _, ht⟩
      have hv := (congrArg Fin.val ht).symm.trans ((hall_cM j).2 t)
      have hlt12 : t.val ^^^ (M 0 j).val < 12 := by
        have hx : ∀ t : Fin 4, ∀ c : Fin 8, t.val ^^^ c.val < 12 := by decide
        exact hx t ⟨(M 0 j).val, hj8⟩
      have := hr12 0; omega
    have hge8 : 8 ≤ (M r j).val := by
      by_contra hlt8
      have hlt8' : (M r j).val < 8 := Nat.lt_of_not_le hlt8
      have ht_lt : (M r j).val ^^^ (M 0 j).val < 4 := by
        have hge_j : 4 ≤ (M 0 j).val := cSet4_ge_four hI hqM hj4 0
        have hx : ∀ c d : Fin 8, 4 ≤ c.val → 4 ≤ d.val → c.val ^^^ d.val < 4 := by decide
        exact hx ⟨(M r j).val, hlt8'⟩ ⟨(M 0 j).val, hj8⟩ hge4 hge_j
      have heq : M r j = M (f4Ten ⟨_, ht_lt⟩) j := by
        refine Fin.ext ?_
        rw [(hall_cM j).2 ⟨_, ht_lt⟩]
        change (M r j).val = ((M r j).val ^^^ (M 0 j).val) ^^^ (M 0 j).val
        rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      have hv : r.val = (M r j).val ^^^ (M 0 j).val := by
        simpa [f4Ten] using congrArg Fin.val (hI.inj_col j heq)
      omega
    have hlt12 : (M r j).val < 12 := by
      by_contra hge12
      have hm : M r j ∈ rSet4 M r := by
        rw [hB3_r r hr12]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_not_lt hge12⟩
      rcases Finset.mem_image.mp hm with ⟨t, _, ht⟩
      have hv : j.val = t.val := by
        simpa [f4Ten] using congrArg Fin.val (hI.inj_row r ht.symm)
      have := t.isLt; omega
    have ht_lt : (M r j).val ^^^ 8 < 4 := by
      have hx : ∀ c : Fin 12, 8 ≤ c.val → c.val ^^^ 8 < 4 := by decide
      exact hx ⟨(M r j).val, hlt12⟩ hge8
    let t : Fin 4 := ⟨(M r j).val ^^^ 8, ht_lt⟩
    have heq : M r j = M (f4Ten t) k₂ := by
      refine Fin.ext ?_
      rw [hk₂cM t]; dsimp [t]
      rw [Nat.xor_comm 8, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    have hint := congrArg Fin.val (hI.intercalate heq)
    rw [hdr, (hall_cM j).2 t, ha_val] at hint
    dsimp [t] at hint
    have hx : ∀ z : Fin 12, ∀ d c : Fin 4, 8 ≤ z.val →
        4 ^^^ d.val = (z.val ^^^ 8) ^^^ (4 ^^^ c.val) → z.val = 8 ^^^ (d.val ^^^ c.val) :=
      by decide
    exact hx ⟨(M r j).val, hlt12⟩ dr a hge8 hint
  have hMij := hrow_B3_C1 i hi4 hi12 d' hMik₂
  have hMi₃j := hrow_B3_C1 i₃ hi₃_ge hi₃_12M d₀ hMi₃k₂
  have hk₂0 : (M k₂ 0).val = 8 := hk₂rM 0
  have hk₂j_12 : 12 ≤ (M k₂ j).val :=
    (two_coset_cell_dichotomy_fin16 hI hqM (by rw [hk₂0]; decide)
      (fun s ↦ by rw [hk₂0]; exact hk₂rM s) (hall_cM j).1 (hall_cM j).2).2
      (by
        rw [hk₂0, ha_val]
        have hx : ∀ c : Fin 4, 12 ≤ 8 ^^^ (4 ^^^ c.val) := by decide
        exact hx a)
  have hm_i₃ : M k₂ j ∈ rSet4 M i₃ := by
    rw [hB3_r i₃ hi₃_12M]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₂j_12⟩
  rcases Finset.mem_image.mp hm_i₃ with ⟨s₀, _, hs₀⟩
  have hs₀_eq : (M k₂ j).val = 12 ^^^ a.val := by
    have hint := congrArg Fin.val (hI.intercalate hs₀)
    rw [hMi₃j, hk₂rM s₀] at hint
    have hv := xor_inj_left' hint
    rw [← hs₀, hi₃_rM s₀, ← hv, Nat.xor_assoc 12, ← Nat.xor_assoc d₀.val,
      Nat.xor_self, Nat.zero_xor]
  have hm_i : M k₂ j ∈ rSet4 M i := by
    rw [hB3_r i hi12]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₂j_12⟩
  rcases Finset.mem_image.mp hm_i with ⟨s₁, _, hs₁⟩
  have hint := congrArg Fin.val (hI.intercalate hs₁)
  rw [hMij, hk₂rM s₁] at hint
  have hv : s₁ = ⟨d'.val ^^^ a.val, Nat.xor_lt_two_pow (n := 2) d'.isLt a.isLt⟩ :=
    Fin.ext (xor_inj_left' hint).symm
  rw [← hv, hs₁, hs₀_eq]

private lemma branch2_lock_C2 {M : Matrix (Fin 10) (Fin 10) (Fin 16)} (hI : M.IsIntercalate)
    (hqM : ∀ s t : Fin 10, s.val < 4 → t.val < 4 → (M s t).val = s.val ^^^ t.val)
    {i₃ i : Fin 10} {d₀ d' : Fin 4}
    (h4rM : ∀ t : Fin 4, (M 4 (f4Ten t)).val = 4 ^^^ t.val)
    (h4cM : ∀ t : Fin 4, (M (f4Ten t) 4).val = 4 ^^^ t.val)
    (hi₃_ge : 4 ≤ i₃.val) (hi₃_12M : ∀ s : Fin 4, 12 ≤ (M i₃ (f4Ten s)).val)
    (hi₃_rM : ∀ s : Fin 4, (M i₃ (f4Ten s)).val = (12 ^^^ d₀.val) ^^^ s.val)
    (hall_cM : ∀ j : Fin 10, (M 0 j).val < 12 ∧
      ∀ s : Fin 4, (M (f4Ten s) j).val = s.val ^^^ (M 0 j).val)
    (hi4 : 4 ≤ i.val) (hi12 : ∀ s : Fin 4, 12 ≤ (M i (f4Ten s)).val)
    (hMi4 : (M i 4).val = 8 ^^^ d'.val) (hMi₃4 : (M i₃ 4).val = 8 ^^^ d₀.val)
    {j : Fin 10} (_hj4 : 4 ≤ j.val) (hj8 : 8 ≤ (M 0 j).val)
    {b : Fin 4} (hb : b.val = (M 0 j).val ^^^ 8) :
    (M i (f4Ten ⟨d'.val ^^^ b.val, Nat.xor_lt_two_pow (n := 2) d'.isLt b.isLt⟩)).val =
      12 ^^^ b.val := by
  have hb_val : (M 0 j).val = 8 ^^^ b.val := by
    rw [hb, Nat.xor_comm 8, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have hj12 := (hall_cM j).1
  have hB3_r : ∀ r : Fin 10, (∀ t : Fin 4, 12 ≤ (M r (f4Ten t)).val) →
      rSet4 M r = Finset.univ.filter (fun c : Fin 16 ↦ 12 ≤ c.val) := fun r hr ↦ by
    refine Finset.eq_of_subset_of_card_le (fun c hc ↦ ?_) (by rw [rSet4_card hI r]; decide)
    rcases Finset.mem_image.mp hc with ⟨t, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr t⟩
  have hrow_B3_C2 : ∀ r : Fin 10, 4 ≤ r.val → (∀ t : Fin 4, 12 ≤ (M r (f4Ten t)).val) →
      ∀ dr : Fin 4, (M r 4).val = 8 ^^^ dr.val →
      (M r j).val = 4 ^^^ (dr.val ^^^ b.val) := by
    intro r hr4 hr12 dr hdr
    have hge4 : 4 ≤ (M r j).val := by
      by_contra hlt4
      have hreq := (val_lt_four_iff_rSet_eq_cSet hI hqM r j).mp (Nat.lt_of_not_le hlt4)
      have hm : M r (f4Ten 0) ∈ cSet4 M j :=
        hreq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ 0)
      rcases Finset.mem_image.mp hm with ⟨t, _, ht⟩
      have hv := (congrArg Fin.val ht).symm.trans ((hall_cM j).2 t)
      have hlt12 : t.val ^^^ (M 0 j).val < 12 := by
        have hx : ∀ t : Fin 4, ∀ c : Fin 12, t.val ^^^ c.val < 12 := by decide
        exact hx t ⟨(M 0 j).val, hj12⟩
      have := hr12 0; omega
    have hlt12 : (M r j).val < 12 := by
      by_contra hge12
      have hm : M r j ∈ rSet4 M r := by
        rw [hB3_r r hr12]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_not_lt hge12⟩
      rcases Finset.mem_image.mp hm with ⟨t, _, ht⟩
      have hv : j.val = t.val := by
        simpa [f4Ten] using congrArg Fin.val (hI.inj_row r ht.symm)
      have := t.isLt; omega
    have hlt8 : (M r j).val < 8 := by
      by_contra hge8
      have hge8' : 8 ≤ (M r j).val := Nat.le_of_not_lt hge8
      have ht_lt : (M r j).val ^^^ (M 0 j).val < 4 := by
        have hx : ∀ c d : Fin 12, 8 ≤ c.val → 8 ≤ d.val → c.val ^^^ d.val < 4 := by decide
        exact hx ⟨(M r j).val, hlt12⟩ ⟨(M 0 j).val, hj12⟩ hge8' hj8
      have heq : M r j = M (f4Ten ⟨_, ht_lt⟩) j := by
        refine Fin.ext ?_
        rw [(hall_cM j).2 ⟨_, ht_lt⟩]
        change (M r j).val = ((M r j).val ^^^ (M 0 j).val) ^^^ (M 0 j).val
        rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      have hv : r.val = (M r j).val ^^^ (M 0 j).val := by
        simpa [f4Ten] using congrArg Fin.val (hI.inj_col j heq)
      omega
    have ht_lt : (M r j).val ^^^ 4 < 4 := by
      have hx : ∀ c : Fin 8, 4 ≤ c.val → c.val ^^^ 4 < 4 := by decide
      exact hx ⟨(M r j).val, hlt8⟩ hge4
    let t : Fin 4 := ⟨(M r j).val ^^^ 4, ht_lt⟩
    have heq : M r j = M (f4Ten t) 4 := by
      refine Fin.ext ?_
      rw [h4cM t]; dsimp [t]
      rw [Nat.xor_comm 4, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    have hint := congrArg Fin.val (hI.intercalate heq)
    rw [hdr, (hall_cM j).2 t, hb_val] at hint
    dsimp [t] at hint
    have hx : ∀ z : Fin 8, ∀ d c : Fin 4, 4 ≤ z.val →
        8 ^^^ d.val = (z.val ^^^ 4) ^^^ (8 ^^^ c.val) → z.val = 4 ^^^ (d.val ^^^ c.val) :=
      by decide
    exact hx ⟨(M r j).val, hlt8⟩ dr b hge4 hint
  have hMij := hrow_B3_C2 i hi4 hi12 d' hMi4
  have hMi₃j := hrow_B3_C2 i₃ hi₃_ge hi₃_12M d₀ hMi₃4
  have h40 : (M 4 0).val = 4 := h4rM 0
  have h4j_12 : 12 ≤ (M 4 j).val :=
    (two_coset_cell_dichotomy_fin16 hI hqM (by rw [h40]; decide)
      (fun s ↦ by rw [h40]; exact h4rM s) hj12 (hall_cM j).2).2
      (by
        rw [h40, hb_val]
        have hx : ∀ c : Fin 4, 12 ≤ 4 ^^^ (8 ^^^ c.val) := by decide
        exact hx b)
  have hm_i₃ : M 4 j ∈ rSet4 M i₃ := by
    rw [hB3_r i₃ hi₃_12M]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4j_12⟩
  rcases Finset.mem_image.mp hm_i₃ with ⟨s₀, _, hs₀⟩
  have hs₀_eq : (M 4 j).val = 12 ^^^ b.val := by
    have hint := congrArg Fin.val (hI.intercalate hs₀)
    rw [hMi₃j, h4rM s₀] at hint
    have hv := xor_inj_left' hint
    rw [← hs₀, hi₃_rM s₀, ← hv, Nat.xor_assoc 12, ← Nat.xor_assoc d₀.val,
      Nat.xor_self, Nat.zero_xor]
  have hm_i : M 4 j ∈ rSet4 M i := by
    rw [hB3_r i hi12]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4j_12⟩
  rcases Finset.mem_image.mp hm_i with ⟨s₁, _, hs₁⟩
  have hint := congrArg Fin.val (hI.intercalate hs₁)
  rw [hMij, h4rM s₁] at hint
  have hv : s₁ = ⟨d'.val ^^^ b.val, Nat.xor_lt_two_pow (n := 2) d'.isLt b.isLt⟩ :=
    Fin.ext (xor_inj_left' hint).symm
  rw [← hv, hs₁, hs₀_eq]

private lemma branch2_align_B3_row_no_col {M : Matrix (Fin 10) (Fin 10) (Fin 16)}
    (hI : M.IsIntercalate)
    (hqM : ∀ s t : Fin 10, s.val < 4 → t.val < 4 → (M s t).val = s.val ^^^ t.val)
    {k₂ i₃ i : Fin 10} {d₀ : Fin 4}
    (h4rM : ∀ t : Fin 4, (M 4 (f4Ten t)).val = 4 ^^^ t.val)
    (h4cM : ∀ t : Fin 4, (M (f4Ten t) 4).val = 4 ^^^ t.val)
    (hk₂rM : ∀ t : Fin 4, (M k₂ (f4Ten t)).val = 8 ^^^ t.val)
    (hk₂cM : ∀ t : Fin 4, (M (f4Ten t) k₂).val = 8 ^^^ t.val)
    (hM4k₂ : (M 4 k₂).val = 12) (hMk₂4 : (M k₂ 4).val = 12)
    (hi₃_ge : 4 ≤ i₃.val) (hi₃_12M : ∀ s : Fin 4, 12 ≤ (M i₃ (f4Ten s)).val)
    (hi₃_rM : ∀ s : Fin 4, (M i₃ (f4Ten s)).val = (12 ^^^ d₀.val) ^^^ s.val)
    (hall_cM : ∀ j : Fin 10, (M 0 j).val < 12 ∧
      ∀ s : Fin 4, (M (f4Ten s) j).val = s.val ^^^ (M 0 j).val)
    (hi4 : 4 ≤ i.val) (hi12 : ∀ s : Fin 4, 12 ≤ (M i (f4Ten s)).val) (s : Fin 4) :
    (M i (f4Ten s)).val = (M i 0).val ^^^ s.val := by
  have hB3_i : rSet4 M i = Finset.univ.filter (fun c : Fin 16 ↦ 12 ≤ c.val) := by
    refine Finset.eq_of_subset_of_card_le (fun c hc ↦ ?_) (by rw [rSet4_card hI i]; decide)
    rcases Finset.mem_image.mp hc with ⟨t, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi12 t⟩
  have hm12 : M 4 k₂ ∈ rSet4 M i := by
    rw [hB3_i]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  rcases Finset.mem_image.mp hm12 with ⟨d', _, hd'⟩
  have hMik₂ : (M i k₂).val = 4 ^^^ d'.val :=
    (congrArg Fin.val (hI.intercalate hd')).trans (h4rM d')
  have hMi4 : (M i 4).val = 8 ^^^ d'.val := by
    have hd'' : M i (f4Ten d') = M k₂ 4 :=
      Fin.ext ((congrArg Fin.val hd').trans (hM4k₂.trans hMk₂4.symm))
    exact (congrArg Fin.val (hI.intercalate hd'')).trans (hk₂rM d')
  have hMi₃k₂ : (M i₃ k₂).val = 4 ^^^ d₀.val := by
    have heq : M i₃ (f4Ten d₀) = M 4 k₂ :=
      Fin.ext ((hi₃_rM d₀).trans (by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, hM4k₂]))
    exact (congrArg Fin.val (hI.intercalate heq)).trans (h4rM d₀)
  have hMi₃4 : (M i₃ 4).val = 8 ^^^ d₀.val := by
    have heq : M i₃ (f4Ten d₀) = M k₂ 4 :=
      Fin.ext ((hi₃_rM d₀).trans (by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, hMk₂4]))
    exact (congrArg Fin.val (hI.intercalate heq)).trans (hk₂rM d₀)
  let C1 : Finset (Fin 10) := Finset.univ.filter fun j : Fin 10 ↦ 4 ≤ j.val ∧ (M 0 j).val < 8
  let C2 : Finset (Fin 10) := Finset.univ.filter fun j : Fin 10 ↦ 4 ≤ j.val ∧ 8 ≤ (M 0 j).val
  have hpart : C1.card + C2.card = 6 := by
    have hu_eq : C1 ∪ C2 = Finset.univ.filter (fun j : Fin 10 ↦ 4 ≤ j.val) := by
      ext j; simp only [C1, C2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]; omega
    have hd_eq : Disjoint C1 C2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hc := (Finset.card_union_of_disjoint hd_eq).symm
    rw [hu_eq] at hc
    have h6 : (Finset.univ.filter fun j : Fin 10 ↦ 4 ≤ j.val).card = 6 := by decide
    omega
  let φ : Fin 4 → Fin 4 := fun t ↦ ⟨(M i (f4Ten t)).val ^^^ 12, by
    have hx : ∀ c : Fin 16, 12 ≤ c.val → c.val ^^^ 12 < 4 := by decide
    exact hx (M i (f4Ten t)) (hi12 t)⟩
  have hφ_inj : Function.Injective φ := fun t₁ t₂ h ↦ by
    have hv : (M i (f4Ten t₁)).val ^^^ 12 = (M i (f4Ten t₂)).val ^^^ 12 := congrArg Fin.val h
    have hm := hI.inj_row i (Fin.ext (xor_inj_right' hv))
    exact Fin.ext (by simpa [f4Ten] using congrArg Fin.val hm)
  let ψ : Fin 4 → Fin 4 := fun t ↦
    ⟨d'.val ^^^ t.val, Nat.xor_lt_two_pow (n := 2) d'.isLt t.isLt⟩
  have hψ_inj : Function.Injective ψ := fun t₁ t₂ h ↦
    Fin.ext (xor_inj_left' (congrArg Fin.val h))
  have hag : 3 ≤ (Finset.univ.filter fun t : Fin 4 ↦ φ t = ψ t).card := by
    by_cases hc1 : 3 ≤ C1.card
    · let f1 : Fin 10 → Fin 4 := fun j ↦
        if h : 4 ≤ j.val ∧ (M 0 j).val < 8 then
          ⟨d'.val ^^^ ((M 0 j).val ^^^ 4), by
            have hge : 4 ≤ (M 0 j).val := cSet4_ge_four hI hqM h.1 0
            have hx : ∀ d : Fin 4, ∀ c : Fin 8, 4 ≤ c.val → d.val ^^^ (c.val ^^^ 4) < 4 :=
              by decide
            exact hx d' ⟨(M 0 j).val, h.2⟩ hge⟩
        else 0
      have hf1_inj : Set.InjOn f1 C1 := fun j₁ hj₁ j₂ hj₂ heq ↦ by
        rcases (Finset.mem_filter.mp hj₁).2 with ⟨h1a, h1b⟩
        rcases (Finset.mem_filter.mp hj₂).2 with ⟨h2a, h2b⟩
        simp only [f1, h1a, h1b, h2a, h2b, and_self, ↓reduceDIte] at heq
        have hv := xor_inj_right' (xor_inj_left' (congrArg Fin.val heq))
        exact hI.inj_row 0 (Fin.ext hv)
      have hsub : C1.image f1 ⊆ Finset.univ.filter (fun t : Fin 4 ↦ φ t = ψ t) := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
        rcases (Finset.mem_filter.mp hj).2 with ⟨hj4, hj8⟩
        simp only [f1, hj4, hj8, and_self, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ,
          true_and]
        have ha_lt : (M 0 j).val ^^^ 4 < 4 := by
          have hge : 4 ≤ (M 0 j).val := cSet4_ge_four hI hqM hj4 0
          have hx : ∀ c : Fin 8, 4 ≤ c.val → c.val ^^^ 4 < 4 := by decide
          exact hx ⟨(M 0 j).val, hj8⟩ hge
        have hl := branch2_lock_C1 hI hqM hk₂rM hk₂cM hi₃_ge hi₃_12M hi₃_rM hall_cM
          hi4 hi12 hMik₂ hMi₃k₂ hj4 hj8 (a := ⟨(M 0 j).val ^^^ 4, ha_lt⟩) rfl
        ext; dsimp [φ, ψ]; rw [hl]
        set a0 : ℕ := (M 0 j).val ^^^ 4
        rw [Nat.xor_comm 12 a0, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero,
          ← Nat.xor_assoc d'.val, Nat.xor_self, Nat.zero_xor]
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hf1_inj] at hcard; omega
    · have hc2 : 3 ≤ C2.card := by omega
      let f2 : Fin 10 → Fin 4 := fun j ↦
        if h : 4 ≤ j.val ∧ 8 ≤ (M 0 j).val then
          ⟨d'.val ^^^ ((M 0 j).val ^^^ 8), by
            have hj12 := (hall_cM j).1
            have hx : ∀ d : Fin 4, ∀ c : Fin 12, 8 ≤ c.val → d.val ^^^ (c.val ^^^ 8) < 4 :=
              by decide
            exact hx d' ⟨(M 0 j).val, hj12⟩ h.2⟩
        else 0
      have hf2_inj : Set.InjOn f2 C2 := fun j₁ hj₁ j₂ hj₂ heq ↦ by
        rcases (Finset.mem_filter.mp hj₁).2 with ⟨h1a, h1b⟩
        rcases (Finset.mem_filter.mp hj₂).2 with ⟨h2a, h2b⟩
        simp only [f2, h1a, h1b, h2a, h2b, and_self, ↓reduceDIte] at heq
        have hv := xor_inj_right' (xor_inj_left' (congrArg Fin.val heq))
        exact hI.inj_row 0 (Fin.ext hv)
      have hsub : C2.image f2 ⊆ Finset.univ.filter (fun t : Fin 4 ↦ φ t = ψ t) := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
        rcases (Finset.mem_filter.mp hj).2 with ⟨hj4, hj8⟩
        simp only [f2, hj4, hj8, and_self, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ,
          true_and]
        have hb_lt : (M 0 j).val ^^^ 8 < 4 := by
          have hx : ∀ c : Fin 12, 8 ≤ c.val → c.val ^^^ 8 < 4 := by decide
          exact hx ⟨(M 0 j).val, (hall_cM j).1⟩ hj8
        have hl := branch2_lock_C2 hI hqM h4rM h4cM hi₃_ge hi₃_12M hi₃_rM hall_cM
          hi4 hi12 hMi4 hMi₃4 hj4 hj8 (b := ⟨(M 0 j).val ^^^ 8, hb_lt⟩) rfl
        ext; dsimp [φ, ψ]; rw [hl]
        set b0 : ℕ := (M 0 j).val ^^^ 8
        rw [Nat.xor_comm 12 b0, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero,
          ← Nat.xor_assoc d'.val, Nat.xor_self, Nat.zero_xor]
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hf2_inj] at hcard; omega
  have hφ_eq : ∀ t : Fin 4, φ t = ψ t := by
    by_contra hnot; push Not at hnot; obtain ⟨t₀, ht₀⟩ := hnot
    have hsub : Finset.univ.filter (fun t : Fin 4 ↦ φ t = ψ t) ⊆ Finset.univ.erase t₀ :=
      fun t ht ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ ht₀ (h ▸ (Finset.mem_filter.mp ht).2), Finset.mem_univ _⟩
    have heq_sub : Finset.univ.filter (fun t : Fin 4 ↦ φ t = ψ t) = Finset.univ.erase t₀ :=
      Finset.eq_of_subset_of_card_le hsub (by
        have hc : ((Finset.univ : Finset (Fin 4)).erase t₀).card = 3 := by
          fin_cases t₀ <;> decide
        omega)
    obtain ⟨t₁, ht₁⟩ := (Finite.injective_iff_bijective.mp hφ_inj).2 (ψ t₀)
    have ht₁_ne : t₁ ≠ t₀ := fun h ↦ ht₀ (h ▸ ht₁)
    have ht₁_mem : t₁ ∈ Finset.univ.filter (fun t : Fin 4 ↦ φ t = ψ t) :=
      heq_sub ▸ Finset.mem_erase.mpr ⟨ht₁_ne, Finset.mem_univ _⟩
    exact ht₁_ne (hψ_inj (((Finset.mem_filter.mp ht₁_mem).2).symm.trans ht₁))
  have hval_t : ∀ t : Fin 4, (M i (f4Ten t)).val = (12 ^^^ d'.val) ^^^ t.val := fun t ↦ by
    have hv : (M i (f4Ten t)).val ^^^ 12 = d'.val ^^^ t.val := congrArg Fin.val (hφ_eq t)
    have hx : ∀ c : Fin 16, 12 ≤ c.val → (c.val ^^^ 12) ^^^ 12 = c.val := by decide
    calc (M i (f4Ten t)).val = ((M i (f4Ten t)).val ^^^ 12) ^^^ 12 := (hx _ (hi12 t)).symm
      _ = (12 ^^^ d'.val) ^^^ t.val := by rw [hv, Nat.xor_comm _ 12, Nat.xor_assoc]
  have h0_eq : (M i 0).val = 12 ^^^ d'.val := by
    have h00 := hval_t 0
    change (M i 0).val = (12 ^^^ d'.val) ^^^ 0 at h00
    rwa [Nat.xor_zero] at h00
  rw [h0_eq, hval_t s]

/-- When an intercalate `10 × 10` matrix `A` over `Fin 16` has the `4 × 4` XOR corner on `{0..3}²`,
normalized cosets `{4 ^^^ t}` and `{8 ^^^ t}` on row/column `4` and `k₂` with `A 4 k₂ = A k₂ 4`,
and at least one row `i₃ ≥ 4` taking values in `{12..15}` on columns `{0..3}`, `A` is dyadic up to
a permutation of `Fin 16`. -/
theorem dyadic_of_three_coset_row_fin16 {A : Matrix (Fin 10) (Fin 10) (Fin 16)}
    (hA : A.IsIntercalate)
    (hq : ∀ s t : Fin 10, s.val < 4 → t.val < 4 → (A s t).val = s.val ^^^ t.val)
    {k₂ i₃ : Fin 10} (h4k₂_eq : A 4 k₂ = A k₂ 4)
    (h4r : ∀ t : Fin 4, (A 4 ⟨t.val, by have := t.isLt; omega⟩).val = 4 ^^^ t.val)
    (h4c : ∀ t : Fin 4, (A ⟨t.val, by have := t.isLt; omega⟩ 4).val = 4 ^^^ t.val)
    (hk₂r : ∀ t : Fin 4, (A k₂ ⟨t.val, by have := t.isLt; omega⟩).val = 8 ^^^ t.val)
    (hk₂c : ∀ t : Fin 4, (A ⟨t.val, by have := t.isLt; omega⟩ k₂).val = 8 ^^^ t.val)
    (hi₃_ge : 4 ≤ i₃.val)
    (hi₃_12 : ∀ s : Fin 4, 12 ≤ (A i₃ ⟨s.val, by have := s.isLt; omega⟩).val) :
    ∃ (u v : Fin 10 → Fin 16) (σ : Equiv.Perm (Fin 16)),
      Function.Injective u ∧ Function.Injective v ∧
        ∀ i j, σ (A i j) = dyadicIntercalateMatrix (n := 4) u v i j := by
  have h40_A : (A 4 0).val = 4 := h4r 0
  have h0k₂_A : (A 0 k₂).val = 8 := hk₂c 0
  have hA4k₂_12 : 12 ≤ (A 4 k₂).val :=
    (two_coset_cell_dichotomy_fin16 hA hq (by rw [h40_A]; decide)
      (fun s ↦ by rw [h40_A]; exact h4r s)
      (by rw [h0k₂_A]; decide)
      (fun s ↦ by rw [h0k₂_A, Nat.xor_comm]; exact hk₂c s)).2
      (by rw [h40_A, h0k₂_A]; decide)
  have hB3_eq : rSet4 A i₃ = Finset.univ.filter (fun c : Fin 16 ↦ 12 ≤ c.val) := by
    refine Finset.eq_of_subset_of_card_le (fun c hc ↦ ?_) (by rw [rSet4_card hA i₃]; decide)
    rcases Finset.mem_image.mp hc with ⟨s, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₃_12 s⟩
  have hmem_4k₂ : A 4 k₂ ∈ rSet4 A i₃ := by
    rw [hB3_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA4k₂_12⟩
  rcases Finset.mem_image.mp hmem_4k₂ with ⟨d₀, _, hd₀⟩
  let g12 : Fin 4 → Fin 16 := fun t ↦
    A i₃ (f4Ten ⟨t.val ^^^ d₀.val, Nat.xor_lt_two_pow (n := 2) t.isLt d₀.isLt⟩)
  have hg12_inj : Function.Injective g12 := fun t₁ t₂ h ↦ by
    have hf := hA.inj_row i₃ h
    have hv : t₁.val ^^^ d₀.val = t₂.val ^^^ d₀.val := by simpa [f4Ten] using congrArg Fin.val hf
    exact Fin.ext (xor_inj_right' hv)
  obtain ⟨σ₃, hσ₃_lt, hσ₃_eq⟩ :=
    perm_fin16_block 12 4 (by decide) g12 hg12_inj (fun t ↦ hi₃_12 _)
  let M : Matrix (Fin 10) (Fin 10) (Fin 16) := A.map σ₃
  have hI : M.IsIntercalate := hA.map σ₃.injective
  have hσ₃_ge12 : ∀ c : Fin 16, 12 ≤ c.val → 12 ≤ (σ₃ c).val := fun c hc ↦ by
    by_contra hlt; have heq := σ₃.injective (hσ₃_lt (σ₃ c) (Nat.lt_of_not_le hlt)); omega
  have hqM : ∀ s t : Fin 10, s.val < 4 → t.val < 4 → (M s t).val = s.val ^^^ t.val :=
    fun s t hs ht ↦ by
      change (σ₃ (A s t)).val = _
      have hlt : (A s t).val < 12 := by
        rw [hq s t hs ht]; have := Nat.xor_lt_two_pow (n := 2) hs ht; omega
      rw [hσ₃_lt _ hlt]; exact hq s t hs ht
  have h4rM : ∀ t : Fin 4, (M 4 (f4Ten t)).val = 4 ^^^ t.val := fun t ↦ by
    change (σ₃ (A 4 (f4Ten t))).val = _
    have hlt : (A 4 (f4Ten t)).val < 12 := by rw [h4r t]; fin_cases t <;> decide
    rw [hσ₃_lt _ hlt, h4r t]
  have h4cM : ∀ t : Fin 4, (M (f4Ten t) 4).val = 4 ^^^ t.val := fun t ↦ by
    change (σ₃ (A (f4Ten t) 4)).val = _
    have hlt : (A (f4Ten t) 4).val < 12 := by rw [h4c t]; fin_cases t <;> decide
    rw [hσ₃_lt _ hlt, h4c t]
  have hk₂rM : ∀ t : Fin 4, (M k₂ (f4Ten t)).val = 8 ^^^ t.val := fun t ↦ by
    change (σ₃ (A k₂ (f4Ten t))).val = _
    have hlt : (A k₂ (f4Ten t)).val < 12 := by rw [hk₂r t]; fin_cases t <;> decide
    rw [hσ₃_lt _ hlt, hk₂r t]
  have hk₂cM : ∀ t : Fin 4, (M (f4Ten t) k₂).val = 8 ^^^ t.val := fun t ↦ by
    change (σ₃ (A (f4Ten t) k₂)).val = _
    have hlt : (A (f4Ten t) k₂).val < 12 := by rw [hk₂c t]; fin_cases t <;> decide
    rw [hσ₃_lt _ hlt, hk₂c t]
  have h12_xor : ∀ t : Fin 4, 12 + t.val = 12 ^^^ t.val := by decide
  have hi₃_rM : ∀ s : Fin 4, (M i₃ (f4Ten s)).val = (12 ^^^ d₀.val) ^^^ s.val := fun s ↦ by
    let t : Fin 4 := ⟨s.val ^^^ d₀.val, Nat.xor_lt_two_pow (n := 2) s.isLt d₀.isLt⟩
    have hgt : g12 t = A i₃ (f4Ten s) := by
      dsimp [g12, t]; congr 2; ext
      change (s.val ^^^ d₀.val) ^^^ d₀.val = s.val
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    change (σ₃ (A i₃ (f4Ten s))).val = _
    rw [← hgt, hσ₃_eq t]
    change 12 + (s.val ^^^ d₀.val) = (12 ^^^ d₀.val) ^^^ s.val
    rw [h12_xor t]; dsimp [t]
    rw [Nat.xor_comm s.val d₀.val, Nat.xor_assoc]
  have hi₃0M : (M i₃ 0).val = 12 ^^^ d₀.val := by
    have h := hi₃_rM 0
    change (M i₃ 0).val = (12 ^^^ d₀.val) ^^^ 0 at h
    rwa [Nat.xor_zero] at h
  have hM4k₂ : (M 4 k₂).val = 12 := by
    change (σ₃ (A 4 k₂)).val = 12
    rw [← hd₀]
    have hg0 : g12 0 = A i₃ (f4Ten d₀) := by dsimp [g12]; congr 2; ext; simp
    rw [← hg0, hσ₃_eq 0]; rfl
  have hMk₂4 : (M k₂ 4).val = 12 := by
    change (σ₃ (A k₂ 4)).val = 12; rw [← h4k₂_eq]; exact hM4k₂
  have hqMT : ∀ s t : Fin 10, s.val < 4 → t.val < 4 → (Mᵀ s t).val = s.val ^^^ t.val :=
    fun s t hs ht ↦ (hqM t s ht hs).trans (Nat.xor_comm _ _)
  have hcol_M := fun j ↦ two_coset_row_dichotomy_fin16 hI.transpose hqMT h4rM hk₂rM j
  have hrow_M := fun i ↦ two_coset_row_dichotomy_fin16 hI hqM h4cM hk₂cM i
  have hall_rc : (∀ i : Fin 10, ∀ s : Fin 4, (M i (f4Ten s)).val = (M i 0).val ^^^ s.val) ∧
      (∀ j : Fin 10, ∀ s : Fin 4, (M (f4Ten s) j).val = s.val ^^^ (M 0 j).val) := by
    by_cases hex_j₃ : ∃ j₃ : Fin 10, 4 ≤ j₃.val ∧ ∀ s : Fin 4, 12 ≤ (M (f4Ten s) j₃).val
    · obtain ⟨j₃, _, hj₃_12⟩ := hex_j₃
      have hB3_r : ∀ i : Fin 10, (∀ s : Fin 4, 12 ≤ (M i (f4Ten s)).val) →
          rSet4 M i = Finset.univ.filter (fun c : Fin 16 ↦ 12 ≤ c.val) := fun i hi ↦ by
        refine Finset.eq_of_subset_of_card_le (fun c hc ↦ ?_) (by rw [rSet4_card hI i]; decide)
        rcases Finset.mem_image.mp hc with ⟨s, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi s⟩
      have hB3_c : ∀ j : Fin 10, (∀ s : Fin 4, 12 ≤ (M (f4Ten s) j).val) →
          cSet4 M j = Finset.univ.filter (fun c : Fin 16 ↦ 12 ≤ c.val) := fun j hj ↦ by
        refine Finset.eq_of_subset_of_card_le (fun c hc ↦ ?_) (by rw [cSet4_card hI j]; decide)
        rcases Finset.mem_image.mp hc with ⟨s, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj s⟩
      have hj₃_form : ∀ s : Fin 4, (M (f4Ten s) j₃).val = s.val ^^^ (M 0 j₃).val := by
        have hm : M (f4Ten 0) j₃ ∈ rSet4 M i₃ := by
          rw [hB3_r i₃ (fun s ↦ hσ₃_ge12 _ (hi₃_12 s)), ← hB3_c j₃ hj₃_12]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ 0)
        rcases Finset.mem_image.mp hm with ⟨a, _, ha⟩
        intro s
        have hal := (coset_align hI hqM ha).2.1 s
        rw [← hal, hi₃_rM]
        have ha0 := (congrArg Fin.val ha).symm.trans (hi₃_rM a)
        change (12 ^^^ d₀.val) ^^^ (s.val ^^^ (a.val ^^^ 0)) = s.val ^^^ (M 0 j₃).val
        rw [Nat.xor_zero, ← Nat.xor_assoc, Nat.xor_comm (12 ^^^ d₀.val) s.val,
          Nat.xor_assoc, ← ha0]
        rfl
      constructor
      · intro i s
        rcases hrow_M i with ⟨_, h⟩ | ⟨_, hi12⟩
        · exact h s
        · have hm : M i (f4Ten 0) ∈ cSet4 M j₃ := by
            rw [hB3_c j₃ hj₃_12, ← hB3_r i hi12]
            exact Finset.mem_image_of_mem _ (Finset.mem_univ 0)
          rcases Finset.mem_image.mp hm with ⟨b, _, hb⟩
          let sb : Fin 4 := ⟨s.val ^^^ b.val, Nat.xor_lt_two_pow (n := 2) s.isLt b.isLt⟩
          have hal := (coset_align hI hqM hb.symm).2.1 sb
          have hal' : M i (f4Ten s) = M (f4Ten sb) j₃ := by
            convert hal using 2; ext
            change s.val = (s.val ^^^ b.val) ^^^ (0 ^^^ b.val)
            rw [Nat.zero_xor, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
          have hb0 := (congrArg Fin.val hb).symm.trans (hj₃_form b)
          rw [hal', hj₃_form sb]
          dsimp [sb]
          calc (s.val ^^^ b.val) ^^^ (M 0 j₃).val = s.val ^^^ (b.val ^^^ (M 0 j₃).val) :=
                Nat.xor_assoc _ _ _
            _ = (M i 0).val ^^^ s.val := by rw [← hb0, Nat.xor_comm]; rfl
      · intro j s
        rcases hcol_M j with ⟨_, h⟩ | ⟨_, hj12⟩
        · exact (h s).trans (Nat.xor_comm _ _)
        · have hm : M (f4Ten 0) j ∈ rSet4 M i₃ := by
            rw [hB3_r i₃ (fun t ↦ hσ₃_ge12 _ (hi₃_12 t)), ← hB3_c j hj12]
            exact Finset.mem_image_of_mem _ (Finset.mem_univ 0)
          rcases Finset.mem_image.mp hm with ⟨a, _, ha⟩
          have hal := (coset_align hI hqM ha).2.1 s
          have ha0 := (congrArg Fin.val ha).symm.trans (hi₃_rM a)
          rw [← hal, hi₃_rM]
          change (12 ^^^ d₀.val) ^^^ (s.val ^^^ (a.val ^^^ 0)) = s.val ^^^ (M 0 j).val
          rw [Nat.xor_zero, ← Nat.xor_assoc, Nat.xor_comm (12 ^^^ d₀.val) s.val,
            Nat.xor_assoc, ← ha0]
          rfl
    · push Not at hex_j₃
      have hall_cM : ∀ j : Fin 10, (M 0 j).val < 12 ∧
          ∀ s : Fin 4, (M (f4Ten s) j).val = s.val ^^^ (M 0 j).val := fun j ↦ by
        rcases hcol_M j with ⟨hj12, h⟩ | ⟨hj4, hj12⟩
        · exact ⟨hj12, fun s ↦ (h s).trans (Nat.xor_comm _ _)⟩
        · obtain ⟨s, hs⟩ := hex_j₃ j hj4
          exact absurd (hj12 s) (Nat.not_le_of_gt hs)
      refine ⟨fun i s ↦ ?_, fun j s ↦ (hall_cM j).2 s⟩
      rcases hrow_M i with ⟨_, h⟩ | ⟨hi4, hi12⟩
      · exact h s
      · exact branch2_align_B3_row_no_col hI hqM h4rM h4cM hk₂rM hk₂cM hM4k₂ hMk₂4
          hi₃_ge (fun t ↦ hσ₃_ge12 _ (hi₃_12 t)) hi₃_rM hall_cM hi4 hi12 s
  refine ⟨fun i ↦ M i 0, fun j ↦ M 0 j, σ₃, hI.inj_col 0, hI.inj_row 0, fun i j ↦ ?_⟩
  refine Fin.ext ?_
  change (M i j).val = (M i 0).val ^^^ (M 0 j).val
  exact branch2_all_aligned_finish hI hqM
    (by have h := h4rM 0; change (M 4 0).val = 4 at h; exact h)
    (by have h := h4cM 0; change (M 0 4).val = 4 at h; exact h)
    (by have h := hk₂rM 0; change (M k₂ 0).val = 8 at h; exact h)
    (by have h := hk₂cM 0; change (M 0 k₂).val = 8 at h; exact h)
    hM4k₂ hMk₂4 hall_rc.1 hall_rc.2
    (by rw [hi₃0M]; fin_cases d₀ <;> decide) i j

end ThreeCosetRow

end Matrix

end
