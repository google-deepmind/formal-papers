module

public import PaperLib.Combinatorics.BlockDesign.HeffterSuperposition

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shiftable Square Integer Heffter Array Constructions

Explicit `4`-diagonal and `2 × 2`-block diagonal families establishing the complete
Archdeacon–Dinitz–Donovan–Yazıcı existence spectrum for shiftable square integer Heffter arrays
(`BlockDesign.IsShiftableHeffterArray`):

1. **Universal `4`-Diagonal Shiftable Family (`4 ∣ k`)**:
   - `BlockDesign.exists_isShiftableHeffterArray_pair_diags`: for every `n ≥ 4` and disjoint
     consecutive cyclic diagonal pairs `{a, a + 1}` and `{b, b + 1}` with `a + 1 < b` and
     `b + 1 < n`, constructs a shiftable `H(n; 4)` supported on `{a, a + 1, b, b + 1}`.
   - `BlockDesign.exists_isShiftableHeffterArray_of_four_dvd`: iteratively superimposing disjoint
     `4`-diagonal bands yields shiftable `H(n; k)` whenever `4 ≤ k ≤ n` and `4 ∣ k`.
2. **`2 × 2`-Block Shiftable Family (`Even n`, `k ≡ 2 (mod 4)`)**:
   - `BlockDesign.exists_isShiftableHeffterArray_even_two_mod_four`: combines a universal `2 × 6`
     block template on `{1, …, 12}` with `q` shifted copies of a universal `2 × 4` block template
     on `{1, …, 8}` across `2 × 2` block-diagonals to construct shiftable `H(n; k)` whenever `n` is
     even, `6 ≤ k ≤ n`, and `k % 4 = 2`.

## Main declarations

- `BlockDesign.exists_isShiftableHeffterArray_pair_diags`: shiftable `H(n; 4)` on any two disjoint
  pairs of consecutive cyclic diagonals.
- `BlockDesign.exists_isShiftableHeffterArray_of_four_dvd`: shiftable `H(n; k)` for `4 ≤ k ≤ n` and
  `4 ∣ k`.
- `BlockDesign.exists_isShiftableHeffterArray_even_two_mod_four`: shiftable `H(n; k)` for even `n`,
  `6 ≤ k ≤ n`, and `k % 4 = 2`.

## References

* Marco Buratti, Anita Pasotti, *Shiftable Heffter spaces*, arXiv:2412.15685 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Finset

namespace BlockDesign

/-! ### Section 1: Universal `4`-Diagonal Shiftable Construction (`4 ∣ k`) -/

section FourDiagonalShiftable

private def shiftableFourFun (n : ℕ) : Fin 4 → ℕ → ℤ :=
  ![fun i ↦ 1 + (i : ℤ),
    fun i ↦ -((n : ℤ) + 1 + (((i + 1) % n : ℕ) : ℤ)),
    fun i ↦ -(2 * (n : ℤ) + 1 + (i : ℤ)),
    fun i ↦ 3 * (n : ℤ) + 1 + (((i + 1) % n : ℕ) : ℤ)]

private lemma sub_mod_succ_mod {j d n : ℕ} (hj : j < n) (hd : d + 1 < n) :
    (((j + n - (d + 1)) % n) + 1) % n = (j + n - d) % n := by
  have hd' : d < n := by omega
  have h1 : 1 < n := by omega
  rw [sub_mod_of_lt hd hj, sub_mod_of_lt hd' hj]
  split_ifs with hle1 hle2
  · rw [add_mod_of_lt (by omega) h1]
    split_ifs <;> omega
  · omega
  · rw [add_mod_of_lt (by omega) h1]
    split_ifs <;> omega
  · rw [add_mod_of_lt (by omega) h1]
    split_ifs <;> omega

/-- For every `n ≥ 4` and any two disjoint consecutive cyclic diagonal pairs `{a, a + 1}` and
`{b, b + 1}` with `a + 1 < b` and `b + 1 < n`, there exists a shiftable square integer Heffter array
`H(n; 4)` supported precisely on cyclic diagonals `{a, a + 1, b, b + 1}`. -/
theorem exists_isShiftableHeffterArray_pair_diags {n a b : ℕ}
    (hn : 4 ≤ n) (hab : a + 1 < b) (hbn : b + 1 < n) :
    ∃ A : Matrix (Fin n) (Fin n) (Option ℤ),
      IsShiftableHeffterArray n 4 A ∧
        ∀ i j : Fin n, (A i j).isSome ↔
          cyclicDiag i j ∈ ({a, a + 1, b, b + 1} : Finset ℕ) := by
  let d : Fin 4 → ℕ := ![a, a + 1, b, b + 1]
  let f : Fin 4 → ℕ → ℤ := shiftableFourFun n
  have hd_lt : ∀ c : Fin 4, d c < n := by
    intro c
    fin_cases c <;> simp [d] <;> omega
  have hd_inj : Function.Injective d := by
    intro c₁ c₂ heq
    fin_cases c₁ <;> fin_cases c₂ <;> simp [d] at heq ⊢ <;> omega
  refine ⟨cyclicDiagMatrix d f, ?_, fun i j ↦ ?_⟩
  · refine isShiftableHeffterArray_cyclicDiagMatrix (by omega) (by decide) (by decide)
      hd_lt hd_inj (fun i _hi ↦ ?_) (fun j hj ↦ ?_) (fun i _hi ↦ ?_) (fun j _hj ↦ ?_)
      (fun c i hi ↦ ?_) (fun m hm1 hm4n ↦ ?_)
    · rw [Fin.sum_univ_four]
      dsimp only [f, shiftableFourFun, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    · rw [Fin.sum_univ_four]
      dsimp only [d, f, shiftableFourFun, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rw [sub_mod_succ_mod hj (by omega : a + 1 < n), sub_mod_succ_mod hj hbn]
      ring
    · have h0 : 0 < f 0 i := by change (0 : ℤ) < 1 + i; omega
      have h1 : ¬ 0 < f 1 i := by
        change ¬ (0 : ℤ) < -((n : ℤ) + 1 + (((i + 1) % n : ℕ) : ℤ)); omega
      have h2 : ¬ 0 < f 2 i := by change ¬ (0 : ℤ) < -(2 * (n : ℤ) + 1 + i); omega
      have h3 : 0 < f 3 i := by
        change (0 : ℤ) < 3 * (n : ℤ) + 1 + (((i + 1) % n : ℕ) : ℤ); omega
      have hfeq : (univ.filter fun c : Fin 4 ↦ 0 < f c i) = ({0, 3} : Finset (Fin 4)) := by
        ext c
        fin_cases c <;> simp [h0, h1, h2, h3]
      rw [hfeq]
      decide
    · have h0 : 0 < f 0 ((j + n - d 0) % n) := by
        change (0 : ℤ) < 1 + ((j + n - d 0) % n : ℕ); omega
      have h1 : ¬ 0 < f 1 ((j + n - d 1) % n) := by
        change ¬ (0 : ℤ) < -((n : ℤ) + 1 + (((((j + n - d 1) % n) + 1) % n : ℕ) : ℤ)); omega
      have h2 : ¬ 0 < f 2 ((j + n - d 2) % n) := by
        change ¬ (0 : ℤ) < -(2 * (n : ℤ) + 1 + ((j + n - d 2) % n : ℕ)); omega
      have h3 : 0 < f 3 ((j + n - d 3) % n) := by
        change (0 : ℤ) < 3 * (n : ℤ) + 1 + (((((j + n - d 3) % n) + 1) % n : ℕ) : ℤ); omega
      have hfeq : (univ.filter fun c : Fin 4 ↦ 0 < f c ((j + n - d c) % n)) =
          ({0, 3} : Finset (Fin 4)) := by
        ext c
        fin_cases c <;> simp [h0, h1, h2, h3]
      rw [hfeq]
      decide
    · have hmod : (i + 1) % n < n := Nat.mod_lt _ (by omega)
      fin_cases c
      · change 1 ≤ (1 + (i : ℤ)).natAbs ∧ (1 + (i : ℤ)).natAbs ≤ n * 4; omega
      · change 1 ≤ (-((n : ℤ) + 1 + (((i + 1) % n : ℕ) : ℤ))).natAbs ∧
          (-((n : ℤ) + 1 + (((i + 1) % n : ℕ) : ℤ))).natAbs ≤ n * 4; omega
      · change 1 ≤ (-(2 * (n : ℤ) + 1 + (i : ℤ))).natAbs ∧
          (-(2 * (n : ℤ) + 1 + (i : ℤ))).natAbs ≤ n * 4; omega
      · change 1 ≤ (3 * (n : ℤ) + 1 + (((i + 1) % n : ℕ) : ℤ)).natAbs ∧
          (3 * (n : ℤ) + 1 + (((i + 1) % n : ℕ) : ℤ)).natAbs ≤ n * 4; omega
    · by_cases hm_n : m ≤ n
      · refine ⟨0, m - 1, by omega, ?_⟩
        change (1 + ((m - 1 : ℕ) : ℤ)).natAbs = m
        omega
      · by_cases hm_2n : m ≤ 2 * n
        · let r := m - n - 1
          let i := if r = 0 then n - 1 else r - 1
          have hi : i < n := by dsimp [i]; split_ifs <;> omega
          have hmod : (i + 1) % n = r := by
            dsimp [i]
            split_ifs with hr0
            · have heq : n - 1 + 1 = n := by omega
              rw [heq, Nat.mod_self]
              omega
            · have heq : r - 1 + 1 = r := by omega
              rw [heq]
              exact Nat.mod_eq_of_lt (by omega)
          refine ⟨1, i, hi, ?_⟩
          change (-((n : ℤ) + 1 + (((i + 1) % n : ℕ) : ℤ))).natAbs = m
          rw [hmod]
          omega
        · by_cases hm_3n : m ≤ 3 * n
          · refine ⟨2, m - 2 * n - 1, by omega, ?_⟩
            change (-(2 * (n : ℤ) + 1 + ((m - 2 * n - 1 : ℕ) : ℤ))).natAbs = m
            omega
          · let r := m - 3 * n - 1
            let i := if r = 0 then n - 1 else r - 1
            have hi : i < n := by dsimp [i]; split_ifs <;> omega
            have hmod : (i + 1) % n = r := by
              dsimp [i]
              split_ifs with hr0
              · have heq : n - 1 + 1 = n := by omega
                rw [heq, Nat.mod_self]
                omega
              · have heq : r - 1 + 1 = r := by omega
                rw [heq]
                exact Nat.mod_eq_of_lt (by omega)
            refine ⟨3, i, hi, ?_⟩
            change (3 * (n : ℤ) + 1 + (((i + 1) % n : ℕ) : ℤ)).natAbs = m
            rw [hmod]
            omega
  · rw [isSome_cyclicDiagMatrix_iff]
    simp only [mem_insert, mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨c, hc⟩
      fin_cases c
      · exact Or.inl hc
      · exact Or.inr (Or.inl hc)
      · exact Or.inr (Or.inr (Or.inl hc))
      · exact Or.inr (Or.inr (Or.inr hc))
    · rintro (h | h | h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩

private lemma exists_shiftable_four_mul_banded (n : ℕ) :
    ∀ q : ℕ, 1 ≤ q → 4 * q ≤ n →
      ∃ A : Matrix (Fin n) (Fin n) (Option ℤ),
        IsShiftableHeffterArray n (4 * q) A ∧
          ∀ i j : Fin n, (A i j).isSome ↔ cyclicDiag i j < 4 * q
  | 0, hq, _ => absurd hq (by omega)
  | 1, _, h4n => by
    obtain ⟨A, hA, hsupp⟩ :=
      exists_isShiftableHeffterArray_pair_diags (n := n) (a := 0) (b := 2)
        (by omega) (by omega) (by omega)
    refine ⟨A, by simpa using hA, fun i j ↦ ?_⟩
    rw [hsupp i j]
    simp only [mem_insert, mem_singleton]
    omega
  | q + 2, _, hqn => by
    obtain ⟨A, hA, hsuppA⟩ := exists_shiftable_four_mul_banded n (q + 1) (by omega) (by omega)
    let a := 4 * (q + 1)
    obtain ⟨B, hB, hsuppB⟩ := exists_isShiftableHeffterArray_pair_diags
      (n := n) (a := a) (b := a + 2) (by omega) (by omega) (by omega)
    have hdisj : ∀ i j : Fin n, ¬ ((A i j).isSome ∧ (B i j).isSome) := by
      intro i j ⟨h₁, h₂⟩
      rw [hsuppA i j] at h₁
      rw [hsuppB i j] at h₂
      simp only [mem_insert, mem_singleton] at h₂
      omega
    obtain ⟨hC, hsuppC⟩ := hA.superimpose hB hdisj
    have hmul : 4 * (q + 1) + 4 = 4 * (q + 2) := by ring
    refine ⟨heffterSuperimpose (n * (4 * (q + 1))) A B, hmul ▸ hC, fun i j ↦ ?_⟩
    rw [hsuppC i j, hsuppA i j, hsuppB i j]
    simp only [mem_insert, mem_singleton]
    omega

/-- Every pair `(n, k)` with `4 ≤ k ≤ n` and `4 ∣ k` admits a shiftable square integer Heffter array
`H(n; k)`. -/
theorem exists_isShiftableHeffterArray_of_four_dvd {n k : ℕ}
    (hk : 4 ≤ k) (hkn : k ≤ n) (hdvd : 4 ∣ k) :
    ∃ A : Matrix (Fin n) (Fin n) (Option ℤ), IsShiftableHeffterArray n k A := by
  rcases hdvd with ⟨q, rfl⟩
  obtain ⟨A, hA, -⟩ := exists_shiftable_four_mul_banded n q (by omega) hkn
  exact ⟨A, hA⟩

end FourDiagonalShiftable

/-! ### Section 2: `2 × 2`-Block Shiftable Construction (`Even n`, `k ≡ 2 (mod 4)`) -/

section BlockTwoByTwoShiftable

private noncomputable def block2x2Matrix {m l : ℕ} (_hm : 0 < m)
    (d : Fin l → ℕ) (T : Fin l → Fin 2 → Fin 2 → ℤ) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) (Option ℤ) :=
  Matrix.of fun i j ↦
    let bi : Fin m := ⟨i.val / 2, by omega⟩
    let bj : Fin m := ⟨j.val / 2, by omega⟩
    let u : Fin 2 := ⟨i.val % 2, by omega⟩
    let v : Fin 2 := ⟨j.val % 2, by omega⟩
    if h : ∃ c : Fin l, cyclicDiag bi bj = d c then
      some (heffterShift (4 * l * bi.val) (T h.choose u v))
    else
      none

private lemma isSome_block2x2Matrix_iff {m l : ℕ} (hm : 0 < m)
    (d : Fin l → ℕ) (T : Fin l → Fin 2 → Fin 2 → ℤ) (i j : Fin (2 * m)) :
    (block2x2Matrix hm d T i j).isSome ↔
      ∃ c : Fin l, cyclicDiag (⟨i.val / 2, by omega⟩ : Fin m) ⟨j.val / 2, by omega⟩ = d c := by
  simp only [block2x2Matrix, Matrix.of_apply]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun hs ↦ False.elim (Bool.false_ne_true hs), fun hc ↦ False.elim (h hc)⟩

private lemma block2x2Matrix_eq_some {m l : ℕ} (hm : 0 < m)
    {d : Fin l → ℕ} (hd_inj : Function.Injective d)
    (T : Fin l → Fin 2 → Fin 2 → ℤ) {i j : Fin (2 * m)} {c : Fin l}
    (hc : cyclicDiag (⟨i.val / 2, by omega⟩ : Fin m) ⟨j.val / 2, by omega⟩ = d c) :
    block2x2Matrix hm d T i j =
      some (heffterShift (4 * l * (i.val / 2))
        (T c ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩)) := by
  simp only [block2x2Matrix, Matrix.of_apply]
  split_ifs with h
  · congr 2
    exact congrFun (congrFun (congrArg T (hd_inj (h.choose_spec.symm.trans hc))) _) _
  · exact False.elim (h ⟨c, hc⟩)

private lemma heffterShift_opp_add (s : ℕ) {x y : ℤ}
    (hxy : 0 < x ↔ ¬ 0 < y) :
    heffterShift s x + heffterShift s y = x + y := by
  simp only [heffterShift_def]
  split_ifs with hx hy
  · exact absurd hy (hxy.mp hx)
  · ring
  · ring
  · exact absurd (by omega : ¬ 0 < y) (not_not.mpr (by tauto))

private lemma isShiftableHeffterArray_block2x2Matrix {m l : ℕ} (hm : 0 < m) (hl : 0 < l)
    {d : Fin l → ℕ} (hd_lt : ∀ c : Fin l, d c < m) (hd_inj : Function.Injective d)
    {T : Fin l → Fin 2 → Fin 2 → ℤ}
    (hT_bound : ∀ (c : Fin l) (u v : Fin 2),
      1 ≤ (T c u v).natAbs ∧ (T c u v).natAbs ≤ 4 * l)
    (hT_surj : ∀ w : ℕ, 1 ≤ w → w ≤ 4 * l →
      ∃ (c : Fin l) (u v : Fin 2), (T c u v).natAbs = w)
    (hT_row_sum : ∀ u : Fin 2, ∑ p : Fin l × Fin 2, T p.1 u p.2 = 0)
    (hT_row_pos : ∀ u : Fin 2,
      #((univ : Finset (Fin l × Fin 2)).filter fun p ↦ 0 < T p.1 u p.2) = l)
    (hT_col_opp : ∀ (c : Fin l) (v : Fin 2), 0 < T c 0 v ↔ ¬ 0 < T c 1 v)
    (hT_col_sum : ∀ v : Fin 2, ∑ c : Fin l, (T c 0 v + T c 1 v) = 0) :
    IsShiftableHeffterArray (2 * m) (2 * l) (block2x2Matrix hm d T) := by
  let M := block2x2Matrix hm d T
  have hn : 0 < 2 * m := by omega
  have hk : 0 < 2 * l := by omega
  let rowCol : Fin (2 * m) → Fin l × Fin 2 → Fin (2 * m) := fun i p ↦
    ⟨2 * (((i.val / 2) + d p.1) % m) + p.2.val, by
      have := Nat.mod_lt ((i.val / 2) + d p.1) hm
      have := p.2.isLt
      omega⟩
  have hrowCol_inj : ∀ i : Fin (2 * m), Function.Injective (rowCol i) := by
    intro i p₁ p₂ heq
    have hval := congrArg Fin.val heq
    dsimp only [rowCol] at hval
    have hp2 : p₁.2 = p₂.2 := Fin.ext (by have := p₁.2.isLt; have := p₂.2.isLt; omega)
    have hdiv : ((i.val / 2) + d p₁.1) % m = ((i.val / 2) + d p₂.1) % m := by
      have := p₁.2.isLt; have := p₂.2.isLt; omega
    let bi : Fin m := ⟨i.val / 2, by omega⟩
    have hc := inj_row_colMap hd_lt hd_inj bi (Fin.ext hdiv)
    exact Prod.ext hc hp2
  have hrow_filt : ∀ i : Fin (2 * m),
      (univ.filter fun j : Fin (2 * m) ↦ (M i j).isSome) = univ.image (rowCol i) := by
    intro i
    ext j
    simp only [M, mem_filter, mem_univ, true_and, isSome_block2x2Matrix_iff, mem_image]
    let bi : Fin m := ⟨i.val / 2, by omega⟩
    let bj : Fin m := ⟨j.val / 2, by omega⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨c, hc⟩
      have hbj : bj.val = (bi.val + d c) % m := (cyclicDiag_col_iff bi bj (hd_lt c)).mp hc
      refine ⟨(c, ⟨j.val % 2, by omega⟩), ?_⟩
      apply Fin.ext
      dsimp [rowCol, bi, bj] at hbj ⊢
      omega
    · rintro ⟨⟨c, v⟩, rfl⟩
      refine ⟨c, (cyclicDiag_col_iff bi ⟨(rowCol i (c, v)).val / 2, by omega⟩ (hd_lt c)).mpr ?_⟩
      dsimp [rowCol, bi]
      have := v.isLt
      omega
  have hrow_eval : ∀ (i : Fin (2 * m)) (p : Fin l × Fin 2),
      (M i (rowCol i p)).getD 0 =
        heffterShift (4 * l * (i.val / 2)) (T p.1 ⟨i.val % 2, by omega⟩ p.2) := by
    intro i p
    let bi : Fin m := ⟨i.val / 2, by omega⟩
    let bj : Fin m := ⟨(rowCol i p).val / 2, by omega⟩
    have hc : cyclicDiag bi bj = d p.1 := by
      apply (cyclicDiag_col_iff bi bj (hd_lt p.1)).mpr
      dsimp [rowCol, bi, bj]
      have := p.2.isLt
      omega
    have heq_v : (⟨(rowCol i p).val % 2, by omega⟩ : Fin 2) = p.2 :=
      Fin.ext (by dsimp [rowCol]; have := p.2.isLt; omega)
    dsimp only [M]
    rw [block2x2Matrix_eq_some hm hd_inj T hc, heq_v, Option.getD_some]
  let colRow : Fin (2 * m) → Fin l × Fin 2 → Fin (2 * m) := fun j p ↦
    ⟨2 * (((j.val / 2) + m - d p.1) % m) + p.2.val, by
      have := Nat.mod_lt ((j.val / 2) + m - d p.1) hm
      have := p.2.isLt
      omega⟩
  have hcolRow_inj : ∀ j : Fin (2 * m), Function.Injective (colRow j) := by
    intro j p₁ p₂ heq
    have hval := congrArg Fin.val heq
    dsimp only [colRow] at hval
    have hp2 : p₁.2 = p₂.2 := Fin.ext (by have := p₁.2.isLt; have := p₂.2.isLt; omega)
    have hdiv : ((j.val / 2) + m - d p₁.1) % m = ((j.val / 2) + m - d p₂.1) % m := by
      have := p₁.2.isLt; have := p₂.2.isLt; omega
    let bj : Fin m := ⟨j.val / 2, by omega⟩
    have hc := inj_col_rowMap hd_lt hd_inj bj (Fin.ext hdiv)
    exact Prod.ext hc hp2
  have hcol_filt : ∀ j : Fin (2 * m),
      (univ.filter fun i : Fin (2 * m) ↦ (M i j).isSome) = univ.image (colRow j) := by
    intro j
    ext i
    simp only [M, mem_filter, mem_univ, true_and, isSome_block2x2Matrix_iff, mem_image]
    let bi : Fin m := ⟨i.val / 2, by omega⟩
    let bj : Fin m := ⟨j.val / 2, by omega⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨c, hc⟩
      have hbi : bi.val = (bj.val + m - d c) % m := (cyclicDiag_row_iff bi bj (hd_lt c)).mp hc
      refine ⟨(c, ⟨i.val % 2, by omega⟩), ?_⟩
      apply Fin.ext
      dsimp [colRow, bi, bj] at hbi ⊢
      omega
    · rintro ⟨⟨c, u⟩, rfl⟩
      refine ⟨c, (cyclicDiag_row_iff ⟨(colRow j (c, u)).val / 2, by omega⟩ bj (hd_lt c)).mpr ?_⟩
      dsimp [colRow, bj]
      have := u.isLt
      omega
  have hcol_eval : ∀ (j : Fin (2 * m)) (p : Fin l × Fin 2),
      (M (colRow j p) j).getD 0 =
        heffterShift (4 * l * (((j.val / 2) + m - d p.1) % m))
          (T p.1 p.2 ⟨j.val % 2, by omega⟩) := by
    intro j p
    let bi : Fin m := ⟨(colRow j p).val / 2, by omega⟩
    let bj : Fin m := ⟨j.val / 2, by omega⟩
    have hbi_eq : (colRow j p).val / 2 = ((j.val / 2) + m - d p.1) % m := by
      dsimp [colRow]
      have := p.2.isLt
      omega
    have hc : cyclicDiag bi bj = d p.1 := (cyclicDiag_row_iff bi bj (hd_lt p.1)).mpr hbi_eq
    have heq_u : (⟨(colRow j p).val % 2, by omega⟩ : Fin 2) = p.2 :=
      Fin.ext (by dsimp [colRow]; have := p.2.isLt; omega)
    dsimp only [M]
    rw [block2x2Matrix_eq_some hm hd_inj T hc, heq_u, hbi_eq, Option.getD_some]
  refine IsShiftableHeffterArray.of_cells_surj hn hk ⟨l, by ring⟩
    (fun i ↦ ?_) (fun j ↦ ?_) (fun i ↦ ?_) (fun j ↦ ?_) (fun i ↦ ?_) (fun j ↦ ?_)
    (fun i j x hM ↦ ?_) (fun w hw1 hwmax ↦ ?_)
  · rw [hrow_filt i, card_image_of_injective _ (hrowCol_inj i), card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    ring
  · rw [hcol_filt j, card_image_of_injective _ (hcolRow_inj j), card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    ring
  · have hsub : ∑ j ∈ univ.filter (fun j ↦ (M i j).isSome), (M i j).getD 0 =
        ∑ j : Fin (2 * m), (M i j).getD 0 := by
      refine sum_subset (filter_subset _ _) fun j _ hj ↦ ?_
      rw [mem_filter] at hj
      cases h : M i j with
      | none => rfl
      | some y => exact False.elim (hj ⟨mem_univ j, by rw [h]; rfl⟩)
    rw [← hsub, hrow_filt i, sum_image fun p₁ _ p₂ _ heq ↦ hrowCol_inj i heq]
    simp_rw [hrow_eval i]
    let u : Fin 2 := ⟨i.val % 2, by omega⟩
    let s := 4 * l * (i.val / 2)
    have hpart := (sum_filter_add_sum_filter_not (univ : Finset (Fin l × Fin 2))
      (fun p ↦ 0 < T p.1 u p.2) (fun p ↦ heffterShift s (T p.1 u p.2))).symm
    have hsp : ∑ p ∈ univ.filter (fun p : Fin l × Fin 2 ↦ 0 < T p.1 u p.2),
          heffterShift s (T p.1 u p.2) =
        ∑ p ∈ univ.filter (fun p : Fin l × Fin 2 ↦ 0 < T p.1 u p.2), (T p.1 u p.2 + (s : ℤ)) :=
      sum_congr rfl fun p hp ↦ by simp [heffterShift_def, (mem_filter.mp hp).2]
    have hsn : ∑ p ∈ univ.filter (fun p : Fin l × Fin 2 ↦ ¬ 0 < T p.1 u p.2),
          heffterShift s (T p.1 u p.2) =
        ∑ p ∈ univ.filter (fun p : Fin l × Fin 2 ↦ ¬ 0 < T p.1 u p.2), (T p.1 u p.2 - (s : ℤ)) :=
      sum_congr rfl fun p hp ↦ by simp [heffterShift_def, (mem_filter.mp hp).2]
    have hneg_card : #(univ.filter fun p : Fin l × Fin 2 ↦ ¬ 0 < T p.1 u p.2) = l := by
      have htot := card_filter_add_card_filter_not
        (s := (univ : Finset (Fin l × Fin 2))) (p := fun p ↦ 0 < T p.1 u p.2)
      rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hT_row_pos u] at htot
      omega
    rw [hpart, hsp, hsn, sum_add_distrib, sum_sub_distrib, sum_const, sum_const,
      hT_row_pos u, hneg_card]
    have hTsplit := (sum_filter_add_sum_filter_not (univ : Finset (Fin l × Fin 2))
      (fun p ↦ 0 < T p.1 u p.2) (fun p ↦ T p.1 u p.2)).symm
    have hTz := hT_row_sum u
    linarith
  · have hsub : ∑ i ∈ univ.filter (fun i ↦ (M i j).isSome), (M i j).getD 0 =
        ∑ i : Fin (2 * m), (M i j).getD 0 := by
      refine sum_subset (filter_subset _ _) fun i _ hi ↦ ?_
      rw [mem_filter] at hi
      cases h : M i j with
      | none => rfl
      | some y => exact False.elim (hi ⟨mem_univ i, by rw [h]; rfl⟩)
    rw [← hsub, hcol_filt j, sum_image fun p₁ _ p₂ _ heq ↦ hcolRow_inj j heq]
    simp_rw [hcol_eval j]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ c : Fin l,
        (∑ u : Fin 2, heffterShift (4 * l * (((j.val / 2) + m - d c) % m))
          (T c u ⟨j.val % 2, by omega⟩)) =
        T c 0 ⟨j.val % 2, by omega⟩ + T c 1 ⟨j.val % 2, by omega⟩ := by
      intro c
      rw [Fin.sum_univ_two]
      exact heffterShift_opp_add _ (hT_col_opp c ⟨j.val % 2, by omega⟩)
    simp_rw [hinner]
    exact hT_col_sum ⟨j.val % 2, by omega⟩
  · have hfeq : (univ.filter fun j : Fin (2 * m) ↦ (M i j).isSome ∧ 0 < (M i j).getD 0) =
        (univ.filter fun p : Fin l × Fin 2 ↦ 0 < T p.1 ⟨i.val % 2, by omega⟩ p.2).image
          (rowCol i) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨hjs, hpos⟩
        have hjmem : j ∈ univ.image (rowCol i) := by
          rw [← hrow_filt i, mem_filter]
          exact ⟨mem_univ j, hjs⟩
        rcases mem_image.mp hjmem with ⟨p, -, rfl⟩
        rw [hrow_eval i p, heffterShift_pos_iff] at hpos
        exact ⟨p, hpos, rfl⟩
      · rintro ⟨p, hpos, rfl⟩
        have hjs : (M i (rowCol i p)).isSome := by
          have : rowCol i p ∈ univ.filter (fun j ↦ (M i j).isSome) := by
            rw [hrow_filt i]; exact mem_image_of_mem _ (mem_univ p)
          exact (mem_filter.mp this).2
        exact ⟨hjs, by rw [hrow_eval i p, heffterShift_pos_iff]; exact hpos⟩
    rw [hfeq, card_image_of_injective _ (hrowCol_inj i), hT_row_pos ⟨i.val % 2, by omega⟩]
    omega
  · have hfeq : (univ.filter fun i : Fin (2 * m) ↦ (M i j).isSome ∧ 0 < (M i j).getD 0) =
        (univ.filter fun p : Fin l × Fin 2 ↦ 0 < T p.1 p.2 ⟨j.val % 2, by omega⟩).image
          (colRow j) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨his, hpos⟩
        have himem : i ∈ univ.image (colRow j) := by
          rw [← hcol_filt j, mem_filter]
          exact ⟨mem_univ i, his⟩
        rcases mem_image.mp himem with ⟨p, -, rfl⟩
        rw [hcol_eval j p, heffterShift_pos_iff] at hpos
        exact ⟨p, hpos, rfl⟩
      · rintro ⟨p, hpos, rfl⟩
        have his : (M (colRow j p) j).isSome := by
          have : colRow j p ∈ univ.filter (fun i ↦ (M i j).isSome) := by
            rw [hcol_filt j]; exact mem_image_of_mem _ (mem_univ p)
          exact (mem_filter.mp this).2
        exact ⟨his, by rw [hcol_eval j p, heffterShift_pos_iff]; exact hpos⟩
    rw [hfeq, card_image_of_injective _ (hcolRow_inj j)]
    have hcard_col :
        #(univ.filter fun p : Fin l × Fin 2 ↦ 0 < T p.1 p.2 ⟨j.val % 2, by omega⟩) = l := by
      let v : Fin 2 := ⟨j.val % 2, by omega⟩
      let pick : Fin l → Fin l × Fin 2 := fun c ↦
        if 0 < T c 0 v then (c, 0) else (c, 1)
      have hpick_inj : Function.Injective pick := fun c₁ c₂ heq ↦ by
        dsimp [pick] at heq
        split_ifs at heq <;> exact (Prod.mk.inj heq).1
      have hpick_eq :
          (univ.filter fun p : Fin l × Fin 2 ↦ 0 < T p.1 p.2 v) = univ.image pick := by
        ext ⟨c, u⟩
        simp only [mem_filter, mem_univ, true_and, mem_image]
        have hopp := hT_col_opp c v
        refine ⟨fun hpos ↦ ⟨c, ?_⟩, ?_⟩
        · fin_cases u
          · change 0 < T c 0 v at hpos
            simp [pick, hpos]
          · change 0 < T c 1 v at hpos
            have hn0 : ¬ 0 < T c 0 v := fun h0 ↦ (hopp.mp h0) hpos
            simp [pick, hn0]
        · rintro ⟨c', heq⟩
          dsimp [pick] at heq
          split_ifs at heq with h0
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact h0
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            by_contra hn1
            exact h0 (hopp.mpr hn1)
      rw [hpick_eq, card_image_of_injective _ hpick_inj, card_fin]
    rw [hcard_col]
    omega
  · change block2x2Matrix hm d T i j = some x at hM
    simp only [block2x2Matrix, Matrix.of_apply] at hM
    split_ifs at hM with h
    injection hM with hsh
    rw [← hsh]
    have hTb := hT_bound h.choose ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩
    have hnz : T h.choose ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩ ≠ 0 := by omega
    rw [natAbs_heffterShift _ hnz]
    have hbi_lt : i.val / 2 < m := by omega
    have hmul_eq : (2 * m) * (2 * l) = 4 * l * m := by ring
    rw [hmul_eq]
    refine ⟨by omega, ?_⟩
    have hle : 4 * l * (i.val / 2 + 1) ≤ 4 * l * m := Nat.mul_le_mul_left _ (by omega)
    linarith
  · have hmul_eq : (2 * m) * (2 * l) = m * (4 * l) := by ring
    let a := (w - 1) / (4 * l)
    let rem := (w - 1) % (4 * l) + 1
    have hw_lt : w - 1 < m * (4 * l) := by rw [← hmul_eq]; omega
    have ha_lt : a < m := (Nat.div_lt_iff_lt_mul (by omega)).mpr hw_lt
    have hrem_lt : (w - 1) % (4 * l) < 4 * l := Nat.mod_lt _ (by omega)
    have hdiv_mod : 4 * l * a + rem = w := by
      have hdm := Nat.div_add_mod (w - 1) (4 * l)
      dsimp [a, rem]
      omega
    obtain ⟨c, u, v, hTabs⟩ := hT_surj rem (by omega) (by omega)
    let iFin : Fin (2 * m) := ⟨2 * a + u.val, by have := u.isLt; omega⟩
    let jFin : Fin (2 * m) := rowCol iFin (c, v)
    have hi_div : iFin.val / 2 = a := by dsimp [iFin]; have := u.isLt; omega
    have hi_mod : (⟨iFin.val % 2, by omega⟩ : Fin 2) = u :=
      Fin.ext (by dsimp [iFin]; have := u.isLt; omega)
    have hjs : (M iFin jFin).isSome := by
      have : jFin ∈ univ.filter (fun j ↦ (M iFin j).isSome) := by
        rw [hrow_filt iFin]; exact mem_image_of_mem _ (mem_univ (c, v))
      exact (mem_filter.mp this).2
    cases hMval : M iFin jFin with
    | none => simp [hMval] at hjs
    | some x =>
      have hx_eq : x = heffterShift (4 * l * a) (T c u v) := by
        have hev := hrow_eval iFin (c, v)
        rw [hMval, Option.getD_some, hi_div, hi_mod] at hev
        exact hev
      have hnz : T c u v ≠ 0 := by have := hT_bound c u v; omega
      refine ⟨iFin, jFin, x, hMval, ?_⟩
      rw [hx_eq, natAbs_heffterShift _ hnz, hTabs]
      omega

private def templateFour2x2 : Fin 2 → Fin 2 → Fin 2 → ℤ :=
  ![![![-1, 3], ![2, -4]],
    ![![5, -7], ![-6, 8]]]

private def templateSix2x2 : Fin 3 → Fin 2 → Fin 2 → ℤ :=
  ![![![1, 3], ![-8, -9]],
    ![![-4, 7], ![6, -11]],
    ![![-5, -2], ![10, 12]]]

private lemma exists_shiftable_block2x2_six {m : ℕ} (hm : 3 ≤ m) :
    ∃ A : Matrix (Fin (2 * m)) (Fin (2 * m)) (Option ℤ),
      IsShiftableHeffterArray (2 * m) 6 A ∧
        ∀ i j : Fin (2 * m), (A i j).isSome ↔
          cyclicDiag (⟨i.val / 2, by omega⟩ : Fin m) ⟨j.val / 2, by omega⟩ < 3 := by
  let d : Fin 3 → ℕ := ![0, 1, 2]
  have hd_lt : ∀ c : Fin 3, d c < m := by intro c; fin_cases c <;> simp [d] <;> omega
  have hd_inj : Function.Injective d := by
    intro c₁ c₂ heq; fin_cases c₁ <;> fin_cases c₂ <;> simp [d] at heq ⊢
  have hA : IsShiftableHeffterArray (2 * m) (2 * 3) (block2x2Matrix (by omega) d templateSix2x2) :=
    isShiftableHeffterArray_block2x2Matrix (by omega) (by decide) hd_lt hd_inj
      (by intro c u v; revert c u v; decide)
      (by
        intro w hw1 hw12
        have hw : w ∈ Icc 1 12 := Finset.mem_Icc.mpr ⟨hw1, hw12⟩
        revert w; decide)
      (by intro u; revert u; decide)
      (by intro u; revert u; decide)
      (by intro c v; revert c v; decide)
      (by intro v; revert v; decide)
  refine ⟨block2x2Matrix (by omega) d templateSix2x2, by simpa using hA, fun i j ↦ ?_⟩
  rw [isSome_block2x2Matrix_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    fin_cases c <;> simp [d] at hc <;> omega
  · intro hlt
    have hcases :
        cyclicDiag (⟨i.val / 2, by omega⟩ : Fin m) ⟨j.val / 2, by omega⟩ = 0 ∨
        cyclicDiag (⟨i.val / 2, by omega⟩ : Fin m) ⟨j.val / 2, by omega⟩ = 1 ∨
        cyclicDiag (⟨i.val / 2, by omega⟩ : Fin m) ⟨j.val / 2, by omega⟩ = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩

private lemma exists_shiftable_block2x2_four_at {m a : ℕ} (hab : a + 1 < m) :
    ∃ A : Matrix (Fin (2 * m)) (Fin (2 * m)) (Option ℤ),
      IsShiftableHeffterArray (2 * m) 4 A ∧
        ∀ i j : Fin (2 * m), (A i j).isSome ↔
          cyclicDiag (⟨i.val / 2, by omega⟩ : Fin m) ⟨j.val / 2, by omega⟩ ∈
            ({a, a + 1} : Finset ℕ) := by
  let d : Fin 2 → ℕ := ![a, a + 1]
  have hd_lt : ∀ c : Fin 2, d c < m := by intro c; fin_cases c <;> simp [d] <;> omega
  have hd_inj : Function.Injective d := by
    intro c₁ c₂ heq; fin_cases c₁ <;> fin_cases c₂ <;> simp [d] at heq ⊢
  have hA : IsShiftableHeffterArray (2 * m) (2 * 2) (block2x2Matrix (by omega) d templateFour2x2) :=
    isShiftableHeffterArray_block2x2Matrix (by omega) (by decide) hd_lt hd_inj
      (by intro c u v; revert c u v; decide)
      (by
        intro w hw1 hw8
        have hw : w ∈ Icc 1 8 := Finset.mem_Icc.mpr ⟨hw1, hw8⟩
        revert w; decide)
      (by intro u; revert u; decide)
      (by intro u; revert u; decide)
      (by intro c v; revert c v; decide)
      (by intro v; revert v; decide)
  refine ⟨block2x2Matrix (by omega) d templateFour2x2, by simpa using hA, fun i j ↦ ?_⟩
  rw [isSome_block2x2Matrix_iff]
  simp only [Fin.exists_fin_two, d, Matrix.cons_val_zero, Matrix.cons_val_one,
    mem_insert, mem_singleton]

private lemma exists_shiftable_six_add_four_mul (m : ℕ) :
    ∀ q : ℕ, 3 + 2 * q ≤ m →
      ∃ A : Matrix (Fin (2 * m)) (Fin (2 * m)) (Option ℤ),
        IsShiftableHeffterArray (2 * m) (6 + 4 * q) A ∧
          ∀ i j : Fin (2 * m), (A i j).isSome ↔
            cyclicDiag (⟨i.val / 2, by omega⟩ : Fin m) ⟨j.val / 2, by omega⟩ < 3 + 2 * q
  | 0, hm => by
    obtain ⟨A, hA, hsupp⟩ := exists_shiftable_block2x2_six (by omega)
    exact ⟨A, by simpa using hA, by simpa using hsupp⟩
  | q + 1, hm => by
    obtain ⟨A, hA, hsuppA⟩ := exists_shiftable_six_add_four_mul m q (by omega)
    obtain ⟨B, hB, hsuppB⟩ :=
      exists_shiftable_block2x2_four_at (m := m) (a := 3 + 2 * q) (by omega)
    have hdisj : ∀ i j : Fin (2 * m), ¬ ((A i j).isSome ∧ (B i j).isSome) := by
      intro i j ⟨h₁, h₂⟩
      rw [hsuppA i j] at h₁
      rw [hsuppB i j] at h₂
      simp only [mem_insert, mem_singleton] at h₂
      omega
    obtain ⟨hC, hsuppC⟩ := hA.superimpose hB hdisj
    have hadd : (6 + 4 * q) + 4 = 6 + 4 * (q + 1) := by ring
    refine ⟨heffterSuperimpose ((2 * m) * (6 + 4 * q)) A B, hadd ▸ hC, fun i j ↦ ?_⟩
    rw [hsuppC i j, hsuppA i j, hsuppB i j]
    simp only [mem_insert, mem_singleton]
    omega

/-- Every pair `(n, k)` with even `n`, `6 ≤ k ≤ n`, and `k % 4 = 2` admits a shiftable square
integer Heffter array `H(n; k)`. -/
theorem exists_isShiftableHeffterArray_even_two_mod_four {n k : ℕ}
    (hk : 6 ≤ k) (hkn : k ≤ n) (heven_n : Even n) (hk_mod : k % 4 = 2) :
    ∃ A : Matrix (Fin n) (Fin n) (Option ℤ), IsShiftableHeffterArray n k A := by
  rcases even_iff_two_dvd.mp heven_n with ⟨m, rfl⟩
  let q := (k - 6) / 4
  have hk_eq : k = 6 + 4 * q := by omega
  rw [hk_eq]
  obtain ⟨A, hA, -⟩ := exists_shiftable_six_add_four_mul m q (by omega)
  exact ⟨A, hA⟩

end BlockTwoByTwoShiftable

end BlockDesign
