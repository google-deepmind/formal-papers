module

public import PaperLib.Analysis.TotalPositivity.Cauchon

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Field

/-!
# Adm–Garloff's Partial Total Positivity Theorem and Cauchon Characterization

Adm–Garloff's partial total positivity theorem for Cauchon's deleting derivations algorithm on real
totally positive matrices (`Matrix.IsTotallyPositive.cauchonAt_rowStart_isTotallyPositive`,
`Matrix.IsTotallyPositive.cauchonAt_top_isTotallyPositive`,
`Matrix.IsTotallyPositive.cauchonMatrix_partialTP`), strict entrywise positivity throughout the
trajectory (`Matrix.IsTotallyPositive.cauchonAt_entry_pos`,
`Matrix.IsTotallyPositive.cauchonMatrix_entry_pos`,
`Matrix.IsTotallyPositive.cauchonOutput_entry_pos`), the entrywise positivity characterization and
bijection onto entrywise positive real matrices
(`Matrix.isTotallyPositive_iff_forall_cauchonOutput_pos`, `Matrix.cauchonOutput_bijOn_pos`), and
the `Fin 2` separation witness `Matrix.cauchonOutput_finTwo_witness`.

## Main declarations

* Adm–Garloff partial total positivity:
  `Matrix.IsTotallyPositive.cauchonAt_rowStart_isTotallyPositive`,
  `Matrix.IsTotallyPositive.cauchonAt_top_isTotallyPositive`,
  `Matrix.IsTotallyPositive.cauchonMatrix_partialTP`
* Entrywise positivity & characterization:
  `Matrix.IsTotallyPositive.cauchonAt_entry_pos`,
  `Matrix.IsTotallyPositive.cauchonMatrix_entry_pos`,
  `Matrix.IsTotallyPositive.cauchonOutput_entry_pos`,
  `Matrix.isTotallyPositive_of_forall_cauchonOutput_pos`,
  `Matrix.isTotallyPositive_iff_forall_cauchonOutput_pos`,
  `Matrix.cauchonOutput_bijOn_pos`
* Benchmark witness: `Matrix.cauchonOutput_finTwo_witness`

## References

* Karel Casteels, *Scaffoldings of Totally Positive Matrices and Line Insertion*,
  arXiv:2109.06369 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Matrix

/-! ### 1. Adm–Garloff's Partial Total Positivity Theorem and characterization -/

section AdmGarloff

private lemma strictMono_snoc {α : Type*} [Preorder α] {k : ℕ} {f : Fin k → α}
    (hf : StrictMono f) {x : α} (hx : ∀ a, f a < x) : StrictMono (Fin.snoc f x) := by
  intro u v huv
  cases v using Fin.lastCases with
  | last =>
    cases u using Fin.lastCases with
    | last => exact (lt_irrefl _ huv).elim
    | cast u' => simpa using hx u'
  | cast v' =>
    cases u using Fin.lastCases with
    | last =>
      have : k < v'.val := huv
      omega
    | cast u' => simpa using hf (show u' < v' from huv)

/-- Adding scalar multiples of strictly later columns leaves a square determinant unchanged. -/
private lemma det_eq_of_col_shift_lt {k : ℕ} {R : Type*} [CommRing R]
    (M T : Matrix (Fin k) (Fin k) R) (nextCol : Fin k → Fin k) (c : Fin k → R)
    (hc : ∀ b, c b = 0 ∨ b < nextCol b)
    (hM : ∀ a b, M a b = T a b + c b * T a (nextCol b)) :
    M.det = T.det := by
  let U : Matrix (Fin k) (Fin k) R := Matrix.of fun x b ↦
    (if x = b then 1 else 0) + (if x = nextCol b then c b else 0)
  have hU_low : U.IsLowerTriangular := by
    intro x b hxb
    have hlt : x < b := hxb
    simp only [U, Matrix.of_apply, hlt.ne, ↓reduceIte, zero_add]
    split_ifs with hxn
    · rcases hc b with hc0 | hlt_col
      · simp [hc0]
      · exfalso; exact absurd (hxn ▸ hlt) (not_lt_of_gt hlt_col)
    · simp
  have hU_diag : ∀ b : Fin k, U b b = 1 := by
    intro b
    simp only [U, Matrix.of_apply, ↓reduceIte]
    split_ifs with hbn
    · rcases hc b with hc0 | hlt
      · simp [hc0]
      · exfalso; exact absurd hbn (ne_of_lt hlt)
    · simp
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U hU_low]
    exact Finset.prod_eq_one fun b _ ↦ hU_diag b
  have hmul : M = T * U := by
    ext a b
    rw [hM a b, Matrix.mul_apply]
    simp only [U, Matrix.of_apply, mul_add, Finset.sum_add_distrib]
    have h1 : ∑ x : Fin k, T a x * (if x = b then (1 : R) else 0) = T a b := by
      rw [Finset.sum_eq_single b]
      · simp
      · intro x _ hx; simp [hx]
      · intro hn; exact (hn (Finset.mem_univ _)).elim
    have h2 : ∑ x : Fin k, T a x * (if x = nextCol b then c b else 0) = c b * T a (nextCol b) := by
      rw [Finset.sum_eq_single (nextCol b)]
      · simp [mul_comm]
      · intro x _ hx; simp [hx]
      · intro hn; exact (hn (Finset.mem_univ _)).elim
    rw [h1, h2]
  rw [hmul, det_mul, hU_det, mul_one]

/-- One-entry Schur complement identity bordering `Z.submatrix rows cols` with row `i` and
column `r*`. -/
private lemma det_submatrix_snoc_eq_mul_schur {m n k : ℕ} (Z : Matrix (Fin m) (Fin n) ℝ)
    (rows : Fin k → Fin m) (cols : Fin k → Fin n) (i : Fin m) (rstar : Fin n)
    (hZ : Z i rstar ≠ 0) :
    (Z.submatrix (Fin.snoc rows i) (Fin.snoc cols rstar)).det =
      Z i rstar *
        (Matrix.of fun a b ↦
          Z (rows a) (cols b) - Z (rows a) rstar * (Z i rstar)⁻¹ * Z i (cols b)).det := by
  let A : Matrix (Fin k) (Fin k) ℝ := Z.submatrix rows cols
  let B : Matrix (Fin k) (Fin 1) ℝ := Matrix.of fun a _ ↦ Z (rows a) rstar
  let C : Matrix (Fin 1) (Fin k) ℝ := Matrix.of fun _ b ↦ Z i (cols b)
  let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ Z i rstar
  have hblk : (fromBlocks A B C D) =
      (Z.submatrix (Fin.snoc rows i) (Fin.snoc cols rstar)).submatrix
        finSumFinEquiv finSumFinEquiv := by
    ext (a | a) (b | b)
    · have ha : finSumFinEquiv (Sum.inl a) = a.castSucc := Fin.ext rfl
      have hb : finSumFinEquiv (Sum.inl b) = b.castSucc := Fin.ext rfl
      simp [A, ha, hb]
    · fin_cases b
      have ha : finSumFinEquiv (Sum.inl a) = a.castSucc := Fin.ext rfl
      have hb : finSumFinEquiv (Sum.inr 0) = Fin.last k := Fin.ext (by simp)
      simp [B, ha, hb]
    · fin_cases a
      have ha : finSumFinEquiv (Sum.inr 0) = Fin.last k := Fin.ext (by simp)
      have hb : finSumFinEquiv (Sum.inl b) = b.castSucc := Fin.ext rfl
      simp [C, ha, hb]
    · fin_cases a; fin_cases b
      have ha : finSumFinEquiv (Sum.inr 0) = Fin.last k := Fin.ext (by simp)
      simp [D, ha]
  let invD : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (Z i rstar)⁻¹
  let : Invertible D := ⟨invD,
    by
      ext a b; fin_cases a; fin_cases b
      simp [D, invD, Matrix.mul_apply, inv_mul_cancel₀ hZ],
    by
      ext a b; fin_cases a; fin_cases b
      simp [D, invD, Matrix.mul_apply, mul_inv_cancel₀ hZ]⟩
  have hdet := det_fromBlocks₂₂ A B C D
  have hDdet : D.det = Z i rstar := by rw [det_unique]; rfl
  have hinvD : ⅟D = invD := rfl
  have hschur : A - B * ⅟D * C = Matrix.of fun a b ↦
      Z (rows a) (cols b) - Z (rows a) rstar * (Z i rstar)⁻¹ * Z i (cols b) := by
    ext a b
    simp [A, B, C, hinvD, invD, Matrix.mul_apply, mul_assoc]
  rw [hblk, det_submatrix_equiv_self, hDdet, hschur] at hdet
  exact hdet

private lemma cauchonAt_top_isTotallyPositive_of_rowStart {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    (hZ : ((cauchonAt X ((m - 1 - i.val) * n)).submatrix (Fin.castLE i.isLt) id).IsTotallyPositive)
    {s : ℕ} (hs1 : (m - 1 - i.val) * n ≤ s) (hs2 : s ≤ (m - 1 - i.val) * n + n) :
    ((cauchonAt X s).submatrix (Fin.castLE i.isLt.le) id).IsTotallyPositive := by
  rw [isTotallyPositive_iff_hasPosContiguousMinors]
  intro k i₀ j₀ hi hj
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp [det_isEmpty]
  have hn : 0 < n := by omega
  set s₀ := (m - 1 - i.val) * n
  set Z := cauchonAt X s₀
  have hs'_case : ∃ d : ℕ, d < n ∧
      (cauchonAt X s).submatrix (Fin.castLE i.isLt.le) id =
        (cauchonAt X (s₀ + d)).submatrix (Fin.castLE i.isLt.le) id := by
    rcases lt_or_eq_of_le hs2 with hlt | rfl
    · exact ⟨s - s₀, by omega, by rw [Nat.add_sub_of_le hs1]⟩
    · exact ⟨n - 1, by omega, by rw [cauchonAt_rowEnd_eq_pred X i hn]⟩
  obtain ⟨d, hd, hMeq⟩ := hs'_case
  rw [hMeq]
  set M := cauchonAt X (s₀ + d)
  let rows : Fin k → Fin m := fun a ↦ ⟨i₀ + a.val, by omega⟩
  let cols : Fin k → Fin n := fun b ↦ ⟨j₀ + b.val, by omega⟩
  have hrows_lt : ∀ a : Fin k, rows a < i := fun a ↦ by change i₀ + a.val < i.val; omega
  have hrows_mono : StrictMono rows := fun a b hab ↦ by change i₀ + a.val < i₀ + b.val; omega
  have hcols_mono : StrictMono cols := fun a b hab ↦ by change j₀ + a.val < j₀ + b.val; omega
  have hZ_sub_pos : ∀ {r : ℕ} (r' : Fin r → Fin m) (c' : Fin r → Fin n),
      StrictMono r' → StrictMono c' → (∀ a, (r' a).val ≤ i.val) →
      0 < (Z.submatrix r' c').det := by
    intro r r' c' hr' hc' hle
    let r'' : Fin r → Fin (i.val + 1) := fun a ↦ ⟨(r' a).val, by have := hle a; omega⟩
    have hr'' : StrictMono r'' := fun a b hab ↦ hr' hab
    have hsub : Z.submatrix r' c' =
        (Z.submatrix (Fin.castLE i.isLt) id).submatrix r'' c' := by ext a b; rfl
    rw [hsub]
    exact hZ hr'' hc'
  have hZ_row_pos : ∀ t : Fin n, 0 < Z i t := fun t ↦ by
    simpa using hZ.entry_pos ⟨i.val, by omega⟩ t
  have hZ_row_ne : ∀ t : Fin n, Z i t ≠ 0 := fun t ↦ (hZ_row_pos t).ne'
  have hsub_eq : (M.submatrix (Fin.castLE i.isLt.le) id).contiguousSubmatrix k hi hj =
      M.submatrix rows cols := by ext a b; rfl
  rw [hsub_eq]
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · rw [show M = Z from rfl]
    exact hZ_sub_pos rows cols hrows_mono hcols_mono (fun a ↦ (hrows_lt a).le)
  · set p : ℕ := n - d
    have hp1 : 1 ≤ p := by omega
    have hp2 : p < n := by omega
    let pFin : Fin n := ⟨p, hp2⟩
    have hM_lt : ∀ a : Fin k, ∀ {b : Fin k}, (cols b).val < p →
        M (rows a) (cols b) =
          Z (rows a) (cols b) - Z (rows a) pFin * (Z i pFin)⁻¹ * Z i (cols b) := by
      intro a b hb
      let jcur : Fin n := ⟨n - 1 - d, by omega⟩
      have hM_cm : M = cauchonMatrix X i jcur := by
        rw [cauchonMatrix_def, cauchonRevIdx_def]
        have : n - 1 - jcur.val = d := by dsimp [jcur]; omega
        rw [this]
      rw [hM_cm]
      have hle_jcur : cols b ≤ jcur := by
        change j₀ + b.val ≤ n - 1 - d
        change j₀ + b.val < p at hb
        have hp_def : p = n - d := rfl
        omega
      have h := cauchonMatrix_apply_eq_rowStart_sub X i jcur (by dsimp [jcur]; omega)
        (fun t _ ↦ hZ_row_ne t) (hrows_lt a) hle_jcur
      have hp_eq : (⟨jcur.val + 1, by dsimp [jcur]; omega⟩ : Fin n) = pFin :=
        Fin.ext (by dsimp [jcur, pFin]; omega)
      rwa [hp_eq] at h
    have hM_ge : ∀ a : Fin k, ∀ {b : Fin k}, p ≤ (cols b).val → (hbn : (cols b).val + 1 < n) →
        M (rows a) (cols b) =
          Z (rows a) (cols b) -
            Z (rows a) ⟨(cols b).val + 1, hbn⟩ *
              (Z i ⟨(cols b).val + 1, hbn⟩)⁻¹ * Z i (cols b) := by
      intro a b hb hbn
      have hp_def : p = n - d := rfl
      have hb_eq : (cols b).val = j₀ + b.val := rfl
      have h1 : cauchonRevIdx i (cols b) ≤ s₀ + d := by
        rw [cauchonRevIdx_def]; omega
      have h2 : s₀ + d ≤ s₀ + n := by omega
      dsimp [M, Z]
      rw [cauchonAt_apply_eq_cauchonMatrix_of_row_interval X i (rows a) (cols b) h1 h2]
      exact cauchonMatrix_apply_eq_rowStart_sub X i (cols b) hbn (fun t _ ↦ hZ_row_ne t)
        (hrows_lt a) le_rfl
    have hM_last : ∀ a : Fin k, ∀ {b : Fin k}, (cols b).val + 1 = n →
        M (rows a) (cols b) = Z (rows a) (cols b) := by
      intro a b hbn
      have hb_eq : (cols b).val = j₀ + b.val := rfl
      have h1 : cauchonRevIdx i (cols b) ≤ s₀ + d := by
        rw [cauchonRevIdx_def]; omega
      have h2 : s₀ + d ≤ s₀ + n := by omega
      dsimp [M, Z]
      rw [cauchonAt_apply_eq_cauchonMatrix_of_row_interval X i (rows a) (cols b) h1 h2,
        cauchonMatrix_last_col X i hbn]
    by_cases hj_end : j₀ + k = n
    · let T : Matrix (Fin k) (Fin k) ℝ := Z.submatrix rows cols
      let nextCol : Fin k → Fin k := fun b ↦
        if hlast : (cols b).val + 1 = n then b
        else if hp : p ≤ (cols b).val then
          ⟨b.val + 1, by have hbeq : (cols b).val = j₀ + b.val := rfl; omega⟩
        else ⟨p - j₀, by have hbeq : (cols b).val = j₀ + b.val := rfl; omega⟩
      let c : Fin k → ℝ := fun b ↦
        if hlast : (cols b).val + 1 = n then 0
        else if hp : p ≤ (cols b).val then
          -(Z i (cols b) * (Z i ⟨(cols b).val + 1, by have := (cols b).isLt; omega⟩)⁻¹)
        else -(Z i (cols b) * (Z i pFin)⁻¹)
      have hc : ∀ b, c b = 0 ∨ b < nextCol b := fun b ↦ by
        dsimp [c, nextCol]
        split_ifs with hlast hp
        · exact Or.inl rfl
        · exact Or.inr (by change b.val < b.val + 1; omega)
        · exact Or.inr (by
            have : j₀ + b.val < p := not_le.mp hp
            change b.val < p - j₀; omega)
      have hMT : ∀ a b, M (rows a) (cols b) = T a b + c b * T a (nextCol b) := fun a b ↦ by
        dsimp [T, c, nextCol]
        by_cases hlast : (cols b).val + 1 = n
        · simp [hlast, hM_last a hlast]
        · by_cases hp : p ≤ (cols b).val
          · have hlt : (cols b).val + 1 < n := by have := (cols b).isLt; omega
            simp only [hlast, ↓reduceDIte, ↓reduceIte, hp]
            rw [hM_ge a hp hlt]
            change Z (rows a) (cols b) -
                Z (rows a) ⟨(cols b).val + 1, hlt⟩ * (Z i ⟨(cols b).val +
                    1, hlt⟩)⁻¹ * Z i (cols b) =
              Z (rows a) (cols b) +
                -(Z i (cols b) * (Z i ⟨(cols b).val + 1, hlt⟩)⁻¹) *
                  Z (rows a) ⟨j₀ + (b.val + 1), by omega⟩
            have hcol_eq : (⟨j₀ + (b.val + 1), by omega⟩ : Fin n) = ⟨(cols b).val + 1, hlt⟩ :=
              Fin.ext (by change j₀ + (b.val + 1) = (j₀ + b.val) + 1; omega)
            rw [hcol_eq]; ring
          · have hlt : (cols b).val < p := not_le.mp hp
            simp only [hlast, ↓reduceDIte, ↓reduceIte, hp]
            rw [hM_lt a hlt]
            change Z (rows a) (cols b) - Z (rows a) pFin * (Z i pFin)⁻¹ * Z i (cols b) =
              Z (rows a) (cols b) + -(Z i (cols b) * (Z i pFin)⁻¹) *
                Z (rows a) ⟨j₀ + (p - j₀), by omega⟩
            have hcol_eq : (⟨j₀ + (p - j₀), by omega⟩ : Fin n) = pFin := by
              have : j₀ ≤ (cols b).val := Nat.le_add_right _ _
              exact Fin.ext (by dsimp [pFin]; omega)
            rw [hcol_eq]; ring
      rw [det_eq_of_col_shift_lt (M.submatrix rows cols) T nextCol c hc hMT]
      exact hZ_sub_pos rows cols hrows_mono hcols_mono (fun a ↦ (hrows_lt a).le)
    · have hj_lt : j₀ + k < n := by omega
      let rstar : Fin n := ⟨max p (j₀ + k), by omega⟩
      have hcols_lt_rstar : ∀ b : Fin k, cols b < rstar := fun b ↦ by
        change j₀ + b.val < max p (j₀ + k); omega
      let T : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun a b ↦
        Z (rows a) (cols b) - Z (rows a) rstar * (Z i rstar)⁻¹ * Z i (cols b)
      let nextCol : Fin k → Fin k := fun b ↦
        if hp : (cols b).val < p then
          if hjk : j₀ + k ≤ p then b
          else ⟨p - j₀, by have hbeq : (cols b).val = j₀ + b.val := rfl; omega⟩
        else
          if hlast : (cols b).val + 1 = j₀ + k then b
          else ⟨b.val + 1, by have hbeq : (cols b).val = j₀ + b.val := rfl; omega⟩
      let c : Fin k → ℝ := fun b ↦
        if hp : (cols b).val < p then
          if hjk : j₀ + k ≤ p then 0 else -(Z i (cols b) * (Z i pFin)⁻¹)
        else
          if hlast : (cols b).val + 1 = j₀ + k then 0
          else -(Z i (cols b) * (Z i ⟨(cols b).val + 1, by
            have hbeq : (cols b).val = j₀ + b.val := rfl; omega⟩)⁻¹)
      have hc : ∀ b, c b = 0 ∨ b < nextCol b := fun b ↦ by
        dsimp [c, nextCol]
        split_ifs with hp hjk hlast
        · exact Or.inl rfl
        · have : j₀ + b.val < p := hp
          exact Or.inr (by change b.val < p - j₀; omega)
        · exact Or.inl rfl
        · exact Or.inr (by change b.val < b.val + 1; omega)
      have hMT : ∀ a b, M (rows a) (cols b) = T a b + c b * T a (nextCol b) := fun a b ↦ by
        dsimp [T, c, nextCol]
        by_cases hp : (cols b).val < p
        · by_cases hjk : j₀ + k ≤ p
          · simp only [hp, ↓reduceDIte, ↓reduceIte, hjk, zero_mul, add_zero]
            have hr_eq : rstar = pFin := Fin.ext (by dsimp [rstar, pFin]; omega)
            rw [hr_eq, hM_lt a hp]
          · simp only [hp, ↓reduceDIte, ↓reduceIte, hjk]
            rw [hM_lt a hp]
            have hcol_eq : (⟨j₀ + (p - j₀), by omega⟩ : Fin n) = pFin := by
              have : j₀ ≤ (cols b).val := Nat.le_add_right _ _
              exact Fin.ext (by dsimp [pFin]; omega)
            change Z (rows a) (cols b) - Z (rows a) pFin * (Z i pFin)⁻¹ * Z i (cols b) =
              (Z (rows a) (cols b) - Z (rows a) rstar * (Z i rstar)⁻¹ * Z i (cols b)) +
                -(Z i (cols b) * (Z i pFin)⁻¹) *
                  (Z (rows a) (cols ⟨p - j₀, by omega⟩) -
                    Z (rows a) rstar * (Z i rstar)⁻¹ * Z i (cols ⟨p - j₀, by omega⟩))
            have hcb_eq : cols ⟨p - j₀, by omega⟩ = pFin := hcol_eq
            have hZp : Z i pFin ≠ 0 := hZ_row_ne pFin
            rw [hcb_eq]
            field_simp
            ring
        · have hp_ge : p ≤ (cols b).val := not_lt.mp hp
          have hlt_n : (cols b).val + 1 < n := by change j₀ + b.val + 1 < n; omega
          have hM_val := hM_ge a hp_ge hlt_n
          by_cases hlast : (cols b).val + 1 = j₀ + k
          · simp only [hp, ↓reduceDIte, ↓reduceIte, hlast, zero_mul, add_zero]
            have hr_eq : rstar = ⟨(cols b).val + 1, hlt_n⟩ := by
              have : p < j₀ + k := by change p ≤ j₀ + b.val at hp_ge; omega
              exact Fin.ext (by dsimp [rstar]; omega)
            rw [hr_eq, hM_val]
          · simp only [hp, ↓reduceDIte, ↓reduceIte, hlast]
            rw [hM_val]
            have hbeq : (cols b).val = j₀ + b.val := rfl
            have hcb_eq : cols ⟨b.val + 1, by omega⟩ = ⟨(cols b).val + 1, hlt_n⟩ :=
              Fin.ext (by change j₀ + (b.val + 1) = j₀ + b.val + 1; omega)
            have hZc : Z i ⟨(cols b).val + 1, hlt_n⟩ ≠ 0 := hZ_row_ne _
            change Z (rows a) (cols b) -
                Z (rows a) ⟨(cols b).val + 1, hlt_n⟩ * (Z i ⟨(cols b).val + 1, hlt_n⟩)⁻¹ *
                  Z i (cols b) =
              (Z (rows a) (cols b) - Z (rows a) rstar * (Z i rstar)⁻¹ * Z i (cols b)) +
                -(Z i (cols b) * (Z i ⟨(cols b).val + 1, hlt_n⟩)⁻¹) *
                  (Z (rows a) (cols ⟨b.val + 1, by omega⟩) -
                    Z (rows a) rstar * (Z i rstar)⁻¹ * Z i (cols ⟨b.val + 1, by omega⟩))
            rw [hcb_eq]
            field_simp
            ring
      rw [det_eq_of_col_shift_lt (M.submatrix rows cols) T nextCol c hc hMT]
      have hschur := det_submatrix_snoc_eq_mul_schur Z rows cols i rstar (hZ_row_ne rstar)
      have hB_pos : 0 < (Z.submatrix (Fin.snoc rows i) (Fin.snoc cols rstar)).det := by
        refine hZ_sub_pos _ _ (strictMono_snoc hrows_mono hrows_lt)
          (strictMono_snoc hcols_mono hcols_lt_rstar) fun a ↦ ?_
        cases a using Fin.lastCases with
        | last => simp
        | cast a' => simpa using (hrows_lt a').le
      rw [hschur] at hB_pos
      exact pos_of_mul_pos_right hB_pos (hZ_row_pos rstar).le

/-- At the start of row `i` (`s = (m - 1 - i.1) * n`), the top `i.1 + 1` rows of `cauchonAt X s`
form a totally positive matrix whenever `X` is totally positive. -/
theorem IsTotallyPositive.cauchonAt_rowStart_isTotallyPositive {m n : ℕ}
    {X : Matrix (Fin m) (Fin n) ℝ} (hX : X.IsTotallyPositive) (i : Fin m) :
    ((cauchonAt X ((m - 1 - i.val) * n)).submatrix (Fin.castLE i.isLt) id).IsTotallyPositive := by
  have haux : ∀ q : ℕ, ∀ i : Fin m, m - 1 - i.val = q →
      ((cauchonAt X ((m - 1 - i.val) * n)).submatrix (Fin.castLE i.isLt) id).IsTotallyPositive := by
    intro q
    induction q with
    | zero =>
      intro i hq
      have h0 : (m - 1 - i.val) * n = 0 := by rw [hq, Nat.zero_mul]
      rw [h0, cauchonAt_zero]
      exact hX.submatrix (Fin.strictMono_castLE i.isLt) strictMono_id
    | succ q ih =>
      intro i hq
      have hi_lt : i.val + 1 < m := by have := i.isLt; omega
      let iPrev : Fin m := ⟨i.val + 1, hi_lt⟩
      have hqPrev : m - 1 - iPrev.val = q := by dsimp [iPrev]; omega
      have hIH := ih iPrev hqPrev
      have hs1 : (m - 1 - iPrev.val) * n ≤ (m - 1 - i.val) * n := by
        rw [hq, hqPrev]; exact Nat.mul_le_mul_right n (Nat.le_succ q)
      have hs2 : (m - 1 - i.val) * n ≤ (m - 1 - iPrev.val) * n + n := by
        rw [hq, hqPrev, Nat.succ_mul]
      have hstep := cauchonAt_top_isTotallyPositive_of_rowStart X iPrev hIH hs1 hs2
      simpa [iPrev] using hstep
  exact haux (m - 1 - i.val) i rfl

/-- Throughout the processing of row `i` (`(m - 1 - i.1) * n ≤ s ≤ (m - 1 - i.1) * n + n`),
the top `i.1` rows of `cauchonAt X s` form a totally positive matrix whenever `X` is totally
positive. -/
theorem IsTotallyPositive.cauchonAt_top_isTotallyPositive {m n : ℕ}
    {X : Matrix (Fin m) (Fin n) ℝ} (hX : X.IsTotallyPositive) (i : Fin m) {s : ℕ}
    (hs1 : (m - 1 - i.val) * n ≤ s) (hs2 : s ≤ (m - 1 - i.val) * n + n) :
    ((cauchonAt X s).submatrix (Fin.castLE i.isLt.le) id).IsTotallyPositive :=
  cauchonAt_top_isTotallyPositive_of_rowStart X i (hX.cauchonAt_rowStart_isTotallyPositive i)
    hs1 hs2

/-- **Adm–Garloff Partial Total Positivity Theorem (2014)**: if `X` is totally positive, then at
every pivot `(i, j)` of Cauchon's deleting derivations algorithm, every minor of
`cauchonMatrix X i j` using rows `< i`, or row `i` only with columns `≤ j`, has strictly positive
determinant. -/
theorem IsTotallyPositive.cauchonMatrix_partialTP {m n r : ℕ}
    {X : Matrix (Fin m) (Fin n) ℝ} (hX : X.IsTotallyPositive) (i : Fin m) (j : Fin n)
    {rows : Fin r → Fin m} {cols : Fin r → Fin n} (hrows : StrictMono rows)
    (hcols : StrictMono cols)
    (hcond : ∀ a b, (rows a).val < i.val ∨ ((rows a).val = i.val ∧ (cols b).val ≤ j.val)) :
    0 < ((cauchonMatrix X i j).submatrix rows cols).det := by
  cases r with
  | zero => simp [det_isEmpty]
  | succ r' =>
    let aLast : Fin (r' + 1) := Fin.last r'
    have hZ_tp := hX.cauchonAt_rowStart_isTotallyPositive i
    set Z := cauchonAt X ((m - 1 - i.val) * n)
    have hZ_sub : ∀ (h_le : ∀ a, (rows a).val ≤ i.val), 0 < (Z.submatrix rows cols).det := by
      intro h_le
      let rows' : Fin (r' + 1) → Fin (i.val + 1) := fun a ↦ ⟨(rows a).val, by have := h_le a; omega⟩
      have hsub : Z.submatrix rows cols =
          (Z.submatrix (Fin.castLE i.isLt) id).submatrix rows' cols := by ext a b; rfl
      rw [hsub]
      exact hZ_tp (fun a b hab ↦ hrows hab) hcols
    rcases hcond aLast 0 with hlt | ⟨heq, -⟩
    · have hall : ∀ a : Fin (r' + 1), (rows a).val < i.val := fun a ↦
        lt_of_le_of_lt (hrows.monotone (Fin.le_last a)) hlt
      let rows' : Fin (r' + 1) → Fin i.val := fun a ↦ ⟨(rows a).val, hall a⟩
      have htop := hX.cauchonAt_top_isTotallyPositive i (cauchonRevIdx_rowStart_le i j)
        (cauchonRevIdx_lt_rowEnd i j).le
      have hsub : (cauchonMatrix X i j).submatrix rows cols =
          ((cauchonAt X (cauchonRevIdx i j)).submatrix (Fin.castLE i.isLt.le) id).submatrix
            rows' cols := by ext a b; rfl
      rw [hsub]
      exact htop (fun a b hab ↦ hrows hab) hcols
    · have hcols_le : ∀ b : Fin (r' + 1), (cols b).val ≤ j.val := fun b ↦ by
        rcases hcond aLast b with hlt | ⟨-, hle⟩
        · exact absurd hlt (by omega)
        · exact hle
      have hrows_le : ∀ a : Fin (r' + 1), (rows a).val ≤ i.val := fun a ↦ by
        have := hrows.monotone (Fin.le_last a)
        exact le_trans this heq.le
      by_cases hj_last : j.val + 1 = n
      · rw [cauchonMatrix_last_col X i hj_last]
        exact hZ_sub hrows_le
      · have hj_lt : j.val + 1 < n := by have := j.isLt; omega
        have hZ_ne : ∀ t : Fin n, Z i t ≠ 0 := fun t ↦ by
          have := hZ_tp.entry_pos ⟨i.val, by omega⟩ t
          exact (by simpa [Z] using this.ne')
        let coeff : Fin (r' + 1) → ℝ := fun a ↦
          if a = aLast then 0
          else -(Z (rows a) ⟨j.val + 1, hj_lt⟩ * (Z i ⟨j.val + 1, hj_lt⟩)⁻¹)
        have hdet_eq : ((cauchonMatrix X i j).submatrix rows cols).det =
            (Z.submatrix rows cols).det := by
          refine det_eq_of_forall_row_eq_smul_add_const coeff aLast (by simp [coeff]) fun a b ↦ ?_
          simp only [submatrix_apply, coeff]
          split_ifs with ha
          · rw [ha, zero_mul, add_zero]
            have hrow_eq : rows aLast = i := Fin.ext heq
            rw [hrow_eq]
            exact cauchonAt_apply_eq_of_rowStart_le X (cols b) le_rfl
              (cauchonRevIdx_rowStart_le i j)
          · have hlt_a : rows a < i := by
              have : a < aLast := lt_of_le_of_ne (Fin.le_last a) ha
              have := hrows this
              change (rows a).val < i.val; rw [← heq]; exact this
            have htele := cauchonMatrix_apply_eq_rowStart_sub X i j hj_lt (fun t _ ↦ hZ_ne t)
              hlt_a (hcols_le b)
            have hrow_eq : rows aLast = i := Fin.ext heq
            rw [hrow_eq, htele]
            ring
        rw [hdet_eq]
        exact hZ_sub hrows_le

/-- Every entry at every step `s` of Cauchon's algorithm on a totally positive matrix is strictly
positive. -/
theorem IsTotallyPositive.cauchonAt_entry_pos {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : X.IsTotallyPositive) (s : ℕ) (k : Fin m) (l : Fin n) :
    0 < cauchonAt X s k l := by
  have hn : 0 < n := l.pos
  by_cases hs : s < (m - 1 - k.val) * n
  · have hs_div : s / n < m - 1 - k.val := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hq_lt : s / n < m :=
      lt_of_lt_of_le (lt_of_lt_of_le hs_div (Nat.sub_le _ _)) (Nat.sub_le _ _)
    have hq_le : s / n ≤ m - 1 := Nat.le_pred_of_lt hq_lt
    let i : Fin m := ⟨m - 1 - s / n,
      lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.zero_lt_of_lt hq_lt) zero_lt_one)⟩
    have hi_sub : m - 1 - i.val = s / n := Nat.sub_sub_self hq_le
    have hs1 : (m - 1 - i.val) * n ≤ s := by
      rw [hi_sub]; exact Nat.div_mul_le_self s n
    have hs2 : s ≤ (m - 1 - i.val) * n + n := by
      rw [hi_sub]
      have hdm := Nat.div_add_mod s n
      rw [Nat.mul_comm] at hdm
      have := Nat.mod_lt s hn
      omega
    have htop := hX.cauchonAt_top_isTotallyPositive i hs1 hs2
    have hki : k.val < i.val := by dsimp [i]; omega
    simpa using htop.entry_pos ⟨k.val, hki⟩ l
  · have hrow := hX.cauchonAt_rowStart_isTotallyPositive k
    have hs_ge : (m - 1 - k.val) * n ≤ s := not_lt.mp hs
    have h1 := cauchonAt_apply_eq_cauchonOutput_of_row_le X l (i := k) le_rfl hs_ge
    have h2 := cauchonAt_apply_eq_cauchonOutput_of_row_le X l (i := k) le_rfl le_rfl
    rw [h1, ← h2]
    simpa using hrow.entry_pos ⟨k.val, by omega⟩ l

/-- Every entry of every intermediate matrix `cauchonMatrix X i j` on a totally positive matrix `X`
is strictly positive. -/
theorem IsTotallyPositive.cauchonMatrix_entry_pos {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : X.IsTotallyPositive) (i : Fin m) (j : Fin n) (k : Fin m) (l : Fin n) :
    0 < cauchonMatrix X i j k l :=
  hX.cauchonAt_entry_pos (cauchonRevIdx i j) k l

/-- Every entry of the final Cauchon output `cauchonOutput X` of a totally positive matrix `X`
is strictly positive. -/
theorem IsTotallyPositive.cauchonOutput_entry_pos {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : X.IsTotallyPositive) (k : Fin m) (l : Fin n) :
    0 < cauchonOutput X k l :=
  hX.cauchonAt_entry_pos (m * n) k l

private lemma isTotallyPositive_of_isEmpty {m n : ℕ} (hmn : m = 0 ∨ n = 0)
    (X : Matrix (Fin m) (Fin n) ℝ) : X.IsTotallyPositive := by
  intro k rows cols _ _
  rcases hmn with rfl | rfl
  · have hk : k = 0 := by
      by_contra hk0
      exact Fin.elim0 (rows ⟨0, Nat.pos_of_ne_zero hk0⟩)
    subst hk; simp [det_isEmpty]
  · have hk : k = 0 := by
      by_contra hk0
      exact Fin.elim0 (cols ⟨0, Nat.pos_of_ne_zero hk0⟩)
    subst hk; simp [det_isEmpty]

private lemma rowStart_isTotallyPositive_of_forall_cauchonOutput_pos {m n : ℕ}
    {X : Matrix (Fin m) (Fin n) ℝ} (hT : ∀ i j, 0 < cauchonOutput X i j) (i : Fin m) :
    ((cauchonAt X ((m - 1 - i.val) * n)).submatrix (Fin.castLE i.isLt) id).IsTotallyPositive := by
  have haux : ∀ d : ℕ, (hd : d < m) →
      ((cauchonAt X ((m - 1 - d) * n)).submatrix (Fin.castLE hd) id).IsTotallyPositive := by
    intro d
    induction d with
    | zero =>
      intro hd
      rw [isTotallyPositive_iff_hasPosContiguousMinors]
      intro k i₀ j₀ hi hj
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp [det_isEmpty]
      have hk1 : k = 1 := by omega
      have hi0 : i₀ = 0 := by omega
      subst hk1; subst hi0
      rw [contiguousSubmatrix_def, det_fin_one]
      simp only [submatrix_apply, id_eq]
      have hpos := hT ⟨0, hd⟩ ⟨j₀ + 0, by omega⟩
      have heq := cauchonAt_apply_eq_cauchonOutput_of_row_le X ⟨j₀ + 0, by omega⟩
        (i := ⟨0, hd⟩) (k := ⟨0, hd⟩) le_rfl le_rfl
      change 0 < X.cauchonAt ((m - 1 - 0) * n) (Fin.castLE hd 0) ⟨j₀ + 0, by omega⟩
      rw [show (Fin.castLE hd 0 : Fin m) = ⟨0, hd⟩ from rfl, heq]
      exact hpos
    | succ d ih =>
      intro hd
      have hIH := ih (by omega)
      set iBot : Fin m := ⟨d + 1, hd⟩
      set s₀ := (m - 1 - (d + 1)) * n
      set Z := cauchonAt X s₀
      set M := cauchonAt X (s₀ + n)
      have hMeq : M = cauchonAt X ((m - 1 - d) * n) := by
        dsimp [M, s₀]
        have heq : (m - 1 - (d + 1)) * n + n = (m - 1 - d) * n := by
          calc (m - 1 - (d + 1)) * n + n = (m - 1 - (d + 1) + 1) * n := by ring
            _ = (m - 1 - d) * n := by congr 1; omega
        rw [heq]
      have hZ_row_pos : ∀ t : Fin n, 0 < Z iBot t := fun t ↦ by
        have heq := cauchonAt_apply_eq_cauchonOutput_of_row_le X t (i := iBot) (k := iBot)
          le_rfl le_rfl
        simpa [Z, s₀, iBot, heq] using hT iBot t
      have hZ_row_ne : ∀ t : Fin n, Z iBot t ≠ 0 := fun t ↦ (hZ_row_pos t).ne'
      have hM_tp : (M.submatrix (Fin.castLE (by omega : d + 1 ≤ m)) id).IsTotallyPositive := by
        simpa [hMeq] using hIH
      rw [isTotallyPositive_iff_hasPosContiguousMinors]
      intro k i₀ j₀ hi hj
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp [det_isEmpty]
      obtain ⟨r', rfl⟩ : ∃ r', k = r' + 1 := ⟨k - 1, by omega⟩
      let rows : Fin (r' + 1) → Fin m := fun a ↦ ⟨i₀ + a.val, by omega⟩
      let cols : Fin (r' + 1) → Fin n := fun b ↦ ⟨j₀ + b.val, by omega⟩
      have hsub_eq : (Z.submatrix (Fin.castLE hd) id).contiguousSubmatrix (r' + 1) hi hj =
          Z.submatrix rows cols := by ext a b; rfl
      rw [hsub_eq]
      let nextCol : Fin (r' + 1) → Fin (r' + 1) := fun b ↦
        if hlast : b.val < r' then ⟨b.val + 1, by omega⟩ else b
      let c : Fin (r' + 1) → ℝ := fun b ↦
        if hlast : b.val < r' then
          -(Z iBot (cols b) * (Z iBot ⟨(cols b).val + 1, by change j₀ + b.val + 1 < n; omega⟩)⁻¹)
        else 0
      have hc : ∀ b, c b = 0 ∨ b < nextCol b := fun b ↦ by
        dsimp [c, nextCol]
        split_ifs with hlast
        · exact Or.inr (by change b.val < b.val + 1; omega)
        · exact Or.inl rfl
      let N : Matrix (Fin (r' + 1)) (Fin (r' + 1)) ℝ := Matrix.of fun a b ↦
        (Z.submatrix rows cols) a b + c b * (Z.submatrix rows cols) a (nextCol b)
      have hN_det : N.det = (Z.submatrix rows cols).det :=
        det_eq_of_col_shift_lt N (Z.submatrix rows cols) nextCol c hc fun _ _ ↦ rfl
      rw [← hN_det]
      have hN_col_lt : ∀ {a b : Fin (r' + 1)}, (rows a).val < iBot.val → b.val < r' →
          N a b = M (rows a) (cols b) := by
        intro a b ha hb
        have hlt_n : (cols b).val + 1 < n := by change j₀ + b.val + 1 < n; omega
        have hcol_eq : cols ⟨b.val + 1, by omega⟩ = ⟨(cols b).val + 1, hlt_n⟩ :=
          Fin.ext (by change j₀ + (b.val + 1) = j₀ + b.val + 1; omega)
        have hsub := cauchonAt_rowEnd_apply_eq_rowStart_sub X iBot hZ_row_ne ha hlt_n
        dsimp [N, c, nextCol]
        simp only [hb, ↓reduceDIte, hcol_eq]
        change Z (rows a) (cols b) + -(Z iBot (cols b) * (Z iBot ⟨(cols b).val + 1, hlt_n⟩)⁻¹) *
          Z (rows a) ⟨(cols b).val + 1, hlt_n⟩ = M (rows a) (cols b)
        rw [show M (rows a) (cols b) = Z (rows a) (cols b) -
            Z (rows a) ⟨(cols b).val + 1, hlt_n⟩ * (Z iBot ⟨(cols b).val + 1, hlt_n⟩)⁻¹ *
              Z iBot (cols b) from hsub]
        ring
      by_cases hbot : i₀ + (r' + 1) = d + 2
      · rw [det_succ_row N (Fin.last r')]
        have hlast_zero : ∀ b : Fin (r' + 1), b ≠ Fin.last r' → N (Fin.last r') b = 0 := by
          intro b hb
          have hblt : b.val < r' := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp b.isLt) fun h ↦
            hb (Fin.ext h)
          have hlt_n : (cols b).val + 1 < n := by change j₀ + b.val + 1 < n; omega
          have hcol_eq : cols ⟨b.val + 1, by omega⟩ = ⟨(cols b).val + 1, hlt_n⟩ :=
            Fin.ext (by change j₀ + (b.val + 1) = j₀ + b.val + 1; omega)
          have hrow_last : rows (Fin.last r') = iBot :=
            Fin.ext (by change i₀ + r' = d + 1; omega)
          have hZne : Z iBot ⟨(cols b).val + 1, hlt_n⟩ ≠ 0 := hZ_row_ne _
          dsimp [N, c, nextCol]
          simp only [hblt, ↓reduceDIte, hrow_last, hcol_eq]
          change Z iBot (cols b) + -(Z iBot (cols b) * (Z iBot ⟨(cols b).val + 1, hlt_n⟩)⁻¹) *
            Z iBot ⟨(cols b).val + 1, hlt_n⟩ = 0
          field_simp
          ring
        rw [Finset.sum_eq_single (Fin.last r')]
        · have hsign : (-1 : ℝ) ^ ((Fin.last r' : ℕ) + (Fin.last r' : ℕ)) = 1 := by
            rw [← two_mul, pow_mul, neg_one_sq, one_pow]
          have hN_last : N (Fin.last r') (Fin.last r') = Z iBot (cols (Fin.last r')) := by
            have hrow_last : rows (Fin.last r') = iBot :=
              Fin.ext (by change i₀ + r' = d + 1; omega)
            dsimp [N, c, nextCol]
            simp [hrow_last]
          have hsub_M : (N.submatrix (Fin.last r').succAbove (Fin.last r').succAbove).det =
              (M.submatrix (rows ∘ Fin.castSucc) (cols ∘ Fin.castSucc)).det := by
            congr 1
            ext a b
            have ha : (rows a.castSucc).val < iBot.val := by change i₀ + a.val < d + 1; omega
            have hb : b.castSucc.val < r' := by simp
            simpa [Fin.succAbove_last] using hN_col_lt ha hb
          rw [hsign, one_mul, hN_last, hsub_M]
          have hM_minor : 0 < (M.submatrix (rows ∘ Fin.castSucc) (cols ∘ Fin.castSucc)).det := by
            let r'' : Fin r' → Fin (d + 1) := fun a ↦ ⟨(rows a.castSucc).val, by
              change i₀ + a.val < d + 1; omega⟩
            have hsub2 : M.submatrix (rows ∘ Fin.castSucc) (cols ∘ Fin.castSucc) =
                (M.submatrix (Fin.castLE (by omega : d + 1 ≤ m)) id).submatrix r''
                  (cols ∘ Fin.castSucc) := by ext a b; rfl
            rw [hsub2]
            exact hM_tp
              (fun a b hab ↦ Fin.lt_def.mpr (by
                change i₀ + a.val < i₀ + b.val; have : a.val < b.val := hab; omega))
              (fun a b hab ↦ Fin.lt_def.mpr (by
                change j₀ + a.val < j₀ + b.val; have : a.val < b.val := hab; omega))
          exact mul_pos (hZ_row_pos _) hM_minor
        · intro b _ hb; simp [hlast_zero b hb]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · have hrows_lt : ∀ a : Fin (r' + 1), (rows a).val < iBot.val := fun a ↦ by
          change i₀ + a.val < d + 1; omega
        rw [det_succ_column N (Fin.last r')]
        have hN_last : ∀ a : Fin (r' + 1), N a (Fin.last r') =
            ∑ t ∈ Finset.Ici (cols (Fin.last r')),
              (Z iBot (cols (Fin.last r')) * (Z iBot t)⁻¹) * M (rows a) t := by
          intro a
          have hexp := rowStart_apply_eq_sum_rowEnd X iBot hZ_row_ne (hrows_lt a)
            (cols (Fin.last r'))
          dsimp [N, c, nextCol]
          simp only [lt_irrefl, ↓reduceDIte]
          simpa [Z, M] using hexp
        simp_rw [hN_last, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        have hcols_base : cols (Fin.last r') ∈ Finset.Ici (cols (Fin.last r')) :=
          Finset.mem_Ici.mpr le_rfl
        refine Finset.sum_pos (fun t ht ↦ ?_) ⟨cols (Fin.last r'), hcols_base⟩
        have hcoeff_pos : 0 < Z iBot (cols (Fin.last r')) * (Z iBot t)⁻¹ :=
          mul_pos (hZ_row_pos _) (inv_pos.mpr (hZ_row_pos t))
        let cols_t : Fin (r' + 1) → Fin n := Function.update cols (Fin.last r') t
        have hcols_t_mono : StrictMono cols_t := fun a b hab ↦ by
          have ht_mem : cols (Fin.last r') ≤ t := Finset.mem_Ici.mp ht
          have ht_ge : (cols (Fin.last r')).val ≤ t.val := ht_mem
          cases b using Fin.lastCases with
          | last =>
            cases a using Fin.lastCases with
            | last => exact (lt_irrefl _ hab).elim
            | cast a' =>
              have hlt : cols a'.castSucc < cols (Fin.last r') := by
                change j₀ + a'.val < j₀ + r'; omega
              simpa [cols_t, Function.update_apply, a'.castSucc_lt_last.ne] using
                lt_of_lt_of_le hlt ht_ge
          | cast b' =>
            cases a using Fin.lastCases with
            | last => have : r' < b'.val := hab; omega
            | cast a' =>
              simpa [cols_t, Function.update_apply, a'.castSucc_lt_last.ne,
                b'.castSucc_lt_last.ne] using Fin.lt_def.mpr (by
                  change j₀ + a'.val < j₀ + b'.val; have : a'.val < b'.val := hab; omega)
        have hM_minor_pos : 0 < (M.submatrix rows cols_t).det := by
          let r'' : Fin (r' + 1) → Fin (d + 1) := fun a ↦ ⟨(rows a).val, hrows_lt a⟩
          have hsub2 : M.submatrix rows cols_t =
              (M.submatrix (Fin.castLE (by omega : d + 1 ≤ m)) id).submatrix r'' cols_t := by
            ext a b; rfl
          rw [hsub2]
          exact hM_tp (fun a b hab ↦ Fin.lt_def.mpr (by
            change i₀ + a.val < i₀ + b.val; have : a.val < b.val := hab; omega)) hcols_t_mono
        have hsum_det :
            ∑ a : Fin (r' + 1),
              (-1 : ℝ) ^ (a + Fin.last r' : ℕ) *
                (Z iBot (cols (Fin.last r')) * (Z iBot t)⁻¹ * M (rows a) t) *
                (N.submatrix a.succAbove (Fin.last r').succAbove).det =
              Z iBot (cols (Fin.last r')) * (Z iBot t)⁻¹ * (M.submatrix rows cols_t).det := by
          rw [det_succ_column (M.submatrix rows cols_t) (Fin.last r'), Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hsub_eq2 : N.submatrix a.succAbove (Fin.last r').succAbove =
              (M.submatrix rows cols_t).submatrix a.succAbove (Fin.last r').succAbove := by
            ext u v
            have hv_ne : (Fin.last r').succAbove v ≠ Fin.last r' := Fin.succAbove_ne _ _
            have hv_lt : ((Fin.last r').succAbove v).val < r' :=
              lt_of_le_of_ne (Fin.le_last _) (Fin.val_ne_of_ne hv_ne)
            simp only [submatrix_apply, cols_t, Function.update_apply, hv_ne, ↓reduceIte]
            exact hN_col_lt (hrows_lt (a.succAbove u)) hv_lt
          have hct_last : cols_t (Fin.last r') = t := Function.update_self _ _ _
          simp only [submatrix_apply, hct_last, hsub_eq2]
          ring
        rw [hsum_det]
        exact mul_pos hcoeff_pos hM_minor_pos
  exact haux i.val i.isLt

/-- If every entry of `cauchonOutput X` is strictly positive, then `X` is totally positive. -/
theorem isTotallyPositive_of_forall_cauchonOutput_pos {m n : ℕ}
    {X : Matrix (Fin m) (Fin n) ℝ} (hT : ∀ i j, 0 < cauchonOutput X i j) :
    X.IsTotallyPositive := by
  by_cases hm : m = 0
  · exact isTotallyPositive_of_isEmpty (Or.inl hm) X
  by_cases hn : n = 0
  · exact isTotallyPositive_of_isEmpty (Or.inr hn) X
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  let iLast : Fin m := ⟨m - 1, by omega⟩
  have hrow := rowStart_isTotallyPositive_of_forall_cauchonOutput_pos hT iLast
  have hs0 : (m - 1 - iLast.val) * n = 0 := by dsimp [iLast]; simp
  rw [hs0, cauchonAt_zero] at hrow
  have hsub : X = (X.submatrix (Fin.castLE iLast.isLt) id).submatrix
      (fun a : Fin m ↦ ⟨a.val, by dsimp [iLast]; omega⟩) id := by ext a b; rfl
  rw [hsub]
  exact hrow.submatrix (fun a b hab ↦ hab) strictMono_id

/-- **Cauchon total positivity characterization**: a real `m × n` matrix `X` is totally positive
if and only if every entry of its Cauchon output `cauchonOutput X` is strictly positive. -/
theorem isTotallyPositive_iff_forall_cauchonOutput_pos {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) :
    X.IsTotallyPositive ↔ ∀ i j, 0 < cauchonOutput X i j :=
  ⟨fun h ↦ h.cauchonOutput_entry_pos, isTotallyPositive_of_forall_cauchonOutput_pos⟩

/-- Cauchon's deleting derivations algorithm `cauchonOutput` restricts to a bijection from
totally positive `m × n` real matrices onto entrywise strictly positive `m × n` real matrices. -/
theorem cauchonOutput_bijOn_pos (m n : ℕ) :
    Set.BijOn (cauchonOutput (m := m) (n := n) (R := ℝ))
      {X : Matrix (Fin m) (Fin n) ℝ | X.IsTotallyPositive}
      {T : Matrix (Fin m) (Fin n) ℝ | ∀ i j, 0 < T i j} := by
  refine ⟨fun X hX ↦ hX.cauchonOutput_entry_pos, cauchonOutput_injective.injOn, fun T hT ↦ ?_⟩
  refine ⟨cauchonInverse T, ?_, cauchonOutput_cauchonInverse T⟩
  exact isTotallyPositive_of_forall_cauchonOutput_pos (by simpa using hT)

end AdmGarloff

/-! ### 2. Concrete `Fin 2` benchmark witness -/

section Witness

/-- Concrete `Fin 2` benchmark showing `X = [[3, 2], [2, 2]]` is totally positive, its Cauchon
output `cauchonOutput X = [[1, 2], [2, 2]]` is entrywise strictly positive, yet `cauchonOutput X`
itself is not totally positive (`det = -2 < 0`). -/
theorem cauchonOutput_finTwo_witness :
    ∃ X : Matrix (Fin 2) (Fin 2) ℝ,
      X.IsTotallyPositive ∧
      (∀ i j, 0 < cauchonOutput X i j) ∧
      ¬ (cauchonOutput X).IsTotallyPositive := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 3 | 0, 1 => 2
    | 1, 0 => 2 | _, _ => 2
  have hTP : X.IsTotallyPositive := by
    rw [isTotallyPositive_iff_hasPosContiguousMinors]
    intro k i₀ j₀ hi hj
    have hk_le : k ≤ 2 := by omega
    interval_cases k
    · simp [det_isEmpty]
    · rw [contiguousSubmatrix_def, det_fin_one]
      have : i₀ < 2 := by omega
      have : j₀ < 2 := by omega
      interval_cases i₀ <;> interval_cases j₀ <;> norm_num [X]
    · have hi0 : i₀ = 0 := by omega
      have hj0 : j₀ = 0 := by omega
      subst hi0; subst hj0
      rw [contiguousSubmatrix_def, det_fin_two]
      norm_num [X]
  have hT_eq : cauchonOutput X = Matrix.of fun i j ↦
      match i.val, j.val with
      | 0, 0 => (1 : ℝ) | 0, 1 => 2
      | 1, 0 => 2 | _, _ => 2 := by
    rw [cauchonOutput_def, show (2 * 2 : ℕ) = 4 from rfl]
    rw [cauchonAt_succ_of_lt _ (by decide), cauchonAt_succ_of_lt _ (by decide),
      cauchonAt_succ_of_lt _ (by decide), cauchonAt_succ_of_lt _ (by decide), cauchonAt_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X]; norm_num
  refine ⟨X, hTP, hTP.cauchonOutput_entry_pos, fun hT_tp ↦ ?_⟩
  have hdet_pos := hT_tp.det_pos
  have hdet_neg : (cauchonOutput X).det = -2 := by
    rw [hT_eq, det_fin_two]; norm_num
  linarith

end Witness

end Matrix
