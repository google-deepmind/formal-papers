module

public import PaperLib.LinearAlgebra.QuadraticForm.DyadicIntercalate

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Diagonal Normalization and Single-Coset Block Alignment for `10 × 10` Intercalate Matrices

This module establishes the first half of the unconditional dyadic embedding theorem for `10 × 10`
intercalate matrices over `Fin 16`:

1. **Seven-zero diagonal and `4 × 4` quaternion normalization**
   (`Matrix.exists_quat_seven_zeros_fin16`): every `10 × 10` intercalate matrix over `Fin 16` can
   be normalized up to row/column permutations and a permutation of `Fin 16` so that its first `7`
   diagonal entries equal `0` (`100 > 16 × 6`) and its upper-left `4 × 4` block equals bitwise XOR
   `(s, t) ↦ s ^^^ t` (`42 > 15 × 2`).
2. **Single-coset octonion-subblock completion** (`Matrix.dyadic_of_single_coset_fin16`): whenever
   rows `4`, `5`, and `6` share the same `4`-color image across columns `{0, 1, 2, 3}`, the upper
   `7 × 7` block embeds into `(Fin 8, ^^^)` and forces the entire `10 × 10` matrix to equal
   `Matrix.dyadicIntercalateMatrix u v` up to a permutation of `Fin 16`.

## Main declarations

* `Matrix.perm_fin16_block`: extends an injective map `g : Fin m → Fin 16` landing in `{base..15}`
  to a permutation of `Fin 16` fixing `{0..base - 1}` pointwise.
* `Matrix.exists_quat_seven_zeros_fin16`: normalizes any `10 × 10` intercalate matrix over `Fin 16`
  to have `7` diagonal zeros and the `4 × 4` Klein four-group in its upper-left corner.
* `Matrix.dyadic_of_single_coset_fin16`: resolves the single-coset branch where rows `4, 5, 6`
  realize the same `4`-subset on columns `0..3`.

## References

* Jun Zhu, *On a Conjecture of D. B. Shapiro*, arXiv:2606.10391 (2026) (source licensed under
  CC0 1.0).
-/

public section

namespace Matrix

/-! ### Block relabeling and `7`-zero quaternion corner normalization -/

section BlockAlignment

private lemma xor_inj_left' {a b c : ℕ} (h : a ^^^ b = a ^^^ c) : b = c := by
  have h' := congrArg (a ^^^ ·) h
  simpa [← Nat.xor_assoc] using h'

private lemma xor_inj_right' {a b c : ℕ} (h : a ^^^ c = b ^^^ c) : a = b := by
  have h' := congrArg (· ^^^ c) h
  simpa [Nat.xor_assoc] using h'

private lemma extend_inj_to_perm {m n : ℕ} (hmn : m ≤ n) {f : Fin m → Fin n}
    (hf : Function.Injective f) :
    ∃ p : Equiv.Perm (Fin n),
      ∀ k : Fin m, p ⟨k.val, Nat.lt_of_lt_of_le k.isLt hmn⟩ = f k := by
  let S : Finset (Fin n) := (Finset.univ : Finset (Fin n)) \ Finset.univ.image f
  have hS_card : S.card = n - m := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Finset.univ.image f))
    dsimp only [S]
    simp only [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin] at h1
    omega
  let e : S ≃ Fin S.card := S.equivFin
  let g : Fin n → Fin n := fun i ↦
    if h : i.val < m then f ⟨i.val, h⟩
    else (e.symm ⟨i.val - m, by omega⟩).val
  have hg_inj : Function.Injective g := by
    intro i₁ i₂ heq
    dsimp only [g] at heq
    by_cases h₁ : i₁.val < m <;> by_cases h₂ : i₂.val < m <;>
      simp only [h₁, h₂, ↓reduceDIte] at heq
    · have hk := hf heq
      exact Fin.ext (by simpa using congrArg Fin.val hk)
    · exfalso
      have hmem := (e.symm ⟨i₂.val - m, by omega⟩).property
      rw [← heq] at hmem
      exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · exfalso
      have hmem := (e.symm ⟨i₁.val - m, by omega⟩).property
      rw [heq] at hmem
      exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · have hsub : e.symm ⟨i₁.val - m, by omega⟩ = e.symm ⟨i₂.val - m, by omega⟩ :=
        Subtype.ext heq
      have hfin := e.symm.injective hsub
      have hv : i₁.val - m = i₂.val - m := by simpa using congrArg Fin.val hfin
      exact Fin.ext (by omega)
  let p : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  refine ⟨p, fun k ↦ ?_⟩
  change g ⟨k.val, Nat.lt_of_lt_of_le k.isLt hmn⟩ = f k
  simp [g, k.isLt]

/-- Any injective map `g : Fin m → Fin 16` whose values all satisfy `base ≤ (g t).val` extends to a
permutation of `Fin 16` fixing `{c | c.val < base}` pointwise and mapping `g t` to `base + t.val`.
-/
theorem perm_fin16_block (base m : ℕ) (hbm : base + m ≤ 16)
    (g : Fin m → Fin 16) (hg_inj : Function.Injective g)
    (hg_ge : ∀ t : Fin m, base ≤ (g t).val) :
    ∃ σ : Equiv.Perm (Fin 16),
      (∀ c : Fin 16, c.val < base → σ c = c) ∧
      (∀ t : Fin m, σ (g t) = ⟨base + t.val, by omega⟩) := by
  let f : Fin (base + m) → Fin 16 := fun k ↦
    if hk : k.val < base then ⟨k.val, by omega⟩
    else g ⟨k.val - base, by omega⟩
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ heq
    dsimp only [f] at heq
    by_cases h₁ : k₁.val < base <;> by_cases h₂ : k₂.val < base <;>
      simp only [h₁, h₂, ↓reduceDIte] at heq
    · exact Fin.ext (by simpa using congrArg Fin.val heq)
    · exfalso
      have hv : k₁.val = (g ⟨k₂.val - base, by omega⟩).val := by simpa using congrArg Fin.val heq
      have hge := hg_ge ⟨k₂.val - base, by omega⟩
      omega
    · exfalso
      have hv : (g ⟨k₁.val - base, by omega⟩).val = k₂.val := by simpa using congrArg Fin.val heq
      have hge := hg_ge ⟨k₁.val - base, by omega⟩
      omega
    · have hgt := hg_inj heq
      have hv : k₁.val - base = k₂.val - base := by simpa using congrArg Fin.val hgt
      exact Fin.ext (by omega)
  obtain ⟨p, hp⟩ := extend_inj_to_perm hbm hf_inj
  refine ⟨p.symm, fun c hc ↦ ?_, fun t ↦ ?_⟩
  · apply p.injective
    rw [p.apply_symm_apply]
    have hp_c := hp ⟨c.val, by omega⟩
    have hc_eq : (⟨c.val, Nat.lt_of_lt_of_le (by omega) hbm⟩ : Fin 16) = c := Fin.ext rfl
    rw [hc_eq] at hp_c
    rw [hp_c]
    simp [f, hc]
  · apply p.injective
    rw [p.apply_symm_apply]
    have hp_t := hp ⟨base + t.val, by have := t.isLt; omega⟩
    dsimp only at hp_t
    rw [hp_t]
    dsimp only [f]
    have hnot : ¬ (base + t.val < base) := by omega
    simp only [hnot, ↓reduceDIte]
    congr 1
    ext
    change t.val = base + t.val - base
    omega

private lemma exists_seven_zeros_fin16 (N : Matrix (Fin 10) (Fin 10) (Fin 16))
    (hN : N.IsIntercalate) :
    ∃ (p q : Equiv.Perm (Fin 10)) (σ : Equiv.Perm (Fin 16)),
      ∀ a : Fin 10, a.val < 7 → σ (N (p a) (q a)) = 0 := by
  let fib : Fin 16 → Finset (Fin 10 × Fin 10) := fun c ↦
    Finset.univ.filter fun ij : Fin 10 × Fin 10 ↦ N ij.1 ij.2 = c
  have hex_c0 : ∃ c₀ : Fin 16, 7 ≤ (fib c₀).card := by
    by_contra hall
    push Not at hall
    have hsum : ∑ c : Fin 16, (fib c).card = (Finset.univ : Finset (Fin 10 × Fin 10)).card := by
      simpa [fib] using
        (Finset.card_eq_sum_card_fiberwise (f := fun ij : Fin 10 × Fin 10 ↦ N ij.1 ij.2)
          (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
    have hle : ∑ c : Fin 16, (fib c).card ≤ ∑ _c : Fin 16, 6 :=
      Finset.sum_le_sum fun c _ ↦ Nat.lt_succ_iff.mp (hall c)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      smul_eq_mul] at hsum hle
    omega
  obtain ⟨c₀, hc₀⟩ := hex_c0
  obtain ⟨F₇, hF₇_sub, hF₇_card⟩ := Finset.exists_subset_card_eq hc₀
  let e₇ : F₇ ≃ Fin F₇.card := F₇.equivFin
  let pair₇ : Fin 7 → Fin 10 × Fin 10 := fun k ↦ (e₇.symm ⟨k.val, by omega⟩).val
  have hpair_eq : ∀ k : Fin 7, N (pair₇ k).1 (pair₇ k).2 = c₀ := by
    intro k
    have hm : pair₇ k ∈ F₇ := (e₇.symm ⟨k.val, by omega⟩).property
    exact (Finset.mem_filter.mp (hF₇_sub hm)).2
  have hpair_inj : Function.Injective pair₇ := fun k₁ k₂ h ↦ by
    have hs : e₇.symm ⟨k₁.val, by have := k₁.isLt; omega⟩ =
        e₇.symm ⟨k₂.val, by have := k₂.isLt; omega⟩ := Subtype.ext h
    exact Fin.ext (by simpa using congrArg Fin.val (e₇.symm.injective hs))
  have hr₇_inj : Function.Injective (fun k : Fin 7 ↦ (pair₇ k).1) := by
    intro k₁ k₂ hr
    dsimp only at hr
    have hc : (pair₇ k₁).2 = (pair₇ k₂).2 := by
      have h1 := hpair_eq k₁
      rw [hr, ← hpair_eq k₂] at h1
      exact hN.inj_row (pair₇ k₂).1 h1
    exact hpair_inj (Prod.ext hr hc)
  have hc₇_inj : Function.Injective (fun k : Fin 7 ↦ (pair₇ k).2) := by
    intro k₁ k₂ hc
    dsimp only at hc
    have hr : (pair₇ k₁).1 = (pair₇ k₂).1 := by
      have h1 := hpair_eq k₁
      rw [hc, ← hpair_eq k₂] at h1
      exact hN.inj_col (pair₇ k₂).2 h1
    exact hpair_inj (Prod.ext hr hc)
  obtain ⟨p, hp⟩ := extend_inj_to_perm (by decide : 7 ≤ 10) hr₇_inj
  obtain ⟨q, hq⟩ := extend_inj_to_perm (by decide : 7 ≤ 10) hc₇_inj
  refine ⟨p, q, Equiv.swap c₀ 0, fun a ha ↦ ?_⟩
  have hpa : p a = (pair₇ ⟨a.val, ha⟩).1 := hp ⟨a.val, ha⟩
  have hqa : q a = (pair₇ ⟨a.val, ha⟩).2 := hq ⟨a.val, ha⟩
  rw [hpa, hqa, hpair_eq]
  exact Equiv.swap_apply_left c₀ 0

private lemma card_offDiag_fin7 :
    ((Finset.univ : Finset (Fin 7 × Fin 7)).filter fun ab ↦ ab.1 ≠ ab.2).card = 42 := by
  decide

private abbrev f4Ten (t : Fin 4) : Fin 10 := ⟨t.val, by have := t.isLt; omega⟩

private abbrev f7Ten (a : Fin 7) : Fin 10 := ⟨a.val, by have := a.isLt; omega⟩

private lemma exists_quat_with_seven_zeros (N : Matrix (Fin 10) (Fin 10) (Fin 16))
    (hN : N.IsIntercalate) (h0 : ∀ a : Fin 10, a.val < 7 → N a a = 0) :
    ∃ (p : Equiv.Perm (Fin 10)) (σ : Equiv.Perm (Fin 16)),
      (∀ a : Fin 10, a.val < 7 → σ (N (p a) (p a)) = 0) ∧
      (∀ s t : Fin 10, s.val < 4 → t.val < 4 →
        (σ (N (p s) (p t))).val = s.val ^^^ t.val) := by
  have hf7_inj : Function.Injective f7Ten := fun x y h ↦
    Fin.ext (by simpa [f7Ten] using congrArg Fin.val h)
  have hsym7 : ∀ x y : Fin 7, N (f7Ten x) (f7Ten y) = N (f7Ten y) (f7Ten x) := fun x y ↦
    hN.intercalate ((h0 (f7Ten x) x.isLt).trans (h0 (f7Ten y) y.isLt).symm)
  let Off : Finset (Fin 7 × Fin 7) :=
    (Finset.univ : Finset (Fin 7 × Fin 7)).filter fun ab ↦ ab.1 ≠ ab.2
  have hOff_ne0 :
      ∀ ab ∈ Off, N (f7Ten ab.1) (f7Ten ab.2) ∈ (Finset.univ : Finset (Fin 16)).erase 0 := by
    intro ab hab
    refine Finset.mem_erase.mpr ⟨fun hzero ↦ ?_, Finset.mem_univ _⟩
    have hdiag := h0 (f7Ten ab.1) ab.1.isLt
    have heq := hN.inj_row (f7Ten ab.1) (hzero.trans hdiag.symm)
    exact (Finset.mem_filter.mp hab).2 (hf7_inj heq).symm
  let fib : Fin 16 → Finset (Fin 7 × Fin 7) := fun c ↦
    Off.filter fun ab ↦ N (f7Ten ab.1) (f7Ten ab.2) = c
  have hex_c1 : ∃ c₁ ∈ (Finset.univ : Finset (Fin 16)).erase 0, 3 ≤ (fib c₁).card := by
    by_contra hall
    push Not at hall
    have hsum : ∑ c ∈ (Finset.univ : Finset (Fin 16)).erase 0, (fib c).card = Off.card := by
      simpa [fib] using
        (Finset.card_eq_sum_card_fiberwise
          (f := fun ab : Fin 7 × Fin 7 ↦ N (f7Ten ab.1) (f7Ten ab.2))
          (s := Off) (t := (Finset.univ : Finset (Fin 16)).erase 0) hOff_ne0).symm
    have hle : ∑ c ∈ (Finset.univ : Finset (Fin 16)).erase 0, (fib c).card ≤
        ∑ _c ∈ (Finset.univ : Finset (Fin 16)).erase 0, 2 :=
      Finset.sum_le_sum fun c hc ↦ Nat.lt_succ_iff.mp (hall c hc)
    have her_card : ((Finset.univ : Finset (Fin 16)).erase 0).card = 15 := by decide
    rw [card_offDiag_fin7] at hsum
    rw [Finset.sum_const, her_card, smul_eq_mul] at hle
    omega
  obtain ⟨c₁, _, hc₁_card⟩ := hex_c1
  have hfib_pos : 0 < (fib c₁).card := by omega
  obtain ⟨ab₁, hab₁⟩ := Finset.card_pos.mp hfib_pos
  let pairSet : Finset (Fin 7 × Fin 7) := {ab₁, (ab₁.2, ab₁.1)}
  have hpS_card : pairSet.card ≤ 2 :=
    le_trans (Finset.card_insert_le _ _) (by simp)
  have hsdiff_pos : 0 < (fib c₁ \ pairSet).card := by
    have h1 := Finset.card_sdiff_add_card_inter (fib c₁) pairSet
    have hint : (fib c₁ ∩ pairSet).card ≤ pairSet.card :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨ab₂, hab₂_sd⟩ := Finset.card_pos.mp hsdiff_pos
  rcases Finset.mem_sdiff.mp hab₂_sd with ⟨hab₂, hab₂_not⟩
  have h1_ne : ab₁.1 ≠ ab₁.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hab₁).1).2
  have h2_ne : ab₂.1 ≠ ab₂.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hab₂).1).2
  have hc1_1 : N (f7Ten ab₁.1) (f7Ten ab₁.2) = c₁ := (Finset.mem_filter.mp hab₁).2
  have hc1_2 : N (f7Ten ab₂.1) (f7Ten ab₂.2) = c₁ := (Finset.mem_filter.mp hab₂).2
  have h13 : ab₁.1 ≠ ab₂.1 := fun h ↦ by
    have hc : ab₁.2 = ab₂.2 :=
      hf7_inj (hN.inj_row (f7Ten ab₁.1) (hc1_1.trans (h ▸ hc1_2.symm)))
    exact hab₂_not (Finset.mem_insert.mpr (Or.inl (Prod.ext h.symm hc.symm)))
  have h14 : ab₁.1 ≠ ab₂.2 := fun h ↦ by
    have hc2_sym : N (f7Ten ab₂.2) (f7Ten ab₂.1) = c₁ := (hsym7 ab₂.2 ab₂.1).trans hc1_2
    have hc : ab₁.2 = ab₂.1 :=
      hf7_inj (hN.inj_row (f7Ten ab₁.1) (hc1_1.trans (h ▸ hc2_sym.symm)))
    exact hab₂_not (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
      (Prod.ext hc.symm h.symm))))
  have h23 : ab₁.2 ≠ ab₂.1 := fun h ↦ by
    have hc1_sym : N (f7Ten ab₁.2) (f7Ten ab₁.1) = c₁ := (hsym7 ab₁.2 ab₁.1).trans hc1_1
    have hc : ab₁.1 = ab₂.2 :=
      hf7_inj (hN.inj_row (f7Ten ab₁.2) (hc1_sym.trans (h ▸ hc1_2.symm)))
    exact hab₂_not (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
      (Prod.ext h.symm hc.symm))))
  have h24 : ab₁.2 ≠ ab₂.2 := fun h ↦ by
    have hr : ab₁.1 = ab₂.1 :=
      hf7_inj (hN.inj_col (f7Ten ab₁.2) (hc1_1.trans (h ▸ hc1_2.symm)))
    exact hab₂_not (Finset.mem_insert.mpr (Or.inl (Prod.ext hr.symm h.symm)))
  let q4 : Fin 4 → Fin 7 := fun k ↦
    match k.val with
    | 0 => ab₁.1 | 1 => ab₁.2 | 2 => ab₂.1 | _ => ab₂.2
  have hq4_inj : Function.Injective q4 := by
    intro x y h
    fin_cases x <;> fin_cases y <;> dsimp [q4] at h <;>
      first
      | rfl
      | exact absurd h h1_ne | exact absurd h h1_ne.symm
      | exact absurd h h13 | exact absurd h h13.symm
      | exact absurd h h14 | exact absurd h h14.symm
      | exact absurd h h23 | exact absurd h h23.symm
      | exact absurd h h24 | exact absurd h h24.symm
      | exact absurd h h2_ne | exact absurd h h2_ne.symm
  obtain ⟨p₇, hp₇⟩ := extend_inj_to_perm (by decide : 4 ≤ 7) hq4_inj
  let pFn : Fin 10 → Fin 10 := fun i ↦
    if hi : i.val < 7 then f7Ten (p₇ ⟨i.val, hi⟩) else i
  have hpFn_inj : Function.Injective pFn := by
    intro i₁ i₂ heq
    dsimp only [pFn] at heq
    by_cases h₁ : i₁.val < 7 <;> by_cases h₂ : i₂.val < 7 <;>
      simp only [h₁, h₂, ↓reduceDIte] at heq
    · have hp := p₇.injective (hf7_inj heq)
      exact Fin.ext (by simpa using congrArg Fin.val hp)
    · exfalso
      have hv : (p₇ ⟨i₁.val, h₁⟩).val = i₂.val := by simpa [f7Ten] using congrArg Fin.val heq
      have hlt := (p₇ ⟨i₁.val, h₁⟩).isLt
      omega
    · exfalso
      have hv : i₁.val = (p₇ ⟨i₂.val, h₂⟩).val := by simpa [f7Ten] using congrArg Fin.val heq
      have hlt := (p₇ ⟨i₂.val, h₂⟩).isLt
      omega
    · exact heq
  let p : Equiv.Perm (Fin 10) := Equiv.ofBijective pFn (Finite.injective_iff_bijective.mp hpFn_inj)
  let N' : Matrix (Fin 10) (Fin 10) (Fin 16) := N.submatrix p p
  have hN' : N'.IsIntercalate := hN.submatrix p.injective p.injective
  have hN'_0 : ∀ a : Fin 10, a.val < 7 → N' a a = 0 := by
    intro a ha
    change N (pFn a) (pFn a) = 0
    simp only [pFn, ha, ↓reduceDIte]
    exact h0 _ (p₇ ⟨a.val, ha⟩).isLt
  have hN'_sym : ∀ a b : Fin 10, a.val < 7 → b.val < 7 → N' a b = N' b a := fun a b ha hb ↦
    hN'.intercalate ((hN'_0 a ha).trans (hN'_0 b hb).symm)
  have hp_k : ∀ k : Fin 4, p (f4Ten k) = f7Ten (q4 k) := by
    intro k
    change pFn (f4Ten k) = f7Ten (q4 k)
    have hk7 : (f4Ten k).val < 7 := by change k.val < 7; have := k.isLt; omega
    simp only [pFn, hk7, ↓reduceDIte]
    congr 1
    exact hp₇ k
  have hN'_01_23 : N' 0 1 = N' 2 3 := by
    change N (p (f4Ten 0)) (p (f4Ten 1)) = N (p (f4Ten 2)) (p (f4Ten 3))
    rw [hp_k 0, hp_k 1, hp_k 2, hp_k 3]
    exact hc1_1.trans hc1_2.symm
  let gcol : Fin 4 → Fin 16 := fun t ↦ N' 0 (f4Ten t)
  have hgcol_inj : Function.Injective gcol := fun t₁ t₂ h ↦ by
    have h1 := hN'.inj_row 0 h
    exact Fin.ext (by simpa [f4Ten] using congrArg Fin.val h1)
  obtain ⟨σ, _, hσ⟩ := perm_fin16_block 0 4 (by decide) gcol hgcol_inj (fun _ ↦ Nat.zero_le _)
  have hg0 : σ 0 = 0 := by
    have h00 : gcol 0 = 0 := hN'_0 0 (by decide)
    have hσ0 := hσ 0
    rw [h00] at hσ0
    exact hσ0
  refine ⟨p, σ, fun a ha ↦ ?_, fun s t hs ht ↦ ?_⟩
  · change σ (N' a a) = 0
    rw [hN'_0 a ha]
    exact hg0
  · have hM0t : ∀ k : Fin 4, σ (N' 0 (f4Ten k)) = ⟨k.val, by have := k.isLt; omega⟩ := fun k ↦ by
      simpa using hσ k
    have hMt0 : ∀ k : Fin 4, σ (N' (f4Ten k) 0) = ⟨k.val, by have := k.isLt; omega⟩ := fun k ↦ by
      rw [hN'_sym (f4Ten k) 0 (by change k.val < 7; have := k.isLt; omega) (by decide)]
      exact hM0t k
    have hMdiag : ∀ k : Fin 4, σ (N' (f4Ten k) (f4Ten k)) = 0 := fun k ↦ by
      rw [hN'_0 (f4Ten k) (by change k.val < 7; have := k.isLt; omega)]
      exact hg0
    have h23 : σ (N' 2 3) = 1 := by rw [← hN'_01_23]; exact hM0t 1
    have h32 : σ (N' 3 2) = 1 := by rw [hN'_sym 3 2 (by decide) (by decide)]; exact h23
    have h21 : σ (N' 2 1) = 3 := by rw [← hN'.intercalate hN'_01_23]; exact hM0t 3
    have h12 : σ (N' 1 2) = 3 := by rw [hN'_sym 1 2 (by decide) (by decide)]; exact h21
    have h31 : σ (N' 3 1) = 2 := by
      have h01_32 : N' 0 1 = N' 3 2 := hN'_01_23.trans (hN'_sym 2 3 (by decide) (by decide))
      rw [← hN'.intercalate h01_32]
      exact hM0t 2
    have h13 : σ (N' 1 3) = 2 := by rw [hN'_sym 1 3 (by decide) (by decide)]; exact h31
    have h4 : ∀ a b : Fin 4, (σ (N' (f4Ten a) (f4Ten b))).val = a.val ^^^ b.val := by
      intro a b
      fin_cases a <;> fin_cases b <;>
        first
        | exact congrArg Fin.val (hMdiag _)
        | exact congrArg Fin.val (hM0t _)
        | exact congrArg Fin.val (hMt0 _)
        | exact congrArg Fin.val h12
        | exact congrArg Fin.val h13
        | exact congrArg Fin.val h21
        | exact congrArg Fin.val h23
        | exact congrArg Fin.val h31
        | exact congrArg Fin.val h32
    exact h4 ⟨s.val, hs⟩ ⟨t.val, ht⟩

/-- Every `10 × 10` intercalate matrix over `Fin 16` can be normalized by row/column permutations
and a color permutation so that its first `7` diagonal entries equal `0` and its upper-left `4 × 4`
submatrix equals `(s, t) ↦ s.val ^^^ t.val`. -/
theorem exists_quat_seven_zeros_fin16 (N : Matrix (Fin 10) (Fin 10) (Fin 16))
    (hN : N.IsIntercalate) :
    ∃ (p q : Equiv.Perm (Fin 10)) (σ : Equiv.Perm (Fin 16)),
      (∀ a : Fin 10, a.val < 7 → σ (N (p a) (q a)) = 0) ∧
      (∀ s t : Fin 10, s.val < 4 → t.val < 4 →
        (σ (N (p s) (q t))).val = s.val ^^^ t.val) := by
  obtain ⟨p₁, q₁, σ₁, h0⟩ := exists_seven_zeros_fin16 N hN
  let N₁ : Matrix (Fin 10) (Fin 10) (Fin 16) := (N.submatrix p₁ q₁).map σ₁
  have hN₁ : N₁.IsIntercalate := (hN.submatrix p₁.injective q₁.injective).map σ₁.injective
  obtain ⟨p₂, σ₂, h0₂, hq₂⟩ := exists_quat_with_seven_zeros N₁ hN₁ h0
  exact ⟨p₂.trans p₁, p₂.trans q₁, σ₁.trans σ₂, h0₂, hq₂⟩

private def rSet4 (M : Matrix (Fin 10) (Fin 10) (Fin 16)) (i : Fin 10) : Finset (Fin 16) :=
  Finset.univ.image fun t : Fin 4 ↦ M i (f4Ten t)

private def cSet4 (M : Matrix (Fin 10) (Fin 10) (Fin 16)) (j : Fin 10) : Finset (Fin 16) :=
  Finset.univ.image fun t : Fin 4 ↦ M (f4Ten t) j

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
    congr 2
    ext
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
    have hab : M i (f4Ten d) = M (f4Ten 0) j := hI.intercalate heq
    exact (coset_align hI hq hab).2.2
  · intro hset
    have hmem : M i (f4Ten 0) ∈ cSet4 M j := by
      rw [← hset]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ 0)
    rcases Finset.mem_image.mp hmem with ⟨b, _, hb⟩
    have hv := (coset_align hI hq hb.symm).1
    rw [hv]
    exact Nat.xor_lt_two_pow (n := 2) (by decide) b.isLt

/-! ### Single-coset octonion-subblock completion -/

private lemma seven_block_col_dichot {A : Matrix (Fin 10) (Fin 10) (Fin 16)} (hA : A.IsIntercalate)
    {u₀ : Fin 7 → Fin 8} (hu₀_inj : Function.Injective u₀)
    {w₀ : Fin 8} (hor_u₀ : ∀ x : Fin 8, x = w₀ ∨ ∃ a : Fin 7, u₀ a = x)
    (hA7 : ∀ a b : Fin 7, (A (f7Ten a) (f7Ten b)).val = (u₀ a).val ^^^ (u₀ b).val)
    {j : Fin 10} (hj : 7 ≤ j.val) :
    (∀ a : Fin 7, (A (f7Ten a) j).val = (u₀ a).val ^^^ w₀.val) ∨
      (∀ a : Fin 7, 8 ≤ (A (f7Ten a) j).val) := by
  by_cases hall : ∀ a : Fin 7, 8 ≤ (A (f7Ten a) j).val
  · exact Or.inr hall
  · push Not at hall
    obtain ⟨a₀, ha₀_lt⟩ := hall
    left
    let z : Fin 8 := ⟨(u₀ a₀).val ^^^ (A (f7Ten a₀) j).val,
      Nat.xor_lt_two_pow (n := 3) (u₀ a₀).isLt ha₀_lt⟩
    have hz_w : z = w₀ := by
      rcases hor_u₀ z with hw | ⟨b, hb⟩
      · exact hw
      · exfalso
        have heq : A (f7Ten a₀) j = A (f7Ten a₀) (f7Ten b) := by
          refine Fin.ext ?_
          rw [hA7 a₀ b, congrArg Fin.val hb, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
        have hj_eq := hA.inj_row (f7Ten a₀) heq
        have hv : j.val = b.val := by simpa [f7Ten] using congrArg Fin.val hj_eq
        have := b.isLt
        omega
    have ha₀_val : (A (f7Ten a₀) j).val = (u₀ a₀).val ^^^ w₀.val := by
      have hzv : (u₀ a₀).val ^^^ (A (f7Ten a₀) j).val = w₀.val := congrArg Fin.val hz_w
      calc (A (f7Ten a₀) j).val = (u₀ a₀).val ^^^ ((u₀ a₀).val ^^^ (A (f7Ten a₀) j).val) := by
            rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
        _ = (u₀ a₀).val ^^^ w₀.val := by rw [hzv]
    intro c
    by_cases hca : c = a₀
    · subst hca; exact ha₀_val
    · let y : Fin 8 := ⟨(u₀ a₀).val ^^^ (u₀ c).val ^^^ w₀.val,
        Nat.xor_lt_two_pow (n := 3)
          (Nat.xor_lt_two_pow (n := 3) (u₀ a₀).isLt (u₀ c).isLt) w₀.isLt⟩
      have hy_ne : y ≠ w₀ := fun hy ↦ by
        have hyv : ((u₀ a₀).val ^^^ (u₀ c).val) ^^^ w₀.val = 0 ^^^ w₀.val := by
          rw [Nat.zero_xor]; exact congrArg Fin.val hy
        have h0 := xor_inj_right' hyv
        have heq : (u₀ a₀).val = (u₀ c).val := by
          calc (u₀ a₀).val = ((u₀ a₀).val ^^^ (u₀ c).val) ^^^ (u₀ c).val := by
                rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
            _ = (u₀ c).val := by rw [h0, Nat.zero_xor]
        exact hca (hu₀_inj (Fin.ext heq)).symm
      rcases hor_u₀ y with hw | ⟨b, hb⟩
      · exact absurd hw hy_ne
      · have hbv : (u₀ b).val = ((u₀ a₀).val ^^^ (u₀ c).val) ^^^ w₀.val := congrArg Fin.val hb
        have heq : A (f7Ten a₀) j = A (f7Ten c) (f7Ten b) := by
          refine Fin.ext ?_
          rw [ha₀_val, hA7 c b, hbv, Nat.xor_comm (u₀ a₀).val (u₀ c).val,
            ← Nat.xor_assoc (u₀ c).val, ← Nat.xor_assoc (u₀ c).val, Nat.xor_self, Nat.zero_xor]
        have hint := hA.intercalate heq
        rw [← hint, hA7 a₀ b, hbv,
          ← Nat.xor_assoc (u₀ a₀).val ((u₀ a₀).val ^^^ (u₀ c).val),
          ← Nat.xor_assoc (u₀ a₀).val, Nat.xor_self, Nat.zero_xor]

private lemma seven_block_H_col {A : Matrix (Fin 10) (Fin 10) (Fin 16)} (hA : A.IsIntercalate)
    {u₀ : Fin 7 → Fin 8} (hu0v : (u₀ 0).val = 0)
    {w₀ : Fin 8} (hw₀_not : ∀ a : Fin 7, u₀ a ≠ w₀)
    (hor_u₀ : ∀ x : Fin 8, x = w₀ ∨ ∃ a : Fin 7, u₀ a = x)
    (hA7 : ∀ a b : Fin 7, (A (f7Ten a) (f7Ten b)).val = (u₀ a).val ^^^ (u₀ b).val)
    {i₁ j : Fin 10} (hci₁ : 8 ≤ (A i₁ 0).val)
    (hAi₁ : ∀ b : Fin 7, (A i₁ (f7Ten b)).val = (A i₁ 0).val ^^^ (u₀ b).val)
    (hHj : ∀ a : Fin 7, 8 ≤ (A (f7Ten a) j).val) :
    (A i₁ j).val < 8 ∧ 8 ≤ (A 0 j).val ∧ (A i₁ j).val = (A i₁ 0).val ^^^ (A 0 j).val ∧
      (∀ a : Fin 7, (A (f7Ten a) j).val = (u₀ a).val ^^^ (A 0 j).val) := by
  have hx8 : ∀ c d : Fin 16, 8 ≤ c.val → 8 ≤ d.val → c.val ^^^ d.val < 8 := by decide
  have hex_match : ∃ a b : Fin 7, A (f7Ten a) j = A i₁ (f7Ten b) := by
    by_contra hno
    push Not at hno
    have hall_w : ∀ a : Fin 7, (A (f7Ten a) j).val = (A i₁ 0).val ^^^ w₀.val := by
      intro a
      rcases hor_u₀ ⟨(A i₁ 0).val ^^^ (A (f7Ten a) j).val,
        hx8 (A i₁ 0) (A (f7Ten a) j) hci₁ (hHj a)⟩ with hx | ⟨b, hb⟩
      · have hxv : (A i₁ 0).val ^^^ (A (f7Ten a) j).val = w₀.val := congrArg Fin.val hx
        calc (A (f7Ten a) j).val = (A i₁ 0).val ^^^ ((A i₁ 0).val ^^^ (A (f7Ten a) j).val) := by
              rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
          _ = (A i₁ 0).val ^^^ w₀.val := by rw [hxv]
      · exfalso
        have hbv : (u₀ b).val = (A i₁ 0).val ^^^ (A (f7Ten a) j).val := congrArg Fin.val hb
        refine hno a b (Fin.ext ?_)
        rw [hAi₁ b, hbv, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    exact absurd (hA.inj_col j (Fin.ext ((hall_w 0).trans (hall_w 1).symm))) (by decide)
  obtain ⟨a₀, b₀, hab₀⟩ := hex_match
  have hc_lt8 : (A i₁ j).val < 8 := by
    rw [hA.intercalate hab₀.symm, hA7 a₀ b₀]
    exact Nat.xor_lt_two_pow (n := 3) (u₀ a₀).isLt (u₀ b₀).isLt
  have hcol_f : ∀ e : Fin 7, (A (f7Ten e) j).val = (u₀ e).val ^^^ ((A i₁ 0).val ^^^ (A i₁ j).val) :=
    fun e ↦ by
      rcases hor_u₀ ⟨(u₀ e).val ^^^ (A i₁ j).val,
        Nat.xor_lt_two_pow (n := 3) (u₀ e).isLt hc_lt8⟩ with hy | ⟨d, hd⟩
      · have hyv : (u₀ e).val ^^^ (A i₁ j).val = w₀.val := congrArg Fin.val hy
        by_contra hne
        rcases hor_u₀ ⟨(A i₁ 0).val ^^^ (A (f7Ten e) j).val,
          hx8 (A i₁ 0) (A (f7Ten e) j) hci₁ (hHj e)⟩ with hx | ⟨d, hd⟩
        · have hxv : (A i₁ 0).val ^^^ (A (f7Ten e) j).val = w₀.val := congrArg Fin.val hx
          apply hne
          calc (A (f7Ten e) j).val = (A i₁ 0).val ^^^ ((A i₁ 0).val ^^^ (A (f7Ten e) j).val) := by
                rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            _ = (A i₁ 0).val ^^^ ((u₀ e).val ^^^ (A i₁ j).val) := by rw [hxv, hyv]
            _ = (u₀ e).val ^^^ ((A i₁ 0).val ^^^ (A i₁ j).val) := by
                rw [← Nat.xor_assoc, Nat.xor_comm (A i₁ 0).val (u₀ e).val, Nat.xor_assoc]
        · have hdv : (u₀ d).val = (A i₁ 0).val ^^^ (A (f7Ten e) j).val := congrArg Fin.val hd
          have heq : A (f7Ten e) j = A i₁ (f7Ten d) := by
            refine Fin.ext ?_
            rw [hAi₁ d, hdv, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
          have hv' : (A i₁ j).val = (u₀ e).val ^^^ (u₀ d).val := by
            rw [hA.intercalate heq.symm, hA7 e d]
          have hdw : (u₀ d).val = w₀.val := by
            calc (u₀ d).val = (u₀ e).val ^^^ ((u₀ e).val ^^^ (u₀ d).val) := by
                  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
              _ = w₀.val := by rw [← hv', hyv]
          exact hw₀_not d (Fin.ext hdw)
      · have hdv : (u₀ d).val = (u₀ e).val ^^^ (A i₁ j).val := congrArg Fin.val hd
        have heq : A i₁ j = A (f7Ten e) (f7Ten d) := by
          refine Fin.ext ?_
          rw [hA7 e d, hdv, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
        rw [(hA.intercalate heq).symm, hAi₁ d, hdv,
          ← Nat.xor_assoc, Nat.xor_comm (A i₁ 0).val (u₀ e).val, Nat.xor_assoc]
  have h0_eq : (A 0 j).val = (A i₁ 0).val ^^^ (A i₁ j).val := by
    have h00 := hcol_f 0
    rw [hu0v, Nat.zero_xor] at h00
    exact h00
  refine ⟨hc_lt8, hHj 0, ?_, fun a ↦ h0_eq ▸ hcol_f a⟩
  rw [h0_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

private lemma seven_block_W_H_cell {A : Matrix (Fin 10) (Fin 10) (Fin 16)} (hA : A.IsIntercalate)
    {u₀ : Fin 7 → Fin 8} (hu₀_inj : Function.Injective u₀) (hu0v : (u₀ 0).val = 0)
    {w₀ : Fin 8} (hor_u₀ : ∀ x : Fin 8, x = w₀ ∨ ∃ a : Fin 7, u₀ a = x)
    (hA7 : ∀ a b : Fin 7, (A (f7Ten a) (f7Ten b)).val = (u₀ a).val ^^^ (u₀ b).val)
    {i j : Fin 10} (hi : 7 ≤ i.val) {vj : Fin 16} (hvj : 8 ≤ vj.val)
    (hWi : ∀ b : Fin 7, (A i (f7Ten b)).val = w₀.val ^^^ (u₀ b).val)
    (hCj : ∀ a : Fin 7, (A (f7Ten a) j).val = (u₀ a).val ^^^ vj.val) :
    (A i j).val = w₀.val ^^^ vj.val := by
  have hx_ge8 : ∀ z : Fin 8, ∀ c : Fin 16, 8 ≤ c.val → 8 ≤ z.val ^^^ c.val := by decide
  have hx_lt8 : ∀ c d : Fin 16, 8 ≤ c.val → 8 ≤ d.val → c.val ^^^ d.val < 8 := by decide
  have hge8 : 8 ≤ (A i j).val := by
    by_contra hlt
    have hlt8 : (A i j).val < 8 := by omega
    rcases hor_u₀ ⟨(A i j).val, hlt8⟩ with hw | ⟨d, hd⟩
    · have hu1_ne0 : (u₀ 1).val ≠ 0 := fun h0' ↦
        absurd (hu₀_inj (Fin.ext (h0'.trans hu0v.symm))) (by decide)
      let y : Fin 8 := ⟨w₀.val ^^^ (u₀ 1).val, Nat.xor_lt_two_pow (n := 3) w₀.isLt (u₀ 1).isLt⟩
      have hy_ne : y ≠ w₀ := fun hy ↦
        hu1_ne0 (xor_inj_left' (by rw [Nat.xor_zero]; exact congrArg Fin.val hy))
      rcases hor_u₀ y with hwy | ⟨d, hd⟩
      · exact absurd hwy hy_ne
      · have hdv : (u₀ d).val = w₀.val ^^^ (u₀ 1).val := congrArg Fin.val hd
        have hwv : (A i j).val = w₀.val := congrArg Fin.val hw
        have heq : A i j = A (f7Ten d) (f7Ten 1) := by
          refine Fin.ext ?_
          rw [hA7 d 1, hdv, hwv, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        have h1 := hWi 1
        rw [hA.intercalate heq, hCj d] at h1
        have hlt' : (u₀ d).val ^^^ vj.val < 8 :=
          h1 ▸ Nat.xor_lt_two_pow (n := 3) w₀.isLt (u₀ 1).isLt
        have := hx_ge8 (u₀ d) vj hvj
        omega
    · have hdv : (u₀ d).val = (A i j).val := congrArg Fin.val hd
      have heq : A i j = A (f7Ten d) (f7Ten 0) := by
        refine Fin.ext ?_
        rw [hA7 d 0, hu0v, Nat.xor_zero, hdv]
      have h0' := hWi 0
      rw [hA.intercalate heq, hCj d] at h0'
      have hlt' : (u₀ d).val ^^^ vj.val < 8 :=
        h0' ▸ Nat.xor_lt_two_pow (n := 3) w₀.isLt (u₀ 0).isLt
      have := hx_ge8 (u₀ d) vj hvj
      omega
  rcases hor_u₀ ⟨(A i j).val ^^^ vj.val, hx_lt8 (A i j) vj hge8 hvj⟩ with hx | ⟨a, ha⟩
  · have hxv : (A i j).val ^^^ vj.val = w₀.val := congrArg Fin.val hx
    calc (A i j).val = ((A i j).val ^^^ vj.val) ^^^ vj.val := by
          rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      _ = w₀.val ^^^ vj.val := by rw [hxv]
  · exfalso
    have hav : (u₀ a).val = (A i j).val ^^^ vj.val := congrArg Fin.val ha
    have heq : A i j = A (f7Ten a) j := by
      refine Fin.ext ?_
      rw [hCj a, hav, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    have hv : i.val = a.val := by simpa [f7Ten] using congrArg Fin.val (hA.inj_col j heq)
    have := a.isLt
    omega

/-- When an intercalate `10 × 10` matrix `N` over `Fin 16` has `7` diagonal zeros, the `4 × 4`
bitwise-XOR corner on `{0..3}²`, and identical `4`-color images across columns `{0..3}` in rows
`4`, `5`, and `6`, `N` is dyadic up to a permutation of `Fin 16`. -/
theorem dyadic_of_single_coset_fin16 {N : Matrix (Fin 10) (Fin 10) (Fin 16)}
    (hN : N.IsIntercalate)
    (h0 : ∀ a : Fin 10, a.val < 7 → N a a = 0)
    (hq : ∀ s t : Fin 10, s.val < 4 → t.val < 4 → (N s t).val = s.val ^^^ t.val)
    (h45 : (Finset.univ.image fun t : Fin 4 ↦ N 4 ⟨t.val, by have := t.isLt; omega⟩) =
      Finset.univ.image fun t : Fin 4 ↦ N 5 ⟨t.val, by have := t.isLt; omega⟩)
    (h46 : (Finset.univ.image fun t : Fin 4 ↦ N 4 ⟨t.val, by have := t.isLt; omega⟩) =
      Finset.univ.image fun t : Fin 4 ↦ N 6 ⟨t.val, by have := t.isLt; omega⟩) :
    ∃ (u v : Fin 10 → Fin 16) (σ : Equiv.Perm (Fin 16)),
      Function.Injective u ∧ Function.Injective v ∧
        ∀ i j, σ (N i j) = dyadicIntercalateMatrix (n := 4) u v i j := by
  let g4 : Fin 4 → Fin 16 := fun t ↦ N 4 (f4Ten t)
  have hg4_inj : Function.Injective g4 := fun t₁ t₂ h ↦
    Fin.ext (by simpa [f4Ten] using congrArg Fin.val (hN.inj_row 4 h))
  obtain ⟨σ₁, hσ₁_lt, hσ₁_eq⟩ :=
    perm_fin16_block 4 4 (by decide) g4 hg4_inj (rSet4_ge_four hN hq (by decide))
  let M₁ : Matrix (Fin 10) (Fin 10) (Fin 16) := N.map σ₁
  have hI₁ : M₁.IsIntercalate := hN.map σ₁.injective
  have h0₁ : ∀ a : Fin 10, a.val < 7 → M₁ a a = 0 := fun a ha ↦ by
    change σ₁ (N a a) = 0
    rw [h0 a ha]
    exact hσ₁_lt 0 (by decide)
  have hq₁ : ∀ s t : Fin 10, s.val < 4 → t.val < 4 → (M₁ s t).val = s.val ^^^ t.val :=
    fun s t hs ht ↦ by
      change (σ₁ (N s t)).val = s.val ^^^ t.val
      rw [hσ₁_lt (N s t) (hq s t hs ht ▸ Nat.xor_lt_two_pow (n := 2) hs ht)]
      exact hq s t hs ht
  have hM₁_sym7 : ∀ a b : Fin 10, a.val < 7 → b.val < 7 → M₁ a b = M₁ b a := fun a b ha hb ↦
    hI₁.intercalate ((h0₁ a ha).trans (h0₁ b hb).symm)
  have hM₁_4t : ∀ t : Fin 4, (M₁ 4 (f4Ten t)).val = 4 ^^^ t.val := fun t ↦ by
    have h1 : M₁ 4 (f4Ten t) = ⟨4 + t.val, by have := t.isLt; omega⟩ := hσ₁_eq t
    rw [h1]
    change 4 + t.val = 4 ^^^ t.val
    fin_cases t <;> rfl
  have hr45₁ : rSet4 M₁ 4 = rSet4 M₁ 5 := by
    simpa [rSet4, f4Ten, M₁, Finset.image_image, Function.comp_def] using
      congrArg (Finset.image σ₁) h45
  have hr46₁ : rSet4 M₁ 4 = rSet4 M₁ 6 := by
    simpa [rSet4, f4Ten, M₁, Finset.image_image, Function.comp_def] using
      congrArg (Finset.image σ₁) h46
  have hr_eq_c4 : cSet4 M₁ 4 = rSet4 M₁ 4 :=
    ((val_lt_four_iff_rSet_eq_cSet hI₁ hq₁ 4 4).mp (by rw [h0₁ 4 (by decide)]; decide)).symm
  have hrk_eq : ∀ k : Fin 10, k.val < 7 → 4 ≤ k.val → rSet4 M₁ k = rSet4 M₁ 4 := by
    intro k hk7 hk4
    have hk_or : k = 4 ∨ k = 5 ∨ k = 6 := by revert hk7 hk4; fin_cases k <;> decide
    rcases hk_or with rfl | rfl | rfl <;> [rfl; exact hr45₁.symm; exact hr46₁.symm]
  have hM₁_kt : ∀ k : Fin 10, k.val < 7 → 4 ≤ k.val → ∀ s : Fin 4,
      (M₁ k (f4Ten s)).val = (M₁ k 0).val ^^^ s.val := by
    intro k hk7 hk4 s
    have hmem : M₁ k (f4Ten 0) ∈ cSet4 M₁ 4 := by
      rw [hr_eq_c4, ← hrk_eq k hk7 hk4]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ 0)
    rcases Finset.mem_image.mp hmem with ⟨d, _, hd⟩
    let sd : Fin 4 := ⟨s.val ^^^ d.val, Nat.xor_lt_two_pow (n := 2) s.isLt d.isLt⟩
    have hal := (coset_align hI₁ hq₁ hd.symm).2.1 sd
    have hal' : M₁ k (f4Ten s) = M₁ (f4Ten sd) 4 := by
      convert hal using 2
      ext
      change s.val = (s.val ^^^ d.val) ^^^ (0 ^^^ d.val)
      rw [Nat.zero_xor, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    have hsd7 : (f4Ten sd).val < 7 := by change sd.val < 7; have := sd.isLt; omega
    have hd7 : (f4Ten d).val < 7 := by change d.val < 7; have := d.isLt; omega
    have hv_hal : (M₁ k (f4Ten s)).val = 4 ^^^ (s.val ^^^ d.val) := by
      rw [hal', hM₁_sym7 (f4Ten sd) 4 hsd7 (by decide), hM₁_4t sd]
    have hv_d : (M₁ k 0).val = 4 ^^^ d.val := by
      have hd' := congrArg Fin.val hd.symm
      rw [hM₁_sym7 (f4Ten d) 4 hd7 (by decide), hM₁_4t d] at hd'
      exact hd'
    rw [hv_hal, hv_d]
    change 4 ^^^ (s.val ^^^ d.val) = (4 ^^^ d.val) ^^^ s.val
    rw [← Nat.xor_assoc, Nat.xor_assoc 4, Nat.xor_comm s.val d.val, ← Nat.xor_assoc]
  have hk_bounds : ∀ a : Fin 7, 4 ≤ a.val →
      (M₁ (f7Ten a) 0).val < 8 ∧ 4 ≤ (M₁ (f7Ten a) 0).val := fun a ha ↦ by
    have hm : M₁ (f7Ten a) (f4Ten 0) ∈ rSet4 M₁ 4 := by
      rw [← hrk_eq (f7Ten a) a.isLt ha]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ 0)
    rcases Finset.mem_image.mp hm with ⟨t, _, ht⟩
    have hv := (congrArg Fin.val ht).symm.trans (hM₁_4t t)
    have h4t : 4 ^^^ t.val < 8 ∧ 4 ≤ 4 ^^^ t.val := by fin_cases t <;> decide
    exact ⟨by simpa [f4Ten] using hv ▸ h4t.1, by simpa [f4Ten] using hv ▸ h4t.2⟩
  have hM₁_7x7 : ∀ a b : Fin 7,
      (M₁ (f7Ten a) (f7Ten b)).val = (M₁ (f7Ten a) 0).val ^^^ (M₁ (f7Ten b) 0).val := by
    intro a b
    by_cases ha : a.val < 4 <;> by_cases hb : b.val < 4
    · rw [hq₁ (f7Ten a) (f7Ten b) ha hb, hq₁ (f7Ten a) 0 ha (by decide),
        hq₁ (f7Ten b) 0 hb (by decide)]
      simp
    · rw [hM₁_sym7 (f7Ten a) (f7Ten b) a.isLt b.isLt]
      have hbt := hM₁_kt (f7Ten b) b.isLt (by change 4 ≤ b.val; omega) ⟨a.val, ha⟩
      have ha0 : (M₁ (f7Ten a) 0).val = a.val := by
        rw [hq₁ (f7Ten a) 0 ha (by decide)]; simp
      change (M₁ (f7Ten b) (f4Ten ⟨a.val, ha⟩)).val = _
      rw [hbt, ha0, Nat.xor_comm]
    · have hat := hM₁_kt (f7Ten a) a.isLt (by change 4 ≤ a.val; omega) ⟨b.val, hb⟩
      have hb0 : (M₁ (f7Ten b) 0).val = b.val := by
        rw [hq₁ (f7Ten b) 0 hb (by decide)]; simp
      change (M₁ (f7Ten a) (f4Ten ⟨b.val, hb⟩)).val = _
      rw [hat, hb0]
    · rcases hk_bounds a (by omega) with ⟨ha_lt, ha_ge⟩
      rcases hk_bounds b (by omega) with ⟨hb_lt, hb_ge⟩
      have hcases : ∀ x y : Fin 8, 4 ≤ x.val → 4 ≤ y.val → x.val ^^^ y.val < 4 := by decide
      let d : Fin 4 := ⟨(M₁ (f7Ten a) 0).val ^^^ (M₁ (f7Ten b) 0).val,
        hcases ⟨_, ha_lt⟩ ⟨_, hb_lt⟩ ha_ge hb_ge⟩
      have hab_eq : M₁ (f7Ten a) (f4Ten d) = M₁ (f4Ten 0) (f7Ten b) := by
        rw [hM₁_sym7 (f4Ten 0) (f7Ten b) (by decide) b.isLt]
        refine Fin.ext ?_
        rw [hM₁_kt (f7Ten a) a.isLt (by change 4 ≤ a.val; omega) d]
        change (M₁ (f7Ten a) 0).val ^^^ ((M₁ (f7Ten a) 0).val ^^^ (M₁ (f7Ten b) 0).val) =
          (M₁ (f7Ten b) 0).val
        rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      simpa [d] using (coset_align hI₁ hq₁ hab_eq).1
  have hu0_lt8 : ∀ a : Fin 7, (M₁ (f7Ten a) 0).val < 8 := fun a ↦ by
    by_cases ha : a.val < 4
    · rw [hq₁ (f7Ten a) 0 ha (by decide)]; simp; omega
    · exact (hk_bounds a (by omega)).1
  let u₀ : Fin 7 → Fin 8 := fun a ↦ ⟨(M₁ (f7Ten a) 0).val, hu0_lt8 a⟩
  have hu₀_inj : Function.Injective u₀ := fun a₁ a₂ h ↦ by
    have hv : (u₀ a₁).val = (u₀ a₂).val := congrArg Fin.val h
    have hf := hI₁.inj_col 0 (Fin.ext hv : M₁ (f7Ten a₁) 0 = M₁ (f7Ten a₂) 0)
    exact Fin.ext (by simpa [f7Ten] using congrArg Fin.val hf)
  have hu0v : (u₀ 0).val = 0 := by change (M₁ 0 0).val = 0; rw [h0₁ 0 (by decide)]; rfl
  let compSet : Finset (Fin 8) := (Finset.univ : Finset (Fin 8)) \ Finset.univ.image u₀
  have hcomp_card : compSet.card = 1 := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Finset.univ.image u₀))
    dsimp only [compSet]
    simp only [Finset.card_image_of_injective _ hu₀_inj, Finset.card_univ, Fintype.card_fin] at h1
    omega
  obtain ⟨w₀, hw₀_eq⟩ := Finset.card_eq_one.mp hcomp_card
  have hw₀_not : ∀ a : Fin 7, u₀ a ≠ w₀ := fun a h ↦
    (Finset.mem_sdiff.mp (hw₀_eq ▸ Finset.mem_singleton_self w₀)).2
      (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a))
  have hor_u₀ : ∀ x : Fin 8, x = w₀ ∨ ∃ a : Fin 7, u₀ a = x := fun x ↦ by
    by_cases hx : x ∈ Finset.univ.image u₀
    · rcases Finset.mem_image.mp hx with ⟨a, _, ha⟩; exact Or.inr ⟨a, ha⟩
    · exact Or.inl (Finset.mem_singleton.mp
        (hw₀_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩))
  have hM₁T_7x7 : ∀ a b : Fin 7, (M₁ᵀ (f7Ten a) (f7Ten b)).val = (u₀ a).val ^^^ (u₀ b).val :=
    fun a b ↦ (hM₁_7x7 b a).trans (Nat.xor_comm _ _)
  have hcol_dichot := fun (j : Fin 10) (hj : 7 ≤ j.val) ↦
    seven_block_col_dichot hI₁ hu₀_inj hor_u₀ hM₁_7x7 hj
  have hrow_dichot : ∀ i : Fin 10, 7 ≤ i.val →
      (∀ b : Fin 7, (M₁ i (f7Ten b)).val = w₀.val ^^^ (u₀ b).val) ∨
      (∀ b : Fin 7, 8 ≤ (M₁ i (f7Ten b)).val) := fun i hi ↦ by
    rcases seven_block_col_dichot hI₁.transpose hu₀_inj hor_u₀ hM₁T_7x7 hi with hW | hH
    · exact Or.inl fun b ↦ (hW b).trans (Nat.xor_comm _ _)
    · exact Or.inr hH
  have hex_j₁ : ∃ j₁ : Fin 10, 7 ≤ j₁.val ∧ ∀ a : Fin 7, 8 ≤ (M₁ (f7Ten a) j₁).val := by
    rcases hcol_dichot 7 (by decide) with h7 | h7
    · rcases hcol_dichot 8 (by decide) with h8 | h8
      · exact absurd (hI₁.inj_row 0 (Fin.ext ((h7 0).trans (h8 0).symm))) (by decide)
      · exact ⟨8, by decide, h8⟩
    · exact ⟨7, by decide, h7⟩
  have hex_i₁ : ∃ i₁ : Fin 10, 7 ≤ i₁.val ∧ ∀ b : Fin 7, 8 ≤ (M₁ i₁ (f7Ten b)).val := by
    rcases hrow_dichot 7 (by decide) with h7 | h7
    · rcases hrow_dichot 8 (by decide) with h8 | h8
      · exact absurd (hI₁.inj_col 0 (Fin.ext ((h7 0).trans (h8 0).symm))) (by decide)
      · exact ⟨8, by decide, h8⟩
    · exact ⟨7, by decide, h7⟩
  obtain ⟨j₁, hj₁_ge, hj₁_H⟩ := hex_j₁
  obtain ⟨i₁, hi₁_ge, hi₁_H⟩ := hex_i₁
  let highSet : Finset (Fin 16) :=
    (Finset.univ.filter fun c : Fin 16 ↦ 8 ≤ c.val) \
      Finset.univ.image (fun a : Fin 7 ↦ M₁ (f7Ten a) j₁)
  have hhigh_card : highSet.card = 1 := by
    have hsub : Finset.univ.image (fun a : Fin 7 ↦ M₁ (f7Ten a) j₁) ⊆
        Finset.univ.filter (fun c : Fin 16 ↦ 8 ≤ c.val) := fun c hc ↦ by
      rcases Finset.mem_image.mp hc with ⟨a, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁_H a⟩
    have hinj : Function.Injective (fun a : Fin 7 ↦ M₁ (f7Ten a) j₁) := fun a₁ a₂ h ↦
      Fin.ext (by simpa [f7Ten] using congrArg Fin.val (hI₁.inj_col j₁ h))
    have h1 := Finset.card_sdiff_add_card_eq_card hsub
    have hfilt : (Finset.univ.filter fun c : Fin 16 ↦ 8 ≤ c.val).card = 8 := by decide
    dsimp only [highSet]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hfilt] at h1
    omega
  obtain ⟨c₈, hc₈_eq⟩ := Finset.card_eq_one.mp hhigh_card
  have hc₈_mem : c₈ ∈ highSet := hc₈_eq ▸ Finset.mem_singleton_self c₈
  have hc₈_ge : 8 ≤ c₈.val := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hc₈_mem).1).2
  have hc₈_ne : ∀ a : Fin 7, M₁ (f7Ten a) j₁ ≠ c₈ := fun a h ↦
    (Finset.mem_sdiff.mp hc₈_mem).2 (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a))
  let g8 : Fin 8 → Fin 16 := fun x ↦
    if hx : x = w₀ then c₈
    else M₁ (f7Ten (Classical.choose ((hor_u₀ x).resolve_left hx))) j₁
  have hg8_u₀ : ∀ a : Fin 7, g8 (u₀ a) = M₁ (f7Ten a) j₁ := fun a ↦ by
    dsimp only [g8]
    have hne : u₀ a ≠ w₀ := hw₀_not a
    simp only [hne, ↓reduceDIte]
    rw [hu₀_inj (Classical.choose_spec ((hor_u₀ (u₀ a)).resolve_left hne))]
  have hg8_w₀ : g8 w₀ = c₈ := by simp [g8]
  have hg8_inj : Function.Injective g8 := fun x₁ x₂ h ↦ by
    rcases hor_u₀ x₁ with rfl | ⟨a₁, rfl⟩ <;> rcases hor_u₀ x₂ with rfl | ⟨a₂, rfl⟩
    · rfl
    · rw [hg8_w₀, hg8_u₀] at h; exact absurd h.symm (hc₈_ne a₂)
    · rw [hg8_u₀, hg8_w₀] at h; exact absurd h (hc₈_ne a₁)
    · rw [hg8_u₀, hg8_u₀] at h
      congr 1; exact Fin.ext (by simpa [f7Ten] using congrArg Fin.val (hI₁.inj_col j₁ h))
  have hg8_ge : ∀ x : Fin 8, 8 ≤ (g8 x).val := fun x ↦ by
    rcases hor_u₀ x with rfl | ⟨a, rfl⟩ <;>
      [rw [hg8_w₀]; rw [hg8_u₀]] <;> [exact hc₈_ge; exact hj₁_H a]
  obtain ⟨σ₂, hσ₂_lt, hσ₂_eq⟩ := perm_fin16_block 8 8 (by decide) g8 hg8_inj hg8_ge
  let M : Matrix (Fin 10) (Fin 10) (Fin 16) := M₁.map σ₂
  have hI : M.IsIntercalate := hI₁.map σ₂.injective
  have h8_xor : ∀ x : Fin 8, 8 + x.val = 8 ^^^ x.val := by decide
  have hσ₂_ge8 : ∀ c : Fin 16, 8 ≤ c.val → 8 ≤ (σ₂ c).val := fun c hc ↦ by
    by_contra hlt
    have heq := σ₂.injective (hσ₂_lt (σ₂ c) (by omega))
    omega
  have hM_7x7 : ∀ a b : Fin 7, (M (f7Ten a) (f7Ten b)).val = (u₀ a).val ^^^ (u₀ b).val :=
    fun a b ↦ by
      change (σ₂ (M₁ (f7Ten a) (f7Ten b))).val = _
      rw [hσ₂_lt _ (hM₁_7x7 a b ▸ Nat.xor_lt_two_pow (n := 3) (u₀ a).isLt (u₀ b).isLt)]
      exact hM₁_7x7 a b
  have hMT_7x7 : ∀ a b : Fin 7, (Mᵀ (f7Ten a) (f7Ten b)).val = (u₀ a).val ^^^ (u₀ b).val :=
    fun a b ↦ (hM_7x7 b a).trans (Nat.xor_comm _ _)
  have hM_aj₁ : ∀ a : Fin 7, (M (f7Ten a) j₁).val = (u₀ a).val ^^^ 8 := fun a ↦ by
    change (σ₂ (M₁ (f7Ten a) j₁)).val = _
    rw [← hg8_u₀ a, hσ₂_eq (u₀ a)]
    change 8 + (u₀ a).val = (u₀ a).val ^^^ 8
    rw [h8_xor (u₀ a), Nat.xor_comm]
  have hMT_j₁0 : (Mᵀ j₁ 0).val = 8 := by
    have h := hM_aj₁ 0
    rw [hu0v, Nat.zero_xor] at h
    exact h
  have hMT_j₁ : ∀ b : Fin 7, (Mᵀ j₁ (f7Ten b)).val = (Mᵀ j₁ 0).val ^^^ (u₀ b).val := fun b ↦ by
    change (M (f7Ten b) j₁).val = _
    rw [hM_aj₁ b, hMT_j₁0, Nat.xor_comm]
  have hj₁_0_ge8 : 8 ≤ (Mᵀ j₁ 0).val := by omega
  have hcol_M := fun (j : Fin 10) (hj : 7 ≤ j.val) ↦
    seven_block_col_dichot hI hu₀_inj hor_u₀ hM_7x7 hj
  have hrow_M : ∀ i : Fin 10, 7 ≤ i.val →
      (∀ b : Fin 7, (M i (f7Ten b)).val = w₀.val ^^^ (u₀ b).val) ∨
      (∀ b : Fin 7, 8 ≤ (M i (f7Ten b)).val) := fun i hi ↦ by
    rcases seven_block_col_dichot hI.transpose hu₀_inj hor_u₀ hMT_7x7 hi with hW | hH
    · exact Or.inl fun b ↦ (hW b).trans (Nat.xor_comm _ _)
    · exact Or.inr hH
  have hi₁_M : ∀ b : Fin 7, 8 ≤ (M i₁ (f7Ten b)).val := fun b ↦ hσ₂_ge8 _ (hi₁_H b)
  have hH_row_eq : ∀ i : Fin 10, 7 ≤ i.val → (∀ b : Fin 7, 8 ≤ (M i (f7Ten b)).val) →
      8 ≤ (M i 0).val ∧ ∀ b : Fin 7, (M i (f7Ten b)).val = (M i 0).val ^^^ (u₀ b).val :=
    fun i _ hHi ↦ by
      have h := seven_block_H_col hI.transpose hu0v hw₀_not hor_u₀ hMT_7x7 hj₁_0_ge8 hMT_j₁ hHi
      exact ⟨h.2.1, fun b ↦ (h.2.2.2 b).trans (Nat.xor_comm _ _)⟩
  have hall_rows_06 : ∀ i : Fin 10, ∀ b : Fin 7,
      (M i (f7Ten b)).val = (M i 0).val ^^^ (u₀ b).val := fun i b ↦ by
    by_cases hi : i.val < 7
    · have h0' : (M i 0).val = (u₀ ⟨i.val, hi⟩).val := by
        have h := hM_7x7 ⟨i.val, hi⟩ 0
        rw [hu0v, Nat.xor_zero] at h
        exact h
      rw [h0']
      exact hM_7x7 ⟨i.val, hi⟩ b
    · rcases hrow_M i (by omega) with hW | hH
      · have h0' : (M i 0).val = w₀.val := by
          have h := hW 0; rw [hu0v, Nat.xor_zero] at h; exact h
        rw [hW b, h0']
      · exact (hH_row_eq i (by omega) hH).2 b
  have hi₁_0_ge8 : 8 ≤ (M i₁ 0).val := (hH_row_eq i₁ hi₁_ge hi₁_M).1
  have hH_col_eq : ∀ j : Fin 10, 7 ≤ j.val → (∀ a : Fin 7, 8 ≤ (M (f7Ten a) j).val) →
      8 ≤ (M 0 j).val ∧ ∀ a : Fin 7, (M (f7Ten a) j).val = (u₀ a).val ^^^ (M 0 j).val :=
    fun j _ hHj ↦ by
      have h := seven_block_H_col hI hu0v hw₀_not hor_u₀ hM_7x7 hi₁_0_ge8
        (hall_rows_06 i₁) hHj
      exact ⟨h.2.1, h.2.2.2⟩
  have hall_cols_06 : ∀ a : Fin 7, ∀ j : Fin 10,
      (M (f7Ten a) j).val = (u₀ a).val ^^^ (M 0 j).val := fun a j ↦ by
    by_cases hj : j.val < 7
    · have h0' : (M 0 j).val = (u₀ ⟨j.val, hj⟩).val := by
        have h := hM_7x7 0 ⟨j.val, hj⟩
        rw [hu0v, Nat.zero_xor] at h
        exact h
      rw [h0']
      exact hM_7x7 a ⟨j.val, hj⟩
    · rcases hcol_M j (by omega) with hW | hH
      · have h0' : (M 0 j).val = w₀.val := by
          have h := hW 0; rw [hu0v, Nat.zero_xor] at h; exact h
        rw [hW a, h0']
      · exact (hH_col_eq j (by omega) hH).2 a
  let u : Fin 10 → Fin 16 := fun i ↦ M i 0
  let v : Fin 10 → Fin 16 := fun j ↦ M 0 j
  refine ⟨u, v, σ₁.trans σ₂, hI.inj_col 0, hI.inj_row 0, fun i j ↦ ?_⟩
  change M i j = dyadicIntercalateMatrix (n := 4) u v i j
  refine Fin.ext ?_
  rw [dyadicIntercalateMatrix_val]
  by_cases hi : i.val < 7
  · have hu_eq : (u i).val = (u₀ ⟨i.val, hi⟩).val := by
      have h := hall_rows_06 i 0
      rw [hu0v, Nat.xor_zero] at h
      exact h.symm.trans (by
        have h2 := hM_7x7 ⟨i.val, hi⟩ 0
        rw [hu0v, Nat.xor_zero] at h2
        exact h2)
    rw [hu_eq]
    exact hall_cols_06 ⟨i.val, hi⟩ j
  · by_cases hj : j.val < 7
    · have hv_eq : (v j).val = (u₀ ⟨j.val, hj⟩).val := by
        have h0j := hM_7x7 0 ⟨j.val, hj⟩
        rw [hu0v, Nat.zero_xor] at h0j; exact h0j
      rw [hv_eq]; exact hall_rows_06 i ⟨j.val, hj⟩
    · rcases hrow_M i (by omega) with hWi | hHi <;> rcases hcol_M j (by omega) with hWj | hHj
      · have hui : (u i).val = w₀.val := by
          have h := hWi 0; rw [hu0v, Nat.xor_zero] at h; exact h
        have hvj : (v j).val = w₀.val := by
          have h := hWj 0; rw [hu0v, Nat.zero_xor] at h; exact h
        have hm00 := hI.intercalate (Fin.ext (hui.trans hvj.symm) : M i 0 = M 0 j)
        have h00_val : (M 0 0).val = 0 := by
          have h := hM_7x7 0 0; rw [hu0v] at h; exact h
        rw [hm00, h00_val, hui, hvj, Nat.xor_self]
      · have hui : (u i).val = w₀.val := by
          have h := hWi 0; rw [hu0v, Nat.xor_zero] at h; exact h
        rw [hui]
        exact seven_block_W_H_cell hI hu₀_inj hu0v hor_u₀ hM_7x7 (by omega)
          (hH_col_eq j (by omega) hHj).1 hWi (hall_cols_06 · j)
      · have hvj : (v j).val = w₀.val := by
          have h := hWj 0; rw [hu0v, Nat.zero_xor] at h; exact h
        have hMT_cell := seven_block_W_H_cell hI.transpose hu₀_inj hu0v hor_u₀ hMT_7x7
          (by omega) (hH_row_eq i (by omega) hHi).1
          (fun a ↦ (hWj a).trans (Nat.xor_comm _ _))
          (fun b ↦ (hall_rows_06 i b).trans (Nat.xor_comm _ _))
        change (Mᵀ j i).val = _
        rw [hMT_cell, hvj, Nat.xor_comm]
      · have h := seven_block_H_col hI hu0v hw₀_not hor_u₀ hM_7x7
          (hH_row_eq i (by omega) hHi).1 (hall_rows_06 i) hHj
        exact h.2.2.1

end BlockAlignment

end Matrix

end
