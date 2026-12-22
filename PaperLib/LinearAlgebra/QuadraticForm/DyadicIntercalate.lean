module

public import PaperLib.LinearAlgebra.QuadraticForm.IntercalateMatrix

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Dyadic Intercalate Matrices and `8 × 8` Octonion Uniqueness

A matrix `M : Matrix α β γ` is *dyadic* of rank `n` if up to injective color relabeling it arises as
`(i, j) ↦ u i ^^^ v j` in `Fin (2 ^ n)` for injective coordinate maps `u : α → Fin (2 ^ n)` and
`v : β → Fin (2 ^ n)`. Every dyadic matrix is intercalate. Conversely, small extremal color-count
bounds force intercalate matrices to embed into elementary abelian `2`-groups:

* Every `8 × 8` intercalate matrix with at most `8` colors is isotopic to the canonical octonion
  bitwise-XOR matrix `Matrix.octonionIntercalateMatrix` on `Fin 8`.
* Every `5 × 5` intercalate matrix uses at least `8` colors (`5 ∘ 5 ≥ 8`).
* Every `10 × 10` dyadic intercalate matrix over `Fin 16` uses all `16` colors (`10 ∘ 10 ≤ 16`).

## Main declarations

* `Matrix.dyadicIntercalateMatrix`, `Matrix.dyadicIntercalateMatrix_val`,
  `Matrix.isIntercalate_dyadicIntercalateMatrix`: bitwise-XOR dyadic intercalate matrices over
  `Fin (2 ^ n)`.
* `Matrix.octonionIntercalateMatrix`, `Matrix.octonionIntercalateMatrix_val`,
  `Matrix.isIntercalate_octonionIntercalateMatrix`,
  `Matrix.colorCount_octonionIntercalateMatrix`,
  `Matrix.octonion_intercalate_eight_eight_unique`: canonical `8 × 8` octonion intercalate matrix
  and uniqueness up to isotopy among `8 × 8` intercalate matrices with `colorCount ≤ 8`.
* `Matrix.five_by_five_colorCount_ge_eight`: every `5 × 5` intercalate matrix has `8 ≤ colorCount`.
* `Matrix.colorCount_dyadicIntercalateMatrix_ten_sixteen`: any `10 × 10` dyadic intercalate matrix
  in `Fin 16` uses all `16` colors.

## References

* Jun Zhu, *On a Conjecture of D. B. Shapiro*, arXiv:2606.10391 (2026) (source licensed under
  CC0 1.0).
-/

public section

namespace Matrix

/-! ### Dyadic intercalate matrices and `8 × 8` octonion uniqueness -/

section DyadicAndOctonion

private lemma xor_inj_left {a b c : ℕ} (h : a ^^^ b = a ^^^ c) : b = c := by
  have h' := congrArg (a ^^^ ·) h
  simpa [← Nat.xor_assoc] using h'

private lemma xor_inj_right {a b c : ℕ} (h : a ^^^ c = b ^^^ c) : a = b := by
  have h' := congrArg (· ^^^ c) h
  simpa [Nat.xor_assoc] using h'

/-- The dyadic intercalate matrix on `α × β` with colors in `Fin (2 ^ n)` induced by coordinate
maps `u : α → Fin (2 ^ n)` and `v : β → Fin (2 ^ n)` via bitwise XOR `(u i).val ^^^ (v j).val`. -/
@[expose] def dyadicIntercalateMatrix {n : ℕ} {α β : Type*}
    (u : α → Fin (2 ^ n)) (v : β → Fin (2 ^ n)) : Matrix α β (Fin (2 ^ n)) :=
  Matrix.of fun i j ↦ ⟨(u i).val ^^^ (v j).val, Nat.xor_lt_two_pow (u i).isLt (v j).isLt⟩

@[simp]
theorem dyadicIntercalateMatrix_val {n : ℕ} {α β : Type*}
    (u : α → Fin (2 ^ n)) (v : β → Fin (2 ^ n)) (i : α) (j : β) :
    (dyadicIntercalateMatrix u v i j).val = (u i).val ^^^ (v j).val := rfl

/-- For injective coordinate maps `u` and `v`, `Matrix.dyadicIntercalateMatrix u v` is an
intercalate matrix. -/
theorem isIntercalate_dyadicIntercalateMatrix {n : ℕ} {α β : Type*}
    {u : α → Fin (2 ^ n)} {v : β → Fin (2 ^ n)}
    (hu : Function.Injective u) (hv : Function.Injective v) :
    (dyadicIntercalateMatrix u v).IsIntercalate := by
  refine ⟨fun i j₁ j₂ h ↦ ?_, fun j i₁ i₂ h ↦ ?_, fun i j i' j' h ↦ ?_⟩
  · exact hv (Fin.ext (xor_inj_left (by simpa using congrArg Fin.val h)))
  · exact hu (Fin.ext (xor_inj_right (by simpa using congrArg Fin.val h)))
  · have h' : (u i).val ^^^ (v j).val = (u i').val ^^^ (v j').val := by
      simpa using congrArg Fin.val h
    refine Fin.ext ?_
    simp only [dyadicIntercalateMatrix_val]
    calc
      (u i).val ^^^ (v j').val
          = ((u i).val ^^^ (v j).val) ^^^ ((v j).val ^^^ (v j').val) := by
            rw [Nat.xor_assoc, ← Nat.xor_assoc (v j).val, Nat.xor_self, Nat.zero_xor]
      _ = ((u i').val ^^^ (v j').val) ^^^ ((v j).val ^^^ (v j').val) := by rw [h']
      _ = (u i').val ^^^ (v j).val := by
            rw [Nat.xor_comm (v j).val (v j').val, Nat.xor_assoc, ← Nat.xor_assoc (v j').val,
              Nat.xor_self, Nat.zero_xor]

/-- The canonical `8 × 8` octonion intercalate matrix on `Fin 8`, defined by bitwise XOR. -/
@[expose] def octonionIntercalateMatrix : Matrix (Fin 8) (Fin 8) (Fin 8) :=
  dyadicIntercalateMatrix (n := 3) id id

@[simp]
theorem octonionIntercalateMatrix_val (i j : Fin 8) :
    (octonionIntercalateMatrix i j).val = i.val ^^^ j.val := rfl

/-- `Matrix.octonionIntercalateMatrix` is an intercalate matrix. -/
theorem isIntercalate_octonionIntercalateMatrix : octonionIntercalateMatrix.IsIntercalate :=
  isIntercalate_dyadicIntercalateMatrix Function.injective_id Function.injective_id

/-- `Matrix.octonionIntercalateMatrix` uses all `8` colors. -/
theorem colorCount_octonionIntercalateMatrix : octonionIntercalateMatrix.colorCount = 8 := by
  rw [colorCount_def]
  have himg : Finset.univ.image
      (fun p : Fin 8 × Fin 8 ↦ octonionIntercalateMatrix p.1 p.2) = Finset.univ := by
    refine Finset.eq_univ_iff_forall.mpr fun k ↦ ?_
    refine Finset.mem_image.mpr ⟨(0, k), Finset.mem_univ _, ?_⟩
    ext
    simp
  rw [himg, Finset.card_univ, Fintype.card_fin]

private lemma fin8_bit_xor_ne_zero (m : ℕ) (hm : m = 1 ∨ m = 2 ∨ m = 4) (i j : Fin 8) :
    (((i.val ^^^ j.val) &&& m) != 0) = (((i.val &&& m) != 0) != ((j.val &&& m) != 0)) := by
  rcases hm with rfl | rfl | rfl <;> revert i j <;> decide

private lemma fin8_ab2_if {A : Matrix (Fin 8) (Fin 8) (Fin 8)}
    (h0l : ∀ x, A 0 x = x) (h0r : ∀ x, A x 0 = x) (hdiag : ∀ x, A x x = 0)
    (b₁ b₂ : Bool) (g : Fin 8) :
    A (if b₁ then g else 0) (if b₂ then g else 0) = if (b₁ != b₂) then g else 0 := by
  cases b₁ <;> cases b₂ <;> simp [h0l, h0r, hdiag]

/-- Every `8 × 8` intercalate matrix with at most `8` colors is isotopic to
`Matrix.octonionIntercalateMatrix` via row and column permutations and an injective color map. -/
theorem octonion_intercalate_eight_eight_unique {γ : Type*} [DecidableEq γ]
    (M : Matrix (Fin 8) (Fin 8) γ) (hI : M.IsIntercalate) (hc : M.colorCount ≤ 8) :
    ∃ (p q : Equiv.Perm (Fin 8)) (π : Fin 8 → γ),
      Function.Injective π ∧ ∀ i j, M i j = π (octonionIntercalateMatrix (p i) (q j)) := by
  let π₀ : Fin 8 → γ := M 0
  have hπ₀ : Function.Injective π₀ := hI.inj_row 0
  have himg_row0 : Finset.univ.image (M 0) =
      Finset.univ.image (fun ij : Fin 8 × Fin 8 ↦ M ij.1 ij.2) := by
    refine Finset.eq_of_subset_of_card_le (fun c hc' ↦ ?_) ?_
    · rcases Finset.mem_image.mp hc' with ⟨j, _, rfl⟩
      exact Finset.mem_image.mpr ⟨(0, j), Finset.mem_univ _, rfl⟩
    · rw [Finset.card_image_of_injective _ hπ₀, Finset.card_univ, Fintype.card_fin]
      exact hc
  have hmem_row0 : ∀ i j, ∃ k : Fin 8, M i j = π₀ k := by
    intro i j
    have hm : M i j ∈ Finset.univ.image (M 0) := by
      rw [himg_row0]
      exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
    rcases Finset.mem_image.mp hm with ⟨k, _, hk⟩
    exact ⟨k, hk.symm⟩
  let N : Matrix (Fin 8) (Fin 8) (Fin 8) := Matrix.of fun i j ↦ (hmem_row0 i j).choose
  have hN_eq : ∀ i j, π₀ (N i j) = M i j := fun i j ↦ ((hmem_row0 i j).choose_spec).symm
  have hNI : N.IsIntercalate := by
    rw [← isIntercalate_map_iff hπ₀]
    have hmap : N.map π₀ = M := Matrix.ext fun i j ↦ hN_eq i j
    rwa [hmap]
  have hN_row0 : ∀ j, N 0 j = j := fun j ↦ hπ₀ ((hN_eq 0 j).trans rfl)
  let p₀ : Equiv.Perm (Fin 8) :=
    Equiv.ofBijective (fun i ↦ N i 0) (Finite.injective_iff_bijective.mp (hNI.inj_col 0))
  have hp₀_zero : p₀ 0 = 0 := hN_row0 0
  let A : Matrix (Fin 8) (Fin 8) (Fin 8) := N.submatrix p₀.symm id
  have hAI : A.IsIntercalate := hNI.submatrix p₀.symm.injective Function.injective_id
  have hA_row0 : ∀ j, A 0 j = j := by
    intro j
    have hp0 : p₀.symm 0 = 0 := p₀.injective (by simp [hp₀_zero])
    change N (p₀.symm 0) j = j
    rw [hp0, hN_row0]
  have hA_col0 : ∀ i, A i 0 = i := fun i ↦ p₀.apply_symm_apply i
  have hA_diag : ∀ x, A x x = 0 := by
    intro x
    have h1 : A x 0 = A 0 x := by rw [hA_col0, hA_row0]
    have h2 := hAI.intercalate h1
    rwa [hA_row0 0] at h2
  have hA_symm : ∀ x y, A x y = A y x := fun x y ↦
    hAI.intercalate ((hA_diag x).trans (hA_diag y).symm)
  have hA_cancel : ∀ x y, A x (A x y) = y := by
    intro x y
    have h1 : A x y = A 0 (A x y) := (hA_row0 (A x y)).symm
    have h2 := hAI.intercalate h1
    rwa [hA_row0 y] at h2
  have hA_assoc : ∀ x y z, A (A x y) z = A x (A y z) := by
    intro x y z
    have h1 : A x (A x y) = A z (A y z) := by rw [hA_cancel, hA_symm y z, hA_cancel]
    have h2 := hAI.intercalate h1
    rw [hA_symm z (A x y)] at h2
    exact h2.symm
  let g₁ : Fin 8 := 1
  let g₂ : Fin 8 := 2
  let H₄ : Finset (Fin 8) := {0, g₁, g₂, A g₁ g₂}
  have hH₄_card : H₄.card < (Finset.univ : Finset (Fin 8)).card := by
    have hc4 : H₄.card ≤ 4 := le_trans (Finset.card_insert_le _ _)
      (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _)
        (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) _)) _)
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨g₃, _, hg₃_not_mem⟩ := Finset.exists_mem_notMem_of_card_lt_card hH₄_card
  let φ : Fin 8 → Fin 8 := fun k ↦
    A (A (if (k.val &&& 1) != 0 then g₁ else 0)
         (if (k.val &&& 2) != 0 then g₂ else 0))
      (if (k.val &&& 4) != 0 then g₃ else 0)
  have hφ_hom : ∀ i j : Fin 8, φ (octonionIntercalateMatrix i j) = A (φ i) (φ j) := by
    intro i j
    dsimp only [φ, octonionIntercalateMatrix, dyadicIntercalateMatrix, Matrix.of_apply, id_eq]
    rw [fin8_bit_xor_ne_zero 1 (Or.inl rfl) i j,
        fin8_bit_xor_ne_zero 2 (Or.inr (Or.inl rfl)) i j,
        fin8_bit_xor_ne_zero 4 (Or.inr (Or.inr rfl)) i j]
    rw [← fin8_ab2_if hA_row0 hA_col0 hA_diag _ _ g₁,
        ← fin8_ab2_if hA_row0 hA_col0 hA_diag _ _ g₂,
        ← fin8_ab2_if hA_row0 hA_col0 hA_diag _ _ g₃]
    set a₁ := if (i.val &&& 1) != 0 then g₁ else 0
    set b₁ := if (j.val &&& 1) != 0 then g₁ else 0
    set a₂ := if (i.val &&& 2) != 0 then g₂ else 0
    set b₂ := if (j.val &&& 2) != 0 then g₂ else 0
    set a₃ := if (i.val &&& 4) != 0 then g₃ else 0
    set b₃ := if (j.val &&& 4) != 0 then g₃ else 0
    calc
      A (A (A a₁ b₁) (A a₂ b₂)) (A a₃ b₃)
          = A (A (A a₁ a₂) (A b₁ b₂)) (A a₃ b₃) := by
            have hmid : A (A a₁ b₁) (A a₂ b₂) = A (A a₁ a₂) (A b₁ b₂) := by
              rw [hA_assoc a₁ b₁ (A a₂ b₂), ← hA_assoc b₁ a₂ b₂, hA_symm b₁ a₂,
                hA_assoc a₂ b₁ b₂, ← hA_assoc a₁ a₂ (A b₁ b₂)]
            rw [hmid]
      _ = A (A (A a₁ a₂) a₃) (A (A b₁ b₂) b₃) := by
            rw [hA_assoc (A a₁ a₂) (A b₁ b₂) (A a₃ b₃),
              ← hA_assoc (A b₁ b₂) a₃ b₃, hA_symm (A b₁ b₂) a₃,
              hA_assoc a₃ (A b₁ b₂) b₃, ← hA_assoc (A a₁ a₂) a₃ (A (A b₁ b₂) b₃)]
  have hφ_ker : ∀ k : Fin 8, φ k = 0 → k = 0 := by
    intro k hk
    fin_cases k
    · rfl
    · dsimp [φ, g₁] at hk
      rw [hA_col0, hA_col0] at hk
      exact absurd hk (by decide)
    · dsimp [φ, g₂] at hk
      rw [hA_row0, hA_col0] at hk
      exact absurd hk (by decide)
    · dsimp [φ, g₁, g₂] at hk
      rw [hA_col0] at hk
      have heq : g₂ = g₁ := by
        have h1 := congrArg (A g₁) hk
        rwa [hA_cancel, hA_col0] at h1
      exact absurd heq.symm (by decide)
    · dsimp [φ] at hk
      rw [hA_row0, hA_row0] at hk
      exact absurd (hk ▸ Finset.mem_insert_self 0 _) hg₃_not_mem
    · dsimp [φ, g₁] at hk
      rw [hA_col0] at hk
      have hg3 : g₃ = g₁ := by
        have h1 := congrArg (A g₁) hk
        rwa [hA_cancel, hA_col0] at h1
      exact absurd (hg3 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self g₁ _)) hg₃_not_mem
    · dsimp [φ, g₂] at hk
      rw [hA_row0] at hk
      have hg3 : g₃ = g₂ := by
        have h1 := congrArg (A g₂) hk
        rwa [hA_cancel, hA_col0] at h1
      exact absurd (hg3 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_self g₂ _))) hg₃_not_mem
    · dsimp [φ, g₁, g₂] at hk
      have hg3 : g₃ = A g₁ g₂ := by
        have h1 := congrArg (A (A g₁ g₂)) hk
        rwa [hA_cancel, hA_col0] at h1
      exact absurd (hg3 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))) hg₃_not_mem
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    have h0 : φ (octonionIntercalateMatrix i j) = 0 := by
      rw [hφ_hom, hij, hA_diag]
    have hkx := hφ_ker _ h0
    have hv : i.val ^^^ j.val = 0 := by simpa using congrArg Fin.val hkx
    exact Fin.ext (xor_inj_left (by rw [hv, Nat.xor_self]))
  let φPerm : Equiv.Perm (Fin 8) :=
    Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hφ_inj)
  refine ⟨p₀.trans φPerm.symm, φPerm.symm, π₀ ∘ φPerm, hπ₀.comp φPerm.injective, fun i j ↦ ?_⟩
  rw [← hN_eq i j]
  simp only [Function.comp_apply, Equiv.trans_apply]
  congr 1
  have hhom := hφ_hom (φPerm.symm (p₀ i)) (φPerm.symm j)
  have hφ_eq : (⇑φPerm : Fin 8 → Fin 8) = φ := rfl
  rw [hφ_eq, hhom]
  have h1 : φ (φPerm.symm (p₀ i)) = p₀ i := φPerm.apply_symm_apply (p₀ i)
  have h2 : φ (φPerm.symm j) = j := φPerm.apply_symm_apply j
  rw [h1, h2]
  change N i j = N (p₀.symm (p₀ i)) j
  rw [p₀.symm_apply_apply]

/-! ### `5 × 5` color-count lower bound and `10 × 10` dyadic surjectivity -/

/-- Every `5 × 5` intercalate matrix uses at least `8` colors (`5 ∘ 5 ≥ 8`). -/
theorem five_by_five_colorCount_ge_eight {γ : Type*} [DecidableEq γ]
    (M : Matrix (Fin 5) (Fin 5) γ) (hI : M.IsIntercalate) :
    8 ≤ M.colorCount := by
  by_contra hlt
  have hc7 : M.colorCount ≤ 7 := by omega
  let U : Finset γ := Finset.univ.image (fun p : Fin 5 × Fin 5 ↦ M p.1 p.2)
  have hU_card : U.card ≤ 7 := hc7
  let S : Fin 5 → Finset γ := fun i ↦ Finset.univ.image (M i)
  have hS_sub : ∀ i, S i ⊆ U := fun i c hc ↦ by
    rcases Finset.mem_image.mp hc with ⟨j, _, rfl⟩
    exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
  have hS_card : ∀ i, (S i).card = 5 := fun i ↦ by
    rw [Finset.card_image_of_injective _ (hI.inj_row i), Finset.card_univ, Fintype.card_fin]
  have hov4 : ∀ i₁ i₂ : Fin 5, i₁ ≠ i₂ → (S i₁ ∩ S i₂).card = 4 := by
    intro i₁ i₂ hne
    have hev : Even (S i₁ ∩ S i₂).card := hI.even_card_rowInter hne
    have hle5 : (S i₁ ∩ S i₂).card ≤ 5 := by
      rw [← hS_card i₁]
      exact Finset.card_le_card Finset.inter_subset_left
    have hunion : (S i₁ ∪ S i₂).card ≤ 7 :=
      le_trans (Finset.card_le_card (Finset.union_subset (hS_sub i₁) (hS_sub i₂))) hU_card
    have hinc := Finset.card_union_add_card_inter (S i₁) (S i₂)
    rw [hS_card i₁, hS_card i₂] at hinc
    rcases hev with ⟨m, hm⟩
    omega
  have hex_diff : ∀ i : Fin 5, i ≠ 0 → ∃ a ∈ S 0, ∃ b ∈ U \ S 0,
      S i = insert b ((S 0).erase a) := by
    intro i hi
    have hsd1 : (S 0 \ S i).card = 1 := by
      have h1 := Finset.card_sdiff_add_card_inter (S 0) (S i)
      rw [hov4 0 i hi.symm, hS_card 0] at h1
      omega
    have hsd2 : (S i \ S 0).card = 1 := by
      have h1 := Finset.card_sdiff_add_card_inter (S i) (S 0)
      rw [hov4 i 0 hi, hS_card i] at h1
      omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hsd1
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hsd2
    have ha_mem : a ∈ S 0 \ S i := ha ▸ Finset.mem_singleton_self a
    have hb_mem : b ∈ S i \ S 0 := hb ▸ Finset.mem_singleton_self b
    refine ⟨a, (Finset.mem_sdiff.mp ha_mem).1, b,
      Finset.mem_sdiff.mpr ⟨hS_sub i (Finset.mem_sdiff.mp hb_mem).1,
        (Finset.mem_sdiff.mp hb_mem).2⟩, ?_⟩
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hx
      by_cases hx0 : x ∈ S 0
      · refine Or.inr ⟨fun hxa ↦ ?_, hx0⟩
        subst hxa
        exact (Finset.mem_sdiff.mp ha_mem).2 hx
      · left
        have hxb : x ∈ ({b} : Finset γ) := hb ▸ Finset.mem_sdiff.mpr ⟨hx, hx0⟩
        exact Finset.mem_singleton.mp hxb
    · rintro (rfl | ⟨hxa, hx0⟩)
      · exact (Finset.mem_sdiff.mp hb_mem).1
      · by_contra hxi
        have hxa' : x ∈ ({a} : Finset γ) := ha ▸ Finset.mem_sdiff.mpr ⟨hx0, hxi⟩
        exact hxa (Finset.mem_singleton.mp hxa')
  let R₄ : Fin 4 → Fin 5 := fun k ↦ k.succ
  obtain ⟨aFn, bFn, ha_mem, hb_mem, hS_eq⟩ :
      ∃ (aFn bFn : Fin 4 → γ),
        (∀ k, aFn k ∈ S 0) ∧
        (∀ k, bFn k ∈ U \ S 0) ∧
        (∀ k, S (R₄ k) = insert (bFn k) ((S 0).erase (aFn k))) :=
    ⟨fun k ↦ (hex_diff (R₄ k) (Fin.succ_ne_zero k)).choose,
     fun k ↦ (hex_diff (R₄ k) (Fin.succ_ne_zero k)).choose_spec.2.choose,
     fun k ↦ (hex_diff (R₄ k) (Fin.succ_ne_zero k)).choose_spec.1,
     fun k ↦ (hex_diff (R₄ k) (Fin.succ_ne_zero k)).choose_spec.2.choose_spec.1,
     fun k ↦ (hex_diff (R₄ k) (Fin.succ_ne_zero k)).choose_spec.2.choose_spec.2⟩
  have hrem_card : (U \ S 0).card ≤ 2 := by
    have h1 := Finset.card_sdiff_add_card_eq_card (hS_sub 0)
    rw [hS_card 0] at h1
    omega
  have hb_same_imp_a_ne : ∀ k₁ k₂ : Fin 4, k₁ ≠ k₂ → bFn k₁ = bFn k₂ → aFn k₁ ≠ aFn k₂ := by
    intro k₁ k₂ hne hb ha
    have hSi : S (R₄ k₁) = S (R₄ k₂) := by rw [hS_eq k₁, hS_eq k₂, hb, ha]
    have h4 := hov4 (R₄ k₁) (R₄ k₂) (Fin.succ_injective _ |>.ne hne)
    rw [hSi, Finset.inter_self, hS_card] at h4
    omega
  have hb_ne_imp_a_eq : ∀ k₁ k₂ : Fin 4, bFn k₁ ≠ bFn k₂ → aFn k₁ = aFn k₂ := by
    intro k₁ k₂ hb_ne
    have hk_ne : k₁ ≠ k₂ := fun h ↦ hb_ne (congrArg bFn h)
    have h4 := hov4 (R₄ k₁) (R₄ k₂) (Fin.succ_injective _ |>.ne hk_ne)
    have hinter : S (R₄ k₁) ∩ S (R₄ k₂) = ((S 0).erase (aFn k₁)) ∩ ((S 0).erase (aFn k₂)) := by
      rw [hS_eq k₁, hS_eq k₂]
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hx1, hx0⟩, h2 | ⟨hx2, hx0'⟩⟩
        · exact absurd h2 hb_ne
        · exact absurd hx0' (Finset.mem_sdiff.mp (hb_mem k₁)).2
        · subst h2
          exact absurd hx0 (Finset.mem_sdiff.mp (hb_mem k₂)).2
        · exact ⟨⟨hx1, hx0⟩, ⟨hx2, hx0⟩⟩
      · rintro ⟨h1, h2⟩
        exact ⟨Or.inr h1, Or.inr h2⟩
    rw [hinter] at h4
    by_contra ha_ne
    have hsub : ((S 0).erase (aFn k₁)) ∩ ((S 0).erase (aFn k₂)) =
        ((S 0).erase (aFn k₁)).erase (aFn k₂) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨h1, h2, h1.2⟩⟩
    rw [hsub] at h4
    have hc1 : ((S 0).erase (aFn k₁)).card = 4 := by
      rw [Finset.card_erase_of_mem (ha_mem k₁), hS_card 0]
    have hmem2 : aFn k₂ ∈ (S 0).erase (aFn k₁) :=
      Finset.mem_erase.mpr ⟨Ne.symm ha_ne, ha_mem k₂⟩
    rw [Finset.card_erase_of_mem hmem2, hc1] at h4
    omega
  have hex_pair : ∃ k₁ k₂ : Fin 4, k₁ ≠ k₂ ∧ bFn k₁ = bFn k₂ := by
    by_contra hall
    push Not at hall
    have hinj : Function.Injective bFn := fun k₁ k₂ h ↦ by
      by_contra hne
      exact hall k₁ k₂ hne h
    have hle : (Finset.univ.image bFn).card ≤ (U \ S 0).card :=
      Finset.card_le_card fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
        exact hb_mem k
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨k₁, k₂, hk12_ne, hb12⟩ := hex_pair
  by_cases hall_b : ∀ k : Fin 4, bFn k = bFn k₁
  · -- All 4 rows 1..4 share the same single outside color c* = bFn k₁, so U = S 0 ∪ {c*} (6 colors)
    let cStar : γ := bFn k₁
    have hcStar_not0 : cStar ∉ S 0 := (Finset.mem_sdiff.mp (hb_mem k₁)).2
    have hmem_cStar : ∀ k : Fin 4, ∃ j : Fin 5, M (R₄ k) j = cStar := by
      intro k
      have hm : cStar ∈ S (R₄ k) := by
        rw [hS_eq k, hall_b k]
        exact Finset.mem_insert_self _ _
      rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
      exact ⟨j, hj⟩
    obtain ⟨jCol, hjCol_eq⟩ : ∃ jCol : Fin 4 → Fin 5, ∀ k : Fin 4, M (R₄ k) (jCol k) = cStar :=
      ⟨fun k ↦ (hmem_cStar k).choose, fun k ↦ (hmem_cStar k).choose_spec⟩
    have hjCol_inj : Function.Injective jCol := fun p q hpq ↦ by
      have h1 : M (R₄ p) (jCol p) = M (R₄ q) (jCol p) := by
        rw [hjCol_eq p, hpq, hjCol_eq q]
      exact Fin.succ_injective _ (hI.inj_col (jCol p) h1)
    have hrem_col : ((Finset.univ : Finset (Fin 5)) \ Finset.univ.image jCol).card = 1 := by
      have hsub : Finset.univ.image jCol ⊆ Finset.univ := Finset.subset_univ _
      have h1 := Finset.card_sdiff_add_card_eq_card hsub
      rw [Finset.card_image_of_injective _ hjCol_inj] at h1
      simp only [Finset.card_univ, Fintype.card_fin] at h1
      omega
    obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hrem_col
    have hj₀_not_img : ∀ k : Fin 4, jCol k ≠ j₀ := by
      intro k hk
      have hm : j₀ ∈ (Finset.univ : Finset (Fin 5)) \ Finset.univ.image jCol :=
        hj₀ ▸ Finset.mem_singleton_self j₀
      exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩)
    have haFn_ne_c0 : ∀ k : Fin 4, aFn k ≠ M 0 j₀ := by
      intro k hka
      have hm0 : M (R₄ k) j₀ ∈ S 0 := by
        have hm : M (R₄ k) j₀ ∈ S (R₄ k) := Finset.mem_image_of_mem _ (Finset.mem_univ _)
        rw [hS_eq k, hall_b k] at hm
        rcases Finset.mem_insert.mp hm with heq | her
        · exfalso
          exact hj₀_not_img k (hI.inj_row (R₄ k) ((hjCol_eq k).trans heq.symm))
        · exact Finset.mem_of_mem_erase her
      rcases Finset.mem_image.mp hm0 with ⟨j', _, hj'⟩
      have hic := hI.intercalate hj'.symm
      have hmem_k : M 0 j₀ ∈ S (R₄ k) :=
        Finset.mem_image.mpr ⟨j', Finset.mem_univ _, hic⟩
      rw [hS_eq k, hall_b k, hka] at hmem_k
      rcases Finset.mem_insert.mp hmem_k with hc0_eq | her
      · refine hcStar_not0 ?_
        change bFn k₁ ∈ S 0
        rw [← hc0_eq]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ j₀)
      · exact (Finset.mem_erase.mp her).1 rfl
    have haFn_eq : ∀ k : Fin 4, aFn k = M 0 (jCol k) := by
      intro k
      by_contra hne_a
      have hmem_mk : M 0 (jCol k) ∈ S (R₄ k) := by
        rw [hS_eq k]
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨Ne.symm hne_a, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
      rcases Finset.mem_image.mp hmem_mk with ⟨j', _, hj'⟩
      have hic := hI.intercalate hj'
      rw [hjCol_eq k] at hic
      refine hcStar_not0 ?_
      rw [hic]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j')
    have hex_tau0 : ∃ t : Fin 4, M (R₄ 0) (jCol t) = M 0 j₀ := by
      have hm : M 0 j₀ ∈ S (R₄ 0) := by
        rw [hS_eq 0]
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨(haFn_ne_c0 0).symm, Finset.mem_image_of_mem _ (Finset.mem_univ j₀)⟩)
      rcases Finset.mem_image.mp hm with ⟨j', _, hj'⟩
      have hj'_ne : j' ≠ j₀ := fun h ↦ by
        rw [h] at hj'
        exact absurd hj' (hI.inj_col j₀ |>.ne (Fin.succ_ne_zero 0))
      have hj'_in : j' ∈ Finset.univ.image jCol := by
        by_contra hnot
        have hm' : j' ∈ (Finset.univ : Finset (Fin 5)) \ Finset.univ.image jCol :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
        rw [hj₀] at hm'
        exact hj'_ne (Finset.mem_singleton.mp hm')
      rcases Finset.mem_image.mp hj'_in with ⟨t, _, rfl⟩
      exact ⟨t, hj'⟩
    obtain ⟨τ₀, hτ₀⟩ := hex_tau0
    have hτ₀_ne : τ₀ ≠ 0 := fun h ↦ by
      rw [h, hjCol_eq 0] at hτ₀
      refine hcStar_not0 ?_
      rw [hτ₀]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j₀)
    have hsym : ∀ p q : Fin 4, M (R₄ p) (jCol q) = M (R₄ q) (jCol p) := fun p q ↦
      hI.intercalate ((hjCol_eq p).trans (hjCol_eq q).symm)
    have hex_q12_gen : ∀ t : Fin 4, t ≠ 0 → ∃ q₁ q₂ : Fin 4, q₁ ≠ 0 ∧ q₁ ≠ t ∧
        ∀ x : Fin 4, x = 0 ∨ x = t ∨ x = q₁ ∨ x = q₂ := by decide
    obtain ⟨q₁, q₂, hq1_0, hq1_t, hcov4⟩ := hex_q12_gen τ₀ hτ₀_ne
    have hforce : ∀ p : Fin 4, (p = 0 ∨ p = τ₀) →
        M (R₄ p) (jCol q₁) = M 0 (jCol q₂) := by
      intro p hp
      have hp_tau : ∃ p' : Fin 4, (p' = 0 ∨ p' = τ₀) ∧
          M (R₄ p) (jCol p') = M 0 j₀ := by
        rcases hp with hp0 | hpt
        · rw [hp0]; exact ⟨τ₀, Or.inr rfl, hτ₀⟩
        · rw [hpt]; exact ⟨0, Or.inl rfl, (hsym τ₀ 0).trans hτ₀⟩
      obtain ⟨p', hp'_or, hp'_c0⟩ := hp_tau
      have hmem_S0 : M (R₄ p) (jCol q₁) ∈ S 0 := by
        have hm : M (R₄ p) (jCol q₁) ∈ S (R₄ p) :=
          Finset.mem_image_of_mem _ (Finset.mem_univ _)
        rw [hS_eq p, hall_b p] at hm
        rcases Finset.mem_insert.mp hm with heq | her
        · exfalso
          have hqp : jCol q₁ = jCol p := hI.inj_row (R₄ p) (heq.trans (hjCol_eq p).symm)
          have hqp' : q₁ = p := hjCol_inj hqp
          rcases hp with hp0 | hpt
          · exact hq1_0 (hqp'.trans hp0)
          · exact hq1_t (hqp'.trans hpt)
        · exact Finset.mem_of_mem_erase her
      rcases Finset.mem_image.mp hmem_S0 with ⟨j', _, hj'⟩
      have hj'_ne_j0 : j' ≠ j₀ := fun h ↦ by
        rw [h] at hj'
        have hcol_eq : jCol q₁ = jCol p' := hI.inj_row (R₄ p) (hj'.symm.trans hp'_c0.symm)
        have hqq : q₁ = p' := hjCol_inj hcol_eq
        rcases hp'_or with hp'0 | hp't
        · exact hq1_0 (hqq.trans hp'0)
        · exact hq1_t (hqq.trans hp't)
      have hj'_in : j' ∈ Finset.univ.image jCol := by
        by_contra hnot
        have hm' : j' ∈ (Finset.univ : Finset (Fin 5)) \ Finset.univ.image jCol :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
        rw [hj₀] at hm'
        exact hj'_ne_j0 (Finset.mem_singleton.mp hm')
      rcases Finset.mem_image.mp hj'_in with ⟨x, _, rfl⟩
      rcases hcov4 x with hx0 | hxt | hxq1 | hxq2
      · exfalso
        rw [hx0] at hj'
        rcases hp with hp0 | hpt
        · rw [hp0] at hj'
          have hnot_mem : aFn 0 ∉ S (R₄ 0) := by
            rw [hS_eq 0, hall_b 0]
            intro hm
            rcases Finset.mem_insert.mp hm with heq | her
            · refine hcStar_not0 ?_
              change bFn k₁ ∈ S 0
              rw [← heq]
              exact ha_mem 0
            · exact (Finset.mem_erase.mp her).1 rfl
          rw [haFn_eq 0, hj'] at hnot_mem
          exact hnot_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        · rw [hpt] at hj'
          have hic := hI.intercalate hj'.symm
          rw [← hsym 0 τ₀, hτ₀] at hic
          exact hj₀_not_img q₁ (hI.inj_row 0 hic.symm)
      · exfalso
        rw [hxt] at hj'
        rcases hp with hp0 | hpt
        · rw [hp0] at hj'
          have hic := hI.intercalate hj'.symm
          rw [hτ₀] at hic
          exact hj₀_not_img q₁ (hI.inj_row 0 hic.symm)
        · rw [hpt] at hj'
          have hnot_mem : aFn τ₀ ∉ S (R₄ τ₀) := by
            rw [hS_eq τ₀, hall_b τ₀]
            intro hm
            rcases Finset.mem_insert.mp hm with heq | her
            · refine hcStar_not0 ?_
              change bFn k₁ ∈ S 0
              rw [← heq]
              exact ha_mem τ₀
            · exact (Finset.mem_erase.mp her).1 rfl
          rw [haFn_eq τ₀, hj'] at hnot_mem
          exact hnot_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · exfalso
        rw [hxq1] at hj'
        exact absurd hj'.symm (hI.inj_col (jCol q₁) |>.ne (Fin.succ_ne_zero p))
      · rw [hxq2] at hj'
        exact hj'.symm
    have heq0 := hforce 0 (Or.inl rfl)
    have heqt := hforce τ₀ (Or.inr rfl)
    exact hτ₀_ne (Fin.succ_injective _ (hI.inj_col (jCol q₁) (heqt.trans heq0.symm)))
  · push Not at hall_b
    obtain ⟨k₃, hk₃⟩ := hall_b
    have ha13 : aFn k₃ = aFn k₁ := hb_ne_imp_a_eq k₃ k₁ hk₃
    have ha23 : aFn k₃ = aFn k₂ := hb_ne_imp_a_eq k₃ k₂ (hb12 ▸ hk₃)
    exact hb_same_imp_a_ne k₁ k₂ hk12_ne hb12 (ha13.symm.trans ha23)

/-- Any `10 × 10` dyadic intercalate matrix over `Fin 16` with injective row and column coordinate
maps uses all `16` colors. -/
theorem colorCount_dyadicIntercalateMatrix_ten_sixteen
    {u v : Fin 10 → Fin 16} (hu : Function.Injective u) (hv : Function.Injective v) :
    (dyadicIntercalateMatrix (n := 4) u v).colorCount = 16 := by
  rw [colorCount_def]
  have himg : Finset.univ.image
      (fun p : Fin 10 × Fin 10 ↦ dyadicIntercalateMatrix (n := 4) u v p.1 p.2) = Finset.univ := by
    refine Finset.eq_univ_iff_forall.mpr fun z ↦ ?_
    let A : Finset (Fin 16) := Finset.univ.image u
    let shiftV : Fin 10 → Fin 16 := fun j ↦
      ⟨(v j).val ^^^ z.val, Nat.xor_lt_two_pow (n := 4) (v j).isLt z.isLt⟩
    have hshift_inj : Function.Injective shiftV := fun j₁ j₂ h ↦
      hv (Fin.ext (xor_inj_right (by simpa [shiftV] using congrArg Fin.val h)))
    let B : Finset (Fin 16) := Finset.univ.image shiftV
    have hA : A.card = 10 := by
      rw [Finset.card_image_of_injective _ hu, Finset.card_univ, Fintype.card_fin]
    have hB : B.card = 10 := by
      rw [Finset.card_image_of_injective _ hshift_inj, Finset.card_univ, Fintype.card_fin]
    have hunion : (A ∪ B).card ≤ 16 :=
      le_trans (Finset.card_le_univ _) (by simp)
    have hinc := Finset.card_union_add_card_inter A B
    have hpos : 0 < (A ∩ B).card := by omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    rcases Finset.mem_inter.mp hw with ⟨hwA, hwB⟩
    rcases Finset.mem_image.mp hwA with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hwB with ⟨j, _, hj⟩
    refine Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, ?_⟩
    have hv_eq : (v j).val ^^^ z.val = (u i).val := congrArg Fin.val hj
    refine Fin.ext ?_
    change (u i).val ^^^ (v j).val = z.val
    calc
      (u i).val ^^^ (v j).val = ((v j).val ^^^ z.val) ^^^ (v j).val := by rw [hv_eq]
      _ = z.val := by rw [Nat.xor_comm (v j).val z.val, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  rw [himg, Finset.card_univ, Fintype.card_fin]
  rfl

end DyadicAndOctonion

end Matrix

end
