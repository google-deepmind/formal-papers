module

public import Mathlib.GroupTheory.Perm.Fin
public import PaperLib.Algebra.NonAssociative.PreLie.MatsushimaNijenhuis

import Mathlib.Algebra.BigOperators.Module

/-!
# Block-Swap Permutations and Signed Unshuffle Identities

This module develops block-swap permutations on finite ordinals and signed summation identities
over 2-block and 3-block unshuffles used in graded pre-Lie and Gerstenhaber/Matsushima--Nijenhuis
cochain complexes:

1. **Domain-extended permutations and cycle signs**: `embedPerm`, `sign_embedPerm`,
   `embedPerm_apply_image`, `embedPerm_apply_not_mem`, and `sign_cycleRange_fin`.
2. **Block-swap permutations**: `blockSwapPerm`, `blockSwapPerm_castAdd`,
   `blockSwapPerm_natAdd`, and `sign_blockSwapPerm`.
3. **Three-block unshuffle associativity and block-exchange identities**:
   `sum_unshuffle3_eq_left`, `sum_unshuffle3_eq_right`, and `sum_unshuffle2_swap_blocks`.

## Main declarations

- `PreLie.embedPerm`, `PreLie.sign_embedPerm`, `PreLie.embedPerm_apply_image`,
  `PreLie.embedPerm_apply_not_mem`, `PreLie.sign_cycleRange_fin`, `PreLie.cycleRange_inv_zero`,
  `PreLie.cycleRange_inv_succ`, `PreLie.cycleRange_inv_finCongr`.
- `PreLie.blockSwapPerm`, `PreLie.blockSwapPerm_castAdd`, `PreLie.blockSwapPerm_natAdd`,
  `PreLie.sign_blockSwapPerm`.
- `PreLie.sum_unshuffle3_eq_left`, `PreLie.sum_unshuffle3_eq_right`,
  `PreLie.sum_unshuffle2_swap_blocks`.

## References

* Shanshan Liu, Liangyun Chen, *Deformations and abelian extensions of compatible pre-Lie
  algebras*, arXiv:2302.07178 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PreLie

section BlockUnshuffle

private lemma negOnePow_even_mul_two (a : ℕ) : (-1 : ℤ) ^ (2 * a) = 1 := by
  rw [pow_mul]; norm_num

private lemma negOnePow_mod_two_eq {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, h, pow_add, pow_add,
    negOnePow_even_mul_two, negOnePow_even_mul_two]

/-- Extend a permutation `σ : Equiv.Perm (Fin m)` along an embedding `ι : Fin m ↪ Fin n`,
fixing all elements outside `Set.range ι`. -/
noncomputable def embedPerm {m n : ℕ} (ι : Fin m ↪ Fin n) (σ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin n) := by
  classical
  exact σ.extendDomain (Equiv.ofInjective ι ι.injective)

/-- Extending a permutation along an embedding preserves its sign. -/
theorem sign_embedPerm {m n : ℕ} (ι : Fin m ↪ Fin n) (σ : Equiv.Perm (Fin m)) :
    Equiv.Perm.sign (embedPerm ι σ) = Equiv.Perm.sign σ := by
  classical
  unfold embedPerm
  exact Equiv.Perm.sign_extendDomain σ (Equiv.ofInjective ι ι.injective)

/-- On elements in the image of `ι`, `embedPerm ι σ` acts via `σ`. -/
theorem embedPerm_apply_image {m n : ℕ} (ι : Fin m ↪ Fin n) (σ : Equiv.Perm (Fin m))
    (i : Fin m) : embedPerm ι σ (ι i) = ι (σ i) := by
  classical
  unfold embedPerm
  exact Equiv.Perm.extendDomain_apply_image σ (Equiv.ofInjective ι ι.injective) i

/-- Outside the image of `ι`, `embedPerm ι σ` acts as the identity. -/
theorem embedPerm_apply_not_mem {m n : ℕ} (ι : Fin m ↪ Fin n) (σ : Equiv.Perm (Fin m))
    {x : Fin n} (hx : x ∉ Set.range ι) : embedPerm ι σ x = x := by
  classical
  unfold embedPerm
  exact Equiv.Perm.extendDomain_apply_not_subtype σ (Equiv.ofInjective ι ι.injective) hx

private lemma fin_cycleRange_of_lt {n : ℕ} [NeZero n] {i x : Fin n} (h : x < i) :
    Fin.cycleRange i x = x + 1 := by
  simp [Fin.cycleRange_apply, h]

private lemma fin_cycleRange_of_gt {n : ℕ} [NeZero n] {i x : Fin n} (h : i < x) :
    Fin.cycleRange i x = x := by
  simp [Fin.cycleRange_apply, ne_of_gt h, not_lt_of_gt h]

/-- The sign of the prefix cycle `Fin.cycleRange i` on `Fin n` is `(-1)^(i : ℕ)`. -/
theorem sign_cycleRange_fin : ∀ {n : ℕ} [NeZero n] (i : Fin n),
    (Equiv.Perm.sign (Fin.cycleRange i) : ℤ) = (-1 : ℤ) ^ (i : ℕ)
  | 0, _, i => Fin.elim0 i
  | _ + 1, _, ⟨0, _⟩ => by simp
  | m + 1, _, ⟨k + 1, hk⟩ => by
    let a : Fin (m + 1) := ⟨k, by omega⟩
    let b : Fin (m + 1) := ⟨k + 1, hk⟩
    have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
    have hlt_ab : a < b := by simp [a, b, Fin.lt_def]
    have hcyc : Fin.cycleRange b = Fin.cycleRange a * Equiv.swap a b := by
      ext x
      simp only [Equiv.Perm.coe_mul, Function.comp_apply]
      by_cases hxa : x = a
      · rw [hxa, Equiv.swap_apply_left, fin_cycleRange_of_lt hlt_ab,
          fin_cycleRange_of_gt hlt_ab]
        simp [a, b, Fin.val_add]; omega
      · by_cases hxb : x = b
        · rw [hxb, Equiv.swap_apply_right, Fin.cycleRange_self, Fin.cycleRange_self]
        · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
          by_cases hxlt : x.val < k
          · have hx_a : x < a := by simp only [a, Fin.lt_def]; exact hxlt
            have hx_b : x < b := lt_trans hx_a hlt_ab
            rw [fin_cycleRange_of_lt hx_b, fin_cycleRange_of_lt hx_a]
          · have ha_x : a < x :=
              lt_of_le_of_ne (by simp [a, Fin.le_def]; omega) (Ne.symm hxa)
            have hb_x : b < x :=
              lt_of_le_of_ne (by simp [b, Fin.le_def]; omega) (Ne.symm hxb)
            rw [fin_cycleRange_of_gt hb_x, fin_cycleRange_of_gt ha_x]
    rw [hcyc, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab, Units.val_mul,
      Units.val_neg, Units.val_one, sign_cycleRange_fin a]
    simp only [a, pow_succ]

/-- The inverse prefix cycle `(Fin.cycleRange i)⁻¹` sends `0` to `i`. -/
theorem cycleRange_inv_zero {n : ℕ} [NeZero n] (i : Fin n) :
    (Fin.cycleRange i)⁻¹ 0 = i :=
  (Fin.cycleRange i).symm_apply_eq.mpr (Fin.cycleRange_self i).symm

/-- On positive indices `k.succ`, `(Fin.cycleRange i)⁻¹` acts as `i.succAbove k`. -/
theorem cycleRange_inv_succ {p : ℕ} (i : Fin (p + 1)) (k : Fin p) :
    (Fin.cycleRange i)⁻¹ k.succ = i.succAbove k := by
  apply (Fin.cycleRange i).symm_apply_eq.mpr
  rw [Fin.cycleRange_apply]
  by_cases hk : k.val < i.val
  · have h1 : i.succAbove k = k.castSucc :=
      Fin.succAbove_of_castSucc_lt i k (by simp only [Fin.lt_def, Fin.val_castSucc]; exact hk)
    rw [h1]
    split_ifs with h1' h2'
    · exact Fin.ext (by simp)
    · exfalso; have := congrArg Fin.val h2'; simp at this; omega
    · exfalso; apply h1'; simp only [Fin.lt_def, Fin.val_castSucc]; exact hk
  · have h1 : i.succAbove k = k.succ :=
      Fin.succAbove_of_le_castSucc i k (by simp [Fin.le_def]; omega)
    rw [h1]
    split_ifs with h1' h2'
    · exfalso; simp only [Fin.lt_def, Fin.val_succ] at h1'; omega
    · exfalso; have := congrArg Fin.val h2'; simp at this; omega
    · rfl

/-- Transport `(Fin.cycleRange _)⁻¹` along `finCongr`. -/
theorem cycleRange_inv_finCongr {m n : ℕ} [NeZero n] (h : m = n)
    (i : Fin n) (x : Fin n) :
    (Fin.cycleRange ((finCongr h).symm i))⁻¹ ((finCongr h).symm x) =
      (finCongr h).symm ((Fin.cycleRange i)⁻¹ x) := by
  subst h; rfl

/-- The permutation on `Fin (a + b)` swapping the prefix block of size `a` past the suffix
block of size `b` while preserving internal order in each block. -/
def blockSwapPerm (a b : ℕ) : Equiv.Perm (Fin (a + b)) :=
  (finAddFlip (m := a) (n := b)).trans (finCongr (Nat.add_comm b a))

/-- Action of `blockSwapPerm a b` on the left block `Fin.castAdd b i`. -/
theorem blockSwapPerm_castAdd (a b : ℕ) (i : Fin a) :
    blockSwapPerm a b (Fin.castAdd b i) =
      finCongr (Nat.add_comm b a) (Fin.natAdd b i) := by
  ext; simp [blockSwapPerm]

/-- Action of `blockSwapPerm a b` on the right block `Fin.natAdd a j`. -/
theorem blockSwapPerm_natAdd (a b : ℕ) (j : Fin b) :
    blockSwapPerm a b (Fin.natAdd a j) =
      finCongr (Nat.add_comm b a) (Fin.castAdd a j) := by
  ext; simp [blockSwapPerm]

/-- The sign of the block-swap permutation `blockSwapPerm a b` is `(-1)^(a * b)`. -/
theorem sign_blockSwapPerm : ∀ (a b : ℕ),
    (Equiv.Perm.sign (blockSwapPerm a b) : ℤ) = (-1 : ℤ) ^ (a * b)
  | 0, b => by
    have h1 : blockSwapPerm 0 b = 1 := by
      refine Equiv.ext fun x ↦ ?_
      dsimp [blockSwapPerm, finAddFlip]
      cases h : finSumFinEquiv.symm x with
      | inl i => exact Fin.elim0 i
      | inr j =>
        rw [← Equiv.apply_symm_apply finSumFinEquiv x, h]
        exact Fin.ext (by simp [finSumFinEquiv])
    simp [h1]
  | a + 1, b => by
    let lastB : Fin (1 + b) := finCongr (Nat.add_comm b 1) (Fin.last b)
    let ιR : Fin (1 + b) ↪ Fin (a + 1 + b) :=
      (Fin.natAddEmb a).trans (finCongr (by omega : a + (1 + b) = a + 1 + b)).toEmbedding
    let cyc : Equiv.Perm (Fin (a + 1 + b)) :=
      (embedPerm ιR (Fin.cycleRange lastB))⁻¹
    let ιL : Fin (a + b) ↪ Fin (a + 1 + b) :=
      (Fin.castAddEmb 1).trans (finCongr (by omega : a + b + 1 = a + 1 + b)).toEmbedding
    have hdecomp : blockSwapPerm (a + 1) b = embedPerm ιL (blockSwapPerm a b) * cyc := by
      refine Equiv.ext fun x ↦ ?_
      by_cases hx_lt : x.val < a
      · let i' : Fin a := ⟨x.val, hx_lt⟩
        have hx_eq : x = Fin.castAdd b i'.castSucc := Fin.ext rfl
        rw [hx_eq]
        have h1 : cyc (Fin.castAdd b i'.castSucc) = ιL (Fin.castAdd b i') := by
          rw [Equiv.Perm.inv_eq_iff_eq, embedPerm_apply_not_mem]
          · ext; simp [ιL]
          · rintro ⟨y, hy⟩; have := congrArg Fin.val hy; simp [ιL, ιR] at this; omega
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, h1, embedPerm_apply_image,
          blockSwapPerm_castAdd]
        ext; simp [ιL]
      · by_cases hx_eq_a : x.val = a
        · have hx_eq : x = Fin.castAdd b (Fin.last a) := Fin.ext hx_eq_a
          rw [hx_eq]
          have h1 : cyc (Fin.castAdd b (Fin.last a)) =
              finCongr (Nat.add_comm b (a + 1)) (Fin.natAdd b (Fin.last a)) := by
            rw [Equiv.Perm.inv_eq_iff_eq]
            have heq : finCongr (Nat.add_comm b (a + 1)) (Fin.natAdd b (Fin.last a)) =
                ιR lastB := Fin.ext (by dsimp [ιR, lastB]; simp; omega)
            rw [heq, embedPerm_apply_image, Fin.cycleRange_self]
            exact Fin.ext (by dsimp [ιR]; simp)
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, h1, blockSwapPerm_castAdd]
          rw [embedPerm_apply_not_mem]
          rintro ⟨y, hy⟩; have := congrArg Fin.val hy; simp [ιL] at this; omega
        · let j : Fin b := ⟨x.val - (a + 1), by omega⟩
          have hx_eq : x = Fin.natAdd (a + 1) j := Fin.ext (by simp [j]; omega)
          rw [hx_eq]
          have h1 : cyc (Fin.natAdd (a + 1) j) = ιL (Fin.natAdd a j) := by
            rw [Equiv.Perm.inv_eq_iff_eq]
            have heq : ιL (Fin.natAdd a j) =
                ιR (finCongr (Nat.add_comm b 1) (Fin.castAdd 1 j)) :=
              Fin.ext (by dsimp [ιL, ιR]; simp)
            have hlt : finCongr (Nat.add_comm b 1) (Fin.castAdd 1 j) < lastB := by
              rw [Fin.lt_def]; dsimp [lastB]; simp
            rw [heq, embedPerm_apply_image, fin_cycleRange_of_lt hlt]
            apply Fin.ext; dsimp [ιR]
            simp only [finCongr_apply, Fin.natAddEmb_apply, Fin.val_natAdd,
              Fin.val_add, Fin.val_cast, Fin.val_castAdd]
            have h1 : ((1 : Fin (1 + b)) : ℕ) = 1 := by
              rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
            rw [h1, Nat.mod_eq_of_lt (by omega)]; omega
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, h1, embedPerm_apply_image,
            blockSwapPerm_natAdd]
          ext; simp [ιL]
    have ih := sign_blockSwapPerm a b
    rw [hdecomp, Equiv.Perm.sign_mul, sign_embedPerm, Units.val_mul, ih]
    simp only [cyc, map_inv, sign_embedPerm, sign_cycleRange_fin,
      Int.units_inv_eq_self, lastB, finCongr_apply, Fin.val_cast, Fin.val_last]
    rw [← pow_add]
    exact negOnePow_mod_two_eq (by
      have : (a + 1) * b = a * b + b := by ring
      omega)

private noncomputable def factorUnshuffleLeft {a b : ℕ} (ρ : Equiv.Perm (Fin (a + b)))
    (hb : StrictMono (fun k : Fin b ↦ ρ (Fin.natAdd a k))) :
    { p : Equiv.Perm (Fin (a + b)) × Equiv.Perm (Fin a) //
      p.1 ∈ unshuffle2Finset a b ∧
      ρ = p.1 * embedPerm (Fin.castAddEmb b) p.2 } := by
  classical
  let S₀ : Finset (Fin (a + b)) :=
    Finset.univ.image (fun m : Fin a ↦ ρ (Fin.castAdd b m))
  have hinj_cast : Function.Injective (fun m : Fin a ↦ ρ (Fin.castAdd b m)) :=
    fun x y h ↦ Fin.ext (by simpa using congrArg Fin.val (ρ.injective h))
  have hS₀ : S₀.card = a := by
    rw [Finset.card_image_of_injective _ hinj_cast, Finset.card_fin]
  let e₀ : Fin a ↪o Fin (a + b) := S₀.orderEmbOfFin hS₀
  let f₁ : Fin (a + b) → Fin (a + b) :=
    Fin.addCases (fun m ↦ e₀ m) (fun k ↦ ρ (Fin.natAdd a k))
  have hf₁ : Function.Injective f₁ := by
    intro x y hxy
    by_cases hx : x.val < a <;> by_cases hy : y.val < a
    · let m₁ : Fin a := ⟨x.val, hx⟩
      let m₂ : Fin a := ⟨y.val, hy⟩
      have hx_eq : x = Fin.castAdd b m₁ := Fin.ext rfl
      have hy_eq : y = Fin.castAdd b m₂ := Fin.ext rfl
      rw [hx_eq, hy_eq] at hxy
      simp only [f₁, Fin.addCases_left] at hxy
      exact hx_eq.trans ((congrArg (Fin.castAdd b) (e₀.injective hxy)).trans hy_eq.symm)
    · exfalso
      let m₁ : Fin a := ⟨x.val, hx⟩
      let k₂ : Fin b := ⟨y.val - a, by omega⟩
      have hx_eq : x = Fin.castAdd b m₁ := Fin.ext rfl
      have hy_eq : y = Fin.natAdd a k₂ := Fin.ext (by simp [k₂]; omega)
      rw [hx_eq, hy_eq] at hxy
      simp only [f₁, Fin.addCases_left, Fin.addCases_right] at hxy
      rcases Finset.mem_image.mp (Finset.orderEmbOfFin_mem S₀ hS₀ m₁) with ⟨m', _, hm'⟩
      have := congrArg Fin.val (ρ.injective (hm'.trans hxy))
      simp at this; omega
    · exfalso
      let k₁ : Fin b := ⟨x.val - a, by omega⟩
      let m₂ : Fin a := ⟨y.val, hy⟩
      have hx_eq : x = Fin.natAdd a k₁ := Fin.ext (by simp [k₁]; omega)
      have hy_eq : y = Fin.castAdd b m₂ := Fin.ext rfl
      rw [hx_eq, hy_eq] at hxy
      simp only [f₁, Fin.addCases_right, Fin.addCases_left] at hxy
      rcases Finset.mem_image.mp (Finset.orderEmbOfFin_mem S₀ hS₀ m₂) with ⟨m', _, hm'⟩
      have := congrArg Fin.val (ρ.injective (hm'.trans hxy.symm))
      simp at this; omega
    · let k₁ : Fin b := ⟨x.val - a, by omega⟩
      let k₂ : Fin b := ⟨y.val - a, by omega⟩
      have hx_eq : x = Fin.natAdd a k₁ := Fin.ext (by simp [k₁]; omega)
      have hy_eq : y = Fin.natAdd a k₂ := Fin.ext (by simp [k₂]; omega)
      rw [hx_eq, hy_eq] at hxy
      simp only [f₁, Fin.addCases_right] at hxy
      have hk : k₁ = k₂ := Fin.ext (by simpa using congrArg Fin.val (ρ.injective hxy))
      exact hx_eq.trans ((congrArg (Fin.natAdd a) hk).trans hy_eq.symm)
  let σ₁ : Equiv.Perm (Fin (a + b)) :=
    Equiv.ofBijective f₁ ((Fintype.bijective_iff_injective_and_card f₁).mpr ⟨hf₁, rfl⟩)
  have hσ₁_mem : σ₁ ∈ unshuffle2Finset a b := by
    rw [mem_unshuffle2Finset_iff, isUnshuffle2_def]
    exact ⟨fun i j hij ↦ by simpa [σ₁, f₁] using e₀.strictMono hij,
      fun i j hij ↦ by simpa [σ₁, f₁] using hb hij⟩
  let τ : Equiv.Perm (Fin (a + b)) := σ₁⁻¹ * ρ
  have hτ_nat (k : Fin b) : τ (Fin.natAdd a k) = Fin.natAdd a k := by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]
    simp [σ₁, f₁]
  have hτ_lt (m : Fin a) : (τ (Fin.castAdd b m)).val < a := by
    by_contra hge
    let k : Fin b := ⟨(τ (Fin.castAdd b m)).val - a, by omega⟩
    have hEq : τ (Fin.castAdd b m) = τ (Fin.natAdd a k) := by
      rw [hτ_nat]; ext; simp [k]; omega
    have := congrArg Fin.val (τ.injective hEq); simp at this; omega
  let g₂ : Fin a → Fin a := fun m ↦ ⟨(τ (Fin.castAdd b m)).val, hτ_lt m⟩
  have hg₂ : Function.Injective g₂ := fun m₁ m₂ hm ↦ by
    have h1 : τ (Fin.castAdd b m₁) = τ (Fin.castAdd b m₂) := by
      apply Fin.ext
      change (g₂ m₁).val = (g₂ m₂).val
      exact congrArg Fin.val hm
    exact Fin.ext (by simpa using congrArg Fin.val (τ.injective h1))
  let σ₂ : Equiv.Perm (Fin a) :=
    Equiv.ofBijective g₂ ((Fintype.bijective_iff_injective_and_card g₂).mpr ⟨hg₂, rfl⟩)
  have hρ : ρ = σ₁ * embedPerm (Fin.castAddEmb b) σ₂ := by
    have hτ_eq : embedPerm (Fin.castAddEmb b) σ₂ = τ := by
      refine Equiv.ext fun x ↦ ?_
      by_cases hx : x.val < a
      · let m : Fin a := ⟨x.val, hx⟩
        have hx_eq : x = Fin.castAdd b m := Fin.ext rfl
        rw [hx_eq]
        change embedPerm (Fin.castAddEmb b) σ₂ (Fin.castAddEmb b m) = τ (Fin.castAdd b m)
        rw [embedPerm_apply_image]; ext; simp [σ₂, g₂]
      · let k : Fin b := ⟨x.val - a, by omega⟩
        have hx_eq : x = Fin.natAdd a k := Fin.ext (by simp [k]; omega)
        rw [hx_eq, embedPerm_apply_not_mem, hτ_nat]
        rintro ⟨y, hy⟩; have := congrArg Fin.val hy; simp at this; omega
    rw [hτ_eq]; refine Equiv.ext fun x ↦ ?_; simp [τ]
  exact ⟨(σ₁, σ₂), hσ₁_mem, hρ⟩

/-- Left-associative factorization of a signed sum over 3-block unshuffles
`unshuffle3Finset a b c` into nested sums over `unshuffle2Finset (a + b) c` and
`unshuffle2Finset a b`. -/
theorem sum_unshuffle3_eq_left {M : Type*} [AddCommGroup M] (a b c : ℕ)
    (F : (Fin a → Fin (a + b + c)) → (Fin b → Fin (a + b + c)) →
      (Fin c → Fin (a + b + c)) → M) :
    (∑ ρ ∈ unshuffle3Finset a b c, (Equiv.Perm.sign ρ : ℤ) •
      F (fun i ↦ ρ (Fin.castAdd c (Fin.castAdd b i)))
        (fun j ↦ ρ (Fin.castAdd c (Fin.natAdd a j)))
        (fun k ↦ ρ (Fin.natAdd (a + b) k))) =
    ∑ σ₁ ∈ unshuffle2Finset (a + b) c, ∑ σ₂ ∈ unshuffle2Finset a b,
      ((Equiv.Perm.sign σ₁ : ℤ) * (Equiv.Perm.sign σ₂ : ℤ)) •
        F (fun i ↦ σ₁ (Fin.castAdd c (σ₂ (Fin.castAdd b i))))
          (fun j ↦ σ₁ (Fin.castAdd c (σ₂ (Fin.natAdd a j))))
          (fun k ↦ σ₁ (Fin.natAdd (a + b) k)) := by
  classical
  symm
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij (fun x ↦ x.1 * embedPerm (Fin.castAddEmb c) x.2)
    (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_) (fun ρ hρ ↦ ?_) (fun x _ ↦ ?_)
  · rw [Finset.mem_sigma, mem_unshuffle2Finset_iff, mem_unshuffle2Finset_iff] at hx
    rw [mem_unshuffle3Finset_iff, isUnshuffle3_def]
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply]
      change x.1 ((embedPerm (Fin.castAddEmb c) x.2)
          (Fin.castAddEmb c (Fin.castAdd b i))) <
        x.1 ((embedPerm (Fin.castAddEmb c) x.2)
          (Fin.castAddEmb c (Fin.castAdd b j)))
      rw [embedPerm_apply_image, embedPerm_apply_image]
      exact hx.1.1 (hx.2.1 hij)
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply]
      change x.1 ((embedPerm (Fin.castAddEmb c) x.2)
          (Fin.castAddEmb c (Fin.natAdd a i))) <
        x.1 ((embedPerm (Fin.castAddEmb c) x.2)
          (Fin.castAddEmb c (Fin.natAdd a j)))
      rw [embedPerm_apply_image, embedPerm_apply_image]
      exact hx.1.1 (hx.2.2 hij)
    · have hnot (k : Fin c) : Fin.natAdd (a + b) k ∉ Set.range (Fin.castAddEmb c) := by
        rintro ⟨m, hm⟩; have := congrArg Fin.val hm; simp at this; omega
      simpa [embedPerm_apply_not_mem (Fin.castAddEmb c) _ (hnot _)] using hx.1.2 hij
  · rw [Finset.mem_coe, Finset.mem_sigma, mem_unshuffle2Finset_iff,
      mem_unshuffle2Finset_iff] at hx hy
    have hnat (k : Fin c) : x.1 (Fin.natAdd (a + b) k) = y.1 (Fin.natAdd (a + b) k) := by
      have hnot : Fin.natAdd (a + b) k ∉ Set.range (Fin.castAddEmb c) := by
        rintro ⟨m, hm⟩; have := congrArg Fin.val hm; simp at this; omega
      have h := congrArg (fun σ : Equiv.Perm (Fin (a + b + c)) ↦
        σ (Fin.natAdd (a + b) k)) hxy
      simpa [embedPerm_apply_not_mem (Fin.castAddEmb c) _ hnot] using h
    have hcast : (fun m : Fin (a + b) ↦ x.1 (Fin.castAdd c m)) =
        (fun m : Fin (a + b) ↦ y.1 (Fin.castAdd c m)) := by
      refine (hx.1.1.range_inj_of_wellFoundedLT hy.1.1).mp ?_
      ext w; simp only [Set.mem_range]
      refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
      · obtain ⟨z₀, hz₀⟩ := y.1.surjective w
        by_cases hz : z₀.val < a + b
        · let m' : Fin (a + b) := ⟨z₀.val, hz⟩
          have hz_eq : z₀ = Fin.castAdd c m' := Fin.ext rfl
          rw [hz_eq] at hz₀
          exact ⟨m', hz₀⟩
        · exfalso
          let k : Fin c := ⟨z₀.val - (a + b), by omega⟩
          have hz_eq : z₀ = Fin.natAdd (a + b) k := Fin.ext (by simp [k]; omega)
          rw [hz_eq, ← hnat k, ← hm] at hz₀
          have := congrArg Fin.val (x.1.injective hz₀); simp at this; omega
      · obtain ⟨z₀, hz₀⟩ := x.1.surjective w
        by_cases hz : z₀.val < a + b
        · let m' : Fin (a + b) := ⟨z₀.val, hz⟩
          have hz_eq : z₀ = Fin.castAdd c m' := Fin.ext rfl
          rw [hz_eq] at hz₀
          exact ⟨m', hz₀⟩
        · exfalso
          let k : Fin c := ⟨z₀.val - (a + b), by omega⟩
          have hz_eq : z₀ = Fin.natAdd (a + b) k := Fin.ext (by simp [k]; omega)
          rw [hz_eq, hnat k, ← hm] at hz₀
          have := congrArg Fin.val (y.1.injective hz₀); simp at this; omega
    have h1 : x.1 = y.1 := by
      refine Equiv.ext fun z₀ ↦ ?_
      exact Fin.addCases (fun m ↦ congrFun hcast m) (fun k ↦ hnat k) z₀
    have h2 : x.2 = y.2 := by
      refine Equiv.ext fun m ↦ ?_
      have h := congrArg (fun σ : Equiv.Perm (Fin (a + b + c)) ↦
        σ (Fin.castAdd c m)) hxy
      simp only [h1, Equiv.Perm.coe_mul, Function.comp_apply] at h
      have h' := y.1.injective h
      change embedPerm (Fin.castAddEmb c) x.2 (Fin.castAddEmb c m) =
        embedPerm (Fin.castAddEmb c) y.2 (Fin.castAddEmb c m) at h'
      rw [embedPerm_apply_image, embedPerm_apply_image] at h'
      exact Fin.ext (by simpa using congrArg Fin.val h')
    exact Sigma.ext h1 (heq_of_eq h2)
  · rw [Finset.mem_coe, mem_unshuffle3Finset_iff, isUnshuffle3_def] at hρ
    obtain ⟨⟨σ₁, σ₂⟩, hσ₁, hrel⟩ := factorUnshuffleLeft ρ hρ.2.2
    refine ⟨⟨σ₁, σ₂⟩, Finset.mem_sigma.mpr ⟨hσ₁, ?_⟩, hrel.symm⟩
    rw [mem_unshuffle2Finset_iff, isUnshuffle2_def] at hσ₁ ⊢
    refine ⟨fun i j hij ↦ hσ₁.1.lt_iff_lt.mp ?_, fun i j hij ↦ hσ₁.1.lt_iff_lt.mp ?_⟩
    · have h1 (u : Fin a) : σ₁ (Fin.castAdd c (σ₂ (Fin.castAdd b u))) =
          ρ (Fin.castAdd c (Fin.castAdd b u)) := by
        have h := congrArg (fun σ : Equiv.Perm (Fin (a + b + c)) ↦
          σ (Fin.castAdd c (Fin.castAdd b u))) hrel
        simp only [Equiv.Perm.coe_mul, Function.comp_apply] at h
        change ρ (Fin.castAdd c (Fin.castAdd b u)) =
          σ₁ (embedPerm (Fin.castAddEmb c) σ₂ (Fin.castAddEmb c (Fin.castAdd b u))) at h
        rw [embedPerm_apply_image] at h; exact h.symm
      rw [h1 i, h1 j]; exact hρ.1 hij
    · have h1 (u : Fin b) : σ₁ (Fin.castAdd c (σ₂ (Fin.natAdd a u))) =
          ρ (Fin.castAdd c (Fin.natAdd a u)) := by
        have h := congrArg (fun σ : Equiv.Perm (Fin (a + b + c)) ↦
          σ (Fin.castAdd c (Fin.natAdd a u))) hrel
        simp only [Equiv.Perm.coe_mul, Function.comp_apply] at h
        change ρ (Fin.castAdd c (Fin.natAdd a u)) =
          σ₁ (embedPerm (Fin.castAddEmb c) σ₂ (Fin.castAddEmb c (Fin.natAdd a u))) at h
        rw [embedPerm_apply_image] at h; exact h.symm
      rw [h1 i, h1 j]; exact hρ.2.1 hij
  · have hnot (k : Fin c) : Fin.natAdd (a + b) k ∉ Set.range (Fin.castAddEmb c) := by
      rintro ⟨m, hm⟩; have := congrArg Fin.val hm; simp at this; omega
    simp only [Equiv.Perm.sign_mul, sign_embedPerm, Units.val_mul, Equiv.Perm.coe_mul,
      Function.comp_apply]
    congr 2
    · refine funext fun i ↦ ?_
      change _ = x.1 (embedPerm (Fin.castAddEmb c) x.2 (Fin.castAddEmb c (Fin.castAdd b i)))
      rw [embedPerm_apply_image]; rfl
    · refine funext fun j ↦ ?_
      change _ = x.1 (embedPerm (Fin.castAddEmb c) x.2 (Fin.castAddEmb c (Fin.natAdd a j)))
      rw [embedPerm_apply_image]; rfl
    · refine funext fun k ↦ ?_
      rw [embedPerm_apply_not_mem (Fin.castAddEmb c) _ (hnot k)]

private theorem zsmul_sum_eq {M : Type*} [AddCommGroup M] {α : Type*}
    (k : ℤ) (s : Finset α) (g : α → M) :
    k • ∑ x ∈ s, g x = ∑ x ∈ s, k • g x :=
  map_sum (AddMonoidHom.mk' (fun m : M ↦ k • m) (fun a b ↦ zsmul_add a b k)) g s

/-- Right-associative factorization of a signed sum over 3-block unshuffles
`unshuffle3Finset a b c` into nested sums over `unshuffle2Finset a (b + c)` and
`unshuffle2Finset b c`. -/
theorem sum_unshuffle3_eq_right {M : Type*} [AddCommGroup M] (a b c : ℕ)
    (F : (Fin a → Fin (a + b + c)) → (Fin b → Fin (a + b + c)) →
      (Fin c → Fin (a + b + c)) → M) :
    (∑ ρ ∈ unshuffle3Finset a b c, (Equiv.Perm.sign ρ : ℤ) •
      F (fun i ↦ ρ (Fin.castAdd c (Fin.castAdd b i)))
        (fun j ↦ ρ (Fin.castAdd c (Fin.natAdd a j)))
        (fun k ↦ ρ (Fin.natAdd (a + b) k))) =
    ∑ τ₁ ∈ unshuffle2Finset a (b + c), ∑ τ₂ ∈ unshuffle2Finset b c,
      ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ)) •
        F (fun i ↦ finCongr (Nat.add_assoc a b c).symm (τ₁ (Fin.castAdd (b + c) i)))
          (fun j ↦ finCongr (Nat.add_assoc a b c).symm
            (τ₁ (Fin.natAdd a (τ₂ (Fin.castAdd c j)))))
          (fun k ↦ finCongr (Nat.add_assoc a b c).symm
            (τ₁ (Fin.natAdd a (τ₂ (Fin.natAdd b k))))) := by
  let fc : Fin (a + b + c) ≃ Fin (b + c + a) :=
    finCongr (by omega : a + b + c = b + c + a)
  let sw : Equiv.Perm (Fin (a + b + c)) :=
    (Equiv.permCongr (finCongr (Nat.add_assoc a b c).symm) (blockSwapPerm a (b + c)))⁻¹
  have hsw_sign : (Equiv.Perm.sign sw : ℤ) = (-1 : ℤ) ^ (a * (b + c)) := by
    rw [Equiv.Perm.sign_inv, Equiv.Perm.sign_permCongr, sign_blockSwapPerm]
  have hsw1 (u : Fin a) :
      sw (fc.symm (Fin.natAdd (b + c) u)) = Fin.castAdd c (Fin.castAdd b u) := by
    rw [Equiv.Perm.inv_eq_iff_eq]
    have harg : (finCongr (Nat.add_assoc a b c).symm).symm
        (Fin.castAdd c (Fin.castAdd b u)) = Fin.castAdd (b + c) u := Fin.ext (by simp)
    rw [Equiv.permCongr_apply, harg, blockSwapPerm_castAdd]
    exact Fin.ext (by simp [fc]; omega)
  have hsw2 (u : Fin b) :
      sw (fc.symm (Fin.castAdd a (Fin.castAdd c u))) =
        Fin.castAdd c (Fin.natAdd a u) := by
    rw [Equiv.Perm.inv_eq_iff_eq]
    have harg : (finCongr (Nat.add_assoc a b c).symm).symm
        (Fin.castAdd c (Fin.natAdd a u)) = Fin.natAdd a (Fin.castAdd c u) :=
      Fin.ext (by simp)
    rw [Equiv.permCongr_apply, harg, blockSwapPerm_natAdd]
    exact Fin.ext (by simp [fc])
  have hsw3 (u : Fin c) :
      sw (fc.symm (Fin.castAdd a (Fin.natAdd b u))) = Fin.natAdd (a + b) u := by
    rw [Equiv.Perm.inv_eq_iff_eq]
    have harg : (finCongr (Nat.add_assoc a b c).symm).symm
        (Fin.natAdd (a + b) u) = Fin.natAdd a (Fin.natAdd b u) :=
      Fin.ext (by simp; omega)
    rw [Equiv.permCongr_apply, harg, blockSwapPerm_natAdd]
    exact Fin.ext (by simp [fc])
  have hsw1_inv (u : Fin a) :
      sw.symm (Fin.castAdd c (Fin.castAdd b u)) = fc.symm (Fin.natAdd (b + c) u) := by
    apply sw.injective; rw [Equiv.apply_symm_apply, hsw1 u]
  have hsw2_inv (u : Fin b) :
      sw.symm (Fin.castAdd c (Fin.natAdd a u)) = fc.symm (Fin.castAdd a (Fin.castAdd c u)) := by
    apply sw.injective; rw [Equiv.apply_symm_apply, hsw2 u]
  have hsw3_inv (u : Fin c) :
      sw.symm (Fin.natAdd (a + b) u) = fc.symm (Fin.castAdd a (Fin.natAdd b u)) := by
    apply sw.injective; rw [Equiv.apply_symm_apply, hsw3 u]
  have hstep1 :
      (∑ ρ ∈ unshuffle3Finset a b c, (Equiv.Perm.sign ρ : ℤ) •
        F (fun i ↦ ρ (Fin.castAdd c (Fin.castAdd b i)))
          (fun j ↦ ρ (Fin.castAdd c (Fin.natAdd a j)))
          (fun k ↦ ρ (Fin.natAdd (a + b) k))) =
      (-1 : ℤ) ^ (a * (b + c)) •
        ∑ ρ' ∈ unshuffle3Finset b c a, (Equiv.Perm.sign ρ' : ℤ) •
          F (fun i ↦ finCongr (by omega : b + c + a = a + b + c)
              (ρ' (Fin.natAdd (b + c) i)))
            (fun j ↦ finCongr (by omega : b + c + a = a + b + c)
              (ρ' (Fin.castAdd a (Fin.castAdd c j))))
            (fun k ↦ finCongr (by omega : b + c + a = a + b + c)
              (ρ' (Fin.castAdd a (Fin.natAdd b k)))) := by
    rw [zsmul_sum_eq]
    refine Finset.sum_nbij (fun ρ ↦ Equiv.permCongr fc (ρ * sw))
      (fun ρ hρ ↦ ?_)
      (fun ρ₁ _ ρ₂ _ h ↦ mul_right_cancel ((Equiv.permCongr fc).injective h))
      (fun ρ' hρ' ↦ ⟨(Equiv.permCongr fc.symm ρ') * sw.symm, ?_,
        by refine Equiv.ext fun x ↦ ?_; simp⟩)
      (fun ρ _ ↦ ?_)
    · rw [mem_unshuffle3Finset_iff, isUnshuffle3_def] at hρ
      rw [mem_unshuffle3Finset_iff, isUnshuffle3_def]
      refine ⟨?_, ?_, ?_⟩
      · intro i j hij
        dsimp only
        have h1 (u : Fin b) :
            (Equiv.permCongr fc (ρ * sw)) (Fin.castAdd a (Fin.castAdd c u)) =
              fc (ρ (Fin.castAdd c (Fin.natAdd a u))) := by
          simp only [Equiv.permCongr_apply, Equiv.Perm.coe_mul, Function.comp_apply, hsw2]
        rw [h1 i, h1 j]; exact hρ.2.1 hij
      · intro i j hij
        dsimp only
        have h1 (u : Fin c) :
            (Equiv.permCongr fc (ρ * sw)) (Fin.castAdd a (Fin.natAdd b u)) =
              fc (ρ (Fin.natAdd (a + b) u)) := by
          simp only [Equiv.permCongr_apply, Equiv.Perm.coe_mul, Function.comp_apply, hsw3]
        rw [h1 i, h1 j]; exact hρ.2.2 hij
      · intro i j hij
        dsimp only
        have h1 (u : Fin a) :
            (Equiv.permCongr fc (ρ * sw)) (Fin.natAdd (b + c) u) =
              fc (ρ (Fin.castAdd c (Fin.castAdd b u))) := by
          simp only [Equiv.permCongr_apply, Equiv.Perm.coe_mul, Function.comp_apply, hsw1]
        rw [h1 i, h1 j]; exact hρ.1 hij
    · rw [Finset.mem_coe, mem_unshuffle3Finset_iff, isUnshuffle3_def] at hρ'
      rw [Finset.mem_coe, mem_unshuffle3Finset_iff, isUnshuffle3_def]
      refine ⟨?_, ?_, ?_⟩
      · intro i j hij
        dsimp only
        have h1 (u : Fin a) :
            ((Equiv.permCongr fc.symm ρ') * sw.symm) (Fin.castAdd c (Fin.castAdd b u)) =
              fc.symm (ρ' (Fin.natAdd (b + c) u)) := by
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.permCongr_apply, hsw1_inv,
            Equiv.symm_symm, Equiv.apply_symm_apply]
        rw [h1 i, h1 j]; exact hρ'.2.2 hij
      · intro i j hij
        dsimp only
        have h1 (u : Fin b) :
            ((Equiv.permCongr fc.symm ρ') * sw.symm) (Fin.castAdd c (Fin.natAdd a u)) =
              fc.symm (ρ' (Fin.castAdd a (Fin.castAdd c u))) := by
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.permCongr_apply, hsw2_inv,
            Equiv.symm_symm, Equiv.apply_symm_apply]
        rw [h1 i, h1 j]; exact hρ'.1 hij
      · intro i j hij
        dsimp only
        have h1 (u : Fin c) :
            ((Equiv.permCongr fc.symm ρ') * sw.symm) (Fin.natAdd (a + b) u) =
              fc.symm (ρ' (Fin.castAdd a (Fin.natAdd b u))) := by
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.permCongr_apply, hsw3_inv,
            Equiv.symm_symm, Equiv.apply_symm_apply]
        rw [h1 i, h1 j]; exact hρ'.2.1 hij
    · rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_mul, Units.val_mul, hsw_sign, smul_smul]
      have hs : (-1 : ℤ) ^ (a * (b + c)) *
          ((Equiv.Perm.sign ρ : ℤ) * (-1 : ℤ) ^ (a * (b + c))) =
          (Equiv.Perm.sign ρ : ℤ) := by
        calc (-1 : ℤ) ^ (a * (b + c)) *
              ((Equiv.Perm.sign ρ : ℤ) * (-1 : ℤ) ^ (a * (b + c)))
            = (Equiv.Perm.sign ρ : ℤ) *
                ((-1 : ℤ) ^ (a * (b + c)) * (-1 : ℤ) ^ (a * (b + c))) := by ring
          _ = (Equiv.Perm.sign ρ : ℤ) * ((-1 : ℤ) * (-1 : ℤ)) ^ (a * (b + c)) := by
              rw [← mul_pow]
          _ = (Equiv.Perm.sign ρ : ℤ) := by norm_num
      rw [hs]
      simp only [Equiv.permCongr_apply, Equiv.Perm.coe_mul, Function.comp_apply, hsw1, hsw2, hsw3]
      congr 2
  rw [hstep1,
    sum_unshuffle3_eq_left b c a (fun fB fC fA ↦
      F (fun i ↦ finCongr (by omega : b + c + a = a + b + c) (fA i))
        (fun j ↦ finCongr (by omega : b + c + a = a + b + c) (fB j))
        (fun k ↦ finCongr (by omega : b + c + a = a + b + c) (fC k))),
    zsmul_sum_eq]
  let fc2 : Fin (b + c + a) ≃ Fin (a + (b + c)) := finCongr (Nat.add_comm (b + c) a)
  let rperm : Equiv.Perm (Fin (b + c + a)) :=
    Equiv.permCongr fc2.symm (blockSwapPerm a (b + c))
  have hrperm_sign : (Equiv.Perm.sign rperm : ℤ) = (-1 : ℤ) ^ (a * (b + c)) := by
    dsimp [rperm]; rw [Equiv.Perm.sign_permCongr, sign_blockSwapPerm]
  have hrp1 (u : Fin a) : rperm (fc2.symm (Fin.castAdd (b + c) u)) = Fin.natAdd (b + c) u := by
    dsimp only [rperm]
    rw [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply, blockSwapPerm_castAdd]
    exact Equiv.symm_apply_apply fc2 _
  have hrp2 (u : Fin (b + c)) : rperm (fc2.symm (Fin.natAdd a u)) = Fin.castAdd a u := by
    dsimp only [rperm]
    rw [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply, blockSwapPerm_natAdd]
    exact Equiv.symm_apply_apply fc2 _
  have hrp1_inv (u : Fin a) :
      rperm.symm (Fin.natAdd (b + c) u) = fc2.symm (Fin.castAdd (b + c) u) := by
    apply rperm.injective; rw [Equiv.apply_symm_apply, hrp1 u]
  have hrp2_inv (u : Fin (b + c)) :
      rperm.symm (Fin.castAdd a u) = fc2.symm (Fin.natAdd a u) := by
    apply rperm.injective; rw [Equiv.apply_symm_apply, hrp2 u]
  refine Finset.sum_nbij
    (fun σ₁ ↦ Equiv.permCongr fc2 (σ₁ * rperm))
    (fun σ₁ hσ₁ ↦ ?_)
    (fun σ₁ _ σ₁' _ h ↦ mul_right_cancel ((Equiv.permCongr fc2).injective h))
    (fun τ₁ hτ₁ ↦
      ⟨(Equiv.permCongr fc2.symm τ₁) * rperm.symm, ?_,
        by refine Equiv.ext fun x ↦ ?_; simp⟩)
    (fun σ₁ _ ↦ ?_)
  · rw [mem_unshuffle2Finset_iff, isUnshuffle2_def] at hσ₁
    rw [mem_unshuffle2Finset_iff, isUnshuffle2_def]
    refine ⟨?_, ?_⟩
    · intro i j hij
      dsimp only
      have h1 (u : Fin a) :
          (Equiv.permCongr fc2 (σ₁ * rperm)) (Fin.castAdd (b + c) u) =
            fc2 (σ₁ (Fin.natAdd (b + c) u)) := by
        simp only [Equiv.permCongr_apply, Equiv.Perm.coe_mul, Function.comp_apply, hrp1]
      rw [h1 i, h1 j]; exact hσ₁.2 hij
    · intro i j hij
      dsimp only
      have h1 (u : Fin (b + c)) :
          (Equiv.permCongr fc2 (σ₁ * rperm)) (Fin.natAdd a u) =
            fc2 (σ₁ (Fin.castAdd a u)) := by
        simp only [Equiv.permCongr_apply, Equiv.Perm.coe_mul, Function.comp_apply, hrp2]
      rw [h1 i, h1 j]; exact hσ₁.1 hij
  · rw [Finset.mem_coe, mem_unshuffle2Finset_iff, isUnshuffle2_def] at hτ₁
    rw [Finset.mem_coe, mem_unshuffle2Finset_iff, isUnshuffle2_def]
    refine ⟨?_, ?_⟩
    · intro i j hij
      dsimp only
      have h1 (u : Fin (b + c)) :
          ((Equiv.permCongr fc2.symm τ₁) * rperm.symm) (Fin.castAdd a u) =
            fc2.symm (τ₁ (Fin.natAdd a u)) := by
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.permCongr_apply, hrp2_inv]
        rw [Equiv.symm_symm, Equiv.apply_symm_apply]
      rw [h1 i, h1 j]; exact hτ₁.2 hij
    · intro i j hij
      dsimp only
      have h1 (u : Fin a) :
          ((Equiv.permCongr fc2.symm τ₁) * rperm.symm) (Fin.natAdd (b + c) u) =
            fc2.symm (τ₁ (Fin.castAdd (b + c) u)) := by
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.permCongr_apply, hrp1_inv]
        rw [Equiv.symm_symm, Equiv.apply_symm_apply]
      rw [h1 i, h1 j]; exact hτ₁.1 hij
  · have hsign :
        (Equiv.Perm.sign (Equiv.permCongr fc2 (σ₁ * rperm)) : ℤ) =
        (Equiv.Perm.sign σ₁ : ℤ) * (-1 : ℤ) ^ (a * (b + c)) := by
      rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_mul, Units.val_mul, hrperm_sign]
    rw [hsign, zsmul_sum_eq]
    refine Finset.sum_congr rfl fun τ₂ _ ↦ ?_
    rw [smul_smul]
    simp only [Equiv.permCongr_apply, Equiv.Perm.coe_mul, Function.comp_apply, hrp1, hrp2]
    congr 1
    ring

/-- Exchanging the two blocks of a signed 2-unshuffle sum introduces the Koszul sign
`(-1)^(a * b)`. -/
theorem sum_unshuffle2_swap_blocks {M : Type*} [AddCommGroup M]
    (a b : ℕ) (F : (Fin a → Fin (a + b)) → (Fin b → Fin (a + b)) → M) :
    (∑ σ ∈ unshuffle2Finset a b,
      (Equiv.Perm.sign σ : ℤ) •
        F (fun i ↦ σ (Fin.castAdd b i)) (fun j ↦ σ (Fin.natAdd a j))) =
    (-1 : ℤ) ^ (a * b) •
      ∑ τ ∈ unshuffle2Finset b a,
        (Equiv.Perm.sign τ : ℤ) •
          F (fun i ↦ finCongr (Nat.add_comm b a) (τ (Fin.natAdd b i)))
            (fun j ↦ finCongr (Nat.add_comm b a) (τ (Fin.castAdd a j))) := by
  let rperm : Equiv.Perm (Fin (b + a)) := blockSwapPerm b a
  have hrperm_sign : (Equiv.Perm.sign rperm : ℤ) = (-1 : ℤ) ^ (a * b) := by
    dsimp [rperm]; rw [sign_blockSwapPerm, mul_comm]
  rw [zsmul_sum_eq]
  refine Finset.sum_nbij
    (fun σ ↦ Equiv.permCongr (finCongr (Nat.add_comm a b)) σ * rperm)
    (fun σ hσ ↦ ?_)
    (fun σ₁ _ σ₂ _ h ↦
      (Equiv.permCongr (finCongr (Nat.add_comm a b))).injective (mul_right_cancel h))
    (fun τ hτ ↦ ⟨Equiv.permCongr (finCongr (Nat.add_comm b a)) (τ * rperm.symm), ?_,
      by refine Equiv.ext fun x ↦ ?_; simp⟩)
    (fun σ _ ↦ ?_)
  · rw [mem_unshuffle2Finset_iff, isUnshuffle2_def] at hσ
    rw [mem_unshuffle2Finset_iff, isUnshuffle2_def]
    refine ⟨?_, ?_⟩
    · intro i j hij
      dsimp only
      have h1 (u : Fin b) :
          (Equiv.permCongr (finCongr (Nat.add_comm a b)) σ * rperm) (Fin.castAdd a u) =
          finCongr (Nat.add_comm a b) (σ (Fin.natAdd a u)) := by
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, rperm, blockSwapPerm_castAdd,
          Equiv.permCongr_apply]
        congr 1
      rw [h1 i, h1 j]; exact hσ.2 hij
    · intro i j hij
      dsimp only
      have h1 (u : Fin a) :
          (Equiv.permCongr (finCongr (Nat.add_comm a b)) σ * rperm) (Fin.natAdd b u) =
          finCongr (Nat.add_comm a b) (σ (Fin.castAdd b u)) := by
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, rperm, blockSwapPerm_natAdd,
          Equiv.permCongr_apply]
        congr 1
      rw [h1 i, h1 j]; exact hσ.1 hij
  · rw [Finset.mem_coe, mem_unshuffle2Finset_iff, isUnshuffle2_def] at hτ
    rw [Finset.mem_coe, mem_unshuffle2Finset_iff, isUnshuffle2_def]
    refine ⟨?_, ?_⟩
    · intro i j hij
      dsimp only
      have h1 (u : Fin a) :
          Equiv.permCongr (finCongr (Nat.add_comm b a)) (τ * rperm.symm)
            (Fin.castAdd b u) =
          finCongr (Nat.add_comm b a) (τ (Fin.natAdd b u)) := by
        have hs : rperm.symm ((finCongr (Nat.add_comm b a)).symm (Fin.castAdd b u)) =
            Fin.natAdd b u := by
          apply rperm.injective
          dsimp only [rperm]; rw [Equiv.apply_symm_apply, blockSwapPerm_natAdd]
          exact Fin.ext (by simp)
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.permCongr_apply, hs]
      rw [h1 i, h1 j]; exact hτ.2 hij
    · intro i j hij
      dsimp only
      have h1 (u : Fin b) :
          Equiv.permCongr (finCongr (Nat.add_comm b a)) (τ * rperm.symm)
            (Fin.natAdd a u) =
          finCongr (Nat.add_comm b a) (τ (Fin.castAdd a u)) := by
        have hs : rperm.symm ((finCongr (Nat.add_comm b a)).symm (Fin.natAdd a u)) =
            Fin.castAdd a u := by
          apply rperm.injective
          dsimp only [rperm]; rw [Equiv.apply_symm_apply, blockSwapPerm_castAdd]
          exact Fin.ext (by simp)
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.permCongr_apply, hs]
      rw [h1 i, h1 j]; exact hτ.1 hij
  · have hsign :
        (Equiv.Perm.sign (Equiv.permCongr (finCongr (Nat.add_comm a b)) σ * rperm) : ℤ) =
        (Equiv.Perm.sign σ : ℤ) * (-1 : ℤ) ^ (a * b) := by
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_permCongr, Units.val_mul, hrperm_sign]
    rw [hsign, smul_smul]
    congr 1
    · calc (Equiv.Perm.sign σ : ℤ)
          = (Equiv.Perm.sign σ : ℤ) * ((-1 : ℤ) * (-1 : ℤ)) ^ (a * b) := by norm_num
        _ = (Equiv.Perm.sign σ : ℤ) * ((-1 : ℤ) ^ (a * b) * (-1 : ℤ) ^ (a * b)) := by
            rw [mul_pow]
        _ = (-1 : ℤ) ^ (a * b) * ((Equiv.Perm.sign σ : ℤ) * (-1 : ℤ) ^ (a * b)) := by ring
    · congr 1
      · refine funext fun i ↦ ?_
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, rperm, blockSwapPerm_natAdd,
          Equiv.permCongr_apply]
        congr 1
      · refine funext fun j ↦ ?_
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, rperm, blockSwapPerm_castAdd,
          Equiv.permCongr_apply]
        congr 1

end BlockUnshuffle

end PreLie
