module

public import PaperLib.Combinatorics.HeffterArray.Defs

/-!
# Even-Order Integer Relative Heffter Arrays `H_6(n; 6)`

Universal `2 × 2`-block construction `heffter6Even n` realizing an integer relative Heffter array
`H_6(n; 6)` for every even integer `n ≥ 6`.

Writing `n = 2 * m` (`m ≥ 3`), cells are partitioned into `2 × 2` blocks indexed by
`(rb, cb) ∈ Fin m × Fin m` with intra-block offsets `dr, dc ∈ {0, 1}`. Nonempty entries occur
solely on the three block diagonals `cb - rb ∈ {0, 1, 2}` in `Fin m`, yielding `6` filled cells
and zero integer sum in every row and column, with support equal to `allowedSupport n 6 6`.

## Main declarations

- `HeffterArray.heffter6Even`: universal `2 × 2`-block `Option ℤ` array for `H_6(n; 6)`.
- `HeffterArray.heffter6Even_mem_blockDiags`: filled cells lie on block diagonals `0, 1, 2`.
- `HeffterArray.rowCount_heffter6Even`, `HeffterArray.colCount_heffter6Even`: every row and
  column has `6` filled cells.
- `HeffterArray.rowSum_heffter6Even`, `HeffterArray.colSum_heffter6Even`: every row and column
  sums to `0` in `ℤ`.
- `HeffterArray.heffter6Even_ne_zero`: every filled entry of `heffter6Even n` is nonzero.
- `HeffterArray.supportFinset_heffter6Even`: support equals `allowedSupport n 6 6`.
- `HeffterArray.isIntRelativeHeffterArrayInt_heffter6Even`: `heffter6Even n` satisfies
  `IsIntRelativeHeffterArrayInt n 6 6` whenever `Even n` and `6 ≤ n`.
- `HeffterArray.isIntRelativeHeffterArray_heffter6Even`: modular reduction of `heffter6Even n`
  satisfies `IsIntRelativeHeffterArray n 6 6` whenever `Even n` and `6 ≤ n`.
- `HeffterArray.heffter6EvenArray`: bundled `IntRelativeHeffterArray n 6 6` for `Even n`, `6 ≤ n`.
- `HeffterArray.isIntRelativeHeffterArrayInt_heffter6Even_six`,
  `HeffterArray.not_isIntRelativeHeffterArrayInt_heffter6Even_four`,
  `HeffterArray.not_isIntRelativeHeffterArrayInt_heffter6Even_seven`: positive `n = 6`
  witness and hypothesis-sharpness checks for `6 ≤ n` and `Even n`.

## References

* Lorenzo Mella, *Completing the Existence Problem for Integer Relative Heffter Arrays
  $\mathrm{H}_k(n;k)$*, arXiv:2609.24399 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace HeffterArray
open scoped Finset

section EvenBlock

/-- Universal `2 × 2`-block integer partial array realizing an integer relative Heffter array
`H_6(n; 6)` for even `n ≥ 6` (returning `none` when `n` is odd or `n < 6`). -/
def heffter6Even (n : ℕ) : Fin n → Fin n → Option ℤ := fun r c ↦
  if h : n % 2 = 0 ∧ 6 ≤ n then
    let m := n / 2
    have hm : NeZero m := ⟨by omega⟩
    let rb : Fin m := ⟨r.val / 2, by omega⟩
    let cb : Fin m := ⟨c.val / 2, by omega⟩
    let d : Fin m := cb - rb
    let dr := r.val % 2
    let dc := c.val % 2
    let a : ℤ := (4 * rb.val : ℤ)
    let b : ℤ := (4 * m + 4 * rb.val : ℤ)
    let cval : ℤ := (8 * m + 4 * rb.val : ℤ)
    if d = 0 then
      if dr = 0 ∧ dc = 0 then some (-(a + 2))
      else if dr = 0 ∧ dc = 1 then some (a + 1)
      else if dr = 1 ∧ dc = 0 then some (a + 3)
      else some (-(cval + 5))
    else if d = 1 then
      if dr = 0 ∧ dc = 0 then some (a + 4)
      else if dr = 0 ∧ dc = 1 then some (-(b + 2))
      else if dr = 1 ∧ dc = 0 then some (-(b + 3))
      else some (cval + 4)
    else if d = 2 then
      if dr = 0 ∧ dc = 0 then some (cval + 3)
      else if dr = 0 ∧ dc = 1 then some (-(b + 4))
      else if dr = 1 ∧ dc = 0 then some (-(b + 5))
      else some (cval + 6)
    else none
  else none

lemma heffter6Even_def (n : ℕ) :
    heffter6Even n = fun r c ↦
      if h : n % 2 = 0 ∧ 6 ≤ n then
        let m := n / 2
        have hm : NeZero m := ⟨by omega⟩
        let rb : Fin m := ⟨r.val / 2, by omega⟩
        let cb : Fin m := ⟨c.val / 2, by omega⟩
        let d : Fin m := cb - rb
        let dr := r.val % 2
        let dc := c.val % 2
        let a : ℤ := (4 * rb.val : ℤ)
        let b : ℤ := (4 * m + 4 * rb.val : ℤ)
        let cval : ℤ := (8 * m + 4 * rb.val : ℤ)
        if d = 0 then
          if dr = 0 ∧ dc = 0 then some (-(a + 2))
          else if dr = 0 ∧ dc = 1 then some (a + 1)
          else if dr = 1 ∧ dc = 0 then some (a + 3)
          else some (-(cval + 5))
        else if d = 1 then
          if dr = 0 ∧ dc = 0 then some (a + 4)
          else if dr = 0 ∧ dc = 1 then some (-(b + 2))
          else if dr = 1 ∧ dc = 0 then some (-(b + 3))
          else some (cval + 4)
        else if d = 2 then
          if dr = 0 ∧ dc = 0 then some (cval + 3)
          else if dr = 0 ∧ dc = 1 then some (-(b + 4))
          else if dr = 1 ∧ dc = 0 then some (-(b + 5))
          else some (cval + 6)
        else none
      else none := rfl

@[simp] lemma heffter6Even_of_not_even {n : ℕ} (hn : ¬ Even n) (r c : Fin n) :
    heffter6Even n r c = none := by
  have hmod : n % 2 ≠ 0 := mt Nat.even_iff.mpr hn
  simp [heffter6Even, hmod]

@[simp] lemma heffter6Even_of_lt {n : ℕ} (hn : n < 6) (r c : Fin n) :
    heffter6Even n r c = none := by
  have hnot : ¬ (6 ≤ n) := Nat.not_le.mpr hn
  simp [heffter6Even, hnot]

private def heffter6EvenBlock (m rb d dr dc : ℕ) : Option ℤ :=
  let a : ℤ := (4 * rb : ℤ)
  let b : ℤ := (4 * m + 4 * rb : ℤ)
  let cval : ℤ := (8 * m + 4 * rb : ℤ)
  if d = 0 then
    if dr = 0 ∧ dc = 0 then some (-(a + 2))
    else if dr = 0 ∧ dc = 1 then some (a + 1)
    else if dr = 1 ∧ dc = 0 then some (a + 3)
    else some (-(cval + 5))
  else if d = 1 then
    if dr = 0 ∧ dc = 0 then some (a + 4)
    else if dr = 0 ∧ dc = 1 then some (-(b + 2))
    else if dr = 1 ∧ dc = 0 then some (-(b + 3))
    else some (cval + 4)
  else if d = 2 then
    if dr = 0 ∧ dc = 0 then some (cval + 3)
    else if dr = 0 ∧ dc = 1 then some (-(b + 4))
    else if dr = 1 ∧ dc = 0 then some (-(b + 5))
    else some (cval + 6)
  else none

private lemma heffter6EvenBlock_d0 (m rb : ℕ) :
    heffter6EvenBlock m rb 0 0 0 = some (-((4 * rb + 2 : ℕ) : ℤ)) ∧
    heffter6EvenBlock m rb 0 0 1 = some ((4 * rb + 1 : ℕ) : ℤ) ∧
    heffter6EvenBlock m rb 0 1 0 = some ((4 * rb + 3 : ℕ) : ℤ) ∧
    heffter6EvenBlock m rb 0 1 1 = some (-((8 * m + 4 * rb + 5 : ℕ) : ℤ)) := by
  simp [heffter6EvenBlock, add_assoc]

private lemma heffter6EvenBlock_d1 (m rb : ℕ) :
    heffter6EvenBlock m rb 1 0 0 = some ((4 * rb + 4 : ℕ) : ℤ) ∧
    heffter6EvenBlock m rb 1 0 1 = some (-((4 * m + 4 * rb + 2 : ℕ) : ℤ)) ∧
    heffter6EvenBlock m rb 1 1 0 = some (-((4 * m + 4 * rb + 3 : ℕ) : ℤ)) ∧
    heffter6EvenBlock m rb 1 1 1 = some ((8 * m + 4 * rb + 4 : ℕ) : ℤ) := by
  simp [heffter6EvenBlock, add_assoc]

private lemma heffter6EvenBlock_d2 (m rb : ℕ) :
    heffter6EvenBlock m rb 2 0 0 = some ((8 * m + 4 * rb + 3 : ℕ) : ℤ) ∧
    heffter6EvenBlock m rb 2 0 1 = some (-((4 * m + 4 * rb + 4 : ℕ) : ℤ)) ∧
    heffter6EvenBlock m rb 2 1 0 = some (-((4 * m + 4 * rb + 5 : ℕ) : ℤ)) ∧
    heffter6EvenBlock m rb 2 1 1 = some ((8 * m + 4 * rb + 6 : ℕ) : ℤ) := by
  simp [heffter6EvenBlock, add_assoc]

private lemma heffter6EvenBlock_isSome_iff {m rb d dr dc : ℕ} :
    (heffter6EvenBlock m rb d dr dc).isSome ↔ d = 0 ∨ d = 1 ∨ d = 2 := by
  unfold heffter6EvenBlock
  split_ifs <;> simp [*]

private lemma heffter6EvenBlock_eq_none {m rb d dr dc : ℕ} (hd : 3 ≤ d) :
    heffter6EvenBlock m rb d dr dc = none := by
  simp [heffter6EvenBlock, show d ≠ 0 by omega, show d ≠ 1 by omega, show d ≠ 2 by omega]

private def evenFinEquiv {n : ℕ} (hn : Even n) : Fin (n / 2) × Fin 2 ≃ Fin n where
  toFun p := ⟨2 * p.1.val + p.2.val, by have := Nat.even_iff.mp hn; omega⟩
  invFun i :=
    (⟨i.val / 2, by have := Nat.even_iff.mp hn; omega⟩, ⟨i.val % 2, Nat.mod_lt _ zero_lt_two⟩)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv i := by ext; dsimp; omega

private lemma heffter6Even_eq_block {n : ℕ} (hn : Even n) (h6 : 6 ≤ n) (r c : Fin n) :
    heffter6Even n r c =
      heffter6EvenBlock (n / 2) (r.val / 2)
        ((⟨c.val / 2, by have := Nat.even_iff.mp hn; omega⟩ -
          ⟨r.val / 2, by have := Nat.even_iff.mp hn; omega⟩ : Fin (n / 2))).val
        (r.val % 2) (c.val % 2) := by
  have hmod : n % 2 = 0 := Nat.even_iff.mp hn
  have hne : NeZero (n / 2) := ⟨by omega⟩
  let rb : Fin (n / 2) := ⟨r.val / 2, by omega⟩
  let cb : Fin (n / 2) := ⟨c.val / 2, by omega⟩
  have h0 : (cb - rb = 0) ↔ (cb - rb).val = 0 := by rw [Fin.ext_iff, Fin.val_zero]
  have h1 : (cb - rb = 1) ↔ (cb - rb).val = 1 := by
    rw [Fin.ext_iff]
    simp [Nat.mod_eq_of_lt (by omega : 1 < n / 2)]
  have h2 : (cb - rb = 2) ↔ (cb - rb).val = 2 := by
    rw [Fin.ext_iff]
    simp [Nat.mod_eq_of_lt (by omega : 2 < n / 2)]
  simp only [heffter6Even, hmod, h6, and_self, dite_true, heffter6EvenBlock]
  change (if cb - rb = 0 then _ else if cb - rb = 1 then _
    else if cb - rb = 2 then _ else none) = _
  simp only [h0, h1, h2]
  rfl

private lemma heffter6Even_evenFinEquiv {n : ℕ} (hn : Even n) (h6 : 6 ≤ n)
    (rb cb : Fin (n / 2)) (dr dc : Fin 2) :
    heffter6Even n (evenFinEquiv hn (rb, dr)) (evenFinEquiv hn (cb, dc)) =
      heffter6EvenBlock (n / 2) rb.val (cb - rb).val dr.val dc.val := by
  rw [heffter6Even_eq_block hn h6]
  have hrb : (evenFinEquiv hn (rb, dr)).val / 2 = rb.val := by dsimp [evenFinEquiv]; omega
  have hcb : (evenFinEquiv hn (cb, dc)).val / 2 = cb.val := by dsimp [evenFinEquiv]; omega
  have hdr : (evenFinEquiv hn (rb, dr)).val % 2 = dr.val := by dsimp [evenFinEquiv]; omega
  have hdc : (evenFinEquiv hn (cb, dc)).val % 2 = dc.val := by dsimp [evenFinEquiv]; omega
  have hrb_fin : (⟨(evenFinEquiv hn (rb, dr)).val / 2, by have := Nat.even_iff.mp hn; omega⟩ :
      Fin (n / 2)) = rb := Fin.ext hrb
  have hcb_fin : (⟨(evenFinEquiv hn (cb, dc)).val / 2, by have := Nat.even_iff.mp hn; omega⟩ :
      Fin (n / 2)) = cb := Fin.ext hcb
  rw [hrb_fin, hcb_fin, hrb, hdr, hdc]

/-- Any filled cell `(r, c)` of `heffter6Even n` (for `Even n`, `6 ≤ n`) lies on one of the
three block diagonals `cb - rb ∈ {0, 1, 2}` in `Fin (n / 2)`. -/
theorem heffter6Even_mem_blockDiags {n : ℕ} (hn : Even n) (h6 : 6 ≤ n) {r c : Fin n}
    (h : (heffter6Even n r c).isSome) :
    (⟨c.val / 2, by have := Nat.even_iff.mp hn; omega⟩ -
      ⟨r.val / 2, by have := Nat.even_iff.mp hn; omega⟩ : Fin (n / 2)) ∈
      ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin (n / 2))) := by
  rw [heffter6Even_eq_block hn h6, heffter6EvenBlock_isSome_iff] at h
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  exact h

private lemma sum_fin_of_ge_three {m : ℕ} {M : Type*} [AddCommMonoid M]
    (d0 d1 d2 : Fin m) (hd0 : d0.val = 0) (hd1 : d1.val = 1) (hd2 : d2.val = 2)
    (f : Fin m → M) (hf : ∀ d : Fin m, 3 ≤ d.val → f d = 0) :
    ∑ d : Fin m, f d = f d0 + f d1 + f d2 := by
  let s : Finset (Fin m) := {d0, d1, d2}
  have h01 : d0 ≠ d1 := by intro h; rw [Fin.ext_iff] at h; omega
  have h02 : d0 ≠ d2 := by intro h; rw [Fin.ext_iff] at h; omega
  have h12 : d1 ≠ d2 := by intro h; rw [Fin.ext_iff] at h; omega
  have hsub : ∑ d : Fin m, f d = ∑ d ∈ s, f d := by
    symm; apply Finset.sum_subset (Finset.subset_univ s)
    intro d _ hd
    apply hf d
    simp only [s, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at hd
    omega
  rw [hsub]
  simp only [s, Finset.mem_insert, Finset.mem_singleton, h01, h02, h12, or_self,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  exact (add_assoc _ _ _).symm

private lemma sum_fin_two {M : Type*} [AddCommMonoid M] (f : Fin 2 → M) :
    ∑ i : Fin 2, f i = f 0 + f 1 := by
  have h : (Finset.univ : Finset (Fin 2)) = {0, 1} := by
    ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      true_iff]
    have := i.isLt; omega
  rw [h, Finset.sum_insert (by decide), Finset.sum_singleton]

private lemma sum_row_heffter6Even {n : ℕ} {M : Type*} [AddCommMonoid M]
    (hn : Even n) (h6 : 6 ≤ n) (g : Option ℤ → M) (hg : g none = 0) (i : Fin n) :
    ∑ j : Fin n, g (heffter6Even n i j) =
      (∑ dc : Fin 2, g (heffter6EvenBlock (n / 2) (i.val / 2) 0 (i.val % 2) dc.val)) +
      (∑ dc : Fin 2, g (heffter6EvenBlock (n / 2) (i.val / 2) 1 (i.val % 2) dc.val)) +
      (∑ dc : Fin 2, g (heffter6EvenBlock (n / 2) (i.val / 2) 2 (i.val % 2) dc.val)) := by
  have hmod : n % 2 = 0 := Nat.even_iff.mp hn
  have hne : NeZero (n / 2) := ⟨by omega⟩
  rcases hri : (evenFinEquiv hn).symm i with ⟨rb, dr⟩
  have hi : evenFinEquiv hn (rb, dr) = i := by rw [← hri, (evenFinEquiv hn).apply_symm_apply]
  have hrb : rb.val = i.val / 2 := by
    have := congrArg (fun p ↦ p.1.val) hri
    simpa [evenFinEquiv] using this.symm
  have hdr : dr.val = i.val % 2 := by
    have := congrArg (fun p ↦ p.2.val) hri
    simpa [evenFinEquiv] using this.symm
  have hlhs : (∑ j : Fin n, g (heffter6Even n i j)) =
      ∑ j : Fin n, g (heffter6Even n (evenFinEquiv hn (rb, dr)) j) := by simp only [hi]
  rw [hlhs, ← (evenFinEquiv hn).sum_comp, Fintype.sum_prod_type]
  rw [← Fintype.sum_equiv (Equiv.addRight rb)
    (fun d : Fin (n / 2) ↦ ∑ dc : Fin 2,
      g (heffter6EvenBlock (n / 2) rb.val d.val dr.val dc.val))
    (fun cb : Fin (n / 2) ↦ ∑ dc : Fin 2,
      g (heffter6Even n (evenFinEquiv hn (rb, dr)) (evenFinEquiv hn (cb, dc))))
    (fun d ↦ Finset.sum_congr rfl fun dc _ ↦ by
      change g (heffter6EvenBlock (n / 2) rb.val d.val dr.val dc.val) =
        g (heffter6Even n (evenFinEquiv hn (rb, dr)) (evenFinEquiv hn (d + rb, dc)))
      rw [heffter6Even_evenFinEquiv hn h6, add_sub_cancel_right])]
  rw [← hrb, ← hdr]
  exact sum_fin_of_ge_three ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ rfl rfl rfl
    (fun d ↦ ∑ dc : Fin 2, g (heffter6EvenBlock (n / 2) rb.val d.val dr.val dc.val))
    fun d hd ↦ by simp [heffter6EvenBlock_eq_none hd, hg]

private lemma sum_col_heffter6Even {n : ℕ} {M : Type*} [AddCommMonoid M]
    (hn : Even n) (h6 : 6 ≤ n) (g : Option ℤ → M) (hg : g none = 0) (j : Fin n) :
    ∃ rb₀ rb₁ rb₂ : ℕ, ∑ i : Fin n, g (heffter6Even n i j) =
      (∑ dr : Fin 2, g (heffter6EvenBlock (n / 2) rb₀ 0 dr.val (j.val % 2))) +
      (∑ dr : Fin 2, g (heffter6EvenBlock (n / 2) rb₁ 1 dr.val (j.val % 2))) +
      (∑ dr : Fin 2, g (heffter6EvenBlock (n / 2) rb₂ 2 dr.val (j.val % 2))) := by
  have hmod : n % 2 = 0 := Nat.even_iff.mp hn
  have hne : NeZero (n / 2) := ⟨by omega⟩
  rcases hcj : (evenFinEquiv hn).symm j with ⟨cb, dc⟩
  have hj : evenFinEquiv hn (cb, dc) = j := by rw [← hcj, (evenFinEquiv hn).apply_symm_apply]
  have hdc : dc.val = j.val % 2 := by
    have := congrArg (fun p ↦ p.2.val) hcj
    simpa [evenFinEquiv] using this.symm
  have hlhs : (∑ i : Fin n, g (heffter6Even n i j)) =
      ∑ i : Fin n, g (heffter6Even n i (evenFinEquiv hn (cb, dc))) := by simp only [hj]
  let d0 : Fin (n / 2) := ⟨0, by omega⟩
  let d1 : Fin (n / 2) := ⟨1, by omega⟩
  let d2 : Fin (n / 2) := ⟨2, by omega⟩
  let e : Fin (n / 2) ≃ Fin (n / 2) :=
    { toFun := fun d ↦ cb - d
      invFun := fun rb ↦ cb - rb
      left_inv := fun d ↦ sub_sub_cancel cb d
      right_inv := fun rb ↦ sub_sub_cancel cb rb }
  have hsum : (∑ i : Fin n, g (heffter6Even n i j)) =
      (∑ dr : Fin 2, g (heffter6EvenBlock (n / 2) (cb - d0).val d0.val dr.val dc.val)) +
      (∑ dr : Fin 2, g (heffter6EvenBlock (n / 2) (cb - d1).val d1.val dr.val dc.val)) +
      (∑ dr : Fin 2, g (heffter6EvenBlock (n / 2) (cb - d2).val d2.val dr.val dc.val)) := by
    rw [hlhs, ← (evenFinEquiv hn).sum_comp, Fintype.sum_prod_type]
    rw [← Fintype.sum_equiv e
      (fun d : Fin (n / 2) ↦ ∑ dr : Fin 2,
        g (heffter6EvenBlock (n / 2) (cb - d).val d.val dr.val dc.val))
      (fun rb : Fin (n / 2) ↦ ∑ dr : Fin 2,
        g (heffter6Even n (evenFinEquiv hn (rb, dr)) (evenFinEquiv hn (cb, dc))))
      (fun d ↦ Finset.sum_congr rfl fun dr _ ↦ by
        change g (heffter6EvenBlock (n / 2) (cb - d).val d.val dr.val dc.val) =
          g (heffter6Even n (evenFinEquiv hn (cb - d, dr)) (evenFinEquiv hn (cb, dc)))
        rw [heffter6Even_evenFinEquiv hn h6, sub_sub_cancel])]
    exact sum_fin_of_ge_three d0 d1 d2 rfl rfl rfl
      (fun d ↦ ∑ dr : Fin 2, g (heffter6EvenBlock (n / 2) (cb - d).val d.val dr.val dc.val))
      fun d hd ↦ by simp [heffter6EvenBlock_eq_none hd, hg]
  rw [hdc] at hsum
  exact ⟨(cb - d0).val, (cb - d1).val, (cb - d2).val, hsum⟩

/-- Every row of `heffter6Even n` contains exactly `6` filled cells (`Even n`, `6 ≤ n`). -/
@[simp] theorem rowCount_heffter6Even {n : ℕ} (hn : Even n) (h6 : 6 ≤ n) (i : Fin n) :
    rowCount (heffter6Even n) i = 6 := by
  rw [rowCount_def, Finset.card_filter,
    sum_row_heffter6Even hn h6 (fun o ↦ if o.isSome then 1 else 0) rfl i]
  have hdr : i.val % 2 = 0 ∨ i.val % 2 = 1 := by omega
  rcases hdr with hdr | hdr <;> simp [heffter6EvenBlock, sum_fin_two, hdr]

/-- Every column of `heffter6Even n` contains exactly `6` filled cells (`Even n`, `6 ≤ n`). -/
@[simp] theorem colCount_heffter6Even {n : ℕ} (hn : Even n) (h6 : 6 ≤ n) (j : Fin n) :
    colCount (heffter6Even n) j = 6 := by
  obtain ⟨rb₀, rb₁, rb₂, hsum⟩ :=
    sum_col_heffter6Even hn h6 (fun o ↦ if o.isSome then 1 else 0) rfl j
  rw [colCount_def, Finset.card_filter, hsum]
  have hdc : j.val % 2 = 0 ∨ j.val % 2 = 1 := by omega
  rcases hdc with hdc | hdc <;> simp [heffter6EvenBlock, sum_fin_two, hdc]

/-- Every row of `heffter6Even n` sums to `0` in `ℤ` (`Even n`, `6 ≤ n`). -/
@[simp] theorem rowSum_heffter6Even {n : ℕ} (hn : Even n) (h6 : 6 ≤ n) (i : Fin n) :
    rowSum (heffter6Even n) i = 0 := by
  rw [rowSum_def, sum_row_heffter6Even hn h6 (fun o ↦ o.getD 0) rfl i]
  rw [sum_fin_two, sum_fin_two, sum_fin_two]
  rcases heffter6EvenBlock_d0 (n / 2) (i.val / 2) with ⟨h00, h01, h10, h11⟩
  rcases heffter6EvenBlock_d1 (n / 2) (i.val / 2) with ⟨j00, j01, j10, j11⟩
  rcases heffter6EvenBlock_d2 (n / 2) (i.val / 2) with ⟨k00, k01, k10, k11⟩
  have hdr : i.val % 2 = 0 ∨ i.val % 2 = 1 := by omega
  rcases hdr with hdr | hdr
  · rw [hdr, Fin.val_zero, Fin.val_one, h00, h01, j00, j01, k00, k01]
    dsimp only [Option.getD_some]; omega
  · rw [hdr, Fin.val_zero, Fin.val_one, h10, h11, j10, j11, k10, k11]
    dsimp only [Option.getD_some]; omega

/-- Every column of `heffter6Even n` sums to `0` in `ℤ` (`Even n`, `6 ≤ n`). -/
@[simp] theorem colSum_heffter6Even {n : ℕ} (hn : Even n) (h6 : 6 ≤ n) (j : Fin n) :
    colSum (heffter6Even n) j = 0 := by
  obtain ⟨rb₀, rb₁, rb₂, hsum⟩ :=
    sum_col_heffter6Even hn h6 (fun o ↦ o.getD 0) rfl j
  rw [colSum_def, hsum, sum_fin_two, sum_fin_two, sum_fin_two]
  rcases heffter6EvenBlock_d0 (n / 2) rb₀ with ⟨h00, h01, h10, h11⟩
  rcases heffter6EvenBlock_d1 (n / 2) rb₁ with ⟨j00, j01, j10, j11⟩
  rcases heffter6EvenBlock_d2 (n / 2) rb₂ with ⟨k00, k01, k10, k11⟩
  have hdc : j.val % 2 = 0 ∨ j.val % 2 = 1 := by omega
  rcases hdc with hdc | hdc
  · rw [hdc, Fin.val_zero, Fin.val_one, h00, h10, j00, j10, k00, k10]
    dsimp only [Option.getD_some]; omega
  · rw [hdc, Fin.val_zero, Fin.val_one, h01, h11, j01, j11, k01, k11]
    dsimp only [Option.getD_some]; omega

private lemma heffter6EvenBlock_natAbs_range {m rb d dr dc : ℕ} {z : ℤ}
    (hrb : rb < m) (hm : 3 ≤ m) (h : heffter6EvenBlock m rb d dr dc = some z) :
    (1 ≤ z.natAbs ∧ z.natAbs ≤ 4 * m) ∨
      (4 * m + 2 ≤ z.natAbs ∧ z.natAbs ≤ 8 * m + 1) ∨
      (8 * m + 3 ≤ z.natAbs ∧ z.natAbs ≤ 12 * m + 2) := by
  unfold heffter6EvenBlock at h
  split_ifs at h <;> cases h <;> omega

private lemma not_dvd_four_mul_add_one {m x : ℕ}
    (hx : (1 ≤ x ∧ x ≤ 4 * m) ∨ (4 * m + 2 ≤ x ∧ x ≤ 8 * m + 1) ∨
      (8 * m + 3 ≤ x ∧ x ≤ 12 * m + 2)) :
    ¬ (4 * m + 1) ∣ x := by
  rintro ⟨q, rfl⟩
  rcases Nat.lt_trichotomy q 1 with hq0 | rfl | hq1
  · have : q = 0 := by omega
    subst this; omega
  · omega
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hq1) with rfl | hq2
    · omega
    · have h3 : (4 * m + 1) * 3 ≤ (4 * m + 1) * q :=
        Nat.mul_le_mul_left (4 * m + 1) (Nat.succ_le_of_lt hq2)
      omega

private lemma heffter6Even_natAbs_mem_allowedSupport {n : ℕ} (hn : Even n) (h6 : 6 ≤ n)
    {r c : Fin n} {z : ℤ} (h : heffter6Even n r c = some z) :
    z.natAbs ∈ allowedSupport n 6 6 := by
  have hmod : n % 2 = 0 := Nat.even_iff.mp hn
  have hstep : relativeStep n 6 6 = 4 * (n / 2) + 1 := by
    rw [relativeStep_def]; omega
  have hhalf : (2 * n * 6 + 6) / 2 = 12 * (n / 2) + 3 := by omega
  rw [heffter6Even_eq_block hn h6] at h
  have hrange := heffter6EvenBlock_natAbs_range (by omega) (by omega) h
  rw [mem_allowedSupport, hstep, hhalf]
  refine ⟨by omega, by omega, not_dvd_four_mul_add_one hrange⟩

/-- Every filled entry of `heffter6Even n` is nonzero. -/
theorem heffter6Even_ne_zero {n : ℕ} {r c : Fin n} {z : ℤ}
    (h : heffter6Even n r c = some z) : z ≠ 0 := by
  by_cases hn : Even n
  · by_cases h6 : 6 ≤ n
    · have hm := (mem_allowedSupport.mp
        (heffter6Even_natAbs_mem_allowedSupport hn h6 h)).1
      omega
    · simp [heffter6Even_of_lt (Nat.lt_of_not_le h6)] at h
  · simp [heffter6Even_of_not_even hn] at h

private lemma mem_supportFinset_of_block {n : ℕ} (hn : Even n) (h6 : 6 ≤ n)
    (rb : Fin (n / 2)) (d : Fin (n / 2)) (dr dc : Fin 2) {z : ℤ}
    (hz : heffter6EvenBlock (n / 2) rb.val d.val dr.val dc.val = some z) :
    z.natAbs ∈ supportFinset (heffter6Even n) := by
  have hmod : n % 2 = 0 := Nat.even_iff.mp hn
  have hne : NeZero (n / 2) := ⟨by omega⟩
  refine mem_supportFinset.mpr ⟨evenFinEquiv hn (rb, dr), evenFinEquiv hn (rb + d, dc), z, ?_, rfl⟩
  rw [heffter6Even_evenFinEquiv hn h6, add_sub_cancel_left]
  exact hz

private lemma mem_supportFinset_pos {n : ℕ} (hn : Even n) (h6 : 6 ≤ n)
    (rb d : Fin (n / 2)) (dr dc : Fin 2) {k x : ℕ}
    (hk : heffter6EvenBlock (n / 2) rb.val d.val dr.val dc.val = some (k : ℤ))
    (hx : k = x) : x ∈ supportFinset (heffter6Even n) := by
  subst hx
  simpa using mem_supportFinset_of_block hn h6 rb d dr dc hk

private lemma mem_supportFinset_neg {n : ℕ} (hn : Even n) (h6 : 6 ≤ n)
    (rb d : Fin (n / 2)) (dr dc : Fin 2) {k x : ℕ}
    (hk : heffter6EvenBlock (n / 2) rb.val d.val dr.val dc.val = some (-(k : ℤ)))
    (hx : k = x) : x ∈ supportFinset (heffter6Even n) := by
  subst hx
  simpa using mem_supportFinset_of_block hn h6 rb d dr dc hk

/-- Support finset of `heffter6Even n` equals `allowedSupport n 6 6` (`Even n`, `6 ≤ n`). -/
@[simp] theorem supportFinset_heffter6Even {n : ℕ} (hn : Even n) (h6 : 6 ≤ n) :
    supportFinset (heffter6Even n) = allowedSupport n 6 6 := by
  ext x
  constructor
  · intro hx
    rcases mem_supportFinset.mp hx with ⟨r, c, z, hz, rfl⟩
    exact heffter6Even_natAbs_mem_allowedSupport hn h6 hz
  · intro hx
    have hmod : n % 2 = 0 := Nat.even_iff.mp hn
    have hstep : relativeStep n 6 6 = 4 * (n / 2) + 1 := by
      rw [relativeStep_def]; omega
    have hhalf : (2 * n * 6 + 6) / 2 = 12 * (n / 2) + 3 := by omega
    rw [mem_allowedSupport, hstep, hhalf] at hx
    rcases hx with ⟨hx1, hx2, hndvd⟩
    set m := n / 2
    have hm3 : 3 ≤ m := by omega
    have hne1 : x ≠ 4 * m + 1 := fun _ ↦ hndvd ⟨1, by omega⟩
    have hne2 : x ≠ 8 * m + 2 := fun _ ↦ hndvd ⟨2, by omega⟩
    have hne3 : x ≠ 12 * m + 3 := fun _ ↦ hndvd ⟨3, by omega⟩
    let d0 : Fin m := ⟨0, by omega⟩
    let d1 : Fin m := ⟨1, by omega⟩
    let d2 : Fin m := ⟨2, by omega⟩
    let f0 : Fin 2 := ⟨0, by omega⟩
    let f1 : Fin 2 := ⟨1, by omega⟩
    rcases (by omega : x ≤ 4 * m ∨ (4 * m + 2 ≤ x ∧ x ≤ 8 * m + 1) ∨
        (8 * m + 3 ≤ x ∧ x ≤ 12 * m + 2)) with hI | ⟨hL, hR⟩ | ⟨hL, hR⟩
    · let rb : Fin m := ⟨(x - 1) / 4, by omega⟩
      rcases heffter6EvenBlock_d0 (n / 2) rb.val with ⟨h00, h01, h10, _⟩
      rcases heffter6EvenBlock_d1 (n / 2) rb.val with ⟨j00, _, _, _⟩
      have hrem : (x - 1) % 4 = 0 ∨ (x - 1) % 4 = 1 ∨ (x - 1) % 4 = 2 ∨ (x - 1) % 4 = 3 := by
        omega
      rcases hrem with hr | hr | hr | hr
      · exact mem_supportFinset_pos hn h6 rb d0 f0 f1 (by dsimp [d0, f0, f1]; exact h01)
          (by dsimp [rb]; omega)
      · exact mem_supportFinset_neg hn h6 rb d0 f0 f0 (by dsimp [d0, f0]; exact h00)
          (by dsimp [rb]; omega)
      · exact mem_supportFinset_pos hn h6 rb d0 f1 f0 (by dsimp [d0, f1, f0]; exact h10)
          (by dsimp [rb]; omega)
      · exact mem_supportFinset_pos hn h6 rb d1 f0 f0 (by dsimp [d1, f0]; exact j00)
          (by dsimp [rb]; omega)
    · let rb : Fin m := ⟨(x - (4 * m + 2)) / 4, by omega⟩
      rcases heffter6EvenBlock_d1 (n / 2) rb.val with ⟨_, j01, j10, _⟩
      rcases heffter6EvenBlock_d2 (n / 2) rb.val with ⟨_, k01, k10, _⟩
      have hrem : (x - (4 * m + 2)) % 4 = 0 ∨ (x - (4 * m + 2)) % 4 = 1 ∨
          (x - (4 * m + 2)) % 4 = 2 ∨ (x - (4 * m + 2)) % 4 = 3 := by omega
      rcases hrem with hr | hr | hr | hr
      · exact mem_supportFinset_neg hn h6 rb d1 f0 f1 (by dsimp [d1, f0, f1]; exact j01)
          (by dsimp [rb]; omega)
      · exact mem_supportFinset_neg hn h6 rb d1 f1 f0 (by dsimp [d1, f1, f0]; exact j10)
          (by dsimp [rb]; omega)
      · exact mem_supportFinset_neg hn h6 rb d2 f0 f1 (by dsimp [d2, f0, f1]; exact k01)
          (by dsimp [rb]; omega)
      · exact mem_supportFinset_neg hn h6 rb d2 f1 f0 (by dsimp [d2, f1, f0]; exact k10)
          (by dsimp [rb]; omega)
    · let rb : Fin m := ⟨(x - (8 * m + 3)) / 4, by omega⟩
      rcases heffter6EvenBlock_d0 (n / 2) rb.val with ⟨_, _, _, h11⟩
      rcases heffter6EvenBlock_d1 (n / 2) rb.val with ⟨_, _, _, j11⟩
      rcases heffter6EvenBlock_d2 (n / 2) rb.val with ⟨k00, _, _, k11⟩
      have hrem : (x - (8 * m + 3)) % 4 = 0 ∨ (x - (8 * m + 3)) % 4 = 1 ∨
          (x - (8 * m + 3)) % 4 = 2 ∨ (x - (8 * m + 3)) % 4 = 3 := by omega
      rcases hrem with hr | hr | hr | hr
      · exact mem_supportFinset_pos hn h6 rb d2 f0 f0 (by dsimp [d2, f0]; exact k00)
          (by dsimp [rb]; omega)
      · exact mem_supportFinset_pos hn h6 rb d1 f1 f1 (by dsimp [d1, f1]; exact j11)
          (by dsimp [rb]; omega)
      · exact mem_supportFinset_neg hn h6 rb d0 f1 f1 (by dsimp [d0, f1]; exact h11)
          (by dsimp [rb]; omega)
      · exact mem_supportFinset_pos hn h6 rb d2 f1 f1 (by dsimp [d2, f1]; exact k11)
          (by dsimp [rb]; omega)

/-- For every even `n ≥ 6`, `heffter6Even n` is an integer relative Heffter array `H_6(n; 6)`. -/
theorem isIntRelativeHeffterArrayInt_heffter6Even {n : ℕ} (hn : Even n) (h6 : 6 ≤ n) :
    IsIntRelativeHeffterArrayInt n 6 6 (heffter6Even n) := by
  rw [isIntRelativeHeffterArrayInt_iff]
  refine ⟨by omega, dvd_mul_left 6 (2 * n), rowCount_heffter6Even hn h6,
    colCount_heffter6Even hn h6, fun _ _ _ hz ↦ heffter6Even_ne_zero hz,
    supportFinset_heffter6Even hn h6, rowSum_heffter6Even hn h6, colSum_heffter6Even hn h6⟩

/-- For every even `n ≥ 6`, `ofIntArray (2 * n * 6 + 6) (heffter6Even n)` is an integer relative
Heffter array `H_6(n; 6)` over `ZMod (2 * n * 6 + 6)`. -/
theorem isIntRelativeHeffterArray_heffter6Even {n : ℕ} (hn : Even n) (h6 : 6 ≤ n) :
    IsIntRelativeHeffterArray n 6 6 (ofIntArray (2 * n * 6 + 6) (heffter6Even n)) :=
  (isIntRelativeHeffterArrayInt_heffter6Even hn h6).toIsIntRelativeHeffterArray

/-- Bundled integer relative Heffter array `H_6(n; 6)` constructed from `heffter6Even n` for
even `n ≥ 6`. -/
def heffter6EvenArray {n : ℕ} (hn : Even n) (h6 : 6 ≤ n) : IntRelativeHeffterArray n 6 6 :=
  IntRelativeHeffterArray.ofInt (heffter6Even n)
    (isIntRelativeHeffterArrayInt_heffter6Even hn h6)

lemma heffter6EvenArray_def {n : ℕ} (hn : Even n) (h6 : 6 ≤ n) :
    heffter6EvenArray hn h6 =
      IntRelativeHeffterArray.ofInt (heffter6Even n)
        (isIntRelativeHeffterArrayInt_heffter6Even hn h6) := rfl

@[simp] lemma heffter6EvenArray_entries {n : ℕ} (hn : Even n) (h6 : 6 ≤ n) :
    (heffter6EvenArray hn h6).entries = ofIntArray (2 * n * 6 + 6) (heffter6Even n) := rfl

/-- Concrete non-vacuity witness: `heffter6Even 6` is an integer relative Heffter array
`H_6(6; 6)`. -/
theorem isIntRelativeHeffterArrayInt_heffter6Even_six :
    IsIntRelativeHeffterArrayInt 6 6 6 (heffter6Even 6) :=
  isIntRelativeHeffterArrayInt_heffter6Even ⟨3, rfl⟩ (by omega)

/-- Hypothesis sharpness (`6 ≤ n`): `heffter6Even 4` is not an integer relative Heffter array
`H_6(4; 6)`. -/
theorem not_isIntRelativeHeffterArrayInt_heffter6Even_four :
    ¬ IsIntRelativeHeffterArrayInt 4 6 6 (heffter6Even 4) := by
  intro h
  have hrow := h.2.2.1 0
  have hnone : heffter6Even 4 = fun _ _ ↦ none := by
    funext r c; exact heffter6Even_of_lt (by omega) r c
  rw [hnone, rowCount_none] at hrow
  omega

/-- Hypothesis sharpness (`Even n`): `heffter6Even 7` is not an integer relative Heffter array
`H_6(7; 6)`. -/
theorem not_isIntRelativeHeffterArrayInt_heffter6Even_seven :
    ¬ IsIntRelativeHeffterArrayInt 7 6 6 (heffter6Even 7) := by
  intro h
  have hrow := h.2.2.1 0
  have hnone : heffter6Even 7 = fun _ _ ↦ none := by
    funext r c; exact heffter6Even_of_not_even (by rintro ⟨k, hk⟩; omega) r c
  rw [hnone, rowCount_none] at hrow
  omega

end EvenBlock
end HeffterArray
