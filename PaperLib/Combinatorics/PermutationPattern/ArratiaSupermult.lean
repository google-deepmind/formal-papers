module

public import PaperLib.Combinatorics.PermutationPattern.MarcusTardos
public import PaperLib.Combinatorics.PermutationPattern.SkewSum

/-!
# Arratia Supermultiplicativity and Block Sums of Permutations

Direct sums and skew sums on `Equiv.Perm (Fin n)` (including length zero), multi-block list sums
`directSumList` and `skewSumList` with entry-evaluation and same-dimension injectivity APIs,
Arratia's irreducibility-preservation theorem (`IsSumIrreducible` under `directSumPerm` and
`IsSkewIrreducible` under `skewSumPerm`), Arratia supermultiplicativity
`|S_m(τ)| · |S_n(τ)| ≤ |S_{m + n}(τ)|`, and the integer exponential-bound bridge from the
Marcus–Tardos theorem, proved under standard Lean axioms.

## Main declarations

- `Equiv.Perm.directSumPerm`, `Equiv.Perm.skewSumPerm`, their `_def`, `*_castAdd`, `*_natAdd`,
  `val_*_lt`, `val_*_ge`, injectivity theorems, and bridges (`PatternPerm.ofPerm_directSumPerm`,
  `PatternPerm.ofPerm_skewSumPerm`, `PatternPerm.perm_directSum_eq_directSumPerm`,
  `PatternPerm.perm_skewSum_eq_skewSumPerm`).
- `Equiv.Perm.directSumList`, `Equiv.Perm.skewSumList`, cons and multi-block entry evaluation
  (`val_directSumList_block`, `val_skewSumList_block`), and same-dimension injectivity
  (`eq_of_directSumList_eq`, `directSumList_injective`, `eq_of_skewSumList_eq`,
  `skewSumList_injective`).
- `PatternPerm.IsSumIrreducible.avoidsPattern_directSumPerm`,
  `PatternPerm.IsSkewIrreducible.avoidsPattern_skewSumPerm`,
  `PatternPerm.IsSumIrreducible.avoidsPattern_directSumList`,
  `PatternPerm.IsSkewIrreducible.avoidsPattern_skewSumList`: avoidance preservation.
- `Equiv.Perm.card_avoidsPattern_mul_le`, `PatternPerm.card_avoidsPattern_mul_le`,
  `PatternPerm.exists_card_avoidsPattern_le_pow`: Arratia supermultiplicativity and integer
  exponential bound.

## References

* Neal Madras, Lerna Pehlivan, *Large Deviations for Permutations Avoiding Monotone Patterns*,
  arXiv:1606.07906 (2016) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Direct sum and skew sum on `Equiv.Perm (Fin n)` -/

namespace Equiv.Perm

section BinarySums

/-- The direct sum `α ⊕ β` on `Equiv.Perm`, acting as `α` on `< m` and `β` shifted up by `m`
on `≥ m`. -/
def directSumPerm {m n : ℕ} (α : Perm (Fin m)) (β : Perm (Fin n)) : Perm (Fin (m + n)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr α β).trans finSumFinEquiv)

theorem directSumPerm_def {m n : ℕ} (α : Perm (Fin m)) (β : Perm (Fin n)) :
    α.directSumPerm β = finSumFinEquiv.symm.trans ((Equiv.sumCongr α β).trans finSumFinEquiv) :=
  by rfl

/-- Evaluation of `α.directSumPerm β` on the left block `Fin.castAdd n i`. -/
@[simp, grind =] theorem directSumPerm_castAdd {m n : ℕ} (α : Perm (Fin m)) (β : Perm (Fin n))
    (i : Fin m) : (α.directSumPerm β) (Fin.castAdd n i) = Fin.castAdd n (α i) := by
  change finSumFinEquiv (Equiv.sumCongr α β (finSumFinEquiv.symm (Fin.castAdd n i))) =
    Fin.castAdd n (α i)
  rw [← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]; rfl

/-- Evaluation of `α.directSumPerm β` on the right block `Fin.natAdd m j`. -/
@[simp, grind =] theorem directSumPerm_natAdd {m n : ℕ} (α : Perm (Fin m)) (β : Perm (Fin n))
    (j : Fin n) : (α.directSumPerm β) (Fin.natAdd m j) = Fin.natAdd m (β j) := by
  change finSumFinEquiv (Equiv.sumCongr α β (finSumFinEquiv.symm (Fin.natAdd m j))) =
    Fin.natAdd m (β j)
  rw [← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]; rfl

/-- Value of `(α.directSumPerm β) x` in `ℕ` when `x.val < m`. -/
@[simp, grind =] theorem val_directSumPerm_lt {m n : ℕ} (α : Perm (Fin m)) (β : Perm (Fin n))
    {x : Fin (m + n)} (hx : x.val < m) :
    ((α.directSumPerm β) x).val = (α ⟨x.val, hx⟩).val := by
  calc ((α.directSumPerm β) x).val
      = ((α.directSumPerm β) (Fin.castAdd n ⟨x.val, hx⟩)).val :=
        congrArg (fun z ↦ ((α.directSumPerm β) z).val) (Fin.ext rfl)
    _ = (α ⟨x.val, hx⟩).val := by rw [directSumPerm_castAdd, Fin.val_castAdd]

/-- Value of `(α.directSumPerm β) x` in `ℕ` when `m ≤ x.val`. -/
@[simp, grind =] theorem val_directSumPerm_ge {m n : ℕ} (α : Perm (Fin m)) (β : Perm (Fin n))
    {x : Fin (m + n)} (hx : m ≤ x.val) :
    ((α.directSumPerm β) x).val = m + (β ⟨x.val - m, by have := x.isLt; omega⟩).val := by
  calc ((α.directSumPerm β) x).val
      = ((α.directSumPerm β) (Fin.natAdd m ⟨x.val - m, by have := x.isLt; omega⟩)).val :=
        congrArg (fun z ↦ ((α.directSumPerm β) z).val) (Fin.ext (by simp; omega))
    _ = m + (β ⟨x.val - m, by have := x.isLt; omega⟩).val := by
        rw [directSumPerm_natAdd, Fin.val_natAdd]

/-- Unified piecewise value formula for `(α.directSumPerm β) x` in `ℕ`. -/
theorem val_directSumPerm {m n : ℕ} (α : Perm (Fin m)) (β : Perm (Fin n)) (x : Fin (m + n)) :
    ((α.directSumPerm β) x).val =
      if h : x.val < m then (α ⟨x.val, h⟩).val
      else m + (β ⟨x.val - m, by have := x.isLt; omega⟩).val := by
  by_cases h : x.val < m
  · simp [h]
  · simp [h, Nat.le_of_not_lt h]

/-- `directSumPerm` is jointly injective in both arguments. -/
@[simp, grind =] theorem directSumPerm_inj {m n : ℕ} {α₁ α₂ : Perm (Fin m)}
    {β₁ β₂ : Perm (Fin n)} :
    α₁.directSumPerm β₁ = α₂.directSumPerm β₂ ↔ α₁ = α₂ ∧ β₁ = β₂ := by
  refine ⟨fun h ↦ ⟨Equiv.ext fun i ↦ Fin.ext ?_, Equiv.ext fun j ↦ Fin.ext ?_⟩, ?_⟩
  · have hval := congrArg (fun f : Perm (Fin (m + n)) ↦ (f (Fin.castAdd n i)).val) h
    simpa only [directSumPerm_castAdd, Fin.val_castAdd] using hval
  · have hval := congrArg (fun f : Perm (Fin (m + n)) ↦ (f (Fin.natAdd m j)).val) h
    simpa only [directSumPerm_natAdd, Fin.val_natAdd, Nat.add_left_cancel_iff] using hval
  · rintro ⟨rfl, rfl⟩; rfl

/-- Pairwise injectivity of `directSumPerm` on `Perm (Fin m) × Perm (Fin n)`. -/
theorem directSumPerm_injective (m n : ℕ) :
    Function.Injective (fun p : Perm (Fin m) × Perm (Fin n) ↦ p.1.directSumPerm p.2) :=
  fun _ _ h ↦ Prod.ext (directSumPerm_inj.mp h).1 (directSumPerm_inj.mp h).2

/-- The direct sum of two identity permutations is the identity permutation. -/
@[simp, grind =] theorem directSumPerm_one (m n : ℕ) :
    (1 : Perm (Fin m)).directSumPerm (1 : Perm (Fin n)) = 1 := by
  ext x; induction x using Fin.addCases <;> simp

/-- Direct sum commutes with permutation multiplication. -/
@[simp, grind =] theorem directSumPerm_mul {m n : ℕ} (α₁ α₂ : Perm (Fin m))
    (β₁ β₂ : Perm (Fin n)) :
    (α₁.directSumPerm β₁) * (α₂.directSumPerm β₂) = (α₁ * α₂).directSumPerm (β₁ * β₂) := by
  ext x; induction x using Fin.addCases <;> simp [Equiv.Perm.mul_apply]

/-- Direct sum commutes with natural-number powers. -/
@[simp, grind =] theorem directSumPerm_pow {m n : ℕ} (α : Perm (Fin m)) (β : Perm (Fin n))
    (k : ℕ) : (α.directSumPerm β) ^ k = (α ^ k).directSumPerm (β ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih, directSumPerm_mul]

/-- Direct sum commutes with permutation inversion. -/
@[simp, grind =] theorem directSumPerm_inv {m n : ℕ} (α : Perm (Fin m)) (β : Perm (Fin n)) :
    (α.directSumPerm β)⁻¹ = α⁻¹.directSumPerm β⁻¹ := by
  symm; refine eq_inv_of_mul_eq_one_left ?_
  rw [directSumPerm_mul, inv_mul_cancel, inv_mul_cancel, directSumPerm_one]

/-- The skew sum `α ⊖ β` on `Equiv.Perm`, shifting `α` up by `n` on `< m` and placing `β` on
`≥ m`. -/
def skewSumPerm {m n : ℕ} (α : Perm (Fin m)) (β : Perm (Fin n)) : Perm (Fin (m + n)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr α β).trans
    ((Equiv.sumComm (Fin m) (Fin n)).trans
      (finSumFinEquiv.trans (finCongr (Nat.add_comm n m)))))

theorem skewSumPerm_def {m n : ℕ} (α : Perm (Fin m)) (β : Perm (Fin n)) :
    α.skewSumPerm β =
      finSumFinEquiv.symm.trans ((Equiv.sumCongr α β).trans
        ((Equiv.sumComm (Fin m) (Fin n)).trans
          (finSumFinEquiv.trans (finCongr (Nat.add_comm n m))))) := by rfl

/-- Evaluation of `α.skewSumPerm β` on the left block `Fin.castAdd n i`. -/
@[simp, grind =] theorem skewSumPerm_castAdd {m n : ℕ} (α : Perm (Fin m)) (β : Perm (Fin n))
    (i : Fin m) : (α.skewSumPerm β) (Fin.castAdd n i) = Fin.addNat (α i) n := by
  ext
  change (finCongr (Nat.add_comm n m) (finSumFinEquiv (Equiv.sumComm _ _
    (Equiv.sumCongr α β (finSumFinEquiv.symm (Fin.castAdd n i)))))).val = (α i).val + n
  rw [← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]; simp [Nat.add_comm]

/-- Evaluation of `α.skewSumPerm β` on the right block `Fin.natAdd m j`. -/
@[simp, grind =] theorem skewSumPerm_natAdd {m n : ℕ} (α : Perm (Fin m)) (β : Perm (Fin n))
    (j : Fin n) :
    (α.skewSumPerm β) (Fin.natAdd m j) = Fin.castLE (Nat.le_add_left n m) (β j) := by
  ext
  change (finCongr (Nat.add_comm n m) (finSumFinEquiv (Equiv.sumComm _ _
    (Equiv.sumCongr α β (finSumFinEquiv.symm (Fin.natAdd m j)))))).val = (β j).val
  rw [← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]; simp

/-- Value of `(α.skewSumPerm β) x` in `ℕ` when `x.val < m`. -/
@[simp, grind =] theorem val_skewSumPerm_lt {m n : ℕ} (α : Perm (Fin m)) (β : Perm (Fin n))
    {x : Fin (m + n)} (hx : x.val < m) :
    ((α.skewSumPerm β) x).val = (α ⟨x.val, hx⟩).val + n := by
  calc ((α.skewSumPerm β) x).val
      = ((α.skewSumPerm β) (Fin.castAdd n ⟨x.val, hx⟩)).val :=
        congrArg (fun z ↦ ((α.skewSumPerm β) z).val) (Fin.ext rfl)
    _ = (α ⟨x.val, hx⟩).val + n := by rw [skewSumPerm_castAdd, Fin.val_addNat]

/-- Value of `(α.skewSumPerm β) x` in `ℕ` when `m ≤ x.val`. -/
@[simp, grind =] theorem val_skewSumPerm_ge {m n : ℕ} (α : Perm (Fin m)) (β : Perm (Fin n))
    {x : Fin (m + n)} (hx : m ≤ x.val) :
    ((α.skewSumPerm β) x).val = (β ⟨x.val - m, by have := x.isLt; omega⟩).val := by
  calc ((α.skewSumPerm β) x).val
      = ((α.skewSumPerm β) (Fin.natAdd m ⟨x.val - m, by have := x.isLt; omega⟩)).val :=
        congrArg (fun z ↦ ((α.skewSumPerm β) z).val) (Fin.ext (by simp; omega))
    _ = (β ⟨x.val - m, by have := x.isLt; omega⟩).val := by
        rw [skewSumPerm_natAdd, Fin.val_castLE]

/-- Unified piecewise value formula for `(α.skewSumPerm β) x` in `ℕ`. -/
theorem val_skewSumPerm {m n : ℕ} (α : Perm (Fin m)) (β : Perm (Fin n)) (x : Fin (m + n)) :
    ((α.skewSumPerm β) x).val =
      if h : x.val < m then (α ⟨x.val, h⟩).val + n
      else (β ⟨x.val - m, by have := x.isLt; omega⟩).val := by
  by_cases h : x.val < m
  · simp [h]
  · simp [h, Nat.le_of_not_lt h]

/-- `skewSumPerm` is jointly injective in both arguments. -/
@[simp, grind =] theorem skewSumPerm_inj {m n : ℕ} {α₁ α₂ : Perm (Fin m)}
    {β₁ β₂ : Perm (Fin n)} :
    α₁.skewSumPerm β₁ = α₂.skewSumPerm β₂ ↔ α₁ = α₂ ∧ β₁ = β₂ := by
  refine ⟨fun h ↦ ⟨Equiv.ext fun i ↦ Fin.ext ?_, Equiv.ext fun j ↦ Fin.ext ?_⟩, ?_⟩
  · have hval := congrArg (fun f : Perm (Fin (m + n)) ↦ (f (Fin.castAdd n i)).val) h
    simpa only [skewSumPerm_castAdd, Fin.val_addNat, Nat.add_right_cancel_iff] using hval
  · have hval := congrArg (fun f : Perm (Fin (m + n)) ↦ (f (Fin.natAdd m j)).val) h
    simpa only [skewSumPerm_natAdd, Fin.val_castLE] using hval
  · rintro ⟨rfl, rfl⟩; rfl

/-- Pairwise injectivity of `skewSumPerm` on `Perm (Fin m) × Perm (Fin n)`. -/
theorem skewSumPerm_injective (m n : ℕ) :
    Function.Injective (fun p : Perm (Fin m) × Perm (Fin n) ↦ p.1.skewSumPerm p.2) :=
  fun _ _ h ↦ Prod.ext (skewSumPerm_inj.mp h).1 (skewSumPerm_inj.mp h).2

/-- Skew sum of order-reversing involutions `Fin.revPerm` is `Fin.revPerm`. -/
@[simp, grind =] theorem skewSumPerm_fin_revPerm (m n : ℕ) :
    (Fin.revPerm : Perm (Fin m)).skewSumPerm (Fin.revPerm : Perm (Fin n)) = Fin.revPerm := by
  ext x; induction x using Fin.addCases with
  | left i => simp [Fin.revPerm_apply]; omega
  | right j => simp [Fin.revPerm_apply]; omega

end BinarySums

/-! ### 2. Multi-block list sums `directSumList` and `skewSumList` -/

section ListSums

/-- Multi-block direct sum of a list of permutations `(k, π) : Σ k, Perm (Fin k)` on
`Fin (bs.map Sigma.fst).sum`. -/
def directSumList : (bs : List (Σ k, Perm (Fin k))) → Perm (Fin (bs.map Sigma.fst).sum)
  | [] => 1
  | b :: bs => Equiv.permCongr (finCongr (by simp)) (b.2.directSumPerm (directSumList bs))

/-- Multi-block skew sum of a list of permutations `(k, π) : Σ k, Perm (Fin k)` on
`Fin (bs.map Sigma.fst).sum`. -/
def skewSumList : (bs : List (Σ k, Perm (Fin k))) → Perm (Fin (bs.map Sigma.fst).sum)
  | [] => 1
  | b :: bs => Equiv.permCongr (finCongr (by simp)) (b.2.skewSumPerm (skewSumList bs))

theorem directSumList_nil : directSumList [] = 1 := by rfl

theorem directSumList_cons (b : Σ k, Perm (Fin k)) (bs : List (Σ k, Perm (Fin k))) :
    directSumList (b :: bs) =
      Equiv.permCongr (finCongr (by simp)) (b.2.directSumPerm (directSumList bs)) := by rfl

theorem skewSumList_nil : skewSumList [] = 1 := by rfl

theorem skewSumList_cons (b : Σ k, Perm (Fin k)) (bs : List (Σ k, Perm (Fin k))) :
    skewSumList (b :: bs) =
      Equiv.permCongr (finCongr (by simp)) (b.2.skewSumPerm (skewSumList bs)) := by rfl

private lemma val_permCongr_finCongr {m n : ℕ} (h : m = n) (σ : Perm (Fin m)) (x : Fin n) :
    (Equiv.permCongr (finCongr h) σ x).val = (σ ⟨x.val, h ▸ x.isLt⟩).val := by
  subst h; rfl

/-- Cons entry evaluation of `directSumList (b :: bs)` in the head block `x.val < b.1`. -/
theorem val_directSumList_cons_lt (b : Σ k, Perm (Fin k)) (bs : List (Σ k, Perm (Fin k)))
    {x : Fin ((b :: bs).map Sigma.fst).sum} (hx : x.val < b.1) :
    (directSumList (b :: bs) x).val = (b.2 ⟨x.val, hx⟩).val := by
  rw [directSumList_cons, val_permCongr_finCongr]
  exact val_directSumPerm_lt b.2 (directSumList bs) hx

/-- Cons entry evaluation of `directSumList (b :: bs)` in the tail blocks `b.1 ≤ x.val`. -/
theorem val_directSumList_cons_ge (b : Σ k, Perm (Fin k)) (bs : List (Σ k, Perm (Fin k)))
    {x : Fin ((b :: bs).map Sigma.fst).sum} (hx : b.1 ≤ x.val) :
    (directSumList (b :: bs) x).val =
      b.1 + (directSumList bs ⟨x.val - b.1, by have := x.isLt; simp at this; omega⟩).val := by
  rw [directSumList_cons, val_permCongr_finCongr]
  exact val_directSumPerm_ge b.2 (directSumList bs) hx

/-- Cons entry evaluation of `skewSumList (b :: bs)` in the head block `x.val < b.1`. -/
theorem val_skewSumList_cons_lt (b : Σ k, Perm (Fin k)) (bs : List (Σ k, Perm (Fin k)))
    {x : Fin ((b :: bs).map Sigma.fst).sum} (hx : x.val < b.1) :
    (skewSumList (b :: bs) x).val = (b.2 ⟨x.val, hx⟩).val + (bs.map Sigma.fst).sum := by
  rw [skewSumList_cons, val_permCongr_finCongr]
  exact val_skewSumPerm_lt b.2 (skewSumList bs) hx

/-- Cons entry evaluation of `skewSumList (b :: bs)` in the tail blocks `b.1 ≤ x.val`. -/
theorem val_skewSumList_cons_ge (b : Σ k, Perm (Fin k)) (bs : List (Σ k, Perm (Fin k)))
    {x : Fin ((b :: bs).map Sigma.fst).sum} (hx : b.1 ≤ x.val) :
    (skewSumList (b :: bs) x).val =
      (skewSumList bs ⟨x.val - b.1, by have := x.isLt; simp at this; omega⟩).val := by
  rw [skewSumList_cons, val_permCongr_finCongr]
  exact val_skewSumPerm_ge b.2 (skewSumList bs) hx

/-- Prefix block offset bound: the prefix sum before block `r` plus any local index
`j : Fin bs[r].1` is strictly less than the total block-length sum. -/
theorem sum_map_fst_take_add_lt (bs : List (Σ k, Perm (Fin k))) {r : ℕ} (hr : r < bs.length)
    (j : Fin bs[r].1) :
    ((bs.take r).map Sigma.fst).sum + j.val < (bs.map Sigma.fst).sum := by
  induction bs generalizing r with
  | nil => simp at hr
  | cons b bs ih =>
    cases r with
    | zero =>
      simp only [List.take_zero, List.map_nil, List.sum_nil, zero_add, List.getElem_cons_zero]
        at j ⊢
      have := j.isLt; simp; omega
    | succ r' =>
      have hr' : r' < bs.length := by simpa using hr
      have ih' := ih hr' j
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons,
        List.getElem_cons_succ] at ih' ⊢
      omega

/-- Multi-block entry evaluation of `directSumList bs` at position `j` inside block `r`. -/
theorem val_directSumList_block {bs : List (Σ k, Perm (Fin k))} {r : ℕ} (hr : r < bs.length)
    (j : Fin bs[r].1) {x : Fin (bs.map Sigma.fst).sum}
    (hx : x.val = ((bs.take r).map Sigma.fst).sum + j.val) :
    (directSumList bs x).val = ((bs.take r).map Sigma.fst).sum + (bs[r].2 j).val := by
  induction bs generalizing r with
  | nil => simp at hr
  | cons b bs ih =>
    cases r with
    | zero =>
      simp only [List.take_zero, List.map_nil, List.sum_nil, zero_add,
        List.getElem_cons_zero] at hx ⊢
      have hxlt : x.val < b.1 := by rw [hx]; exact j.isLt
      rw [val_directSumList_cons_lt b bs hxlt]
      exact congrArg (fun i : Fin b.1 ↦ (b.2 i).val) (Fin.ext hx)
    | succ r' =>
      have hr' : r' < bs.length := by simpa using hr
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons,
        List.getElem_cons_succ] at hx ⊢
      have hxge : b.1 ≤ x.val := by omega
      rw [val_directSumList_cons_ge b bs hxge]
      have hsub : (⟨x.val - b.1, by have := x.isLt; simp at this; omega⟩ :
          Fin (bs.map Sigma.fst).sum).val = ((bs.take r').map Sigma.fst).sum + j.val := by
        dsimp; omega
      rw [ih hr' j hsub, add_assoc]

/-- Multi-block entry evaluation of `skewSumList bs` at position `j` inside block `r`. -/
theorem val_skewSumList_block {bs : List (Σ k, Perm (Fin k))} {r : ℕ} (hr : r < bs.length)
    (j : Fin bs[r].1) {x : Fin (bs.map Sigma.fst).sum}
    (hx : x.val = ((bs.take r).map Sigma.fst).sum + j.val) :
    (skewSumList bs x).val = (bs[r].2 j).val + ((bs.drop (r + 1)).map Sigma.fst).sum := by
  induction bs generalizing r with
  | nil => simp at hr
  | cons b bs ih =>
    cases r with
    | zero =>
      simp only [List.take_zero, List.map_nil, List.sum_nil, zero_add, List.getElem_cons_zero,
        List.drop_succ_cons, List.drop_zero] at hx ⊢
      have hxlt : x.val < b.1 := by rw [hx]; exact j.isLt
      rw [val_skewSumList_cons_lt b bs hxlt]
      exact congrArg (fun i : Fin b.1 ↦ (b.2 i).val + (bs.map Sigma.fst).sum) (Fin.ext hx)
    | succ r' =>
      have hr' : r' < bs.length := by simpa using hr
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ,
        List.drop_succ_cons] at hx ⊢
      have hxge : b.1 ≤ x.val := by omega
      rw [val_skewSumList_cons_ge b bs hxge]
      have hsub : (⟨x.val - b.1, by have := x.isLt; simp at this; omega⟩ :
          Fin (bs.map Sigma.fst).sum).val = ((bs.take r').map Sigma.fst).sum + j.val := by
        dsimp; omega
      exact ih hr' j hsub

/-- Same-dimension injectivity of `directSumList`. -/
theorem eq_of_directSumList_eq {bs₁ bs₂ : List (Σ k, Perm (Fin k))}
    (hdim : bs₁.map Sigma.fst = bs₂.map Sigma.fst)
    (heq : Equiv.permCongr (finCongr (congrArg List.sum hdim)) (directSumList bs₁) =
      directSumList bs₂) : bs₁ = bs₂ := by
  induction bs₁ generalizing bs₂ with
  | nil =>
    cases bs₂ with
    | nil => rfl
    | cons _ _ => simp at hdim
  | cons a as ih =>
    cases bs₂ with
    | nil => simp at hdim
    | cons b bs =>
      rcases a with ⟨k₁, α₁⟩; rcases b with ⟨k₂, α₂⟩
      simp only [List.map_cons, List.cons.injEq] at hdim
      rcases hdim with ⟨hk, hdim'⟩
      subst hk
      have hsum : (as.map Sigma.fst).sum = (bs.map Sigma.fst).sum := congrArg List.sum hdim'
      have hα : α₁ = α₂ := Equiv.ext fun i ↦ Fin.ext <| by
        let x : Fin ((⟨k₁, α₂⟩ :: bs).map Sigma.fst).sum := ⟨i.val, by simp; omega⟩
        have hv := congrArg
          (fun f : Perm (Fin ((⟨k₁, α₂⟩ :: bs).map Sigma.fst).sum) ↦ (f x).val) heq
        rw [val_permCongr_finCongr] at hv
        rw [val_directSumList_cons_lt ⟨k₁, α₁⟩ as i.isLt,
          val_directSumList_cons_lt ⟨k₁, α₂⟩ bs i.isLt] at hv
        exact hv
      have htail : Equiv.permCongr (finCongr hsum) (directSumList as) = directSumList bs := by
        refine Equiv.ext fun j ↦ Fin.ext ?_
        rw [val_permCongr_finCongr]
        let x : Fin ((⟨k₁, α₂⟩ :: bs).map Sigma.fst).sum := ⟨k₁ + j.val, by simp⟩
        have hv := congrArg
          (fun f : Perm (Fin ((⟨k₁, α₂⟩ :: bs).map Sigma.fst).sum) ↦ (f x).val) heq
        rw [val_permCongr_finCongr] at hv
        have hx1 : k₁ ≤ (⟨x.val, (congrArg List.sum hdim).symm ▸ x.isLt⟩ :
            Fin ((⟨k₁, α₁⟩ :: as).map Sigma.fst).sum).val := by dsimp [x]; omega
        have hx2 : k₁ ≤ x.val := by dsimp [x]; omega
        rw [val_directSumList_cons_ge ⟨k₁, α₁⟩ as hx1,
          val_directSumList_cons_ge ⟨k₁, α₂⟩ bs hx2] at hv
        have hL : (directSumList as ⟨(⟨x.val, (congrArg List.sum hdim).symm ▸ x.isLt⟩ :
            Fin ((⟨k₁, α₁⟩ :: as).map Sigma.fst).sum).val - k₁,
            by dsimp [x]; have := j.isLt; omega⟩).val =
            (directSumList as ⟨j.val, hsum.symm ▸ j.isLt⟩).val :=
          congrArg (fun z ↦ (directSumList as z).val) (Fin.ext (by dsimp [x]; omega))
        have hR : (directSumList bs ⟨x.val - k₁, by dsimp [x]; have := j.isLt; omega⟩).val =
            (directSumList bs j).val :=
          congrArg (fun z ↦ (directSumList bs z).val) (Fin.ext (by dsimp [x]; omega))
        dsimp only at hv
        rw [hL, hR] at hv
        exact Nat.add_left_cancel hv
      subst hα
      exact congrArg (⟨k₁, α₁⟩ :: ·) (ih hdim' htail)

/-- Same-dimension injectivity of `directSumList` as `Function.Injective` on lists with fixed
dimension profile `dims`. -/
theorem directSumList_injective (dims : List ℕ) :
    Function.Injective
      (fun bs : {bs : List (Σ k, Perm (Fin k)) // bs.map Sigma.fst = dims} ↦
        Equiv.permCongr (finCongr (congrArg List.sum bs.property)) (directSumList bs.val)) := by
  rintro ⟨bs₁, h₁⟩ ⟨bs₂, h₂⟩ heq
  apply Subtype.ext
  have hdim : bs₁.map Sigma.fst = bs₂.map Sigma.fst := h₁.trans h₂.symm
  refine eq_of_directSumList_eq hdim ?_
  ext x
  have hv := congrArg (fun f : Perm (Fin dims.sum) ↦ (f (x.cast (congrArg List.sum h₂))).val) heq
  dsimp only at hv
  rw [val_permCongr_finCongr, val_permCongr_finCongr] at hv
  rw [val_permCongr_finCongr]
  exact hv

/-- Same-dimension injectivity of `skewSumList`. -/
theorem eq_of_skewSumList_eq {bs₁ bs₂ : List (Σ k, Perm (Fin k))}
    (hdim : bs₁.map Sigma.fst = bs₂.map Sigma.fst)
    (heq : Equiv.permCongr (finCongr (congrArg List.sum hdim)) (skewSumList bs₁) =
      skewSumList bs₂) : bs₁ = bs₂ := by
  induction bs₁ generalizing bs₂ with
  | nil =>
    cases bs₂ with
    | nil => rfl
    | cons _ _ => simp at hdim
  | cons a as ih =>
    cases bs₂ with
    | nil => simp at hdim
    | cons b bs =>
      rcases a with ⟨k₁, α₁⟩; rcases b with ⟨k₂, α₂⟩
      simp only [List.map_cons, List.cons.injEq] at hdim
      rcases hdim with ⟨hk, hdim'⟩
      subst hk
      have hsum : (as.map Sigma.fst).sum = (bs.map Sigma.fst).sum := congrArg List.sum hdim'
      have hα : α₁ = α₂ := Equiv.ext fun i ↦ Fin.ext <| by
        let x : Fin ((⟨k₁, α₂⟩ :: bs).map Sigma.fst).sum := ⟨i.val, by simp; omega⟩
        have hv := congrArg
          (fun f : Perm (Fin ((⟨k₁, α₂⟩ :: bs).map Sigma.fst).sum) ↦ (f x).val) heq
        rw [val_permCongr_finCongr] at hv
        rw [val_skewSumList_cons_lt ⟨k₁, α₁⟩ as i.isLt,
          val_skewSumList_cons_lt ⟨k₁, α₂⟩ bs i.isLt, hsum] at hv
        exact Nat.add_right_cancel hv
      have htail : Equiv.permCongr (finCongr hsum) (skewSumList as) = skewSumList bs := by
        refine Equiv.ext fun j ↦ Fin.ext ?_
        rw [val_permCongr_finCongr]
        let x : Fin ((⟨k₁, α₂⟩ :: bs).map Sigma.fst).sum := ⟨k₁ + j.val, by simp⟩
        have hv := congrArg
          (fun f : Perm (Fin ((⟨k₁, α₂⟩ :: bs).map Sigma.fst).sum) ↦ (f x).val) heq
        rw [val_permCongr_finCongr] at hv
        have hx1 : k₁ ≤ (⟨x.val, (congrArg List.sum hdim).symm ▸ x.isLt⟩ :
            Fin ((⟨k₁, α₁⟩ :: as).map Sigma.fst).sum).val := by dsimp [x]; omega
        have hx2 : k₁ ≤ x.val := by dsimp [x]; omega
        rw [val_skewSumList_cons_ge ⟨k₁, α₁⟩ as hx1,
          val_skewSumList_cons_ge ⟨k₁, α₂⟩ bs hx2] at hv
        have hL : (skewSumList as ⟨(⟨x.val, (congrArg List.sum hdim).symm ▸ x.isLt⟩ :
            Fin ((⟨k₁, α₁⟩ :: as).map Sigma.fst).sum).val - k₁,
            by dsimp [x]; have := j.isLt; omega⟩).val =
            (skewSumList as ⟨j.val, hsum.symm ▸ j.isLt⟩).val :=
          congrArg (fun z ↦ (skewSumList as z).val) (Fin.ext (by dsimp [x]; omega))
        have hR : (skewSumList bs ⟨x.val - k₁, by dsimp [x]; have := j.isLt; omega⟩).val =
            (skewSumList bs j).val :=
          congrArg (fun z ↦ (skewSumList bs z).val) (Fin.ext (by dsimp [x]; omega))
        rw [hL, hR] at hv
        exact hv
      subst hα
      exact congrArg (⟨k₁, α₁⟩ :: ·) (ih hdim' htail)

/-- Same-dimension injectivity of `skewSumList` as `Function.Injective` on lists with fixed
dimension profile `dims`. -/
theorem skewSumList_injective (dims : List ℕ) :
    Function.Injective
      (fun bs : {bs : List (Σ k, Perm (Fin k)) // bs.map Sigma.fst = dims} ↦
        Equiv.permCongr (finCongr (congrArg List.sum bs.property)) (skewSumList bs.val)) := by
  rintro ⟨bs₁, h₁⟩ ⟨bs₂, h₂⟩ heq
  apply Subtype.ext
  have hdim : bs₁.map Sigma.fst = bs₂.map Sigma.fst := h₁.trans h₂.symm
  refine eq_of_skewSumList_eq hdim ?_
  ext x
  have hv := congrArg (fun f : Perm (Fin dims.sum) ↦ (f (x.cast (congrArg List.sum h₂))).val) heq
  dsimp only at hv
  rw [val_permCongr_finCongr, val_permCongr_finCongr] at hv
  rw [val_permCongr_finCongr]
  exact hv

end ListSums

end Equiv.Perm

/-! ### 3. Bridges to `PatternPerm` and Arratia's irreducibility preservation -/

namespace PatternPerm

section Bridges

/-- For `0 < m` and `0 < n`, `ofPerm` sends `α.directSumPerm β` to `directSum`. -/
@[simp, grind =] theorem ofPerm_directSumPerm {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (α : Equiv.Perm (Fin m)) (β : Equiv.Perm (Fin n)) :
    ofPerm (Nat.add_pos_left hm n) (α.directSumPerm β) =
      (ofPerm hm α).directSum (ofPerm hn β) := by
  refine eq_of_size_eq rfl fun x ↦ ?_
  have hL := Equiv.Perm.val_directSumPerm α β ⟨x.val, x.isLt⟩
  have hR := val_perm_directSum (ofPerm hm α) (ofPerm hn β) (x.cast rfl)
  exact hL.trans hR.symm

/-- For `0 < m` and `0 < n`, `ofPerm` sends `α.skewSumPerm β` to `skewSum`. -/
@[simp, grind =] theorem ofPerm_skewSumPerm {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (α : Equiv.Perm (Fin m)) (β : Equiv.Perm (Fin n)) :
    ofPerm (Nat.add_pos_left hm n) (α.skewSumPerm β) =
      (ofPerm hm α).skewSum (ofPerm hn β) := by
  refine eq_of_size_eq rfl fun x ↦ ?_
  have hL := Equiv.Perm.val_skewSumPerm α β ⟨x.val, x.isLt⟩
  have hR := val_perm_skewSum (ofPerm hm α) (ofPerm hn β) (x.cast rfl)
  exact hL.trans hR.symm

/-- The underlying equivalence of `σ.directSum τ` is `σ.perm.directSumPerm τ.perm`. -/
theorem perm_directSum_eq_directSumPerm (σ τ : PatternPerm) :
    (σ.directSum τ).perm = σ.perm.directSumPerm τ.perm := by
  refine Equiv.ext fun x ↦ Fin.ext ?_
  have hL := val_perm_directSum σ τ (x.cast (size_directSum σ τ).symm)
  have hR := Equiv.Perm.val_directSumPerm σ.perm τ.perm x
  exact hL.trans hR.symm

/-- The underlying equivalence of `σ.skewSum τ` is `σ.perm.skewSumPerm τ.perm`. -/
theorem perm_skewSum_eq_skewSumPerm (σ τ : PatternPerm) :
    (σ.skewSum τ).perm = σ.perm.skewSumPerm τ.perm := by
  refine Equiv.ext fun x ↦ Fin.ext ?_
  have hL := val_perm_skewSum σ τ (x.cast (size_skewSum σ τ).symm)
  have hR := Equiv.Perm.val_skewSumPerm σ.perm τ.perm x
  exact hL.trans hR.symm

end Bridges

section IrreducibilityPreservation

private lemma mem_downward_iff_val_lt_card {k : ℕ} (S : Finset (Fin k))
    (hdown : ∀ ⦃i j : Fin k⦄, j ∈ S → i ≤ j → i ∈ S) (i : Fin k) :
    i ∈ S ↔ i.val < S.card := by
  constructor
  · intro hi
    have hsub : Finset.Iic i ⊆ S := fun j hj ↦ hdown hi (Finset.mem_Iic.mp hj)
    have hle := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hle
    exact hle
  · intro hlt
    by_contra hi
    have hsub : S ⊆ Finset.Iio i := fun j hj ↦ Finset.mem_Iio.mpr <| by
      by_contra hge
      exact hi (hdown hj (not_lt.mp hge))
    have hle := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hle
    omega

private lemma avoidsPattern_permCongr_finCongr {m n : ℕ} (h : m = n) (σ : Equiv.Perm (Fin m))
    (τ : PatternPerm) : (Equiv.permCongr (finCongr h) σ).AvoidsPattern τ ↔ σ.AvoidsPattern τ := by
  subst h; rfl

/-- **Arratia direct-sum preservation**: if `τ` is sum-irreducible and both `α` and `β` avoid `τ`,
then `α.directSumPerm β` avoids `τ`. -/
theorem IsSumIrreducible.avoidsPattern_directSumPerm {τ : PatternPerm}
    (hτ : τ.IsSumIrreducible) {m n : ℕ} {α : Equiv.Perm (Fin m)} {β : Equiv.Perm (Fin n)}
    (hα : α.AvoidsPattern τ) (hβ : β.AvoidsPattern τ) :
    (α.directSumPerm β).AvoidsPattern τ := by
  rw [Equiv.Perm.avoidsPattern_iff, Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
  rintro ⟨e, hiso⟩
  let S : Finset (Fin τ.size) := Finset.univ.filter fun i ↦ (e i).val < m
  let c : ℕ := S.card
  have hc_le : c ≤ τ.size := by
    calc S.card ≤ (Finset.univ : Finset (Fin τ.size)).card := Finset.card_filter_le _ _
      _ = τ.size := Finset.card_fin τ.size
  have hS_iff : ∀ i : Fin τ.size, (e i).val < m ↔ i.val < c := fun i ↦ by
    have hmem : i ∈ S ↔ (e i).val < m := by simp [S]
    refine hmem.symm.trans (mem_downward_iff_val_lt_card S (fun a b hb hab ↦ ?_) i)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact lt_of_le_of_lt (e.monotone hab) hb
  rcases Nat.eq_zero_or_pos c with hc0 | hc0
  · refine hβ ((Equiv.Perm.containsPattern_iff_exists_orderEmbedding β τ).mpr ?_)
    have hge : ∀ i : Fin τ.size, m ≤ (e i).val := fun i ↦ by
      have hi : ¬ (e i).val < m := by rw [hS_iff i, hc0]; omega
      exact not_lt.mp hi
    let eR : Fin τ.size ↪o Fin n := OrderEmbedding.ofStrictMono
      (fun i ↦ ⟨(e i).val - m, by have := hge i; have := (e i).isLt; omega⟩) fun i j hij ↦ by
        have h1 := hge i; have h2 := hge j
        exact Fin.lt_def.mpr (by dsimp; have : (e i).val < (e j).val := e.strictMono hij; omega)
    refine ⟨eR, fun i j ↦ ?_⟩
    have hval := hiso i j
    rw [Fin.lt_def, Equiv.Perm.val_directSumPerm_ge α β (hge i),
      Equiv.Perm.val_directSumPerm_ge α β (hge j), Nat.add_lt_add_iff_left] at hval
    exact hval
  · rcases eq_or_lt_of_le hc_le with hcsz | hcsz
    · refine hα ((Equiv.Perm.containsPattern_iff_exists_orderEmbedding α τ).mpr ?_)
      have hlt : ∀ i : Fin τ.size, (e i).val < m := fun i ↦ by
        rw [hS_iff i, hcsz]; exact i.isLt
      let eL : Fin τ.size ↪o Fin m := OrderEmbedding.ofStrictMono
        (fun i ↦ ⟨(e i).val, hlt i⟩) fun _ _ hij ↦ e.strictMono hij
      refine ⟨eL, fun i j ↦ ?_⟩
      have hval := hiso i j
      rw [Fin.lt_def, Equiv.Perm.val_directSumPerm_lt α β (hlt i),
        Equiv.Perm.val_directSumPerm_lt α β (hlt j)] at hval
      exact hval
    · refine hτ ⟨c, hc0, hcsz, fun i j hi hj ↦ ?_⟩
      have hi' : (e i).val < m := (hS_iff i).mpr hi
      have hj' : m ≤ (e j).val := not_lt.mp (fun h ↦ by have := (hS_iff j).mp h; omega)
      refine (hiso i j).mp (Fin.lt_def.mpr ?_)
      rw [Equiv.Perm.val_directSumPerm_lt α β hi', Equiv.Perm.val_directSumPerm_ge α β hj']
      have hαlt := (α ⟨(e i).val, hi'⟩).isLt
      omega

/-- **Arratia skew-sum preservation**: if `τ` is skew-irreducible and both `α` and `β` avoid `τ`,
then `α.skewSumPerm β` avoids `τ`. -/
theorem IsSkewIrreducible.avoidsPattern_skewSumPerm {τ : PatternPerm}
    (hτ : τ.IsSkewIrreducible) {m n : ℕ} {α : Equiv.Perm (Fin m)} {β : Equiv.Perm (Fin n)}
    (hα : α.AvoidsPattern τ) (hβ : β.AvoidsPattern τ) :
    (α.skewSumPerm β).AvoidsPattern τ := by
  rw [Equiv.Perm.avoidsPattern_iff, Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
  rintro ⟨e, hiso⟩
  let S : Finset (Fin τ.size) := Finset.univ.filter fun i ↦ (e i).val < m
  let c : ℕ := S.card
  have hc_le : c ≤ τ.size := by
    calc S.card ≤ (Finset.univ : Finset (Fin τ.size)).card := Finset.card_filter_le _ _
      _ = τ.size := Finset.card_fin τ.size
  have hS_iff : ∀ i : Fin τ.size, (e i).val < m ↔ i.val < c := fun i ↦ by
    have hmem : i ∈ S ↔ (e i).val < m := by simp [S]
    refine hmem.symm.trans (mem_downward_iff_val_lt_card S (fun a b hb hab ↦ ?_) i)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact lt_of_le_of_lt (e.monotone hab) hb
  rcases Nat.eq_zero_or_pos c with hc0 | hc0
  · refine hβ ((Equiv.Perm.containsPattern_iff_exists_orderEmbedding β τ).mpr ?_)
    have hge : ∀ i : Fin τ.size, m ≤ (e i).val := fun i ↦ by
      have hi : ¬ (e i).val < m := by rw [hS_iff i, hc0]; omega
      exact not_lt.mp hi
    let eR : Fin τ.size ↪o Fin n := OrderEmbedding.ofStrictMono
      (fun i ↦ ⟨(e i).val - m, by have := hge i; have := (e i).isLt; omega⟩) fun i j hij ↦ by
        have h1 := hge i; have h2 := hge j
        exact Fin.lt_def.mpr (by dsimp; have : (e i).val < (e j).val := e.strictMono hij; omega)
    refine ⟨eR, fun i j ↦ ?_⟩
    have hval := hiso i j
    rw [Fin.lt_def, Equiv.Perm.val_skewSumPerm_ge α β (hge i),
      Equiv.Perm.val_skewSumPerm_ge α β (hge j)] at hval
    exact hval
  · rcases eq_or_lt_of_le hc_le with hcsz | hcsz
    · refine hα ((Equiv.Perm.containsPattern_iff_exists_orderEmbedding α τ).mpr ?_)
      have hlt : ∀ i : Fin τ.size, (e i).val < m := fun i ↦ by
        rw [hS_iff i, hcsz]; exact i.isLt
      let eL : Fin τ.size ↪o Fin m := OrderEmbedding.ofStrictMono
        (fun i ↦ ⟨(e i).val, hlt i⟩) fun _ _ hij ↦ e.strictMono hij
      refine ⟨eL, fun i j ↦ ?_⟩
      have hval := hiso i j
      rw [Fin.lt_def, Equiv.Perm.val_skewSumPerm_lt α β (hlt i),
        Equiv.Perm.val_skewSumPerm_lt α β (hlt j), Nat.add_lt_add_iff_right] at hval
      exact hval
    · refine hτ ⟨c, hc0, hcsz, fun i j hi hj ↦ ?_⟩
      have hi' : (e i).val < m := (hS_iff i).mpr hi
      have hj' : m ≤ (e j).val := not_lt.mp (fun h ↦ by have := (hS_iff j).mp h; omega)
      refine (hiso j i).mp (Fin.lt_def.mpr ?_)
      rw [Equiv.Perm.val_skewSumPerm_lt α β hi', Equiv.Perm.val_skewSumPerm_ge α β hj']
      have hβlt := (β ⟨(e j).val - m, by have := hj'; have := (e j).isLt; omega⟩).isLt
      omega

/-- Multi-block direct-sum avoidance preservation for sum-irreducible patterns `τ` (including
`τ = perm1` and `bs = []`). -/
theorem IsSumIrreducible.avoidsPattern_directSumList {τ : PatternPerm}
    (hτ : τ.IsSumIrreducible) {bs : List (Σ k, Equiv.Perm (Fin k))}
    (hbs : ∀ p ∈ bs, p.2.AvoidsPattern τ) :
    (Equiv.Perm.directSumList bs).AvoidsPattern τ := by
  induction bs with
  | nil => exact Equiv.Perm.avoidsPattern_zero _ τ
  | cons b bs ih =>
    rw [Equiv.Perm.directSumList_cons, avoidsPattern_permCongr_finCongr]
    exact hτ.avoidsPattern_directSumPerm (hbs b (by simp))
      (ih fun p hp ↦ hbs p (by simp [hp]))

/-- Multi-block skew-sum avoidance preservation for skew-irreducible patterns `τ` (including
`τ = perm1` and `bs = []`). -/
theorem IsSkewIrreducible.avoidsPattern_skewSumList {τ : PatternPerm}
    (hτ : τ.IsSkewIrreducible) {bs : List (Σ k, Equiv.Perm (Fin k))}
    (hbs : ∀ p ∈ bs, p.2.AvoidsPattern τ) :
    (Equiv.Perm.skewSumList bs).AvoidsPattern τ := by
  induction bs with
  | nil => exact Equiv.Perm.avoidsPattern_zero _ τ
  | cons b bs ih =>
    rw [Equiv.Perm.skewSumList_cons, avoidsPattern_permCongr_finCongr]
    exact hτ.avoidsPattern_skewSumPerm (hbs b (by simp))
      (ih fun p hp ↦ hbs p (by simp [hp]))

end IrreducibilityPreservation

end PatternPerm

/-! ### 4. Arratia supermultiplicativity and integer exponential bound bridge -/

namespace Equiv.Perm

/-- **Arratia supermultiplicativity** (`Finset` form): for every classical pattern `τ` and all
`m, n : ℕ`, `|S_m(τ)| · |S_n(τ)| ≤ |S_{m + n}(τ)|`. -/
theorem card_avoidsPattern_mul_le (τ : PatternPerm) (m n : ℕ) :
    (Finset.univ.filter fun ω : Perm (Fin m) ↦ ω.AvoidsPattern τ).card *
        (Finset.univ.filter fun ω : Perm (Fin n) ↦ ω.AvoidsPattern τ).card ≤
      (Finset.univ.filter fun ω : Perm (Fin (m + n)) ↦ ω.AvoidsPattern τ).card := by
  let S_m := Finset.univ.filter fun ω : Perm (Fin m) ↦ ω.AvoidsPattern τ
  let S_n := Finset.univ.filter fun ω : Perm (Fin n) ↦ ω.AvoidsPattern τ
  let S_mn := Finset.univ.filter fun ω : Perm (Fin (m + n)) ↦ ω.AvoidsPattern τ
  rw [← Finset.card_product S_m S_n]
  by_cases hsum : τ.IsSumIrreducible
  · refine Finset.card_le_card_of_injOn (fun p ↦ p.1.directSumPerm p.2) (fun p hp ↦ ?_) ?_
    · rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hsum.avoidsPattern_directSumPerm (Finset.mem_filter.mp hp1).2
          (Finset.mem_filter.mp hp2).2⟩
    · intro p₁ _ p₂ _ heq
      exact directSumPerm_injective m n heq
  · have hskew : τ.IsSkewIrreducible := fun hsk ↦
      PatternPerm.not_isSumReducible_and_isSkewReducible τ ⟨not_not.mp hsum, hsk⟩
    refine Finset.card_le_card_of_injOn (fun p ↦ p.1.skewSumPerm p.2) (fun p hp ↦ ?_) ?_
    · rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hskew.avoidsPattern_skewSumPerm (Finset.mem_filter.mp hp1).2
          (Finset.mem_filter.mp hp2).2⟩
    · intro p₁ _ p₂ _ heq
      exact skewSumPerm_injective m n heq

end Equiv.Perm

namespace PatternPerm

/-- **Arratia supermultiplicativity** (`Fintype` subtype form): for every classical pattern `τ`
and all `m, n : ℕ`, `|S_m(τ)| · |S_n(τ)| ≤ |S_{m + n}(τ)|`. -/
theorem card_avoidsPattern_mul_le (τ : PatternPerm) (m n : ℕ) :
    Fintype.card {ω : Equiv.Perm (Fin m) // ω.AvoidsPattern τ} *
        Fintype.card {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern τ} ≤
      Fintype.card {ω : Equiv.Perm (Fin (m + n)) // ω.AvoidsPattern τ} := by
  simpa only [Fintype.card_subtype] using Equiv.Perm.card_avoidsPattern_mul_le τ m n

/-- **Exponential bound bridge**: for every classical pattern `τ`, there exists a positive
natural number `B` (`0 < B`) such that `|S_n(τ)| ≤ B ^ n` for all `n : ℕ`. -/
theorem exists_card_avoidsPattern_le_pow (τ : PatternPerm) :
    ∃ B : ℕ, 0 < B ∧ ∀ n : ℕ,
      Fintype.card {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern τ} ≤ B ^ n := by
  refine ⟨Equiv.Perm.marcusTardosConst τ, Equiv.Perm.marcusTardosConst_pos τ, fun n ↦ ?_⟩
  rw [Fintype.card_subtype]
  exact Equiv.Perm.card_avoidsPattern_le τ n

end PatternPerm
