module

public import PaperLib.Algebra.ContinuedFractions.MetricBounds

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extremal Continuants and Ramharter's Rearrangement Theorem

Matrix subword-reversal calculus, constant-digit continuants, Ramharter's maximizing word
`GenContFract.ramharterMaxWord`, Ramharter's 1983 extremal continuants theorem, sub-multiset
monotonicity, and concrete positive and sharpness witnesses for `continuant`.

## Main declarations

- **Subword-reversal**: `revDelta`, `revDelta_def`, `splitDet`, `splitDet_def`,
  `continuant_subword_reverse_sub`, `splitDet_concat_cons_same`, `splitDet_reverse`.
- **Constant-digit**: `continuantMatrix_replicate`, `continuant_replicate_add_two`,
  `continuant_replicate_add_of_pos`, `continuant_replicate_pos`, `continuant_replicate_mono`,
  `continuant_replicate_strictMono_of_pos`.
- **Ramharter's theorem**: `ramharterMaxWord`, `ramharterMaxWord_def`, `ramharterMaxWord_perm`,
  `one_le_mem_ramharterMaxWord`, `continuant_le_continuant_ramharterMaxWord`,
  `eq_ramharterMaxWord_or_reverse_of_continuant_eq`.
- **Bounds & witnesses**: `continuant_le_continuant_append`,
  `continuant_le_ramharterMaxWord_of_count_le`, `continuant_ramharterMaxWord_le_two_pow`,
  `ramharterMaxWord_witness_three`, `ramharterMaxWord_witness_four`,
  `exists_ramharterMaxWord_perm_fail`, `exists_continuant_append_fail_of_zero`.

## References

* Gerhard Ramharter, Luca Q. Zamboni, *Continuants with equal values, a combinatorial approach*,
  arXiv:2105.09000 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace GenContFract

/-! ### Matrix Subword-Reversal Identities -/

section SubwordRing
variable {R : Type*} [Ring R]
/-- The reversal asymmetry `(0, 1) - (1, 0)` of the `2 × 2` continuant matrix of `m`. -/
def revDelta (m : List R) : R := continuantMatrix m 0 1 - continuantMatrix m 1 0

/-- Defining formula for `GenContFract.revDelta`. -/
theorem revDelta_def (m : List R) : revDelta m = continuantMatrix m 0 1 - continuantMatrix m 1 0 :=
  by rfl

/-- The reversal asymmetry of the empty list is `0`. -/
@[simp, grind =] theorem revDelta_nil : revDelta ([] : List R) = 0 := by simp [revDelta_def]

/-- The reversal asymmetry of a singleton list is `0`. -/
@[simp, grind =] theorem revDelta_singleton (a : R) : revDelta [a] = 0 := by simp [revDelta_def]

/-- Reversal asymmetry of a two-element list `[a, b]` is `a - b`. -/
@[grind =] theorem revDelta_pair (a b : R) : revDelta [a, b] = a - b := by
  rw [revDelta_def]; simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Context splitting determinant `K(x) M(y)_{1, 0} - M(x)_{0, 1} K(y)`. -/
def splitDet (x y : List R) : R :=
  continuant x * continuantMatrix y 1 0 - continuantMatrix x 0 1 * continuant y

/-- Defining formula for `GenContFract.splitDet`. -/
theorem splitDet_def (x y : List R) : splitDet x y =
    continuant x * continuantMatrix y 1 0 - continuantMatrix x 0 1 * continuant y := by rfl

/-- Splitting determinant with an empty left context simplifies to `M(y)_{1, 0}`. -/
@[simp, grind =] theorem splitDet_nil_left (y : List R) : splitDet [] y = continuantMatrix y 1 0 :=
  by simp [splitDet_def]

/-- Splitting determinant with an empty right context simplifies to `-M(x)_{0, 1}`. -/
@[simp, grind =] theorem splitDet_nil_right (x : List R) :
    splitDet x [] = -continuantMatrix x 0 1 := by simp [splitDet_def]
end SubwordRing

section SubwordCommRing
variable {R : Type*} [CommRing R]
/-- Over a commutative ring `R`, reversing `m` negates `revDelta m`. -/
@[simp, grind =] theorem revDelta_reverse (m : List R) : revDelta m.reverse = -revDelta m := by
  rw [revDelta_def, revDelta_def, ← transpose_continuantMatrix m]; simp [Matrix.transpose_apply]

/-- **Subword-reversal difference formula**:
`K(x ++ m ++ y) - K(x ++ m.reverse ++ y) = revDelta m * splitDet x y`. -/
theorem continuant_subword_reverse_sub (x m y : List R) :
    continuant (x ++ m ++ y) - continuant (x ++ m.reverse ++ y) = revDelta m * splitDet x y := by
  rw [← continuantMatrix_zero_zero, ← continuantMatrix_zero_zero (x ++ m.reverse ++ y),
    continuantMatrix_append, continuantMatrix_append, continuantMatrix_append,
    continuantMatrix_append]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, continuantMatrix_zero_zero,
    ← transpose_continuantMatrix m, Matrix.transpose_apply, revDelta_def, splitDet_def]; ring

/-- Boundary recurrence for `splitDet`. -/
theorem splitDet_concat_cons (x y : List R) (c d : R) :
    splitDet (x ++ [c]) (d :: y) = (c - d) * continuant x * continuant y - splitDet x y := by
  rw [splitDet_def, splitDet_def, continuantMatrix_zero_one, continuantMatrix_one_zero,
    continuant_append, ← List.singleton_append (x := d), continuant_append]; simp; ring

/-- Equal-digit boundary absorption negates `splitDet`. -/
theorem splitDet_concat_cons_same (x y : List R) (a : R) :
    splitDet (x ++ [a]) (a :: y) = -splitDet x y := by
  rw [splitDet_concat_cons, sub_self, zero_mul, zero_mul, zero_sub]

/-- Context-reversal anti-symmetry: `splitDet y.reverse x.reverse = -splitDet x y`. -/
theorem splitDet_reverse (x y : List R) : splitDet y.reverse x.reverse = -splitDet x y := by
  rw [splitDet_def, splitDet_def, continuant_reverse, continuant_reverse,
    ← transpose_continuantMatrix y, ← transpose_continuantMatrix x]; simp [Matrix.transpose_apply]
  ring

/-- Symmetric outer contexts have zero splitting determinant: `splitDet x x.reverse = 0`. -/
@[simp, grind =] theorem splitDet_self_reverse (x : List R) : splitDet x x.reverse = 0 := by
  rw [splitDet_def, ← transpose_continuantMatrix x, Matrix.transpose_apply, continuant_reverse]
  ring
end SubwordCommRing

/-! ### Constant-Digit Continuants -/

section ReplicateSemiring
variable {R : Type*} [Semiring R]
/-- Transfer matrix of a constant list equals a matrix power: `M(replicate k a) = S(a) ^ k`. -/
@[simp, grind =] theorem continuantMatrix_replicate (k : ℕ) (a : R) :
    continuantMatrix (List.replicate k a) = simpStepMatrix a ^ k := by
  rw [continuantMatrix_def, List.map_replicate, List.prod_replicate]

/-- `(0, 1)` entry of `continuantMatrix (List.replicate (k + 1) a)` is `K(a^k)`. -/
theorem continuantMatrix_replicate_zero_one (k : ℕ) (a : R) :
    continuantMatrix (List.replicate (k + 1) a) 0 1 = continuant (List.replicate k a) := by
  rw [List.replicate_succ', continuantMatrix_zero_one]

/-- `(1, 0)` entry of `continuantMatrix (List.replicate (k + 1) a)` is `K(a^k)`. -/
theorem continuantMatrix_replicate_one_zero (k : ℕ) (a : R) :
    continuantMatrix (List.replicate (k + 1) a) 1 0 = continuant (List.replicate k a) := by
  rw [List.replicate_succ, continuantMatrix_one_zero]

/-- `(1, 1)` entry of `continuantMatrix (List.replicate (k + 2) a)` is `K(a^k)`. -/
theorem continuantMatrix_replicate_one_one (k : ℕ) (a : R) :
    continuantMatrix (List.replicate (k + 2) a) 1 1 = continuant (List.replicate k a) := by
  rw [List.replicate_succ, List.replicate_succ', ← List.cons_append, continuantMatrix_one_one]

/-- Addition formula `K(a^{u+v+2}) = K(a^{u+1}) * K(a^{v+1}) + K(a^u) * K(a^v)`. -/
theorem continuant_replicate_add_two (u v : ℕ) (a : R) :
    continuant (List.replicate (u + v + 2) a) =
      continuant (List.replicate (u + 1) a) * continuant (List.replicate (v + 1) a) +
        continuant (List.replicate u a) * continuant (List.replicate v a) := by
  rw [show u + v + 2 = (u + 1) + (v + 1) by omega, List.replicate_add, continuant_append,
    continuantMatrix_replicate_zero_one, continuantMatrix_replicate_one_zero]

/-- Addition formula `K(a^{u+v}) = K(a^u) * K(a^v) + K(a^{u-1}) * K(a^{v-1})` (`1 ≤ u, v`). -/
theorem continuant_replicate_add_of_pos {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (a : R) :
    continuant (List.replicate (u + v) a) =
      continuant (List.replicate u a) * continuant (List.replicate v a) +
        continuant (List.replicate (u - 1) a) * continuant (List.replicate (v - 1) a) := by
  obtain ⟨u', rfl⟩ := Nat.exists_eq_add_of_le' hu; obtain ⟨v', rfl⟩ := Nat.exists_eq_add_of_le' hv
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using continuant_replicate_add_two u' v' a
end ReplicateSemiring

section ReplicateOrdered
variable {R : Type*} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
/-- Constant-digit continuants with `1 ≤ a` are bounded below by `1`. -/
theorem one_le_continuant_replicate {a : R} (ha : 1 ≤ a) (k : ℕ) :
    1 ≤ continuant (List.replicate k a) :=
  one_le_continuant fun _ hx ↦ (List.mem_replicate.mp hx).2 ▸ ha

/-- Constant-digit continuants with `1 ≤ a` are strictly positive. -/
theorem continuant_replicate_pos {a : R} (ha : 1 ≤ a) (k : ℕ) :
    0 < continuant (List.replicate k a) := zero_lt_one.trans_le (one_le_continuant_replicate ha k)

/-- Constant-digit continuants with `1 ≤ a` are monotone in the block length `k`. -/
theorem continuant_replicate_mono {a : R} (ha : 1 ≤ a) :
    Monotone (fun k ↦ continuant (List.replicate k a)) := fun m n hmn ↦ by
  induction n with | zero => rw [Nat.le_zero.mp hmn] | succ k ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact le_rfl
    · refine (ih (Nat.lt_succ_iff.mp hlt)).trans ?_; dsimp only; rw [List.replicate_succ]
      exact continuant_le_cons ha fun _ hx ↦ zero_le_one.trans ((List.mem_replicate.mp hx).2 ▸ ha)

/-- Constant-digit continuants with `1 ≤ a` are strictly monotone on `1 ≤ m`. -/
theorem continuant_replicate_strictMono_of_pos {a : R} (ha : 1 ≤ a) {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m < n) : continuant (List.replicate m a) < continuant (List.replicate n a) := by
  refine lt_of_lt_of_le ?_ (continuant_replicate_mono ha hmn); dsimp only; rw [List.replicate_succ]
  exact continuant_lt_cons ha (by simp [show m ≠ 0 by omega])
    fun _ hx ↦ (List.mem_replicate.mp hx).2 ▸ ha

/-- Constant-digit continuants with `1 < a` are strictly monotone on all `ℕ`. -/
theorem continuant_replicate_strictMono {a : R} (ha : 1 < a) :
    StrictMono (fun k ↦ continuant (List.replicate k a)) := fun m n hmn ↦ by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact (by simpa using ha : continuant (List.replicate 0 a) <
      continuant (List.replicate 1 a)).trans_le (continuant_replicate_mono ha.le hmn)
  · exact continuant_replicate_strictMono_of_pos ha.le hm hmn

/-- Pointwise monotonicity in the digit `a` for constant-digit continuants. -/
theorem continuant_replicate_mono_digit {a b : R} (ha : 0 ≤ a) (hab : a ≤ b) (k : ℕ) :
    continuant (List.replicate k a) ≤ continuant (List.replicate k b) := by
  refine continuant_mono_pointwise (fun _ hx ↦ (List.mem_replicate.mp hx).2 ▸ ha) ?_
  induction k with | zero => simp | succ _ ih =>
    rw [List.replicate_succ, List.replicate_succ]; exact List.Forall₂.cons hab ih
end ReplicateOrdered

/-! ### Ramharter's Maximizing Word -/

section RamharterWord
/-- **Ramharter's maximizing word** `W_s(a, p)` for digits `a` with multiplicities `p`. -/
def ramharterMaxWord : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → List ℕ
  | 0, _, _ => []
  | 1, a, p => List.replicate (p 0) (a 0)
  | k + 2, a, p => a (k + 1) :: (ramharterMaxWord (k + 1) a p).reverse ++
      List.replicate (p (k + 1) - 1) (a (k + 1))

/-- Recursive defining equation for `GenContFract.ramharterMaxWord`. -/
theorem ramharterMaxWord_def (s : ℕ) (a p : ℕ → ℕ) : ramharterMaxWord s a p =
    match s with
    | 0 => []
    | 1 => List.replicate (p 0) (a 0)
    | k + 2 => a (k + 1) :: (ramharterMaxWord (k + 1) a p).reverse ++
        List.replicate (p (k + 1) - 1) (a (k + 1)) := by
  cases s with | zero => rfl | succ k => cases k <;> rfl

/-- `ramharterMaxWord 0 a p` is empty. -/
@[simp, grind =] theorem ramharterMaxWord_zero (a p : ℕ → ℕ) :
    ramharterMaxWord 0 a p = [] := by rfl

/-- `ramharterMaxWord 1 a p` is `List.replicate (p 0) (a 0)`. -/
@[simp, grind =] theorem ramharterMaxWord_one (a p : ℕ → ℕ) :
    ramharterMaxWord 1 a p = List.replicate (p 0) (a 0) := by rfl

/-- Two-step recursion for `ramharterMaxWord (k + 2) a p`. -/
@[simp, grind =] theorem ramharterMaxWord_add_two (k : ℕ) (a p : ℕ → ℕ) :
    ramharterMaxWord (k + 2) a p = a (k + 1) :: (ramharterMaxWord (k + 1) a p).reverse ++
      List.replicate (p (k + 1) - 1) (a (k + 1)) := by rfl

/-- Every entry of `ramharterMaxWord s a p` is `a i` for some `i < s`. -/
theorem exists_index_of_mem_ramharterMaxWord {s : ℕ} {a p : ℕ → ℕ} {x : ℕ}
    (hx : x ∈ ramharterMaxWord s a p) : ∃ i < s, a i = x := by
  induction s with | zero => simp at hx | succ k ih => cases k with
    | zero => rw [ramharterMaxWord_one, List.mem_replicate] at hx; exact ⟨0, by omega, hx.2.symm⟩
    | succ m =>
      rw [ramharterMaxWord_add_two, List.cons_append, List.mem_cons, List.mem_append,
        List.mem_reverse, List.mem_replicate] at hx
      rcases hx with rfl | hx | ⟨_, rfl⟩ <;> [exact ⟨m + 1, by omega, rfl⟩;
        (obtain ⟨i, hi, rfl⟩ := ih hx; exact ⟨i, by omega, rfl⟩); exact ⟨m + 1, by omega, rfl⟩]

private lemma coe_finRange_eq_range (s : ℕ) :
    (do let a ← List.finRange s; pure (a : ℕ)) = List.range s := by
  change (List.finRange s).flatMap (fun i : Fin s ↦ [(i : ℕ)]) = List.range s
  rw [← List.map_eq_flatMap]; apply List.ext_getElem <;> simp

/-- When `∀ i, 0 < i → i < s → 1 ≤ p i`, `ramharterMaxWord s a p` is a permutation of
`(List.finRange s).flatMap fun i ↦ List.replicate (p i) (a i)`. -/
theorem ramharterMaxWord_perm {s : ℕ} {a p : ℕ → ℕ} (hp : ∀ i, 0 < i → i < s → 1 ≤ p i) :
    (ramharterMaxWord s a p).Perm ((List.finRange s).flatMap fun i ↦ List.replicate (p i) (a i)) :=
  by
  rw [coe_finRange_eq_range]; induction s with | zero => simp | succ k ih => cases k with
    | zero => simp [List.range_one]
    | succ m =>
      rw [ramharterMaxWord_add_two, List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hrep : a (m + 1) :: List.replicate (p (m + 1) - 1) (a (m + 1)) =
          List.replicate (p (m + 1)) (a (m + 1)) := by
        rw [← List.replicate_succ, Nat.sub_add_cancel (hp (m + 1) (by omega) (by omega))]
      refine (List.Perm.trans ?_ (List.Perm.append_right _
        ((List.reverse_perm _).trans (ih fun i hi1 hi2 ↦ hp i hi1 (by omega)))))
      simpa [hrep, List.cons_append] using (List.perm_middle (a := a (m + 1))
        (l₁ := (ramharterMaxWord (m + 1) a p).reverse)
        (l₂ := List.replicate (p (m + 1) - 1) (a (m + 1)))).symm

/-- If `∀ i < s, 1 ≤ a i` and `∀ i < s, 1 ≤ p i`, all entries of `ramharterMaxWord s a p` are
at least `1`. -/
theorem one_le_mem_ramharterMaxWord {s : ℕ} {a p : ℕ → ℕ}
    (ha : ∀ i < s, 1 ≤ a i) (hp : ∀ i < s, 1 ≤ p i) :
    ∀ x ∈ ramharterMaxWord s a p, 1 ≤ x := fun x hx ↦ by
  have hperm := ramharterMaxWord_perm (s := s) (a := a) (p := p) fun i _ hi ↦ hp i hi
  rw [hperm.mem_iff, coe_finRange_eq_range, List.mem_flatMap] at hx
  rcases hx with ⟨i, hi1, hi2⟩; exact (List.mem_replicate.mp hi2).2 ▸ ha i (List.mem_range.mp hi1)
end RamharterWord

/-! ### Ramharter's 1983 Extremal Continuants Theorem -/

section RamharterExtremal
private def toZ (l : List ℕ) : List ℤ := l.map (Nat.castRingHom ℤ)

private lemma toZ_nil : toZ [] = [] := rfl

private lemma toZ_cons (x : ℕ) (xs : List ℕ) : toZ (x :: xs) = (x : ℤ) :: toZ xs := rfl

private lemma toZ_singleton (x : ℕ) : toZ [x] = [(x : ℤ)] := rfl

private lemma toZ_append (u v : List ℕ) : toZ (u ++ v) = toZ u ++ toZ v := List.map_append

private lemma toZ_reverse (u : List ℕ) : toZ u.reverse = (toZ u).reverse := List.map_reverse

private lemma toZ_replicate (n a : ℕ) : toZ (List.replicate n a) = List.replicate n (a : ℤ) := by
  simp [toZ]

private lemma continuant_toZ (l : List ℕ) : continuant (toZ l) = ((continuant l : ℕ) : ℤ) :=
  (map_continuant (Nat.castRingHom ℤ) l).symm

private lemma mem_toZ {l : List ℕ} {P : ℤ → Prop} (h : ∀ x ∈ l, P (x : ℤ)) : ∀ y ∈ toZ l, P y :=
  fun _ hy ↦ by rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact h x hx

private lemma continuant_ctx_reverse (P M S : List ℕ) :
    continuant (P ++ M ++ S) = continuant (S.reverse ++ M.reverse ++ P.reverse) := by
  rw [← continuant_reverse (P ++ M ++ S)]; simp [List.reverse_append, List.append_assoc]

private lemma continuantMatrix_one_one_le_one_zero {l : List ℤ} (hl : ∀ x ∈ l, (1 : ℤ) ≤ x)
    (hne : l ≠ []) : continuantMatrix l 1 1 ≤ continuantMatrix l 1 0 := by
  cases l with | nil => exact absurd rfl hne | cons a _ =>
    rw [continuantMatrix_one_zero, continuantMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [simpStepMatrix_one_zero, simpStepMatrix_one_one, one_mul, zero_mul, add_zero]
    exact continuantMatrix_zero_one_le fun x hx ↦ hl x (List.mem_cons_of_mem a hx)

private lemma continuantMatrix_zero_one_lt_of_ne {l : List ℤ} (hl : ∀ x ∈ l, (1 : ℤ) ≤ x)
    (hne : l ≠ [1]) : continuantMatrix l 0 1 < continuant l := by
  rcases l.eq_nil_or_concat with rfl | ⟨u, z, rfl⟩
  · simp
  · rw [List.concat_eq_append] at hl ⊢; rw [continuantMatrix_zero_one]; by_cases hu : u = []
    · subst hu; have := hl z (by simp); have hz1 : z ≠ 1 := fun h ↦ hne (by simp [h])
      simp only [List.nil_append, continuant_nil, continuant_singleton]; omega
    · exact continuant_lt_concat (hl z (by simp)) hu fun x hx ↦ hl x (by simp [hx])

private lemma continuantMatrix_zero_one_pos {l : List ℤ} (hl : ∀ x ∈ l, (1 : ℤ) ≤ x)
    (hne : l ≠ []) : 0 < continuantMatrix l 0 1 := by
  rw [continuantMatrix_zero_one_eq_dropLast hne]
  exact continuant_pos fun x hx ↦ hl x (List.dropLast_subset l hx)

private lemma continuant_ge_mul_zero_one {l : List ℤ} {m : ℤ} (hl : ∀ x ∈ l, m ≤ x)
    (hl1 : ∀ x ∈ l, (1 : ℤ) ≤ x) : m * continuantMatrix l 0 1 ≤ continuant l := by
  rcases l.eq_nil_or_concat with rfl | ⟨u, z, rfl⟩
  · simp
  · rw [List.concat_eq_append] at hl hl1 ⊢; rw [continuantMatrix_zero_one]; by_cases hu : u = []
    · subst hu; simpa using hl z (by simp)
    · rw [continuant_concat hu]
      have h0 : ∀ x ∈ u, (0 : ℤ) ≤ x := fun x hx ↦ zero_le_one.trans (hl1 x (by simp [hx]))
      have := continuant_nonneg fun x hx ↦ h0 x (List.dropLast_subset u hx)
      nlinarith [hl z (by simp), continuant_nonneg h0]

private lemma continuantMatrix_one_zero_eq_reverse {l : List ℤ} :
    continuantMatrix l 1 0 = continuantMatrix l.reverse 0 1 := by
  rw [← transpose_continuantMatrix l, Matrix.transpose_apply]

private lemma splitDet_pos_of_gt_lt {x y : List ℤ} {b c : ℤ} (hx : ∀ a ∈ x, (1 : ℤ) ≤ a)
    (hy : ∀ a ∈ y, (1 : ℤ) ≤ a) (hbc : b < c) (hgap : b + 1 < c ∨ y ≠ [1]) :
    0 < splitDet (x ++ [c]) (b :: y) := by
  have hKx := continuant_pos hx; have hKy := continuant_pos hy
  have hprod : 1 ≤ continuant x * continuant y :=
    mul_le_mul (one_le_continuant hx) (one_le_continuant hy) zero_le_one hKx.le
  have hx01 := continuantMatrix_nonneg (fun a ha ↦ zero_le_one.trans (hx a ha)) 0 1
  have hy10 := continuantMatrix_one_zero_le hy
  rw [splitDet_concat_cons, mul_assoc, splitDet_def]; rcases hgap with hgap | hyn
  · nlinarith
  · have hlt : continuantMatrix y 1 0 < continuant y := by
      rw [continuantMatrix_one_zero_eq_reverse, ← continuant_reverse y]
      exact continuantMatrix_zero_one_lt_of_ne (fun a ha ↦ hy a (List.mem_reverse.mp ha))
        fun h ↦ hyn (by simpa using congrArg List.reverse h)
    nlinarith

private lemma splitDet_ctx_cons_pos {a : ℤ} {P S : List ℤ} (ha : 1 ≤ a)
    (hP : ∀ x ∈ P, a < x) (hS : ∀ y ∈ S, (2 : ℤ) ≤ y) : 0 < splitDet P (a :: S) := by
  have hS1 : ∀ y ∈ S, (1 : ℤ) ≤ y := fun y hy ↦ by linarith [hS y hy]
  rcases P.eq_nil_or_concat with rfl | ⟨P', p, rfl⟩
  · rw [splitDet_nil_left, continuantMatrix_one_zero]; exact continuant_pos hS1
  · rw [List.concat_eq_append]; exact splitDet_pos_of_gt_lt
      (fun x hx ↦ by linarith [hP x (by simp [hx])]) hS1 (hP p (by simp))
      (Or.inr fun h ↦ by have := hS 1 (h ▸ List.mem_cons_self); omega)

private lemma splitDet_ctx_concat_neg {a : ℤ} {P S : List ℤ} (ha : 1 ≤ a)
    (hP : ∀ x ∈ P, (2 : ℤ) ≤ x) (hS : ∀ y ∈ S, a < y) : splitDet (P ++ [a]) S < 0 := by
  rw [show splitDet (P ++ [a]) S = -splitDet S.reverse (a :: P.reverse) by
    simpa [List.reverse_append] using splitDet_reverse S.reverse (a :: P.reverse)]
  linarith [splitDet_ctx_cons_pos ha (fun x hx ↦ hS x (List.mem_reverse.mp hx))
    (fun y hy ↦ hP y (List.mem_reverse.mp hy))]

private lemma revDelta_neg_of_lt {b z : ℤ} {W : List ℤ} (hbz : b < z)
    (hW : ∀ x ∈ W, (1 : ℤ) ≤ x) : revDelta (b :: W ++ [z]) < 0 := by
  have := continuant_pos hW; rw [revDelta_def, List.cons_append, continuantMatrix_cons,
    continuantMatrix_append, continuantMatrix_singleton, ← Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, simpStepMatrix_zero_zero,
    simpStepMatrix_zero_one, simpStepMatrix_one_zero, simpStepMatrix_one_one,
    continuantMatrix_zero_zero, mul_one, mul_zero, add_zero, one_mul, zero_mul]
  by_cases hWe : W = []
  · subst hWe; simp [hbz]
  · have := continuantMatrix_one_zero_le hW
    have := continuantMatrix_zero_one_pos hW hWe; nlinarith

private lemma strip_prefix_eq (c : ℕ) :
    ∀ L : List ℕ, ∃ r B, L = List.replicate r c ++ B ∧ (B = [] ∨ B.head? ≠ some c)
  | [] => ⟨0, [], rfl, Or.inl rfl⟩
  | x :: xs => by
    by_cases hx : x = c
    · obtain ⟨r, B, hL, hB⟩ := strip_prefix_eq c xs
      exact ⟨r + 1, B, by rw [hx, List.replicate_succ, List.cons_append, hL], hB⟩
    · exact ⟨0, x :: xs, rfl, Or.inr (by simp [hx])⟩

private lemma strip_ends_eq (c : ℕ) (M : List ℕ) : ∃ u v M₀,
    M = List.replicate u c ++ M₀ ++ List.replicate v c ∧
      (M₀ = [] ∨ (M₀.head? ≠ some c ∧ M₀.getLast? ≠ some c)) := by
  obtain ⟨u, R, hM, hR⟩ := strip_prefix_eq c M; rcases hR with rfl | hRhead
  · exact ⟨u, 0, [], by simp [hM], Or.inl rfl⟩
  · obtain ⟨v, M₀', hRrev, hM₀'⟩ := strip_prefix_eq c R.reverse
    have hR' : R = M₀'.reverse ++ List.replicate v c := by
      simpa [List.reverse_append] using congrArg List.reverse hRrev
    refine ⟨u, v, M₀'.reverse, by rw [hM, hR', List.append_assoc], ?_⟩
    rcases hM₀' with rfl | _
    · exact Or.inl rfl
    · exact Or.inr ⟨fun h ↦ hRhead (by rw [hR', List.head?_append, h]; rfl),
        by rwa [List.getLast?_reverse]⟩

private lemma split_first_run (c : ℕ) : ∀ L : List ℕ, c ∈ L →
    ∃ A r B, L = A ++ List.replicate (r + 1) c ++ B ∧ c ∉ A ∧ (B = [] ∨ B.head? ≠ some c)
  | [], h => absurd h List.not_mem_nil
  | x :: xs, h => by
    by_cases hx : x = c
    · obtain ⟨r, B, hxs, hB⟩ := strip_prefix_eq c xs
      exact ⟨[], r, B, by rw [List.nil_append, hx, List.replicate_succ, List.cons_append, hxs],
        List.not_mem_nil, hB⟩
    · obtain ⟨A, r, B, hL, hA, hB⟩ := split_first_run c xs
        ((List.mem_cons.mp h).resolve_left (Ne.symm hx))
      exact ⟨x :: A, r, B, by rw [hL]; simp [List.append_assoc], by simp [Ne.symm hx, hA], hB⟩

private lemma continuant_lt_reverse_sub {x m y : List ℕ}
    (h : revDelta (toZ m) * splitDet (toZ x) (toZ y) < 0) :
    continuant (x ++ m ++ y) < continuant (x ++ m.reverse ++ y) := by
  have hsub := continuant_subword_reverse_sub (toZ x) (toZ m) (toZ y)
  rw [← toZ_reverse, ← toZ_append, ← toZ_append, ← toZ_append, ← toZ_append, continuant_toZ,
    continuant_toZ] at hsub; omega

private lemma stepA_improve_left {c : ℕ} (hc : 2 ≤ c) {P S M M₀ : List ℕ} {u v : ℕ}
    (hP : ∀ x ∈ P, c < x) (hS : ∀ x ∈ S, c < x)
    (hM : M = List.replicate u c ++ M₀ ++ List.replicate v c)
    (hM₀_ends : M₀.head? ≠ some c ∧ M₀.getLast? ≠ some c)
    (hM₀_mem : ∀ x ∈ M₀, 1 ≤ x ∧ x ≤ c) (hcM₀ : c ∈ M₀) (huv : u = 0 ∨ 1 ≤ v) :
    ∃ M₁, M₁.Perm M ∧ continuant (P ++ M ++ S) < continuant (P ++ M₁ ++ S) := by
  obtain ⟨A₀, r₀, B₀, hsplit, hA₀not, hB₀head⟩ := split_first_run c M₀ hcM₀
  obtain ⟨a₀, A₀', rfl⟩ := List.exists_cons_of_ne_nil (l := A₀) fun h ↦ by
    subst h; rw [hsplit] at hM₀_ends; simp [List.replicate_succ] at hM₀_ends
  obtain ⟨b₀, B₀', rfl⟩ := List.exists_cons_of_ne_nil (l := B₀) fun h ↦ by
    subst h; rw [hsplit, List.append_nil, List.replicate_succ', ← List.append_assoc,
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil c [])] at hM₀_ends; simp at hM₀_ends
  have ha₀ : a₀ < c := lt_of_le_of_ne (hM₀_mem a₀ (by rw [hsplit]; simp)).2
    fun h ↦ hA₀not (by simp [h])
  have hb₀ : b₀ < c := lt_of_le_of_ne (hM₀_mem b₀ (by rw [hsplit]; simp)).2
    (by rcases hB₀head with h | h <;> [simp at h; simpa using h])
  have hB1 : ∀ z ∈ B₀' ++ List.replicate v c ++ S, 1 ≤ z := fun z hz ↦ by
    simp only [List.mem_append, List.mem_replicate] at hz
    rcases hz with (hz | ⟨_, rfl⟩) | hz
    · exact (hM₀_mem z (by rw [hsplit]; simp [hz])).1
    · omega
    · linarith [hS z hz]
  let m := (a₀ :: A₀') ++ List.replicate (r₀ + 1) c
  let M₁ := List.replicate u c ++ m.reverse ++ (b₀ :: B₀') ++ List.replicate v c
  refine ⟨M₁, ?_, ?_⟩
  · rw [hM, hsplit, show (a₀ :: A₀') ++ List.replicate (r₀ + 1) c ++ (b₀ :: B₀') = m ++ (b₀ :: B₀')
      from rfl]; simp only [M₁, List.append_assoc]
    exact List.Perm.append_left _ (List.Perm.append_right _ (List.reverse_perm _))
  · have hrev_neg : revDelta (toZ m) < 0 := by
      rw [show m = a₀ :: (A₀' ++ List.replicate r₀ c) ++ [c] by
        simp [m, List.replicate_succ', List.cons_append, List.append_assoc],
        toZ_append, toZ_cons, toZ_singleton]
      refine revDelta_neg_of_lt (Int.ofNat_lt.mpr ha₀) (mem_toZ fun z hz ↦ ?_)
      rcases List.mem_append.mp hz with hz1 | hz2
      · exact_mod_cast (hM₀_mem z (by rw [hsplit]; simp [hz1])).1
      · rw [(List.mem_replicate.mp hz2).2]; omega
    let x := P ++ List.replicate u c; let y := (b₀ :: B₀') ++ List.replicate v c ++ S
    have hgt {u' : List ℕ} {p : ℕ} (hpu : ∀ z ∈ u', 1 ≤ z) (hp : b₀ < p)
        (hgap : b₀ + 1 < p ∨ toZ (B₀' ++ List.replicate v c ++ S) ≠ [1]) :
        0 < splitDet (toZ (u' ++ [p])) (toZ y) := by
      rw [show y = b₀ :: (B₀' ++ List.replicate v c ++ S) by simp [y], toZ_append, toZ_singleton,
        toZ_cons]
      exact splitDet_pos_of_gt_lt (mem_toZ fun z hz ↦ by exact_mod_cast hpu z hz)
        (mem_toZ fun z hz ↦ by exact_mod_cast hB1 z hz) (Int.ofNat_lt.mpr hp)
        (hgap.imp (fun h ↦ by omega) id)
    have hctx_pos : 0 < splitDet (toZ x) (toZ y) := by
      by_cases hu0 : u = 0
      · subst hu0; simp only [x, List.replicate_zero, List.append_nil]
        rcases P.eq_nil_or_concat with rfl | ⟨P', p, rfl⟩
        · rw [toZ_nil, splitDet_nil_left, show y = b₀ :: (B₀' ++ List.replicate v c ++ S) by
            simp [y], toZ_cons, continuantMatrix_one_zero]
          exact continuant_pos (mem_toZ fun z hz ↦ by exact_mod_cast hB1 z hz)
        · rw [List.concat_eq_append]
          exact hgt (fun z hz ↦ by linarith [hP z (by simp [hz])])
            (by have := hP p (by simp); omega) (Or.inl (by have := hP p (by simp); omega))
      · obtain ⟨u', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hu0)
        obtain ⟨v', rfl⟩ := Nat.exists_eq_add_of_le' (huv.resolve_left hu0)
        rw [show x = (P ++ List.replicate u' c) ++ [c] by
          simp [x, List.replicate_succ', List.append_assoc]]
        refine hgt (fun z hz ↦ (List.mem_append.mp hz).elim (fun h ↦ by linarith [hP z h])
          fun hz' ↦ (List.mem_replicate.mp hz').2 ▸ by omega) hb₀ (Or.inr fun h1 ↦ ?_)
        have hcm : (c : ℤ) ∈ toZ (B₀' ++ List.replicate (v' + 1) c ++ S) :=
          List.mem_map.mpr ⟨c, by simp [List.mem_replicate], rfl⟩
        rw [h1] at hcm; simp only [List.mem_singleton] at hcm; omega
    rw [show P ++ M ++ S = x ++ m ++ y by rw [hM, hsplit]; simp only [x, m, y, List.append_assoc],
      show P ++ M₁ ++ S = x ++ m.reverse ++ y by simp only [M₁, x, y, List.append_assoc]]
    exact continuant_lt_reverse_sub (mul_neg_of_neg_of_pos hrev_neg hctx_pos)

private lemma stepA_improve {c : ℕ} (hc : 2 ≤ c) {P S M : List ℕ}
    (hP : ∀ x ∈ P, c < x) (hS : ∀ x ∈ S, c < x) (hM1 : ∀ x ∈ M, 1 ≤ x) (hMc : ∀ x ∈ M, x ≤ c)
    (hnot : ¬ ∃ u v M', M = List.replicate u c ++ M' ++ List.replicate v c ∧ c ∉ M') :
    ∃ M₁, M₁.Perm M ∧ continuant (P ++ M ++ S) < continuant (P ++ M₁ ++ S) := by
  obtain ⟨u, v, M₀, hM, hM₀⟩ := strip_ends_eq c M
  have hcM₀ : c ∈ M₀ := by by_contra hnc; exact hnot ⟨u, v, M₀, hM, hnc⟩
  have hM₀_ends : M₀.head? ≠ some c ∧ M₀.getLast? ≠ some c :=
    hM₀.elim (fun h ↦ absurd (h ▸ hcM₀) List.not_mem_nil) id
  have hM₀_mem : ∀ x ∈ M₀, 1 ≤ x ∧ x ≤ c := fun x hx ↦
    ⟨hM1 x (by rw [hM]; simp [hx]), hMc x (by rw [hM]; simp [hx])⟩
  by_cases huv : u = 0 ∨ 1 ≤ v
  · exact stepA_improve_left hc hP hS hM hM₀_ends hM₀_mem hcM₀ huv
  · push Not at huv; have hv0 : v = 0 := by omega
    have hMrev : M.reverse = List.replicate v c ++ M₀.reverse ++ List.replicate u c := by
      simpa [List.reverse_append, List.append_assoc] using congrArg List.reverse hM
    have hM₀_rev : M₀.reverse.head? ≠ some c ∧ M₀.reverse.getLast? ≠ some c := by
      rw [List.head?_reverse, List.getLast?_reverse]; exact ⟨hM₀_ends.2, hM₀_ends.1⟩
    obtain ⟨M₁', hperm, hlt⟩ := stepA_improve_left hc (fun x hx ↦ hS x (List.mem_reverse.mp hx))
      (fun x hx ↦ hP x (List.mem_reverse.mp hx)) hMrev hM₀_rev
      (fun x hx ↦ hM₀_mem x (List.mem_reverse.mp hx)) (List.mem_reverse.mpr hcM₀) (Or.inl hv0)
    refine ⟨M₁'.reverse, (List.reverse_perm _).trans (hperm.trans (List.reverse_perm _)), ?_⟩
    rw [continuant_ctx_reverse P M S, continuant_ctx_reverse P M₁'.reverse S, List.reverse_reverse]
    exact hlt

private def repSeq (a : ℤ) : ℕ → ℤ | 0 => 0 | k + 1 => continuant (List.replicate k a)

private lemma repSeq_add_two (a : ℤ) (k : ℕ) :
    repSeq a (k + 2) = a * repSeq a (k + 1) + repSeq a k := by
  cases k <;> simp [repSeq, List.replicate_succ]

private lemma repSeq_pos {a : ℤ} (ha : 1 ≤ a) : ∀ {k}, 1 ≤ k → 1 ≤ repSeq a k
  | 0, hk => by omega | k + 1, _ => continuant_replicate_pos ha k

private lemma repSeq_strictMono {a : ℤ} (ha : 2 ≤ a) : StrictMono (repSeq a) := fun m n hmn ↦ by
  cases m with
  | zero => exact repSeq_pos (by omega) hmn
  | succ _ => obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
              exact continuant_replicate_strictMono (by omega : (1 : ℤ) < a) (by omega)

private lemma repSeq_rec_sub {a : ℤ} {k : ℕ} (hk : 2 ≤ k) :
    repSeq a k = a * repSeq a (k - 1) + repSeq a (k - 2) := by
  have h := repSeq_add_two a (k - 2)
  rwa [show k - 2 + 2 = k by omega, show k - 2 + 1 = k - 1 by omega] at h

private lemma simpStepMatrix_pow_entries (a : ℤ) (k : ℕ) :
    (simpStepMatrix a ^ k) 0 0 = repSeq a (k + 1) ∧ (simpStepMatrix a ^ k) 0 1 = repSeq a k ∧
    (simpStepMatrix a ^ k) 1 0 = repSeq a k ∧
    (1 ≤ k → (simpStepMatrix a ^ k) 1 1 = repSeq a (k - 1)) := by
  rw [← continuantMatrix_replicate]; refine ⟨continuantMatrix_zero_zero _, ?_, ?_, fun hk ↦ ?_⟩
  · cases k <;> simp [repSeq, continuantMatrix_replicate_zero_one]
  · cases k <;> simp [repSeq, continuantMatrix_replicate_one_zero]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    cases m <;> simp [repSeq, continuantMatrix_replicate_one_one]

private lemma repSeq_add_sub_one (a : ℤ) {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    repSeq a u * repSeq a v + repSeq a (u - 1) * repSeq a (v - 1) = repSeq a (u + v - 1) := by
  have hmul := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 1)
    (pow_add (simpStepMatrix a) u v).symm
  rw [Matrix.mul_apply, Fin.sum_univ_two] at hmul
  have huE := simpStepMatrix_pow_entries a u; have hvE := simpStepMatrix_pow_entries a v
  rw [huE.2.2.1, huE.2.2.2 hu, hvE.2.1, hvE.2.2.2 hv,
    (simpStepMatrix_pow_entries a (u + v)).2.2.2 (by omega)] at hmul; exact hmul

private def stepInv (a : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => -a

private lemma pow_mul_stepInv_mul_pow (a : ℤ) {u v n : ℕ} (huv : u + v = n) (hn : 1 ≤ n) :
    simpStepMatrix a ^ u * stepInv a * simpStepMatrix a ^ v = simpStepMatrix a ^ (n - 1) := by
  have hm1 : simpStepMatrix a * stepInv a = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, stepInv]
  have hm2 : stepInv a * simpStepMatrix a = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, stepInv]
  cases u with
  | zero => obtain ⟨v', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ v)
            rw [pow_zero, Matrix.one_mul, pow_succ', ← Matrix.mul_assoc, hm2, Matrix.one_mul]
            congr 1; omega
  | succ u' => rw [pow_succ, Matrix.mul_assoc (simpStepMatrix a ^ u'), hm1, Matrix.mul_one,
                 ← pow_add]; congr 1; omega

private lemma mat_sandwich_zero_zero (L M R : Matrix (Fin 2) (Fin 2) ℤ) (a : ℤ) :
    (L * M * R) 0 0 = M 0 0 * (L * R) 0 0 + M 0 1 * (L * stepInv a * R) 0 0 +
      (M 1 0 - M 0 1) * (L 0 1 * R 0 0) + (M 1 1 + a * M 0 1 - M 0 0) * (L 0 1 * R 1 0) := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, stepInv]; ring

private lemma stepB_eval_diff (P S M' : List ℤ) (a : ℤ) {n u v u' v' : ℕ}
    (hn : 1 ≤ n) (huv : u + v = n) (huv' : u' + v' = n) :
    let Pm := continuantMatrix P; let Sm := continuantMatrix S; let Mm := continuantMatrix M'
    let X01 := fun k ↦ (Pm * simpStepMatrix a ^ k) 0 1
    let Y00 := fun k ↦ (simpStepMatrix a ^ k * Sm) 0 0
    let Y10 := fun k ↦ (simpStepMatrix a ^ k * Sm) 1 0
    continuant (P ++ List.replicate u a ++ M' ++ List.replicate v a ++ S) -
      continuant (P ++ List.replicate u' a ++ M' ++ List.replicate v' a ++ S) =
        (Mm 1 0 - Mm 0 1) * (X01 u * Y00 v - X01 u' * Y00 v') +
          (Mm 1 1 + a * Mm 0 1 - Mm 0 0) * (X01 u * Y10 v - X01 u' * Y10 v') := by
  intro Pm Sm Mm X01 Y00 Y10; let A := simpStepMatrix a
  have heval (k1 k2 : ℕ) (hk : k1 + k2 = n) :
      continuant (P ++ List.replicate k1 a ++ M' ++ List.replicate k2 a ++ S) =
        Mm 0 0 * (Pm * A ^ n * Sm) 0 0 + Mm 0 1 * (Pm * A ^ (n - 1) * Sm) 0 0 +
          (Mm 1 0 - Mm 0 1) * (X01 k1 * Y00 k2) +
            (Mm 1 1 + a * Mm 0 1 - Mm 0 0) * (X01 k1 * Y10 k2) := by
    rw [← continuantMatrix_zero_zero]
    simp only [continuantMatrix_append, continuantMatrix_replicate]
    change (Pm * A ^ k1 * Mm * A ^ k2 * Sm) 0 0 = _; rw [Matrix.mul_assoc (Pm * A ^ k1 * Mm)]
    rw [mat_sandwich_zero_zero (Pm * A ^ k1) Mm (A ^ k2 * Sm) a,
      show (Pm * A ^ k1) * (A ^ k2 * Sm) = Pm * A ^ n * Sm by
        rw [Matrix.mul_assoc Pm, ← Matrix.mul_assoc (A ^ k1), ← pow_add, hk, Matrix.mul_assoc],
      show (Pm * A ^ k1) * stepInv a * (A ^ k2 * Sm) = Pm * A ^ (n - 1) * Sm by
        rw [Matrix.mul_assoc Pm, Matrix.mul_assoc Pm, ← Matrix.mul_assoc (A ^ k1 * stepInv a),
          pow_mul_stepInv_mul_pow a hk hn, Matrix.mul_assoc]]
  rw [heval u v huv, heval u' v' huv']; ring

private lemma stepB_coeffs_bounds {M' : List ℤ} {a : ℤ} (hne : M' ≠ [])
    (h1 : ∀ x ∈ M', (1 : ℤ) ≤ x) (ha : ∀ x ∈ M', x < a) :
    0 < continuantMatrix M' 1 1 + a * continuantMatrix M' 0 1 - continuantMatrix M' 0 0 ∧
      continuantMatrix M' 1 0 - continuantMatrix M' 0 1 ≤ (a - 1) *
        (continuantMatrix M' 1 1 + a * continuantMatrix M' 0 1 - continuantMatrix M' 0 0) := by
  have ha2 : 2 ≤ a := by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil M' hne; linarith [h1 x hx, ha x hx]
  cases M' with | nil => exact absurd rfl hne | cons b t =>
    rcases t.eq_nil_or_concat with rfl | ⟨u', z, rfl⟩
    · have := h1 b List.mem_cons_self; have := ha b List.mem_cons_self
      simp only [continuantMatrix_singleton, simpStepMatrix_one_one, simpStepMatrix_zero_one,
        simpStepMatrix_zero_zero, simpStepMatrix_one_zero]; constructor <;> nlinarith
    · rw [List.concat_eq_append]
      have hb1 := h1 b (by simp); have hba : b ≤ a - 1 := by linarith [ha b (by simp)]
      have hz1 := h1 z (by simp); have hza : z ≤ a - 1 := by linarith [ha z (by simp)]
      have hu1 : ∀ x ∈ u', (1 : ℤ) ≤ x := fun x hx ↦ h1 x (by simp [hx])
      have hu0 : ∀ x ∈ u', (0 : ℤ) ≤ x := fun x hx ↦ zero_le_one.trans (hu1 x hx)
      let Dm := continuantMatrix u'
      have hM : continuantMatrix (b :: (u' ++ [z])) = simpStepMatrix b * Dm * simpStepMatrix z := by
        rw [continuantMatrix_cons, continuantMatrix_append, continuantMatrix_singleton,
          Matrix.mul_assoc]
      simp only [hM, Matrix.mul_apply, Fin.sum_univ_two, simpStepMatrix_zero_zero,
        simpStepMatrix_zero_one, simpStepMatrix_one_zero, simpStepMatrix_one_one,
        mul_one, mul_zero, add_zero, one_mul, zero_mul]
      have hd00 : 1 ≤ Dm 0 0 := by simpa [Dm] using one_le_continuant hu1
      have hd01_nn := continuantMatrix_nonneg hu0 0 1
      have hd10_nn := continuantMatrix_nonneg hu0 1 0
      have hd01_le : Dm 0 1 ≤ Dm 0 0 := by simpa [Dm] using continuantMatrix_zero_one_le hu1
      cases u' with
      | nil =>
        have : 1 ≤ b * (a - z) := by nlinarith
        dsimp only [Dm]; simp only [continuantMatrix_nil, Matrix.one_apply_eq,
          Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
          Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]; constructor <;> nlinarith
      | cons c u'' =>
        have hd11_le := continuantMatrix_one_one_le_one_zero hu1 (List.cons_ne_nil c u'')
        have hdm1 : Dm 1 0 ≤ (a - z) * Dm 1 0 := by nlinarith
        have hdm0 : b * Dm 0 0 ≤ b * (a - z) * Dm 0 0 :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith) (by linarith))
            (by linarith)
        have hpos : Dm 0 0 ≤ Dm 0 0 + a * (b * Dm 0 0 + Dm 1 0) -
            ((b * Dm 0 0 + Dm 1 0) * z + (b * Dm 0 1 + Dm 1 1)) := by nlinarith
        have hdiff : Dm 0 0 * z + Dm 0 1 - (b * Dm 0 0 + Dm 1 0) ≤ (a - 1) * Dm 0 0 := by nlinarith
        exact ⟨by linarith, hdiff.trans (mul_le_mul_of_nonneg_left hpos (by linarith))⟩

private lemma stepB_linComb_pos {a p0 p1 q0 q1 r0 r1 r2 : ℤ}
    (ha : 2 ≤ a) (hp0 : 1 ≤ p0) (hp1 : 0 ≤ p1) (hp : (a + 1) * p1 ≤ p0)
    (hq0 : 1 ≤ q0) (hq1 : 0 ≤ q1) (hq : (a + 1) * q1 ≤ q0)
    (hr0 : 0 ≤ r0) (hr01 : r0 < r1) (hr2 : r2 = a * r1 + r0) :
    0 < p0 * (q0 * r1 + q1 * r0) - p1 * (q0 * r2 + q1 * r1) := by
  subst hr2
  have h1 : 0 ≤ ((p0 - (a + 1) * p1) * q0 + (p0 - p1) * q1) * r0 :=
    mul_nonneg (add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by nlinarith) hq1))
      hr0
  have hpa : 1 ≤ p0 - a * p1 := by by_cases hp1z : p1 = 0 <;> nlinarith
  have hq_lt : q1 < q0 := by nlinarith
  have h2 : 0 < ((p0 - a * p1) * q0 - p1 * q1) * (r1 - r0) :=
    mul_pos (sub_pos.mpr (by nlinarith)) (sub_pos.mpr hr01)
  linarith [show p0 * (q0 * r1 + q1 * r0) - p1 * (q0 * (a * r1 + r0) + q1 * r1) =
    ((p0 - (a + 1) * p1) * q0 + (p0 - p1) * q1) * r0 +
      ((p0 - a * p1) * q0 - p1 * q1) * (r1 - r0) by ring]

private lemma stepB_v0_pos {a p0 p1 q0 q1 α β r : ℤ}
    (ha : 2 ≤ a) (hp0 : 1 ≤ p0) (hp1 : 0 ≤ p1) (hp : (a + 1) * p1 ≤ p0)
    (hq0 : 1 ≤ q0) (hq1 : 0 ≤ q1) (hq : (a + 1) * q1 ≤ q0)
    (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ : β ≤ (a - 1) * α) (hr : 0 < r) :
    0 < β * ((p0 * q1 - p1 * q0) * r) + α * ((p0 * (q0 - a * q1) - p1 * q1) * r) := by
  have hp_lt : p1 < p0 := by nlinarith
  have hq_rem : q1 ≤ q0 - a * q1 := by nlinarith
  have hg_base : 0 < p0 * (q0 - a * q1) - p1 * q1 := by
    rcases eq_or_lt_of_le hq1 with h0 | h0
    · rw [← h0]; simpa using mul_pos hp0 hq0
    · nlinarith [mul_lt_mul_of_pos_right hp_lt h0, mul_le_mul_of_nonneg_left hq_rem (by linarith)]
  by_cases hfn : 0 ≤ p0 * q1 - p1 * q0
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hβ0 (mul_nonneg hfn hr.le))
      (mul_pos hα (mul_pos hg_base hr))
  · push Not at hfn
    have hpa : 1 ≤ p0 - a * p1 := by
      rcases eq_or_lt_of_le hp1 with h0 | h0
      · rw [← h0]; simpa using hp0
      · nlinarith
    have hcomb : 0 < (a - 1) * (p0 * q1 - p1 * q0) + (p0 * (q0 - a * q1) - p1 * q1) := by
      rw [show (a - 1) * (p0 * q1 - p1 * q0) + (p0 * (q0 - a * q1) - p1 * q1) =
        (p0 - (a - 1) * p1) * (q0 - (a + 1) * q1) + a * (p0 - a * p1) * q1 by ring]
      rcases eq_or_lt_of_le hq1 with h0 | h0
      · rw [← h0]; simp only [mul_zero, add_zero, sub_zero]; exact mul_pos (by nlinarith) hq0
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by nlinarith) (by linarith))
          (mul_pos (mul_pos (by linarith) hpa) h0)
    have := mul_le_mul_of_nonpos_right hβ (mul_nonpos_of_nonpos_of_nonneg hfn.le hr.le)
    nlinarith [mul_pos (mul_pos hα hcomb) hr]

private lemma continuant_cast_ge_mul {L : List ℕ} {a : ℕ} (hL : ∀ x ∈ L, a < x) :
    1 ≤ continuant (toZ L) ∧ 0 ≤ continuantMatrix (toZ L) 0 1 ∧
      ((a : ℤ) + 1) * continuantMatrix (toZ L) 0 1 ≤ continuant (toZ L) := by
  have h1 : ∀ x ∈ toZ L, (1 : ℤ) ≤ x :=
    mem_toZ fun x hx ↦ by exact_mod_cast (by linarith [hL x hx] : 1 ≤ x)
  refine ⟨?_, continuantMatrix_nonneg (fun x hx ↦ zero_le_one.trans (h1 x hx)) 0 1,
    continuant_ge_mul_zero_one (m := (a : ℤ) + 1)
      (mem_toZ fun x hx ↦ by exact_mod_cast (by linarith [hL x hx] : a + 1 ≤ x)) h1⟩
  rw [continuant_toZ]; exact_mod_cast one_le_continuant fun x hx ↦ show 1 ≤ x by linarith [hL x hx]

private lemma stepB_improve_of_le {a : ℕ} (ha : 2 ≤ a) {P S M' : List ℕ}
    (hP : ∀ x ∈ P, a < x) (hS : ∀ x ∈ S, a < x) (hM'ne : M' ≠ []) (hM'1 : ∀ x ∈ M', 1 ≤ x)
    (hM'a : ∀ x ∈ M', x < a) (hCB : continuantMatrix (toZ M') 0 1 ≤ continuantMatrix (toZ M') 1 0)
    {n u v : ℕ} (hn : 2 ≤ n) (huv : u + v = n) (hne : u ≠ 1 ∧ v ≠ 1) :
    continuant (P ++ List.replicate u a ++ M' ++ List.replicate v a ++ S) <
      continuant (P ++ [a] ++ M' ++ List.replicate (n - 1) a ++ S) := by
  have haz : (2 : ℤ) ≤ (a : ℤ) := by omega
  let Pm := continuantMatrix (toZ P); let Sm := continuantMatrix (toZ S)
  let Mm := continuantMatrix (toZ M'); let r := repSeq (a : ℤ)
  let p0 := Pm 0 0; let p1 := Pm 0 1; let q0 := Sm 0 0; let q1 := Sm 1 0
  obtain ⟨hp0, hp1, hp_ge⟩ := continuant_cast_ge_mul hP
  obtain ⟨hq0, hq1, hq_ge'⟩ :=
    continuant_cast_ge_mul (a := a) fun x hx ↦ hS x (List.mem_reverse.mp hx)
  rw [toZ_reverse] at hq0 hq1 hq_ge'
  rw [continuant_reverse, ← continuantMatrix_zero_zero (toZ S)] at hq0 hq_ge'
  rw [← continuantMatrix_one_zero_eq_reverse] at hq1 hq_ge'
  rw [← continuantMatrix_zero_zero (toZ P)] at hp0 hp_ge
  obtain ⟨hpos_alpha, hbeta_le⟩ := stepB_coeffs_bounds (M' := toZ M') (a := (a : ℤ))
    (by simp [toZ, hM'ne]) (mem_toZ fun x hx ↦ by exact_mod_cast hM'1 x hx)
    (mem_toZ fun x hx ↦ by exact_mod_cast hM'a x hx)
  have hbeta_nn : 0 ≤ Mm 1 0 - Mm 0 1 := by linarith [hCB]
  let X01 := fun k ↦ (Pm * simpStepMatrix (a : ℤ) ^ k) 0 1
  let Y00 := fun k ↦ (simpStepMatrix (a : ℤ) ^ k * Sm) 0 0
  let Y10 := fun k ↦ (simpStepMatrix (a : ℤ) ^ k * Sm) 1 0
  have hE := simpStepMatrix_pow_entries (a : ℤ)
  have hXpos (k : ℕ) (hk : 1 ≤ k) : X01 k = p0 * r k + p1 * r (k - 1) := by
    simp [X01, r, Matrix.mul_apply, Fin.sum_univ_two, p0, p1, (hE k).2.1, (hE k).2.2.2 hk]
  have hY00 (k : ℕ) : Y00 k = r (k + 1) * q0 + r k * q1 := by
    simp [Y00, r, Matrix.mul_apply, Fin.sum_univ_two, q0, q1, (hE k).1, (hE k).2.1]
  have hY10 (k : ℕ) (hk : 1 ≤ k) : Y10 k = r k * q0 + r (k - 1) * q1 := by
    simp [Y10, r, Matrix.mul_apply, Fin.sum_univ_two, q0, q1, (hE k).2.2.1, (hE k).2.2.2 hk]
  have hdiff := stepB_eval_diff (toZ P) (toZ S) (toZ M') (a : ℤ) (by omega : 1 ≤ n)
    (by omega : 1 + (n - 1) = n) huv
  have hcast (k1 k2 : ℕ) :
      ((continuant (P ++ List.replicate k1 a ++ M' ++ List.replicate k2 a ++ S) : ℕ) : ℤ) =
      continuant (toZ P ++ List.replicate k1 (a : ℤ) ++ toZ M' ++
        List.replicate k2 (a : ℤ) ++ toZ S) := by
    rw [← continuant_toZ]; simp only [toZ_append, toZ_replicate]
  suffices hgt : 0 < (Mm 1 0 - Mm 0 1) * (X01 1 * Y00 (n - 1) - X01 u * Y00 v) +
      (Mm 1 1 + (a : ℤ) * Mm 0 1 - Mm 0 0) * (X01 1 * Y10 (n - 1) - X01 u * Y10 v) by
    rw [← hdiff, ← hcast 1 (n - 1), ← hcast u v, List.replicate_one] at hgt; omega
  have hX1 : X01 1 = p0 := by simp [hXpos 1 le_rfl, r, repSeq]
  have hlin {r0 r1 r2 : ℤ} := stepB_linComb_pos haz hp0 hp1 hp_ge hq0 hq1 hq_ge'
    (r0 := r0) (r1 := r1) (r2 := r2)
  have hrep_nn (k : ℕ) : 0 ≤ r k := by
    cases k with
    | zero => rfl
    | succ _ => exact zero_le_one.trans (repSeq_pos (by omega) (by omega))
  have hrep_mono := repSeq_strictMono haz
  rcases Nat.eq_zero_or_pos u with rfl | hu_pos
  · have hvn : v = n := by omega
    rw [hvn]
    have hr1 : r (n + 1) = (a : ℤ) * r n + r (n - 1) := by
      simpa [Nat.add_sub_cancel] using repSeq_rec_sub (a := (a : ℤ)) (by omega : 2 ≤ n + 1)
    have hg : 0 < X01 1 * Y10 (n - 1) - X01 0 * Y10 n := by
      rw [hX1, show X01 0 = p1 by simp [X01, p1], hY10 (n - 1) (by omega), hY10 n (by omega),
        show n - 1 - 1 = n - 2 by omega]
      convert hlin (hrep_nn _) (hrep_mono (by omega)) (repSeq_rec_sub (by omega : 2 ≤ n)) using 1
      ring
    have hf : 0 < X01 1 * Y00 (n - 1) - X01 0 * Y00 n := by
      rw [hX1, show X01 0 = p1 by simp [X01, p1], hY00 (n - 1), hY00 n,
        show n - 1 + 1 = n by omega]
      convert hlin (hrep_nn _) (hrep_mono (by omega)) hr1 using 1; ring
    exact add_pos_of_nonneg_of_pos (mul_nonneg hbeta_nn hf.le) (mul_pos hpos_alpha hg)
  · rcases Nat.eq_zero_or_pos v with rfl | hv_pos
    · have hun : u = n := by omega
      have hrec : r n = (a : ℤ) * r (n - 1) + r (n - 2) := repSeq_rec_sub (by omega : 2 ≤ n)
      have hf_eq : X01 1 * Y00 (n - 1) - X01 u * Y00 0 = (p0 * q1 - p1 * q0) * r (n - 1) := by
        rw [hun, hX1, hXpos n (by omega), hY00 (n - 1), hY00 0, show n - 1 + 1 = n by omega, hrec]
        simp [r, repSeq]; ring
      have hg_eq : X01 1 * Y10 (n - 1) - X01 u * Y10 0 =
          (p0 * (q0 - (a : ℤ) * q1) - p1 * q1) * r (n - 1) := by
        rw [hun, hX1, hXpos n (by omega), hY10 (n - 1) (by omega),
          show Y10 0 = q1 by simp [Y10, q1], hrec, show n - 1 - 1 = n - 2 by omega]; ring
      rw [hf_eq, hg_eq]; exact stepB_v0_pos haz hp0 hp1 hp_ge hq0 hq1 hq_ge' hpos_alpha hbeta_nn
        hbeta_le (repSeq_pos (by omega) (by omega))
    · have hu2 : 2 ≤ u := by omega
      have hv2 : 2 ≤ v := by omega
      have ha1 : r u * r (v + 1) + r (u - 1) * r v = r n := by
        simpa [show u + (v + 1) - 1 = n by omega] using
          repSeq_add_sub_one (a : ℤ) (v := v + 1) hu_pos (by omega)
      have ha2 : r u * r v + r (u - 1) * r (v - 1) = r (n - 1) := by
        simpa [show u + v - 1 = n - 1 by omega] using repSeq_add_sub_one (a : ℤ) hu_pos hv_pos
      have ha3 : r u * r (v - 1) + r (u - 1) * r (v - 2) = r (n - 2) := by
        simpa [show u + (v - 1) - 1 = n - 2 by omega, show v - 1 - 1 = v - 2 by omega] using
          repSeq_add_sub_one (a : ℤ) (v := v - 1) hu_pos (by omega)
      have hu1_pos : 0 < r (u - 1) := repSeq_pos (by omega) (by omega)
      have hr1 : r (v + 1) = (a : ℤ) * r v + r (v - 1) := by
        simpa [Nat.add_sub_cancel] using repSeq_rec_sub (a := (a : ℤ)) (by omega : 2 ≤ v + 1)
      have hf : 0 < X01 1 * Y00 (n - 1) - X01 u * Y00 v := by
        rw [hX1, hXpos u hu_pos, hY00 (n - 1), hY00 v, show n - 1 + 1 = n by omega, ← ha1, ← ha2]
        convert mul_pos hu1_pos (hlin (hrep_nn _) (hrep_mono (by omega)) hr1) using 1; ring
      have hg : 0 < X01 1 * Y10 (n - 1) - X01 u * Y10 v := by
        rw [hX1, hXpos u hu_pos, hY10 (n - 1) (by omega), hY10 v hv_pos,
          show n - 1 - 1 = n - 2 by omega, ← ha2, ← ha3]
        convert mul_pos hu1_pos
          (hlin (hrep_nn _) (hrep_mono (by omega)) (repSeq_rec_sub (by omega : 2 ≤ v))) using 1
        ring
      exact add_pos_of_nonneg_of_pos (mul_nonneg hbeta_nn hf.le) (mul_pos hpos_alpha hg)

private lemma stepB_improve {a : ℕ} (ha : 2 ≤ a) {P S M' : List ℕ}
    (hP : ∀ x ∈ P, a < x) (hS : ∀ x ∈ S, a < x) (hM'ne : M' ≠ []) (hM'1 : ∀ x ∈ M', 1 ≤ x)
    (hM'a : ∀ x ∈ M', x < a) {n u v : ℕ} (hn : 2 ≤ n) (huv : u + v = n) (hne : u ≠ 1 ∧ v ≠ 1) :
    continuant (P ++ List.replicate u a ++ M' ++ List.replicate v a ++ S) <
      continuant (P ++ [a] ++ M' ++ List.replicate (n - 1) a ++ S) ∨
    continuant (P ++ List.replicate u a ++ M' ++ List.replicate v a ++ S) <
      continuant (P ++ List.replicate (n - 1) a ++ M' ++ [a] ++ S) := by
  by_cases hCB : continuantMatrix (toZ M') 0 1 ≤ continuantMatrix (toZ M') 1 0
  · exact Or.inl (stepB_improve_of_le ha hP hS hM'ne hM'1 hM'a hCB hn huv hne)
  · right
    have hBC : continuantMatrix (toZ M'.reverse) 0 1 ≤ continuantMatrix (toZ M'.reverse) 1 0 := by
      rw [toZ_reverse, ← transpose_continuantMatrix (toZ M'), Matrix.transpose_apply,
        Matrix.transpose_apply]; omega
    have hlt := stepB_improve_of_le ha (fun x hx ↦ hS x (List.mem_reverse.mp hx))
      (fun x hx ↦ hP x (List.mem_reverse.mp hx)) (by simp [hM'ne])
      (fun x hx ↦ hM'1 x (List.mem_reverse.mp hx)) (fun x hx ↦ hM'a x (List.mem_reverse.mp hx))
      hBC hn (by omega : v + u = n) ⟨hne.2, hne.1⟩
    rw [← continuant_reverse (P ++ List.replicate u a ++ M' ++ List.replicate v a ++ S),
      ← continuant_reverse (P ++ List.replicate (n - 1) a ++ M' ++ [a] ++ S)]
    simpa [List.reverse_append, List.append_assoc] using hlt

private lemma revDelta_sandwich_same {a : ℤ} (W : List ℤ) :
    revDelta (a :: W ++ [a]) = -revDelta W := by
  rw [revDelta_def, revDelta_def, List.cons_append, continuantMatrix_cons, continuantMatrix_append,
    continuantMatrix_singleton, ← Matrix.mul_assoc]
  simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

private lemma perm_replicate_sandwich {u₁ v₁ u₂ v₂ : ℕ} (h : u₁ + v₁ = u₂ + v₂) (c : ℕ)
    (M' : List ℕ) : (List.replicate u₁ c ++ M' ++ List.replicate v₁ c).Perm
      (List.replicate u₂ c ++ M' ++ List.replicate v₂ c) := by
  rw [List.perm_iff_count]; intro x; simp only [List.count_append, List.count_replicate]
  split_ifs <;> omega

private lemma stepC_ctx_neg_left {c m : ℕ} (hc : 2 ≤ c) (hm1 : 1 ≤ m) (hm2 : m ≠ 2)
    {P S : List ℕ} (hP : ∀ x ∈ P, c < x) (hS : ∀ x ∈ S, c < x) :
    splitDet (toZ (P ++ [c])) (toZ (List.replicate (m - 1) c ++ S)) < 0 := by
  rcases Nat.eq_or_lt_of_le hm1 with rfl | hm2'
  · rw [Nat.sub_self, List.replicate_zero, List.nil_append, toZ_append, toZ_singleton]
    exact splitDet_ctx_concat_neg (by omega)
      (mem_toZ fun x hx ↦ by exact_mod_cast (by have := hP x hx; omega : 2 ≤ x))
      (mem_toZ fun x hx ↦ by exact_mod_cast hS x hx)
  · obtain ⟨r, hr⟩ : ∃ r, m - 1 = r + 2 := ⟨m - 3, by omega⟩
    rw [hr, List.replicate_succ, List.cons_append, toZ_append, toZ_singleton, toZ_cons,
      splitDet_concat_cons_same]
    have hS2 : ∀ y ∈ toZ (List.replicate r c ++ S), (2 : ℤ) ≤ y := mem_toZ fun y hy ↦ by
      rcases List.mem_append.mp hy with h | h
      · have := (List.mem_replicate.mp h).2; exact_mod_cast (by omega : 2 ≤ y)
      · exact_mod_cast (by have := hS y h; omega : 2 ≤ y)
    have hpos := splitDet_ctx_cons_pos (a := (c : ℤ)) (by omega)
      (mem_toZ fun x hx ↦ by exact_mod_cast hP x hx) hS2
    rw [← toZ_cons, ← List.cons_append, ← List.replicate_succ] at hpos; linarith

private lemma stepC_revDelta_pos {c m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≠ 2) {N : List ℕ}
    (hNne : N ≠ []) (hN : ∀ x ∈ N, 1 ≤ x ∧ x < c) :
    0 < revDelta (toZ (c :: N ++ List.replicate (m - 1) c)) := by
  rcases Nat.eq_or_lt_of_le hm1 with rfl | hm2'
  · rw [Nat.sub_self, List.replicate_zero, List.append_nil]
    rcases N.eq_nil_or_concat with h | ⟨N', z, rfl⟩
    · exact absurd h hNne
    · rw [List.concat_eq_append, ← List.cons_append, toZ_append, toZ_cons, toZ_singleton,
        show (c : ℤ) :: toZ N' ++ [(z : ℤ)] = ((z : ℤ) :: (toZ N').reverse ++ [(c : ℤ)]).reverse
          by simp, revDelta_reverse]
      have hNz : ∀ y ∈ N', 1 ≤ y := fun y hy ↦ (hN y (by simp [hy])).1
      linarith [revDelta_neg_of_lt (Int.ofNat_lt.mpr (hN z (by simp)).2) (W := (toZ N').reverse)
        fun x hx ↦ mem_toZ (fun y hy ↦ by exact_mod_cast hNz y hy) x (List.mem_reverse.mp hx)]
  · obtain ⟨r, hr⟩ : ∃ r, m - 1 = r + 2 := ⟨m - 3, by omega⟩
    obtain ⟨b, N', rfl⟩ := List.exists_cons_of_ne_nil hNne
    rw [hr, show c :: (b :: N') ++ List.replicate (r + 2) c =
        c :: (b :: (N' ++ List.replicate r c) ++ [c]) ++ [c] by
      simp [List.replicate_succ', List.cons_append, List.append_assoc]]
    simp only [toZ_append, toZ_cons, toZ_nil]; rw [revDelta_sandwich_same]
    have hW1 : ∀ x ∈ toZ (N' ++ List.replicate r c), (1 : ℤ) ≤ x := mem_toZ fun x hx ↦ by
      rcases List.mem_append.mp hx with h | h
      · exact_mod_cast (hN x (List.mem_cons_of_mem b h)).1
      · have := (List.mem_replicate.mp h).2; have := hN b List.mem_cons_self
        exact_mod_cast (by omega : 1 ≤ x)
    have hneg := revDelta_neg_of_lt (Int.ofNat_lt.mpr (hN b List.mem_cons_self).2) hW1
    rw [toZ_append] at hneg; linarith

private lemma filter_bne_rep_sand (u v c : ℕ) (M : List ℕ) (h : c ∉ M) :
    (List.replicate u c ++ M ++ List.replicate v c).filter (· != c) = M := by
  rw [List.filter_append, List.filter_append, List.filter_replicate, List.filter_replicate]
  simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, List.nil_append, List.append_nil]
  rw [List.filter_eq_self]; exact fun x hx ↦ bne_iff_ne.mpr fun hxc ↦ h (hxc ▸ hx)

private def RamharterProp (k : ℕ) (a p : ℕ → ℕ) : Prop :=
  ∀ P S M : List ℕ, (∀ x ∈ P, a (k - 1) < x) → (∀ x ∈ S, a (k - 1) < x) →
    M.Perm (ramharterMaxWord k a p) →
    (P.reverse = S → continuant (P ++ M ++ S) ≤ continuant (P ++ ramharterMaxWord k a p ++ S) ∧
      (continuant (P ++ M ++ S) = continuant (P ++ ramharterMaxWord k a p ++ S) →
        M = ramharterMaxWord k a p ∨ M = (ramharterMaxWord k a p).reverse)) ∧
    (0 < splitDet (toZ P) (toZ S) →
      continuant (P ++ M ++ S) ≤ continuant (P ++ ramharterMaxWord k a p ++ S) ∧
      (continuant (P ++ M ++ S) = continuant (P ++ ramharterMaxWord k a p ++ S) →
        M = ramharterMaxWord k a p))

private lemma ramharterProp_neg {k : ℕ} {a p : ℕ → ℕ} (ih : RamharterProp k a p)
    {P' S' M' : List ℕ} (hP' : ∀ x ∈ P', a (k - 1) < x) (hS' : ∀ x ∈ S', a (k - 1) < x)
    (hM' : M'.Perm (ramharterMaxWord k a p)) (hneg : splitDet (toZ P') (toZ S') < 0) :
    continuant (P' ++ M' ++ S') ≤ continuant (P' ++ (ramharterMaxWord k a p).reverse ++ S') ∧
    (continuant (P' ++ M' ++ S') = continuant (P' ++ (ramharterMaxWord k a p).reverse ++ S') →
      M' = (ramharterMaxWord k a p).reverse) := by
  have hpos : 0 < splitDet (toZ S'.reverse) (toZ P'.reverse) := by
    rw [toZ_reverse, toZ_reverse, splitDet_reverse]; linarith
  obtain ⟨hle, heq⟩ := (ih S'.reverse P'.reverse M'.reverse
    (fun x hx ↦ hS' x (List.mem_reverse.mp hx)) (fun x hx ↦ hP' x (List.mem_reverse.mp hx))
    ((List.reverse_perm _).trans hM')).2 hpos
  rw [continuant_ctx_reverse P' M' S',
    continuant_ctx_reverse P' (ramharterMaxWord k a p).reverse S', List.reverse_reverse]
  exact ⟨hle, fun h ↦ by simpa using congrArg List.reverse (heq h)⟩

private lemma ramharter_max_char {s k' : ℕ} (hk2 : k' + 2 ≤ s) {a p : ℕ → ℕ}
    (ha_mono : StrictMonoOn a (Set.Iio s)) (ha_pos : ∀ i < s, 1 ≤ a i)
    (hp : ∀ i < s, 1 ≤ p i) (ih : RamharterProp (k' + 1) a p) {P S L : List ℕ}
    (hP : ∀ x ∈ P, a (k' + 1) < x) (hS : ∀ x ∈ S, a (k' + 1) < x)
    (hLW : L.Perm (ramharterMaxWord (k' + 2) a p))
    (hmax : ∀ R : List ℕ, R.Perm (ramharterMaxWord (k' + 2) a p) →
      continuant (P ++ R ++ S) ≤ continuant (P ++ L ++ S)) :
    (P.reverse = S → L = ramharterMaxWord (k' + 2) a p ∨
      L = (ramharterMaxWord (k' + 2) a p).reverse) ∧
    (0 < splitDet (toZ P) (toZ S) → L = ramharterMaxWord (k' + 2) a p) := by
  let c := a (k' + 1); let m := p (k' + 1); let W := ramharterMaxWord (k' + 1) a p
  let rep := List.replicate (m - 1) c
  have hc2 : 2 ≤ c := by
    have := ha_mono (by simp; omega : 0 ∈ Set.Iio s) (by simp; omega) (by omega : 0 < k' + 1)
    have := ha_pos 0 (by omega); omega
  have hm1 : 1 ≤ m := hp (k' + 1) (by omega)
  have hW_lt : ∀ x ∈ W, 1 ≤ x ∧ x < c := fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := exists_index_of_mem_ramharterMaxWord hx
    exact ⟨ha_pos i (by omega), ha_mono (by simp; omega) (by simp; omega) hi⟩
  have hW_c : c ∉ W := fun h ↦ (hW_lt c h).2.false
  have hW_ne : W ≠ [] := by
    cases k' with
    | zero =>
      exact List.ne_nil_of_length_pos
        (by simpa [W] using Nat.lt_of_lt_of_le Nat.zero_lt_one (hp 0 (by omega)))
    | succ _ => simp [W]
  have hW'_eq : ramharterMaxWord (k' + 2) a p = c :: W.reverse ++ rep :=
    ramharterMaxWord_add_two k' a p
  have hW'_mem : ∀ x ∈ ramharterMaxWord (k' + 2) a p, 1 ≤ x ∧ x ≤ c := fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := exists_index_of_mem_ramharterMaxWord hx; refine ⟨ha_pos i (by omega), ?_⟩
    rcases eq_or_lt_of_le (by omega : i ≤ k' + 1) with rfl | hlt
    · exact le_rfl
    · exact (ha_mono (by simp; omega) (by simp; omega) hlt).le
  have hak_lt : a k' < c := ha_mono (by simp; omega) (by simp; omega) (by omega)
  have hcP {L₀ : List ℕ} (h : ∀ x ∈ L₀, x = c) : ∀ x ∈ P ++ L₀, a k' < x := fun x hx ↦
    (List.mem_append.mp hx).elim (fun h1 ↦ by linarith [hP x h1]) (fun h2 ↦ h x h2 ▸ hak_lt)
  have hcS {L₀ : List ℕ} (h : ∀ x ∈ L₀, x = c) : ∀ x ∈ L₀ ++ S, a k' < x := fun x hx ↦
    (List.mem_append.mp hx).elim (fun h1 ↦ h x h1 ▸ hak_lt) (fun h2 ↦ by linarith [hS x h2])
  have hL_ends : ∃ u v M', L = List.replicate u c ++ M' ++ List.replicate v c ∧ c ∉ M' := by
    by_contra hnot; obtain ⟨L₁, hL₁, hlt⟩ := stepA_improve hc2 hP hS
      (fun x hx ↦ (hW'_mem x (hLW.mem_iff.mp hx)).1)
      (fun x hx ↦ (hW'_mem x (hLW.mem_iff.mp hx)).2) hnot
    exact absurd (hmax L₁ (hL₁.trans hLW)) (not_le_of_gt hlt)
  obtain ⟨u, v, M', rfl, hcM'⟩ := hL_ends
  have huv_eq : u + v = m := by
    have hcnt := hLW.count_eq c; rw [hW'_eq, List.cons_append, List.count_cons_self] at hcnt
    simp [List.count_eq_zero.mpr hcM', List.count_eq_zero.mpr hW_c, rep] at hcnt; omega
  have hM'W : M'.Perm W := by
    have hflt := hLW.filter (· != c)
    rw [filter_bne_rep_sand u v c M' hcM', hW'_eq, List.cons_append, ← List.singleton_append,
      ← List.replicate_one (a := c), ← List.append_assoc,
      filter_bne_rep_sand 1 (m - 1) c W.reverse (by simpa using hW_c)] at hflt
    exact hflt.trans (List.reverse_perm W)
  have hM'mem : ∀ x ∈ M', 1 ≤ x ∧ x < c := fun x hx ↦ hW_lt x (hM'W.mem_iff.mp hx)
  have hM'ne : M' ≠ [] := fun h ↦ hW_ne (List.Perm.eq_nil (hM'W.symm.trans (by simp [h])))
  have hsplit_max : ∀ {u₀ v₀ : ℕ} (_ : u₀ + v₀ = m), u = u₀ → v = v₀ → ∀ R' : List ℕ, R'.Perm W →
      continuant ((P ++ List.replicate u₀ c) ++ R' ++ (List.replicate v₀ c ++ S)) ≤
        continuant ((P ++ List.replicate u₀ c) ++ M' ++ (List.replicate v₀ c ++ S)) := by
    rintro u₀ v₀ _ rfl rfl R' hRW; simpa only [List.append_assoc] using hmax _
      ((((hRW.trans hM'W.symm).append_left _).append_right _).trans hLW)
  have hleft_eq : ∀ {M₀ : List ℕ}, M₀.Perm W →
      (∀ R' : List ℕ, R'.Perm W → continuant ((P ++ [c]) ++ R' ++ (rep ++ S)) ≤
        continuant ((P ++ [c]) ++ M₀ ++ (rep ++ S))) →
      (m ≠ 2 ∨ 0 < splitDet (toZ P) (toZ S)) → M₀ = W.reverse := by
    intro M₀ hM₀W hM₀max hmcond
    have hctx : splitDet (toZ (P ++ [c])) (toZ (rep ++ S)) < 0 := by
      rcases hmcond with hm2 | hpos
      · exact stepC_ctx_neg_left hc2 hm1 hm2 hP hS
      · by_cases hm2 : m = 2
        · dsimp only [rep]; rw [hm2]
          simp only [Nat.reduceSub, List.replicate_one, List.singleton_append]
          rw [toZ_append, toZ_singleton, toZ_cons, splitDet_concat_cons_same]; linarith
        · exact stepC_ctx_neg_left hc2 hm1 hm2 hP hS
    have hM'res := ramharterProp_neg ih (hcP (L₀ := [c]) (by simp))
      (hcS (fun _ h ↦ (List.mem_replicate.mp h).2)) hM₀W hctx
    exact hM'res.2 (le_antisymm hM'res.1 (by simpa using hM₀max W.reverse (List.reverse_perm W)))
  have huv_one : u = 1 ∨ v = 1 := by
    by_cases hm2 : 2 ≤ m
    · by_contra hne; push Not at hne
      rcases stepB_improve hc2 hP hS hM'ne (fun x hx ↦ (hM'mem x hx).1)
        (fun x hx ↦ (hM'mem x hx).2) hm2 huv_eq hne with hlt | hlt
      · exact absurd (hmax _ ((perm_replicate_sandwich (by omega : 1 + (m - 1) = u + v)
          c M').trans hLW)) (not_le_of_gt (by simpa [List.append_assoc] using hlt))
      · exact absurd (hmax _ ((perm_replicate_sandwich (by omega : (m - 1) + 1 = u + v)
          c M').trans hLW)) (not_le_of_gt (by simpa [List.append_assoc] using hlt))
    · omega
  refine ⟨fun hrev ↦ ?_, fun hpos ↦ ?_⟩
  · by_cases hm2_eq : m = 2
    · obtain ⟨rfl, rfl⟩ : u = 1 ∧ v = 1 := by omega
      have hM'res := (ih (P ++ [c]) (c :: S) M' (hcP (L₀ := [c]) (by simp))
        (hcS (L₀ := [c]) (by simp)) hM'W).1 (by simp [hrev])
      rcases hM'res.2 (le_antisymm hM'res.1
        (by simpa using hsplit_max (by omega : 1 + 1 = m) rfl rfl W (List.Perm.refl W))) with
        rfl | hM'rev
      · right; rw [hW'_eq]; simp [rep, hm2_eq, List.reverse_append, W]
      · left; rw [hW'_eq, hM'rev]; simp [rep, hm2_eq, W]
    · rcases huv_one with rfl | rfl
      · left; obtain rfl : v = m - 1 := by omega
        have hM'eq := hleft_eq hM'W (by simpa [rep] using hsplit_max huv_eq rfl rfl) (Or.inl hm2_eq)
        rw [hM'eq, hW'_eq]; simp [rep, W]
      · right; obtain rfl : u = m - 1 := by omega
        have hM'rev : M'.reverse = W.reverse := by
          refine hleft_eq ((List.reverse_perm _).trans hM'W) (fun R' hRW ↦ ?_) (Or.inl hm2_eq)
          have h1 := hmax (c :: R' ++ rep) <| by
            rw [hW'_eq]
            exact List.Perm.cons c ((hRW.trans (List.reverse_perm _).symm).append_right _)
          have hSrev : S.reverse = P := by rw [← hrev, List.reverse_reverse]
          rw [show List.replicate (m - 1) c ++ M' ++ List.replicate 1 c = rep ++ M' ++ [c] by
              simp [rep], continuant_ctx_reverse P (rep ++ M' ++ [c]) S, hrev, hSrev] at h1
          simpa [rep, List.reverse_append, List.append_assoc] using h1
        have hMeq : M' = W := by simpa using congrArg List.reverse hM'rev
        rw [hMeq, hW'_eq]; simp [rep, List.reverse_append, W]
  · have hu1 : u = 1 := by
      rcases huv_one with rfl | rfl
      · rfl
      · by_cases hm2_eq : m = 2
        · omega
        · exfalso; obtain rfl : u = m - 1 := by omega
          let X := c :: M'.reverse ++ rep
          have hXrev : X.reverse = rep ++ M' ++ [c] := by
            simp [X, rep, List.reverse_append, List.append_assoc]
          have hX_rev_delta := stepC_revDelta_pos hm1 hm2_eq (by simp [hM'ne])
            fun x hx ↦ hM'mem x (List.mem_reverse.mp hx)
          have hlt : continuant (P ++ (rep ++ M' ++ [c]) ++ S) < continuant (P ++ X ++ S) := by
            rw [← hXrev]
            simpa using continuant_lt_reverse_sub (x := P) (m := X.reverse) (y := S)
              (by rw [toZ_reverse, revDelta_reverse]
                  exact mul_neg_of_neg_of_pos (by linarith) hpos)
          have hXperm : X.Perm (ramharterMaxWord (k' + 2) a p) := by
            have hp' := (List.reverse_perm X).symm; rw [hXrev] at hp'
            exact hp'.trans (by simpa [rep] using hLW)
          exact absurd (hmax X hXperm) (not_le_of_gt (by simpa [rep, List.append_assoc] using hlt))
    subst hu1; obtain rfl : v = m - 1 := by omega
    have hM'eq := hleft_eq hM'W (by simpa [rep] using hsplit_max huv_eq rfl rfl) (Or.inr hpos)
    rw [hM'eq, hW'_eq]; simp [rep, W]

private lemma ramharter_extremal_aux {s : ℕ} {a p : ℕ → ℕ}
    (ha_mono : StrictMonoOn a (Set.Iio s)) (ha_pos : ∀ i < s, 1 ≤ a i)
    (hp : ∀ i < s, 1 ≤ p i) : ∀ k : ℕ, 1 ≤ k → k ≤ s → RamharterProp k a p := by
  intro k hk1 hks; induction k, hk1 using Nat.le_induction with
  | base =>
    intro P S M _ _ hM; rw [ramharterMaxWord_one] at hM ⊢
    obtain rfl : M = List.replicate (p 0) (a 0) := List.perm_replicate.mp hM
    exact ⟨fun _ ↦ ⟨le_rfl, fun _ ↦ Or.inl rfl⟩, fun _ ↦ ⟨le_rfl, fun _ ↦ rfl⟩⟩
  | succ k hk1 ih =>
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1; have ih' := ih (by omega)
    intro P S M hP hS hM; simp only [Nat.add_sub_cancel] at hP hS
    let W' := ramharterMaxWord (k' + 2) a p
    obtain ⟨M₀, hM₀mem, hM₀max'⟩ := Finset.exists_max_image W'.permutations.toFinset
      (fun R ↦ continuant (P ++ R ++ S))
      ⟨W', List.mem_toFinset.mpr (List.mem_permutations.mpr (List.Perm.refl _))⟩
    have hM₀W : M₀.Perm W' := List.mem_permutations.mp (List.mem_toFinset.mp hM₀mem)
    have hM₀max : ∀ R : List ℕ, R.Perm W' → continuant (P ++ R ++ S) ≤ continuant (P ++ M₀ ++ S) :=
      fun R hR ↦ hM₀max' R (List.mem_toFinset.mpr (List.mem_permutations.mpr hR))
    have hM₀char := ramharter_max_char hks ha_mono ha_pos hp ih' hP hS hM₀W hM₀max
    refine ⟨fun hrev ↦ ?_, fun hpos ↦ ?_⟩
    · have hW'eq : continuant (P ++ M₀ ++ S) = continuant (P ++ W' ++ S) := by
        rcases hM₀char.1 hrev with rfl | rfl
        · rfl
        · have hSrev : S.reverse = P := by rw [← hrev, List.reverse_reverse]
          rw [continuant_ctx_reverse P W'.reverse S, List.reverse_reverse, hrev, hSrev]
      exact ⟨(hM₀max M hM).trans_eq hW'eq, fun heq ↦ (ramharter_max_char hks ha_mono ha_pos hp
        ih' hP hS hM fun R hR ↦ (hM₀max R hR).trans_eq (hW'eq.trans heq.symm)).1 hrev⟩
    · have hM₀eq : M₀ = W' := hM₀char.2 hpos
      have hle : continuant (P ++ M ++ S) ≤ continuant (P ++ W' ++ S) := by
        simpa [hM₀eq] using hM₀max M hM
      exact ⟨hle, fun heq ↦ (ramharter_max_char hks ha_mono ha_pos hp ih' hP hS hM fun R hR ↦ by
        rw [heq]; simpa [hM₀eq, W'] using hM₀max R hR).2 hpos⟩

/-- **Ramharter's 1983 Extremal Continuants Theorem** (upper bound): among all permutations `v` of
`s ≥ 1` strictly increasing positive partial quotients `a 0 < ⋯ < a (s - 1)` with multiplicities
`p 0, …, p (s - 1) ≥ 1`, `ramharterMaxWord s a p` maximizes `continuant`. -/
theorem continuant_le_continuant_ramharterMaxWord {s : ℕ} (hs : 1 ≤ s) {a p : ℕ → ℕ}
    (ha_mono : StrictMonoOn a (Set.Iio s)) (ha_pos : ∀ i < s, 1 ≤ a i)
    (hp : ∀ i < s, 1 ≤ p i) {v : List ℕ} (hv : v.Perm (ramharterMaxWord s a p)) :
    continuant v ≤ continuant (ramharterMaxWord s a p) := by
  simpa using ((ramharter_extremal_aux ha_mono ha_pos hp s hs le_rfl [] [] v
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) hv).1 rfl).1

/-- **Ramharter's 1983 Extremal Continuants Theorem** (uniqueness up to reversal): under the
hypotheses of `continuant_le_continuant_ramharterMaxWord`, equality
`K(v) = K(ramharterMaxWord s a p)` implies `v = ramharterMaxWord s a p` or
`v = (ramharterMaxWord s a p).reverse`. -/
theorem eq_ramharterMaxWord_or_reverse_of_continuant_eq {s : ℕ} (hs : 1 ≤ s) {a p : ℕ → ℕ}
    (ha_mono : StrictMonoOn a (Set.Iio s)) (ha_pos : ∀ i < s, 1 ≤ a i)
    (hp : ∀ i < s, 1 ≤ p i) {v : List ℕ} (hv : v.Perm (ramharterMaxWord s a p))
    (heq : continuant v = continuant (ramharterMaxWord s a p)) :
    v = ramharterMaxWord s a p ∨ v = (ramharterMaxWord s a p).reverse := by
  simpa using ((ramharter_extremal_aux ha_mono ha_pos hp s hs le_rfl [] [] v
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) hv).1 rfl).2
    (by simpa using heq)

end RamharterExtremal

/-! ### Sub-Multiset Monotonicity and Block Upper Bound -/

section SubMultisetBounds
/-- Appending a list with entries at least `1` to a list with entries at least `1` does not
decrease `continuant`. -/
theorem continuant_le_continuant_append {R : Type*} [Semiring R] [PartialOrder R]
    [IsStrictOrderedRing R] {v u : List R} (hv : ∀ x ∈ v, 1 ≤ x) (hu : ∀ x ∈ u, 1 ≤ x) :
    continuant v ≤ continuant (v ++ u) := by
  have hv0 : ∀ x ∈ v, 0 ≤ x := fun x hx ↦ zero_le_one.trans (hv x hx)
  simpa using (mul_le_mul_of_nonneg_left (one_le_continuant hu) (continuant_nonneg hv0)).trans
    (continuant_mul_continuant_le_append hv0 fun x hx ↦ zero_le_one.trans (hu x hx))

private lemma count_range_flatMap_replicate (s : ℕ) (a f : ℕ → ℕ) (x : ℕ) :
    ((List.range s).flatMap fun i ↦ List.replicate (f i) (a i)).count x =
      ∑ i ∈ Finset.range s, if a i = x then f i else 0 := by
  induction s with | zero => simp | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.count_append,
      Finset.sum_range_succ, ih, List.count_replicate]; by_cases h : a k = x <;> simp [h]

/-- **Sub-multiset Ramharter bound**: if every entry of `v` equals `a i` for some `i < s` and
every `a i` (`i < s`) appears at most `p i` times in `v`, then
`continuant v ≤ continuant (ramharterMaxWord s a p)`. -/
theorem continuant_le_ramharterMaxWord_of_count_le {s : ℕ} {a p : ℕ → ℕ} {v : List ℕ}
    (ha_mono : StrictMonoOn a (Set.Iio s)) (ha_pos : ∀ i < s, 1 ≤ a i) (hp : ∀ i < s, 1 ≤ p i)
    (hv_mem : ∀ x ∈ v, ∃ i < s, a i = x) (hv_cnt : ∀ i < s, v.count (a i) ≤ p i) :
    continuant v ≤ continuant (ramharterMaxWord s a p) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · cases v with | nil => simp | cons x _ => obtain ⟨i, hi, _⟩ := hv_mem x List.mem_cons_self; omega
  · let u := (List.range s).flatMap fun i ↦ List.replicate (p i - v.count (a i)) (a i)
    have hperm : (v ++ u).Perm (ramharterMaxWord s a p) := by
      refine List.Perm.trans ?_
        (ramharterMaxWord_perm (s := s) (a := a) (p := p) fun i _ hi ↦ hp i hi).symm
      rw [coe_finRange_eq_range, List.perm_iff_count]; intro x
      rw [List.count_append, count_range_flatMap_replicate, count_range_flatMap_replicate]
      by_cases hx : ∃ i < s, a i = x
      · obtain ⟨i, hi, rfl⟩ := hx
        have hsum (g : ℕ → ℕ) : (∑ j ∈ Finset.range s, if a j = a i then g j else 0) = g i := by
          rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
          · simp
          · intro j hj hji; have hne : a j ≠ a i :=
              fun h ↦ hji (ha_mono.injOn (Finset.mem_range.mp hj) hi h); simp [hne]
        rw [hsum (fun j ↦ p j - v.count (a j)), hsum p, Nat.add_sub_cancel' (hv_cnt i hi)]
      · have hzero (g : ℕ → ℕ) : (∑ j ∈ Finset.range s, if a j = x then g j else 0) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hne : a j ≠ x := fun h ↦ hx ⟨j, Finset.mem_range.mp hj, h⟩; simp [hne]
        rw [List.count_eq_zero.mpr fun hm ↦ hx (hv_mem x hm), hzero, hzero]
    have hu1 : ∀ x ∈ u, 1 ≤ x := fun x hx ↦ by
      rcases List.mem_flatMap.mp hx with ⟨i, h1, h2⟩
      exact (List.mem_replicate.mp h2).2 ▸ ha_pos i (List.mem_range.mp h1)
    exact (continuant_le_continuant_append
      (fun x hx ↦ by obtain ⟨i, hi, rfl⟩ := hv_mem x hx; exact ha_pos i hi) hu1).trans
      (continuant_le_continuant_ramharterMaxWord hs ha_mono ha_pos hp hperm)

/-- **Block upper bound for Ramharter's maximizing word**: for `1 ≤ s`, positive digits
`1 ≤ a i`, and multiplicities `1 ≤ p i`, `K(ramharterMaxWord s a p)` is bounded above by
`2 ^ (2 * s - 1) * (∏ i ∈ Finset.range s, a i) * ∏ i ∈ Finset.range s, K(a_i^{p_i - 1})`. -/
theorem continuant_ramharterMaxWord_le_two_pow {s : ℕ} (hs : 1 ≤ s) {a p : ℕ → ℕ}
    (ha : ∀ i < s, 1 ≤ a i) (hp : ∀ i < s, 1 ≤ p i) :
    continuant (ramharterMaxWord s a p) ≤ 2 ^ (2 * s - 1) * (∏ i ∈ Finset.range s, a i) *
      ∏ i ∈ Finset.range s, continuant (List.replicate (p i - 1) (a i)) := by
  induction s, hs using Nat.le_induction with
  | base =>
    rw [ramharterMaxWord_one, show List.replicate (p 0) (a 0) = a 0 :: List.replicate (p 0 - 1)
      (a 0) by rw [← List.replicate_succ, Nat.sub_add_cancel (hp 0 (by omega))]]
    have h1 := continuant_cons_le_mul_add_one (a 0) (l := List.replicate (p 0 - 1) (a 0))
      fun _ hx ↦ (List.mem_replicate.mp hx).2 ▸ ha 0 (by omega)
    have := ha 0 (by omega); simp only [Nat.mul_one, Nat.reduceSub, pow_one, Finset.prod_range_one]
    exact h1.trans (by nlinarith)
  | succ k hk1 ih =>
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
    have ha' : ∀ i < k' + 1, 1 ≤ a i := fun i hi ↦ ha i (by omega)
    have hp' : ∀ i < k' + 1, 1 ≤ p i := fun i hi ↦ hp i (by omega)
    have hW1 : ∀ x ∈ (ramharterMaxWord (k' + 1) a p).reverse, 1 ≤ x :=
      fun x hx ↦ one_le_mem_ramharterMaxWord ha' hp' x (List.mem_reverse.mp hx)
    have hrep1 : ∀ x ∈ List.replicate (p (k' + 1) - 1) (a (k' + 1)), 1 ≤ x :=
      fun _ hx ↦ (List.mem_replicate.mp hx).2 ▸ ha (k' + 1) (by omega)
    have hcons := (continuant_cons_le_mul_add_one (a (k' + 1))
      fun x hx ↦ (List.mem_append.mp hx).elim (hW1 x) (hrep1 x)).trans
      (Nat.mul_le_mul (show a (k' + 1) + 1 ≤ 2 * a (k' + 1) by
          have := ha (k' + 1) (by omega); omega)
        (continuant_append_le_two_mul hW1 hrep1))
    rw [← List.cons_append, ← ramharterMaxWord_add_two, continuant_reverse] at hcons
    have hpow : 2 ^ (2 * (k' + 2) - 1) = 4 * 2 ^ (2 * (k' + 1) - 1) := by
      rw [show 2 * (k' + 2) - 1 = (2 * (k' + 1) - 1) + 2 by omega, pow_add]; ring
    rw [hpow, Finset.prod_range_succ (fun i ↦ a i), Finset.prod_range_succ (fun i ↦ continuant _)]
    calc continuant (ramharterMaxWord (k' + 2) a p)
        ≤ 4 * a (k' + 1) * continuant (List.replicate (p (k' + 1) - 1) (a (k' + 1))) *
            continuant (ramharterMaxWord (k' + 1) a p) := by linarith
      _ ≤ _ := (Nat.mul_le_mul_left _ (ih ha' hp')).trans_eq (by ring)
end SubMultisetBounds

/-! ### Concrete Positive and Sharpness Witnesses -/

section Witnesses
/-- Concrete positive witness at `s = 3`, `a i = i + 1`, `p = (2, 2, 2)`:
`ramharterMaxWord` evaluates to `[3, 2, 1, 1, 2, 3]` with continuant `149`. -/
theorem ramharterMaxWord_witness_three :
    let a : ℕ → ℕ := (· + 1); let p : ℕ → ℕ := fun _ ↦ 2
    ramharterMaxWord 3 a p = [3, 2, 1, 1, 2, 3] ∧ continuant (ramharterMaxWord 3 a p) = 149 ∧
      continuant ([1, 2, 3, 3, 2, 1] : List ℕ) ≤ continuant (ramharterMaxWord 3 a p) := by
  refine ⟨by simp, by simp, continuant_le_continuant_ramharterMaxWord (by omega)
    (fun x _ y _ hxy ↦ by omega) (fun i _ ↦ by omega) (fun i _ ↦ by omega) ?_⟩
  rw [show ramharterMaxWord 3 (· + 1) (fun _ ↦ 2) = [3, 2, 1, 1, 2, 3] by simp]; decide

/-- Concrete positive witness at `s = 4`, `a i = i + 1`, `p = (1, 2, 1, 2)`:
`ramharterMaxWord` evaluates to `[4, 2, 1, 2, 3, 4]` with continuant `507`. -/
theorem ramharterMaxWord_witness_four :
    let a : ℕ → ℕ := (· + 1); let p : ℕ → ℕ := fun | 0 => 1 | 1 => 2 | 2 => 1 | _ => 2
    ramharterMaxWord 4 a p = [4, 2, 1, 2, 3, 4] ∧ continuant (ramharterMaxWord 4 a p) = 507 ∧
      continuant ([1, 2, 2, 3, 4, 4] : List ℕ) ≤ continuant (ramharterMaxWord 4 a p) := by
  refine ⟨by simp, by simp, continuant_le_continuant_ramharterMaxWord (by omega)
    (fun x _ y _ hxy ↦ by omega) (fun i _ ↦ by omega)
    (fun i hi ↦ by rcases i with _ | _ | _ | _ <;> simp_all) ?_⟩
  rw [show ramharterMaxWord 4 (· + 1) (fun | 0 => 1 | 1 => 2 | 2 => 1 | _ => 2) =
    [4, 2, 1, 2, 3, 4] by simp]; decide

/-- **Sharpness of `1 ≤ p i` in `ramharterMaxWord_perm`**: setting `p 1 = 0` at `s = 2` breaks
the multiset permutation identity. -/
theorem exists_ramharterMaxWord_perm_fail :
    ∃ (s : ℕ) (a p : ℕ → ℕ), ¬ (ramharterMaxWord s a p).Perm
      ((List.finRange s).flatMap fun i ↦ List.replicate (p i) (a i)) := by
  refine ⟨2, (· + 1), fun | 0 => 1 | _ => 0, fun h ↦ ?_⟩
  rw [coe_finRange_eq_range] at h; have hlen := h.length_eq; simp [List.range_succ] at hlen

/-- **Sharpness of `1 ≤` in `continuant_le_continuant_append`**: appending `0` (`a 0 = 0`)
breaks prefix-append monotonicity (`K([2, 0]) = 1 < 2 = K([2])`). -/
theorem exists_continuant_append_fail_of_zero :
    ∃ v u : List ℕ, (∀ x ∈ v, 1 ≤ x) ∧ continuant (v ++ u) < continuant v :=
  ⟨[2], [0], by simp, by simp⟩
end Witnesses

end GenContFract
