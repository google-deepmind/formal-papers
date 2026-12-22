module

public import PaperLib.Combinatorics.Words.Bifix
public import PaperLib.Combinatorics.Words.Standardization
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Weak Abelian Equivalence, Weak Abelian Squares, and Collinearity-Free Lattice Walks

This module develops weak abelian equivalence (`List.WeakAbelianEquiv`) on finite words, weak
abelian squares (`List.IsWeakAbelianSquare`), weak-abelian-square-free ("good") right-infinite
words (`InfiniteWord.IsWeakAbelianSquareFree`), and the geometric equivalence between
weak-abelian-square-freeness over `{0, ..., k - 1}` and avoiding three collinear vertices on the
corresponding standard-basis unit-step lattice walk in $\mathbb{N}^k \subset \mathbb{R}^k$
(`InfiniteWord.isWeakAbelianSquareFree_iff_not_collinear`), together with the impossibility of
weak-abelian-square-free infinite words over alphabets of size $k < 4$.

## Main declarations

- **Weak abelian equivalence and weak abelian squares (`List`)**:
  `List.WeakAbelianEquiv`, `List.weakAbelianEquiv_def`, `List.weakAbelianEquiv_iff_mul`,
  `List.weakAbelianEquiv_iff_real`, `List.weakAbelianEquiv_iff_abelianVector`,
  `List.WeakAbelianEquiv.refl`, `List.WeakAbelianEquiv.symm`, `List.WeakAbelianEquiv.trans`,
  `List.WeakAbelianEquiv.of_perm`, `List.weakAbelianEquiv_map_iff`,
  `List.IsWeakAbelianSquare`, `List.isWeakAbelianSquare_def`,
  `List.isWeakAbelianSquare_map_iff`.
- **Weak-abelian-square-free infinite words and lattice walks (`InfiniteWord`)**:
  `InfiniteWord.IsWeakAbelianSquareFree`, `InfiniteWord.isWeakAbelianSquareFree_def`,
  `InfiniteWord.isWeakAbelianSquareFree_iff_mul`,
  `InfiniteWord.isWeakAbelianSquareFree_iff_not_isWeakAbelianSquare`,
  `InfiniteWord.isWeakAbelianSquareFree_comp_iff`,
  `InfiniteWord.IsWeakAbelianSquareFree.ne_succ`, `InfiniteWord.unitStepWalk`,
  `InfiniteWord.unitStepWalk_zero`, `InfiniteWord.unitStepWalk_succ`,
  `InfiniteWord.sum_unitStepWalk`, `InfiniteWord.unitStepWalk_injective`,
  `InfiniteWord.unitStepWalk_add_count_infSlice`, `InfiniteWord.unitStepWalkReal`,
  `InfiniteWord.unitStepWalkReal_injective`,
  `InfiniteWord.isWeakAbelianSquareFree_iff_not_collinear_ordered`,
  `InfiniteWord.isWeakAbelianSquareFree_iff_not_collinear`,
  `InfiniteWord.isWeakAbelianSquareFree_iff_not_collinear_pi`, and
  `InfiniteWord.not_isWeakAbelianSquareFree_of_lt_four`.

## References

* Jeffrey Shallit, *An infinite walk in $\mathbb{N}^{16}$, using only unit steps, with no three
  collinear points*, arXiv:2609.05780 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace List

section WeakAbelian

variable {α β : Type*}

/-- Two finite words `x, y : List α` are **weakly abelian equivalent** if both are nonempty and
every letter `a : α` appears with the same frequency `x.count a / x.length = y.count a / y.length`.
-/
def WeakAbelianEquiv [DecidableEq α] (x y : List α) : Prop :=
  x ≠ [] ∧ y ≠ [] ∧ ∀ a : α, (x.count a : ℚ) / x.length = (y.count a : ℚ) / y.length

/-- Definitional unfolding of `List.WeakAbelianEquiv`. -/
theorem weakAbelianEquiv_def [DecidableEq α] (x y : List α) :
    WeakAbelianEquiv x y =
      (x ≠ [] ∧ y ≠ [] ∧ ∀ a : α, (x.count a : ℚ) / x.length = (y.count a : ℚ) / y.length) :=
  rfl

/-- Cross-multiplied natural-number characterization of `List.WeakAbelianEquiv`. -/
theorem weakAbelianEquiv_iff_mul [DecidableEq α] {x y : List α} :
    WeakAbelianEquiv x y ↔
      x ≠ [] ∧ y ≠ [] ∧ ∀ a : α, y.length * x.count a = x.length * y.count a := by
  refine and_congr_right fun hx ↦ and_congr_right fun hy ↦ forall_congr' fun a ↦ ?_
  have hxpos : (0 : ℚ) < x.length := Nat.cast_pos.2 (length_pos_of_ne_nil hx)
  have hypos : (0 : ℚ) < y.length := Nat.cast_pos.2 (length_pos_of_ne_nil hy)
  rw [div_eq_div_iff hxpos.ne' hypos.ne']
  have hcast : ((y.length * x.count a : ℕ) : ℚ) = ((x.length * y.count a : ℕ) : ℚ) ↔
      (x.count a : ℚ) * y.length = (y.count a : ℚ) * x.length := by
    push_cast
    ring_nf
  exact hcast.symm.trans Nat.cast_inj

/-- Real-valued frequency characterization of `List.WeakAbelianEquiv`. -/
theorem weakAbelianEquiv_iff_real [DecidableEq α] {x y : List α} :
    WeakAbelianEquiv x y ↔
      x ≠ [] ∧ y ≠ [] ∧ ∀ a : α, (x.count a : ℝ) / x.length = (y.count a : ℝ) / y.length := by
  rw [weakAbelianEquiv_iff_mul]
  refine and_congr_right fun hx ↦ and_congr_right fun hy ↦ forall_congr' fun a ↦ ?_
  have hxpos : (0 : ℝ) < x.length := Nat.cast_pos.2 (length_pos_of_ne_nil hx)
  have hypos : (0 : ℝ) < y.length := Nat.cast_pos.2 (length_pos_of_ne_nil hy)
  rw [div_eq_div_iff hxpos.ne' hypos.ne']
  have hcast : ((y.length * x.count a : ℕ) : ℝ) = ((x.length * y.count a : ℕ) : ℝ) ↔
      (x.count a : ℝ) * y.length = (y.count a : ℝ) * x.length := by
    push_cast
    ring_nf
  exact (Nat.cast_inj (R := ℝ)).symm.trans hcast

/-- Parikh-vector (`List.abelianVector`) characterization of `List.WeakAbelianEquiv`. -/
theorem weakAbelianEquiv_iff_abelianVector [DecidableEq α] {x y : List α} :
    WeakAbelianEquiv x y ↔
      x ≠ [] ∧ y ≠ [] ∧ y.length • x.abelianVector = x.length • y.abelianVector := by
  rw [weakAbelianEquiv_iff_mul]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp only [DFunLike.ext_iff, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, abelianVector_apply]

/-- Reflexivity of `List.WeakAbelianEquiv` on nonempty words. -/
theorem WeakAbelianEquiv.refl [DecidableEq α] {x : List α} (hx : x ≠ []) :
    WeakAbelianEquiv x x :=
  ⟨hx, hx, fun _ ↦ rfl⟩

/-- Symmetry of `List.WeakAbelianEquiv`. -/
theorem WeakAbelianEquiv.symm [DecidableEq α] {x y : List α} (h : WeakAbelianEquiv x y) :
    WeakAbelianEquiv y x :=
  ⟨h.2.1, h.1, fun a ↦ (h.2.2 a).symm⟩

/-- Transitivity of `List.WeakAbelianEquiv`. -/
theorem WeakAbelianEquiv.trans [DecidableEq α] {x y z : List α}
    (hxy : WeakAbelianEquiv x y) (hyz : WeakAbelianEquiv y z) :
    WeakAbelianEquiv x z :=
  ⟨hxy.1, hyz.2.1, fun a ↦ (hxy.2.2 a).trans (hyz.2.2 a)⟩

private lemma perm_ne_nil {α : Type*} {x y : List α} (hx : x ≠ []) (h : x.Perm y) : y ≠ [] := by
  intro hy
  subst hy
  exact hx h.symm.nil_eq.symm

/-- Ordinary abelian equivalence (`List.Perm`) on nonempty words implies weak abelian equivalence.
-/
theorem WeakAbelianEquiv.of_perm [DecidableEq α] {x y : List α} (hx : x ≠ []) (h : x.Perm y) :
    WeakAbelianEquiv x y := by
  refine ⟨hx, perm_ne_nil hx h, fun a ↦ ?_⟩
  rw [h.length_eq, h.count_eq]

/-- Injective letter maps preserve and reflect `List.WeakAbelianEquiv`. -/
theorem weakAbelianEquiv_map_iff [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (x y : List α) :
    WeakAbelianEquiv (x.map f) (y.map f) ↔ WeakAbelianEquiv x y := by
  simp only [weakAbelianEquiv_iff_mul, ne_eq, map_eq_nil_iff, length_map]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h a ↦ ?_, fun h b ↦ ?_⟩
  · simpa [count_map_of_injective _ _ hf] using h (f a)
  · by_cases hb : ∃ a, f a = b
    · obtain ⟨a, rfl⟩ := hb
      simpa [count_map_of_injective _ _ hf] using h a
    · have hcx : (x.map f).count b = 0 := count_eq_zero.2 fun hmem ↦ by
        obtain ⟨a, _, ha⟩ := mem_map.1 hmem
        exact hb ⟨a, ha⟩
      have hcy : (y.map f).count b = 0 := count_eq_zero.2 fun hmem ↦ by
        obtain ⟨a, _, ha⟩ := mem_map.1 hmem
        exact hb ⟨a, ha⟩
      simp [hcx, hcy]

/-- A finite word `w : List α` is a **weak abelian square** if it is the concatenation `x ++ y`
of two nonempty weakly abelian equivalent blocks `x` and `y`. -/
def IsWeakAbelianSquare [DecidableEq α] (w : List α) : Prop :=
  ∃ x y : List α, w = x ++ y ∧ WeakAbelianEquiv x y

/-- Definitional unfolding of `List.IsWeakAbelianSquare`. -/
theorem isWeakAbelianSquare_def [DecidableEq α] (w : List α) :
    IsWeakAbelianSquare w = (∃ x y : List α, w = x ++ y ∧ WeakAbelianEquiv x y) :=
  rfl

/-- Injective letter maps preserve and reflect `List.IsWeakAbelianSquare`. -/
theorem isWeakAbelianSquare_map_iff [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (w : List α) :
    IsWeakAbelianSquare (w.map f) ↔ IsWeakAbelianSquare w := by
  constructor
  · rintro ⟨u, v, huv, hweq⟩
    refine ⟨w.take u.length, w.drop u.length, (take_append_drop u.length w).symm, ?_⟩
    have hu : (w.take u.length).map f = u := by
      rw [map_take, huv, take_left]
    have hv : (w.drop u.length).map f = v := by
      rw [map_drop, huv, drop_left]
    rw [← weakAbelianEquiv_map_iff hf, hu, hv]
    exact hweq
  · rintro ⟨x, y, rfl, hweq⟩
    exact ⟨x.map f, y.map f, map_append, (weakAbelianEquiv_map_iff hf x y).2 hweq⟩

end WeakAbelian

end List

namespace InfiniteWord

section WeakAbelianInf

variable {α β : Type*}

/-- A right-infinite word `w : ℕ → α` is **weak-abelian-square-free** (or **good**) if it
contains no two consecutive nonempty blocks `w[i..j)` and `w[j..l)` (`i < j < l`) that are
weakly abelian equivalent. -/
def IsWeakAbelianSquareFree [DecidableEq α] (w : ℕ → α) : Prop :=
  ∀ i j l : ℕ, i < j → j < l →
    ¬ List.WeakAbelianEquiv (List.infSlice w i (j - i)) (List.infSlice w j (l - j))

/-- Definitional unfolding of `InfiniteWord.IsWeakAbelianSquareFree`. -/
theorem isWeakAbelianSquareFree_def [DecidableEq α] (w : ℕ → α) :
    IsWeakAbelianSquareFree w =
      (∀ i j l : ℕ, i < j → j < l →
        ¬ List.WeakAbelianEquiv (List.infSlice w i (j - i)) (List.infSlice w j (l - j))) :=
  rfl

/-- Cross-multiplied natural-number characterization of `InfiniteWord.IsWeakAbelianSquareFree`. -/
theorem isWeakAbelianSquareFree_iff_mul [DecidableEq α] {w : ℕ → α} :
    IsWeakAbelianSquareFree w ↔
      ∀ i j l : ℕ, i < j → j < l →
        ∃ a : α, (j - i) * (List.infSlice w j (l - j)).count a ≠
          (l - j) * (List.infSlice w i (j - i)).count a := by
  refine forall₅_congr fun i j l hij hjl ↦ ?_
  have hxne : List.infSlice w i (j - i) ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, List.length_infSlice]
    omega
  have hyne : List.infSlice w j (l - j) ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, List.length_infSlice]
    omega
  rw [List.weakAbelianEquiv_iff_mul]
  simp only [hxne, hyne, List.length_infSlice, ne_eq, true_and, not_false_eq_true, not_forall]
  exact exists_congr fun a ↦ ne_comm

/-- An infinite word is weak-abelian-square-free if and only if none of its contiguous finite
slices is a weak abelian square. -/
theorem isWeakAbelianSquareFree_iff_not_isWeakAbelianSquare [DecidableEq α] {w : ℕ → α} :
    IsWeakAbelianSquareFree w ↔
      ∀ i n : ℕ, ¬ List.IsWeakAbelianSquare (List.infSlice w i n) := by
  constructor
  · intro hw i n ⟨x, y, hxy, hweq⟩
    have hxlen : 0 < x.length := List.length_pos_of_ne_nil hweq.1
    have hylen : 0 < y.length := List.length_pos_of_ne_nil hweq.2.1
    have hn : n = x.length + y.length := by
      simpa [List.length_infSlice] using congrArg List.length hxy
    have hx : List.infSlice w i ((i + x.length) - i) = x := by
      rw [Nat.add_sub_cancel_left]
      have h1 : (List.infSlice w i n).take x.length = List.infSlice w i x.length := by
        rw [List.infSlice_take, Nat.min_eq_left (by omega)]
      rw [hxy, List.take_left] at h1
      exact h1.symm
    have hy :
        List.infSlice w (i + x.length) ((i + x.length + y.length) - (i + x.length)) = y := by
      rw [Nat.add_sub_cancel_left]
      have h1 : (List.infSlice w i n).drop x.length =
          List.infSlice w (i + x.length) (n - x.length) :=
        List.infSlice_drop w i n x.length
      rw [hxy, List.drop_left, show n - x.length = y.length by omega] at h1
      exact h1.symm
    have hbad := hw i (i + x.length) (i + x.length + y.length) (by omega) (by omega)
    rw [hx, hy] at hbad
    exact hbad hweq
  · intro hw i j l hij hjl hweq
    refine hw i (l - i) ⟨List.infSlice w i (j - i), List.infSlice w j (l - j), ?_, hweq⟩
    have hadd : (j - i) + (l - j) = l - i := by omega
    have hidx : i + (j - i) = j := by omega
    rw [← hadd, List.infSlice_add, hidx]

/-- Injective letter codings preserve and reflect `InfiniteWord.IsWeakAbelianSquareFree`. -/
theorem isWeakAbelianSquareFree_comp_iff [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (w : ℕ → α) :
    IsWeakAbelianSquareFree (f ∘ w) ↔ IsWeakAbelianSquareFree w := by
  simp only [isWeakAbelianSquareFree_iff_not_isWeakAbelianSquare, List.infSlice_comp,
    List.isWeakAbelianSquare_map_iff hf]

/-- Adjacent letters in a weak-abelian-square-free infinite word are always distinct. -/
theorem IsWeakAbelianSquareFree.ne_succ [DecidableEq α] {w : ℕ → α}
    (hw : IsWeakAbelianSquareFree w) (n : ℕ) : w n ≠ w (n + 1) := by
  intro heq
  have h1 : List.infSlice w n ((n + 1) - n) = [w n] := by
    rw [Nat.add_sub_cancel_left, List.infSlice_one]
  have h2 : List.infSlice w (n + 1) ((n + 2) - (n + 1)) = [w (n + 1)] := by
    rw [show (n + 2) - (n + 1) = 1 by omega, List.infSlice_one]
  refine hw n (n + 1) (n + 2) (by omega) (by omega) ?_
  rw [h1, h2, heq]
  exact List.WeakAbelianEquiv.refl (List.cons_ne_nil _ _)

end WeakAbelianInf

section LatticeWalk

/-- The standard unit basis vector `E_c` in `Fin k → ℕ` with `1` at coordinate `c` and `0`
elsewhere. -/
def stdBasisNat (k : ℕ) (c : Fin k) : Fin k → ℕ :=
  Pi.single c 1

/-- Definitional unfolding of `InfiniteWord.stdBasisNat`. -/
theorem stdBasisNat_def (k : ℕ) (c : Fin k) :
    stdBasisNat k c = Pi.single c 1 :=
  rfl

/-- Evaluation of `InfiniteWord.stdBasisNat` at coordinate `i : Fin k`. -/
@[simp, grind =]
theorem stdBasisNat_apply (k : ℕ) (c i : Fin k) :
    stdBasisNat k c i = if i = c then 1 else 0 := by
  simp [stdBasisNat_def, Pi.single_apply]

/-- The sum of all coordinates of `InfiniteWord.stdBasisNat k c` equals `1`. -/
theorem sum_stdBasisNat (k : ℕ) (c : Fin k) :
    ∑ i : Fin k, stdBasisNat k c i = 1 := by
  simp

/-- The standard-basis walk `(P_n)_{n ≥ 0}` in `ℕ^k` associated to an infinite word
`b : ℕ → Fin k`, defined by `P_0 = 0` and `P_n = ∑ j < n, E_{b j}`. -/
def unitStepWalk {k : ℕ} (b : ℕ → Fin k) (n : ℕ) : Fin k → ℕ :=
  ∑ j ∈ Finset.range n, stdBasisNat k (b j)

/-- Definitional unfolding of `InfiniteWord.unitStepWalk`. -/
theorem unitStepWalk_def {k : ℕ} (b : ℕ → Fin k) (n : ℕ) :
    unitStepWalk b n = ∑ j ∈ Finset.range n, stdBasisNat k (b j) :=
  rfl

/-- At `n = 0`, the standard-basis walk starts at the origin `0`. -/
@[simp, grind =]
theorem unitStepWalk_zero {k : ℕ} (b : ℕ → Fin k) :
    unitStepWalk b 0 = 0 := by
  simp [unitStepWalk_def]

/-- Each step of `InfiniteWord.unitStepWalk` adds the unit basis vector `stdBasisNat k (b n)`. -/
@[simp, grind =]
theorem unitStepWalk_succ {k : ℕ} (b : ℕ → Fin k) (n : ℕ) :
    unitStepWalk b (n + 1) = unitStepWalk b n + stdBasisNat k (b n) := by
  simp [unitStepWalk_def, Finset.sum_range_succ]

/-- The sum of all coordinates of `unitStepWalk b n` equals `n`. -/
@[simp, grind =]
theorem sum_unitStepWalk {k : ℕ} (b : ℕ → Fin k) (n : ℕ) :
    ∑ i : Fin k, unitStepWalk b n i = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [unitStepWalk_succ, Pi.add_apply, Finset.sum_add_distrib, ih]
    rw [sum_stdBasisNat]

/-- All vertices of `InfiniteWord.unitStepWalk b` are pairwise distinct. -/
theorem unitStepWalk_injective {k : ℕ} (b : ℕ → Fin k) :
    Function.Injective (unitStepWalk b) := by
  intro m n hmn
  have hsum := congrArg (fun f : Fin k → ℕ ↦ ∑ i : Fin k, f i) hmn
  simpa using hsum

/-- For `i ≤ j`, the `c`-th coordinate of `unitStepWalk b j` equals that of `unitStepWalk b i`
plus the number of occurrences of `c` in `List.infSlice b i (j - i)`. -/
theorem unitStepWalk_add_count_infSlice {k : ℕ} (b : ℕ → Fin k) {i j : ℕ} (hij : i ≤ j)
    (c : Fin k) :
    unitStepWalk b j c = unitStepWalk b i c + (List.infSlice b i (j - i)).count c := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have hsub : (j + 1) - i = (j - i) + 1 := by omega
    have hidx : i + (j - i) = j := by omega
    rw [unitStepWalk_succ, Pi.add_apply, ih, hsub, List.infSlice_succ, List.count_append,
      List.count_singleton, hidx, stdBasisNat_apply, add_assoc]
    by_cases hc : b j = c
    · subst hc
      simp
    · simp [hc, Ne.symm hc]

/-- Real Euclidean embedding of `InfiniteWord.unitStepWalk b` into `EuclideanSpace ℝ (Fin k)`. -/
noncomputable def unitStepWalkReal {k : ℕ} (b : ℕ → Fin k) (n : ℕ) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i : Fin k ↦ (unitStepWalk b n i : ℝ))

/-- Definitional unfolding of `InfiniteWord.unitStepWalkReal`. -/
theorem unitStepWalkReal_def {k : ℕ} (b : ℕ → Fin k) (n : ℕ) :
    unitStepWalkReal b n = WithLp.toLp 2 (fun i : Fin k ↦ (unitStepWalk b n i : ℝ)) :=
  rfl

/-- Coordinate evaluation of `InfiniteWord.unitStepWalkReal`. -/
@[simp, grind =]
theorem unitStepWalkReal_apply {k : ℕ} (b : ℕ → Fin k) (n : ℕ) (i : Fin k) :
    unitStepWalkReal b n i = (unitStepWalk b n i : ℝ) :=
  rfl

/-- All vertices of `InfiniteWord.unitStepWalkReal b` are pairwise distinct. -/
theorem unitStepWalkReal_injective {k : ℕ} (b : ℕ → Fin k) :
    Function.Injective (unitStepWalkReal b) := by
  intro m n hmn
  apply unitStepWalk_injective b
  ext i
  have hi : (unitStepWalk b m i : ℝ) = (unitStepWalk b n i : ℝ) :=
    congrArg (fun p : EuclideanSpace ℝ (Fin k) ↦ p i) hmn
  exact Nat.cast_injective hi

private lemma sum_count_fin {k : ℕ} (w : List (Fin k)) :
    (∑ c : Fin k, w.count c) = w.length := by
  induction w with
  | nil => simp
  | cons a ws ih =>
    simp only [List.count_cons, Finset.sum_add_distrib, ih, List.length_cons]
    have h1 : (∑ c : Fin k, if a = c then 1 else 0) = 1 := by simp
    have h2 : (∑ c : Fin k, if (a == c) = true then 1 else 0) = 1 := by
      convert h1 using 2 with c
      by_cases hc : a = c <;> simp [hc]
    omega

private lemma collinear_swap₁₂ {K V P : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [AddTorsor V P] (a b c : P) :
    Collinear K ({a, b, c} : Set P) ↔ Collinear K ({b, a, c} : Set P) := by
  rw [Set.insert_comm]

private lemma collinear_swap₂₃ {K V P : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [AddTorsor V P] (a b c : P) :
    Collinear K ({a, b, c} : Set P) ↔ Collinear K ({a, c, b} : Set P) := by
  have hs : ({a, b, c} : Set P) = {a, c, b} := by
    ext x
    simp [or_comm]
  rw [hs]

private lemma collinear_triple_perm_of_ordered {K V P : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [AddTorsor V P] {f : ℕ → P}
    (hord : ∀ i j l : ℕ, i < j → j < l → ¬ Collinear K ({f i, f j, f l} : Set P)) :
    ∀ ⦃u v w : P⦄, u ∈ Set.range f → v ∈ Set.range f → w ∈ Set.range f →
      u ≠ v → u ≠ w → v ≠ w → ¬ Collinear K ({u, v, w} : Set P) := by
  rintro u v w ⟨i, rfl⟩ ⟨j, rfl⟩ ⟨l, rfl⟩ hij hil hjl
  have hij' : i ≠ j := fun h ↦ hij (congrArg f h)
  have hil' : i ≠ l := fun h ↦ hil (congrArg f h)
  have hjl' : j ≠ l := fun h ↦ hjl (congrArg f h)
  rcases lt_trichotomy i j with hij_lt | rfl | hji_lt
  · rcases lt_trichotomy j l with hjl_lt | rfl | hlj_lt
    · exact hord i j l hij_lt hjl_lt
    · exact absurd rfl hjl'
    · rcases lt_trichotomy i l with hil_lt | rfl | hli_lt
      · rw [collinear_swap₂₃]
        exact hord i l j hil_lt hlj_lt
      · exact absurd rfl hil'
      · rw [collinear_swap₂₃, collinear_swap₁₂]
        exact hord l i j hli_lt hij_lt
  · exact absurd rfl hij'
  · rcases lt_trichotomy i l with hil_lt | rfl | hli_lt
    · rw [collinear_swap₁₂]
      exact hord j i l hji_lt hil_lt
    · exact absurd rfl hil'
    · rcases lt_trichotomy j l with hjl_lt | rfl | hlj_lt
      · rw [collinear_swap₁₂, collinear_swap₂₃]
        exact hord j l i hjl_lt hli_lt
      · exact absurd rfl hjl'
      · rw [collinear_swap₁₂, collinear_swap₂₃, collinear_swap₁₂]
        exact hord l j i hlj_lt hji_lt

/-- Ordered-index form of the walk collinearity characterization: `b : ℕ → Fin k` is
weak-abelian-square-free if and only if for all `i < j < l`, the three walk vertices
`unitStepWalkReal b i`, `unitStepWalkReal b j`, `unitStepWalkReal b l` are not collinear. -/
theorem isWeakAbelianSquareFree_iff_not_collinear_ordered {k : ℕ} (b : ℕ → Fin k) :
    IsWeakAbelianSquareFree b ↔
      ∀ i j l : ℕ, i < j → j < l →
        ¬ Collinear ℝ ({unitStepWalkReal b i, unitStepWalkReal b j,
          unitStepWalkReal b l} : Set (EuclideanSpace ℝ (Fin k))) := by
  rw [isWeakAbelianSquareFree_iff_mul]
  refine forall₅_congr fun i j l hij hjl ↦ ?_
  set p := j - i
  set q := l - j
  set x := List.infSlice b i p
  set y := List.infSlice b j q
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (by omega)
  have hdisp1 : ∀ c : Fin k,
      (unitStepWalkReal b j - unitStepWalkReal b i) c = (x.count c : ℝ) := by
    intro c
    simp only [PiLp.sub_apply, unitStepWalkReal_apply]
    have hwalk := unitStepWalk_add_count_infSlice b hij.le c
    have hcast : (unitStepWalk b j c : ℝ) = (unitStepWalk b i c : ℝ) + (x.count c : ℝ) := by
      exact_mod_cast hwalk
    linarith
  have hdisp2 : ∀ c : Fin k,
      (unitStepWalkReal b l - unitStepWalkReal b j) c = (y.count c : ℝ) := by
    intro c
    simp only [PiLp.sub_apply, unitStepWalkReal_apply]
    have hwalk := unitStepWalk_add_count_infSlice b hjl.le c
    have hcast : (unitStepWalk b l c : ℝ) = (unitStepWalk b j c : ℝ) + (y.count c : ℝ) := by
      exact_mod_cast hwalk
    linarith
  have hsumx : (∑ c : Fin k, (x.count c : ℝ)) = p := by
    have h1 : (∑ c : Fin k, x.count c) = p := by
      simpa [x, List.length_infSlice] using sum_count_fin x
    exact_mod_cast h1
  have hsumy : (∑ c : Fin k, (y.count c : ℝ)) = q := by
    have h1 : (∑ c : Fin k, y.count c) = q := by
      simpa [y, List.length_infSlice] using sum_count_fin y
    exact_mod_cast h1
  rw [← not_forall, not_iff_not]
  constructor
  · intro hcounts
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    set v := unitStepWalkReal b j - unitStepWalkReal b i
    refine ⟨unitStepWalkReal b i, v, fun P hP ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
    rcases hP with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp [v]⟩
    · refine ⟨1 + (q : ℝ) / p, ?_⟩
      ext c
      have hmul : (p : ℝ) * (y.count c : ℝ) = (q : ℝ) * (x.count c : ℝ) := by
        exact_mod_cast hcounts c
      have hc : (y.count c : ℝ) = ((q : ℝ) / p) * (x.count c : ℝ) := by
        field_simp [hp.ne']
        linarith
      have hstep : unitStepWalkReal b l c - unitStepWalkReal b j c =
          ((q : ℝ) / p) * (unitStepWalkReal b j c - unitStepWalkReal b i c) := by
        have h1 : unitStepWalkReal b j c - unitStepWalkReal b i c = (x.count c : ℝ) := hdisp1 c
        have h2 : unitStepWalkReal b l c - unitStepWalkReal b j c = (y.count c : ℝ) := hdisp2 c
        rw [h1, h2, hc]
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, v]
      linarith
  · intro hcol
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
    obtain ⟨p₀, v, hv⟩ := hcol
    obtain ⟨r₁, hr₁⟩ := hv (unitStepWalkReal b i) (by simp)
    obtain ⟨r₂, hr₂⟩ := hv (unitStepWalkReal b j) (by simp)
    obtain ⟨r₃, hr₃⟩ := hv (unitStepWalkReal b l) (by simp)
    have hv1 : unitStepWalkReal b j - unitStepWalkReal b i = (r₂ - r₁) • v := by
      rw [hr₂, hr₁, vadd_eq_add, vadd_eq_add, sub_smul]
      abel
    have hv2 : unitStepWalkReal b l - unitStepWalkReal b j = (r₃ - r₂) • v := by
      rw [hr₃, hr₂, vadd_eq_add, vadd_eq_add, sub_smul]
      abel
    have hr12 : r₂ - r₁ ≠ 0 := by
      intro hzero
      have hzero_vec : unitStepWalkReal b j - unitStepWalkReal b i = 0 := by
        rw [hv1, hzero, zero_smul]
      have hsum0 : (∑ c : Fin k, (unitStepWalkReal b j - unitStepWalkReal b i) c) = 0 := by
        simp [hzero_vec]
      simp_rw [hdisp1] at hsum0
      linarith
    set lam : ℝ := (r₃ - r₂) / (r₂ - r₁)
    have hv_rel : unitStepWalkReal b l - unitStepWalkReal b j =
        lam • (unitStepWalkReal b j - unitStepWalkReal b i) := by
      rw [hv1, hv2, smul_smul, div_mul_cancel₀ _ hr12]
    have hcoord : ∀ c : Fin k, (y.count c : ℝ) = lam * (x.count c : ℝ) := by
      intro c
      have hc := congrArg (fun w : EuclideanSpace ℝ (Fin k) ↦ w c) hv_rel
      simpa [hdisp1, hdisp2, PiLp.smul_apply, smul_eq_mul] using hc
    have hlam_eq : (q : ℝ) = lam * p := by
      calc (q : ℝ) = ∑ c : Fin k, (y.count c : ℝ) := hsumy.symm
        _ = ∑ c : Fin k, lam * (x.count c : ℝ) := Finset.sum_congr rfl fun c _ ↦ hcoord c
        _ = lam * ∑ c : Fin k, (x.count c : ℝ) := (Finset.mul_sum _ _ _).symm
        _ = lam * p := by rw [hsumx]
    have hlam_val : lam = (q : ℝ) / p := eq_div_of_mul_eq hp.ne' hlam_eq.symm
    intro c
    have hc : (y.count c : ℝ) = ((q : ℝ) / p) * (x.count c : ℝ) := hlam_val ▸ hcoord c
    have hmul : (p * y.count c : ℝ) = (q * x.count c : ℝ) := by
      field_simp [hp.ne'] at hc
      linarith
    exact_mod_cast hmul

/-- **Geometric walk characterization**: an infinite sequence `b : ℕ → Fin k` is
weak-abelian-square-free ("good") if and only if no three distinct vertices of its standard-basis
walk `unitStepWalkReal b` in `EuclideanSpace ℝ (Fin k)` are collinear. -/
theorem isWeakAbelianSquareFree_iff_not_collinear {k : ℕ} (b : ℕ → Fin k) :
    IsWeakAbelianSquareFree b ↔
      ∀ ⦃u v w : EuclideanSpace ℝ (Fin k)⦄,
        u ∈ Set.range (unitStepWalkReal b) →
        v ∈ Set.range (unitStepWalkReal b) →
        w ∈ Set.range (unitStepWalkReal b) →
        u ≠ v → u ≠ w → v ≠ w →
        ¬ Collinear ℝ ({u, v, w} : Set (EuclideanSpace ℝ (Fin k))) := by
  rw [isWeakAbelianSquareFree_iff_not_collinear_ordered b]
  refine ⟨collinear_triple_perm_of_ordered (K := ℝ), ?_⟩
  intro h i j l hij hjl
  have hinj := unitStepWalkReal_injective b
  exact h ⟨i, rfl⟩ ⟨j, rfl⟩ ⟨l, rfl⟩
    (fun heq ↦ absurd (hinj heq) (by omega))
    (fun heq ↦ absurd (hinj heq) (by omega))
    (fun heq ↦ absurd (hinj heq) (by omega))

private lemma collinear_toLp_iff {k : ℕ} (u v w : Fin k → ℝ) :
    Collinear ℝ ({WithLp.toLp 2 u, WithLp.toLp 2 v, WithLp.toLp 2 w} :
      Set (EuclideanSpace ℝ (Fin k))) ↔ Collinear ℝ ({u, v, w} : Set (Fin k → ℝ)) := by
  simp only [collinear_iff_exists_forall_eq_smul_vadd, Set.mem_insert_iff,
    Set.mem_singleton_iff, vadd_eq_add]
  constructor
  · rintro ⟨p₀, d, hd⟩
    refine ⟨WithLp.ofLp p₀, WithLp.ofLp d, fun q hq ↦ ?_⟩
    rcases hq with hq | hq | hq <;> rw [hq]
    · obtain ⟨r, hr⟩ := hd (WithLp.toLp 2 u) (Or.inl rfl)
      exact ⟨r, congrArg WithLp.ofLp hr⟩
    · obtain ⟨r, hr⟩ := hd (WithLp.toLp 2 v) (Or.inr (Or.inl rfl))
      exact ⟨r, congrArg WithLp.ofLp hr⟩
    · obtain ⟨r, hr⟩ := hd (WithLp.toLp 2 w) (Or.inr (Or.inr rfl))
      exact ⟨r, congrArg WithLp.ofLp hr⟩
  · rintro ⟨p₀, d, hd⟩
    refine ⟨WithLp.toLp 2 p₀, WithLp.toLp 2 d, fun q hq ↦ ?_⟩
    rcases hq with hq | hq | hq <;> rw [hq]
    · obtain ⟨r, hr⟩ := hd u (Or.inl rfl)
      exact ⟨r, congrArg (WithLp.toLp 2) hr⟩
    · obtain ⟨r, hr⟩ := hd v (Or.inr (Or.inl rfl))
      exact ⟨r, congrArg (WithLp.toLp 2) hr⟩
    · obtain ⟨r, hr⟩ := hd w (Or.inr (Or.inr rfl))
      exact ⟨r, congrArg (WithLp.toLp 2) hr⟩

/-- Coordinate-space (`Fin k → ℝ`) version of
`InfiniteWord.isWeakAbelianSquareFree_iff_not_collinear`. -/
theorem isWeakAbelianSquareFree_iff_not_collinear_pi {k : ℕ} (b : ℕ → Fin k) :
    IsWeakAbelianSquareFree b ↔
      ∀ ⦃u v w : Fin k → ℝ⦄,
        u ∈ Set.range (fun n i ↦ (unitStepWalk b n i : ℝ)) →
        v ∈ Set.range (fun n i ↦ (unitStepWalk b n i : ℝ)) →
        w ∈ Set.range (fun n i ↦ (unitStepWalk b n i : ℝ)) →
        u ≠ v → u ≠ w → v ≠ w →
        ¬ Collinear ℝ ({u, v, w} : Set (Fin k → ℝ)) := by
  rw [isWeakAbelianSquareFree_iff_not_collinear b]
  constructor
  · rintro h u v w ⟨i, rfl⟩ ⟨j, rfl⟩ ⟨l, rfl⟩ hij hil hjl hcol
    refine h ⟨i, rfl⟩ ⟨j, rfl⟩ ⟨l, rfl⟩
      (fun heq ↦ hij (congrArg WithLp.ofLp heq))
      (fun heq ↦ hil (congrArg WithLp.ofLp heq))
      (fun heq ↦ hjl (congrArg WithLp.ofLp heq))
      ((collinear_toLp_iff _ _ _).2 hcol)
  · rintro h u v w ⟨i, rfl⟩ ⟨j, rfl⟩ ⟨l, rfl⟩ hij hil hjl hcol
    refine h ⟨i, rfl⟩ ⟨j, rfl⟩ ⟨l, rfl⟩
      (fun heq ↦ hij (congrArg (WithLp.toLp 2) heq))
      (fun heq ↦ hil (congrArg (WithLp.toLp 2) heq))
      (fun heq ↦ hjl (congrArg (WithLp.toLp 2) heq))
      ((collinear_toLp_iff _ _ _).1 hcol)

end LatticeWalk

section SmallAlphabetImpossibility

private lemma perm_ne_nil_inf {α : Type*} {x y : List α} (hx : x ≠ []) (h : x.Perm y) : y ≠ [] := by
  intro hy
  subst hy
  exact hx h.symm.nil_eq.symm

private lemma eq_slice_of_fin_three_eq {w : ℕ → Fin 3} (i j l : ℕ) (hij : i < j)
    (hperm : (List.infSlice w i (j - i)).Perm (List.infSlice w j (l - j))) :
    List.WeakAbelianEquiv (List.infSlice w i (j - i)) (List.infSlice w j (l - j)) := by
  have hxne : List.infSlice w i (j - i) ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, List.length_infSlice]
    omega
  have hlen : (List.infSlice w i (j - i)).length = (List.infSlice w j (l - j)).length :=
    hperm.length_eq
  rw [List.length_infSlice, List.length_infSlice] at hlen
  rw [List.weakAbelianEquiv_iff_mul]
  refine ⟨hxne, perm_ne_nil_inf hxne hperm, fun a ↦ ?_⟩
  rw [List.length_infSlice, List.length_infSlice]
  exact congrArg₂ (· * ·) hlen.symm (hperm.count_eq a)

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  obtain ⟨v, hv⟩ := x
  rcases v with _ | _ | v
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  obtain ⟨v, hv⟩ := x
  rcases v with _ | _ | _ | v
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

private lemma not_isWeakAbelianSquareFree_fin3_normalized {w : ℕ → Fin 3}
    (h0 : w 0 = 0) (h1 : w 1 = 1) : ¬ IsWeakAbelianSquareFree w := by
  intro hw
  have hit : ∀ (a b c : ℕ), a < b → b < c →
      ¬ (List.ofFn (fun i : Fin (b - a) ↦ w (a + i.val))).Perm
        (List.ofFn (fun i : Fin (c - b) ↦ w (b + i.val))) := by
    intro a b c hab hbc hperm
    have hperm' : (List.infSlice w a (b - a)).Perm (List.infSlice w b (c - b)) := by
      rwa [List.infSlice_eq_ofFn, List.infSlice_eq_ofFn]
    exact hw a b c hab hbc (eq_slice_of_fin_three_eq a b c hab hperm')
  rcases fin3_cases (w 2) with h2 | h2 | h2
  · rcases fin3_cases (w 3) with h3 | h3 | h3
    · exact hit 2 3 4 (by decide) (by decide) (by simp [h2, h3])
    · exact hit 0 2 4 (by decide) (by decide) (by simp [h0, h1, h2, h3])
    · rcases fin3_cases (w 4) with h4 | h4 | h4
      · rcases fin3_cases (w 5) with h5 | h5 | h5
        · exact hit 4 5 6 (by decide) (by decide) (by simp [h4, h5])
        · rcases fin3_cases (w 6) with h6 | h6 | h6
          · rcases fin3_cases (w 7) with h7 | h7 | h7
            · exact hit 6 7 8 (by decide) (by decide) (by simp [h6, h7])
            · exact hit 4 6 8 (by decide) (by decide) (by simp [h4, h5, h6, h7])
            · exact hit 0 4 8 (by decide) (by decide)
                (by simp [h0, h1, h2, h3, h4, h5, h6, h7])
          · exact hit 5 6 7 (by decide) (by decide) (by simp [h5, h6])
          · exact hit 1 4 7 (by decide) (by decide) (by
              have hp : ([1, 0, 2] : List (Fin 3)).Perm [0, 1, 2] := by decide
              simpa [h1, h2, h3, h4, h5, h6] using hp)
        · exact hit 2 4 6 (by decide) (by decide) (by simp [h2, h3, h4, h5])
      · rcases fin3_cases (w 5) with h5 | h5 | h5
        · rcases fin3_cases (w 6) with h6 | h6 | h6
          · exact hit 5 6 7 (by decide) (by decide) (by simp [h5, h6])
          · rcases fin3_cases (w 7) with h7 | h7 | h7
            · exact hit 4 6 8 (by decide) (by decide) (by simp [h4, h5, h6, h7])
            · exact hit 6 7 8 (by decide) (by decide) (by simp [h6, h7])
            · exact hit 2 5 8 (by decide) (by decide) (by
                have hp : ([0, 2, 1] : List (Fin 3)).Perm [0, 1, 2] := by decide
                simpa [h2, h3, h4, h5, h6, h7] using hp)
          · exact hit 1 4 7 (by decide) (by decide) (by simp [h1, h2, h3, h4, h5, h6])
        · exact hit 4 5 6 (by decide) (by decide) (by simp [h4, h5])
        · rcases fin3_cases (w 6) with h6 | h6 | h6
          · exact hit 1 4 7 (by decide) (by decide) (by
              have hp : ([1, 0, 2] : List (Fin 3)).Perm [1, 2, 0] := by decide
              simpa [h1, h2, h3, h4, h5, h6] using hp)
          · exact hit 3 5 7 (by decide) (by decide) (by simp [h3, h4, h5, h6])
          · exact hit 5 6 7 (by decide) (by decide) (by simp [h5, h6])
      · exact hit 3 4 5 (by decide) (by decide) (by simp [h3, h4])
  · exact hit 1 2 3 (by decide) (by decide) (by simp [h1, h2])
  · rcases fin3_cases (w 3) with h3 | h3 | h3
    · rcases fin3_cases (w 4) with h4 | h4 | h4
      · exact hit 3 4 5 (by decide) (by decide) (by simp [h3, h4])
      · rcases fin3_cases (w 5) with h5 | h5 | h5
        · rcases fin3_cases (w 6) with h6 | h6 | h6
          · exact hit 5 6 7 (by decide) (by decide) (by simp [h5, h6])
          · exact hit 3 5 7 (by decide) (by decide) (by simp [h3, h4, h5, h6])
          · exact hit 1 4 7 (by decide) (by decide) (by
              have hp : ([1, 2, 0] : List (Fin 3)).Perm [1, 0, 2] := by decide
              simpa [h1, h2, h3, h4, h5, h6] using hp)
        · exact hit 4 5 6 (by decide) (by decide) (by simp [h4, h5])
        · exact hit 0 3 6 (by decide) (by decide) (by simp [h0, h1, h2, h3, h4, h5])
      · rcases fin3_cases (w 5) with h5 | h5 | h5
        · exact hit 2 4 6 (by decide) (by decide) (by simp [h2, h3, h4, h5])
        · exact hit 0 3 6 (by decide) (by decide) (by
            have hp : ([0, 1, 2] : List (Fin 3)).Perm [0, 2, 1] := by decide
            simpa [h0, h1, h2, h3, h4, h5] using hp)
        · exact hit 4 5 6 (by decide) (by decide) (by simp [h4, h5])
    · rcases fin3_cases (w 4) with h4 | h4 | h4
      · rcases fin3_cases (w 5) with h5 | h5 | h5
        · exact hit 4 5 6 (by decide) (by decide) (by simp [h4, h5])
        · rcases fin3_cases (w 6) with h6 | h6 | h6
          · exact hit 3 5 7 (by decide) (by decide) (by simp [h3, h4, h5, h6])
          · exact hit 5 6 7 (by decide) (by decide) (by simp [h5, h6])
          · rcases fin3_cases (w 7) with h7 | h7 | h7
            · exact hit 2 5 8 (by decide) (by decide) (by
                have hp : ([2, 1, 0] : List (Fin 3)).Perm [1, 2, 0] := by decide
                simpa [h2, h3, h4, h5, h6, h7] using hp)
            · exact hit 0 4 8 (by decide) (by decide) (by simp [h0, h1, h2, h3, h4, h5, h6, h7])
            · exact hit 6 7 8 (by decide) (by decide) (by simp [h6, h7])
        · exact hit 0 3 6 (by decide) (by decide) (by
            have hp : ([0, 1, 2] : List (Fin 3)).Perm [1, 0, 2] := by decide
            simpa [h0, h1, h2, h3, h4, h5] using hp)
      · exact hit 3 4 5 (by decide) (by decide) (by simp [h3, h4])
      · exact hit 1 3 5 (by decide) (by decide) (by simp [h1, h2, h3, h4])
    · exact hit 2 3 4 (by decide) (by decide) (by simp [h2, h3])

/-- No infinite word over an alphabet of size `k < 4` is weak-abelian-square-free. -/
theorem not_isWeakAbelianSquareFree_of_lt_four {k : ℕ} (hk : k < 4) (w : ℕ → Fin k) :
    ¬ IsWeakAbelianSquareFree w := by
  interval_cases k
  · exact Fin.elim0 (w 0)
  · intro hw
    exact hw.ne_succ 0 (Subsingleton.elim (w 0) (w 1))
  · intro hw
    have h01 : w 0 ≠ w 1 := hw.ne_succ 0
    have h12 : w 1 ≠ w 2 := hw.ne_succ 1
    have h23 : w 2 ≠ w 3 := hw.ne_succ 2
    have h02 : w 0 = w 2 := by
      rcases fin2_cases (w 0) with ha | ha <;> rcases fin2_cases (w 1) with hb | hb <;>
        rcases fin2_cases (w 2) with hc | hc <;> simp_all
    have h13 : w 1 = w 3 := by
      rcases fin2_cases (w 1) with hb | hb <;> rcases fin2_cases (w 2) with hc | hc <;>
        rcases fin2_cases (w 3) with hd | hd <;> simp_all
    have hs1 : List.infSlice w 0 (2 - 0) = [w 0, w 1] := by
      have hsub : 2 - 0 = 1 + 1 := rfl
      rw [hsub, List.infSlice_succ, List.infSlice_one]
      rfl
    have hs2 : List.infSlice w 2 (4 - 2) = [w 2, w 3] := by
      have hsub : 4 - 2 = 1 + 1 := rfl
      rw [hsub, List.infSlice_succ, List.infSlice_one]
      rfl
    refine hw 0 2 4 (by decide) (by decide) ?_
    rw [hs1, hs2, h02, h13]
    exact List.WeakAbelianEquiv.refl (List.cons_ne_nil _ _)
  · intro hw
    let σ₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 (w 0)
    have hw₁ : IsWeakAbelianSquareFree (σ₁ ∘ w) :=
      (isWeakAbelianSquareFree_comp_iff σ₁.injective w).2 hw
    have hfirst : (σ₁ ∘ w) 0 = 0 := by simp [σ₁]
    have hne : (σ₁ ∘ w) 1 ≠ 0 := hfirst ▸ (hw₁.ne_succ 0).symm
    let σ₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 ((σ₁ ∘ w) 1)
    have hw₂ : IsWeakAbelianSquareFree (σ₂ ∘ (σ₁ ∘ w)) :=
      (isWeakAbelianSquareFree_comp_iff σ₂.injective (σ₁ ∘ w)).2 hw₁
    have h0' : (σ₂ ∘ (σ₁ ∘ w)) 0 = 0 := by
      have h1ne : (σ₁ ∘ w) 1 ≠ 0 := hne
      simp only [Function.comp_apply] at hfirst h1ne ⊢
      rw [hfirst]
      exact Equiv.swap_apply_of_ne_of_ne (by decide) h1ne.symm
    have h1' : (σ₂ ∘ (σ₁ ∘ w)) 1 = 1 := by simp [σ₂]
    exact not_isWeakAbelianSquareFree_fin3_normalized h0' h1' hw₂

end SmallAlphabetImpossibility

end InfiniteWord
